module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ben Taher, K. Schmüdgen, E. H.
   Zerouali, "The Quaternionic Moment Problem", arXiv:2608.00188,
   https://arxiv.org/abs/2608.00188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Topology.ContinuousMap.Star

/-!
# Quaternionic Preliminaries and Continuous Quaternionic Function Spaces

Basic algebraic identities on the real quaternions `ℍ := Quaternion ℝ`, real
and nonnegative quaternion predicates, continuous function spaces `C(X, ℍ)` as quaternionic
`∗`-algebras, two-sided `ℍ`-linear subspaces, hermitian parts `E_{\mathrm{her}}`, two-sided
`ℍ`-linear functionals, and Lemma `\label{commutative}` showing that the
hermitian part of a `∗`-subalgebra of `C(ℍ, ℍ)` is a commutative real subalgebra.

## Main declarations

- `Papers.arxiv_2608_00188.qI`, `qJ`, `qK`, `sigUnit`, `imagUnit`: fundamental quaternion
  units and basic algebraic identities (`\ref{qxx}`, `\ref{conjugationformula}`,
  `\ref{coordinates}`).
- `Papers.arxiv_2608_00188.IsRealQuat`, `IsNonnegRealQuat`: real-valued and nonnegative
  real quaternion predicates.
- `Papers.arxiv_2608_00188.toQuatCMap`, `rePartCMap`, `imPartCMap`, `reCoordCMap`,
  `imICoordCMap`, `imJCoordCMap`, `imKCoordCMap`, `hermitianPart`: hermitian projection and
  subspace `E_{\mathrm{her}} \subseteq C(X, \mathbb{R})` (`\ref{EherRe}`, `\ref{chareher}`).
- `Papers.arxiv_2608_00188.IsStarInvariant`, `IsTwoSidedHSubspace`, `twoSidedHSpan`,
  `IsHLinearOnSubspace`, `TwoSidedHLinearMap`: bimodule subspaces and two-sided
  `ℍ`-linear functionals.
- `Papers.arxiv_2608_00188.QuatStarSubalgebra`, `hermitianSubalgebra`: commutative real
  subalgebra structure on `E_{\mathrm{her}}` for a `∗`-subalgebra `E` of `C(ℍ, ℍ)`.

## Source correspondence

Formalizes Section 2 (`\label{prelim}`, lines 202–378) and Definition `\label{defn3.3}`
(lines 456–466) of `TheQuaternionicMP.tex` (`arXiv:2608.00188`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

Definition `\label{defn3.3}` (line 462) prints `cL(f)d` for `cL(g)d`; the intended definition
`L(afb + cgd) = a L(f) b + c L(g) d` is formalized.
-/

public noncomputable section

open scoped Quaternion

namespace Papers.arxiv_2608_00188

/-! ### Fundamental quaternion units and identities -/

section QuatIdentities

/-- The fundamental quaternion unit `i`. -/
def qI : ℍ := ⟨0, 1, 0, 0⟩

/-- The fundamental quaternion unit `j`. -/
def qJ : ℍ := ⟨0, 0, 1, 0⟩

/-- The fundamental quaternion unit `k`. -/
def qK : ℍ := ⟨0, 0, 0, 1⟩

/-- The quaternion basis tuple `(1, i, j, k)` indexing `Σ := {1, i, j, k}`. -/
def sigUnit : Fin 4 → ℍ := ![1, qI, qJ, qK]

/-- The pure imaginary quaternion basis tuple `(i, j, k)`. -/
def imagUnit : Fin 3 → ℍ := ![qI, qJ, qK]

lemma qI_def : qI = ⟨0, 1, 0, 0⟩ := by rfl
lemma qJ_def : qJ = ⟨0, 0, 1, 0⟩ := by rfl
lemma qK_def : qK = ⟨0, 0, 0, 1⟩ := by rfl

lemma sigUnit_def : sigUnit = ![1, qI, qJ, qK] := by rfl
lemma imagUnit_def : imagUnit = ![qI, qJ, qK] := by rfl

@[simp] lemma sigUnit_zero : sigUnit 0 = 1 := by rfl
@[simp] lemma sigUnit_one : sigUnit 1 = qI := by rfl
@[simp] lemma sigUnit_two : sigUnit 2 = qJ := by rfl
@[simp] lemma sigUnit_three : sigUnit 3 = qK := by rfl

@[simp] lemma imagUnit_zero : imagUnit 0 = qI := by rfl
@[simp] lemma imagUnit_one : imagUnit 1 = qJ := by rfl
@[simp] lemma imagUnit_two : imagUnit 2 = qK := by rfl

@[simp] lemma qI_re : qI.re = 0 := by rfl
@[simp] lemma qI_imI : qI.imI = 1 := by rfl
@[simp] lemma qI_imJ : qI.imJ = 0 := by rfl
@[simp] lemma qI_imK : qI.imK = 0 := by rfl

@[simp] lemma qJ_re : qJ.re = 0 := by rfl
@[simp] lemma qJ_imI : qJ.imI = 0 := by rfl
@[simp] lemma qJ_imJ : qJ.imJ = 1 := by rfl
@[simp] lemma qJ_imK : qJ.imK = 0 := by rfl

@[simp] lemma qK_re : qK.re = 0 := by rfl
@[simp] lemma qK_imI : qK.imI = 0 := by rfl
@[simp] lemma qK_imJ : qK.imJ = 0 := by rfl
@[simp] lemma qK_imK : qK.imK = 1 := by rfl

@[simp] lemma star_qI : star qI = -qI := by ext <;> simp [qI_def]
@[simp] lemma star_qJ : star qJ = -qJ := by ext <;> simp [qJ_def]
@[simp] lemma star_qK : star qK = -qK := by ext <;> simp [qK_def]

@[simp] lemma qI_sq : qI ^ 2 = -1 := by rw [sq]; ext <;> simp [qI_def]
@[simp] lemma qJ_sq : qJ ^ 2 = -1 := by rw [sq]; ext <;> simp [qJ_def]
@[simp] lemma qK_sq : qK ^ 2 = -1 := by rw [sq]; ext <;> simp [qK_def]

@[simp] lemma qI_mul_qI : qI * qI = -1 := by ext <;> simp [qI_def]
@[simp] lemma qJ_mul_qJ : qJ * qJ = -1 := by ext <;> simp [qJ_def]
@[simp] lemma qK_mul_qK : qK * qK = -1 := by ext <;> simp [qK_def]

@[simp] lemma qI_mul_qJ : qI * qJ = qK := by ext <;> simp [qI_def, qJ_def, qK_def]
@[simp] lemma qJ_mul_qI : qJ * qI = -qK := by ext <;> simp [qI_def, qJ_def, qK_def]
@[simp] lemma qJ_mul_qK : qJ * qK = qI := by ext <;> simp [qI_def, qJ_def, qK_def]
@[simp] lemma qK_mul_qJ : qK * qJ = -qI := by ext <;> simp [qI_def, qJ_def, qK_def]
@[simp] lemma qK_mul_qI : qK * qI = qJ := by ext <;> simp [qI_def, qJ_def, qK_def]
@[simp] lemma qI_mul_qK : qI * qK = -qJ := by ext <;> simp [qI_def, qJ_def, qK_def]

lemma imagUnit_sq (s : Fin 3) : imagUnit s * imagUnit s = -1 := by
  fin_cases s <;> simp

lemma imagUnit_mul_self_mul {s t : Fin 3} (hst : s ≠ t) :
    imagUnit s * imagUnit t * imagUnit s = imagUnit t := by
  fin_cases s <;> fin_cases t <;> simp_all

lemma imagUnit_mul_same_mul (s : Fin 3) :
    imagUnit s * imagUnit s * imagUnit s = -imagUnit s := by
  fin_cases s <;> simp

/-- Component expansion of a quaternion in the basis `{1, i, j, k}`. -/
theorem quaternion_eq_sum_units (q : ℍ) :
    q = (q.re : ℍ) + q.imI • qI + q.imJ • qJ + q.imK • qK := by
  ext <;> simp [qI_def, qJ_def, qK_def]

/-- Norm-conjugate commutation identity `q^* q = q q^* = ‖q‖^2` (`\ref{qxx}`). -/
theorem star_mul_self_eq_self_mul_star (q : ℍ) :
    star q * q = q * star q ∧
      star q * q = (Quaternion.coe (‖q‖ ^ 2) : ℍ) := by
  have h1 : star q * q = (Quaternion.coe (Quaternion.normSq q) : ℍ) := Quaternion.star_mul_self q
  have h2 : q * star q = (Quaternion.coe (Quaternion.normSq (star q)) : ℍ) := by
    simpa [star_star] using Quaternion.star_mul_self (star q)
  rw [Quaternion.normSq_star] at h2
  have h3 : Quaternion.normSq q = ‖q‖ ^ 2 := by
    rw [Quaternion.normSq_eq_norm_mul_self, sq]
  exact ⟨h1.trans h2.symm, h1.trans (congrArg Quaternion.coe h3)⟩

/-- Conjugation formula (`\ref{conjugationformula}`):
`q^* = -(1 / 2) • (q + i q i + j q j + k q k)`. -/
theorem conjugation_formula (q : ℍ) :
    star q = (-(1 / 2 : ℝ)) • (q + qI * q * qI + qJ * q * qJ + qK * q * qK) := by
  ext <;> simp [qI_def, qJ_def, qK_def] <;> ring

/-- Coordinate formulas (`\ref{coordinates}`). -/
theorem re_coe_eq_add_star (q : ℍ) : (q.re : ℍ) = (1 / 2 : ℝ) • (q + star q) := by
  ext <;> simp; ring

theorem imI_coe_eq_star_mul_sub (q : ℍ) :
    (q.imI : ℍ) = (1 / 2 : ℝ) • (star q * qI - qI * q) := by
  ext <;> simp [qI_def]; ring

theorem imJ_coe_eq_star_mul_sub (q : ℍ) :
    (q.imJ : ℍ) = (1 / 2 : ℝ) • (star q * qJ - qJ * q) := by
  ext <;> simp [qJ_def]; ring

theorem imK_coe_eq_star_mul_sub (q : ℍ) :
    (q.imK : ℍ) = (1 / 2 : ℝ) • (star q * qK - qK * q) := by
  ext <;> simp [qK_def]; ring

/-- Four-component reconstruction using `x_r = (-u_r q + q^* u_r) / 2` (`L514–526`). -/
theorem eq_re_add_imag_decomp (q : ℍ) :
    q = (1 / 2 : ℝ) • (q + star q) +
      qI * ((1 / 2 : ℝ) • (-qI * q + star q * qI)) +
      qJ * ((1 / 2 : ℝ) • (-qJ * q + star q * qJ)) +
      qK * ((1 / 2 : ℝ) • (-qK * q + star q * qK)) := by
  ext <;> simp [qI_def, qJ_def, qK_def] <;> ring

/-- Predicate asserting that a quaternion is real (`q.im = 0`, i.e., `q ∈ ℝ`). -/
def IsRealQuat (q : ℍ) : Prop := q.im = 0

lemma isRealQuat_def (q : ℍ) : IsRealQuat q = (q.im = 0) := by rfl

@[simp, grind =]
theorem isRealQuat_iff {q : ℍ} : IsRealQuat q ↔ q.im = 0 := by exact Iff.rfl

theorem isRealQuat_iff_eq_coe {q : ℍ} : IsRealQuat q ↔ q = (q.re : ℍ) := by
  rw [isRealQuat_iff]
  constructor
  · intro h
    ext
    · simp
    · simpa [Quaternion.imI_im] using congrArg QuaternionAlgebra.imI h
    · simpa [Quaternion.imJ_im] using congrArg QuaternionAlgebra.imJ h
    · simpa [Quaternion.imK_im] using congrArg QuaternionAlgebra.imK h
  · intro h
    rw [h]
    exact Quaternion.im_coe q.re

theorem isRealQuat_iff_star_eq {q : ℍ} : IsRealQuat q ↔ star q = q := by
  rw [isRealQuat_iff_eq_coe, Quaternion.star_eq_self]

theorem isRealQuat_coe (r : ℝ) : IsRealQuat (r : ℍ) := by
  rw [isRealQuat_iff]; exact Quaternion.im_coe r

theorem isRealQuat_zero : IsRealQuat 0 := isRealQuat_coe 0

theorem isRealQuat_one : IsRealQuat 1 := isRealQuat_coe 1

theorem IsRealQuat.add {a b : ℍ} (ha : IsRealQuat a) (hb : IsRealQuat b) :
    IsRealQuat (a + b) := by
  rw [isRealQuat_iff, Quaternion.im_add, isRealQuat_iff.mp ha, isRealQuat_iff.mp hb, add_zero]

theorem IsRealQuat.neg {a : ℍ} (ha : IsRealQuat a) : IsRealQuat (-a) := by
  rw [isRealQuat_iff, Quaternion.im_neg, isRealQuat_iff.mp ha, neg_zero]

theorem IsRealQuat.sub {a b : ℍ} (ha : IsRealQuat a) (hb : IsRealQuat b) :
    IsRealQuat (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem IsRealQuat.smul (r : ℝ) {a : ℍ} (ha : IsRealQuat a) : IsRealQuat (r • a) := by
  rw [isRealQuat_iff, Quaternion.im_smul, isRealQuat_iff.mp ha, smul_zero]

/-- Predicate asserting that a quaternion is a nonnegative real number (`q ∈ ℝ` and `0 ≤ q.re`). -/
def IsNonnegRealQuat (q : ℍ) : Prop := q.im = 0 ∧ 0 ≤ q.re

lemma isNonnegRealQuat_def (q : ℍ) : IsNonnegRealQuat q = (q.im = 0 ∧ 0 ≤ q.re) := by rfl

@[simp, grind =]
theorem isNonnegRealQuat_iff {q : ℍ} : IsNonnegRealQuat q ↔ q.im = 0 ∧ 0 ≤ q.re := by
  exact Iff.rfl

theorem isNonnegRealQuat_coe_iff {r : ℝ} : IsNonnegRealQuat (r : ℍ) ↔ 0 ≤ r := by
  simp [isNonnegRealQuat_iff]

theorem IsNonnegRealQuat.isRealQuat {q : ℍ} (hq : IsNonnegRealQuat q) : IsRealQuat q := hq.1

theorem IsNonnegRealQuat.re_nonneg {q : ℍ} (hq : IsNonnegRealQuat q) : 0 ≤ q.re := hq.2

theorem isNonnegRealQuat_zero : IsNonnegRealQuat 0 := by simp [isNonnegRealQuat_iff]

theorem isNonnegRealQuat_one : IsNonnegRealQuat 1 := by simp [isNonnegRealQuat_iff]

theorem IsNonnegRealQuat.add {a b : ℍ} (ha : IsNonnegRealQuat a) (hb : IsNonnegRealQuat b) :
    IsNonnegRealQuat (a + b) :=
  ⟨ha.isRealQuat.add hb.isRealQuat, add_nonneg ha.2 hb.2⟩

theorem IsNonnegRealQuat.smul {r : ℝ} (hr : 0 ≤ r) {a : ℍ} (ha : IsNonnegRealQuat a) :
    IsNonnegRealQuat (r • a) :=
  ⟨ha.isRealQuat.smul r, mul_nonneg hr ha.2⟩

theorem IsNonnegRealQuat.eq_zero_of_neg {a : ℍ} (ha : IsNonnegRealQuat a)
    (hna : IsNonnegRealQuat (-a)) : a = 0 := by
  have him : IsRealQuat a := ha.isRealQuat
  have hre : a.re = 0 := le_antisymm (by simpa using hna.2) ha.2
  rw [isRealQuat_iff_eq_coe.mp him, hre, Quaternion.coe_zero]

end QuatIdentities

/-! ### Continuous quaternionic function spaces and hermitian parts -/

section ContinuousSpaces

variable {X : Type*} [TopologicalSpace X]

/-- Canonical `ℝ`-algebra embedding `C(X, ℝ) →ₐ[ℝ] C(X, ℍ)`. -/
def toQuatCMap : C(X, ℝ) →ₐ[ℝ] C(X, ℍ) where
  toFun f := ⟨fun x ↦ (f x : ℍ), Quaternion.continuous_coe.comp f.continuous⟩
  map_one' := ContinuousMap.ext fun _ ↦ Quaternion.coe_one
  map_mul' f g := ContinuousMap.ext fun x ↦ Quaternion.coe_mul (f x) (g x)
  map_zero' := ContinuousMap.ext fun _ ↦ Quaternion.coe_zero
  map_add' f g := ContinuousMap.ext fun x ↦ Quaternion.coe_add (f x) (g x)
  commutes' r := ContinuousMap.ext fun _ ↦ by
    simp only [ContinuousMap.coe_mk, Algebra.algebraMap_eq_smul_one, ContinuousMap.coe_smul,
      Pi.smul_apply, ContinuousMap.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← Quaternion.coe_mul_eq_smul, mul_one]

lemma toQuatCMap_def (f : C(X, ℝ)) :
    toQuatCMap f = ⟨fun x ↦ (f x : ℍ), Quaternion.continuous_coe.comp f.continuous⟩ := by rfl

@[simp, grind =]
theorem toQuatCMap_apply (f : C(X, ℝ)) (x : X) : toQuatCMap f x = (f x : ℍ) := by rfl

@[simp]
theorem star_toQuatCMap (f : C(X, ℝ)) : star (toQuatCMap f) = toQuatCMap f :=
  ContinuousMap.ext fun x ↦ by simp

theorem toQuatCMap_injective : Function.Injective (toQuatCMap (X := X)) := by
  intro f g h
  exact ContinuousMap.ext fun x ↦ Quaternion.coe_injective (DFunLike.congr_fun h x)

@[simp]
theorem toQuatCMap_inj {f g : C(X, ℝ)} : toQuatCMap f = toQuatCMap g ↔ f = g :=
  toQuatCMap_injective.eq_iff

/-- Hermitian part `\mathrm{Re} f = (f + f^*) / 2` in `C(X, ℍ)`. -/
def rePartCMap : C(X, ℍ) →ₗ[ℝ] C(X, ℍ) where
  toFun f := (1 / 2 : ℝ) • (f + star f)
  map_add' f g := ContinuousMap.ext fun x ↦ by
    simp [smul_add, add_add_add_comm]
  map_smul' r f := ContinuousMap.ext fun x ↦ by
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.star_apply,
      Quaternion.star_smul, RingHom.id_apply, smul_add]
    rw [smul_comm r (1 / 2 : ℝ), smul_comm r (1 / 2 : ℝ)]

lemma rePartCMap_def (f : C(X, ℍ)) : rePartCMap f = (1 / 2 : ℝ) • (f + star f) := by rfl

@[simp, grind =]
theorem rePartCMap_apply (f : C(X, ℍ)) (x : X) :
    rePartCMap f x = (1 / 2 : ℝ) • (f x + star (f x)) := by rfl

/-- Skew-hermitian part `\mathrm{Im} f = (f - f^*) / 2` in `C(X, ℍ)`. -/
def imPartCMap : C(X, ℍ) →ₗ[ℝ] C(X, ℍ) where
  toFun f := (1 / 2 : ℝ) • (f - star f)
  map_add' f g := ContinuousMap.ext fun x ↦ by
    simp [sub_eq_add_neg, add_add_add_comm, smul_add, add_comm]
  map_smul' r f := ContinuousMap.ext fun x ↦ by
    simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.star_apply,
      Quaternion.star_smul, RingHom.id_apply, smul_sub]
    rw [smul_comm r (1 / 2 : ℝ), smul_comm r (1 / 2 : ℝ)]

lemma imPartCMap_def (f : C(X, ℍ)) : imPartCMap f = (1 / 2 : ℝ) • (f - star f) := by rfl

@[simp, grind =]
theorem imPartCMap_apply (f : C(X, ℍ)) (x : X) :
    imPartCMap f x = (1 / 2 : ℝ) • (f x - star (f x)) := by rfl

theorem rePartCMap_add_imPartCMap (f : C(X, ℍ)) :
    rePartCMap f + imPartCMap f = f := ContinuousMap.ext fun x ↦ by
  simp only [ContinuousMap.add_apply, rePartCMap_apply, imPartCMap_apply]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ (f x), smul_smul]
  norm_num

/-- Real part map `C(X, ℍ) →ₗ[ℝ] C(X, ℝ)`, extracting `x ↦ (f x).re`. -/
def reCoordCMap : C(X, ℍ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨fun x ↦ (f x).re, Quaternion.continuous_re.comp f.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContinuousMap.ext fun _ ↦ rfl

/-- `i`-coordinate map `C(X, ℍ) →ₗ[ℝ] C(X, ℝ)`. -/
def imICoordCMap : C(X, ℍ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨fun x ↦ (f x).imI, Quaternion.continuous_imI.comp f.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContinuousMap.ext fun _ ↦ rfl

/-- `j`-coordinate map `C(X, ℍ) →ₗ[ℝ] C(X, ℝ)`. -/
def imJCoordCMap : C(X, ℍ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨fun x ↦ (f x).imJ, Quaternion.continuous_imJ.comp f.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContinuousMap.ext fun _ ↦ rfl

/-- `k`-coordinate map `C(X, ℍ) →ₗ[ℝ] C(X, ℝ)`. -/
def imKCoordCMap : C(X, ℍ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨fun x ↦ (f x).imK, Quaternion.continuous_imK.comp f.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContinuousMap.ext fun _ ↦ rfl

@[simp, grind =] lemma reCoordCMap_apply (f : C(X, ℍ)) (x : X) :
    reCoordCMap f x = (f x).re := by rfl
@[simp, grind =] lemma imICoordCMap_apply (f : C(X, ℍ)) (x : X) :
    imICoordCMap f x = (f x).imI := by rfl
@[simp, grind =] lemma imJCoordCMap_apply (f : C(X, ℍ)) (x : X) :
    imJCoordCMap f x = (f x).imJ := by rfl
@[simp, grind =] lemma imKCoordCMap_apply (f : C(X, ℍ)) (x : X) :
    imKCoordCMap f x = (f x).imK := by rfl

theorem toQuatCMap_reCoordCMap_eq_rePartCMap (f : C(X, ℍ)) :
    toQuatCMap (reCoordCMap f) = rePartCMap f := ContinuousMap.ext fun x ↦ by
  simp [toQuatCMap_apply, rePartCMap_apply, re_coe_eq_add_star]

/-- The hermitian part `E_{\mathrm{her}} \subseteq C(X, \mathbb{R})` of a real subspace
`E \subseteq C(X, \mathbb{H})`, consisting of real-valued functions in `E` (`\ref{chareher}`). -/
def hermitianPart (E : Submodule ℝ C(X, ℍ)) : Submodule ℝ C(X, ℝ) :=
  E.comap toQuatCMap.toLinearMap

lemma hermitianPart_def (E : Submodule ℝ C(X, ℍ)) :
    hermitianPart E = E.comap toQuatCMap.toLinearMap := by rfl

@[simp, grind =]
theorem mem_hermitianPart_iff {E : Submodule ℝ C(X, ℍ)} {g : C(X, ℝ)} :
    g ∈ hermitianPart E ↔ toQuatCMap g ∈ E := by exact Iff.rfl

theorem toQuatCMap_mem_of_mem_hermitianPart {E : Submodule ℝ C(X, ℍ)} {g : C(X, ℝ)}
    (hg : g ∈ hermitianPart E) : toQuatCMap g ∈ E :=
  mem_hermitianPart_iff.mp hg

theorem hermitianPart_mono {E₁ E₂ : Submodule ℝ C(X, ℍ)} (h : E₁ ≤ E₂) :
    hermitianPart E₁ ≤ hermitianPart E₂ :=
  fun _ hg ↦ mem_hermitianPart_iff.mpr (h (mem_hermitianPart_iff.mp hg))

/-- Characterization `\ref{chareher}`: `f ∈ E` satisfies `f^* = f` iff `f` is the lift of a
function in `hermitianPart E`. -/
theorem mem_and_star_eq_self_iff {E : Submodule ℝ C(X, ℍ)} {f : C(X, ℍ)} :
    (f ∈ E ∧ star f = f) ↔ ∃ g ∈ hermitianPart E, toQuatCMap g = f := by
  constructor
  · rintro ⟨hf, hstar⟩
    refine ⟨reCoordCMap f, ?_, ?_⟩
    · rw [mem_hermitianPart_iff, toQuatCMap_reCoordCMap_eq_rePartCMap, rePartCMap_def, hstar,
        ← two_smul ℝ f, smul_smul]
      norm_num
      exact hf
    · exact ContinuousMap.ext fun x ↦ by
        have hx : star (f x) = f x := DFunLike.congr_fun hstar x
        rw [toQuatCMap_apply, reCoordCMap_apply]
        exact (Quaternion.star_eq_self.mp hx).symm
  · rintro ⟨g, hg, rfl⟩
    exact ⟨mem_hermitianPart_iff.mp hg, star_toQuatCMap g⟩

/-- A subspace `E \subseteq C(X, \mathbb{H})` is `∗`-invariant if `f ∈ E → star f ∈ E`. -/
def IsStarInvariant (E : Submodule ℝ C(X, ℍ)) : Prop :=
  ∀ f ∈ E, star f ∈ E

lemma isStarInvariant_def (E : Submodule ℝ C(X, ℍ)) :
    IsStarInvariant E = (∀ f ∈ E, star f ∈ E) := by rfl

@[simp, grind =]
theorem isStarInvariant_iff {E : Submodule ℝ C(X, ℍ)} :
    IsStarInvariant E ↔ ∀ f ∈ E, star f ∈ E := by exact Iff.rfl

theorem IsStarInvariant.star_mem {E : Submodule ℝ C(X, ℍ)} (hE : IsStarInvariant E)
    {f : C(X, ℍ)} (hf : f ∈ E) : star f ∈ E :=
  isStarInvariant_iff.mp hE f hf

/-- Equation `\ref{EherRe}`: when `E` is `∗`-invariant, `reCoordCMap f ∈ hermitianPart E`
for all `f ∈ E`, and `hermitianPart E` equals `{ reCoordCMap f | f ∈ E }`. -/
theorem reCoordCMap_mem_hermitianPart {E : Submodule ℝ C(X, ℍ)} (hE : IsStarInvariant E)
    {f : C(X, ℍ)} (hf : f ∈ E) : reCoordCMap f ∈ hermitianPart E := by
  rw [mem_hermitianPart_iff, toQuatCMap_reCoordCMap_eq_rePartCMap, rePartCMap_def]
  exact E.smul_mem _ (E.add_mem hf (hE.star_mem hf))

theorem hermitianPart_eq_image_reCoord {E : Submodule ℝ C(X, ℍ)} (hE : IsStarInvariant E) :
    (hermitianPart E : Set C(X, ℝ)) = reCoordCMap '' (E : Set C(X, ℍ)) := by
  ext g
  constructor
  · intro hg
    refine ⟨toQuatCMap g, mem_hermitianPart_iff.mp hg, ContinuousMap.ext fun x ↦ by simp⟩
  · rintro ⟨f, hf, rfl⟩
    exact reCoordCMap_mem_hermitianPart hE hf

/-- A real subspace `E \subseteq C(X, \mathbb{H})` is a two-sided `ℍ`-linear subspace if it is
closed under left and right pointwise multiplication by constant quaternions. -/
def IsTwoSidedHSubspace (E : Submodule ℝ C(X, ℍ)) : Prop :=
  ∀ a b : ℍ, ∀ f ∈ E, ContinuousMap.const X a * f * ContinuousMap.const X b ∈ E

lemma isTwoSidedHSubspace_def (E : Submodule ℝ C(X, ℍ)) :
    IsTwoSidedHSubspace E =
      (∀ a b : ℍ, ∀ f ∈ E, ContinuousMap.const X a * f * ContinuousMap.const X b ∈ E) := by rfl

@[simp, grind =]
theorem isTwoSidedHSubspace_iff {E : Submodule ℝ C(X, ℍ)} :
    IsTwoSidedHSubspace E ↔
      ∀ a b : ℍ, ∀ f ∈ E, ContinuousMap.const X a * f * ContinuousMap.const X b ∈ E := by
  exact Iff.rfl

theorem IsTwoSidedHSubspace.const_mul_mul_const_mem {E : Submodule ℝ C(X, ℍ)}
    (hE : IsTwoSidedHSubspace E) (a b : ℍ) {f : C(X, ℍ)} (hf : f ∈ E) :
    ContinuousMap.const X a * f * ContinuousMap.const X b ∈ E :=
  isTwoSidedHSubspace_iff.mp hE a b f hf

theorem IsTwoSidedHSubspace.const_mul_mem {E : Submodule ℝ C(X, ℍ)}
    (hE : IsTwoSidedHSubspace E) (a : ℍ) {f : C(X, ℍ)} (hf : f ∈ E) :
    ContinuousMap.const X a * f ∈ E := by
  have heq : ContinuousMap.const X a * f =
      ContinuousMap.const X a * f * ContinuousMap.const X 1 :=
    ContinuousMap.ext fun _ ↦ by simp
  rw [heq]
  exact hE.const_mul_mul_const_mem a 1 hf

theorem IsTwoSidedHSubspace.mul_const_mem {E : Submodule ℝ C(X, ℍ)}
    (hE : IsTwoSidedHSubspace E) {f : C(X, ℍ)} (hf : f ∈ E) (b : ℍ) :
    f * ContinuousMap.const X b ∈ E := by
  have heq : f * ContinuousMap.const X b =
      ContinuousMap.const X 1 * f * ContinuousMap.const X b :=
    ContinuousMap.ext fun _ ↦ by simp
  rw [heq]
  exact hE.const_mul_mul_const_mem 1 b hf

/-- The smallest two-sided `ℍ`-linear subspace `span_ℍ F` of `C(X, \mathbb{H})` containing a
subset `F \subseteq C(X, \mathbb{H})` (`L373–377`). -/
def twoSidedHSpan (S : Set C(X, ℍ)) : Submodule ℝ C(X, ℍ) :=
  Submodule.span ℝ { g : C(X, ℍ) | ∃ a b : ℍ, ∃ f ∈ S,
    g = ContinuousMap.const X a * f * ContinuousMap.const X b }

lemma twoSidedHSpan_def (S : Set C(X, ℍ)) :
    twoSidedHSpan S = Submodule.span ℝ { g : C(X, ℍ) | ∃ a b : ℍ, ∃ f ∈ S,
      g = ContinuousMap.const X a * f * ContinuousMap.const X b } := by rfl

theorem subset_twoSidedHSpan (S : Set C(X, ℍ)) : S ⊆ (twoSidedHSpan S : Set C(X, ℍ)) := by
  intro f hf
  rw [SetLike.mem_coe, twoSidedHSpan_def]
  exact Submodule.subset_span ⟨1, 1, f, hf, ContinuousMap.ext fun _ ↦ by simp⟩

theorem isTwoSidedHSubspace_twoSidedHSpan (S : Set C(X, ℍ)) :
    IsTwoSidedHSubspace (twoSidedHSpan S) := by
  rw [isTwoSidedHSubspace_iff]
  intro a b g hg
  rw [twoSidedHSpan_def] at hg ⊢
  induction hg using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨c, d, f, hf, rfl⟩
    refine Submodule.subset_span ⟨a * c, d * b, f, hf, ContinuousMap.ext fun x ↦ ?_⟩
    simp [mul_assoc]
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ ihx ihy
  | smul r x _ ihx =>
    have hsmul : ContinuousMap.const X a * (r • x) * ContinuousMap.const X b =
        r • (ContinuousMap.const X a * x * ContinuousMap.const X b) :=
      ContinuousMap.ext fun t ↦ by simp [mul_assoc]
    rw [hsmul]
    exact Submodule.smul_mem _ r ihx

theorem twoSidedHSpan_le_iff {S : Set C(X, ℍ)} {E : Submodule ℝ C(X, ℍ)}
    (hE : IsTwoSidedHSubspace E) :
    twoSidedHSpan S ≤ E ↔ S ⊆ (E : Set C(X, ℍ)) := by
  constructor
  · exact fun h ↦ (subset_twoSidedHSpan S).trans h
  · intro hS
    rw [twoSidedHSpan_def, Submodule.span_le]
    rintro _ ⟨a, b, f, hf, rfl⟩
    exact hE.const_mul_mul_const_mem a b (hS hf)

theorem mem_twoSidedHSpan_iff {S : Set C(X, ℍ)} {g : C(X, ℍ)} :
    g ∈ twoSidedHSpan S ↔ ∃ (n : ℕ) (a b : Fin n → ℍ) (f : Fin n → C(X, ℍ)),
      (∀ i, f i ∈ S) ∧
        g = ∑ i, ContinuousMap.const X (a i) * f i * ContinuousMap.const X (b i) := by
  rw [twoSidedHSpan_def]
  constructor
  · intro hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨a, b, f, hf, rfl⟩
      exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ f, fun _ ↦ hf, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨n, ax, bx, fx, hfx, rfl⟩
      rcases ihy with ⟨m, ay, by_, fy, hfy, rfl⟩
      refine ⟨n + m, Fin.append ax ay, Fin.append bx by_, Fin.append fx fy, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa using hfx j
        · simpa using hfy j
      · rw [Fin.sum_univ_add]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          (Finset.sum_congr rfl fun j _ ↦ ?_) <;> simp
    | smul r x _ ihx =>
      rcases ihx with ⟨n, a, b, f, hf, rfl⟩
      refine ⟨n, fun i ↦ r • a i, b, f, hf, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ContinuousMap.ext fun t ↦ by
        simp [mul_assoc]
  · rintro ⟨n, a, b, f, hf, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨a i, b i, f i, hf i, rfl⟩

/-- Real coordinate component `f_0 = (f + f^*) / 2` in `C(X, ℝ)` (`L514`, `\ref{frep}`). -/
def herPartZero (f : C(X, ℍ)) : C(X, ℝ) := reCoordCMap f

/-- `i`-coordinate component `f_1 = (-i f + f^* i) / 2` in `C(X, ℝ)` (`L515`, `\ref{frep}`). -/
def herPartOne (f : C(X, ℍ)) : C(X, ℝ) :=
  reCoordCMap ((1 / 2 : ℝ) • (-ContinuousMap.const X qI * f + star f * ContinuousMap.const X qI))

/-- `j`-coordinate component `f_2 = (-j f + f^* j) / 2` in `C(X, ℝ)` (`L516`, `\ref{frep}`). -/
def herPartTwo (f : C(X, ℍ)) : C(X, ℝ) :=
  reCoordCMap ((1 / 2 : ℝ) • (-ContinuousMap.const X qJ * f + star f * ContinuousMap.const X qJ))

/-- `k`-coordinate component `f_3 = (-k f + f^* k) / 2` in `C(X, ℝ)` (`L517`, `\ref{frep}`). -/
def herPartThree (f : C(X, ℍ)) : C(X, ℝ) :=
  reCoordCMap ((1 / 2 : ℝ) • (-ContinuousMap.const X qK * f + star f * ContinuousMap.const X qK))

@[simp] lemma herPartZero_apply (f : C(X, ℍ)) (x : X) : herPartZero f x = (f x).re := by rfl
@[simp] lemma herPartOne_apply (f : C(X, ℍ)) (x : X) : herPartOne f x = (f x).imI := by
  simp [herPartOne, qI_def]; ring
@[simp] lemma herPartTwo_apply (f : C(X, ℍ)) (x : X) : herPartTwo f x = (f x).imJ := by
  simp [herPartTwo, qJ_def]; ring
@[simp] lemma herPartThree_apply (f : C(X, ℍ)) (x : X) : herPartThree f x = (f x).imK := by
  simp [herPartThree, qK_def]; ring

theorem herPart_mem_hermitianPart {E : Submodule ℝ C(X, ℍ)}
    (hE_star : IsStarInvariant E) (hE_two : IsTwoSidedHSubspace E)
    {f : C(X, ℍ)} (hf : f ∈ E) :
    herPartZero f ∈ hermitianPart E ∧ herPartOne f ∈ hermitianPart E ∧
      herPartTwo f ∈ hermitianPart E ∧ herPartThree f ∈ hermitianPart E := by
  have hmem (u : ℍ) :
      reCoordCMap ((1 / 2 : ℝ) • (-ContinuousMap.const X u * f +
        star f * ContinuousMap.const X u)) ∈ hermitianPart E := by
    refine reCoordCMap_mem_hermitianPart hE_star ?_
    refine E.smul_mem _ (E.add_mem ?_ (hE_two.mul_const_mem (hE_star.star_mem hf) u))
    have hneg : -ContinuousMap.const X u * f = -(ContinuousMap.const X u * f) :=
      ContinuousMap.ext fun _ ↦ by simp
    rw [hneg]
    exact E.neg_mem (hE_two.const_mul_mem u hf)
  exact ⟨reCoordCMap_mem_hermitianPart hE_star hf, hmem qI, hmem qJ, hmem qK⟩

/-- Unique four-component hermitian decomposition of `f : C(X, ℍ)`:
`f = f_0 + i f_1 + j f_2 + k f_3`. -/
theorem eq_sum_herParts (f : C(X, ℍ)) :
    f = toQuatCMap (herPartZero f) +
      ContinuousMap.const X qI * toQuatCMap (herPartOne f) +
      ContinuousMap.const X qJ * toQuatCMap (herPartTwo f) +
      ContinuousMap.const X qK * toQuatCMap (herPartThree f) :=
  ContinuousMap.ext fun x ↦ by
    ext <;> simp [qI_def, qJ_def, qK_def]

theorem herParts_unique {f₀ f₁ f₂ f₃ : C(X, ℝ)} {f : C(X, ℍ)}
    (h : f = toQuatCMap f₀ + ContinuousMap.const X qI * toQuatCMap f₁ +
      ContinuousMap.const X qJ * toQuatCMap f₂ + ContinuousMap.const X qK * toQuatCMap f₃) :
    f₀ = herPartZero f ∧ f₁ = herPartOne f ∧ f₂ = herPartTwo f ∧ f₃ = herPartThree f := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine ContinuousMap.ext fun x ↦ ?_
    have hx := DFunLike.congr_fun h x
    simp [qI_def, qJ_def, qK_def] at hx
    simp [hx]

end ContinuousSpaces

/-! ### Two-sided `ℍ`-linear functionals and Lemma `\label{commutative}` -/

section HLinearFunctionals

/-- An `ℍ`-linear functional on an abstract two-sided `ℍ`-vector space:
an additive map `L : V → ℍ` satisfying `L(a f b + c g d) = a L(f) b + c L(g) d`. -/
structure TwoSidedHLinearMap (V : Type*) [AddCommGroup V] [Module ℍ V] [Module ℍᵐᵒᵖ V] where
  /-- Underlying function `V → ℍ`. -/
  toFun : V → ℍ
  /-- Additivity of `toFun`. -/
  map_add' : ∀ x y : V, toFun (x + y) = toFun x + toFun y
  /-- Left `ℍ`-linearity of `toFun`. -/
  map_left_smul' : ∀ (a : ℍ) (x : V), toFun (a • x) = a * toFun x
  /-- Right `ℍ`-linearity of `toFun`. -/
  map_right_smul' : ∀ (b : ℍ) (x : V), toFun (MulOpposite.op b • x) = toFun x * b

instance {V : Type*} [AddCommGroup V] [Module ℍ V] [Module ℍᵐᵒᵖ V] :
    FunLike (TwoSidedHLinearMap V) V ℍ where
  coe L := L.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem TwoSidedHLinearMap.map_add {V : Type*} [AddCommGroup V] [Module ℍ V] [Module ℍᵐᵒᵖ V]
    (L : TwoSidedHLinearMap V) (x y : V) : L (x + y) = L x + L y :=
  L.map_add' x y

@[simp]
theorem TwoSidedHLinearMap.map_left_smul {V : Type*} [AddCommGroup V] [Module ℍ V] [Module ℍᵐᵒᵖ V]
    (L : TwoSidedHLinearMap V) (a : ℍ) (x : V) : L (a • x) = a * L x :=
  L.map_left_smul' a x

@[simp]
theorem TwoSidedHLinearMap.map_right_smul {V : Type*} [AddCommGroup V] [Module ℍ V] [Module ℍᵐᵒᵖ V]
    (L : TwoSidedHLinearMap V) (b : ℍ) (x : V) : L (MulOpposite.op b • x) = L x * b :=
  L.map_right_smul' b x

theorem TwoSidedHLinearMap.map_bimodule_comb {V : Type*} [AddCommGroup V] [Module ℍ V]
    [Module ℍᵐᵒᵖ V] (L : TwoSidedHLinearMap V) (a b c d : ℍ) (f g : V) :
    L (a • (MulOpposite.op b • f) + c • (MulOpposite.op d • g)) =
      a * L f * b + c * L g * d := by
  rw [L.map_add, L.map_left_smul, L.map_right_smul, L.map_left_smul, L.map_right_smul,
    ← mul_assoc, ← mul_assoc]

/-- Real-weighted evaluation functional `c ↦ ∑ i, w i • c i` as a `TwoSidedHLinearMap` on the
`ℍ`-bimodule `ι →₀ ℍ`, witnessing non-vacuous inhabitation on arbitrary index types `ι`. -/
def TwoSidedHLinearMap.finsuppRealSum {ι : Type*} (w : ι → ℝ) : TwoSidedHLinearMap (ι →₀ ℍ) where
  toFun c := c.sum fun i x ↦ w i • x
  map_add' x y := by
    classical
    exact Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)
  map_left_smul' a x := by
    classical
    simp only [Finsupp.sum]
    rw [Finset.mul_sum]
    have hsub : (a • x).support ⊆ x.support := Finsupp.support_smul
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Algebra.mul_smul_comm]
    · intro i _ hnot
      have h0 : a * x i = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [h0]
  map_right_smul' b x := by
    classical
    simp only [Finsupp.sum]
    rw [Finset.sum_mul]
    have hsub : (MulOpposite.op b • x).support ⊆ x.support := Finsupp.support_smul
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Algebra.smul_mul_assoc]
    · intro i _ hnot
      have h0 : x i * b = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [h0]

/-- Two-sided `ℍ`-linearity predicate on a real-linear functional `L : E →ₗ[ℝ] ℍ` defined on a
two-sided `ℍ`-linear subspace `E \subseteq C(X, \mathbb{H})`. -/
def IsHLinearOnSubspace {X : Type*} [TopologicalSpace X] {E : Submodule ℝ C(X, ℍ)}
    (hE : IsTwoSidedHSubspace E) (L : E →ₗ[ℝ] ℍ) : Prop :=
  ∀ a b : ℍ, ∀ f : E,
    L ⟨ContinuousMap.const X a * f.1 * ContinuousMap.const X b,
      hE.const_mul_mul_const_mem a b f.2⟩ = a * L f * b

lemma isHLinearOnSubspace_def {X : Type*} [TopologicalSpace X] {E : Submodule ℝ C(X, ℍ)}
    (hE : IsTwoSidedHSubspace E) (L : E →ₗ[ℝ] ℍ) :
    IsHLinearOnSubspace hE L = (∀ a b : ℍ, ∀ f : E,
      L ⟨ContinuousMap.const X a * f.1 * ContinuousMap.const X b,
        hE.const_mul_mul_const_mem a b f.2⟩ = a * L f * b) := by rfl

@[simp, grind =]
theorem isHLinearOnSubspace_iff {X : Type*} [TopologicalSpace X] {E : Submodule ℝ C(X, ℍ)}
    {hE : IsTwoSidedHSubspace E} {L : E →ₗ[ℝ] ℍ} :
    IsHLinearOnSubspace hE L ↔
      ∀ a b : ℍ, ∀ f : E,
        L ⟨ContinuousMap.const X a * f.1 * ContinuousMap.const X b,
          hE.const_mul_mul_const_mem a b f.2⟩ = a * L f * b := by exact Iff.rfl

theorem IsHLinearOnSubspace.map_const_mul {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ C(X, ℍ)} {hE : IsTwoSidedHSubspace E} {L : E →ₗ[ℝ] ℍ}
    (hL : IsHLinearOnSubspace hE L) (a : ℍ) (f : E) :
    L ⟨ContinuousMap.const X a * f.1, hE.const_mul_mem a f.2⟩ = a * L f := by
  have heq : (⟨ContinuousMap.const X a * f.1, hE.const_mul_mem a f.2⟩ : E) =
      ⟨ContinuousMap.const X a * f.1 * ContinuousMap.const X 1,
        hE.const_mul_mul_const_mem a 1 f.2⟩ :=
    Subtype.ext (ContinuousMap.ext fun _ ↦ by simp)
  rw [heq, isHLinearOnSubspace_iff.mp hL a 1 f, mul_one]

theorem IsHLinearOnSubspace.map_mul_const {X : Type*} [TopologicalSpace X]
    {E : Submodule ℝ C(X, ℍ)} {hE : IsTwoSidedHSubspace E} {L : E →ₗ[ℝ] ℍ}
    (hL : IsHLinearOnSubspace hE L) (f : E) (b : ℍ) :
    L ⟨f.1 * ContinuousMap.const X b, hE.mul_const_mem f.2 b⟩ = L f * b := by
  have heq : (⟨f.1 * ContinuousMap.const X b, hE.mul_const_mem f.2 b⟩ : E) =
      ⟨ContinuousMap.const X 1 * f.1 * ContinuousMap.const X b,
        hE.const_mul_mul_const_mem 1 b f.2⟩ :=
    Subtype.ext (ContinuousMap.ext fun _ ↦ by simp)
  rw [heq, isHLinearOnSubspace_iff.mp hL 1 b f, one_mul]

/-- Restriction of a real-linear functional `L : E →ₗ[ℝ] ℍ` to `hermitianPart E`, taking the
real component `(L (toQuatCMap g)).re`. -/
def herRestriction {X : Type*} [TopologicalSpace X] {E : Submodule ℝ C(X, ℍ)}
    (L : E →ₗ[ℝ] ℍ) : hermitianPart E →ₗ[ℝ] ℝ where
  toFun g := (L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩).re
  map_add' g h := by
    have heq : (⟨toQuatCMap (g + h).1, toQuatCMap_mem_of_mem_hermitianPart (g + h).2⟩ : E) =
        ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ +
          ⟨toQuatCMap h.1, toQuatCMap_mem_of_mem_hermitianPart h.2⟩ :=
      Subtype.ext (ContinuousMap.ext fun x ↦ by simp)
    rw [heq, map_add]
    rfl
  map_smul' r g := by
    have heq : (⟨toQuatCMap (r • g).1, toQuatCMap_mem_of_mem_hermitianPart (r • g).2⟩ : E) =
        r • ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ :=
      Subtype.ext (ContinuousMap.ext fun x ↦ by simp)
    rw [heq, map_smul, Quaternion.re_smul, RingHom.id_apply]

@[simp, grind =]
theorem herRestriction_apply {X : Type*} [TopologicalSpace X] {E : Submodule ℝ C(X, ℍ)}
    (L : E →ₗ[ℝ] ℍ) (g : hermitianPart E) :
    herRestriction L g =
      (L ⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩).re := by rfl

/-- A real `∗`-subalgebra of `C(ℍ, ℍ)`: a real unital subalgebra closed under pointwise
quaternion conjugation `f ↦ f^*`. -/
structure QuatStarSubalgebra extends Subalgebra ℝ C(ℍ, ℍ) where
  /-- Closure under pointwise quaternion conjugation. -/
  star_mem' : ∀ f ∈ toSubalgebra, star f ∈ toSubalgebra

theorem QuatStarSubalgebra.isStarInvariant (E : QuatStarSubalgebra) :
    IsStarInvariant E.toSubalgebra.toSubmodule :=
  isStarInvariant_iff.mpr E.star_mem'

/-- Lemma `\label{commutative}`: if `E` is a `∗`-subalgebra of `C(ℍ, ℍ)`, then `E_{\mathrm{her}}`
is a commutative real subalgebra of `C(ℍ, ℝ)`. -/
def hermitianSubalgebra (E : QuatStarSubalgebra) : Subalgebra ℝ C(ℍ, ℝ) where
  carrier := { g : C(ℍ, ℝ) | toQuatCMap g ∈ E.toSubalgebra }
  mul_mem' {f g} hf hg := by
    change toQuatCMap (f * g) ∈ E.toSubalgebra
    rw [map_mul]
    exact E.toSubalgebra.mul_mem hf hg
  one_mem' := by
    change toQuatCMap 1 ∈ E.toSubalgebra
    rw [map_one]
    exact E.toSubalgebra.one_mem
  add_mem' {f g} hf hg := by
    change toQuatCMap (f + g) ∈ E.toSubalgebra
    rw [map_add]
    exact E.toSubalgebra.add_mem hf hg
  zero_mem' := by
    change toQuatCMap 0 ∈ E.toSubalgebra
    rw [map_zero]
    exact E.toSubalgebra.zero_mem
  algebraMap_mem' r := by
    change toQuatCMap (algebraMap ℝ C(ℍ, ℝ) r) ∈ E.toSubalgebra
    rw [toQuatCMap.commutes r]
    exact E.toSubalgebra.algebraMap_mem r

theorem hermitianSubalgebra_toSubmodule (E : QuatStarSubalgebra) :
    (hermitianSubalgebra E).toSubmodule = hermitianPart E.toSubalgebra.toSubmodule := by rfl

theorem hermitianSubalgebra_comm (E : QuatStarSubalgebra) :
    ∀ f g : hermitianSubalgebra E, f * g = g * f := by
  intro f g
  exact Subtype.ext (ContinuousMap.ext fun x ↦ mul_comm (f.1 x) (g.1 x))

end HLinearFunctionals

end Papers.arxiv_2608_00188
