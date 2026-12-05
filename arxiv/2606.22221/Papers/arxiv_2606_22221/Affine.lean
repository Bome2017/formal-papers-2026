module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "Panmagic
   permutations and N-ary groups", arXiv:2606.22221, https://arxiv.org/abs/2606.22221, DOI:
   https://doi.org/10.46787/pump.v8i.4862. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Affine
public import PaperLib.NumberTheory.ArithmeticFunction.SchemmelTotient
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2606_22221.Permutations
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine Permutations and Their Group

Formalization of Section 5 ("Affine permutations and their group") of Sergiy Koshkin and
Jaeho Lee, "Panmagic permutations and N-ary groups", arXiv:2606.22221, in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2606_22221.affPerm`, `Papers.arxiv_2606_22221.linPerm`:
  affine permutations `i ↦ a * i + b` and linear permutations `i ↦ a * i` on `ZMod n`, with
  multiplication, inversion, injectivity, and dihedral commutation relations.
* `Papers.arxiv_2606_22221.affinePermSubgroup`,
  `Papers.arxiv_2606_22221.affineGroupMulEquiv`,
  `Papers.arxiv_2606_22221.affineMatrixMulEquiv`:
  the affine permutation subgroup realized as the range of `TauCeti.AffineGroup (ZMod n)` acting
  on `ZMod n`, its isomorphism with `TauCeti.AffineGroup (ZMod n)`, and its upper-triangular
  `2 × 2` matrix isomorphism via `TauCeti.AffineGroup.toMatrixUnits`.
* `Papers.arxiv_2606_22221.IsDihedralUnit`, `Papers.arxiv_2606_22221.IsPanmagicUnit`,
  `Papers.arxiv_2606_22221.affPerm_mem_dihedralPermSubgroup_iff`,
  `Papers.arxiv_2606_22221.isPanmagicPerm_affPerm_iff`,
  `Papers.arxiv_2606_22221.isMagicPerm_affPerm_iff_isPanmagicPerm`:
  characterizations of dihedral, magic, and panmagic affine permutations in terms of their slopes,
  together with the `2` and `3` linear witnesses in Polya dimensions and non-existence for
  `2 ∣ n ∨ 3 ∣ n`.
* `Papers.arxiv_2606_22221.dihedralPermSubgroup_normal_affinePermSubgroup`,
  `Papers.arxiv_2606_22221.mul_dihedralPermSubgroup_eq_iff`,
  `Papers.arxiv_2606_22221.normalizer_dihedralPermSubgroup`:
  normality of the dihedral permutation subgroup inside the affine permutation subgroup, and
  identification of `affinePermSubgroup n` as the normalizer of `dihedralPermSubgroup n` for
  `3 ≤ n`.
* `Papers.arxiv_2606_22221.natCard_affinePermSubgroup`,
  `Papers.arxiv_2606_22221.natCard_panmagicUnits`,
  `Papers.arxiv_2606_22221.natCard_panmagicUnits_prime`,
  `Papers.arxiv_2606_22221.natCard_affinePanmagicPerm`:
  cardinality formulas `φ(n) * n`, `S_3(n)`, `p - 3`, and `S_3(n) * n` via
  `Nat.schemmelTotient`.

## Source correspondence

* Section 5, Definition 4 and Equation (3): `affPerm`, `linPerm`, `affPerm_mul`, `affPerm_inv`,
  `affinePermSubgroup`, `mem_affinePermSubgroup_iff`, `isUnit_of_bijective_affine`,
  `mem_affinePermSubgroup_iff_exists_ring`, `affineGroupMulEquiv`, `affineMatrixMulEquiv`.
* Section 5, commutation and dihedral generators: `flipPerm_eq_affPerm`, `shiftPerm_eq_affPerm`,
  `affPerm_eq_shiftPerm_zpow_mul_linPerm`, `affPerm_eq_shiftPerm_pow_mul_linPerm`,
  `linPerm_mul_flipPerm`, `linPerm_mul_shiftPerm`.
* Section 5, Corollary 1 and Polya converse: `IsDihedralUnit`, `IsPanmagicUnit`,
  `affPerm_mem_dihedralPermSubgroup_iff`, `isPanmagicPerm_affPerm_iff`,
  `isMagicPerm_affPerm_iff_isPanmagicPerm`, `linPerm_two_isPanmagicPerm`,
  `linPerm_three_isPanmagicPerm`, `not_isPanmagicUnit_of_dvd`.
* Section 5, Theorem 3: `dihedralPermSubgroup_normal_affinePermSubgroup`,
  `mul_dihedralPermSubgroup_eq_iff`, `normalizer_dihedralPermSubgroup`.
* Section 5, Equations (4) and (5) (Euler and Schemmel totient counts):
  `natCard_affinePermSubgroup`, `natCard_panmagicUnits`, `natCard_panmagicUnits_prime`,
  `natCard_affinePanmagicPerm`, `cast_natCard_affinePermSubgroup_eq_mul_prod`,
  `cast_natCard_panmagicUnits_eq_mul_prod`.
-/

public section

namespace Papers.arxiv_2606_22221

open Equiv

/-! ### Affine and linear permutations -/

/-- The affine permutation on `ZMod n` with unit slope `a : (ZMod n)ˣ` and shift `b : ZMod n`,
sending `i` to `(a : ZMod n) * i + b`. -/
@[expose] def affPerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) : Equiv.Perm (ZMod n) where
  toFun i := (a : ZMod n) * i + b
  invFun i := ((a⁻¹ : (ZMod n)ˣ) : ZMod n) * (i - b)
  left_inv i := by
    dsimp only
    rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv i := by
    dsimp only
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

/-- The linear permutation on `ZMod n` with unit slope `a : (ZMod n)ˣ`, defined as
`affPerm a 0`. -/
@[expose] def linPerm {n : ℕ} (a : (ZMod n)ˣ) : Equiv.Perm (ZMod n) :=
  affPerm a 0

/-- Defining formula for `affPerm`. -/
theorem affPerm_def {n : ℕ} (a : (ZMod n)ˣ) (b i : ZMod n) :
    affPerm a b i = (a : ZMod n) * i + b :=
  rfl

/-- Pointwise evaluation of `affPerm`. -/
@[simp, grind =]
theorem affPerm_apply {n : ℕ} (a : (ZMod n)ˣ) (b i : ZMod n) :
    affPerm a b i = (a : ZMod n) * i + b :=
  rfl

/-- Pointwise evaluation of `(affPerm a b).symm`. -/
@[simp, grind =]
theorem affPerm_symm_apply {n : ℕ} (a : (ZMod n)ˣ) (b i : ZMod n) :
    (affPerm a b).symm i = ((a⁻¹ : (ZMod n)ˣ) : ZMod n) * (i - b) :=
  rfl

/-- Pointwise evaluation of `(affPerm a b)⁻¹`. -/
theorem affPerm_inv_apply {n : ℕ} (a : (ZMod n)ˣ) (b i : ZMod n) :
    (affPerm a b)⁻¹ i = ((a⁻¹ : (ZMod n)ˣ) : ZMod n) * (i - b) :=
  rfl

/-- Defining formula for `linPerm`. -/
theorem linPerm_def {n : ℕ} (a : (ZMod n)ˣ) : linPerm a = affPerm a 0 :=
  rfl

/-- Pointwise evaluation of `linPerm`. -/
@[simp, grind =]
theorem linPerm_apply {n : ℕ} (a : (ZMod n)ˣ) (i : ZMod n) :
    linPerm a i = (a : ZMod n) * i := by
  rw [linPerm_def, affPerm_apply, add_zero]

/-- The affine permutation with slope `1` and shift `0` is the identity permutation. -/
theorem affPerm_one_zero (n : ℕ) : affPerm (1 : (ZMod n)ˣ) (0 : ZMod n) = 1 := by
  ext i
  simp

/-- The linear permutation with slope `1` is the identity permutation. -/
theorem linPerm_one (n : ℕ) : linPerm (1 : (ZMod n)ˣ) = 1 :=
  affPerm_one_zero n

/-- Composition of two affine permutations. -/
theorem affPerm_mul {n : ℕ} (a₁ a₂ : (ZMod n)ˣ) (b₁ b₂ : ZMod n) :
    affPerm a₁ b₁ * affPerm a₂ b₂ = affPerm (a₁ * a₂) ((a₁ : ZMod n) * b₂ + b₁) := by
  ext i
  simp only [Equiv.Perm.mul_apply, affPerm_apply, Units.val_mul]
  ring

/-- Inverse of an affine permutation. -/
theorem affPerm_inv {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    (affPerm a b)⁻¹ = affPerm a⁻¹ (-((a⁻¹ : (ZMod n)ˣ) : ZMod n) * b) := by
  ext i
  rw [affPerm_inv_apply, affPerm_apply]
  ring

/-- The map `(a, b) ↦ affPerm a b` is injective on `(ZMod n)ˣ × ZMod n`. -/
theorem affPerm_injective (n : ℕ) :
    Function.Injective (fun p : (ZMod n)ˣ × ZMod n ↦ affPerm p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hb : b₁ = b₂ := by
    simpa using DFunLike.congr_fun h 0
  have ha : (a₁ : ZMod n) = (a₂ : ZMod n) := by
    have h1 := DFunLike.congr_fun h 1
    simp only [affPerm_apply, mul_one, hb, add_left_inj] at h1
    exact h1
  exact Prod.ext (Units.ext ha) hb

/-- Equality criterion for affine permutations. -/
theorem affPerm_eq_iff {n : ℕ} {a₁ a₂ : (ZMod n)ˣ} {b₁ b₂ : ZMod n} :
    affPerm a₁ b₁ = affPerm a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@affPerm_injective n ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h),
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

/-- The map `a ↦ linPerm a` is injective on `(ZMod n)ˣ`. -/
theorem linPerm_injective (n : ℕ) : Function.Injective (@linPerm n) := fun _ _ h ↦
  (affPerm_eq_iff.mp h).1

/-- Composition of two linear permutations. -/
theorem linPerm_mul {n : ℕ} (a₁ a₂ : (ZMod n)ˣ) :
    linPerm a₁ * linPerm a₂ = linPerm (a₁ * a₂) := by
  simp [linPerm_def, affPerm_mul]

/-- Inverse of a linear permutation. -/
theorem linPerm_inv {n : ℕ} (a : (ZMod n)ˣ) : (linPerm a)⁻¹ = linPerm a⁻¹ := by
  simp [linPerm_def, affPerm_inv]

/-- Natural-number powers of a linear permutation. -/
theorem linPerm_pow {n : ℕ} (a : (ZMod n)ˣ) (k : ℕ) : linPerm a ^ k = linPerm (a ^ k) := by
  induction k with
  | zero => simp [linPerm_one]
  | succ k ih => rw [pow_succ, ih, linPerm_mul, pow_succ]

/-- Integer powers of a linear permutation. -/
theorem linPerm_zpow {n : ℕ} (a : (ZMod n)ˣ) (k : ℤ) : linPerm a ^ k = linPerm (a ^ k) := by
  cases k with
  | ofNat m => simp [linPerm_pow]
  | negSucc m => simp [zpow_negSucc, linPerm_pow, linPerm_inv]

/-! ### Commutation relations and dihedral generators -/

/-- The antipodal flip permutation equals `affPerm (-1) 1`. -/
theorem flipPerm_eq_affPerm (n : ℕ) : flipPerm n = affPerm (-1) 1 := by
  ext i
  simp [flipPerm_apply]
  ring

/-- The cyclic shift permutation equals `affPerm 1 1`. -/
theorem shiftPerm_eq_affPerm (n : ℕ) : shiftPerm n = affPerm 1 1 := by
  ext i
  simp [shiftPerm_apply]

/-- Decomposition of an affine permutation as a shift `zpow` times a linear permutation. -/
theorem affPerm_eq_shiftPerm_zpow_mul_linPerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    affPerm a b = shiftPerm n ^ (ZMod.cast b : ℤ) * linPerm a := by
  ext i
  simp

/-- Decomposition of an affine permutation as a shift `pow` times a linear permutation for
`[NeZero n]`. -/
theorem affPerm_eq_shiftPerm_pow_mul_linPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (b : ZMod n) :
    affPerm a b = shiftPerm n ^ b.val * linPerm a := by
  ext i
  simp

/-- Commutation of a linear permutation with `flipPerm n` (general `n`). -/
theorem linPerm_mul_flipPerm {n : ℕ} (a : (ZMod n)ˣ) :
    linPerm a * flipPerm n =
      shiftPerm n ^ (ZMod.cast ((a : ZMod n) - 1) : ℤ) * flipPerm n * linPerm a := by
  ext i
  simp [flipPerm_apply]
  ring

/-- Commutation of a linear permutation with `flipPerm n` (`[NeZero n]`). -/
theorem linPerm_mul_flipPerm_pow {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    linPerm a * flipPerm n =
      shiftPerm n ^ ((a : ZMod n) - 1).val * flipPerm n * linPerm a := by
  ext i
  simp [flipPerm_apply]
  ring

/-- Commutation of a linear permutation with `shiftPerm n` (general `n`). -/
theorem linPerm_mul_shiftPerm {n : ℕ} (a : (ZMod n)ˣ) :
    linPerm a * shiftPerm n = shiftPerm n ^ (ZMod.cast (a : ZMod n) : ℤ) * linPerm a := by
  ext i
  simp [shiftPerm_apply]
  ring

/-- Commutation of a linear permutation with `shiftPerm n` (`[NeZero n]`). -/
theorem linPerm_mul_shiftPerm_pow {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    linPerm a * shiftPerm n = shiftPerm n ^ (a : ZMod n).val * linPerm a := by
  ext i
  simp [shiftPerm_apply]
  ring

/-! ### The affine permutation subgroup and matrix realization -/

/-- The subgroup of affine permutations of `ZMod n`, defined as the permutation image of
`TauCeti.AffineGroup (ZMod n)` acting on `ZMod n`. -/
@[expose] def affinePermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) :=
  (MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n)).range

/-- Defining formula for `affinePermSubgroup`. -/
theorem affinePermSubgroup_def (n : ℕ) :
    affinePermSubgroup n = (MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n)).range :=
  rfl

private theorem toPermHom_affineGroup_eq {n : ℕ} (g : TauCeti.AffineGroup (ZMod n)) :
    MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n) g =
      affPerm g.right g.left.toAdd := by
  ext i
  change g • i = (g.right : ZMod n) * i + g.left.toAdd
  rw [TauCeti.AffineGroup.smul_def, add_comm]

/-- Every `affPerm a b` belongs to `affinePermSubgroup n`. -/
theorem affPerm_mem_affinePermSubgroup {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    affPerm a b ∈ affinePermSubgroup n := by
  refine ⟨⟨Multiplicative.ofAdd b, a⟩, ?_⟩
  rw [toPermHom_affineGroup_eq]
  rfl

/-- Every `linPerm a` belongs to `affinePermSubgroup n`. -/
theorem linPerm_mem_affinePermSubgroup {n : ℕ} (a : (ZMod n)ˣ) :
    linPerm a ∈ affinePermSubgroup n :=
  affPerm_mem_affinePermSubgroup a 0

/-- The dihedral permutation subgroup is contained in the affine permutation subgroup. -/
theorem dihedralPermSubgroup_le_affinePermSubgroup (n : ℕ) :
    dihedralPermSubgroup n ≤ affinePermSubgroup n := by
  rw [dihedralPermSubgroup_def, Subgroup.closure_le]
  rintro σ (rfl | rfl)
  · rw [flipPerm_eq_affPerm]
    exact affPerm_mem_affinePermSubgroup (-1) 1
  · rw [shiftPerm_eq_affPerm]
    exact affPerm_mem_affinePermSubgroup 1 1

/-- Membership characterization in `affinePermSubgroup n` via `affPerm`. -/
theorem mem_affinePermSubgroup_iff {n : ℕ} {σ : Equiv.Perm (ZMod n)} :
    σ ∈ affinePermSubgroup n ↔ ∃ (a : (ZMod n)ˣ) (b : ZMod n), σ = affPerm a b := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.right, g.left.toAdd, toPermHom_affineGroup_eq g⟩
  · rintro ⟨a, b, rfl⟩
    exact affPerm_mem_affinePermSubgroup a b

/-- If an affine map `i ↦ a * i + b` on `ZMod n` is bijective, then `a` is a unit in
`ZMod n`. -/
theorem isUnit_of_bijective_affine {n : ℕ} {a b : ZMod n}
    (h : Function.Bijective (fun i : ZMod n ↦ a * i + b)) : IsUnit a := by
  obtain ⟨k, hk⟩ := h.2 (b + 1)
  dsimp only at hk
  have hak : a * k = 1 := by
    calc a * k = (a * k + b) - b := by ring
      _ = (b + 1) - b := by rw [hk]
      _ = 1 := by ring
  exact ⟨⟨a, k, hak, mul_comm a k ▸ hak⟩, rfl⟩

/-- Ring-element membership characterization in `affinePermSubgroup n`. -/
theorem mem_affinePermSubgroup_iff_exists_ring {n : ℕ} {σ : Equiv.Perm (ZMod n)} :
    σ ∈ affinePermSubgroup n ↔ ∃ a b : ZMod n, ∀ i, σ i = a * i + b := by
  constructor
  · intro hσ
    obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσ
    exact ⟨(a : ZMod n), b, fun i ↦ affPerm_apply a b i⟩
  · rintro ⟨a, b, h⟩
    have hbij : Function.Bijective (fun i : ZMod n ↦ a * i + b) := by
      have hfun : (fun i : ZMod n ↦ a * i + b) = σ := funext fun i ↦ (h i).symm
      rw [hfun]
      exact σ.bijective
    have ha : IsUnit a := isUnit_of_bijective_affine hbij
    refine mem_affinePermSubgroup_iff.mpr ⟨ha.unit, b, ?_⟩
    ext i
    simp [h i]

private noncomputable def affineGroupInvFun (n : ℕ) (σ : affinePermSubgroup n) :
    TauCeti.AffineGroup (ZMod n) :=
  let b : ZMod n := (σ : Equiv.Perm (ZMod n)) 0
  let a0 : ZMod n := (σ : Equiv.Perm (ZMod n)) 1 - (σ : Equiv.Perm (ZMod n)) 0
  have ha : IsUnit a0 := by
    obtain ⟨u, v, huv⟩ := mem_affinePermSubgroup_iff.mp σ.2
    have ha0 : a0 = (u : ZMod n) := by
      simp [a0, huv]
    rw [ha0]
    exact u.isUnit
  ⟨Multiplicative.ofAdd b, ha.unit⟩

/-- Group isomorphism between `TauCeti.AffineGroup (ZMod n)` and `affinePermSubgroup n`. -/
noncomputable def affineGroupMulEquiv (n : ℕ) :
    TauCeti.AffineGroup (ZMod n) ≃* affinePermSubgroup n where
  toFun := (MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n)).rangeRestrict
  invFun := affineGroupInvFun n
  left_inv g := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change ((MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n)) g) 0 = g.left.toAdd
      rw [toPermHom_affineGroup_eq]
      simp
    · apply Units.ext
      change ((MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n)) g) 1 -
          ((MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n)) g) 0 = (g.right : ZMod n)
      rw [toPermHom_affineGroup_eq]
      simp
  right_inv σ := by
    apply Subtype.ext
    rw [MonoidHom.coe_rangeRestrict, toPermHom_affineGroup_eq]
    obtain ⟨u, v, huv⟩ := mem_affinePermSubgroup_iff.mp σ.2
    ext i
    have h0 : (σ : Equiv.Perm (ZMod n)) 0 = v := by simp [huv]
    have h1 : (σ : Equiv.Perm (ZMod n)) 1 - (σ : Equiv.Perm (ZMod n)) 0 = (u : ZMod n) := by
      simp [huv]
    change (((affineGroupInvFun n σ).right : ZMod n) * i +
      (affineGroupInvFun n σ).left.toAdd) = (σ : Equiv.Perm (ZMod n)) i
    have hleft : (affineGroupInvFun n σ).left.toAdd = v := by
      simpa [affineGroupInvFun] using h0
    have hright : ((affineGroupInvFun n σ).right : ZMod n) = (u : ZMod n) := by
      simpa [affineGroupInvFun] using h1
    rw [hleft, hright, huv, affPerm_apply]
  map_mul' := (MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n)).rangeRestrict.map_mul

/-- Forward evaluation of `affineGroupMulEquiv`. -/
@[simp]
theorem affineGroupMulEquiv_apply (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    affineGroupMulEquiv n g =
      ⟨affPerm g.right g.left.toAdd, affPerm_mem_affinePermSubgroup g.right g.left.toAdd⟩ := by
  apply Subtype.ext
  change MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n) g =
    affPerm g.right g.left.toAdd
  exact toPermHom_affineGroup_eq g

/-- Underlying permutation of `affineGroupMulEquiv n g`. -/
theorem coe_affineGroupMulEquiv_apply (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    ((affineGroupMulEquiv n g : affinePermSubgroup n) : Equiv.Perm (ZMod n)) =
      affPerm g.right g.left.toAdd := by
  simp

/-- Inverse evaluation of `affineGroupMulEquiv` on an explicit affine permutation. -/
@[simp]
theorem affineGroupMulEquiv_symm_apply (n : ℕ) (a : (ZMod n)ˣ) (b : ZMod n) :
    (affineGroupMulEquiv n).symm ⟨affPerm a b, affPerm_mem_affinePermSubgroup a b⟩ =
      ⟨Multiplicative.ofAdd b, a⟩ := by
  apply (affineGroupMulEquiv n).injective
  simp

/-- Left coordinate of `(affineGroupMulEquiv n).symm σ`. -/
@[simp]
theorem left_affineGroupMulEquiv_symm (n : ℕ) (σ : affinePermSubgroup n) :
    ((affineGroupMulEquiv n).symm σ).left =
      Multiplicative.ofAdd ((σ : Equiv.Perm (ZMod n)) 0) := by
  apply Multiplicative.toAdd.injective
  have h := congrArg (fun x : affinePermSubgroup n ↦ (x : Equiv.Perm (ZMod n)) 0)
    ((affineGroupMulEquiv n).apply_symm_apply σ)
  rw [coe_affineGroupMulEquiv_apply] at h
  simpa using h

/-- Right (slope) coordinate of `(affineGroupMulEquiv n).symm σ`. -/
@[simp]
theorem coe_right_affineGroupMulEquiv_symm (n : ℕ) (σ : affinePermSubgroup n) :
    (((affineGroupMulEquiv n).symm σ).right : ZMod n) =
      (σ : Equiv.Perm (ZMod n)) 1 - (σ : Equiv.Perm (ZMod n)) 0 := by
  have h0 := congrArg (fun x : affinePermSubgroup n ↦ (x : Equiv.Perm (ZMod n)) 0)
    ((affineGroupMulEquiv n).apply_symm_apply σ)
  have h1 := congrArg (fun x : affinePermSubgroup n ↦ (x : Equiv.Perm (ZMod n)) 1)
    ((affineGroupMulEquiv n).apply_symm_apply σ)
  rw [coe_affineGroupMulEquiv_apply] at h0 h1
  simp only [affPerm_apply, mul_zero, zero_add, mul_one] at h0 h1
  rw [← h0, ← h1]
  ring

/-- Group isomorphism between `affinePermSubgroup n` and the `2 × 2` upper-triangular affine
matrix group `(TauCeti.AffineGroup.toMatrixUnits (ZMod n)).range`. -/
@[expose] noncomputable def affineMatrixMulEquiv (n : ℕ) :
    affinePermSubgroup n ≃* (TauCeti.AffineGroup.toMatrixUnits (ZMod n)).range :=
  (affineGroupMulEquiv n).symm.trans
    (MonoidHom.ofInjective (TauCeti.AffineGroup.toMatrixUnits_injective (ZMod n)))

/-- Defining composition formula for `affineMatrixMulEquiv`. -/
theorem affineMatrixMulEquiv_def (n : ℕ) :
    affineMatrixMulEquiv n =
      (affineGroupMulEquiv n).symm.trans
        (MonoidHom.ofInjective (TauCeti.AffineGroup.toMatrixUnits_injective (ZMod n))) :=
  rfl

/-- `(0, 0)`-entry of the matrix corresponding to `σ : affinePermSubgroup n`. -/
theorem val_affineMatrixMulEquiv_zero_zero (n : ℕ) (σ : affinePermSubgroup n) :
    ((affineMatrixMulEquiv n σ : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 =
      (σ : Equiv.Perm (ZMod n)) 1 - (σ : Equiv.Perm (ZMod n)) 0 := by
  change (TauCeti.AffineGroup.toMatrixUnits (ZMod n) ((affineGroupMulEquiv n).symm σ) :
    Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 = _
  rw [TauCeti.AffineGroup.val_toMatrixUnits_zero_zero, coe_right_affineGroupMulEquiv_symm]

/-- `(0, 1)`-entry of the matrix corresponding to `σ : affinePermSubgroup n`. -/
theorem val_affineMatrixMulEquiv_zero_one (n : ℕ) (σ : affinePermSubgroup n) :
    ((affineMatrixMulEquiv n σ : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1 =
      (σ : Equiv.Perm (ZMod n)) 0 := by
  change (TauCeti.AffineGroup.toMatrixUnits (ZMod n) ((affineGroupMulEquiv n).symm σ) :
    Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1 = _
  rw [TauCeti.AffineGroup.val_toMatrixUnits_zero_one, left_affineGroupMulEquiv_symm, toAdd_ofAdd]

/-- `(1, 0)`-entry of the matrix corresponding to `σ : affinePermSubgroup n`. -/
theorem val_affineMatrixMulEquiv_one_zero (n : ℕ) (σ : affinePermSubgroup n) :
    ((affineMatrixMulEquiv n σ : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = 0 := by
  change (TauCeti.AffineGroup.toMatrixUnits (ZMod n) ((affineGroupMulEquiv n).symm σ) :
    Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = 0
  exact TauCeti.AffineGroup.val_toMatrixUnits_one_zero _

/-- `(1, 1)`-entry of the matrix corresponding to `σ : affinePermSubgroup n`. -/
theorem val_affineMatrixMulEquiv_one_one (n : ℕ) (σ : affinePermSubgroup n) :
    ((affineMatrixMulEquiv n σ : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod n)) 1 1 = 1 := by
  change (TauCeti.AffineGroup.toMatrixUnits (ZMod n) ((affineGroupMulEquiv n).symm σ) :
    Matrix (Fin 2) (Fin 2) (ZMod n)) 1 1 = 1
  exact TauCeti.AffineGroup.val_toMatrixUnits_one_one _

/-- Matrix entries of `affineMatrixMulEquiv` on an explicit affine permutation `affPerm a b`. -/
theorem val_affineMatrixMulEquiv_affPerm (n : ℕ) (a : (ZMod n)ˣ) (b : ZMod n) :
    ((affineMatrixMulEquiv n ⟨affPerm a b, affPerm_mem_affinePermSubgroup a b⟩ :
        (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod n)) =
      Matrix.of fun i j ↦
        match i, j with | 0, 0 => (a : ZMod n) | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [val_affineMatrixMulEquiv_zero_zero]
  · simp [val_affineMatrixMulEquiv_zero_one]
  · simp [val_affineMatrixMulEquiv_one_zero]
  · simp [val_affineMatrixMulEquiv_one_one]

/-- Inverse of `affineMatrixMulEquiv` on the image of `TauCeti.AffineGroup.toMatrixUnits`. -/
@[simp]
theorem affineMatrixMulEquiv_symm_toMatrixUnits (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    (affineMatrixMulEquiv n).symm ⟨TauCeti.AffineGroup.toMatrixUnits (ZMod n) g, ⟨g, rfl⟩⟩ =
      affineGroupMulEquiv n g := by
  apply (affineMatrixMulEquiv n).injective
  rw [MulEquiv.apply_symm_apply, affineMatrixMulEquiv_def, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  rfl

/-- Inverse evaluation of `affineMatrixMulEquiv` on any `2 × 2` matrix unit over `ZMod n` with
bottom row `(0, 1)`, using `TauCeti.AffineGroup.mem_range_toMatrixUnits_iff`. -/
theorem coe_affineMatrixMulEquiv_symm_apply (n : ℕ) (M : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ)
    (hM : (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 1 = 1) (i : ZMod n) :
    (((affineMatrixMulEquiv n).symm
        ⟨M, (TauCeti.AffineGroup.mem_range_toMatrixUnits_iff M).mpr hM⟩ :
          affinePermSubgroup n) : Equiv.Perm (ZMod n)) i =
      (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0 * i +
        (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1 := by
  obtain ⟨g, hg⟩ := (TauCeti.AffineGroup.mem_range_toMatrixUnits_iff M).mpr hM
  have hsymm :
      (affineMatrixMulEquiv n).symm
        ⟨M, (TauCeti.AffineGroup.mem_range_toMatrixUnits_iff M).mpr hM⟩ =
      affineGroupMulEquiv n g := by
    apply (affineMatrixMulEquiv n).injective
    rw [MulEquiv.apply_symm_apply, affineMatrixMulEquiv_def, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply]
    exact Subtype.ext hg.symm
  rw [hsymm, coe_affineGroupMulEquiv_apply, affPerm_apply, ← hg,
    TauCeti.AffineGroup.val_toMatrixUnits_zero_zero,
    TauCeti.AffineGroup.val_toMatrixUnits_zero_one]

/-! ### Dihedral and panmagic affine permutations -/

/-- A unit `a : (ZMod n)ˣ` is dihedral when `a = 1` or `a = -1`. -/
@[expose] def IsDihedralUnit {n : ℕ} (a : (ZMod n)ˣ) : Prop :=
  a = 1 ∨ a = -1

/-- Defining characterization of `IsDihedralUnit`. -/
theorem isDihedralUnit_def {n : ℕ} (a : (ZMod n)ˣ) : IsDihedralUnit a ↔ a = 1 ∨ a = -1 :=
  Iff.rfl

/-- Characterization of `IsDihedralUnit`. -/
theorem isDihedralUnit_iff {n : ℕ} (a : (ZMod n)ˣ) : IsDihedralUnit a ↔ a = 1 ∨ a = -1 :=
  Iff.rfl

/-- A unit `a : (ZMod n)ˣ` is panmagic when both `(a : ZMod n) - 1` and `(a : ZMod n) + 1` are
units in `ZMod n`. -/
@[expose] def IsPanmagicUnit {n : ℕ} (a : (ZMod n)ˣ) : Prop :=
  IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1)

/-- Defining characterization of `IsPanmagicUnit`. -/
theorem isPanmagicUnit_def {n : ℕ} (a : (ZMod n)ˣ) :
    IsPanmagicUnit a ↔ IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1) :=
  Iff.rfl

/-- Characterization of `IsPanmagicUnit`. -/
theorem isPanmagicUnit_iff {n : ℕ} (a : (ZMod n)ˣ) :
    IsPanmagicUnit a ↔ IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1) :=
  Iff.rfl

/-- Equivalent three-unit formulation of `IsPanmagicUnit`: `a`, `a - 1`, and `a + 1` are all
units in `ZMod n`. -/
theorem isPanmagicUnit_iff_units {n : ℕ} (a : (ZMod n)ˣ) :
    IsPanmagicUnit a ↔
      IsUnit (a : ZMod n) ∧ IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1) :=
  ⟨fun ⟨hm, hp⟩ ↦ ⟨a.isUnit, hm, hp⟩, fun ⟨_, hm, hp⟩ ↦ ⟨hm, hp⟩⟩

/-- An affine permutation `affPerm a b` is dihedral if and only if its slope satisfies
`a = 1 ∨ a = -1`. -/
theorem affPerm_mem_dihedralPermSubgroup_iff {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    affPerm a b ∈ dihedralPermSubgroup n ↔ a = 1 ∨ a = -1 := by
  rw [isDihedralPerm_iff_sub_or_add_const]
  constructor
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · refine Or.inl (Units.ext ?_)
      have h0 := hc 0
      have h1 := hc 1
      simp only [affPerm_apply, mul_zero, zero_add, sub_zero, mul_one] at h0 h1
      calc (a : ZMod n) = ((a : ZMod n) + b - 1) - b + 1 := by ring
        _ = c - b + 1 := by rw [h1]
        _ = 1 := by rw [h0]; ring
    · refine Or.inr (Units.ext ?_)
      have h0 := hc 0
      have h1 := hc 1
      simp only [affPerm_apply, mul_zero, zero_add, add_zero, mul_one] at h0 h1
      calc (a : ZMod n) = ((a : ZMod n) + b + 1) - b - 1 := by ring
        _ = c - b - 1 := by rw [h1]
        _ = -1 := by rw [h0]; ring
  · rintro (rfl | rfl)
    · exact Or.inl ⟨b, fun i ↦ by simp⟩
    · exact Or.inr ⟨b, fun i ↦ by simp⟩

/-- An affine permutation `affPerm a b` is dihedral if and only if `IsDihedralUnit a`. -/
theorem affPerm_mem_dihedralPermSubgroup_iff_isDihedralUnit {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    affPerm a b ∈ dihedralPermSubgroup n ↔ IsDihedralUnit a :=
  affPerm_mem_dihedralPermSubgroup_iff a b

/-- An affine permutation `affPerm a b` (`[NeZero n]`) is panmagic if and only if `a` is a
panmagic unit. -/
theorem isPanmagicPerm_affPerm_iff {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (b : ZMod n) :
    IsPanmagicPerm (affPerm a b) ↔ IsPanmagicUnit a := by
  rw [isPanmagicPerm_iff_injective_sub_add, isPanmagicUnit_iff]
  have hsub : (fun i : ZMod n ↦ affPerm a b i - i) = fun i ↦ ((a : ZMod n) - 1) * i + b := by
    ext i
    simp [affPerm_apply]
    ring
  have hadd : (fun i : ZMod n ↦ affPerm a b i + i) = fun i ↦ ((a : ZMod n) + 1) * i + b := by
    ext i
    simp [affPerm_apply]
    ring
  rw [hsub, hadd]
  have hunit_iff : ∀ c : ZMod n,
      Function.Injective (fun i : ZMod n ↦ c * i + b) ↔ IsUnit c := fun c ↦ by
    constructor
    · intro hinj
      exact isUnit_of_bijective_affine ((Finite.injective_iff_bijective).mp hinj)
    · rintro ⟨u, rfl⟩ i₁ i₂ h
      have hmul : (u : ZMod n) * i₁ = (u : ZMod n) * i₂ := add_right_cancel h
      have hmul' := congrArg (fun x ↦ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x) hmul
      simpa [← mul_assoc, Units.inv_mul] using hmul'
  rw [hunit_iff, hunit_iff]

/-- Three-unit formulation of `isPanmagicPerm_affPerm_iff`. -/
theorem isPanmagicPerm_affPerm_iff_units {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (b : ZMod n) :
    IsPanmagicPerm (affPerm a b) ↔
      IsUnit (a : ZMod n) ∧ IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1) :=
  (isPanmagicPerm_affPerm_iff a b).trans (isPanmagicUnit_iff_units a)

private theorem isUnit_of_existsUnique_affine {n : ℕ} [NeZero n] {c b d : ZMod n}
    (h : ∃! i : ZMod n, c * i + b = d) : IsUnit c := by
  obtain ⟨i₀, hi₀, huniq⟩ := h
  refine isUnit_of_bijective_affine (b := b)
    ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq ↦ ?_)
  have hmul : c * (i₁ - i₂) = 0 := by
    calc c * (i₁ - i₂) = (c * i₁ + b) - (c * i₂ + b) := by ring
      _ = 0 := by rw [heq, sub_self]
  have hsol : c * (i₀ + (i₁ - i₂)) + b = d := by
    calc c * (i₀ + (i₁ - i₂)) + b = (c * i₀ + b) + c * (i₁ - i₂) := by ring
      _ = d + 0 := by rw [hi₀, hmul]
      _ = d := add_zero d
  have hid : i₀ + (i₁ - i₂) = i₀ := huniq (i₀ + (i₁ - i₂)) hsol
  linear_combination hid

/-- An affine permutation `affPerm a b` (`[NeZero n]`) is magic if and only if it is panmagic. -/
theorem isMagicPerm_affPerm_iff_isPanmagicPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (b : ZMod n) :
    IsMagicPerm (affPerm a b) ↔ IsPanmagicPerm (affPerm a b) := by
  refine ⟨fun hmagic ↦ ?_, fun hpan ↦ hpan.isMagicPerm⟩
  rw [isMagicPerm_iff_unique_preimage] at hmagic
  rw [isPanmagicPerm_affPerm_iff, isPanmagicUnit_iff]
  have hsub : ∀ i : ZMod n, (affPerm a b i - i = 0) ↔ (((a : ZMod n) - 1) * i + b = 0) :=
    fun i ↦ by
      rw [affPerm_apply]
      constructor <;> intro h <;> linear_combination h
  have hadd : ∀ i : ZMod n, (affPerm a b i + i = 1) ↔ (((a : ZMod n) + 1) * i + b = 1) :=
    fun i ↦ by
      rw [affPerm_apply]
      constructor <;> intro h <;> linear_combination h
  have h1 : ∃! i : ZMod n, ((a : ZMod n) - 1) * i + b = 0 := by
    simpa only [hsub] using hmagic.1
  have h2 : ∃! i : ZMod n, ((a : ZMod n) + 1) * i + b = 1 := by
    simpa only [hadd] using hmagic.2
  exact ⟨isUnit_of_existsUnique_affine h1, isUnit_of_existsUnique_affine h2⟩

/-- In any Polya-coprime dimension (`2 ∤ n` and `3 ∤ n`), the linear permutation of slope `2` is
panmagic. -/
theorem linPerm_two_isPanmagicPerm {n : ℕ} [NeZero n] (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    IsPanmagicPerm (linPerm (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2))) := by
  rw [linPerm_def, isPanmagicPerm_affPerm_iff, isPanmagicUnit_iff]
  have hc3 : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  have hu3 : IsUnit (3 : ZMod n) := (ZMod.isUnit_iff_coprime 3 n).mpr hc3
  have hsub : ((ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2) : (ZMod n)ˣ) :
      ZMod n) - 1 = 1 := by
    rw [ZMod.coe_unitOfCoprime]
    norm_num
  have hadd : ((ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2) : (ZMod n)ˣ) :
      ZMod n) + 1 = 3 := by
    rw [ZMod.coe_unitOfCoprime]
    norm_num
  rw [hsub, hadd]
  exact ⟨isUnit_one, hu3⟩

/-- In any Polya-coprime dimension (`2 ∤ n` and `3 ∤ n`), the linear permutation of slope `3` is
panmagic. -/
theorem linPerm_three_isPanmagicPerm {n : ℕ} [NeZero n] (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    IsPanmagicPerm
      (linPerm (ZMod.unitOfCoprime 3 (Nat.prime_three.coprime_iff_not_dvd.mpr h3))) := by
  rw [linPerm_def, isPanmagicPerm_affPerm_iff, isPanmagicUnit_iff]
  have hc2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  have hu2 : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hc2
  have hsub : ((ZMod.unitOfCoprime 3 (Nat.prime_three.coprime_iff_not_dvd.mpr h3) : (ZMod n)ˣ) :
      ZMod n) - 1 = 2 := by
    rw [ZMod.coe_unitOfCoprime]
    norm_num
  have hadd : ((ZMod.unitOfCoprime 3 (Nat.prime_three.coprime_iff_not_dvd.mpr h3) : (ZMod n)ˣ) :
      ZMod n) + 1 = 2 * 2 := by
    rw [ZMod.coe_unitOfCoprime]
    norm_num
  rw [hsub, hadd]
  exact ⟨hu2, hu2.mul hu2⟩

/-- When `n ≠ 0` and `2 ∣ n ∨ 3 ∣ n`, no unit of `ZMod n` is panmagic. -/
theorem not_isPanmagicUnit_of_dvd {n : ℕ} (hn : n ≠ 0) (hdvd : 2 ∣ n ∨ 3 ∣ n)
    (a : (ZMod n)ˣ) : ¬ IsPanmagicUnit a := by
  rintro ⟨hm, hp⟩
  let _ : NeZero n := ⟨hn⟩
  let k : ℤ := ((a : ZMod n).val : ℤ)
  have hk_cast : (k : ZMod n) = (a : ZMod n) := by
    simp [k]
  have hprod_unit : IsUnit (((a : ZMod n) - 1) * (a : ZMod n) * ((a : ZMod n) + 1)) :=
    (hm.mul a.isUnit).mul hp
  have hdvd2 : (2 : ℤ) ∣ (k - 1) * k * (k + 1) := by
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · obtain ⟨q, hk2⟩ : ∃ q : ℤ, k = 2 * q := ⟨k / 2, by omega⟩
      rw [hk2]
      exact ⟨(2 * q - 1) * q * (2 * q + 1), by ring⟩
    · obtain ⟨q, hk2⟩ : ∃ q : ℤ, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      rw [hk2]
      exact ⟨q * (2 * q + 1) * (2 * q + 2), by ring⟩
  have hdvd3 : (3 : ℤ) ∣ (k - 1) * k * (k + 1) := by
    have hmod : ∃ q r : ℤ, k = 3 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
      ⟨k / 3, k % 3, by omega, by omega⟩
    obtain ⟨q, r, hkr, rfl | rfl | rfl⟩ := hmod
    · rw [hkr]
      exact ⟨(3 * q - 1) * q * (3 * q + 1), by ring⟩
    · rw [hkr]
      exact ⟨q * (3 * q + 1) * (3 * q + 2), by ring⟩
    · rw [hkr]
      exact ⟨(3 * q + 1) * (3 * q + 2) * (q + 1), by ring⟩
  have contra : ∀ {p : ℕ}, p.Prime → p ∣ n → (p : ℤ) ∣ (k - 1) * k * (k + 1) → False := by
    rintro p hp hpn ⟨q, hq⟩
    have hcast : (((a : ZMod n) - 1) * (a : ZMod n) * ((a : ZMod n) + 1)) =
        (p : ZMod n) * (q : ZMod n) := by
      rw [← hk_cast]
      have hq' := congrArg (Int.cast : ℤ → ZMod n) hq
      push_cast at hq'
      exact hq'
    rw [hcast] at hprod_unit
    have hup : IsUnit (p : ZMod n) := isUnit_of_mul_isUnit_left hprod_unit
    have hcop := (ZMod.isUnit_iff_coprime p n).mp hup
    have hpgcd := Nat.dvd_gcd (dvd_refl p) hpn
    rw [hcop.gcd_eq_one] at hpgcd
    exact hp.not_dvd_one hpgcd
  rcases hdvd with h2 | h3
  · exact contra Nat.prime_two h2 hdvd2
  · exact contra Nat.prime_three h3 hdvd3

/-- When `2 ∣ n ∨ 3 ∣ n` (`[NeZero n]`), no affine permutation `affPerm a b` is panmagic. -/
theorem not_isPanmagicPerm_affPerm_of_dvd {n : ℕ} [NeZero n] (hdvd : 2 ∣ n ∨ 3 ∣ n)
    (a : (ZMod n)ˣ) (b : ZMod n) : ¬ IsPanmagicPerm (affPerm a b) := by
  rw [isPanmagicPerm_affPerm_iff]
  exact not_isPanmagicUnit_of_dvd (NeZero.ne n) hdvd a

/-! ### Normalizer of the dihedral permutation subgroup -/

/-- The dihedral permutation subgroup `dihedralPermSubgroup n` is normal in
`affinePermSubgroup n`. -/
theorem dihedralPermSubgroup_normal_affinePermSubgroup (n : ℕ) :
    ((dihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)).Normal where
  conj_mem := by
    rintro ⟨δ, hδA⟩ hδD ⟨σ, hσA⟩
    rw [Subgroup.mem_subgroupOf] at hδD ⊢
    change σ * δ * σ⁻¹ ∈ dihedralPermSubgroup n
    obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσA
    obtain ⟨c, d, rfl⟩ := mem_affinePermSubgroup_iff.mp
      (dihedralPermSubgroup_le_affinePermSubgroup n hδD)
    have hc : c = 1 ∨ c = -1 := (affPerm_mem_dihedralPermSubgroup_iff c d).mp hδD
    rw [affPerm_mul, affPerm_inv, affPerm_mul]
    have hslope : a * c * a⁻¹ = c := by rw [mul_comm a c, mul_assoc, mul_inv_cancel, mul_one]
    rw [hslope]
    exact (affPerm_mem_dihedralPermSubgroup_iff c _).mpr hc

/-- For `3 ≤ n`, a permutation `σ` satisfies `σ D_n = D_n σ` if and only if `σ` is affine. -/
theorem mul_dihedralPermSubgroup_eq_iff {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (ZMod n)) :
    (fun δ ↦ σ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
        (fun δ ↦ δ * σ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) ↔
      σ ∈ affinePermSubgroup n := by
  constructor
  · intro heq
    have hmem : σ * shiftPerm n ∈
        (fun δ ↦ δ * σ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
      rw [← heq]
      exact ⟨shiftPerm n, shiftPerm_mem_dihedralPermSubgroup n, rfl⟩
    obtain ⟨δ, hδ, hconj⟩ := hmem
    rcases (isDihedralPerm_iff_sub_or_add_const δ).mp hδ with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hstep : ∀ i : ZMod n, σ (i + 1) = σ i + a := fun i ↦ by
        have hi := DFunLike.congr_fun hconj.symm i
        simp only [Equiv.Perm.mul_apply, shiftPerm_apply] at hi
        rw [hi]
        calc δ (σ i) = (δ (σ i) - σ i) + σ i := by ring
          _ = a + σ i := by rw [ha (σ i)]
          _ = σ i + a := add_comm a (σ i)
      let b : ZMod n := σ 0
      have hnat : ∀ k : ℕ, σ (k : ZMod n) = a * (k : ZMod n) + b := by
        intro k
        induction k with
        | zero => simp [b]
        | succ k ih =>
          rw [Nat.cast_succ, hstep, ih]
          ring
      let _ : NeZero n := ⟨by omega⟩
      refine mem_affinePermSubgroup_iff_exists_ring.mpr ⟨a, b, fun i ↦ ?_⟩
      have hval := hnat i.val
      rwa [ZMod.natCast_zmod_val] at hval
    · have hstep : ∀ i : ZMod n, σ (i + 1) = a - σ i := fun i ↦ by
        have hi := DFunLike.congr_fun hconj.symm i
        simp only [Equiv.Perm.mul_apply, shiftPerm_apply] at hi
        rw [hi]
        calc δ (σ i) = (δ (σ i) + σ i) - σ i := by ring
          _ = a - σ i := by rw [ha (σ i)]
      have htwo : σ 2 = σ 0 := by
        calc σ 2 = σ ((1 : ZMod n) + 1) := by norm_num
          _ = a - σ (0 + 1) := by rw [hstep, zero_add]
          _ = a - (a - σ 0) := by rw [hstep]
          _ = σ 0 := by ring
      have h20 : ((2 : ℕ) : ZMod n) = 0 := by
        simpa using σ.injective htwo
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact absurd (Nat.le_of_dvd (by decide) h20) (by omega)
  · intro hσ
    have hnormal := dihedralPermSubgroup_normal_affinePermSubgroup n
    have hconj : ∀ (τ : affinePermSubgroup n) (δ : Equiv.Perm (ZMod n)),
        δ ∈ dihedralPermSubgroup n → (τ : Equiv.Perm (ZMod n)) * δ * (τ : Equiv.Perm (ZMod n))⁻¹ ∈
          dihedralPermSubgroup n := fun τ δ hδ ↦ by
      have hsub : (⟨δ, dihedralPermSubgroup_le_affinePermSubgroup n hδ⟩ : affinePermSubgroup n) ∈
          (dihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) := hδ
      exact hnormal.conj_mem _ hsub τ
    ext τ
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      refine ⟨σ * δ * σ⁻¹, hconj ⟨σ, hσ⟩ δ hδ, ?_⟩
      simp [mul_assoc]
    · rintro ⟨δ, hδ, rfl⟩
      refine ⟨σ⁻¹ * δ * σ, ?_, ?_⟩
      · simpa using hconj ⟨σ⁻¹, inv_mem hσ⟩ δ hδ
      · simp [mul_assoc]

/-- For `3 ≤ n`, the normalizer of `dihedralPermSubgroup n` in `Equiv.Perm (ZMod n)` equals
`affinePermSubgroup n`. -/
theorem normalizer_dihedralPermSubgroup {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.normalizer (dihedralPermSubgroup n) = affinePermSubgroup n := by
  ext σ
  rw [← mul_dihedralPermSubgroup_eq_iff hn σ]
  constructor
  · intro hσ
    rw [Subgroup.mem_normalizer_iff] at hσ
    ext τ
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      exact ⟨σ * δ * σ⁻¹, (hσ δ).mp hδ, by simp [mul_assoc]⟩
    · rintro ⟨δ, hδ, rfl⟩
      refine ⟨σ⁻¹ * δ * σ, ?_, by simp [mul_assoc]⟩
      have hσinv : σ⁻¹ ∈ Subgroup.normalizer (dihedralPermSubgroup n) := inv_mem hσ
      rw [Subgroup.mem_normalizer_iff] at hσinv
      simpa using (hσinv δ).mp hδ
  · intro heq
    rw [Subgroup.mem_normalizer_iff]
    intro δ
    constructor
    · intro hδ
      have hmem : σ * δ ∈
          (fun x ↦ x * σ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
        rw [← heq]
        exact ⟨δ, hδ, rfl⟩
      obtain ⟨δ', hδ', h⟩ := hmem
      have h' : σ * δ * σ⁻¹ = δ' := by
        rw [← h, mul_assoc, mul_inv_cancel, mul_one]
      rwa [h']
    · intro hconj
      have hmem : (σ * δ * σ⁻¹) * σ ∈
          (fun x ↦ σ * x) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
        rw [heq]
        exact ⟨σ * δ * σ⁻¹, hconj, rfl⟩
      obtain ⟨δ', hδ', h⟩ := hmem
      have h' : σ * δ = σ * δ' := by
        simpa [mul_assoc] using h.symm
      rwa [mul_left_cancel h']

/-! ### Cardinalities -/

/-- The affine permutation subgroup on `ZMod n` (`[NeZero n]`) has cardinality `n.totient * n`. -/
theorem natCard_affinePermSubgroup {n : ℕ} [NeZero n] :
    Nat.card (affinePermSubgroup n) = n.totient * n := by
  rw [Nat.card_congr (affineGroupMulEquiv n).toEquiv.symm,
    Nat.card_congr (SemidirectProduct.equivProd), Nat.card_prod,
    Nat.card_congr (Multiplicative.toAdd), Nat.card_zmod, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, mul_comm]

/-- For `n ≠ 0`, the number of panmagic units in `(ZMod n)ˣ` equals `Nat.schemmelTotient 3 n`. -/
theorem natCard_panmagicUnits {n : ℕ} (hn : n ≠ 0) :
    Nat.card {a : (ZMod n)ˣ // IsPanmagicUnit a} = Nat.schemmelTotient 3 n :=
  (Nat.schemmelTotient_three_eq_natCard_units hn).symm

/-- For any prime `p`, the number of panmagic units in `(ZMod p)ˣ` equals `p - 3`. -/
theorem natCard_panmagicUnits_prime {p : ℕ} (hp : p.Prime) :
    Nat.card {a : (ZMod p)ˣ // IsPanmagicUnit a} = p - 3 := by
  rw [natCard_panmagicUnits hp.ne_zero, Nat.schemmelTotient_prime hp]

/-- For `[NeZero n]`, the number of affine panmagic permutations in `affinePermSubgroup n` equals
`Nat.schemmelTotient 3 n * n`. -/
theorem natCard_affinePanmagicPerm {n : ℕ} [NeZero n] :
    Nat.card {σ : affinePermSubgroup n // IsPanmagicPerm (σ : Equiv.Perm (ZMod n))} =
      Nat.schemmelTotient 3 n * n := by
  let e : {σ : affinePermSubgroup n // IsPanmagicPerm (σ : Equiv.Perm (ZMod n))} ≃
      {a : (ZMod n)ˣ // IsPanmagicUnit a} × ZMod n :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        let g := (affineGroupMulEquiv n).symm σ
        have hcoe : (σ : Equiv.Perm (ZMod n)) = affPerm g.right g.left.toAdd := by
          have hg := congrArg Subtype.val ((affineGroupMulEquiv n).apply_symm_apply σ)
          rw [coe_affineGroupMulEquiv_apply] at hg
          exact hg.symm
        ⟨⟨g.right, (isPanmagicPerm_affPerm_iff g.right g.left.toAdd).mp (hcoe ▸ hσ)⟩,
          g.left.toAdd⟩
      invFun := fun ⟨⟨a, ha⟩, b⟩ ↦
        ⟨⟨affPerm a b, affPerm_mem_affinePermSubgroup a b⟩,
          (isPanmagicPerm_affPerm_iff a b).mpr ha⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hg := congrArg Subtype.val ((affineGroupMulEquiv n).apply_symm_apply σ)
        rwa [coe_affineGroupMulEquiv_apply] at hg
      right_inv := fun ⟨⟨a, ha⟩, b⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext
          simp
        · simp }
  rw [Nat.card_congr e, Nat.card_prod, natCard_panmagicUnits (NeZero.ne n), Nat.card_zmod]

/-- Euler product formula for `Nat.card (affinePermSubgroup n)` over any characteristic-zero
field `R`. -/
theorem cast_natCard_affinePermSubgroup_eq_mul_prod {R : Type*} [Field R] [CharZero R]
    {n : ℕ} [NeZero n] :
    (Nat.card (affinePermSubgroup n) : R) =
      ((n : R) * ∏ p ∈ n.primeFactors, (1 - (1 : R) / (p : R))) * (n : R) := by
  rw [natCard_affinePermSubgroup, Nat.cast_mul, ← Nat.schemmelTotient_one_left,
    Nat.cast_schemmelTotient_eq_mul_prod (R := R) 1 n,
    ite_eq_left (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).one_lt.le), Nat.cast_one]

/-- Euler product formula for the number of panmagic units in `(ZMod n)ˣ` over any
characteristic-zero field `R`. -/
theorem cast_natCard_panmagicUnits_eq_mul_prod {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {a : (ZMod n)ˣ // IsPanmagicUnit a} : R) =
      if ∀ p ∈ n.primeFactors, 3 ≤ p then
        (n : R) * ∏ p ∈ n.primeFactors, (1 - (3 : R) / (p : R))
      else 0 := by
  rw [natCard_panmagicUnits hn, Nat.cast_schemmelTotient_eq_mul_prod (R := R) 3 n]
  norm_num

end Papers.arxiv_2606_22221
