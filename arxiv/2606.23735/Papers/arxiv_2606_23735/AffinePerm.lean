module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Units
public import Papers.arxiv_2606_23735.DihedralMagic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient
import Mathlib.Tactic.LinearCombination

/-!
# Affine Permutations, Thompson's Witness, and Pólya's Theorem over $\mathbb{Z}/n\mathbb{Z}$

This module formalizes Pólya's panmagic existence theorem (`\label{prelim}`), Thompson's
permutation $\psi = \pi_{-2, 3}$ on `ZMod 5` (`\eqref{psiD5}`), and the group $\mathrm{Aff}(
\mathbb{Z}_n)$ of affine permutations (`\label{Affine}`, `\label{pia}`, `\eqref{GAmod}`,
`\label{AfPmag}`) from Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic permutations from
the Post coset theorem* (`arXiv:2606.23735`).

## Main declarations

- **Pólya dimensions**: `Papers.«arxiv-2606.23735».IsPolyaDim`,
  `Papers.«arxiv-2606.23735».IsPolyaDim.five_le`, `Papers.«arxiv-2606.23735».IsPolyaDim.odd`,
  `Papers.«arxiv-2606.23735».IsPolyaDim.neZero`, `Papers.«arxiv-2606.23735».isPolyaDim_five`.
- **Affine permutations and $\mathrm{Aff}(\mathbb{Z}_n)$**:
  - `Papers.«arxiv-2606.23735».affinePerm`, `Papers.«arxiv-2606.23735».linearPerm`,
    `Papers.«arxiv-2606.23735».affinePermSubgroup`,
    `Papers.«arxiv-2606.23735».natCard_affinePermSubgroup`,
    `Papers.«arxiv-2606.23735».affineGroupMulEquiv`, `Papers.«arxiv-2606.23735».slopeHom`,
    `Papers.«arxiv-2606.23735».affineMatrixHom`.
  - `Papers.«arxiv-2606.23735».thompsonPerm`,
    `Papers.«arxiv-2606.23735».thompsonPerm_smul_dihedralPermSubgroup`,
    `Papers.«arxiv-2606.23735».closure_thompsonPerm_flipPerm_shiftPerm`.
- **Dihedral and panmagic slope criteria and Pólya's theorem**:
  - `Papers.«arxiv-2606.23735».IsDihedralUnit`, `Papers.«arxiv-2606.23735».IsPanmagicUnit`,
    `Papers.«arxiv-2606.23735».affinePerm_mem_dihedralPermSubgroup_iff`,
    `Papers.«arxiv-2606.23735».isPanmagicPerm_affinePerm_iff`,
    `Papers.«arxiv-2606.23735».isMagicPerm_affinePerm_iff_isPanmagicPerm`,
    `Papers.«arxiv-2606.23735».exists_isPanmagicPerm_iff`,
    `Papers.«arxiv-2606.23735».exists_affine_isPanmagicPerm_iff`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`):
  - Section 2 (`\label{prelim}`, lines 208–211): `IsPolyaDim`, `isPolyaDim_five`,
    `exists_isPanmagicPerm_iff`.
  - Section 3 (`\eqref{psiD5}`, lines 235–240): `thompsonPerm`, `flipPerm_mul_thompsonPerm`,
    `shiftPerm_mul_thompsonPerm`, `thompsonPerm_sq`.
  - Section 4 (`\label{Affine}`, `\label{pia}`, `\eqref{GAmod}`, `\label{AfPmag}`, lines 273–301):
    `affinePerm`, `linearPerm`, `affinePermSubgroup`,
    `closure_linearPerm_union_dihedralPermSubgroup`, `natCard_affinePermSubgroup`,
    `affineGroupMulEquiv`, `slopeHom`, `affineMatrixHom`,
    `thompsonPerm_smul_dihedralPermSubgroup`, `closure_thompsonPerm_flipPerm_shiftPerm`,
    `IsDihedralUnit`, `IsPanmagicUnit`, `affinePerm_mem_dihedralPermSubgroup_iff`,
    `isPanmagicPerm_affinePerm_iff`, `isMagicPerm_affinePerm_iff_isPanmagicPerm`,
    `exists_affine_isPanmagicPerm_iff`.
-/

public section

namespace Papers.arxiv_2606_23735

open scoped Matrix Pointwise

section PolyaDim

/-- A positive integer $n$ is a Pólya dimension when $n > 1$, $2 \nmid n$, and $3 \nmid n$. -/
def IsPolyaDim (n : ℕ) : Prop := 1 < n ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n

theorem isPolyaDim_def (n : ℕ) : IsPolyaDim n = (1 < n ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n) := by rfl

@[simp, grind =] theorem isPolyaDim_iff {n : ℕ} : IsPolyaDim n ↔ 1 < n ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  rfl

/-- Every Pólya dimension is at least $5$. -/
theorem IsPolyaDim.five_le {n : ℕ} (h : IsPolyaDim n) : 5 ≤ n := by
  rw [isPolyaDim_iff] at h
  omega

/-- Every Pólya dimension is odd. -/
theorem IsPolyaDim.odd {n : ℕ} (h : IsPolyaDim n) : Odd n :=
  Nat.not_even_iff_odd.mp fun heven ↦ (isPolyaDim_iff.mp h).2.1 heven.two_dvd

/-- Every Pólya dimension is nonzero. -/
theorem IsPolyaDim.neZero {n : ℕ} (h : IsPolyaDim n) : NeZero n :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide : 0 < 5) h.five_le)⟩

/-- $n = 5$ is the smallest Pólya dimension. -/
theorem isPolyaDim_five : IsPolyaDim 5 := by
  rw [isPolyaDim_iff]
  omega

end PolyaDim

section AffinePerm

/-- The affine permutation $\pi_{a, b}$ on `ZMod n` sending $x \mapsto ax + b$ for a unit slope
$a \in (\mathbb{Z}/n\mathbb{Z})^\times$ and translation $b \in \mathbb{Z}/n\mathbb{Z}$. -/
def affinePerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) : Equiv.Perm (ZMod n) where
  toFun x := (a : ZMod n) * x + b
  invFun y := (↑a⁻¹ : ZMod n) * (y - b)
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv y := by
    dsimp only
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

theorem affinePerm_def {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    affinePerm a b =
      { toFun := fun x ↦ (a : ZMod n) * x + b
        invFun := fun y ↦ (↑a⁻¹ : ZMod n) * (y - b)
        left_inv := fun x ↦ by
          dsimp only
          rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
        right_inv := fun y ↦ by
          dsimp only
          rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel] } := by exact rfl

@[simp, grind =] theorem affinePerm_apply {n : ℕ} (a : (ZMod n)ˣ) (b x : ZMod n) :
    affinePerm a b x = (a : ZMod n) * x + b := by exact rfl

@[simp] theorem affinePerm_one_zero {n : ℕ} : affinePerm (1 : (ZMod n)ˣ) 0 = 1 := by
  ext x; simp

@[simp] theorem affinePerm_mul_affinePerm {n : ℕ} (a a' : (ZMod n)ˣ) (b b' : ZMod n) :
    affinePerm a b * affinePerm a' b' = affinePerm (a * a') ((a : ZMod n) * b' + b) := by
  ext x
  simp only [Equiv.Perm.mul_apply, affinePerm_apply, Units.val_mul]
  ring

@[simp] theorem affinePerm_inv {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    (affinePerm a b)⁻¹ = affinePerm a⁻¹ (-(↑a⁻¹ : ZMod n) * b) := by
  ext y
  change (↑a⁻¹ : ZMod n) * (y - b) = (↑a⁻¹ : ZMod n) * y + -(↑a⁻¹ : ZMod n) * b
  ring

/-- The linear permutation $\pi_a = \pi_{a, 0}$ on `ZMod n` sending $x \mapsto ax$. -/
def linearPerm {n : ℕ} (a : (ZMod n)ˣ) : Equiv.Perm (ZMod n) := affinePerm a 0

theorem linearPerm_def {n : ℕ} (a : (ZMod n)ˣ) : linearPerm a = affinePerm a 0 := by exact rfl

@[simp, grind =] theorem linearPerm_apply {n : ℕ} (a : (ZMod n)ˣ) (x : ZMod n) :
    linearPerm a x = (a : ZMod n) * x := by simp [linearPerm_def]

@[simp] theorem linearPerm_one {n : ℕ} : linearPerm (1 : (ZMod n)ˣ) = 1 := by
  rw [linearPerm_def, affinePerm_one_zero]

@[simp] theorem linearPerm_mul {n : ℕ} (a a' : (ZMod n)ˣ) :
    linearPerm a * linearPerm a' = linearPerm (a * a') := by simp [linearPerm_def]

@[simp] theorem linearPerm_inv {n : ℕ} (a : (ZMod n)ˣ) : (linearPerm a)⁻¹ = linearPerm a⁻¹ := by
  simp [linearPerm_def]

@[simp] theorem linearPerm_pow {n : ℕ} (a : (ZMod n)ˣ) (k : ℕ) :
    linearPerm a ^ k = linearPerm (a ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, linearPerm_mul, ← pow_succ]

@[simp] theorem linearPerm_zpow {n : ℕ} (a : (ZMod n)ˣ) (k : ℤ) :
    linearPerm a ^ k = linearPerm (a ^ k) := by
  cases k with
  | ofNat k => simp [linearPerm_pow]
  | negSucc k => simp [zpow_negSucc, linearPerm_pow]

/-- Factorization $\pi_{a, b} = \kappa^b \pi_a$ for $n \neq 0$. -/
theorem affinePerm_eq_shiftPerm_pow_mul_linearPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ)
    (b : ZMod n) : affinePerm a b = shiftPerm n ^ b.val * linearPerm a := by
  ext x; simp

/-- Factorization $\kappa^k \pi_a = \pi_{a, k}$ for any $k \in \mathbb{Z}$. -/
theorem shiftPerm_zpow_mul_linearPerm {n : ℕ} (k : ℤ) (a : (ZMod n)ˣ) :
    shiftPerm n ^ k * linearPerm a = affinePerm a (k : ZMod n) := by
  ext x; simp

/-- `flipPerm n` is the affine permutation $\pi_{-1, 1}$. -/
theorem flipPerm_eq_affinePerm (n : ℕ) : flipPerm n = affinePerm (-1) 1 := by
  ext x; simp [sub_eq_neg_add]

/-- `shiftPerm n` is the affine permutation $\pi_{1, 1}$. -/
theorem shiftPerm_eq_affinePerm (n : ℕ) : shiftPerm n = affinePerm 1 1 := by
  ext x; simp

/-- Commutation relation $\pi_a \phi = \kappa^{a - 1} \phi \pi_a$ for $n \neq 0$. -/
theorem linearPerm_mul_flipPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    linearPerm a * flipPerm n =
      shiftPerm n ^ ((a : ZMod n) - 1).val * flipPerm n * linearPerm a := by
  ext x
  simp only [Equiv.Perm.mul_apply, flipPerm_apply, linearPerm_apply, shiftPerm_pow_apply,
    ZMod.natCast_zmod_val]
  ring

/-- Commutation relation $\pi_a \kappa = \kappa^a \pi_a$ for $n \neq 0$. -/
theorem linearPerm_mul_shiftPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    linearPerm a * shiftPerm n = shiftPerm n ^ (a : ZMod n).val * linearPerm a := by
  ext x
  simp only [Equiv.Perm.mul_apply, shiftPerm_apply, linearPerm_apply, shiftPerm_pow_apply,
    ZMod.natCast_zmod_val]
  ring

/-- Parameter injectivity of `affinePerm`: $\pi_{a, b} = \pi_{a', b'} \iff a = a' \wedge b = b'$. -/
@[simp] theorem affinePerm_eq_affinePerm_iff {n : ℕ} {a a' : (ZMod n)ˣ} {b b' : ZMod n} :
    affinePerm a b = affinePerm a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have h0 : affinePerm a b 0 = affinePerm a' b' 0 := DFunLike.congr_fun h 0
  have h1 : affinePerm a b 1 = affinePerm a' b' 1 := DFunLike.congr_fun h 1
  simp only [affinePerm_apply, mul_zero, zero_add, mul_one] at h0 h1
  subst h0
  exact ⟨Units.ext (add_right_cancel h1), rfl⟩

@[simp] theorem linearPerm_eq_linearPerm_iff {n : ℕ} {a a' : (ZMod n)ˣ} :
    linearPerm a = linearPerm a' ↔ a = a' := by simp [linearPerm_def]

/-- The subgroup $\mathrm{Aff}(\mathbb{Z}_n) \le \mathrm{Perm}(\mathbb{Z}/n\mathbb{Z})$ of affine
permutations $x \mapsto ax + b$. -/
def affinePermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) where
  carrier := {σ | ∃ (a : (ZMod n)ˣ) (b : ZMod n), σ = affinePerm a b}
  one_mem' := ⟨1, 0, affinePerm_one_zero.symm⟩
  mul_mem' := fun ⟨a, b, ha⟩ ⟨a', b', ha'⟩ ↦
    ⟨a * a', (a : ZMod n) * b' + b, by rw [ha, ha', affinePerm_mul_affinePerm]⟩
  inv_mem' := fun ⟨a, b, ha⟩ ↦ ⟨a⁻¹, -(↑a⁻¹ : ZMod n) * b, by rw [ha, affinePerm_inv]⟩

@[simp, grind =] theorem mem_affinePermSubgroup_iff {n : ℕ} {σ : Equiv.Perm (ZMod n)} :
    σ ∈ affinePermSubgroup n ↔ ∃ (a : (ZMod n)ˣ) (b : ZMod n), σ = affinePerm a b := by rfl

theorem affinePerm_mem_affinePermSubgroup {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    affinePerm a b ∈ affinePermSubgroup n := by
  rw [mem_affinePermSubgroup_iff]
  exact ⟨a, b, rfl⟩

theorem linearPerm_mem_affinePermSubgroup {n : ℕ} (a : (ZMod n)ˣ) :
    linearPerm a ∈ affinePermSubgroup n := by
  rw [linearPerm_def]
  exact affinePerm_mem_affinePermSubgroup a 0

/-- Every dihedral permutation on `ZMod n` is affine: $D_n \le \mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem dihedralPermSubgroup_le_affinePermSubgroup (n : ℕ) :
    dihedralPermSubgroup n ≤ affinePermSubgroup n := by
  rw [dihedralPermSubgroup_def, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact flipPerm_eq_affinePerm n ▸ affinePerm_mem_affinePermSubgroup (-1) 1
  · exact shiftPerm_eq_affinePerm n ▸ affinePerm_mem_affinePermSubgroup 1 1

/-- Linear permutations together with $D_n$ generate $\mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem closure_linearPerm_union_dihedralPermSubgroup (n : ℕ) :
    Subgroup.closure
      (Set.range (linearPerm (n := n)) ∪
        (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) =
      affinePermSubgroup n := by
  refine le_antisymm ?_ fun _ hmem ↦ ?_
  · rw [Subgroup.closure_le, Set.union_subset_iff]
    exact ⟨fun _ ⟨a, ha⟩ ↦ ha ▸ linearPerm_mem_affinePermSubgroup a,
      dihedralPermSubgroup_le_affinePermSubgroup n⟩
  · rcases mem_affinePermSubgroup_iff.mp hmem with ⟨a, b, rfl⟩
    have hfac : affinePerm a b = shiftPerm n ^ (ZMod.cast b : ℤ) * linearPerm a := by
      rw [shiftPerm_zpow_mul_linearPerm, ZMod.intCast_zmod_cast]
    rw [hfac]
    exact mul_mem
      (Subgroup.subset_closure
        (Or.inr (zpow_mem (shiftPerm_mem_dihedralPermSubgroup n) (ZMod.cast b : ℤ))))
      (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩))

/-- For $n \neq 0$, `affinePermSubgroup n` has cardinality $\varphi(n) n$. -/
theorem natCard_affinePermSubgroup (n : ℕ) [NeZero n] :
    Nat.card (affinePermSubgroup n) = n.totient * n := by
  have e : (ZMod n)ˣ × ZMod n ≃ affinePermSubgroup n :=
    Equiv.ofBijective (fun p ↦ ⟨affinePerm p.1 p.2, affinePerm_mem_affinePermSubgroup p.1 p.2⟩)
      ⟨fun ⟨a, b⟩ ⟨a', b'⟩ h ↦
        let ⟨ha, hb⟩ := affinePerm_eq_affinePerm_iff.mp (congrArg Subtype.val h)
        Prod.ext ha hb,
       fun ⟨σ, hσ⟩ ↦
        let ⟨a, b, hEq⟩ := mem_affinePermSubgroup_iff.mp hσ
        ⟨(a, b), Subtype.ext hEq.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.card_zmod]

/-- Canonical group isomorphism `TauCeti.AffineGroup (ZMod n) ≃* affinePermSubgroup n`. -/
def affineGroupMulEquiv (n : ℕ) : TauCeti.AffineGroup (ZMod n) ≃* affinePermSubgroup n where
  toFun g := ⟨affinePerm g.right g.left.toAdd, affinePerm_mem_affinePermSubgroup _ _⟩
  invFun σ :=
    let u : ZMod n := (σ : Equiv.Perm (ZMod n)) 1 - (σ : Equiv.Perm (ZMod n)) 0
    let v : ZMod n := ((σ⁻¹ : affinePermSubgroup n) : Equiv.Perm (ZMod n)) 1 -
      ((σ⁻¹ : affinePermSubgroup n) : Equiv.Perm (ZMod n)) 0
    have huv : u * v = 1 := by
      obtain ⟨a, b, hσ⟩ := mem_affinePermSubgroup_iff.mp σ.2
      have hi : ((σ⁻¹ : affinePermSubgroup n) : Equiv.Perm (ZMod n)) = (affinePerm a b)⁻¹ := by
        rw [Subgroup.coe_inv, hσ]
      simp [u, v, hσ, hi]
    SemidirectProduct.mk (Multiplicative.ofAdd ((σ : Equiv.Perm (ZMod n)) 0))
      ⟨u, v, huv, mul_comm v u ▸ huv⟩
  left_inv g := SemidirectProduct.ext
    (Multiplicative.ext (by
      change affinePerm g.right g.left.toAdd 0 = g.left.toAdd
      simp))
    (Units.ext (by
      change affinePerm g.right g.left.toAdd 1 - affinePerm g.right g.left.toAdd 0 = g.right
      simp))
  right_inv σ := by
    obtain ⟨a, b, hσ⟩ := mem_affinePermSubgroup_iff.mp σ.2
    exact Subtype.ext (Equiv.ext fun x ↦ by simp [hσ])
  map_mul' g h := Subtype.ext <| by
    change affinePerm (g * h).right (g * h).left.toAdd =
      affinePerm g.right g.left.toAdd * affinePerm h.right h.left.toAdd
    rw [affinePerm_mul_affinePerm]
    congr 1
    simp [SemidirectProduct.mul_left, add_comm]

@[simp] theorem coe_affineGroupMulEquiv_apply {n : ℕ} (g : TauCeti.AffineGroup (ZMod n)) :
    (affineGroupMulEquiv n g : Equiv.Perm (ZMod n)) = affinePerm g.right g.left.toAdd := by rfl

/-- The slope homomorphism $\mathrm{Aff}(\mathbb{Z}_n) \to (\mathbb{Z}/n\mathbb{Z})^\times$
sending $\pi_{a, b}$ to its unit slope $a$. -/
def slopeHom (n : ℕ) : affinePermSubgroup n →* (ZMod n)ˣ :=
  SemidirectProduct.rightHom.comp (affineGroupMulEquiv n).symm.toMonoidHom

theorem slopeHom_def (n : ℕ) :
    slopeHom n = SemidirectProduct.rightHom.comp (affineGroupMulEquiv n).symm.toMonoidHom := by
  rfl

@[simp] theorem slopeHom_affinePerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n)
    (h : affinePerm a b ∈ affinePermSubgroup n) :
    slopeHom n ⟨affinePerm a b, h⟩ = a := by
  ext
  change affinePerm a b 1 - affinePerm a b 0 = (a : ZMod n)
  simp

@[simp] theorem slopeHom_linearPerm {n : ℕ} (a : (ZMod n)ˣ)
    (h : linearPerm a ∈ affinePermSubgroup n) :
    slopeHom n ⟨linearPerm a, h⟩ = a := by
  dsimp only [linearPerm] at h ⊢
  exact slopeHom_affinePerm a 0 h

/-- The slope homomorphism `slopeHom n` is surjective for every $n \in \mathbb{N}$. -/
theorem slopeHom_surjective (n : ℕ) : Function.Surjective (slopeHom n) :=
  fun a ↦ ⟨⟨affinePerm a 0, affinePerm_mem_affinePermSubgroup a 0⟩, slopeHom_affinePerm a 0 _⟩

/-- Upper-triangular $2 \times 2$ matrix representation of $\mathrm{Aff}(\mathbb{Z}_n)$. -/
def affineMatrixHom (n : ℕ) : affinePermSubgroup n →* Matrix (Fin 2) (Fin 2) (ZMod n) where
  toFun σ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then (slopeHom n σ : ZMod n) else (σ : Equiv.Perm (ZMod n)) 0
    else if j = 0 then 0 else 1
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' σ τ := by
    obtain ⟨a, b, hσ⟩ := mem_affinePermSubgroup_iff.mp σ.2
    obtain ⟨a', b', hτ⟩ := mem_affinePermSubgroup_iff.mp τ.2
    have hσ' : σ = ⟨affinePerm a b, affinePerm_mem_affinePermSubgroup a b⟩ := Subtype.ext hσ
    have hτ' : τ = ⟨affinePerm a' b', affinePerm_mem_affinePermSubgroup a' b'⟩ := Subtype.ext hτ
    have hmul : σ * τ = ⟨affinePerm (a * a') ((a : ZMod n) * b' + b),
        affinePerm_mem_affinePermSubgroup _ _⟩ := by
      rw [hσ', hτ']
      exact Subtype.ext (affinePerm_mul_affinePerm a a' b b')
    ext i j
    rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hσ', hτ']

@[simp] theorem affineMatrixHom_affinePerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n)
    (h : affinePerm a b ∈ affinePermSubgroup n) :
    affineMatrixHom n ⟨affinePerm a b, h⟩ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then if j = 0 then (a : ZMod n) else b else if j = 0 then 0 else 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affineMatrixHom]

/-- `affineMatrixHom n` is injective for every $n \in \mathbb{N}$. -/
theorem affineMatrixHom_injective (n : ℕ) : Function.Injective (affineMatrixHom n) := by
  intro σ τ h
  obtain ⟨a, b, hσ⟩ := mem_affinePermSubgroup_iff.mp σ.2
  obtain ⟨a', b', hτ⟩ := mem_affinePermSubgroup_iff.mp τ.2
  have hσ' : σ = ⟨affinePerm a b, affinePerm_mem_affinePermSubgroup a b⟩ := Subtype.ext hσ
  have hτ' : τ = ⟨affinePerm a' b', affinePerm_mem_affinePermSubgroup a' b'⟩ := Subtype.ext hτ
  rw [hσ', hτ'] at h ⊢
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [affineMatrixHom_affinePerm, Matrix.of_apply, ↓reduceIte, one_ne_zero] at h00 h01
  exact Subtype.ext (by rw [Units.ext h00, h01])

/-- Thompson's panmagic permutation $\psi = \pi_{-2, 3}$ on `ZMod 5` sending $i \mapsto 3 - 2i$. -/
def thompsonPerm : Equiv.Perm (ZMod 5) := affinePerm (-ZMod.unitOfCoprime 2 (by decide)) 3

theorem thompsonPerm_def :
    thompsonPerm = affinePerm (-ZMod.unitOfCoprime 2 (by decide)) 3 := by exact rfl

@[simp, grind =] theorem thompsonPerm_apply (i : ZMod 5) : thompsonPerm i = 3 - 2 * i := by
  rw [thompsonPerm_def, affinePerm_apply, Units.val_neg, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
  ring

/-- Dihedral flip commutation relation $\phi \psi = \psi \phi \kappa$ on `ZMod 5`. -/
theorem flipPerm_mul_thompsonPerm :
    flipPerm 5 * thompsonPerm = thompsonPerm * flipPerm 5 * shiftPerm 5 := by
  ext i
  simp only [Equiv.Perm.mul_apply, flipPerm_apply, thompsonPerm_apply, shiftPerm_apply]
  have h5 : (5 : ZMod 5) = 0 := rfl
  linear_combination -h5

/-- Cyclic shift commutation relation $\kappa \psi = \psi \kappa^2$ on `ZMod 5`. -/
theorem shiftPerm_mul_thompsonPerm :
    shiftPerm 5 * thompsonPerm = thompsonPerm * shiftPerm 5 ^ 2 := by
  ext i
  simp only [Equiv.Perm.mul_apply, shiftPerm_apply, thompsonPerm_apply, shiftPerm_pow_apply,
    Nat.cast_ofNat]
  have h5 : (5 : ZMod 5) = 0 := rfl
  linear_combination h5

/-- Squaring relation $\psi^2 = \phi \kappa^4$ on `ZMod 5`. -/
theorem thompsonPerm_sq : thompsonPerm ^ 2 = flipPerm 5 * shiftPerm 5 ^ 4 := by
  ext i
  simp only [sq, Equiv.Perm.mul_apply, thompsonPerm_apply, flipPerm_apply, shiftPerm_pow_apply,
    Nat.cast_ofNat]
  have h5 : (5 : ZMod 5) = 0 := rfl
  linear_combination h5 * i

/-- Left coset equality $\psi D_5 = \pi_{-2} D_5$ in `Equiv.Perm (ZMod 5)`. -/
theorem thompsonPerm_smul_dihedralPermSubgroup :
    thompsonPerm • (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) =
      linearPerm (-ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5) : (ZMod 5)ˣ) •
        (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) := by
  let u : (ZMod 5)ˣ := -ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
  have hrel : thompsonPerm = linearPerm u * shiftPerm 5 := by
    ext i
    simp only [thompsonPerm_apply, Equiv.Perm.mul_apply, shiftPerm_apply, linearPerm_apply, u,
      Units.val_neg, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    have h5 : (5 : ZMod 5) = 0 := rfl
    linear_combination h5
  rw [hrel, mul_smul]
  congr 1
  ext σ
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
  exact mul_mem_cancel_left (inv_mem (shiftPerm_mem_dihedralPermSubgroup 5))

/-- Post cover identity $\langle \psi, \phi, \kappa \rangle = \mathrm{Aff}(\mathbb{Z}_5)$. -/
theorem closure_thompsonPerm_flipPerm_shiftPerm :
    Subgroup.closure {thompsonPerm, flipPerm 5, shiftPerm 5} = affinePermSubgroup 5 := by
  let K := Subgroup.closure ({thompsonPerm, flipPerm 5, shiftPerm 5} : Set (Equiv.Perm (ZMod 5)))
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact thompsonPerm_def ▸ affinePerm_mem_affinePermSubgroup _ _
    · exact flipPerm_eq_affinePerm 5 ▸ affinePerm_mem_affinePermSubgroup _ _
    · exact shiftPerm_eq_affinePerm 5 ▸ affinePerm_mem_affinePermSubgroup _ _
  · intro σ hσ
    rcases mem_affinePermSubgroup_iff.mp hσ with ⟨a, b, rfl⟩
    let u : (ZMod 5)ˣ := -ZMod.unitOfCoprime 2 (by decide)
    have hψ : thompsonPerm ∈ K := Subgroup.subset_closure (by simp)
    have hκ : shiftPerm 5 ∈ K := Subgroup.subset_closure (by simp)
    have hlin_u : linearPerm u ∈ K := by
      have heq : linearPerm u = (shiftPerm 5 ^ 3)⁻¹ * thompsonPerm := by
        rw [thompsonPerm_def, affinePerm_eq_shiftPerm_pow_mul_linearPerm u 3]
        have hval : (3 : ZMod 5).val = 3 := rfl
        rw [hval, inv_mul_cancel_left]
      exact heq ▸ mul_mem (inv_mem (pow_mem hκ 3)) hψ
    have hu_gen : ∀ x : (ZMod 5)ˣ, ∃ m : Fin 4, u ^ m.val = x := by decide
    obtain ⟨m, rfl⟩ := hu_gen a
    rw [affinePerm_eq_shiftPerm_pow_mul_linearPerm, ← linearPerm_pow]
    exact mul_mem (pow_mem hκ b.val) (pow_mem hlin_u m.val)

/-- A unit $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ is dihedral when $a = \pm 1$ in `ZMod n`. -/
def IsDihedralUnit {n : ℕ} (a : (ZMod n)ˣ) : Prop := (a : ZMod n) = 1 ∨ (a : ZMod n) = -1

theorem isDihedralUnit_def {n : ℕ} (a : (ZMod n)ˣ) :
    IsDihedralUnit a = ((a : ZMod n) = 1 ∨ (a : ZMod n) = -1) := by rfl

@[simp, grind =] theorem isDihedralUnit_iff {n : ℕ} {a : (ZMod n)ˣ} :
    IsDihedralUnit a ↔ (a : ZMod n) = 1 ∨ (a : ZMod n) = -1 := by rfl

/-- A unit $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ is panmagic when $a \pm 1$ are units. -/
def IsPanmagicUnit {n : ℕ} (a : (ZMod n)ˣ) : Prop :=
  IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1)

theorem isPanmagicUnit_def {n : ℕ} (a : (ZMod n)ˣ) :
    IsPanmagicUnit a = (IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1)) := by rfl

@[simp, grind =] theorem isPanmagicUnit_iff {n : ℕ} {a : (ZMod n)ˣ} :
    IsPanmagicUnit a ↔ IsUnit ((a : ZMod n) - 1) ∧ IsUnit ((a : ZMod n) + 1) := by rfl

/-- A unit $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ is panmagic iff $a^2 - 1$ is a unit. -/
theorem isPanmagicUnit_iff_isUnit_sq_sub_one {n : ℕ} {a : (ZMod n)ˣ} :
    IsPanmagicUnit a ↔ IsUnit ((a : ZMod n) ^ 2 - 1) := by
  have hsq : (a : ZMod n) ^ 2 - 1 = ((a : ZMod n) - 1) * ((a : ZMod n) + 1) := by ring
  rw [isPanmagicUnit_iff, hsq, IsUnit.mul_iff]

/-- For $n \neq 0$, $\pi_{a, b} \in D_n$ if and only if $a$ is a dihedral unit ($a = \pm 1$). -/
theorem affinePerm_mem_dihedralPermSubgroup_iff {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} : affinePerm a b ∈ dihedralPermSubgroup n ↔ IsDihedralUnit a := by
  rw [mem_dihedralPermSubgroup_iff, isDihedralUnit_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩)
    · have hpow : shiftPerm n ^ k = affinePerm 1 (k : ZMod n) := by
        simpa using shiftPerm_zpow_mul_linearPerm (k : ℤ) (1 : (ZMod n)ˣ)
      rw [hpow, affinePerm_eq_affinePerm_iff] at hk
      exact Or.inl (by rw [hk.1, Units.val_one])
    · have hflip : flipPerm n * shiftPerm n ^ k = affinePerm (-1) (1 - (k : ZMod n)) := by
        ext x
        simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, flipPerm_apply, affinePerm_apply,
          Units.val_neg, Units.val_one]
        ring
      rw [hflip, affinePerm_eq_affinePerm_iff] at hk
      exact Or.inr (by rw [hk.1, Units.val_neg, Units.val_one])
  · rintro (ha | ha)
    · obtain rfl : a = 1 := Units.ext ha
      exact Or.inl ⟨b.val, ZMod.val_lt b, Equiv.ext fun x ↦ by simp⟩
    · obtain rfl : a = -1 := Units.ext ha
      refine Or.inr ⟨(1 - b).val, ZMod.val_lt (1 - b), ?_⟩
      ext x
      simp only [affinePerm_apply, Units.val_neg, Units.val_one, Equiv.Perm.mul_apply,
        shiftPerm_pow_apply, flipPerm_apply, ZMod.natCast_zmod_val]
      ring

private lemma bijective_mul_add_iff_isUnit {n : ℕ} (c b : ZMod n) :
    Function.Bijective (fun i : ZMod n ↦ c * i + b) ↔ IsUnit c := by
  have hcomp : (fun i : ZMod n ↦ c * i + b) = Equiv.addRight b ∘ fun i : ZMod n ↦ c * i := rfl
  rw [hcomp, (Equiv.addRight b).comp_bijective]
  refine ⟨fun hb ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hb.2 1
    exact ⟨⟨c, d, hd, mul_comm c d ▸ hd⟩, rfl⟩
  · have hfn : (fun i : ZMod n ↦ c * i) = linearPerm u := by
      ext i
      rw [← hu, linearPerm_apply]
    rw [hfn]
    exact (linearPerm u).bijective

/-- For $n \neq 0$, $\pi_{a, b}$ is panmagic if and only if $a$ is a panmagic unit. -/
theorem isPanmagicPerm_affinePerm_iff {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} {b : ZMod n} :
    IsPanmagicPerm (affinePerm a b) ↔ IsPanmagicUnit a := by
  rw [isPanmagicPerm_iff_bijective_add_and_sub, isPanmagicUnit_iff]
  have hadd : (fun i : ZMod n ↦ affinePerm a b i + i) =
      fun i : ZMod n ↦ ((a : ZMod n) + 1) * i + b := by
    ext i
    simp only [affinePerm_apply]
    ring
  have hsub : (fun i : ZMod n ↦ affinePerm a b i - i) =
      fun i : ZMod n ↦ ((a : ZMod n) - 1) * i + b := by
    ext i
    simp only [affinePerm_apply]
    ring
  rw [hadd, hsub, bijective_mul_add_iff_isUnit, bijective_mul_add_iff_isUnit, and_comm]

/-- For $n \neq 0$, an affine permutation $\pi_{a, b}$ is magic if and only if it is panmagic. -/
theorem isMagicPerm_affinePerm_iff_isPanmagicPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} : IsMagicPerm (affinePerm a b) ↔ IsPanmagicPerm (affinePerm a b) := by
  refine ⟨fun h ↦ ?_, IsPanmagicPerm.isMagicPerm⟩
  rw [isMagicPerm_iff_card_fixed_and_flipped] at h
  rw [isPanmagicPerm_affinePerm_iff, isPanmagicUnit_iff]
  have hfix : Nat.card {i : ZMod n // (a : ZMod n) * i + b = i} = 1 :=
    Nat.card_eq_fintype_card.trans h.1
  have hu_sub : IsUnit ((a : ZMod n) - 1) :=
    (ZMod.natCard_affine_fixed_eq_one_iff (NeZero.ne n) (a : ZMod n) b).mp hfix
  have hflip_eq : ∀ i : ZMod n,
      (affinePerm a b i = flipPerm n i) ↔ (-(a : ZMod n)) * i + (1 - b) = i := fun i ↦ by
    simp only [affinePerm_apply, flipPerm_apply]
    exact ⟨fun hi ↦ by linear_combination -hi, fun hi ↦ by linear_combination -hi⟩
  have hflip : Nat.card {i : ZMod n // (-(a : ZMod n)) * i + (1 - b) = i} = 1 := by
    rw [← Nat.card_congr (Equiv.subtypeEquivRight hflip_eq), Nat.card_eq_fintype_card]
    exact h.2
  have hu_neg : IsUnit (-(a : ZMod n) - 1) :=
    (ZMod.natCard_affine_fixed_eq_one_iff (NeZero.ne n) (-(a : ZMod n)) (1 - b)).mp hflip
  have hneg : -(a : ZMod n) - 1 = -((a : ZMod n) + 1) := by ring
  rw [hneg, IsUnit.neg_iff] at hu_neg
  exact ⟨hu_sub, hu_neg⟩

/-- Thompson's permutation $\psi = \pi_{-2, 3}$ on `ZMod 5` is panmagic. -/
theorem isPanmagicPerm_thompsonPerm : IsPanmagicPerm thompsonPerm := by
  rw [thompsonPerm_def, isPanmagicPerm_affinePerm_iff, isPanmagicUnit_iff]
  decide

private lemma two_mul_sum_range_id (n : ℕ) : 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma six_mul_sum_range_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, k ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      rw [show 2 * (t + 1 + 1) - 1 = 2 * t + 3 by omega,
        show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
      ring

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  ⟨fun i ↦ i.val, fun x ↦ ⟨x.val, ZMod.val_lt x⟩,
    fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt), ZMod.natCast_zmod_val⟩

private lemma sum_zmod_eq_sum_range {n : ℕ} [NeZero n] {R : Type*} [AddCommMonoid R]
    (f : ZMod n → R) : ∑ x : ZMod n, f x = ∑ k ∈ Finset.range n, f (k : ZMod n) := by
  rw [← (finEquivZMod n).sum_comp]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ f (k : ZMod n)) n

/-- Pólya's 1918 theorem: for $n \neq 0$, `ZMod n` admits a panmagic permutation if and only if
$2 \nmid n$ and $3 \nmid n$. -/
theorem exists_isPanmagicPerm_iff {n : ℕ} [NeZero n] :
    (∃ σ : Equiv.Perm (ZMod n), IsPanmagicPerm σ) ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨hadd, hsub⟩ := isPanmagicPerm_iff_bijective_add_and_sub.mp hσ
    let eAdd : Equiv.Perm (ZMod n) := Equiv.ofBijective _ hadd
    let eSub : Equiv.Perm (ZMod n) := Equiv.ofBijective _ hsub
    have hpos : 0 < n := NeZero.pos n
    refine ⟨?_, ?_⟩
    · have hsum : ∑ i : ZMod n, eAdd i = ∑ i : ZMod n, i := Equiv.sum_comp eAdd (fun x ↦ x)
      have hexp : ∑ i : ZMod n, eAdd i = (∑ i : ZMod n, σ i) + ∑ i : ZMod n, i :=
        Finset.sum_add_distrib
      rw [Equiv.sum_comp σ (fun x ↦ x)] at hexp
      have hS1 : (∑ i : ZMod n, i) = 0 := by linear_combination hsum - hexp
      rw [sum_zmod_eq_sum_range (fun x ↦ x), ← Nat.cast_sum] at hS1
      have hdvd2 : n * 2 ∣ n * (n - 1) := by
        rw [mul_comm n 2, ← two_mul_sum_range_id]
        exact mul_dvd_mul_left 2 ((ZMod.natCast_eq_zero_iff _ n).mp hS1)
      have h2sub : 2 ∣ n - 1 := (mul_dvd_mul_iff_left hpos.ne').mp hdvd2
      intro h2n
      omega
    · let Q : ZMod n := ∑ i : ZMod n, i ^ 2
      have hQa : ∑ i : ZMod n, (eAdd i) ^ 2 = Q := Equiv.sum_comp eAdd (fun x ↦ x ^ 2)
      have hQb : ∑ i : ZMod n, (eSub i) ^ 2 = Q := Equiv.sum_comp eSub (fun x ↦ x ^ 2)
      have hQs : ∑ i : ZMod n, (σ i) ^ 2 = Q := Equiv.sum_comp σ (fun x ↦ x ^ 2)
      have hpair : (∑ i : ZMod n, (eAdd i) ^ 2) + ∑ i : ZMod n, (eSub i) ^ 2 =
          2 * (∑ i : ZMod n, (σ i) ^ 2) + 2 * Q := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (σ i + i) ^ 2 + (σ i - i) ^ 2 = 2 * σ i ^ 2 + 2 * i ^ 2
        ring
      rw [hQa, hQb, hQs] at hpair
      have h2Q : 2 * Q = 0 := by linear_combination -hpair
      have hQ_cast : Q = ((∑ k ∈ Finset.range n, k ^ 2 : ℕ) : ZMod n) := by
        dsimp only [Q]
        rw [sum_zmod_eq_sum_range (fun x ↦ x ^ 2)]
        push_cast
        rfl
      have h2Q_cast : (((2 * ∑ k ∈ Finset.range n, k ^ 2 : ℕ)) : ZMod n) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← hQ_cast]
        exact h2Q
      have hdvd6 : n * 3 ∣ n * ((n - 1) * (2 * n - 1)) := by
        rw [mul_comm n 3, ← mul_assoc n, ← six_mul_sum_range_sq]
        convert mul_dvd_mul_left 3 ((ZMod.natCast_eq_zero_iff _ n).mp h2Q_cast) using 1
        ring
      have h3mul : 3 ∣ (n - 1) * (2 * n - 1) := (mul_dvd_mul_iff_left hpos.ne').mp hdvd6
      intro h3n
      rcases Nat.prime_three.dvd_mul.mp h3mul with h3a | h3b <;> omega
  · rintro ⟨hnot2, hnot3⟩
    let u2 : (ZMod n)ˣ := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2)
    let u3 : (ZMod n)ˣ := ZMod.unitOfCoprime 3 (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3)
    refine ⟨affinePerm u2 0, isPanmagicPerm_affinePerm_iff.mpr (isPanmagicUnit_iff.mpr ⟨?_, ?_⟩)⟩
    · have h1 : (u2 : ZMod n) - 1 = 1 := by
        change ((2 : ℕ) : ZMod n) - 1 = 1
        push_cast
        ring
      rw [h1]
      exact isUnit_one
    · have h3 : (u2 : ZMod n) + 1 = u3 := by
        change ((2 : ℕ) : ZMod n) + 1 = ((3 : ℕ) : ZMod n)
        push_cast
        ring
      rw [h3]
      exact u3.isUnit

/-- For $n \neq 0$, `ZMod n` admits an affine panmagic permutation if and only if $2 \nmid n$ and
$3 \nmid n$. -/
theorem exists_affine_isPanmagicPerm_iff {n : ℕ} [NeZero n] :
    (∃ σ ∈ affinePermSubgroup n, IsPanmagicPerm σ) ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  refine ⟨fun ⟨σ, _, hσ⟩ ↦ exists_isPanmagicPerm_iff.mp ⟨σ, hσ⟩, fun ⟨hnot2, hnot3⟩ ↦ ?_⟩
  let u2 : (ZMod n)ˣ := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2)
  let u3 : (ZMod n)ˣ := ZMod.unitOfCoprime 3 (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3)
  refine ⟨affinePerm u2 0, affinePerm_mem_affinePermSubgroup u2 0,
    isPanmagicPerm_affinePerm_iff.mpr (isPanmagicUnit_iff.mpr ⟨?_, ?_⟩)⟩
  · have h1 : (u2 : ZMod n) - 1 = 1 := by
      change ((2 : ℕ) : ZMod n) - 1 = 1; push_cast; ring
    rw [h1]; exact isUnit_one
  · have h3 : (u2 : ZMod n) + 1 = u3 := by
      change ((2 : ℕ) : ZMod n) + 1 = ((3 : ℕ) : ZMod n); push_cast; ring
    rw [h3]; exact u3.isUnit

end AffinePerm

end Papers.arxiv_2606_23735
