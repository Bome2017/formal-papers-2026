module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2606_24693.QuadBasic

import Mathlib.Tactic.LinearCombination

/-!
# Dihedral Symmetries and Collinear/Parallelogram Cases of the Quadrilateral Equation

This module formalizes the dihedral symmetry group $D_4$ acting on complex-integer solutions of the
bilinear quadrilateral equation $E(\alpha, \beta) = (0, 0)$, introduces the real solution locus
`quadSolSet` and Plücker discriminant `quadDiscr`, and establishes the solution-set classification
for coinciding vertices, collinear vertices, and non-degenerate parallelograms.

## Main declarations

* `QuadSolConfig`, `quadComplexSolSet`, `thetaOne`, `thetaTwo`, `thetaSubgroup`,
  `thetaDihedralMulEquiv`, `natCard_thetaSubgroup`, `theta_mem_quadComplexSolSet`:
  configuration space $\mathbb{C}^2 \times (\mathbb{Z}^2)^4$, complex solution locus
  $\mathcal{Z}$, involutive symmetry generators $\Theta_1, \Theta_2$, group isomorphism
  `DihedralGroup 4 ≃* thetaSubgroup` of order $8$, and invariance of $\mathcal{Z}$.
* `quadSolSet`, `quadDiscr`:
  real solution locus $\{(\alpha, \beta) \in \mathbb{R}^2 \mid E(\alpha, \beta) = (0, 0)\}$
  and Plücker discriminant $\Delta = (\det_2(A, D) + \det_2(C, B))^2 - 4 \det_2(A, B) \det_2(C, D)$.
* `quadSolSet_of_coincide`, `quadSolSet_eq_empty_of_collinear_not_origin`,
  `quadSolSet_of_collinear_origin`, `infinite_quadSolSet_of_collinear_origin`,
  `parallelogram_iff`, `quadSolSet_of_parallelogram`:
  complete solution-set descriptions in the coinciding, collinear, and parallelogram cases.

## Source correspondence

* `main.tex`:
  - : `QuadSolConfig`, `quadComplexSolSet`, `thetaOne`,
    `thetaTwo`, `thetaSubgroup`, `thetaDihedralMulEquiv`, `natCard_thetaSubgroup`,
    `theta_mem_quadComplexSolSet`.
  - :
    `quadSolSet`, `quadDiscr`, `quadSolSet_of_coincide`,
    `quadSolSet_eq_empty_of_collinear_not_origin`, `quadSolSet_of_collinear_origin`,
    `infinite_quadSolSet_of_collinear_origin`, `parallelogram_iff`, `parallelogram_denom_ne_zero`,
    `quadSolSet_of_parallelogram`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

/-! ### Section 6.1: Dihedral $D_4$ symmetries of the complex-integer solution space -/

/-- Configuration tuple `((\alpha, \beta), A, B, C, D) \in \mathbb{C}^2 \times (\mathbb{Z}^2)^4`
for the bilinear quadrilateral equation. -/
abbrev QuadSolConfig : Type :=
  (ℂ × ℂ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

/-- The set $\mathcal{Z} \subseteq \mathbb{C}^2 \times (\mathbb{Z}^2)^4$ of solutions
$((\alpha, \beta), A, B, C, D)$ to $E(\alpha, \beta) = (0, 0)$. -/
def quadComplexSolSet : Set QuadSolConfig :=
  {x | quadEvalRing
    (castPoint (Int.castRingHom ℂ) x.2.1)
    (castPoint (Int.castRingHom ℂ) x.2.2.1)
    (castPoint (Int.castRingHom ℂ) x.2.2.2.1)
    (castPoint (Int.castRingHom ℂ) x.2.2.2.2)
    x.1.1 x.1.2 = (0, 0)}

theorem quadComplexSolSet_def :
    quadComplexSolSet =
      {x : QuadSolConfig | quadEvalRing
        (castPoint (Int.castRingHom ℂ) x.2.1)
        (castPoint (Int.castRingHom ℂ) x.2.2.1)
        (castPoint (Int.castRingHom ℂ) x.2.2.2.1)
        (castPoint (Int.castRingHom ℂ) x.2.2.2.2)
        x.1.1 x.1.2 = (0, 0)} := rfl

@[simp, grind =] theorem mem_quadComplexSolSet_iff {x : QuadSolConfig} :
    x ∈ quadComplexSolSet ↔
      quadEvalRing
        (castPoint (Int.castRingHom ℂ) x.2.1)
        (castPoint (Int.castRingHom ℂ) x.2.2.1)
        (castPoint (Int.castRingHom ℂ) x.2.2.2.1)
        (castPoint (Int.castRingHom ℂ) x.2.2.2.2)
        x.1.1 x.1.2 = (0, 0) := Iff.rfl

/-- First dihedral generator $\Theta_1 : ((\alpha, \beta), A, B, C, D) \mapsto
((\beta, \alpha), A, C, B, D)$. -/
def thetaOne : Equiv.Perm QuadSolConfig where
  toFun x := ((x.1.2, x.1.1), x.2.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2)
  invFun x := ((x.1.2, x.1.1), x.2.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem thetaOne_def (x : QuadSolConfig) :
    thetaOne x = ((x.1.2, x.1.1), x.2.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2) := rfl

@[simp, grind =] theorem thetaOne_apply (α β : ℂ) (A B C D : ℤ × ℤ) :
    thetaOne ((α, β), A, B, C, D) = ((β, α), A, C, B, D) := rfl

@[simp] theorem thetaOne_symm : thetaOne.symm = thetaOne := rfl

/-- $\Theta_1$ is an involution in `Equiv.Perm QuadSolConfig`. -/
@[simp] theorem thetaOne_mul_self : thetaOne * thetaOne = 1 := by
  apply Equiv.ext
  rintro ⟨⟨α, β⟩, A, B, C, D⟩
  rfl

/-- `thetaOne` is involutive as a map on `QuadSolConfig`. -/
theorem thetaOne_involutive : Function.Involutive thetaOne := fun _ ↦ rfl

/-- Second dihedral generator $\Theta_2 : ((\alpha, \beta), A, B, C, D) \mapsto
((1 - \alpha, \beta), C, D, A, B)$. -/
noncomputable def thetaTwo : Equiv.Perm QuadSolConfig where
  toFun x := ((1 - x.1.1, x.1.2), x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1)
  invFun x := ((1 - x.1.1, x.1.2), x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1)
  left_inv x := by rcases x with ⟨⟨α, β⟩, A, B, C, D⟩; simp
  right_inv x := by rcases x with ⟨⟨α, β⟩, A, B, C, D⟩; simp

theorem thetaTwo_def (x : QuadSolConfig) :
    thetaTwo x = ((1 - x.1.1, x.1.2), x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1) := rfl

@[simp, grind =] theorem thetaTwo_apply (α β : ℂ) (A B C D : ℤ × ℤ) :
    thetaTwo ((α, β), A, B, C, D) = ((1 - α, β), C, D, A, B) := rfl

@[simp] theorem thetaTwo_symm : thetaTwo.symm = thetaTwo := rfl

/-- $\Theta_2$ is an involution in `Equiv.Perm QuadSolConfig`. -/
@[simp] theorem thetaTwo_mul_self : thetaTwo * thetaTwo = 1 := by
  apply Equiv.ext
  rintro ⟨⟨α, β⟩, A, B, C, D⟩
  simp

/-- `thetaTwo` is involutive as a map on `QuadSolConfig`. -/
theorem thetaTwo_involutive : Function.Involutive thetaTwo := by
  rintro ⟨⟨α, β⟩, A, B, C, D⟩
  simp

/-- The composite rotation $\Theta_1 \Theta_2$ has order dividing $4$. -/
theorem thetaOne_mul_thetaTwo_pow_four : (thetaOne * thetaTwo) ^ 4 = 1 := by
  apply Equiv.ext
  rintro ⟨⟨α, β⟩, A, B, C, D⟩
  simp [pow_succ]

/-- The subgroup $\langle \Theta_1, \Theta_2 \rangle \le \mathrm{Perm}(\text{`QuadSolConfig`})$. -/
noncomputable def thetaSubgroup : Subgroup (Equiv.Perm QuadSolConfig) :=
  Subgroup.closure {thetaOne, thetaTwo}

theorem thetaSubgroup_def :
    thetaSubgroup = Subgroup.closure ({thetaOne, thetaTwo} : Set (Equiv.Perm QuadSolConfig)) := rfl

private lemma rot_pow_mod_four (n : ℕ) :
    (thetaOne * thetaTwo) ^ (n % 4) = (thetaOne * thetaTwo) ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4]
  rw [pow_add, pow_mul, thetaOne_mul_thetaTwo_pow_four, one_pow, mul_one]

private lemma rot_pow_val_add (i j : ZMod 4) :
    (thetaOne * thetaTwo) ^ (i + j).val =
      (thetaOne * thetaTwo) ^ i.val * (thetaOne * thetaTwo) ^ j.val := by
  rw [ZMod.val_add, rot_pow_mod_four, pow_add]

private lemma rot_mul_thetaOne_mul_rot :
    (thetaOne * thetaTwo) * thetaOne * (thetaOne * thetaTwo) = thetaOne := by
  apply Equiv.ext
  rintro ⟨⟨α, β⟩, A, B, C, D⟩
  simp

private lemma rot_pow_mul_thetaOne_mul_rot_pow (n : ℕ) :
    (thetaOne * thetaTwo) ^ n * thetaOne * (thetaOne * thetaTwo) ^ n = thetaOne := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (thetaOne * thetaTwo) ^ (n + 1) * thetaOne * (thetaOne * thetaTwo) ^ (n + 1)
        = ((thetaOne * thetaTwo) ^ n * (thetaOne * thetaTwo)) * thetaOne *
            ((thetaOne * thetaTwo) * (thetaOne * thetaTwo) ^ n) := by
          nth_rw 1 [pow_succ]; rw [pow_succ']
      _ = (thetaOne * thetaTwo) ^ n *
            ((thetaOne * thetaTwo) * thetaOne * (thetaOne * thetaTwo)) *
            (thetaOne * thetaTwo) ^ n := by
          simp only [mul_assoc]
      _ = thetaOne := by rw [rot_mul_thetaOne_mul_rot, ih]

private lemma rot_pow_val_mul_thetaOne (i : ZMod 4) :
    (thetaOne * thetaTwo) ^ i.val * thetaOne =
      thetaOne * (thetaOne * thetaTwo) ^ (-i).val := by
  have hcancel : (thetaOne * thetaTwo) ^ i.val * (thetaOne * thetaTwo) ^ (-i).val = 1 := by
    rw [← rot_pow_val_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  calc (thetaOne * thetaTwo) ^ i.val * thetaOne
      = (thetaOne * thetaTwo) ^ i.val * thetaOne *
          ((thetaOne * thetaTwo) ^ i.val * (thetaOne * thetaTwo) ^ (-i).val) := by
        rw [hcancel, mul_one]
    _ = ((thetaOne * thetaTwo) ^ i.val * thetaOne * (thetaOne * thetaTwo) ^ i.val) *
          (thetaOne * thetaTwo) ^ (-i).val := by
        simp only [mul_assoc]
    _ = thetaOne * (thetaOne * thetaTwo) ^ (-i).val := by
        rw [rot_pow_mul_thetaOne_mul_rot_pow]

/-- Group homomorphism `DihedralGroup 4 →* Equiv.Perm QuadSolConfig` sending `r i` to
$(\Theta_1 \Theta_2)^i$ and `sr i` to $\Theta_1 (\Theta_1 \Theta_2)^i$. -/
noncomputable def thetaDihedralHom : DihedralGroup 4 →* Equiv.Perm QuadSolConfig where
  toFun
    | .r i => (thetaOne * thetaTwo) ^ i.val
    | .sr i => thetaOne * (thetaOne * thetaTwo) ^ i.val
  map_one' := by
    rw [DihedralGroup.one_def]
    simp
  map_mul' := by
    rintro (i | i) (j | j)
    · exact rot_pow_val_add i j
    · change thetaOne * (thetaOne * thetaTwo) ^ (j - i).val =
        (thetaOne * thetaTwo) ^ i.val * (thetaOne * (thetaOne * thetaTwo) ^ j.val)
      rw [← mul_assoc, rot_pow_val_mul_thetaOne, mul_assoc, ← rot_pow_val_add, neg_add_eq_sub]
    · change thetaOne * (thetaOne * thetaTwo) ^ (i + j).val =
        thetaOne * (thetaOne * thetaTwo) ^ i.val * (thetaOne * thetaTwo) ^ j.val
      rw [mul_assoc, ← rot_pow_val_add]
    · change (thetaOne * thetaTwo) ^ (j - i).val =
        thetaOne * (thetaOne * thetaTwo) ^ i.val * (thetaOne * (thetaOne * thetaTwo) ^ j.val)
      rw [mul_assoc thetaOne, ← mul_assoc _ thetaOne, rot_pow_val_mul_thetaOne,
        ← mul_assoc thetaOne, ← mul_assoc thetaOne, thetaOne_mul_self, one_mul,
        ← rot_pow_val_add, neg_add_eq_sub]

@[simp] theorem thetaDihedralHom_sr_zero :
    thetaDihedralHom (.sr 0) = thetaOne := by
  change thetaOne * (thetaOne * thetaTwo) ^ (0 : ZMod 4).val = thetaOne
  simp

@[simp] theorem thetaDihedralHom_sr_one :
    thetaDihedralHom (.sr 1) = thetaTwo := by
  change thetaOne * (thetaOne * thetaTwo) ^ (1 : ZMod 4).val = thetaTwo
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one, ← mul_assoc, thetaOne_mul_self, one_mul]

@[simp] theorem thetaDihedralHom_r_one :
    thetaDihedralHom (.r 1) = thetaOne * thetaTwo := by
  change (thetaOne * thetaTwo) ^ (1 : ZMod 4).val = thetaOne * thetaTwo
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

private def dihedralAnchorNat : Bool → ℕ → ℂ × ℂ
  | false, 0 => (2, 3)
  | false, 1 => (3, -1)
  | false, 2 => (-1, -2)
  | false, _ => (-2, 2)
  | true, 0 => (3, 2)
  | true, 1 => (-1, 3)
  | true, 2 => (-2, -1)
  | true, _ => (2, -2)

private lemma rot_pow_eval_fst {n : ℕ} (hn : n < 4) :
    (((thetaOne * thetaTwo) ^ n) ((2, 3), (0, 0), (0, 0), (0, 0), (0, 0))).1 =
      dihedralAnchorNat false n ∧
    ((thetaOne * (thetaOne * thetaTwo) ^ n) ((2, 3), (0, 0), (0, 0), (0, 0), (0, 0))).1 =
      dihedralAnchorNat true n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
    (constructor <;> simp [dihedralAnchorNat, pow_succ] <;> norm_num)

private lemma dihedralAnchorNat_inj {b₁ b₂ : Bool} {m n : ℕ} (hm : m < 4) (hn : n < 4)
    (h : dihedralAnchorNat b₁ m = dihedralAnchorNat b₂ n) : b₁ = b₂ ∧ m = n := by
  cases b₁ <;> cases b₂ <;>
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact ⟨rfl, rfl⟩
    | (exfalso; dsimp [dihedralAnchorNat] at h; norm_num [Prod.ext_iff] at h)

/-- `thetaDihedralHom` is injective. -/
theorem thetaDihedralHom_injective : Function.Injective thetaDihedralHom := by
  intro g₁ g₂ h
  have hx : (thetaDihedralHom g₁ ((2, 3), (0, 0), (0, 0), (0, 0), (0, 0))).1 =
      (thetaDihedralHom g₂ ((2, 3), (0, 0), (0, 0), (0, 0), (0, 0))).1 :=
    congrArg (fun f : Equiv.Perm QuadSolConfig ↦ (f ((2, 3), (0, 0), (0, 0), (0, 0), (0, 0))).1) h
  rcases g₁ with i | i <;> rcases g₂ with j | j
  · change (((thetaOne * thetaTwo) ^ i.val) _).1 = (((thetaOne * thetaTwo) ^ j.val) _).1 at hx
    rw [(rot_pow_eval_fst (ZMod.val_lt i)).1, (rot_pow_eval_fst (ZMod.val_lt j)).1] at hx
    exact congrArg DihedralGroup.r
      (ZMod.val_injective 4 (dihedralAnchorNat_inj (ZMod.val_lt i) (ZMod.val_lt j) hx).2)
  · change (((thetaOne * thetaTwo) ^ i.val) _).1 =
        ((thetaOne * (thetaOne * thetaTwo) ^ j.val) _).1 at hx
    rw [(rot_pow_eval_fst (ZMod.val_lt i)).1, (rot_pow_eval_fst (ZMod.val_lt j)).2] at hx
    exact absurd (dihedralAnchorNat_inj (ZMod.val_lt i) (ZMod.val_lt j) hx).1 Bool.false_ne_true
  · change ((thetaOne * (thetaOne * thetaTwo) ^ i.val) _).1 =
        (((thetaOne * thetaTwo) ^ j.val) _).1 at hx
    rw [(rot_pow_eval_fst (ZMod.val_lt i)).2, (rot_pow_eval_fst (ZMod.val_lt j)).1] at hx
    exact absurd (dihedralAnchorNat_inj (ZMod.val_lt i) (ZMod.val_lt j) hx).1
      Bool.false_ne_true.symm
  · change ((thetaOne * (thetaOne * thetaTwo) ^ i.val) _).1 =
        ((thetaOne * (thetaOne * thetaTwo) ^ j.val) _).1 at hx
    rw [(rot_pow_eval_fst (ZMod.val_lt i)).2, (rot_pow_eval_fst (ZMod.val_lt j)).2] at hx
    exact congrArg DihedralGroup.sr
      (ZMod.val_injective 4 (dihedralAnchorNat_inj (ZMod.val_lt i) (ZMod.val_lt j) hx).2)

/-- The image of `thetaDihedralHom` is precisely `thetaSubgroup`. -/
theorem range_thetaDihedralHom : thetaDihedralHom.range = thetaSubgroup := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have h1 : thetaOne ∈ thetaSubgroup := Subgroup.subset_closure (by simp)
    have h2 : thetaTwo ∈ thetaSubgroup := Subgroup.subset_closure (by simp)
    rcases g with i | i
    · exact thetaSubgroup.pow_mem (thetaSubgroup.mul_mem h1 h2) i.val
    · exact thetaSubgroup.mul_mem h1 (thetaSubgroup.pow_mem (thetaSubgroup.mul_mem h1 h2) i.val)
  · rw [thetaSubgroup_def, Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact ⟨.sr 0, thetaDihedralHom_sr_zero⟩
    · exact ⟨.sr 1, thetaDihedralHom_sr_one⟩

/-- Group isomorphism `DihedralGroup 4 ≃* thetaSubgroup` identifying the symmetry group
$\langle \Theta_1, \Theta_2 \rangle$ with $D_4$. -/
noncomputable def thetaDihedralMulEquiv : DihedralGroup 4 ≃* thetaSubgroup :=
  (MonoidHom.ofInjective thetaDihedralHom_injective).trans
    (MulEquiv.subgroupCongr range_thetaDihedralHom)

@[simp] theorem coe_thetaDihedralMulEquiv (g : DihedralGroup 4) :
    (thetaDihedralMulEquiv g : Equiv.Perm QuadSolConfig) = thetaDihedralHom g := rfl

/-- The dihedral symmetry subgroup $\langle \Theta_1, \Theta_2 \rangle$ has order $8$. -/
theorem natCard_thetaSubgroup : Nat.card thetaSubgroup = 8 := by
  rw [Nat.card_congr thetaDihedralMulEquiv.symm.toEquiv, DihedralGroup.nat_card]

/-- $\Theta_1$ preserves `quadComplexSolSet`. -/
theorem thetaOne_mem_quadComplexSolSet {x : QuadSolConfig} (hx : x ∈ quadComplexSolSet) :
    thetaOne x ∈ quadComplexSolSet := by
  rcases x with ⟨⟨α, β⟩, A, B, C, D⟩
  rw [thetaOne_apply, mem_quadComplexSolSet_iff, quadEvalRing_swap]
  exact hx

/-- $\Theta_2$ preserves `quadComplexSolSet`. -/
theorem thetaTwo_mem_quadComplexSolSet {x : QuadSolConfig} (hx : x ∈ quadComplexSolSet) :
    thetaTwo x ∈ quadComplexSolSet := by
  rcases x with ⟨⟨α, β⟩, A, B, C, D⟩
  rw [thetaTwo_apply, mem_quadComplexSolSet_iff, quadEvalRing_one_sub_left]
  exact hx

/-- Every element $\theta \in \langle \Theta_1, \Theta_2 \rangle$ preserves membership in
`quadComplexSolSet` as an equivalence. -/
theorem mem_quadComplexSolSet_iff_of_mem_closure {θ : Equiv.Perm QuadSolConfig}
    (hθ : θ ∈ Subgroup.closure ({thetaOne, thetaTwo} : Set (Equiv.Perm QuadSolConfig))) :
    ∀ {x : QuadSolConfig}, θ x ∈ quadComplexSolSet ↔ x ∈ quadComplexSolSet := by
  induction hθ using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · intro x
      exact ⟨fun h ↦ thetaOne_involutive x ▸ thetaOne_mem_quadComplexSolSet h,
        thetaOne_mem_quadComplexSolSet⟩
    · intro x
      exact ⟨fun h ↦ thetaTwo_involutive x ▸ thetaTwo_mem_quadComplexSolSet h,
        thetaTwo_mem_quadComplexSolSet⟩
  | one => exact fun {_} ↦ Iff.rfl
  | mul _ _ _ _ ih₁ ih₂ => exact fun {_} ↦ ih₁.trans ih₂
  | inv g _ ih =>
    intro x
    have hgx : g (g⁻¹ x) = x := by simp
    exact ⟨fun h ↦ hgx ▸ ih.mpr h, fun h ↦ ih.mp (hgx.symm ▸ h)⟩

/-- Every element $\theta \in \langle \Theta_1, \Theta_2 \rangle$ maps complex-integer solutions of
$E(\alpha, \beta) = (0, 0)$ to solutions. -/
theorem theta_mem_quadComplexSolSet {θ : Equiv.Perm QuadSolConfig}
    (hθ : θ ∈ Subgroup.closure ({thetaOne, thetaTwo} : Set (Equiv.Perm QuadSolConfig)))
    {x : QuadSolConfig} (hx : x ∈ quadComplexSolSet) :
    θ x ∈ quadComplexSolSet :=
  (mem_quadComplexSolSet_iff_of_mem_closure hθ).mpr hx

/-! ### Section 6.2: Real solution set, Plücker discriminant, and 6-case classification -/

/-- The real solution locus $\{(\alpha, \beta) \in \mathbb{R}^2 \mid E(\alpha, \beta) = (0, 0)\}$
for a planar quadrilateral $ABDC$. -/
def quadSolSet (A B C D : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | quadEval A B C D p.1 p.2 = (0, 0)}

theorem quadSolSet_def (A B C D : ℝ × ℝ) :
    quadSolSet A B C D = {p | quadEval A B C D p.1 p.2 = (0, 0)} := rfl

@[simp, grind =] theorem mem_quadSolSet_iff {A B C D p : ℝ × ℝ} :
    p ∈ quadSolSet A B C D ↔ quadEval A B C D p.1 p.2 = (0, 0) := Iff.rfl

/-- Swapping $B \leftrightarrow C$ swaps the coordinates $(\alpha, \beta) \leftrightarrow
(\beta, \alpha)$ of `quadSolSet`. -/
theorem mem_quadSolSet_swap_iff {A B C D : ℝ × ℝ} {α β : ℝ} :
    (α, β) ∈ quadSolSet A C B D ↔ (β, α) ∈ quadSolSet A B C D := by
  simp only [mem_quadSolSet_iff, quadEval_eq_quadEvalRing]
  rw [quadEvalRing_swap]

/-- Image-set form of $B \leftrightarrow C$ symmetry on `quadSolSet`. -/
theorem quadSolSet_swap (A B C D : ℝ × ℝ) :
    quadSolSet A B C D = Prod.swap '' quadSolSet A C B D := by
  ext ⟨α, β⟩
  simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨β, α, mem_quadSolSet_swap_iff.mpr h, rfl, rfl⟩,
    fun ⟨_, _, h, rfl, rfl⟩ ↦ mem_quadSolSet_swap_iff.mp h⟩

/-- The Plücker discriminant
$\Delta = (\det_2(A, D) + \det_2(C, B))^2 - 4 \det_2(A, B) \det_2(C, D)$ of a planar quadrilateral
$ABDC$. -/
def quadDiscr (A B C D : ℝ × ℝ) : ℝ :=
  (det2 A D + det2 C B) ^ 2 - 4 * det2 A B * det2 C D

theorem quadDiscr_def (A B C D : ℝ × ℝ) :
    quadDiscr A B C D = (det2 A D + det2 C B) ^ 2 - 4 * det2 A B * det2 C D := rfl

/-- Equivalent Plücker expression
$\Delta = (\det_2(A, D) + \det_2(B, C))^2 - 4 \det_2(A, C) \det_2(B, D)$. -/
theorem quadDiscr_eq_alt (A B C D : ℝ × ℝ) :
    quadDiscr A B C D = (det2 A D + det2 B C) ^ 2 - 4 * det2 A C * det2 B D :=
  plucker_discriminant_eq A B C D

/-- `quadDiscr` is invariant under swapping $B \leftrightarrow C$. -/
theorem quadDiscr_swap (A B C D : ℝ × ℝ) :
    quadDiscr A C B D = quadDiscr A B C D := by
  rw [quadDiscr_def, quadDiscr_eq_alt]

/-! #### Case (i): Coinciding vertices -/

/-- If all four vertices coincide ($A = B = C = D$), then `quadSolSet A B C D` is `Set.univ` when
$A = (0, 0)$ and `∅` otherwise. -/
theorem quadSolSet_of_coincide {A B C D : ℝ × ℝ} (h : A = B ∧ B = C ∧ C = D) :
    quadSolSet A B C D = if A = (0, 0) then Set.univ else ∅ := by
  rcases h with ⟨rfl, rfl, rfl⟩
  ext ⟨α, β⟩
  rw [mem_quadSolSet_iff, quadEval_eq_quadEvalRing, quadEvalRing_const]
  by_cases hA : A = (0, 0) <;> simp [hA]

/-! #### Case (ii): Collinear non-coinciding vertices -/

/-- If $A, B, C, D$ lie on a common line that does not pass through the origin, then
`quadSolSet A B C D = ∅`. -/
theorem quadSolSet_eq_empty_of_collinear_not_origin {A B C D : ℝ × ℝ}
    (hcol : AreCollinearSet ({A, B, C, D} : Set (ℝ × ℝ)))
    (horig : ¬ AreCollinearSet ({(0, 0), A, B, C, D} : Set (ℝ × ℝ))) :
    quadSolSet A B C D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨α, β⟩ hp
  rw [mem_quadSolSet_iff] at hp
  rcases areCollinearSet_iff.mp hcol with ⟨P, V, hPV⟩
  obtain ⟨a, ha⟩ := hPV A (by simp)
  obtain ⟨b, hb⟩ := hPV B (by simp)
  obtain ⟨c, hc⟩ := hPV C (by simp)
  obtain ⟨d, hd⟩ := hPV D (by simp)
  have heval : quadEval A B C D α β =
      P + (a + α * (c - a) + β * (b - a) + α * β * (a - b - c + d)) • V := by
    rw [ha, hb, hc, hd, quadEval_def]
    ext <;> simp <;> ring
  rw [heval] at hp
  apply horig
  rw [areCollinearSet_iff]
  refine ⟨P, V, fun Q hQ ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hQ with rfl | hQ'
  · exact ⟨a + α * (c - a) + β * (b - a) + α * β * (a - b - c + d), hp.symm⟩
  · exact hPV Q hQ'

private lemma infinite_hyperbola_or_line {a b c d : ℝ} (hne : ¬ (a = b ∧ b = c ∧ c = d)) :
    {p : ℝ × ℝ | a + p.1 * (c - a) + p.2 * (b - a) + p.1 * p.2 * (a - b - c + d) = 0}.Infinite := by
  by_cases hk : a - b - c + d = 0
  · by_cases hca : c - a ≠ 0
    · refine Set.infinite_of_injective_forall_mem
        (f := fun t : ℝ ↦ (-(a + t * (b - a)) / (c - a), t))
        (fun _ _ hxy ↦ congrArg Prod.snd hxy) (fun t ↦ ?_)
      change a + (-(a + t * (b - a)) / (c - a)) * (c - a) + t * (b - a) +
        (-(a + t * (b - a)) / (c - a)) * t * (a - b - c + d) = 0
      rw [hk, mul_zero, add_zero, div_mul_cancel₀ _ hca]
      ring
    · push Not at hca
      have hba : b - a ≠ 0 := fun hba ↦ hne ⟨by linarith, by linarith, by linarith⟩
      refine Set.infinite_of_injective_forall_mem
        (f := fun t : ℝ ↦ (t, -(a + t * (c - a)) / (b - a)))
        (fun _ _ hxy ↦ congrArg Prod.fst hxy) (fun t ↦ ?_)
      change a + t * (c - a) + (-(a + t * (c - a)) / (b - a)) * (b - a) +
        t * (-(a + t * (c - a)) / (b - a)) * (a - b - c + d) = 0
      rw [hk, mul_zero, add_zero, div_mul_cancel₀ _ hba]
      ring
  · let αn : ℕ → ℝ := fun n ↦ -(b - a) / (a - b - c + d) + ((n : ℝ) + 1)
    let fn : ℕ → ℝ × ℝ := fun n ↦
      (αn n, -(a + αn n * (c - a)) / (b - a + αn n * (a - b - c + d)))
    have hinj : Function.Injective fn := fun m n hmn ↦ by
      have h1 : αn m = αn n := congrArg Prod.fst hmn
      dsimp [αn] at h1
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
    refine Set.infinite_of_injective_forall_mem hinj (fun n ↦ ?_)
    have hden : b - a + αn n * (a - b - c + d) ≠ 0 := by
      have hcalc : b - a + αn n * (a - b - c + d) = ((n : ℝ) + 1) * (a - b - c + d) := by
        dsimp [αn]; rw [add_mul, div_mul_cancel₀ _ hk]; ring
      rw [hcalc]
      exact mul_ne_zero (by positivity) hk
    change a + (fn n).1 * (c - a) + (fn n).2 * (b - a) +
      (fn n).1 * (fn n).2 * (a - b - c + d) = 0
    have hrew : a + (fn n).1 * (c - a) + (fn n).2 * (b - a) +
        (fn n).1 * (fn n).2 * (a - b - c + d) =
        a + αn n * (c - a) + (fn n).2 * (b - a + αn n * (a - b - c + d)) := by
      dsimp [fn]; ring
    rw [hrew]; dsimp [fn]; rw [div_mul_cancel₀ _ hden]; ring

/-- When $A, B, C, D$ do not all coincide and are scalar multiples $(aV, bV, cV, dV)$ of a nonzero
direction vector $V$ (lying on a line through the origin), `quadSolSet A B C D` is carved out by
$a + \alpha(c - a) + \beta(b - a) + \alpha\beta(a - b - c + d) = 0$ and is infinite. -/
theorem quadSolSet_of_collinear_origin {A B C D V : ℝ × ℝ} {a b c d : ℝ}
    (hne : ¬ (A = B ∧ B = C ∧ C = D)) (hV : V ≠ (0, 0))
    (hA : A = a • V) (hB : B = b • V) (hC : C = c • V) (hD : D = d • V) :
    quadSolSet A B C D =
      {p | a + p.1 * (c - a) + p.2 * (b - a) + p.1 * p.2 * (a - b - c + d) = 0} ∧
      (quadSolSet A B C D).Infinite := by
  have hsol : quadSolSet A B C D =
      {p | a + p.1 * (c - a) + p.2 * (b - a) + p.1 * p.2 * (a - b - c + d) = 0} := by
    ext ⟨α, β⟩
    rw [mem_quadSolSet_iff, hA, hB, hC, hD]
    have hsmul : quadEval (a • V) (b • V) (c • V) (d • V) α β =
        (a + α * (c - a) + β * (b - a) + α * β * (a - b - c + d)) • V := by
      rw [quadEval_def]; ext <;> simp <;> ring
    rw [hsmul]
    change (a + α * (c - a) + β * (b - a) + α * β * (a - b - c + d)) • V = (0 : ℝ × ℝ) ↔ _
    rw [smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hV, fun h ↦ Or.inl h⟩
  have hne_abcd : ¬ (a = b ∧ b = c ∧ c = d) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hne ⟨by rw [hA, hB], by rw [hB, hC], by rw [hC, hD]⟩
  exact ⟨hsol, hsol ▸ infinite_hyperbola_or_line hne_abcd⟩

/-- Intrinsic collinear-through-origin theorem: if $A, B, C, D$ do not all coincide and
$\{(0, 0), A, B, C, D\}$ is collinear, then `(quadSolSet A B C D).Infinite`. -/
theorem infinite_quadSolSet_of_collinear_origin {A B C D : ℝ × ℝ}
    (hne : ¬ (A = B ∧ B = C ∧ C = D))
    (horig : AreCollinearSet ({(0, 0), A, B, C, D} : Set (ℝ × ℝ))) :
    (quadSolSet A B C D).Infinite := by
  have hex : ∃ V ∈ ({A, B, C, D} : Set (ℝ × ℝ)), V ≠ (0, 0) := by
    by_contra h
    push Not at h
    exact hne ⟨(h A (by simp)).trans (h B (by simp)).symm,
      (h B (by simp)).trans (h C (by simp)).symm,
      (h C (by simp)).trans (h D (by simp)).symm⟩
  rcases hex with ⟨V, hVmem, hVne⟩
  have hdet := (areCollinearSet_origin_four_iff A B C D).mp horig
  have hpar : ∀ X ∈ ({A, B, C, D} : Set (ℝ × ℝ)), ∃ t : ℝ, X = t • V := fun X hX ↦
    (areParallel_iff_eq_zero_or_exists_smul.mp
      (areParallel_iff.mpr (hdet V hVmem X hX))).resolve_left hVne
  obtain ⟨a, ha⟩ := hpar A (by simp)
  obtain ⟨b, hb⟩ := hpar B (by simp)
  obtain ⟨c, hc⟩ := hpar C (by simp)
  obtain ⟨d, hd⟩ := hpar D (by simp)
  exact (quadSolSet_of_collinear_origin hne hVne ha hb hc hd).2

/-! #### Case (iii): Non-degenerate parallelogram -/

/-- Over any commutative ring without zero divisors, $ABDC$ is non-collinear with both pairs of
opposite sides parallel if and only if $\det_2(B - A, C - A) \ne 0$ and $A - B - C + D = (0, 0)$. -/
theorem parallelogram_iff {R : Type*} [CommRing R] [NoZeroDivisors R] (A B C D : R × R) :
    (¬ AreCollinearFour A B C D ∧ AreParallel (A - B) (C - D) ∧ AreParallel (A - C) (B - D)) ↔
      (det2 (B - A) (C - A) ≠ 0 ∧ A - B - C + D = (0, 0)) := by
  simp only [areCollinearFour_iff, areParallel_iff]
  constructor
  · rintro ⟨hnc, hAB, hAC⟩
    have hBC : det2 (B - A) (C - A) ≠ 0 := fun h0 ↦ hnc ⟨h0,
      by simp only [det2_def, Prod.fst_sub, Prod.snd_sub] at h0 hAB ⊢; linear_combination h0 + hAB,
      by simp only [det2_def, Prod.fst_sub, Prod.snd_sub] at h0 hAC ⊢;
         linear_combination -h0 + hAC⟩
    refine ⟨hBC, ?_⟩
    let Z : R × R := A - B - C + D
    have hZ1 : Z.1 * det2 (B - A) (C - A) = 0 := by
      dsimp [Z]
      simp only [det2_def, Prod.fst_sub, Prod.snd_sub] at hAB hAC ⊢
      linear_combination (C.1 - A.1) * hAB - (B.1 - A.1) * hAC
    have hZ2 : Z.2 * det2 (B - A) (C - A) = 0 := by
      dsimp [Z]
      simp only [det2_def, Prod.fst_sub, Prod.snd_sub] at hAB hAC ⊢
      linear_combination (C.2 - A.2) * hAB - (B.2 - A.2) * hAC
    exact Prod.ext ((mul_eq_zero.mp hZ1).resolve_right hBC)
      ((mul_eq_zero.mp hZ2).resolve_right hBC)
  · rintro ⟨hBC, hZ⟩
    have hZ1 : A.1 - B.1 - C.1 + D.1 = 0 := congrArg Prod.fst hZ
    have hZ2 : A.2 - B.2 - C.2 + D.2 = 0 := congrArg Prod.snd hZ
    refine ⟨fun h ↦ hBC h.1, ?_, ?_⟩
    · simp only [det2_def, Prod.fst_sub, Prod.snd_sub]
      linear_combination -(A.1 - B.1) * hZ2 + (A.2 - B.2) * hZ1
    · simp only [det2_def, Prod.fst_sub, Prod.snd_sub]
      linear_combination -(A.1 - C.1) * hZ2 + (A.2 - C.2) * hZ1

/-- Plücker expansion $\det_2(B - A, C - A) = \det_2(B, C) + \det_2(C, A) + \det_2(A, B)$. -/
theorem det2_sub_BA_CA {R : Type*} [CommRing R] (A B C : R × R) :
    det2 (B - A) (C - A) = det2 B C + det2 C A + det2 A B := by
  simp only [det2_def, Prod.fst_sub, Prod.snd_sub]
  ring

/-- For a non-degenerate parallelogram $ABDC$, the Plücker denominator
$\det_2(B, C) + \det_2(C, A) + \det_2(A, B)$ is nonzero. -/
theorem parallelogram_denom_ne_zero {A B C D : ℝ × ℝ}
    (hnc : ¬ AreCollinearFour A B C D)
    (hAB : AreParallel (A - B) (C - D)) (hAC : AreParallel (A - C) (B - D)) :
    det2 B C + det2 C A + det2 A B ≠ 0 := by
  rw [← det2_sub_BA_CA]
  exact ((parallelogram_iff A B C D).mp ⟨hnc, hAB, hAC⟩).1

/-- Unique solution formula for a non-degenerate parallelogram $ABDC$:
$\mathrm{quadSolSet}(A, B, C, D) =
\{\frac{1}{p_{BC} + p_{CA} + p_{AB}}(p_{AB}, p_{CA})\}$. -/
theorem quadSolSet_of_parallelogram {A B C D : ℝ × ℝ}
    (hnc : ¬ AreCollinearFour A B C D)
    (hAB : AreParallel (A - B) (C - D)) (hAC : AreParallel (A - C) (B - D)) :
    quadSolSet A B C D =
      {(det2 A B / (det2 B C + det2 C A + det2 A B),
        det2 C A / (det2 B C + det2 C A + det2 A B))} := by
  rcases (parallelogram_iff A B C D).mp ⟨hnc, hAB, hAC⟩ with ⟨hBC, hZ⟩
  let den : ℝ := det2 B C + det2 C A + det2 A B
  have hden : den ≠ 0 := by dsimp [den]; rwa [← det2_sub_BA_CA]
  ext ⟨α, β⟩
  simp only [mem_quadSolSet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rw [quadEval_eq_bilinear, hZ, Prod.mk_zero_zero, smul_zero, add_zero]
  constructor
  · intro hE
    have hE1 : A.1 + α * (C.1 - A.1) + β * (B.1 - A.1) = 0 := by
      simpa using congrArg Prod.fst hE
    have hE2 : A.2 + α * (C.2 - A.2) + β * (B.2 - A.2) = 0 := by
      simpa using congrArg Prod.snd hE
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hden]; dsimp [den]; simp only [det2_def]
      linear_combination -(B.2 - A.2) * hE1 + (B.1 - A.1) * hE2
    · rw [eq_div_iff hden]; dsimp [den]; simp only [det2_def]
      linear_combination (C.2 - A.2) * hE1 - (C.1 - A.1) * hE2
  · rintro ⟨hα, hβ⟩
    have hαm : α * den = det2 A B := by rw [hα]; exact div_mul_cancel₀ _ hden
    have hβm : β * den = det2 C A := by rw [hβ]; exact div_mul_cancel₀ _ hden
    ext
    · apply mul_right_cancel₀ hden
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero, zero_mul]
      dsimp [den] at hαm hβm ⊢
      simp only [det2_def] at hαm hβm ⊢
      linear_combination (C.1 - A.1) * hαm + (B.1 - A.1) * hβm
    · apply mul_right_cancel₀ hden
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero, zero_mul]
      dsimp [den] at hαm hβm ⊢
      simp only [det2_def] at hαm hβm ⊢
      linear_combination (C.2 - A.2) * hαm + (B.2 - A.2) * hβm


end Papers.arxiv_2606_24693
