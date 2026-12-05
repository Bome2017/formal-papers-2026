module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Keshari, Taher I. Mayassi, Madeti
   Prabhakar, Mohamad N. Nasser, "Presentations and Representations of the Multi-Virtual Twin
   Group and Associated Subgroups", arXiv:2605.13090, https://arxiv.org/abs/2605.13090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TwinGroup.Basic
public import PaperLib.KnotTheory.TwinGroup.LocalRep
public import PaperLib.KnotTheory.TwinGroup.TwoLocal
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.FinCases

/-!
# Overview on Twin Groups, Pure Virtual Twin Presentations, and $h$-Local Representations

This module formalizes Section 2 of Keshari, Mayassi, Prabhakar, and Nasser (`arXiv:2605.13090`,
lines 148–303):

1. **Small-$n$ twin group descriptions (`main.tex` lines 155–159)**:
   triviality of $T_0, T_1$ (`twinGroupZeroSubsingleton`, `twinGroupOneSubsingleton`),
   $T_2 \simeq^* \mathbb{Z}_2$ (`twinGroupTwoMulEquiv`), and $T_3 \simeq^* D_\infty$
   (`twinGroupThreeMulEquiv` onto `DihedralGroup 0`).
2. **Semidirect remark $T_n \cong PT_n \rtimes S_n$ (`main.tex` lines 206–208)**:
   positive base case $T_2 \simeq^* PT_2 \rtimes S_2$ (`twinGroupTwoMulEquivPureSemidirect`) and
   exact obstruction for all $n \ge 3$ (`not_exists_section_twinGroup_permHom`,
   `not_nonempty_twinGroup_mulEquiv_pureSemidirect`).
3. **Pure virtual twin group $PVT_n$ presentation & splitting (`main.tex` lines 238–251)**:
   generators $\lambda_{i,j} \in VT_n$ (`pvtGen`), far-commutation presentation
   `PureVirtualTwinGroup`, $S_n$-action `pvtPermAct`, splitting $VT_n \simeq^* PVT_n \rtimes S_n$
   (`vtMulEquivPvtSemidirect`), and `pvtPresentationEquiv : PureVirtualTwinGroup n ≃* PVT_n`.
4. **Definitions 2.1 and 2.2: $h$-local representations (`main.tex` lines 256–301)**:
   general $h \times h$ block embedding `blockH` / `blockHGL`, predicates `IsHLocalSingleRep`,
   `IsHomogeneousHLocalSingleRep`, `IsHLocalTwoFamilyRep`, `IsHomogeneousHLocalTwoFamilyRep`,
   `IsHLocalIndexedRep`, `IsHomogeneousHLocalIndexedRep`, and the $(h, m) = (2, n)$ bridge
   `isHomogeneousHLocalIndexedRep_two_iff` to `Representation.IsHomogeneousTwoLocalRep`.

## Formalization Notes

In `main.tex` lines 206–208, the background remark states $T_n \cong PT_n \rtimes S_n$ for
$n \ge 2$. While true for $n = 2$ (`twinGroupTwoMulEquivPureSemidirect`), it fails for all
$n \ge 3$: $T_n$ has no nontrivial elements of order $3$
(`KnotTheory.TwinGroup.eq_one_of_pow_three_eq_one`), whereas any semidirect product
$PT_n \rtimes_\varphi S_n$ for $n \ge 3$ contains an order-$3$ element from a $3$-cycle in $S_n$
(`not_nonempty_twinGroup_mulEquiv_pureSemidirect`). By contrast, $VT_n \cong PVT_n \rtimes S_n$
(line 250) holds for all $n$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_13090

open TauCeti

/-! ### Small-$n$ twin group descriptions (`main.tex` lines 155–159) -/

section SmallTwinGroups

/-- On `0` strands, `KnotTheory.TwinGroup 0` is a subsingleton. -/
theorem twinGroupZeroSubsingleton : Subsingleton (KnotTheory.TwinGroup 0) :=
  ⟨fun x y ↦ (KnotTheory.TwinGroup.eq_one_of_le_one (by decide) x).trans
    (KnotTheory.TwinGroup.eq_one_of_le_one (by decide) y).symm⟩

/-- On `1` strand, `KnotTheory.TwinGroup 1` is a subsingleton. -/
theorem twinGroupOneSubsingleton : Subsingleton (KnotTheory.TwinGroup 1) :=
  ⟨fun x y ↦ (KnotTheory.TwinGroup.eq_one_of_le_one (by decide) x).trans
    (KnotTheory.TwinGroup.eq_one_of_le_one (by decide) y).symm⟩

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private def twinTwoToZMod2Hom : KnotTheory.TwinGroup 2 →* Multiplicative (ZMod 2) :=
  KnotTheory.TwinGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2))
    (fun _ ↦ by rw [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide, ofAdd_zero])
    (fun {i j} h ↦ absurd h (by have := i.isLt; have := j.isLt; omega))

private def zmod2ToTwinTwoHom : Multiplicative (ZMod 2) →* KnotTheory.TwinGroup 2 :=
  MonoidHom.mk'
    (fun y ↦ if Multiplicative.toAdd y = 0 then 1 else KnotTheory.TwinGroup.gen 0)
    (fun a b ↦ by
      rcases zmod2_cases (Multiplicative.toAdd a) with ha | ha <;>
        rcases zmod2_cases (Multiplicative.toAdd b) with hb | hb <;>
        simp [ha, hb, show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide])

/-- Explicit isomorphism `T_2 ≃* Multiplicative (ZMod 2)` (`main.tex` line 157), sending the single
generator `s_1` (`gen 0`) to the nontrivial element `ofAdd 1`. -/
def twinGroupTwoMulEquiv : KnotTheory.TwinGroup 2 ≃* Multiplicative (ZMod 2) where
  toFun := twinTwoToZMod2Hom
  invFun := zmod2ToTwinTwoHom
  left_inv x := by
    have hcomp : zmod2ToTwinTwoHom.comp twinTwoToZMod2Hom = MonoidHom.id _ := by
      refine KnotTheory.TwinGroup.hom_ext fun i ↦ ?_
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      change zmod2ToTwinTwoHom (twinTwoToZMod2Hom (KnotTheory.TwinGroup.gen 0)) =
        KnotTheory.TwinGroup.gen 0
      rw [show twinTwoToZMod2Hom (KnotTheory.TwinGroup.gen 0) = Multiplicative.ofAdd (1 : ZMod 2)
        from KnotTheory.TwinGroup.lift_gen (n := 2) _ _ _ 0]
      simp [zmod2ToTwinTwoHom, show (1 : ZMod 2) ≠ 0 by decide]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    rcases zmod2_cases (Multiplicative.toAdd x) with hx | hx
    · have hx' : x = Multiplicative.ofAdd 0 := Multiplicative.toAdd.injective hx
      subst hx'; simp [twinTwoToZMod2Hom, zmod2ToTwinTwoHom]
    · have hx' : x = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hx
      subst hx'
      change twinTwoToZMod2Hom (zmod2ToTwinTwoHom (Multiplicative.ofAdd (1 : ZMod 2))) = _
      simp [zmod2ToTwinTwoHom, show (1 : ZMod 2) ≠ 0 by decide, twinTwoToZMod2Hom]
  map_mul' := map_mul _

@[simp]
theorem twinGroupTwoMulEquiv_gen_zero :
    twinGroupTwoMulEquiv (KnotTheory.TwinGroup.gen 0) = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [twinGroupTwoMulEquiv, twinTwoToZMod2Hom]

@[simp]
theorem twinGroupTwoMulEquiv_symm_ofAdd_one :
    twinGroupTwoMulEquiv.symm (Multiplicative.ofAdd (1 : ZMod 2)) =
      KnotTheory.TwinGroup.gen 0 := by
  change zmod2ToTwinTwoHom (Multiplicative.ofAdd (1 : ZMod 2)) = _
  simp [zmod2ToTwinTwoHom, show (1 : ZMod 2) ≠ 0 by decide]

private abbrev zmod0ToInt (k : ZMod 0) : ℤ := k

private lemma twinThree_rot_zpow_mul_gen0 (k : ℤ) :
    (KnotTheory.TwinGroup.gen (n := 3) 0 * KnotTheory.TwinGroup.gen 1) ^ k *
        KnotTheory.TwinGroup.gen 0 =
      KnotTheory.TwinGroup.gen 0 *
        (KnotTheory.TwinGroup.gen (n := 3) 0 * KnotTheory.TwinGroup.gen 1) ^ (-k) := by
  let a : KnotTheory.TwinGroup 3 := KnotTheory.TwinGroup.gen 0
  have hconj_single : MulAut.conj a (a * KnotTheory.TwinGroup.gen 1) =
      (a * KnotTheory.TwinGroup.gen 1)⁻¹ := by
    simp only [MulAut.conj_apply, a, KnotTheory.TwinGroup.inv_gen, mul_inv_rev]
    rw [← mul_assoc, KnotTheory.TwinGroup.gen_mul_self, one_mul]
  have hconj_zpow : a * (a * KnotTheory.TwinGroup.gen 1) ^ k * a =
      (a * KnotTheory.TwinGroup.gen 1) ^ (-k) := by
    have h1 := map_zpow (MulAut.conj a) (a * KnotTheory.TwinGroup.gen 1) k
    rw [hconj_single, inv_zpow, ← zpow_neg] at h1
    simpa only [MulAut.conj_apply, a, KnotTheory.TwinGroup.inv_gen] using h1
  calc (a * KnotTheory.TwinGroup.gen 1) ^ k * a
      = a * (a * (a * KnotTheory.TwinGroup.gen 1) ^ k * a) := by
        simp only [a, ← mul_assoc, KnotTheory.TwinGroup.gen_mul_self, one_mul]
    _ = a * (a * KnotTheory.TwinGroup.gen 1) ^ (-k) := by rw [hconj_zpow]

private def twinThreeToDihedralHom : KnotTheory.TwinGroup 3 →* DihedralGroup 0 :=
  KnotTheory.TwinGroup.lift
    (fun i : Fin 2 ↦ if (i : ℕ) = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 1)
    (fun i ↦ by fin_cases i <;> simp)
    (fun {i j} h ↦ absurd h (by have := i.isLt; have := j.isLt; omega))

private def twinThreeFromDihedralFun : DihedralGroup 0 → KnotTheory.TwinGroup 3
  | DihedralGroup.r k =>
    (KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) ^ zmod0ToInt k
  | DihedralGroup.sr k =>
    KnotTheory.TwinGroup.gen 0 *
      (KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) ^ zmod0ToInt k

private theorem twinThreeFromDihedralFun_mul (x y : DihedralGroup 0) :
    twinThreeFromDihedralFun (x * y) =
      twinThreeFromDihedralFun x * twinThreeFromDihedralFun y := by
  let g0 : KnotTheory.TwinGroup 3 := KnotTheory.TwinGroup.gen 0
  let rot : KnotTheory.TwinGroup 3 := KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1
  cases x with
  | r i =>
    cases y with
    | r j => exact zpow_add rot (zmod0ToInt i) (zmod0ToInt j)
    | sr j =>
      change g0 * rot ^ (zmod0ToInt j - zmod0ToInt i) =
        rot ^ zmod0ToInt i * (g0 * rot ^ zmod0ToInt j)
      rw [sub_eq_neg_add, zpow_add, ← mul_assoc,
        ← twinThree_rot_zpow_mul_gen0 (zmod0ToInt i), mul_assoc]
  | sr i =>
    cases y with
    | r j =>
      change g0 * rot ^ (zmod0ToInt i + zmod0ToInt j) =
        g0 * rot ^ zmod0ToInt i * rot ^ zmod0ToInt j
      rw [zpow_add, mul_assoc]
    | sr j =>
      change rot ^ (zmod0ToInt j - zmod0ToInt i) =
        (g0 * rot ^ zmod0ToInt i) * (g0 * rot ^ zmod0ToInt j)
      calc rot ^ (zmod0ToInt j - zmod0ToInt i)
          = g0 * (g0 * rot ^ (-zmod0ToInt i)) * rot ^ zmod0ToInt j := by
            rw [sub_eq_neg_add, zpow_add]
            simp only [g0, ← mul_assoc, KnotTheory.TwinGroup.gen_mul_self, one_mul]
        _ = (g0 * rot ^ zmod0ToInt i) * (g0 * rot ^ zmod0ToInt j) := by
            rw [← twinThree_rot_zpow_mul_gen0 (zmod0ToInt i)]
            simp only [g0, rot, mul_assoc]

private def dihedralToTwinThreeHom : DihedralGroup 0 →* KnotTheory.TwinGroup 3 :=
  MonoidHom.mk' twinThreeFromDihedralFun twinThreeFromDihedralFun_mul

/-- Explicit isomorphism `T_3 ≃* DihedralGroup 0` (`main.tex` line 158) onto the infinite dihedral
group $\mathbb{Z}_2 * \mathbb{Z}_2$, sending `gen 0 ↦ sr 0` and `gen 1 ↦ sr 1`. -/
def twinGroupThreeMulEquiv : KnotTheory.TwinGroup 3 ≃* DihedralGroup 0 where
  toFun := twinThreeToDihedralHom
  invFun := dihedralToTwinThreeHom
  left_inv x := by
    have hcomp : dihedralToTwinThreeHom.comp twinThreeToDihedralHom = MonoidHom.id _ := by
      refine KnotTheory.TwinGroup.hom_ext fun i ↦ ?_
      fin_cases i
      · change twinThreeFromDihedralFun (twinThreeToDihedralHom (KnotTheory.TwinGroup.gen 0)) =
          KnotTheory.TwinGroup.gen 0
        rw [show twinThreeToDihedralHom (KnotTheory.TwinGroup.gen 0) = DihedralGroup.sr 0 from
          KnotTheory.TwinGroup.lift_gen (n := 3) _ _ _ 0]
        change KnotTheory.TwinGroup.gen 0 *
          (KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) ^ (0 : ℤ) =
          KnotTheory.TwinGroup.gen 0
        simp
      · change twinThreeFromDihedralFun (twinThreeToDihedralHom (KnotTheory.TwinGroup.gen 1)) =
          KnotTheory.TwinGroup.gen 1
        rw [show twinThreeToDihedralHom (KnotTheory.TwinGroup.gen 1) = DihedralGroup.sr 1 from
          KnotTheory.TwinGroup.lift_gen (n := 3) _ _ _ 1]
        change KnotTheory.TwinGroup.gen 0 *
          (KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) ^ (1 : ℤ) =
          KnotTheory.TwinGroup.gen 1
        simp [← mul_assoc]
    exact DFunLike.congr_fun hcomp x
  right_inv y := by
    have hrot1 : twinThreeToDihedralHom
        (KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) = DihedralGroup.r 1 := by
      rw [map_mul]; simp [twinThreeToDihedralHom]
    have hrot_zpow : ∀ k : ℤ,
        twinThreeToDihedralHom ((KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) ^ k) =
          DihedralGroup.r (k : ZMod 0) := by
      intro k
      rw [map_zpow, hrot1]
      have hr : ∀ m : ℕ, (DihedralGroup.r (1 : ZMod 0)) ^ m = DihedralGroup.r (m : ZMod 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ih, DihedralGroup.r_mul_r]; push_cast; rfl
      cases k with
      | ofNat m => exact hr m
      | negSucc m =>
        rw [zpow_negSucc, hr (m + 1)]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [DihedralGroup.r_mul_r, ← Int.cast_natCast, ← Int.cast_add,
          show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, Int.cast_zero]
        rfl
    cases y with
    | r k => exact hrot_zpow (zmod0ToInt k)
    | sr k =>
      change twinThreeToDihedralHom (KnotTheory.TwinGroup.gen 0 *
        (KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) ^ zmod0ToInt k) =
        DihedralGroup.sr k
      rw [map_mul, hrot_zpow]
      have h0 : twinThreeToDihedralHom (KnotTheory.TwinGroup.gen 0) = DihedralGroup.sr 0 :=
        KnotTheory.TwinGroup.lift_gen (n := 3) _ _ _ 0
      rw [h0, DihedralGroup.sr_mul_r, zero_add]; rfl
  map_mul' := map_mul _

@[simp]
theorem twinGroupThreeMulEquiv_gen_zero :
    twinGroupThreeMulEquiv (KnotTheory.TwinGroup.gen 0) = DihedralGroup.sr 0 := by
  simp [twinGroupThreeMulEquiv, twinThreeToDihedralHom]

@[simp]
theorem twinGroupThreeMulEquiv_gen_one :
    twinGroupThreeMulEquiv (KnotTheory.TwinGroup.gen 1) = DihedralGroup.sr 1 := by
  simp [twinGroupThreeMulEquiv, twinThreeToDihedralHom]

@[simp]
theorem twinGroupThreeMulEquiv_symm_r (k : ℤ) :
    twinGroupThreeMulEquiv.symm (DihedralGroup.r (k : ZMod 0)) =
      (KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) ^ k := by rfl

@[simp]
theorem twinGroupThreeMulEquiv_symm_sr (k : ℤ) :
    twinGroupThreeMulEquiv.symm (DihedralGroup.sr (k : ZMod 0)) =
      KnotTheory.TwinGroup.gen 0 *
        (KnotTheory.TwinGroup.gen 0 * KnotTheory.TwinGroup.gen 1) ^ k := by rfl

end SmallTwinGroups

/-! ### Analysis of $T_n \cong PT_n \rtimes S_n$ (`main.tex` lines 206–208) -/

section TwinSemidirectAnalysis

private def unitsIntToTwinTwo : ℤˣ →* KnotTheory.TwinGroup 2 :=
  MonoidHom.mk'
    (fun u ↦ if u = 1 then 1 else KnotTheory.TwinGroup.gen 0)
    (fun u v ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> simp)

/-- Group-homomorphism section `Equiv.Perm (Fin 2) →* KnotTheory.TwinGroup 2` splitting
`KnotTheory.TwinGroup.permHom 2` in the base case `n = 2`. -/
def twinGroupTwoPermSection : Equiv.Perm (Fin 2) →* KnotTheory.TwinGroup 2 :=
  unitsIntToTwinTwo.comp Equiv.Perm.sign

@[simp]
theorem permHom_comp_twinGroupTwoPermSection :
    (KnotTheory.TwinGroup.permHom 2).comp twinGroupTwoPermSection =
      MonoidHom.id (Equiv.Perm (Fin 2)) := by
  refine (TauCeti.permCoxeterSystem 2).ext_simple fun i ↦ ?_
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst hi
  have hsimple : (TauCeti.permCoxeterSystem 2).simple 0 = BraidGroup.transposition 0 :=
    TauCeti.permCoxeterSystem_simple 0
  have hsign : Equiv.Perm.sign (BraidGroup.transposition (n := 2) 0) = -1 := by
    rw [BraidGroup.transposition_eq_swap]
    exact Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc (n := 2) 0)
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, hsimple]
  simp [twinGroupTwoPermSection, unitsIntToTwinTwo, hsign]

/-- Positive base case (`n = 2`) of `main.tex` line 207: `T_2 ≃* PT_2 ⋊ S_2`. -/
def twinGroupTwoMulEquivPureSemidirect :
    KnotTheory.TwinGroup 2 ≃*
      KnotTheory.TwinGroup.pureSubgroup 2
        ⋊[MonoidHom.sectionConjHom (KnotTheory.TwinGroup.permHom 2) twinGroupTwoPermSection]
          Equiv.Perm (Fin 2) :=
  MonoidHom.mulEquivSemidirectOfSection
    (KnotTheory.TwinGroup.permHom 2)
    twinGroupTwoPermSection
    permHom_comp_twinGroupTwoPermSection

/-- For all `n ≥ 3`, the canonical strand-permutation projection `permHom n : T_n →* S_n` admits no
group-homomorphism section. -/
theorem not_exists_section_twinGroup_permHom {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ s : Equiv.Perm (Fin n) →* KnotTheory.TwinGroup n,
      (KnotTheory.TwinGroup.permHom n).comp s = MonoidHom.id (Equiv.Perm (Fin n)) :=
  KnotTheory.TwinGroup.not_exists_section_permHom hn

/-- Stronger obstruction for `n ≥ 3` (`main.tex` line 207 erratum): for every `n ≥ 3` and every
action `φ : S_n →* MulAut (PT_n)`, there is no group isomorphism `T_n ≃* PT_n ⋊[φ] S_n`. -/
theorem not_nonempty_twinGroup_mulEquiv_pureSemidirect {n : ℕ} (hn : 3 ≤ n)
    (φ : Equiv.Perm (Fin n) →* MulAut (KnotTheory.TwinGroup.pureSubgroup n)) :
    ¬ Nonempty (KnotTheory.TwinGroup n ≃*
      (KnotTheory.TwinGroup.pureSubgroup n ⋊[φ] Equiv.Perm (Fin n))) := by
  rintro ⟨e⟩
  let p₀ : Fin n := ⟨0, by omega⟩; let p₁ : Fin n := ⟨1, by omega⟩; let p₂ : Fin n := ⟨2, by omega⟩
  have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have h12 : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
  have h02 : p₀ ≠ p₂ := by simp [p₀, p₂, Fin.ext_iff]
  let c : Equiv.Perm (Fin n) := Equiv.swap p₀ p₁ * Equiv.swap p₁ p₂
  have hc0 : c p₀ = p₁ := by simp [c, Equiv.swap_apply_of_ne_of_ne h01 h02]
  have hc1 : c p₁ = p₂ := by simp [c, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hc2 : c p₂ = p₀ := by simp [c]
  have hc_ne : c ≠ 1 := fun hc ↦ h01 (by simpa [hc] using hc0)
  have hc_cub : c ^ 3 = 1 := by
    ext x
    by_cases hx0 : x = p₀
    · subst hx0; simp [pow_succ, hc0, hc1, hc2]
    · by_cases hx1 : x = p₁
      · subst hx1; simp [pow_succ, hc0, hc1, hc2]
      · by_cases hx2 : x = p₂
        · subst hx2; simp [pow_succ, hc0, hc1, hc2]
        · have hfix : c x = x := by
            simp [c, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
          simp [pow_succ, hfix]
  let x : KnotTheory.TwinGroup.pureSubgroup n ⋊[φ] Equiv.Perm (Fin n) := SemidirectProduct.inr c
  have hx_ne : x ≠ 1 := fun hx ↦ hc_ne (by simpa [x] using congrArg SemidirectProduct.rightHom hx)
  have hx_cub : x ^ 3 = 1 := by simp only [x, ← map_pow, hc_cub, map_one]
  have hg_eq : e.symm x = 1 :=
    KnotTheory.TwinGroup.eq_one_of_pow_three_eq_one (by rw [← map_pow, hx_cub, map_one])
  exact hx_ne (e.symm.injective (hg_eq.trans (map_one e.symm).symm))

end TwinSemidirectAnalysis

/-! ### Pure virtual twin group $PVT_n$ presentation & semidirect splitting (`main.tex:238-251`) -/

section PureVirtualTwinPresentation

/-- Iterated conjugation by `virtualGen (a + 1), ..., virtualGen (a + d)` in
`KnotTheory.VirtualTwinGroup n`. -/
def vtConjUp (n a : ℕ) (base : KnotTheory.VirtualTwinGroup n) :
    ℕ → KnotTheory.VirtualTwinGroup n
  | 0 => base
  | d + 1 =>
    if h : a + 1 + d < n - 1 then
      KnotTheory.VirtualTwinGroup.virtualGen ⟨a + 1 + d, h⟩ * vtConjUp n a base d *
        KnotTheory.VirtualTwinGroup.virtualGen ⟨a + 1 + d, h⟩
    else 1

@[simp]
theorem vtConjUp_zero (n a : ℕ) (base : KnotTheory.VirtualTwinGroup n) :
    vtConjUp n a base 0 = base := by
  rfl

theorem vtConjUp_succ_of_lt {n a d : ℕ} (base : KnotTheory.VirtualTwinGroup n)
    (h : a + 1 + d < n - 1) :
    vtConjUp n a base (d + 1) =
      KnotTheory.VirtualTwinGroup.virtualGen ⟨a + 1 + d, h⟩ * vtConjUp n a base d *
        KnotTheory.VirtualTwinGroup.virtualGen ⟨a + 1 + d, h⟩ := by
  simp only [vtConjUp, h, ↓reduceDIte]

/-- The pure virtual twin generator $\lambda_{a,b} \in VT_n$ for $a < b$ (`main.tex` (2.8)–(2.9),
lines 245–246): $\lambda_{i,i+1} = s_i \rho_i$ and
$\lambda_{i,j} = \rho_{j-1} \cdots \rho_{i+1} (s_i \rho_i) \rho_{i+1} \cdots \rho_{j-1}$. -/
def pvtGen (n : ℕ) (a b : Fin n) (hab : a < b) : KnotTheory.VirtualTwinGroup n :=
  vtConjUp n a.1
    (KnotTheory.VirtualTwinGroup.twinGen ⟨a.1, by omega⟩ *
      KnotTheory.VirtualTwinGroup.virtualGen ⟨a.1, by omega⟩)
    (b.1 - a.1 - 1)

/-- Adjacent formula $\lambda_{i,i+1} = s_i \rho_i$ (`main.tex` (2.8)). -/
@[simp]
theorem pvtGen_adj (n : ℕ) (i : Fin (n - 1)) :
    pvtGen n (BraidGroup.strand i) (BraidGroup.strandSucc i) (Fin.lt_def.mpr (by simp)) =
      KnotTheory.VirtualTwinGroup.twinGen i * KnotTheory.VirtualTwinGroup.virtualGen i := by
  unfold pvtGen
  have hi_lt : (BraidGroup.strand i : ℕ) < n - 1 := by simp [BraidGroup.val_strand]
  have hsub : (BraidGroup.strandSucc i : ℕ) - (BraidGroup.strand i : ℕ) - 1 = 0 := by simp
  have hfin : (⟨(BraidGroup.strand i : ℕ), hi_lt⟩ : Fin (n - 1)) = i :=
    Fin.ext (BraidGroup.val_strand i)
  rw [hsub, vtConjUp_zero, hfin]

/-- Inductive right-step formula $\lambda_{a, j+1} = \rho_j \lambda_{a, j} \rho_j$ (`main.tex`
(2.9)). -/
theorem pvtGen_step_right {n : ℕ} {a : Fin n} {j : Fin (n - 1)} (haj : a < BraidGroup.strand j) :
    pvtGen n a (BraidGroup.strandSucc j) (lt_trans haj (Fin.lt_def.mpr (by simp))) =
      KnotTheory.VirtualTwinGroup.virtualGen j * pvtGen n a (BraidGroup.strand j) haj *
        KnotTheory.VirtualTwinGroup.virtualGen j := by
  unfold pvtGen
  have hsub : (BraidGroup.strandSucc j : ℕ) - a.1 - 1 =
      ((BraidGroup.strand j : ℕ) - a.1 - 1) + 1 := by
    simp only [BraidGroup.val_strand, BraidGroup.val_strandSucc]
    rw [Fin.lt_def, BraidGroup.val_strand] at haj; omega
  have hadd : a.1 + 1 + ((BraidGroup.strand j : ℕ) - a.1 - 1) = j.1 := by
    simp only [BraidGroup.val_strand]
    rw [Fin.lt_def, BraidGroup.val_strand] at haj; omega
  have hlt : a.1 + 1 + ((BraidGroup.strand j : ℕ) - a.1 - 1) < n - 1 := by omega
  have hj_fin : (⟨a.1 + 1 + ((BraidGroup.strand j : ℕ) - a.1 - 1), hlt⟩ : Fin (n - 1)) = j :=
    Fin.ext hadd
  rw [hsub, vtConjUp_succ_of_lt _ hlt, hj_fin]

/-- Every generator `pvtGen n a b hab` lies in `KnotTheory.VirtualTwinGroup.pureSubgroup n`. -/
theorem pvtGen_mem_pureSubgroup (n : ℕ) (a b : Fin n) (hab : a < b) :
    pvtGen n a b hab ∈ KnotTheory.VirtualTwinGroup.pureSubgroup n := by
  rw [KnotTheory.VirtualTwinGroup.mem_pureSubgroup]
  unfold pvtGen
  have haux : ∀ (d : ℕ) (_hd : a.1 + 1 + d < n),
      KnotTheory.VirtualTwinGroup.permHom n
        (vtConjUp n a.1
          (KnotTheory.VirtualTwinGroup.twinGen ⟨a.1, by omega⟩ *
            KnotTheory.VirtualTwinGroup.virtualGen ⟨a.1, by omega⟩) d) = 1 := by
    intro d
    induction d with
    | zero => intro _; simp [BraidGroup.transposition_mul_self]
    | succ d ih =>
      intro hd
      have hlt : a.1 + 1 + d < n - 1 := by omega
      rw [vtConjUp_succ_of_lt _ hlt, map_mul, map_mul, ih (by omega), mul_one,
        KnotTheory.VirtualTwinGroup.permHom_virtualGen, BraidGroup.transposition_mul_self]
  exact haux (b.1 - a.1 - 1) (by omega)

private def pvtSignedVT (n : ℕ) (a b : Fin n) (hab : a ≠ b) : KnotTheory.VirtualTwinGroup n :=
  if h : a < b then pvtGen n a b h
  else (pvtGen n b a (lt_of_le_of_ne (not_lt.mp h) hab.symm))⁻¹

private lemma pvtSignedVT_congr {n : ℕ} {a a' b b' : Fin n}
    (ha : a = a') (hb : b = b') (hab : a ≠ b) (hab' : a' ≠ b') :
    pvtSignedVT n a b hab = pvtSignedVT n a' b' hab' := by
  subst ha hb; rfl

private lemma pvtSignedVT_inv (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    (pvtSignedVT n a b hab)⁻¹ = pvtSignedVT n b a hab.symm := by
  rcases lt_or_gt_of_ne hab with h | h <;> simp [pvtSignedVT, h, not_lt.mpr h.le]

private lemma virtualGen_conj_twin_mul_virtual {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    KnotTheory.VirtualTwinGroup.virtualGen (n := n) i *
        (KnotTheory.VirtualTwinGroup.twinGen j * KnotTheory.VirtualTwinGroup.virtualGen j) *
        KnotTheory.VirtualTwinGroup.virtualGen i =
      KnotTheory.VirtualTwinGroup.virtualGen j *
        (KnotTheory.VirtualTwinGroup.twinGen i * KnotTheory.VirtualTwinGroup.virtualGen i) *
        KnotTheory.VirtualTwinGroup.virtualGen j := by
  let r_i := KnotTheory.VirtualTwinGroup.virtualGen (n := n) i
  let r_j := KnotTheory.VirtualTwinGroup.virtualGen (n := n) j
  let s_i := KnotTheory.VirtualTwinGroup.twinGen (n := n) i
  let s_j := KnotTheory.VirtualTwinGroup.twinGen (n := n) j
  have hbraid : r_i * r_j * r_i = r_j * r_i * r_j :=
    KnotTheory.VirtualTwinGroup.virtualGen_braid hij
  have hmix : r_i * r_j * s_i = s_j * r_i * r_j :=
    KnotTheory.VirtualTwinGroup.virtualGen_mixed_braid hij
  have hsj_rj : s_j * r_j = (r_i * r_j * s_i) * (r_i * r_j * r_i) := by
    rw [hmix, hbraid]
    simp only [r_i, r_j, mul_assoc,
      KnotTheory.VirtualTwinGroup.virtualGen_mul_virtualGen_mul_left]
  change r_i * (s_j * r_j) * r_i = r_j * (s_i * r_i) * r_j
  rw [hsj_rj]
  simp only [r_i, ← mul_assoc, KnotTheory.VirtualTwinGroup.virtualGen_mul_self, one_mul,
    KnotTheory.VirtualTwinGroup.mul_virtualGen_mul_self]

private lemma virtualGen_comm_vtConjUp {n a k : ℕ} (ha_lt : a < n - 1)
    (base : Fin (n - 1) → KnotTheory.VirtualTwinGroup n)
    (hfar : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      KnotTheory.VirtualTwinGroup.virtualGen i * base j *
        KnotTheory.VirtualTwinGroup.virtualGen i = base j)
    (u : Fin (n - 1)) (hu : a + k + 2 ≤ (u : ℕ)) :
    KnotTheory.VirtualTwinGroup.virtualGen u * vtConjUp n a (base ⟨a, ha_lt⟩) k =
      vtConjUp n a (base ⟨a, ha_lt⟩) k * KnotTheory.VirtualTwinGroup.virtualGen u := by
  let vu := KnotTheory.VirtualTwinGroup.virtualGen u
  induction k with
  | zero =>
    have hf := hfar (i := u) (j := ⟨a, ha_lt⟩) (Or.inr (by dsimp; omega))
    calc vu * base ⟨a, ha_lt⟩ = (vu * base ⟨a, ha_lt⟩ * vu) * vu := by simp [vu, mul_assoc]
      _ = base ⟨a, ha_lt⟩ * vu := by rw [hf]
  | succ k ihk =>
    have hkl : a + 1 + k < n - 1 := by have := u.isLt; omega
    let vk := KnotTheory.VirtualTwinGroup.virtualGen ⟨a + 1 + k, hkl⟩
    rw [vtConjUp_succ_of_lt _ hkl]
    have hrc : vu * vk = vk * vu :=
      KnotTheory.VirtualTwinGroup.virtualGen_mul_virtualGen_comm (Or.inr (by dsimp; omega))
    calc vu * (vk * vtConjUp n a (base ⟨a, ha_lt⟩) k * vk)
        = vk * (vu * vtConjUp n a (base ⟨a, ha_lt⟩) k) * vk := by
          rw [← mul_assoc, ← mul_assoc, hrc]; simp only [mul_assoc]
      _ = (vk * vtConjUp n a (base ⟨a, ha_lt⟩) k * vk) * vu := by
          rw [ihk (by omega)]; dsimp only [vu, vk] at hrc ⊢; simp only [mul_assoc, hrc]

private lemma virtualGen_conj_vtConjUp {n : ℕ}
    (base : Fin (n - 1) → KnotTheory.VirtualTwinGroup n)
    (hfar : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      KnotTheory.VirtualTwinGroup.virtualGen i * base j *
        KnotTheory.VirtualTwinGroup.virtualGen i = base j)
    (hshift : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      KnotTheory.VirtualTwinGroup.virtualGen i * base j *
        KnotTheory.VirtualTwinGroup.virtualGen i =
      KnotTheory.VirtualTwinGroup.virtualGen j * base i *
        KnotTheory.VirtualTwinGroup.virtualGen j)
    (i : Fin (n - 1)) (a d : ℕ) (had : a + 1 + d < n) (hne : ¬ ((i : ℕ) = a ∧ d = 0))
    (a' b' : ℕ)
    (ha' : a' = (BraidGroup.transposition i ⟨a, by omega⟩ : ℕ))
    (hb' : b' = (BraidGroup.transposition i ⟨a + 1 + d, had⟩ : ℕ)) :
    ∃ ha'_lt : a' < n - 1, a' < b' ∧ b' < n ∧
      KnotTheory.VirtualTwinGroup.virtualGen i * vtConjUp n a (base ⟨a, by omega⟩) d *
          KnotTheory.VirtualTwinGroup.virtualGen i =
        vtConjUp n a' (base ⟨a', ha'_lt⟩) (b' - a' - 1) := by
  induction d generalizing a a' b' with
  | zero =>
    have ha'_def : a' = if a = i then (i : ℕ) + 1 else
        if a = (i : ℕ) + 1 then (i : ℕ) else a :=
      ha'.trans (BraidGroup.val_transposition_apply i ⟨a, by omega⟩)
    have hb'_def : b' = if a + 1 = i then (i : ℕ) + 1 else
        if a + 1 = (i : ℕ) + 1 then (i : ℕ) else a + 1 :=
      hb'.trans (BraidGroup.val_transposition_apply i ⟨a + 1, had⟩)
    have ha_lt : a < n - 1 := by omega
    have hia : (i : ℕ) ≠ a := fun h ↦ hne ⟨h, rfl⟩
    rcases lt_trichotomy ((i : ℕ) + 1) a with hlt | heq | hgt
    · have ha'_eq : a' = a := by rw [ha'_def]; split_ifs <;> omega
      have hb'_eq : b' = a + 1 := by rw [hb'_def]; split_ifs <;> omega
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show b' - a' - 1 = 0 by omega, vtConjUp_zero,
        show (⟨a', by omega⟩ : Fin (n - 1)) = ⟨a, ha_lt⟩ from Fin.ext ha'_eq, vtConjUp_zero]
      exact hfar (Or.inl (by dsimp; omega))
    · have ha'_eq : a' = (i : ℕ) := by rw [ha'_def]; split_ifs <;> omega
      have hb'_eq : b' = (i : ℕ) + 2 := by rw [hb'_def]; split_ifs <;> omega
      have hi1_lt : (i : ℕ) + 1 < n - 1 := heq ▸ ha_lt
      refine ⟨ha'_eq ▸ i.isLt, by omega, by omega, ?_⟩
      rw [show b' - a' - 1 = 1 by omega,
        show (⟨a', ha'_eq ▸ i.isLt⟩ : Fin (n - 1)) = i from Fin.ext ha'_eq,
        show vtConjUp n a' (base i) 1 = vtConjUp n i (base i) 1 from
          congrArg (fun u ↦ vtConjUp n u (base i) 1) ha'_eq,
        vtConjUp_succ_of_lt (base i) hi1_lt, vtConjUp_zero,
        show (⟨a, ha_lt⟩ : Fin (n - 1)) = ⟨(i : ℕ) + 1, hi1_lt⟩ from Fin.ext heq.symm]
      exact hshift (by simp)
    · rcases eq_or_lt_of_le (by omega : a + 1 ≤ (i : ℕ)) with heq' | hgt'
      · have ha'_eq : a' = a := by rw [ha'_def]; split_ifs <;> omega
        have hb'_eq : b' = a + 2 := by rw [hb'_def]; split_ifs; omega
        have ha1_lt : a + 1 + 0 < n - 1 := by omega
        refine ⟨ha'_eq ▸ ha_lt, by omega, by omega, ?_⟩
        rw [show b' - a' - 1 = 1 by omega,
          show (⟨a', ha'_eq ▸ ha_lt⟩ : Fin (n - 1)) = ⟨a, ha_lt⟩ from Fin.ext ha'_eq,
          show vtConjUp n a' (base ⟨a, ha_lt⟩) 1 = vtConjUp n a (base ⟨a, ha_lt⟩) 1 from
            congrArg (fun u ↦ vtConjUp n u (base ⟨a, ha_lt⟩) 1) ha'_eq,
          vtConjUp_succ_of_lt (base ⟨a, ha_lt⟩) ha1_lt, vtConjUp_zero,
          show (⟨a + 1 + 0, ha1_lt⟩ : Fin (n - 1)) = i from Fin.ext (by dsimp; omega)]
      · have ha'_eq : a' = a := by rw [ha'_def]; split_ifs <;> omega
        have hb'_eq : b' = a + 1 := by rw [hb'_def]; split_ifs <;> omega
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [show b' - a' - 1 = 0 by omega, vtConjUp_zero,
          show (⟨a', by omega⟩ : Fin (n - 1)) = ⟨a, ha_lt⟩ from Fin.ext ha'_eq, vtConjUp_zero]
        exact hfar (Or.inr (by dsimp; omega))
  | succ d ih =>
    have ha'_def : a' = if a = i then (i : ℕ) + 1 else
        if a = (i : ℕ) + 1 then (i : ℕ) else a :=
      ha'.trans (BraidGroup.val_transposition_apply i ⟨a, by omega⟩)
    have hb'_def : b' = if a + 1 + (d + 1) = i then (i : ℕ) + 1 else
        if a + 1 + (d + 1) = (i : ℕ) + 1 then (i : ℕ) else a + 1 + (d + 1) :=
      hb'.trans (BraidGroup.val_transposition_apply i ⟨a + 1 + (d + 1), had⟩)
    have ha_lt : a < n - 1 := by omega
    let m := a + 1 + d
    have hm_lt : m < n - 1 := by omega
    rw [vtConjUp_succ_of_lt _ hm_lt]
    rcases lt_trichotomy (i : ℕ) m with hlt | heq | hgt
    · rcases eq_or_lt_of_le (by omega : (i : ℕ) + 1 ≤ m) with hi_succ | hi_lt_m
      · by_cases hd0 : d = 0
        · subst hd0
          have hia : (i : ℕ) = a := by dsimp [m] at hi_succ; omega
          have ha'_eq : a' = a + 1 := by rw [ha'_def]; split_ifs <;> omega
          have hb'_eq : b' = a + 2 := by rw [hb'_def]; split_ifs <;> omega
          have hvi : KnotTheory.VirtualTwinGroup.virtualGen i =
              KnotTheory.VirtualTwinGroup.virtualGen ⟨a, ha_lt⟩ :=
            congrArg KnotTheory.VirtualTwinGroup.virtualGen (Fin.ext hia)
          refine ⟨by omega, by omega, by omega, ?_⟩
          rw [show b' - a' - 1 = 0 by omega, vtConjUp_zero,
            show (⟨a', by omega⟩ : Fin (n - 1)) = ⟨a + 1, hm_lt⟩ from Fin.ext (by omega),
            vtConjUp_zero, hvi]
          let r0 := KnotTheory.VirtualTwinGroup.virtualGen ⟨a, ha_lt⟩
          let r1 := KnotTheory.VirtualTwinGroup.virtualGen ⟨a + 1, hm_lt⟩
          have hsh : r0 * base ⟨a + 1, hm_lt⟩ * r0 = r1 * base ⟨a, ha_lt⟩ * r1 :=
            hshift (i := ⟨a, ha_lt⟩) (j := ⟨a + 1, hm_lt⟩) rfl
          change r0 * (r1 * base ⟨a, ha_lt⟩ * r1) * r0 = base ⟨a + 1, hm_lt⟩
          rw [← hsh]; simp [r0, ← mul_assoc]
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hm'_lt : a + 1 + d' < n - 1 := by omega
          have hi_eq : i = ⟨a + 1 + d', hm'_lt⟩ := Fin.ext (by dsimp [m] at hi_succ ⊢; omega)
          have ha'_eq : a' = a := by rw [ha'_def]; split_ifs <;> omega
          have hb'_eq : b' = a + 1 + (d' + 2) := by rw [hb'_def]; split_ifs <;> omega
          let r0 := KnotTheory.VirtualTwinGroup.virtualGen (n := n) ⟨a + 1 + d', hm'_lt⟩
          let r1 := KnotTheory.VirtualTwinGroup.virtualGen (n := n) ⟨m, hm_lt⟩
          have hvi : KnotTheory.VirtualTwinGroup.virtualGen i = r0 :=
            congrArg KnotTheory.VirtualTwinGroup.virtualGen hi_eq
          have hbraid : r0 * r1 * r0 = r1 * r0 * r1 :=
            KnotTheory.VirtualTwinGroup.virtualGen_braid (by dsimp [m]; omega)
          have hcomm := virtualGen_comm_vtConjUp (k := d') ha_lt base hfar ⟨m, hm_lt⟩
            (by dsimp [m]; omega)
          refine ⟨by omega, by omega, by omega, ?_⟩
          have hrhs : vtConjUp n a' (base ⟨a', by omega⟩) (b' - a' - 1) =
              r1 * (r0 * vtConjUp n a (base ⟨a, ha_lt⟩) d' * r0) * r1 := by
            rw [show b' - a' - 1 = d' + 2 by omega,
              show (⟨a', by omega⟩ : Fin (n - 1)) = ⟨a, ha_lt⟩ from Fin.ext ha'_eq,
              show vtConjUp n a' (base ⟨a, ha_lt⟩) (d' + 2) =
                vtConjUp n a (base ⟨a, ha_lt⟩) (d' + 2) from
                congrArg (fun u ↦ vtConjUp n u (base ⟨a, ha_lt⟩) (d' + 2)) ha'_eq,
              vtConjUp_succ_of_lt _ hm_lt, vtConjUp_succ_of_lt _ hm'_lt]
          rw [vtConjUp_succ_of_lt _ hm'_lt, hrhs, hvi]
          change r0 * (r1 * (r0 * vtConjUp n a (base ⟨a, ha_lt⟩) d' * r0) * r1) * r0 =
            r1 * (r0 * vtConjUp n a (base ⟨a, ha_lt⟩) d' * r0) * r1
          calc r0 * (r1 * (r0 * vtConjUp n a (base ⟨a, ha_lt⟩) d' * r0) * r1) * r0
              = (r0 * r1 * r0) * vtConjUp n a (base ⟨a, ha_lt⟩) d' * (r0 * r1 * r0) := by
                simp only [mul_assoc]
            _ = r1 * r0 * (r1 * vtConjUp n a (base ⟨a, ha_lt⟩) d') * r1 * r0 * r1 := by
                rw [hbraid]; simp only [mul_assoc]
            _ = r1 * (r0 * vtConjUp n a (base ⟨a, ha_lt⟩) d' * r0) * r1 := by
                rw [hcomm]; simp [r1, mul_assoc]
      · let vi := KnotTheory.VirtualTwinGroup.virtualGen i
        let vm := KnotTheory.VirtualTwinGroup.virtualGen ⟨m, hm_lt⟩
        have hrc : vi * vm = vm * vi :=
          KnotTheory.VirtualTwinGroup.virtualGen_mul_virtualGen_comm
            (Or.inl (by dsimp [m] at hi_lt_m ⊢; omega))
        have hne_d : ¬ ((i : ℕ) = a ∧ d = 0) := by
          intro ⟨hia, hd0⟩; subst hd0; dsimp [m] at hi_lt_m; omega
        have hb'_eq : b' = m + 1 := by rw [hb'_def]; split_ifs <;> omega
        have htrans_m : (BraidGroup.transposition i ⟨m, by omega⟩ : ℕ) = m := by
          rw [BraidGroup.val_transposition_apply]; dsimp [m] at hi_lt_m ⊢; split_ifs <;> omega
        obtain ⟨ha'_lt, hab_m, _, hconj_d⟩ := ih a (by omega) hne_d a' m ha' htrans_m.symm
        refine ⟨ha'_lt, by omega, by omega, ?_⟩
        rw [show b' - a' - 1 = (m - a' - 1) + 1 by omega, vtConjUp_succ_of_lt _ (by omega),
          show (⟨a' + 1 + (m - a' - 1), by omega⟩ : Fin (n - 1)) = ⟨m, hm_lt⟩ from
            Fin.ext (by dsimp; omega), ← hconj_d]
        change vi * (vm * vtConjUp n a (base ⟨a, ha_lt⟩) d * vm) * vi =
          vm * (vi * vtConjUp n a (base ⟨a, ha_lt⟩) d * vi) * vm
        calc vi * (vm * vtConjUp n a (base ⟨a, ha_lt⟩) d * vm) * vi
            = (vi * vm) * vtConjUp n a (base ⟨a, ha_lt⟩) d * (vm * vi) := by simp only [mul_assoc]
          _ = (vm * vi) * vtConjUp n a (base ⟨a, ha_lt⟩) d * (vi * vm) :=
              congrArg₂ (· * ·) (congrArg (· * _) hrc) hrc.symm
          _ = vm * (vi * vtConjUp n a (base ⟨a, ha_lt⟩) d * vi) * vm := by simp only [mul_assoc]
    · have ha'_eq : a' = a := by rw [ha'_def]; split_ifs <;> omega
      have hb'_eq : b' = m := by rw [hb'_def]; split_ifs <;> omega
      have hvi : KnotTheory.VirtualTwinGroup.virtualGen i =
          KnotTheory.VirtualTwinGroup.virtualGen ⟨a + 1 + d, hm_lt⟩ :=
        congrArg KnotTheory.VirtualTwinGroup.virtualGen (Fin.ext heq)
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show b' - a' - 1 = d by omega,
        show (⟨a', by omega⟩ : Fin (n - 1)) = ⟨a, ha_lt⟩ from Fin.ext ha'_eq,
        show vtConjUp n a' (base ⟨a, ha_lt⟩) d = vtConjUp n a (base ⟨a, ha_lt⟩) d from
          congrArg (fun u ↦ vtConjUp n u (base ⟨a, ha_lt⟩) d) ha'_eq, hvi]
      simp [← mul_assoc]
    · rcases eq_or_lt_of_le (by omega : m + 1 ≤ (i : ℕ)) with hm1_eq | hm2_lt
      · have ha'_eq : a' = a := by rw [ha'_def]; split_ifs <;> omega
        have hb'_eq : b' = m + 2 := by rw [hb'_def]; split_ifs <;> omega
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [show b' - a' - 1 = d + 2 by omega,
          show (⟨a', by omega⟩ : Fin (n - 1)) = ⟨a, ha_lt⟩ from Fin.ext ha'_eq,
          show vtConjUp n a' (base ⟨a, ha_lt⟩) (d + 2) =
            vtConjUp n a (base ⟨a, ha_lt⟩) (d + 2) from
            congrArg (fun u ↦ vtConjUp n u (base ⟨a, ha_lt⟩) (d + 2)) ha'_eq,
          vtConjUp_succ_of_lt _ (by omega), vtConjUp_succ_of_lt _ hm_lt,
          show (⟨a + 1 + (d + 1), by omega⟩ : Fin (n - 1)) = i from Fin.ext (by omega)]
      · have ha'_eq : a' = a := by rw [ha'_def]; split_ifs <;> omega
        have hb'_eq : b' = m + 1 := by rw [hb'_def]; split_ifs <;> omega
        have hcomm := virtualGen_comm_vtConjUp (k := d + 1) ha_lt base hfar i (by omega)
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [show b' - a' - 1 = d + 1 by omega,
          show (⟨a', by omega⟩ : Fin (n - 1)) = ⟨a, ha_lt⟩ from Fin.ext ha'_eq,
          show vtConjUp n a' (base ⟨a, ha_lt⟩) (d + 1) =
            vtConjUp n a (base ⟨a, ha_lt⟩) (d + 1) from
            congrArg (fun u ↦ vtConjUp n u (base ⟨a, ha_lt⟩) (d + 1)) ha'_eq,
          ← vtConjUp_succ_of_lt _ hm_lt, hcomm]
        simp [mul_assoc]

private lemma transposition_conj_pvtSignedVT {n : ℕ} (i : Fin (n - 1))
    (a b : Fin n) (hab : a ≠ b) :
    KnotTheory.VirtualTwinGroup.virtualGen i * pvtSignedVT n a b hab *
        KnotTheory.VirtualTwinGroup.virtualGen i =
      pvtSignedVT n (BraidGroup.transposition i a) (BraidGroup.transposition i b)
        ((BraidGroup.transposition i).injective.ne hab) := by
  have haux : ∀ (x y : Fin n) (hxy : x < y),
      KnotTheory.VirtualTwinGroup.virtualGen i * pvtSignedVT n x y hxy.ne *
          KnotTheory.VirtualTwinGroup.virtualGen i =
        pvtSignedVT n (BraidGroup.transposition i x) (BraidGroup.transposition i y)
          ((BraidGroup.transposition i).injective.ne hxy.ne) := by
    intro x y hxy
    by_cases heq : (i : ℕ) = x.1 ∧ y.1 - x.1 - 1 = 0
    · rcases heq with ⟨hix, hdiff⟩
      have hx_eq : x = BraidGroup.strand i := Fin.ext (by simp [hix])
      have hy_eq : y = BraidGroup.strandSucc i := Fin.ext (by simp; omega)
      subst hx_eq hy_eq
      simp only [BraidGroup.transposition_apply_strand, BraidGroup.transposition_apply_strandSucc]
      have hlt : BraidGroup.strand i < BraidGroup.strandSucc i := Fin.lt_def.mpr (by simp)
      have hnot : ¬ (BraidGroup.strandSucc i < BraidGroup.strand i) := not_lt.mpr hlt.le
      simp only [pvtSignedVT, hlt, hnot, ↓reduceDIte, pvtGen_adj, mul_inv_rev,
        KnotTheory.VirtualTwinGroup.inv_virtualGen, KnotTheory.VirtualTwinGroup.inv_twinGen,
        mul_assoc, KnotTheory.VirtualTwinGroup.virtualGen_mul_self, mul_one]
    · let base : Fin (n - 1) → KnotTheory.VirtualTwinGroup n :=
        fun m ↦ KnotTheory.VirtualTwinGroup.twinGen m * KnotTheory.VirtualTwinGroup.virtualGen m
      have hfar : ∀ {u v : Fin (n - 1)}, (u : ℕ) + 2 ≤ v ∨ (v : ℕ) + 2 ≤ u →
          KnotTheory.VirtualTwinGroup.virtualGen u * base v *
            KnotTheory.VirtualTwinGroup.virtualGen u = base v := by
        intro u v huv
        let ru := KnotTheory.VirtualTwinGroup.virtualGen u
        let sv := KnotTheory.VirtualTwinGroup.twinGen v
        let rv := KnotTheory.VirtualTwinGroup.virtualGen v
        have h1 : ru * sv = sv * ru := KnotTheory.VirtualTwinGroup.virtualGen_mul_twinGen_comm huv
        have h2 : ru * rv = rv * ru :=
          KnotTheory.VirtualTwinGroup.virtualGen_mul_virtualGen_comm huv
        calc ru * (sv * rv) * ru = (ru * sv) * (rv * ru) := by simp only [mul_assoc]
          _ = (sv * ru) * (ru * rv) := by rw [h1, h2.symm]
          _ = sv * rv := by simp [ru, mul_assoc]
      have had_lt : x.1 + 1 + (y.1 - x.1 - 1) < n := by have := y.isLt; omega
      have hx_mk : (⟨x.1, by omega⟩ : Fin n) = x := Fin.ext rfl
      have hy_mk : (⟨x.1 + 1 + (y.1 - x.1 - 1), had_lt⟩ : Fin n) = y :=
        Fin.ext (by dsimp; omega)
      obtain ⟨_, hab', _, hconj⟩ := virtualGen_conj_vtConjUp base hfar
        (fun huv ↦ virtualGen_conj_twin_mul_virtual huv)
        i x.1 (y.1 - x.1 - 1) had_lt heq
        (BraidGroup.transposition i x : ℕ) (BraidGroup.transposition i y : ℕ)
        (congrArg Fin.val (congrArg (BraidGroup.transposition i) hx_mk.symm))
        (congrArg Fin.val (congrArg (BraidGroup.transposition i) hy_mk.symm))
      have hlt' : BraidGroup.transposition i x < BraidGroup.transposition i y := hab'
      simp only [pvtSignedVT, hxy, hlt', ↓reduceDIte, pvtGen]
      exact hconj
  rcases lt_or_gt_of_ne hab with h | h
  · exact haux a b h
  · have h1 := congrArg Inv.inv (haux b a h)
    simpa only [pvtSignedVT_inv, mul_inv_rev, KnotTheory.VirtualTwinGroup.inv_virtualGen,
      mul_assoc] using h1

private lemma permSection_conj_pvtSignedVT {n : ℕ} (π : Equiv.Perm (Fin n))
    (a b : Fin n) (hab : a ≠ b) :
    KnotTheory.VirtualTwinGroup.permSection n π * pvtSignedVT n a b hab *
        (KnotTheory.VirtualTwinGroup.permSection n π)⁻¹ =
      pvtSignedVT n (π a) (π b) (π.injective.ne hab) := by
  obtain ⟨ω, rfl⟩ := (TauCeti.permCoxeterSystem n).wordProd_surjective π
  rw [permCoxeterSystem_wordProd]
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp only [List.map_cons, List.prod_cons, map_mul,
      KnotTheory.VirtualTwinGroup.permSection_transposition,
      Equiv.Perm.mul_apply, mul_inv_rev, KnotTheory.VirtualTwinGroup.inv_virtualGen]
    let gω := KnotTheory.VirtualTwinGroup.permSection n (ω.map BraidGroup.transposition).prod
    calc KnotTheory.VirtualTwinGroup.virtualGen i * gω * pvtSignedVT n a b hab *
          (gω⁻¹ * KnotTheory.VirtualTwinGroup.virtualGen i)
        = KnotTheory.VirtualTwinGroup.virtualGen i * (gω * pvtSignedVT n a b hab * gω⁻¹) *
            KnotTheory.VirtualTwinGroup.virtualGen i := by simp only [mul_assoc]
      _ = pvtSignedVT n (BraidGroup.transposition i ((ω.map BraidGroup.transposition).prod a))
            (BraidGroup.transposition i ((ω.map BraidGroup.transposition).prod b)) _ := by
          rw [ih]; exact transposition_conj_pvtSignedVT i _ _ _

/-- Disjoint pure virtual twin generators commute in `KnotTheory.VirtualTwinGroup n` (`main.tex`
(2.7), line 240). -/
theorem pvtGen_comm_of_disjoint {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    pvtGen n a b hab * pvtGen n c d hcd = pvtGen n c d hcd * pvtGen n a b hab := by
  have swap_ne {x y z : Fin n} (hzx : z ≠ x) : Equiv.swap x y z ≠ y :=
    fun h ↦ hzx ((Equiv.swap x y).injective (h.trans (Equiv.swap_apply_left x y).symm))
  have hn4 : 4 ≤ n := by
    have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
    have := Fin.val_ne_of_ne hab.ne; have := Fin.val_ne_of_ne hcd.ne
    have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne had
    have := Fin.val_ne_of_ne hbc; have := Fin.val_ne_of_ne hbd; omega
  let q₀ : Fin n := ⟨0, by omega⟩; let q₁ : Fin n := ⟨1, by omega⟩
  let q₂ : Fin n := ⟨2, by omega⟩; let q₃ : Fin n := ⟨3, by omega⟩
  let σ₀ := Equiv.swap a q₀
  let b₁ := σ₀ b; let c₁ := σ₀ c; let d₁ := σ₀ d
  have hb₁0 : b₁ ≠ q₀ := swap_ne hab.ne.symm
  have hc₁0 : c₁ ≠ q₀ := swap_ne hac.symm
  have hd₁0 : d₁ ≠ q₀ := swap_ne had.symm
  let σ₁ := Equiv.swap b₁ q₁
  have hσ₁0 : σ₁ q₀ = q₀ :=
    Equiv.swap_apply_of_ne_of_ne hb₁0.symm (by simp [q₀, q₁, Fin.ext_iff])
  let c₂ := σ₁ c₁; let d₂ := σ₁ d₁
  have hc₂0 : c₂ ≠ q₀ := by rw [← hσ₁0]; exact σ₁.injective.ne hc₁0
  have hd₂0 : d₂ ≠ q₀ := by rw [← hσ₁0]; exact σ₁.injective.ne hd₁0
  have hc₂1 : c₂ ≠ q₁ := swap_ne (σ₀.injective.ne hbc.symm)
  have hd₂1 : d₂ ≠ q₁ := swap_ne (σ₀.injective.ne hbd.symm)
  let σ₂ := Equiv.swap c₂ q₂
  have hσ₂0 : σ₂ q₀ = q₀ :=
    Equiv.swap_apply_of_ne_of_ne hc₂0.symm (by simp [q₀, q₂, Fin.ext_iff])
  have hσ₂1 : σ₂ q₁ = q₁ :=
    Equiv.swap_apply_of_ne_of_ne hc₂1.symm (by simp [q₁, q₂, Fin.ext_iff])
  let d₃ := σ₂ d₂
  have hd₃0 : d₃ ≠ q₀ := by rw [← hσ₂0]; exact σ₂.injective.ne hd₂0
  have hd₃1 : d₃ ≠ q₁ := by rw [← hσ₂1]; exact σ₂.injective.ne hd₂1
  have hd₃2 : d₃ ≠ q₂ := swap_ne (σ₁.injective.ne (σ₀.injective.ne hcd.ne.symm))
  let σ₃ := Equiv.swap d₃ q₃
  have hσ₃0 : σ₃ q₀ = q₀ :=
    Equiv.swap_apply_of_ne_of_ne hd₃0.symm (by simp [q₀, q₃, Fin.ext_iff])
  have hσ₃1 : σ₃ q₁ = q₁ :=
    Equiv.swap_apply_of_ne_of_ne hd₃1.symm (by simp [q₁, q₃, Fin.ext_iff])
  have hσ₃2 : σ₃ q₂ = q₂ :=
    Equiv.swap_apply_of_ne_of_ne hd₃2.symm (by simp [q₂, q₃, Fin.ext_iff])
  let σ : Equiv.Perm (Fin n) := σ₃ * σ₂ * σ₁ * σ₀
  let π : Equiv.Perm (Fin n) := σ⁻¹
  have hπ0 : π q₀ = a := Equiv.Perm.inv_eq_iff_eq.mpr (by simp [σ, σ₀, hσ₁0, hσ₂0, hσ₃0])
  have hπ1 : π q₁ = b := Equiv.Perm.inv_eq_iff_eq.mpr (by simp [σ, b₁, σ₁, hσ₂1, hσ₃1])
  have hπ2 : π q₂ = c := Equiv.Perm.inv_eq_iff_eq.mpr (by simp [σ, c₁, c₂, σ₂, hσ₃2])
  have hπ3 : π q₃ = d := Equiv.Perm.inv_eq_iff_eq.mpr (by simp [σ, d₁, d₂, d₃, σ₃])
  have hq01 : q₀ < q₁ := Fin.lt_def.mpr (by dsimp [q₀, q₁]; omega)
  have hq23 : q₂ < q₃ := Fin.lt_def.mpr (by dsimp [q₂, q₃]; omega)
  have hbase_comm : pvtSignedVT n q₀ q₁ hq01.ne * pvtSignedVT n q₂ q₃ hq23.ne =
      pvtSignedVT n q₂ q₃ hq23.ne * pvtSignedVT n q₀ q₁ hq01.ne := by
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩; let i₂ : Fin (n - 1) := ⟨2, by omega⟩
    let s₀ := KnotTheory.VirtualTwinGroup.twinGen i₀
    let r₀ := KnotTheory.VirtualTwinGroup.virtualGen i₀
    let s₂ := KnotTheory.VirtualTwinGroup.twinGen i₂
    let r₂ := KnotTheory.VirtualTwinGroup.virtualGen i₂
    have h02 : (i₀ : ℕ) + 2 ≤ i₂ ∨ (i₂ : ℕ) + 2 ≤ i₀ := Or.inl (by dsimp [i₀, i₂]; omega)
    have hp01 : pvtSignedVT n q₀ q₁ hq01.ne = s₀ * r₀ := by
      simp only [pvtSignedVT, hq01, ↓reduceDIte]; rfl
    have hp23 : pvtSignedVT n q₂ q₃ hq23.ne = s₂ * r₂ := by
      simp only [pvtSignedVT, hq23, ↓reduceDIte]; rfl
    rw [hp01, hp23]
    calc (s₀ * r₀) * (s₂ * r₂) = (s₀ * s₂) * (r₀ * r₂) := by
          rw [mul_assoc, ← mul_assoc r₀,
            KnotTheory.VirtualTwinGroup.virtualGen_mul_twinGen_comm h02]
          simp only [s₀, r₀, s₂, r₂, mul_assoc]
      _ = (s₂ * r₂) * (s₀ * r₀) := by
          rw [KnotTheory.VirtualTwinGroup.twinGen_mul_twinGen_comm h02,
            KnotTheory.VirtualTwinGroup.virtualGen_mul_virtualGen_comm h02, mul_assoc,
            ← mul_assoc s₀, ← KnotTheory.VirtualTwinGroup.virtualGen_mul_twinGen_comm h02.symm]
          simp only [s₀, r₀, s₂, r₂, mul_assoc]
  have hsab : pvtSignedVT n (π q₀) (π q₁) (π.injective.ne hq01.ne) = pvtGen n a b hab :=
    (pvtSignedVT_congr hπ0 hπ1 _ hab.ne).trans (by simp [pvtSignedVT, hab])
  have hscd : pvtSignedVT n (π q₂) (π q₃) (π.injective.ne hq23.ne) = pvtGen n c d hcd :=
    (pvtSignedVT_congr hπ2 hπ3 _ hcd.ne).trans (by simp [pvtSignedVT, hcd])
  have hconj1 := (permSection_conj_pvtSignedVT π q₀ q₁ hq01.ne).trans hsab
  have hconj2 := (permSection_conj_pvtSignedVT π q₂ q₃ hq23.ne).trans hscd
  rw [← hconj1, ← hconj2]
  let gπ := KnotTheory.VirtualTwinGroup.permSection n π
  calc (gπ * pvtSignedVT n q₀ q₁ hq01.ne * gπ⁻¹) * (gπ * pvtSignedVT n q₂ q₃ hq23.ne * gπ⁻¹)
      = gπ * (pvtSignedVT n q₀ q₁ hq01.ne * pvtSignedVT n q₂ q₃ hq23.ne) * gπ⁻¹ := by group
    _ = (gπ * pvtSignedVT n q₂ q₃ hq23.ne * gπ⁻¹) *
          (gπ * pvtSignedVT n q₀ q₁ hq01.ne * gπ⁻¹) := by rw [hbase_comm]; group

/-- Generating alphabet $\{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n \mid i < j\}$ of the
pure virtual twin group $PVT_n$ (`main.tex` line 238). -/
abbrev PureVirtualTwinGen (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- Defining far-commutation relators $\lambda_{i,j} \lambda_{k,l} = \lambda_{k,l} \lambda_{i,j}$
for pairwise distinct $i, j, k, l$ (`main.tex` (2.7), lines 240–242). -/
inductive PureVirtualTwinRel (n : ℕ) : FreeGroup (PureVirtualTwinGen n) → Prop
  | far_comm (p q : PureVirtualTwinGen n)
      (h11 : p.1.1 ≠ q.1.1) (h12 : p.1.1 ≠ q.1.2)
      (h21 : p.1.2 ≠ q.1.1) (h22 : p.1.2 ≠ q.1.2) :
      PureVirtualTwinRel n
        (FreeGroup.of p * FreeGroup.of q * (FreeGroup.of q * FreeGroup.of p)⁻¹)

/-- Relator set of the presented pure virtual twin group `PureVirtualTwinGroup n`. -/
def pureVirtualTwinRels (n : ℕ) : Set (FreeGroup (PureVirtualTwinGen n)) :=
  {r | PureVirtualTwinRel n r}

/-- Presented pure virtual twin group on generators $\lambda_{i,j}$ ($1 \le i < j \le n$) subject
to disjoint commutation (`main.tex` (2.7)). -/
def PureVirtualTwinGroup (n : ℕ) : Type :=
  PresentedGroup (pureVirtualTwinRels n)
deriving Group, Inhabited

/-- Elementary generator $\lambda_{a,b}$ ($a < b$) in `PureVirtualTwinGroup n`. -/
def PureVirtualTwinGroup.gen {n : ℕ} (a b : Fin n) (hab : a < b) : PureVirtualTwinGroup n :=
  PresentedGroup.of (rels := pureVirtualTwinRels n) ⟨(a, b), hab⟩

private lemma PureVirtualTwinGroup.gen_congr {n : ℕ} {a a' b b' : Fin n}
    (ha : a = a') (hb : b = b') (hab : a < b) (hab' : a' < b') :
    PureVirtualTwinGroup.gen a b hab = PureVirtualTwinGroup.gen a' b' hab' := by
  subst ha hb; rfl

theorem PureVirtualTwinGroup.gen_comm_of_disjoint {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    PureVirtualTwinGroup.gen a b hab * PureVirtualTwinGroup.gen c d hcd =
      PureVirtualTwinGroup.gen c d hcd * PureVirtualTwinGroup.gen a b hab := by
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := pureVirtualTwinRels n)
    (PureVirtualTwinRel.far_comm ⟨(a, b), hab⟩ ⟨(c, d), hcd⟩ hac had hbc hbd)
  rw [map_mul, map_mul] at hmk
  exact hmk

/-- Signed generator in `PureVirtualTwinGroup n` for arbitrary `a ≠ b`: `gen a b` when `a < b`,
and `(gen b a)⁻¹` when `b < a`. -/
def pvtSignedGen {n : ℕ} (a b : Fin n) (hab : a ≠ b) : PureVirtualTwinGroup n :=
  if h : a < b then PureVirtualTwinGroup.gen a b h
  else (PureVirtualTwinGroup.gen b a (lt_of_le_of_ne (not_lt.mp h) hab.symm))⁻¹

@[simp]
theorem pvtSignedGen_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    pvtSignedGen a b hab.ne = PureVirtualTwinGroup.gen a b hab := by
  simp [pvtSignedGen, hab]

@[simp]
theorem pvtSignedGen_inv {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (pvtSignedGen a b hab)⁻¹ = pvtSignedGen b a hab.symm := by
  rcases lt_or_gt_of_ne hab with h | h <;> simp [pvtSignedGen, h, not_lt.mpr h.le]

theorem pvtSignedGen_comm_of_disjoint {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    pvtSignedGen a b hab * pvtSignedGen c d hcd =
      pvtSignedGen c d hcd * pvtSignedGen a b hab := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · simp only [pvtSignedGen_of_lt h1, pvtSignedGen_of_lt h2]
    exact PureVirtualTwinGroup.gen_comm_of_disjoint h1 h2 hac had hbc hbd
  · rw [← pvtSignedGen_inv d c h2.ne, pvtSignedGen_of_lt h1, pvtSignedGen_of_lt h2]
    exact (Commute.inv_right
      (PureVirtualTwinGroup.gen_comm_of_disjoint h1 h2 had hac hbd hbc)).eq
  · rw [← pvtSignedGen_inv b a h1.ne, pvtSignedGen_of_lt h1, pvtSignedGen_of_lt h2]
    exact (Commute.inv_left
      (PureVirtualTwinGroup.gen_comm_of_disjoint h1 h2 hbc hbd hac had)).eq
  · rw [← pvtSignedGen_inv b a h1.ne, ← pvtSignedGen_inv d c h2.ne,
      pvtSignedGen_of_lt h1, pvtSignedGen_of_lt h2]
    exact (Commute.inv_inv
      (PureVirtualTwinGroup.gen_comm_of_disjoint h1 h2 hbd hbc had hac)).eq

/-- Endomorphism of `PureVirtualTwinGroup n` induced by a strand permutation
`π : Equiv.Perm (Fin n)` mapping $\lambda_{a,b} \mapsto \lambda_{\pi(a),\pi(b)}$. -/
def pvtPermEndo {n : ℕ} (π : Equiv.Perm (Fin n)) :
    PureVirtualTwinGroup n →* PureVirtualTwinGroup n :=
  PresentedGroup.toGroup (rels := pureVirtualTwinRels n)
    (f := fun p : PureVirtualTwinGen n ↦
      pvtSignedGen (π p.1.1) (π p.1.2) (π.injective.ne p.2.ne)) <| by
    rintro r ⟨p, q, h11, h12, h21, h22⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exact pvtSignedGen_comm_of_disjoint (π.injective.ne p.2.ne) (π.injective.ne q.2.ne)
      (π.injective.ne h11) (π.injective.ne h12) (π.injective.ne h21) (π.injective.ne h22)

@[simp]
theorem pvtPermEndo_gen {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a < b) :
    pvtPermEndo π (PureVirtualTwinGroup.gen a b hab) =
      pvtSignedGen (π a) (π b) (π.injective.ne hab.ne) :=
  PresentedGroup.toGroup.of _

@[simp]
theorem pvtPermEndo_pvtSignedGen {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    pvtPermEndo π (pvtSignedGen a b hab) =
      pvtSignedGen (π a) (π b) (π.injective.ne hab) := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [pvtSignedGen_of_lt h]
  · rw [← pvtSignedGen_inv b a h.ne, map_inv, pvtSignedGen_of_lt h, pvtPermEndo_gen,
      pvtSignedGen_inv]

theorem pvtPermEndo_one (n : ℕ) :
    pvtPermEndo (1 : Equiv.Perm (Fin n)) = MonoidHom.id (PureVirtualTwinGroup n) := by
  apply PresentedGroup.ext
  rintro ⟨⟨a, b⟩, hab⟩
  change pvtPermEndo 1 (PureVirtualTwinGroup.gen a b hab) = PureVirtualTwinGroup.gen a b hab
  simp [pvtSignedGen_of_lt hab]

theorem pvtPermEndo_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    pvtPermEndo (π₁ * π₂) = (pvtPermEndo π₁).comp (pvtPermEndo π₂) := by
  apply PresentedGroup.ext
  rintro ⟨⟨a, b⟩, hab⟩
  change pvtPermEndo (π₁ * π₂) (PureVirtualTwinGroup.gen a b hab) =
    pvtPermEndo π₁ (pvtPermEndo π₂ (PureVirtualTwinGroup.gen a b hab))
  simp

/-- Symmetric-group action `Equiv.Perm (Fin n) →* MulAut (PureVirtualTwinGroup n)` permuting strand
indices of the generators $\lambda_{a,b}$. -/
def pvtPermAct (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (PureVirtualTwinGroup n) where
  toFun π :=
    { toFun := pvtPermEndo π
      invFun := pvtPermEndo π⁻¹
      left_inv := fun x ↦ by
        have h := DFunLike.congr_fun (pvtPermEndo_mul π⁻¹ π) x
        simpa [pvtPermEndo_one] using h.symm
      right_inv := fun x ↦ by
        have h := DFunLike.congr_fun (pvtPermEndo_mul π π⁻¹) x
        simpa [pvtPermEndo_one] using h.symm
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x ↦ DFunLike.congr_fun (pvtPermEndo_one n) x
  map_mul' π₁ π₂ := MulEquiv.ext fun x ↦ DFunLike.congr_fun (pvtPermEndo_mul π₁ π₂) x

@[simp]
theorem pvtPermAct_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : PureVirtualTwinGroup n) :
    pvtPermAct n π x = pvtPermEndo π x := by
  rfl

/-- Canonical homomorphism `PureVirtualTwinGroup n →* KnotTheory.VirtualTwinGroup.pureSubgroup n`
mapping each abstract generator `gen a b` to `⟨pvtGen n a b, pvtGen_mem_pureSubgroup n a b⟩`. -/
def pvtToSubgroupHom (n : ℕ) :
    PureVirtualTwinGroup n →* KnotTheory.VirtualTwinGroup.pureSubgroup n :=
  PresentedGroup.toGroup (rels := pureVirtualTwinRels n)
    (f := fun p : PureVirtualTwinGen n ↦
      ⟨pvtGen n p.1.1 p.1.2 p.2, pvtGen_mem_pureSubgroup n p.1.1 p.1.2 p.2⟩) <| by
    rintro r ⟨p, q, h11, h12, h21, h22⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exact Subtype.ext (pvtGen_comm_of_disjoint p.2 q.2 h11 h12 h21 h22)

@[simp]
theorem coe_pvtToSubgroupHom_gen {n : ℕ} (a b : Fin n) (hab : a < b) :
    (pvtToSubgroupHom n (PureVirtualTwinGroup.gen a b hab) : KnotTheory.VirtualTwinGroup n) =
      pvtGen n a b hab :=
  congrArg Subtype.val (PresentedGroup.toGroup.of _)

private lemma coe_pvtToSubgroupHom_pvtSignedGen {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (pvtToSubgroupHom n (pvtSignedGen a b hab) : KnotTheory.VirtualTwinGroup n) =
      pvtSignedVT n a b hab := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [pvtSignedVT, h]
  · rw [← pvtSignedGen_inv b a h.ne, map_inv, Subgroup.coe_inv, pvtSignedGen_of_lt h,
      coe_pvtToSubgroupHom_gen]
    simp [pvtSignedVT, not_lt.mpr h.le]

private lemma transposition_fix_strand_of_far {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    BraidGroup.transposition i (BraidGroup.strand j) = BraidGroup.strand j ∧
      BraidGroup.transposition i (BraidGroup.strandSucc j) = BraidGroup.strandSucc j := by
  rw [BraidGroup.transposition_eq_swap]
  exact ⟨Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)⟩

/-- Forward homomorphism `VT_n →* PureVirtualTwinGroup n ⋊ S_n` sending
`virtualGen i ↦ inr (transposition i)` and `twinGen i ↦ inl λ_{i,i+1} * inr (transposition i)`. -/
def vtToPvtSemidirectHom (n : ℕ) :
    KnotTheory.VirtualTwinGroup n →*
      PureVirtualTwinGroup n ⋊[pvtPermAct n] Equiv.Perm (Fin n) :=
  KnotTheory.VirtualTwinGroup.lift
    (fun i ↦
      SemidirectProduct.inl
          (PureVirtualTwinGroup.gen (BraidGroup.strand i) (BraidGroup.strandSucc i)
            (Fin.lt_def.mpr (by simp))) *
        SemidirectProduct.inr (BraidGroup.transposition i))
    (fun i ↦ SemidirectProduct.inr (BraidGroup.transposition i))
    (fun i ↦ by
      have hlt : BraidGroup.strand i < BraidGroup.strandSucc i := Fin.lt_def.mpr (by simp)
      ext
      · simp [BraidGroup.transposition_apply_strand, BraidGroup.transposition_apply_strandSucc,
          ← pvtSignedGen_inv (BraidGroup.strand i) (BraidGroup.strandSucc i) hlt.ne,
          pvtSignedGen_of_lt hlt]
      · simp [BraidGroup.transposition_mul_self])
    (fun {i j} h ↦ by
      have hlti : BraidGroup.strand i < BraidGroup.strandSucc i := Fin.lt_def.mpr (by simp)
      have hltj : BraidGroup.strand j < BraidGroup.strandSucc j := Fin.lt_def.mpr (by simp)
      obtain ⟨hij0, hij1⟩ := transposition_fix_strand_of_far h
      obtain ⟨hji0, hji1⟩ := transposition_fix_strand_of_far h.symm
      have hpcomm := PureVirtualTwinGroup.gen_comm_of_disjoint hlti hltj
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      ext
      · simp [hij0, hij1, hji0, hji1, pvtSignedGen_of_lt hlti, pvtSignedGen_of_lt hltj, hpcomm]
      · simp [BraidGroup.transposition_mul_transposition_comm h])
    (fun i ↦ by rw [← map_mul, BraidGroup.transposition_mul_self, map_one])
    (fun {i j} h ↦ by rw [← map_mul, ← map_mul, BraidGroup.transposition_mul_transposition_comm h])
    (fun {i j} h ↦ by simp only [← map_mul, BraidGroup.transposition_braid (Or.inl h)])
    (fun {i j} h ↦ by
      have hltj : BraidGroup.strand j < BraidGroup.strandSucc j := Fin.lt_def.mpr (by simp)
      obtain ⟨hij0, hij1⟩ := transposition_fix_strand_of_far h
      ext
      · simp [hij0, hij1, pvtSignedGen_of_lt hltj]
      · simp [BraidGroup.transposition_mul_transposition_comm h])
    (fun {i j} hij ↦ by
      have hltj : BraidGroup.strand j < BraidGroup.strandSucc j := Fin.lt_def.mpr (by simp)
      have hji : BraidGroup.strandSucc i = BraidGroup.strand j := Fin.ext (by simp [← hij])
      have hact0 :
          BraidGroup.transposition i (BraidGroup.transposition j (BraidGroup.strand i)) =
            BraidGroup.strand j := by
        have h1 : BraidGroup.transposition j (BraidGroup.strand i) = BraidGroup.strand i := by
          rw [BraidGroup.transposition_eq_swap]
          exact Equiv.swap_apply_of_ne_of_ne
            (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        rw [h1, BraidGroup.transposition_apply_strand, hji]
      have hact1 :
          BraidGroup.transposition i (BraidGroup.transposition j (BraidGroup.strandSucc i)) =
            BraidGroup.strandSucc j := by
        rw [hji, BraidGroup.transposition_apply_strand, BraidGroup.transposition_eq_swap]
        exact Equiv.swap_apply_of_ne_of_ne
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      ext
      · simp [hact0, hact1, pvtSignedGen_of_lt hltj]
      · simp [BraidGroup.transposition_braid (Or.inl hij)])

/-- Inverse homomorphism `PureVirtualTwinGroup n ⋊ S_n →* VT_n`. -/
noncomputable def pvtSemidirectToVtHom (n : ℕ) :
    PureVirtualTwinGroup n ⋊[pvtPermAct n] Equiv.Perm (Fin n) →* KnotTheory.VirtualTwinGroup n :=
  SemidirectProduct.lift
    ((KnotTheory.VirtualTwinGroup.pureSubgroup n).subtype.comp (pvtToSubgroupHom n))
    (KnotTheory.VirtualTwinGroup.permSection n)
    (fun π ↦ by
      apply PresentedGroup.ext
      rintro ⟨⟨a, b⟩, hab⟩
      change (pvtToSubgroupHom n (pvtPermEndo π (PureVirtualTwinGroup.gen a b hab)) :
          KnotTheory.VirtualTwinGroup n) =
        KnotTheory.VirtualTwinGroup.permSection n π *
          (pvtToSubgroupHom n (PureVirtualTwinGroup.gen a b hab) :
            KnotTheory.VirtualTwinGroup n) *
          (KnotTheory.VirtualTwinGroup.permSection n π)⁻¹
      rw [coe_pvtToSubgroupHom_gen, pvtPermEndo_gen, coe_pvtToSubgroupHom_pvtSignedGen]
      have hconj := permSection_conj_pvtSignedVT π a b hab.ne
      simp only [pvtSignedVT, hab, ↓reduceDIte] at hconj
      exact hconj.symm)

@[simp]
theorem pvtSemidirectToVtHom_inl (n : ℕ) (x : PureVirtualTwinGroup n) :
    pvtSemidirectToVtHom n (SemidirectProduct.inl x) = (pvtToSubgroupHom n x).1 := by
  unfold pvtSemidirectToVtHom; exact SemidirectProduct.lift_inl _ _ _ x

@[simp]
theorem pvtSemidirectToVtHom_inr (n : ℕ) (π : Equiv.Perm (Fin n)) :
    pvtSemidirectToVtHom n (SemidirectProduct.inr π) =
      KnotTheory.VirtualTwinGroup.permSection n π := by
  unfold pvtSemidirectToVtHom; exact SemidirectProduct.lift_inr _ _ _ π

/-- Semidirect product isomorphism `VT_n ≃* PureVirtualTwinGroup n ⋊ S_n` (`main.tex` line 250). -/
noncomputable def vtMulEquivPvtSemidirect (n : ℕ) :
    KnotTheory.VirtualTwinGroup n ≃*
      PureVirtualTwinGroup n ⋊[pvtPermAct n] Equiv.Perm (Fin n) where
  toFun := vtToPvtSemidirectHom n
  invFun := pvtSemidirectToVtHom n
  left_inv g := by
    have hcomp : (pvtSemidirectToVtHom n).comp (vtToPvtSemidirectHom n) =
        MonoidHom.id (KnotTheory.VirtualTwinGroup n) :=
      KnotTheory.VirtualTwinGroup.hom_ext
        (fun i ↦ by simp [vtToPvtSemidirectHom, mul_assoc])
        (fun i ↦ by simp [vtToPvtSemidirectHom])
    exact DFunLike.congr_fun hcomp g
  right_inv x := by
    have hsec : (vtToPvtSemidirectHom n).comp (KnotTheory.VirtualTwinGroup.permSection n) =
        SemidirectProduct.inr :=
      (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
        simp [TauCeti.permCoxeterSystem_simple, vtToPvtSemidirectHom]
    have hconjUp : ∀ (a d : ℕ) (hd : a + 1 + d < n),
        vtToPvtSemidirectHom n (vtConjUp n a
          (KnotTheory.VirtualTwinGroup.twinGen ⟨a, by omega⟩ *
            KnotTheory.VirtualTwinGroup.virtualGen ⟨a, by omega⟩) d) =
          SemidirectProduct.inl (PureVirtualTwinGroup.gen ⟨a, by omega⟩ ⟨a + 1 + d, hd⟩
            (Fin.lt_def.mpr (by dsimp; omega))) := by
      intro a d
      induction d with
      | zero =>
        intro hd
        let i : Fin (n - 1) := ⟨a, by omega⟩
        have h1 : (⟨a, by omega⟩ : Fin n) = BraidGroup.strand i := Fin.ext (by simp [i])
        have h2 : (⟨a + 1 + 0, hd⟩ : Fin n) = BraidGroup.strandSucc i := Fin.ext (by simp [i])
        rw [vtConjUp_zero]
        change vtToPvtSemidirectHom n
          (KnotTheory.VirtualTwinGroup.twinGen i * KnotTheory.VirtualTwinGroup.virtualGen i) = _
        rw [map_mul]
        simp only [vtToPvtSemidirectHom, KnotTheory.VirtualTwinGroup.lift_twinGen,
          KnotTheory.VirtualTwinGroup.lift_virtualGen, mul_assoc, ← map_mul,
          BraidGroup.transposition_mul_self, map_one, mul_one]
        exact congrArg SemidirectProduct.inl (PureVirtualTwinGroup.gen_congr h1.symm h2.symm _ _)
      | succ d ih =>
        intro hd
        have hlt : a + 1 + d < n - 1 := by omega
        let j : Fin (n - 1) := ⟨a + 1 + d, hlt⟩
        rw [vtConjUp_succ_of_lt _ hlt, map_mul, map_mul, ih (by omega)]
        have hvj : vtToPvtSemidirectHom n (KnotTheory.VirtualTwinGroup.virtualGen j) =
            SemidirectProduct.inr (BraidGroup.transposition j) := by simp [vtToPvtSemidirectHom]
        rw [hvj]
        have ht1 : BraidGroup.transposition j ⟨a, by omega⟩ = ⟨a, by omega⟩ := by
          rw [BraidGroup.transposition_eq_swap]
          exact Equiv.swap_apply_of_ne_of_ne
            (by simp [j, Fin.ext_iff]; omega) (by simp [j, Fin.ext_iff]; omega)
        have ht2 : BraidGroup.transposition j ⟨a + 1 + d, by omega⟩ = ⟨a + 1 + (d + 1), hd⟩ := by
          have hs : (⟨a + 1 + d, by omega⟩ : Fin n) = BraidGroup.strand j := Fin.ext (by simp [j])
          rw [hs, BraidGroup.transposition_apply_strand]; exact Fin.ext (by simp [j]; omega)
        have hlt' : BraidGroup.transposition j ⟨a, by omega⟩ <
            BraidGroup.transposition j ⟨a + 1 + d, by omega⟩ := by
          rw [ht1, ht2]; exact Fin.lt_def.mpr (by dsimp; omega)
        have hinv : BraidGroup.transposition j = (BraidGroup.transposition j)⁻¹ :=
          (inv_eq_of_mul_eq_one_right (BraidGroup.transposition_mul_self j)).symm
        nth_rw 2 [hinv]
        rw [← SemidirectProduct.inl_aut]
        refine congrArg SemidirectProduct.inl ?_
        rw [pvtPermAct_apply, pvtPermEndo_gen, pvtSignedGen_of_lt hlt']
        exact PureVirtualTwinGroup.gen_congr ht1 ht2 _ _
    have hinl : ((vtToPvtSemidirectHom n).comp (pvtSemidirectToVtHom n)).comp
        SemidirectProduct.inl = (MonoidHom.id _).comp SemidirectProduct.inl := by
      apply PresentedGroup.ext
      rintro ⟨⟨a, b⟩, hab⟩
      have hab_val : a.1 < b.1 := hab; have hb_lt : b.1 < n := b.isLt
      change vtToPvtSemidirectHom n
        (pvtSemidirectToVtHom n (SemidirectProduct.inl (PureVirtualTwinGroup.gen a b hab))) =
        SemidirectProduct.inl (PureVirtualTwinGroup.gen a b hab)
      rw [pvtSemidirectToVtHom_inl, coe_pvtToSubgroupHom_gen]
      unfold pvtGen
      have hb_eq : (⟨a.1 + 1 + (b.1 - a.1 - 1), by omega⟩ : Fin n) = b :=
        Fin.ext (by dsimp; omega)
      exact (hconjUp a.1 (b.1 - a.1 - 1) (by omega)).trans
        (congrArg SemidirectProduct.inl (PureVirtualTwinGroup.gen_congr rfl hb_eq _ _))
    have hinr : ((vtToPvtSemidirectHom n).comp (pvtSemidirectToVtHom n)).comp
        SemidirectProduct.inr = (MonoidHom.id _).comp SemidirectProduct.inr := by
      ext π : 1
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, pvtSemidirectToVtHom_inr]
      exact DFunLike.congr_fun hsec π
    exact DFunLike.congr_fun (SemidirectProduct.hom_ext hinl hinr) x
  map_mul' := map_mul _

theorem rightHom_vtMulEquivPvtSemidirect (n : ℕ) (g : KnotTheory.VirtualTwinGroup n) :
    (vtMulEquivPvtSemidirect n g).right = KnotTheory.VirtualTwinGroup.permHom n g := by
  have hhom : SemidirectProduct.rightHom.comp (vtToPvtSemidirectHom n) =
      KnotTheory.VirtualTwinGroup.permHom n := by
    refine KnotTheory.VirtualTwinGroup.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) <;>
      simp [vtToPvtSemidirectHom]
  exact DFunLike.congr_fun hhom g

/-- **Presentation Isomorphism for the Pure Virtual Twin Group $PVT_n$** (`main.tex` (2.7)–(2.9),
lines 238–247): `PureVirtualTwinGroup n` is canonically isomorphic to
`KnotTheory.VirtualTwinGroup.pureSubgroup n` via $\lambda_{a,b} \mapsto \mathrm{pvtGen}\,n\,a\,b$.
-/
noncomputable def pvtPresentationEquiv (n : ℕ) :
    PureVirtualTwinGroup n ≃* KnotTheory.VirtualTwinGroup.pureSubgroup n where
  toFun := pvtToSubgroupHom n
  invFun g := (vtMulEquivPvtSemidirect n g.1).left
  left_inv x := by
    have hsymm : (vtMulEquivPvtSemidirect n).symm (SemidirectProduct.inl x) =
        (pvtToSubgroupHom n x).1 := pvtSemidirectToVtHom_inl n x
    change (vtMulEquivPvtSemidirect n (pvtToSubgroupHom n x).1).left = x
    rw [← hsymm, MulEquiv.apply_symm_apply, SemidirectProduct.left_inl]
  right_inv g := by
    apply Subtype.ext
    have hr : (vtMulEquivPvtSemidirect n g.1).right = 1 :=
      (rightHom_vtMulEquivPvtSemidirect n g.1).trans g.2
    have hinl : SemidirectProduct.inl (vtMulEquivPvtSemidirect n g.1).left =
        vtMulEquivPvtSemidirect n g.1 := by
      have h := SemidirectProduct.inl_left_mul_inr_right (vtMulEquivPvtSemidirect n g.1)
      rw [hr, map_one, mul_one] at h; exact h
    have hsymm : (pvtToSubgroupHom n (vtMulEquivPvtSemidirect n g.1).left).1 =
        (vtMulEquivPvtSemidirect n).symm
          (SemidirectProduct.inl (vtMulEquivPvtSemidirect n g.1).left) :=
      (pvtSemidirectToVtHom_inl n _).symm
    change (pvtToSubgroupHom n (vtMulEquivPvtSemidirect n g.1).left).1 = g.1
    rw [hsymm, hinl, MulEquiv.symm_apply_apply]
  map_mul' := map_mul _

@[simp]
theorem coe_pvtPresentationEquiv_gen {n : ℕ} (a b : Fin n) (hab : a < b) :
    (pvtPresentationEquiv n (PureVirtualTwinGroup.gen a b hab) :
        KnotTheory.VirtualTwinGroup n) = pvtGen n a b hab :=
  coe_pvtToSubgroupHom_gen a b hab

end PureVirtualTwinPresentation

/-! ### Definitions 2.1 and 2.2: $h$-local representations (`main.tex` lines 256–301) -/

section HLocalRepresentations

/-- Place an `h × h` complex matrix `M` into the contiguous block `{i, ..., i + h - 1}` of an
`m × m` complex matrix (`i + h ≤ m`), acting as the identity outside that block. -/
def blockH (m h i : ℕ) (_hi : i + h ≤ m) (M : Matrix (Fin h) (Fin h) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun r s : Fin m ↦
    if hr : i ≤ (r : ℕ) ∧ (r : ℕ) < i + h then
      if hs : i ≤ (s : ℕ) ∧ (s : ℕ) < i + h then
        M ⟨(r : ℕ) - i, by omega⟩ ⟨(s : ℕ) - i, by omega⟩
      else 0
    else if r = s then 1 else 0

theorem blockH_def (m h i : ℕ) (hi : i + h ≤ m) (M : Matrix (Fin h) (Fin h) ℂ) :
    blockH m h i hi M = Matrix.of fun r s : Fin m ↦
      if hr : i ≤ (r : ℕ) ∧ (r : ℕ) < i + h then
        if hs : i ≤ (s : ℕ) ∧ (s : ℕ) < i + h then
          M ⟨(r : ℕ) - i, by omega⟩ ⟨(s : ℕ) - i, by omega⟩
        else 0
      else if r = s then 1 else 0 := by rfl

@[simp]
theorem blockH_one (m h i : ℕ) (hi : i + h ≤ m) :
    blockH m h i hi 1 = 1 := by
  ext r s
  rw [blockH_def, Matrix.of_apply, Matrix.one_apply]
  by_cases hr : i ≤ (r : ℕ) ∧ (r : ℕ) < i + h
  · simp only [hr, and_self, ↓reduceDIte]
    by_cases hs : i ≤ (s : ℕ) ∧ (s : ℕ) < i + h
    · simp only [hs, and_self, ↓reduceDIte, Matrix.one_apply]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : (⟨(r : ℕ) - i, by omega⟩ : Fin h) ≠ ⟨(s : ℕ) - i, by omega⟩ := by
          intro heq; apply hrs; ext; have := congrArg Fin.val heq; dsimp at this; omega
        simp [hne, hrs]
    · have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
      simp [hs, hrs]
  · simp [hr]

theorem blockH_mul (m h i : ℕ) (hi : i + h ≤ m) (M N : Matrix (Fin h) (Fin h) ℂ) :
    blockH m h i hi (M * N) = blockH m h i hi M * blockH m h i hi N := by
  ext r s
  rw [Matrix.mul_apply]
  by_cases hr : i ≤ (r : ℕ) ∧ (r : ℕ) < i + h
  · by_cases hs : i ≤ (s : ℕ) ∧ (s : ℕ) < i + h
    · have hsum_out : ∑ k : Fin m, blockH m h i hi M r k * blockH m h i hi N k s =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ (k : ℕ) ∧ (k : ℕ) < i + h),
            blockH m h i hi M r k * blockH m h i hi N k s := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
        rw [Finset.mem_filter] at hk
        have hnot : ¬ (i ≤ (k : ℕ) ∧ (k : ℕ) < i + h) := fun h ↦ hk ⟨Finset.mem_univ _, h⟩
        simp [blockH, hr, hnot]
      rw [hsum_out]
      have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ (k : ℕ) ∧ (k : ℕ) < i + h),
            blockH m h i hi M r k * blockH m h i hi N k s =
          ∑ u : Fin h, M ⟨(r : ℕ) - i, by omega⟩ u * N u ⟨(s : ℕ) - i, by omega⟩ := by
        refine Finset.sum_bij (fun k hk ↦ ⟨(k : ℕ) - i, by rw [Finset.mem_filter] at hk; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            rw [Finset.mem_filter] at hk₁ hk₂; have := congrArg Fin.val heq
            exact Fin.ext (by dsimp at this; omega))
          (fun u _ ↦ ⟨⟨i + u.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun k hk ↦ by rw [Finset.mem_filter] at hk; simp [blockH, hr, hs, hk.2])
      rw [hbij]; simp [blockH, hr, hs, Matrix.mul_apply]
    · simp only [blockH_def, Matrix.of_apply, hr, hs, and_self, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : i ≤ (k : ℕ) ∧ (k : ℕ) < i + h <;> simp [hk]
  · rw [Finset.sum_eq_single r (fun k _ hkr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · have h1 : blockH m h i hi M r r = 1 := by simp [blockH, hr]
      rw [h1, one_mul]; simp [blockH, hr]
    · have h0 : blockH m h i hi M r k = 0 := by simp [blockH, hr, hkr.symm]
      rw [h0, zero_mul]

/-- Multiplicative monoid homomorphism `Matrix (Fin h) (Fin h) ℂ →* Matrix (Fin m) (Fin m) ℂ`
given by `blockH`. -/
def blockHMonoidHom (m h i : ℕ) (hi : i + h ≤ m) :
    Matrix (Fin h) (Fin h) ℂ →* Matrix (Fin m) (Fin m) ℂ where
  toFun := blockH m h i hi
  map_one' := blockH_one m h i hi
  map_mul' := blockH_mul m h i hi

/-- Group homomorphism `GL (Fin h) ℂ →* GL (Fin m) ℂ` placing an invertible `h × h` block at
indices `{i, ..., i + h - 1}`. -/
def blockHGL (m h i : ℕ) (hi : i + h ≤ m) :
    Matrix.GeneralLinearGroup (Fin h) ℂ →* Matrix.GeneralLinearGroup (Fin m) ℂ :=
  Units.map (blockHMonoidHom m h i hi)

@[simp]
theorem coe_blockHGL (m h i : ℕ) (hi : i + h ≤ m)
    (M : Matrix.GeneralLinearGroup (Fin h) ℂ) :
    (blockHGL m h i hi M : Matrix (Fin m) (Fin m) ℂ) =
      blockH m h i hi (M : Matrix (Fin h) (Fin h) ℂ) := by rfl

/-- At `(m, h) = (n, 2)`, `blockH` coincides with `Matrix.blockTwo`. -/
theorem blockH_two_eq_blockTwo (n : ℕ) (i : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    blockH n 2 i.1 (by omega) M = Matrix.blockTwo n i M := by
  ext r s
  rw [blockH_def, Matrix.blockTwo_def, Matrix.of_apply, Matrix.of_apply]
  by_cases hr : i.1 ≤ (r : ℕ) ∧ (r : ℕ) < i.1 + 2
  · simp only [hr, and_self, ↓reduceDIte]
    by_cases hs : i.1 ≤ (s : ℕ) ∧ (s : ℕ) < i.1 + 2
    · simp only [hs, and_self, ↓reduceDIte]
      rcases (by omega : (r : ℕ) = i.1 ∨ (r : ℕ) = i.1 + 1) with hr0 | hr1 <;>
        rcases (by omega : (s : ℕ) = i.1 ∨ (s : ℕ) = i.1 + 1) with hs0 | hs1
      · rw [show (⟨(r : ℕ) - i.1, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega),
          show (⟨(s : ℕ) - i.1, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega)]
        simp [hr0, hs0]
      · rw [show (⟨(r : ℕ) - i.1, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega),
          show (⟨(s : ℕ) - i.1, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
        simp [hr0, hs1]
      · rw [show (⟨(r : ℕ) - i.1, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega),
          show (⟨(s : ℕ) - i.1, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega)]
        simp [hr1, hs0]
      · rw [show (⟨(r : ℕ) - i.1, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega),
          show (⟨(s : ℕ) - i.1, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
        simp [hr1, hs1]
    · have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
      simp [hs, show (s : ℕ) ≠ i.1 by omega, show (s : ℕ) ≠ i.1 + 1 by omega, hrs]
  · simp [hr, show (r : ℕ) ≠ i.1 by omega, show (r : ℕ) ≠ i.1 + 1 by omega]

/-- At `(m, h) = (n, 2)`, `blockHGL` coincides with `Matrix.GeneralLinearGroup.blockTwo`. -/
@[simp]
theorem blockHGL_two_eq_blockTwo (n : ℕ) (i : Fin (n - 1))
    (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    blockHGL n 2 i.1 (by omega) M = Matrix.GeneralLinearGroup.blockTwo n i M :=
  Units.ext (blockH_two_eq_blockTwo n i M)

/-- **Definition 2.1 ($h$-local representation, single family)** (`main.tex` lines 256–270): for a
group `G` with `n - 1` generators `g : Fin (n - 1) → G` (`2 ≤ n`, `(n - 2) + h = m`, i.e.
`h = m - n + 2`), `θ : G →* GL (Fin m) ℂ` is $h$-local if each `θ (g i)` is an `h × h` block
`blockHGL m h i M_i`. -/
def IsHLocalSingleRep {G : Type*} [Monoid G] (n m h : ℕ) (g : Fin (n - 1) → G)
    (θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) : Prop :=
  ∃ (_hn : 2 ≤ n) (hm : (n - 2) + h = m),
    ∀ i : Fin (n - 1), ∃ M : Matrix.GeneralLinearGroup (Fin h) ℂ,
      θ (g i) = blockHGL m h i.1 (by omega) M

/-- **Definition 2.1 (Homogeneous $h$-local representation, single family)** (`main.tex` lines
270–271): all local blocks `M_i` (`1 ≤ i ≤ n - 1`) are equal to a single `M ∈ GL_h(ℂ)`. -/
def IsHomogeneousHLocalSingleRep {G : Type*} [Monoid G] (n m h : ℕ) (g : Fin (n - 1) → G)
    (θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) : Prop :=
  ∃ (_hn : 2 ≤ n) (hm : (n - 2) + h = m) (M : Matrix.GeneralLinearGroup (Fin h) ℂ),
    ∀ i : Fin (n - 1), θ (g i) = blockHGL m h i.1 (by omega) M

/-- **Definition 2.2 ($h$-local representation, two generator families)** (`main.tex` lines
274–300). -/
def IsHLocalTwoFamilyRep {G : Type*} [Monoid G] (n m h : ℕ)
    (g g' : Fin (n - 1) → G) (θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) : Prop :=
  ∃ (_hn : 2 ≤ n) (hm : (n - 2) + h = m),
    (∀ i : Fin (n - 1), ∃ M : Matrix.GeneralLinearGroup (Fin h) ℂ,
      θ (g i) = blockHGL m h i.1 (by omega) M) ∧
    (∀ i : Fin (n - 1), ∃ M' : Matrix.GeneralLinearGroup (Fin h) ℂ,
      θ (g' i) = blockHGL m h i.1 (by omega) M')

/-- **Definition 2.2 (Homogeneous $h$-local representation, two generator families)** (`main.tex`
lines 300–301). -/
def IsHomogeneousHLocalTwoFamilyRep {G : Type*} [Monoid G] (n m h : ℕ)
    (g g' : Fin (n - 1) → G) (θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) : Prop :=
  ∃ (_hn : 2 ≤ n) (hm : (n - 2) + h = m) (M M' : Matrix.GeneralLinearGroup (Fin h) ℂ),
    (∀ i : Fin (n - 1), θ (g i) = blockHGL m h i.1 (by omega) M) ∧
    (∀ i : Fin (n - 1), θ (g' i) = blockHGL m h i.1 (by omega) M')

/-- General $r$-family ($I$-indexed) $h$-local representation (`main.tex` line 272). -/
def IsHLocalIndexedRep {I G : Type*} [Monoid G] (n m h : ℕ)
    (gen : I → Fin (n - 1) → G) (θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) : Prop :=
  ∃ (_hn : 2 ≤ n) (hm : (n - 2) + h = m),
    ∀ (α : I) (i : Fin (n - 1)), ∃ M : Matrix.GeneralLinearGroup (Fin h) ℂ,
      θ (gen α i) = blockHGL m h i.1 (by omega) M

/-- General $r$-family ($I$-indexed) homogeneous $h$-local representation (`main.tex` line 272). -/
def IsHomogeneousHLocalIndexedRep {I G : Type*} [Monoid G] (n m h : ℕ)
    (gen : I → Fin (n - 1) → G) (θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) : Prop :=
  ∃ (_hn : 2 ≤ n) (hm : (n - 2) + h = m),
    ∀ α : I, ∃ M : Matrix.GeneralLinearGroup (Fin h) ℂ,
      ∀ i : Fin (n - 1), θ (gen α i) = blockHGL m h i.1 (by omega) M

theorem IsHomogeneousHLocalSingleRep.isHLocalSingleRep {G : Type*} [Monoid G]
    {n m h : ℕ} {g : Fin (n - 1) → G} {θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ}
    (hθ : IsHomogeneousHLocalSingleRep n m h g θ) : IsHLocalSingleRep n m h g θ :=
  let ⟨hn, hm, M, hM⟩ := hθ; ⟨hn, hm, fun i ↦ ⟨M, hM i⟩⟩

theorem IsHomogeneousHLocalTwoFamilyRep.isHLocalTwoFamilyRep {G : Type*} [Monoid G]
    {n m h : ℕ} {g g' : Fin (n - 1) → G} {θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ}
    (hθ : IsHomogeneousHLocalTwoFamilyRep n m h g g' θ) : IsHLocalTwoFamilyRep n m h g g' θ :=
  let ⟨hn, hm, M, M', hM, hM'⟩ := hθ; ⟨hn, hm, fun i ↦ ⟨M, hM i⟩, fun i ↦ ⟨M', hM' i⟩⟩

theorem IsHomogeneousHLocalIndexedRep.isHLocalIndexedRep {I G : Type*} [Monoid G]
    {n m h : ℕ} {gen : I → Fin (n - 1) → G} {θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ}
    (hθ : IsHomogeneousHLocalIndexedRep n m h gen θ) : IsHLocalIndexedRep n m h gen θ :=
  let ⟨hn, hm, hM⟩ := hθ; ⟨hn, hm, fun α i ↦ let ⟨M, hMi⟩ := hM α; ⟨M, hMi i⟩⟩

theorem isHomogeneousHLocalSingleRep_iff_indexed {G : Type*} [Monoid G]
    (n m h : ℕ) (g : Fin (n - 1) → G) (θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) :
    IsHomogeneousHLocalSingleRep n m h g θ ↔
      IsHomogeneousHLocalIndexedRep (I := Unit) n m h (fun _ ↦ g) θ :=
  ⟨fun ⟨hn, hm, M, hM⟩ ↦ ⟨hn, hm, fun _ ↦ ⟨M, hM⟩⟩,
    fun ⟨hn, hm, hM⟩ ↦ let ⟨M, hMi⟩ := hM (); ⟨hn, hm, M, hMi⟩⟩

theorem isHomogeneousHLocalTwoFamilyRep_iff_indexed {G : Type*} [Monoid G]
    (n m h : ℕ) (g g' : Fin (n - 1) → G) (θ : G →* Matrix.GeneralLinearGroup (Fin m) ℂ) :
    IsHomogeneousHLocalTwoFamilyRep n m h g g' θ ↔
      IsHomogeneousHLocalIndexedRep (I := Bool) n m h (fun b ↦ cond b g g') θ := by
  refine ⟨fun ⟨hn, hm, M, M', hM, hM'⟩ ↦ ⟨hn, hm, ?_⟩, fun ⟨hn, hm, hM⟩ ↦ ?_⟩
  · rintro (_ | _) <;> [exact ⟨M', hM'⟩; exact ⟨M, hM⟩]
  · obtain ⟨M, hMt⟩ := hM true; obtain ⟨M', hMf⟩ := hM false; exact ⟨hn, hm, M, M', hMt, hMf⟩

/-- Exact equivalence bridge at `(h, m) = (2, n)` (`2 ≤ n`) between `IsHomogeneousHLocalIndexedRep`
and the canonical `PaperLib` predicate `Representation.IsHomogeneousTwoLocalRep`. -/
theorem isHomogeneousHLocalIndexedRep_two_iff {I G : Type*} [Monoid G] {n : ℕ} (hn : 2 ≤ n)
    (gen : I → Fin (n - 1) → G) (θ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    IsHomogeneousHLocalIndexedRep n n 2 gen θ ↔
      Representation.IsHomogeneousTwoLocalRep n gen θ := by
  refine ⟨fun ⟨_, _, hM⟩ α ↦ ?_, fun hθ ↦ ⟨hn, by omega, fun α ↦ ?_⟩⟩
  · obtain ⟨M, hMi⟩ := hM α
    exact ⟨M, fun i ↦ by simpa only [blockHGL_two_eq_blockTwo] using hMi i⟩
  · obtain ⟨M, hMi⟩ := hθ α
    exact ⟨M, fun i ↦ by rw [blockHGL_two_eq_blockTwo]; exact hMi i⟩

end HLocalRepresentations

end Papers.arxiv_2605_13090
