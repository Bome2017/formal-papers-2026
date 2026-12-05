/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathasivam Kalithasan, Viji Z. Thomas, "On
   the decidability of the integrability of finite groups", arXiv:2602.18829 (v1),
   https://arxiv.org/abs/2602.18829v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.PresentedGroup

import PaperLib.FieldTheory.Galois.FrattiniExtension
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Data.ZMod.MulCastHom

/-!
# Errata Counterexample and Repaired Obstruction Family for Integrals of Groups

In `02.tex` (`\label{ex:obstruction}`, lines 125--138), the
printed presentation
$$G_n = \langle a, b \mid a^{2^{n-1}} = b^2 = 1,\; b^{-1}ab = a^{-1} \rangle$$
is claimed for every $n \ge 3$ to yield an integral of $C_2$ of order $2^n$ with cyclic center of
order $2^{n-2}$ whose every proper subgroup and every proper factor group is abelian. That printed
relation instead defines the dihedral group $D_{2^{n-1}}$ (`DihedralGroup (2 ^ (n - 1))`), which
already fails at $n = 4$; the true obstruction family from Ara\'ujo--Cameron--Casolo--Matucci--
Quadrelli (2024) has relation $b^{-1} a b = a^{1 + 2^{n-2}}$, i.e.,
`ModularMaximalCyclicGroup 2 (n - 3)`.

We formalize three components:

1. **Printed presentation isomorphism**: `Papers.arxiv_2602_18829.dihedralRel n` encodes the
   printed relators over `Fin 2`, and `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv n hn`
   constructs an explicit isomorphism
   `PresentedGroup (Papers.arxiv_2602_18829.dihedralRel n) ≃* DihedralGroup (2 ^ (n - 1))` for
   every $1 \le n$.
2. **Disproof at $n = 4$**: `Papers.arxiv_2602_18829.erratum_ex_obstruction_n_four` proves
   that $G_4 = \mathrm{PresentedGroup}(\mathrm{dihedralRel}\ 4)$ has cardinality $2^4 = 16$,
   commutator subgroup of cardinality $4$ (so `commutator G4` is not isomorphic to
   `Multiplicative (ZMod 2)`), center of cardinality $2 \neq 2^{4-2}$, a proper nonabelian
   subgroup of order $8$, and a nontrivial normal subgroup (`Subgroup.center G4`) with nonabelian
   quotient.
3. **Sharp repaired theorem for all $n \ge 3$**: for
   $M = \mathrm{ModularMaximalCyclicGroup}\ 2\ (n - 3)$,
   `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_generators_rel` verifies the generating
   relations $a^{2^{n-1}} = s^2 = 1$ and $s^{-1}as = a^{1 + 2^{n-2}}$,
   `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_nat_card` gives $|M| = 2^n$,
   `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_commutator_mulEquiv_zmod_two` shows
   $[M, M] \simeq* \mathbb{Z}/2\mathbb{Z}$,
   `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_center_mulEquiv_zmod` shows
   $Z(M) \simeq* \mathbb{Z}/2^{n-2}\mathbb{Z}$,
   `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_isMulCommutative_of_ne_top` proves every
   proper subgroup of $M$ is abelian, and
   `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_isMulCommutative_quotient_of_ne_bot` proves
   every proper quotient of $M$ is abelian.

## Main declarations

* `Papers.arxiv_2602_18829.dihedralRel`, `Papers.arxiv_2602_18829.dihedralRel_def`,
  `Papers.arxiv_2602_18829.mem_dihedralRel_iff`: printed relator set over `Fin 2`.
* `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv`,
  `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_apply_of`,
  `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_of_zero`,
  `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_of_one`,
  `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_symm_r`,
  `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_symm_sr`: explicit isomorphism between
  the printed presentation and `DihedralGroup (2 ^ (n - 1))`.
* `Papers.arxiv_2602_18829.erratum_ex_obstruction_n_four`: formal disproof of the printed claim
  at $n = 4$.
* `Papers.arxiv_2602_18829.modularRel`, `Papers.arxiv_2602_18829.modularRel_def`,
  `Papers.arxiv_2602_18829.mem_modularRel_iff`,
  `Papers.arxiv_2602_18829.presentedGroupModularEquiv`,
  `Papers.arxiv_2602_18829.presentedGroupModularEquiv_apply_of`,
  `Papers.arxiv_2602_18829.presentedGroupModularEquiv_of_zero`,
  `Papers.arxiv_2602_18829.presentedGroupModularEquiv_of_one`,
  `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_generators_rel`,
  `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_nat_card`,
  `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_commutator_mulEquiv_zmod_two`,
  `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_center_mulEquiv_zmod`,
  `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_isMulCommutative_of_ne_top`,
  `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_isMulCommutative_quotient_of_ne_bot`:
  complete sharp repaired theorem and explicit presentation isomorphism for
  `ModularMaximalCyclicGroup 2 (n - 3)` across all $n \ge 3$.

## Source correspondence

* `02.tex` (`\label{ex:obstruction}`, lines 125--138):
  * `Papers.arxiv_2602_18829.dihedralRel`, `Papers.arxiv_2602_18829.dihedralRel_def`,
    `Papers.arxiv_2602_18829.mem_dihedralRel_iff`,
    `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv`,
    `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_apply_of`,
    `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_of_zero`,
    `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_of_one`,
    `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_symm_r`,
    `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv_symm_sr`: printed presentation $G_n$.
  * `Papers.arxiv_2602_18829.erratum_ex_obstruction_n_four`: counterexample at $n = 4$.
  * `Papers.arxiv_2602_18829.modularRel`,
    `Papers.arxiv_2602_18829.presentedGroupModularEquiv`,
    `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_generators_rel`,
    `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_nat_card`,
    `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_commutator_mulEquiv_zmod_two`,
    `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_center_mulEquiv_zmod`,
    `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_isMulCommutative_of_ne_top`,
    `Papers.arxiv_2602_18829.modularMaximalCyclicGroup_isMulCommutative_quotient_of_ne_bot`:
    repaired family $\mathrm{Mod}_{2, n - 3}$ for all $n \ge 3$.

## Formalization Notes

In `02.tex` (`\label{ex:obstruction}`, lines 125--138), the
printed relator $b^{-1}ab = a^{-1}$ yields the dihedral group $D_{2^{n-1}}$ rather than the
modular maximal-cyclic $2$-group $M_{2^n}$ ($b^{-1}ab = a^{1 + 2^{n-2}}$). At $n = 4$, the printed
group has order $16$, derived subgroup of order $4 \neq 2$, center of order $2 \neq 4$, a proper
nonabelian subgroup of order $8$, and a nonabelian central quotient $G_4 / Z(G_4) \simeq* D_4$.
Replacing $b^{-1}ab = a^{-1}$ with $b^{-1}ab = a^{1 + 2^{n-2}}$ (`ModularMaximalCyclicGroup 2
(n - 3)`) restores all claimed properties for every $n \ge 3$.
-/

public section

namespace Papers.arxiv_2602_18829

open scoped commutatorElement

/-! ### 1. Printed Dihedral Presentation and Counterexample at `n = 4` -/

section DihedralErratum

open DihedralGroup

/-- Relator set in `FreeGroup (Fin 2)` for the printed presentation
$\langle a, b \mid a^{2^{n-1}} = b^2 = 1,\, b^{-1}ab = a^{-1} \rangle$, with `0` representing $a$
and `1` representing $b$. -/
@[expose] def dihedralRel (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  { FreeGroup.of 0 ^ (2 ^ (n - 1)),
    FreeGroup.of 1 ^ 2,
    (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 }

/-- Unfolding equation for `Papers.arxiv_2602_18829.dihedralRel`. -/
theorem dihedralRel_def (n : ℕ) :
    dihedralRel n =
      { FreeGroup.of 0 ^ (2 ^ (n - 1)),
        FreeGroup.of 1 ^ 2,
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 } := rfl

/-- Membership characterization for `Papers.arxiv_2602_18829.dihedralRel`. -/
@[simp, grind =]
theorem mem_dihedralRel_iff (n : ℕ) (x : FreeGroup (Fin 2)) :
    x ∈ dihedralRel n ↔
      x = FreeGroup.of 0 ^ (2 ^ (n - 1)) ∨
        x = FreeGroup.of 1 ^ 2 ∨
        x = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 := Iff.rfl

private def toDihedralFun (n : ℕ) : Fin 2 → DihedralGroup (2 ^ (n - 1))
  | 0 => r 1
  | 1 => sr 0

private lemma toDihedralFun_rels (n : ℕ) :
    ∀ x ∈ dihedralRel n, FreeGroup.lift (toDihedralFun n) x = 1 := by
  intro x hx
  rcases hx with rfl | rfl | rfl
  · simp [toDihedralFun]
  · simp [toDihedralFun, sq]
  · simp [toDihedralFun, inv_sr, sr_mul_r, sr_mul_sr, r_mul_r]

private def toDihedralHom (n : ℕ) :
    PresentedGroup (dihedralRel n) →* DihedralGroup (2 ^ (n - 1)) :=
  PresentedGroup.toGroup (toDihedralFun_rels n)

private lemma of_zero_pow_eq_one (n : ℕ) :
    (PresentedGroup.of (0 : Fin 2) : PresentedGroup (dihedralRel n)) ^ (2 ^ (n - 1)) = 1 := by
  have hmem : FreeGroup.of (0 : Fin 2) ^ (2 ^ (n - 1)) ∈ dihedralRel n := Or.inl rfl
  simpa [PresentedGroup.of] using PresentedGroup.one_of_mem hmem

private lemma of_one_mul_self (n : ℕ) :
    (PresentedGroup.of (1 : Fin 2) : PresentedGroup (dihedralRel n)) *
      PresentedGroup.of 1 = 1 := by
  have hmem : FreeGroup.of (1 : Fin 2) ^ 2 ∈ dihedralRel n := Or.inr (Or.inl rfl)
  have hsq : (PresentedGroup.of (1 : Fin 2) : PresentedGroup (dihedralRel n)) ^ 2 = 1 := by
    simpa [PresentedGroup.of] using PresentedGroup.one_of_mem hmem
  rwa [sq] at hsq

private lemma of_one_mul_zero_sq (n : ℕ) :
    ((PresentedGroup.of (1 : Fin 2) : PresentedGroup (dihedralRel n)) *
        PresentedGroup.of 0) *
      (PresentedGroup.of 1 * PresentedGroup.of 0) = 1 := by
  have hmem : (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 ∈
      dihedralRel n := Or.inr (Or.inr rfl)
  have hrel : (PresentedGroup.of (1 : Fin 2) : PresentedGroup (dihedralRel n))⁻¹ *
      PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0 = 1 := by
    simpa [PresentedGroup.of] using PresentedGroup.one_of_mem hmem
  have hinv : (PresentedGroup.of (1 : Fin 2) : PresentedGroup (dihedralRel n))⁻¹ =
      PresentedGroup.of 1 := inv_eq_of_mul_eq_one_right (of_one_mul_self n)
  rw [hinv] at hrel
  simpa only [mul_assoc] using hrel

private lemma prod_invol_pow_eq_one (n : ℕ) :
    ((PresentedGroup.of (1 : Fin 2) : PresentedGroup (dihedralRel n)) *
      (PresentedGroup.of 1 * PresentedGroup.of 0)) ^ (2 ^ (n - 1)) = 1 := by
  rw [← mul_assoc, of_one_mul_self, one_mul, of_zero_pow_eq_one]

private def ofDihedralHom (n : ℕ) :
    DihedralGroup (2 ^ (n - 1)) →* PresentedGroup (dihedralRel n) :=
  TauCeti.dihedralHom (of_one_mul_self n) (of_one_mul_zero_sq n) (prod_invol_pow_eq_one n)

private lemma of_zero_zpow_cast_one (n : ℕ) :
    (PresentedGroup.of (0 : Fin 2) : PresentedGroup (dihedralRel n)) ^
      (ZMod.cast (1 : ZMod (2 ^ (n - 1))) : ℤ) = PresentedGroup.of 0 := by
  conv_rhs => rw [← zpow_one (PresentedGroup.of (0 : Fin 2) : PresentedGroup (dihedralRel n))]
  rw [zpow_eq_zpow_iff_modEq]
  apply Int.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one (of_zero_pow_eq_one n)).natCast
  rw [← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, Int.cast_one]

private lemma ofDihedralHom_r (n : ℕ) (i : ZMod (2 ^ (n - 1))) :
    ofDihedralHom n (r i) = PresentedGroup.of 0 ^ i.val := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [ofDihedralHom, TauCeti.dihedralHom_r, ← mul_assoc, of_one_mul_self, one_mul,
    ZMod.cast_eq_val, zpow_natCast]

private lemma ofDihedralHom_sr (n : ℕ) (i : ZMod (2 ^ (n - 1))) :
    ofDihedralHom n (sr i) = PresentedGroup.of 1 * PresentedGroup.of 0 ^ i.val := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [ofDihedralHom, TauCeti.dihedralHom_sr, ← mul_assoc, of_one_mul_self, one_mul,
    ZMod.cast_eq_val, zpow_natCast]

/-- Explicit isomorphism between the printed presentation
`PresentedGroup (Papers.arxiv_2602_18829.dihedralRel n)` and `DihedralGroup (2 ^ (n - 1))` for
all $1 \le n$, sending $a \mapsto r_1$ and $b \mapsto sr_0$. -/
def presentedGroupDihedralEquiv (n : ℕ) (hn : 1 ≤ n) :
    PresentedGroup (dihedralRel n) ≃* DihedralGroup (2 ^ (n - 1)) :=
  match n with
  | 0 => False.elim (Nat.not_succ_le_zero 0 hn)
  | m + 1 =>
    MonoidHom.toMulEquiv (toDihedralHom (m + 1)) (ofDihedralHom (m + 1))
      (PresentedGroup.ext fun i ↦ by
        fin_cases i
        · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toDihedralHom,
            PresentedGroup.toGroup.of, toDihedralFun]
          rw [ofDihedralHom, TauCeti.dihedralHom_r, ← mul_assoc, of_one_mul_self, one_mul,
            of_zero_zpow_cast_one]
          rfl
        · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toDihedralHom,
            PresentedGroup.toGroup.of, toDihedralFun]
          rw [ofDihedralHom_sr, ZMod.val_zero, pow_zero, mul_one]
          rfl)
      (MonoidHom.ext fun x ↦ by
        rcases x with i | i
        · change toDihedralHom (m + 1) (ofDihedralHom (m + 1) (r i)) = r i
          rw [ofDihedralHom_r, map_pow, toDihedralHom, PresentedGroup.toGroup.of]
          change (r 1 : DihedralGroup (2 ^ (m + 1 - 1))) ^ i.val = r i
          have : NeZero (2 ^ (m + 1 - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
          rw [r_one_pow, ZMod.natCast_zmod_val]
        · change toDihedralHom (m + 1) (ofDihedralHom (m + 1) (sr i)) = sr i
          rw [ofDihedralHom_sr, map_mul, map_pow, toDihedralHom, PresentedGroup.toGroup.of,
            PresentedGroup.toGroup.of]
          change sr 0 * (r 1 : DihedralGroup (2 ^ (m + 1 - 1))) ^ i.val = sr i
          have : NeZero (2 ^ (m + 1 - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
          rw [r_one_pow, ZMod.natCast_zmod_val, sr_mul_r, zero_add])

/-- Evaluation of `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv` on the generator
`PresentedGroup.of x`. -/
theorem presentedGroupDihedralEquiv_apply_of (n : ℕ) (hn : 1 ≤ n) (x : Fin 2) :
    presentedGroupDihedralEquiv n hn (PresentedGroup.of x) =
      match x with | 0 => r 1 | 1 => sr 0 := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    fin_cases x <;> simp [presentedGroupDihedralEquiv, toDihedralHom, toDihedralFun]

/-- Evaluation of `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv` on generator `0`
($a \mapsto r_1$). -/
@[simp, grind =]
theorem presentedGroupDihedralEquiv_of_zero (n : ℕ) (hn : 1 ≤ n) :
    presentedGroupDihedralEquiv n hn (PresentedGroup.of 0) = r 1 := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m => simp [presentedGroupDihedralEquiv, toDihedralHom, toDihedralFun]

/-- Evaluation of `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv` on generator `1`
($b \mapsto sr_0$). -/
@[simp, grind =]
theorem presentedGroupDihedralEquiv_of_one (n : ℕ) (hn : 1 ≤ n) :
    presentedGroupDihedralEquiv n hn (PresentedGroup.of 1) = sr 0 := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m => simp [presentedGroupDihedralEquiv, toDihedralHom, toDihedralFun]

/-- Inverse evaluation of `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv` on a rotation
`r i`. -/
@[simp, grind =]
theorem presentedGroupDihedralEquiv_symm_r (n : ℕ) (hn : 1 ≤ n) (i : ZMod (2 ^ (n - 1))) :
    (presentedGroupDihedralEquiv n hn).symm (r i) = PresentedGroup.of 0 ^ i.val := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m => exact ofDihedralHom_r (m + 1) i

/-- Inverse evaluation of `Papers.arxiv_2602_18829.presentedGroupDihedralEquiv` on a reflection
`sr i`. -/
@[simp, grind =]
theorem presentedGroupDihedralEquiv_symm_sr (n : ℕ) (hn : 1 ≤ n) (i : ZMod (2 ^ (n - 1))) :
    (presentedGroupDihedralEquiv n hn).symm (sr i) =
      PresentedGroup.of 1 * PresentedGroup.of 0 ^ i.val := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m => exact ofDihedralHom_sr (m + 1) i

private def mulEquivCommutator {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    commutator G ≃* commutator H :=
  (e.subgroupMap (commutator G)).trans (MulEquiv.subgroupCongr <| by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective])

private def mulEquivCenter {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup.center G ≃* Subgroup.center H :=
  (e.subgroupMap (Subgroup.center G)).trans (MulEquiv.subgroupCongr <| by
    ext y
    simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, Subgroup.mem_center_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ z ↦ hxy ▸ by
      obtain ⟨w, rfl⟩ := e.surjective z
      rw [← map_mul, ← map_mul, hx w],
      fun hy ↦ ⟨e.symm y, fun w ↦ e.injective (by simpa using hy (e w)), e.apply_symm_apply y⟩⟩)

/-- Disproof at $n = 4$ of the printed example `\label{ex:obstruction}`:
$G_4 = \mathrm{PresentedGroup}(\mathrm{dihedralRel}\ 4) \simeq* D_8$ has order $16 = 2^4$, but its
commutator subgroup has order $4$ (so $G_4$ is not an integral of $C_2$), its center has order
$2 \neq 2^{4-2}$, it has a proper nonabelian subgroup of order $8$, and $G_4 / Z(G_4)$ is a
proper nonabelian quotient. -/
theorem erratum_ex_obstruction_n_four :
    let G4 := PresentedGroup (dihedralRel 4)
    Nat.card G4 = 2 ^ 4 ∧
    Nat.card (commutator G4) = 4 ∧
    ¬ Nonempty (commutator G4 ≃* Multiplicative (ZMod 2)) ∧
    Nat.card (Subgroup.center G4) = 2 ∧
    (∃ H : Subgroup G4, H ≠ ⊤ ∧ ¬ IsMulCommutative H) ∧
    (∃ (N : Subgroup G4) (_ : N.Normal), N ≠ ⊥ ∧ ¬ IsMulCommutative (G4 ⧸ N)) := by
  intro G4
  let e : G4 ≃* DihedralGroup 8 := presentedGroupDihedralEquiv 4 (by decide)
  have hcard : Nat.card G4 = 2 ^ 4 := by
    rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]; norm_num
  have hcomm_card : Nat.card (commutator G4) = 4 := by
    rw [Nat.card_congr (mulEquivCommutator e).toEquiv]
    exact DihedralGroup.natCard_commutator_mul_two 4
  have hnot_c2 : ¬ Nonempty (commutator G4 ≃* Multiplicative (ZMod 2)) := by
    rintro ⟨f⟩
    have hf := Nat.card_congr f.toEquiv
    rw [hcomm_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hf
    omega
  have hcenter_card : Nat.card (Subgroup.center G4) = 2 := by
    rw [Nat.card_congr (mulEquivCenter e).toEquiv,
      DihedralGroup.center_eq_closure_of_even_ne_two (by decide : Even 8) (by decide : 8 ≠ 2),
      Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  let K : Subgroup (DihedralGroup 8) :=
    ((MonoidHom.fst _ _).comp (DihedralGroup.evenParityHom (by decide : Even 8))).ker
  let H : Subgroup G4 := K.comap e.toMonoidHom
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hr1_mem : r (1 : ZMod 8) ∈ K := by
      have : e.symm (r 1) ∈ H := htop.symm ▸ Subgroup.mem_top _
      simpa [H] using this
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := by simp [K] at hr1_mem
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h1
  have hH_not_comm : ¬ IsMulCommutative H := by
    intro hcomm
    have hr2_mem : r (2 : ZMod 8) ∈ K := by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, DihedralGroup.evenParityHom_r]
      change Multiplicative.ofAdd (ZMod.cast (2 : ZMod 8) : ZMod 2) = 1
      decide
    have hsr0_mem : sr (0 : ZMod 8) ∈ K := by simp only [K, MonoidHom.mem_ker,
      MonoidHom.comp_apply, DihedralGroup.evenParityHom_sr, MonoidHom.coe_fst,
      map_zero, ofAdd_zero]
    let x : H := ⟨e.symm (r 2), by simpa [H] using hr2_mem⟩
    let y : H := ⟨e.symm (sr 0), by simpa [H] using hsr0_mem⟩
    have hxy := congrArg (fun z : H ↦ e z.1) (mul_comm' x y)
    simp only [Subgroup.coe_mul, map_mul, e.apply_symm_apply, x, y] at hxy
    exact (by decide : r (2 : ZMod 8) * sr 0 ≠ sr 0 * r 2) hxy
  have hN_ne_bot : Subgroup.center G4 ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hcenter_card
    norm_num at hcenter_card
  have hN_not_comm : ¬ IsMulCommutative (G4 ⧸ Subgroup.center G4) := by
    intro hcomm
    have hq : ⁅(QuotientGroup.mk (e.symm (r 1)) : G4 ⧸ Subgroup.center G4),
        QuotientGroup.mk (e.symm (sr 0))⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
    change QuotientGroup.mk (s := Subgroup.center G4) ⁅e.symm (r 1), e.symm (sr 0)⁆ = 1 at hq
    rw [QuotientGroup.eq_one_iff, ← map_commutatorElement] at hq
    have hcomm_sr0 := congrArg e (Subgroup.mem_center_iff.mp hq (e.symm (sr 0)))
    simp only [map_mul, e.apply_symm_apply] at hcomm_sr0
    exact (by decide : sr (0 : ZMod 8) * ⁅r 1, sr 0⁆ ≠ ⁅r 1, sr 0⁆ * sr 0) hcomm_sr0
  exact ⟨hcard, hcomm_card, hnot_c2, hcenter_card, ⟨H, hH_ne_top, hH_not_comm⟩,
    ⟨Subgroup.center G4, inferInstance, hN_ne_bot, hN_not_comm⟩⟩

end DihedralErratum

/-! ### 2. Sharp Repaired Theorem on `ModularMaximalCyclicGroup 2 (n - 3)` -/

section ModularRepair

open ModularMaximalCyclicGroup

private noncomputable def zpowersInlMulEquivZMod {m k n : ℕ} (hk : k ≠ 0) (h : m * k = n) {d : ℕ}
    {u : (ZMod n)ˣ} {hu : u ^ d = 1} :
    Subgroup.zpowers (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action n d u hu)
      (Multiplicative.ofAdd (k : ZMod n))) ≃* Multiplicative (ZMod m) := by
  let φ : Multiplicative (ZMod m) →* SplitMetacyclicGroup n d u hu :=
    SemidirectProduct.inl.comp (ZMod.mulCastHom k h).toMultiplicative
  have hφ_inj : Function.Injective φ :=
    SemidirectProduct.inl_injective.comp (ZMod.mulCastHom_injective k h hk)
  have hrange : φ.range = Subgroup.zpowers (SemidirectProduct.inl
      (φ := SplitMetacyclicGroup.action n d u hu) (Multiplicative.ofAdd (k : ZMod n))) := by
    ext x
    rw [MonoidHom.mem_range, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
      refine ⟨(z : ZMod n), ?_⟩
      change SemidirectProduct.inl (Multiplicative.ofAdd (ZMod.mulCastHom k h (z : ZMod m))) = _
      rw [ZMod.mulCastHom_intCast, mul_comm]
    · rintro ⟨i, rfl⟩
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
      refine ⟨Multiplicative.ofAdd (z : ZMod m), ?_⟩
      change SemidirectProduct.inl (Multiplicative.ofAdd (ZMod.mulCastHom k h (z : ZMod m))) = _
      rw [ZMod.mulCastHom_intCast, mul_comm]
  have hbij : Function.Bijective φ.rangeRestrict :=
    ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective φ⟩
  exact ((MulEquiv.ofBijective φ.rangeRestrict hbij).trans (MulEquiv.subgroupCongr hrange)).symm

private def kleinFourQuotHom (k : ℕ) :
    ModularMaximalCyclicGroup 2 k →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  let red : Multiplicative (ZMod (2 ^ (k + 1))) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative
      (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)).toAddMonoidHom
  ((red.comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _)).comp (abelianizationHom 2 k)

private lemma kleinFourQuotHom_apply (k : ℕ) (g : ModularMaximalCyclicGroup 2 k) :
    kleinFourQuotHom k g =
      (Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)
        (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1))) (ZMod (2 ^ (k + 1)))
          (Multiplicative.toAdd g.left))), g.right) := rfl

private lemma kleinFourQuotHom_surjective (k : ℕ) : Function.Surjective (kleinFourQuotHom k) := by
  rintro ⟨a, b⟩
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd a)
  refine ⟨⟨Multiplicative.ofAdd (z : ZMod (2 ^ (k + 2))), b⟩, Prod.ext ?_ rfl⟩
  apply Multiplicative.toAdd.injective
  rw [kleinFourQuotHom_apply]
  simp only [toAdd_ofAdd, map_intCast]
  exact hz

private lemma ker_kleinFourQuotHom (k : ℕ) :
    (kleinFourQuotHom k).ker = Subgroup.center (ModularMaximalCyclicGroup 2 k) := by
  rw [center_eq_zpowers Nat.prime_two k]
  ext g
  rw [MonoidHom.mem_ker, kleinFourQuotHom_apply, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  constructor
  · intro hg
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g.left)
    have h1 : (z : ZMod 2) = 0 := by
      have hfst := congrArg (Multiplicative.toAdd ∘ Prod.fst) hg
      simpa only [Function.comp_apply, toAdd_ofAdd, ← hz, map_intCast, Prod.fst_one,
        toAdd_one] using hfst
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp h1
    have hright : g.right = 1 := congrArg Prod.snd hg
    refine ⟨(q : ZMod (2 ^ (k + 2))),
      SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hright⟩
    rw [SemidirectProduct.left_inl, toAdd_ofAdd, ← hz, hq, Int.cast_mul]
    norm_cast
  · rintro ⟨i, rfl⟩
    refine Prod.ext (Multiplicative.toAdd.injective ?_) rfl
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd, map_mul, map_natCast, Prod.fst_one,
      toAdd_one, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

private lemma center_le_frattini (k : ℕ) :
    Subgroup.center (ModularMaximalCyclicGroup 2 k) ≤
      frattini (ModularMaximalCyclicGroup 2 k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (ModularMaximalCyclicGroup 2 k) := finite Nat.prime_two k
  rw [center_eq_zpowers Nat.prime_two k, Subgroup.zpowers_le,
    ← (isPGroup 2 k).pCommutatorPower_eq_frattini]
  let a : ModularMaximalCyclicGroup 2 k :=
    SplitMetacyclicGroup.a (2 ^ (k + 2)) 2 (scaleUnit 2 k) (scaleUnit_pow 2 k)
  have ha_def : a = SemidirectProduct.inl (Multiplicative.ofAdd 1) :=
    SplitMetacyclicGroup.a_def _ _ _ _
  have ha2 : a ^ 2 =
      SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ℕ) : ZMod (2 ^ (k + 2)))) := by
    rw [ha_def, ← map_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  rw [← ha2]
  exact Subgroup.pow_mem_pCommutatorPower 2 a

private lemma isFrattiniExtension_kleinFourQuotHom (k : ℕ) :
    (kleinFourQuotHom k).IsFrattiniExtension :=
  ⟨kleinFourQuotHom_surjective k, (ker_kleinFourQuotHom k).le.trans (center_le_frattini k)⟩

/-- Verification of the corrected `[ACC2024]` generating relations
$a^{2^{n-1}} = b^2 = 1$, $b^{-1}ab = a^{1 + 2^{n-2}}$, and $\langle a, b \rangle = \top$ for the
canonical generators of `ModularMaximalCyclicGroup 2 (n - 3)` across all $3 \le n$. -/
theorem modularMaximalCyclicGroup_generators_rel {n : ℕ} (hn : 3 ≤ n) :
    let a : ModularMaximalCyclicGroup 2 (n - 3) :=
      SplitMetacyclicGroup.a (2 ^ (n - 3 + 2)) 2 (scaleUnit 2 (n - 3)) (scaleUnit_pow 2 (n - 3))
    let s : ModularMaximalCyclicGroup 2 (n - 3) :=
      SplitMetacyclicGroup.s (2 ^ (n - 3 + 2)) 2 (scaleUnit 2 (n - 3)) (scaleUnit_pow 2 (n - 3))
    a ^ (2 ^ (n - 1)) = 1 ∧
    s ^ 2 = 1 ∧
    s⁻¹ * a * s = a ^ (1 + 2 ^ (n - 2)) ∧
    Subgroup.closure ({a, s} : Set (ModularMaximalCyclicGroup 2 (n - 3))) = ⊤ := by
  intro a s
  have ha_def : a = SemidirectProduct.inl (Multiplicative.ofAdd 1) :=
    SplitMetacyclicGroup.a_def _ _ _ _
  have hs_def : s = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
    SplitMetacyclicGroup.s_def _ _ _ _
  have ha_pow_eq : ∀ m : ℕ,
      a ^ m = SemidirectProduct.inl (Multiplicative.ofAdd (m : ZMod (2 ^ (n - 3 + 2)))) := by
    intro m
    rw [ha_def, ← map_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  have ha_pow : a ^ (2 ^ (n - 1)) = 1 := by
    rw [show n - 1 = n - 3 + 2 by omega, ha_pow_eq, ZMod.natCast_self, ofAdd_zero, map_one]
  have hs_sq : s ^ 2 = 1 := by
    rw [hs_def, ← map_pow, show (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 by decide, map_one]
  have hconj : s⁻¹ * a * s = a ^ (1 + 2 ^ (n - 2)) := by
    have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rwa [← sq])
    have hconj0 : s * SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (2 ^ (n - 3 + 2)))) *
        s⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd
          ((scaleUnit 2 (n - 3) : ZMod (2 ^ (n - 3 + 2))) * 1)) :=
      SplitMetacyclicGroup.conj_s_inl _ _ _ _ _
    rw [hsinv] at hconj0
    conv_lhs =>
      rw [hsinv, ha_def, hconj0, val_scaleUnit, mul_one, show n - 3 + 1 = n - 2 by omega]
    rw [ha_pow_eq (1 + 2 ^ (n - 2))]
    refine congrArg (fun t : ZMod (2 ^ (n - 3 + 2)) ↦
      SemidirectProduct.inl (φ := SplitMetacyclicGroup.action (2 ^ (n - 3 + 2)) 2
        (scaleUnit 2 (n - 3)) (scaleUnit_pow 2 (n - 3))) (Multiplicative.ofAdd t)) ?_
    push_cast
    rfl
  have hgen : Subgroup.closure ({a, s} : Set (ModularMaximalCyclicGroup 2 (n - 3))) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    have ha_mem : a ∈ Subgroup.closure ({a, s} : Set (ModularMaximalCyclicGroup 2 (n - 3))) :=
      Subgroup.subset_closure (by simp)
    have hs_mem : s ∈ Subgroup.closure ({a, s} : Set (ModularMaximalCyclicGroup 2 (n - 3))) :=
      Subgroup.subset_closure (by simp)
    have hg_split : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
      SemidirectProduct.ext (by simp) (by simp)
    have hinl : SemidirectProduct.inl g.left = a ^ (Multiplicative.toAdd g.left).val := by
      rw [ha_pow_eq, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have hinr : (SemidirectProduct.inr g.right : ModularMaximalCyclicGroup 2 (n - 3)) = 1 ∨
        SemidirectProduct.inr g.right = s := by
      have hg_r : g.right = 1 ∨ g.right = Multiplicative.ofAdd 1 := by
        have hval : Multiplicative.toAdd g.right = 0 ∨ Multiplicative.toAdd g.right = 1 :=
          (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) _
        rcases hval with h0 | h1
        · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h0))
        · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h1))
      rcases hg_r with h1 | h1
      · exact Or.inl (by rw [h1, map_one])
      · exact Or.inr (by rw [h1, ← hs_def])
    rw [hg_split, hinl]
    rcases hinr with h1 | hs'
    · rw [h1, mul_one]; exact Subgroup.pow_mem _ ha_mem _
    · rw [hs']; exact Subgroup.mul_mem _ (Subgroup.pow_mem _ ha_mem _) hs_mem
  exact ⟨ha_pow, hs_sq, hconj, hgen⟩

/-- For every $3 \le n$, `ModularMaximalCyclicGroup 2 (n - 3)` has cardinality $2^n$. -/
theorem modularMaximalCyclicGroup_nat_card {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (ModularMaximalCyclicGroup 2 (n - 3)) = 2 ^ n := by
  rw [nat_card, show n - 3 + 3 = n by omega]

/-- For every $3 \le n$, the derived subgroup of `ModularMaximalCyclicGroup 2 (n - 3)` is
isomorphic to `Multiplicative (ZMod 2)` (so `ModularMaximalCyclicGroup 2 (n - 3)` is an integral
of $C_2$). -/
theorem modularMaximalCyclicGroup_commutator_mulEquiv_zmod_two {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (commutator (ModularMaximalCyclicGroup 2 (n - 3)) ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  subst hk
  rw [Nat.add_sub_cancel]
  have heq : SemidirectProduct.inl
      (φ := SplitMetacyclicGroup.action (2 ^ (k + 2)) 2 (scaleUnit 2 k) (scaleUnit_pow 2 k))
      (Multiplicative.ofAdd (((2 : ℕ) : ZMod (2 ^ (k + 2))) ^ (k + 1))) =
      SemidirectProduct.inl
        (φ := SplitMetacyclicGroup.action (2 ^ (k + 2)) 2 (scaleUnit 2 k) (scaleUnit_pow 2 k))
        (Multiplicative.ofAdd ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2)))) := by
    simp
  refine ⟨(MulEquiv.subgroupCongr (by rw [commutator_eq_zpowers, heq])).trans ?_⟩
  exact zpowersInlMulEquivZMod (m := 2) (k := 2 ^ (k + 1)) (n := 2 ^ (k + 2))
    (pow_ne_zero _ two_ne_zero) (by rw [mul_comm, ← pow_succ])

/-- For every $3 \le n$, the center of `ModularMaximalCyclicGroup 2 (n - 3)` is cyclic of order
$2^{n-2}$, explicitly isomorphic to `Multiplicative (ZMod (2 ^ (n - 2)))`. -/
theorem modularMaximalCyclicGroup_center_mulEquiv_zmod {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (Subgroup.center (ModularMaximalCyclicGroup 2 (n - 3)) ≃*
      Multiplicative (ZMod (2 ^ (n - 2)))) := by
  rw [show n - 2 = n - 3 + 1 by omega]
  refine ⟨(MulEquiv.subgroupCongr (center_eq_zpowers Nat.prime_two (n - 3))).trans ?_⟩
  exact zpowersInlMulEquivZMod (m := 2 ^ (n - 3 + 1)) (k := 2) (n := 2 ^ (n - 3 + 2))
    two_ne_zero (pow_succ 2 (n - 3 + 1)).symm

/-- Every proper subgroup of `ModularMaximalCyclicGroup 2 (n - 3)` ($3 \le n$) is abelian. -/
theorem modularMaximalCyclicGroup_isMulCommutative_of_ne_top {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (ModularMaximalCyclicGroup 2 (n - 3))) (hH : H ≠ ⊤) :
    IsMulCommutative H := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  subst hk
  revert H hH
  rw [Nat.add_sub_cancel]
  intro H hH
  have : Finite (ModularMaximalCyclicGroup 2 k) := finite Nat.prime_two k
  let π := kleinFourQuotHom k
  have hmap_ne_top : H.map π ≠ ⊤ := fun htop ↦
    hH ((isFrattiniExtension_kleinFourQuotHom k).eq_top_of_map_eq_top htop)
  have hdvd4 : Nat.card (H.map π) ∣ 4 := by
    have h4 : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    simpa only [h4] using Subgroup.card_subgroup_dvd_card (H.map π)
  have hne4 : Nat.card (H.map π) ≠ 4 := fun h4 ↦ by
    have hcard_top : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact hmap_ne_top (Subgroup.eq_top_of_card_eq _ (h4.trans hcard_top.symm))
  have hcyc : IsCyclic (H.map π) := by
    have h12 : Nat.card (H.map π) = 1 ∨ Nat.card (H.map π) = 2 := by
      have hpos : 0 < Nat.card (H.map π) := Nat.card_pos
      have hle4 : Nat.card (H.map π) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
      interval_cases Nat.card (H.map π) <;>
        first | exact Or.inl rfl | exact Or.inr rfl | omega
    rcases h12 with h1 | h2
    · have : Subsingleton (H.map π) := (Nat.card_eq_one_iff_unique.mp h1).1
      infer_instance
    · exact isCyclic_of_prime_card (p := 2) h2
  let f : H →* H.map π :=
    (π.comp H.subtype).codRestrict (H.map π) fun x ↦ Subgroup.mem_map_of_mem π x.2
  have hker : f.ker ≤ Subgroup.center H := by
    intro x hx
    have hxπ : x.1 ∈ π.ker := by
      simpa only [f, MonoidHom.mem_ker, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype, Subtype.ext_iff, Subgroup.coe_one] using hx
    rw [ker_kleinFourQuotHom] at hxπ
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp hxπ y.1)
  exact f.isMulCommutative_of_isCyclic_of_ker_le_center hker

/-- Every proper quotient of `ModularMaximalCyclicGroup 2 (n - 3)` ($3 \le n$) (i.e., quotient by a
nontrivial normal subgroup) is abelian. -/
theorem modularMaximalCyclicGroup_isMulCommutative_quotient_of_ne_bot {n : ℕ} (hn : 3 ≤ n)
    (N : Subgroup (ModularMaximalCyclicGroup 2 (n - 3))) [N.Normal] (hN : N ≠ ⊥) :
    IsMulCommutative (ModularMaximalCyclicGroup 2 (n - 3) ⧸ N) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  subst hk
  revert N hN
  rw [Nat.add_sub_cancel]
  intro N hNnorm hN
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (ModularMaximalCyclicGroup 2 k) := finite Nat.prime_two k
  obtain ⟨z, hz_mem, hz_ord⟩ := (isPGroup 2 k).exists_mem_inf_center_orderOf_eq_prime hN
  have hzN : z ∈ N := hz_mem.1
  have hzZ : z ∈ Subgroup.center (ModularMaximalCyclicGroup 2 k) := hz_mem.2
  have hz_sq : z ^ 2 = 1 := by simpa [hz_ord] using pow_orderOf_eq_one z
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by simp [h1] at hz_ord
  have hz_right : z.right = 1 := by
    rw [center_eq_zpowers Nat.prime_two k, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff] at hzZ
    obtain ⟨_, rfl⟩ := hzZ
    rfl
  let x : ZMod (2 ^ (k + 2)) := Multiplicative.toAdd z.left
  have hx_ne0 : x ≠ 0 := fun hx0 ↦ hz_ne1 <|
    SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [x, hx0])) hz_right
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp hx_ne0)
  have h2x : (2 : ZMod (2 ^ (k + 2))) * x = 0 := by
    have hl := congrArg (fun g : ModularMaximalCyclicGroup 2 k ↦ Multiplicative.toAdd g.left) hz_sq
    have hz_inl : z = SemidirectProduct.inl z.left := SemidirectProduct.ext rfl hz_right
    nth_rw 1 [hz_inl] at hl
    rw [← map_pow, SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_pow,
      toAdd_one, nsmul_eq_mul, Nat.cast_ofNat] at hl
    exact hl
  have hdvd : 2 ^ (k + 2) ∣ 2 * x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rwa [ZMod.natCast_zmod_val]
  have hdvd_half : 2 ^ (k + 1) ∣ x.val := by
    have hdvd' : 2 * 2 ^ (k + 1) ∣ 2 * x.val :=
      Nat.dvd_trans (dvd_of_eq (pow_succ' 2 (k + 1)).symm) hdvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd'
  obtain ⟨q, hq⟩ := hdvd_half
  have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hx_lt : x.val < 2 ^ (k + 2) := x.val_lt
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq : q = 0 := by omega
    rw [hq_eq, mul_zero] at hq
    omega
  have hq_lt : q < 2 := by
    have hx_lt' : 2 ^ (k + 1) * q < 2 ^ (k + 1) * 2 :=
      lt_of_lt_of_eq (hq ▸ hx_lt) (pow_succ 2 (k + 1))
    exact (Nat.mul_lt_mul_left (pow_pos (by decide : 0 < 2) (k + 1))).mp hx_lt'
  have hq1 : q = 1 := by omega
  have hx_eq : x = (2 : ZMod (2 ^ (k + 2))) ^ (k + 1) := by
    rw [← ZMod.natCast_zmod_val x, hq, hq1, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hz_eq : z = SemidirectProduct.inl
      (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 2))) ^ (k + 1))) :=
    SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [x, hx_eq])) hz_right
  have hcomm_le : commutator (ModularMaximalCyclicGroup 2 k) ≤ N := by
    rw [commutator_eq_zpowers, Subgroup.zpowers_le]
    exact hz_eq ▸ hzN
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm_le

/-- Relator set in `FreeGroup (Fin 2)` for the repaired modular maximal-cyclic $2$-group
$\langle a, b \mid a^{2^{n-1}} = b^2 = 1,\, b^{-1}ab = a^{1 + 2^{n-2}} \rangle$, with `0`
representing $a$ and `1` representing $b$. -/
@[expose] def modularRel (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  { FreeGroup.of 0 ^ (2 ^ (n - 1)),
    FreeGroup.of 1 ^ 2,
    (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0 ^ (1 + 2 ^ (n - 2)))⁻¹ }

/-- Unfolding equation for `Papers.arxiv_2602_18829.modularRel`. -/
theorem modularRel_def (n : ℕ) :
    modularRel n =
      { FreeGroup.of 0 ^ (2 ^ (n - 1)),
        FreeGroup.of 1 ^ 2,
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
          (FreeGroup.of 0 ^ (1 + 2 ^ (n - 2)))⁻¹ } := rfl

/-- Membership characterization for `Papers.arxiv_2602_18829.modularRel`. -/
@[simp, grind =]
theorem mem_modularRel_iff (n : ℕ) (x : FreeGroup (Fin 2)) :
    x ∈ modularRel n ↔
      x = FreeGroup.of 0 ^ (2 ^ (n - 1)) ∨
        x = FreeGroup.of 1 ^ 2 ∨
        x = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
          (FreeGroup.of 0 ^ (1 + 2 ^ (n - 2)))⁻¹ := Iff.rfl

private def toModularFun (n : ℕ) : Fin 2 → ModularMaximalCyclicGroup 2 (n - 3)
  | 0 => SplitMetacyclicGroup.a (2 ^ (n - 3 + 2)) 2 (scaleUnit 2 (n - 3)) (scaleUnit_pow 2 (n - 3))
  | 1 => SplitMetacyclicGroup.s (2 ^ (n - 3 + 2)) 2 (scaleUnit 2 (n - 3)) (scaleUnit_pow 2 (n - 3))

private lemma toModularFun_rels (n : ℕ) (hn : 3 ≤ n) :
    ∀ x ∈ modularRel n, FreeGroup.lift (toModularFun n) x = 1 := by
  intro x hx
  have hrel := modularMaximalCyclicGroup_generators_rel hn
  rcases hx with rfl | rfl | rfl
  · simp [toModularFun, hrel.1]
  · simp [toModularFun, hrel.2.1]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, toModularFun]
    rw [hrel.2.2.1, mul_inv_cancel]

private def toModularHom (n : ℕ) (hn : 3 ≤ n) :
    PresentedGroup (modularRel n) →* ModularMaximalCyclicGroup 2 (n - 3) :=
  PresentedGroup.toGroup (toModularFun_rels n hn)

private lemma toModularHom_surjective (n : ℕ) (hn : 3 ≤ n) :
    Function.Surjective (toModularHom n hn) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  have hgen := (modularMaximalCyclicGroup_generators_rel hn).2.2.2
  rw [← hgen, Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl
  · exact ⟨PresentedGroup.of 0, by simp [toModularHom, toModularFun]⟩
  · exact ⟨PresentedGroup.of 1, by simp [toModularHom, toModularFun]⟩

private lemma presentedGroup_modularRel_finite_and_card_le (n : ℕ) (hn : 3 ≤ n) :
    Finite (PresentedGroup (modularRel n)) ∧
      Nat.card (PresentedGroup (modularRel n)) ≤ 2 ^ n := by
  let x : PresentedGroup (modularRel n) := PresentedGroup.of 0
  let y : PresentedGroup (modularRel n) := PresentedGroup.of 1
  have hx_pow : x ^ (2 ^ (n - 1)) = 1 := by
    have hmem : FreeGroup.of (0 : Fin 2) ^ (2 ^ (n - 1)) ∈ modularRel n := Or.inl rfl
    simpa [x, PresentedGroup.of] using PresentedGroup.one_of_mem hmem
  have hy_sq : y ^ 2 = 1 := by
    have hmem : FreeGroup.of (1 : Fin 2) ^ 2 ∈ modularRel n := Or.inr (Or.inl rfl)
    simpa [y, PresentedGroup.of] using PresentedGroup.one_of_mem hmem
  have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hy_conj : y⁻¹ * x * y = x ^ (1 + 2 ^ (n - 2)) := by
    have hmem : (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 0 ^ (1 + 2 ^ (n - 2)))⁻¹ ∈ modularRel n := Or.inr (Or.inr rfl)
    have h1 : y⁻¹ * x * y * (x ^ (1 + 2 ^ (n - 2)))⁻¹ = 1 := by
      simpa [x, y, PresentedGroup.of] using PresentedGroup.one_of_mem hmem
    exact mul_inv_eq_one.mp h1
  have hy_swap : y * x = x ^ (1 + 2 ^ (n - 2)) * y := by
    have hyy : y * y = 1 := by rwa [← sq]
    calc
      y * x = (y⁻¹ * x * y) * y := by rw [hy_inv, mul_assoc (y * x), hyy, mul_one]
      _ = x ^ (1 + 2 ^ (n - 2)) * y := by rw [hy_conj]
  have hy_swap_pow : ∀ k : ℕ, y * x ^ k = x ^ ((1 + 2 ^ (n - 2)) * k) * y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        y * x ^ (k + 1) = (y * x ^ k) * x := by rw [pow_succ, ← mul_assoc]
        _ = x ^ ((1 + 2 ^ (n - 2)) * k) * (y * x) := by rw [ih, mul_assoc]
        _ = x ^ ((1 + 2 ^ (n - 2)) * k) * (x ^ (1 + 2 ^ (n - 2)) * y) := by rw [hy_swap]
        _ = x ^ ((1 + 2 ^ (n - 2)) * (k + 1)) * y := by
          rw [← mul_assoc, ← pow_add, Nat.mul_add, mul_one]
  have hx_pow_mod : ∀ m : ℕ, x ^ m = x ^ (m % 2 ^ (n - 1)) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m (2 ^ (n - 1)), pow_add, pow_mul, hx_pow, one_pow, one_mul]
  have hy_pow_mod : ∀ m : ℕ, y ^ m = y ^ (m % 2) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, hy_sq, one_pow, one_mul]
  let S : Subgroup (PresentedGroup (modularRel n)) :=
    { carrier := {g | ∃ i j : ℕ, i < 2 ^ (n - 1) ∧ j < 2 ∧ g = x ^ i * y ^ j}
      one_mem' := ⟨0, 0, pow_pos (by decide) _, by decide, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i, j, hi, hj, rfl⟩ ⟨k, l, hk, hl, rfl⟩
        have hj_cases : j = 0 ∨ j = 1 := by omega
        rcases hj_cases with rfl | rfl
        · refine ⟨(i + k) % 2 ^ (n - 1), l, Nat.mod_lt _ (pow_pos (by decide) _), hl, ?_⟩
          rw [pow_zero, mul_one, ← mul_assoc, ← pow_add, ← hx_pow_mod]
        · refine ⟨(i + (1 + 2 ^ (n - 2)) * k) % 2 ^ (n - 1), (1 + l) % 2,
            Nat.mod_lt _ (pow_pos (by decide) _), Nat.mod_lt _ (by decide), ?_⟩
          calc
            x ^ i * y ^ 1 * (x ^ k * y ^ l)
                = x ^ i * ((y * x ^ k) * y ^ l) := by rw [pow_one, mul_assoc (x ^ i), mul_assoc y]
            _ = x ^ i * ((x ^ ((1 + 2 ^ (n - 2)) * k) * y) * y ^ l) := by rw [hy_swap_pow]
            _ = (x ^ i * x ^ ((1 + 2 ^ (n - 2)) * k)) * (y * y ^ l) := by simp only [mul_assoc]
            _ = x ^ ((i + (1 + 2 ^ (n - 2)) * k) % 2 ^ (n - 1)) * y ^ ((1 + l) % 2) := by
                  rw [← pow_add, ← hx_pow_mod, ← pow_succ' y l, Nat.add_comm l 1, ← hy_pow_mod]
      inv_mem' := by
        rintro _ ⟨i, j, hi, hj, rfl⟩
        have hj_cases : j = 0 ∨ j = 1 := by omega
        have hxinv : (x ^ i)⁻¹ = x ^ ((2 ^ (n - 1) - i) % 2 ^ (n - 1)) := by
          rw [← hx_pow_mod]
          refine inv_eq_of_mul_eq_one_right ?_
          rw [← pow_add, Nat.add_sub_of_le hi.le, hx_pow]
        rcases hj_cases with rfl | rfl
        · refine ⟨(2 ^ (n - 1) - i) % 2 ^ (n - 1), 0,
            Nat.mod_lt _ (pow_pos (by decide) _), by decide, ?_⟩
          simp [hxinv]
        · refine ⟨((1 + 2 ^ (n - 2)) * ((2 ^ (n - 1) - i) % 2 ^ (n - 1))) % 2 ^ (n - 1), 1,
            Nat.mod_lt _ (pow_pos (by decide) _), by decide, ?_⟩
          rw [pow_one, mul_inv_rev, hy_inv, hxinv, hy_swap_pow, ← hx_pow_mod] }
  have hx_mem : x ∈ S := ⟨1, 0, Nat.one_lt_two_pow (by omega), by decide, by simp [x]⟩
  have hy_mem : y ∈ S := ⟨0, 1, pow_pos (by decide) _, by decide, by simp [y]⟩
  have hS_top : S = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    induction g using QuotientGroup.induction_on with
    | H w =>
      refine FreeGroup.induction_on w S.one_mem (fun idx ↦ ?_) (fun idx _ ↦ ?_)
        (fun _ _ ha hb ↦ S.mul_mem ha hb)
      · fin_cases idx
        · exact (hx_mem : x ∈ S)
        · exact (hy_mem : y ∈ S)
      · fin_cases idx
        · exact S.inv_mem hx_mem
        · exact S.inv_mem hy_mem
  let f : Fin (2 ^ (n - 1)) × Fin 2 → PresentedGroup (modularRel n) := fun p ↦ x ^ p.1.1 * y ^ p.2.1
  have hf_surj : Function.Surjective f := fun g ↦ by
    have hg : g ∈ S := hS_top ▸ Subgroup.mem_top g
    obtain ⟨i, j, hi, hj, rfl⟩ := hg
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  have hfin_pg : Finite (PresentedGroup (modularRel n)) := Finite.of_surjective f hf_surj
  have hcard : Nat.card (PresentedGroup (modularRel n)) ≤ 2 ^ n := by
    calc
      Nat.card (PresentedGroup (modularRel n))
          ≤ Nat.card (Fin (2 ^ (n - 1)) × Fin 2) := Nat.card_le_card_of_surjective f hf_surj
      _ = 2 ^ (n - 1) * 2 := by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
      _ = 2 ^ n := by rw [← pow_succ, show n - 1 + 1 = n by omega]
  exact ⟨hfin_pg, hcard⟩

/-- Explicit isomorphism between the repaired presentation
`PresentedGroup (Papers.arxiv_2602_18829.modularRel n)` and
`ModularMaximalCyclicGroup 2 (n - 3)` for all $3 \le n$, sending $a \mapsto a_{2, n-3}$ and
$b \mapsto s_{2, n-3}$. -/
noncomputable def presentedGroupModularEquiv (n : ℕ) (hn : 3 ≤ n) :
    PresentedGroup (modularRel n) ≃* ModularMaximalCyclicGroup 2 (n - 3) := by
  have hfin := presentedGroup_modularRel_finite_and_card_le n hn
  have _ : Finite (PresentedGroup (modularRel n)) := hfin.1
  have _ : Finite (ModularMaximalCyclicGroup 2 (n - 3)) := finite Nat.prime_two (n - 3)
  have hsurj : Function.Surjective (toModularHom n hn) := toModularHom_surjective n hn
  have hinj : Function.Injective (toModularHom n hn) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (toModularHom n hn).ker
    have hrange : (toModularHom n hn).range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
    have hquot : Nat.card (PresentedGroup (modularRel n) ⧸ (toModularHom n hn).ker) =
        Nat.card (ModularMaximalCyclicGroup 2 (n - 3)) := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (toModularHom n hn)).toEquiv,
        hrange, Nat.card_congr Subgroup.topEquiv.toEquiv]
    rw [hquot, modularMaximalCyclicGroup_nat_card hn] at hmul
    have hker_le : Nat.card (toModularHom n hn).ker ≤ 1 := by
      have hpos : 0 < 2 ^ n := pow_pos (by decide) n
      nlinarith [hfin.2]
    exact Subgroup.eq_bot_of_card_le _ hker_le
  exact MulEquiv.ofBijective (toModularHom n hn) ⟨hinj, hsurj⟩

/-- Evaluation of `Papers.arxiv_2602_18829.presentedGroupModularEquiv` on generator
`PresentedGroup.of z`. -/
theorem presentedGroupModularEquiv_apply_of (n : ℕ) (hn : 3 ≤ n) (z : Fin 2) :
    presentedGroupModularEquiv n hn (PresentedGroup.of z) =
      match z with
      | 0 => SplitMetacyclicGroup.a (2 ^ (n - 3 + 2)) 2 (scaleUnit 2 (n - 3))
          (scaleUnit_pow 2 (n - 3))
      | 1 => SplitMetacyclicGroup.s (2 ^ (n - 3 + 2)) 2 (scaleUnit 2 (n - 3))
          (scaleUnit_pow 2 (n - 3)) := by
  fin_cases z <;> simp [presentedGroupModularEquiv, toModularHom, toModularFun]

/-- Evaluation of `Papers.arxiv_2602_18829.presentedGroupModularEquiv` on generator `0`. -/
@[simp, grind =]
theorem presentedGroupModularEquiv_of_zero (n : ℕ) (hn : 3 ≤ n) :
    presentedGroupModularEquiv n hn (PresentedGroup.of 0) =
      SplitMetacyclicGroup.a (2 ^ (n - 3 + 2)) 2 (scaleUnit 2 (n - 3))
        (scaleUnit_pow 2 (n - 3)) := by
  simp [presentedGroupModularEquiv, toModularHom, toModularFun]

/-- Evaluation of `Papers.arxiv_2602_18829.presentedGroupModularEquiv` on generator `1`. -/
@[simp, grind =]
theorem presentedGroupModularEquiv_of_one (n : ℕ) (hn : 3 ≤ n) :
    presentedGroupModularEquiv n hn (PresentedGroup.of 1) =
      SplitMetacyclicGroup.s (2 ^ (n - 3 + 2)) 2 (scaleUnit 2 (n - 3))
        (scaleUnit_pow 2 (n - 3)) := by
  simp [presentedGroupModularEquiv, toModularHom, toModularFun]

end ModularRepair

end Papers.arxiv_2602_18829

end
