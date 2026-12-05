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

public import Papers.arxiv_2606_23735.PanmagicSubgroups
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Data.Int.GCD
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cycle Types of Affine and Panmagic Permutations over $\mathbb{Z}/n\mathbb{Z}$

This module formalizes Section 8.1 (`\label{CycAffPan}`, `\label{FixConj}`, `\label{GAcycletypes}`,
`\label{panmagiccycletype}`) of Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic
permutations from the Post coset theorem* (`arXiv:2606.23735`):

1. **Fixed points and shift conjugation (`\label{FixConj}`)**: conjugation of `linearPerm` by powers
   of `shiftPerm n`, the $\gcd(a - 1, n) \mid b$ fixed-point criterion for `affinePerm a b`, and the
   equivalence between conjugacy of $\pi_{a, b}$ to $\pi_a$, conjugacy via a power of $\kappa$, and
   existence of a fixed point (specializing to all panmagic permutations).
2. **Full cycle type of affine permutations with fixed points (`\label{GAcycletypes}`)**: full cycle
   decomposition of left translations `Equiv.mulLeft g`, divisor-fiber decomposition of `linearPerm`
   and `affinePerm` on `Equiv.Perm.fullCycleType`, and cycle-length membership and multiplicity
   formulas $\varphi(d) / \mathrm{ord}_d(a)$ over $d \mid n$.
3. **Cycle-type characterizations (`\label{panmagiccycletype}`)**: panmagic affine permutations as
   those with one $1$-cycle and no $2$-cycles, linear multidihedral permutations as those with cycle
   lengths at most $2$, the single $n$-cycle of `shiftPerm n`, and Thompson's witness $\psi$.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2606.23735»`:

- **Fixed points and shift conjugation**: `count_one_fullCycleType_of_isPanmagicPerm`,
  `exists_fixedPoint_of_isPanmagicPerm`, `shiftPerm_zpow_inv_mul_linearPerm_mul_shiftPerm_zpow`,
  `shiftPerm_pow_inv_mul_linearPerm_mul_shiftPerm_pow`, `exists_fixedPoint_affinePerm_iff_gcd_dvd`,
  `exists_shiftPerm_zpow_conj_linearPerm_iff`, `exists_shiftPerm_pow_conj_linearPerm_iff`,
  `isConj_affinePerm_linearPerm_iff`, `isConj_affinePerm_linearPerm_iff_gcd_dvd`,
  `exists_shiftPerm_pow_conj_linearPerm_of_isPanmagicPerm`,
  `isConj_affinePerm_linearPerm_of_isPanmagicPerm`.
- **Full cycle types of linear and affine permutations**: `fullCycleType_mulLeft`,
  `orderOf_val_cast_eq_orderOf_unitsMap_of_dvd`, `fullCycleType_linearPerm`,
  `mem_fullCycleType_linearPerm_iff`, `count_fullCycleType_linearPerm`,
  `fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint`,
  `fullCycleType_affinePerm_of_fixedPoint`, `fullCycleType_affinePerm_of_isPanmagicPerm`.
- **Panmagic and multidihedral cycle-type criteria**: `isPanmagicPerm_affinePerm_iff_fullCycleType`,
  `isPanmagicPerm_iff_fullCycleType_of_mem_affinePermSubgroup`,
  `linearPerm_mem_multidihedralPermSubgroup_iff_forall_mem_fullCycleType_le_two`,
  `fullCycleType_shiftPerm`, `count_one_fullCycleType_shiftPerm`, `fullCycleType_thompsonPerm`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 8.1
  (`\label{CycAffPan}`, lines 488–515):
  - Fixed-point count and congruence criterion (lines 492–493):
    `count_one_fullCycleType_of_isPanmagicPerm`, `exists_fixedPoint_affinePerm_iff_gcd_dvd`.
  - `\label{FixConj}` (lines 494–499): `shiftPerm_zpow_inv_mul_linearPerm_mul_shiftPerm_zpow`,
    `shiftPerm_pow_inv_mul_linearPerm_mul_shiftPerm_pow`,
    `exists_shiftPerm_pow_conj_linearPerm_iff`, `isConj_affinePerm_linearPerm_iff`,
    `isConj_affinePerm_linearPerm_iff_gcd_dvd`, `isConj_affinePerm_linearPerm_of_isPanmagicPerm`.
  - `\label{GAcycletypes}` (lines 500–504): `fullCycleType_mulLeft`,
    `orderOf_val_cast_eq_orderOf_unitsMap_of_dvd`, `fullCycleType_linearPerm`,
    `mem_fullCycleType_linearPerm_iff`, `count_fullCycleType_linearPerm`,
    `fullCycleType_affinePerm_of_fixedPoint`, `fullCycleType_affinePerm_of_isPanmagicPerm`.
  - `\label{panmagiccycletype}` and multidihedral/shift comparison (lines 506–514):
    `isPanmagicPerm_affinePerm_iff_fullCycleType`,
    `isPanmagicPerm_iff_fullCycleType_of_mem_affinePermSubgroup`,
    `linearPerm_mem_multidihedralPermSubgroup_iff_forall_mem_fullCycleType_le_two`,
    `fullCycleType_shiftPerm`, `count_one_fullCycleType_shiftPerm`.
-/

public section

namespace Papers.arxiv_2606_23735

/-! ### Fixed points and conjugation by powers of the cyclic shift -/

private lemma count_one_fullCycleType_eq_card_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : σ.fullCycleType.count 1 = Fintype.card {x : α // σ x = x} := by
  rw [Equiv.Perm.count_one_fullCycleType, Equiv.Perm.card_subtype_apply_eq]

private lemma exists_fixedPoint_of_count_one_pos {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (h : 0 < σ.fullCycleType.count 1) : ∃ x : α, σ x = x := by
  rw [count_one_fullCycleType_eq_card_fixed] at h
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp h
  exact ⟨x, hx⟩

/-- Every panmagic permutation on `ZMod n` ($n \neq 0$) has exactly one $1$-cycle in its full cycle
decomposition. -/
theorem count_one_fullCycleType_of_isPanmagicPerm {n : ℕ} [NeZero n] {σ : Equiv.Perm (ZMod n)}
    (h : IsPanmagicPerm σ) : σ.fullCycleType.count 1 = 1 := by
  rw [count_one_fullCycleType_eq_card_fixed]
  exact (isMagicPerm_iff_card_fixed_and_flipped.mp h.isMagicPerm).1

/-- Every panmagic permutation on `ZMod n` ($n \neq 0$) admits a fixed point. -/
theorem exists_fixedPoint_of_isPanmagicPerm {n : ℕ} [NeZero n] {σ : Equiv.Perm (ZMod n)}
    (h : IsPanmagicPerm σ) : ∃ x : ZMod n, σ x = x := by
  refine exists_fixedPoint_of_count_one_pos ?_
  rw [count_one_fullCycleType_of_isPanmagicPerm h]
  exact Nat.one_pos

/-- Conjugating `linearPerm a` by $\kappa^t$ ($t \in \mathbb{Z}$) yields $\pi_{a, (a - 1) t}$. -/
theorem shiftPerm_zpow_inv_mul_linearPerm_mul_shiftPerm_zpow {n : ℕ} (a : (ZMod n)ˣ) (t : ℤ) :
    (shiftPerm n ^ t)⁻¹ * linearPerm a * shiftPerm n ^ t =
      affinePerm a (((a : ZMod n) - 1) * (t : ZMod n)) := by
  ext x
  rw [← zpow_neg]
  simp only [Equiv.Perm.mul_apply, shiftPerm_zpow_apply, linearPerm_apply, affinePerm_apply,
    Int.cast_neg]
  ring

/-- Conjugating `linearPerm a` by $\kappa^k$ ($k \in \mathbb{N}$) yields $\pi_{a, (a - 1) k}$. -/
theorem shiftPerm_pow_inv_mul_linearPerm_mul_shiftPerm_pow {n : ℕ} (a : (ZMod n)ˣ) (k : ℕ) :
    (shiftPerm n ^ k)⁻¹ * linearPerm a * shiftPerm n ^ k =
      affinePerm a (((a : ZMod n) - 1) * (k : ZMod n)) := by
  simpa only [zpow_natCast, Int.cast_natCast] using
    shiftPerm_zpow_inv_mul_linearPerm_mul_shiftPerm_zpow a k

private lemma exists_mul_eq_iff_gcd_dvd {n : ℕ} [NeZero n] (c y : ZMod n) :
    (∃ t : ZMod n, c * t = y) ↔ Nat.gcd c.val n ∣ y.val := by
  set g := Nat.gcd c.val n
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hcast : (((c.val : ℤ) * (t.val : ℤ) : ℤ) : ZMod n) = ((y.val : ℤ) : ZMod n) := by
      push_cast; rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hdvd_sub := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcast
    have hg_n : (g : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c.val n)
    have hg_c : (g : ℤ) ∣ (c.val : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c.val n)
    have hsum := dvd_add (dvd_trans hg_n hdvd_sub) (dvd_mul_of_dvd_left hg_c (t.val : ℤ))
    rw [sub_add_cancel] at hsum
    exact Int.natCast_dvd_natCast.mp hsum
  · have hbez : ((g : ℤ) : ZMod n) =
        ((c.val : ℤ) : ZMod n) * (Nat.gcdA c.val n : ZMod n) +
          ((n : ℤ) : ZMod n) * (Nat.gcdB c.val n : ZMod n) := by
      simpa only [Int.cast_add, Int.cast_mul] using
        congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab c.val n)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, CharP.cast_eq_zero, zero_mul,
      add_zero] at hbez
    exact ⟨(Nat.gcdA c.val n : ZMod n) * (q : ZMod n),
      by rw [← mul_assoc, ← hbez, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]⟩

private lemma exists_fixedPoint_affinePerm_iff_exists_mul {n : ℕ} {a : (ZMod n)ˣ} {b : ZMod n} :
    (∃ x : ZMod n, affinePerm a b x = x) ↔ ∃ t : ZMod n, ((a : ZMod n) - 1) * t = b := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨-t, ?_⟩⟩
  · rw [affinePerm_apply] at hx; linear_combination -hx
  · rw [affinePerm_apply]; linear_combination -ht

/-- For $n \neq 0$, the affine permutation $\pi_{a, b}$ on `ZMod n` has a fixed point if and only if
$\gcd((a - 1)\bmod n, n)$ divides $b \bmod n$. -/
theorem exists_fixedPoint_affinePerm_iff_gcd_dvd {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} {b : ZMod n} :
    (∃ x : ZMod n, affinePerm a b x = x) ↔ Nat.gcd ((a : ZMod n) - 1).val n ∣ b.val := by
  rw [exists_fixedPoint_affinePerm_iff_exists_mul, exists_mul_eq_iff_gcd_dvd]

/-- For $n \neq 0$, `linearPerm a` can be conjugated to `affinePerm a b` by an integer power of
`shiftPerm n` if and only if `affinePerm a b` has a fixed point. -/
theorem exists_shiftPerm_zpow_conj_linearPerm_iff {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} :
    (∃ t : ℤ, (shiftPerm n ^ t)⁻¹ * linearPerm a * shiftPerm n ^ t = affinePerm a b) ↔
      ∃ x : ZMod n, affinePerm a b x = x := by
  simp_rw [shiftPerm_zpow_inv_mul_linearPerm_mul_shiftPerm_zpow, affinePerm_eq_affinePerm_iff,
    true_and, exists_fixedPoint_affinePerm_iff_exists_mul]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨(t : ZMod n), ht⟩, fun ⟨t, ht⟩ ↦ ⟨t.val, ?_⟩⟩
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- For $n \neq 0$, `linearPerm a` can be conjugated to `affinePerm a b` by a natural-number power
of `shiftPerm n` if and only if `affinePerm a b` has a fixed point. -/
theorem exists_shiftPerm_pow_conj_linearPerm_iff {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} {b : ZMod n} :
    (∃ k : ℕ, (shiftPerm n ^ k)⁻¹ * linearPerm a * shiftPerm n ^ k = affinePerm a b) ↔
      ∃ x : ZMod n, affinePerm a b x = x := by
  simp_rw [shiftPerm_pow_inv_mul_linearPerm_mul_shiftPerm_pow, affinePerm_eq_affinePerm_iff,
    true_and, exists_fixedPoint_affinePerm_iff_exists_mul]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(k : ZMod n), hk⟩, fun ⟨t, ht⟩ ↦ ⟨t.val, ?_⟩⟩
  rwa [ZMod.natCast_zmod_val]

/-- For $n \neq 0$, `affinePerm a b` is conjugate to `linearPerm a` in `Equiv.Perm (ZMod n)` if and
only if `affinePerm a b` has a fixed point. -/
theorem isConj_affinePerm_linearPerm_iff {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} {b : ZMod n} :
    IsConj (affinePerm a b) (linearPerm a) ↔ ∃ x : ZMod n, affinePerm a b x = x := by
  refine ⟨fun hconj ↦ exists_fixedPoint_of_count_one_pos ?_, fun hfix ↦ ?_⟩
  · rw [Equiv.Perm.fullCycleType_eq_of_isConj hconj, count_one_fullCycleType_eq_card_fixed]
    exact Fintype.card_pos_iff.mpr ⟨⟨0, by simp⟩⟩
  · obtain ⟨k, hk⟩ := exists_shiftPerm_pow_conj_linearPerm_iff.mpr hfix
    refine isConj_iff.mpr ⟨shiftPerm n ^ k, ?_⟩
    rw [← hk, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- For $n \neq 0$, `affinePerm a b` is conjugate to `linearPerm a` in `Equiv.Perm (ZMod n)` if and
only if $\gcd((a - 1)\bmod n, n) \mid (b \bmod n)$. -/
theorem isConj_affinePerm_linearPerm_iff_gcd_dvd {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} :
    IsConj (affinePerm a b) (linearPerm a) ↔ Nat.gcd ((a : ZMod n) - 1).val n ∣ b.val := by
  rw [isConj_affinePerm_linearPerm_iff, exists_fixedPoint_affinePerm_iff_gcd_dvd]

/-- Every panmagic affine permutation $\pi_{a, b}$ on `ZMod n` ($n \neq 0$) is obtained from
`linearPerm a` by conjugating with a power of `shiftPerm n`. -/
theorem exists_shiftPerm_pow_conj_linearPerm_of_isPanmagicPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} (h : IsPanmagicPerm (affinePerm a b)) :
    ∃ k : ℕ, (shiftPerm n ^ k)⁻¹ * linearPerm a * shiftPerm n ^ k = affinePerm a b := by
  exact exists_shiftPerm_pow_conj_linearPerm_iff.mpr (exists_fixedPoint_of_isPanmagicPerm h)

/-- Every panmagic affine permutation $\pi_{a, b}$ on `ZMod n` ($n \neq 0$) is conjugate to
`linearPerm a` in `Equiv.Perm (ZMod n)`. -/
theorem isConj_affinePerm_linearPerm_of_isPanmagicPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} (h : IsPanmagicPerm (affinePerm a b)) :
    IsConj (affinePerm a b) (linearPerm a) := by
  exact isConj_affinePerm_linearPerm_iff.mpr (exists_fixedPoint_of_isPanmagicPerm h)

/-! ### Full cycle types of group translations, linear permutations, and affine permutations -/

private lemma iterate_mulLeft {H : Type*} [Group H] (g : H) (m : ℕ) (x : H) :
    (Equiv.mulLeft g)^[m] x = g ^ m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Equiv.coe_mulLeft]; dsimp only
    rw [← mul_assoc, ← pow_succ']

private lemma minimalPeriod_mulLeft {H : Type*} [Group H] (g : H) (x : H) :
    Function.minimalPeriod (Equiv.mulLeft g) x = orderOf g := by
  have hper_ord : Function.IsPeriodicPt (Equiv.mulLeft g) (orderOf g) x := by
    change (Equiv.mulLeft g)^[orderOf g] x = x
    rw [iterate_mulLeft, pow_orderOf_eq_one, one_mul]
  have hpow : g ^ Function.minimalPeriod (Equiv.mulLeft g) x = 1 := by
    have h := Function.iterate_minimalPeriod (f := Equiv.mulLeft g) (x := x)
    rwa [iterate_mulLeft, mul_eq_right] at h
  exact Nat.dvd_antisymm hper_ord.minimalPeriod_dvd (orderOf_dvd_of_pow_eq_one hpow)

/-- Left multiplication by $g$ on a finite group $H$ decomposes into $|H| / \mathrm{ord}(g)$
disjoint cycles, each of length $\mathrm{ord}(g)$. -/
theorem fullCycleType_mulLeft {H : Type*} [Group H] [Fintype H] [DecidableEq H] (g : H) :
    (Equiv.mulLeft g).fullCycleType =
      Multiset.replicate (Fintype.card H / orderOf g) (orderOf g) := by
  classical
  let σ : Equiv.Perm H := Equiv.mulLeft g
  have hmap : σ.fullCycleType =
      (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ))).val.map
        (fun _ ↦ orderOf g) :=
    Equiv.Perm.fullCycleType_eq_map_univ σ (Equiv.refl _) (fun x ↦ (minimalPeriod_mulLeft g x).symm)
  rw [Multiset.map_const', Finset.card_val, Finset.card_univ] at hmap
  set k := Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ))
  have hsum : Fintype.card H = k * orderOf g := by
    have hs := congrArg Multiset.sum hmap
    rwa [Equiv.Perm.sum_fullCycleType, Multiset.sum_replicate, smul_eq_mul] at hs
  rw [hmap, hsum, Nat.mul_div_cancel _ (orderOf_pos g)]

private lemma coe_unitsMap_eq_val_cast_of_dvd {d n : ℕ} [NeZero n] (hd : d ∣ n) (a : (ZMod n)ˣ) :
    ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d) = ((a : ZMod n).val : ZMod d) := by
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass]
  conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod n)]
  simp

/-- For $n \neq 0$ and $d \mid n$, the multiplicative order of $a \bmod d$ in `ZMod d` coincides
with the order of its unit reduction `ZMod.unitsMap hd a` in `(ZMod d)ˣ`. -/
theorem orderOf_val_cast_eq_orderOf_unitsMap_of_dvd {d n : ℕ} [NeZero n] (hd : d ∣ n)
    (a : (ZMod n)ˣ) :
    orderOf (((a : ZMod n).val : ZMod d)) = orderOf (ZMod.unitsMap hd a) := by
  rw [← coe_unitsMap_eq_val_cast_of_dvd hd a, orderOf_units]

private lemma gcd_val_dvd_gcd_linearPerm_val {n : ℕ} (a : (ZMod n)ˣ) (z : ZMod n) :
    Nat.gcd z.val n ∣ Nat.gcd (linearPerm a z).val n := by
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right z.val n)
  rw [linearPerm_apply, ZMod.val_mul]
  exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right z.val n)).mpr
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left z.val n) _)

private lemma gcd_linearPerm_val_eq {n : ℕ} (a : (ZMod n)ˣ) (z : ZMod n) :
    Nat.gcd (linearPerm a z).val n = Nat.gcd z.val n := by
  refine Nat.dvd_antisymm ?_ (gcd_val_dvd_gcd_linearPerm_val a z)
  have hinv := gcd_val_dvd_gcd_linearPerm_val a⁻¹ (linearPerm a z)
  rwa [← Equiv.Perm.mul_apply, linearPerm_mul, inv_mul_cancel, linearPerm_one,
    Equiv.Perm.one_apply] at hinv

private def zmodDivisorIndex {n : ℕ} [NeZero n] (z : ZMod n) : n.divisors :=
  ⟨n / Nat.gcd z.val n,
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right z.val n), NeZero.ne n⟩⟩

private lemma zmodDivisorIndex_linearPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (z : ZMod n) :
    zmodDivisorIndex (linearPerm a z) = zmodDivisorIndex z :=
  Subtype.ext (by simp only [zmodDivisorIndex, gcd_linearPerm_val_eq])

private lemma div_gcd_eq_iff_gcd_eq_div {n d : ℕ} [NeZero n] (hd : d ∈ n.divisors) (z : ZMod n) :
    n / Nat.gcd z.val n = d ↔ Nat.gcd z.val n = n / d := by
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd'_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd_dvd) hd_pos
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul1 : d * Nat.gcd z.val n = n := h ▸ Nat.div_mul_cancel (Nat.gcd_dvd_right z.val n)
    exact Nat.mul_left_cancel hd_pos (hmul1.trans (Nat.mul_div_cancel' hd_dvd).symm)
  · rw [h]
    calc n / (n / d) = (d * (n / d)) / (n / d) := by nth_rw 1 [← Nat.mul_div_cancel' hd_dvd]
      _ = d := Nat.mul_div_left d hd'_pos

private def unitsEquivZModDivisorFiber {n : ℕ} [NeZero n] (d : n.divisors) :
    (ZMod d.1)ˣ ≃ {z : ZMod n // zmodDivisorIndex z = d} := by
  set k := d.1
  have hd_dvd : k ∣ n := Nat.dvd_of_mem_divisors d.2
  have hd_pos : 0 < k := Nat.pos_of_mem_divisors d.2
  have : NeZero k := ⟨hd_pos.ne'⟩
  set d' := n / k
  have hd'_mul : d' * k = n := Nat.div_mul_cancel hd_dvd
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd_dvd) hd_pos
  have hto_lt : ∀ u : (ZMod k)ˣ, d' * (u : ZMod k).val < n := fun u ↦
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hd'_pos).trans_eq hd'_mul
  have hto_mem : ∀ u : (ZMod k)ˣ,
      zmodDivisorIndex ((d' * (u : ZMod k).val : ℕ) : ZMod n) = d := fun u ↦ by
    apply Subtype.ext
    change n / Nat.gcd (((d' * (u : ZMod k).val : ℕ) : ZMod n)).val n = k
    rw [div_gcd_eq_iff_gcd_eq_div d.2, ZMod.val_natCast_of_lt (hto_lt u)]
    change Nat.gcd (d' * (u : ZMod k).val) n = d'
    rw [← hd'_mul, Nat.gcd_mul_left, (ZMod.val_coe_unit_coprime u).gcd_eq_one, mul_one]
  have hfib : ∀ x : {z : ZMod n // zmodDivisorIndex z = d},
      Nat.gcd x.1.val n = d' ∧ d' * (x.1.val / d') = x.1.val := fun x ↦ by
    have hgz : Nat.gcd x.1.val n = d' :=
      (div_gcd_eq_iff_gcd_eq_div d.2 x.1).mp (congrArg Subtype.val x.2)
    exact ⟨hgz, Nat.mul_div_cancel' (hgz ▸ Nat.gcd_dvd_left x.1.val n)⟩
  have hinv_cop : ∀ x : {z : ZMod n // zmodDivisorIndex z = d},
      Nat.Coprime (x.1.val / d') k := fun x ↦ by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.mul_left_cancel hd'_pos ?_)
    rw [← Nat.gcd_mul_left, (hfib x).2, hd'_mul, (hfib x).1, mul_one]
  refine
    { toFun := fun u ↦ ⟨((d' * (u : ZMod k).val : ℕ) : ZMod n), hto_mem u⟩
      invFun := fun x ↦ ZMod.unitOfCoprime (x.1.val / d') (hinv_cop x)
      left_inv := fun u ↦ Units.ext (by
        rw [ZMod.coe_unitOfCoprime]; dsimp only
        rw [ZMod.val_natCast_of_lt (hto_lt u), Nat.mul_div_right _ hd'_pos, ZMod.natCast_zmod_val])
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only
        have hlt_q : x.1.val / d' < k := Nat.lt_of_mul_lt_mul_left
          (((hfib x).2.trans_lt (ZMod.val_lt x.1)).trans_eq hd'_mul.symm)
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt_q, (hfib x).2,
          ZMod.natCast_zmod_val]) }

private lemma permCongr_unitsEquivZModDivisorFiber_mulLeft {n : ℕ} [NeZero n] (a : (ZMod n)ˣ)
    (d : n.divisors) :
    (unitsEquivZModDivisorFiber d).permCongr
        (Equiv.mulLeft (ZMod.unitsMap (Nat.dvd_of_mem_divisors d.2) a)) =
      (linearPerm a).subtypePerm
        (p := fun z ↦ zmodDivisorIndex z = d)
        (fun z ↦ by rw [zmodDivisorIndex_linearPerm]) := by
  set k := d.1
  have hd_dvd : k ∣ n := Nat.dvd_of_mem_divisors d.2
  have : NeZero k := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
  set d' := n / k
  have hd'_mul : d' * k = n := Nat.div_mul_cancel hd_dvd
  refine Equiv.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := (unitsEquivZModDivisorFiber d).surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [Equiv.Perm.subtypePerm_apply, Equiv.coe_mulLeft]
  change ((d' * (((ZMod.unitsMap hd_dvd a * u : (ZMod k)ˣ) : ZMod k)).val : ℕ) : ZMod n) =
    linearPerm a ((d' * (u : ZMod k).val : ℕ) : ZMod n)
  have hw : ((ZMod.unitsMap hd_dvd a * u : (ZMod k)ˣ) : ZMod k) =
      (((a : ZMod n).val * (u : ZMod k).val : ℕ) : ZMod k) := by
    rw [Units.val_mul, coe_unitsMap_eq_val_cast_of_dvd hd_dvd a, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  rw [hw, ZMod.val_natCast]
  set m := (a : ZMod n).val * (u : ZMod k).val
  have hdiv : d' * (m % k) + n * (m / k) = d' * m := by
    calc d' * (m % k) + n * (m / k) = d' * (m % k) + d' * k * (m / k) := by rw [hd'_mul]
      _ = d' * (m % k + k * (m / k)) := by ring
      _ = d' * m := by rw [Nat.mod_add_div]
  have hmod : ((d' * (m % k) : ℕ) : ZMod n) = ((d' * m : ℕ) : ZMod n) := by
    simpa only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, add_zero] using
      congrArg (Nat.cast : ℕ → ZMod n) hdiv
  rw [hmod]; dsimp only [m]; rw [linearPerm_apply]
  conv_rhs => rw [← ZMod.natCast_zmod_val (a : ZMod n)]
  push_cast; ring

/-- For $n \neq 0$ and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, the full cycle type of
`linearPerm a` consists of $\varphi(d) / \mathrm{ord}_d(a)$ cycles of length $\mathrm{ord}_d(a)$
for every divisor $d \mid n$. -/
theorem fullCycleType_linearPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    (linearPerm a).fullCycleType =
      ∑ d ∈ n.divisors,
        Multiset.replicate (d.totient / orderOf (((a : ZMod n).val : ZMod d)))
          (orderOf (((a : ZMod n).val : ZMod d))) := by
  rw [Equiv.Perm.fullCycleType_eq_sum_subtypePerm (linearPerm a) zmodDivisorIndex
    (zmodDivisorIndex_linearPerm a), ← Finset.sum_coe_sort n.divisors]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd_dvd : d.1 ∣ n := Nat.dvd_of_mem_divisors d.2
  have : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
  have hcong : ((linearPerm a).subtypePerm
        (p := fun z ↦ zmodDivisorIndex z = d)
        (fun z ↦ by rw [zmodDivisorIndex_linearPerm])).fullCycleType =
      Multiset.replicate (d.1.totient / orderOf (((a : ZMod n).val : ZMod d.1)))
        (orderOf (((a : ZMod n).val : ZMod d.1))) := by
    rw [← permCongr_unitsEquivZModDivisorFiber_mulLeft a d,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_mulLeft, ZMod.card_units_eq_totient,
      ← orderOf_val_cast_eq_orderOf_unitsMap_of_dvd hd_dvd a]
  convert hcong

private lemma totient_div_orderOf_ne_zero {d n : ℕ} [NeZero n] (hd : d ∈ n.divisors)
    (a : (ZMod n)ˣ) : d.totient / orderOf (((a : ZMod n).val : ZMod d)) ≠ 0 := by
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have : NeZero d := ⟨hd_pos.ne'⟩
  rw [orderOf_val_cast_eq_orderOf_unitsMap_of_dvd hd_dvd a]
  set u := ZMod.unitsMap hd_dvd a
  have hdvd : orderOf u ∣ d.totient := ZMod.card_units_eq_totient d ▸ orderOf_dvd_card
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr hd_pos) hdvd) (orderOf_pos u)).ne'

/-- A natural number $l$ occurs as a cycle length in `(linearPerm a).fullCycleType` ($n \neq 0$) if
and only if $l = \mathrm{ord}_d(a)$ for some divisor $d \mid n$. -/
theorem mem_fullCycleType_linearPerm_iff {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} {l : ℕ} :
    l ∈ (linearPerm a).fullCycleType ↔
      ∃ d ∈ n.divisors, orderOf (((a : ZMod n).val : ZMod d)) = l := by
  rw [fullCycleType_linearPerm, Multiset.mem_sum]
  exact ⟨fun ⟨d, hd, hl⟩ ↦ ⟨d, hd, (Multiset.mem_replicate.mp hl).2.symm⟩,
    fun ⟨d, hd, hl⟩ ↦ ⟨d, hd, Multiset.mem_replicate.mpr ⟨totient_div_orderOf_ne_zero hd a,
      hl.symm⟩⟩⟩

/-- Multiplicity of cycle length $l$ in `(linearPerm a).fullCycleType` ($n \neq 0$). -/
theorem count_fullCycleType_linearPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (l : ℕ) :
    ((linearPerm a).fullCycleType).count l =
      ∑ d ∈ n.divisors with orderOf (((a : ZMod n).val : ZMod d)) = l, d.totient / l := by
  rw [fullCycleType_linearPerm, Multiset.count_sum', Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Multiset.count_replicate]
  split_ifs with h
  · rw [h]
  · rfl

/-- Any affine permutation $\pi_{a, b}$ on `ZMod n` ($n \neq 0$) with a fixed point has the same
full cycle type as `linearPerm a`. -/
theorem fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint {n : ℕ} [NeZero n]
    {a : (ZMod n)ˣ} {b : ZMod n} (hfix : ∃ x : ZMod n, affinePerm a b x = x) :
    (affinePerm a b).fullCycleType = (linearPerm a).fullCycleType := by
  exact Equiv.Perm.fullCycleType_eq_of_isConj (isConj_affinePerm_linearPerm_iff.mpr hfix)

/-- Explicit full cycle type of an affine permutation $\pi_{a, b}$ on `ZMod n` ($n \neq 0$) having
a fixed point: $\varphi(d) / \mathrm{ord}_d(a)$ cycles of length $\mathrm{ord}_d(a)$ for each
$d \mid n$. -/
theorem fullCycleType_affinePerm_of_fixedPoint {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} {b : ZMod n}
    (hfix : ∃ x : ZMod n, affinePerm a b x = x) :
    (affinePerm a b).fullCycleType =
      ∑ d ∈ n.divisors,
        Multiset.replicate (d.totient / orderOf (((a : ZMod n).val : ZMod d)))
          (orderOf (((a : ZMod n).val : ZMod d))) := by
  rw [fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint hfix,
    fullCycleType_linearPerm]

/-- Explicit full cycle type of a panmagic affine permutation $\pi_{a, b}$ on `ZMod n` ($n \neq 0$):
$\varphi(d) / \mathrm{ord}_d(a)$ cycles of length $\mathrm{ord}_d(a)$ for each $d \mid n$. -/
theorem fullCycleType_affinePerm_of_isPanmagicPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} (h : IsPanmagicPerm (affinePerm a b)) :
    (affinePerm a b).fullCycleType =
      ∑ d ∈ n.divisors,
        Multiset.replicate (d.totient / orderOf (((a : ZMod n).val : ZMod d)))
          (orderOf (((a : ZMod n).val : ZMod d))) := by
  exact fullCycleType_affinePerm_of_fixedPoint (exists_fixedPoint_of_isPanmagicPerm h)

/-! ### Cycle-type characterizations of panmagic and multidihedral permutations -/

private lemma orderOf_zmod_one (x : ZMod 1) : orderOf x = 1 :=
  orderOf_eq_one_iff.mpr (Subsingleton.elim x 1)

/-- For $n \neq 0$, an affine permutation $\pi_{a, b}$ on `ZMod n` is panmagic if and only if its
disjoint cycle decomposition has exactly one fixed point ($1$-cycle) and no transpositions
($2$-cycles). -/
theorem isPanmagicPerm_affinePerm_iff_fullCycleType {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} :
    IsPanmagicPerm (affinePerm a b) ↔
      (affinePerm a b).fullCycleType.count 1 = 1 ∧ 2 ∉ (affinePerm a b).fullCycleType := by
  refine ⟨fun hpan ↦ ⟨count_one_fullCycleType_of_isPanmagicPerm hpan, fun h2 ↦ ?_⟩,
    fun ⟨hc1, hno2⟩ ↦ ?_⟩
  · have hfix := exists_fixedPoint_of_isPanmagicPerm hpan
    rw [fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint hfix,
      mem_fullCycleType_linearPerm_iff] at h2
    obtain ⟨d, hd_mem, hord⟩ := h2
    have hd_ne_one : d ≠ 1 := fun h1 ↦ by subst h1; rw [orderOf_zmod_one] at hord; omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd_ne_one
    have hp_pf := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd (Nat.dvd_of_mem_divisors hd_mem),
      NeZero.ne n⟩
    have hsq_d : (((a : ZMod n).val : ZMod d)) ^ 2 = 1 := hord ▸ pow_orderOf_eq_one _
    have hhom := congrArg (ZMod.castHom hpd (ZMod p)) hsq_d
    rw [map_pow, map_natCast, map_one] at hhom
    exact (isPanmagicUnit_iff_forall_primeFactors a).mp (isPanmagicPerm_affinePerm_iff.mp hpan)
      p hp_pf hhom
  · have hfix := exists_fixedPoint_of_count_one_pos (hc1 ▸ Nat.one_pos)
    rw [fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint hfix] at hc1 hno2
    rw [isPanmagicPerm_affinePerm_iff, isPanmagicUnit_iff_forall_primeFactors]
    intro p hp_pf hsq
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_div : p ∈ n.divisors := Nat.mem_divisors.mpr ⟨hpn, NeZero.ne n⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hord_pos : 0 < orderOf (((a : ZMod n).val : ZMod p)) :=
      (orderOf_val_cast_eq_orderOf_unitsMap_of_dvd hpn a).symm ▸ orderOf_pos _
    have hord_le := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)
    obtain h1 | h2 : orderOf (((a : ZMod n).val : ZMod p)) = 1 ∨
        orderOf (((a : ZMod n).val : ZMod p)) = 2 := by omega
    · let S : Finset ℕ := {d ∈ n.divisors | orderOf (((a : ZMod n).val : ZMod d)) = 1}
      have hsub : ({1, p} : Finset ℕ) ⊆ S := by
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (NeZero.ne n), orderOf_zmod_one _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mp hd ▸ hp_div,
            Finset.mem_singleton.mp hd ▸ h1⟩
      have hle : ∑ d ∈ ({1, p} : Finset ℕ), d.totient / 1 ≤ ∑ d ∈ S, d.totient / 1 :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_one, Nat.totient_one,
        ← count_fullCycleType_linearPerm a 1, hc1] at hle
      have hp_tot : 0 < p.totient := Nat.totient_pos.mpr hp.pos
      omega
    · exact hno2 (mem_fullCycleType_linearPerm_iff.mpr ⟨p, hp_div, h2⟩)

/-- For $n \neq 0$, an element $\sigma \in \mathrm{Aff}(\mathbb{Z}_n)$ is panmagic if and only if
its full cycle decomposition has exactly one $1$-cycle and no $2$-cycles. -/
theorem isPanmagicPerm_iff_fullCycleType_of_mem_affinePermSubgroup {n : ℕ} [NeZero n]
    {σ : Equiv.Perm (ZMod n)} (hσ : σ ∈ affinePermSubgroup n) :
    IsPanmagicPerm σ ↔ σ.fullCycleType.count 1 = 1 ∧ 2 ∉ σ.fullCycleType := by
  rcases mem_affinePermSubgroup_iff.mp hσ with ⟨a, b, rfl⟩
  exact isPanmagicPerm_affinePerm_iff_fullCycleType

/-- For $n \neq 0$, the linear permutation $\pi_a$ belongs to `multidihedralPermSubgroup n` if and
only if every cycle in its disjoint cycle decomposition is a fixed point or a transposition
(length at most $2$). -/
theorem linearPerm_mem_multidihedralPermSubgroup_iff_forall_mem_fullCycleType_le_two {n : ℕ}
    [NeZero n] {a : (ZMod n)ˣ} :
    linearPerm a ∈ multidihedralPermSubgroup n ↔ ∀ l ∈ (linearPerm a).fullCycleType, l ≤ 2 := by
  rw [linearPerm_mem_multidihedralPermSubgroup_iff, mem_unitSqrtOne_iff]
  refine ⟨fun ha l hl ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨d, hd_mem, rfl⟩ := mem_fullCycleType_linearPerm_iff.mp hl
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
    rw [orderOf_val_cast_eq_orderOf_unitsMap_of_dvd hd_dvd a]
    have hsq : (ZMod.unitsMap hd_dvd a) ^ 2 = 1 := by rw [← map_pow, ha, map_one]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)
  · have hn_div : n ∈ n.divisors := Nat.mem_divisors_self n (NeZero.ne n)
    have hle : orderOf a ≤ 2 := by
      have h := hall _ (mem_fullCycleType_linearPerm_iff.mpr ⟨n, hn_div, rfl⟩)
      rwa [ZMod.natCast_zmod_val, orderOf_units] at h
    have hpos : 0 < orderOf a := orderOf_pos a
    have hdvd : orderOf a ∣ 2 := by
      obtain h1 | h2 : orderOf a = 1 ∨ orderOf a = 2 := by omega
      · exact h1 ▸ one_dvd 2
      · exact h2 ▸ dvd_rfl
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd

/-- For $n \neq 0$, the cyclic shift $\kappa$ on `ZMod n` consists of a single cycle of full length
$n$. -/
theorem fullCycleType_shiftPerm (n : ℕ) [NeZero n] :
    (shiftPerm n).fullCycleType = {n} := by
  have hall : ∀ y : ZMod n, (shiftPerm n).SameCycle 0 y := fun y ↦ ⟨y.val, by simp⟩
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle (shiftPerm n) hall, ZMod.card]

/-- For $1 < n$, the dihedral shift `shiftPerm n` has no fixed points ($1$-cycles) in its full
cycle type. -/
theorem count_one_fullCycleType_shiftPerm {n : ℕ} [NeZero n] (hn : 1 < n) :
    (shiftPerm n).fullCycleType.count 1 = 0 := by
  rw [fullCycleType_shiftPerm]
  exact Multiset.count_eq_zero_of_notMem (by simp [ne_of_lt hn])

/-- Thompson's panmagic permutation $\psi = \pi_{-2, 3}$ on `ZMod 5` has full cycle type $\{1, 4\}$
(one fixed point and one $4$-cycle). -/
theorem fullCycleType_thompsonPerm : thompsonPerm.fullCycleType = {1, 4} := by
  rw [thompsonPerm_def, fullCycleType_affinePerm_of_isPanmagicPerm
    (thompsonPerm_def ▸ isPanmagicPerm_thompsonPerm), Nat.Prime.divisors Nat.prime_five,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]
  have h1 : orderOf ((((-ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) : ZMod 5).val : ZMod 1)) =
      1 := orderOf_zmod_one _
  have h5 : orderOf ((((-ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) : ZMod 5).val : ZMod 5)) =
      4 := by
    rw [orderOf_eq_iff (by decide : 0 < 4)]
    refine ⟨by decide, fun m hm_lt hm_pos ↦ ?_⟩
    interval_cases m <;> decide
  rw [h1, h5]
  decide

end Papers.arxiv_2606_23735
