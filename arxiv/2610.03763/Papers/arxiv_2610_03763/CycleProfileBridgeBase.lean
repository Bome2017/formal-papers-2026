module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.CycleProfile

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Initial Permutations, Orbit Chains, and Cut Moves

This module builds the fixed-initial permutation family `P_d` (`fixedInitPerm`) and its cycle
profile `fixedInitProfile`, establishes the conjugation bridge to `cutClosure`
(`transPerm_mul_cutClosure_mul_inv`, `fixedInitProfile_eq_cutProfile`), associates closed 1-chains
`orbitChain` to closed components disjoint from `0`, defines the common primitive cycle class
`fixedInitClass`, and proves the cut-move lemma (`cut_move`, `sameCycle_succ_of_profile_succ`,
`sameCycle_pred_of_profile_pred`).

## Main declarations

* `Papers.arxiv_2610_03763.fixedInitMap`, `Papers.arxiv_2610_03763.fixedInitPerm`,
  `Papers.arxiv_2610_03763.fixedInitProfile`,
  `Papers.arxiv_2610_03763.transPerm_mul_cutClosure_mul_inv`,
  `Papers.arxiv_2610_03763.fixedInitProfile_eq_cutProfile`:
  partial maps `P_d` holding the initial vertex fixed at `0`, permutation closures, closed
  component counts `j(d)`, and conjugation to `cutClosure`.
* `Papers.arxiv_2610_03763.orbitChain`, `Papers.arxiv_2610_03763.isClosedOneChain_orbitChain`,
  `Papers.arxiv_2610_03763.vecLen_chainDisp_orbitChain`,
  `Papers.arxiv_2610_03763.exists_primitive_smul_orbitChain`,
  `Papers.arxiv_2610_03763.torusIntersection_orbitChain_eq_zero`,
  `Papers.arxiv_2610_03763.eq_primitive_of_orbitChain`:
  closed 1-chains of orbits disjoint from `0`, primitive ray factorization, and zero intersection
  for distinct closed orbits of a single `P_d`.
* `Papers.arxiv_2610_03763.fixedInitClass`, `Papers.arxiv_2610_03763.fixedInitClass_spec`,
  `Papers.arxiv_2610_03763.fixedInitClass_zero`, `Papers.arxiv_2610_03763.fixedInitClass_pred`:
  common primitive cycle class of closed components and its axis boundary values.
* `Papers.arxiv_2610_03763.cut_move`,
  `Papers.arxiv_2610_03763.sameCycle_succ_of_profile_succ`,
  `Papers.arxiv_2610_03763.sameCycle_pred_of_profile_pred`:
  cut-move dichotomy and survival of closed orbits across unit profile steps.
* `Papers.arxiv_2610_03763.gcd_add_gcd_lt_of_ne`,
  `Papers.arxiv_2610_03763.closed_orbit_card_bound`,
  `Papers.arxiv_2610_03763.cutZero`,
  `Papers.arxiv_2610_03763.cutZero_length`,
  `Papers.arxiv_2610_03763.cutZero_strictMono`,
  `Papers.arxiv_2610_03763.cutProfile_neg_sub_one`,
  `Papers.arxiv_2610_03763.cutProfile_zero_eq`:
  divisor sum bound, closed-component cardinality and ray-multiplicity bounds, normalized zero
  recurrences, inversion symmetry, and `D = 0` profile formula.

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{eq:Pd}`: `fixedInitMap`, `fixedInitPerm`, `fixedInitProfile`,
  `transPerm_mul_cutClosure_mul_inv`, `fixedInitProfile_eq_cutProfile`.
* `\label{lem:cut-move}`: `fixedInitPerm_succ_eq_mul_swap`, `orbitChain`,
  `eq_primitive_of_orbitChain`, `cut_move`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_03763

/-! ### Section 1: Holding the Initial Vertex Fixed -/

section FixedInit

/-- The partial map `P_d` on `ZMod q` holding the initial vertex fixed at `0`: at `v = i - D`
(`i = v + D`), it sends `v ↦ i + 1` for `i.val < d`, is undefined (`none`) at `i.val = d`, and
sends `v ↦ i` for `d < i.val`. -/
def fixedInitMap (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) (v : ZMod q) : Option (ZMod q) :=
  let i := v + D
  let iv : ℕ := (ZMod.finEquiv q).symm i
  if iv < d then some (i + 1)
  else if iv = d then none
  else some i

/-- Definitional unfolding of `fixedInitMap`. -/
lemma fixedInitMap_def (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) (v : ZMod q) :
    fixedInitMap q D d v =
      (if (v + D).val < d then some (v + D + 1)
      else if (v + D).val = d then none
      else some (v + D)) := by
  rcases q with _ | q
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private lemma val_add_one_of_lt_q {q : ℕ} [NeZero q] {z : ZMod q} (hz : z.val + 1 < q) :
    (z + 1).val = z.val + 1 := by
  have hcast : ((z.val + 1 : ℕ) : ZMod q) = z + 1 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [← hcast, ZMod.val_natCast_of_lt hz]

private lemma val_sub_one_of_ne_zero_zmod {q : ℕ} [NeZero q] {z : ZMod q} (hz : z ≠ 0) :
    (z - 1).val = z.val - 1 := by
  have hzpos : 1 ≤ z.val := Nat.pos_of_ne_zero fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
  have hlt : z.val - 1 < q := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt z)
  have hcast : ((z.val - 1 : ℕ) : ZMod q) = z - 1 := by
    rw [Nat.cast_sub hzpos, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma option_get_of_eq_some {α : Type*} {o : Option α} (ho : o.isSome) {w : α}
    (hw : o = some w) : o.get ho = w := by
  subst hw; rfl

/-- `fixedInitMap q D d v` is `some` whenever `(v + D).val ≠ d`. -/
lemma fixedInitMap_isSome {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} {v : ZMod q}
    (hv : (v + D).val ≠ d) : (fixedInitMap q D d v).isSome := by
  rw [fixedInitMap_def]
  split_ifs <;> simp_all

lemma fixedInitPerm_toFun_eq {q : ℕ} [NeZero q] (D : ZMod q) (d : ℕ) (v : ZMod q) :
    (if h : (v + D).val = d then (0 : ZMod q)
    else (fixedInitMap q D d v).get (fixedInitMap_isSome h)) =
      if (v + D).val < d then v + D + 1
      else if (v + D).val = d then 0
      else v + D := by
  by_cases heq : (v + D).val = d
  · rw [dite_eq_left heq, ite_eq_right (by omega), ite_eq_left heq]
  · rw [dite_eq_right heq]
    by_cases hlt : (v + D).val < d
    · have hopt : fixedInitMap q D d v = some (v + D + 1) := by
        rw [fixedInitMap_def, ite_eq_left hlt]
      rw [option_get_of_eq_some _ hopt, ite_eq_left hlt]
    · have hopt : fixedInitMap q D d v = some (v + D) := by
        rw [fixedInitMap_def, ite_eq_right hlt, ite_eq_right heq]
      rw [option_get_of_eq_some _ hopt, ite_eq_right hlt, ite_eq_right heq]

lemma fixedInitPerm_left_inv {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    (v : ZMod q) :
    (fun w : ZMod q ↦
      if w = 0 then (d : ZMod q) - D
      else if w.val ≤ d then w - 1 - D
      else w - D)
      (if h : (v + D).val = d then 0
      else (fixedInitMap q D d v).get (fixedInitMap_isSome h)) = v := by
  rw [fixedInitPerm_toFun_eq]
  split_ifs with hlt heq
  · dsimp only
    have hval1 : (v + D + 1).val = (v + D).val + 1 := val_add_one_of_lt_q (by omega)
    have hne0 : v + D + 1 ≠ 0 := fun h0 ↦ by
      have hv0 : (v + D + 1).val = 0 := (ZMod.val_eq_zero _).mpr h0
      omega
    rw [ite_eq_right hne0, ite_eq_left (by rw [hval1]; omega)]; ring
  · dsimp only
    have hcast : ((d : ℕ) : ZMod q) = v + D := by
      rw [← heq, ZMod.natCast_zmod_val]
    rw [ite_eq_left rfl, hcast]; ring
  · dsimp only
    have hne0 : v + D ≠ 0 := fun h0 ↦ by
      have hv0 : (v + D).val = 0 := (ZMod.val_eq_zero _).mpr h0
      omega
    rw [ite_eq_right hne0, ite_eq_right (by omega : ¬ (v + D).val ≤ d)]; ring

lemma fixedInitPerm_right_inv {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    (w : ZMod q) :
    (fun v : ZMod q ↦
      if h : (v + D).val = d then 0
      else (fixedInitMap q D d v).get (fixedInitMap_isSome h))
      (if w = 0 then (d : ZMod q) - D
      else if w.val ≤ d then w - 1 - D
      else w - D) = w := by
  dsimp only
  rw [fixedInitPerm_toFun_eq]
  by_cases hw0 : w = 0
  · subst hw0
    simp only [↓reduceIte, sub_add_cancel, ZMod.val_natCast_of_lt hd, lt_self_iff_false]
  · by_cases hwd : w.val ≤ d
    · have hvalw : 1 ≤ w.val := Nat.pos_of_ne_zero fun h ↦ hw0 ((ZMod.val_eq_zero w).mp h)
      have hval1 : (w - 1).val = w.val - 1 := val_sub_one_of_ne_zero_zmod hw0
      rw [ite_eq_right hw0, ite_eq_left hwd, show w - 1 - D + D = w - 1 by ring, hval1,
        ite_eq_left (by omega : w.val - 1 < d)]
      ring
    · rw [ite_eq_right hw0, ite_eq_right hwd, show w - D + D = w by ring,
        ite_eq_right (by omega : ¬ w.val < d), ite_eq_right (by omega : w.val ≠ d)]

/-- The permutation closure `P_d` on `ZMod q` (for `d < q`) closing the open component of
`fixedInitMap q D d` by mapping `d - D ↦ 0` and elsewhere taking `Option.get` of
`fixedInitMap q D d` (and `1` when `q ≤ d`). -/
def fixedInitPerm (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) : Equiv.Perm (ZMod q) :=
  if hd : d < q then
    { toFun := fun v ↦
        if h : (v + D).val = d then 0
        else (fixedInitMap q D d v).get (fixedInitMap_isSome h)
      invFun := fun w ↦
        if w = 0 then (d : ZMod q) - D
        else if w.val ≤ d then w - 1 - D
        else w - D
      left_inv := fixedInitPerm_left_inv hd
      right_inv := fixedInitPerm_right_inv hd }
  else 1

/-- Definitional unfolding of `fixedInitPerm` when `d < q`. -/
lemma fixedInitPerm_apply_of_lt {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    (v : ZMod q) :
    fixedInitPerm q D d v =
      if (v + D).val < d then v + D + 1
      else if (v + D).val = d then 0
      else v + D := by
  change (if hd' : d < q then _ else (1 : Equiv.Perm (ZMod q))) v = _
  rw [dite_eq_left hd]
  exact fixedInitPerm_toFun_eq D d v

/-- Evaluation of `fixedInitPerm q D d` at `v = d - D` for `d < q`. -/
theorem fixedInitPerm_sub {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd : d < q) :
    fixedInitPerm q D d ((d : ZMod q) - D) = 0 := by
  rw [fixedInitPerm_apply_of_lt hd]
  simp [ZMod.val_natCast_of_lt hd]

/-- Evaluation of `fixedInitPerm q D d` when `(v + D).val < d`. -/
theorem fixedInitPerm_of_val_lt {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    {v : ZMod q} (hlt : (v + D).val < d) :
    fixedInitPerm q D d v = v + D + 1 := by
  rw [fixedInitPerm_apply_of_lt hd, ite_eq_left hlt]

/-- Evaluation of `fixedInitPerm q D d` when `d < (v + D).val`. -/
theorem fixedInitPerm_of_lt_val {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    {v : ZMod q} (hgt : d < (v + D).val) :
    fixedInitPerm q D d v = v + D := by
  rw [fixedInitPerm_apply_of_lt hd, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The cycle profile `j(d) = cyc(P_d) - 1` counting closed components of `fixedInitPerm q D d`. -/
noncomputable def fixedInitProfile (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) : ℕ :=
  TauCeti.orbitCount (fixedInitPerm q D d) - 1

/-- Definitional unfolding of `fixedInitProfile`. -/
lemma fixedInitProfile_def (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) :
    fixedInitProfile q D d = TauCeti.orbitCount (fixedInitPerm q D d) - 1 := rfl

/-- Conjugation identity: for `1 ≤ s ≤ q` and `d = q - s`, translation by `d - D` conjugates
`cutClosure q D s` to `fixedInitPerm q D d`. -/
theorem transPerm_mul_cutClosure_mul_inv {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    transPerm q ((q - s : ℕ) - D) * cutClosure q D s * (transPerm q ((q - s : ℕ) - D))⁻¹ =
      fixedInitPerm q D (q - s) := by
  set d := q - s
  have hd : d < q := by omega
  ext v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, transPerm_symm_apply, transPerm_apply,
    fixedInitPerm_apply_of_lt hd]
  set z : ZMod q := v - (d - D)
  have hzd : z + (d : ZMod q) = v + D := by simp only [z]; ring
  have hds : (d : ZMod q) + (s : ZMod q) = 0 := by
    rw [← Nat.cast_add, show d + s = q by omega, ZMod.natCast_self]
  by_cases hz0 : z = 0
  · have hv : v + D = (d : ZMod q) := by rw [← hzd, hz0, zero_add]
    have hval : (v + D).val = d := by rw [hv, ZMod.val_natCast_of_lt hd]
    rw [hz0, cutClosure_zero D hs1 hsq, ite_eq_right (by omega), ite_eq_left hval]
    calc
      D + (s : ZMod q) + ((d : ZMod q) - D)
          = ((d : ZMod q) + (s : ZMod q)) := by ring
      _ = 0 := hds
  · have hzd_val : (z + (d : ZMod q)).val = (z.val + d) % q := by
      nth_rw 1 [← ZMod.natCast_zmod_val z]
      rw [← Nat.cast_add, ZMod.val_natCast]
    have hz_lt : z.val < q := ZMod.val_lt z
    have hz_pos : 1 ≤ z.val := Nat.pos_of_ne_zero fun h ↦ hz0 ((ZMod.val_eq_zero z).mp h)
    have hmap := cutMap_eq_some_cutClosure D hs1 hsq hz0
    by_cases hlt : z.val < s
    · have hsum_lt : z.val + d < q := by omega
      have hval_gt : d < (v + D).val := by
        rw [← hzd, hzd_val, Nat.mod_eq_of_lt hsum_lt]; omega
      rw [cutMap_of_ne_zero_of_val_lt hz0 hlt] at hmap
      have hcut : cutClosure q D s z = z + D := Option.some.inj hmap.symm
      rw [hcut, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [z]; ring
    · have hle : s ≤ z.val := Nat.not_lt.mp hlt
      have hsum_ge : q ≤ z.val + d := by omega
      have hsum_sub : z.val + d - q < d := by omega
      have hmod : (z.val + d) % q = z.val + d - q := by
        conv_lhs => rw [← Nat.sub_add_cancel hsum_ge, add_comm _ q, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      have hval_lt : (v + D).val < d := by
        rw [← hzd, hzd_val, hmod]; exact hsum_sub
      rw [cutMap_of_ne_zero_of_le_val hz0 hle] at hmap
      have hcut : cutClosure q D s z = z + D + 1 := Option.some.inj hmap.symm
      rw [hcut, ite_eq_left hval_lt]
      simp only [z]; ring

/-- Orbit count equality between `fixedInitPerm q D (q - s)` and `cutClosure q D s`. -/
theorem orbitCount_fixedInitPerm_eq_cutClosure {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    TauCeti.orbitCount (fixedInitPerm q D (q - s)) = TauCeti.orbitCount (cutClosure q D s) := by
  rw [← transPerm_mul_cutClosure_mul_inv D hs1 hsq, TauCeti.orbitCount_conj]

/-- Cycle profile bridge: `fixedInitProfile q D (q - s) = cutProfile q D s` for `1 ≤ s ≤ q`. -/
theorem fixedInitProfile_eq_cutProfile {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    fixedInitProfile q D (q - s) = cutProfile q D s := by
  rw [fixedInitProfile_def, cutProfile_def, orbitCount_fixedInitPerm_eq_cutClosure D hs1 hsq]

/-- Reversed profile bridge: `fixedInitProfile q D d = cutProfile q D (q - d)` for `d < q`. -/
theorem fixedInitProfile_eq_cutProfile_sub {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd : d < q) :
    fixedInitProfile q D d = cutProfile q D (q - d) := by
  have hs1 : 1 ≤ q - d := by omega
  have hsq : q - d ≤ q := Nat.sub_le q d
  have h := fixedInitProfile_eq_cutProfile D hs1 hsq
  rwa [show q - (q - d) = d by omega] at h

/-- At `d = 0`, `fixedInitPerm q D 0 = transPerm q D`. -/
theorem fixedInitPerm_zero (q : ℕ) [NeZero q] (D : ZMod q) :
    fixedInitPerm q D 0 = transPerm q D := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  ext v
  rw [fixedInitPerm_apply_of_lt hq, transPerm_apply]
  split_ifs with hlt heq
  · omega
  · exact ((ZMod.val_eq_zero (v + D)).mp heq).symm
  · rfl

/-- At `d = 0`, `fixedInitProfile q D 0 = Nat.gcd q D.val - 1`. -/
theorem fixedInitProfile_zero (q : ℕ) [NeZero q] (D : ZMod q) :
    fixedInitProfile q D 0 = Nat.gcd q D.val - 1 := by
  rw [fixedInitProfile_def, fixedInitPerm_zero, orbitCount_transPerm]

/-- At `d = q - 1`, `fixedInitPerm q D (q - 1) = transPerm q (D + 1)`. -/
theorem fixedInitPerm_pred (q : ℕ) [NeZero q] (D : ZMod q) :
    fixedInitPerm q D (q - 1) = transPerm q (D + 1) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  ext v
  rw [fixedInitPerm_apply_of_lt (by omega : q - 1 < q), transPerm_apply]
  have hltq : (v + D).val < q := ZMod.val_lt (v + D)
  split_ifs with hlt heq
  · ring
  · have hvD : v + D = ((q - 1 : ℕ) : ZMod q) := by
      rw [← heq, ZMod.natCast_zmod_val]
    have hsum : v + (D + 1) = ((q : ℕ) : ZMod q) := by
      calc
        v + (D + 1) = (v + D) + 1 := by ring
        _ = ((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q) := by rw [hvD, Nat.cast_one]
        _ = ((q : ℕ) : ZMod q) := by rw [← Nat.cast_add, Nat.sub_add_cancel hq]
    rw [hsum, ZMod.natCast_self]
  · omega

/-- At `d = q - 1`, `fixedInitProfile q D (q - 1) = Nat.gcd q (D + 1).val - 1`. -/
theorem fixedInitProfile_pred (q : ℕ) [NeZero q] (D : ZMod q) :
    fixedInitProfile q D (q - 1) = Nat.gcd q (D + 1).val - 1 := by
  rw [fixedInitProfile_def, fixedInitPerm_pred, orbitCount_transPerm]

end FixedInit

/-! ### Section 2: Closed-Cycle 1-Chains and the Cut-Move Lemma -/

section CutMoveAndOrbitChain

/-- Stepping `d ↦ d + 1` multiplies `fixedInitPerm q D d` on the right by the transposition
`Equiv.swap ((d : ZMod q) - D) ((d + 1 : ZMod q) - D)`. -/
theorem fixedInitPerm_succ_eq_mul_swap {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ}
    (hd : d + 1 < q) :
    fixedInitPerm q D (d + 1) =
      fixedInitPerm q D d * Equiv.swap ((d : ZMod q) - D) ((d + 1 : ZMod q) - D) := by
  ext v
  set a : ZMod q := (d : ZMod q) - D
  set b : ZMod q := (d + 1 : ZMod q) - D
  have hda : (a + D).val = d := by
    simp only [a, sub_add_cancel, ZMod.val_natCast_of_lt (by omega : d < q)]
  have hdb : (b + D).val = d + 1 := by
    have hcast : b + D = ((d + 1 : ℕ) : ZMod q) := by
      simp only [b, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast, ZMod.val_natCast_of_lt hd]
  rw [Equiv.Perm.mul_apply]
  by_cases hva : v = a
  · subst hva
    rw [Equiv.swap_apply_left, fixedInitPerm_of_val_lt hd (by rw [hda]; omega),
      fixedInitPerm_of_lt_val (by omega) (by rw [hdb]; omega)]
    simp only [a, b, sub_add_cancel]
  · by_cases hvb : v = b
    · subst hvb
      rw [Equiv.swap_apply_right, fixedInitPerm_apply_of_lt hd, fixedInitPerm_sub D (by omega)]
      simp only [hdb, lt_self_iff_false, ↓reduceIte]
    · rw [Equiv.swap_apply_of_ne_of_ne hva hvb, fixedInitPerm_apply_of_lt hd,
        fixedInitPerm_apply_of_lt (by omega)]
      have hne_d : (v + D).val ≠ d := fun h ↦ hva (by
        have hc : v + D = (d : ZMod q) := by rw [← h, ZMod.natCast_zmod_val]
        simp only [a, ← hc]; ring)
      have hne_d1 : (v + D).val ≠ d + 1 := fun h ↦ hvb (by
        have hc : v + D = ((d + 1 : ℕ) : ZMod q) := by rw [← h, ZMod.natCast_zmod_val]
        have hc' : v + D = (d : ZMod q) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hc
        calc
          v = (v + D) - D := by ring
          _ = b := by rw [hc'])
      split_ifs <;> first | rfl | omega

private lemma mem_periodicPts_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    x ∈ Function.periodicPts σ :=
  ⟨orderOf σ, orderOf_pos σ, by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩

private lemma ne_of_lt_minimalPeriod {α : Type*} {σ : Equiv.Perm α} {x : α}
    {j : ℕ} (hj1 : 1 ≤ j) (hjlt : j < Function.minimalPeriod σ x) : (σ ^ j) x ≠ x := fun hEq ↦
  absurd (Nat.le_of_dvd hj1 (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
    (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hEq)))
    (Nat.not_le_of_lt hjlt)

private lemma sameCycle_mul_swap_not_mem_bridge {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hnab : ¬ σ.SameCycle a b) :
    (∀ {x : α}, ¬ (σ.SameCycle x a ∨ σ.SameCycle x b) → ∀ k : ℤ,
      ((σ * Equiv.swap a b) ^ k) x = (σ ^ k) x ∧
        ¬ (σ.SameCycle ((σ ^ k) x) a ∨ σ.SameCycle ((σ ^ k) x) b)) ∧
    ((σ * Equiv.swap a b).SameCycle a b ∧
      ∀ {x : α}, (σ.SameCycle x a ∨ σ.SameCycle x b) → (σ * Equiv.swap a b).SameCycle x b) := by
  let τ := σ * Equiv.swap a b
  let P : α → Prop := fun x ↦ σ.SameCycle x a ∨ σ.SameCycle x b
  have hinv : ∀ {x : α}, ¬ P x → τ x = σ x ∧ τ⁻¹ x = σ⁻¹ x ∧ ¬ P (σ x) ∧ ¬ P (σ⁻¹ x) := by
    intro x hx
    have hxa : x ≠ a := fun h ↦ hx (.inl (h ▸ .refl σ x))
    have hxb : x ≠ b := fun h ↦ hx (.inr (h ▸ .refl σ x))
    have hs : ¬ P (σ x) := fun h ↦ hx (h.imp (Equiv.Perm.SameCycle.trans ⟨1, rfl⟩)
      (Equiv.Perm.SameCycle.trans ⟨1, rfl⟩))
    have hsi : ¬ P (σ⁻¹ x) := fun h ↦ hx (h.imp (Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩)
      (Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩))
    refine ⟨by simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb], ?_, hs, hsi⟩
    rw [show τ⁻¹ = Equiv.swap a b * σ⁻¹ by simp [τ, mul_inv_rev], Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hsi (.inl (by rw [h])))
        (fun h ↦ hsi (.inr (by rw [h])))]
  have hzpow : ∀ {x : α}, ¬ P x → ∀ k : ℤ, (τ ^ k) x = (σ ^ k) x ∧ ¬ P ((σ ^ k) x) := by
    intro x hx k
    induction k using Int.induction_on with
    | zero => simpa using hx
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]
      exact ⟨(hinv ih.2).1, (hinv ih.2).2.2.1⟩
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]
      exact ⟨(hinv ih.2).2.1, (hinv ih.2).2.2.2⟩
  have hmerge_side : ∀ (u v : α), ¬ σ.SameCycle u v →
      (∀ x, σ.SameCycle x u → (σ * Equiv.swap u v).SameCycle x v) ∧
      (σ * Equiv.swap u v).SameCycle u v := by
    intro u v huv
    let τ' := σ * Equiv.swap u v
    set m := Function.minimalPeriod σ u
    have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ u)
    have hwalk : ∀ i : ℕ, 1 ≤ i → i ≤ m → (τ' ^ i) v = (σ ^ i) u := by
      intro i hi1 him
      induction i with
      | zero => omega
      | succ j ih =>
        by_cases hj0 : j = 0
        · subst hj0; simp [τ']
        · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih hj1 (by omega)]
          change τ' ((σ ^ j) u) = σ ((σ ^ j) u)
          simp [τ', Equiv.swap_apply_of_ne_of_ne
            (ne_of_lt_minimalPeriod (σ := σ) (x := u) hj1 (by omega))
            (fun hEq ↦ huv ⟨(j : ℤ), by simpa using hEq⟩)]
    have hba : τ'.SameCycle v u := ⟨(m : ℤ), by
      rw [zpow_natCast, hwalk m hmpos le_rfl, Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod⟩
    refine ⟨fun x hx ↦ ?_, hba.symm⟩
    obtain ⟨n, hn⟩ := hx.symm.exists_nat_pow_eq
    have hr : (σ ^ (n % m)) u = x := by
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := (σ : α → α)) (x := u) (n := n)
      rwa [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, hn] at hmod
    by_cases hr0 : n % m = 0
    · rw [hr0, pow_zero, Equiv.Perm.one_apply] at hr; exact hr ▸ hba.symm
    · refine ⟨-((n % m : ℕ) : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast, ← hr, ← hwalk (n % m) (Nat.pos_of_ne_zero hr0)
        (Nat.mod_lt _ hmpos).le]
      change ((τ' ^ (n % m))⁻¹) ((τ' ^ (n % m)) v) = v; simp
  have h1 := hmerge_side a b hnab
  have h2 := hmerge_side b a (fun h ↦ hnab h.symm)
  refine ⟨hzpow, h1.2, fun {x} hx ↦ hx.elim (h1.1 x) fun hxb ↦ ?_⟩
  rw [Equiv.swap_comm] at h2; exact (h2.1 x hxb).trans h1.2

private lemma sameCycle_mul_swap_iff_and_orbitCount_bridge {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hnab : ¬ σ.SameCycle a b) :
    (∀ u v : α, (σ * Equiv.swap a b).SameCycle u v ↔ σ.SameCycle u v ∨
      ((σ.SameCycle u a ∨ σ.SameCycle u b) ∧ (σ.SameCycle v a ∨ σ.SameCycle v b))) ∧
    TauCeti.orbitCount (σ * Equiv.swap a b) + 1 = TauCeti.orbitCount σ := by
  have haux := sameCycle_mul_swap_not_mem_bridge hnab
  have hiff : ∀ u v : α, (σ * Equiv.swap a b).SameCycle u v ↔ σ.SameCycle u v ∨
      ((σ.SameCycle u a ∨ σ.SameCycle u b) ∧ (σ.SameCycle v a ∨ σ.SameCycle v b)) := by
    intro u v
    constructor
    · rintro ⟨k, hk⟩
      by_cases hu : σ.SameCycle u a ∨ σ.SameCycle u b
      · right; refine ⟨hu, ?_⟩
        by_contra hv
        have hback := (haux.1 hv (-k)).2
        have hinv : ((σ * Equiv.swap a b) ^ (-k)) v = u := by
          rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        rw [(haux.1 hv (-k)).1.symm, hinv] at hback; exact hback hu
      · left; exact ⟨k, by rw [← (haux.1 hu k).1, hk]⟩
    · rintro (huv | ⟨hu, hv⟩)
      · by_cases hu : σ.SameCycle u a ∨ σ.SameCycle u b
        · exact (haux.2.2 hu).trans (haux.2.2 (hu.imp huv.symm.trans huv.symm.trans)).symm
        · obtain ⟨k, rfl⟩ := huv; exact ⟨k, (haux.1 hu k).1⟩
      · exact (haux.2.2 hu).trans (haux.2.2 hv).symm
  exact ⟨hiff, TauCeti.orbitCount_add_one_of_merge (fun h ↦ (hiff _ _).mpr (.inl h))
    (fun h ↦ (hiff _ _).mp h) haux.2.1 hnab⟩

private lemma not_sameCycle_mul_swap_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hne : a ≠ b) (hab : σ.SameCycle a b) :
    ¬ (σ * Equiv.swap a b).SameCycle a b := by
  classical
  let τ := σ * Equiv.swap a b
  have hex : ∃ n : ℕ, (σ ^ n) b = a := hab.symm.exists_nat_pow_eq
  set m := Nat.find hex
  have hm_eq : (σ ^ m) b = a := Nat.find_spec hex
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦
    hne (by rw [h0, pow_zero, Equiv.Perm.one_apply] at hm_eq; exact hm_eq.symm)
  set p := Function.minimalPeriod σ b
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ b)
  have hm_lt_p : m < p := by
    by_contra! hp_le
    have hp_b : (σ ^ p) b = b := Function.iterate_minimalPeriod
    have hsub : (σ ^ (m - p)) b = a := by
      rw [← Nat.sub_add_cancel hp_le, pow_add, Equiv.Perm.mul_apply, hp_b] at hm_eq
      exact hm_eq
    exact absurd hsub (Nat.find_min hex (by omega))
  have hwalk : ∀ j : ℕ, 1 ≤ j → j ≤ m → (τ ^ j) a = (σ ^ j) b := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [τ]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih hk1 (by omega)]
        change τ ((σ ^ k) b) = σ ((σ ^ k) b)
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Nat.find_min hex (by omega))
          (ne_of_lt_minimalPeriod (σ := σ) (x := b) hk1 (by omega))]
  have hloop : (τ ^ m) a = a := by rw [hwalk m hm1 le_rfl, hm_eq]
  intro hτ
  obtain ⟨k, hk⟩ := hτ.exists_nat_pow_eq
  have hpow_mul : ∀ t : ℕ, (τ ^ (m * t)) a = a := fun t ↦ by
    induction t with
    | zero => simp
    | succ t iht => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hloop, iht]
  have hmod : (τ ^ (k % m)) a = b := by
    rw [(Nat.div_add_mod k m).symm, add_comm, pow_add, Equiv.Perm.mul_apply, hpow_mul (k / m)] at hk
    exact hk
  rcases Nat.eq_zero_or_pos (k % m) with hj0 | hj1
  · rw [hj0, pow_zero, Equiv.Perm.one_apply] at hmod; exact hne hmod
  · rw [hwalk (k % m) hj1 (Nat.mod_lt k hm1).le] at hmod
    exact ne_of_lt_minimalPeriod hj1 ((Nat.mod_lt k hm1).trans hm_lt_p) hmod

private lemma sameCycle_mul_swap_a_b_iff {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (hne : a ≠ b) :
    (σ * Equiv.swap a b).SameCycle a b ↔ ¬ σ.SameCycle a b :=
  ⟨fun hτ hσ ↦ not_sameCycle_mul_swap_of_sameCycle hne hσ hτ,
    fun hσ ↦ (sameCycle_mul_swap_not_mem_bridge hσ).2.1⟩

/-- The 0/1 closed 1-chain `(f, g)` associated to the orbit of `z` in `fixedInitPerm q D d`:
`f u = 1` iff `SameCycle z u ∧ d < (u + D).val` (horizontal `+D` step), and `g u = 1` iff
`SameCycle z u ∧ (u + D).val < d` (vertical `+(D + 1)` step). -/
noncomputable def orbitChain (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) (z : ZMod q) :
    (ZMod q → ℤ) × (ZMod q → ℤ) := by
  classical
  exact (fun u ↦ if (fixedInitPerm q D d).SameCycle z u ∧ d < (u + D).val then 1 else 0,
    fun u ↦ if (fixedInitPerm q D d).SameCycle z u ∧ (u + D).val < d then 1 else 0)

/-- Definitional unfolding of `orbitChain`. -/
lemma orbitChain_def (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) (z : ZMod q) :
    orbitChain q D d z = by
      classical
      exact (fun u ↦ if (fixedInitPerm q D d).SameCycle z u ∧ d < (u + D).val then 1 else 0,
        fun u ↦ if (fixedInitPerm q D d).SameCycle z u ∧ (u + D).val < d then 1 else 0) :=
  rfl

/-- Evaluation of the horizontal component of `orbitChain`. -/
theorem orbitChain_fst_apply (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) (z u : ZMod q) :
    (orbitChain q D d z).1 u =
      by classical exact if (fixedInitPerm q D d).SameCycle z u ∧ d < (u + D).val then 1 else 0 :=
  rfl

/-- Evaluation of the vertical component of `orbitChain`. -/
theorem orbitChain_snd_apply (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) (z u : ZMod q) :
    (orbitChain q D d z).2 u =
      by classical exact if (fixedInitPerm q D d).SameCycle z u ∧ (u + D).val < d then 1 else 0 :=
  rfl

/-- Both components of `orbitChain` are nonnegative everywhere. -/
theorem orbitChain_nonneg (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) (z u : ZMod q) :
    0 ≤ (orbitChain q D d z).1 u ∧ 0 ≤ (orbitChain q D d z).2 u := by
  classical
  rw [orbitChain_fst_apply, orbitChain_snd_apply]
  constructor <;> split_ifs <;> omega

private lemma orbitChain_not_mem_sub {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    {z : ZMod q} (hz : ¬ (fixedInitPerm q D d).SameCycle 0 z) {u : ZMod q}
    (hu : (fixedInitPerm q D d).SameCycle z u) :
    u ≠ 0 ∧ u ≠ (d : ZMod q) - D ∧ (u + D).val ≠ d := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hz hu.symm
  have hud : u ≠ (d : ZMod q) - D := by
    rintro rfl
    apply hz
    have hstep : (fixedInitPerm q D d).SameCycle ((d : ZMod q) - D) 0 :=
      ⟨1, by simpa using fixedInitPerm_sub D hd⟩
    exact (hu.trans hstep).symm
  have hval : (u + D).val ≠ d := fun h ↦ hud (by
    have hcast : u + D = (d : ZMod q) := by rw [← h, ZMod.natCast_zmod_val]
    simp [← hcast])
  exact ⟨hu0, hud, hval⟩

/-- For any `d < q` and any `z` outside the `0`-cycle of `fixedInitPerm q D d`, `orbitChain` is a
closed 1-chain for steps `D, D + 1`. -/
theorem isClosedOneChain_orbitChain {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    {z : ZMod q} (hz : ¬ (fixedInitPerm q D d).SameCycle 0 z) :
    IsClosedOneChain q D (orbitChain q D d z).1 (orbitChain q D d z).2 := by
  classical
  rw [isClosedOneChain_def]
  intro u
  set P := fixedInitPerm q D d
  set f := (orbitChain q D d z).1
  set g := (orbitChain q D d z).2
  have hlhs_same : P.SameCycle z u → f u + g u = 1 := fun hzu ↦ by
    have ⟨_, _, hne⟩ := orbitChain_not_mem_sub hd hz hzu
    simp only [f, g, orbitChain_fst_apply, orbitChain_snd_apply]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right (by omega), ite_eq_left ⟨hzu, hlt⟩]; ring
    · rw [ite_eq_left ⟨hzu, hgt⟩, ite_eq_right (by omega)]; ring
  have hlhs_not : ¬ P.SameCycle z u → f u + g u = 0 := fun hnz ↦ by
    simp only [f, g, orbitChain_fst_apply, orbitChain_snd_apply]
    rw [ite_eq_right (fun h ↦ hnz h.1), ite_eq_right (fun h ↦ hnz h.1)]; ring
  by_cases hu0 : u = 0
  · subst hu0
    have hnz : ¬ P.SameCycle z 0 := fun h ↦ hz h.symm
    rw [hlhs_not hnz]
    have hf0 : f (0 - D) = 0 := by
      change (orbitChain q D d z).1 (0 - D) = 0
      rw [orbitChain_fst_apply, sub_add_cancel, ZMod.val_zero]
      exact ite_eq_right (fun h ↦ by omega)
    have hg0 : g (0 - D - 1) = 0 := by
      change (orbitChain q D d z).2 (0 - D - 1) = 0
      rw [orbitChain_snd_apply]
      by_cases hcond : P.SameCycle z (0 - D - 1) ∧ (0 - D - 1 + D).val < d
      · have hP : P (0 - D - 1) = 0 := by
          rw [fixedInitPerm_of_val_lt hd hcond.2]; ring
        have h0 : P.SameCycle (0 - D - 1) 0 := ⟨1, by simpa using hP⟩
        exact False.elim (hz (hcond.1.trans h0).symm)
      · exact ite_eq_right hcond
    rw [hf0, hg0, add_zero]
  · have hu_pos : 1 ≤ u.val := Nat.pos_of_ne_zero fun h ↦ hu0 ((ZMod.val_eq_zero u).mp h)
    have hu1_val : (u - 1).val = u.val - 1 := val_sub_one_of_ne_zero_zmod hu0
    have hv1_eq : (u - D + D).val = u.val := by rw [sub_add_cancel]
    have hv2_eq : (u - D - 1 + D).val = u.val - 1 := by
      rw [show u - D - 1 + D = u - 1 by ring, hu1_val]
    by_cases hdu : d < u.val
    · have hP1 : P (u - D) = u := by
        rw [fixedInitPerm_of_lt_val hd (by rw [hv1_eq]; exact hdu)]; ring
      have hsc1 : P.SameCycle z (u - D) ↔ P.SameCycle z u :=
        ⟨fun h ↦ h.trans ⟨1, by simpa using hP1⟩,
          fun h ↦ h.trans ⟨-1, by simpa using P.symm_apply_eq.mpr hP1.symm⟩⟩
      have hg0 : g (u - D - 1) = 0 := by
        change (orbitChain q D d z).2 (u - D - 1) = 0
        rw [orbitChain_snd_apply, hv2_eq]
        exact ite_eq_right (fun h ↦ by omega)
      by_cases hzu : P.SameCycle z u
      · rw [hlhs_same hzu, hg0, add_zero]
        have hf1 : f (u - D) = 1 := by
          change (orbitChain q D d z).1 (u - D) = 1
          rw [orbitChain_fst_apply, ite_eq_left ⟨hsc1.mpr hzu, by rw [hv1_eq]; exact hdu⟩]
        exact hf1.symm
      · rw [hlhs_not hzu, hg0, add_zero]
        have hf0 : f (u - D) = 0 := by
          change (orbitChain q D d z).1 (u - D) = 0
          rw [orbitChain_fst_apply, ite_eq_right (fun h ↦ hzu (hsc1.mp h.1))]
        exact hf0.symm
    · have hle : u.val ≤ d := Nat.not_lt.mp hdu
      have hlt1 : (u - D - 1 + D).val < d := by rw [hv2_eq]; omega
      have hP2 : P (u - D - 1) = u := by
        rw [fixedInitPerm_of_val_lt hd hlt1]; ring
      have hsc2 : P.SameCycle z (u - D - 1) ↔ P.SameCycle z u :=
        ⟨fun h ↦ h.trans ⟨1, by simpa using hP2⟩,
          fun h ↦ h.trans ⟨-1, by simpa using P.symm_apply_eq.mpr hP2.symm⟩⟩
      have hf0 : f (u - D) = 0 := by
        change (orbitChain q D d z).1 (u - D) = 0
        rw [orbitChain_fst_apply, hv1_eq]
        exact ite_eq_right (fun h ↦ by omega)
      by_cases hzu : P.SameCycle z u
      · rw [hlhs_same hzu, hf0, zero_add]
        have hg1 : g (u - D - 1) = 1 := by
          change (orbitChain q D d z).2 (u - D - 1) = 1
          rw [orbitChain_snd_apply, ite_eq_left ⟨hsc2.mpr hzu, hlt1⟩]
        exact hg1.symm
      · rw [hlhs_not hzu, hf0, zero_add]
        have hg0 : g (u - D - 1) = 0 := by
          change (orbitChain q D d z).2 (u - D - 1) = 0
          rw [orbitChain_snd_apply, ite_eq_right (fun h ↦ hzu (hsc2.mp h.1))]
        exact hg0.symm

/-- For `d < q` and `z` outside `0`'s cycle, `vecLen (chainDisp q f g)` equals the cardinality
of the `fixedInitPerm q D d`-orbit of `z`. -/
theorem vecLen_chainDisp_orbitChain {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    {z : ZMod q} (hz : ¬ (fixedInitPerm q D d).SameCycle 0 z) :
    vecLen (chainDisp q (orbitChain q D d z).1 (orbitChain q D d z).2) =
      (((Finset.univ : Finset (ZMod q)).filter
        fun u ↦ (fixedInitPerm q D d).SameCycle z u).card : ℤ) := by
  classical
  rw [vecLen_def, chainDisp_def, ← Finset.sum_add_distrib]
  have hsum : ∀ u : ZMod q, (orbitChain q D d z).1 u + (orbitChain q D d z).2 u =
      if (fixedInitPerm q D d).SameCycle z u then 1 else 0 := by
    intro u
    rw [orbitChain_fst_apply, orbitChain_snd_apply]
    by_cases hzu : (fixedInitPerm q D d).SameCycle z u
    · have ⟨_, _, hne⟩ := orbitChain_not_mem_sub hd hz hzu
      rw [ite_eq_left hzu]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (by omega), ite_eq_left ⟨hzu, hlt⟩]; ring
      · rw [ite_eq_left ⟨hzu, hgt⟩, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right hzu, ite_eq_right (fun h ↦ hzu h.1), ite_eq_right (fun h ↦ hzu h.1)]; ring
  simp_rw [hsum, Finset.sum_boole]

/-- For `d < q` and `z` outside `0`'s cycle, `chainDisp` of `orbitChain` lies in `stepLattice q D`,
is nonnegative, nonzero, and has `vecLen ≤ q - 1`. -/
theorem chainDisp_orbitChain_props {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    {z : ZMod q} (hz : ¬ (fixedInitPerm q D d).SameCycle 0 z) :
    let disp := chainDisp q (orbitChain q D d z).1 (orbitChain q D d z).2
    disp ∈ stepLattice q D ∧ 0 ≤ disp.1 ∧ 0 ≤ disp.2 ∧ disp ≠ 0 ∧
      vecLen disp ≤ (q : ℤ) - 1 := by
  classical
  intro disp
  have hclosed := isClosedOneChain_orbitChain hd hz
  have hmem := chainDisp_mem_stepLattice hclosed
  have hnn : 0 ≤ disp.1 ∧ 0 ≤ disp.2 := by
    dsimp only [disp]; rw [chainDisp_def]
    exact ⟨Finset.sum_nonneg fun u _ ↦ (orbitChain_nonneg q D d z u).1,
      Finset.sum_nonneg fun u _ ↦ (orbitChain_nonneg q D d z u).2⟩
  have hlen := vecLen_chainDisp_orbitChain hd hz
  set orb := (Finset.univ : Finset (ZMod q)).filter fun u ↦ (fixedInitPerm q D d).SameCycle z u
  have hz_mem : z ∈ orb :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, Equiv.Perm.SameCycle.refl _ z⟩
  have h0_nmem : (0 : ZMod q) ∉ orb := fun h ↦ hz (Finset.mem_filter.mp h).2.symm
  have hcard_pos : 1 ≤ orb.card := Finset.card_pos.mpr ⟨z, hz_mem⟩
  have hcard_le : orb.card ≤ q - 1 := by
    have hss : orb ⊆ Finset.univ.erase (0 : ZMod q) := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun h0 ↦ h0_nmem (h0 ▸ hu), Finset.mem_univ u⟩
    have hle := Finset.card_le_card hss
    rwa [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)), Finset.card_univ, ZMod.card]
      at hle
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hne : disp ≠ 0 := fun h0 ↦ by
    have hv : vecLen disp = 0 := by rw [h0, vecLen_def]; simp
    rw [hlen] at hv; omega
  exact ⟨hmem, hnn.1, hnn.2, hne, by rw [hlen]; omega⟩

private lemma primitive_mem_allPrimitiveRays_of_le {q : ℕ} [NeZero q] {D : ZMod q}
    {U : ℤ × ℤ} (hprim : IsPrimitiveInStepLattice q D U)
    (hx : 0 ≤ U.1) (hy : 0 ≤ U.2) (hlen : U.1 + U.2 ≤ (q : ℤ) - 1) :
    U ∈ allPrimitiveRays q D := by
  rw [allPrimitiveRays_def, List.mem_append, List.singleton_append, List.mem_cons,
    List.mem_singleton]
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · left; left
    have hypos : 0 < U.2 := lt_of_le_of_ne hy fun h ↦ hprim.2.1 (Prod.ext hx0.symm h.symm)
    have hmem0 : ((0 : ℤ), U.2) ∈ stepLattice q D := by
      have heq : ((0 : ℤ), U.2) = U := Prod.ext hx0 rfl
      rw [heq]; exact hprim.1
    obtain ⟨m, hm1, hm_eq⟩ := yAxis_smul_of_mem_stepLattice hypos hmem0
    have h1 : (1 : ℕ) • U = m • ((0 : ℤ), ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ)) := by
      rw [one_nsmul]; ext
      · simp [← hx0]
      · simpa using congrArg Prod.snd hm_eq
    exact (primitive_smul_unique le_rfl hm1 hprim (isPrimitiveInStepLattice_yAxis q D) h1).2
  · rcases eq_or_lt_of_le hy with hy0 | hypos
    · right
      have hmem0 : (U.1, (0 : ℤ)) ∈ stepLattice q D := by
        have heq : (U.1, (0 : ℤ)) = U := Prod.ext rfl hy0
        rw [heq]; exact hprim.1
      obtain ⟨m, hm1, hm_eq⟩ := xAxis_smul_of_mem_stepLattice hxpos hmem0
      have h1 : (1 : ℕ) • U = m • (((q / Nat.gcd q D.val : ℕ) : ℤ), (0 : ℤ)) := by
        rw [one_nsmul]; ext
        · simpa using congrArg Prod.fst hm_eq
        · simp [← hy0]
      exact (primitive_smul_unique le_rfl hm1 hprim (isPrimitiveInStepLattice_xAxis q D) h1).2
    · left; right
      exact mem_internalPrimitiveRays_iff.mpr ⟨hxpos, hypos, hlen, hprim⟩

/-- Primitive ray factorization for the closed 1-chain `orbitChain q D d z`: there exist `m ≥ 1`
and `U ∈ allPrimitiveRays q D` with `chainDisp = m • U`. -/
theorem exists_primitive_smul_orbitChain {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    {z : ZMod q} (hz : ¬ (fixedInitPerm q D d).SameCycle 0 z) :
    ∃ (m : ℕ) (U : ℤ × ℤ), 1 ≤ m ∧ U ∈ allPrimitiveRays q D ∧
      chainDisp q (orbitChain q D d z).1 (orbitChain q D d z).2 = m • U := by
  obtain ⟨hmem, hx, hy, hne, hlen⟩ := chainDisp_orbitChain_props hd hz
  obtain ⟨m, U, hm1, hprim, hUx, hUy, heq⟩ := exists_primitive_smul hmem hx hy hne
  have hm1z : (1 : ℤ) ≤ m := by exact_mod_cast hm1
  have hlenU : U.1 + U.2 ≤ (q : ℤ) - 1 := by
    have hdisp_len : (chainDisp q (orbitChain q D d z).1 (orbitChain q D d z).2).1 +
        (chainDisp q (orbitChain q D d z).1 (orbitChain q D d z).2).2 =
        (m : ℤ) * (U.1 + U.2) := by
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast,
        Prod.snd_natCast] at h1 h2
      linarith
    rw [vecLen_def] at hlen
    nlinarith
  exact ⟨m, U, hm1, primitive_mem_allPrimitiveRays_of_le hprim hUx hUy hlenU, heq⟩

/-- Any two closed orbits `z₁, z₂` of the same `fixedInitPerm q D d` have zero torus intersection.
-/
theorem torusIntersection_orbitChain_eq_zero {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd : d < q)
    (z₁ z₂ : ZMod q) :
    torusIntersection q (orbitChain q D d z₁).1 (orbitChain q D d z₁).2
      (orbitChain q D d z₂).1 (orbitChain q D d z₂).2 = 0 := by
  classical
  rw [torusIntersection_def]
  have h1 : ∀ v : ZMod q, (orbitChain q D d z₁).1 v * (orbitChain q D d z₂).2 v = 0 := by
    intro v
    rw [orbitChain_fst_apply, orbitChain_snd_apply]
    split_ifs <;> omega
  have h2 : ∀ v : ZMod q, (orbitChain q D d z₁).2 v * (orbitChain q D d z₂).1 (v + 1) = 0 := by
    intro v
    rw [orbitChain_snd_apply, orbitChain_fst_apply]
    by_cases hc : (fixedInitPerm q D d).SameCycle z₁ v ∧ (v + D).val < d
    · have hval1 : (v + 1 + D).val = (v + D).val + 1 := by
        rw [show v + 1 + D = v + D + 1 by ring]
        exact val_add_one_of_lt_q (by omega)
      rw [ite_eq_left hc, ite_eq_right (fun h ↦ by omega), mul_zero]
    · rw [ite_eq_right hc, zero_mul]
  simp [h1, h2]

/-- Any two closed orbits of the same `fixedInitPerm q D d` have proportional displacements
(determinant zero) and share the same primitive ray in `allPrimitiveRays q D`. -/
theorem eq_primitive_of_orbitChain {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    {z₁ z₂ : ZMod q} (hz₁ : ¬ (fixedInitPerm q D d).SameCycle 0 z₁)
    (hz₂ : ¬ (fixedInitPerm q D d).SameCycle 0 z₂)
    {m₁ m₂ : ℕ} {U₁ U₂ : ℤ × ℤ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hU₁ : U₁ ∈ allPrimitiveRays q D) (hU₂ : U₂ ∈ allPrimitiveRays q D)
    (heq₁ : chainDisp q (orbitChain q D d z₁).1 (orbitChain q D d z₁).2 = m₁ • U₁)
    (heq₂ : chainDisp q (orbitChain q D d z₂).1 (orbitChain q D d z₂).2 = m₂ • U₂) :
    U₁ = U₂ := by
  have hinter := torusIntersection_orbitChain_eq_zero D hd z₁ z₂
  have hdet := q_mul_torusIntersection_eq_det
    (isClosedOneChain_orbitChain hd hz₁) (isClosedOneChain_orbitChain hd hz₂)
  rw [hinter, mul_zero, heq₁, heq₂] at hdet
  have hdet' : (m₁ : ℤ) * m₂ * (U₁.1 * U₂.2 - U₁.2 * U₂.1) = 0 := by
    simp only [nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast] at hdet
    linarith
  have hm_ne : (m₁ : ℤ) * m₂ ≠ 0 := by positivity
  have hdetU : U₁.1 * U₂.2 = U₁.2 * U₂.1 := by
    have := (mul_eq_zero.mp hdet').resolve_left hm_ne
    linarith
  obtain ⟨hp₁, hx₁, hy₁⟩ := isPrimitiveInStepLattice_of_mem_allPrimitiveRays hU₁
  obtain ⟨hp₂, hx₂, hy₂⟩ := isPrimitiveInStepLattice_of_mem_allPrimitiveRays hU₂
  exact eq_of_isPrimitiveInStepLattice_of_det_eq_zero hp₁ hp₂ hx₁ hy₁ hx₂ hy₂ hdetU

/-- When `0 < fixedInitProfile q D d`, there exists a vertex outside the `0`-cycle of
`fixedInitPerm q D d`. -/
lemma exists_closed_orbit_of_pos_profile {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ}
    (hj : 0 < fixedInitProfile q D d) :
    ∃ z : ZMod q, ¬ (fixedInitPerm q D d).SameCycle 0 z := by
  by_contra! hall
  have horb : TauCeti.orbitCount (fixedInitPerm q D d) = 1 :=
    TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ (hall x).symm.trans (hall y)
  rw [fixedInitProfile_def, horb] at hj
  omega

/-- The common primitive cycle class of all closed orbits of `fixedInitPerm q D d` when
`0 < fixedInitProfile q D d` and `d < q`. -/
noncomputable def fixedInitClass (q : ℕ) [NeZero q] (D : ZMod q) (d : ℕ) : ℤ × ℤ :=
  if h : d < q ∧ 0 < fixedInitProfile q D d then
    (exists_primitive_smul_orbitChain h.1
      (exists_closed_orbit_of_pos_profile h.2).choose_spec).choose_spec.choose
  else (0, 0)

/-- When `d < q` and `0 < fixedInitProfile q D d`, `fixedInitClass q D d` belongs to
`allPrimitiveRays q D` and agrees with the primitive ray of every closed orbit. -/
theorem fixedInitClass_spec {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    (hj : 0 < fixedInitProfile q D d) :
    fixedInitClass q D d ∈ allPrimitiveRays q D ∧
      ∀ {z : ZMod q}, ¬ (fixedInitPerm q D d).SameCycle 0 z →
        ∀ {m : ℕ} {U : ℤ × ℤ}, 1 ≤ m → U ∈ allPrimitiveRays q D →
          chainDisp q (orbitChain q D d z).1 (orbitChain q D d z).2 = m • U →
          U = fixedInitClass q D d := by
  set hex := exists_closed_orbit_of_pos_profile hj
  set z₀ := hex.choose
  have hz₀ : ¬ (fixedInitPerm q D d).SameCycle 0 z₀ := hex.choose_spec
  set hexU := exists_primitive_smul_orbitChain hd hz₀
  set m₀ := hexU.choose
  set U₀ := hexU.choose_spec.choose
  have hspec := hexU.choose_spec.choose_spec
  have hU₀ : fixedInitClass q D d = U₀ := by
    rw [fixedInitClass, dite_eq_left ⟨hd, hj⟩]
  obtain ⟨hm₀, hmem₀, heq₀⟩ := hspec
  rw [hU₀]
  refine ⟨hmem₀, fun {z} hz {m} {U} hm hU heq ↦ ?_⟩
  exact eq_primitive_of_orbitChain hd hz hz₀ hm hm₀ hU hmem₀ heq heq₀

/-- At `d = 0`, if `0 < fixedInitProfile q D 0`, the primitive cycle class is the primitive
`x`-axis vector `(((q / Nat.gcd q D.val : ℕ) : ℤ), 0)`. -/
theorem fixedInitClass_zero {q : ℕ} [NeZero q] {D : ZMod q}
    (hj : 0 < fixedInitProfile q D 0) :
    fixedInitClass q D 0 = (((q / Nat.gcd q D.val : ℕ) : ℤ), 0) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨z, hz⟩ := exists_closed_orbit_of_pos_profile hj
  obtain ⟨m, U, hm1, hU, heq⟩ := exists_primitive_smul_orbitChain hq hz
  have hcl := (fixedInitClass_spec hq hj).2 hz hm1 hU heq
  have hg0 : (chainDisp q (orbitChain q D 0 z).1 (orbitChain q D 0 z).2).2 = 0 := by
    rw [chainDisp_def]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    classical
    rw [orbitChain_snd_apply, ite_eq_right (fun h ↦ by omega)]
  have hU2 : U.2 = 0 := by
    have h2 := congrArg Prod.snd heq
    simp only [nsmul_eq_mul, Prod.snd_mul, Prod.snd_natCast, hg0] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (by positivity)
  have hU_mem := isPrimitiveInStepLattice_of_mem_allPrimitiveRays hU
  have hU1 : 0 < U.1 := lt_of_le_of_ne hU_mem.2.1 fun h ↦ hU_mem.1.2.1 (Prod.ext h.symm hU2)
  have hmem0 : (U.1, (0 : ℤ)) ∈ stepLattice q D := by
    have heqU : (U.1, (0 : ℤ)) = U := Prod.ext rfl hU2.symm
    rw [heqU]; exact hU_mem.1.1
  obtain ⟨k, hk1, hk_eq⟩ := xAxis_smul_of_mem_stepLattice hU1 hmem0
  have h1 : (1 : ℕ) • U = k • (((q / Nat.gcd q D.val : ℕ) : ℤ), (0 : ℤ)) := by
    rw [one_nsmul]; ext
    · simpa using congrArg Prod.fst hk_eq
    · simp [hU2]
  have hUx := (primitive_smul_unique le_rfl hk1 hU_mem.1 (isPrimitiveInStepLattice_xAxis q D) h1).2
  rw [← hcl, hUx]

/-- At `d = q - 1`, if `0 < fixedInitProfile q D (q - 1)`, the primitive cycle class is the
primitive `y`-axis vector `(0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ))`. -/
theorem fixedInitClass_pred {q : ℕ} [NeZero q] {D : ZMod q}
    (hj : 0 < fixedInitProfile q D (q - 1)) :
    fixedInitClass q D (q - 1) = (0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : q - 1 < q := by omega
  obtain ⟨z, hz⟩ := exists_closed_orbit_of_pos_profile hj
  obtain ⟨m, U, hm1, hU, heq⟩ := exists_primitive_smul_orbitChain hd hz
  have hcl := (fixedInitClass_spec hd hj).2 hz hm1 hU heq
  have hf0 : (chainDisp q (orbitChain q D (q - 1) z).1 (orbitChain q D (q - 1) z).2).1 = 0 := by
    rw [chainDisp_def]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    classical
    rw [orbitChain_fst_apply]
    have hlt := ZMod.val_lt (u + D)
    exact ite_eq_right (fun h ↦ by omega)
  have hU1 : U.1 = 0 := by
    have h1 := congrArg Prod.fst heq
    simp only [nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast, hf0] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
  have hU_mem := isPrimitiveInStepLattice_of_mem_allPrimitiveRays hU
  have hU2 : 0 < U.2 := lt_of_le_of_ne hU_mem.2.2 fun h ↦ hU_mem.1.2.1 (Prod.ext hU1 h.symm)
  have hmem0 : ((0 : ℤ), U.2) ∈ stepLattice q D := by
    have heqU : ((0 : ℤ), U.2) = U := Prod.ext hU1.symm rfl
    rw [heqU]; exact hU_mem.1.1
  obtain ⟨k, hk1, hk_eq⟩ := yAxis_smul_of_mem_stepLattice hU2 hmem0
  have h1 : (1 : ℕ) • U = k • ((0 : ℤ), ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ)) := by
    rw [one_nsmul]; ext
    · simp [hU1]
    · simpa using congrArg Prod.snd hk_eq
  have hUy := (primitive_smul_unique le_rfl hk1 hU_mem.1 (isPrimitiveInStepLattice_yAxis q D) h1).2
  rw [← hcl, hUy]

private lemma orbitChain_eq_of_not_sameCycle_step {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ}
    (hd : d + 1 < q) {z : ZMod q}
    (h1 : ¬ (fixedInitPerm q D d).SameCycle 0 z)
    (h2 : ¬ (fixedInitPerm q D (d + 1)).SameCycle 0 z)
    (hiff : ∀ u : ZMod q, (fixedInitPerm q D (d + 1)).SameCycle z u ↔
      (fixedInitPerm q D d).SameCycle z u) :
    orbitChain q D (d + 1) z = orbitChain q D d z := by
  classical
  ext u
  · rw [orbitChain_fst_apply, orbitChain_fst_apply]
    by_cases hzu : (fixedInitPerm q D d).SameCycle z u
    · have ⟨_, _, hne1⟩ := orbitChain_not_mem_sub (by omega : d < q) h1 hzu
      have ⟨_, _, hne2⟩ := orbitChain_not_mem_sub hd h2 ((hiff u).mpr hzu)
      by_cases hlt : d < (u + D).val
      · rw [ite_eq_left ⟨(hiff u).mpr hzu, by omega⟩, ite_eq_left ⟨hzu, hlt⟩]
      · rw [ite_eq_right (fun h ↦ hlt (by omega)), ite_eq_right (fun h ↦ hlt h.2)]
    · rw [ite_eq_right (fun h ↦ hzu ((hiff u).mp h.1)), ite_eq_right (fun h ↦ hzu h.1)]
  · rw [orbitChain_snd_apply, orbitChain_snd_apply]
    by_cases hzu : (fixedInitPerm q D d).SameCycle z u
    · have ⟨_, _, hne1⟩ := orbitChain_not_mem_sub (by omega : d < q) h1 hzu
      have ⟨_, _, hne2⟩ := orbitChain_not_mem_sub hd h2 ((hiff u).mpr hzu)
      by_cases hlt : (u + D).val < d
      · rw [ite_eq_left ⟨(hiff u).mpr hzu, by omega⟩, ite_eq_left ⟨hzu, hlt⟩]
      · rw [ite_eq_right (fun h ↦ hlt (by omega)), ite_eq_right (fun h ↦ hlt h.2)]
    · rw [ite_eq_right (fun h ↦ hzu ((hiff u).mp h.1)), ite_eq_right (fun h ↦ hzu h.1)]

/-- Distinctness of `(d : ZMod q) - D` and `(d + 1 : ZMod q) - D` and their membership in
the `0`-cycles of `fixedInitPerm q D d` and `fixedInitPerm q D (d + 1)` when `d + 1 < q`. -/
lemma cut_move_step_aux {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd : d + 1 < q) :
    ((d : ZMod q) - D ≠ (d + 1 : ZMod q) - D) ∧
    (fixedInitPerm q D d).SameCycle 0 ((d : ZMod q) - D) ∧
    (fixedInitPerm q D (d + 1)).SameCycle 0 ((d + 1 : ZMod q) - D) := by
  set a : ZMod q := (d : ZMod q) - D
  set b : ZMod q := (d + 1 : ZMod q) - D
  have hne : a ≠ b := by
    intro hEq
    have h1 : (1 : ZMod q) = 0 := by
      have := congrArg (fun x : ZMod q ↦ x - a) hEq
      simp only [a, b, sub_self] at this
      have hdiff : b - a = 1 := by simp only [a, b]; ring
      rwa [hdiff, eq_comm] at this
    have hval1 : (1 : ZMod q).val = 0 := by rw [h1, ZMod.val_zero]
    rw [ZMod.val_one'' (by omega : q ≠ 1)] at hval1
    omega
  have hPa0 : (fixedInitPerm q D d).SameCycle 0 a := ⟨-1, by
    have h := fixedInitPerm_sub D (by omega : d < q)
    change ((fixedInitPerm q D d).symm) 0 = a
    exact (fixedInitPerm q D d).symm_apply_eq.mpr h.symm⟩
  have hPb1 : (fixedInitPerm q D (d + 1)).SameCycle 0 b := ⟨-1, by
    have h := fixedInitPerm_sub D hd
    have hb : ((d + 1 : ℕ) : ZMod q) - D = b := by simp [b]
    rw [hb] at h
    change ((fixedInitPerm q D (d + 1)).symm) 0 = b
    exact (fixedInitPerm q D (d + 1)).symm_apply_eq.mpr h.symm⟩
  exact ⟨hne, hPa0, hPb1⟩

/-- Cycle separation and orbit survival when `fixedInitProfile q D (d + 1)` increases by `1`. -/
lemma cut_move_succ_aux {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd : d + 1 < q)
    (hinc : fixedInitProfile q D (d + 1) = fixedInitProfile q D d + 1) :
    ¬ (fixedInitPerm q D (d + 1)).SameCycle ((d : ZMod q) - D) ((d + 1 : ZMod q) - D) ∧
      ∀ {z : ZMod q}, ¬ (fixedInitPerm q D d).SameCycle 0 z →
        ¬ (fixedInitPerm q D (d + 1)).SameCycle 0 z ∧
          ∀ u : ZMod q, (fixedInitPerm q D (d + 1)).SameCycle z u ↔
            (fixedInitPerm q D d).SameCycle z u := by
  set a : ZMod q := (d : ZMod q) - D
  set b : ZMod q := (d + 1 : ZMod q) - D
  obtain ⟨hne_ab, hPa0, hPb1⟩ := cut_move_step_aux D hd
  have hstep := fixedInitPerm_succ_eq_mul_swap D hd
  have hstep_rev : fixedInitPerm q D d = fixedInitPerm q D (d + 1) * Equiv.swap a b := by
    rw [hstep, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hsc : (fixedInitPerm q D d).SameCycle a b := by
    by_contra hnab
    obtain ⟨_, hcnt⟩ := sameCycle_mul_swap_iff_and_orbitCount_bridge hnab
    rw [← hstep] at hcnt
    have hpos := (fixedInitPerm q D (d + 1)).orbitCount_pos
    rw [fixedInitProfile_def, fixedInitProfile_def] at hinc; omega
  have hnab1 : ¬ (fixedInitPerm q D (d + 1)).SameCycle a b := by
    have h' := not_sameCycle_mul_swap_of_sameCycle hne_ab hsc
    rwa [← hstep] at h'
  obtain ⟨hiff, _⟩ := sameCycle_mul_swap_iff_and_orbitCount_bridge hnab1
  rw [← hstep_rev] at hiff
  refine ⟨hnab1, fun {z} hz ↦ ?_⟩
  have hza : ¬ (fixedInitPerm q D (d + 1)).SameCycle z a := fun h ↦
    hz (hPa0.trans ((hiff z a).mpr (.inl h)).symm)
  have hzb : ¬ (fixedInitPerm q D (d + 1)).SameCycle z b := fun h ↦
    hz ((hPa0.trans hsc).trans ((hiff z b).mpr (.inl h)).symm)
  refine ⟨fun h ↦ hzb (h.symm.trans hPb1), fun u ↦ ?_⟩
  rw [hiff z u]
  exact ⟨fun h ↦ .inl h, fun h ↦ h.elim id fun ⟨h', _⟩ ↦ absurd h' (not_or.mpr ⟨hza, hzb⟩)⟩

/-- Cycle separation and backward orbit survival when `fixedInitProfile q D (d + 1)` decreases by
`1`. -/
lemma cut_move_pred_aux {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd : d + 1 < q)
    (hdec : fixedInitProfile q D d = fixedInitProfile q D (d + 1) + 1) :
    ¬ (fixedInitPerm q D d).SameCycle ((d : ZMod q) - D) ((d + 1 : ZMod q) - D) ∧
      ∀ {z : ZMod q}, ¬ (fixedInitPerm q D (d + 1)).SameCycle 0 z →
        ¬ (fixedInitPerm q D d).SameCycle 0 z ∧
          ∀ u : ZMod q, (fixedInitPerm q D (d + 1)).SameCycle z u ↔
            (fixedInitPerm q D d).SameCycle z u := by
  set a : ZMod q := (d : ZMod q) - D
  set b : ZMod q := (d + 1 : ZMod q) - D
  obtain ⟨hne_ab, hPa0, hPb1⟩ := cut_move_step_aux D hd
  have hstep := fixedInitPerm_succ_eq_mul_swap D hd
  have hstep_rev : fixedInitPerm q D d = fixedInitPerm q D (d + 1) * Equiv.swap a b := by
    rw [hstep, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hnab : ¬ (fixedInitPerm q D d).SameCycle a b := by
    intro hsc
    have hnab1 : ¬ (fixedInitPerm q D (d + 1)).SameCycle a b := by
      have h' := not_sameCycle_mul_swap_of_sameCycle hne_ab hsc
      rwa [← hstep] at h'
    obtain ⟨_, hcnt⟩ := sameCycle_mul_swap_iff_and_orbitCount_bridge hnab1
    rw [← hstep_rev] at hcnt
    have hpos := (fixedInitPerm q D d).orbitCount_pos
    rw [fixedInitProfile_def, fixedInitProfile_def] at hdec; omega
  obtain ⟨hiff, _⟩ := sameCycle_mul_swap_iff_and_orbitCount_bridge hnab
  rw [← hstep] at hiff
  have hsc1 : (fixedInitPerm q D (d + 1)).SameCycle a b := by
    have h' := (sameCycle_mul_swap_a_b_iff (σ := fixedInitPerm q D d) hne_ab).mpr hnab
    rwa [← hstep] at h'
  have hPa1 : (fixedInitPerm q D (d + 1)).SameCycle 0 a := hPb1.trans hsc1.symm
  refine ⟨hnab, fun {z} hz1 ↦ ?_⟩
  have hza : ¬ (fixedInitPerm q D d).SameCycle z a := fun h ↦
    hz1 (hPa1.trans ((hiff z a).mpr (.inl h)).symm)
  have hzb : ¬ (fixedInitPerm q D d).SameCycle z b := fun h ↦
    hz1 (hPb1.trans ((hiff z b).mpr (.inl h)).symm)
  refine ⟨fun h ↦ hza (h.symm.trans hPa0), fun u ↦ ?_⟩
  rw [hiff z u]
  exact ⟨fun h ↦ h.elim id fun ⟨h', _⟩ ↦ absurd h' (not_or.mpr ⟨hza, hzb⟩), fun h ↦ .inl h⟩

/-- Stepwise unit-difference dichotomy for `fixedInitProfile`. -/
lemma cut_move_dichotomy {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd : d + 1 < q) :
    fixedInitProfile q D (d + 1) = fixedInitProfile q D d + 1 ∨
      fixedInitProfile q D d = fixedInitProfile q D (d + 1) + 1 := by
  set a : ZMod q := (d : ZMod q) - D
  set b : ZMod q := (d + 1 : ZMod q) - D
  obtain ⟨hne_ab, _, _⟩ := cut_move_step_aux D hd
  have hstep := fixedInitPerm_succ_eq_mul_swap D hd
  have hstep_rev : fixedInitPerm q D d = fixedInitPerm q D (d + 1) * Equiv.swap a b := by
    rw [hstep, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hpos_d := (fixedInitPerm q D d).orbitCount_pos
  have hpos_d1 := (fixedInitPerm q D (d + 1)).orbitCount_pos
  by_cases hsc : (fixedInitPerm q D d).SameCycle a b
  · have hnab1 : ¬ (fixedInitPerm q D (d + 1)).SameCycle a b := by
      have h' := not_sameCycle_mul_swap_of_sameCycle hne_ab hsc
      rwa [← hstep] at h'
    obtain ⟨_, hcnt⟩ := sameCycle_mul_swap_iff_and_orbitCount_bridge hnab1
    rw [← hstep_rev] at hcnt
    left; rw [fixedInitProfile_def, fixedInitProfile_def]; omega
  · obtain ⟨_, hcnt⟩ := sameCycle_mul_swap_iff_and_orbitCount_bridge hsc
    rw [← hstep] at hcnt
    right; rw [fixedInitProfile_def, fixedInitProfile_def]; omega

/-- If `fixedInitProfile q D (d + 1) = fixedInitProfile q D d + 1`, every closed orbit `z` of
`fixedInitPerm q D d` remains a closed orbit of `fixedInitPerm q D (d + 1)` with identical vertices
(hence identical cardinality). -/
theorem sameCycle_succ_of_profile_succ {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ}
    (hd : d + 1 < q) (hinc : fixedInitProfile q D (d + 1) = fixedInitProfile q D d + 1)
    {z : ZMod q} (hz : ¬ (fixedInitPerm q D d).SameCycle 0 z) :
    ¬ (fixedInitPerm q D (d + 1)).SameCycle 0 z ∧
      ∀ u : ZMod q, (fixedInitPerm q D (d + 1)).SameCycle z u ↔
        (fixedInitPerm q D d).SameCycle z u :=
  (cut_move_succ_aux D hd hinc).2 hz

/-- If `fixedInitProfile q D d = fixedInitProfile q D (d + 1) + 1`, every closed orbit `z` of
`fixedInitPerm q D (d + 1)` was already a closed orbit of `fixedInitPerm q D d` with identical
vertices. -/
theorem sameCycle_pred_of_profile_pred {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ}
    (hd : d + 1 < q) (hdec : fixedInitProfile q D d = fixedInitProfile q D (d + 1) + 1)
    {z : ZMod q} (hz1 : ¬ (fixedInitPerm q D (d + 1)).SameCycle 0 z) :
    ¬ (fixedInitPerm q D d).SameCycle 0 z ∧
      ∀ u : ZMod q, (fixedInitPerm q D (d + 1)).SameCycle z u ↔
        (fixedInitPerm q D d).SameCycle z u :=
  (cut_move_pred_aux D hd hdec).2 hz1

/-- Cut-move lemma: for `d + 1 < q`, `fixedInitProfile q D (d + 1)` and `fixedInitProfile q D d`
differ by `1`, and whenever both are positive they share the same primitive cycle class. -/
theorem cut_move {q : ℕ} [NeZero q] (D : ZMod q) {d : ℕ} (hd : d + 1 < q) :
    (fixedInitProfile q D (d + 1) = fixedInitProfile q D d + 1 ∨
      fixedInitProfile q D d = fixedInitProfile q D (d + 1) + 1) ∧
    (0 < fixedInitProfile q D d → 0 < fixedInitProfile q D (d + 1) →
      fixedInitClass q D (d + 1) = fixedInitClass q D d) := by
  refine ⟨cut_move_dichotomy D hd, fun hjd hjd1 ↦ ?_⟩
  rcases cut_move_dichotomy D hd with hinc | hdec
  · obtain ⟨z, hz⟩ := exists_closed_orbit_of_pos_profile hjd
    obtain ⟨hz1, hiff⟩ := sameCycle_succ_of_profile_succ hd hinc hz
    have hch := orbitChain_eq_of_not_sameCycle_step hd hz hz1 hiff
    obtain ⟨m, U, hm1, hU, heq⟩ := exists_primitive_smul_orbitChain (by omega : d < q) hz
    have hc1 := (fixedInitClass_spec (by omega : d < q) hjd).2 hz hm1 hU heq
    have hc2 := (fixedInitClass_spec hd hjd1).2 hz1 hm1 hU (by rw [hch]; exact heq)
    rw [← hc1, ← hc2]
  · obtain ⟨z, hz1⟩ := exists_closed_orbit_of_pos_profile hjd1
    obtain ⟨hz, hiff⟩ := sameCycle_pred_of_profile_pred hd hdec hz1
    have hch := orbitChain_eq_of_not_sameCycle_step hd hz hz1 hiff
    obtain ⟨m, U, hm1, hU, heq⟩ := exists_primitive_smul_orbitChain (by omega : d < q) hz
    have hc1 := (fixedInitClass_spec (by omega : d < q) hjd).2 hz hm1 hU heq
    have hc2 := (fixedInitClass_spec hd hjd1).2 hz1 hm1 hU (by rw [hch]; exact heq)
    rw [← hc1, ← hc2]

end CutMoveAndOrbitChain

section BridgeHelpers

/-- For `3 ≤ q` and `D ≠ 0, -1`, `(D + 1).val = D.val + 1` and
`Nat.gcd q D.val + Nat.gcd q (D + 1).val ≤ q - 1`. -/
theorem gcd_add_gcd_lt_of_ne {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q)
    (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    (D + 1).val = D.val + 1 ∧ Nat.gcd q D.val + Nat.gcd q (D + 1).val ≤ q - 1 := by
  have hDv_pos : 0 < D.val := Nat.pos_of_ne_zero fun h ↦ hD0 ((ZMod.val_eq_zero D).mp h)
  have hDv_lt : D.val < q := ZMod.val_lt D
  have hDv1_lt : D.val + 1 < q := by
    by_contra! hge
    have hc : ((D.val + 1 : ℕ) : ZMod q) = D + 1 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    have hz : D + 1 = 0 := by rw [← hc, show D.val + 1 = q by omega, ZMod.natCast_self]
    exact hD1 (eq_neg_of_add_eq_zero_left hz)
  have hval1 : (D + 1).val = D.val + 1 := by
    have hc : ((D.val + 1 : ℕ) : ZMod q) = D + 1 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [← hc, ZMod.val_natCast_of_lt hDv1_lt]
  set d₀ := Nat.gcd q D.val
  set d₁ := Nat.gcd q (D + 1).val
  have h2d₀ : 2 * d₀ ≤ q := by
    have hd_lt : d₀ < q := lt_of_le_of_lt (Nat.le_of_dvd hDv_pos (Nat.gcd_dvd_right _ _)) hDv_lt
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left q D.val
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m <;> first | (simp at hm; omega) | omega
    nlinarith
  have h2d₁ : 2 * d₁ ≤ q := by
    have hpos1 : 0 < (D + 1).val := by rw [hval1]; omega
    have hd_lt : d₁ < q := lt_of_le_of_lt (Nat.le_of_dvd hpos1 (Nat.gcd_dvd_right _ _))
      (ZMod.val_lt (D + 1))
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left q (D + 1).val
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m <;> first | (simp at hm; omega) | omega
    nlinarith
  have hnot_both : ¬ (2 * d₀ = q ∧ 2 * d₁ = q) := by
    rintro ⟨heq₀, heq₁⟩
    have hd_eq : d₀ = d₁ := by omega
    have hdvd₀ : d₀ ∣ D.val := Nat.gcd_dvd_right _ _
    have hdvd₁ : d₀ ∣ D.val + 1 := by rw [hd_eq, ← hval1]; exact Nat.gcd_dvd_right _ _
    have hd₀_1 : d₀ = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right hdvd₀).mp hdvd₁)
    omega
  exact ⟨hval1, by omega⟩

/-- Closed-component cardinality and ray-multiplicity bound for `fixedInitPerm q D d` when
`0 < fixedInitProfile q D d`. -/
lemma closed_orbit_card_bound {q : ℕ} [NeZero q] {D : ZMod q} {d : ℕ} (hd : d < q)
    (hj : 0 < fixedInitProfile q D d) :
    let U := fixedInitClass q D d
    let L := (vecLen U).toNat
    1 ≤ L ∧ (L : ℤ) = vecLen U ∧ fixedInitProfile q D d * L ≤ q - 1 ∧
      fixedInitProfile q D d ≤ rayMultiplicity q U ∧
      (∀ z : ZMod q, ¬ (fixedInitPerm q D d).SameCycle 0 z →
        ∃ m : ℕ, 1 ≤ m ∧
          ((Finset.univ : Finset (ZMod q)).filter
            fun u ↦ (fixedInitPerm q D d).SameCycle z u).card = m * L) ∧
      (fixedInitProfile q D d = rayMultiplicity q U →
        ∀ z : ZMod q, ¬ (fixedInitPerm q D d).SameCycle 0 z →
          ((Finset.univ : Finset (ZMod q)).filter
            fun u ↦ (fixedInitPerm q D d).SameCycle z u).card = L) := by
  classical
  intro U L
  set P := fixedInitPerm q D d
  have hspec := fixedInitClass_spec hd hj
  have hU_mem := isPrimitiveInStepLattice_of_mem_allPrimitiveRays hspec.1
  have hL_pos : 1 ≤ L := by
    have hne : U ≠ 0 := hU_mem.1.2.1
    dsimp only [U] at hne hU_mem
    have h1 : 0 < (fixedInitClass q D d).1 + (fixedInitClass q D d).2 := by
      rcases eq_or_lt_of_le hU_mem.2.1 with h0 | _ <;>
        rcases eq_or_lt_of_le hU_mem.2.2 with h0' | _
      · exact absurd (Prod.ext h0.symm h0'.symm) hne
      all_goals omega
    dsimp only [L, U]; rw [vecLen_def]; omega
  have hLz : (L : ℤ) = vecLen U := by
    dsimp only [L]; rw [vecLen_def, Int.toNat_of_nonneg (by linarith [hU_mem.2.1, hU_mem.2.2])]
  let s := Equiv.Perm.SameCycle.setoid P
  let Q := Quotient s
  let fiber : Q → Finset (ZMod q) := fun c ↦ Finset.univ.filter fun u ↦ Quotient.mk s u = c
  have hfiber_z : ∀ z : ZMod q, fiber (Quotient.mk s z) =
      Finset.univ.filter fun u ↦ P.SameCycle z u := fun z ↦ by
    ext u; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ (Quotient.eq.mp h).symm, fun h ↦ Quotient.sound h.symm⟩
  have horb_mul : ∀ z : ZMod q, ¬ P.SameCycle 0 z → ∃ m : ℕ, 1 ≤ m ∧
      (Finset.univ.filter fun u ↦ P.SameCycle z u).card = m * L := by
    intro z hz
    obtain ⟨m, V, hm1, hV, heq⟩ := exists_primitive_smul_orbitChain hd hz
    have hVeq : V = U := hspec.2 hz hm1 hV heq
    subst hVeq
    have hvlen := vecLen_chainDisp_orbitChain hd hz
    rw [heq, vecLen_nsmul, ← hLz] at hvlen
    exact ⟨m, hm1, by exact_mod_cast hvlen.symm⟩
  have hpart : (Finset.univ : Finset (ZMod q)).card = ∑ c : Q, (fiber c).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, ZMod.card] at hpart
  let c₀ : Q := Quotient.mk s 0
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset Q) (fun c ↦ (fiber c).card)
    (Finset.mem_univ c₀)
  have hc₀_pos : 1 ≤ (fiber c₀).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
  have hsum_le : ∑ c ∈ Finset.univ.erase c₀, (fiber c).card ≤ q - 1 := by omega
  have hcard_erase : (Finset.univ.erase c₀).card = fixedInitProfile q D d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, fixedInitProfile_def,
      TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  have hterm_ge : ∀ c ∈ Finset.univ.erase c₀, L ≤ (fiber c).card := by
    intro c hc
    rcases Quotient.exists_rep c with ⟨z, rfl⟩
    have hnz : ¬ P.SameCycle 0 z := fun h ↦ (Finset.mem_erase.mp hc).1 (Quotient.sound h.symm)
    obtain ⟨m, hm1, hm_eq⟩ := horb_mul z hnz
    rw [hfiber_z z, hm_eq]; nlinarith
  have hmul_le : fixedInitProfile q D d * L ≤ q - 1 := by
    have h1 : (Finset.univ.erase c₀).card * L ≤ ∑ c ∈ Finset.univ.erase c₀, (fiber c).card := by
      calc (Finset.univ.erase c₀).card * L
          = ∑ _c ∈ Finset.univ.erase c₀, L := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ Finset.univ.erase c₀, (fiber c).card := Finset.sum_le_sum hterm_ge
    rw [hcard_erase] at h1; omega
  have hle_ray : fixedInitProfile q D d ≤ rayMultiplicity q U := by
    rw [rayMultiplicity_def, vecLen_def] at *; exact (Nat.le_div_iff_mul_le hL_pos).mpr hmul_le
  refine ⟨hL_pos, hLz, hmul_le, hle_ray, horb_mul, fun hpeak z hz ↦ ?_⟩
  obtain ⟨m, hm1, hm_eq⟩ := horb_mul z hz
  by_contra! hne
  have hm_ne : m ≠ 1 := fun h1 ↦ hne (by rw [hm_eq, h1, one_mul])
  have hm2 : 2 ≤ m := by omega
  let cz : Q := Quotient.mk s z
  have hcz_mem : cz ∈ Finset.univ.erase c₀ :=
    Finset.mem_erase.mpr ⟨fun h ↦ hz (Quotient.eq.mp h).symm, Finset.mem_univ cz⟩
  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase c₀) (fun c ↦ (fiber c).card) hcz_mem
  have hrem_ge : (fixedInitProfile q D d - 1) * L ≤
      ∑ c ∈ (Finset.univ.erase c₀).erase cz, (fiber c).card := by
    have hc2 : ((Finset.univ.erase c₀).erase cz).card = fixedInitProfile q D d - 1 := by
      rw [Finset.card_erase_of_mem hcz_mem, hcard_erase]
    calc (fixedInitProfile q D d - 1) * L
        = ∑ _c ∈ (Finset.univ.erase c₀).erase cz, L := by rw [← hc2, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ (Finset.univ.erase c₀).erase cz, (fiber c).card :=
          Finset.sum_le_sum fun c hc ↦ hterm_ge c (Finset.mem_erase.mp hc).2
  have hcz_ge : 2 * L ≤ (fiber cz).card := by rw [hfiber_z z, hm_eq]; nlinarith
  have hsum_ge : (fixedInitProfile q D d + 1) * L ≤
      ∑ c ∈ Finset.univ.erase c₀, (fiber c).card := by
    have hsplit_eq : (fixedInitProfile q D d + 1) * L =
        (fixedInitProfile q D d - 1) * L + 2 * L := by zify [hj]; ring
    linarith
  have hdiv_lt : q - 1 < (rayMultiplicity q U + 1) * L := by
    rw [rayMultiplicity_def, show L = (U.1 + U.2).toNat from rfl, add_mul, one_mul]
    exact Nat.lt_div_mul_add hL_pos
  rw [← hpeak] at hdiv_lt
  linarith

/-- Normalized zero point `z_i = L + 2 * ∑_{j < i} H_j` for `0 ≤ i ≤ k`. -/
noncomputable def cutZero (q : ℕ) [NeZero q] (D : ZMod q) (i : ℕ) : ℕ :=
  (Nat.gcd q ((ZMod.finEquiv q).symm (D + 1) : ℕ) - 1) +
    2 * (((internalPrimitiveRays q D).take i).map (rayMultiplicity q)).sum

/-- Definitional unfolding of `cutZero`. -/
lemma cutZero_def (q : ℕ) [NeZero q] (D : ZMod q) (i : ℕ) :
    cutZero q D i = (Nat.gcd q (D + 1).val - 1) +
      2 * (((internalPrimitiveRays q D).take i).map (rayMultiplicity q)).sum := by
  rcases q with _ | q
  · exact (NeZero.ne 0 rfl).elim
  · rfl

/-- At `i = 0`, `cutZero q D 0 = Nat.gcd q (D + 1).val - 1 = L`. -/
@[simp] theorem cutZero_zero (q : ℕ) [NeZero q] (D : ZMod q) :
    cutZero q D 0 = Nat.gcd q (D + 1).val - 1 := by simp [cutZero_def]

/-- Step recurrence `z_{i+1} = z_i + 2 * H_i` for `i < (internalPrimitiveRays q D).length`. -/
theorem cutZero_succ {q : ℕ} [NeZero q] (D : ZMod q) {i : ℕ}
    (hi : i < (internalPrimitiveRays q D).length) :
    cutZero q D (i + 1) =
      cutZero q D i + 2 * rayMultiplicity q ((internalPrimitiveRays q D)[i]) := by
  simp only [cutZero_def, List.take_succ_eq_append_getElem hi, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  ring

/-- Right endpoint identity `z_k = (q - 1) - (Nat.gcd q D.val - 1) = N - R` for `3 ≤ q`,
`D ≠ 0, -1`. -/
theorem cutZero_length {q : ℕ} [NeZero q] {D : ZMod q} (hq : 3 ≤ q) (hD0 : D ≠ 0) (hD1 : D ≠ -1) :
    cutZero q D (internalPrimitiveRays q D).length = (q - 1) - (Nat.gcd q D.val - 1) := by
  have htot := total_multiplicity_eq q D
  have hgcd := (gcd_add_gcd_lt_of_ne hq hD0 hD1).2
  have hqpos : 0 < q := by omega
  have hd0 : 1 ≤ Nat.gcd q D.val := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1 : 1 ≤ Nat.gcd q (D + 1).val := Nat.gcd_pos_of_pos_left _ hqpos
  rw [cutZero_def, List.take_length]
  omega

/-- Strict monotonicity of `cutZero q D` on `{0, ..., k}`. -/
theorem cutZero_strictMono {q : ℕ} [NeZero q] (D : ZMod q) {i j : ℕ} (hij : i < j)
    (hj : j ≤ (internalPrimitiveRays q D).length) : cutZero q D i < cutZero q D j := by
  obtain ⟨t, rfl⟩ : ∃ t, j = i + 1 + t := ⟨j - (i + 1), by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero]
    have h1 := cutZero_succ D (by omega : i < (internalPrimitiveRays q D).length)
    have hmul := one_le_rayMultiplicity_of_mem (List.getElem_mem (by omega :
      i < (internalPrimitiveRays q D).length))
    omega
  | succ t ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := cutZero_succ D (by omega : i + 1 + t < (internalPrimitiveRays q D).length)
    have hmul := one_le_rayMultiplicity_of_mem (List.getElem_mem (by omega :
      i + 1 + t < (internalPrimitiveRays q D).length))
    rw [show i + 1 + (t + 1) = (i + 1 + t) + 1 by omega, h2]
    omega

/-- Reflection symmetry `cutClosure q (-D - 1) (q + 1 - s) = neg * cutClosure q D s * neg⁻¹`. -/
lemma cutClosure_neg_sub_one {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    cutClosure q (-D - 1) (q + 1 - s) =
      Equiv.neg (ZMod q) * cutClosure q D s * (Equiv.neg (ZMod q))⁻¹ := by
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.neg_apply, Equiv.Perm.inv_def, Equiv.neg_symm]
  by_cases hz : z = 0
  · subst hz
    rw [neg_zero, cutClosure_zero D hs1 hsq, cutClosure_zero (-D - 1) (by omega) (by omega)]
    rw [Nat.cast_sub (by omega : s ≤ q + 1), Nat.cast_add, ZMod.natCast_self, Nat.cast_one]
    ring
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    have hcm1 := cutMap_eq_some_cutClosure D hs1 hsq hnz
    have hcm2 := cutMap_eq_some_cutClosure (-D - 1) (by omega : 1 ≤ q + 1 - s)
      (by omega : q + 1 - s ≤ q) hz
    have hz_lt : z.val < q := ZMod.val_lt z
    have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
    have hnv : (-z).val = q - z.val := by have : NeZero z := ⟨hz⟩; exact ZMod.val_neg_of_ne_zero z
    by_cases hlt : (-z).val < s
    · rw [cutMap_of_ne_zero_of_val_lt hnz hlt] at hcm1
      rw [cutMap_of_ne_zero_of_le_val hz (by omega : q + 1 - s ≤ z.val)] at hcm2
      rw [Option.some.inj hcm1.symm, Option.some.inj hcm2.symm]; ring
    · rw [cutMap_of_ne_zero_of_le_val hnz (Nat.not_lt.mp hlt)] at hcm1
      rw [cutMap_of_ne_zero_of_val_lt hz (by omega : z.val < q + 1 - s)] at hcm2
      rw [Option.some.inj hcm1.symm, Option.some.inj hcm2.symm]; ring

/-- Profile symmetry under `D ↦ -D - 1` and `s ↦ q + 1 - s`. -/
lemma cutProfile_neg_sub_one {q : ℕ} [NeZero q] (D : ZMod q) {s : ℕ}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) : cutProfile q (-D - 1) (q + 1 - s) = cutProfile q D s := by
  rw [cutProfile_def, cutProfile_def, cutClosure_neg_sub_one D hs1 hsq, TauCeti.orbitCount_conj]

/-- Explicit cycle profile at `D = 0`: `cutProfile q 0 s = s - 1` for `1 ≤ s ≤ q`. -/
lemma cutProfile_zero_eq {q : ℕ} [NeZero q] {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    cutProfile q 0 s = s - 1 := by
  rw [← fixedInitProfile_eq_cutProfile 0 hs1 hsq, fixedInitProfile_def, TauCeti.orbitCount_def]
  set d := q - s
  have hdq : d < q := by omega
  let P := fixedInitPerm q 0 d
  have hP_lt : ∀ u : ZMod q, u.val < d → P u = u + 1 := fun u hu ↦ by
    dsimp only [P]; rw [fixedInitPerm_of_val_lt hdq (by simpa [add_zero] using hu), add_zero]
  have hP_gt : ∀ u : ZMod q, d < u.val → P u = u := fun u hu ↦ by
    dsimp only [P]; rw [fixedInitPerm_of_lt_val hdq (by simpa [add_zero] using hu), add_zero]
  have hpow_nat : ∀ k ≤ d, (P ^ k) 0 = (k : ZMod q) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hP_lt (k : ZMod q)
        (by rw [ZMod.val_natCast_of_lt (by omega : k < q)]; omega)]
      simp [Nat.cast_add, Nat.cast_one]
  have hsame0 : ∀ u : ZMod q, u.val ≤ d → P.SameCycle 0 u := fun u hu ↦
    ⟨(u.val : ℤ), by rw [zpow_natCast, hpow_nat u.val hu, ZMod.natCast_zmod_val]⟩
  have hfix : ∀ u : ZMod q, d < u.val → ∀ y : ZMod q, P.SameCycle u y ↔ y = u := by
    intro u hu y
    have hpow : ∀ k : ℤ, (P ^ k) u = u := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hP_gt u hu]
      | pred m ih =>
        rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          ih]
        exact P.symm_apply_eq.mpr (hP_gt u hu).symm
    exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, hpow k], fun h ↦ h ▸ Equiv.Perm.SameCycle.refl P u⟩
  let f : ZMod q → Option (Fin (q - 1 - d)) := fun u ↦
    if h : d < u.val then some ⟨u.val - (d + 1), by have := ZMod.val_lt u; omega⟩ else none
  have hf_wd : ∀ u v : ZMod q, P.SameCycle u v → f u = f v := by
    intro u v huv
    by_cases hu : d < u.val
    · rw [(hfix u hu v).mp huv]
    · have hv : ¬ d < v.val := fun hv_lt ↦ hu ((hfix v hv_lt u).mp huv.symm ▸ hv_lt)
      simp [f, hu, hv]
  let φ : Quotient (Equiv.Perm.SameCycle.setoid P) → Option (Fin (q - 1 - d)) :=
    Quotient.lift f hf_wd
  have hbij : Function.Bijective φ := by
    constructor
    · exact Quotient.ind fun u ↦ Quotient.ind fun v hxy ↦ by
        simp only [φ, Quotient.lift_mk, f] at hxy
        split_ifs at hxy with hu hv hv
        · simp only [Option.some.injEq, Fin.mk.injEq] at hxy
          exact Quotient.sound ((ZMod.val_injective q (by omega : u.val = v.val)) ▸ .refl P u)
        · exact Quotient.sound ((hsame0 u (by omega)).symm.trans (hsame0 v (by omega)))
    · rintro (rfl | i)
      · exact ⟨Quotient.mk _ 0, by simp [φ, f]⟩
      · refine ⟨Quotient.mk _ ((d + 1 + i.1 : ℕ) : ZMod q), ?_⟩
        simp only [φ, Quotient.lift_mk, f, ZMod.val_natCast_of_lt (by omega : d + 1 + i.1 < q)]
        rw [dite_eq_left (by omega)]
        simp only [Nat.add_sub_cancel_left]
  rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin]
  omega

end BridgeHelpers

end Papers.arxiv_2610_03763
