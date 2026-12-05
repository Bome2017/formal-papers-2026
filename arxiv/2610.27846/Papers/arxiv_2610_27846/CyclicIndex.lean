module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2610_27846.Defs

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.OddCyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_27846.ExceptionalCasesLv
import Papers.arxiv_2610_27846.MainTheorem
import Papers.arxiv_2610_27846.TableEvaluations
import Papers.arxiv_2610_27846.TableIndexTwoEvaluations
import Papers.arxiv_2610_27846.Tables
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Cyclic Subgroup Index Bounds, Table Computations, and Corollary 1 (`arXiv:2610.27846`)

Determines the exact minimum cyclic-subgroup index `minCyclicIndex G` for every family and
sporadic group in Tables 1 and 2 of Pálfy--Simonyi, "Finite groups with large sum of element
orders compared to cyclic groups" (`arXiv:2610.27846`), establishes the product invariance of
`minCyclicIndex` under coprime cyclic direct factors, identifies `(C_2 × C_2) ⋊ C_3 ≃* A_4`,
disproves and repairs the two prose characterizations preceding Corollary 1
(`Largesum.tex:216-220`), and proves Corollary 1 (`Largesum.tex:66-67, 222-225`) for arbitrary
finite groups.

## Main declarations

* `Papers.arxiv_2610_27846.minCyclicIndex_prod_of_isCyclic_of_coprime`,
  `Papers.arxiv_2610_27846.minCyclicIndex_prod_zmod_coprime`: invariance of `minCyclicIndex`
  under direct products with coprime finite cyclic groups.
* `Papers.arxiv_2610_27846.v4Semidirect_one_mulEquiv_alternating_fin_four`:
  `(C_2 × C_2) ⋊ C_3 ≃* A_4` via Lemma 7.
* `Papers.arxiv_2610_27846.minCyclicIndex_inTable1_le_four`,
  `Papers.arxiv_2610_27846.minCyclicIndex_inTable2_le_four`: exact `minCyclicIndex` values across
  all 12 Table 1 families and all 13 Table 2 sporadic groups (`4` for `(C_2 × C_2) ⋊ C_{3^b}` and
  `C_2^3`; `3` for Row 1 with `b ≥ 2`, Row 10, and Row 11; `2` for all remaining entries).
* `Papers.arxiv_2610_27846.erratum_minCyclicIndex_eq_four_prose_false`,
  `Papers.arxiv_2610_27846.minCyclicIndex_eq_four_of_inTable_iff`: disproof (witnessed by
  `C_2^3`) and sharp repair of the `minCyclicIndex = 4` prose characterization (`Largesum.tex:216`).
* `Papers.arxiv_2610_27846.erratum_no_index_two_prose_false`,
  `Papers.arxiv_2610_27846.two_lt_minCyclicIndex_of_inTable_iff`,
  `Papers.arxiv_2610_27846.not_exists_isCyclic_index_two_of_inTable_iff`: disproof (witnessed by
  `C_2^3` and `A_4`) and sharp repair of the `minCyclicIndex > 2` prose characterization
  (`Largesum.tex:218-219`), with the sharp maximum `25/61`.
* `Papers.arxiv_2610_27846.minCyclicIndex_le_four_of_ge_one_div_three`,
  `Papers.arxiv_2610_27846.minCyclicIndex_le_two_of_gt_twentyfive_div_sixtyone`,
  `Papers.arxiv_2610_27846.minCyclicIndex_le_three_of_gt_thirtyone_div_seventyseven`:
  Corollary 1 and the index-at-most-4 corollary for arbitrary finite groups.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 66--67: `minCyclicIndex_le_four_of_ge_one_div_three`.
* Line 216 (Erratum 2a): `erratum_minCyclicIndex_eq_four_prose_false`,
  `minCyclicIndex_eq_four_of_inTable_iff`, `v4Semidirect_one_mulEquiv_alternating_fin_four`.
* Lines 218--220 (Erratum 2b): `erratum_no_index_two_prose_false`,
  `two_lt_minCyclicIndex_of_inTable_iff`, `not_exists_isCyclic_index_two_of_inTable_iff`.
* Lines 222--225 (`Corollary 1`):
  `minCyclicIndex_le_two_of_gt_twentyfive_div_sixtyone`,
  `minCyclicIndex_le_three_of_gt_thirtyone_div_seventyseven`.

## Formalization Notes

* Erratum 2a (`Largesum.tex:216`): claims that among groups in Tables 1 and 2, minimum cyclic
  index $4$ occurs precisely for $(C_2 \times C_2) \rtimes C_{3^b}$; this omits $C_2^3$ (Table 2
  Row 7), which also has `minCyclicIndex = 4` (`erratum_minCyclicIndex_eq_four_prose_false`).
* Erratum 2b (`Largesum.tex:218-219`): claims that among groups in Tables 1 and 2, those without
  a cyclic subgroup of index $2$ are precisely the $3$-groups and Row 1 with $b \ge 2$; this omits
  $(C_2 \times C_2) \rtimes C_{3^b}$ and $C_2^3$ (`erratum_no_index_two_prose_false`).
  Both maximum $\psi'$ bounds ($31/77$ and $25/61$) and Corollary 1 remain valid under the sharp
  repairs.
-/

public section

namespace Papers.arxiv_2610_27846

open Multiplicative (toAdd ofAdd)

/-! ### Minimum Cyclic Index General Lemmas and Product Invariance -/

section ProductInvariance

private lemma index_prod_top {G C : Type*} [Group G] [Finite G] [Group C] [Finite C]
    (H : Subgroup G) : (H.prod (⊤ : Subgroup C)).index = H.index := by
  have hcard : Nat.card (H.prod (⊤ : Subgroup C) : Subgroup (G × C)) = Nat.card H * Nat.card C := by
    rw [Nat.card_congr (Subgroup.prodEquiv H (⊤ : Subgroup C)).toEquiv, Nat.card_prod,
      Subgroup.card_top]
  have h1 := (H.prod (⊤ : Subgroup C)).card_mul_index
  have h2 := H.card_mul_index
  rw [hcard, Nat.card_prod] at h1
  have hpos : 0 < Nat.card H * Nat.card C := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hmul : (Nat.card H * Nat.card C) * (H.prod (⊤ : Subgroup C)).index =
      (Nat.card H * Nat.card C) * H.index := by
    calc (Nat.card H * Nat.card C) * (H.prod (⊤ : Subgroup C)).index
        = Nat.card G * Nat.card C := h1
      _ = (Nat.card H * H.index) * Nat.card C := by rw [h2]
      _ = (Nat.card H * Nat.card C) * H.index := by ring
  exact Nat.mul_left_cancel hpos hmul

/-- Minimum cyclic-subgroup index is invariant under direct products with a coprime finite cyclic
group. -/
theorem minCyclicIndex_prod_of_isCyclic_of_coprime {G C : Type*} [Group G] [Finite G] [Group C]
    [Finite C] [IsCyclic C] (hcop : (Nat.card G).Coprime (Nat.card C)) :
    minCyclicIndex (G × C) = minCyclicIndex G := by
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hHcyc, hHidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
    have hcopHC : (Nat.card H).Coprime (Nat.card (⊤ : Subgroup C)) := by
      rw [Subgroup.card_top]
      exact hcop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card H)
    have htop_cyc : IsCyclic (⊤ : Subgroup C) :=
      isCyclic_of_surjective (Subgroup.topEquiv (G := C)).symm.toMonoidHom
        (Subgroup.topEquiv (G := C)).symm.surjective
    have hprod_cyc : IsCyclic (H × (⊤ : Subgroup C)) :=
      Group.isCyclic_prod_iff.mpr ⟨hHcyc, htop_cyc, hcopHC⟩
    have hHC_cyc : IsCyclic (H.prod (⊤ : Subgroup C)) :=
      isCyclic_of_surjective (Subgroup.prodEquiv H (⊤ : Subgroup C)).symm.toMonoidHom
        (Subgroup.prodEquiv H (⊤ : Subgroup C)).symm.surjective
    have hle := minCyclicIndex_le_index (C := H.prod (⊤ : Subgroup C))
    rwa [index_prod_top, hHidx] at hle
  · obtain ⟨D, hDcyc, hDidx⟩ := exists_isCyclic_index_eq_minCyclicIndex (G × C)
    let H : Subgroup G := D.map (MonoidHom.fst G C)
    have hHcyc : IsCyclic H := by
      let φ : D →* H := ((MonoidHom.fst G C).comp D.subtype).codRestrict H
        (fun x ↦ ⟨x.1, x.2, rfl⟩)
      have hsurj : Function.Surjective φ := fun ⟨_, x, hx, hfx⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hfx⟩
      exact isCyclic_of_surjective φ hsurj
    have hle_prod : D ≤ H.prod (⊤ : Subgroup C) := fun x hx ↦
      ⟨⟨x, hx, rfl⟩, Subgroup.mem_top x.2⟩
    have hdvd : (H.prod (⊤ : Subgroup C)).index ∣ D.index := Subgroup.index_dvd_of_le hle_prod
    rw [index_prod_top] at hdvd
    have hle_idx : H.index ≤ D.index :=
      Nat.le_of_dvd (hDidx ▸ minCyclicIndex_pos (G × C)) hdvd
    exact (minCyclicIndex_le_index (C := H)).trans (hle_idx.trans_eq hDidx)

/-- Specialization of `minCyclicIndex_prod_of_isCyclic_of_coprime` to `Multiplicative (ZMod m)`. -/
theorem minCyclicIndex_prod_zmod_coprime {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hm0 : m ≠ 0) (hcop : (Nat.card G).Coprime m) :
    minCyclicIndex (G × Multiplicative (ZMod m)) = minCyclicIndex G := by
  have : NeZero m := ⟨hm0⟩
  have hcard : Nat.card (Multiplicative (ZMod m)) = m := by
    rw [Nat.card_congr toAdd, Nat.card_zmod]
  exact minCyclicIndex_prod_of_isCyclic_of_coprime (G := G) (C := Multiplicative (ZMod m))
    (by rwa [hcard])

private lemma two_le_minCyclicIndex_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) : 2 ≤ minCyclicIndex G := by
  have hpos : 0 < minCyclicIndex G := minCyclicIndex_pos G
  have hne1 : minCyclicIndex G ≠ 1 := fun h1 ↦ hnc ((minCyclicIndex_eq_one_iff G).mp h1)
  omega

private lemma minCyclicIndex_eq_two_of_exists_index_two {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) (hex : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2) :
    minCyclicIndex G = 2 := by
  obtain ⟨C, _, hCidx⟩ := hex
  have hge := two_le_minCyclicIndex_of_not_isCyclic hnc
  have hle : minCyclicIndex G ≤ C.index := minCyclicIndex_le_index
  omega

private lemma minCyclicIndex_eq_two_of_noCyclicSylowInCenter {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hZ : NoCyclicSylowInCenter G)
    (hex : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2) : minCyclicIndex G = 2 :=
  minCyclicIndex_eq_two_of_exists_index_two (not_isCyclic_of_noCyclicSylowInCenter hZ) hex

private lemma minCyclicIndex_eq_two_of_element_order {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hZ : NoCyclicSylowInCenter G) {g : G} (hord : 2 * orderOf g = Nat.card G) :
    minCyclicIndex G = 2 := by
  refine minCyclicIndex_eq_two_of_noCyclicSylowInCenter hZ ⟨Subgroup.zpowers g, inferInstance, ?_⟩
  have hm := (Subgroup.zpowers g).card_mul_index
  rw [Nat.card_zpowers] at hm
  exact Nat.mul_left_cancel (orderOf_pos g) (by rw [hm, ← hord, mul_comm])

private lemma minCyclicIndex_eq_three_of_odd {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) (hodd : Odd (Nat.card G))
    (hex : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 3) : minCyclicIndex G = 3 := by
  obtain ⟨C, _, hCidx⟩ := hex
  have hge := two_le_minCyclicIndex_of_not_isCyclic hnc
  have hle : minCyclicIndex G ≤ 3 := hCidx ▸ minCyclicIndex_le_index (C := C)
  have hne2 : minCyclicIndex G ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ minCyclicIndex_dvd_card G))
  omega

private lemma le_minCyclicIndex_of_forall_orderOf_le {G : Type*} [Group G] [Finite G] {M : ℕ}
    (hM : 0 < M) (hbound : ∀ g : G, orderOf g ≤ M) {k : ℕ} (hk : Nat.card G = k * M) :
    k ≤ minCyclicIndex G := by
  obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hCcyc
  have hle : Nat.card C ≤ M := by
    rw [← hg, ← Subgroup.orderOf_coe g]
    exact hbound (g : G)
  have hm := C.card_mul_index
  rw [hCidx, hk] at hm
  nlinarith

end ProductInvariance

/-! ### Exact `minCyclicIndex` for Tables 1 and 2 and $(C_2 \times C_2) \rtimes C_3 \simeq^* A_4$ -/

section TableIndices

private lemma splitMetacyclic_minCyclicIndex {m a : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (ha : 1 ≤ a) :
    minCyclicIndex (SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)) = 2 := by
  let G := SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hcard : Nat.card G = m * 2 ^ a := split_nat_card ha
  have hgt1 : 1 < Nat.card G := by
    rw [hcard]
    have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
    nlinarith
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
  have hZ := split_noCyclicSylowInCenter hm hodd ha
  let aG : G := SplitMetacyclicGroup.a m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  let sG : G := SplitMetacyclicGroup.s m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  have hconj : sG * aG * sG⁻¹ = aG⁻¹ := by
    have h := SplitMetacyclicGroup.conj_s_inl m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha) 1
    have hu : ((invUnit m : (ZMod m)ˣ) : ZMod m) = -1 := by rw [invUnit_def]; simp
    rw [hu, neg_one_mul] at h
    change sG * aG * sG⁻¹ = SemidirectProduct.inl (ofAdd (-1 : ZMod m)) at h
    rwa [ofAdd_neg, SemidirectProduct.inl.map_inv] at h
  have hcomm : Commute aG (sG ^ 2) := by
    rw [Commute, SemiconjBy]
    have hsq : sG ^ 2 * aG * (sG ^ 2)⁻¹ = aG := by
      calc sG ^ 2 * aG * (sG ^ 2)⁻¹
          = sG * (sG * aG * sG⁻¹) * sG⁻¹ := by rw [sq, mul_inv_rev]; group
        _ = sG * aG⁻¹ * sG⁻¹ := by rw [hconj]
        _ = (sG * aG * sG⁻¹)⁻¹ := by group
        _ = aG := by rw [hconj, inv_inv]
    calc aG * sG ^ 2 = (sG ^ 2 * aG * (sG ^ 2)⁻¹) * sG ^ 2 := by rw [hsq]
      _ = sG ^ 2 * aG := inv_mul_cancel_right _ _
  have hord_a : orderOf aG = m := by
    rw [show aG = SemidirectProduct.inl (ofAdd (1 : ZMod m)) from rfl,
      orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod m) = m; rw [ZMod.addOrderOf_one]
  have hord_s2 : orderOf (sG ^ 2) = 2 ^ (a - 1) := by
    have hord_s : orderOf sG = 2 ^ a := by
      rw [show sG = SemidirectProduct.inr (ofAdd (1 : ZMod (2 ^ a))) from rfl,
        orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
      change addOrderOf (1 : ZMod (2 ^ a)) = 2 ^ a; rw [ZMod.addOrderOf_one]
    rw [orderOf_pow, hord_s, Nat.gcd_eq_right (dvd_pow_self 2 (by omega)),
      show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel ha],
      Nat.mul_div_cancel _ two_pos]
  have hcop : Nat.Coprime (orderOf aG) (orderOf (sG ^ 2)) := by
    rw [hord_a, hord_s2]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)).symm.pow_right (a - 1)
  refine minCyclicIndex_eq_two_of_element_order hZ (g := aG * sG ^ 2) ?_
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hord_a, hord_s2, hcard,
    show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ', Nat.sub_add_cancel ha]]
  ring

/-- `minCyclicIndex` for Table 1 Row 1: $2$ if $b = 1$, and $3$ if $b \ge 2$. -/
theorem table1_row1_minCyclicIndex {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    minCyclicIndex (Multiplicative (ZMod (3 ^ (b - 1))) ×
      SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)) =
      if b = 1 then 2 else 3 := by
  let S := SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
  let G := Multiplicative (ZMod (3 ^ (b - 1))) × S
  have : NeZero (3 ^ (b - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  have : Finite S := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  split_ifs with hb1
  · subst hb1
    have hcop : (Nat.card S).Coprime (3 ^ (1 - 1)) := by simp
    rw [show minCyclicIndex G = minCyclicIndex (S × Multiplicative (ZMod (3 ^ (1 - 1)))) from
      minCyclicIndex_congr MulEquiv.prodComm,
      minCyclicIndex_prod_zmod_coprime (by decide) hcop]
    exact splitMetacyclic_minCyclicIndex (by decide) (by decide) ha
  · have hb2 : 2 ≤ b := by omega
    have hGcard : Nat.card G = 2 ^ a * 3 ^ b := (table1_row1_props ha hb).1
    have hS_ord : ∀ u : Multiplicative (ZMod 3), ∀ v : Multiplicative (ZMod (2 ^ a)),
        (⟨u, v⟩ : S) ^ (3 * 2 ^ a) = 1 := fun u v ↦ by
      let φ := SplitMetacyclicGroup.action 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
      have hv_pow : v ^ (2 ^ a) = 1 := toAdd.injective (by
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
      rcases Nat.even_or_odd (toAdd v).val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hact : φ v = 1 := MulEquiv.ext fun x ↦ toAdd.injective (by
          dsimp only [φ]
          rw [SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val, hk, ← two_mul,
            zpow_natCast, pow_mul, invUnit_sq, one_pow, Units.val_one, one_mul, MulAut.one_apply])
        have hsplit : (⟨u, v⟩ : S) = SemidirectProduct.inl u * SemidirectProduct.inr v := by
          ext <;> simp
        have hcomm : Commute (SemidirectProduct.inl (φ := φ) u)
            (SemidirectProduct.inr (φ := φ) v) := by
          rw [Commute, SemiconjBy]; apply SemidirectProduct.ext <;> simp [φ, hact]
        have hu_pow : u ^ 3 = 1 := toAdd.injective (by
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self 3, zero_mul])
        rw [hsplit, hcomm.mul_pow, ← map_pow, pow_mul u 3 (2 ^ a), hu_pow, one_pow, map_one,
          one_mul, ← map_pow, mul_comm 3 (2 ^ a), pow_mul v (2 ^ a) 3, hv_pow, one_pow, map_one]
      · have hact_u : φ v u = u⁻¹ := toAdd.injective (by
          dsimp only [φ]
          rw [SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val, hk, zpow_natCast,
            pow_add, pow_mul, invUnit_sq, one_pow, one_mul, pow_one, invUnit_def]
          simp [toAdd_inv])
        have hgsq : (⟨u, v⟩ : S) ^ 2 = SemidirectProduct.inr (v ^ 2) := by
          rw [sq]; apply SemidirectProduct.ext
          · change u * φ v u = 1; rw [hact_u, mul_inv_cancel]
          · change v * v = v ^ 2; rw [sq]
        have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        rcases h2a with ⟨t, ht⟩
        have hp1 : (⟨u, v⟩ : S) ^ (2 ^ a) = ((⟨u, v⟩ : S) ^ 2) ^ t := by
          rw [← pow_mul]; exact congrArg ((⟨u, v⟩ : S) ^ ·) ht
        have hp2 : v ^ (2 * t) = v ^ (2 ^ a) := congrArg (v ^ ·) ht.symm
        rw [mul_comm 3 (2 ^ a), pow_mul]
        calc ((⟨u, v⟩ : S) ^ (2 ^ a)) ^ 3
            = (((⟨u, v⟩ : S) ^ 2) ^ t) ^ 3 := by rw [hp1]
          _ = ((SemidirectProduct.inr (φ := φ) (v ^ 2)) ^ t) ^ 3 := by rw [hgsq]
          _ = (SemidirectProduct.inr (φ := φ) (v ^ (2 ^ a))) ^ 3 := by
              rw [← map_pow, ← pow_mul, hp2]
          _ = 1 := by rw [hv_pow, map_one, one_pow]
    have hle_ord : ∀ g : G, orderOf g ≤ 3 ^ (b - 1) * 2 ^ a := fun ⟨w, ⟨u, v⟩⟩ ↦ by
      have hw_pow : w ^ (3 ^ (b - 1)) = 1 := toAdd.injective (by
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
      have hs_pow : (⟨u, v⟩ : S) ^ (3 * 2 ^ a) = 1 := hS_ord u v
      have hd1 : orderOf w ∣ 3 ^ (b - 1) := orderOf_dvd_of_pow_eq_one hw_pow
      have hd2 : orderOf (⟨u, v⟩ : S) ∣ 3 * 2 ^ a := orderOf_dvd_of_pow_eq_one hs_pow
      have h3dvd : 3 ∣ 3 ^ (b - 1) := dvd_pow_self 3 (by omega)
      have hlcm : orderOf (w, (⟨u, v⟩ : S)) ∣ 3 ^ (b - 1) * 2 ^ a := by
        rw [Prod.orderOf_mk]
        exact Nat.lcm_dvd (hd1.trans (dvd_mul_right _ _))
          (hd2.trans (Nat.mul_dvd_mul_right h3dvd _))
      exact Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (pow_pos two_pos _)) hlcm
    have hge : 3 ≤ minCyclicIndex G :=
      le_minCyclicIndex_of_forall_orderOf_le
        (Nat.mul_pos (pow_pos (by decide) _) (pow_pos two_pos _)) hle_ord
        (by rw [hGcard, show 3 ^ b = 3 * 3 ^ (b - 1) by rw [← pow_succ', Nat.sub_add_cancel hb]]
            ring)
    let g₀ : G := (ofAdd (1 : ZMod (3 ^ (b - 1))),
      SplitMetacyclicGroup.s 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))
    have hord_g₀ : orderOf g₀ = 3 ^ (b - 1) * 2 ^ a := by
      have hw : orderOf (ofAdd (1 : ZMod (3 ^ (b - 1)))) = 3 ^ (b - 1) := by
        change addOrderOf (1 : ZMod (3 ^ (b - 1))) = 3 ^ (b - 1); rw [ZMod.addOrderOf_one]
      have hs : orderOf (SplitMetacyclicGroup.s 3 (2 ^ a) (invUnit 3)
          (invUnit_pow_two_pow 3 ha)) = 2 ^ a := by
        rw [SplitMetacyclicGroup.s_def,
          orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
        change addOrderOf (1 : ZMod (2 ^ a)) = 2 ^ a; rw [ZMod.addOrderOf_one]
      rw [Prod.orderOf_mk, hw, hs]
      exact ((by decide : Nat.Coprime 3 2).pow (b - 1) a).lcm_eq_mul
    have hle : minCyclicIndex G ≤ 3 := by
      have hidx : (Subgroup.zpowers g₀).index = 3 := by
        have hm := (Subgroup.zpowers g₀).card_mul_index
        have h3b : 3 ^ b = 3 * 3 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
        rw [Nat.card_zpowers, hord_g₀, hGcard, h3b] at hm
        have hpos : 0 < 3 ^ (b - 1) * 2 ^ a :=
          Nat.mul_pos (pow_pos (by decide) _) (pow_pos two_pos _)
        exact Nat.mul_left_cancel hpos (by rw [hm]; ring)
      exact (minCyclicIndex_le_index (C := Subgroup.zpowers g₀)).trans_eq hidx
    exact le_antisymm hle hge

private lemma v4_elem_pow_le_three_pow {b : ℕ} (hb : 1 ≤ b) (v : Multiplicative (ZMod 2) ×
    Multiplicative (ZMod 2)) (z : Multiplicative (ZMod (3 ^ b))) :
    orderOf (⟨v, z⟩ : V4SemidirectCyclic b hb) ≤ 3 ^ b := by
  have : NeZero (3 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  let G := V4SemidirectCyclic b hb
  have hv2 : v ^ 2 = 1 := by
    rcases v with ⟨x, y⟩
    have h2 : ∀ u : Multiplicative (ZMod 2), u ^ 2 = 1 := fun u ↦ toAdd.injective (by
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self 2, zero_mul])
    exact Prod.ext (h2 x) (h2 y)
  have hact_nat : ∀ n : ℕ, v4CycleAction b hb (ofAdd (n : ZMod (3 ^ b))) = v4CycleAut ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ofAdd_add, map_mul, ih, v4CycleAction_ofAdd_one, pow_succ]
  have hact_z : v4CycleAction b hb z = v4CycleAut ^ (toAdd z).val := by
    conv_lhs => rw [← ofAdd_toAdd z, ← ZMod.natCast_zmod_val (toAdd z)]
    exact hact_nat (toAdd z).val
  have h3b_eq : 3 ^ b = 3 * 3 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  by_cases h3 : 3 ∣ (toAdd z).val
  · rcases h3 with ⟨q, hq⟩
    have hact1 : v4CycleAction b hb z = 1 := by
      rw [hact_z, hq, pow_mul, v4CycleAut_cube, one_pow]
    have hsplit : (⟨v, z⟩ : G) = SemidirectProduct.inl v * SemidirectProduct.inr z := by
      ext <;> simp
    have hcomm : Commute (SemidirectProduct.inl (φ := v4CycleAction b hb) v)
        (SemidirectProduct.inr (φ := v4CycleAction b hb) z) := by
      rw [Commute, SemiconjBy]; apply SemidirectProduct.ext <;> simp [hact1]
    have hz_pow : z ^ (3 ^ (b - 1)) = 1 := toAdd.injective (by
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val (toAdd z), hq,
        ← Nat.cast_mul, show 3 ^ (b - 1) * (3 * q) = 3 ^ b * q by rw [h3b_eq]; ring,
        Nat.cast_mul, ZMod.natCast_self, zero_mul])
    have hg_pow : (⟨v, z⟩ : G) ^ (2 * 3 ^ (b - 1)) = 1 := by
      rw [hsplit, hcomm.mul_pow, ← map_pow, pow_mul, hv2, one_pow, map_one, one_mul,
        ← map_pow, mul_comm 2, pow_mul, hz_pow, one_pow, map_one]
    have hdvd := orderOf_dvd_of_pow_eq_one hg_pow
    have hle : orderOf (⟨v, z⟩ : G) ≤ 2 * 3 ^ (b - 1) :=
      Nat.le_of_dvd (Nat.mul_pos two_pos (pow_pos (by decide) _)) hdvd
    omega
  · have hcube : (⟨v, z⟩ : G) ^ 3 = SemidirectProduct.inr (z ^ 3) := by
      have hsq : (⟨v, z⟩ : G) ^ 2 = ⟨v * v4CycleAction b hb z v, z ^ 2⟩ := by
        rw [sq]; apply SemidirectProduct.ext <;> simp [sq]
      have h3eq : (⟨v, z⟩ : G) ^ 3 =
          ⟨v * v4CycleAction b hb z v * (v4CycleAction b hb z ^ 2) v, z ^ 3⟩ := by
        rw [pow_succ, hsq]; apply SemidirectProduct.ext <;> simp [pow_succ, mul_assoc]
      have hmod : (toAdd z).val % 3 = 1 ∨ (toAdd z).val % 3 = 2 := by omega
      have hact_mod :
          v4CycleAction b hb z = v4CycleAut ∨ v4CycleAction b hb z = v4CycleAut ^ 2 := by
        rw [hact_z, ← Nat.div_add_mod (toAdd z).val 3, pow_add, pow_mul, v4CycleAut_cube,
          one_pow, one_mul]
        rcases hmod with h1 | h2
        · left; rw [h1, pow_one]
        · right; rw [h2]
      have hv_prod1 : ∀ w : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
          w * v4CycleAut w * (v4CycleAut ^ 2) w = 1 := fun ⟨x, y⟩ ↦ by
        have h2 : (v4CycleAut ^ 2) (x, y) = v4CycleAut (v4CycleAut (x, y)) := by rw [sq]; rfl
        rw [h2, v4CycleAut_apply, v4CycleAut_apply]
        refine Prod.ext (toAdd.injective ?_) (toAdd.injective ?_)
        · simp only [Prod.fst_mul, toAdd_mul, toAdd_ofAdd]
          exact (by decide : ∀ a b : ZMod 2, a + b + (a + b) = 0) (toAdd x) (toAdd y)
        · simp only [Prod.snd_mul, toAdd_mul, toAdd_ofAdd]
          exact (by decide : ∀ a b : ZMod 2, b + (a + b) + (b + (a + b)) = 0)
            (toAdd x) (toAdd y)
      have hv_prod2 : ∀ w : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
          w * (v4CycleAut ^ 2) w * ((v4CycleAut ^ 2) ^ 2) w = 1 := fun ⟨x, y⟩ ↦ by
        have h2 : (v4CycleAut ^ 2) (x, y) = v4CycleAut (v4CycleAut (x, y)) := by rw [sq]; rfl
        have h4 : ((v4CycleAut ^ 2) ^ 2) (x, y) = v4CycleAut (x, y) := by
          have hpow : (v4CycleAut ^ 2) ^ 2 = v4CycleAut ^ 3 * v4CycleAut := by
            rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_succ]
          rw [hpow, v4CycleAut_cube, one_mul]
        rw [h2, h4, v4CycleAut_apply, v4CycleAut_apply]
        refine Prod.ext (toAdd.injective ?_) (toAdd.injective ?_)
        · simp only [Prod.fst_mul, toAdd_mul, toAdd_ofAdd]
          exact (by decide : ∀ a b : ZMod 2, a + (a + b) + b = 0) (toAdd x) (toAdd y)
        · simp only [Prod.snd_mul, toAdd_mul, toAdd_ofAdd]
          exact (by decide : ∀ a b : ZMod 2, b + (b + (a + b)) + (a + b) = 0)
            (toAdd x) (toAdd y)
      have hv1 : v * v4CycleAction b hb z v * (v4CycleAction b hb z ^ 2) v = 1 := by
        rcases hact_mod with h1 | h2
        · rw [h1]; exact hv_prod1 v
        · rw [h2]; exact hv_prod2 v
      rw [h3eq, hv1]; rfl
    have hz_pow : z ^ (3 ^ b) = 1 := toAdd.injective (by
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    have hpz : z ^ (3 * 3 ^ (b - 1)) = z ^ (3 ^ b) := congrArg (z ^ ·) h3b_eq.symm
    have hg_pow : (⟨v, z⟩ : G) ^ (3 ^ b) = 1 :=
      calc (⟨v, z⟩ : G) ^ (3 ^ b)
          = (⟨v, z⟩ : G) ^ (3 * 3 ^ (b - 1)) := congrArg ((⟨v, z⟩ : G) ^ ·) h3b_eq
        _ = ((⟨v, z⟩ : G) ^ 3) ^ (3 ^ (b - 1)) := pow_mul _ _ _
        _ = (SemidirectProduct.inr (z ^ 3)) ^ (3 ^ (b - 1)) := by rw [hcube]
        _ = SemidirectProduct.inr ((z ^ 3) ^ (3 ^ (b - 1))) := (map_pow _ _ _).symm
        _ = SemidirectProduct.inr (z ^ (3 * 3 ^ (b - 1))) := by rw [← pow_mul]
        _ = SemidirectProduct.inr (z ^ (3 ^ b)) := by rw [hpz]
        _ = 1 := by rw [hz_pow, map_one]
    exact Nat.le_of_dvd (pow_pos (by decide) b) (orderOf_dvd_of_pow_eq_one hg_pow)

/-- `minCyclicIndex` for Table 1 Row 5: $c((C_2 \times C_2) \rtimes C_{3^b}) = 4$ for every
$b \ge 1$. -/
theorem v4Semidirect_minCyclicIndex {b : ℕ} (hb : 1 ≤ b) :
    minCyclicIndex (V4SemidirectCyclic b hb) = 4 := by
  have : NeZero (3 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  let G := V4SemidirectCyclic b hb
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hcard : Nat.card G = 4 * 3 ^ b := v4Semidirect_nat_card hb
  have hge : 4 ≤ minCyclicIndex G :=
    le_minCyclicIndex_of_forall_orderOf_le (pow_pos (by decide) b)
      (fun ⟨v, z⟩ ↦ v4_elem_pow_le_three_pow hb v z) hcard
  let x : G := SemidirectProduct.inr (ofAdd (1 : ZMod (3 ^ b)))
  have hord_x : orderOf x = 3 ^ b := by
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    change addOrderOf (1 : ZMod (3 ^ b)) = 3 ^ b; rw [ZMod.addOrderOf_one]
  have hle : minCyclicIndex G ≤ 4 := by
    have hidx : (Subgroup.zpowers x).index = 4 := by
      have hm := (Subgroup.zpowers x).card_mul_index
      rw [Nat.card_zpowers, hord_x, hcard, mul_comm 4] at hm
      exact Nat.mul_left_cancel (pow_pos (by decide) b) hm
    exact (minCyclicIndex_le_index (C := Subgroup.zpowers x)).trans_eq hidx
  exact le_antisymm hle hge

/-- The $b = 1$ member of Table 1 Row 5 is isomorphic to $A_4$:
$(C_2 \times C_2) \rtimes C_3 \simeq^* A_4$ (`Largesum.tex:217`). -/
theorem v4Semidirect_one_mulEquiv_alternating_fin_four :
    Nonempty (V4SemidirectCyclic 1 le_rfl ≃* alternatingGroup (Fin 4)) := by
  have hcard : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have hpf : (Nat.card (alternatingGroup (Fin 4))).primeFactors = {2, 3} := by
    rw [hcard]
    ext q
    rw [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hq, hdvd, _⟩ ↦ ?_, ?_⟩
    · have hq12 := Nat.le_of_dvd (by decide) hdvd
      interval_cases q <;>
        first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact absurd hq (by decide)
        | exact absurd hdvd (by decide)
    · rintro (rfl | rfl) <;> refine ⟨by decide, by decide, by decide⟩
  let σ1 : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide)⟩
  let σ2 : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 1 3,
    Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide)⟩
  have hσ1_pow : σ1 ^ 3 = 1 := Subtype.ext (Equiv.ext fun i ↦ by fin_cases i <;> decide)
  have hσ1_ne : σ1 ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun x : alternatingGroup (Fin 4) ↦ x.1 0) h
    exact absurd h0 (by decide)
  have hord1 : orderOf σ1 = 3 := orderOf_eq_prime hσ1_pow hσ1_ne
  have hσ2_pow : σ2 ^ 3 = 1 := Subtype.ext (Equiv.ext fun i ↦ by fin_cases i <;> decide)
  have hσ2_ne : σ2 ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun x : alternatingGroup (Fin 4) ↦ x.1 0) h
    exact absurd h0 (by decide)
  have hord2 : orderOf σ2 = 3 := orderOf_eq_prime hσ2_pow hσ2_ne
  have hord_le : ∀ σ : alternatingGroup (Fin 4), orderOf σ ≤ 3 := fun σ ↦ by
    have hpow : σ ^ 2 = 1 ∨ σ ^ 3 = 1 := by
      let τ := (σ : Equiv.Perm (Fin 4))
      have hsign : Equiv.Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.mp σ.2
      have hsum : τ.cycleType.sum ≤ 4 := by simpa using τ.sum_cycleType_le
      have hct : τ.cycleType = 0 ∨ τ.cycleType = {2} ∨ τ.cycleType = {3} ∨
          τ.cycleType = {4} ∨ τ.cycleType = {2, 2} := by
        obtain ⟨l, hl⟩ := Quotient.exists_rep τ.cycleType
        have hl' : (l : Multiset ℕ) = τ.cycleType := hl
        have hl_sum : l.sum ≤ 4 := by simpa [← hl'] using hsum
        have hl_ge : ∀ a ∈ l, 2 ≤ a := fun a ha ↦
          Equiv.Perm.two_le_of_mem_cycleType (hl' ▸ Multiset.mem_coe.mpr ha)
        rw [← hl']
        match l with
        | [] => left; rfl
        | [a] =>
          have := hl_ge a (by simp); have : a ≤ 4 := by simpa using hl_sum
          rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl <;> simp
        | [a, b] =>
          have := hl_ge a (by simp); have := hl_ge b (by simp)
          have : a + b ≤ 4 := by simpa using hl_sum
          obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 2 := by omega
          right; right; right; right; rfl
        | a :: b :: c :: _ =>
          have := hl_ge a (by simp); have := hl_ge b (by simp); have := hl_ge c (by simp)
          have : a + (b + c) ≤ 4 := le_trans (by simp) hl_sum
          omega
      have hord_eq : orderOf σ = τ.cycleType.lcm := by
        rw [← Subgroup.orderOf_coe, τ.lcm_cycleType]
      rcases hct with h | h | h | h | h
      · left; rw [← orderOf_dvd_iff_pow_eq_one, hord_eq, h]; decide
      · rw [Equiv.Perm.sign_of_cycleType, h] at hsign; exact absurd hsign (by decide)
      · right; rw [← orderOf_dvd_iff_pow_eq_one, hord_eq, h]; decide
      · rw [Equiv.Perm.sign_of_cycleType, h] at hsign; exact absurd hsign (by decide)
      · left; rw [← orderOf_dvd_iff_pow_eq_one, hord_eq, h]; decide
    rcases hpow with h2 | h3
    · exact (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h2)).trans (by decide)
    · exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h3)
  have hmin : minCyclicIndex (alternatingGroup (Fin 4)) = 4 := by
    have hge := le_minCyclicIndex_of_forall_orderOf_le (by decide : 0 < 3) hord_le
      (k := 4) (hcard.trans (by decide))
    have hle : minCyclicIndex (alternatingGroup (Fin 4)) ≤ 4 := by
      have hidx : (Subgroup.zpowers σ1).index = 4 := by
        have hm := (Subgroup.zpowers σ1).card_mul_index
        rw [Nat.card_zpowers, hord1, hcard] at hm; omega
      exact (minCyclicIndex_le_index (C := Subgroup.zpowers σ1)).trans_eq hidx
    exact le_antisymm hle hge
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (alternatingGroup (Fin 4)) := default
  have hPnot : ¬ (P : Subgroup (alternatingGroup (Fin 4))).Normal := fun hPn ↦ by
    have : Unique (Sylow 3 (alternatingGroup (Fin 4))) := Sylow.unique_of_normal P hPn
    have hfact3 : (Nat.card (alternatingGroup (Fin 4))).factorization 3 = 1 := by
      rw [hcard, show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2 ^ 2), zero_add,
        Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
    have hPcard3 : 3 = 3 ^ (Nat.card (alternatingGroup (Fin 4))).factorization 3 := by
      rw [hfact3, pow_one]
    let P1 : Sylow 3 (alternatingGroup (Fin 4)) :=
      Sylow.ofCard (Subgroup.zpowers σ1) (by rw [Nat.card_zpowers, hord1, ← hPcard3])
    let P2 : Sylow 3 (alternatingGroup (Fin 4)) :=
      Sylow.ofCard (Subgroup.zpowers σ2) (by rw [Nat.card_zpowers, hord2, ← hPcard3])
    have heq : (P1 : Subgroup (alternatingGroup (Fin 4))) =
        (P2 : Subgroup (alternatingGroup (Fin 4))) :=
      congrArg Sylow.toSubgroup (Subsingleton.elim P1 P2)
    have hP1_eq : (P1 : Subgroup (alternatingGroup (Fin 4))) = Subgroup.zpowers σ1 :=
      Sylow.coe_ofCard _ _
    have hP2_eq : (P2 : Subgroup (alternatingGroup (Fin 4))) = Subgroup.zpowers σ2 :=
      Sylow.coe_ofCard _ _
    have hmem : σ2 ∈ Subgroup.zpowers σ1 := by
      rw [← hP1_eq, heq, hP2_eq]
      exact Subgroup.mem_zpowers σ2
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hpow3 : σ1 ^ (3 : ℤ) = 1 := by exact_mod_cast hσ1_pow
    have hk_eq : k = 3 * (k / 3) + k % 3 := by omega
    have hdiv : σ1 ^ k = σ1 ^ (k % 3) := by
      conv_lhs => rw [hk_eq, zpow_add, zpow_mul, hpow3, one_zpow, one_mul]
    rw [hdiv] at hk
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
    · rw [h0, zpow_zero] at hk
      exact absurd hk hσ2_ne.symm
    · rw [h1, zpow_one] at hk
      have h3 := congrArg (fun x : alternatingGroup (Fin 4) ↦ x.1 3) hk
      exact absurd h3 (by decide)
    · rw [h2] at hk
      have h3 := congrArg (fun x : alternatingGroup (Fin 4) ↦ x.1 3) hk
      exact absurd h3 (by decide)
  have hpsi : 1 / 3 ≤ Group.normalizedElementOrderSum (alternatingGroup (Fin 4)) := by
    rw [Group.normalizedElementOrderSum_alternatingGroup_fin_four]; norm_num
  obtain ⟨b, hb, hcardb, ⟨e⟩, _⟩ := lemma7_index_four_two_three hmin hpf P hPnot hpsi
  have hb1 : b = 1 := by
    rw [hcard] at hcardb
    have h3b : 3 ^ b = 3 := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ b); omega
  subst hb1
  exact ⟨e.symm⟩

/-- `minCyclicIndex` for Table 1 Row 8: $c(C_{2^{a-1}} \times D_6) = 2$ for $a \ge 2$. -/
theorem table1_row8_minCyclicIndex {a : ℕ} (ha : 2 ≤ a) :
    minCyclicIndex (Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3) = 2 := by
  have : NeZero (2 ^ (a - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hZ := (table1_row8_props ha).2.1
  have hcard : Nat.card (Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3) = 2 ^ a * 3 :=
    (table1_row8_props ha).1
  have : Nontrivial (Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3) :=
    Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hcard]
      have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
      nlinarith)
  let g : Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3 :=
    (ofAdd (1 : ZMod (2 ^ (a - 1))), DihedralGroup.r (1 : ZMod 3))
  refine minCyclicIndex_eq_two_of_element_order hZ (g := g) ?_
  have h1 : orderOf (ofAdd (1 : ZMod (2 ^ (a - 1)))) = 2 ^ (a - 1) := by
    change addOrderOf (1 : ZMod (2 ^ (a - 1))) = 2 ^ (a - 1); rw [ZMod.addOrderOf_one]
  have h2 : orderOf (DihedralGroup.r (1 : ZMod 3)) = 3 := DihedralGroup.orderOf_r_one
  have hcop : Nat.Coprime (2 ^ (a - 1)) 3 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_left (a - 1)
  rw [Prod.orderOf_mk, h1, h2, hcop.lcm_eq_mul, hcard,
    show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  ring

/-- `minCyclicIndex` for Table 1 Row 9: $c(C_3 \rtimes M_{2^a}) = 2$ for $a \ge 4$. -/
theorem table1_row9_minCyclicIndex {a : ℕ} (ha : 4 ≤ a) :
    minCyclicIndex (C3SemidirectMod2 (a - 3)) = 2 := by
  let k := a - 3
  let G := C3SemidirectMod2 k
  have hk2 : k + 2 = a - 1 := by omega
  have : NeZero (2 ^ (a - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hZ := (table1_row9_props ha).2.1
  have hcard : Nat.card G = 2 ^ a * 3 := (table1_row9_props ha).1
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]
    have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
    nlinarith)
  let x3 : G := SemidirectProduct.inl (ofAdd (1 : ZMod 3))
  let aM : ModularMaximalCyclicGroup 2 k := SplitMetacyclicGroup.a _ _ _ _
  have hcomm : Commute x3 (SemidirectProduct.inr aM) := by
    rw [Commute, SemiconjBy]
    have hact1 : mod2InvAction k aM = 1 := by
      rw [mod2InvAction_apply]
      have haM : aM.right = 1 := rfl
      rw [haM, map_one]
    have hconj : SemidirectProduct.inr aM * x3 * (SemidirectProduct.inr aM)⁻¹ = x3 := by
      dsimp only [x3]
      rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, hact1, MulAut.one_apply]
    calc x3 * SemidirectProduct.inr aM
        = (SemidirectProduct.inr aM * x3 * (SemidirectProduct.inr aM)⁻¹) *
            SemidirectProduct.inr aM := by rw [hconj]
      _ = SemidirectProduct.inr aM * x3 := inv_mul_cancel_right _ _
  have hord_x3 : orderOf x3 = 3 := by
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod 3) = 3; rw [ZMod.addOrderOf_one]
  have hord_aM : orderOf (SemidirectProduct.inr aM : G) = 2 ^ (a - 1) := by
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    dsimp only [aM]; rw [SplitMetacyclicGroup.a_def,
      orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod (2 ^ (k + 2))) = 2 ^ (a - 1)
    rw [hk2, ZMod.addOrderOf_one]
  have hcop : Nat.Coprime (orderOf x3) (orderOf (SemidirectProduct.inr aM : G)) := by
    rw [hord_x3, hord_aM]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right (a - 1)
  refine minCyclicIndex_eq_two_of_element_order hZ (g := x3 * SemidirectProduct.inr aM) ?_
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hord_x3, hord_aM, hcard,
    show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  ring

private lemma zmodSemidirectQuat_minCyclicIndex {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    minCyclicIndex (ZModSemidirectQuaternion m 2) = 2 := by
  let G := ZModSemidirectQuaternion m 2
  have : NeZero m := ⟨by omega⟩
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hprops := zmodSemidirectQuat_props hm hodd
  have hcard : Nat.card G = 8 * m := hprops.1
  have hZ : NoCyclicSylowInCenter G := hprops.2.1
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  let g1 : G := SemidirectProduct.inl (ofAdd (1 : ZMod m))
  let aQ : QuaternionGroup 2 := QuaternionGroup.a (1 : ZMod (2 * 2))
  have hcomm : Commute g1 (SemidirectProduct.inr aQ) := by
    rw [Commute, SemiconjBy]
    have hconj : SemidirectProduct.inr aQ * g1 * (SemidirectProduct.inr aQ)⁻¹ = g1 := by
      dsimp only [g1]
      rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, quatInvAction_a,
        MulAut.one_apply]
    calc g1 * SemidirectProduct.inr aQ
        = (SemidirectProduct.inr aQ * g1 * (SemidirectProduct.inr aQ)⁻¹) *
            SemidirectProduct.inr aQ := by rw [hconj]
      _ = SemidirectProduct.inr aQ * g1 := inv_mul_cancel_right _ _
  have hord_g1 : orderOf g1 = m := by
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod m) = m; rw [ZMod.addOrderOf_one]
  have hord_aQ : orderOf (SemidirectProduct.inr aQ : G) = 4 := by
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    let eR := TauCeti.quaternionRotationsMulEquiv 2
    have haQ : aQ ∈ TauCeti.quaternionRotations 2 := TauCeti.a_mem_quaternionRotations 1
    change orderOf ((⟨aQ, haQ⟩ : TauCeti.quaternionRotations 2) : QuaternionGroup 2) = 4
    rw [Subgroup.orderOf_coe, ← eR.orderOf_eq, TauCeti.quaternionRotationsMulEquiv_a]
    change addOrderOf (1 : ZMod (2 * 2)) = 4; rw [ZMod.addOrderOf_one]
  have hcop : Nat.Coprime (orderOf g1) (orderOf (SemidirectProduct.inr aQ : G)) := by
    rw [hord_g1, hord_aQ]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)).symm.pow_right 2
  refine minCyclicIndex_eq_two_of_element_order hZ (g := g1 * SemidirectProduct.inr aQ) ?_
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hord_g1, hord_aQ, hcard]
  ring

private lemma dihedral_minCyclicIndex {m : ℕ} (hm : 3 ≤ m) :
    minCyclicIndex (DihedralGroup m) = 2 := by
  have : NeZero m := ⟨by omega⟩
  have hcard : Nat.card (DihedralGroup m) = 2 * m := by rw [DihedralGroup.nat_card, mul_comm]
  have : Nontrivial (DihedralGroup m) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  exact minCyclicIndex_eq_two_of_noCyclicSylowInCenter (dihedral_noCyclicSylowInCenter hm)
    ⟨TauCeti.dihedralRotations m, inferInstance, TauCeti.index_dihedralRotations m⟩

private lemma elemAbelian8_minCyclicIndex :
    minCyclicIndex
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
  let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have hcard : Nat.card G = 8 := table2_row7_props.1
  have hord2 : ∀ g : G, orderOf g ≤ 2 := fun g ↦ by
    have h2 : ∀ u : Multiplicative (ZMod 2), u ^ 2 = 1 := fun u ↦ toAdd.injective (by
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self 2, zero_mul])
    have hg2 : g ^ 2 = 1 := Prod.ext (h2 g.1) (Prod.ext (h2 g.2.1) (h2 g.2.2))
    exact Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one hg2)
  have hge : 4 ≤ minCyclicIndex G := le_minCyclicIndex_of_forall_orderOf_le two_pos hord2 hcard
  let x : G := (ofAdd 1, 1, 1)
  have hord_x : orderOf x = 2 := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hx_ne : x ≠ 1 := fun h ↦ h10 (by simpa [x] using congrArg (fun g : G ↦ toAdd g.1) h)
    have h2 : ∀ u : Multiplicative (ZMod 2), u ^ 2 = 1 := fun u ↦ toAdd.injective (by
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self 2, zero_mul])
    exact orderOf_eq_prime (Prod.ext (h2 _) (Prod.ext (h2 _) (h2 _))) hx_ne
  have hle : minCyclicIndex G ≤ 4 := by
    have hidx : (Subgroup.zpowers x).index = 4 := by
      have hm := (Subgroup.zpowers x).card_mul_index
      rw [Nat.card_zpowers, hord_x, hcard] at hm; omega
    exact (minCyclicIndex_le_index (C := Subgroup.zpowers x)).trans_eq hidx
  exact le_antisymm hle hge

/-- Exact `minCyclicIndex` across all $12$ families of Table 1 (`Largesum.tex:141-174`): every
group in Table 1 has `minCyclicIndex G ≤ 4`. -/
theorem minCyclicIndex_inTable1_le_four {G : Type*} [Group G] [Finite G] (h : InTable1 G) :
    minCyclicIndex G ≤ 4 := by
  rw [inTable1_iff] at h
  rcases h with ⟨a, b, ha, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
    ⟨b, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
    ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨m, hm, hodd, ⟨e⟩⟩
  · rw [minCyclicIndex_congr e, table1_row1_minCyclicIndex ha hb]; split_ifs <;> omega
  · have hi := IsPGroup.exists_isCyclic_index_eq_two_prod_two_pow ha
    have e' := e.trans MulEquiv.prodComm
    have hnc : ¬ IsCyclic G := fun hc ↦ hi.2.1 (isCyclic_of_surjective e'.toMonoidHom e'.surjective)
    have hex : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2 := by
      obtain ⟨A, _, hAidx⟩ := hi.2.2
      refine ⟨A.comap e'.toMonoidHom, ?_, by rw [Subgroup.index_comap_of_surjective _ e'.surjective,
        hAidx]⟩
      let eA : A.comap e'.toMonoidHom ≃* A :=
        ⟨⟨fun x ↦ ⟨e' x.1, x.2⟩, fun y ↦ ⟨e'.symm y.1, by simp [y.2]⟩,
          fun x ↦ Subtype.ext (e'.symm_apply_apply x.1),
          fun y ↦ Subtype.ext (e'.apply_symm_apply y.1)⟩,
          fun _ _ ↦ Subtype.ext (map_mul e' _ _)⟩
      exact isCyclic_of_surjective eA.symm eA.symm.surjective
    rw [minCyclicIndex_eq_two_of_exists_index_two hnc hex]; decide
  · have hi := IsPGroup.exists_isCyclic_index_eq_two_modular ha
    have hnc : ¬ IsCyclic G := fun hc ↦ hi.2.1 (isCyclic_of_surjective e.toMonoidHom e.surjective)
    have hex : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2 := by
      obtain ⟨A, _, hAidx⟩ := hi.2.2
      refine ⟨A.comap e.toMonoidHom, ?_, by rw [Subgroup.index_comap_of_surjective _ e.surjective,
        hAidx]⟩
      let eA : A.comap e.toMonoidHom ≃* A :=
        ⟨⟨fun x ↦ ⟨e x.1, x.2⟩, fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩,
          fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
          fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
          fun _ _ ↦ Subtype.ext (map_mul e _ _)⟩
      exact isCyclic_of_surjective eA.symm eA.symm.surjective
    rw [minCyclicIndex_eq_two_of_exists_index_two hnc hex]; decide
  · rw [minCyclicIndex_congr e, splitMetacyclic_minCyclicIndex (by decide) (by decide) ha]; decide
  · rw [minCyclicIndex_congr e, v4Semidirect_minCyclicIndex hb]
  · rw [minCyclicIndex_congr e, splitMetacyclic_minCyclicIndex (by decide) (by decide) ha]; decide
  · rw [minCyclicIndex_congr e, splitMetacyclic_minCyclicIndex (by decide) (by decide) ha]; decide
  · rw [minCyclicIndex_congr e, table1_row8_minCyclicIndex ha]; decide
  · rw [minCyclicIndex_congr e, table1_row9_minCyclicIndex ha]; decide
  · have hi := IsPGroup.exists_isCyclic_index_eq_prime_prod_pow Nat.prime_three hb
    have e' := e.trans MulEquiv.prodComm
    have hnc : ¬ IsCyclic G := fun hc ↦ hi.2.1 (isCyclic_of_surjective e'.toMonoidHom e'.surjective)
    have hodd : Odd (Nat.card G) := by
      rw [Nat.card_congr e'.toEquiv, hi.1]; exact Odd.pow (by decide)
    have hex : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 3 := by
      obtain ⟨A, _, hAidx⟩ := hi.2.2
      refine ⟨A.comap e'.toMonoidHom, ?_, by rw [Subgroup.index_comap_of_surjective _ e'.surjective,
        hAidx]⟩
      let eA : A.comap e'.toMonoidHom ≃* A :=
        ⟨⟨fun x ↦ ⟨e' x.1, x.2⟩, fun y ↦ ⟨e'.symm y.1, by simp [y.2]⟩,
          fun x ↦ Subtype.ext (e'.symm_apply_apply x.1),
          fun y ↦ Subtype.ext (e'.apply_symm_apply y.1)⟩,
          fun _ _ ↦ Subtype.ext (map_mul e' _ _)⟩
      exact isCyclic_of_surjective eA.symm eA.symm.surjective
    rw [minCyclicIndex_eq_three_of_odd hnc hodd hex]; decide
  · have hi := IsPGroup.exists_isCyclic_index_eq_prime_modular Nat.prime_three hb
    have hnc : ¬ IsCyclic G := fun hc ↦ hi.2.1 (isCyclic_of_surjective e.toMonoidHom e.surjective)
    have hodd : Odd (Nat.card G) := by
      rw [Nat.card_congr e.toEquiv, hi.1]; exact Odd.pow (by decide)
    have hex : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 3 := by
      obtain ⟨A, _, hAidx⟩ := hi.2.2
      refine ⟨A.comap e.toMonoidHom, ?_, by rw [Subgroup.index_comap_of_surjective _ e.surjective,
        hAidx]⟩
      let eA : A.comap e.toMonoidHom ≃* A :=
        ⟨⟨fun x ↦ ⟨e x.1, x.2⟩, fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩,
          fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
          fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
          fun _ _ ↦ Subtype.ext (map_mul e _ _)⟩
      exact isCyclic_of_surjective eA.symm eA.symm.surjective
    rw [minCyclicIndex_eq_three_of_odd hnc hodd hex]; decide
  · rw [minCyclicIndex_congr e, dihedral_minCyclicIndex (by omega)]; decide

private lemma minCyclicIndex_of_exists_two_sub {G H : Type*} [Group G] [Finite G] [Group H]
    (e : G ≃* H) (hinfo : ∃ A : Subgroup H, IsCyclic A ∧ A.index = 2) (hncH : ¬ IsCyclic H) :
    minCyclicIndex G = 2 := by
  have hnc : ¬ IsCyclic G := fun hc ↦ hncH (isCyclic_of_surjective e.toMonoidHom e.surjective)
  obtain ⟨A, _, hAidx⟩ := hinfo
  refine minCyclicIndex_eq_two_of_exists_index_two hnc ⟨A.comap e.toMonoidHom, ?_,
    by rw [Subgroup.index_comap_of_surjective _ e.surjective, hAidx]⟩
  let eA : A.comap e.toMonoidHom ≃* A :=
    ⟨⟨fun x ↦ ⟨e x.1, x.2⟩, fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
      fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
      fun _ _ ↦ Subtype.ext (map_mul e _ _)⟩
  exact isCyclic_of_surjective eA.symm eA.symm.surjective

/-- Exact `minCyclicIndex` across all $13$ sporadic groups of Table 2 (`Largesum.tex:178-212`):
every group in Table 2 has `minCyclicIndex G ≤ 4` (`4` for $C_2^3$ and `2` for the other $12$). -/
theorem minCyclicIndex_inTable2_le_four {G : Type*} [Group G] [Finite G] (h : InTable2 G) :
    minCyclicIndex G ≤ 4 := by
  rw [inTable2_iff] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨e⟩ := h
    have hi := IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 3) (by decide)
    rw [minCyclicIndex_of_exists_two_sub e hi.2.2 hi.2.1]; decide
  · obtain ⟨e⟩ := h
    have hi := IsPGroup.exists_isCyclic_index_eq_two_dihedral (n := 3) (by decide)
    rw [minCyclicIndex_of_exists_two_sub e hi.2.2 hi.2.1]; decide
  · obtain ⟨e⟩ := h
    have hi := IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 4) (by decide)
    rw [minCyclicIndex_of_exists_two_sub e hi.2.2 hi.2.1]; decide
  · obtain ⟨e⟩ := h
    rw [minCyclicIndex_congr e, zmodSemidirectQuat_minCyclicIndex (by decide) (by decide)]; decide
  · obtain ⟨e⟩ := h
    have : Finite (SemidihedralGroup 0) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    have hi := IsPGroup.exists_isCyclic_index_eq_two_semidihedral (n := 4) (by decide)
    rw [minCyclicIndex_of_exists_two_sub e hi.2.2 hi.2.1]; decide
  · obtain ⟨e⟩ := h
    rw [minCyclicIndex_congr e, dihedral_minCyclicIndex (by decide)]; decide
  · obtain ⟨e⟩ := h
    rw [minCyclicIndex_congr e, elemAbelian8_minCyclicIndex]
  · obtain ⟨e⟩ := h
    rw [minCyclicIndex_congr e]
    exact (splitMetacyclic_minCyclicIndex (m := 15) (a := 2) (by decide) (by decide)
      (by decide)).le.trans (by decide)
  · obtain ⟨e⟩ := h
    have hi := IsPGroup.exists_isCyclic_index_eq_two_dihedral (n := 4) (by decide)
    rw [minCyclicIndex_of_exists_two_sub e hi.2.2 hi.2.1]; decide
  · obtain ⟨e⟩ := h
    rw [minCyclicIndex_congr e]
    exact (splitMetacyclic_minCyclicIndex (m := 11) (a := 2) (by decide) (by decide)
      (by decide)).le.trans (by decide)
  · obtain ⟨e⟩ := h
    rw [minCyclicIndex_congr e, zmodSemidirectQuat_minCyclicIndex (by decide) (by decide)]; decide
  · obtain ⟨e⟩ := h
    have hi := IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 5) (by decide)
    rw [minCyclicIndex_of_exists_two_sub e hi.2.2 hi.2.1]; decide
  · obtain ⟨e⟩ := h
    rw [minCyclicIndex_congr e, dihedral_minCyclicIndex (by decide)]; decide

end TableIndices

/-! ### Errata 2a & 2b Disproofs, Sharp Repairs, and Corollary 1 -/

section ErrataAndCorollaryOne

/-- Helper: exact `minCyclicIndex` for every group in Table 1 or Table 2 is either $2$, $3$, or $4$,
identifying the exact branches for `4` and for `> 2`. -/
private lemma table_minCyclicIndex_classify {G : Type*} [Group G] [Finite G]
    (h : InTable1 G ∨ InTable2 G) :
    (minCyclicIndex G = 4 ↔
      (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      Nonempty (G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (2 < minCyclicIndex G ↔
      (∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 2 ≤ b),
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
          SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∨
      (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      (∃ b : ℕ, 2 ≤ b ∧
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
      (∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))) ∨
      Nonempty (G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (2 < minCyclicIndex G → Group.normalizedElementOrderSum G ≤ 25 / 61) ∧
    (minCyclicIndex G = 4 → Group.normalizedElementOrderSum G ≤ 31 / 77) := by
  have h4_imp : (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2)) → minCyclicIndex G = 4 := by
    rintro (⟨b, hb, ⟨e⟩⟩ | hE)
    · rw [minCyclicIndex_congr e, v4Semidirect_minCyclicIndex hb]
    · obtain ⟨e⟩ := hE
      rw [minCyclicIndex_congr e, elemAbelian8_minCyclicIndex]
  have h2_imp : ((∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 2 ≤ b),
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
          SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∨
      (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      (∃ b : ℕ, 2 ≤ b ∧
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
      (∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))) ∨
      Nonempty (G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) →
      2 < minCyclicIndex G := by
    rintro (⟨a, b, ha, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | hE)
    · rw [minCyclicIndex_congr e, table1_row1_minCyclicIndex ha (by omega),
        ite_eq_right_iff.mpr fun h ↦ by omega]; decide
    · rw [minCyclicIndex_congr e, v4Semidirect_minCyclicIndex hb]; decide
    · have hi := IsPGroup.exists_isCyclic_index_eq_prime_prod_pow Nat.prime_three hb
      have e' := e.trans MulEquiv.prodComm
      have hnc : ¬ IsCyclic G :=
        fun hc ↦ hi.2.1 (isCyclic_of_surjective e'.toMonoidHom e'.surjective)
      have hodd : Odd (Nat.card G) := by
        rw [Nat.card_congr e'.toEquiv, hi.1]; exact Odd.pow (by decide)
      obtain ⟨A, _, hAidx⟩ := hi.2.2
      have h3 : minCyclicIndex G = 3 := minCyclicIndex_eq_three_of_odd hnc hodd
        ⟨A.comap e'.toMonoidHom, isCyclic_of_surjective (⟨⟨fun x ↦ ⟨e' x.1, x.2⟩,
          fun y ↦ ⟨e'.symm y.1, by simp [y.2]⟩, fun x ↦ Subtype.ext (e'.symm_apply_apply x.1),
          fun y ↦ Subtype.ext (e'.apply_symm_apply y.1)⟩,
          fun _ _ ↦ Subtype.ext (map_mul e' _ _)⟩ : A.comap e'.toMonoidHom ≃* A).symm
          (MulEquiv.surjective _), by rw [Subgroup.index_comap_of_surjective _ e'.surjective,
          hAidx]⟩
      omega
    · have hi := IsPGroup.exists_isCyclic_index_eq_prime_modular Nat.prime_three hb
      have hnc : ¬ IsCyclic G := fun hc ↦ hi.2.1 (isCyclic_of_surjective e.toMonoidHom e.surjective)
      have hodd : Odd (Nat.card G) := by
        rw [Nat.card_congr e.toEquiv, hi.1]; exact Odd.pow (by decide)
      obtain ⟨A, _, hAidx⟩ := hi.2.2
      have h3 : minCyclicIndex G = 3 := minCyclicIndex_eq_three_of_odd hnc hodd
        ⟨A.comap e.toMonoidHom, isCyclic_of_surjective (⟨⟨fun x ↦ ⟨e x.1, x.2⟩,
          fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩, fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
          fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
          fun _ _ ↦ Subtype.ext (map_mul e _ _)⟩ : A.comap e.toMonoidHom ≃* A).symm
          (MulEquiv.surjective _), by rw [Subgroup.index_comap_of_surjective _ e.surjective,
          hAidx]⟩
      omega
    · obtain ⟨e⟩ := hE
      rw [minCyclicIndex_congr e, elemAbelian8_minCyclicIndex]; decide
  have hcases : (minCyclicIndex G = 2 ∨
      ((∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 2 ≤ b),
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
          SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∧
        minCyclicIndex G = 3 ∧ Group.normalizedElementOrderSum G ≤ 25 / 61) ∨
      ((∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∧
        minCyclicIndex G = 4 ∧ Group.normalizedElementOrderSum G ≤ 31 / 77) ∨
      ((∃ b : ℕ, 2 ≤ b ∧
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∧
        minCyclicIndex G = 3 ∧ Group.normalizedElementOrderSum G ≤ 25 / 61) ∨
      ((∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))) ∧
        minCyclicIndex G = 3 ∧ Group.normalizedElementOrderSum G ≤ 25 / 61) ∨
      (Nonempty (G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
        minCyclicIndex G = 4 ∧ Group.normalizedElementOrderSum G ≤ 31 / 77)) := by
    rcases h with h1 | h2
    · rw [inTable1_iff] at h1
      rcases h1 with ⟨a, b, ha, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
        ⟨b, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
        ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨m, hm, hodd, ⟨e⟩⟩
      · by_cases hb1 : b = 1
        · subst hb1
          left; rw [minCyclicIndex_congr e, table1_row1_minCyclicIndex ha le_rfl]; simp
        · have hb2 : 2 ≤ b := by omega
          right; left
          refine ⟨⟨a, b, ha, hb2, ⟨e⟩⟩, ?_, ?_⟩
          · rw [minCyclicIndex_congr e, table1_row1_minCyclicIndex ha hb,
              ite_eq_right_iff.mpr fun h ↦ absurd h hb1]
          · have p := table1_row1_props ha hb
            have hinv2 : 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) ≤ 1 / 3 := by
              have hmono := Nat.cyclicElementOrderSum_mono_dvd
                (Nat.pow_dvd_pow 2 ha) (pow_pos two_pos a)
              have hpos2 : (0 : ℚ) < Nat.cyclicElementOrderSum (2 ^ 1) := by norm_num
              have h21 : (Nat.cyclicElementOrderSum (2 ^ 1) : ℚ) = 3 := by norm_num
              rw [← h21]
              exact one_div_le_one_div_of_le hpos2 (by exact_mod_cast hmono)
            have hinv3 : 1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) ≤ 1 / 61 := by
              have hmono := Nat.cyclicElementOrderSum_mono_dvd
                (Nat.pow_dvd_pow 3 hb2) (pow_pos (by decide) b)
              have h32 : Nat.cyclicElementOrderSum (3 ^ 2) = 61 := by
                have := Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow 2; omega
              have hpos3 : (0 : ℚ) < Nat.cyclicElementOrderSum (3 ^ 2) := by rw [h32]; norm_num
              rw [show (61 : ℚ) = (Nat.cyclicElementOrderSum (3 ^ 2) : ℚ) by rw [h32]; norm_num]
              exact one_div_le_one_div_of_le hpos3 (by exact_mod_cast hmono)
            have hpos3 : (0 : ℚ) ≤ 1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) := by positivity
            rw [Group.normalizedElementOrderSum_congr e, p.2.2.1]
            nlinarith
      · left; exact minCyclicIndex_of_exists_two_sub (e.trans MulEquiv.prodComm)
          (IsPGroup.exists_isCyclic_index_eq_two_prod_two_pow ha).2.2
          (IsPGroup.exists_isCyclic_index_eq_two_prod_two_pow ha).2.1
      · left; exact minCyclicIndex_of_exists_two_sub e
          (IsPGroup.exists_isCyclic_index_eq_two_modular ha).2.2
          (IsPGroup.exists_isCyclic_index_eq_two_modular ha).2.1
      · left; rw [minCyclicIndex_congr e, splitMetacyclic_minCyclicIndex (by decide) (by decide) ha]
      · right; right; left
        refine ⟨⟨b, hb, ⟨e⟩⟩, minCyclicIndex_congr e ▸ v4Semidirect_minCyclicIndex hb, ?_⟩
        rw [Group.normalizedElementOrderSum_congr e]
        exact (table1_row5_props hb).2.2.2.2.1
      · left; rw [minCyclicIndex_congr e, splitMetacyclic_minCyclicIndex (by decide) (by decide) ha]
      · left; rw [minCyclicIndex_congr e, splitMetacyclic_minCyclicIndex (by decide) (by decide) ha]
      · left; rw [minCyclicIndex_congr e, table1_row8_minCyclicIndex ha]
      · left; rw [minCyclicIndex_congr e, table1_row9_minCyclicIndex ha]
      · right; right; right; left
        have hi := IsPGroup.exists_isCyclic_index_eq_prime_prod_pow Nat.prime_three hb
        have e' := e.trans MulEquiv.prodComm
        have hnc : ¬ IsCyclic G :=
          fun hc ↦ hi.2.1 (isCyclic_of_surjective e'.toMonoidHom e'.surjective)
        have hodd : Odd (Nat.card G) := by
          rw [Nat.card_congr e'.toEquiv, hi.1]; exact Odd.pow (by decide)
        obtain ⟨A, _, hAidx⟩ := hi.2.2
        have h3 : minCyclicIndex G = 3 := minCyclicIndex_eq_three_of_odd hnc hodd
          ⟨A.comap e'.toMonoidHom, isCyclic_of_surjective (⟨⟨fun x ↦ ⟨e' x.1, x.2⟩,
            fun y ↦ ⟨e'.symm y.1, by simp [y.2]⟩, fun x ↦ Subtype.ext (e'.symm_apply_apply x.1),
            fun y ↦ Subtype.ext (e'.apply_symm_apply y.1)⟩,
            fun _ _ ↦ Subtype.ext (map_mul e' _ _)⟩ : A.comap e'.toMonoidHom ≃* A).symm
            (MulEquiv.surjective _), by rw [Subgroup.index_comap_of_surjective _ e'.surjective,
            hAidx]⟩
        exact ⟨⟨b, hb, ⟨e⟩⟩, h3,
          Group.normalizedElementOrderSum_congr e ▸ (table1_row10_props hb).2.2.2.2⟩
      · right; right; right; right; left
        have hi := IsPGroup.exists_isCyclic_index_eq_prime_modular Nat.prime_three hb
        have hnc : ¬ IsCyclic G :=
          fun hc ↦ hi.2.1 (isCyclic_of_surjective e.toMonoidHom e.surjective)
        have hodd : Odd (Nat.card G) := by
          rw [Nat.card_congr e.toEquiv, hi.1]; exact Odd.pow (by decide)
        obtain ⟨A, _, hAidx⟩ := hi.2.2
        have h3 : minCyclicIndex G = 3 := minCyclicIndex_eq_three_of_odd hnc hodd
          ⟨A.comap e.toMonoidHom, isCyclic_of_surjective (⟨⟨fun x ↦ ⟨e x.1, x.2⟩,
            fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩, fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
            fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
            fun _ _ ↦ Subtype.ext (map_mul e _ _)⟩ : A.comap e.toMonoidHom ≃* A).symm
            (MulEquiv.surjective _), by rw [Subgroup.index_comap_of_surjective _ e.surjective,
            hAidx]⟩
        exact ⟨⟨b, hb, ⟨e⟩⟩, h3,
          (Group.normalizedElementOrderSum_congr e ▸ (table1_row11_props hb).2.2.2.2).trans
            (by norm_num)⟩
      · left; rw [minCyclicIndex_congr e, dihedral_minCyclicIndex (by omega)]
    · rw [inTable2_iff] at h2
      rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h
      · obtain ⟨e⟩ := h
        left; exact minCyclicIndex_of_exists_two_sub e
          (IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 3) (by decide)).2.2
          (IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 3) (by decide)).2.1
      · obtain ⟨e⟩ := h
        left; exact minCyclicIndex_of_exists_two_sub e
          (IsPGroup.exists_isCyclic_index_eq_two_dihedral (n := 3) (by decide)).2.2
          (IsPGroup.exists_isCyclic_index_eq_two_dihedral (n := 3) (by decide)).2.1
      · obtain ⟨e⟩ := h
        left; exact minCyclicIndex_of_exists_two_sub e
          (IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 4) (by decide)).2.2
          (IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 4) (by decide)).2.1
      · obtain ⟨e⟩ := h
        left; rw [minCyclicIndex_congr e, zmodSemidirectQuat_minCyclicIndex (by decide) (by decide)]
      · obtain ⟨e⟩ := h
        left
        have : Finite (SemidihedralGroup 0) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
        exact minCyclicIndex_of_exists_two_sub e
          (IsPGroup.exists_isCyclic_index_eq_two_semidihedral (n := 4) (by decide)).2.2
          (IsPGroup.exists_isCyclic_index_eq_two_semidihedral (n := 4) (by decide)).2.1
      · obtain ⟨e⟩ := h
        left; rw [minCyclicIndex_congr e, dihedral_minCyclicIndex (by decide)]
      · obtain ⟨e⟩ := h
        right; right; right; right; right
        refine ⟨⟨e⟩, minCyclicIndex_congr e ▸ elemAbelian8_minCyclicIndex, ?_⟩
        rw [Group.normalizedElementOrderSum_congr e, table2_row7_props.2.2.1]
        norm_num
      · obtain ⟨e⟩ := h
        left; rw [minCyclicIndex_congr e]
        exact splitMetacyclic_minCyclicIndex (m := 15) (a := 2) (by decide) (by decide) (by decide)
      · obtain ⟨e⟩ := h
        left; exact minCyclicIndex_of_exists_two_sub e
          (IsPGroup.exists_isCyclic_index_eq_two_dihedral (n := 4) (by decide)).2.2
          (IsPGroup.exists_isCyclic_index_eq_two_dihedral (n := 4) (by decide)).2.1
      · obtain ⟨e⟩ := h
        left; rw [minCyclicIndex_congr e]
        exact splitMetacyclic_minCyclicIndex (m := 11) (a := 2) (by decide) (by decide) (by decide)
      · obtain ⟨e⟩ := h
        left; rw [minCyclicIndex_congr e, zmodSemidirectQuat_minCyclicIndex (by decide) (by decide)]
      · obtain ⟨e⟩ := h
        left; exact minCyclicIndex_of_exists_two_sub e
          (IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 5) (by decide)).2.2
          (IsPGroup.exists_isCyclic_index_eq_two_quaternion (n := 5) (by decide)).2.1
      · obtain ⟨e⟩ := h
        left; rw [minCyclicIndex_congr e, dihedral_minCyclicIndex (by decide)]
  refine ⟨⟨?_, h4_imp⟩, ⟨?_, h2_imp⟩, ?_, ?_⟩
  · intro h4
    rcases hcases with h2 | ⟨_, h3, _⟩ | ⟨hV, _, _⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨hE, _, _⟩ <;>
      first | omega | exact Or.inl hV | exact Or.inr hE
  · intro h2
    rcases hcases with h2' | ⟨hR, _, _⟩ | ⟨hV, _, _⟩ | ⟨h10, _, _⟩ | ⟨h11, _, _⟩ | ⟨hE, _, _⟩
    · omega
    · exact Or.inl hR
    · exact Or.inr (Or.inl hV)
    · exact Or.inr (Or.inr (Or.inl h10))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h11)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hE)))
  · intro hgt2
    rcases hcases with h2' | ⟨_, _, hpsi⟩ | ⟨_, _, hpsi⟩ | ⟨_, _, hpsi⟩ | ⟨_, _, hpsi⟩ |
      ⟨_, _, hpsi⟩
    · omega
    · exact hpsi
    · linarith
    · exact hpsi
    · exact hpsi
    · linarith
  · intro h4
    rcases hcases with h2' | ⟨_, h3, _⟩ | ⟨_, _, hpsi⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, hpsi⟩
    · omega
    · omega
    · exact hpsi
    · omega
    · omega
    · exact hpsi

/-- **Erratum 2a disproof** (`Largesum.tex:216`): the prose remark claiming that among groups in
Tables 1 and 2, `minCyclicIndex G = 4` holds precisely for $(C_2 \times C_2) \rtimes C_{3^b}$, is
false, as $C_2 \times C_2 \times C_2$ (Table 2 Row 7) also belongs to Table 2 and satisfies
`minCyclicIndex = 4`. -/
theorem erratum_minCyclicIndex_eq_four_prose_false :
    ¬ (∀ (G : Type) [Group G] [Finite G], (InTable1 G ∨ InTable2 G) →
      (minCyclicIndex G = 4 ↔
        ∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb))) := by
  intro hall
  let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have htab : InTable1 G ∨ InTable2 G :=
    Or.inr ((inTable2_iff G).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨MulEquiv.refl G⟩))))))))
  obtain ⟨b, hb, ⟨e⟩⟩ := (hall G htab).mp elemAbelian8_minCyclicIndex
  have hG8 : Nat.card G = 8 := table2_row7_props.1
  have h8 : 8 = 4 * 3 ^ b :=
    hG8.symm.trans ((Nat.card_congr e.toEquiv).trans (v4Semidirect_nat_card hb))
  have h3dvd : 3 ∣ 8 := by
    rw [h8]
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 4
  omega

/-- **Erratum 2a sharp repair** (`Largesum.tex:216-217`): for every group $G$ in Table 1 or
Table 2, `minCyclicIndex G = 4` holds if and only if $G \simeq^* (C_2 \times C_2) \rtimes C_{3^b}$
($b \ge 1$) or $G \simeq^* C_2 \times C_2 \times C_2$; and among these groups the maximum value of
$\psi'$ is $31/77$ (attained at $(C_2 \times C_2) \rtimes C_3 \simeq^* A_4$). -/
theorem minCyclicIndex_eq_four_of_inTable_iff {G : Type*} [Group G] [Finite G]
    (h : InTable1 G ∨ InTable2 G) :
    (minCyclicIndex G = 4 ↔
      (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      Nonempty (G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (minCyclicIndex G = 4 → Group.normalizedElementOrderSum G ≤ 31 / 77) :=
  ⟨(table_minCyclicIndex_classify h).1, (table_minCyclicIndex_classify h).2.2.2⟩

/-- Witness of the $A_4 = (C_2 \times C_2) \rtimes C_3$ maximum $\psi' = 31/77$ among index-$4$
groups in Tables 1 and 2. -/
theorem minCyclicIndex_eq_four_max_witness :
    minCyclicIndex (V4SemidirectCyclic 1 le_rfl) = 4 ∧
      Group.normalizedElementOrderSum (V4SemidirectCyclic 1 le_rfl) = 31 / 77 := by
  refine ⟨v4Semidirect_minCyclicIndex le_rfl, ?_⟩
  have h := (table1_row5_props (b := 1) le_rfl).2.2.1
  have h3 : (Nat.cyclicElementOrderSum (3 ^ 1) : ℚ) = 7 := by norm_num
  rw [h, h3]
  norm_num

/-- **Erratum 2b disproof** (`Largesum.tex:218-219`): the prose remark claiming that among groups
in Tables 1 and 2, those without a cyclic subgroup of index $2$ are precisely the $3$-groups and
$C_{3^{b-1}} \times (C_3 \rtimes C_{2^a})$ ($b \ge 2, a \ge 1$), is false: both $C_2^3$ (Table 2
Row 7) and $(C_2 \times C_2) \rtimes C_{3^b}$ (Table 1 Row 5, e.g. $A_4$ at $b = 1$) also belong
to the tables yet have no cyclic subgroup of index $2$. -/
theorem erratum_no_index_two_prose_false :
    (¬ (∀ (G : Type) [Group G] [Finite G], (InTable1 G ∨ InTable2 G) →
      ((¬ ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2) ↔
        (∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 2 ≤ b),
          Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
            SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∨
        (∃ b : ℕ, 2 ≤ b ∧
          Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
        (∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3)))))) ∧
    (¬ ∃ C : Subgroup (V4SemidirectCyclic 1 le_rfl), IsCyclic C ∧ C.index = 2) ∧
    (¬ ∃ C : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2)), IsCyclic C ∧ C.index = 2) := by
  have : Finite (V4SemidirectCyclic 1 le_rfl) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hno_v4 : ¬ ∃ C : Subgroup (V4SemidirectCyclic 1 le_rfl), IsCyclic C ∧ C.index = 2 := by
    rintro ⟨C, _, hCidx⟩
    have h4 : minCyclicIndex (V4SemidirectCyclic 1 le_rfl) = 4 :=
      v4Semidirect_minCyclicIndex le_rfl
    have hle := minCyclicIndex_le_index (C := C)
    omega
  have hno_c23 : ¬ ∃ C : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2)), IsCyclic C ∧ C.index = 2 := by
    rintro ⟨C, _, hCidx⟩
    have h4 : minCyclicIndex (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2)) = 4 := elemAbelian8_minCyclicIndex
    have hle := minCyclicIndex_le_index (C := C)
    omega
  refine ⟨fun hall ↦ ?_, hno_v4, hno_c23⟩
  let G := V4SemidirectCyclic 1 le_rfl
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have htab : InTable1 G ∨ InTable2 G :=
    Or.inl ((inTable1_iff G).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨1, le_rfl, ⟨MulEquiv.refl G⟩⟩))))))
  have h12 : Nat.card G = 12 := v4Semidirect_nat_card le_rfl
  rcases (hall G htab).mp hno_v4 with ⟨a, b, ha, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩
  · have heq := h12.symm.trans ((Nat.card_congr e.toEquiv).trans (table1_row1_props ha
      (by omega : 1 ≤ b)).1)
    have h9dvd : 9 ∣ 12 := by
      rw [heq]
      have h3b : 3 ^ 2 ∣ 3 ^ b := Nat.pow_dvd_pow 3 hb
      exact dvd_mul_of_dvd_right (by simpa using h3b) (2 ^ a)
    omega
  · have heq := h12.symm.trans ((Nat.card_congr e.toEquiv).trans (table1_row10_props hb).1)
    have hodd : Odd 12 := heq ▸ Odd.pow (by decide)
    exact (by decide : ¬ Odd 12) hodd
  · have heq := h12.symm.trans ((Nat.card_congr e.toEquiv).trans (table1_row11_props hb).1)
    have hodd : Odd 12 := heq ▸ Odd.pow (by decide)
    exact (by decide : ¬ Odd 12) hodd

/-- Equivalence between `2 < minCyclicIndex G` and having no cyclic subgroup of index $2$ for any
non-cyclic finite group $G$. -/
theorem two_lt_minCyclicIndex_iff_not_exists_index_two {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) :
    2 < minCyclicIndex G ↔ ¬ ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2 := by
  have hge := two_le_minCyclicIndex_of_not_isCyclic hnc
  refine ⟨fun hgt ⟨C, _, hC2⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hle := minCyclicIndex_le_index (C := C)
    omega
  · obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
    have hne2 : minCyclicIndex G ≠ 2 := fun h2 ↦ hno ⟨C, hCcyc, hCidx.trans h2⟩
    omega

/-- **Erratum 2b sharp repair (`2 < minCyclicIndex G`)** (`Largesum.tex:218-220`): for every group
$G$ in Table 1 or Table 2, `2 < minCyclicIndex G` holds if and only if $G$ belongs to Row 1
($b \ge 2$), Row 5 ($(C_2 \times C_2) \rtimes C_{3^b}$), Row 10 ($C_{3^{b-1}} \times C_3$),
Row 11 ($M_{3^b}$), or Table 2 Row 7 ($C_2^3$); and among these groups $\psi'(G) \le 25/61$
(attained at $C_3 \times C_3$). -/
theorem two_lt_minCyclicIndex_of_inTable_iff {G : Type*} [Group G] [Finite G]
    (h : InTable1 G ∨ InTable2 G) :
    (2 < minCyclicIndex G ↔
      (∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 2 ≤ b),
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
          SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∨
      (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      (∃ b : ℕ, 2 ≤ b ∧
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
      (∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))) ∨
      Nonempty (G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (2 < minCyclicIndex G → Group.normalizedElementOrderSum G ≤ 25 / 61) :=
  ⟨(table_minCyclicIndex_classify h).2.1, (table_minCyclicIndex_classify h).2.2.1⟩

/-- **Erratum 2b sharp repair (no index-$2$ cyclic subgroup)** (`Largesum.tex:218-220`): exact
iff characterization of `¬ ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2` for groups in Tables 1
and 2, together with the sharp bound $\psi'(G) \le 25/61$. -/
theorem not_exists_isCyclic_index_two_of_inTable_iff {G : Type*} [Group G] [Finite G]
    (h : InTable1 G ∨ InTable2 G) :
    (¬ ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2) ↔
      (∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 2 ≤ b),
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
          SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∨
      (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      (∃ b : ℕ, 2 ≤ b ∧
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
      (∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))) ∨
      Nonempty (G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hZ : NoCyclicSylowInCenter G := by
    rcases h with h1 | h2
    · exact (table1_noCyclicSylowInCenter_and_gt_one_div_three h1).1
    · exact (table2_noCyclicSylowInCenter_and_gt_one_div_three h2).1
  have hnt : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    rcases h with h1 | h2
    · rw [inTable1_iff] at h1
      rcases h1 with ⟨a, b, ha, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
        ⟨b, hb, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩ |
        ⟨b, hb, ⟨e⟩⟩ | ⟨b, hb, ⟨e⟩⟩ | ⟨m, hm, hodd, ⟨e⟩⟩
      · rw [Nat.card_congr e.toEquiv, (table1_row1_props ha hb).1]
        have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
        have h3b : 3 ≤ 3 ^ b := Nat.le_self_pow (by omega) 3
        nlinarith
      · rw [Nat.card_congr e.toEquiv, (table1_row2_props ha).1]
        have h2a : 4 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
        omega
      · rw [Nat.card_congr e.toEquiv, (table1_row3_props ha).1]
        have h2a : 16 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
        omega
      · rw [Nat.card_congr e.toEquiv, (table1_row4_props ha).1]
        have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
        nlinarith
      · rw [Nat.card_congr e.toEquiv, (table1_row5_props hb).1]
        have h3b : 3 ≤ 3 ^ b := Nat.le_self_pow (by omega) 3
        nlinarith
      · rw [Nat.card_congr e.toEquiv, (table1_row6_props ha).1]
        have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
        nlinarith
      · rw [Nat.card_congr e.toEquiv, (table1_row7_props ha).1]
        have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
        nlinarith
      · rw [Nat.card_congr e.toEquiv, (table1_row8_props ha).1]
        have h2a : 4 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
        omega
      · rw [Nat.card_congr e.toEquiv, (table1_row9_props ha).1]
        have h2a : 16 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
        omega
      · rw [Nat.card_congr e.toEquiv, (table1_row10_props hb).1]
        have h3b : 9 ≤ 3 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hb
        omega
      · rw [Nat.card_congr e.toEquiv, (table1_row11_props hb).1]
        have h3b : 27 ≤ 3 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hb
        omega
      · rw [Nat.card_congr e.toEquiv, (table1_row12_props hm hodd).1]; omega
    · rw [inTable2_iff] at h2
      rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row1_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row2_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row3_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row4_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row5_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row6_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row7_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row8_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row9_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row10_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row11_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row12_props.1]; decide
      · obtain ⟨e⟩ := h; rw [Nat.card_congr e.toEquiv, table2_row13_props.1]; decide
  exact (two_lt_minCyclicIndex_iff_not_exists_index_two
    (not_isCyclic_of_noCyclicSylowInCenter hZ)).symm.trans
    (two_lt_minCyclicIndex_of_inTable_iff h).1

/-- **Important corollary** (`Largesum.tex:66-67`): every finite group $G$ satisfying
$\psi'(G) \ge 1/3$ contains a cyclic subgroup of index at most $4$. -/
theorem minCyclicIndex_le_four_of_ge_one_div_three (G : Type*) [Group G] [Finite G]
    (hle : 1 / 3 ≤ Group.normalizedElementOrderSum G) :
    minCyclicIndex G ≤ 4 ∧ ∃ C : Subgroup G, IsCyclic C ∧ C.index ≤ 4 := by
  have hle4 : minCyclicIndex G ≤ 4 := by
    rcases exists_table_of_ge_one_div_three G hle with
      hcyc | ⟨G₀, _, _, m, hm0, hcop, _, _, htab, ⟨e⟩, _⟩
    · rw [(minCyclicIndex_eq_one_iff G).mpr hcyc]; decide
    · rw [minCyclicIndex_congr e, minCyclicIndex_prod_zmod_coprime hm0 hcop]
      rcases htab with h1 | h2
      · exact minCyclicIndex_inTable1_le_four h1
      · exact minCyclicIndex_inTable2_le_four h2
  obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  exact ⟨hle4, C, hCcyc, hCidx ▸ hle4⟩

/-- **Corollary 1, part 1** (`Largesum.tex:223`): for any finite group $G$, if $\psi'(G) > 25/61$,
then $G$ contains a cyclic subgroup of index at most $2$. -/
theorem minCyclicIndex_le_two_of_gt_twentyfive_div_sixtyone (G : Type*) [Group G] [Finite G]
    (hgt : 25 / 61 < Group.normalizedElementOrderSum G) :
    minCyclicIndex G ≤ 2 ∧ ∃ C : Subgroup G, IsCyclic C ∧ C.index ≤ 2 := by
  have hle2 : minCyclicIndex G ≤ 2 := by
    rcases exists_table_of_ge_one_div_three G (by linarith) with
      hcyc | ⟨G₀, _, _, m, hm0, hcop, _, _, htab, ⟨e⟩, hpsi⟩
    · rw [(minCyclicIndex_eq_one_iff G).mpr hcyc]; decide
    · rw [minCyclicIndex_congr e, minCyclicIndex_prod_zmod_coprime hm0 hcop]
      by_contra hgt2
      have hpsi0 := (two_lt_minCyclicIndex_of_inTable_iff htab).2 (by omega)
      linarith
  obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  exact ⟨hle2, C, hCcyc, hCidx ▸ hle2⟩

/-- **Corollary 1, part 2** (`Largesum.tex:224`): for any finite group $G$, if $\psi'(G) > 31/77$,
then $G$ contains a cyclic subgroup of index at most $3$. -/
theorem minCyclicIndex_le_three_of_gt_thirtyone_div_seventyseven (G : Type*) [Group G] [Finite G]
    (hgt : 31 / 77 < Group.normalizedElementOrderSum G) :
    minCyclicIndex G ≤ 3 ∧ ∃ C : Subgroup G, IsCyclic C ∧ C.index ≤ 3 := by
  have hle3 : minCyclicIndex G ≤ 3 := by
    rcases exists_table_of_ge_one_div_three G (by linarith) with
      hcyc | ⟨G₀, _, _, m, hm0, hcop, _, _, htab, ⟨e⟩, hpsi⟩
    · rw [(minCyclicIndex_eq_one_iff G).mpr hcyc]; decide
    · rw [minCyclicIndex_congr e, minCyclicIndex_prod_zmod_coprime hm0 hcop]
      have h4 : minCyclicIndex G₀ ≤ 4 := by
        rcases htab with h1 | h2
        · exact minCyclicIndex_inTable1_le_four h1
        · exact minCyclicIndex_inTable2_le_four h2
      by_contra hgt3
      have h4eq : minCyclicIndex G₀ = 4 := by omega
      have hpsi0 := (minCyclicIndex_eq_four_of_inTable_iff htab).2 h4eq
      linarith
  obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  exact ⟨hle3, C, hCcyc, hCidx ▸ hle3⟩

end ErrataAndCorollaryOne

end Papers.arxiv_2610_27846
