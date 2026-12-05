/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05396.Partitions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Section 3 Bijections and Recurrences for `\mathbb{B}_{n,r}` and `\mathbb{B}_n`

Formalization of the remaining Section 3 bijections and Theorem `\label{mainTheorem}` (lines
882–1144) of Reginald Koo and Zhenheng Li, *Enumeration of Upper Triangular Symplectic Renner
Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Bijections and cardinalities for `Y_{n,r}^1`, `Y_{n,r}^2`, `Y_{n,r}^3`, and `Y_{n,r}^4`**:
  `yRank1Equiv`, `card_yRank1`, `yRank2Equiv`, `card_yRank2`, `yRank3Equiv`, `card_yRank3`,
  `yDomFiber`, `yDomFiber_def`, `mem_yDomFiber_iff`, `card_yDomFiber_of_mem`, `card_yDomFiber`,
  `yRank4Equiv`, `yRank4_eq_empty_of_le_one`, `card_yRank4`, `card_yRank_eq_rec`.
- **Main recurrences**:
  `mainTheorem_part1`, `mainTheorem_part1_int`, `sympTotalCount_pos`, `two_le_sympTotalCount`,
  `mainTheorem_part2_int`, `mainTheorem_part2`, `mainTheorem_part3`,
  `card_upperTriangularSymplecticMonoid_eq_rec`.

## Source correspondence

- Lines 996–1112: `yRank1Equiv`, `yRank2Equiv`, `yRank3Equiv`, `yDomFiber`, `yRank4Equiv`,
  and equations `(2)`–`(6)` (`card_yRank1`–`card_yRank4`, `card_yRank_eq_rec`).
- Theorem `\label{mainTheorem}` (lines 882–889, 1113–1144):
  - part 1): `mainTheorem_part1`, `mainTheorem_part1_int`;
  - part 2): `mainTheorem_part2`, `mainTheorem_part2_int`;
  - part 3): `mainTheorem_part3`, `card_upperTriangularSymplecticMonoid_eq_rec`.
  (The numerical table for `n = 1, …, 7` on lines 1145–1161 is verified in
  `GeneratingFunctions.lean`.)

## Formalization Notes

None (the formal statements match the compiled `.tex`; proof-level display typos in Section 3 are
recorded in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2610_05396

open scoped Nat RookMonoid

/-! ### 1. Bijections and cardinalities for `Y_{n,r}^1`, `Y_{n,r}^2`, and `Y_{n,r}^3` -/

/-- Equivalence `Y_{n,r}^1 ≃ X_{n,r}^3` via `RookMonoid.antiTranspose` for `1 ≤ n` and `r ≤ n`
(lines 996–1013). -/
def yRank1Equiv {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) : yRank1 hn r ≃ xRank3 hn r where
  toFun f := ⟨f.1.antiTranspose, by
    obtain ⟨hfr, h0⟩ := (mem_yRank1_iff hn).mp f.2
    have h0_dom : (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.1.dom := RookMonoid.mem_dom_iff.mpr ⟨_, h0⟩
    have hlast_not_dom : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.1.dom :=
      rev_notMem_dom_of_mem_dom hn hr hfr h0_dom
    rw [mem_xRank3_iff, mem_upperTriangularSymplecticRank_antiTranspose_iff,
      RookMonoid.ran_antiTranspose, RookMonoid.apply_antiTranspose_eq_some_iff]
    refine ⟨hfr, ?_, ?_⟩
    · simp only [Finset.mem_image]
      rintro ⟨j, hj, hjrev⟩
      exact hlast_not_dom ((Fin.rev_eq_iff.mp hjrev).symm ▸ hj)
    · simpa [Fin.rev_rev] using h0⟩
  invFun g := ⟨g.1.antiTranspose, by
    obtain ⟨hgr, _, hlast⟩ := (mem_xRank3_iff hn).mp g.2
    rw [mem_yRank1_iff, mem_upperTriangularSymplecticRank_antiTranspose_iff,
      RookMonoid.apply_antiTranspose_eq_some_iff]
    exact ⟨hgr, by simpa [Fin.rev_rev] using hlast⟩⟩
  left_inv f := Subtype.ext (RookMonoid.antiTranspose_antiTranspose f.1)
  right_inv g := Subtype.ext (RookMonoid.antiTranspose_antiTranspose g.1)

/-- Cardinality `|Y_{n,r}^1| = b_{n-1, r-1}` (`0` at `r = 0`) for `1 ≤ n` and `r ≤ n`
(equation `(2)`, line 1012). -/
theorem card_yRank1 {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (yRank1 hn r).card = if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0 := by
  rw [← Fintype.card_coe (yRank1 hn r), Fintype.card_congr (yRank1Equiv hn hr),
    Fintype.card_coe, card_xRank3 hn hr]

/-- Equivalence `Y_{n,r}^2 ≃ Z_{n,r}` via `RookMonoid.antiTranspose` for `1 ≤ n`
(lines 1015–1036). -/
def yRank2Equiv {n r : ℕ} (hn : 1 ≤ n) : yRank2 hn r ≃ zRank hn r where
  toFun f := ⟨f.1.antiTranspose, by
    obtain ⟨hfr, ⟨i, hi0, hilast, hi⟩, hlast_not_dom⟩ := (mem_yRank2_iff hn).mp f.2
    rw [mem_zRank_iff, mem_upperTriangularSymplecticRank_antiTranspose_iff,
      RookMonoid.ran_antiTranspose]
    refine ⟨hfr, ?_, ⟨Fin.rev i, Fin.rev_ne_iff.mpr hilast, ?_, ?_⟩⟩
    · simp only [Finset.mem_image]
      rintro ⟨x, hx, hxrev⟩
      exact hlast_not_dom ((Fin.rev_eq_iff.mp hxrev).symm ▸ hx)
    · exact fun h ↦ hi0 (Fin.rev_injective h)
    · rw [RookMonoid.apply_antiTranspose_eq_some_iff, Fin.rev_rev, Fin.rev_rev]
      exact hi⟩
  invFun g := ⟨g.1.antiTranspose, by
    obtain ⟨hgr, h0r, ⟨j, hj0, hjlast, hj⟩⟩ := (mem_zRank_iff hn).mp g.2
    rw [mem_yRank2_iff, mem_upperTriangularSymplecticRank_antiTranspose_iff,
      RookMonoid.dom_antiTranspose]
    refine ⟨hgr, ⟨Fin.rev j, Fin.rev_ne_iff.mpr hjlast, ?_, ?_⟩, ?_⟩
    · exact fun h ↦ hj0 (Fin.rev_injective h)
    · rw [RookMonoid.apply_antiTranspose_eq_some_iff, Fin.rev_rev]
      exact hj
    · simp only [Finset.mem_image]
      rintro ⟨y, hy, hyrev⟩
      have hy0 : y = ⟨0, by omega⟩ := by
        simpa [Fin.rev_rev] using congrArg Fin.rev hyrev
      exact h0r (hy0 ▸ hy)⟩
  left_inv f := Subtype.ext (RookMonoid.antiTranspose_antiTranspose f.1)
  right_inv g := Subtype.ext (RookMonoid.antiTranspose_antiTranspose g.1)

/-- Cardinality `|Y_{n,r}^2| = (2n - 2r) b_{n-1, r-1}` (`0` at `r = 0`) for `1 ≤ n` and `r ≤ n`
(equation `(3)`, line 1034). -/
theorem card_yRank2 {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (yRank2 hn r).card =
      (2 * n - 2 * r) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) := by
  rw [← Fintype.card_coe (yRank2 hn r), Fintype.card_congr (yRank2Equiv hn),
    Fintype.card_coe, card_zRank hn hr]

private theorem mem_yRank3_interior_lifts {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {f : RookMonoid (2 * n)} (hf : f ∈ yRank3 hn r) :
    (restrictInterior hn f).dom = tauMap hn (f.dom.erase (Fin.rev ⟨0, by omega⟩)) ∧
      (restrictInterior hn f).ran = tauMap hn (f.ran.erase ⟨0, by omega⟩) ∧
      tauLift hn (restrictInterior hn f).dom = f.dom.erase (Fin.rev ⟨0, by omega⟩) ∧
      tauLift hn (restrictInterior hn f).ran = f.ran.erase ⟨0, by omega⟩ ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran ∧
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom ∧
      (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran := by
  obtain ⟨hfr, hlast⟩ := (mem_yRank3_iff hn).mp hf
  have hmem := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
  have hut := (mem_upperTriangularSymplecticMonoid_iff.mp hmem).2
  have hlast_dom : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom :=
    RookMonoid.mem_dom_iff.mpr ⟨_, hlast⟩
  have h0_ran : (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran :=
    RookMonoid.mem_ran_iff.mpr ⟨_, hlast⟩
  have h0_not_dom : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom := by
    have h := rev_notMem_dom_of_mem_dom hn hr hfr hlast_dom
    simpa [Fin.rev_rev] using h
  have hlast_not_ran : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran :=
    rev_notMem_ran_of_mem_ran hn hr hfr h0_ran
  have hdom : (restrictInterior hn f).dom =
      tauMap hn (f.dom.erase (Fin.rev ⟨0, by omega⟩)) := by
    ext x
    rw [mem_dom_restrictInterior_iff hn hut, mem_tauMap, Finset.mem_erase]
    exact ⟨fun ⟨hxd, _⟩ ↦ ⟨interiorEmbed_ne_rev_zero hn x, hxd⟩,
      fun ⟨hne, hxd⟩ ↦
        ⟨hxd, fun heq ↦ hne (RookMonoid.apply_inj heq hlast)⟩⟩
  have hran : (restrictInterior hn f).ran = tauMap hn (f.ran.erase ⟨0, by omega⟩) := by
    ext y
    rw [mem_ran_restrictInterior_iff hn hut, mem_tauMap, Finset.mem_erase]
    exact ⟨fun ⟨hyr, _⟩ ↦ ⟨interiorEmbed_ne_zero hn y, hyr⟩,
      fun ⟨hne, hyr⟩ ↦ ⟨hyr, fun heq ↦ hne (Option.some.inj (hlast.symm.trans heq)).symm⟩⟩
  have h0_dom_e : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom.erase (Fin.rev ⟨0, by omega⟩) :=
    fun h ↦ h0_not_dom (Finset.mem_of_mem_erase h)
  have hlast_ran_e : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran.erase ⟨0, by omega⟩ :=
    fun h ↦ hlast_not_ran (Finset.mem_of_mem_erase h)
  exact ⟨hdom, hran,
    hdom ▸ tauLift_tauMap_of_subset hn h0_dom_e (Finset.notMem_erase _ _),
    hran ▸ tauLift_tauMap_of_subset hn (Finset.notMem_erase _ _) hlast_ran_e,
    h0_not_dom, hlast_not_ran, hlast_dom, h0_ran⟩

/-- Equivalence `Y_{n,r}^3 ≃ \mathbb{B}_{n-1, r-1}` for `1 ≤ n` and `1 ≤ r ≤ n`
(lines 1038–1053). -/
def yRank3Equiv {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    yRank3 hn r ≃ upperTriangularSymplecticRank (n - 1) (r - 1) where
  toFun f := ⟨restrictInterior hn f.1, by
    obtain ⟨_, _, hDl, hRl, h0d, hlastr, hlastd, _⟩ :=
      mem_yRank3_interior_lifts hn hrn f.2
    obtain ⟨hfr, _⟩ := (mem_yRank3_iff hn).mp f.2
    have hm := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
    have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
    have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn hrn hfr
    have hcd : (f.1.dom.erase (Fin.rev ⟨0, by omega⟩)).card = r - 1 := by
      rw [Finset.card_erase_of_mem hlastd, hcard]
    exact restrictInterior_mem_rank_of_lifts hn (mem_upperTriangularSymplecticMonoid_iff.mp hm).2
      hprop (mem_upperTriangularSymplecticMonoid_iff.mp hm).1
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      hcd hDl hRl (fun h ↦ h0d (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)
      (Finset.notMem_erase _ _) (fun h ↦ hlastr (Finset.mem_of_mem_erase h))⟩
  invFun g :=
    let base := embedInterior hn g.1
    let row : Fin (2 * n) := ⟨0, by omega⟩
    let col : Fin (2 * n) := Fin.rev ⟨0, by omega⟩
    have hrow : row ∉ base.ran := by rw [ran_embedInterior]; exact zero_notMem_tauLift hn _
    have hcol : col ∉ base.dom := by rw [dom_embedInterior]; exact rev_zero_notMem_tauLift hn _
    ⟨base.insertPair row col hrow hcol, by
      have hk : r - 1 ≤ n - 1 := by omega
      have hD_adm := isProperAdmissible_tauLift_dom_of_le hn hk g.2
      have hR_adm := isProperAdmissible_tauLift_ran_of_le hn hk g.2
      have hut : g.1.IsUpperTriangular :=
        (mem_upperTriangularSymplecticMonoid_iff.mp
          (mem_upperTriangularSymplecticRank_iff.mp g.2).1).2
      have hut' : (base.insertPair row col hrow hcol).IsUpperTriangular :=
        (isUpperTriangular_insertPair_iff base row col hrow hcol).mpr
          ⟨Fin.mk_le_mk.mpr (Nat.zero_le _),
            (isUpperTriangular_embedInterior_iff hn g.1).mpr hut⟩
      have hD' : IsProperAdmissible (base.insertPair row col hrow hcol).dom := by
        rw [dom_insertPair, dom_embedInterior]
        exact hD_adm.insert (even_two_mul n)
          (by rw [Fin.rev_rev]; exact zero_notMem_tauLift hn _)
      have hR' : IsProperAdmissible (base.insertPair row col hrow hcol).ran := by
        rw [ran_insertPair, ran_embedInterior]
        exact hR_adm.insert (even_two_mul n) (rev_zero_notMem_tauLift hn _)
      have hcard : (base.insertPair row col hrow hcol).dom.card = r := by
        rw [dom_insertPair, Finset.card_insert_of_notMem hcol, dom_embedInterior, card_tauLift,
          (mem_upperTriangularSymplecticRank_iff.mp g.2).2]
        omega
      have hmem := mem_upperTriangularSymplecticRank_of_boundary hut' hD' hR' hcard
      rw [mem_yRank3_iff]
      exact ⟨hmem, by simp [row, col]⟩⟩
  left_inv f := by
    obtain ⟨_, _, _, _, h0d, hlastr, _, _⟩ := mem_yRank3_interior_lifts hn hrn f.2
    obtain ⟨_, hlast⟩ := (mem_yRank3_iff hn).mp f.2
    apply Subtype.ext
    apply RookMonoid.ext
    intro col
    dsimp only
    rw [apply_insertPair]
    split_ifs with hcl
    · exact hcl ▸ hlast.symm
    · by_cases hc0 : col = ⟨0, by omega⟩
      · subst hc0
        rw [apply_embedInterior_zero]
        exact (RookMonoid.apply_eq_none_iff_notMem_dom.mpr h0d).symm
      · exact apply_embedInterior_restrictInterior_eq hn f.1 col hc0 hcl fun row hrow ↦
          ⟨fun h ↦ hcl (RookMonoid.apply_inj hrow (h ▸ hlast)),
           fun h ↦ hlastr (RookMonoid.mem_ran_iff.mpr ⟨col, h ▸ hrow⟩)⟩
  right_inv g := Subtype.ext (by
    dsimp only
    rw [restrictInterior_insertPair hn _ _ _ _ _ (Or.inl (Or.inl rfl)),
      restrictInterior_embedInterior])

/-- Cardinality `|Y_{n,r}^3| = b_{n-1, r-1}` (`0` at `r = 0`) for `1 ≤ n` and `r ≤ n`
(equation `(4)`, line 1052). -/
theorem card_yRank3 {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (yRank3 hn r).card = if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0 := by
  split_ifs with hr1
  · rw [← Fintype.card_coe (yRank3 hn r), Fintype.card_congr (yRank3Equiv hn hr1 hr),
      Fintype.card_coe, sympRankCount_of_le (by omega)]
  · obtain rfl : r = 0 := by omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨hfr, hlast⟩ := (mem_yRank3_iff hn).mp hf
    have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
    have hpos : 0 < f.dom.card := Finset.card_pos.mpr ⟨_, RookMonoid.mem_dom_iff.mpr ⟨_, hlast⟩⟩
    omega

/-! ### 2. Fiber `E(g)`, bijection for `Y_{n,r}^4`, and total `|Y_{n,r}|` -/

/-- Available interior domain choices `E(g)` for `g : RookMonoid (2 * (n - 1))` avoiding `0`,
`Fin.rev 0`, `tauLift hn g.dom`, and its reflection (line 1085). -/
@[expose]
def yDomFiber {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦
    i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
      i ∉ tauLift hn g.dom ∧ Fin.rev i ∉ tauLift hn g.dom

/-- Definitional characterization of `yDomFiber`. -/
theorem yDomFiber_def {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) :
    yDomFiber hn g = Finset.univ.filter fun i ↦
      i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
        i ∉ tauLift hn g.dom ∧ Fin.rev i ∉ tauLift hn g.dom :=
  rfl

/-- Membership characterization for `yDomFiber`. -/
@[simp, grind =]
theorem mem_yDomFiber_iff {n : ℕ} (hn : 1 ≤ n) {g : RookMonoid (2 * (n - 1))}
    {i : Fin (2 * n)} :
    i ∈ yDomFiber hn g ↔
      i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
        i ∉ tauLift hn g.dom ∧ Fin.rev i ∉ tauLift hn g.dom := by
  simp [yDomFiber_def]

/-- Cardinality of `yDomFiber hn g` equals `2 * n - 2 - 2 * k` for `g ∈ \mathbb{B}_{n-1, k}`
with `k ≤ n - 1` (`2 ≤ n`). -/
theorem card_yDomFiber_of_mem {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1)
    {g : RookMonoid (2 * (n - 1))} (hg : g ∈ upperTriangularSymplecticRank (n - 1) k) :
    (yDomFiber (by omega : 1 ≤ n) g).card = 2 * n - 2 - 2 * k := by
  have hprop := isProper_of_mem_upperTriangularSymplecticRank_le (by omega) hk hg
  have hg_dom : IsProperAdmissible g.dom := ((mem_upperTriangularSymplecticMonoid_of_isProper_iff
    hprop).mp (mem_upperTriangularSymplecticRank_iff.mp hg).1).1
  have hcard : g.dom.card = k := (mem_upperTriangularSymplecticRank_iff.mp hg).2
  rw [yDomFiber_def]
  exact card_interior_sdiff_tauLift hn hg_dom hcard

/-- Cardinality of `yDomFiber hn g` is `2 * (n - r + 1)` when `2 ≤ r ≤ n` and
`g ∈ \mathbb{B}_{n-1, r-2}`. -/
theorem card_yDomFiber {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n)
    {g : RookMonoid (2 * (n - 1))} (hg : g ∈ upperTriangularSymplecticRank (n - 1) (r - 2)) :
    (yDomFiber (by omega : 1 ≤ n) g).card = 2 * (n - r + 1) := by
  have hn2 : 2 ≤ n := by omega
  rw [card_yDomFiber_of_mem hn2 (by omega : r - 2 ≤ n - 1) hg]
  omega

private theorem mem_yRank4_interior_lifts {n r : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n)
    {f : RookMonoid (2 * n)} (hf : f ∈ yRank4 hn r) :
    ∃ i j : Fin (2 * n), i ≠ ⟨0, by omega⟩ ∧ i ≠ Fin.rev ⟨0, by omega⟩ ∧
      j ≠ ⟨0, by omega⟩ ∧ j ≠ Fin.rev ⟨0, by omega⟩ ∧
      f.apply i = some ⟨0, by omega⟩ ∧ f.apply (Fin.rev ⟨0, by omega⟩) = some j ∧
      (restrictInterior hn f).dom =
        tauMap hn ((f.dom.erase i).erase (Fin.rev ⟨0, by omega⟩)) ∧
      (restrictInterior hn f).ran =
        tauMap hn ((f.ran.erase j).erase ⟨0, by omega⟩) ∧
      tauLift hn (restrictInterior hn f).dom =
        (f.dom.erase i).erase (Fin.rev ⟨0, by omega⟩) ∧
      tauLift hn (restrictInterior hn f).ran =
        (f.ran.erase j).erase ⟨0, by omega⟩ ∧
      i ∈ yDomFiber hn (restrictInterior hn f) ∧
      j ∈ zFiber hn (restrictInterior hn f) ∧
      i ∈ f.dom ∧ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom ∧
      j ∈ f.ran ∧ (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran := by
  obtain ⟨hfr, i, j, hi0, hilast, hj0, hjlast, hi, hj⟩ := (mem_yRank4_iff hn).mp hf
  have hmem := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
  have hut := (mem_upperTriangularSymplecticMonoid_iff.mp hmem).2
  have hi_dom : i ∈ f.dom := RookMonoid.mem_dom_iff.mpr ⟨_, hi⟩
  have hlast_dom : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom :=
    RookMonoid.mem_dom_iff.mpr ⟨_, hj⟩
  have hj_ran : j ∈ f.ran := RookMonoid.mem_ran_iff.mpr ⟨_, hj⟩
  have h0_ran : (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.ran := RookMonoid.mem_ran_iff.mpr ⟨_, hi⟩
  have h0_not_dom : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.dom := by
    have h := rev_notMem_dom_of_mem_dom hn hrn hfr hlast_dom
    simpa [Fin.rev_rev] using h
  have hlast_not_ran : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.ran :=
    rev_notMem_ran_of_mem_ran hn hrn hfr h0_ran
  have hdom : (restrictInterior hn f).dom =
      tauMap hn ((f.dom.erase i).erase (Fin.rev ⟨0, by omega⟩)) := by
    ext x
    rw [mem_dom_restrictInterior_iff hn hut, mem_tauMap, Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun ⟨hxd, hne0⟩ ↦
        ⟨interiorEmbed_ne_rev_zero hn x, fun hxi ↦ hne0 (hxi ▸ hi), hxd⟩,
      fun ⟨_, hxi, hxd⟩ ↦ ⟨hxd, fun heq ↦ hxi (RookMonoid.apply_inj heq hi)⟩⟩
  have hran : (restrictInterior hn f).ran =
      tauMap hn ((f.ran.erase j).erase ⟨0, by omega⟩) := by
    ext y
    rw [mem_ran_restrictInterior_iff hn hut, mem_tauMap, Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun ⟨hyr, hnej⟩ ↦
        ⟨interiorEmbed_ne_zero hn y, fun hyj ↦ hnej (hyj ▸ hj), hyr⟩,
      fun ⟨_, hyj, hyr⟩ ↦ ⟨hyr, fun heq ↦ hyj (Option.some.inj (hj.symm.trans heq)).symm⟩⟩
  have h0de : (⟨0, by omega⟩ : Fin (2 * n)) ∉ (f.dom.erase i).erase (Fin.rev ⟨0, by omega⟩) :=
    fun h ↦ h0_not_dom (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hlastre :
      Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ (f.ran.erase j).erase ⟨0, by omega⟩ :=
    fun h ↦ hlast_not_ran (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hDl : tauLift hn (restrictInterior hn f).dom =
      (f.dom.erase i).erase (Fin.rev ⟨0, by omega⟩) :=
    hdom ▸ tauLift_tauMap_of_subset hn h0de (Finset.notMem_erase _ _)
  have hRl : tauLift hn (restrictInterior hn f).ran =
      (f.ran.erase j).erase ⟨0, by omega⟩ :=
    hran ▸ tauLift_tauMap_of_subset hn (Finset.notMem_erase _ _) hlastre
  have hi_y : i ∈ yDomFiber hn (restrictInterior hn f) := by
    rw [mem_yDomFiber_iff, hDl]
    refine ⟨hi0, hilast, fun h ↦ Finset.notMem_erase i f.dom (Finset.mem_of_mem_erase h), ?_⟩
    intro hrev
    exact rev_notMem_dom_of_mem_dom hn hrn hfr hi_dom
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrev))
  have hj_z : j ∈ zFiber hn (restrictInterior hn f) := by
    rw [mem_zFiber_iff, hRl]
    refine ⟨hj0, hjlast, fun h ↦ Finset.notMem_erase j f.ran (Finset.mem_of_mem_erase h), ?_⟩
    intro hrev
    exact rev_notMem_ran_of_mem_ran hn hrn hfr hj_ran
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrev))
  exact ⟨i, j, hi0, hilast, hj0, hjlast, hi, hj, hdom, hran, hDl, hRl,
    hi_y, hj_z, hi_dom, hlast_dom, hj_ran, h0_ran⟩

private theorem card_erase_two_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {a b : α} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    ((s.erase a).erase b).card = s.card - 2 := by
  have hbm : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [Finset.card_erase_of_mem hbm, Finset.card_erase_of_mem ha]
  omega

private lemma prod_subtype_heq_of_pred_eq {α β : Type*} {P P' : α → Prop} {Q Q' : β → Prop}
    (hP : P = P') (hQ : Q = Q') {a₁ : {x // P x}} {a₂ : {x // P' x}}
    {b₁ : {y // Q y}} {b₂ : {y // Q' y}} (ha : a₁.1 = a₂.1) (hb : b₁.1 = b₂.1) :
    HEq (a₁, b₁) (a₂, b₂) := by
  subst hP hQ
  exact heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

private def yRank4GetI {n r : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) (f : yRank4 hn r) : Fin (2 * n) :=
  (f.1.partialInv.apply ⟨0, by omega⟩).get (by
    rcases mem_yRank4_interior_lifts hn hrn f.2 with ⟨i, _, _, _, _, _, hi, _⟩
    simp [RookMonoid.apply_partialInv_eq_some_iff.mpr hi])

private def yRank4GetJ {n r : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) (f : yRank4 hn r) : Fin (2 * n) :=
  (f.1.apply (Fin.rev ⟨0, by omega⟩)).get (by
    rcases mem_yRank4_interior_lifts hn hrn f.2 with ⟨_, _, _, _, _, _, _, hj, _⟩
    simp [hj])

private lemma yRank4GetI_eq {n r : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) (f : yRank4 hn r)
    {i : Fin (2 * n)} (hi : f.1.apply i = some ⟨0, by omega⟩) :
    yRank4GetI hn hrn f = i := by
  simp [yRank4GetI, RookMonoid.apply_partialInv_eq_some_iff.mpr hi]

private lemma yRank4GetJ_eq {n r : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) (f : yRank4 hn r)
    {j : Fin (2 * n)} (hj : f.1.apply (Fin.rev ⟨0, by omega⟩) = some j) :
    yRank4GetJ hn hrn f = j := by
  simp [yRank4GetJ, hj]

private lemma yRank4GetI_mem {n r : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) (f : yRank4 hn r) :
    yRank4GetI hn hrn f ∈ yDomFiber hn (restrictInterior hn f.1) := by
  rcases mem_yRank4_interior_lifts hn hrn f.2 with ⟨i, _, _, _, _, _, hi, _, _, _, _, _, hiy, _⟩
  rwa [yRank4GetI_eq hn hrn f hi]

private lemma yRank4GetJ_mem {n r : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) (f : yRank4 hn r) :
    yRank4GetJ hn hrn f ∈ zFiber hn (restrictInterior hn f.1) := by
  rcases mem_yRank4_interior_lifts hn hrn f.2 with
    ⟨_, j, _, _, _, _, _, hj, _, _, _, _, _, hjz, _⟩
  rwa [yRank4GetJ_eq hn hrn f hj]

private lemma yRank4_restrictInterior_mem {n r : ℕ} (hn1 : 1 ≤ n) (hrn : r ≤ n)
    (f : yRank4 hn1 r) :
    restrictInterior hn1 f.1 ∈ upperTriangularSymplecticRank (n - 1) (r - 2) := by
  rcases mem_yRank4_interior_lifts hn1 hrn f.2 with
    ⟨i, _, _, hilast, _, _, _, _, _, _, hDl, hRl, _, _, hi_dom, hlast_dom, _, h0_ran⟩
  obtain ⟨hfr, _⟩ := (mem_yRank4_iff hn1).mp f.2
  have hm := (mem_upperTriangularSymplecticRank_iff.mp hfr).1
  have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
  have hprop := isProper_of_mem_upperTriangularSymplecticRank_le hn1 hrn hfr
  have h0_not_dom : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.1.dom := by
    simpa [Fin.rev_rev] using rev_notMem_dom_of_mem_dom hn1 hrn hfr hlast_dom
  have hlast_not_ran : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.1.ran :=
    rev_notMem_ran_of_mem_ran hn1 hrn hfr h0_ran
  have hcd : ((f.1.dom.erase i).erase (Fin.rev ⟨0, by omega⟩)).card = r - 2 := by
    rw [card_erase_two_of_mem hilast hi_dom hlast_dom, hcard]
  exact restrictInterior_mem_rank_of_lifts hn1 (mem_upperTriangularSymplecticMonoid_iff.mp hm).2
    hprop (mem_upperTriangularSymplecticMonoid_iff.mp hm).1
    (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    hcd hDl hRl
    (fun h ↦ h0_not_dom (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
    (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
    (fun h ↦ hlast_not_ran (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))

private def yRank4Build {n : ℕ} (hn1 : 1 ≤ n) (g : RookMonoid (2 * (n - 1)))
    (i : yDomFiber hn1 g) (j : zFiber hn1 g) : RookMonoid (2 * n) :=
  let hi := (mem_yDomFiber_iff hn1).mp i.2
  let hj := (mem_zFiber_iff hn1).mp j.2
  let base := embedInterior hn1 g
  let h0r : (⟨0, by omega⟩ : Fin (2 * n)) ∉ base.ran := by
    rw [ran_embedInterior]; exact zero_notMem_tauLift hn1 _
  let hid : i.1 ∉ base.dom := by rw [dom_embedInterior]; exact hi.2.2.1
  let f1 := base.insertPair ⟨0, by omega⟩ i.1 h0r hid
  let hjr : j.1 ∉ f1.ran := by
    rw [ran_insertPair, ran_embedInterior, Finset.mem_insert]
    rintro (h | h)
    · exact hj.1 h
    · exact hj.2.2.1 h
  let hlastd : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f1.dom := by
    rw [dom_insertPair, dom_embedInterior, Finset.mem_insert]
    rintro (h | h)
    · exact hi.2.1 h.symm
    · exact rev_zero_notMem_tauLift hn1 _ h
  f1.insertPair j.1 (Fin.rev ⟨0, by omega⟩) hjr hlastd

private lemma apply_yRank4Build {n : ℕ} (hn1 : 1 ≤ n) (g : RookMonoid (2 * (n - 1)))
    (i : yDomFiber hn1 g) (j : zFiber hn1 g) (col : Fin (2 * n)) :
    (yRank4Build hn1 g i j).apply col =
      if col = Fin.rev ⟨0, by omega⟩ then some j.1
      else if col = i.1 then some ⟨0, by omega⟩
      else (embedInterior hn1 g).apply col := by
  dsimp only [yRank4Build]
  rw [apply_insertPair, apply_insertPair]

private lemma restrictInterior_yRank4Build {n : ℕ} (hn1 : 1 ≤ n) (g : RookMonoid (2 * (n - 1)))
    (i : yDomFiber hn1 g) (j : zFiber hn1 g) :
    restrictInterior hn1 (yRank4Build hn1 g i j) = g := by
  dsimp only [yRank4Build]
  rw [restrictInterior_insertPair hn1 _ _ _ _ _ (Or.inr (Or.inr rfl)),
    restrictInterior_insertPair hn1 _ _ _ _ _ (Or.inl (Or.inl rfl)),
    restrictInterior_embedInterior]

private lemma yRank4Build_mem {n r : ℕ} (hn1 : 1 ≤ n) (hr2 : 2 ≤ r) (hrn : r ≤ n)
    (g : upperTriangularSymplecticRank (n - 1) (r - 2))
    (i : yDomFiber hn1 g.1) (j : zFiber hn1 g.1) :
    yRank4Build hn1 g.1 i j ∈ yRank4 hn1 r := by
  have hi := (mem_yDomFiber_iff hn1).mp i.2
  have hj := (mem_zFiber_iff hn1).mp j.2
  have hk : r - 2 ≤ n - 1 := by omega
  have hD_adm := isProperAdmissible_tauLift_dom_of_le hn1 hk g.2
  have hR_adm := isProperAdmissible_tauLift_ran_of_le hn1 hk g.2
  have hut : g.1.IsUpperTriangular :=
    (mem_upperTriangularSymplecticMonoid_iff.mp
      (mem_upperTriangularSymplecticRank_iff.mp g.2).1).2
  have h0le : (⟨0, by omega⟩ : Fin (2 * n)) ≤ i.1 := Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hle_last : j.1 ≤ Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) := by
    change j.1.1 ≤ (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))).1
    have := j.1.isLt
    simp only [Fin.val_rev]
    omega
  have hut2 : (yRank4Build hn1 g.1 i j).IsUpperTriangular := by
    dsimp only [yRank4Build]
    rw [isUpperTriangular_insertPair_iff]
    refine ⟨hle_last, ?_⟩
    rw [isUpperTriangular_insertPair_iff]
    exact ⟨h0le, (isUpperTriangular_embedInterior_iff hn1 g.1).mpr hut⟩
  have hD2 : IsProperAdmissible (yRank4Build hn1 g.1 i j).dom := by
    dsimp only [yRank4Build]
    rw [dom_insertPair]
    refine IsProperAdmissible.insert (even_two_mul n) ?_ ?_
    · rw [dom_insertPair, dom_embedInterior]
      exact hD_adm.insert (even_two_mul n) hi.2.2.2
    · rw [Fin.rev_rev, dom_insertPair, dom_embedInterior, Finset.mem_insert]
      rintro (h | h)
      · exact hi.1 h.symm
      · exact zero_notMem_tauLift hn1 _ h
  have hR2 : IsProperAdmissible (yRank4Build hn1 g.1 i j).ran := by
    dsimp only [yRank4Build]
    rw [ran_insertPair]
    refine IsProperAdmissible.insert (even_two_mul n) ?_ ?_
    · rw [ran_insertPair, ran_embedInterior]
      exact hR_adm.insert (even_two_mul n) (rev_zero_notMem_tauLift hn1 _)
    · rw [ran_insertPair, ran_embedInterior, Finset.mem_insert]
      rintro (h | h)
      · exact hj.2.1 (Fin.rev_eq_iff.mp h)
      · exact hj.2.2.2 h
  have hcard : (yRank4Build hn1 g.1 i j).dom.card = r := by
    have hid : i.1 ∉ (embedInterior hn1 g.1).dom := by
      rw [dom_embedInterior]; exact hi.2.2.1
    have hlastd : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉
        insert i.1 (embedInterior hn1 g.1).dom := by
      rw [dom_embedInterior, Finset.mem_insert]
      rintro (h | h)
      · exact hi.2.1 h.symm
      · exact rev_zero_notMem_tauLift hn1 _ h
    dsimp only [yRank4Build]
    rw [dom_insertPair, dom_insertPair, Finset.card_insert_of_notMem hlastd,
      Finset.card_insert_of_notMem hid, dom_embedInterior, card_tauLift,
      (mem_upperTriangularSymplecticRank_iff.mp g.2).2]
    omega
  have hmem := mem_upperTriangularSymplecticRank_of_boundary hut2 hD2 hR2 hcard
  rw [mem_yRank4_iff]
  refine ⟨hmem, i.1, j.1, hi.1, hi.2.1, hj.1, hj.2.1, ?_, ?_⟩
  · rw [apply_yRank4Build]
    simp [hi.2.1]
  · rw [apply_yRank4Build]
    simp

/-- Equivalence `Y_{n,r}^4 ≃ Σ g : \mathbb{B}_{n-1, r-2}, yDomFiber hn g × zFiber hn g` for
`2 ≤ r ≤ n` (lines 1079–1105). -/
def yRank4Equiv {n r : ℕ} (hn : 1 ≤ n) (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    yRank4 hn r ≃
      Σ g : upperTriangularSymplecticRank (n - 1) (r - 2),
        yDomFiber hn g.1 × zFiber hn g.1 where
  toFun f :=
    ⟨⟨restrictInterior hn f.1, yRank4_restrictInterior_mem hn hrn f⟩,
     ⟨⟨yRank4GetI hn hrn f, yRank4GetI_mem hn hrn f⟩,
      ⟨yRank4GetJ hn hrn f, yRank4GetJ_mem hn hrn f⟩⟩⟩
  invFun p := ⟨yRank4Build hn p.1.1 p.2.1 p.2.2,
    yRank4Build_mem hn hr2 hrn p.1 p.2.1 p.2.2⟩
  left_inv f := by
    rcases mem_yRank4_interior_lifts hn hrn f.2 with
      ⟨i, j, _, _, _, _, hi, hj, _, _, _, _, _, _, _, hlast_dom, _, _⟩
    obtain ⟨hfr, _⟩ := (mem_yRank4_iff hn).mp f.2
    have h0d : (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.1.dom := by
      simpa [Fin.rev_rev] using rev_notMem_dom_of_mem_dom hn hrn hfr hlast_dom
    have hgi : yRank4GetI hn hrn f = i := yRank4GetI_eq hn hrn f hi
    have hgj : yRank4GetJ hn hrn f = j := yRank4GetJ_eq hn hrn f hj
    apply Subtype.ext
    apply RookMonoid.ext
    intro col
    dsimp only
    rw [apply_yRank4Build]
    simp only [hgi, hgj]
    split_ifs with hcl hci
    · exact hcl ▸ hj.symm
    · exact hci ▸ hi.symm
    · by_cases hc0 : col = ⟨0, by omega⟩
      · subst hc0
        rw [apply_embedInterior_zero]
        exact (RookMonoid.apply_eq_none_iff_notMem_dom.mpr h0d).symm
      · exact apply_embedInterior_restrictInterior_eq hn f.1 col hc0 hcl fun row hrow ↦
          ⟨fun h ↦ hci (RookMonoid.apply_inj hrow (h ▸ hi)),
           fun h ↦ by
            have hlastr : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ f.1.ran :=
              rev_notMem_ran_of_mem_ran hn hrn hfr (RookMonoid.mem_ran_iff.mpr ⟨_, hi⟩)
            exact hlastr (RookMonoid.mem_ran_iff.mpr ⟨col, h ▸ hrow⟩)⟩
  right_inv p := by
    rcases p with ⟨⟨g, hg⟩, ⟨i, j⟩⟩
    have hi' := (mem_yDomFiber_iff hn).mp i.2
    have hg_eq : restrictInterior hn (yRank4Build hn g i j) = g :=
      restrictInterior_yRank4Build hn g i j
    refine Sigma.ext (Subtype.ext hg_eq) ?_
    refine prod_subtype_heq_of_pred_eq
      (congrArg (fun g' x ↦ x ∈ yDomFiber hn g') hg_eq)
      (congrArg (fun g' y ↦ y ∈ zFiber hn g') hg_eq) ?_ ?_
    · refine yRank4GetI_eq hn hrn
        ⟨yRank4Build hn g i j, yRank4Build_mem hn hr2 hrn ⟨g, hg⟩ i j⟩ ?_
      rw [apply_yRank4Build]
      simp [hi'.2.1]
    · refine yRank4GetJ_eq hn hrn
        ⟨yRank4Build hn g i j, yRank4Build_mem hn hr2 hrn ⟨g, hg⟩ i j⟩ ?_
      rw [apply_yRank4Build]
      simp

/-- Vanishing of `Y_{n,r}^4` when `r ≤ 1` (`1 ≤ n`, line 1107). -/
theorem yRank4_eq_empty_of_le_one {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ 1) : yRank4 hn r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨hfr, i, j, _, hilast, _, _, hi, hj⟩ := (mem_yRank4_iff hn).mp hf
  have hcard := (mem_upperTriangularSymplecticRank_iff.mp hfr).2
  have hi_dom : i ∈ f.dom := RookMonoid.mem_dom_iff.mpr ⟨_, hi⟩
  have hl_dom : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∈ f.dom :=
    RookMonoid.mem_dom_iff.mpr ⟨_, hj⟩
  have hle : ({i, Fin.rev ⟨0, by omega⟩} : Finset (Fin (2 * n))).card ≤ f.dom.card := by
    refine Finset.card_le_card ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [Finset.card_pair hilast, hcard] at hle
  omega

/-- Cardinality `|Y_{n,r}^4| = 4 (n - r + 1)^2 b_{n-1, r-2}` (`0` for `r ≤ 1`) for `1 ≤ n` and
`r ≤ n` (equation `(5)`, lines 1104, 1107). -/
theorem card_yRank4 {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (yRank4 hn r).card =
      4 * (n - r + 1) ^ 2 * (if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0) := by
  by_cases hr2 : 2 ≤ r
  · simp only [hr2, ↓reduceIte, sympRankCount_of_le (by omega : r - 2 ≤ n - 1)]
    rw [← Fintype.card_coe (yRank4 hn r), Fintype.card_congr (yRank4Equiv hn hr2 hr),
      Fintype.card_sigma]
    have hsum :
        (∑ g : upperTriangularSymplecticRank (n - 1) (r - 2),
            Fintype.card (yDomFiber hn g.1 × zFiber hn g.1)) =
          ∑ _ : upperTriangularSymplecticRank (n - 1) (r - 2), 4 * (n - r + 1) ^ 2 := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hcard_eq : 2 * n - 2 - 2 * (r - 2) = 2 * (n - r + 1) := by omega
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
        card_yDomFiber hr2 hr g.2,
        card_zFiber_of_mem (by omega : 2 ≤ n) (by omega : r - 2 ≤ n - 1) g.2, hcard_eq]
      ring
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  · have hr1 : r ≤ 1 := by omega
    rw [yRank4_eq_empty_of_le_one hn hr1, Finset.card_empty]
    simp [hr2]

/-- Cardinality `|Y_{n,r}| = 2(n - r + 1) b_{n-1, r-1} + 4(n - r + 1)^2 b_{n-1, r-2}` for
`1 ≤ n` and `r ≤ n` (equation `(6)`, line 1111). -/
theorem card_yRank_eq_rec {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (yRank hn r).card =
      2 * (n - r + 1) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
        4 * (n - r + 1) ^ 2 * (if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0) := by
  rw [card_yRank_eq hn hr, card_yRank1 hn hr, card_yRank2 hn hr, card_yRank3 hn hr,
    card_yRank4 hn hr]
  have hlin : (2 * n - 2 * r) + 2 = 2 * (n - r + 1) := by omega
  calc
    (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
        (2 * n - 2 * r) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
        (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
        4 * (n - r + 1) ^ 2 * (if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0)
        = ((2 * n - 2 * r) + 2) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
            4 * (n - r + 1) ^ 2 * (if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0) := by
          ring
    _ = _ := by rw [hlin]

/-! ### 3. Main Theorem (`\label{mainTheorem}`, parts 1–3) -/

/-- Theorem `\label{mainTheorem}` part 1): rank recurrence for `b_{n,r} = sympRankCount n r`
for all `1 ≤ n` and `r ≤ n`. -/
theorem mainTheorem_part1 {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    sympRankCount n r =
      sympRankCount (n - 1) r +
        (4 * (n - r) + 3) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
        4 * (n - r + 1) ^ 2 * (if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0) := by
  rw [sympRankCount_of_le hr, card_upperTriangularSymplecticRank_eq_xRank_add_yRank hn,
    card_xRank_eq_rec hn hr, card_yRank_eq_rec hn hr]
  have hlin : (2 * n - 2 * r + 1) + 2 * (n - r + 1) = 4 * (n - r) + 3 := by omega
  calc
    sympRankCount (n - 1) r +
        (2 * n - 2 * r + 1) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
        (2 * (n - r + 1) * (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
          4 * (n - r + 1) ^ 2 * (if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0))
        = sympRankCount (n - 1) r +
            ((2 * n - 2 * r + 1) + 2 * (n - r + 1)) *
              (if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0) +
            4 * (n - r + 1) ^ 2 * (if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0) := by
          ring
    _ = _ := by rw [hlin]

/-- Integer-indexed version of `\label{mainTheorem}` part 1) matching the paper's exact formula
`b_{n,r} = b_{n-1,r} + (4n - 4r + 3) b_{n-1, r-1} + 4(n - r + 1)^2 b_{n-1, r-2}`. -/
theorem mainTheorem_part1_int {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (sympRankCountInt n r : ℤ) =
      sympRankCountInt (n - 1) r +
        (4 * (n : ℤ) - 4 * r + 3) * sympRankCountInt (n - 1) ((r : ℤ) - 1) +
        4 * ((n : ℤ) - r + 1) ^ 2 * sympRankCountInt (n - 1) ((r : ℤ) - 2) := by
  have h1 := mainTheorem_part1 hn hr
  have h1' : (sympRankCount n r : ℤ) = (sympRankCount (n - 1) r : ℤ) +
      ((4 * (n - r) + 3 : ℕ) : ℤ) * ((if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0 : ℕ) : ℤ) +
      4 * (((n - r + 1 : ℕ) : ℤ) ^ 2) *
        ((if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0 : ℕ) : ℤ) := by
    exact_mod_cast h1
  have hr1 : ((if 1 ≤ r then sympRankCount (n - 1) (r - 1) else 0 : ℕ) : ℤ) =
      sympRankCountInt (n - 1) ((r : ℤ) - 1) := by
    split_ifs with h
    · rw [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, sympRankCountInt_natCast]
    · obtain rfl : r = 0 := by omega
      simp
  have hr2 : ((if 2 ≤ r then sympRankCount (n - 1) (r - 2) else 0 : ℕ) : ℤ) =
      sympRankCountInt (n - 1) ((r : ℤ) - 2) := by
    split_ifs with h
    · rw [show (r : ℤ) - 2 = ((r - 2 : ℕ) : ℤ) by omega, sympRankCountInt_natCast]
    · rw [sympRankCountInt_eq_zero_of_neg_or_lt (Or.inl (by omega)), Nat.cast_zero]
  have hnr : ((n - r : ℕ) : ℤ) = (n : ℤ) - r := Int.ofNat_sub hr
  rw [sympRankCountInt_natCast, sympRankCountInt_natCast, h1', hr1, hr2]
  push_cast
  rw [hnr]
  ring

/-- Lower bound `2 ≤ sympTotalCount n` for all `n : ℕ`. -/
theorem two_le_sympTotalCount (n : ℕ) : 2 ≤ sympTotalCount n := by
  rw [sympTotalCount_eq_one_add_sum, Finset.sum_range_succ']
  simp only [sympRankCount_zero_right]
  omega

/-- Positivity `0 < sympTotalCount n` for all `n : ℕ`. -/
theorem sympTotalCount_pos (n : ℕ) : 0 < sympTotalCount n :=
  lt_of_lt_of_le (by omega) (two_le_sympTotalCount n)

/-- Theorem `\label{mainTheorem}` part 2) over `ℤ` for `1 ≤ n`:
`b_n = 4 b_{n-1} + 4 ∑_{r=1}^{n-1} (n - r)(n - r + 1) b_{n-1, r-1} - 3`. -/
theorem mainTheorem_part2_int {n : ℕ} (hn : 1 ≤ n) :
    (sympTotalCount n : ℤ) =
      4 * (sympTotalCount (n - 1) : ℤ) +
        4 * ∑ r ∈ Finset.Icc 1 (n - 1),
          ((n : ℤ) - r) * ((n : ℤ) - r + 1) * sympRankCount (n - 1) (r - 1) - 3 := by
  have hb_n : (sympTotalCount n : ℤ) =
      1 + ∑ r ∈ Finset.range (n + 1), (sympRankCount n r : ℤ) := by
    exact_mod_cast sympTotalCount_eq_one_add_sum n
  have hb_prev : (sympTotalCount (n - 1) : ℤ) =
      1 + ∑ k ∈ Finset.range n, (sympRankCount (n - 1) k : ℤ) := by
    have h := sympTotalCount_eq_one_add_sum (n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    exact_mod_cast h
  have hsum_0 :
      ∑ r ∈ Finset.range (n + 1), (sympRankCount (n - 1) r : ℤ) =
        ∑ k ∈ Finset.range n, (sympRankCount (n - 1) k : ℤ) := by
    rw [Finset.sum_range_succ, sympRankCount_eq_zero_of_lt (by omega : n - 1 < n),
      Nat.cast_zero, add_zero]
  have hsum_1 :
      ∑ r ∈ Finset.range (n + 1),
          (4 * ((n : ℤ) - r) + 3) * sympRankCountInt (n - 1) ((r : ℤ) - 1) =
        3 * ∑ k ∈ Finset.range n, (sympRankCount (n - 1) k : ℤ) +
          4 * ∑ r ∈ Finset.Icc 1 (n - 1),
            ((n : ℤ) - r) * (sympRankCount (n - 1) (r - 1) : ℤ) := by
    rw [Finset.sum_range_succ']
    have hz : sympRankCountInt (n - 1) (((0 : ℕ) : ℤ) - 1) = 0 :=
      sympRankCountInt_eq_zero_of_neg_or_lt (Or.inl (by omega))
    simp only [Nat.cast_zero, sub_zero]
    rw [show (0 : ℤ) - 1 = ((0 : ℕ) : ℤ) - 1 from rfl, hz]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm :
        ∑ k ∈ Finset.range n,
            (4 * ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) + 3) *
              sympRankCountInt (n - 1) (((k + 1 : ℕ) : ℤ) - 1) =
          ∑ k ∈ Finset.range n,
            (3 * (sympRankCount (n - 1) k : ℤ) +
              4 * (((n : ℤ) - ((k + 1 : ℕ) : ℤ)) * (sympRankCount (n - 1) k : ℤ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, sympRankCountInt_natCast]
      ring
    rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, show ((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = 0 by ring,
      zero_mul, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun a _ b _ h ↦ by omega)
      (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega),
        by rw [Finset.mem_Icc] at hr; omega⟩)
      fun k _ ↦ by simp
  have hsum_2 :
      ∑ r ∈ Finset.range (n + 1),
          4 * ((n : ℤ) - r + 1) ^ 2 * sympRankCountInt (n - 1) ((r : ℤ) - 2) =
        4 * ∑ r ∈ Finset.Icc 1 (n - 1),
          ((n : ℤ) - r) ^ 2 * (sympRankCount (n - 1) (r - 1) : ℤ) := by
    rw [Finset.sum_range_succ']
    have hz0 : sympRankCountInt (n - 1) (((0 : ℕ) : ℤ) - 2) = 0 :=
      sympRankCountInt_eq_zero_of_neg_or_lt (Or.inl (by omega))
    rw [hz0]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Finset.sum_range_succ']
      have hz1 : sympRankCountInt (m + 2 - 1) (((0 + 1 : ℕ) : ℤ) - 2) = 0 :=
        sympRankCountInt_eq_zero_of_neg_or_lt (Or.inl (by omega))
      rw [hz1]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hterm2 :
          ∑ k ∈ Finset.range (m + 1),
              4 * (((m + 2 : ℕ) : ℤ) - ((k + 1 + 1 : ℕ) : ℤ) + 1) ^ 2 *
                sympRankCountInt (m + 2 - 1) (((k + 1 + 1 : ℕ) : ℤ) - 2) =
            4 * ∑ k ∈ Finset.range (m + 1),
              (((m + 2 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 *
                (sympRankCount (m + 2 - 1) k : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show ((k + 1 + 1 : ℕ) : ℤ) - 2 = (k : ℤ) by push_cast; ring, sympRankCountInt_natCast]
        have heq : ((m + 2 : ℕ) : ℤ) - ((k + 1 + 1 : ℕ) : ℤ) + 1 =
            ((m + 2 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [heq]; ring
      rw [hterm2]
      congr 1
      rw [show m + 2 - 1 = m + 1 by omega]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun a _ b _ h ↦ by omega)
        (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega),
          by rw [Finset.mem_Icc] at hr; omega⟩)
        fun k _ ↦ by simp
  have hmain_sum :
      ∑ r ∈ Finset.range (n + 1), (sympRankCount n r : ℤ) =
        ∑ r ∈ Finset.range (n + 1),
          ((sympRankCount (n - 1) r : ℤ) +
            (4 * ((n : ℤ) - r) + 3) * sympRankCountInt (n - 1) ((r : ℤ) - 1) +
            4 * ((n : ℤ) - r + 1) ^ 2 * sympRankCountInt (n - 1) ((r : ℤ) - 2)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := mainTheorem_part1_int hn hrn
    rw [sympRankCountInt_natCast, sympRankCountInt_natCast] at h1
    linarith
  rw [hb_n, hmain_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_0, hsum_1, hsum_2]
  have hcomb :
      4 * ∑ r ∈ Finset.Icc 1 (n - 1), ((n : ℤ) - r) * (sympRankCount (n - 1) (r - 1) : ℤ) +
          4 * ∑ r ∈ Finset.Icc 1 (n - 1),
            ((n : ℤ) - r) ^ 2 * (sympRankCount (n - 1) (r - 1) : ℤ) =
        4 * ∑ r ∈ Finset.Icc 1 (n - 1),
          ((n : ℤ) - r) * ((n : ℤ) - r + 1) * (sympRankCount (n - 1) (r - 1) : ℤ) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  linarith [hb_prev, hcomb]

/-- Theorem `\label{mainTheorem}` part 2) over `ℕ` for `1 ≤ n` (exact `ℕ` subtraction is guarded
by `3 ≤ 4 * sympTotalCount (n - 1)` from `two_le_sympTotalCount`). -/
theorem mainTheorem_part2 {n : ℕ} (hn : 1 ≤ n) :
    sympTotalCount n =
      4 * sympTotalCount (n - 1) +
        4 * ∑ r ∈ Finset.Icc 1 (n - 1),
          (n - r) * (n - r + 1) * sympRankCount (n - 1) (r - 1) - 3 := by
  have hle : 3 ≤ 4 * sympTotalCount (n - 1) := by
    have := two_le_sympTotalCount (n - 1)
    omega
  have hz := mainTheorem_part2_int hn
  have hsum :
      (∑ r ∈ Finset.Icc 1 (n - 1),
          ((n : ℤ) - r) * ((n : ℤ) - r + 1) * sympRankCount (n - 1) (r - 1)) =
        ((∑ r ∈ Finset.Icc 1 (n - 1),
          (n - r) * (n - r + 1) * sympRankCount (n - 1) (r - 1) : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := by rw [Finset.mem_Icc] at hr; omega
    rw [Int.ofNat_sub hrn]
  rw [hsum] at hz
  omega

/-- Theorem `\label{mainTheorem}` part 3) for `1 ≤ n`:
`b_n = 1 + ∑_{r=0}^{n-1} 4 (1 + (n - r)(n - r - 1)) b_{n-1, r}`. -/
theorem mainTheorem_part3 {n : ℕ} (hn : 1 ≤ n) :
    sympTotalCount n =
      1 + ∑ r ∈ Finset.range n,
        4 * (1 + (n - r) * (n - r - 1)) * sympRankCount (n - 1) r := by
  have h2 := mainTheorem_part2 hn
  have hb_prev : sympTotalCount (n - 1) =
      1 + ∑ r ∈ Finset.range n, sympRankCount (n - 1) r := by
    have h := sympTotalCount_eq_one_add_sum (n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have h4b : 4 * sympTotalCount (n - 1) - 3 =
      1 + ∑ r ∈ Finset.range n, 4 * sympRankCount (n - 1) r := by
    rw [hb_prev, mul_add, Finset.mul_sum]
    omega
  have hsum_shift :
      4 * ∑ r ∈ Finset.Icc 1 (n - 1), (n - r) * (n - r + 1) * sympRankCount (n - 1) (r - 1) =
        ∑ r ∈ Finset.range n, 4 * ((n - r) * (n - r - 1)) * sympRankCount (n - 1) r := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.mul_sum, Nat.add_sub_cancel, Finset.sum_range_succ,
      show (m + 1 - m - 1) = 0 by omega, mul_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
        by omega⟩)
      fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hmul : (m + 1 - r) * (m + 1 - r + 1) = (m + 1 - (r - 1)) * (m + 1 - (r - 1) - 1) := by
      have ha : m + 1 - (r - 1) = m + 1 - r + 1 := by omega
      have hb : m + 1 - (r - 1) - 1 = m + 1 - r := by omega
      rw [hb, ha, mul_comm]
    rw [hmul, mul_assoc 4]
  have hle3 : 3 ≤ 4 * sympTotalCount (n - 1) := by
    have := two_le_sympTotalCount (n - 1)
    omega
  have hpart3 :
      sympTotalCount n =
        (4 * sympTotalCount (n - 1) - 3) +
          4 * ∑ r ∈ Finset.Icc 1 (n - 1),
            (n - r) * (n - r + 1) * sympRankCount (n - 1) (r - 1) := by
    omega
  rw [hpart3, h4b, hsum_shift, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Direct recurrence formula on `Fintype.card (upperTriangularSymplecticMonoid n)` for `2 ≤ n`
(`\label{mainTheorem}` part 3)). -/
theorem card_upperTriangularSymplecticMonoid_eq_rec {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (upperTriangularSymplecticMonoid n) =
      1 + ∑ r ∈ Finset.range n,
        4 * (1 + (n - r) * (n - r - 1)) * (upperTriangularSymplecticRank (n - 1) r).card := by
  rw [← sympTotalCount_eq_card (by omega), mainTheorem_part3 (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [sympRankCount_of_le (by rw [Finset.mem_range] at hr; omega)]

end Papers.arxiv_2610_05396
