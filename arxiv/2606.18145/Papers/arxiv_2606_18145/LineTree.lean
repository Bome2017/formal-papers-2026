module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_18145.PatchingRerouting

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Segment Disjointness, Same-Line Portal Nestedness, and 1D Tree Marking

This file provides the segment-level geometric invariants and the shift-independent 1D bottom-up
binary-tree marking recursion (`treeNode`, `lineMarkedCount`,
`mul_sum_lineMarkedCount_le_crossings`)
used in the proof of Theorem `thm:structure` (`main.tex:432-449`).

## Main results

* `segBuffer_inter_segSites`, `segBuffer_disjoint_segInterior_sameLevel`,
  `segBuffer_disjoint_lowerLevel_ne_line`, `lowerLevel_buffer_inter_segInterior_subset`: exact
  buffer-vs-segment disjointness relations.
* `segPortalSites_nested_of_subsegment`: portal nestedness along a single grid line.
* `treeNode_charging`, `mul_sum_lineMarkedCount_le_crossings`: exact 1D charging bound
  `(τ - β) * ∑_j X_{ℓ, j}(s_perp) ≤ t(ℓ, e₀)` (`main.tex:446`).
-/

public section

namespace Papers.arxiv_2606_18145

/-! ### 1. Segment geometry, disjointness, and portal nestedness along a line -/

/-- `segBuffer sh T ∩ segSites sh T = segInterior sh T` (for `1 ≤ i ≤ i₀`). -/
theorem segBuffer_inter_segSites {G : GridSpec} (sh : Shift G) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ G.i₀) (T : Segment G i) :
    segBuffer sh T ∩ segSites sh T = segInterior sh T := by
  have hs_lt := G.sideLen_lt_L hi1 hi2
  ext v
  simp only [Finset.mem_inter, mem_segBuffer, mem_segSites, mem_segInterior]
  constructor
  · rintro ⟨⟨t₁, d, h1, h2, hd1, hd2, rfl⟩, ⟨t₂, ht2, heq⟩⟩
    obtain ⟨hteq, hd0⟩ := segOffsetPoint_inj sh T (d₁ := 0) (d₂ := d)
      (by omega) (by omega) (by omega) (by omega) heq
    subst hd0
    exact ⟨t₁, h1, h2, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨⟨t, 0, h1, h2, by omega, by omega, rfl⟩, ⟨t, by omega, rfl⟩⟩

private theorem segSites_disjoint_of_ne_line {G : GridSpec} (sh : Shift G) {i j : ℕ}
    (hi : i ≤ G.i₀) (hj : j ≤ G.i₀) (T : Segment G i) (T' : Segment G j)
    (ho : T.orient = T'.orient) (hne : segGridLine sh T ≠ segGridLine sh T') :
    Disjoint (segSites sh T) (segSites sh T') := by
  rw [Finset.disjoint_left]
  intro v hvT hvT'
  have hL1 := segSites_subset_lineSites sh hi T hvT
  have hL2 := segSites_subset_lineSites sh hj T' hvT'
  rw [mem_lineSites] at hL1 hL2
  apply hne
  have hsame_coord : lineCoord sh.c sh.d (segGridLine sh T) =
      lineCoord sh.c sh.d (segGridLine sh T') := by
    cases ho1 : T.orient with
    | horiz =>
      have ho1' : (segGridLine sh T).orient = .horiz := by rw [segGridLine_orient, ho1]
      have ho2' : (segGridLine sh T').orient = .horiz := by rw [segGridLine_orient, ← ho, ho1]
      rw [ho1'] at hL1; rw [ho2'] at hL2
      exact hL1.symm.trans hL2
    | vert =>
      have ho1' : (segGridLine sh T).orient = .vert := by rw [segGridLine_orient, ho1]
      have ho2' : (segGridLine sh T').orient = .vert := by rw [segGridLine_orient, ← ho, ho1]
      rw [ho1'] at hL1; rw [ho2'] at hL2
      exact hL1.symm.trans hL2
  have hidx_eq : (segGridLine sh T).idx = (segGridLine sh T').idx := by
    apply Fin.ext
    have ho' : (segGridLine sh T).orient = (segGridLine sh T').orient := by
      rw [segGridLine_orient, segGridLine_orient, ho]
    have hlt1 : (segGridLine sh T).idx.val * G.s₀ +
        (match (segGridLine sh T).orient with | .vert => sh.c.val | .horiz => sh.d.val) < G.L := by
      have hi1 := (segGridLine sh T).idx.isLt
      have hc := sh.c.isLt
      have hd := sh.d.isLt
      rw [G.L_eq]
      cases (segGridLine sh T).orient <;> nlinarith
    have hlt2 : (segGridLine sh T').idx.val * G.s₀ +
        (match (segGridLine sh T').orient with | .vert => sh.c.val | .horiz => sh.d.val) < G.L := by
      have hi2 := (segGridLine sh T').idx.isLt
      have hc := sh.c.isLt
      have hd := sh.d.isLt
      rw [G.L_eq]
      cases (segGridLine sh T').orient <;> nlinarith
    have hmod : (segGridLine sh T).idx.val * G.s₀ +
        (match (segGridLine sh T').orient with | .vert => sh.c.val | .horiz => sh.d.val) =
        (segGridLine sh T').idx.val * G.s₀ +
        (match (segGridLine sh T').orient with | .vert => sh.c.val | .horiz => sh.d.val) := by
      rw [ho'] at hlt1
      cases ho2 : (segGridLine sh T').orient with
      | vert =>
        have hcast : (((segGridLine sh T).idx.val * G.s₀ + sh.c.val : ℕ) : ZMod G.L) =
            (((segGridLine sh T').idx.val * G.s₀ + sh.c.val : ℕ) : ZMod G.L) := by
          rw [lineCoord_of_vert sh.c sh.d (ho'.trans ho2),
            lineCoord_of_vert sh.c sh.d ho2] at hsame_coord
          exact hsame_coord
        have h1 := (ZMod.natCast_eq_natCast_iff' _ _ G.L).mp hcast
        simp only [ho2] at hlt1 hlt2 ⊢
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      | horiz =>
        have hcast : (((segGridLine sh T).idx.val * G.s₀ + sh.d.val : ℕ) : ZMod G.L) =
            (((segGridLine sh T').idx.val * G.s₀ + sh.d.val : ℕ) : ZMod G.L) := by
          rw [lineCoord_of_horiz sh.c sh.d (ho'.trans ho2),
            lineCoord_of_horiz sh.c sh.d ho2] at hsame_coord
          exact hsame_coord
        have h1 := (ZMod.natCast_eq_natCast_iff' _ _ G.L).mp hcast
        simp only [ho2] at hlt1 hlt2 ⊢
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    have hmul : (segGridLine sh T).idx.val * G.s₀ = (segGridLine sh T').idx.val * G.s₀ := by omega
    exact Nat.eq_of_mul_eq_mul_right G.s₀_pos hmul
  exact GridLine.ext (by rw [segGridLine_orient, segGridLine_orient, ho]) hidx_eq

private theorem segInterior_disjoint_perp {G : GridSpec} (sh : Shift G) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ G.i₀) (T' : Segment G i) (T : Segment G j)
    (hneO : T.orient ≠ T'.orient) :
    Disjoint (segInterior sh T) (segSites sh T') := by
  rw [Finset.disjoint_left]
  intro v hvT hvT'
  obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hvT
  obtain ⟨t', _, heq⟩ := (mem_segSites sh T').mp hvT'
  obtain ⟨r, hr⟩ := G.sideLen_dvd_sideLen hij hj
  have hobs : ∀ (orig : ℕ),
      (((orig + T'.linePos.val * G.sideLen i : ℕ) : ZMod G.L) =
        ((orig + T.segPos.val * G.sideLen j + t : ℕ) : ZMod G.L)) → False := by
    intro orig h
    have hZ : (G.L : ℤ) ∣ (((orig + T'.linePos.val * G.sideLen i : ℕ) : ℤ) -
        ((orig + T.segPos.val * G.sideLen j + t : ℕ) : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at h ⊢
      exact sub_eq_zero.mpr h
    have hsj : (G.sideLen j : ℤ) ∣ (G.L : ℤ) := Int.ofNat_dvd.mpr (G.sideLen_dvd_L hj)
    have h1 : (G.sideLen j : ℤ) ∣ ((T'.linePos.val * G.sideLen i : ℕ) : ℤ) -
        ((T.segPos.val * G.sideLen j : ℕ) : ℤ) - (t : ℤ) := by
      convert hsj.trans hZ using 1; push_cast; ring
    have h2 : (G.sideLen j : ℤ) ∣ ((T'.linePos.val * G.sideLen i : ℕ) : ℤ) -
        ((T.segPos.val * G.sideLen j : ℕ) : ℤ) := by
      rw [hr]; push_cast
      exact dvd_sub ⟨(T'.linePos.val : ℤ) * (r : ℤ), by ring⟩ ⟨(T.segPos.val : ℤ), by ring⟩
    have htdvd : G.sideLen j ∣ t := Int.ofNat_dvd.mp (by simpa using dvd_sub h2 h1)
    have := Nat.le_of_dvd ht1 htdvd
    omega
  cases ho : T.orient <;> cases ho' : T'.orient
  · exact hneO (by rw [ho, ho'])
  · have hx := congrArg Prod.fst heq
    rw [segPoint_of_horiz sh ho, segPoint_of_vert sh ho'] at hx
    exact hobs sh.xOriginNat hx
  · have hy := congrArg Prod.snd heq
    rw [segPoint_of_vert sh ho, segPoint_of_horiz sh ho'] at hy
    exact hobs sh.yOriginNat hy
  · exact hneO (by rw [ho, ho'])

/-- Any two distinct segments of the same level have disjoint `segBuffer sh T` and
`segInterior sh T'`. -/
theorem segBuffer_disjoint_segInterior_sameLevel {G : GridSpec} (sh : Shift G) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ G.i₀) {T T' : Segment G j} (hne : T ≠ T') :
    Disjoint (segBuffer sh T) (segInterior sh T') := by
  rw [Finset.disjoint_left]
  intro v hvBuf hvInt
  by_cases hvS : v ∈ segSites sh T
  · have hvIntT : v ∈ segInterior sh T := by
      rw [← segBuffer_inter_segSites sh hj1 hj2 T]
      exact Finset.mem_inter.mpr ⟨hvBuf, hvS⟩
    by_cases ho : T.orient = T'.orient
    · by_cases hline : segGridLine sh T = segGridLine sh T'
      · have hlp : T.linePos = T'.linePos := by
          apply Fin.ext
          have hidx := congrArg (fun ℓ : GridLine G ↦ ℓ.idx.val) hline
          have h1 : ∀ (s : ℕ) (p : Fin (2 ^ j)),
              (s + p.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀ =
              (s + T'.linePos.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀ → p.val = T'.linePos.val := by
            intro s p hm
            have hlt1 : p.val * 2 ^ (G.i₀ - j) < 2 ^ G.i₀ := by
              have hpow : 2 ^ j * 2 ^ (G.i₀ - j) = 2 ^ G.i₀ := by
                rw [← pow_add, Nat.add_sub_of_le hj2]
              rw [← hpow]
              exact Nat.mul_lt_mul_of_pos_right p.isLt (Nat.two_pow_pos _)
            have hlt2 : T'.linePos.val * 2 ^ (G.i₀ - j) < 2 ^ G.i₀ := by
              have hpow : 2 ^ j * 2 ^ (G.i₀ - j) = 2 ^ G.i₀ := by
                rw [← pow_add, Nat.add_sub_of_le hj2]
              rw [← hpow]
              exact Nat.mul_lt_mul_of_pos_right T'.linePos.isLt (Nat.two_pow_pos _)
            have hZ : ((p.val * 2 ^ (G.i₀ - j) : ℕ) : ZMod (2 ^ G.i₀)) =
                ((T'.linePos.val * 2 ^ (G.i₀ - j) : ℕ) : ZMod (2 ^ G.i₀)) := by
              have hcast : ((s + p.val * 2 ^ (G.i₀ - j) : ℕ) : ZMod (2 ^ G.i₀)) =
                  ((s + T'.linePos.val * 2 ^ (G.i₀ - j) : ℕ) : ZMod (2 ^ G.i₀)) :=
                (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hm
              rw [Nat.cast_add, Nat.cast_add] at hcast
              exact add_left_cancel hcast
            have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hZ
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
            exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hmod
          cases ho1 : T.orient
          · rw [segGridLine_of_horiz sh ho1, segGridLine_of_horiz sh (ho.symm.trans ho1)] at hidx
            exact h1 sh.b.val T.linePos hidx
          · rw [segGridLine_of_vert sh ho1, segGridLine_of_vert sh (ho.symm.trans ho1)] at hidx
            exact h1 sh.a.val T.linePos hidx
        have hsp_ne : T.segPos ≠ T'.segPos := fun hsp ↦
          hne (Segment.ext ho hlp hsp)
        obtain ⟨t₁, ht1a, ht1b, hv1⟩ := (mem_segInterior sh T).mp hvIntT
        obtain ⟨t₂, ht2a, ht2b, hv2⟩ := (mem_segInterior sh T').mp hvInt
        have heq := hv1.trans hv2.symm
        have hpos : ∀ (orig : ℕ),
            (((orig + T.segPos.val * G.sideLen j + t₁ : ℕ) : ZMod G.L) =
              ((orig + T'.segPos.val * G.sideLen j + t₂ : ℕ) : ZMod G.L)) → False := by
          intro orig h
          have hsub : ((T.segPos.val * G.sideLen j + t₁ : ℕ) : ZMod G.L) =
              ((T'.segPos.val * G.sideLen j + t₂ : ℕ) : ZMod G.L) := by
            push_cast at h ⊢
            linear_combination h
          have hmulL := G.two_pow_mul_sideLen hj2
          have hlt1 : T.segPos.val * G.sideLen j + t₁ < G.L := by
            rw [← hmulL]
            have : (T.segPos.val + 1) * G.sideLen j ≤ 2 ^ j * G.sideLen j :=
              Nat.mul_le_mul_right _ T.segPos.isLt
            have : (T.segPos.val + 1) * G.sideLen j = T.segPos.val * G.sideLen j + G.sideLen j := by
              ring
            omega
          have hlt2 : T'.segPos.val * G.sideLen j + t₂ < G.L := by
            rw [← hmulL]
            have : (T'.segPos.val + 1) * G.sideLen j ≤ 2 ^ j * G.sideLen j :=
              Nat.mul_le_mul_right _ T'.segPos.isLt
            have : (T'.segPos.val + 1) * G.sideLen j =
              T'.segPos.val * G.sideLen j + G.sideLen j := by
              ring
            omega
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hsub
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
          have hdiv := congrArg (· / G.sideLen j) hmod
          have hspos := G.sideLen_pos j
          rw [mul_comm T.segPos.val, mul_comm T'.segPos.val,
            Nat.mul_add_div hspos, Nat.mul_add_div hspos,
            Nat.div_eq_of_lt ht1b, Nat.div_eq_of_lt ht2b, add_zero, add_zero] at hdiv
          exact hsp_ne (Fin.ext hdiv)
        cases ho1 : T.orient
        · have hx := congrArg Prod.fst heq
          rw [segPoint_of_horiz sh ho1, segPoint_of_horiz sh (ho.symm.trans ho1)] at hx
          exact hpos sh.xOriginNat hx
        · have hy := congrArg Prod.snd heq
          rw [segPoint_of_vert sh ho1, segPoint_of_vert sh (ho.symm.trans ho1)] at hy
          exact hpos sh.yOriginNat hy
      · exact Finset.disjoint_left.mp (segSites_disjoint_of_ne_line sh hj2 hj2 T T' ho hline)
          hvS (segInterior_subset_segSites sh T' hvInt)
    · exact Finset.disjoint_left.mp (segInterior_disjoint_perp sh le_rfl hj2 T' T ho)
        hvIntT (segInterior_subset_segSites sh T' hvInt)
  · exact Finset.disjoint_left.mp (buffer_disjoint_of_level_ge sh hj2 le_rfl hj2 T' T)
      (Finset.mem_sdiff.mpr ⟨hvBuf, hvS⟩) (segInterior_subset_segSites sh T' hvInt)

/-- A higher-level segment `T` (`level j ≥ i`) on a different line from a lower-level segment `T'`
(`level i`) has `Disjoint (segBuffer sh T) (segSites sh T')`. -/
theorem segBuffer_disjoint_lowerLevel_ne_line {G : GridSpec} (sh : Shift G) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj2 : j ≤ G.i₀) (T' : Segment G i) (T : Segment G j)
    (hneLine : segGridLine sh T ≠ segGridLine sh T') :
    Disjoint (segBuffer sh T) (segSites sh T') := by
  rw [Finset.disjoint_left]
  intro v hvBuf hvT'
  by_cases hvS : v ∈ segSites sh T
  · have hvInt : v ∈ segInterior sh T := by
      rw [← segBuffer_inter_segSites sh (by omega) hj2 T]
      exact Finset.mem_inter.mpr ⟨hvBuf, hvS⟩
    by_cases ho : T.orient = T'.orient
    · exact Finset.disjoint_left.mp
        (segSites_disjoint_of_ne_line sh hj2 (Nat.le_trans hij hj2) T T' ho hneLine) hvS hvT'
    · exact Finset.disjoint_left.mp (segInterior_disjoint_perp sh hij hj2 T' T ho) hvInt hvT'
  · exact Finset.disjoint_left.mp
      (buffer_disjoint_of_level_ge sh (Nat.le_trans hij hj2) hij hj2 T' T)
      (Finset.mem_sdiff.mpr ⟨hvBuf, hvS⟩) hvT'

/-- A lower-level segment `T'` (`level j < i`) on a different line from `T` (`level i`) can only
intersect `segInterior sh T` inside `segEndPortalSites sh T`, and `segSites sh T` inside
`P.segPortalSites sh T`. -/
theorem lowerLevel_buffer_inter_segInterior_subset {G : GridSpec} (sh : Shift G) {i j : ℕ}
    (_hj1 : 1 ≤ j) (hji : j < i) (hi2 : i ≤ G.i₀) (T : Segment G i) (T' : Segment G j)
    (hneLine : segGridLine sh T' ≠ segGridLine sh T) :
    segBuffer sh T' ∩ segInterior sh T ⊆ segEndPortalSites sh T := by
  intro v hv
  rw [Finset.mem_inter] at hv
  by_cases hvS' : v ∈ segSites sh T'
  · exfalso
    by_cases ho : T.orient = T'.orient
    · exact Finset.disjoint_left.mp
        (segSites_disjoint_of_ne_line sh (by omega) hi2 T' T ho.symm hneLine)
        hvS' (segInterior_subset_segSites sh T hv.2)
    · exact Finset.disjoint_left.mp (segInterior_disjoint_perp sh (Nat.le_of_lt hji) hi2 T' T ho)
        hv.2 hvS'
  · exact lowerLevel_buffer_inter_subset_endPortals sh hi2 hji T T'
      (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvS'⟩,
        segInterior_subset_segSites sh T hv.2⟩)

/-- Same-line portal nestedness: if `T_sub` (level `i`) is a subsegment of `T` (level `j ≤ i`),
then every portal site of `T` lying on `T_sub` is a portal site of `T_sub`. -/
theorem segPortalSites_nested_of_subsegment (P : PortalSpec) (sh : Shift P.toGridSpec)
    {j i : ℕ} (hj1 : 1 ≤ j) (hji : j ≤ i) (hi2 : i ≤ P.i₀)
    (T : Segment P.toGridSpec j) (T_sub : Segment P.toGridSpec i)
    (hsub : segSites sh T_sub ⊆ segSites sh T)
    (ho : T_sub.orient = T.orient) :
    P.segPortalSites sh T ∩ segSites sh T_sub ⊆ P.segPortalSites sh T_sub := by
  obtain ⟨k, hk⟩ : ∃ k, j + k = i := ⟨i - j, by omega⟩
  induction k generalizing j T with
  | zero =>
    have hji_eq : j = i := by omega
    subst hji_eq
    intro v hv
    rw [Finset.mem_inter] at hv
    have hs_lt := P.sideLen_lt_L hj1 hi2
    obtain ⟨t, ht, hpo, hv1⟩ := (P.mem_segPortalSites sh T).mp hv.1
    obtain ⟨t', ht', hv2⟩ := (mem_segSites sh T_sub).mp hv.2
    have hsp : T_sub.segPos = T.segPos := by
      have hmid_mem : segPoint sh T_sub 1 ∈ segSites sh T :=
        hsub ((mem_segSites sh T_sub).mpr ⟨1, by have := P.four_le_sideLen j; omega, rfl⟩)
      obtain ⟨tm, htm, hmeq⟩ := (mem_segSites sh T).mp hmid_mem
      have hsj := P.four_le_sideLen j
      have hmulL := P.two_pow_mul_sideLen hi2
      have hpos : ∀ (orig : ℕ),
          (((orig + T.segPos.val * P.sideLen j + tm : ℕ) : ZMod P.L) =
            ((orig + T_sub.segPos.val * P.sideLen j + 1 : ℕ) : ZMod P.L)) →
          T_sub.segPos = T.segPos := by
        intro orig h
        have hsubZ : ((T.segPos.val * P.sideLen j + tm : ℕ) : ZMod P.L) =
            ((T_sub.segPos.val * P.sideLen j + 1 : ℕ) : ZMod P.L) := by
          push_cast at h ⊢; linear_combination h
        have hlt2 : T_sub.segPos.val * P.sideLen j + 1 < P.L := by
          rw [← hmulL]
          have h1 : (T_sub.segPos.val + 1) * P.sideLen j ≤ 2 ^ j * P.sideLen j :=
            Nat.mul_le_mul_right _ T_sub.segPos.isLt
          have h2 : (T_sub.segPos.val + 1) * P.sideLen j =
              T_sub.segPos.val * P.sideLen j + P.sideLen j := by ring
          omega
        by_cases htm_eq : tm = P.sideLen j
        · exfalso
          rw [htm_eq] at hsubZ
          have hdvd : (P.sideLen j : ℤ) ∣ (((T.segPos.val + 1) * P.sideLen j : ℕ) : ℤ) -
              ((T_sub.segPos.val * P.sideLen j + 1 : ℕ) : ℤ) := by
            have hZ : (P.L : ℤ) ∣ (((T.segPos.val * P.sideLen j + P.sideLen j : ℕ) : ℤ) -
                ((T_sub.segPos.val * P.sideLen j + 1 : ℕ) : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast at hsubZ ⊢; exact sub_eq_zero.mpr hsubZ
            convert (Int.ofNat_dvd.mpr (P.sideLen_dvd_L hi2)).trans hZ using 1; push_cast; ring
          have hd1 : (P.sideLen j : ℤ) ∣ (1 : ℤ) := by
            have hmul : (P.sideLen j : ℤ) ∣
                (((T.segPos.val + 1) * P.sideLen j : ℕ) : ℤ) -
                  ((T_sub.segPos.val * P.sideLen j : ℕ) : ℤ) := by
              push_cast; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
            have := dvd_sub hmul hdvd
            convert this using 1; push_cast; ring
          have := Int.le_of_dvd (by norm_num) hd1
          omega
        · have hlt1 : T.segPos.val * P.sideLen j + tm < P.L := by
            rw [← hmulL]
            have h1 : (T.segPos.val + 1) * P.sideLen j ≤ 2 ^ j * P.sideLen j :=
              Nat.mul_le_mul_right _ T.segPos.isLt
            have h2 : (T.segPos.val + 1) * P.sideLen j =
              T.segPos.val * P.sideLen j + P.sideLen j := by
              ring
            omega
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hsubZ
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
          have hdiv := congrArg (· / P.sideLen j) hmod
          have hspos := P.sideLen_pos j
          rw [mul_comm T.segPos.val, mul_comm T_sub.segPos.val,
            Nat.mul_add_div hspos, Nat.mul_add_div hspos,
            Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), add_zero, add_zero] at hdiv
          exact Fin.ext hdiv.symm
      cases ho1 : T.orient
      · have hx := congrArg Prod.fst hmeq
        rw [segPoint_of_horiz sh ho1, segPoint_of_horiz sh (ho.trans ho1)] at hx
        exact hpos sh.xOriginNat hx
      · have hy := congrArg Prod.snd hmeq
        rw [segPoint_of_vert sh ho1, segPoint_of_vert sh (ho.trans ho1)] at hy
        exact hpos sh.yOriginNat hy
    have heq_t : t = t' := by
      have heq : segPoint sh T t = segPoint sh T_sub t' := hv1.trans hv2.symm
      have hcoord : ∀ (orig : ℕ),
          (((orig + T.segPos.val * P.sideLen j + t : ℕ) : ZMod P.L) =
            ((orig + T_sub.segPos.val * P.sideLen j + t' : ℕ) : ZMod P.L)) → t = t' := by
        intro orig h
        rw [hsp] at h
        have hsubZ : ((t : ℕ) : ZMod P.L) = ((t' : ℕ) : ZMod P.L) := by
          push_cast at h ⊢; linear_combination h
        have hmod := (ZMod.natCast_eq_natCast_iff' t t' P.L).mp hsubZ
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      cases ho1 : T.orient
      · have hx := congrArg Prod.fst heq
        rw [segPoint_of_horiz sh ho1, segPoint_of_horiz sh (ho.trans ho1)] at hx
        exact hcoord sh.xOriginNat hx
      · have hy := congrArg Prod.snd heq
        rw [segPoint_of_vert sh ho1, segPoint_of_vert sh (ho.trans ho1)] at hy
        exact hcoord sh.yOriginNat hy
    subst heq_t
    exact (P.mem_segPortalSites sh T_sub).mpr ⟨t, ht', hpo, hv2⟩
  | succ k ih =>
    have hj_lt : j < P.i₀ := by omega
    have hs2 := P.sideLen_eq_two_mul_succ hj_lt
    let halfL : Segment P.toGridSpec (j + 1) :=
      ⟨T.orient, ⟨2 * T.linePos.val, by have := T.linePos.isLt; rw [pow_succ]; omega⟩,
        ⟨2 * T.segPos.val, by have := T.segPos.isLt; rw [pow_succ]; omega⟩⟩
    let halfR : Segment P.toGridSpec (j + 1) :=
      ⟨T.orient, ⟨2 * T.linePos.val, by have := T.linePos.isLt; rw [pow_succ]; omega⟩,
        ⟨2 * T.segPos.val + 1, by have := T.segPos.isLt; rw [pow_succ]; omega⟩⟩
    have hL_pt : ∀ t, segPoint sh halfL t = segPoint sh T t := fun t ↦ by
      cases ho1 : T.orient
      · rw [segPoint_of_horiz sh (show halfL.orient = .horiz from ho1), segPoint_of_horiz sh ho1]
        simp only [halfL, hs2]; congr 2 <;> ring
      · rw [segPoint_of_vert sh (show halfL.orient = .vert from ho1), segPoint_of_vert sh ho1]
        simp only [halfL, hs2]; congr 2 <;> ring
    have hR_pt : ∀ t, segPoint sh halfR t = segPoint sh T (P.sideLen (j + 1) + t) := fun t ↦ by
      cases ho1 : T.orient
      · rw [segPoint_of_horiz sh (show halfR.orient = .horiz from ho1), segPoint_of_horiz sh ho1]
        simp only [halfR, hs2]; congr 2 <;> ring
      · rw [segPoint_of_vert sh (show halfR.orient = .vert from ho1), segPoint_of_vert sh ho1]
        simp only [halfR, hs2]; congr 2 <;> ring
    have hsub_or : segSites sh T_sub ⊆ segSites sh halfL ∨
        segSites sh T_sub ⊆ segSites sh halfR := by
      have hmid_mem : segPoint sh T_sub 1 ∈ segSites sh T :=
        hsub ((mem_segSites sh T_sub).mpr
          ⟨1, by have := P.four_le_sideLen i; omega, rfl⟩)
      obtain ⟨tm, htm, hmeq⟩ := (mem_segSites sh T).mp hmid_mem
      have hsub_pos : ∀ (v : Site P.L), v ∈ segSites sh T_sub →
          ∃ t ≤ P.sideLen j, segPoint sh T t = v := fun v hv ↦ (mem_segSites sh T).mp (hsub hv)
      have hdiv_step : P.sideLen i ∣ P.sideLen (j + 1) :=
        P.sideLen_dvd_sideLen (by omega) hi2
      have hstep_le : P.sideLen i ≤ P.sideLen (j + 1) :=
        Nat.le_of_dvd (P.sideLen_pos _) hdiv_step
      have hpt_rel : ∀ t ≤ P.sideLen i,
          ∃ t' ≤ P.sideLen j, segPoint sh T t' = segPoint sh T_sub t := fun t ht ↦
        hsub_pos _ ((mem_segSites sh T_sub).mpr ⟨t, ht, rfl⟩)
      obtain ⟨t0, ht0, heq0⟩ := hpt_rel 0 (Nat.zero_le _)
      have hstep_eq : ∀ t ≤ P.sideLen i,
          segPoint sh T_sub t = segPoint sh T (t0 + t) := by
        intro t _
        cases ho1 : T.orient
        · have hx := congrArg Prod.fst heq0
          have hy := congrArg Prod.snd heq0
          rw [segPoint_of_horiz sh ho1, segPoint_of_horiz sh (ho.trans ho1)] at hx hy ⊢
          dsimp only at hx hy
          simp only [Nat.add_zero] at hx
          refine Prod.ext ?_ hy.symm
          have : ((sh.xOriginNat + T_sub.segPos.val * P.sideLen i + t : ℕ) : ZMod P.L) =
              ((sh.xOriginNat + T_sub.segPos.val * P.sideLen i : ℕ) : ZMod P.L) +
                (t : ZMod P.L) := by push_cast; rfl
          rw [this, ← hx]; push_cast; ring
        · have hx := congrArg Prod.fst heq0
          have hy := congrArg Prod.snd heq0
          rw [segPoint_of_vert sh ho1, segPoint_of_vert sh (ho.trans ho1)] at hx hy ⊢
          dsimp only at hx hy
          simp only [Nat.add_zero] at hy
          refine Prod.ext hx.symm ?_
          have : ((sh.yOriginNat + T_sub.segPos.val * P.sideLen i + t : ℕ) : ZMod P.L) =
              ((sh.yOriginNat + T_sub.segPos.val * P.sideLen i : ℕ) : ZMod P.L) +
                (t : ZMod P.L) := by push_cast; rfl
          rw [this, ← hy]; push_cast; ring
      have ht0_dvd : P.sideLen i ∣ t0 := by
        obtain ⟨r, hr⟩ := P.sideLen_dvd_sideLen (by omega : j ≤ i) hi2
        have hcoord : ∀ (orig : ℕ),
            (((orig + T.segPos.val * P.sideLen j + t0 : ℕ) : ZMod P.L) =
              ((orig + T_sub.segPos.val * P.sideLen i : ℕ) : ZMod P.L)) →
            P.sideLen i ∣ t0 := by
          intro orig h
          have hZ : (P.L : ℤ) ∣ (((orig + T.segPos.val * P.sideLen j + t0 : ℕ) : ℤ) -
              ((orig + T_sub.segPos.val * P.sideLen i : ℕ) : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast at h ⊢; exact sub_eq_zero.mpr h
          have hsd : (P.sideLen i : ℤ) ∣ (P.L : ℤ) :=
            Int.ofNat_dvd.mpr (P.sideLen_dvd_L hi2)
          have h1 : (P.sideLen i : ℤ) ∣
              ((T.segPos.val * P.sideLen j : ℕ) : ℤ) + (t0 : ℤ) -
                ((T_sub.segPos.val * P.sideLen i : ℕ) : ℤ) := by
            convert hsd.trans hZ using 1; push_cast; ring
          have h2 : (P.sideLen i : ℤ) ∣
              ((T.segPos.val * P.sideLen j : ℕ) : ℤ) -
                ((T_sub.segPos.val * P.sideLen i : ℕ) : ℤ) := by
            rw [hr]; push_cast
            exact dvd_sub ⟨(T.segPos.val : ℤ) * (r : ℤ), by ring⟩ ⟨(T_sub.segPos.val : ℤ), by ring⟩
          exact Int.ofNat_dvd.mp (by simpa using dvd_sub h1 h2)
        cases ho1 : T.orient
        · have hx := congrArg Prod.fst heq0
          rw [segPoint_of_horiz sh ho1, segPoint_of_horiz sh (ho.trans ho1)] at hx
          simpa only [Nat.add_zero] using hcoord sh.xOriginNat hx
        · have hy := congrArg Prod.snd heq0
          rw [segPoint_of_vert sh ho1, segPoint_of_vert sh (ho.trans ho1)] at hy
          simpa only [Nat.add_zero] using hcoord sh.yOriginNat hy
      have ht0_lt_s : t0 < P.sideLen j := by
        by_contra hge
        have ht0_eq : t0 = P.sideLen j := by omega
        have heq1 := hstep_eq 1 (by have := P.four_le_sideLen i; omega)
        rw [ht0_eq] at heq1
        have hcomp : segPoint sh T tm = segPoint sh T (P.sideLen j + 1) := hmeq.trans heq1
        have hmulL := P.two_pow_mul_sideLen (by omega : j ≤ P.i₀)
        have h2j : 2 ≤ 2 ^ j := by
          have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
          simpa using this
        have hs1_lt : P.sideLen j + 1 < P.L := by
          have := P.four_le_sideLen j; nlinarith
        have htm_eq := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 0)
          (by omega) hs1_lt (by omega) (by omega) hcomp).1
        omega
      obtain ⟨q0, hq0⟩ := ht0_dvd
      obtain ⟨r1, hr1⟩ := hdiv_step
      have hs_pos := P.sideLen_pos i
      by_cases hle_half : t0 < P.sideLen (j + 1)
      · left
        have ht0_plus : t0 + P.sideLen i ≤ P.sideLen (j + 1) := by
          rw [hq0, hr1] at hle_half ⊢
          have hq_lt : q0 < r1 := Nat.lt_of_mul_lt_mul_left hle_half
          calc P.sideLen i * q0 + P.sideLen i
              = P.sideLen i * (q0 + 1) := by ring
            _ ≤ P.sideLen i * r1 := Nat.mul_le_mul_left _ hq_lt
        intro v hv
        obtain ⟨t, ht, rfl⟩ := (mem_segSites sh T_sub).mp hv
        rw [hstep_eq t ht]
        exact (mem_segSites sh halfL).mpr ⟨t0 + t, by omega, hL_pt (t0 + t)⟩
      · right
        have ht0_plus : t0 + P.sideLen i ≤ P.sideLen j := by
          rw [hs2, hq0, hr1] at ht0_lt_s ⊢
          have hq_lt : q0 < 2 * r1 := by
            have : P.sideLen i * q0 < P.sideLen i * (2 * r1) := by linarith
            exact Nat.lt_of_mul_lt_mul_left this
          calc P.sideLen i * q0 + P.sideLen i
              = P.sideLen i * (q0 + 1) := by ring
            _ ≤ P.sideLen i * (2 * r1) := Nat.mul_le_mul_left _ hq_lt
            _ = 2 * (P.sideLen i * r1) := by ring
        intro v hv
        obtain ⟨t, ht, rfl⟩ := (mem_segSites sh T_sub).mp hv
        rw [hstep_eq t ht]
        refine (mem_segSites sh halfR).mpr ⟨t0 + t - P.sideLen (j + 1), by omega, ?_⟩
        rw [hR_pt, Nat.add_sub_of_le (by omega)]
    have hstep_port : ∀ (H : Segment P.toGridSpec (j + 1)),
        (H = halfL ∨ H = halfR) →
        P.segPortalSites sh T ∩ segSites sh H ⊆ P.segPortalSites sh H := by
      intro H hH v hv
      rw [Finset.mem_inter] at hv
      obtain ⟨t, ht, hpo, hv1⟩ := (P.mem_segPortalSites sh T).mp hv.1
      obtain ⟨t', ht', hv2⟩ := (mem_segSites sh H).mp hv.2
      have hs_lt := P.sideLen_lt_L hj1 (by omega : j ≤ P.i₀)
      rcases hH with rfl | rfl
      · rw [hL_pt] at hv2
        have htt : t = t' := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 0)
          (by omega) (by omega) (by omega) (by omega) (hv1.trans hv2.symm)).1
        subst htt
        exact (P.mem_segPortalSites sh halfL).mpr
          ⟨t, ht', P.portalOffset_nested_left hj_lt hpo ht', by rw [hL_pt]; exact hv1⟩
      · rw [hR_pt] at hv2
        have htt : t = P.sideLen (j + 1) + t' := (segOffsetPoint_inj sh T (d₁ := 0) (d₂ := 0)
          (by omega) (by omega) (by omega) (by omega) (hv1.trans hv2.symm)).1
        have hsub_t : t - P.sideLen (j + 1) = t' := by omega
        exact (P.mem_segPortalSites sh halfR).mpr
          ⟨t', ht', hsub_t ▸ P.portalOffset_nested_right hj_lt hpo (by omega),
            by rw [hR_pt, ← htt]; exact hv1⟩
    rcases hsub_or with hL | hR
    · have hrec := ih (j := j + 1) (by omega) (by omega) halfL hL (by simpa [halfL] using ho)
        (by omega)
      intro v hv
      rw [Finset.mem_inter] at hv
      refine hrec (Finset.mem_inter.mpr ⟨hstep_port halfL (Or.inl rfl)
        (Finset.mem_inter.mpr ⟨hv.1, hL hv.2⟩), hv.2⟩)
    · have hrec := ih (j := j + 1) (by omega) (by omega) halfR hR (by simpa [halfR] using ho)
        (by omega)
      intro v hv
      rw [Finset.mem_inter] at hv
      refine hrec (Finset.mem_inter.mpr ⟨hstep_port halfR (Or.inr rfl)
        (Finset.mem_inter.mpr ⟨hv.1, hR hv.2⟩), hv.2⟩)

/-! ### 2. 1D Bottom-Up Tree Marking along a Grid Line (Shift-Independent `X_{ℓ, j}`) -/

/-- Orthogonal coarse shift for a grid line `ℓ`: `sh.b` for vertical lines, `sh.a` for horizontal
lines. -/
@[expose] def perpCoarseShift {G : GridSpec} (sh : Shift G) (ℓ : GridLine G) : Fin (2 ^ G.i₀) :=
  match ℓ.orient with
  | .vert => sh.b
  | .horiz => sh.a

/-- `perpCoarseShift` on a vertical grid line. -/
@[simp]
theorem perpCoarseShift_vert {G : GridSpec} (sh : Shift G) (u : Fin (2 ^ G.i₀)) :
    perpCoarseShift sh ⟨.vert, u⟩ = sh.b := rfl

/-- `perpCoarseShift` on a horizontal grid line. -/
@[simp]
theorem perpCoarseShift_horiz {G : GridSpec} (sh : Shift G) (u : Fin (2 ^ G.i₀)) :
    perpCoarseShift sh ⟨.horiz, u⟩ = sh.a := rfl

/-- `perpCoarseShift` given `ℓ.orient = .vert`. -/
theorem perpCoarseShift_of_vert {G : GridSpec} (sh : Shift G) {ℓ : GridLine G}
    (h : ℓ.orient = .vert) : perpCoarseShift sh ℓ = sh.b := by
  rcases ℓ with ⟨o, u⟩; cases h; rfl

/-- `perpCoarseShift` given `ℓ.orient = .horiz`. -/
theorem perpCoarseShift_of_horiz {G : GridSpec} (sh : Shift G) {ℓ : GridLine G}
    (h : ℓ.orient = .horiz) : perpCoarseShift sh ℓ = sh.a := by
  rcases ℓ with ⟨o, u⟩; cases h; rfl

/-- Interior sites of the `pos`-th level-`j` segment along grid line `ℓ`, depending ONLY on
`(c, d)` and the orthogonal coarse shift `s_perp` (100% independent of the parallel shift!). -/
@[expose] def lineSegInt {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G)
    (s_perp : Fin (2 ^ G.i₀)) (j pos : ℕ) : Finset (Site G.L) :=
  let s := G.sideLen j
  match ℓ.orient with
  | .horiz =>
    (Finset.Ioo 0 s).image fun t ↦
      ((((s_perp.val * G.s₀ + c.val + pos * s + t : ℕ) : ZMod G.L)), lineCoord c d ℓ)
  | .vert =>
    (Finset.Ioo 0 s).image fun t ↦
      (lineCoord c d ℓ, (((s_perp.val * G.s₀ + d.val + pos * s + t : ℕ) : ZMod G.L)))

/-- Midpoint site separating the two level-`(j + 1)` child segments inside the `pos`-th level-`j`
segment along `ℓ`. -/
@[expose] def lineSegMid {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G)
    (s_perp : Fin (2 ^ G.i₀)) (j pos : ℕ) : Site G.L :=
  let s := G.sideLen j
  let half := G.sideLen (j + 1)
  match ℓ.orient with
  | .horiz =>
    ((((s_perp.val * G.s₀ + c.val + pos * s + half : ℕ) : ZMod G.L)), lineCoord c d ℓ)
  | .vert =>
    (lineCoord c d ℓ, (((s_perp.val * G.s₀ + d.val + pos * s + half : ℕ) : ZMod G.L)))

/-- `lineSegMid` on a horizontal grid line. -/
theorem lineSegMid_of_horiz {G : GridSpec} (c d : Fin G.s₀) {ℓ : GridLine G}
    (h : ℓ.orient = .horiz) (s_perp : Fin (2 ^ G.i₀)) (j pos : ℕ) :
    lineSegMid c d ℓ s_perp j pos =
      ((((s_perp.val * G.s₀ + c.val + pos * G.sideLen j + G.sideLen (j + 1) : ℕ) : ZMod G.L)),
        lineCoord c d ℓ) := by
  rcases ℓ with ⟨o, u⟩; cases h; rfl

/-- `lineSegMid` on a vertical grid line. -/
theorem lineSegMid_of_vert {G : GridSpec} (c d : Fin G.s₀) {ℓ : GridLine G}
    (h : ℓ.orient = .vert) (s_perp : Fin (2 ^ G.i₀)) (j pos : ℕ) :
    lineSegMid c d ℓ s_perp j pos =
      (lineCoord c d ℓ,
        (((s_perp.val * G.s₀ + d.val + pos * G.sideLen j + G.sideLen (j + 1) : ℕ) :
          ZMod G.L))) := by
  rcases ℓ with ⟨o, u⟩; cases h; rfl

/-- `lineSegInt` agrees with `segInterior sh T` for any segment `T` on `ℓ`. -/
theorem segInterior_eq_lineSegInt {G : GridSpec} (sh : Shift G) {j : ℕ} (_hj : j ≤ G.i₀)
    (T : Segment G j) :
    segInterior sh T =
      lineSegInt sh.c sh.d (segGridLine sh T) (perpCoarseShift sh (segGridLine sh T))
        j T.segPos.val := by
  have hcoord : ∀ (base fine : ℕ),
      (((base * G.s₀ + fine + T.linePos.val * G.sideLen j : ℕ) : ZMod G.L)) =
      ((((base + T.linePos.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀ * G.s₀ + fine : ℕ) : ZMod G.L)) := by
    intro base fine
    rw [ZMod.natCast_eq_natCast_iff]
    have hmul : (base + T.linePos.val * 2 ^ (G.i₀ - j)) * G.s₀ =
        base * G.s₀ + T.linePos.val * G.sideLen j := by rw [G.sideLen_eq]; ring
    have hdiv : G.s₀ * ((base + T.linePos.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀) ≡
        G.s₀ * (base + T.linePos.val * 2 ^ (G.i₀ - j)) [MOD G.L] := by
      rw [G.L_eq]
      exact (Nat.mod_modEq (base + T.linePos.val * 2 ^ (G.i₀ - j)) (2 ^ G.i₀)).mul_left' G.s₀
    have hdiv' : ((base + T.linePos.val * 2 ^ (G.i₀ - j)) % 2 ^ G.i₀) * G.s₀ ≡
        (base + T.linePos.val * 2 ^ (G.i₀ - j)) * G.s₀ [MOD G.L] := by
      simpa [mul_comm] using hdiv
    have h1 : base * G.s₀ + fine + T.linePos.val * G.sideLen j =
        (base + T.linePos.val * 2 ^ (G.i₀ - j)) * G.s₀ + fine := by omega
    rw [h1]
    exact hdiv'.symm.add_right fine
  ext v
  rw [mem_segInterior]
  unfold lineSegInt
  cases ho : T.orient
  · simp only [segGridLine_of_horiz sh ho, perpCoarseShift_horiz, lineCoord_horiz,
      segPoint_of_horiz sh ho, Shift.xOriginNat_eq, Shift.yOriginNat_eq, Finset.mem_image,
      Finset.mem_Ioo]
    constructor
    · rintro ⟨t, ht1, ht2, rfl⟩
      exact ⟨t, ⟨ht1, ht2⟩, by rw [← hcoord sh.b.val sh.d.val]⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨t, ht1, ht2, by rw [← hcoord sh.b.val sh.d.val]⟩
  · simp only [segGridLine_of_vert sh ho, perpCoarseShift_vert, lineCoord_vert,
      segPoint_of_vert sh ho, Shift.xOriginNat_eq, Shift.yOriginNat_eq, Finset.mem_image,
      Finset.mem_Ioo]
    constructor
    · rintro ⟨t, ht1, ht2, rfl⟩
      exact ⟨t, ⟨ht1, ht2⟩, by rw [← hcoord sh.a.val sh.c.val]⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨t, ht1, ht2, by rw [← hcoord sh.a.val sh.c.val]⟩

/-- Every vertex of `lineSegInt` lies on `lineSites c d ℓ`. -/
theorem lineSegInt_subset_lineSites {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G)
    (s_perp : Fin (2 ^ G.i₀)) (j pos : ℕ) :
    lineSegInt c d ℓ s_perp j pos ⊆ lineSites c d ℓ := by
  intro v hv
  rw [mem_lineSites]
  unfold lineSegInt at hv
  cases ho : ℓ.orient <;> simp only [ho, Finset.mem_image, Finset.mem_Ioo] at hv
  · obtain ⟨t, _, rfl⟩ := hv; simp
  · obtain ⟨t, _, rfl⟩ := hv; simp

/-- Disjoint partition of `lineSegInt` at level `j < i₀` into its two level-`(j + 1)` child
interiors and its midpoint. -/
theorem lineSegInt_partition {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G)
    (s_perp : Fin (2 ^ G.i₀)) {j : ℕ} (hj1 : 1 ≤ j) (hj_lt : j < G.i₀) (pos : ℕ) :
    lineSegInt c d ℓ s_perp j pos =
      lineSegInt c d ℓ s_perp (j + 1) (2 * pos) ∪
      {lineSegMid c d ℓ s_perp j pos} ∪
      lineSegInt c d ℓ s_perp (j + 1) (2 * pos + 1) ∧
    Disjoint (lineSegInt c d ℓ s_perp (j + 1) (2 * pos))
      {lineSegMid c d ℓ s_perp j pos} ∧
    Disjoint (lineSegInt c d ℓ s_perp (j + 1) (2 * pos))
      (lineSegInt c d ℓ s_perp (j + 1) (2 * pos + 1)) ∧
    Disjoint ({lineSegMid c d ℓ s_perp j pos} : Finset (Site G.L))
      (lineSegInt c d ℓ s_perp (j + 1) (2 * pos + 1)) := by
  have hs2 := G.sideLen_eq_two_mul_succ hj_lt
  have hs_lt := G.sideLen_lt_L hj1 (Nat.le_of_lt hj_lt)
  have hhalf_pos := G.sideLen_pos (j + 1)
  have hinj : ∀ (base t₁ t₂ : ℕ), t₁ < G.sideLen j → t₂ < G.sideLen j →
      (((base + t₁ : ℕ) : ZMod G.L) = ((base + t₂ : ℕ) : ZMod G.L)) → t₁ = t₂ := by
    intro base t₁ t₂ h1 h2 heq
    have hsub : ((t₁ : ℕ) : ZMod G.L) = ((t₂ : ℕ) : ZMod G.L) := by
      push_cast at heq ⊢; exact add_left_cancel heq
    have hmod := (ZMod.natCast_eq_natCast_iff' t₁ t₂ G.L).mp hsub
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  have hL : ∀ t, pos * G.sideLen j + t = (2 * pos) * G.sideLen (j + 1) + t := fun t ↦ by
    rw [hs2]; ring
  have hR : ∀ t, pos * G.sideLen j + (G.sideLen (j + 1) + t) =
      (2 * pos + 1) * G.sideLen (j + 1) + t := fun t ↦ by rw [hs2]; ring
  have haux : ∀ (orig : ℕ),
      let pt : ℕ → ZMod G.L := fun t ↦ ((orig + pos * G.sideLen j + t : ℕ) : ZMod G.L)
      (Finset.Ioo 0 (G.sideLen j)).image pt =
        (Finset.Ioo 0 (G.sideLen (j + 1))).image pt ∪
        {pt (G.sideLen (j + 1))} ∪
        (Finset.Ioo 0 (G.sideLen (j + 1))).image (fun t ↦ pt (G.sideLen (j + 1) + t)) := by
    intro orig pt
    ext x
    simp only [Finset.mem_image, Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rcases lt_trichotomy t (G.sideLen (j + 1)) with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨t, ⟨ht1, hlt⟩, rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨t - G.sideLen (j + 1), ⟨by omega, by omega⟩, by
          simp only [pt, Nat.add_sub_of_le (le_of_lt hgt)]⟩
    · rintro ((⟨t, ⟨ht1, ht2⟩, rfl⟩ | rfl) | ⟨t, ⟨ht1, ht2⟩, rfl⟩)
      · exact ⟨t, ⟨ht1, by omega⟩, rfl⟩
      · exact ⟨G.sideLen (j + 1), ⟨hhalf_pos, by omega⟩, rfl⟩
      · exact ⟨G.sideLen (j + 1) + t, ⟨by omega, by omega⟩, rfl⟩
  cases ho : ℓ.orient
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨vx, vy⟩
      unfold lineSegInt lineSegMid
      simp only [ho, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ioo,
        Prod.mk.injEq]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, hx, hy⟩
        rcases lt_trichotomy t (G.sideLen (j + 1)) with hlt | rfl | hgt
        · left; left; refine ⟨t, ⟨ht1, hlt⟩, ?_, hy⟩
          have heq : s_perp.val * G.s₀ + c.val + 2 * pos * G.sideLen (j + 1) + t =
              s_perp.val * G.s₀ + c.val + pos * G.sideLen j + t := by have := hL t; omega
          rwa [heq]
        · exact Or.inl (Or.inr ⟨hx.symm, hy.symm⟩)
        · right; refine ⟨t - G.sideLen (j + 1), ⟨by omega, by omega⟩, ?_, hy⟩
          have heq : s_perp.val * G.s₀ + c.val + (2 * pos + 1) * G.sideLen (j + 1) +
              (t - G.sideLen (j + 1)) = s_perp.val * G.s₀ + c.val + pos * G.sideLen j + t := by
            have := hR (t - G.sideLen (j + 1)); omega
          rwa [heq]
      · rintro ((⟨t, ⟨ht1, ht2⟩, hx, hy⟩ | ⟨hx, hy⟩) | ⟨t, ⟨ht1, ht2⟩, hx, hy⟩)
        · refine ⟨t, ⟨ht1, by omega⟩, ?_, hy⟩
          have heq : s_perp.val * G.s₀ + c.val + pos * G.sideLen j + t =
              s_perp.val * G.s₀ + c.val + 2 * pos * G.sideLen (j + 1) + t := by have := hL t; omega
          rwa [heq]
        · exact ⟨G.sideLen (j + 1), ⟨hhalf_pos, by omega⟩, hx.symm, hy.symm⟩
        · refine ⟨G.sideLen (j + 1) + t, ⟨by omega, by omega⟩, ?_, hy⟩
          have heq : s_perp.val * G.s₀ + c.val + pos * G.sideLen j + (G.sideLen (j + 1) + t) =
              s_perp.val * G.s₀ + c.val + (2 * pos + 1) * G.sideLen (j + 1) + t := by
            have := hR t; omega
          rwa [heq]
    · rw [Finset.disjoint_singleton_right]
      unfold lineSegInt lineSegMid
      simp only [ho, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq, not_exists, not_and]
      rintro t ⟨ht1, ht2⟩ hx _
      have h1 : s_perp.val * G.s₀ + c.val + 2 * pos * G.sideLen (j + 1) + t =
          s_perp.val * G.s₀ + c.val + pos * G.sideLen j + t := by have := hL t; omega
      rw [h1] at hx
      have := hinj _ t (G.sideLen (j + 1)) (by omega) (by omega) hx
      omega
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      unfold lineSegInt at hv1 hv2
      simp only [ho, Finset.mem_image, Finset.mem_Ioo] at hv1 hv2
      obtain ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ := hv1
      obtain ⟨t₂, ⟨h2a, h2b⟩, heq⟩ := hv2
      have hx := congrArg Prod.fst heq
      have h1 : s_perp.val * G.s₀ + c.val + (2 * pos) * G.sideLen (j + 1) + t₁ =
          s_perp.val * G.s₀ + c.val + pos * G.sideLen j + t₁ := by have := hL t₁; omega
      have h2 : s_perp.val * G.s₀ + c.val + (2 * pos + 1) * G.sideLen (j + 1) + t₂ =
          s_perp.val * G.s₀ + c.val + pos * G.sideLen j + (G.sideLen (j + 1) + t₂) := by
        have := hR t₂; omega
      rw [h1, h2] at hx
      have := hinj _ (G.sideLen (j + 1) + t₂) t₁ (by omega) (by omega) hx
      omega
    · rw [Finset.disjoint_singleton_left]
      unfold lineSegInt lineSegMid
      simp only [ho, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq, not_exists, not_and]
      rintro t ⟨ht1, ht2⟩ hx _
      have h2 : s_perp.val * G.s₀ + c.val + (2 * pos + 1) * G.sideLen (j + 1) + t =
          s_perp.val * G.s₀ + c.val + pos * G.sideLen j + (G.sideLen (j + 1) + t) := by
        have := hR t; omega
      rw [h2] at hx
      have := hinj _ (G.sideLen (j + 1) + t) (G.sideLen (j + 1)) (by omega) (by omega) hx
      omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨vx, vy⟩
      unfold lineSegInt lineSegMid
      simp only [ho, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ioo,
        Prod.mk.injEq]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, hx, hy⟩
        rcases lt_trichotomy t (G.sideLen (j + 1)) with hlt | rfl | hgt
        · left; left; refine ⟨t, ⟨ht1, hlt⟩, hx, ?_⟩
          have heq : s_perp.val * G.s₀ + d.val + 2 * pos * G.sideLen (j + 1) + t =
              s_perp.val * G.s₀ + d.val + pos * G.sideLen j + t := by have := hL t; omega
          rwa [heq]
        · exact Or.inl (Or.inr ⟨hx.symm, hy.symm⟩)
        · right; refine ⟨t - G.sideLen (j + 1), ⟨by omega, by omega⟩, hx, ?_⟩
          have heq : s_perp.val * G.s₀ + d.val + (2 * pos + 1) * G.sideLen (j + 1) +
              (t - G.sideLen (j + 1)) = s_perp.val * G.s₀ + d.val + pos * G.sideLen j + t := by
            have := hR (t - G.sideLen (j + 1)); omega
          rwa [heq]
      · rintro ((⟨t, ⟨ht1, ht2⟩, hx, hy⟩ | ⟨hx, hy⟩) | ⟨t, ⟨ht1, ht2⟩, hx, hy⟩)
        · refine ⟨t, ⟨ht1, by omega⟩, hx, ?_⟩
          have heq : s_perp.val * G.s₀ + d.val + pos * G.sideLen j + t =
              s_perp.val * G.s₀ + d.val + 2 * pos * G.sideLen (j + 1) + t := by have := hL t; omega
          rwa [heq]
        · exact ⟨G.sideLen (j + 1), ⟨hhalf_pos, by omega⟩, hx.symm, hy.symm⟩
        · refine ⟨G.sideLen (j + 1) + t, ⟨by omega, by omega⟩, hx, ?_⟩
          have heq : s_perp.val * G.s₀ + d.val + pos * G.sideLen j + (G.sideLen (j + 1) + t) =
              s_perp.val * G.s₀ + d.val + (2 * pos + 1) * G.sideLen (j + 1) + t := by
            have := hR t; omega
          rwa [heq]
    · rw [Finset.disjoint_singleton_right]
      unfold lineSegInt lineSegMid
      simp only [ho, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq, not_exists, not_and]
      rintro t ⟨ht1, ht2⟩ _ hy
      have h1 : s_perp.val * G.s₀ + d.val + 2 * pos * G.sideLen (j + 1) + t =
          s_perp.val * G.s₀ + d.val + pos * G.sideLen j + t := by have := hL t; omega
      rw [h1] at hy
      have := hinj _ t (G.sideLen (j + 1)) (by omega) (by omega) hy
      omega
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      unfold lineSegInt at hv1 hv2
      simp only [ho, Finset.mem_image, Finset.mem_Ioo] at hv1 hv2
      obtain ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ := hv1
      obtain ⟨t₂, ⟨h2a, h2b⟩, heq⟩ := hv2
      have hy := congrArg Prod.snd heq
      have h1 : s_perp.val * G.s₀ + d.val + (2 * pos) * G.sideLen (j + 1) + t₁ =
          s_perp.val * G.s₀ + d.val + pos * G.sideLen j + t₁ := by have := hL t₁; omega
      have h2 : s_perp.val * G.s₀ + d.val + (2 * pos + 1) * G.sideLen (j + 1) + t₂ =
          s_perp.val * G.s₀ + d.val + pos * G.sideLen j + (G.sideLen (j + 1) + t₂) := by
        have := hR t₂; omega
      rw [h1, h2] at hy
      have := hinj _ (G.sideLen (j + 1) + t₂) t₁ (by omega) (by omega) hy
      omega
    · rw [Finset.disjoint_singleton_left]
      unfold lineSegInt lineSegMid
      simp only [ho, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq, not_exists, not_and]
      rintro t ⟨ht1, ht2⟩ _ hy
      have h2 : s_perp.val * G.s₀ + d.val + (2 * pos + 1) * G.sideLen (j + 1) + t =
          s_perp.val * G.s₀ + d.val + pos * G.sideLen j + (G.sideLen (j + 1) + t) := by
        have := hR t; omega
      rw [h2] at hy
      have := hinj _ (G.sideLen (j + 1) + t) (G.sideLen (j + 1)) (by omega) (by omega) hy
      omega

/-- Disjointness of `lineSegInt` at different segment positions `pos₁ ≠ pos₂ < 2 ^ j`. -/
theorem lineSegInt_pairwiseDisjoint {G : GridSpec} (c d : Fin G.s₀) (ℓ : GridLine G)
    (s_perp : Fin (2 ^ G.i₀)) {j : ℕ} (hj : j ≤ G.i₀) :
    (Finset.range (2 ^ j) : Set ℕ).PairwiseDisjoint (fun pos ↦ lineSegInt c d ℓ s_perp j pos) := by
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hp₁ hp₂
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hmulL := G.two_pow_mul_sideLen hj
  have hspos := G.sideLen_pos j
  have hcontra : ∀ (orig t₁ t₂ : ℕ), 0 < t₁ → t₁ < G.sideLen j → 0 < t₂ → t₂ < G.sideLen j →
      (((orig + p₁ * G.sideLen j + t₁ : ℕ) : ZMod G.L) =
        ((orig + p₂ * G.sideLen j + t₂ : ℕ) : ZMod G.L)) → False := by
    intro orig t₁ t₂ _ ht1b _ ht2b heq
    have hsub : ((p₁ * G.sideLen j + t₁ : ℕ) : ZMod G.L) =
        ((p₂ * G.sideLen j + t₂ : ℕ) : ZMod G.L) := by
      push_cast at heq ⊢; linear_combination heq
    have hlt1 : p₁ * G.sideLen j + t₁ < G.L := by
      rw [← hmulL]
      have h1 : (p₁ + 1) * G.sideLen j ≤ 2 ^ j * G.sideLen j := Nat.mul_le_mul_right _ hp₁
      have h2 : (p₁ + 1) * G.sideLen j = p₁ * G.sideLen j + G.sideLen j := by ring
      omega
    have hlt2 : p₂ * G.sideLen j + t₂ < G.L := by
      rw [← hmulL]
      have h1 : (p₂ + 1) * G.sideLen j ≤ 2 ^ j * G.sideLen j := Nat.mul_le_mul_right _ hp₂
      have h2 : (p₂ + 1) * G.sideLen j = p₂ * G.sideLen j + G.sideLen j := by ring
      omega
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hsub
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    have hdiv := congrArg (· / G.sideLen j) hmod
    rw [mul_comm p₁, mul_comm p₂, Nat.mul_add_div hspos, Nat.mul_add_div hspos,
      Nat.div_eq_of_lt ht1b, Nat.div_eq_of_lt ht2b, add_zero, add_zero] at hdiv
    exact hne hdiv
  unfold lineSegInt at hv1 hv2
  cases ho : ℓ.orient <;> simp only [ho, Finset.mem_image, Finset.mem_Ioo] at hv1 hv2
  · obtain ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ := hv1
    obtain ⟨t₂, ⟨h2a, h2b⟩, heq⟩ := hv2
    exact hcontra _ t₁ t₂ h1a h1b h2a h2b (congrArg Prod.fst heq).symm
  · obtain ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ := hv1
    obtain ⟨t₂, ⟨h2a, h2b⟩, heq⟩ := hv2
    exact hcontra _ t₁ t₂ h1a h1b h2a h2b (congrArg Prod.snd heq).symm

/-- Bottom-up 1D tree state at height `h` (`j = i₀ - h`): returns `(candWt, isMarked, resWt,
patchCount)` for the `pos`-th segment at level `i₀ - h` along `ℓ`. Depends ONLY on `e₀`, `ℓ`,
`(c, d)`, and `s_perp` — completely independent of the parallel shift! -/
@[expose] def treeNode {G : GridSpec} (c d : Fin G.s₀) (e₀ : PauliError G.L G.q)
    (ℓ : GridLine G) (s_perp : Fin (2 ^ G.i₀)) (β τ : ℕ) :
    ℕ → ℕ → ℕ × Bool × ℕ × ℕ
  | 0, pos =>
    let w := (errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp G.i₀ pos)).card
    let mk := decide (τ < w)
    (w, mk, if mk then β else w, if mk then 1 else 0)
  | h + 1, pos =>
    let L := treeNode c d e₀ ℓ s_perp β τ h (2 * pos)
    let R := treeNode c d e₀ ℓ s_perp β τ h (2 * pos + 1)
    let j := G.i₀ - (h + 1)
    let midW := (errorSupport e₀ ∩ siteQubits G.q {lineSegMid c d ℓ s_perp j pos}).card
    let w := L.2.2.1 + midW + R.2.2.1
    let mk := decide (τ < w)
    (w, mk, if mk then β else w, (if mk then 1 else 0) + L.2.2.2 + R.2.2.2)

/-- Base equation (`h = 0`) for `treeNode`. -/
theorem treeNode_zero {G : GridSpec} (c d : Fin G.s₀) (e₀ : PauliError G.L G.q)
    (ℓ : GridLine G) (s_perp : Fin (2 ^ G.i₀)) (β τ pos : ℕ) :
    treeNode c d e₀ ℓ s_perp β τ 0 pos =
      let w := (errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp G.i₀ pos)).card
      let mk := decide (τ < w)
      (w, mk, if mk then β else w, if mk then 1 else 0) := rfl

/-- Recursive equation (`h + 1`) for `treeNode`. -/
theorem treeNode_succ {G : GridSpec} (c d : Fin G.s₀) (e₀ : PauliError G.L G.q)
    (ℓ : GridLine G) (s_perp : Fin (2 ^ G.i₀)) (β τ h pos : ℕ) :
    treeNode c d e₀ ℓ s_perp β τ (h + 1) pos =
      let L := treeNode c d e₀ ℓ s_perp β τ h (2 * pos)
      let R := treeNode c d e₀ ℓ s_perp β τ h (2 * pos + 1)
      let j := G.i₀ - (h + 1)
      let midW := (errorSupport e₀ ∩ siteQubits G.q {lineSegMid c d ℓ s_perp j pos}).card
      let w := L.2.2.1 + midW + R.2.2.1
      let mk := decide (τ < w)
      (w, mk, if mk then β else w, (if mk then 1 else 0) + L.2.2.2 + R.2.2.2) := rfl

/-- Residual weight is always at most `τ` when `β ≤ τ`. -/
theorem treeNode_resWt_le {G : GridSpec} (c d : Fin G.s₀) (e₀ : PauliError G.L G.q)
    (ℓ : GridLine G) (s_perp : Fin (2 ^ G.i₀)) {β τ : ℕ} (hβτ : β ≤ τ) (h pos : ℕ) :
    (treeNode c d e₀ ℓ s_perp β τ h pos).2.2.1 ≤ τ := by
  cases h with
  | zero =>
    unfold treeNode; dsimp only
    split_ifs with hmk
    · exact hβτ
    · simp only [decide_eq_true_eq, not_lt] at hmk; exact hmk
  | succ h =>
    unfold treeNode; dsimp only
    split_ifs with hmk
    · exact hβτ
    · simp only [decide_eq_true_eq, not_lt] at hmk; exact hmk

/-- **Charging Invariant (`main.tex:446`, Eq. `eq_3`)**: for `h < i₀`,
`(τ - β) * patchCount(h, pos) + resWt(h, pos) ≤ |e₀ ∩ lineSegInt(i₀ - h, pos)|`. -/
theorem treeNode_charging {G : GridSpec} (c d : Fin G.s₀) (e₀ : PauliError G.L G.q)
    (ℓ : GridLine G) (s_perp : Fin (2 ^ G.i₀)) {β τ : ℕ} (hβτ : β ≤ τ)
    {h : ℕ} (hh : h < G.i₀) (pos : ℕ) :
    (τ - β) * (treeNode c d e₀ ℓ s_perp β τ h pos).2.2.2 +
      (treeNode c d e₀ ℓ s_perp β τ h pos).2.2.1 ≤
      (errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp (G.i₀ - h) pos)).card := by
  induction h generalizing pos with
  | zero =>
    unfold treeNode; dsimp only
    simp only [Nat.sub_zero]
    split_ifs with hmk
    · simp only [decide_eq_true_eq] at hmk
      omega
    · omega
  | succ h ih =>
    have hj1 : 1 ≤ G.i₀ - (h + 1) := by omega
    have hj_lt : G.i₀ - (h + 1) < G.i₀ := by omega
    have hsucc : G.i₀ - (h + 1) + 1 = G.i₀ - h := by omega
    obtain ⟨hpart, hdisj1, hdisj2, hdisj3⟩ := lineSegInt_partition c d ℓ s_perp hj1 hj_lt pos
    have hihL := ih (by omega) (2 * pos)
    have hihR := ih (by omega) (2 * pos + 1)
    rw [← hsucc] at hihL hihR
    have hdisjQ : ∀ {A B : Finset (Site G.L)}, Disjoint A B →
        Disjoint (errorSupport e₀ ∩ siteQubits G.q A) (errorSupport e₀ ∩ siteQubits G.q B) := by
      intro A B hAB
      rw [Finset.disjoint_left]
      intro ⟨v, b⟩ h1 h2
      exact Finset.disjoint_left.mp hAB
        ((mem_siteQubits (q := G.q)).mp (Finset.mem_inter.mp h1).2)
        ((mem_siteQubits (q := G.q)).mp (Finset.mem_inter.mp h2).2)
    have hcard_part :
        (errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp (G.i₀ - (h + 1)) pos)).card =
        (errorSupport e₀ ∩
            siteQubits G.q (lineSegInt c d ℓ s_perp (G.i₀ - (h + 1) + 1) (2 * pos))).card +
        (errorSupport e₀ ∩
            siteQubits G.q {lineSegMid c d ℓ s_perp (G.i₀ - (h + 1)) pos}).card +
        (errorSupport e₀ ∩
            siteQubits G.q (lineSegInt c d ℓ s_perp (G.i₀ - (h + 1) + 1) (2 * pos + 1))).card := by
      have hun : errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp (G.i₀ - (h + 1)) pos) =
          (errorSupport e₀ ∩
              siteQubits G.q (lineSegInt c d ℓ s_perp (G.i₀ - (h + 1) + 1) (2 * pos))) ∪
          (errorSupport e₀ ∩
              siteQubits G.q {lineSegMid c d ℓ s_perp (G.i₀ - (h + 1)) pos}) ∪
          (errorSupport e₀ ∩
              siteQubits G.q (lineSegInt c d ℓ s_perp (G.i₀ - (h + 1) + 1) (2 * pos + 1))) := by
        ext ⟨v, b⟩
        simp only [Finset.mem_inter, mem_siteQubits, Finset.mem_union, hpart]
        tauto
      rw [hun, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact hdisjQ hdisj1
      · exact Finset.disjoint_union_left.mpr ⟨hdisjQ hdisj2, hdisjQ hdisj3⟩
    unfold treeNode; dsimp only
    split_ifs with hmk
    · simp only [decide_eq_true_eq] at hmk
      rw [hcard_part]
      have hstep : (τ - β) * (1 + (treeNode c d e₀ ℓ s_perp β τ h (2 * pos)).2.2.2 +
          (treeNode c d e₀ ℓ s_perp β τ h (2 * pos + 1)).2.2.2) + β =
          ((τ - β) * (treeNode c d e₀ ℓ s_perp β τ h (2 * pos)).2.2.2 +
            (τ - β) * (treeNode c d e₀ ℓ s_perp β τ h (2 * pos + 1)).2.2.2) + τ := by
        have : (τ - β) * 1 + β = τ := by omega
        linarith
      omega
    · rw [hcard_part]
      have hstep : (τ - β) * (0 + (treeNode c d e₀ ℓ s_perp β τ h (2 * pos)).2.2.2 +
          (treeNode c d e₀ ℓ s_perp β τ h (2 * pos + 1)).2.2.2) =
          (τ - β) * (treeNode c d e₀ ℓ s_perp β τ h (2 * pos)).2.2.2 +
          (τ - β) * (treeNode c d e₀ ℓ s_perp β τ h (2 * pos + 1)).2.2.2 := by ring
      omega

/-- Number of marked level-`j` segments on grid line `ℓ` (depends ONLY on `s_perp`, not the
parallel shift!): `X_{ℓ, j}(s_perp)` (`main.tex:437`). -/
@[expose] def lineMarkedCount {G : GridSpec} (c d : Fin G.s₀) (e₀ : PauliError G.L G.q)
    (ℓ : GridLine G) (s_perp : Fin (2 ^ G.i₀)) (β τ j : ℕ) : ℕ :=
  ((Finset.range (2 ^ j)).filter fun pos ↦
    (treeNode c d e₀ ℓ s_perp β τ (G.i₀ - j) pos).2.1 = true).card

/-- Cardinality formula for `lineMarkedCount`. -/
theorem lineMarkedCount_eq_card {G : GridSpec} (c d : Fin G.s₀) (e₀ : PauliError G.L G.q)
    (ℓ : GridLine G) (s_perp : Fin (2 ^ G.i₀)) (β τ j : ℕ) :
    lineMarkedCount c d e₀ ℓ s_perp β τ j =
      ((Finset.range (2 ^ j)).filter fun pos ↦
        (treeNode c d e₀ ℓ s_perp β τ (G.i₀ - j) pos).2.1 = true).card := rfl

/-- Exact identity relating `∑_{j=1}^{i₀} X_{ℓ, j}` to the root `patchCount` sum, giving
`(τ - β) * ∑_{j=1}^{i₀} X_{ℓ, j}(s_perp) ≤ t(ℓ, e₀)` (`main.tex:446`). -/
theorem mul_sum_lineMarkedCount_le_crossings {G : GridSpec} (c d : Fin G.s₀)
    (e₀ : PauliError G.L G.q) (ℓ : GridLine G) (s_perp : Fin (2 ^ G.i₀))
    {β τ : ℕ} (hβτ : β ≤ τ) :
    (τ - β) * (∑ j ∈ Finset.Icc 1 G.i₀, lineMarkedCount c d e₀ ℓ s_perp β τ j) ≤
      lineCrossings c d ℓ e₀ := by
  have hsum_eq : ∀ h : ℕ, h < G.i₀ →
      ∑ pos ∈ Finset.range (2 ^ (G.i₀ - h)),
        (treeNode c d e₀ ℓ s_perp β τ h pos).2.2.2 =
      ∑ k ∈ Finset.range (h + 1),
        lineMarkedCount c d e₀ ℓ s_perp β τ (G.i₀ - k) := by
    intro h hh
    induction h with
    | zero =>
      rw [Nat.sub_zero, zero_add, Finset.sum_range_one]
      unfold lineMarkedCount
      rw [Nat.sub_zero, Nat.sub_self, Finset.card_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    | succ h ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hpow : 2 ^ (G.i₀ - h) = 2 * 2 ^ (G.i₀ - (h + 1)) := by
        have : G.i₀ - h = G.i₀ - (h + 1) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hpair : ∀ (n : ℕ) (f : ℕ → ℕ),
          ∑ pos ∈ Finset.range (2 * n), f pos =
            ∑ pos ∈ Finset.range n, (f (2 * pos) + f (2 * pos + 1)) := by
        intro n f
        induction n with
        | zero => simp
        | succ n ihn =>
          have : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
          rw [this, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihn]
          ring
      rw [hpow, hpair]
      have hmk_sum : lineMarkedCount c d e₀ ℓ s_perp β τ (G.i₀ - (h + 1)) =
          ∑ pos ∈ Finset.range (2 ^ (G.i₀ - (h + 1))),
            if (treeNode c d e₀ ℓ s_perp β τ (h + 1) pos).2.1 = true then 1 else 0 := by
        unfold lineMarkedCount
        have hsub : G.i₀ - (G.i₀ - (h + 1)) = h + 1 := by omega
        rw [hsub, Finset.card_filter]
      rw [hmk_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pos _ ↦ ?_
      simp only [treeNode, decide_eq_true_eq]
      split_ifs <;> ring
  have hi0 := G.hi₀
  have h1 := hsum_eq (G.i₀ - 1) (by omega)
  have hsub1 : G.i₀ - (G.i₀ - 1) = 1 := by omega
  have hreindex : ∑ j ∈ Finset.Icc 1 G.i₀, lineMarkedCount c d e₀ ℓ s_perp β τ j =
      ∑ k ∈ Finset.range (G.i₀ - 1 + 1), lineMarkedCount c d e₀ ℓ s_perp β τ (G.i₀ - k) := by
    refine Finset.sum_bij (fun j _ ↦ G.i₀ - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
      (fun k hk ↦ ⟨G.i₀ - k, ?_, ?_⟩) (fun j hj ↦ ?_)
    · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_range] at hk; omega
    · rw [Finset.mem_Icc] at hj; congr 1; omega
  rw [hreindex, ← h1, hsub1, Finset.mul_sum]
  have hdisj : (Finset.range (2 ^ 1) : Set ℕ).PairwiseDisjoint
      (fun pos ↦ errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp 1 pos)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hdisjS := lineSegInt_pairwiseDisjoint c d ℓ s_perp (j := 1) hi0 hp₁ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨v, b⟩ h1 h2
    exact Finset.disjoint_left.mp hdisjS
      ((mem_siteQubits (q := G.q)).mp (Finset.mem_inter.mp h1).2)
      ((mem_siteQubits (q := G.q)).mp (Finset.mem_inter.mp h2).2)
  have hbi_sub : (Finset.range (2 ^ 1)).biUnion
      (fun pos ↦ errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp 1 pos)) ⊆
      errorSupport e₀ ∩ siteQubits G.q (lineSites c d ℓ) := by
    refine Finset.biUnion_subset.mpr fun pos _ ⟨v, b⟩ hv ↦ ?_
    rw [Finset.mem_inter, mem_siteQubits] at hv ⊢
    exact ⟨hv.1, lineSegInt_subset_lineSites c d ℓ s_perp 1 pos hv.2⟩
  calc ∑ pos ∈ Finset.range (2 ^ 1),
        (τ - β) * (treeNode c d e₀ ℓ s_perp β τ (G.i₀ - 1) pos).2.2.2
      ≤ ∑ pos ∈ Finset.range (2 ^ 1),
          (errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp 1 pos)).card := by
        refine Finset.sum_le_sum fun pos _ ↦ ?_
        have hc := treeNode_charging c d e₀ ℓ s_perp hβτ (h := G.i₀ - 1) (by omega) pos
        rw [hsub1] at hc
        omega
    _ = ((Finset.range (2 ^ 1)).biUnion
          fun pos ↦ errorSupport e₀ ∩ siteQubits G.q (lineSegInt c d ℓ s_perp 1 pos)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (errorSupport e₀ ∩ siteQubits G.q (lineSites c d ℓ)).card := Finset.card_le_card hbi_sub
    _ = lineCrossings c d ℓ e₀ := rfl


end Papers.arxiv_2606_18145
