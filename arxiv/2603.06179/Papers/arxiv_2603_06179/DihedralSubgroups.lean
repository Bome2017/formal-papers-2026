module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Subgroups with Same Set of Orders of Elements", arXiv:2603.06179,
   https://arxiv.org/abs/2603.06179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06179.Defs
public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup

/-!
# Classification and Element-Order Sets of Subgroups of Finite Dihedral Groups

This module formalizes the subgroup classification of finite dihedral groups `DihedralGroup n`
(`0 < n`) into cyclic rotation subgroups (Type (1)) and dihedral reflection subgroups (Type (2)),
establishes the unique listing bijection `dihedralSubgroupListingEquiv`, and computes the exact
element-order sets `\pi_e(H)` of all Type (1) and Type (2) subgroups (`arXiv:2603.06179v1`),
formalized under standard Lean axioms. The canonical lattice model `DihedralClassCode n` and
join/meet formulas on `OrderClassPoset (DihedralGroup n)` appear in
`Papers.arxiv_2603_06179.DihedralClassCode`.

## Main declarations

* `Papers.arxiv_2603_06179.rotSubgroup`: the cyclic rotation subgroup `\langle r^d \rangle`
  (`Subgroup.zpowers (DihedralGroup.r (d : ZMod n))`) with cardinality, index, divisibility, and
  injectivity lemmas.
* `Papers.arxiv_2603_06179.reflDihedralSubgroup`: the dihedral reflection subgroup
  `\langle r^d, r^i s \rangle`, linked to `DihedralGroup.dihedralSubgroup`, with cardinality,
  index, isomorphism to `DihedralGroup (n / d)`, and uniqueness lemmas.
* `Papers.arxiv_2603_06179.IsTypeOneSubgroup`, `Papers.arxiv_2603_06179.IsTypeTwoSubgroup`,
  `Papers.arxiv_2603_06179.dihedralSubgroupListingEquiv`, and
  `Papers.arxiv_2603_06179.dihedralSubgroup_listing`: classification and unique listing of all
  subgroups of `DihedralGroup n` (`0 < n`) into Type (1) and Type (2) subgroups.
* `Papers.arxiv_2603_06179.elemOrderSet_rotSubgroup`,
  `Papers.arxiv_2603_06179.elemOrderSet_dihedralSubgroup`, and
  `Papers.arxiv_2603_06179.elemOrderSet_reflDihedralSubgroup`: exact formulas for `\pi_e(H)`.

## Source correspondence

* Section 1 (`Theorem 1.1`, `Remark 1`): `rotSubgroup`, `reflDihedralSubgroup`,
  `IsTypeOneSubgroup`, `IsTypeTwoSubgroup`, `dihedralSubgroupListingEquiv`,
  `dihedralSubgroup_listing`.
* Section 2 (`\pi_e(H)` formulas): `elemOrderSet_rotSubgroup`, `elemOrderSet_dihedralSubgroup`,
  `elemOrderSet_reflDihedralSubgroup`, `mk_rotSubgroup_eq_mk_reflDihedralSubgroup_of_two_dvd`,
  `mk_reflDihedralSubgroup_eq_zero`, `elemOrderSet_rotSubgroup_eq_one_two_iff`, and
  `elemOrderSet_reflDihedralSubgroup_eq_one_two_iff`.

## Formalization notes

* None in the subgroup classification (Theorem 1.1, Remark 1) and `\pi_e` computation
  formalized here.
-/

public section

namespace Papers.arxiv_2603_06179

/-! ### 1. Arithmetic and Divisibility Helpers -/

private lemma div_dvd_div_iff {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    n / d₁ ∣ n / d₂ ↔ d₂ ∣ d₁ := by
  have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hn
  have hq₁_pos : 0 < n / d₁ :=
    Nat.div_pos (Nat.le_of_dvd hn hd₁) (Nat.pos_of_dvd_of_pos hd₁ hn)
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (n / d₁) * d₁ = (n / d₁) * (k * d₂) := by
      calc (n / d₁) * d₁ = n := Nat.div_mul_cancel hd₁
        _ = (n / d₂) * d₂ := (Nat.div_mul_cancel hd₂).symm
        _ = (n / d₁) * (k * d₂) := by rw [hk, mul_assoc]
    exact ⟨k, (Nat.eq_of_mul_eq_mul_left hq₁_pos hmul).trans (mul_comm k d₂)⟩
  · rintro ⟨k, rfl⟩
    have hmul : (n / (d₂ * k)) * k * d₂ = (n / d₂) * d₂ := by
      calc (n / (d₂ * k)) * k * d₂ = (n / (d₂ * k)) * (d₂ * k) := by ring
        _ = (n / d₂) * d₂ := (Nat.div_mul_cancel hd₁).trans (Nat.div_mul_cancel hd₂).symm
    exact ⟨k, (Nat.eq_of_mul_eq_mul_right hd₂_pos hmul).symm⟩

private lemma insert_two_dvd_one : insert 2 {m : ℕ | m ∣ 1} = ({1, 2} : Set ℕ) := by
  ext m; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Nat.dvd_one, Set.mem_singleton_iff]
  tauto

/-! ### 2. Type (1) and Type (2) Subgroups of `DihedralGroup n` -/

/-- The cyclic rotation subgroup `\langle r^d \rangle` of `DihedralGroup n`. -/
@[expose] def rotSubgroup (n d : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.zpowers (DihedralGroup.r (d : ZMod n))

/-- Definitional unfolding of `rotSubgroup`. -/
theorem rotSubgroup_def (n d : ℕ) :
    rotSubgroup n d = Subgroup.zpowers (DihedralGroup.r (d : ZMod n)) := rfl

/-- The generating rotation `r d` lies in `rotSubgroup n d`. -/
@[simp] theorem r_natCast_mem_rotSubgroup (n d : ℕ) :
    DihedralGroup.r (d : ZMod n) ∈ rotSubgroup n d := Subgroup.mem_zpowers _

/-- Every `rotSubgroup n d` is contained in the rotation subgroup `TauCeti.dihedralRotations n`. -/
theorem rotSubgroup_le_rotations (n d : ℕ) :
    rotSubgroup n d ≤ TauCeti.dihedralRotations n :=
  Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _)

/-- No reflection belongs to `rotSubgroup n d`. -/
@[simp] theorem sr_notMem_rotSubgroup (n d : ℕ) (k : ZMod n) :
    DihedralGroup.sr k ∉ rotSubgroup n d := fun h =>
  TauCeti.sr_notMem_dihedralRotations k (rotSubgroup_le_rotations n d h)

/-- `rotSubgroup n n` is the trivial subgroup `⊥`. -/
@[simp] theorem rotSubgroup_self (n : ℕ) : rotSubgroup n n = ⊥ := by
  rw [rotSubgroup_def, ZMod.natCast_self, DihedralGroup.r_zero, Subgroup.zpowers_one_eq_bot]

/-- `rotSubgroup n 1` equals the full rotation subgroup `TauCeti.dihedralRotations n`. -/
@[simp] theorem rotSubgroup_one (n : ℕ) : rotSubgroup n 1 = TauCeti.dihedralRotations n := by
  refine le_antisymm (rotSubgroup_le_rotations n 1) fun g hg => ?_
  obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hg
  refine Subgroup.mem_zpowers_iff.mpr ⟨ZMod.cast i, ?_⟩
  rw [DihedralGroup.r_zpow, Nat.cast_one, one_mul, ZMod.intCast_zmod_cast]

/-- For `0 < n` and `d ∣ n`, the element `DihedralGroup.r (d : ZMod n)` has order `n / d`. -/
theorem orderOf_r_natCast_of_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    orderOf (DihedralGroup.r (d : ZMod n)) = n / d := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← DihedralGroup.r_one_pow, orderOf_pow, DihedralGroup.orderOf_r_one, Nat.gcd_eq_right hd]

/-- For `0 < n` and `d ∣ n`, `rotSubgroup n d` has cardinality `n / d`. -/
theorem natCard_rotSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    Nat.card ↥(rotSubgroup n d) = n / d := by
  rw [rotSubgroup_def, Nat.card_zpowers, orderOf_r_natCast_of_dvd hn hd]

/-- For `0 < n` and `d ∣ n`, `rotSubgroup n d` has index `2 * d` in `DihedralGroup n`. -/
theorem index_rotSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    (rotSubgroup n d).index = 2 * d := by
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have h := (rotSubgroup n d).card_mul_index
  rw [natCard_rotSubgroup hn hd, DihedralGroup.nat_card] at h
  have hmul : (n / d) * (rotSubgroup n d).index = (n / d) * (2 * d) := by
    calc (n / d) * (rotSubgroup n d).index = 2 * n := h
      _ = 2 * ((n / d) * d) := by rw [Nat.div_mul_cancel hd]
      _ = (n / d) * (2 * d) := by ring
  exact Nat.eq_of_mul_eq_mul_left hq_pos hmul

/-- Every `rotSubgroup n d` is cyclic. -/
instance isCyclic_rotSubgroup (n d : ℕ) : IsCyclic (rotSubgroup n d) := by
  rw [rotSubgroup_def]; infer_instance

/-- For `0 < n` and `d₁, d₂ ∣ n`, `rotSubgroup n d₁ ≤ rotSubgroup n d₂` iff `d₂ ∣ d₁`. -/
theorem rotSubgroup_le_iff {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    rotSubgroup n d₁ ≤ rotSubgroup n d₂ ↔ d₂ ∣ d₁ := by
  constructor
  · intro hle
    have hord := orderOf_dvd_of_mem_zpowers (hle (r_natCast_mem_rotSubgroup n d₁))
    rw [orderOf_r_natCast_of_dvd hn hd₁, orderOf_r_natCast_of_dvd hn hd₂] at hord
    exact (div_dvd_div_iff hn hd₁ hd₂).mp hord
  · rintro ⟨k, rfl⟩
    rw [rotSubgroup_def, Subgroup.zpowers_le]
    refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), ?_⟩
    rw [DihedralGroup.r_zpow, Int.cast_natCast, ← Nat.cast_mul]

/-- For `0 < n` and `d₁, d₂ ∣ n`, `rotSubgroup n d₁ = rotSubgroup n d₂` iff `d₁ = d₂`. -/
theorem rotSubgroup_eq_iff {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    rotSubgroup n d₁ = rotSubgroup n d₂ ↔ d₁ = d₂ :=
  ⟨fun heq => Nat.dvd_antisymm ((rotSubgroup_le_iff hn hd₂ hd₁).mp heq.ge)
    ((rotSubgroup_le_iff hn hd₁ hd₂).mp heq.le), fun heq => heq ▸ rfl⟩

/-- The dihedral reflection subgroup `\langle r^d, r^i s \rangle` of `DihedralGroup n`. -/
@[expose] def reflDihedralSubgroup (n d i : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.closure
    {DihedralGroup.r (d : ZMod n), DihedralGroup.r (i : ZMod n) * DihedralGroup.sr 0}

/-- Definitional unfolding of `reflDihedralSubgroup`. -/
theorem reflDihedralSubgroup_def (n d i : ℕ) :
    reflDihedralSubgroup n d i =
      Subgroup.closure
        {DihedralGroup.r (d : ZMod n), DihedralGroup.r (i : ZMod n) * DihedralGroup.sr 0} := rfl

/-- The generating rotation `r d` belongs to `reflDihedralSubgroup n d i`. -/
@[simp] theorem r_natCast_mem_reflDihedralSubgroup (n d i : ℕ) :
    DihedralGroup.r (d : ZMod n) ∈ reflDihedralSubgroup n d i := Subgroup.subset_closure (by simp)

/-- The generating reflection `r i * s` belongs to `reflDihedralSubgroup n d i`. -/
theorem r_mul_sr_mem_reflDihedralSubgroup (n d i : ℕ) :
    DihedralGroup.r (i : ZMod n) * DihedralGroup.sr 0 ∈ reflDihedralSubgroup n d i :=
  Subgroup.subset_closure (by simp)

/-- The reflection `sr (-i)` belongs to `reflDihedralSubgroup n d i`. -/
@[simp] theorem sr_neg_mem_reflDihedralSubgroup (n d i : ℕ) :
    DihedralGroup.sr (-(i : ZMod n)) ∈ reflDihedralSubgroup n d i := by
  have h := r_mul_sr_mem_reflDihedralSubgroup n d i
  rwa [DihedralGroup.r_mul_sr, zero_sub] at h

/-- No `reflDihedralSubgroup n d i` is contained in `TauCeti.dihedralRotations n`. -/
@[simp] theorem reflDihedralSubgroup_not_le_rotations (n d i : ℕ) :
    ¬ reflDihedralSubgroup n d i ≤ TauCeti.dihedralRotations n := fun hle =>
  TauCeti.sr_notMem_dihedralRotations _ (hle (sr_neg_mem_reflDihedralSubgroup n d i))

/-- No `rotSubgroup` can equal a `reflDihedralSubgroup`. -/
theorem rotSubgroup_ne_reflDihedralSubgroup (n d₁ d₂ i : ℕ) :
    rotSubgroup n d₁ ≠ reflDihedralSubgroup n d₂ i := fun h =>
  reflDihedralSubgroup_not_le_rotations n d₂ i (h ▸ rotSubgroup_le_rotations n d₁)

/-- For `0 < n` and `d ∣ n`, `reflDihedralSubgroup n d i` equals
`DihedralGroup.dihedralSubgroup n (n / d) (-i)`. -/
theorem reflDihedralSubgroup_eq_dihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) :
    reflDihedralSubgroup n d i = DihedralGroup.dihedralSubgroup n (n / d) (-(i : ZMod n)) := by
  rw [reflDihedralSubgroup_def, DihedralGroup.dihedralSubgroup_def,
    Nat.div_div_self hd hn.ne', DihedralGroup.r_mul_sr, zero_sub]

/-- For `0 < n` and `d ∣ n`, `reflDihedralSubgroup n d 0` equals
`DihedralGroup.dihedralSubgroup n (n / d) 0`. -/
theorem reflDihedralSubgroup_zero_eq_dihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    reflDihedralSubgroup n d 0 = DihedralGroup.dihedralSubgroup n (n / d) 0 := by
  rw [reflDihedralSubgroup_eq_dihedralSubgroup hn hd 0, Nat.cast_zero, neg_zero]

/-- For `0 < n` and `q ∣ n`, `DihedralGroup.dihedralSubgroup n q 0` equals
`reflDihedralSubgroup n (n / q) 0`. -/
theorem dihedralSubgroup_zero_eq_reflDihedralSubgroup {n q : ℕ} (hn : 0 < n) (hq : q ∣ n) :
    DihedralGroup.dihedralSubgroup n q 0 = reflDihedralSubgroup n (n / q) 0 := by
  rw [reflDihedralSubgroup_zero_eq_dihedralSubgroup hn (Nat.div_dvd_of_dvd hq),
    Nat.div_div_self hq hn.ne']

/-- For `0 < n` and `d ∣ n`, the intersection of `reflDihedralSubgroup n d i` with the rotation
subgroup `TauCeti.dihedralRotations n` is `rotSubgroup n d`. -/
@[simp] theorem reflDihedralSubgroup_inf_rotations {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) :
    reflDihedralSubgroup n d i ⊓ TauCeti.dihedralRotations n = rotSubgroup n d := by
  rw [reflDihedralSubgroup_eq_dihedralSubgroup hn hd i,
    DihedralGroup.dihedralSubgroup_inf_rotations hn (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd hn.ne', rotSubgroup_def]

/-- For `0 < n` and `d ∣ n`, a rotation `r k` belongs to `reflDihedralSubgroup n d i` iff it
belongs to `rotSubgroup n d`. -/
theorem mem_reflDihedralSubgroup_r_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) (k : ZMod n) :
    DihedralGroup.r k ∈ reflDihedralSubgroup n d i ↔ DihedralGroup.r k ∈ rotSubgroup n d := by
  have h1 : DihedralGroup.r k ∈ reflDihedralSubgroup n d i ↔
      DihedralGroup.r k ∈ reflDihedralSubgroup n d i ⊓ TauCeti.dihedralRotations n :=
    (and_iff_left (TauCeti.r_mem_dihedralRotations k)).symm
  rw [h1, reflDihedralSubgroup_inf_rotations hn hd i]

/-- For `0 < n` and `d ∣ n`, a reflection `sr k` belongs to `reflDihedralSubgroup n d i` iff
`r (k + i)` belongs to `rotSubgroup n d`. -/
theorem sr_mem_reflDihedralSubgroup_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) (k : ZMod n) :
    DihedralGroup.sr k ∈ reflDihedralSubgroup n d i ↔
      DihedralGroup.r (k + (i : ZMod n)) ∈ rotSubgroup n d := by
  have hsr : DihedralGroup.sr (-(i : ZMod n)) ∈ reflDihedralSubgroup n d i :=
    sr_neg_mem_reflDihedralSubgroup n d i
  have hprod : DihedralGroup.sr (-(i : ZMod n)) * DihedralGroup.sr k =
      DihedralGroup.r (k + (i : ZMod n)) := by rw [DihedralGroup.sr_mul_sr, sub_neg_eq_add]
  constructor
  · intro hk
    have hmul := mul_mem hsr hk; rw [hprod] at hmul
    exact (mem_reflDihedralSubgroup_r_iff hn hd i _).mp hmul
  · intro hk
    have hmul := mul_mem hsr ((mem_reflDihedralSubgroup_r_iff hn hd i _).mpr hk)
    rwa [← hprod, ← mul_assoc, DihedralGroup.sr_mul_self, one_mul] at hmul

/-- For `0 < n` and `d ∣ n`, `reflDihedralSubgroup n d i` has cardinality `2 * (n / d)`. -/
theorem natCard_reflDihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) :
    Nat.card ↥(reflDihedralSubgroup n d i) = 2 * (n / d) := by
  rw [reflDihedralSubgroup_eq_dihedralSubgroup hn hd i,
    DihedralGroup.natCard_dihedralSubgroup hn (Nat.div_dvd_of_dvd hd)]

/-- For `0 < n` and `d ∣ n`, `reflDihedralSubgroup n d i` has index `d` in `DihedralGroup n`. -/
theorem index_reflDihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) :
    (reflDihedralSubgroup n d i).index = d := by
  have h2q_pos : 0 < 2 * (n / d) :=
    mul_pos two_pos (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn))
  have h := (reflDihedralSubgroup n d i).card_mul_index
  rw [natCard_reflDihedralSubgroup hn hd i, DihedralGroup.nat_card] at h
  have hmul : (2 * (n / d)) * (reflDihedralSubgroup n d i).index = (2 * (n / d)) * d := by
    calc (2 * (n / d)) * (reflDihedralSubgroup n d i).index = 2 * n := h
      _ = 2 * ((n / d) * d) := by rw [Nat.div_mul_cancel hd]
      _ = (2 * (n / d)) * d := by ring
  exact Nat.eq_of_mul_eq_mul_left h2q_pos hmul

/-- Explicit group isomorphism `reflDihedralSubgroup n d i ≃* DihedralGroup (n / d)`
for `0 < n` and `d ∣ n`. -/
def reflDihedralSubgroupMulEquiv {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) :
    reflDihedralSubgroup n d i ≃* DihedralGroup (n / d) :=
  (MulEquiv.subgroupCongr (reflDihedralSubgroup_eq_dihedralSubgroup hn hd i)).trans
    (DihedralGroup.dihedralSubgroupMulEquiv hn (Nat.div_dvd_of_dvd hd) (-(i : ZMod n)))

/-- For `0 < n` and `d₁, d₂ ∣ n` with `i₁ < d₁` and `i₂ < d₂`, two Type (2) subgroups
`reflDihedralSubgroup n d₁ i₁` and `reflDihedralSubgroup n d₂ i₂` are equal iff `d₁ = d₂` and
`i₁ = i₂`. -/
theorem reflDihedralSubgroup_eq_iff {n d₁ d₂ i₁ i₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hi₁ : i₁ < d₁) (hi₂ : i₂ < d₂) :
    reflDihedralSubgroup n d₁ i₁ = reflDihedralSubgroup n d₂ i₂ ↔ d₁ = d₂ ∧ i₁ = i₂ := by
  constructor
  · intro heq
    have hd_eq : d₁ = d₂ := by
      have hidx := congrArg Subgroup.index heq
      rwa [index_reflDihedralSubgroup hn hd₁ i₁, index_reflDihedralSubgroup hn hd₂ i₂] at hidx
    refine ⟨hd_eq, ?_⟩
    subst hd_eq
    have hmem : DihedralGroup.sr (-(i₁ : ZMod n)) ∈ reflDihedralSubgroup n d₁ i₂ :=
      heq ▸ sr_neg_mem_reflDihedralSubgroup n d₁ i₁
    rw [sr_mem_reflDihedralSubgroup_iff hn hd₁ i₂] at hmem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [DihedralGroup.r_zpow] at hk
    have hmod := (congrArg (ZMod.castHom hd₁ (ZMod d₁)) (DihedralGroup.r.inj hk)).symm
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_add, map_neg,
      map_natCast, map_natCast, neg_add_eq_zero] at hmod
    have : NeZero d₁ := ⟨(Nat.pos_of_dvd_of_pos hd₁ hn).ne'⟩
    have hval := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast_of_lt hi₁, ZMod.val_natCast_of_lt hi₂] at hval
  · rintro ⟨rfl, rfl⟩; rfl

private lemma reflDihedralSubgroup_cast_eq_dihedralSubgroup {n q : ℕ} (hn : 0 < n) (hq : q ∣ n)
    (j : ZMod n) :
    have hd : n / q ∣ n := Nat.div_dvd_of_dvd hq
    have : NeZero (n / q) := ⟨(Nat.pos_of_dvd_of_pos hd hn).ne'⟩
    let j₀ : ZMod (n / q) := -(ZMod.castHom hd (ZMod (n / q)) j)
    reflDihedralSubgroup n (n / q) j₀.val = DihedralGroup.dihedralSubgroup n q j := by
  have hd : n / q ∣ n := Nat.div_dvd_of_dvd hq
  have : NeZero (n / q) := ⟨(Nat.pos_of_dvd_of_pos hd hn).ne'⟩
  dsimp only
  rw [reflDihedralSubgroup_eq_dihedralSubgroup hn hd _, Nat.div_div_self hq hn.ne']
  have hcast : ZMod.castHom (Nat.div_dvd_of_dvd hq) (ZMod (n / q))
      (-(((-(ZMod.castHom hd (ZMod (n / q)) j) : ZMod (n / q)).val : ℕ) : ZMod n)) =
      ZMod.castHom (Nat.div_dvd_of_dvd hq) (ZMod (n / q)) j := by
    rw [map_neg, map_natCast, ZMod.natCast_zmod_val, neg_neg]
  ext g; rcases g with a | b
  · simp only [DihedralGroup.mem_dihedralSubgroup_r_iff hn hq]
  · simp only [DihedralGroup.mem_dihedralSubgroup_sr_iff hn hq, hcast]

/-- Predicate distinguishing cyclic rotation subgroups `\langle r^d \rangle` with `d ∣ n`. -/
def IsTypeOneSubgroup {n : ℕ} (H : Subgroup (DihedralGroup n)) : Prop :=
  ∃ d : ℕ, d ∣ n ∧ H = rotSubgroup n d

/-- Definitional unfolding of `IsTypeOneSubgroup`. -/
theorem isTypeOneSubgroup_def {n : ℕ} (H : Subgroup (DihedralGroup n)) :
    IsTypeOneSubgroup H ↔ ∃ d : ℕ, d ∣ n ∧ H = rotSubgroup n d := Iff.rfl

/-- Predicate distinguishing dihedral reflection subgroups `\langle r^d, r^i s \rangle` with
`d ∣ n` and `0 ≤ i < d`. -/
def IsTypeTwoSubgroup {n : ℕ} (H : Subgroup (DihedralGroup n)) : Prop :=
  ∃ d i : ℕ, d ∣ n ∧ i < d ∧ H = reflDihedralSubgroup n d i

/-- Definitional unfolding of `IsTypeTwoSubgroup`. -/
theorem isTypeTwoSubgroup_def {n : ℕ} (H : Subgroup (DihedralGroup n)) :
    IsTypeTwoSubgroup H ↔ ∃ d i : ℕ, d ∣ n ∧ i < d ∧ H = reflDihedralSubgroup n d i := Iff.rfl

/-- For `0 < n`, a subgroup of `DihedralGroup n` is of Type (1) iff it lies inside the rotation
subgroup `TauCeti.dihedralRotations n`. -/
theorem isTypeOneSubgroup_iff_le_rotations {n : ℕ} (hn : 0 < n)
    {H : Subgroup (DihedralGroup n)} :
    IsTypeOneSubgroup H ↔ H ≤ TauCeti.dihedralRotations n := by
  constructor
  · rintro ⟨d, _, rfl⟩; exact rotSubgroup_le_rotations n d
  · intro hle
    have hspec := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hle
    exact ⟨n / Nat.card H, Nat.div_dvd_of_dvd hspec.1, hspec.2⟩

/-- For `0 < n`, a subgroup of `DihedralGroup n` is of Type (2) iff it is not contained in
`TauCeti.dihedralRotations n`. -/
theorem isTypeTwoSubgroup_iff_not_le_rotations {n : ℕ} (hn : 0 < n)
    {H : Subgroup (DihedralGroup n)} :
    IsTypeTwoSubgroup H ↔ ¬ H ≤ TauCeti.dihedralRotations n := by
  constructor
  · rintro ⟨d, i, _, _, rfl⟩; exact reflDihedralSubgroup_not_le_rotations n d i
  · intro hle
    have hspec := DihedralGroup.subgroup_closure_r_sr hn hle
    set q := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
    obtain ⟨j, _, hHeq⟩ := hspec.2
    have hdihed : H = DihedralGroup.dihedralSubgroup n q j := by
      simpa [DihedralGroup.dihedralSubgroup_def] using hHeq
    have hd : n / q ∣ n := Nat.div_dvd_of_dvd hspec.1
    have : NeZero (n / q) := ⟨(Nat.pos_of_dvd_of_pos hd hn).ne'⟩
    let j₀ : ZMod (n / q) := -(ZMod.castHom hd (ZMod (n / q)) j)
    exact ⟨n / q, j₀.val, hd, j₀.val_lt,
      hdihed.trans (reflDihedralSubgroup_cast_eq_dihedralSubgroup hn hspec.1 j).symm⟩

/-- No subgroup of `DihedralGroup n` can simultaneously be of Type (1) and Type (2). -/
theorem not_isTypeOneSubgroup_and_isTypeTwoSubgroup {n : ℕ} (H : Subgroup (DihedralGroup n)) :
    ¬ (IsTypeOneSubgroup H ∧ IsTypeTwoSubgroup H) := by
  rintro ⟨⟨d₁, _, h₁⟩, ⟨d₂, i, _, _, h₂⟩⟩
  exact rotSubgroup_ne_reflDihedralSubgroup n d₁ d₂ i (h₁.symm.trans h₂)

/-- For `0 < n`, every subgroup of `DihedralGroup n` is either of Type (1) or of Type (2). -/
theorem isTypeOneSubgroup_or_isTypeTwoSubgroup {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    IsTypeOneSubgroup H ∨ IsTypeTwoSubgroup H := by
  by_cases hle : H ≤ TauCeti.dihedralRotations n
  · exact Or.inl ((isTypeOneSubgroup_iff_le_rotations hn).mpr hle)
  · exact Or.inr ((isTypeTwoSubgroup_iff_not_le_rotations hn).mpr hle)

/-- Explicit bijection between all subgroups of `DihedralGroup n` (`0 < n`) and the disjoint
union of Type (1) parameters `d ∣ n` and Type (2) parameters `(d, i)` with `d ∣ n` and
`0 ≤ i < d`. -/
noncomputable def dihedralSubgroupListingEquiv {n : ℕ} (hn : 0 < n) :
    Subgroup (DihedralGroup n) ≃
      DivisorLattice n ⊕ ((d : DivisorLattice n) × Fin d.1) where
  toFun H :=
    let _ := Classical.propDecidable
    if hle : H ≤ TauCeti.dihedralRotations n then
      let hspec := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hle
      Sum.inl ⟨n / Nat.card H, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hspec.1, hn.ne'⟩⟩
    else
      let hspec := DihedralGroup.subgroup_closure_r_sr hn hle
      let q := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
      have hd : n / q ∣ n := Nat.div_dvd_of_dvd hspec.1
      have : NeZero (n / q) := ⟨(Nat.pos_of_dvd_of_pos hd hn).ne'⟩
      let j₀ : ZMod (n / q) := -(ZMod.castHom hd (ZMod (n / q)) hspec.2.choose)
      Sum.inr ⟨⟨n / q, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩, ⟨j₀.val, j₀.val_lt⟩⟩
  invFun
    | Sum.inl d => rotSubgroup n d.1
    | Sum.inr ⟨d, i⟩ => reflDihedralSubgroup n d.1 i.1
  left_inv H := by
    classical
    dsimp only
    split_ifs with hle
    · exact (DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hle).2.symm
    · have hspec := DihedralGroup.subgroup_closure_r_sr hn hle
      have hHeq : H = DihedralGroup.dihedralSubgroup n
          (Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)) hspec.2.choose := by
        simpa [DihedralGroup.dihedralSubgroup_def] using hspec.2.choose_spec.2
      exact (reflDihedralSubgroup_cast_eq_dihedralSubgroup hn hspec.1 hspec.2.choose).trans
        hHeq.symm
  right_inv p := by
    classical
    have hinv_inj : Function.Injective (fun x :
        DivisorLattice n ⊕ ((d : DivisorLattice n) × Fin d.1) =>
        match x with
        | Sum.inl d => rotSubgroup n d.1
        | Sum.inr ⟨d, i⟩ => reflDihedralSubgroup n d.1 i.1) := by
      rintro (d₁ | ⟨d₁, i₁⟩) (d₂ | ⟨d₂, i₂⟩) heq
      · exact congrArg Sum.inl (Subtype.ext ((rotSubgroup_eq_iff hn
          (Nat.dvd_of_mem_divisors d₁.2) (Nat.dvd_of_mem_divisors d₂.2)).mp heq))
      · exact absurd heq (rotSubgroup_ne_reflDihedralSubgroup n d₁.1 d₂.1 i₂.1)
      · exact absurd heq.symm (rotSubgroup_ne_reflDihedralSubgroup n d₂.1 d₁.1 i₁.1)
      · obtain ⟨hd_eq, hi_eq⟩ := (reflDihedralSubgroup_eq_iff hn
          (Nat.dvd_of_mem_divisors d₁.2) (Nat.dvd_of_mem_divisors d₂.2) i₁.2 i₂.2).mp heq
        have hd_sub : d₁ = d₂ := Subtype.ext hd_eq; subst hd_sub
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hi_eq)))
    apply hinv_inj; dsimp only; split_ifs with hle
    · cases p with
      | inl d => exact (DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hle).2.symm
      | inr p => exact absurd hle (reflDihedralSubgroup_not_le_rotations n p.1.1 p.2.1)
    · cases p with
      | inl d => exact absurd (rotSubgroup_le_rotations n d.1) hle
      | inr p =>
        have hspec := DihedralGroup.subgroup_closure_r_sr hn hle
        have hHeq : reflDihedralSubgroup n p.1.1 p.2.1 = DihedralGroup.dihedralSubgroup n
            (Nat.card ↥(reflDihedralSubgroup n p.1.1 p.2.1 ⊓ TauCeti.dihedralRotations n))
            hspec.2.choose := by
          simpa [DihedralGroup.dihedralSubgroup_def] using hspec.2.choose_spec.2
        exact (reflDihedralSubgroup_cast_eq_dihedralSubgroup hn hspec.1 hspec.2.choose).trans
          hHeq.symm

@[simp] theorem dihedralSubgroupListingEquiv_symm_inl {n : ℕ} (hn : 0 < n)
    (d : DivisorLattice n) :
    (dihedralSubgroupListingEquiv hn).symm (Sum.inl d) = rotSubgroup n d.1 := by
  unfold dihedralSubgroupListingEquiv; rfl

@[simp] theorem dihedralSubgroupListingEquiv_symm_inr {n : ℕ} (hn : 0 < n)
    (p : (d : DivisorLattice n) × Fin d.1) :
    (dihedralSubgroupListingEquiv hn).symm (Sum.inr p) = reflDihedralSubgroup n p.1.1 p.2.1 := by
  unfold dihedralSubgroupListingEquiv; rfl

@[simp] theorem dihedralSubgroupListingEquiv_rotSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    dihedralSubgroupListingEquiv hn (rotSubgroup n d) =
      Sum.inl ⟨d, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩ := by
  apply (dihedralSubgroupListingEquiv hn).symm.injective
  rw [Equiv.symm_apply_apply,
    dihedralSubgroupListingEquiv_symm_inl hn ⟨d, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩]

@[simp] theorem dihedralSubgroupListingEquiv_reflDihedralSubgroup {n d : ℕ} (hn : 0 < n)
    (hd : d ∣ n) (i : Fin d) :
    dihedralSubgroupListingEquiv hn (reflDihedralSubgroup n d i.1) =
      Sum.inr ⟨⟨d, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩, i⟩ := by
  apply (dihedralSubgroupListingEquiv hn).symm.injective
  rw [Equiv.symm_apply_apply,
    dihedralSubgroupListingEquiv_symm_inr hn ⟨⟨d, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩, i⟩]

/-- Complete unique listing and index characterization of all subgroups of `DihedralGroup n`
for `0 < n`: every subgroup is cyclic of Type (1) (`\langle r^d \rangle` with `d ∣ n` and index
`2 * d`) or dihedral of Type (2) (`\langle r^d, r^i s \rangle` with `d ∣ n`, `i < d`, and index
`d`), and occurs uniquely in this listing. -/
theorem dihedralSubgroup_listing {n : ℕ} (hn : 0 < n) (H : Subgroup (DihedralGroup n)) :
    (∃! x : DivisorLattice n ⊕ ((d : DivisorLattice n) × Fin d.1),
      H = (dihedralSubgroupListingEquiv hn).symm x) ∧
    ((∃! d : ℕ, d ∣ n ∧ H = rotSubgroup n d ∧ IsCyclic H ∧ H.index = 2 * d) ∧
        ¬ IsTypeTwoSubgroup H ∨
      (∃! p : Σ d : ℕ, Fin d, p.1 ∣ n ∧ H = reflDihedralSubgroup n p.1 p.2.1 ∧
        Nonempty (H ≃* DihedralGroup (n / p.1)) ∧ H.index = p.1) ∧
        ¬ IsTypeOneSubgroup H) := by
  refine ⟨⟨dihedralSubgroupListingEquiv hn H,
    ((dihedralSubgroupListingEquiv hn).symm_apply_apply H).symm,
    fun y hy => ((dihedralSubgroupListingEquiv hn).eq_symm_apply.mp hy).symm⟩, ?_⟩
  rcases isTypeOneSubgroup_or_isTypeTwoSubgroup hn H with h1 | h2
  · left; obtain ⟨d, hd, rfl⟩ := h1
    refine ⟨⟨d, ⟨hd, rfl, isCyclic_rotSubgroup n d, index_rotSubgroup hn hd⟩, ?_⟩, ?_⟩
    · rintro d' ⟨hd', heq, _, _⟩; exact ((rotSubgroup_eq_iff hn hd hd').mp heq).symm
    · exact fun h2 => not_isTypeOneSubgroup_and_isTypeTwoSubgroup (rotSubgroup n d)
        ⟨⟨d, hd, rfl⟩, h2⟩
  · right; obtain ⟨d, i, hd, hi, rfl⟩ := h2
    refine ⟨⟨⟨d, ⟨i, hi⟩⟩, ⟨hd, rfl, ⟨reflDihedralSubgroupMulEquiv hn hd i⟩,
      index_reflDihedralSubgroup hn hd i⟩, ?_⟩, ?_⟩
    · rintro ⟨d', ⟨i', hi'⟩⟩ ⟨hd', heq, _, _⟩
      obtain ⟨hd_eq, hi_eq⟩ := (reflDihedralSubgroup_eq_iff hn hd hd' hi hi').mp heq
      subst hd_eq; exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_eq.symm))
    · exact fun h1 => not_isTypeOneSubgroup_and_isTypeTwoSubgroup (reflDihedralSubgroup n d i)
        ⟨h1, ⟨d, i, hd, hi, rfl⟩⟩

/-! ### 3. Element-Order Sets of Subgroups of `DihedralGroup n` -/

/-- For `0 < n` and `d ∣ n`, the element-order set of `rotSubgroup n d` is `{m : ℕ | m ∣ n / d}`. -/
@[simp] theorem elemOrderSet_rotSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    elemOrderSet (rotSubgroup n d) = {m : ℕ | m ∣ n / d} := by
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have hord := orderOf_r_natCast_of_dvd hn hd
  rw [rotSubgroup_def, elemOrderSet_zpowers_eq_divisors_of_pos (hord.symm ▸ hq_pos), hord]
  ext m; simp [Nat.mem_divisors, hq_pos.ne']

/-- For `0 < n` and `d ∣ n`, `2 ∈ elemOrderSet (rotSubgroup n d)` iff `2 ∣ n / d`. -/
theorem two_mem_elemOrderSet_rotSubgroup_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    2 ∈ elemOrderSet (rotSubgroup n d) ↔ 2 ∣ n / d := by
  rw [elemOrderSet_rotSubgroup hn hd]; rfl

/-- For `0 < n` and `q ∣ n`, the element-order set of `DihedralGroup.dihedralSubgroup n q j`
is `insert 2 {m : ℕ | m ∣ q}`. -/
@[simp] theorem elemOrderSet_dihedralSubgroup {n q : ℕ} (hn : 0 < n) (hq : q ∣ n) (j : ZMod n) :
    elemOrderSet (DihedralGroup.dihedralSubgroup n q j) = insert 2 {m : ℕ | m ∣ q} := by
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq hn
  have hord : orderOf (DihedralGroup.r ((n / q : ℕ) : ZMod n)) = q := by
    rw [orderOf_r_natCast_of_dvd hn (Nat.div_dvd_of_dvd hq), Nat.div_div_self hq hn.ne']
  refine Set.Subset.antisymm ?_ ?_
  · rintro m ⟨g, hg, rfl⟩; rcases g with i | k
    · right
      have hi : DihedralGroup.r i ∈
          Subgroup.zpowers (DihedralGroup.r ((n / q : ℕ) : ZMod n)) := by
        rw [← DihedralGroup.dihedralSubgroup_inf_rotations hn hq j]
        exact ⟨hg, TauCeti.r_mem_dihedralRotations i⟩
      have hdvd := orderOf_dvd_of_mem_zpowers hi; rwa [hord] at hdvd
    · exact Or.inl (DihedralGroup.orderOf_sr k)
  · intro m hm; rcases hm with rfl | hm_dvd_q
    · exact ⟨DihedralGroup.sr j, DihedralGroup.sr_mem_dihedralSubgroup n q j,
        DihedralGroup.orderOf_sr j⟩
    · have hle : Subgroup.zpowers (DihedralGroup.r ((n / q : ℕ) : ZMod n)) ≤
          DihedralGroup.dihedralSubgroup n q j :=
        Subgroup.zpowers_le.mpr (DihedralGroup.r_div_mem_dihedralSubgroup n q j)
      have hord_pos : 0 < orderOf (DihedralGroup.r ((n / q : ℕ) : ZMod n)) := hord.symm ▸ hq_pos
      apply elemOrderSet_mono hle
      rw [elemOrderSet_zpowers_eq_divisors_of_pos hord_pos, hord]
      exact Nat.mem_divisors.mpr ⟨hm_dvd_q, hq_pos.ne'⟩

/-- For `0 < n` and `d ∣ n`, the element-order set of `reflDihedralSubgroup n d i` is
`insert 2 {m : ℕ | m ∣ n / d}`, independent of `i`. -/
@[simp] theorem elemOrderSet_reflDihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) :
    elemOrderSet (reflDihedralSubgroup n d i) = insert 2 {m : ℕ | m ∣ n / d} := by
  rw [reflDihedralSubgroup_eq_dihedralSubgroup hn hd i,
    elemOrderSet_dihedralSubgroup hn (Nat.div_dvd_of_dvd hd)]

/-- For `0 < n` and `d ∣ n`, `2 ∈ elemOrderSet (reflDihedralSubgroup n d i)`. -/
theorem two_mem_elemOrderSet_reflDihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (i : ℕ) : 2 ∈ elemOrderSet (reflDihedralSubgroup n d i) := by
  rw [elemOrderSet_reflDihedralSubgroup hn hd i]; exact Set.mem_insert 2 _

/-- When `0 < n`, `d ∣ n`, and `2 ∣ n / d`, `rotSubgroup n d` and `reflDihedralSubgroup n d i`
lie in the same order class in `OrderClassPoset (DihedralGroup n)`. -/
theorem mk_rotSubgroup_eq_mk_reflDihedralSubgroup_of_two_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (h2 : 2 ∣ n / d) (i : ℕ) :
    OrderClassPoset.mk (rotSubgroup n d) =
      OrderClassPoset.mk (reflDihedralSubgroup n d i) := by
  rw [OrderClassPoset.mk_eq_mk_iff, elemOrderSet_rotSubgroup hn hd,
    elemOrderSet_reflDihedralSubgroup hn hd i]
  exact (Set.insert_eq_self.mpr h2).symm

/-- Any two `reflDihedralSubgroup n d i` with the same `d ∣ n` lie in the same order class. -/
theorem mk_reflDihedralSubgroup_eq_zero {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (i : ℕ) :
    OrderClassPoset.mk (reflDihedralSubgroup n d i) =
      OrderClassPoset.mk (reflDihedralSubgroup n d 0) := by
  rw [OrderClassPoset.mk_eq_mk_iff, elemOrderSet_reflDihedralSubgroup hn hd i,
    elemOrderSet_reflDihedralSubgroup hn hd 0]

/-- Characterization of `elemOrderSet (rotSubgroup n d) = {1, 2}`. -/
theorem elemOrderSet_rotSubgroup_eq_one_two_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    elemOrderSet (rotSubgroup n d) = {1, 2} ↔ n / d = 2 := by
  rw [elemOrderSet_rotSubgroup hn hd]
  constructor
  · intro heq
    rcases (heq ▸ dvd_refl (n / d) : n / d ∈ ({1, 2} : Set ℕ)) with h1 | h2
    · have h2mem : 2 ∈ ({m : ℕ | m ∣ n / d} : Set ℕ) := heq.symm ▸ by simp
      rw [h1] at h2mem; norm_num at h2mem
    · exact h2
  · intro hq2; rw [hq2]; ext m
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hm => (Nat.dvd_prime Nat.prime_two).mp hm,
      fun hm => by rcases hm with rfl | rfl <;> decide⟩

/-- Characterization of `elemOrderSet (reflDihedralSubgroup n d i) = {1, 2}`. -/
theorem elemOrderSet_reflDihedralSubgroup_eq_one_two_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (i : ℕ) :
    elemOrderSet (reflDihedralSubgroup n d i) = {1, 2} ↔ n / d = 1 ∨ n / d = 2 := by
  rw [elemOrderSet_reflDihedralSubgroup hn hd i]
  constructor
  · intro heq
    have hmem : n / d ∈ ({1, 2} : Set ℕ) := heq ▸ Set.mem_insert_of_mem 2 (dvd_refl (n / d))
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  · rintro (hq1 | hq2)
    · rw [hq1]; exact insert_two_dvd_one
    · rw [hq2]; ext m
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | hm)
        · exact Or.inr rfl
        · exact (Nat.dvd_prime Nat.prime_two).mp hm
      · rintro (rfl | rfl)
        · exact Or.inr (by decide)
        · exact Or.inl rfl

end Papers.arxiv_2603_06179
