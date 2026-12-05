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
public import Papers.arxiv_2603_06179.DihedralSubgroups

/-!
# Canonical Normal Form and Join/Meet Formulas for Dihedral Order-Class Posets

This module constructs the canonical lattice model `DihedralClassCode n` for
`OrderClassPoset (DihedralGroup n)` (`0 < n`), establishes an explicit order isomorphism
`OrderClassPoset (DihedralGroup n) ≃o DihedralClassCode n`, and derives the group-theoretic join
(`IsLUB`) and meet (`IsGLB`) formulas in `OrderClassPoset (DihedralGroup n)` (Section 2,
Theorem 2.5 of `arXiv:2603.06179v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06179.normDiv`: normalizes `2` to `1` and fixes all other naturals.
* `Papers.arxiv_2603_06179.DihedralClassCode`: finite bounded lattice indexing all distinct
  element-order sets of subgroups of `DihedralGroup n` (`0 < n`).
* `Papers.arxiv_2603_06179.orderClassPosetDihedralOrderIso`: order isomorphism
  `OrderClassPoset (DihedralGroup n) ≃o DihedralClassCode n`.
* `Papers.arxiv_2603_06179.OrderClassPoset.isLUB_pair_mk_*` and
  `Papers.arxiv_2603_06179.OrderClassPoset.isGLB_pair_mk_*`: explicit join and meet formulas.

## Formalization notes

* In Case 3 of Theorem 2.5 in `arXiv:2603.06179v1`, the meet representative omits `, s`; the
  corrected representative `reflDihedralSubgroup n (Nat.lcm d₁ d₂) 0` appears in
  `OrderClassPoset.isGLB_pair_mk_refl_refl`.
-/

public section

namespace Papers.arxiv_2603_06179

/-! ### 1. Arithmetic and Divisibility Helpers -/

private lemma div_lcm_div_eq_gcd {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    n / Nat.lcm (n / d₁) (n / d₂) = Nat.gcd d₁ d₂ := by
  have hq₁ : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd hn hd₁) (Nat.pos_of_dvd_of_pos hd₁ hn)
  have hq₂ : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd hn hd₂) (Nat.pos_of_dvd_of_pos hd₂ hn)
  have hL_dvd : Nat.lcm (n / d₁) (n / d₂) ∣ n :=
    Nat.lcm_dvd (Nat.div_dvd_of_dvd hd₁) (Nat.div_dvd_of_dvd hd₂)
  have hL_pos : 0 < Nat.lcm (n / d₁) (n / d₂) := Nat.pos_of_dvd_of_pos hL_dvd hn
  have hsub {d : ℕ} (hd : d ∣ n) (hq : 0 < n / d) (hL : n / d ∣ Nat.lcm (n / d₁) (n / d₂)) :
      n / Nat.lcm (n / d₁) (n / d₂) ∣ d := (Nat.mul_dvd_mul_iff_left hq).mp <|
    calc (n / d) * (n / Nat.lcm (n / d₁) (n / d₂))
        ∣ Nat.lcm (n / d₁) (n / d₂) * (n / Nat.lcm (n / d₁) (n / d₂)) :=
          Nat.mul_dvd_mul_right hL _
      _ = (n / d) * d := (Nat.mul_div_cancel' hL_dvd).trans (Nat.div_mul_cancel hd).symm
  refine Nat.dvd_antisymm (Nat.dvd_gcd (hsub hd₁ hq₁ (Nat.dvd_lcm_left _ _))
    (hsub hd₂ hq₂ (Nat.dvd_lcm_right _ _))) ((Nat.mul_dvd_mul_iff_left hL_pos).mp ?_)
  rw [← Nat.lcm_mul_right, Nat.mul_div_cancel' hL_dvd]
  exact Nat.lcm_dvd
    ((Nat.mul_dvd_mul_left (n / d₁) (Nat.gcd_dvd_left d₁ d₂)).trans (Nat.div_mul_cancel hd₁).dvd)
    ((Nat.mul_dvd_mul_left (n / d₂) (Nat.gcd_dvd_right d₁ d₂)).trans (Nat.div_mul_cancel hd₂).dvd)

private lemma div_gcd_div_eq_lcm {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    n / Nat.gcd (n / d₁) (n / d₂) = Nat.lcm d₁ d₂ := by
  have h1 := div_lcm_div_eq_gcd hn (Nat.div_dvd_of_dvd hd₁) (Nat.div_dvd_of_dvd hd₂)
  rw [Nat.div_div_self hd₁ hn.ne', Nat.div_div_self hd₂ hn.ne'] at h1
  rw [← h1, Nat.div_div_self (Nat.lcm_dvd hd₁ hd₂) hn.ne']

private lemma odd_of_dvd_odd {x y : ℕ} (hy : Odd y) (hxy : x ∣ y) : Odd x := by
  rw [Nat.odd_iff] at hy ⊢; by_contra h
  have h2y : 2 ∣ y := (Nat.dvd_of_mod_eq_zero (by omega)).trans hxy; omega

private lemma odd_lcm {x y : ℕ} (hx : Odd x) (hy : Odd y) : Odd (Nat.lcm x y) := by
  rw [Nat.odd_iff] at hx hy ⊢; by_contra h
  have h2mul : 2 ∣ x * y := (Nat.dvd_of_mod_eq_zero (by omega)).trans (Nat.lcm_dvd_mul x y)
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2mul with h2x | h2y <;> omega

private lemma lcm_ne_two {x y : ℕ} (hx : x ≠ 2) (hy : y ≠ 2) : Nat.lcm x y ≠ 2 := by
  intro h
  rcases (Nat.dvd_prime Nat.prime_two).mp (h ▸ Nat.dvd_lcm_left x y) with hx1 | rfl
  · rcases (Nat.dvd_prime Nat.prime_two).mp (h ▸ Nat.dvd_lcm_right x y) with hy1 | rfl
    · rw [hx1, hy1] at h; simp at h
    · exact hy rfl
  · exact hx rfl

private lemma card_inf_rotations_dvd {n : ℕ} (hn : 0 < n) (H : Subgroup (DihedralGroup n)) :
    Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) ∣ n := by
  by_cases hle : H ≤ TauCeti.dihedralRotations n
  · simpa [inf_eq_left.mpr hle] using
      (DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hle).1
  · exact (DihedralGroup.subgroup_closure_r_sr hn hle).1

/-! ### 2. Canonical Normal Form and `DihedralClassCode n` -/

/-- Normalizes `2` to `1` and fixes every other natural number, collapsing the duplicate
representation `insert 2 {m | m ∣ 2} = insert 2 {m | m ∣ 1} = {1, 2}`. -/
@[expose] def normDiv (q : ℕ) : ℕ := if q = 2 then 1 else q

/-- Definitional unfolding of `normDiv`. -/
theorem normDiv_def (q : ℕ) : normDiv q = if q = 2 then 1 else q := rfl

@[simp] theorem normDiv_two : normDiv 2 = 1 := rfl
@[simp] theorem normDiv_of_ne_two {q : ℕ} (hq : q ≠ 2) : normDiv q = q := by simp [normDiv, hq]
@[simp] theorem normDiv_ne_two (q : ℕ) : normDiv q ≠ 2 := by
  by_cases h : q = 2 <;> simp [normDiv, h]
theorem normDiv_dvd (q : ℕ) : normDiv q ∣ q := by by_cases h : q = 2 <;> simp [normDiv, h]

theorem normDiv_mem_divisors {n q : ℕ} (hn0 : n ≠ 0) (hq : q ∣ n) :
    normDiv q ∈ n.divisors := Nat.mem_divisors.mpr ⟨(normDiv_dvd q).trans hq, hn0⟩

theorem normDiv_of_odd {q : ℕ} (hodd : Odd q) : normDiv q = q :=
  normDiv_of_ne_two fun h => absurd (h ▸ hodd) (by decide)

theorem normDiv_normDiv (q : ℕ) : normDiv (normDiv q) = normDiv q :=
  normDiv_of_ne_two (normDiv_ne_two q)

@[simp] theorem insert_two_divisors_normDiv (q : ℕ) :
    insert 2 {m : ℕ | m ∣ normDiv q} = insert 2 {m : ℕ | m ∣ q} := by
  by_cases h : q = 2
  · subst h; ext m; simp only [normDiv_two, Set.mem_insert_iff, Set.mem_ofPred_eq, Nat.dvd_one]
    exact ⟨fun hm => hm.elim Or.inl (fun h1 => Or.inr (h1 ▸ by decide)),
      fun hm => hm.elim Or.inl fun h2 =>
        ((Nat.dvd_prime Nat.prime_two).mp h2).elim Or.inr (Or.inl ·)⟩
  · rw [normDiv_of_ne_two h]

theorem normDiv_gcd_normDiv_left (a b : ℕ) :
    normDiv (Nat.gcd (normDiv a) b) = normDiv (Nat.gcd a b) := by
  by_cases ha : a = 2
  · subst ha; rw [normDiv_two, Nat.gcd_one_left, normDiv_of_ne_two (by decide)]
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 b) with h | h <;> simp [h]
  · rw [normDiv_of_ne_two ha]

theorem normDiv_gcd_normDiv (a b : ℕ) :
    normDiv (Nat.gcd (normDiv a) (normDiv b)) = normDiv (Nat.gcd a b) := by
  rw [normDiv_gcd_normDiv_left, Nat.gcd_comm, normDiv_gcd_normDiv_left, Nat.gcd_comm]

/-- Canonical parameter space for `OrderClassPoset (DihedralGroup n)`:
* `oddRot q` (`q ∈ n.divisors`, `Odd q`) represents `{m : ℕ | m ∣ q}` (classes without `2`),
* `reflOrEven q` (`q ∈ n.divisors`, `q ≠ 2`) represents `insert 2 {m : ℕ | m ∣ q}` (classes
  containing `2`, collapsing `q = 2` to `q = 1`). -/
inductive DihedralClassCode (n : ℕ) : Type
  | oddRot (q : ℕ) (hq : q ∈ n.divisors) (hodd : Odd q) : DihedralClassCode n
  | reflOrEven (q : ℕ) (hq : q ∈ n.divisors) (hne : q ≠ 2) : DihedralClassCode n
  deriving DecidableEq

namespace DihedralClassCode

/-- The underlying positive divisor `q ∈ n.divisors`. -/
@[expose] def val {n : ℕ} : DihedralClassCode n → ℕ
  | oddRot q _ _ => q
  | reflOrEven q _ _ => q

/-- Whether `2` belongs to the represented element-order set (`false` for `oddRot`, `true` for
`reflOrEven`). -/
@[expose] def hasTwo {n : ℕ} : DihedralClassCode n → Bool
  | oddRot _ _ _ => false
  | reflOrEven _ _ _ => true

@[simp] theorem val_oddRot {n q : ℕ} (hq : q ∈ n.divisors) (hodd : Odd q) :
    (oddRot q hq hodd).val = q := rfl
@[simp] theorem val_reflOrEven {n q : ℕ} (hq : q ∈ n.divisors) (hne : q ≠ 2) :
    (reflOrEven q hq hne).val = q := rfl
@[simp] theorem hasTwo_oddRot {n q : ℕ} (hq : q ∈ n.divisors) (hodd : Odd q) :
    (oddRot q hq hodd).hasTwo = false := rfl
@[simp] theorem hasTwo_reflOrEven {n q : ℕ} (hq : q ∈ n.divisors) (hne : q ≠ 2) :
    (reflOrEven q hq hne).hasTwo = true := rfl

theorem mem_divisors {n : ℕ} (c : DihedralClassCode n) : c.val ∈ n.divisors := by
  cases c <;> assumption
theorem dvd {n : ℕ} (c : DihedralClassCode n) : c.val ∣ n :=
  Nat.dvd_of_mem_divisors c.mem_divisors
theorem pos {n : ℕ} (c : DihedralClassCode n) : 0 < c.val :=
  Nat.pos_of_mem_divisors c.mem_divisors

theorem ne_two {n : ℕ} (c : DihedralClassCode n) : c.val ≠ 2 := by
  cases c with
  | oddRot _ _ hodd =>
    intro h
    rw [val_oddRot] at h
    subst h
    exact absurd hodd (by decide)
  | reflOrEven _ _ hne => exact hne

theorem odd_of_hasTwo_false {n : ℕ} {c : DihedralClassCode n} (hc : c.hasTwo = false) :
    Odd c.val := by
  cases c with
  | oddRot _ _ hodd => exact hodd
  | reflOrEven _ _ _ => simp at hc

/-- Convert a `DihedralClassCode n` to a `DivisorLattice n`. -/
@[expose] def toDivisorLattice {n : ℕ} (c : DihedralClassCode n) : DivisorLattice n :=
  ⟨c.val, c.mem_divisors⟩

/-- Extensionality: two codes are equal iff they agree on `hasTwo` and `val`. -/
@[ext] theorem ext {n : ℕ} {a b : DihedralClassCode n} (h1 : a.hasTwo = b.hasTwo)
    (h2 : a.val = b.val) : a = b := by
  cases a with
  | oddRot q₁ _ _ =>
    cases b with
    | oddRot q₂ _ _ =>
      change q₁ = q₂ at h2
      subst h2
      rfl
    | reflOrEven _ _ _ => simp at h1
  | reflOrEven q₁ _ _ =>
    cases b with
    | oddRot _ _ _ => simp at h1
    | reflOrEven q₂ _ _ =>
      change q₁ = q₂ at h2
      subst h2
      rfl

instance instFintype (n : ℕ) : Fintype (DihedralClassCode n) :=
  Fintype.ofEquiv { p : Bool × DivisorLattice n // if p.1 then p.2.1 ≠ 2 else Odd p.2.1 }
    { toFun := fun
        | ⟨(false, d), hodd⟩ => oddRot d.1 d.2 hodd
        | ⟨(true, d), hne⟩ => reflOrEven d.1 d.2 hne
      invFun := fun
        | oddRot q hq hodd => ⟨(false, ⟨q, hq⟩), hodd⟩
        | reflOrEven q hq hne => ⟨(true, ⟨q, hq⟩), hne⟩
      left_inv := by rintro ⟨⟨_ | _, _⟩, _⟩ <;> rfl
      right_inv := by intro c; cases c <;> rfl }

/-- The element-order set represented by a `DihedralClassCode n`. -/
@[expose] def toElemOrderSet {n : ℕ} : DihedralClassCode n → Set ℕ
  | oddRot q _ _ => {m : ℕ | m ∣ q}
  | reflOrEven q _ _ => insert 2 {m : ℕ | m ∣ q}

@[simp] theorem toElemOrderSet_oddRot {n q : ℕ} (hq : q ∈ n.divisors) (hodd : Odd q) :
    (oddRot q hq hodd).toElemOrderSet = {m : ℕ | m ∣ q} := rfl
@[simp] theorem toElemOrderSet_reflOrEven {n q : ℕ} (hq : q ∈ n.divisors) (hne : q ≠ 2) :
    (reflOrEven q hq hne).toElemOrderSet = insert 2 {m : ℕ | m ∣ q} := rfl

@[simp] theorem two_mem_toElemOrderSet_iff {n : ℕ} (c : DihedralClassCode n) :
    2 ∈ c.toElemOrderSet ↔ c.hasTwo = true := by
  cases c with
  | oddRot q _ hodd =>
    simp only [toElemOrderSet_oddRot, Set.mem_ofPred_eq, hasTwo_oddRot, Bool.false_eq_true,
      iff_false]
    intro h2; rw [Nat.odd_iff] at hodd; omega
  | reflOrEven _ _ _ => simp

instance instPartialOrder (n : ℕ) : PartialOrder (DihedralClassCode n) where
  le a b := a.hasTwo ≤ b.hasTwo ∧ a.val ∣ b.val
  le_refl a := ⟨le_rfl, dvd_refl a.val⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  le_antisymm _ _ hab hba := ext (le_antisymm hab.1 hba.1) (Nat.dvd_antisymm hab.2 hba.2)

/-- Characterization of the partial order on `DihedralClassCode n`. -/
theorem le_iff {n : ℕ} {a b : DihedralClassCode n} :
    a ≤ b ↔ a.hasTwo ≤ b.hasTwo ∧ a.val ∣ b.val := Iff.rfl

instance instDecidableLE (n : ℕ) :
    DecidableRel (· ≤ · : DihedralClassCode n → DihedralClassCode n → Prop) :=
  fun a b => inferInstanceAs (Decidable (a.hasTwo ≤ b.hasTwo ∧ a.val ∣ b.val))

/-- Inclusion of represented element-order sets coincides with the partial order on
`DihedralClassCode n`. -/
theorem toElemOrderSet_subset_iff {n : ℕ} {a b : DihedralClassCode n} :
    a.toElemOrderSet ⊆ b.toElemOrderSet ↔ a ≤ b := by
  cases a with
  | oddRot q₁ _ hodd₁ =>
    cases b with
    | oddRot q₂ _ _ =>
      simp only [toElemOrderSet_oddRot, le_iff, hasTwo_oddRot, val_oddRot, le_rfl, true_and]
      exact ⟨fun h => h (dvd_refl q₁), fun h _ hm => hm.trans h⟩
    | reflOrEven q₂ _ _ =>
      simp only [toElemOrderSet_oddRot, toElemOrderSet_reflOrEven, le_iff, hasTwo_oddRot,
        hasTwo_reflOrEven, Bool.false_le, val_oddRot, val_reflOrEven, true_and]
      exact ⟨fun h => (h (dvd_refl q₁)).elim (fun h2 => absurd (h2 ▸ hodd₁) (by decide)) id,
        fun h _ hm => Or.inr (hm.trans h)⟩
  | reflOrEven q₁ _ hne₁ =>
    cases b with
    | oddRot q₂ _ hodd₂ =>
      simp only [toElemOrderSet_reflOrEven, toElemOrderSet_oddRot, le_iff, hasTwo_reflOrEven,
        hasTwo_oddRot]
      refine ⟨fun h => ?_, fun h => absurd h.1 (by decide)⟩
      have h2 : 2 ∣ q₂ := h (Set.mem_insert 2 _)
      rw [Nat.odd_iff] at hodd₂; omega
    | reflOrEven q₂ _ _ =>
      simp only [toElemOrderSet_reflOrEven, le_iff, hasTwo_reflOrEven, val_reflOrEven, le_rfl,
        true_and]
      exact ⟨fun h => (h (Set.mem_insert_of_mem 2 (dvd_refl q₁))).elim
          (fun h2 => absurd h2 hne₁) id,
        fun h _ hm => hm.elim Or.inl (fun hm' => Or.inr (hm'.trans h))⟩

/-- `DihedralClassCode.toElemOrderSet` is injective. -/
theorem toElemOrderSet_injective {n : ℕ} :
    Function.Injective (toElemOrderSet (n := n)) := fun _ _ h =>
  le_antisymm (toElemOrderSet_subset_iff.mp h.subset) (toElemOrderSet_subset_iff.mp h.symm.subset)

/-- Least upper bound operation on `DihedralClassCode n`. -/
def supCode {n : ℕ} : DihedralClassCode n → DihedralClassCode n → DihedralClassCode n
  | oddRot q₁ hq₁ hodd₁, oddRot q₂ hq₂ hodd₂ =>
    oddRot (Nat.lcm q₁ q₂)
      (Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hq₁)
        (Nat.dvd_of_mem_divisors hq₂), (Nat.mem_divisors.mp hq₁).2⟩)
      (odd_lcm hodd₁ hodd₂)
  | a, b =>
    reflOrEven (Nat.lcm a.val b.val)
      (Nat.mem_divisors.mpr ⟨Nat.lcm_dvd a.dvd b.dvd, (Nat.mem_divisors.mp a.mem_divisors).2⟩)
      (lcm_ne_two a.ne_two b.ne_two)

/-- Greatest lower bound operation on `DihedralClassCode n`. -/
def infCode {n : ℕ} : DihedralClassCode n → DihedralClassCode n → DihedralClassCode n
  | reflOrEven q₁ hq₁ _, reflOrEven q₂ _ _ =>
    reflOrEven (normDiv (Nat.gcd q₁ q₂))
      (normDiv_mem_divisors (Nat.mem_divisors.mp hq₁).2
        ((Nat.gcd_dvd_left q₁ q₂).trans (Nat.dvd_of_mem_divisors hq₁)))
      (normDiv_ne_two _)
  | oddRot q₁ hq₁ hodd₁, b =>
    oddRot (Nat.gcd q₁ b.val)
      (Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left q₁ b.val).trans (Nat.dvd_of_mem_divisors hq₁),
        (Nat.mem_divisors.mp hq₁).2⟩)
      (odd_of_dvd_odd hodd₁ (Nat.gcd_dvd_left q₁ b.val))
  | reflOrEven q₁ hq₁ _, oddRot q₂ _ hodd₂ =>
    oddRot (Nat.gcd q₁ q₂)
      (Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left q₁ q₂).trans (Nat.dvd_of_mem_divisors hq₁),
        (Nat.mem_divisors.mp hq₁).2⟩)
      (odd_of_dvd_odd hodd₂ (Nat.gcd_dvd_right q₁ q₂))

private theorem hasTwo_supCode {n : ℕ} (a b : DihedralClassCode n) :
    (supCode a b).hasTwo = (a.hasTwo || b.hasTwo) := by cases a <;> cases b <;> rfl
private theorem val_supCode {n : ℕ} (a b : DihedralClassCode n) :
    (supCode a b).val = Nat.lcm a.val b.val := by cases a <;> cases b <;> rfl
private theorem hasTwo_infCode {n : ℕ} (a b : DihedralClassCode n) :
    (infCode a b).hasTwo = (a.hasTwo && b.hasTwo) := by cases a <;> cases b <;> rfl

private theorem val_infCode {n : ℕ} (a b : DihedralClassCode n) :
    (infCode a b).val = normDiv (Nat.gcd a.val b.val) := by
  cases a with
  | oddRot q₁ _ hodd₁ =>
    exact (normDiv_of_odd (odd_of_dvd_odd hodd₁ (Nat.gcd_dvd_left q₁ b.val))).symm
  | reflOrEven q₁ _ _ =>
    cases b with
    | oddRot q₂ _ hodd₂ =>
      exact (normDiv_of_odd (odd_of_dvd_odd hodd₂ (Nat.gcd_dvd_right q₁ q₂))).symm
    | reflOrEven _ _ _ => rfl

instance instLattice (n : ℕ) : Lattice (DihedralClassCode n) where
  sup := supCode
  le_sup_left a b := ⟨by rw [hasTwo_supCode]; cases a.hasTwo <;> cases b.hasTwo <;> decide,
    by rw [val_supCode]; exact Nat.dvd_lcm_left _ _⟩
  le_sup_right a b := ⟨by rw [hasTwo_supCode]; cases a.hasTwo <;> cases b.hasTwo <;> decide,
    by rw [val_supCode]; exact Nat.dvd_lcm_right _ _⟩
  sup_le a b c hac hbc := by
    rw [le_iff] at hac hbc ⊢; rw [hasTwo_supCode, val_supCode]
    refine ⟨?_, Nat.lcm_dvd hac.2 hbc.2⟩
    have h1 := hac.1; have h2 := hbc.1; revert h1 h2
    cases a.hasTwo <;> cases b.hasTwo <;> cases c.hasTwo <;> decide
  inf := infCode
  inf_le_left a b := ⟨by rw [hasTwo_infCode]; cases a.hasTwo <;> cases b.hasTwo <;> decide,
    by rw [val_infCode]; exact (normDiv_dvd _).trans (Nat.gcd_dvd_left _ _)⟩
  inf_le_right a b := ⟨by rw [hasTwo_infCode]; cases a.hasTwo <;> cases b.hasTwo <;> decide,
    by rw [val_infCode]; exact (normDiv_dvd _).trans (Nat.gcd_dvd_right _ _)⟩
  le_inf c a b hca hcb := by
    rw [le_iff] at hca hcb ⊢; rw [hasTwo_infCode, val_infCode]
    refine ⟨?_, ?_⟩
    · have h1 := hca.1; have h2 := hcb.1; revert h1 h2
      cases c.hasTwo <;> cases a.hasTwo <;> cases b.hasTwo <;> decide
    · have hgcd : c.val ∣ Nat.gcd a.val b.val := Nat.dvd_gcd hca.2 hcb.2
      by_cases hg2 : Nat.gcd a.val b.val = 2
      · rw [hg2, normDiv_two]
        exact ((Nat.dvd_prime Nat.prime_two).mp (hg2 ▸ hgcd)).elim
          (fun h1 => by rw [h1]) (absurd · c.ne_two)
      · rw [normDiv_of_ne_two hg2]; exact hgcd

@[simp] theorem hasTwo_sup {n : ℕ} (a b : DihedralClassCode n) :
    (a ⊔ b).hasTwo = (a.hasTwo || b.hasTwo) := hasTwo_supCode a b
@[simp] theorem val_sup {n : ℕ} (a b : DihedralClassCode n) :
    (a ⊔ b).val = Nat.lcm a.val b.val := val_supCode a b
@[simp] theorem hasTwo_inf {n : ℕ} (a b : DihedralClassCode n) :
    (a ⊓ b).hasTwo = (a.hasTwo && b.hasTwo) := hasTwo_infCode a b
@[simp] theorem val_inf {n : ℕ} (a b : DihedralClassCode n) :
    (a ⊓ b).val = normDiv (Nat.gcd a.val b.val) := val_infCode a b

instance instBoundedOrder (n : ℕ) [NeZero n] : BoundedOrder (DihedralClassCode n) where
  bot := oddRot 1 (Nat.one_mem_divisors.mpr (NeZero.ne n)) odd_one
  bot_le _ := ⟨Bool.false_le _, Nat.one_dvd _⟩
  top := reflOrEven (normDiv n) (normDiv_mem_divisors (NeZero.ne n) (dvd_refl n))
    (normDiv_ne_two n)
  le_top a := by
    rw [le_iff, hasTwo_reflOrEven, val_reflOrEven]
    refine ⟨Bool.le_true _, ?_⟩
    by_cases hn2 : n = 2
    · subst hn2; rw [normDiv_two]
      exact ((Nat.dvd_prime Nat.prime_two).mp a.dvd).elim
        (fun h1 => by rw [h1]) (absurd · a.ne_two)
    · rw [normDiv_of_ne_two hn2]; exact a.dvd

@[simp] theorem hasTwo_bot (n : ℕ) [NeZero n] : (⊥ : DihedralClassCode n).hasTwo = false := rfl
@[simp] theorem val_bot (n : ℕ) [NeZero n] : (⊥ : DihedralClassCode n).val = 1 := rfl
@[simp] theorem hasTwo_top (n : ℕ) [NeZero n] : (⊤ : DihedralClassCode n).hasTwo = true := rfl
@[simp] theorem val_top (n : ℕ) [NeZero n] : (⊤ : DihedralClassCode n).val = normDiv n := rfl

end DihedralClassCode

/-! ### 3. Order Isomorphism `OrderClassPoset (DihedralGroup n) ≃o DihedralClassCode n` -/

/-- Canonical subgroup representative for each `DihedralClassCode n`:
`oddRot q ↦ rotSubgroup n (n / q)` and `reflOrEven q ↦ reflDihedralSubgroup n (n / q) 0`. -/
@[expose] def codeToSubgroup (n : ℕ) : DihedralClassCode n → Subgroup (DihedralGroup n)
  | DihedralClassCode.oddRot q _ _ => rotSubgroup n (n / q)
  | DihedralClassCode.reflOrEven q _ _ => reflDihedralSubgroup n (n / q) 0

@[simp] theorem codeToSubgroup_oddRot {n q : ℕ} (hq : q ∈ n.divisors) (hodd : Odd q) :
    codeToSubgroup n (DihedralClassCode.oddRot q hq hodd) = rotSubgroup n (n / q) := rfl

@[simp] theorem codeToSubgroup_reflOrEven {n q : ℕ} (hq : q ∈ n.divisors) (hne : q ≠ 2) :
    codeToSubgroup n (DihedralClassCode.reflOrEven q hq hne) = reflDihedralSubgroup n (n / q) 0 :=
  rfl

/-- For `0 < n`, `elemOrderSet (codeToSubgroup n c) = c.toElemOrderSet`. -/
theorem elemOrderSet_codeToSubgroup {n : ℕ} (hn : 0 < n) (c : DihedralClassCode n) :
    elemOrderSet (codeToSubgroup n c) = c.toElemOrderSet := by
  cases c with
  | oddRot q hq _ =>
    have hqdvd := Nat.dvd_of_mem_divisors hq
    rw [codeToSubgroup_oddRot, elemOrderSet_rotSubgroup hn (Nat.div_dvd_of_dvd hqdvd),
      Nat.div_div_self hqdvd hn.ne', DihedralClassCode.toElemOrderSet_oddRot]
  | reflOrEven q hq _ =>
    have hqdvd := Nat.dvd_of_mem_divisors hq
    rw [codeToSubgroup_reflOrEven, elemOrderSet_reflDihedralSubgroup hn (Nat.div_dvd_of_dvd hqdvd),
      Nat.div_div_self hqdvd hn.ne', DihedralClassCode.toElemOrderSet_reflOrEven]

/-- Canonical `DihedralClassCode n` attached to a subgroup `H ≤ DihedralGroup n` (`0 < n`). -/
noncomputable def subgroupClassCode {n : ℕ} (hn : 0 < n) (H : Subgroup (DihedralGroup n)) :
    DihedralClassCode n :=
  let _ := Classical.propDecidable
  let q := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
  have hq_dvd : q ∣ n := card_inf_rotations_dvd hn H
  have hq_mem : q ∈ n.divisors := Nat.mem_divisors.mpr ⟨hq_dvd, hn.ne'⟩
  if _hle : H ≤ TauCeti.dihedralRotations n then
    if hodd : Odd q then DihedralClassCode.oddRot q hq_mem hodd
    else DihedralClassCode.reflOrEven (normDiv q) (normDiv_mem_divisors hn.ne' hq_dvd)
      (normDiv_ne_two q)
  else DihedralClassCode.reflOrEven (normDiv q) (normDiv_mem_divisors hn.ne' hq_dvd)
    (normDiv_ne_two q)

/-- For `0 < n` and any subgroup `H ≤ DihedralGroup n`, `elemOrderSet H` coincides with
`(subgroupClassCode hn H).toElemOrderSet`. -/
theorem elemOrderSet_eq_toElemOrderSet_subgroupClassCode {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    elemOrderSet H = (subgroupClassCode hn H).toElemOrderSet := by
  classical
  unfold subgroupClassCode; dsimp only
  by_cases hle : H ≤ TauCeti.dihedralRotations n
  · have hcard : Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) = Nat.card ↥H := by
      simp [inf_eq_left.mpr hle]
    have hspec := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hle
    have hHeq : H = rotSubgroup n (n / Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)) := by
      rw [hcard, rotSubgroup_def]; exact hspec.2
    have hqdvd : Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) ∣ n := hcard ▸ hspec.1
    have hLHS : elemOrderSet H = {m : ℕ | m ∣ Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)} := by
      conv_lhs => rw [hHeq, elemOrderSet_rotSubgroup hn (Nat.div_dvd_of_dvd hqdvd),
        Nat.div_div_self hqdvd hn.ne']
    split_ifs with hodd
    · rw [hLHS, DihedralClassCode.toElemOrderSet_oddRot]
    · have heven : 2 ∈ {m : ℕ | m ∣ Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)} :=
        even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      rw [hLHS, ← Set.insert_eq_self.mpr heven, DihedralClassCode.toElemOrderSet_reflOrEven,
        insert_two_divisors_normDiv]
  · have hspec := DihedralGroup.subgroup_closure_r_sr hn hle
    obtain ⟨j, _, hHeq⟩ := hspec.2
    have hdihed : H = DihedralGroup.dihedralSubgroup n
        (Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)) j := by
      simpa [DihedralGroup.dihedralSubgroup_def] using hHeq
    split_ifs
    conv_lhs => rw [hdihed, elemOrderSet_dihedralSubgroup hn hspec.1 j]
    rw [DihedralClassCode.toElemOrderSet_reflOrEven, insert_two_divisors_normDiv]

/-- Explicit order isomorphism `OrderClassPoset (DihedralGroup n) ≃o DihedralClassCode n`
for every `0 < n`. -/
@[expose] noncomputable def orderClassPosetDihedralOrderIso {n : ℕ} (hn : 0 < n) :
    OrderClassPoset (DihedralGroup n) ≃o DihedralClassCode n where
  toFun := Quotient.lift (subgroupClassCode hn) fun H₁ H₂ h =>
    DihedralClassCode.toElemOrderSet_injective <|
      (elemOrderSet_eq_toElemOrderSet_subgroupClassCode hn H₁).symm.trans <|
        h.trans (elemOrderSet_eq_toElemOrderSet_subgroupClassCode hn H₂)
  invFun c := OrderClassPoset.mk (codeToSubgroup n c)
  left_inv c := by
    induction c using OrderClassPoset.ind with
    | mk H =>
      change OrderClassPoset.mk (codeToSubgroup n (subgroupClassCode hn H)) = OrderClassPoset.mk H
      rw [OrderClassPoset.mk_eq_mk_iff, elemOrderSet_codeToSubgroup hn,
        ← elemOrderSet_eq_toElemOrderSet_subgroupClassCode]
  right_inv c := DihedralClassCode.toElemOrderSet_injective <|
    (elemOrderSet_eq_toElemOrderSet_subgroupClassCode hn (codeToSubgroup n c)).symm.trans
      (elemOrderSet_codeToSubgroup hn c)
  map_rel_iff' {a b} := by
    induction a using OrderClassPoset.ind with
    | mk H₁ =>
      induction b using OrderClassPoset.ind with
      | mk H₂ =>
        change subgroupClassCode hn H₁ ≤ subgroupClassCode hn H₂ ↔
          OrderClassPoset.mk H₁ ≤ OrderClassPoset.mk H₂
        rw [OrderClassPoset.mk_le_mk_iff, ← DihedralClassCode.toElemOrderSet_subset_iff,
          ← elemOrderSet_eq_toElemOrderSet_subgroupClassCode hn H₁,
          ← elemOrderSet_eq_toElemOrderSet_subgroupClassCode hn H₂]

@[simp] theorem orderClassPosetDihedralOrderIso_mk {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk H) = subgroupClassCode hn H := rfl

@[simp] theorem orderClassPosetDihedralOrderIso_symm_apply {n : ℕ} (hn : 0 < n)
    (c : DihedralClassCode n) :
    (orderClassPosetDihedralOrderIso hn).symm c = OrderClassPoset.mk (codeToSubgroup n c) := rfl

private lemma orderClassPosetDihedralOrderIso_mk_eq_of_elemOrderSet {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) (c : DihedralClassCode n)
    (h : elemOrderSet H = c.toElemOrderSet) :
    orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk H) = c :=
  DihedralClassCode.toElemOrderSet_injective <|
    (elemOrderSet_eq_toElemOrderSet_subgroupClassCode hn H).symm.trans h

theorem orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd {n d : ℕ} (hn : 0 < n)
    (hd : d ∣ n) (hodd : Odd (n / d)) :
    orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk (rotSubgroup n d)) =
      DihedralClassCode.oddRot (n / d) (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hn.ne'⟩)
        hodd :=
  orderClassPosetDihedralOrderIso_mk_eq_of_elemOrderSet hn _ _ (elemOrderSet_rotSubgroup hn hd)

theorem orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_two_dvd {n d : ℕ} (hn : 0 < n)
    (hd : d ∣ n) (h2 : 2 ∣ n / d) :
    orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk (rotSubgroup n d)) =
      DihedralClassCode.reflOrEven (normDiv (n / d))
        (normDiv_mem_divisors hn.ne' (Nat.div_dvd_of_dvd hd)) (normDiv_ne_two (n / d)) := by
  refine orderClassPosetDihedralOrderIso_mk_eq_of_elemOrderSet hn _ _ ?_
  rw [elemOrderSet_rotSubgroup hn hd, DihedralClassCode.toElemOrderSet_reflOrEven,
    insert_two_divisors_normDiv, Set.insert_eq_self.mpr h2]

theorem orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup {n d : ℕ} (hn : 0 < n)
    (hd : d ∣ n) (i : ℕ) :
    orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk (reflDihedralSubgroup n d i)) =
      DihedralClassCode.reflOrEven (normDiv (n / d))
        (normDiv_mem_divisors hn.ne' (Nat.div_dvd_of_dvd hd)) (normDiv_ne_two (n / d)) := by
  refine orderClassPosetDihedralOrderIso_mk_eq_of_elemOrderSet hn _ _ ?_
  rw [elemOrderSet_reflDihedralSubgroup hn hd i, DihedralClassCode.toElemOrderSet_reflOrEven,
    insert_two_divisors_normDiv]

theorem orderClassPosetDihedralOrderIso_mk_dihedralSubgroup {n q : ℕ} (hn : 0 < n)
    (hq : q ∣ n) (j : ZMod n) :
    orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk (DihedralGroup.dihedralSubgroup n q j)) =
      DihedralClassCode.reflOrEven (normDiv q) (normDiv_mem_divisors hn.ne' hq)
        (normDiv_ne_two q) := by
  refine orderClassPosetDihedralOrderIso_mk_eq_of_elemOrderSet hn _ _ ?_
  rw [elemOrderSet_dihedralSubgroup hn hq j, DihedralClassCode.toElemOrderSet_reflOrEven,
    insert_two_divisors_normDiv]

/-- Exact characterization of `2 ∉ elemOrderSet H` for `H ≤ DihedralGroup n` (`0 < n`). -/
theorem two_notMem_elemOrderSet_iff_hasTwo_false {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    2 ∉ elemOrderSet H ↔
      (orderClassPosetDihedralOrderIso hn (OrderClassPoset.mk H)).hasTwo = false := by
  rw [orderClassPosetDihedralOrderIso_mk, elemOrderSet_eq_toElemOrderSet_subgroupClassCode hn H,
    DihedralClassCode.two_mem_toElemOrderSet_iff]
  cases (subgroupClassCode hn H).hasTwo <;> simp

/-- Every subgroup `H ≤ DihedralGroup n` (`0 < n`) with `2 ∉ elemOrderSet H` equals
`rotSubgroup n d` for some `d ∣ n` with `Odd (n / d)`. -/
theorem exists_rotSubgroup_of_two_notMem_elemOrderSet {n : ℕ} (hn : 0 < n)
    {H : Subgroup (DihedralGroup n)} (h2 : 2 ∉ elemOrderSet H) :
    ∃ d : ℕ, d ∣ n ∧ Odd (n / d) ∧ H = rotSubgroup n d := by
  have hle : H ≤ TauCeti.dihedralRotations n := by
    by_contra hnot
    have h2sub := (isTypeTwoSubgroup_iff_not_le_rotations hn).mpr hnot
    rw [isTypeTwoSubgroup_def] at h2sub
    obtain ⟨d, i, hd, _, rfl⟩ := h2sub
    exact h2 (two_mem_elemOrderSet_reflDihedralSubgroup hn hd i)
  have h1sub := (isTypeOneSubgroup_iff_le_rotations hn).mpr hle
  rw [isTypeOneSubgroup_def] at h1sub
  obtain ⟨d, hd, rfl⟩ := h1sub
  refine ⟨d, hd, ?_, rfl⟩
  rw [Nat.odd_iff]; by_contra hnotodd
  exact h2 ((two_mem_elemOrderSet_rotSubgroup_iff hn hd).mpr (Nat.dvd_of_mod_eq_zero (by omega)))

/-! ### 4. Group-Theoretic Join and Meet Formulas in `OrderClassPoset (DihedralGroup n)` -/

namespace OrderClassPoset

private theorem isLUB_pair_iff_code {n : ℕ} (hn : 0 < n) (H K L' : Subgroup (DihedralGroup n)) :
    IsLUB ({mk H, mk K} : Set (OrderClassPoset (DihedralGroup n))) (mk L') ↔
      orderClassPosetDihedralOrderIso hn (mk L') =
        orderClassPosetDihedralOrderIso hn (mk H) ⊔
          orderClassPosetDihedralOrderIso hn (mk K) := by
  let e := orderClassPosetDihedralOrderIso hn
  refine ⟨fun ⟨hup, hleast⟩ => le_antisymm ?_
    (sup_le (e.monotone (hup (by simp))) (e.monotone (hup (by simp)))), fun heq =>
    ⟨fun x hx => by rw [← e.map_rel_iff, heq]; rcases hx with rfl | rfl <;> simp [e],
     fun u hu => by
       rw [← e.map_rel_iff, heq]
       exact sup_le (e.monotone (hu (by simp))) (e.monotone (hu (by simp)))⟩⟩
  have hmem : e.symm (e (mk H) ⊔ e (mk K)) ∈
      upperBounds ({mk H, mk K} : Set (OrderClassPoset (DihedralGroup n))) := fun x hx => by
    rw [← e.map_rel_iff, e.apply_symm_apply]; rcases hx with rfl | rfl <;> simp [e]
  have hle := e.monotone (hleast hmem); rwa [e.apply_symm_apply] at hle

private theorem isGLB_pair_iff_code {n : ℕ} (hn : 0 < n) (H K L'' : Subgroup (DihedralGroup n)) :
    IsGLB ({mk H, mk K} : Set (OrderClassPoset (DihedralGroup n))) (mk L'') ↔
      orderClassPosetDihedralOrderIso hn (mk L'') =
        orderClassPosetDihedralOrderIso hn (mk H) ⊓
          orderClassPosetDihedralOrderIso hn (mk K) := by
  let e := orderClassPosetDihedralOrderIso hn
  refine ⟨fun ⟨hlow, hgreat⟩ => le_antisymm
    (le_inf (e.monotone (hlow (by simp))) (e.monotone (hlow (by simp)))) ?_, fun heq =>
    ⟨fun x hx => by rw [← e.map_rel_iff, heq]; rcases hx with rfl | rfl <;> simp [e],
     fun u hu => by
       rw [← e.map_rel_iff, heq]
       exact le_inf (e.monotone (hu (by simp))) (e.monotone (hu (by simp)))⟩⟩
  have hmem : e.symm (e (mk H) ⊓ e (mk K)) ∈
      lowerBounds ({mk H, mk K} : Set (OrderClassPoset (DihedralGroup n))) := fun x hx => by
    rw [← e.map_rel_iff, e.apply_symm_apply]; rcases hx with rfl | rfl <;> simp [e]
  have hle := e.monotone (hgreat hmem); rwa [e.apply_symm_apply] at hle

private lemma mk_eq_mk_reflDihedralSubgroup_self {n : ℕ} (hn : 0 < n)
    {K : Subgroup (DihedralGroup n)} (hK : elemOrderSet K = {1, 2}) :
    mk K = mk (reflDihedralSubgroup n n 0) := by
  rw [mk_eq_mk_iff, hK, elemOrderSet_reflDihedralSubgroup hn (dvd_refl n) 0, Nat.div_self hn]
  ext m; simp [Nat.dvd_one]; tauto

/-- Case 1 join in `OrderClassPoset (DihedralGroup n)`: for two Type (1) subgroups of odd order
(`Odd (n / d₁)` and `Odd (n / d₂)`), the least upper bound of `{mk (rotSubgroup n d₁),
mk (rotSubgroup n d₂)}` is `mk (rotSubgroup n (Nat.gcd d₁ d₂))`. -/
theorem isLUB_pair_mk_rotSubgroup_rotSubgroup {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (ho₂ : Odd (n / d₂)) :
    IsLUB ({mk (rotSubgroup n d₁), mk (rotSubgroup n d₂)} :
        Set (OrderClassPoset (DihedralGroup n)))
      (mk (rotSubgroup n (Nat.gcd d₁ d₂))) := by
  have hg_dvd : Nat.gcd d₁ d₂ ∣ n := (Nat.gcd_dvd_left d₁ d₂).trans hd₁
  have hdiv_eq : n / Nat.gcd d₁ d₂ = Nat.lcm (n / d₁) (n / d₂) := by
    rw [← div_lcm_div_eq_gcd hn hd₁ hd₂, Nat.div_div_self
      (Nat.lcm_dvd (Nat.div_dvd_of_dvd hd₁) (Nat.div_dvd_of_dvd hd₂)) hn.ne']
  rw [isLUB_pair_iff_code hn]
  apply DihedralClassCode.ext <;> simp [
    orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd₁ ho₁,
    orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd₂ ho₂,
    orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hg_dvd (hdiv_eq ▸ odd_lcm ho₁ ho₂),
    hdiv_eq]

/-- Case 1 meet in `OrderClassPoset (DihedralGroup n)`: for two Type (1) subgroups of odd order
(`Odd (n / d₁)` and `Odd (n / d₂)`), the greatest lower bound of `{mk (rotSubgroup n d₁),
mk (rotSubgroup n d₂)}` is `mk (rotSubgroup n (Nat.lcm d₁ d₂))`. -/
theorem isGLB_pair_mk_rotSubgroup_rotSubgroup {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (ho₂ : Odd (n / d₂)) :
    IsGLB ({mk (rotSubgroup n d₁), mk (rotSubgroup n d₂)} :
        Set (OrderClassPoset (DihedralGroup n)))
      (mk (rotSubgroup n (Nat.lcm d₁ d₂))) := by
  have hl_dvd : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd hd₁ hd₂
  have hdiv_eq : n / Nat.lcm d₁ d₂ = Nat.gcd (n / d₁) (n / d₂) := by
    rw [← div_gcd_div_eq_lcm hn hd₁ hd₂, Nat.div_div_self
      ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hd₁)) hn.ne']
  have hodd_l : Odd (n / Nat.lcm d₁ d₂) := hdiv_eq ▸ odd_of_dvd_odd ho₁ (Nat.gcd_dvd_left _ _)
  rw [isGLB_pair_iff_code hn]
  apply DihedralClassCode.ext <;> simp [
    orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd₁ ho₁,
    orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd₂ ho₂,
    orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hl_dvd hodd_l, hdiv_eq,
    normDiv_of_odd (odd_of_dvd_odd ho₁ (Nat.gcd_dvd_left _ _))]

/-- Case 2 join in `OrderClassPoset (DihedralGroup n)`: for a Type (1) subgroup `rotSubgroup n d₁`
with `Odd (n / d₁)` and a Type (2) subgroup `reflDihedralSubgroup n d₂ i₂`, the least upper bound is
`mk (reflDihedralSubgroup n (n / Nat.lcm (n / d₁) (normDiv (n / d₂))) 0)`. -/
theorem isLUB_pair_mk_rotSubgroup_refl {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (i₂ : ℕ) :
    IsLUB ({mk (rotSubgroup n d₁), mk (reflDihedralSubgroup n d₂ i₂)} :
        Set (OrderClassPoset (DihedralGroup n)))
      (mk (reflDihedralSubgroup n (n / Nat.lcm (n / d₁) (normDiv (n / d₂))) 0)) := by
  have hl_dvd : Nat.lcm (n / d₁) (normDiv (n / d₂)) ∣ n :=
    Nat.lcm_dvd (Nat.div_dvd_of_dvd hd₁) ((normDiv_dvd _).trans (Nat.div_dvd_of_dvd hd₂))
  have hne₁ : n / d₁ ≠ 2 := fun h => absurd (h ▸ ho₁) (by decide)
  rw [isLUB_pair_iff_code hn]
  apply DihedralClassCode.ext <;> simp [
    orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd₁ ho₁,
    orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd₂ i₂,
    orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn (Nat.div_dvd_of_dvd hl_dvd) 0,
    Nat.div_div_self hl_dvd hn.ne', normDiv_of_ne_two (lcm_ne_two hne₁ (normDiv_ne_two _))]

/-- Case 2 join specialized when `n / d₂ ≠ 2`: the join representative simplifies to
`mk (reflDihedralSubgroup n (Nat.gcd d₁ d₂) 0)`. -/
theorem isLUB_pair_mk_rotSubgroup_refl_of_ne_two {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (hne₂ : n / d₂ ≠ 2) (i₂ : ℕ) :
    IsLUB ({mk (rotSubgroup n d₁), mk (reflDihedralSubgroup n d₂ i₂)} :
        Set (OrderClassPoset (DihedralGroup n)))
      (mk (reflDihedralSubgroup n (Nat.gcd d₁ d₂) 0)) := by
  have h := isLUB_pair_mk_rotSubgroup_refl hn hd₁ hd₂ ho₁ i₂
  rwa [normDiv_of_ne_two hne₂, div_lcm_div_eq_gcd hn hd₁ hd₂] at h

/-- Case 2.1 join: when `elemOrderSet K = {1, 2}` and `H = rotSubgroup n d₁` (`Odd (n / d₁)`),
the least upper bound of `{mk H, mk K}` is `mk (reflDihedralSubgroup n d₁ 0)`. -/
theorem isLUB_pair_mk_rotSubgroup_of_elemOrderSet_eq_one_two {n d₁ : ℕ} (hn : 0 < n)
    (hd₁ : d₁ ∣ n) (ho₁ : Odd (n / d₁)) {K : Subgroup (DihedralGroup n)}
    (hK : elemOrderSet K = {1, 2}) :
    IsLUB ({mk (rotSubgroup n d₁), mk K} : Set (OrderClassPoset (DihedralGroup n)))
      (mk (reflDihedralSubgroup n d₁ 0)) := by
  rw [mk_eq_mk_reflDihedralSubgroup_self hn hK]
  have h := isLUB_pair_mk_rotSubgroup_refl hn hd₁ (dvd_refl n) ho₁ 0
  rwa [Nat.div_self hn, normDiv_of_ne_two (by decide), Nat.lcm_one_right,
    Nat.div_div_self hd₁ hn.ne'] at h

/-- Case 2 meet in `OrderClassPoset (DihedralGroup n)`: for a Type (1) subgroup `rotSubgroup n d₁`
with `Odd (n / d₁)` and a Type (2) subgroup `reflDihedralSubgroup n d₂ i₂`, the greatest lower
bound is `mk (rotSubgroup n (Nat.lcm d₁ d₂))`. -/
theorem isGLB_pair_mk_rotSubgroup_refl {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (i₂ : ℕ) :
    IsGLB ({mk (rotSubgroup n d₁), mk (reflDihedralSubgroup n d₂ i₂)} :
        Set (OrderClassPoset (DihedralGroup n)))
      (mk (rotSubgroup n (Nat.lcm d₁ d₂))) := by
  have hl_dvd : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd hd₁ hd₂
  have hdiv_eq : n / Nat.lcm d₁ d₂ = Nat.gcd (n / d₁) (n / d₂) := by
    rw [← div_gcd_div_eq_lcm hn hd₁ hd₂, Nat.div_div_self
      ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hd₁)) hn.ne']
  have hodd_l : Odd (n / Nat.lcm d₁ d₂) := hdiv_eq ▸ odd_of_dvd_odd ho₁ (Nat.gcd_dvd_left _ _)
  rw [isGLB_pair_iff_code hn]
  apply DihedralClassCode.ext
  · simp [orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd₁ ho₁,
      orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd₂ i₂,
      orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hl_dvd hodd_l]
  · simp only [orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd₁ ho₁,
      orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd₂ i₂,
      orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hl_dvd hodd_l,
      DihedralClassCode.val_inf, DihedralClassCode.val_oddRot, DihedralClassCode.val_reflOrEven]
    rw [Nat.gcd_comm, normDiv_gcd_normDiv_left, Nat.gcd_comm, hdiv_eq, normDiv_of_odd
      (odd_of_dvd_odd ho₁ (Nat.gcd_dvd_left _ _))]

/-- Case 2.1 meet: when `elemOrderSet K = {1, 2}` and `H = rotSubgroup n d₁` (`Odd (n / d₁)`),
the greatest lower bound of `{mk H, mk K}` is `mk ⊥`. -/
theorem isGLB_pair_mk_rotSubgroup_of_elemOrderSet_eq_one_two {n d₁ : ℕ} (hn : 0 < n)
    (hd₁ : d₁ ∣ n) (ho₁ : Odd (n / d₁)) {K : Subgroup (DihedralGroup n)}
    (hK : elemOrderSet K = {1, 2}) :
    IsGLB ({mk (rotSubgroup n d₁), mk K} : Set (OrderClassPoset (DihedralGroup n))) (mk ⊥) := by
  rw [mk_eq_mk_reflDihedralSubgroup_self hn hK, ← rotSubgroup_self n]
  have h := isGLB_pair_mk_rotSubgroup_refl hn hd₁ (dvd_refl n) ho₁ 0
  rwa [Nat.dvd_antisymm (Nat.lcm_dvd hd₁ (dvd_refl n)) (Nat.dvd_lcm_right d₁ n)] at h

/-- Case 3 join in `OrderClassPoset (DihedralGroup n)`: for two subgroups whose classes contain
`2` (represented by `reflDihedralSubgroup n d₁ i₁` and `reflDihedralSubgroup n d₂ i₂`), the
least upper bound is
`mk (reflDihedralSubgroup n (n / Nat.lcm (normDiv (n / d₁)) (normDiv (n / d₂))) 0)`. -/
theorem isLUB_pair_mk_refl_refl {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (i₁ i₂ : ℕ) :
    IsLUB ({mk (reflDihedralSubgroup n d₁ i₁), mk (reflDihedralSubgroup n d₂ i₂)} :
        Set (OrderClassPoset (DihedralGroup n)))
      (mk (reflDihedralSubgroup n (n / Nat.lcm (normDiv (n / d₁)) (normDiv (n / d₂))) 0)) := by
  have hl_dvd : Nat.lcm (normDiv (n / d₁)) (normDiv (n / d₂)) ∣ n :=
    Nat.lcm_dvd ((normDiv_dvd _).trans (Nat.div_dvd_of_dvd hd₁))
      ((normDiv_dvd _).trans (Nat.div_dvd_of_dvd hd₂))
  rw [isLUB_pair_iff_code hn]
  apply DihedralClassCode.ext <;> simp [
    orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd₁ i₁,
    orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd₂ i₂,
    orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn (Nat.div_dvd_of_dvd hl_dvd) 0,
    Nat.div_div_self hl_dvd hn.ne',
    normDiv_of_ne_two (lcm_ne_two (normDiv_ne_two _) (normDiv_ne_two _))]

/-- Case 3 join specialized when `n / d₁ ≠ 2` and `n / d₂ ≠ 2`: the join representative
simplifies to `mk (reflDihedralSubgroup n (Nat.gcd d₁ d₂) 0)`. -/
theorem isLUB_pair_mk_refl_refl_of_ne_two {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hne₁ : n / d₁ ≠ 2) (hne₂ : n / d₂ ≠ 2) (i₁ i₂ : ℕ) :
    IsLUB ({mk (reflDihedralSubgroup n d₁ i₁), mk (reflDihedralSubgroup n d₂ i₂)} :
        Set (OrderClassPoset (DihedralGroup n)))
      (mk (reflDihedralSubgroup n (Nat.gcd d₁ d₂) 0)) := by
  have h := isLUB_pair_mk_refl_refl hn hd₁ hd₂ i₁ i₂
  rwa [normDiv_of_ne_two hne₁, normDiv_of_ne_two hne₂, div_lcm_div_eq_gcd hn hd₁ hd₂] at h

/-- Case 3 meet in `OrderClassPoset (DihedralGroup n)`: for two subgroups whose classes contain
`2` (represented by `reflDihedralSubgroup n d₁ i₁` and `reflDihedralSubgroup n d₂ i₂`), the
greatest lower bound is `mk (reflDihedralSubgroup n (Nat.lcm d₁ d₂) 0)`. -/
theorem isGLB_pair_mk_refl_refl {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (i₁ i₂ : ℕ) :
    IsGLB ({mk (reflDihedralSubgroup n d₁ i₁), mk (reflDihedralSubgroup n d₂ i₂)} :
        Set (OrderClassPoset (DihedralGroup n)))
      (mk (reflDihedralSubgroup n (Nat.lcm d₁ d₂) 0)) := by
  have hl_dvd : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd hd₁ hd₂
  have hdiv : n / Nat.lcm d₁ d₂ = Nat.gcd (n / d₁) (n / d₂) := by
    rw [← div_gcd_div_eq_lcm hn hd₁ hd₂, Nat.div_div_self
      ((Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hd₁)) hn.ne']
  rw [isGLB_pair_iff_code hn]
  apply DihedralClassCode.ext <;> simp [
    orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd₁ i₁,
    orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd₂ i₂,
    orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hl_dvd 0,
    normDiv_gcd_normDiv, hdiv]

end OrderClassPoset

/-- Every subgroup `H ≤ DihedralGroup n` (`0 < n`) with `2 ∈ elemOrderSet H` has the same
order class as `reflDihedralSubgroup n (n / |H ⊓ R|) 0`. -/
theorem exists_reflDihedralSubgroup_of_two_mem_elemOrderSet {n : ℕ} (hn : 0 < n)
    {H : Subgroup (DihedralGroup n)} (h2 : 2 ∈ elemOrderSet H) :
    (n / Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)) ∣ n ∧
      OrderClassPoset.mk H = OrderClassPoset.mk
        (reflDihedralSubgroup n (n / Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)) 0) := by
  by_cases hle : H ≤ TauCeti.dihedralRotations n
  · have hcard : Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) = Nat.card ↥H := by
      simp [inf_eq_left.mpr hle]
    have hspec := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hle
    set d := n / Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
    have hd : d ∣ n := by
      rw [show d = n / Nat.card ↥H from congrArg (n / ·) hcard]; exact Nat.div_dvd_of_dvd hspec.1
    have hHeq : H = rotSubgroup n d := by
      rw [show d = n / Nat.card ↥H from congrArg (n / ·) hcard, rotSubgroup_def]; exact hspec.2
    exact ⟨hd, hHeq ▸ mk_rotSubgroup_eq_mk_reflDihedralSubgroup_of_two_dvd hn hd
      ((two_mem_elemOrderSet_rotSubgroup_iff hn hd).mp (hHeq ▸ h2)) 0⟩
  · have hspec := DihedralGroup.subgroup_closure_r_sr hn hle
    obtain ⟨j, _, hHeq⟩ := hspec.2
    have hdihed : H = DihedralGroup.dihedralSubgroup n
        (Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)) j := by
      simpa [DihedralGroup.dihedralSubgroup_def] using hHeq
    have hd : n / Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) ∣ n := Nat.div_dvd_of_dvd hspec.1
    refine ⟨hd, ?_⟩; rw [OrderClassPoset.mk_eq_mk_iff]
    conv_lhs => rw [hdihed, elemOrderSet_dihedralSubgroup hn hspec.1 j]
    rw [elemOrderSet_reflDihedralSubgroup hn hd 0, Nat.div_div_self hspec.1 hn.ne']

/-- Characterization of `{1, 2} ⊂ elemOrderSet H` for `H ≤ DihedralGroup n` (`0 < n`). -/
theorem ssubset_elemOrderSet_iff_of_two_mem {n : ℕ} (hn : 0 < n)
    {H : Subgroup (DihedralGroup n)} (h2 : 2 ∈ elemOrderSet H) :
    ({1, 2} : Set ℕ) ⊂ elemOrderSet H ↔
      Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) ≠ 1 ∧
        Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) ≠ 2 := by
  obtain ⟨hd, hmk⟩ := exists_reflDihedralSubgroup_of_two_mem_elemOrderSet hn h2
  have hd_eq : n / (n / Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)) =
      Nat.card ↥(H ⊓ TauCeti.dihedralRotations n) :=
    Nat.div_div_self (card_inf_rotations_dvd hn H) hn.ne'
  have heq : elemOrderSet H = elemOrderSet
      (reflDihedralSubgroup n (n / Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)) 0) :=
    OrderClassPoset.mk_eq_mk_iff.mp hmk
  rw [Set.ssubset_iff_of_subset (fun m hm => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact one_mem_elemOrderSet H
    · exact h2)]
  constructor
  · rintro ⟨m, hmH, hm12⟩
    rw [heq, elemOrderSet_reflDihedralSubgroup hn hd 0, hd_eq] at hmH
    rcases hmH with rfl | hm_dvd
    · exact False.elim (hm12 (Or.inr rfl))
    · exact ⟨fun hq1 => hm12 (Or.inl (Nat.dvd_one.mp (hq1 ▸ hm_dvd))),
        fun hq2 => ((Nat.dvd_prime Nat.prime_two).mp (hq2 ▸ hm_dvd)).elim
          (hm12 ∘ Or.inl) (hm12 ∘ Or.inr)⟩
  · rintro ⟨hq1, hq2⟩
    refine ⟨Nat.card ↥(H ⊓ TauCeti.dihedralRotations n), ?_, fun h => h.elim hq1 hq2⟩
    rw [heq, elemOrderSet_reflDihedralSubgroup hn hd 0, hd_eq]
    exact Set.mem_insert_of_mem 2 (dvd_refl _)

end Papers.arxiv_2603_06179
