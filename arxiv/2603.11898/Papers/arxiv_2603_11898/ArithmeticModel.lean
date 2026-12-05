module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Arithmetic Storage-Scheme Model (`sec:Lower_bound`)

Formalizes faithful commutative semigroups (`main.tex:620-622`), uncolored arithmetic storage
schemes (`main.tex:597-628`), the faithfulness support theorem, the `|Γ| ≥ n` lower bound for
distinct points, and the uniform probability measures on `[0, 1]^d` and `([0, 1]^d)^n`.

## Main definitions

* `AddZeroExt`, `IsFaithfulSemigroup`, `BoolOr`.
* `domSet`, `StorageScheme`, `queryCost`.
* `unitCubeMeasure`, `randPointsMeasure`.

## Main results

* `isFaithfulSemigroup_nat`, `isFaithfulSemigroup_pnat`, `isFaithfulSemigroup_boolOr`.
* `faithful_biUnion_eq`, `queryCost_spec_of_faithful`, `card_generators_ge_n_of_injective`.
-/

public section

namespace Papers.arxiv_2603_11898

open MeasureTheory
open scoped ENNReal

/-! ### Faithful commutative semigroups (`main.tex:620-622`) -/

/-- Free adjunction of a zero element to an additive commutative semigroup `S`, allowing uniform
`Finset.sum` notation without requiring an identity element in `S`. -/
public inductive AddZeroExt (S : Type*) where
  /-- Adjoined identity element. -/
  | zero
  /-- Injection of a semigroup element. -/
  | of (x : S)
  deriving DecidableEq

/-- Addition on `AddZeroExt S` extending addition on `S`. -/
@[expose] public def AddZeroExt.add {S : Type*} [AddCommSemigroup S] :
    AddZeroExt S → AddZeroExt S → AddZeroExt S
  | .zero, y => y
  | x, .zero => x
  | .of a, .of b => .of (a + b)

/-- Natural scalar multiplication on `AddZeroExt S`. -/
@[expose] public def AddZeroExt.nsmul {S : Type*} [AddCommSemigroup S] :
    ℕ → AddZeroExt S → AddZeroExt S
  | 0, _ => .zero
  | k + 1, x => AddZeroExt.add (AddZeroExt.nsmul k x) x

/-- `AddCommMonoid` instance on `AddZeroExt S` for any `[AddCommSemigroup S]`. -/
public instance instAddCommMonoidAddZeroExt {S : Type*} [AddCommSemigroup S] :
    AddCommMonoid (AddZeroExt S) where
  zero := .zero
  add := AddZeroExt.add
  zero_add x := by cases x <;> rfl
  add_zero x := by cases x <;> rfl
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> try rfl
    exact congrArg AddZeroExt.of (add_assoc _ _ _)
  add_comm a b := by
    cases a <;> cases b <;> try rfl
    exact congrArg AddZeroExt.of (add_comm _ _)
  nsmul := AddZeroExt.nsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- A positive natural multiple of `AddZeroExt.of x` is non-zero in `AddZeroExt S`. -/
public theorem addZeroExt_nsmul_of_pos {S : Type*} [AddCommSemigroup S] (k : ℕ) (hk : 1 ≤ k)
    (x : S) : ∃ y : S, k • AddZeroExt.of x = AddZeroExt.of y := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨x, by simp⟩
    | succ m' =>
      obtain ⟨y, hy⟩ := ih (by omega)
      refine ⟨y + x, ?_⟩
      rw [succ_nsmul, hy]; rfl

/-- A nonempty sum of `AddZeroExt.of (f i)` is non-zero in `AddZeroExt S`. -/
public theorem addZeroExt_sum_eq_of {ι S : Type*} [AddCommSemigroup S]
    {T : Finset ι} (hT : T.Nonempty) (f : ι → S) :
    ∃ y : S, ∑ i ∈ T, AddZeroExt.of (f i) = AddZeroExt.of y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨y, hy⟩ := ih hs
      refine ⟨f a + y, ?_⟩
      rw [Finset.sum_insert ha, hy]; rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨f a, by simp⟩

/-- A nonempty positive linear combination of `AddZeroExt.of (f i)` is non-zero. -/
public theorem addZeroExt_pos_lincomb_eq_of {ι S : Type*} [AddCommSemigroup S]
    {T : Finset ι} (hT : T.Nonempty) (α : ι → ℕ+) (f : ι → S) :
    ∃ y : S, ∑ i ∈ T, (α i : ℕ) • AddZeroExt.of (f i) = AddZeroExt.of y := by
  have h1 : ∀ i ∈ T, ∃ y : S, (α i : ℕ) • AddZeroExt.of (f i) = AddZeroExt.of y := fun i _ ↦
    addZeroExt_nsmul_of_pos (α i) (α i).pos (f i)
  choose g hg using h1
  have hsum : ∑ i ∈ T, (α i : ℕ) • AddZeroExt.of (f i) =
      ∑ i ∈ T.attach, AddZeroExt.of (g i.1 i.2) := by
    rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun i _ ↦ hg i.1 i.2
  rw [hsum]
  exact addZeroExt_sum_eq_of (Finset.attach_nonempty_iff.mpr hT) (fun i ↦ g i.1 i.2)

/-- A commutative semigroup `(S, +)` is *faithful* (`main.tex:620`, Chazelle 1990 §2.3) if for
every `n > 0`, nonempty distinct subsets `T₁ ≠ T₂ ⊆ Fin n`, and positive integer coefficients
`α, β : Fin n → ℕ+`, the equation `∑_{i ∈ T₁} α_i s_i = ∑_{j ∈ T₂} β_j s_j` is not an identity
over all assignments `s : Fin n → S`. -/
@[expose] public def IsFaithfulSemigroup (S : Type*) [AddCommSemigroup S] : Prop :=
  ∀ (n : ℕ) (T₁ T₂ : Finset (Fin n)),
    T₁.Nonempty → T₂.Nonempty → T₁ ≠ T₂ →
    ∀ (α β : Fin n → ℕ+),
      ∃ s : Fin n → S,
        ∑ i ∈ T₁, (α i : ℕ) • AddZeroExt.of (s i) ≠
        ∑ j ∈ T₂, (β j : ℕ) • AddZeroExt.of (s j)

/-- Helper: on any `[AddCommMonoid S]`, nonempty `AddZeroExt.of` sums agree with `Finset.sum`. -/
public theorem addZeroExt_sum_eq_of_monoid {ι S : Type*} [AddCommMonoid S]
    {T : Finset ι} (hT : T.Nonempty) (f : ι → S) :
    ∑ i ∈ T, AddZeroExt.of (f i) = AddZeroExt.of (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.sum_insert ha, Finset.sum_insert ha, ih hs]; rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp

/-- Helper: on any `[AddCommMonoid S]`, positive multiples pass inside `AddZeroExt.of`. -/
public theorem addZeroExt_nsmul_of_monoid {S : Type*} [AddCommMonoid S] (k : ℕ) (hk : 1 ≤ k)
    (x : S) : k • AddZeroExt.of x = AddZeroExt.of (k • x) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [succ_nsmul (AddZeroExt.of x) (m' + 1), succ_nsmul x (m' + 1), ih (by omega)]; rfl

/-- `(ℕ, +)` is a faithful semigroup (`main.tex:621`). -/
public theorem isFaithfulSemigroup_nat : IsFaithfulSemigroup ℕ := by
  intro n T₁ T₂ hT₁ hT₂ hne α β
  have hdiff : (∃ k ∈ T₁, k ∉ T₂) ∨ (∃ k ∈ T₂, k ∉ T₁) := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm (fun x hx ↦ h.1 x hx) (fun x hx ↦ h.2 x hx))
  have aux : ∀ (A B : Finset (Fin n)) (_ : A.Nonempty) (_ : B.Nonempty)
      (a b : Fin n → ℕ+) (k : Fin n), k ∈ A → k ∉ B →
      ∃ s : Fin n → ℕ,
        ∑ i ∈ A, (a i : ℕ) • AddZeroExt.of (s i) ≠
        ∑ j ∈ B, (b j : ℕ) • AddZeroExt.of (s j) := by
    intro A B hA hB a b k hkA hkB
    refine ⟨fun i ↦ if i = k then 1 else 0, ?_⟩
    have hL : ∑ i ∈ A, (a i : ℕ) • AddZeroExt.of (if i = k then 1 else 0) =
        AddZeroExt.of (∑ i ∈ A, (a i : ℕ) * (if i = k then 1 else 0)) := by
      have h1 : ∀ i ∈ A, (a i : ℕ) • AddZeroExt.of (if i = k then 1 else 0) =
          AddZeroExt.of ((a i : ℕ) * (if i = k then 1 else 0)) := fun i _ ↦ by
        rw [addZeroExt_nsmul_of_monoid (a i) (a i).pos, smul_eq_mul]
      rw [Finset.sum_congr rfl h1, addZeroExt_sum_eq_of_monoid hA]
    have hR : ∑ j ∈ B, (b j : ℕ) • AddZeroExt.of (if j = k then 1 else 0) =
        AddZeroExt.of (∑ j ∈ B, (b j : ℕ) * (if j = k then 1 else 0)) := by
      have h1 : ∀ j ∈ B, (b j : ℕ) • AddZeroExt.of (if j = k then 1 else 0) =
          AddZeroExt.of ((b j : ℕ) * (if j = k then 1 else 0)) := fun j _ ↦ by
        rw [addZeroExt_nsmul_of_monoid (b j) (b j).pos, smul_eq_mul]
      rw [Finset.sum_congr rfl h1, addZeroExt_sum_eq_of_monoid hB]
    rw [hL, hR]
    intro heq
    have hval := AddZeroExt.of.inj heq
    have hpos : 0 < ∑ i ∈ A, (a i : ℕ) * (if i = k then 1 else 0) := by
      have hk_term : (a k : ℕ) * (if k = k then 1 else 0) ≤
          ∑ i ∈ A, (a i : ℕ) * (if i = k then 1 else 0) :=
        Finset.single_le_sum (f := fun i ↦ (a i : ℕ) * (if i = k then 1 else 0))
          (fun _ _ ↦ Nat.zero_le _) hkA
      have ha_pos : 0 < (a k : ℕ) := (a k).pos
      simp only [↓reduceIte, mul_one] at hk_term; omega
    have hzero : ∑ j ∈ B, (b j : ℕ) * (if j = k then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j ≠ k := fun h ↦ hkB (h ▸ hj)
      simp [hjk]
    omega
  rcases hdiff with ⟨k, hk1, hk2⟩ | ⟨k, hk2, hk1⟩
  · exact aux T₁ T₂ hT₁ hT₂ α β k hk1 hk2
  · obtain ⟨s, hs⟩ := aux T₂ T₁ hT₂ hT₁ β α k hk2 hk1
    exact ⟨s, Ne.symm hs⟩

/-- `(ℕ+, +)` is a faithful semigroup with no identity element. -/
public theorem isFaithfulSemigroup_pnat : IsFaithfulSemigroup ℕ+ := by
  intro n T₁ T₂ hT₁ hT₂ hne α β
  have hdiff : (∃ k ∈ T₁, k ∉ T₂) ∨ (∃ k ∈ T₂, k ∉ T₁) := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm (fun x hx ↦ h.1 x hx) (fun x hx ↦ h.2 x hx))
  have aux : ∀ (A B : Finset (Fin n)) (_ : A.Nonempty) (_ : B.Nonempty)
      (a b : Fin n → ℕ+) (k : Fin n), k ∈ A → k ∉ B →
      ∃ s : Fin n → ℕ+,
        ∑ i ∈ A, (a i : ℕ) • AddZeroExt.of (s i) ≠
        ∑ j ∈ B, (b j : ℕ) • AddZeroExt.of (s j) := by
    intro A B hA hB a b k hkA hkB
    let M : ℕ+ := ⟨1 + ∑ j ∈ B, (b j : ℕ), by omega⟩
    let s : Fin n → ℕ+ := fun i ↦ if i = k then M else 1
    refine ⟨s, ?_⟩
    let toNat : AddZeroExt ℕ+ →+ ℕ :=
      { toFun := fun x ↦ match x with | .zero => 0 | .of p => p.1
        map_zero' := rfl
        map_add' := fun x y ↦ by
          cases x with
          | zero => cases y with
            | zero => rfl
            | of b => exact (Nat.zero_add b.1).symm
          | of a => cases y with
            | zero => exact (Nat.add_zero a.1).symm
            | of b => rfl }
    intro heq
    have hval := congrArg toNat heq
    simp only [map_sum, map_nsmul, smul_eq_mul] at hval
    have hL : (M : ℕ) ≤ ∑ i ∈ A, (a i : ℕ) * toNat (AddZeroExt.of (s i)) := by
      have hk_term := Finset.single_le_sum (f := fun i ↦ (a i : ℕ) * toNat (AddZeroExt.of (s i)))
        (fun _ _ ↦ Nat.zero_le _) hkA
      have hsk : toNat (AddZeroExt.of (s k)) = (M : ℕ) := by simp [s, toNat]; rfl
      have ha1 : 1 ≤ (a k : ℕ) := (a k).pos
      rw [hsk] at hk_term
      exact le_trans (Nat.le_mul_of_pos_left _ ha1) hk_term
    have hR : ∑ j ∈ B, (b j : ℕ) * toNat (AddZeroExt.of (s j)) = ∑ j ∈ B, (b j : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≠ k := fun h ↦ hkB (h ▸ hj)
      have hsj : toNat (AddZeroExt.of (s j)) = 1 := by simp [s, hjk, toNat]; rfl
      rw [hsj, mul_one]
    have hM : (M : ℕ) = 1 + ∑ j ∈ B, (b j : ℕ) := rfl
    omega
  rcases hdiff with ⟨k, hk1, hk2⟩ | ⟨k, hk2, hk1⟩
  · exact aux T₁ T₂ hT₁ hT₂ α β k hk1 hk2
  · obtain ⟨s, hs⟩ := aux T₂ T₁ hT₂ hT₁ β α k hk2 hk1
    exact ⟨s, Ne.symm hs⟩

/-- Boolean disjunction semigroup `({false, true}, ||)` (`main.tex:621`). -/
@[ext] public structure BoolOr where
  /-- Underlying boolean value. -/
  val : Bool
  deriving DecidableEq

/-- Natural scalar multiplication on `BoolOr`. -/
@[expose] public def BoolOr.nsmul : ℕ → BoolOr → BoolOr
  | 0, _ => ⟨false⟩
  | k + 1, x => ⟨(BoolOr.nsmul k x).val || x.val⟩

/-- `AddCommMonoid` instance on `BoolOr` with addition `||` and identity `false`. -/
public instance instAddCommMonoidBoolOr : AddCommMonoid BoolOr where
  zero := ⟨false⟩
  add a b := ⟨a.val || b.val⟩
  zero_add a := by cases a; rfl
  add_zero a := by cases a with | mk v => cases v <;> rfl
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg BoolOr.mk (Bool.or_assoc _ _ _)
  add_comm a b := by cases a; cases b; exact congrArg BoolOr.mk (Bool.or_comm _ _)
  nsmul := BoolOr.nsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- `({0, 1}, or)` is a faithful semigroup (`main.tex:621`). -/
public theorem isFaithfulSemigroup_boolOr : IsFaithfulSemigroup BoolOr := by
  intro n T₁ T₂ hT₁ hT₂ hne α β
  have hdiff : (∃ k ∈ T₁, k ∉ T₂) ∨ (∃ k ∈ T₂, k ∉ T₁) := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm (fun x hx ↦ h.1 x hx) (fun x hx ↦ h.2 x hx))
  have hnsmul_idemp : ∀ (k : ℕ), 1 ≤ k → ∀ b : BoolOr, k • b = b := by
    intro k hk b
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        rw [succ_nsmul, ih (by omega)]
        cases b with | mk v => cases v <;> rfl
  have aux : ∀ (A B : Finset (Fin n)) (_ : A.Nonempty) (_ : B.Nonempty)
      (a b : Fin n → ℕ+) (k : Fin n), k ∈ A → k ∉ B →
      ∃ s : Fin n → BoolOr,
        ∑ i ∈ A, (a i : ℕ) • AddZeroExt.of (s i) ≠
        ∑ j ∈ B, (b j : ℕ) • AddZeroExt.of (s j) := by
    intro A B hA hB a b k hkA hkB
    let s : Fin n → BoolOr := fun i ↦ if i = k then ⟨true⟩ else ⟨false⟩
    refine ⟨s, ?_⟩
    have hL : ∑ i ∈ A, (a i : ℕ) • AddZeroExt.of (s i) = AddZeroExt.of (∑ i ∈ A, s i) := by
      have h1 : ∀ i ∈ A, (a i : ℕ) • AddZeroExt.of (s i) = AddZeroExt.of (s i) := fun i _ ↦ by
        rw [addZeroExt_nsmul_of_monoid (a i) (a i).pos, hnsmul_idemp (a i) (a i).pos]
      rw [Finset.sum_congr rfl h1, addZeroExt_sum_eq_of_monoid hA]
    have hR : ∑ j ∈ B, (b j : ℕ) • AddZeroExt.of (s j) = AddZeroExt.of (∑ j ∈ B, s j) := by
      have h1 : ∀ j ∈ B, (b j : ℕ) • AddZeroExt.of (s j) = AddZeroExt.of (s j) := fun j _ ↦ by
        rw [addZeroExt_nsmul_of_monoid (b j) (b j).pos, hnsmul_idemp (b j) (b j).pos]
      rw [Finset.sum_congr rfl h1, addZeroExt_sum_eq_of_monoid hB]
    rw [hL, hR]
    intro heq
    have hval := AddZeroExt.of.inj heq
    have hR0 : ∑ j ∈ B, s j = ⟨false⟩ := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j ≠ k := fun h ↦ hkB (h ▸ hj)
      simp [s, hjk]; rfl
    have hL1 : (∑ i ∈ A, s i).val = true := by
      rw [← Finset.add_sum_erase A s hkA]
      have hsk : (s k).val = true := by simp [s]
      change ((s k).val || (∑ x ∈ A.erase k, s x).val) = true
      rw [hsk]; rfl
    rw [hR0] at hval
    rw [hval] at hL1
    exact Bool.false_ne_true hL1
  rcases hdiff with ⟨k, hk1, hk2⟩ | ⟨k, hk2, hk1⟩
  · exact aux T₁ T₂ hT₁ hT₂ α β k hk1 hk2
  · obtain ⟨s, hs⟩ := aux T₂ T₁ hT₂ hT₁ β α k hk2 hk1
    exact ⟨s, Ne.symm hs⟩

/-! ### Uncolored arithmetic storage schemes (`main.tex:597-628`) -/

/-- The subset of point indices in `P` dominated by query corner `q` (`P i r ≤ q r` for all `r`). -/
@[expose] public noncomputable def domSet {d n : ℕ} (P : Fin n → (Fin d → ℝ))
    (q : Fin d → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∀ r : Fin d, P i r ≤ q r

/-- Membership characterization for `domSet`. -/
public theorem mem_domSet {d n : ℕ} (P : Fin n → (Fin d → ℝ)) (q : Fin d → ℝ) (i : Fin n) :
    i ∈ domSet P q ↔ ∀ r : Fin d, P i r ≤ q r := by
  simp [domSet]

/-- An uncolored arithmetic storage scheme `Γ` for `n` points `P` in `ℝ^d` over a commutative
semigroup `(S, +)` (`main.tex:597-608`, Chazelle 1990 §2.3). Each generator is a nonempty subset
of point indices; every nonempty dominance query `domSet P q` must be expressible as a positive
integer combination of stored generators valid for *every* weight assignment `w : Fin n → S`. -/
public structure StorageScheme {d n : ℕ} (P : Fin n → (Fin d → ℝ)) (S : Type*)
    [AddCommSemigroup S] where
  /-- Stored generators (nonempty subsets of point indices). -/
  generators : Finset (Finset (Fin n))
  /-- Every stored generator is nonempty. -/
  nonempty_gen : ∀ g ∈ generators, g.Nonempty
  /-- Every nonempty dominance query is answered by a positive combination of generators,
  universally over all weight assignments `w : Fin n → S`. -/
  answers : ∀ q : Fin d → ℝ, (domSet P q).Nonempty →
    ∃ F ⊆ generators, ∃ coeff : Finset (Fin n) → ℕ+,
      F.Nonempty ∧
      ∀ w : Fin n → S,
        ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
          ∑ i ∈ domSet P q, AddZeroExt.of (w i)

/-- **Faithfulness Support Lemma**: Over any faithful semigroup `S`, if a positive integer
combination of nonempty generators `F` equals the sum over a nonempty target subset `T` for all
weight assignments `w : Fin n → S`, then `F.biUnion id = T` (and `F` is nonempty). -/
public theorem faithful_biUnion_eq {n : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) {F : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T.Nonempty) (hF_ne : ∀ g ∈ F, g.Nonempty) (coeff : Finset (Fin n) → ℕ+)
    (heq : ∀ w : Fin n → S,
      ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
        ∑ i ∈ T, AddZeroExt.of (w i)) :
    F.Nonempty ∧ F.biUnion id = T := by
  have hF_nonempty : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have hS_ne : Nonempty S := by
      obtain ⟨s, _⟩ := hfaith 2 {0} {1} ⟨0, Finset.mem_singleton_self 0⟩
        ⟨1, Finset.mem_singleton_self 1⟩ (by decide) (fun _ ↦ 1) (fun _ ↦ 1)
      exact ⟨s 0⟩
    obtain ⟨s₀⟩ := hS_ne
    let w₀ : Fin n → S := fun _ ↦ s₀
    have h0 := heq w₀
    simp only [Finset.sum_empty] at h0
    obtain ⟨y, hy⟩ := addZeroExt_sum_eq_of hT w₀
    rw [hy] at h0
    cases h0
  refine ⟨hF_nonempty, ?_⟩
  let T₁ : Finset (Fin n) := F.biUnion id
  have hT₁_ne : T₁.Nonempty := by
    obtain ⟨g, hg⟩ := hF_nonempty
    obtain ⟨i, hi⟩ := hF_ne g hg
    exact ⟨i, Finset.mem_biUnion.mpr ⟨g, hg, hi⟩⟩
  let rawCoeff : Fin n → ℕ := fun i ↦ ∑ g ∈ F.filter (fun g ↦ i ∈ g), (coeff g : ℕ)
  have hraw_pos : ∀ i ∈ T₁, 0 < rawCoeff i := by
    intro i hi
    obtain ⟨g, hgF, hig⟩ := Finset.mem_biUnion.mp hi
    have hmem : g ∈ F.filter (fun g ↦ i ∈ g) := Finset.mem_filter.mpr ⟨hgF, hig⟩
    have hle := Finset.single_le_sum (f := fun g ↦ (coeff g : ℕ)) (fun _ _ ↦ Nat.zero_le _) hmem
    exact lt_of_lt_of_le (coeff g).pos hle
  let α : Fin n → ℕ+ := fun i ↦ ⟨max 1 (rawCoeff i), by omega⟩
  have hrewrite : ∀ w : Fin n → S,
      ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
        ∑ i ∈ T₁, (α i : ℕ) • AddZeroExt.of (w i) := by
    intro w
    have h1 : ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
        ∑ g ∈ F, ∑ i ∈ T₁, if i ∈ g then (coeff g : ℕ) • AddZeroExt.of (w i) else 0 := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.smul_sum]
      have hsub : g ⊆ T₁ := fun i hi ↦ Finset.mem_biUnion.mpr ⟨g, hg, hi⟩
      have hfilt : T₁.filter (fun i ↦ i ∈ g) = g := by
        ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
      rw [← Finset.sum_filter, hfilt]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_filter, ← Finset.sum_smul]
    have hα : (α i : ℕ) = rawCoeff i := by
      have hp := hraw_pos i hi
      change max 1 (rawCoeff i) = rawCoeff i
      omega
    rw [hα]
  by_contra hneq
  obtain ⟨w, hw⟩ := hfaith n T₁ T hT₁_ne hT hneq α (fun _ ↦ 1)
  have h1 := heq w
  rw [hrewrite w] at h1
  have h2 : ∑ j ∈ T, ((1 : ℕ+) : ℕ) • AddZeroExt.of (w j) = ∑ j ∈ T, AddZeroExt.of (w j) := by
    apply Finset.sum_congr rfl; intro j _; simp
  rw [h2] at hw
  exact hw h1

/-- Minimum number of generators in `Γ` needed to answer dominance query `q` (`t(P, Γ, q)`,
`main.tex:626-628`). Equals `0` when `domSet P q = ∅`. -/
public noncomputable def queryCost {d n : ℕ} {S : Type*} [AddCommSemigroup S]
    (P : Fin n → (Fin d → ℝ)) (Γ : StorageScheme P S) (q : Fin d → ℝ) : ℕ :=
  if (domSet P q).Nonempty then
    sInf { k : ℕ | ∃ F ⊆ Γ.generators, ∃ coeff : Finset (Fin n) → ℕ+,
      F.card = k ∧
      ∀ w : Fin n → S,
        ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
          ∑ i ∈ domSet P q, AddZeroExt.of (w i) }
  else 0

/-- Any valid answering subcollection `F ⊆ Γ.generators` for a nonempty query `q` upper-bounds
`queryCost P Γ q`. -/
public theorem queryCost_le_of_answer {d n : ℕ} {S : Type*} [AddCommSemigroup S]
    (P : Fin n → (Fin d → ℝ)) (Γ : StorageScheme P S) (q : Fin d → ℝ)
    (hq : (domSet P q).Nonempty) {F : Finset (Finset (Fin n))} (hFsub : F ⊆ Γ.generators)
    (coeff : Finset (Fin n) → ℕ+)
    (heq : ∀ w : Fin n → S,
      ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
        ∑ i ∈ domSet P q, AddZeroExt.of (w i)) :
    queryCost P Γ q ≤ F.card := by
  simp only [queryCost, hq, ↓reduceIte]
  exact Nat.sInf_le ⟨F, hFsub, coeff, rfl, heq⟩

/-- When `domSet P q` is empty, `queryCost P Γ q = 0`. -/
public theorem queryCost_eq_zero_of_not_nonempty {d n : ℕ} {S : Type*} [AddCommSemigroup S]
    (P : Fin n → (Fin d → ℝ)) (Γ : StorageScheme P S) (q : Fin d → ℝ)
    (hq : ¬(domSet P q).Nonempty) : queryCost P Γ q = 0 := by
  simp only [queryCost, hq, ↓reduceIte]

/-- Under a faithful semigroup, every nonempty dominance query `q` has a witnessing subcollection
`F ⊆ Γ.generators` of cardinality `queryCost P Γ q` whose union equals `domSet P q` (hence
`1 ≤ queryCost P Γ q`). -/
public theorem queryCost_spec_of_faithful {d n : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) (P : Fin n → (Fin d → ℝ)) (Γ : StorageScheme P S)
    (q : Fin d → ℝ) (hq : (domSet P q).Nonempty) :
    ∃ F ⊆ Γ.generators, F.card = queryCost P Γ q ∧ F.biUnion id = domSet P q ∧ 1 ≤ F.card := by
  let K : Set ℕ := { k : ℕ | ∃ F ⊆ Γ.generators, ∃ coeff : Finset (Fin n) → ℕ+,
    F.card = k ∧
    ∀ w : Fin n → S,
      ∑ g ∈ F, (coeff g : ℕ) • (∑ i ∈ g, AddZeroExt.of (w i)) =
        ∑ i ∈ domSet P q, AddZeroExt.of (w i) }
  have hKne : K.Nonempty := by
    obtain ⟨F, hFsub, coeff, _, heq⟩ := Γ.answers q hq
    exact ⟨F.card, F, hFsub, coeff, rfl, heq⟩
  have hmem : sInf K ∈ K := Nat.sInf_mem hKne
  obtain ⟨F, hFsub, coeff, hcard, heq⟩ := hmem
  obtain ⟨hFne, hbi⟩ :=
    faithful_biUnion_eq hfaith hq (fun g hg ↦ Γ.nonempty_gen g (hFsub hg)) coeff heq
  refine ⟨F, hFsub, ?_, hbi, Finset.card_pos.mpr hFne⟩
  simp only [queryCost, hq, ↓reduceIte]
  exact hcard

/-- Any faithful storage scheme for `n` distinct points in `ℝ^d` stores at least `n` generators. -/
public theorem card_generators_ge_n_of_injective {d n : ℕ} {S : Type*} [AddCommSemigroup S]
    (hfaith : IsFaithfulSemigroup S) (P : Fin n → (Fin d → ℝ)) (hinj : Function.Injective P)
    (Γ : StorageScheme P S) : n ≤ Γ.generators.card := by
  have hpick : ∀ i : Fin n, ∃ g ∈ Γ.generators, i ∈ g ∧ g ⊆ domSet P (P i) := by
    intro i
    have hi_mem : i ∈ domSet P (P i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun _ ↦ le_rfl⟩
    obtain ⟨F, hFsub, _, hbi, _⟩ := queryCost_spec_of_faithful hfaith P Γ (P i) ⟨i, hi_mem⟩
    rw [← hbi] at hi_mem
    obtain ⟨g, hgF, hig⟩ := Finset.mem_biUnion.mp hi_mem
    refine ⟨g, hFsub hgF, hig, ?_⟩
    intro j hj
    rw [← hbi]
    exact Finset.mem_biUnion.mpr ⟨g, hgF, hj⟩
  choose gen hgen_mem hgen_in hgen_sub using hpick
  have hgen_inj : Function.Injective gen := by
    intro i j hij
    have hi_in_j : i ∈ domSet P (P j) := hgen_sub j (hij ▸ hgen_in i)
    have hj_in_i : j ∈ domSet P (P i) := hgen_sub i (hij.symm ▸ hgen_in j)
    have hle1 : ∀ r, P i r ≤ P j r := (Finset.mem_filter.mp hi_in_j).2
    have hle2 : ∀ r, P j r ≤ P i r := (Finset.mem_filter.mp hj_in_i).2
    exact hinj (funext fun r ↦ le_antisymm (hle1 r) (hle2 r))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ Γ.generators.card :=
    Finset.card_le_card_of_injOn gen (fun i _ ↦ hgen_mem i)
      (fun i _ j _ h ↦ hgen_inj h)
  simpa using hcard

/-! ### Uniform probability measures on `[0, 1]^d` and `([0, 1]^d)^n` -/

/-- The uniform probability measure on the unit cube `[0, 1]^d ⊆ ℝ^d`. -/
@[expose] public noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ (1 : ℝ)))

/-- Characterization of `unitCubeMeasure d` as restricted Lebesgue measure on `[0, 1]^d`. -/
public theorem unitCubeMeasure_eq_restrict (d : ℕ) :
    unitCubeMeasure d = volume.restrict (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ (1 : ℝ))) := rfl

/-- `unitCubeMeasure d` is a probability measure. -/
public instance instIsProbabilityMeasureUnitCube (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  constructor
  simp [unitCubeMeasure, Real.volume_Icc_pi]

/-- The uniform product probability measure on `n` independent points in `[0, 1]^d`. -/
@[expose] public noncomputable def randPointsMeasure (d n : ℕ) :
    Measure (Fin n → (Fin d → ℝ)) :=
  Measure.pi (fun _ : Fin n ↦ unitCubeMeasure d)

/-- Product-measure formula for `randPointsMeasure`. -/
public theorem randPointsMeasure_eq_pi (d n : ℕ) :
    randPointsMeasure d n = Measure.pi (fun _ : Fin n ↦ unitCubeMeasure d) := rfl

/-- `randPointsMeasure d n` is a probability measure. -/
public instance instIsProbabilityMeasureRandPoints (d n : ℕ) :
    IsProbabilityMeasure (randPointsMeasure d n) := by
  constructor
  simp [randPointsMeasure]

/-- Helper measure bound `unitCubeMeasure_pi_Ioc`. -/
public theorem unitCubeMeasure_pi_Ioc {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ 1) :
    unitCubeMeasure d (Set.pi Set.univ fun r ↦ Set.Ioc (a r) (b r)) =
      ENNReal.ofReal (∏ r : Fin d, (b r - a r)) := by
  have hsub : (Set.pi Set.univ fun r ↦ Set.Ioc (a r) (b r)) ⊆
      Set.Icc (0 : Fin d → ℝ) (fun _ ↦ (1 : ℝ)) := by
    intro x hx
    exact ⟨fun r ↦ le_trans (ha r) (le_of_lt (hx r trivial).1),
      fun r ↦ le_trans (hx r trivial).2 (hb r)⟩
  rw [unitCubeMeasure, Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
    Set.inter_eq_left.mpr hsub, volume_pi_pi]
  simp only [Real.volume_Ioc]
  rw [ENNReal.ofReal_prod_of_nonneg (fun r _ ↦ sub_nonneg.mpr (hab r))]

/-- Helper measure bound `unitCubeMeasure_pi_Ico_le`. -/
public theorem unitCubeMeasure_pi_Ico_le {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ r, a r ≤ b r) :
    unitCubeMeasure d (Set.pi Set.univ fun r ↦ Set.Ico (a r) (b r)) ≤
      ENNReal.ofReal (∏ r : Fin d, (b r - a r)) := by
  calc unitCubeMeasure d (Set.pi Set.univ fun r ↦ Set.Ico (a r) (b r))
      ≤ volume (Set.pi Set.univ fun r ↦ Set.Ico (a r) (b r)) := Measure.restrict_apply_le _ _
    _ = ∏ r : Fin d, ENNReal.ofReal (b r - a r) := by
        rw [volume_pi_pi]; simp only [Real.volume_Ico]
    _ = ENNReal.ofReal (∏ r : Fin d, (b r - a r)) :=
        (ENNReal.ofReal_prod_of_nonneg (fun r _ ↦ sub_nonneg.mpr (hab r))).symm

/-- Helper measure bound `unitCubeMeasure_core_ge`. -/
public theorem unitCubeMeasure_core_ge {d : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ENNReal.ofReal (1 - (d : ℝ) * η) ≤
      unitCubeMeasure d (Set.Icc (fun _ : Fin d ↦ η) (fun _ : Fin d ↦ (1 : ℝ))) := by
  have hsub : Set.Icc (fun _ : Fin d ↦ η) (fun _ : Fin d ↦ (1 : ℝ)) ⊆
      Set.Icc (0 : Fin d → ℝ) (fun _ ↦ (1 : ℝ)) := fun x hx ↦
    ⟨fun r ↦ le_trans hη0 (hx.1 r), hx.2⟩
  rw [unitCubeMeasure, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub,
    Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hη1)]
  apply ENNReal.ofReal_le_ofReal
  have hbern : 1 + (d : ℝ) * (-η) ≤ (1 + (-η)) ^ d :=
    one_add_mul_le_pow (by linarith) d
  have hsub_eq : (1 + (-η)) ^ d = (1 - η) ^ d := by ring
  linarith


end Papers.arxiv_2603_11898
