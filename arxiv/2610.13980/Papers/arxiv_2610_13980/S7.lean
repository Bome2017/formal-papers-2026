module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Wang, Qingrui Yin, Aifa Wang, "The
   strong nonfinite basis property of $S_7$", arXiv:2610.13980,
   https://arxiv.org/abs/2610.13980. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.Flat

/-!
# The Three-Element AI-Semiring `S7` and Strong Nonfinite Basability

Formalization of Sections 1–2 of Lili Wang, Qingrui Yin, and Aifa Wang,
*The strong nonfinite basis property of $S_7$* (`arXiv:2610.13980`), covering strong nonfinite
basability (`Papers.arxiv_2610_13980.IsStronglyNonfinitelyBased`), the three-element ai-semiring
`Papers.arxiv_2610_13980.S7` (`{1, a, ∞}`), its natural order `natLE`, multiset/finset/word/term
evaluation on `{1, a}`-valued assignments, and variable-content equality for `S7`-identities.

## Main declarations

- `IsStronglyNonfinitelyBased`,
  `IsStronglyNonfinitelyBased.not_isFinitelyBased_of_finEqTheory_subset`,
  `IsStronglyNonfinitelyBased.not_isFinitelyBased`,
  `IsStronglyNonfinitelyBased.not_isFinitelyBased_of_mem_variety`,
  `isStronglyNonfinitelyBased_iff_forall_ulift`, `isStronglyNonfinitelyBased_ulift_iff`,
  `isStronglyNonfinitelyBased_iff_of_equiv`.
- `S7`, `card_S7`, `S7.flatZero_eq`, `S7.isAbsorbingTop_infty`, `S7.natLE_one_iff`,
  `S7.natLE_a_iff`, `S7.natLE_infty`.
- `S7.multiset_prod_eq_one_iff`, `S7.multiset_prod_eq_a_iff`, `S7.multiset_prod_eq_infty_iff`,
  `S7.multiset_map_prod_eq_one_iff`, `S7.multiset_map_prod_eq_a_iff`,
  `S7.multiset_map_prod_eq_infty_iff`, `S7.count_map_a`, `S7.prod_ite_mem_eq_one_iff`,
  `S7.prod_ite_mem_eq_a_iff`, `S7.prod_ite_mem_eq_infty_iff`.
- `S7.lift_eq_multiset_prod`, `S7.lift_eq_one_iff`, `S7.lift_eq_a_iff`, `S7.lift_eq_infty_iff`,
  `S7.lift_eq_finset_prod_of_nodup`, `S7.realize_eq_one_iff_forall_eq_one`, `S7.realize_eq_a_iff`,
  `S7.realize_eq_a_of_all_a`, `S7.realize_eq_infty_of_exists_two_a`,
  `S7.varFinset_subset_of_forall_natLE`, `S7.varFinset_eq_of_satisfiesEquation`.

## Source correspondence

- Specification file: `S7-strong-nonfinite-basis.tex`
- `\label{tab:s7}` (lines 96–124): `S7`, Cayley tables, `S7.instCommMonoid`,
  `S7.instAddIdempSemiring`, `S7.instIsFlatSemiring`, `card_S7`.
- Section 1 (lines 140–142): `IsStronglyNonfinitelyBased`,
  `IsStronglyNonfinitelyBased.not_isFinitelyBased_of_finEqTheory_subset`,
  `IsStronglyNonfinitelyBased.not_isFinitelyBased`,
  `IsStronglyNonfinitelyBased.not_isFinitelyBased_of_mem_variety`,
  `isStronglyNonfinitelyBased_iff_forall_ulift`, `isStronglyNonfinitelyBased_ulift_iff`,
  `isStronglyNonfinitelyBased_iff_of_equiv`.
- `\label{sec:prelim}`, `\label{eq:expansion}` (lines 173–220): natural order and word,
  multiset, and `{1, a}`-assignment evaluation in `S7`.
- Section 3 preparation (lines 324–327): `S7.varFinset_eq_of_satisfiesEquation` and word/term
  realization lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13980

universe u v

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### Strong Nonfinite Basability -/

section StronglyNonfinitelyBased

/-- A finite ai-semiring `A : Type u` is *strongly nonfinitely based* if every finite ai-semiring
`R : Type u` whose generated variety `V(R)` contains `A` is nonfinitely based. -/
def IsStronglyNonfinitelyBased (A : Type u) [AddIdempSemiring A] : Prop :=
  Finite A ∧ ∀ (R : Type u) [AddIdempSemiring R], Finite R →
    bundled A ∈ variety R → ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R

/-- Definitional unfolding of `IsStronglyNonfinitelyBased`. -/
theorem isStronglyNonfinitelyBased_def (A : Type u) [AddIdempSemiring A] :
    IsStronglyNonfinitelyBased A =
      (Finite A ∧ ∀ (R : Type u) [AddIdempSemiring R], Finite R →
        bundled A ∈ variety R → ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R) := rfl

@[grind =] theorem isStronglyNonfinitelyBased_iff {A : Type u} [AddIdempSemiring A] :
    IsStronglyNonfinitelyBased A ↔
      Finite A ∧ ∀ (R : Type u) [AddIdempSemiring R], Finite R →
        bundled A ∈ variety R → ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R :=
  Iff.rfl

/-- A strongly nonfinitely based ai-semiring is finite. -/
theorem IsStronglyNonfinitelyBased.finite {A : Type u} [AddIdempSemiring A]
    (h : IsStronglyNonfinitelyBased A) : Finite A := h.1

private lemma satisfiesEquation_ulift_iff {S : Type u} [AddIdempSemiring S] {α : Type*}
    {t₁ t₂ : addIdempSemiring.Term α} :
    @SatisfiesEquation _ (ULift.{v} S) (@toStructure _ instULift) _ t₁ t₂ ↔
      SatisfiesEquation S t₁ t₂ := by
  rw [toStructure_ulift_eq_uliftStructure S]
  exact (FirstOrder.Language.Equiv.ulift addIdempSemiring S).satisfiesEquation_iff

private lemma exists_equiv_ulift_fin (R : Type v) [AddIdempSemiring R] [Finite R] :
    ∃ (n : ℕ) (inst : AddIdempSemiring (ULift.{u} (Fin n))),
      Nonempty (@FirstOrder.Language.Equiv addIdempSemiring R (ULift.{u} (Fin n))
        toStructure (@toStructure (ULift.{u} (Fin n)) inst)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin R
  let eU : R ≃ ULift.{u} (Fin n) := e.trans Equiv.ulift.symm
  let addU (x y : ULift.{u} (Fin n)) : ULift.{u} (Fin n) := eU (eU.symm x + eU.symm y)
  let mulU (x y : ULift.{u} (Fin n)) : ULift.{u} (Fin n) := eU (eU.symm x * eU.symm y)
  let instU : AddIdempSemiring (ULift.{u} (Fin n)) :=
    { add := addU, mul := mulU
      add_assoc x y z := by
        change addU (addU x y) z = addU x (addU y z); simp [addU, add_assoc]
      add_comm x y := by change addU x y = addU y x; simp [addU, add_comm]
      add_self x := by change addU x x = x; simp [addU]
      mul_assoc x y z := by
        change mulU (mulU x y) z = mulU x (mulU y z); simp [mulU, mul_assoc]
      left_distrib x y z := by
        change mulU x (addU y z) = addU (mulU x y) (mulU x z)
        simp [addU, mulU, left_distrib]
      right_distrib x y z := by
        change mulU (addU x y) z = addU (mulU x z) (mulU y z)
        simp [addU, mulU, right_distrib] }
  exact ⟨n, instU, ⟨@mkEquiv R (ULift.{u} (Fin n)) _ instU eU
    (fun a b ↦ show eU (a + b) = addU (eU a) (eU b) by simp [addU])
    (fun a b ↦ show eU (a * b) = mulU (eU a) (eU b) by simp [mulU])⟩⟩

/-- Cross-universe elimination of `IsStronglyNonfinitelyBased`: if `A : Type u` is strongly
nonfinitely based and `R : Type v` is a finite ai-semiring whose equational theory is contained
in that of `A`, then `R` is nonfinitely based. -/
theorem IsStronglyNonfinitelyBased.not_isFinitelyBased_of_finEqTheory_subset
    {A : Type u} [AddIdempSemiring A] (hA : IsStronglyNonfinitelyBased A)
    {R : Type v} [AddIdempSemiring R] [Finite R]
    (hsub : FirstOrder.Language.finEqTheory addIdempSemiring R ⊆
      FirstOrder.Language.finEqTheory addIdempSemiring A) :
    ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R := by
  obtain ⟨n, instU, ⟨iso⟩⟩ := exists_equiv_ulift_fin.{u, v} R
  have hmemU : bundled A ∈ @variety (ULift.{u} (Fin n)) instU := by
    rw [@mem_variety_iff (ULift.{u} (Fin n)) instU]
    intro eq heq
    exact mem_finEqTheory_iff.mp
      (hsub (mem_finEqTheory_iff.mpr (iso.satisfiesEquation_iff.mpr heq)))
  have hfinU : Finite (ULift.{u} (Fin n)) :=
    (Equiv.finite_iff Equiv.ulift.symm).mp inferInstance
  have hnfb : ¬ @IsFinitelyBased addIdempSemiring (ULift.{u} (Fin n)) (@toStructure _ instU) :=
    @hA.2 (ULift.{u} (Fin n)) instU hfinU hmemU
  exact fun hfb ↦ hnfb (iso.isFinitelyBased_iff.mp hfb)

/-- Universe-polymorphic elimination of `IsStronglyNonfinitelyBased`: if `A` is strongly
nonfinitely based and `R : Type u` is a finite ai-semiring whose variety contains `ULift.{u} A`,
then `R` is nonfinitely based. -/
theorem IsStronglyNonfinitelyBased.not_isFinitelyBased {A : Type} [AddIdempSemiring A]
    (hA : IsStronglyNonfinitelyBased A) {R : Type u} [AddIdempSemiring R] [Finite R]
    (hmem : bundled (ULift.{u} A) ∈ variety R) :
    ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R := by
  refine hA.not_isFinitelyBased_of_finEqTheory_subset fun eq heq ↦ ?_
  rw [mem_finEqTheory_iff] at heq ⊢
  exact (satisfiesEquation_ulift_iff (S := A)).mp (mem_variety_iff.mp hmem eq heq)

/-- Same-universe elimination of `IsStronglyNonfinitelyBased`: if `A : Type u` is strongly
nonfinitely based and `R : Type u` is a finite ai-semiring whose variety contains `A`, then
`R` is nonfinitely based. -/
theorem IsStronglyNonfinitelyBased.not_isFinitelyBased_of_mem_variety
    {A R : Type u} [AddIdempSemiring A] [AddIdempSemiring R] [Finite R]
    (hA : IsStronglyNonfinitelyBased A) (hmem : bundled A ∈ variety R) :
    ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R :=
  hA.2 R inferInstance hmem

/-- Universe-polymorphic characterization of `IsStronglyNonfinitelyBased` at base universe `0`. -/
theorem isStronglyNonfinitelyBased_iff_forall_ulift {A : Type} [AddIdempSemiring A] :
    IsStronglyNonfinitelyBased A ↔
      Finite A ∧ ∀ (R : Type u) [AddIdempSemiring R], Finite R →
        bundled (ULift.{u} A) ∈ variety R →
          ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring R := by
  refine ⟨fun hA ↦ ⟨hA.finite, fun R _ _ hmem ↦ hA.not_isFinitelyBased hmem⟩, ?_⟩
  rintro ⟨hfinA, hU⟩
  refine ⟨hfinA, fun R _ hfinR hmemR ↦ ?_⟩
  have hfinU : Finite (ULift.{u} R) := (Equiv.finite_iff Equiv.ulift.symm).mp hfinR
  have hmemU : bundled (ULift.{u} A) ∈ variety (ULift.{u} R) := by
    rw [mem_variety_iff] at hmemR ⊢
    intro eq heqU
    exact satisfiesEquation_ulift_iff.mpr
      (hmemR eq (satisfiesEquation_ulift_iff.mp heqU))
  intro hfbR
  apply hU (ULift.{u} R) hfinU hmemU
  rw [isFinitelyBased_iff_isFinitelyBasedClass_variety] at hfbR ⊢
  exact (isFinitelyBasedClass_variety_ulift_iff R).mpr hfbR

private lemma isStronglyNonfinitelyBased_of_equiv {A : Type u} {B : Type v}
    [AddIdempSemiring A] [AddIdempSemiring B] (e : A ≃[addIdempSemiring] B)
    (hA : IsStronglyNonfinitelyBased A) : IsStronglyNonfinitelyBased B := by
  refine ⟨(Equiv.finite_iff e.toEquiv).mp hA.finite, fun R _ _ hmem ↦ ?_⟩
  refine hA.not_isFinitelyBased_of_finEqTheory_subset ?_
  rw [e.finEqTheory_eq]
  intro eq heq
  rw [mem_finEqTheory_iff] at heq ⊢
  exact mem_variety_iff.mp hmem eq heq

/-- Strong nonfinite basability is invariant under `addIdempSemiring`-isomorphism across arbitrary
universes. -/
theorem isStronglyNonfinitelyBased_iff_of_equiv {A : Type u} {B : Type v} [AddIdempSemiring A]
    [AddIdempSemiring B] (e : A ≃[addIdempSemiring] B) :
    IsStronglyNonfinitelyBased A ↔ IsStronglyNonfinitelyBased B :=
  ⟨isStronglyNonfinitelyBased_of_equiv e, isStronglyNonfinitelyBased_of_equiv e.symm⟩

/-- Strong nonfinite basability is invariant under universe lifting `ULift`. -/
@[simp] theorem isStronglyNonfinitelyBased_ulift_iff {A : Type u} [AddIdempSemiring A] :
    IsStronglyNonfinitelyBased (ULift.{v} A) ↔ IsStronglyNonfinitelyBased A :=
  isStronglyNonfinitelyBased_iff_of_equiv
    (mkEquiv (S := ULift.{v} A) (T := A) Equiv.ulift (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

end StronglyNonfinitelyBased

/-! ### The Three-Element AI-Semiring `S7` -/

/-- The three-element additively idempotent semiring `S₇ = {1, a, ∞}` with flat addition
(`x + y = ∞` for `x ≠ y`) and commutative monoid multiplication (`1` identity, `a * a = ∞`,
`∞` absorbing). -/
inductive S7 : Type
  /-- Multiplicative identity `1`. -/ | one
  /-- Generator `a` satisfying `a * a = ∞`. -/ | a
  /-- Absorbing element `∞` (both multiplicative zero and additive top). -/ | infty
  deriving DecidableEq

/-- `Fintype` instance on `S7`. -/
instance S7.instFintype : Fintype S7 := ⟨{.one, .a, .infty}, fun x ↦ by cases x <;> simp⟩
/-- `Nonempty` instance on `S7`. -/
instance S7.instNonempty : Nonempty S7 := ⟨.one⟩
/-- `Nontrivial` instance on `S7`. -/
instance S7.instNontrivial : Nontrivial S7 := ⟨.one, .a, by decide⟩
/-- The ai-semiring `S7` has cardinality `3`. -/
@[simp] theorem card_S7 : Fintype.card S7 = 3 := rfl

namespace S7

/-- Addition on `S7`: `x + x = x` and `x + y = ∞` for `x ≠ y`. -/
instance instAdd : Add S7 := ⟨fun | .one, .one => .one | .a, .a => .a | _, _ => .infty⟩
/-- Multiplication on `S7`: `1` is the identity, `a * a = ∞`, and `∞` is absorbing. -/
instance instMul : Mul S7 := ⟨fun | .one, x => x | x, .one => x | .a, .a => .infty | _, _ => .infty⟩
/-- Multiplicative identity `1 = S7.one` on `S7`. -/
instance instOne : One S7 := ⟨.one⟩

/-- `CommMonoid` instance on `S7` for multiplication. -/
instance instCommMonoid : CommMonoid S7 where
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

/-- `AddIdempSemiring` instance on `S7`, sharing the `Semigroup` structure of `CommMonoid S7`. -/
instance instAddIdempSemiring : AddIdempSemiring S7 where
  toSemigroup := inferInstance
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_self x := by cases x <;> rfl
  left_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl
  right_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

@[simp, grind =] theorem one_eq : (1 : S7) = S7.one := rfl
@[simp, grind =] theorem add_infty (x : S7) : x + S7.infty = S7.infty := by cases x <;> rfl
@[simp, grind =] theorem infty_add (x : S7) : S7.infty + x = S7.infty := by cases x <;> rfl
@[simp, grind =] theorem one_add_a : S7.one + S7.a = S7.infty := rfl
@[simp, grind =] theorem a_add_one : S7.a + S7.one = S7.infty := rfl
@[simp, grind =] protected theorem one_mul (x : S7) : S7.one * x = x := by cases x <;> rfl
@[simp, grind =] protected theorem mul_one (x : S7) : x * S7.one = x := by cases x <;> rfl
@[simp, grind =] theorem a_mul_a : S7.a * S7.a = S7.infty := rfl
@[simp, grind =] theorem infty_mul (x : S7) : S7.infty * x = S7.infty := by cases x <;> rfl
@[simp, grind =] theorem mul_infty (x : S7) : x * S7.infty = S7.infty := by cases x <;> rfl

@[simp] theorem one_pow (n : ℕ) : S7.one ^ n = S7.one := by
  induction n with | zero => rfl | succ _ ih => simp [pow_succ, ih]

@[simp] theorem infty_pow {n : ℕ} (hn : n ≠ 0) : S7.infty ^ n = S7.infty := by
  cases n with | zero => exact (hn rfl).elim | succ _ => simp [pow_succ]

/-- For every `n ≥ 2`, `S7.a ^ n = S7.infty`. -/
theorem pow_a_two_le {n : ℕ} (hn : 2 ≤ n) : S7.a ^ n = S7.infty := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [pow_add, pow_two]

/-- The sum of two distinct elements of `S7` is `S7.infty`. -/
theorem add_eq_infty_of_ne {x y : S7} (h : x ≠ y) : x + y = S7.infty := by
  cases x <;> cases y <;> simp_all

theorem add_eq_one_iff {x y : S7} : x + y = S7.one ↔ x = S7.one ∧ y = S7.one := by
  cases x <;> cases y <;> simp

theorem mul_eq_one_iff {x y : S7} : x * y = S7.one ↔ x = S7.one ∧ y = S7.one := by
  cases x <;> cases y <;> simp

theorem ne_infty_iff {x : S7} : x ≠ S7.infty ↔ x = S7.one ∨ x = S7.a := by
  cases x <;> simp

/-- `S7` is a flat additively idempotent semiring with flat zero `S7.infty`. -/
instance instIsFlatSemiring : IsFlatSemiring S7 where
  nontrivial := inferInstance
  exists_zero := ⟨.infty, fun x ↦ ⟨infty_mul x, mul_infty x⟩, fun _ _ h ↦ add_eq_infty_of_ne h⟩

/-- The `flatZero` of `S7` is `S7.infty`. -/
@[simp] theorem flatZero_eq : flatZero S7 = S7.infty :=
  (eq_flatZero_of_mul_absorbing infty_mul).symm

/-- `S7.infty` absorbs both addition and multiplication in `S7`. -/
theorem isAbsorbingTop_infty : IsAbsorbingTop S7.infty :=
  ⟨add_infty, infty_add, mul_infty, infty_mul⟩

/-! ### Natural Order on `S7` -/

theorem natLE_one_iff {x : S7} : natLE x S7.one ↔ x = S7.one := by cases x <;> simp
theorem natLE_a_iff {x : S7} : natLE x S7.a ↔ x = S7.a := by cases x <;> simp
/-- Every element of `S7` lies below `S7.infty` in the natural order. -/
theorem natLE_infty (x : S7) : natLE x S7.infty := by simp
theorem infty_natLE_iff {x : S7} : natLE S7.infty x ↔ x = S7.infty := by cases x <;> simp

/-! ### Multiset and Finite-Set Evaluation in `S7` -/

/-- Any multiset over `S7` containing `S7.infty` has product `S7.infty`. -/
theorem multiset_prod_eq_infty_of_mem {s : Multiset S7} (h : S7.infty ∈ s) :
    s.prod = S7.infty := by rw [← Multiset.prod_erase h, infty_mul]

/-- A multiset over `S7` omitting `S7.infty` has product `S7.a ^ s.count S7.a`. -/
theorem multiset_prod_eq_pow_count_a {s : Multiset S7} (h : S7.infty ∉ s) :
    s.prod = S7.a ^ s.count S7.a :=
  Multiset.prod_eq_pow_single S7.a fun x hx hxs ↦ by
    cases x with | one => rfl | a => exact (hx rfl).elim | infty => exact (h hxs).elim

private lemma pow_a_cases (n : ℕ) :
    (S7.a ^ n = S7.one ↔ n = 0) ∧ (S7.a ^ n = S7.a ↔ n = 1) ∧ (S7.a ^ n = S7.infty ↔ 2 ≤ n) := by
  rcases Nat.lt_trichotomy n 1 with h0 | h1 | h2
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp h0; simp
  · rw [h1, pow_one]; simp
  · have hge : 2 ≤ n := by omega
    rw [pow_a_two_le hge]
    exact ⟨⟨(fun h ↦ by cases h), fun h ↦ by omega⟩,
      ⟨(fun h ↦ by cases h), fun h ↦ by omega⟩, by simp [hge]⟩

theorem multiset_prod_eq_one_iff {s : Multiset S7} :
    s.prod = S7.one ↔ S7.infty ∉ s ∧ s.count S7.a = 0 := by
  by_cases hinf : S7.infty ∈ s
  · simp [multiset_prod_eq_infty_of_mem hinf, hinf]
  · simp [multiset_prod_eq_pow_count_a hinf, hinf, (pow_a_cases (s.count S7.a)).1]

/-- A multiset over `S7` has product `S7.one` iff every element in it equals `S7.one`. -/
theorem multiset_prod_eq_one_iff_forall {s : Multiset S7} :
    s.prod = S7.one ↔ ∀ x ∈ s, x = S7.one := by
  rw [multiset_prod_eq_one_iff, Multiset.count_eq_zero]
  refine ⟨fun ⟨hinf, ha⟩ x hx ↦ ?_, fun h ↦ ⟨fun hi ↦ ?_, fun ha ↦ ?_⟩⟩
  · cases x with | one => rfl | a => exact (ha hx).elim | infty => exact (hinf hx).elim
  · cases h S7.infty hi
  · cases h S7.a ha

theorem multiset_prod_eq_a_iff {s : Multiset S7} :
    s.prod = S7.a ↔ S7.infty ∉ s ∧ s.count S7.a = 1 := by
  by_cases hinf : S7.infty ∈ s
  · simp [multiset_prod_eq_infty_of_mem hinf, hinf]
  · simp [multiset_prod_eq_pow_count_a hinf, hinf, (pow_a_cases (s.count S7.a)).2.1]

theorem multiset_prod_eq_infty_iff {s : Multiset S7} :
    s.prod = S7.infty ↔ S7.infty ∈ s ∨ 2 ≤ s.count S7.a := by
  by_cases hinf : S7.infty ∈ s
  · simp [multiset_prod_eq_infty_of_mem hinf, hinf]
  · simp [multiset_prod_eq_pow_count_a hinf, hinf, (pow_a_cases (s.count S7.a)).2.2]

private lemma not_mem_infty_map {α : Type*} {m : Multiset α} {v : α → S7}
    (hv : ∀ x ∈ m, v x = S7.one ∨ v x = S7.a) : S7.infty ∉ m.map v := by
  simp only [Multiset.mem_map, not_exists, not_and]
  intro x hx hvx; rcases hv x hx with h | h <;> rw [h] at hvx <;> cases hvx

theorem multiset_map_prod_eq_one_iff {α : Type*} {m : Multiset α} {v : α → S7}
    (hv : ∀ x ∈ m, v x = S7.one ∨ v x = S7.a) :
    (m.map v).prod = S7.one ↔ (m.map v).count S7.a = 0 := by
  simp [multiset_prod_eq_one_iff, not_mem_infty_map hv]

theorem multiset_map_prod_eq_a_iff {α : Type*} {m : Multiset α} {v : α → S7}
    (hv : ∀ x ∈ m, v x = S7.one ∨ v x = S7.a) :
    (m.map v).prod = S7.a ↔ (m.map v).count S7.a = 1 := by
  simp [multiset_prod_eq_a_iff, not_mem_infty_map hv]

theorem multiset_map_prod_eq_infty_iff {α : Type*} {m : Multiset α} {v : α → S7}
    (hv : ∀ x ∈ m, v x = S7.one ∨ v x = S7.a) :
    (m.map v).prod = S7.infty ↔ 2 ≤ (m.map v).count S7.a := by
  simp [multiset_prod_eq_infty_iff, not_mem_infty_map hv]

/-- Number of `S7.a`-valued elements in `m.map v` equals `m.countP (fun x ↦ v x = S7.a)`. -/
theorem count_map_a {α : Type*} (m : Multiset α) (v : α → S7) :
    (m.map v).count S7.a = m.countP (fun x ↦ v x = S7.a) := by
  rw [Multiset.count, Multiset.countP_map, Multiset.countP_eq_card_filter]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

theorem prod_eq_one_iff {α : Type*} {E : Finset α} {v : α → S7} :
    (∏ x ∈ E, v x) = S7.one ↔ ∀ x ∈ E, v x = S7.one := by
  change (E.val.map v).prod = S7.one ↔ ∀ x ∈ E, v x = S7.one
  rw [multiset_prod_eq_one_iff_forall]; simp

theorem prod_ite_mem_eq_one_iff {α : Type*} [DecidableEq α] (E Z : Finset α) :
    (∏ x ∈ E, if x ∈ Z then S7.a else S7.one) = S7.one ↔ Disjoint E Z := by
  rw [prod_eq_one_iff, Finset.disjoint_left]
  exact forall₂_congr fun x _ ↦ by split_ifs with hx <;> simp [hx]

private lemma count_map_ite_mem {α : Type*} [DecidableEq α] (E Z : Finset α) :
    (E.val.map fun x ↦ if x ∈ Z then S7.a else S7.one).count S7.a = (E ∩ Z).card := by
  rw [Multiset.count_map, Multiset.filter_congr (q := fun x ↦ x ∈ Z) fun x _ ↦ by
    split_ifs with hx <;> simp [hx], ← Finset.filter_val, Finset.filter_mem_eq_inter]
  rfl

theorem prod_ite_mem_eq_a_iff {α : Type*} [DecidableEq α] (E Z : Finset α) :
    (∏ x ∈ E, if x ∈ Z then S7.a else S7.one) = S7.a ↔ (E ∩ Z).card = 1 := by
  change (E.val.map fun x ↦ if x ∈ Z then S7.a else S7.one).prod = S7.a ↔ (E ∩ Z).card = 1
  rw [multiset_map_prod_eq_a_iff (fun x _ ↦ by split_ifs <;> simp), count_map_ite_mem]

theorem prod_ite_mem_eq_infty_iff {α : Type*} [DecidableEq α] (E Z : Finset α) :
    (∏ x ∈ E, if x ∈ Z then S7.a else S7.one) = S7.infty ↔ 2 ≤ (E ∩ Z).card := by
  change (E.val.map fun x ↦ if x ∈ Z then S7.a else S7.one).prod = S7.infty ↔ 2 ≤ (E ∩ Z).card
  rw [multiset_map_prod_eq_infty_iff (fun x _ ↦ by split_ifs <;> simp), count_map_ite_mem]

/-! ### Word and Term Evaluation in `S7` -/

/-- Evaluating a `FreeSemigroup` word in `S7` equals the multiset product of its letter values. -/
theorem lift_eq_multiset_prod {α : Type*} (w : FreeSemigroup α) (v : α → S7) :
    FreeSemigroup.lift v w = (Multiset.ofList (w.toList.map v)).prod := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => simp
  | ih2 x y hx hy =>
    rw [map_mul, hx, hy, FreeSemigroup.toList_mul, List.map_append, Multiset.prod_coe,
      Multiset.prod_coe, Multiset.prod_coe, List.prod_append]

theorem lift_eq_one_iff {α : Type*} (w : FreeSemigroup α) (v : α → S7) :
    FreeSemigroup.lift v w = S7.one ↔ ∀ x ∈ w.toList, v x = S7.one := by
  rw [lift_eq_multiset_prod, multiset_prod_eq_one_iff_forall]; simp

theorem lift_eq_a_iff {α : Type*} (w : FreeSemigroup α) (v : α → S7) :
    FreeSemigroup.lift v w = S7.a ↔
      (∀ x ∈ w.toList, v x ≠ S7.infty) ∧ (w.toList.map v).count S7.a = 1 := by
  rw [lift_eq_multiset_prod, multiset_prod_eq_a_iff, Multiset.mem_coe, Multiset.coe_count]
  simp only [List.mem_map, not_exists, not_and]

theorem lift_eq_infty_iff {α : Type*} (w : FreeSemigroup α) (v : α → S7) :
    FreeSemigroup.lift v w = S7.infty ↔
      (∃ x ∈ w.toList, v x = S7.infty) ∨ 2 ≤ (w.toList.map v).count S7.a := by
  rw [lift_eq_multiset_prod, multiset_prod_eq_infty_iff, Multiset.mem_coe, Multiset.coe_count,
    List.mem_map]

/-- If `w` contains a letter assigned `S7.infty`, then `FreeSemigroup.lift v w = S7.infty`. -/
theorem lift_eq_infty_of_mem_eq_infty {α : Type*} {w : FreeSemigroup α} {v : α → S7} {x : α}
    (hx : x ∈ w.toList) (hvx : v x = S7.infty) : FreeSemigroup.lift v w = S7.infty :=
  (lift_eq_infty_iff w v).mpr (Or.inl ⟨x, hx, hvx⟩)

/-- If at least two letter occurrences in `w` are assigned `S7.a`, then
`FreeSemigroup.lift v w = S7.infty`. -/
theorem lift_eq_infty_of_two_le_count_a {α : Type*} {w : FreeSemigroup α} {v : α → S7}
    (h : 2 ≤ (w.toList.map v).count S7.a) : FreeSemigroup.lift v w = S7.infty :=
  (lift_eq_infty_iff w v).mpr (Or.inr h)

/-- If a letter `x` occurs at least twice in `w` and `v x = S7.a`, then
`FreeSemigroup.lift v w = S7.infty`. -/
theorem lift_eq_infty_of_two_le_count {α : Type*} [DecidableEq α] {w : FreeSemigroup α}
    {v : α → S7} {x : α} (hcnt : 2 ≤ w.toList.count x) (hvx : v x = S7.a) :
    FreeSemigroup.lift v w = S7.infty := by
  refine lift_eq_infty_of_two_le_count_a (le_trans hcnt ?_)
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
  exact List.countP_mono_left fun y _ hy ↦ by simp [of_decide_eq_true hy, hvx]

/-- Evaluation of a linear (`Nodup`) word in `S7` equals the product over its support `w.vars`. -/
theorem lift_eq_finset_prod_of_nodup {α : Type*} [DecidableEq α] {w : FreeSemigroup α}
    (hw : w.toList.Nodup) (v : α → S7) : FreeSemigroup.lift v w = ∏ x ∈ w.vars, v x := by
  rw [lift_eq_multiset_prod, Finset.prod_eq_multiset_prod, FreeSemigroup.vars_def,
    List.toFinset_val, hw.dedup, Multiset.map_coe]

/-- Two words with the same letter multiplicities evaluate identically in `S7`. -/
theorem lift_eq_of_perm {α : Type*} {w₁ w₂ : FreeSemigroup α} (h : w₁.toList.Perm w₂.toList)
    (v : α → S7) : FreeSemigroup.lift v w₁ = FreeSemigroup.lift v w₂ := by
  rw [lift_eq_multiset_prod, lift_eq_multiset_prod, Multiset.coe_eq_coe.mpr (h.map v)]

private theorem finsetSum_const {ι R : Type*} [AddIdempSemiring R] {s : Finset ι}
    (hs : s.Nonempty) (c : R) : finsetSum s hs (fun _ ↦ c) = c :=
  natLE_antisymm ((finsetSum_natLE_iff hs (fun _ ↦ c)).mpr fun _ _ ↦ natLE_refl c)
    (natLE_finsetSum hs (fun _ ↦ c) hs.choose_spec)

/-- A term evaluates to `S7.one` under `v : α → S7` iff every variable appearing in it maps to
`S7.one`. -/
theorem realize_eq_one_iff_forall_eq_one {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (v : α → S7) :
    t.realize v = S7.one ↔ ∀ x ∈ t.varFinset, v x = S7.one := by
  induction t using term_ind with
  | var x => simp
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [realize_addTerm, varFinset_addTerm, Finset.mem_union, add_eq_one_iff, ih₁, ih₂]
    exact ⟨fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x),
      fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [realize_mulTerm, varFinset_mulTerm, Finset.mem_union, mul_eq_one_iff, ih₁, ih₂]
    exact ⟨fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x),
      fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩⟩

/-- A term evaluates to `S7.one` under `v : α → S7` iff every word in `t.wordSupport` evaluates to
`S7.one`. -/
theorem realize_eq_one_iff_forall_wordSupport {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (v : α → S7) :
    t.realize v = S7.one ↔ ∀ w ∈ t.wordSupport, FreeSemigroup.lift v w = S7.one := by
  rw [realize_eq_one_iff_forall_eq_one, Term.varFinset_eq_biUnion_vars]
  simp only [Finset.mem_biUnion, FreeSemigroup.mem_vars, lift_eq_one_iff]
  exact ⟨fun h w hw x hx ↦ h x ⟨w, hw, hx⟩, fun h x ⟨w, hw, hx⟩ ↦ h w hw x hx⟩

/-- A term evaluates to `S7.a` under `v : α → S7` iff every word in `t.wordSupport` evaluates to
`S7.a`. -/
theorem realize_eq_a_iff {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α)
    (v : α → S7) :
    t.realize v = S7.a ↔ ∀ w ∈ t.wordSupport, FreeSemigroup.lift v w = S7.a := by
  rw [realize_eq_finsetSum_wordSupport]
  refine ⟨fun h w hw ↦ natLE_a_iff.mp (h ▸ natLE_finsetSum t.wordSupport_nonempty _ hw), ?_⟩
  intro h
  rw [finsetSum_congr t.wordSupport_nonempty t.wordSupport_nonempty rfl h]
  exact finsetSum_const t.wordSupport_nonempty S7.a

/-- If every word in `t.wordSupport` evaluates to `S7.a` under `v`, then `t.realize v = S7.a`. -/
theorem realize_eq_a_of_all_a {α : Type*} [DecidableEq α] {t : addIdempSemiring.Term α}
    {v : α → S7} (h : ∀ w ∈ t.wordSupport, FreeSemigroup.lift v w = S7.a) :
    t.realize v = S7.a := (realize_eq_a_iff t v).mpr h

/-- If any variable of `t` is assigned `S7.infty`, then `t.realize v = S7.infty`. -/
theorem realize_eq_infty_of_exists_eq_infty {α : Type*} [DecidableEq α]
    {t : addIdempSemiring.Term α} {v : α → S7} (h : ∃ x ∈ t.varFinset, v x = S7.infty) :
    t.realize v = S7.infty := by
  induction t using term_ind with
  | var x =>
    rcases h with ⟨y, hy, hvy⟩; simp only [Term.varFinset, Finset.mem_singleton] at hy
    simpa [hy] using hvy
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [varFinset_addTerm, Finset.mem_union] at h
    rcases h with ⟨x, hx | hx, hvx⟩
    · rw [realize_addTerm, ih₁ ⟨x, hx, hvx⟩, infty_add]
    · rw [realize_addTerm, ih₂ ⟨x, hx, hvx⟩, add_infty]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [varFinset_mulTerm, Finset.mem_union] at h
    rcases h with ⟨x, hx | hx, hvx⟩
    · rw [realize_mulTerm, ih₁ ⟨x, hx, hvx⟩, infty_mul]
    · rw [realize_mulTerm, ih₂ ⟨x, hx, hvx⟩, mul_infty]

/-- If any word in `t.wordSupport` evaluates to `S7.infty`, then `t.realize v = S7.infty`. -/
theorem realize_eq_infty_of_exists_wordSupport_eq_infty {α : Type*} [DecidableEq α]
    {t : addIdempSemiring.Term α} {v : α → S7}
    (h : ∃ w ∈ t.wordSupport, FreeSemigroup.lift v w = S7.infty) :
    t.realize v = S7.infty := by
  rcases h with ⟨w, hw, hlift⟩
  exact infty_natLE_iff.mp (by
    rw [realize_eq_finsetSum_wordSupport, ← hlift]
    exact natLE_finsetSum t.wordSupport_nonempty _ hw)

/-- If some word in `t.wordSupport` has at least two occurrences mapped to `S7.a`, then
`t.realize v = S7.infty`. -/
theorem realize_eq_infty_of_exists_two_a {α : Type*} [DecidableEq α]
    {t : addIdempSemiring.Term α} {v : α → S7}
    (h : ∃ w ∈ t.wordSupport, 2 ≤ (w.toList.map v).count S7.a) :
    t.realize v = S7.infty :=
  let ⟨w, hw, hcnt⟩ := h
  realize_eq_infty_of_exists_wordSupport_eq_infty ⟨w, hw, lift_eq_infty_of_two_le_count_a hcnt⟩

/-- If some word in `t.wordSupport` repeats a variable `x` with `v x = S7.a`, then
`t.realize v = S7.infty`. -/
theorem realize_eq_infty_of_exists_two_var {α : Type*} [DecidableEq α]
    {t : addIdempSemiring.Term α} {v : α → S7}
    (h : ∃ w ∈ t.wordSupport, ∃ x : α, 2 ≤ w.toList.count x ∧ v x = S7.a) :
    t.realize v = S7.infty :=
  let ⟨w, hw, _, hcnt, hvx⟩ := h
  realize_eq_infty_of_exists_wordSupport_eq_infty ⟨w, hw, lift_eq_infty_of_two_le_count hcnt hvx⟩

/-- If two words in `t.wordSupport` evaluate to distinct values in `S7`, then
`t.realize v = S7.infty`. -/
theorem realize_eq_infty_of_ne {α : Type*} [DecidableEq α] {t : addIdempSemiring.Term α}
    {v : α → S7} {u w : FreeSemigroup α} (hu : u ∈ t.wordSupport) (hw : w ∈ t.wordSupport)
    (hne : FreeSemigroup.lift v u ≠ FreeSemigroup.lift v w) :
    t.realize v = S7.infty := by
  cases hval : t.realize v with
  | one =>
    exact (hne (((realize_eq_one_iff_forall_wordSupport t v).mp hval u hu).trans
      ((realize_eq_one_iff_forall_wordSupport t v).mp hval w hw).symm)).elim
  | a =>
    exact (hne (((realize_eq_a_iff t v).mp hval u hu).trans
      ((realize_eq_a_iff t v).mp hval w hw).symm)).elim
  | infty => rfl

/-- If `S7` satisfies the absorption inequality `f ⪯ g`, then every variable of `f` appears in
`g`. -/
theorem varFinset_subset_of_forall_natLE {α : Type*} [DecidableEq α]
    {f g : addIdempSemiring.Term α} (h : ∀ v : α → S7, natLE (f.realize v) (g.realize v)) :
    f.varFinset ⊆ g.varFinset := by
  intro x hx; by_contra hnx
  let v : α → S7 := fun y ↦ if y = x then S7.infty else S7.one
  have hf : f.realize v = S7.infty := realize_eq_infty_of_exists_eq_infty ⟨x, hx, by simp [v]⟩
  have hg : g.realize v = S7.one :=
    (realize_eq_one_iff_forall_eq_one g v).mpr fun y hy ↦ by
      have hyx : y ≠ x := fun hEq ↦ hnx (hEq ▸ hy); simp [v, hyx]
  have hle := h v; rw [hf, hg] at hle; simp at hle

/-- **Variable-content equality for `S7`**: any identity satisfied by `S7` has the exact same
variable set on both sides. -/
theorem varFinset_eq_of_satisfiesEquation {α : Type*} [DecidableEq α]
    {f g : addIdempSemiring.Term α} (h : SatisfiesEquation S7 f g) :
    f.varFinset = g.varFinset :=
  Finset.Subset.antisymm
    (varFinset_subset_of_forall_natLE fun v ↦ by rw [h v])
    (varFinset_subset_of_forall_natLE fun v ↦ by rw [h v])

end S7

end Papers.arxiv_2610_13980
