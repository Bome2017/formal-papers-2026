module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiao, Miaomiao Ren, "The finite basis
   problem for matrix semirings $\mathbf{M}_n(S_7)$", arXiv:2607.09677,
   https://arxiv.org/abs/2607.09677v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.Matrix
public import PaperLib.Algebra.Semiring.CommWordFlat
public import PaperLib.Algebra.Semiring.MinimalWord
public import PaperLib.Combinatorics.Hypergraph.Girth
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis

/-!
# Core Definitions for Matrix Semirings over $S_7$ (`arXiv:2607.09677`)

This module defines the foundational algebraic structures and objects studied in
Jun Jiao and Miaomiao Ren, *"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"*
(`arXiv:2607.09677`):

- the three-element flat additively idempotent semiring `S7` (`Table 1` of the paper), its Cayley
  tables, `AddIdempSemiring`, `CommSemigroup`, and `IsFlatSemiring` instances, entrywise and
  `finsetSum` characterizations, and an embedding of `S_c(abc)` into a quotient of `S_7^3`
  establishing `variety ScABC ⊆ variety S7`;
- constant matrices `[∞]_n`, `[a]_n`, `[1]_n` in `Matrix (Fin n) (Fin n) S7` (`constMatS7`) and
  the proper subsemiring `MPrime n` (`M'_n(S_7) = M_n(S_7) \ {[1]_n}`);
- the five-element additively idempotent semiring `S5_5158` (`Table 2` of the paper);
- the open finite-basis problem `Problem26052301`;
- linear words `IsLinearWord` and the canonical $3$-uniform hypergraph term `hypergraphTerm`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped AddIdempMatrix Hypergraph

namespace Papers.arxiv_2607_09677

/-! ### The Three-Element Flat AI-Semiring $S_7$ (Table 1) -/

/-- The three-element additively idempotent semiring $S_7 = \{1, a, \infty\}$ from Table 1 of
`arXiv:2607.09677`. -/
inductive S7 : Type
  | one : S7
  | a : S7
  | infty : S7
  deriving DecidableEq, Repr

namespace S7

/-- Equivalence between `S7` and `Fin 3`. -/
def equivFin3 : S7 ≃ Fin 3 where
  toFun
    | .one => 0
    | .a => 1
    | .infty => 2
  invFun
    | ⟨0, _⟩ => .one
    | ⟨1, _⟩ => .a
    | ⟨2, _⟩ => .infty
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype S7 := Fintype.ofEquiv (Fin 3) equivFin3.symm

instance instNonempty : Nonempty S7 := ⟨.one⟩

instance instNontrivial : Nontrivial S7 := ⟨⟨.one, .infty, fun h ↦ S7.noConfusion h⟩⟩

/-- `S7` has cardinality `3`. -/
@[simp] theorem card_eq : Fintype.card S7 = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- Addition on `S7` (Table 1): `1 + 1 = 1`, `a + a = a`, and all other sums equal `∞`. -/
def add : S7 → S7 → S7
  | .one, .one => .one
  | .a, .a => .a
  | _, _ => .infty

/-- Multiplication on `S7` (Table 1): `1` is the multiplicative identity, `a * a = ∞`, and `∞` is
multiplicatively absorbing. -/
def mul : S7 → S7 → S7
  | .one, x => x
  | x, .one => x
  | _, _ => .infty

instance instAdd : Add S7 := ⟨add⟩
instance instMul : Mul S7 := ⟨mul⟩

@[simp] theorem one_add_one : (S7.one + S7.one : S7) = S7.one := rfl
@[simp] theorem a_add_a : (S7.a + S7.a : S7) = S7.a := rfl
@[simp] theorem one_add_a : (S7.one + S7.a : S7) = S7.infty := rfl
@[simp] theorem a_add_one : (S7.a + S7.one : S7) = S7.infty := rfl
@[simp] theorem add_infty (x : S7) : x + S7.infty = S7.infty := by cases x <;> rfl
@[simp] theorem infty_add (x : S7) : S7.infty + x = S7.infty := by cases x <;> rfl

@[simp] theorem one_mul (x : S7) : S7.one * x = x := by cases x <;> rfl
@[simp] theorem mul_one (x : S7) : x * S7.one = x := by cases x <;> rfl
@[simp] theorem a_mul_a : (S7.a * S7.a : S7) = S7.infty := rfl
@[simp] theorem mul_infty (x : S7) : x * S7.infty = S7.infty := by cases x <;> rfl
@[simp] theorem infty_mul (x : S7) : S7.infty * x = S7.infty := by cases x <;> rfl

instance instAddIdempSemiring : AddIdempSemiring S7 where
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_self x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  left_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl
  right_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

instance instCommSemigroup : CommSemigroup S7 where
  mul_comm x y := by cases x <;> cases y <;> rfl

instance instIsFlatSemiring : IsFlatSemiring S7 where
  nontrivial := instNontrivial
  exists_zero := ⟨S7.infty, fun x ↦ ⟨infty_mul x, mul_infty x⟩, fun x y hxy ↦ by
    cases x <;> cases y <;> first | exact (hxy rfl).elim | rfl⟩

/-- `AddIdempSemiring.flatZero S7` equals `S7.infty`. -/
@[simp] theorem flatZero_eq : AddIdempSemiring.flatZero S7 = S7.infty :=
  (AddIdempSemiring.eq_flatZero_of_mul_absorbing infty_mul).symm

/-- Distinct elements of `S7` sum to `S7.infty`. -/
theorem add_eq_infty_of_ne {x y : S7} (hxy : x ≠ y) : x + y = S7.infty := by
  cases x <;> cases y <;> first | exact (hxy rfl).elim | rfl

/-- Left `∞`-cancellation in `S7`. -/
theorem mul_left_cancel_of_ne_infty {x y z : S7} (heq : x * y = x * z)
    (hne : x * y ≠ S7.infty) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Right `∞`-cancellation in `S7`. -/
theorem mul_right_cancel_of_ne_infty {x y z : S7} (heq : x * y = z * y)
    (hne : x * y ≠ S7.infty) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- A sum in `S7` equals `1` if and only if both summands equal `1`. -/
@[simp] theorem add_eq_one_iff {x y : S7} :
    x + y = S7.one ↔ x = S7.one ∧ y = S7.one := by
  cases x <;> cases y <;> decide

/-- A sum in `S7` equals `a` if and only if both summands equal `a`. -/
@[simp] theorem add_eq_a_iff {x y : S7} :
    x + y = S7.a ↔ x = S7.a ∧ y = S7.a := by
  cases x <;> cases y <;> decide

/-- A product in `S7` equals `1` if and only if both factors equal `1`. -/
@[simp] theorem mul_eq_one_iff {x y : S7} :
    x * y = S7.one ↔ x = S7.one ∧ y = S7.one := by
  cases x <;> cases y <;> decide

/-- A product in `S7` equals `a` if and only if `{x, y} = {a, 1}`. -/
@[simp] theorem mul_eq_a_iff {x y : S7} :
    x * y = S7.a ↔ (x = S7.one ∧ y = S7.a) ∨ (x = S7.a ∧ y = S7.one) := by
  cases x <;> cases y <;> decide

/-- A product in `S7` is not `∞` iff both factors are not `∞` and not both equal to `a`. -/
theorem mul_ne_infty_iff {x y : S7} :
    x * y ≠ S7.infty ↔
      (x = S7.one ∧ y = S7.one) ∨ (x = S7.one ∧ y = S7.a) ∨ (x = S7.a ∧ y = S7.one) := by
  cases x <;> cases y <;> decide

/-- A nonempty finite sum in `S7` equals `1` iff every summand equals `1`. -/
theorem finsetSum_eq_one_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → S7} :
    AddIdempSemiring.finsetSum s hs f = S7.one ↔ ∀ i ∈ s, f i = S7.one := by
  constructor
  · intro hsum i hi
    have hle : AddIdempSemiring.natLE (f i) S7.one :=
      hsum ▸ AddIdempSemiring.natLE_finsetSum hs f hi
    rw [AddIdempSemiring.natLE_iff] at hle
    exact (add_eq_one_iff.mp hle).1
  · intro hall
    obtain ⟨i₀, hi₀⟩ := id hs
    refine AddIdempSemiring.natLE_antisymm ?_ ?_
    · exact (AddIdempSemiring.finsetSum_natLE_iff hs f).mpr fun i hi ↦ by
        rw [hall i hi]
    · rw [← hall i₀ hi₀]
      exact AddIdempSemiring.natLE_finsetSum hs f hi₀

/-- A nonempty finite sum in `S7` equals `a` iff every summand equals `a`. -/
theorem finsetSum_eq_a_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → S7} :
    AddIdempSemiring.finsetSum s hs f = S7.a ↔ ∀ i ∈ s, f i = S7.a := by
  constructor
  · intro hsum i hi
    have hle : AddIdempSemiring.natLE (f i) S7.a :=
      hsum ▸ AddIdempSemiring.natLE_finsetSum hs f hi
    rw [AddIdempSemiring.natLE_iff] at hle
    exact (add_eq_a_iff.mp hle).1
  · intro hall
    obtain ⟨i₀, hi₀⟩ := id hs
    refine AddIdempSemiring.natLE_antisymm ?_ ?_
    · exact (AddIdempSemiring.finsetSum_natLE_iff hs f).mpr fun i hi ↦ by
        rw [hall i hi]
    · rw [← hall i₀ hi₀]
      exact AddIdempSemiring.natLE_finsetSum hs f hi₀

/-- A nonempty finite sum in `S7` is not `∞` iff either every summand is `1` or every summand is
`a`. -/
theorem finsetSum_ne_infty_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → S7} :
    AddIdempSemiring.finsetSum s hs f ≠ S7.infty ↔
      (∀ i ∈ s, f i = S7.one) ∨ (∀ i ∈ s, f i = S7.a) := by
  cases h : AddIdempSemiring.finsetSum s hs f with
  | infty =>
    simp only [ne_eq, not_true_eq_false, false_iff, not_or]
    exact ⟨fun hall ↦ S7.noConfusion ((finsetSum_eq_one_iff hs).mpr hall ▸ h),
           fun hall ↦ S7.noConfusion ((finsetSum_eq_a_iff hs).mpr hall ▸ h)⟩
  | one =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    exact Or.inl ((finsetSum_eq_one_iff hs).mp h)
  | a =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    exact Or.inr ((finsetSum_eq_a_iff hs).mp h)

end S7

/-! ### Embedding of $S_c(abc)$ into a Quotient of $S_7^3$ -/

section ScABCEmbedding

/-- Three-fold direct product carrier $S_7^3$ with componentwise operations. -/
@[ext]
structure S7Triple : Type where
  /-- First coordinate in `S7`. -/
  c0 : S7
  /-- Second coordinate in `S7`. -/
  c1 : S7
  /-- Third coordinate in `S7`. -/
  c2 : S7
  deriving DecidableEq, Repr

instance instAddS7Triple : Add S7Triple where
  add _u _v := ⟨_u.c0 + _v.c0, _u.c1 + _v.c1, _u.c2 + _v.c2⟩

instance instMulS7Triple : Mul S7Triple where
  mul _u _v := ⟨_u.c0 * _v.c0, _u.c1 * _v.c1, _u.c2 * _v.c2⟩

instance instAddIdempSemiringS7Triple : AddIdempSemiring S7Triple where
  add_assoc _ _ _ := S7Triple.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := S7Triple.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  add_self _ := S7Triple.ext (AddIdempSemiring.add_self _) (AddIdempSemiring.add_self _)
    (AddIdempSemiring.add_self _)
  mul_assoc _ _ _ := S7Triple.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  left_distrib _ _ _ := S7Triple.ext (left_distrib _ _ _) (left_distrib _ _ _)
    (left_distrib _ _ _)
  right_distrib _ _ _ := S7Triple.ext (right_distrib _ _ _) (right_distrib _ _ _)
    (right_distrib _ _ _)

/-- The absorbing ideal filter `J = {v : S7Triple | v.c0 = ∞ ∨ v.c1 = ∞ ∨ v.c2 = ∞}`. -/
def s7TripleInftyIdeal : Set S7Triple :=
  {v | v.c0 = S7.infty ∨ v.c1 = S7.infty ∨ v.c2 = S7.infty}

/-- `s7TripleInftyIdeal` is an `AddIdempSemiring.IsIdealFilter` on `S7Triple`. -/
theorem isIdealFilter_s7TripleInftyIdeal :
    AddIdempSemiring.IsIdealFilter s7TripleInftyIdeal where
  nonempty := ⟨⟨S7.infty, S7.infty, S7.infty⟩, Or.inl rfl⟩
  mul_mem_left _u _ hb := by
    rcases hb with h | h | h
    · exact Or.inl (by change _u.c0 * _ = _; rw [h, S7.mul_infty])
    · exact Or.inr (Or.inl (by change _u.c1 * _ = _; rw [h, S7.mul_infty]))
    · exact Or.inr (Or.inr (by change _u.c2 * _ = _; rw [h, S7.mul_infty]))
  mul_mem_right _ ha _v := by
    rcases ha with h | h | h
    · exact Or.inl (by change _ * _v.c0 = _; rw [h, S7.infty_mul])
    · exact Or.inr (Or.inl (by change _ * _v.c1 = _; rw [h, S7.infty_mul]))
    · exact Or.inr (Or.inr (by change _ * _v.c2 = _; rw [h, S7.infty_mul]))
  add_mem_right _ ha _v := by
    rcases ha with h | h | h
    · exact Or.inl (by change _ + _v.c0 = _; rw [h, S7.infty_add])
    · exact Or.inr (Or.inl (by change _ + _v.c1 = _; rw [h, S7.infty_add]))
    · exact Or.inr (Or.inr (by change _ + _v.c2 = _; rw [h, S7.infty_add]))

/-- Quotient algebra `S7Triple / s7TripleInftyIdeal`. -/
abbrev S7TripleQuot : Type :=
  AddIdempSemiring.IdealQuotient isIdealFilter_s7TripleInftyIdeal

/-- Canonical `AddIdempSemiring` instance on `S7TripleQuot`. -/
noncomputable instance instAddIdempSemiringS7TripleQuot : AddIdempSemiring S7TripleQuot :=
  AddIdempSemiring.instAddIdempSemiringIdealQuotient isIdealFilter_s7TripleInftyIdeal

noncomputable instance instCompatibleS7TripleQuot :
    AddIdempSemiring.CompatibleAddIdempSemiring S7TripleQuot :=
  AddIdempSemiring.compatible_addIdempSemiringOfCongruence
    (AddIdempSemiring.idealCongruence isIdealFilter_s7TripleInftyIdeal)

/-- Raw lift `S_c(abc) → S7Triple` sending `0` to `(∞, ∞, ∞)` and each nonempty subset
`s ⊆ Fin 3` to the indicator triple taking value `a` on `s` and `1` off `s`. -/
noncomputable def scABCToS7TripleRaw (x : AddIdempSemiring.ScABC) : S7Triple :=
  match AddIdempSemiring.scABCEquivOption x with
  | none => ⟨S7.infty, S7.infty, S7.infty⟩
  | some p =>
    ⟨if (0 : Fin 3) ∈ p.1 then S7.a else S7.one,
     if (1 : Fin 3) ∈ p.1 then S7.a else S7.one,
     if (2 : Fin 3) ∈ p.1 then S7.a else S7.one⟩

private lemma scABCToS7TripleRaw_zero :
    scABCToS7TripleRaw (0 : AddIdempSemiring.ScABC) = ⟨S7.infty, S7.infty, S7.infty⟩ := by
  simp [scABCToS7TripleRaw]

private lemma scABCToS7TripleRaw_ofFinset (s : Finset (Fin 3)) (hs : s.Nonempty) :
    scABCToS7TripleRaw (AddIdempSemiring.ScABC.ofFinset s hs) =
      ⟨if (0 : Fin 3) ∈ s then S7.a else S7.one,
       if (1 : Fin 3) ∈ s then S7.a else S7.one,
       if (2 : Fin 3) ∈ s then S7.a else S7.one⟩ := by
  simp [scABCToS7TripleRaw]

private lemma scABCToS7TripleRaw_notMem_ideal (s : Finset (Fin 3)) (hs : s.Nonempty) :
    scABCToS7TripleRaw (AddIdempSemiring.ScABC.ofFinset s hs) ∉ s7TripleInftyIdeal := by
  rw [scABCToS7TripleRaw_ofFinset]
  change ¬ ((if (0 : Fin 3) ∈ s then S7.a else S7.one) = S7.infty ∨
    (if (1 : Fin 3) ∈ s then S7.a else S7.one) = S7.infty ∨
    (if (2 : Fin 3) ∈ s then S7.a else S7.one) = S7.infty)
  push Not
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> decide

/-- Map `S_c(abc) → S7TripleQuot` induced by `scABCToS7TripleRaw`. -/
noncomputable def scABCToS7TripleQuotFun (x : AddIdempSemiring.ScABC) : S7TripleQuot :=
  (AddIdempSemiring.idealCongruence isIdealFilter_s7TripleInftyIdeal).quotMk
    (scABCToS7TripleRaw x)

/-- `scABCToS7TripleQuotFun` is injective. -/
theorem scABCToS7TripleQuotFun_injective : Function.Injective scABCToS7TripleQuotFun := by
  intro x y hxy
  rw [scABCToS7TripleQuotFun, scABCToS7TripleQuotFun,
    AddIdempSemiring.idealQuotMk_eq_iff isIdealFilter_s7TripleInftyIdeal] at hxy
  rcases AddIdempSemiring.ScABC.eq_zero_or_exists_ofFinset x with rfl | ⟨s, hs, rfl⟩ <;>
    rcases AddIdempSemiring.ScABC.eq_zero_or_exists_ofFinset y with rfl | ⟨t, ht, rfl⟩
  · rfl
  · exfalso
    rcases hxy with h | ⟨_, hmem⟩
    · rw [scABCToS7TripleRaw_zero, scABCToS7TripleRaw_ofFinset] at h
      have h0 := congrArg S7Triple.c0 h
      dsimp only at h0
      split_ifs at h0
    · exact scABCToS7TripleRaw_notMem_ideal t ht hmem
  · exfalso
    rcases hxy with h | ⟨hmem, _⟩
    · rw [scABCToS7TripleRaw_zero, scABCToS7TripleRaw_ofFinset] at h
      have h0 := congrArg S7Triple.c0 h
      dsimp only at h0
      split_ifs at h0
    · exact scABCToS7TripleRaw_notMem_ideal s hs hmem
  · rcases hxy with h | ⟨hmem, _⟩
    · rw [scABCToS7TripleRaw_ofFinset, scABCToS7TripleRaw_ofFinset] at h
      have h0 := congrArg S7Triple.c0 h
      have h1 := congrArg S7Triple.c1 h
      have h2 := congrArg S7Triple.c2 h
      dsimp only at h0 h1 h2
      have hst : s = t := by
        ext i
        fin_cases i
        · split_ifs at h0 <;> simp_all
        · split_ifs at h1 <;> simp_all
        · split_ifs at h2 <;> simp_all
      subst hst; rfl
    · exact (scABCToS7TripleRaw_notMem_ideal s hs hmem).elim

/-- `scABCToS7TripleQuotFun` preserves addition. -/
theorem scABCToS7TripleQuotFun_add (x y : AddIdempSemiring.ScABC) :
    scABCToS7TripleQuotFun (x + y) = scABCToS7TripleQuotFun x + scABCToS7TripleQuotFun y := by
  by_cases hxy : x = y
  · subst hxy
    rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
  · rw [AddIdempSemiring.ScABC.add_eq_zero_of_ne hxy]
    change (AddIdempSemiring.idealCongruence isIdealFilter_s7TripleInftyIdeal).quotMk
        (scABCToS7TripleRaw 0) =
      (AddIdempSemiring.idealCongruence isIdealFilter_s7TripleInftyIdeal).quotMk
        (scABCToS7TripleRaw x + scABCToS7TripleRaw y)
    rw [AddIdempSemiring.idealQuotMk_eq_iff isIdealFilter_s7TripleInftyIdeal]
    right
    refine ⟨by rw [scABCToS7TripleRaw_zero]; exact Or.inl rfl, ?_⟩
    rcases AddIdempSemiring.ScABC.eq_zero_or_exists_ofFinset x with rfl | ⟨s, hs, rfl⟩
    · rw [scABCToS7TripleRaw_zero]; exact Or.inl rfl
    · rcases AddIdempSemiring.ScABC.eq_zero_or_exists_ofFinset y with rfl | ⟨t, ht, rfl⟩
      · rw [scABCToS7TripleRaw_zero]
        left
        change (scABCToS7TripleRaw (AddIdempSemiring.ScABC.ofFinset s hs)).c0 + S7.infty = S7.infty
        exact S7.add_infty _
      · have hst : s ≠ t := fun h ↦ hxy (by subst h; rfl)
        rw [scABCToS7TripleRaw_ofFinset, scABCToS7TripleRaw_ofFinset]
        have hex : ∃ i : Fin 3, (i ∈ s ↔ i ∉ t) := by
          by_contra hall
          push Not at hall
          apply hst
          ext i
          specialize hall i
          by_cases his : i ∈ s <;> simp_all
        obtain ⟨i, hi⟩ := hex
        fin_cases i
        · left
          change (if (0 : Fin 3) ∈ s then S7.a else S7.one) +
            (if (0 : Fin 3) ∈ t then S7.a else S7.one) = S7.infty
          by_cases h0 : (0 : Fin 3) ∈ s
          · have h0t : (0 : Fin 3) ∉ t := hi.mp h0; simp [h0, h0t]
          · have h0t : (0 : Fin 3) ∈ t := not_not.mp (mt hi.mpr h0); simp [h0, h0t]
        · right; left
          change (if (1 : Fin 3) ∈ s then S7.a else S7.one) +
            (if (1 : Fin 3) ∈ t then S7.a else S7.one) = S7.infty
          by_cases h1 : (1 : Fin 3) ∈ s
          · have h1t : (1 : Fin 3) ∉ t := hi.mp h1; simp [h1, h1t]
          · have h1t : (1 : Fin 3) ∈ t := not_not.mp (mt hi.mpr h1); simp [h1, h1t]
        · right; right
          change (if (2 : Fin 3) ∈ s then S7.a else S7.one) +
            (if (2 : Fin 3) ∈ t then S7.a else S7.one) = S7.infty
          by_cases h2 : (2 : Fin 3) ∈ s
          · have h2t : (2 : Fin 3) ∉ t := hi.mp h2; simp [h2, h2t]
          · have h2t : (2 : Fin 3) ∈ t := not_not.mp (mt hi.mpr h2); simp [h2, h2t]

/-- `scABCToS7TripleQuotFun` preserves multiplication. -/
theorem scABCToS7TripleQuotFun_mul (x y : AddIdempSemiring.ScABC) :
    scABCToS7TripleQuotFun (x * y) = scABCToS7TripleQuotFun x * scABCToS7TripleQuotFun y := by
  change (AddIdempSemiring.idealCongruence isIdealFilter_s7TripleInftyIdeal).quotMk
      (scABCToS7TripleRaw (x * y)) =
    (AddIdempSemiring.idealCongruence isIdealFilter_s7TripleInftyIdeal).quotMk
      (scABCToS7TripleRaw x * scABCToS7TripleRaw y)
  rw [AddIdempSemiring.idealQuotMk_eq_iff isIdealFilter_s7TripleInftyIdeal]
  rcases AddIdempSemiring.ScABC.eq_zero_or_exists_ofFinset x with rfl | ⟨s, hs, rfl⟩
  · right
    rw [zero_mul, scABCToS7TripleRaw_zero]
    refine ⟨Or.inl rfl, Or.inl ?_⟩
    change S7.infty * (scABCToS7TripleRaw y).c0 = S7.infty
    exact S7.infty_mul _
  · rcases AddIdempSemiring.ScABC.eq_zero_or_exists_ofFinset y with rfl | ⟨t, ht, rfl⟩
    · right
      rw [mul_zero, scABCToS7TripleRaw_zero]
      refine ⟨Or.inl rfl, Or.inl ?_⟩
      change (scABCToS7TripleRaw (AddIdempSemiring.ScABC.ofFinset s hs)).c0 * S7.infty = S7.infty
      exact S7.mul_infty _
    · rw [AddIdempSemiring.ScABC.ofFinset_mul_ofFinset]
      by_cases hdisj : Disjoint s t
      · left
        simp only [hdisj, ↓reduceIte, scABCToS7TripleRaw_ofFinset, Finset.mem_union]
        have hd := Finset.disjoint_left.mp hdisj
        ext
        · change (if (0 : Fin 3) ∈ s ∨ (0 : Fin 3) ∈ t then S7.a else S7.one) =
            (if (0 : Fin 3) ∈ s then S7.a else S7.one) *
              (if (0 : Fin 3) ∈ t then S7.a else S7.one)
          by_cases h0s : (0 : Fin 3) ∈ s <;> by_cases h0t : (0 : Fin 3) ∈ t
          · exact (hd h0s h0t).elim
          · simp [h0s, h0t]
          · simp [h0s, h0t]
          · simp [h0s, h0t]
        · change (if (1 : Fin 3) ∈ s ∨ (1 : Fin 3) ∈ t then S7.a else S7.one) =
            (if (1 : Fin 3) ∈ s then S7.a else S7.one) *
              (if (1 : Fin 3) ∈ t then S7.a else S7.one)
          by_cases h1s : (1 : Fin 3) ∈ s <;> by_cases h1t : (1 : Fin 3) ∈ t
          · exact (hd h1s h1t).elim
          · simp [h1s, h1t]
          · simp [h1s, h1t]
          · simp [h1s, h1t]
        · change (if (2 : Fin 3) ∈ s ∨ (2 : Fin 3) ∈ t then S7.a else S7.one) =
            (if (2 : Fin 3) ∈ s then S7.a else S7.one) *
              (if (2 : Fin 3) ∈ t then S7.a else S7.one)
          by_cases h2s : (2 : Fin 3) ∈ s <;> by_cases h2t : (2 : Fin 3) ∈ t
          · exact (hd h2s h2t).elim
          · simp [h2s, h2t]
          · simp [h2s, h2t]
          · simp [h2s, h2t]
      · right
        simp only [hdisj, ↓reduceIte, scABCToS7TripleRaw_zero, scABCToS7TripleRaw_ofFinset]
        refine ⟨Or.inl rfl, ?_⟩
        obtain ⟨i, his, hit⟩ := Finset.not_disjoint_iff.mp hdisj
        fin_cases i
        · left
          have h0s : (0 : Fin 3) ∈ s := his
          have h0t : (0 : Fin 3) ∈ t := hit
          change (if (0 : Fin 3) ∈ s then S7.a else S7.one) *
            (if (0 : Fin 3) ∈ t then S7.a else S7.one) = S7.infty
          simp [h0s, h0t]
        · right; left
          have h1s : (1 : Fin 3) ∈ s := his
          have h1t : (1 : Fin 3) ∈ t := hit
          change (if (1 : Fin 3) ∈ s then S7.a else S7.one) *
            (if (1 : Fin 3) ∈ t then S7.a else S7.one) = S7.infty
          simp [h1s, h1t]
        · right; right
          have h2s : (2 : Fin 3) ∈ s := his
          have h2t : (2 : Fin 3) ∈ t := hit
          change (if (2 : Fin 3) ∈ s then S7.a else S7.one) *
            (if (2 : Fin 3) ∈ t then S7.a else S7.one) = S7.infty
          simp [h2s, h2t]

private lemma realize_term_s7Triple {α : Type*} (t : addIdempSemiring.Term α)
    (v : α → S7Triple) :
    t.realize v =
      ⟨t.realize (fun i ↦ (v i).c0),
       t.realize (fun i ↦ (v i).c1),
       t.realize (fun i ↦ (v i).c2)⟩ := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm,
      AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm, ih₁, ih₂]
    rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm,
      AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm, ih₁, ih₂]
    rfl

private lemma realize_term_scABCToS7TripleQuotFun {α : Type*} (t : addIdempSemiring.Term α)
    (v : α → AddIdempSemiring.ScABC) :
    scABCToS7TripleQuotFun (t.realize v) = t.realize (fun i ↦ scABCToS7TripleQuotFun (v i)) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm,
      scABCToS7TripleQuotFun_add, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm,
      scABCToS7TripleQuotFun_mul, ih₁, ih₂]

/-- The variety generated by `S_c(abc)` is contained in the variety generated by `S_7`. -/
theorem variety_scABC_subset_S7 :
    AddIdempSemiring.variety AddIdempSemiring.ScABC ⊆ AddIdempSemiring.variety S7 := by
  intro A hA
  rw [AddIdempSemiring.mem_variety_iff] at hA ⊢
  intro eq heq
  apply hA eq
  have htriple : SatisfiesEquation S7Triple eq.2.1 eq.2.2 := by
    rw [satisfiesEquation_iff] at heq ⊢
    intro v
    rw [realize_term_s7Triple, realize_term_s7Triple]
    exact S7Triple.ext (heq (fun i ↦ (v i).c0)) (heq (fun i ↦ (v i).c1))
      (heq (fun i ↦ (v i).c2))
  have hquot : SatisfiesEquation S7TripleQuot eq.2.1 eq.2.2 := by
    rw [satisfiesEquation_iff] at htriple ⊢
    intro v
    let c := AddIdempSemiring.idealCongruence isIdealFilter_s7TripleInftyIdeal
    choose σ hσ using fun i ↦ c.quotMk_surjective (v i)
    have hv : c.quotMk ∘ σ = v := funext hσ
    rw [← hv, c.realize_term_quotMk, c.realize_term_quotMk]
    exact congrArg c.quotMk (htriple σ)
  rw [satisfiesEquation_iff] at hquot ⊢
  intro v
  apply scABCToS7TripleQuotFun_injective
  rw [realize_term_scABCToS7TripleQuotFun, realize_term_scABCToS7TripleQuotFun]
  exact hquot (fun i ↦ scABCToS7TripleQuotFun (v i))

end ScABCEmbedding

/-! ### Constant Matrices in $\mathbf{M}_n(S_7)$ and the Subsemiring $\mathbf{M}'_n(S_7)$ -/

section MatrixS7Defs

/-- Constant $n \times n$ matrix over `S7` with every entry equal to `c`. -/
def constMatS7 (n : ℕ) (c : S7) : Matrix (Fin n) (Fin n) S7 :=
  Matrix.constMat (Fin n) c

/-- Definitional equality for `constMatS7`. -/
theorem constMatS7_def (n : ℕ) (c : S7) : constMatS7 n c = Matrix.constMat (Fin n) c := rfl

/-- Entry `(i, j)` of `constMatS7 n c`. -/
@[simp] theorem constMatS7_apply (n : ℕ) (c : S7) (i j : Fin n) :
    constMatS7 n c i j = c := rfl

/-- Constant $n \times n$ matrix $[\infty]_n$ over `S7`. -/
abbrev inftyMat (n : ℕ) : Matrix (Fin n) (Fin n) S7 := constMatS7 n S7.infty

/-- Constant $n \times n$ matrix $[a]_n$ over `S7`. -/
abbrev aMat (n : ℕ) : Matrix (Fin n) (Fin n) S7 := constMatS7 n S7.a

/-- Constant $n \times n$ matrix $[1]_n$ over `S7`. -/
abbrev oneMat (n : ℕ) : Matrix (Fin n) (Fin n) S7 := constMatS7 n S7.one

/-- `constMatS7 n` is injective for nonzero `n`. -/
theorem constMatS7_injective (n : ℕ) [NeZero n] : Function.Injective (constMatS7 n) :=
  Matrix.constMat_injective (Fin n)

/-- If `A + B = [1]_n` in `M_n(S_7)`, then `A = [1]_n` and `B = [1]_n`. -/
theorem add_eq_oneMat_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) S7} :
    A + B = oneMat n ↔ A = oneMat n ∧ B = oneMat n := by
  rw [← Matrix.ext_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [Matrix.add_apply, constMatS7_apply, S7.add_eq_one_iff, forall_and]

/-- If `A * B = [1]_n` in `M_n(S_7)` (`n ≠ 0`), then `A = [1]_n` and `B = [1]_n`. -/
theorem mul_eq_oneMat_iff {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) S7} :
    A * B = oneMat n ↔ A = oneMat n ∧ B = oneMat n := by
  rw [← Matrix.ext_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [AddIdempSemiring.matrix_mul_apply, constMatS7_apply,
    S7.finsetSum_eq_one_iff Finset.univ_nonempty, Finset.mem_univ, forall_true_left,
    S7.mul_eq_one_iff, forall_and]
  constructor
  · intro ⟨hA, hB⟩
    exact ⟨fun i j ↦ hA i i j, fun i j ↦ hB i j i⟩
  · intro ⟨hA, hB⟩
    exact ⟨fun i _ k ↦ hA i k, fun _ j k ↦ hB k j⟩

/-- The subsemiring $\mathbf{M}'_n(S_7) = \mathbf{M}_n(S_7) \setminus \{[1]_n\}$ (`n ≠ 0`). -/
def mPrimeSubstructure (n : ℕ) [NeZero n] :
    addIdempSemiring.Substructure (Matrix (Fin n) (Fin n) S7) where
  carrier := {A | A ≠ oneMat n}
  fun_mem {m} f xs hxs := by
    cases f with
    | add =>
      intro h
      exact hxs 0 ((add_eq_oneMat_iff.mp h).1)
    | mul =>
      intro h
      exact hxs 0 ((mul_eq_oneMat_iff.mp h).1)

/-- Carrier type $\mathbf{M}'_n(S_7)$ as a subtype of `Matrix (Fin n) (Fin n) S7`. -/
abbrev MPrime (n : ℕ) [NeZero n] : Type := mPrimeSubstructure n

/-- Membership characterization for `mPrimeSubstructure n`. -/
@[simp] theorem mem_mPrimeSubstructure_iff {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) S7} :
    A ∈ mPrimeSubstructure n ↔ A ≠ oneMat n := Iff.rfl

end MatrixS7Defs

/-! ### The Five-Element AI-Semiring $S_{(5,5158)}$ (Table 2) -/

/-- The five-element additively idempotent semiring $S_{(5,5158)}$ from Table 2 of
`arXiv:2607.09677`, on carrier `{1, 2, 3, 4, 5}`. -/
inductive S5_5158 : Type
  | e1 : S5_5158
  | e2 : S5_5158
  | e3 : S5_5158
  | e4 : S5_5158
  | e5 : S5_5158
  deriving DecidableEq, Repr

namespace S5_5158

/-- Equivalence between `S5_5158` and `Fin 5`. -/
def equivFin5 : S5_5158 ≃ Fin 5 where
  toFun
    | .e1 => 0
    | .e2 => 1
    | .e3 => 2
    | .e4 => 3
    | .e5 => 4
  invFun
    | ⟨0, _⟩ => .e1
    | ⟨1, _⟩ => .e2
    | ⟨2, _⟩ => .e3
    | ⟨3, _⟩ => .e4
    | ⟨4, _⟩ => .e5
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype S5_5158 := Fintype.ofEquiv (Fin 5) equivFin5.symm

instance instNonempty : Nonempty S5_5158 := ⟨.e1⟩

instance instNontrivial : Nontrivial S5_5158 := ⟨⟨.e1, .e4, fun h ↦ S5_5158.noConfusion h⟩⟩

/-- Addition table of $S_{(5,5158)}$ (Table 2). -/
def add : S5_5158 → S5_5158 → S5_5158
  | .e1, _ => .e1
  | _, .e1 => .e1
  | .e2, .e2 => .e2
  | .e2, .e5 => .e2
  | .e5, .e2 => .e2
  | .e3, .e3 => .e3
  | .e3, .e4 => .e3
  | .e4, .e3 => .e3
  | .e4, .e4 => .e4
  | .e5, .e5 => .e5
  | _, _ => .e1

/-- Multiplication table of $S_{(5,5158)}$ (Table 2). -/
def mul : S5_5158 → S5_5158 → S5_5158
  | .e4, .e3 => .e3
  | .e4, .e4 => .e4
  | .e4, .e5 => .e5
  | .e2, .e4 => .e2
  | .e5, .e4 => .e5
  | _, _ => .e1

instance instAdd : Add S5_5158 := ⟨add⟩
instance instMul : Mul S5_5158 := ⟨mul⟩

instance instAddIdempSemiring : AddIdempSemiring S5_5158 where
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_self x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  left_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl
  right_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

end S5_5158

/-! ### Open Problem 1, Linear Words, and Hypergraph Terms -/

/-- **Problem 1**: Is every finite additively idempotent semiring whose
variety contains `S_7` nonfinitely based? -/
def Problem26052301 : Prop :=
  ∀ (S : Type) [AddIdempSemiring S] [Finite S],
    AddIdempSemiring.bundled S7 ∈ AddIdempSemiring.variety S →
      ¬ FirstOrder.Language.IsFinitelyBased addIdempSemiring S

/-- A nonempty word `w : FreeSemigroup α` is *linear* if it has no repeated variables. -/
def IsLinearWord {α : Type*} (w : FreeSemigroup α) : Prop :=
  w.toList.Nodup

/-- Definitional equality for `IsLinearWord`. -/
theorem isLinearWord_def {α : Type*} (w : FreeSemigroup α) : IsLinearWord w = w.toList.Nodup := rfl

/-- Characterization of `IsLinearWord`. -/
@[simp] theorem isLinearWord_iff {α : Type*} {w : FreeSemigroup α} :
    IsLinearWord w ↔ w.toList.Nodup := Iff.rfl

/-- The canonical linear word $x_0 x_1 \cdots x_k$ of length `k + 1` over `Fin (k + 1)`. -/
def linearWordFin (k : ℕ) : FreeSemigroup (Fin (k + 1)) :=
  FreeSemigroup.ofList (List.finRange (k + 1))
    (List.ne_nil_of_length_pos (by simp))

/-- `linearWordFin k` is a linear word. -/
theorem isLinearWord_linearWordFin (k : ℕ) : IsLinearWord (linearWordFin k) := by
  rw [isLinearWord_iff, linearWordFin, FreeSemigroup.toList_ofList]
  exact List.nodup_finRange (k + 1)

/-- The finite set of all $3$-letter ordered words $x_u x_v x_w$ corresponding to hyperedges
$\{u, v, w\} \in E(H)$ of a finite $3$-uniform hypergraph `H`. -/
noncomputable def hypergraphWordFinset {V : Type*} (H : Hypergraph V) [Fintype V]
    [DecidableEq V] : Finset (FreeSemigroup V) := by
  classical
  exact ((Finset.univ : Finset (V × V × V)).filter fun p ↦
    p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧ ({p.1, p.2.1, p.2.2} : Set V) ∈ E(H)).image
      fun p ↦ FreeSemigroup.of p.1 * FreeSemigroup.of p.2.1 * FreeSemigroup.of p.2.2

/-- Membership characterization for `hypergraphWordFinset H`. -/
theorem mem_hypergraphWordFinset_iff {V : Type*} (H : Hypergraph V) [Fintype V]
    [DecidableEq V] (z : FreeSemigroup V) :
    z ∈ hypergraphWordFinset H ↔
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ ({u, v, w} : Set V) ∈ E(H) ∧
        z = FreeSemigroup.of u * FreeSemigroup.of v * FreeSemigroup.of w := by
  classical
  simp only [hypergraphWordFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨u, v, w, ⟨h1, h2, h3, he⟩, rfl⟩
    exact ⟨u, v, w, h1, h2, h3, he, rfl⟩
  · rintro ⟨u, v, w, h1, h2, h3, he, rfl⟩
    exact ⟨u, v, w, ⟨h1, h2, h3, he⟩, rfl⟩

/-- When `H` is $3$-uniform and has a nonempty edge set, `hypergraphWordFinset H` is nonempty. -/
theorem hypergraphWordFinset_nonempty {V : Type*} {H : Hypergraph V} [Fintype V]
    [DecidableEq V] (hu3 : H.IsUniform 3) (hE : E(H).Nonempty) :
    (hypergraphWordFinset H).Nonempty := by
  classical
  obtain ⟨e, he⟩ := hE
  have hfin : e.Finite := Set.toFinite e
  have hcard : hfin.toFinset.card = 3 :=
    (Set.ncard_eq_toFinset_card e hfin).symm.trans (hu3 e he).2
  obtain ⟨u, v, w, huv, huw, hvw, heq⟩ := Finset.card_eq_three.mp hcard
  have heset : ({u, v, w} : Set V) = e := by
    have hcoe : (({u, v, w} : Finset V) : Set V) = (hfin.toFinset : Set V) := congrArg _ heq.symm
    simpa [Set.Finite.coe_toFinset] using hcoe
  refine ⟨FreeSemigroup.of u * FreeSemigroup.of v * FreeSemigroup.of w, ?_⟩
  rw [mem_hypergraphWordFinset_iff]
  exact ⟨u, v, w, huv, hvw, huw, heset.symm ▸ he, rfl⟩

/-- Formal sum of a nonempty list of `addIdempSemiring` terms. -/
def sumTermList {α : Type*} : (l : List (addIdempSemiring.Term α)) → l ≠ [] →
    addIdempSemiring.Term α
  | [], hl => (hl rfl).elim
  | [t], _ => t
  | t :: u :: ts, _ =>
      AddIdempSemiring.addTerm t (sumTermList (u :: ts) (List.cons_ne_nil u ts))

/-- Word support of `sumTermList` is the union of word supports of its summands. -/
theorem wordSupport_sumTermList {α : Type*} [DecidableEq α] :
    ∀ (l : List (addIdempSemiring.Term α)) (hl : l ≠ []),
      (sumTermList l hl).wordSupport = l.toFinset.biUnion FirstOrder.Language.Term.wordSupport
  | [], hl => (hl rfl).elim
  | [t], _ => by simp [sumTermList]
  | t :: u :: ts, _ => by
    simp only [sumTermList, FirstOrder.Language.Term.wordSupport_addTerm, List.toFinset_cons,
      Finset.biUnion_insert]
    rw [wordSupport_sumTermList (u :: ts) (List.cons_ne_nil u ts), List.toFinset_cons,
      Finset.biUnion_insert]

/-- The canonical ai-semiring term $\mathbf{t}_H = \sum_{\{u,v,w\} \in E(H)} x_u x_v x_w$
associated to a finite $3$-uniform hypergraph `H` with nonempty edge set. -/
noncomputable def hypergraphTerm {V : Type*} (H : Hypergraph V) [Fintype V] [DecidableEq V]
    (hu3 : H.IsUniform 3) (hE : E(H).Nonempty) : addIdempSemiring.Term V :=
  let ws := (hypergraphWordFinset H).toList
  have hws : ws ≠ [] := by
    simp [ws, Finset.toList_eq_nil, (hypergraphWordFinset_nonempty hu3 hE).ne_empty]
  sumTermList (ws.map FreeSemigroup.toTerm) (by
    cases h : ws with
    | nil => exact (hws h).elim
    | cons _ _ => exact List.cons_ne_nil _ _)

/-- The distributive word support of `hypergraphTerm H hu3 hE` equals `hypergraphWordFinset H`. -/
@[simp] theorem wordSupport_hypergraphTerm {V : Type*} (H : Hypergraph V) [Fintype V]
    [DecidableEq V] (hu3 : H.IsUniform 3) (hE : E(H).Nonempty) :
    (hypergraphTerm H hu3 hE).wordSupport = hypergraphWordFinset H := by
  dsimp only [hypergraphTerm]
  rw [wordSupport_sumTermList]
  ext z
  simp [FirstOrder.Language.Term.wordSupport_toTerm]

end Papers.arxiv_2607_09677
