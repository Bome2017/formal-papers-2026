module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A
   generalization of pseudocomplementation in semilattices, lattices and posets with 0",
   arXiv:2610.35988, https://arxiv.org/abs/2610.35988. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ZeroDistributive
public import Papers.arxiv_2610_35988.Operator

/-!
# Characterizations of Generalized Pseudocomplementation and `0`-Distributivity

This module formalizes Section 3 of Ivan Chajda and Helmut Länger, *"A generalization of
pseudocomplementation in semilattices, lattices and posets with 0"* (`arXiv:2610.35988`), under
standard Lean axioms.

We establish two axiomatic characterizations of the elementwise generalized pseudocomplementation
operator `elemPOp` (`a ↦ a^p = Max(a^\perp)`): first on bounded meet-semilattices satisfying the
Ascending Chain Condition (`WellFoundedGT`), via antichain values, top-annihilator identity,
orthogonal complementation, and the Huntington–Birkhoff meet law up to `SetEq1` (`=₁`); and second
on lower-bounded posets satisfying the Ascending Chain Condition, via antichain values and the
universal orthogonality dominance equivalence. We also prove sufficient and counter-involution
criteria for `pOp (elemPOp a) = {a}` (`a^{pp} = a`), existence of a greatest element in every
nonempty join-semilattice satisfying the Ascending Chain Condition, pseudocomplementability of
completely `0`-distributive complete lattices and `0`-distributive lattices with `0` satisfying the
Ascending Chain Condition, and the complete lattice `FiniteOrUnivNat` of finite subsets of `ℕ`
together with `ℕ` separating `0`-distributivity from pseudocomplementability and complete
`0`-distributivity in the absence of the Ascending Chain Condition.

## Main declarations

- `Papers.arxiv_2610_35988.eq_elemPOp_iff_boundedSemilatticeInf`,
  `Papers.arxiv_2610_35988.Fig2Lattice.elemPOp_boundedSemilatticeInf_axioms`: characterization of
  `elemPOp` on bounded meet-semilattices satisfying ACC and intended-domain verification on the
  non-pseudocomplemented modular lattice `Fig2Lattice`.
- `Papers.arxiv_2610_35988.pOp_elemPOp_eq_singleton_of_exists_eq_elemPOp`,
  `Papers.arxiv_2610_35988.pOp_elemPOp_ne_singleton_of_exists_not_le_and_le1`,
  `Papers.arxiv_2610_35988.pOp_elemPOp_ne_singleton_of_exists_lt_and_eq`,
  `Papers.arxiv_2610_35988.Fig2Lattice.d_lt_one_and_elemPOp_eq_and_pOp_ne`: involution and
  non-involution criteria for double generalized pseudocomplementation `a^{pp}` and concrete
  witness `d < 1` on `Fig2Lattice`.
- `Papers.arxiv_2610_35988.exists_isTop_of_semilatticeSup_acc`,
  `Papers.arxiv_2610_35988.orderTopOfSemilatticeSupAcc`: existence of a greatest element in any
  nonempty join-semilattice satisfying ACC.
- `Papers.arxiv_2610_35988.eq_elemPOp_iff_poset`,
  `Papers.arxiv_2610_35988.forall_isOrthogonal_iff_exists_le_iff_mem_perpElem_le1`,
  `Papers.arxiv_2610_35988.mem_perpElem_iff_singleton_le1_elemPOp_op`,
  `Papers.arxiv_2610_35988.not_forall_mem_perpElem_iff_singleton_le1_self_bool`: characterization
  of `elemPOp` on posets with `0` satisfying ACC, reformulation via `SetLe1`, and counterexample to
  the typographical right-hand side `x ≤₁ x^p` on `Bool`.
- `Papers.arxiv_2610_35988.isZeroDistributive_iff_left_inf_sup`,
  `Papers.arxiv_2610_35988.IsCompletelyZeroDistributive`,
  `Papers.arxiv_2610_35988.isPseudocomplementOf_sSup_perpElem`,
  `Papers.arxiv_2610_35988.isPseudocomplementedPoset_of_isCompletelyZeroDistributive`,
  `Papers.arxiv_2610_35988.pseudocomplementedLatticeOfIsCompletelyZeroDistributive`,
  `Papers.arxiv_2610_35988.exists_singleton_elemPOp_of_isZeroDistributive_acc`,
  `Papers.arxiv_2610_35988.isPseudocomplementedPoset_of_isZeroDistributive_acc`,
  `Papers.arxiv_2610_35988.pseudocomplementedLatticeOfIsZeroDistributiveAcc`: `0`-distributive
  and completely `0`-distributive lattices and their pseudocomplementation theorems.
- `Papers.arxiv_2610_35988.FiniteOrUnivNat`,
  `Papers.arxiv_2610_35988.FiniteOrUnivNat.instCompleteLattice`,
  `Papers.arxiv_2610_35988.FiniteOrUnivNat.instDistribLattice`,
  `Papers.arxiv_2610_35988.FiniteOrUnivNat.instIsZeroDistributive`,
  `Papers.arxiv_2610_35988.FiniteOrUnivNat.exists_isPseudocomplementOf_iff`,
  `Papers.arxiv_2610_35988.FiniteOrUnivNat.not_isPseudocomplementedPoset`,
  `Papers.arxiv_2610_35988.FiniteOrUnivNat.not_isCompletelyZeroDistributive`,
  `Papers.arxiv_2610_35988.FiniteOrUnivNat.not_wellFoundedGT`: the complete distributive lattice
  of finite subsets of `ℕ` together with `ℕ` witnessing failure of pseudocomplementability,
  complete `0`-distributivity, and ACC.

## Source correspondence

Formalizes `Cha_Lae_Pseudocomplementation.tex` (`arXiv:2610.35988`,
Section 3, lines 315–407):

- Theorem 3.1 (unlabeled theorem, lines 321–337): `eq_elemPOp_iff_boundedSemilatticeInf`,
  `Fig2Lattice.elemPOp_boundedSemilatticeInf_axioms`.
- `\label{prop1}` (Proposition 3.2, lines 341–358):
  `pOp_elemPOp_eq_singleton_of_exists_eq_elemPOp`,
  `pOp_elemPOp_ne_singleton_of_exists_not_le_and_le1`,
  `pOp_elemPOp_ne_singleton_of_exists_lt_and_eq`,
  `Fig2Lattice.d_lt_one_and_elemPOp_eq_and_pOp_ne`.
- Lemma 3.3 (unlabeled lemma, lines 362–368): `exists_isTop_of_semilatticeSup_acc`,
  `orderTopOfSemilatticeSupAcc`.
- `\label{th2}` (Theorem 3.4 and Observation `(ii')`, lines 372–388): `eq_elemPOp_iff_poset`,
  `forall_isOrthogonal_iff_exists_le_iff_mem_perpElem_le1`,
  `mem_perpElem_iff_singleton_le1_elemPOp_op`,
  `not_forall_mem_perpElem_iff_singleton_le1_self_bool`.
- Definitions of `0`-distributive and completely `0`-distributive lattices and Remark 3.5
  (lines 390–406): `isZeroDistributive_iff_left_inf_sup`, `IsCompletelyZeroDistributive`,
  `isCompletelyZeroDistributive_iff`, `IsCompletelyZeroDistributive.inf_sSup_eq_bot`,
  `IsCompletelyZeroDistributive.toIsZeroDistributive`, `isPseudocomplementOf_sSup_perpElem`,
  `isPseudocomplementedPoset_of_isCompletelyZeroDistributive`,
  `pseudocomplementedLatticeOfIsCompletelyZeroDistributive`,
  `exists_singleton_elemPOp_of_isZeroDistributive_acc`,
  `isPseudocomplementedPoset_of_isZeroDistributive_acc`,
  `pseudocomplementedLatticeOfIsZeroDistributiveAcc`, `FiniteOrUnivNat` and its instances and
  separation theorems.

## Formalization Notes

- Section 3, line 383, Observation `(ii')` (`arXiv:2610.35988`): following Theorem 3.4, the
  displayed reformulation of condition `(ii)` (`x ∧ y = 0` iff `∃ z ∈ y^p`,
  `x ≤ z`) contains a typographical slip on the right-hand side, reading `$x \in y^\perp$ if and
  only if $x \le_1 x^p$` instead of `$x \in y^\perp$ if and only if $x \le_1 y^p$`. Theorem 3.4
  itself and its proof on lines 386–388 use the intended condition `$x \le_1 y^p$` throughout and
  hold verbatim (`eq_elemPOp_iff_poset`). The literal formula `$x \in y^\perp \iff x \le_1 x^p$`
  fails at `x = true, y = false` on the two-element finite Boolean lattice `Bool`
  (`not_forall_mem_perpElem_iff_singleton_le1_self_bool`), while the repaired equivalence
  `x ∈ perpElem y ↔ SetLe1 {x} (op y)` is proved in
  `forall_isOrthogonal_iff_exists_le_iff_mem_perpElem_le1` and
  `mem_perpElem_iff_singleton_le1_elemPOp_op`.
-/

@[expose] public section

namespace Papers.arxiv_2610_35988

open PaperLib (ComplPseudocomplementedLattice)

/-! ### Shared Uniqueness Principle for Antichain-Valued Orthogonality Operators -/

private lemma eq_elemPOp_of_isAntichain_of_iff {P : Type*} [PartialOrder P] [OrderBot P]
    {op : P → Set P} (hanti : ∀ x : P, IsAntichain (· ≤ ·) (op x))
    (horth : ∀ x y : P, IsOrthogonal x y ↔ ∃ z ∈ op y, x ≤ z) :
    op = elemPOp := by
  ext b a
  rw [mem_elemPOp_iff]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have ha_perp : a ∈ perpElem b :=
      mem_perpElem_iff.mpr ((horth a b).mpr ⟨a, ha, le_rfl⟩)
    refine ⟨ha_perp, fun c hc hac ↦ ?_⟩
    obtain ⟨d, hd, hcd⟩ := (horth c b).mp (mem_perpElem_iff.mp hc)
    have had : a = d := (hanti b).eq ha hd (hac.trans hcd)
    exact had ▸ hcd
  · obtain ⟨c, hc, hac⟩ := (horth a b).mp (mem_perpElem_iff.mp ha.prop)
    have hc_perp : c ∈ perpElem b :=
      mem_perpElem_iff.mpr ((horth c b).mpr ⟨c, hc, le_rfl⟩)
    exact (ha.eq_of_le hc_perp hac) ▸ hc

/-! ### Bounded Meet-Semilattice Characterization of `elemPOp` -/

section BoundedMeetSemilatticeCharacterization

variable {S : Type*} [SemilatticeInf S] [BoundedOrder S] [WellFoundedGT S]

/-- On a bounded meet-semilattice `S` satisfying the Ascending Chain Condition, an operator
`op : S → Set S` coincides with the generalized pseudocomplementation operator `elemPOp` if and
only if for all `x, y : S`:
1. `op x` is an antichain;
2. `setInf {x} (op ⊥) = {x}`;
3. `setInf {x} (op x) = {⊥}`;
4. `SetEq1 (setInf {x} (op (x ⊓ y))) (setInf {x} (op y))`. -/
theorem eq_elemPOp_iff_boundedSemilatticeInf (op : S → Set S) :
    op = elemPOp ↔
      (∀ x : S, IsAntichain (· ≤ ·) (op x)) ∧
      (∀ x : S, setInf {x} (op ⊥) = {x}) ∧
      (∀ x : S, setInf {x} (op x) = {⊥}) ∧
      (∀ x y : S, SetEq1 (setInf {x} (op (x ⊓ y))) (setInf {x} (op y))) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨isAntichain_elemPOp, fun x ↦ ?_, setInf_singleton_elemPOp,
      setInf_singleton_elemPOp_inf_eq1⟩
    rw [elemPOp_bot_eq_singleton_top, setInf_singleton_top]
  · rintro ⟨h1, h2, h3, h4⟩
    refine eq_elemPOp_of_isAntichain_of_iff h1 fun a b ↦ ?_
    rw [isOrthogonal_iff_inf_eq_bot, ← singleton_setLe1_iff]
    refine ⟨fun hab ↦ ?_, fun hle ↦ ?_⟩
    · have heq : SetEq1 ({a} : Set S) (setInf {a} (op b)) := by
        have h4ab := h4 a b
        rwa [hab, h2 a] at h4ab
      exact (setEq1_iff.mp heq).1.trans (setInf_le1_right {a} (op b))
    · obtain ⟨z, hz, haz⟩ := singleton_setLe1_iff.mp hle
      have hbz_mem : b ⊓ z ∈ setInf {b} (op b) :=
        mem_setInf_iff.mpr ⟨b, Set.mem_singleton b, z, hz, rfl⟩
      rw [h3 b, Set.mem_singleton_iff] at hbz_mem
      exact le_bot_iff.mp ((inf_le_inf_right b haz).trans_eq (inf_comm z b ▸ hbz_mem))

end BoundedMeetSemilatticeCharacterization

namespace Fig2Lattice

/-- Intended-domain verification on the modular non-pseudocomplemented lattice `Fig2Lattice`:
`Fig2Lattice` is not pseudocomplemented, yet `elemPOp` satisfies all four bounded meet-semilattice
characterization conditions. -/
theorem elemPOp_boundedSemilatticeInf_axioms :
    ¬ IsPseudocomplementedPoset Fig2Lattice ∧
      (∀ x : Fig2Lattice, IsAntichain (· ≤ ·) (elemPOp x)) ∧
      (∀ x : Fig2Lattice, setInf {x} (elemPOp ⊥) = {x}) ∧
      (∀ x : Fig2Lattice, setInf {x} (elemPOp x) = {⊥}) ∧
      (∀ x y : Fig2Lattice,
        SetEq1 (setInf {x} (elemPOp (x ⊓ y))) (setInf {x} (elemPOp y))) :=
  ⟨not_isPseudocomplementedPoset,
    (eq_elemPOp_iff_boundedSemilatticeInf (S := Fig2Lattice) elemPOp).mp rfl⟩

end Fig2Lattice

/-! ### Double-Operator Involution Criteria -/

section InvolutionCriteria

variable {P : Type*} [PartialOrder P] [OrderBot P] [WellFoundedGT P] {a : P}

/-- In a poset with `⊥` satisfying ACC, if `{a} = elemPOp b` for some `b : P`, then `a` is fixed
under double generalized pseudocomplementation: `pOp (elemPOp a) = {a}`. -/
theorem pOp_elemPOp_eq_singleton_of_exists_eq_elemPOp
    (h : ∃ b : P, ({a} : Set P) = elemPOp b) : pOp (elemPOp a) = {a} := by
  obtain ⟨b, hb⟩ := h
  rw [← pOp_singleton, hb, pOp_pOp_elemPOp, ← hb]

/-- In a poset with `⊥` satisfying ACC, if there exists `b : P` such that `¬ b ≤ a` and
`SetLe1 (elemPOp a) (elemPOp b)`, then `pOp (elemPOp a) ≠ {a}`. -/
theorem pOp_elemPOp_ne_singleton_of_exists_not_le_and_le1
    (h : ∃ b : P, ¬ b ≤ a ∧ SetLe1 (elemPOp a) (elemPOp b)) : pOp (elemPOp a) ≠ {a} := by
  obtain ⟨b, hba, hle⟩ := h
  intro ha
  have hb_le1 : SetLe1 {b} {a} :=
    ha ▸ (singleton_le1_pOp_elemPOp b).trans (pOp_anti_le1 hle)
  exact hba (singleton_setLe1_singleton_iff.mp hb_le1)

/-- In a poset with `⊥` satisfying ACC, if there exists `b : P` with `a < b` and
`elemPOp a = elemPOp b`, then `pOp (elemPOp a) ≠ {a}`. -/
theorem pOp_elemPOp_ne_singleton_of_exists_lt_and_eq
    (h : ∃ b : P, a < b ∧ elemPOp a = elemPOp b) : pOp (elemPOp a) ≠ {a} := by
  obtain ⟨b, hab, heq⟩ := h
  exact pOp_elemPOp_ne_singleton_of_exists_not_le_and_le1
    ⟨b, not_le_of_gt hab, heq ▸ SetLe1.refl (elemPOp a)⟩

end InvolutionCriteria

namespace Fig2Lattice

/-- Concrete non-involution witness on `Fig2Lattice`: `d < one` and `elemPOp d = elemPOp one`,
whence `pOp (elemPOp d) ≠ {d}`. -/
theorem d_lt_one_and_elemPOp_eq_and_pOp_ne :
    Fig2Lattice.d < .one ∧ elemPOp Fig2Lattice.d = elemPOp .one ∧
      pOp (elemPOp Fig2Lattice.d) ≠ {Fig2Lattice.d} := by
  have hd_lt : Fig2Lattice.d < .one := lt_iff_le_and_ne.mpr ⟨by decide, by decide⟩
  have heq : elemPOp Fig2Lattice.d = elemPOp .one := by rw [elemPOp_d, elemPOp_one]
  exact ⟨hd_lt, heq, pOp_elemPOp_ne_singleton_of_exists_lt_and_eq ⟨.one, hd_lt, heq⟩⟩

end Fig2Lattice

/-! ### Greatest Element of a Join-Semilattice Satisfying ACC -/

section JoinSemilatticeTop

/-- Every nonempty join-semilattice satisfying the Ascending Chain Condition possesses a greatest
element. -/
theorem exists_isTop_of_semilatticeSup_acc {S : Type*} [SemilatticeSup S] [Nonempty S]
    [WellFoundedGT S] : ∃ c : S, IsTop c := by
  obtain ⟨c, hc⟩ := maxSet_nonempty (Set.univ_nonempty : (Set.univ : Set S).Nonempty)
  have hm : Maximal (· ∈ (Set.univ : Set S)) c := mem_maxSet_iff.mp hc
  refine ⟨c, fun d ↦ ?_⟩
  obtain ⟨e, he, hde⟩ := exists_le_mem_maxSet (Set.mem_univ d)
  have hme : Maximal (· ∈ (Set.univ : Set S)) e := mem_maxSet_iff.mp he
  have hce : c = c ⊔ e := hm.eq_of_le (Set.mem_univ (c ⊔ e)) le_sup_left
  have hec : e = c ⊔ e := hme.eq_of_le (Set.mem_univ (c ⊔ e)) le_sup_right
  exact hde.trans_eq (hec.trans hce.symm)

/-- Canonical `OrderTop` structure on any nonempty join-semilattice satisfying the Ascending Chain
Condition. -/
@[instance_reducible]
noncomputable def orderTopOfSemilatticeSupAcc (S : Type*) [SemilatticeSup S] [Nonempty S]
    [WellFoundedGT S] : OrderTop S where
  top := (exists_isTop_of_semilatticeSup_acc (S := S)).choose
  le_top := (exists_isTop_of_semilatticeSup_acc (S := S)).choose_spec

end JoinSemilatticeTop

/-! ### Poset Characterization of `elemPOp` and Dominance Reformulation -/

section PosetCharacterization

section WithACC

variable {P : Type*} [PartialOrder P] [OrderBot P] [WellFoundedGT P]

/-- On a poset `P` with `⊥` satisfying the Ascending Chain Condition, an operator `op : P → Set P`
coincides with `elemPOp` if and only if every `op x` is an antichain and `IsOrthogonal x y` is
equivalent to `∃ z ∈ op y, x ≤ z` for all `x, y : P`. -/
theorem eq_elemPOp_iff_poset (op : P → Set P) :
    op = elemPOp ↔
      (∀ x : P, IsAntichain (· ≤ ·) (op x)) ∧
      (∀ x y : P, IsOrthogonal x y ↔ ∃ z ∈ op y, x ≤ z) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ eq_elemPOp_of_isAntichain_of_iff h1 h2⟩
  rintro rfl
  exact ⟨isAntichain_elemPOp, fun _ _ ↦ exists_mem_elemPOp_ge_iff_isOrthogonal.symm⟩

/-- In a poset `P` with `⊥` satisfying ACC, `x ∈ perpElem y` is equivalent to
`SetLe1 {x} (elemPOp y)`. -/
theorem mem_perpElem_iff_singleton_le1_elemPOp_op (x y : P) :
    x ∈ perpElem y ↔ SetLe1 {x} (elemPOp y) :=
  singleton_le1_elemPOp_iff_mem_perpElem.symm

end WithACC

/-- On any poset `P` with `⊥` and operator `op : P → Set P`, the universal orthogonality condition
`∀ x y, IsOrthogonal x y ↔ ∃ z ∈ op y, x ≤ z` is equivalent to
`∀ x y, x ∈ perpElem y ↔ SetLe1 {x} (op y)`. -/
theorem forall_isOrthogonal_iff_exists_le_iff_mem_perpElem_le1
    {P : Type*} [PartialOrder P] [OrderBot P] (op : P → Set P) :
    (∀ x y : P, IsOrthogonal x y ↔ ∃ z ∈ op y, x ≤ z) ↔
      (∀ x y : P, x ∈ perpElem y ↔ SetLe1 {x} (op y)) := by
  simp only [mem_perpElem_iff, singleton_setLe1_iff]

/-- On the finite bounded distributive lattice `Bool`, the self-indexed formula
`∀ x y : Bool, x ∈ perpElem y ↔ SetLe1 {x} (elemPOp x)` is false (witnessed at
`x = true, y = false`). -/
theorem not_forall_mem_perpElem_iff_singleton_le1_self_bool :
    ¬ ∀ x y : Bool, x ∈ perpElem y ↔ SetLe1 {x} (elemPOp x) := by
  intro h
  have htf : true ∈ perpElem false := mem_perpElem_iff.mpr (isOrthogonal_bot_right true)
  obtain ⟨z, hz, htz⟩ := singleton_setLe1_iff.mp ((h true false).mp htf)
  have ht_perp : true ∈ perpElem true :=
    isLowerSet_perpElem true htz (elemPOp_subset_perpElem true hz)
  have hbot : true = (⊥ : Bool) := isOrthogonal_self.mp (mem_perpElem_iff.mp ht_perp)
  revert hbot; decide

end PosetCharacterization

/-! ### `0`-Distributive and Completely `0`-Distributive Lattices -/

section ZeroDistributivePseudocomplementation

/-- Left-meet characterization of `0`-distributive lattices: `x ⊓ y = ⊥` and `x ⊓ z = ⊥` imply
`x ⊓ (y ⊔ z) = ⊥` for all `x, y, z : L`. -/
theorem isZeroDistributive_iff_left_inf_sup {L : Type*} [Lattice L] [OrderBot L] :
    IsZeroDistributive L ↔ ∀ x y z : L, x ⊓ y = ⊥ → x ⊓ z = ⊥ → x ⊓ (y ⊔ z) = ⊥ := by
  refine ⟨fun _ x y z ↦ IsZeroDistributive.inf_sup_eq_bot, fun h ↦ ?_⟩
  rw [isZeroDistributive_iff]
  intro x y z hxz hyz
  rw [inf_comm]
  exact h z x y (inf_comm x z ▸ hxz) (inf_comm y z ▸ hyz)

/-- A complete lattice `L` is completely `0`-distributive if whenever `A ⊆ L` is nonempty and
`x ⊓ y = ⊥` for every `y ∈ A`, one also has `x ⊓ sSup A = ⊥`. -/
class IsCompletelyZeroDistributive (L : Type*) [CompleteLattice L] : Prop where
  /-- Orthogonality of `x` to every element of a nonempty subset `A` implies orthogonality to
  `sSup A`. -/
  inf_sSup_eq_bot_of_nonempty :
    ∀ {x : L} {A : Set L}, A.Nonempty → (∀ y ∈ A, x ⊓ y = ⊥) → x ⊓ sSup A = ⊥

/-- Explicit universal characterization of `IsCompletelyZeroDistributive`. -/
theorem isCompletelyZeroDistributive_iff {L : Type*} [CompleteLattice L] :
    IsCompletelyZeroDistributive L ↔
      ∀ (x : L) (A : Set L), A.Nonempty → (∀ y ∈ A, x ⊓ y = ⊥) → x ⊓ sSup A = ⊥ :=
  ⟨fun ⟨h⟩ _ _ hA hy ↦ h hA hy, fun h ↦ ⟨fun hA hy ↦ h _ _ hA hy⟩⟩

/-- Unconditional form of `IsCompletelyZeroDistributive.inf_sSup_eq_bot_of_nonempty` valid for all
subsets `A ⊆ L` (including `A = ∅`). -/
theorem IsCompletelyZeroDistributive.inf_sSup_eq_bot {L : Type*} [CompleteLattice L]
    [IsCompletelyZeroDistributive L] {x : L} {A : Set L} (h : ∀ y ∈ A, x ⊓ y = ⊥) :
    x ⊓ sSup A = ⊥ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [sSup_empty, inf_bot_eq]
  · exact IsCompletelyZeroDistributive.inf_sSup_eq_bot_of_nonempty hA h

/-- Right-meet form of complete `0`-distributivity on nonempty subsets: if `y ⊓ x = ⊥` for all
`y ∈ A`, then `sSup A ⊓ x = ⊥`. -/
theorem IsCompletelyZeroDistributive.sSup_inf_eq_bot_of_nonempty {L : Type*} [CompleteLattice L]
    [IsCompletelyZeroDistributive L] {x : L} {A : Set L} (hA : A.Nonempty)
    (h : ∀ y ∈ A, y ⊓ x = ⊥) : sSup A ⊓ x = ⊥ := by
  rw [inf_comm]
  exact IsCompletelyZeroDistributive.inf_sSup_eq_bot_of_nonempty hA fun y hy ↦
    inf_comm y x ▸ h y hy

/-- Unconditional right-meet form of complete `0`-distributivity: if `y ⊓ x = ⊥` for all `y ∈ A`,
then `sSup A ⊓ x = ⊥`. -/
theorem IsCompletelyZeroDistributive.sSup_inf_eq_bot {L : Type*} [CompleteLattice L]
    [IsCompletelyZeroDistributive L] {x : L} {A : Set L} (h : ∀ y ∈ A, y ⊓ x = ⊥) :
    sSup A ⊓ x = ⊥ := by
  rw [inf_comm]
  exact IsCompletelyZeroDistributive.inf_sSup_eq_bot fun y hy ↦ inf_comm y x ▸ h y hy

/-- Every frame (complete Heyting algebra, such as `Set α` or any complete Boolean algebra) is
completely `0`-distributive. -/
instance (priority := 100) instIsCompletelyZeroDistributiveOfFrame {L : Type*} [Order.Frame L] :
    IsCompletelyZeroDistributive L where
  inf_sSup_eq_bot_of_nonempty _ h := by
    rw [inf_sSup_eq, ← le_bot_iff]
    exact iSup₂_le fun y hy ↦ (h y hy).le

/-- Every completely `0`-distributive complete lattice is `0`-distributive. -/
instance (priority := 100) IsCompletelyZeroDistributive.toIsZeroDistributive {L : Type*}
    [CompleteLattice L] [IsCompletelyZeroDistributive L] : IsZeroDistributive L := by
  rw [isZeroDistributive_iff_left_inf_sup]
  intro x y z hxy hxz
  rw [← sSup_pair]
  refine IsCompletelyZeroDistributive.inf_sSup_eq_bot_of_nonempty (Set.insert_nonempty y {z}) ?_
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl | hw
  · exact hxy
  · exact (Set.mem_singleton_iff.mp hw) ▸ hxz

/-- In a completely `0`-distributive complete lattice, `sSup (perpElem a)` is the pseudocomplement
of `a`. -/
theorem isPseudocomplementOf_sSup_perpElem {L : Type*} [CompleteLattice L]
    [IsCompletelyZeroDistributive L] (a : L) : IsPseudocomplementOf (sSup (perpElem a)) a := by
  rw [isPseudocomplementOf_iff]
  have hsup_orth : a ⊓ sSup (perpElem a) = ⊥ :=
    IsCompletelyZeroDistributive.inf_sSup_eq_bot_of_nonempty (perpElem_nonempty a) fun y hy ↦
      inf_comm y a ▸ mem_perpElem_iff_inf_eq_bot.mp hy
  intro x
  refine ⟨fun hx ↦ le_sSup (mem_perpElem_iff.mpr hx), fun hx ↦ ?_⟩
  rw [isOrthogonal_iff_inf_eq_bot, ← le_bot_iff]
  exact (inf_le_inf_right a hx).trans_eq (inf_comm a (sSup (perpElem a)) ▸ hsup_orth)

/-- Every completely `0`-distributive complete lattice is a pseudocomplemented poset. -/
theorem isPseudocomplementedPoset_of_isCompletelyZeroDistributive {L : Type*} [CompleteLattice L]
    [IsCompletelyZeroDistributive L] : IsPseudocomplementedPoset L :=
  fun a ↦ ⟨sSup (perpElem a), isPseudocomplementOf_sSup_perpElem a⟩

/-- Canonical `ComplPseudocomplementedLattice` structure on a completely `0`-distributive complete
lattice. -/
@[instance_reducible]
noncomputable def pseudocomplementedLatticeOfIsCompletelyZeroDistributive (L : Type*)
    [CompleteLattice L] [IsCompletelyZeroDistributive L] : ComplPseudocomplementedLattice L :=
  pseudocomplementedLatticeOfIsPseudocomplementedPoset
    isPseudocomplementedPoset_of_isCompletelyZeroDistributive

/-- In a `0`-distributive lattice with `⊥` satisfying the Ascending Chain Condition, every element
`a` has a singleton generalized pseudocomplement `elemPOp a = {d}`, and `d` is the pseudocomplement
of `a`. -/
theorem exists_singleton_elemPOp_of_isZeroDistributive_acc {L : Type*} [Lattice L] [OrderBot L]
    [IsZeroDistributive L] [WellFoundedGT L] (a : L) :
    ∃ d : L, elemPOp a = {d} ∧ IsPseudocomplementOf d a := by
  obtain ⟨d, hd⟩ := elemPOp_nonempty a
  have hmd : Maximal (· ∈ perpElem a) d := mem_elemPOp_iff.mp hd
  have heq : elemPOp a = {d} := by
    ext b
    rw [Set.mem_singleton_iff]
    refine ⟨fun hb ↦ ?_, fun hb ↦ hb ▸ hd⟩
    have hmb : Maximal (· ∈ perpElem a) b := mem_elemPOp_iff.mp hb
    have hbd_perp : b ⊔ d ∈ perpElem a :=
      mem_perpElem_iff_inf_eq_bot.mpr (IsZeroDistributive.sup_inf_eq_bot
        (mem_perpElem_iff_inf_eq_bot.mp hmb.prop) (mem_perpElem_iff_inf_eq_bot.mp hmd.prop))
    have hb_sup : b = b ⊔ d := hmb.eq_of_le hbd_perp le_sup_left
    have hd_sup : d = b ⊔ d := hmd.eq_of_le hbd_perp le_sup_right
    exact hb_sup.trans hd_sup.symm
  refine ⟨d, heq, isPseudocomplementOf_iff.mpr fun x ↦ ?_⟩
  rw [← mem_perpElem_iff, ← singleton_le1_elemPOp_iff_mem_perpElem, heq,
    singleton_setLe1_singleton_iff]

/-- Every `0`-distributive lattice with `⊥` satisfying the Ascending Chain Condition is a
pseudocomplemented poset. -/
theorem isPseudocomplementedPoset_of_isZeroDistributive_acc {L : Type*} [Lattice L] [OrderBot L]
    [IsZeroDistributive L] [WellFoundedGT L] : IsPseudocomplementedPoset L :=
  fun a ↦
    let ⟨d, _, hd⟩ := exists_singleton_elemPOp_of_isZeroDistributive_acc a
    ⟨d, hd⟩

/-- Canonical `ComplPseudocomplementedLattice` structure on a `0`-distributive lattice with `⊥`
satisfying the Ascending Chain Condition. -/
@[instance_reducible]
noncomputable def pseudocomplementedLatticeOfIsZeroDistributiveAcc (L : Type*) [Lattice L]
    [OrderBot L] [IsZeroDistributive L] [WellFoundedGT L] : ComplPseudocomplementedLattice L :=
  pseudocomplementedLatticeOfIsPseudocomplementedPoset
    isPseudocomplementedPoset_of_isZeroDistributive_acc

end ZeroDistributivePseudocomplementation

/-! ### Counterexample Lattice `FiniteOrUnivNat` Separating `0`-Distributivity from ACC -/

/-- The lattice `{A : Set ℕ | A.Finite} ∪ {Set.univ}` of finite subsets of `ℕ` together with `ℕ`,
ordered by set inclusion, forming a complete distributive (hence `0`-distributive) lattice that is
neither pseudocomplemented nor completely `0`-distributive because it fails the Ascending Chain
Condition. -/
structure FiniteOrUnivNat : Type where
  /-- Underlying subset of `ℕ`. -/
  carrier : Set ℕ
  /-- Every member is either a finite subset of `ℕ` or `Set.univ`. -/
  finite_or_univ' : carrier.Finite ∨ carrier = Set.univ

namespace FiniteOrUnivNat

/-- `SetLike` coercion from `FiniteOrUnivNat` to `Set ℕ`. -/
instance instSetLike : SetLike FiniteOrUnivNat ℕ where
  coe := FiniteOrUnivNat.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Partial order on `FiniteOrUnivNat` induced by subset inclusion on `Set ℕ`. -/
instance instPartialOrder : PartialOrder FiniteOrUnivNat := .ofSetLike FiniteOrUnivNat

/-- Membership in `A.carrier` normalizes to membership in `A`. -/
@[simp, grind =]
theorem mem_carrier {A : FiniteOrUnivNat} {n : ℕ} : n ∈ A.carrier ↔ n ∈ A := Iff.rfl

/-- Extensionality of elements in `FiniteOrUnivNat` by membership in `ℕ`. -/
@[ext]
theorem ext {A B : FiniteOrUnivNat} (h : ∀ n : ℕ, n ∈ A ↔ n ∈ B) : A = B := SetLike.ext h

/-- Every element of `FiniteOrUnivNat` coerces to a finite subset of `ℕ` or `Set.univ`. -/
theorem finite_or_univ (A : FiniteOrUnivNat) : (A : Set ℕ).Finite ∨ (A : Set ℕ) = Set.univ :=
  A.finite_or_univ'

private lemma union_finite_or_univ (A B : FiniteOrUnivNat) :
    ((A : Set ℕ) ∪ B).Finite ∨ (A : Set ℕ) ∪ B = Set.univ := by
  rcases A.finite_or_univ with hA | hA
  · rcases B.finite_or_univ with hB | hB
    · exact Or.inl (hA.union hB)
    · exact Or.inr (by rw [hB, Set.union_univ])
  · exact Or.inr (by rw [hA, Set.univ_union])

private lemma inter_finite_or_univ (A B : FiniteOrUnivNat) :
    ((A : Set ℕ) ∩ B).Finite ∨ (A : Set ℕ) ∩ B = Set.univ := by
  rcases A.finite_or_univ with hA | hA
  · exact Or.inl (hA.subset Set.inter_subset_left)
  · rcases B.finite_or_univ with hB | hB
    · exact Or.inl (hB.subset Set.inter_subset_right)
    · exact Or.inr (by rw [hA, hB, Set.univ_inter])

/-- Distributive lattice structure on `FiniteOrUnivNat` with binary join `∪` and binary meet `∩`. -/
instance instDistribLattice : DistribLattice FiniteOrUnivNat where
  toPartialOrder := instPartialOrder
  sup A B := ⟨(A : Set ℕ) ∪ B, by exact union_finite_or_univ A B⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf A B := ⟨(A : Set ℕ) ∩ B, by exact inter_finite_or_univ A B⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf A B C := (Set.union_inter_distrib_left (A : Set ℕ) B C).ge

/-- Underlying carrier set of the supremum of a subset `S ⊆ FiniteOrUnivNat`: the set-theoretic
union `⋃ A ∈ S, (A : Set ℕ)` when finite, and `Set.univ` when infinite. -/
noncomputable def sSupSet (S : Set FiniteOrUnivNat) : Set ℕ :=
  @ite (Set ℕ) (⋃ A ∈ S, (A : Set ℕ)).Finite (Classical.propDecidable _)
    (⋃ A ∈ S, (A : Set ℕ)) Set.univ

/-- Definitional characterization of `FiniteOrUnivNat.sSupSet`. -/
theorem sSupSet_def (S : Set FiniteOrUnivNat) :
    sSupSet S =
      @ite (Set ℕ) (⋃ A ∈ S, (A : Set ℕ)).Finite (Classical.propDecidable _)
        (⋃ A ∈ S, (A : Set ℕ)) Set.univ := rfl

private lemma sSupSet_finite_or_univ (S : Set FiniteOrUnivNat) :
    (sSupSet S).Finite ∨ sSupSet S = Set.univ := by
  classical
  rw [sSupSet_def]
  split_ifs with h
  · exact Or.inl h
  · exact Or.inr rfl

/-- Underlying carrier set of the infimum of a subset `S ⊆ FiniteOrUnivNat`, given by set
intersection `⋂ A ∈ S, (A : Set ℕ)`. -/
def sInfSet (S : Set FiniteOrUnivNat) : Set ℕ :=
  ⋂ A ∈ S, (A : Set ℕ)

/-- Definitional characterization of `FiniteOrUnivNat.sInfSet`. -/
theorem sInfSet_def (S : Set FiniteOrUnivNat) : sInfSet S = ⋂ A ∈ S, (A : Set ℕ) := rfl

private lemma sInfSet_finite_or_univ (S : Set FiniteOrUnivNat) :
    (sInfSet S).Finite ∨ sInfSet S = Set.univ := by
  by_cases h : ∃ A ∈ S, (A : Set ℕ).Finite
  · obtain ⟨A, hAS, hAfin⟩ := h
    exact Or.inl (hAfin.subset (Set.biInter_subset_of_mem hAS))
  · push Not at h
    refine Or.inr (Set.eq_univ_iff_forall.mpr fun n ↦ Set.mem_iInter₂.mpr fun A hAS ↦ ?_)
    have hAuniv : (A : Set ℕ) = Set.univ :=
      (A.finite_or_univ).resolve_left (h A hAS)
    rw [hAuniv]
    exact Set.mem_univ n

/-- Complete lattice structure on `FiniteOrUnivNat`, extending its distributive lattice operations
with bottom `∅`, top `Set.univ`, arbitrary meets given by set intersection, and arbitrary joins
given by set union when finite and `Set.univ` otherwise. -/
noncomputable instance instCompleteLattice : CompleteLattice FiniteOrUnivNat where
  toLattice := instDistribLattice.toLattice
  top := ⟨Set.univ, by exact Or.inr rfl⟩
  le_top A := Set.subset_univ (A : Set ℕ)
  bot := ⟨∅, by exact Or.inl Set.finite_empty⟩
  bot_le A := Set.empty_subset (A : Set ℕ)
  sSup S := ⟨sSupSet S, by exact sSupSet_finite_or_univ S⟩
  isLUB_sSup S := by
    refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
    · classical
      change (A : Set ℕ) ⊆ sSupSet S
      rw [sSupSet_def]
      split_ifs
      · exact Set.subset_biUnion_of_mem hA
      · exact Set.subset_univ (A : Set ℕ)
    · classical
      change sSupSet S ⊆ (B : Set ℕ)
      have hu : (⋃ A ∈ S, (A : Set ℕ)) ⊆ (B : Set ℕ) := Set.iUnion₂_subset hB
      rcases B.finite_or_univ with hBfin | hBuniv
      · have hufin : (⋃ A ∈ S, (A : Set ℕ)).Finite := hBfin.subset hu
        rw [sSupSet_def]
        split_ifs
        exact hu
      · rw [hBuniv]
        exact Set.subset_univ _
  sInf S := ⟨sInfSet S, by exact sInfSet_finite_or_univ S⟩
  isGLB_sInf S := ⟨fun _ hA ↦ Set.biInter_subset_of_mem hA, fun _ hB ↦ Set.subset_iInter₂ hB⟩

/-- Coercion of binary join `⊔` on `FiniteOrUnivNat` to set union `∪`. -/
@[simp, grind =]
theorem coe_sup (A B : FiniteOrUnivNat) :
    ((A ⊔ B : FiniteOrUnivNat) : Set ℕ) = (A : Set ℕ) ∪ B := rfl

/-- Coercion of binary meet `⊓` on `FiniteOrUnivNat` to set intersection `∩`. -/
@[simp, grind =]
theorem coe_inf (A B : FiniteOrUnivNat) :
    ((A ⊓ B : FiniteOrUnivNat) : Set ℕ) = (A : Set ℕ) ∩ B := rfl

/-- Coercion of `⊥` on `FiniteOrUnivNat` to `∅`. -/
@[simp, grind =]
theorem coe_bot : ((⊥ : FiniteOrUnivNat) : Set ℕ) = ∅ := rfl

/-- Coercion of `⊤` on `FiniteOrUnivNat` to `Set.univ`. -/
@[simp, grind =]
theorem coe_top : ((⊤ : FiniteOrUnivNat) : Set ℕ) = Set.univ := rfl

/-- Coercion of arbitrary infimum `sInf S` on `FiniteOrUnivNat` to set intersection. -/
@[simp, grind =]
theorem coe_sInf (S : Set FiniteOrUnivNat) :
    ((sInf S : FiniteOrUnivNat) : Set ℕ) = ⋂ A ∈ S, (A : Set ℕ) := rfl

/-- When the union of carriers in `S` is finite, `sSup S` coerces to that union. -/
theorem coe_sSup_of_finite {S : Set FiniteOrUnivNat} (h : (⋃ A ∈ S, (A : Set ℕ)).Finite) :
    ((sSup S : FiniteOrUnivNat) : Set ℕ) = ⋃ A ∈ S, (A : Set ℕ) := by
  classical
  change sSupSet S = _
  rw [sSupSet_def]
  split_ifs
  rfl

/-- When the union of carriers in `S` is infinite, `sSup S` coerces to `Set.univ`. -/
theorem coe_sSup_of_infinite {S : Set FiniteOrUnivNat} (h : (⋃ A ∈ S, (A : Set ℕ)).Infinite) :
    ((sSup S : FiniteOrUnivNat) : Set ℕ) = Set.univ := by
  classical
  change sSupSet S = Set.univ
  rw [sSupSet_def]
  split_ifs with hfin
  · exact absurd hfin h
  · rfl

/-- `FiniteOrUnivNat` is `0`-distributive (inherited from its distributive lattice structure). -/
instance instIsZeroDistributive : IsZeroDistributive FiniteOrUnivNat :=
  DistribLattice.toIsZeroDistributive

/-- An element `A : FiniteOrUnivNat` admits a pseudocomplement in `FiniteOrUnivNat` if and only if
`A = ⊥` or `A = ⊤`. -/
theorem exists_isPseudocomplementOf_iff (A : FiniteOrUnivNat) :
    (∃ B : FiniteOrUnivNat, IsPseudocomplementOf B A) ↔ A = ⊥ ∨ A = ⊤ := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, ?_⟩
  · by_contra! hne
    rcases hne with ⟨hAbot, hAtop⟩
    have hA_ne_empty : (A : Set ℕ) ≠ ∅ := fun h ↦ hAbot (SetLike.coe_injective h)
    have hA_ne_univ : (A : Set ℕ) ≠ Set.univ := fun h ↦ hAtop (SetLike.coe_injective h)
    have hAfin : (A : Set ℕ).Finite := (A.finite_or_univ).resolve_right hA_ne_univ
    have hBA_orth : B ⊓ A = ⊥ :=
      isOrthogonal_iff_inf_eq_bot.mp ((isPseudocomplementOf_iff.mp hB B).mpr le_rfl)
    have hBA_disj : (B : Set ℕ) ∩ A = ∅ := by
      simpa only [coe_inf, coe_bot] using congrArg SetLike.coe hBA_orth
    have hB_ne_univ : (B : Set ℕ) ≠ Set.univ := by
      intro hBuniv
      rw [hBuniv, Set.univ_inter] at hBA_disj
      exact hA_ne_empty hBA_disj
    have hBfin : (B : Set ℕ).Finite := (B.finite_or_univ).resolve_right hB_ne_univ
    have hABfin : ((A : Set ℕ) ∪ B).Finite := hAfin.union hBfin
    let n : ℕ := hABfin.toFinset.sup id + 1
    have hn_not_mem : n ∉ (A : Set ℕ) ∪ B := by
      intro hn
      have hle : n ≤ hABfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hABfin.mem_toFinset.mpr hn)
      exact Nat.not_succ_le_self _ hle
    have hnA : n ∉ (A : Set ℕ) := fun hn ↦ hn_not_mem (Or.inl hn)
    have hnB : n ∉ (B : Set ℕ) := fun hn ↦ hn_not_mem (Or.inr hn)
    let C : FiniteOrUnivNat :=
      ⟨(B : Set ℕ) ∪ {n}, Or.inl (hBfin.union (Set.finite_singleton n))⟩
    have hCA_bot : C ⊓ A = ⊥ := by
      apply SetLike.coe_injective
      rw [coe_inf, coe_bot]
      change ((B : Set ℕ) ∪ {n}) ∩ A = ∅
      ext m
      refine ⟨?_, False.elim⟩
      rintro ⟨hmB | rfl, hmA⟩
      · have hm_empty : m ∈ (∅ : Set ℕ) := hBA_disj ▸ ⟨hmB, hmA⟩
        exact hm_empty
      · exact hnA hmA
    have hCB : (C : Set ℕ) ⊆ B :=
      (isPseudocomplementOf_iff.mp hB C).mp (isOrthogonal_iff_inf_eq_bot.mpr hCA_bot)
    exact hnB (hCB (Or.inr rfl))
  · rintro (rfl | rfl)
    · refine ⟨⊤, isPseudocomplementOf_iff.mpr fun X ↦ ?_⟩
      exact ⟨fun _ ↦ le_top, fun _ ↦ isOrthogonal_bot_right X⟩
    · refine ⟨⊥, isPseudocomplementOf_iff.mpr fun X ↦ ?_⟩
      rw [isOrthogonal_iff_inf_eq_bot, inf_top_eq, le_bot_iff]

/-- The complete `0`-distributive lattice `FiniteOrUnivNat` is not pseudocomplemented. -/
theorem not_isPseudocomplementedPoset : ¬ IsPseudocomplementedPoset FiniteOrUnivNat := by
  intro h
  let singletonZero : FiniteOrUnivNat := ⟨{0}, Or.inl (Set.finite_singleton 0)⟩
  rcases (exists_isPseudocomplementOf_iff singletonZero).mp (h singletonZero) with hbot | htop
  · have h0 : (0 : ℕ) ∈ ((⊥ : FiniteOrUnivNat) : Set ℕ) :=
      hbot ▸ Set.mem_singleton 0
    exact Set.notMem_empty 0 h0
  · have h1 : (1 : ℕ) ∈ (singletonZero : Set ℕ) := by
      rw [htop, coe_top]
      exact Set.mem_univ 1
    have h10 : (1 : ℕ) = 0 := Set.mem_singleton_iff.mp h1
    exact Nat.one_ne_zero h10

/-- The complete `0`-distributive lattice `FiniteOrUnivNat` is not completely `0`-distributive. -/
theorem not_isCompletelyZeroDistributive : ¬ IsCompletelyZeroDistributive FiniteOrUnivNat :=
  fun h ↦ not_isPseudocomplementedPoset
    (@isPseudocomplementedPoset_of_isCompletelyZeroDistributive FiniteOrUnivNat _ h)

/-- `FiniteOrUnivNat` fails the Ascending Chain Condition (witnessed by the strictly ascending
chain `n ↦ Finset.range n`). -/
theorem not_wellFoundedGT : ¬ WellFoundedGT FiniteOrUnivNat := by
  intro h
  let chain : ℕ → FiniteOrUnivNat := fun n ↦
    ⟨↑(Finset.range n), Or.inl (Finset.finite_toSet (Finset.range n))⟩
  have hlt : ∀ n : ℕ, chain n < chain (n + 1) := by
    intro n
    rw [lt_iff_le_and_ne]
    refine ⟨Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ n)), fun heq ↦ ?_⟩
    have hn : n ∈ (chain (n + 1) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [← heq] at hn
    exact Nat.lt_irrefl n (Finset.mem_range.mp (Finset.mem_coe.mp hn))
  obtain ⟨M, hM⟩ :=
    @maxSet_nonempty FiniteOrUnivNat _ h (Set.range chain) ⟨chain 0, 0, rfl⟩
  have hm : Maximal (· ∈ Set.range chain) M := mem_maxSet_iff.mp hM
  obtain ⟨n, rfl⟩ := hm.prop
  exact (hlt n).not_ge (hm.2 ⟨n + 1, rfl⟩ (hlt n).le)

end FiniteOrUnivNat

end Papers.arxiv_2610_35988
