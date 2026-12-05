module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, "Cographs and Minimum
   Diamond-Generating Edge Sets in Boolean Lattices", arXiv:2607.19048,
   https://arxiv.org/abs/2607.19048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card

/-!
# Boolean Lattice Cover Edges, Synchronous Diamond Closure, and Coordinate Projection

This module develops the foundational objects and closure machinery for cover edges of the
Boolean lattice $\mathcal{B}_X = (2^X, \subseteq)$ over an arbitrary ground type `X : Type*`:

1. **Cover edges (`BooleanLattice.CoverEdge`) and canonical Hasse/order bridges**:
   - `BooleanLattice.CoverEdge X`: cover edges $e_i(A) : A \to A \cup \{i\}$ with `base : Set X`,
     `dir : X`, and `notMem : dir ∉ base`.
   - `BooleanLattice.CoverEdge.equivCovBy` and `BooleanLattice.CoverEdge.equivHasseEdge`: bundled
     equivalences identifying `CoverEdge X` with covering pairs `{p : Set X × Set X // p.1 ⋖ p.2}`
     and with the undirected edge set `(SimpleGraph.hasse (Set X)).edgeSet` of Mathlib's Hasse
     diagram graph on `Set X`.
   - Exact finite cardinality `BooleanLattice.natCard_coverEdge`
     (`Nat.card (CoverEdge X) = Nat.card X * 2 ^ (Nat.card X - 1)`) proved via
     `BooleanLattice.CoverEdge.equivBoolMul`.
2. **Diamonds and synchronous diamond closure**:
   - `BooleanLattice.Diamond X` with `lowerHalf`, `upperHalf`, `edgeSet`, and `IsTriggered`.
   - `BooleanLattice.diamondClosureStep`, `BooleanLattice.diamondClosureRound`,
     `BooleanLattice.diamondClosure`, `BooleanLattice.IsDiamondClosed`, and
     `BooleanLattice.IsDiamondGenerating`.
   - Monotonicity, extensiveness, idempotence, equivalence with the intersection of all
     diamond-closed supersets (`BooleanLattice.diamondClosure_eq_sInter_isDiamondClosed`), and
     finite-round stabilization (`BooleanLattice.exists_diamondClosureRound_eq_diamondClosure`).
3. **Coordinate projection**:
   - `BooleanLattice.CoverEdge.restrict` and `BooleanLattice.coordProj` projecting cover edges in
     directions `i ∈ Y` onto $\mathcal{B}_Y$ via $A \mapsto A \cap Y$.
   - Projection invariance of diamond closure
     (`BooleanLattice.coordProj_diamondClosure_subset`) and generation inheritance
     (`BooleanLattice.IsDiamondGenerating.coordProj`).

## Main declarations

* `BooleanLattice.CoverEdge`, `BooleanLattice.CoverEdge.target`,
  `BooleanLattice.CoverEdge.equivCovBy`, `BooleanLattice.CoverEdge.equivHasseEdge`,
  `BooleanLattice.natCard_coverEdge`, `BooleanLattice.card_lt_natCard_coverEdge`
* `BooleanLattice.Diamond`, `BooleanLattice.Diamond.lowerHalf`,
  `BooleanLattice.Diamond.upperHalf`, `BooleanLattice.Diamond.edgeSet`,
  `BooleanLattice.Diamond.IsTriggered`
* `BooleanLattice.diamondClosureStep`, `BooleanLattice.diamondClosureRound`,
  `BooleanLattice.diamondClosure`, `BooleanLattice.IsDiamondClosed`,
  `BooleanLattice.IsDiamondGenerating`
* `BooleanLattice.diamondClosure_eq_sInter_isDiamondClosed`,
  `BooleanLattice.exists_diamondClosureRound_eq_diamondClosure`
* `BooleanLattice.CoverEdge.restrict`, `BooleanLattice.coordProj`,
  `BooleanLattice.coordProj_diamondClosure_subset`,
  `BooleanLattice.IsDiamondGenerating.coordProj`

## Source correspondence

Formalizes Section 2 of `arXiv:2607.19048v1` (`diamond_arxiv_v1.tex`):
* : `BooleanLattice.diamondClosureStep`,
  `BooleanLattice.diamondClosureRound`, `BooleanLattice.diamondClosure`,
  `BooleanLattice.IsDiamondClosed`, `BooleanLattice.IsDiamondGenerating`,
  `BooleanLattice.isDiamondClosed_diamondClosure`,
  `BooleanLattice.diamondClosure_eq_sInter_isDiamondClosed`,
  `BooleanLattice.exists_diamondClosureRound_eq_diamondClosure`.
* : `BooleanLattice.CoverEdge.restrict`, `BooleanLattice.coordProj`,
  `BooleanLattice.coordProj_diamondClosure_subset`,
  `BooleanLattice.IsDiamondGenerating.coordProj`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set

namespace BooleanLattice

/-! ### Cover edges of the Boolean lattice and Hasse diagram bridges -/

/-- A directed cover edge $e_i(A) : A \to A \cup \{i\}$ in the Boolean lattice
$\mathcal{B}_X = (2^X, \subseteq)$, determined by its lower endpoint `base : Set X` and
coordinate direction `dir : X` with `dir ∉ base`. -/
@[ext]
structure CoverEdge (X : Type*) where
  /-- Lower endpoint $A \subseteq X \setminus \{i\}$. -/
  base : Set X
  /-- Coordinate direction $i \in X$. -/
  dir : X
  /-- Non-membership $i \notin A$ ensuring $A \subsetneq A \cup \{i\}$. -/
  notMem : dir ∉ base

namespace CoverEdge

section Basic

variable {X : Type*}

/-- The upper endpoint $A \cup \{i\}$ of the cover edge $e_i(A)$. -/
def target (e : CoverEdge X) : Set X := insert e.dir e.base

/-- Definitional expansion of `BooleanLattice.CoverEdge.target`. -/
lemma target_def (e : CoverEdge X) : e.target = insert e.dir e.base := rfl

/-- The coordinate direction of a cover edge belongs to its upper endpoint. -/
theorem dir_mem_target (e : CoverEdge X) : e.dir ∈ e.target := mem_insert _ _

@[simp]
theorem subset_target (e : CoverEdge X) : e.base ⊆ e.target := subset_insert _ _

@[simp]
theorem mem_target_iff (e : CoverEdge X) {x : X} : x ∈ e.target ↔ x = e.dir ∨ x ∈ e.base :=
  Iff.rfl

@[simp]
theorem sdiff_singleton_target (e : CoverEdge X) : e.target \ {e.dir} = e.base := by
  ext x
  simp only [mem_sdiff, mem_target_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | hxb, hne⟩
    · exact (hne rfl).elim
    · exact hxb
  · intro hxb
    exact ⟨Or.inr hxb, fun heq ↦ e.notMem (heq ▸ hxb)⟩

/-- Every cover edge $e_i(A)$ represents a genuine order covering relation $A \lessdot A \cup \{i\}$
in $(2^X, \subseteq)$. -/
theorem base_covBy_target (e : CoverEdge X) : e.base ⋖ e.target := Set.covBy_insert e.notMem

/-- Every cover edge determines an adjacency in `SimpleGraph.hasse (Set X)`. -/
theorem hasse_adj (e : CoverEdge X) : (SimpleGraph.hasse (Set X)).Adj e.base e.target :=
  Or.inl e.base_covBy_target

/-- The undirected Hasse-diagram edge in `SimpleGraph.hasse (Set X)` corresponding to `e`. -/
def sym2Edge (e : CoverEdge X) : (SimpleGraph.hasse (Set X)).edgeSet :=
  ⟨s(e.base, e.target), e.hasse_adj⟩

@[simp]
theorem sym2Edge_val (e : CoverEdge X) : (e.sym2Edge : Sym2 (Set X)) = s(e.base, e.target) := rfl

/-- Two cover edges with the same lower and upper endpoints are equal. -/
theorem ext_of_base_target {e₁ e₂ : CoverEdge X} (hbase : e₁.base = e₂.base)
    (htarget : e₁.target = e₂.target) : e₁ = e₂ := by
  have hdir : e₁.dir = e₂.dir := by
    have hm : e₁.dir ∈ e₂.target := htarget ▸ e₁.dir_mem_target
    rcases hm with h | h
    · exact h
    · exact (e₁.notMem (hbase ▸ h)).elim
  exact CoverEdge.ext hbase hdir

end Basic

/-- Bundled equivalence between `CoverEdge X` and covering pairs in `Set X`. -/
noncomputable def equivCovBy (X : Type*) : CoverEdge X ≃ {p : Set X × Set X // p.1 ⋖ p.2} where
  toFun e := ⟨(e.base, e.target), e.base_covBy_target⟩
  invFun p :=
    let h := CovBy.exists_set_insert p.2
    ⟨p.1.1, Classical.choose h, (Classical.choose_spec h).1⟩
  left_inv e := by
    refine ext_of_base_target rfl ?_
    change insert (Classical.choose (CovBy.exists_set_insert e.base_covBy_target)) e.base = e.target
    exact (Classical.choose_spec (CovBy.exists_set_insert e.base_covBy_target)).2
  right_inv p := by
    refine Subtype.ext (Prod.ext rfl ?_)
    exact (Classical.choose_spec (CovBy.exists_set_insert p.2)).2

@[simp]
theorem equivCovBy_apply_base {X : Type*} (e : CoverEdge X) :
    (equivCovBy X e).1.1 = e.base := rfl

@[simp]
theorem equivCovBy_apply_target {X : Type*} (e : CoverEdge X) :
    (equivCovBy X e).1.2 = e.target := rfl

@[simp]
theorem equivCovBy_symm_apply_base {X : Type*} (p : {p : Set X × Set X // p.1 ⋖ p.2}) :
    ((equivCovBy X).symm p).base = p.1.1 := rfl

@[simp]
theorem equivCovBy_symm_apply_target {X : Type*} (p : {p : Set X × Set X // p.1 ⋖ p.2}) :
    ((equivCovBy X).symm p).target = p.1.2 :=
  (Classical.choose_spec (CovBy.exists_set_insert p.2)).2

/-- `CoverEdge.sym2Edge` maps cover edges bijectively onto edges of `SimpleGraph.hasse (Set X)`. -/
theorem sym2Edge_bijective (X : Type*) :
    Bijective (sym2Edge (X := X)) := by
  refine ⟨fun e₁ e₂ heq ↦ ?_, fun x ↦ ?_⟩
  · have hsym : s(e₁.base, e₁.target) = s(e₂.base, e₂.target) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨hb, ht⟩ | ⟨hbt, htb⟩
    · exact ext_of_base_target hb ht
    · exact (asymm e₁.base_covBy_target (hbt ▸ htb ▸ e₂.base_covBy_target)).elim
  · rcases x with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ A B =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.hasse_adj] at hz
      rcases hz with hAB | hBA
      · refine ⟨(equivCovBy X).symm ⟨(A, B), hAB⟩, Subtype.ext ?_⟩
        rw [sym2Edge_val, equivCovBy_symm_apply_base, equivCovBy_symm_apply_target]
      · refine ⟨(equivCovBy X).symm ⟨(B, A), hBA⟩, Subtype.ext ?_⟩
        rw [sym2Edge_val, equivCovBy_symm_apply_base, equivCovBy_symm_apply_target,
          Sym2.eq_swap]

/-- Bundled equivalence between `CoverEdge X` and the undirected edge set of
`SimpleGraph.hasse (Set X)`. -/
noncomputable def equivHasseEdge (X : Type*) :
    CoverEdge X ≃ (SimpleGraph.hasse (Set X)).edgeSet :=
  Equiv.ofBijective sym2Edge (sym2Edge_bijective X)

@[simp]
theorem equivHasseEdge_apply {X : Type*} (e : CoverEdge X) :
    (equivHasseEdge X e : Sym2 (Set X)) = s(e.base, e.target) := rfl

/-- Doubling `CoverEdge X` corresponds bijectively to `X × Set X` by pairing each direction `i`
with either `A` (false) or `A ∪ {i}` (true). -/
noncomputable def equivBoolMul (X : Type*) : Bool × CoverEdge X ≃ X × Set X where
  toFun
    | (false, e) => (e.dir, e.base)
    | (true, e) => (e.dir, e.target)
  invFun p := by
    classical
    exact if hp : p.1 ∈ p.2 then
      (true, ⟨p.2 \ {p.1}, p.1, fun h ↦ h.2 rfl⟩)
    else
      (false, ⟨p.2, p.1, hp⟩)
  left_inv x := by
    classical
    rcases x with ⟨b, e⟩
    cases b
    · simp [e.notMem]
    · simp only [target, mem_insert_iff, true_or, ↓reduceDIte, Prod.mk.injEq, true_and]
      refine CoverEdge.ext ?_ rfl
      simpa only [← target_def] using e.sdiff_singleton_target
  right_inv p := by
    classical
    by_cases hp : p.1 ∈ p.2
    · simp [hp, target]
    · simp [hp]

@[simp]
theorem equivBoolMul_apply_false {X : Type*} (e : CoverEdge X) :
    equivBoolMul X (false, e) = (e.dir, e.base) := rfl

@[simp]
theorem equivBoolMul_apply_true {X : Type*} (e : CoverEdge X) :
    equivBoolMul X (true, e) = (e.dir, e.target) := rfl

/-- Finiteness of `CoverEdge X` when the ground type `X` is finite. -/
instance instFinite {X : Type*} [Finite X] : Finite (CoverEdge X) := by
  have : Finite (Bool × CoverEdge X) := Finite.of_equiv (X × Set X) (equivBoolMul X).symm
  exact Finite.of_injective (fun e ↦ (false, e)) fun _ _ h ↦ (Prod.mk.inj h).2

end CoverEdge

/-- Twice the number of cover edges in $\mathcal{B}_X$ equals $|X| \cdot 2^{|X|}$. -/
theorem two_mul_natCard_coverEdge (X : Type*) [Finite X] :
    2 * Nat.card (CoverEdge X) = Nat.card X * 2 ^ Nat.card X := by
  have hcongr := Nat.card_congr (CoverEdge.equivBoolMul X)
  have hbool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_prod, Nat.card_prod, hbool] at hcongr
  have hset : Nat.card (Set X) = 2 ^ Nat.card X := by
    rw [← Set.ncard_univ (Set X), ← Set.powerset_univ, Set.ncard_powerset, Set.ncard_univ]
  rwa [hset] at hcongr

/-- Exact cardinality of the cover edge set of $\mathcal{B}_X$:
$|E(\mathcal{B}_X)| = |X| \cdot 2^{|X|-1}$ for every finite type `X`. -/
theorem natCard_coverEdge (X : Type*) [Finite X] :
    Nat.card (CoverEdge X) = Nat.card X * 2 ^ (Nat.card X - 1) := by
  by_cases hne : Nonempty X
  · have hpos : 0 < Nat.card X := Nat.card_pos
    have h2 := two_mul_natCard_coverEdge X
    have hpow : 2 ^ Nat.card X = 2 ^ (Nat.card X - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    rw [hpow] at h2
    have hmul : 2 * Nat.card (CoverEdge X) = 2 * (Nat.card X * 2 ^ (Nat.card X - 1)) := by
      calc
        2 * Nat.card (CoverEdge X) = Nat.card X * (2 ^ (Nat.card X - 1) * 2) := h2
        _ = 2 * (Nat.card X * 2 ^ (Nat.card X - 1)) := by
          rw [mul_comm (2 ^ (Nat.card X - 1)) 2, Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  · have hempty : IsEmpty X := not_nonempty_iff.mp hne
    have hce : IsEmpty (CoverEdge X) := ⟨fun e ↦ hempty.false e.dir⟩
    simp [Nat.card_of_isEmpty]

/-- For every finite nontrivial type `X` (`|X| ≥ 2`), the Boolean lattice $\mathcal{B}_X$ has
strictly more cover edges than vertices in `X`. -/
theorem card_lt_natCard_coverEdge (X : Type*) [Finite X] [Nontrivial X] :
    Nat.card X < Nat.card (CoverEdge X) := by
  rw [natCard_coverEdge]
  have hpos : 0 < Nat.card X := Nat.card_pos
  have htwo : 2 ≤ Nat.card X := by
    let _ : Fintype X := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hpow_ge : 2 ≤ 2 ^ (Nat.card X - 1) := by
    have hexp : 1 ≤ Nat.card X - 1 := by omega
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (Nat.card X - 1) := Nat.pow_le_pow_right (by omega) hexp
  calc
    Nat.card X = Nat.card X * 1 := (Nat.mul_one _).symm
    _ < Nat.card X * 2 ^ (Nat.card X - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-! ### Diamonds in the Boolean lattice -/

/-- A square diamond face in $\mathcal{B}_X$, specified by a bottom subset $A \subseteq X$ and
two distinct directions $i, j \in X \setminus A$. -/
@[ext]
structure Diamond (X : Type*) where
  /-- Bottom vertex $A$ of the diamond. -/
  base : Set X
  /-- First coordinate direction $i \notin A$. -/
  fst : X
  /-- Second coordinate direction $j \notin A$. -/
  snd : X
  /-- Non-membership $i \notin A$. -/
  fst_notMem : fst ∉ base
  /-- Non-membership $j \notin A$. -/
  snd_notMem : snd ∉ base
  /-- Distinctness $i \neq j$. -/
  ne : fst ≠ snd

namespace Diamond

variable {X : Type*} (d : Diamond X)

/-- Lower first edge $e_i(A)$ of a diamond. -/
def lowerFst : CoverEdge X := ⟨d.base, d.fst, d.fst_notMem⟩

/-- Lower second edge $e_j(A)$ of a diamond. -/
def lowerSnd : CoverEdge X := ⟨d.base, d.snd, d.snd_notMem⟩

/-- Upper first edge $e_i(A \cup \{j\})$ of a diamond. -/
def upperFst : CoverEdge X :=
  ⟨insert d.snd d.base, d.fst, fun h ↦ h.elim d.ne d.fst_notMem⟩

/-- Upper second edge $e_j(A \cup \{i\})$ of a diamond. -/
def upperSnd : CoverEdge X :=
  ⟨insert d.fst d.base, d.snd, fun h ↦ h.elim d.ne.symm d.snd_notMem⟩

@[simp] theorem lowerFst_base : d.lowerFst.base = d.base := rfl
@[simp] theorem lowerFst_dir : d.lowerFst.dir = d.fst := rfl
@[simp] theorem lowerSnd_base : d.lowerSnd.base = d.base := rfl
@[simp] theorem lowerSnd_dir : d.lowerSnd.dir = d.snd := rfl
@[simp] theorem upperFst_base : d.upperFst.base = insert d.snd d.base := rfl
@[simp] theorem upperFst_dir : d.upperFst.dir = d.fst := rfl
@[simp] theorem upperSnd_base : d.upperSnd.base = insert d.fst d.base := rfl
@[simp] theorem upperSnd_dir : d.upperSnd.dir = d.snd := rfl

/-- The lower half $L(A; i, j) = \{e_i(A), e_j(A)\}$ of a diamond. -/
def lowerHalf : Set (CoverEdge X) := {d.lowerFst, d.lowerSnd}

/-- The upper half $U(A; i, j) = \{e_i(A \cup \{j\}), e_j(A \cup \{i\})\}$ of a diamond. -/
def upperHalf : Set (CoverEdge X) := {d.upperFst, d.upperSnd}

/-- The four cover edges $L(A; i, j) \cup U(A; i, j)$ forming the boundary of the diamond. -/
def edgeSet : Set (CoverEdge X) := d.lowerHalf ∪ d.upperHalf

/-- A diamond is *triggered* by a set of cover edges `S` when `S` contains either its lower half
or its upper half. -/
def IsTriggered (d : Diamond X) (S : Set (CoverEdge X)) : Prop :=
  d.lowerHalf ⊆ S ∨ d.upperHalf ⊆ S

/-- Definitional expansion of `BooleanLattice.Diamond.lowerHalf`. -/
lemma lowerHalf_def : d.lowerHalf = {d.lowerFst, d.lowerSnd} := rfl

/-- Definitional expansion of `BooleanLattice.Diamond.upperHalf`. -/
lemma upperHalf_def : d.upperHalf = {d.upperFst, d.upperSnd} := rfl

/-- Definitional expansion of `BooleanLattice.Diamond.edgeSet`. -/
lemma edgeSet_def : d.edgeSet = d.lowerHalf ∪ d.upperHalf := rfl

/-- Definitional expansion of `BooleanLattice.Diamond.IsTriggered`. -/
lemma isTriggered_def (S : Set (CoverEdge X)) :
    d.IsTriggered S = (d.lowerHalf ⊆ S ∨ d.upperHalf ⊆ S) := rfl

/-- Equivalence unfolding `BooleanLattice.Diamond.IsTriggered`. -/
@[grind =]
theorem isTriggered_iff (S : Set (CoverEdge X)) :
    d.IsTriggered S ↔ d.lowerHalf ⊆ S ∨ d.upperHalf ⊆ S := Iff.rfl

/-- The lower half of a diamond is contained in its four-edge boundary. -/
theorem lowerHalf_subset_edgeSet : d.lowerHalf ⊆ d.edgeSet := subset_union_left

/-- The upper half of a diamond is contained in its four-edge boundary. -/
theorem upperHalf_subset_edgeSet : d.upperHalf ⊆ d.edgeSet := subset_union_right

/-- The lower first edge belongs to the lower half of `d`. -/
theorem lowerFst_mem_lowerHalf : d.lowerFst ∈ d.lowerHalf := mem_insert _ _

/-- The lower second edge belongs to the lower half of `d`. -/
theorem lowerSnd_mem_lowerHalf : d.lowerSnd ∈ d.lowerHalf := Or.inr rfl

/-- The upper first edge belongs to the upper half of `d`. -/
theorem upperFst_mem_upperHalf : d.upperFst ∈ d.upperHalf := mem_insert _ _

/-- The upper second edge belongs to the upper half of `d`. -/
theorem upperSnd_mem_upperHalf : d.upperSnd ∈ d.upperHalf := Or.inr rfl

/-- The lower first edge belongs to the four-edge boundary of `d`. -/
theorem lowerFst_mem_edgeSet : d.lowerFst ∈ d.edgeSet :=
  d.lowerHalf_subset_edgeSet d.lowerFst_mem_lowerHalf

/-- The lower second edge belongs to the four-edge boundary of `d`. -/
theorem lowerSnd_mem_edgeSet : d.lowerSnd ∈ d.edgeSet :=
  d.lowerHalf_subset_edgeSet d.lowerSnd_mem_lowerHalf

/-- The upper first edge belongs to the four-edge boundary of `d`. -/
theorem upperFst_mem_edgeSet : d.upperFst ∈ d.edgeSet :=
  d.upperHalf_subset_edgeSet d.upperFst_mem_upperHalf

/-- The upper second edge belongs to the four-edge boundary of `d`. -/
theorem upperSnd_mem_edgeSet : d.upperSnd ∈ d.edgeSet :=
  d.upperHalf_subset_edgeSet d.upperSnd_mem_upperHalf

/-- Any edge of a diamond has direction either `d.fst` or `d.snd`. -/
theorem dir_eq_fst_or_snd {e : CoverEdge X} (he : e ∈ d.edgeSet) :
    e.dir = d.fst ∨ e.dir = d.snd := by
  rcases he with (h | h) | (h | h)
  · left; exact congrArg CoverEdge.dir h
  · right; exact congrArg CoverEdge.dir h
  · left; exact congrArg CoverEdge.dir h
  · right; exact congrArg CoverEdge.dir h

/-- Triggering of a diamond is monotone under set inclusion. -/
theorem IsTriggered.mono {d : Diamond X} {S T : Set (CoverEdge X)} (hST : S ⊆ T)
    (h : d.IsTriggered S) : d.IsTriggered T :=
  h.imp (fun hL ↦ hL.trans hST) (fun hU ↦ hU.trans hST)

/-- Symmetry swapping the two coordinate directions `fst` and `snd` of a diamond. -/
def symm (d : Diamond X) : Diamond X where
  base := d.base
  fst := d.snd
  snd := d.fst
  fst_notMem := d.snd_notMem
  snd_notMem := d.fst_notMem
  ne := d.ne.symm

@[simp] theorem symm_symm : d.symm.symm = d := by ext <;> rfl
@[simp] theorem lowerFst_symm : d.symm.lowerFst = d.lowerSnd := rfl
@[simp] theorem lowerSnd_symm : d.symm.lowerSnd = d.lowerFst := rfl
@[simp] theorem upperFst_symm : d.symm.upperFst = d.upperSnd := rfl
@[simp] theorem upperSnd_symm : d.symm.upperSnd = d.upperFst := rfl

@[simp]
theorem lowerHalf_symm : d.symm.lowerHalf = d.lowerHalf := by
  simp only [lowerHalf_def, lowerFst_symm, lowerSnd_symm, pair_comm]

@[simp]
theorem upperHalf_symm : d.symm.upperHalf = d.upperHalf := by
  simp only [upperHalf_def, upperFst_symm, upperSnd_symm, pair_comm]

@[simp]
theorem edgeSet_symm : d.symm.edgeSet = d.edgeSet := by
  simp only [edgeSet_def, lowerHalf_symm, upperHalf_symm]

@[simp]
theorem isTriggered_symm (S : Set (CoverEdge X)) : d.symm.IsTriggered S ↔ d.IsTriggered S := by
  simp only [isTriggered_iff, lowerHalf_symm, upperHalf_symm]

end Diamond

/-! ### Synchronous diamond closure -/

section Closure

variable {X : Type*}

/-- One synchronous diamond-completion round $S \mapsto S^{(1)}$: adds all four cover edges of
every diamond whose lower half or upper half lies in `S`. -/
def diamondClosureStep (S : Set (CoverEdge X)) : Set (CoverEdge X) :=
  S ∪ {e : CoverEdge X | ∃ d : Diamond X, d.IsTriggered S ∧ e ∈ d.edgeSet}

/-- Iterated synchronous diamond completion rounds $S^{(t)}$ starting from $S^{(0)} = S$. -/
def diamondClosureRound : ℕ → Set (CoverEdge X) → Set (CoverEdge X)
  | 0, S => S
  | t + 1, S => diamondClosureStep (diamondClosureRound t S)

/-- The diamond closure $\mathrm{cl}_{\diamond, X}(S) = \bigcup_{t \ge 0} S^{(t)}$. -/
def diamondClosure (S : Set (CoverEdge X)) : Set (CoverEdge X) :=
  ⋃ t : ℕ, diamondClosureRound t S

/-- A set `S : Set (CoverEdge X)` is *diamond-closed* if every triggered diamond already has all
four edges in `S`. -/
def IsDiamondClosed (S : Set (CoverEdge X)) : Prop :=
  ∀ d : Diamond X, d.IsTriggered S → d.edgeSet ⊆ S

/-- A set `S : Set (CoverEdge X)` *diamond-generates* $\mathcal{B}_X$ if
$\mathrm{cl}_{\diamond, X}(S) = E(\mathcal{B}_X)$. -/
def IsDiamondGenerating (S : Set (CoverEdge X)) : Prop :=
  diamondClosure S = Set.univ

/-- Definitional expansion of `BooleanLattice.diamondClosureStep`. -/
lemma diamondClosureStep_def (S : Set (CoverEdge X)) :
    diamondClosureStep S = S ∪ {e | ∃ d : Diamond X, d.IsTriggered S ∧ e ∈ d.edgeSet} := rfl

/-- Definitional expansion of `BooleanLattice.diamondClosure`. -/
lemma diamondClosure_def (S : Set (CoverEdge X)) :
    diamondClosure S = ⋃ t : ℕ, diamondClosureRound t S := rfl

/-- Definitional expansion of `BooleanLattice.IsDiamondClosed`. -/
lemma isDiamondClosed_def (S : Set (CoverEdge X)) :
    IsDiamondClosed S = ∀ d : Diamond X, d.IsTriggered S → d.edgeSet ⊆ S := rfl

/-- Definitional expansion of `BooleanLattice.IsDiamondGenerating`. -/
lemma isDiamondGenerating_def (S : Set (CoverEdge X)) :
    IsDiamondGenerating S = (diamondClosure S = Set.univ) := rfl

/-- Equivalence unfolding `BooleanLattice.IsDiamondClosed`. -/
@[grind =]
theorem isDiamondClosed_iff {S : Set (CoverEdge X)} :
    IsDiamondClosed S ↔ ∀ d : Diamond X, d.IsTriggered S → d.edgeSet ⊆ S := Iff.rfl

/-- Equivalence unfolding `BooleanLattice.IsDiamondGenerating`. -/
@[grind =]
theorem isDiamondGenerating_iff {S : Set (CoverEdge X)} :
    IsDiamondGenerating S ↔ diamondClosure S = Set.univ := Iff.rfl

@[simp]
theorem diamondClosureRound_zero (S : Set (CoverEdge X)) :
    diamondClosureRound 0 S = S := rfl

@[simp]
theorem diamondClosureRound_succ (t : ℕ) (S : Set (CoverEdge X)) :
    diamondClosureRound (t + 1) S = diamondClosureStep (diamondClosureRound t S) := rfl

theorem mem_diamondClosureStep_iff {S : Set (CoverEdge X)} {e : CoverEdge X} :
    e ∈ diamondClosureStep S ↔ e ∈ S ∨ ∃ d : Diamond X, d.IsTriggered S ∧ e ∈ d.edgeSet := Iff.rfl

/-- Every set of cover edges is contained in its one-step diamond completion. -/
theorem subset_diamondClosureStep (S : Set (CoverEdge X)) : S ⊆ diamondClosureStep S :=
  subset_union_left

/-- One-step synchronous diamond completion is monotone under set inclusion. -/
theorem diamondClosureStep_mono {S T : Set (CoverEdge X)} (h : S ⊆ T) :
    diamondClosureStep S ⊆ diamondClosureStep T := by
  rintro e (he | ⟨d, hd, hed⟩)
  · exact Or.inl (h he)
  · exact Or.inr ⟨d, hd.mono h, hed⟩

theorem diamondClosureStep_eq_self_iff {S : Set (CoverEdge X)} :
    diamondClosureStep S = S ↔ IsDiamondClosed S := by
  refine ⟨fun heq d hd e he ↦ ?_,
    fun hC ↦ Subset.antisymm (fun e he ↦ ?_) (subset_diamondClosureStep S)⟩
  · have hmem : e ∈ diamondClosureStep S := Or.inr ⟨d, hd, he⟩
    rwa [heq] at hmem
  · rcases he with he | ⟨d, hd, hed⟩
    · exact he
    · exact hC d hd hed

/-- Each round of synchronous diamond closure is monotone with respect to the seed set. -/
theorem diamondClosureRound_mono_set {S T : Set (CoverEdge X)} (h : S ⊆ T) :
    ∀ t : ℕ, diamondClosureRound t S ⊆ diamondClosureRound t T
  | 0 => h
  | t + 1 => diamondClosureStep_mono (diamondClosureRound_mono_set h t)

/-- Successive rounds of synchronous diamond closure form an increasing chain. -/
theorem subset_diamondClosureRound_succ (t : ℕ) (S : Set (CoverEdge X)) :
    diamondClosureRound t S ⊆ diamondClosureRound (t + 1) S :=
  subset_diamondClosureStep _

/-- The synchronous diamond-closure sequence $t \mapsto S^{(t)}$ is monotone in `t : ℕ`. -/
theorem diamondClosureRound_mono_nat (S : Set (CoverEdge X)) :
    Monotone (fun t ↦ diamondClosureRound t S) := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans (subset_diamondClosureRound_succ m S)

/-- The seed set `S` is contained in every closure round `diamondClosureRound t S`. -/
theorem subset_diamondClosureRound (t : ℕ) (S : Set (CoverEdge X)) :
    S ⊆ diamondClosureRound t S :=
  (diamondClosureRound_mono_nat S (Nat.zero_le t)).trans_eq' (diamondClosureRound_zero S)

theorem mem_diamondClosure_iff {S : Set (CoverEdge X)} {e : CoverEdge X} :
    e ∈ diamondClosure S ↔ ∃ t : ℕ, e ∈ diamondClosureRound t S :=
  mem_iUnion

/-- Every finite closure round `diamondClosureRound t S` is contained in `diamondClosure S`. -/
theorem diamondClosureRound_subset_diamondClosure (t : ℕ) (S : Set (CoverEdge X)) :
    diamondClosureRound t S ⊆ diamondClosure S :=
  subset_iUnion (fun k ↦ diamondClosureRound k S) t

/-- The seed set `S` is contained in its diamond closure. -/
theorem subset_diamondClosure (S : Set (CoverEdge X)) : S ⊆ diamondClosure S :=
  diamondClosureRound_subset_diamondClosure 0 S

/-- Diamond closure is monotone under set inclusion. -/
theorem diamondClosure_mono {S T : Set (CoverEdge X)} (h : S ⊆ T) :
    diamondClosure S ⊆ diamondClosure T :=
  iUnion_mono fun t ↦ diamondClosureRound_mono_set h t

/-- If one synchronous completion step leaves `S` fixed, then `diamondClosure S = S`. -/
theorem diamondClosure_eq_self_of_step_eq {S : Set (CoverEdge X)}
    (hstep : diamondClosureStep S = S) : diamondClosure S = S := by
  have hround : ∀ t : ℕ, diamondClosureRound t S = S := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [diamondClosureRound_succ, ih, hstep]
  apply Subset.antisymm _ (subset_diamondClosure S)
  intro e he
  obtain ⟨t, ht⟩ := mem_diamondClosure_iff.mp he
  rwa [hround t] at ht

/-- Every diamond-closed set equals its own diamond closure. -/
theorem diamondClosure_eq_self_of_isDiamondClosed {S : Set (CoverEdge X)}
    (hC : IsDiamondClosed S) : diamondClosure S = S :=
  diamondClosure_eq_self_of_step_eq (diamondClosureStep_eq_self_iff.mpr hC)

/-- A finite-round diamond closure $\mathrm{cl}_{\diamond, X}(S)$ is always diamond-closed. -/
theorem isDiamondClosed_diamondClosure (S : Set (CoverEdge X)) :
    IsDiamondClosed (diamondClosure S) := by
  intro d hd
  have hround : ∃ t : ℕ, d.IsTriggered (diamondClosureRound t S) := by
    rcases hd with hL | hU
    · obtain ⟨t₁, ht₁⟩ := mem_diamondClosure_iff.mp (hL d.lowerFst_mem_lowerHalf)
      obtain ⟨t₂, ht₂⟩ := mem_diamondClosure_iff.mp (hL d.lowerSnd_mem_lowerHalf)
      refine ⟨max t₁ t₂, Or.inl ?_⟩
      rintro e (rfl | rfl)
      · exact diamondClosureRound_mono_nat S (le_max_left t₁ t₂) ht₁
      · exact diamondClosureRound_mono_nat S (le_max_right t₁ t₂) ht₂
    · obtain ⟨t₁, ht₁⟩ := mem_diamondClosure_iff.mp (hU d.upperFst_mem_upperHalf)
      obtain ⟨t₂, ht₂⟩ := mem_diamondClosure_iff.mp (hU d.upperSnd_mem_upperHalf)
      refine ⟨max t₁ t₂, Or.inr ?_⟩
      rintro e (rfl | rfl)
      · exact diamondClosureRound_mono_nat S (le_max_left t₁ t₂) ht₁
      · exact diamondClosureRound_mono_nat S (le_max_right t₁ t₂) ht₂
  obtain ⟨t, ht⟩ := hround
  intro e he
  exact diamondClosureRound_subset_diamondClosure (t + 1) S (Or.inr ⟨d, ht, he⟩)

@[simp]
theorem diamondClosure_idem (S : Set (CoverEdge X)) :
    diamondClosure (diamondClosure S) = diamondClosure S :=
  diamondClosure_eq_self_of_isDiamondClosed (isDiamondClosed_diamondClosure S)

/-- If `S ⊆ T` and `T` is diamond-closed, then `diamondClosure S ⊆ T`. -/
theorem diamondClosure_subset_of_isDiamondClosed {S T : Set (CoverEdge X)}
    (hST : S ⊆ T) (hT : IsDiamondClosed T) : diamondClosure S ⊆ T :=
  (diamondClosure_mono hST).trans_eq (diamondClosure_eq_self_of_isDiamondClosed hT)

/-- The diamond closure $\mathrm{cl}_{\diamond, X}(S)$ is the smallest diamond-closed set
containing `S`. -/
theorem diamondClosure_eq_sInter_isDiamondClosed (S : Set (CoverEdge X)) :
    diamondClosure S = ⋂₀ {T : Set (CoverEdge X) | S ⊆ T ∧ IsDiamondClosed T} :=
  Subset.antisymm
    (subset_sInter fun _ ⟨hST, hT⟩ ↦ diamondClosure_subset_of_isDiamondClosed hST hT)
    (sInter_subset_of_mem ⟨subset_diamondClosure S, isDiamondClosed_diamondClosure S⟩)

@[simp]
theorem isDiamondGenerating_univ : IsDiamondGenerating (Set.univ : Set (CoverEdge X)) := by
  rw [isDiamondGenerating_iff]
  exact eq_univ_of_forall fun e ↦ subset_diamondClosure Set.univ (mem_univ e)

/-- Any superset of a diamond-generating set is diamond-generating. -/
theorem IsDiamondGenerating.mono {S T : Set (CoverEdge X)} (hST : S ⊆ T)
    (hS : IsDiamondGenerating S) : IsDiamondGenerating T := by
  rw [isDiamondGenerating_iff] at hS ⊢
  exact eq_univ_of_forall fun e ↦ diamondClosure_mono hST (hS ▸ mem_univ e)

/-- If a diamond-generating set `S` is contained in `diamondClosure T`, then `T` is
diamond-generating. -/
theorem IsDiamondGenerating.of_diamondClosure_subset {S T : Set (CoverEdge X)}
    (h : S ⊆ diamondClosure T) (hS : IsDiamondGenerating S) : IsDiamondGenerating T := by
  rw [isDiamondGenerating_iff] at hS ⊢
  have hsub : diamondClosure S ⊆ diamondClosure T :=
    (diamondClosure_mono h).trans_eq (diamondClosure_idem T)
  exact eq_univ_of_forall fun e ↦ hsub (hS ▸ mem_univ e)

/-- On a finite ground type `X`, the synchronous diamond-closure sequence stabilizes in finitely
many rounds. -/
theorem exists_diamondClosureRound_eq_diamondClosure [Finite X] (S : Set (CoverEdge X)) :
    ∃ t : ℕ,
      diamondClosureRound t S = diamondClosure S ∧
        diamondClosureRound (t + 1) S = diamondClosureRound t S := by
  classical
  have hfinite : (diamondClosure S).Finite := Set.toFinite _
  have hmem : ∀ e ∈ hfinite.toFinset, ∃ t : ℕ, e ∈ diamondClosureRound t S :=
    fun e he ↦ mem_diamondClosure_iff.mp (hfinite.mem_toFinset.mp he)
  choose idx hidx using hmem
  let t : ℕ := hfinite.toFinset.sup fun e ↦ if he : e ∈ hfinite.toFinset then idx e he else 0
  have hround_eq : diamondClosureRound t S = diamondClosure S := by
    refine Subset.antisymm (diamondClosureRound_subset_diamondClosure t S) fun e he ↦ ?_
    have hefin : e ∈ hfinite.toFinset := hfinite.mem_toFinset.mpr he
    have hle : idx e hefin ≤ t := by
      have := Finset.le_sup (f := fun x ↦ if hx : x ∈ hfinite.toFinset then idx x hx else 0) hefin
      simpa only [hefin, ↓reduceDIte] using this
    exact diamondClosureRound_mono_nat S hle (hidx e hefin)
  refine ⟨t, hround_eq, ?_⟩
  apply Subset.antisymm _ (subset_diamondClosureRound_succ t S)
  exact (diamondClosureRound_subset_diamondClosure (t + 1) S).trans_eq hround_eq.symm

end Closure

/-! ### Coordinate projection -/

section Projection

variable {X : Type*}

/-- Restrict a cover edge `e : CoverEdge X` whose direction lies in `Y` to a cover edge of
$\mathcal{B}_Y$ via $e_i(A) \mapsto e_i(A \cap Y)$. -/
def CoverEdge.restrict (e : CoverEdge X) {Y : Set X} (he : e.dir ∈ Y) : CoverEdge Y where
  base := Subtype.val ⁻¹' e.base
  dir := ⟨e.dir, he⟩
  notMem := e.notMem

@[simp] theorem CoverEdge.restrict_base (e : CoverEdge X) {Y : Set X} (he : e.dir ∈ Y) :
    (e.restrict he).base = Subtype.val ⁻¹' e.base := rfl

@[simp] theorem CoverEdge.restrict_dir (e : CoverEdge X) {Y : Set X} (he : e.dir ∈ Y) :
    (e.restrict he).dir = ⟨e.dir, he⟩ := rfl

/-- Coordinate projection $\pi_Y(S)$ retaining cover edges with direction in `Y` and intersecting
their lower endpoints with `Y`. -/
def coordProj (Y : Set X) (S : Set (CoverEdge X)) : Set (CoverEdge Y) :=
  {f : CoverEdge Y | ∃ e ∈ S, ∃ he : e.dir ∈ Y, e.restrict he = f}

/-- Definitional expansion of `BooleanLattice.coordProj`. -/
lemma coordProj_def (Y : Set X) (S : Set (CoverEdge X)) :
    coordProj Y S = {f | ∃ e ∈ S, ∃ he : e.dir ∈ Y, e.restrict he = f} := rfl

theorem mem_coordProj_iff {Y : Set X} {S : Set (CoverEdge X)} {f : CoverEdge Y} :
    f ∈ coordProj Y S ↔ ∃ e ∈ S, ∃ he : e.dir ∈ Y, e.restrict he = f := Iff.rfl

/-- Every edge `e ∈ S` with direction in `Y` projects into `coordProj Y S`. -/
theorem restrict_mem_coordProj {Y : Set X} {S : Set (CoverEdge X)} {e : CoverEdge X}
    (heS : e ∈ S) (heY : e.dir ∈ Y) : e.restrict heY ∈ coordProj Y S :=
  ⟨e, heS, heY, rfl⟩

/-- Coordinate projection along `Y` is monotone under set inclusion. -/
theorem coordProj_mono {Y : Set X} {S T : Set (CoverEdge X)} (h : S ⊆ T) :
    coordProj Y S ⊆ coordProj Y T := by
  rintro f ⟨e, heS, heY, rfl⟩
  exact ⟨e, h heS, heY, rfl⟩

@[simp]
theorem coordProj_univ (Y : Set X) :
    coordProj Y (Set.univ : Set (CoverEdge X)) = Set.univ := by
  refine eq_univ_of_forall fun f ↦ ?_
  let e : CoverEdge X :=
    ⟨Subtype.val '' f.base, f.dir.1, fun ⟨y, hy, hy_eq⟩ ↦ f.notMem (Subtype.ext hy_eq ▸ hy)⟩
  refine ⟨e, mem_univ e, f.dir.2, ?_⟩
  ext x
  · simp [e]
  · rfl

private lemma preimage_insert_of_mem {Y : Set X} {a : X} (ha : a ∈ Y) (s : Set X) :
    (Subtype.val : Y → X) ⁻¹' insert a s = insert ⟨a, ha⟩ (Subtype.val ⁻¹' s) := by
  ext ⟨x, hx⟩
  simp [Subtype.ext_iff]

private lemma preimage_insert_of_notMem {Y : Set X} {a : X} (ha : a ∉ Y) (s : Set X) :
    (Subtype.val : Y → X) ⁻¹' insert a s = Subtype.val ⁻¹' s := by
  ext ⟨x, hx⟩
  simp only [mem_preimage, mem_insert_iff, or_iff_right_iff_imp]
  intro hxa
  exact (ha (hxa ▸ hx)).elim

/-- Round-by-round coordinate projection bound:
$\pi_Y(S^{(t)}) \subseteq (\pi_Y(S))^{(t)}$. -/
theorem coordProj_diamondClosureRound_subset (Y : Set X) (S : Set (CoverEdge X)) (t : ℕ) :
    coordProj Y (diamondClosureRound t S) ⊆ diamondClosureRound t (coordProj Y S) := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    rintro f ⟨e, he_step, heY, rfl⟩
    rcases he_step with he_prev | ⟨d, hd_trig, he_mem⟩
    · exact subset_diamondClosureRound_succ t _ (ih (restrict_mem_coordProj he_prev heY))
    · have handle_symm (d₀ : Diamond X) (htrig : d₀.IsTriggered (diamondClosureRound t S))
          (e₀ : CoverEdge X) (he₀_edge : e₀ ∈ d₀.edgeSet) (he₀Y : e₀.dir ∈ Y)
          (h_fst : d₀.fst ∈ Y) :
          e₀.restrict he₀Y ∈ diamondClosureRound (t + 1) (coordProj Y S) := by
        by_cases h_snd : d₀.snd ∈ Y
        · let dY : Diamond Y :=
            ⟨Subtype.val ⁻¹' d₀.base, ⟨d₀.fst, h_fst⟩, ⟨d₀.snd, h_snd⟩,
              d₀.fst_notMem, d₀.snd_notMem, Subtype.coe_ne_coe.mp d₀.ne⟩
          have htrigY : dY.IsTriggered (diamondClosureRound t (coordProj Y S)) := by
            rcases htrig with hL₀ | hU₀
            · refine Or.inl ?_
              rintro g (rfl | rfl)
              · exact ih (restrict_mem_coordProj (hL₀ d₀.lowerFst_mem_lowerHalf) h_fst)
              · exact ih (restrict_mem_coordProj (hL₀ d₀.lowerSnd_mem_lowerHalf) h_snd)
            · refine Or.inr ?_
              rintro g (rfl | rfl)
              · have hu : d₀.upperFst.restrict h_fst = dY.upperFst := by
                  apply CoverEdge.ext
                  · exact preimage_insert_of_mem h_snd d₀.base
                  · rfl
                exact hu ▸ ih (restrict_mem_coordProj (hU₀ d₀.upperFst_mem_upperHalf) h_fst)
              · have hu : d₀.upperSnd.restrict h_snd = dY.upperSnd := by
                  apply CoverEdge.ext
                  · exact preimage_insert_of_mem h_fst d₀.base
                  · rfl
                exact hu ▸ ih (restrict_mem_coordProj (hU₀ d₀.upperSnd_mem_upperHalf) h_snd)
          refine Or.inr ⟨dY, htrigY, ?_⟩
          rcases he₀_edge with (rfl | rfl) | (rfl | rfl)
          · exact dY.lowerFst_mem_edgeSet
          · exact dY.lowerSnd_mem_edgeSet
          · have hu : d₀.upperFst.restrict he₀Y = dY.upperFst := by
              apply CoverEdge.ext
              · exact preimage_insert_of_mem h_snd d₀.base
              · rfl
            exact hu ▸ dY.upperFst_mem_edgeSet
          · have hu : d₀.upperSnd.restrict he₀Y = dY.upperSnd := by
              apply CoverEdge.ext
              · exact preimage_insert_of_mem h_fst d₀.base
              · rfl
            exact hu ▸ dY.upperSnd_mem_edgeSet
        · have heq_upper : d₀.upperFst.restrict h_fst = d₀.lowerFst.restrict h_fst := by
            apply CoverEdge.ext
            · exact preimage_insert_of_notMem h_snd d₀.base
            · rfl
          have hlower_in : d₀.lowerFst.restrict h_fst ∈ diamondClosureRound t (coordProj Y S) := by
            rcases htrig with hL₀ | hU₀
            · exact ih (restrict_mem_coordProj (hL₀ d₀.lowerFst_mem_lowerHalf) h_fst)
            · exact heq_upper ▸ ih (restrict_mem_coordProj (hU₀ d₀.upperFst_mem_upperHalf) h_fst)
          rcases he₀_edge with (rfl | rfl) | (rfl | rfl)
          · exact subset_diamondClosureRound_succ t _ hlower_in
          · exact (h_snd he₀Y).elim
          · exact subset_diamondClosureRound_succ t _ (heq_upper ▸ hlower_in)
          · exact (h_snd he₀Y).elim
      by_cases hf : d.fst ∈ Y
      · exact handle_symm d hd_trig e he_mem heY hf
      · have hs : d.snd ∈ Y := by
          rcases d.dir_eq_fst_or_snd he_mem with h1 | h2
          · exact (hf (h1 ▸ heY)).elim
          · exact h2 ▸ heY
        have he_symm : e ∈ d.symm.edgeSet := by rwa [Diamond.edgeSet_symm]
        have htrig_symm : d.symm.IsTriggered (diamondClosureRound t S) :=
          (Diamond.isTriggered_symm d _).mpr hd_trig
        exact handle_symm d.symm htrig_symm e he_symm heY hs

/-- **Coordinate projection lemma**:
$\pi_Y(\mathrm{cl}_{\diamond, X}(S)) \subseteq \mathrm{cl}_{\diamond, Y}(\pi_Y(S))$. -/
theorem coordProj_diamondClosure_subset (Y : Set X) (S : Set (CoverEdge X)) :
    coordProj Y (diamondClosure S) ⊆ diamondClosure (coordProj Y S) := by
  rintro f ⟨e, he, heY, rfl⟩
  obtain ⟨t, ht⟩ := mem_diamondClosure_iff.mp he
  exact diamondClosureRound_subset_diamondClosure t _
    (coordProj_diamondClosureRound_subset Y S t (restrict_mem_coordProj ht heY))

/-- Coordinate projection preserves diamond generation: if `S` diamond-generates $\mathcal{B}_X$,
then $\pi_Y(S)$ diamond-generates $\mathcal{B}_Y$ for every subset $Y \subseteq X$. -/
theorem IsDiamondGenerating.coordProj {S : Set (CoverEdge X)}
    (hS : IsDiamondGenerating S) (Y : Set X) :
    IsDiamondGenerating (BooleanLattice.coordProj Y S) := by
  rw [isDiamondGenerating_iff] at hS ⊢
  refine eq_univ_of_forall fun f ↦ ?_
  have hf : f ∈ BooleanLattice.coordProj Y (diamondClosure S) := by
    rw [hS, coordProj_univ]
    exact mem_univ f
  exact coordProj_diamondClosure_subset Y S hf

end Projection

end BooleanLattice
