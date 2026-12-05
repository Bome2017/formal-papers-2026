module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, "Extensions of Hindman's
   theorem via finite colorings of topological groups", arXiv:2608.31088,
   https://arxiv.org/abs/2608.31088. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CentralSet.StoneCech
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Algebra.ConstMulAction

import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Constructions

/-!
# Finite Products, Set Ideals, and Hindman's Theorem

This module formalizes the foundational definitions, set-ideal invariants, left-shift
homeomorphisms on left topological groups, and Hindman--Galvin--Glazer partition theorems from
Sections 1 and 2 of Serhii Bardyla, *Extensions of Hindman's theorem via finite colorings of
topological groups* (`arXiv:2608.31088`), under standard Lean axioms:

1. **Finite products / sums and Hindman's theorem**:
   - `finiteProducts` / `finiteSums`, strictly increasing tuple products `finSuccProd` /
     `finSuccSum`, range inclusion, nonemptiness, and countability.
   - `hindman_galvin_glazer` (general nonempty semigroups) and
     `hindman_injective_of_isLeftCancelMul` (injective sequences in infinite left-cancellative
     semigroups), paired with the null-semigroup counterexample `ZeroMulSemigroup` and
     `not_exists_injective_monochromatic_zeroMulSemigroup` showing that left-cancellativity cannot
     be omitted when injectivity is required.
2. **Set ideals and topological / algebraic properties**:
   - Ideal bases (`IsIdealBase`), `J`-compactness (`IsJCompact`, `IsJCompactSpace`),
     exhaustiveness (`IsExhaustive`), near-maximality (`IsNearMaximal`), and the cardinal
     characteristic `idealChi` (`\chi(J)`) with `idealChiCond`, `not_idealChiCond_of_lt_idealChi`,
     `idealChi_eq_succ_of_isIdealBase_open`, and `not_isJCompact_of_isIdealBase_open_of_notMem`.
   - Preimage stability (`IsPreimageStable`), left-invariance (`IsLeftInvariant`), their
     equivalence on groups (`isPreimageStable_iff_isLeftInvariant`), left-shift homeomorphisms on
     left topological groups (`leftMulHomeomorph`), nice exhaustiveness (`IsNicelyExhaustive`),
     and `J`-remote ultrafilters (`jRemoteUltrafilters`).

## Main declarations

- `Papers.arxiv_2608_31088.finiteProducts`, `Papers.arxiv_2608_31088.finiteSums`,
  `Papers.arxiv_2608_31088.finSuccProd`, `Papers.arxiv_2608_31088.finSuccSum`,
  `Papers.arxiv_2608_31088.mem_finiteProducts_iff_exists_strictMono`,
  `Papers.arxiv_2608_31088.hindman_galvin_glazer`,
  `Papers.arxiv_2608_31088.hindman_injective_of_isLeftCancelMul`,
  `Papers.arxiv_2608_31088.ZeroMulSemigroup`,
  `Papers.arxiv_2608_31088.not_exists_injective_monochromatic_zeroMulSemigroup`.
- `Papers.arxiv_2608_31088.IsIdealBase`, `Papers.arxiv_2608_31088.IsJCompact`,
  `Papers.arxiv_2608_31088.IsJCompactSpace`, `Papers.arxiv_2608_31088.IsExhaustive`,
  `Papers.arxiv_2608_31088.IsNearMaximal`, `Papers.arxiv_2608_31088.idealChiCond`,
  `Papers.arxiv_2608_31088.idealChi`,
  `Papers.arxiv_2608_31088.idealChi_eq_succ_of_isIdealBase_open`,
  `Papers.arxiv_2608_31088.not_isJCompact_of_isIdealBase_open_of_notMem`.
- `Papers.arxiv_2608_31088.IsPreimageStable`, `Papers.arxiv_2608_31088.IsLeftInvariant`,
  `Papers.arxiv_2608_31088.isPreimageStable_iff_isLeftInvariant`,
  `Papers.arxiv_2608_31088.leftMulHomeomorph`,
  `Papers.arxiv_2608_31088.IsNicelyExhaustive`,
  `Papers.arxiv_2608_31088.jRemoteUltrafilters`.

## Source correspondence

- `main__4_.tex`, Section 1 (`\label{Hindman}`,
  and unlabelled definitions on lines 109--199) and Section 2 (`jRemoteUltrafilters`, lines
  307--311).

## Formalization Notes

Under the standing convention on line 108 that sequences are injective unless stated otherwise,
`\label{Hindman}` (lines 113--115) does not hold for arbitrary infinite semigroups: on the
infinite null semigroup `ZeroMulSemigroup ℕ` (`x * y = 0`), the 2-coloring distinguishing `0`
from nonzero elements admits no injective monochromatic sequence
(`not_exists_injective_monochromatic_zeroMulSemigroup`). Both the general non-injective statement
(`hindman_galvin_glazer`) and the injective left-cancellative statement
(`hindman_injective_of_isLeftCancelMul`) are proved here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_31088

universe u

open Filter Set Topology
open scoped Cardinal Topology

/-! ### 1. Finite Products, Finite Sums, and Hindman's Theorem -/

section FiniteProducts

/-- The set of nonempty finite products along a sequence `a : ℕ → S` in a semigroup `S`,
corresponding to `\mathrm{FS}(a)` in multiplicative notation. -/
@[expose, to_additive finiteSums
  /-- The set of nonempty finite sums along a sequence `a : ℕ → S` in an additive semigroup `S`,
  corresponding to `\mathrm{FS}(a)` in additive notation. -/]
def finiteProducts {S : Type*} [Semigroup S] (a : ℕ → S) : Set S :=
  {m | Hindman.FP a m}

/-- Definitional unfolding of `finiteProducts`. -/
@[to_additive finiteSums_def /-- Definitional unfolding of `finiteSums`. -/]
theorem finiteProducts_def {S : Type*} [Semigroup S] (a : ℕ → S) :
    finiteProducts a = {m | Hindman.FP a m} := by
  rfl

/-- Membership characterization for `finiteProducts`. -/
@[to_additive (attr := grind =) mem_finiteSums_iff
  /-- Membership characterization for `finiteSums`. -/]
theorem mem_finiteProducts_iff {S : Type*} [Semigroup S] {a : ℕ → S} {m : S} :
    m ∈ finiteProducts a ↔ Hindman.FP a m := by
  rfl

/-- Every term `a n` belongs to `finiteProducts a`. -/
@[to_additive (attr := simp) apply_mem_finiteSums
  /-- Every term `a n` belongs to `finiteSums a`. -/]
theorem apply_mem_finiteProducts {S : Type*} [Semigroup S] (a : ℕ → S) (n : ℕ) :
    a n ∈ finiteProducts a := by
  exact Hindman.FP.singleton a n

/-- The range of `a` is contained in `finiteProducts a`. -/
@[to_additive range_subset_finiteSums
  /-- The range of `a` is contained in `finiteSums a`. -/]
theorem range_subset_finiteProducts {S : Type*} [Semigroup S] (a : ℕ → S) :
    Set.range a ⊆ finiteProducts a := by
  rintro _ ⟨n, rfl⟩
  exact apply_mem_finiteProducts a n

/-- `finiteProducts a` is always nonempty. -/
@[to_additive nonempty_finiteSums /-- `finiteSums a` is always nonempty. -/]
theorem nonempty_finiteProducts {S : Type*} [Semigroup S] (a : ℕ → S) :
    (finiteProducts a).Nonempty :=
  ⟨a 0, apply_mem_finiteProducts a 0⟩

/-- Nonempty ordered finite product of an `(n + 1)`-tuple in any magma `S`. -/
@[expose, to_additive
  /-- Nonempty ordered finite sum of an `(n + 1)`-tuple in any additive magma `S`. -/]
def finSuccProd {S : Type*} [Mul S] {n : ℕ} (f : Fin (n + 1) → S) : S :=
  Nat.rec (motive := fun k ↦ (Fin (k + 1) → S) → S)
    (fun g ↦ g 0) (fun _ ih g ↦ g 0 * ih (fun i ↦ g i.succ)) n f

@[to_additive (attr := simp, grind =)]
theorem finSuccProd_zero {S : Type*} [Mul S] (f : Fin 1 → S) :
    finSuccProd f = f 0 := by
  rfl

@[to_additive (attr := simp, grind =)]
theorem finSuccProd_succ {S : Type*} [Mul S] {n : ℕ} (f : Fin (n + 2) → S) :
    finSuccProd f = f 0 * finSuccProd (fun i ↦ f i.succ) := by
  rfl

@[to_additive]
private lemma fp_finSuccProd {S : Type*} [Semigroup S] :
    ∀ (n : ℕ) (idx : Fin (n + 1) → ℕ) (a : Stream' S), StrictMono idx →
      Hindman.FP a (finSuccProd (fun i ↦ a (idx i)))
  | 0, idx, a, _ => by
    rw [finSuccProd_zero]
    exact Hindman.FP.singleton a (idx 0)
  | n + 1, idx, a, hidx => by
    rw [finSuccProd_succ]
    let k : ℕ := idx 0
    let idx' : Fin (n + 1) → ℕ := fun i ↦ idx i.succ - (k + 1)
    have hlt : ∀ i : Fin (n + 1), k + 1 ≤ idx i.succ := fun i ↦
      Nat.succ_le_of_lt (hidx (Fin.succ_pos i))
    have hidx'_mono : StrictMono idx' := fun i j hij ↦ by
      have h1 := hlt i
      have h2 := hidx (Fin.succ_lt_succ_iff.mpr hij)
      dsimp only [idx']
      omega
    have hsub := fp_finSuccProd n idx' (Stream'.drop (k + 1) a) hidx'_mono
    have heq : finSuccProd (fun i ↦ Stream'.drop (k + 1) a (idx' i)) =
        finSuccProd (fun i ↦ a (idx i.succ)) := by
      congr 1
      ext i
      change (Stream'.drop (k + 1) a).get (idx' i) = a.get (idx i.succ)
      rw [Stream'.get_drop]
      dsimp only [idx']
      rw [Nat.add_sub_of_le (hlt i)]
    rw [heq, ← Stream'.tail_drop'] at hsub
    have hcons : Hindman.FP (Stream'.drop k a) (a k * finSuccProd (fun i ↦ a (idx i.succ))) := by
      have hhead : (Stream'.drop k a).head = a k := Stream'.head_drop a k
      rw [← hhead]
      exact Hindman.FP.cons (Stream'.drop k a) _ hsub
    exact Hindman.FP_drop_subset_FP a k hcons

@[to_additive exists_strictMono_of_fs]
private lemma exists_strictMono_of_fp {S : Type*} [Semigroup S] {a : Stream' S} {m : S}
    (hm : Hindman.FP a m) :
    ∃ (n : ℕ) (idx : Fin (n + 1) → ℕ), StrictMono idx ∧ m = finSuccProd (fun i ↦ a (idx i)) := by
  induction hm with
  | head a =>
    refine ⟨0, fun _ ↦ 0, fun i j h ↦ ?_, by simp only [finSuccProd_zero]; rfl⟩
    exact False.elim ((Fin.eq_zero i ▸ Fin.eq_zero j ▸ h).ne rfl)
  | of_tail a m h ih =>
    obtain ⟨n, idx, hidx, rfl⟩ := ih
    refine ⟨n, fun i ↦ idx i + 1, fun i j hij ↦ Nat.succ_lt_succ (hidx hij), ?_⟩
    rfl
  | cons a m h ih =>
    obtain ⟨n, idx, hidx, rfl⟩ := ih
    let idx' : Fin (n + 2) → ℕ := Fin.cons 0 (fun i ↦ idx i + 1)
    have hidx' : StrictMono idx' := by
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (lt_irrefl 0 hij)
        | succ j' => simp [idx']
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact False.elim (Nat.not_lt_zero _ (Fin.lt_def.mp hij))
        | succ j' =>
          simp only [idx', Fin.cons_succ]
          exact Nat.succ_lt_succ (hidx (Fin.succ_lt_succ_iff.mp hij))
    refine ⟨n + 1, idx', hidx', ?_⟩
    rw [finSuccProd_succ]
    rfl

/-- Equivalence between `finiteProducts a` and nonempty strictly increasing finite products of
`a`. -/
@[to_additive mem_finiteSums_iff_exists_strictMono
  /-- Equivalence between `finiteSums a` and nonempty strictly increasing finite sums of `a`. -/]
theorem mem_finiteProducts_iff_exists_strictMono {S : Type*} [Semigroup S] {a : ℕ → S} {m : S} :
    m ∈ finiteProducts a ↔
      ∃ (n : ℕ) (idx : Fin (n + 1) → ℕ),
        StrictMono idx ∧ m = finSuccProd (fun i ↦ a (idx i)) :=
  ⟨exists_strictMono_of_fp, fun ⟨n, idx, hidx, hm⟩ ↦ hm ▸ fp_finSuccProd n idx a hidx⟩

/-- For any sequence `a : ℕ → S`, `finiteProducts a` is countable. -/
@[to_additive countable_finiteSums
  /-- For any sequence `a : ℕ → S`, `finiteSums a` is countable. -/]
theorem countable_finiteProducts {S : Type*} [Semigroup S] (a : ℕ → S) :
    (finiteProducts a).Countable := by
  let f : (Σ n : ℕ, Fin (n + 1) → ℕ) → S := fun p ↦ finSuccProd (fun i ↦ a (p.2 i))
  have hsub : finiteProducts a ⊆ Set.range f := by
    intro m hm
    obtain ⟨n, idx, _, rfl⟩ := mem_finiteProducts_iff_exists_strictMono.mp hm
    exact ⟨⟨n, idx⟩, rfl⟩
  exact (Set.countable_range f).mono hsub

/-- **Hindman--Galvin--Glazer theorem** for every nonempty semigroup: any finite coloring of `S`
admits a sequence `a : ℕ → S` with monochromatic `finiteProducts a`. -/
@[to_additive hindman_galvin_glazer_add
  /-- **Hindman--Galvin--Glazer theorem (additive form)** for every nonempty additive semigroup:
  any finite coloring of `S` admits a sequence `a : ℕ → S` with monochromatic `finiteSums a`. -/]
theorem hindman_galvin_glazer {S α : Type*} [Semigroup S] [Nonempty S] [Finite α] (c : S → α) :
    ∃ (a : ℕ → S) (col : α), ∀ m ∈ finiteProducts a, c m = col := by
  let s : Set (Set S) := Set.range fun col : α ↦ c ⁻¹' {col}
  have hsfin : s.Finite := Set.finite_range _
  have hscov : (⊤ : Set S) ⊆ ⋃₀ s := by
    intro x _
    exact Set.mem_sUnion.mpr ⟨c ⁻¹' {c x}, ⟨c x, rfl⟩, rfl⟩
  obtain ⟨C, ⟨col, rfl⟩, a, ha⟩ := Hindman.exists_FP_of_finite_cover s hsfin hscov
  exact ⟨a, col, fun m hm ↦ ha m hm⟩

section HindmanInjective

open scoped PaperLib.UltrafilterSemigroup

@[to_additive leftAddPreimageSet_singleton_notMem_of_isLeftCancel]
private lemma leftPreimageSet_singleton_notMem_of_isLeftCancel {S : Type*} [Semigroup S]
    [IsLeftCancelMul S] {u : Ultrafilter S} (hu : u ∈ Ultrafilter.remainderSet S) (b : S) :
    {s : S | Set.leftPreimageSet s {b} ∈ u} = ∅ := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have hfin : (Set.leftPreimageSet s {b}).Finite :=
    Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ mul_left_cancel (h₁.trans h₂.symm)
  exact Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hu _ hfin

/-- On an infinite left-cancellative semigroup `S`, `Ultrafilter.remainderSet S` is a left ideal
of `Ultrafilter S`. -/
@[to_additive
  /-- On an infinite left-cancellative additive semigroup `S`, `Ultrafilter.remainderSet S` is an
  additive left ideal of `Ultrafilter S`. -/]
theorem isLeftIdeal_remainderSet_of_isLeftCancelMul {S : Type*} [Semigroup S] [IsLeftCancelMul S]
    [Infinite S] : Semigroup.IsLeftIdeal (Ultrafilter S) (Ultrafilter.remainderSet S) := by
  refine ⟨Ultrafilter.remainderSet_nonempty S, fun p q hq ↦ ?_⟩
  rw [Ultrafilter.mem_remainderSet_iff]
  intro b hmul
  have hb : ({b} : Set S) ∈ p * q := hmul ▸ Ultrafilter.mem_pure.mpr rfl
  rw [Ultrafilter.mem_mul_iff_leftPreimageSet,
    leftPreimageSet_singleton_notMem_of_isLeftCancel hq b] at hb
  exact Ultrafilter.empty_notMem hb

/-- **Hindman--Galvin--Glazer theorem (injective form)** for every infinite left-cancellative
semigroup: any finite coloring of `S` admits an injective sequence `a : ℕ → S` with monochromatic
`finiteProducts a`. -/
@[to_additive
  /-- **Hindman--Galvin--Glazer theorem (injective additive form)** for every infinite
  left-cancellative additive semigroup: any finite coloring of `S` admits an injective sequence
  `a : ℕ → S` with monochromatic `finiteSums a`. -/]
theorem hindman_injective_of_isLeftCancelMul {S α : Type*} [Semigroup S] [IsLeftCancelMul S]
    [Infinite S] [Finite α] (c : S → α) :
    ∃ (a : ℕ → S) (col : α), Function.Injective a ∧ ∀ m ∈ finiteProducts a, c m = col := by
  classical
  have hL := isLeftIdeal_remainderSet_of_isLeftCancelMul (S := S)
  obtain ⟨U, hU_rem, hU_idem⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left (Ultrafilter.remainderSet S) hL.nonempty
    (Ultrafilter.isClosed_remainderSet S).isCompact fun _ _ _ hy ↦ hL.mul_mem _ hy
  have hcov : (⋃₀ (Set.range fun col : α ↦ c ⁻¹' {col})) ∈ U :=
    Filter.mem_of_superset Filter.univ_mem fun x _ ↦
      Set.mem_sUnion.mpr ⟨c ⁻¹' {c x}, ⟨c x, rfl⟩, rfl⟩
  obtain ⟨C, ⟨col, rfl⟩, hs₀⟩ :=
    (Ultrafilter.finite_sUnion_mem_iff (Set.finite_range _)).mp hcov
  let StepType : Type _ := Finset S × {T : Set S // T ∈ U}
  have hpick_ex : ∀ st : StepType,
      (st.2.1 ∩ {m : S | ∀ᶠ m' in U, m * m' ∈ st.2.1} ∩ (st.1 : Set S)ᶜ).Nonempty := by
    intro st
    have hmul : {m : S | ∀ᶠ m' in U, m * m' ∈ st.2.1} ∈ U := by
      change ∀ᶠ m in (U : Filter S), ∀ᶠ m' in U, m * m' ∈ st.2.1
      rw [← Ultrafilter.eventually_mul, hU_idem]
      exact st.2.2
    have hcompl : ((st.1 : Set S)ᶜ) ∈ U :=
      Ultrafilter.compl_mem_iff_notMem.mpr
        (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hU_rem _ st.1.finite_toSet)
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem st.2.2 hmul) hcompl)
  let pick : StepType → S := fun st ↦ (hpick_ex st).some
  let step : StepType → StepType := fun st ↦
    (insert (pick st) st.1,
      ⟨st.2.1 ∩ {m' : S | pick st * m' ∈ st.2.1},
        Filter.inter_mem st.2.2 (hpick_ex st).some_mem.1.2⟩)
  let seq : ℕ → StepType := Nat.rec (∅, ⟨c ⁻¹' {col}, hs₀⟩) (fun _ st ↦ step st)
  let a : ℕ → S := fun n ↦ pick (seq n)
  have ha_mem : ∀ n, a n ∈ (seq n).2.1 := fun n ↦ (hpick_ex (seq n)).some_mem.1.1
  have ha_notMem : ∀ n, a n ∉ (seq n).1 := fun n ↦ (hpick_ex (seq n)).some_mem.2
  have hseq_mono : Monotone (fun n ↦ (seq n).1) := monotone_nat_of_le_succ fun n ↦ by
    change (seq n).1 ⊆ insert (a n) (seq n).1
    exact Finset.subset_insert _ _
  have hmem_seq : ∀ {i n : ℕ}, i < n → a i ∈ (seq n).1 := fun {i n} hin ↦
    hseq_mono (Nat.succ_le_of_lt hin) (Finset.mem_insert_self (a i) (seq i).1)
  have ha_inj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (ha_notMem j (hij ▸ hmem_seq hlt))
    · rfl
    · exact False.elim (ha_notMem i (hij.symm ▸ hmem_seq hgt))
  have hset_anti : Antitone (fun n ↦ (seq n).2.1) := antitone_nat_of_succ_le fun n ↦ by
    change (seq n).2.1 ∩ {m' : S | a n * m' ∈ (seq n).2.1} ⊆ (seq n).2.1
    exact Set.inter_subset_left
  let sa : Stream' S := a
  have hfp_mem : ∀ (b : Stream' S) (m : S), Hindman.FP b m →
      ∀ n, b = Stream'.drop n sa → m ∈ (seq n).2.1 := by
    intro b m hbm
    induction hbm with
    | head b =>
      rintro n rfl
      have hhead : (Stream'.drop n sa).head = a n := Stream'.head_drop sa n
      rw [hhead]
      exact ha_mem n
    | of_tail b m h ih =>
      rintro n rfl
      rw [Stream'.tail_drop'] at ih
      exact hset_anti (Nat.le_succ n) (ih (n + 1) rfl)
    | cons b m h ih =>
      rintro n rfl
      rw [Stream'.tail_drop'] at ih
      have hm' := ih (n + 1) rfl
      change m ∈ (seq n).2.1 ∩ {m' : S | a n * m' ∈ (seq n).2.1} at hm'
      have hhead : (Stream'.drop n sa).head = a n := Stream'.head_drop sa n
      rw [hhead]
      exact hm'.2
  exact ⟨a, col, ha_inj, fun m hm ↦ hfp_mem sa m hm 0 rfl⟩

end HindmanInjective

/-! #### Null-semigroup counterexample to unguarded injective Hindman -/

/-- The null (zero-multiplication) semigroup on a pointed type `(α, 0)`, with multiplication
`x * y = ⟨0⟩` for all `x, y`. -/
@[ext]
structure ZeroMulSemigroup (α : Type*) [Zero α] where
  /-- Underlying element of `α`. -/
  val : α

/-- Canonical bijection between `ZeroMulSemigroup α` and `α`. -/
def ZeroMulSemigroup.equiv (α : Type*) [Zero α] : ZeroMulSemigroup α ≃ α where
  toFun x := x.val
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem ZeroMulSemigroup.equiv_apply {α : Type*} [Zero α] (x : ZeroMulSemigroup α) :
    ZeroMulSemigroup.equiv α x = x.val := by
  rfl

@[simp]
theorem ZeroMulSemigroup.equiv_symm_apply {α : Type*} [Zero α] (a : α) :
    (ZeroMulSemigroup.equiv α).symm a = ⟨a⟩ := by
  rfl

instance ZeroMulSemigroup.instSemigroup (α : Type*) [Zero α] : Semigroup (ZeroMulSemigroup α) where
  mul _ _ := ⟨0⟩
  mul_assoc _ _ _ := rfl

@[simp]
theorem ZeroMulSemigroup.mul_eq {α : Type*} [Zero α] (x y : ZeroMulSemigroup α) :
    x * y = ⟨0⟩ := by
  rfl

instance ZeroMulSemigroup.instInhabited (α : Type*) [Zero α] : Inhabited (ZeroMulSemigroup α) :=
  ⟨⟨0⟩⟩

instance ZeroMulSemigroup.instInfinite (α : Type*) [Zero α] [Infinite α] :
    Infinite (ZeroMulSemigroup α) :=
  Infinite.of_surjective (ZeroMulSemigroup.equiv α) (ZeroMulSemigroup.equiv α).surjective

/-- Counterexample showing that an arbitrary infinite semigroup need not admit an *injective*
sequence with monochromatic `finiteProducts`: on `ZeroMulSemigroup ℕ`, the 2-coloring
`fun x ↦ decide (x.val = 0)` assigns `true` to every product `a 0 * a 1 = ⟨0⟩` and `false` to
at least one term of every injective sequence `a : ℕ → ZeroMulSemigroup ℕ`. -/
theorem not_exists_injective_monochromatic_zeroMulSemigroup :
    ¬ ∀ c : ZeroMulSemigroup ℕ → Bool,
      ∃ (a : ℕ → ZeroMulSemigroup ℕ) (col : Bool),
        Function.Injective a ∧ ∀ m ∈ finiteProducts a, c m = col := by
  intro h
  obtain ⟨a, col, hinj, hmono⟩ := h (fun x ↦ decide (x.val = 0))
  have hprod_mem : a 0 * a 1 ∈ finiteProducts a := by
    rw [mem_finiteProducts_iff_exists_strictMono]
    refine ⟨1, ![0, 1], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · simp
  have hcol_true : col = true := by
    have h0 := hmono (a 0 * a 1) hprod_mem
    simpa using h0.symm
  have hne : a 0 ≠ ⟨0⟩ ∨ a 1 ≠ ⟨0⟩ := by
    by_contra hboth
    push Not at hboth
    exact zero_ne_one (hinj (hboth.1.trans hboth.2.symm))
  rcases hne with h0 | h1
  · have hc0 := hmono (a 0) (apply_mem_finiteProducts a 0)
    have hval : (a 0).val ≠ 0 := fun hv ↦ h0 (ZeroMulSemigroup.ext hv)
    simp [hcol_true, hval] at hc0
  · have hc1 := hmono (a 1) (apply_mem_finiteProducts a 1)
    have hval : (a 1).val ≠ 0 := fun hv ↦ h1 (ZeroMulSemigroup.ext hv)
    simp [hcol_true, hval] at hc1

end FiniteProducts

/-! ### 2. Set Ideals and Topological / Algebraic Properties -/

section IdealProperties

/-- A subfamily `ℬ ⊆ J` is a *base* of an ideal `J` on `X` if every `A ∈ J` is contained in some
`B ∈ ℬ`. -/
def IsIdealBase {X : Type*} (J : Order.Ideal (Set X)) (ℬ : Set (Set X)) : Prop :=
  ℬ ⊆ (J : Set (Set X)) ∧ ∀ A ∈ J, ∃ B ∈ ℬ, A ⊆ B

theorem isIdealBase_def {X : Type*} (J : Order.Ideal (Set X)) (ℬ : Set (Set X)) :
    IsIdealBase J ℬ = (ℬ ⊆ (J : Set (Set X)) ∧ ∀ A ∈ J, ∃ B ∈ ℬ, A ⊆ B) := by
  rfl

@[simp, grind =]
theorem isIdealBase_iff {X : Type*} {J : Order.Ideal (Set X)} {ℬ : Set (Set X)} :
    IsIdealBase J ℬ ↔ ℬ ⊆ (J : Set (Set X)) ∧ ∀ A ∈ J, ∃ B ∈ ℬ, A ⊆ B := by
  rfl

/-- A subset `Y ⊆ X` is *`J`-compact in `X`* if every assignment `φ : J → o(X)` with `A ⊆ φ A`
admits a finite subfamily `F ⊆ J` whose `φ`-images cover `Y`. -/
def IsJCompact {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X)) (Y : Set X) : Prop :=
  ∀ φ : J → Set X, (∀ A, IsOpen (φ A)) → (∀ A : J, (A : Set X) ⊆ φ A) →
    ∃ F : Finset J, Y ⊆ ⋃ A ∈ F, φ A

theorem isJCompact_def {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X)) (Y : Set X) :
    IsJCompact J Y =
      (∀ φ : J → Set X, (∀ A, IsOpen (φ A)) → (∀ A : J, (A : Set X) ⊆ φ A) →
        ∃ F : Finset J, Y ⊆ ⋃ A ∈ F, φ A) := by
  rfl

/-- A space `X` is *`J`-compact* if `X` (`Set.univ`) is `J`-compact in itself. -/
def IsJCompactSpace {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X)) : Prop :=
  IsJCompact J Set.univ

theorem isJCompactSpace_def {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X)) :
    IsJCompactSpace J = IsJCompact J Set.univ := by
  rfl

@[simp, grind =]
theorem isJCompactSpace_iff {X : Type*} [TopologicalSpace X] {J : Order.Ideal (Set X)} :
    IsJCompactSpace J ↔ IsJCompact J Set.univ := by
  rfl

/-- Monotonicity of `IsJCompact` in the covered set `Y`. -/
theorem IsJCompact.mono {X : Type*} [TopologicalSpace X] {J : Order.Ideal (Set X)}
    {Y₁ Y₂ : Set X} (hsub : Y₁ ⊆ Y₂) (h₂ : IsJCompact J Y₂) : IsJCompact J Y₁ := fun φ ho hs ↦
  let ⟨F, hF⟩ := h₂ φ ho hs
  ⟨F, hsub.trans hF⟩

/-- Equivalence characterizing `IsJCompact J Y` in terms of maps `φ : Set X → Set X`. -/
theorem isJCompact_iff {X : Type*} [TopologicalSpace X] {J : Order.Ideal (Set X)} {Y : Set X} :
    IsJCompact J Y ↔
      ∀ φ : Set X → Set X, (∀ A ∈ J, IsOpen (φ A)) → (∀ A ∈ J, A ⊆ φ A) →
        ∃ F : Finset (Set X), (∀ A ∈ F, A ∈ J) ∧ Y ⊆ ⋃ A ∈ F, φ A := by
  classical
  refine ⟨fun h φ hopen hsub ↦ ?_, fun h φ hopen hsub ↦ ?_⟩
  · obtain ⟨F₀, hF₀⟩ := h (fun A ↦ φ A.1) (fun A ↦ hopen A.1 A.2) (fun A ↦ hsub A.1 A.2)
    refine ⟨F₀.image Subtype.val, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨B, _, rfl⟩
      exact B.2
    · refine hF₀.trans fun x hx ↦ ?_
      rcases Set.mem_iUnion₂.mp hx with ⟨A, hAF, hxA⟩
      exact Set.mem_iUnion₂.mpr ⟨A.1, Finset.mem_image_of_mem Subtype.val hAF, hxA⟩
  · let ψ : Set X → Set X := fun A ↦ if hA : A ∈ J then φ ⟨A, hA⟩ else Set.univ
    have hopen' : ∀ A ∈ J, IsOpen (ψ A) := fun A hA ↦ by
      dsimp only [ψ]
      split_ifs
      exact hopen ⟨A, hA⟩
    have hsub' : ∀ A ∈ J, A ⊆ ψ A := fun A hA ↦ by
      dsimp only [ψ]
      split_ifs
      exact hsub ⟨A, hA⟩
    obtain ⟨F, hFJ, hcov⟩ := h ψ hopen' hsub'
    refine ⟨F.attach.image fun A ↦ ⟨A.1, hFJ A.1 A.2⟩, hcov.trans fun x hx ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨A, hAF, hxA⟩
    have hAJ : A ∈ J := hFJ A hAF
    have hψ : ψ A = φ ⟨A, hAJ⟩ := by
      dsimp only [ψ]
      split_ifs
      rfl
    rw [hψ] at hxA
    exact Set.mem_iUnion₂.mpr
      ⟨⟨A, hAJ⟩, Finset.mem_image_of_mem _ (Finset.mem_attach F ⟨A, hAF⟩), hxA⟩

/-- If an ideal `J` has a base of open sets, then no subset `Y ∉ J` is `J`-compact in `X`. -/
theorem not_isJCompact_of_isIdealBase_open_of_notMem {X : Type*} [TopologicalSpace X]
    {J : Order.Ideal (Set X)} {ℬ : Set (Set X)} (hℬ : IsIdealBase J ℬ)
    (hopen : ∀ B ∈ ℬ, IsOpen B) {Y : Set X} (hY : Y ∉ J) :
    ¬ IsJCompact J Y := by
  intro hcomp
  choose B hBℬ hAB using fun A : J ↦ hℬ.2 A.1 A.2
  obtain ⟨F, hF⟩ := hcomp B (fun A ↦ hopen (B A) (hBℬ A)) hAB
  have hmem : (⋃ A ∈ F, B A) ∈ J := by
    change (⨆ A ∈ F, B A) ∈ J
    rw [Order.Ideal.biSup_finset_mem_iff]
    exact fun A _ ↦ hℬ.1 (hBℬ A)
  exact hY (J.lower hF hmem)

/-- An ideal `J` on `X` is *exhaustive* if `X` is covered by an ascending sequence of open
members of `J`. -/
def IsExhaustive {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X)) : Prop :=
  ∃ A : ℕ → Set X, (∀ i, A i ∈ J ∧ IsOpen (A i)) ∧ Monotone A ∧ (⋃ i, A i) = Set.univ

theorem isExhaustive_def {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X)) :
    IsExhaustive J =
      (∃ A : ℕ → Set X, (∀ i, A i ∈ J ∧ IsOpen (A i)) ∧ Monotone A ∧ (⋃ i, A i) = Set.univ) := by
  rfl

@[simp, grind =]
theorem isExhaustive_iff {X : Type*} [TopologicalSpace X] {J : Order.Ideal (Set X)} :
    IsExhaustive J ↔
      ∃ A : ℕ → Set X, (∀ i, A i ∈ J ∧ IsOpen (A i)) ∧ Monotone A ∧ (⋃ i, A i) = Set.univ := by
  rfl

/-- An ideal `J` on `X` is *near-maximal* if there exists an ultrafilter `u` on `X` such that
`(closure U)ᶜ ∈ J` for all `U ∈ u`. -/
def IsNearMaximal {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X)) : Prop :=
  ∃ u : Ultrafilter X, ∀ U ∈ u, (closure U)ᶜ ∈ J

theorem isNearMaximal_def {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X)) :
    IsNearMaximal J = ∃ u : Ultrafilter X, ∀ U ∈ u, (closure U)ᶜ ∈ J := by
  rfl

@[simp, grind =]
theorem isNearMaximal_iff {X : Type*} [TopologicalSpace X] {J : Order.Ideal (Set X)} :
    IsNearMaximal J ↔ ∃ u : Ultrafilter X, ∀ U ∈ u, (closure U)ᶜ ∈ J := by
  rfl

/-- Condition `(*)` defining the cardinal characteristic `idealChi J` at cardinal `κ`. -/
def idealChiCond {X : Type u} [TopologicalSpace X] (J : Order.Ideal (Set X))
    (κ : Cardinal.{u}) : Prop :=
  ∃ A ∈ J, ∀ B ∈ J, A ⊆ B →
    ∃ U : κ.out → Set X, (∀ α, IsOpen (U α) ∧ B ⊆ U α) ∧
      ∀ W : Set X, IsOpen W → B ⊆ W → ∃ α, W \ U α ∉ J

theorem idealChiCond_def {X : Type u} [TopologicalSpace X] (J : Order.Ideal (Set X))
    (κ : Cardinal.{u}) :
    idealChiCond J κ =
      (∃ A ∈ J, ∀ B ∈ J, A ⊆ B →
        ∃ U : κ.out → Set X, (∀ α, IsOpen (U α) ∧ B ⊆ U α) ∧
          ∀ W : Set X, IsOpen W → B ⊆ W → ∃ α, W \ U α ∉ J) := by
  rfl

@[simp, grind =]
theorem idealChiCond_iff {X : Type u} [TopologicalSpace X] {J : Order.Ideal (Set X)}
    {κ : Cardinal.{u}} :
    idealChiCond J κ ↔
      ∃ A ∈ J, ∀ B ∈ J, A ⊆ B →
        ∃ U : κ.out → Set X, (∀ α, IsOpen (U α) ∧ B ⊆ U α) ∧
          ∀ W : Set X, IsOpen W → B ⊆ W → ∃ α, W \ U α ∉ J := by
  rfl

/-- The cardinal characteristic `\chi(J)` of an ideal `J` on a topological space `X`: the minimal
cardinal `κ` satisfying `idealChiCond J κ`, or `Order.succ (#X)` if no such cardinal exists. -/
noncomputable def idealChi {X : Type u} [TopologicalSpace X] (J : Order.Ideal (Set X)) :
    Cardinal.{u} :=
  @ite Cardinal.{u} (∃ κ : Cardinal.{u}, idealChiCond J κ) (Classical.propDecidable _)
    (sInf {κ : Cardinal.{u} | idealChiCond J κ}) (Order.succ (#X))

theorem idealChi_def {X : Type u} [TopologicalSpace X] (J : Order.Ideal (Set X)) :
    idealChi J =
      @ite Cardinal.{u} (∃ κ : Cardinal.{u}, idealChiCond J κ) (Classical.propDecidable _)
        (sInf {κ : Cardinal.{u} | idealChiCond J κ}) (Order.succ (#X)) := by
  rfl

/-- Every cardinal satisfying `idealChiCond J` bounds `idealChi J` from above. -/
theorem idealChi_le_of_idealChiCond {X : Type u} [TopologicalSpace X]
    {J : Order.Ideal (Set X)} {κ : Cardinal.{u}} (hκ : idealChiCond J κ) :
    idealChi J ≤ κ := by
  have hex : ∃ κ' : Cardinal.{u}, idealChiCond J κ' := ⟨κ, hκ⟩
  rw [idealChi_def]
  split_ifs
  exact csInf_le' hκ

/-- Every cardinal strictly below `idealChi J` fails `idealChiCond J`. -/
theorem not_idealChiCond_of_lt_idealChi {X : Type u} [TopologicalSpace X]
    {J : Order.Ideal (Set X)} {κ : Cardinal.{u}} (hκ : κ < idealChi J) :
    ¬ idealChiCond J κ := by
  intro hcond
  exact hκ.not_ge (idealChi_le_of_idealChiCond hcond)

/-- If `J` admits a base of open sets, then `idealChi J = Order.succ (#X)`. -/
theorem idealChi_eq_succ_of_isIdealBase_open {X : Type u} [TopologicalSpace X]
    {J : Order.Ideal (Set X)} {ℬ : Set (Set X)} (hℬ : IsIdealBase J ℬ)
    (hopen : ∀ B ∈ ℬ, IsOpen B) : idealChi J = Order.succ (#X) := by
  classical
  have hno : ¬ ∃ κ : Cardinal.{u}, idealChiCond J κ := by
    rintro ⟨κ, A, hAJ, hspec⟩
    obtain ⟨B, hBℬ, hAB⟩ := hℬ.2 A hAJ
    obtain ⟨U, hU, hW⟩ := hspec B (hℬ.1 hBℬ) hAB
    obtain ⟨α, hα⟩ := hW B (hopen B hBℬ) Subset.rfl
    have hdiff : B \ U α = ∅ := Set.sdiff_eq_empty.mpr (hU α).2
    exact hα (hdiff ▸ J.bot_mem)
  rw [idealChi_def]
  split_ifs
  rfl

/-- An ideal `J` on a multiplicative carrier `S` is *preimage-stable* if `(x * ·) ⁻¹' A ∈ J` for
all `A ∈ J` and `x : S`. -/
@[to_additive IsAddPreimageStable
  /-- An ideal `J` on an additive carrier `S` is *preimage-stable* if `(x + ·) ⁻¹' A ∈ J` for
  all `A ∈ J` and `x : S`. -/]
def IsPreimageStable {S : Type*} [Mul S] (J : Order.Ideal (Set S)) : Prop :=
  ∀ A ∈ J, ∀ x : S, (fun y ↦ x * y) ⁻¹' A ∈ J

@[to_additive isAddPreimageStable_def]
theorem isPreimageStable_def {S : Type*} [Mul S] (J : Order.Ideal (Set S)) :
    IsPreimageStable J = ∀ A ∈ J, ∀ x : S, (fun y ↦ x * y) ⁻¹' A ∈ J := by
  rfl

@[to_additive (attr := simp, grind =) isAddPreimageStable_iff]
theorem isPreimageStable_iff {S : Type*} [Mul S] {J : Order.Ideal (Set S)} :
    IsPreimageStable J ↔ ∀ A ∈ J, ∀ x : S, (fun y ↦ x * y) ⁻¹' A ∈ J := by
  rfl

/-- An ideal `J` on a multiplicative carrier `S` is *left-invariant* if `(x * ·) '' A ∈ J` for
all `A ∈ J` and `x : S`. -/
@[to_additive IsAddLeftInvariant
  /-- An ideal `J` on an additive carrier `S` is *left-invariant* if `(x + ·) '' A ∈ J` for all
  `A ∈ J` and `x : S`. -/]
def IsLeftInvariant {S : Type*} [Mul S] (J : Order.Ideal (Set S)) : Prop :=
  ∀ A ∈ J, ∀ x : S, (x * ·) '' A ∈ J

@[to_additive isAddLeftInvariant_def]
theorem isLeftInvariant_def {S : Type*} [Mul S] (J : Order.Ideal (Set S)) :
    IsLeftInvariant J = ∀ A ∈ J, ∀ x : S, (x * ·) '' A ∈ J := by
  rfl

@[to_additive (attr := simp, grind =) isAddLeftInvariant_iff]
theorem isLeftInvariant_iff {S : Type*} [Mul S] {J : Order.Ideal (Set S)} :
    IsLeftInvariant J ↔ ∀ A ∈ J, ∀ x : S, (x * ·) '' A ∈ J := by
  rfl

/-- On a group `G`, preimage-stability and left-invariance of a set ideal `J` coincide. -/
@[to_additive isAddPreimageStable_iff_isAddLeftInvariant
  /-- On an additive group `G`, preimage-stability and left-invariance of a set ideal `J`
  coincide. -/]
theorem isPreimageStable_iff_isLeftInvariant {G : Type*} [Group G] {J : Order.Ideal (Set G)} :
    IsPreimageStable J ↔ IsLeftInvariant J := by
  have hpre : ∀ (x : G) (A : Set G), (fun y ↦ x * y) ⁻¹' A = (x⁻¹ * ·) '' A := fun x A ↦ by
    ext y
    simp
  have himg : ∀ (x : G) (A : Set G), (x * ·) '' A = (fun y ↦ x⁻¹ * y) ⁻¹' A := fun x A ↦ by
    ext y
    simp
  refine ⟨fun h A hA x ↦ ?_, fun h A hA x ↦ ?_⟩
  · rw [himg]
    exact h A hA x⁻¹
  · rw [hpre]
    exact h A hA x⁻¹

/-- In any left topological group `G` (`[Group G] [TopologicalSpace G] [ContinuousConstSMul G G]`),
left multiplication by `g : G` is a homeomorphism `G ≃ₜ G` (requiring neither joint continuity of
multiplication nor continuity of inversion). -/
@[to_additive
  /-- In any left topological additive group `G`
  (`[AddGroup G] [TopologicalSpace G] [ContinuousConstVAdd G G]`), left addition by `g : G` is a
  homeomorphism `G ≃ₜ G`. -/]
def leftMulHomeomorph {G : Type*} [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]
    (g : G) : G ≃ₜ G where
  toFun x := g * x
  invFun x := g⁻¹ * x
  left_inv x := inv_mul_cancel_left g x
  right_inv x := mul_inv_cancel_left g x
  continuous_toFun := continuous_const_smul g
  continuous_invFun := continuous_const_smul g⁻¹

@[to_additive (attr := simp)]
theorem leftMulHomeomorph_apply {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] (g x : G) :
    leftMulHomeomorph g x = g * x := by
  rfl

@[to_additive (attr := simp)]
theorem leftMulHomeomorph_symm_apply {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] (g x : G) :
    (leftMulHomeomorph g).symm x = g⁻¹ * x := by
  rfl

/-- Every left shift in a left topological group is a closed map. -/
@[to_additive
  /-- Every left translation in a left topological additive group is a closed map. -/]
theorem isClosedMap_mul_left_of_continuousConstSMul {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] (g : G) :
    IsClosedMap (fun y : G ↦ g * y) :=
  (leftMulHomeomorph g).isClosedMap

/-- An ideal `J` on a topological group `G` is *nicely exhaustive with respect to* a subsemigroup
`S` if there is an ascending open covering `A : ℕ → Set G` in `J` such that each `(S : Set G) \ A i`
is a nonempty left ideal in `S`. -/
@[to_additive IsAddNicelyExhaustive
  /-- An ideal `J` on a topological additive group `G` is *nicely exhaustive with respect to* an
  additive subsemigroup `S` if there is an ascending open covering `A : ℕ → Set G` in `J` such
  that each `(S : Set G) \ A i` is a nonempty additive left ideal in `S`. -/]
def IsNicelyExhaustive {G : Type*} [Group G] [TopologicalSpace G] (J : Order.Ideal (Set G))
    (S : Subsemigroup G) : Prop :=
  ∃ A : ℕ → Set G, (∀ i, A i ∈ J ∧ IsOpen (A i)) ∧ Monotone A ∧ (⋃ i, A i) = Set.univ ∧
    ∀ i, ((S : Set G) \ A i).Nonempty ∧
      ∀ s ∈ S, ∀ x ∈ (S : Set G) \ A i, s * x ∈ (S : Set G) \ A i

@[to_additive isAddNicelyExhaustive_def]
theorem isNicelyExhaustive_def {G : Type*} [Group G] [TopologicalSpace G] (J : Order.Ideal (Set G))
    (S : Subsemigroup G) :
    IsNicelyExhaustive J S =
      (∃ A : ℕ → Set G, (∀ i, A i ∈ J ∧ IsOpen (A i)) ∧ Monotone A ∧ (⋃ i, A i) = Set.univ ∧
        ∀ i, ((S : Set G) \ A i).Nonempty ∧
          ∀ s ∈ S, ∀ x ∈ (S : Set G) \ A i, s * x ∈ (S : Set G) \ A i) := by
  rfl

@[to_additive (attr := simp, grind =) isAddNicelyExhaustive_iff]
theorem isNicelyExhaustive_iff {G : Type*} [Group G] [TopologicalSpace G]
    {J : Order.Ideal (Set G)} {S : Subsemigroup G} :
    IsNicelyExhaustive J S ↔
      ∃ A : ℕ → Set G, (∀ i, A i ∈ J ∧ IsOpen (A i)) ∧ Monotone A ∧ (⋃ i, A i) = Set.univ ∧
        ∀ i, ((S : Set G) \ A i).Nonempty ∧
          ∀ s ∈ S, ∀ x ∈ (S : Set G) \ A i, s * x ∈ (S : Set G) \ A i := by
  rfl

/-- Every nicely exhaustive ideal is exhaustive. -/
@[to_additive
  /-- Every additively nicely exhaustive ideal is exhaustive. -/]
theorem IsNicelyExhaustive.isExhaustive {G : Type*} [Group G] [TopologicalSpace G]
    {J : Order.Ideal (Set G)} {S : Subsemigroup G} (h : IsNicelyExhaustive J S) :
    IsExhaustive J :=
  let ⟨A, hA, hmono, hcov, _⟩ := h
  ⟨A, hA, hmono, hcov⟩

/-- Bridge linking the left-ideal condition in `IsNicelyExhaustive` to `Semigroup.IsLeftIdeal`. -/
@[to_additive isAddNicelyExhaustive_iff_isAddLeftIdeal
  /-- Bridge linking the additive left-ideal condition in `IsNicelyExhaustive` to
  `AddSemigroup.IsLeftIdeal`. -/]
theorem isNicelyExhaustive_iff_isLeftIdeal {G : Type*} [Group G] [TopologicalSpace G]
    {J : Order.Ideal (Set G)} {S : Subsemigroup G} :
    IsNicelyExhaustive J S ↔
      ∃ A : ℕ → Set G, (∀ i, A i ∈ J ∧ IsOpen (A i)) ∧ Monotone A ∧ (⋃ i, A i) = Set.univ ∧
        ∀ i, Semigroup.IsLeftIdeal S ((Subtype.val : S → G) ⁻¹' (A i)ᶜ) := by
  refine exists_congr fun A ↦ and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl ?_
  refine forall_congr' fun i ↦ ?_
  rw [Semigroup.isLeftIdeal_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.1⟩, hx.2⟩, fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩⟩
  · exact ⟨fun h s p hp ↦ h s.1 s.2 p.1 ⟨p.2, hp⟩ |>.2,
      fun h s hs x hx ↦ ⟨S.mul_mem hs hx.1, h ⟨s, hs⟩ ⟨x, hx.1⟩ hx.2⟩⟩

/-- The set `\mathcal{R}_J(Y)` of `J`-remote ultrafilters on `Y ⊆ X`: ultrafilters `u` on `Y`
such that every `A ∈ J` is disjoint from the closure in `X` of some `U ∈ u`. -/
def jRemoteUltrafilters {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X))
    (Y : Set X) : Set (Ultrafilter Y) :=
  {u : Ultrafilter Y | ∀ A ∈ J, ∃ U ∈ u, Disjoint (closure ((Subtype.val : Y → X) '' U)) A}

theorem jRemoteUltrafilters_def {X : Type*} [TopologicalSpace X] (J : Order.Ideal (Set X))
    (Y : Set X) :
    jRemoteUltrafilters J Y =
      {u : Ultrafilter Y |
        ∀ A ∈ J, ∃ U ∈ u, Disjoint (closure ((Subtype.val : Y → X) '' U)) A} := by
  rfl

@[simp, grind =]
theorem mem_jRemoteUltrafilters_iff {X : Type*} [TopologicalSpace X] {J : Order.Ideal (Set X)}
    {Y : Set X} {u : Ultrafilter Y} :
    u ∈ jRemoteUltrafilters J Y ↔
      ∀ A ∈ J, ∃ U ∈ u, Disjoint (closure ((Subtype.val : Y → X) '' U)) A := by
  rfl

end IdealProperties

end Papers.arxiv_2608_31088
