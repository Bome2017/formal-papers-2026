module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order Types and Finite Hypergraph Ramsey Numbers

This module formalizes the finite hypergraph Ramsey foundations in Section 2.1 of Kumar, Lahiri,
and Seshadhri (`arXiv:2605.23509`): comparison-based functions (`def:comp`), finite hypergraph
Ramsey numbers `r_t(s, w)` and the Erdős–Rado iterated-exponential tower bound (`fact:ramsey`),
and the Simultaneous Ramsey Theorem (`clm:SRT`) together with a Case-1 counterexample to its
secondary max-parameter inequality.

## Main definitions

- `Papers.«arxiv-2605.23509».SameOrderType`: weak order-type equivalence on `Fin k → ℕ`.
- `Papers.«arxiv-2605.23509».orderRank`: canonical weak-order rank vector `Fin k → Fin k`.
- `Papers.«arxiv-2605.23509».IsComparisonBasedOn`: comparison-based restriction (`def:comp`).
- `Papers.«arxiv-2605.23509».IsHypergraphRamsey`, `hypergraphRamsey`: hypergraph Ramsey number
  `r_t(s, w)`.
- `Papers.«arxiv-2605.23509».towerExp`: base-2 iterated-exponential tower.

## Main results

- `Papers.«arxiv-2605.23509».fact_ramsey_tower_bound`: Erdős–Rado tower bound (`fact:ramsey`).
- `Papers.«arxiv-2605.23509».claim_simultaneous_ramsey`: Simultaneous Ramsey (`clm:SRT`).
- `Papers.«arxiv-2605.23509».hypergraphRamsey_le_shifted`: repaired shifted monotonicity bound.
- `Papers.«arxiv-2605.23509».simultaneous_ramsey_max_bound_counterexample`: Case-1 counterexample
  showing `r_2(r_3(3, 2), 2) = 6 > 3 = r_3(r_3(3, 2), 2)`.
-/

namespace Papers.arxiv_2605_23509

open Finset

public section

/-! ### Order Types and Comparison-Based Functions (`def:comp`) -/

/-- Two tuples `x, y : Fin k → ℕ` have the *same order type* if every pairwise comparison
`x i ≤ x j` agrees with `y i ≤ y j`. On injective tuples this coincides with inducing the same
sorting permutation in `Equiv.Perm (Fin k)`. -/
@[expose] def SameOrderType {k : ℕ} (x y : Fin k → ℕ) : Prop :=
  ∀ i j : Fin k, x i ≤ x j ↔ y i ≤ y j

/-- The canonical weak-order rank vector of a tuple `x : Fin k → ℕ`: coordinate `i` counts how
many coordinates `j : Fin k` satisfy `x j < x i`. -/
def orderRank {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : Fin k :=
  ⟨#{j : Fin k | x j < x i}, by
    calc
      #{j : Fin k | x j < x i} < #(univ : Finset (Fin k)) := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro h
        have hi : i ∈ ({j : Fin k | x j < x i} : Finset (Fin k)) := by
          rw [h]; exact Finset.mem_univ i
        simp at hi
      _ = k := by simp⟩

/-- `SameOrderType` is reflexive. -/
theorem sameOrderType_refl {k : ℕ} (x : Fin k → ℕ) : SameOrderType x x :=
  fun _ _ => Iff.rfl

/-- `SameOrderType` is symmetric. -/
theorem sameOrderType_symm {k : ℕ} {x y : Fin k → ℕ} (h : SameOrderType x y) :
    SameOrderType y x :=
  fun i j => (h i j).symm

/-- `SameOrderType` is transitive. -/
theorem sameOrderType_trans {k : ℕ} {x y z : Fin k → ℕ}
    (hxy : SameOrderType x y) (hyz : SameOrderType y z) : SameOrderType x z :=
  fun i j => (hxy i j).trans (hyz i j)

/-- Pairwise comparisons of `orderRank x` match pairwise comparisons of `x`. -/
theorem orderRank_le_iff {k : ℕ} (x : Fin k → ℕ) (i j : Fin k) :
    orderRank x i ≤ orderRank x j ↔ x i ≤ x j := by
  change #{l : Fin k | x l < x i} ≤ #{l : Fin k | x l < x j} ↔ x i ≤ x j
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hss : ({l : Fin k | x l < x j} : Finset (Fin k)) ⊂
        ({l : Fin k | x l < x i} : Finset (Fin k)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun l hl => ?_, fun heq => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hl ⊢
        exact lt_trans hl hlt
      · have hj : j ∈ ({l : Fin k | x l < x i} : Finset (Fin k)) := by
          simp [hlt]
        rw [← heq] at hj
        simp at hj
    exact Nat.not_lt_of_ge hle (Finset.card_lt_card hss)
  · intro hle
    apply Finset.card_le_card
    intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact lt_of_lt_of_le hl hle

/-- Two tuples have the same order type if and only if they have the same `orderRank`. -/
theorem sameOrderType_iff_orderRank_eq {k : ℕ} (x y : Fin k → ℕ) :
    SameOrderType x y ↔ orderRank x = orderRank y := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    change #{j : Fin k | x j < x i} = #{j : Fin k | y j < y i}
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> intro hlt
    · exact not_le.mp fun hle => not_le_of_gt hlt ((h i j).mpr hle)
    · exact not_le.mp fun hle => not_le_of_gt hlt ((h i j).mp hle)
  · intro h i j
    rw [← orderRank_le_iff x i j, ← orderRank_le_iff y i j, h]

/-- A function `f : (Fin k → ℕ) → α` is *comparison-based on `S`* (`def:comp`) if its value on
tuples from `S` depends only on the order type of the tuple. -/
@[expose] def IsComparisonBasedOn {k : ℕ} {α : Type*} (S : Set ℕ) (f : (Fin k → ℕ) → α) : Prop :=
  ∀ x y : Fin k → ℕ, (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → SameOrderType x y → f x = f y

/-- A function `f : (Fin k → ℕ) → α` is globally *comparison-based* (`def:comp`) if it is
comparison-based on all of `ℕ`. -/
def IsComparisonBased {k : ℕ} {α : Type*} (f : (Fin k → ℕ) → α) : Prop :=
  IsComparisonBasedOn Set.univ f

/-- `IsComparisonBasedOn` is monotone with respect to shrinking the subset `S`. -/
theorem IsComparisonBasedOn.mono {k : ℕ} {α : Type*} {S T : Set ℕ} {f : (Fin k → ℕ) → α}
    (hf : IsComparisonBasedOn T f) (hST : S ⊆ T) : IsComparisonBasedOn S f :=
  fun x y hx hy hord => hf x y (fun i => hST (hx i)) (fun i => hST (hy i)) hord

/-- A function is comparison-based on `S` iff it factors through `orderRank` on `S^k`. -/
theorem isComparisonBasedOn_iff_exists_factor {k : ℕ} {α : Type*} [Nonempty α]
    (S : Set ℕ) (f : (Fin k → ℕ) → α) :
    IsComparisonBasedOn S f ↔
      ∃ g : (Fin k → Fin k) → α, ∀ x : Fin k → ℕ, (∀ i, x i ∈ S) → f x = g (orderRank x) := by
  classical
  constructor
  · intro hf
    refine ⟨fun r =>
      if h : ∃ x : Fin k → ℕ, (∀ i, x i ∈ S) ∧ orderRank x = r then f h.choose else
        Classical.arbitrary α, ?_⟩
    intro x hx
    have hex : ∃ y : Fin k → ℕ, (∀ i, y i ∈ S) ∧ orderRank y = orderRank x := ⟨x, hx, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hf x hex.choose hx hex.choose_spec.1
      ((sameOrderType_iff_orderRank_eq x hex.choose).mpr hex.choose_spec.2.symm)
  · rintro ⟨g, hg⟩ x y hx hy hord
    rw [hg x hx, hg y hy, (sameOrderType_iff_orderRank_eq x y).mp hord]

/-- For an injective tuple `x : Fin k → ℕ`, `orderRank x` is a bijection `Fin k ≃ Fin k` (i.e. an
element of the symmetric group `Equiv.Perm (Fin k)`), recovering the permutation formulation in
`def:comp`. -/
noncomputable def inducedPerm {k : ℕ} (x : Fin k → ℕ) (hx : Function.Injective x) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (orderRank x) ((Finite.injective_iff_bijective).mp fun i j hij => by
    have hle1 : x i ≤ x j := (orderRank_le_iff x i j).mp (le_of_eq hij)
    have hle2 : x j ≤ x i := (orderRank_le_iff x j i).mp (le_of_eq hij.symm)
    exact hx (le_antisymm hle1 hle2))

/-- On injective tuples in `S`, a comparison-based function factors through `Equiv.Perm (Fin k)`
via `inducedPerm`, matching `def:comp`. -/
theorem isComparisonBasedOn_exists_perm_factor {k : ℕ} {α : Type*} [Nonempty α]
    {S : Set ℕ} {f : (Fin k → ℕ) → α} (hf : IsComparisonBasedOn S f) :
    ∃ g : Equiv.Perm (Fin k) → α,
      ∀ (x : Fin k → ℕ) (hx : Function.Injective x),
        (∀ i, x i ∈ S) → f x = g (inducedPerm x hx) := by
  obtain ⟨g, hg⟩ := (isComparisonBasedOn_iff_exists_factor S f).mp hf
  refine ⟨fun π => g π, fun x hx hxS => ?_⟩
  rw [hg x hxS]
  rfl

/-- Any comparison-based function of arity `k` takes at most `k ^ k` distinct values on tuples
from `S`. -/
theorem card_image_le_of_isComparisonBasedOn {k : ℕ} {α : Type*} [DecidableEq α]
    {S : Set ℕ} {f : (Fin k → ℕ) → α} (hf : IsComparisonBasedOn S f)
    (A : Finset (Fin k → ℕ)) (hA : ∀ x ∈ A, ∀ i, x i ∈ S) :
    #(A.image f) ≤ k ^ k := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · have : Nonempty α := ⟨f x₀⟩
    obtain ⟨g, hg⟩ := (isComparisonBasedOn_iff_exists_factor S f).mp hf
    have hsub : A.image f ⊆ (A.image orderRank).image g := by
      intro y hy
      rcases mem_image.mp hy with ⟨x, hxA, rfl⟩
      exact mem_image.mpr ⟨orderRank x, mem_image.mpr ⟨x, hxA, rfl⟩, (hg x (hA x hxA)).symm⟩
    calc
      #(A.image f) ≤ #((A.image orderRank).image g) := Finset.card_le_card hsub
      _ ≤ #(A.image orderRank) := Finset.card_image_le
      _ ≤ Fintype.card (Fin k → Fin k) := Finset.card_le_univ _
      _ = k ^ k := by simp

/-! ### Hypergraph Ramsey Numbers `r_t(s, w)` and Erdős–Rado Tower Bound (`fact:ramsey`) -/

/-- A subset `C ⊆ Fin N` is monochromatic for a coloring `χ` of `t`-subsets of `Fin N` if all
`t`-subsets of `C` receive the same color. -/
@[expose] def IsMonochromaticSub {N t w : ℕ} (χ : Finset (Fin N) → Fin w)
    (C : Finset (Fin N)) : Prop :=
  ∀ e₁ e₂ : Finset (Fin N), e₁ ⊆ C → e₂ ⊆ C → e₁.card = t → e₂.card = t → χ e₁ = χ e₂

/-- `IsHypergraphRamsey t s w N` asserts that every `w`-coloring of the `t`-subsets of `Fin N`
admits a monochromatic subset of size `s`. -/
@[expose] def IsHypergraphRamsey (t s w N : ℕ) : Prop :=
  ∀ χ : Finset (Fin N) → Fin w,
    ∃ C : Finset (Fin N), C.card = s ∧ IsMonochromaticSub (t := t) χ C

/-- Monotonicity of `IsHypergraphRamsey` in `N`. -/
theorem IsHypergraphRamsey.mono_N {t s w N N' : ℕ} (h : IsHypergraphRamsey t s w N)
    (hNN' : N ≤ N') : IsHypergraphRamsey t s w N' := by
  intro χ
  let emb : Fin N ↪ Fin N' := Fin.castLEEmb hNN'
  obtain ⟨C, hCs, hmono⟩ := h (fun e => χ (e.map emb))
  refine ⟨C.map emb, by simp [hCs], fun e₁ e₂ he₁ he₂ hc₁ hc₂ => ?_⟩
  let e₁' := C.filter (fun x => emb x ∈ e₁)
  let e₂' := C.filter (fun x => emb x ∈ e₂)
  have hmap₁ : e₁'.map emb = e₁ := by
    ext y
    simp only [e₁', mem_map, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      rcases mem_map.mp (he₁ hy) with ⟨x, hxC, rfl⟩
      exact ⟨x, ⟨hxC, hy⟩, rfl⟩
  have hmap₂ : e₂'.map emb = e₂ := by
    ext y
    simp only [e₂', mem_map, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      rcases mem_map.mp (he₂ hy) with ⟨x, hxC, rfl⟩
      exact ⟨x, ⟨hxC, hy⟩, rfl⟩
  have hcard₁ : e₁'.card = t := by
    have := congrArg Finset.card hmap₁
    simpa [hc₁] using this
  have hcard₂ : e₂'.card = t := by
    have := congrArg Finset.card hmap₂
    simpa [hc₂] using this
  rw [← hmap₁, ← hmap₂]
  exact hmono e₁' e₂' (filter_subset _ _) (filter_subset _ _) hcard₁ hcard₂

/-- Base case `t = 0`: `N = s` suffices because the only `0`-subset is `∅`. -/
theorem isHypergraphRamsey_zero (s w : ℕ) : IsHypergraphRamsey 0 s w s := by
  intro χ
  refine ⟨univ, by simp, fun e₁ e₂ _ _ h₁ h₂ => ?_⟩
  rw [Finset.card_eq_zero.mp h₁, Finset.card_eq_zero.mp h₂]

/-- Base case `t = 1`: pigeonhole gives `IsHypergraphRamsey 1 s w (w * (s - 1) + 1)` for `s ≥ 1`. -/
theorem isHypergraphRamsey_one {s w : ℕ} (hs : 1 ≤ s) :
    IsHypergraphRamsey 1 s w (w * (s - 1) + 1) := by
  intro χ
  by_cases hw : w = 0
  · subst hw
    exact Fin.elim0 (χ ∅)
  · have : Nonempty (Fin w) := ⟨⟨0, Nat.pos_of_ne_zero hw⟩⟩
    have hcard : Fintype.card (Fin w) * (s - 1) < Fintype.card (Fin (w * (s - 1) + 1)) := by
      simp
    obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
      (f := fun x : Fin (w * (s - 1) + 1) => χ {x}) hcard
    have hge : s ≤ #{x : Fin (w * (s - 1) + 1) | χ {x} = c} := by omega
    obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨C, hCcard, fun e₁ e₂ he₁ he₂ h₁ h₂ => ?_⟩
    rcases Finset.card_eq_one.mp h₁ with ⟨x₁, rfl⟩
    rcases Finset.card_eq_one.mp h₂ with ⟨x₂, rfl⟩
    have hx₁ : χ {x₁} = c := (mem_filter.mp (hCsub (he₁ (mem_singleton_self x₁)))).2
    have hx₂ : χ {x₂} = c := (mem_filter.mp (hCsub (he₂ (mem_singleton_self x₂)))).2
    exact hx₁.trans hx₂.symm

/-- Trivial case `w ≤ 1`: `N = s` always suffices. -/
theorem isHypergraphRamsey_of_w_le_one (t s w : ℕ) (hw : w ≤ 1) :
    IsHypergraphRamsey t s w s := by
  intro χ
  refine ⟨univ, by simp, fun e₁ e₂ _ _ _ _ => ?_⟩
  exact Fin.ext (by omega)

/-- Trivial case `s ≤ t`: `N = s` always suffices (at most one `t`-subset of any `s`-set). -/
theorem isHypergraphRamsey_of_s_le_t {t s w : ℕ} (hst : s ≤ t) :
    IsHypergraphRamsey t s w s := by
  intro χ
  refine ⟨univ, by simp, fun e₁ e₂ _ _ h₁ h₂ => ?_⟩
  have hle₁ : e₁.card ≤ s := by simpa using Finset.card_le_univ e₁
  have hle₂ : e₂.card ≤ s := by simpa using Finset.card_le_univ e₂
  have heq₁ : e₁ = univ := Finset.eq_univ_of_card e₁ (by simp; omega)
  have heq₂ : e₂ = univ := Finset.eq_univ_of_card e₂ (by simp; omega)
  rw [heq₁, heq₂]

/-- Multi-color asymmetric graph Ramsey lemma (`t = 2`). -/
private theorem graph_ramsey_asymmetric {α : Type*} {w : ℕ} (hw : 2 ≤ w) :
    ∀ (S : ℕ) (b : Fin w → ℕ), (∀ c, 1 ≤ b c) → (∑ c, (b c - 1)) = S →
      ∀ (U : Finset α), w ^ S ≤ U.card →
        ∀ (χ : Finset α → Fin w),
          ∃ (c : Fin w) (C : Finset α),
            C ⊆ U ∧ C.card = b c ∧
            ∀ e : Finset α, e ⊆ C → e.card = 2 → χ e = c := by
  classical
  intro S
  induction S with
  | zero =>
      intro b hb hS U hU χ
      have hpos : 0 < U.card := lt_of_lt_of_le (by simp) hU
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      let c₀ : Fin w := ⟨0, by omega⟩
      have hbc₀ : b c₀ = 1 := by
        have hzero : ∀ c ∈ (univ : Finset (Fin w)), b c - 1 = 0 :=
          Finset.sum_eq_zero_iff.mp hS
        have h1 := hzero c₀ (mem_univ c₀)
        have h2 := hb c₀
        omega
      refine ⟨c₀, {v}, Finset.singleton_subset_iff.mpr hv, by simp [hbc₀], fun e he he2 => ?_⟩
      have hle := Finset.card_le_card he
      simp at hle
      omega
  | succ S ih =>
      intro b hb hS U hU χ
      by_cases h1 : ∃ c : Fin w, b c = 1
      · rcases h1 with ⟨c₀, hbc₀⟩
        have hpos : 0 < U.card := lt_of_lt_of_le (Nat.one_le_pow _ _ (by omega)) hU
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        refine ⟨c₀, {v}, Finset.singleton_subset_iff.mpr hv, by simp [hbc₀], fun e he he2 => ?_⟩
        have hle := Finset.card_le_card he
        simp at hle
        omega
      · push Not at h1
        have hb2 : ∀ c : Fin w, 2 ≤ b c := fun c => by have := hb c; have := h1 c; omega
        have hpos : 0 < U.card := lt_of_lt_of_le (Nat.one_le_pow _ _ (by omega)) hU
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        let U' := U.erase v
        have hU' : w ^ (S + 1) - 1 ≤ U'.card := by
          rw [Finset.card_erase_of_mem hv]
          omega
        let nbr : Fin w → Finset α := fun c => U'.filter (fun u => χ {v, u} = c)
        have hex : ∃ c : Fin w, w ^ S ≤ (nbr c).card := by
          by_contra hall
          push Not at hall
          have hsum : ∑ c : Fin w, (nbr c).card ≤ w * (w ^ S - 1) := by
            calc
              ∑ c : Fin w, (nbr c).card ≤ ∑ _c : Fin w, (w ^ S - 1) :=
                Finset.sum_le_sum fun c _ => Nat.le_sub_one_of_lt (hall c)
              _ = w * (w ^ S - 1) := by simp
          have hpart : U'.card = ∑ c : Fin w, (nbr c).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext u
              simp only [nbr, mem_biUnion, mem_univ, true_and, mem_filter]
              exact ⟨fun hu => ⟨χ {v, u}, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
            · intro c₁ _ c₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro u hu₁ hu₂
              exact hne ((mem_filter.mp hu₁).2.symm.trans (mem_filter.mp hu₂).2)
          have hpowpos : 1 ≤ w ^ S := Nat.one_le_pow _ _ (by omega)
          have hmul : w * (w ^ S - 1) = w ^ (S + 1) - w := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
          have hpow2 : w ≤ w ^ (S + 1) := by
            calc w = w * 1 := (mul_one w).symm
              _ ≤ w * w ^ S := Nat.mul_le_mul_left w hpowpos
              _ = w ^ (S + 1) := (pow_succ' w S).symm
          omega
        obtain ⟨c₀, hc₀⟩ := hex
        let b' : Fin w → ℕ := Function.update b c₀ (b c₀ - 1)
        have hb' : ∀ c, 1 ≤ b' c := by
          intro c
          by_cases hc : c = c₀
          · subst hc; simp only [b', Function.update_self]; have := hb2 c; omega
          · simp only [b', Function.update_of_ne hc]; exact hb c
        have hS' : ∑ c : Fin w, (b' c - 1) = S := by
          have hdiff : ∑ c : Fin w, (b' c - 1) + 1 = ∑ c : Fin w, (b c - 1) := by
            rw [← Finset.add_sum_erase _ _ (mem_univ c₀),
                ← Finset.add_sum_erase _ (fun c => b c - 1) (mem_univ c₀)]
            have hrest : ∑ c ∈ univ.erase c₀, (b' c - 1) = ∑ c ∈ univ.erase c₀, (b c - 1) := by
              apply Finset.sum_congr rfl
              intro c hc
              simp [b', Function.update_of_ne (mem_erase.mp hc).1]
            rw [hrest]
            simp only [b', Function.update_self]
            have := hb2 c₀
            omega
          omega
        obtain ⟨d, C, hCsub, hCcard, hCmono⟩ := ih b' hb' hS' (nbr c₀) hc₀ χ
        by_cases hd : d = c₀
        · subst hd
          have hvnot : v ∉ C := fun hvC => (mem_erase.mp (mem_filter.mp (hCsub hvC)).1).1 rfl
          refine ⟨d, insert v C, ?_, ?_, ?_⟩
          · intro x hx
            rcases mem_insert.mp hx with rfl | hxC
            · exact hv
            · exact mem_of_mem_erase (mem_filter.mp (hCsub hxC)).1
          · rw [Finset.card_insert_of_notMem hvnot, hCcard]
            simp only [b', Function.update_self]
            have := hb2 d
            omega
          · intro e he he2
            by_cases hve : v ∈ e
            · obtain ⟨u, hu, heq⟩ : ∃ u ∈ C, e = {v, u} := by
                have herase : (e.erase v).card = 1 := by
                  rw [Finset.card_erase_of_mem hve, he2]
                rcases Finset.card_eq_one.mp herase with ⟨u, hu⟩
                have hue : u ∈ e.erase v := by rw [hu]; exact mem_singleton_self u
                have huv : u ≠ v := (mem_erase.mp hue).1
                have huC : u ∈ C := by
                  rcases mem_insert.mp (he (mem_of_mem_erase hue)) with rfl | huC
                  · exact False.elim (huv rfl)
                  · exact huC
                refine ⟨u, huC, ?_⟩
                rw [← Finset.insert_erase hve, hu]
              rw [heq]
              exact (mem_filter.mp (hCsub hu)).2
            · refine hCmono e ?_ he2
              intro x hx
              rcases mem_insert.mp (he hx) with rfl | hxC
              · exact False.elim (hve hx)
              · exact hxC
        · refine ⟨d, C, fun x hx => mem_of_mem_erase (mem_filter.mp (hCsub hx)).1, ?_, hCmono⟩
          rw [hCcard]
          simp [b', Function.update_of_ne hd]

/-- Graph Ramsey bound (`t = 2`): for `w ≥ 2` and `s ≥ 1`,
`IsHypergraphRamsey 2 s w (w ^ (w * (s - 1)))`. -/
theorem isHypergraphRamsey_two {s w : ℕ} (hs : 1 ≤ s) (hw : 2 ≤ w) :
    IsHypergraphRamsey 2 s w (w ^ (w * (s - 1))) := by
  intro χ
  obtain ⟨c, C, _, hCcard, hCmono⟩ :=
    graph_ramsey_asymmetric hw (w * (s - 1)) (fun _ => s) (fun _ => hs)
      (by simp) (univ : Finset (Fin (w ^ (w * (s - 1))))) (by simp) χ
  exact ⟨C, hCcard, fun e₁ e₂ he₁ he₂ h₁ h₂ => (hCmono e₁ he₁ h₁).trans (hCmono e₂ he₂ h₂).symm⟩

/-- Auxiliary recursion for the Erdős–Rado stepping-up cardinality threshold: peeling `r` vertices
while keeping the coloring of `t`-tuples against the remaining pool constant. -/
private def erdosRadoThresh (t w M : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => 1 + w ^ (Nat.choose (M - r) t) * erdosRadoThresh t w M r

private theorem erdosRadoThresh_pos (t w M : ℕ) : ∀ r : ℕ, 1 ≤ erdosRadoThresh t w M r
  | 0 => by simp [erdosRadoThresh]
  | r + 1 => by simp [erdosRadoThresh]

/-- Upper bound on `erdosRadoThresh`: when `w ≥ 2`, `erdosRadoThresh t w M r ≤ w ^ (r*(M^t+1))`. -/
private theorem erdosRadoThresh_le {t w M : ℕ} (hw : 2 ≤ w) :
    ∀ r : ℕ, r ≤ M → erdosRadoThresh t w M r ≤ w ^ (r * (M ^ t + 1)) := by
  intro r
  induction r with
  | zero => intro _; simp [erdosRadoThresh]
  | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have hchoose : Nat.choose (M - r) t ≤ M ^ t := by
        have hch : Nat.choose M t ≤ M ^ t := by
          have hcard := Finset.card_powersetCard t (univ : Finset (Fin M))
          rw [Finset.card_univ, Fintype.card_fin] at hcard
          rw [← hcard]
          let f : {s // s ∈ (univ : Finset (Fin M)).powersetCard t} → (Fin t → Fin M) :=
            fun s => s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
          have hinj : Function.Injective f := by
            intro s₁ s₂ h
            apply Subtype.ext
            have hr := congrArg Set.range h
            simp only [f, Finset.range_orderEmbOfFin, Finset.coe_inj] at hr
            exact hr
          simpa using Fintype.card_le_of_injective f hinj
        exact (Nat.choose_le_choose t (Nat.sub_le M r)).trans hch
      have hpos : 1 ≤ w ^ (Nat.choose (M - r) t) * erdosRadoThresh t w M r :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (erdosRadoThresh_pos t w M r)
      calc
        erdosRadoThresh t w M (r + 1)
            = 1 + w ^ (Nat.choose (M - r) t) * erdosRadoThresh t w M r := rfl
        _ ≤ 2 * (w ^ (Nat.choose (M - r) t) * erdosRadoThresh t w M r) := by omega
        _ ≤ w * (w ^ (M ^ t) * w ^ (r * (M ^ t + 1))) := by
            apply Nat.mul_le_mul hw
            exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hchoose) ih'
        _ = w ^ ((r + 1) * (M ^ t + 1)) := by
            rw [← pow_add, ← pow_succ']
            congr 1
            ring

/-- Invariant for Erdős–Rado vertex peeling. -/
private structure HomPrefix {α : Type*} [DecidableEq α] {t w k : ℕ}
    (χ : Finset α → Fin w) (prev : Fin k → α) (A : Finset α) : Prop where
  disj : ∀ i, prev i ∉ A
  inj : Function.Injective prev
  past_past : ∀ (e : Finset (Fin k)), e.card = t →
    ∀ j₁ j₂ : Fin k, (∀ i ∈ e, i < j₁) → (∀ i ∈ e, i < j₂) →
      χ (insert (prev j₁) (e.image prev)) = χ (insert (prev j₂) (e.image prev))
  past_pool : ∀ (e : Finset (Fin k)), e.card = t →
    ∀ j : Fin k, (∀ i ∈ e, i < j) → ∀ a ∈ A,
      χ (insert (prev j) (e.image prev)) = χ (insert a (e.image prev))
  pool_pool : ∀ (e : Finset (Fin k)), e.card = t →
    ∀ a ∈ A, ∀ b ∈ A,
      χ (insert a (e.image prev)) = χ (insert b (e.image prev))

/-- Lifting a finset of `Fin (k + 1)` whose elements are all `< k` back to `Fin k`. -/
private theorem lift_finset_lt {k : ℕ} (e : Finset (Fin (k + 1)))
    (hlt : ∀ i ∈ e, i.1 < k) :
    ∃ e₀ : Finset (Fin k), e₀.card = e.card ∧ e = e₀.map Fin.castSuccEmb := by
  let e₀ : Finset (Fin k) := univ.filter (fun i => i.castSucc ∈ e)
  have hmap : e₀.map Fin.castSuccEmb = e := by
    ext x
    simp only [e₀, mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      exact ⟨⟨x.1, hlt x hx⟩, hx, Fin.ext rfl⟩
  exact ⟨e₀, by have := congrArg Finset.card hmap; simpa using this, hmap.symm⟩

/-- Erdős–Rado vertex-peeling induction. -/
private theorem erdosRado_peel {α : Type*} [DecidableEq α] {t w : ℕ} (hw : 1 ≤ w)
    (M : ℕ) (χ : Finset α → Fin w) :
    ∀ (r : ℕ) (prev : Fin (M - r) → α) (A : Finset α),
      r ≤ M →
      HomPrefix (t := t) χ prev A →
      erdosRadoThresh t w M r ≤ A.card →
      ∃ (seq : Fin (M + 1) → α),
        Function.Injective seq ∧
        (∀ (e : Finset (Fin (M + 1))), e.card = t →
          ∀ j₁ j₂ : Fin (M + 1), (∀ i ∈ e, i < j₁) → (∀ i ∈ e, i < j₂) →
            χ (insert (seq j₁) (e.image seq)) = χ (insert (seq j₂) (e.image seq))) := by
  intro r
  induction r with
  | zero =>
      intro prev A _ hpref hcard
      have hpos : 0 < A.card := lt_of_lt_of_le (by simp [erdosRadoThresh]) hcard
      obtain ⟨z, hzA⟩ := Finset.card_pos.mp hpos
      let prev' : Fin M → α := fun i => prev ⟨i.1, by omega⟩
      let seq : Fin (M + 1) → α := Fin.snoc prev' z
      have hseq_cast : ∀ i : Fin M, seq i.castSucc = prev' i := fun i => by simp [seq]
      have hseq_last : seq (Fin.last M) = z := by simp [seq]
      have hpref' : HomPrefix (t := t) χ prev' A := by
        refine ⟨fun i => hpref.disj _,
          fun i j hij => Fin.ext (by simpa using congrArg Fin.val (hpref.inj hij)),
          ?_, ?_, ?_⟩
        · intro e he j₁ j₂ h₁ h₂
          let e' : Finset (Fin (M - 0)) := e.map (Fin.castOrderIso (by omega)).toEmbedding
          have himg : e.image prev' = e'.image prev := by
            ext x; simp [e', prev']
          rw [himg]
          exact hpref.past_past e' (by simp [e', he]) ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
            (fun i hi => by rcases mem_map.mp hi with ⟨i₀, hi₀, rfl⟩; exact h₁ i₀ hi₀)
            (fun i hi => by rcases mem_map.mp hi with ⟨i₀, hi₀, rfl⟩; exact h₂ i₀ hi₀)
        · intro e he j hj a ha
          let e' : Finset (Fin (M - 0)) := e.map (Fin.castOrderIso (by omega)).toEmbedding
          have himg : e.image prev' = e'.image prev := by ext x; simp [e', prev']
          rw [himg]
          exact hpref.past_pool e' (by simp [e', he]) ⟨j.1, by omega⟩
            (fun i hi => by rcases mem_map.mp hi with ⟨i₀, hi₀, rfl⟩; exact hj i₀ hi₀) a ha
        · intro e he a ha b hb
          let e' : Finset (Fin (M - 0)) := e.map (Fin.castOrderIso (by omega)).toEmbedding
          have himg : e.image prev' = e'.image prev := by ext x; simp [e', prev']
          rw [himg]
          exact hpref.pool_pool e' (by simp [e', he]) a ha b hb
      refine ⟨seq, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j₀ hij' => ?_) j
          rw [hseq_last, hseq_cast] at hij'
          exact False.elim (hpref'.disj j₀ (hij' ▸ hzA))
        · refine Fin.lastCases (fun hij' => ?_) (fun j₀ hij' => ?_) j
          · rw [hseq_cast, hseq_last] at hij'
            exact False.elim (hpref'.disj i₀ (hij'.symm ▸ hzA))
          · rw [hseq_cast, hseq_cast] at hij'
            exact congrArg Fin.castSucc (hpref'.inj hij')
      · intro e he j₁ j₂ hj₁ hj₂
        have hlt : ∀ i ∈ e, i.1 < M :=
          fun i hi => lt_of_lt_of_le (hj₁ i hi) (Nat.le_of_lt_succ j₁.2)
        obtain ⟨e₀, he₀card, rfl⟩ := lift_finset_lt e hlt
        have himg : (e₀.map Fin.castSuccEmb).image seq = e₀.image prev' := by
          ext x
          simp only [mem_image, mem_map, Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (hseq_cast i).symm⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, ⟨i, hi, rfl⟩, hseq_cast i⟩
        rw [himg]
        have hval : ∀ j : Fin (M + 1), (∀ i ∈ e₀.map Fin.castSuccEmb, i < j) →
            χ (insert (seq j) (e₀.image prev')) = χ (insert z (e₀.image prev')) := by
          intro j hj
          refine Fin.lastCases ?_ (fun j₀ hj₀ => ?_) j hj
          · intro _; rw [hseq_last]
          · rw [hseq_cast]
            exact hpref'.past_pool e₀ (by omega) j₀
              (fun i hi => hj₀ i.castSucc (mem_map.mpr ⟨i, hi, rfl⟩)) z hzA
        exact (hval j₁ hj₁).trans (hval j₂ hj₂).symm
  | succ r ih =>
      intro prev A hr hpref hcard
      have hpos : 0 < A.card := lt_of_lt_of_le (erdosRadoThresh_pos t w M (r + 1)) hcard
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp hpos
      let k := M - (r + 1)
      have hk1 : k + 1 = M - r := by omega
      let prev1 : Fin (k + 1) → α := Fin.snoc prev x
      have hp1_cast : ∀ i : Fin k, prev1 i.castSucc = prev i := fun i => by simp [prev1]
      have hp1_last : prev1 (Fin.last k) = x := by simp [prev1]
      let B := A.erase x
      have hBcard : w ^ (Nat.choose (k + 1) t) * erdosRadoThresh t w M r ≤ B.card := by
        have htr : erdosRadoThresh t w M (r + 1) =
            1 + w ^ (Nat.choose (k + 1) t) * erdosRadoThresh t w M r := by
          simp [erdosRadoThresh, hk1]
        rw [Finset.card_erase_of_mem hxA]
        omega
      let Tset := (univ : Finset (Fin (k + 1))).powersetCard t
      let sig : {y // y ∈ B} → (Tset → Fin w) :=
        fun y e => χ (insert y.1 (e.1.image prev1))
      have hcard_dom : Fintype.card (Tset → Fin w) * erdosRadoThresh t w M r ≤
          Fintype.card {y // y ∈ B} := by
        have hTcard : Fintype.card Tset = Nat.choose (k + 1) t := by simp [Tset]
        rw [Fintype.card_fun, Fintype.card_fin, hTcard, Fintype.card_coe]
        exact hBcard
      have : Nonempty (Tset → Fin w) := ⟨fun _ => ⟨0, by omega⟩⟩
      obtain ⟨g, hgcard⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := sig) hcard_dom
      let A' : Finset α := B.filter (fun y => ∀ e : Tset, χ (insert y (e.1.image prev1)) = g e)
      have hA'card : erdosRadoThresh t w M r ≤ A'.card := by
        let fib : Finset {y // y ∈ B} := univ.filter (fun y => sig y = g)
        have hfib_card : erdosRadoThresh t w M r ≤ fib.card := hgcard
        calc
          erdosRadoThresh t w M r ≤ fib.card := hfib_card
          _ = (fib.image Subtype.val).card :=
              (Finset.card_image_of_injective fib Subtype.val_injective).symm
          _ ≤ A'.card := by
              apply Finset.card_le_card
              intro y hy
              rcases mem_image.mp hy with ⟨⟨y, hyB⟩, hyf, rfl⟩
              rw [mem_filter] at hyf ⊢
              exact ⟨hyB, fun e => congrFun hyf.2 e⟩
      let prev' : Fin (M - r) → α := fun i => prev1 ⟨i.1, by omega⟩
      have hprev'_eq : ∀ e : Finset (Fin (M - r)),
          e.image prev' = (e.map (Fin.castOrderIso hk1.symm).toEmbedding).image prev1 := by
        intro e
        ext y
        simp only [mem_image, mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨⟨a.1, by omega⟩, ⟨a, ha, Fin.ext rfl⟩, rfl⟩
        · rintro ⟨b, ⟨a, ha, hab⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          have hval : a.1 = b.1 := congrArg Fin.val hab
          exact congrArg prev1 (Fin.ext hval)
      have hA'subA : A' ⊆ A := fun y hy => mem_of_mem_erase (mem_filter.mp hy).1
      have hpref1 : HomPrefix (t := t) χ prev1 A' := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i₀ => ?_) i
          · intro hi₀
            rw [hp1_last] at hi₀
            exact (mem_erase.mp (mem_filter.mp hi₀).1).1 rfl
          · intro hi₀
            rw [hp1_cast] at hi₀
            exact hpref.disj i₀ (hA'subA hi₀)
        · intro i j
          refine Fin.lastCases ?_ (fun i₀ => ?_) i
          · refine Fin.lastCases (fun _ => rfl) (fun j₀ hij' => ?_) j
            rw [hp1_last, hp1_cast] at hij'
            exact False.elim (hpref.disj j₀ (hij' ▸ hxA))
          · refine Fin.lastCases (fun hij' => ?_) (fun j₀ hij' => ?_) j
            · rw [hp1_cast, hp1_last] at hij'
              exact False.elim (hpref.disj i₀ (hij'.symm ▸ hxA))
            · rw [hp1_cast, hp1_cast] at hij'
              exact congrArg Fin.castSucc (hpref.inj hij')
        · intro e he j₁ j₂ hj₁ hj₂
          have hlt : ∀ i ∈ e, i.1 < k :=
            fun i hi => lt_of_lt_of_le (hj₁ i hi) (Nat.le_of_lt_succ j₁.2)
          obtain ⟨e₀, he₀card, rfl⟩ := lift_finset_lt e hlt
          have himg : (e₀.map Fin.castSuccEmb).image prev1 = e₀.image prev := by
            ext y
            simp only [mem_image, mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (hp1_cast i).symm⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, ⟨i, hi, rfl⟩, hp1_cast i⟩
          rw [himg]
          have hval : ∀ j : Fin (k + 1), (∀ i ∈ e₀.map Fin.castSuccEmb, i < j) →
              χ (insert (prev1 j) (e₀.image prev)) = χ (insert x (e₀.image prev)) := by
            intro j
            refine Fin.lastCases ?_ (fun j₀ hj₀ => ?_) j
            · intro _; rw [hp1_last]
            · rw [hp1_cast]
              exact hpref.past_pool e₀ (by omega) j₀
                (fun i hi => hj₀ i.castSucc (mem_map.mpr ⟨i, hi, rfl⟩)) x hxA
          exact (hval j₁ hj₁).trans (hval j₂ hj₂).symm
        · intro e he j hj a ha
          have hlt : ∀ i ∈ e, i.1 < k :=
            fun i hi => lt_of_lt_of_le (hj i hi) (Nat.le_of_lt_succ j.2)
          obtain ⟨e₀, he₀card, rfl⟩ := lift_finset_lt e hlt
          have himg : (e₀.map Fin.castSuccEmb).image prev1 = e₀.image prev := by
            ext y
            simp only [mem_image, mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (hp1_cast i).symm⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, ⟨i, hi, rfl⟩, hp1_cast i⟩
          rw [himg]
          revert hj
          refine Fin.lastCases ?_ (fun j₀ hj₀ => ?_) j
          · intro _; rw [hp1_last]
            exact hpref.pool_pool e₀ (by omega) x hxA a (hA'subA ha)
          · rw [hp1_cast]
            exact hpref.past_pool e₀ (by omega) j₀
              (fun i hi => hj₀ i.castSucc (mem_map.mpr ⟨i, hi, rfl⟩)) a (hA'subA ha)
        · intro e he a ha b hb
          have heT : e ∈ Tset := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩
          exact ((mem_filter.mp ha).2 ⟨e, heT⟩).trans ((mem_filter.mp hb).2 ⟨e, heT⟩).symm
      have hpref' : HomPrefix (t := t) χ prev' A' := by
        refine ⟨fun i => hpref1.disj _,
          fun i j hij => Fin.ext (by simpa using congrArg Fin.val (hpref1.inj hij)),
          ?_, ?_, ?_⟩
        · intro e he j₁ j₂ h₁ h₂
          rw [hprev'_eq]
          exact hpref1.past_past _ (by simp [he]) ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
            (fun i hi => by rcases mem_map.mp hi with ⟨i₀, hi₀, rfl⟩; exact h₁ i₀ hi₀)
            (fun i hi => by rcases mem_map.mp hi with ⟨i₀, hi₀, rfl⟩; exact h₂ i₀ hi₀)
        · intro e he j hj a ha
          rw [hprev'_eq]
          exact hpref1.past_pool _ (by simp [he]) ⟨j.1, by omega⟩
            (fun i hi => by rcases mem_map.mp hi with ⟨i₀, hi₀, rfl⟩; exact hj i₀ hi₀) a ha
        · intro e he a ha b hb
          rw [hprev'_eq]
          exact hpref1.pool_pool _ (by simp [he]) a ha b hb
      exact ih prev' A' (by omega) hpref' hA'card

/-- Erdős–Rado stepping-up lemma: from a `t`-hypergraph Ramsey bound `M` for `(s - 1, w)` (with
`t ≥ 1`, `s ≥ 1`, `w ≥ 1`), `erdosRadoThresh t w M M` is a `(t + 1)`-hypergraph Ramsey bound for
`(s, w)`. -/
private theorem isHypergraphRamsey_step_thresh {t s w M : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) (hw : 1 ≤ w)
    (hM : IsHypergraphRamsey t (s - 1) w M) :
    IsHypergraphRamsey (t + 1) s w (erdosRadoThresh t w M M) := by
  intro χ
  let prev0 : Fin (M - M) → Fin (erdosRadoThresh t w M M) := fun i => Fin.elim0 ⟨i.1, by omega⟩
  have hpref0 : HomPrefix (t := t) χ prev0 univ := by
    refine ⟨fun i => Fin.elim0 ⟨i.1, by omega⟩, fun i => Fin.elim0 ⟨i.1, by omega⟩,
      fun e _ j₁ => Fin.elim0 ⟨j₁.1, by omega⟩,
      fun e _ j => Fin.elim0 ⟨j.1, by omega⟩,
      fun e he => ?_⟩
    exfalso
    have hle : e.card ≤ Fintype.card (Fin (M - M)) := Finset.card_le_univ e
    simp only [Fintype.card_fin, Nat.sub_self] at hle
    omega
  obtain ⟨seq, hseq_inj, hseq_hom⟩ :=
    erdosRado_peel hw M χ M prev0 univ (le_refl M) hpref0 (by simp)
  let χ' : Finset (Fin M) → Fin w :=
    fun e => χ (insert (seq (Fin.last M)) (e.image (fun i : Fin M => seq i.castSucc)))
  obtain ⟨Y, hYcard, hYmono⟩ := hM χ'
  let Yimg : Finset (Fin (erdosRadoThresh t w M M)) :=
    Y.image (fun i : Fin M => seq i.castSucc)
  let C := insert (seq (Fin.last M)) Yimg
  have hnotmem : seq (Fin.last M) ∉ Yimg := by
    intro hmem
    rcases mem_image.mp hmem with ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i (hseq_inj hi)
  have hCcard : C.card = s := by
    rw [Finset.card_insert_of_notMem hnotmem]
    have hYimg : Yimg.card = Y.card := Finset.card_image_of_injective Y
      (fun i j hij => Fin.castSucc_injective M (hseq_inj hij))
    rw [hYimg, hYcard]
    omega
  refine ⟨C, hCcard, ?_⟩
  have hCsub : ∀ e : Finset (Fin (erdosRadoThresh t w M M)), e ⊆ C → e.card = t + 1 →
      ∃ e₀ : Finset (Fin M), e₀ ⊆ Y ∧ e₀.card = t ∧ χ e = χ' e₀ := by
    intro e he hecard
    let idxSet : Finset (Fin (M + 1)) :=
      (insert (Fin.last M) (Y.map Fin.castSuccEmb)).filter (fun i => seq i ∈ e)
    have hidx_img : idxSet.image seq = e := by
      ext v
      simp only [idxSet, mem_image, mem_filter, mem_insert, mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨i, ⟨_, hve⟩, rfl⟩; exact hve
      · intro hve
        rcases mem_insert.mp (he hve) with rfl | hvY
        · exact ⟨Fin.last M, ⟨Or.inl rfl, hve⟩, rfl⟩
        · rcases mem_image.mp hvY with ⟨i, hiY, rfl⟩
          exact ⟨i.castSucc, ⟨Or.inr ⟨i, hiY, rfl⟩, hve⟩, rfl⟩
    have hidx_card : idxSet.card = t + 1 := by
      have := Finset.card_image_of_injective idxSet hseq_inj
      rw [hidx_img, hecard] at this
      exact this.symm
    have hidx_ne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
    let jmax := idxSet.max' hidx_ne
    have hjmax_mem : jmax ∈ idxSet := Finset.max'_mem idxSet hidx_ne
    let rest := idxSet.erase jmax
    have hrest_card : rest.card = t := by
      rw [Finset.card_erase_of_mem hjmax_mem, hidx_card]; omega
    have hrest_lt : ∀ i ∈ rest, i < jmax := by
      intro i hi
      exact lt_of_le_of_ne (Finset.le_max' idxSet i (mem_of_mem_erase hi)) (mem_erase.mp hi).1
    have hrest_ltM : ∀ i ∈ rest, i.1 < M := fun i hi =>
      lt_of_lt_of_le (hrest_lt i hi) (Nat.le_of_lt_succ jmax.2)
    obtain ⟨e₀, he₀card, he₀eq⟩ := lift_finset_lt rest hrest_ltM
    have he₀Y : e₀ ⊆ Y := by
      intro i hi
      have himem : i.castSucc ∈ idxSet :=
        mem_of_mem_erase (he₀eq ▸ mem_map.mpr ⟨i, hi, rfl⟩)
      rcases mem_insert.mp (mem_filter.mp himem).1 with hlast | hmap
      · exact False.elim (Fin.castSucc_ne_last i hlast)
      · rcases mem_map.mp hmap with ⟨i', hi'Y, hii'⟩
        exact (Fin.castSucc_injective M hii') ▸ hi'Y
    have he_eq : e = insert (seq jmax) (rest.image seq) := by
      rw [← hidx_img, ← Finset.image_insert, Finset.insert_erase hjmax_mem]
    have hhom := hseq_hom rest hrest_card jmax (Fin.last M) hrest_lt
      (fun i hi => Fin.lt_def.mpr (hrest_ltM i hi))
    have hrest_img : rest.image seq = e₀.image (fun i : Fin M => seq i.castSucc) := by
      rw [he₀eq]
      ext v
      simp only [mem_image, mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨e₀, he₀Y, by omega, ?_⟩
    rw [he_eq, hhom, hrest_img]
  intro e₁ e₂ he₁ he₂ hc₁ hc₂
  obtain ⟨e₁', he₁'Y, he₁'c, hχ₁⟩ := hCsub e₁ he₁ hc₁
  obtain ⟨e₂', he₂'Y, he₂'c, hχ₂⟩ := hCsub e₂ he₂ hc₂
  rw [hχ₁, hχ₂]
  exact hYmono e₁' e₂' he₁'Y he₂'Y he₁'c he₂'c

/-- Existence of finite hypergraph Ramsey numbers for all `t, s, w ∈ ℕ`. -/
theorem exists_isHypergraphRamsey (t : ℕ) : ∀ s w : ℕ, ∃ N, IsHypergraphRamsey t s w N := by
  induction t with
  | zero => exact fun s w => ⟨s, isHypergraphRamsey_zero s w⟩
  | succ t ih =>
      intro s w
      rcases eq_or_ne t 0 with rfl | ht0
      · by_cases hs : s = 0
        · subst hs; exact ⟨0, isHypergraphRamsey_of_s_le_t (Nat.zero_le _)⟩
        · exact ⟨w * (s - 1) + 1, isHypergraphRamsey_one (Nat.one_le_iff_ne_zero.mpr hs)⟩
      · by_cases hs : s = 0
        · subst hs; exact ⟨0, isHypergraphRamsey_of_s_le_t (Nat.zero_le _)⟩
        · by_cases hw : w = 0
          · subst hw; exact ⟨s, isHypergraphRamsey_of_w_le_one _ s 0 (Nat.zero_le 1)⟩
          · obtain ⟨M, hM⟩ := ih (s - 1) w
            exact ⟨erdosRadoThresh t w M M,
              isHypergraphRamsey_step_thresh (Nat.one_le_iff_ne_zero.mpr ht0)
                (Nat.one_le_iff_ne_zero.mpr hs) (Nat.one_le_iff_ne_zero.mpr hw) hM⟩

/-- The hypergraph Ramsey number `r_t(s, w)`: the smallest `N` such that every `w`-coloring of
the `t`-subsets of `Fin N` has a monochromatic subset of size `s`. -/
noncomputable def hypergraphRamsey (t s w : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isHypergraphRamsey t s w)

/-- Specification of `hypergraphRamsey t s w`. -/
theorem hypergraphRamsey_spec (t s w : ℕ) :
    IsHypergraphRamsey t s w (hypergraphRamsey t s w) := by
  classical
  exact Nat.find_spec (exists_isHypergraphRamsey t s w)

/-- Minimality of `hypergraphRamsey t s w`. -/
theorem hypergraphRamsey_le {t s w N : ℕ} (h : IsHypergraphRamsey t s w N) :
    hypergraphRamsey t s w ≤ N := by
  classical
  exact Nat.find_min' (exists_isHypergraphRamsey t s w) h

/-- Base-2 iterated exponential tower of height `h`: `towerExp 0 x = x`,
`towerExp (h + 1) x = 2 ^ (towerExp h x)`. -/
def towerExp : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ towerExp h x

/-- `towerExp h` is monotone in its top exponent. -/
theorem towerExp_mono (h : ℕ) {a b : ℕ} (hab : a ≤ b) : towerExp h a ≤ towerExp h b := by
  induction h with
  | zero => exact hab
  | succ h ih => exact Nat.pow_le_pow_right (by omega) ih

private theorem le_towerExp (h x : ℕ) : x ≤ towerExp h x := by
  induction h with
  | zero => exact le_refl x
  | succ h ih =>
      calc x ≤ towerExp h x := ih
        _ ≤ 2 ^ towerExp h x := Nat.lt_two_pow_self.le

private theorem mul_towerExp_le {h c x : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c) (hx : 2 ≤ x) :
    c * towerExp h x ≤ towerExp h (c * x) := by
  rcases eq_or_ne c 1 with rfl | hc1
  · simp
  have hc2 : 2 ≤ c := by omega
  induction h with
  | zero => omega
  | succ h ih =>
      rcases eq_or_ne h 0 with rfl | hh0
      · simp only [towerExp]
        have h1 : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
        have h2 : c + x ≤ c * x := by nlinarith
        calc c * 2 ^ x ≤ 2 ^ c * 2 ^ x := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (c + x) := (pow_add 2 c x).symm
          _ ≤ 2 ^ (c * x) := Nat.pow_le_pow_right (by omega) h2
      · have ih' := ih (Nat.one_le_iff_ne_zero.mpr hh0)
        simp only [towerExp]
        have h1 : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
        have h2 : 2 ≤ towerExp h x := le_trans hx (le_towerExp h x)
        have h3 : c + towerExp h x ≤ c * towerExp h x := by nlinarith
        calc c * 2 ^ towerExp h x
            ≤ 2 ^ c * 2 ^ towerExp h x := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (c + towerExp h x) := (pow_add 2 c _).symm
          _ ≤ 2 ^ (c * towerExp h x) := Nat.pow_le_pow_right (by omega) h3
          _ ≤ 2 ^ towerExp h (c * x) := Nat.pow_le_pow_right (by omega) ih'

private theorem pow_towerExp_le {h m x : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) (hx : 2 ≤ x) :
    (towerExp h x) ^ m ≤ towerExp h (m * x) := by
  rcases h with _ | h
  · omega
  · simp only [towerExp]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    rcases eq_or_ne h 0 with rfl | hh0
    · simp only [towerExp]; rw [mul_comm]
    · rw [mul_comm]
      exact mul_towerExp_le (Nat.one_le_iff_ne_zero.mpr hh0) hm hx

/-- Erdős–Rado iterated-exponential tower upper bound (`fact:ramsey`): for every uniformity `t ≥ 2`,
there exists a constant `C_t ≥ 1` depending only on `t` such that for all `s ≥ 1` and `w ≥ 2`,
`hypergraphRamsey t s w ≤ towerExp (t - 1) (C_t * w * Nat.clog 2 w * s)`. -/
theorem fact_ramsey_tower_bound (t : ℕ) (ht : 2 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s w : ℕ, 1 ≤ s → 2 ≤ w →
      hypergraphRamsey t s w ≤ towerExp (t - 1) (C * w * Nat.clog 2 w * s) := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases ht2 : t = 1
      · subst ht2
        refine ⟨1, le_refl 1, fun s w hs hw => ?_⟩
        have hle := hypergraphRamsey_le (isHypergraphRamsey_two hs hw)
        have hlog : w ≤ 2 ^ Nat.clog 2 w := Nat.le_pow_clog (by omega) w
        calc
          hypergraphRamsey 2 s w ≤ w ^ (w * (s - 1)) := hle
          _ ≤ (2 ^ Nat.clog 2 w) ^ (w * (s - 1)) := Nat.pow_le_pow_left hlog _
          _ = 2 ^ (Nat.clog 2 w * (w * (s - 1))) := (pow_mul 2 _ _).symm
          _ ≤ 2 ^ (1 * w * Nat.clog 2 w * s) := by
              apply Nat.pow_le_pow_right (by omega)
              calc Nat.clog 2 w * (w * (s - 1))
                  = 1 * w * Nat.clog 2 w * (s - 1) := by ring
                _ ≤ 1 * w * Nat.clog 2 w * s := Nat.mul_le_mul_left _ (Nat.sub_le s 1)
          _ = towerExp (2 - 1) (1 * w * Nat.clog 2 w * s) := rfl
      · have ht' : 2 ≤ t := by omega
        obtain ⟨C, hC1, hC⟩ := ih ht'
        refine ⟨(t + 3) * C, by nlinarith, fun s w hs hw => ?_⟩
        have hclog : 1 ≤ Nat.clog 2 w := Nat.clog_pos (by omega) (by omega)
        by_cases hs1 : s = 1
        · subst hs1
          have h1 : hypergraphRamsey (t + 1) 1 w ≤ 1 :=
            hypergraphRamsey_le (isHypergraphRamsey_of_s_le_t (by omega))
          have harg : 1 ≤ (t + 3) * C * w * Nat.clog 2 w * 1 := by
            have ha : 1 ≤ (t + 3) * C := Nat.mul_pos (by omega) hC1
            have hb : 1 ≤ (t + 3) * C * w := Nat.mul_pos ha (by omega)
            have hc : 1 ≤ (t + 3) * C * w * Nat.clog 2 w := Nat.mul_pos hb hclog
            omega
          exact le_trans h1 (le_trans harg (le_towerExp _ _))
        · have hs2 : 1 ≤ s - 1 := by omega
          let M := hypergraphRamsey t (s - 1) w
          have hstep : hypergraphRamsey (t + 1) s w ≤ erdosRadoThresh t w M M :=
            hypergraphRamsey_le (isHypergraphRamsey_step_thresh (by omega) hs (by omega)
              (hypergraphRamsey_spec t (s - 1) w))
          have hthresh : erdosRadoThresh t w M M ≤ w ^ (M * (M ^ t + 1)) :=
            erdosRadoThresh_le hw M (le_refl M)
          have hMle : M ≤ towerExp (t - 1) (C * w * Nat.clog 2 w * s) := by
            have h1 := hC (s - 1) w hs2 hw
            exact le_trans h1 (towerExp_mono (t - 1) (Nat.mul_le_mul_left _ (Nat.sub_le s 1)))
          let A := C * w * Nat.clog 2 w * s
          have hA2 : 2 ≤ A := by
            have h1 : 2 ≤ C * w := by nlinarith
            have h2 : 2 ≤ C * w * Nat.clog 2 w := le_trans h1 (Nat.le_mul_of_pos_right _ hclog)
            exact le_trans h2 (Nat.le_mul_of_pos_right _ hs)
          have hMpos : 1 ≤ towerExp (t - 1) A := le_trans (by omega) (le_towerExp (t - 1) A)
          have hMbound : M * (M ^ t + 1) ≤ 2 * (towerExp (t - 1) A) ^ (t + 1) := by
            have h1 : M ^ t + 1 ≤ 2 * (towerExp (t - 1) A) ^ t := by
              have hpow : M ^ t ≤ (towerExp (t - 1) A) ^ t := Nat.pow_le_pow_left hMle t
              have hpos' : 1 ≤ (towerExp (t - 1) A) ^ t := Nat.one_le_pow _ _ hMpos
              omega
            calc
              M * (M ^ t + 1) ≤ towerExp (t - 1) A * (2 * (towerExp (t - 1) A) ^ t) :=
                Nat.mul_le_mul hMle h1
              _ = 2 * (towerExp (t - 1) A) ^ (t + 1) := by rw [pow_succ']; ring
          have hlog : w ≤ 2 ^ Nat.clog 2 w := Nat.le_pow_clog (by omega) w
          have hexp : Nat.clog 2 w * (M * (M ^ t + 1)) ≤ towerExp (t - 1) ((t + 3) * A) := by
            have hclog_le : 2 * Nat.clog 2 w ≤ towerExp (t - 1) A := by
              have h1 : 2 * Nat.clog 2 w ≤ A := by
                have hcw : 2 ≤ C * w := by nlinarith
                have h2 : 2 * Nat.clog 2 w ≤ C * w * Nat.clog 2 w := Nat.mul_le_mul_right _ hcw
                exact le_trans h2 (Nat.le_mul_of_pos_right _ hs)
              exact le_trans h1 (le_towerExp (t - 1) A)
            calc
              Nat.clog 2 w * (M * (M ^ t + 1))
                  ≤ Nat.clog 2 w * (2 * (towerExp (t - 1) A) ^ (t + 1)) :=
                    Nat.mul_le_mul_left _ hMbound
              _ = (2 * Nat.clog 2 w) * (towerExp (t - 1) A) ^ (t + 1) := by ring
              _ ≤ towerExp (t - 1) A * (towerExp (t - 1) A) ^ (t + 1) :=
                    Nat.mul_le_mul_right _ hclog_le
              _ = (towerExp (t - 1) A) ^ (t + 2) := by ring
              _ ≤ towerExp (t - 1) ((t + 2) * A) :=
                    pow_towerExp_le (by omega) (by omega) hA2
              _ ≤ towerExp (t - 1) ((t + 3) * A) :=
                    towerExp_mono (t - 1) (Nat.mul_le_mul_right A (by omega))
          have htEq : t + 1 - 1 = (t - 1) + 1 := by omega
          rw [htEq, towerExp]
          calc
            hypergraphRamsey (t + 1) s w
                ≤ w ^ (M * (M ^ t + 1)) := le_trans hstep hthresh
            _ ≤ (2 ^ Nat.clog 2 w) ^ (M * (M ^ t + 1)) := Nat.pow_le_pow_left hlog _
            _ = 2 ^ (Nat.clog 2 w * (M * (M ^ t + 1))) := (pow_mul 2 _ _).symm
            _ ≤ 2 ^ towerExp (t - 1) ((t + 3) * A) := Nat.pow_le_pow_right (by omega) hexp
            _ = 2 ^ towerExp (t - 1) ((t + 3) * C * w * Nat.clog 2 w * s) := by
                congr 2; dsimp only [A]; ring

/-! ### Simultaneous Ramsey Theorem (`clm:SRT`) and Case-1 Counterexample -/

/-- Simultaneous Ramsey Theorem (`clm:SRT`, primary bound): for any `t, s, w, t', s', w'` and
`c = max s s'`, `N = r_t(r_{t'}(c, w'), w)` guarantees a common monochromatic subset of size `c`
for every pair of colorings `χ` (on `t`-subsets) and `χ'` (on `t'`-subsets). -/
theorem claim_simultaneous_ramsey (t s w t' s' w' : ℕ) :
    let c := max s s'
    let N := hypergraphRamsey t (hypergraphRamsey t' c w') w
    ∀ (χ : Finset (Fin N) → Fin w) (χ' : Finset (Fin N) → Fin w'),
      ∃ X : Finset (Fin N),
        X.card = c ∧ IsMonochromaticSub (t := t) χ X ∧ IsMonochromaticSub (t := t') χ' X := by
  intro c N χ χ'
  let M := hypergraphRamsey t' c w'
  obtain ⟨Y, hYcard, hYmono⟩ := hypergraphRamsey_spec t M w χ
  let emb : Fin M ↪ Fin N := (Y.orderEmbOfFin hYcard).toEmbedding
  obtain ⟨Z, hZcard, hZmono⟩ := hypergraphRamsey_spec t' c w' (fun e => χ' (e.map emb))
  refine ⟨Z.map emb, by simp [hZcard], ?_, ?_⟩
  · intro e₁ e₂ he₁ he₂ hc₁ hc₂
    have hZsub : Z.map emb ⊆ Y := by
      intro x hx
      rcases mem_map.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem Y hYcard i
    exact hYmono e₁ e₂ (he₁.trans hZsub) (he₂.trans hZsub) hc₁ hc₂
  · intro e₁ e₂ he₁ he₂ hc₁ hc₂
    let e₁' := Z.filter (fun i => emb i ∈ e₁)
    let e₂' := Z.filter (fun i => emb i ∈ e₂)
    have hmap₁ : e₁'.map emb = e₁ := by
      ext y
      simp only [e₁', mem_map, mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hy
        rcases mem_map.mp (he₁ hy) with ⟨i, hiZ, rfl⟩
        exact ⟨i, ⟨hiZ, hy⟩, rfl⟩
    have hmap₂ : e₂'.map emb = e₂ := by
      ext y
      simp only [e₂', mem_map, mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hy
        rcases mem_map.mp (he₂ hy) with ⟨i, hiZ, rfl⟩
        exact ⟨i, ⟨hiZ, hy⟩, rfl⟩
    have hc₁' : e₁'.card = t' := by
      have := congrArg Finset.card hmap₁; simpa [hc₁] using this
    have hc₂' : e₂'.card = t' := by
      have := congrArg Finset.card hmap₂; simpa [hc₂] using this
    rw [← hmap₁, ← hmap₂]
    exact hZmono e₁' e₂' (filter_subset _ _) (filter_subset _ _) hc₁' hc₂'

/-- Repaired monotonicity bound for hypergraph Ramsey numbers: when `t ≤ a` and `w ≤ b`,
`r_t(s, w) ≤ r_a(s + (a - t), b)`. -/
theorem hypergraphRamsey_le_shifted {t a s w b : ℕ} (hta : t ≤ a) (hwb : w ≤ b) :
    hypergraphRamsey t s w ≤ hypergraphRamsey a (s + (a - t)) b := by
  apply hypergraphRamsey_le
  intro χ
  let N := hypergraphRamsey a (s + (a - t)) b
  let lift : Fin w → Fin b := fun c => ⟨c.1, lt_of_lt_of_le c.2 hwb⟩
  have hlift_inj : Function.Injective lift := fun c₁ c₂ h =>
    Fin.ext (congrArg (fun x : Fin b => x.1) h)
  let χ' : Finset (Fin N) → Fin b := fun A =>
    if hA : A.card = a then
      lift (χ (univ.image fun i : Fin t =>
        A.orderEmbOfFin hA ⟨i.1, lt_of_lt_of_le i.2 hta⟩))
    else
      lift (χ ∅)
  obtain ⟨X, hXcard, hXmono⟩ := hypergraphRamsey_spec a (s + (a - t)) b χ'
  let eX := X.orderEmbOfFin hXcard
  let C : Finset (Fin N) := univ.image (fun i : Fin s => eX ⟨i.1, by omega⟩)
  let top : Finset (Fin N) := univ.image (fun i : Fin (a - t) => eX ⟨s + i.1, by omega⟩)
  have hCcard : C.card = s := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact Fin.ext (by simpa using congrArg Fin.val (eX.injective hij))
  have htop_card : top.card = a - t := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have := congrArg Fin.val (eX.injective hij)
      simp at this
      exact Fin.ext (by omega)
  have hlt_top : ∀ x ∈ C, ∀ y ∈ top, x < y := by
    intro x hx y hy
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    rcases mem_image.mp hy with ⟨j, _, rfl⟩
    exact eX.strictMono (Fin.lt_def.mpr (by simp; omega))
  have hdisj : Disjoint C top := by
    rw [Finset.disjoint_left]
    intro x hxC hxT
    exact lt_irrefl x (hlt_top x hxC x hxT)
  have hCsubX : C ⊆ X := by
    intro x hx
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem X hXcard _
  have htopsubX : top ⊆ X := by
    intro x hx
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem X hXcard _
  have hrecover : ∀ e : Finset (Fin N), e ⊆ C → e.card = t →
      χ' (e ∪ top) = lift (χ e) := by
    intro e he hce
    have hdisj_e : Disjoint e top := Disjoint.mono_left he hdisj
    have hcard_u : (e ∪ top).card = a := by
      rw [Finset.card_union_of_disjoint hdisj_e, hce, htop_card]
      omega
    simp only [χ', hcard_u, ↓reduceDIte]
    congr 1
    let g : Fin a → Fin N := fun idx =>
      if h : idx.1 < t then e.orderEmbOfFin hce ⟨idx.1, h⟩
      else top.orderEmbOfFin htop_card ⟨idx.1 - t, by omega⟩
    have hg_mem : ∀ idx : Fin a, g idx ∈ e ∪ top := by
      intro idx
      by_cases h : idx.1 < t
      · simp only [g, h, ↓reduceDIte]
        exact mem_union_left top (Finset.orderEmbOfFin_mem e hce _)
      · simp only [g, h, ↓reduceDIte]
        exact mem_union_right e (Finset.orderEmbOfFin_mem top htop_card _)
    have hg_mono : StrictMono g := by
      intro i j hij
      by_cases hi : i.1 < t <;> by_cases hj : j.1 < t
      · simp only [g, hi, hj, ↓reduceDIte]
        exact (e.orderEmbOfFin hce).strictMono hij
      · simp only [g, hi, hj, ↓reduceDIte]
        exact hlt_top _ (he (Finset.orderEmbOfFin_mem e hce _)) _
          (Finset.orderEmbOfFin_mem top htop_card _)
      · omega
      · simp only [g, hi, hj, ↓reduceDIte]
        exact (top.orderEmbOfFin htop_card).strictMono (Fin.lt_def.mpr (by dsimp; omega))
    have hg_eq : g = (e ∪ top).orderEmbOfFin hcard_u :=
      Finset.orderEmbOfFin_unique hcard_u hg_mem hg_mono
    congr 1
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rw [← hg_eq]
      simp only [g, i.2, ↓reduceDIte]
      exact Finset.orderEmbOfFin_mem e hce i
    · intro hx
      have hrange : x ∈ Set.range (e.orderEmbOfFin hce) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hrange with ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [← hg_eq]
      simp [g, i.2]
  refine ⟨C, hCcard, fun e₁ e₂ he₁ he₂ hc₁ hc₂ => ?_⟩
  apply hlift_inj
  rw [← hrecover e₁ he₁ hc₁, ← hrecover e₂ he₂ hc₂]
  have hu₁ : (e₁ ∪ top).card = a := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left he₁ hdisj), hc₁, htop_card]; omega
  have hu₂ : (e₂ ∪ top).card = a := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left he₂ hdisj), hc₂, htop_card]; omega
  exact hXmono (e₁ ∪ top) (e₂ ∪ top)
    (Finset.union_subset (he₁.trans hCsubX) htopsubX)
    (Finset.union_subset (he₂.trans hCsubX) htopsubX) hu₁ hu₂

/-- Exact value `r_3(3, 2) = 3`. -/
theorem hypergraphRamsey_three_three_two : hypergraphRamsey 3 3 2 = 3 := by
  apply le_antisymm
  · exact hypergraphRamsey_le (isHypergraphRamsey_of_s_le_t (le_refl 3))
  · by_contra hlt
    push Not at hlt
    have hle : hypergraphRamsey 3 3 2 ≤ 2 := by omega
    have h2 : IsHypergraphRamsey 3 3 2 2 := (hypergraphRamsey_spec 3 3 2).mono_N hle
    obtain ⟨C, hCcard, _⟩ := h2 (fun _ => 0)
    have : C.card ≤ 2 := by simpa using Finset.card_le_univ C
    omega

/-- Exact value `r_2(3, 2) = 6` (classic party-problem Ramsey number `R(3, 3) = 6`). -/
theorem hypergraphRamsey_two_three_two : hypergraphRamsey 2 3 2 = 6 := by
  apply le_antisymm
  · apply hypergraphRamsey_le
    intro χ
    let v₀ : Fin 6 := 0
    let U := (univ : Finset (Fin 6)).erase v₀
    let red := U.filter (fun u => χ {v₀, u} = 0)
    let blue := U.filter (fun u => χ {v₀, u} = 1)
    have hpart : red.card + blue.card = 5 := by
      have hdisj : Disjoint red blue := by
        rw [Finset.disjoint_left]
        intro u h0 h1
        have := ((mem_filter.mp h0).2).symm.trans (mem_filter.mp h1).2
        exact absurd this (by decide)
      have hunion : red ∪ blue = U := by
        ext u
        simp only [red, blue, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hu
          have hfin : χ {v₀, u} = 0 ∨ χ {v₀, u} = 1 := by
            rcases χ {v₀, u} with ⟨val, hval⟩
            have h01 : val = 0 ∨ val = 1 := by omega
            exact h01.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
          exact hfin.elim (fun h => Or.inl ⟨hu, h⟩) (fun h => Or.inr ⟨hu, h⟩)
      have hU : U.card = 5 := by simp [U]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hU]
    have hmain : ∀ (c : Fin 2) (S : Finset (Fin 6)),
        S ⊆ U → 3 ≤ S.card → (∀ u ∈ S, χ {v₀, u} = c) →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ IsMonochromaticSub (t := 2) χ C := by
      intro c S hSU hScard hScol
      by_cases hex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ χ {a, b} = c
      · rcases hex with ⟨a, haS, b, hbS, hab, hcab⟩
        have hav₀ : v₀ ≠ a := Ne.symm (mem_erase.mp (hSU haS)).1
        have hbv₀ : v₀ ≠ b := Ne.symm (mem_erase.mp (hSU hbS)).1
        refine ⟨{v₀, a, b}, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
          simp [hav₀, hbv₀]
        · have hval : ∀ e : Finset (Fin 6), e ⊆ {v₀, a, b} → e.card = 2 → χ e = c := by
            intro e he he2
            rcases Finset.card_eq_two.mp he2 with ⟨x, y, hxy, rfl⟩
            have hx : x = v₀ ∨ x = a ∨ x = b := by
              simpa [mem_insert, mem_singleton] using he (mem_insert_self x {y})
            have hy : y = v₀ ∨ y = a ∨ y = b := by
              simpa [mem_insert, mem_singleton] using he (mem_insert_of_mem (mem_singleton_self y))
            rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
            · exact False.elim (hxy (hx.trans hy.symm))
            · exact hScol a haS
            · exact hScol b hbS
            · rw [Finset.pair_comm]; exact hScol a haS
            · exact False.elim (hxy (hx.trans hy.symm))
            · exact hcab
            · rw [Finset.pair_comm]; exact hScol b hbS
            · rw [Finset.pair_comm]; exact hcab
            · exact False.elim (hxy (hx.trans hy.symm))
          exact fun e₁ e₂ he₁ he₂ hc₁ hc₂ => (hval e₁ he₁ hc₁).trans (hval e₂ he₂ hc₂).symm
      · push Not at hex
        obtain ⟨C, hCS, hC3⟩ := Finset.exists_subset_card_eq hScard
        refine ⟨C, hC3, fun e₁ e₂ he₁ he₂ hc₁ hc₂ => ?_⟩
        have hne : ∀ e : Finset (Fin 6), e ⊆ C → e.card = 2 → χ e ≠ c := by
          intro e he he2
          rcases Finset.card_eq_two.mp he2 with ⟨x, y, hxy, rfl⟩
          exact hex x (hCS (he (mem_insert_self x {y}))) y
            (hCS (he (mem_insert_of_mem (mem_singleton_self y)))) hxy
        have h1 := hne e₁ he₁ hc₁
        have h2 := hne e₂ he₂ hc₂
        have hc1 : (χ e₁).1 ≠ c.1 := fun h => h1 (Fin.ext h)
        have hc2 : (χ e₂).1 ≠ c.1 := fun h => h2 (Fin.ext h)
        exact Fin.ext (by omega)
    by_cases hred : 3 ≤ red.card
    · exact hmain 0 red (filter_subset _ _) hred (fun u hu => (mem_filter.mp hu).2)
    · exact hmain 1 blue (filter_subset _ _) (by omega) (fun u hu => (mem_filter.mp hu).2)
  · by_contra hlt
    push Not at hlt
    have hle : hypergraphRamsey 2 3 2 ≤ 5 := by omega
    have h5 : IsHypergraphRamsey 2 3 2 5 := (hypergraphRamsey_spec 2 3 2).mono_N hle
    let χ : Finset (Fin 5) → Fin 2 := fun e =>
      if ∃ a ∈ e, ∃ b ∈ e, ((a.1 + 1) % 5 = b.1) then 0 else 1
    obtain ⟨C, hC3, hCmono⟩ := h5 χ
    have hno : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        ¬ (χ {a, b} = χ {a, c} ∧ χ {a, b} = χ {b, c}) := by
      decide
    rcases Finset.card_eq_three.mp hC3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 : χ {a, b} = χ {a, c} :=
      hCmono {a, b} {a, c} (by intro x hx; simp at hx ⊢; tauto)
        (by intro x hx; simp at hx ⊢; tauto) (Finset.card_pair hab) (Finset.card_pair hac)
    have h2 : χ {a, b} = χ {b, c} :=
      hCmono {a, b} {b, c} (by intro x hx; simp at hx ⊢; tauto)
        (by intro x hx; simp at hx ⊢; tauto) (Finset.card_pair hab) (Finset.card_pair hbc)
    exact hno a b c hab hac hbc ⟨h1, h2⟩

/-- Case-1 counterexample to the secondary max-parameter inequality in `clm:SRT` (`main.tex` L758):
for `(t, s, w, t', s', w') = (2, 3, 2, 3, 3, 2)` (`c = 3`, `a = 3`, `b = 2`),
`r_2(r_3(3, 2), 2) = 6 > 3 = r_3(r_3(3, 2), 2)`. -/
theorem simultaneous_ramsey_max_bound_counterexample :
    hypergraphRamsey 2 (hypergraphRamsey 3 3 2) 2 = 6 ∧
    hypergraphRamsey 3 (hypergraphRamsey 3 3 2) 2 = 3 ∧
    ¬ (hypergraphRamsey 2 (hypergraphRamsey 3 3 2) 2 ≤
        hypergraphRamsey 3 (hypergraphRamsey 3 3 2) 2) := by
  rw [hypergraphRamsey_three_three_two, hypergraphRamsey_two_three_two,
      hypergraphRamsey_three_three_two]
  omega

end

end Papers.arxiv_2605_23509
