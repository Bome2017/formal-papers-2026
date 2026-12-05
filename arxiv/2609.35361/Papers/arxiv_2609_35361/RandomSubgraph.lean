module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddie Illingworth, Raphael Steiner,
   "Disproof of the dominating Hadwiger conjecture", arXiv:2609.35361,
   https://arxiv.org/abs/2609.35361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35361.SuzukiTitsGraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Random Bipartite Subgraphs and Finite Product Counting

This module defines the random 2-colored spanning subgraph model on the Suzuki--Tits graph
`suzukiTitsGraph h` over `𝔽_q` (`q = 2 ^ (2 * h + 1)`) together with the deterministic and
combinatorial counting primitives used to prove `lem:random`:

1. **Random 2-colored spanning subgraphs**: `ColoringSample h` and `randomSubgraph h ω`, which
   retains the bichromatic edges of a `Bool`-coloring `ω C` on each special clique
   `C ∈ suzukiTitsCliques h`, yielding a triangle-free spanning subgraph
   (`randomSubgraph_le`, `randomSubgraph_cliqueFree_three`) whose restriction to each
   `C ∈ suzukiTitsCliques h` is complete bipartite (`randomSubgraph_bipartite_on_clique`).
2. **Product counting and rational Chernoff bounds**: exact finite-product counting lemmas
   (`card_pi_forall_mem_mul_pow_eq`, `card_pi_forall_mem_mul_pow`), `Bool`-function counting
   identities (`card_filter_boolFun_true`, `card_filter_boolFun_false`, `card_boolFun_ne_pair`,
   `card_boolFun_const_on`), and elementary rational Chernoff tail bounds
   (`sum_choose_le_chernoff`, `exists_nat_pow_mul_lt`).

## Main declarations

- `Papers.arxiv_2609_35361.ColoringSample`, `Papers.arxiv_2609_35361.randomSubgraph`,
  `Papers.arxiv_2609_35361.randomSubgraph_def`,
  `Papers.arxiv_2609_35361.randomSubgraph_adj_iff`.
- `Papers.arxiv_2609_35361.randomSubgraph_le`,
  `Papers.arxiv_2609_35361.randomSubgraph_adj_iff_of_mem`,
  `Papers.arxiv_2609_35361.randomSubgraph_cliqueFree_three`,
  `Papers.arxiv_2609_35361.randomSubgraph_bipartite_on_clique`.
- `Papers.arxiv_2609_35361.card_pi_forall_mem_mul_pow_eq`,
  `Papers.arxiv_2609_35361.card_pi_forall_mem_mul_pow`,
  `Papers.arxiv_2609_35361.card_filter_boolFun_true`,
  `Papers.arxiv_2609_35361.card_filter_boolFun_false`,
  `Papers.arxiv_2609_35361.card_boolFun_ne_pair`,
  `Papers.arxiv_2609_35361.card_boolFun_const_on`,
  `Papers.arxiv_2609_35361.sum_choose_le_chernoff`,
  `Papers.arxiv_2609_35361.exists_nat_pow_mul_lt`.

## Source correspondence

- `main.tex`, Section 3.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_35361

noncomputable section

private abbrev Vec4 (h : ℕ) := Fin 4 → GaloisField 2 (2 * h + 1)

/-! ### 1. Random 2-colored subgraphs and deterministic properties -/

/-- Sample space of independent `Bool`-colorings on the vertex sets of all cliques
`C ∈ suzukiTitsCliques h`. -/
abbrev ColoringSample (h : ℕ) : Type :=
  ∀ C : suzukiTitsCliques h, C.1 → Bool

/-- Spanning subgraph of `suzukiTitsGraph h` obtained by retaining, on each clique
`C ∈ suzukiTitsCliques h`, all edges bichromatic under the `Bool`-coloring `ω C`. -/
def randomSubgraph (h : ℕ) (ω : ColoringSample h) :
    SimpleGraph (Fin 4 → GaloisField 2 (2 * h + 1)) where
  Adj u v := ∃ C : suzukiTitsCliques h,
    ∃ (hu : u ∈ C.1) (hv : v ∈ C.1), ω C ⟨u, hu⟩ ≠ ω C ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨C, hu, hv, hne⟩ ↦ ⟨C, hv, hu, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, hne⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `randomSubgraph`. -/
theorem randomSubgraph_def (h : ℕ) (ω : ColoringSample h) :
    randomSubgraph h ω =
      { Adj := fun u v ↦ ∃ C : suzukiTitsCliques h,
          ∃ (hu : u ∈ C.1) (hv : v ∈ C.1), ω C ⟨u, hu⟩ ≠ ω C ⟨v, hv⟩
        symm := ⟨fun _ _ ⟨C, hu, hv, hne⟩ ↦ ⟨C, hv, hu, hne.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, _, hne⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency characterization in `randomSubgraph h ω`. -/
@[simp]
theorem randomSubgraph_adj_iff (h : ℕ) (ω : ColoringSample h)
    (u v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (randomSubgraph h ω).Adj u v ↔
      ∃ C : suzukiTitsCliques h,
        ∃ (hu : u ∈ C.1) (hv : v ∈ C.1), ω C ⟨u, hu⟩ ≠ ω C ⟨v, hv⟩ :=
  Iff.rfl

/-- `randomSubgraph h ω` is a spanning subgraph of `suzukiTitsGraph h`. -/
theorem randomSubgraph_le (h : ℕ) (ω : ColoringSample h) :
    randomSubgraph h ω ≤ suzukiTitsGraph h := by
  rintro u v ⟨C, hu, hv, hne⟩
  have huv : u ≠ v := fun heq ↦ hne (by subst heq; rfl)
  exact (isNClique_of_mem_suzukiTitsCliques h C.2).isClique hu hv huv

/-- Inside any special clique `C ∈ suzukiTitsCliques h`, adjacency in `randomSubgraph h ω` reduces
to having distinct `ω C`-colors. -/
theorem randomSubgraph_adj_iff_of_mem (h : ℕ) (ω : ColoringSample h)
    {C : suzukiTitsCliques h} {u v : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hu : u ∈ C.1) (hv : v ∈ C.1) :
    (randomSubgraph h ω).Adj u v ↔ ω C ⟨u, hu⟩ ≠ ω C ⟨v, hv⟩ := by
  refine ⟨fun ⟨C', hu', hv', hne⟩ ↦ ?_, fun hne ↦ ⟨C, hu, hv, hne⟩⟩
  have huv : u ≠ v := fun heq ↦ hne (by subst heq; rfl)
  obtain ⟨_, _, huniq⟩ := existsUnique_clique_of_adj h
    ((isNClique_of_mem_suzukiTitsCliques h C.2).isClique hu hv huv)
  have hCC' : C' = C := Subtype.ext
    ((huniq C'.1 ⟨C'.2, hu', hv'⟩).trans (huniq C.1 ⟨C.2, hu, hv⟩).symm)
  subst hCC'
  exact hne

/-- `randomSubgraph h ω` is always triangle-free (`CliqueFree 3`). -/
theorem randomSubgraph_cliqueFree_three (h : ℕ) (ω : ColoringSample h) :
    (randomSubgraph h ω).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨C, hC, hsC⟩ := exists_clique_of_isNClique_three h (hs.mono (randomSubgraph_le h ω))
  rcases Finset.card_eq_three.mp hs.card_eq with ⟨x₁, x₂, x₃, h12, h13, h23, hs_eq⟩
  have hx₁ : x₁ ∈ C := hsC (hs_eq ▸ by simp)
  have hx₂ : x₂ ∈ C := hsC (hs_eq ▸ by simp)
  have hx₃ : x₃ ∈ C := hsC (hs_eq ▸ by simp)
  have hω12 : ω ⟨C, hC⟩ ⟨x₁, hx₁⟩ ≠ ω ⟨C, hC⟩ ⟨x₂, hx₂⟩ :=
    (randomSubgraph_adj_iff_of_mem h ω hx₁ hx₂).mp
      (hs.isClique (hs_eq ▸ by simp) (hs_eq ▸ by simp) h12)
  have hω13 : ω ⟨C, hC⟩ ⟨x₁, hx₁⟩ ≠ ω ⟨C, hC⟩ ⟨x₃, hx₃⟩ :=
    (randomSubgraph_adj_iff_of_mem h ω hx₁ hx₃).mp
      (hs.isClique (hs_eq ▸ by simp) (hs_eq ▸ by simp) h13)
  have hω23 : ω ⟨C, hC⟩ ⟨x₂, hx₂⟩ ≠ ω ⟨C, hC⟩ ⟨x₃, hx₃⟩ :=
    (randomSubgraph_adj_iff_of_mem h ω hx₂ hx₃).mp
      (hs.isClique (hs_eq ▸ by simp) (hs_eq ▸ by simp) h23)
  cases h1 : ω ⟨C, hC⟩ ⟨x₁, hx₁⟩ <;> cases h2 : ω ⟨C, hC⟩ ⟨x₂, hx₂⟩ <;>
    cases h3 : ω ⟨C, hC⟩ ⟨x₃, hx₃⟩ <;> simp_all

/-- For every `C ∈ suzukiTitsCliques h`, `randomSubgraph h ω` restricts on `C` to a complete
bipartite graph whose bipartition classes are the `true` and `false` fibers of `ω C`. -/
theorem randomSubgraph_bipartite_on_clique (h : ℕ) (ω : ColoringSample h)
    [DecidableEq (Fin 4 → GaloisField 2 (2 * h + 1))]
    {C : Finset (Fin 4 → GaloisField 2 (2 * h + 1))} (hC : C ∈ suzukiTitsCliques h) :
    ∃ A B : Finset (Fin 4 → GaloisField 2 (2 * h + 1)),
      Disjoint A B ∧ A ∪ B = C ∧
      A.card = (Finset.univ.filter fun u : C ↦ ω ⟨C, hC⟩ u = true).card ∧
      B.card = (Finset.univ.filter fun u : C ↦ ω ⟨C, hC⟩ u = false).card ∧
      ∀ u ∈ C, ∀ v ∈ C, (randomSubgraph h ω).Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  let A : Finset (Vec4 h) :=
    (C.attach.filter fun u : C ↦ ω ⟨C, hC⟩ u = true).map ⟨Subtype.val, Subtype.val_injective⟩
  let B : Finset (Vec4 h) :=
    (C.attach.filter fun u : C ↦ ω ⟨C, hC⟩ u = false).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmemA : ∀ u, u ∈ A ↔ ∃ hu : u ∈ C, ω ⟨C, hC⟩ ⟨u, hu⟩ = true := fun u ↦ by
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨w, hw, htrue, hwu⟩ ↦ ⟨hwu ▸ hw, by subst hwu; exact htrue⟩,
      fun ⟨hu, htrue⟩ ↦ ⟨u, hu, htrue, rfl⟩⟩
  have hmemB : ∀ u, u ∈ B ↔ ∃ hu : u ∈ C, ω ⟨C, hC⟩ ⟨u, hu⟩ = false := fun u ↦ by
    simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨w, hw, hfalse, hwu⟩ ↦ ⟨hwu ▸ hw, by subst hwu; exact hfalse⟩,
      fun ⟨hu, hfalse⟩ ↦ ⟨u, hu, hfalse, rfl⟩⟩
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨hu1, h1⟩ := (hmemA u).mp huA
    obtain ⟨hu2, h2⟩ := (hmemB u).mp huB
    simp [h1] at h2
  · ext u
    rw [Finset.mem_union, hmemA, hmemB]
    refine ⟨by rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu, fun hu ↦ ?_⟩
    cases hcol : ω ⟨C, hC⟩ ⟨u, hu⟩
    · exact Or.inr ⟨hu, hcol⟩
    · exact Or.inl ⟨hu, hcol⟩
  · rw [Finset.card_map]
    congr 1
  · rw [Finset.card_map]
    congr 1
  · intro u hu v hv
    rw [randomSubgraph_adj_iff_of_mem h ω (C := ⟨C, hC⟩) hu hv, hmemA u, hmemB v, hmemB u, hmemA v]
    cases h1 : ω ⟨C, hC⟩ ⟨u, hu⟩ <;> cases h2 : ω ⟨C, hC⟩ ⟨v, hv⟩ <;> simp_all

/-! ### 2. Finite product counting and rational Chernoff bounds -/

/-- Exact product formula for the number of dependent tuples `ω : ∀ i, α i` satisfying a
coordinatewise predicate `P i (ω i)` on `i ∈ S`, when all fibers `α i` have equal cardinality
`M`. -/
theorem card_pi_forall_mem_mul_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (P : ∀ i, α i → Prop) [∀ i, DecidablePred (P i)]
    (M : ℕ) (hM : ∀ i, Fintype.card (α i) = M)
    (B : ι → ℕ) (hB : ∀ i ∈ S, Fintype.card {x : α i // P i x} = B i) :
    Fintype.card {ω : ∀ i, α i // ∀ i ∈ S, P i (ω i)} * M ^ S.card =
      (∏ i ∈ S, B i) * M ^ Fintype.card ι := by
  let e : {ω : ∀ i, α i // ∀ i ∈ S, P i (ω i)} ≃
      (∀ i : S, {x : α i.1 // P i.1 x}) × (∀ i : {i : ι // i ∉ S}, α i.1) :=
    { toFun := fun ω ↦ (fun i ↦ ⟨ω.1 i.1, ω.2 i.1 i.2⟩, fun i ↦ ω.1 i.1)
      invFun := fun p ↦ ⟨fun i ↦ if hi : i ∈ S then (p.1 ⟨i, hi⟩).1 else p.2 ⟨i, hi⟩,
        fun i hi ↦ by simp only [hi, ↓reduceDIte]; exact (p.1 ⟨i, hi⟩).2⟩
      left_inv := fun ω ↦ Subtype.ext (funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi])
      right_inv := fun p ↦ Prod.ext
        (funext fun ⟨i, hi⟩ ↦ Subtype.ext (by simp [hi]))
        (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
  have hcard : Fintype.card {ω : ∀ i, α i // ∀ i ∈ S, P i (ω i)} =
      (∏ i ∈ S, B i) * M ^ (Fintype.card ι - S.card) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    have h1 : (∏ i : S, Fintype.card {x : α i.1 // P i.1 x}) = ∏ i ∈ S, B i := by
      rw [← Finset.prod_coe_sort S (fun i ↦ B i)]
      exact Finset.prod_congr rfl fun i _ ↦ hB i.1 i.2
    have h2 : (∏ i : {i : ι // i ∉ S}, Fintype.card (α i.1)) =
        M ^ (Fintype.card ι - S.card) := by
      simp_rw [hM]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [h1, h2]
  rw [hcard, mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ S)]

/-- Upper bound version of `card_pi_forall_mem_mul_pow_eq` when each coordinate fiber has
cardinality at most `B i`. -/
theorem card_pi_forall_mem_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (P : ∀ i, α i → Prop) [∀ i, DecidablePred (P i)]
    (M : ℕ) (hM : ∀ i, Fintype.card (α i) = M)
    (B : ι → ℕ) (hB : ∀ i ∈ S, Fintype.card {x : α i // P i x} ≤ B i) :
    Fintype.card {ω : ∀ i, α i // ∀ i ∈ S, P i (ω i)} * M ^ S.card ≤
      (∏ i ∈ S, B i) * M ^ Fintype.card ι := by
  rw [card_pi_forall_mem_mul_pow_eq S P M hM (fun i ↦ Fintype.card {x : α i // P i x})
    (fun _ _ ↦ rfl)]
  gcongr with i hi
  exact hB i hi

/-- The number of functions `f : β → Bool` taking `true` on `k` elements equals
`Nat.choose q k` when `Fintype.card β = q`. -/
theorem card_filter_boolFun_true {β : Type*} [Fintype β] [DecidableEq β]
    {q : ℕ} (hβ : Fintype.card β = q) (k : ℕ) :
    Fintype.card {f : β → Bool // (Finset.univ.filter fun x ↦ f x = true).card = k} =
      Nat.choose q k := by
  let e : {f : β → Bool // (Finset.univ.filter fun x ↦ f x = true).card = k} ≃
      (Finset.univ : Finset β).powersetCard k :=
    { toFun := fun f ↦ ⟨Finset.univ.filter (fun x ↦ f.1 x = true),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.2⟩⟩
      invFun := fun s ↦ ⟨fun x ↦ decide (x ∈ s.1), by
        have hs := (Finset.mem_powersetCard.mp s.2).2
        convert hs using 2
        ext x
        simp⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by cases hx : f.1 x <;> simp [hx])
      right_inv := fun s ↦ Subtype.ext (by ext x; simp) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, hβ]

/-- The number of functions `f : β → Bool` taking `false` on `k` elements equals
`Nat.choose q k` when `Fintype.card β = q`. -/
theorem card_filter_boolFun_false {β : Type*} [Fintype β] [DecidableEq β]
    {q : ℕ} (hβ : Fintype.card β = q) (k : ℕ) :
    Fintype.card {f : β → Bool // (Finset.univ.filter fun x ↦ f x = false).card = k} =
      Nat.choose q k := by
  let e : {f : β → Bool // (Finset.univ.filter fun x ↦ f x = false).card = k} ≃
      {f : β → Bool // (Finset.univ.filter fun x ↦ f x = true).card = k} :=
    { toFun := fun f ↦ ⟨fun x ↦ !(f.1 x), by
        convert f.2 using 2
        ext x
        cases f.1 x <;> simp⟩
      invFun := fun f ↦ ⟨fun x ↦ !(f.1 x), by
        convert f.2 using 2
        ext x
        cases f.1 x <;> simp⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ Bool.not_not (f.1 x))
      right_inv := fun f ↦ Subtype.ext (funext fun x ↦ Bool.not_not (f.1 x)) }
  rw [Fintype.card_congr e, card_filter_boolFun_true hβ k]

/-- Exactly half of all functions `f : β → Bool` assign distinct values to two distinct points
`x ≠ y`. -/
theorem card_boolFun_ne_pair {β : Type*} [Fintype β] [DecidableEq β]
    {q : ℕ} (hβ : Fintype.card β = q) {x y : β} (hxy : x ≠ y) :
    2 * Fintype.card {f : β → Bool // f x ≠ f y} = 2 ^ q := by
  let flip : (β → Bool) → (β → Bool) := fun f z ↦ if z = x then !(f z) else f z
  have hflip_invol : ∀ f, flip (flip f) = f := fun f ↦ funext fun z ↦ by
    by_cases hz : z = x <;> simp [flip, hz]
  have hflip_ne : ∀ f, flip f x ≠ flip f y ↔ ¬ (f x ≠ f y) := fun f ↦ by
    simp [flip, hxy.symm]
  have hflip_eq : ∀ f, ¬ (flip f x ≠ flip f y) ↔ f x ≠ f y := fun f ↦ by
    rw [hflip_ne, not_not]
  let e : {f : β → Bool // f x ≠ f y} ≃ {f : β → Bool // ¬ (f x ≠ f y)} :=
    { toFun := fun f ↦ ⟨flip f.1, (hflip_eq f.1).mpr f.2⟩
      invFun := fun f ↦ ⟨flip f.1, (hflip_ne f.1).mpr f.2⟩
      left_inv := fun f ↦ Subtype.ext (hflip_invol f.1)
      right_inv := fun f ↦ Subtype.ext (hflip_invol f.1) }
  have hcompl := Fintype.card_subtype_compl (fun f : β → Bool ↦ f x ≠ f y)
  have hle : Fintype.card {f : β → Bool // f x ≠ f y} ≤ Fintype.card (β → Bool) :=
    Fintype.card_subtype_le _
  rw [← Fintype.card_congr e] at hcompl
  rw [Fintype.card_fun, Fintype.card_bool, hβ] at hcompl hle
  omega

/-- At most `2 * 2 ^ (q - A.card)` functions `f : β → Bool` are constant on `A : Finset β`. -/
theorem card_boolFun_const_on {β : Type*} [Fintype β] [DecidableEq β]
    {q : ℕ} (hβ : Fintype.card β = q) (A : Finset β) :
    2 ^ A.card * Fintype.card {f : β → Bool // ∀ x ∈ A, ∀ y ∈ A, f x = f y} ≤ 2 * 2 ^ q := by
  by_cases hA : A = ∅
  · subst hA
    simp only [Finset.card_empty, pow_zero, one_mul]
    have hle :
        Fintype.card {f : β → Bool // ∀ x ∈ (∅ : Finset β), ∀ y ∈ (∅ : Finset β), f x = f y} ≤
          Fintype.card (β → Bool) := Fintype.card_subtype_le _
    rw [Fintype.card_fun, Fintype.card_bool, hβ] at hle
    omega
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    let incl : {f : β → Bool // ∀ x ∈ A, ∀ y ∈ A, f x = f y} →
        Bool × ({z : β // z ∉ A} → Bool) :=
      fun f ↦ (f.1 x₀, fun z ↦ f.1 z.1)
    have hincl : Function.Injective incl := by
      intro f₁ f₂ h12
      ext z
      by_cases hz : z ∈ A
      · exact (f₁.2 z hz x₀ hx₀).trans ((congrArg Prod.fst h12).trans (f₂.2 z hz x₀ hx₀).symm)
      · exact congrFun (congrArg Prod.snd h12) ⟨z, hz⟩
    have hle : Fintype.card {f : β → Bool // ∀ x ∈ A, ∀ y ∈ A, f x = f y} ≤
        2 * 2 ^ (q - A.card) := by
      have hc := Fintype.card_le_of_injective incl hincl
      simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_subtype_compl, hβ] using hc
    have hAq : A.card ≤ q := hβ ▸ Finset.card_le_univ A
    calc 2 ^ A.card * Fintype.card {f : β → Bool // ∀ x ∈ A, ∀ y ∈ A, f x = f y}
        ≤ 2 ^ A.card * (2 * 2 ^ (q - A.card)) := Nat.mul_le_mul_left _ hle
      _ = 2 * (2 ^ A.card * 2 ^ (q - A.card)) := by ring
      _ = 2 * 2 ^ q := by rw [← pow_add, Nat.add_sub_cancel' hAq]

/-- Elementary rational Chernoff lower-tail bound for binomial sums: for `0 < lam ≤ 1` and
`p, r ≥ 0`, `∑ k ≤ m, choose n k * p^k * r^(n - k) ≤ lam⁻¹ ^ m * (lam * p + r)^n`. -/
theorem sum_choose_le_chernoff (n m : ℕ) {p r lam : ℚ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose n k : ℚ) * p ^ k * r ^ (n - k) ≤
      lam⁻¹ ^ m * (lam * p + r) ^ n := by
  have hterm_le : ∀ k ∈ Finset.range (m + 1),
      (Nat.choose n k : ℚ) * p ^ k * r ^ (n - k) ≤
        lam⁻¹ ^ m * ((Nat.choose n k : ℚ) * (lam * p) ^ k * r ^ (n - k)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : lam ^ m ≤ lam ^ k := pow_le_pow_of_le_one hlam0.le hlam1 hkm
    have h1 : (1 : ℚ) ≤ lam⁻¹ ^ m * lam ^ k := by
      calc (1 : ℚ) = lam⁻¹ ^ m * lam ^ m := by
            rw [← mul_pow, inv_mul_cancel₀ hlam0.ne', one_pow]
        _ ≤ lam⁻¹ ^ m * lam ^ k :=
            mul_le_mul_of_nonneg_left hpow (pow_nonneg (inv_nonneg.mpr hlam0.le) m)
    have hnonneg : 0 ≤ (Nat.choose n k : ℚ) * p ^ k * r ^ (n - k) := by positivity
    calc (Nat.choose n k : ℚ) * p ^ k * r ^ (n - k)
        = 1 * ((Nat.choose n k : ℚ) * p ^ k * r ^ (n - k)) := (one_mul _).symm
      _ ≤ (lam⁻¹ ^ m * lam ^ k) * ((Nat.choose n k : ℚ) * p ^ k * r ^ (n - k)) :=
          mul_le_mul_of_nonneg_right h1 hnonneg
      _ = lam⁻¹ ^ m * ((Nat.choose n k : ℚ) * (lam * p) ^ k * r ^ (n - k)) := by
          rw [mul_pow]; ring
  have hsub : Finset.range (m + 1) ⊆ Finset.range (max m n + 1) :=
    Finset.range_mono (Nat.succ_le_succ (le_max_left m n))
  have hsum1 : ∑ k ∈ Finset.range (m + 1),
      lam⁻¹ ^ m * ((Nat.choose n k : ℚ) * (lam * p) ^ k * r ^ (n - k)) ≤
      ∑ k ∈ Finset.range (max m n + 1),
        lam⁻¹ ^ m * ((Nat.choose n k : ℚ) * (lam * p) ^ k * r ^ (n - k)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hsum2 : ∑ k ∈ Finset.range (max m n + 1),
      lam⁻¹ ^ m * ((Nat.choose n k : ℚ) * (lam * p) ^ k * r ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        lam⁻¹ ^ m * ((Nat.choose n k : ℚ) * (lam * p) ^ k * r ^ (n - k)) := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right m n)))
      fun k _ hknot ↦ ?_).symm
    have hnk : n < k :=
      Nat.lt_of_not_ge (fun hkn ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
    simp [Nat.choose_eq_zero_of_lt hnk]
  have hbin : lam⁻¹ ^ m * (lam * p + r) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        lam⁻¹ ^ m * ((Nat.choose n k : ℚ) * (lam * p) ^ k * r ^ (n - k)) := by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  exact (Finset.sum_le_sum hterm_le).trans (hsum1.trans_eq (hsum2.trans hbin.symm))

/-- Polynomial growth is dominated by geometric decay over `ℚ`: for any `d : ℕ`, `0 < a < b`,
and `0 < ε`, we have `N^d * (a / b)^N < ε` for all sufficiently large `N`. -/
theorem exists_nat_pow_mul_lt (d : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℚ) ^ d * ((a : ℚ) / (b : ℚ)) ^ N < ε := by
  let δ : ℚ := ((b : ℚ) - (a : ℚ)) / (a : ℚ)
  have haQ : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (ha.trans hab)
  have hδ : 0 < δ := div_pos (sub_pos.mpr (Nat.cast_lt.mpr hab)) haQ
  have hba : (b : ℚ) / (a : ℚ) = 1 + δ := by
    dsimp only [δ]
    field_simp
    ring
  let C : ℚ := 2 ^ (d + 1) * ((Nat.factorial (d + 1) : ℕ) : ℚ) / δ ^ (d + 1)
  have hC : 0 < C := by positivity
  refine ⟨max (2 * d) (Nat.ceil (C / ε) + 1), fun N hN ↦ ?_⟩
  have hN2d : 2 * d ≤ N := (le_max_left _ _).trans hN
  have hNC : Nat.ceil (C / ε) + 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < N := by omega
  have hdesc1 : (N - d) ^ (d + 1) ≤ Nat.descFactorial N (d + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (N - d) ^ (d + 1) = ∏ _i ∈ Finset.range (d + 1), (N - d) := by simp
      _ ≤ ∏ i ∈ Finset.range (d + 1), (N - i) := by
          gcongr with i hi
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hdesc2 :
      N ^ (d + 1) ≤ 2 ^ (d + 1) * Nat.factorial (d + 1) * Nat.choose N (d + 1) := by
    rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
    calc N ^ (d + 1) ≤ (2 * (N - d)) ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (d + 1) * (N - d) ^ (d + 1) := mul_pow 2 (N - d) (d + 1)
      _ ≤ 2 ^ (d + 1) * Nat.descFactorial N (d + 1) := Nat.mul_le_mul_left _ hdesc1
  have hbin : (N : ℚ) ^ (d + 1) / C ≤ ((b : ℚ) / (a : ℚ)) ^ N := by
    rw [hba]
    have hsingle : (Nat.choose N (d + 1) : ℚ) * δ ^ (d + 1) ≤ (1 + δ) ^ N := by
      have hmem : d + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun k ↦ (Nat.choose N k : ℚ) * δ ^ k * 1 ^ (N - k))
        (fun _ _ ↦ by positivity) hmem
      rw [add_comm 1 δ, add_pow]
      simpa [mul_comm] using hle
    have hdescQ : (N : ℚ) ^ (d + 1) ≤
        2 ^ (d + 1) * ((Nat.factorial (d + 1) : ℕ) : ℚ) * (Nat.choose N (d + 1) : ℚ) := by
      exact_mod_cast hdesc2
    dsimp only [C]
    rw [div_le_iff₀ hC]
    calc (N : ℚ) ^ (d + 1)
        ≤ 2 ^ (d + 1) * ((Nat.factorial (d + 1) : ℕ) : ℚ) * (Nat.choose N (d + 1) : ℚ) := hdescQ
      _ = (Nat.choose N (d + 1) : ℚ) * δ ^ (d + 1) *
            (2 ^ (d + 1) * ((Nat.factorial (d + 1) : ℕ) : ℚ) / δ ^ (d + 1)) := by
          field_simp
      _ ≤ (1 + δ) ^ N *
            (2 ^ (d + 1) * ((Nat.factorial (d + 1) : ℕ) : ℚ) / δ ^ (d + 1)) :=
          mul_le_mul_of_nonneg_right hsingle (by positivity)
  have hNQ : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hNpos
  have hinv : ((a : ℚ) / (b : ℚ)) ^ N = (((b : ℚ) / (a : ℚ)) ^ N)⁻¹ := by
    rw [← inv_pow, inv_div]
  have hN_gt : C / ε < (N : ℚ) := by
    have hceil : C / ε ≤ (Nat.ceil (C / ε) : ℚ) := Nat.le_ceil (C / ε)
    have hlt : (Nat.ceil (C / ε) : ℚ) < (N : ℚ) := by
      exact_mod_cast (by omega : Nat.ceil (C / ε) < N)
    exact hceil.trans_lt hlt
  calc (N : ℚ) ^ d * ((a : ℚ) / (b : ℚ)) ^ N
      = (N : ℚ) ^ d / ((b : ℚ) / (a : ℚ)) ^ N := by rw [hinv, ← div_eq_mul_inv]
    _ ≤ (N : ℚ) ^ d / ((N : ℚ) ^ (d + 1) / C) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hbin
    _ = C / (N : ℚ) := by
        rw [pow_succ]
        field_simp
    _ < ε := (div_lt_iff₀ hNQ).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at hN_gt)

end

end Papers.arxiv_2609_35361
