module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18316.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Hypergraph Ramsey Theory and Anti-Ramsey Conflict-Free Extraction

This module formalizes the extremal combinatorics preliminaries (Section 2.3) and the
ordered-tuple multiplicative conflict-free extraction bridge (used in Sections 4 and 5.2) for
Azem Adibelli and István Tomon, *Ramsey theory of low-degree semialgebraic relations*
(`arXiv:2602.18316v1`), under standard Lean axioms.

## Main declarations

- **Monochromatic hypergraph cliques and ordered-tuple sets**:
  - `IsMonoClique`, `isMonoClique_def`, `isMonoClique_iff`, `IsMonoClique.subset`,
    `isMonoClique_of_card_lt`, `isMonoClique_empty`, `IsMonoClique.map`, `IsMonoClique.of_map`,
    `isMonoClique_map_iff`, `IsOrderedMono`, `isOrderedMono_def`, `isOrderedMono_iff`,
    `IsOrderedMono.subset`, `isOrderedMono_of_card_lt`, `isOrderedMono_empty`,
    `IsOrderedMono.of_map_orderEmbedding`, `isOrderedMono_map_orderEmbedding_iff`,
    `isOrderedMono_iff_isMonoClique`, `isMonoClique_iff_isOrderedMono`.
- **Quantitative Erdős–Rado hypergraph Ramsey theorem**:
  - `exists_hypergraphRamsey_le_towerNat`, `exists_hypergraphRamsey_finite_le_towerNat`,
    `exists_orderedRamsey_le_towerNat`, `exists_orderedRamsey_finite_le_towerNat`,
    `exists_isHomogeneous_le_towerNat`.
- **Babai-type anti-Ramsey subhypergraph lemma and multiplicative separation**:
  - `exists_rainbow_subhypergraph`, `exists_rainbow_subhypergraph_nat`,
    `exists_multiplicative_separated_subset`,
    `exists_multiplicative_separated_subset_of_coord_bound`.
- **Separation and intended-domain non-vacuity benchmarks**:
  - `exists_isOrderedMono_and_not_isOrderedMono_fin4`,
    `exists_nontrivial_multiplicative_conflict_witness`.

## Source correspondence

- `semialgebraic.tex`:
  - Section 2.3, `\label{thm:Ramsey}` (lines 179–181): `IsMonoClique`, `IsOrderedMono`,
    `exists_hypergraphRamsey_le_towerNat`, `exists_orderedRamsey_le_towerNat`,
    `exists_hypergraphRamsey_finite_le_towerNat`, `exists_orderedRamsey_finite_le_towerNat`,
    `exists_isHomogeneous_le_towerNat`.
  - Section 2.3, `\label{lemma:rainbow}` (lines 185–201): `exists_rainbow_subhypergraph`,
    `exists_rainbow_subhypergraph_nat`.
  - Section 4 (line 289) and Section 5.2 (line 536): `exists_multiplicative_separated_subset`,
    `exists_multiplicative_separated_subset_of_coord_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18316

/-! ### Monochromatic hypergraph cliques and ordered-tuple subsets -/

section MonochromaticPredicates

/-- A finite subset `S : Finset V` is monochromatic of color `c : α` under an `r`-uniform
hyperedge coloring `χ : {e : Finset V // e.card = r} → α` if every `r`-element subset `e ⊆ S`
has color `χ ⟨e, he⟩ = c`. -/
def IsMonoClique {V α : Type*} (r : ℕ) (χ : {e : Finset V // e.card = r} → α)
    (S : Finset V) (c : α) : Prop :=
  ∀ (e : Finset V) (he : e.card = r), e ⊆ S → χ ⟨e, he⟩ = c

/-- Definitional unfolding of `IsMonoClique`. -/
theorem isMonoClique_def {V α : Type*} (r : ℕ) (χ : {e : Finset V // e.card = r} → α)
    (S : Finset V) (c : α) :
    IsMonoClique r χ S c = ∀ (e : Finset V) (he : e.card = r), e ⊆ S → χ ⟨e, he⟩ = c := by rfl

@[simp, grind =]
theorem isMonoClique_iff {V α : Type*} {r : ℕ} {χ : {e : Finset V // e.card = r} → α}
    {S : Finset V} {c : α} :
    IsMonoClique r χ S c ↔ ∀ (e : Finset V) (he : e.card = r), e ⊆ S → χ ⟨e, he⟩ = c := Iff.rfl

/-- Monochromatic subsets under an `r`-uniform coloring are closed downwards under inclusion. -/
theorem IsMonoClique.subset {V α : Type*} {r : ℕ} {χ : {e : Finset V // e.card = r} → α}
    {S T : Finset V} {c : α} (hT : IsMonoClique r χ T c) (hST : S ⊆ T) :
    IsMonoClique r χ S c :=
  fun e he heS ↦ hT e he (heS.trans hST)

/-- Any finite subset of cardinality strictly less than `r` is vacuously `r`-monochromatic in
every color. -/
theorem isMonoClique_of_card_lt {V α : Type*} {r : ℕ} {χ : {e : Finset V // e.card = r} → α}
    {S : Finset V} (hS : S.card < r) (c : α) : IsMonoClique r χ S c :=
  fun _ he heS ↦ absurd (he ▸ Finset.card_le_card heS) (not_le_of_gt hS)

/-- For `1 ≤ r`, the empty subset is `r`-monochromatic in every color. -/
theorem isMonoClique_empty {V α : Type*} {r : ℕ} (hr : 1 ≤ r)
    (χ : {e : Finset V // e.card = r} → α) (c : α) : IsMonoClique r χ ∅ c :=
  isMonoClique_of_card_lt (by simp; omega) c

/-- Pullback of `IsMonoClique` along an injective vertex map `f : U ↪ V`. -/
theorem IsMonoClique.map {U V α : Type*} {r : ℕ} {χ : {e : Finset V // e.card = r} → α}
    {S : Finset U} {c : α} (f : U ↪ V) (hS : IsMonoClique r χ (S.map f) c) :
    IsMonoClique r (fun e ↦ χ ⟨e.1.map f, (Finset.card_map f).trans e.2⟩) S c :=
  fun e he heS ↦ hS (e.map f) ((Finset.card_map f).trans he) (Finset.map_subset_map.mpr heS)

/-- Pushforward of `IsMonoClique` along an injective vertex map `f : U ↪ V`. -/
theorem IsMonoClique.of_map {U V α : Type*} {r : ℕ} {χ : {e : Finset V // e.card = r} → α}
    {S : Finset U} {c : α} (f : U ↪ V)
    (hS : IsMonoClique r (fun e ↦ χ ⟨e.1.map f, (Finset.card_map f).trans e.2⟩) S c) :
    IsMonoClique r χ (S.map f) c := by
  classical
  intro e he heS
  let e₀ : Finset U := S.filter fun u ↦ f u ∈ e
  have hmap : e₀.map f = e := by
    ext v; simp only [e₀, Finset.mem_map, Finset.mem_filter]
    refine ⟨fun ⟨u, ⟨_, hfu⟩, huv⟩ ↦ huv ▸ hfu, fun hve ↦ ?_⟩
    obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp (heS hve)
    exact ⟨u, ⟨huS, hve⟩, rfl⟩
  have hcard₀ : e₀.card = r := by rw [← Finset.card_map f, hmap, he]
  exact (congrArg χ (Subtype.ext hmap.symm)).trans (hS e₀ hcard₀ (Finset.filter_subset _ S))

/-- Equivalence between `IsMonoClique` on `S.map f` and on `S` under pullback along `f : U ↪ V`. -/
theorem isMonoClique_map_iff {U V α : Type*} {r : ℕ} {χ : {e : Finset V // e.card = r} → α}
    {S : Finset U} {c : α} (f : U ↪ V) :
    IsMonoClique r χ (S.map f) c ↔
      IsMonoClique r (fun e ↦ χ ⟨e.1.map f, (Finset.card_map f).trans e.2⟩) S c :=
  ⟨IsMonoClique.map f, IsMonoClique.of_map f⟩

/-- On a linearly ordered vertex type `V`, a finite subset `S : Finset V` is monochromatic of
color `c : α` under an ordered `r`-tuple coloring `χ : (Fin r ↪o V) → α` if
`χ (a.trans (finsetSubtypeEmb S)) = c` for every ordered `r`-tuple `a : Fin r ↪o S`. -/
def IsOrderedMono {V α : Type*} [LinearOrder V] {r : ℕ} (χ : (Fin r ↪o V) → α)
    (S : Finset V) (c : α) : Prop :=
  ∀ a : Fin r ↪o S, χ (a.trans (finsetSubtypeEmb S)) = c

/-- Definitional unfolding of `IsOrderedMono`. -/
theorem isOrderedMono_def {V α : Type*} [LinearOrder V] {r : ℕ} (χ : (Fin r ↪o V) → α)
    (S : Finset V) (c : α) :
    IsOrderedMono χ S c = ∀ a : Fin r ↪o S, χ (a.trans (finsetSubtypeEmb S)) = c := by rfl

@[simp, grind =]
theorem isOrderedMono_iff {V α : Type*} [LinearOrder V] {r : ℕ} {χ : (Fin r ↪o V) → α}
    {S : Finset V} {c : α} :
    IsOrderedMono χ S c ↔ ∀ a : Fin r ↪o S, χ (a.trans (finsetSubtypeEmb S)) = c := Iff.rfl

/-- Equivalence between `IsOrderedMono χ S c` and `IsMonoClique` under `finsetCardEquivOrderEmb`. -/
theorem isOrderedMono_iff_isMonoClique {V α : Type*} [LinearOrder V] {r : ℕ}
    {χ : (Fin r ↪o V) → α} {S : Finset V} {c : α} :
    IsOrderedMono χ S c ↔ IsMonoClique r (χ ∘ finsetCardEquivOrderEmb V r) S c := by
  rw [isOrderedMono_iff, isMonoClique_iff]
  refine ⟨fun h e he heS ↦ ?_, fun h a ↦ ?_⟩
  · let b : Fin r ↪o V := finsetCardEquivOrderEmb V r ⟨e, he⟩
    have hb_mem : ∀ i : Fin r, b i ∈ S := fun i ↦ by
      dsimp only [b]; rw [finsetCardEquivOrderEmb_apply]
      exact heS (Finset.orderEmbOfFin_mem e he i)
    let a : Fin r ↪o S :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨b i, hb_mem i⟩) fun _ _ hij ↦ b.strictMono hij
    have htrans : a.trans (finsetSubtypeEmb S) = b := by
      ext i; rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]; rfl
    change χ b = c; rw [← htrans]; exact h a
  · let b : Fin r ↪o V := a.trans (finsetSubtypeEmb S)
    let eSub := (finsetCardEquivOrderEmb V r).symm b
    have heS : eSub.1 ⊆ S := fun v hv ↦ by
      change v ∈ ((finsetCardEquivOrderEmb V r).symm b).1 at hv
      rw [finsetCardEquivOrderEmb_symm_apply] at hv
      rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩; simp [b]
    exact (congrArg χ ((finsetCardEquivOrderEmb V r).apply_symm_apply b)) ▸ h eSub.1 eSub.2 heS

/-- Equivalence between `IsMonoClique r χ S c` and `IsOrderedMono` on a linearly ordered type. -/
theorem isMonoClique_iff_isOrderedMono {V α : Type*} [LinearOrder V] {r : ℕ}
    {χ : {e : Finset V // e.card = r} → α} {S : Finset V} {c : α} :
    IsMonoClique r χ S c ↔ IsOrderedMono (χ ∘ (finsetCardEquivOrderEmb V r).symm) S c := by
  rw [isOrderedMono_iff_isMonoClique]
  have hcomp : (χ ∘ (finsetCardEquivOrderEmb V r).symm) ∘ finsetCardEquivOrderEmb V r = χ := by
    ext e; simp
  rw [hcomp]

/-- Monochromatic subsets under an ordered `r`-tuple coloring are closed downwards under
inclusion. -/
theorem IsOrderedMono.subset {V α : Type*} [LinearOrder V] {r : ℕ} {χ : (Fin r ↪o V) → α}
    {S T : Finset V} {c : α} (hT : IsOrderedMono χ T c) (hST : S ⊆ T) :
    IsOrderedMono χ S c := by
  rw [isOrderedMono_iff_isMonoClique] at hT ⊢
  exact hT.subset hST

/-- Any finite subset of cardinality strictly less than `r` is vacuously monochromatic under any
ordered `r`-tuple coloring. -/
theorem isOrderedMono_of_card_lt {V α : Type*} [LinearOrder V] {r : ℕ} {χ : (Fin r ↪o V) → α}
    {S : Finset V} (hS : S.card < r) (c : α) : IsOrderedMono χ S c := by
  rw [isOrderedMono_iff_isMonoClique]
  exact isMonoClique_of_card_lt hS c

/-- For `1 ≤ r`, the empty subset is monochromatic under any ordered `r`-tuple coloring. -/
theorem isOrderedMono_empty {V α : Type*} [LinearOrder V] {r : ℕ} (hr : 1 ≤ r)
    (χ : (Fin r ↪o V) → α) (c : α) : IsOrderedMono χ ∅ c :=
  isOrderedMono_of_card_lt (by simp; omega) c

/-- Equivalence between `IsOrderedMono` on `S.map f.toEmbedding` and on `S` along an order
embedding `f : U ↪o V`. -/
theorem isOrderedMono_map_orderEmbedding_iff {U V α : Type*} [LinearOrder U] [LinearOrder V]
    {r : ℕ} {χ : (Fin r ↪o V) → α} {S : Finset U} {c : α} (f : U ↪o V) :
    IsOrderedMono χ (S.map f.toEmbedding) c ↔
      IsOrderedMono (fun a : Fin r ↪o U ↦ χ (a.trans f)) S c := by
  rw [isOrderedMono_iff_isMonoClique, isMonoClique_map_iff f.toEmbedding,
    isOrderedMono_iff_isMonoClique]
  suffices hfun :
      (fun e : {e : Finset U // e.card = r} ↦
        (χ ∘ finsetCardEquivOrderEmb V r)
          ⟨e.1.map f.toEmbedding, (Finset.card_map f.toEmbedding).trans e.2⟩) =
      (fun a : Fin r ↪o U ↦ χ (a.trans f)) ∘ finsetCardEquivOrderEmb U r by
    rw [hfun]
  ext e; dsimp only [Function.comp_apply]; congr 1
  rw [finsetCardEquivOrderEmb_apply, finsetCardEquivOrderEmb_apply]
  exact (Finset.orderEmbOfFin_unique' ((Finset.card_map f.toEmbedding).trans e.2) fun i ↦
    Finset.mem_map.mpr ⟨e.1.orderEmbOfFin e.2 i, Finset.orderEmbOfFin_mem e.1 e.2 i, rfl⟩).symm

/-- Pushforward of `IsOrderedMono` along an order embedding `f : U ↪o V`. -/
theorem IsOrderedMono.of_map_orderEmbedding {U V α : Type*} [LinearOrder U] [LinearOrder V]
    {r : ℕ} {χ : (Fin r ↪o V) → α} {S : Finset U} {c : α} (f : U ↪o V)
    (hS : IsOrderedMono (fun a : Fin r ↪o U ↦ χ (a.trans f)) S c) :
    IsOrderedMono χ (S.map f.toEmbedding) c :=
  (isOrderedMono_map_orderEmbedding_iff f).mpr hS

end MonochromaticPredicates

/-! ### Quantitative Erdős–Rado hypergraph Ramsey theorem -/

section ErdosRado

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : 1 * n.choose k ≤ k.factorial * n.choose k :=
    Nat.mul_le_mul_right _ (Nat.factorial_pos k)
  rw [one_mul, ← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow n k)

private lemma exists_max_fiber {α β : Type*} [DecidableEq β] [Fintype β] [Nonempty β]
    (R : Finset α) (p : α → β) :
    ∃ b₀ : β, R.card ≤ Fintype.card β * (R.filter fun x ↦ p x = b₀).card := by
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_max_image Finset.univ
    (fun b : β ↦ (R.filter fun x ↦ p x = b).card) Finset.univ_nonempty
  have hpart : R.card = ∑ b : β, (R.filter fun x ↦ p x = b).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := p) fun x _ ↦ Finset.mem_univ (p x)]
    exact Finset.sum_congr rfl fun b _ ↦ (Finset.card_eq_sum_ones _).symm
  refine ⟨b₀, hpart.trans_le ?_⟩
  calc
    ∑ b : β, (R.filter fun x ↦ p x = b).card
      ≤ ∑ _b : β, (R.filter fun x ↦ p x = b₀).card :=
        Finset.sum_le_sum fun b _ ↦ hb₀ b (Finset.mem_univ b)
    _ = Fintype.card β * (R.filter fun x ↦ p x = b₀).card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma ramsey_fin_one {s : ℕ} (hs : 1 ≤ s) (N : ℕ)
    (χ : {e : Finset (Fin N) // e.card = 1} → Fin s) :
    ∃ (S : Finset (Fin N)) (c : Fin s),
      IsMonoClique 1 χ S c ∧ N ≤ towerNat 1 (s * S.card) ∧ (1 ≤ N → 1 ≤ S.card) := by
  have hne : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  by_cases hN : 1 ≤ N
  · let p : Fin N → Fin s := fun x ↦ χ ⟨{x}, Finset.card_singleton x⟩
    obtain ⟨c, hc⟩ := exists_max_fiber (Finset.univ : Finset (Fin N)) p
    let S : Finset (Fin N) := Finset.univ.filter fun x ↦ p x = c
    have hN_le : N ≤ s * S.card := by simpa [S] using hc
    have hScard_pos : 1 ≤ S.card := by
      by_contra h0; have hEq0 : S.card = 0 := by omega
      rw [hEq0, mul_zero] at hN_le; omega
    refine ⟨S, c, fun e he heS ↦ ?_, by simpa [towerNat_one] using hN_le, fun _ ↦ hScard_pos⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have heEq : e = {x} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx) (by simp [he])).symm
    exact (congrArg χ (Subtype.ext heEq)).trans (Finset.mem_filter.mp (heS hx)).2
  · have hN0 : N = 0 := by omega
    exact ⟨∅, ⟨0, hs⟩, isMonoClique_empty (le_refl 1) χ ⟨0, hs⟩, by simp [hN0], by omega⟩

private noncomputable def erdosRadoProf {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) (P : Finset (Fin N)) (v u : Fin N) :
    {A : Finset (Fin N) // A ∈ P.powersetCard d} → Fin s :=
  fun A ↦
    if hE : (insert u (insert v A.1)).card = d + 2 then χ ⟨insert u (insert v A.1), hE⟩
    else ⟨0, hs⟩

private noncomputable def erdosRadoBestProf {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) (P R : Finset (Fin N)) (v : Fin N) :
    {A : Finset (Fin N) // A ∈ P.powersetCard d} → Fin s :=
  have : Nonempty ({A : Finset (Fin N) // A ∈ P.powersetCard d} → Fin s) := ⟨fun _ ↦ ⟨0, hs⟩⟩
  (exists_max_fiber R (erdosRadoProf hs χ P v)).choose

private lemma erdosRadoBestProf_spec {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) (P R : Finset (Fin N)) (v : Fin N) :
    R.card ≤
      s ^ (P.card ^ d) *
        (R.filter fun u ↦ erdosRadoProf hs χ P v u = erdosRadoBestProf hs χ P R v).card := by
  have : Nonempty ({A : Finset (Fin N) // A ∈ P.powersetCard d} → Fin s) := ⟨fun _ ↦ ⟨0, hs⟩⟩
  have hspec := (exists_max_fiber R (erdosRadoProf hs χ P v)).choose_spec
  have hcard_dom :
      Fintype.card ({A : Finset (Fin N) // A ∈ P.powersetCard d} → Fin s) ≤ s ^ (P.card ^ d) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard]
    exact Nat.pow_le_pow_right hs (choose_le_pow P.card d)
  exact hspec.trans (Nat.mul_le_mul_right _ hcard_dom)

private noncomputable def erdosRadoStep {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s)
    (st : Finset (Fin N) × Finset (Fin N)) : Finset (Fin N) × Finset (Fin N) :=
  if hU : st.2.Nonempty then
    let v := st.2.min' hU
    let R := st.2.erase v
    let π := erdosRadoBestProf hs χ st.1 R v
    (insert v st.1, R.filter fun u ↦ erdosRadoProf hs χ st.1 v u = π)
  else (st.1, ∅)

private noncomputable def erdosRadoState {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) (t : ℕ) :
    Finset (Fin N) × Finset (Fin N) :=
  (erdosRadoStep hs χ)^[t] (∅, Finset.univ)

private lemma erdosRadoState_zero {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) :
    erdosRadoState hs χ 0 = (∅, Finset.univ) := rfl

private lemma erdosRadoState_succ {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) (t : ℕ) :
    erdosRadoState hs χ (t + 1) = erdosRadoStep hs χ (erdosRadoState hs χ t) :=
  Function.iterate_succ_apply' (erdosRadoStep hs χ) t (∅, Finset.univ)

private lemma erdosRadoState_lt_and_subset {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) :
    ∀ t : ℕ,
      (∀ x ∈ (erdosRadoState hs χ t).1, ∀ y ∈ (erdosRadoState hs χ t).2, x < y) ∧
        (erdosRadoState hs χ (t + 1)).2 ⊆ (erdosRadoState hs χ t).2 := by
  intro t
  induction t with
  | zero => exact ⟨by simp [erdosRadoState_zero], fun y _ ↦ Finset.mem_univ y⟩
  | succ t ih =>
    have hsub : (erdosRadoState hs χ (t + 2)).2 ⊆ (erdosRadoState hs χ (t + 1)).2 := by
      rw [erdosRadoState_succ hs χ (t + 1)]; dsimp only [erdosRadoStep]
      split_ifs with hU
      · exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      · exact Finset.empty_subset _
    refine ⟨?_, hsub⟩
    rw [erdosRadoState_succ hs χ t]; dsimp only [erdosRadoStep]
    split_ifs with hU
    · intro x hx y hy
      rcases Finset.mem_erase.mp (Finset.filter_subset _ _ hy) with ⟨hy_ne, hy_mem⟩
      rcases Finset.mem_insert.mp hx with rfl | hxP
      · exact lt_of_le_of_ne ((erdosRadoState hs χ t).2.min'_le y hy_mem) hy_ne.symm
      · exact ih.1 x hxP y hy_mem
    · simp

private lemma erdosRadoState_snd_antitone {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (erdosRadoState hs χ t₂).2 ⊆ (erdosRadoState hs χ t₁).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact (erdosRadoState_lt_and_subset hs χ (t₁ + k)).2.trans ih

private lemma erdosRadoState_fst_card_of_nonempty {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) :
    ∀ k : ℕ, (∀ t < k, (erdosRadoState hs χ t).2.Nonempty) →
      (erdosRadoState hs χ k).1.card = k := by
  intro k
  induction k with
  | zero => simp [erdosRadoState_zero]
  | succ k ih =>
    intro hne
    have hk_ne : (erdosRadoState hs χ k).2.Nonempty := hne k (Nat.lt_succ_self k)
    have hprev := ih fun t ht ↦ hne t (Nat.lt_succ_of_lt ht)
    rw [erdosRadoState_succ hs χ k]; dsimp only [erdosRadoStep]
    simp only [hk_ne, ↓reduceDIte]
    set v := (erdosRadoState hs χ k).2.min' hk_ne
    have hv_notMem : v ∉ (erdosRadoState hs χ k).1 := fun hvP ↦
      lt_irrefl v ((erdosRadoState_lt_and_subset hs χ k).1 v hvP v (Finset.min'_mem _ hk_ne))
    rw [Finset.card_insert_of_notMem hv_notMem, hprev]

private lemma erdosRadoState_exists_empty {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) :
    ∃ t : ℕ, (erdosRadoState hs χ t).2 = ∅ := by
  by_contra! hne
  have hcard := erdosRadoState_fst_card_of_nonempty hs χ (N + 1) fun t _ ↦ hne t
  have hle : (erdosRadoState hs χ (N + 1)).1.card ≤ N := by
    simpa using Finset.card_le_univ (erdosRadoState hs χ (N + 1)).1
  omega

private lemma erdosRadoState_card_step {d N s : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) {t : ℕ}
    (hU : (erdosRadoState hs χ t).2.Nonempty)
    (hPcard : (erdosRadoState hs χ t).1.card = t) :
    (erdosRadoState hs χ t).2.card ≤
      s ^ (t ^ d) * (erdosRadoState hs χ (t + 1)).2.card + 1 := by
  let P := (erdosRadoState hs χ t).1
  let U := (erdosRadoState hs χ t).2
  let v := U.min' hU
  let R := U.erase v
  have hspec := erdosRadoBestProf_spec hs χ P R v
  change R.card ≤ _ at hspec
  have hP : P.card = t := hPcard
  rw [hP] at hspec
  have hU_next : (erdosRadoState hs χ (t + 1)).2 =
      R.filter fun u ↦ erdosRadoProf hs χ P v u = erdosRadoBestProf hs χ P R v := by
    rw [erdosRadoState_succ hs χ t]; dsimp only [erdosRadoStep]
    simp only [hU, ↓reduceDIte]; rfl
  rw [← hU_next] at hspec
  have hUR : R.card + 1 = U.card := Finset.card_erase_add_one (Finset.min'_mem U hU)
  change U.card ≤ _
  omega

private lemma erdosRadoState_bound_of_stop {d N s L : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s) (hN : 1 ≤ N)
    (hne : ∀ t < L, (erdosRadoState hs χ t).2.Nonempty)
    (hempty : (erdosRadoState hs χ L).2 = ∅) :
    1 ≤ L ∧ N ≤ (2 * s) ^ (L ^ (d + 1)) := by
  have hL_pos : 1 ≤ L := by
    by_contra h0; have hL0 : L = 0 := by omega
    rw [hL0, erdosRadoState_zero] at hempty
    have hcard0 : (Finset.univ : Finset (Fin N)).card = (∅ : Finset (Fin N)).card :=
      congrArg Finset.card hempty
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hcard0; omega
  refine ⟨hL_pos, ?_⟩
  have hPcard : ∀ t ≤ L, (erdosRadoState hs χ t).1.card = t :=
    fun t ht ↦ erdosRadoState_fst_card_of_nonempty hs χ t fun j hj ↦ hne j (hj.trans_le ht)
  have hlast_card : (erdosRadoState hs χ (L - 1)).2.card = 1 := by
    have hne_last : (erdosRadoState hs χ (L - 1)).2.Nonempty := hne (L - 1) (by omega)
    have hpos : 1 ≤ (erdosRadoState hs χ (L - 1)).2.card := Finset.card_pos.mpr hne_last
    have hstep := erdosRadoState_card_step hs χ hne_last (hPcard (L - 1) (by omega))
    rw [show L - 1 + 1 = L by omega, hempty, Finset.card_empty, mul_zero, zero_add] at hstep
    omega
  set B := 2 * s ^ ((L - 1) ^ d)
  have hrec : ∀ k ≤ L - 1, (erdosRadoState hs χ (L - 1 - k)).2.card ≤ B ^ k := by
    intro k; induction k with
    | zero => intro _; simp [hlast_card]
    | succ k ih =>
      intro hk; set t := L - 1 - (k + 1)
      have hU_next_pos : 1 ≤ (erdosRadoState hs χ (t + 1)).2.card :=
        Finset.card_pos.mpr (hne (t + 1) (by omega))
      have hstep := erdosRadoState_card_step hs χ (hne t (by omega)) (hPcard t (by omega))
      have hpow_le : s ^ (t ^ d) ≤ s ^ ((L - 1) ^ d) :=
        Nat.pow_le_pow_right hs (Nat.pow_le_pow_left (by omega) d)
      have h1_le : 1 ≤ s ^ ((L - 1) ^ d) * (erdosRadoState hs χ (t + 1)).2.card :=
        Nat.mul_pos (Nat.one_le_pow _ _ hs) hU_next_pos
      have hB_step : (erdosRadoState hs χ t).2.card ≤
          B * (erdosRadoState hs χ (t + 1)).2.card :=
        (hstep.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hpow_le) h1_le)).trans_eq
          (by dsimp only [B]; ring)
      rw [show t + 1 = L - 1 - k by omega] at hB_step
      exact hB_step.trans ((Nat.mul_le_mul_left B (ih (by omega))).trans_eq (pow_succ' B k).symm)
  have hN_B : N ≤ B ^ (L - 1) := by
    have h0 := hrec (L - 1) le_rfl; rw [Nat.sub_self, erdosRadoState_zero] at h0; simpa using h0
  have hexp_le : L - 1 ≤ (L - 1) ^ (d + 1) := by
    by_cases hL1 : L - 1 = 0; · simp [hL1]
    · exact Nat.le_self_pow (by omega) (L - 1)
  refine hN_B.trans ?_
  calc
    B ^ (L - 1) = 2 ^ (L - 1) * s ^ ((L - 1) ^ (d + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_succ]
    _ ≤ (2 * s) ^ ((L - 1) ^ (d + 1)) := by
        rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hexp_le)
    _ ≤ (2 * s) ^ (L ^ (d + 1)) :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (Nat.sub_le L 1) (d + 1))

private lemma erdosRado_step_extract {d N s L : ℕ} (hs : 1 ≤ s)
    (χ : {e : Finset (Fin N) // e.card = d + 2} → Fin s)
    (hne : ∀ t < L, (erdosRadoState hs χ t).2.Nonempty) :
    ∃ χ_prev : {e' : Finset (Fin L) // e'.card = d + 1} → Fin s,
      ∀ (W : Finset (Fin L)) (c : Fin s),
        IsMonoClique (d + 1) χ_prev W c →
          ∃ S : Finset (Fin N), S.card = W.card ∧ IsMonoClique (d + 2) χ S c := by
  let vFn : Fin L → Fin N := fun t ↦ (erdosRadoState hs χ t.1).2.min' (hne t.1 t.2)
  have hv_mem_next : ∀ {t₁ t₂ : Fin L}, t₁ < t₂ →
      vFn t₂ ∈ (erdosRadoState hs χ (t₁.1 + 1)).2 := fun {t₁ t₂} hlt ↦
    erdosRadoState_snd_antitone hs χ (Nat.succ_le_of_lt hlt) (Finset.min'_mem _ (hne t₂.1 t₂.2))
  have hv_strictMono : StrictMono vFn := fun t₁ t₂ hlt ↦ by
    have hmem := hv_mem_next hlt
    rw [erdosRadoState_succ hs χ t₁.1] at hmem; dsimp only [erdosRadoStep] at hmem
    simp only [hne t₁.1 t₁.2, ↓reduceDIte] at hmem
    rcases Finset.mem_erase.mp (Finset.filter_subset _ _ hmem) with ⟨hne_v, hmem_U⟩
    exact lt_of_le_of_ne ((erdosRadoState hs χ t₁.1).2.min'_le _ hmem_U) hne_v.symm
  let vEmb : Fin L ↪ Fin N := ⟨vFn, hv_strictMono.injective⟩
  have hv_mem_P : ∀ {j t : Fin L}, j < t → vFn j ∈ (erdosRadoState hs χ t.1).1 := by
    intro j t hjt
    have hrec : ∀ k : ℕ, j.1 < k → k ≤ L → vFn j ∈ (erdosRadoState hs χ k).1 := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hjk hkL
        rw [erdosRadoState_succ hs χ k]; dsimp only [erdosRadoStep]
        simp only [hne k hkL, ↓reduceDIte]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with hEq | hlt
        · subst hEq; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (ih hlt (Nat.le_of_succ_le hkL))
    exact hrec t.1 hjt (Nat.le_of_lt t.2)
  have hA_mem : ∀ (e' : {e' : Finset (Fin L) // e'.card = d + 1}),
      let t := e'.1.max' (Finset.card_pos.mp (by omega))
      (e'.1.erase t).map vEmb ∈ (erdosRadoState hs χ t.1).1.powersetCard d := by
    intro e'; dsimp only
    have hne_e' : e'.1.Nonempty := Finset.card_pos.mp (by omega)
    set t := e'.1.max' hne_e'
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_map.mp hx with ⟨j, hj_erase, rfl⟩
      rcases Finset.mem_erase.mp hj_erase with ⟨hj_ne, hj_mem⟩
      exact hv_mem_P (lt_of_le_of_ne (e'.1.le_max' j hj_mem) hj_ne)
    · rw [Finset.card_map]
      have h1 := Finset.card_erase_add_one (Finset.max'_mem e'.1 hne_e')
      rw [show e'.1.max' hne_e' = t from rfl] at h1
      have he' := e'.2; omega
  let χ_prev : {e' : Finset (Fin L) // e'.card = d + 1} → Fin s := fun e' ↦
    let t := e'.1.max' (Finset.card_pos.mp (by omega))
    let st := erdosRadoState hs χ t.1
    erdosRadoBestProf hs χ st.1 (st.2.erase (st.2.min' (hne t.1 t.2))) (st.2.min' (hne t.1 t.2))
      ⟨_, hA_mem e'⟩
  refine ⟨χ_prev, fun W c hW ↦ ⟨W.map vEmb, Finset.card_map vEmb, ?_⟩⟩
  rw [isMonoClique_map_iff vEmb]
  intro e₀ he₀ he₀W
  have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by omega)
  let t' := e₀.max' he₀_ne
  have ht'_mem : t' ∈ e₀ := Finset.max'_mem e₀ he₀_ne
  let e'₀ := e₀.erase t'
  have he'₀_card : e'₀.card = d + 1 := by
    have h1 := Finset.card_erase_add_one ht'_mem; dsimp only [e'₀]; omega
  have hc_prev : χ_prev ⟨e'₀, he'₀_card⟩ = c :=
    hW e'₀ he'₀_card ((Finset.erase_subset t' e₀).trans he₀W)
  let t := e'₀.max' (Finset.card_pos.mp (by omega))
  have ht_mem_e'₀ : t ∈ e'₀ := Finset.max'_mem e'₀ _
  rcases Finset.mem_erase.mp ht_mem_e'₀ with ⟨ht_ne_t', ht_mem_e₀⟩
  have hv_in_next := hv_mem_next (lt_of_le_of_ne (e₀.le_max' t ht_mem_e₀) ht_ne_t')
  rw [erdosRadoState_succ hs χ t.1] at hv_in_next; dsimp only [erdosRadoStep] at hv_in_next
  simp only [hne t.1 t.2, ↓reduceDIte] at hv_in_next
  have hprof_at := congrFun (Finset.mem_filter.mp hv_in_next).2
    ⟨(e'₀.erase t).map vEmb, hA_mem ⟨e'₀, he'₀_card⟩⟩
  have hset_eq : insert (vFn t') (insert (vFn t) ((e'₀.erase t).map vEmb)) = e₀.map vEmb := by
    have h1 : insert (vEmb t) ((e'₀.erase t).map vEmb) = e'₀.map vEmb := by
      rw [← Finset.map_insert, Finset.insert_erase ht_mem_e'₀]
    have h2 : insert (vEmb t') (e'₀.map vEmb) = e₀.map vEmb := by
      rw [← Finset.map_insert, Finset.insert_erase ht'_mem]
    exact (congrArg (insert (vFn t')) h1).trans h2
  have hcard_ins :
      (insert (vFn t') (insert (vFn t) ((e'₀.erase t).map vEmb))).card = d + 2 := by
    rw [hset_eq, Finset.card_map, he₀]
  change (if hE : (insert (vFn t') (insert (vFn t) ((e'₀.erase t).map vEmb))).card = d + 2 then
      χ ⟨_, hE⟩ else ⟨0, hs⟩) = χ_prev ⟨e'₀, he'₀_card⟩ at hprof_at
  simp only [hcard_ins, ↓reduceDIte] at hprof_at
  exact (congrArg χ (Subtype.ext hset_eq.symm)).trans (hprof_at.trans hc_prev)

private lemma tower_step_bound {d s C L n N : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n)
    (hN : N ≤ (2 * s) ^ (L ^ (d + 1))) (hL : L ≤ towerNat (d + 1) (C * n)) :
    N ≤ towerNat (d + 2) (((2 * s + 1) * (d + 1) * C) * n) := by
  have h2s_pow : (2 * s) ^ (L ^ (d + 1)) ≤ 2 ^ ((2 * s) * L ^ (d + 1)) :=
    (Nat.pow_le_pow_left (2 * s).lt_two_pow_self.le _).trans_eq (pow_mul 2 (2 * s) _).symm
  have hCn_pos : 1 ≤ C * n := Nat.mul_pos hC hn
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.zero_add, pow_one, mul_one] at hN h2s_pow hL ⊢
    rw [towerNat_one] at hL; rw [towerNat_two]
    have hexp : (2 * s) * L ≤ (2 * s + 1) * C * n :=
      (Nat.mul_le_mul_left (2 * s) hL).trans
        ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_eq (mul_assoc _ C n).symm)
    exact hN.trans (h2s_pow.trans (Nat.pow_le_pow_right (by omega) hexp))
  · have hd2 : 2 ≤ d + 1 := by omega
    have hpow_tower : L ^ (d + 1) ≤ towerNat (d + 1) ((d + 1) * (C * n)) :=
      (Nat.pow_le_pow_left hL (d + 1)).trans (towerNat_pow_le hd2 (by omega) hCn_pos)
    have hmul_tower :
        (2 * s) * L ^ (d + 1) ≤ towerNat (d + 1) (((2 * s + 1) * (d + 1) * C) * n) := by
      calc
        (2 * s) * L ^ (d + 1)
          ≤ (2 * s) * towerNat (d + 1) ((d + 1) * (C * n)) := Nat.mul_le_mul_left _ hpow_tower
        _ ≤ towerNat (d + 1) ((2 * s + 1) * ((d + 1) * (C * n))) :=
            mul_towerNat_le hd2 (Nat.mul_pos (by omega) hCn_pos)
        _ = towerNat (d + 1) (((2 * s + 1) * (d + 1) * C) * n) := by congr 1; ring
    rw [show d + 2 = (d + 1) + 1 by omega, towerNat_succ_of_pos (by omega)]
    exact hN.trans (h2s_pow.trans (Nat.pow_le_pow_right (by omega) hmul_tower))

private lemma exists_ramsey_fin_le_towerNat {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) (χ : {e : Finset (Fin N) // e.card = r} → Fin s),
      ∃ (S : Finset (Fin N)) (c : Fin s),
        IsMonoClique r χ S c ∧ N ≤ towerNat r (C * S.card) ∧ (1 ≤ N → 1 ≤ S.card) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction m with
  | zero => exact ⟨s, hs, fun N χ ↦ ramsey_fin_one hs N χ⟩
  | succ d ih =>
    obtain ⟨C, hC, hIH⟩ := ih
    refine ⟨(2 * s + 1) * (d + 1) * C, Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hC,
      fun N χ ↦ ?_⟩
    by_cases hN : 1 ≤ N
    · classical
      have hex := erdosRadoState_exists_empty hs χ
      let L := Nat.find hex
      have hne : ∀ t < L, (erdosRadoState hs χ t).2.Nonempty :=
        fun t ht ↦ Finset.nonempty_iff_ne_empty.mpr (Nat.find_min hex ht)
      obtain ⟨hL_pos, hN_bound⟩ := erdosRadoState_bound_of_stop hs χ hN hne (Nat.find_spec hex)
      obtain ⟨χ_prev, hextract⟩ := erdosRado_step_extract hs χ hne
      obtain ⟨W, c, hW_mono, hL_tower, hW_pos_imp⟩ := hIH L χ_prev
      obtain ⟨S, hScard, hS_mono⟩ := hextract W c hW_mono
      refine ⟨S, c, hS_mono, ?_, fun _ ↦ hScard ▸ hW_pos_imp hL_pos⟩
      rw [hScard]; exact tower_step_bound hC (hW_pos_imp hL_pos) hN_bound hL_tower
    · have hN0 : N = 0 := by omega
      exact ⟨∅, ⟨0, hs⟩, isMonoClique_empty (by omega) χ ⟨0, hs⟩, by simp [hN0], by omega⟩

/-- **Quantitative Erdős–Rado hypergraph Ramsey theorem**: for all positive integers `r` and `s`,
there exists a positive integer constant `C` such that for every finite vertex type `V` and every
`s`-coloring `χ` of the `r`-element subsets of `V`, there exist a `χ`-monochromatic subset
`S : Finset V` and a color `c : Fin s` satisfying `Fintype.card V ≤ towerNat r (C * S.card)`
(and `1 ≤ S.card` whenever `V` is nonempty). -/
theorem exists_hypergraphRamsey_le_towerNat {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [Fintype V] (χ : {e : Finset V // e.card = r} → Fin s),
        ∃ (S : Finset V) (c : Fin s),
          IsMonoClique r χ S c ∧
            Fintype.card V ≤ towerNat r (C * S.card) ∧
            (1 ≤ Fintype.card V → 1 ≤ S.card) := by
  obtain ⟨C, hC, hFin⟩ := exists_ramsey_fin_le_towerNat hr hs
  refine ⟨C, hC, fun V _ χ ↦ ?_⟩
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  obtain ⟨S₀, c, hmono₀, hbound, hpos⟩ :=
    hFin (Fintype.card V) fun e ↦ χ ⟨e.1.map eV.toEmbedding, (Finset.card_map _).trans e.2⟩
  exact ⟨S₀.map eV.toEmbedding, c, hmono₀.of_map eV.toEmbedding,
    by simpa using hbound, by simpa using hpos⟩

/-- Finite-palette form of `exists_hypergraphRamsey_le_towerNat` for any finite nonempty color
type `α`. -/
theorem exists_hypergraphRamsey_finite_le_towerNat {r : ℕ} (α : Type*) [Finite α] [Nonempty α]
    (hr : 1 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [Fintype V] (χ : {e : Finset V // e.card = r} → α),
        ∃ (S : Finset V) (c : α),
          IsMonoClique r χ S c ∧
            Fintype.card V ≤ towerNat r (C * S.card) ∧
            (1 ≤ Fintype.card V → 1 ≤ S.card) := by
  cases nonempty_fintype α
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  obtain ⟨C, hC, hRamsey⟩ := exists_hypergraphRamsey_le_towerNat hr (Fintype.card_pos (α := α))
  refine ⟨C, hC, fun V _ χ ↦ ?_⟩
  obtain ⟨S, cFin, hmono, hbound, hpos⟩ := hRamsey V (eα ∘ χ)
  exact ⟨S, eα.symm cFin, fun e he heS ↦ by simpa using congrArg eα.symm (hmono e he heS),
    hbound, hpos⟩

/-- **Quantitative ordered-tuple Erdős–Rado Ramsey theorem**: for all positive integers `r` and
`s`, there exists a positive integer constant `C` such that for every finite linearly ordered
vertex type `V` and every `s`-coloring `χ : (Fin r ↪o V) → Fin s`, there exist a `χ`-monochromatic
subset `S : Finset V` and a color `c : Fin s` satisfying
`Fintype.card V ≤ towerNat r (C * S.card)` (and `1 ≤ S.card` whenever `V` is nonempty). -/
theorem exists_orderedRamsey_le_towerNat {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [Fintype V] [LinearOrder V] (χ : (Fin r ↪o V) → Fin s),
        ∃ (S : Finset V) (c : Fin s),
          IsOrderedMono χ S c ∧
            Fintype.card V ≤ towerNat r (C * S.card) ∧
            (1 ≤ Fintype.card V → 1 ≤ S.card) := by
  obtain ⟨C, hC, hHyper⟩ := exists_hypergraphRamsey_le_towerNat hr hs
  refine ⟨C, hC, fun V _ _ χ ↦ ?_⟩
  obtain ⟨S, c, hmono, hbound, hpos⟩ := hHyper V (χ ∘ finsetCardEquivOrderEmb V r)
  exact ⟨S, c, isOrderedMono_iff_isMonoClique.mpr hmono, hbound, hpos⟩

/-- Finite-palette form of `exists_orderedRamsey_le_towerNat` for any finite nonempty color type
`α`. -/
theorem exists_orderedRamsey_finite_le_towerNat {r : ℕ} (α : Type*) [Finite α] [Nonempty α]
    (hr : 1 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [Fintype V] [LinearOrder V] (χ : (Fin r ↪o V) → α),
        ∃ (S : Finset V) (c : α),
          IsOrderedMono χ S c ∧
            Fintype.card V ≤ towerNat r (C * S.card) ∧
            (1 ≤ Fintype.card V → 1 ≤ S.card) := by
  cases nonempty_fintype α
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  obtain ⟨C, hC, hOrd⟩ := exists_orderedRamsey_le_towerNat hr (Fintype.card_pos (α := α))
  refine ⟨C, hC, fun V _ _ χ ↦ ?_⟩
  obtain ⟨S, cFin, hmono, hbound, hpos⟩ := hOrd V (eα ∘ χ)
  exact ⟨S, eα.symm cFin, fun a ↦ by simpa using congrArg eα.symm (hmono a), hbound, hpos⟩

/-- Two-color specialization of `exists_hypergraphRamsey_le_towerNat` to homogeneous subsets of
`r`-uniform hypergraphs: for every `1 ≤ r`, there exists `C ≥ 1` such that every finite `r`-uniform
hypergraph `H` on `V` admits a homogeneous subset `S : Finset V` with
`Fintype.card V ≤ towerNat r (C * S.card)`. -/
theorem exists_isHomogeneous_le_towerNat {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [Fintype V] (H : TauCeti.UniformHypergraph r V),
        ∃ S : Finset V,
          IsHomogeneous H S ∧
            Fintype.card V ≤ towerNat r (C * S.card) ∧
            (1 ≤ Fintype.card V → 1 ≤ S.card) := by
  obtain ⟨C, hC, hRamsey⟩ := exists_hypergraphRamsey_finite_le_towerNat Bool hr
  refine ⟨C, hC, fun V _ H ↦ ?_⟩
  classical
  obtain ⟨S, b, hmono, hbound, hpos⟩ := hRamsey V fun e ↦ decide (e.1 ∈ H.edges)
  refine ⟨S, isHomogeneous_iff.mpr ?_, hbound, hpos⟩
  cases b
  · exact Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e heH heS ↦
      decide_eq_false_iff_not.mp (hmono e (H.edge_card e heH) heS) heH)
  · exact Or.inl (isClique_iff.mpr fun e he_card heS ↦
      decide_eq_true_eq.mp (hmono e he_card heS))

end ErdosRado

/-! ### Babai-type anti-Ramsey rainbow subhypergraph lemma -/

section RainbowLemma

private lemma card_inter_eq_pred_of_subset {V : Type*} [DecidableEq V] {r : ℕ}
    {f₁ f₂ : {e : Finset V // e.card = r}} {h : Finset V} (hh : h.card = r - 1)
    (hh₁ : h ⊆ f₁.1) (hh₂ : h ⊆ f₂.1) (hne : f₁ ≠ f₂) :
    (f₁.1 ∩ f₂.1).card = r - 1 := by
  have hle : r - 1 ≤ (f₁.1 ∩ f₂.1).card :=
    hh ▸ Finset.card_le_card (Finset.subset_inter hh₁ hh₂)
  have hlt : (f₁.1 ∩ f₂.1).card < r := by
    by_contra hge
    have hcard_le : (f₁.1 ∩ f₂.1).card ≤ r :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq f₁.2
    have hEq_inter : f₁.1 ∩ f₂.1 = f₁.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hEq : f₁.1 = f₂.1 :=
      Finset.eq_of_subset_of_card_le (hEq_inter ▸ Finset.inter_subset_right) (by rw [f₁.2, f₂.2])
    exact hne (Subtype.ext hEq)
  omega

private lemma card_le_succ_of_pairwise_close {V : Type*} [DecidableEq V] [Fintype V] {r s q : ℕ}
    {γ : {e : Finset V // e.card = r} → Fin s → ℝ}
    (hdeg : ∀ f : {e : Finset V // e.card = r},
      (Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
        (f.1 ∩ f'.1).card = r - 1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card ≤ q)
    {h : Finset V} (hh : h.card = r - 1) (i : Fin s)
    {B : Finset {e : Finset V // e.card = r}}
    (hB_sub : ∀ f' ∈ B, h ⊆ f'.1)
    (hB_close : ∀ f₁ ∈ B, ∀ f₂ ∈ B, |γ f₁ i - γ f₂ i| < 1) :
    B.card ≤ q + 1 := by
  by_cases hB : B.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hB
    have herase_sub : B.erase f₀ ⊆
        Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
          (f₀.1 ∩ f'.1).card = r - 1 ∧ ∃ j : Fin s, |γ f₀ j - γ f' j| < 1 := fun f' hf' ↦ by
      rcases Finset.mem_erase.mp hf' with ⟨hne, hf'B⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ f',
        card_inter_eq_pred_of_subset hh (hB_sub f₀ hf₀) (hB_sub f' hf'B) hne.symm,
        ⟨i, hB_close f₀ hf₀ f' hf'B⟩⟩
    have herase_le := (Finset.card_le_card herase_sub).trans (hdeg f₀)
    have hcard := Finset.card_erase_add_one hf₀
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]; omega

private lemma card_superset_conflict_le {V : Type*} [DecidableEq V] [Fintype V] {r s q : ℕ}
    {γ : {e : Finset V // e.card = r} → Fin s → ℝ}
    (hdeg : ∀ f : {e : Finset V // e.card = r},
      (Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
        (f.1 ∩ f'.1).card = r - 1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card ≤ q)
    (f : {e : Finset V // e.card = r}) {h : Finset V} (hh : h.card = r - 1) :
    (Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
      h ⊆ f'.1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card ≤ 2 * (q + 1) * s := by
  let C_coord (i : Fin s) : Finset {e : Finset V // e.card = r} :=
    Finset.univ.filter fun f' ↦ h ⊆ f'.1 ∧ |γ f i - γ f' i| < 1
  have hcoord_le : ∀ i : Fin s, (C_coord i).card ≤ 2 * (q + 1) := by
    intro i
    let B₁ := (C_coord i).filter fun f' ↦ γ f' i ≤ γ f i
    let B₂ := (C_coord i).filter fun f' ↦ γ f i < γ f' i
    have hcov : C_coord i ⊆ B₁ ∪ B₂ := fun f' hf' ↦
      (le_or_gt (γ f' i) (γ f i)).elim
        (fun hle ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf', hle⟩))
        (fun hgt ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf', hgt⟩))
    have hB₁_le : B₁.card ≤ q + 1 :=
      card_le_succ_of_pairwise_close hdeg hh i
        (fun _ hf' ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hf').1).2.1)
        fun f₁ hf₁ f₂ hf₂ ↦ by
          have h1a := abs_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2
          have h1b := (Finset.mem_filter.mp hf₁).2
          have h2a := abs_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2
          have h2b := (Finset.mem_filter.mp hf₂).2
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hB₂_le : B₂.card ≤ q + 1 :=
      card_le_succ_of_pairwise_close hdeg hh i
        (fun _ hf' ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hf').1).2.1)
        fun f₁ hf₁ f₂ hf₂ ↦ by
          have h1a := abs_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2
          have h1b := (Finset.mem_filter.mp hf₁).2
          have h2a := abs_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2
          have h2b := (Finset.mem_filter.mp hf₂).2
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (Finset.card_le_card hcov).trans
      ((Finset.card_union_le B₁ B₂).trans (by omega))
  have hbiUnion :
      (Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
        h ⊆ f'.1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1) ⊆
      Finset.univ.biUnion C_coord := fun f' hf' ↦ by
    rcases (Finset.mem_filter.mp hf').2 with ⟨hhf', i, hi⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ f', hhf', hi⟩⟩
  calc
    (Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
        h ⊆ f'.1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card
      ≤ ∑ i : Fin s, (C_coord i).card :=
        (Finset.card_le_card hbiUnion).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin s, 2 * (q + 1) := Finset.sum_le_sum fun i _ ↦ hcoord_le i
    _ = 2 * (q + 1) * s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma card_supersets_powersetCard_le {V : Type*} [DecidableEq V] [Fintype V]
    {g : Finset V} {k m : ℕ} (hgk : g.card = k) (hkm : k ≤ m) :
    (((Finset.univ : Finset V).powersetCard m).filter (g ⊆ ·)).card ≤
      (Fintype.card V) ^ (m - k) := by
  have hbij : (((Finset.univ : Finset V).powersetCard m).filter (g ⊆ ·)).card =
      ((Finset.univ \ g).powersetCard (m - k)).card := by
    refine Finset.card_bij (fun h _ ↦ h \ g) ?_ ?_ ?_
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hhm, hgh⟩
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ h) Finset.Subset.rfl,
          by rw [Finset.card_sdiff_of_subset hgh, (Finset.mem_powersetCard.mp hhm).2, hgk]⟩
    · intro h₁ hh₁ h₂ hh₂ hEq
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hh₁).2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hh₂).2, hEq]
    · intro w hw
      rcases Finset.mem_powersetCard.mp hw with ⟨hw_sub, hw_card⟩
      have hdisj : Disjoint g w := Disjoint.mono_right hw_sub disjoint_sdiff_self_right
      refine ⟨g ∪ w, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hgk, hw_card, Nat.add_sub_of_le hkm]
  rw [hbij, Finset.card_powersetCard]
  exact (choose_le_pow _ _).trans (Nat.pow_le_pow_left (Finset.card_le_univ _) (m - k))

private lemma card_powerset_subtype_eq_choose (V : Type*) [Fintype V] (r : ℕ) :
    Fintype.card {e : Finset V // e.card = r} = (Fintype.card V).choose r := by
  rw [← Finset.card_univ (α := V), ← Finset.card_powersetCard, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun e : {e : Finset V // e.card = r} ↦
        ⟨e.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.2⟩⟩
      invFun := fun e : ((Finset.univ : Finset V).powersetCard r) ↦
        ⟨e.1, (Finset.mem_powersetCard.mp e.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_conflict_pairs_inter_le {V : Type*} [DecidableEq V] [Fintype V] {r s q : ℕ}
    (hr : 1 ≤ r) {γ : {e : Finset V // e.card = r} → Fin s → ℝ}
    (hdeg : ∀ f : {e : Finset V // e.card = r},
      (Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
        (f.1 ∩ f'.1).card = r - 1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card ≤ q)
    {k : ℕ} (hkr : k < r) :
    (Finset.univ.filter fun w : {e : Finset V // e.card = r} × {e : Finset V // e.card = r} ↦
      (w.1.1 ∩ w.2.1).card = k ∧ ∃ i : Fin s, |γ w.1 i - γ w.2 i| < 1).card ≤
      2 ^ (r + 1) * (q + 1) * s * (Fintype.card V) ^ (2 * r - 1 - k) := by
  let E := {e : Finset V // e.card = r}
  set N := Fintype.card V
  have hfiber_le : ∀ f : E,
      (Finset.univ.filter fun f' : E ↦
        (f.1 ∩ f'.1).card = k ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card ≤
      2 ^ r * (2 * (q + 1) * s) * N ^ (r - 1 - k) := by
    intro f
    let S_f := Finset.univ.filter fun f' : E ↦
      (f.1 ∩ f'.1).card = k ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1
    have hcov_g : S_f ⊆ (f.1.powersetCard k).biUnion fun g ↦
        S_f.filter fun f' ↦ f.1 ∩ f'.1 = g := fun f' hf' ↦
      Finset.mem_biUnion.mpr ⟨f.1 ∩ f'.1,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, (Finset.mem_filter.mp hf').2.1⟩,
        Finset.mem_filter.mpr ⟨hf', rfl⟩⟩
    have hg_le : ∀ g ∈ f.1.powersetCard k,
        (S_f.filter fun f' ↦ f.1 ∩ f'.1 = g).card ≤ N ^ (r - 1 - k) * (2 * (q + 1) * s) := by
      intro g hg
      rcases Finset.mem_powersetCard.mp hg with ⟨_, hgk⟩
      let H_g := ((Finset.univ : Finset V).powersetCard (r - 1)).filter (g ⊆ ·)
      have hcov_h : (S_f.filter fun f' ↦ f.1 ∩ f'.1 = g) ⊆
          H_g.biUnion fun h ↦ Finset.univ.filter fun f' : E ↦
            h ⊆ f'.1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1 := by
        intro f' hf'
        rcases Finset.mem_filter.mp hf' with ⟨hf'S, hg_eq⟩
        have hgf' : g ⊆ f'.1 := hg_eq ▸ Finset.inter_subset_right
        obtain ⟨w, hw_sub, hw_card⟩ :=
          Finset.exists_subset_card_eq (s := f'.1 \ g) (n := r - 1 - k)
            (by rw [Finset.card_sdiff_of_subset hgf', f'.2, hgk]; omega)
        have hdisj : Disjoint g w := Disjoint.mono_right hw_sub disjoint_sdiff_self_right
        have hhcard : (g ∪ w).card = r - 1 := by
          rw [Finset.card_union_of_disjoint hdisj, hgk, hw_card]; omega
        exact Finset.mem_biUnion.mpr ⟨g ∪ w,
          Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hhcard⟩, Finset.subset_union_left⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ f',
            Finset.union_subset hgf' (hw_sub.trans Finset.sdiff_subset),
            (Finset.mem_filter.mp hf'S).2.2⟩⟩
      calc
        (S_f.filter fun f' ↦ f.1 ∩ f'.1 = g).card
          ≤ ∑ h ∈ H_g, (Finset.univ.filter fun f' : E ↦
              h ⊆ f'.1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card :=
            (Finset.card_le_card hcov_h).trans Finset.card_biUnion_le
        _ ≤ ∑ _h ∈ H_g, 2 * (q + 1) * s := Finset.sum_le_sum fun h hh ↦
            card_superset_conflict_le hdeg f
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hh).1).2
        _ = H_g.card * (2 * (q + 1) * s) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ N ^ (r - 1 - k) * (2 * (q + 1) * s) :=
            Nat.mul_le_mul_right _ (card_supersets_powersetCard_le hgk (by omega))
    have hcard_pow : (f.1.powersetCard k).card ≤ 2 ^ r := by
      have hsub : f.1.powersetCard k ⊆ f.1.powerset :=
        fun a ha ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ha).1
      simpa [f.2] using Finset.card_le_card hsub
    calc
      S_f.card ≤ ∑ g ∈ f.1.powersetCard k, (S_f.filter fun f' ↦ f.1 ∩ f'.1 = g).card :=
        (Finset.card_le_card hcov_g).trans Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ f.1.powersetCard k, N ^ (r - 1 - k) * (2 * (q + 1) * s) :=
          Finset.sum_le_sum hg_le
      _ = (f.1.powersetCard k).card * (N ^ (r - 1 - k) * (2 * (q + 1) * s)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ r * (N ^ (r - 1 - k) * (2 * (q + 1) * s)) := Nat.mul_le_mul_right _ hcard_pow
      _ = 2 ^ r * (2 * (q + 1) * s) * N ^ (r - 1 - k) := by ring
  have hcardE : Fintype.card E ≤ N ^ r :=
    (card_powerset_subtype_eq_choose V r).trans_le (choose_le_pow N r)
  have hprod_eq :
      (Finset.univ.filter fun w : E × E ↦
        (w.1.1 ∩ w.2.1).card = k ∧ ∃ i : Fin s, |γ w.1 i - γ w.2 i| < 1).card =
      ∑ f : E, (Finset.univ.filter fun f' : E ↦
        (f.1 ∩ f'.1).card = k ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card := by
    rw [← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  rw [hprod_eq]
  calc
    (∑ f : E, (Finset.univ.filter fun f' : E ↦
        (f.1 ∩ f'.1).card = k ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card)
      ≤ ∑ _f : E, 2 ^ r * (2 * (q + 1) * s) * N ^ (r - 1 - k) :=
        Finset.sum_le_sum fun f _ ↦ hfiber_le f
    _ = Fintype.card E * (2 ^ r * (2 * (q + 1) * s) * N ^ (r - 1 - k)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ N ^ r * (2 ^ r * (2 * (q + 1) * s) * N ^ (r - 1 - k)) := Nat.mul_le_mul_right _ hcardE
    _ = 2 ^ (r + 1) * (q + 1) * s * (N ^ r * N ^ (r - 1 - k)) := by rw [pow_succ]; ring
    _ = 2 ^ (r + 1) * (q + 1) * s * N ^ (2 * r - 1 - k) := by
        rw [← pow_add, show r + (r - 1 - k) = 2 * r - 1 - k by omega]

private lemma rpow_root_pow_eq_self {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) :
    1 ≤ (N : ℝ) ^ ((1 : ℝ) / (2 * r - 1 : ℝ)) ∧
      ((N : ℝ) ^ ((1 : ℝ) / (2 * r - 1 : ℝ))) ^ (2 * r - 1) = (N : ℝ) := by
  have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  refine ⟨Real.one_le_rpow (by exact_mod_cast hN) (div_nonneg zero_le_one h2r1_pos.le), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), hcast,
    one_div_mul_cancel h2r1_pos.ne', Real.rpow_one]

private lemma exists_subset_card_sub_pairs_ge {V : Type*} [DecidableEq V] [Fintype V] {r : ℕ}
    {p μ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset ({e : Finset V // e.card = r} × {e : Finset V // e.card = r}))
    (hμ : μ ≤ p * (Fintype.card V : ℝ) - ∑ w ∈ S, p ^ (w.1.1 ∪ w.2.1).card) :
    ∃ Q₀ : Finset V,
      μ ≤ (Q₀.card : ℝ) - ((S.filter fun w ↦ w.1.1 ⊆ Q₀ ∧ w.2.1 ⊆ Q₀).card : ℝ) := by
  let S_ind (Q : Finset V) := S.filter fun w ↦ w.1.1 ⊆ Q ∧ w.2.1 ⊆ Q
  have hexp_S :
      (∑ Q : Finset V, TauCeti.UniformHypergraph.bernoulliWeight p Q * ((S_ind Q).card : ℝ)) =
        ∑ w ∈ S, p ^ (w.1.1 ∪ w.2.1).card := by
    have hcard_Q : ∀ Q : Finset V,
        ((S_ind Q).card : ℝ) = ∑ w ∈ S, if w.1.1 ∪ w.2.1 ⊆ Q then (1 : ℝ) else 0 := fun Q ↦ by
      simp only [S_ind, Finset.union_subset_iff]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast; rfl
    simp_rw [hcard_Q, Finset.mul_sum, mul_ite, mul_one, mul_zero]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [← Finset.sum_filter, TauCeti.UniformHypergraph.sum_bernoulliWeight_superset]
  have hexp_diff :
      (∑ Q : Finset V, TauCeti.UniformHypergraph.bernoulliWeight p Q *
          ((Q.card : ℝ) - ((S_ind Q).card : ℝ))) =
      p * (Fintype.card V : ℝ) - ∑ w ∈ S, p ^ (w.1.1 ∪ w.2.1).card := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, TauCeti.UniformHypergraph.sum_bernoulliWeight_mul_card, hexp_S]
  by_contra! hlt
  have hex_pos : ∃ Q₁ ∈ (Finset.univ : Finset (Finset V)),
      0 < TauCeti.UniformHypergraph.bernoulliWeight p Q₁ := by
    by_contra! hle0
    have h0 : (∑ Q : Finset V, TauCeti.UniformHypergraph.bernoulliWeight p Q) = 0 :=
      Finset.sum_eq_zero fun Q _ ↦ le_antisymm (hle0 Q (Finset.mem_univ Q))
        (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hp₀ hp₁ Q)
    rw [TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one] at h0; linarith
  rcases hex_pos with ⟨Q₁, hQ₁, hpos₁⟩
  have hstrict := calc
    (∑ Q : Finset V, TauCeti.UniformHypergraph.bernoulliWeight p Q *
        ((Q.card : ℝ) - ((S_ind Q).card : ℝ)))
      < ∑ Q : Finset V, TauCeti.UniformHypergraph.bernoulliWeight p Q * μ :=
        Finset.sum_lt_sum (fun Q _ ↦ mul_le_mul_of_nonneg_left (hlt Q).le
          (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hp₀ hp₁ Q))
          ⟨Q₁, hQ₁, mul_lt_mul_of_pos_left (hlt Q₁) hpos₁⟩
    _ = μ := by rw [← Finset.sum_mul, TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one, one_mul]
  linarith

private lemma rainbow_power_term_le {r k : ℕ} (hkr : k < r) {c₀ y : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_le_one : c₀ ≤ 1) (hy_ge_one : 1 ≤ y) :
    (c₀ / y ^ (2 * r - 2)) ^ (2 * r - k) * (y ^ (2 * r - 1)) ^ (2 * r - 1 - k) ≤ c₀ ^ 2 * y := by
  have hy_pos : 0 < y := by linarith
  rw [div_pow, ← pow_mul, ← pow_mul]
  have hexp_id : (2 * r - 1) * (2 * r - 1 - k) + k = (2 * r - 2) * (2 * r - k) + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkr)
    rw [show 2 * (k + 1 + m) - 1 = k + (k + 2 * m + 1) by omega,
      show k + (k + 2 * m + 1) - k = k + 2 * m + 1 by omega,
      show 2 * (k + 1 + m) - 2 = 2 * k + 2 * m by omega,
      show 2 * (k + 1 + m) - k = k + 2 * m + 2 by omega]
    ring
  have hy_num_le : y ^ ((2 * r - 1) * (2 * r - 1 - k)) ≤ y ^ ((2 * r - 2) * (2 * r - k)) * y := by
    rw [← pow_succ, ← hexp_id]; exact pow_le_pow_right₀ hy_ge_one (Nat.le_add_right _ k)
  have hden_pos : 0 < y ^ ((2 * r - 2) * (2 * r - k)) := pow_pos hy_pos _
  have hc₀_pow : c₀ ^ (2 * r - k) ≤ c₀ ^ 2 :=
    pow_le_pow_of_le_one hc₀_pos.le hc₀_le_one (by omega)
  calc
    c₀ ^ (2 * r - k) / y ^ ((2 * r - 2) * (2 * r - k)) * y ^ ((2 * r - 1) * (2 * r - 1 - k))
      ≤ c₀ ^ (2 * r - k) *
          ((y ^ ((2 * r - 2) * (2 * r - k)) * y) / y ^ ((2 * r - 2) * (2 * r - k))) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy_num_le hden_pos.le)
          (pow_nonneg hc₀_pos.le _)
    _ = c₀ ^ (2 * r - k) * y := by rw [mul_div_cancel_left₀ y hden_pos.ne']
    _ ≤ c₀ ^ 2 * y := mul_le_mul_of_nonneg_right hc₀_pow hy_pos.le

private lemma sum_pow_card_union_eq_sum_range {V : Type*} [DecidableEq V] {r : ℕ} (p : ℝ)
    (S : Finset ({e : Finset V // e.card = r} × {e : Finset V // e.card = r}))
    (hne : ∀ w ∈ S, w.1 ≠ w.2) :
    (∑ w ∈ S, p ^ (w.1.1 ∪ w.2.1).card) =
      ∑ k ∈ Finset.range r,
        p ^ (2 * r - k) * ((S.filter fun w ↦ (w.1.1 ∩ w.2.1).card = k).card : ℝ) := by
  have hmem_range : ∀ w ∈ S, (w.1.1 ∩ w.2.1).card ∈ Finset.range r := by
    intro w hw; rw [Finset.mem_range]; by_contra hge
    have hw1 := w.1.2
    have hle : (w.1.1 ∩ w.2.1).card ≤ r :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hw1
    have hEq1 : w.1.1 ∩ w.2.1 = w.1.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hEq2 : w.1.1 = w.2.1 :=
      Finset.eq_of_subset_of_card_le (hEq1 ▸ Finset.inter_subset_right) (by rw [hw1, w.2.2])
    exact hne w hw (Subtype.ext hEq2)
  rw [← Finset.sum_fiberwise_of_maps_to hmem_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ w ∈ S.filter (fun w ↦ (w.1.1 ∩ w.2.1).card = k),
      p ^ (w.1.1 ∪ w.2.1).card = p ^ (2 * r - k) := fun w hw ↦ by
    have hunion := Finset.card_union_add_card_inter w.1.1 w.2.1
    rw [w.1.2, w.2.2, (Finset.mem_filter.mp hw).2] at hunion; congr 1; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Babai-type anti-Ramsey subhypergraph lemma**: for all positive integers `r` and `s` and any
`q : ℕ`, there exists a constant `c > 0` such that for every finite vertex type `V` and every edge
weighting `γ : {e : Finset V // e.card = r} → Fin s → ℝ` in which each `r`-edge `f` has at most
`q` edges `f'` with `(f.1 ∩ f'.1).card = r - 1` and `|γ f i - γ f' i| < 1` for some `i : Fin s`,
there exists a subset `U' : Finset V` with `c * |V| ^ (1 / (2r - 1)) ≤ U'.card` such that all
distinct `r`-edges `f ≠ f'` contained in `U'` satisfy `1 ≤ |γ f i - γ f' i|` for every `i : Fin s`.
-/
theorem exists_rainbow_subhypergraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (q : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type*) [DecidableEq V] [Fintype V]
        (γ : {e : Finset V // e.card = r} → Fin s → ℝ),
        (∀ f : {e : Finset V // e.card = r},
          (Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
            (f.1 ∩ f'.1).card = r - 1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card ≤ q) →
        ∃ U' : Finset V,
          c * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (2 * r - 1 : ℝ)) ≤ (U'.card : ℝ) ∧
          ∀ ⦃f f' : {e : Finset V // e.card = r}⦄,
            f.1 ⊆ U' → f'.1 ⊆ U' → f ≠ f' → ∀ i : Fin s, 1 ≤ |γ f i - γ f' i| := by
  let M : ℝ := (2 ^ (r + 1) * (q + 1) * s : ℕ)
  have hM_ge : (4 : ℝ) ≤ M := by
    have hpow : 4 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (n := 2) (i := 2) (by omega) (by omega)
    dsimp only [M]; exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul hpow (Nat.succ_pos q)) hs
  have hM_pos : 0 < M := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let c₀ : ℝ := 1 / (2 * (r : ℝ) * M)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le_one : c₀ ≤ 1 := by
    dsimp only [c₀]; rw [div_le_one (by positivity)]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  refine ⟨c₀ / 2, half_pos hc₀_pos, fun V _ _ γ hdeg ↦ ?_⟩
  set N := Fintype.card V
  by_cases hN : 1 ≤ N
  · obtain ⟨hy_ge_one, hy_pow⟩ := rpow_root_pow_eq_self hr hN
    set y : ℝ := (N : ℝ) ^ ((1 : ℝ) / (2 * r - 1 : ℝ))
    let p : ℝ := c₀ / y ^ (2 * r - 2)
    have hy_pos : 0 < y := by linarith
    have hp_nonneg : 0 ≤ p := div_nonneg hc₀_pos.le (pow_nonneg hy_pos.le _)
    have hp_le_one : p ≤ 1 :=
      (div_le_div_of_nonneg_left hc₀_pos.le zero_lt_one (one_le_pow₀ hy_ge_one)).trans
        ((div_one c₀).trans_le hc₀_le_one)
    have hpN : p * (N : ℝ) = c₀ * y := by
      rw [← hy_pow, show 2 * r - 1 = (2 * r - 2) + 1 by omega, pow_succ]
      dsimp only [p]; have hne : y ^ (2 * r - 2) ≠ 0 := pow_ne_zero _ hy_pos.ne'; field_simp
    let E := {e : Finset V // e.card = r}
    let S : Finset (E × E) := Finset.univ.filter fun w : E × E ↦
      w.1 ≠ w.2 ∧ ∃ i : Fin s, |γ w.1 i - γ w.2 i| < 1
    have hsum_S_le : (∑ w ∈ S, p ^ (w.1.1 ∪ w.2.1).card) ≤ (c₀ / 2) * y := by
      have hterm_le : ∀ k ∈ Finset.range r,
          p ^ (2 * r - k) * ((S.filter fun w ↦ (w.1.1 ∩ w.2.1).card = k).card : ℝ) ≤
            M * c₀ ^ 2 * y := fun k hk ↦ by
        have hkr : k < r := Finset.mem_range.mp hk
        have hsub : S.filter (fun w ↦ (w.1.1 ∩ w.2.1).card = k) ⊆
            Finset.univ.filter fun w : E × E ↦
              (w.1.1 ∩ w.2.1).card = k ∧ ∃ i : Fin s, |γ w.1 i - γ w.2 i| < 1 :=
          fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2⟩
        have hcard_k : ((S.filter fun w ↦ (w.1.1 ∩ w.2.1).card = k).card : ℝ) ≤
            M * (N : ℝ) ^ (2 * r - 1 - k) := by
          have hnat := (Finset.card_le_card hsub).trans (card_conflict_pairs_inter_le hr hdeg hkr)
          dsimp only [M, N] at hnat ⊢; exact_mod_cast hnat
        have hpN_pow : p ^ (2 * r - k) * (N : ℝ) ^ (2 * r - 1 - k) ≤ c₀ ^ 2 * y := by
          rw [← hy_pow]; exact rainbow_power_term_le hkr hc₀_pos hc₀_le_one hy_ge_one
        have h1 := mul_le_mul_of_nonneg_left hcard_k (pow_nonneg hp_nonneg (2 * r - k))
        have h2 := mul_le_mul_of_nonneg_left hpN_pow hM_pos.le
        linarith
      have hrmc₀ : 2 * (r : ℝ) * M * c₀ = 1 := mul_one_div_cancel (by positivity)
      rw [sum_pow_card_union_eq_sum_range p S fun w hw ↦ (Finset.mem_filter.mp hw).2.1]
      exact (Finset.sum_le_sum hterm_le).trans_eq <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (r : ℝ) * (M * c₀ ^ 2 * y) = ((2 * (r : ℝ) * M * c₀) / 2) * c₀ * y := by ring
          _ = (c₀ / 2) * y := by rw [hrmc₀]; ring
    obtain ⟨Q₀, hQ₀⟩ := exists_subset_card_sub_pairs_ge (μ := (c₀ / 2) * y) hp_nonneg hp_le_one S
      (by linarith)
    let S_Q₀ := S.filter fun w ↦ w.1.1 ⊆ Q₀ ∧ w.2.1 ⊆ Q₀
    have hne_f : ∀ f : E, f.1.Nonempty := fun f ↦ Finset.card_pos.mp (by rw [f.2]; omega)
    let pick : E → V := fun f ↦ (hne_f f).choose
    have hpick_mem : ∀ f : E, pick f ∈ f.1 := fun f ↦ (hne_f f).choose_spec
    let D : Finset V := S_Q₀.image fun w ↦ pick w.1
    have hDQ₀ : D ⊆ Q₀ := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2.1 (hpick_mem w.1)
    refine ⟨Q₀ \ D, ?_, fun f f' hfU hf'U hne i ↦ ?_⟩
    · have hcardD : (D.card : ℝ) ≤ (S_Q₀.card : ℝ) := by exact_mod_cast Finset.card_image_le
      rw [Finset.card_sdiff_of_subset hDQ₀, Nat.cast_sub (Finset.card_le_card hDQ₀)]; linarith
    · by_contra! hlt
      have hwS : (f, f') ∈ S_Q₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ⟨i, hlt⟩⟩,
          hfU.trans Finset.sdiff_subset, hf'U.trans Finset.sdiff_subset⟩
      exact (Finset.mem_sdiff.mp (hfU (hpick_mem f))).2 (Finset.mem_image.mpr ⟨(f, f'), hwS, rfl⟩)
  · have hN0 : N = 0 := by omega
    have h2r1_ne : (2 * (r : ℝ) - 1) ≠ 0 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    refine ⟨∅, ?_, fun f _ hfU _ _ _ ↦ ?_⟩
    · rw [hN0, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero h2r1_ne), mul_zero,
        Finset.card_empty, Nat.cast_zero]
    · have hcard := f.2; rw [Finset.subset_empty.mp hfU, Finset.card_empty] at hcard; omega

/-- Integer-polynomial bound form of `exists_rainbow_subhypergraph`: for `1 ≤ r`, `1 ≤ s`, and
`q : ℕ`, there exists `C ≥ 1` such that `Fintype.card V ≤ C * U'.card ^ (2 * r - 1)` (and
`1 ≤ U'.card` whenever `1 ≤ Fintype.card V`). -/
theorem exists_rainbow_subhypergraph_nat {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (q : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [DecidableEq V] [Fintype V]
        (γ : {e : Finset V // e.card = r} → Fin s → ℝ),
        (∀ f : {e : Finset V // e.card = r},
          (Finset.univ.filter fun f' : {e : Finset V // e.card = r} ↦
            (f.1 ∩ f'.1).card = r - 1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card ≤ q) →
        ∃ U' : Finset V,
          Fintype.card V ≤ C * U'.card ^ (2 * r - 1) ∧
          (1 ≤ Fintype.card V → 1 ≤ U'.card) ∧
          ∀ ⦃f f' : {e : Finset V // e.card = r}⦄,
            f.1 ⊆ U' → f'.1 ⊆ U' → f ≠ f' → ∀ i : Fin s, 1 ≤ |γ f i - γ f' i| := by
  obtain ⟨c, hc_pos, hRainbow⟩ := exists_rainbow_subhypergraph hr hs q
  let C : ℕ := max 1 ⌈(1 / c) ^ (2 * r - 1)⌉₊
  refine ⟨C, le_max_left _ _, fun V _ _ γ hdeg ↦ ?_⟩
  obtain ⟨U', hcard_le, hsep⟩ := hRainbow V γ hdeg
  refine ⟨U', ?_, ?_, hsep⟩
  · by_cases hN : 1 ≤ Fintype.card V
    · obtain ⟨hy_ge_one, hy_pow⟩ := rpow_root_pow_eq_self hr hN
      set y := (Fintype.card V : ℝ) ^ ((1 : ℝ) / (2 * r - 1 : ℝ))
      have hpow_le : (c * y) ^ (2 * r - 1) ≤ (U'.card : ℝ) ^ (2 * r - 1) :=
        pow_le_pow_left₀ (mul_nonneg hc_pos.le (by linarith)) hcard_le (2 * r - 1)
      rw [mul_pow, hy_pow] at hpow_le
      have hC_ge : (1 / c) ^ (2 * r - 1) ≤ (C : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hN_real : (Fintype.card V : ℝ) ≤ ((C * U'.card ^ (2 * r - 1) : ℕ) : ℝ) := by
        calc
          (Fintype.card V : ℝ)
            = (1 / c) ^ (2 * r - 1) * (c ^ (2 * r - 1) * (Fintype.card V : ℝ)) := by
                rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hc_pos.ne', one_pow, one_mul]
          _ ≤ (1 / c) ^ (2 * r - 1) * (U'.card : ℝ) ^ (2 * r - 1) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ (C : ℝ) * (U'.card : ℝ) ^ (2 * r - 1) :=
                mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (Nat.cast_nonneg _) _)
          _ = ((C * U'.card ^ (2 * r - 1) : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast hN_real
    · omega
  · intro hN
    obtain ⟨hy_ge_one, _⟩ := rpow_root_pow_eq_self hr hN
    have hpos : (0 : ℝ) < (U'.card : ℝ) := lt_of_lt_of_le (mul_pos hc_pos (by linarith)) hcard_le
    have hnat_pos : 0 < U'.card := by exact_mod_cast hpos
    omega

end RainbowLemma

/-! ### Ordered-tuple multiplicative separation corollaries -/

section MultiplicativeSeparation

private lemma log_two_close_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x / Real.log 2 - Real.log y / Real.log 2| < 1 ↔ x < 2 * y ∧ y < 2 * x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← sub_div, abs_div, abs_of_pos hlog2, div_lt_one hlog2, abs_lt]
  have h2x : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx.ne'
  have h2y : Real.log (2 * y) = Real.log 2 + Real.log y := Real.log_mul (by norm_num) hy.ne'
  have hlt1 : -Real.log 2 < Real.log x - Real.log y ↔ y < 2 * x := by
    rw [← Real.log_lt_log_iff hy (mul_pos (by norm_num) hx), h2x]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlt2 : Real.log x - Real.log y < Real.log 2 ↔ x < 2 * y := by
    rw [← Real.log_lt_log_iff hx (mul_pos (by norm_num) hy), h2y]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlt1, hlt2, and_comm]

private noncomputable def zeroSafeLogWeight {V : Type*} [Fintype V] [LinearOrder V] {D s : ℕ}
    (σ : Fin s → (Fin D ↪o V) → ℝ)
    (equivE : {e : Finset V // e.card = D} ≃ Fin (Fintype.card {e : Finset V // e.card = D}))
    (e : {e : Finset V // e.card = D}) (i : Fin s) : ℝ :=
  let a := finsetCardEquivOrderEmb V D e
  if σ i a ≠ 0 then Real.log |σ i a| / Real.log 2
  else
    let nzVals : Finset ℝ :=
      (Finset.univ.filter fun b : Fin D ↪o V ↦ σ i b ≠ 0).image
        fun b ↦ Real.log |σ i b| / Real.log 2
    (if h : nzVals.Nonempty then nzVals.min' h - 2 else 0) - 2 * ((equivE e : ℕ) : ℝ)

private lemma zeroSafeLogWeight_close_iff {V : Type*} [Fintype V] [LinearOrder V] {D s : ℕ}
    (σ : Fin s → (Fin D ↪o V) → ℝ)
    (equivE : {e : Finset V // e.card = D} ≃ Fin (Fintype.card {e : Finset V // e.card = D}))
    {e e' : {e : Finset V // e.card = D}} (hne : e ≠ e') (i : Fin s) :
    |zeroSafeLogWeight σ equivE e i - zeroSafeLogWeight σ equivE e' i| < 1 ↔
      |σ i (finsetCardEquivOrderEmb V D e)| < 2 * |σ i (finsetCardEquivOrderEmb V D e')| ∧
      |σ i (finsetCardEquivOrderEmb V D e')| < 2 * |σ i (finsetCardEquivOrderEmb V D e)| := by
  set a := finsetCardEquivOrderEmb V D e
  set a' := finsetCardEquivOrderEmb V D e'
  let nzVals : Finset ℝ :=
    (Finset.univ.filter fun b : Fin D ↪o V ↦ σ i b ≠ 0).image
      fun b ↦ Real.log |σ i b| / Real.log 2
  let base : ℝ := if h : nzVals.Nonempty then nzVals.min' h - 2 else 0
  have hbase_le : ∀ {b : Fin D ↪o V}, σ i b ≠ 0 →
      base ≤ Real.log |σ i b| / Real.log 2 - 2 := fun {b} hb ↦ by
    have hmem : Real.log |σ i b| / Real.log 2 ∈ nzVals :=
      Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, rfl⟩
    have hne_nz : nzVals.Nonempty := ⟨_, hmem⟩
    dsimp only [base]; simp only [hne_nz, ↓reduceDIte]
    linarith [nzVals.min'_le _ hmem]
  dsimp only [zeroSafeLogWeight]
  change |(if σ i a ≠ 0 then Real.log |σ i a| / Real.log 2 else base - 2 * ↑↑(equivE e)) -
      (if σ i a' ≠ 0 then Real.log |σ i a'| / Real.log 2 else base - 2 * ↑↑(equivE e'))| < 1 ↔
    |σ i a| < 2 * |σ i a'| ∧ |σ i a'| < 2 * |σ i a|
  by_cases ha : σ i a ≠ 0 <;> by_cases ha' : σ i a' ≠ 0
  · simp only [ha, ha', ne_eq, not_false_eq_true, ↓reduceIte]
    exact log_two_close_iff (abs_pos.mpr ha) (abs_pos.mpr ha')
  · push Not at ha'
    simp only [ha, ha', ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceIte, abs_zero, mul_zero]
    have hle := hbase_le ha
    have hnat_nonneg : (0 : ℝ) ≤ ((equivE e' : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs_ge : 1 ≤ |Real.log |σ i a| / Real.log 2 - (base - 2 * ((equivE e' : ℕ) : ℝ))| :=
      (by linarith : 1 ≤ Real.log |σ i a| / Real.log 2 - (base - 2 * ↑↑(equivE e'))).trans
        (le_abs_self _)
    exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge habs_ge),
      fun ⟨hlt, _⟩ ↦ absurd hlt (not_lt_of_ge (abs_nonneg _))⟩
  · push Not at ha
    simp only [ha, ha', ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceIte, abs_zero, mul_zero]
    have hle := hbase_le ha'
    have hnat_nonneg : (0 : ℝ) ≤ ((equivE e : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs_ge : 1 ≤ |(base - 2 * ((equivE e : ℕ) : ℝ)) - Real.log |σ i a'| / Real.log 2| := by
      rw [abs_sub_comm]
      exact (by linarith : 1 ≤ Real.log |σ i a'| / Real.log 2 - (base - 2 * ↑↑(equivE e))).trans
        (le_abs_self _)
    exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge habs_ge),
      fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt_of_ge (abs_nonneg _))⟩
  · push Not at ha ha'
    simp only [ha, ha', ne_eq, not_true_eq_false, ↓reduceIte, abs_zero, mul_zero, lt_self_iff_false,
      and_self, iff_false, not_lt]
    have hne_nat : (equivE e : ℕ) ≠ (equivE e' : ℕ) :=
      Fin.val_ne_of_ne fun hEq ↦ hne (equivE.injective hEq)
    have hdiff_ge : (1 : ℝ) ≤ |((equivE e' : ℕ) : ℝ) - ((equivE e : ℕ) : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne_nat with hlt | hgt
      · have h1 : ((equivE e : ℕ) : ℝ) + 1 ≤ ((equivE e' : ℕ) : ℝ) := by exact_mod_cast hlt
        exact (by linarith : (1 : ℝ) ≤ ↑↑(equivE e') - ↑↑(equivE e)).trans (le_abs_self _)
      · have h1 : ((equivE e' : ℕ) : ℝ) + 1 ≤ ((equivE e : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_sub_comm]
        exact (by linarith : (1 : ℝ) ≤ ↑↑(equivE e) - ↑↑(equivE e')).trans (le_abs_self _)
    have hEq_diff : (base - 2 * ((equivE e : ℕ) : ℝ)) - (base - 2 * ((equivE e' : ℕ) : ℝ)) =
        2 * (((equivE e' : ℕ) : ℝ) - ((equivE e : ℕ) : ℝ)) := by ring
    rw [hEq_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

/-- **Ordered-tuple multiplicative separation extraction**: for every positive integer `D` and all
`s, q : ℕ`, there exists an integer constant `C ≥ 1` such that for every finite linearly ordered
type `V` and every family `σ : Fin s → (Fin D ↪o V) → ℝ` in which each `a : Fin D ↪o V` has at
most `q` tuples `b : Fin D ↪o V` whose underlying `D`-sets intersect in `D - 1` elements and satisfy
`|σ i a| < 2 * |σ i b| ∧ |σ i b| < 2 * |σ i a|` for some `i : Fin s`, there exists a subset
`U' : Finset V` with `Fintype.card V ≤ C * U'.card ^ (2 * D - 1)` (and `1 ≤ U'.card` if `V` is
nonempty) on which every distinct pair `a ≠ b : Fin D ↪o U'` is factor-`2` separated in absolute
value across all `i : Fin s`. -/
theorem exists_multiplicative_separated_subset {D : ℕ} (hD : 1 ≤ D) (s q : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [Fintype V] [LinearOrder V] (σ : Fin s → (Fin D ↪o V) → ℝ),
        (∀ a : Fin D ↪o V,
          (Finset.univ.filter fun b : Fin D ↪o V ↦
            ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = D - 1 ∧
              ∃ i : Fin s, |σ i a| < 2 * |σ i b| ∧ |σ i b| < 2 * |σ i a|).card ≤ q) →
        ∃ U' : Finset V,
          Fintype.card V ≤ C * U'.card ^ (2 * D - 1) ∧
          (1 ≤ Fintype.card V → 1 ≤ U'.card) ∧
          ∀ (a b : Fin D ↪o U'), a ≠ b → ∀ i : Fin s,
            2 * |σ i (b.trans (finsetSubtypeEmb U'))| ≤ |σ i (a.trans (finsetSubtypeEmb U'))| ∨
            2 * |σ i (a.trans (finsetSubtypeEmb U'))| ≤ |σ i (b.trans (finsetSubtypeEmb U'))| := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨1, le_rfl, fun V _ _ _ _ ↦ ⟨Finset.univ, ?_, ?_, fun _ _ _ i ↦ Fin.elim0 i⟩⟩
    · rw [Finset.card_univ, one_mul]
      by_cases hN : 1 ≤ Fintype.card V
      · exact Nat.le_self_pow (by omega) _
      · have h0 : Fintype.card V = 0 := by omega
        simp [h0]
    · rw [Finset.card_univ]; exact id
  · obtain ⟨C, hC, hRainbow⟩ := exists_rainbow_subhypergraph_nat hD hs q
    refine ⟨C, hC, fun V _ _ σ hdeg ↦ ?_⟩
    let E := {e : Finset V // e.card = D}
    let equivE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
    let γ : E → Fin s → ℝ := zeroSafeLogWeight σ equivE
    have hmap_eq : ∀ f : E,
        Finset.univ.map (finsetCardEquivOrderEmb V D f).toEmbedding = f.1 := fun f ↦ by
      have hsymm := (finsetCardEquivOrderEmb V D).symm_apply_apply f
      rw [finsetCardEquivOrderEmb_symm_apply] at hsymm
      exact congrArg Subtype.val hsymm
    have hdeg_γ : ∀ f : E,
        (Finset.univ.filter fun f' : E ↦
          (f.1 ∩ f'.1).card = D - 1 ∧ ∃ i : Fin s, |γ f i - γ f' i| < 1).card ≤ q := by
      intro f
      set a := finsetCardEquivOrderEmb V D f
      refine (Finset.card_le_card_of_injOn (finsetCardEquivOrderEmb V D) (fun f' hf' ↦ ?_)
        (fun _ _ _ _ hEq ↦ (finsetCardEquivOrderEmb V D).injective hEq)).trans (hdeg a)
      rcases (Finset.mem_filter.mp hf').2 with ⟨hinter, i, hclose⟩
      have hne : f ≠ f' := fun hEq ↦ by rw [← hEq, Finset.inter_self, f.2] at hinter; omega
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, i,
        (zeroSafeLogWeight_close_iff σ equivE hne i).mp hclose⟩)
      rwa [hmap_eq f, hmap_eq f']
    obtain ⟨U', hcard, hpos, hsep⟩ := hRainbow V γ hdeg_γ
    refine ⟨U', hcard, hpos, fun a b hab i ↦ ?_⟩
    set a' : Fin D ↪o V := a.trans (finsetSubtypeEmb U')
    set b' : Fin D ↪o V := b.trans (finsetSubtypeEmb U')
    have ha'b' : a' ≠ b' := fun hEq ↦ hab <| by
      ext j
      have hj := congrArg (fun g : Fin D ↪o V ↦ g j) hEq
      simpa only [a', b', RelEmbedding.trans_apply, finsetSubtypeEmb_apply] using hj
    let f : E := (finsetCardEquivOrderEmb V D).symm a'
    let f' : E := (finsetCardEquivOrderEmb V D).symm b'
    have hff' : f ≠ f' := fun hEq ↦ ha'b' ((finsetCardEquivOrderEmb V D).symm.injective hEq)
    have hfU' : f.1 ⊆ U' := fun v hv ↦ by
      change v ∈ ((finsetCardEquivOrderEmb V D).symm a').1 at hv
      rw [finsetCardEquivOrderEmb_symm_apply] at hv
      rcases Finset.mem_map.mp hv with ⟨j, _, rfl⟩; simp [a']
    have hf'U' : f'.1 ⊆ U' := fun v hv ↦ by
      change v ∈ ((finsetCardEquivOrderEmb V D).symm b').1 at hv
      rw [finsetCardEquivOrderEmb_symm_apply] at hv
      rcases Finset.mem_map.mp hv with ⟨j, _, rfl⟩; simp [b']
    have hnot_close : ¬ (|γ f i - γ f' i| < 1) := not_lt.mpr (hsep hfU' hf'U' hff' i)
    rw [zeroSafeLogWeight_close_iff σ equivE hff' i,
      (finsetCardEquivOrderEmb V D).apply_symm_apply a',
      (finsetCardEquivOrderEmb V D).apply_symm_apply b', not_and_or, not_lt, not_lt] at hnot_close
    exact hnot_close

/-- Per-coordinate conflict-bound corollary of `exists_multiplicative_separated_subset`: if for
each individual index `i : Fin s` and tuple `a : Fin D ↪o V` there are at most `q` tuples `b`
intersecting `a` in `D - 1` elements with `|σ i a| < 2 * |σ i b| ∧ |σ i b| < 2 * |σ i a|`, then
there exists `U' : Finset V` with `Fintype.card V ≤ C * U'.card ^ (2 * D - 1)` on which every
`σ i` is pairwise factor-`2` separated in absolute value. -/
theorem exists_multiplicative_separated_subset_of_coord_bound {D : ℕ} (hD : 1 ≤ D) (s q : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (V : Type*) [Fintype V] [LinearOrder V] (σ : Fin s → (Fin D ↪o V) → ℝ),
        (∀ (i : Fin s) (a : Fin D ↪o V),
          (Finset.univ.filter fun b : Fin D ↪o V ↦
            ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = D - 1 ∧
              |σ i a| < 2 * |σ i b| ∧ |σ i b| < 2 * |σ i a|).card ≤ q) →
        ∃ U' : Finset V,
          Fintype.card V ≤ C * U'.card ^ (2 * D - 1) ∧
          (1 ≤ Fintype.card V → 1 ≤ U'.card) ∧
          ∀ (a b : Fin D ↪o U'), a ≠ b → ∀ i : Fin s,
            2 * |σ i (b.trans (finsetSubtypeEmb U'))| ≤ |σ i (a.trans (finsetSubtypeEmb U'))| ∨
            2 * |σ i (a.trans (finsetSubtypeEmb U'))| ≤ |σ i (b.trans (finsetSubtypeEmb U'))| := by
  obtain ⟨C, hC, hJoint⟩ := exists_multiplicative_separated_subset hD s (s * q)
  refine ⟨C, hC, fun V _ _ σ hcoord ↦ hJoint V σ fun a ↦ ?_⟩
  let F_i (i : Fin s) : Finset (Fin D ↪o V) :=
    Finset.univ.filter fun b : Fin D ↪o V ↦
      ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = D - 1 ∧
        |σ i a| < 2 * |σ i b| ∧ |σ i b| < 2 * |σ i a|
  have hsub :
      (Finset.univ.filter fun b : Fin D ↪o V ↦
        ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = D - 1 ∧
          ∃ i : Fin s, |σ i a| < 2 * |σ i b| ∧ |σ i b| < 2 * |σ i a|) ⊆
      Finset.univ.biUnion F_i := fun b hb ↦ by
    rcases (Finset.mem_filter.mp hb).2 with ⟨hinter, i, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hinter, h1, h2⟩⟩
  calc
    (Finset.univ.filter fun b : Fin D ↪o V ↦
        ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = D - 1 ∧
          ∃ i : Fin s, |σ i a| < 2 * |σ i b| ∧ |σ i b| < 2 * |σ i a|).card
      ≤ ∑ i : Fin s, (F_i i).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin s, q := Finset.sum_le_sum fun i _ ↦ hcoord i a
    _ = s * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end MultiplicativeSeparation

/-! ### Separation and non-vacuity benchmarks -/

section Benchmarks

private def fin4Pair (x y : Fin 4) (hxy : x < y) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono (fun i ↦ if i = 0 then x else y) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

private lemma fin4Pair_zero (x y : Fin 4) (hxy : x < y) : fin4Pair x y hxy 0 = x := rfl

private lemma fin4Pair_one (x y : Fin 4) (hxy : x < y) : fin4Pair x y hxy 1 = y := rfl

/-- Positive and negative separation witnesses for `IsOrderedMono` and `IsMonoClique` on `Fin 4`:
under the ordered pair coloring `χ a = if a 0 = 0 ∧ a 1 = 1 then 1 else 0`, `{1, 2, 3}` is
`0`-monochromatic of size `3` whereas `{0, 1, 2}` is not monochromatic in either color. -/
theorem exists_isOrderedMono_and_not_isOrderedMono_fin4 :
    ∃ χ : (Fin 2 ↪o Fin 4) → Fin 2,
      IsOrderedMono χ ({1, 2, 3} : Finset (Fin 4)) 0 ∧
      IsMonoClique 2 (χ ∘ finsetCardEquivOrderEmb (Fin 4) 2) ({1, 2, 3} : Finset (Fin 4)) 0 ∧
      ∀ c : Fin 2, ¬ IsOrderedMono χ ({0, 1, 2} : Finset (Fin 4)) c := by
  let χ : (Fin 2 ↪o Fin 4) → Fin 2 := fun a ↦ if a 0 = 0 ∧ a 1 = 1 then 1 else 0
  have hmono : IsOrderedMono χ ({1, 2, 3} : Finset (Fin 4)) 0 := by
    intro a; dsimp only [χ]
    have hmem : (a 0 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := (a 0).2
    have hne0 : (a.trans (finsetSubtypeEmb ({1, 2, 3} : Finset (Fin 4)))) 0 ≠ 0 := by
      rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]
      intro h0; rw [h0] at hmem; exact absurd hmem (by decide)
    simp only [hne0, false_and, ↓reduceIte]
  refine ⟨χ, hmono, isOrderedMono_iff_isMonoClique.mp hmono, fun c hc ↦ ?_⟩
  have hcm := isOrderedMono_iff_isMonoClique.mp hc
  have h01_card : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have h02_card : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  have h01 := hcm {0, 1} h01_card (by decide)
  have h02 := hcm {0, 2} h02_card (by decide)
  let a01 := fin4Pair 0 1 (by decide)
  let a02 := fin4Pair 0 2 (by decide)
  have heq01 : finsetCardEquivOrderEmb (Fin 4) 2 ⟨{0, 1}, h01_card⟩ = a01 := by
    rw [finsetCardEquivOrderEmb_apply]
    refine (Finset.orderEmbOfFin_unique' h01_card fun i ↦ ?_).symm
    fin_cases i <;> simp [a01, fin4Pair_zero, fin4Pair_one]
  have heq02 : finsetCardEquivOrderEmb (Fin 4) 2 ⟨{0, 2}, h02_card⟩ = a02 := by
    rw [finsetCardEquivOrderEmb_apply]
    refine (Finset.orderEmbOfFin_unique' h02_card fun i ↦ ?_).symm
    fin_cases i <;> simp [a02, fin4Pair_zero, fin4Pair_one]
  dsimp only [Function.comp_apply] at h01 h02
  rw [heq01] at h01; rw [heq02] at h02
  have hv01 : χ a01 = 1 := by simp [χ, a01, fin4Pair_zero, fin4Pair_one]
  have hv02 : χ a02 = 0 := by simp [χ, a02, fin4Pair_zero, fin4Pair_one]
  rw [hv01] at h01; rw [hv02] at h02
  exact absurd (h01.trans h02.symm) (by decide)

/-- Non-degenerate `D = 2` witness on `Fin 4` for `exists_multiplicative_separated_subset`: the
pair function `σ 0 a = 2 ^ (a 0) + 2 ^ (a 1)` has genuinely conflicting `1`-intersecting pairs
(`{0, 2}` and `{1, 2}` give values `5` and `6` with `5 < 12` and `6 < 10`), yet satisfies the
bounded-conflict hypothesis with `q = 6`. -/
theorem exists_nontrivial_multiplicative_conflict_witness :
    let σ : Fin 1 → (Fin 2 ↪o Fin 4) → ℝ :=
      fun _ a ↦ (2 : ℝ) ^ (a 0 : ℕ) + (2 : ℝ) ^ (a 1 : ℕ)
    (∃ a b : Fin 2 ↪o Fin 4,
      ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = 1 ∧
      |σ 0 a| < 2 * |σ 0 b| ∧ |σ 0 b| < 2 * |σ 0 a|) ∧
    (∀ a : Fin 2 ↪o Fin 4,
      (Finset.univ.filter fun b : Fin 2 ↪o Fin 4 ↦
        ((Finset.univ.map a.toEmbedding) ∩ (Finset.univ.map b.toEmbedding)).card = 2 - 1 ∧
          ∃ i : Fin 1, |σ i a| < 2 * |σ i b| ∧ |σ i b| < 2 * |σ i a|).card ≤ 6) := by
  intro σ
  let a02 := fin4Pair 0 2 (by decide)
  let a12 := fin4Pair 1 2 (by decide)
  refine ⟨⟨a02, a12, ?_, ?_, ?_⟩, fun a ↦ ?_⟩
  · have hm1 : Finset.univ.map a02.toEmbedding = ({0, 2} : Finset (Fin 4)) := by
      ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [a02, fin4Pair_zero, fin4Pair_one],
        fun hx ↦ hx.elim (fun h ↦ ⟨0, by simp [a02, fin4Pair_zero, h]⟩)
          (fun h ↦ ⟨1, by simp [a02, fin4Pair_one, h]⟩)⟩
    have hm2 : Finset.univ.map a12.toEmbedding = ({1, 2} : Finset (Fin 4)) := by
      ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [a12, fin4Pair_zero, fin4Pair_one],
        fun hx ↦ hx.elim (fun h ↦ ⟨0, by simp [a12, fin4Pair_zero, h]⟩)
          (fun h ↦ ⟨1, by simp [a12, fin4Pair_one, h]⟩)⟩
    rw [hm1, hm2]; decide
  · dsimp only [σ]; rw [fin4Pair_zero, fin4Pair_one, fin4Pair_zero, fin4Pair_one]; norm_num
  · dsimp only [σ]; rw [fin4Pair_zero, fin4Pair_one, fin4Pair_zero, fin4Pair_one]; norm_num
  · have htot : Fintype.card (Fin 2 ↪o Fin 4) = 6 := by
      rw [← Fintype.card_congr (finsetCardEquivOrderEmb (Fin 4) 2),
        card_powerset_subtype_eq_choose (Fin 4) 2, Fintype.card_fin]
      decide
    exact (Finset.card_le_univ _).trans_eq htot

end Benchmarks

end Papers.arxiv_2602_18316
