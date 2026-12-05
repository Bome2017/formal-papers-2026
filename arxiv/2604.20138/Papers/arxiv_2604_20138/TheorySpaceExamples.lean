module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ketan M. Patel, "Graph-theoretic
   determination of massless modes in latticized theory-space models", arXiv:2604.20138 (v2),
   https://arxiv.org/abs/2604.20138, DOI: https://doi.org/10.1007/JHEP10(2026)201. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20138.DulmageMendelsohnProfile
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# Latticized Theory-Space Examples (Section 6)

This module formalizes Section 6 (`\label{sec:ex}`, Figs. 2a–2f) and the ancillary Mathematica
decomposition check (`DM_decomposition.nb`) of Ketan M. Patel, *Graph-theoretic
determination of massless modes in latticized theory-space models* (`arXiv:2604.20138v2`), under
standard Lean axioms:

1. **Reusable balanced-bipartite and DM certificate tools**: `bipartiteFinGraph`, `matchOfInj`,
   `matchingNumber_eq_of_inj_and_cover`, `matchingNumber_eq_of_perfect_inj`,
   `dm_sets_eq_of_perfectMatching`, and `dm_sets_eq_of_certificate`.
2. **Minimal seesaw model** (`seesawGraph`, Fig. 2a): `n = 5`, `ν = 4`, generic/symbolic
   `masslessModeCount = 1`, `ℰ_L = ℰ_R = {0,1,2}`, `𝒪_L = 𝒪_R = {3,4}`, `𝒰 = ∅`.
3. **Clockwork model** (`clockworkGraph n`, Fig. 2b): for `n ≥ 1`, `ν = n - 1`, generic/symbolic
   and diagonal `masslessModeCount = 1`, `ℰ_L = {n - 1}`, `ℰ_R = univ`,
   `𝒪_L = univ.erase (n - 1)`, `𝒪_R = 𝒰 = ∅`, plus `n = 9`.
4. **Anderson chain** (`andersonGraph n`, Fig. 2c): `ν = n`, generic/symbolic/diagonal
   `masslessModeCount = 0`, `ℰ = 𝒪 = ∅`, `𝒰 = univ`, plus `n = 8`.
5. **Anderson chain with external legs** (`andersonExtGraph N Nf`, Fig. 2d and
   `DM_decomposition.nb`): for `N ≥ 1`, `Nf ≥ 1`, `2 * Nf - 1 ≤ N`, `ν = N + 1`,
   `masslessModeCount = Nf - 1`, exact DM sets (`Nf = 1` and `Nf ≥ 2`), plus `N = 5, Nf = 3`.
6. **Fractal model** (`fractalGraph`, Fig. 2e): `n = 15`, `ν = 15`, `masslessModeCount = 0`.
7. **Leptonic chain model** (`leptonicChainGraph`, Fig. 2f): `n = 12`, `ν = 12`,
   `masslessModeCount = 0`.

## Source correspondence

Corresponds to `matching_v2.tex`, Section 6 (`\label{sec:ex}`,
Figs. 2a–2f) and `DM_decomposition.nb`, under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2604_20138

open Finset Matrix SimpleGraph

section BipartiteCertificateTools

/-- Constructs a balanced bipartite `SimpleGraph (Fin n ⊕ Fin n)` from a Boolean biadjacency
matrix `adj : Fin n → Fin n → Bool`. -/
def bipartiteFinGraph {n : ℕ} (adj : Fin n → Fin n → Bool) :
    SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => adj i j = true
    | Sum.inr j, Sum.inl i => adj i j = true
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional characterization of `bipartiteFinGraph`. -/
theorem bipartiteFinGraph_def {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n ⊕ Fin n) :
    (bipartiteFinGraph adj).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inr j => adj i j = true
      | Sum.inr j, Sum.inl i => adj i j = true
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False :=
  Iff.rfl

/-- Left-to-right adjacency in `bipartiteFinGraph adj`. -/
@[simp]
theorem bipartiteFinGraph_adj_inl_inr {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) :
    (bipartiteFinGraph adj).Adj (Sum.inl i) (Sum.inr j) ↔ adj i j = true := Iff.rfl

/-- Right-to-left adjacency in `bipartiteFinGraph adj`. -/
@[simp]
theorem bipartiteFinGraph_adj_inr_inl {n : ℕ} (adj : Fin n → Fin n → Bool) (j i : Fin n) :
    (bipartiteFinGraph adj).Adj (Sum.inr j) (Sum.inl i) ↔ adj i j = true := Iff.rfl

/-- No left-to-left edges exist in `bipartiteFinGraph adj`. -/
@[simp]
theorem bipartiteFinGraph_not_adj_inl_inl {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) :
    ¬ (bipartiteFinGraph adj).Adj (Sum.inl i) (Sum.inl j) := id

/-- No right-to-right edges exist in `bipartiteFinGraph adj`. -/
@[simp]
theorem bipartiteFinGraph_not_adj_inr_inr {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) :
    ¬ (bipartiteFinGraph adj).Adj (Sum.inr i) (Sum.inr j) := id

/-- Every `bipartiteFinGraph adj` is a balanced bipartite graph on `Fin n ⊕ Fin n`. -/
theorem isBalancedBipartite_bipartiteFinGraph {n : ℕ} (adj : Fin n → Fin n → Bool) :
    IsBalancedBipartite (bipartiteFinGraph adj) :=
  isBalancedBipartite_iff.mpr ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

private lemma isVertexCover_of_isBalancedBipartite {ι : Type*}
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G) {C : Finset (ι ⊕ ι)}
    (h : ∀ i j : ι, G.Adj (Sum.inl i) (Sum.inr j) → Sum.inl i ∈ C ∨ Sum.inr j ∈ C) :
    G.IsVertexCover (C : Set (ι ⊕ ι)) := fun u v hadj ↦ by
  cases u with
  | inl i => cases v with
    | inl i' => exact False.elim ((isBalancedBipartite_iff.mp hG).1 i i' hadj)
    | inr j => exact h i j hadj
  | inr j => cases v with
    | inl i => exact (h i j hadj.symm).symm
    | inr j' => exact False.elim ((isBalancedBipartite_iff.mp hG).2 j j' hadj)

/-- Partial-involution matching on `Fin n ⊕ Fin n` induced by left and right index maps
`f, g : Fin k → Fin n`. Intended for injective `f` and `g`. -/
noncomputable def matchOfInj {n k : ℕ} (f g : Fin k → Fin n) :
    Fin n ⊕ Fin n → Option (Fin n ⊕ Fin n) := by
  classical
  exact fun v ↦ match v with
    | Sum.inl i => if h : ∃ t, f t = i then some (Sum.inr (g h.choose)) else none
    | Sum.inr j => if h : ∃ t, g t = j then some (Sum.inl (f h.choose)) else none

/-- Left evaluation of `matchOfInj` at `f t` when `f` is injective. -/
theorem matchOfInj_inl_eq_some {n k : ℕ} {f g : Fin k → Fin n}
    (hf : Function.Injective f) (t : Fin k) :
    matchOfInj f g (Sum.inl (f t)) = some (Sum.inr (g t)) := by
  classical simp only [matchOfInj]; split_ifs with h
  · rw [hf h.choose_spec]
  · exact (h ⟨t, rfl⟩).elim

/-- Right evaluation of `matchOfInj` at `g t` when `g` is injective. -/
theorem matchOfInj_inr_eq_some {n k : ℕ} {f g : Fin k → Fin n}
    (hg : Function.Injective g) (t : Fin k) :
    matchOfInj f g (Sum.inr (g t)) = some (Sum.inl (f t)) := by
  classical simp only [matchOfInj]; split_ifs with h
  · rw [hg h.choose_spec]
  · exact (h ⟨t, rfl⟩).elim

/-- Left exposed characterization for `matchOfInj`. -/
theorem matchOfInj_inl_eq_none_iff {n k : ℕ} (f g : Fin k → Fin n) (i : Fin n) :
    matchOfInj f g (Sum.inl i) = none ↔ ∀ t, f t ≠ i := by
  classical simp only [matchOfInj]; split_ifs with h <;> simp_all

/-- Right exposed characterization for `matchOfInj`. -/
theorem matchOfInj_inr_eq_none_iff {n k : ℕ} (f g : Fin k → Fin n) (j : Fin n) :
    matchOfInj f g (Sum.inr j) = none ↔ ∀ t, g t ≠ j := by
  classical simp only [matchOfInj]; split_ifs with h <;> simp_all

/-- `matchOfInj f g` is a valid matching on `Finset.univ` whenever `f, g` are injective and each
`(f t, g t)` is an edge of `G`. -/
theorem isMatchOn_matchOfInj {n k : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {f g : Fin k → Fin n} (hf : Function.Injective f) (hg : Function.Injective g)
    (hadj : ∀ t : Fin k, G.Adj (Sum.inl (f t)) (Sum.inr (g t))) :
    G.IsMatchOn Finset.univ (matchOfInj f g) := by
  classical
  rw [isMatchOn_def]
  refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · cases u <;> simp only [matchOfInj] at huv <;> split_ifs at huv with h <;> cases huv
    · exact ⟨Finset.mem_univ _, Finset.mem_univ _, by simpa [h.choose_spec] using hadj h.choose⟩
    · exact ⟨Finset.mem_univ _, Finset.mem_univ _,
        by simpa [h.choose_spec] using (hadj h.choose).symm⟩
  · cases u <;> simp only [matchOfInj] at huv <;> split_ifs at huv with h <;> cases huv
    · rw [matchOfInj_inr_eq_some hg h.choose, h.choose_spec]
    · rw [matchOfInj_inl_eq_some hf h.choose, h.choose_spec]

/-- `matchOfInj f g` covers `2 * k` vertices whenever `f` and `g` are injective. -/
theorem matchedOn_matchOfInj {n k : ℕ} (f g : Fin k → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    matchedOn Finset.univ (matchOfInj f g) = 2 * k := by
  let L_img : Finset (Fin n ⊕ Fin n) := Finset.univ.image (fun t : Fin k ↦ Sum.inl (f t))
  let R_img : Finset (Fin n ⊕ Fin n) := Finset.univ.image (fun t : Fin k ↦ Sum.inr (g t))
  have hfilt : (Finset.univ.filter fun v ↦ (matchOfInj f g v).isSome) = L_img ∪ R_img := by
    ext v; rw [Finset.mem_filter, Finset.mem_union]
    cases v
    · simp [L_img, R_img, Option.isSome_iff_ne_none, matchOfInj_inl_eq_none_iff]
    · simp [L_img, R_img, Option.isSome_iff_ne_none, matchOfInj_inr_eq_none_iff]
  have hdisj : Disjoint L_img R_img := Finset.disjoint_left.mpr fun _ hL hR ↦ by
    rcases Finset.mem_image.mp hL with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hR with ⟨_, _, h⟩; cases h
  rw [matchedOn_def, hfilt, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ hf (Sum.inl.inj h)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ hg (Sum.inr.inj h)),
    Finset.card_univ, Fintype.card_fin]; omega

/-- **Matching-and-cover certificate**: on a balanced bipartite graph `G` on `Fin n ⊕ Fin n`,
an injective edge matching `(f, g)` of size `k` together with a vertex cover `C` of size `k`
certifies `G.matchingNumber = k`. -/
theorem matchingNumber_eq_of_inj_and_cover {n k : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (_hG : IsBalancedBipartite G) {f g : Fin k → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hadj : ∀ t : Fin k, G.Adj (Sum.inl (f t)) (Sum.inr (g t)))
    {C : Finset (Fin n ⊕ Fin n)} (hcov : G.IsVertexCover (C : Set (Fin n ⊕ Fin n)))
    (hcard : C.card = k) : G.matchingNumber = k := by
  have hm := isMatchOn_matchOfInj hf hg hadj
  have hle_max : 2 * k ≤ G.maxMatchedOn Finset.univ := by
    rw [← matchedOn_matchOfInj f g hf hg]; exact matchedOn_le_maxMatchedOn hm
  rw [maxMatchedOn_univ_eq_two_mul_matchingNumber] at hle_max
  have hle_cov : (G.matchingNumber : ℕ∞) ≤ (k : ℕ∞) := calc
    (G.matchingNumber : ℕ∞) ≤ G.vertexCoverNum := G.matchingNumber_le_vertexCoverNum
    _ ≤ (C : Set (Fin n ⊕ Fin n)).encard := hcov.vertexCoverNum_le
    _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C
    _ = (k : ℕ∞) := by rw [hcard]
  have hle := Nat.cast_le.mp hle_cov; omega

/-- **Perfect-matching certificate**: on `Fin n ⊕ Fin n`, an injective edge matching `(f, g)` of
size `n` certifies `G.matchingNumber = n`. -/
theorem matchingNumber_eq_of_perfect_inj {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {f g : Fin n → Fin n} (hf : Function.Injective f) (hg : Function.Injective g)
    (hadj : ∀ t : Fin n, G.Adj (Sum.inl (f t)) (Sum.inr (g t))) :
    G.matchingNumber = n := by
  have hm := isMatchOn_matchOfInj hf hg hadj
  have hle_max : 2 * n ≤ G.maxMatchedOn Finset.univ := by
    rw [← matchedOn_matchOfInj f g hf hg]; exact matchedOn_le_maxMatchedOn hm
  rw [maxMatchedOn_univ_eq_two_mul_matchingNumber] at hle_max
  have hle_card := G.matchingNumber_le_card_div_two
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin] at hle_card; omega

/-- When a matching `m` on `V` has no exposed vertices (`∀ v, m v ≠ none`), every vertex is
unreachable: `dmEven m = ∅`, `dmOdd m = ∅`, and `dmUnreachable m = Finset.univ`. -/
theorem dm_sets_eq_of_perfectMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : V → Option V} (hm : ∀ v : V, m v ≠ none) :
    dmEven (G := G) m = ∅ ∧ dmOdd (G := G) m = ∅ ∧ dmUnreachable (G := G) m = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · ext v; simp only [mem_dmEven, isEvenReachable_iff, notMem_empty, iff_false]
    exact fun ⟨u, _, hmu, _⟩ ↦ hm u hmu
  · ext v; simp only [mem_dmOdd, isOddReachable_iff, notMem_empty, iff_false]
    exact fun ⟨u, _, hmu, _⟩ ↦ hm u hmu
  · ext v
    simp only [mem_dmUnreachable, isUnreachable_iff, isEvenReachable_iff, isOddReachable_iff,
      Finset.mem_univ, iff_true]
    exact ⟨fun ⟨u, _, hmu, _⟩ ↦ hm u hmu, fun ⟨u, _, hmu, _⟩ ↦ hm u hmu⟩

/-- Left/right DM projection corollary of `dm_sets_eq_of_perfectMatching` on `ι ⊕ ι`. -/
theorem dm_LR_sets_eq_of_perfectMatching {ι : Type*} [Fintype ι] {G : SimpleGraph (ι ⊕ ι)}
    {m : ι ⊕ ι → Option (ι ⊕ ι)} (hm : ∀ v : ι ⊕ ι, m v ≠ none) :
    dmEvenL (G := G) m = ∅ ∧ dmEvenR (G := G) m = ∅ ∧
      dmOddL (G := G) m = ∅ ∧ dmOddR (G := G) m = ∅ ∧
      dmUnreachableL (G := G) m = Finset.univ ∧ dmUnreachableR (G := G) m = Finset.univ := by
  have h := dm_sets_eq_of_perfectMatching (G := G) hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext x
  · simpa [mem_dmEvenL, mem_dmEven] using congrArg (Sum.inl x ∈ ·) h.1
  · simpa [mem_dmEvenR, mem_dmEven] using congrArg (Sum.inr x ∈ ·) h.1
  · simpa [mem_dmOddL, mem_dmOdd] using congrArg (Sum.inl x ∈ ·) h.2.1
  · simpa [mem_dmOddR, mem_dmOdd] using congrArg (Sum.inr x ∈ ·) h.2.1
  · simpa [mem_dmUnreachableL, mem_dmUnreachable] using congrArg (Sum.inl x ∈ ·) h.2.2
  · simpa [mem_dmUnreachableR, mem_dmUnreachable] using congrArg (Sum.inr x ∈ ·) h.2.2

/-- If `G.matchingNumber = Fintype.card ι` on `ι ⊕ ι`, then every maximum matching `m` has
empty `dmEven` and `dmOdd` and `dmUnreachable = Finset.univ`. -/
theorem dm_sets_eq_of_perfect_matchingNumber {ι : Type*} [Fintype ι] {G : SimpleGraph (ι ⊕ ι)}
    (hnu : G.matchingNumber = Fintype.card ι) {m : ι ⊕ ι → Option (ι ⊕ ι)}
    (_hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ) :
    (dmEven (G := G) m = ∅ ∧ dmOdd (G := G) m = ∅ ∧ dmUnreachable (G := G) m = Finset.univ) ∧
      (dmEvenL (G := G) m = ∅ ∧ dmEvenR (G := G) m = ∅ ∧
        dmOddL (G := G) m = ∅ ∧ dmOddR (G := G) m = ∅ ∧
        dmUnreachableL (G := G) m = Finset.univ ∧ dmUnreachableR (G := G) m = Finset.univ) := by
  classical
  have hfull : ∀ v : ι ⊕ ι, m v ≠ none := fun v hv ↦ by
    have hsub : (Finset.univ.filter fun x ↦ (m x).isSome) ⊆ Finset.univ.erase v := by
      intro x hx; rw [Finset.mem_erase]
      exact ⟨by rintro rfl; simp [hv] at hx, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [← matchedOn_def, hmax, maxMatchedOn_univ_eq_two_mul_matchingNumber, hnu,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_sum] at hcard
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr
      ⟨by cases v with | inl i => exact i | inr j => exact j⟩
    omega
  exact ⟨dm_sets_eq_of_perfectMatching hfull, dm_LR_sets_eq_of_perfectMatching hfull⟩

private lemma isEvenReachable_two_step {V : Type*} {G : SimpleGraph V} {m : V → Option V}
    {u₀ w v : V} (hmu₀ : m u₀ = none) (h₁ : G.Adj u₀ w) (h₂ : G.Adj w v)
    (hmw : m w = some v) (hne : u₀ ≠ v) : IsEvenReachable (G := G) m v := by
  have hm_ne : m u₀ ≠ some w := by simp [hmu₀]
  let p : G.Walk u₀ v := Walk.cons h₁ (Walk.cons h₂ Walk.nil)
  have hpath : p.IsPath :=
    Walk.IsPath.mk' (by simp [p, Walk.support_cons, hne, G.ne_of_adj h₁, G.ne_of_adj h₂])
  exact isEvenReachable_iff.mpr ⟨u₀, p, hmu₀, hpath, by simp [p, hm_ne, hmw], ⟨1, rfl⟩⟩

private lemma isEvenReachable_four_step {V : Type*} {G : SimpleGraph V} {m : V → Option V}
    {u₀ w₁ v₁ w₂ v₂ : V} (hmu₀ : m u₀ = none)
    (h₁ : G.Adj u₀ w₁) (h₂ : G.Adj w₁ v₁) (hm₁ : m w₁ = some v₁)
    (h₃ : G.Adj v₁ w₂) (h₄ : G.Adj w₂ v₂) (hm₂ : m w₂ = some v₂)
    (hmv₁ : m v₁ ≠ some w₂) (hnodup : [u₀, w₁, v₁, w₂, v₂].Nodup) :
    IsEvenReachable (G := G) m v₂ := by
  have hm_ne : m u₀ ≠ some w₁ := by simp [hmu₀]
  let p : G.Walk u₀ v₂ := Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ (Walk.cons h₄ Walk.nil)))
  have hpath : p.IsPath := Walk.IsPath.mk' (by simpa [p, Walk.support_cons] using hnodup)
  exact isEvenReachable_iff.mpr
    ⟨u₀, p, hmu₀, hpath, by simp [p, hm_ne, hm₁, hmv₁, hm₂], ⟨2, rfl⟩⟩

private lemma finset_eq_of_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C A' B' C' : Finset ι}
    (hd2 : Disjoint B C) (hd3 : Disjoint C A) (hcov : A ∪ B ∪ C = Finset.univ)
    (hd2' : Disjoint B' C') (hd3' : Disjoint C' A')
    (hcov' : A' ∪ B' ∪ C' = Finset.univ) (hA : A' = A) (hB : B' = B) : C' = C := by
  ext x
  have hx := hcov ▸ Finset.mem_univ x
  have hx' := hcov' ▸ Finset.mem_univ x
  simp only [Finset.mem_union] at hx hx'
  refine ⟨fun hxC' ↦ ?_, fun hxC ↦ ?_⟩
  · rcases hx with (hxA | hxB) | hxC
    · exact False.elim (Finset.disjoint_left.mp hd3' hxC' (hA ▸ hxA))
    · exact False.elim (Finset.disjoint_left.mp hd2' (hB ▸ hxB) hxC')
    · exact hxC
  · rcases hx' with (hxA' | hxB') | hxC'
    · exact False.elim (Finset.disjoint_left.mp hd3 hxC (hA ▸ hxA'))
    · exact False.elim (Finset.disjoint_left.mp hd2 (hB ▸ hxB') hxC)
    · exact hxC'

private lemma mem_dmOdd_of_match_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ)
    {u v : V} (hmuv : m u = some v) (hvE : v ∈ dmEven (G := G) m) :
    u ∈ dmOdd (G := G) m := by
  classical
  have hadj : G.Adj u v := ((isMatchOn_def G Finset.univ m).mp hm).1 _ _ hmuv |>.2.2
  obtain ⟨_, _, _, hunion, _⟩ := dm_partition_disjoint_and_indep hG hm hmax
  have hu := hunion ▸ Finset.mem_univ u
  simp only [Finset.mem_union] at hu
  rcases hu with (huE | huO) | huU
  · exact False.elim (dm_no_edge_even_even_or_unreachable hG hm hmax hvE (Or.inl huE) hadj.symm)
  · exact huO
  · exact False.elim (dm_no_edge_even_even_or_unreachable hG hm hmax hvE (Or.inr huU) hadj.symm)

private lemma altWalk_cert_mem {ι : Type*} {G : SimpleGraph (ι ⊕ ι)}
    (hG : IsBalancedBipartite G) {m : ι ⊕ ι → Option (ι ⊕ ι)} {EL OL ER OR_ : Finset ι}
    (hE_adj : (∀ i ∈ EL, ∀ j, G.Adj (Sum.inl i) (Sum.inr j) → j ∈ OR_) ∧
      (∀ j ∈ ER, ∀ i, G.Adj (Sum.inl i) (Sum.inr j) → i ∈ OL))
    (hO_match : (∀ i ∈ OL, ∃ j ∈ ER, m (Sum.inl i) = some (Sum.inr j)) ∧
      (∀ j ∈ OR_, ∃ i ∈ EL, m (Sum.inr j) = some (Sum.inl i))) :
    let inE : ι ⊕ ι → Prop := fun x ↦ match x with | Sum.inl i => i ∈ EL | Sum.inr j => j ∈ ER
    let inO : ι ⊕ ι → Prop := fun x ↦ match x with | Sum.inl i => i ∈ OL | Sum.inr j => j ∈ OR_
    ∀ (k : ℕ) {u v : ι ⊕ ι} (p : G.Walk u v), p.length = k → inE u → IsAltWalk m false p →
      (Even p.length → inE v) ∧ (Odd p.length → inO v) := by
  intro inE inO k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v p hlen huE halt
    cases p with
    | nil => exact ⟨fun _ ↦ huE, fun hodd ↦ False.elim (by simp at hodd)⟩
    | @cons u w v hadj₁ rest =>
      have hwO : inO w := by
        cases u <;> cases w
        · exact False.elim ((isBalancedBipartite_iff.mp hG).1 _ _ hadj₁)
        · exact hE_adj.1 _ huE _ hadj₁
        · exact hE_adj.2 _ huE _ hadj₁.symm
        · exact False.elim ((isBalancedBipartite_iff.mp hG).2 _ _ hadj₁)
      cases rest with
      | nil =>
        refine ⟨fun hev ↦ False.elim ?_, fun _ ↦ hwO⟩
        simp only [Walk.length_cons, Walk.length_nil, zero_add] at hev; obtain ⟨t, ht⟩ := hev; omega
      | @cons w y v hadj₂ rest₂ =>
        have halt' : m u ≠ some w ∧ m w = some y ∧ IsAltWalk m false rest₂ := by simpa using halt
        have hyE : inE y := by
          cases w
          · obtain ⟨j, hjER, hmij⟩ := hO_match.1 _ hwO
            rw [halt'.2.1] at hmij; cases hmij; exact hjER
          · obtain ⟨i, hiEL, hmji⟩ := hO_match.2 _ hwO
            rw [halt'.2.1] at hmji; cases hmji; exact hiEL
        have hlen₂ : rest₂.length < k := by simp only [Walk.length_cons] at hlen; omega
        obtain ⟨ihE, ihO⟩ := ih rest₂.length hlen₂ rest₂ rfl hyE halt'.2.2
        refine ⟨fun hev ↦ ihE ?_, fun hodd ↦ ihO ?_⟩
        · simp only [Walk.length_cons] at hev; obtain ⟨t, ht⟩ := hev; exact ⟨t - 1, by omega⟩
        · simp only [Walk.length_cons] at hodd; obtain ⟨t, ht⟩ := hodd; exact ⟨t - 1, by omega⟩

/-- **Dulmage–Mendelsohn certificate theorem**: given pairwise disjoint partitions
`(EL, OL, UL)` and `(ER, OR_, UR)` of `Finset.univ` on a balanced bipartite graph `G`, if a
maximum matching `m` satisfies:
1. exposed vertices lie in `EL` (left) and `ER` (right),
2. every edge incident to `EL` lands in `OR_`, and every edge incident to `ER` lands in `OL`,
3. every `i ∈ OL` matches into `ER`, and every `j ∈ OR_` matches into `EL`, and
4. `EL ⊆ dmEvenL m` and `ER ⊆ dmEvenR m`,
then the DM sets equal `(EL, ER, OL, OR_, UL, UR)` for `m` and for every maximum matching `m'`. -/
theorem dm_sets_eq_of_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G)
    {m : ι ⊕ ι → Option (ι ⊕ ι)} (hm : G.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = G.maxMatchedOn Finset.univ)
    {EL OL UL ER OR_ UR : Finset ι}
    (_hdisjL₁ : Disjoint EL OL) (hdisjL₂ : Disjoint OL UL) (hdisjL₃ : Disjoint UL EL)
    (hcovL : EL ∪ OL ∪ UL = Finset.univ)
    (_hdisjR₁ : Disjoint ER OR_) (hdisjR₂ : Disjoint OR_ UR) (hdisjR₃ : Disjoint UR ER)
    (hcovR : ER ∪ OR_ ∪ UR = Finset.univ)
    (hExpL : ∀ i, m (Sum.inl i) = none → i ∈ EL)
    (hExpR : ∀ j, m (Sum.inr j) = none → j ∈ ER)
    (hAdjL : ∀ i ∈ EL, ∀ j, G.Adj (Sum.inl i) (Sum.inr j) → j ∈ OR_)
    (hAdjR : ∀ j ∈ ER, ∀ i, G.Adj (Sum.inl i) (Sum.inr j) → i ∈ OL)
    (hMatchL : ∀ i ∈ OL, ∃ j ∈ ER, m (Sum.inl i) = some (Sum.inr j))
    (hMatchR : ∀ j ∈ OR_, ∃ i ∈ EL, m (Sum.inr j) = some (Sum.inl i))
    (hSubEL : EL ⊆ dmEvenL (G := G) m) (hSubER : ER ⊆ dmEvenR (G := G) m) :
    (dmEvenL (G := G) m = EL ∧ dmEvenR (G := G) m = ER ∧
      dmOddL (G := G) m = OL ∧ dmOddR (G := G) m = OR_ ∧
      dmUnreachableL (G := G) m = UL ∧ dmUnreachableR (G := G) m = UR) ∧
      ∀ {m' : ι ⊕ ι → Option (ι ⊕ ι)}, G.IsMatchOn Finset.univ m' →
        matchedOn Finset.univ m' = G.maxMatchedOn Finset.univ →
        dmEvenL (G := G) m' = EL ∧ dmEvenR (G := G) m' = ER ∧
          dmOddL (G := G) m' = OL ∧ dmOddR (G := G) m' = OR_ ∧
          dmUnreachableL (G := G) m' = UL ∧ dmUnreachableR (G := G) m' = UR := by
  obtain ⟨_, hOU, hUE, hunion, hindep⟩ := dm_partition_disjoint_and_indep hG.isBipartite hm hmax
  have hcert := altWalk_cert_mem hG ⟨hAdjL, hAdjR⟩ ⟨hMatchL, hMatchR⟩
  have hExp : ∀ u : ι ⊕ ι, m u = none →
      (match u with | Sum.inl i => i ∈ EL | Sum.inr j => j ∈ ER) := fun u hu ↦ by
    cases u with | inl i => exact hExpL i hu | inr j => exact hExpR j hu
  have hEL_eq : dmEvenL (G := G) m = EL :=
    Finset.Subset.antisymm (fun i hi ↦ by
      rw [mem_dmEvenL, isEvenReachable_iff] at hi; obtain ⟨u, p, hmu, _, halt, hev⟩ := hi
      exact (hcert p.length p rfl (hExp u hmu) halt).1 hev) hSubEL
  have hER_eq : dmEvenR (G := G) m = ER :=
    Finset.Subset.antisymm (fun j hj ↦ by
      rw [mem_dmEvenR, isEvenReachable_iff] at hj; obtain ⟨u, p, hmu, _, halt, hev⟩ := hj
      exact (hcert p.length p rfl (hExp u hmu) halt).1 hev) hSubER
  have hOL_eq : dmOddL (G := G) m = OL := Finset.Subset.antisymm (fun i hi ↦ by
      rw [mem_dmOddL, isOddReachable_iff] at hi; obtain ⟨u, p, hmu, _, halt, hod⟩ := hi
      exact (hcert p.length p rfl (hExp u hmu) halt).2 hod) (fun i hi ↦ by
      obtain ⟨j, hjER, hmij⟩ := hMatchL i hi
      exact mem_dmOddL.mpr (mem_dmOdd.mp (mem_dmOdd_of_match_even hG.isBipartite hm hmax hmij
        (mem_dmEven.mpr (mem_dmEvenR.mp (hSubER hjER))))))
  have hOR_eq : dmOddR (G := G) m = OR_ := Finset.Subset.antisymm (fun j hj ↦ by
      rw [mem_dmOddR, isOddReachable_iff] at hj; obtain ⟨u, p, hmu, _, halt, hod⟩ := hj
      exact (hcert p.length p rfl (hExp u hmu) halt).2 hod) (fun j hj ↦ by
      obtain ⟨i, hiEL, hmji⟩ := hMatchR j hj
      exact mem_dmOddR.mpr (mem_dmOdd.mp (mem_dmOdd_of_match_even hG.isBipartite hm hmax hmji
        (mem_dmEven.mpr (mem_dmEvenL.mp (hSubEL hiEL))))))
  have hU_side : ∀ (v : ι → ι ⊕ ι) (Ev Od Un Ev' Od' Un' : Finset ι),
      Disjoint Od' Un' → Disjoint Un' Ev' → Ev' ∪ Od' ∪ Un' = Finset.univ →
      (∀ x, x ∈ Ev ↔ v x ∈ dmEven (G := G) m) → (∀ x, x ∈ Od ↔ v x ∈ dmOdd (G := G) m) →
      (∀ x, x ∈ Un ↔ v x ∈ dmUnreachable (G := G) m) → Ev = Ev' → Od = Od' → Un = Un' :=
    fun v _ _ _ _ _ _ hd2 hd3 hcov hE hO hU hEv hOd ↦ finset_eq_of_partition hd2 hd3 hcov
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          Finset.disjoint_left.mp hOU ((hO _).mp h1) ((hU _).mp h2))
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          Finset.disjoint_left.mp hUE ((hU _).mp h1) ((hE _).mp h2))
        (by ext x; have hx := hunion ▸ Finset.mem_univ (v x)
            simpa [Finset.mem_union, hE, hO, hU] using hx)
        hEv hOd
  have hUL_eq := hU_side Sum.inl (dmEvenL (G := G) m) (dmOddL (G := G) m)
    (dmUnreachableL (G := G) m) EL OL UL hdisjL₂ hdisjL₃ hcovL
    (fun _ ↦ by simp [mem_dmEvenL, mem_dmEven]) (fun _ ↦ by simp [mem_dmOddL, mem_dmOdd])
    (fun _ ↦ by simp [mem_dmUnreachableL, mem_dmUnreachable]) hEL_eq hOL_eq
  have hUR_eq := hU_side Sum.inr (dmEvenR (G := G) m) (dmOddR (G := G) m)
    (dmUnreachableR (G := G) m) ER OR_ UR hdisjR₂ hdisjR₃ hcovR
    (fun _ ↦ by simp [mem_dmEvenR, mem_dmEven]) (fun _ ↦ by simp [mem_dmOddR, mem_dmOdd])
    (fun _ ↦ by simp [mem_dmUnreachableR, mem_dmUnreachable]) hER_eq hOR_eq
  refine ⟨⟨hEL_eq, hER_eq, hOL_eq, hOR_eq, hUL_eq, hUR_eq⟩, fun {m'} hm' hmax' ↦ ?_⟩
  obtain ⟨hE_eq, hO_eq, hU_eq⟩ := hindep hm' hmax'
  have htr : ∀ (f : (ι ⊕ ι → Option (ι ⊕ ι)) → Finset ι)
      (S : (ι ⊕ ι → Option (ι ⊕ ι)) → Finset (ι ⊕ ι)) (v : ι → ι ⊕ ι),
      (∀ m0 x, x ∈ f m0 ↔ v x ∈ S m0) → S m' = S m → f m' = f m :=
    fun f S _ hiff hS ↦ by ext x; rw [hiff, hS, ← hiff]
  exact ⟨(htr _ _ Sum.inl (fun _ _ ↦ by simp [mem_dmEvenL, mem_dmEven]) hE_eq).trans hEL_eq,
    (htr _ _ Sum.inr (fun _ _ ↦ by simp [mem_dmEvenR, mem_dmEven]) hE_eq).trans hER_eq,
    (htr _ _ Sum.inl (fun _ _ ↦ by simp [mem_dmOddL, mem_dmOdd]) hO_eq).trans hOL_eq,
    (htr _ _ Sum.inr (fun _ _ ↦ by simp [mem_dmOddR, mem_dmOdd]) hO_eq).trans hOR_eq,
    (htr _ _ Sum.inl
      (fun _ _ ↦ by simp [mem_dmUnreachableL, mem_dmUnreachable]) hU_eq).trans hUL_eq,
    (htr _ _ Sum.inr
      (fun _ _ ↦ by simp [mem_dmUnreachableR, mem_dmUnreachable]) hU_eq).trans hUR_eq⟩

end BipartiteCertificateTools

section MinimalSeesaw

/-- **Minimal seesaw graph** (Fig. 2a, `\label{fig:seesaw}`): `n = 5` balanced bipartite graph
with three light modes `{0, 1, 2}` and two heavy right-handed neutrino pairs `{3, 4}`. -/
def seesawGraph : SimpleGraph (Fin 5 ⊕ Fin 5) :=
  bipartiteFinGraph fun i j ↦ decide ((i.val < 3 ∧ 3 ≤ j.val) ∨ 3 ≤ i.val)

/-- Left-to-right adjacency characterization of `seesawGraph`. -/
@[simp]
theorem seesawGraph_adj_inl_inr (i j : Fin 5) :
    seesawGraph.Adj (Sum.inl i) (Sum.inr j) ↔ (i.val < 3 ∧ 3 ≤ j.val) ∨ 3 ≤ i.val := by
  simp [seesawGraph]

/-- Right-to-left adjacency characterization of `seesawGraph`. -/
@[simp]
theorem seesawGraph_adj_inr_inl (j i : Fin 5) :
    seesawGraph.Adj (Sum.inr j) (Sum.inl i) ↔ (i.val < 3 ∧ 3 ≤ j.val) ∨ 3 ≤ i.val := by
  simp [seesawGraph]

/-- `seesawGraph` is balanced bipartite on `Fin 5 ⊕ Fin 5`. -/
theorem isBalancedBipartite_seesawGraph : IsBalancedBipartite seesawGraph :=
  isBalancedBipartite_bipartiteFinGraph _

private def seesawMatchL : Fin 4 → Fin 5 := ![0, 2, 3, 4]
private def seesawMatchR : Fin 4 → Fin 5 := ![3, 4, 1, 0]

/-- The minimal seesaw graph has matching number `ν(G) = 4`. -/
theorem matchingNumber_seesawGraph : seesawGraph.matchingNumber = 4 := by
  refine matchingNumber_eq_of_inj_and_cover isBalancedBipartite_seesawGraph
    (f := seesawMatchL) (g := seesawMatchR) (by decide) (by decide)
    (fun t ↦ by fin_cases t <;> simp [seesawMatchL, seesawMatchR])
    (C := {Sum.inl 3, Sum.inl 4, Sum.inr 3, Sum.inr 4})
    (isVertexCover_of_isBalancedBipartite isBalancedBipartite_seesawGraph fun i j hadj ↦ by
      rw [seesawGraph_adj_inl_inr] at hadj; revert i j hadj; decide)
    (by decide)

/-- Generic coupling matrices supported on `seesawGraph` have `rank = 4` and
`masslessModeCount = 1`. -/
theorem seesaw_generic_masslessModeCount (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin 5 × Fin 5) K, P ≠ 0 ∧
      (∀ μ : Fin 5 → Fin 5 → K,
        MvPolynomial.eval (fun p : Fin 5 × Fin 5 ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix seesawGraph μ).rank = 4 ∧
          masslessModeCount (weightedBiadjMatrix seesawGraph μ) = 1) ∧
      (Infinite K → ∃ μ : Fin 5 → Fin 5 → K,
        MvPolynomial.eval (fun p : Fin 5 × Fin 5 ↦ μ p.1 p.2) P ≠ 0) := by
  simpa [matchingNumber_seesawGraph] using
    exists_generic_couplings_masslessModeCount_eq K isBalancedBipartite_seesawGraph

/-- Symbolically over `FractionRing (MvPolynomial (Fin 5 × Fin 5) K)`, `seesawGraph` has
`rank = 4` and `masslessModeCount = 1`. -/
theorem seesaw_symbolic_masslessModeCount (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial (Fin 5 × Fin 5) K)
    let A_sym := weightedBiadjMatrix seesawGraph
      (fun i j ↦ (algebraMap (MvPolynomial (Fin 5 × Fin 5) K) F) (MvPolynomial.X (i, j)))
    A_sym.rank = 4 ∧ masslessModeCount A_sym = 1 := by
  simpa [matchingNumber_seesawGraph] using
    symbolic_masslessModeCount_eq K isBalancedBipartite_seesawGraph

/-- Exact Dulmage–Mendelsohn decomposition of `seesawGraph` for every maximum matching `m`. -/
theorem seesaw_dm_sets {m : Fin 5 ⊕ Fin 5 → Option (Fin 5 ⊕ Fin 5)}
    (hm : seesawGraph.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = seesawGraph.maxMatchedOn Finset.univ) :
    dmEvenL (G := seesawGraph) m = {0, 1, 2} ∧ dmEvenR (G := seesawGraph) m = {0, 1, 2} ∧
      dmOddL (G := seesawGraph) m = {3, 4} ∧ dmOddR (G := seesawGraph) m = {3, 4} ∧
      dmUnreachableL (G := seesawGraph) m = ∅ ∧ dmUnreachableR (G := seesawGraph) m = ∅ := by
  let m0 := matchOfInj seesawMatchL seesawMatchR
  have hf : Function.Injective seesawMatchL := by decide
  have hg : Function.Injective seesawMatchR := by decide
  have hm0 : seesawGraph.IsMatchOn Finset.univ m0 :=
    isMatchOn_matchOfInj hf hg (fun t ↦ by fin_cases t <;> simp [seesawMatchL, seesawMatchR])
  have hmax0 : matchedOn Finset.univ m0 = seesawGraph.maxMatchedOn Finset.univ := by
    rw [matchedOn_matchOfInj _ _ hf hg, maxMatchedOn_univ_eq_two_mul_matchingNumber,
      matchingNumber_seesawGraph]
  have hm0_1 : m0 (Sum.inl 1) = none := by rw [matchOfInj_inl_eq_none_iff]; decide
  have hm0_r2 : m0 (Sum.inr 2) = none := by rw [matchOfInj_inr_eq_none_iff]; decide
  exact (dm_sets_eq_of_certificate isBalancedBipartite_seesawGraph hm0 hmax0
    (EL := {0, 1, 2}) (OL := {3, 4}) (UL := ∅) (ER := {0, 1, 2}) (OR_ := {3, 4}) (UR := ∅)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i hi ↦ by rw [matchOfInj_inl_eq_none_iff] at hi; revert i hi; decide)
    (fun j hj ↦ by rw [matchOfInj_inr_eq_none_iff] at hj; revert j hj; decide)
    (fun i hi j hadj ↦ by rw [seesawGraph_adj_inl_inr] at hadj; revert i j hi hadj; decide)
    (fun j hj i hadj ↦ by rw [seesawGraph_adj_inl_inr] at hadj; revert i j hj hadj; decide)
    (fun i hi ↦ by
      fin_cases i <;> simp at hi
      · exact ⟨1, by decide, matchOfInj_inl_eq_some hf 2⟩
      · exact ⟨0, by decide, matchOfInj_inl_eq_some hf 3⟩)
    (fun j hj ↦ by
      fin_cases j <;> simp at hj
      · exact ⟨0, by decide, matchOfInj_inr_eq_some hg 0⟩
      · exact ⟨2, by decide, matchOfInj_inr_eq_some hg 1⟩)
    (fun i hi ↦ by
      rw [mem_dmEvenL]; fin_cases i <;> simp at hi
      · exact isEvenReachable_two_step hm0_1 (by simp [seesawMatchR]) (by simp [seesawMatchR])
          (matchOfInj_inr_eq_some hg 0) (by decide)
      · exact isEvenReachable_of_none hm0_1
      · exact isEvenReachable_two_step hm0_1 (by simp [seesawMatchR]) (by simp [seesawMatchR])
          (matchOfInj_inr_eq_some hg 1) (by decide))
    (fun j hj ↦ by
      rw [mem_dmEvenR]; fin_cases j <;> simp at hj
      · exact isEvenReachable_two_step hm0_r2 (by simp [seesawMatchL]) (by simp [seesawMatchL])
          (matchOfInj_inl_eq_some hf 3) (by decide)
      · exact isEvenReachable_two_step hm0_r2 (by simp [seesawMatchL]) (by simp [seesawMatchL])
          (matchOfInj_inl_eq_some hf 2) (by decide)
      · exact isEvenReachable_of_none hm0_r2)).2 hm hmax

/-- Generic zero-mode localization for `seesawGraph`: right and left zero-modes are supported in
`{0, 1, 2}`. -/
theorem seesaw_generic_localization (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin 5 × Fin 5) K, P ≠ 0 ∧
      (∀ μ : Fin 5 → Fin 5 → K,
        MvPolynomial.eval (fun p : Fin 5 × Fin 5 ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix seesawGraph μ).rank = 4 ∧
          masslessModeCount (weightedBiadjMatrix seesawGraph μ) = 1 ∧
          (∀ r ∈ masslessModeSpace (weightedBiadjMatrix seesawGraph μ),
            ∀ j : Fin 5, r j ≠ 0 → j ∈ ({0, 1, 2} : Finset (Fin 5))) ∧
          (∀ l ∈ leftMasslessModeSpace (weightedBiadjMatrix seesawGraph μ),
            ∀ i : Fin 5, l i ≠ 0 → i ∈ ({0, 1, 2} : Finset (Fin 5)))) ∧
      (Infinite K → ∃ μ : Fin 5 → Fin 5 → K,
        MvPolynomial.eval (fun p : Fin 5 × Fin 5 ↦ μ p.1 p.2) P ≠ 0) := by
  obtain ⟨m, hm, hmax, P, hP_ne, hP_eval, hP_inf⟩ :=
    exists_generic_couplings_masslessMode_support K isBalancedBipartite_seesawGraph
  obtain ⟨hEL, hER, _⟩ := seesaw_dm_sets hm hmax
  refine ⟨P, hP_ne, fun μ hμ ↦ ?_, hP_inf⟩
  obtain ⟨hrk, hcnt, hR, hL⟩ := hP_eval μ hμ
  rw [matchingNumber_seesawGraph] at hrk hcnt; rw [hER] at hR; rw [hEL] at hL
  exact ⟨hrk, hcnt, hR, hL⟩

/-- Symbolic zero-mode localization for `seesawGraph`: every right and left zero-mode is
supported in `{0, 1, 2}`. -/
theorem seesaw_symbolic_localization (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial (Fin 5 × Fin 5) K)
    let A_sym := weightedBiadjMatrix seesawGraph
      (fun i j ↦ (algebraMap (MvPolynomial (Fin 5 × Fin 5) K) F) (MvPolynomial.X (i, j)))
    (∀ r ∈ masslessModeSpace A_sym, ∀ j : Fin 5, r j ≠ 0 → j ∈ ({0, 1, 2} : Finset (Fin 5))) ∧
      (∀ l ∈ leftMasslessModeSpace A_sym,
        ∀ i : Fin 5, l i ≠ 0 → i ∈ ({0, 1, 2} : Finset (Fin 5))) := by
  intro F A_sym
  obtain ⟨m, hm, hmax, hR, hL⟩ :=
    symbolic_masslessMode_support K isBalancedBipartite_seesawGraph
  obtain ⟨hEL, hER, _⟩ := seesaw_dm_sets hm hmax
  rw [hER] at hR; rw [hEL] at hL; exact ⟨hR, hL⟩

end MinimalSeesaw

section ClockworkModel

/-- **Clockwork graph** on `Fin n ⊕ Fin n` (Fig. 2b, `\label{fig:clockwork}`): each left vertex
`i < n - 1` connects to right vertices `i` and `i + 1`, while `n - 1` is isolated. -/
def clockworkGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  bipartiteFinGraph fun i j ↦ decide (i.val + 1 < n ∧ (j.val = i.val ∨ j.val = i.val + 1))

/-- Left-to-right adjacency characterization of `clockworkGraph n`. -/
@[simp]
theorem clockworkGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (clockworkGraph n).Adj (Sum.inl i) (Sum.inr j) ↔
      i.val + 1 < n ∧ (j.val = i.val ∨ j.val = i.val + 1) := by
  simp [clockworkGraph]

/-- `clockworkGraph n` is balanced bipartite on `Fin n ⊕ Fin n`. -/
theorem isBalancedBipartite_clockworkGraph (n : ℕ) : IsBalancedBipartite (clockworkGraph n) :=
  isBalancedBipartite_bipartiteFinGraph _

private def clockworkMatchL (n : ℕ) : Fin (n - 1) → Fin n := fun t ↦ ⟨t.val, by omega⟩

private def clockworkMatchR (n : ℕ) (j : Fin n) : Fin (n - 1) → Fin n :=
  fun t ↦ if h : t.val < j.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩

private lemma clockworkMatchR_val (n : ℕ) (j : Fin n) (t : Fin (n - 1)) :
    (clockworkMatchR n j t).val = if t.val < j.val then t.val else t.val + 1 := by
  by_cases h : t.val < j.val <;> simp [clockworkMatchR, h]

private lemma clockworkMatchL_inj (n : ℕ) : Function.Injective (clockworkMatchL n) :=
  fun _ _ h ↦ Fin.ext (by simpa [clockworkMatchL] using congrArg Fin.val h)

private lemma clockworkMatchR_inj (n : ℕ) (j : Fin n) :
    Function.Injective (clockworkMatchR n j) := fun t₁ t₂ h ↦ by
  have hv := congrArg Fin.val h
  simp only [clockworkMatchR_val] at hv; ext; split_ifs at hv <;> omega

private lemma clockworkMatch_adj (n : ℕ) (j : Fin n) (t : Fin (n - 1)) :
    (clockworkGraph n).Adj (Sum.inl (clockworkMatchL n t)) (Sum.inr (clockworkMatchR n j t)) := by
  rw [clockworkGraph_adj_inl_inr]
  refine ⟨by dsimp [clockworkMatchL]; omega, ?_⟩
  simp only [clockworkMatchL, clockworkMatchR_val, Fin.val_mk]; split_ifs <;> simp

private lemma clockworkMatchR_ne_target (n : ℕ) (j : Fin n) (t : Fin (n - 1)) :
    clockworkMatchR n j t ≠ j := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [clockworkMatchR_val] at hv; split_ifs at hv <;> omega

/-- For every `n ≥ 1`, `clockworkGraph n` has matching number `n - 1`. At `n ≥ 2` with `j = 1`,
`clockworkMatchR` recovers `(t, if t = 0 then 0 else t + 1)` as in Fig. 2b (`n = 9`). -/
theorem matchingNumber_clockworkGraph {n : ℕ} (hn : 1 ≤ n) :
    (clockworkGraph n).matchingNumber = n - 1 := by
  let j0 : Fin n := if h : 1 < n then ⟨1, h⟩ else ⟨0, hn⟩
  let C : Finset (Fin n ⊕ Fin n) :=
    Finset.univ.image (fun t : Fin (n - 1) ↦ Sum.inl (clockworkMatchL n t))
  refine matchingNumber_eq_of_inj_and_cover (isBalancedBipartite_clockworkGraph n)
    (clockworkMatchL_inj n) (clockworkMatchR_inj n j0) (clockworkMatch_adj n j0)
    (C := C) (isVertexCover_of_isBalancedBipartite (isBalancedBipartite_clockworkGraph n)
      fun i j hadj ↦ by
        rw [clockworkGraph_adj_inl_inr] at hadj
        exact Or.inl (Finset.mem_image.mpr
          ⟨⟨i.val, by omega⟩, Finset.mem_univ _, congrArg Sum.inl (Fin.ext rfl)⟩))
    (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ clockworkMatchL_inj n (Sum.inl.inj h)),
          Finset.card_univ, Fintype.card_fin])

/-- Generic coupling matrices supported on `clockworkGraph n` (`n ≥ 1`) have `rank = n - 1` and
`masslessModeCount = 1`. -/
theorem clockwork_generic_masslessModeCount {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin n × Fin n) K, P ≠ 0 ∧
      (∀ μ : Fin n → Fin n → K,
        MvPolynomial.eval (fun p : Fin n × Fin n ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix (clockworkGraph n) μ).rank = n - 1 ∧
          masslessModeCount (weightedBiadjMatrix (clockworkGraph n) μ) = 1) ∧
      (Infinite K → ∃ μ : Fin n → Fin n → K,
        MvPolynomial.eval (fun p : Fin n × Fin n ↦ μ p.1 p.2) P ≠ 0) := by
  simpa [matchingNumber_clockworkGraph hn, show n - (n - 1) = 1 by omega] using
    exists_generic_couplings_masslessModeCount_eq K (isBalancedBipartite_clockworkGraph n)

/-- Symbolically over `FractionRing (MvPolynomial (Fin n × Fin n) K)`, `clockworkGraph n`
(`n ≥ 1`) has `rank = n - 1` and `masslessModeCount = 1`. -/
theorem clockwork_symbolic_masslessModeCount {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial (Fin n × Fin n) K)
    let A_sym := weightedBiadjMatrix (clockworkGraph n)
      (fun i j ↦ (algebraMap (MvPolynomial (Fin n × Fin n) K) F) (MvPolynomial.X (i, j)))
    A_sym.rank = n - 1 ∧ masslessModeCount A_sym = 1 := by
  simpa [matchingNumber_clockworkGraph hn, show n - (n - 1) = 1 by omega] using
    symbolic_masslessModeCount_eq K (isBalancedBipartite_clockworkGraph n)

/-- Deterministic clockwork massless-mode count: whenever diagonal couplings `μ i i` are nonzero
for `i < n - 1`, the `(n - 1) × (n - 1)` minor is upper triangular with nonzero diagonal. -/
theorem clockwork_diagonal_masslessModeCount {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K]
    (μ : Fin n → Fin n → K)
    (hdiag : ∀ t : Fin (n - 1), μ ⟨t.val, by omega⟩ ⟨t.val, by omega⟩ ≠ 0) :
    (weightedBiadjMatrix (clockworkGraph n) μ).rank = n - 1 ∧
      masslessModeCount (weightedBiadjMatrix (clockworkGraph n) μ) = 1 := by
  classical
  let f : Fin (n - 1) → Fin n := clockworkMatchL n
  let A := weightedBiadjMatrix (clockworkGraph n) μ
  let M : Matrix (Fin (n - 1)) (Fin (n - 1)) K := A.submatrix f f
  have htri : M.IsUpperTriangular := fun a b hab ↦ by
    simp only [M, A, Matrix.submatrix_apply, weightedBiadjMatrix_apply]
    have hnot : ¬ (clockworkGraph n).Adj (Sum.inl (f a)) (Sum.inr (f b)) := by
      rw [clockworkGraph_adj_inl_inr]; intro h; have hlt : b.val < a.val := hab
      dsimp only [f, clockworkMatchL] at h; omega
    simp [hnot]
  have hdet_ne : M.det ≠ 0 := htri.det_ne_zero_iff.mpr fun t ↦ by
    have hadj : (clockworkGraph n).Adj (Sum.inl (f t)) (Sum.inr (f t)) := by
      rw [clockworkGraph_adj_inl_inr]; exact ⟨by simp [f, clockworkMatchL]; omega, Or.inl rfl⟩
    simp only [M, A, Matrix.diag_apply, Matrix.submatrix_apply, weightedBiadjMatrix_apply,
      hadj, ↓reduceIte]
    exact hdiag t
  have hle : A.rank ≤ n - 1 := by
    rw [← matchingNumber_clockworkGraph hn]
    exact rank_le_matchingNumber (isBalancedBipartite_clockworkGraph n)
      (weightedBiadjMatrix_isSupportedOnBipartite _ _)
  have hsub_rk : M.rank = n - 1 := by simpa using Matrix.rank_of_det_ne_zero hdet_ne
  have hrk : A.rank = n - 1 := le_antisymm hle (hsub_rk ▸ Matrix.rank_submatrix_le A f f)
  exact ⟨hrk, by rw [masslessModeCount_eq_card_sub_rank, Fintype.card_fin, hrk]; omega⟩

/-- Exact Dulmage–Mendelsohn decomposition of `clockworkGraph n` (`n ≥ 1`) for every maximum
matching `m`. -/
theorem clockwork_dm_sets {n : ℕ} (hn : 1 ≤ n)
    {m : Fin n ⊕ Fin n → Option (Fin n ⊕ Fin n)}
    (hm : (clockworkGraph n).IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = (clockworkGraph n).maxMatchedOn Finset.univ) :
    let lastL : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    dmEvenL (G := clockworkGraph n) m = {lastL} ∧
      dmEvenR (G := clockworkGraph n) m = Finset.univ ∧
      dmOddL (G := clockworkGraph n) m = Finset.univ.erase lastL ∧
      dmOddR (G := clockworkGraph n) m = ∅ ∧
      dmUnreachableL (G := clockworkGraph n) m = ∅ ∧
      dmUnreachableR (G := clockworkGraph n) m = ∅ := by
  intro lastL
  let j0 : Fin n := if h : 1 < n then ⟨1, h⟩ else ⟨0, hn⟩
  let m0 := matchOfInj (clockworkMatchL n) (clockworkMatchR n j0)
  have hf := clockworkMatchL_inj n
  have hm0 : (clockworkGraph n).IsMatchOn Finset.univ m0 :=
    isMatchOn_matchOfInj hf (clockworkMatchR_inj n j0) (clockworkMatch_adj n j0)
  have hmax0 : matchedOn Finset.univ m0 = (clockworkGraph n).maxMatchedOn Finset.univ := by
    rw [matchedOn_matchOfInj _ _ hf (clockworkMatchR_inj n j0),
      maxMatchedOn_univ_eq_two_mul_matchingNumber, matchingNumber_clockworkGraph hn]
  have hcert := dm_sets_eq_of_certificate (isBalancedBipartite_clockworkGraph n) hm0 hmax0
    (EL := {lastL}) (OL := Finset.univ.erase lastL) (UL := ∅)
    (ER := Finset.univ) (OR_ := ∅) (UR := ∅)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _) (by ext i; simp)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _)
    (by simp)
    (fun i hi ↦ by
      rw [matchOfInj_inl_eq_none_iff] at hi; simp only [Finset.mem_singleton]
      ext; by_contra hne
      exact hi ⟨i.val, by have := i.isLt; dsimp [lastL] at hne; omega⟩ (Fin.ext rfl))
    (fun j _ ↦ Finset.mem_univ j)
    (fun i hi j hadj ↦ by
      simp only [Finset.mem_singleton] at hi; subst hi
      rw [clockworkGraph_adj_inl_inr] at hadj; exact False.elim (by dsimp [lastL] at hadj; omega))
    (fun j _ i hadj ↦ by
      rw [clockworkGraph_adj_inl_inr] at hadj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; dsimp [lastL] at hadj; omega)
    (fun i hi ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hlt : i.val < n - 1 := by
        have := i.isLt; have : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h); omega
      exact ⟨clockworkMatchR n j0 ⟨i.val, hlt⟩, Finset.mem_univ _,
        by simpa [clockworkMatchL] using matchOfInj_inl_eq_some hf ⟨i.val, hlt⟩⟩)
    (fun _ hj ↦ by simp at hj)
    (fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi; subst hi; rw [mem_dmEvenL]
      refine isEvenReachable_of_none ((matchOfInj_inl_eq_none_iff _ _ _).mpr fun t h ↦ ?_)
      have hv := congrArg Fin.val h; dsimp [clockworkMatchL, lastL] at hv; omega)
    (fun j _ ↦ by
      rw [mem_dmEvenR, ← mem_dmEven, dmEven_eq_gallaiEdmondsD hm0 hmax0, mem_gallaiEdmondsD]
      refine ⟨Finset.mem_univ _, matchOfInj (clockworkMatchL n) (clockworkMatchR n j),
        isMatchOn_matchOfInj hf (clockworkMatchR_inj n j) (clockworkMatch_adj n j), ?_, ?_⟩
      · rw [matchedOn_matchOfInj _ _ hf (clockworkMatchR_inj n j),
          maxMatchedOn_univ_eq_two_mul_matchingNumber, matchingNumber_clockworkGraph hn]
      · rw [matchOfInj_inr_eq_none_iff]; exact clockworkMatchR_ne_target n j)
  exact hcert.2 hm hmax

/-- Generic zero-mode localization for `clockworkGraph n` (`n ≥ 1`): every left zero-mode is
localized exclusively at the last left vertex `n - 1` (`l_n`). -/
theorem clockwork_generic_localization {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    let lastL : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    ∃ P : MvPolynomial (Fin n × Fin n) K, P ≠ 0 ∧
      (∀ μ : Fin n → Fin n → K,
        MvPolynomial.eval (fun p : Fin n × Fin n ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix (clockworkGraph n) μ).rank = n - 1 ∧
          masslessModeCount (weightedBiadjMatrix (clockworkGraph n) μ) = 1 ∧
          (∀ l ∈ leftMasslessModeSpace (weightedBiadjMatrix (clockworkGraph n) μ),
            ∀ i : Fin n, l i ≠ 0 → i = lastL)) ∧
      (Infinite K → ∃ μ : Fin n → Fin n → K,
        MvPolynomial.eval (fun p : Fin n × Fin n ↦ μ p.1 p.2) P ≠ 0) := by
  intro lastL
  obtain ⟨m, hm, hmax, P, hP_ne, hP_eval, hP_inf⟩ :=
    exists_generic_couplings_masslessMode_support K (isBalancedBipartite_clockworkGraph n)
  obtain ⟨hEL, _⟩ := clockwork_dm_sets hn hm hmax
  refine ⟨P, hP_ne, fun μ hμ ↦ ?_, hP_inf⟩
  obtain ⟨hrk, hcnt, _, hL⟩ := hP_eval μ hμ
  rw [matchingNumber_clockworkGraph hn] at hrk hcnt
  rw [Fintype.card_fin, show n - (n - 1) = 1 by omega] at hcnt
  rw [hEL] at hL; exact ⟨hrk, hcnt, fun l hl i hli ↦ by simpa using hL l hl i hli⟩

/-- Symbolic zero-mode localization for `clockworkGraph n` (`n ≥ 1`): every left zero-mode is
localized exclusively at `n - 1` (`l_n`). -/
theorem clockwork_symbolic_localization {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    let lastL : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let F := FractionRing (MvPolynomial (Fin n × Fin n) K)
    let A_sym := weightedBiadjMatrix (clockworkGraph n)
      (fun i j ↦ (algebraMap (MvPolynomial (Fin n × Fin n) K) F) (MvPolynomial.X (i, j)))
    ∀ l ∈ leftMasslessModeSpace A_sym, ∀ i : Fin n, l i ≠ 0 → i = lastL := by
  intro lastL F A_sym
  obtain ⟨m, hm, hmax, _, hL⟩ :=
    symbolic_masslessMode_support K (isBalancedBipartite_clockworkGraph n)
  obtain ⟨hEL, _⟩ := clockwork_dm_sets hn hm hmax
  rw [hEL] at hL; exact fun l hl i hli ↦ by simpa using hL l hl i hli

/-- Fig. 2b specialization of the clockwork model (`n = 9`): `ν = 8`, symbolic
`masslessModeCount = 1`, `ℰ_L = {8}`, and `ℰ_R = Finset.univ`. -/
theorem clockwork_nine_summary (K : Type*) [Field K] :
    (clockworkGraph 9).matchingNumber = 8 ∧
      (∀ {m : Fin 9 ⊕ Fin 9 → Option (Fin 9 ⊕ Fin 9)},
        (clockworkGraph 9).IsMatchOn Finset.univ m →
        matchedOn Finset.univ m = (clockworkGraph 9).maxMatchedOn Finset.univ →
        dmEvenL (G := clockworkGraph 9) m = {8} ∧ dmEvenR (G := clockworkGraph 9) m = Finset.univ ∧
          dmOddL (G := clockworkGraph 9) m = Finset.univ.erase 8 ∧
          dmOddR (G := clockworkGraph 9) m = ∅) ∧
      (let F := FractionRing (MvPolynomial (Fin 9 × Fin 9) K)
       let A_sym := weightedBiadjMatrix (clockworkGraph 9)
         (fun i j ↦ (algebraMap (MvPolynomial (Fin 9 × Fin 9) K) F) (MvPolynomial.X (i, j)))
       A_sym.rank = 8 ∧ masslessModeCount A_sym = 1) := by
  refine ⟨matchingNumber_clockworkGraph (n := 9) (by omega), fun hm hmax ↦ ?_,
    clockwork_symbolic_masslessModeCount (n := 9) (by omega) K⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := clockwork_dm_sets (n := 9) (by omega) hm hmax
  exact ⟨h1, h2, h3, h4⟩

end ClockworkModel

section AndersonChain

/-- **Anderson chain graph** on `Fin n ⊕ Fin n` (Fig. 2c, `\label{fig:and}`): nearest-neighbor
couplings `|i - j| ≤ 1`. -/
def andersonGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  bipartiteFinGraph fun i j ↦ decide (i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)

/-- Left-to-right adjacency characterization of `andersonGraph n`. -/
@[simp]
theorem andersonGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (andersonGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
  simp [andersonGraph]

/-- `andersonGraph n` is balanced bipartite on `Fin n ⊕ Fin n`. -/
theorem isBalancedBipartite_andersonGraph (n : ℕ) : IsBalancedBipartite (andersonGraph n) :=
  isBalancedBipartite_bipartiteFinGraph _

/-- For every `n : ℕ`, `andersonGraph n` has a perfect diagonal matching and `ν = n`. -/
theorem matchingNumber_andersonGraph (n : ℕ) : (andersonGraph n).matchingNumber = n :=
  matchingNumber_eq_of_perfect_inj (f := id) (g := id) Function.injective_id
    Function.injective_id (fun _ ↦ by simp)

/-- Generic coupling matrices supported on `andersonGraph n` have `rank = n` and
`masslessModeCount = 0`. -/
theorem anderson_generic_masslessModeCount (n : ℕ) (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin n × Fin n) K, P ≠ 0 ∧
      (∀ μ : Fin n → Fin n → K,
        MvPolynomial.eval (fun p : Fin n × Fin n ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix (andersonGraph n) μ).rank = n ∧
          masslessModeCount (weightedBiadjMatrix (andersonGraph n) μ) = 0) ∧
      (Infinite K → ∃ μ : Fin n → Fin n → K,
        MvPolynomial.eval (fun p : Fin n × Fin n ↦ μ p.1 p.2) P ≠ 0) := by
  simpa [matchingNumber_andersonGraph n] using
    exists_generic_couplings_masslessModeCount_eq K (isBalancedBipartite_andersonGraph n)

/-- Symbolically over `FractionRing (MvPolynomial (Fin n × Fin n) K)`, `andersonGraph n` has
`rank = n` and `masslessModeCount = 0`. -/
theorem anderson_symbolic_masslessModeCount (n : ℕ) (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial (Fin n × Fin n) K)
    let A_sym := weightedBiadjMatrix (andersonGraph n)
      (fun i j ↦ (algebraMap (MvPolynomial (Fin n × Fin n) K) F) (MvPolynomial.X (i, j)))
    A_sym.rank = n ∧ masslessModeCount A_sym = 0 := by
  simpa [matchingNumber_andersonGraph n] using
    symbolic_masslessModeCount_eq K (isBalancedBipartite_andersonGraph n)

/-- Purely diagonal nonzero couplings on `andersonGraph n` yield `rank = n` and
`masslessModeCount = 0`. -/
theorem anderson_diagonal_masslessModeCount (n : ℕ) {K : Type*} [Field K]
    (μ : Fin n → Fin n → K) (hdiag : ∀ i : Fin n, μ i i ≠ 0)
    (hoff : ∀ i j : Fin n, i ≠ j → μ i j = 0) :
    (weightedBiadjMatrix (andersonGraph n) μ).rank = n ∧
      masslessModeCount (weightedBiadjMatrix (andersonGraph n) μ) = 0 := by
  classical
  let A := weightedBiadjMatrix (andersonGraph n) μ
  have hA_eq : A = Matrix.diagonal (fun i : Fin n ↦ μ i i) := by
    ext i j; simp only [A, weightedBiadjMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, ite_eq_right_iff]; exact fun _ ↦ hoff i j hij
  have hdet_ne : A.det ≠ 0 := by
    rw [hA_eq, Matrix.det_diagonal, Finset.prod_ne_zero_iff]; exact fun i _ ↦ hdiag i
  have hrk : A.rank = n := by simpa using Matrix.rank_of_det_ne_zero hdet_ne
  exact ⟨hrk, by rw [masslessModeCount_eq_card_sub_rank, Fintype.card_fin, hrk, Nat.sub_self]⟩

/-- Exact Dulmage–Mendelsohn decomposition of `andersonGraph n`: every maximum matching `m` is
perfect, so `dmEven = ∅`, `dmOdd = ∅`, and `dmUnreachable = Finset.univ`. -/
theorem anderson_dm_sets (n : ℕ) {m : Fin n ⊕ Fin n → Option (Fin n ⊕ Fin n)}
    (hm : (andersonGraph n).IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = (andersonGraph n).maxMatchedOn Finset.univ) :
    (dmEven (G := andersonGraph n) m = ∅ ∧ dmOdd (G := andersonGraph n) m = ∅ ∧
      dmUnreachable (G := andersonGraph n) m = Finset.univ) ∧
      (dmEvenL (G := andersonGraph n) m = ∅ ∧ dmEvenR (G := andersonGraph n) m = ∅ ∧
        dmOddL (G := andersonGraph n) m = ∅ ∧ dmOddR (G := andersonGraph n) m = ∅ ∧
        dmUnreachableL (G := andersonGraph n) m = Finset.univ ∧
        dmUnreachableR (G := andersonGraph n) m = Finset.univ) :=
  dm_sets_eq_of_perfect_matchingNumber (by simp [matchingNumber_andersonGraph]) hm hmax

/-- Fig. 2c specialization of the Anderson chain (`n = 8`): `ν = 8`, symbolic
`masslessModeCount = 0`, and `dmUnreachable = Finset.univ`. -/
theorem anderson_eight_summary (K : Type*) [Field K] :
    (andersonGraph 8).matchingNumber = 8 ∧
      (∀ {m : Fin 8 ⊕ Fin 8 → Option (Fin 8 ⊕ Fin 8)},
        (andersonGraph 8).IsMatchOn Finset.univ m →
        matchedOn Finset.univ m = (andersonGraph 8).maxMatchedOn Finset.univ →
        dmEven (G := andersonGraph 8) m = ∅ ∧ dmOdd (G := andersonGraph 8) m = ∅ ∧
          dmUnreachable (G := andersonGraph 8) m = Finset.univ) ∧
      (let F := FractionRing (MvPolynomial (Fin 8 × Fin 8) K)
       let A_sym := weightedBiadjMatrix (andersonGraph 8)
         (fun i j ↦ (algebraMap (MvPolynomial (Fin 8 × Fin 8) K) F) (MvPolynomial.X (i, j)))
       A_sym.rank = 8 ∧ masslessModeCount A_sym = 0) :=
  ⟨matchingNumber_andersonGraph 8, fun hm hmax ↦ (anderson_dm_sets 8 hm hmax).1,
    anderson_symbolic_masslessModeCount 8 K⟩

end AndersonChain

section AndersonExternalLegs

/-- **Anderson chain with external legs** on `Fin (N + Nf) ⊕ Fin (N + Nf)` (Fig. 2d,
`\label{fig:and_ext}`, and `DM_decomposition.nb`). -/
def andersonExtGraph (N Nf : ℕ) : SimpleGraph (Fin (N + Nf) ⊕ Fin (N + Nf)) :=
  bipartiteFinGraph fun i j ↦ decide (
    (i.val < Nf ∧ j.val = i.val) ∨
    (Nf ≤ i.val ∧ j.val < N ∧ i.val - Nf ≤ j.val + 1 ∧ j.val ≤ (i.val - Nf) + 1) ∨
    (N ≤ i.val ∧ j.val = i.val))

/-- Left-to-right adjacency characterization of `andersonExtGraph N Nf`. -/
@[simp]
theorem andersonExtGraph_adj_inl_inr (N Nf : ℕ) (i j : Fin (N + Nf)) :
    (andersonExtGraph N Nf).Adj (Sum.inl i) (Sum.inr j) ↔
      (i.val < Nf ∧ j.val = i.val) ∨
      (Nf ≤ i.val ∧ j.val < N ∧ i.val - Nf ≤ j.val + 1 ∧ j.val ≤ (i.val - Nf) + 1) ∨
      (N ≤ i.val ∧ j.val = i.val) := by
  simp [andersonExtGraph]

/-- `andersonExtGraph N Nf` is balanced bipartite on `Fin (N + Nf) ⊕ Fin (N + Nf)`. -/
theorem isBalancedBipartite_andersonExtGraph (N Nf : ℕ) :
    IsBalancedBipartite (andersonExtGraph N Nf) :=
  isBalancedBipartite_bipartiteFinGraph _

private def andersonExtMatchL (N Nf : ℕ) (hNf : 1 ≤ Nf) : Fin (N + 1) → Fin (N + Nf) :=
  fun t ↦ if h : t.val < Nf then ⟨t.val, by omega⟩ else ⟨t.val + Nf - 1, by omega⟩

private def andersonExtMatchR (N Nf : ℕ) (hNf : 1 ≤ Nf) : Fin (N + 1) → Fin (N + Nf) :=
  fun t ↦ if h : t.val < N then ⟨t.val, by omega⟩ else ⟨N + Nf - 1, by omega⟩

private lemma andersonExtMatchL_val (N Nf : ℕ) (hNf : 1 ≤ Nf) (t : Fin (N + 1)) :
    (andersonExtMatchL N Nf hNf t).val = if t.val < Nf then t.val else t.val + Nf - 1 := by
  by_cases h : t.val < Nf <;> simp [andersonExtMatchL, h]

private lemma andersonExtMatchR_val (N Nf : ℕ) (hNf : 1 ≤ Nf) (t : Fin (N + 1)) :
    (andersonExtMatchR N Nf hNf t).val = if t.val < N then t.val else N + Nf - 1 := by
  by_cases h : t.val < N <;> simp [andersonExtMatchR, h]

private lemma andersonExtMatchL_inj (N Nf : ℕ) (hNf : 1 ≤ Nf) :
    Function.Injective (andersonExtMatchL N Nf hNf) := fun t₁ t₂ h ↦ by
  have hv := congrArg Fin.val h
  simp only [andersonExtMatchL_val] at hv; ext; split_ifs at hv <;> omega

private lemma andersonExtMatchR_inj (N Nf : ℕ) (hNf : 1 ≤ Nf) :
    Function.Injective (andersonExtMatchR N Nf hNf) := fun t₁ t₂ h ↦ by
  have hv := congrArg Fin.val h
  simp only [andersonExtMatchR_val] at hv; ext; split_ifs at hv <;> omega

private lemma andersonExtMatch_adj {N Nf : ℕ} (hN : 1 ≤ N) (hNf : 1 ≤ Nf)
    (hle : 2 * Nf - 1 ≤ N) (t : Fin (N + 1)) :
    (andersonExtGraph N Nf).Adj (Sum.inl (andersonExtMatchL N Nf hNf t))
      (Sum.inr (andersonExtMatchR N Nf hNf t)) := by
  rw [andersonExtGraph_adj_inl_inr]
  simp only [andersonExtMatchL_val, andersonExtMatchR_val]
  by_cases htNf : t.val < Nf
  · have htN : t.val < N := by omega
    left; simp [htNf, htN]
  · by_cases htN : t.val < N
    · right; left; simp [htNf, htN]; omega
    · right; right; simp [htNf, htN]; omega

/-- For all `N ≥ 1`, `Nf ≥ 1` with `2 * Nf - 1 ≤ N`, `andersonExtGraph N Nf` has matching number
`N + 1`. -/
theorem matchingNumber_andersonExtGraph {N Nf : ℕ} (hN : 1 ≤ N) (hNf : 1 ≤ Nf)
    (hle : 2 * Nf - 1 ≤ N) :
    (andersonExtGraph N Nf).matchingNumber = N + 1 := by
  classical
  let CR : Finset (Fin (N + Nf)) :=
    (Finset.univ : Finset (Fin Nf)).image fun t ↦ ⟨t.val, by omega⟩
  let CL : Finset (Fin (N + Nf)) :=
    (Finset.univ : Finset (Fin (N + 1 - Nf))).image fun t ↦ ⟨t.val + (2 * Nf - 1), by omega⟩
  let C : Finset (Fin (N + Nf) ⊕ Fin (N + Nf)) := CL.image Sum.inl ∪ CR.image Sum.inr
  have hdisj : Disjoint (CL.image Sum.inl) (CR.image Sum.inr) :=
    Finset.disjoint_left.mpr fun _ hL hR ↦ by
      rcases Finset.mem_image.mp hL with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hR with ⟨_, _, h⟩; cases h
  have hCR_card : CR.card = Nf := by
    dsimp only [CR]
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
    exact fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (N + Nf) → ℕ) h)
  have hCL_card : CL.card = N + 1 - Nf := by
    dsimp only [CL]
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
    exact fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hC_card : C.card = N + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, hCL_card, hCR_card]; omega
  have mem_CR : ∀ {j : Fin (N + Nf)}, j.val < Nf → Sum.inr j ∈ C := fun {j} hj ↦
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _
      (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)))
  have mem_CL : ∀ {i : Fin (N + Nf)}, 2 * Nf - 1 ≤ i.val → Sum.inl i ∈ C := fun {i} hi ↦
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _
      (Finset.mem_image.mpr ⟨⟨i.val - (2 * Nf - 1), by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; omega)⟩)))
  refine matchingNumber_eq_of_inj_and_cover (isBalancedBipartite_andersonExtGraph N Nf)
    (andersonExtMatchL_inj N Nf hNf) (andersonExtMatchR_inj N Nf hNf)
    (andersonExtMatch_adj hN hNf hle) (C := C)
    (isVertexCover_of_isBalancedBipartite (isBalancedBipartite_andersonExtGraph N Nf)
      fun i j hij ↦ by
        rw [andersonExtGraph_adj_inl_inr] at hij
        rcases hij with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩
        · exact Or.inr (mem_CR (by omega))
        · by_cases hi' : 2 * Nf - 1 ≤ i.val
          · exact Or.inl (mem_CL hi')
          · exact Or.inr (mem_CR (by omega))
        · exact Or.inl (mem_CL (by omega)))
    hC_card

/-- Generic coupling matrices supported on `andersonExtGraph N Nf` (`N ≥ 1`, `Nf ≥ 1`,
`2 * Nf - 1 ≤ N`) have `rank = N + 1` and `masslessModeCount = Nf - 1`. -/
theorem andersonExt_generic_masslessModeCount {N Nf : ℕ} (hN : 1 ≤ N) (hNf : 1 ≤ Nf)
    (hle : 2 * Nf - 1 ≤ N) (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin (N + Nf) × Fin (N + Nf)) K, P ≠ 0 ∧
      (∀ μ : Fin (N + Nf) → Fin (N + Nf) → K,
        MvPolynomial.eval (fun p : Fin (N + Nf) × Fin (N + Nf) ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix (andersonExtGraph N Nf) μ).rank = N + 1 ∧
          masslessModeCount (weightedBiadjMatrix (andersonExtGraph N Nf) μ) = Nf - 1) ∧
      (Infinite K → ∃ μ : Fin (N + Nf) → Fin (N + Nf) → K,
        MvPolynomial.eval (fun p : Fin (N + Nf) × Fin (N + Nf) ↦ μ p.1 p.2) P ≠ 0) := by
  simpa [matchingNumber_andersonExtGraph hN hNf hle, show N + Nf - (N + 1) = Nf - 1 by omega] using
    exists_generic_couplings_masslessModeCount_eq K (isBalancedBipartite_andersonExtGraph N Nf)

/-- Symbolically over `FractionRing (MvPolynomial (Fin (N + Nf) × Fin (N + Nf)) K)`,
`andersonExtGraph N Nf` has `rank = N + 1` and `masslessModeCount = Nf - 1`. -/
theorem andersonExt_symbolic_masslessModeCount {N Nf : ℕ} (hN : 1 ≤ N) (hNf : 1 ≤ Nf)
    (hle : 2 * Nf - 1 ≤ N) (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial (Fin (N + Nf) × Fin (N + Nf)) K)
    let A_sym := weightedBiadjMatrix (andersonExtGraph N Nf)
      (fun i j ↦ (algebraMap (MvPolynomial (Fin (N + Nf) × Fin (N + Nf)) K) F)
        (MvPolynomial.X (i, j)))
    A_sym.rank = N + 1 ∧ masslessModeCount A_sym = Nf - 1 := by
  simpa [matchingNumber_andersonExtGraph hN hNf hle, show N + Nf - (N + 1) = Nf - 1 by omega] using
    symbolic_masslessModeCount_eq K (isBalancedBipartite_andersonExtGraph N Nf)

/-- When `Nf = 1` and `N ≥ 1`, `andersonExtGraph N 1` admits a perfect matching (`ν = N + 1`), so
`dmEven = ∅`, `dmOdd = ∅`, and `dmUnreachable = Finset.univ`. -/
theorem andersonExt_dm_sets_nf_one {N : ℕ} (hN : 1 ≤ N)
    {m : Fin (N + 1) ⊕ Fin (N + 1) → Option (Fin (N + 1) ⊕ Fin (N + 1))}
    (hm : (andersonExtGraph N 1).IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = (andersonExtGraph N 1).maxMatchedOn Finset.univ) :
    (dmEven (G := andersonExtGraph N 1) m = ∅ ∧ dmOdd (G := andersonExtGraph N 1) m = ∅ ∧
      dmUnreachable (G := andersonExtGraph N 1) m = Finset.univ) ∧
      (dmEvenL (G := andersonExtGraph N 1) m = ∅ ∧ dmEvenR (G := andersonExtGraph N 1) m = ∅ ∧
        dmOddL (G := andersonExtGraph N 1) m = ∅ ∧ dmOddR (G := andersonExtGraph N 1) m = ∅ ∧
        dmUnreachableL (G := andersonExtGraph N 1) m = Finset.univ ∧
        dmUnreachableR (G := andersonExtGraph N 1) m = Finset.univ) :=
  dm_sets_eq_of_perfect_matchingNumber
    (by simp [matchingNumber_andersonExtGraph hN (le_refl 1) (by omega)]) hm hmax

/-- Exact Dulmage–Mendelsohn decomposition of `andersonExtGraph N Nf` for all `Nf ≥ 2` and
`2 * Nf - 1 ≤ N`, holding for every maximum matching `m`. -/
theorem andersonExt_dm_sets {N Nf : ℕ} (hNf : 2 ≤ Nf) (hle : 2 * Nf - 1 ≤ N)
    {m : Fin (N + Nf) ⊕ Fin (N + Nf) → Option (Fin (N + Nf) ⊕ Fin (N + Nf))}
    (hm : (andersonExtGraph N Nf).IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = (andersonExtGraph N Nf).maxMatchedOn Finset.univ) :
    dmEvenL (G := andersonExtGraph N Nf) m =
        (Finset.univ.filter fun i : Fin (N + Nf) ↦ i.val < 2 * Nf - 1) ∧
      dmEvenR (G := andersonExtGraph N Nf) m =
        (Finset.univ.filter fun j : Fin (N + Nf) ↦ N - Nf + 1 ≤ j.val) ∧
      dmOddL (G := andersonExtGraph N Nf) m =
        (Finset.univ.filter fun i : Fin (N + Nf) ↦ N ≤ i.val) ∧
      dmOddR (G := andersonExtGraph N Nf) m =
        (Finset.univ.filter fun j : Fin (N + Nf) ↦ j.val < Nf) ∧
      dmUnreachableL (G := andersonExtGraph N Nf) m =
        (Finset.univ.filter fun i : Fin (N + Nf) ↦ 2 * Nf - 1 ≤ i.val ∧ i.val < N) ∧
      dmUnreachableR (G := andersonExtGraph N Nf) m =
        (Finset.univ.filter fun j : Fin (N + Nf) ↦ Nf ≤ j.val ∧ j.val < N - Nf + 1) := by
  have hN : 1 ≤ N := by omega
  have hNf1 : 1 ≤ Nf := by omega
  let hf := andersonExtMatchL_inj N Nf hNf1
  let hg := andersonExtMatchR_inj N Nf hNf1
  let m0 := matchOfInj (andersonExtMatchL N Nf hNf1) (andersonExtMatchR N Nf hNf1)
  have hm0 : (andersonExtGraph N Nf).IsMatchOn Finset.univ m0 :=
    isMatchOn_matchOfInj hf hg (andersonExtMatch_adj hN hNf1 hle)
  have hmax0 : matchedOn Finset.univ m0 = (andersonExtGraph N Nf).maxMatchedOn Finset.univ := by
    rw [matchedOn_matchOfInj _ _ hf hg, maxMatchedOn_univ_eq_two_mul_matchingNumber,
      matchingNumber_andersonExtGraph hN hNf1 hle]
  let EL : Finset (Fin (N + Nf)) := Finset.univ.filter fun i ↦ i.val < 2 * Nf - 1
  let OL : Finset (Fin (N + Nf)) := Finset.univ.filter fun i ↦ N ≤ i.val
  let UL : Finset (Fin (N + Nf)) :=
    Finset.univ.filter fun i ↦ 2 * Nf - 1 ≤ i.val ∧ i.val < N
  let ER : Finset (Fin (N + Nf)) := Finset.univ.filter fun j ↦ N - Nf + 1 ≤ j.val
  let OR_ : Finset (Fin (N + Nf)) := Finset.univ.filter fun j ↦ j.val < Nf
  let UR : Finset (Fin (N + Nf)) :=
    Finset.univ.filter fun j ↦ Nf ≤ j.val ∧ j.val < N - Nf + 1
  have hm0_L_none : ∀ i : Fin (N + Nf), Nf ≤ i.val → i.val < 2 * Nf - 1 →
      m0 (Sum.inl i) = none := fun i _ _ ↦ by
    rw [matchOfInj_inl_eq_none_iff]; intro t heq
    have hv := congrArg Fin.val heq; rw [andersonExtMatchL_val] at hv; split_ifs at hv <;> omega
  have hm0_R_none : ∀ j : Fin (N + Nf), N ≤ j.val → j.val < N + Nf - 1 →
      m0 (Sum.inr j) = none := fun j _ _ ↦ by
    rw [matchOfInj_inr_eq_none_iff]; intro t heq
    have hv := congrArg Fin.val heq; rw [andersonExtMatchR_val] at hv; split_ifs at hv <;> omega
  have hm0_L_at : ∀ (t : Fin (N + 1)) (i j : Fin (N + Nf)),
      (andersonExtMatchL N Nf hNf1 t).val = i.val →
      (andersonExtMatchR N Nf hNf1 t).val = j.val → m0 (Sum.inl i) = some (Sum.inr j) :=
    fun t i j hfi hgj ↦ by rw [← Fin.ext hfi, ← Fin.ext hgj]; exact matchOfInj_inl_eq_some hf t
  have hm0_R_at : ∀ (t : Fin (N + 1)) (i j : Fin (N + Nf)),
      (andersonExtMatchL N Nf hNf1 t).val = i.val →
      (andersonExtMatchR N Nf hNf1 t).val = j.val → m0 (Sum.inr j) = some (Sum.inl i) :=
    fun t i j hfi hgj ↦ by rw [← Fin.ext hfi, ← Fin.ext hgj]; exact matchOfInj_inr_eq_some hg t
  have hdisjF : ∀ (P Q : Fin (N + Nf) → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ x, ¬ (P x ∧ Q x)) → Disjoint (Finset.univ.filter P) (Finset.univ.filter Q) :=
    fun _ _ _ _ h ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
      h x ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hcert := dm_sets_eq_of_certificate (isBalancedBipartite_andersonExtGraph N Nf) hm0 hmax0
    (EL := EL) (OL := OL) (UL := UL) (ER := ER) (OR_ := OR_) (UR := UR)
    (hdisjF _ _ fun _ ⟨h1, h2⟩ ↦ by omega) (hdisjF _ _ fun _ ⟨h1, h2⟩ ↦ by omega)
    (hdisjF _ _ fun _ ⟨h1, h2⟩ ↦ by omega)
    (by ext i; simp only [EL, OL, UL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega)
    (hdisjF _ _ fun _ ⟨h1, h2⟩ ↦ by omega) (hdisjF _ _ fun _ ⟨h1, h2⟩ ↦ by omega)
    (hdisjF _ _ fun _ ⟨h1, h2⟩ ↦ by omega)
    (by ext j; simp only [ER, OR_, UR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega)
    (fun i hi ↦ by
      rw [matchOfInj_inl_eq_none_iff] at hi
      simp only [EL, Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hnot
      by_cases hi_last : i.val < N + Nf - 1
      · exact hi ⟨i.val - Nf + 1, by omega⟩ (Fin.ext (by
          rw [andersonExtMatchL_val]; dsimp; split_ifs <;> omega))
      · exact hi ⟨N, by omega⟩ (Fin.ext (by
          rw [andersonExtMatchL_val]; dsimp; split_ifs <;> omega)))
    (fun j hj ↦ by
      rw [matchOfInj_inr_eq_none_iff] at hj
      simp only [ER, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot; have hjN : j.val < N := by omega
      exact hj ⟨j.val, by omega⟩
        (Fin.ext (by simp only [andersonExtMatchR_val, hjN, ↓reduceIte])))
    (fun i hi j hadj ↦ by
      simp only [EL, OR_, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [andersonExtGraph_adj_inl_inr] at hadj
      rcases hadj with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> omega)
    (fun j hj i hadj ↦ by
      simp only [ER, OL, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [andersonExtGraph_adj_inl_inr] at hadj
      rcases hadj with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> omega)
    (fun i hi ↦ by
      simp only [OL, ER, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hi_last : i.val < N + Nf - 1
      · refine ⟨andersonExtMatchR N Nf hNf1 ⟨i.val - Nf + 1, by omega⟩,
          by rw [andersonExtMatchR_val]; dsimp; split_ifs <;> omega,
          hm0_L_at ⟨i.val - Nf + 1, by omega⟩ i _
            (by rw [andersonExtMatchL_val]; dsimp; split_ifs <;> omega) rfl⟩
      · refine ⟨andersonExtMatchR N Nf hNf1 ⟨N, by omega⟩,
          by rw [andersonExtMatchR_val]; dsimp; split_ifs <;> omega,
          hm0_L_at ⟨N, by omega⟩ i _
            (by rw [andersonExtMatchL_val]; dsimp; split_ifs <;> omega) rfl⟩)
    (fun j hj ↦ by
      simp only [OR_, EL, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      let t : Fin (N + 1) := ⟨j.val, by omega⟩
      refine ⟨andersonExtMatchL N Nf hNf1 t,
        by simp only [andersonExtMatchL_val, t]; split_ifs; omega,
        hm0_R_at t _ j rfl (by simp only [andersonExtMatchR_val, t]; split_ifs <;> omega)⟩)
    (fun i hi ↦ by
      simp only [EL, Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [mem_dmEvenL]
      by_cases hiNf : Nf ≤ i.val
      · exact isEvenReachable_of_none (hm0_L_none i hiNf hi)
      · let u0 : Fin (N + Nf) :=
          if i.val + 1 < Nf then ⟨i.val + Nf, by omega⟩ else ⟨2 * Nf - 2, by omega⟩
        let w : Fin (N + Nf) := ⟨i.val, by omega⟩
        exact isEvenReachable_two_step
          (hm0_L_none u0 (by dsimp [u0]; split_ifs <;> dsimp <;> omega)
            (by dsimp [u0]; split_ifs <;> dsimp <;> omega))
          (by rw [andersonExtGraph_adj_inl_inr]; right; left
              dsimp [u0, w]; split_ifs <;> dsimp <;> omega)
          (by rw [(andersonExtGraph N Nf).adj_comm, andersonExtGraph_adj_inl_inr]
              left; exact ⟨by omega, rfl⟩)
          (hm0_R_at ⟨i.val, by omega⟩ i w
            (by simp only [andersonExtMatchL_val]; split_ifs <;> omega)
            (by simp only [andersonExtMatchR_val, w]; split_ifs <;> omega))
          (by intro h; have hv := congrArg Fin.val (Sum.inl.inj h)
              dsimp [u0] at hv; split_ifs at hv <;> dsimp at hv <;> omega))
    (fun j hj ↦ by
      simp only [ER, Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [mem_dmEvenR]
      by_cases hjN : j.val < N
      · let k : Fin (N + Nf) := ⟨j.val + Nf - 1, by omega⟩
        exact isEvenReachable_two_step
          (hm0_R_none k (by dsimp [k]; omega) (by dsimp [k]; omega))
          (by rw [(andersonExtGraph N Nf).adj_comm, andersonExtGraph_adj_inl_inr]
              right; right; exact ⟨by dsimp [k]; omega, rfl⟩)
          (by rw [andersonExtGraph_adj_inl_inr]; right; left; dsimp [k]; omega)
          (hm0_L_at ⟨j.val, by omega⟩ k j
            (by simp only [andersonExtMatchL_val, k]; split_ifs <;> omega)
            (by simp only [andersonExtMatchR_val]; split_ifs; omega))
          (by intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [k] at hv; omega)
      · by_cases hj_last : j.val < N + Nf - 1
        · exact isEvenReachable_of_none (hm0_R_none j (by omega) hj_last)
        · have hj_val : j.val = N + Nf - 1 := by omega
          let u0 : Fin (N + Nf) := ⟨N + Nf - 2, by omega⟩
          let v1 : Fin (N + Nf) := ⟨N - 1, by omega⟩
          have hm1 := hm0_L_at ⟨N - 1, by omega⟩ u0 v1
            (by simp only [andersonExtMatchL_val, u0]; split_ifs <;> omega)
            (by simp only [andersonExtMatchR_val, v1]; split_ifs <;> omega)
          have hmv1 : m0 (Sum.inr v1) ≠ some (Sum.inl j) := by
            rw [(isMatchOn_def _ _ m0 |>.mp hm0).2 _ _ hm1]
            intro h; have hv := congrArg Fin.val (Sum.inl.inj (Option.some.inj h))
            dsimp only [u0] at hv; omega
          have hnodup : ([Sum.inr u0, Sum.inl u0, Sum.inr v1, Sum.inl j, Sum.inr j] :
              List (Fin (N + Nf) ⊕ Fin (N + Nf))).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
              not_false_eq_true, List.nodup_nil, and_true, Sum.inr.injEq, Sum.inl.injEq,
              reduceCtorEq, false_or, or_false]
            repeat' constructor
            all_goals (intro h; have hv := congrArg Fin.val h; dsimp [u0, v1] at hv; omega)
          exact isEvenReachable_four_step
            (hm0_R_none u0 (by dsimp [u0]; omega) (by dsimp [u0]; omega))
            (by rw [(andersonExtGraph N Nf).adj_comm, andersonExtGraph_adj_inl_inr]
                right; right; exact ⟨by dsimp [u0]; omega, rfl⟩)
            (by rw [andersonExtGraph_adj_inl_inr]; right; left; dsimp [u0, v1]; omega) hm1
            (by rw [(andersonExtGraph N Nf).adj_comm, andersonExtGraph_adj_inl_inr]
                right; left; dsimp [v1]; omega)
            (by rw [andersonExtGraph_adj_inl_inr]; right; right; exact ⟨by omega, rfl⟩)
            (hm0_L_at ⟨N, by omega⟩ j j
              (by simp only [andersonExtMatchL_val]; split_ifs <;> omega)
              (by simp only [andersonExtMatchR_val]; split_ifs <;> omega))
            hmv1 hnodup)
  exact hcert.2 hm hmax

/-- Generic zero-mode localization for `andersonExtGraph N Nf` (`Nf ≥ 2`, `2 * Nf - 1 ≤ N`):
right zero-modes are supported in `{j | N - Nf + 1 ≤ j}` and left zero-modes are supported in
`{i | i < 2 * Nf - 1}`. -/
theorem andersonExt_generic_localization {N Nf : ℕ} (hNf : 2 ≤ Nf) (hle : 2 * Nf - 1 ≤ N)
    (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin (N + Nf) × Fin (N + Nf)) K, P ≠ 0 ∧
      (∀ μ : Fin (N + Nf) → Fin (N + Nf) → K,
        MvPolynomial.eval (fun p : Fin (N + Nf) × Fin (N + Nf) ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix (andersonExtGraph N Nf) μ).rank = N + 1 ∧
          masslessModeCount (weightedBiadjMatrix (andersonExtGraph N Nf) μ) = Nf - 1 ∧
          (∀ r ∈ masslessModeSpace (weightedBiadjMatrix (andersonExtGraph N Nf) μ),
            ∀ j : Fin (N + Nf), r j ≠ 0 → N - Nf + 1 ≤ j.val) ∧
          (∀ l ∈ leftMasslessModeSpace (weightedBiadjMatrix (andersonExtGraph N Nf) μ),
            ∀ i : Fin (N + Nf), l i ≠ 0 → i.val < 2 * Nf - 1)) ∧
      (Infinite K → ∃ μ : Fin (N + Nf) → Fin (N + Nf) → K,
        MvPolynomial.eval (fun p : Fin (N + Nf) × Fin (N + Nf) ↦ μ p.1 p.2) P ≠ 0) := by
  obtain ⟨m, hm, hmax, P, hP_ne, hP_eval, hP_inf⟩ :=
    exists_generic_couplings_masslessMode_support K (isBalancedBipartite_andersonExtGraph N Nf)
  obtain ⟨hEL, hER, _⟩ := andersonExt_dm_sets hNf hle hm hmax
  refine ⟨P, hP_ne, fun μ hμ ↦ ?_, hP_inf⟩
  obtain ⟨hrk, hcnt, hR, hL⟩ := hP_eval μ hμ
  rw [matchingNumber_andersonExtGraph (by omega) (by omega) hle] at hrk hcnt
  rw [Fintype.card_fin, show N + Nf - (N + 1) = Nf - 1 by omega] at hcnt
  rw [hER] at hR; rw [hEL] at hL; exact ⟨hrk, hcnt, fun r hr j hj ↦ by simpa using hR r hr j hj,
    fun l hl i hi ↦ by simpa using hL l hl i hi⟩

/-- Symbolic zero-mode localization for `andersonExtGraph N Nf` (`Nf ≥ 2`, `2 * Nf - 1 ≤ N`):
right zero-modes are supported in `{j | N - Nf + 1 ≤ j}` and left zero-modes are supported in
`{i | i < 2 * Nf - 1}`. -/
theorem andersonExt_symbolic_localization {N Nf : ℕ} (hNf : 2 ≤ Nf) (hle : 2 * Nf - 1 ≤ N)
    (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial (Fin (N + Nf) × Fin (N + Nf)) K)
    let A_sym := weightedBiadjMatrix (andersonExtGraph N Nf)
      (fun i j ↦ (algebraMap (MvPolynomial (Fin (N + Nf) × Fin (N + Nf)) K) F)
        (MvPolynomial.X (i, j)))
    (∀ r ∈ masslessModeSpace A_sym, ∀ j : Fin (N + Nf), r j ≠ 0 → N - Nf + 1 ≤ j.val) ∧
      (∀ l ∈ leftMasslessModeSpace A_sym,
        ∀ i : Fin (N + Nf), l i ≠ 0 → i.val < 2 * Nf - 1) := by
  intro F A_sym
  obtain ⟨m, hm, hmax, hR, hL⟩ :=
    symbolic_masslessMode_support K (isBalancedBipartite_andersonExtGraph N Nf)
  obtain ⟨hEL, hER, _⟩ := andersonExt_dm_sets hNf hle hm hmax
  rw [hER] at hR; rw [hEL] at hL; exact ⟨fun r hr j hj ↦ by simpa using hR r hr j hj,
    fun l hl i hi ↦ by simpa using hL l hl i hi⟩

/-- Fig. 2d and `DM_decomposition.nb` specialization (`N = 5`, `Nf = 3`): `ν = 6`, symbolic
`masslessModeCount = 2`, `ℰ_L = {0,1,2,3,4}`, `ℰ_R = {3,4,5,6,7}`, `𝒪_L = {5,6,7}`,
`𝒪_R = {0,1,2}`, and `𝒰_L = 𝒰_R = ∅`. -/
theorem andersonExt_fig1d_summary (K : Type*) [Field K] :
    (andersonExtGraph 5 3).matchingNumber = 6 ∧
      (∀ {m : Fin 8 ⊕ Fin 8 → Option (Fin 8 ⊕ Fin 8)},
        (andersonExtGraph 5 3).IsMatchOn Finset.univ m →
        matchedOn Finset.univ m = (andersonExtGraph 5 3).maxMatchedOn Finset.univ →
        dmEvenL (G := andersonExtGraph 5 3) m = {0, 1, 2, 3, 4} ∧
          dmEvenR (G := andersonExtGraph 5 3) m = {3, 4, 5, 6, 7} ∧
          dmOddL (G := andersonExtGraph 5 3) m = {5, 6, 7} ∧
          dmOddR (G := andersonExtGraph 5 3) m = {0, 1, 2} ∧
          dmUnreachableL (G := andersonExtGraph 5 3) m = ∅ ∧
          dmUnreachableR (G := andersonExtGraph 5 3) m = ∅) ∧
      (let F := FractionRing (MvPolynomial (Fin 8 × Fin 8) K)
       let A_sym := weightedBiadjMatrix (andersonExtGraph 5 3)
         (fun i j ↦ (algebraMap (MvPolynomial (Fin 8 × Fin 8) K) F) (MvPolynomial.X (i, j)))
       A_sym.rank = 6 ∧ masslessModeCount A_sym = 2) := by
  refine ⟨matchingNumber_andersonExtGraph (by omega) (by omega) (by omega), fun hm hmax ↦ ?_,
    andersonExt_symbolic_masslessModeCount (by omega) (by omega) (by omega) K⟩
  obtain ⟨hEL, hER, hOL, hOR, hUL, hUR⟩ := andersonExt_dm_sets (N := 5) (Nf := 3)
    (by omega) (by omega) hm hmax
  rw [hEL, hER, hOL, hOR, hUL, hUR]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end AndersonExternalLegs

section FractalModel

/-- Right-neighbor lists for the 15-site fractal model (Fig. 2e, `\label{fig:fractal}`). -/
def fractalNeighbors : Fin 15 → List ℕ
  | 0 => [0, 6, 7] | 1 => [1, 9, 10] | 2 => [2, 12, 13]
  | 3 => [3, 6, 8, 10, 11] | 4 => [4, 7, 8, 12, 14] | 5 => [5, 9, 11, 13, 14]
  | 6 => [0, 3, 6, 7, 8] | 7 => [0, 4, 6, 7, 8] | 8 => [3, 4, 6, 7, 8]
  | 9 => [1, 5, 9, 10, 11] | 10 => [1, 3, 9, 10, 11] | 11 => [3, 5, 9, 10, 11]
  | 12 => [2, 4, 12, 13, 14] | 13 => [2, 5, 12, 13, 14] | 14 => [4, 5, 12, 13, 14]

/-- **Fractal model graph** on `Fin 15 ⊕ Fin 15` (Fig. 2e, `\label{fig:fractal}`). -/
def fractalGraph : SimpleGraph (Fin 15 ⊕ Fin 15) :=
  bipartiteFinGraph fun i j ↦ (fractalNeighbors i).contains j.val

/-- Left-to-right adjacency characterization of `fractalGraph`. -/
@[simp]
theorem fractalGraph_adj_inl_inr (i j : Fin 15) :
    fractalGraph.Adj (Sum.inl i) (Sum.inr j) ↔ j.val ∈ fractalNeighbors i := by
  simp [fractalGraph]

/-- `fractalGraph` is balanced bipartite on `Fin 15 ⊕ Fin 15`. -/
theorem isBalancedBipartite_fractalGraph : IsBalancedBipartite fractalGraph :=
  isBalancedBipartite_bipartiteFinGraph _

private def fractalMatchR : Fin 15 → Fin 15 :=
  ![0, 10, 13, 8, 14, 5, 3, 7, 6, 11, 1, 9, 4, 2, 12]

/-- `fractalGraph` admits a perfect matching (`ν = 15`). -/
theorem matchingNumber_fractalGraph : fractalGraph.matchingNumber = 15 := by
  refine matchingNumber_eq_of_perfect_inj (f := id) (g := fractalMatchR)
    Function.injective_id (by decide) (fun t ↦ ?_)
  fin_cases t <;> simp only [fractalGraph_adj_inl_inr] <;> decide

/-- Generic coupling matrices supported on `fractalGraph` have `rank = 15` and
`masslessModeCount = 0`. -/
theorem fractal_generic_masslessModeCount (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin 15 × Fin 15) K, P ≠ 0 ∧
      (∀ μ : Fin 15 → Fin 15 → K,
        MvPolynomial.eval (fun p : Fin 15 × Fin 15 ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix fractalGraph μ).rank = 15 ∧
          masslessModeCount (weightedBiadjMatrix fractalGraph μ) = 0) ∧
      (Infinite K → ∃ μ : Fin 15 → Fin 15 → K,
        MvPolynomial.eval (fun p : Fin 15 × Fin 15 ↦ μ p.1 p.2) P ≠ 0) := by
  simpa [matchingNumber_fractalGraph] using
    exists_generic_couplings_masslessModeCount_eq K isBalancedBipartite_fractalGraph

/-- Symbolically over `FractionRing (MvPolynomial (Fin 15 × Fin 15) K)`, `fractalGraph` has
`rank = 15` and `masslessModeCount = 0`. -/
theorem fractal_symbolic_masslessModeCount (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial (Fin 15 × Fin 15) K)
    let A_sym := weightedBiadjMatrix fractalGraph
      (fun i j ↦ (algebraMap (MvPolynomial (Fin 15 × Fin 15) K) F) (MvPolynomial.X (i, j)))
    A_sym.rank = 15 ∧ masslessModeCount A_sym = 0 := by
  simpa [matchingNumber_fractalGraph] using
    symbolic_masslessModeCount_eq K isBalancedBipartite_fractalGraph

/-- Exact Dulmage–Mendelsohn decomposition of `fractalGraph`: `dmEven = ∅`, `dmOdd = ∅`, and
`dmUnreachable = Finset.univ` for every maximum matching `m`. -/
theorem fractal_dm_sets {m : Fin 15 ⊕ Fin 15 → Option (Fin 15 ⊕ Fin 15)}
    (hm : fractalGraph.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = fractalGraph.maxMatchedOn Finset.univ) :
    (dmEven (G := fractalGraph) m = ∅ ∧ dmOdd (G := fractalGraph) m = ∅ ∧
      dmUnreachable (G := fractalGraph) m = Finset.univ) ∧
      (dmEvenL (G := fractalGraph) m = ∅ ∧ dmEvenR (G := fractalGraph) m = ∅ ∧
        dmOddL (G := fractalGraph) m = ∅ ∧ dmOddR (G := fractalGraph) m = ∅ ∧
        dmUnreachableL (G := fractalGraph) m = Finset.univ ∧
        dmUnreachableR (G := fractalGraph) m = Finset.univ) :=
  dm_sets_eq_of_perfect_matchingNumber (by simp [matchingNumber_fractalGraph]) hm hmax

end FractalModel

section LeptonicChainModel

/-- **Leptonic chain model graph** on `Fin 12 ⊕ Fin 12` (Fig. 2f, `\label{fig:chain}`): three
closed sub-chains (`0..5`, `6..9`, `10..11`) linked by the inter-chain edge `(0, 7)`. -/
def leptonicChainGraph : SimpleGraph (Fin 12 ⊕ Fin 12) :=
  bipartiteFinGraph fun i j ↦ decide (
    (i.val < 5 ∧ (j.val = i.val ∨ j.val = i.val + 1)) ∨ (i.val = 5 ∧ j.val = 0) ∨
    (6 ≤ i.val ∧ i.val < 9 ∧ (j.val = i.val ∨ j.val = i.val + 1)) ∨ (i.val = 9 ∧ j.val = 6) ∨
    (i.val = 10 ∧ (j.val = 10 ∨ j.val = 11)) ∨ (i.val = 11 ∧ j.val = 10) ∨
    (i.val = 0 ∧ j.val = 7))

/-- Left-to-right adjacency characterization of `leptonicChainGraph`. -/
@[simp]
theorem leptonicChainGraph_adj_inl_inr (i j : Fin 12) :
    leptonicChainGraph.Adj (Sum.inl i) (Sum.inr j) ↔
      (i.val < 5 ∧ (j.val = i.val ∨ j.val = i.val + 1)) ∨ (i.val = 5 ∧ j.val = 0) ∨
      (6 ≤ i.val ∧ i.val < 9 ∧ (j.val = i.val ∨ j.val = i.val + 1)) ∨ (i.val = 9 ∧ j.val = 6) ∨
      (i.val = 10 ∧ (j.val = 10 ∨ j.val = 11)) ∨ (i.val = 11 ∧ j.val = 10) ∨
      (i.val = 0 ∧ j.val = 7) := by
  simp [leptonicChainGraph]

/-- `leptonicChainGraph` is balanced bipartite on `Fin 12 ⊕ Fin 12`. -/
theorem isBalancedBipartite_leptonicChainGraph : IsBalancedBipartite leptonicChainGraph :=
  isBalancedBipartite_bipartiteFinGraph _

private def leptonicChainMatchR : Fin 12 → Fin 12 :=
  ![1, 2, 3, 4, 5, 0, 7, 8, 9, 6, 11, 10]

/-- `leptonicChainGraph` admits a perfect matching (`ν = 12`). -/
theorem matchingNumber_leptonicChainGraph : leptonicChainGraph.matchingNumber = 12 := by
  refine matchingNumber_eq_of_perfect_inj (f := id) (g := leptonicChainMatchR)
    Function.injective_id (by decide) (fun t ↦ ?_)
  fin_cases t <;> simp only [leptonicChainGraph_adj_inl_inr] <;> decide

/-- Generic coupling matrices supported on `leptonicChainGraph` have `rank = 12` and
`masslessModeCount = 0`. -/
theorem leptonicChain_generic_masslessModeCount (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin 12 × Fin 12) K, P ≠ 0 ∧
      (∀ μ : Fin 12 → Fin 12 → K,
        MvPolynomial.eval (fun p : Fin 12 × Fin 12 ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix leptonicChainGraph μ).rank = 12 ∧
          masslessModeCount (weightedBiadjMatrix leptonicChainGraph μ) = 0) ∧
      (Infinite K → ∃ μ : Fin 12 → Fin 12 → K,
        MvPolynomial.eval (fun p : Fin 12 × Fin 12 ↦ μ p.1 p.2) P ≠ 0) := by
  simpa [matchingNumber_leptonicChainGraph] using
    exists_generic_couplings_masslessModeCount_eq K isBalancedBipartite_leptonicChainGraph

/-- Symbolically over `FractionRing (MvPolynomial (Fin 12 × Fin 12) K)`, `leptonicChainGraph`
has `rank = 12` and `masslessModeCount = 0`. -/
theorem leptonicChain_symbolic_masslessModeCount (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial (Fin 12 × Fin 12) K)
    let A_sym := weightedBiadjMatrix leptonicChainGraph
      (fun i j ↦ (algebraMap (MvPolynomial (Fin 12 × Fin 12) K) F) (MvPolynomial.X (i, j)))
    A_sym.rank = 12 ∧ masslessModeCount A_sym = 0 := by
  simpa [matchingNumber_leptonicChainGraph] using
    symbolic_masslessModeCount_eq K isBalancedBipartite_leptonicChainGraph

/-- Exact Dulmage–Mendelsohn decomposition of `leptonicChainGraph`: `dmEven = ∅`, `dmOdd = ∅`,
and `dmUnreachable = Finset.univ` for every maximum matching `m`. -/
theorem leptonicChain_dm_sets {m : Fin 12 ⊕ Fin 12 → Option (Fin 12 ⊕ Fin 12)}
    (hm : leptonicChainGraph.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = leptonicChainGraph.maxMatchedOn Finset.univ) :
    (dmEven (G := leptonicChainGraph) m = ∅ ∧ dmOdd (G := leptonicChainGraph) m = ∅ ∧
      dmUnreachable (G := leptonicChainGraph) m = Finset.univ) ∧
      (dmEvenL (G := leptonicChainGraph) m = ∅ ∧ dmEvenR (G := leptonicChainGraph) m = ∅ ∧
        dmOddL (G := leptonicChainGraph) m = ∅ ∧ dmOddR (G := leptonicChainGraph) m = ∅ ∧
        dmUnreachableL (G := leptonicChainGraph) m = Finset.univ ∧
        dmUnreachableR (G := leptonicChainGraph) m = Finset.univ) :=
  dm_sets_eq_of_perfect_matchingNumber (by simp [matchingNumber_leptonicChainGraph]) hm hmax

end LeptonicChainModel

end Papers.arxiv_2604_20138
