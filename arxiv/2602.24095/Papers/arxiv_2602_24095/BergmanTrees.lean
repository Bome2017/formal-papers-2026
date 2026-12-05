module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lenzen, Lena Weis, "Tropical
   $k$-means clustering for phylogenetic trees", arXiv:2602.24095,
   https://arxiv.org/abs/2602.24095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.TropicalTorus
public import PaperLib.Algebra.Tropical.FermatWeber
public import PaperLib.Combinatorics.PhylogeneticTree.Equidistant
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

/-!
# Phylogenetic Trees in the Bergman Fan $\mathcal{B}(K_N) / \mathbb{R}\mathbf{1}$

Formalizes Section 2 (`sec:preliminaries`) of Fabian Lenzen and Lena Weis,
"Tropical $k$-means clustering for phylogenetic trees" (`arXiv:2602.24095`, 2026):
pair-indexed distance vectors on `TaxonPair X`, the Bergman fan image `bergmanFanKN X` inside
`Tropical.TropicalTorus (TaxonPair X)`, the Semple–Steel quotient embedding, lineality of
max-tropically convex sets in $\mathbb{R}^\iota$, Hampe's max-tropical convexity of
`bergmanFanKN X`, containment of the tropical median consensus tree in `bergmanFanKN X`,
tightness of skewness `n - 1` on `bergmanFanKN X`, the pseudo-triangle inequality, symmetric
tropical distance comparison, and the 4-taxon tree example.

## Main declarations

- `Papers.arxiv_2602_24095.TaxonPair`, `Papers.arxiv_2602_24095.TaxonPair.mkPair`,
  `Papers.arxiv_2602_24095.TaxonPair.card_taxonPair`,
  `Papers.arxiv_2602_24095.TaxonPair.nonempty_iff`,
  `Papers.arxiv_2602_24095.TaxonPair.three_le_card`.
- `Papers.arxiv_2602_24095.pairDist`, `Papers.arxiv_2602_24095.treePairDist`,
  `Papers.arxiv_2602_24095.treePairDist_mkPair`.
- `Papers.arxiv_2602_24095.treeVec`, `Papers.arxiv_2602_24095.treeVec_shiftHeight`,
  `Papers.arxiv_2602_24095.treeVec_eq_iff`,
  `Papers.arxiv_2602_24095.threePoint_of_pairVec`.
- `Papers.arxiv_2602_24095.lineality_of_rawMaxTropConvex`,
  `Papers.arxiv_2602_24095.bergmanFanKN`,
  `Papers.arxiv_2602_24095.mem_bergmanFanKN_iff`,
  `Papers.arxiv_2602_24095.isMaxTropConvex_bergmanFanKN`.
- `Papers.arxiv_2602_24095.tropicalMedian_mem_bergmanFanKN`,
  `Papers.arxiv_2602_24095.bergmanFanKN_skewness`,
  `Papers.arxiv_2602_24095.bergmanFanKN_pseudo_triangle`,
  `Papers.arxiv_2602_24095.bergmanFanKN_symDist_bounds`,
  `Papers.arxiv_2602_24095.exampleFourTaxonTree`.

## Source correspondence

- `notes.tex` (`arXiv:2602.24095`, `sec:preliminaries`):
  4-taxon example (L378–419), Semple–Steel quotient $\mathcal{T}_X / {\sim}$ (L420–428),
  Hampe's tropical convexity of $\mathcal{B}(K_N)/\mathbb{R}\mathbf{1}$ (L454–462),
  lineality space remark (L464–468), skewness remark (L547–556), `lem:quasi-triangle` (L656–661),
  `def:tropical-median-consensus` (L816–822), `rm:trop_convex_median` (L824–827), and
  `eq:sym_tropdist` (L829–839).
-/

public section

universe u

open scoped BigOperators

namespace Papers.arxiv_2602_24095

/-! ### Unordered Taxon Pairs -/

section TaxonPairs

/-- The type of unordered pairs `{a, b}` of distinct taxa in `X`. -/
abbrev TaxonPair (X : Type u) : Type u := {s : Finset X // s.card = 2}

namespace TaxonPair

/-- Construct a `TaxonPair X` from two distinct taxa `a ≠ b`. -/
def mkPair {X : Type*} {a b : X} [DecidableEq X] (hab : a ≠ b) : TaxonPair X :=
  ⟨{a, b}, Finset.card_pair hab⟩

theorem mkPair_def {X : Type*} {a b : X} [DecidableEq X] (hab : a ≠ b) :
    mkPair hab = ⟨{a, b}, Finset.card_pair hab⟩ := by rfl

@[simp] theorem mkPair_coe {X : Type*} {a b : X} [DecidableEq X] (hab : a ≠ b) :
    (mkPair hab : Finset X) = {a, b} := by rfl

theorem mkPair_comm {X : Type*} {a b : X} [DecidableEq X] (hab : a ≠ b) :
    mkPair hab = mkPair (Ne.symm hab) :=
  Subtype.ext (Finset.pair_comm a b)

/-- Decompose any `p : TaxonPair X` as `mkPair hab` for some `a ≠ b`. -/
theorem exists_eq_mkPair {X : Type*} [DecidableEq X] (p : TaxonPair X) :
    ∃ a b : X, ∃ hab : a ≠ b, p = mkPair hab := by
  obtain ⟨a, b, hab, hcoe⟩ := Finset.card_eq_two.mp p.2
  exact ⟨a, b, hab, Subtype.ext hcoe⟩

/-- Cardinality of `TaxonPair X` equals `Nat.choose (Fintype.card X) 2`. -/
theorem card_taxonPair {X : Type*} [Fintype X] :
    Fintype.card (TaxonPair X) = (Fintype.card X).choose 2 := by
  classical
  let e : TaxonPair X ≃ ↥((Finset.univ : Finset X).powersetCard 2) :=
    Equiv.subtypeEquivRight fun s ↦ Finset.mem_powersetCard_univ.symm
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- `TaxonPair X` is nonempty if and only if `2 ≤ Fintype.card X`. -/
theorem nonempty_iff {X : Type*} [Fintype X] :
    Nonempty (TaxonPair X) ↔ 2 ≤ Fintype.card X := by
  classical
  constructor
  · rintro ⟨p⟩
    obtain ⟨a, b, hab, _⟩ := exists_eq_mkPair p
    exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  · intro h
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h
    exact ⟨mkPair hab⟩

/-- When `3 ≤ Fintype.card X`, `TaxonPair X` has at least `3` elements. -/
theorem three_le_card {X : Type*} [Fintype X]
    (hcard : 3 ≤ Fintype.card X) : 3 ≤ Fintype.card (TaxonPair X) := by
  rw [card_taxonPair]
  have h : (3 : ℕ).choose 2 ≤ (Fintype.card X).choose 2 := Nat.choose_le_choose 2 hcard
  simpa using h

end TaxonPair

end TaxonPairs

/-! ### Pair-Indexed Tree Distances -/

section PairDistances

/-- Pair-indexed dissimilarity value `(∑ a ∈ p.1, ∑ b ∈ p.1, d a b) / 2` on `TaxonPair X`. -/
noncomputable def treePairDist {X : Type*} (d : X → X → ℝ) (p : TaxonPair X) : ℝ :=
  (∑ a ∈ p.1, ∑ b ∈ p.1, d a b) / 2

theorem treePairDist_def {X : Type*} (d : X → X → ℝ) (p : TaxonPair X) :
    treePairDist d p = (∑ a ∈ p.1, ∑ b ∈ p.1, d a b) / 2 := by rfl

@[simp] theorem treePairDist_mkPair {X : Type*} [DecidableEq X] (d : X → X → ℝ)
    {a b : X} (hab : a ≠ b) :
    treePairDist d (TaxonPair.mkPair hab) = (d a a + d a b + d b a + d b b) / 2 := by
  rw [treePairDist_def, TaxonPair.mkPair_coe, Finset.sum_pair hab,
    Finset.sum_pair hab, Finset.sum_pair hab]
  ring

theorem treePairDist_mkPair_of_symm_diag {X : Type*} [DecidableEq X] {d : X → X → ℝ}
    (hsym : ∀ x y, d x y = d y x) (hdiag : ∀ x, d x x = 0) {a b : X} (hab : a ≠ b) :
    treePairDist d (TaxonPair.mkPair hab) = d a b := by
  rw [treePairDist_mkPair, hdiag a, hdiag b, hsym b a]; ring

theorem treePairDist_mkPair_of_isThreePoint {X : Type*} [DecidableEq X] {d : X → X → ℝ}
    (hd : PhylogeneticTree.IsThreePoint d) {a b : X} (hab : a ≠ b) :
    treePairDist d (TaxonPair.mkPair hab) = d a b :=
  treePairDist_mkPair_of_symm_diag hd.symm hd.diag hab

/-- Reconstruct a symmetric zero-diagonal map `X → X → ℝ` from `x : TaxonPair X → ℝ`. -/
def pairDist {X : Type*} [DecidableEq X] (x : TaxonPair X → ℝ) (a b : X) : ℝ :=
  if hab : a = b then 0 else x (TaxonPair.mkPair hab)

theorem pairDist_def {X : Type*} [DecidableEq X] (x : TaxonPair X → ℝ) (a b : X) :
    pairDist x a b = if hab : a = b then 0 else x (TaxonPair.mkPair hab) := by rfl

@[simp, grind =] theorem pairDist_self {X : Type*} [DecidableEq X]
    (x : TaxonPair X → ℝ) (a : X) : pairDist x a a = 0 := by simp [pairDist_def]

@[simp, grind =] theorem pairDist_of_ne {X : Type*} [DecidableEq X]
    (x : TaxonPair X → ℝ) {a b : X} (hab : a ≠ b) :
    pairDist x a b = x (TaxonPair.mkPair hab) := by simp [pairDist_def, hab]

theorem pairDist_comm {X : Type*} [DecidableEq X] (x : TaxonPair X → ℝ) (a b : X) :
    pairDist x a b = pairDist x b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [pairDist_of_ne x hab, pairDist_of_ne x (Ne.symm hab), TaxonPair.mkPair_comm hab]

theorem treePairDist_pairDist {X : Type*} [DecidableEq X] (x : TaxonPair X → ℝ) :
    treePairDist (pairDist x) = x := by
  ext p
  obtain ⟨a, b, hab, rfl⟩ := TaxonPair.exists_eq_mkPair p
  rw [treePairDist_mkPair_of_symm_diag (pairDist_comm x) (pairDist_self x) hab,
    pairDist_of_ne x hab]

end PairDistances

/-! ### Tropical Torus Embedding and Semple–Steel Equivalence -/

section TropicalEmbedding

/-- Image of an equidistant phylogenetic tree in `Tropical.TropicalTorus (TaxonPair X)`. -/
noncomputable def treeVec {X : Type*} [Fintype X] [DecidableEq X]
    (t : PhylogeneticTree.CladeEquidistantTree X) : Tropical.TropicalTorus (TaxonPair X) :=
  Tropical.TropicalTorus.mk (treePairDist t.treeDist)

theorem treeVec_def {X : Type*} [Fintype X] [DecidableEq X]
    (t : PhylogeneticTree.CladeEquidistantTree X) :
    treeVec t = Tropical.TropicalTorus.mk (treePairDist t.treeDist) := by rfl

/-- Shifting the leaf height of `t` leaves `treeVec t` unchanged in the tropical torus. -/
@[simp] theorem treeVec_shiftHeight {X : Type*} [Fintype X] [DecidableEq X]
    (t : PhylogeneticTree.CladeEquidistantTree X) (lam : ℝ) :
    treeVec (t.shiftHeight lam) = treeVec t := by
  rw [treeVec_def, treeVec_def]
  have hdist : treePairDist (t.shiftHeight lam).treeDist =
      fun p ↦ treePairDist t.treeDist p + lam := by
    ext p
    obtain ⟨a, b, hab, rfl⟩ := TaxonPair.exists_eq_mkPair p
    rw [treePairDist_mkPair_of_isThreePoint (t.shiftHeight lam).treeDist_isThreePoint hab,
      treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hab,
      PhylogeneticTree.CladeEquidistantTree.shiftHeight_treeDist,
      PhylogeneticTree.shiftDist_of_ne _ _ hab]
  rw [hdist, Tropical.TropicalTorus.mk_add_const]

/-- Semple–Steel quotient injection: for `2 ≤ Fintype.card X`, two equidistant trees map to
the same tropical torus point iff they differ by a leaf-height shift. -/
theorem treeVec_eq_iff {X : Type*} [Fintype X] [DecidableEq X]
    (hcard : 2 ≤ Fintype.card X) (t₁ t₂ : PhylogeneticTree.CladeEquidistantTree X) :
    treeVec t₁ = treeVec t₂ ↔ ∃ lam : ℝ, t₁.shiftHeight lam = t₂ := by
  constructor
  · intro h
    rw [treeVec_def, treeVec_def, Tropical.TropicalTorus.mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨-c, ?_⟩
    have hdist : (t₁.shiftHeight (-c)).treeDist = t₂.treeDist := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · have hcp := hc (TaxonPair.mkPair hab)
        rw [treePairDist_mkPair_of_isThreePoint t₁.treeDist_isThreePoint hab,
          treePairDist_mkPair_of_isThreePoint t₂.treeDist_isThreePoint hab] at hcp
        rw [PhylogeneticTree.CladeEquidistantTree.shiftHeight_treeDist,
          PhylogeneticTree.shiftDist_of_ne _ _ hab]
        linarith
    exact (PhylogeneticTree.CladeEquidistantTree.equivThreePoint hcard).injective
      (Subtype.ext hdist)
  · rintro ⟨lam, rfl⟩
    exact (treeVec_shiftHeight t₁ lam).symm

/-- Reconstruct an `IsThreePoint` dissimilarity map on `X` from a pair vector
`x : TaxonPair X → ℝ` satisfying the three-point maximum-attained-twice condition on distinct
triples of taxa. -/
theorem threePoint_of_pairVec {X : Type*} [DecidableEq X] (x : TaxonPair X → ℝ)
    (hx : ∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      let m := max (x (TaxonPair.mkPair hab))
        (max (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc)))
      (x (TaxonPair.mkPair hab) = m ∧ x (TaxonPair.mkPair hac) = m) ∨
      (x (TaxonPair.mkPair hab) = m ∧ x (TaxonPair.mkPair hbc) = m) ∨
      (x (TaxonPair.mkPair hac) = m ∧ x (TaxonPair.mkPair hbc) = m)) :
    PhylogeneticTree.IsThreePoint (pairDist x) := by
  refine (PhylogeneticTree.isThreePoint_iff (pairDist x)).mpr
    ⟨pairDist_comm x, pairDist_self x, fun a b c hab hac hbc ↦ ?_⟩
  simpa only [pairDist_of_ne x hab, pairDist_of_ne x hac, pairDist_of_ne x hbc] using
    hx a b c hab hac hbc

/-- Reconstruct an `IsThreePoint` dissimilarity map on `X` from the strong triangle inequality
on distinct triples of taxa. -/
theorem threePoint_of_pairVec_max_le {X : Type*} [DecidableEq X] (x : TaxonPair X → ℝ)
    (hx : ∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      x (TaxonPair.mkPair hac) ≤ max (x (TaxonPair.mkPair hab)) (x (TaxonPair.mkPair hbc))) :
    PhylogeneticTree.IsThreePoint (pairDist x) := by
  refine (PhylogeneticTree.isThreePoint_iff_max_le (pairDist x)).mpr
    ⟨pairDist_comm x, pairDist_self x, fun a b c hab hac hbc ↦ ?_⟩
  simpa only [pairDist_of_ne x hab, pairDist_of_ne x hac, pairDist_of_ne x hbc] using
    hx a b c hab hac hbc

end TropicalEmbedding

/-! ### The Bergman Fan $\mathcal{B}(K_N)/\mathbb{R}\mathbf{1}$ and Tropical Convexity -/

section BergmanFan

/-- Any subset `C ⊆ (ι → ℝ)` closed under max-tropical linear combinations
`x, y ↦ max (x + a • 1) (y + b • 1)` contains the line `x + ℝ • 1` in its lineality space. -/
theorem lineality_of_rawMaxTropConvex {ι : Type*} {C : Set (ι → ℝ)}
    (hC : ∀ ⦃x y : ι → ℝ⦄, x ∈ C → y ∈ C → ∀ a b : ℝ, (fun i ↦ max (x i + a) (y i + b)) ∈ C)
    {x : ι → ℝ} (hx : x ∈ C) (lam : ℝ) :
    (fun i ↦ x i + lam) ∈ C := by
  simpa only [max_self] using hC hx hx lam lam

/-- The Bergman fan $\mathcal{B}(K_N) / \mathbb{R}\mathbf{1}$ as the range of `treeVec` in
`Tropical.TropicalTorus (TaxonPair X)`. -/
noncomputable def bergmanFanKN (X : Type*) [Fintype X] [DecidableEq X] :
    Set (Tropical.TropicalTorus (TaxonPair X)) :=
  Set.range treeVec

theorem bergmanFanKN_def (X : Type*) [Fintype X] [DecidableEq X] :
    bergmanFanKN X = Set.range (treeVec (X := X)) := by rfl

/-- Membership of `Tropical.TropicalTorus.mk x` in `bergmanFanKN X` in terms of `IsThreePoint`. -/
theorem mem_bergmanFanKN_mk_iff {X : Type*} [Fintype X] [DecidableEq X]
    (x : TaxonPair X → ℝ) :
    Tropical.TropicalTorus.mk x ∈ bergmanFanKN X ↔
      Nonempty X ∧ PhylogeneticTree.IsThreePoint (pairDist x) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t.nonempty_taxon, ?_⟩
    rw [treeVec_def, Tropical.TropicalTorus.mk_eq_mk_iff] at ht
    obtain ⟨c, hc⟩ := ht
    have hpd : pairDist x = PhylogeneticTree.shiftDist t.treeDist (-c) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp
      · rw [pairDist_of_ne x hab, PhylogeneticTree.shiftDist_of_ne _ _ hab]
        have hcp := hc (TaxonPair.mkPair hab)
        rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hab] at hcp
        linarith
    rw [hpd]
    exact t.treeDist_isThreePoint.shiftDist (-c)
  · rintro ⟨_, hx⟩
    let t := PhylogeneticTree.CladeEquidistantTree.ofThreePoint (pairDist x) hx
    refine ⟨t, ?_⟩
    rw [treeVec_def, PhylogeneticTree.CladeEquidistantTree.ofThreePoint_treeDist,
      treePairDist_pairDist]

/-- Membership criterion for `bergmanFanKN X` in `Tropical.TropicalTorus (TaxonPair X)`. -/
theorem mem_bergmanFanKN_iff {X : Type*} [Fintype X] [DecidableEq X]
    {q : Tropical.TropicalTorus (TaxonPair X)} :
    q ∈ bergmanFanKN X ↔
      Nonempty X ∧ ∃ x : TaxonPair X → ℝ,
        Tropical.TropicalTorus.mk x = q ∧ PhylogeneticTree.IsThreePoint (pairDist x) := by
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := Tropical.TropicalTorus.exists_mk q
    obtain ⟨hne, hx⟩ := (mem_bergmanFanKN_mk_iff x).mp hq
    exact ⟨hne, x, rfl, hx⟩
  · rintro ⟨hne, x, rfl, hx⟩
    exact (mem_bergmanFanKN_mk_iff x).mpr ⟨hne, hx⟩

/-- Hampe's theorem: `bergmanFanKN X` is max-tropically convex in
`Tropical.TropicalTorus (TaxonPair X)` for every finite taxon type `X`. -/
theorem isMaxTropConvex_bergmanFanKN (X : Type*) [Fintype X] [DecidableEq X] :
    Tropical.TropicalTorus.IsMaxTropConvex (bergmanFanKN X) := by
  intro x y hx hy a b
  obtain ⟨hne, hx3⟩ := (mem_bergmanFanKN_mk_iff x).mp hx
  obtain ⟨_, hy3⟩ := (mem_bergmanFanKN_mk_iff y).mp hy
  refine (mem_bergmanFanKN_mk_iff (fun p ↦ max (x p + a) (y p + b))).mpr ⟨hne, ?_⟩
  refine threePoint_of_pairVec_max_le _ fun u v w huv huw hvw ↦ ?_
  have hxu : x (TaxonPair.mkPair huw) ≤
      max (x (TaxonPair.mkPair huv)) (x (TaxonPair.mkPair hvw)) := by
    have h := hx3.max_le_of_ne huv huw hvw
    simpa only [pairDist_of_ne x huv, pairDist_of_ne x huw, pairDist_of_ne x hvw] using h
  have hyu : y (TaxonPair.mkPair huw) ≤
      max (y (TaxonPair.mkPair huv)) (y (TaxonPair.mkPair hvw)) := by
    have h := hy3.max_le_of_ne huv huw hvw
    simpa only [pairDist_of_ne y huv, pairDist_of_ne y huw, pairDist_of_ne y hvw] using h
  refine max_le ?_ ?_
  · rcases le_max_iff.mp hxu with h1 | h2
    · exact le_max_of_le_left (le_max_of_le_left (by linarith))
    · exact le_max_of_le_right (le_max_of_le_left (by linarith))
  · rcases le_max_iff.mp hyu with h1 | h2
    · exact le_max_of_le_left (le_max_of_le_right (by linarith))
    · exact le_max_of_le_right (le_max_of_le_right (by linarith))

/-- For any nonempty finite set `S` contained in `bergmanFanKN X`, the tropical median
consensus tree `Tropical.tropicalMedian S` remains in `bergmanFanKN X`. -/
theorem tropicalMedian_mem_bergmanFanKN {X : Type*} [Fintype X] [DecidableEq X]
    {S : Finset (Tropical.TropicalTorus (TaxonPair X))} (hS : S.Nonempty)
    (hSub : (S : Set (Tropical.TropicalTorus (TaxonPair X))) ⊆ bergmanFanKN X) :
    Tropical.tropicalMedian S ∈ bergmanFanKN X :=
  Tropical.tropConvexHull_subset_of_isMaxTropConvex hSub (isMaxTropConvex_bergmanFanKN X)
    (Tropical.tropicalMedian_mem_tropConvexHull hS)

end BergmanFan

/-! ### Skewness, Pseudo-Triangle Inequality, Symmetric Comparison, and Four-Taxon Example -/

section SkewnessAndExamples

private lemma neg_single_isThreePoint {X : Type*} [DecidableEq X] (p₀ : TaxonPair X) :
    PhylogeneticTree.IsThreePoint (pairDist (-(Pi.single p₀ (1 : ℝ) : TaxonPair X → ℝ))) := by
  refine threePoint_of_pairVec_max_le (-(Pi.single p₀ (1 : ℝ) : TaxonPair X → ℝ))
    fun a b c hab hac hbc ↦ ?_
  have h12 : TaxonPair.mkPair hab ≠ TaxonPair.mkPair hac := by
    intro heq
    have hm : b ∈ (TaxonPair.mkPair hac : Finset X) := by
      rw [← heq, TaxonPair.mkPair_coe]; simp
    simp only [TaxonPair.mkPair_coe, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> contradiction
  have h13 : TaxonPair.mkPair hab ≠ TaxonPair.mkPair hbc := by
    intro heq
    have hm : a ∈ (TaxonPair.mkPair hbc : Finset X) := by
      rw [← heq, TaxonPair.mkPair_coe]; simp
    simp only [TaxonPair.mkPair_coe, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> contradiction
  by_cases h20 : TaxonPair.mkPair hac = p₀
  · have h10 : TaxonPair.mkPair hab ≠ p₀ := fun h ↦ h12 (h.trans h20.symm)
    simp only [Pi.neg_apply, Pi.single_eq_of_ne h10, h20, Pi.single_eq_same, neg_zero]
    exact le_max_of_le_left (by norm_num)
  · simp only [Pi.neg_apply, Pi.single_eq_of_ne h20, neg_zero]
    by_cases h10 : TaxonPair.mkPair hab = p₀
    · have h30 : TaxonPair.mkPair hbc ≠ p₀ := fun h ↦ h13 (h10.trans h.symm)
      simp only [Pi.single_eq_of_ne h30, neg_zero]
      exact le_max_right _ _
    · simp only [Pi.single_eq_of_ne h10, neg_zero]
      exact le_max_left _ _

private lemma asymDist_zero_neg_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    Tropical.tropicalAsymDist 0
        (Tropical.TropicalTorus.mk (-(Pi.single i (1 : ℝ) : ι → ℝ))) =
        (Fintype.card ι : ℝ) - 1 ∧
      Tropical.tropicalAsymDist
        (Tropical.TropicalTorus.mk (-(Pi.single i (1 : ℝ) : ι → ℝ))) 0 = 1 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h0 : (0 : Tropical.TropicalTorus ι) = Tropical.TropicalTorus.mk 0 :=
    (map_zero Tropical.TropicalTorus.mk).symm
  obtain ⟨k, hki⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  rw [h0, Tropical.tropicalAsymDist_mk, Tropical.tropicalAsymDist_mk,
    Tropical.rawTropicalAsymDist_of_nonempty, Tropical.rawTropicalAsymDist_of_nonempty]
  let e : ι → ℝ := -(Pi.single i (1 : ℝ) : ι → ℝ)
  have hsup1 : Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ (0 : ι → ℝ) j - e j) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by by_cases hj : j = i <;> simp [e, hj])
      ((by simp [e] : (1 : ℝ) = (0 : ι → ℝ) i - e i).trans_le
        (Finset.le_sup' (fun j ↦ (0 : ι → ℝ) j - e j) (Finset.mem_univ i)))
  have hsup2 : Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ e j - (0 : ι → ℝ) j) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by by_cases hj : j = i <;> simp [e, hj])
      ((by simp [e, hki] : (0 : ℝ) = e k - (0 : ι → ℝ) k).trans_le
        (Finset.le_sup' (fun j ↦ e j - (0 : ι → ℝ) j) (Finset.mem_univ k)))
  rw [show ∑ j : ι, (e j - (0 : ι → ℝ) j) = -1 by simp [e],
    show ∑ j : ι, ((0 : ι → ℝ) j - e j) = 1 by simp [e], hsup1, hsup2]
  exact ⟨by ring, by ring⟩

/-- Skewness sharpness on `bergmanFanKN X`: when `3 ≤ Fintype.card X`, every pair of points in
`bergmanFanKN X` satisfies `d_Δ(x, y) ≤ (n - 1) d_Δ(y, x)` and there exist trees `t₀, t₁`
representing `0` and `-e_p` in `bergmanFanKN X` achieving equality with `d_Δ(t₁, t₀) = 1` and
`d_Δ(t₀, t₁) = n - 1`. -/
theorem bergmanFanKN_skewness {X : Type*} [Fintype X] [DecidableEq X]
    (hcard : 3 ≤ Fintype.card X) :
    (∀ x ∈ bergmanFanKN X, ∀ y ∈ bergmanFanKN X,
      Tropical.tropicalAsymDist x y ≤
        ((Fintype.card (TaxonPair X) : ℝ) - 1) * Tropical.tropicalAsymDist y x) ∧
    ∃ t₀ t₁ : PhylogeneticTree.CladeEquidistantTree X,
      treeVec t₀ = 0 ∧
      (∃ p : TaxonPair X,
        treeVec t₁ =
          Tropical.TropicalTorus.mk (-(Pi.single p (1 : ℝ) : TaxonPair X → ℝ))) ∧
      treeVec t₀ ≠ treeVec t₁ ∧
      Tropical.tropicalAsymDist (treeVec t₁) (treeVec t₀) = 1 ∧
      Tropical.tropicalAsymDist (treeVec t₀) (treeVec t₁) =
        ((Fintype.card (TaxonPair X) : ℝ) - 1) *
          Tropical.tropicalAsymDist (treeVec t₁) (treeVec t₀) := by
  have hpair_card : 3 ≤ Fintype.card (TaxonPair X) := TaxonPair.three_le_card hcard
  have hpair2 : 2 ≤ Fintype.card (TaxonPair X) := by omega
  refine ⟨fun x _ y _ ↦ Tropical.tropicalAsymDist_skewness hpair2 x y, ?_⟩
  have hneX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p₀⟩ : Nonempty (TaxonPair X) := Fintype.card_pos_iff.mp (by omega)
  have h0_3pt : PhylogeneticTree.IsThreePoint (pairDist (0 : TaxonPair X → ℝ)) :=
    threePoint_of_pairVec_max_le 0 fun _ _ _ _ _ _ ↦ by simp
  let t₀ := PhylogeneticTree.CladeEquidistantTree.ofThreePoint (pairDist (0 : TaxonPair X →
    ℝ)) h0_3pt
  let t₁ := PhylogeneticTree.CladeEquidistantTree.ofThreePoint
    (pairDist (-(Pi.single p₀ (1 : ℝ) : TaxonPair X → ℝ))) (neg_single_isThreePoint p₀)
  have ht₀ : treeVec t₀ = 0 := by
    rw [treeVec_def, PhylogeneticTree.CladeEquidistantTree.ofThreePoint_treeDist,
      treePairDist_pairDist, map_zero]
  have ht₁ : treeVec t₁ =
      Tropical.TropicalTorus.mk (-(Pi.single p₀ (1 : ℝ) : TaxonPair X → ℝ)) := by
    rw [treeVec_def, PhylogeneticTree.CladeEquidistantTree.ofThreePoint_treeDist,
      treePairDist_pairDist]
  have hvals := asymDist_zero_neg_single hpair2 p₀
  have hne : treeVec t₀ ≠ treeVec t₁ := fun heq ↦ by
    have h1 := hvals.2
    rw [← ht₁, ← ht₀, heq, Tropical.tropicalAsymDist_self] at h1
    norm_num at h1
  refine ⟨t₀, t₁, ht₀, ⟨p₀, ht₁⟩, hne, ?_, ?_⟩
  · rw [ht₀, ht₁]; exact hvals.2
  · rw [ht₀, ht₁, hvals.1, hvals.2, mul_one]

/-- Pseudo-triangle inequality for points on `Tropical.TropicalTorus ι` specialized to
equidistant phylogenetic trees in `bergmanFanKN X` (`lem:quasi-triangle`). -/
theorem bergmanFanKN_pseudo_triangle {X : Type*} [Fintype X] [DecidableEq X]
    (t₁ t₂ t₃ : PhylogeneticTree.CladeEquidistantTree X) :
    (1 / ((Fintype.card (TaxonPair X) : ℝ) - 1)) *
        Tropical.tropicalAsymDist (treeVec t₁) (treeVec t₂) ≤
      (1 / ((Fintype.card (TaxonPair X) : ℝ) - 1)) *
          Tropical.tropicalAsymDist (treeVec t₁) (treeVec t₃) +
        Tropical.tropicalAsymDist (treeVec t₂) (treeVec t₃) :=
  Tropical.tropicalAsymDist_pseudo_triangle (treeVec t₁) (treeVec t₂) (treeVec t₃)

/-- Comparison between the asymmetric and symmetric tropical distances on `bergmanFanKN X`
(`eq:sym_tropdist`). -/
theorem bergmanFanKN_symDist_bounds {X : Type*} [Fintype X] [DecidableEq X]
    (t₁ t₂ : PhylogeneticTree.CladeEquidistantTree X) :
    Tropical.tropicalSymDist (treeVec t₁) (treeVec t₂) ≤
        Tropical.tropicalAsymDist (treeVec t₁) (treeVec t₂) ∧
      Tropical.tropicalAsymDist (treeVec t₁) (treeVec t₂) ≤
        ((Fintype.card (TaxonPair X) : ℝ) - 1) *
          Tropical.tropicalSymDist (treeVec t₁) (treeVec t₂) :=
  ⟨Tropical.tropicalSymDist_le_tropicalAsymDist (treeVec t₁) (treeVec t₂),
    Tropical.tropicalAsymDist_le_card_sub_one_mul_tropicalSymDist (treeVec t₁) (treeVec t₂)⟩

/-- Concrete 4-taxon tree example on `Fin 4` of height `3`, with `6` taxon pairs and pairwise
distances `(2, 4, 6, 4, 6, 6)`, whose tropical torus class lies in `bergmanFanKN (Fin 4)`. -/
theorem exampleFourTaxonTree :
    let t := PhylogeneticTree.CladeEquidistantTree.caterpillarFourTree
    Fintype.card (TaxonPair (Fin 4)) = 6 ∧
      t.height = 3 ∧
      treeVec t ∈ bergmanFanKN (Fin 4) ∧
      treePairDist t.treeDist (TaxonPair.mkPair (by decide : (0 : Fin 4) ≠ 1)) = 2 ∧
      treePairDist t.treeDist (TaxonPair.mkPair (by decide : (0 : Fin 4) ≠ 2)) = 4 ∧
      treePairDist t.treeDist (TaxonPair.mkPair (by decide : (0 : Fin 4) ≠ 3)) = 6 ∧
      treePairDist t.treeDist (TaxonPair.mkPair (by decide : (1 : Fin 4) ≠ 2)) = 4 ∧
      treePairDist t.treeDist (TaxonPair.mkPair (by decide : (1 : Fin 4) ≠ 3)) = 6 ∧
      treePairDist t.treeDist (TaxonPair.mkPair (by decide : (2 : Fin 4) ≠ 3)) = 6 := by
  intro t
  have hcard : Fintype.card (TaxonPair (Fin 4)) = 6 := by
    rw [TaxonPair.card_taxonPair, Fintype.card_fin]; decide
  have hdist := PhylogeneticTree.CladeEquidistantTree.caterpillarFourTree_treeDist
  refine ⟨hcard, PhylogeneticTree.CladeEquidistantTree.caterpillarFourTree_height,
    Set.mem_range_self t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint]; exact hdist.1
  · rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint]; exact hdist.2.1
  · rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint]; exact hdist.2.2.1
  · rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint]; exact hdist.2.2.2.1
  · rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint]; exact hdist.2.2.2.2.1
  · rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint]; exact hdist.2.2.2.2.2

end SkewnessAndExamples

end Papers.arxiv_2602_24095

end
