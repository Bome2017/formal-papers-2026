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

public import Papers.arxiv_2602_24095.BergmanTrees

/-!
# Coarse Types, Tropical Convexity, and Pairwise Distance Bounds

Formalizes Subsection `Coarse type` of Fabian Lenzen and Lena Weis, "Tropical $k$-means clustering
for phylogenetic trees" (`arXiv:2602.24095`, 2026): coarse-type cones `coarseTypeCone P` inside
`bergmanFanKN X` and split characterization (`eq:coarsetopology`), max-tropical convexity and
median consensus (`thm:coarse-type-median`), depth-bounded cones `depthBoundedCoarseCone P ω Ω`,
and distance bounds (`lem:upper-bound`, `lem:lower-bound`).

## Main declarations

- `Papers.arxiv_2602_24095.coarseTypeCone`, `Papers.arxiv_2602_24095.coarseTypeCone_disjoint`,
  `Papers.arxiv_2602_24095.treeVec_mem_coarseTypeCone_iff`,
  `Papers.arxiv_2602_24095.mem_coarseTypeCone_iff_split`.
- `Papers.arxiv_2602_24095.isMaxTropConvex_coarseTypeCone`,
  `Papers.arxiv_2602_24095.tropicalMedian_mem_coarseTypeCone`.
- `Papers.arxiv_2602_24095.depthBoundedCoarseCone`,
  `Papers.arxiv_2602_24095.isMaxTropConvex_depthBoundedCoarseCone`,
  `Papers.arxiv_2602_24095.tropicalMedian_mem_depthBoundedCoarseCone`.
- `Papers.arxiv_2602_24095.withinCoarsePairs`,
  `Papers.arxiv_2602_24095.withinCoarsePairs_le_of_card_two`,
  `Papers.arxiv_2602_24095.sameCoarseType_tropicalAsymDist_le`,
  `Papers.arxiv_2602_24095.sameCoarseType_two_parts_tropicalAsymDist_le`,
  `Papers.arxiv_2602_24095.sameCoarseType_binary_tropicalAsymDist_le`,
  `Papers.arxiv_2602_24095.depthBoundedCoarseCone_tropicalAsymDist_le`.
- `Papers.arxiv_2602_24095.diffCoarseType_binary_tropicalAsymDist_ge`.

## Source correspondence

- `notes.tex` (`arXiv:2602.24095`, L1081–1289): coarse-type cone $\Gamma$ and `eq:coarsetopology`
  (L1081–1098), max-tropical convexity of $\Gamma$ (L1100–1126), `thm:coarse-type-median`
  (L1130–1134), `lem:upper-bound` (L1138–1179), and `lem:lower-bound` (L1185–1289).

## Formalization Notes

- `notes.tex` L1148 (`lem:upper-bound`): writes $\iota \leq (2n - N + 1)2(\Omega - \omega)$,
  conflating $\iota$ with the full bound; L1178 proves $\iota \leq \binom{N - 1}{2} = n - N + 1$
  (`withinCoarsePairs_le_of_card_two`).
- `notes.tex` L1182: prose remark $d_\Delta(t, t') \geq 2(\eta(t) - \nu(t'))$ fails for general
  non-binary trees (see `Errata.lean`); binary `lem:lower-bound` holds unconditionally.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_24095

open PhylogeneticTree Tropical Tropical.TropicalTorus

/-! ### Coarse-Type Cone $\Gamma$ and Split Characterization -/

section CoarseTypeCone

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The coarse-type cone $\Gamma \subseteq \mathcal{B}(K_N) / \mathbb{R}\mathbf{1}$ consisting of
all tropical torus classes of equidistant phylogenetic trees on `X` with coarse type `P`. -/
noncomputable def coarseTypeCone (P : Finset (Finset X)) : Set (TropicalTorus (TaxonPair X)) :=
  {q | ∃ t : CladeEquidistantTree X, treeVec t = q ∧ t.coarseType = P}

theorem coarseTypeCone_def (P : Finset (Finset X)) :
    coarseTypeCone P = {q | ∃ t : CladeEquidistantTree X, treeVec t = q ∧ t.coarseType = P} := by
      rfl

theorem mem_coarseTypeCone_iff {P : Finset (Finset X)} {q : TropicalTorus (TaxonPair X)} :
    q ∈ coarseTypeCone P ↔ ∃ t : CladeEquidistantTree X, treeVec t = q ∧ t.coarseType = P := Iff.rfl

/-- Every coarse-type cone `coarseTypeCone P` is contained in `bergmanFanKN X`. -/
theorem coarseTypeCone_subset_bergmanFanKN (P : Finset (Finset X)) :
    coarseTypeCone P ⊆ bergmanFanKN X := by
  rintro q ⟨t, rfl, _⟩; rw [bergmanFanKN_def]; exact Set.mem_range_self t

/-- When `2 ≤ Fintype.card X`, `treeVec t` belongs to `coarseTypeCone P` iff `t.coarseType = P`. -/
@[simp] theorem treeVec_mem_coarseTypeCone_iff (hcard : 2 ≤ Fintype.card X)
    (t : CladeEquidistantTree X) (P : Finset (Finset X)) :
    treeVec t ∈ coarseTypeCone P ↔ t.coarseType = P := by
  rw [mem_coarseTypeCone_iff]
  refine ⟨fun ⟨t', ht', hct⟩ ↦ ?_, fun hct ↦ ⟨t, rfl, hct⟩⟩
  obtain ⟨lam, rfl⟩ := (treeVec_eq_iff hcard t' t).mp ht'
  rw [t'.shiftHeight_coarseType, hct]

/-- Distinct coarse types define disjoint cones when `2 ≤ Fintype.card X`. -/
theorem coarseTypeCone_disjoint (hcard : 2 ≤ Fintype.card X)
    {P₁ P₂ : Finset (Finset X)} (hne : P₁ ≠ P₂) :
    Disjoint (coarseTypeCone (X := X) P₁) (coarseTypeCone P₂) := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨t, rfl, rfl⟩ h₂
  exact hne ((treeVec_mem_coarseTypeCone_iff hcard t P₂).mp h₂)

/-- Split characterization of the coarse-type cone (`eq:coarsetopology`): for a partition `π` of
`X` into at least two blocks with `2 ≤ Fintype.card X`, `mk x ∈ coarseTypeCone π.parts` iff
`mk x ∈ bergmanFanKN X` and all cross-block entries equal a constant `c` strictly exceeding every
within-block entry. -/
theorem mem_coarseTypeCone_iff_split (hcard : 2 ≤ Fintype.card X)
    (π : Finpartition (Finset.univ : Finset X)) (hπ : 2 ≤ π.parts.card) (x : TaxonPair X → ℝ) :
    TropicalTorus.mk x ∈ coarseTypeCone π.parts ↔
      TropicalTorus.mk x ∈ bergmanFanKN X ∧ ∃ c : ℝ,
        (∀ A ∈ π.parts, ∀ B ∈ π.parts, A ≠ B →
          ∀ a ∈ A, ∀ b ∈ B, ∀ hab : a ≠ b, x (TaxonPair.mkPair hab) = c) ∧
        (∀ A ∈ π.parts, ∀ a ∈ A, ∀ b ∈ A, ∀ hab : a ≠ b, x (TaxonPair.mkPair hab) < c) := by
  constructor
  · intro hx
    refine ⟨coarseTypeCone_subset_bergmanFanKN π.parts hx, ?_⟩
    obtain ⟨t, ht_vec, ht_ct⟩ := mem_coarseTypeCone_iff.mp hx
    let t₁ := t.shiftHeight (2 * (1 - t.height))
    have ht₁_pos : 0 < t₁.height := by rw [t.shiftHeight_height]; linarith
    have ht₁_ct : t₁.coarseType = π.parts := (t.shiftHeight_coarseType _).trans ht_ct
    have ht₁_vec : treeVec t₁ = TropicalTorus.mk x := (treeVec_shiftHeight t _).trans ht_vec
    obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp (treeVec_def t₁ ▸ ht₁_vec)
    refine ⟨2 * t₁.height - d, fun A hA B hB hAB a ha b hb hab ↦ ?_, fun A hA a ha b hb hab ↦ ?_⟩
    · have hp := hd (TaxonPair.mkPair hab)
      rw [treePairDist_mkPair_of_isThreePoint t₁.treeDist_isThreePoint hab,
        t₁.treeDist_eq_of_mem_coarseType_ne (ht₁_ct ▸ hA) (ht₁_ct ▸ hB) hAB ha hb] at hp
      linarith
    · have hp := hd (TaxonPair.mkPair hab)
      rw [treePairDist_mkPair_of_isThreePoint t₁.treeDist_isThreePoint hab] at hp
      linarith [t₁.treeDist_lt_of_mem_coarseType ht₁_pos (ht₁_ct ▸ hA) ha hb]
  · rintro ⟨hbf, c, hcross, hwithin⟩
    rw [bergmanFanKN_def] at hbf; obtain ⟨t, ht_vec⟩ := hbf
    obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp (treeVec_def t ▸ ht_vec)
    let t₁ := t.shiftHeight (2 - (c + d))
    have hsplit := t₁.eq_coarseType_of_treeDist_split hcard π hπ 1
      (fun A hA a ha b hb ↦ by
        by_cases hab : a = b
        · subst hab; simp
        · have hp := hd (TaxonPair.mkPair hab)
          rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hab] at hp
          rw [t.shiftHeight_treeDist, shiftDist_of_ne _ _ hab]
          linarith [hwithin A hA a ha b hb hab])
      (fun A hA B hB hAB a ha b hb ↦ by
        have hab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp (π.disjoint hA hB hAB) ha (heq ▸ hb)
        have hp := hd (TaxonPair.mkPair hab)
        rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hab] at hp
        rw [t.shiftHeight_treeDist, shiftDist_of_ne _ _ hab]
        linarith [hcross A hA B hB hAB a ha b hb hab])
    exact ⟨t₁, (treeVec_shiftHeight t _).trans ht_vec, hsplit.1.symm⟩

/-- Every coarse-type cone `coarseTypeCone P` is max-tropically convex in
`Tropical.TropicalTorus (TaxonPair X)`. -/
theorem isMaxTropConvex_coarseTypeCone (P : Finset (Finset X)) :
    IsMaxTropConvex (coarseTypeCone (X := X) P) := by
  rw [isMaxTropConvex_iff]; intro x y hx hy a b
  by_cases hcard : 2 ≤ Fintype.card X
  · obtain ⟨t, _, ht_ct⟩ := mem_coarseTypeCone_iff.mp hx
    let π := t.coarseTypePartition hcard
    have hparts : π.parts = P := (t.parts_coarseTypePartition hcard).trans ht_ct
    have hπ : 2 ≤ π.parts.card := by
      rw [t.parts_coarseTypePartition, t.coarseType_def]
      exact t.two_le_card_maxProperSubclades (by rw [Finset.card_univ]; omega)
    rw [← hparts] at hx hy ⊢
    obtain ⟨hx_bf, c_x, hx_cross, hx_within⟩ := (mem_coarseTypeCone_iff_split hcard π hπ x).mp hx
    obtain ⟨hy_bf, c_y, hy_cross, hy_within⟩ := (mem_coarseTypeCone_iff_split hcard π hπ y).mp hy
    refine (mem_coarseTypeCone_iff_split hcard π hπ _).mpr
      ⟨isMaxTropConvex_iff.mp (isMaxTropConvex_bergmanFanKN X) hx_bf hy_bf a b,
        max (c_x + a) (c_y + b), fun A hA B hB hAB u hu v hv huv ↦ ?_, fun A hA u hu v hv huv ↦ ?_⟩
    · rw [hx_cross A hA B hB hAB u hu v hv huv, hy_cross A hA B hB hAB u hu v hv huv]
    · exact max_lt (by linarith [hx_within A hA u hu v hv huv, le_max_left (c_x + a) (c_y + b)])
        (by linarith [hy_within A hA u hu v hv huv, le_max_right (c_x + a) (c_y + b)])
  · have : IsEmpty (TaxonPair X) :=
      not_nonempty_iff.mp fun hne ↦ hcard (TaxonPair.nonempty_iff.mp hne)
    have : Subsingleton (TropicalTorus (TaxonPair X)) :=
      TropicalTorus.subsingleton_of_subsingleton_index
    rwa [Subsingleton.elim (TropicalTorus.mk fun p ↦ max (x p + a) (y p + b)) (TropicalTorus.mk x)]

/-- If a nonempty finite set `S` of equidistant trees all share the same coarse type `P`, their
tropical median consensus tree `Tropical.tropicalMedian S` also has coarse type `P`
(`thm:coarse-type-median`). -/
theorem tropicalMedian_mem_coarseTypeCone {P : Finset (Finset X)}
    {S : Finset (TropicalTorus (TaxonPair X))} (hS : S.Nonempty)
    (hSub : (S : Set (TropicalTorus (TaxonPair X))) ⊆ coarseTypeCone P) :
    tropicalMedian S ∈ coarseTypeCone P :=
  tropConvexHull_subset_of_isMaxTropConvex hSub (isMaxTropConvex_coarseTypeCone P)
    (tropicalMedian_mem_tropConvexHull hS)

end CoarseTypeCone

/-! ### Depth-Bounded Coarse-Type Cones $\Gamma_{[\omega, \Omega]}$ -/

section DepthBoundedCone

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Subset of `coarseTypeCone P` consisting of tropical torus classes of equidistant trees `t`
with `t.coarseType = P`, `ω ≤ t.minInnerDepth`, and `t.maxInnerDepth ≤ Ω`. -/
noncomputable def depthBoundedCoarseCone (P : Finset (Finset X)) (ω Ω : ℝ) :
    Set (TropicalTorus (TaxonPair X)) :=
  {q | ∃ t : CladeEquidistantTree X,
    treeVec t = q ∧ t.coarseType = P ∧ ω ≤ t.minInnerDepth ∧ t.maxInnerDepth ≤ Ω}

theorem depthBoundedCoarseCone_def (P : Finset (Finset X)) (ω Ω : ℝ) :
    depthBoundedCoarseCone P ω Ω = {q | ∃ t : CladeEquidistantTree X,
      treeVec t = q ∧ t.coarseType = P ∧ ω ≤ t.minInnerDepth ∧ t.maxInnerDepth ≤ Ω} := by rfl

theorem mem_depthBoundedCoarseCone_iff {P : Finset (Finset X)} {ω Ω : ℝ}
    {q : TropicalTorus (TaxonPair X)} :
    q ∈ depthBoundedCoarseCone P ω Ω ↔ ∃ t : CladeEquidistantTree X,
      treeVec t = q ∧ t.coarseType = P ∧ ω ≤ t.minInnerDepth ∧ t.maxInnerDepth ≤ Ω := Iff.rfl

/-- Every depth-bounded coarse-type cone is contained in the corresponding coarse-type cone. -/
theorem depthBoundedCoarseCone_subset_coarseTypeCone (P : Finset (Finset X)) (ω Ω : ℝ) :
    depthBoundedCoarseCone P ω Ω ⊆ coarseTypeCone P := by
  rintro q ⟨t, rfl, rfl, _, _⟩; exact ⟨t, rfl, rfl⟩

/-- When `2 ≤ Fintype.card X`, `treeVec t` belongs to `depthBoundedCoarseCone P ω Ω` iff
`t.coarseType = P`, `ω ≤ t.minInnerDepth`, and `t.maxInnerDepth ≤ Ω`. -/
@[simp] theorem treeVec_mem_depthBoundedCoarseCone_iff (hcard : 2 ≤ Fintype.card X)
    (t : CladeEquidistantTree X) (P : Finset (Finset X)) (ω Ω : ℝ) :
    treeVec t ∈ depthBoundedCoarseCone P ω Ω ↔
      t.coarseType = P ∧ ω ≤ t.minInnerDepth ∧ t.maxInnerDepth ≤ Ω := by
  rw [mem_depthBoundedCoarseCone_iff]
  refine ⟨fun ⟨t', ht', hct, hmin, hmax⟩ ↦ ?_, fun ⟨hct, hmin, hmax⟩ ↦ ⟨t, rfl, hct, hmin, hmax⟩⟩
  obtain ⟨lam, rfl⟩ := (treeVec_eq_iff hcard t' t).mp ht'
  rw [t'.shiftHeight_coarseType, t'.shiftHeight_minInnerDepth, t'.shiftHeight_maxInnerDepth]
  exact ⟨hct, hmin, hmax⟩

private lemma nonRootInnerClades_nonempty_of_minInnerDepth_pos {t : CladeEquidistantTree X}
    (hpos : 0 < t.minInnerDepth) : t.nonRootInnerClades.Nonempty := by
  by_contra hemp; rw [t.minInnerDepth_def] at hpos; split_ifs at hpos; exact lt_irrefl 0 hpos

private lemma lca_mem_nonRootInnerClades_of_mem_coarseType (t : CladeEquidistantTree X)
    {A : Finset X} (hA : A ∈ t.coarseType) {a b : X} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    t.lca a b ∈ t.nonRootInnerClades := by
  obtain ⟨hAcl, hAss, _⟩ := CladeEquidistantTree.mem_coarseType.mp hA
  have hsub := t.lca_subset_of_mem hAcl ha hb
  exact CladeEquidistantTree.mem_nonRootInnerClades.mpr ⟨t.lca_mem_clades a b,
    t.one_lt_card_lca_of_ne hab,
    fun huniv ↦ hAss.ne (Finset.eq_univ_of_forall fun x ↦ hsub (huniv ▸ Finset.mem_univ x))⟩

private noncomputable def normPairVec (t : CladeEquidistantTree X) : TaxonPair X → ℝ :=
  treePairDist (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist

private lemma mk_normPairVec (t : CladeEquidistantTree X) :
    TropicalTorus.mk (normPairVec t) = treeVec t := by
  dsimp only [normPairVec]; rw [← treeVec_def, treeVec_shiftHeight]

private lemma normPairVec_cross (t : CladeEquidistantTree X) {A B : Finset X}
    (hA : A ∈ t.coarseType) (hB : B ∈ t.coarseType) (hAB : A ≠ B)
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) (hab : a ≠ b) :
    normPairVec t (TaxonPair.mkPair hab) = 2 * t.maxInnerDepth := by
  let s := t.shiftHeight (2 * (t.maxInnerDepth - t.height))
  change treePairDist s.treeDist (TaxonPair.mkPair hab) = 2 * t.maxInnerDepth
  rw [treePairDist_mkPair_of_isThreePoint s.treeDist_isThreePoint hab]
  exact t.treeDist_shifted_eq_of_mem_coarseType_ne hA hB hAB ha hb

private lemma normPairVec_within (t : CladeEquidistantTree X) {A : Finset X} (hA : A ∈ t.coarseType)
    {a b : X} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    0 ≤ normPairVec t (TaxonPair.mkPair hab) ∧
      normPairVec t (TaxonPair.mkPair hab) ≤ 2 * (t.maxInnerDepth - t.minInnerDepth) := by
  let s := t.shiftHeight (2 * (t.maxInnerDepth - t.height))
  change 0 ≤ treePairDist s.treeDist (TaxonPair.mkPair hab) ∧
    treePairDist s.treeDist (TaxonPair.mkPair hab) ≤ 2 * (t.maxInnerDepth - t.minInnerDepth)
  rw [treePairDist_mkPair_of_isThreePoint s.treeDist_isThreePoint hab, s.treeDist_of_ne hab]
  have hs_ht : s.height = t.maxInnerDepth := by simp only [s, t.shiftHeight_height]; ring
  rw [hs_ht, t.shiftHeight_innerDepth, t.shiftHeight_lca]
  have hlca := lca_mem_nonRootInnerClades_of_mem_coarseType t hA ha hb hab
  exact ⟨by linarith [t.le_maxInnerDepth (t.nonRootInnerClades_subset_innerClades hlca)],
    by linarith [t.minInnerDepth_le hlca]⟩

private lemma pair_rep_bounds_of_mem_depthBounded {P : Finset (Finset X)} {ω Ω : ℝ}
    {x : TaxonPair X → ℝ} {t : CladeEquidistantTree X} (ht_vec : treeVec t = TropicalTorus.mk x)
    (ht_ct : t.coarseType = P) (ht_min : ω ≤ t.minInnerDepth) (ht_max : t.maxInnerDepth ≤ Ω) :
    ∃ d : ℝ,
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∀ u ∈ A, ∀ v ∈ B, ∀ huv : u ≠ v, x (TaxonPair.mkPair huv) = d) ∧
      (∀ A ∈ P, ∀ u ∈ A, ∀ v ∈ A, ∀ huv : u ≠ v,
        d - 2 * Ω ≤ x (TaxonPair.mkPair huv) ∧ x (TaxonPair.mkPair huv) ≤ d - 2 * ω) := by
  obtain ⟨c, hc⟩ := TropicalTorus.mk_eq_mk_iff.mp ((mk_normPairVec t).trans ht_vec)
  refine ⟨2 * t.maxInnerDepth - c, fun A hA B hB hAB u hu v hv h ↦ ?_, fun A hA u hu v hv h ↦ ?_⟩
  · linarith [hc (TaxonPair.mkPair h), normPairVec_cross t (ht_ct ▸ hA) (ht_ct ▸ hB) hAB hu hv h]
  · have hb := normPairVec_within t (ht_ct ▸ hA) hu hv h
    exact ⟨by linarith [hc (TaxonPair.mkPair h)], by linarith [hc (TaxonPair.mkPair h)]⟩

/-- When `0 < ω`, the depth-bounded coarse-type cone `depthBoundedCoarseCone P ω Ω` is
max-tropically convex in `Tropical.TropicalTorus (TaxonPair X)`. -/
theorem isMaxTropConvex_depthBoundedCoarseCone (P : Finset (Finset X)) {ω Ω : ℝ} (hω : 0 < ω) :
    IsMaxTropConvex (depthBoundedCoarseCone (X := X) P ω Ω) := by
  rw [isMaxTropConvex_iff]; intro x y hx hy a b
  obtain ⟨t₁, ht₁_vec, ht₁_ct, ht₁_min, ht₁_max⟩ := mem_depthBoundedCoarseCone_iff.mp hx
  obtain ⟨t₂, ht₂_vec, ht₂_ct, ht₂_min, ht₂_max⟩ := mem_depthBoundedCoarseCone_iff.mp hy
  have hne₁ := nonRootInnerClades_nonempty_of_minInnerDepth_pos (hω.trans_le ht₁_min)
  have hωΩ : ω ≤ Ω := (ht₁_min.trans (t₁.minInnerDepth_le_maxInnerDepth hne₁)).trans ht₁_max
  have hcard3 := CladeEquidistantTree.three_le_card_of_nonRootInnerClades_nonempty hne₁
  obtain ⟨d₁, hd₁_cross, hd₁_within⟩ :=
    pair_rep_bounds_of_mem_depthBounded ht₁_vec ht₁_ct ht₁_min ht₁_max
  obtain ⟨d₂, hd₂_cross, hd₂_within⟩ :=
    pair_rep_bounds_of_mem_depthBounded ht₂_vec ht₂_ct ht₂_min ht₂_max
  let z : TaxonPair X → ℝ := fun p ↦ max (x p + a) (y p + b)
  obtain ⟨tz, htz_vec, htz_ct⟩ := mem_coarseTypeCone_iff.mp
    (isMaxTropConvex_iff.mp (isMaxTropConvex_coarseTypeCone P)
      (depthBoundedCoarseCone_subset_coarseTypeCone P ω Ω hx)
      (depthBoundedCoarseCone_subset_coarseTypeCone P ω Ω hy) a b)
  let sz := tz.shiftHeight (-2 * tz.height)
  have hsz_ht : sz.height = 0 := by rw [tz.shiftHeight_height]; ring
  have hsz_ct : sz.coarseType = P := (tz.shiftHeight_coarseType _).trans htz_ct
  obtain ⟨cz, hcz⟩ :=
    TropicalTorus.mk_eq_mk_iff.mp (treeVec_def sz ▸ (treeVec_shiftHeight tz _).trans htz_vec)
  let c : ℝ := max (d₁ + a) (d₂ + b)
  have hP2 : 2 ≤ P.card := by
    rw [← hsz_ct, sz.coarseType_def]
    exact sz.two_le_card_maxProperSubclades (by rw [Finset.card_univ]; omega)
  obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀⟩ := Finset.one_lt_card.mp hP2
  obtain ⟨u₀, hu₀⟩ := sz.mem_coarseType_nonempty (hsz_ct ▸ hA₀)
  obtain ⟨v₀, hv₀⟩ := sz.mem_coarseType_nonempty (hsz_ct ▸ hB₀)
  have huv₀ : u₀ ≠ v₀ := fun heq ↦ Finset.disjoint_left.mp
    (sz.pairwiseDisjoint_coarseType (hsz_ct ▸ hA₀) (hsz_ct ▸ hB₀) hAB₀) hu₀ (heq ▸ hv₀)
  have hcz_eq : cz = -c := by
    have hp := hcz (TaxonPair.mkPair huv₀)
    rw [treePairDist_mkPair_of_isThreePoint sz.treeDist_isThreePoint huv₀,
      sz.treeDist_eq_of_mem_coarseType_ne (hsz_ct ▸ hA₀) (hsz_ct ▸ hB₀) hAB₀ hu₀ hv₀, hsz_ht,
      hd₁_cross A₀ hA₀ B₀ hB₀ hAB₀ u₀ hu₀ v₀ hv₀ huv₀,
      hd₂_cross A₀ hA₀ B₀ hB₀ hAB₀ u₀ hu₀ v₀ hv₀ huv₀] at hp; linarith
  have hclade : ∀ C ∈ sz.nonRootInnerClades, ω ≤ sz.innerDepth C ∧ sz.innerDepth C ≤ Ω := by
    intro C hC; obtain ⟨hC_cl, hC_card, hC_ne⟩ := CladeEquidistantTree.mem_nonRootInnerClades.mp hC
    obtain ⟨A, hA_max, hCA⟩ := sz.exists_mem_maxProperSubclades_of_ssubset hC_cl
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hC_ne⟩)
    have hA_P : A ∈ P := by rwa [← hsz_ct, sz.coarseType_def]
    obtain ⟨u, huC, v, hvC, huv, hlca⟩ := sz.exists_lca_eq_of_mem_clades hC_cl hC_card
    have hp := hcz (TaxonPair.mkPair huv)
    rw [treePairDist_mkPair_of_isThreePoint sz.treeDist_isThreePoint huv,
      sz.treeDist_of_ne huv, hsz_ht, hlca, hcz_eq] at hp
    have hx_b := hd₁_within A hA_P u (hCA huC) v (hCA hvC) huv
    have hy_b := hd₂_within A hA_P u (hCA huC) v (hCA hvC) huv
    have hz_hi : z (TaxonPair.mkPair huv) ≤ c - 2 * ω := max_le
      (by linarith [le_max_left (d₁ + a) (d₂ + b)]) (by linarith [le_max_right (d₁ + a) (d₂ + b)])
    have hz_lo : c - 2 * Ω ≤ z (TaxonPair.mkPair huv) := (max_choice (d₁ + a) (d₂ + b)).elim
      (fun hm ↦ (by linarith : c - 2 * Ω ≤ x (TaxonPair.mkPair huv) + a).trans (le_max_left _ _))
      (fun hm ↦ (by linarith : c - 2 * Ω ≤ y (TaxonPair.mkPair huv) + b).trans (le_max_right _ _))
    exact ⟨by linarith, by linarith⟩
  have hne_sz : sz.nonRootInnerClades.Nonempty := by
    obtain ⟨C₁, hC₁⟩ := hne₁
    obtain ⟨hC₁_cl, hC₁_card, hC₁_ne⟩ := CladeEquidistantTree.mem_nonRootInnerClades.mp hC₁
    obtain ⟨A₁, hA₁_max, hC₁A₁⟩ := t₁.exists_mem_maxProperSubclades_of_ssubset hC₁_cl
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C₁, hC₁_ne⟩)
    have hA₁_sz : A₁ ∈ sz.coarseType := by rw [hsz_ct, ← ht₁_ct, t₁.coarseType_def]; exact hA₁_max
    obtain ⟨hA₁_cl, hA₁_ss, _⟩ := CladeEquidistantTree.mem_coarseType.mp hA₁_sz
    exact ⟨A₁, CladeEquidistantTree.mem_nonRootInnerClades.mpr
      ⟨hA₁_cl, hC₁_card.trans_le (Finset.card_le_card hC₁A₁), hA₁_ss.ne⟩⟩
  refine ⟨sz, (treeVec_shiftHeight tz _).trans htz_vec, hsz_ct, ?_, ?_⟩
  · rw [sz.minInnerDepth_def]; split_ifs; exact Finset.le_inf' hne_sz _ fun C hC ↦ (hclade C hC).1
  · rw [sz.maxInnerDepth_def]; split_ifs with hinner
    · refine Finset.sup'_le hinner _ fun C hC ↦ ?_
      obtain ⟨hC_cl, hC_card⟩ := CladeEquidistantTree.mem_innerClades.mp hC
      by_cases huniv : C = Finset.univ
      · rw [huniv, sz.depth_univ]; linarith
      · exact (hclade C (CladeEquidistantTree.mem_nonRootInnerClades.mpr ⟨hC_cl, hC_card, huniv⟩)).2
    · linarith

/-- When `0 < ω` and a nonempty finite set `S` is contained in `depthBoundedCoarseCone P ω Ω`,
the tropical median `Tropical.tropicalMedian S` remains in `depthBoundedCoarseCone P ω Ω`. -/
theorem tropicalMedian_mem_depthBoundedCoarseCone {P : Finset (Finset X)} {ω Ω : ℝ} (hω : 0 < ω)
    {S : Finset (TropicalTorus (TaxonPair X))} (hS : S.Nonempty)
    (hSub : (S : Set (TropicalTorus (TaxonPair X))) ⊆ depthBoundedCoarseCone P ω Ω) :
    tropicalMedian S ∈ depthBoundedCoarseCone P ω Ω :=
  tropConvexHull_subset_of_isMaxTropConvex hSub (isMaxTropConvex_depthBoundedCoarseCone P hω)
    (tropicalMedian_mem_tropConvexHull hS)

end DepthBoundedCone

/-! ### Within-Coarse-Type Distance Upper Bounds (`lem:upper-bound`) -/

section UpperBound

/-- Number $\iota = \sum_{A \in P} \binom{|A|}{2}$ of unordered taxon pairs contained within single
blocks of `P`. -/
def withinCoarsePairs {X : Type*} (P : Finset (Finset X)) : ℕ := ∑ A ∈ P, A.card.choose 2

theorem withinCoarsePairs_def {X : Type*} (P : Finset (Finset X)) :
    withinCoarsePairs P = ∑ A ∈ P, A.card.choose 2 := by rfl

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma cast_choose_two (m : ℕ) :
    ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]; ring

private lemma finpartition_sum_card (π : Finpartition (Finset.univ : Finset X)) :
    ∑ A ∈ π.parts, A.card = Fintype.card X := by
  have hu : π.parts.biUnion id = Finset.univ := by rw [← Finset.sup_eq_biUnion]; exact π.sup_parts
  simpa [hu] using
    (Finset.card_biUnion (s := π.parts) (t := id) fun _ hA _ hB hAB ↦ π.disjoint hA hB hAB).symm

/-- For any two-block partition `π` of `X` with `2 ≤ Fintype.card X`, the within-block pair count
`withinCoarsePairs π.parts` is at most `(Fintype.card X - 1).choose 2`, which equals
`Fintype.card (TaxonPair X) - Fintype.card X + 1` in `ℝ`. -/
theorem withinCoarsePairs_le_of_card_two (hcard : 2 ≤ Fintype.card X)
    (π : Finpartition (Finset.univ : Finset X)) (hπ : π.parts.card = 2) :
    withinCoarsePairs π.parts ≤ (Fintype.card X - 1).choose 2 ∧
      (withinCoarsePairs π.parts : ℝ) ≤
        (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1 := by
  obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp hπ
  have ha1 := Finset.card_pos.mpr (π.nonempty_of_mem_parts (hparts ▸ Finset.mem_insert_self A {B}))
  have hb1 := Finset.card_pos.mpr
    (π.nonempty_of_mem_parts (hparts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
  have hsum : A.card + B.card = Fintype.card X := by
    have h := finpartition_sum_card π; rwa [hparts, Finset.sum_pair hAB] at h
  have hw : withinCoarsePairs π.parts = A.card.choose 2 + B.card.choose 2 := by
    rw [withinCoarsePairs_def, hparts, Finset.sum_pair hAB]
  have h1 : 1 ≤ Fintype.card X := by omega
  have hle_nat : A.card.choose 2 + B.card.choose 2 ≤ (Fintype.card X - 1).choose 2 := by
    have hreal : ((A.card.choose 2 : ℕ) : ℝ) + ((B.card.choose 2 : ℕ) : ℝ) ≤
        (((Fintype.card X - 1).choose 2 : ℕ) : ℝ) := by
      rw [cast_choose_two, cast_choose_two, cast_choose_two, Nat.cast_sub h1, ← hsum]; push_cast
      nlinarith [(by exact_mod_cast ha1 : (1 : ℝ) ≤ A.card),
        (by exact_mod_cast hb1 : (1 : ℝ) ≤ B.card)]
    exact_mod_cast hreal
  refine ⟨hw.trans_le hle_nat, ?_⟩
  have hle_r : (withinCoarsePairs π.parts : ℝ) ≤ (((Fintype.card X - 1).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hw.trans_le hle_nat
  rw [TaxonPair.card_taxonPair, cast_choose_two]
  rw [cast_choose_two, Nat.cast_sub h1, Nat.cast_one] at hle_r; linarith

private noncomputable def withinFinset (P : Finset (Finset X)) : Finset (TaxonPair X) := by
  classical exact Finset.univ.filter fun p ↦ ∃ A ∈ P, (p : Finset X) ⊆ A

private lemma mem_withinFinset {P : Finset (Finset X)} {p : TaxonPair X} :
    p ∈ withinFinset P ↔ ∃ A ∈ P, (p : Finset X) ⊆ A := by classical simp [withinFinset]

private lemma mkPair_mem_withinFinset {P : Finset (Finset X)} {a b : X} (hab : a ≠ b) :
    TaxonPair.mkPair hab ∈ withinFinset P ↔ ∃ A ∈ P, a ∈ A ∧ b ∈ A := by
  rw [mem_withinFinset, TaxonPair.mkPair_coe]
  exact ⟨fun ⟨A, hA, hs⟩ ↦ ⟨A, hA, hs (by simp), hs (by simp)⟩,
    fun ⟨A, hA, ha, hb⟩ ↦ ⟨A, hA,
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩⟩⟩

private lemma card_withinFinset (π : Finpartition (Finset.univ : Finset X)) :
    (withinFinset π.parts).card = withinCoarsePairs π.parts := by
  classical
  let S : Finset X → Finset (TaxonPair X) := fun A ↦ Finset.univ.filter fun p ↦ (p : Finset X) ⊆ A
  have hbi : withinFinset π.parts = π.parts.biUnion S := by ext p; simp [mem_withinFinset, S]
  have hdisj : (π.parts : Set (Finset X)).PairwiseDisjoint S := fun A hA B hB hAB ↦
    Finset.disjoint_left.mpr fun p hpA hpB ↦ by
      obtain ⟨a, b, _, rfl⟩ := TaxonPair.exists_eq_mkPair p
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, TaxonPair.mkPair_coe] at hpA hpB
      exact Finset.disjoint_left.mp (π.disjoint hA hB hAB)
        (hpA (Finset.mem_insert_self a {b})) (hpB (Finset.mem_insert_self a {b}))
  rw [hbi, Finset.card_biUnion hdisj, withinCoarsePairs_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.card_powersetCard 2 A]
  refine Finset.card_bij (fun (p : TaxonPair X) _ ↦ (p : Finset X))
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_powersetCard.mpr ⟨hp, p.2⟩
  · obtain ⟨hsA, hscard⟩ := Finset.mem_powersetCard.mp hs
    exact ⟨⟨s, hscard⟩, by simp [S, hsA], rfl⟩

private lemma normPairVec_of_mem_withinFinset (t : CladeEquidistantTree X) {p : TaxonPair X}
    (hp : p ∈ withinFinset t.coarseType) :
    0 ≤ normPairVec t p ∧ normPairVec t p ≤ 2 * (t.maxInnerDepth - t.minInnerDepth) := by
  obtain ⟨a, b, hab, rfl⟩ := TaxonPair.exists_eq_mkPair p
  obtain ⟨A, hA, ha, hb⟩ := (mkPair_mem_withinFinset hab).mp hp
  exact normPairVec_within t hA ha hb hab

private lemma normPairVec_of_not_mem_withinFinset (t : CladeEquidistantTree X)
    (hcard2 : 2 ≤ Fintype.card X) {p : TaxonPair X} (hp : p ∉ withinFinset t.coarseType) :
    normPairVec t p = 2 * t.maxInnerDepth := by
  obtain ⟨a, b, hab, rfl⟩ := TaxonPair.exists_eq_mkPair p
  let π := t.coarseTypePartition hcard2; have hparts := t.parts_coarseTypePartition hcard2
  obtain ⟨A, hA, ha⟩ := π.exists_mem (Finset.mem_univ a)
  obtain ⟨B, hB, hb⟩ := π.exists_mem (Finset.mem_univ b)
  have hAB : A ≠ B := fun h ↦ hp ((mkPair_mem_withinFinset hab).mpr ⟨A, hparts ▸ hA, ha, h ▸ hb⟩)
  exact normPairVec_cross t (hparts ▸ hA) (hparts ▸ hB) hAB ha hb hab

/-- Upper bound on the asymmetric tropical distance between two equidistant trees sharing the same
coarse type (`lem:upper-bound`, general coarse type). -/
theorem sameCoarseType_tropicalAsymDist_le {t t' : CladeEquidistantTree X}
    (hct : t.coarseType = t'.coarseType) {ω Ω : ℝ} (hω : 0 < ω)
    (ht_min : ω ≤ t.minInnerDepth) (ht'_min : ω ≤ t'.minInnerDepth)
    (ht_max : t.maxInnerDepth ≤ Ω) (ht'_max : t'.maxInnerDepth ≤ Ω) :
    tropicalAsymDist (treeVec t) (treeVec t') ≤
      ((Fintype.card (TaxonPair X) : ℝ) + (withinCoarsePairs t.coarseType : ℝ)) *
        (2 * (Ω - ω)) := by
  have hne_t := nonRootInnerClades_nonempty_of_minInnerDepth_pos (hω.trans_le ht_min)
  have hne_t' := nonRootInnerClades_nonempty_of_minInnerDepth_pos (hω.trans_le ht'_min)
  have hcard3 := CladeEquidistantTree.three_le_card_of_nonRootInnerClades_nonempty hne_t
  have hcard2 : 2 ≤ Fintype.card X := by omega
  have : Nonempty (TaxonPair X) := TaxonPair.nonempty_iff.mpr hcard2
  let h := t.maxInnerDepth; let g := t'.maxInnerDepth
  have hωg : ω ≤ g := ht'_min.trans (t'.minInnerDepth_le_maxInnerDepth hne_t')
  let x := normPairVec t; let y := normPairVec t'
  rw [← mk_normPairVec t, ← mk_normPairVec t', tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty]
  let W := withinFinset t.coarseType
  have hW_eq : W = withinFinset t'.coarseType := congrArg withinFinset hct
  have hW_card : W.card = withinCoarsePairs t.coarseType := by
    have hc := card_withinFinset (t.coarseTypePartition hcard2)
    rwa [t.parts_coarseTypePartition hcard2] at hc
  have hWc : (Wᶜ.card : ℝ) =
      (Fintype.card (TaxonPair X) : ℝ) - (withinCoarsePairs t.coarseType : ℝ) := by
    have h1 : (W.card : ℝ) + (Wᶜ.card : ℝ) = (Fintype.card (TaxonPair X) : ℝ) := by
      exact_mod_cast Finset.card_add_card_compl W
    rw [hW_card] at h1; linarith
  have hwithin_xy : ∀ p ∈ W, y p - x p ≤ 2 * (g - ω) ∧ x p - y p ≤ 2 * (h - ω) := fun p hp ↦ by
    have hx_b := normPairVec_of_mem_withinFinset t hp
    have hy_b := normPairVec_of_mem_withinFinset t' (hW_eq ▸ hp); exact ⟨by linarith, by linarith⟩
  have hcross_xy : ∀ p ∈ Wᶜ, y p - x p = 2 * (g - h) ∧ x p - y p ≤ 2 * (h - ω) := fun p hp ↦ by
    have hp' := Finset.mem_compl.mp hp
    have hx_eq := normPairVec_of_not_mem_withinFinset t hcard2 hp'
    have hy_eq := normPairVec_of_not_mem_withinFinset t' hcard2 (hW_eq ▸ hp')
    exact ⟨by linarith, by linarith⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun p ↦ x p - y p) ≤ 2 * (h - ω) :=
    Finset.sup'_le _ _ fun p _ ↦
      if hp : p ∈ W then (hwithin_xy p hp).2 else (hcross_xy p (Finset.mem_compl.mpr hp)).2
  have hsum_W : ∑ p ∈ W, (y p - x p) ≤ (withinCoarsePairs t.coarseType : ℝ) * (2 * (g - ω)) := by
    have := Finset.sum_le_sum fun p hp ↦ (hwithin_xy p hp).1
    rwa [Finset.sum_const, nsmul_eq_mul, hW_card] at this
  have hsum_Wc : ∑ p ∈ Wᶜ, (y p - x p) =
      ((Fintype.card (TaxonPair X) : ℝ) - withinCoarsePairs t.coarseType) * (2 * (g - h)) := by
    rw [Finset.sum_congr rfl fun p hp ↦ (hcross_xy p hp).1, Finset.sum_const, nsmul_eq_mul, hWc]
  have hsup_mul := mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg (Fintype.card (TaxonPair X)))
  rw [← Finset.sum_add_sum_compl W (fun p ↦ y p - x p), hsum_Wc]
  nlinarith [ht_max, ht'_max, (Nat.cast_nonneg (withinCoarsePairs t.coarseType) : (0 : ℝ) ≤ _)]

/-- Upper bound on the asymmetric tropical distance between two equidistant trees sharing a
two-block coarse type (`lem:upper-bound`, two-block case). -/
theorem sameCoarseType_two_parts_tropicalAsymDist_le {t t' : CladeEquidistantTree X}
    (hct : t.coarseType = t'.coarseType) (hparts : t.coarseType.card = 2) {ω Ω : ℝ} (hω : 0 < ω)
    (ht_min : ω ≤ t.minInnerDepth) (ht'_min : ω ≤ t'.minInnerDepth)
    (ht_max : t.maxInnerDepth ≤ Ω) (ht'_max : t'.maxInnerDepth ≤ Ω) :
    tropicalAsymDist (treeVec t) (treeVec t') ≤
      (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) * (2 * (Ω - ω)) := by
  have hne_t := nonRootInnerClades_nonempty_of_minInnerDepth_pos (hω.trans_le ht_min)
  have hωΩ : ω ≤ Ω := (ht_min.trans (t.minInnerDepth_le_maxInnerDepth hne_t)).trans ht_max
  have hcard3 := CladeEquidistantTree.three_le_card_of_nonRootInnerClades_nonempty hne_t
  have hcard2 : 2 ≤ Fintype.card X := by omega
  let π := t.coarseTypePartition hcard2; have hπ := t.parts_coarseTypePartition hcard2
  have hi_le : (withinCoarsePairs t.coarseType : ℝ) ≤
      (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1 := by
    rw [← hπ]; exact (withinCoarsePairs_le_of_card_two hcard2 π (hπ ▸ hparts)).2
  exact (sameCoarseType_tropicalAsymDist_le hct hω ht_min ht'_min ht_max ht'_max).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- Upper bound on the asymmetric tropical distance between two equidistant trees of the same
coarse type when at least one is binary (`lem:upper-bound`, binary case). -/
theorem sameCoarseType_binary_tropicalAsymDist_le {t t' : CladeEquidistantTree X}
    (hct : t.coarseType = t'.coarseType) (hbin : t.IsBinary ∨ t'.IsBinary)
    {ω Ω : ℝ} (hω : 0 < ω) (ht_min : ω ≤ t.minInnerDepth) (ht'_min : ω ≤ t'.minInnerDepth)
    (ht_max : t.maxInnerDepth ≤ Ω) (ht'_max : t'.maxInnerDepth ≤ Ω) :
    tropicalAsymDist (treeVec t) (treeVec t') ≤
      (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) * (2 * (Ω - ω)) := by
  have hne_t := nonRootInnerClades_nonempty_of_minInnerDepth_pos (hω.trans_le ht_min)
  have hcard3 := CladeEquidistantTree.three_le_card_of_nonRootInnerClades_nonempty hne_t
  have hcard2 : 2 ≤ Fintype.card X := by omega
  have hparts : t.coarseType.card = 2 :=
    hbin.elim (fun hb ↦ t.card_coarseType_of_isBinary hb hcard2)
      (fun hb ↦ hct ▸ t'.card_coarseType_of_isBinary hb hcard2)
  exact sameCoarseType_two_parts_tropicalAsymDist_le hct hparts hω ht_min ht'_min ht_max ht'_max

/-- Torus-level distance upper bound on a two-block depth-bounded coarse-type cone
`depthBoundedCoarseCone P ω Ω`. -/
theorem depthBoundedCoarseCone_tropicalAsymDist_le {P : Finset (Finset X)} {ω Ω : ℝ}
    (hP : P.card = 2) (hω : 0 < ω) {q₁ q₂ : TropicalTorus (TaxonPair X)}
    (hq₁ : q₁ ∈ depthBoundedCoarseCone P ω Ω) (hq₂ : q₂ ∈ depthBoundedCoarseCone P ω Ω) :
    tropicalAsymDist q₁ q₂ ≤
      (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) * (2 * (Ω - ω)) := by
  obtain ⟨t₁, rfl, hct₁, hmin₁, hmax₁⟩ := mem_depthBoundedCoarseCone_iff.mp hq₁
  obtain ⟨t₂, rfl, hct₂, hmin₂, hmax₂⟩ := mem_depthBoundedCoarseCone_iff.mp hq₂
  exact sameCoarseType_two_parts_tropicalAsymDist_le (hct₁.trans hct₂.symm)
    (hct₁ ▸ hP) hω hmin₁ hmin₂ hmax₁ hmax₂

end UpperBound

/-! ### Cross-Coarse-Type Distance Lower Bound for Binary Trees (`lem:lower-bound`) -/

section LowerBound

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma two_part_finpartition_unpack (π : Finpartition (Finset.univ : Finset X))
    (hcard : π.parts.card = 2) :
    ∃ A B : Finset X, π.parts = {A, B} ∧ A ≠ B ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = Finset.univ := by
  obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp hcard
  have hA : A ∈ π.parts := hparts ▸ Finset.mem_insert_self A {B}
  have hB : B ∈ π.parts := hparts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
  have hunion : A ∪ B = Finset.univ := by
    have h := π.sup_parts; rwa [hparts, Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq] at h
  exact ⟨A, B, hparts, hAB, π.nonempty_of_mem_parts hA, π.nonempty_of_mem_parts hB,
    π.disjoint hA hB hAB, hunion⟩

private lemma four_way_split_of_diag {π₁ π₂ : Finpartition (Finset.univ : Finset X)}
    {X₁ X₂ W₁ W₂ : Finset X} (hπ₁ : π₁.parts = {X₁, X₂}) (hXne : X₁ ≠ X₂)
    (hXdisj : Disjoint X₁ X₂) (hXcov : X₁ ∪ X₂ = Finset.univ) (hπ₂ : π₂.parts = {W₁, W₂})
    (hWne : W₁ ≠ W₂) (hWdisj : Disjoint W₁ W₂) (hWcov : W₁ ∪ W₂ = Finset.univ)
    (hne : π₁.parts ≠ π₂.parts) (hY₁ : (X₁ ∩ W₁).Nonempty) (hY₂ : (X₂ ∩ W₂).Nonempty) :
    ((withinFinset π₁.parts)ᶜ ∩ withinFinset π₂.parts).Nonempty ∧
      -((Fintype.card X : ℝ) - 2) ^ 2 / 4 ≤
        ((withinFinset π₁.parts).card : ℝ) - ((withinFinset π₂.parts).card : ℝ) := by
  let Y₁ := X₁ ∩ W₁; let Y₂ := X₂ ∩ W₂; let Yp := X₁ ∩ W₂; let Ypp := X₂ ∩ W₁
  have hX₁_eq : X₁ = Y₁ ∪ Yp := by rw [← Finset.inter_union_distrib_left, hWcov, Finset.inter_univ]
  have hX₂_eq : X₂ = Y₂ ∪ Ypp := by
    rw [Finset.union_comm Y₂ Ypp, ← Finset.inter_union_distrib_left, hWcov, Finset.inter_univ]
  have hW₁ : W₁ = Y₁ ∪ Ypp := by rw [← Finset.union_inter_distrib_right, hXcov, Finset.univ_inter]
  have hW₂_eq : W₂ = Y₂ ∪ Yp := by
    rw [Finset.union_comm Y₂ Yp, ← Finset.union_inter_distrib_right, hXcov, Finset.univ_inter]
  have hcX₁ : X₁.card = Y₁.card + Yp.card := by
    rw [hX₁_eq, Finset.card_union_of_disjoint (Disjoint.mono inf_le_right inf_le_right hWdisj)]
  have hcX₂ : X₂.card = Y₂.card + Ypp.card := by
    rw [hX₂_eq, Finset.card_union_of_disjoint (Disjoint.mono inf_le_right inf_le_right hWdisj.symm)]
  have hcW₁ : W₁.card = Y₁.card + Ypp.card := by
    rw [hW₁, Finset.card_union_of_disjoint (Disjoint.mono inf_le_left inf_le_left hXdisj)]
  have hcW₂ : W₂.card = Y₂.card + Yp.card := by
    rw [hW₂_eq, Finset.card_union_of_disjoint (Disjoint.mono inf_le_left inf_le_left hXdisj.symm)]
  have htot : X₁.card + X₂.card = Fintype.card X := by
    rw [← Finset.card_union_of_disjoint hXdisj, hXcov, Finset.card_univ]
  have hN'_pos : 1 ≤ Yp.card + Ypp.card := by
    by_contra h0
    have hp0 : Yp = ∅ := Finset.card_eq_zero.mp (by omega)
    have hpp0 : Ypp = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hne (by rw [hπ₁, hπ₂, hX₁_eq, hW₁, hX₂_eq, hW₂_eq, hp0, hpp0])
  refine ⟨?_, ?_⟩
  · suffices ∃ U ∈ π₁.parts, ∃ V ∈ π₁.parts, U ≠ V ∧ ∃ Wb ∈ π₂.parts,
        (U ∩ Wb).Nonempty ∧ (V ∩ Wb).Nonempty by
      obtain ⟨U, hU, V, hV, hUV, Wb, hWb, ⟨a, ha⟩, ⟨b, hb⟩⟩ := this
      obtain ⟨haU, haW⟩ := Finset.mem_inter.mp ha; obtain ⟨hbV, hbW⟩ := Finset.mem_inter.mp hb
      have hab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp (π₁.disjoint hU hV hUV) haU (heq ▸ hbV)
      refine ⟨TaxonPair.mkPair hab, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr fun hm ↦ ?_,
        (mkPair_mem_withinFinset hab).mpr ⟨Wb, hWb, haW, hbW⟩⟩⟩
      obtain ⟨M, hM, haM, hbM⟩ := (mkPair_mem_withinFinset hab).mp hm
      have hMU : M = U := by
        by_contra hne'; exact Finset.disjoint_left.mp (π₁.disjoint hM hU hne') haM haU
      exact Finset.disjoint_left.mp (π₁.disjoint hU hV hUV) (hMU ▸ hbM) hbV
    by_cases hYpp_ne : Ypp.Nonempty
    · exact ⟨X₁, hπ₁ ▸ Finset.mem_insert_self _ _, X₂,
        hπ₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hXne,
        W₁, hπ₂ ▸ Finset.mem_insert_self _ _, hY₁, hYpp_ne⟩
    · have hYp_ne : Yp.Nonempty := Finset.card_pos.mp (by
        have := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hYpp_ne); omega)
      exact ⟨X₂, hπ₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        X₁, hπ₁ ▸ Finset.mem_insert_self _ _, hXne.symm,
        W₂, hπ₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hY₂, hYp_ne⟩
  · have hW₁_n : (withinFinset π₁.parts).card = X₁.card.choose 2 + X₂.card.choose 2 := by
      rw [card_withinFinset π₁, withinCoarsePairs_def, hπ₁, Finset.sum_pair hXne]
    have hW₂_n : (withinFinset π₂.parts).card = W₁.card.choose 2 + W₂.card.choose 2 := by
      rw [card_withinFinset π₂, withinCoarsePairs_def, hπ₂, Finset.sum_pair hWne]
    have hN : Fintype.card X = Y₁.card + Y₂.card + Yp.card + Ypp.card := by omega
    rw [hW₁_n, hW₂_n, hN]; push_cast
    rw [cast_choose_two, cast_choose_two, cast_choose_two, cast_choose_two, hcX₁, hcX₂, hcW₁, hcW₂]
    push_cast
    nlinarith [(by exact_mod_cast Finset.card_pos.mpr hY₁ : (1 : ℝ) ≤ Y₁.card),
      (by exact_mod_cast Finset.card_pos.mpr hY₂ : (1 : ℝ) ≤ Y₂.card),
      (Nat.cast_nonneg Yp.card : (0 : ℝ) ≤ Yp.card),
      (Nat.cast_nonneg Ypp.card : (0 : ℝ) ≤ Ypp.card),
      sq_nonneg ((Y₁.card : ℝ) + (Y₂.card : ℝ) - 2 - (Yp.card : ℝ) - (Ypp.card : ℝ))]

private lemma four_way_split_bounds {π₁ π₂ : Finpartition (Finset.univ : Finset X)}
    (hc₁ : π₁.parts.card = 2) (hc₂ : π₂.parts.card = 2) (hne : π₁.parts ≠ π₂.parts) :
    ((withinFinset π₁.parts)ᶜ ∩ withinFinset π₂.parts).Nonempty ∧
      -((Fintype.card X : ℝ) - 2) ^ 2 / 4 ≤
        ((withinFinset π₁.parts).card : ℝ) - ((withinFinset π₂.parts).card : ℝ) := by
  obtain ⟨X₁, X₂, hXpair, hXne, hX₁, hX₂, hXdisj, hXcov⟩ := two_part_finpartition_unpack π₁ hc₁
  obtain ⟨Z₁, Z₂, hZpair, hZne, hZ₁, hZ₂, hZdisj, hZcov⟩ := two_part_finpartition_unpack π₂ hc₂
  have split_ne : ∀ {S A B : Finset X}, S.Nonempty → A ∪ B = Finset.univ →
      (S ∩ A).Nonempty ∨ (S ∩ B).Nonempty := fun ⟨x, hx⟩ hcov ↦
    (Finset.mem_union.mp (hcov ▸ Finset.mem_univ x)).imp
      (fun ha ↦ ⟨x, Finset.mem_inter.mpr ⟨hx, ha⟩⟩) (fun hb ↦ ⟨x, Finset.mem_inter.mpr ⟨hx, hb⟩⟩)
  have h_order : ((X₁ ∩ Z₁).Nonempty ∧ (X₂ ∩ Z₂).Nonempty) ∨
      ((X₁ ∩ Z₂).Nonempty ∧ (X₂ ∩ Z₁).Nonempty) := by
    rcases split_ne hX₁ hZcov with h11 | h12 <;> rcases split_ne hX₂ hZcov with h21 | h22
    · exact (split_ne hZ₂ hXcov).elim (fun h ↦ Or.inr ⟨Finset.inter_comm Z₂ X₁ ▸ h, h21⟩)
        (fun h ↦ Or.inl ⟨h11, Finset.inter_comm Z₂ X₂ ▸ h⟩)
    · exact Or.inl ⟨h11, h22⟩
    · exact Or.inr ⟨h12, h21⟩
    · exact (split_ne hZ₁ hXcov).elim (fun h ↦ Or.inl ⟨Finset.inter_comm Z₁ X₁ ▸ h, h22⟩)
        (fun h ↦ Or.inr ⟨h12, Finset.inter_comm Z₁ X₂ ▸ h⟩)
  rcases h_order with ⟨h11, h22⟩ | ⟨h12, h21⟩
  · exact four_way_split_of_diag hXpair hXne hXdisj hXcov hZpair hZne hZdisj hZcov hne h11 h22
  · exact four_way_split_of_diag hXpair hXne hXdisj hXcov (hZpair.trans (Finset.pair_comm Z₁ Z₂))
      hZne.symm hZdisj.symm (by rw [Finset.union_comm, hZcov]) hne h12 h21

private lemma finset_four_way_sum {α : Type*} [Fintype α] [DecidableEq α]
    (W₁ W₂ : Finset α) (f : α → ℝ) :
    ∑ x : α, f x = ∑ x ∈ W₁ᶜ ∩ W₂ᶜ, f x + ∑ x ∈ W₁ ∩ W₂ᶜ, f x +
        ∑ x ∈ W₁ᶜ ∩ W₂, f x + ∑ x ∈ W₁ ∩ W₂, f x ∧
      Fintype.card α = (W₁ᶜ ∩ W₂ᶜ).card + (W₁ ∩ W₂ᶜ).card + (W₁ᶜ ∩ W₂).card + (W₁ ∩ W₂).card ∧
      W₁.card = (W₁ ∩ W₂ᶜ).card + (W₁ ∩ W₂).card ∧ W₂.card = (W₁ᶜ ∩ W₂).card + (W₁ ∩ W₂).card := by
  have sp : ∀ S T : Finset α, Disjoint (S ∩ Tᶜ) (S ∩ T) ∧ (S ∩ Tᶜ) ∪ (S ∩ T) = S ∧
      S.card = (S ∩ Tᶜ).card + (S ∩ T).card := fun S T ↦ by
    have hd : Disjoint (S ∩ Tᶜ) (S ∩ T) := disjoint_compl_left.mono inf_le_right inf_le_right
    have hu : (S ∩ Tᶜ) ∪ (S ∩ T) = S := by ext x; by_cases hx : x ∈ T <;> simp [hx]
    exact ⟨hd, hu, by conv_lhs => rw [← hu]; exact Finset.card_union_of_disjoint hd⟩
  obtain ⟨hd1, hu1, hc1⟩ := sp W₁ W₂; obtain ⟨hd2, hu2, hc2⟩ := sp W₁ᶜ W₂
  obtain ⟨_, _, hc3⟩ := sp W₂ W₁; rw [Finset.inter_comm W₂ W₁ᶜ, Finset.inter_comm W₂ W₁] at hc3
  have hsum : ∑ x : α, f x = ∑ x ∈ W₁ᶜ ∩ W₂ᶜ, f x + ∑ x ∈ W₁ ∩ W₂ᶜ, f x +
      ∑ x ∈ W₁ᶜ ∩ W₂, f x + ∑ x ∈ W₁ ∩ W₂, f x := by
    calc ∑ x : α, f x = ∑ x ∈ W₁, f x + ∑ x ∈ W₁ᶜ, f x := (Finset.sum_add_sum_compl W₁ f).symm
      _ = ∑ x ∈ W₁ ∩ W₂ᶜ ∪ W₁ ∩ W₂, f x + ∑ x ∈ W₁ᶜ ∩ W₂ᶜ ∪ W₁ᶜ ∩ W₂, f x := by rw [hu1, hu2]
      _ = _ := by rw [Finset.sum_union hd1, Finset.sum_union hd2]; ring
  have htot := (Finset.card_add_card_compl W₁).symm
  exact ⟨hsum, by omega, hc1, hc3⟩

/-- Lower bound on the asymmetric tropical distance `d_Δ(t, t')` between two binary equidistant
phylogenetic trees of different coarse types (`lem:lower-bound`). Because `t.maxInnerDepth` cancels
via `A + B + C + D = n`, the upper depth bound `Ω` is required only on `t'`. -/
theorem diffCoarseType_binary_tropicalAsymDist_ge {t t' : CladeEquidistantTree X}
    (ht : t.IsBinary) (ht' : t'.IsBinary) (hne : t.coarseType ≠ t'.coarseType)
    {ω Ω : ℝ} (hω : 0 < ω) (ht_min : ω ≤ t.minInnerDepth) (ht'_min : ω ≤ t'.minInnerDepth)
    (ht'_max : t'.maxInnerDepth ≤ Ω) :
    ω * ((3 - 2 * (Ω / ω)) * (Fintype.card (TaxonPair X) : ℝ) +
        (3 / 2 : ℝ) * (Fintype.card X : ℝ) - 2) ≤
      tropicalAsymDist (treeVec t) (treeVec t') := by
  have hne_t := nonRootInnerClades_nonempty_of_minInnerDepth_pos (hω.trans_le ht_min)
  have hne_t' := nonRootInnerClades_nonempty_of_minInnerDepth_pos (hω.trans_le ht'_min)
  have hcard3 := CladeEquidistantTree.three_le_card_of_nonRootInnerClades_nonempty hne_t
  have hcard2 : 2 ≤ Fintype.card X := by omega
  have : Nonempty (TaxonPair X) := TaxonPair.nonempty_iff.mpr hcard2
  let h := t.maxInnerDepth; let g := t'.maxInnerDepth
  have hωg : ω ≤ g := ht'_min.trans (t'.minInnerDepth_le_maxInnerDepth hne_t')
  let π₁ := t.coarseTypePartition hcard2; let π₂ := t'.coarseTypePartition hcard2
  have hπ₁ := t.parts_coarseTypePartition hcard2; have hπ₂ := t'.parts_coarseTypePartition hcard2
  obtain ⟨⟨p₀, hp₀⟩, hW_diff⟩ := four_way_split_bounds
    (hπ₁ ▸ t.card_coarseType_of_isBinary ht hcard2)
    (hπ₂ ▸ t'.card_coarseType_of_isBinary ht' hcard2) (by rwa [hπ₁, hπ₂])
  let x := normPairVec t; let y := normPairVec t'
  rw [← mk_normPairVec t, ← mk_normPairVec t', tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty]
  let W₁ := withinFinset t.coarseType; let W₂ := withinFinset t'.coarseType
  rw [hπ₁, hπ₂] at hp₀ hW_diff
  obtain ⟨hsum4, hcard4, hW₁_split, hW₂_split⟩ := finset_four_way_sum W₁ W₂ (fun p ↦ y p - x p)
  have sum_lb : ∀ (S : Finset (TaxonPair X)) (v : ℝ), (∀ p ∈ S, v ≤ y p - x p) →
      (S.card : ℝ) * v ≤ ∑ p ∈ S, (y p - x p) := fun S v hv ↦ by
    have := Finset.sum_le_sum hv; rwa [Finset.sum_const, nsmul_eq_mul] at this
  have hx_out : ∀ {p}, p ∉ W₁ → x p = 2 * h := normPairVec_of_not_mem_withinFinset t hcard2
  have hy_out : ∀ {p}, p ∉ W₂ → y p = 2 * g := normPairVec_of_not_mem_withinFinset t' hcard2
  have hx_in : ∀ {p}, p ∈ W₁ → 0 ≤ x p ∧ x p ≤ 2 * (h - t.minInnerDepth) :=
    normPairVec_of_mem_withinFinset t
  have hy_in : ∀ {p}, p ∈ W₂ → 0 ≤ y p ∧ y p ≤ 2 * (g - t'.minInnerDepth) :=
    normPairVec_of_mem_withinFinset t'
  have hsum_A := sum_lb (W₁ᶜ ∩ W₂ᶜ) (2 * g - 2 * h) fun p hp ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp
    linarith [hx_out (Finset.mem_compl.mp h1), hy_out (Finset.mem_compl.mp h2)]
  have hsum_B := sum_lb (W₁ ∩ W₂ᶜ) (2 * g - 2 * h + 2 * ω) fun p hp ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp
    linarith [hx_in h1, hy_out (Finset.mem_compl.mp h2), ht_min]
  have hsum_C := sum_lb (W₁ᶜ ∩ W₂) (-2 * h) fun p hp ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp; linarith [hx_out (Finset.mem_compl.mp h1), hy_in h2]
  have hsum_D := sum_lb (W₁ ∩ W₂) (-2 * h + 2 * ω) fun p hp ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp; linarith [hx_in h1, hy_in h2, ht_min]
  have hp₀_lb : 2 * h - 2 * g + 2 * ω ≤ x p₀ - y p₀ := by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp₀
    linarith [hx_out (Finset.mem_compl.mp h1), hy_in h2, ht'_min]
  let A : ℝ := ((W₁ᶜ ∩ W₂ᶜ).card : ℝ); let B : ℝ := ((W₁ ∩ W₂ᶜ).card : ℝ)
  let C : ℝ := ((W₁ᶜ ∩ W₂).card : ℝ); let D : ℝ := ((W₁ ∩ W₂).card : ℝ)
  let n : ℝ := (Fintype.card (TaxonPair X) : ℝ); let N : ℝ := (Fintype.card X : ℝ)
  have hn_eq : n = A + B + C + D := by dsimp [n, A, B, C, D]; exact_mod_cast hcard4
  have hsup_mul : n * (2 * h - 2 * g + 2 * ω) ≤
      n * Finset.univ.sup' Finset.univ_nonempty (fun p ↦ x p - y p) :=
    mul_le_mul_of_nonneg_left
      (hp₀_lb.trans (Finset.le_sup' (fun p ↦ x p - y p) (Finset.mem_univ p₀))) (by positivity)
  have hBC_ge : -(N - 2) ^ 2 / 4 ≤ B - C := by
    have hBD : B + D = (W₁.card : ℝ) := by dsimp [B, D]; exact_mod_cast hW₁_split.symm
    have hCD : C + D = (W₂.card : ℝ) := by dsimp [C, D]; exact_mod_cast hW₂_split.symm
    linarith [hW_diff]
  have h2n : 2 * n = N * (N - 1) := by
    dsimp [n, N]; rw [TaxonPair.card_taxonPair, cast_choose_two]; ring
  have hstep1 : 2 * g * (A + B - n) + 2 * ω * (B + D + n) ≤
      ∑ p : TaxonPair X, (y p - x p) +
        n * Finset.univ.sup' Finset.univ_nonempty (fun p ↦ x p - y p) := by
    have hid : 2 * g * (A + B - n) + 2 * ω * (B + D + n) = A * (2 * g - 2 * h) +
        B * (2 * g - 2 * h + 2 * ω) + C * (-2 * h) + D * (-2 * h + 2 * ω) +
        n * (2 * h - 2 * g + 2 * ω) := by linear_combination -2 * h * hn_eq
    rw [hsum4]; linarith
  have hstep2 : 2 * ω * (B - C + (2 - Ω / ω) * n) ≤ 2 * g * (A + B - n) + 2 * ω * (B + D + n) := by
    have hgw := mul_le_mul_of_nonneg_right (by linarith : 2 * ω ≤ 2 * g) (by positivity : 0 ≤ A + B)
    have hgΩ : g ≤ (Ω / ω) * ω := by rw [div_mul_cancel₀ Ω hω.ne']; exact ht'_max
    have hgn := mul_le_mul_of_nonneg_right (by linarith : 2 * g ≤ 2 * ((Ω / ω) * ω))
      (by positivity : 0 ≤ n)
    have hid : (2 * g * (A + B - n) + 2 * ω * (B + D + n)) - 2 * ω * (B - C + (2 - Ω / ω) * n) =
        (2 * g * (A + B) - 2 * ω * (A + B)) + (2 * ((Ω / ω) * ω) * n - 2 * g * n) := by
      linear_combination -2 * ω * hn_eq
    linarith
  have hstep3 : ω * ((3 - 2 * (Ω / ω)) * n + (3 / 2 : ℝ) * N - 2) ≤
      2 * ω * (B - C + (2 - Ω / ω) * n) := by
    have hsq : (N - 2) ^ 2 = 2 * n - 3 * N + 4 := by linear_combination -h2n
    have hBC_ge' : -(2 * n - 3 * N + 4) / 4 ≤ B - C := by linarith [hBC_ge, hsq]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hBC_ge' ((2 - Ω / ω) * n))
      (by positivity : 0 ≤ 2 * ω)
    linarith
  exact (hstep3.trans hstep2).trans hstep1

end LowerBound

end Papers.arxiv_2602_24095

end
