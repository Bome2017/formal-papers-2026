module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kilby, Sevvandi Kandanaarachchi,
   Matthew J. Morgan, Amy M. Paten, Mariana Velasque, Andrew C. Warden, Juan P. Molina Ortiz, "A
   Combinatorial Optimisation Approach to Multi-factorial Gap-filling in Genome-scale Metabolic
   Models (GEMs)", arXiv:2604.25233v1, https://arxiv.org/abs/2604.25233v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2604_25233.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Factorial Metabolic Gap-Filling: Taxonomic Reaction Costs

Formalization of the taxonomy-informed reaction plausibility weighting scheme from
Appendix A.1 (`\label{app:tax}`) and Algorithm 2 (`\label{alg:tax}`) of Kilby,
Kandanaarachchi, Morgan, Paten, Velasque, Warden, and Molina Ortiz, *A Combinatorial
Optimisation Approach to Multi-factorial Gap-filling in Genome-scale Metabolic
Models (GEMs)* (`arXiv:2604.25233`).

## Main declarations

- **Reference database & matching counts**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.ReferenceGem`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.matchingSet`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.matchCount`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionMatchCount`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.matchingSet_mono`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.matchCount_mono`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionMatchCount_mono`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionMatchCount_le_matchCount`.
- **Proportions & rank weights**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionProp`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionProp_nonneg`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionProp_le_one`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionProp_mem_Icc`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionProp_pos_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.reactionProp_eq_zero_iff`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankReactionWeight`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankReactionWeight_mem_Icc`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankReactionWeight_lt_upper_of_pos`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankReactionWeight_eq_upper_of_zero`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankReactionWeight_eq_lower_of_all`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankReactionWeight_antitone_prop`.
- **Observed-rank cost & properties**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.observedRanks`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.observedRanks_upward_closed`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCostLiteral`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost_eq_firstObserved`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost_mem_Ico_of_observed`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost_mem_Icc_global`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost_lt_of_finer_match`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost_lt_unobserved`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost_antitone_at_equal_rank`.
- **Biological & rank-collapse witnesses**:
  `Papers.arxiv_2604_25233.MetabolicGapFill.zebrafishTaxonomy`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.arcticFoxTaxonomy`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.salmonTaxonomy`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.redFoxLabradorGem`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.redFox_labrador_taxonomy_witness`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankCollapseGem`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.exists_taxonomicLiteral_rankCollapse`.

## Source correspondence (`main.tex`)

- Appendix A.1 (`\label{app:tax}`): `ReferenceGem`, `matchingSet`, `matchCount`,
  `reactionMatchCount`, `reactionProp`, `rankReactionWeight`, `observedRanks`,
  `taxonomicCost`, `redFoxLabradorGem`, `redFox_labrador_taxonomy_witness`.
- Algorithm 2 (`\label{alg:tax}`): `taxonomicCostLiteral`,
  `exists_taxonomicLiteral_rankCollapse`.
-/

@[expose] public section

namespace Papers.arxiv_2604_25233

namespace MetabolicGapFill

/-! ### Reference GEM databases and taxonomic matching sets -/

/-- A reference genome-scale metabolic model indexed over candidate reaction set `R`,
recording the organism's taxonomic classification and Boolean reaction membership. -/
@[ext]
structure ReferenceGem (R : Type*) where
  /-- Six-rank taxonomic classification of the reference organism. -/
  taxonomy : OrganismTaxonomy
  /-- Boolean indicator of whether reaction `i : R` is present in this reference GEM. -/
  usesReaction : R → Bool

section MatchingSets
variable {κ R : Type*}

/-- Subset `S^k` of reference GEMs in `db` whose organism matches `target` at rank `k`. -/
def matchingSet (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (k : TaxonomicRank) : Finset κ :=
  db.filter fun m ↦ (gem m).taxonomy.matchesAtRank target k = true

lemma matchingSet_def (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (k : TaxonomicRank) :
    matchingSet db gem target k =
      db.filter (fun m ↦ (gem m).taxonomy.matchesAtRank target k = true) := rfl

@[simp, grind =] lemma mem_matchingSet_iff {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k : TaxonomicRank} {m : κ} :
    m ∈ matchingSet db gem target k ↔
      m ∈ db ∧ (gem m).taxonomy.matchesAtRank target k = true := by
  simp [matchingSet_def]

/-- Number `m^k = |S^k|` of reference GEMs in `db` matching `target` at rank `k`. -/
def matchCount (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (k : TaxonomicRank) : ℕ :=
  (matchingSet db gem target k).card

lemma matchCount_def (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (k : TaxonomicRank) :
    matchCount db gem target k = (matchingSet db gem target k).card := rfl

/-- Number `n^k_i` of reference GEMs in `S^k` that use reaction `i`. -/
def reactionMatchCount (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (k : TaxonomicRank) (i : R) : ℕ :=
  ((matchingSet db gem target k).filter fun m ↦ (gem m).usesReaction i = true).card

lemma reactionMatchCount_def (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    reactionMatchCount db gem target k i =
      ((matchingSet db gem target k).filter fun m ↦ (gem m).usesReaction i = true).card := rfl

/-- Matching sets are monotone with respect to broadening taxonomic rank `k`. -/
theorem matchingSet_mono {db : Finset κ} {gem : κ → ReferenceGem R} {target : OrganismTaxonomy}
    {k₁ k₂ : TaxonomicRank} (hk : k₁ ≤ k₂) :
    matchingSet db gem target k₁ ⊆ matchingSet db gem target k₂ := by
  intro m hm
  simp only [mem_matchingSet_iff] at hm ⊢
  exact ⟨hm.1, OrganismTaxonomy.matchesAtRank_mono hk hm.2⟩

/-- Matching GEM counts `m^k` are monotone with respect to broadening taxonomic rank. -/
theorem matchCount_mono {db : Finset κ} {gem : κ → ReferenceGem R} {target : OrganismTaxonomy}
    {k₁ k₂ : TaxonomicRank} (hk : k₁ ≤ k₂) :
    matchCount db gem target k₁ ≤ matchCount db gem target k₂ :=
  Finset.card_le_card (matchingSet_mono hk)

/-- Reaction occurrence counts `n^k_i` are monotone with respect to broadening taxonomic rank. -/
theorem reactionMatchCount_mono {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k₁ k₂ : TaxonomicRank} {i : R} (hk : k₁ ≤ k₂) :
    reactionMatchCount db gem target k₁ i ≤ reactionMatchCount db gem target k₂ i :=
  Finset.card_le_card (Finset.filter_subset_filter _ (matchingSet_mono hk))

/-- Reaction occurrence count `n^k_i` never exceeds total matching count `m^k`. -/
theorem reactionMatchCount_le_matchCount (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    reactionMatchCount db gem target k i ≤ matchCount db gem target k :=
  Finset.card_le_card (Finset.filter_subset _ _)

end MatchingSets

/-! ### Taxonomic reaction proportions and rank-specific weights -/

section ProportionsAndWeights
variable {κ R : Type*}

/-- Proportion `p^k_i = n^k_i / m^k` of rank-`k` matching models using reaction `i`,
explicitly guarded to return `0` when `m^k = 0`. -/
noncomputable def reactionProp (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) : ℝ :=
  if matchCount db gem target k = 0 then 0
  else (reactionMatchCount db gem target k i : ℝ) / (matchCount db gem target k : ℝ)

lemma reactionProp_def (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (k : TaxonomicRank) (i : R) :
    reactionProp db gem target k i =
      if matchCount db gem target k = 0 then 0
      else (reactionMatchCount db gem target k i : ℝ) / (matchCount db gem target k : ℝ) := rfl

@[simp, grind =] lemma reactionProp_of_eq_zero {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k : TaxonomicRank} {i : R}
    (h : matchCount db gem target k = 0) :
    reactionProp db gem target k i = 0 := by
  simp [reactionProp_def, h]

@[simp, grind =] lemma reactionProp_of_pos {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k : TaxonomicRank} {i : R}
    (h : 0 < matchCount db gem target k) :
    reactionProp db gem target k i =
      (reactionMatchCount db gem target k i : ℝ) / (matchCount db gem target k : ℝ) := by
  simp [reactionProp_def, h.ne']

/-- Every taxonomic reaction proportion `p^k_i` is nonnegative. -/
theorem reactionProp_nonneg (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    0 ≤ reactionProp db gem target k i := by
  rcases Nat.eq_zero_or_pos (matchCount db gem target k) with h0 | hPos
  · simp [h0]
  · rw [reactionProp_of_pos hPos]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every taxonomic reaction proportion `p^k_i` is at most `1`. -/
theorem reactionProp_le_one (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    reactionProp db gem target k i ≤ 1 := by
  rcases Nat.eq_zero_or_pos (matchCount db gem target k) with h0 | hPos
  · simp [h0]
  · rw [reactionProp_of_pos hPos]
    exact (div_le_one (Nat.cast_pos.mpr hPos)).mpr
      (by exact_mod_cast reactionMatchCount_le_matchCount db gem target k i)

/-- Every taxonomic reaction proportion `p^k_i` lies in `[0, 1]`. -/
theorem reactionProp_mem_Icc (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    reactionProp db gem target k i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨reactionProp_nonneg db gem target k i, reactionProp_le_one db gem target k i⟩

/-- `p^k_i > 0` if and only if reaction `i` is used by at least one rank-`k` matching model. -/
theorem reactionProp_pos_iff {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k : TaxonomicRank} {i : R} :
    0 < reactionProp db gem target k i ↔ 0 < reactionMatchCount db gem target k i := by
  rcases Nat.eq_zero_or_pos (matchCount db gem target k) with h0 | hPos
  · have hn0 : reactionMatchCount db gem target k i = 0 :=
      Nat.eq_zero_of_le_zero ((reactionMatchCount_le_matchCount db gem target k i).trans_eq h0)
    simp [h0, hn0]
  · rw [reactionProp_of_pos hPos, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hPos)]
    exact Nat.cast_pos

/-- `p^k_i = 0` if and only if no rank-`k` matching model uses reaction `i`. -/
theorem reactionProp_eq_zero_iff {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k : TaxonomicRank} {i : R} :
    reactionProp db gem target k i = 0 ↔ reactionMatchCount db gem target k i = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < reactionProp db gem target k i :=
      reactionProp_pos_iff.mpr (Nat.pos_of_ne_zero hne)
    linarith
  · intro h
    have hnot : ¬ 0 < reactionProp db gem target k i := by
      rw [reactionProp_pos_iff]
      omega
    exact le_antisymm (not_lt.mp hnot) (reactionProp_nonneg db gem target k i)

/-- Rank-specific reaction weight `w^k_i = l_k + (1 - p^k_i) * (u_k - l_k)` linearly interpolating
between `l_k` (when `p^k_i = 1`) and `u_k` (when `p^k_i = 0`). -/
noncomputable def rankReactionWeight (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) : ℝ :=
  rankLowerBound k + (1 - reactionProp db gem target k i) * (rankUpperBound k - rankLowerBound k)

lemma rankReactionWeight_def (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    rankReactionWeight db gem target k i =
      rankLowerBound k +
        (1 - reactionProp db gem target k i) * (rankUpperBound k - rankLowerBound k) := rfl

@[simp, grind =] lemma rankReactionWeight_apply (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    rankReactionWeight db gem target k i =
      rankLowerBound k +
        (1 - reactionProp db gem target k i) * (rankUpperBound k - rankLowerBound k) := rfl

/-- Every rank-specific weight `w^k_i` lies in the closed rank interval `[l_k, u_k]`. -/
theorem rankReactionWeight_mem_Icc (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    rankReactionWeight db gem target k i ∈ Set.Icc (rankLowerBound k) (rankUpperBound k) := by
  have hp := reactionProp_mem_Icc db gem target k i
  have hlt := rankLowerBound_lt_upper k
  rw [Set.mem_Icc, rankReactionWeight_apply]
  constructor <;> nlinarith [hp.1, hp.2]

/-- If reaction `i` occurs in at least one rank-`k` matching model, then `w^k_i < u_k`. -/
theorem rankReactionWeight_lt_upper_of_pos {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k : TaxonomicRank} {i : R}
    (h : 0 < reactionMatchCount db gem target k i) :
    rankReactionWeight db gem target k i < rankUpperBound k := by
  have hp : 0 < reactionProp db gem target k i := reactionProp_pos_iff.mpr h
  have hlt := rankLowerBound_lt_upper k
  rw [rankReactionWeight_apply]
  nlinarith

/-- If no rank-`k` matching model uses reaction `i`, then `w^k_i = u_k`. -/
theorem rankReactionWeight_eq_upper_of_zero {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k : TaxonomicRank} {i : R}
    (h : reactionMatchCount db gem target k i = 0) :
    rankReactionWeight db gem target k i = rankUpperBound k := by
  have hp : reactionProp db gem target k i = 0 := reactionProp_eq_zero_iff.mpr h
  rw [rankReactionWeight_apply, hp]
  ring

/-- If `m^k > 0` and every rank-`k` matching model uses reaction `i`, then `w^k_i = l_k`. -/
theorem rankReactionWeight_eq_lower_of_all {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k : TaxonomicRank} {i : R}
    (hPos : 0 < matchCount db gem target k)
    (hAll : reactionMatchCount db gem target k i = matchCount db gem target k) :
    rankReactionWeight db gem target k i = rankLowerBound k := by
  have hne : (matchCount db gem target k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPos.ne'
  rw [rankReactionWeight_apply, reactionProp_of_pos hPos, hAll, div_self hne]
  ring

/-- Higher taxonomic reaction proportion yields a lower (or equal) rank weight. -/
theorem rankReactionWeight_antitone_prop {κ₁ κ₂ R₁ R₂ : Type*}
    {db₁ : Finset κ₁} {gem₁ : κ₁ → ReferenceGem R₁} {target₁ : OrganismTaxonomy} {i₁ : R₁}
    {db₂ : Finset κ₂} {gem₂ : κ₂ → ReferenceGem R₂} {target₂ : OrganismTaxonomy} {i₂ : R₂}
    {k : TaxonomicRank}
    (h : reactionProp db₁ gem₁ target₁ k i₁ ≤ reactionProp db₂ gem₂ target₂ k i₂) :
    rankReactionWeight db₂ gem₂ target₂ k i₂ ≤ rankReactionWeight db₁ gem₁ target₁ k i₁ := by
  have hlt := rankLowerBound_lt_upper k
  rw [rankReactionWeight_apply, rankReactionWeight_apply]
  nlinarith

end ProportionsAndWeights

/-! ### Observed-rank taxonomic cost and literal minimum comparison -/

section TaxonomicCost
variable {κ R : Type*}

/-- Set of taxonomic ranks at which reaction `i` is actually observed in at least one matching
reference GEM (`n^k_i > 0`). -/
def observedRanks (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (i : R) : Finset TaxonomicRank :=
  Finset.univ.filter fun k ↦ 0 < reactionMatchCount db gem target k i

lemma observedRanks_def (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (i : R) :
    observedRanks db gem target i =
      Finset.univ.filter (fun k ↦ 0 < reactionMatchCount db gem target k i) := rfl

@[simp, grind =] lemma mem_observedRanks_iff {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {i : R} {k : TaxonomicRank} :
    k ∈ observedRanks db gem target i ↔ 0 < reactionMatchCount db gem target k i := by
  simp [observedRanks_def]

/-- Observed rank sets are upward-closed with respect to broadening taxonomic rank `k`. -/
theorem observedRanks_upward_closed {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {i : R} {k₁ k₂ : TaxonomicRank}
    (h : k₁ ∈ observedRanks db gem target i) (hk : k₁ ≤ k₂) :
    k₂ ∈ observedRanks db gem target i := by
  rw [mem_observedRanks_iff] at h ⊢
  exact lt_of_lt_of_le h (reactionMatchCount_mono hk)

/-- Taxonomic plausibility cost `w_i` minimizing `w^k_i` over ranks where reaction `i` is actually
observed, falling back to `rankUpperBound .phylum` (`6250`) when unobserved at all ranks. -/
noncomputable def taxonomicCost (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (i : R) : ℝ :=
  if h : (observedRanks db gem target i).Nonempty then
    ((observedRanks db gem target i).image fun k ↦ rankReactionWeight db gem target k i).min'
      (h.image _)
  else rankUpperBound .phylum

lemma taxonomicCost_def (db : Finset κ) (gem : κ → ReferenceGem R) (target : OrganismTaxonomy)
    (i : R) :
    taxonomicCost db gem target i =
      if h : (observedRanks db gem target i).Nonempty then
        ((observedRanks db gem target i).image fun k ↦ rankReactionWeight db gem target k i).min'
          (h.image _)
      else rankUpperBound .phylum := rfl

@[simp, grind =] lemma taxonomicCost_of_nonempty {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {i : R} (h : (observedRanks db gem target i).Nonempty) :
    taxonomicCost db gem target i =
      ((observedRanks db gem target i).image fun k ↦ rankReactionWeight db gem target k i).min'
        (h.image _) := by
  simp [taxonomicCost_def, h]

@[simp, grind =] lemma taxonomicCost_of_not_nonempty {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {i : R} (h : ¬ (observedRanks db gem target i).Nonempty) :
    taxonomicCost db gem target i = rankUpperBound .phylum := by
  simp [taxonomicCost_def, h]

/-- When `observedRanks db gem target i = ∅`, `taxonomicCost` equals `rankUpperBound .phylum`. -/
theorem taxonomicCost_of_empty {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {i : R} (h : observedRanks db gem target i = ∅) :
    taxonomicCost db gem target i = rankUpperBound .phylum :=
  taxonomicCost_of_not_nonempty (Finset.not_nonempty_iff_eq_empty.mpr h)

/-- Unconditional rank-wise minimum `min_k w^k_i` taken over all six taxonomic ranks. -/
noncomputable def taxonomicCostLiteral (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (i : R) : ℝ :=
  (Finset.univ.image fun k ↦ rankReactionWeight db gem target k i).min'
    (Finset.Nonempty.image ⟨.species, Finset.mem_univ _⟩ _)

lemma taxonomicCostLiteral_def (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (i : R) :
    taxonomicCostLiteral db gem target i =
      (Finset.univ.image fun k ↦ rankReactionWeight db gem target k i).min'
        (Finset.Nonempty.image ⟨.species, Finset.mem_univ _⟩ _) := rfl

/-- `taxonomicCostLiteral` is bounded above by the rank weight at any rank `k`. -/
theorem taxonomicCostLiteral_le (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (k : TaxonomicRank) (i : R) :
    taxonomicCostLiteral db gem target i ≤ rankReactionWeight db gem target k i := by
  rw [taxonomicCostLiteral_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- Whenever a reaction is absent at species rank (`n^{species}_i = 0`), `taxonomicCostLiteral`
collapses to `u_{species} = 2`. -/
theorem taxonomicCostLiteral_eq_two_of_species_zero {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {i : R}
    (h : reactionMatchCount db gem target .species i = 0) :
    taxonomicCostLiteral db gem target i = 2 := by
  have hle : taxonomicCostLiteral db gem target i ≤ 2 := by
    calc
      taxonomicCostLiteral db gem target i
          ≤ rankReactionWeight db gem target .species i :=
            taxonomicCostLiteral_le db gem target .species i
      _ = rankUpperBound .species := rankReactionWeight_eq_upper_of_zero h
      _ = 2 := rankUpperBound_species
  have hge : 2 ≤ taxonomicCostLiteral db gem target i := by
    rw [taxonomicCostLiteral_def, Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rcases eq_or_lt_of_le (TaxonomicRank.species_le k) with rfl | hk
    · rw [rankReactionWeight_eq_upper_of_zero h, rankUpperBound_species]
    · calc
        (2 : ℝ) = rankUpperBound .species := rankUpperBound_species.symm
        _ ≤ rankLowerBound k := rankUpperBound_le_rankLowerBound_of_lt hk
        _ ≤ rankReactionWeight db gem target k i :=
          (rankReactionWeight_mem_Icc db gem target k i).1
  exact le_antisymm hle hge

/-- When `kStar` is the finest observed rank of reaction `i`, `taxonomicCost` equals the
rank-specific weight `w^{kStar}_i`. -/
theorem taxonomicCost_eq_firstObserved {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {kStar : TaxonomicRank} {i : R}
    (hkMem : kStar ∈ observedRanks db gem target i)
    (hkMin : ∀ k ∈ observedRanks db gem target i, kStar ≤ k) :
    taxonomicCost db gem target i = rankReactionWeight db gem target kStar i := by
  have hne : (observedRanks db gem target i).Nonempty := ⟨kStar, hkMem⟩
  rw [taxonomicCost_of_nonempty hne, Finset.min'_eq_iff]
  refine ⟨Finset.mem_image_of_mem _ hkMem, ?_⟩
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
  rcases eq_or_lt_of_le (hkMin k hk) with rfl | hlt
  · exact le_rfl
  · exact le_trans (rankReactionWeight_mem_Icc db gem target kStar i).2
      (le_trans (rankUpperBound_le_rankLowerBound_of_lt hlt)
        (rankReactionWeight_mem_Icc db gem target k i).1)

/-- When `kStar` is the finest observed rank of reaction `i`, `taxonomicCost` lies in the
half-open rank interval `[l_{kStar}, u_{kStar})`. -/
theorem taxonomicCost_mem_Ico_of_observed {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {kStar : TaxonomicRank} {i : R}
    (hkMem : kStar ∈ observedRanks db gem target i)
    (hkMin : ∀ k ∈ observedRanks db gem target i, kStar ≤ k) :
    taxonomicCost db gem target i ∈ Set.Ico (rankLowerBound kStar) (rankUpperBound kStar) := by
  rw [taxonomicCost_eq_firstObserved hkMem hkMin]
  exact ⟨(rankReactionWeight_mem_Icc db gem target kStar i).1,
    rankReactionWeight_lt_upper_of_pos (mem_observedRanks_iff.mp hkMem)⟩

/-- Every taxonomic reaction cost `w_i` lies in `[1, 6250]`. -/
theorem taxonomicCost_mem_Icc_global (db : Finset κ) (gem : κ → ReferenceGem R)
    (target : OrganismTaxonomy) (i : R) :
    taxonomicCost db gem target i ∈ Set.Icc (1 : ℝ) 6250 := by
  by_cases hne : (observedRanks db gem target i).Nonempty
  · let kStar := (observedRanks db gem target i).min' hne
    have hkMem : kStar ∈ observedRanks db gem target i := Finset.min'_mem _ hne
    have hkMin : ∀ k ∈ observedRanks db gem target i, kStar ≤ k :=
      fun k hk ↦ Finset.min'_le _ k hk
    have hIco := taxonomicCost_mem_Ico_of_observed hkMem hkMin
    have hLo : (1 : ℝ) ≤ rankLowerBound kStar := by
      rw [← rankLowerBound_species]
      exact rankLowerBound_mono (TaxonomicRank.species_le kStar)
    have hHi : rankUpperBound kStar ≤ 6250 := by
      rw [← rankUpperBound_phylum]
      exact rankUpperBound_mono (TaxonomicRank.le_phylum kStar)
    exact ⟨le_trans hLo hIco.1, le_trans hIco.2.le hHi⟩
  · simp [hne]

/-- A reaction first observed at a strictly finer taxonomic rank (`k₁ < k₂`) has strictly lower
`taxonomicCost` than one first observed at rank `k₂`. -/
theorem taxonomicCost_lt_of_finer_match {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {k₁ k₂ : TaxonomicRank} {i₁ i₂ : R}
    (hk₁Mem : k₁ ∈ observedRanks db gem target i₁)
    (hk₁Min : ∀ k ∈ observedRanks db gem target i₁, k₁ ≤ k)
    (hk₂Mem : k₂ ∈ observedRanks db gem target i₂)
    (hk₂Min : ∀ k ∈ observedRanks db gem target i₂, k₂ ≤ k)
    (hlt : k₁ < k₂) :
    taxonomicCost db gem target i₁ < taxonomicCost db gem target i₂ := by
  have h₁ := (taxonomicCost_mem_Ico_of_observed hk₁Mem hk₁Min).2
  have h₂ := (taxonomicCost_mem_Ico_of_observed hk₂Mem hk₂Min).1
  exact lt_of_lt_of_le h₁ (le_trans (rankUpperBound_le_rankLowerBound_of_lt hlt) h₂)

/-- Every reaction observed at some rank has strictly lower `taxonomicCost` than an unobserved
reaction (`6250`). -/
theorem taxonomicCost_lt_unobserved {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {i₁ i₂ : R}
    (hObs : (observedRanks db gem target i₁).Nonempty)
    (hUnobs : observedRanks db gem target i₂ = ∅) :
    taxonomicCost db gem target i₁ < taxonomicCost db gem target i₂ := by
  let kStar := (observedRanks db gem target i₁).min' hObs
  have hkMem : kStar ∈ observedRanks db gem target i₁ := Finset.min'_mem _ hObs
  have hkMin : ∀ k ∈ observedRanks db gem target i₁, kStar ≤ k :=
    fun k hk ↦ Finset.min'_le _ k hk
  have h₁ := (taxonomicCost_mem_Ico_of_observed hkMem hkMin).2
  have hHi : rankUpperBound kStar ≤ rankUpperBound .phylum :=
    rankUpperBound_mono (TaxonomicRank.le_phylum kStar)
  rw [taxonomicCost_of_empty hUnobs]
  exact lt_of_lt_of_le h₁ hHi

/-- Among two reactions sharing the same finest observed rank `kStar`, the more frequent reaction
receives the lower (or equal) `taxonomicCost`. -/
theorem taxonomicCost_antitone_at_equal_rank {db : Finset κ} {gem : κ → ReferenceGem R}
    {target : OrganismTaxonomy} {kStar : TaxonomicRank} {i₁ i₂ : R}
    (hk₁Mem : kStar ∈ observedRanks db gem target i₁)
    (hk₁Min : ∀ k ∈ observedRanks db gem target i₁, kStar ≤ k)
    (hk₂Mem : kStar ∈ observedRanks db gem target i₂)
    (hk₂Min : ∀ k ∈ observedRanks db gem target i₂, kStar ≤ k)
    (hProp : reactionProp db gem target kStar i₂ ≤ reactionProp db gem target kStar i₁) :
    taxonomicCost db gem target i₁ ≤ taxonomicCost db gem target i₂ := by
  rw [taxonomicCost_eq_firstObserved hk₁Mem hk₁Min, taxonomicCost_eq_firstObserved hk₂Mem hk₂Min]
  exact rankReactionWeight_antitone_prop hProp

end TaxonomicCost

/-! ### Concrete biological and rank-collapse witnesses -/

/-- Zebrafish (*Danio rerio*) taxonomic classification, sharing only phylum *Chordata*
with `redFoxTaxonomy`. -/
def zebrafishTaxonomy : OrganismTaxonomy :=
  ⟨"rerio", "Danio", "Danionidae", "Cypriniformes", "Actinopteri", "Chordata"⟩

/-- Arctic Fox (*Vulpes lagopus*) taxonomic classification, matching `redFoxTaxonomy`
at genus rank (*Vulpes*) but differing in species. -/
def arcticFoxTaxonomy : OrganismTaxonomy :=
  ⟨"lagopus", "Vulpes", "Canidae", "Carnivora", "Mammalia", "Chordata"⟩

/-- Atlantic Salmon (*Salmo salar*) taxonomic classification, sharing only phylum *Chordata*
with `redFoxTaxonomy`. -/
def salmonTaxonomy : OrganismTaxonomy :=
  ⟨"salar", "Salmo", "Salmonidae", "Salmoniformes", "Actinopteri", "Chordata"⟩

/-- Concrete three-organism `ReferenceGem` database (`0`: Red Fox matching at species,
`1`: Labrador matching at family, `2`: Zebrafish matching at phylum) where reaction `i : Fin 3`
is used by organism `m` whenever `i ≤ m`. -/
def redFoxLabradorGem : Fin 3 → ReferenceGem (Fin 3)
  | 0 => ⟨redFoxTaxonomy, fun i ↦ decide (i ≤ 0)⟩
  | 1 => ⟨labradorTaxonomy, fun i ↦ decide (i ≤ 1)⟩
  | 2 => ⟨zebrafishTaxonomy, fun i ↦ decide (i ≤ 2)⟩

private lemma redFoxLabradorGem_matchingSet_species :
    matchingSet Finset.univ redFoxLabradorGem redFoxTaxonomy .species = {0} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases m <;> simp [redFoxLabradorGem, zebrafishTaxonomy]

private lemma redFoxLabradorGem_matchingSet_genus :
    matchingSet Finset.univ redFoxLabradorGem redFoxTaxonomy .genus = {0} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases m <;> simp [redFoxLabradorGem, zebrafishTaxonomy]

private lemma redFoxLabradorGem_matchingSet_family :
    matchingSet Finset.univ redFoxLabradorGem redFoxTaxonomy .family = {0, 1} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [redFoxLabradorGem, zebrafishTaxonomy]

private lemma redFoxLabradorGem_matchingSet_order :
    matchingSet Finset.univ redFoxLabradorGem redFoxTaxonomy .order = {0, 1} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [redFoxLabradorGem, zebrafishTaxonomy]

private lemma redFoxLabradorGem_matchingSet_classRank :
    matchingSet Finset.univ redFoxLabradorGem redFoxTaxonomy .classRank = {0, 1} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [redFoxLabradorGem, zebrafishTaxonomy]

private lemma redFoxLabradorGem_matchingSet_phylum :
    matchingSet Finset.univ redFoxLabradorGem redFoxTaxonomy .phylum = {0, 1, 2} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [redFoxLabradorGem, zebrafishTaxonomy]

/-- Concrete biological witness targeting `redFoxTaxonomy` on `redFoxLabradorGem`, verifying exact
match counts, reaction counts, reaction proportions, and strict `taxonomicCost` separation across
species (`1`), family (`30`), and phylum (`13750 / 3`) reactions. -/
theorem redFox_labrador_taxonomy_witness :
    matchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .species = 1 ∧
    matchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .family = 2 ∧
    matchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .phylum = 3 ∧
    reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .species 0 = 1 ∧
    reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .genus 1 = 0 ∧
    reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .family 1 = 1 ∧
    reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .classRank 2 = 0 ∧
    reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .phylum 2 = 1 ∧
    reactionProp Finset.univ redFoxLabradorGem redFoxTaxonomy .species 0 = 1 ∧
    reactionProp Finset.univ redFoxLabradorGem redFoxTaxonomy .family 1 = 1 / 2 ∧
    reactionProp Finset.univ redFoxLabradorGem redFoxTaxonomy .phylum 2 = 1 / 3 ∧
    taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 0 = 1 ∧
    taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 1 = 30 ∧
    taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 2 = 13750 / 3 ∧
    taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 0 <
      taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 1 ∧
    taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 1 <
      taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 2 := by
  have hmS : matchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .species = 1 := by
    rw [matchCount_def, redFoxLabradorGem_matchingSet_species]
    decide
  have hmF : matchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .family = 2 := by
    rw [matchCount_def, redFoxLabradorGem_matchingSet_family]
    decide
  have hmP : matchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .phylum = 3 := by
    rw [matchCount_def, redFoxLabradorGem_matchingSet_phylum]
    decide
  have hnS0 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .species 0 = 1 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_species]
    decide
  have hnS1 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .species 1 = 0 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_species]
    decide
  have hnG1 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .genus 1 = 0 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_genus]
    decide
  have hnF1 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .family 1 = 1 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_family]
    decide
  have hnS2 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .species 2 = 0 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_species]
    decide
  have hnG2 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .genus 2 = 0 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_genus]
    decide
  have hnF2 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .family 2 = 0 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_family]
    decide
  have hnO2 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .order 2 = 0 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_order]
    decide
  have hnC2 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .classRank 2 = 0 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_classRank]
    decide
  have hnP2 : reactionMatchCount Finset.univ redFoxLabradorGem redFoxTaxonomy .phylum 2 = 1 := by
    rw [reactionMatchCount_def, redFoxLabradorGem_matchingSet_phylum]
    decide
  have hp0 : reactionProp Finset.univ redFoxLabradorGem redFoxTaxonomy .species 0 = 1 := by
    rw [reactionProp_of_pos (by omega), hnS0, hmS]
    norm_num
  have hp1 : reactionProp Finset.univ redFoxLabradorGem redFoxTaxonomy .family 1 = 1 / 2 := by
    rw [reactionProp_of_pos (by omega), hnF1, hmF]
    norm_num
  have hp2 : reactionProp Finset.univ redFoxLabradorGem redFoxTaxonomy .phylum 2 = 1 / 3 := by
    rw [reactionProp_of_pos (by omega), hnP2, hmP]
    norm_num
  have hc0 : taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 0 = 1 := by
    rw [taxonomicCost_eq_firstObserved (kStar := .species)]
    · simp [rankReactionWeight_apply, hp0]
    · simp [hnS0]
    · intro k _; exact TaxonomicRank.species_le k
  have hc1 : taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 1 = 30 := by
    rw [taxonomicCost_eq_firstObserved (kStar := .family)]
    · simp only [rankReactionWeight_apply, hp1, rankLowerBound_family, rankUpperBound_family]
      norm_num
    · simp [hnF1]
    · intro k hk
      rw [mem_observedRanks_iff] at hk
      cases k with
      | species => omega
      | genus => omega
      | family | order | classRank | phylum => simp [TaxonomicRank.le_iff_toFin]
  have hc2 : taxonomicCost Finset.univ redFoxLabradorGem redFoxTaxonomy 2 = 13750 / 3 := by
    rw [taxonomicCost_eq_firstObserved (kStar := .phylum)]
    · simp only [rankReactionWeight_apply, hp2, rankLowerBound_phylum, rankUpperBound_phylum]
      norm_num
    · simp [hnP2]
    · intro k hk
      rw [mem_observedRanks_iff] at hk
      cases k with
      | species => omega
      | genus => omega
      | family => omega
      | order => omega
      | classRank => omega
      | phylum => exact le_rfl
  refine ⟨hmS, hmF, hmP, hnS0, hnG1, hnF1, hnC2, hnP2, hp0, hp1, hp2, hc0, hc1, hc2, ?_, ?_⟩
  · rw [hc0, hc1]; norm_num
  · rw [hc1, hc2]; norm_num

/-- Concrete four-organism `ReferenceGem` database (`0`: Red Fox using neither reaction,
`1`: Arctic Fox matching at genus and using reaction `1`, `2`–`3`: Zebrafish and Atlantic Salmon
matching at phylum and using reaction `0`) demonstrating rank collapse under
`taxonomicCostLiteral`. -/
def rankCollapseGem : Fin 4 → ReferenceGem (Fin 2)
  | 0 => ⟨redFoxTaxonomy, fun _ ↦ false⟩
  | 1 => ⟨arcticFoxTaxonomy, fun i ↦ decide (i = 1)⟩
  | 2 => ⟨zebrafishTaxonomy, fun i ↦ decide (i = 0)⟩
  | 3 => ⟨salmonTaxonomy, fun i ↦ decide (i = 0)⟩

private lemma rankCollapseGem_matchingSet_species :
    matchingSet Finset.univ rankCollapseGem redFoxTaxonomy .species = {0} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases m <;> simp [rankCollapseGem, arcticFoxTaxonomy, zebrafishTaxonomy, salmonTaxonomy]

private lemma rankCollapseGem_matchingSet_genus :
    matchingSet Finset.univ rankCollapseGem redFoxTaxonomy .genus = {0, 1} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [rankCollapseGem, arcticFoxTaxonomy, zebrafishTaxonomy, salmonTaxonomy]

private lemma rankCollapseGem_matchingSet_family :
    matchingSet Finset.univ rankCollapseGem redFoxTaxonomy .family = {0, 1} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [rankCollapseGem, arcticFoxTaxonomy, zebrafishTaxonomy, salmonTaxonomy]

private lemma rankCollapseGem_matchingSet_order :
    matchingSet Finset.univ rankCollapseGem redFoxTaxonomy .order = {0, 1} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [rankCollapseGem, arcticFoxTaxonomy, zebrafishTaxonomy, salmonTaxonomy]

private lemma rankCollapseGem_matchingSet_classRank :
    matchingSet Finset.univ rankCollapseGem redFoxTaxonomy .classRank = {0, 1} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [rankCollapseGem, arcticFoxTaxonomy, zebrafishTaxonomy, salmonTaxonomy]

private lemma rankCollapseGem_matchingSet_phylum :
    matchingSet Finset.univ rankCollapseGem redFoxTaxonomy .phylum = {0, 1, 2, 3} := by
  ext m
  simp only [mem_matchingSet_iff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases m <;> simp [rankCollapseGem, arcticFoxTaxonomy, zebrafishTaxonomy, salmonTaxonomy]

/-- Rank-collapse witness for unconditional rank-wise minimization: on a reference GEM database
where `0 < matchCount` holds at all six ranks (so no division by zero occurs),
`taxonomicCostLiteral` collapses both a genus-supported reaction (`1`) and a phylum-only reaction
(`0`) to `2` (`u_{species}`), whereas `taxonomicCost` assigns `6 ∈ [2, 10)` and
`3750 ∈ [1250, 6250)`, strictly separating them (`6 < 3750`). -/
theorem exists_taxonomicLiteral_rankCollapse :
    ∃ (κ : Type) (db : Finset κ) (gem : κ → ReferenceGem (Fin 2)),
      (∀ k : TaxonomicRank, 0 < matchCount db gem redFoxTaxonomy k) ∧
      reactionMatchCount db gem redFoxTaxonomy .species 0 = 0 ∧
      reactionMatchCount db gem redFoxTaxonomy .species 1 = 0 ∧
      reactionMatchCount db gem redFoxTaxonomy .genus 1 = 1 ∧
      matchCount db gem redFoxTaxonomy .genus = 2 ∧
      taxonomicCostLiteral db gem redFoxTaxonomy 0 = 2 ∧
      taxonomicCostLiteral db gem redFoxTaxonomy 1 = 2 ∧
      taxonomicCost db gem redFoxTaxonomy 1 = 6 ∧
      taxonomicCost db gem redFoxTaxonomy 0 = 3750 ∧
      taxonomicCost db gem redFoxTaxonomy 1 ∈
        Set.Ico (rankLowerBound .genus) (rankUpperBound .genus) ∧
      taxonomicCost db gem redFoxTaxonomy 0 ∈
        Set.Ico (rankLowerBound .phylum) (rankUpperBound .phylum) ∧
      taxonomicCost db gem redFoxTaxonomy 1 < taxonomicCost db gem redFoxTaxonomy 0 := by
  refine ⟨Fin 4, Finset.univ, rankCollapseGem, ?_⟩
  have hmS : matchCount Finset.univ rankCollapseGem redFoxTaxonomy .species = 1 := by
    rw [matchCount_def, rankCollapseGem_matchingSet_species]
    decide
  have hmG : matchCount Finset.univ rankCollapseGem redFoxTaxonomy .genus = 2 := by
    rw [matchCount_def, rankCollapseGem_matchingSet_genus]
    decide
  have hmP : matchCount Finset.univ rankCollapseGem redFoxTaxonomy .phylum = 4 := by
    rw [matchCount_def, rankCollapseGem_matchingSet_phylum]
    decide
  have hmAll :
      ∀ k : TaxonomicRank, 0 < matchCount Finset.univ rankCollapseGem redFoxTaxonomy k := by
    intro k
    have hle := matchCount_mono (db := Finset.univ) (gem := rankCollapseGem)
      (target := redFoxTaxonomy) (TaxonomicRank.species_le k)
    omega
  have hnS0 : reactionMatchCount Finset.univ rankCollapseGem redFoxTaxonomy .species 0 = 0 := by
    rw [reactionMatchCount_def, rankCollapseGem_matchingSet_species]
    decide
  have hnG0 : reactionMatchCount Finset.univ rankCollapseGem redFoxTaxonomy .genus 0 = 0 := by
    rw [reactionMatchCount_def, rankCollapseGem_matchingSet_genus]
    decide
  have hnF0 : reactionMatchCount Finset.univ rankCollapseGem redFoxTaxonomy .family 0 = 0 := by
    rw [reactionMatchCount_def, rankCollapseGem_matchingSet_family]
    decide
  have hnO0 : reactionMatchCount Finset.univ rankCollapseGem redFoxTaxonomy .order 0 = 0 := by
    rw [reactionMatchCount_def, rankCollapseGem_matchingSet_order]
    decide
  have hnC0 : reactionMatchCount Finset.univ rankCollapseGem redFoxTaxonomy .classRank 0 = 0 := by
    rw [reactionMatchCount_def, rankCollapseGem_matchingSet_classRank]
    decide
  have hnP0 : reactionMatchCount Finset.univ rankCollapseGem redFoxTaxonomy .phylum 0 = 2 := by
    rw [reactionMatchCount_def, rankCollapseGem_matchingSet_phylum]
    decide
  have hnS1 : reactionMatchCount Finset.univ rankCollapseGem redFoxTaxonomy .species 1 = 0 := by
    rw [reactionMatchCount_def, rankCollapseGem_matchingSet_species]
    decide
  have hnG1 : reactionMatchCount Finset.univ rankCollapseGem redFoxTaxonomy .genus 1 = 1 := by
    rw [reactionMatchCount_def, rankCollapseGem_matchingSet_genus]
    decide
  have hp0 : reactionProp Finset.univ rankCollapseGem redFoxTaxonomy .phylum 0 = 1 / 2 := by
    rw [reactionProp_of_pos (by omega), hnP0, hmP]
    norm_num
  have hp1 : reactionProp Finset.univ rankCollapseGem redFoxTaxonomy .genus 1 = 1 / 2 := by
    rw [reactionProp_of_pos (by omega), hnG1, hmG]
    norm_num
  have hc1 : taxonomicCost Finset.univ rankCollapseGem redFoxTaxonomy 1 = 6 := by
    rw [taxonomicCost_eq_firstObserved (kStar := .genus)]
    · simp only [rankReactionWeight_apply, hp1, rankLowerBound_genus, rankUpperBound_genus]
      norm_num
    · simp [hnG1]
    · intro k hk
      rw [mem_observedRanks_iff] at hk
      cases k with
      | species => omega
      | genus | family | order | classRank | phylum => simp [TaxonomicRank.le_iff_toFin]
  have hc0 : taxonomicCost Finset.univ rankCollapseGem redFoxTaxonomy 0 = 3750 := by
    rw [taxonomicCost_eq_firstObserved (kStar := .phylum)]
    · simp only [rankReactionWeight_apply, hp0, rankLowerBound_phylum, rankUpperBound_phylum]
      norm_num
    · simp [hnP0]
    · intro k hk
      rw [mem_observedRanks_iff] at hk
      cases k with
      | species => omega
      | genus => omega
      | family => omega
      | order => omega
      | classRank => omega
      | phylum => exact le_rfl
  refine ⟨hmAll, hnS0, hnS1, hnG1, hmG,
    taxonomicCostLiteral_eq_two_of_species_zero hnS0,
    taxonomicCostLiteral_eq_two_of_species_zero hnS1, hc1, hc0, ?_, ?_, ?_⟩
  · rw [hc1]
    simp only [Set.mem_Ico, rankLowerBound_genus, rankUpperBound_genus]
    norm_num
  · rw [hc0]
    simp only [Set.mem_Ico, rankLowerBound_phylum, rankUpperBound_phylum]
    norm_num
  · rw [hc1, hc0]; norm_num

end MetabolicGapFill

end Papers.arxiv_2604_25233
