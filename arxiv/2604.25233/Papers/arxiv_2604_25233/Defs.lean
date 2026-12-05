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

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Multi-Factorial Metabolic Gap-Filling: Core Definitions

Foundational definitions, algebraic data structures, parameter configurations, and biochemical
examples for Kilby, Kandanaarachchi, Morgan, Paten, Velasque, Warden, and Molina Ortiz,
*A Combinatorial Optimisation Approach to Multi-factorial Gap-filling in Genome-scale Metabolic
Models (GEMs)* (`arXiv:2604.25233`).

## Main declarations

- **Binary availability**: `Papers.arxiv_2604_25233.MetabolicGapFill.boolVec`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.boolAllAvailable`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.isBinaryVec_boolVec`.
- **Networks & media**: `Papers.arxiv_2604_25233.MetabolicGapFill.MetabolicNetwork`,
  `MetabolicNetwork.withTaxCost`, `MetabolicNetwork.withUpperBound`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.MediumCondition`.
- **Taxonomy**: `Papers.arxiv_2604_25233.MetabolicGapFill.TaxonomicRank`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankLowerBound`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.rankUpperBound`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.OrganismTaxonomy`,
  `OrganismTaxonomy.matchesAtRank`, `Papers.arxiv_2604_25233.MetabolicGapFill.redFoxTaxonomy`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.labradorTaxonomy`.
- **Operators & configs**: `Papers.arxiv_2604_25233.MetabolicGapFill.SearchOperator`,
  `SearchOperator.isExclusion`, `Papers.arxiv_2604_25233.MetabolicGapFill.MultiFacConfig`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costErrorConfig`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.errorCostConfig`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.costPlusErrorConfig`.
- **Examples**: `Papers.arxiv_2604_25233.MetabolicGapFill.ChemicalElement`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.abdhStoich`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.abdhElementCount`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.abdh_mass_balanced`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sampleMetNet`,
  `Papers.arxiv_2604_25233.MetabolicGapFill.sampleMetNetMedium`.

## Source correspondence (`main.tex`)

- Sec. 2–4 (`\label{sec:GEMs}`, `\label{sec:gapfill}`, `\label{sec:mfgf}`): `MetabolicNetwork`,
  `MediumCondition`, `boolVec`, `boolAllAvailable`.
- Sec. 6.1, 7 (`\label{sec:ops}`, `\label{tab:params}`, `\label{sec:runenv}`): `SearchOperator`,
  `SearchOperator.isExclusion`, `MultiFacConfig`, `costErrorConfig`, `errorCostConfig`,
  `costPlusErrorConfig`.
- App. A.1, C.1–C.2 (`\label{app:tax}`, `\label{app:basic}`, `\label{tab:metabolites}`,
  `\label{app:metnet}`): `TaxonomicRank`, `rankLowerBound`, `rankUpperBound`, `OrganismTaxonomy`,
  `redFoxTaxonomy`, `labradorTaxonomy`, `ChemicalElement`, `abdhStoich`, `abdhElementCount`,
  `abdh_mass_balanced`, `sampleMetNet`, `sampleMetNetMedium`.
-/

@[expose] public section

namespace Papers.arxiv_2604_25233

namespace MetabolicGapFill

/-! ### Binary reaction availability vectors -/

section BinaryAvailability
variable {R : Type*}

/-- Real-valued `{0, 1}` availability vector induced by a Boolean reaction selection `yHat`. -/
def boolVec (yHat : R → Bool) (i : R) : ℝ := if yHat i then 1 else 0
lemma boolVec_def (yHat : R → Bool) (i : R) : boolVec yHat i = if yHat i then 1 else 0 := rfl
@[simp, grind =] lemma boolVec_apply (yHat : R → Bool) (i : R) :
    boolVec yHat i = if yHat i then 1 else 0 := rfl
/-- When `yHat i = true`, `boolVec yHat i = 1`. -/
theorem boolVec_true {yHat : R → Bool} {i : R} (h : yHat i = true) :
    boolVec yHat i = 1 := by simp [h]
/-- When `yHat i = false`, `boolVec yHat i = 0`. -/
theorem boolVec_false {yHat : R → Bool} {i : R} (h : yHat i = false) :
    boolVec yHat i = 0 := by simp [h]
/-- `boolVec yHat i = 1` if and only if `yHat i = true`. -/
theorem boolVec_eq_one_iff {yHat : R → Bool} {i : R} : boolVec yHat i = 1 ↔ yHat i = true := by
  cases h : yHat i <;> simp [h]
/-- `boolVec yHat i = 0` if and only if `yHat i = false`. -/
theorem boolVec_eq_zero_iff {yHat : R → Bool} {i : R} : boolVec yHat i = 0 ↔ yHat i = false := by
  cases h : yHat i <;> simp [h]
/-- Every entry of `boolVec yHat` is nonnegative. -/
theorem boolVec_nonneg (yHat : R → Bool) (i : R) : 0 ≤ boolVec yHat i := by
  cases h : yHat i <;> simp [h]
/-- Every entry of `boolVec yHat` is at most `1`. -/
theorem boolVec_le_one (yHat : R → Bool) (i : R) : boolVec yHat i ≤ 1 := by
  cases h : yHat i <;> simp [h]
/-- Every Boolean reaction availability vector yields a binary vector in `{0, 1}^R`. -/
theorem isBinaryVec_boolVec (yHat : R → Bool) : Optimization.IsBinaryVec (boolVec yHat) := by
  intro i; rw [boolVec_apply]; exact Optimization.isBinary_ite (yHat i = true)

/-- The all-enabled Boolean reaction selection (`yHat ≡ true`). -/
def boolAllAvailable (R : Type*) : R → Bool := fun _ ↦ true
lemma boolAllAvailable_def (R : Type*) : boolAllAvailable R = fun _ ↦ true := rfl
@[simp, grind =] lemma boolAllAvailable_apply (R : Type*) (i : R) :
    boolAllAvailable R i = true := rfl
/-- Under `boolAllAvailable R`, every reaction has availability `1`. -/
theorem boolVec_boolAllAvailable (i : R) : boolVec (boolAllAvailable R) i = 1 := by simp
/-- Under `boolAllAvailable R`, `boolVec` equals the constant `1` vector. -/
theorem boolVec_boolAllAvailable_eq_one : boolVec (boolAllAvailable R) = (1 : R → ℝ) := by
  ext i; simp

end BinaryAvailability

/-! ### Genome-scale metabolic networks and media conditions -/

/-- A genome-scale metabolic network with metabolites `M` and metabolic reactions `R`.
Biomass production is `none : Option R`, and metabolic reactions are `some i`. -/
@[ext]
structure MetabolicNetwork (M R : Type*) where
  /-- Stoichiometric coefficient `a_{ji}` for metabolite `j : M` and reaction `i : Option R`. -/
  stoich : M → Option R → ℝ
  /-- Upper flux bound `U_i` for metabolic reaction `i : R`. -/
  upperBound : R → ℝ
  /-- Taxonomic plausibility cost `RC_i` for metabolic reaction `i : R`. -/
  taxCost : R → ℝ
  /-- Predicate identifying gene-indicated reactions protected from exclusion. -/
  geneIndicated : R → Prop

namespace MetabolicNetwork
variable {M R : Type*}

/-- Replace the reaction cost vector of a `MetabolicNetwork`. -/
def withTaxCost (net : MetabolicNetwork M R) (c : R → ℝ) : MetabolicNetwork M R :=
  { net with taxCost := c }
lemma withTaxCost_def (net : MetabolicNetwork M R) (c : R → ℝ) :
    net.withTaxCost c = { net with taxCost := c } := rfl
@[simp, grind =] lemma withTaxCost_stoich (net : MetabolicNetwork M R) (c : R → ℝ) :
    (net.withTaxCost c).stoich = net.stoich := rfl
@[simp, grind =] lemma withTaxCost_upperBound (net : MetabolicNetwork M R) (c : R → ℝ) :
    (net.withTaxCost c).upperBound = net.upperBound := rfl
@[simp, grind =] lemma withTaxCost_taxCost (net : MetabolicNetwork M R) (c : R → ℝ) :
    (net.withTaxCost c).taxCost = c := rfl
@[simp, grind =] lemma withTaxCost_geneIndicated (net : MetabolicNetwork M R) (c : R → ℝ) :
    (net.withTaxCost c).geneIndicated = net.geneIndicated := rfl

/-- Replace the reaction flux upper-bound vector of a `MetabolicNetwork`. -/
def withUpperBound (net : MetabolicNetwork M R) (u : R → ℝ) : MetabolicNetwork M R :=
  { net with upperBound := u }
lemma withUpperBound_def (net : MetabolicNetwork M R) (u : R → ℝ) :
    net.withUpperBound u = { net with upperBound := u } := rfl
@[simp, grind =] lemma withUpperBound_stoich (net : MetabolicNetwork M R) (u : R → ℝ) :
    (net.withUpperBound u).stoich = net.stoich := rfl
@[simp, grind =] lemma withUpperBound_upperBound (net : MetabolicNetwork M R) (u : R → ℝ) :
    (net.withUpperBound u).upperBound = u := rfl
@[simp, grind =] lemma withUpperBound_taxCost (net : MetabolicNetwork M R) (u : R → ℝ) :
    (net.withUpperBound u).taxCost = net.taxCost := rfl
@[simp, grind =] lemma withUpperBound_geneIndicated (net : MetabolicNetwork M R) (u : R → ℝ) :
    (net.withUpperBound u).geneIndicated = net.geneIndicated := rfl

end MetabolicNetwork

/-- A single experimental medium condition over metabolite set `M`. -/
@[ext]
structure MediumCondition (M : Type*) where
  /-- Maximum metabolite uptake bound `S_j` for `j : M`. -/
  supply : M → ℝ
  /-- Maximum metabolite secretion bound `D_j` for `j : M`. -/
  demand : M → ℝ
  /-- Empirical growth measurement `G^k`. -/
  growthScore : ℝ
  /-- Parsimonious FBA biomass trade-off parameter `\alpha^k`. -/
  tradeoffAlpha : ℝ

/-! ### Taxonomic hierarchy and rank cost intervals -/

/-- The six bacterial/archaeal taxonomic ranks from most specific (`species`) to broadest
(`phylum`) used in taxonomic reaction-cost calculation. -/
inductive TaxonomicRank
  | species | genus | family | order | classRank | phylum
  deriving DecidableEq, Repr

namespace TaxonomicRank

/-- Index of a taxonomic rank in `Fin 6`, ordered from `species` (`0`) to `phylum` (`5`). -/
def toFin : TaxonomicRank → Fin 6
  | .species => 0 | .genus => 1 | .family => 2
  | .order => 3 | .classRank => 4 | .phylum => 5
@[simp, grind =] lemma toFin_species : toFin .species = 0 := rfl
@[simp, grind =] lemma toFin_genus : toFin .genus = 1 := rfl
@[simp, grind =] lemma toFin_family : toFin .family = 2 := rfl
@[simp, grind =] lemma toFin_order : toFin .order = 3 := rfl
@[simp, grind =] lemma toFin_classRank : toFin .classRank = 4 := rfl
@[simp, grind =] lemma toFin_phylum : toFin .phylum = 5 := rfl

/-- Equivalence between `TaxonomicRank` and `Fin 6`. -/
def equivFin : TaxonomicRank ≃ Fin 6 where
  toFun := toFin
  invFun | 0 => .species | 1 => .genus | 2 => .family | 3 => .order | 4 => .classRank | 5 => .phylum
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl
@[simp, grind =] lemma equivFin_apply (k : TaxonomicRank) : equivFin k = k.toFin := rfl
/-- `TaxonomicRank.toFin` is injective. -/
theorem toFin_injective : Function.Injective toFin := equivFin.injective
/-- Finite type instance on `TaxonomicRank` (cardinality `6`). -/
instance : Fintype TaxonomicRank := Fintype.ofEquiv (Fin 6) equivFin.symm
/-- There are exactly six taxonomic ranks. -/
theorem card_taxonomicRank : Fintype.card TaxonomicRank = 6 := by simp [Fintype.card_congr equivFin]
/-- Linear order on `TaxonomicRank` from most specific (`species`) to broadest (`phylum`). -/
instance : LinearOrder TaxonomicRank := LinearOrder.lift' toFin toFin_injective
/-- Order characterization via `toFin`. -/
theorem le_iff_toFin {k₁ k₂ : TaxonomicRank} : k₁ ≤ k₂ ↔ k₁.toFin ≤ k₂.toFin := Iff.rfl
/-- Strict order characterization via `toFin`. -/
theorem lt_iff_toFin {k₁ k₂ : TaxonomicRank} : k₁ < k₂ ↔ k₁.toFin < k₂.toFin := Iff.rfl
@[simp] lemma species_le (k : TaxonomicRank) : .species ≤ k := by cases k <;> simp [le_iff_toFin]
@[simp] lemma le_phylum (k : TaxonomicRank) : k ≤ .phylum := by cases k <;> simp [le_iff_toFin]
@[simp] lemma species_lt_genus : TaxonomicRank.species < .genus := by simp [lt_iff_toFin]
@[simp] lemma genus_lt_family : TaxonomicRank.genus < .family := by simp [lt_iff_toFin]
@[simp] lemma family_lt_order : TaxonomicRank.family < .order := by simp [lt_iff_toFin]
@[simp] lemma order_lt_classRank : TaxonomicRank.order < .classRank := by simp [lt_iff_toFin]
@[simp] lemma classRank_lt_phylum : TaxonomicRank.classRank < .phylum := by simp [lt_iff_toFin]
end TaxonomicRank

/-- Lower cost bound `l_k` at taxonomic rank `k`. -/
def rankLowerBound : TaxonomicRank → ℝ
  | .species => 1 | .genus => 2 | .family => 10
  | .order => 50 | .classRank => 250 | .phylum => 1250
@[simp, grind =] lemma rankLowerBound_species : rankLowerBound .species = 1 := rfl
@[simp, grind =] lemma rankLowerBound_genus : rankLowerBound .genus = 2 := rfl
@[simp, grind =] lemma rankLowerBound_family : rankLowerBound .family = 10 := rfl
@[simp, grind =] lemma rankLowerBound_order : rankLowerBound .order = 50 := rfl
@[simp, grind =] lemma rankLowerBound_classRank : rankLowerBound .classRank = 250 := rfl
@[simp, grind =] lemma rankLowerBound_phylum : rankLowerBound .phylum = 1250 := rfl

/-- Upper cost bound `u_k` at taxonomic rank `k`. -/
def rankUpperBound : TaxonomicRank → ℝ
  | .species => 2 | .genus => 10 | .family => 50
  | .order => 250 | .classRank => 1250 | .phylum => 6250
@[simp, grind =] lemma rankUpperBound_species : rankUpperBound .species = 2 := rfl
@[simp, grind =] lemma rankUpperBound_genus : rankUpperBound .genus = 10 := rfl
@[simp, grind =] lemma rankUpperBound_family : rankUpperBound .family = 50 := rfl
@[simp, grind =] lemma rankUpperBound_order : rankUpperBound .order = 250 := rfl
@[simp, grind =] lemma rankUpperBound_classRank : rankUpperBound .classRank = 1250 := rfl
@[simp, grind =] lemma rankUpperBound_phylum : rankUpperBound .phylum = 6250 := rfl

/-- Every taxonomic rank has a strictly positive lower cost bound. -/
theorem rankLowerBound_pos (k : TaxonomicRank) : 0 < rankLowerBound k := by cases k <;> norm_num
/-- At every taxonomic rank, `l_k < u_k`. -/
theorem rankLowerBound_lt_upper (k : TaxonomicRank) : rankLowerBound k < rankUpperBound k := by
  cases k <;> norm_num
/-- Rank cost intervals are adjacent and non-overlapping: `k₁ < k₂ → u_{k₁} ≤ l_{k₂}`. -/
theorem rankUpperBound_le_rankLowerBound_of_lt {k₁ k₂ : TaxonomicRank} (h : k₁ < k₂) :
    rankUpperBound k₁ ≤ rankLowerBound k₂ := by
  rw [TaxonomicRank.lt_iff_toFin] at h; cases k₁ <;> cases k₂ <;> simp at h <;> norm_num
/-- `rankLowerBound` is monotone with respect to taxonomic rank. -/
theorem rankLowerBound_mono : Monotone rankLowerBound := by
  intro k₁ k₂ h; rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_trans (rankLowerBound_lt_upper k₁).le (rankUpperBound_le_rankLowerBound_of_lt hlt)
/-- `rankUpperBound` is monotone with respect to taxonomic rank. -/
theorem rankUpperBound_mono : Monotone rankUpperBound := by
  intro k₁ k₂ h; rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_trans (rankUpperBound_le_rankLowerBound_of_lt hlt) (rankLowerBound_lt_upper k₂).le
/-- Closed-form formula `u_k = 2 · 5^(k.toFin.val)`. -/
theorem rankUpperBound_eq (k : TaxonomicRank) : rankUpperBound k = 2 * (5 : ℝ) ^ k.toFin.val := by
  cases k <;> norm_num
/-- Every taxonomic rank has strictly positive cost span `u_k - l_k > 0`. -/
theorem rankSpan_pos (k : TaxonomicRank) : 0 < rankUpperBound k - rankLowerBound k :=
  sub_pos.mpr (rankLowerBound_lt_upper k)
/-- At species rank, `u_species - l_species = 1`. -/
theorem rankSpan_species : rankUpperBound .species - rankLowerBound .species = 1 := by norm_num
/-- Above species rank (`species < k`), `u_k - l_k = 8 · 5^(k.toFin.val - 1)`. -/
theorem rankSpan_of_species_lt {k : TaxonomicRank} (hk : TaxonomicRank.species < k) :
    rankUpperBound k - rankLowerBound k = 8 * (5 : ℝ) ^ (k.toFin.val - 1) := by
  cases k; · simp at hk
  all_goals norm_num

/-- Six-rank bacterial/archaeal taxonomic classification of an organism. -/
@[ext]
structure OrganismTaxonomy where
  /-- Species name. -/
  species : String
  /-- Genus name. -/
  genus : String
  /-- Family name. -/
  family : String
  /-- Order name. -/
  order : String
  /-- Class name. -/
  className : String
  /-- Phylum name. -/
  phylum : String

namespace OrganismTaxonomy

/-- Hierarchical taxonomic match at rank `k`: requires agreement at `k` and all broader ranks
up to `phylum`. -/
def matchesAtRank (t₁ t₂ : OrganismTaxonomy) : TaxonomicRank → Bool
  | .phylum => decide (t₁.phylum = t₂.phylum)
  | .classRank => decide (t₁.className = t₂.className) && decide (t₁.phylum = t₂.phylum)
  | .order => decide (t₁.order = t₂.order) && decide (t₁.className = t₂.className) &&
      decide (t₁.phylum = t₂.phylum)
  | .family => decide (t₁.family = t₂.family) && decide (t₁.order = t₂.order) &&
      decide (t₁.className = t₂.className) && decide (t₁.phylum = t₂.phylum)
  | .genus => decide (t₁.genus = t₂.genus) && decide (t₁.family = t₂.family) &&
      decide (t₁.order = t₂.order) && decide (t₁.className = t₂.className) &&
      decide (t₁.phylum = t₂.phylum)
  | .species => decide (t₁.species = t₂.species) && decide (t₁.genus = t₂.genus) &&
      decide (t₁.family = t₂.family) && decide (t₁.order = t₂.order) &&
      decide (t₁.className = t₂.className) && decide (t₁.phylum = t₂.phylum)
@[simp, grind =] lemma matchesAtRank_phylum (t₁ t₂ : OrganismTaxonomy) :
    t₁.matchesAtRank t₂ .phylum = decide (t₁.phylum = t₂.phylum) := rfl
@[simp, grind =] lemma matchesAtRank_classRank (t₁ t₂ : OrganismTaxonomy) :
    t₁.matchesAtRank t₂ .classRank =
      (decide (t₁.className = t₂.className) && decide (t₁.phylum = t₂.phylum)) := rfl
@[simp, grind =] lemma matchesAtRank_order (t₁ t₂ : OrganismTaxonomy) :
    t₁.matchesAtRank t₂ .order = (decide (t₁.order = t₂.order) &&
      decide (t₁.className = t₂.className) && decide (t₁.phylum = t₂.phylum)) := rfl
@[simp, grind =] lemma matchesAtRank_family (t₁ t₂ : OrganismTaxonomy) :
    t₁.matchesAtRank t₂ .family = (decide (t₁.family = t₂.family) &&
      decide (t₁.order = t₂.order) && decide (t₁.className = t₂.className) &&
      decide (t₁.phylum = t₂.phylum)) := rfl
@[simp, grind =] lemma matchesAtRank_genus (t₁ t₂ : OrganismTaxonomy) :
    t₁.matchesAtRank t₂ .genus = (decide (t₁.genus = t₂.genus) &&
      decide (t₁.family = t₂.family) && decide (t₁.order = t₂.order) &&
      decide (t₁.className = t₂.className) && decide (t₁.phylum = t₂.phylum)) := rfl
@[simp, grind =] lemma matchesAtRank_species (t₁ t₂ : OrganismTaxonomy) :
    t₁.matchesAtRank t₂ .species = (decide (t₁.species = t₂.species) &&
      decide (t₁.genus = t₂.genus) && decide (t₁.family = t₂.family) &&
      decide (t₁.order = t₂.order) && decide (t₁.className = t₂.className) &&
      decide (t₁.phylum = t₂.phylum)) := rfl

/-- Every organism taxonomy matches itself at every rank. -/
theorem matchesAtRank_refl (t : OrganismTaxonomy) (k : TaxonomicRank) :
    t.matchesAtRank t k = true := by cases k <;> simp
/-- Taxonomic matching is symmetric as a Boolean predicate. -/
theorem matchesAtRank_comm (t₁ t₂ : OrganismTaxonomy) (k : TaxonomicRank) :
    t₁.matchesAtRank t₂ k = t₂.matchesAtRank t₁ k := by cases k <;> simp [eq_comm]
/-- Taxonomic matching is symmetric. -/
theorem matchesAtRank_symm {t₁ t₂ : OrganismTaxonomy} {k : TaxonomicRank}
    (h : t₁.matchesAtRank t₂ k = true) : t₂.matchesAtRank t₁ k = true := by rwa [matchesAtRank_comm]
/-- Taxonomic matching is transitive. -/
theorem matchesAtRank_trans {t₁ t₂ t₃ : OrganismTaxonomy} {k : TaxonomicRank}
    (h₁₂ : t₁.matchesAtRank t₂ k = true) (h₂₃ : t₂.matchesAtRank t₃ k = true) :
    t₁.matchesAtRank t₃ k = true := by cases k <;> simp_all
/-- Matching at a specific rank `k` implies matching at every broader rank `k' ≥ k`. -/
theorem matchesAtRank_mono {t₁ t₂ : OrganismTaxonomy} {k k' : TaxonomicRank}
    (hkk' : k ≤ k') (h : t₁.matchesAtRank t₂ k = true) : t₁.matchesAtRank t₂ k' = true := by
  rw [TaxonomicRank.le_iff_toFin] at hkk'; cases k <;> cases k' <;> simp at hkk' <;> simp_all
end OrganismTaxonomy

/-- Red Fox (*Vulpes vulpes*) taxonomic classification. -/
def redFoxTaxonomy : OrganismTaxonomy :=
  ⟨"vulpes", "Vulpes", "Canidae", "Carnivora", "Mammalia", "Chordata"⟩
@[simp, grind =] lemma redFoxTaxonomy_species : redFoxTaxonomy.species = "vulpes" := rfl
@[simp, grind =] lemma redFoxTaxonomy_genus : redFoxTaxonomy.genus = "Vulpes" := rfl
@[simp, grind =] lemma redFoxTaxonomy_family : redFoxTaxonomy.family = "Canidae" := rfl
@[simp, grind =] lemma redFoxTaxonomy_order : redFoxTaxonomy.order = "Carnivora" := rfl
@[simp, grind =] lemma redFoxTaxonomy_className : redFoxTaxonomy.className = "Mammalia" := rfl
@[simp, grind =] lemma redFoxTaxonomy_phylum : redFoxTaxonomy.phylum = "Chordata" := rfl
/-- Domestic Labrador (*Canis lupus*) taxonomic classification. -/
def labradorTaxonomy : OrganismTaxonomy :=
  ⟨"lupus", "Canis", "Canidae", "Carnivora", "Mammalia", "Chordata"⟩
@[simp, grind =] lemma labradorTaxonomy_species : labradorTaxonomy.species = "lupus" := rfl
@[simp, grind =] lemma labradorTaxonomy_genus : labradorTaxonomy.genus = "Canis" := rfl
@[simp, grind =] lemma labradorTaxonomy_family : labradorTaxonomy.family = "Canidae" := rfl
@[simp, grind =] lemma labradorTaxonomy_order : labradorTaxonomy.order = "Carnivora" := rfl
@[simp, grind =] lemma labradorTaxonomy_className : labradorTaxonomy.className = "Mammalia" := rfl
@[simp, grind =] lemma labradorTaxonomy_phylum : labradorTaxonomy.phylum = "Chordata" := rfl
/-- Labrador matches Red Fox at family rank (*Canidae*). -/
theorem labrador_matches_redFox_family :
    labradorTaxonomy.matchesAtRank redFoxTaxonomy .family = true := by simp
/-- Labrador does not match Red Fox at genus rank (*Canis* vs. *Vulpes*). -/
theorem labrador_not_matches_redFox_genus :
    labradorTaxonomy.matchesAtRank redFoxTaxonomy .genus = false := by simp

/-! ### ALNS search operators and MultiFac configuration parameters -/

/-- The nine Adaptive Large Neighbourhood Search (ALNS) reaction-selection operators. -/
inductive SearchOperator
  | excludeByCost | excludeByFlux | excludeByCostFlux | excludeOversVsUnders | excludeRandom
  | addByCost | addRandom | makeUnit | excludeRunaway
  deriving DecidableEq, Repr

namespace SearchOperator

/-- Equivalence between `SearchOperator` and `Fin 9`. -/
def equivFin : SearchOperator ≃ Fin 9 where
  toFun
    | .excludeByCost => 0 | .excludeByFlux => 1 | .excludeByCostFlux => 2
    | .excludeOversVsUnders => 3 | .excludeRandom => 4 | .addByCost => 5
    | .addRandom => 6 | .makeUnit => 7 | .excludeRunaway => 8
  invFun
    | 0 => .excludeByCost | 1 => .excludeByFlux | 2 => .excludeByCostFlux
    | 3 => .excludeOversVsUnders | 4 => .excludeRandom | 5 => .addByCost
    | 6 => .addRandom | 7 => .makeUnit | 8 => .excludeRunaway
  left_inv op := by cases op <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Finite type instance on `SearchOperator` (cardinality `9`). -/
instance : Fintype SearchOperator := Fintype.ofEquiv (Fin 9) equivFin.symm
/-- There are nine ALNS search operators. -/
theorem card_searchOperator : Fintype.card SearchOperator = 9 := by
  simp [Fintype.card_congr equivFin]

/-- Returns `true` for operators that directly exclude a reaction (`\hat{y}_i ← 0`). -/
def isExclusion : SearchOperator → Bool
  | .excludeByCost | .excludeByFlux | .excludeByCostFlux
  | .excludeOversVsUnders | .excludeRandom | .excludeRunaway => true
  | .addByCost | .addRandom | .makeUnit => false
@[simp, grind =] lemma isExclusion_excludeByCost : isExclusion .excludeByCost = true := rfl
@[simp, grind =] lemma isExclusion_excludeByFlux : isExclusion .excludeByFlux = true := rfl
@[simp, grind =] lemma isExclusion_excludeByCostFlux : isExclusion .excludeByCostFlux = true := rfl
@[simp, grind =]
lemma isExclusion_excludeOversVsUnders : isExclusion .excludeOversVsUnders = true := rfl
@[simp, grind =] lemma isExclusion_excludeRandom : isExclusion .excludeRandom = true := rfl
@[simp, grind =] lemma isExclusion_addByCost : isExclusion .addByCost = false := rfl
@[simp, grind =] lemma isExclusion_addRandom : isExclusion .addRandom = false := rfl
@[simp, grind =] lemma isExclusion_makeUnit : isExclusion .makeUnit = false := rfl
@[simp, grind =] lemma isExclusion_excludeRunaway : isExclusion .excludeRunaway = true := rfl
end SearchOperator

/-- Objective weights, adaptive rewards, thresholds, and tabu tenures for MultiFac. -/
@[ext]
structure MultiFacConfig where
  /-- Weight `\beta_C` on normalized reaction cost `C(x)`. -/
  betaC : ℝ
  /-- Weight `\beta_{GME}` on growth match error `GME(x)`. -/
  betaGME : ℝ
  /-- Weight `\beta_\tau` on transformed rank correlation `\tau'(x)`. -/
  betaTau : ℝ
  /-- Weight `\beta_E` on root mean square biomass error `E(x)`. -/
  betaE : ℝ
  /-- Adaptive score reward `\gamma_1` for a new best-so-far GEM. -/
  gamma1 : ℝ
  /-- Adaptive score reward `\gamma_2` for an incumbent update. -/
  gamma2 : ℝ
  /-- Adaptive score reward `\gamma_3` for Pareto archive membership. -/
  gamma3 : ℝ
  /-- Learning rate `\sigma` for periodic operator probability updates. -/
  sigma : ℝ
  /-- Biomass threshold separating predicted growth from no-growth. -/
  growthThresh : ℝ
  /-- Empirical growth-score threshold separating observed growth from no-growth. -/
  obsGrowthThresh : ℝ
  /-- Simulated annealing / similarity acceptance tolerance. -/
  saTol : ℝ
  /-- Tabu tenure `T_{\mathrm{fail}}` when growth match error increases. -/
  tenureFail : ℕ
  /-- Tabu tenure `T_{\mathrm{worse}}` when overall objective worsens. -/
  tenureWorse : ℕ
  /-- Tabu tenure `T_{\mathrm{incumb}}` when accepted as incumbent. -/
  tenureIncumb : ℕ

/-- Standard parameter configuration parameterized by cost weight `betaC` and `betaE`. -/
noncomputable def mkMultiFacConfig (betaC betaE : ℝ) : MultiFacConfig :=
  ⟨betaC, 1000, 10, betaE, 10, 3, 1, 3 / 10, 0, 0, 0, 200, 25, 500⟩

section
variable (bC bE : ℝ)
@[simp, grind =] lemma mkMultiFacConfig_betaC : (mkMultiFacConfig bC bE).betaC = bC := rfl
@[simp, grind =] lemma mkMultiFacConfig_betaGME : (mkMultiFacConfig bC bE).betaGME = 1000 := rfl
@[simp, grind =] lemma mkMultiFacConfig_betaTau : (mkMultiFacConfig bC bE).betaTau = 10 := rfl
@[simp, grind =] lemma mkMultiFacConfig_betaE : (mkMultiFacConfig bC bE).betaE = bE := rfl
@[simp, grind =] lemma mkMultiFacConfig_gamma1 : (mkMultiFacConfig bC bE).gamma1 = 10 := rfl
@[simp, grind =] lemma mkMultiFacConfig_gamma2 : (mkMultiFacConfig bC bE).gamma2 = 3 := rfl
@[simp, grind =] lemma mkMultiFacConfig_gamma3 : (mkMultiFacConfig bC bE).gamma3 = 1 := rfl
@[simp, grind =] lemma mkMultiFacConfig_sigma : (mkMultiFacConfig bC bE).sigma = 3 / 10 := rfl
@[simp, grind =] lemma mkMultiFacConfig_growthThresh :
    (mkMultiFacConfig bC bE).growthThresh = 0 := rfl
@[simp, grind =] lemma mkMultiFacConfig_obsGrowthThresh :
    (mkMultiFacConfig bC bE).obsGrowthThresh = 0 := rfl
@[simp, grind =] lemma mkMultiFacConfig_saTol : (mkMultiFacConfig bC bE).saTol = 0 := rfl
@[simp, grind =] lemma mkMultiFacConfig_tenureFail :
    (mkMultiFacConfig bC bE).tenureFail = 200 := rfl
@[simp, grind =] lemma mkMultiFacConfig_tenureWorse :
    (mkMultiFacConfig bC bE).tenureWorse = 25 := rfl
@[simp, grind =] lemma mkMultiFacConfig_tenureIncumb :
    (mkMultiFacConfig bC bE).tenureIncumb = 500 := rfl
end
/-- Primary-cost configuration (`\beta_C = 100`, `\beta_E = 1`). -/
noncomputable def costErrorConfig : MultiFacConfig := mkMultiFacConfig 100 1
/-- Primary-error configuration (`\beta_C = 1`, `\beta_E = 100`). -/
noncomputable def errorCostConfig : MultiFacConfig := mkMultiFacConfig 1 100
/-- Balanced cost-and-error configuration (`\beta_C = 1`, `\beta_E = 1`). -/
noncomputable def costPlusErrorConfig : MultiFacConfig := mkMultiFacConfig 1 1
@[simp, grind =] lemma costErrorConfig_eq : costErrorConfig = mkMultiFacConfig 100 1 := rfl
@[simp, grind =] lemma errorCostConfig_eq : errorCostConfig = mkMultiFacConfig 1 100 := rfl
@[simp, grind =] lemma costPlusErrorConfig_eq : costPlusErrorConfig = mkMultiFacConfig 1 1 := rfl
/-- `costErrorConfig` has `\beta_C = 100` and `\beta_E = 1`. -/
theorem costErrorConfig_betas : costErrorConfig.betaC = 100 ∧ costErrorConfig.betaE = 1 := by simp
/-- `errorCostConfig` has `\beta_C = 1` and `\beta_E = 100`. -/
theorem errorCostConfig_betas : errorCostConfig.betaC = 1 ∧ errorCostConfig.betaE = 100 := by simp
/-- `costPlusErrorConfig` has `\beta_C = 1` and `\beta_E = 1`. -/
theorem costPlusErrorConfig_betas :
    costPlusErrorConfig.betaC = 1 ∧ costPlusErrorConfig.betaE = 1 := by simp
/-- All four objective weights in `costErrorConfig` are strictly positive. -/
theorem costErrorConfig_beta_pos : 0 < costErrorConfig.betaC ∧ 0 < costErrorConfig.betaGME ∧
    0 < costErrorConfig.betaTau ∧ 0 < costErrorConfig.betaE := by simp
/-- All four objective weights in `errorCostConfig` are strictly positive. -/
theorem errorCostConfig_beta_pos : 0 < errorCostConfig.betaC ∧ 0 < errorCostConfig.betaGME ∧
    0 < errorCostConfig.betaTau ∧ 0 < errorCostConfig.betaE := by simp
/-- All four objective weights in `costPlusErrorConfig` are strictly positive. -/
theorem costPlusErrorConfig_beta_pos : 0 < costPlusErrorConfig.betaC ∧
    0 < costPlusErrorConfig.betaGME ∧ 0 < costPlusErrorConfig.betaTau ∧
      0 < costPlusErrorConfig.betaE := by simp
/-- The learning rate `sigma` of `costErrorConfig` lies in `[0, 1)`. -/
theorem costErrorConfig_sigma_mem_Ico :
    0 ≤ costErrorConfig.sigma ∧ costErrorConfig.sigma < 1 := by simp; norm_num
/-- The learning rate `sigma` of `errorCostConfig` lies in `[0, 1)`. -/
theorem errorCostConfig_sigma_mem_Ico :
    0 ≤ errorCostConfig.sigma ∧ errorCostConfig.sigma < 1 := by simp; norm_num
/-- The learning rate `sigma` of `costPlusErrorConfig` lies in `[0, 1)`. -/
theorem costPlusErrorConfig_sigma_mem_Ico :
    0 ≤ costPlusErrorConfig.sigma ∧ costPlusErrorConfig.sigma < 1 := by simp; norm_num

/-! ### Appendix C.1–C.2 biochemical examples -/

/-- Chemical elements occurring in the Aminobutyraldehyde Dehydrogenase reaction. -/
inductive ChemicalElement | C | H | N | O | P deriving DecidableEq, Repr

namespace ChemicalElement
/-- Equivalence between `ChemicalElement` and `Fin 5`. -/
def equivFin : ChemicalElement ≃ Fin 5 where
  toFun | .C => 0 | .H => 1 | .N => 2 | .O => 3 | .P => 4
  invFun | 0 => .C | 1 => .H | 2 => .N | 3 => .O | 4 => .P
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Finite type instance on `ChemicalElement` (cardinality `5`). -/
instance : Fintype ChemicalElement := Fintype.ofEquiv (Fin 5) equivFin.symm
/-- There are five chemical elements in `ChemicalElement`. -/
theorem card_chemicalElement : Fintype.card ChemicalElement = 5 := by
  simp [Fintype.card_congr equivFin]
end ChemicalElement

/-- Stoichiometric vector for Aminobutyraldehyde Dehydrogenase
(`abutn + h2o + nad -> abut + 2 h + nadh`) in order `(abut, abutn, h2o, nad, h, nadh)`. -/
def abdhStoich : Fin 6 → ℝ := ![1, -1, -1, -1, 2, 1]
lemma abdhStoich_def : abdhStoich = ![1, -1, -1, -1, 2, 1] := rfl
@[simp, grind =] lemma abdhStoich_apply (j : Fin 6) :
    abdhStoich j = ![1, -1, -1, -1, 2, 1] j := rfl

/-- Atomic count of element `e` in metabolite `j` of the Aminobutyraldehyde Dehydrogenase
reaction (`0: abut`, `1: abutn`, `2: h2o`, `3: nad`, `4: h`, `5: nadh`). -/
def abdhElementCount : Fin 6 → ChemicalElement → ℕ
  | 0, .C => 4  | 0, .H => 9  | 0, .N => 1 | 0, .O => 2  | 0, .P => 0
  | 1, .C => 4  | 1, .H => 10 | 1, .N => 1 | 1, .O => 1  | 1, .P => 0
  | 2, .C => 0  | 2, .H => 2  | 2, .N => 0 | 2, .O => 1  | 2, .P => 0
  | 3, .C => 21 | 3, .H => 26 | 3, .N => 7 | 3, .O => 14 | 3, .P => 2
  | 4, .C => 0  | 4, .H => 1  | 4, .N => 0 | 4, .O => 0  | 4, .P => 0
  | 5, .C => 21 | 5, .H => 27 | 5, .N => 7 | 5, .O => 14 | 5, .P => 2
@[simp, grind =] lemma abdhElementCount_C (j : Fin 6) :
    abdhElementCount j .C = ![4, 4, 0, 21, 0, 21] j := by fin_cases j <;> rfl
@[simp, grind =] lemma abdhElementCount_H (j : Fin 6) :
    abdhElementCount j .H = ![9, 10, 2, 26, 1, 27] j := by fin_cases j <;> rfl
@[simp, grind =] lemma abdhElementCount_N (j : Fin 6) :
    abdhElementCount j .N = ![1, 1, 0, 7, 0, 7] j := by fin_cases j <;> rfl
@[simp, grind =] lemma abdhElementCount_O (j : Fin 6) :
    abdhElementCount j .O = ![2, 1, 1, 14, 0, 14] j := by fin_cases j <;> rfl
@[simp, grind =] lemma abdhElementCount_P (j : Fin 6) :
    abdhElementCount j .P = ![0, 0, 0, 2, 0, 2] j := by fin_cases j <;> rfl
/-- The Aminobutyraldehyde Dehydrogenase reaction is element-by-element mass balanced. -/
theorem abdh_mass_balanced :
    ∀ e : ChemicalElement, (∑ j : Fin 6, abdhStoich j * (abdhElementCount j e : ℝ)) = 0 := by
  intro e; cases e <;> simp [Fin.sum_univ_six] <;> norm_num

/-- Stoichiometric coefficients of the seven-metabolite (`A..G` as `0..6`), three-reaction
network (`R1: A + B -> C + D`, `R2: C -> E + F`, `R3: D + E -> G`, biomass `F + G ->`). -/
def sampleMetNetStoich (j : Fin 7) (r : Option (Fin 3)) : ℝ :=
  match r, j with
  | none, 5 => -1 | none, 6 => -1
  | some 0, 0 => -1 | some 0, 1 => -1 | some 0, 2 => 1 | some 0, 3 => 1
  | some 1, 2 => -1 | some 1, 4 => 1 | some 1, 5 => 1
  | some 2, 3 => -1 | some 2, 4 => -1 | some 2, 6 => 1 | _, _ => 0
@[simp, grind =] lemma sampleMetNetStoich_none (j : Fin 7) :
    sampleMetNetStoich j none = ![0, 0, 0, 0, 0, -1, -1] j := by fin_cases j <;> rfl
@[simp, grind =] lemma sampleMetNetStoich_zero (j : Fin 7) :
    sampleMetNetStoich j (some 0) = ![-1, -1, 1, 1, 0, 0, 0] j := by fin_cases j <;> rfl
@[simp, grind =] lemma sampleMetNetStoich_one (j : Fin 7) :
    sampleMetNetStoich j (some 1) = ![0, 0, -1, 0, 1, 1, 0] j := by fin_cases j <;> rfl
@[simp, grind =] lemma sampleMetNetStoich_two (j : Fin 7) :
    sampleMetNetStoich j (some 2) = ![0, 0, 0, -1, -1, 0, 1] j := by fin_cases j <;> rfl

/-- Seven-metabolite, three-reaction metabolic network with upper bounds `U₁, U₂, U₃`,
uniform taxonomic cost `2`, and no gene-indicated reactions. -/
def sampleMetNet (U₁ U₂ U₃ : ℝ) : MetabolicNetwork (Fin 7) (Fin 3) :=
  ⟨sampleMetNetStoich, ![U₁, U₂, U₃], ![2, 2, 2], fun _ ↦ False⟩
@[simp, grind =] lemma sampleMetNet_stoich (U₁ U₂ U₃ : ℝ) (j : Fin 7) (r : Option (Fin 3)) :
    (sampleMetNet U₁ U₂ U₃).stoich j r = sampleMetNetStoich j r := rfl
@[simp, grind =] lemma sampleMetNet_upperBound (U₁ U₂ U₃ : ℝ) :
    (sampleMetNet U₁ U₂ U₃).upperBound = ![U₁, U₂, U₃] := rfl
@[simp, grind =] lemma sampleMetNet_taxCost (U₁ U₂ U₃ : ℝ) (i : Fin 3) :
    (sampleMetNet U₁ U₂ U₃).taxCost i = 2 := by fin_cases i <;> rfl
@[simp, grind =] lemma sampleMetNet_geneIndicated (U₁ U₂ U₃ : ℝ) (i : Fin 3) :
    (sampleMetNet U₁ U₂ U₃).geneIndicated i ↔ False := Iff.rfl

/-- Medium condition for `sampleMetNet`: inputs `A, B` have uptake bounds `S_A, S_B`, outputs
`F, G` have secretion bounds `D_F, D_G`, intermediates `C, D, E` have zero uptake/secretion,
empirical score `growth`, and trade-off parameter `alpha`. -/
def sampleMetNetMedium (S_A S_B D_F D_G growth alpha : ℝ) : MediumCondition (Fin 7) :=
  ⟨![S_A, S_B, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, D_F, D_G], growth, alpha⟩
@[simp, grind =] lemma sampleMetNetMedium_supply (S_A S_B D_F D_G growth alpha : ℝ) :
    (sampleMetNetMedium S_A S_B D_F D_G growth alpha).supply = ![S_A, S_B, 0, 0, 0, 0, 0] := rfl
@[simp, grind =] lemma sampleMetNetMedium_demand (S_A S_B D_F D_G growth alpha : ℝ) :
    (sampleMetNetMedium S_A S_B D_F D_G growth alpha).demand = ![0, 0, 0, 0, 0, D_F, D_G] := rfl
@[simp, grind =] lemma sampleMetNetMedium_growthScore (S_A S_B D_F D_G growth alpha : ℝ) :
    (sampleMetNetMedium S_A S_B D_F D_G growth alpha).growthScore = growth := rfl
@[simp, grind =] lemma sampleMetNetMedium_tradeoffAlpha (S_A S_B D_F D_G growth alpha : ℝ) :
    (sampleMetNetMedium S_A S_B D_F D_G growth alpha).tradeoffAlpha = alpha := rfl

end MetabolicGapFill

end Papers.arxiv_2604_25233
