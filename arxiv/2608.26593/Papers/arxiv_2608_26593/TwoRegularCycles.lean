module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26593.Defs
public import Papers.arxiv_2608_26593.ThreeFourSAT

/-!
# Variable-Cycle Gadget Construction for 2-Regular Oriented Identifying Codes

This module formalizes the $24$-cycle and $8$-block combinatorics, occurrence-rank block routing,
and construction and structural properties ($2$-regularity, bipartiteness, even code cardinality) of
the $(3,4)$-SAT reduction instance $(G_\phi, C_\phi)$ (`twoRegularIdCodeOf`) from Soura Sena Das
and Sagnik Sen, *"On identifying codes on oriented graphs"* (`arXiv:2608.26593v1`, Section 2), under
standard Lean axioms.

## Main declarations

- `cycleNext`, `cyclePrev`, `bPrimeFst`, `bPrimeSnd`, `blockCenterIdx`, `rawBlock`, `rawLocalUsed`,
  `rawS1`, `rawS2`, `rawS3`, `rawS`.
- `occRank`, `clauseBlockIdx`, `clauseLit`, `clauseLitVar`, `clauseLitPol`, `clauseLitBlock`,
  `clauseLitVar_clauseLitBlock_injective`.
- `twoRegularNumVerts`, `varCycleVert`, `varBVert`, `varBPrimeVert`, `clauseZVert`,
  `varBlockFinset`, `varBlockCenter`, `clauseNeighborFinset`, `twoRegularCode`,
  `nonCodeNeighborFinset`, `codeCycleAdj`, `twoRegularGraph`, `twoRegularIdCodeOf`,
  `isCodeRegularOfDegree_twoRegularIdCodeOf`, `isBipartite_codeSubgraph_twoRegularIdCodeOf`,
  `even_card_code_twoRegularIdCodeOf`.

## Source correspondence

- `IsIDCode_v5__1_.tex`: Section 2 (lines 317--371 and 544--550),
  construction of variable and clause gadgets for $(G_\phi, C_\phi)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function
variable {Φ : ThreeSATInstance}


/-! ### Section 1: $24$-Cycle and $8$-Block Combinatorics on `Fin 24` and `Fin 8` -/
/-- Successor vertex modulo 24 around a variable gadget 24-cycle. -/
def cycleNext (j : Fin 24) : Fin 24 := ⟨(j.1 + 1) % 24, by omega⟩
/-- Definitional value of `(cycleNext j).1`. -/
lemma cycleNext_val (j : Fin 24) : (cycleNext j).1 = (j.1 + 1) % 24 := rfl
/-- Predecessor vertex modulo 24 around a variable gadget 24-cycle. -/
def cyclePrev (j : Fin 24) : Fin 24 := ⟨(j.1 + 23) % 24, by omega⟩
@[simp, grind =] theorem cyclePrev_cycleNext (j : Fin 24) : cyclePrev (cycleNext j) = j := by
  revert j; decide
@[simp, grind =] theorem cycleNext_cyclePrev (j : Fin 24) : cycleNext (cyclePrev j) = j := by
  revert j; decide
theorem cycleNext_injective : Function.Injective cycleNext :=
  Function.LeftInverse.injective cyclePrev_cycleNext
theorem cyclePrev_injective : Function.Injective cyclePrev :=
  Function.LeftInverse.injective cycleNext_cyclePrev
theorem cycleNext_ne_self (j : Fin 24) : cycleNext j ≠ j := by revert j; decide
theorem cyclePrev_ne_self (j : Fin 24) : cyclePrev j ≠ j := by revert j; decide
theorem cycleNext_ne_cyclePrev (j : Fin 24) : cycleNext j ≠ cyclePrev j := by revert j; decide
theorem cycleNext_mod_two (j : Fin 24) : (cycleNext j).1 % 2 ≠ j.1 % 2 := by revert j; decide
theorem cyclePrev_mod_two (j : Fin 24) : (cyclePrev j).1 % 2 ≠ j.1 % 2 := by revert j; decide
/-- First cycle-neighbor index $2m + 1$ of auxiliary vertex $b'_{i,m}$. -/
def bPrimeFst (m : Fin 12) : Fin 24 := ⟨2 * m.1 + 1, by omega⟩
/-- Second cycle-neighbor index $(2m + 2) \bmod 24$ of auxiliary vertex $b'_{i,m}$. -/
def bPrimeSnd (m : Fin 12) : Fin 24 := cycleNext (bPrimeFst m)
lemma bPrimeSnd_def (m : Fin 12) : bPrimeSnd m = cycleNext (bPrimeFst m) := rfl
theorem bPrimeFst_mod_two (m : Fin 12) : (bPrimeFst m).1 % 2 = 1 := by revert m; decide
theorem bPrimeSnd_mod_two (m : Fin 12) : (bPrimeSnd m).1 % 2 = 0 := by revert m; decide
theorem bPrimeFst_injective : Function.Injective bPrimeFst := by decide
theorem bPrimeSnd_injective : Function.Injective bPrimeSnd := by decide
/-- Center index $3b + 1$ of block $b \in \mathrm{Fin}\ 8$ on a 24-cycle. -/
def blockCenterIdx (b : Fin 8) : Fin 24 := ⟨3 * b.1 + 1, by omega⟩
theorem blockCenterIdx_mod_two (b : Fin 8) : ((blockCenterIdx b).1 % 2 = 1 ↔ b.1 % 2 = 0) ∧
    ((blockCenterIdx b).1 % 2 = 0 ↔ b.1 % 2 = 1) := by revert b; decide
/-- Three consecutive indices $\{3b, 3b+1, 3b+2\}$ of block $b$ on `Fin 24`. -/
def rawBlock (b : Fin 8) : Finset (Fin 24) :=
  {⟨3 * b.1, by omega⟩, ⟨3 * b.1 + 1, by omega⟩, ⟨3 * b.1 + 2, by omega⟩}
theorem rawBlock_eq_triple (b : Fin 8) :
    rawBlock b = {cyclePrev (blockCenterIdx b), blockCenterIdx b, cycleNext (blockCenterIdx b)} :=
      by
  revert b; decide
@[simp, grind =] theorem card_rawBlock (b : Fin 8) : (rawBlock b).card = 3 := by revert b; decide
theorem disjoint_rawBlock {b₁ b₂ : Fin 8} (h : b₁ ≠ b₂) :
    Disjoint (rawBlock b₁) (rawBlock b₂) := by revert b₁ b₂ h; decide
/-- Five singleton and pair identifier subsets internal to `rawBlock b`. -/
def rawLocalUsed (b : Fin 8) : Finset (Finset (Fin 24)) :=
  {{⟨3 * b.1, by omega⟩}, {⟨3 * b.1 + 1, by omega⟩}, {⟨3 * b.1 + 2, by omega⟩},
   {⟨3 * b.1, by omega⟩, ⟨3 * b.1 + 1, by omega⟩},
   {⟨3 * b.1 + 1, by omega⟩, ⟨3 * b.1 + 2, by omega⟩}}
@[simp, grind =] theorem card_rawLocalUsed (b : Fin 8) : (rawLocalUsed b).card = 5 := by
  revert b; decide
/-- All 24 singleton subsets of `Fin 24`. -/
def rawS1 : Finset (Finset (Fin 24)) :=
  (Finset.univ : Finset (Fin 24)).image fun j ↦ ({j} : Finset (Fin 24))
/-- Definitional unfolding of `rawS1`. -/
lemma rawS1_def : rawS1 = (Finset.univ : Finset (Fin 24)).image fun j ↦ ({j} : Finset (Fin 24)) :=
  rfl
/-- All 24 adjacent-pair subsets of `Fin 24`. -/
def rawS2 : Finset (Finset (Fin 24)) :=
  (Finset.univ : Finset (Fin 24)).image fun j ↦ ({j, cycleNext j} : Finset (Fin 24))
/-- Definitional unfolding of `rawS2`. -/
lemma rawS2_def : rawS2 =
    (Finset.univ : Finset (Fin 24)).image fun j ↦ ({j, cycleNext j} : Finset (Fin 24)) := rfl
/-- All 24 centered-triple subsets of `Fin 24`. -/
def rawS3 : Finset (Finset (Fin 24)) :=
  (Finset.univ : Finset (Fin 24)).image fun j ↦ ({cyclePrev j, j, cycleNext j} : Finset (Fin 24))
/-- Definitional unfolding of `rawS3`. -/
lemma rawS3_def : rawS3 =
    (Finset.univ : Finset (Fin 24)).image
      fun j ↦ ({cyclePrev j, j, cycleNext j} : Finset (Fin 24)) := rfl
/-- Union of all 72 candidate identifier subsets of `Fin 24`. -/
def rawS : Finset (Finset (Fin 24)) := rawS1 ∪ rawS2 ∪ rawS3
theorem rawPair_injective :
    Function.Injective (fun j : Fin 24 ↦ ({j, cycleNext j} : Finset (Fin 24))) := by decide
theorem rawTriple_injective : Function.Injective (fun j : Fin 24 ↦ ({cyclePrev j, j, cycleNext j} :
    Finset (Fin 24))) := by decide
@[simp, grind =] theorem card_rawS1 : rawS1.card = 24 := by
  rw [rawS1, card_image_of_injective _ Finset.singleton_injective]; simp
@[simp, grind =] theorem card_rawS2 : rawS2.card = 24 := by
  rw [rawS2, card_image_of_injective _ rawPair_injective]; simp
@[simp, grind =] theorem card_rawS3 : rawS3.card = 24 := by
  rw [rawS3, card_image_of_injective _ rawTriple_injective]; simp
private lemma card_of_mem_rawS1 {F : Finset (Fin 24)} (hF : F ∈ rawS1) : F.card = 1 := by
  rcases mem_image.mp hF with ⟨j, _, rfl⟩; rfl
private lemma card_of_mem_rawS2 {F : Finset (Fin 24)} (hF : F ∈ rawS2) : F.card = 2 := by
  rcases mem_image.mp hF with ⟨j, _, rfl⟩; exact Finset.card_pair (cycleNext_ne_self j).symm
private lemma card_of_mem_rawS3 {F : Finset (Fin 24)} (hF : F ∈ rawS3) : F.card = 3 := by
  rcases mem_image.mp hF with ⟨j, _, rfl⟩; revert j; decide
@[simp, grind =] theorem card_rawS1_union_rawS2 : (rawS1 ∪ rawS2).card = 48 := by
  rw [card_union_of_disjoint, card_rawS1, card_rawS2]; rw [disjoint_left]; intro F h1 h2
  have := card_of_mem_rawS1 h1; have := card_of_mem_rawS2 h2; omega
@[simp, grind =] theorem card_rawS : rawS.card = 72 := by
  rw [rawS, card_union_of_disjoint, card_rawS1_union_rawS2, card_rawS3]
  rw [disjoint_left]; intro F h12 h3; have := card_of_mem_rawS3 h3
  rcases mem_union.mp h12 with h1 | h2
  · have := card_of_mem_rawS1 h1; omega
  · have := card_of_mem_rawS2 h2; omega
theorem rawLocalUsed_subset_powerset (b : Fin 8) :
    rawLocalUsed b ⊆ (rawBlock b).powerset.erase ∅ := by revert b; decide
theorem rawLocalUsed_subset_rawS1_union_rawS2 (b : Fin 8) :
    rawLocalUsed b ⊆ rawS1 ∪ rawS2 := by revert b; decide
theorem card_le_two_of_mem_rawLocalUsed {b : Fin 8} {F : Finset (Fin 24)} (hF : F ∈ rawLocalUsed b)
    : F.card ≤ 2 := by
  simp only [rawLocalUsed, mem_insert, mem_singleton] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl <;> { revert b; decide }
theorem mem_rawLocalUsed_singleton (b : Fin 8) (j : Fin 24) (h : ({j} : Finset (Fin 24)) ⊆ rawBlock
    b) : ({j} : Finset (Fin 24)) ∈ rawLocalUsed b := by revert b j h; decide
theorem mem_rawLocalUsed_pair (b : Fin 8) (j : Fin 24)
    (h : ({j, cycleNext j} : Finset (Fin 24)) ⊆ rawBlock b) :
    ({j, cycleNext j} : Finset (Fin 24)) ∈ rawLocalUsed b := by revert b j h; decide
theorem eq_blockCenterIdx_of_triple {b : Fin 8} {j : Fin 24}
    (hsub : ({cyclePrev j, j, cycleNext j} : Finset (Fin 24)) ⊆ rawBlock b) :
    j = blockCenterIdx b := by revert b j hsub; decide

/-! ### Section 2: Variable Occurrence Ranks and Block Assignments in $(3,4)$-SAT -/
/-- Number of clauses before index `q` in `Φ` containing variable `v`. -/
def occRank (Φ : ThreeSATInstance) (q : ℕ) (v : Fin Φ.numVars) : ℕ :=
  ((List.range q).filter fun q' ↦
    (Φ.clauses[q']?.map fun c' ↦ clauseContainsVar c' v).getD false).length
/-- Block index in `Fin 8` assigned to occurrence rank `q` and polarity `pol`. -/
def clauseBlockIdx (Φ : ThreeSATInstance) (q : ℕ) (v : Fin Φ.numVars) (pol : Bool) : Fin 8 :=
  ⟨2 * (occRank Φ q v % 4) + (if pol then 0 else 1), by split_ifs <;> omega⟩
@[simp, grind =] theorem clauseBlockIdx_mod_two (Φ : ThreeSATInstance) (q : ℕ)
    (v : Fin Φ.numVars) (pol : Bool) : (clauseBlockIdx Φ q v pol).1 % 2 = if pol then 0 else 1 := by
  dsimp [clauseBlockIdx]; split_ifs <;> omega
@[simp, grind =] theorem clauseBlockIdx_div_two (Φ : ThreeSATInstance) (q : ℕ) (v : Fin Φ.numVars)
    (pol : Bool) : (clauseBlockIdx Φ q v pol).1 / 2 = occRank Φ q v % 4 := by
  dsimp [clauseBlockIdx]; split_ifs <;> omega
private lemma occRank_succ (Φ : ThreeSATInstance) (q : ℕ) (v : Fin Φ.numVars) :
    occRank Φ (q + 1) v = occRank Φ q v +
    if (Φ.clauses[q]?.map fun c' ↦ clauseContainsVar c' v).getD false = true then 1 else 0 := by
  simp only [occRank, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  cases (Φ.clauses[q]?.map fun c' ↦ clauseContainsVar c' v).getD false <;> rfl
private lemma occRank_mono (Φ : ThreeSATInstance) {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂) (v : Fin Φ.numVars) :
    occRank Φ q₁ v ≤ occRank Φ q₂ v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, occRank_succ]; omega
theorem occRank_lt_of_lt {q₁ q₂ : ℕ} (hlt : q₁ < q₂) (hq₁ : q₁ < Φ.clauses.length) {v : Fin
    Φ.numVars} (hmem : clauseContainsVar (Φ.clauses[q₁]'hq₁) v = true) : occRank Φ q₁ v < occRank Φ
    q₂ v := by
  have h1 : occRank Φ (q₁ + 1) v = occRank Φ q₁ v + 1 := by
    rw [occRank_succ, List.getElem?_eq_getElem hq₁]; simp [hmem]
  have h2 := occRank_mono Φ (by omega : q₁ + 1 ≤ q₂) v; omega
private lemma list_range_succ_eq_cons' (n : ℕ) : List.range (n + 1) = 0 :: (List.range n).map (· +
    1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ]; (conv_lhs => rw [ih]); simp [List.range_succ]
private lemma filter_length_eq_range_filter {α : Type*} (L : List α) (p : α → Bool) : (L.filter
    p).length = ((List.range L.length).filter fun j ↦ (L[j]?.map p).getD false).length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, list_range_succ_eq_cons', List.filter_cons, List.filter_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.filter_map]
    have hcongr : (List.range xs.length).filter ((fun j ↦ ((a :: xs)[j]?.map p).getD false) ∘ (· +
      1)) = (List.range xs.length).filter (fun j ↦ (xs[j]?.map p).getD false) :=
      List.filter_congr fun j _ ↦ by simp
    rw [hcongr]; cases p a <;> simp [ih]
theorem occRank_clauses_length (Φ : ThreeSATInstance) (v : Fin Φ.numVars) : occRank Φ
    Φ.clauses.length v = varClauseCount Φ v :=
  (filter_length_eq_range_filter Φ.clauses fun c ↦ clauseContainsVar c v).symm
theorem occRank_lt_four_of_isThreeFourSAT (hΦ : IsThreeFourSAT Φ) {q : ℕ} (hq : q <
    Φ.clauses.length) {v : Fin Φ.numVars} (hmem : clauseContainsVar (Φ.clauses[q]'hq) v = true) :
    occRank Φ q v < 4 := by
  have hlt := occRank_lt_of_lt hq hq hmem
  rw [occRank_clauses_length] at hlt; have hle := hΦ.2 v; omega
/-- The `t`-th literal of clause `q` in `Φ`. -/
def clauseLit (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (t : Fin 3) : ThreeSATLiteral
    Φ.numVars :=
  let c := Φ.clauses[q.1]'q.2
  match t with | ⟨0, _⟩ => c.1 | ⟨1, _⟩ => c.2.1 | ⟨2, _⟩ => c.2.2
/-- Variable index of the `t`-th literal in clause `q` of `Φ`. -/
def clauseLitVar (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (t : Fin 3) :
    Fin Φ.numVars := (clauseLit Φ q t).1
/-- Polarity (`true` for positive, `false` for negative) of literal `(q, t)`. -/
def clauseLitPol (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (t : Fin 3) : Bool :=
  (clauseLit Φ q t).2
/-- Gadget block index on variable `clauseLitVar Φ q t` assigned to literal `(q, t)`. -/
def clauseLitBlock (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (t : Fin 3) : Fin 8 :=
  clauseBlockIdx Φ q.1 (clauseLitVar Φ q t) (clauseLitPol Φ q t)
/-- Definitional unfolding of `clauseLitBlock`. -/
lemma clauseLitBlock_def (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (t : Fin 3) :
    clauseLitBlock Φ q t = clauseBlockIdx Φ q.1 (clauseLitVar Φ q t) (clauseLitPol Φ q t) := rfl
theorem clauseContainsVar_clauseLitVar (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (t : Fin 3)
    : clauseContainsVar (Φ.clauses[q.1]'q.2) (clauseLitVar Φ q t) = true := by
  rw [clauseContainsVar_iff]; fin_cases t <;> simp [clauseLitVar, clauseLit]
theorem satisfies_clause_iff_exists_fin3 (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (τ : Fin
    Φ.numVars → Bool) : (Φ.clauses[q.1]'q.2).Satisfies τ ↔ ∃ t : Fin 3, τ (clauseLitVar Φ q t) =
    clauseLitPol Φ q t := by
  rw [ThreeSATClause.satisfies_iff]
  refine ⟨fun h ↦ h.elim (⟨0, ·⟩) (fun h' ↦ h'.elim (⟨1, ·⟩) (⟨2, ·⟩)), ?_⟩
  rintro ⟨t, ht⟩; fin_cases t
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ht)
theorem clauseLitVar_injective {q : Fin Φ.clauses.length} (hdis : clauseHasDistinctVars
    (Φ.clauses[q.1]'q.2)) : Function.Injective (clauseLitVar Φ q) := by
  rw [clauseHasDistinctVars_iff] at hdis; intro t₁ t₂ h
  have hval : (clauseLitVar Φ q t₁).1 = (clauseLitVar Φ q t₂).1 := congrArg Fin.val h
  fin_cases t₁ <;> fin_cases t₂ <;> simp only [clauseLitVar, clauseLit] at hval <;>
    first | rfl | exact (hdis.1 hval).elim | exact (hdis.2.1 hval).elim |
      exact (hdis.1 hval.symm).elim | exact (hdis.2.2 hval).elim |
      exact (hdis.2.1 hval.symm).elim | exact (hdis.2.2 hval.symm).elim
/-- Under `IsThreeFourSAT Φ`, the assigned `(variable, block)` pairs
`(clauseLitVar Φ q t, clauseLitBlock Φ q t)` are pairwise distinct across all
`(q, t) : Fin Φ.clauses.length × Fin 3`. -/
theorem clauseLitVar_clauseLitBlock_injective (hΦ : IsThreeFourSAT Φ) : Function.Injective (fun p :
    Fin Φ.clauses.length × Fin 3 ↦ (clauseLitVar Φ p.1 p.2, clauseLitBlock Φ p.1 p.2)) := by
  rintro ⟨q₁, t₁⟩ ⟨q₂, t₂⟩ h
  have hv : clauseLitVar Φ q₁ t₁ = clauseLitVar Φ q₂ t₂ := (Prod.ext_iff.mp h).1
  have hb : clauseLitBlock Φ q₁ t₁ = clauseLitBlock Φ q₂ t₂ := (Prod.ext_iff.mp h).2
  have hdiv := congrArg (fun b : Fin 8 ↦ b.1 / 2) hb; dsimp only [clauseLitBlock] at hdiv
  rw [← hv, clauseBlockIdx_div_two, clauseBlockIdx_div_two] at hdiv
  have hlt1 := occRank_lt_four_of_isThreeFourSAT hΦ q₁.2 (clauseContainsVar_clauseLitVar Φ q₁ t₁)
  have hlt2 : occRank Φ q₂.1 (clauseLitVar Φ q₁ t₁) < 4 := by
    rw [hv]
    exact occRank_lt_four_of_isThreeFourSAT hΦ q₂.2 (clauseContainsVar_clauseLitVar Φ q₂ t₂)
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hdiv; have hq : q₁ = q₂ := by
    apply Fin.ext; rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
    · have := occRank_lt_of_lt hlt q₁.2 (clauseContainsVar_clauseLitVar Φ q₁ t₁); omega
    · exact heq
    · have hmem2 : clauseContainsVar (Φ.clauses[q₂.1]'q₂.2) (clauseLitVar Φ q₁ t₁) = true := by
        rw [hv]; exact clauseContainsVar_clauseLitVar Φ q₂ t₂
      have := occRank_lt_of_lt hgt q₂.2 hmem2; omega
  subst hq; have hdis := hΦ.1 (Φ.clauses[q₁.1]'q₁.2) (List.getElem_mem q₁.2)
  exact Prod.ext rfl (clauseLitVar_injective hdis hv)

/-! ### Section 3: Construction of the Reduction Graph $(G_\phi, C_\phi)$ (`twoRegularIdCodeOf`) -/
/-- Total vertex count $60r + 494\ell$ of the reduction instance `twoRegularIdCodeOf Φ`. -/
def twoRegularNumVerts (Φ : ThreeSATInstance) : ℕ := 60 * Φ.numVars + 494 * Φ.clauses.length
/-- Definitional unfolding of `twoRegularNumVerts`. -/
lemma twoRegularNumVerts_def (Φ : ThreeSATInstance) :
    twoRegularNumVerts Φ = 60 * Φ.numVars + 494 * Φ.clauses.length := rfl
/-- Codeword vertex $a_{i,j}$ of variable gadget `i` at cycle position `j`. -/
def varCycleVert (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    Fin (twoRegularNumVerts Φ) := ⟨60 * i.1 + j.1, by dsimp [twoRegularNumVerts]; omega⟩
/-- Definitional value of `(varCycleVert Φ i j).1`. -/
lemma varCycleVert_val (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    (varCycleVert Φ i j).1 = 60 * i.1 + j.1 := rfl
/-- Auxiliary non-codeword vertex $b_{i,j}$ adjacent to $a_{i,j}$ and $a_{i,j+1}$. -/
def varBVert (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    Fin (twoRegularNumVerts Φ) := ⟨60 * i.1 + (24 + j.1), by dsimp [twoRegularNumVerts]; omega⟩
/-- Definitional value of `(varBVert Φ i j).1`. -/
lemma varBVert_val (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    (varBVert Φ i j).1 = 60 * i.1 + (24 + j.1) := rfl
/-- Auxiliary non-codeword vertex $b'_{i,m}$ doubling odd-to-even cycle edges. -/
def varBPrimeVert (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (m : Fin 12) :
    Fin (twoRegularNumVerts Φ) := ⟨60 * i.1 + (48 + m.1), by dsimp [twoRegularNumVerts]; omega⟩
/-- Definitional value of `(varBPrimeVert Φ i m).1`. -/
lemma varBPrimeVert_val (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (m : Fin 12) :
    (varBPrimeVert Φ i m).1 = 60 * i.1 + (48 + m.1) := rfl
/-- Clause-gadget non-codeword vertex $z_{q,w}$ ($w < 494$) for clause `q`. -/
def clauseZVert (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (w : Fin 494) : Fin
    (twoRegularNumVerts Φ) :=
  ⟨60 * Φ.numVars + 494 * q.1 + w.1, by dsimp [twoRegularNumVerts]; omega⟩
/-- Definitional value of `(clauseZVert Φ q w).1`. -/
lemma clauseZVert_val (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (w : Fin 494) :
    (clauseZVert Φ q w).1 = 60 * Φ.numVars + 494 * q.1 + w.1 := rfl
@[simp, grind =] theorem varCycleVert_inj {i₁ i₂ : Fin Φ.numVars} {j₁ j₂ : Fin 24} : varCycleVert Φ
    i₁ j₁ = varCycleVert Φ i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  simp only [varCycleVert, Fin.ext_iff]; omega
@[simp, grind =] theorem varBVert_inj {i₁ i₂ : Fin Φ.numVars} {j₁ j₂ : Fin 24} : varBVert Φ i₁ j₁ =
    varBVert Φ i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by simp only [varBVert, Fin.ext_iff]; omega
@[simp, grind =] theorem varBPrimeVert_inj {i₁ i₂ : Fin Φ.numVars} {m₁ m₂ : Fin 12} : varBPrimeVert
    Φ i₁ m₁ = varBPrimeVert Φ i₂ m₂ ↔ i₁ = i₂ ∧ m₁ = m₂ := by
  simp only [varBPrimeVert, Fin.ext_iff]; omega
@[simp, grind =] theorem clauseZVert_inj {q₁ q₂ : Fin Φ.clauses.length} {w₁ w₂ : Fin 494} :
    clauseZVert Φ q₁ w₁ = clauseZVert Φ q₂ w₂ ↔ q₁ = q₂ ∧ w₁ = w₂ := by
  simp only [clauseZVert, Fin.ext_iff]; omega
/-- Embedding `Fin 24 ↪ Fin (twoRegularNumVerts Φ)` for variable cycle `i`. -/
def varCycleVertEmb (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    Fin 24 ↪ Fin (twoRegularNumVerts Φ) := ⟨varCycleVert Φ i, fun _ _ h ↦ (varCycleVert_inj.mp h).2⟩
@[simp] theorem varCycleVertEmb_apply (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    varCycleVertEmb Φ i j = varCycleVert Φ i j := rfl
/-- Embedding `Fin Φ.numVars × Fin 24 ↪ Fin (twoRegularNumVerts Φ)` onto $C_\phi$. -/
def varCyclePairEmb (Φ : ThreeSATInstance) : Fin Φ.numVars × Fin 24 ↪ Fin (twoRegularNumVerts Φ) :=
  ⟨fun p ↦ varCycleVert Φ p.1 p.2,
    fun _ _ h ↦ Prod.ext (varCycleVert_inj.mp h).1 (varCycleVert_inj.mp h).2⟩
@[simp] theorem varCyclePairEmb_apply (Φ : ThreeSATInstance) (p : Fin Φ.numVars × Fin 24) :
    varCyclePairEmb Φ p = varCycleVert Φ p.1 p.2 := rfl
/-- Lift of a vertex embedding `α ↪ β` to an embedding `Finset α ↪ Finset β`. -/
def finsetMapEmb {α β : Type*} (e : α ↪ β) : Finset α ↪ Finset β :=
  ⟨Finset.map e, Finset.map_injective e⟩
@[simp] theorem finsetMapEmb_apply {α β : Type*} (e : α ↪ β) (s : Finset α) :
    finsetMapEmb e s = s.map e := rfl
/-- Three-vertex code block $B_{i,b}$ in variable gadget `i`. -/
def varBlockFinset (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8) :
    Finset (Fin (twoRegularNumVerts Φ)) := (rawBlock b).map (varCycleVertEmb Φ i)
/-- Definitional unfolding of `varBlockFinset`. -/
lemma varBlockFinset_def (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8) :
    varBlockFinset Φ i b = (rawBlock b).map (varCycleVertEmb Φ i) := rfl
/-- Center codeword vertex of block $B_{i,b}$ in variable gadget `i`. -/
def varBlockCenter (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8) :
    Fin (twoRegularNumVerts Φ) := varCycleVert Φ i (blockCenterIdx b)
@[simp, grind =] theorem card_varBlockFinset (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8)
    : (varBlockFinset Φ i b).card = 3 := by rw [varBlockFinset, Finset.card_map, card_rawBlock]
theorem varBlockFinset_nonempty (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8) :
    (varBlockFinset Φ i b).Nonempty := by rw [← Finset.card_pos, card_varBlockFinset]; omega
theorem mem_varBlockFinset_iff {i : Fin Φ.numVars} {b : Fin 8} {u : Fin (twoRegularNumVerts Φ)} :
    u ∈ varBlockFinset Φ i b ↔ ∃ j ∈ rawBlock b, varCycleVert Φ i j = u := by simp [varBlockFinset]
theorem disjoint_varBlockFinset {i₁ i₂ : Fin Φ.numVars} {b₁ b₂ : Fin 8} (h : (i₁, b₁) ≠ (i₂, b₂)) :
    Disjoint (varBlockFinset Φ i₁ b₁) (varBlockFinset Φ i₂ b₂) := by
  rw [disjoint_left]; intro u hu₁ hu₂; rcases mem_varBlockFinset_iff.mp hu₁ with ⟨j₁, hj₁, rfl⟩
  rcases mem_varBlockFinset_iff.mp hu₂ with ⟨j₂, hj₂, heq⟩
  rcases varCycleVert_inj.mp heq.symm with ⟨rfl, rfl⟩
  exact disjoint_left.mp (disjoint_rawBlock fun hb ↦ h (Prod.ext rfl hb)) hj₁ hj₂
theorem varBlockFinset_inj {i₁ i₂ : Fin Φ.numVars} {b₁ b₂ : Fin 8} (h : varBlockFinset Φ i₁ b₁ =
    varBlockFinset Φ i₂ b₂) : i₁ = i₂ ∧ b₁ = b₂ := by
  by_contra hne; obtain ⟨u, hu⟩ := varBlockFinset_nonempty Φ i₁ b₁
  exact disjoint_left.mp (disjoint_varBlockFinset fun hp ↦ hne (Prod.ext_iff.mp hp)) hu (h ▸ hu)
/-- Nine-vertex code neighborhood of clause gadget `q` across three variable blocks. -/
def clauseNeighborFinset (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) : Finset (Fin
    (twoRegularNumVerts Φ)) :=
  (Finset.univ : Finset (Fin 3)).biUnion fun t ↦
    varBlockFinset Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q t)
theorem varBlockFinset_subset_clauseNeighborFinset (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length)
    (t : Fin 3) : varBlockFinset Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q t) ⊆
    clauseNeighborFinset Φ q :=
  Finset.subset_biUnion_of_mem
    (fun s ↦ varBlockFinset Φ (clauseLitVar Φ q s) (clauseLitBlock Φ q s)) (mem_univ t)
theorem card_clauseNeighborFinset_of_dis {q : Fin Φ.clauses.length} (hdis : clauseHasDistinctVars
    (Φ.clauses[q.1]'q.2)) : (clauseNeighborFinset Φ q).card = 9 := by
  rw [clauseNeighborFinset, Finset.card_biUnion]
  · simp [card_varBlockFinset]
  · intro t₁ _ t₂ _ hne; refine disjoint_varBlockFinset fun hp ↦ hne ?_
    exact clauseLitVar_injective hdis (Prod.ext_iff.mp hp).1
theorem card_clauseNeighborFinset (hΦ : IsThreeFourSAT Φ) (q : Fin Φ.clauses.length) :
    (clauseNeighborFinset Φ q).card = 9 :=
  card_clauseNeighborFinset_of_dis (hΦ.1 (Φ.clauses[q.1]'q.2) (List.getElem_mem q.2))
theorem card_powerset_clauseNeighbor (hΦ : IsThreeFourSAT Φ) (q : Fin Φ.clauses.length) :
    ((clauseNeighborFinset Φ q).powerset.erase ∅).card = 511 := by
  rw [Finset.card_erase_of_mem (empty_mem_powerset _), Finset.card_powerset,
    card_clauseNeighborFinset hΦ q]; rfl
theorem disjoint_clauseNeighborFinset (hΦ : IsThreeFourSAT Φ) {q₁ q₂ : Fin Φ.clauses.length} (hq :
    q₁ ≠ q₂) : Disjoint (clauseNeighborFinset Φ q₁) (clauseNeighborFinset Φ q₂) := by
  rw [clauseNeighborFinset, clauseNeighborFinset, Finset.disjoint_biUnion_left]
  intro t₁ _; rw [Finset.disjoint_biUnion_right]; intro t₂ _
  refine disjoint_varBlockFinset fun hp ↦ hq ?_
  exact (Prod.ext_iff.mp (@clauseLitVar_clauseLitBlock_injective Φ hΦ (q₁, t₁) (q₂, t₂) hp)).1
/-- Designated 2-regular codeword set $C_\phi$ consisting of all variable 24-cycles. -/
def twoRegularCode (Φ : ThreeSATInstance) : Finset (Fin (twoRegularNumVerts Φ)) :=
  (Finset.univ : Finset (Fin Φ.numVars × Fin 24)).map (varCyclePairEmb Φ)
theorem mem_twoRegularCode_iff_exists {u : Fin (twoRegularNumVerts Φ)} : u ∈ twoRegularCode Φ ↔ ∃ (i
    : Fin Φ.numVars) (j : Fin 24), varCycleVert Φ i j = u := by simp [twoRegularCode, Prod.exists]
theorem mem_twoRegularCode_iff {u : Fin (twoRegularNumVerts Φ)} : u ∈ twoRegularCode Φ ↔ u.1 < 60 *
    Φ.numVars ∧ u.1 % 60 < 24 := by
  rw [mem_twoRegularCode_iff_exists]
  refine ⟨fun ⟨i, j, h⟩ ↦ by subst h; dsimp [varCycleVert]; omega, fun ⟨h1, h2⟩ ↦
    ⟨⟨u.1 / 60, by omega⟩, ⟨u.1 % 60, by omega⟩, by ext; dsimp [varCycleVert]; omega⟩⟩
@[simp] theorem varCycleVert_mem_twoRegularCode (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin
    24) : varCycleVert Φ i j ∈ twoRegularCode Φ :=
  mem_twoRegularCode_iff_exists.mpr ⟨i, j, rfl⟩
@[simp] theorem varBVert_notMem_twoRegularCode (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin
    24) : varBVert Φ i j ∉ twoRegularCode Φ := by
  rw [mem_twoRegularCode_iff]; dsimp [varBVert]; omega
@[simp] theorem varBPrimeVert_notMem_twoRegularCode (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (m :
    Fin 12) : varBPrimeVert Φ i m ∉ twoRegularCode Φ := by
  rw [mem_twoRegularCode_iff]; dsimp [varBPrimeVert]; omega
@[simp] theorem clauseZVert_notMem_twoRegularCode (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length)
    (w : Fin 494) : clauseZVert Φ q w ∉ twoRegularCode Φ := by
  rw [mem_twoRegularCode_iff]; dsimp [clauseZVert]; omega
theorem varBlockFinset_subset_twoRegularCode (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (b : Fin 8) : varBlockFinset Φ i b ⊆ twoRegularCode Φ := fun _ hu ↦ by
  rcases mem_varBlockFinset_iff.mp hu with ⟨j, _, rfl⟩; exact varCycleVert_mem_twoRegularCode Φ i j
theorem clauseNeighborFinset_subset_twoRegularCode (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length)
    : clauseNeighborFinset Φ q ⊆ twoRegularCode Φ := by
  rw [clauseNeighborFinset, biUnion_subset_iff_forall_subset]
  exact fun _ _ ↦ varBlockFinset_subset_twoRegularCode Φ _ _
/-- Prescribed code neighbors of vertex `u` when `u` is a non-codeword (empty on $C_\phi$). -/
def nonCodeNeighborFinset (Φ : ThreeSATInstance) (u : Fin (twoRegularNumVerts Φ)) : Finset (Fin
    (twoRegularNumVerts Φ)) :=
  if hvar : u.1 < 60 * Φ.numVars then
    let i : Fin Φ.numVars := ⟨u.1 / 60, by omega⟩; let k := u.1 % 60
    if k < 24 then ∅
    else if hk48 : k < 48 then
      let j : Fin 24 := ⟨k - 24, by omega⟩
      {varCycleVert Φ i j, varCycleVert Φ i (cycleNext j)}
    else
      let m : Fin 12 := ⟨k - 48, by omega⟩
      {varCycleVert Φ i (bPrimeFst m), varCycleVert Φ i (bPrimeSnd m)}
  else
    let q : Fin Φ.clauses.length := ⟨(u.1 - 60 * Φ.numVars) / 494, by
      have := u.2; dsimp [twoRegularNumVerts] at this; omega⟩
    clauseNeighborFinset Φ q
@[simp, grind =] theorem nonCodeNeighborFinset_varCycleVert (Φ : ThreeSATInstance) (i : Fin
    Φ.numVars) (j : Fin 24) : nonCodeNeighborFinset Φ (varCycleVert Φ i j) = ∅ := by
  have h1 : (varCycleVert Φ i j).1 < 60 * Φ.numVars := (by dsimp [varCycleVert]; omega)
  have h2 : (varCycleVert Φ i j).1 % 60 < 24 := (by dsimp [varCycleVert]; omega)
  simp [nonCodeNeighborFinset, h1, h2]
@[simp, grind =] theorem nonCodeNeighborFinset_varBVert (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (j : Fin 24) : nonCodeNeighborFinset Φ (varBVert Φ i j) =
      {varCycleVert Φ i j, varCycleVert Φ i (cycleNext j)} := by
  have h1 : (varBVert Φ i j).1 < 60 * Φ.numVars := (by dsimp [varBVert]; omega)
  have h2 : ¬((varBVert Φ i j).1 % 60 < 24) := (by dsimp [varBVert]; omega)
  have h3 : (varBVert Φ i j).1 % 60 < 48 := (by dsimp [varBVert]; omega)
  have hi : (⟨(varBVert Φ i j).1 / 60, by omega⟩ : Fin Φ.numVars) = i := by
    ext; dsimp [varBVert]; omega
  have hj : (⟨(varBVert Φ i j).1 % 60 - 24, by omega⟩ : Fin 24) = j := by
    ext; dsimp [varBVert]; omega
  simp [nonCodeNeighborFinset, h1, h2, h3, hi, hj]
@[simp, grind =] theorem nonCodeNeighborFinset_varBPrimeVert (Φ : ThreeSATInstance)
    (i : Fin Φ.numVars) (m : Fin 12) : nonCodeNeighborFinset Φ (varBPrimeVert Φ i m) =
      {varCycleVert Φ i (bPrimeFst m), varCycleVert Φ i (bPrimeSnd m)} := by
  have h1 : (varBPrimeVert Φ i m).1 < 60 * Φ.numVars := (by dsimp [varBPrimeVert]; omega)
  have h2 : ¬((varBPrimeVert Φ i m).1 % 60 < 24) := (by dsimp [varBPrimeVert]; omega)
  have h3 : ¬((varBPrimeVert Φ i m).1 % 60 < 48) := (by dsimp [varBPrimeVert]; omega)
  have hi : (⟨(varBPrimeVert Φ i m).1 / 60, by omega⟩ : Fin Φ.numVars) = i := by
    ext; dsimp [varBPrimeVert]; omega
  have hm : (⟨(varBPrimeVert Φ i m).1 % 60 - 48, by omega⟩ : Fin 12) = m := by
    ext; dsimp [varBPrimeVert]; omega
  simp [nonCodeNeighborFinset, h1, h2, h3, hi, hm]
@[simp, grind =] theorem nonCodeNeighborFinset_clauseZVert (Φ : ThreeSATInstance) (q : Fin
    Φ.clauses.length) (w : Fin 494) : nonCodeNeighborFinset Φ (clauseZVert Φ q w) =
    clauseNeighborFinset Φ q := by
  have h1 : ¬((clauseZVert Φ q w).1 < 60 * Φ.numVars) := (by dsimp [clauseZVert]; omega)
  have hq : (⟨((clauseZVert Φ q w).1 - 60 * Φ.numVars) / 494, by
    have := (clauseZVert Φ q w).2; dsimp [twoRegularNumVerts] at this; omega⟩ :
      Fin Φ.clauses.length) = q := (by ext; dsimp [clauseZVert]; omega)
  simp [nonCodeNeighborFinset, h1, hq]
theorem eq_var_or_clause_vert (Φ : ThreeSATInstance) (u : Fin (twoRegularNumVerts Φ)) : (∃ i j, u =
    varCycleVert Φ i j) ∨ (∃ i j, u = varBVert Φ i j) ∨ (∃ i m, u = varBPrimeVert Φ i m) ∨ (∃ q w, u
    = clauseZVert Φ q w) := by
  by_cases hvar : u.1 < 60 * Φ.numVars
  · let i : Fin Φ.numVars := ⟨u.1 / 60, by omega⟩; by_cases hk24 : u.1 % 60 < 24
    · exact Or.inl ⟨i, ⟨u.1 % 60, hk24⟩, by ext; dsimp [varCycleVert, i]; omega⟩
    · by_cases hk48 : u.1 % 60 < 48
      · exact Or.inr (Or.inl ⟨i, ⟨u.1 % 60 - 24, by omega⟩, by ext; dsimp [varBVert, i]; omega⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨i, ⟨u.1 % 60 - 48, by omega⟩, by ext; dsimp [varBPrimeVert, i]; omega⟩))
  · have hu := u.2; dsimp [twoRegularNumVerts] at hu; let d := u.1 - 60 * Φ.numVars
    exact Or.inr (Or.inr (Or.inr
      ⟨⟨d / 494, by omega⟩, ⟨d % 494, by omega⟩, by ext; dsimp [clauseZVert, d]; omega⟩))
theorem eq_varB_or_BPrime_of_lt {u : Fin (twoRegularNumVerts Φ)} (hu : u ∉ twoRegularCode Φ) (hlt :
    u.1 < 60 * Φ.numVars) : (∃ i j, u = varBVert Φ i j) ∨ (∃ i m, u = varBPrimeVert Φ i m) := by
  rcases eq_var_or_clause_vert Φ u with
    ⟨i, j, rfl⟩ | h | h | ⟨q, w, rfl⟩
  · exact (hu (varCycleVert_mem_twoRegularCode Φ i j)).elim
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; dsimp [clauseZVert] at hlt; omega
theorem eq_clauseZVert_of_not_lt {u : Fin (twoRegularNumVerts Φ)} (hnlt : ¬(u.1 < 60 * Φ.numVars)) :
    ∃ q w, u = clauseZVert Φ q w := by
  rcases eq_var_or_clause_vert Φ u with
    ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, m, rfl⟩ | h
  · exfalso; dsimp [varCycleVert] at hnlt; omega
  · exfalso; dsimp [varBVert] at hnlt; omega
  · exfalso; dsimp [varBPrimeVert] at hnlt; omega
  · exact h
theorem nonCodeNeighborFinset_eq_empty_of_mem_code {u : Fin (twoRegularNumVerts Φ)} (hu : u ∈
    twoRegularCode Φ) : nonCodeNeighborFinset Φ u = ∅ := by
  rcases mem_twoRegularCode_iff_exists.mp hu with ⟨i, j, rfl⟩
  exact nonCodeNeighborFinset_varCycleVert Φ i j
theorem nonCodeNeighborFinset_subset_twoRegularCode (Φ : ThreeSATInstance) (u : Fin
    (twoRegularNumVerts Φ)) : nonCodeNeighborFinset Φ u ⊆ twoRegularCode Φ := by
  rcases eq_var_or_clause_vert Φ u with
    ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, m, rfl⟩ | ⟨q, w, rfl⟩
  · simp
  · rw [nonCodeNeighborFinset_varBVert, insert_subset_iff, singleton_subset_iff]
    exact ⟨varCycleVert_mem_twoRegularCode Φ i j, varCycleVert_mem_twoRegularCode Φ i _⟩
  · rw [nonCodeNeighborFinset_varBPrimeVert, insert_subset_iff, singleton_subset_iff]
    exact ⟨varCycleVert_mem_twoRegularCode Φ i _, varCycleVert_mem_twoRegularCode Φ i _⟩
  · rw [nonCodeNeighborFinset_clauseZVert]; exact clauseNeighborFinset_subset_twoRegularCode Φ q
/-- Cycle adjacency relation along each disjoint variable 24-cycle in $C_\phi$. -/
def codeCycleAdj (Φ : ThreeSATInstance) (u v : Fin (twoRegularNumVerts Φ)) : Prop :=
  ∃ (i : Fin Φ.numVars) (j : Fin 24), u = varCycleVert Φ i j ∧
    (v = varCycleVert Φ i (cycleNext j) ∨ v = varCycleVert Φ i (cyclePrev j))
theorem codeCycleAdj_symm {u v : Fin (twoRegularNumVerts Φ)} (h : codeCycleAdj Φ u v) : codeCycleAdj
    Φ v u := by
  rcases h with ⟨i, j, rfl, rfl | rfl⟩
  · exact ⟨i, cycleNext j, rfl, Or.inr (congrArg (varCycleVert Φ i) (cyclePrev_cycleNext j).symm)⟩
  · exact ⟨i, cyclePrev j, rfl, Or.inl (congrArg (varCycleVert Φ i) (cycleNext_cyclePrev j).symm)⟩
theorem codeCycleAdj_irrefl (Φ : ThreeSATInstance) (u : Fin (twoRegularNumVerts Φ)) : ¬codeCycleAdj
    Φ u u := by
  rintro ⟨i, j, rfl, h | h⟩
  · exact cycleNext_ne_self j (varCycleVert_inj.mp h).2.symm
  · exact cyclePrev_ne_self j (varCycleVert_inj.mp h).2.symm
theorem mem_twoRegularCode_of_codeCycleAdj {u v : Fin (twoRegularNumVerts Φ)} (h : codeCycleAdj Φ u
    v) : u ∈ twoRegularCode Φ ∧ v ∈ twoRegularCode Φ := by
  rcases h with ⟨i, j, rfl, rfl | rfl⟩ <;>
    exact ⟨varCycleVert_mem_twoRegularCode Φ i _, varCycleVert_mem_twoRegularCode Φ i _⟩
lemma twoRegularGraphAdj_symm {u v : Fin (twoRegularNumVerts Φ)} (h : codeCycleAdj Φ u v ∨ v ∈
    nonCodeNeighborFinset Φ u ∨ u ∈ nonCodeNeighborFinset Φ v) : codeCycleAdj Φ v u ∨ u ∈
    nonCodeNeighborFinset Φ v ∨ v ∈ nonCodeNeighborFinset Φ u := by
  rcases h with hc | h1 | h2
  · exact Or.inl (codeCycleAdj_symm hc)
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)
/-- Underlying undirected reduction graph $G_\phi$ on `twoRegularNumVerts Φ` vertices. -/
def twoRegularGraph (Φ : ThreeSATInstance) : SimpleGraph (Fin (twoRegularNumVerts Φ)) where
  Adj u v :=
    codeCycleAdj Φ u v ∨ v ∈ nonCodeNeighborFinset Φ u ∨ u ∈ nonCodeNeighborFinset Φ v
  symm := ⟨fun _ _ h ↦ twoRegularGraphAdj_symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with hc | h1 | h1
    · exact codeCycleAdj_irrefl Φ u hc
    · have hu := nonCodeNeighborFinset_subset_twoRegularCode Φ u h1
      rw [nonCodeNeighborFinset_eq_empty_of_mem_code hu] at h1; exact Finset.notMem_empty u h1
    · have hu := nonCodeNeighborFinset_subset_twoRegularCode Φ u h1
      rw [nonCodeNeighborFinset_eq_empty_of_mem_code hu] at h1; exact Finset.notMem_empty u h1⟩
/-- The reduction instance $(G_\phi, C_\phi)$ associated to a 3-CNF formula `Φ`. -/
def twoRegularIdCodeOf (Φ : ThreeSATInstance) : IdCodeInstance where
  numVerts := twoRegularNumVerts Φ
  graph := twoRegularGraph Φ
  code := twoRegularCode Φ
theorem twoRegularIdCodeOf_numVerts (Φ : ThreeSATInstance) :
    (twoRegularIdCodeOf Φ).numVerts = 60 * Φ.numVars + 494 * Φ.clauses.length := rfl
@[simp, grind =] theorem twoRegularIdCodeOf_graph (Φ : ThreeSATInstance) :
    (twoRegularIdCodeOf Φ).graph = twoRegularGraph Φ := rfl
@[simp, grind =] theorem twoRegularIdCodeOf_code (Φ : ThreeSATInstance) :
    (twoRegularIdCodeOf Φ).code = twoRegularCode Φ := rfl
/-- The code size `|(twoRegularIdCodeOf Φ).code|` is $24r$. -/
theorem card_code_twoRegularIdCodeOf (Φ : ThreeSATInstance) : (twoRegularIdCodeOf
    Φ).code.card = 24 * Φ.numVars := by simp [twoRegularIdCodeOf, twoRegularCode, Nat.mul_comm]
/-- The code size `|(twoRegularIdCodeOf Φ).code|` is always even. -/
theorem even_card_code_twoRegularIdCodeOf (Φ : ThreeSATInstance) : Even (twoRegularIdCodeOf
    Φ).code.card := by rw [card_code_twoRegularIdCodeOf]; exact ⟨12 * Φ.numVars, by omega⟩
/-- Whenever `0 < Φ.numVars`, the designated code of `twoRegularIdCodeOf Φ` is non-empty
(`IsCode`). -/
theorem isCode_twoRegularIdCodeOf {Φ : ThreeSATInstance} (hVars : 0 < Φ.numVars) :
    IsCode (twoRegularIdCodeOf Φ).codeSet := by
  rw [IdCodeInstance.isCode_codeSet_iff, ← Finset.card_pos, card_code_twoRegularIdCodeOf]
  omega
theorem twoRegularGraph_adj_of_mem_code {u v : Fin (twoRegularNumVerts Φ)} (hu : u ∈ twoRegularCode
    Φ) (hv : v ∈ twoRegularCode Φ) : (twoRegularGraph Φ).Adj u v ↔ codeCycleAdj Φ u v := by
  dsimp [twoRegularGraph]; rw [nonCodeNeighborFinset_eq_empty_of_mem_code hu,
    nonCodeNeighborFinset_eq_empty_of_mem_code hv]; simp
@[simp, grind =] theorem twoRegularGraph_adj_varCycleVert (Φ : ThreeSATInstance) (i₁ i₂ : Fin
    Φ.numVars) (j₁ j₂ : Fin 24) : (twoRegularGraph Φ).Adj (varCycleVert Φ i₁ j₁) (varCycleVert Φ i₂
    j₂) ↔ i₁ = i₂ ∧ (j₂ = cycleNext j₁ ∨ j₂ = cyclePrev j₁) := by
  rw [twoRegularGraph_adj_of_mem_code (varCycleVert_mem_twoRegularCode Φ i₁ j₁)
    (varCycleVert_mem_twoRegularCode Φ i₂ j₂)]; dsimp [codeCycleAdj]
  constructor
  · rintro ⟨i, j, h1, h2⟩; rcases varCycleVert_inj.mp h1 with ⟨rfl, rfl⟩
    rcases h2 with hnext | hprev
    · exact ⟨(varCycleVert_inj.mp hnext).1.symm, Or.inl (varCycleVert_inj.mp hnext).2⟩
    · exact ⟨(varCycleVert_inj.mp hprev).1.symm, Or.inr (varCycleVert_inj.mp hprev).2⟩
  · rintro ⟨rfl, h | h⟩
    · exact ⟨i₁, j₁, rfl, Or.inl (by rw [h])⟩
    · exact ⟨i₁, j₁, rfl, Or.inr (by rw [h])⟩
theorem twoRegularGraph_adj_of_notMem_of_mem {u c : Fin (twoRegularNumVerts Φ)} (hu : u ∉
    twoRegularCode Φ) (hc : c ∈ twoRegularCode Φ) : (twoRegularGraph Φ).Adj u c ↔ c ∈
    nonCodeNeighborFinset Φ u := by
  dsimp [twoRegularGraph]; rw [nonCodeNeighborFinset_eq_empty_of_mem_code hc]
  have hnc : ¬codeCycleAdj Φ u c := fun h ↦ hu (mem_twoRegularCode_of_codeCycleAdj h).1; simp [hnc]
theorem codeNeighborSet_twoRegularGraph_of_notMem {u : Fin (twoRegularNumVerts Φ)} (hu : u ∉
    twoRegularCode Φ) : codeNeighborSet (twoRegularGraph Φ) (twoRegularCode Φ : Set (Fin
    (twoRegularNumVerts Φ))) u = (nonCodeNeighborFinset Φ u : Set (Fin (twoRegularNumVerts Φ))) :=
    by
  ext c; change ((twoRegularGraph Φ).Adj u c ∧ c ∈ twoRegularCode Φ) ↔ c ∈ nonCodeNeighborFinset Φ u
  exact ⟨fun ⟨hadj, hc⟩ ↦ (twoRegularGraph_adj_of_notMem_of_mem hu hc).mp hadj, fun hmem ↦
    let hc := nonCodeNeighborFinset_subset_twoRegularCode Φ u hmem
    ⟨(twoRegularGraph_adj_of_notMem_of_mem hu hc).mpr hmem, hc⟩⟩
theorem filter_twoRegularCode_adj_varCycleVert (Φ : ThreeSATInstance) (i : Fin Φ.numVars)
    (j : Fin 24) : ((twoRegularCode Φ).filter fun v ↦
    let _ := Classical.decRel (twoRegularGraph Φ).Adj;
      decide ((twoRegularGraph Φ).Adj (varCycleVert Φ i j) v)) =
      {varCycleVert Φ i (cycleNext j), varCycleVert Φ i (cyclePrev j)} := by
  ext v; simp only [mem_filter, decide_eq_true_eq, mem_insert, mem_singleton]; constructor
  · rintro ⟨hv, hadj⟩; rcases mem_twoRegularCode_iff_exists.mp hv with ⟨i', j', rfl⟩
    rcases (twoRegularGraph_adj_varCycleVert Φ i i' j j').mp hadj with ⟨rfl, rfl
      | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨varCycleVert_mem_twoRegularCode Φ i _,
        (twoRegularGraph_adj_varCycleVert Φ i i j _).mpr ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨varCycleVert_mem_twoRegularCode Φ i _,
        (twoRegularGraph_adj_varCycleVert Φ i i j _).mpr ⟨rfl, Or.inr rfl⟩⟩
/-- The code-induced subgraph $G_\phi[C_\phi]$ of `twoRegularIdCodeOf Φ` is $2$-regular. -/
theorem isCodeRegularOfDegree_twoRegularIdCodeOf (Φ : ThreeSATInstance) : (twoRegularIdCodeOf
    Φ).IsCodeRegularOfDegree 2 := by
  rw [isCodeRegularOfDegree_iff_forall_codeDegree]; intro u hu
  rcases mem_twoRegularCode_iff_exists.mp hu with ⟨i, j, rfl⟩
  change ((twoRegularCode Φ).filter fun v ↦
    let _ := Classical.decRel (twoRegularGraph Φ).Adj
    decide ((twoRegularGraph Φ).Adj (varCycleVert Φ i j) v)).card = 2
  rw [filter_twoRegularCode_adj_varCycleVert]
  exact Finset.card_pair fun h ↦ cycleNext_ne_cyclePrev j (varCycleVert_inj.mp h).2
/-- The code-induced subgraph $G_\phi[C_\phi]$ of `twoRegularIdCodeOf Φ` is bipartite. -/
theorem isBipartite_codeSubgraph_twoRegularIdCodeOf (Φ : ThreeSATInstance) : (twoRegularIdCodeOf
    Φ).codeSubgraph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun u ↦ (⟨(u.1.1 % 60) % 2, by omega⟩ : Fin 2)) ?_⟩
  intro u v hadj; rw [IdCodeInstance.codeSubgraph_adj, twoRegularIdCodeOf_graph] at hadj
  rcases mem_twoRegularCode_iff_exists.mp u.2 with ⟨i₁, j₁, hu⟩
  rcases mem_twoRegularCode_iff_exists.mp v.2 with ⟨i₂, j₂, hv⟩
  rw [← hu, ← hv, twoRegularGraph_adj_varCycleVert] at hadj; rcases hadj with ⟨rfl, rfl | rfl⟩
  · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; rw [← hu, ← hv] at hval
    have hm1 : (varCycleVert Φ i₁ j₁).1 % 60 = j₁.1 := (by dsimp [varCycleVert]; omega)
    have hm2 : (varCycleVert Φ i₁ (cycleNext j₁)).1 % 60 = (cycleNext j₁).1 := by
      dsimp [varCycleVert]; omega
    rw [hm1, hm2] at hval; exact cycleNext_mod_two j₁ hval.symm
  · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; rw [← hu, ← hv] at hval
    have hm1 : (varCycleVert Φ i₁ j₁).1 % 60 = j₁.1 := (by dsimp [varCycleVert]; omega)
    have hm2 : (varCycleVert Φ i₁ (cyclePrev j₁)).1 % 60 = (cyclePrev j₁).1 := by
      dsimp [varCycleVert]; omega
    rw [hm1, hm2] at hval; exact cyclePrev_mod_two j₁ hval.symm

end Papers.arxiv_2608_26593
