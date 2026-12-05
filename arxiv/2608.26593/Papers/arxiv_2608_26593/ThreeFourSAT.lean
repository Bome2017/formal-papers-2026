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

public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $(3,4)$-SAT and Tovey's $\mathrm{NP}$-Completeness Theorem

Formalizes the $(3,4)$-SAT decision problem and Tovey's theorem establishing that $(3,4)$-SAT is
unconditionally $\mathrm{NP}$-complete under standard Lean axioms, providing the complexity
foundation for the reduction from $(3,4)$-SAT to the oriented identifying code problem on
$2$-regular graphs (`Papers/arxiv-2608.26593`). A 3-CNF instance `Φ : ThreeSATInstance` belongs to
$(3,4)$-SAT (`IsThreeFourSAT Φ`) if every clause contains three literals on three distinct
variables (`clauseHasDistinctVars`) and each variable occurs in at most four clauses
(`varClauseCount Φ v ≤ 4`).

## Main declarations
- **$(3,4)$-SAT predicates and languages**: `clauseHasDistinctVars`, `clauseContainsVar`,
  `varClauseCount`, `IsThreeFourSAT`, `IsWeakThreeFourSAT`, `threeFourSATLanguage`,
  `weakThreeFourSATLanguage`, `satWitnessThreeFourSAT`, `unsatWitnessThreeFourSAT`,
  `exists_mem_and_not_mem_threeFourSATLanguage`.
- **Polynomial-time recognition and $\mathrm{NP}$-membership**:
  `computableInPolyTime_isThreeFourSAT`, `inP_isThreeFourSAT`, `threeFourSATLanguage_inNP`,
  `computableInPolyTime_isWeakThreeFourSAT`, `inP_isWeakThreeFourSAT`,
  `weakThreeFourSATLanguage_inNP`.
- **Uniform polynomial-time Tovey reduction and $\mathrm{NP}$-completeness**: `toThreeFourSAT`,
  `isThreeFourSAT_toThreeFourSAT`, `toThreeFourSAT_isSatisfiable_iff`,
  `toThreeFourSAT_mem_threeFourSATLanguage_iff`, `computableInPolyTime_toThreeFourSAT`,
  `polyTimeManyOneReducible_threeSAT_threeFourSAT`, `threeFourSATLanguage_isNPHard`,
  `threeFourSATLanguage_isNPComplete`, `weakThreeFourSATLanguage_isNPHard`,
  `weakThreeFourSATLanguage_isNPComplete`.

## Source correspondence
- Soura Sena Das and Sagnik Sen, *On identifying codes on oriented graphs*, `arXiv:2608.26593v1`,
  Section 2 (definition of $(3,4)$-SAT and Tovey's $\mathrm{NP}$-completeness theorem).
- Craig A. Tovey, *A simplified NP-complete satisfiability problem*, Discrete Applied Mathematics
  8 (1984), no. 1, 85–89.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2608_26593
open Computability

/-! ### Section 1: $(3,4)$-SAT Predicates, Occurrence Counts, and Decision Languages -/

/-- A 3-SAT clause `c` has distinct variables if its three literals occur on three pairwise
distinct variables. -/
def clauseHasDistinctVars {n : ℕ} (c : ThreeSATClause n) : Prop :=
  c.1.1.1 ≠ c.2.1.1.1 ∧ c.1.1.1 ≠ c.2.2.1.1 ∧ c.2.1.1.1 ≠ c.2.2.1.1
lemma clauseHasDistinctVars_def {n : ℕ} (c : ThreeSATClause n) :
    clauseHasDistinctVars c =
      (c.1.1.1 ≠ c.2.1.1.1 ∧ c.1.1.1 ≠ c.2.2.1.1 ∧ c.2.1.1.1 ≠ c.2.2.1.1) := rfl
@[simp, grind =] lemma clauseHasDistinctVars_iff {n : ℕ} {c : ThreeSATClause n} :
    clauseHasDistinctVars c ↔
      c.1.1.1 ≠ c.2.1.1.1 ∧ c.1.1.1 ≠ c.2.2.1.1 ∧ c.2.1.1.1 ≠ c.2.2.1.1 := Iff.rfl
/-- Decidability of `clauseHasDistinctVars`. -/
instance instDecidableClauseHasDistinctVars {n : ℕ} (c : ThreeSATClause n) :
    Decidable (clauseHasDistinctVars c) :=
  inferInstanceAs (Decidable (c.1.1.1 ≠ c.2.1.1.1 ∧ c.1.1.1 ≠ c.2.2.1.1 ∧ c.2.1.1.1 ≠ c.2.2.1.1))
/-- Boolean test checking whether variable `v : Fin n` occurs in at least one of the three literals
of clause `c : ThreeSATClause n`. -/
def clauseContainsVar {n : ℕ} (c : ThreeSATClause n) (v : Fin n) : Bool :=
  decide (c.1.1.1 = v) || decide (c.2.1.1.1 = v) || decide (c.2.2.1.1 = v)
lemma clauseContainsVar_def {n : ℕ} (c : ThreeSATClause n) (v : Fin n) :
    clauseContainsVar c v =
      (decide (c.1.1.1 = v) || decide (c.2.1.1.1 = v) || decide (c.2.2.1.1 = v)) := rfl
@[simp, grind =] lemma clauseContainsVar_iff {n : ℕ} {c : ThreeSATClause n} {v : Fin n} :
    clauseContainsVar c v = true ↔ c.1.1.1 = v.1 ∨ c.2.1.1.1 = v.1 ∨ c.2.2.1.1 = v.1 := by
  simp only [clauseContainsVar, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
/-- Number of clauses in `Φ : ThreeSATInstance` in which variable `v : Fin Φ.numVars` occurs. -/
def varClauseCount (Φ : ThreeSATInstance) (v : Fin Φ.numVars) : ℕ :=
  (Φ.clauses.filter fun c ↦ clauseContainsVar c v).length
lemma varClauseCount_def (Φ : ThreeSATInstance) (v : Fin Φ.numVars) :
    varClauseCount Φ v = (Φ.clauses.filter fun c ↦ clauseContainsVar c v).length := rfl
/-- A `ThreeSATInstance` is in $(3,4)$-SAT if every clause has three distinct variables and every
variable occurs in at most four clauses. -/
def IsThreeFourSAT (Φ : ThreeSATInstance) : Prop :=
  (∀ c ∈ Φ.clauses, clauseHasDistinctVars c) ∧ ∀ v : Fin Φ.numVars, varClauseCount Φ v ≤ 4
lemma isThreeFourSAT_def (Φ : ThreeSATInstance) :
    IsThreeFourSAT Φ = ((∀ c ∈ Φ.clauses, clauseHasDistinctVars c) ∧
      ∀ v : Fin Φ.numVars, varClauseCount Φ v ≤ 4) := rfl
@[simp, grind =] lemma isThreeFourSAT_iff {Φ : ThreeSATInstance} :
    IsThreeFourSAT Φ ↔ (∀ c ∈ Φ.clauses, clauseHasDistinctVars c) ∧
      ∀ v : Fin Φ.numVars, varClauseCount Φ v ≤ 4 := Iff.rfl
/-- Weak $(3,4)$-SAT structural predicate requiring that every variable occurs in at most four
clauses (without restricting duplicate variables within a single clause). -/
def IsWeakThreeFourSAT (Φ : ThreeSATInstance) : Prop :=
  ∀ v : Fin Φ.numVars, varClauseCount Φ v ≤ 4
lemma isWeakThreeFourSAT_def (Φ : ThreeSATInstance) :
    IsWeakThreeFourSAT Φ = (∀ v : Fin Φ.numVars, varClauseCount Φ v ≤ 4) := rfl
@[simp, grind =] lemma isWeakThreeFourSAT_iff {Φ : ThreeSATInstance} :
    IsWeakThreeFourSAT Φ ↔ ∀ v : Fin Φ.numVars, varClauseCount Φ v ≤ 4 := Iff.rfl
/-- Decidability of `IsWeakThreeFourSAT`. -/
instance instDecidableIsWeakThreeFourSAT (Φ : ThreeSATInstance) :
    Decidable (IsWeakThreeFourSAT Φ) :=
  decidable_of_iff
    ((List.finRange Φ.numVars).all (fun v ↦ decide (varClauseCount Φ v ≤ 4)) = true)
    (by simp [isWeakThreeFourSAT_iff])
/-- Decidability of `IsThreeFourSAT`. -/
instance instDecidableIsThreeFourSAT (Φ : ThreeSATInstance) : Decidable (IsThreeFourSAT Φ) :=
  @instDecidableAnd _ _ (List.decidableBAll clauseHasDistinctVars Φ.clauses)
    (instDecidableIsWeakThreeFourSAT Φ)
/-- Every strict $(3,4)$-SAT instance satisfies `IsWeakThreeFourSAT`. -/
theorem IsThreeFourSAT.isWeakThreeFourSAT {Φ : ThreeSATInstance} (h : IsThreeFourSAT Φ) :
    IsWeakThreeFourSAT Φ := h.2
/-- The $(3,4)$-SAT decision language: satisfiable 3-SAT instances satisfying `IsThreeFourSAT`. -/
def threeFourSATLanguage : Set ThreeSATInstance := {Φ | IsThreeFourSAT Φ ∧ Φ.IsSatisfiable}
lemma threeFourSATLanguage_def :
    threeFourSATLanguage = {Φ : ThreeSATInstance | IsThreeFourSAT Φ ∧ Φ.IsSatisfiable} := rfl
@[simp, grind =] lemma mem_threeFourSATLanguage_iff {Φ : ThreeSATInstance} :
    Φ ∈ threeFourSATLanguage ↔ IsThreeFourSAT Φ ∧ Φ.IsSatisfiable := Iff.rfl
/-- The weak $(3,4)$-SAT decision language: satisfiable 3-SAT instances in which every variable
appears in at most four clauses. -/
def weakThreeFourSATLanguage : Set ThreeSATInstance := {Φ | IsWeakThreeFourSAT Φ ∧ Φ.IsSatisfiable}
lemma weakThreeFourSATLanguage_def :
    weakThreeFourSATLanguage =
      {Φ : ThreeSATInstance | IsWeakThreeFourSAT Φ ∧ Φ.IsSatisfiable} := rfl
@[simp, grind =] lemma mem_weakThreeFourSATLanguage_iff {Φ : ThreeSATInstance} :
    Φ ∈ weakThreeFourSATLanguage ↔ IsWeakThreeFourSAT Φ ∧ Φ.IsSatisfiable := Iff.rfl
/-- Concrete satisfiable $(3,4)$-SAT witness: a single clause `(x₀ ∨ x₁ ∨ x₂)` on three distinct
variables. -/
def satWitnessThreeFourSAT : ThreeSATInstance :=
  ⟨3, [((⟨0, by omega⟩, true), (⟨1, by omega⟩, true), (⟨2, by omega⟩, true))]⟩
/-- `satWitnessThreeFourSAT` satisfies `IsThreeFourSAT`. -/
theorem isThreeFourSAT_satWitnessThreeFourSAT : IsThreeFourSAT satWitnessThreeFourSAT := by decide
/-- `satWitnessThreeFourSAT` is satisfiable. -/
theorem satWitnessThreeFourSAT_isSatisfiable : satWitnessThreeFourSAT.IsSatisfiable :=
  ⟨fun _ ↦ true, fun c hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact Or.inl rfl⟩
/-- `satWitnessThreeFourSAT` belongs to `threeFourSATLanguage`. -/
theorem satWitnessThreeFourSAT_mem : satWitnessThreeFourSAT ∈ threeFourSATLanguage :=
  ⟨isThreeFourSAT_satWitnessThreeFourSAT, satWitnessThreeFourSAT_isSatisfiable⟩
/-- `satWitnessThreeFourSAT` has a positive number of variables. -/
theorem satWitnessThreeFourSAT_numVars_pos : 0 < satWitnessThreeFourSAT.numVars := by
  dsimp [satWitnessThreeFourSAT]; omega

/-! ### Section 2: Polynomial-Time Recognition of $(3,4)$-SAT and $\mathrm{NP}$-Membership -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end LocalCombinators

private lemma list_range_succ_eq_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ]; (conv_lhs => rw [ih]); simp [List.range_succ]

private lemma length_filter_eq_count_range {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length =
      ((List.range L.length).filter fun j ↦ (L[j]?.map p).getD false).length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, list_range_succ_eq_cons, List.filter_cons, List.filter_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.filter_map]
    have hcongr : (List.range xs.length).filter
        ((fun j ↦ (((a :: xs)[j]?.map p).getD false)) ∘ (· + 1)) =
        (List.range xs.length).filter (fun j ↦ (xs[j]?.map p).getD false) :=
      List.filter_congr fun j _ ↦ by simp
    rw [hcongr]; cases p a <;> simp [ih]

private lemma computableInPolyTime_varClauseCount_nat :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ (p.1.clauses.filter
        fun c ↦ decide (c.1.1.1 = p.2) || decide (c.2.1.1.1 = p.2) ||
          decide (c.2.2.1.1 = p.2)).length) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ p.1.clauses.length) :=
    pfst.comp computableInPolyTime_numClauses_threeSAT
  have hv : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hΦj : ComputableInPolyTime (encodeProdList enc unaryUnit)
      (encodeProdList encodeThreeSAT unaryUnit)
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ (q.1.1, q.2)) := (pfst.comp pfst).prodMk psnd
  have h1 := hΦj.comp computableInPolyTime_clauseLit1Var
  have h2 := hΦj.comp computableInPolyTime_clauseLit2Var
  have h3 := hΦj.comp computableInPolyTime_clauseLit3Var
  refine (hbound.count_lt (((peq h1 hv).or (peq h2 hv)).or (peq h3 hv))).of_eq fun ⟨Φ, v⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  have heq : ∀ j ∈ List.range Φ.clauses.length,
      (decide (clauseLit1Var Φ j = v) || decide (clauseLit2Var Φ j = v) ||
        decide (clauseLit3Var Φ j = v)) =
      (Φ.clauses[j]?.map fun c ↦ decide (c.1.1.1 = v) || decide (c.2.1.1.1 = v) ||
        decide (c.2.2.1.1 = v)).getD false := fun j hj ↦ by
    have hjl := List.mem_range.mp hj
    simp [clauseLit1Var_of_lt hjl, clauseLit2Var_of_lt hjl, clauseLit3Var_of_lt hjl,
      List.getElem?_eq_getElem hjl]
  rw [List.filter_congr heq]; exact (length_filter_eq_count_range Φ.clauses _).symm

/-- Deciding `IsWeakThreeFourSAT Φ` is computable in polynomial time. -/
theorem computableInPolyTime_isWeakThreeFourSAT :
    ComputableInPolyTime encodeThreeSAT encodeBool (fun Φ ↦ decide (IsWeakThreeFourSAT Φ)) := by
  have hdeg := ple computableInPolyTime_varClauseCount_nat (pconst 4)
  refine (computableInPolyTime_numVars_threeSAT.forall_lt hdeg).of_eq fun Φ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, isWeakThreeFourSAT_iff,
    varClauseCount_def, clauseContainsVar_def]
  exact ⟨fun h v ↦ h v.1 v.2, fun h v hv ↦ h ⟨v, hv⟩⟩
/-- Deciding `IsThreeFourSAT Φ` is computable in polynomial time. -/
theorem computableInPolyTime_isThreeFourSAT :
    ComputableInPolyTime encodeThreeSAT encodeBool (fun Φ ↦ decide (IsThreeFourSAT Φ)) := by
  have hdistP :=
    ((peq computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit2Var).not.and
      (peq computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit3Var).not).and
      (peq computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit3Var).not
  refine ((computableInPolyTime_numClauses_threeSAT.forall_lt hdistP).and
    computableInPolyTime_isWeakThreeFourSAT).of_eq fun Φ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, isThreeFourSAT_iff, isWeakThreeFourSAT_iff]
  refine and_congr ⟨fun h c hc ↦ ?_, fun h j hj ↦ ?_⟩ Iff.rfl
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    simpa [clauseLit1Var_of_lt hj, clauseLit2Var_of_lt hj, clauseLit3Var_of_lt hj,
      clauseHasDistinctVars_iff, and_assoc] using h j hj
  · simpa [clauseLit1Var_of_lt hj, clauseLit2Var_of_lt hj, clauseLit3Var_of_lt hj,
      clauseHasDistinctVars_iff, and_assoc] using h (Φ.clauses[j]'hj) (List.getElem_mem hj)
/-- The structural property `{Φ | IsWeakThreeFourSAT Φ}` belongs to `InP encodeThreeSAT`. -/
theorem inP_isWeakThreeFourSAT : InP encodeThreeSAT {Φ | IsWeakThreeFourSAT Φ} := by
  simpa only [decide_eq_true_eq] using
    InP.of_bool_computableInPolyTime _ computableInPolyTime_isWeakThreeFourSAT
/-- The structural property `{Φ | IsThreeFourSAT Φ}` belongs to `InP encodeThreeSAT`. -/
theorem inP_isThreeFourSAT : InP encodeThreeSAT {Φ | IsThreeFourSAT Φ} := by
  simpa only [decide_eq_true_eq] using
    InP.of_bool_computableInPolyTime _ computableInPolyTime_isThreeFourSAT
/-- `weakThreeFourSATLanguage` belongs to `InNP encodeThreeSAT`. -/
theorem weakThreeFourSATLanguage_inNP : InNP encodeThreeSAT weakThreeFourSATLanguage := by
  have h := threeSATLanguage_inNP.inter_inP inP_isWeakThreeFourSAT
  rwa [show threeSATLanguage ∩ {Φ | IsWeakThreeFourSAT Φ} = weakThreeFourSATLanguage from
    Set.ext fun _ ↦ and_comm] at h
/-- `threeFourSATLanguage` belongs to `InNP encodeThreeSAT`. -/
theorem threeFourSATLanguage_inNP : InNP encodeThreeSAT threeFourSATLanguage := by
  have h := threeSATLanguage_inNP.inter_inP inP_isThreeFourSAT
  rwa [show threeSATLanguage ∩ {Φ | IsThreeFourSAT Φ} = threeFourSATLanguage from
    Set.ext fun _ ↦ and_comm] at h

/-! ### Section 3: Uniform Cyclic Tovey Reduction `toThreeFourSAT` -/

/-- Number of padded base variable cycles `n + 1` in `toThreeFourSAT`. -/
def toveyNumBase (Φ : ThreeSATInstance) : ℕ := Φ.numVars + 1
/-- Cycle length `L = 3 * m + 2` for each variable cycle in `toThreeFourSAT`. -/
def toveyCycleLen (Φ : ThreeSATInstance) : ℕ := 3 * Φ.clauses.length + 2
/-- Total number of `(variable, slot)` blocks `(n + 1) * (3 * m + 2)` in `toThreeFourSAT`. -/
def toveyNumBlocks (Φ : ThreeSATInstance) : ℕ := toveyNumBase Φ * toveyCycleLen Φ
/-- Total number of Boolean variables `7 * (n + 1) * (3 * m + 2)` in `toThreeFourSAT`. -/
def toveyNumVars (Φ : ThreeSATInstance) : ℕ := 7 * toveyNumBlocks Φ
/-- Successor block `(b / L) * L + ((b % L + 1) mod L)` along the `L`-cycle of `b / L`. -/
def toveyNextBlock (Φ : ThreeSATInstance) (b : ℕ) : ℕ :=
  let L := toveyCycleLen Φ; (b / L) * L + if b % L + 1 < L then b % L + 1 else 0
/-- Predecessor block `(b / L) * L + ((b % L + L - 1) mod L)` along the `L`-cycle of `b / L`. -/
def toveyPrevBlock (Φ : ThreeSATInstance) (b : ℕ) : ℕ :=
  let L := toveyCycleLen Φ; (b / L) * L + if b % L = 0 then L - 1 else b % L - 1

private lemma toveyCycleLen_ge_two (Φ : ThreeSATInstance) : 2 ≤ toveyCycleLen Φ := by
  simp only [toveyCycleLen]; omega
private lemma div_add_mod_toveyCycleLen (Φ : ThreeSATInstance) (b : ℕ) :
    (b / toveyCycleLen Φ) * toveyCycleLen Φ + b % toveyCycleLen Φ = b := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod b (toveyCycleLen Φ)
private lemma mod_toveyCycleLen_lt (Φ : ThreeSATInstance) (b : ℕ) :
    b % toveyCycleLen Φ < toveyCycleLen Φ :=
  Nat.mod_lt b (by have := toveyCycleLen_ge_two Φ; omega)
private lemma div_toveyCycleLen_lt {Φ : ThreeSATInstance} {b : ℕ} (hb : b < toveyNumBlocks Φ) :
    b / toveyCycleLen Φ < toveyNumBase Φ := by
  rw [Nat.div_lt_iff_lt_mul (by have := toveyCycleLen_ge_two Φ; omega)]; exact hb
lemma mul_toveyCycleLen_add_lt {Φ : ThreeSATInstance} {i s : ℕ}
    (hi : i < toveyNumBase Φ) (hs : s < toveyCycleLen Φ) :
    i * toveyCycleLen Φ + s < toveyNumBlocks Φ := by
  have h1 : (i + 1) * toveyCycleLen Φ ≤ toveyNumBase Φ * toveyCycleLen Φ :=
    Nat.mul_le_mul_right _ hi
  rw [Nat.add_one_mul] at h1; dsimp only [toveyNumBlocks]; omega
private lemma div_mod_toveyCycleLen {Φ : ThreeSATInstance} (i : ℕ) {s : ℕ}
    (hs : s < toveyCycleLen Φ) :
    (i * toveyCycleLen Φ + s) / toveyCycleLen Φ = i ∧
      (i * toveyCycleLen Φ + s) % toveyCycleLen Φ = s := by
  have hL : 0 < toveyCycleLen Φ := by have := toveyCycleLen_ge_two Φ; omega
  exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hs, Nat.add_zero],
    by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]⟩
lemma toveyNextBlock_lt {Φ : ThreeSATInstance} {b : ℕ} (hb : b < toveyNumBlocks Φ) :
    toveyNextBlock Φ b < toveyNumBlocks Φ := by
  apply mul_toveyCycleLen_add_lt (div_toveyCycleLen_lt hb)
  have := toveyCycleLen_ge_two Φ; split_ifs <;> omega
private lemma toveyNextBlock_div (Φ : ThreeSATInstance) (b : ℕ) :
    toveyNextBlock Φ b / toveyCycleLen Φ = b / toveyCycleLen Φ :=
  (div_mod_toveyCycleLen (b / toveyCycleLen Φ)
    (by have := toveyCycleLen_ge_two Φ; split_ifs <;> omega)).1
private lemma toveyNextBlock_mod (Φ : ThreeSATInstance) (b : ℕ) :
    toveyNextBlock Φ b % toveyCycleLen Φ =
      if b % toveyCycleLen Φ + 1 < toveyCycleLen Φ then b % toveyCycleLen Φ + 1 else 0 :=
  (div_mod_toveyCycleLen (b / toveyCycleLen Φ)
    (by have := toveyCycleLen_ge_two Φ; split_ifs <;> omega)).2
private lemma toveyNextBlock_ne (Φ : ThreeSATInstance) (b : ℕ) :
    toveyNextBlock Φ b ≠ b := fun heq ↦ by
  have hm := congrArg (· % toveyCycleLen Φ) heq; rw [toveyNextBlock_mod] at hm
  have := toveyCycleLen_ge_two Φ; have := mod_toveyCycleLen_lt Φ b; split_ifs at hm <;> omega
private lemma eq_toveyPrevBlock_of_toveyNextBlock_eq {Φ : ThreeSATInstance} {b b₀ : ℕ}
    (h : toveyNextBlock Φ b = b₀) : b = toveyPrevBlock Φ b₀ := by
  have hd : b / toveyCycleLen Φ = b₀ / toveyCycleLen Φ := by rw [← h, toveyNextBlock_div]
  have hm : (if b % toveyCycleLen Φ + 1 < toveyCycleLen Φ
      then b % toveyCycleLen Φ + 1 else 0) = b₀ % toveyCycleLen Φ := by rw [← h, toveyNextBlock_mod]
  have hL := toveyCycleLen_ge_two Φ; have hmb := mod_toveyCycleLen_lt Φ b
  have hmod_eq : b % toveyCycleLen Φ =
      if b₀ % toveyCycleLen Φ = 0 then toveyCycleLen Φ - 1 else b₀ % toveyCycleLen Φ - 1 := by
    split_ifs at hm ⊢ <;> omega
  rw [← div_add_mod_toveyCycleLen Φ b, hd, hmod_eq]; rfl

/-- Variable in `Fin (toveyNumVars Φ)` for block `b < toveyNumBlocks Φ` and role `r < 7`. -/
def toveyVar (Φ : ThreeSATInstance) (b r : ℕ)
    (hb : b < toveyNumBlocks Φ) (hr : r < 7) : Fin (toveyNumVars Φ) :=
  ⟨7 * b + r, by dsimp only [toveyNumVars]; omega⟩
/-- The `q`-th problem clause in `toThreeFourSAT Φ`, placing the three literals of `Φ.clauses[q]`
at distinct slot indices `3 * q`, `3 * q + 1`, and `3 * q + 2` along their variable cycles. -/
def toveyProblemClause (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) :
    ThreeSATClause (toveyNumVars Φ) :=
  let c := Φ.clauses[q.1]'q.2; let L := toveyCycleLen Φ
  have h1 : c.1.1.1 < toveyNumBase Φ := by dsimp [toveyNumBase]; omega
  have h2 : c.2.1.1.1 < toveyNumBase Φ := by dsimp [toveyNumBase]; omega
  have h3 : c.2.2.1.1 < toveyNumBase Φ := by dsimp [toveyNumBase]; omega
  ((toveyVar Φ (c.1.1.1 * L + 3 * q.1) 0
      (mul_toveyCycleLen_add_lt h1 (by dsimp [L, toveyCycleLen]; omega)) (by omega), c.1.2),
   (toveyVar Φ (c.2.1.1.1 * L + (3 * q.1 + 1)) 0
      (mul_toveyCycleLen_add_lt h2 (by dsimp [L, toveyCycleLen]; omega)) (by omega), c.2.1.2),
   (toveyVar Φ (c.2.2.1.1 * L + (3 * q.1 + 2)) 0
      (mul_toveyCycleLen_add_lt h3 (by dsimp [L, toveyCycleLen]; omega)) (by omega), c.2.2.2))
/-- The seven cycle-implication and false-forcing clauses for block `b : Fin (toveyNumBlocks Φ)`
in `toThreeFourSAT Φ`. -/
def toveyCycleBlockClauses (Φ : ThreeSATInstance) (b : Fin (toveyNumBlocks Φ)) :
    List (ThreeSATClause (toveyNumVars Φ)) :=
  let x := toveyVar Φ b.1 0 b.2 (by omega)
  let xNext := toveyVar Φ (toveyNextBlock Φ b.1) 0 (toveyNextBlock_lt b.2) (by omega)
  let f := toveyVar Φ b.1 1 b.2 (by omega); let a := toveyVar Φ b.1 2 b.2 (by omega)
  let bv := toveyVar Φ b.1 3 b.2 (by omega); let cv := toveyVar Φ b.1 4 b.2 (by omega)
  let dv := toveyVar Φ b.1 5 b.2 (by omega); let ev := toveyVar Φ b.1 6 b.2 (by omega)
  [((x, false), (xNext, true), (f, true)), ((f, false), (a, true), (bv, true)),
   ((f, false), (a, true), (bv, false)), ((f, false), (a, false), (cv, true)),
   ((a, false), (cv, false), (ev, true)), ((cv, false), (ev, false), (dv, true)),
   ((cv, false), (ev, false), (dv, false))]
/-- List of problem clauses in `toThreeFourSAT Φ`. -/
def toveyProblemClauses (Φ : ThreeSATInstance) : List (ThreeSATClause (toveyNumVars Φ)) :=
  (List.finRange Φ.clauses.length).map (toveyProblemClause Φ)
/-- List of all cycle and false-forcing clauses in `toThreeFourSAT Φ`. -/
def toveyCycleClauses (Φ : ThreeSATInstance) : List (ThreeSATClause (toveyNumVars Φ)) :=
  (List.finRange (toveyNumBlocks Φ)).flatMap (toveyCycleBlockClauses Φ)
/-- Tovey's uniform polynomial-time reduction from canonical 3-SAT to $(3,4)$-SAT. -/
def toThreeFourSAT (Φ : ThreeSATInstance) : ThreeSATInstance :=
  ⟨toveyNumVars Φ, toveyProblemClauses Φ ++ toveyCycleClauses Φ⟩
lemma toThreeFourSAT_def (Φ : ThreeSATInstance) :
    toThreeFourSAT Φ = ⟨toveyNumVars Φ, toveyProblemClauses Φ ++ toveyCycleClauses Φ⟩ := rfl
@[simp, grind =] lemma toThreeFourSAT_numVars (Φ : ThreeSATInstance) :
    (toThreeFourSAT Φ).numVars = toveyNumVars Φ := rfl
@[simp, grind =] lemma toThreeFourSAT_clauses (Φ : ThreeSATInstance) :
    (toThreeFourSAT Φ).clauses = toveyProblemClauses Φ ++ toveyCycleClauses Φ := rfl

/-! ### Section 4: Structural Correctness `isThreeFourSAT_toThreeFourSAT` -/

private lemma clauseHasDistinctVars_toveyProblemClause (Φ : ThreeSATInstance)
    (q : Fin Φ.clauses.length) : clauseHasDistinctVars (toveyProblemClause Φ q) := by
  have hs1 : 3 * q.1 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
  have hs2 : 3 * q.1 + 1 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
  have hs3 : 3 * q.1 + 2 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
  have hm1 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).1.1.1 hs1).2
  have hm2 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).2.1.1.1 hs2).2
  have hm3 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).2.2.1.1 hs3).2
  rw [clauseHasDistinctVars_iff]; dsimp only [toveyProblemClause, toveyVar]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmod := congrArg (· % toveyCycleLen Φ) (show
      (Φ.clauses[q.1]'q.2).1.1.1 * toveyCycleLen Φ + 3 * q.1 =
      (Φ.clauses[q.1]'q.2).2.1.1.1 * toveyCycleLen Φ + (3 * q.1 + 1) by omega); omega
  · have hmod := congrArg (· % toveyCycleLen Φ) (show
      (Φ.clauses[q.1]'q.2).1.1.1 * toveyCycleLen Φ + 3 * q.1 =
      (Φ.clauses[q.1]'q.2).2.2.1.1 * toveyCycleLen Φ + (3 * q.1 + 2) by omega); omega
  · have hmod := congrArg (· % toveyCycleLen Φ) (show
      (Φ.clauses[q.1]'q.2).2.1.1.1 * toveyCycleLen Φ + (3 * q.1 + 1) =
      (Φ.clauses[q.1]'q.2).2.2.1.1 * toveyCycleLen Φ + (3 * q.1 + 2) by omega); omega
private lemma clauseHasDistinctVars_toveyCycleBlockClauses (Φ : ThreeSATInstance)
    (b : Fin (toveyNumBlocks Φ)) {c : ThreeSATClause (toveyNumVars Φ)}
    (hc : c ∈ toveyCycleBlockClauses Φ b) : clauseHasDistinctVars c := by
  have hne := toveyNextBlock_ne Φ b.1
  simp only [toveyCycleBlockClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    { simp only [clauseHasDistinctVars_iff, toveyVar, ne_eq]; omega }
private lemma length_filter_cons {α : Type*} (x : α) (xs : List α) (p : α → Bool) :
    ((x :: xs).filter p).length = cond (p x) 1 0 + (xs.filter p).length := by
  rw [List.filter_cons]; cases p x <;> simp [Nat.add_comm]
private lemma length_filter_map {α β : Type*} (L : List α) (f : α → β) (p : β → Bool) :
    ((L.map f).filter p).length = (L.map fun x ↦ cond (p (f x)) 1 0).sum := by
  induction L with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons, length_filter_cons, List.map_cons, List.sum_cons, ih]
private lemma length_filter_flatMap {α β : Type*} (L : List α) (g : α → List β) (p : β → Bool) :
    ((L.flatMap g).filter p).length = (L.map fun x ↦ ((g x).filter p).length).sum := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]
private lemma sum_map_le_sum_map {α : Type*} {L : List α} {f g : α → ℕ}
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))
private lemma sum_map_add {α : Type*} (L : List α) (g₁ g₂ : α → ℕ) :
    (L.map fun x ↦ g₁ x + g₂ x).sum = (L.map g₁).sum + (L.map g₂).sum := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, ih]; omega
private lemma sum_map_ite_eq_le {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (a₀ : α) (c : ℕ) : (L.map fun x ↦ if x = a₀ then c else 0).sum ≤ c := by
  induction hnd with
  | nil => exact Nat.zero_le c
  | @cons a xs ha_not_mem _ ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a = a₀
    · subst ha
      have hzero : (xs.map fun x ↦ if x = a then c else 0).sum ≤ 0 :=
        le_trans (sum_map_le_sum_map (g := fun _ ↦ 0) fun x hx ↦ by
          rw [ite_eq_right (ha_not_mem x hx).symm]) (by simp)
      rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right ha, Nat.zero_add]; exact ih
private lemma cond_le_one (b : Bool) : cond b 1 0 ≤ 1 := by cases b <;> decide
private lemma decide_toveyVar_val_eq (b r : ℕ) (hr : r < 7) (v : ℕ) :
    decide (7 * b + r = v) = (decide (b = v / 7) && decide (r = v % 7)) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Bool.and_eq_true]; omega
private lemma decide_toveyVar_val_zero_eq (b v : ℕ) :
    decide (7 * b = v) = (decide (b = v / 7) && decide (0 = v % 7)) := by
  simpa using decide_toveyVar_val_eq b 0 (by omega) v
private lemma problemClause_containsVar_bound (Φ : ThreeSATInstance)
    (v : Fin (toveyNumVars Φ)) (q : Fin Φ.clauses.length) :
    cond (clauseContainsVar (toveyProblemClause Φ q) v) 1 0 ≤
      if v.1 % 7 = 0 then if q.1 = ((v.1 / 7) % toveyCycleLen Φ) / 3 then 1 else 0 else 0 := by
  cases h : clauseContainsVar (toveyProblemClause Φ q) v
  · exact Nat.zero_le _
  · rw [clauseContainsVar_iff] at h
    have hs1 : 3 * q.1 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
    have hs2 : 3 * q.1 + 1 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
    have hs3 : 3 * q.1 + 2 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
    have hm1 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).1.1.1 hs1).2
    have hm2 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).2.1.1.1 hs2).2
    have hm3 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).2.2.1.1 hs3).2
    dsimp only [toveyProblemClause, toveyVar] at h
    have hr : v.1 % 7 = 0 := by omega
    have hq : q.1 = ((v.1 / 7) % toveyCycleLen Φ) / 3 := by
      rcases h with h1 | h2 | h3
      · rw [show v.1 / 7 = (Φ.clauses[q.1]'q.2).1.1.1 * toveyCycleLen Φ + 3 * q.1 by omega, hm1]
        omega
      · rw [show v.1 / 7 = (Φ.clauses[q.1]'q.2).2.1.1.1 * toveyCycleLen Φ + (3 * q.1 + 1) by omega,
          hm2]; omega
      · rw [show v.1 / 7 = (Φ.clauses[q.1]'q.2).2.2.1.1 * toveyCycleLen Φ + (3 * q.1 + 2) by omega,
          hm3]; omega
    simp [hr, hq]
private lemma cycleBlock_containsVar_bound_role_zero (Φ : ThreeSATInstance)
    (v : Fin (toveyNumVars Φ)) (hr0 : v.1 % 7 = 0) (b : Fin (toveyNumBlocks Φ)) :
    ((toveyCycleBlockClauses Φ b).filter (fun c ↦ clauseContainsVar c v)).length ≤
      (if b.1 = v.1 / 7 then 1 else 0) + (if b.1 = toveyPrevBlock Φ (v.1 / 7) then 1 else 0) := by
  simp only [toveyCycleBlockClauses, length_filter_cons, List.filter_nil, List.length_nil,
    Nat.add_zero, clauseContainsVar, toveyVar,
    decide_toveyVar_val_zero_eq _ v.1, decide_toveyVar_val_eq _ 1 (by omega) v.1,
    decide_toveyVar_val_eq _ 2 (by omega) v.1, decide_toveyVar_val_eq _ 3 (by omega) v.1,
    decide_toveyVar_val_eq _ 4 (by omega) v.1, decide_toveyVar_val_eq _ 5 (by omega) v.1,
    decide_toveyVar_val_eq _ 6 (by omega) v.1, hr0]
  simp only [decide_true, Bool.and_true,
    show decide (1 = 0) = false from rfl, show decide (2 = 0) = false from rfl,
    show decide (3 = 0) = false from rfl, show decide (4 = 0) = false from rfl,
    show decide (5 = 0) = false from rfl, show decide (6 = 0) = false from rfl,
    Bool.and_false, Bool.or_false, Bool.cond_false, Nat.add_zero]
  by_cases hb : b.1 = v.1 / 7
  · rw [ite_eq_left hb]; exact le_trans (cond_le_one _) (Nat.le_add_right 1 _)
  · by_cases hnext : toveyNextBlock Φ b.1 = v.1 / 7
    · rw [ite_eq_left (eq_toveyPrevBlock_of_toveyNextBlock_eq hnext)]
      exact le_trans (cond_le_one _) (Nat.le_add_left 1 _)
    · simp [hb, hnext]
private lemma cycleBlock_containsVar_bound_role_pos (Φ : ThreeSATInstance)
    (v : Fin (toveyNumVars Φ)) (hr0 : v.1 % 7 ≠ 0) (b : Fin (toveyNumBlocks Φ)) :
    ((toveyCycleBlockClauses Φ b).filter (fun c ↦ clauseContainsVar c v)).length ≤
      if b.1 = v.1 / 7 then 4 else 0 := by
  have h0 : decide (0 = v.1 % 7) = false := decide_eq_false (Ne.symm hr0)
  simp only [toveyCycleBlockClauses, length_filter_cons, List.filter_nil, List.length_nil,
    Nat.add_zero, clauseContainsVar, toveyVar,
    decide_toveyVar_val_zero_eq _ v.1, decide_toveyVar_val_eq _ 1 (by omega) v.1,
    decide_toveyVar_val_eq _ 2 (by omega) v.1, decide_toveyVar_val_eq _ 3 (by omega) v.1,
    decide_toveyVar_val_eq _ 4 (by omega) v.1, decide_toveyVar_val_eq _ 5 (by omega) v.1,
    decide_toveyVar_val_eq _ 6 (by omega) v.1, h0, Bool.and_false, Bool.false_or]
  by_cases hb : b.1 = v.1 / 7
  · simp only [hb, decide_true, Bool.true_and, ↓reduceIte]
    have hmod : v.1 % 7 = 1 ∨ v.1 % 7 = 2 ∨ v.1 % 7 = 3 ∨
        v.1 % 7 = 4 ∨ v.1 % 7 = 5 ∨ v.1 % 7 = 6 := by omega
    rcases hmod with h | h | h | h | h | h <;> rw [h] <;> decide
  · simp [hb]
private lemma sum_finRange_indicator_le (K a₀ c : ℕ) :
    ((List.finRange K).map fun x : Fin K ↦ if x.1 = a₀ then c else 0).sum ≤ c := by
  by_cases ha : a₀ < K
  · have heq : (fun x : Fin K ↦ if x.1 = a₀ then c else 0) =
        (fun x : Fin K ↦ if x = ⟨a₀, ha⟩ then c else 0) := funext fun x ↦ by simp [Fin.ext_iff]
    rw [heq]; exact sum_map_ite_eq_le (List.nodup_finRange K) ⟨a₀, ha⟩ c
  · have hzero : ∀ x ∈ List.finRange K, (if x.1 = a₀ then c else 0) = 0 := fun x _ ↦ by
      have := x.2; split_ifs <;> omega
    have hsum := sum_map_le_sum_map (L := List.finRange K) (g := fun _ ↦ 0)
      fun x hx ↦ le_of_eq (hzero x hx)
    simp only [List.map_const', List.sum_replicate, smul_zero] at hsum; omega

/-- For every 3-SAT instance `Φ`, `toThreeFourSAT Φ` satisfies `IsThreeFourSAT`: every clause has
three distinct variables and every variable occurs in at most four clauses. -/
theorem isThreeFourSAT_toThreeFourSAT (Φ : ThreeSATInstance) :
    IsThreeFourSAT (toThreeFourSAT Φ) := by
  change IsThreeFourSAT ⟨toveyNumVars Φ, toveyProblemClauses Φ ++ toveyCycleClauses Φ⟩
  rw [isThreeFourSAT_iff]; dsimp only [varClauseCount]
  refine ⟨fun c hc ↦ ?_, fun v ↦ ?_⟩
  · rcases List.mem_append.mp hc with hprob | hcyc
    · rcases List.mem_map.mp hprob with ⟨q, _, rfl⟩
      exact clauseHasDistinctVars_toveyProblemClause Φ q
    · rcases List.mem_flatMap.mp hcyc with ⟨b, _, hb⟩
      exact clauseHasDistinctVars_toveyCycleBlockClauses Φ b hb
  · rw [List.filter_append, List.length_append]
    dsimp only [toveyProblemClauses, toveyCycleClauses]
    rw [length_filter_map, length_filter_flatMap]
    by_cases hr0 : v.1 % 7 = 0
    · have hp : ((List.finRange Φ.clauses.length).map
          fun q ↦ cond (clauseContainsVar (toveyProblemClause Φ q) v) 1 0).sum ≤ 1 := by
        refine le_trans (sum_map_le_sum_map fun q _ ↦ ?_)
          (sum_finRange_indicator_le Φ.clauses.length (((v.1 / 7) % toveyCycleLen Φ) / 3) 1)
        have h := problemClause_containsVar_bound Φ v q; rw [ite_eq_left hr0] at h; exact h
      have hc : ((List.finRange (toveyNumBlocks Φ)).map
          fun b ↦ ((toveyCycleBlockClauses Φ b).filter
            fun c ↦ clauseContainsVar c v).length).sum ≤ 2 := by
        refine le_trans
          (sum_map_le_sum_map fun b _ ↦ cycleBlock_containsVar_bound_role_zero Φ v hr0 b) ?_
        rw [sum_map_add]
        have h1 := sum_finRange_indicator_le (toveyNumBlocks Φ) (v.1 / 7) 1
        have h2 := sum_finRange_indicator_le (toveyNumBlocks Φ) (toveyPrevBlock Φ (v.1 / 7)) 1
        omega
      omega
    · have hp : ((List.finRange Φ.clauses.length).map
          fun q ↦ cond (clauseContainsVar (toveyProblemClause Φ q) v) 1 0).sum ≤ 0 := by
        refine le_trans (sum_map_le_sum_map (g := fun _ ↦ 0) fun q _ ↦ ?_) (by simp)
        have h := problemClause_containsVar_bound Φ v q; rw [ite_eq_right hr0] at h; exact h
      have hc : ((List.finRange (toveyNumBlocks Φ)).map
          fun b ↦ ((toveyCycleBlockClauses Φ b).filter
            fun c ↦ clauseContainsVar c v).length).sum ≤ 4 :=
        le_trans (sum_map_le_sum_map fun b _ ↦ cycleBlock_containsVar_bound_role_pos Φ v hr0 b)
          (sum_finRange_indicator_le (toveyNumBlocks Φ) (v.1 / 7) 4)
      omega

/-! ### Section 5: Equisatisfiability `toThreeFourSAT_isSatisfiable_iff` -/

private lemma false_forcing_sound {f a bv cv dv ev : Bool}
    (h1 : f = false ∨ a = true ∨ bv = true) (h2 : f = false ∨ a = true ∨ bv = false)
    (h3 : f = false ∨ a = false ∨ cv = true) (h4 : a = false ∨ cv = false ∨ ev = true)
    (h5 : cv = false ∨ ev = false ∨ dv = true) (h6 : cv = false ∨ ev = false ∨ dv = false) :
    f = false := by
  revert h1 h2 h3 h4 h5 h6
  cases f <;> cases a <;> cases bv <;> cases cv <;> cases dv <;> cases ev <;> decide
private lemma toThreeFourSAT_sound {Φ : ThreeSATInstance}
    (h : (toThreeFourSAT Φ).IsSatisfiable) : Φ.IsSatisfiable := by
  change (⟨toveyNumVars Φ, toveyProblemClauses Φ ++ toveyCycleClauses Φ⟩ :
    ThreeSATInstance).IsSatisfiable at h
  rw [ThreeSATInstance.isSatisfiable_iff] at h ⊢
  rcases h with ⟨τ, hτ⟩
  let L := toveyCycleLen Φ; have hL2 : 2 ≤ L := toveyCycleLen_ge_two Φ
  have hcyc (b : Fin (toveyNumBlocks Φ)) (k : ℕ) (hk : k < (toveyCycleBlockClauses Φ b).length) :
      let c := (toveyCycleBlockClauses Φ b)[k]'hk
      τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 :=
    ThreeSATClause.satisfies_iff.mp (hτ _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b, List.mem_finRange b, List.getElem_mem hk⟩)))
  have hstep_block (b : Fin (toveyNumBlocks Φ)) :
      τ (toveyVar Φ b.1 0 b.2 (by omega)) = true →
        τ (toveyVar Φ (toveyNextBlock Φ b.1) 0 (toveyNextBlock_lt b.2) (by omega)) = true := by
    have h0 := hcyc b 0 (by simp [toveyCycleBlockClauses])
    have hf : τ (toveyVar Φ b.1 1 b.2 (by omega)) = false := false_forcing_sound
      (hcyc b 1 (by simp [toveyCycleBlockClauses])) (hcyc b 2 (by simp [toveyCycleBlockClauses]))
      (hcyc b 3 (by simp [toveyCycleBlockClauses])) (hcyc b 4 (by simp [toveyCycleBlockClauses]))
      (hcyc b 5 (by simp [toveyCycleBlockClauses])) (hcyc b 6 (by simp [toveyCycleBlockClauses]))
    rcases h0 with hx | hxn | hft
    · intro hxt; exact Bool.noConfusion (hx.symm.trans hxt)
    · intro _; exact hxn
    · intro _; exact Bool.noConfusion (hf.symm.trans hft)
  let val (i s : ℕ) (hi : i < toveyNumBase Φ) (hs : s < L) : Bool :=
    τ (toveyVar Φ (i * L + s) 0 (mul_toveyCycleLen_add_lt hi hs) (by omega))
  have hstep_succ (i s : ℕ) (hi : i < toveyNumBase Φ) (hs1 : s + 1 < L) :
      val i s hi (by omega) = true → val i (s + 1) hi hs1 = true := by
    have hs : s < L := by omega
    have hb := mul_toveyCycleLen_add_lt hi hs
    have hnext : toveyNextBlock Φ (i * L + s) = i * L + (s + 1) := by
      dsimp only [toveyNextBlock]
      rw [(div_mod_toveyCycleLen i hs).1, (div_mod_toveyCycleLen i hs).2, ite_eq_left hs1]
    have hvar : toveyVar Φ (toveyNextBlock Φ (i * L + s)) 0 (toveyNextBlock_lt hb) (by omega) =
        toveyVar Φ (i * L + (s + 1)) 0 (mul_toveyCycleLen_add_lt hi hs1) (by omega) := by
      ext; dsimp only [toveyVar]; rw [hnext]
    simpa only [val, hvar] using hstep_block ⟨i * L + s, hb⟩
  have hstep_wrap (i : ℕ) (hi : i < toveyNumBase Φ) :
      val i (L - 1) hi (by omega) = true → val i 0 hi (by omega) = true := by
    have hs : L - 1 < L := by omega
    have hb := mul_toveyCycleLen_add_lt hi hs
    have hnot : ¬(L - 1 + 1 < L) := by omega
    have hnext : toveyNextBlock Φ (i * L + (L - 1)) = i * L + 0 := by
      dsimp only [toveyNextBlock]
      rw [(div_mod_toveyCycleLen i hs).1, (div_mod_toveyCycleLen i hs).2, ite_eq_right hnot]
    have hvar : toveyVar Φ (toveyNextBlock Φ (i * L + (L - 1))) 0
        (toveyNextBlock_lt hb) (by omega) =
        toveyVar Φ (i * L + 0) 0 (mul_toveyCycleLen_add_lt hi (by omega)) (by omega) := by
      ext; dsimp only [toveyVar]; rw [hnext]
    simpa only [val, hvar] using hstep_block ⟨i * L + (L - 1), hb⟩
  have hstep_add (i : ℕ) (hi : i < toveyNumBase Φ) :
      ∀ (k s : ℕ) (hsk : s + k < L),
        val i s hi (by omega) = true → val i (s + k) hi hsk = true := fun k ↦ by
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro s hsk h
      have h2 := ih (s + 1) (by omega) (hstep_succ i s hi (by omega) h)
      have heq : s + 1 + k = s + (k + 1) := by omega
      simpa only [heq] using h2
  have hval_eq (i s : ℕ) (hi : i < toveyNumBase Φ) (hs : s < L) :
      val i s hi hs = val i 0 hi (by omega) := by
    apply Bool.eq_iff_iff.mpr; refine ⟨fun hvs ↦ ?_, fun hv0 ↦ ?_⟩
    · have h1 := hstep_add i hi (L - 1 - s) s (by omega) hvs
      have heq : s + (L - 1 - s) = L - 1 := by omega
      exact hstep_wrap i hi (by simpa only [heq] using h1)
    · simpa only [Nat.zero_add] using hstep_add i hi s 0 (by omega) hv0
  let τ₀ : Fin Φ.numVars → Bool := fun v ↦
    val v.1 0 (by dsimp [toveyNumBase]; omega) (by omega)
  refine ⟨τ₀, fun c hc ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hc
  have hprob : (toveyProblemClause Φ ⟨q, hq⟩).Satisfies τ :=
    hτ _ (List.mem_append_left _ (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange ⟨q, hq⟩, rfl⟩))
  let c := Φ.clauses[q]'hq
  have he1 : τ (toveyProblemClause Φ ⟨q, hq⟩).1.1 = τ₀ c.1.1 :=
    hval_eq c.1.1.1 (3 * q) (by dsimp [toveyNumBase]; omega) (by dsimp [L, toveyCycleLen]; omega)
  have he2 : τ (toveyProblemClause Φ ⟨q, hq⟩).2.1.1 = τ₀ c.2.1.1 :=
    hval_eq c.2.1.1.1 (3 * q + 1)
      (by dsimp [toveyNumBase]; omega) (by dsimp [L, toveyCycleLen]; omega)
  have he3 : τ (toveyProblemClause Φ ⟨q, hq⟩).2.2.1 = τ₀ c.2.2.1 :=
    hval_eq c.2.2.1.1 (3 * q + 2)
      (by dsimp [toveyNumBase]; omega) (by dsimp [L, toveyCycleLen]; omega)
  rw [ThreeSATClause.satisfies_iff] at hprob ⊢; rwa [he1, he2, he3] at hprob
private lemma toThreeFourSAT_complete {Φ : ThreeSATInstance}
    (h : Φ.IsSatisfiable) : (toThreeFourSAT Φ).IsSatisfiable := by
  change (⟨toveyNumVars Φ, toveyProblemClauses Φ ++ toveyCycleClauses Φ⟩ :
    ThreeSATInstance).IsSatisfiable
  rw [ThreeSATInstance.isSatisfiable_iff] at h ⊢
  rcases h with ⟨τ₀, hτ₀⟩; let L := toveyCycleLen Φ
  let τ : Fin (toveyNumVars Φ) → Bool := fun v ↦
    if v.1 % 7 = 0 then
      if hi : (v.1 / 7) / L < Φ.numVars then τ₀ ⟨(v.1 / 7) / L, hi⟩ else false
    else false
  have hτ_role0 (b : ℕ) (hb : b < toveyNumBlocks Φ) :
      τ (toveyVar Φ b 0 hb (by omega)) =
        if hi : b / L < Φ.numVars then τ₀ ⟨b / L, hi⟩ else false := by
    have hdiv : (toveyVar Φ b 0 hb (by omega)).1 / 7 = b := by dsimp [toveyVar]; omega
    have hmod : (toveyVar Φ b 0 hb (by omega)).1 % 7 = 0 := by dsimp [toveyVar]; omega
    dsimp only [τ]; simp [hmod, hdiv]
  have hτ_role_pos (b r : ℕ) (hb : b < toveyNumBlocks Φ) (hr : r < 7) (hr0 : r ≠ 0) :
      τ (toveyVar Φ b r hb hr) = false := by
    have hmod : (toveyVar Φ b r hb hr).1 % 7 = r := by dsimp [toveyVar]; omega
    dsimp only [τ]; simp [hmod, hr0]
  refine ⟨τ, fun c hc ↦ ?_⟩
  rcases List.mem_append.mp hc with hprob | hcyc
  · rcases List.mem_map.mp hprob with ⟨q, _, rfl⟩
    have hsat := ThreeSATClause.satisfies_iff.mp (hτ₀ (Φ.clauses[q.1]'q.2) (List.getElem_mem q.2))
    have hs1 : 3 * q.1 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
    have hs2 : 3 * q.1 + 1 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
    have hs3 : 3 * q.1 + 2 < toveyCycleLen Φ := by dsimp [toveyCycleLen]; omega
    have hd1 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).1.1.1 hs1).1
    have hd2 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).2.1.1.1 hs2).1
    have hd3 := (div_mod_toveyCycleLen (Φ.clauses[q.1]'q.2).2.2.1.1 hs3).1
    have he1 : τ (toveyProblemClause Φ q).1.1 = τ₀ (Φ.clauses[q.1]'q.2).1.1 := by
      dsimp only [toveyProblemClause]; rw [hτ_role0]; simp [L, hd1, (Φ.clauses[q.1]'q.2).1.1.2]
    have he2 : τ (toveyProblemClause Φ q).2.1.1 = τ₀ (Φ.clauses[q.1]'q.2).2.1.1 := by
      dsimp only [toveyProblemClause]; rw [hτ_role0]; simp [L, hd2, (Φ.clauses[q.1]'q.2).2.1.1.2]
    have he3 : τ (toveyProblemClause Φ q).2.2.1 = τ₀ (Φ.clauses[q.1]'q.2).2.2.1 := by
      dsimp only [toveyProblemClause]; rw [hτ_role0]; simp [L, hd3, (Φ.clauses[q.1]'q.2).2.2.1.2]
    rw [ThreeSATClause.satisfies_iff]
    change τ (toveyProblemClause Φ q).1.1 = (Φ.clauses[q.1]'q.2).1.2 ∨
      τ (toveyProblemClause Φ q).2.1.1 = (Φ.clauses[q.1]'q.2).2.1.2 ∨
      τ (toveyProblemClause Φ q).2.2.1 = (Φ.clauses[q.1]'q.2).2.2.2
    rwa [he1, he2, he3]
  · rcases List.mem_flatMap.mp hcyc with ⟨b, _, hb⟩
    dsimp only [toveyCycleBlockClauses] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ThreeSATClause.satisfies_iff]
      have hnext_eq : τ (toveyVar Φ (toveyNextBlock Φ b.1) 0 (toveyNextBlock_lt b.2) (by omega)) =
          τ (toveyVar Φ b.1 0 b.2 (by omega)) := by
        rw [hτ_role0, hτ_role0]; simp only [L, toveyNextBlock_div]
      dsimp only; rw [hnext_eq]
      cases τ (toveyVar Φ b.1 0 b.2 (by omega))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    all_goals exact Or.inl (hτ_role_pos b.1 _ b.2 (by omega) (by omega))
/-- `toThreeFourSAT Φ` is satisfiable if and only if `Φ` is satisfiable. -/
theorem toThreeFourSAT_isSatisfiable_iff (Φ : ThreeSATInstance) :
    (toThreeFourSAT Φ).IsSatisfiable ↔ Φ.IsSatisfiable :=
  ⟨toThreeFourSAT_sound, toThreeFourSAT_complete⟩
/-- `toThreeFourSAT Φ` belongs to `threeFourSATLanguage` if and only if `Φ` belongs to
`threeSATLanguage`. -/
theorem toThreeFourSAT_mem_threeFourSATLanguage_iff (Φ : ThreeSATInstance) :
    toThreeFourSAT Φ ∈ threeFourSATLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_threeFourSATLanguage_iff, mem_threeSATLanguage_iff, toThreeFourSAT_isSatisfiable_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isThreeFourSAT_toThreeFourSAT Φ, h⟩⟩
/-- `toThreeFourSAT Φ` belongs to `weakThreeFourSATLanguage` if and only if `Φ` belongs to
`threeSATLanguage`. -/
theorem toThreeFourSAT_mem_weakThreeFourSATLanguage_iff (Φ : ThreeSATInstance) :
    toThreeFourSAT Φ ∈ weakThreeFourSATLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_weakThreeFourSATLanguage_iff, mem_threeSATLanguage_iff, toThreeFourSAT_isSatisfiable_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isThreeFourSAT_toThreeFourSAT Φ).isWeakThreeFourSAT, h⟩⟩

/-- Concrete unsatisfiable $(3,4)$-SAT witness obtained by applying `toThreeFourSAT` to
`Computability.unsatWitnessThreeSAT`. -/
def unsatWitnessThreeFourSAT : ThreeSATInstance := toThreeFourSAT unsatWitnessThreeSAT
/-- `unsatWitnessThreeFourSAT` satisfies `IsThreeFourSAT`. -/
theorem isThreeFourSAT_unsatWitnessThreeFourSAT : IsThreeFourSAT unsatWitnessThreeFourSAT :=
  isThreeFourSAT_toThreeFourSAT unsatWitnessThreeSAT
/-- `unsatWitnessThreeFourSAT` is unsatisfiable. -/
theorem unsatWitnessThreeFourSAT_not_isSatisfiable : ¬unsatWitnessThreeFourSAT.IsSatisfiable :=
  fun h ↦ unsatWitnessThreeSAT_not_mem ((toThreeFourSAT_isSatisfiable_iff _).mp h)
/-- `unsatWitnessThreeFourSAT` does not belong to `threeFourSATLanguage`. -/
theorem unsatWitnessThreeFourSAT_not_mem : unsatWitnessThreeFourSAT ∉ threeFourSATLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem
    ((toThreeFourSAT_mem_threeFourSATLanguage_iff unsatWitnessThreeSAT).mp h)
/-- `unsatWitnessThreeFourSAT` has a positive number of variables. -/
theorem unsatWitnessThreeFourSAT_numVars_pos : 0 < unsatWitnessThreeFourSAT.numVars := by
  dsimp [unsatWitnessThreeFourSAT, toThreeFourSAT, toveyNumVars, toveyNumBlocks,
    toveyNumBase, toveyCycleLen]
  exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.succ_pos _) (by omega))
/-- Non-vacuity: `threeFourSATLanguage` contains both a concrete yes-instance and a concrete
no-instance satisfying `IsThreeFourSAT`. -/
theorem exists_mem_and_not_mem_threeFourSATLanguage :
    ∃ Φ₁ Φ₂ : ThreeSATInstance,
      IsThreeFourSAT Φ₁ ∧ IsThreeFourSAT Φ₂ ∧
        Φ₁ ∈ threeFourSATLanguage ∧ Φ₂ ∉ threeFourSATLanguage :=
  ⟨satWitnessThreeFourSAT, unsatWitnessThreeFourSAT,
    isThreeFourSAT_satWitnessThreeFourSAT, isThreeFourSAT_unsatWitnessThreeFourSAT,
    satWitnessThreeFourSAT_mem, unsatWitnessThreeFourSAT_not_mem⟩

/-! ### Section 6: Polynomial-Time Computability and Tovey's $\mathrm{NP}$-Completeness Theorem -/

private def encClauseTokens (v₁ : ℕ) (p₁ : Bool) (v₂ : ℕ) (p₂ : Bool)
    (v₃ : ℕ) (p₃ : Bool) : List Bool :=
  encodeUnaryNat v₁ ++ encodeUnaryNat (cond p₁ 1 0) ++
  encodeUnaryNat v₂ ++ encodeUnaryNat (cond p₂ 1 0) ++
  encodeUnaryNat v₃ ++ encodeUnaryNat (cond p₃ 1 0)
private lemma pencPol {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {p : α → Bool}
    (hp : ComputableInPolyTime ea encodeBool p) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat (cond (p x) 1 0)) :=
  (ComputableInPolyTime.ite hp (pconst (encodeUnaryNat 1))
    (pconst (encodeUnaryNat 0))).of_eq fun x ↦ by cases p x <;> rfl
private lemma pencClauseTokens {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {v₁ v₂ v₃ : α → ℕ} {p₁ p₂ p₃ : α → Bool}
    (hv₁ : ComputableInPolyTime ea unaryUnit v₁) (hp₁ : ComputableInPolyTime ea encodeBool p₁)
    (hv₂ : ComputableInPolyTime ea unaryUnit v₂) (hp₂ : ComputableInPolyTime ea encodeBool p₂)
    (hv₃ : ComputableInPolyTime ea unaryUnit v₃) (hp₃ : ComputableInPolyTime ea encodeBool p₃) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encClauseTokens (v₁ x) (p₁ x) (v₂ x) (p₂ x) (v₃ x) (p₃ x)) :=
  papp (papp (papp (papp (papp (hv₁.comp computableInPolyTime_encodeUnaryNat) (pencPol hp₁))
    (hv₂.comp computableInPolyTime_encodeUnaryNat)) (pencPol hp₂))
    (hv₃.comp computableInPolyTime_encodeUnaryNat)) (pencPol hp₃)
private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i
private lemma encodeThreeSAT_toThreeFourSAT (Φ : ThreeSATInstance) :
    encodeThreeSAT (toThreeFourSAT Φ) =
      encodeUnaryNat (toveyNumVars Φ) ++
        (toveyProblemClauses Φ ++ toveyCycleClauses Φ).flatMap fun c ↦
          encClauseTokens c.1.1.1 c.1.2 c.2.1.1.1 c.2.1.2 c.2.2.1.1 c.2.2.2 := rfl

/-- The uniform Tovey reduction `toThreeFourSAT` is computable in polynomial time under
`encodeThreeSAT`. -/
theorem computableInPolyTime_toThreeFourSAT :
    ComputableInPolyTime encodeThreeSAT encodeThreeSAT toThreeFourSAT := by
  let encPair := encodeProdList encodeThreeSAT unaryUnit
  have hn0 := padd computableInPolyTime_numVars_threeSAT (pconst 1)
  have hL0 := padd (pmul (pconst 3) computableInPolyTime_numClauses_threeSAT) (pconst 2)
  have hK0 := pmul hn0 hL0
  have hhdr := (pmul (pconst 7) hK0).comp computableInPolyTime_encodeUnaryNat
  have hLP : ComputableInPolyTime encPair unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ toveyCycleLen p.1) := pfst.comp hL0
  have hx1 := pmul (pconst 7) (padd (pmul computableInPolyTime_clauseLit1Var hLP)
    (pmul (pconst 3) psnd))
  have hx2 := pmul (pconst 7) (padd (pmul computableInPolyTime_clauseLit2Var hLP)
    (padd (pmul (pconst 3) psnd) (pconst 1)))
  have hx3 := pmul (pconst 7) (padd (pmul computableInPolyTime_clauseLit3Var hLP)
    (padd (pmul (pconst 3) psnd) (pconst 2)))
  have hpart1 := computableInPolyTime_numClauses_threeSAT.build_flatMap_bool
    (pencClauseTokens hx1 computableInPolyTime_clauseLit1Pol
      hx2 computableInPolyTime_clauseLit2Pol hx3 computableInPolyTime_clauseLit3Pol)
  have hb : ComputableInPolyTime encPair unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2) := psnd
  have hbMod := pmod hb hLP
  have hsNext := ComputableInPolyTime.ite (plt (padd hbMod (pconst 1)) hLP)
    (padd hbMod (pconst 1)) (pconst 0)
  have hx := pmul (pconst 7) hb
  have hxNext := pmul (pconst 7) (padd (pmul (pdiv hb hLP) hLP) hsNext)
  have hf := padd hx (pconst 1); have ha := padd hx (pconst 2); have hbv := padd hx (pconst 3)
  have hcv := padd hx (pconst 4); have hdv := padd hx (pconst 5); have hev := padd hx (pconst 6)
  have hpart2 := hK0.build_flatMap_bool
    (papp (papp (papp (papp (papp (papp
      (pencClauseTokens hx (pconst false) hxNext (pconst true) hf (pconst true))
      (pencClauseTokens hf (pconst false) ha (pconst true) hbv (pconst true)))
      (pencClauseTokens hf (pconst false) ha (pconst true) hbv (pconst false)))
      (pencClauseTokens hf (pconst false) ha (pconst false) hcv (pconst true)))
      (pencClauseTokens ha (pconst false) hcv (pconst false) hev (pconst true)))
      (pencClauseTokens hcv (pconst false) hev (pconst false) hdv (pconst true)))
      (pencClauseTokens hcv (pconst false) hev (pconst false) hdv (pconst false)))
  refine (papp (papp hhdr hpart1) hpart2).of_encode_eq fun Φ ↦ ?_
  rw [encodeThreeSAT_toThreeFourSAT, List.flatMap_append, ← List.append_assoc]
  dsimp only [Function.comp_apply]; congr 1
  · congr 1
    rw [toveyProblemClauses, List.flatMap_map]
    refine flatMap_finRange_eq_range Φ.clauses.length _ _ fun q ↦ ?_
    have hq := q.2; simp [toveyProblemClause, toveyVar, toveyCycleLen, encClauseTokens, hq]
  · rw [toveyCycleClauses, List.flatMap_assoc]
    refine flatMap_finRange_eq_range (toveyNumBlocks Φ) _ _ fun b ↦ ?_
    simp [toveyCycleBlockClauses, toveyVar, toveyNextBlock, toveyCycleLen, encClauseTokens,
      List.append_assoc]

/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to
$(3,4)$-SAT (`threeFourSATLanguage`). -/
theorem polyTimeManyOneReducible_threeSAT_threeFourSAT :
    PolyTimeManyOneReducible encodeThreeSAT encodeThreeSAT threeSATLanguage threeFourSATLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨toThreeFourSAT, computableInPolyTime_toThreeFourSAT,
    fun Φ ↦ (toThreeFourSAT_mem_threeFourSATLanguage_iff Φ).symm⟩
/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to weak
$(3,4)$-SAT (`weakThreeFourSATLanguage`). -/
theorem polyTimeManyOneReducible_threeSAT_weakThreeFourSAT :
    PolyTimeManyOneReducible encodeThreeSAT encodeThreeSAT
      threeSATLanguage weakThreeFourSATLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨toThreeFourSAT, computableInPolyTime_toThreeFourSAT,
    fun Φ ↦ (toThreeFourSAT_mem_weakThreeFourSATLanguage_iff Φ).symm⟩
/-- **Tovey's Theorem (1984)**: $(3,4)$-SAT (`threeFourSATLanguage`) is unconditionally
$\mathrm{NP}$-hard under `encodeThreeSAT`. -/
theorem threeFourSATLanguage_isNPHard : IsNPHard encodeThreeSAT threeFourSATLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_threeFourSAT
/-- **Tovey's Theorem (1984)**: $(3,4)$-SAT (`threeFourSATLanguage`) is unconditionally
$\mathrm{NP}$-complete under `encodeThreeSAT`. -/
theorem threeFourSATLanguage_isNPComplete : IsNPComplete encodeThreeSAT threeFourSATLanguage :=
  IsNPComplete.of_threeSAT_reducible threeFourSATLanguage_inNP
    polyTimeManyOneReducible_threeSAT_threeFourSAT
/-- Weak $(3,4)$-SAT (`weakThreeFourSATLanguage`) is unconditionally $\mathrm{NP}$-hard under
`encodeThreeSAT`. -/
theorem weakThreeFourSATLanguage_isNPHard : IsNPHard encodeThreeSAT weakThreeFourSATLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_weakThreeFourSAT
/-- Weak $(3,4)$-SAT (`weakThreeFourSATLanguage`) is unconditionally $\mathrm{NP}$-complete under
`encodeThreeSAT`. -/
theorem weakThreeFourSATLanguage_isNPComplete :
    IsNPComplete encodeThreeSAT weakThreeFourSATLanguage :=
  IsNPComplete.of_threeSAT_reducible weakThreeFourSATLanguage_inNP
    polyTimeManyOneReducible_threeSAT_weakThreeFourSAT

end Papers.arxiv_2608_26593
