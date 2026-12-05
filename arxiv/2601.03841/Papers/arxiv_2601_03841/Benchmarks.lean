module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Pollaci, "Fixpoint Semantics for
   DatalogMTL with Negation", EPTCS 439, 2026, pp. 263-277, arXiv:2601.03841,
   https://arxiv.org/abs/2601.03841v1 (doi:10.4204/EPTCS.439.19). Original paper copyright (c)
   2026 S. Pollaci, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2601_03841.Comparison

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Benchmarks for DatalogMTL$^\neg$ (`arXiv:2601.03841v1`)

Non-degenerate intended-domain benchmarks over both $\mathbb{Z}$ and $\mathbb{Q}$ illustrating
the fixpoint, stable-model, well-founded, and Here-and-There semantics of DatalogMTL$^\neg$
formalized for Samuele Pollaci, *Fixpoint Semantics for DatalogMTL with Negation*
(EPTCS 439, 2026, pp. 263–277; `arXiv:2601.03841v1`), strictly scoped inside
`namespace Papers.arxiv_2601_03841`:

1. **Integer-timeline benchmark (`benchInt_two_stableModels`)**: a safe DatalogMTL$^\neg$ program
   over $\mathbb{Z}$ with a non-empty dataset, variables, past metric diamond
   $\diamondminus_{[0,1]}$, and unstratified negation admits two distinct two-valued stable models
   (equivalently stable HT-models), both strictly above the well-founded model (which leaves
   `choiceA(0)` undefined at $t = 0$).
2. **Rational-timeline benchmark (`benchRat_no_twoValStableModel`)**: a safe DatalogMTL$^\neg$
   program over $\mathbb{Q}$ with a half-open rational dataset fact $\mathrm{trigger}(0)@[0,1)$,
   past metric box $\boxminus_{[0,1/2]}$, and cyclic self-negation admits no two-valued stable
   model (and hence no stable HT-model), while its well-founded model exists and leaves `osc(0)`
   undefined at $t = 3/4$.

## Main declarations

- `benchIntPred`, `benchIntAtom`, `benchIntFact₀`, `benchIntFact₁`, `benchIntDataset`,
  `benchIntRuleA`, `benchIntRuleB`, `benchIntProgram`, `benchIntModel`,
  `benchInt_two_stableModels`: $\mathbb{Z}$-timeline benchmark with two distinct stable models.
- `benchRatPred`, `benchRatAtom`, `benchRatFact`, `benchRatDataset`, `benchRatRule`,
  `benchRatProgram`, `benchRat_no_twoValStableModel`: $\mathbb{Q}$-timeline benchmark with no
  two-valued stable model and an undefined atom in the well-founded model.
-/

public section

namespace Papers.arxiv_2601_03841

open PaperLib

section IntendedDomainBenchmarks

/-- Unary predicate vocabulary `{base, choiceA, choiceB}` for the $\mathbb{Z}$-timeline
benchmark. -/
@[expose] def benchIntPred (n : ℕ) : Type :=
  if n = 1 then Fin 3 else Empty

/-- Unary relational atom builder for the $\mathbb{Z}$-timeline benchmark. -/
def benchIntAtom (p : Fin 3) (τ : Type*) (x : τ) : RelAtom benchIntPred τ :=
  ⟨1, p, fun _ ↦ x⟩

private lemma benchIntAtom_inj {p₁ p₂ : Fin 3} {τ : Type*} {x₁ x₂ : τ}
    (h : benchIntAtom p₁ τ x₁ = benchIntAtom p₂ τ x₂) : p₁ = p₂ ∧ x₁ = x₂ := by
  have hp : p₁ = p₂ := eq_of_heq (RelAtom.ext_iff.mp h).2.1
  subst hp
  have hargs : (fun _ : Fin 1 ↦ x₁) = (fun _ : Fin 1 ↦ x₂) :=
    eq_of_heq (RelAtom.ext_iff.mp h).2.2
  exact ⟨rfl, congrFun hargs 0⟩

/-- First dataset fact $\mathrm{base}(0)@[0,1]$ for the $\mathbb{Z}$-timeline benchmark. -/
def benchIntFact₀ : RelationalFact benchIntPred ℤ (Fin 2) :=
  ⟨benchIntAtom 0 (Fin 2) 0, MetricInterval.Icc 0 1 (by norm_num)⟩

/-- Second dataset fact $\mathrm{base}(1)@[5,5]$ for the $\mathbb{Z}$-timeline benchmark. -/
def benchIntFact₁ : RelationalFact benchIntPred ℤ (Fin 2) :=
  ⟨benchIntAtom 0 (Fin 2) 1, MetricInterval.singleton 5⟩

/-- Non-empty dataset for the $\mathbb{Z}$-timeline benchmark:
$\{\mathrm{base}(0)@[0,1], \mathrm{base}(1)@[5,5]\}$. -/
def benchIntDataset : Dataset benchIntPred ℤ (Fin 2) :=
  Finset.cons benchIntFact₀ ({benchIntFact₁}) (by
    rw [Finset.mem_singleton]
    intro h
    have h1 := congrArg RelationalFact.atom h
    exact absurd (benchIntAtom_inj h1).2 (by decide))

/-- First rule $\mathrm{choiceA}(x) \leftarrow \diamondminus_{[0,1]}\mathrm{base}(x) \wedge
\mathsf{not}\; \mathrm{choiceB}(x)$ for the $\mathbb{Z}$-timeline benchmark. -/
def benchIntRuleA : Rule benchIntPred ℤ (Fin 2 ⊕ Fin 1) :=
  let δ01 : NonnegMetricInterval ℤ := NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num)
  ⟨.rel (benchIntAtom 1 _ (.inr 0)),
    [.diamondMinus δ01 (.rel (benchIntAtom 0 _ (.inr 0)))],
    [.rel (benchIntAtom 2 _ (.inr 0))]⟩

/-- Second rule $\mathrm{choiceB}(x) \leftarrow \diamondminus_{[0,1]}\mathrm{base}(x) \wedge
\mathsf{not}\; \mathrm{choiceA}(x)$ for the $\mathbb{Z}$-timeline benchmark. -/
def benchIntRuleB : Rule benchIntPred ℤ (Fin 2 ⊕ Fin 1) :=
  let δ01 : NonnegMetricInterval ℤ := NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num)
  ⟨.rel (benchIntAtom 2 _ (.inr 0)),
    [.diamondMinus δ01 (.rel (benchIntAtom 0 _ (.inr 0)))],
    [.rel (benchIntAtom 1 _ (.inr 0))]⟩

/-- Safe program with variables, metric operator $\diamondminus_{[0,1]}$, and unstratified
negation for the $\mathbb{Z}$-timeline benchmark. -/
def benchIntProgram : Program benchIntPred ℤ (Fin 2) (Fin 1) :=
  ⟨Finset.cons benchIntRuleA ({benchIntRuleB}) (by
    rw [Finset.mem_singleton]
    intro h
    have hh := congrArg Rule.head h
    cases hh), by
    intro r hr
    rw [Rule.isSafe_iff]
    intro v _
    fin_cases v
    rcases Finset.mem_cons.mp hr with rfl | hrB
    · exact ⟨_, List.mem_singleton.mpr rfl, by decide⟩
    · rw [Finset.mem_singleton] at hrB
      subst hrB
      exact ⟨_, List.mem_singleton.mpr rfl, by decide⟩⟩

/-- Canonical two-valued model family `benchIntModel k` ($k = 1, 2$) for the $\mathbb{Z}$-timeline
benchmark. -/
def benchIntModel (k : Fin 3) : Interpretation benchIntPred ℤ (Fin 2) :=
  fun t ↦
    { a | (a = benchIntAtom 0 (Fin 2) 0 ∧ 0 ≤ t ∧ t ≤ 1) ∨
          (a = benchIntAtom 0 (Fin 2) 1 ∧ t = 5) ∨
          (a = benchIntAtom k (Fin 2) 0 ∧ 0 ≤ t ∧ t ≤ 2) ∨
          (a = benchIntAtom k (Fin 2) 1 ∧ 5 ≤ t ∧ t ≤ 6) }

private lemma benchInt_diamond_iff (I : Interpretation benchIntPred ℤ (Fin 2))
    (hI : ∀ t c, benchIntAtom 0 (Fin 2) c ∈ I t ↔
      (c = 0 ∧ 0 ≤ t ∧ t ≤ 1) ∨ (c = 1 ∧ t = 5))
    (t : ℤ) (c : Fin 2) :
    (MetricAtom.diamondMinus (NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num))
      (.rel (benchIntAtom 0 (Fin 2) c))).evalTwoVal I t = true ↔
      (c = 0 ∧ 0 ≤ t ∧ t ≤ 2) ∨ (c = 1 ∧ 5 ≤ t ∧ t ≤ 6) := by
  rw [MetricAtom.evalTwoVal_diamondMinus_eq_true]
  constructor
  · rintro ⟨t', ht', hm⟩
    rw [MetricAtom.evalTwoVal_rel_eq_true, hI] at hm
    rw [NonnegMetricInterval.mem_Icc] at ht'
    rcases hm with ⟨rfl, h0, h1⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, by omega, by omega⟩
    · exact Or.inr ⟨rfl, by omega, by omega⟩
  · rintro (⟨rfl, h0, h2⟩ | ⟨rfl, h5, h6⟩)
    · refine ⟨min t 1, (NonnegMetricInterval.mem_Icc _ _).mpr ⟨by omega, by omega⟩, ?_⟩
      rw [MetricAtom.evalTwoVal_rel_eq_true, hI]
      exact Or.inl ⟨rfl, by omega, by omega⟩
    · refine ⟨5, (NonnegMetricInterval.mem_Icc _ _).mpr ⟨by omega, by omega⟩, ?_⟩
      rw [MetricAtom.evalTwoVal_rel_eq_true, hI]
      exact Or.inr ⟨rfl, rfl⟩

private lemma benchInt_ground_cases (g : Rule benchIntPred ℤ (Fin 2))
    (hg : g ∈ benchIntProgram.ground) :
    let δ01 : NonnegMetricInterval ℤ := NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num)
    ∃ c : Fin 2,
      g = ⟨.rel (benchIntAtom 1 (Fin 2) c),
            [.diamondMinus δ01 (.rel (benchIntAtom 0 (Fin 2) c))],
            [.rel (benchIntAtom 2 (Fin 2) c)]⟩ ∨
      g = ⟨.rel (benchIntAtom 2 (Fin 2) c),
            [.diamondMinus δ01 (.rel (benchIntAtom 0 (Fin 2) c))],
            [.rel (benchIntAtom 1 (Fin 2) c)]⟩ := by
  rw [Program.mem_ground_iff] at hg
  rcases hg with ⟨r, hr, hgr⟩
  rw [Rule.isGroundingOf_iff_exists_total] at hgr
  rcases hgr with ⟨σ, rfl⟩
  dsimp only [benchIntProgram] at hr
  rcases Finset.mem_cons.mp hr with rfl | hr2
  · exact ⟨σ 0, Or.inl rfl⟩
  · rw [Finset.mem_singleton] at hr2
    subst hr2
    exact ⟨σ 0, Or.inr rfl⟩

private lemma benchInt_mem_ground_A (c : Fin 2) :
    (⟨.rel (benchIntAtom 1 (Fin 2) c),
      [.diamondMinus (NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num))
        (.rel (benchIntAtom 0 (Fin 2) c))],
      [.rel (benchIntAtom 2 (Fin 2) c)]⟩ : Rule benchIntPred ℤ (Fin 2)) ∈
        benchIntProgram.ground := by
  rw [Program.mem_ground_iff]
  refine ⟨benchIntRuleA, ?_, ?_⟩
  · dsimp only [benchIntProgram]
    exact Finset.mem_cons_self _ _
  · rw [Rule.isGroundingOf_iff_exists_total]
    exact ⟨fun _ ↦ c, rfl⟩

private lemma benchInt_mem_ground_B (c : Fin 2) :
    (⟨.rel (benchIntAtom 2 (Fin 2) c),
      [.diamondMinus (NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num))
        (.rel (benchIntAtom 0 (Fin 2) c))],
      [.rel (benchIntAtom 1 (Fin 2) c)]⟩ : Rule benchIntPred ℤ (Fin 2)) ∈
        benchIntProgram.ground := by
  rw [Program.mem_ground_iff]
  refine ⟨benchIntRuleB, ?_, ?_⟩
  · dsimp only [benchIntProgram]
    exact Finset.mem_cons_of_mem (Finset.mem_singleton_self _)
  · rw [Rule.isGroundingOf_iff_exists_total]
    exact ⟨fun _ ↦ c, rfl⟩

private lemma benchInt_isTwoValStableModel {k₁ k₂ : Fin 3}
    (hk : (k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 1)) :
    IsTwoValStableModel (benchIntModel k₁) benchIntDataset benchIntProgram := by
  have hk₁0 : k₁ ≠ 0 := by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hk₁₂ : k₁ ≠ k₂ := by rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hbase : ∀ t c, benchIntAtom 0 (Fin 2) c ∈ benchIntModel k₁ t ↔
      (c = 0 ∧ 0 ≤ t ∧ t ≤ 1) ∨ (c = 1 ∧ t = 5) := fun t c ↦ by
    simp only [benchIntModel, Set.mem_ofPred]
    constructor
    · rintro (⟨h, ht⟩ | ⟨h, ht⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · obtain ⟨_, rfl⟩ := benchIntAtom_inj h; exact Or.inl ⟨rfl, ht⟩
      · obtain ⟨_, rfl⟩ := benchIntAtom_inj h; exact Or.inr ⟨rfl, ht⟩
      · exact absurd (benchIntAtom_inj h).1.symm hk₁0
      · exact absurd (benchIntAtom_inj h).1.symm hk₁0
    · rintro (⟨rfl, ht⟩ | ⟨rfl, ht⟩)
      · exact Or.inl ⟨rfl, ht⟩
      · exact Or.inr (Or.inl ⟨rfl, ht⟩)
  have hno2 : ∀ t c, benchIntAtom k₂ (Fin 2) c ∉ benchIntModel k₁ t := fun t c h ↦ by
    simp only [benchIntModel, Set.mem_ofPred] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd (benchIntAtom_inj h).1 (by decide)
    · rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd (benchIntAtom_inj h).1 (by decide)
    · exact absurd (benchIntAtom_inj h).1.symm hk₁₂
    · exact absurd (benchIntAtom_inj h).1.symm hk₁₂
  rw [isTwoValStableModel_iff_least_prefixpt]
  refine ⟨funext fun t ↦ Set.ext fun a ↦ ?_, fun Z hZ hZpre t a ha ↦ ?_⟩
  · rw [mem_twoValImmed_iff]
    constructor
    · rintro (⟨f, hfD, rfl, htf⟩ | ⟨g, hgP, t', hB, hexp⟩)
      · dsimp only [benchIntDataset] at hfD
        rcases Finset.mem_cons.mp hfD with rfl | hf2
        · exact Or.inl ⟨rfl, (MetricInterval.mem_Icc (by norm_num)).mp htf⟩
        · rw [Finset.mem_singleton] at hf2; subst hf2
          exact Or.inr (Or.inl ⟨rfl, MetricInterval.mem_singleton.mp htf⟩)
      · rcases benchInt_ground_cases g hgP with ⟨c, rfl | rfl⟩ <;>
          simp only [HeadAtom.expansion_rel, Set.mem_singleton_iff, Prod.mk.injEq] at hexp <;>
          rcases hexp with ⟨rfl, rfl⟩ <;>
          rw [evalTwoValBody_rule_iff] at hB
        · have hdia := hB.1 _ (List.mem_singleton.mpr rfl)
          have hneg := hB.2 _ (List.mem_singleton.mpr rfl)
          rw [benchInt_diamond_iff (benchIntModel k₁) hbase] at hdia
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hdia with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, ht⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, ht⟩))
          · rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true] at hneg
            rcases hdia with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
            · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, ht⟩))) hneg
            · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, ht⟩))) hneg
        · have hdia := hB.1 _ (List.mem_singleton.mpr rfl)
          have hneg := hB.2 _ (List.mem_singleton.mpr rfl)
          rw [benchInt_diamond_iff (benchIntModel k₁) hbase] at hdia
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true] at hneg
            rcases hdia with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
            · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, ht⟩))) hneg
            · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, ht⟩))) hneg
          · rcases hdia with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, ht⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, ht⟩))
    · simp only [benchIntModel, Set.mem_ofPred]
      rintro (⟨rfl, h0, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h0, h2⟩ | ⟨rfl, h5, h6⟩)
      · exact Or.inl ⟨benchIntFact₀, Finset.mem_cons_self _ _, rfl,
          (MetricInterval.mem_Icc (by norm_num)).mpr ⟨h0, h1⟩⟩
      · exact Or.inl ⟨benchIntFact₁, Finset.mem_cons_of_mem (Finset.mem_singleton_self _), rfl,
          MetricInterval.mem_singleton.mpr rfl⟩
      · have hgmem : (⟨.rel (benchIntAtom k₁ (Fin 2) 0),
            [.diamondMinus (NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num))
              (.rel (benchIntAtom 0 (Fin 2) 0))],
            [.rel (benchIntAtom k₂ (Fin 2) 0)]⟩ : Rule benchIntPred ℤ (Fin 2)) ∈
              benchIntProgram.ground := by
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact benchInt_mem_ground_A 0
          · exact benchInt_mem_ground_B 0
        refine Or.inr ⟨_, hgmem, t, ?_, by simp [HeadAtom.expansion_rel]⟩
        rw [evalTwoValBody_rule_iff]
        refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
        · simp only [List.mem_singleton] at hm; subst hm
          exact (benchInt_diamond_iff (benchIntModel k₁) hbase t 0).mpr (Or.inl ⟨rfl, h0, h2⟩)
        · simp only [List.mem_singleton] at hm; subst hm
          rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true]
          exact hno2 t 0
      · have hgmem : (⟨.rel (benchIntAtom k₁ (Fin 2) 1),
            [.diamondMinus (NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num))
              (.rel (benchIntAtom 0 (Fin 2) 1))],
            [.rel (benchIntAtom k₂ (Fin 2) 1)]⟩ : Rule benchIntPred ℤ (Fin 2)) ∈
              benchIntProgram.ground := by
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact benchInt_mem_ground_A 1
          · exact benchInt_mem_ground_B 1
        refine Or.inr ⟨_, hgmem, t, ?_, by simp [HeadAtom.expansion_rel]⟩
        rw [evalTwoValBody_rule_iff]
        refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
        · simp only [List.mem_singleton] at hm; subst hm
          exact (benchInt_diamond_iff (benchIntModel k₁) hbase t 1).mpr (Or.inr ⟨rfl, h5, h6⟩)
        · simp only [List.mem_singleton] at hm; subst hm
          rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true]
          exact hno2 t 1
  · have hZbase : ∀ s c, benchIntAtom 0 (Fin 2) c ∈ Z s ↔
        (c = 0 ∧ 0 ≤ s ∧ s ≤ 1) ∨ (c = 1 ∧ s = 5) := fun s c ↦ by
      constructor
      · intro hZs
        exact (hbase s c).mp (hZ s hZs)
      · intro hc
        refine hZpre s ?_
        change benchIntAtom 0 (Fin 2) c ∈ threeValImmed₁ benchIntDataset benchIntProgram
          (Order.ConsistentPair.mk' Z (benchIntModel k₁) hZ).fst
          (Order.ConsistentPair.mk' Z (benchIntModel k₁) hZ).snd s
        rw [mem_threeValImmed₁_iff]
        rcases hc with ⟨rfl, h0, h1⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨benchIntFact₀, Finset.mem_cons_self _ _, rfl,
            (MetricInterval.mem_Icc (by norm_num)).mpr ⟨h0, h1⟩⟩
        · exact Or.inl ⟨benchIntFact₁, Finset.mem_cons_of_mem (Finset.mem_singleton_self _), rfl,
            MetricInterval.mem_singleton.mpr rfl⟩
    simp only [benchIntModel, Set.mem_ofPred] at ha
    rcases ha with ⟨rfl, h0, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h0, h2⟩ | ⟨rfl, h5, h6⟩
    · exact (hZbase t 0).mpr (Or.inl ⟨rfl, h0, h1⟩)
    · exact (hZbase 5 1).mpr (Or.inr ⟨rfl, rfl⟩)
    · refine hZpre t ?_
      change benchIntAtom k₁ (Fin 2) 0 ∈ threeValImmed₁ benchIntDataset benchIntProgram
        (Order.ConsistentPair.mk' Z (benchIntModel k₁) hZ).fst
        (Order.ConsistentPair.mk' Z (benchIntModel k₁) hZ).snd t
      rw [mem_threeValImmed₁_iff]
      have hgmem : (⟨.rel (benchIntAtom k₁ (Fin 2) 0),
          [.diamondMinus (NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num))
            (.rel (benchIntAtom 0 (Fin 2) 0))],
          [.rel (benchIntAtom k₂ (Fin 2) 0)]⟩ : Rule benchIntPred ℤ (Fin 2)) ∈
            benchIntProgram.ground := by
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact benchInt_mem_ground_A 0
        · exact benchInt_mem_ground_B 0
      refine Or.inr ⟨_, hgmem, t, ?_, by simp [HeadAtom.expansion_rel]⟩
      rw [evalThreeValBody_rule_eq_true_iff, Order.ConsistentPair.fst_mk',
        Order.ConsistentPair.snd_mk']
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · simp only [List.mem_singleton] at hm; subst hm
        exact (benchInt_diamond_iff Z hZbase t 0).mpr (Or.inl ⟨rfl, h0, h2⟩)
      · simp only [List.mem_singleton] at hm; subst hm
        rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true]
        exact hno2 t 0
    · refine hZpre t ?_
      change benchIntAtom k₁ (Fin 2) 1 ∈ threeValImmed₁ benchIntDataset benchIntProgram
        (Order.ConsistentPair.mk' Z (benchIntModel k₁) hZ).fst
        (Order.ConsistentPair.mk' Z (benchIntModel k₁) hZ).snd t
      rw [mem_threeValImmed₁_iff]
      have hgmem : (⟨.rel (benchIntAtom k₁ (Fin 2) 1),
          [.diamondMinus (NonnegMetricInterval.Icc 0 1 le_rfl (by norm_num))
            (.rel (benchIntAtom 0 (Fin 2) 1))],
          [.rel (benchIntAtom k₂ (Fin 2) 1)]⟩ : Rule benchIntPred ℤ (Fin 2)) ∈
            benchIntProgram.ground := by
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact benchInt_mem_ground_A 1
        · exact benchInt_mem_ground_B 1
      refine Or.inr ⟨_, hgmem, t, ?_, by simp [HeadAtom.expansion_rel]⟩
      rw [evalThreeValBody_rule_eq_true_iff, Order.ConsistentPair.fst_mk',
        Order.ConsistentPair.snd_mk']
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · simp only [List.mem_singleton] at hm; subst hm
        exact (benchInt_diamond_iff Z hZbase t 1).mpr (Or.inr ⟨rfl, h5, h6⟩)
      · simp only [List.mem_singleton] at hm; subst hm
        rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true]
        exact hno2 t 1

/-- Intended-domain benchmark over $\mathbb{Z}$: a safe DatalogMTL$^\neg$ program with a
non-empty dataset, predicate variables, past metric diamond $\diamondminus_{[0,1]}$, and
unstratified negation admits two distinct two-valued stable models (equivalently stable
HT-models), both strictly above the well-founded model (which leaves `choiceA(0)` undefined at
$t = 0$). -/
theorem benchInt_two_stableModels :
    IsTwoValStableModel (benchIntModel 1) benchIntDataset benchIntProgram ∧
      IsStableHTModel (benchIntModel 1) benchIntDataset benchIntProgram ∧
      IsTwoValStableModel (benchIntModel 2) benchIntDataset benchIntProgram ∧
      IsStableHTModel (benchIntModel 2) benchIntDataset benchIntProgram ∧
      benchIntModel 1 ≠ benchIntModel 2 ∧
      benchIntAtom 1 (Fin 2) 0 ∈ benchIntModel 1 2 ∧
      benchIntAtom 1 (Fin 2) 0 ∉
        (wellFoundedModel benchIntDataset benchIntProgram).fst 0 ∧
      benchIntAtom 1 (Fin 2) 0 ∈
        (wellFoundedModel benchIntDataset benchIntProgram).snd 0 := by
  have h1 : IsTwoValStableModel (benchIntModel 1) benchIntDataset benchIntProgram :=
    benchInt_isTwoValStableModel (Or.inl ⟨rfl, rfl⟩)
  have h2 : IsTwoValStableModel (benchIntModel 2) benchIntDataset benchIntProgram :=
    benchInt_isTwoValStableModel (Or.inr ⟨rfl, rfl⟩)
  have hht1 : IsStableHTModel (benchIntModel 1) benchIntDataset benchIntProgram :=
    (isStableHTModel_iff_isTwoValStableModel _ _ _).mpr h1
  have hht2 : IsStableHTModel (benchIntModel 2) benchIntDataset benchIntProgram :=
    (isStableHTModel_iff_isTwoValStableModel _ _ _).mpr h2
  have hne : benchIntModel 1 ≠ benchIntModel 2 := by
    intro heq
    have hin : benchIntAtom 1 (Fin 2) 0 ∈ benchIntModel 1 0 := by
      simp [benchIntModel]
    rw [heq] at hin
    simp only [benchIntModel, Set.mem_ofPred] at hin
    rcases hin with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact absurd (benchIntAtom_inj h).1 (by decide)
  have hw_le_1 : wellFoundedModel benchIntDataset benchIntProgram ≤
      Order.ConsistentPair.exact (benchIntModel 1) :=
    (isLeast_isThreeValStableModel_wellFoundedModel benchIntDataset benchIntProgram).2
      ((isTwoValStableModel_iff _ _ _).mp h1).2
  have hw_le_2 : wellFoundedModel benchIntDataset benchIntProgram ≤
      Order.ConsistentPair.exact (benchIntModel 2) :=
    (isLeast_isThreeValStableModel_wellFoundedModel benchIntDataset benchIntProgram).2
      ((isTwoValStableModel_iff _ _ _).mp h2).2
  have hnotfst : benchIntAtom 1 (Fin 2) 0 ∉
      (wellFoundedModel benchIntDataset benchIntProgram).fst 0 := by
    intro hmem
    have h2mem : benchIntAtom 1 (Fin 2) 0 ∈ benchIntModel 2 0 :=
      (Order.ConsistentPair.le_iff.mp hw_le_2).1 0 hmem
    simp only [benchIntModel, Set.mem_ofPred] at h2mem
    rcases h2mem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact absurd (benchIntAtom_inj h).1 (by decide)
  have hsnd : benchIntAtom 1 (Fin 2) 0 ∈
      (wellFoundedModel benchIntDataset benchIntProgram).snd 0 :=
    (Order.ConsistentPair.le_iff.mp hw_le_1).2 0 (by simp [benchIntModel])
  exact ⟨h1, hht1, h2, hht2, hne, by simp [benchIntModel], hnotfst, hsnd⟩

/-- Unary predicate vocabulary `{trigger, osc}` for the $\mathbb{Q}$-timeline benchmark. -/
@[expose] def benchRatPred (n : ℕ) : Type :=
  if n = 1 then Fin 2 else Empty

/-- Unary relational atom builder for the $\mathbb{Q}$-timeline benchmark. -/
def benchRatAtom (p : Fin 2) (τ : Type*) (x : τ) : RelAtom benchRatPred τ :=
  ⟨1, p, fun _ ↦ x⟩

/-- Dataset fact $\mathrm{trigger}(0)@[0,1)$ for the $\mathbb{Q}$-timeline benchmark. -/
def benchRatFact : RelationalFact benchRatPred ℚ (Fin 1) :=
  ⟨benchRatAtom 0 (Fin 1) 0, MetricInterval.Ico (0 : ℚ) 1 (by norm_num)⟩

/-- Non-empty dataset for the $\mathbb{Q}$-timeline benchmark: $\mathrm{trigger}(0)@[0,1)$. -/
def benchRatDataset : Dataset benchRatPred ℚ (Fin 1) :=
  {benchRatFact}

/-- Rule $\mathrm{osc}(x) \leftarrow \boxminus_{[0,1/2]}\mathrm{trigger}(x) \wedge
\mathsf{not}\; \mathrm{osc}(x)$ for the $\mathbb{Q}$-timeline benchmark. -/
def benchRatRule : Rule benchRatPred ℚ (Fin 1 ⊕ Fin 1) :=
  let δhalf : NonnegMetricInterval ℚ := NonnegMetricInterval.Icc 0 (1 / 2) le_rfl (by norm_num)
  ⟨.rel (benchRatAtom 1 _ (.inr 0)),
    [.boxMinus δhalf (.rel (benchRatAtom 0 _ (.inr 0)))],
    [.rel (benchRatAtom 1 _ (.inr 0))]⟩

/-- Safe program with variable, past metric box $\boxminus_{[0,1/2]}$, and cyclic self-negation
for the $\mathbb{Q}$-timeline benchmark. -/
def benchRatProgram : Program benchRatPred ℚ (Fin 1) (Fin 1) :=
  ⟨{benchRatRule}, by
    intro r' hr'
    rw [Rule.isSafe_iff]
    intro v _
    rw [Finset.mem_singleton] at hr'
    subst hr'
    fin_cases v
    exact ⟨_, List.mem_singleton.mpr rfl, by decide⟩⟩

private lemma benchRatAtom_inj {p₁ p₂ : Fin 2} {τ : Type*} {x₁ x₂ : τ}
    (h : benchRatAtom p₁ τ x₁ = benchRatAtom p₂ τ x₂) : p₁ = p₂ ∧ x₁ = x₂ := by
  have hp : p₁ = p₂ := eq_of_heq (RelAtom.ext_iff.mp h).2.1
  subst hp
  have hargs : (fun _ : Fin 1 ↦ x₁) = (fun _ : Fin 1 ↦ x₂) :=
    eq_of_heq (RelAtom.ext_iff.mp h).2.2
  exact ⟨rfl, congrFun hargs 0⟩

private lemma benchRat_ground_eq (g : Rule benchRatPred ℚ (Fin 1))
    (hg : g ∈ benchRatProgram.ground) :
    g = ⟨.rel (benchRatAtom 1 (Fin 1) 0),
      [.boxMinus (NonnegMetricInterval.Icc 0 (1 / 2) le_rfl (by norm_num))
        (.rel (benchRatAtom 0 (Fin 1) 0))],
      [.rel (benchRatAtom 1 (Fin 1) 0)]⟩ := by
  rw [Program.mem_ground_iff] at hg
  rcases hg with ⟨r, hr, hgr⟩
  rw [Rule.isGroundingOf_iff_exists_total] at hgr
  rcases hgr with ⟨σ, rfl⟩
  dsimp only [benchRatProgram] at hr
  rw [Finset.mem_singleton] at hr
  subst hr
  have hσ : Sum.elim id σ = Sum.elim id (fun _ : Fin 1 ↦ (0 : Fin 1)) := by
    funext x
    rcases x with c | v
    · rfl
    · simp [Subsingleton.elim (σ v) 0]
  rw [hσ]
  rfl

/-- Intended-domain benchmark over $\mathbb{Q}$: a safe DatalogMTL$^\neg$ program with a
half-open rational dataset fact $\mathrm{trigger}(0)@[0,1)$ and past metric box
$\boxminus_{[0,1/2]}$ coupled with self-negation admits no two-valued stable model (and hence no
stable HT-model), while its well-founded model exists and leaves `osc(0)` undefined at
$t = 3/4$. -/
theorem benchRat_no_twoValStableModel :
    (¬ ∃ I : Interpretation benchRatPred ℚ (Fin 1),
      IsTwoValStableModel I benchRatDataset benchRatProgram) ∧
    (¬ ∃ I : Interpretation benchRatPred ℚ (Fin 1),
      IsStableHTModel I benchRatDataset benchRatProgram) ∧
    IsThreeValStableModel (wellFoundedModel benchRatDataset benchRatProgram)
      benchRatDataset benchRatProgram ∧
    benchRatAtom 1 (Fin 1) 0 ∉
      (wellFoundedModel benchRatDataset benchRatProgram).fst (3 / 4 : ℚ) ∧
    benchRatAtom 1 (Fin 1) 0 ∈
      (wellFoundedModel benchRatDataset benchRatProgram).snd (3 / 4 : ℚ) := by
  have hg : (⟨.rel (benchRatAtom 1 (Fin 1) 0),
      [.boxMinus (NonnegMetricInterval.Icc 0 (1 / 2) le_rfl (by norm_num))
        (.rel (benchRatAtom 0 (Fin 1) 0))],
      [.rel (benchRatAtom 1 (Fin 1) 0)]⟩ : Rule benchRatPred ℚ (Fin 1)) ∈
        benchRatProgram.ground := by
    rw [Program.mem_ground_iff]
    refine ⟨benchRatRule, Finset.mem_singleton_self _, ?_⟩
    rw [Rule.isGroundingOf_iff_exists_total]
    exact ⟨fun _ ↦ 0, rfl⟩
  have htrig : ∀ I : Interpretation benchRatPred ℚ (Fin 1),
      IsDatasetModel I benchRatDataset →
      (MetricAtom.boxMinus (NonnegMetricInterval.Icc 0 (1 / 2) le_rfl (by norm_num))
        (.rel (benchRatAtom 0 (Fin 1) 0))).evalTwoVal I (3 / 4 : ℚ) = true := by
    intro I hD
    rw [MetricAtom.evalTwoVal_boxMinus_eq_true]
    intro t' ht'
    rw [NonnegMetricInterval.mem_Icc] at ht'
    rw [MetricAtom.evalTwoVal_rel_eq_true]
    refine (isDatasetModel_iff _ _).mp hD benchRatFact (Finset.mem_singleton_self _) t' ?_
    rw [benchRatFact, MetricInterval.mem_Ico]
    constructor <;> linarith [ht'.1, ht'.2]
  have hno_st : ¬ ∃ I : Interpretation benchRatPred ℚ (Fin 1),
      IsTwoValStableModel I benchRatDataset benchRatProgram := by
    rintro ⟨I, hst⟩
    rw [isTwoValStableModel_iff_least_prefixpt] at hst
    rcases hst with ⟨hfix, hleast⟩
    have hmod : IsTwoValModel I benchRatDataset benchRatProgram :=
      (isTwoValModel_iff_prefixpt I benchRatDataset benchRatProgram).mpr hfix.le
    have hbox := htrig I ((isTwoValModel_iff _ _ _).mp hmod).2
    have hosc : benchRatAtom 1 (Fin 1) 0 ∈ I (3 / 4 : ℚ) := by
      by_contra hnot
      have him : benchRatAtom 1 (Fin 1) 0 ∈
          twoValImmed benchRatDataset benchRatProgram I (3 / 4 : ℚ) := by
        rw [mem_twoValImmed_iff]
        refine Or.inr ⟨_, hg, (3 / 4 : ℚ), ?_, by simp [HeadAtom.expansion_rel]⟩
        rw [evalTwoValBody_rule_iff]
        refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
        · simp only [List.mem_singleton] at hm; subst hm; exact hbox
        · simp only [List.mem_singleton] at hm; subst hm
          rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true]; exact hnot
      rw [hfix] at him
      exact hnot him
    let Z : Interpretation benchRatPred ℚ (Fin 1) :=
      fun s ↦ if s = (3 / 4 : ℚ) then I s \ {benchRatAtom 1 (Fin 1) 0} else I s
    have hZ_le : Z ≤ I := fun s a ha ↦ by
      dsimp only [Z] at ha
      split_ifs at ha
      · exact ha.1
      · exact ha
    have hZ_pre : threeValImmed₁ benchRatDataset benchRatProgram Z I ≤ Z := by
      intro s a ha
      have haI : a ∈ I s := by
        have hle1 := threeValImmed₁_mono_left benchRatDataset benchRatProgram hZ_le s ha
        have hfst := congrArg Order.ConsistentPair.fst
          (threeValImmed_exact benchRatDataset benchRatProgram I)
        simp only [fst_threeValImmed, Order.ConsistentPair.fst_exact,
          Order.ConsistentPair.snd_exact] at hfst
        rw [← hfix, ← hfst]
        exact hle1
      change a ∈ threeValImmed₁ benchRatDataset benchRatProgram
        (Order.ConsistentPair.mk' Z I hZ_le).fst
        (Order.ConsistentPair.mk' Z I hZ_le).snd s at ha
      rw [mem_threeValImmed₁_iff] at ha
      dsimp only [Z]
      split_ifs with hs
      · subst hs
        refine ⟨haI, fun haeq ↦ ?_⟩
        rw [Set.mem_singleton_iff] at haeq
        subst haeq
        rcases ha with ⟨f, hfD, hat, _⟩ | ⟨g, hgP, t', hB, hexp⟩
        · simp only [benchRatDataset, Finset.mem_singleton] at hfD
          subst hfD
          exact absurd (benchRatAtom_inj hat).1 (by decide)
        · obtain rfl := benchRat_ground_eq g hgP
          simp only [HeadAtom.expansion_rel, Set.mem_singleton_iff, Prod.mk.injEq] at hexp
          rcases hexp with ⟨_, rfl⟩
          rw [evalThreeValBody_rule_eq_true_iff, Order.ConsistentPair.snd_mk'] at hB
          have hneg := hB.2 _ (List.mem_singleton.mpr rfl)
          rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true] at hneg
          exact hneg hosc
      · exact haI
    have hI_le_Z := hleast Z hZ_le hZ_pre (3 / 4 : ℚ) hosc
    dsimp only [Z] at hI_le_Z
    split_ifs at hI_le_Z with hne
    · exact hI_le_Z.2 rfl
    · exact absurd rfl hne
  have hno_ht : ¬ ∃ I : Interpretation benchRatPred ℚ (Fin 1),
      IsStableHTModel I benchRatDataset benchRatProgram := by
    rintro ⟨I, hht⟩
    exact hno_st ⟨I, (isStableHTModel_iff_isTwoValStableModel I _ _).mp hht⟩
  have hwf := isThreeValStableModel_wellFoundedModel benchRatDataset benchRatProgram
  have hwf_fix : threeValImmed benchRatDataset benchRatProgram
      (wellFoundedModel benchRatDataset benchRatProgram) =
      wellFoundedModel benchRatDataset benchRatProgram := by
    have hfix := ((Order.isStableFixpoint_iff _ _).mp
      ((isThreeValStableModel_iff _ _ _).mp hwf)).1
    rwa [threeValImmedHom_apply] at hfix
  have hwf_ds : IsDatasetModel (wellFoundedModel benchRatDataset benchRatProgram).fst
      benchRatDataset := by
    rw [isDatasetModel_iff]
    intro f hf t htf
    have hmem : f.atom ∈ (threeValImmed benchRatDataset benchRatProgram
        (wellFoundedModel benchRatDataset benchRatProgram)).fst t := by
      rw [fst_threeValImmed, mem_threeValImmed₁_iff]
      exact Or.inl ⟨f, hf, rfl, htf⟩
    rwa [hwf_fix] at hmem
  have hwf_box : (MetricAtom.boxMinus (NonnegMetricInterval.Icc 0 (1 / 2) le_rfl (by norm_num))
      (.rel (benchRatAtom 0 (Fin 1) 0))).evalTwoVal
        (wellFoundedModel benchRatDataset benchRatProgram).fst (3 / 4 : ℚ) = true :=
    htrig _ hwf_ds
  have hwf_box_snd : (MetricAtom.boxMinus (NonnegMetricInterval.Icc 0 (1 / 2) le_rfl (by norm_num))
      (.rel (benchRatAtom 0 (Fin 1) 0))).evalTwoVal
        (wellFoundedModel benchRatDataset benchRatProgram).snd (3 / 4 : ℚ) = true :=
    top_le_iff.mp (hwf_box.symm.trans_le
      (MetricAtom.evalTwoVal_mono _ (wellFoundedModel benchRatDataset benchRatProgram).le_coord _))
  have hnotfst : benchRatAtom 1 (Fin 1) 0 ∉
      (wellFoundedModel benchRatDataset benchRatProgram).fst (3 / 4 : ℚ) := by
    intro hmem
    have hsnd : benchRatAtom 1 (Fin 1) 0 ∈
        (wellFoundedModel benchRatDataset benchRatProgram).snd (3 / 4 : ℚ) :=
      (wellFoundedModel benchRatDataset benchRatProgram).le_coord _ hmem
    rw [← hwf_fix, fst_threeValImmed, mem_threeValImmed₁_iff] at hmem
    rcases hmem with ⟨f, hfD, hat, _⟩ | ⟨g, hgP, t', hB, hexp⟩
    · simp only [benchRatDataset, Finset.mem_singleton] at hfD
      subst hfD
      exact absurd (benchRatAtom_inj hat).1 (by decide)
    · obtain rfl := benchRat_ground_eq g hgP
      simp only [HeadAtom.expansion_rel, Set.mem_singleton_iff, Prod.mk.injEq] at hexp
      rcases hexp with ⟨_, rfl⟩
      rw [evalThreeValBody_rule_eq_true_iff] at hB
      have hneg := hB.2 _ (List.mem_singleton.mpr rfl)
      rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true] at hneg
      exact hneg hsnd
  have hsnd : benchRatAtom 1 (Fin 1) 0 ∈
      (wellFoundedModel benchRatDataset benchRatProgram).snd (3 / 4 : ℚ) := by
    by_contra hnot
    have hnot_fst : benchRatAtom 1 (Fin 1) 0 ∉
        (wellFoundedModel benchRatDataset benchRatProgram).fst (3 / 4 : ℚ) :=
      fun h ↦ hnot ((wellFoundedModel benchRatDataset benchRatProgram).le_coord _ h)
    have hmem : benchRatAtom 1 (Fin 1) 0 ∈ (threeValImmed benchRatDataset benchRatProgram
        (wellFoundedModel benchRatDataset benchRatProgram)).snd (3 / 4 : ℚ) := by
      rw [snd_threeValImmed, mem_threeValImmed₂_iff]
      refine Or.inr ⟨_, hg, (3 / 4 : ℚ), ?_, by simp [HeadAtom.expansion_rel]⟩
      rw [evalThreeValBody_rule_ne_false_iff]
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · simp only [List.mem_singleton] at hm; subst hm; exact hwf_box_snd
      · simp only [List.mem_singleton] at hm; subst hm
        rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true]; exact hnot_fst
    rw [hwf_fix] at hmem
    exact hnot hmem
  exact ⟨hno_st, hno_ht, hwf, hnotfst, hsnd⟩

end IntendedDomainBenchmarks

end Papers.arxiv_2601_03841
