module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Pollaci, "Fixpoint Semantics for
   DatalogMTL with Negation", EPTCS 439, 2026, pp. 263-277, arXiv:2601.03841,
   https://arxiv.org/abs/2601.03841v1 (doi:10.4204/EPTCS.439.19). Original paper copyright (c)
   2026 S. Pollaci, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2601_03841.Fixpoint

/-!
# Comparison with Here-and-There Models and Stable HT-Models (`arXiv:2601.03841v1`)

Formalizes Section 5 of Samuele Pollaci, *Fixpoint Semantics for DatalogMTL with Negation*
(EPTCS 439, 2026, pp. 263–277; `arXiv:2601.03841v1`), strictly scoped inside
`namespace Papers.arxiv_2601_03841`:

1. **Here-and-There Models (`IsHTModel`)**:
   - Every three-valued model of $\mathcal{D}$ and $\Pi$ is an HT-model
     (`IsThreeValModel.isHTModel`), and the exact characterization of three-valued models in terms
     of the HT-style conditions (`isThreeValModel_iff_ht_conds`) explains why the converse fails.
   - Concrete counterexamples (`htModel_not_threeValModel_int`, `htModel_not_threeValModel_rat`)
     showing that HT-models need not be three-valued models on both $\mathbb{Z}$ and $\mathbb{Q}$.
2. **Equivalence of Stable HT-Models and Two-Valued Stable Models
   (`IsStableHTModel`, `isStableHTModel_iff_isTwoValStableModel`)**:
   - Any HT-model $(I, J)$ yields a pre-fixpoint $I$ of $\Psi_{\mathcal{D}, \Pi}^1(\cdot, J)$
     (`IsHTModel.prefixpt_threeValImmed₁`).
   - A two-valued interpretation $I$ is a stable HT-model of $\mathcal{D}$ and $\Pi$ if and only
     if it is a two-valued stable model of $\mathcal{D}$ and $\Pi$.

## Main declarations

- `IsHTModel`, `isHTModel_iff`, `isHTModel_exact_iff`:
  HT-models of a dataset and program.
- `IsThreeValModel.isHTModel`, `isThreeValModel_iff_ht_conds`,
  `htModel_not_threeValModel_int`, `htModel_not_threeValModel_rat`:
  comparison between three-valued models and HT-models.
- `IsStableHTModel`, `isStableHTModel_iff_minimal`,
  `IsHTModel.prefixpt_threeValImmed₁`,
  `isStableHTModel_iff_isTwoValStableModel`: equivalence of stable HT-models and
  two-valued stable models.

## Source correspondence

- `main.tex` (`arXiv:2601.03841v1`, Section 5):
  - `\label{def:HTmodel}` (`IsHTModel`)
  - `\label{prop:HTiffthreevalued}` (`IsThreeValModel.isHTModel`)
  - Lines 535–546 (`isThreeValModel_iff_ht_conds`, `htModel_not_threeValModel_int`,
    `htModel_not_threeValModel_rat`)
  - `\label{def:stablewalega}` (`IsStableHTModel`)
  - `\label{lemma:HTprefixpt}` (`IsHTModel.prefixpt_threeValImmed₁`)
  - Theorem (lines 572–599) (`isStableHTModel_iff_isTwoValStableModel`)
-/

public section

namespace Papers.arxiv_2601_03841

open PaperLib

section HTModels

variable {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [AddCommGroup T] [DecidableEq Var]

/-- A consistent pair $\mathcal{I} = (I_1, I_2) \in \mathbb{I}^c$ is an **HT-model** of dataset
$\mathcal{D}$ and program $\Pi$ if $I_1$ is a model of $\mathcal{D}$ and for every ground rule
$M \leftarrow M_1 \wedge \dots \wedge M_k \wedge \mathsf{not}\; M_{k+1} \wedge \dots \wedge
\mathsf{not}\; M_m \in \mathsf{ground}(\Pi)$ and every $t \in T$:
1. if $\llbracket M_i \rrbracket(I_1, t) = \mathit{true}$ for all positive atoms and
   $\llbracket M_j \rrbracket(I_2, t) = \mathit{false}$ for all negated atoms, then
   $\llbracket M \rrbracket(I_1, t) = \mathit{true}$;
2. if $\llbracket M_i \rrbracket(I_2, t) = \mathit{true}$ for all positive atoms and
   $\llbracket M_j \rrbracket(I_2, t) = \mathit{false}$ for all negated atoms, then
   $\llbracket M \rrbracket(I_2, t) = \mathit{true}$. -/
def IsHTModel (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) : Prop :=
  IsDatasetModel I.fst D ∧
    ∀ g ∈ P.ground, ∀ t : T,
      ((∀ m ∈ g.posBody, m.evalTwoVal I.fst t = true) →
        (∀ m ∈ g.negBody, m.evalTwoVal I.snd t = false) →
          g.head.toMetricAtom.evalTwoVal I.fst t = true) ∧
      ((∀ m ∈ g.posBody, m.evalTwoVal I.snd t = true) →
        (∀ m ∈ g.negBody, m.evalTwoVal I.snd t = false) →
          g.head.toMetricAtom.evalTwoVal I.snd t = true)

/-- Unfolding characterization of `IsHTModel`. -/
@[simp, grind =]
lemma isHTModel_iff (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsHTModel I D P ↔
      IsDatasetModel I.fst D ∧
        ∀ g ∈ P.ground, ∀ t : T,
          ((∀ m ∈ g.posBody, m.evalTwoVal I.fst t = true) →
            (∀ m ∈ g.negBody, m.evalTwoVal I.snd t = false) →
              g.head.toMetricAtom.evalTwoVal I.fst t = true) ∧
          ((∀ m ∈ g.posBody, m.evalTwoVal I.snd t = true) →
            (∀ m ∈ g.negBody, m.evalTwoVal I.snd t = false) →
              g.head.toMetricAtom.evalTwoVal I.snd t = true) :=
  Iff.rfl

/-- An exact pair $(I, I)$ is an HT-model of $\mathcal{D}$ and $\Pi$ iff $I$ is a two-valued
model of $\mathcal{D}$ and $\Pi$. -/
theorem isHTModel_exact_iff (I : Interpretation Pred T Const)
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsHTModel (Order.ConsistentPair.exact I) D P ↔ IsTwoValModel I D P := by
  rw [isHTModel_iff, isTwoValModel_iff, isTwoValProgramModel_iff,
    Order.ConsistentPair.fst_exact, Order.ConsistentPair.snd_exact]
  constructor
  · rintro ⟨hD, hP⟩
    refine ⟨fun g hg t ↦ ?_, hD⟩
    rw [Bool.le_iff_imp, evalTwoValBody_rule_iff]
    rintro ⟨hpos, hneg⟩
    exact (hP g hg t).1 hpos hneg
  · rintro ⟨hP, hD⟩
    refine ⟨hD, fun g hg t ↦ ?_⟩
    have hle := hP g hg t
    rw [Bool.le_iff_imp, evalTwoValBody_rule_iff] at hle
    exact ⟨fun hpos hneg ↦ hle ⟨hpos, hneg⟩, fun hpos hneg ↦ hle ⟨hpos, hneg⟩⟩

/-- Every three-valued model of $\mathcal{D}$ and $\Pi$ is an HT-model of $\mathcal{D}$ and
$\Pi$. -/
theorem IsThreeValModel.isHTModel {I : Order.ConsistentPair (Interpretation Pred T Const)}
    {D : Dataset Pred T Const} {P : Program Pred T Const Var} (h : IsThreeValModel I D P) :
    IsHTModel I D P := by
  rw [isThreeValModel_iff, isThreeValProgramModel_iff] at h
  rw [isHTModel_iff]
  refine ⟨h.2, fun g hg t ↦ ⟨fun hpos hneg ↦ ?_, fun hpos hneg ↦ ?_⟩⟩
  · have hB : evalThreeValBody g.bodyLits I t = threeValTrue :=
      (evalThreeValBody_rule_eq_true_iff g I t).mpr ⟨hpos, hneg⟩
    have htr := Order.ConsistentPair.trLE_iff.mp (h.1 g hg t)
    rw [hB, fst_threeValTrue, MetricAtom.fst_evalThreeVal] at htr
    exact top_le_iff.mp htr.1
  · have hneg1 : ∀ m ∈ g.negBody, m.evalTwoVal I.fst t = false := fun m hm ↦
      le_bot_iff.mp ((m.evalTwoVal_mono I.le_coord t).trans (hneg m hm).le)
    have hB : evalThreeValBody g.bodyLits I t ≠ threeValFalse :=
      (evalThreeValBody_rule_ne_false_iff g I t).mpr ⟨hpos, hneg1⟩
    have htr := Order.ConsistentPair.trLE_iff.mp (h.1 g hg t)
    have hBs : (evalThreeValBody g.bodyLits I t).snd = true := by
      rcases eq_threeVal_cases (evalThreeValBody g.bodyLits I t) with hb | hb | hb
      · exact absurd hb hB
      · rw [hb, snd_threeValUndef]
      · rw [hb, snd_threeValTrue]
    rw [hBs, MetricAtom.snd_evalThreeVal] at htr
    exact top_le_iff.mp htr.2

/-- Exact HT-style characterization of three-valued models: the second condition requires
$\llbracket M_j \rrbracket(I_1, t) = \mathit{false}$ rather than
$\llbracket M_j \rrbracket(I_2, t) = \mathit{false}$. -/
theorem isThreeValModel_iff_ht_conds (I : Order.ConsistentPair (Interpretation Pred T Const))
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsThreeValModel I D P ↔
      IsDatasetModel I.fst D ∧
        ∀ g ∈ P.ground, ∀ t : T,
          ((∀ m ∈ g.posBody, m.evalTwoVal I.fst t = true) →
            (∀ m ∈ g.negBody, m.evalTwoVal I.snd t = false) →
              g.head.toMetricAtom.evalTwoVal I.fst t = true) ∧
          ((∀ m ∈ g.posBody, m.evalTwoVal I.snd t = true) →
            (∀ m ∈ g.negBody, m.evalTwoVal I.fst t = false) →
              g.head.toMetricAtom.evalTwoVal I.snd t = true) := by
  rw [isThreeValModel_iff, isThreeValProgramModel_iff]
  constructor
  · intro h
    refine ⟨h.2, fun g hg t ↦ ⟨fun hpos hneg ↦ ?_, fun hpos hneg ↦ ?_⟩⟩
    · have hB := (evalThreeValBody_rule_eq_true_iff g I t).mpr ⟨hpos, hneg⟩
      have htr := (Order.ConsistentPair.trLE_iff.mp (h.1 g hg t)).1
      rw [hB, fst_threeValTrue, MetricAtom.fst_evalThreeVal] at htr
      exact top_le_iff.mp htr
    · have hB := (evalThreeValBody_rule_ne_false_iff g I t).mpr ⟨hpos, hneg⟩
      have htr := (Order.ConsistentPair.trLE_iff.mp (h.1 g hg t)).2
      have hBs : (evalThreeValBody g.bodyLits I t).snd = true := by
        rcases eq_threeVal_cases (evalThreeValBody g.bodyLits I t) with hb | hb | hb
        · exact absurd hb hB
        · rw [hb, snd_threeValUndef]
        · rw [hb, snd_threeValTrue]
      rw [hBs, MetricAtom.snd_evalThreeVal] at htr
      exact top_le_iff.mp htr
  · rintro ⟨hD, hP⟩
    refine ⟨fun g hg t ↦ ?_, hD⟩
    rw [Order.ConsistentPair.trLE_iff, MetricAtom.fst_evalThreeVal, MetricAtom.snd_evalThreeVal]
    refine ⟨?_, ?_⟩
    · rw [Bool.le_iff_imp]
      intro hB1
      have hB : evalThreeValBody g.bodyLits I t = threeValTrue := by
        apply Order.ConsistentPair.ext hB1
        exact top_le_iff.mp (hB1.symm.trans_le (evalThreeValBody g.bodyLits I t).le_coord)
      rw [evalThreeValBody_rule_eq_true_iff] at hB
      exact (hP g hg t).1 hB.1 hB.2
    · rw [Bool.le_iff_imp]
      intro hB2
      have hB : evalThreeValBody g.bodyLits I t ≠ threeValFalse := fun h ↦ by
        rw [h, snd_threeValFalse] at hB2
        cases hB2
      rw [evalThreeValBody_rule_ne_false_iff] at hB
      exact (hP g hg t).2 hB.1 hB.2

end HTModels

section HTCounterexamples

private lemma ht_not_threeval_generic {T : Type*} [LinearOrder T] [AddCommGroup T] (t : T) :
    ∃ (I : Order.ConsistentPair (Interpretation propPred0 T Empty))
      (D : Dataset propPred0 T Empty) (P : Program propPred0 T Empty Empty),
      IsHTModel I D P ∧ ¬ IsThreeValModel I D P := by
  let r₀ : Rule propPred0 T Empty := ⟨.rel pAtom, [], [.rel qAtom]⟩
  let r : Rule propPred0 T (Empty ⊕ Empty) := r₀.map Sum.inl
  have hsafe : ∀ x ∈ ({r} : Finset (Rule propPred0 T (Empty ⊕ Empty))), x.IsSafe :=
    fun _ _ ↦ (Rule.isSafe_iff _).mpr fun v _ ↦ v.elim
  let D : Dataset propPred0 T Empty := ∅
  let P : Program propPred0 T Empty Empty := ⟨{r}, hsafe⟩
  let I : Order.ConsistentPair (Interpretation propPred0 T Empty) :=
    Order.ConsistentPair.mk' (fun _ ↦ ∅) (fun _ ↦ {qAtom}) (fun _ _ h ↦ False.elim h)
  have hIfst : ∀ s, I.fst s = ∅ := fun _ ↦ rfl
  have hIsnd : ∀ s, I.snd s = {qAtom} := fun _ ↦ rfl
  have hg₀ : r₀ ∈ P.ground :=
    (Program.mem_ground_iff P r₀).mpr ⟨r, Finset.mem_singleton_self _,
      Rule.isGroundingOf_map_inl r₀⟩
  refine ⟨I, D, P, ?_, fun h3 ↦ ?_⟩
  · rw [isHTModel_iff, isDatasetModel_iff]
    refine ⟨fun _ hf ↦ False.elim (by simp [D] at hf), fun g hg s ↦ ?_⟩
    rcases (Program.mem_ground_iff P g).mp hg with ⟨r', hr', hgr⟩
    rcases (Rule.isGroundingOf_iff g r').mp hgr with ⟨σ, _, hmap⟩
    rw [Finset.mem_singleton] at hr'
    subst hr'
    have hcomp : (Sum.elim some σ ∘ Sum.inl : Empty → Option Empty) = some :=
      funext fun _ ↦ rfl
    dsimp only [r] at hmap
    rw [Rule.map_comp, hcomp] at hmap
    obtain rfl := Rule.map_injective (@Option.some_injective Empty) hmap.symm
    refine ⟨fun _ hneg ↦ ?_, fun _ hneg ↦ ?_⟩
    · have hq := hneg (.rel qAtom) (by simp [r₀])
      rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true, hIsnd] at hq
      exact absurd (Set.mem_singleton qAtom) hq
    · have hq := hneg (.rel qAtom) (by simp [r₀])
      rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true, hIsnd] at hq
      exact absurd (Set.mem_singleton qAtom) hq
  · have hcond := ((isThreeValModel_iff_ht_conds I D P).mp h3).2 r₀ hg₀ t
    have hneg1 : ∀ m ∈ r₀.negBody, m.evalTwoVal I.fst t = false := fun m hm ↦ by
      simp only [r₀, List.mem_singleton] at hm
      subst hm
      rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true, hIfst]
      exact Set.notMem_empty qAtom
    have hp := hcond.2 (fun m hm ↦ by simp [r₀] at hm) hneg1
    change (MetricAtom.rel pAtom).evalTwoVal I.snd t = true at hp
    rw [MetricAtom.evalTwoVal_rel_eq_true, hIsnd, Set.mem_singleton_iff] at hp
    have hpred := eq_of_heq (RelAtom.ext_iff.mp hp).2.1
    cases hpred

/-- Concrete example on $\mathbb{Z}$ showing that an HT-model need not be a three-valued model:
the empty dataset with rule $P \leftarrow \mathsf{not}\; Q$ under $I_1 = \emptyset$, $I_2 = \{Q\}$.
-/
theorem htModel_not_threeValModel_int :
    ∃ (I : Order.ConsistentPair (Interpretation propPred0 ℤ Empty))
      (D : Dataset propPred0 ℤ Empty) (P : Program propPred0 ℤ Empty Empty),
      IsHTModel I D P ∧ ¬ IsThreeValModel I D P :=
  ht_not_threeval_generic (0 : ℤ)

/-- Concrete example on $\mathbb{Q}$ showing that an HT-model need not be a three-valued model:
the empty dataset with rule $P \leftarrow \mathsf{not}\; Q$ under $I_1 = \emptyset$, $I_2 = \{Q\}$.
-/
theorem htModel_not_threeValModel_rat :
    ∃ (I : Order.ConsistentPair (Interpretation propPred0 ℚ Empty))
      (D : Dataset propPred0 ℚ Empty) (P : Program propPred0 ℚ Empty Empty),
      IsHTModel I D P ∧ ¬ IsThreeValModel I D P :=
  ht_not_threeval_generic (0 : ℚ)

end HTCounterexamples

section StableHTModels

variable {Pred : ℕ → Type*} {T Const Var : Type*} [LinearOrder T] [AddCommGroup T] [DecidableEq Var]

/-- A two-valued interpretation $I \in \mathbb{I}$ is a **stable HT-model** of dataset
$\mathcal{D}$ and program $\Pi$ if $(I, I)$ is an HT-model of $\mathcal{D}$ and $\Pi$ and
$I = \bigsqcap_\subseteq \{ J \le I \mid (J, I) \text{ is an HT-model of } \mathcal{D} \text{
and } \Pi \}$. -/
def IsStableHTModel (I : Interpretation Pred T Const)
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) : Prop :=
  IsHTModel (Order.ConsistentPair.exact I) D P ∧
    I = sInf { J : Interpretation Pred T Const |
      ∃ hJI : J ≤ I, IsHTModel (Order.ConsistentPair.mk' J I hJI) D P }

/-- Minimality characterization of `IsStableHTModel`: $I$ is a two-valued model of
$\mathcal{D}$ and $\Pi$ with no strictly smaller $J < I$ such that $(J, I)$ is an HT-model. -/
theorem isStableHTModel_iff_minimal (I : Interpretation Pred T Const)
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsStableHTModel I D P ↔
      IsTwoValModel I D P ∧
        ∀ J : Interpretation Pred T Const, ∀ hJI : J ≤ I,
          IsHTModel (Order.ConsistentPair.mk' J I hJI) D P → I ≤ J := by
  constructor
  · rintro ⟨hII, hInf⟩
    refine ⟨(isHTModel_exact_iff I D P).mp hII, fun J hJI hJI_ht ↦ ?_⟩
    rw [hInf]
    exact sInf_le ⟨hJI, hJI_ht⟩
  · rintro ⟨hmod, hmin⟩
    have hII : IsHTModel (Order.ConsistentPair.exact I) D P :=
      (isHTModel_exact_iff I D P).mpr hmod
    refine ⟨hII, le_antisymm (le_sInf ?_) (sInf_le ⟨le_rfl, hII⟩)⟩
    rintro J ⟨hJI, hJI_ht⟩
    exact hmin J hJI hJI_ht

/-- Any HT-model $(I, J)$ yields a pre-fixpoint $I$ of $\Psi_{\mathcal{D}, \Pi}^1(\cdot, J)$. -/
theorem IsHTModel.prefixpt_threeValImmed₁ {I J : Interpretation Pred T Const} {hIJ : I ≤ J}
    {D : Dataset Pred T Const} {P : Program Pred T Const Var}
    (h : IsHTModel (Order.ConsistentPair.mk' I J hIJ) D P) :
    threeValImmed₁ D P I J ≤ I := by
  rw [isHTModel_iff, isDatasetModel_iff, Order.ConsistentPair.fst_mk',
    Order.ConsistentPair.snd_mk'] at h
  intro t a ha
  rw [mem_threeValImmed₁_apply] at ha
  rcases ha with ⟨f, hfD, rfl, htf⟩ | ⟨g, hgP, t', hpos, hneg, hexp⟩
  · exact h.1 f hfD t htf
  · have hM := (h.2 g hgP t').1 hpos hneg
    have ha_eval := (headAtom_propertyF_twoVal g.head I t').mp hM (a, t) hexp
    simpa using ha_eval

/-- Main Equivalence Theorem: a two-valued interpretation $I$ is a stable HT-model of
$\mathcal{D}$ and $\Pi$ if and only if $I$ is a two-valued stable model of $\mathcal{D}$ and $\Pi$.
-/
theorem isStableHTModel_iff_isTwoValStableModel (I : Interpretation Pred T Const)
    (D : Dataset Pred T Const) (P : Program Pred T Const Var) :
    IsStableHTModel I D P ↔ IsTwoValStableModel I D P := by
  rw [isStableHTModel_iff_minimal, isTwoValStableModel_iff_least_prefixpt]
  constructor
  · rintro ⟨hmod, hmin⟩
    have hpre : twoValImmed D P I ≤ I := (isTwoValModel_iff_prefixpt I D P).mp hmod
    have hJ₁_le : threeValImmed₁ D P I I ≤ I :=
      threeValImmed₁_maps_Iic_of_model D P hpre le_rfl
    have hJ₁_ht : IsHTModel (Order.ConsistentPair.mk' (threeValImmed₁ D P I I) I hJ₁_le) D P := by
      rw [isHTModel_iff, isDatasetModel_iff, Order.ConsistentPair.fst_mk',
        Order.ConsistentPair.snd_mk']
      refine ⟨fun f hfD t htf ↦ ?_, fun g hgP t ↦ ⟨fun hpos hneg ↦ ?_, fun hpos hneg ↦ ?_⟩⟩
      · rw [mem_threeValImmed₁_apply]
        exact Or.inl ⟨f, hfD, rfl, htf⟩
      · have hposI : ∀ m ∈ g.posBody, m.evalTwoVal I t = true := fun m hm ↦
          top_le_iff.mp ((hpos m hm).symm.trans_le (m.evalTwoVal_mono hJ₁_le t))
        rw [headAtom_propertyF_twoVal]
        intro p hp
        have hp_mem : p.1 ∈ threeValImmed₁ D P I I p.2 := by
          rw [mem_threeValImmed₁_apply]
          exact Or.inr ⟨g, hgP, t, hposI, hneg, hp⟩
        exact (MetricAtom.evalTwoVal_rel_eq_true p.1 _ p.2).mpr hp_mem
      · have hM1 : g.head.toMetricAtom.evalTwoVal (threeValImmed₁ D P I I) t = true := by
          rw [headAtom_propertyF_twoVal]
          intro p hp
          have hp_mem : p.1 ∈ threeValImmed₁ D P I I p.2 := by
            rw [mem_threeValImmed₁_apply]
            exact Or.inr ⟨g, hgP, t, hpos, hneg, hp⟩
          exact (MetricAtom.evalTwoVal_rel_eq_true p.1 _ p.2).mpr hp_mem
        exact top_le_iff.mp (hM1.symm.trans_le (g.head.toMetricAtom.evalTwoVal_mono hJ₁_le t))
    have hI_le_J₁ : I ≤ threeValImmed₁ D P I I := hmin _ hJ₁_le hJ₁_ht
    have hI_eq_J₁ : threeValImmed₁ D P I I = I := le_antisymm hJ₁_le hI_le_J₁
    have hT_eq : twoValImmed D P I = I := by
      have hfst := congrArg Order.ConsistentPair.fst (threeValImmed_exact D P I)
      rw [fst_threeValImmed, Order.ConsistentPair.fst_exact] at hfst
      exact hfst.symm.trans hI_eq_J₁
    refine ⟨hT_eq, fun Z hZ hZpre ↦ ?_⟩
    have hZ_ht : IsHTModel (Order.ConsistentPair.mk' Z I hZ) D P := by
      rw [isHTModel_iff, isDatasetModel_iff, Order.ConsistentPair.fst_mk',
        Order.ConsistentPair.snd_mk']
      refine ⟨fun f hfD t htf ↦ ?_, fun g hgP t ↦ ⟨fun hpos hneg ↦ ?_, fun hpos hneg ↦ ?_⟩⟩
      · refine hZpre t ?_
        rw [mem_threeValImmed₁_apply]
        exact Or.inl ⟨f, hfD, rfl, htf⟩
      · rw [headAtom_propertyF_twoVal]
        intro p hp
        have hp_mem : p.1 ∈ threeValImmed₁ D P Z I p.2 := by
          rw [mem_threeValImmed₁_apply]
          exact Or.inr ⟨g, hgP, t, hpos, hneg, hp⟩
        exact (MetricAtom.evalTwoVal_rel_eq_true p.1 Z p.2).mpr (hZpre p.2 hp_mem)
      · have hle := (isTwoValProgramModel_iff I P).mp ((isTwoValModel_iff I D P).mp hmod).1 g hgP t
        rw [Bool.le_iff_imp, evalTwoValBody_rule_iff] at hle
        exact hle ⟨hpos, hneg⟩
    exact hmin Z hZ hZ_ht
  · rintro ⟨hT_eq, hleast⟩
    have hmod : IsTwoValModel I D P := (isTwoValModel_iff_prefixpt I D P).mpr hT_eq.le
    refine ⟨hmod, fun J hJI hJI_ht ↦ ?_⟩
    exact hleast J hJI hJI_ht.prefixpt_threeValImmed₁

end StableHTModels

end Papers.arxiv_2601_03841
