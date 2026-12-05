module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Pollaci, "Fixpoint Semantics for
   DatalogMTL with Negation", EPTCS 439, 2026, pp. 263-277, arXiv:2601.03841,
   https://arxiv.org/abs/2601.03841v1 (doi:10.4204/EPTCS.439.19). Original paper copyright (c)
   2026 S. Pollaci, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2601_03841.Semantics

/-!
# Section 3 Errata Counterexamples (`arXiv:2601.03841`)

Formalizes concrete counterexamples to two literal statements in Section 3 of Samuele Pollaci,
*Fixpoint Semantics for DatalogMTL with Negation* (EPTCS 439, 2026, pp. 263–277;
`arXiv:2601.03841`), strictly scoped inside `namespace Papers.arxiv_2601_03841`:

1. **Coordinatewise body evaluation on negated undefined atoms**:
   `remark_threevaluedsemantics_counterexample_int` and
   `remark_threevaluedsemantics_counterexample_rat` show that on both $\mathbb{Z}$ and $\mathbb{Q}$,
   three-valued body evaluation can yield $\mathit{undef}$ while coordinatewise two-valued body
   evaluation yields $(\mathit{true}, \mathit{false})$.
2. **Precision-order pre-fixpoint vs. three-valued models**:
   `prop_threevaliffprefixpt_not_le_p_mp` and `prop_threevaliffprefixpt_not_le_p_mpr` show that
   neither direction of the pre-fixpoint characterization holds under the precision order $\le_p$
   (whereas both hold under the truth order $\le_\tau$, proved in
   `isThreeValModel_iff_trLE_prefixpt`).

## Source correspondence

- `main.tex` (`arXiv:2601.03841`, Section 3):
  - `\label{remark:threevaluedsemantics}` (lines 316–322):
    `remark_threevaluedsemantics_counterexample_int`,
    `remark_threevaluedsemantics_counterexample_rat`
  - `\label{prop:threevaliffprefixpt}` (lines 406–408):
    `prop_threevaliffprefixpt_not_le_p_mp`, `prop_threevaliffprefixpt_not_le_p_mpr`
-/

public section

namespace Papers.arxiv_2601_03841

open PaperLib

section ErrataCounterexamples

private lemma bool_eq_iff_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma remark_counterexample_generic {T : Type*} [LinearOrder T] [AddCommGroup T]
    (t : T) :
    ∃ (I : Order.ConsistentPair (Interpretation propPred0 T Empty))
      (B : List (BodyLit propPred0 T Empty)),
      evalThreeValBody B I t = threeValUndef ∧
      (evalTwoValBody B I.fst t, evalTwoValBody B I.snd t) = (true, false) := by
  let I : Order.ConsistentPair (Interpretation propPred0 T Empty) :=
    Order.ConsistentPair.mk' (fun _ ↦ ∅) (fun _ ↦ {qAtom}) (fun _ _ h ↦ False.elim h)
  have hIfst : ∀ s, I.fst s = ∅ := fun _ ↦ rfl
  have hIsnd : ∀ s, I.snd s = {qAtom} := fun _ ↦ rfl
  let B : List (BodyLit propPred0 T Empty) := [.neg (.rel qAtom)]
  refine ⟨I, B, ?_, ?_⟩
  · apply Order.ConsistentPair.ext <;> apply bool_eq_iff_true_iff
    · rw [evalThreeValBody_fst_eq_true_iff, fst_threeValUndef]
      simp [B, hIsnd]
    · rw [evalThreeValBody_snd_eq_true_iff, snd_threeValUndef]
      refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun _ h ↦ by simp [B] at h, fun m hm ↦ ?_⟩⟩
      simp only [B, List.mem_singleton, BodyLit.neg.injEq] at hm
      subst hm
      rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true, hIfst]
      simp
  · apply Prod.ext
    · dsimp only
      rw [evalTwoValBody_eq_true_iff]
      simp only [B, List.mem_singleton, forall_eq, BodyLit.evalTwoVal_neg, Bool.not_eq_true']
      rw [Bool.eq_false_iff, ne_eq, MetricAtom.evalTwoVal_rel_eq_true, hIfst]
      simp
    · dsimp only
      rw [Bool.eq_false_iff, ne_eq, evalTwoValBody_eq_true_iff]
      simp [B, hIsnd]

/-- Counterexample on the integer timeline $\mathbb{Z}$ showing that three-valued body evaluation
can yield $\mathit{undef}$ while coordinatewise two-valued body evaluation yields
$(\mathit{true}, \mathit{false})$ when a negated atom is undefined. -/
theorem remark_threevaluedsemantics_counterexample_int :
    ∃ (I : Order.ConsistentPair (Interpretation propPred0 ℤ Empty))
      (B : List (BodyLit propPred0 ℤ Empty)) (t : ℤ),
      evalThreeValBody B I t = threeValUndef ∧
      (evalTwoValBody B I.fst t, evalTwoValBody B I.snd t) = (true, false) :=
  let ⟨I, B, h⟩ := remark_counterexample_generic (0 : ℤ)
  ⟨I, B, 0, h⟩

/-- Counterexample on the rational timeline $\mathbb{Q}$ showing that three-valued body evaluation
can yield $\mathit{undef}$ while coordinatewise two-valued body evaluation yields
$(\mathit{true}, \mathit{false})$ when a negated atom is undefined. -/
theorem remark_threevaluedsemantics_counterexample_rat :
    ∃ (I : Order.ConsistentPair (Interpretation propPred0 ℚ Empty))
      (B : List (BodyLit propPred0 ℚ Empty)) (t : ℚ),
      evalThreeValBody B I t = threeValUndef ∧
      (evalTwoValBody B I.fst t, evalTwoValBody B I.snd t) = (true, false) :=
  let ⟨I, B, h⟩ := remark_counterexample_generic (0 : ℚ)
  ⟨I, B, 0, h⟩

/-- Counterexample showing that a three-valued model of `D` and `P` need not be a precision-order
pre-fixpoint `threeValImmed D P I ≤ I` ($\le_p$). -/
theorem prop_threevaliffprefixpt_not_le_p_mp :
    ∃ (I : Order.ConsistentPair (Interpretation propPred0 ℤ Empty))
      (D : Dataset propPred0 ℤ Empty)
      (P : Program propPred0 ℤ Empty Empty),
      IsThreeValModel I D P ∧ ¬ (threeValImmed D P I ≤ I) := by
  let D : Dataset propPred0 ℤ Empty := ∅
  let P : Program propPred0 ℤ Empty Empty :=
    ⟨∅, fun _ h ↦ False.elim (by simp at h)⟩
  let I : Order.ConsistentPair (Interpretation propPred0 ℤ Empty) :=
    Order.ConsistentPair.exact (fun _ ↦ {pAtom})
  refine ⟨I, D, P, ?_, fun hle ↦ ?_⟩
  · rw [isThreeValModel_iff, isThreeValProgramModel_iff, isDatasetModel_iff]
    refine ⟨fun g hg ↦ ?_, fun _ hf ↦ False.elim (by simp [D] at hf)⟩
    rw [Program.mem_ground_iff] at hg
    rcases hg with ⟨r, hr, _⟩
    exact False.elim (by simp [P] at hr)
  · have h2 : pAtom ∈ (threeValImmed D P I).snd (0 : ℤ) :=
      (Order.ConsistentPair.le_iff.mp hle).2 (0 : ℤ) (Set.mem_singleton pAtom)
    rw [snd_threeValImmed, mem_threeValImmed₂_iff] at h2
    rcases h2 with ⟨_, hf, _⟩ | ⟨_, hg, _⟩
    · simp [D] at hf
    · rw [Program.mem_ground_iff] at hg
      rcases hg with ⟨r, hr, _⟩
      simp [P] at hr

/-- Counterexample showing that a precision-order pre-fixpoint `threeValImmed D P I ≤ I` ($\le_p$)
need not be a three-valued model of `D` and `P`. -/
theorem prop_threevaliffprefixpt_not_le_p_mpr :
    ∃ (I : Order.ConsistentPair (Interpretation propPred0 ℤ Empty))
      (D : Dataset propPred0 ℤ Empty)
      (P : Program propPred0 ℤ Empty Empty),
      threeValImmed D P I ≤ I ∧ ¬ IsThreeValModel I D P := by
  classical
  let r₁₀ : Rule propPred0 ℤ Empty := ⟨.rel qAtom, [.rel qAtom], []⟩
  let r₂₀ : Rule propPred0 ℤ Empty := ⟨.rel pAtom, [.rel qAtom], []⟩
  let r₁ : Rule propPred0 ℤ (Empty ⊕ Empty) := r₁₀.map Sum.inl
  let r₂ : Rule propPred0 ℤ (Empty ⊕ Empty) := r₂₀.map Sum.inl
  have hsafe : ∀ r ∈ ({r₁, r₂} : Finset (Rule propPred0 ℤ (Empty ⊕ Empty))), r.IsSafe :=
    fun _ _ ↦ (Rule.isSafe_iff _).mpr fun v _ ↦ v.elim
  let D : Dataset propPred0 ℤ Empty := ∅
  let P : Program propPred0 ℤ Empty Empty := ⟨{r₁, r₂}, hsafe⟩
  let I : Order.ConsistentPair (Interpretation propPred0 ℤ Empty) :=
    Order.ConsistentPair.mk' (fun _ ↦ ∅) (fun _ ↦ {qAtom}) (fun _ _ h ↦ False.elim h)
  have hIfst : ∀ s, I.fst s = ∅ := fun _ ↦ rfl
  have hIsnd : ∀ s, I.snd s = {qAtom} := fun _ ↦ rfl
  have hg₁ : r₁₀ ∈ P.ground :=
    (Program.mem_ground_iff P r₁₀).mpr
      ⟨r₁, Finset.mem_insert_self _ _, Rule.isGroundingOf_map_inl r₁₀⟩
  have hg₂ : r₂₀ ∈ P.ground :=
    (Program.mem_ground_iff P r₂₀).mpr
      ⟨r₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Rule.isGroundingOf_map_inl r₂₀⟩
  refine ⟨I, D, P, ?_, fun hmod ↦ ?_⟩
  · rw [Order.ConsistentPair.le_iff, fst_threeValImmed, snd_threeValImmed]
    refine ⟨fun t a ha ↦ ?_, fun t a ha ↦ ?_⟩
    · rw [mem_threeValImmed₁_iff] at ha
      rcases ha with ⟨_, hf, _⟩ | ⟨g, hg, t', hB, _⟩
      · simp [D] at hf
      · rw [evalThreeValBody_rule_eq_true_iff] at hB
        rw [Program.mem_ground_iff] at hg
        rcases hg with ⟨r, hr, hgr⟩
        have hpos_mem : MetricAtom.rel qAtom ∈ g.posBody := by
          have hinj : Function.Injective (@some Empty) := @Option.some_injective Empty
          rcases Finset.mem_insert.mp hr with rfl | hr2
          · rw [Rule.isGroundingOf_iff] at hgr
            rcases hgr with ⟨σ, _, hmap⟩
            have hσ : (Sum.elim some σ ∘ Sum.inl : Empty → Option Empty) = some :=
              funext fun _ ↦ rfl
            dsimp only [r₁] at hmap
            rw [Rule.map_comp, hσ] at hmap
            obtain rfl := Rule.map_injective hinj hmap.symm
            simp [r₁₀]
          · rw [Finset.mem_singleton] at hr2
            subst hr2
            rw [Rule.isGroundingOf_iff] at hgr
            rcases hgr with ⟨σ, _, hmap⟩
            have hσ : (Sum.elim some σ ∘ Sum.inl : Empty → Option Empty) = some :=
              funext fun _ ↦ rfl
            dsimp only [r₂] at hmap
            rw [Rule.map_comp, hσ] at hmap
            obtain rfl := Rule.map_injective hinj hmap.symm
            simp [r₂₀]
        have hq := hB.1 (.rel qAtom) hpos_mem
        simp [hIfst] at hq
    · have haq : a = qAtom := by simpa [hIsnd] using ha
      subst haq
      rw [mem_threeValImmed₂_iff]
      refine Or.inr ⟨r₁₀, hg₁, t, ?_, ?_⟩
      · rw [evalThreeValBody_rule_ne_false_iff]
        refine ⟨fun m hm ↦ ?_, fun m hm ↦ by simp [r₁₀] at hm⟩
        simp only [r₁₀, List.mem_singleton] at hm
        subst hm
        simp [hIsnd]
      · simp [r₁₀]
  · rw [isThreeValModel_iff, isThreeValProgramModel_iff] at hmod
    have htr := hmod.1 _ hg₂ (0 : ℤ)
    rw [Order.ConsistentPair.trLE_iff] at htr
    have hne : evalThreeValBody r₂₀.bodyLits I 0 ≠ threeValFalse := by
      rw [evalThreeValBody_rule_ne_false_iff]
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ by simp [r₂₀] at hm⟩
      simp only [r₂₀, List.mem_singleton] at hm
      subst hm
      simp [hIsnd]
    have h2 : (evalThreeValBody r₂₀.bodyLits I 0).snd = true := by
      rcases eq_threeVal_cases (evalThreeValBody r₂₀.bodyLits I 0) with h | h | h
      · exact absurd h hne
      · rw [h]; rfl
      · rw [h]; rfl
    have hp : (r₂₀.head.toMetricAtom.evalThreeVal I 0).snd = true :=
      top_le_iff.mp (h2.symm.trans_le htr.2)
    rw [MetricAtom.snd_evalThreeVal] at hp
    change (MetricAtom.rel pAtom).evalTwoVal I.snd 0 = true at hp
    rw [MetricAtom.evalTwoVal_rel_eq_true, hIsnd, Set.mem_singleton_iff] at hp
    exact pAtom_ne_qAtom hp

end ErrataCounterexamples

end Papers.arxiv_2601_03841
