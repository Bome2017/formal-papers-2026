module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20801.Compiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of Knowledge Compilation to Ordered BDDs

Proves structural invariants (`CompileStateInv`, `CompileStateExt`) and compilation soundness
(`compileImp_sound`, `compile_sound`, `compile_isOrderedBDD`) showing that for any `Imp g α`
program, the real weighted model count over compiled worlds recovers the denotational mass
`massOfImp` under every Knightian valuation `v`.

## Main declarations

- `Papers.arxiv_2607_20801.applyTagPrefix`: optional hierarchical prefix application.
- `Papers.arxiv_2607_20801.CompileStateInv`: well-formedness and disjointness invariant on
  `CompileState`.
- `Papers.arxiv_2607_20801.CompileStateExt`: monotone state-extension relation.
- `Papers.arxiv_2607_20801.wmc_andBDD_disjoint_ranges`: WMC multiplicativity for BDDs over
  disjoint variable ranges.
- `Papers.arxiv_2607_20801.compileImp_sound`, `Papers.arxiv_2607_20801.compile_sound`:
  soundness of compilation equating `worldsWeight` to `massOfImp`.
- `Papers.arxiv_2607_20801.compile_isOrderedBDD`: orderedness of all compiled BDD guards.

## Source correspondence

- `pearl.tex` §4, §4.1 (`Compilation rules`, `bddAnd`), and §4.2
  (`\label{sec:wmc}`, equivalence between WMC over compiled worlds and denotational mass).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

/-- Apply an optional hierarchical tag prefix to a Knightian name. -/
def applyTagPrefix (tagPrefix : Option KnightName) (n : KnightName) : KnightName :=
  match tagPrefix with
  | none => n
  | some t => tagName t n

theorem applyTagPrefix_def (tagPrefix : Option KnightName) (n : KnightName) :
    applyTagPrefix tagPrefix n =
      match tagPrefix with
      | none => n
      | some t => tagName t n := by rfl

@[simp]
theorem applyTagPrefix_none (n : KnightName) : applyTagPrefix none n = n := by rfl

theorem applyTagPrefix_tagName (tagPrefix : Option KnightName) (t n : KnightName) :
    applyTagPrefix (match tagPrefix with | none => some t | some p => some (tagName p t)) n =
      applyTagPrefix tagPrefix (tagName t n) := by
  cases tagPrefix with
  | none => rfl
  | some p =>
    simp only [applyTagPrefix]
    exact tagName_tagName p t n

/-- Structural validity invariant of a `CompileState`: valid BDD manager, bounded labels in
`probWeights` and `knightVars`, disjoint variable labels, and functional `knightVars`. -/
structure CompileStateInv (st : CompileState) : Prop where
  validMgr : IsValidMgr st.mgr
  probLt : ∀ p ∈ st.probWeights, p.1 < st.nextVar
  probNodup : (st.probWeights.map Prod.fst).Nodup
  knightLt : ∀ p ∈ st.knightVars, p.2 < st.nextVar
  knightNamesNodup : (st.knightVars.map Prod.fst).Nodup
  knightVarsNodup : (st.knightVars.map Prod.snd).Nodup
  disjoint : ∀ p ∈ st.probWeights, ∀ q ∈ st.knightVars, p.1 ≠ q.2

/-- Extension relation `st1 ⊑ st2`: variable assignments and lookups are preserved. -/
structure CompileStateExt (st1 st2 : CompileState) : Prop where
  nextVar_le : st1.nextVar ≤ st2.nextVar
  mgr_le : st1.mgr.length ≤ st2.mgr.length
  validMgr_ext : IsValidMgr st1.mgr → IsValidMgr st2.mgr
  eval_eq : ∀ {b : BDD}, b.allRefsLt st1.mgr.length = true →
    ∀ env, evalBDD st2.mgr b env = evalBDD st1.mgr b env
  ord_eq : ∀ (hm1 : IsValidMgr st1.mgr) (minVar maxVar : ℕ) (b : BDD),
    IsOrderedAbove st1.mgr hm1 minVar maxVar b →
    IsOrderedAbove st2.mgr (validMgr_ext hm1) minVar maxVar b
  prob_find : ∀ u, u < st1.nextVar →
    (st2.probWeights.find? fun p ↦ decide (p.1 = u)) =
    (st1.probWeights.find? fun p ↦ decide (p.1 = u))
  knight_find_name : ∀ n, (∃ v, (n, v) ∈ st1.knightVars) →
    (st2.knightVars.find? fun p ↦ decide (p.1 = n)) =
    (st1.knightVars.find? fun p ↦ decide (p.1 = n))
  knight_find_var : ∀ u, u < st1.nextVar →
    (st2.knightVars.find? fun p ↦ decide (p.2 = u)) =
    (st1.knightVars.find? fun p ↦ decide (p.2 = u))

theorem compileStateExt_refl (st : CompileState) : CompileStateExt st st :=
  ⟨le_refl _, le_refl _, id, fun _ _ ↦ rfl, fun _ _ _ _ h ↦ h, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩

theorem compileStateExt_trans {s1 s2 s3 : CompileState}
    (h12 : CompileStateExt s1 s2) (h23 : CompileStateExt s2 s3) :
    CompileStateExt s1 s3 where
  nextVar_le := le_trans h12.nextVar_le h23.nextVar_le
  mgr_le := le_trans h12.mgr_le h23.mgr_le
  validMgr_ext hm1 := h23.validMgr_ext (h12.validMgr_ext hm1)
  eval_eq hb env := by
    rw [h23.eval_eq (BDD.allRefsLt_mono h12.mgr_le hb), h12.eval_eq hb]
  ord_eq hm1 minVar maxVar b hord :=
    h23.ord_eq (h12.validMgr_ext hm1) minVar maxVar b (h12.ord_eq hm1 minVar maxVar b hord)
  prob_find u hu := by
    rw [h23.prob_find u (lt_of_lt_of_le hu h12.nextVar_le), h12.prob_find u hu]
  knight_find_name n hn := by
    have hn2 : ∃ v, (n, v) ∈ s2.knightVars := by
      rcases hn with ⟨v, hv⟩
      have hfind : s1.knightVars.find? (fun p ↦ decide (p.1 = n)) ≠ none := by
        intro hnone
        have h := List.find?_eq_none.mp hnone (n, v) hv
        simp at h
      rcases Option.ne_none_iff_exists'.mp hfind with ⟨q, hq⟩
      have hq2 : s2.knightVars.find? (fun p ↦ decide (p.1 = n)) = some q :=
        (h12.knight_find_name n ⟨v, hv⟩).trans hq
      have hmem2 := List.mem_of_find?_eq_some hq2
      have hsat : decide (q.1 = n) = true :=
        List.find?_some (p := fun r : KnightName × VarLabel ↦ decide (r.1 = n)) hq2
      have heq1 : q.1 = n := of_decide_eq_true hsat
      exact ⟨q.2, heq1 ▸ hmem2⟩
    rw [h23.knight_find_name n hn2, h12.knight_find_name n hn]
  knight_find_var u hu := by
    rw [h23.knight_find_var u (lt_of_lt_of_le hu h12.nextVar_le), h12.knight_find_var u hu]

theorem inducedRealWeights_congr_of_ext {s1 s2 : CompileState} (h : CompileStateExt s1 s2)
    (v : KnightValuation) {u : VarLabel} (hu : u < s1.nextVar) :
    inducedRealWeights s2 v u = inducedRealWeights s1 v u := by
  rw [inducedRealWeights_def, inducedRealWeights_def, h.prob_find u hu, h.knight_find_var u hu]

private lemma initCompileState_inv : CompileStateInv initCompileState where
  validMgr := by rw [initCompileState_mgr]; exact isValidMgr_nil
  probLt p hp := by simp [initCompileState_probWeights] at hp
  probNodup := by simp [initCompileState_probWeights]
  knightLt p hp := by simp [initCompileState_knightVars] at hp
  knightNamesNodup := by simp [initCompileState_knightVars]
  knightVarsNodup := by simp [initCompileState_knightVars]
  disjoint p hp := by simp [initCompileState_probWeights] at hp

private lemma mkVar_isOrderedAbove_other {mgr : BDDManager} (hm1 : IsValidMgr mgr) (v : VarLabel)
    {minVar maxVar : ℕ} {b : BDD} (hb : IsOrderedAbove mgr hm1 minVar maxVar b) :
    IsOrderedAbove (mkVar mgr v).2 (mkVar_isValidMgr hm1 v) minVar maxVar b := by
  have hb' : IsOrderedAbove (mkNode mgr v .bddFalse .bddTrue).2
      (mkNode_isValidMgr hm1 v rfl rfl) minVar maxVar b :=
    mkNode_isOrderedAbove_other v rfl rfl hb
  simpa only [← mkVar_def] using hb'

private lemma flipVar_inv {st : CompileState} (hinv : CompileStateInv st) (bias : ℝ) :
    CompileStateInv (flipVar st bias).2 ∧
      CompileStateExt st (flipVar st bias).2 ∧
      (flipVar st bias).1.allRefsLt (flipVar st bias).2.mgr.length = true ∧
      IsOrderedBDD (flipVar st bias).2.mgr
        (flipVar_mgr st bias ▸ mkVar_isValidMgr hinv.validMgr st.nextVar)
        (flipVar st bias).2.nextVar (flipVar st bias).1 := by
  have hm := mkVar_isValidMgr hinv.validMgr st.nextVar
  have href := mkVar_allRefsLt st.mgr st.nextVar
  have hord : IsOrderedAbove (mkVar st.mgr st.nextVar).2 hm 0 (st.nextVar + 1)
      (mkVar st.mgr st.nextVar).1 :=
    mkVar_isOrderedAbove (hmgr := hinv.validMgr) (Nat.zero_le _) (Nat.lt_succ_self _)
  have hlen : st.mgr.length ≤ (mkVar st.mgr st.nextVar).2.length := by
    rw [mkVar_def]; exact mkNode_length_ge st.mgr st.nextVar _ _
  have heval_other : ∀ {b : BDD}, b.allRefsLt st.mgr.length = true →
      ∀ env, evalBDD (mkVar st.mgr st.nextVar).2 b env = evalBDD st.mgr b env := by
    intro b hb env
    rw [mkVar_def]
    exact evalBDD_mkNode_other st.mgr st.nextVar _ _ hb env
  have hinv' : CompileStateInv (flipVar st bias).2 := by
    rw [flipVar_def]
    refine ⟨hm, ?_, ?_, ?_, hinv.knightNamesNodup, hinv.knightVarsNodup, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hinv.probLt p hp)
    · simp only [List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨p, hp, hpeq⟩ ↦ absurd hpeq (ne_of_lt (hinv.probLt p hp)), hinv.probNodup⟩
    · intro p hp
      exact Nat.lt_succ_of_lt (hinv.knightLt p hp)
    · intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ne_of_gt (hinv.knightLt q hq)
      · exact hinv.disjoint p hp q hq
  have hext : CompileStateExt st (flipVar st bias).2 := by
    rw [flipVar_def]
    refine ⟨Nat.le_succ _, hlen, (fun hm1 ↦ mkVar_isValidMgr hm1 st.nextVar), heval_other,
      (fun hm1 _ _ _ hb ↦ mkVar_isOrderedAbove_other hm1 st.nextVar hb),
      ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    intro u hu
    rw [List.find?_cons_of_neg]
    simp [ne_of_gt hu]
  have href' : (flipVar st bias).1.allRefsLt (flipVar st bias).2.mgr.length = true := by
    simpa only [flipVar_fst, flipVar_mgr] using href
  have hord' : IsOrderedBDD (flipVar st bias).2.mgr
      (flipVar_mgr st bias ▸ mkVar_isValidMgr hinv.validMgr st.nextVar)
      (flipVar st bias).2.nextVar (flipVar st bias).1 := by
    have h1 : IsOrderedAbove (mkVar st.mgr st.nextVar).2 hm 0 (st.nextVar + 1)
        (mkVar st.mgr st.nextVar).1 := hord
    simp only [isOrderedBDD_iff, flipVar_mgr, flipVar_fst, flipVar_nextVar]
    exact h1
  exact ⟨hinv', hext, href', hord'⟩

private lemma knightVar_inv {st : CompileState} (hinv : CompileStateInv st) (n : KnightName) :
    CompileStateInv (knightVar st n).2 ∧
      CompileStateExt st (knightVar st n).2 ∧
      (knightVar st n).1.allRefsLt (knightVar st n).2.mgr.length = true ∧
      (∃ v_id, (n, v_id) ∈ (knightVar st n).2.knightVars ∧
        (knightVar st n).1 = (mkVar st.mgr v_id).1 ∧
        (knightVar st n).2.mgr = (mkVar st.mgr v_id).2 ∧
        v_id < (knightVar st n).2.nextVar) := by
  rw [knightVar_def]
  cases hfind : st.knightVars.find? fun p ↦ decide (p.1 = n) with
  | some p =>
    have hp_mem : p ∈ st.knightVars := List.mem_of_find?_eq_some hfind
    have hsat : decide (p.1 = n) = true :=
      List.find?_some (p := fun r : KnightName × VarLabel ↦ decide (r.1 = n)) hfind
    have hp_name : p.1 = n := of_decide_eq_true hsat
    have hp_lt : p.2 < st.nextVar := hinv.knightLt p hp_mem
    have hm := mkVar_isValidMgr hinv.validMgr p.2
    have hlen : st.mgr.length ≤ (mkVar st.mgr p.2).2.length := by
      rw [mkVar_def]; exact mkNode_length_ge st.mgr p.2 _ _
    refine ⟨⟨hm, hinv.probLt, hinv.probNodup, hinv.knightLt, hinv.knightNamesNodup,
      hinv.knightVarsNodup, hinv.disjoint⟩,
      ⟨le_refl _, hlen, (fun hm1 ↦ mkVar_isValidMgr hm1 p.2),
       fun hb env ↦ by dsimp only; rw [mkVar_def]; exact evalBDD_mkNode_other _ _ _ _ hb env,
       fun hm1 _ _ _ hb ↦ mkVar_isOrderedAbove_other hm1 p.2 hb,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      mkVar_allRefsLt st.mgr p.2,
      ⟨p.2, hp_name ▸ hp_mem, rfl, rfl, hp_lt⟩⟩
  | none =>
    have hnotmem : ∀ v, (n, v) ∉ st.knightVars := by
      intro v hv
      have h := List.find?_eq_none.mp hfind (n, v) hv
      simp at h
    have hm := mkVar_isValidMgr hinv.validMgr st.nextVar
    have hlen : st.mgr.length ≤ (mkVar st.mgr st.nextVar).2.length := by
      rw [mkVar_def]; exact mkNode_length_ge st.mgr st.nextVar _ _
    have hinv' : CompileStateInv
        ⟨(mkVar st.mgr st.nextVar).2, st.nextVar + 1, st.probWeights,
          (n, st.nextVar) :: st.knightVars⟩ := by
      refine ⟨hm, fun p hp ↦ Nat.lt_succ_of_lt (hinv.probLt p hp), hinv.probNodup, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hinv.knightLt p hp)
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        exact ⟨fun ⟨q, hq, hqeq⟩ ↦ hnotmem q.2 (hqeq ▸ hq), hinv.knightNamesNodup⟩
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        exact ⟨fun ⟨q, hq, hqeq⟩ ↦ absurd hqeq (ne_of_lt (hinv.knightLt q hq)),
          hinv.knightVarsNodup⟩
      · intro p hp q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ne_of_lt (hinv.probLt p hp)
        · exact hinv.disjoint p hp q hq
    have hext : CompileStateExt st
        ⟨(mkVar st.mgr st.nextVar).2, st.nextVar + 1, st.probWeights,
          (n, st.nextVar) :: st.knightVars⟩ := by
      refine ⟨Nat.le_succ _, hlen, (fun hm1 ↦ mkVar_isValidMgr hm1 st.nextVar),
        fun hb env ↦ by dsimp only; rw [mkVar_def]; exact evalBDD_mkNode_other _ _ _ _ hb env,
        fun hm1 _ _ _ hb ↦ mkVar_isOrderedAbove_other hm1 st.nextVar hb,
        fun _ _ ↦ rfl, ?_, ?_⟩
      · intro m ⟨v, hv⟩
        have hmne : n ≠ m := fun heq ↦ hnotmem v (heq ▸ hv)
        rw [List.find?_cons_of_neg]
        simp [hmne]
      · intro u hu
        rw [List.find?_cons_of_neg]
        simp [ne_of_gt hu]
    exact ⟨hinv', hext, mkVar_allRefsLt st.mgr st.nextVar,
      ⟨st.nextVar, List.mem_cons_self, rfl, rfl, Nat.lt_succ_self _⟩⟩

private lemma find?_list_fst_of_mem {α β : Type} [DecidableEq α]
    {xs : List (α × β)} (hnodup : (xs.map Prod.fst).Nodup)
    {p : α × β} (hp : p ∈ xs) :
    (xs.find? fun q ↦ decide (q.1 = p.1)) = some p := by
  induction xs with
  | nil => simp at hp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp hp with rfl | hptl
    · simp
    · have hne : hd.1 ≠ p.1 := fun heq ↦ hnodup.1 ⟨p, hptl, heq.symm⟩
      rw [List.find?_cons_of_neg]
      · exact ih hnodup.2 hptl
      · simp [hne]

private lemma find?_list_snd_of_mem {α β : Type} [DecidableEq β]
    {xs : List (α × β)} (hnodup : (xs.map Prod.snd).Nodup)
    {p : α × β} (hp : p ∈ xs) :
    (xs.find? fun q ↦ decide (q.2 = p.2)) = some p := by
  induction xs with
  | nil => simp at hp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp hp with rfl | hptl
    · simp
    · have hne : hd.2 ≠ p.2 := fun heq ↦ hnodup.1 ⟨p, hptl, heq.symm⟩
      rw [List.find?_cons_of_neg]
      · exact ih hnodup.2 hptl
      · simp [hne]

private lemma find?_probWeights_of_mem {st : CompileState} (hinv : CompileStateInv st)
    {p : VarLabel × ℝ} (hp : p ∈ st.probWeights) :
    (st.probWeights.find? fun q ↦ decide (q.1 = p.1)) = some p :=
  find?_list_fst_of_mem hinv.probNodup hp

private lemma find?_knightVars_of_mem {st : CompileState} (hinv : CompileStateInv st)
    {p : KnightName × VarLabel} (hp : p ∈ st.knightVars) :
    (st.knightVars.find? fun q ↦ decide (q.2 = p.2)) = some p :=
  find?_list_snd_of_mem hinv.knightVarsNodup hp

private lemma wmc_mkVar_eq {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    {n v_id : ℕ} (hv : v_id < n) (w : SemiringWeights ℝ)
    (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1) :
    wmc w (mkVar mgr v_id).2 (mkVar mgr v_id).1 = (w v_id).2 := by
  have hm := mkVar_isValidMgr hmgr v_id
  have hord : IsOrderedAbove (mkVar mgr v_id).2 hm 0 n (mkVar mgr v_id).1 :=
    mkVar_isOrderedAbove (hmgr := hmgr) (Nat.zero_le _) hv
  rw [wmc_eq_sum_assignments w (hmgr := hm) hw1 hord]
  have hcond : ∀ α : Fin n → Bool,
      evalBDD (mkVar mgr v_id).2 (mkVar mgr v_id).1 (extendAssign α) = α ⟨v_id, hv⟩ := by
    intro α
    rw [evalBDD_mkVar hmgr v_id, extendAssign_of_lt _ hv]
  simp_rw [hcond]
  let k : Fin n := ⟨v_id, hv⟩
  let wmod : SemiringWeights ℝ := fun u ↦ if u = v_id then (0, (w u).2) else w u
  have hmod : (∑ α : Fin n → Bool, if α k then assignmentWeight w n α else 0) =
      ∑ α : Fin n → Bool, assignmentWeight wmod n α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    cases hαk : α k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      rw [assignmentWeight_def]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [hαk, wmod, k]
    · simp only [↓reduceIte]
      rw [assignmentWeight_def, assignmentWeight_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [hαk, wmod, k]
      · have hne : i.val ≠ v_id := fun h ↦ hik (Fin.ext h)
        simp [wmod, hne]
  rw [hmod, sum_assignmentWeight_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest : (∏ i ∈ Finset.univ.erase k, ((wmod i.val).1 + (wmod i.val).2)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i.val ≠ v_id := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [wmod, hne, hw1 i.val i.isLt]
  simp [wmod, k, hrest]

private lemma wmc_mkVar_bddNot_eq {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    {n v_id : ℕ} (hv : v_id < n) (w : SemiringWeights ℝ)
    (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1) :
    wmc w (mkVar mgr v_id).2 (bddNot (mkVar mgr v_id).1) = (w v_id).1 := by
  have hm := mkVar_isValidMgr hmgr v_id
  have hord : IsOrderedAbove (mkVar mgr v_id).2 hm 0 n (mkVar mgr v_id).1 :=
    mkVar_isOrderedAbove (hmgr := hmgr) (Nat.zero_le _) hv
  have htot : wmc w (mkVar mgr v_id).2 (mkVar mgr v_id).1 +
      wmc w (mkVar mgr v_id).2 (bddNot (mkVar mgr v_id).1) = 1 := by
    rw [wmc_eq_sum_assignments w (hmgr := hm) hw1 hord,
      wmc_eq_sum_assignments w (hmgr := hm) hw1 (isOrderedAbove_bddNot hord),
      ← Finset.sum_add_distrib]
    have hpt : ∀ α : Fin n → Bool,
        (if evalBDD (mkVar mgr v_id).2 (mkVar mgr v_id).1 (extendAssign α)
         then assignmentWeight w n α else 0) +
        (if evalBDD (mkVar mgr v_id).2 (bddNot (mkVar mgr v_id).1) (extendAssign α)
         then assignmentWeight w n α else 0) = assignmentWeight w n α := by
      intro α
      rw [evalBDD_bddNot]
      cases evalBDD (mkVar mgr v_id).2 (mkVar mgr v_id).1 (extendAssign α) <;> simp
    simp_rw [hpt, sum_assignmentWeight_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦ hw1 i.val i.isLt
  have hpos := wmc_mkVar_eq hmgr hv w hw1
  have hsum1 := hw1 v_id hv
  linarith

private lemma wmc_eq_of_ext {s1 s2 : CompileState} (hinv1 : CompileStateInv s1)
    (hext : CompileStateExt s1 s2) (hinv2 : CompileStateInv s2)
    {b : BDD} (hb : b.allRefsLt s1.mgr.length = true)
    (hord : IsOrderedBDD s1.mgr hinv1.validMgr s1.nextVar b) (v : KnightValuation) :
    wmc (inducedRealWeights s2 v) s2.mgr b =
      wmc (inducedRealWeights s1 v) s1.mgr b := by
  have hord' := isOrderedAbove_of_isOrderedBDD hord
  have hord2 : IsOrderedAbove s2.mgr hinv2.validMgr 0 s2.nextVar b :=
    isOrderedAbove_mono (le_refl _) hext.nextVar_le
      (hext.ord_eq hinv1.validMgr 0 s1.nextVar b hord')
  have hord1_ext : IsOrderedAbove s1.mgr hinv1.validMgr 0 s2.nextVar b :=
    isOrderedAbove_mono (le_refl _) hext.nextVar_le hord'
  have hcongr1 : wmc (inducedRealWeights s1 v) s1.mgr b =
      wmc (inducedRealWeights s2 v) s1.mgr b :=
    wmc_congr_of_isOrderedAbove (inducedRealWeights s1 v) (inducedRealWeights s2 v) hord'
      fun u _ hu ↦ (inducedRealWeights_congr_of_ext hext v hu).symm
  rw [hcongr1]
  rw [wmc_eq_sum_assignments (inducedRealWeights s2 v) (hmgr := hinv2.validMgr)
      (fun i _ ↦ inducedRealWeights_sum_one _ v i) hord2,
    wmc_eq_sum_assignments (inducedRealWeights s2 v) (hmgr := hinv1.validMgr)
      (fun i _ ↦ inducedRealWeights_sum_one _ v i) hord1_ext]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hext.eval_eq hb]

private lemma assignment_product_split {k m : ℕ} (hkm : k ≤ m)
    (w : SemiringWeights ℝ) (hw1 : ∀ i < m, (w i).1 + (w i).2 = 1)
    (P Q : (Fin m → Bool) → Bool)
    (hP : ∀ α₁ α₂ : Fin m → Bool, (∀ i : Fin m, i.val < k → α₁ i = α₂ i) → P α₁ = P α₂)
    (hQ : ∀ α₁ α₂ : Fin m → Bool, (∀ i : Fin m, k ≤ i.val → α₁ i = α₂ i) → Q α₁ = Q α₂) :
    (∑ α : Fin m → Bool, if (P α && Q α) then assignmentWeight w m α else 0) =
      (∑ α : Fin m → Bool, if P α then assignmentWeight w m α else 0) *
      (∑ α : Fin m → Bool, if Q α then assignmentWeight w m α else 0) := by
  let splitF : (Fin m → Bool) ≃ (Fin k → Bool) × (Fin (m - k) → Bool) :=
    { toFun := fun α ↦
        (fun i ↦ α ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩,
         fun j ↦ α ⟨k + j.val, by omega⟩)
      invFun := fun (α1, α2) i ↦
        if hi : i.val < k then α1 ⟨i.val, hi⟩ else α2 ⟨i.val - k, by omega⟩
      left_inv := fun α ↦ by
        funext i
        by_cases hi : i.val < k
        · simp [hi]
        · have hik : k + (i.val - k) = i.val := by omega
          simp [hi, hik]
      right_inv := fun (α1, α2) ↦ by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (k + i.val < k) := by omega
          simp [hnot] }
  let P' : (Fin k → Bool) → Bool := fun α1 ↦ P (splitF.symm (α1, fun _ ↦ false))
  let Q' : (Fin (m - k) → Bool) → Bool := fun α2 ↦ Q (splitF.symm (fun _ ↦ false, α2))
  have hP_eq : ∀ α : Fin m → Bool, P α = P' (splitF α).1 := by
    intro α
    refine hP α _ fun i hi ↦ ?_
    simp [splitF, hi]
  have hQ_eq : ∀ α : Fin m → Bool, Q α = Q' (splitF α).2 := by
    intro α
    refine hQ α _ fun i hi ↦ ?_
    have hnot : ¬ i.val < k := by omega
    have hik : k + (i.val - k) = i.val := by omega
    simp [splitF, hnot, hik]
  let wL : Fin k → Bool → ℝ := fun i b ↦ if b then (w i.val).2 else (w i.val).1
  let wR : Fin (m - k) → Bool → ℝ :=
    fun j b ↦ if b then (w (k + j.val)).2 else (w (k + j.val)).1
  let wProd1 (α1 : Fin k → Bool) : ℝ := ∏ i : Fin k, wL i (α1 i)
  let wProd2 (α2 : Fin (m - k) → Bool) : ℝ := ∏ j : Fin (m - k), wR j (α2 j)
  have hw_split : ∀ α : Fin m → Bool,
      assignmentWeight w m α = wProd1 (splitF α).1 * wProd2 (splitF α).2 := by
    intro α
    rw [assignmentWeight_def]
    let eFin : Fin k ⊕ Fin (m - k) ≃ Fin m :=
      { toFun := Sum.elim (fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩)
          (fun j ↦ ⟨k + j.val, by omega⟩)
        invFun := fun i ↦ if hi : i.val < k then Sum.inl ⟨i.val, hi⟩
          else Sum.inr ⟨i.val - k, by omega⟩
        left_inv := fun x ↦ by
          cases x with
          | inl i => simp [i.isLt]
          | inr j =>
            have hnot : ¬ k + j.val < k := by omega
            simp [hnot]
        right_inv := fun i ↦ by
          by_cases hi : i.val < k
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Sum.elim_inr]
            ext
            dsimp
            omega }
    rw [← Equiv.prod_comp eFin (fun i : Fin m ↦ if α i then (w i.val).2 else (w i.val).1)]
    rw [Fintype.prod_sum_type]
    rfl
  have hsumL : (∑ α1 : Fin k → Bool, wProd1 α1) = 1 := by
    have heq : (∑ α1 : Fin k → Bool, wProd1 α1) =
        ∑ α1 : Fin k → Bool, assignmentWeight w k α1 := by
      refine Finset.sum_congr rfl fun α1 _ ↦ ?_
      rw [assignmentWeight_def]
    rw [heq, sum_assignmentWeight_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦ hw1 i.val (lt_of_lt_of_le i.isLt hkm)
  have hsumR : (∑ α2 : Fin (m - k) → Bool, wProd2 α2) = 1 := by
    have heq : (∑ α2 : Fin (m - k) → Bool, wProd2 α2) =
        ∑ α2 : Fin (m - k) → Bool, assignmentWeight (fun j ↦ w (k + j)) (m - k) α2 := by
      refine Finset.sum_congr rfl fun α2 _ ↦ ?_
      rw [assignmentWeight_def]
    rw [heq, sum_assignmentWeight_eq_prod]
    exact Finset.prod_eq_one fun j _ ↦ hw1 (k + j.val) (by omega)
  have h_rewrite : ∀ F : (Fin k → Bool) → (Fin (m - k) → Bool) → ℝ,
      (∑ α : Fin m → Bool, F (splitF α).1 (splitF α).2) =
        ∑ α1 : Fin k → Bool, ∑ α2 : Fin (m - k) → Bool, F α1 α2 := by
    intro F
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv splitF (fun α ↦ F (splitF α).1 (splitF α).2)
      (fun p ↦ F p.1 p.2) fun _ ↦ rfl
  have hLHS : (∑ α : Fin m → Bool, if (P α && Q α) then assignmentWeight w m α else 0) =
      (∑ α1 : Fin k → Bool, if P' α1 then wProd1 α1 else 0) *
      (∑ α2 : Fin (m - k) → Bool, if Q' α2 then wProd2 α2 else 0) := by
    have h1 : ∀ α : Fin m → Bool,
        (if (P α && Q α) then assignmentWeight w m α else 0) =
        (if P' (splitF α).1 then wProd1 (splitF α).1 else 0) *
        (if Q' (splitF α).2 then wProd2 (splitF α).2 else 0) := by
      intro α
      rw [hP_eq α, hQ_eq α, hw_split α]
      cases P' (splitF α).1 <;> cases Q' (splitF α).2 <;> simp
    simp_rw [h1]
    rw [h_rewrite (fun α1 α2 ↦ (if P' α1 then wProd1 α1 else 0) *
      (if Q' α2 then wProd2 α2 else 0))]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hPsum : (∑ α : Fin m → Bool, if P α then assignmentWeight w m α else 0) =
      (∑ α1 : Fin k → Bool, if P' α1 then wProd1 α1 else 0) := by
    have h1 : ∀ α : Fin m → Bool,
        (if P α then assignmentWeight w m α else 0) =
        (if P' (splitF α).1 then wProd1 (splitF α).1 else 0) * wProd2 (splitF α).2 := by
      intro α
      rw [hP_eq α, hw_split α]
      cases P' (splitF α).1 <;> simp
    simp_rw [h1]
    rw [h_rewrite (fun α1 α2 ↦ (if P' α1 then wProd1 α1 else 0) * wProd2 α2)]
    simp_rw [← Finset.mul_sum, hsumR, mul_one]
  have hQsum : (∑ α : Fin m → Bool, if Q α then assignmentWeight w m α else 0) =
      (∑ α2 : Fin (m - k) → Bool, if Q' α2 then wProd2 α2 else 0) := by
    have h1 : ∀ α : Fin m → Bool,
        (if Q α then assignmentWeight w m α else 0) =
        wProd1 (splitF α).1 * (if Q' (splitF α).2 then wProd2 (splitF α).2 else 0) := by
      intro α
      rw [hQ_eq α, hw_split α]
      cases Q' (splitF α).2 <;> simp
    simp_rw [h1]
    rw [h_rewrite (fun α1 α2 ↦ wProd1 α1 * (if Q' α2 then wProd2 α2 else 0))]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsumL, one_mul]
  rw [hLHS, hPsum, hQsum]

/-- Disjointness of `evalBDD` on two BDDs ordered over `[0, splitVar)` and
`[splitVar, numVars)` yields exact multiplication of their weighted model counts under `andBDD`
(`§4.1`, `§4.2`). -/
theorem wmc_andBDD_disjoint_ranges {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {splitVar numVars : ℕ} (hsplit : splitVar ≤ numVars) {b1 b2 : BDD}
    (hb1 : IsOrderedAbove mgr hmgr 0 splitVar b1)
    (hb2 : IsOrderedAbove mgr hmgr splitVar numVars b2)
    (w : SemiringWeights ℝ) (hw1 : ∀ i < numVars, (w i).1 + (w i).2 = 1) :
    wmc w (andBDD mgr numVars b1 b2).2 (andBDD mgr numVars b1 b2).1 =
      wmc w mgr b1 * wmc w mgr b2 := by
  have hm := andBDD_isValidMgr hmgr numVars b1 b2
  have hord := isOrderedAbove_of_isOrderedBDD (andBDD_isOrderedBDD (hmgr := hmgr) numVars b1 b2)
  have hord1 : IsOrderedAbove mgr hmgr 0 numVars b1 :=
    isOrderedAbove_mono (le_refl _) hsplit hb1
  have hord2 : IsOrderedAbove mgr hmgr 0 numVars b2 :=
    isOrderedAbove_mono (Nat.zero_le _) (le_refl _) hb2
  rw [wmc_eq_sum_assignments w (hmgr := hm) hw1 hord,
      wmc_eq_sum_assignments w (hmgr := hmgr) hw1 hord1,
      wmc_eq_sum_assignments w (hmgr := hmgr) hw1 hord2]
  have h_and : ∀ α : Fin numVars → Bool,
      evalBDD (andBDD mgr numVars b1 b2).2 (andBDD mgr numVars b1 b2).1 (extendAssign α) =
        (evalBDD mgr b1 (extendAssign α) && evalBDD mgr b2 (extendAssign α)) := fun α ↦
    evalBDD_andBDD hmgr numVars b1 b2 (fun u hu ↦ extendAssign_of_le α hu)
  simp_rw [h_and]
  refine assignment_product_split hsplit w hw1
    (fun α ↦ evalBDD mgr b1 (extendAssign α))
    (fun α ↦ evalBDD mgr b2 (extendAssign α)) ?_ ?_
  · intro α1 α2 hagree
    refine evalBDD_congr_of_isOrderedAbove hb1 fun u _ hu ↦ ?_
    have hu_lt : u < numVars := lt_of_lt_of_le hu hsplit
    rw [extendAssign_of_lt α1 hu_lt, extendAssign_of_lt α2 hu_lt]
    exact hagree ⟨u, hu_lt⟩ hu
  · intro α1 α2 hagree
    refine evalBDD_congr_of_isOrderedAbove hb2 fun u hu1 hu2 ↦ ?_
    rw [extendAssign_of_lt α1 hu2, extendAssign_of_lt α2 hu2]
    exact hagree ⟨u, hu2⟩ hu1

private lemma compileStateExt_step_andBDD {st : CompileState} (hinv : CompileStateInv st)
    (g1 g2 : BDD) :
    let pair := andBDD st.mgr st.nextVar g1 g2
    let st' : CompileState := ⟨pair.2, st.nextVar, st.probWeights, st.knightVars⟩
    CompileStateInv st' ∧
      CompileStateExt st st' ∧
      pair.1.allRefsLt st'.mgr.length = true ∧
      IsOrderedBDD st'.mgr (andBDD_isValidMgr hinv.validMgr st.nextVar g1 g2)
        st'.nextVar pair.1 := by
  have hm := andBDD_isValidMgr hinv.validMgr st.nextVar g1 g2
  have href := andBDD_allRefsLt st.mgr st.nextVar g1 g2
  have hord := andBDD_isOrderedBDD (hmgr := hinv.validMgr) st.nextVar g1 g2
  have hlen : st.mgr.length ≤ (andBDD st.mgr st.nextVar g1 g2).2.length :=
    andBDD_length_le st.mgr st.nextVar g1 g2
  have heval : ∀ {b : BDD}, b.allRefsLt st.mgr.length = true → ∀ env,
      evalBDD (andBDD st.mgr st.nextVar g1 g2).2 b env = evalBDD st.mgr b env :=
    fun hb env ↦ evalBDD_andBDD_other st.mgr st.nextVar g1 g2 hb env
  have hord_other : ∀ (hm1 : IsValidMgr st.mgr) (minVar maxVar : ℕ) (b : BDD),
      IsOrderedAbove st.mgr hm1 minVar maxVar b →
      IsOrderedAbove (andBDD st.mgr st.nextVar g1 g2).2
        (andBDD_isValidMgr hm1 st.nextVar g1 g2) minVar maxVar b :=
    fun hm1 _ _ _ hb ↦ isOrderedAbove_andBDD_other (hmgr := hm1) st.nextVar g1 g2 hb
  exact ⟨⟨hm, hinv.probLt, hinv.probNodup, hinv.knightLt, hinv.knightNamesNodup,
    hinv.knightVarsNodup, hinv.disjoint⟩,
    ⟨le_refl _, hlen, (fun hm1 ↦ andBDD_isValidMgr hm1 st.nextVar g1 g2),
     heval, hord_other, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    href, hord⟩

private lemma assignmentWeight_eq_zero_of_knight_mismatch {st : CompileState}
    (hinv : CompileStateInv st) (v : KnightValuation)
    (n : KnightName) (u : VarLabel) (hmem : (n, u) ∈ st.knightVars)
    {k : ℕ} (hk : st.nextVar ≤ k) (α : Fin k → Bool)
    (hneq : α ⟨u, lt_of_lt_of_le (hinv.knightLt (n, u) hmem) hk⟩ ≠ v n) :
    assignmentWeight (inducedRealWeights st v) k α = 0 := by
  rw [assignmentWeight_def]
  let idx : Fin k := ⟨u, lt_of_lt_of_le (hinv.knightLt (n, u) hmem) hk⟩
  refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
  have hnotProb : (st.probWeights.find? fun p ↦ decide (p.1 = u)) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [decide_eq_true_eq]
    exact hinv.disjoint p hp (n, u) hmem
  have hfind := find?_knightVars_of_mem hinv hmem
  have hw_u : inducedRealWeights st v u = if v n then (0, 1) else (1, 0) := by
    rw [inducedRealWeights_def, hnotProb, hfind]
  change (if α idx then (inducedRealWeights st v u).2 else (inducedRealWeights st v u).1) = 0
  rw [hw_u]
  change α idx ≠ v n at hneq
  cases hvn : v n <;> cases hα : α idx <;> simp [hvn, hα] at hneq ⊢

private def FixedKnightEnv (st : CompileState) (v : KnightValuation) (α : VarLabel → Bool)
    (u : VarLabel) : Bool :=
  match st.knightVars.find? fun p ↦ decide (p.2 = u) with
  | some (kn, _) => v kn
  | none => α u

private lemma fixedKnightEnv_of_ext {s1 s2 : CompileState} (hext : CompileStateExt s1 s2)
    (v : KnightValuation) (α : VarLabel → Bool) {u : VarLabel} (hu : u < s1.nextVar) :
    FixedKnightEnv s2 v α u = FixedKnightEnv s1 v α u := by
  unfold FixedKnightEnv
  rw [hext.knight_find_var u hu]

private lemma wmc_eq_sum_fixedKnight {st : CompileState} (hinv : CompileStateInv st)
    (v : KnightValuation) {n : ℕ} (hn : st.nextVar ≤ n) {b : BDD}
    (hord : IsOrderedBDD st.mgr hinv.validMgr n b) :
    wmc (inducedRealWeights st v) st.mgr b =
      ∑ α : Fin n → Bool,
        if evalBDD st.mgr b (FixedKnightEnv st v (extendAssign α)) then
          assignmentWeight (inducedRealWeights st v) n α else 0 := by
  have hord' := isOrderedAbove_of_isOrderedBDD hord
  rw [wmc_eq_sum_assignments (inducedRealWeights st v) (hmgr := hinv.validMgr)
    (fun i _ ↦ inducedRealWeights_sum_one _ v i) hord']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hagree : ∀ (kn : KnightName) (u : VarLabel) (hmem : (kn, u) ∈ st.knightVars),
      α ⟨u, lt_of_lt_of_le (hinv.knightLt (kn, u) hmem) hn⟩ = v kn
  · have hcongr : evalBDD st.mgr b (extendAssign α) =
        evalBDD st.mgr b (FixedKnightEnv st v (extendAssign α)) := by
      refine evalBDD_congr_of_isOrderedAbove hord fun u _ hu ↦ ?_
      unfold FixedKnightEnv
      cases hfind : st.knightVars.find? fun p ↦ decide (p.2 = u) with
      | none => rfl
      | some p =>
        have hp_mem := List.mem_of_find?_eq_some hfind
        have hpu : p.2 = u :=
          of_decide_eq_true (List.find?_some (p := fun q : KnightName × VarLabel ↦ decide (q.2 = u))
            hfind)
        have hagree_p := hagree p.1 p.2 hp_mem
        rw [extendAssign_of_lt α hu]
        have heq_fin : (⟨u, hu⟩ : Fin n) =
            ⟨p.2, lt_of_lt_of_le (hinv.knightLt p hp_mem) hn⟩ := by
          ext; exact hpu.symm
        rw [heq_fin, hagree_p]
    rw [hcongr]
  · push Not at hagree
    rcases hagree with ⟨kn, u, hmem, hneq⟩
    have hzero := assignmentWeight_eq_zero_of_knight_mismatch hinv v kn u hmem hn α hneq
    simp [hzero]

private def OnlyUsesProbRange (lo hi : ℕ) (st : CompileState) (v : KnightValuation)
    (b : BDD) : Prop :=
  ∀ α₁ α₂ : VarLabel → Bool,
    (∀ u, lo ≤ u → u < hi →
      (∃ x, (u, x) ∈ st.probWeights) → α₁ u = α₂ u) →
    evalBDD st.mgr b (FixedKnightEnv st v α₁) =
      evalBDD st.mgr b (FixedKnightEnv st v α₂)

private lemma assignmentWeight_sum_indep {k m : ℕ} (hkm : k ≤ m)
    (st : CompileState) (v : KnightValuation) (P Q : (Fin m → Bool) → Bool)
    (hP : ∀ α₁ α₂ : Fin m → Bool,
      (∀ i : Fin m, i.val < k → α₁ i = α₂ i) → P α₁ = P α₂)
    (hQ : ∀ α₁ α₂ : Fin m → Bool,
      (∀ i : Fin m, k ≤ i.val → α₁ i = α₂ i) → Q α₁ = Q α₂) :
    (∑ α : Fin m → Bool,
        if (P α && Q α) then assignmentWeight (inducedRealWeights st v) m α else 0) =
      (∑ α : Fin m → Bool,
        if P α then assignmentWeight (inducedRealWeights st v) m α else 0) *
      (∑ α : Fin m → Bool,
        if Q α then assignmentWeight (inducedRealWeights st v) m α else 0) :=
  assignment_product_split hkm (inducedRealWeights st v)
    (fun i _ ↦ inducedRealWeights_sum_one st v i) P Q hP hQ

private lemma onlyUsesProbRange_of_ext {lo hi : ℕ} {s1 s2 : CompileState}
    (hinv1 : CompileStateInv s1) (hext : CompileStateExt s1 s2)
    (hhi : hi ≤ s1.nextVar) (v : KnightValuation) {b : BDD}
    (hb_ref : b.allRefsLt s1.mgr.length = true)
    (hb_ord : IsOrderedAbove s1.mgr hinv1.validMgr 0 hi b)
    (honly : OnlyUsesProbRange lo hi s1 v b) :
    OnlyUsesProbRange lo hi s2 v b := by
  intro α₁ α₂ hagree
  have h1 : evalBDD s2.mgr b (FixedKnightEnv s2 v α₁) =
      evalBDD s1.mgr b (FixedKnightEnv s1 v α₁) := by
    rw [hext.eval_eq hb_ref]
    refine evalBDD_congr_of_isOrderedAbove hb_ord fun u _ hu2 ↦ ?_
    exact fixedKnightEnv_of_ext hext v α₁ (lt_of_lt_of_le hu2 hhi)
  have h2 : evalBDD s2.mgr b (FixedKnightEnv s2 v α₂) =
      evalBDD s1.mgr b (FixedKnightEnv s1 v α₂) := by
    rw [hext.eval_eq hb_ref]
    refine evalBDD_congr_of_isOrderedAbove hb_ord fun u _ hu2 ↦ ?_
    exact fixedKnightEnv_of_ext hext v α₂ (lt_of_lt_of_le hu2 hhi)
  rw [h1, h2]
  refine honly α₁ α₂ fun u hu1 hu2 ⟨x, hx⟩ ↦ hagree u hu1 hu2 ⟨x, ?_⟩
  have hu_lt : u < s1.nextVar := lt_of_lt_of_le hu2 hhi
  have hfind1 := find?_probWeights_of_mem hinv1 hx
  have hfind2 := hext.prob_find u hu_lt ▸ hfind1
  exact List.mem_of_find?_eq_some hfind2

private lemma evalBDD_fixedKnightEnv_eq_of_probRange {lo hi : ℕ} {st : CompileState}
    (v : KnightValuation) {b : BDD}
    (honly : OnlyUsesProbRange lo hi st v b) (hhi : hi ≤ st.nextVar)
    {α₁ α₂ : Fin st.nextVar → Bool}
    (hagree : ∀ i : Fin st.nextVar, lo ≤ i.val → i.val < hi → α₁ i = α₂ i) :
    evalBDD st.mgr b (FixedKnightEnv st v (extendAssign α₁)) =
      evalBDD st.mgr b (FixedKnightEnv st v (extendAssign α₂)) := by
  refine honly (extendAssign α₁) (extendAssign α₂) fun u hu1 hu2 _ ↦ ?_
  have hu_lt : u < st.nextVar := lt_of_lt_of_le hu2 hhi
  rw [extendAssign_of_lt α₁ hu_lt, extendAssign_of_lt α₂ hu_lt]
  exact hagree ⟨u, hu_lt⟩ hu1 hu2

private lemma sum_mul_eq_of_group_sum_eq {α : Type} [DecidableEq α]
    {xs ys : List (α × ℝ)} (F : α → ℝ)
    (hgrp : ∀ a : α, ((xs.filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum =
      ((ys.filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum) :
    (xs.map fun p ↦ p.2 * F p.1).sum = (ys.map fun p ↦ p.2 * F p.1).sum := by
  have h_single : ∀ (zs : List (α × ℝ)) (S : Finset α),
      (∀ p ∈ zs, p.1 ∈ S) →
      (zs.map fun p ↦ p.2 * F p.1).sum =
        ∑ a ∈ S, ((zs.filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum * F a := by
    intro zs S hS
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have hzS : z.1 ∈ S := hS z List.mem_cons_self
      rw [ih (fun p hp ↦ hS p (List.mem_cons_of_mem _ hp))]
      have hpt : ∀ a ∈ S,
          (((if decide (z.1 = a) then z :: (zs.filter fun p ↦ decide (p.1 = a))
            else zs.filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum * F a) =
          (if a = z.1 then z.2 * F z.1 else 0) +
          ((zs.filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum * F a := by
        intro a _
        by_cases haz : a = z.1
        · subst haz; simp [add_mul]
        · have hne : z.1 ≠ a := Ne.symm haz
          simp [haz, hne]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      congr 1
      simp [hzS]
  let S : Finset α := (xs.map Prod.fst ++ ys.map Prod.fst).toFinset
  rw [h_single xs S (fun p hp ↦ List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))),
      h_single ys S (fun p hp ↦ List.mem_toFinset.mpr
        (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hgrp a]

private lemma compileImp_sound_aux :
    ∀ {α : Type} {g : List KnightName} (m : Imp g α) (tagPrefix : Option KnightName)
      (st : CompileState), CompileStateInv st →
      let (worlds, st') := compileImp tagPrefix st m
      CompileStateInv st' ∧
        CompileStateExt st st' ∧
        (∀ w ∈ worlds,
          w.2.allRefsLt st'.mgr.length = true ∧
          (∃ (h : IsValidMgr st'.mgr), IsOrderedBDD st'.mgr h st'.nextVar w.2) ∧
          (∀ v : KnightValuation, OnlyUsesProbRange st.nextVar st'.nextVar st' v w.2)) ∧
        (∀ [DecidableEq α] (v : KnightValuation) (a : α),
          worldsWeight st' worlds v a =
            massOfImp m (fun n ↦ v (applyTagPrefix tagPrefix n)) a) := by
  intro α g m
  induction m with
  | impReturn a =>
    intro tagPrefix st hinv
    rw [compileImp_impReturn]
    refine ⟨hinv, compileStateExt_refl st, fun w hw ↦ ?_, fun v x ↦ ?_⟩
    · simp only [List.mem_singleton] at hw
      subst hw
      refine ⟨BDD.allRefsLt_bddTrue _,
        ⟨hinv.validMgr, isOrderedBDD_bddTrue st.mgr hinv.validMgr st.nextVar⟩,
        fun v α₁ α₂ _ ↦ by simp⟩
    · rw [worldsWeight_def, massOfImp_impReturn]
      by_cases hax : a = x <;> simp [hax]
  | impObserve b =>
    intro tagPrefix st hinv
    rw [compileImp_impObserve]
    refine ⟨hinv, compileStateExt_refl st, fun w hw ↦ ?_, fun v x ↦ ?_⟩
    · simp only [List.mem_singleton] at hw
      subst hw
      cases b <;> refine ⟨by simp, ⟨hinv.validMgr, by simp⟩, fun v α₁ α₂ _ ↦ by simp⟩
    · rw [worldsWeight_def, massOfImp_def]
      cases b <;> cases x <;> simp [weightedOutcomes_impObserve]
  | impFlip bias =>
    intro tagPrefix st hinv
    have ⟨hinv', hext, href, hord⟩ := flipVar_inv hinv bias
    rw [compileImp_impFlip]
    refine ⟨hinv', hext, fun w hw ↦ ?_, fun v x ↦ ?_⟩
    · have hnext : (flipVar st bias).2.nextVar = st.nextVar + 1 := by rw [flipVar_def]
      have hprob : (st.nextVar, clamp01 bias) ∈ (flipVar st bias).2.probWeights := by
        rw [flipVar_def]; exact List.mem_cons_self
      have heval_fl : ∀ v env,
          evalBDD (flipVar st bias).2.mgr (flipVar st bias).1
            (FixedKnightEnv (flipVar st bias).2 v env) = env st.nextVar := by
        intro v env
        rw [flipVar_def]
        dsimp
        rw [evalBDD_mkVar hinv.validMgr st.nextVar]
        unfold FixedKnightEnv
        have hfind_kn' : (st.knightVars.find? fun p ↦ decide (p.2 = st.nextVar)) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simp only [decide_eq_true_eq]
          exact ne_of_lt (hinv.knightLt q hq)
        simp [hfind_kn']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine ⟨href, ⟨hinv'.validMgr, hord⟩, fun v α₁ α₂ hagree ↦ ?_⟩
        rw [heval_fl v α₁, heval_fl v α₂]
        exact hagree st.nextVar (le_refl _) (by rw [hnext]; exact Nat.lt_succ_self _)
          ⟨clamp01 bias, hprob⟩
      · refine ⟨by simpa using href,
          ⟨hinv'.validMgr, isOrderedBDD_of_isOrderedAbove (isOrderedAbove_bddNot hord)⟩,
          fun v α₁ α₂ hagree ↦ ?_⟩
        rw [evalBDD_bddNot, evalBDD_bddNot, heval_fl v α₁, heval_fl v α₂]
        congr 1
        exact hagree st.nextVar (le_refl _) (by rw [hnext]; exact Nat.lt_succ_self _)
          ⟨clamp01 bias, hprob⟩
    · have hmem : (st.nextVar, clamp01 bias) ∈ (flipVar st bias).2.probWeights := by
        rw [flipVar_def]; exact List.mem_cons_self
      have hfind := find?_probWeights_of_mem hinv' hmem
      have hw_var : inducedRealWeights (flipVar st bias).2 v st.nextVar =
          (1 - clamp01 bias, clamp01 bias) := by
        rw [inducedRealWeights_def, hfind]
      have hv_lt : st.nextVar < (flipVar st bias).2.nextVar := by
        rw [flipVar_def]; exact Nat.lt_succ_self _
      have h1 : (flipVar st bias).1 = (mkVar st.mgr st.nextVar).1 := by rw [flipVar_def]
      have h2 : (flipVar st bias).2.mgr = (mkVar st.mgr st.nextVar).2 := by rw [flipVar_def]
      have hwmc_true : wmc (inducedRealWeights (flipVar st bias).2 v)
          (mkVar st.mgr st.nextVar).2 (mkVar st.mgr st.nextVar).1 = clamp01 bias := by
        rw [wmc_mkVar_eq hinv.validMgr hv_lt _ (fun i _ ↦ inducedRealWeights_sum_one _ v i),
          hw_var]
      have hwmc_false : wmc (inducedRealWeights (flipVar st bias).2 v)
          (mkVar st.mgr st.nextVar).2 (bddNot (mkVar st.mgr st.nextVar).1) = 1 - clamp01 bias := by
        rw [wmc_mkVar_bddNot_eq hinv.validMgr hv_lt _
          (fun i _ ↦ inducedRealWeights_sum_one _ v i), hw_var]
      rw [worldsWeight_def, massOfImp_def]
      cases x <;> simp [weightedOutcomes_impFlip, hwmc_false, hwmc_true]
  | impKnight n =>
    intro tagPrefix st hinv
    set nm : KnightName := match tagPrefix with | none => n | some t => tagName t n
    have hname_eq : nm = applyTagPrefix tagPrefix n := by
      cases tagPrefix <;> rfl
    have ⟨hinv', hext, href, v_id, hmem_kv, h1, hmgr', hv_lt⟩ := knightVar_inv hinv nm
    have hord : IsOrderedBDD (knightVar st nm).2.mgr hinv'.validMgr
        (knightVar st nm).2.nextVar (knightVar st nm).1 := by
      have hk := mkVar_isOrderedAbove (hmgr := hinv.validMgr) (Nat.zero_le v_id) hv_lt
      have hk2 : IsOrderedAbove (knightVar st nm).2.mgr hinv'.validMgr
          0 (knightVar st nm).2.nextVar (knightVar st nm).1 := by
        simpa [hmgr', h1] using hk
      exact isOrderedBDD_of_isOrderedAbove hk2
    have hfind_kv := find?_knightVars_of_mem hinv' hmem_kv
    have heval_kv : ∀ v env,
        evalBDD (knightVar st nm).2.mgr (knightVar st nm).1
          (FixedKnightEnv (knightVar st nm).2 v env) = v nm := by
      intro v env
      rw [h1, hmgr', evalBDD_mkVar hinv.validMgr v_id]
      simp [FixedKnightEnv, hfind_kv]
    rw [compileImp_impKnight]
    dsimp only
    change CompileStateInv (knightVar st nm).2 ∧ CompileStateExt st (knightVar st nm).2 ∧
      (∀ w ∈ [(true, (knightVar st nm).1), (false, bddNot (knightVar st nm).1)],
        w.2.allRefsLt (knightVar st nm).2.mgr.length = true ∧
        (∃ h : IsValidMgr (knightVar st nm).2.mgr,
          IsOrderedBDD (knightVar st nm).2.mgr h (knightVar st nm).2.nextVar w.2) ∧
        (∀ v : KnightValuation, OnlyUsesProbRange st.nextVar (knightVar st nm).2.nextVar
          (knightVar st nm).2 v w.2)) ∧
      (∀ [DecidableEq Bool] (v : KnightValuation) (a : Bool),
        worldsWeight (knightVar st nm).2
          [(true, (knightVar st nm).1), (false, bddNot (knightVar st nm).1)] v a =
          massOfImp (Imp.impKnight n) (fun n ↦ v (applyTagPrefix tagPrefix n)) a)
    refine ⟨hinv', hext, fun w hw ↦ ?_, fun v x ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine ⟨href, ⟨hinv'.validMgr, hord⟩, fun v α₁ α₂ _ ↦ ?_⟩
        rw [heval_kv v α₁, heval_kv v α₂]
      · refine ⟨by simpa using href,
          ⟨hinv'.validMgr, isOrderedBDD_of_isOrderedAbove (isOrderedAbove_bddNot hord)⟩,
          fun v α₁ α₂ _ ↦ ?_⟩
        rw [evalBDD_bddNot, evalBDD_bddNot, heval_kv v α₁, heval_kv v α₂]
    · have hnotProb : ((knightVar st nm).2.probWeights.find? fun p ↦ decide (p.1 = v_id)) =
          none := by
        rw [List.find?_eq_none]
        intro p hp
        simp only [decide_eq_true_eq]
        exact hinv'.disjoint p hp (nm, v_id) hmem_kv
      have hw_var : inducedRealWeights (knightVar st nm).2 v v_id =
          @ite _ (v nm = true) (instDecidableEqBool _ _) (0, 1) (1, 0) := by
        rw [inducedRealWeights_def, hnotProb, hfind_kv]
      have hwmc_true : wmc (inducedRealWeights (knightVar st nm).2 v)
          (mkVar st.mgr v_id).2 (mkVar st.mgr v_id).1 = if v nm then 1 else 0 := by
        rw [wmc_mkVar_eq hinv.validMgr hv_lt _
          (fun i _ ↦ inducedRealWeights_sum_one _ v i), hw_var]
        cases v nm <;> simp
      have hwmc_false : wmc (inducedRealWeights (knightVar st nm).2 v)
          (mkVar st.mgr v_id).2 (bddNot (mkVar st.mgr v_id).1) = if v nm then 0 else 1 := by
        rw [wmc_mkVar_bddNot_eq hinv.validMgr hv_lt _
          (fun i _ ↦ inducedRealWeights_sum_one _ v i), hw_var]
        cases v nm <;> simp
      rw [worldsWeight_def, massOfImp_def, weightedOutcomes_impKnight, ← hname_eq, h1, hmgr']
      cases x <;> cases hv : v nm <;> simp [hwmc_false, hwmc_true, hv]
  | impTag t m ihm =>
    intro tagPrefix st hinv
    have hrec := ihm (match tagPrefix with | none => some t | some p => some (tagName p t)) st hinv
    rcases hrec with ⟨hinv', hext, hwf, hsound⟩
    rw [compileImp_impTag]
    refine ⟨hinv', hext, hwf, fun {inst} v a ↦ ?_⟩
    rw [massOfImp_impTag]
    refine (hsound v a).trans ?_
    rw [massOfImp_def, massOfImp_def]
    have hwo := weightedOutcomes_congr_on_grade m fun x _ ↦
      congrArg v (applyTagPrefix_tagName tagPrefix t x)
    exact congrArg (fun l ↦ ((l.filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum) hwo
  | impBind hmerge m f ihm ihf =>
    intro tagPrefix st hinv
    rcases ihm tagPrefix st hinv with ⟨hinv1, hext1, hwf1, hsound1⟩
    set mWorlds := (compileImp tagPrefix st m).1
    set st1 := (compileImp tagPrefix st m).2
    have hinv1' : CompileStateInv st1 := hinv1
    have hext1' : CompileStateExt st st1 := hext1
    let innerStep {γ : Type} (g1 : BDD) :
        List (World γ) × CompileState → World γ → List (World γ) × CompileState :=
      fun (acc2, stInner) (b, g2) ↦
        let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
        (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩)
    have hinner_single : ∀ {lo1 : ℕ}
        {s1 s2 stCur : CompileState} (hinv_s1 : CompileStateInv s1)
        (hinv_s2 : CompileStateInv s2) (hinvCur : CompileStateInv stCur)
        (hext12 : CompileStateExt s1 s2) (hext2Cur : CompileStateExt s2 stCur)
        (hlo1 : lo1 ≤ s1.nextVar)
        (hs2_eq : stCur.nextVar = s2.nextVar)
        {g1 g2 : BDD}
        (hg1_ref : g1.allRefsLt s1.mgr.length = true)
        (hg1_ord : IsOrderedBDD s1.mgr hinv_s1.validMgr s1.nextVar g1)
        (hg1_only : ∀ v : KnightValuation, OnlyUsesProbRange lo1 s1.nextVar s1 v g1)
        (hg2_ref : g2.allRefsLt s2.mgr.length = true)
        (hg2_ord : IsOrderedBDD s2.mgr hinv_s2.validMgr s2.nextVar g2)
        (hg2_only : ∀ v : KnightValuation, OnlyUsesProbRange s1.nextVar s2.nextVar s2 v g2),
        let pair := andBDD stCur.mgr stCur.nextVar g1 g2
        let st' : CompileState := ⟨pair.2, stCur.nextVar, stCur.probWeights, stCur.knightVars⟩
        CompileStateInv st' ∧
          CompileStateExt stCur st' ∧
          pair.1.allRefsLt st'.mgr.length = true ∧
          IsOrderedBDD st'.mgr (andBDD_isValidMgr hinvCur.validMgr stCur.nextVar g1 g2)
            st'.nextVar pair.1 ∧
          (∀ v : KnightValuation, OnlyUsesProbRange lo1 st'.nextVar st' v pair.1) ∧
          (∀ v : KnightValuation,
            wmc (inducedRealWeights st' v) st'.mgr pair.1 =
              wmc (inducedRealWeights s1 v) s1.mgr g1 *
              wmc (inducedRealWeights s2 v) s2.mgr g2) := by
      intro lo1 s1 s2 stCur hinv_s1 hinv_s2 hinvCur hext12 hext2Cur hlo1 hs2_eq
        g1 g2 hg1_ref hg1_ord hg1_only hg2_ref hg2_ord hg2_only
      have ⟨hinv', hext', href', hord'⟩ := compileStateExt_step_andBDD hinvCur g1 g2
      set pair := andBDD stCur.mgr stCur.nextVar g1 g2
      let st' : CompileState := ⟨pair.2, stCur.nextVar, stCur.probWeights, stCur.knightVars⟩
      have hext1Cur := compileStateExt_trans hext12 hext2Cur
      have hext1' := compileStateExt_trans hext1Cur hext'
      have hext2' := compileStateExt_trans hext2Cur hext'
      have hg1_only' : ∀ v, OnlyUsesProbRange lo1 s1.nextVar st' v g1 := fun v ↦
        onlyUsesProbRange_of_ext hinv_s1 hext1' (le_refl _) v hg1_ref
          (isOrderedAbove_of_isOrderedBDD hg1_ord) (hg1_only v)
      have hg2_only' : ∀ v, OnlyUsesProbRange s1.nextVar s2.nextVar st' v g2 := fun v ↦
        onlyUsesProbRange_of_ext hinv_s2 hext2' (le_refl _) v hg2_ref
          (isOrderedAbove_of_isOrderedBDD hg2_ord) (hg2_only v)
      have heval_and : ∀ v env,
          evalBDD pair.2 pair.1 (FixedKnightEnv st' v env) =
            (evalBDD stCur.mgr g1 (FixedKnightEnv st' v env) &&
             evalBDD stCur.mgr g2 (FixedKnightEnv st' v env)) := by
        intro v env
        let envFixed := FixedKnightEnv st' v env
        let env0 : VarLabel → Bool := fun u ↦ if u < stCur.nextVar then envFixed u else false
        have hg1_ord_cur : IsOrderedBDD stCur.mgr hinvCur.validMgr stCur.nextVar g1 :=
          isOrderedBDD_of_isOrderedAbove
            (isOrderedAbove_mono (le_refl _) hext1Cur.nextVar_le
              (hext1Cur.ord_eq hinv_s1.validMgr 0 s1.nextVar g1
                (isOrderedAbove_of_isOrderedBDD hg1_ord)))
        have hg2_ord_cur : IsOrderedBDD stCur.mgr hinvCur.validMgr stCur.nextVar g2 :=
          isOrderedBDD_of_isOrderedAbove
            (isOrderedAbove_mono (le_refl _) hext2Cur.nextVar_le
              (hext2Cur.ord_eq hinv_s2.validMgr 0 s2.nextVar g2
                (isOrderedAbove_of_isOrderedBDD hg2_ord)))
        have hcongr : evalBDD pair.2 pair.1 envFixed = evalBDD pair.2 pair.1 env0 :=
          evalBDD_congr_of_isOrderedAbove hord' fun u _ hu ↦ by simp [env0, hu]
        have hcongr1 : evalBDD stCur.mgr g1 env0 = evalBDD stCur.mgr g1 envFixed :=
          evalBDD_congr_of_isOrderedAbove hg1_ord_cur fun u _ hu ↦ by simp [env0, hu]
        have hcongr2 : evalBDD stCur.mgr g2 env0 = evalBDD stCur.mgr g2 envFixed :=
          evalBDD_congr_of_isOrderedAbove hg2_ord_cur fun u _ hu ↦ by simp [env0, hu]
        rw [hcongr, evalBDD_andBDD hinvCur.validMgr stCur.nextVar g1 g2
          (fun u hu ↦ by simp [env0, not_lt.mpr hu]), hcongr1, hcongr2]
      have h_and_only : ∀ v, OnlyUsesProbRange lo1 st'.nextVar st' v pair.1 := by
        intro v α₁ α₂ hagree
        change evalBDD pair.2 pair.1 (FixedKnightEnv st' v α₁) =
          evalBDD pair.2 pair.1 (FixedKnightEnv st' v α₂)
        rw [heval_and v α₁, heval_and v α₂]
        have hg1_eq : evalBDD stCur.mgr g1 (FixedKnightEnv st' v α₁) =
            evalBDD stCur.mgr g1 (FixedKnightEnv st' v α₂) := by
          have hg1_ref_cur := BDD.allRefsLt_mono hext1Cur.mgr_le hg1_ref
          rw [← hext'.eval_eq hg1_ref_cur, ← hext'.eval_eq hg1_ref_cur]
          refine hg1_only' v α₁ α₂ fun u hu1 hu2 hx ↦ hagree u hu1 ?_ hx
          exact lt_of_lt_of_le hu2 hext1Cur.nextVar_le
        have hg2_eq : evalBDD stCur.mgr g2 (FixedKnightEnv st' v α₁) =
            evalBDD stCur.mgr g2 (FixedKnightEnv st' v α₂) := by
          have hg2_ref_cur := BDD.allRefsLt_mono hext2Cur.mgr_le hg2_ref
          rw [← hext'.eval_eq hg2_ref_cur, ← hext'.eval_eq hg2_ref_cur]
          refine hg2_only' v α₁ α₂ fun u hu1 hu2 hx ↦ hagree u ?_ ?_ hx
          · exact le_trans hlo1 hu1
          · exact lt_of_lt_of_le hu2 (by rw [hs2_eq])
        rw [hg1_eq, hg2_eq]
      have h_and_wmc : ∀ v,
          wmc (inducedRealWeights st' v) st'.mgr pair.1 =
            wmc (inducedRealWeights s1 v) s1.mgr g1 *
            wmc (inducedRealWeights s2 v) s2.mgr g2 := by
        intro v
        have heq1 := wmc_eq_of_ext hinv_s1 hext1' hinv' hg1_ref hg1_ord v
        have heq2 := wmc_eq_of_ext hinv_s2 hext2' hinv' hg2_ref hg2_ord v
        rw [← heq1, ← heq2]
        have hg1_ord' : IsOrderedBDD st'.mgr hinv'.validMgr st'.nextVar g1 :=
          isOrderedBDD_of_isOrderedAbove
            (isOrderedAbove_mono (le_refl _) hext1'.nextVar_le
              (hext1'.ord_eq hinv_s1.validMgr 0 s1.nextVar g1
                (isOrderedAbove_of_isOrderedBDD hg1_ord)))
        have hg2_ord' : IsOrderedBDD st'.mgr hinv'.validMgr st'.nextVar g2 :=
          isOrderedBDD_of_isOrderedAbove
            (isOrderedAbove_mono (le_refl _) hext2'.nextVar_le
              (hext2'.ord_eq hinv_s2.validMgr 0 s2.nextVar g2
                (isOrderedAbove_of_isOrderedBDD hg2_ord)))
        rw [wmc_eq_sum_fixedKnight hinv' v (le_refl _) hord',
            wmc_eq_sum_fixedKnight hinv' v (le_refl _) hg1_ord',
            wmc_eq_sum_fixedKnight hinv' v (le_refl _) hg2_ord']
        have hpt : ∀ α : Fin st'.nextVar → Bool,
            evalBDD pair.2 pair.1 (FixedKnightEnv st' v (extendAssign α)) =
              (evalBDD pair.2 g1 (FixedKnightEnv st' v (extendAssign α)) &&
               evalBDD pair.2 g2 (FixedKnightEnv st' v (extendAssign α))) := by
          intro α
          have hg1_ref_cur := BDD.allRefsLt_mono hext1Cur.mgr_le hg1_ref
          have hg2_ref_cur := BDD.allRefsLt_mono hext2Cur.mgr_le hg2_ref
          rw [heval_and v (extendAssign α)]
          change (evalBDD stCur.mgr g1 (FixedKnightEnv st' v (extendAssign α)) &&
              evalBDD stCur.mgr g2 (FixedKnightEnv st' v (extendAssign α))) =
            (evalBDD st'.mgr g1 (FixedKnightEnv st' v (extendAssign α)) &&
              evalBDD st'.mgr g2 (FixedKnightEnv st' v (extendAssign α)))
          rw [hext'.eval_eq hg1_ref_cur, hext'.eval_eq hg2_ref_cur]
        have hsum_eq : (∑ α : Fin st'.nextVar → Bool,
            if evalBDD st'.mgr pair.1 (FixedKnightEnv st' v (extendAssign α)) then
              assignmentWeight (inducedRealWeights st' v) st'.nextVar α else 0) =
            ∑ α : Fin st'.nextVar → Bool,
              if (evalBDD pair.2 g1 (FixedKnightEnv st' v (extendAssign α)) &&
                  evalBDD pair.2 g2 (FixedKnightEnv st' v (extendAssign α))) then
                assignmentWeight (inducedRealWeights st' v) st'.nextVar α else 0 :=
          Finset.sum_congr rfl fun α _ ↦ by
            have hh : evalBDD st'.mgr pair.1 (FixedKnightEnv st' v (extendAssign α)) =
                evalBDD pair.2 pair.1 (FixedKnightEnv st' v (extendAssign α)) := rfl
            rw [hh, hpt α]
        rw [hsum_eq]
        refine assignmentWeight_sum_indep hext1'.nextVar_le st' v
          (fun α ↦ evalBDD pair.2 g1 (FixedKnightEnv st' v (extendAssign α)))
          (fun α ↦ evalBDD pair.2 g2 (FixedKnightEnv st' v (extendAssign α))) ?_ ?_
        · intro α₁ α₂ hagree
          exact evalBDD_fixedKnightEnv_eq_of_probRange v (hg1_only' v) hext1'.nextVar_le
            fun i _ hi ↦ hagree i hi
        · intro α₁ α₂ hagree
          exact evalBDD_fixedKnightEnv_eq_of_probRange v (hg2_only' v)
            hext2'.nextVar_le fun i hi _ ↦ hagree i hi
      exact ⟨hinv', hext', href', hord', h_and_only, h_and_wmc⟩
    have hinner_fold : ∀ {γ : Type} (s1 s2 : CompileState)
        (hinv_s1 : CompileStateInv s1) (hinv_s2 : CompileStateInv s2)
        (hext12 : CompileStateExt s1 s2) (hst_s1 : st.nextVar ≤ s1.nextVar)
        (g1 : BDD) (hg1_ref : g1.allRefsLt s1.mgr.length = true)
        (hg1_ord : IsOrderedBDD s1.mgr hinv_s1.validMgr s1.nextVar g1)
        (hg1_only : ∀ v, OnlyUsesProbRange st.nextVar s1.nextVar s1 v g1)
        (ws : List (World γ))
        (hws : ∀ w ∈ ws, w.2.allRefsLt s2.mgr.length = true ∧
          (∃ h : IsValidMgr s2.mgr, IsOrderedBDD s2.mgr h s2.nextVar w.2) ∧
          (∀ v, OnlyUsesProbRange s1.nextVar s2.nextVar s2 v w.2))
        (acc0 : List (World γ)) (stInit : CompileState) (hinvInit : CompileStateInv stInit)
        (hext2Init : CompileStateExt s2 stInit) (hnextInit : stInit.nextVar = s2.nextVar)
        (hacc0_wf : ∀ w ∈ acc0, w.2.allRefsLt stInit.mgr.length = true ∧
          (∃ h : IsValidMgr stInit.mgr, IsOrderedBDD stInit.mgr h stInit.nextVar w.2) ∧
          (∀ v, OnlyUsesProbRange st.nextVar stInit.nextVar stInit v w.2)),
        let res := ws.foldl (innerStep g1) (acc0, stInit)
        CompileStateInv res.2 ∧
          CompileStateExt stInit res.2 ∧
          res.2.nextVar = s2.nextVar ∧
          (∀ w ∈ res.1, w.2.allRefsLt res.2.mgr.length = true ∧
            (∃ h : IsValidMgr res.2.mgr, IsOrderedBDD res.2.mgr h res.2.nextVar w.2) ∧
            (∀ v, OnlyUsesProbRange st.nextVar res.2.nextVar res.2 v w.2)) ∧
          (∀ [DecidableEq γ] (v : KnightValuation) (x : γ),
            worldsWeight res.2 res.1 v x =
              worldsWeight stInit acc0 v x +
              wmc (inducedRealWeights s1 v) s1.mgr g1 *
                ((ws.filter fun w ↦ decide (w.1 = x)).map fun w ↦
                  wmc (inducedRealWeights s2 v) s2.mgr w.2).sum) := by
      intro γ s1 s2 hinv_s1 hinv_s2 hext12 hst_s1 g1 hg1_ref hg1_ord hg1_only ws
      induction ws with
      | nil =>
        intro _ acc0 stInit hinvInit _ hnextInit hacc0_wf
        refine ⟨hinvInit, compileStateExt_refl stInit, hnextInit, hacc0_wf, fun v x ↦ ?_⟩
        simp
      | cons w2 ws ih =>
        intro hws acc0 stInit hinvInit hext2Init hnextInit hacc0_wf
        have ⟨hw2_ref, ⟨hm_s2, hw2_ord⟩, hw2_only⟩ := hws w2 List.mem_cons_self
        have hstep := hinner_single hinv_s1 hinv_s2 hinvInit hext12 hext2Init hst_s1 hnextInit
          hg1_ref hg1_ord hg1_only hw2_ref hw2_ord hw2_only
        set pair := andBDD stInit.mgr stInit.nextVar g1 w2.2
        let stNext : CompileState :=
          ⟨pair.2, stInit.nextVar, stInit.probWeights, stInit.knightVars⟩
        rcases hstep with ⟨hinvNext, hextInitNext, hrefNext, hordNext, h_onlyNext, h_wmcNext⟩
        have hext2Next := compileStateExt_trans hext2Init hextInitNext
        have hnextNext : stNext.nextVar = s2.nextVar := hnextInit
        have haccNext_wf : ∀ w ∈ acc0 ++ [(w2.1, pair.1)],
            w.2.allRefsLt stNext.mgr.length = true ∧
            (∃ h : IsValidMgr stNext.mgr, IsOrderedBDD stNext.mgr h stNext.nextVar w.2) ∧
            (∀ v, OnlyUsesProbRange st.nextVar stNext.nextVar stNext v w.2) := by
          intro w hw
          rcases List.mem_append.mp hw with hw_acc | hw_new
          · have ⟨href0, ⟨hm0, hord0⟩, honly0⟩ := hacc0_wf w hw_acc
            have hordNext0 : IsOrderedBDD stNext.mgr hinvNext.validMgr stNext.nextVar w.2 :=
              isOrderedBDD_of_isOrderedAbove
                (isOrderedAbove_mono (le_refl _) hextInitNext.nextVar_le
                  (hextInitNext.ord_eq hinvInit.validMgr 0 stInit.nextVar w.2
                    (isOrderedAbove_of_isOrderedBDD hord0)))
            refine ⟨BDD.allRefsLt_mono hextInitNext.mgr_le href0, ⟨hinvNext.validMgr, hordNext0⟩,
              fun v ↦ ?_⟩
            have h_eq : stNext.nextVar = stInit.nextVar := rfl
            rw [h_eq]
            exact onlyUsesProbRange_of_ext hinvInit hextInitNext (le_refl _) v href0
              (isOrderedAbove_of_isOrderedBDD hord0) (honly0 v)
          · simp only [List.mem_singleton] at hw_new
            subst hw_new
            exact ⟨hrefNext, ⟨_, hordNext⟩, h_onlyNext⟩
        have hrec := ih (fun w hw ↦ hws w (List.mem_cons_of_mem _ hw))
          (acc0 ++ [(w2.1, pair.1)]) stNext hinvNext hext2Next hnextNext haccNext_wf
        rcases hrec with ⟨hinvFin, hextNextFin, hnextFin, hwfFin, hwFin⟩
        refine ⟨hinvFin, compileStateExt_trans hextInitNext hextNextFin, hnextFin, hwfFin,
          fun v x ↦ ?_⟩
        simp only [List.foldl_cons]
        change worldsWeight (ws.foldl (innerStep g1) (acc0 ++ [(w2.1, pair.1)], stNext)).2
            (ws.foldl (innerStep g1) (acc0 ++ [(w2.1, pair.1)], stNext)).1 v x = _
        rw [hwFin v x]
        have hext_acc0 : worldsWeight stNext acc0 v x = worldsWeight stInit acc0 v x := by
          rw [worldsWeight_def, worldsWeight_def]
          congr 1
          refine List.map_congr_left fun w hw ↦ ?_
          have hw_mem := List.mem_of_mem_filter hw
          have ⟨href0, ⟨hm0, hord0⟩, _⟩ := hacc0_wf w hw_mem
          exact wmc_eq_of_ext hinvInit hextInitNext hinvNext href0 hord0 v
        have h_acc_split : worldsWeight stNext (acc0 ++ [(w2.1, pair.1)]) v x =
            worldsWeight stInit acc0 v x +
            (if w2.1 = x then wmc (inducedRealWeights stNext v) stNext.mgr pair.1 else 0) := by
          rw [← hext_acc0, worldsWeight_def, worldsWeight_def,
            List.filter_append, List.map_append, List.sum_append]
          by_cases hwx : w2.1 = x <;> simp [hwx]
        rw [h_acc_split, h_wmcNext v]
        rw [List.filter_cons]
        by_cases hwx : w2.1 = x
        · simp [hwx]; ring
        · simp [hwx]
    let outerStep {α₁ β₁ : Type} {g₁ : List KnightName} (f₁ : α₁ → Imp g₁ β₁) :
        List (World β₁) × CompileState → World α₁ → List (World β₁) × CompileState :=
      fun (acc, stCur) (a, g1) ↦
        let (fWorlds, st2) := compileImp tagPrefix stCur (f₁ a)
        let (mapped, st3) := fWorlds.foldl (innerStep g1) ([], st2)
        (acc ++ mapped, st3)
    have houter_fold : ∀ {α₁ β₁ : Type} {g₁ : List KnightName} (f₁ : α₁ → Imp g₁ β₁)
        (ws1 : List (World α₁))
        (hws1 : ∀ w ∈ ws1, w.2.allRefsLt st1.mgr.length = true ∧
          (∃ h : IsValidMgr st1.mgr, IsOrderedBDD st1.mgr h st1.nextVar w.2) ∧
          (∀ v : KnightValuation, OnlyUsesProbRange st.nextVar st1.nextVar st1 v w.2))
        (hf_sound : ∀ a : α₁, ∀ stCur, CompileStateInv stCur →
          let (fWorlds, st2) := compileImp tagPrefix stCur (f₁ a)
          CompileStateInv st2 ∧ CompileStateExt stCur st2 ∧
            (∀ w ∈ fWorlds, w.2.allRefsLt st2.mgr.length = true ∧
              (∃ h : IsValidMgr st2.mgr, IsOrderedBDD st2.mgr h st2.nextVar w.2) ∧
              (∀ v : KnightValuation, OnlyUsesProbRange stCur.nextVar st2.nextVar st2 v w.2)) ∧
            (∀ [DecidableEq β₁] (v : KnightValuation) (x : β₁),
              worldsWeight st2 fWorlds v x =
                massOfImp (f₁ a) (fun n ↦ v (applyTagPrefix tagPrefix n)) x))
        (acc0 : List (World β₁)) (stCur : CompileState)
        (hinvCur : CompileStateInv stCur) (hext1Cur : CompileStateExt st1 stCur)
        (hacc0_wf : ∀ w ∈ acc0, w.2.allRefsLt stCur.mgr.length = true ∧
          (∃ h : IsValidMgr stCur.mgr, IsOrderedBDD stCur.mgr h stCur.nextVar w.2) ∧
          (∀ v : KnightValuation, OnlyUsesProbRange st.nextVar stCur.nextVar stCur v w.2)),
        let res := ws1.foldl (outerStep f₁) (acc0, stCur)
        CompileStateInv res.2 ∧
          CompileStateExt stCur res.2 ∧
          (∀ w ∈ res.1, w.2.allRefsLt res.2.mgr.length = true ∧
            (∃ h : IsValidMgr res.2.mgr, IsOrderedBDD res.2.mgr h res.2.nextVar w.2) ∧
            (∀ v : KnightValuation, OnlyUsesProbRange st.nextVar res.2.nextVar res.2 v w.2)) ∧
          (∀ [DecidableEq β₁] (v : KnightValuation) (x : β₁),
            worldsWeight res.2 res.1 v x =
              worldsWeight stCur acc0 v x +
              (ws1.map fun w1 ↦
                wmc (inducedRealWeights st1 v) st1.mgr w1.2 *
                  massOfImp (f₁ w1.1) (fun n ↦ v (applyTagPrefix tagPrefix n)) x).sum) := by
      intro α₁ β₁ g₁ f₁ ws1
      induction ws1 with
      | nil =>
        intro _ _ acc0 stCur hinvCur _ hacc0_wf
        refine ⟨hinvCur, compileStateExt_refl stCur, hacc0_wf, fun v x ↦ ?_⟩
        simp
      | cons w1 ws1 ih =>
        intro hws1 hf_sound acc0 stCur hinvCur hext1Cur hacc0_wf
        have ⟨hw1_ref, ⟨hm1, hw1_ord⟩, hw1_only⟩ := hws1 w1 List.mem_cons_self
        rcases hf_sound w1.1 stCur hinvCur with ⟨hinv2, hextCur2, hwf2, hsound2⟩
        set fWorlds := (compileImp tagPrefix stCur (f₁ w1.1)).1
        set st2 := (compileImp tagPrefix stCur (f₁ w1.1)).2
        have hinv2' : CompileStateInv st2 := hinv2
        have hextCur2' : CompileStateExt stCur st2 := hextCur2
        have hext12 := compileStateExt_trans hext1Cur hextCur2'
        have hwf2' : ∀ w ∈ fWorlds, w.2.allRefsLt st2.mgr.length = true ∧
            (∃ h : IsValidMgr st2.mgr, IsOrderedBDD st2.mgr h st2.nextVar w.2) ∧
            (∀ v, OnlyUsesProbRange stCur.nextVar st2.nextVar st2 v w.2) := hwf2
        have hws2_narrow : ∀ w ∈ fWorlds, w.2.allRefsLt st2.mgr.length = true ∧
            (∃ h : IsValidMgr st2.mgr, IsOrderedBDD st2.mgr h st2.nextVar w.2) ∧
            (∀ v, OnlyUsesProbRange st1.nextVar st2.nextVar st2 v w.2) := by
          intro w hw
          have ⟨hrefw, hordw, honlyw⟩ := hwf2' w hw
          refine ⟨hrefw, hordw, fun v α₁' α₂' hagree ↦ honlyw v α₁' α₂' fun u hu1 hu2 hx ↦
            hagree u (le_trans hext1Cur.nextVar_le hu1) hu2 hx⟩
        have hinner := hinner_fold st1 st2 hinv1' hinv2' hext12 hext1'.nextVar_le
          w1.2 hw1_ref hw1_ord hw1_only fWorlds hws2_narrow [] st2 hinv2'
          (compileStateExt_refl st2) rfl (fun _ hw ↦ by simp at hw)
        set mapped := (fWorlds.foldl (innerStep w1.2) ([], st2)).1
        set st3 := (fWorlds.foldl (innerStep w1.2) ([], st2)).2
        rcases hinner with ⟨hinv3, hext23, _, hmapped_wf, hmapped_w⟩
        have hextCur3 := compileStateExt_trans hextCur2' hext23
        have hext13 := compileStateExt_trans hext1Cur hextCur3
        have hacc3_wf : ∀ w ∈ acc0 ++ mapped, w.2.allRefsLt st3.mgr.length = true ∧
            (∃ h : IsValidMgr st3.mgr, IsOrderedBDD st3.mgr h st3.nextVar w.2) ∧
            (∀ v, OnlyUsesProbRange st.nextVar st3.nextVar st3 v w.2) := by
          intro w hw
          rcases List.mem_append.mp hw with hw_acc | hw_map
          · have ⟨href0, ⟨hm0, hord0⟩, honly0⟩ := hacc0_wf w hw_acc
            have hord3 : IsOrderedBDD st3.mgr hinv3.validMgr st3.nextVar w.2 :=
              isOrderedBDD_of_isOrderedAbove
                (isOrderedAbove_mono (le_refl _) hextCur3.nextVar_le
                  (hextCur3.ord_eq hinvCur.validMgr 0 stCur.nextVar w.2
                    (isOrderedAbove_of_isOrderedBDD hord0)))
            refine ⟨BDD.allRefsLt_mono hextCur3.mgr_le href0, ⟨hinv3.validMgr, hord3⟩,
              fun v α₁' α₂' hagree ↦ ?_⟩
            exact onlyUsesProbRange_of_ext hinvCur hextCur3 (le_refl _) v href0
              (isOrderedAbove_of_isOrderedBDD hord0)
              (honly0 v) α₁' α₂' fun u hu1 hu2 hx ↦
                hagree u hu1 (lt_of_lt_of_le hu2 hextCur3.nextVar_le) hx
          · exact hmapped_wf w hw_map
        have hrec := ih (fun w hw ↦ hws1 w (List.mem_cons_of_mem _ hw)) hf_sound
          (acc0 ++ mapped) st3 hinv3 hext13 hacc3_wf
        rcases hrec with ⟨hinvFin, hext3Fin, hwfFin, hwFin⟩
        have hstep_eq : outerStep f₁ (acc0, stCur) w1 = (acc0 ++ mapped, st3) := rfl
        rw [List.foldl_cons, hstep_eq]
        refine ⟨hinvFin, compileStateExt_trans hextCur3 hext3Fin, hwfFin, fun v x ↦ ?_⟩
        rw [hwFin v x]
        have h_split_acc : worldsWeight st3 (acc0 ++ mapped) v x =
            worldsWeight stCur acc0 v x + worldsWeight st3 mapped v x := by
          rw [worldsWeight_def, worldsWeight_def, worldsWeight_def,
            List.filter_append, List.map_append, List.sum_append]
          congr 1
          congr 1
          refine List.map_congr_left fun w hw ↦ ?_
          have hw_mem := List.mem_of_mem_filter hw
          have ⟨href0, ⟨hm0, hord0⟩, _⟩ := hacc0_wf w hw_mem
          exact wmc_eq_of_ext hinvCur hextCur3 hinv3 href0 hord0 v
        have h_map_val : worldsWeight st3 mapped v x =
            wmc (inducedRealWeights st1 v) st1.mgr w1.2 *
              massOfImp (f₁ w1.1) (fun n ↦ v (applyTagPrefix tagPrefix n)) x := by
          have hw3 := hmapped_w v x
          rw [worldsWeight_nil, zero_add] at hw3
          have hs2 := hsound2 v x
          rw [worldsWeight_def] at hs2
          rw [← hs2]
          exact hw3
        rw [h_split_acc, h_map_val, List.map_cons, List.sum_cons]
        ring
    have hfin := houter_fold f mWorlds hwf1 (fun a s hs ↦ ihf a tagPrefix s hs) [] st1 hinv1'
      (compileStateExt_refl st1) (fun _ hw ↦ by simp at hw)
    rcases hfin with ⟨hinvFin, hext1Fin, hwfFin, hwFin⟩
    rw [compileImp_impBind]
    have hfold_outer_eq : (compileImp tagPrefix st m).1.foldl
        (fun (acc, stCur) (a, g1) ↦
          let (fWorlds, st2) := compileImp tagPrefix stCur (f a)
          let (mapped, st3) := fWorlds.foldl (fun (acc2, stInner) (b, g2) ↦
            let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
            (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
            ([], st2)
          (acc ++ mapped, st3)) ([], (compileImp tagPrefix st m).2) =
        mWorlds.foldl (outerStep f) ([], st1) := rfl
    change CompileStateInv _ ∧ CompileStateExt st _ ∧ _
    rw [hfold_outer_eq]
    refine ⟨hinvFin, compileStateExt_trans hext1' hext1Fin, hwfFin, fun v x ↦ ?_⟩
    rw [hwFin v x, worldsWeight_nil, zero_add, massOfImp_bind hmerge m f]
    classical
    have h_group_eq : ∀ a,
        ((mWorlds.map (fun w1 ↦ (w1.1, wmc (inducedRealWeights st1 v) st1.mgr w1.2))).filter
          (fun p ↦ decide (p.1 = a)) |>.map Prod.snd).sum =
        (((weightedOutcomes m fun n ↦ v (applyTagPrefix tagPrefix n)).filter
          (fun p ↦ decide (p.1 = a))).map Prod.snd).sum := by
      intro a
      have hs1 := hsound1 v a
      rw [worldsWeight_def, massOfImp_def] at hs1
      rw [← hs1, List.filter_map, List.map_map]
      rfl
    have hfin_eq := sum_mul_eq_of_group_sum_eq
      (xs := mWorlds.map fun w1 ↦ (w1.1, wmc (inducedRealWeights st1 v) st1.mgr w1.2))
      (ys := weightedOutcomes m fun n ↦ v (applyTagPrefix tagPrefix n))
      (fun a ↦ massOfImp (f a) (fun n ↦ v (applyTagPrefix tagPrefix n)) x) h_group_eq
    simpa [List.map_map, Function.comp_def] using hfin_eq

/-- Top-level compiler invariant and soundness theorem (`§4.1`, `§4.2`):
compiling any program `m : Imp g α` from `st` preserves `CompileStateInv`, produces well-formed
ordered BDD worlds (`IsOrderedBDD`), and equates the weighted model count sum over compiled
worlds with `massOfImp`. -/
theorem compileImp_sound {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) (tagPrefix : Option KnightName) {st : CompileState}
    (hinv : CompileStateInv st) (v : KnightValuation) (a : α) :
    let (worlds, st') := compileImp tagPrefix st m
    worldsWeight st' worlds v a = massOfImp m (fun n ↦ v (applyTagPrefix tagPrefix n)) a :=
  (compileImp_sound_aux m tagPrefix st hinv).2.2.2 v a

/-- Soundness of top-level `compile` (`§4.1`, `§4.2`): for any `m : Imp g α`, valuation `v`,
and outcome `a`, the weighted model count over compiled worlds equals the denotational
unnormalized mass `massOfImp m v a`. -/
theorem compile_sound {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) (v : KnightValuation) (a : α) :
    let (worlds, st') := compile m
    worldsWeight st' worlds v a = massOfImp m v a := by
  have hs := compileImp_sound m none initCompileState_inv v a
  simpa [compile_def, applyTagPrefix_none] using hs

/-- Every BDD world guard emitted by `compile m` is well-formed and ordered under the final
compiler manager `st'.mgr`. -/
theorem compile_isOrderedBDD {α : Type} {g : List KnightName} (m : Imp g α) :
    let (worlds, st') := compile m
    CompileStateInv st' ∧
      ∀ w ∈ worlds, w.2.allRefsLt st'.mgr.length = true ∧
        ∃ h : IsValidMgr st'.mgr, IsOrderedBDD st'.mgr h st'.nextVar w.2 := by
  have h := compileImp_sound_aux m none initCompileState initCompileState_inv
  rw [compile_def]
  exact ⟨h.1, fun w hw ↦ ⟨(h.2.2.1 w hw).1, (h.2.2.1 w hw).2.1⟩⟩

end Papers.arxiv_2607_20801
