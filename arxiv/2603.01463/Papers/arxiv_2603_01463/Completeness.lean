module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Norman, Jeremy Avigad, "Implementing
   Dependent Type Theory Inhabitation and Unification", arXiv:2603.01463,
   https://arxiv.org/abs/2603.01463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01463.CompletenessMeasures
import Mathlib.Algebra.Order.Field.Rat

/-!
# Completeness of Canonical-min Search for Inhabitation and Unification

Formalizes the completeness theorems for Canonical-min's depth-first search (`dfs`) and
iterative-deepening depth-first search (`iddfs`) on dependent type theory inhabitation and
unification (`main.tex:71, 86, 398-536, 566, 610`).

## Main definitions

- `Papers.arxiv_2603_01463.AllActiveConstraintsValidForTree`: universal validity of active
  postponed constraints across all extensions realizing a target syntax tree `τ`.

## Main results

- `Papers.arxiv_2603_01463.collectDfsAux_complete_core`,
  `Papers.arxiv_2603_01463.collectIddfs_complete_core`: general completeness of `dfs` and
  `iddfs` for any `ValidHeuristic`.
- `Papers.arxiv_2603_01463.dfs_inhabitation_complete`,
  `Papers.arxiv_2603_01463.iddfs_inhabitation_complete`,
  `Papers.arxiv_2603_01463.canonicalMin_inhabitation_complete`: inhabitation completeness.
- `Papers.arxiv_2603_01463.dfs_unification_complete`,
  `Papers.arxiv_2603_01463.iddfs_unification_complete`,
  `Papers.arxiv_2603_01463.canonicalMin_unification_complete`: unification completeness.
-/

public section

namespace Papers.arxiv_2603_01463

/-! ### Universal Constraint Validity for a Target Syntax Tree -/

/-- Every active postponed constraint at every unassigned metavariable reachable from `root` in
state `s` is monotonically valid under every extension `ρ_ext` realizing `τ`. -/
def AllActiveConstraintsValidForTree (root : MVar) (s : CanonicalState) (τ : SyntaxTree) : Prop :=
  ∀ ρ_ext, Env.Extends s.assignments ρ_ext → Env.Realizes ρ_ext root τ →
    ∀ m, MVar.Reachable s.assignments root m → Env.lookup s.assignments m = none →
      ∀ c ∈ s.constraints[m.id]?.getD #[], Constraint.ValidUnder ρ_ext c

private theorem allActiveValid_extend {root : MVar} {pos : Nat} {s : CanonicalState} {k : Nat}
    {τ : SyntaxTree}
    (hInv : SearchStateInv root pos s)
    (hValid : AllActiveConstraintsValidForTree root s τ) :
    AllActiveConstraintsValidForTree root
      { assignments := s.assignments ++ Array.replicate k none
        constraints := s.constraints ++ Array.replicate k #[] } τ := by
  intro ρ_ext hExt hReal m hm hnone c hc
  have hextK : Env.Extends s.assignments (s.assignments ++ Array.replicate k none) :=
    Env.extends_append_replicate_none s.assignments k
  have hmOld : MVar.Reachable s.assignments root m := by
    clear hnone hc hValid hReal hExt
    induction hm with
    | refl => exact .refl
    | @child y w a hy ha hw ih =>
      have hyLt : y.id < s.assignments.size :=
        Nat.lt_of_lt_of_le (hInv.mono.1 y ih) hInv.pos_le
      have hlook : Env.lookup (s.assignments ++ Array.replicate k none) y =
          Env.lookup s.assignments y := by
        rw [Env.lookup_eq_lookupId, Env.lookup_eq_lookupId, Env.lookupId_append_left hyLt]
      rw [hlook] at ha
      exact .child ih ha hw
  have hmLt : m.id < s.assignments.size :=
    Nat.lt_of_lt_of_le (hInv.mono.1 m hmOld) hInv.pos_le
  have hmConsLt : m.id < s.constraints.size := hInv.size_eq ▸ hmLt
  have hnoneOld : Env.lookup s.assignments m = none := by
    rw [Env.lookup_eq_lookupId, ← Env.lookupId_append_left hmLt, ← Env.lookup_eq_lookupId]
    exact hnone
  have hcOld : c ∈ s.constraints[m.id]?.getD #[] := by
    rw [Array.getElem?_append_left hmConsLt] at hc
    exact hc
  exact hValid ρ_ext (hextK.trans hExt) hReal m hmOld hnoneOld c hcOld

private theorem allActiveValid_push_init {root : MVar} {pos : Nat} {s₀ : CanonicalState}
    {initCs : Array Constraint} {τ : SyntaxTree}
    (hInv₀ : SearchStateInv root pos s₀)
    (hEmpty : ∀ j < s₀.constraints.size, s₀.constraints[j]? = some #[])
    (hValidInit : ∀ ρ_ext, Env.Extends s₀.assignments ρ_ext → Env.Realizes ρ_ext root τ →
      ∀ c ∈ initCs, Constraint.ValidUnder ρ_ext c) :
    AllActiveConstraintsValidForTree root
      { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } τ := by
  intro ρ_ext hExt hReal m hm _ c hc
  have hmLt : m.id < s₀.constraints.size :=
    hInv₀.size_eq ▸ Nat.lt_of_lt_of_le (hInv₀.mono.1 m hm) hInv₀.pos_le
  have hget : s₀.constraints[m.id]? = some #[] := hEmpty m.id hmLt
  rw [mem_processList_push_iff hget] at hc
  rcases hc with hEmp | ⟨hIn, _⟩
  · simp at hEmp
  · exact hValidInit ρ_ext hExt hReal c (Array.mem_toList_iff.mp hIn)

private theorem runConstraints_validUnder {cs : Array Constraint} {ρ ρ_ext : Env}
    (hExt : Env.Extends ρ ρ_ext)
    (hcs : ∀ c ∈ cs, (Env.lookup ρ c.stuck).isSome ∧ Constraint.ValidUnder ρ_ext c) :
    ∃ res, runConstraints cs ρ = some res ∧
      ∀ c' ∈ res, Constraint.ValidUnder ρ_ext c' := by
  have hall : ∀ c ∈ cs, ∃ out, c.continuation ρ = some out := by
    intro c hc
    have ⟨hsome, hv⟩ := hcs c hc
    rcases hv.run_of_extends hExt hsome with ⟨out, hout, _⟩
    exact ⟨out, hout⟩
  rcases runConstraints_complete hall with ⟨res, hrun⟩
  refine ⟨res, hrun, fun c' hc' ↦ ?_⟩
  rcases (runConstraints_sound hrun).2 c' hc' with ⟨c, hcIn, out, hcont, hc'Out⟩
  have ⟨hsome, hv⟩ := hcs c hcIn
  rcases hv.run_of_extends hExt hsome with ⟨out', hcont', hsub'⟩
  rw [hcont] at hcont'
  injection hcont' with hEq
  subst hEq
  exact (hsub' c' hc'Out).2

/-! ### Core Completeness of `collectDfsAux` and `collectIddfs` -/

/-- Core completeness theorem for `collectDfsAux`: given sufficient recursion depth, capacity, and
entropy budget, `collectDfsAux` finds an environment realizing any valid well-scoped target syntax
tree `τ`. -/
theorem collectDfsAux_complete_core {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) (root : MVar) (τ : SyntaxTree) :
    ∀ (depth : Nat) (entropy : ℚ) (pos : Nat) (sols : Array Env) (s : CanonicalState),
      SearchStateInv root pos s →
      Env.PartialMatches s.assignments root τ →
      AllActiveConstraintsValidForTree root s τ →
      unassignedCount s.assignments root τ + 1 ≤ depth →
      pos + unallocatedCount s.assignments root τ ≤ s.assignments.size →
      predBound τ * (remainingEntropy s.assignments root τ : ℚ) ≤ entropy →
      ∃ ρ ∈ ((collectDfsAux select root depth entropy pos sols).run s).1,
        Env.Extends s.assignments ρ ∧ Env.Realizes ρ root τ
  | 0, _, _, _, _, _, _, _, hDepth, _, _ => by omega
  | depth + 1, entropy, pos, sols, s, hInv, hpm, hValid, hDepth, hCap, hEnt => by
    have hmonoSz : Env.StrictlyMonotoneIds s.assignments s.assignments.size root :=
      hInv.mono.mono hInv.pos_le
    have hPres := hSel.preserves_state root s
    cases hselRun : (select root).run s with
    | mk selRes s1 =>
      rw [hselRun] at hPres
      dsimp only at hPres
      rcases hPres.symm with rfl
      rcases selRes with ⟨opt, predicted⟩
      cases opt with
      | none =>
        rw [collectDfsAux_succ_none_run select root depth entropy pos sols s s predicted hselRun]
        have hAll : MVar.AllAssigned s.assignments root :=
          hSel.none_implies_allAssigned root s hmonoSz (by rw [hselRun])
        exact ⟨s.assignments, Array.mem_push_self, Env.Extends.refl _,
          hpm.realizes_of_allAssigned hAll⟩
      | some p =>
        rcases p with ⟨mvar, isR⟩
        have ⟨hreach, hnone⟩ := hSel.some_spec root s mvar isR hmonoSz (by rw [hselRun])
        have hPredLe : predicted ≤ predBound τ := by
          have := hSel.pred_le root s τ hpm
          rw [hselRun] at this
          exact this
        have hRemGeOne : (1 : ℚ) ≤ (remainingEntropy s.assignments root τ : ℚ) := by
          have hpos := remainingEntropy_pos s.assignments root τ
          exact_mod_cast hpos
        have hNotLt : ¬(entropy < predicted) := by
          have hPBPos : (0 : ℚ) < predBound τ := hSel.predBound_pos τ
          have hLe1 : predicted ≤ predBound τ * (remainingEntropy s.assignments root τ : ℚ) := by
            calc predicted ≤ predBound τ := hPredLe
              _ = predBound τ * 1 := (mul_one _).symm
              _ ≤ predBound τ * (remainingEntropy s.assignments root τ : ℚ) :=
                mul_le_mul_of_nonneg_left hRemGeOne (le_of_lt hPBPos)
          exact not_lt.mpr (le_trans hLe1 hEnt)
        rcases partialMatches_exists_subtree hpm hreach hnone with ⟨sub, hsub, hwsSub⟩
        cases sub with
        | node d idx tArgs =>
          cases hwsSub with
          | @node _ _ _ _ bt ht hbt hht hszT hargsWs =>
            have hwsNode : (SyntaxTree.node d idx tArgs).WellScoped mvar.lctx :=
              .node hbt hht hszT hargsWs
            let assn : Assignment :=
              { debruijn := d, index := idx, args := mkChildMVars mvar pos ht }
            let ρStep : Env := s.assignments.setIfInBounds mvar.id (some assn)
            have hStepPM :=
              partialMatches_assign_step hInv.mono hInv.pos_le hInv.id_inj hInv.tree
                hInv.fresh_lookupId hreach hnone hbt hht hszT hwsNode .refl hpm hsub
            dsimp only at hStepPM
            have hArgsSz : assn.args.size = ht.inputs.size := mkChildMVars_size mvar pos ht
            have hUnallocStep :
                unallocatedCount ρStep root τ + ht.inputs.size =
                  unallocatedCount s.assignments root τ := by
              have h := hStepPM.2.2.1
              rw [mkChildMVars_size] at h
              exact h
            have hCapAssn : pos + ht.inputs.size ≤ s.assignments.size := by omega
            have hCand : assn ∈ domainCandidates mvar pos s.assignments.size :=
              (mem_domainCandidates_iff mvar pos s.assignments.size assn).mpr
                ⟨bt, ht, hbt, hht, hCapAssn, rfl⟩
            have hStepMono :=
              strictlyMonotoneIds_assign_candidate hInv.mono hInv.pos_le hInv.fresh_lookupId
                hreach hCand
            dsimp only at hStepMono
            have hIdInjStep : ∀ m₁ m₂, MVar.Reachable ρStep root m₁ → MVar.Reachable ρStep root m₂ →
                m₁.id = m₂.id → m₁ = m₂ := by
              have hRC := reachable_assign_candidate hInv.mono hInv.pos_le hInv.fresh_lookupId
                hreach hCand
              intro m₁ m₂ h1 h2 hid
              rcases hRC m₁ h1 with h1O | ⟨h1N, _⟩ <;> rcases hRC m₂ h2 with h2O | ⟨h2N, _⟩
              · exact hInv.id_inj m₁ m₂ h1O h2O hid
              · have := hInv.mono.1 m₁ h1O
                rcases mkChildMVars_mem h2N with ⟨k, _, _, _, rfl⟩
                change m₁.id = pos + k at hid; omega
              · have := hInv.mono.1 m₂ h2O
                rcases mkChildMVars_mem h1N with ⟨k, _, _, _, rfl⟩
                change pos + k = m₂.id at hid; omega
              · rcases mkChildMVars_mem h1N with ⟨k₁, _, inp₁, hi₁, rfl⟩
                rcases mkChildMVars_mem h2N with ⟨k₂, _, inp₂, hi₂, rfl⟩
                change pos + k₁ = pos + k₂ at hid
                have hkEq : k₁ = k₂ := by omega
                subst hkEq
                rw [hi₁] at hi₂; injection hi₂ with e; subst e; rfl
            have hTreeStep : TreeUnique ρStep root := by
              have hRC := reachable_assign_candidate hInv.mono hInv.pos_le hInv.fresh_lookupId
                hreach hCand
              have hmvarLtSz : mvar.id < s.assignments.size :=
                Nat.lt_of_lt_of_le (hInv.mono.1 mvar hreach) hInv.pos_le
              refine ⟨?_, ?_, ?_⟩
              · intro m a hm ha i j c₁ c₂ hc₁ hc₂ hid
                rcases hRC m hm with hmO | ⟨_, hmN⟩
                · by_cases hmid : m.id = mvar.id
                  · have hlook : Env.lookup ρStep m = some assn := by
                      rw [Env.lookup_eq_lookupId, hmid]
                      exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
                    rw [hlook] at ha; injection ha with e; subst e
                    simp only [assn, mkChildMVars_getElem?] at hc₁ hc₂
                    cases hi₁ : ht.inputs[i]? with
                    | none => rw [hi₁] at hc₁; cases hc₁
                    | some inp₁ =>
                      cases hi₂ : ht.inputs[j]? with
                      | none => rw [hi₂] at hc₂; cases hc₂
                      | some inp₂ =>
                        rw [hi₁] at hc₁; rw [hi₂] at hc₂
                        simp only [Option.map_some, Option.some.injEq] at hc₁ hc₂
                        subst hc₁; subst hc₂
                        change pos + i = pos + j at hid; omega
                  · have haO : Env.lookup s.assignments m = some a := by
                      rw [Env.lookup_eq_lookupId] at ha ⊢
                      rw [← Env.lookupId_setIfInBounds_ne hmid (some assn), ha]
                    exact hInv.tree.args_nodup m a hmO haO i j c₁ c₂ hc₁ hc₂ hid
                · rw [hmN] at ha; cases ha
              · intro m₁ m₂ a₁ a₂ c h1 h2 ha1 ha2 hc1 hc2
                rcases hRC m₁ h1 with h1O | ⟨_, h1N⟩
                · rcases hRC m₂ h2 with h2O | ⟨_, h2N⟩
                  · by_cases h1m : m₁.id = mvar.id
                    · have := hInv.id_inj m₁ mvar h1O hreach h1m; subst this
                      have hlook1 : Env.lookup ρStep m₁ = some assn := by
                        rw [Env.lookup_eq_lookupId]
                        exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
                      rw [hlook1] at ha1; injection ha1 with e; subst e
                      by_cases h2m : m₂.id = m₁.id
                      · exact (hInv.id_inj m₂ m₁ h2O hreach h2m).symm
                      · have ha2O : Env.lookup s.assignments m₂ = some a₂ := by
                          rw [Env.lookup_eq_lookupId] at ha2 ⊢
                          rw [← Env.lookupId_setIfInBounds_ne h2m (some assn), ha2]
                        have hcLt := hInv.mono.1 c (.child h2O ha2O hc2)
                        rcases mkChildMVars_mem hc1 with ⟨k, _, _, _, rfl⟩
                        change pos + k < pos at hcLt; omega
                    · have ha1O : Env.lookup s.assignments m₁ = some a₁ := by
                        rw [Env.lookup_eq_lookupId] at ha1 ⊢
                        rw [← Env.lookupId_setIfInBounds_ne h1m (some assn), ha1]
                      by_cases h2m : m₂.id = mvar.id
                      · have := hInv.id_inj m₂ mvar h2O hreach h2m; subst this
                        have hlook2 : Env.lookup ρStep m₂ = some assn := by
                          rw [Env.lookup_eq_lookupId]
                          exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
                        rw [hlook2] at ha2; injection ha2 with e; subst e
                        have hcLt := hInv.mono.1 c (.child h1O ha1O hc1)
                        rcases mkChildMVars_mem hc2 with ⟨k, _, _, _, rfl⟩
                        change pos + k < pos at hcLt; omega
                      · have ha2O : Env.lookup s.assignments m₂ = some a₂ := by
                          rw [Env.lookup_eq_lookupId] at ha2 ⊢
                          rw [← Env.lookupId_setIfInBounds_ne h2m (some assn), ha2]
                        exact hInv.tree.parent_unique m₁ m₂ a₁ a₂ c h1O h2O ha1O ha2O hc1 hc2
                  · rw [h2N] at ha2; cases ha2
                · rw [h1N] at ha1; cases ha1
              · intro m a hm ha hrootIn
                rcases hRC m hm with hmO | ⟨_, hmN⟩
                · by_cases hmid : m.id = mvar.id
                  · have hlook : Env.lookup ρStep m = some assn := by
                      rw [Env.lookup_eq_lookupId, hmid]
                      exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
                    rw [hlook] at ha; injection ha with e; subst e
                    have hrootLt := hInv.mono.1 root .refl
                    rcases mkChildMVars_mem hrootIn with ⟨k, _, _, _, hEq⟩
                    have hIdEq : root.id = pos + k := congrArg MVar.id hEq
                    omega
                  · have haO : Env.lookup s.assignments m = some a := by
                      rw [Env.lookup_eq_lookupId] at ha ⊢
                      rw [← Env.lookupId_setIfInBounds_ne hmid (some assn), ha]
                    exact hInv.tree.root_no_parent m a hmO haO hrootIn
                · rw [hmN] at ha; cases ha
            rcases exists_realizing_extension_aux hStepMono.2.2 hStepMono.1 hIdInjStep hTreeStep
              hStepPM.1 .refl ρStep (Nat.le_refl _) (fun _ _ ↦ rfl) with
              ⟨ρWitness, _, hExtWit, hRealWit, _⟩
            have hExtStep : Env.Extends s.assignments ρStep :=
              Env.extends_setIfInBounds_of_none hnone
            have hRunSome : ∃ newCs,
                runConstraints (s.constraints[mvar.id]?.getD #[]) ρStep = some newCs := by
              have hmvarLtSz : mvar.id < s.assignments.size :=
                Nat.lt_of_lt_of_le (hInv.mono.1 mvar hreach) hInv.pos_le
              rcases runConstraints_validUnder hExtWit (cs := s.constraints[mvar.id]?.getD #[])
                (fun c hc ↦ by
                  have ⟨hst, _⟩ := hInv.buckets_ok mvar hreach hnone c hc
                  refine ⟨?_,
                    hValid ρWitness (hExtStep.trans hExtWit) hRealWit mvar hreach hnone c hc⟩
                  rw [hst, Env.lookup_eq_lookupId, Env.lookupId_setIfInBounds_self hmvarLtSz]
                  rfl) with ⟨newCs, hRun, _⟩
              exact ⟨newCs, hRun⟩
            rcases hRunSome with ⟨newCs, hRunCs⟩
            have hdomSpec := mvar_domain_spec mvar pos s
            cases hdomRun : (mvar.domain pos).run s with
            | mk dom sDom =>
              rw [hdomRun] at hdomSpec
              dsimp only at hdomSpec
              rcases hdomSpec with ⟨hDomCons, hDomSz, hDomNe, hDomLe, hDomMem⟩
              have hInDom : (assn, newCs) ∈ dom := (hDomMem assn newCs).mpr ⟨hCand, hRunCs⟩
              have hDomPos : 0 < dom.size := by
                rcases Array.getElem_of_mem hInDom with ⟨i, hi, _⟩
                omega
              have hDomLeMax : dom.size ≤ max 1 (lctxSlots mvar.lctx) :=
                Nat.le_trans hDomLe (Nat.le_max_right 1 _)
              have hEntNext :
                  predBound τ * (remainingEntropy ρStep root τ : ℚ) ≤
                    entropy / (dom.size : ℚ) := by
                have hDomQPos : (0 : ℚ) < (dom.size : ℚ) := by exact_mod_cast hDomPos
                have hDomQLe : (dom.size : ℚ) ≤ ((max 1 (lctxSlots mvar.lctx) : Nat) : ℚ) := by
                  exact_mod_cast hDomLeMax
                rw [le_div_iff₀ hDomQPos]
                calc predBound τ * (remainingEntropy ρStep root τ : ℚ) * (dom.size : ℚ)
                    ≤ predBound τ * (remainingEntropy ρStep root τ : ℚ) *
                        ((max 1 (lctxSlots mvar.lctx) : Nat) : ℚ) :=
                      mul_le_mul_of_nonneg_left hDomQLe
                        (mul_nonneg (le_of_lt (hSel.predBound_pos τ)) (Nat.cast_nonneg _))
                  _ = predBound τ *
                        ((max 1 (lctxSlots mvar.lctx) *
                          remainingEntropy ρStep root τ : Nat) : ℚ) := by
                      rw [Nat.cast_mul, mul_comm ((max 1 (lctxSlots mvar.lctx) : Nat) : ℚ),
                        mul_assoc]
                  _ = predBound τ * (remainingEntropy s.assignments root τ : ℚ) := by
                      rw [hStepPM.2.2.2]
                  _ ≤ entropy := hEnt
              have hLoop : ∀ (l : List (Assignment × Array Constraint)) (acc : Array Env)
                  (st : CanonicalState),
                  (∀ x ∈ l, x ∈ dom) →
                  st.constraints = s.constraints →
                  st.assignments.size = s.assignments.size →
                  (∀ j, j ≠ mvar.id →
                    Env.lookupId st.assignments j = Env.lookupId s.assignments j) →
                  ((assn, newCs) ∈ l ∨
                    ∃ ρ ∈ acc, Env.Extends s.assignments ρ ∧ Env.Realizes ρ root τ) →
                  ∃ ρ ∈ ((collectDfsLoop (collectDfsAux select root depth)
                      entropy pos dom.size mvar l acc).run st).1,
                    Env.Extends s.assignments ρ ∧ Env.Realizes ρ root τ := by
                intro l
                induction l with
                | nil =>
                  intro acc st _ _ _ _ hOr
                  rcases hOr with hIn | hFound
                  · simp at hIn
                  · exact hFound
                | cons pair rest ih =>
                  rcases pair with ⟨a1, cs1⟩
                  intro acc st hlMem hstCons hstSz hstNe hOr
                  let stPush : CanonicalState :=
                    { assignments := st.assignments.setIfInBounds mvar.id (some a1)
                      constraints := processList (·.push ·) cs1.toList st.constraints }
                  have hAssignEq :
                      stPush.assignments = s.assignments.setIfInBounds mvar.id (some a1) := by
                    apply Array.ext'
                    apply List.ext_getElem?
                    intro j
                    simp only [Array.getElem?_toList, stPush]
                    by_cases hjlt : j < s.assignments.size
                    · have hjltSt : j < st.assignments.size := hstSz ▸ hjlt
                      by_cases hjm : j = mvar.id
                      · subst hjm; simp [hjlt, hjltSt]
                      · have h1 := Env.lookupId_setIfInBounds_ne hjm (ρ := st.assignments) (some a1)
                        have h2 := Env.lookupId_setIfInBounds_ne hjm (ρ := s.assignments) (some a1)
                        have hEqId := h1.trans ((hstNe j hjm).trans h2.symm)
                        cases hg1 : (st.assignments.setIfInBounds mvar.id (some a1))[j]? with
                        | none =>
                          have := Array.getElem?_eq_none_iff.mp hg1
                          rw [Array.size_setIfInBounds, hstSz] at this; omega
                        | some o1 =>
                          cases hg2 : (s.assignments.setIfInBounds mvar.id (some a1))[j]? with
                          | none =>
                            have := Array.getElem?_eq_none_iff.mp hg2
                            rw [Array.size_setIfInBounds] at this; omega
                          | some o2 =>
                            rw [Env.lookupId_of_getElem? hg1, Env.lookupId_of_getElem? hg2] at hEqId
                            rw [hEqId]
                    · have h1 : (st.assignments.setIfInBounds mvar.id (some a1))[j]? = none := by
                        apply Array.getElem?_eq_none
                        rw [Array.size_setIfInBounds, hstSz]; omega
                      have h2 : (s.assignments.setIfInBounds mvar.id (some a1))[j]? = none := by
                        apply Array.getElem?_eq_none
                        rw [Array.size_setIfInBounds]; omega
                      rw [h1, h2]
                  have hStPushEq : stPush =
                      { assignments := s.assignments.setIfInBounds mvar.id (some a1)
                        constraints := processList (·.push ·) cs1.toList s.constraints } :=
                    CanonicalState.ext hAssignEq
                      (congrArg (processList (·.push ·) cs1.toList) hstCons)
                  have ⟨hCand1, hRun1⟩ :=
                    (hDomMem a1 cs1).mp (hlMem (a1, cs1) List.mem_cons_self)
                  have hInvPush1 : SearchStateInv root (pos + a1.args.size) stPush :=
                    hStPushEq ▸ searchStateInv_step hInv hreach hnone hCand1 hRun1
                  have hPresPush := collectDfsAux_preserves_state hSel root depth
                    (entropy / (dom.size : ℚ)) (pos + a1.args.size) acc stPush
                    hInvPush1.pos_le hInvPush1.fresh_lookupId hInvPush1.mono
                  rw [collectDfsLoop_cons_run]
                  dsimp only
                  rw [show { assignments := st.assignments.setIfInBounds mvar.id (some a1)
                             constraints := processList (·.push ·) cs1.toList st.constraints } =
                      stPush from rfl]
                  cases hRecRun : (collectDfsAux select root depth (entropy / (dom.size : ℚ))
                      (pos + a1.args.size) acc).run stPush with
                  | mk acc1 st1 =>
                    rw [hRecRun] at hPresPush
                    dsimp only at hPresPush
                    rcases hPresPush with ⟨hst1Eq, extra1, hacc1Eq⟩
                    rcases hst1Eq with rfl
                    let stPop : CanonicalState :=
                      { stPush with
                        constraints :=
                          processList (fun arr _ ↦ arr.pop) cs1.toList stPush.constraints }
                    have hPopCons : stPop.constraints = s.constraints := by
                      simp only [stPop, stPush, processList_push_pop]; exact hstCons
                    have hPopSz : stPop.assignments.size = s.assignments.size := by
                      simp only [stPop, stPush, Array.size_setIfInBounds]; exact hstSz
                    have hPopNe : ∀ j, j ≠ mvar.id →
                        Env.lookupId stPop.assignments j = Env.lookupId s.assignments j := by
                      intro j hj
                      simp only [stPop, stPush]
                      exact (Env.lookupId_setIfInBounds_ne hj (some a1)).trans (hstNe j hj)
                    have hFoundOrRest : (assn, newCs) ∈ rest ∨
                        ∃ ρ ∈ acc1, Env.Extends s.assignments ρ ∧ Env.Realizes ρ root τ := by
                      rcases hOr with hMemL | ⟨ρ0, hρ0Acc, hExt0, hReal0⟩
                      · rcases List.mem_cons.mp hMemL with hEqPair | hInRest
                        · right
                          injection hEqPair with haEq hcsEq
                          subst haEq; subst hcsEq
                          have hValidPush : AllActiveConstraintsValidForTree root stPush τ := by
                            intro ρ_ext hExtP hRealP m hmP hnoneP c hcP
                            have hExtP' : Env.Extends ρStep ρ_ext := by
                              dsimp only [ρStep]; rw [← hAssignEq]; exact hExtP
                            have hExtOld : Env.Extends s.assignments ρ_ext :=
                              hExtStep.trans hExtP'
                            have hmLt : m.id < s.constraints.size :=
                              hInv.size_eq ▸ Nat.lt_of_lt_of_le (hInvPush1.mono.1 m hmP)
                                (by
                                  rw [← hAssignEq] at *
                                  simpa [stPush, hstSz] using hInvPush1.pos_le)
                            have hget : s.constraints[m.id]? = some s.constraints[m.id] :=
                              Array.getElem?_eq_getElem hmLt
                            rw [hStPushEq] at hcP
                            dsimp only at hcP
                            rw [mem_processList_push_iff hget] at hcP
                            rcases hcP with hOldC | ⟨hNewC, _⟩
                            · have hRC := reachable_assign_candidate hInv.mono hInv.pos_le
                                hInv.fresh_lookupId hreach hCand1
                              rcases hRC m (hAssignEq ▸ hmP) with hmOld | ⟨hmNew, _⟩
                              · have hneMvar : m.id ≠ mvar.id := by
                                  intro hEq
                                  have hmvarLtSz : mvar.id < s.assignments.size :=
                                    Nat.lt_of_lt_of_le (hInv.mono.1 mvar hreach) hInv.pos_le
                                  have hlook : Env.lookup stPush.assignments m = some assn := by
                                    rw [hAssignEq, Env.lookup_eq_lookupId, hEq]
                                    exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
                                  rw [hlook] at hnoneP; cases hnoneP
                                have hnoneOld : Env.lookup s.assignments m = none := by
                                  rw [hAssignEq, Env.lookup_eq_lookupId,
                                    Env.lookupId_setIfInBounds_ne hneMvar (some assn),
                                    ← Env.lookup_eq_lookupId] at hnoneP
                                  exact hnoneP
                                exact hValid ρ_ext hExtOld hRealP m hmOld hnoneOld c
                                  (by rw [hget]; exact hOldC)
                              · rcases mkChildMVars_mem hmNew with ⟨k, _, _, _, rfl⟩
                                have hltOld : pos + k < s.assignments.size :=
                                  hInv.size_eq.symm ▸ hmLt
                                have hEmp := (hInv.fresh (pos + k) (by omega) hltOld).2
                                change s.constraints[pos + k]? = some s.constraints[pos + k] at hget
                                rw [hget] at hEmp; injection hEmp with hEqArr
                                change c ∈ s.constraints[pos + k] at hOldC
                                rw [hEqArr] at hOldC; simp at hOldC
                            · have hmvarLtSz : mvar.id < s.assignments.size :=
                                Nat.lt_of_lt_of_le (hInv.mono.1 mvar hreach) hInv.pos_le
                              rcases runConstraints_validUnder hExtP'
                                (cs := s.constraints[mvar.id]?.getD #[])
                                (fun c0 hc0 ↦ by
                                  have ⟨hst0, _⟩ := hInv.buckets_ok mvar hreach hnone c0 hc0
                                  refine ⟨?_, hValid ρ_ext hExtOld hRealP mvar hreach hnone c0 hc0⟩
                                  rw [hst0, Env.lookup_eq_lookupId,
                                    Env.lookupId_setIfInBounds_self hmvarLtSz]; rfl) with
                                ⟨csOut, hRunOut, hValidOut⟩
                              rw [hRunCs] at hRunOut
                              injection hRunOut with hCsEq
                              subst hCsEq
                              exact hValidOut c (Array.mem_toList_iff.mp hNewC)
                          have hRecComp := collectDfsAux_complete_core hSel root τ depth
                            (entropy / (dom.size : ℚ)) (pos + assn.args.size) acc stPush hInvPush1
                            (hAssignEq.symm ▸ hStepPM.1) hValidPush
                            (by
                              rw [hAssignEq]
                              have hU : unassignedCount ρStep root τ + 1 =
                                  unassignedCount s.assignments root τ := hStepPM.2.1
                              change unassignedCount ρStep root τ + 1 ≤ depth
                              omega)
                            (by
                              rw [hAssignEq, Array.size_setIfInBounds]
                              change pos + assn.args.size + unallocatedCount ρStep root τ ≤
                                s.assignments.size
                              rw [hArgsSz]; omega)
                            (by rw [hAssignEq]; exact hEntNext)
                          rw [hRecRun] at hRecComp
                          rcases hRecComp with ⟨ρFound, hρFound, hExtFound, hRealFound⟩
                          have hExtFound' : Env.Extends ρStep ρFound := by
                            dsimp only [ρStep]; rw [← hAssignEq]; exact hExtFound
                          exact ⟨ρFound, hρFound, hExtStep.trans hExtFound', hRealFound⟩
                        · exact Or.inl hInRest
                      · exact Or.inr ⟨ρ0, hacc1Eq ▸ Array.mem_append.mpr (Or.inl hρ0Acc),
                          hExt0, hReal0⟩
                    exact ih acc1 stPop (fun x hx ↦ hlMem x (List.mem_cons_of_mem _ hx))
                      hPopCons hPopSz hPopNe hFoundOrRest
              have hLoopRes := hLoop dom.toList sols sDom
                (fun x hx ↦ Array.mem_toList_iff.mp hx) hDomCons hDomSz hDomNe
                (Or.inl (Array.mem_toList_iff.mpr hInDom))
              rw [collectDfsAux_succ_branch_run select root depth entropy pos sols s s sDom mvar
                isR predicted dom hselRun hNotLt hdomRun]
              cases hLR : (collectDfsLoop (collectDfsAux select root depth)
                  entropy pos dom.size mvar dom.toList sols).run sDom with
              | mk sols' st' =>
                rw [hLR] at hLoopRes
                exact hLoopRes

/-! ### Rational Budget Growth and Core Completeness of `collectIddfs` -/

private theorem exists_nat_ge_rat (q : ℚ) : ∃ n : Nat, q ≤ (n : ℚ) := by
  refine ⟨q.num.natAbs, ?_⟩
  have hdenPos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hdenGeOne : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hnumLe : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    cases q.num with
    | ofNat k => simp
    | negSucc k =>
      have hle0 : ((Int.negSucc k : ℤ) : ℚ) ≤ 0 := by
        rw [Int.negSucc_eq]
        push_cast
        exact neg_nonpos.mpr (add_nonneg (Nat.cast_nonneg k) (by decide))
      exact le_trans hle0 (Nat.cast_nonneg _)
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_le_iff₀ hdenPos]
  calc (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := hnumLe
    _ = (q.num.natAbs : ℚ) * 1 := (mul_one _).symm
    _ ≤ (q.num.natAbs : ℚ) * (q.den : ℚ) :=
      mul_le_mul_of_nonneg_left hdenGeOne (Nat.cast_nonneg _)

private theorem nat_le_three_pow : ∀ n : Nat, n ≤ 3 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_le_three_pow n
    have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    rw [Nat.pow_succ]
    omega

private theorem collectIddfsLoop_complete_at_step {select : MVar → CanonicalM Next}
    {predBound : SyntaxTree → ℚ} (hSel : ValidHeuristic select predBound) (root : MVar)
    (start : Nat) (τ : SyntaxTree) :
    ∀ (k : Nat) (entropy : ℚ) (acc : Array Env) (s : CanonicalState),
      SearchStateInv root start s →
      Env.PartialMatches s.assignments root τ →
      AllActiveConstraintsValidForTree root s τ →
      unassignedCount s.assignments root τ ≤ s.assignments.size + 4 * (k + 1) →
      start + unallocatedCount s.assignments root τ ≤ s.assignments.size + 4 * (k + 1) →
      predBound τ * (remainingEntropy s.assignments root τ : ℚ) ≤ entropy * (3 : ℚ) ^ k →
      ∃ ρ ∈ ((collectIddfsLoop select root start (k + 1) entropy acc).run s).1,
        Env.Extends s.assignments ρ ∧ Env.Realizes ρ root τ
  | 0, entropy, acc, s, hInv, hpm, hValid, hUnass, hUnalloc, hEnt => by
    rw [collectIddfsLoop_succ_run]
    dsimp only
    let sExt : CanonicalState :=
      { assignments := s.assignments ++ Array.replicate 4 none
        constraints := s.constraints ++ Array.replicate 4 #[] }
    have hInvExt := searchStateInv_extend 4 hInv
    have hPMExt := partialMatches_extend (k := 4) hInv.mono hInv.pos_le hpm
    have hValidExt := allActiveValid_extend (k := 4) hInv hValid
    have hSzExt : sExt.assignments.size = s.assignments.size + 4 := by simp [sExt]
    have hComp := collectDfsAux_complete_core hSel root τ (sExt.assignments.size + 1) entropy start
      acc sExt hInvExt hPMExt.1 hValidExt
      (by rw [hPMExt.2.1, hSzExt]; omega)
      (by rw [hPMExt.2.2.1, hSzExt]; omega)
      (by rw [hPMExt.2.2.2]; simpa using hEnt)
    cases hDfsRun : (collectDfsAux select root (sExt.assignments.size + 1) entropy start acc).run
        sExt with
    | mk acc1 s1 =>
      rw [hDfsRun] at hComp
      rcases hComp with ⟨ρ, hρ, hExt, hReal⟩
      exact ⟨ρ, hρ, (Env.extends_append_replicate_none s.assignments 4).trans hExt, hReal⟩
  | k + 1, entropy, acc, s, hInv, hpm, hValid, hUnass, hUnalloc, hEnt => by
    rw [collectIddfsLoop_succ_run]
    dsimp only
    let sExt : CanonicalState :=
      { assignments := s.assignments ++ Array.replicate 4 none
        constraints := s.constraints ++ Array.replicate 4 #[] }
    have hInvExt := searchStateInv_extend 4 hInv
    have hPMExt := partialMatches_extend (k := 4) hInv.mono hInv.pos_le hpm
    have hValidExt := allActiveValid_extend (k := 4) hInv hValid
    have hPres := collectDfsAux_preserves_state hSel root (sExt.assignments.size + 1) entropy start
      acc sExt hInvExt.pos_le hInvExt.fresh_lookupId hInvExt.mono
    cases hDfsRun : (collectDfsAux select root (sExt.assignments.size + 1) entropy start acc).run
        sExt with
    | mk acc1 s1 =>
      rw [hDfsRun] at hPres
      dsimp only at hPres
      rcases hPres.1 with rfl
      have hSzExt : sExt.assignments.size = s.assignments.size + 4 := by simp [sExt]
      have hRec := collectIddfsLoop_complete_at_step hSel root start τ k (entropy * 3) acc1 sExt
        hInvExt hPMExt.1 hValidExt
        (by rw [hPMExt.2.1, hSzExt]; omega)
        (by rw [hPMExt.2.2.1, hSzExt]; omega)
        (by
          rw [hPMExt.2.2.2]
          calc predBound τ * (remainingEntropy s.assignments root τ : ℚ)
              ≤ entropy * (3 : ℚ) ^ (k + 1) := hEnt
            _ = entropy * 3 * (3 : ℚ) ^ k := by rw [pow_succ', mul_assoc])
      rcases hRec with ⟨ρ, hρ, hExt, hReal⟩
      exact ⟨ρ, hρ, (Env.extends_append_replicate_none s.assignments 4).trans hExt, hReal⟩

/-- Core completeness theorem for `collectIddfs`: for any valid well-scoped target syntax tree
`τ`, there exists a finite iteration count `steps` at which `collectIddfs` finds a realizing
extension. -/
theorem collectIddfs_complete_core {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {root : MVar} {s : CanonicalState} {τ : SyntaxTree}
    (hInv : SearchStateInv root s.assignments.size s)
    (hpm : Env.PartialMatches s.assignments root τ)
    (hValid : AllActiveConstraintsValidForTree root s τ) :
    ∃ steps, ∃ ρ ∈ ((collectIddfs select root steps).run s).1,
      Env.Extends s.assignments ρ ∧ Env.Realizes ρ root τ := by
  rcases exists_nat_ge_rat (predBound τ * (remainingEntropy s.assignments root τ : ℚ)) with ⟨b, hb⟩
  let k : Nat := max b (max (unassignedCount s.assignments root τ)
    (unallocatedCount s.assignments root τ))
  refine ⟨k + 1, ?_⟩
  rw [collectIddfs_run]
  have hPow : (b : ℚ) ≤ (1000 : ℚ) * (3 : ℚ) ^ k := by
    have h1 : b ≤ k := le_max_left _ _
    have h2 : k ≤ 3 ^ k := nat_le_three_pow k
    have h3 : b ≤ 1000 * 3 ^ k := by omega
    exact_mod_cast h3
  exact collectIddfsLoop_complete_at_step hSel root s.assignments.size τ k 1000 #[] s hInv hpm
    hValid (by omega) (by omega) (le_trans hb hPow)

/-! ### Bisimulation Bridge and Main Completeness Theorems (`main.tex:71, 86, 566, 610`) -/

private theorem treeEq_of_closedOrReachable {ρ₀ ρ₁ ρ₂ : Env} {root : MVar} {τ : SyntaxTree}
    (hExt1 : Env.Extends ρ₀ ρ₁) (hExt2 : Env.Extends ρ₀ ρ₂)
    (hReal1 : Env.Realizes ρ₁ root τ) (hReal2 : Env.Realizes ρ₂ root τ) :
    ∀ m, MVar.ClosedOrReachable ρ₀ root m → Env.TreeEq ρ₁ ρ₂ m m := by
  intro m hm
  rcases hm with hAll | hReach
  · exact Env.TreeEq.of_allAssigned_eq (hAll.mono hExt1) fun m' hr ↦ by
      have hm'All : MVar.AllAssigned ρ₀ m' := by
        have hReach0 : MVar.Reachable ρ₀ m m' := by
          clear hExt2 hReal1 hReal2
          induction hr with
          | refl => exact .refl
          | @child y c a hy ha hc ihy =>
            have hyAll := MVar.AllAssigned.of_reachable hAll ihy
            cases hyAll with
            | node hassn _ =>
              have hEq : Env.lookup ρ₁ y = some _ := hExt1.lookup hassn
              rw [hEq] at ha; injection ha with e; subst e
              exact .child ihy hassn hc
        exact MVar.AllAssigned.of_reachable hAll hReach0
      cases hm'All with
      | node hassn _ => rw [hExt1.lookup hassn, hExt2.lookup hassn]
  · induction hReach with
    | refl => exact Env.TreeEq.of_realizes hReal1 hReal2
    | @child y c a hy ha hc ihy =>
      cases ihy with
      | @node _ _ a₁ a₂ h1 h2 _ _ _ hargs =>
        rw [hExt1.lookup ha] at h1; injection h1 with e1; subst e1
        rw [hExt2.lookup ha] at h2; injection h2 with e2; subst e2
        rcases Array.getElem_of_mem hc with ⟨i, hi, rfl⟩
        exact hargs i a.args[i] a.args[i]
          (Array.getElem?_eq_getElem hi) (Array.getElem?_eq_getElem hi)

private theorem eq_cs_of_judgment_eq {j : Option (Unit × Nat × Array Constraint)}
    {n₁ n₂ : Nat} {cs₁ cs₂ : Array Constraint}
    (h1 : j = some ((), n₁, cs₁)) (h2 : j = some ((), n₂, cs₂)) : cs₁ = cs₂ := by
  rw [h1] at h2
  injection h2 with hEq
  exact congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq

private theorem inhabitation_init_setup {fuel : Nat} {root : MVar} {es : List Block}
    {ty : Typ} {n₀ pos₀ : Nat} {s₀ : CanonicalState} {τ : SyntaxTree}
    (hInit : InitialInhabitationProblem root es ty n₀ pos₀ s₀)
    (hSol : ∃ ρ_sol, Env.Extends s₀.assignments ρ_sol ∧ Env.Realizes ρ_sol root τ ∧
      GroundCheckH ρ_sol fuel n₀ { mvar := root, es } ty) :
    ∃ n' initCs,
      checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments = some ((), n', initCs) ∧
      SearchStateInv root pos₀
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } ∧
      AllActiveConstraintsValidForTree root
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } τ := by
  rcases hSol with ⟨ρ_sol, hExtSol, hRealSol, hChkSol⟩
  have hTermIds : ({ mvar := root, es } : Term).BlockIdsLt n₀ := hInit.es_ids
  have hTermMVars : ({ mvar := root, es } : Term).AllMVars
      (MVar.ClosedOrReachable s₀.assignments root) := ⟨Or.inr .refl, hInit.es_mvars⟩
  rcases checkFuel_complete hChkSol hTermIds hInit.ty_ids hExtSol #[] with
    ⟨n', initCs, hJ', _, _⟩
  have hJ : checkFuel fuel { mvar := root, es } ty (n₀, #[]) s₀.assignments =
      some ((), n', initCs) := by simpa using hJ'
  have hLoc : ∀ c ∈ initCs, Env.lookup s₀.assignments c.stuck = none ∧
      MVar.Reachable s₀.assignments root c.stuck ∧ Constraint.Localized root s₀.assignments c :=
    checkFuel_localized fuel hTermMVars hInit.ty_mvars hJ'
  have hInv₀ := hInit.base.toSearchStateInv
  refine ⟨n', initCs, hJ, searchStateInv_push_init hInv₀ hLoc, ?_⟩
  apply allActiveValid_push_init hInv₀ hInit.base.buckets_empty
  intro ρ_ext hExt hReal c hc
  have hTE := treeEq_of_closedOrReachable hExtSol hExt hRealSol hReal
  have hTermTE : Term.TreeEq ρ_sol ρ_ext { mvar := root, es } { mvar := root, es } :=
    Term.TreeEq.of_allMVars hTE hTermMVars
  have hTypTE : Typ.TreeEq ρ_sol ρ_ext ty ty := Typ.TreeEq.of_allMVars hTE hInit.ty_mvars
  have hChkExt : GroundCheckH ρ_ext fuel n₀ { mvar := root, es } ty :=
    groundCheckH_treeEq hChkSol hTermTE hTypTE
  rcases checkFuel_complete hChkExt hTermIds hInit.ty_ids hExt #[] with
    ⟨n2, cs2, hJ2, _, hSub2⟩
  have hCsEq : initCs = cs2 := eq_cs_of_judgment_eq hJ (by simpa using hJ2)
  subst hCsEq
  exact (hSub2 c hc).2

private theorem unification_init_setup {fuel : Nat} {root : MVar} {t₁ t₂ : Term}
    {n₀ pos₀ : Nat} {s₀ : CanonicalState} {τ : SyntaxTree}
    (hInit : InitialUnificationProblem root t₁ t₂ n₀ pos₀ s₀)
    (hSol : ∃ ρ_sol, Env.Extends s₀.assignments ρ_sol ∧ Env.Realizes ρ_sol root τ ∧
      GroundTermEqH ρ_sol fuel n₀ t₁ t₂) :
    ∃ n' initCs,
      termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments = some ((), n', initCs) ∧
      SearchStateInv root pos₀
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } ∧
      AllActiveConstraintsValidForTree root
        { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints } τ := by
  rcases hSol with ⟨ρ_sol, hExtSol, hRealSol, hEqSol⟩
  rcases termEqFuel_complete hEqSol hInit.t1_ids hInit.t2_ids hExtSol #[] with
    ⟨n', initCs, hJ', _, _⟩
  have hJ : termEqFuel fuel t₁ t₂ (n₀, #[]) s₀.assignments = some ((), n', initCs) := by
    simpa using hJ'
  have hLoc : ∀ c ∈ initCs, Env.lookup s₀.assignments c.stuck = none ∧
      MVar.Reachable s₀.assignments root c.stuck ∧ Constraint.Localized root s₀.assignments c :=
    termEqFuel_localized hInit.t1_mvars hInit.t2_mvars hJ'
  have hInv₀ := hInit.base.toSearchStateInv
  refine ⟨n', initCs, hJ, searchStateInv_push_init hInv₀ hLoc, ?_⟩
  apply allActiveValid_push_init hInv₀ hInit.base.buckets_empty
  intro ρ_ext hExt hReal c hc
  have hTE := treeEq_of_closedOrReachable hExtSol hExt hRealSol hReal
  have hT1TE : Term.TreeEq ρ_sol ρ_ext t₁ t₁ := Term.TreeEq.of_allMVars hTE hInit.t1_mvars
  have hT2TE : Term.TreeEq ρ_sol ρ_ext t₂ t₂ := Term.TreeEq.of_allMVars hTE hInit.t2_mvars
  have hEqExt : GroundTermEqH ρ_ext fuel n₀ t₁ t₂ :=
    groundTermEqH_treeEq hEqSol hT1TE hT2TE
  rcases termEqFuel_complete hEqExt hInit.t1_ids hInit.t2_ids hExt #[] with
    ⟨n2, cs2, hJ2, _, hSub2⟩
  have hCsEq : initCs = cs2 := eq_cs_of_judgment_eq hJ (by simpa using hJ2)
  subst hCsEq
  exact (hSub2 c hc).2

/-- Completeness of `dfs` for dependent type theory inhabitation (`main.tex:71, 86, 566, 610`):
if a well-scoped target syntax tree `τ` is realized by some extension `ρ_sol` satisfying
`GroundCheckH ρ_sol fuel n₀ { mvar := root, es } ty`, then `solveInhabitationDfs` with sufficient
capacity and entropy budget returns an extension `ρ` realizing `τ` and satisfying `GroundCheck`. -/
theorem dfs_inhabitation_complete {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {fuel : Nat} {root : MVar} {es : List Block}
    {ty : Typ} {n₀ pos₀ : Nat} {entropy : ℚ} {s₀ : CanonicalState} {τ : SyntaxTree}
    (hInit : InitialInhabitationProblem root es ty n₀ pos₀ s₀)
    (hpm : Env.PartialMatches s₀.assignments root τ)
    (hSol : ∃ ρ_sol, Env.Extends s₀.assignments ρ_sol ∧ Env.Realizes ρ_sol root τ ∧
      GroundCheckH ρ_sol fuel n₀ { mvar := root, es } ty)
    (hDepth : unassignedCount s₀.assignments root τ ≤ s₀.assignments.size)
    (hCap : pos₀ + unallocatedCount s₀.assignments root τ ≤ s₀.assignments.size)
    (hEnt : predBound τ * (remainingEntropy s₀.assignments root τ : ℚ) ≤ entropy) :
    ∃ ρ ∈ solveInhabitationDfs select fuel root es ty n₀ entropy pos₀ s₀,
      Env.Extends s₀.assignments ρ ∧ Env.Realizes ρ root τ ∧
      GroundCheckH ρ fuel n₀ { mvar := root, es } ty ∧
      GroundCheck ρ n₀ { mvar := root, es } ty := by
  rcases inhabitation_init_setup hInit hSol with ⟨_, initCs, hJ, hInvInit, hValidInit⟩
  let sInit : CanonicalState :=
    { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }
  have hComp := collectDfsAux_complete_core hSel root τ (s₀.assignments.size + 1) entropy pos₀ #[]
    sInit hInvInit hpm hValidInit (by dsimp only [sInit]; omega) hCap hEnt
  rcases hComp with ⟨ρ, hρ, hExt, hReal⟩
  have hMem : ρ ∈ solveInhabitationDfs select fuel root es ty n₀ entropy pos₀ s₀ := by
    rw [solveInhabitationDfs_eq_of_checkFuel hJ]
    exact hρ
  have ⟨_, _, hChkH, hChk⟩ := dfs_inhabitation_sound hSel hInit ρ hMem
  exact ⟨ρ, hMem, hExt, hReal, hChkH, hChk⟩

/-- Completeness of `iddfs` for dependent type theory inhabitation (`main.tex:71, 86, 566, 610`):
if a well-scoped target syntax tree `τ` is realized by some extension `ρ_sol` satisfying
`GroundCheckH ρ_sol fuel n₀ { mvar := root, es } ty`, then there exists a finite iteration count
`steps` at which `solveInhabitationIddfs` returns an extension `ρ` realizing `τ` and satisfying
`GroundCheck`. -/
theorem iddfs_inhabitation_complete {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {fuel : Nat} {root : MVar} {es : List Block}
    {ty : Typ} {n₀ : Nat} {s₀ : CanonicalState} {τ : SyntaxTree}
    (hInit : InitialInhabitationProblem root es ty n₀ s₀.assignments.size s₀)
    (hpm : Env.PartialMatches s₀.assignments root τ)
    (hSol : ∃ ρ_sol, Env.Extends s₀.assignments ρ_sol ∧ Env.Realizes ρ_sol root τ ∧
      GroundCheckH ρ_sol fuel n₀ { mvar := root, es } ty) :
    ∃ steps, ∃ ρ ∈ solveInhabitationIddfs select fuel root es ty n₀ steps s₀,
      Env.Extends s₀.assignments ρ ∧ Env.Realizes ρ root τ ∧
      GroundCheckH ρ fuel n₀ { mvar := root, es } ty ∧
      GroundCheck ρ n₀ { mvar := root, es } ty := by
  rcases inhabitation_init_setup hInit hSol with ⟨_, initCs, hJ, hInvInit, hValidInit⟩
  let sInit : CanonicalState :=
    { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }
  rcases collectIddfs_complete_core (s := sInit) hSel hInvInit hpm hValidInit with
    ⟨steps, ρ, hρ, hExt, hReal⟩
  have hMem : ρ ∈ solveInhabitationIddfs select fuel root es ty n₀ steps s₀ := by
    rw [solveInhabitationIddfs_eq_of_checkFuel hJ]
    exact hρ
  have ⟨_, _, hChkH, hChk⟩ := iddfs_inhabitation_sound hSel hInit ρ hMem
  exact ⟨steps, ρ, hMem, hExt, hReal, hChkH, hChk⟩

/-- Concrete completeness of Canonical-min (`next` + `iddfs`) for inhabitation: any ground
inhabitant `GroundCheck ρ_sol n₀ { mvar := root, es } ty` is discovered at sufficient fuel and
iterative-deepening steps. -/
theorem canonicalMin_inhabitation_complete {root : MVar} {es : List Block}
    {ty : Typ} {n₀ : Nat} {s₀ : CanonicalState} {τ : SyntaxTree}
    (hInit : InitialInhabitationProblem root es ty n₀ s₀.assignments.size s₀)
    (hpm : Env.PartialMatches s₀.assignments root τ)
    (hSol : ∃ ρ_sol, Env.Extends s₀.assignments ρ_sol ∧ Env.Realizes ρ_sol root τ ∧
      GroundCheck ρ_sol n₀ { mvar := root, es } ty) :
    ∃ fuel steps, ∃ ρ ∈ solveInhabitationIddfs next fuel root es ty n₀ steps s₀,
      Env.Extends s₀.assignments ρ ∧ Env.Realizes ρ root τ ∧
      GroundCheck ρ n₀ { mvar := root, es } ty := by
  rcases hSol with ⟨ρ_sol, hExtSol, hRealSol, fuel, hChkH⟩
  rcases iddfs_inhabitation_complete next_isValidHeuristic hInit hpm
    ⟨ρ_sol, hExtSol, hRealSol, hChkH⟩ with ⟨steps, ρ, hMem, hExt, hReal, _, hChk⟩
  exact ⟨fuel, steps, ρ, hMem, hExt, hReal, hChk⟩

/-- Completeness of `dfs` for dependent type theory unification (`main.tex:71, 86, 566, 610`). -/
theorem dfs_unification_complete {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {fuel : Nat} {root : MVar} {t₁ t₂ : Term}
    {n₀ pos₀ : Nat} {entropy : ℚ} {s₀ : CanonicalState} {τ : SyntaxTree}
    (hInit : InitialUnificationProblem root t₁ t₂ n₀ pos₀ s₀)
    (hpm : Env.PartialMatches s₀.assignments root τ)
    (hSol : ∃ ρ_sol, Env.Extends s₀.assignments ρ_sol ∧ Env.Realizes ρ_sol root τ ∧
      GroundTermEqH ρ_sol fuel n₀ t₁ t₂)
    (hDepth : unassignedCount s₀.assignments root τ ≤ s₀.assignments.size)
    (hCap : pos₀ + unallocatedCount s₀.assignments root τ ≤ s₀.assignments.size)
    (hEnt : predBound τ * (remainingEntropy s₀.assignments root τ : ℚ) ≤ entropy) :
    ∃ ρ ∈ solveUnificationDfs select fuel root t₁ t₂ n₀ entropy pos₀ s₀,
      Env.Extends s₀.assignments ρ ∧ Env.Realizes ρ root τ ∧
      GroundTermEqH ρ fuel n₀ t₁ t₂ ∧
      GroundTermEq ρ n₀ t₁ t₂ := by
  rcases unification_init_setup hInit hSol with ⟨_, initCs, hJ, hInvInit, hValidInit⟩
  let sInit : CanonicalState :=
    { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }
  have hComp := collectDfsAux_complete_core hSel root τ (s₀.assignments.size + 1) entropy pos₀ #[]
    sInit hInvInit hpm hValidInit (by dsimp only [sInit]; omega) hCap hEnt
  rcases hComp with ⟨ρ, hρ, hExt, hReal⟩
  have hMem : ρ ∈ solveUnificationDfs select fuel root t₁ t₂ n₀ entropy pos₀ s₀ := by
    rw [solveUnificationDfs_eq_of_termEqFuel hJ]
    exact hρ
  have ⟨_, _, hEqH, hEq⟩ := dfs_unification_sound hSel hInit ρ hMem
  exact ⟨ρ, hMem, hExt, hReal, hEqH, hEq⟩

/-- Completeness of `iddfs` for dependent type theory unification (`main.tex:71, 86, 566, 610`). -/
theorem iddfs_unification_complete {select : MVar → CanonicalM Next} {predBound : SyntaxTree → ℚ}
    (hSel : ValidHeuristic select predBound) {fuel : Nat} {root : MVar} {t₁ t₂ : Term}
    {n₀ : Nat} {s₀ : CanonicalState} {τ : SyntaxTree}
    (hInit : InitialUnificationProblem root t₁ t₂ n₀ s₀.assignments.size s₀)
    (hpm : Env.PartialMatches s₀.assignments root τ)
    (hSol : ∃ ρ_sol, Env.Extends s₀.assignments ρ_sol ∧ Env.Realizes ρ_sol root τ ∧
      GroundTermEqH ρ_sol fuel n₀ t₁ t₂) :
    ∃ steps, ∃ ρ ∈ solveUnificationIddfs select fuel root t₁ t₂ n₀ steps s₀,
      Env.Extends s₀.assignments ρ ∧ Env.Realizes ρ root τ ∧
      GroundTermEqH ρ fuel n₀ t₁ t₂ ∧
      GroundTermEq ρ n₀ t₁ t₂ := by
  rcases unification_init_setup hInit hSol with ⟨_, initCs, hJ, hInvInit, hValidInit⟩
  let sInit : CanonicalState :=
    { s₀ with constraints := processList (·.push ·) initCs.toList s₀.constraints }
  rcases collectIddfs_complete_core (s := sInit) hSel hInvInit hpm hValidInit with
    ⟨steps, ρ, hρ, hExt, hReal⟩
  have hMem : ρ ∈ solveUnificationIddfs select fuel root t₁ t₂ n₀ steps s₀ := by
    rw [solveUnificationIddfs_eq_of_termEqFuel hJ]
    exact hρ
  have ⟨_, _, hEqH, hEq⟩ := iddfs_unification_sound hSel hInit ρ hMem
  exact ⟨steps, ρ, hMem, hExt, hReal, hEqH, hEq⟩

/-- Concrete completeness of Canonical-min (`next` + `iddfs`) for unification: any ground unifier
`GroundTermEq ρ_sol n₀ t₁ t₂` is discovered at sufficient fuel and iterative-deepening steps. -/
theorem canonicalMin_unification_complete {root : MVar} {t₁ t₂ : Term}
    {n₀ : Nat} {s₀ : CanonicalState} {τ : SyntaxTree}
    (hInit : InitialUnificationProblem root t₁ t₂ n₀ s₀.assignments.size s₀)
    (hpm : Env.PartialMatches s₀.assignments root τ)
    (hSol : ∃ ρ_sol, Env.Extends s₀.assignments ρ_sol ∧ Env.Realizes ρ_sol root τ ∧
      GroundTermEq ρ_sol n₀ t₁ t₂) :
    ∃ fuel steps, ∃ ρ ∈ solveUnificationIddfs next fuel root t₁ t₂ n₀ steps s₀,
      Env.Extends s₀.assignments ρ ∧ Env.Realizes ρ root τ ∧
      GroundTermEq ρ n₀ t₁ t₂ := by
  rcases hSol with ⟨ρ_sol, hExtSol, hRealSol, fuel, hEqH⟩
  rcases iddfs_unification_complete next_isValidHeuristic hInit hpm
    ⟨ρ_sol, hExtSol, hRealSol, hEqH⟩ with ⟨steps, ρ, hMem, hExt, hReal, _, hEq⟩
  exact ⟨fuel, steps, ρ, hMem, hExt, hReal, hEq⟩

end Papers.arxiv_2603_01463

end
