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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_01463.Completeness

/-!
# Section 6 Showcase Theorems and End-to-End Solver Witnesses

Formalizes the four showcase theorems from Section 6 (`main.tex:570-604`) of Chase Norman and
Jeremy Avigad, *Implementing Dependent Type Theory Inhabitation and Unification*
(`arXiv:2603.01463`) using the exact dependent-type-theory proof terms synthesized by
Canonical-min, and provides unconditional, non-degenerate witnesses jointly satisfying all
hypotheses of the inhabitation and unification soundness/completeness theorems (plus an all-fuel,
all-steps sharpness theorem showing the uninhabited type `(T : Type) → T` has zero solutions).

## Main results

- `Papers.arxiv_2603_01463.eq_trans`: transitivity of equality (`main.tex:572-574`).
- `Papers.arxiv_2603_01463.succ_le_succ`: monotonicity of `Nat.succ` (`main.tex:578-581`).
- `Papers.arxiv_2603_01463.transGen_lift`: functoriality of `Relation.TransGen`
  (`main.tex:585-591`).
- `Papers.arxiv_2603_01463.cantor`, `Papers.arxiv_2603_01463.cantor_not_surjective`: Cantor's
  theorem (`main.tex:595-602`).
- `Papers.arxiv_2603_01463.polyId_inhabitation_witness`: end-to-end inhabitation of
  `(T : Type) → (t : T) → T` jointly witnessing all inhabitation soundness and completeness
  hypotheses.
- `Papers.arxiv_2603_01463.appUnif_unification_witness`: end-to-end two-node unification
  `?X ≡ f x` allocating a fresh child metavariable and jointly witnessing all unification
  soundness and completeness hypotheses.
- `Papers.arxiv_2603_01463.uninhabited_sharpness_witness`: universal rejection of the
  uninhabited type `(T : Type) → T` across all extending environments, fuels, and iteration counts.
-/

public section

namespace Papers.arxiv_2603_01463

/-! ### Section 6 Showcase Theorems (`main.tex:570-604`) -/

/-- Transitivity of equality via the proof term synthesized by Canonical-min
(`main.tex:572-574`). -/
theorem eq_trans {α : Sort*} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c :=
  Eq.rec (motive := fun a_1 _ ↦ a = a_1) h₁ h₂

/-- Monotonicity of `Nat.succ` on `Nat.le` via the proof term synthesized by Canonical-min
(`main.tex:578-581`). -/
theorem succ_le_succ (n m : Nat) : n ≤ m → n.succ ≤ m.succ :=
  fun a ↦ Nat.le.rec (motive := fun a _ ↦ n.succ.le a.succ)
    Nat.le.refl (fun {_} _ a_ih ↦ Nat.le.step a_ih) a

/-- Lifting a relation homomorphism to the transitive closure `Relation.TransGen` via the proof
term synthesized by Canonical-min (`main.tex:585-591`). -/
theorem transGen_lift {α β : Sort*} {r : α → α → Prop} {p : β → β → Prop} {a b : α}
    (f : α → β) (hab : Relation.TransGen r a b)
    (h : ∀ a b, r a b → p (f a) (f b)) : Relation.TransGen p (f a) (f b) :=
  Relation.TransGen.rec
    (motive := fun b _ ↦ Relation.TransGen (fun a c ↦ p a c) (f a) (f b))
    (fun {_} a_1 ↦ Relation.TransGen.single (h a _ a_1))
    (fun {_ _} _ a_2 a_ih ↦ Relation.TransGen.tail a_ih (h _ _ a_2)) hab

/-- Cantor's diagonalization theorem via the proof term synthesized by Canonical-min
(`main.tex:595-602`). -/
theorem cantor {A : Sort*} (f : A → (A → Prop)) (f_inv : (A → Prop) → A)
    (EqRel : Prop → Prop → Prop) (NotOp : Prop → Prop) (F : Prop)
    (f_surj : ∀ q x, EqRel (f (f_inv q) x) (q x))
    (P_ne_Not_P : ∀ P, EqRel P (NotOp P) → F) : F :=
  P_ne_Not_P
    (f (f_inv fun a ↦ NotOp (f a a)) (f_inv fun a ↦ NotOp (f a a)))
    (f_surj (fun a ↦ NotOp (f a a)) (f_inv fun a ↦ NotOp (f a a)))

/-- Corollary connecting `cantor` to Mathlib's `Function.Surjective`: no function `f : A → A → Prop`
is surjective. -/
theorem cantor_not_surjective {A : Type*} (f : A → (A → Prop)) : ¬Function.Surjective f := by
  intro hsurj
  choose f_inv hf_inv using hsurj
  exact cantor f f_inv Eq Not False
    (fun q x ↦ congrFun (hf_inv q) x)
    (fun P hP ↦ by
      have hnp : ¬P := fun hp ↦ (hP ▸ hp) hp
      exact hnp (hP.symm ▸ hnp))

/-! ### Inhabitation Witness: `(T : Type) → (t : T) → T` (`main.tex:122, 322`) -/

/-- Closed metavariable (slot `0`) denoting `Type` inside `t : T`'s sibling binder (`T : Type`),
pointing to ambient block `.vars 0 none` at de Bruijn index `2`. -/
@[expose] def witTypeUnivMVar : MVar := .mk 0 [] #[]

/-- Closed metavariable (slot `1`) denoting bound variable `T` inside `t : T` (at de Bruijn
index `1` under `t`'s empty argument block). -/
@[expose] def witBoundTInArgMVar : MVar := .mk 1 [] #[]

/-- Closed metavariable (slot `2`) denoting bound variable `T` in the codomain of
`(T : Type) → (t : T) → T` (at de Bruijn index `0`). -/
@[expose] def witBoundTOutMVar : MVar := .mk 2 [] #[]

/-- Input type `T : Type`. -/
@[expose] def witTypeUnivTM : TypeMVar := .mk #[] witTypeUnivMVar #[]

/-- Input type `t : T`. -/
@[expose] def witElemOfTTM : TypeMVar := .mk #[] witBoundTInArgMVar #[]

/-- `TypeMVar` encoding `(T : Type) → (t : T) → T`. -/
@[expose] def witPolyIdTM : TypeMVar :=
  .mk #[witTypeUnivTM, witElemOfTTM] witBoundTOutMVar #["T", "t"]

/-- Closed goal `Typ` for `(T : Type) → (t : T) → T` in ambient context `[.vars 0 none]`. -/
@[expose] def witPolyIdTyp : Typ := { mvar := witPolyIdTM, es := [.vars 0 none] }

/-- Goal metavariable (slot `3`, unassigned) seeking an inhabitant of `(T : Type) → (t : T) → T`. -/
@[expose] def witPolyIdRoot : MVar := .mk 3 [witPolyIdTM] #[]

/-- Initial `CanonicalState` for the polymorphic identity inhabitation problem (4 slots). -/
@[expose] def witPolyIdBaseState : CanonicalState where
  assignments := #[
    some { debruijn := 2, index := 0, args := #[] },
    some { debruijn := 1, index := 0, args := #[] },
    some { debruijn := 0, index := 0, args := #[] },
    none
  ]
  constraints := #[#[], #[], #[], #[]]

/-- Target syntax tree for `λ T t ↦ t` (`debruijn := 0, index := 1, args := #[]`). -/
@[expose] def witPolyIdTargetTree : SyntaxTree := .node 0 1 #[]

/-- Explicit ground solution environment assigning `witPolyIdRoot ↦ λ T t ↦ t`. -/
@[expose] def witPolyIdSolEnv : Env :=
  witPolyIdBaseState.assignments.setIfInBounds 3 (some { debruijn := 0, index := 1, args := #[] })

private theorem reachable_of_unassigned_root {ρ : Env} {root : MVar}
    (hnone : Env.lookup ρ root = none) :
    ∀ m, MVar.Reachable ρ root m → m = root := by
  intro m hm
  induction hm with
  | refl => rfl
  | child _ ha _ ih => rw [ih, hnone] at ha; cases ha

private theorem witBaseProblem_of_4 {root : MVar} {s : CanonicalState}
    (hszA : s.assignments.size = 4) (hszC : s.constraints.size = 4)
    (hid : root.id < 4) (hnone : Env.lookup s.assignments root = none)
    (hc0 : s.constraints[0]? = some #[]) (hc1 : s.constraints[1]? = some #[])
    (hc2 : s.constraints[2]? = some #[]) (hc3 : s.constraints[3]? = some #[]) :
    BaseSearchProblem root s.assignments.size s := by
  refine ⟨by omega, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun m hm ↦ ?_, fun m a c hm ha _ ↦ ?_⟩
    · rw [reachable_of_unassigned_root hnone m hm]; omega
    · rw [reachable_of_unassigned_root hnone m hm, hnone] at ha; cases ha
  · intro m₁ m₂ h1 h2 _
    rw [reachable_of_unassigned_root hnone m₁ h1, reachable_of_unassigned_root hnone m₂ h2]
  · refine ⟨fun m a hm ha ↦ ?_, fun m₁ _ _ _ _ h1 _ ha1 ↦ ?_, fun m a hm ha ↦ ?_⟩
    · rw [reachable_of_unassigned_root hnone m hm, hnone] at ha; cases ha
    · rw [reachable_of_unassigned_root hnone m₁ h1, hnone] at ha1; cases ha1
    · rw [reachable_of_unassigned_root hnone m hm, hnone] at ha; cases ha
  · intro j hj1 hj2; omega
  · intro j hj
    match j with
    | 0 => exact hc0
    | 1 => exact hc1
    | 2 => exact hc2
    | 3 => exact hc3
    | n + 4 => omega

/-- The polymorphic identity problem satisfies all hypotheses of `InitialInhabitationProblem`. -/
theorem witPolyId_initial_problem :
    InitialInhabitationProblem witPolyIdRoot [.vars 0 none] witPolyIdTyp 1
      witPolyIdBaseState.assignments.size witPolyIdBaseState := by
  have h0 : MVar.AllAssigned witPolyIdBaseState.assignments witTypeUnivMVar :=
    .node rfl fun c hc ↦ by simp at hc
  have h1 : MVar.AllAssigned witPolyIdBaseState.assignments witBoundTInArgMVar :=
    .node rfl fun c hc ↦ by simp at hc
  have h2 : MVar.AllAssigned witPolyIdBaseState.assignments witBoundTOutMVar :=
    .node rfl fun c hc ↦ by simp at hc
  have hBase : BaseSearchProblem witPolyIdRoot witPolyIdBaseState.assignments.size
      witPolyIdBaseState :=
    witBaseProblem_of_4 rfl rfl (by decide) rfl rfl rfl rfl rfl
  refine ⟨hBase, ?_, ?_, ?_, ?_⟩
  · exact (BlockList.allMVars_cons_iff ..).mpr
      ⟨Block.allMVars_vars_none .., BlockList.allMVars_nil _⟩
  · refine ⟨(TypeMVar.allMVars_mk_iff ..).mpr ⟨?_, Or.inl h2⟩,
      (BlockList.allMVars_cons_iff ..).mpr
        ⟨Block.allMVars_vars_none .., BlockList.allMVars_nil _⟩⟩
    exact (TypeMVarArray.allMVars_cons_iff ..).mpr
      ⟨(TypeMVar.allMVars_mk_iff ..).mpr ⟨TypeMVarArray.allMVars_nil _, Or.inl h0⟩,
       (TypeMVarArray.allMVars_cons_iff ..).mpr
         ⟨(TypeMVar.allMVars_mk_iff ..).mpr ⟨TypeMVarArray.allMVars_nil _, Or.inl h1⟩,
          TypeMVarArray.allMVars_nil _⟩⟩
  · exact (BlockList.blockIdsLt_cons_iff ..).mpr
      ⟨(Block.blockIdsLt_vars_none 1 0).mpr (by decide), BlockList.blockIdsLt_nil 1⟩
  · exact (BlockList.blockIdsLt_cons_iff ..).mpr
      ⟨(Block.blockIdsLt_vars_none 1 0).mpr (by decide), BlockList.blockIdsLt_nil 1⟩

/-- Direct ground type-checking derivation for `λ T t ↦ t : (T : Type) → (t : T) → T`. -/
theorem witPolyId_ground_check :
    GroundCheck witPolyIdSolEnv 1 { mvar := witPolyIdRoot, es := [.vars 0 none] } witPolyIdTyp := by
  refine ⟨2, ?_⟩
  refine GroundCheckH.mk (h := 1)
    (hty := { mvar := witElemOfTTM, es := [.vars 1 none, .vars 0 none] })
    (.vars rfl rfl) rfl rfl ?_ (.vars rfl rfl) (.vars rfl rfl) ?_
  · intro i a _ ha _
    rw [Terms.get?_eq_some_iff] at ha
    rcases ha with ⟨_, hm, _⟩
    change (#[] : Array MVar)[i]? = some _ at hm
    simp at hm
  · refine .mk rfl rfl ?_
    intro i t1 _ ht1 _
    rw [Terms.get?_eq_some_iff] at ht1
    rcases ht1 with ⟨_, hm, _⟩
    change (#[] : Array MVar)[i]? = some _ at hm
    simp at hm

/-- End-to-end inhabitation witness for `(T : Type) → (t : T) → T`: jointly satisfies every
hypothesis of `canonicalMin_inhabitation_complete` and `canonicalMin_inhabitation_sound`, proving
Canonical-min discovers an extension realizing `λ T t ↦ t` (`debruijn := 0, index := 1`) that
satisfies `GroundCheck`. -/
theorem polyId_inhabitation_witness :
    ∃ fuel steps,
      ∃ ρ ∈ solveInhabitationIddfs next fuel witPolyIdRoot [.vars 0 none] witPolyIdTyp 1 steps
          witPolyIdBaseState,
        Env.Extends witPolyIdBaseState.assignments ρ ∧
        Env.Realizes ρ witPolyIdRoot witPolyIdTargetTree ∧
        GroundCheck ρ 1 { mvar := witPolyIdRoot, es := [.vars 0 none] } witPolyIdTyp := by
  have hPM : Env.PartialMatches witPolyIdBaseState.assignments witPolyIdRoot witPolyIdTargetTree :=
    .unassigned rfl (.node rfl rfl rfl fun _ _ _ h _ ↦ by simp at h)
  have hExt : Env.Extends witPolyIdBaseState.assignments witPolyIdSolEnv :=
    Env.extends_setIfInBounds_of_none rfl
  have hReal : Env.Realizes witPolyIdSolEnv witPolyIdRoot witPolyIdTargetTree :=
    .node (assn := { debruijn := 0, index := 1, args := #[] }) rfl rfl fun _ _ _ h _ ↦ by
      simp at h
  exact canonicalMin_inhabitation_complete witPolyId_initial_problem hPM
    ⟨witPolyIdSolEnv, hExt, hReal, witPolyId_ground_check⟩

/-! ### Multi-Node Unification Witness: `?X ≡ f x` -/

/-- Closed metavariable (slot `0`) denoting the dummy base sort for `f` and `x`. -/
@[expose] def witUnifSortMVar : MVar := .mk 0 [] #[]

/-- Zero-argument input type for `x`. -/
@[expose] def witUnifBaseTM : TypeMVar := .mk #[] witUnifSortMVar #[]

/-- One-argument function input type for `f`. -/
@[expose] def witUnifFnTM : TypeMVar := .mk #[witUnifBaseTM] witUnifSortMVar #["x"]

/-- Ambient block type exposing `f` (index `0`, 1 argument) and `x` (index `1`, 0 arguments). -/
@[expose] def witUnifAmbientTM : TypeMVar :=
  .mk #[witUnifFnTM, witUnifBaseTM] witUnifSortMVar #["f", "x"]

/-- Empty fresh block type (corresponding to the `vars` block pushed by `termEq`). -/
@[expose] def witUnifFreshTM : TypeMVar := .mk #[] witUnifSortMVar #[]

/-- Closed metavariable (slot `1`) encoding argument `x` (`debruijn := 2, index := 1` under the
child binder block and the `termEq` fresh variable block). -/
@[expose] def witUnifArgXMVar : MVar := .mk 1 [] #[]

/-- Closed metavariable (slot `2`) encoding `f x` (`debruijn := 1, index := 0, args := #[x]`). -/
@[expose] def witUnifTargetMVar : MVar := .mk 2 [] #[]

/-- Unassigned goal metavariable (slot `3`) to unify with `f x`. -/
@[expose] def witUnifRoot : MVar := .mk 3 [witUnifFreshTM, witUnifAmbientTM] #[]

/-- Fresh child metavariable (slot `4`) representing the argument hole of `f ?Y`. -/
@[expose] def witUnifChildMVar : MVar :=
  .mk 4 [witUnifBaseTM, witUnifFreshTM, witUnifAmbientTM] #[]

/-- Left-hand term `?X` in ambient context `[.vars 0 none]`. -/
@[expose] def witUnifLHS : Term := { mvar := witUnifRoot, es := [.vars 0 none] }

/-- Right-hand term `f x` in ambient context `[.vars 0 none]`. -/
@[expose] def witUnifRHS : Term := { mvar := witUnifTargetMVar, es := [.vars 0 none] }

/-- Initial `CanonicalState` for the two-node unification problem `?X ≡ f x`. -/
@[expose] def witUnifBaseState : CanonicalState where
  assignments := #[
    some { debruijn := 1, index := 1, args := #[] },
    some { debruijn := 2, index := 1, args := #[] },
    some { debruijn := 1, index := 0, args := #[witUnifArgXMVar] },
    none
  ]
  constraints := #[#[], #[], #[], #[]]

/-- Two-node target syntax tree `f x` (`node 1 0 #[node 2 1 #[]]`, requiring allocation of one
fresh child metavariable). -/
@[expose] def witUnifTargetTree : SyntaxTree := .node 1 0 #[.node 2 1 #[]]

/-- Explicit ground unifier environment assigning `witUnifRoot ↦ f ?Y` and `?Y ↦ x`. -/
@[expose] def witUnifSolEnv : Env :=
  ((witUnifBaseState.assignments ++ Array.replicate 1 none).setIfInBounds 3
    (some { debruijn := 1, index := 0, args := #[witUnifChildMVar] })).setIfInBounds 4
    (some { debruijn := 2, index := 1, args := #[] })

/-- The two-node unification problem `?X ≡ f x` satisfies all hypotheses of
`InitialUnificationProblem`. -/
theorem witUnif_initial_problem :
    InitialUnificationProblem witUnifRoot witUnifLHS witUnifRHS 1
      witUnifBaseState.assignments.size witUnifBaseState := by
  have hArgX : MVar.AllAssigned witUnifBaseState.assignments witUnifArgXMVar :=
    .node rfl fun c hc ↦ by simp at hc
  have hTarget : MVar.AllAssigned witUnifBaseState.assignments witUnifTargetMVar :=
    .node rfl fun c hc ↦ by
      have hcEq : c = witUnifArgXMVar := by simpa using hc
      exact hcEq ▸ hArgX
  have hBase : BaseSearchProblem witUnifRoot witUnifBaseState.assignments.size
      witUnifBaseState :=
    witBaseProblem_of_4 rfl rfl (by decide) rfl rfl rfl rfl rfl
  refine ⟨hBase, ?_, ?_, ?_, ?_⟩
  · exact ⟨Or.inr .refl,
      (BlockList.allMVars_cons_iff ..).mpr ⟨Block.allMVars_vars_none .., BlockList.allMVars_nil _⟩⟩
  · exact ⟨Or.inl hTarget,
      (BlockList.allMVars_cons_iff ..).mpr ⟨Block.allMVars_vars_none .., BlockList.allMVars_nil _⟩⟩
  · exact (BlockList.blockIdsLt_cons_iff ..).mpr
      ⟨(Block.blockIdsLt_vars_none 1 0).mpr (by decide), BlockList.blockIdsLt_nil 1⟩
  · exact (BlockList.blockIdsLt_cons_iff ..).mpr
      ⟨(Block.blockIdsLt_vars_none 1 0).mpr (by decide), BlockList.blockIdsLt_nil 1⟩

/-- Direct two-level ground definitional equality derivation for `witUnifLHS ≡ witUnifRHS` under
`witUnifSolEnv`. -/
theorem witUnif_ground_termEq :
    GroundTermEq witUnifSolEnv 1 witUnifLHS witUnifRHS := by
  refine ⟨4, .mk (h := 3) (.vars rfl rfl) (.vars rfl rfl) (.mk rfl rfl ?_)⟩
  intro i t1 t2 ht1 ht2
  rw [Terms.get?_eq_some_iff] at ht1 ht2
  rcases ht1 with ⟨m1, hm1, rfl⟩
  rcases ht2 with ⟨m2, hm2, rfl⟩
  match i with
  | 0 =>
    change (#[witUnifChildMVar])[0]? = some m1 at hm1
    change (#[witUnifArgXMVar])[0]? = some m2 at hm2
    have hm1' : m1 = witUnifChildMVar := by injection hm1 with e; exact e.symm
    have hm2' : m2 = witUnifArgXMVar := by injection hm2 with e; exact e.symm
    subst hm1'; subst hm2'
    have ha1 : GroundApplyH witUnifSolEnv 2
        { mvar := witUnifChildMVar, es := [.vars 1 none, .vars 0 none] } (.vars 2 none)
        { head := { blockId := 0, index := 1 }, type := none,
          args := .mk #[] [.vars 2 none, .vars 1 none, .vars 0 none] } :=
      .vars (assn := { debruijn := 2, index := 1, args := #[] }) (bid := 0) (types := none) rfl rfl
    have ha2 : GroundApplyH witUnifSolEnv 2
        { mvar := witUnifArgXMVar, es := [.vars 1 none, .vars 0 none] } (.vars 2 none)
        { head := { blockId := 0, index := 1 }, type := none,
          args := .mk #[] [.vars 2 none, .vars 1 none, .vars 0 none] } :=
      .vars (assn := { debruijn := 2, index := 1, args := #[] }) (bid := 0) (types := none) rfl rfl
    refine .mk (h := 1) ha1 ha2 (.mk rfl rfl ?_)
    intro j u1 _ hu1 _
    rw [Terms.get?_eq_some_iff] at hu1
    rcases hu1 with ⟨_, hm, _⟩
    change (#[] : Array MVar)[j]? = some _ at hm
    simp at hm
  | k + 1 =>
    change (#[witUnifChildMVar])[k + 1]? = some m1 at hm1
    simp at hm1

/-- End-to-end two-node unification witness `?X ≡ f x`: jointly satisfies every hypothesis of
`canonicalMin_unification_complete` and `canonicalMin_unification_sound`, proving Canonical-min
allocates a fresh child metavariable and returns an extension realizing `f x` that satisfies
`GroundTermEq`. -/
theorem appUnif_unification_witness :
    ∃ fuel steps,
      ∃ ρ ∈ solveUnificationIddfs next fuel witUnifRoot witUnifLHS witUnifRHS 1 steps
          witUnifBaseState,
        Env.Extends witUnifBaseState.assignments ρ ∧
        Env.Realizes ρ witUnifRoot witUnifTargetTree ∧
        GroundTermEq ρ 1 witUnifLHS witUnifRHS := by
  have hWS : witUnifTargetTree.WellScoped witUnifRoot.lctx := by
    refine .node (blockType := witUnifAmbientTM) (headType := witUnifFnTM) rfl rfl rfl ?_
    intro i arg inp harg hinp
    match i with
    | 0 =>
      have harg' : arg = .node 2 1 #[] := by
        change (#[SyntaxTree.node 2 1 #[]])[0]? = some arg at harg
        injection harg with e; exact e.symm
      have hinp' : inp = witUnifBaseTM := by
        change (#[witUnifBaseTM])[0]? = some inp at hinp
        injection hinp with e; exact e.symm
      subst harg'; subst hinp'
      exact .node (blockType := witUnifAmbientTM) (headType := witUnifBaseTM)
        rfl rfl rfl fun _ _ _ h _ ↦ by simp at h
    | k + 1 => simp at harg
  have hPM : Env.PartialMatches witUnifBaseState.assignments witUnifRoot witUnifTargetTree :=
    .unassigned rfl hWS
  have hExt : Env.Extends witUnifBaseState.assignments witUnifSolEnv :=
    (Env.extends_append_replicate_none _ 1).trans
      ((Env.extends_setIfInBounds_of_none rfl).trans (Env.extends_setIfInBounds_of_none rfl))
  have hRealChild : Env.Realizes witUnifSolEnv witUnifChildMVar (.node 2 1 #[]) :=
    .node (assn := { debruijn := 2, index := 1, args := #[] }) rfl rfl fun _ _ _ h _ ↦ by
      simp at h
  have hReal : Env.Realizes witUnifSolEnv witUnifRoot witUnifTargetTree := by
    refine .node (assn := { debruijn := 1, index := 0, args := #[witUnifChildMVar] }) rfl rfl ?_
    intro i c t hc ht
    match i with
    | 0 =>
      have hc' : c = witUnifChildMVar := by
        change (#[witUnifChildMVar])[0]? = some c at hc
        injection hc with e; exact e.symm
      have ht' : t = .node 2 1 #[] := by
        change (#[SyntaxTree.node 2 1 #[]])[0]? = some t at ht
        injection ht with e; exact e.symm
      subst hc'; subst ht'
      exact hRealChild
    | k + 1 => simp at hc
  exact canonicalMin_unification_complete witUnif_initial_problem hPM
    ⟨witUnifSolEnv, hExt, hReal, witUnif_ground_termEq⟩

/-! ### Negative Sharpness Witness: Uninhabited Type `(T : Type) → T` -/

/-- `TypeMVar` encoding the uninhabited dependent function type `(T : Type) → T`. -/
@[expose] def witUninhabTM : TypeMVar := .mk #[witTypeUnivTM] witBoundTOutMVar #["T"]

/-- Goal `Typ` for `(T : Type) → T`. -/
@[expose] def witUninhabTyp : Typ := { mvar := witUninhabTM, es := [.vars 0 none] }

/-- Goal metavariable (slot `3`) for `(T : Type) → T`. -/
@[expose] def witUninhabRoot : MVar := .mk 3 [witUninhabTM] #[]

/-- The uninhabited problem `(T : Type) → T` satisfies `InitialInhabitationProblem`. -/
theorem witUninhab_initial_problem :
    InitialInhabitationProblem witUninhabRoot [.vars 0 none] witUninhabTyp 1
      witPolyIdBaseState.assignments.size witPolyIdBaseState := by
  have h0 : MVar.AllAssigned witPolyIdBaseState.assignments witTypeUnivMVar :=
    .node rfl fun c hc ↦ by simp at hc
  have h2 : MVar.AllAssigned witPolyIdBaseState.assignments witBoundTOutMVar :=
    .node rfl fun c hc ↦ by simp at hc
  have hBase : BaseSearchProblem witUninhabRoot witPolyIdBaseState.assignments.size
      witPolyIdBaseState :=
    witBaseProblem_of_4 rfl rfl (by decide) rfl rfl rfl rfl rfl
  refine ⟨hBase, ?_, ?_, ?_, ?_⟩
  · exact (BlockList.allMVars_cons_iff ..).mpr
      ⟨Block.allMVars_vars_none .., BlockList.allMVars_nil _⟩
  · refine ⟨(TypeMVar.allMVars_mk_iff ..).mpr ⟨?_, Or.inl h2⟩,
      (BlockList.allMVars_cons_iff ..).mpr
        ⟨Block.allMVars_vars_none .., BlockList.allMVars_nil _⟩⟩
    exact (TypeMVarArray.allMVars_cons_iff ..).mpr
      ⟨(TypeMVar.allMVars_mk_iff ..).mpr ⟨TypeMVarArray.allMVars_nil _, Or.inl h0⟩,
       TypeMVarArray.allMVars_nil _⟩
  · exact (BlockList.blockIdsLt_cons_iff ..).mpr
      ⟨(Block.blockIdsLt_vars_none 1 0).mpr (by decide), BlockList.blockIdsLt_nil 1⟩
  · exact (BlockList.blockIdsLt_cons_iff ..).mpr
      ⟨(Block.blockIdsLt_vars_none 1 0).mpr (by decide), BlockList.blockIdsLt_nil 1⟩

/-- Negative sharpness witness: no environment extending `witPolyIdBaseState` can satisfy
`GroundCheck` for `(T : Type) → T`, and consequently Canonical-min returns `#[]` for every fuel
and iterative-deepening step count. -/
theorem uninhabited_sharpness_witness :
    (∀ ρ, Env.Extends witPolyIdBaseState.assignments ρ →
      ¬GroundCheck ρ 1 { mvar := witUninhabRoot, es := [.vars 0 none] } witUninhabTyp) ∧
    (∀ fuel steps,
      solveInhabitationIddfs next fuel witUninhabRoot [.vars 0 none] witUninhabTyp 1 steps
        witPolyIdBaseState = #[]) := by
  have hNoGround : ∀ ρ, Env.Extends witPolyIdBaseState.assignments ρ →
      ¬GroundCheck ρ 1 { mvar := witUninhabRoot, es := [.vars 0 none] } witUninhabTyp := by
    intro ρ hExt ⟨h, hChk⟩
    have hLook0 : Env.lookup ρ witTypeUnivMVar =
        some { debruijn := 2, index := 0, args := #[] } := hExt.lookup rfl
    have hLook2 : Env.lookup ρ witBoundTOutMVar =
        some { debruijn := 0, index := 0, args := #[] } := hExt.lookup rfl
    cases hChk with
    | @mk _ _ _ _ w hty w1 w2 happly htype _ _ hout1 hout2 heq =>
      cases happly with
      | @vars _ _ _ assn bid types _ hblk =>
        cases hdb : assn.debruijn with
        | zero =>
          rw [hdb] at hblk
          simp only [List.getElem?_cons_zero, Option.some.injEq, Block.vars.injEq] at hblk
          rcases hblk with ⟨rfl, rfl⟩
          change (witUninhabTyp.inputs (.vars 1 none)).get? assn.index = some hty at htype
          rw [Types.get?_eq_some_iff] at htype
          rcases htype with ⟨m, hm, rfl⟩
          cases hidx : assn.index with
          | zero =>
            rw [hidx] at hm
            change (#[witTypeUnivTM])[0]? = some m at hm
            have hmEq : m = witTypeUnivTM := by injection hm with e; exact e.symm
            subst hmEq
            cases hout1 with
            | vars hassn1 hblk1 =>
              rw [Typ.output_mvar] at hassn1
              change Env.lookup ρ witTypeUnivMVar = _ at hassn1
              rw [hLook0] at hassn1; injection hassn1 with e1; subst e1
              rw [Typ.output_es] at hblk1
              simp only [Typ.inputs_es, witUninhabTyp, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.some.injEq, Block.vars.injEq] at hblk1
              rcases hblk1 with ⟨rfl, rfl⟩
              cases hout2 with
              | vars hassn2 hblk2 =>
                rw [Typ.output_mvar] at hassn2
                change Env.lookup ρ witBoundTOutMVar = _ at hassn2
                rw [hLook2] at hassn2; injection hassn2 with e2; subst e2
                rw [Typ.output_es] at hblk2
                simp only [witUninhabTyp, List.getElem?_cons_zero, Option.some.injEq,
                  Block.vars.injEq] at hblk2
                rcases hblk2 with ⟨rfl, rfl⟩
                cases heq with
                | mk hhead _ _ => simp at hhead
              | terms hassn2 hblk2 _ _ =>
                rw [Typ.output_mvar] at hassn2
                change Env.lookup ρ witBoundTOutMVar = _ at hassn2
                rw [hLook2] at hassn2; injection hassn2 with e2; subst e2
                rw [Typ.output_es] at hblk2
                simp [witUninhabTyp] at hblk2
            | terms hassn1 hblk1 _ _ =>
              rw [Typ.output_mvar] at hassn1
              change Env.lookup ρ witTypeUnivMVar = _ at hassn1
              rw [hLook0] at hassn1; injection hassn1 with e1; subst e1
              rw [Typ.output_es] at hblk1
              simp [Typ.inputs_es, witUninhabTyp] at hblk1
          | succ k =>
            rw [hidx] at hm
            change (#[witTypeUnivTM])[k + 1]? = some m at hm
            simp at hm
        | succ d =>
          cases d with
          | zero =>
            rw [hdb] at hblk
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
              Block.vars.injEq] at hblk
            rcases hblk with ⟨rfl, rfl⟩
            simp at htype
          | succ d' =>
            rw [hdb] at hblk
            simp at hblk
      | @terms _ _ _ assn _ _ _ _ hblk _ _ =>
        cases hdb : assn.debruijn with
        | zero => rw [hdb] at hblk; simp at hblk
        | succ d =>
          cases d with
          | zero => rw [hdb] at hblk; simp at hblk
          | succ d' => rw [hdb] at hblk; simp at hblk
  refine ⟨hNoGround, fun fuel steps ↦ ?_⟩
  apply Array.ext'
  cases h : (solveInhabitationIddfs next fuel witUninhabRoot [.vars 0 none] witUninhabTyp 1 steps
      witPolyIdBaseState).toList with
  | nil => rfl
  | cons ρ _ =>
    exfalso
    have hMem : ρ ∈ solveInhabitationIddfs next fuel witUninhabRoot [.vars 0 none] witUninhabTyp
        1 steps witPolyIdBaseState :=
      Array.mem_toList_iff.mp (by rw [h]; exact List.mem_cons_self)
    have ⟨hExt, _, hChk⟩ := canonicalMin_inhabitation_sound witUninhab_initial_problem ρ hMem
    exact hNoGround ρ hExt hChk

end Papers.arxiv_2603_01463

end
