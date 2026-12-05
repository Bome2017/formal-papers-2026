module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kiyoshi Hashimoto, Alexanna Little
   Berg, Priyaa Varshinee Srinivasan, "Categorical Message Passing Language (CaMPL) for
   programmers", arXiv:2605.09491, https://arxiv.org/abs/2605.09491. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09491.SubjectReductionLocal
public import Papers.arxiv_2605_09491.SubjectReductionTopology
public import Papers.arxiv_2605_09491.SubjectReductionTensor
public import Papers.arxiv_2605_09491.SubjectReductionPar
public import Papers.arxiv_2605_09491.LivelockFreedom
public import Papers.arxiv_2605_09491.LinearActegory

/-!
# Subject Reduction, Acyclicity Invariance, Strong Normalization, and Categorical Soundness

This module assembles the headline type-safety, topology-preservation, livelock-freedom, and
linear-actegory denotational soundness theorems for CaMPL (`arXiv:2605.09491` §§1–6, Table 1,
Appendix D):

- `subject_reduction`: every `Step prog net μ net'` preserves `WellTypedNet prog`, including
  communication-graph acyclicity (`SimpleGraph.IsAcyclic`) and no-parallel-edges.
- `wellTypedNet_trInv` and `wellTypedNet_mtrInv`: `WellTypedNet prog` is a `Cslib.LTS.TrInv` and
  `Cslib.LTS.MTrInv` of `camplLTS prog`.
- `reachable_acyclic_and_deadlock_free`: every network reachable (`Cslib.LTS.CanReach`) from a
  well-typed top-level `run :: | =>` process has an acyclic communication graph and is
  deadlock-free.
- `reachable_terminates_of_recursionFree`: every run of a well-typed recursion-free top-level
  process has no infinite execution (`Cslib.LTS.OmegaExecution`) and reaches a halted state within
  `procSize body` steps.
- `MLLDeriv.toBoolAlgHom`: every multiplicative CaMPL sequent derivation denotes a morphism
  `⨂ ins ⟶ ⅋ outs` in the `LinearActegory` `BoolAlgObj B`, interpreting `plug` via `plugCompose`.

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe u

/-- **Subject Reduction Theorem (`arXiv:2605.09491` §§1–6, Table 1, Appendix D)**:
every small-step operational transition preserves full network well-typedness (`WellTypedNet`),
including linearity of bindings, absence of self-loops/parallel channels, and acyclicity of the
runtime communication graph (`SimpleGraph.IsAcyclic`). -/
theorem subject_reduction {prog : Program} {net net' : Network} {μ : StepLabel}
    (hw : WellTypedNet prog net) (hstep : Step prog net μ net') :
    WellTypedNet prog net' := by
  cases hstep with
  | commPut hpermP hpermC hety hout hin hbu hbv hbuBody hbvBody heval =>
    exact subject_reduction_commPut hw hpermP hpermC hety hout hin hbu hbv hbuBody hbvBody heval
  | commGet hpermP hpermC hety hout hin hbu hbv hbvBody hbuBody heval =>
    exact subject_reduction_commGet hw hpermP hpermC hety hout hin hbu hbv hbvBody hbuBody heval
  | handleProto hpermP hpermC hety hout hin hbu hbv hbuBody hbvBody hlook hbrLook =>
    exact subject_reduction_handleProto hw hpermP hpermC hety hout hin hbu hbv
      hbuBody hbvBody hlook hbrLook
  | handleCoproto hpermP hpermC hety hout hin hbu hbv hbvBody hbuBody hlook hbrLook =>
    exact subject_reduction_handleCoproto hw hpermP hpermC hety hout hin hbu hbv
      hbvBody hbuBody hlook hbrLook
  | closeTopBot hpermP hpermC hety hout hin hpu hpv hactU hactV hnilU hnilV =>
    rename_i u vNode restProcs e restChans chU chV restOutU restInV optKU optKV
    cases optKU <;> cases optKV <;>
      exact subject_reduction_closeTopBot hw hpermP hpermC hety hout hin hpu hpv
        hactU hactV hnilU hnilV
  | forkSplitTensor hpermP hpermC hety hout hin hpu hpin hpout
      hfi₁ hfi₂ hfo₁ hfo₂ hpv hbu hbv =>
    exact subject_reduction_forkSplitTensor hw hpermP hpermC hety hout hin hpu hpin hpout
      hfi₁ hfi₂ hfo₁ hfo₂ hpv hbu hbv
  | splitForkPar hpermP hpermC hety hout hin hpu hpv hpin hpout
      hfi₁ hfi₂ hfo₁ hfo₂ hbu hbv =>
    exact subject_reduction_splitForkPar hw hpermP hpermC hety hout hin hpu hpv hpin hpout
      hfi₁ hfi₂ hfo₁ hfo₂ hbu hbv
  | negFlip hpermP hpermC hety hout hin hpu hpv hbu hbv =>
    exact subject_reduction_negFlip hw hpermP hpermC hety hout hin hpu hpv hbu hbv
  | identFuse hpermP hpermC _hbu hinU houtU ht1 ht2 he1out he1in he2out he2in =>
    exact subject_reduction_identFuse hw hpermP hpermC hinU houtU ht1 ht2
      he1out he1in he2out he2in
  | plugSpawn hpermP hpin hpout hfi₁ hfi₂ hfo₁ hfo₂ hbu =>
    exact subject_reduction_plugSpawn hw hpermP hpin hpout hfi₁ hfi₂ hfo₁ hfo₂ hbu
  | racePut hpermP hpermC _hety hout hin _hbu _hbv _hbuBody hbvBody hmem =>
    exact subject_reduction_racePut hw hpermP hpermC hout hin hbvBody hmem
  | raceGet hpermP hpermC _hety hout hin _hbu _hbv _hbvBody hbuBody hmem =>
    exact subject_reduction_raceGet hw hpermP hpermC hout hin hbuBody hmem
  | procCall hpermP hbu hlook heval hlenVs hrebIn hrebOut =>
    exact subject_reduction_procCall hw hpermP hbu hlook heval hlenVs hrebIn hrebOut
  | useStored hpermP hbu hevalP hevalA hlenVs hrebIn hrebOut =>
    exact subject_reduction_useStored hw hpermP hbu hevalP hevalA hlenVs hrebIn hrebOut

/-!
## `Cslib.LTS` Invariance and End-to-End Safety Theorems
-/

/-- `WellTypedNet prog` is a single-step transition invariant (`Cslib.LTS.TrInv`) of
`camplLTS prog`. -/
theorem wellTypedNet_trInv (prog : Program) :
    (camplLTS prog).TrInv (WellTypedNet prog) :=
  fun _ _ _ hstep hw ↦ subject_reduction hw hstep

/-- `WellTypedNet prog` is a multi-step transition invariant (`Cslib.LTS.MTrInv`) of
`camplLTS prog`, derived directly via `Cslib.LTS.mtrInv_of_trInv`. -/
theorem wellTypedNet_mtrInv (prog : Program) :
    (camplLTS prog).MTrInv (WellTypedNet prog) :=
  Cslib.LTS.mtrInv_of_trInv (wellTypedNet_trInv prog)

/-- **End-to-End Acyclicity and Deadlock Freedom (`arXiv:2605.09491` §1, lines 192–197)**:
every runtime network reachable (`Cslib.LTS.CanReach`) from a well-typed closed top-level
`run :: | =>` process maintains an acyclic communication graph (`SimpleGraph.IsAcyclic`) and is
either halted or able to take a transition. -/
theorem reachable_acyclic_and_deadlock_free {prog : Program} {body : Proc} {net : Network}
    (hprog : ProgWellTyped prog) (hbody : HasType prog [] [] [] body)
    (hreach : (camplLTS prog).CanReach (initNetwork body) net) :
    net.commGraph.IsAcyclic ∧
      (net.IsHalted ∨ ∃ μ net', (camplLTS prog).Tr net μ net') := by
  rcases hreach with ⟨μs, hmtr⟩
  have hw : WellTypedNet prog net :=
    wellTypedNet_mtrInv prog (initNetwork body) μs net hmtr
      (wellTypedNet_initNetwork hprog hbody)
  exact ⟨hw.acyclic, deadlock_freedom hw⟩

/-- **End-to-End Strong Normalization for Formal Recursion-Free CaMPL
(`arXiv:2605.09491` Abstract L170–171, §1 L195–196)**: starting from any well-typed recursion-free
closed top-level `run :: | =>` process, no infinite execution (`Cslib.LTS.OmegaExecution`) exists,
and there exists a finite terminating trace of length `≤ procSize body` ending in a halted
network. -/
theorem reachable_terminates_of_recursionFree {prog : Program} {body : Proc}
    (hprog : ProgWellTyped prog) (hbody : HasType prog [] [] [] body)
    (hrf : body.IsRecursionFree) :
    (¬ ∃ ss μs, (camplLTS prog).OmegaExecution ss μs ∧ ss 0 = initNetwork body) ∧
    (∃ μs net', (camplLTS prog).MTr (initNetwork body) μs net' ∧
      net'.IsHalted ∧ μs.length ≤ procSize body) := by
  have hrf₀ : RecursionFreeNet (initNetwork body) := by
    intro u hu
    simp only [initNetwork_procs, List.mem_singleton] at hu
    subst hu
    exact hrf
  refine ⟨formal_livelock_freedom hrf₀, ?_⟩
  have hgo : ∀ (k : ℕ) (net : Network), WellTypedNet prog net → RecursionFreeNet net →
      networkSize net ≤ k →
      ∃ μs net', (camplLTS prog).MTr net μs net' ∧ net'.IsHalted ∧ μs.length ≤ networkSize net := by
    intro k
    induction k with
    | zero =>
      intro net hw hrfN hle
      rcases deadlock_freedom hw with hhalt | ⟨μ, net', hstep⟩
      · exact ⟨[], net, .refl, hhalt, Nat.zero_le _⟩
      · exfalso
        have hlt := step_decreases_networkSize hrfN hstep
        omega
    | succ k ih =>
      intro net hw hrfN hle
      rcases deadlock_freedom hw with hhalt | ⟨μ, net', hstep⟩
      · exact ⟨[], net, .refl, hhalt, Nat.zero_le _⟩
      · have hw' := subject_reduction hw hstep
        have hrf' := recursionFreeNet_trInv prog net μ net' hstep hrfN
        have hlt := step_decreases_networkSize hrfN hstep
        obtain ⟨μs, net'', hmtr, hhalt, hlen⟩ := ih net' hw' hrf' (by omega)
        exact ⟨μ :: μs, net'', .stepL hstep hmtr, hhalt, by simp; omega⟩
  have hsz : networkSize (initNetwork body) = procSize body := networkSize_initNetwork body
  obtain ⟨μs, net', hmtr, hhalt, hlen⟩ :=
    hgo (procSize body) (initNetwork body) (wellTypedNet_initNetwork hprog hbody) hrf₀ (by omega)
  exact ⟨μs, net', hmtr, hhalt, hsz ▸ hlen⟩

/-!
## Linear-Actegory Denotational Soundness (`BoolAlgObj B`)
-/

/-- Interpret a sequential type in a Boolean-algebra linear actegory `BoolAlgObj B` using an
atom assignment `ρS` on base sequential types. -/
@[expose]
def interpSeqType {B : Type u} (ρS : SeqType → BoolAlgObj B) :
    SeqType → BoolAlgObj B :=
  ρS

/-- Interpret a CaMPL channel type in the `LinearActegory` `BoolAlgObj B` (`TopBot ↦ ⊤`,
`Neg c ↦ cᶜ`, `Put(a | c) ↦ ρS a ⊙ₗ ⟦c⟧`, `Get(a | c) ↦ (op (ρS a)) ⊙ₗ ⟦c⟧`,
`(*) ↦ ⊗`, `(+) ↦ ⅋`). -/
@[expose]
def interpChanType {B : Type u} [BooleanAlgebra B] (ρS : SeqType → BoolAlgObj B)
    (ρP : String → BoolAlgObj B) : ChanType → BoolAlgObj B
  | .topBot => 𝟙_ (BoolAlgObj B)
  | .neg c => ⟨(interpChanType ρS ρP c).valᶜ⟩
  | .put a c => ρS a ⊙ₗ interpChanType ρS ρP c
  | .get a c => (Opposite.op (ρS a)) ⊙ₗ interpChanType ρS ρP c
  | .tensor c₁ c₂ => interpChanType ρS ρP c₁ ⊗ interpChanType ρS ρP c₂
  | .par c₁ c₂ => ParMonoidalStruct.parObj (interpChanType ρS ρP c₁) (interpChanType ρS ρP c₂)
  | .protocol name _ => ρP name
  | .coprotocol name _ => ⟨(ρP name).valᶜ⟩

/-- Tensor product of a list of input channel types in `BoolAlgObj B`. -/
@[expose]
def interpInCtx {B : Type u} [BooleanAlgebra B] (ρS : SeqType → BoolAlgObj B)
    (ρP : String → BoolAlgObj B) : List ChanType → BoolAlgObj B
  | [] => 𝟙_ (BoolAlgObj B)
  | c :: cs => interpChanType ρS ρP c ⊗ interpInCtx ρS ρP cs

/-- Par product of a list of output channel types in `BoolAlgObj B`. -/
@[expose]
def interpOutCtx {B : Type u} [BooleanAlgebra B] (ρS : SeqType → BoolAlgObj B)
    (ρP : String → BoolAlgObj B) : List ChanType → BoolAlgObj B
  | [] => ParMonoidalStruct.parUnit
  | c :: cs => ParMonoidalStruct.parObj (interpChanType ρS ρP c) (interpOutCtx ρS ρP cs)

/-- Appending input channel contexts corresponds to meet (`⊗`) in `BoolAlgObj B`. -/
theorem interpInCtx_append {B : Type u} [BooleanAlgebra B]
    (ρS : SeqType → BoolAlgObj B) (ρP : String → BoolAlgObj B) (l₁ l₂ : List ChanType) :
    (interpInCtx ρS ρP (l₁ ++ l₂)).val =
      (interpInCtx ρS ρP l₁).val ⊓ (interpInCtx ρS ρP l₂).val := by
  induction l₁ with
  | nil => change _ = ⊤ ⊓ _; simp
  | cons hd tl ih =>
    change (interpChanType ρS ρP hd).val ⊓ (interpInCtx ρS ρP (tl ++ l₂)).val =
      ((interpChanType ρS ρP hd).val ⊓ (interpInCtx ρS ρP tl).val) ⊓ (interpInCtx ρS ρP l₂).val
    rw [ih, inf_assoc]

/-- Appending output channel contexts corresponds to join (`⅋`) in `BoolAlgObj B`. -/
theorem interpOutCtx_append {B : Type u} [BooleanAlgebra B]
    (ρS : SeqType → BoolAlgObj B) (ρP : String → BoolAlgObj B) (l₁ l₂ : List ChanType) :
    (interpOutCtx ρS ρP (l₁ ++ l₂)).val =
      (interpOutCtx ρS ρP l₁).val ⊔ (interpOutCtx ρS ρP l₂).val := by
  induction l₁ with
  | nil => change _ = ⊥ ⊔ _; simp
  | cons hd tl ih =>
    change (interpChanType ρS ρP hd).val ⊔ (interpOutCtx ρS ρP (tl ++ l₂)).val =
      ((interpChanType ρS ρP hd).val ⊔ (interpOutCtx ρS ρP tl).val) ⊔ (interpOutCtx ρS ρP l₂).val
    rw [ih, sup_assoc]

/-- **Categorical Soundness Theorem (`arXiv:2605.09491` §1)**: every multiplicative CaMPL sequent
derivation `MLLDeriv ins outs` denotes a morphism `interpInCtx ins ⟶ interpOutCtx outs` in the
linear actegory `BoolAlgObj B`, interpreting `plug` via the linear-distributive cut
`plugCompose`. -/
def MLLDeriv.toBoolAlgHom {B : Type u} [BooleanAlgebra B]
    (ρS : SeqType → BoolAlgObj B) (ρP : String → BoolAlgObj B) :
    {ins outs : List ChanType} → MLLDeriv ins outs →
      (interpInCtx ρS ρP ins ⟶ interpOutCtx ρS ρP outs)
  | _, _, .halt =>
    boolAlgObjHomOfLe (by
      change (⊤ : B) ≤ ⊤ ⊔ ⊥
      simp)
  | _, _, .close d =>
    let f := d.toBoolAlgHom ρS ρP
    boolAlgObjHomOfLe (by
      change (⊤ : B) ⊓ (interpInCtx ρS ρP _).val ≤ (interpOutCtx ρS ρP _).val
      simpa using boolAlgObj_le_of_hom f)
  | _, _, .ident c _ =>
    boolAlgObjHomOfLe (by
      change (interpChanType ρS ρP c).val ⊓ ⊤ ≤ (interpChanType ρS ρP c).val ⊔ ⊥
      simp)
  | _, _, .negL (c := c) (ins := ins) (outs := outs) d =>
    let f := d.toBoolAlgHom ρS ρP
    boolAlgObjHomOfLe (by
      have hf : (interpInCtx ρS ρP ins).val ≤
          (interpChanType ρS ρP c).val ⊔ (interpOutCtx ρS ρP outs).val :=
        boolAlgObj_le_of_hom f
      change (interpChanType ρS ρP c).valᶜ ⊓ (interpInCtx ρS ρP ins).val ≤
        (interpOutCtx ρS ρP outs).val
      calc (interpChanType ρS ρP c).valᶜ ⊓ (interpInCtx ρS ρP ins).val
          ≤ (interpChanType ρS ρP c).valᶜ ⊓
              ((interpChanType ρS ρP c).val ⊔ (interpOutCtx ρS ρP outs).val) :=
            inf_le_inf_left _ hf
        _ = ((interpChanType ρS ρP c).valᶜ ⊓ (interpChanType ρS ρP c).val) ⊔
              ((interpChanType ρS ρP c).valᶜ ⊓ (interpOutCtx ρS ρP outs).val) := inf_sup_left ..
        _ ≤ (interpOutCtx ρS ρP outs).val := by simp)
  | _, _, .negR (c := c) (ins := ins) (outs := outs) d =>
    let f := d.toBoolAlgHom ρS ρP
    boolAlgObjHomOfLe (by
      have hf : (interpChanType ρS ρP c).val ⊓ (interpInCtx ρS ρP ins).val ≤
          (interpOutCtx ρS ρP outs).val := boolAlgObj_le_of_hom f
      change (interpInCtx ρS ρP ins).val ≤
        (interpChanType ρS ρP c).valᶜ ⊔ (interpOutCtx ρS ρP outs).val
      calc (interpInCtx ρS ρP ins).val
          = ((interpChanType ρS ρP c).valᶜ ⊔ (interpChanType ρS ρP c).val) ⊓
              (interpInCtx ρS ρP ins).val := by simp
        _ = ((interpChanType ρS ρP c).valᶜ ⊓ (interpInCtx ρS ρP ins).val) ⊔
              ((interpChanType ρS ρP c).val ⊓ (interpInCtx ρS ρP ins).val) := inf_sup_right ..
        _ ≤ (interpChanType ρS ρP c).valᶜ ⊔ (interpOutCtx ρS ρP outs).val :=
            sup_le_sup inf_le_left hf)
  | _, _, .forkTensor (c₁ := c₁) (c₂ := c₂) (ins₁ := ins₁) (ins₂ := ins₂)
      (outs₁ := outs₁) (outs₂ := outs₂) d₁ d₂ =>
    let f₁ := d₁.toBoolAlgHom ρS ρP
    let f₂ := d₂.toBoolAlgHom ρS ρP
    boolAlgObjHomOfLe (by
      have hf₁ : (interpInCtx ρS ρP ins₁).val ≤
          (interpChanType ρS ρP c₁).val ⊔ (interpOutCtx ρS ρP outs₁).val :=
        boolAlgObj_le_of_hom f₁
      have hf₂ : (interpInCtx ρS ρP ins₂).val ≤
          (interpChanType ρS ρP c₂).val ⊔ (interpOutCtx ρS ρP outs₂).val :=
        boolAlgObj_le_of_hom f₂
      rw [interpInCtx_append]
      change _ ≤ ((interpChanType ρS ρP c₁).val ⊓ (interpChanType ρS ρP c₂).val) ⊔
        (interpOutCtx ρS ρP (outs₁ ++ outs₂)).val
      rw [interpOutCtx_append]
      calc (interpInCtx ρS ρP ins₁).val ⊓ (interpInCtx ρS ρP ins₂).val
          ≤ ((interpChanType ρS ρP c₁).val ⊔ (interpOutCtx ρS ρP outs₁).val) ⊓
              ((interpChanType ρS ρP c₂).val ⊔ (interpOutCtx ρS ρP outs₂).val) :=
            inf_le_inf hf₁ hf₂
        _ ≤ ((interpChanType ρS ρP c₁).val ⊓ (interpChanType ρS ρP c₂).val) ⊔
              ((interpOutCtx ρS ρP outs₁).val ⊔ (interpOutCtx ρS ρP outs₂).val) := by
            rw [inf_sup_left, inf_sup_right, inf_sup_right]
            refine sup_le (sup_le le_sup_left ?_) (sup_le ?_ ?_)
            · exact le_trans inf_le_left (le_trans le_sup_left le_sup_right)
            · exact le_trans inf_le_right (le_trans le_sup_right le_sup_right)
            · exact le_trans inf_le_left (le_trans le_sup_left le_sup_right))
  | _, _, .splitTensor (c₁ := c₁) (c₂ := c₂) (ins := ins) (outs := outs) d =>
    let f := d.toBoolAlgHom ρS ρP
    boolAlgObjHomOfLe (by
      have hf : (interpChanType ρS ρP c₁).val ⊓
          ((interpChanType ρS ρP c₂).val ⊓ (interpInCtx ρS ρP ins).val) ≤
          (interpOutCtx ρS ρP outs).val := boolAlgObj_le_of_hom f
      change ((interpChanType ρS ρP c₁).val ⊓ (interpChanType ρS ρP c₂).val) ⊓
        (interpInCtx ρS ρP ins).val ≤ (interpOutCtx ρS ρP outs).val
      rw [inf_assoc]
      exact hf)
  | _, _, .splitPar (c₁ := c₁) (c₂ := c₂) (ins := ins) (outs := outs) d =>
    let f := d.toBoolAlgHom ρS ρP
    boolAlgObjHomOfLe (by
      have hf : (interpInCtx ρS ρP ins).val ≤
          (interpChanType ρS ρP c₁).val ⊔
            ((interpChanType ρS ρP c₂).val ⊔ (interpOutCtx ρS ρP outs).val) :=
        boolAlgObj_le_of_hom f
      change (interpInCtx ρS ρP ins).val ≤
        ((interpChanType ρS ρP c₁).val ⊔ (interpChanType ρS ρP c₂).val) ⊔
          (interpOutCtx ρS ρP outs).val
      rw [sup_assoc]
      exact hf)
  | _, _, .forkPar (c₁ := c₁) (c₂ := c₂) (ins₁ := ins₁) (ins₂ := ins₂)
      (outs₁ := outs₁) (outs₂ := outs₂) d₁ d₂ =>
    let f₁ := d₁.toBoolAlgHom ρS ρP
    let f₂ := d₂.toBoolAlgHom ρS ρP
    boolAlgObjHomOfLe (by
      have hf₁ : (interpChanType ρS ρP c₁).val ⊓ (interpInCtx ρS ρP ins₁).val ≤
          (interpOutCtx ρS ρP outs₁).val := boolAlgObj_le_of_hom f₁
      have hf₂ : (interpChanType ρS ρP c₂).val ⊓ (interpInCtx ρS ρP ins₂).val ≤
          (interpOutCtx ρS ρP outs₂).val := boolAlgObj_le_of_hom f₂
      change ((interpChanType ρS ρP c₁).val ⊔ (interpChanType ρS ρP c₂).val) ⊓
        (interpInCtx ρS ρP (ins₁ ++ ins₂)).val ≤ (interpOutCtx ρS ρP (outs₁ ++ outs₂)).val
      rw [interpInCtx_append, interpOutCtx_append, inf_sup_right]
      refine sup_le ?_ ?_
      · exact le_trans (by rw [← inf_assoc]; exact inf_le_left) (le_trans hf₁ le_sup_left)
      · exact le_trans
          (by rw [inf_comm (interpInCtx ρS ρP ins₁).val, ← inf_assoc]; exact inf_le_left)
          (le_trans hf₂ le_sup_right))
  | _, _, .plug (c := c) (ins₁ := ins₁) (ins₂ := ins₂) (outs₁ := outs₁) (outs₂ := outs₂) d₁ d₂ =>
    let f₁ := d₁.toBoolAlgHom ρS ρP
    let f₂ := d₂.toBoolAlgHom ρS ρP
    let f₁Swapped : interpInCtx ρS ρP ins₁ ⟶
        ParMonoidalStruct.parObj (interpOutCtx ρS ρP outs₁) (interpChanType ρS ρP c) :=
      f₁ ≫ boolAlgObjHomOfLe (by change _ ⊔ _ ≤ _ ⊔ _; rw [sup_comm])
    let cut := plugCompose f₁Swapped f₂
    boolAlgObjHomOfLe (by
      rw [interpInCtx_append, interpOutCtx_append]
      exact boolAlgObj_le_of_hom cut)

end Papers.arxiv_2605_09491
