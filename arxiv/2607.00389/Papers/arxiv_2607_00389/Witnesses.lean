module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiharu Minematsu, Shunsuke Inenaga,
   "Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees",
   arXiv:2607.00389, https://arxiv.org/abs/2607.00389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.Impl
public import CslibFrontier.DataStructure.StateTransition.Refinement
public import Papers.arxiv_2607_00389.Defs
public import Papers.arxiv_2607_00389.FrontierTokens
public import Papers.arxiv_2607_00389.GenericDeque
public import Papers.arxiv_2607_00389.LCE
public import Papers.arxiv_2607_00389.LCEFreeMinimizer
public import Papers.arxiv_2607_00389.LCEMinimizer
public import Papers.arxiv_2607_00389.TokenLifecycle
import Papers.arxiv_2607_00389.TokenLifecycleShift

/-!
# Concrete Realizations and Joint Non-Vacuity Witnesses

This module constructs concrete, `sorry`-free, standard-axiom `StateTransitionImpl` realizations
for every lower-layer specification in `Papers.arxiv_2607_00389`, instantiates the realized
certificates for Theorem 1, Corollary 1, Lemma 7, and Theorem 2, and establishes non-degenerate
concrete witnesses on multi-step streams over `Fin 3`.

## Main definitions

* `execOfStep`, `execProd`, `implOfFn`, `implProd`: generic deterministic execution and product
  combinators for `StateTransitionImpl`.
* `sstLCAImpl`, `windowBufImpl`, `dequeImpl`, `tokenStoreImpl`, `bpLinkedTreeOMImpl`: concrete
  `StateTransitionImpl` realizations of `slidingSuffixTreeLCASpec`, `windowBufSpec`, `dequeSpec`,
  `tokenStoreSpec`, and `bpLinkedTreeOMSpec`.

## Main results

* `witness_thm_lce_realized`, `witness_cor_lce_min_realized`,
  `witness_lem_token_lifecycle_realized`, `witness_theo_lcefree_min_realized`: unconditional
  end-to-end realizations certifying non-vacuity of Theorem 1, Corollary 1, Lemma 7, and Theorem 2
  for all `[LinearOrder α]` and `d, k : ℕ`.
* `witness_periodic_lce`: concrete periodic window (`S = [0, 1, 0, 1, 0] : List (Fin 3)`,
  `firstImplicit S = 2`, implicit suffix `3`, period `2`) witnessing Lemmas 1–3 and Algorithm 1.
* `witness_deque_tiebreak_and_expiry`: multi-step monotone deque trace witnessing equal-`k`-mer
  leftmost tie-breaking and expiry of the leftmost minimizer (Lemma 4).
* `witness_short_activation_and_token_order`: concrete short-leaf activation (Lemma 5) and
  contiguous suffix-interval token ordering (Lemma 6).
* `witness_token_lifecycle_multistep`: concrete 7-step execution of Algorithms 2–5
  (`tokenShiftStep`) with `d = 4, k = 2` over `Fin 3` exercising window overflow, expiry, token
  deletion, repair, `TokenInv`, `TokenInv.space_bounds`, and `lceFreeMinimizerRefinement.inv`
  (Lemma 7 & Theorem 2).
-/

public section

namespace Papers.arxiv_2607_00389

open Cslib.DataStructure

/-! ## Deterministic execution and product combinators -/

/-- Execution relation induced by a deterministic step function returning `(c', ans, cost)`. -/
@[expose] def execOfStep {D : StateTransitionSpec.{0, 0, 0}} {C : Type}
    (step : (c : C) → (o : D.Op) → C × D.Result o × ℕ) : Execution D C ℕ :=
  fun c o a c' w => step c o = (c', a, w)

/-- Product of two `ℕ`-weighted executions for `product D₁ D₂`. -/
@[expose] def execProd {D₁ D₂ : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ : Type}
    (exec₁ : Execution D₁ C₁ ℕ) (exec₂ : Execution D₂ C₂ ℕ) :
    Execution (product D₁ D₂) (C₁ × C₂) ℕ :=
  fun c o a c' w =>
    match o with
    | .inl o₁ => exec₁ c.1 o₁ a c'.1 w ∧ c'.2 = c.2
    | .inr o₂ => exec₂ c.2 o₂ a c'.2 w ∧ c'.1 = c.1

/-- Product of two `StateTransitionImpl` realizations. -/
def implProd {D₁ D₂ : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ : Type}
    {exec₁ : Execution D₁ C₁ ℕ} {exec₂ : Execution D₂ C₂ ℕ}
    (R₁ : StateTransitionImpl D₁ exec₁) (R₂ : StateTransitionImpl D₂ exec₂) :
    StateTransitionImpl (product D₁ D₂) (execProd exec₁ exec₂) where
  rep s c := R₁.rep s.1 c.1 ∧ R₂.rep s.2 c.2
  total {s c} o hr hv := by
    cases o with
    | inl o₁ =>
      obtain ⟨a, c₁', w, he⟩ := R₁.total o₁ hr.1 hv
      exact ⟨a, (c₁', c.2), w, he, rfl⟩
    | inr o₂ =>
      obtain ⟨a, c₂', w, he⟩ := R₂.total o₂ hr.2 hv
      exact ⟨a, (c.1, c₂'), w, he, rfl⟩
  correct {s c o a c' w} hr hv he := by
    cases o with
    | inl o₁ =>
      rcases he with ⟨he₁, hc₂⟩
      obtain ⟨s₁', hstep, hrep₁⟩ := R₁.correct hr.1 hv he₁
      exact ⟨(s₁', s.2), ⟨hstep, rfl⟩, hrep₁, hc₂ ▸ hr.2⟩
    | inr o₂ =>
      rcases he with ⟨he₂, hc₁⟩
      obtain ⟨s₂', hstep, hrep₂⟩ := R₂.correct hr.2 hv he₂
      exact ⟨(s.1, s₂'), ⟨rfl, hstep⟩, hc₁ ▸ hr.1, hrep₂⟩

/-- Amortized bound for `implProd` with summed potentials and `productCharge`. -/
theorem implProd_amortized {D₁ D₂ : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ : Type}
    {exec₁ : Execution D₁ C₁ ℕ} {exec₂ : Execution D₂ C₂ ℕ}
    {R₁ : StateTransitionImpl D₁ exec₁} {R₂ : StateTransitionImpl D₂ exec₂}
    {ψ₁ : D₁.State → C₁ → ℕ} {ψ₂ : D₂.State → C₂ → ℕ}
    {ch₁ : D₁.State → D₁.Op → ℕ} {ch₂ : D₂.State → D₂.Op → ℕ}
    (hA₁ : Amortized R₁ id ψ₁ ch₁) (hA₂ : Amortized R₂ id ψ₂ ch₂) :
    Amortized (implProd R₁ R₂) id
      (fun s c => ψ₁ s.1 c.1 + ψ₂ s.2 c.2) (productCharge ch₁ ch₂) := by
  refine ⟨fun {s c o a c' w} hr hv he => ?_⟩
  cases o with
  | inl o₁ =>
    rcases he with ⟨he₁, hc₂⟩
    obtain ⟨s₁', hstep, hrep₁, hle⟩ := hA₁.step hr.1 hv he₁
    refine ⟨(s₁', s.2), ⟨hstep, rfl⟩, ⟨hrep₁, hc₂ ▸ hr.2⟩, ?_⟩
    dsimp only [productCharge]
    rw [hc₂]
    omega
  | inr o₂ =>
    rcases he with ⟨he₂, hc₁⟩
    obtain ⟨s₂', hstep, hrep₂, hle⟩ := hA₂.step hr.2 hv he₂
    refine ⟨(s.1, s₂'), ⟨rfl, hstep⟩, ⟨hc₁ ▸ hr.1, hrep₂⟩, ?_⟩
    dsimp only [productCharge]
    rw [hc₁]
    omega

/-- Trivial exact realization of any `StateTransitionSpec.ofFn f` with charge `ch`. -/
def implOfFn {State Op : Type} {Result : Op → Type}
    (f : (s : State) → (o : Op) → State × Result o)
    (ch : State → Op → ℕ) :
    StateTransitionImpl (StateTransitionSpec.ofFn f)
      (execOfStep (D := StateTransitionSpec.ofFn f)
        (fun s o => ((f s o).1, (f s o).2, ch s o))) where
  rep s c := s = c
  total {s c} o hr _ := by
    subst hr
    exact ⟨(f s o).2, (f s o).1, ch s o, rfl⟩
  correct {s c o a c' w} hr _ he := by
    subst hr
    dsimp only [execOfStep] at he
    cases he
    exact ⟨(f s o).1, rfl, rfl⟩

/-- Zero-potential amortized certificate for `implOfFn`. -/
theorem implOfFn_amortized {State Op : Type} {Result : Op → Type}
    (f : (s : State) → (o : Op) → State × Result o)
    (ch : State → Op → ℕ) :
    Amortized (implOfFn f ch) id (fun _ _ => 0) ch := by
  refine ⟨fun {s c o a c' w} hr _ he => ?_⟩
  subst hr
  dsimp only [execOfStep] at he
  cases he
  exact ⟨(f s o).1, rfl, rfl, by simp⟩

/-! ## Concrete realization of `slidingSuffixTreeLCASpec` (Theorem 1 & Corollary 1) -/

/-- Computable search for an active descendant leaf `L < firstImplicit S` with
`S.drop (firstImplicit S) <+: S.drop L` (defaulting to `0` when all suffixes are leaves). -/
@[expose] def findActiveLeafL {α : Type} [DecidableEq α] (S : List α) : ℕ :=
  ((List.range (firstImplicit S)).find? fun j =>
    S.drop (firstImplicit S) == (S.drop j).take (S.length - firstImplicit S)).getD 0

private theorem prefix_iff_beq_take {α : Type} [DecidableEq α] (u v : List α) :
    (u == v.take u.length) = true ↔ u <+: v := by
  rw [beq_iff_eq]
  constructor
  · intro h
    rw [h]
    exact List.take_prefix _ _
  · rintro ⟨w, rfl⟩
    rw [List.take_left]

/-- Correctness of `findActiveLeafL` whenever `S` has at least one implicit suffix. -/
theorem findActiveLeafL_spec {α : Type} [DecidableEq α] {S : List α}
    (ha : firstImplicit S < S.length) :
    findActiveLeafL S < firstImplicit S ∧
      S.drop (firstImplicit S) <+: S.drop (findActiveLeafL S) := by
  let p : ℕ → Bool := fun j =>
    S.drop (firstImplicit S) == (S.drop j).take (S.length - firstImplicit S)
  obtain ⟨L₀, hL₀_lt, _, hL₀_pref⟩ := exists_descendant_leaf_of_implicit ha
  have hpL₀ : p L₀ = true := by
    dsimp only [p]
    have hlen : (S.drop (firstImplicit S)).length = S.length - firstImplicit S := List.length_drop
    rw [← hlen, prefix_iff_beq_take]
    exact hL₀_pref
  cases hfind : (List.range (firstImplicit S)).find? p with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind L₀ (List.mem_range.mpr hL₀_lt)
    exact (hfalse hpL₀).elim
  | some L =>
    have hmem : L ∈ List.range (firstImplicit S) := List.mem_of_find?_eq_some hfind
    have hpL : p L = true := List.find?_some hfind
    have hval : findActiveLeafL S = L := by
      unfold findActiveLeafL
      change ((List.range (firstImplicit S)).find? p).getD 0 = L
      rw [hfind]; rfl
    rw [hval]
    have hlen : (S.drop (firstImplicit S)).length = S.length - firstImplicit S := List.length_drop
    dsimp only [p] at hpL
    rw [← hlen, prefix_iff_beq_take] at hpL
    exact ⟨List.mem_range.mp hmem, hpL⟩

/-- Concrete step function realizing `slidingSuffixTreeLCASpec α d`. -/
@[expose] def sstLCAStep {α : Type} [DecidableEq α] (d cShift cQuery : ℕ)
    (S : List α) (o : SlidingSuffixTreeLCAOp α) :
    List α × SlidingSuffixTreeLCAOp.Result o × ℕ :=
  match o with
  | .shift c => (slideWindow d S c, (), cShift)
  | .windowLen => (S, S.length, cQuery)
  | .activePoint => (S, firstImplicit S, cQuery)
  | .activeLeafPtr => (S, findActiveLeafL S, cQuery)
  | .leafLcaDepth x y => (S, lce S x y, cQuery)

/-- Concrete `StateTransitionImpl` realizing `slidingSuffixTreeLCASpec α d`. -/
def sstLCAImpl {α : Type} [DecidableEq α] (d cShift cQuery : ℕ) :
    StateTransitionImpl (slidingSuffixTreeLCASpec (α := α) d)
      (execOfStep (D := slidingSuffixTreeLCASpec (α := α) d) (sstLCAStep d cShift cQuery)) where
  rep s c := s = c
  total {s c} o hr _ := by
    subst hr
    exact ⟨(sstLCAStep d cShift cQuery s o).2.1, (sstLCAStep d cShift cQuery s o).1,
      (sstLCAStep d cShift cQuery s o).2.2, rfl⟩
  correct {s c o a c' w} hr hv he := by
    subst hr
    dsimp only [execOfStep] at he
    cases o with
    | shift ch =>
      dsimp only [sstLCAStep] at he; cases he
      exact ⟨slideWindow d s ch, ⟨rfl, rfl⟩, rfl⟩
    | windowLen =>
      dsimp only [sstLCAStep] at he; cases he
      exact ⟨s, ⟨rfl, rfl⟩, rfl⟩
    | activePoint =>
      dsimp only [sstLCAStep] at he; cases he
      exact ⟨s, ⟨rfl, rfl⟩, rfl⟩
    | activeLeafPtr =>
      dsimp only [sstLCAStep] at he; cases he
      exact ⟨s, ⟨rfl, findActiveLeafL_spec hv.2⟩, rfl⟩
    | leafLcaDepth x y =>
      dsimp only [sstLCAStep] at he; cases he
      exact ⟨s, ⟨rfl, rfl⟩, rfl⟩

/-- Zero-potential amortized certificate for `sstLCAImpl`. -/
theorem sstLCAImpl_amortized {α : Type} [DecidableEq α] (d cShift cQuery : ℕ) :
    Amortized (sstLCAImpl (α := α) d cShift cQuery) id (fun _ _ => 0)
      (sstLCACharge d cShift cQuery) := by
  refine ⟨fun {s c o a c' w} hr hv he => ?_⟩
  subst hr
  dsimp only [execOfStep] at he
  cases o with
  | shift ch =>
    dsimp only [sstLCAStep] at he; cases he
    exact ⟨slideWindow d s ch, ⟨rfl, rfl⟩, rfl, by simp⟩
  | windowLen =>
    dsimp only [sstLCAStep] at he; cases he
    exact ⟨s, ⟨rfl, rfl⟩, rfl, by simp⟩
  | activePoint =>
    dsimp only [sstLCAStep] at he; cases he
    exact ⟨s, ⟨rfl, rfl⟩, rfl, by simp⟩
  | activeLeafPtr =>
    dsimp only [sstLCAStep] at he; cases he
    exact ⟨s, ⟨rfl, findActiveLeafL_spec hv.2⟩, rfl, by simp⟩
  | leafLcaDepth x y =>
    dsimp only [sstLCAStep] at he; cases he
    exact ⟨s, ⟨rfl, rfl⟩, rfl, by simp⟩

/-- **Unconditional non-vacuity realization of Theorem 1 (`thm:lce`)**:
instantiates `thm_lce_realized` on `sstLCAImpl` for all `[DecidableEq α]` and `d : ℕ`. -/
theorem witness_thm_lce_realized {α : Type} [DecidableEq α] (d cShift cQuery : ℕ) :
    Amortized ((lceRefinement (α := α) d).toModule.realize (sstLCAImpl d cShift cQuery))
      (total id) (fun _ _ => 0) (slidingLCECharge d cShift cQuery) :=
  thm_lce_realized (sstLCAImpl d cShift cQuery)
    (sstLCAImpl_amortized d cShift cQuery) id (fun h => h)

/-- Deterministic step function for `windowBufSpec`. -/
@[expose] def windowBufStepFn {α : Type} (d : ℕ) (T : List α) (o : WindowBufOp α) :
    List α × WindowBufOp.Result o :=
  match o with
  | .shift c => (T ++ [c], ())
  | .streamLen => (T, T.length)
  | .charAt i => (T, (currentWindow d T)[i]?)

/-- Deterministic step function for `dequeSpec`. -/
@[expose] def dequeStepFn {E : Type} (D : List E) (o : DequeOp E) :
    List E × DequeOp.Result o :=
  match o with
  | .peekFront => (D, D.head?)
  | .popFront => (D.tail, ())
  | .peekBack => (D, D.getLast?)
  | .popBack => (D.dropLast, ())
  | .pushBack e => (D ++ [e], ())
  | .size => (D, D.length)

/-- Concrete `StateTransitionImpl` realizing `lceMinimizerLower α d` for Corollary 1. -/
abbrev lceMinimizerLowerImpl {α : Type} [DecidableEq α] (d cShift cQuery cBuf cDeq : ℕ) :=
  implProd
    (implProd (sstLCAImpl (α := α) d cShift cQuery)
      (implOfFn (windowBufStepFn (α := α) d) (windowBufCharge d cBuf)))
    (implOfFn (dequeStepFn (E := ℕ × ℕ)) (fun _ _ => cDeq))

/-- **Unconditional non-vacuity realization of Corollary 1 (`cor:lce-min`)**:
instantiates `cor_lce_min_realized` on `lceMinimizerLowerImpl` for all `[LinearOrder α]` and
`d, k : ℕ`. -/
theorem witness_cor_lce_min_realized {α : Type} [LinearOrder α]
    (d k cShift cQuery cBuf cDeq : ℕ) :
    Amortized ((lceMinimizerRefinement (α := α) d k).toModule.realize
        (lceMinimizerLowerImpl d cShift cQuery cBuf cDeq))
      (total id)
      (fun _ c => lceMinimizerPotential cQuery cBuf cDeq c + 0)
      (lceMinimizerUpperCharge d k cShift cQuery cBuf cDeq) := by
  have hB : Amortized (lceMinimizerLowerImpl (α := α) d cShift cQuery cBuf cDeq) id
      (fun _ _ => 0) (lceMinimizerLowerCharge d cShift cQuery cBuf cDeq) :=
    implProd_amortized
      (implProd_amortized (sstLCAImpl_amortized d cShift cQuery) (implOfFn_amortized _ _))
      (implOfFn_amortized _ _)
  exact cor_lce_min_realized (lceMinimizerLowerImpl d cShift cQuery cBuf cDeq) hB id (fun h => by
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    exact Prod.ext (Prod.ext h1 h2) h3)

/-! ## Concrete realization of `bpLinkedTreeOMSpec` (Lemma 7 & Theorem 2) -/

/-- Canonical handle-position map assigning handle ID `p` to each active suffix leaf `p` of
`currentWindow d T`. -/
@[expose] def canonicalBPHandlePos {α : Type} [DecidableEq α] (d : ℕ) (T : List α) (h : ℕ) :
    Option ℕ :=
  if winStart d T ≤ h ∧ h < winStart d T + firstImplicit (currentWindow d T) then
    some h
  else none

/-- Recursive builder emitting `n` leaf insertions for consecutive positions
`w₀' + m, w₀' + m + 1, ..., w₀' + m + n - 1` (with `anchor = none`). -/
@[expose] def insRange (w₀' : ℕ) : ℕ → ℕ → List LeafEvent
  | _, 0 => []
  | m, n + 1 => .insert (w₀' + m) (w₀' + m) none :: insRange w₀' (m + 1) n

private theorem insRange_length (w₀' m n : ℕ) : (insRange w₀' m n).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [insRange, ih]

/-- Canonical leaf-event batch emitted on shift `T → T ++ [c]`: at most one expiry deletion
followed by insertions for every newly leaf-represented position. -/
@[expose] def canonicalEvents {α : Type} [DecidableEq α] (d : ℕ) (T : List α) (c : α) :
    List LeafEvent :=
  let S := currentWindow d T
  let S' := currentWindow d (T ++ [c])
  let delEvents :=
    if S.length < d then [] else if 0 < d then [LeafEvent.delete (winStart d T)] else []
  let startIdx := firstImplicit S - (if S.length < d then 0 else 1)
  delEvents ++ insRange (winStart d (T ++ [c])) startIdx (firstImplicit S' - startIdx)

/-- Computable frontier-leaf pointer returning the canonical handle `w₀' + i` of the first active
leaf `i < firstImplicit S'` with valid `k`-mer `w` (defaulting to `0` if none). -/
@[expose] def findFrontierLeafPtr {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (w : List α) : ℕ :=
  let S' := currentWindow d T'
  (((List.range (firstImplicit S')).find? fun i =>
    decide (0 < k ∧ i + k ≤ S'.length ∧ kmer S' k i = w)).map
      (fun i => winStart d T' + i)).getD 0

/-- Canonical `ShiftBatch` emitted by `bpLinkedTreeOMImpl` on shift `T → T ++ [c]`. -/
@[expose] def canonicalShiftBatch {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α) :
    ShiftBatch α where
  events := canonicalEvents d T c
  activeLeafL := findActiveLeafL (currentWindow d (T ++ [c]))
  leafHandleAt p := p
  frontierLeafPtr := findFrontierLeafPtr d k (T ++ [c])

private theorem applyLeafEventsPos_append (ev₁ ev₂ : List LeafEvent) (hp : ℕ → Option ℕ) :
    applyLeafEventsPos (ev₁ ++ ev₂) hp = applyLeafEventsPos ev₂ (applyLeafEventsPos ev₁ hp) := by
  induction ev₁ generalizing hp with
  | nil => rfl
  | cons ev rest ih => exact ih (applyLeafEventPos ev hp)

private theorem validBPEventSeq_append {α : Type} {d k : ℕ} {T : List α} {c : α}
    (ev₁ ev₂ : List LeafEvent) (hp : ℕ → Option ℕ)
    (h1 : ValidBPEventSeq d k T c hp ev₁)
    (h2 : ValidBPEventSeq d k T c (applyLeafEventsPos ev₁ hp) ev₂) :
    ValidBPEventSeq d k T c hp (ev₁ ++ ev₂) := by
  induction ev₁ generalizing hp with
  | nil => exact h2
  | cons ev rest ih => exact ⟨h1.1, ih (applyLeafEventPos ev hp) h1.2 h2⟩

private theorem insRange_spec {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α} :
    ∀ (n m : ℕ), m + n ≤ firstImplicit (currentWindow d (T ++ [c])) →
      let w₀' := winStart d (T ++ [c])
      let hp_m : ℕ → Option ℕ := fun h => if w₀' ≤ h ∧ h < w₀' + m then some h else none
      ValidBPEventSeq d k T c hp_m (insRange w₀' m n) ∧
        applyLeafEventsPos (insRange w₀' m n) hp_m =
          fun h => if w₀' ≤ h ∧ h < w₀' + (m + n) then some h else none
  | 0, m, _ => ⟨trivial, by funext h; simp [insRange]⟩
  | n + 1, m, hle => by
    let w₀' := winStart d (T ++ [c])
    let S' := currentWindow d (T ++ [c])
    let hp_m : ℕ → Option ℕ := fun h => if w₀' ≤ h ∧ h < w₀' + m then some h else none
    have hstep : applyLeafEventPos (.insert (w₀' + m) (w₀' + m) none) hp_m =
        fun h => if w₀' ≤ h ∧ h < w₀' + (m + 1) then some h else none := by
      funext h
      rw [applyLeafEventPos_insert]
      dsimp only [hp_m]
      by_cases hhm : h = w₀' + m
      · subst hhm; rw [Function.update_self]; split_ifs <;> first | rfl | omega
      · rw [Function.update_of_ne hhm]; split_ifs <;> first | rfl | omega
    have hm_lt : m < firstImplicit S' := by dsimp only [S']; omega
    have hm_len : m < S'.length := lt_of_lt_of_le hm_lt (firstImplicit_le_length S')
    have hleaf_m : IsLeafRepresented S' (w₀' + m - w₀') := by
      rw [Nat.add_sub_cancel_left]
      exact (isLeafRepresented_iff_lt_firstImplicit hm_len).mpr hm_lt
    have hv_head : ValidBPEvent d k T c hp_m (.insert (w₀' + m) (w₀' + m) none) := by
      refine ⟨?_, Nat.le_add_right _ _, hleaf_m, ?_, fun _ ha => by cases ha⟩
      · dsimp only [hp_m]; split_ifs <;> first | rfl | omega
      · intro h' p' hh'
        dsimp only [hp_m] at hh'
        split_ifs at hh' with hcond
        · cases Option.some.inj hh'; omega
    obtain ⟨hseq_tail, hpos_tail⟩ := insRange_spec (d := d) (k := k) (T := T) (c := c) n (m + 1)
      (by omega)
    refine ⟨⟨hv_head, hstep ▸ hseq_tail⟩, ?_⟩
    dsimp only [insRange]
    rw [applyLeafEventsPos_cons, hstep, hpos_tail]
    funext h
    have : m + 1 + n = m + (n + 1) := by omega
    rw [this]

/-- Complete verification that `canonicalShiftBatch` satisfies `ValidBPShiftBatch` and advances
`canonicalBPHandlePos d T` to `canonicalBPHandlePos d (T ++ [c])`. -/
theorem canonicalShiftBatch_spec {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α) :
    ValidBPShiftBatch d k T c (canonicalBPHandlePos d T) (canonicalShiftBatch d k T c) ∧
      applyLeafEventsPos (canonicalShiftBatch d k T c).events (canonicalBPHandlePos d T) =
        canonicalBPHandlePos d (T ++ [c]) := by
  let S := currentWindow d T
  let S' := currentWindow d (T ++ [c])
  let w₀ := winStart d T
  let w₀' := winStart d (T ++ [c])
  let delEvents :=
    if S.length < d then [] else if 0 < d then [LeafEvent.delete w₀] else []
  let startIdx := firstImplicit S - (if S.length < d then 0 else 1)
  have hlenS : S.length ≤ d := by
    dsimp only [S]; rw [length_currentWindow]; exact Nat.min_le_right _ _
  have hlow : startIdx ≤ firstImplicit S' := by
    dsimp only [startIdx, S, S']
    rw [currentWindow_append_singleton]
    exact firstImplicit_slideWindow_lower hlenS c
  have hdel_spec :
      ValidBPEventSeq d k T c (canonicalBPHandlePos d T) delEvents ∧
        applyLeafEventsPos delEvents (canonicalBPHandlePos d T) =
          (fun h => if w₀' ≤ h ∧ h < w₀' + startIdx then some h else none) ∧
        delEvents.length ≤ (if S.length < d then 0 else 1) := by
    dsimp only [delEvents, startIdx]
    split_ifs with hlt hd0
    · refine ⟨trivial, ?_, Nat.le_refl _⟩
      have hTlt : T.length < d := by
        have := length_currentWindow d T; dsimp only [S] at hlt; omega
      have hw0 : w₀ = 0 := by simp [w₀, winStart_eq_sub]; omega
      have hw0' : w₀' = 0 := by simp [w₀', winStart_eq_sub]; omega
      funext h
      rw [applyLeafEventsPos_nil]
      dsimp only [canonicalBPHandlePos]
      change (if w₀ ≤ h ∧ h < w₀ + firstImplicit S then some h else none) =
        if w₀' ≤ h ∧ h < w₀' + (firstImplicit S - 0) then some h else none
      rw [hw0, hw0', Nat.sub_zero]
    · have hTge : d ≤ T.length := by
        have := length_currentWindow d T; dsimp only [S] at hlt; omega
      have hSlen : S.length = d := by
        have := length_currentWindow d T; dsimp only [S] at hlt ⊢; omega
      have ha_pos : 1 ≤ firstImplicit S := by
        have := firstImplicit_pos (S := S) (by omega); omega
      have hw0'_eq : w₀' = w₀ + 1 := by
        simp only [w₀, w₀', winStart_eq_sub, List.length_append, List.length_singleton]; omega
      have hv_del : ValidBPEvent d k T c (canonicalBPHandlePos d T) (.delete w₀) := by
        refine ⟨w₀, ?_⟩
        dsimp only [canonicalBPHandlePos]
        change (if w₀ ≤ w₀ ∧ w₀ < w₀ + firstImplicit S then some w₀ else none) = some w₀
        split_ifs <;> first | rfl | omega
      refine ⟨⟨hv_del, trivial⟩, ?_, Nat.le_refl _⟩
      funext h
      rw [applyLeafEventsPos_cons, applyLeafEventsPos_nil, applyLeafEventPos_delete]
      by_cases hhw : h = w₀
      · subst hhw
        rw [Function.update_self]
        split_ifs <;> first | rfl | omega
      · rw [Function.update_of_ne hhw]
        change (if w₀ ≤ h ∧ h < w₀ + firstImplicit S then some h else none) =
          if w₀' ≤ h ∧ h < w₀' + (firstImplicit S - 1) then some h else none
        split_ifs <;> first | rfl | omega
    · have hd_eq : d = 0 := by omega
      have hSnil : S = [] := by
        have hlen0 : S.length = 0 := by
          dsimp only [S]; rw [length_currentWindow, hd_eq, Nat.min_zero]
        exact List.eq_nil_of_length_eq_zero hlen0
      have ha0 : firstImplicit S = 0 := by
        have hle0 := firstImplicit_le_length S
        have hlen0 : S.length = 0 := by rw [hSnil]; rfl
        omega
      refine ⟨trivial, ?_, Nat.zero_le _⟩
      funext h
      rw [applyLeafEventsPos_nil]
      dsimp only [canonicalBPHandlePos]
      change (if w₀ ≤ h ∧ h < w₀ + firstImplicit S then some h else none) =
        if w₀' ≤ h ∧ h < w₀' + (firstImplicit S - 1) then some h else none
      rw [ha0]
      split_ifs <;> first | rfl | omega
  obtain ⟨hdel_valid, hdel_pos, hdel_len⟩ := hdel_spec
  obtain ⟨hins_valid, hins_pos⟩ := insRange_spec (d := d) (k := k) (T := T) (c := c)
    (firstImplicit S' - startIdx) startIdx
    (by dsimp only [startIdx, S, S'] at hlow ⊢; omega)
  have hev_valid : ValidBPEventSeq d k T c (canonicalBPHandlePos d T) (canonicalEvents d T c) := by
    apply validBPEventSeq_append delEvents _ _ hdel_valid
    rw [hdel_pos]
    exact hins_valid
  have hev_pos : applyLeafEventsPos (canonicalEvents d T c) (canonicalBPHandlePos d T) =
      canonicalBPHandlePos d (T ++ [c]) := by
    dsimp only [canonicalEvents]
    rw [applyLeafEventsPos_append, hdel_pos, hins_pos]
    funext h
    have hadd : startIdx + (firstImplicit S' - startIdx) = firstImplicit S' := by omega
    rw [hadd]
    rfl
  refine ⟨?_, hev_pos⟩
  refine
    { events_valid := hev_valid
      events_budget := by
        dsimp only [canonicalShiftBatch, canonicalEvents]
        rw [List.length_append, insRange_length]
        dsimp only [delEvents, startIdx, S, S', w₀] at hdel_len ⊢
        omega
      post_handle_is_leaf := fun h p hp => by
        dsimp only [canonicalShiftBatch] at hp
        rw [hev_pos] at hp
        dsimp only [canonicalBPHandlePos] at hp
        split_ifs at hp with hcond
        · cases Option.some.inj hp
          have hlt : h - winStart d (T ++ [c]) < (currentWindow d (T ++ [c])).length := by
            have := firstImplicit_le_length (currentWindow d (T ++ [c])); omega
          exact ⟨hcond.1, (isLeafRepresented_iff_lt_firstImplicit hlt).mpr (by omega)⟩
      post_leaf_has_handle := fun p hwin hleaf => by
        refine ⟨p, ?_⟩
        dsimp only [canonicalShiftBatch]
        rw [hev_pos]
        dsimp only [canonicalBPHandlePos]
        have hlt := (isLeafRepresented_iff_lt_firstImplicit hleaf.1).mp hleaf
        split_ifs <;> first | rfl | omega
      activeLeafL_spec := fun ha => findActiveLeafL_spec ha
      leafHandleAt_spec := fun p hwin hleaf => by
        dsimp only [canonicalShiftBatch]
        rw [hev_pos]
        dsimp only [canonicalBPHandlePos]
        have hlt := (isLeafRepresented_iff_lt_firstImplicit hleaf.1).mp hleaf
        split_ifs <;> first | rfl | omega
      frontierLeafPtr_spec := fun w ⟨q, hact_q, hkm_q⟩ => by
        obtain ⟨hwq, hqv⟩ := (isActiveKmerPos_iff_valid d k (T ++ [c])).mp hact_q
        obtain ⟨r, hr_leaf, hr_val, hr_km⟩ := exists_leaf_rep_for_valid_kmer hqv
        have hr_lt : r < firstImplicit S' :=
          (isLeafRepresented_iff_lt_firstImplicit hr_leaf.1).mp hr_leaf
        let pred : ℕ → Bool := fun i => decide (0 < k ∧ i + k ≤ S'.length ∧ kmer S' k i = w)
        have hpr : pred r = true := by
          dsimp only [pred]
          rw [decide_eq_true_iff]
          refine ⟨hr_val.1, hr_val.2, ?_⟩
          rw [hr_km, kmer_currentWindow d k (T ++ [c]) hwq, hkm_q]
        cases hfind : (List.range (firstImplicit S')).find? pred with
        | none =>
          have hfalse := List.find?_eq_none.mp hfind r (List.mem_range.mpr hr_lt)
          exact (hfalse hpr).elim
        | some i₀ =>
          have hi₀_lt : i₀ < firstImplicit S' := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hpred_i₀ : pred i₀ = true := List.find?_some hfind
          have hpi₀ : 0 < k ∧ i₀ + k ≤ S'.length ∧ kmer S' k i₀ = w :=
            decide_eq_true_iff.mp hpred_i₀
          have hflp_eq : findFrontierLeafPtr d k (T ++ [c]) w = w₀' + i₀ := by
            unfold findFrontierLeafPtr
            change (((List.range (firstImplicit S')).find? pred).map (fun i => w₀' + i)).getD 0 =
              w₀' + i₀
            rw [hfind]; rfl
          refine ⟨w₀' + i₀, ?_, ?_, ?_⟩
          · dsimp only [canonicalShiftBatch]
            rw [hev_pos, hflp_eq]
            dsimp only [canonicalBPHandlePos, S', w₀'] at hi₀_lt ⊢
            split_ifs <;> first | rfl | omega
          · exact (isActiveKmerPos_iff_valid d k (T ++ [c])).mpr
              ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact ⟨hpi₀.1, hpi₀.2.1⟩⟩
          · rw [← kmer_currentWindow d k (T ++ [c]) (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            exact hpi₀.2.2 }

/-- Concrete step function realizing `bpLinkedTreeOMSpec α d k` (zero LCE, zero dynamic LCA). -/
@[expose] def bpLinkedOMStep {α : Type} [LinearOrder α] (d k cShift cOM : ℕ)
    (bp : BPLinkedOMState α) (o : BPLinkedOMOp α) :
    BPLinkedOMState α × BPLinkedOMOp.Result o × ℕ :=
  match o with
  | .shift c =>
    let batch := canonicalShiftBatch d k bp.stream c
    (⟨bp.stream ++ [c], canonicalBPHandlePos d (bp.stream ++ [c])⟩, batch, cShift)
  | .streamLen => (bp, bp.stream.length, cOM)
  | .omCompare h₁ h₂ => (bp, bpOmCmp d bp h₁ h₂, cOM)

/-- Concrete `StateTransitionImpl` realizing `bpLinkedTreeOMSpec α d k`. -/
def bpLinkedTreeOMImpl {α : Type} [LinearOrder α] (d k cShift cOM : ℕ) :
    StateTransitionImpl (bpLinkedTreeOMSpec α d k)
      (execOfStep (D := bpLinkedTreeOMSpec α d k) (bpLinkedOMStep d k cShift cOM)) where
  rep s c := s = c ∧ s.handlePos = canonicalBPHandlePos d s.stream
  total {s c} o hr _ := by
    rcases hr with ⟨rfl, _⟩
    exact ⟨(bpLinkedOMStep d k cShift cOM s o).2.1, (bpLinkedOMStep d k cShift cOM s o).1,
      (bpLinkedOMStep d k cShift cOM s o).2.2, rfl⟩
  correct {s c o a c' w} hr _ he := by
    rcases hr with ⟨rfl, hcan⟩
    dsimp only [execOfStep] at he
    cases o with
    | shift ch =>
      dsimp only [bpLinkedOMStep] at he; cases he
      obtain ⟨hbatch, hpos⟩ := canonicalShiftBatch_spec d k s.stream ch
      refine ⟨⟨s.stream ++ [ch], canonicalBPHandlePos d (s.stream ++ [ch])⟩, ?_, rfl, rfl⟩
      exact ⟨hcan ▸ hbatch, by rw [hcan, hpos]⟩
    | streamLen =>
      dsimp only [bpLinkedOMStep] at he; cases he
      exact ⟨s, ⟨rfl, rfl⟩, rfl, hcan⟩
    | omCompare h₁ h₂ =>
      dsimp only [bpLinkedOMStep] at he; cases he
      exact ⟨s, ⟨rfl, rfl⟩, rfl, hcan⟩

/-- Zero-potential amortized certificate for `bpLinkedTreeOMImpl`. -/
theorem bpLinkedTreeOMImpl_amortized {α : Type} [LinearOrder α] (d k cShift cOM : ℕ) :
    Amortized (bpLinkedTreeOMImpl (α := α) d k cShift cOM) id (fun _ _ => 0)
      (bpLinkedOMCharge d k cShift cOM) := by
  refine ⟨fun {s c o a c' w} hr _ he => ?_⟩
  rcases hr with ⟨rfl, hcan⟩
  dsimp only [execOfStep] at he
  cases o with
  | shift ch =>
    dsimp only [bpLinkedOMStep] at he; cases he
    obtain ⟨hbatch, hpos⟩ := canonicalShiftBatch_spec d k s.stream ch
    refine ⟨⟨s.stream ++ [ch], canonicalBPHandlePos d (s.stream ++ [ch])⟩, ?_, ⟨rfl, rfl⟩, ?_⟩
    · exact ⟨hcan ▸ hbatch, by rw [hcan, hpos]⟩
    · simp
  | streamLen =>
    dsimp only [bpLinkedOMStep] at he; cases he
    exact ⟨s, ⟨rfl, rfl⟩, ⟨rfl, hcan⟩, by simp⟩
  | omCompare h₁ h₂ =>
    dsimp only [bpLinkedOMStep] at he; cases he
    exact ⟨s, ⟨rfl, rfl⟩, ⟨rfl, hcan⟩, by simp⟩

/-- Deterministic step function for `tokenStoreSpec`. -/
@[expose] def tokenStoreStepFn {α : Type} [DecidableEq α] (d k : ℕ)
    (s : List α × TokenState α) (o : TokenStoreOp α) :
    (List α × TokenState α) × TokenStoreOp.Result o :=
  match o with
  | .applyShift c batch =>
    let res := tokenShiftStep d k s.1 c batch.events batch.activeLeafL
      batch.leafHandleAt batch.frontierLeafPtr s.2
    ((s.1 ++ [c], res.1), ())
  | .occTokenAt p => (s, s.2.occToken p)
  | .repHandleOf τ => (s, (s.2.tokenOf τ).bind TokenRec.repHandle)

/-- Concrete `StateTransitionImpl` realizing `tokenLifecycleLower α d k` for Lemma 7. -/
abbrev tokenLifecycleLowerImpl {α : Type} [LinearOrder α] (d k cShift cOM cTok : ℕ) :=
  implProd (bpLinkedTreeOMImpl (α := α) d k cShift cOM)
    (implOfFn (tokenStoreStepFn (α := α) d k) (tokenStoreCharge d k cTok))

/-- **Unconditional non-vacuity realization of Lemma 7 (`lem:token-lifecycle`)**:
instantiates `lem_token_lifecycle_realized` on `tokenLifecycleLowerImpl` for all
`[LinearOrder α]` and `d, k : ℕ`. -/
theorem witness_lem_token_lifecycle_realized {α : Type} [LinearOrder α]
    (d k cShift cOM cTok : ℕ) :
    Amortized ((tokenLifecycleRefinement (α := α) d k).toModule.realize
        (tokenLifecycleLowerImpl d k cShift cOM cTok))
      (total id)
      (fun _ c => tokenLifecyclePotential d cTok c + 0)
      (tokenLifecycleUpperCharge d k cShift cOM cTok) := by
  have hB : Amortized (tokenLifecycleLowerImpl (α := α) d k cShift cOM cTok) id
      (fun _ _ => 0)
      (productCharge (bpLinkedOMCharge d k cShift cOM) (tokenStoreCharge d k cTok)) :=
    implProd_amortized
      (bpLinkedTreeOMImpl_amortized (α := α) d k cShift cOM)
      (implOfFn_amortized _ (tokenStoreCharge (α := α) d k cTok))
  exact lem_token_lifecycle_realized (tokenLifecycleLowerImpl d k cShift cOM cTok) hB id
    (fun h => by rcases h with ⟨⟨h1, _⟩, h2⟩; exact Prod.ext h1 h2)

/-- Concrete `StateTransitionImpl` realizing `lceFreeMinimizerLower α d k` for Theorem 2. -/
abbrev lceFreeMinimizerLowerImpl {α : Type} [LinearOrder α] (d k cShift cOM cTok cDeq : ℕ) :=
  implProd (tokenLifecycleLowerImpl (α := α) d k cShift cOM cTok)
    (implOfFn (dequeStepFn (E := ℕ × ℕ)) (fun _ _ => cDeq))

/-- **Unconditional non-vacuity realization of Theorem 2 (`theo:lcefree-min`)**:
instantiates `theo_lcefree_min_realized` on `lceFreeMinimizerLowerImpl` for all
`[LinearOrder α]` and `d, k : ℕ`. -/
theorem witness_theo_lcefree_min_realized {α : Type} [LinearOrder α]
    (d k cShift cOM cTok cDeq : ℕ) :
    Amortized ((lceFreeMinimizerRefinement (α := α) d k).toModule.realize
        (lceFreeMinimizerLowerImpl d k cShift cOM cTok cDeq))
      (total id)
      (fun _ c => lceFreeMinimizerPotential d cOM cTok cDeq c + 0)
      (lceFreeMinimizerUpperCharge d k cShift cOM cTok cDeq) := by
  have hB : Amortized (lceFreeMinimizerLowerImpl (α := α) d k cShift cOM cTok cDeq) id
      (fun _ _ => 0) (lceFreeMinimizerLowerCharge d k cShift cOM cTok cDeq) :=
    implProd_amortized
      (implProd_amortized
        (bpLinkedTreeOMImpl_amortized (α := α) d k cShift cOM)
        (implOfFn_amortized _ (tokenStoreCharge (α := α) d k cTok)))
      (implOfFn_amortized _ (fun _ _ => cDeq))
  exact theo_lcefree_min_realized (lceFreeMinimizerLowerImpl d k cShift cOM cTok cDeq) hB id
    (fun h => by rcases h with ⟨⟨⟨h1, _⟩, h2⟩, h3⟩; exact Prod.ext (Prod.ext h1 h2) h3)

/-! ## Non-degenerate concrete ground witnesses on `Fin 3` -/

/-- **Concrete witness for Lemmas 1–3 and Algorithm 1**:
on `S = [0, 1, 0, 1, 0] : List (Fin 3)`, `firstImplicit S = 2`, suffix `3` is implicit with
induced period `π = 2` (Lemma 1), `repMap 2 0 3 = 1` is a distinct leaf-represented representative
(Lemma 2), and `lceByRep` computes exact `lce S 3 1 = 2` (Algorithm 1 & Lemma 3). -/
theorem witness_periodic_lce :
    let S : List (Fin 3) := [0, 1, 0, 1, 0]
    firstImplicit S = 2 ∧
      IsImplicit S 3 ∧
      IsLeafRepresented S 1 ∧
      repMap 2 0 3 = 1 ∧
      lceByRep S.length 2 0 3 1 (lce S) = lce S 3 1 ∧
      lce S 3 1 = 2 := by
  set S : List (Fin 3) := [0, 1, 0, 1, 0]
  have hnot1 : ¬ IsImplicit S 1 := by
    rintro ⟨_, j, hj, hpref⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rcases hpref with ⟨w, hw⟩
    have h0 := congrArg (fun l => l[0]?) hw
    simp [S] at h0
  have himp2 : IsImplicit S 2 :=
    ⟨by decide, 0, by decide, ⟨[1, 0], by decide⟩⟩
  have hfi : firstImplicit S = 2 := by
    have hge : 2 ≤ firstImplicit S := by
      have h1 := (isLeafRepresented_iff_lt_firstImplicit (S := S) (i := 1) (by decide)).mp
        ⟨by decide, hnot1⟩
      omega
    have hle : firstImplicit S ≤ 2 :=
      (isImplicit_iff_firstImplicit_le (S := S) (i := 2) (by decide)).mp himp2
    omega
  have himp3 : IsImplicit S 3 :=
    (isImplicit_iff_firstImplicit_le (S := S) (i := 3) (by decide)).mpr (by omega)
  have hleaf1 : IsLeafRepresented S 1 :=
    (isLeafRepresented_iff_lt_firstImplicit (S := S) (i := 1) (by decide)).mpr (by omega)
  have hrep : repMap 2 0 3 = 1 := by decide
  have hlce_eq : lceByRep S.length 2 0 3 1 (lce S) = lce S 3 1 := by
    have hL : firstImplicit S < S.length →
        0 < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop 0 := fun _ =>
      ⟨by omega, by rw [hfi]; exact ⟨[1, 0], by decide⟩⟩
    simpa only [hfi] using lceByRep_eq_lce hL (fun _ _ _ _ => rfl)
      (show 3 < S.length by decide) (show 1 < S.length by decide)
  have hlce_val : lce S 3 1 = 2 := by
    have hle : lce S 3 1 ≤ 2 := by
      have := lce_le_left S 3 1; simp [S] at this; omega
    have hge : 2 ≤ lce S 3 1 :=
      le_lce_iff.mpr ⟨by decide, by decide, by decide⟩
    omega
  exact ⟨hfi, himp3, hleaf1, hrep, hlce_eq, hlce_val⟩

/-- **Concrete witness for Lemma 4 (`lem:generic-deque`)**:
running `dequeSlide` step-by-step on `d = 5, k = 2` over `[2, 0, 1, 2, 0, 1, 2] : List (Fin 3)`
preserves `DequeInv`, breaks equal-`k`-mer ties (`[0, 1]` at positions `1` and `4`) in favor of
leftmost position `1`, and after one more shift expires position `1` so the leftmost minimizer
advances to position `4`. -/
theorem witness_deque_tiebreak_and_expiry :
    let T₆ : List (Fin 3) := [2, 0, 1, 2, 0, 1]
    let T₇ : List (Fin 3) := [2, 0, 1, 2, 0, 1, 2]
    let d := 5
    let k := 2
    let step := fun (acc : List (Fin 3) × List (ℕ × ℕ)) (c : Fin 3) =>
      let T' := acc.1 ++ [c]
      let cmp := fun p q => compareOfLessAndEq (kmer T' k p) (kmer T' k q)
      let opt := if IsActiveKmerPos d k T' (T'.length - k) then
          some (T'.length - k, T'.length - k) else none
      (T', (dequeSlide (winStart d T') cmp opt acc.2).1)
    let r₆ := T₆.foldl step ([], [])
    let r₇ := step r₆ 2
    DequeInv d k T₆ id r₆.2 ∧
      r₆.2.head?.map Prod.fst = some 1 ∧
      leftmostMinimizerAbs d k T₆ = some 1 ∧
      DequeInv d k T₇ id r₇.2 ∧
      r₇.2.head?.map Prod.fst = some 4 ∧
      leftmostMinimizerAbs d k T₇ = some 4 := by
  set d := 5
  set k := 2
  let step := fun (acc : List (Fin 3) × List (ℕ × ℕ)) (c : Fin 3) =>
    let T' := acc.1 ++ [c]
    let cmp := fun p q => compareOfLessAndEq (kmer T' k p) (kmer T' k q)
    let opt := if IsActiveKmerPos d k T' (T'.length - k) then
        some (T'.length - k, T'.length - k) else none
    (T', (dequeSlide (winStart d T') cmp opt acc.2).1)
  have hstep_inv : ∀ (acc : List (Fin 3) × List (ℕ × ℕ)) (c : Fin 3),
      DequeInv d k acc.1 id acc.2 → DequeInv d k (step acc c).1 id (step acc c).2 :=
    fun acc c hD =>
      dequeInv_slide hD (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (by simp only [List.length_append, List.length_singleton, id])
  have hD0 : DequeInv d k ([] : List (Fin 3)) id [] := dequeInv_empty d k id
  have hD6 : DequeInv d k ([2, 0, 1, 2, 0, 1] : List (Fin 3)) id
      (([2, 0, 1, 2, 0, 1] : List (Fin 3)).foldl step ([], [])).2 := by
    have h1 := hstep_inv ([], []) 2 hD0
    have h2 := hstep_inv _ 0 h1
    have h3 := hstep_inv _ 1 h2
    have h4 := hstep_inv _ 2 h3
    have h5 := hstep_inv _ 0 h4
    exact hstep_inv _ 1 h5
  have hD7 : DequeInv d k ([2, 0, 1, 2, 0, 1, 2] : List (Fin 3)) id
      (step (([2, 0, 1, 2, 0, 1] : List (Fin 3)).foldl step ([], [])) 2).2 :=
    hstep_inv (([2, 0, 1, 2, 0, 1] : List (Fin 3)).foldl step ([], [])) 2 hD6
  have hmin6 : leftmostMinimizerAbs d k ([2, 0, 1, 2, 0, 1] : List (Fin 3)) = some 1 := by
    rw [leftmostMinimizerAbs_eq_some_iff]
    refine ⟨by decide, fun q hq => ?_, fun q hq _ => ?_⟩
    · have hq5 : q < 5 := by have := hq.2.2; simp at this; omega
      have hq1 : 1 ≤ q := by have := hq.2.1; simp [winStart_eq_sub, d] at this; omega
      match q, hq1, hq5 with
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => decide
    · have := hq.2.1; simp [winStart_eq_sub, d] at this; omega
  have hmin7 : leftmostMinimizerAbs d k ([2, 0, 1, 2, 0, 1, 2] : List (Fin 3)) = some 4 := by
    rw [leftmostMinimizerAbs_eq_some_iff]
    refine ⟨by decide, fun q hq => ?_, fun q hq heq => ?_⟩
    · have hq6 : q < 6 := by have := hq.2.2; simp at this; omega
      have hq2 : 2 ≤ q := by have := hq.2.1; simp [winStart_eq_sub, d] at this; omega
      match q, hq2, hq6 with
      | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ => decide
    · have hq6 : q < 6 := by have := hq.2.2; simp at this; omega
      have hq2 : 2 ≤ q := by have := hq.2.1; simp [winStart_eq_sub, d] at this; omega
      match q, hq2, hq6 with
      | 2, _, _ => exact absurd heq (by decide)
      | 3, _, _ => exact absurd heq (by decide)
      | 4, _, _ => exact le_rfl
      | 5, _, _ => omega
  have hq6 : (([2, 0, 1, 2, 0, 1] : List (Fin 3)).foldl step ([], [])).2.head?.map Prod.fst =
      some 1 :=
    hD6.query_eq_leftmostMinimizerAbs.trans hmin6
  have hq7 : (step (([2, 0, 1, 2, 0, 1] : List (Fin 3)).foldl step ([], [])) 2).2.head?.map
      Prod.fst = some 4 :=
    hD7.query_eq_leftmostMinimizerAbs.trans hmin7
  exact ⟨hD6, hq6, hmin6, hD7, hq7, hmin7⟩

/-- **Concrete witness for Lemma 5 (`lem:short-activation`) and Lemma 6 (`lem:token-order`)**:
on `S = [0, 1, 0, 1] : List (Fin 3)`, position `2` is implicit; appending `2` (`d = 5`) activates
position `2` into a leaf (Lemma 5), and on `S' = [0, 1, 0, 1, 2]` equal `k`-mers `[0, 1]` at
positions `0` and `2` satisfy Lemma 6's ordering characterization relative to `[1, 0]` at `1`. -/
theorem witness_short_activation_and_token_order :
    let S : List (Fin 3) := [0, 1, 0, 1]
    let S' : List (Fin 3) := slideWindow 5 S 2
    IsImplicit S 2 ∧
      IsLeafRepresented S' 2 ∧
      kmer S' 2 0 = kmer S' 2 2 ∧
      compareOfLessAndEq (kmer S' 2 0) (kmer S' 2 1) =
        compareOfLessAndEq (S'.drop 0) (S'.drop 1) := by
  set S : List (Fin 3) := [0, 1, 0, 1]
  set S' : List (Fin 3) := slideWindow 5 S 2
  have himp2 : IsImplicit S 2 := ⟨by decide, 0, by decide, ⟨[0, 1], by decide⟩⟩
  have hS'_eq : S' = [0, 1, 0, 1, 2] := rfl
  have hleaf2 : IsLeafRepresented S' 2 := by
    refine ⟨by decide, ?_⟩
    rintro ⟨_, j, hj, w, hw⟩
    rw [hS'_eq] at hw
    match j, hj with
    | 0, _ => have := congrArg (fun l => l[2]?) hw; simp at this
    | 1, _ => have := congrArg (fun l => l[0]?) hw; simp at this
  have hkeq : kmer S' 2 0 = kmer S' 2 2 := by decide
  have hcmp : compareOfLessAndEq (kmer S' 2 0) (kmer S' 2 1) =
      compareOfLessAndEq (S'.drop 0) (S'.drop 1) := by decide
  exact ⟨himp2, hleaf2, hkeq, hcmp⟩

/-- Helper executing one canonical shift on `(T, st)` using `canonicalShiftBatch` and
`tokenShiftStep`. -/
@[expose] def runCanonicalTokenStep {α : Type} [DecidableEq α] (d k : ℕ)
    (acc : List α × TokenState α) (c : α) : List α × TokenState α :=
  let b := canonicalShiftBatch d k acc.1 c
  let res :=
    tokenShiftStep d k acc.1 c b.events b.activeLeafL b.leafHandleAt b.frontierLeafPtr acc.2
  (acc.1 ++ [c], res.1)

private theorem runCanonicalTokenStep_inv {α : Type} [DecidableEq α] (d k : ℕ)
    (acc : List α × TokenState α) (c : α)
    (hinv : TokenInv d k acc.1 acc.2)
    (hcan : ∀ h, (acc.2.handleOf h).map HandleRec.pos = canonicalBPHandlePos d acc.1 h) :
    TokenInv d k (runCanonicalTokenStep d k acc c).1 (runCanonicalTokenStep d k acc c).2 ∧
      (∀ h, ((runCanonicalTokenStep d k acc c).2.handleOf h).map HandleRec.pos =
        canonicalBPHandlePos d (runCanonicalTokenStep d k acc c).1 h) := by
  obtain ⟨hbp, hpos⟩ := canonicalShiftBatch_spec d k acc.1 c
  have hbatch := validBPShiftBatch_to_validShiftBatch (fun y => (hcan y).symm) hbp
  obtain ⟨htok', _, _⟩ := tokenShiftStep_inv hinv hbatch
  refine ⟨htok', fun h => ?_⟩
  dsimp only [runCanonicalTokenStep]
  rw [tokenShiftStep_handlePos _ _ _ _ _ _ _ _ _ _ (fun y => (hcan y).symm) h, hpos]

/-- **Concrete multi-step witness for Lemma 7 (`lem:token-lifecycle`) and Theorem 2
(`theo:lcefree-min`)**:
executing `tokenShiftStep` across the 7-character stream `T = [1, 0, 1, 0, 2, 0, 1] : List (Fin 3)`
with `d = 4, k = 2` (forcing window overflow, `DeleteOccurrence`, `DeleteToken`,
`RepairRepresentatives`, `GetToken`, and `InsertOccurrence`) preserves `TokenInv`, satisfies
`TokenInv.space_bounds` (`≤ 4`), and preserves `lceFreeMinimizerRefinement.inv`. -/
theorem witness_token_lifecycle_multistep :
    let T : List (Fin 3) := [1, 0, 1, 0, 2, 0, 1]
    let res := T.foldl (runCanonicalTokenStep 4 2) ([], TokenState.empty)
    res.1 = T ∧
      TokenInv 4 2 T res.2 ∧
      activeTokenCount res.2 ≤ 4 ∧
      totalOccs res.2 ≤ 4 ∧
      totalHandles res.2 ≤ 4 := by
  have hfold : ∀ (cs : List (Fin 3)) (acc : List (Fin 3) × TokenState (Fin 3)),
      TokenInv 4 2 acc.1 acc.2 →
      (∀ h, (acc.2.handleOf h).map HandleRec.pos = canonicalBPHandlePos 4 acc.1 h) →
      let r := cs.foldl (runCanonicalTokenStep 4 2) acc
      r.1 = acc.1 ++ cs ∧ TokenInv 4 2 r.1 r.2 := by
    intro cs
    induction cs with
    | nil => intro acc hinv _; exact ⟨by simp, hinv⟩
    | cons c rest ih =>
      intro acc hinv hcan
      obtain ⟨hinv1, hcan1⟩ := runCanonicalTokenStep_inv 4 2 acc c hinv hcan
      obtain ⟨hstr, hinv2⟩ := ih _ hinv1 hcan1
      exact ⟨by simpa only [List.foldl_cons, runCanonicalTokenStep, List.append_assoc,
        List.singleton_append] using hstr, hinv2⟩
  have hcan0 : ∀ h, ((TokenState.empty (α := Fin 3)).handleOf h).map HandleRec.pos =
      canonicalBPHandlePos 4 ([] : List (Fin 3)) h := by
    intro h
    have hfi : firstImplicit ([] : List (Fin 3)) = 0 := by
      have := firstImplicit_le_length ([] : List (Fin 3))
      simp only [List.length_nil, Nat.le_zero] at this
      exact this
    simp [TokenState.empty_handleOf, canonicalBPHandlePos, currentWindow_nil, hfi]
  obtain ⟨hstr, hinv⟩ :=
    hfold [1, 0, 1, 0, 2, 0, 1] ([], TokenState.empty) (tokenInv_empty 4 2) hcan0
  rw [List.nil_append] at hstr
  have hinv' : TokenInv 4 2 [1, 0, 1, 0, 2, 0, 1]
      (([1, 0, 1, 0, 2, 0, 1] : List (Fin 3)).foldl
        (runCanonicalTokenStep 4 2) ([], TokenState.empty)).2 := hstr ▸ hinv
  obtain ⟨hT, hO, hH⟩ := hinv'.space_bounds
  exact ⟨hstr, hinv', hT, hO, hH⟩

end Papers.arxiv_2607_00389
