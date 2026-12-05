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

public import Papers.arxiv_2607_20801.CompileSound
import Papers.arxiv_2607_20801.Inference
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced Ordered BDD Invariants, Cofactor Restriction, and ITE Operations

Establishes reducedness and low-edge uncomplementedness invariants for complemented-edge BDD
managers (`IsReducedMgr`, `IsLowUncomplemented`, `IsReducedOrderedBDD`,
`isReducedOrderedBDD_mkVar_witness`), compiler preservation (`compile_isReducedOrderedBDD`),
complemented-edge weighted model counting identities (`wmc_bddNot_add_wmc`,
`wmc_bddNot_eq_one_sub`), single- and multi-variable BDD cofactor restriction (`restrictBDD`,
`restrictBDDList`, `wmc_restrictKnightVars_eq_inducedRealWeights`,
`intervalProbabilityRestrictWMC`, `intervalProbabilityRestrictWMC_eq_intervalProbability`), and
ordered BDD if-then-else and disjunction (`iteBDD`, `orBDD`, `evalBDD_iteBDD_of_isOrderedBDD`,
`evalBDD_orBDD_of_isOrderedBDD`).

## Main declarations

- `Papers.arxiv_2607_20801.BDD.isComp`, `IsLowUncomplemented`, `IsReducedMgr`,
  `IsReducedOrderedBDD`, `isReducedOrderedBDD_mkVar_witness`: reduced and low-uncomplemented ROBDD
  invariants together with a single-variable non-vacuity witness.
- `Papers.arxiv_2607_20801.compile_isReducedOrderedBDD`: all compiled guards satisfy
  `IsReducedOrderedBDD`.
- `Papers.arxiv_2607_20801.wmc_bddNot_add_wmc`, `wmc_bddNot_eq_one_sub`: complemented-edge
  weighted model count identities over commutative semirings and rings.
- `Papers.arxiv_2607_20801.restrictBDD`, `restrictBDDList`,
  `wmc_restrictKnightVars_eq_inducedRealWeights`, `intervalProbabilityRestrictWMC`,
  `intervalProbabilityRestrictWMC_eq_intervalProbability`: cofactor restriction, equivalence with
  `inducedRealWeights`, and soundness of restrict-then-WMC interval inference.
- `Papers.arxiv_2607_20801.iteBDD`, `orBDD`, `evalBDD_iteBDD_of_isOrderedBDD`,
  `evalBDD_orBDD_of_isOrderedBDD`: ordered BDD if-then-else and disjunction and their soundness
  for ordered inputs under arbitrary variable assignments.

## Source correspondence

- `pearl.tex` §4.1 (complemented-edge normalization, reduced and ordered BDDs, ITE/disjunction),
  §4.2 (weighted model counting on complemented edges), and §5 (restricting Knightian variables
  before WMC inference).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

/-! ### Reduced and low-uncomplemented BDD invariants -/

/-- Check whether a BDD reference is a complemented edge. -/
@[expose]
def BDD.isComp : BDD → Bool
  | .bddComp _ => true
  | _ => false

@[simp] theorem isComp_bddTrue : BDD.bddTrue.isComp = false := by rfl
@[simp] theorem isComp_bddFalse : BDD.bddFalse.isComp = false := by rfl
@[simp] theorem isComp_bddRef (id : NodeId) : (BDD.bddRef id).isComp = false := by rfl
@[simp] theorem isComp_bddComp (id : NodeId) : (BDD.bddComp id).isComp = true := by rfl

@[simp]
theorem isComp_bddNot (b : BDD) :
    (bddNot b).isComp = match b with | .bddRef _ => true | _ => false := by
  cases b <;> simp

/-- Normalization invariant on a `BDDManager`: no internal node has a complemented low edge. -/
@[expose]
def IsLowUncomplemented (mgr : BDDManager) : Prop :=
  ∀ (i : ℕ) (hi : i < mgr.length), (mgr[i]).bddLow.isComp = false

/-- The empty manager has uncomplemented low edges. -/
theorem isLowUncomplemented_nil : IsLowUncomplemented [] := fun _ hi ↦ by simp at hi

/-- Appending a node with uncomplemented low child preserves `IsLowUncomplemented`. -/
theorem isLowUncomplemented_append {mgr : BDDManager} (hlow : IsLowUncomplemented mgr)
    (nd : BDDNode) (hnd : nd.bddLow.isComp = false) :
    IsLowUncomplemented (mgr ++ [nd]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < mgr.length
  · simpa only [List.getElem_append_left hil] using hlow i hil
  · have hieq : i = mgr.length := by omega
    subst hieq; simpa using hnd

/-- `mkNode` preserves `IsLowUncomplemented` whenever its low child is uncomplemented. -/
theorem mkNode_isLowUncomplemented {mgr : BDDManager} (hlow : IsLowUncomplemented mgr)
    (v : VarLabel) {lo hi : BDD} (hlo : lo.isComp = false) :
    IsLowUncomplemented (mkNode mgr v lo hi).2 := by
  rw [mkNode_def]
  split_ifs
  · exact hlow
  · exact isLowUncomplemented_append hlow ⟨v, lo, hi⟩ hlo

/-- The node returned by `mkNode` is uncomplemented whenever its low child is uncomplemented. -/
theorem mkNode_isComp_false (mgr : BDDManager) (v : VarLabel) {lo hi : BDD}
    (hlo : lo.isComp = false) : (mkNode mgr v lo hi).1.isComp = false := by
  rw [mkNode_def]
  split_ifs
  · exact hlo
  · rfl

/-- `mkVar` preserves `IsLowUncomplemented`. -/
theorem mkVar_isLowUncomplemented {mgr : BDDManager} (hlow : IsLowUncomplemented mgr)
    (v : VarLabel) : IsLowUncomplemented (mkVar mgr v).2 := by
  rw [mkVar_def]; exact mkNode_isLowUncomplemented hlow v rfl

/-- Reducedness invariant on a `BDDManager`: every internal node has distinct low and high
children (no redundant decision nodes). -/
@[expose]
def IsReducedMgr (mgr : BDDManager) : Prop :=
  ∀ (i : ℕ) (hi : i < mgr.length), (mgr[i]).bddLow ≠ (mgr[i]).bddHigh

/-- The empty manager is reduced. -/
theorem isReducedMgr_nil : IsReducedMgr [] := fun _ hi ↦ by simp at hi

/-- Appending a non-redundant node preserves `IsReducedMgr`. -/
theorem isReducedMgr_append {mgr : BDDManager} (hred : IsReducedMgr mgr)
    (nd : BDDNode) (hne : nd.bddLow ≠ nd.bddHigh) :
    IsReducedMgr (mgr ++ [nd]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < mgr.length
  · simpa only [List.getElem_append_left hil] using hred i hil
  · have hieq : i = mgr.length := by omega
    subst hieq; simpa using hne

/-- `mkNode` preserves `IsReducedMgr`. -/
theorem mkNode_isReducedMgr {mgr : BDDManager} (hred : IsReducedMgr mgr)
    (v : VarLabel) (lo hi : BDD) : IsReducedMgr (mkNode mgr v lo hi).2 := by
  rw [mkNode_def]
  split_ifs with heq
  · exact hred
  · exact isReducedMgr_append hred ⟨v, lo, hi⟩ heq

/-- `mkVar` preserves `IsReducedMgr`. -/
theorem mkVar_isReducedMgr {mgr : BDDManager} (hred : IsReducedMgr mgr) (v : VarLabel) :
    IsReducedMgr (mkVar mgr v).2 := by
  rw [mkVar_def]; exact mkNode_isReducedMgr hred v .bddFalse .bddTrue

/-- Combined reduced, low-uncomplemented, ordered BDD invariant. -/
@[expose]
def IsReducedOrderedBDD (mgr : BDDManager) (hmgr : IsValidMgr mgr) (numVars : ℕ) (b : BDD) :
    Prop :=
  IsReducedMgr mgr ∧ IsLowUncomplemented mgr ∧ IsOrderedBDD mgr hmgr numVars b

/-- Non-vacuity witness: constructing a single decision variable `0` in an empty manager yields a
reduced, low-uncomplemented, ordered BDD over `numVars = 1`. -/
theorem isReducedOrderedBDD_mkVar_witness :
    let res := mkVar [] 0
    ∃ h : IsValidMgr res.2, IsReducedOrderedBDD res.2 h 1 res.1 := by
  dsimp only
  rw [mkVar_def]
  exact ⟨mkNode_isValidMgr isValidMgr_nil 0 rfl rfl,
    mkNode_isReducedMgr isReducedMgr_nil 0 .bddFalse .bddTrue,
    mkNode_isLowUncomplemented isLowUncomplemented_nil 0 rfl,
    isOrderedBDD_of_isOrderedAbove
      (mkNode_isOrderedAbove (hmgr := isValidMgr_nil) (le_refl 0) Nat.zero_lt_one rfl rfl
        (isOrderedAbove_bddFalse [] isValidMgr_nil 1 1)
        (isOrderedAbove_bddTrue [] isValidMgr_nil 1 1))⟩

/-! ### Compiler preservation of reduced and low-uncomplemented invariants -/

/-- `buildOrderedBDD` preserves `IsReducedMgr`. -/
theorem buildOrderedBDD_isReducedMgr {mgr : BDDManager} (hred : IsReducedMgr mgr)
    (f : (VarLabel → Bool) → Bool) (env : VarLabel → Bool) (vs : List VarLabel) :
    IsReducedMgr (buildOrderedBDD mgr f env vs).2 := by
  induction vs generalizing mgr env with
  | nil => rw [buildOrderedBDD_nil]; exact hred
  | cons v vs ih =>
    rw [buildOrderedBDD_cons]
    exact mkNode_isReducedMgr (ih (ih hred _) _) v _ _

/-- `buildOrderedBDD` always returns an uncomplemented BDD reference. -/
theorem buildOrderedBDD_isComp_false (mgr : BDDManager) (f : (VarLabel → Bool) → Bool)
    (env : VarLabel → Bool) (vs : List VarLabel) :
    (buildOrderedBDD mgr f env vs).1.isComp = false := by
  induction vs generalizing mgr env with
  | nil => rw [buildOrderedBDD_nil]; split_ifs <;> rfl
  | cons v vs ih =>
    rw [buildOrderedBDD_cons]
    exact mkNode_isComp_false _ v (ih mgr (Function.update env v false))

/-- `buildOrderedBDD` preserves `IsLowUncomplemented`. -/
theorem buildOrderedBDD_isLowUncomplemented {mgr : BDDManager} (hlow : IsLowUncomplemented mgr)
    (f : (VarLabel → Bool) → Bool) (env : VarLabel → Bool) (vs : List VarLabel) :
    IsLowUncomplemented (buildOrderedBDD mgr f env vs).2 := by
  induction vs generalizing mgr env with
  | nil => rw [buildOrderedBDD_nil]; exact hlow
  | cons v vs ih =>
    rw [buildOrderedBDD_cons]
    exact mkNode_isLowUncomplemented (ih (ih hlow _) _) v
      (buildOrderedBDD_isComp_false mgr f (Function.update env v false) vs)

/-- `andBDD` preserves `IsReducedMgr`. -/
theorem andBDD_isReducedMgr {mgr : BDDManager} (hred : IsReducedMgr mgr)
    (numVars : ℕ) (b1 b2 : BDD) : IsReducedMgr (andBDD mgr numVars b1 b2).2 := by
  rw [andBDD_def]; exact buildOrderedBDD_isReducedMgr hred _ _ _

/-- `andBDD` preserves `IsLowUncomplemented`. -/
theorem andBDD_isLowUncomplemented {mgr : BDDManager} (hlow : IsLowUncomplemented mgr)
    (numVars : ℕ) (b1 b2 : BDD) : IsLowUncomplemented (andBDD mgr numVars b1 b2).2 := by
  rw [andBDD_def]; exact buildOrderedBDD_isLowUncomplemented hlow _ _ _

private lemma foldl_andBDD_isReduced_and_lowUncomp {β : Type} (g1 : BDD)
    (fWorlds : List (World β)) (acc0 : List (World β)) (st0 : CompileState)
    (hred : IsReducedMgr st0.mgr) (hlow : IsLowUncomplemented st0.mgr) :
    let res := fWorlds.foldl (fun (acc2, stInner) (b, g2) ↦
      let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
      (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
      (acc0, st0)
    IsReducedMgr res.2.mgr ∧ IsLowUncomplemented res.2.mgr := by
  induction fWorlds generalizing acc0 st0 with
  | nil => exact ⟨hred, hlow⟩
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (andBDD_isReducedMgr hred st0.nextVar g1 w.2)
      (andBDD_isLowUncomplemented hlow st0.nextVar g1 w.2)

/-- Compiling any `Imp` program preserves both `IsReducedMgr` and `IsLowUncomplemented`. -/
theorem compileImp_isReduced_and_lowUncomp {α : Type} {g : List KnightName} (m : Imp g α)
    (tagPrefix : Option KnightName) {st : CompileState}
    (hred : IsReducedMgr st.mgr) (hlow : IsLowUncomplemented st.mgr) :
    IsReducedMgr (compileImp tagPrefix st m).2.mgr ∧
      IsLowUncomplemented (compileImp tagPrefix st m).2.mgr := by
  induction m generalizing tagPrefix st with
  | impReturn a => rw [compileImp_impReturn]; exact ⟨hred, hlow⟩
  | impFlip p =>
    rw [compileImp_impFlip, flipVar_mgr]
    exact ⟨mkVar_isReducedMgr hred st.nextVar, mkVar_isLowUncomplemented hlow st.nextVar⟩
  | impKnight n =>
    rw [compileImp_impKnight]; dsimp only; rw [knightVar_def]
    cases st.knightVars.find? fun p ↦ decide (p.1 = _) with
    | some p => exact ⟨mkVar_isReducedMgr hred p.2, mkVar_isLowUncomplemented hlow p.2⟩
    | none =>
      exact ⟨mkVar_isReducedMgr hred st.nextVar, mkVar_isLowUncomplemented hlow st.nextVar⟩
  | impObserve b => rw [compileImp_impObserve]; exact ⟨hred, hlow⟩
  | impTag t m ih => rw [compileImp_impTag]; exact ih _ hred hlow
  | impBind hmerge m f ihm ihf =>
    rw [compileImp_impBind]
    have ⟨hred1, hlow1⟩ := ihm tagPrefix hred hlow
    suffices ∀ (ws : List (World _)) (acc : List (World _)) (stCur : CompileState),
        IsReducedMgr stCur.mgr → IsLowUncomplemented stCur.mgr →
        let res := ws.foldl (fun (acc0, stC) (a, g1) ↦
          let (fWorlds, st2) := compileImp tagPrefix stC (f a)
          let (mapped, st3) := fWorlds.foldl (fun (acc2, stInner) (b, g2) ↦
            let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
            (acc2 ++ [(b, gAnd)],
              ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
            ([], st2)
          (acc0 ++ mapped, st3)) (acc, stCur)
        IsReducedMgr res.2.mgr ∧ IsLowUncomplemented res.2.mgr from
      this (compileImp tagPrefix st m).1 [] (compileImp tagPrefix st m).2 hred1 hlow1
    intro ws
    induction ws with
    | nil => exact fun _ _ hr hl ↦ ⟨hr, hl⟩
    | cons w ws ihw =>
      intro acc stCur hr hl
      simp only [List.foldl_cons]
      have ⟨hr2, hl2⟩ := ihf w.1 tagPrefix hr hl
      have ⟨hr3, hl3⟩ := foldl_andBDD_isReduced_and_lowUncomp w.2
        (compileImp tagPrefix stCur (f w.1)).1 [] (compileImp tagPrefix stCur (f w.1)).2 hr2 hl2
      exact ihw _ _ hr3 hl3

/-- Every BDD world guard emitted by `compile m` is well-formed, reduced, low-uncomplemented,
and ordered under the final compiler manager `st'.mgr`. -/
theorem compile_isReducedOrderedBDD {α : Type} {g : List KnightName} (m : Imp g α) :
    let (worlds, st') := compile m
    CompileStateInv st' ∧ IsReducedMgr st'.mgr ∧ IsLowUncomplemented st'.mgr ∧
      ∀ w ∈ worlds, w.2.allRefsLt st'.mgr.length = true ∧
        ∃ h : IsValidMgr st'.mgr, IsReducedOrderedBDD st'.mgr h st'.nextVar w.2 := by
  have ⟨hinv, hworlds⟩ := compile_isOrderedBDD m
  have ⟨hred, hlow⟩ := compileImp_isReduced_and_lowUncomp m none (st := initCompileState)
    (initCompileState_mgr ▸ isReducedMgr_nil) (initCompileState_mgr ▸ isLowUncomplemented_nil)
  rw [← compile_def] at hred hlow
  refine ⟨hinv, hred, hlow, fun w hw ↦ ?_⟩
  rcases hworlds w hw with ⟨href, hm, hord⟩
  exact ⟨href, hm, hred, hlow, hord⟩

/-! ### Complemented-edge WMC identities -/

private lemma boundIdx_lt_of_allRefsLt {id : NodeId} {c : BDD} (hc : c.allRefsLt id = true) :
    c.boundIdx < id + 1 := by
  cases c with
  | bddTrue | bddFalse => simp [BDD.boundIdx_def]
  | bddRef cid =>
    simp only [BDD.allRefsLt_bddRef, decide_eq_true_eq] at hc
    rw [BDD.boundIdx_def]; exact Nat.succ_lt_succ hc
  | bddComp cid =>
    simp only [BDD.allRefsLt_bddComp, decide_eq_true_eq] at hc
    rw [BDD.boundIdx_def]; exact Nat.succ_lt_succ hc

/-- Complemented-edge WMC identity over any commutative semiring: for normalized variable weights
(`(w v).1 + (w v).2 = 1`), the weighted model counts of `bddNot b` and `b` sum to `1`. -/
theorem wmc_bddNot_add_wmc {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (hw1 : ∀ v, (w v).1 + (w v).2 = 1)
    {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    wmc w mgr (bddNot b) + wmc w mgr b = 1 := by
  generalize hk : b.boundIdx = k
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    have hstep (id : NodeId) (hid : id < mgr.length) (heq : id + 1 = k) :
        wmc w mgr (.bddComp id) + wmc w mgr (.bddRef id) = 1 := by
      subst heq
      rw [wmc_bddComp_of_lt w hmgr hid, wmc_bddRef_of_lt w hmgr hid]
      have ⟨hlo_id, hhi_id⟩ := hmgr id hid
      have ih_lo := ih _ (boundIdx_lt_of_allRefsLt hlo_id)
        (BDD.allRefsLt_mono (Nat.le_of_lt hid) hlo_id) rfl
      have ih_hi := ih _ (boundIdx_lt_of_allRefsLt hhi_id)
        (BDD.allRefsLt_mono (Nat.le_of_lt hid) hhi_id) rfl
      calc (w (mgr[id]).bddVar).1 * wmc w mgr (bddNot (mgr[id]).bddLow) +
            (w (mgr[id]).bddVar).2 * wmc w mgr (bddNot (mgr[id]).bddHigh) +
            ((w (mgr[id]).bddVar).1 * wmc w mgr (mgr[id]).bddLow +
            (w (mgr[id]).bddVar).2 * wmc w mgr (mgr[id]).bddHigh)
          = (w (mgr[id]).bddVar).1 * (wmc w mgr (bddNot (mgr[id]).bddLow) +
              wmc w mgr (mgr[id]).bddLow) +
            (w (mgr[id]).bddVar).2 * (wmc w mgr (bddNot (mgr[id]).bddHigh) +
              wmc w mgr (mgr[id]).bddHigh) := by ring
        _ = (w (mgr[id]).bddVar).1 * 1 + (w (mgr[id]).bddVar).2 * 1 := by rw [ih_lo, ih_hi]
        _ = 1 := by rw [mul_one, mul_one, hw1]
    cases b with
    | bddTrue | bddFalse => simp
    | bddRef id =>
      simp only [BDD.allRefsLt_bddRef, decide_eq_true_eq] at hb
      simp only [BDD.boundIdx_def] at hk
      rw [bddNot_bddRef]; exact hstep id hb hk
    | bddComp id =>
      simp only [BDD.allRefsLt_bddComp, decide_eq_true_eq] at hb
      simp only [BDD.boundIdx_def] at hk
      rw [bddNot_bddComp, add_comm]; exact hstep id hb hk

/-- Complemented-edge WMC subtraction identity over any commutative ring. -/
theorem wmc_bddNot_eq_one_sub {S : Type*} [CommRing S] (w : SemiringWeights S)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (hw1 : ∀ v, (w v).1 + (w v).2 = 1)
    {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    wmc w mgr (bddNot b) = 1 - wmc w mgr b :=
  eq_sub_of_add_eq (wmc_bddNot_add_wmc w hmgr hw1 hb)

/-! ### BDD variable cofactor / restriction -/

private def MgrPrefix (mgr1 mgr2 : BDDManager) : Prop :=
  ∃ extra : List BDDNode, mgr2 = mgr1 ++ extra

private lemma mgrPrefix_refl (mgr : BDDManager) : MgrPrefix mgr mgr := ⟨[], by simp⟩

private lemma mgrPrefix_trans {m1 m2 m3 : BDDManager}
    (h12 : MgrPrefix m1 m2) (h23 : MgrPrefix m2 m3) : MgrPrefix m1 m3 := by
  rcases h12 with ⟨e1, rfl⟩; rcases h23 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by rw [List.append_assoc]⟩

private lemma mgrPrefix_mkNode (mgr : BDDManager) (v : VarLabel) (lo hi : BDD) :
    MgrPrefix mgr (mkNode mgr v lo hi).2 := by
  rw [mkNode_def]; split_ifs
  · exact mgrPrefix_refl mgr
  · exact ⟨[⟨v, lo, hi⟩], rfl⟩

private lemma mgrPrefix_length_le {m1 m2 : BDDManager} (h : MgrPrefix m1 m2) :
    m1.length ≤ m2.length := by rcases h with ⟨_, rfl⟩; simp

private lemma isValidMgr_dropLast {mgr : BDDManager} {nd : BDDNode}
    (hmgr : IsValidMgr (mgr ++ [nd])) : IsValidMgr mgr := by
  intro i hi
  have hi' : i < (mgr ++ [nd]).length := Nat.lt_trans hi (by simp)
  simpa only [List.getElem_append_left hi] using hmgr i hi'

private lemma evalBDD_of_mgrPrefix {m1 m2 : BDDManager} (h : MgrPrefix m1 m2)
    {b : BDD} (hb : b.allRefsLt m1.length = true) (env : VarLabel → Bool) :
    evalBDD m2 b env = evalBDD m1 b env := by
  rcases h with ⟨extra, rfl⟩
  induction extra using List.reverseRecOn with
  | nil => simp
  | append_singleton xs nd ih =>
    rw [← List.append_assoc, evalBDD_append nd (BDD.allRefsLt_mono (by simp) hb) env, ih]

private lemma wmc_of_mgrPrefix {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {m1 m2 : BDDManager} (h : MgrPrefix m1 m2)
    {b : BDD} (hb : b.allRefsLt m1.length = true) :
    wmc w m2 b = wmc w m1 b := by
  rcases h with ⟨extra, rfl⟩
  induction extra using List.reverseRecOn with
  | nil => simp
  | append_singleton xs nd ih =>
    rw [← List.append_assoc, wmc_append w nd (BDD.allRefsLt_mono (by simp) hb), ih]

private lemma isOrderedAbove_of_mgrPrefix {m1 m2 : BDDManager} (h : MgrPrefix m1 m2)
    {hm1 : IsValidMgr m1} {hm2 : IsValidMgr m2} {minVar maxVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove m1 hm1 minVar maxVar b) :
    IsOrderedAbove m2 hm2 minVar maxVar b := by
  rcases h with ⟨extra, rfl⟩
  induction extra using List.reverseRecOn with
  | nil => simpa using hord
  | append_singleton xs nd ih =>
    have hassoc : m1 ++ (xs ++ [nd]) = (m1 ++ xs) ++ [nd] := (List.append_assoc m1 xs [nd]).symm
    have hm2' : IsValidMgr ((m1 ++ xs) ++ [nd]) := hassoc ▸ hm2
    have hprev : IsValidMgr (m1 ++ xs) := isValidMgr_dropLast hm2'
    simpa only [← List.append_assoc] using isOrderedAbove_append nd hm2' (ih (hm2 := hprev))

/-- Any ordered BDD references only valid node IDs in `mgr`. -/
theorem allRefsLt_of_isOrderedAbove {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {minVar maxVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar maxVar b) :
    b.allRefsLt mgr.length = true := by
  cases b with
  | bddTrue | bddFalse => rfl
  | bddRef id =>
    rw [isOrderedAbove_bddRef_iff] at hord
    rcases hord with ⟨hid, _⟩; simp only [BDD.allRefsLt_bddRef, decide_eq_true_eq]; exact hid
  | bddComp id =>
    rw [isOrderedAbove_bddComp_iff] at hord
    rcases hord with ⟨hid, _⟩; simp only [BDD.allRefsLt_bddComp, decide_eq_true_eq]; exact hid

/-- Fuel-bounded recursive BDD cofactor restricting variable `x` to Boolean value `val`. -/
private def restrictBDDAux : ℕ → BDDManager → VarLabel → Bool → BDD → BDD × BDDManager
  | 0, mgr, _, _, b => (b, mgr)
  | _ + 1, mgr, _, _, .bddTrue => (.bddTrue, mgr)
  | _ + 1, mgr, _, _, .bddFalse => (.bddFalse, mgr)
  | fuel + 1, mgr, x, val, .bddRef id =>
    match mgr[id]? with
    | none => (.bddRef id, mgr)
    | some nd =>
      if nd.bddVar = x then
        restrictBDDAux fuel mgr x val (if val then nd.bddHigh else nd.bddLow)
      else
        let (lo', mgr1) := restrictBDDAux fuel mgr x val nd.bddLow
        let (hi', mgr2) := restrictBDDAux fuel mgr1 x val nd.bddHigh
        mkNode mgr2 nd.bddVar lo' hi'
  | fuel + 1, mgr, x, val, .bddComp id =>
    match mgr[id]? with
    | none => (.bddComp id, mgr)
    | some nd =>
      let (res, mgr') :=
        if nd.bddVar = x then
          restrictBDDAux fuel mgr x val (if val then nd.bddHigh else nd.bddLow)
        else
          let (lo', mgr1) := restrictBDDAux fuel mgr x val nd.bddLow
          let (hi', mgr2) := restrictBDDAux fuel mgr1 x val nd.bddHigh
          mkNode mgr2 nd.bddVar lo' hi'
      (bddNot res, mgr')

/-- Restrict (cofactor) variable `x` to Boolean value `val` in BDD `b`. -/
def restrictBDD (mgr : BDDManager) (x : VarLabel) (val : Bool) (b : BDD) : BDD × BDDManager :=
  restrictBDDAux b.boundIdx mgr x val b

@[simp]
theorem restrictBDD_bddTrue (mgr : BDDManager) (x : VarLabel) (val : Bool) :
    restrictBDD mgr x val .bddTrue = (.bddTrue, mgr) := by
  simp [restrictBDD, BDD.boundIdx_def, restrictBDDAux]

@[simp]
theorem restrictBDD_bddFalse (mgr : BDDManager) (x : VarLabel) (val : Bool) :
    restrictBDD mgr x val .bddFalse = (.bddFalse, mgr) := by
  simp [restrictBDD, BDD.boundIdx_def, restrictBDDAux]

private lemma restrictBDDAux_bddComp (fuel : ℕ) (mgr : BDDManager) (x : VarLabel) (val : Bool)
    (id : NodeId) (hid : id < mgr.length) :
    restrictBDDAux (fuel + 1) mgr x val (.bddComp id) =
      (bddNot (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).1,
        (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2) := by
  simp only [restrictBDDAux, List.getElem?_eq_getElem hid]

private lemma restrictBDDAux_inv (fuel : ℕ) (mgr : BDDManager) (x : VarLabel) (val : Bool)
    (b : BDD) (hmgr : IsValidMgr mgr) (hb : b.allRefsLt mgr.length = true)
    (hfuel : b.boundIdx ≤ fuel) :
    IsValidMgr (restrictBDDAux fuel mgr x val b).2 ∧
      MgrPrefix mgr (restrictBDDAux fuel mgr x val b).2 ∧
      (restrictBDDAux fuel mgr x val b).1.allRefsLt
        (restrictBDDAux fuel mgr x val b).2.length = true ∧
      (∀ env, evalBDD (restrictBDDAux fuel mgr x val b).2 (restrictBDDAux fuel mgr x val b).1 env =
        evalBDD mgr b (Function.update env x val)) ∧
      (∀ {minVar maxVar : ℕ}, IsOrderedAbove mgr hmgr minVar maxVar b →
        ∃ h' : IsValidMgr (restrictBDDAux fuel mgr x val b).2,
          IsOrderedAbove (restrictBDDAux fuel mgr x val b).2 h' minVar maxVar
            (restrictBDDAux fuel mgr x val b).1) := by
  induction fuel generalizing mgr b with
  | zero =>
    cases b with
    | bddTrue | bddFalse =>
      exact ⟨hmgr, mgrPrefix_refl mgr, rfl, fun _ ↦ by simp [restrictBDDAux], fun hord ↦ ⟨hmgr,
        hord⟩⟩
    | bddRef id | bddComp id => simp only [BDD.boundIdx_def] at hfuel; omega
  | succ fuel ih =>
    have hstep (id : NodeId) (hid : id < mgr.length) (hfuel' : id ≤ fuel) :
        IsValidMgr (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2 ∧
          MgrPrefix mgr (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2 ∧
          (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).1.allRefsLt
            (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2.length = true ∧
          (∀ env, evalBDD (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2
              (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).1 env =
            evalBDD mgr (.bddRef id) (Function.update env x val)) ∧
          (∀ {minVar maxVar : ℕ}, IsOrderedAbove mgr hmgr minVar maxVar (.bddRef id) →
            ∃ h' : IsValidMgr (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2,
              IsOrderedAbove (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2 h' minVar maxVar
                (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).1) := by
      simp only [restrictBDDAux, List.getElem?_eq_getElem hid]
      set nd := mgr[id]
      have ⟨hlo_id, hhi_id⟩ := hmgr id hid
      have hlo_lt := BDD.allRefsLt_mono (Nat.le_of_lt hid) hlo_id
      have hhi_lt := BDD.allRefsLt_mono (Nat.le_of_lt hid) hhi_id
      have hlo_f : nd.bddLow.boundIdx ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ (boundIdx_lt_of_allRefsLt hlo_id)) hfuel'
      have hhi_f : nd.bddHigh.boundIdx ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ (boundIdx_lt_of_allRefsLt hhi_id)) hfuel'
      by_cases hv : nd.bddVar = x
      · have hv' : (mgr[id]).bddVar = x := hv
        simp only [hv', ↓reduceIte]
        have hch_lt : (if val then nd.bddHigh else nd.bddLow).allRefsLt mgr.length = true := by
          cases val
          · exact hlo_lt
          · exact hhi_lt
        have hch_f : (if val then nd.bddHigh else nd.bddLow).boundIdx ≤ fuel := by
          cases val
          · exact hlo_f
          · exact hhi_f
        have ⟨hm', hp', href', heval', hord'⟩ := ih mgr _ hmgr hch_lt hch_f
        refine ⟨hm', hp', href', fun env ↦ ?_, fun {minVar maxVar} hord ↦ ?_⟩
        · rw [heval' env, evalBDD_bddRef_of_lt hmgr hid]
          simp only [nd, hv, Function.update_self]; cases val <;> rfl
        · rw [isOrderedAbove_bddRef_iff] at hord
          rcases hord with ⟨_, hmin, _, hlo_o, hhi_o⟩
          have hch_o : IsOrderedAbove mgr hmgr (nd.bddVar + 1) maxVar
              (if val then nd.bddHigh else nd.bddLow) := by
            cases val
            · exact hlo_o
            · exact hhi_o
          rcases hord' hch_o with ⟨h'', ho''⟩
          exact ⟨h'', isOrderedAbove_mono (Nat.le_trans hmin (Nat.le_succ _)) (le_refl _) ho''⟩
      · have hv' : (mgr[id]).bddVar ≠ x := hv
        simp only [hv', ↓reduceIte]
        have ⟨hm1, hp1, href1, heval1, hord1⟩ := ih mgr nd.bddLow hmgr hlo_lt hlo_f
        set lo' := (restrictBDDAux fuel mgr x val nd.bddLow).1
        set mgr1 := (restrictBDDAux fuel mgr x val nd.bddLow).2
        have hhi_lt1 := BDD.allRefsLt_mono (mgrPrefix_length_le hp1) hhi_lt
        have ⟨hm2, hp2, href2, heval2, hord2⟩ := ih mgr1 nd.bddHigh hm1 hhi_lt1 hhi_f
        set hi' := (restrictBDDAux fuel mgr1 x val nd.bddHigh).1
        set mgr2 := (restrictBDDAux fuel mgr1 x val nd.bddHigh).2
        have href1_2 := BDD.allRefsLt_mono (mgrPrefix_length_le hp2) href1
        have hm3 := mkNode_isValidMgr hm2 nd.bddVar href1_2 href2
        have hp3 := mgrPrefix_trans (mgrPrefix_trans hp1 hp2)
          (mgrPrefix_mkNode mgr2 nd.bddVar lo' hi')
        refine ⟨hm3, hp3, mkNode_allRefsLt href1_2, fun env ↦ ?_, fun hord ↦ ?_⟩
        · rw [evalBDD_mkNode hm2 nd.bddVar href1_2 href2 env, evalBDD_bddRef_of_lt hmgr hid,
            evalBDD_of_mgrPrefix hp2 href1 env, heval1 env, heval2 env,
            evalBDD_of_mgrPrefix hp1 hhi_lt _]
          simp [nd, hv]
        · rw [isOrderedAbove_bddRef_iff] at hord
          rcases hord with ⟨_, hmin, hmax, hlo_o, hhi_o⟩
          rcases hord1 hlo_o with ⟨_, hlo_o1⟩
          rcases hord2 (isOrderedAbove_of_mgrPrefix hp1 hhi_o) with ⟨_, hhi_o2⟩
          exact ⟨hm3, mkNode_isOrderedAbove (hmgr := hm2) hmin hmax href1_2 href2
            (isOrderedAbove_of_mgrPrefix hp2 hlo_o1) hhi_o2⟩
    cases b with
    | bddTrue | bddFalse =>
      exact ⟨hmgr, mgrPrefix_refl mgr, rfl, fun _ ↦ by simp [restrictBDDAux], fun hord ↦ ⟨hmgr,
        hord⟩⟩
    | bddRef id =>
      simp only [BDD.allRefsLt_bddRef, decide_eq_true_eq] at hb
      simp only [BDD.boundIdx_def] at hfuel
      exact hstep id hb (Nat.le_of_succ_le_succ hfuel)
    | bddComp id =>
      simp only [BDD.allRefsLt_bddComp, decide_eq_true_eq] at hb
      simp only [BDD.boundIdx_def] at hfuel
      have ⟨hm', hp', href', heval', hord'⟩ := hstep id hb (Nat.le_of_succ_le_succ hfuel)
      rw [restrictBDDAux_bddComp fuel mgr x val id hb]
      refine ⟨hm', hp', by simpa using href', fun env ↦ ?_, fun {minVar maxVar} hord ↦ ?_⟩
      · rw [evalBDD_bddNot, heval' env, ← evalBDD_bddNot, bddNot_bddRef]
      · have hord_ref : IsOrderedAbove mgr hmgr minVar maxVar (.bddRef id) := by
          rw [isOrderedAbove_bddComp_iff] at hord; rw [isOrderedAbove_bddRef_iff]; exact hord
        rcases hord' hord_ref with ⟨h'', ho''⟩
        exact ⟨h'', isOrderedAbove_bddNot ho''⟩

/-- `restrictBDD` preserves manager validity `IsValidMgr`. -/
theorem restrictBDD_isValidMgr {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (x : VarLabel) (val : Bool) {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    IsValidMgr (restrictBDD mgr x val b).2 :=
  (restrictBDDAux_inv b.boundIdx mgr x val b hmgr hb (le_refl _)).1

/-- The BDD returned by `restrictBDD` references only valid node IDs in the updated manager. -/
theorem restrictBDD_allRefsLt {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (x : VarLabel) (val : Bool) {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    (restrictBDD mgr x val b).1.allRefsLt (restrictBDD mgr x val b).2.length = true :=
  (restrictBDDAux_inv b.boundIdx mgr x val b hmgr hb (le_refl _)).2.2.1

/-- Boolean soundness of `restrictBDD`: evaluating the restricted BDD at `env` equals evaluating
the original BDD at `Function.update env x val`. -/
theorem evalBDD_restrictBDD {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (x : VarLabel) (val : Bool) {b : BDD} (hb : b.allRefsLt mgr.length = true)
    (env : VarLabel → Bool) :
    evalBDD (restrictBDD mgr x val b).2 (restrictBDD mgr x val b).1 env =
      evalBDD mgr b (Function.update env x val) :=
  (restrictBDDAux_inv b.boundIdx mgr x val b hmgr hb (le_refl _)).2.2.2.1 env

/-- `restrictBDD` preserves variable ordering `IsOrderedAbove`. -/
theorem restrictBDD_isOrderedAbove {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (x : VarLabel) (val : Bool) {minVar maxVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove mgr hmgr minVar maxVar b) :
    IsOrderedAbove (restrictBDD mgr x val b).2
      (restrictBDD_isValidMgr hmgr x val (allRefsLt_of_isOrderedAbove hord))
      minVar maxVar (restrictBDD mgr x val b).1 := by
  rcases (restrictBDDAux_inv b.boundIdx mgr x val b hmgr
    (allRefsLt_of_isOrderedAbove hord) (le_refl _)).2.2.2.2 hord with ⟨_, ho⟩
  exact ho

private lemma wmc_restrictBDDAux {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (hw1 : ∀ v, (w v).1 + (w v).2 = 1) (fuel : ℕ) (mgr : BDDManager)
    (x : VarLabel) (val : Bool) (b : BDD) (hmgr : IsValidMgr mgr)
    (hb : b.allRefsLt mgr.length = true) (hfuel : b.boundIdx ≤ fuel) :
    wmc w (restrictBDDAux fuel mgr x val b).2 (restrictBDDAux fuel mgr x val b).1 =
      wmc (Function.update w x (if val then (0, 1) else (1, 0))) mgr b ∧
    wmc w (restrictBDDAux fuel mgr x val b).2 (bddNot (restrictBDDAux fuel mgr x val b).1) =
      wmc (Function.update w x (if val then (0, 1) else (1, 0))) mgr (bddNot b) := by
  set w' : SemiringWeights S := Function.update w x (if val then (0, 1) else (1, 0))
  induction fuel generalizing mgr b with
  | zero =>
    cases b with
    | bddTrue | bddFalse => simp [restrictBDDAux]
    | bddRef id | bddComp id => simp only [BDD.boundIdx_def] at hfuel; omega
  | succ fuel ih =>
    have hstep (id : NodeId) (hid : id < mgr.length) (hfuel' : id ≤ fuel) :
        wmc w (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2
            (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).1 =
          wmc w' mgr (.bddRef id) ∧
        wmc w (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).2
            (bddNot (restrictBDDAux (fuel + 1) mgr x val (.bddRef id)).1) =
          wmc w' mgr (.bddComp id) := by
      simp only [restrictBDDAux, List.getElem?_eq_getElem hid]
      set nd := mgr[id]
      have ⟨hlo_id, hhi_id⟩ := hmgr id hid
      have hlo_lt := BDD.allRefsLt_mono (Nat.le_of_lt hid) hlo_id
      have hhi_lt := BDD.allRefsLt_mono (Nat.le_of_lt hid) hhi_id
      have hlo_f : nd.bddLow.boundIdx ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ (boundIdx_lt_of_allRefsLt hlo_id)) hfuel'
      have hhi_f : nd.bddHigh.boundIdx ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ (boundIdx_lt_of_allRefsLt hhi_id)) hfuel'
      by_cases hv : nd.bddVar = x
      · simp only [hv, ↓reduceIte]
        have hch_lt : (if val then nd.bddHigh else nd.bddLow).allRefsLt mgr.length = true := by
          cases val
          · exact hlo_lt
          · exact hhi_lt
        have hch_f : (if val then nd.bddHigh else nd.bddLow).boundIdx ≤ fuel := by
          cases val
          · exact hlo_f
          · exact hhi_f
        have ⟨hpos, hneg⟩ := ih mgr _ hmgr hch_lt hch_f
        rw [wmc_bddRef_of_lt w' hmgr hid, wmc_bddComp_of_lt w' hmgr hid]
        have hwx : w' (mgr[id]).bddVar = if val then (0, 1) else (1, 0) := by
          change w' nd.bddVar = _; rw [hv]; simp [w']
        rw [hwx]; cases val <;> simpa [nd] using And.intro hpos hneg
      · simp only [hv, ↓reduceIte]
        have ⟨hm1, hp1, href1, _, _⟩ :=
          restrictBDDAux_inv fuel mgr x val nd.bddLow hmgr hlo_lt hlo_f
        have ⟨hlo_pos, hlo_neg⟩ := ih mgr nd.bddLow hmgr hlo_lt hlo_f
        set lo' := (restrictBDDAux fuel mgr x val nd.bddLow).1
        set mgr1 := (restrictBDDAux fuel mgr x val nd.bddLow).2
        have hhi_lt1 := BDD.allRefsLt_mono (mgrPrefix_length_le hp1) hhi_lt
        have ⟨hm2, hp2, href2, _, _⟩ :=
          restrictBDDAux_inv fuel mgr1 x val nd.bddHigh hm1 hhi_lt1 hhi_f
        have ⟨hhi_pos, hhi_neg⟩ := ih mgr1 nd.bddHigh hm1 hhi_lt1 hhi_f
        set hi' := (restrictBDDAux fuel mgr1 x val nd.bddHigh).1
        set mgr2 := (restrictBDDAux fuel mgr1 x val nd.bddHigh).2
        have href1_2 := BDD.allRefsLt_mono (mgrPrefix_length_le hp2) href1
        have hlo2_pos : wmc w mgr2 lo' = wmc w' mgr nd.bddLow := by
          rw [wmc_of_mgrPrefix w hp2 href1, hlo_pos]
        have hlo2_neg : wmc w mgr2 (bddNot lo') = wmc w' mgr (bddNot nd.bddLow) := by
          rw [wmc_of_mgrPrefix w hp2 (by simpa using href1), hlo_neg]
        have hhi2_pos : wmc w mgr2 hi' = wmc w' mgr nd.bddHigh := by
          rw [hhi_pos, wmc_of_mgrPrefix w' hp1 hhi_lt]
        have hhi2_neg : wmc w mgr2 (bddNot hi') = wmc w' mgr (bddNot nd.bddHigh) := by
          rw [hhi_neg, wmc_of_mgrPrefix w' hp1 (by simpa using hhi_lt)]
        have hwv : w' (mgr[id]).bddVar = w nd.bddVar := by
          change w' nd.bddVar = w nd.bddVar; simp [w', hv]
        rw [wmc_bddRef_of_lt w' hmgr hid, wmc_bddComp_of_lt w' hmgr hid, hwv]
        change wmc w (mkNode mgr2 nd.bddVar lo' hi').2 (mkNode mgr2 nd.bddVar lo' hi').1 =
            (w nd.bddVar).1 * wmc w' mgr nd.bddLow + (w nd.bddVar).2 * wmc w' mgr nd.bddHigh ∧
          wmc w (mkNode mgr2 nd.bddVar lo' hi').2 (bddNot (mkNode mgr2 nd.bddVar lo' hi').1) =
            (w nd.bddVar).1 * wmc w' mgr (bddNot nd.bddLow) +
            (w nd.bddVar).2 * wmc w' mgr (bddNot nd.bddHigh)
        rw [mkNode_def]
        split_ifs with heq
        · rw [← heq] at hhi2_pos hhi2_neg
          rw [← hlo2_pos, ← hhi2_pos, ← hlo2_neg, ← hhi2_neg]
          refine ⟨?_, ?_⟩
          · calc wmc w mgr2 lo' = ((w nd.bddVar).1 + (w nd.bddVar).2) * wmc w mgr2 lo' := by
                  rw [hw1, one_mul]
              _ = _ := by ring
          · calc wmc w mgr2 (bddNot lo')
                = ((w nd.bddVar).1 + (w nd.bddVar).2) * wmc w mgr2 (bddNot lo') := by
                  rw [hw1, one_mul]
              _ = _ := by ring
        · let nd' : BDDNode := ⟨nd.bddVar, lo', hi'⟩
          have hm3 := isValidMgr_append hm2 nd' href1_2 href2
          have hid3 : mgr2.length < (mgr2 ++ [nd']).length := by simp
          have hget3 : (mgr2 ++ [nd'])[mgr2.length]'hid3 = nd' := by simp
          refine ⟨?_, ?_⟩
          · rw [wmc_bddRef_of_lt w hm3 hid3]; simp only [hget3, nd']
            rw [wmc_append w nd' href1_2, wmc_append w nd' href2, hlo2_pos, hhi2_pos]
          · rw [bddNot_bddRef, wmc_bddComp_of_lt w hm3 hid3]; simp only [hget3, nd']
            rw [wmc_append w nd' (by simpa using href1_2),
              wmc_append w nd' (by simpa using href2), hlo2_neg, hhi2_neg]
    cases b with
    | bddTrue | bddFalse => simp [restrictBDDAux]
    | bddRef id =>
      simp only [BDD.allRefsLt_bddRef, decide_eq_true_eq] at hb
      simp only [BDD.boundIdx_def] at hfuel
      simpa only [bddNot_bddRef] using hstep id hb (Nat.le_of_succ_le_succ hfuel)
    | bddComp id =>
      simp only [BDD.allRefsLt_bddComp, decide_eq_true_eq] at hb
      simp only [BDD.boundIdx_def] at hfuel
      have ⟨h1, h2⟩ := hstep id hb (Nat.le_of_succ_le_succ hfuel)
      rw [restrictBDDAux_bddComp fuel mgr x val id hb, bddNot_bddNot, bddNot_bddComp]
      exact ⟨h2, h1⟩

/-- Weighted model counting on a restricted BDD equals weighted model counting on the original
BDD with variable `x` fixed to weight `(0, 1)` (if `val = true`) or `(1, 0)` (if `val = false`). -/
theorem wmc_restrictBDD {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (hw1 : ∀ v, (w v).1 + (w v).2 = 1)
    (x : VarLabel) (val : Bool) {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    wmc w (restrictBDD mgr x val b).2 (restrictBDD mgr x val b).1 =
      wmc (Function.update w x (if val then (0, 1) else (1, 0))) mgr b :=
  (wmc_restrictBDDAux w hw1 b.boundIdx mgr x val b hmgr hb (le_refl _)).1

/-! ### Multi-variable restriction and equivalence with `inducedRealWeights` -/

/-- Sequentially restrict a BDD over a list of `(variable, value)` assignments. -/
def restrictBDDList (mgr : BDDManager) : List (VarLabel × Bool) → BDD → BDD × BDDManager
  | [], b => (b, mgr)
  | (x, val) :: rest, b =>
    let (b1, mgr1) := restrictBDD mgr x val b
    restrictBDDList mgr1 rest b1

@[simp] theorem restrictBDDList_nil (mgr : BDDManager) (b : BDD) :
    restrictBDDList mgr [] b = (b, mgr) := by rfl

theorem restrictBDDList_cons (mgr : BDDManager) (x : VarLabel) (val : Bool)
    (rest : List (VarLabel × Bool)) (b : BDD) :
    restrictBDDList mgr ((x, val) :: rest) b =
      let (b1, mgr1) := restrictBDD mgr x val b
      restrictBDDList mgr1 rest b1 := by rfl

/-- Apply a list of `(variable, value)` overrides to a Boolean assignment (head takes
precedence). -/
def applyAssigns : List (VarLabel × Bool) → (VarLabel → Bool) → (VarLabel → Bool)
  | [], env => env
  | (x, val) :: rest, env => Function.update (applyAssigns rest env) x val

@[simp] theorem applyAssigns_nil (env : VarLabel → Bool) : applyAssigns [] env = env := by rfl

@[simp] theorem applyAssigns_cons (x : VarLabel) (val : Bool) (rest : List (VarLabel × Bool))
    (env : VarLabel → Bool) :
    applyAssigns ((x, val) :: rest) env = Function.update (applyAssigns rest env) x val := by rfl

/-- Apply a list of `(variable, value)` deterministic weight overrides to a semiring weight
function (head takes precedence). -/
def applyWeightAssigns {S : Type*} [CommSemiring S] :
    List (VarLabel × Bool) → SemiringWeights S → SemiringWeights S
  | [], w => w
  | (x, val) :: rest, w =>
    Function.update (applyWeightAssigns rest w) x (if val then (0, 1) else (1, 0))

@[simp] theorem applyWeightAssigns_nil {S : Type*} [CommSemiring S] (w : SemiringWeights S) :
    applyWeightAssigns [] w = w := by rfl

@[simp] theorem applyWeightAssigns_cons {S : Type*} [CommSemiring S] (x : VarLabel) (val : Bool)
    (rest : List (VarLabel × Bool)) (w : SemiringWeights S) :
    applyWeightAssigns ((x, val) :: rest) w =
      Function.update (applyWeightAssigns rest w) x (if val then (0, 1) else (1, 0)) := by rfl

private lemma applyWeightAssigns_sum_one {S : Type*} [CommSemiring S]
    (assigns : List (VarLabel × Bool)) {w : SemiringWeights S}
    (hw1 : ∀ v, (w v).1 + (w v).2 = 1) (u : VarLabel) :
    (applyWeightAssigns assigns w u).1 + (applyWeightAssigns assigns w u).2 = 1 := by
  induction assigns with
  | nil => exact hw1 u
  | cons p rest ih =>
    rcases p with ⟨x, val⟩
    simp only [applyWeightAssigns_cons, Function.update_apply]
    by_cases hux : u = x
    · subst hux; cases val <;> simp
    · simp [hux, ih]

/-- `restrictBDDList` preserves `IsValidMgr` and `allRefsLt`. -/
theorem restrictBDDList_isValidMgr {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (assigns : List (VarLabel × Bool)) {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    IsValidMgr (restrictBDDList mgr assigns b).2 ∧
      (restrictBDDList mgr assigns b).1.allRefsLt (restrictBDDList mgr assigns b).2.length =
        true := by
  induction assigns generalizing mgr b with
  | nil => exact ⟨hmgr, hb⟩
  | cons p rest ih =>
    rcases p with ⟨x, val⟩
    rw [restrictBDDList_cons]
    exact ih (restrictBDD_isValidMgr hmgr x val hb) (restrictBDD_allRefsLt hmgr x val hb)

/-- `restrictBDDList` preserves `IsOrderedAbove`. -/
theorem restrictBDDList_isOrderedAbove {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (assigns : List (VarLabel × Bool)) {minVar maxVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove mgr hmgr minVar maxVar b) :
    IsOrderedAbove (restrictBDDList mgr assigns b).2
      (restrictBDDList_isValidMgr hmgr assigns (allRefsLt_of_isOrderedAbove hord)).1
      minVar maxVar (restrictBDDList mgr assigns b).1 := by
  induction assigns generalizing mgr b with
  | nil => exact hord
  | cons p rest ih =>
    rcases p with ⟨x, val⟩
    have hres := ih (restrictBDD_isOrderedAbove x val hord)
    simpa only [restrictBDDList_cons] using hres

/-- Boolean soundness of multi-variable restriction `restrictBDDList`. -/
theorem evalBDD_restrictBDDList {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (assigns : List (VarLabel × Bool)) {b : BDD} (hb : b.allRefsLt mgr.length = true)
    (env : VarLabel → Bool) :
    evalBDD (restrictBDDList mgr assigns b).2 (restrictBDDList mgr assigns b).1 env =
      evalBDD mgr b (applyAssigns assigns env) := by
  induction assigns generalizing mgr b with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, val⟩
    rw [restrictBDDList_cons, applyAssigns_cons,
      ih (restrictBDD_isValidMgr hmgr x val hb) (restrictBDD_allRefsLt hmgr x val hb),
      evalBDD_restrictBDD hmgr x val hb]

/-- Weighted model counting on a multi-variable restricted BDD equals WMC on the original BDD
with overridden deterministic weights. -/
theorem wmc_restrictBDDList {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr) (hw1 : ∀ v, (w v).1 + (w v).2 = 1)
    (assigns : List (VarLabel × Bool)) {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    wmc w (restrictBDDList mgr assigns b).2 (restrictBDDList mgr assigns b).1 =
      wmc (applyWeightAssigns assigns w) mgr b := by
  induction assigns generalizing mgr b with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, val⟩
    rw [restrictBDDList_cons, applyWeightAssigns_cons,
      ih (restrictBDD_isValidMgr hmgr x val hb) (restrictBDD_allRefsLt hmgr x val hb),
      wmc_restrictBDD (applyWeightAssigns rest w) hmgr (applyWeightAssigns_sum_one rest hw1)
        x val hb]

/-- Purely probabilistic variable weights extracted from `st.probWeights`, assigning `(1 - p, p)`
to probabilistic variables and `(1, 0)` to all other variables. -/
def probOnlyWeights (st : CompileState) : SemiringWeights ℝ :=
  fun u ↦
    match st.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some (_, bias) => (1 - bias, bias)
    | none => (1, 0)

theorem probOnlyWeights_def (st : CompileState) (u : VarLabel) :
    probOnlyWeights st u =
      match st.probWeights.find? fun p ↦ decide (p.1 = u) with
      | some (_, bias) => (1 - bias, bias)
      | none => (1, 0) := by rfl

theorem probOnlyWeights_sum_one (st : CompileState) (u : VarLabel) :
    (probOnlyWeights st u).1 + (probOnlyWeights st u).2 = 1 := by
  rw [probOnlyWeights_def]
  cases st.probWeights.find? fun p ↦ decide (p.1 = u) <;> simp

/-- Restriction list fixing every Knightian variable `(n, u)` in `st.knightVars` to `v n`. -/
def knightRestrictions (st : CompileState) (v : KnightValuation) : List (VarLabel × Bool) :=
  st.knightVars.map fun (n, u) ↦ (u, v n)

theorem knightRestrictions_def (st : CompileState) (v : KnightValuation) :
    knightRestrictions st v = st.knightVars.map fun (n, u) ↦ (u, v n) := by rfl

private lemma applyWeightAssigns_knight_eq (ks : List (KnightName × VarLabel))
    (v : KnightValuation) (w : SemiringWeights ℝ) (u : VarLabel) :
    applyWeightAssigns (ks.map fun (n, u) ↦ (u, v n)) w u =
      match ks.find? fun p ↦ decide (p.2 = u) with
      | some (n, _) => if v n then (0, 1) else (1, 0)
      | none => w u := by
  induction ks with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨n, u0⟩
    simp only [List.map_cons, applyWeightAssigns_cons, Function.update_apply, List.find?_cons]
    by_cases heq : u0 = u
    · subst heq; simp
    · simp [heq, Ne.symm heq, ih]

/-- Restricting all Knightian variables in `st.knightVars` to `v n` via `restrictBDDList` and
running WMC with purely probabilistic weights `probOnlyWeights st` agrees with
`wmc (inducedRealWeights st v) st.mgr b`. -/
theorem wmc_restrictKnightVars_eq_inducedRealWeights {st : CompileState}
    (hinv : CompileStateInv st) (v : KnightValuation) {b : BDD}
    (hb : b.allRefsLt st.mgr.length = true) :
    let (b', mgr') := restrictBDDList st.mgr (knightRestrictions st v) b
    wmc (probOnlyWeights st) mgr' b' = wmc (inducedRealWeights st v) st.mgr b := by
  dsimp only
  rw [wmc_restrictBDDList (probOnlyWeights st) hinv.validMgr (probOnlyWeights_sum_one st)
    (knightRestrictions st v) hb]
  have hwt : applyWeightAssigns (knightRestrictions st v) (probOnlyWeights st) =
      inducedRealWeights st v := by
    funext u
    rw [knightRestrictions_def, applyWeightAssigns_knight_eq, inducedRealWeights_def]
    cases hp : st.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some pb =>
      have hp_mem := List.mem_of_find?_eq_some hp
      have hp_u : pb.1 = u :=
        of_decide_eq_true (List.find?_some (p := fun q : VarLabel × ℝ ↦ decide (q.1 = u)) hp)
      have hnone : (st.knightVars.find? fun p ↦ decide (p.2 = u)) = none := by
        rw [List.find?_eq_none]
        intro q hq; simp only [decide_eq_true_eq]
        exact Ne.symm (hp_u ▸ hinv.disjoint pb hp_mem q hq)
      rw [hnone, probOnlyWeights_def, hp]
    | none =>
      cases st.knightVars.find? fun p ↦ decide (p.2 = u) with
      | some _ => rfl
      | none => rw [probOnlyWeights_def, hp]
  rw [hwt]

/-- Exact interval probability obtained by restricting Knightian variables via `restrictBDDList`
and running WMC with purely probabilistic weights `probOnlyWeights` (`§5`). -/
noncomputable def intervalProbabilityRestrictWMC {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) : ℝ × ℝ :=
  let (worlds, st) := compile m
  let vals := ((allValuations g).filter fun v ↦
      let rWorlds := worlds.map fun w ↦
        (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)
      decide ((rWorlds.map fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum ≠ 0)).map
    fun v ↦
      let rWorlds := worlds.map fun w ↦
        (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)
      let tot := (rWorlds.map fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum
      ((rWorlds.filter fun w ↦ pred w.1).map fun w ↦
        wmc (probOnlyWeights st) w.2.2 w.2.1).sum / tot
  match vals with
  | [] => (0, 0)
  | x :: xs => (xs.foldl min x, xs.foldl max x)

theorem intervalProbabilityRestrictWMC_def {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) :
    intervalProbabilityRestrictWMC m pred =
      let (worlds, st) := compile m
      let vals := ((allValuations g).filter fun v ↦
          let rWorlds := worlds.map fun w ↦
            (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)
          decide ((rWorlds.map fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum ≠ 0)).map
        fun v ↦
          let rWorlds := worlds.map fun w ↦
            (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)
          let tot := (rWorlds.map fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum
          ((rWorlds.filter fun w ↦ pred w.1).map fun w ↦
            wmc (probOnlyWeights st) w.2.2 w.2.1).sum / tot
      match vals with
      | [] => (0, 0)
      | x :: xs => (xs.foldl min x, xs.foldl max x) := by rfl

/-- Restricting Knightian variables via `restrictBDDList` and evaluating WMC with
`probOnlyWeights` agrees identically with denotational `intervalProbability` (`§5`). -/
theorem intervalProbabilityRestrictWMC_eq_intervalProbability {α : Type}
    {g : List KnightName} (m : Imp g α) (pred : α → Bool) :
    intervalProbabilityRestrictWMC m pred = intervalProbability m pred := by
  rw [← intervalProbabilityWMC_eq_intervalProbability m pred,
    intervalProbabilityRestrictWMC_def, intervalProbabilityWMC_def]
  have ⟨hinv, hworlds⟩ := compile_isOrderedBDD m
  dsimp only at hinv hworlds ⊢
  set worlds := (compile m).1
  set st := (compile m).2
  have htot : ∀ v : KnightValuation,
      ((worlds.map fun w ↦ (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)).map
          fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum =
        totalWorldsWeight st worlds v := by
    intro v
    rw [totalWorldsWeight_def, List.map_map]
    congr 1
    refine List.map_congr_left fun w hw ↦ ?_
    exact wmc_restrictKnightVars_eq_inducedRealWeights hinv v (hworlds w hw).1
  have hnum : ∀ v : KnightValuation,
      (((worlds.map fun w ↦ (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)).filter
          fun w ↦ pred w.1).map fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum =
        ((worlds.filter fun w ↦ pred w.1).map fun w ↦
          wmc (inducedRealWeights st v) st.mgr w.2).sum := by
    intro v
    rw [List.filter_map, List.map_map]
    congr 1
    refine List.map_congr_left fun w hw ↦ ?_
    exact wmc_restrictKnightVars_eq_inducedRealWeights hinv v
      (hworlds w (List.mem_of_mem_filter hw)).1
  have hvals :
      (((allValuations g).filter fun v ↦
          let rWorlds := worlds.map fun w ↦
            (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)
          decide ((rWorlds.map fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum ≠ 0)).map
        fun v ↦
          let rWorlds := worlds.map fun w ↦
            (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)
          let tot := (rWorlds.map fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum
          ((rWorlds.filter fun w ↦ pred w.1).map fun w ↦
            wmc (probOnlyWeights st) w.2.2 w.2.1).sum / tot) =
      (((allValuations g).filter fun v ↦
          decide (totalWorldsWeight st worlds v ≠ 0)).map fun v ↦
        ((worlds.filter fun w ↦ pred w.1).map fun w ↦
          wmc (inducedRealWeights st v) st.mgr w.2).sum / totalWorldsWeight st worlds v) := by
    have hfilt :
        ((allValuations g).filter fun v ↦
            let rWorlds := worlds.map fun w ↦
              (w.1, restrictBDDList st.mgr (knightRestrictions st v) w.2)
            decide ((rWorlds.map fun w ↦ wmc (probOnlyWeights st) w.2.2 w.2.1).sum ≠ 0)) =
          ((allValuations g).filter fun v ↦ decide (totalWorldsWeight st worlds v ≠ 0)) := by
      congr 1; funext v; dsimp only; rw [htot v]
    rw [hfilt]
    refine List.map_congr_left fun v _ ↦ ?_
    dsimp only
    rw [hnum v, htot v]
  rw [hvals]
  rfl

/-! ### Ordered BDD ITE and disjunction -/

private lemma pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb ↦ by simp at ha hb; omega⟩

/-- Ordered BDD if-then-else operation over variables `0, ..., numVars - 1`. -/
def iteBDD (mgr : BDDManager) (numVars : ℕ) (c t e : BDD) : BDD × BDDManager :=
  buildOrderedBDD mgr
    (fun env ↦ if evalBDD mgr c env then evalBDD mgr t env else evalBDD mgr e env)
    (fun _ ↦ false) (List.range numVars)

theorem iteBDD_def (mgr : BDDManager) (numVars : ℕ) (c t e : BDD) :
    iteBDD mgr numVars c t e =
      buildOrderedBDD mgr
        (fun env ↦ if evalBDD mgr c env then evalBDD mgr t env else evalBDD mgr e env)
        (fun _ ↦ false) (List.range numVars) := by rfl

theorem iteBDD_allRefsLt (mgr : BDDManager) (numVars : ℕ) (c t e : BDD) :
    (iteBDD mgr numVars c t e).1.allRefsLt (iteBDD mgr numVars c t e).2.length = true :=
  buildOrderedBDD_allRefsLt _ _ _ _

theorem iteBDD_isValidMgr {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (numVars : ℕ) (c t e : BDD) : IsValidMgr (iteBDD mgr numVars c t e).2 :=
  buildOrderedBDD_isValidMgr hmgr _ _ _

theorem iteBDD_isReducedMgr {mgr : BDDManager} (hred : IsReducedMgr mgr)
    (numVars : ℕ) (c t e : BDD) : IsReducedMgr (iteBDD mgr numVars c t e).2 :=
  buildOrderedBDD_isReducedMgr hred _ _ _

theorem iteBDD_isLowUncomplemented {mgr : BDDManager} (hlow : IsLowUncomplemented mgr)
    (numVars : ℕ) (c t e : BDD) : IsLowUncomplemented (iteBDD mgr numVars c t e).2 :=
  buildOrderedBDD_isLowUncomplemented hlow _ _ _

theorem iteBDD_isOrderedBDD {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (numVars : ℕ) (c t e : BDD) :
    IsOrderedBDD (iteBDD mgr numVars c t e).2
      (iteBDD_isValidMgr hmgr numVars c t e) numVars (iteBDD mgr numVars c t e).1 :=
  isOrderedBDD_of_isOrderedAbove <|
    buildOrderedBDD_isOrderedAbove (hmgr := hmgr) _ _ (List.range numVars)
      (pairwise_lt_range numVars) fun u hu ↦ ⟨Nat.zero_le u, List.mem_range.mp hu⟩

theorem iteBDD_isReducedOrderedBDD {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (hred : IsReducedMgr mgr) (hlow : IsLowUncomplemented mgr)
    (numVars : ℕ) (c t e : BDD) :
    IsReducedOrderedBDD (iteBDD mgr numVars c t e).2
      (iteBDD_isValidMgr hmgr numVars c t e) numVars (iteBDD mgr numVars c t e).1 :=
  ⟨iteBDD_isReducedMgr hred numVars c t e, iteBDD_isLowUncomplemented hlow numVars c t e,
   iteBDD_isOrderedBDD (hmgr := hmgr) numVars c t e⟩

theorem evalBDD_iteBDD {mgr : BDDManager} (hmgr : IsValidMgr mgr) (numVars : ℕ)
    (c t e : BDD) {env : VarLabel → Bool} (henv : ∀ u, numVars ≤ u → env u = false) :
    evalBDD (iteBDD mgr numVars c t e).2 (iteBDD mgr numVars c t e).1 env =
      if evalBDD mgr c env then evalBDD mgr t env else evalBDD mgr e env := by
  rw [iteBDD_def]
  exact evalBDD_buildOrderedBDD hmgr _ (List.range numVars) (pairwise_lt_range numVars) _ env
    fun u hu ↦ by simp only [List.mem_range, not_lt] at hu; exact (henv u hu).symm

/-- Boolean soundness of `iteBDD` for ordered input BDDs under an arbitrary variable assignment
`env` (no trailing-false assumption on `env` is required). -/
theorem evalBDD_iteBDD_of_isOrderedBDD {mgr : BDDManager} {hmgr : IsValidMgr mgr} {numVars : ℕ}
    {c t e : BDD} (hc : IsOrderedBDD mgr hmgr numVars c)
    (ht : IsOrderedBDD mgr hmgr numVars t) (he : IsOrderedBDD mgr hmgr numVars e)
    (env : VarLabel → Bool) :
    evalBDD (iteBDD mgr numVars c t e).2 (iteBDD mgr numVars c t e).1 env =
      if evalBDD mgr c env then evalBDD mgr t env else evalBDD mgr e env := by
  let env' : VarLabel → Bool := fun u ↦ if u < numVars then env u else false
  have hagree : ∀ u, 0 ≤ u → u < numVars → env u = env' u := fun u _ hu ↦ by simp [env', hu]
  have hagree' : ∀ u, 0 ≤ u → u < numVars → env' u = env u := fun u _ hu ↦ by simp [env', hu]
  have htail : ∀ u, numVars ≤ u → env' u = false := fun u hu ↦ by
    simp [env', Nat.not_lt.mpr hu]
  rw [evalBDD_congr_of_isOrderedAbove
      (isOrderedAbove_of_isOrderedBDD (iteBDD_isOrderedBDD (hmgr := hmgr) numVars c t e)) hagree,
    evalBDD_iteBDD hmgr numVars c t e htail,
    evalBDD_congr_of_isOrderedAbove (isOrderedAbove_of_isOrderedBDD hc) hagree',
    evalBDD_congr_of_isOrderedAbove (isOrderedAbove_of_isOrderedBDD ht) hagree',
    evalBDD_congr_of_isOrderedAbove (isOrderedAbove_of_isOrderedBDD he) hagree']

/-- Ordered BDD disjunction over variables `0, ..., numVars - 1`, implemented via `iteBDD`. -/
def orBDD (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) : BDD × BDDManager :=
  iteBDD mgr numVars b1 .bddTrue b2

theorem orBDD_def (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) :
    orBDD mgr numVars b1 b2 = iteBDD mgr numVars b1 .bddTrue b2 := by rfl

theorem orBDD_allRefsLt (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) :
    (orBDD mgr numVars b1 b2).1.allRefsLt (orBDD mgr numVars b1 b2).2.length = true :=
  iteBDD_allRefsLt mgr numVars b1 .bddTrue b2

theorem orBDD_isValidMgr {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (numVars : ℕ) (b1 b2 : BDD) : IsValidMgr (orBDD mgr numVars b1 b2).2 :=
  iteBDD_isValidMgr hmgr numVars b1 .bddTrue b2

theorem orBDD_isReducedMgr {mgr : BDDManager} (hred : IsReducedMgr mgr)
    (numVars : ℕ) (b1 b2 : BDD) : IsReducedMgr (orBDD mgr numVars b1 b2).2 :=
  iteBDD_isReducedMgr hred numVars b1 .bddTrue b2

theorem orBDD_isLowUncomplemented {mgr : BDDManager} (hlow : IsLowUncomplemented mgr)
    (numVars : ℕ) (b1 b2 : BDD) : IsLowUncomplemented (orBDD mgr numVars b1 b2).2 :=
  iteBDD_isLowUncomplemented hlow numVars b1 .bddTrue b2

theorem orBDD_isOrderedBDD {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (numVars : ℕ) (b1 b2 : BDD) :
    IsOrderedBDD (orBDD mgr numVars b1 b2).2
      (orBDD_isValidMgr hmgr numVars b1 b2) numVars (orBDD mgr numVars b1 b2).1 :=
  iteBDD_isOrderedBDD (hmgr := hmgr) numVars b1 .bddTrue b2

theorem orBDD_isReducedOrderedBDD {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (hred : IsReducedMgr mgr) (hlow : IsLowUncomplemented mgr)
    (numVars : ℕ) (b1 b2 : BDD) :
    IsReducedOrderedBDD (orBDD mgr numVars b1 b2).2
      (orBDD_isValidMgr hmgr numVars b1 b2) numVars (orBDD mgr numVars b1 b2).1 :=
  iteBDD_isReducedOrderedBDD (hmgr := hmgr) hred hlow numVars b1 .bddTrue b2

theorem evalBDD_orBDD {mgr : BDDManager} (hmgr : IsValidMgr mgr) (numVars : ℕ)
    (b1 b2 : BDD) {env : VarLabel → Bool} (henv : ∀ u, numVars ≤ u → env u = false) :
    evalBDD (orBDD mgr numVars b1 b2).2 (orBDD mgr numVars b1 b2).1 env =
      (evalBDD mgr b1 env || evalBDD mgr b2 env) := by
  rw [orBDD_def, evalBDD_iteBDD hmgr numVars b1 .bddTrue b2 henv, evalBDD_bddTrue]
  cases evalBDD mgr b1 env <;> rfl

/-- Boolean soundness of `orBDD` for ordered input BDDs under an arbitrary variable assignment
`env` (no trailing-false assumption on `env` is required). -/
theorem evalBDD_orBDD_of_isOrderedBDD {mgr : BDDManager} {hmgr : IsValidMgr mgr} {numVars : ℕ}
    {b1 b2 : BDD} (hb1 : IsOrderedBDD mgr hmgr numVars b1)
    (hb2 : IsOrderedBDD mgr hmgr numVars b2) (env : VarLabel → Bool) :
    evalBDD (orBDD mgr numVars b1 b2).2 (orBDD mgr numVars b1 b2).1 env =
      (evalBDD mgr b1 env || evalBDD mgr b2 env) := by
  rw [orBDD_def, evalBDD_iteBDD_of_isOrderedBDD hb1 (isOrderedBDD_bddTrue mgr hmgr numVars) hb2 env,
    evalBDD_bddTrue]
  cases evalBDD mgr b1 env <;> rfl

end Papers.arxiv_2607_20801
