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

public import Papers.arxiv_2607_20801.BDD
public import Papers.arxiv_2607_20801.GradedMonad

/-!
# Knowledge Compilation from `Imp` to Ordered BDDs

Formalizes the knowledge compiler translating `Imp g α` programs into guarded worlds
`World α := α × BDD` and `CompileState` (`§4`, `§4.1`), allocating fresh weighted BDD
variables for `impFlip` and reusing/allocating unweighted Knightian BDD variables by name for
`impKnight` (under `impTag` prefixing), together with ordered BDD synthesis (`buildOrderedBDD`,
`andBDD`) and induced real semiring weights.

## Main declarations

- `Papers.arxiv_2607_20801.World`: guarded outcome pair `α × BDD`.
- `Papers.arxiv_2607_20801.CompileState`: BDD manager, variable counter, probabilistic
  variable biases, and Knightian variable symbol table.
- `Papers.arxiv_2607_20801.buildOrderedBDD`, `Papers.arxiv_2607_20801.andBDD`: ordered BDD
  synthesis and conjunction.
- `Papers.arxiv_2607_20801.compileImp`, `Papers.arxiv_2607_20801.compile`: structural compiler
  from `Imp g α` to `List (World α) × CompileState`.
- `Papers.arxiv_2607_20801.inducedRealWeights`: real semiring variable weights induced by
  `CompileState` and a Knightian valuation `v`.
- `Papers.arxiv_2607_20801.worldsWeight`: sum of weighted model counts over compiled worlds.

## Source correspondence

- `pearl.tex` §4 (`\label{sec:compiling}`, `World`, `compile`, `CompileState`) and §4.1
  (`Compilation rules`, `flipVar`, `knightVar`, `compileM`, `bddAnd`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

/-- A compiled world pairing a return value with its BDD path guard (`§4`). -/
abbrev World (α : Type) := α × BDD

/-- Compiler state holding the BDD manager, next variable label, probabilistic variable biases,
and Knightian variable name-to-label map (`CompileState` in `§4`). -/
structure CompileState where
  /-- Unique-table store of allocated BDD nodes. -/
  mgr : BDDManager
  /-- Next fresh Boolean variable label to allocate. -/
  nextVar : VarLabel
  /-- Association list mapping probabilistic variable labels to clamped biases in `[0, 1]`. -/
  probWeights : List (VarLabel × ℝ)
  /-- Association list mapping Knightian uncertainty names to BDD variable labels. -/
  knightVars : List (KnightName × VarLabel)

/-- Initial empty compiler state. -/
def initCompileState : CompileState :=
  ⟨[], 0, [], []⟩

theorem initCompileState_def : initCompileState = ⟨[], 0, [], []⟩ := by rfl

@[simp]
theorem initCompileState_mgr : initCompileState.mgr = [] := by rfl

@[simp]
theorem initCompileState_nextVar : initCompileState.nextVar = 0 := by rfl

@[simp]
theorem initCompileState_probWeights : initCompileState.probWeights = [] := by rfl

@[simp]
theorem initCompileState_knightVars : initCompileState.knightVars = [] := by rfl

/-- Allocate a fresh probabilistic BDD variable with bias `p` (`flipVar` in `§4.1`). -/
def flipVar (st : CompileState) (p : ℝ) : BDD × CompileState :=
  let v := st.nextVar
  let (bdd, mgr') := mkVar st.mgr v
  (bdd, ⟨mgr', v + 1, (v, clamp01 p) :: st.probWeights, st.knightVars⟩)

theorem flipVar_def (st : CompileState) (p : ℝ) :
    flipVar st p =
      ((mkVar st.mgr st.nextVar).1,
        ⟨(mkVar st.mgr st.nextVar).2, st.nextVar + 1,
          (st.nextVar, clamp01 p) :: st.probWeights, st.knightVars⟩) := by rfl

@[simp]
theorem flipVar_mgr (st : CompileState) (p : ℝ) :
    (flipVar st p).2.mgr = (mkVar st.mgr st.nextVar).2 := by rfl

@[simp]
theorem flipVar_fst (st : CompileState) (p : ℝ) :
    (flipVar st p).1 = (mkVar st.mgr st.nextVar).1 := by rfl

@[simp]
theorem flipVar_nextVar (st : CompileState) (p : ℝ) :
    (flipVar st p).2.nextVar = st.nextVar + 1 := by rfl

@[simp]
theorem flipVar_probWeights (st : CompileState) (p : ℝ) :
    (flipVar st p).2.probWeights = (st.nextVar, clamp01 p) :: st.probWeights := by rfl

@[simp]
theorem flipVar_knightVars (st : CompileState) (p : ℝ) :
    (flipVar st p).2.knightVars = st.knightVars := by rfl

/-- Look up or allocate the unweighted BDD variable for Knightian name `n` (`knightVar` in
`§4.1`). -/
def knightVar (st : CompileState) (n : KnightName) : BDD × CompileState :=
  match st.knightVars.find? fun p ↦ decide (p.1 = n) with
  | some (_, v) =>
    let (bdd, mgr') := mkVar st.mgr v
    (bdd, ⟨mgr', st.nextVar, st.probWeights, st.knightVars⟩)
  | none =>
    let v := st.nextVar
    let (bdd, mgr') := mkVar st.mgr v
    (bdd, ⟨mgr', v + 1, st.probWeights, (n, v) :: st.knightVars⟩)

theorem knightVar_def (st : CompileState) (n : KnightName) :
    knightVar st n =
      match st.knightVars.find? fun p ↦ decide (p.1 = n) with
      | some (_, v) =>
        ((mkVar st.mgr v).1, ⟨(mkVar st.mgr v).2, st.nextVar, st.probWeights, st.knightVars⟩)
      | none =>
        ((mkVar st.mgr st.nextVar).1,
          ⟨(mkVar st.mgr st.nextVar).2, st.nextVar + 1, st.probWeights,
            (n, st.nextVar) :: st.knightVars⟩) := by rfl

/-- Synthesize an ordered BDD representing a Boolean predicate `f` over a strictly sorted list
of variables `vs`. -/
def buildOrderedBDD (mgr : BDDManager) (f : (VarLabel → Bool) → Bool)
    (env : VarLabel → Bool) : List VarLabel → BDD × BDDManager
  | [] => (if f env then .bddTrue else .bddFalse, mgr)
  | v :: vs =>
    let (lo, mgr1) := buildOrderedBDD mgr f (Function.update env v false) vs
    let (hi, mgr2) := buildOrderedBDD mgr1 f (Function.update env v true) vs
    mkNode mgr2 v lo hi

theorem buildOrderedBDD_nil (mgr : BDDManager) (f : (VarLabel → Bool) → Bool)
    (env : VarLabel → Bool) :
    buildOrderedBDD mgr f env [] = (if f env then .bddTrue else .bddFalse, mgr) := by rfl

theorem buildOrderedBDD_cons (mgr : BDDManager) (f : (VarLabel → Bool) → Bool)
    (env : VarLabel → Bool) (v : VarLabel) (vs : List VarLabel) :
    buildOrderedBDD mgr f env (v :: vs) =
      let (lo, mgr1) := buildOrderedBDD mgr f (Function.update env v false) vs
      let (hi, mgr2) := buildOrderedBDD mgr1 f (Function.update env v true) vs
      mkNode mgr2 v lo hi := by rfl

theorem buildOrderedBDD_length_le (mgr : BDDManager) (f : (VarLabel → Bool) → Bool)
    (env : VarLabel → Bool) (vs : List VarLabel) :
    mgr.length ≤ (buildOrderedBDD mgr f env vs).2.length := by
  induction vs generalizing mgr env with
  | nil =>
    unfold buildOrderedBDD
    split_ifs <;> exact le_refl _
  | cons v vs ih =>
    unfold buildOrderedBDD
    have h1 := ih mgr (Function.update env v false)
    have h2 := ih (buildOrderedBDD mgr f (Function.update env v false) vs).2
      (Function.update env v true)
    exact le_trans (le_trans h1 h2) (mkNode_length_ge _ v _ _)

theorem evalBDD_buildOrderedBDD_other (mgr : BDDManager) (f : (VarLabel → Bool) → Bool)
    (env : VarLabel → Bool) (vs : List VarLabel) {b : BDD}
    (hb : b.allRefsLt mgr.length = true) (evalEnv : VarLabel → Bool) :
    evalBDD (buildOrderedBDD mgr f env vs).2 b evalEnv = evalBDD mgr b evalEnv := by
  induction vs generalizing mgr env with
  | nil =>
    unfold buildOrderedBDD
    split_ifs <;> rfl
  | cons v vs ih =>
    unfold buildOrderedBDD
    have hlen1 := buildOrderedBDD_length_le mgr f (Function.update env v false) vs
    have hlen2 := buildOrderedBDD_length_le
      (buildOrderedBDD mgr f (Function.update env v false) vs).2 f
      (Function.update env v true) vs
    have hb1 : b.allRefsLt (buildOrderedBDD mgr f (Function.update env v false) vs).2.length =
        true := BDD.allRefsLt_mono hlen1 hb
    have hb2 : b.allRefsLt
        (buildOrderedBDD (buildOrderedBDD mgr f (Function.update env v false) vs).2 f
          (Function.update env v true) vs).2.length = true :=
      BDD.allRefsLt_mono hlen2 hb1
    rw [evalBDD_mkNode_other _ v _ _ hb2 evalEnv, ih _ _ hb1, ih _ _ hb]

theorem buildOrderedBDD_allRefsLt (mgr : BDDManager) (f : (VarLabel → Bool) → Bool)
    (env : VarLabel → Bool) (vs : List VarLabel) :
    (buildOrderedBDD mgr f env vs).1.allRefsLt (buildOrderedBDD mgr f env vs).2.length = true := by
  induction vs generalizing mgr env with
  | nil =>
    unfold buildOrderedBDD
    split_ifs <;> simp
  | cons v vs ih =>
    unfold buildOrderedBDD
    have h1 := ih mgr (Function.update env v false)
    have h2 := ih (buildOrderedBDD mgr f (Function.update env v false) vs).2
      (Function.update env v true)
    have hlen := buildOrderedBDD_length_le
      (buildOrderedBDD mgr f (Function.update env v false) vs).2 f
      (Function.update env v true) vs
    exact mkNode_allRefsLt (BDD.allRefsLt_mono hlen h1)

private lemma buildOrderedBDD_cons_refs (mgr : BDDManager) (f : (VarLabel → Bool) → Bool)
    (env : VarLabel → Bool) (v : VarLabel) (vs : List VarLabel) :
    (buildOrderedBDD mgr f (Function.update env v false) vs).1.allRefsLt
        (buildOrderedBDD (buildOrderedBDD mgr f (Function.update env v false) vs).2 f
          (Function.update env v true) vs).2.length = true ∧
      (buildOrderedBDD (buildOrderedBDD mgr f (Function.update env v false) vs).2 f
          (Function.update env v true) vs).1.allRefsLt
        (buildOrderedBDD (buildOrderedBDD mgr f (Function.update env v false) vs).2 f
          (Function.update env v true) vs).2.length = true :=
  ⟨BDD.allRefsLt_mono
    (buildOrderedBDD_length_le _ f (Function.update env v true) vs)
    (buildOrderedBDD_allRefsLt mgr f (Function.update env v false) vs),
   buildOrderedBDD_allRefsLt _ f (Function.update env v true) vs⟩

theorem buildOrderedBDD_isValidMgr {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (f : (VarLabel → Bool) → Bool) (env : VarLabel → Bool) (vs : List VarLabel) :
    IsValidMgr (buildOrderedBDD mgr f env vs).2 := by
  induction vs generalizing mgr env with
  | nil =>
    unfold buildOrderedBDD
    split_ifs <;> exact hmgr
  | cons v vs ih =>
    unfold buildOrderedBDD
    have hm1 := ih hmgr (Function.update env v false)
    have hm2 := ih hm1 (Function.update env v true)
    have ⟨h1, h2⟩ := buildOrderedBDD_cons_refs mgr f env v vs
    exact mkNode_isValidMgr hm2 v h1 h2

theorem isOrderedAbove_buildOrderedBDD_other {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (f : (VarLabel → Bool) → Bool) (env : VarLabel → Bool) (vs : List VarLabel)
    {minVar maxVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar maxVar b) :
    IsOrderedAbove (buildOrderedBDD mgr f env vs).2
      (buildOrderedBDD_isValidMgr hmgr f env vs) minVar maxVar b := by
  induction vs generalizing mgr env with
  | nil =>
    unfold buildOrderedBDD
    split_ifs <;> exact hord
  | cons v vs ih =>
    unfold buildOrderedBDD
    have hm1 := buildOrderedBDD_isValidMgr hmgr f (Function.update env v false) vs
    have ⟨h1, h2⟩ := buildOrderedBDD_cons_refs mgr f env v vs
    have hord1 := ih (hmgr := hmgr) (Function.update env v false) hord
    have hord2 := ih (hmgr := hm1) (Function.update env v true) hord1
    exact mkNode_isOrderedAbove_other (hmgr := buildOrderedBDD_isValidMgr hm1 f _ vs)
      v h1 h2 hord2

theorem buildOrderedBDD_isOrderedAbove {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (f : (VarLabel → Bool) → Bool) (env : VarLabel → Bool) (vs : List VarLabel)
    (hsort : vs.Pairwise (· < ·)) {minVar maxVar : ℕ}
    (hbounds : ∀ u ∈ vs, minVar ≤ u ∧ u < maxVar) :
    IsOrderedAbove (buildOrderedBDD mgr f env vs).2
      (buildOrderedBDD_isValidMgr hmgr f env vs) minVar maxVar
      (buildOrderedBDD mgr f env vs).1 := by
  induction vs generalizing mgr env minVar with
  | nil =>
    unfold buildOrderedBDD
    split_ifs <;> simp
  | cons v vs ih =>
    unfold buildOrderedBDD
    rw [List.pairwise_cons] at hsort
    have hv := hbounds v List.mem_cons_self
    have hvs : ∀ u ∈ vs, v + 1 ≤ u ∧ u < maxVar := fun u hu ↦
      ⟨Nat.succ_le_of_lt (hsort.1 u hu), (hbounds u (List.mem_cons_of_mem _ hu)).2⟩
    have hm1 := buildOrderedBDD_isValidMgr hmgr f (Function.update env v false) vs
    have hm2 := buildOrderedBDD_isValidMgr hm1 f (Function.update env v true) vs
    have ⟨h1, h2⟩ := buildOrderedBDD_cons_refs mgr f env v vs
    have hlo_ord := ih (hmgr := hmgr) (Function.update env v false) hsort.2 hvs
    have hlo_ord2 := isOrderedAbove_buildOrderedBDD_other (hmgr := hm1) f
      (Function.update env v true) vs hlo_ord
    have hhi_ord := ih (hmgr := hm1) (Function.update env v true) hsort.2 hvs
    exact mkNode_isOrderedAbove (hmgr := hm2) hv.1 hv.2 h1 h2 hlo_ord2 hhi_ord

theorem evalBDD_buildOrderedBDD {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (f : (VarLabel → Bool) → Bool) (vs : List VarLabel) (hsort : vs.Pairwise (· < ·))
    (env0 env : VarLabel → Bool)
    (henv0 : ∀ u, u ∉ vs → env0 u = env u) :
    evalBDD (buildOrderedBDD mgr f env0 vs).2 (buildOrderedBDD mgr f env0 vs).1 env = f env := by
  induction vs generalizing mgr env0 with
  | nil =>
    unfold buildOrderedBDD
    have heq : env0 = env := funext fun u ↦ henv0 u List.not_mem_nil
    subst heq
    split_ifs with hf <;> simp [hf]
  | cons v vs ih =>
    unfold buildOrderedBDD
    rw [List.pairwise_cons] at hsort
    have hm1 := buildOrderedBDD_isValidMgr hmgr f (Function.update env0 v false) vs
    have hm2 := buildOrderedBDD_isValidMgr hm1 f (Function.update env0 v true) vs
    have h1 := buildOrderedBDD_allRefsLt mgr f (Function.update env0 v false) vs
    have ⟨h1', h2⟩ := buildOrderedBDD_cons_refs mgr f env0 v vs
    rw [evalBDD_mkNode hm2 v h1' h2]
    have h_env_split : ∀ b : Bool, env v = b →
        (∀ u, u ∉ vs → Function.update env0 v b u = env u) := by
      intro b hvb u hu
      by_cases huv : u = v
      · subst huv; simp [hvb]
      · simp [huv, henv0 u (by simp [huv, hu])]
    cases hvb : env v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalBDD_buildOrderedBDD_other _ f (Function.update env0 v true) vs h1 env]
      exact ih hmgr hsort.2 (Function.update env0 v false) (h_env_split false hvb)
    · simp only [↓reduceIte]
      exact ih hm1 hsort.2 (Function.update env0 v true) (h_env_split true hvb)

private lemma pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, List.pairwise_singleton _ _, fun a ha b hb ↦ by
      simp at ha hb; omega⟩

/-- Ordered BDD conjunction over variables `0, ..., numVars - 1` (`bddAnd` in `§4.1`). -/
def andBDD (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) : BDD × BDDManager :=
  buildOrderedBDD mgr (fun env ↦ evalBDD mgr b1 env && evalBDD mgr b2 env)
    (fun _ ↦ false) (List.range numVars)

theorem andBDD_def (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) :
    andBDD mgr numVars b1 b2 =
      buildOrderedBDD mgr (fun env ↦ evalBDD mgr b1 env && evalBDD mgr b2 env)
        (fun _ ↦ false) (List.range numVars) := by rfl

theorem andBDD_allRefsLt (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) :
    (andBDD mgr numVars b1 b2).1.allRefsLt (andBDD mgr numVars b1 b2).2.length = true :=
  buildOrderedBDD_allRefsLt _ _ _ _

theorem andBDD_isValidMgr {mgr : BDDManager} (hmgr : IsValidMgr mgr)
    (numVars : ℕ) (b1 b2 : BDD) :
    IsValidMgr (andBDD mgr numVars b1 b2).2 :=
  buildOrderedBDD_isValidMgr hmgr _ _ _

theorem andBDD_isOrderedBDD {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (numVars : ℕ) (b1 b2 : BDD) :
    IsOrderedBDD (andBDD mgr numVars b1 b2).2
      (andBDD_isValidMgr hmgr numVars b1 b2) numVars
      (andBDD mgr numVars b1 b2).1 :=
  isOrderedBDD_of_isOrderedAbove <|
    buildOrderedBDD_isOrderedAbove (hmgr := hmgr) _ _ (List.range numVars)
      (pairwise_lt_range numVars) fun u hu ↦ ⟨Nat.zero_le u, List.mem_range.mp hu⟩

theorem evalBDD_andBDD {mgr : BDDManager} (hmgr : IsValidMgr mgr) (numVars : ℕ)
    (b1 b2 : BDD) {env : VarLabel → Bool} (henv : ∀ u, numVars ≤ u → env u = false) :
    evalBDD (andBDD mgr numVars b1 b2).2 (andBDD mgr numVars b1 b2).1 env =
      (evalBDD mgr b1 env && evalBDD mgr b2 env) := by
  unfold andBDD
  rw [evalBDD_buildOrderedBDD hmgr _ (List.range numVars) (pairwise_lt_range numVars) _ env
    (fun u hu ↦ by
      simp only [List.mem_range, not_lt] at hu
      exact (henv u hu).symm)]

theorem andBDD_length_le (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) :
    mgr.length ≤ (andBDD mgr numVars b1 b2).2.length :=
  buildOrderedBDD_length_le mgr _ _ _

theorem evalBDD_andBDD_other (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) {b : BDD}
    (hb : b.allRefsLt mgr.length = true) (env : VarLabel → Bool) :
    evalBDD (andBDD mgr numVars b1 b2).2 b env = evalBDD mgr b env :=
  evalBDD_buildOrderedBDD_other mgr _ _ _ hb env

theorem isOrderedAbove_andBDD_other {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    (numVars : ℕ) (b1 b2 : BDD) {minVar maxVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove mgr hmgr minVar maxVar b) :
    IsOrderedAbove (andBDD mgr numVars b1 b2).2 (andBDD_isValidMgr hmgr numVars b1 b2)
      minVar maxVar b :=
  isOrderedAbove_buildOrderedBDD_other _ _ _ hord

/-- Compile an `Imp g α` program into guarded BDD worlds (`compileM` in `§4.1`). -/
def compileImp (tagPrefix : Option KnightName) (st : CompileState) :
    {α : Type} → {g : List KnightName} → Imp g α → List (World α) × CompileState
  | _, _, .impReturn a => ([(a, .bddTrue)], st)
  | _, _, .impFlip p =>
    let (v, st1) := flipVar st p
    ([(true, v), (false, bddNot v)], st1)
  | _, _, .impKnight n =>
    let name := match tagPrefix with
      | none => n
      | some t => tagName t n
    let (v, st1) := knightVar st name
    ([(true, v), (false, bddNot v)], st1)
  | _, _, .impObserve b =>
    ([((), if b then .bddTrue else .bddFalse)], st)
  | _, _, .impTag t m =>
    let newPrefix := match tagPrefix with
      | none => some t
      | some p => some (tagName p t)
    compileImp newPrefix st m
  | _, _, .impBind _ m f =>
    let (mWorlds, st1) := compileImp tagPrefix st m
    mWorlds.foldl (fun (acc, stCur) (a, g1) ↦
      let (fWorlds, st2) := compileImp tagPrefix stCur (f a)
      let (mapped, st3) := fWorlds.foldl (fun (acc2, stInner) (b, g2) ↦
        let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
        (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
        ([], st2)
      (acc ++ mapped, st3)) ([], st1)

@[simp]
theorem compileImp_impReturn (tagPrefix : Option KnightName) (st : CompileState)
    {α : Type} (a : α) :
    compileImp tagPrefix st (Imp.impReturn a) = ([(a, .bddTrue)], st) := by rfl

@[simp]
theorem compileImp_impFlip (tagPrefix : Option KnightName) (st : CompileState) (p : ℝ) :
    compileImp tagPrefix st (Imp.impFlip p) =
      ([(true, (flipVar st p).1), (false, bddNot (flipVar st p).1)], (flipVar st p).2) := by rfl

@[simp]
theorem compileImp_impKnight (tagPrefix : Option KnightName) (st : CompileState) (n : KnightName) :
    compileImp tagPrefix st (Imp.impKnight n) =
      let name := match tagPrefix with | none => n | some t => tagName t n
      ([(true, (knightVar st name).1), (false, bddNot (knightVar st name).1)],
        (knightVar st name).2) := by rfl

@[simp]
theorem compileImp_impObserve (tagPrefix : Option KnightName) (st : CompileState) (b : Bool) :
    compileImp tagPrefix st (Imp.impObserve b) =
      ([((), if b then .bddTrue else .bddFalse)], st) := by rfl

@[simp]
theorem compileImp_impTag (tagPrefix : Option KnightName) (st : CompileState)
    (t : KnightName) {α : Type} {g : List KnightName} (m : Imp g α) :
    compileImp tagPrefix st (Imp.impTag t m) =
      compileImp (match tagPrefix with | none => some t | some p => some (tagName p t)) st m := by
  rfl

theorem compileImp_impBind (tagPrefix : Option KnightName) (st : CompileState)
    {α β : Type} {g1 g2 g : List KnightName}
    (hmerge : mergeGrades g1 g2 = some g) (m : Imp g1 α) (f : α → Imp g2 β) :
    compileImp tagPrefix st (Imp.impBind hmerge m f) =
      let (mWorlds, st1) := compileImp tagPrefix st m
      mWorlds.foldl (fun (acc, stCur) (a, g1) ↦
        let (fWorlds, st2) := compileImp tagPrefix stCur (f a)
        let (mapped, st3) := fWorlds.foldl (fun (acc2, stInner) (b, g2) ↦
          let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
          (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
          ([], st2)
        (acc ++ mapped, st3)) ([], st1) := by rfl

/-- Top-level compiler starting from `initCompileState` (`compile` in `§4`). -/
def compile {α : Type} {g : List KnightName} (m : Imp g α) :
    List (World α) × CompileState :=
  compileImp none initCompileState m

theorem compile_def {α : Type} {g : List KnightName} (m : Imp g α) :
    compile m = compileImp none initCompileState m := by rfl

/-- Real semiring weights induced by `CompileState` and a Knightian valuation `v`:
probabilistic variables get `(1 - p, p)`, Knightian variables get `(0, 1)` or `(1, 0)`
according to `v n`, and unused labels default to `(1, 0)`. -/
def inducedRealWeights (st : CompileState) (v : KnightValuation) : SemiringWeights ℝ :=
  fun u ↦
    match st.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some (_, bias) => (1 - bias, bias)
    | none =>
      match st.knightVars.find? fun p ↦ decide (p.2 = u) with
      | some (n, _) => if v n then (0, 1) else (1, 0)
      | none => (1, 0)

theorem inducedRealWeights_def (st : CompileState) (v : KnightValuation) (u : VarLabel) :
    inducedRealWeights st v u =
      match st.probWeights.find? fun p ↦ decide (p.1 = u) with
      | some (_, bias) => (1 - bias, bias)
      | none =>
        match st.knightVars.find? fun p ↦ decide (p.2 = u) with
        | some (n, _) => if v n then (0, 1) else (1, 0)
        | none => (1, 0) := by rfl

theorem inducedRealWeights_sum_one (st : CompileState) (v : KnightValuation) (u : VarLabel) :
    (inducedRealWeights st v u).1 + (inducedRealWeights st v u).2 = 1 := by
  unfold inducedRealWeights
  cases st.probWeights.find? fun p ↦ decide (p.1 = u) with
  | some pb => simp
  | none =>
    cases st.knightVars.find? fun p ↦ decide (p.2 = u) with
    | some kv => cases hv : v kv.1 <;> simp [hv]
    | none => simp

/-- Denotational weight contributed by a compiled world list `worlds` under state `st`, valuation
`v`, and target outcome `a`. -/
def worldsWeight {α : Type} [DecidableEq α] (st : CompileState) (worlds : List (World α))
    (v : KnightValuation) (a : α) : ℝ :=
  ((worlds.filter fun w ↦ decide (w.1 = a)).map fun w ↦
    wmc (inducedRealWeights st v) st.mgr w.2).sum

theorem worldsWeight_def {α : Type} [DecidableEq α] (st : CompileState) (worlds : List (World α))
    (v : KnightValuation) (a : α) :
    worldsWeight st worlds v a =
      ((worlds.filter fun w ↦ decide (w.1 = a)).map fun w ↦
        wmc (inducedRealWeights st v) st.mgr w.2).sum := by rfl

@[simp]
theorem worldsWeight_nil {α : Type} [DecidableEq α] (st : CompileState) (v : KnightValuation)
    (a : α) : worldsWeight st [] v a = 0 := by
  simp [worldsWeight]

end Papers.arxiv_2607_20801
