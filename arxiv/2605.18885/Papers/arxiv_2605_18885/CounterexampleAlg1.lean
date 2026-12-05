module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2605_18885.StackInvariants

/-!
# Counterexamples to Literal Algorithm 1 for the Extremum Stack

This module formalizes the literal pseudocode of Algorithm 1 from
`arXiv:2605.18885v1` (Section 2.3) and proves concrete counterexamples on $\mathcal{G}_2$
(`GridPoint 2`, satisfying $L \ge 2$) showing where literal Algorithm 1 diverges from
Definition 3, and how `extremumStack` resolves each discrepancy:

1. **Premature peak push and sentinel retention** (`literalAlg1_premature_push_counterexample`):
   on $u = [0, 1, 0, 1/2]$, literal Algorithm 1 outputs `[(1, -∞), (1, 0)]`, retaining `-∞` and
   violating $M_1 > M_2$.
2. **Unconfirmed terminal extremum** (`literalAlg1_terminal_descent_counterexample`): on
   $u = [0, 1, 0]$ and $u' = [1, 0]$, literal Algorithm 1 outputs `[(1, -∞)]` and `[]`.
3. **Strict versus weak wiping inequalities on equal extrema**
   (`literalAlg1_equal_extrema_counterexample`): on $u = [0, 1, 0, 1, 0]$, both literal
   Algorithm 1 and the paired strict-inequality automaton `extremumStackStrict` fail to pop the
   duplicate loop $(1, 0)$, violating `IsValidExtremumStack`.

## Main declarations

- `Papers.arxiv_2605_18885.LiteralVal`, `Papers.arxiv_2605_18885.LiteralVal.toNat`.
- `Papers.arxiv_2605_18885.LiteralAlg1State`, `Papers.arxiv_2605_18885.signDir`,
  `Papers.arxiv_2605_18885.initMinLast`, `Papers.arxiv_2605_18885.initMaxLast`,
  `Papers.arxiv_2605_18885.popWhileMaxLiteralAux`,
  `Papers.arxiv_2605_18885.popWhileMaxLiteral`,
  `Papers.arxiv_2605_18885.popWhileMinLiteralAux`,
  `Papers.arxiv_2605_18885.popWhileMinLiteral`, `Papers.arxiv_2605_18885.literalAlg1Step`,
  `Papers.arxiv_2605_18885.runLiteralAlg1State`, `Papers.arxiv_2605_18885.runLiteralAlg1`.
- `Papers.arxiv_2605_18885.popWhileMaxStrict`, `Papers.arxiv_2605_18885.popWhileMinStrict`,
  `Papers.arxiv_2605_18885.stackStepStrict`, `Papers.arxiv_2605_18885.finalizeStackStrict`,
  `Papers.arxiv_2605_18885.runStackStrict`, `Papers.arxiv_2605_18885.extremumStackStrict`.
- `Papers.arxiv_2605_18885.literalAlg1_premature_push_counterexample`,
  `Papers.arxiv_2605_18885.literalAlg1_terminal_descent_counterexample`,
  `Papers.arxiv_2605_18885.literalAlg1_equal_extrema_counterexample`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  `\label{def:stack}`, `\label{rem:alg}`.
-/

public section

namespace Papers.arxiv_2605_18885

/-! ### Extended Value Domain with Sentinels for Literal Algorithm 1 -/

section LiteralVal

/-- Extended value domain $\mathcal{G}_L \cup \{-\infty, +\infty\}$ modeling the sentinels
$-\infty$ and $+\infty$ in Algorithm 1 of `arXiv:2605.18885v1`. -/
inductive LiteralVal (L : ℕ) : Type
  | negInf : LiteralVal L
  | val (x : GridPoint L) : LiteralVal L
  | posInf : LiteralVal L
  deriving DecidableEq, Repr

/-- Order-preserving integer code mapping `negInf` to `0`, `val x` to `x.index + 1`, and `posInf`
to `L + 2`. -/
@[expose]
def LiteralVal.toNat {L : ℕ} : LiteralVal L → ℕ
  | .negInf => 0
  | .val x => x.index.1 + 1
  | .posInf => L + 2

/-- Definitional characterization of `LiteralVal.toNat`. -/
lemma LiteralVal.toNat_def {L : ℕ} (v : LiteralVal L) :
    v.toNat =
      match v with
      | .negInf => 0
      | .val x => x.index.1 + 1
      | .posInf => L + 2 := by
  cases v <;> rfl

@[simp, grind =]
lemma LiteralVal.toNat_negInf {L : ℕ} : (LiteralVal.negInf : LiteralVal L).toNat = 0 := rfl

@[simp, grind =]
lemma LiteralVal.toNat_val {L : ℕ} (x : GridPoint L) :
    (LiteralVal.val x).toNat = x.index.1 + 1 := rfl

@[simp, grind =]
lemma LiteralVal.toNat_posInf {L : ℕ} : (LiteralVal.posInf : LiteralVal L).toNat = L + 2 := rfl

/-- `LiteralVal.toNat` is injective for every grid resolution `L`. -/
lemma LiteralVal.toNat_injective (L : ℕ) : Function.Injective (LiteralVal.toNat (L := L)) := by
  intro a b hab
  cases a with
  | negInf => cases b <;> simp at hab ⊢
  | val x =>
    cases b with
    | negInf => simp at hab
    | val y =>
      simp only [toNat_val, Nat.add_right_cancel_iff] at hab
      exact congrArg LiteralVal.val (GridPoint.ext (Fin.ext hab))
    | posInf =>
      simp only [toNat_val, toNat_posInf] at hab
      have hx := x.index.isLt
      omega
  | posInf =>
    cases b with
    | negInf => simp at hab
    | val y =>
      simp only [toNat_posInf, toNat_val] at hab
      have hy := y.index.isLt
      omega
    | posInf => rfl

instance (L : ℕ) : LinearOrder (LiteralVal L) :=
  LinearOrder.lift' LiteralVal.toNat (LiteralVal.toNat_injective L)

/-- Characterization of `≤` on `LiteralVal L` via `LiteralVal.toNat`. -/
lemma LiteralVal.le_iff_toNat {L : ℕ} {a b : LiteralVal L} :
    a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl

/-- Characterization of `<` on `LiteralVal L` via `LiteralVal.toNat`. -/
lemma LiteralVal.lt_iff_toNat {L : ℕ} {a b : LiteralVal L} :
    a < b ↔ a.toNat < b.toNat := Iff.rfl

@[simp]
lemma LiteralVal.negInf_lt_val {L : ℕ} (x : GridPoint L) :
    (LiteralVal.negInf : LiteralVal L) < .val x := by
  change 0 < x.index.1 + 1
  exact Nat.zero_lt_succ _

@[simp]
lemma LiteralVal.val_lt_posInf {L : ℕ} (x : GridPoint L) :
    LiteralVal.val x < (.posInf : LiteralVal L) := by
  change x.index.1 + 1 < L + 2
  have hx := x.index.isLt
  omega

@[simp]
lemma LiteralVal.negInf_lt_posInf {L : ℕ} :
    (LiteralVal.negInf : LiteralVal L) < .posInf := by
  change 0 < L + 2
  omega

@[simp, grind =]
lemma LiteralVal.val_le_val_iff {L : ℕ} {x y : GridPoint L} :
    (LiteralVal.val x : LiteralVal L) ≤ .val y ↔ x ≤ y := by
  change x.index.1 + 1 ≤ y.index.1 + 1 ↔ x.index.1 ≤ y.index.1
  omega

@[simp, grind =]
lemma LiteralVal.val_lt_val_iff {L : ℕ} {x y : GridPoint L} :
    (LiteralVal.val x : LiteralVal L) < .val y ↔ x < y := by
  change x.index.1 + 1 < y.index.1 + 1 ↔ x.index.1 < y.index.1
  omega

end LiteralVal

/-! ### Verbatim Formalization of Literal Algorithm 1 -/

section LiteralAlg1

/-- State $(\Pi, e_{\mathrm{prev}}, d)$ of literal Algorithm 1, storing pairs
in top-to-bottom order. -/
@[ext]
structure LiteralAlg1State (L : ℕ) where
  /-- Current stack $\Pi$ of `(M, m)` pairs (top-to-bottom), allowing sentinels `±∞`. -/
  stack : List (LiteralVal L × LiteralVal L)
  /-- Previous distinct value / local extremum $e_{\mathrm{prev}}$. -/
  ePrev : GridPoint L
  /-- Current monotonicity direction $d \in \{0, +1, -1\}$. -/
  dir : StackDir
  deriving DecidableEq, Repr

/-- Discrete direction sign $\mathrm{sign}(u - e_{\mathrm{prev}})$ in Algorithm 1. -/
@[expose]
def signDir {L : ℕ} (u ePrev : GridPoint L) : StackDir :=
  if u = ePrev then .flat else if ePrev < u then .up else .down

/-- Definitional characterization of `signDir`. -/
lemma signDir_def {L : ℕ} (u ePrev : GridPoint L) :
    signDir u ePrev = if u = ePrev then .flat else if ePrev < u then .up else .down := rfl

@[simp, grind =]
lemma signDir_self {L : ℕ} (x : GridPoint L) : signDir x x = .flat := by
  simp [signDir]

/-- Initial value of $m_{\mathrm{last}}$: $m_k$ if $\Pi \neq \emptyset$, else $-\infty$. -/
@[expose]
def initMinLast {L : ℕ} : List (LiteralVal L × LiteralVal L) → LiteralVal L
  | [] => .negInf
  | (_, m') :: _ => m'

/-- Definitional characterization of `initMinLast`. -/
lemma initMinLast_def {L : ℕ} (s : List (LiteralVal L × LiteralVal L)) :
    initMinLast s = match s with | [] => .negInf | (_, m') :: _ => m' := by
  cases s <;> rfl

@[simp, grind =]
lemma initMinLast_nil {L : ℕ} :
    initMinLast ([] : List (LiteralVal L × LiteralVal L)) = .negInf := rfl

@[simp, grind =]
lemma initMinLast_cons {L : ℕ} (p : LiteralVal L × LiteralVal L)
    (rest : List (LiteralVal L × LiteralVal L)) :
    initMinLast (p :: rest) = p.2 := by
  rcases p with ⟨_, _⟩
  rfl

/-- Initial value of $M_{\mathrm{last}}$: $M_k$ if $\Pi \neq \emptyset$, else $+\infty$. -/
@[expose]
def initMaxLast {L : ℕ} : List (LiteralVal L × LiteralVal L) → LiteralVal L
  | [] => .posInf
  | (M', _) :: _ => M'

/-- Definitional characterization of `initMaxLast`. -/
lemma initMaxLast_def {L : ℕ} (s : List (LiteralVal L × LiteralVal L)) :
    initMaxLast s = match s with | [] => .posInf | (M', _) :: _ => M' := by
  cases s <;> rfl

@[simp, grind =]
lemma initMaxLast_nil {L : ℕ} :
    initMaxLast ([] : List (LiteralVal L × LiteralVal L)) = .posInf := rfl

@[simp, grind =]
lemma initMaxLast_cons {L : ℕ} (p : LiteralVal L × LiteralVal L)
    (rest : List (LiteralVal L × LiteralVal L)) :
    initMaxLast (p :: rest) = p.1 := by
  rcases p with ⟨_, _⟩
  rfl

/-- Auxiliary loop popping pairs while $M_k < e_{\mathrm{prev}}$ in literal Algorithm 1. -/
@[expose]
def popWhileMaxLiteralAux {L : ℕ} (ePrev : GridPoint L) (mLast : LiteralVal L) :
    List (LiteralVal L × LiteralVal L) → LiteralVal L × List (LiteralVal L × LiteralVal L)
  | [] => (mLast, [])
  | (M', m') :: rest =>
    if M' < .val ePrev then popWhileMaxLiteralAux ePrev m' rest else (mLast, (M', m') :: rest)

/-- Definitional characterization of `popWhileMaxLiteralAux`. -/
lemma popWhileMaxLiteralAux_def {L : ℕ} (ePrev : GridPoint L) (mLast : LiteralVal L)
    (s : List (LiteralVal L × LiteralVal L)) :
    popWhileMaxLiteralAux ePrev mLast s =
      match s with
      | [] => (mLast, [])
      | (M', m') :: rest =>
        if M' < .val ePrev then popWhileMaxLiteralAux ePrev m' rest
        else (mLast, (M', m') :: rest) := by
  cases s <;> rfl

@[simp, grind =]
lemma popWhileMaxLiteralAux_nil {L : ℕ} (ePrev : GridPoint L) (mLast : LiteralVal L) :
    popWhileMaxLiteralAux ePrev mLast [] = (mLast, []) := rfl

@[simp, grind =]
lemma popWhileMaxLiteralAux_cons {L : ℕ} (ePrev : GridPoint L)
    (mLast M' m' : LiteralVal L) (rest : List (LiteralVal L × LiteralVal L)) :
    popWhileMaxLiteralAux ePrev mLast ((M', m') :: rest) =
      if M' < .val ePrev then popWhileMaxLiteralAux ePrev m' rest
      else (mLast, (M', m') :: rest) := rfl

/-- Peak-pop loop of literal Algorithm 1. -/
@[expose]
def popWhileMaxLiteral {L : ℕ} (ePrev : GridPoint L)
    (s : List (LiteralVal L × LiteralVal L)) :
    LiteralVal L × List (LiteralVal L × LiteralVal L) :=
  popWhileMaxLiteralAux ePrev (initMinLast s) s

/-- Definitional characterization of `popWhileMaxLiteral`. -/
lemma popWhileMaxLiteral_def {L : ℕ} (ePrev : GridPoint L)
    (s : List (LiteralVal L × LiteralVal L)) :
    popWhileMaxLiteral ePrev s = popWhileMaxLiteralAux ePrev (initMinLast s) s := rfl

@[simp, grind =]
lemma popWhileMaxLiteral_nil {L : ℕ} (ePrev : GridPoint L) :
    popWhileMaxLiteral ePrev ([] : List (LiteralVal L × LiteralVal L)) = (.negInf, []) := rfl

/-- Auxiliary loop popping pairs while $m_k > e_{\mathrm{prev}}$ in literal Algorithm 1. -/
@[expose]
def popWhileMinLiteralAux {L : ℕ} (ePrev : GridPoint L) (MLast : LiteralVal L) :
    List (LiteralVal L × LiteralVal L) → LiteralVal L × List (LiteralVal L × LiteralVal L)
  | [] => (MLast, [])
  | (M', m') :: rest =>
    if .val ePrev < m' then popWhileMinLiteralAux ePrev M' rest else (MLast, (M', m') :: rest)

/-- Definitional characterization of `popWhileMinLiteralAux`. -/
lemma popWhileMinLiteralAux_def {L : ℕ} (ePrev : GridPoint L) (MLast : LiteralVal L)
    (s : List (LiteralVal L × LiteralVal L)) :
    popWhileMinLiteralAux ePrev MLast s =
      match s with
      | [] => (MLast, [])
      | (M', m') :: rest =>
        if .val ePrev < m' then popWhileMinLiteralAux ePrev M' rest
        else (MLast, (M', m') :: rest) := by
  cases s <;> rfl

@[simp, grind =]
lemma popWhileMinLiteralAux_nil {L : ℕ} (ePrev : GridPoint L) (MLast : LiteralVal L) :
    popWhileMinLiteralAux ePrev MLast [] = (MLast, []) := rfl

@[simp, grind =]
lemma popWhileMinLiteralAux_cons {L : ℕ} (ePrev : GridPoint L)
    (MLast M' m' : LiteralVal L) (rest : List (LiteralVal L × LiteralVal L)) :
    popWhileMinLiteralAux ePrev MLast ((M', m') :: rest) =
      if .val ePrev < m' then popWhileMinLiteralAux ePrev M' rest
      else (MLast, (M', m') :: rest) := rfl

/-- Trough-pop loop of literal Algorithm 1. -/
@[expose]
def popWhileMinLiteral {L : ℕ} (ePrev : GridPoint L)
    (s : List (LiteralVal L × LiteralVal L)) :
    LiteralVal L × List (LiteralVal L × LiteralVal L) :=
  popWhileMinLiteralAux ePrev (initMaxLast s) s

/-- Definitional characterization of `popWhileMinLiteral`. -/
lemma popWhileMinLiteral_def {L : ℕ} (ePrev : GridPoint L)
    (s : List (LiteralVal L × LiteralVal L)) :
    popWhileMinLiteral ePrev s = popWhileMinLiteralAux ePrev (initMaxLast s) s := rfl

@[simp, grind =]
lemma popWhileMinLiteral_nil {L : ℕ} (ePrev : GridPoint L) :
    popWhileMinLiteral ePrev ([] : List (LiteralVal L × LiteralVal L)) = (.posInf, []) := rfl

/-- Single step of literal Algorithm 1 on observation `u`. -/
@[expose]
def literalAlg1Step {L : ℕ} (st : LiteralAlg1State L) (u : GridPoint L) : LiteralAlg1State L :=
  let dNew := signDir u st.ePrev
  if dNew = .flat then st
  else
    let stack' :=
      if st.dir ≠ .flat ∧ dNew ≠ st.dir then
        if st.dir = .up then
          let res := popWhileMaxLiteral st.ePrev st.stack
          (.val st.ePrev, res.1) :: res.2
        else
          let res := popWhileMinLiteral st.ePrev st.stack
          (res.1, .val st.ePrev) :: res.2
      else st.stack
    { stack := stack', ePrev := u, dir := dNew }

/-- Definitional characterization of `literalAlg1Step`. -/
lemma literalAlg1Step_def {L : ℕ} (st : LiteralAlg1State L) (u : GridPoint L) :
    literalAlg1Step st u =
      let dNew := signDir u st.ePrev
      if dNew = .flat then st
      else
        let stack' :=
          if st.dir ≠ .flat ∧ dNew ≠ st.dir then
            if st.dir = .up then
              let res := popWhileMaxLiteral st.ePrev st.stack
              (.val st.ePrev, res.1) :: res.2
            else
              let res := popWhileMinLiteral st.ePrev st.stack
              (res.1, .val st.ePrev) :: res.2
          else st.stack
        { stack := stack', ePrev := u, dir := dNew } := rfl

/-- Executes literal Algorithm 1 across `u : GridSeq L` from $(\emptyset, u_0, 0)$. -/
@[expose]
def runLiteralAlg1State {L : ℕ} (u : GridSeq L) : LiteralAlg1State L :=
  u.tail.foldl literalAlg1Step ⟨[], u.head, .flat⟩

/-- Definitional characterization of `runLiteralAlg1State`. -/
lemma runLiteralAlg1State_def {L : ℕ} (u : GridSeq L) :
    runLiteralAlg1State u = u.tail.foldl literalAlg1Step ⟨[], u.head, .flat⟩ := rfl

/-- Bottom-to-top stack produced by running literal Algorithm 1 on
`u : GridSeq L`. -/
@[expose]
def runLiteralAlg1 {L : ℕ} (u : GridSeq L) : List (LiteralVal L × LiteralVal L) :=
  (runLiteralAlg1State u).stack.reverse

/-- Definitional characterization of `runLiteralAlg1`. -/
lemma runLiteralAlg1_def {L : ℕ} (u : GridSeq L) :
    runLiteralAlg1 u = (runLiteralAlg1State u).stack.reverse := rfl

end LiteralAlg1

/-! ### Paired Automaton with Strict Wiping Inequalities -/

section StrictPairedAutomaton

/-- Pops pairs `(M', m')` from the top of `s` using strict `M' < M`. -/
@[expose]
def popWhileMaxStrict {L : ℕ} (M : GridPoint L) :
    List (GridPoint L × GridPoint L) → List (GridPoint L × GridPoint L)
  | [] => []
  | (M', m') :: rest => if M' < M then popWhileMaxStrict M rest else (M', m') :: rest

/-- Definitional characterization of `popWhileMaxStrict`. -/
lemma popWhileMaxStrict_def {L : ℕ} (M : GridPoint L) (s : List (GridPoint L × GridPoint L)) :
    popWhileMaxStrict M s =
      match s with
      | [] => []
      | (M', m') :: rest => if M' < M then popWhileMaxStrict M rest else (M', m') :: rest := by
  cases s <;> rfl

@[simp, grind =]
lemma popWhileMaxStrict_nil {L : ℕ} (M : GridPoint L) :
    popWhileMaxStrict M ([] : List (GridPoint L × GridPoint L)) = [] := rfl

@[simp, grind =]
lemma popWhileMaxStrict_cons {L : ℕ} (M M' m' : GridPoint L)
    (rest : List (GridPoint L × GridPoint L)) :
    popWhileMaxStrict M ((M', m') :: rest) =
      if M' < M then popWhileMaxStrict M rest else (M', m') :: rest := rfl

/-- Pops pairs `(M', m')` from the top of `s` using strict `m < m'`. -/
@[expose]
def popWhileMinStrict {L : ℕ} (M m : GridPoint L) :
    List (GridPoint L × GridPoint L) → GridPoint L × List (GridPoint L × GridPoint L)
  | [] => (M, [])
  | (M', m') :: rest => if m < m' then popWhileMinStrict M' m rest else (M, (M', m') :: rest)

/-- Definitional characterization of `popWhileMinStrict`. -/
lemma popWhileMinStrict_def {L : ℕ} (M m : GridPoint L) (s : List (GridPoint L × GridPoint L)) :
    popWhileMinStrict M m s =
      match s with
      | [] => (M, [])
      | (M', m') :: rest =>
        if m < m' then popWhileMinStrict M' m rest else (M, (M', m') :: rest) := by
  cases s <;> rfl

@[simp, grind =]
lemma popWhileMinStrict_nil {L : ℕ} (M m : GridPoint L) :
    popWhileMinStrict M m ([] : List (GridPoint L × GridPoint L)) = (M, []) := rfl

@[simp, grind =]
lemma popWhileMinStrict_cons {L : ℕ} (M m M' m' : GridPoint L)
    (rest : List (GridPoint L × GridPoint L)) :
    popWhileMinStrict M m ((M', m') :: rest) =
      if m < m' then popWhileMinStrict M' m rest else (M, (M', m') :: rest) := rfl

/-- Single transition of the paired automaton using strict wiping inequalities. -/
@[expose]
def stackStepStrict {L : ℕ} (st : StackState L) (u : GridPoint L) : StackState L :=
  if u = st.ePrev then st
  else match st.dir with
  | .flat =>
    if st.ePrev < u then { st with ePrev := u, dir := .up }
    else { st with pendingMax := some st.ePrev, ePrev := u, dir := .down }
  | .up =>
    if st.ePrev < u then { st with ePrev := u }
    else
      { topPairs := popWhileMaxStrict st.ePrev st.topPairs
        pendingMax := some st.ePrev
        ePrev := u
        dir := .down }
  | .down =>
    if u < st.ePrev then { st with ePrev := u }
    else
      match st.pendingMax with
      | none => { st with ePrev := u, dir := .up }
      | some M =>
        let res := popWhileMinStrict M st.ePrev st.topPairs
        { topPairs := (res.1, st.ePrev) :: res.2
          pendingMax := none
          ePrev := u
          dir := .up }

/-- Definitional characterization of `stackStepStrict`. -/
lemma stackStepStrict_def {L : ℕ} (st : StackState L) (u : GridPoint L) :
    stackStepStrict st u =
      if u = st.ePrev then st
      else match st.dir with
      | .flat =>
        if st.ePrev < u then { st with ePrev := u, dir := .up }
        else { st with pendingMax := some st.ePrev, ePrev := u, dir := .down }
      | .up =>
        if st.ePrev < u then { st with ePrev := u }
        else
          { topPairs := popWhileMaxStrict st.ePrev st.topPairs
            pendingMax := some st.ePrev
            ePrev := u
            dir := .down }
      | .down =>
        if u < st.ePrev then { st with ePrev := u }
        else
          match st.pendingMax with
          | none => { st with ePrev := u, dir := .up }
          | some M =>
            let res := popWhileMinStrict M st.ePrev st.topPairs
            { topPairs := (res.1, st.ePrev) :: res.2
              pendingMax := none
              ePrev := u
              dir := .up } := rfl

/-- Finalizes a pending descending maximum using `popWhileMinStrict`. -/
@[expose]
def finalizeStackStrict {L : ℕ} (st : StackState L) : List (GridPoint L × GridPoint L) :=
  match st.pendingMax with
  | none => st.topPairs
  | some M =>
    let res := popWhileMinStrict M st.ePrev st.topPairs
    (res.1, st.ePrev) :: res.2

/-- Definitional characterization of `finalizeStackStrict`. -/
lemma finalizeStackStrict_def {L : ℕ} (st : StackState L) :
    finalizeStackStrict st =
      match st.pendingMax with
      | none => st.topPairs
      | some M =>
        let res := popWhileMinStrict M st.ePrev st.topPairs
        (res.1, st.ePrev) :: res.2 := rfl

/-- Runs `stackStepStrict` across `u : GridSeq L`. -/
@[expose]
def runStackStrict {L : ℕ} (u : GridSeq L) : StackState L :=
  u.tail.foldl stackStepStrict ⟨[], none, u.head, .flat⟩

/-- Definitional characterization of `runStackStrict`. -/
lemma runStackStrict_def {L : ℕ} (u : GridSeq L) :
    runStackStrict u = u.tail.foldl stackStepStrict ⟨[], none, u.head, .flat⟩ := rfl

/-- Bottom-to-top stack produced by the paired automaton using strict wiping inequalities. -/
@[expose]
def extremumStackStrict {L : ℕ} (u : GridSeq L) : List (GridPoint L × GridPoint L) :=
  (finalizeStackStrict (runStackStrict u)).reverse

/-- Definitional characterization of `extremumStackStrict`. -/
lemma extremumStackStrict_def {L : ℕ} (u : GridSeq L) :
    extremumStackStrict u = (finalizeStackStrict (runStackStrict u)).reverse := rfl

end StrictPairedAutomaton

/-! ### Concrete Counterexamples on $\mathcal{G}_2$ ($L = 2$) -/

section CounterexamplesG2

/-- Grid point $0 \in \mathcal{G}_2$. -/
@[expose] def g2Zero : GridPoint 2 := ⟨0⟩

/-- Definitional characterization of `g2Zero`. -/
lemma g2Zero_def : g2Zero = ⟨0⟩ := rfl

/-- Grid point $1/2 \in \mathcal{G}_2$. -/
@[expose] def g2Half : GridPoint 2 := ⟨1⟩

/-- Definitional characterization of `g2Half`. -/
lemma g2Half_def : g2Half = ⟨1⟩ := rfl

/-- Grid point $1 \in \mathcal{G}_2$. -/
@[expose] def g2One : GridPoint 2 := ⟨2⟩

/-- Definitional characterization of `g2One`. -/
lemma g2One_def : g2One = ⟨2⟩ := rfl

/-- Counterexample sequence $u = [0, 1, 0, 1/2] \in \mathcal{G}_2^4$. -/
@[expose]
def counterexamplePrematurePushSeq : GridSeq 2 :=
  ⟨[g2Zero, g2One, g2Zero, g2Half], by decide⟩

/-- Definitional characterization of `counterexamplePrematurePushSeq`. -/
lemma counterexamplePrematurePushSeq_def :
    counterexamplePrematurePushSeq = ⟨[g2Zero, g2One, g2Zero, g2Half], by decide⟩ := rfl

/-- Counterexample sequence $u = [0, 1, 0] \in \mathcal{G}_2^3$. -/
@[expose]
def counterexampleTerminalLoopSeq : GridSeq 2 :=
  ⟨[g2Zero, g2One, g2Zero], by decide⟩

/-- Definitional characterization of `counterexampleTerminalLoopSeq`. -/
lemma counterexampleTerminalLoopSeq_def :
    counterexampleTerminalLoopSeq = ⟨[g2Zero, g2One, g2Zero], by decide⟩ := rfl

/-- Counterexample sequence $u = [1, 0] \in \mathcal{G}_2^2$. -/
@[expose]
def counterexampleTerminalDescentSeq : GridSeq 2 :=
  ⟨[g2One, g2Zero], by decide⟩

/-- Definitional characterization of `counterexampleTerminalDescentSeq`. -/
lemma counterexampleTerminalDescentSeq_def :
    counterexampleTerminalDescentSeq = ⟨[g2One, g2Zero], by decide⟩ := rfl

/-- Counterexample sequence $u = [0, 1, 0, 1, 0] \in \mathcal{G}_2^5$. -/
@[expose]
def counterexampleEqualExtremaSeq : GridSeq 2 :=
  ⟨[g2Zero, g2One, g2Zero, g2One, g2Zero], by decide⟩

/-- Definitional characterization of `counterexampleEqualExtremaSeq`. -/
lemma counterexampleEqualExtremaSeq_def :
    counterexampleEqualExtremaSeq = ⟨[g2Zero, g2One, g2Zero, g2One, g2Zero], by decide⟩ := rfl

private lemma g2Zero_lt_g2Half : g2Zero < g2Half := by
  rw [GridPoint.lt_iff_index, g2Zero_def, g2Half_def]; decide

private lemma g2Half_lt_g2One : g2Half < g2One := by
  rw [GridPoint.lt_iff_index, g2Half_def, g2One_def]; decide

private lemma g2Zero_lt_g2One : g2Zero < g2One := g2Zero_lt_g2Half.trans g2Half_lt_g2One
private lemma g2Zero_ne_g2One : g2Zero ≠ g2One := g2Zero_lt_g2One.ne
private lemma g2One_ne_g2Zero : g2One ≠ g2Zero := g2Zero_lt_g2One.ne'
private lemma g2Half_ne_g2Zero : g2Half ≠ g2Zero := g2Zero_lt_g2Half.ne'

private lemma g2Zero_idx_lt_g2One : g2Zero.index < g2One.index :=
  GridPoint.lt_iff_index.mp g2Zero_lt_g2One

private lemma g2Zero_idx_lt_g2Half : g2Zero.index < g2Half.index :=
  GridPoint.lt_iff_index.mp g2Zero_lt_g2Half

private lemma signDir_one_zero : signDir g2One g2Zero = .up := by
  simp [signDir_def, g2One_ne_g2Zero, g2Zero_idx_lt_g2One]

private lemma signDir_zero_one : signDir g2Zero g2One = .down := by
  simp [signDir_def, g2Zero_ne_g2One, not_lt_of_gt g2Zero_lt_g2One]

private lemma signDir_half_zero : signDir g2Half g2Zero = .up := by
  simp [signDir_def, g2Half_ne_g2Zero, g2Zero_idx_lt_g2Half]

private lemma litStep_flat_up :
    literalAlg1Step ⟨[], g2Zero, .flat⟩ g2One = ⟨[], g2One, .up⟩ := by
  simp [literalAlg1Step_def, signDir_one_zero]

private lemma litStep_up_down :
    literalAlg1Step ⟨[], g2One, .up⟩ g2Zero =
      ⟨[(.val g2One, .negInf)], g2Zero, .down⟩ := by
  simp [literalAlg1Step_def, signDir_zero_one]

private lemma litStep_down_half :
    literalAlg1Step ⟨[(.val g2One, .negInf)], g2Zero, .down⟩ g2Half =
      ⟨[(.val g2One, .val g2Zero), (.val g2One, .negInf)], g2Half, .up⟩ := by
  simp [literalAlg1Step_def, signDir_half_zero, popWhileMinLiteral_def, initMaxLast_cons,
    popWhileMinLiteralAux_cons, not_lt_of_gt (LiteralVal.negInf_lt_val g2Zero)]

private lemma litStep_down_one :
    literalAlg1Step ⟨[(.val g2One, .negInf)], g2Zero, .down⟩ g2One =
      ⟨[(.val g2One, .val g2Zero), (.val g2One, .negInf)], g2One, .up⟩ := by
  simp [literalAlg1Step_def, signDir_one_zero, popWhileMinLiteral_def, initMaxLast_cons,
    popWhileMinLiteralAux_cons, not_lt_of_gt (LiteralVal.negInf_lt_val g2Zero)]

private lemma litStep_up_down_loop :
    literalAlg1Step ⟨[(.val g2One, .val g2Zero), (.val g2One, .negInf)], g2One, .up⟩ g2Zero =
      ⟨[(.val g2One, .val g2Zero), (.val g2One, .val g2Zero), (.val g2One, .negInf)],
        g2Zero, .down⟩ := by
  simp [literalAlg1Step_def, signDir_zero_one, popWhileMaxLiteral_def, initMinLast_cons,
    popWhileMaxLiteralAux_cons]

private lemma litStep_down_one_loop :
    literalAlg1Step ⟨[(.val g2One, .val g2Zero), (.val g2One, .negInf)], g2Zero, .down⟩ g2One =
      ⟨[(.val g2One, .val g2Zero), (.val g2One, .val g2Zero), (.val g2One, .negInf)],
        g2One, .up⟩ := by
  simp [literalAlg1Step_def, signDir_one_zero, popWhileMinLiteral_def, initMaxLast_cons,
    popWhileMinLiteralAux_cons]

private lemma step_flat_up :
    stackStep ⟨[], none, g2Zero, .flat⟩ g2One = ⟨[], none, g2One, .up⟩ := by
  simp [stackStep_def, g2One_ne_g2Zero, g2Zero_idx_lt_g2One]

private lemma step_up_down :
    stackStep ⟨[], none, g2One, .up⟩ g2Zero = ⟨[], some g2One, g2Zero, .down⟩ := by
  simp [stackStep_def, g2Zero_ne_g2One, not_lt_of_gt g2Zero_lt_g2One]

private lemma step_down_half :
    stackStep ⟨[], some g2One, g2Zero, .down⟩ g2Half = ⟨[(g2One, g2Zero)], none, g2Half, .up⟩ := by
  simp [stackStep_def, g2Half_ne_g2Zero, not_lt_of_gt g2Zero_lt_g2Half]

private lemma step_down_one :
    stackStep ⟨[], some g2One, g2Zero, .down⟩ g2One = ⟨[(g2One, g2Zero)], none, g2One, .up⟩ := by
  simp [stackStep_def, g2One_ne_g2Zero, not_lt_of_gt g2Zero_lt_g2One]

private lemma step_up_down_loop :
    stackStep ⟨[(g2One, g2Zero)], none, g2One, .up⟩ g2Zero = ⟨[], some g2One, g2Zero, .down⟩ := by
  simp [stackStep_def, g2Zero_ne_g2One, not_lt_of_gt g2Zero_lt_g2One, popWhileMax_cons]

private lemma stepStrict_flat_up :
    stackStepStrict ⟨[], none, g2Zero, .flat⟩ g2One = ⟨[], none, g2One, .up⟩ := by
  simp [stackStepStrict_def, g2One_ne_g2Zero, g2Zero_idx_lt_g2One]

private lemma stepStrict_up_down :
    stackStepStrict ⟨[], none, g2One, .up⟩ g2Zero = ⟨[], some g2One, g2Zero, .down⟩ := by
  simp [stackStepStrict_def, g2Zero_ne_g2One, not_lt_of_gt g2Zero_lt_g2One]

private lemma stepStrict_down_one :
    stackStepStrict ⟨[], some g2One, g2Zero, .down⟩ g2One =
      ⟨[(g2One, g2Zero)], none, g2One, .up⟩ := by
  simp [stackStepStrict_def, g2One_ne_g2Zero, not_lt_of_gt g2Zero_lt_g2One]

private lemma stepStrict_up_down_loop :
    stackStepStrict ⟨[(g2One, g2Zero)], none, g2One, .up⟩ g2Zero =
      ⟨[(g2One, g2Zero)], some g2One, g2Zero, .down⟩ := by
  simp [stackStepStrict_def, g2Zero_ne_g2One, not_lt_of_gt g2Zero_lt_g2One, popWhileMaxStrict_cons]

/-- **Counterexample 1 (Premature peak push and sentinel / duplicate-maximum discrepancy)**:
on $u = [0, 1, 0, 1/2] \in \mathcal{G}_2^4$, literal Algorithm 1 outputs `[(1, -∞), (1, 0)]`,
whereas `extremumStack` outputs `[(1, 0)]` and satisfies `IsValidExtremumStack`. -/
theorem literalAlg1_premature_push_counterexample :
    runLiteralAlg1 counterexamplePrematurePushSeq =
      [(.val g2One, .negInf), (.val g2One, .val g2Zero)] ∧
    (.val g2One, LiteralVal.negInf) ∈ runLiteralAlg1 counterexamplePrematurePushSeq ∧
    ¬ List.Pairwise (· > ·)
        ((runLiteralAlg1 counterexamplePrematurePushSeq).map Prod.fst) ∧
    extremumStack counterexamplePrematurePushSeq = [(g2One, g2Zero)] ∧
    IsValidExtremumStack (extremumStack counterexamplePrematurePushSeq) := by
  have hlit : runLiteralAlg1 counterexamplePrematurePushSeq =
      [(.val g2One, .negInf), (.val g2One, .val g2Zero)] := by
    rw [runLiteralAlg1_def, runLiteralAlg1State_def, counterexamplePrematurePushSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, litStep_flat_up, litStep_up_down, litStep_down_half]
  have hmem : (.val g2One, LiteralVal.negInf) ∈ runLiteralAlg1 counterexamplePrematurePushSeq := by
    rw [hlit]; simp
  have hnotpw : ¬ List.Pairwise (· > ·)
      ((runLiteralAlg1 counterexamplePrematurePushSeq).map Prod.fst) := by
    rw [hlit]
    intro hpw
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at hpw
    exact lt_irrefl _ (hpw.1 _ (Or.inl rfl))
  have hext : extremumStack counterexamplePrematurePushSeq = [(g2One, g2Zero)] := by
    rw [extremumStack_def, runStack_def, counterexamplePrematurePushSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, step_flat_up, step_up_down, step_down_half,
      finalizeStack_def]
  exact ⟨hlit, hmem, hnotpw, hext, extremumStack_isValid counterexamplePrematurePushSeq⟩

/-- **Counterexample 2 (Unconfirmed terminal extremum discrepancy)**:
on $u = [0, 1, 0]$ and $u' = [1, 0]$, literal Algorithm 1 outputs `[(1, -∞)]` and `[]`, whereas
`extremumStack` finalizes both to `[(1, 0)]` satisfying `IsValidExtremumStack`. -/
theorem literalAlg1_terminal_descent_counterexample :
    runLiteralAlg1 counterexampleTerminalLoopSeq = [(.val g2One, .negInf)] ∧
    runLiteralAlg1 counterexampleTerminalDescentSeq = [] ∧
    extremumStack counterexampleTerminalLoopSeq = [(g2One, g2Zero)] ∧
    extremumStack counterexampleTerminalDescentSeq = [(g2One, g2Zero)] ∧
    IsValidExtremumStack (extremumStack counterexampleTerminalLoopSeq) ∧
    IsValidExtremumStack (extremumStack counterexampleTerminalDescentSeq) := by
  have hlit1 : runLiteralAlg1 counterexampleTerminalLoopSeq = [(.val g2One, .negInf)] := by
    rw [runLiteralAlg1_def, runLiteralAlg1State_def, counterexampleTerminalLoopSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, litStep_flat_up, litStep_up_down]
  have hlit2 : runLiteralAlg1 counterexampleTerminalDescentSeq = [] := by
    rw [runLiteralAlg1_def, runLiteralAlg1State_def, counterexampleTerminalDescentSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, literalAlg1Step_def, signDir_zero_one]
  have hext1 : extremumStack counterexampleTerminalLoopSeq = [(g2One, g2Zero)] := by
    rw [extremumStack_def, runStack_def, counterexampleTerminalLoopSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, step_flat_up, step_up_down, finalizeStack_def]
  have hext2 : extremumStack counterexampleTerminalDescentSeq = [(g2One, g2Zero)] := by
    rw [extremumStack_def, runStack_def, counterexampleTerminalDescentSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, stackStep_def, g2Zero_ne_g2One,
      not_lt_of_gt g2Zero_lt_g2One, finalizeStack_def]
  exact ⟨hlit1, hlit2, hext1, hext2,
    extremumStack_isValid counterexampleTerminalLoopSeq,
    extremumStack_isValid counterexampleTerminalDescentSeq⟩

/-- **Counterexample 3 (Strict-versus-weak wiping inequality on equal extrema)**:
on $u = [0, 1, 0, 1, 0]$, `runLiteralAlg1` and `extremumStackStrict` fail to wipe duplicate loops,
violating `IsValidExtremumStack`, whereas `extremumStack` returns `[(1, 0)]`. -/
theorem literalAlg1_equal_extrema_counterexample :
    runLiteralAlg1 counterexampleEqualExtremaSeq =
      [(.val g2One, .negInf), (.val g2One, .val g2Zero), (.val g2One, .val g2Zero)] ∧
    extremumStackStrict counterexampleEqualExtremaSeq =
      [(g2One, g2Zero), (g2One, g2Zero)] ∧
    ¬ IsValidExtremumStack (extremumStackStrict counterexampleEqualExtremaSeq) ∧
    extremumStack counterexampleEqualExtremaSeq = [(g2One, g2Zero)] ∧
    IsValidExtremumStack (extremumStack counterexampleEqualExtremaSeq) := by
  have hlit : runLiteralAlg1 counterexampleEqualExtremaSeq =
      [(.val g2One, .negInf), (.val g2One, .val g2Zero), (.val g2One, .val g2Zero)] := by
    rw [runLiteralAlg1_def, runLiteralAlg1State_def, counterexampleEqualExtremaSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, litStep_flat_up, litStep_up_down, litStep_down_one,
      litStep_up_down_loop]
  have hstr : extremumStackStrict counterexampleEqualExtremaSeq =
      [(g2One, g2Zero), (g2One, g2Zero)] := by
    rw [extremumStackStrict_def, runStackStrict_def, counterexampleEqualExtremaSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, stepStrict_flat_up, stepStrict_up_down,
      stepStrict_down_one, stepStrict_up_down_loop, finalizeStackStrict_def, popWhileMinStrict_cons]
  have hnotval : ¬ IsValidExtremumStack (extremumStackStrict counterexampleEqualExtremaSeq) := by
    rw [hstr, isValidExtremumStack_iff]
    rintro ⟨hmax, -, -⟩
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at hmax
    exact lt_irrefl _ (hmax.1 _ (Or.inl rfl))
  have hext : extremumStack counterexampleEqualExtremaSeq = [(g2One, g2Zero)] := by
    rw [extremumStack_def, runStack_def, counterexampleEqualExtremaSeq_def]
    simp [GridSeq.head_def, GridSeq.tail_def, step_flat_up, step_up_down, step_down_one,
      step_up_down_loop, finalizeStack_def]
  exact ⟨hlit, hstr, hnotval, hext, extremumStack_isValid counterexampleEqualExtremaSeq⟩

end CounterexamplesG2

end Papers.arxiv_2605_18885

end
