module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-Enforced Pure Oracle RAM Algorithms for `MonomialGroup` and Subclass Deciders

Implements genuine cost-enforced pure `RAMStmt` algorithms (no opaque Lean callbacks) for:

* Multiplication and inversion in `MonomialGroup K L hK` in `O((t + 1)²)` = `O((log n + 1)²)` RAM
  steps (`Lemma \ref{GamisAb}(2)`, `main.tex:187-192`).
* Binary exponentiation `x ^ e` in `MonomialGroup K L hK` in `O((log e + 1)(t + 1)²)` RAM steps.
* The deterministic subclass-decider interface `IsRAMSubclassDecider` on invariant factors
  `m₀ ∣ m₁ ∣ … ∣ m_{r-1}` (`2 ≤ m_i`), together with concrete pure `RAMStmt` deciders for all
  six paper subclasses: `rankAtMostClass k`, `cyclicClass`, `pGroupClass p`, `vectorSpaceClass p`,
  `evenRankClass`, and `isoZ4PowClass m`.

## Main definitions

* `ramSeq`, `forUpProg`, `forDownProg`: structured pure-RAM loop combinators.
* `monomialMulProg`, `monomialInvProg`, `monomialPowProg`: `MonomialGroup` arithmetic in `RAMStmt`.
* `IsRAMSubclassDecider`: pure `RAMStmt` decider on invariant factors (`arrFactors`, `regR`,
  `regN`) with certified time bound `T`.
* `decideRankAtMostProg`, `decideCyclicProg`, `decidePGroupProg`, `decideVectorSpaceProg`,
  `decideEvenRankProg`, `decideIsoZ4PowProg`.

## Main results

* `monomialMulProg_spec`, `monomialInvProg_spec`: exact agreement with `MonomialGroup` operations
  and `O((t + 1)²)` RAM step bounds (`Lemma \ref{GamisAb}(2)`).
* `monomialPowProg_spec`: exact binary exponentiation in `MonomialGroup`.
* `rankAtMost_ramDecider`, `cyclic_ramDecider`, `pGroup_ramDecider`, `vectorSpace_ramDecider`,
  `evenRank_ramDecider`, `isoZ4Pow_ramDecider`.
-/

public section

namespace Papers.arxiv_2606_23162

/-! ### Standard RAM Array and Register Layout -/

/-- Array holding generator orders `K[0..t-1]`. -/
abbrev arrK : ℕ := 0
/-- Array holding flattened triangular relations `L[i * t + j]`. -/
abbrev arrL : ℕ := 1
/-- Array holding first monomial operand `x[0..t-1]`. -/
abbrev arrX : ℕ := 2
/-- Array holding second monomial operand `y[0..t-1]`. -/
abbrev arrY : ℕ := 3
/-- Array holding monomial arithmetic output `z[0..t-1]`. -/
abbrev arrZ : ℕ := 4
/-- Scratch array for inversion and binary exponentiation `w[0..t-1]`. -/
abbrev arrW : ℕ := 5
/-- Flattened `t × t` modular SNF matrix `M[r * t + c]`. -/
abbrev arrMat : ℕ := 6
/-- Flattened `t × t` modular SNF basis vectors `B[c * t + j]`. -/
abbrev arrBasis : ℕ := 7
/-- Extracted invariant factors `m[0..r-1]`. -/
abbrev arrFactors : ℕ := 8
/-- Extracted SNF basis vectors `B_out[i * t + j]`. -/
abbrev arrBasisOut : ℕ := 9

/-- Register holding the number of generators `t`. -/
abbrev regT : ℕ := 0
/-- Register holding the group order `N = ∏ K i`. -/
abbrev regN : ℕ := 1
/-- Register holding the invariant-factor rank `r`. -/
abbrev regR : ℕ := 2
/-- Register holding the boolean output (`0` or `1`) of a decider/tester. -/
abbrev regOut : ℕ := 3
/-- Register holding the exponent `e` for `monomialPowProg`. -/
abbrev regExp : ℕ := 4
/-- Register holding the bit-length bound for `monomialPowProg`. -/
abbrev regBits : ℕ := 5

/-! ### Structured Pure RAM Combinators and Loop Specifications -/

/-- Sequence a list of `RAMStmt` statements right-associatively. -/
@[expose]
def ramSeq : List RAMStmt → RAMStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (ramSeq rest)

/-- Empty `ramSeq` equals `.skip`. -/
theorem ramSeq_nil : ramSeq [] = .skip := rfl
/-- Singleton `ramSeq` equals its sole statement. -/
theorem ramSeq_singleton (s : RAMStmt) : ramSeq [s] = s := rfl
/-- Cons-cons `ramSeq` equals `.seq`. -/
theorem ramSeq_cons_cons (s₁ s₂ : RAMStmt) (rest : List RAMStmt) :
    ramSeq (s₁ :: s₂ :: rest) = .seq s₁ (ramSeq (s₂ :: rest)) := rfl

/-- `ramSeq` of pure statements is pure. -/
theorem ramSeq_isPure {l : List RAMStmt} (hl : ∀ s ∈ l, s.IsPure) : (ramSeq l).IsPure := by
  induction l with
  | nil => trivial
  | cons a tl ih =>
    cases tl with
    | nil => exact hl a (List.mem_cons_self)
    | cons b tl' =>
      exact ⟨hl a List.mem_cons_self, ih fun s hs => hl s (List.mem_cons_of_mem a hs)⟩

/-- Ascending `for` loop: runs `body` with `regIdx = 0, 1, ..., limit - 1`, storing `limit` in
`regLim`. Requires `regIdx ≠ regLim` and `body` to preserve `regIdx` and `regLim`. -/
@[expose]
def forUpProg (regIdx regLim : ℕ) (limit : RAMExpr) (body : RAMStmt) : RAMStmt :=
  .seq (.assign regLim limit)
    (.seq (.assign regIdx (.const 0))
      (.whileBound (.reg regLim) (.lt (.reg regIdx) (.reg regLim))
        (.seq body (.assign regIdx (.add (.reg regIdx) (.const 1))))))

/-- Structural expansion of `forUpProg`. -/
theorem forUpProg_eq (regIdx regLim : ℕ) (limit : RAMExpr) (body : RAMStmt) :
    forUpProg regIdx regLim limit body =
      .seq (.assign regLim limit)
        (.seq (.assign regIdx (.const 0))
          (.whileBound (.reg regLim) (.lt (.reg regIdx) (.reg regLim))
            (.seq body (.assign regIdx (.add (.reg regIdx) (.const 1)))))) := rfl

/-- `forUpProg` is pure whenever `body` is pure. -/
theorem forUpProg_isPure {regIdx regLim : ℕ} {limit : RAMExpr} {body : RAMStmt}
    (hb : body.IsPure) : (forUpProg regIdx regLim limit body).IsPure :=
  ⟨trivial, trivial, hb, trivial⟩

/-- Descending `for` loop: runs `body` with `regIdx = limit - 1, limit - 2, ..., 0`, using `regRem`
as the countdown register. Requires `regIdx ≠ regRem` and `body` to preserve `regRem`. -/
@[expose]
def forDownProg (regIdx regRem : ℕ) (limit : RAMExpr) (body : RAMStmt) : RAMStmt :=
  .seq (.assign regRem limit)
    (.whileBound (.reg regRem) (.lt (.const 0) (.reg regRem))
      (.seq (.assign regRem (.sub (.reg regRem) (.const 1)))
        (.seq (.assign regIdx (.reg regRem)) body)))

/-- `forDownProg` is pure whenever `body` is pure. -/
theorem forDownProg_isPure {regIdx regRem : ℕ} {limit : RAMExpr} {body : RAMStmt}
    (hb : body.IsPure) : (forDownProg regIdx regRem limit body).IsPure :=
  ⟨trivial, trivial, trivial, hb⟩

private theorem execPure_skip (s : RAMState) :
    RAMStmt.execPure s .skip = (s, 1) := rfl

private theorem execPure_assign (s : RAMState) (r : ℕ) (e : RAMExpr) :
    RAMStmt.execPure s (.assign r e) = (s.setReg r (e.eval s), 1 + e.cost) := rfl

private theorem execPure_store (s : RAMState) (a : ℕ) (idx val : RAMExpr) :
    RAMStmt.execPure s (.store a idx val) =
      (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost) := rfl

private theorem execPure_seq (s : RAMState) (p q : RAMStmt) :
    RAMStmt.execPure s (.seq p q) =
      let (s₁, c₁) := p.execPure s
      let (s₂, c₂) := q.execPure s₁
      (s₂, c₁ + c₂) := rfl

private theorem execPure_ite (s : RAMState) (cond : RAMExpr) (tBranch fBranch : RAMStmt) :
    RAMStmt.execPure s (.ite cond tBranch fBranch) =
      if cond.eval s ≠ 0 then
        let (s₁, c₁) := tBranch.execPure s
        (s₁, cond.cost + c₁)
      else
        let (s₁, c₁) := fBranch.execPure s
        (s₁, cond.cost + c₁) := rfl

private theorem execPure_whileBound (s : RAMState) (bound cond : RAMExpr) (body : RAMStmt) :
    RAMStmt.execPure s (.whileBound bound cond body) =
      let (s', c') := RAMStmt.execPureLoop (fun st => body.execPure st) cond (bound.eval s) s
      (s', bound.cost + c') := rfl

/-- Generic specification for `forUpProg`: given an invariant `Inv i s` preserved across each body
step and a per-iteration step cap `B`, `forUpProg` establishes `Inv L` in at most
`limit.cost + 6 + L * (B + 7)` RAM steps. -/
theorem forUpProg_spec {regIdx regLim : ℕ} (hne : regIdx ≠ regLim) (limit : RAMExpr)
    (body : RAMStmt) (s₀ : RAMState) (Inv : ℕ → RAMState → Prop) (B : ℕ)
    (hinit : Inv 0 ((s₀.setReg regLim (limit.eval s₀)).setReg regIdx 0))
    (hstep : ∀ (i : ℕ) (s : RAMState),
      i < limit.eval s₀ → s.regs regIdx = i → s.regs regLim = limit.eval s₀ → Inv i s →
      (body.execPure s).1.regs regIdx = i ∧
      (body.execPure s).1.regs regLim = limit.eval s₀ ∧
      Inv (i + 1) ((body.execPure s).1.setReg regIdx (i + 1)) ∧
      (body.execPure s).2 ≤ B) :
    ((forUpProg regIdx regLim limit body).execPure s₀).1.regs regIdx = limit.eval s₀ ∧
    ((forUpProg regIdx regLim limit body).execPure s₀).1.regs regLim = limit.eval s₀ ∧
    Inv (limit.eval s₀) ((forUpProg regIdx regLim limit body).execPure s₀).1 ∧
    ((forUpProg regIdx regLim limit body).execPure s₀).2 ≤
      limit.cost + 6 + limit.eval s₀ * (B + 7) := by
  set L := limit.eval s₀
  set s₁ := (s₀.setReg regLim L).setReg regIdx 0
  have hs₁_lim : s₁.regs regLim = L := by simp [s₁, hne.symm]
  have hs₁_idx : s₁.regs regIdx = 0 := by simp [s₁]
  set stepF : RAMState → RAMState × ℕ :=
    fun st => (RAMStmt.seq body (.assign regIdx (.add (.reg regIdx) (.const 1)))).execPure st
  suffices hloop : ∀ (rem i : ℕ) (s : RAMState),
      i + rem = L → s.regs regIdx = i → s.regs regLim = L → Inv i s →
      let res := RAMStmt.execPureLoop stepF (.lt (.reg regIdx) (.reg regLim)) rem s
      res.1.regs regIdx = L ∧ res.1.regs regLim = L ∧ Inv L res.1 ∧
        res.2 ≤ 1 + rem * (B + 7) by
    have hl := hloop L 0 s₁ (zero_add L) hs₁_idx hs₁_lim hinit
    rw [forUpProg, execPure_seq, execPure_assign]
    dsimp only
    rw [execPure_seq, execPure_assign]
    dsimp only
    rw [execPure_whileBound]
    simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const, RAMExpr.cost_reg]
    change (RAMStmt.execPureLoop stepF _ (s₁.regs regLim) s₁).1.regs regIdx = L ∧
      (RAMStmt.execPureLoop stepF _ (s₁.regs regLim) s₁).1.regs regLim = L ∧
      Inv L (RAMStmt.execPureLoop stepF _ (s₁.regs regLim) s₁).1 ∧
      1 + limit.cost + (1 + 1 + (1 + (RAMStmt.execPureLoop stepF _ (s₁.regs regLim) s₁).2)) ≤
        limit.cost + 6 + L * (B + 7)
    rw [hs₁_lim]
    exact ⟨hl.1, hl.2.1, hl.2.2.1, by have hc := hl.2.2.2; omega⟩
  intro rem
  induction rem with
  | zero =>
    intro i s hi hidx hlim hinv
    have hiL : i = L := by omega
    subst hiL
    exact ⟨hidx, hlim, hinv, by simp [RAMStmt.execPureLoop_zero]⟩
  | succ rem ih =>
    intro i s hi hidx hlim hinv
    have hilt : i < L := by omega
    simp only [RAMStmt.execPureLoop_succ, RAMExpr.eval_reg, RAMExpr.eval_lt, RAMExpr.cost_reg,
      RAMExpr.cost_lt]
    simp only [hidx, hlim, hilt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    have hbody := hstep i s hilt hidx hlim hinv
    have hst : stepF s = ((body.execPure s).1.setReg regIdx (i + 1), (body.execPure s).2 + 4) := by
      simp only [stepF, execPure_seq, execPure_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add, hbody.1]
    rw [hst]
    have hnext := ih (i + 1) ((body.execPure s).1.setReg regIdx (i + 1)) (by omega)
      (by simp) (by simp [hne.symm, hbody.2.1]) hbody.2.2.1
    refine ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
    have hc' := hbody.2.2.2
    have hnc := hnext.2.2.2
    nlinarith

/-- Generic specification for `forDownProg`: given an invariant `Inv rem s` holding at `rem = L`
and preserved from `rem + 1` down to `rem` when `body` runs with `regIdx = rem, regRem = rem`,
`forDownProg` establishes `Inv 0` in at most `limit.cost + 4 + L * (B + 10)` RAM steps. -/
theorem forDownProg_spec {regIdx regRem : ℕ} (hne : regIdx ≠ regRem) (limit : RAMExpr)
    (body : RAMStmt) (s₀ : RAMState) (Inv : ℕ → RAMState → Prop) (B : ℕ)
    (hinit : Inv (limit.eval s₀) (s₀.setReg regRem (limit.eval s₀)))
    (hstep : ∀ (rem : ℕ) (s : RAMState),
      rem < limit.eval s₀ → s.regs regRem = rem → s.regs regIdx = rem → Inv (rem + 1) s →
      (body.execPure s).1.regs regRem = rem ∧
      Inv rem (body.execPure s).1 ∧
      (body.execPure s).2 ≤ B)
    (hset : ∀ (rem : ℕ) (s : RAMState),
      rem < limit.eval s₀ → Inv (rem + 1) s →
      Inv (rem + 1) ((s.setReg regRem rem).setReg regIdx rem)) :
    ((forDownProg regIdx regRem limit body).execPure s₀).1.regs regRem = 0 ∧
    Inv 0 ((forDownProg regIdx regRem limit body).execPure s₀).1 ∧
    ((forDownProg regIdx regRem limit body).execPure s₀).2 ≤
      limit.cost + 4 + limit.eval s₀ * (B + 10) := by
  set L := limit.eval s₀
  set s₁ := s₀.setReg regRem L
  have hs₁_rem : s₁.regs regRem = L := by simp [s₁]
  set stepF : RAMState → RAMState × ℕ :=
    fun st => (RAMStmt.seq (.assign regRem (.sub (.reg regRem) (.const 1)))
      (.seq (.assign regIdx (.reg regRem)) body)).execPure st
  suffices hloop : ∀ (rem : ℕ) (s : RAMState),
      rem ≤ L → s.regs regRem = rem → Inv rem s →
      let res := RAMStmt.execPureLoop stepF (.lt (.const 0) (.reg regRem)) rem s
      res.1.regs regRem = 0 ∧ Inv 0 res.1 ∧ res.2 ≤ 1 + rem * (B + 10) by
    have hl := hloop L s₁ le_rfl hs₁_rem hinit
    rw [forDownProg, execPure_seq, execPure_assign]
    dsimp only
    rw [execPure_whileBound]
    simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
    change (RAMStmt.execPureLoop stepF _ (s₁.regs regRem) s₁).1.regs regRem = 0 ∧
      Inv 0 (RAMStmt.execPureLoop stepF _ (s₁.regs regRem) s₁).1 ∧
      1 + limit.cost + (1 + (RAMStmt.execPureLoop stepF _ (s₁.regs regRem) s₁).2) ≤
        limit.cost + 4 + L * (B + 10)
    rw [hs₁_rem]
    exact ⟨hl.1, hl.2.1, by have hc := hl.2.2; omega⟩
  intro rem
  induction rem with
  | zero =>
    intro s _ hrem hinv
    exact ⟨hrem, hinv, by simp [RAMStmt.execPureLoop_zero]⟩
  | succ rem ih =>
    intro s hle hrem hinv
    have hlt : rem < L := by omega
    simp only [RAMStmt.execPureLoop_succ, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_lt,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
    simp only [hrem, Nat.succ_pos, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    set sPre := (s.setReg regRem rem).setReg regIdx rem
    have hst : stepF s = ((body.execPure sPre).1, 6 + (body.execPure sPre).2) := by
      simp only [stepF, execPure_seq, execPure_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_sub, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_sub, hrem,
        Nat.add_sub_cancel, RAMState.setReg_regs_same, sPre]
      exact Prod.ext rfl (by omega)
    rw [hst]
    have hbody := hstep rem sPre hlt (by simp [sPre, hne.symm]) (by simp [sPre])
      (hset rem s hlt hinv)
    have hnext := ih (body.execPure sPre).1 (by omega) hbody.1 hbody.2.1
    refine ⟨hnext.1, hnext.2.1, ?_⟩
    have hc₁ := hbody.2.2
    have hc₂ := hnext.2.2
    nlinarith

/-! ### `MonomialGroup` Multiplication and Inversion (`Lemma \ref{GamisAb}(2)`) -/

/-- State predicate: `arrK`, `arrL`, `regT` encode the monomial-group presentation `(t, K, L)`. -/
@[expose]
def RAMHasKL {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (s : RAMState) : Prop :=
  s.regs regT = t ∧
  (∀ i : Fin t, s.arrs arrK i.val = K i) ∧
  (∀ i j : Fin t, s.arrs arrL (i.val * t + j.val) = L i j)

/-- State predicate: array `arrId` holds the canonical exponent vector of `x : MonomialGroup`. -/
@[expose]
def RAMHasElem {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (arrId : ℕ) (x : MonomialGroup K L hK) (s : RAMState) : Prop :=
  ∀ i : Fin t, s.arrs arrId i.val = (x.exp i).val

/-- Pure `RAMStmt` multiplying `x` (in `arrX`) and `y` (in `arrY`) in `MonomialGroup K L hK`,
writing `x * y` into `arrZ`. Uses only scratch registers `10..14` and writes only `arrZ`.
Implements top-down triangular reduction in `O((t + 1)²)` steps (`Lemma \ref{GamisAb}(2)`). -/
def monomialMulProg : RAMStmt :=
  -- Step 1: z[i] := x[i] + y[i] for i = 0 .. t - 1 (uses regs 10, 11)
  let initLoop := forUpProg 10 11 (.reg regT)
    (.store arrZ (.reg 10) (.add (.load arrX (.reg 10)) (.load arrY (.reg 10))))
  -- Step 2: for i = t - 1 down to 0 (uses regs 10, 11):
  --   q := z[i] / K[i]; z[i] := z[i] % K[i] (reg 12 := q)
  --   for j = 0 .. i - 1 (uses regs 13, 14): z[j] := z[j] + q * L[i * t + j]
  let innerCarry := forUpProg 13 14 (.reg 10)
    (.store arrZ (.reg 13)
      (.add (.load arrZ (.reg 13))
        (.mul (.reg 12) (.load arrL (.add (.mul (.reg 10) (.reg regT)) (.reg 13))))))
  let outerBody := ramSeq
    [ .assign 12 (.div (.load arrZ (.reg 10)) (.load arrK (.reg 10))),
      .store arrZ (.reg 10) (.mod (.load arrZ (.reg 10)) (.load arrK (.reg 10))),
      innerCarry ]
  .seq initLoop (forDownProg 10 11 (.reg regT) outerBody)

/-- `monomialMulProg` is a pure (deterministic, oracle-free) `RAMStmt`. -/
theorem monomialMulProg_isPure : monomialMulProg.IsPure := by
  unfold monomialMulProg
  refine ⟨forUpProg_isPure trivial, forDownProg_isPure (ramSeq_isPure ?_)⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · trivial
  · trivial
  · exact forUpProg_isPure trivial

/-- **Specification of `monomialMulProg` (`Lemma \ref{GamisAb}(2)`, `main.tex:187-192`)**:
computes `x * y` into `arrZ`, preserves all registers outside `10..14` and all arrays other than
`arrZ`, and runs in at most `25 * (t + 1)²` RAM steps. -/
theorem monomialMulProg_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (x y : MonomialGroup K L hK) (s₀ : RAMState)
    (hKL : RAMHasKL K L s₀) (hx : RAMHasElem arrX x s₀) (hy : RAMHasElem arrY y s₀) :
    RAMHasElem arrZ (x * y) (monomialMulProg.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 15 ≤ r) → (monomialMulProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrZ → (monomialMulProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (monomialMulProg.execPure s₀).2 ≤ 25 * (t + 1) ^ 2 := by
  obtain ⟨ht, hKa, hLa⟩ := hKL
  -- Part 1: initLoop populates arrZ[i] = x[i] + y[i] for i < t.
  let initBody : RAMStmt :=
    .store arrZ (.reg 10) (.add (.load arrX (.reg 10)) (.load arrY (.reg 10)))
  let initLoop := forUpProg 10 11 (.reg regT) initBody
  let Inv1 (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrZ → s.arrs a = s₀.arrs a) ∧
    (∀ i : Fin t, i.val < m → s.arrs arrZ i.val = (x.exp i).val + (y.exp i).val)
  have hinit1 : Inv1 0 ((s₀.setReg 11 (RAMExpr.eval s₀ (.reg regT))).setReg 10 0) :=
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ => by simp, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hstep1 : ∀ (i : ℕ) (s : RAMState),
      i < RAMExpr.eval s₀ (.reg regT) → s.regs 10 = i → s.regs 11 = RAMExpr.eval s₀ (.reg regT) →
      Inv1 i s →
      (initBody.execPure s).1.regs 10 = i ∧
      (initBody.execPure s).1.regs 11 = RAMExpr.eval s₀ (.reg regT) ∧
      Inv1 (i + 1) ((initBody.execPure s).1.setReg 10 (i + 1)) ∧
      (initBody.execPure s).2 ≤ 7 := by
    intro i s hilt h10 h11 ⟨hregs, harrs, hz⟩
    refine ⟨by simpa [initBody] using h10,
      by simpa [initBody] using h11, ⟨?_, ?_, ?_⟩,
      by simp [initBody]⟩
    · intro r hr
      simp [initBody, show r ≠ 10 by omega, hregs r hr]
    · intro a ha
      ext k; simp [initBody, ha, harrs a ha]
    · intro j hj
      simp only [initBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
        RAMExpr.eval_add]
      rw [RAMState.setReg_arrs, h10]
      by_cases hji : j.val = i
      · rw [hji, RAMState.setArr_arrs_same, harrs arrX (by decide), harrs arrY (by decide),
          ← hji, hx j, hy j]
      · rw [RAMState.setArr_arrs_ne_idx _ _ hji]
        exact hz j (by omega)
  have h1 := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) initBody s₀ Inv1 7 hinit1 hstep1
  set s₁ := (initLoop.execPure s₀).1
  set c₁ := (initLoop.execPure s₀).2
  have h1_inv : Inv1 t s₁ := by simpa [ht] using h1.2.2.1
  have h1_c : c₁ ≤ 1 + 6 + t * (7 + 7) := by simpa [ht] using h1.2.2.2
  -- Part 2: descending loop over rem = t down to 0.
  let innerBody : RAMStmt :=
    .store arrZ (.reg 13)
      (.add (.load arrZ (.reg 13))
        (.mul (.reg 12) (.load arrL (.add (.mul (.reg 10) (.reg regT)) (.reg 13)))))
  let innerCarry := forUpProg 13 14 (.reg 10) innerBody
  let outerBody := ramSeq
    [ .assign 12 (.div (.load arrZ (.reg 10)) (.load arrK (.reg 10))),
      .store arrZ (.reg 10) (.mod (.load arrZ (.reg 10)) (.load arrK (.reg 10))),
      innerCarry ]
  let Inv2 (rem : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 15 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrZ → s.arrs a = s₀.arrs a) ∧
    (∀ j : Fin t, rem ≤ j.val → s.arrs arrZ j.val < K j) ∧
    reduce K L hK (fun j : Fin t => (s.arrs arrZ j.val : ℤ)) = x * y
  have hinit2 :
      Inv2 (RAMExpr.eval s₁ (.reg regT)) (s₁.setReg 11 (RAMExpr.eval s₁ (.reg regT))) := by
    have hs₁_t : s₁.regs regT = t := by rw [h1_inv.1 regT (Or.inl (by decide)), ht]
    refine ⟨fun r hr => by simp [show r ≠ 11 by omega, h1_inv.1 r (by omega)],
      fun a ha => by simpa using h1_inv.2.1 a ha,
      fun j hj => by rw [RAMExpr.eval_reg, hs₁_t] at hj; omega, ?_⟩
    have hvec :
        (fun j : Fin t => (((s₁.setReg 11 (RAMExpr.eval s₁ (.reg regT))).arrs arrZ j.val) : ℤ)) =
        x.toIntVec + y.toIntVec := by
      ext j
      simp only [RAMState.setReg_arrs, Pi.add_apply, monomialGroup_toIntVec_apply]
      rw [h1_inv.2.2 j j.isLt]; push_cast; rfl
    rw [hvec, ← reduce_add, reduce_toIntVec, reduce_toIntVec]
  have hs₁_t : RAMExpr.eval s₁ (.reg regT) = t := by
    simp [h1_inv.1 regT (Or.inl (by decide)), ht]
  have hstep2 : ∀ (rem : ℕ) (s : RAMState),
      rem < RAMExpr.eval s₁ (.reg regT) → s.regs 11 = rem → s.regs 10 = rem → Inv2 (rem + 1) s →
      (outerBody.execPure s).1.regs 11 = rem ∧
      Inv2 rem (outerBody.execPure s).1 ∧
      (outerBody.execPure s).2 ≤ 20 + 21 * t := by
    intro rem s hrem_lt h11 h10 ⟨hregs, harrs, hlt_hi, hred⟩
    have hremt : rem < t := by rwa [hs₁_t] at hrem_lt
    let idx : Fin t := ⟨rem, hremt⟩
    set oldZ := s.arrs arrZ rem
    set q := oldZ / K idx
    have hs_t : s.regs regT = t := by rw [hregs regT (Or.inl (by decide)), ht]
    have hs_K : s.arrs arrK rem = K idx := by rw [harrs arrK (by decide)]; exact hKa idx
    -- Step 2a: assign 12 := q, store arrZ[rem] := oldZ % K idx.
    set sA := (s.setReg 12 q).setArr arrZ rem (oldZ % K idx)
    -- Step 2b: innerCarry updates arrZ[j] := arrZ[j] + q * L idx j for j < rem.
    let InvIn (m : ℕ) (st : RAMState) : Prop :=
      st.regs 10 = rem ∧ st.regs 11 = rem ∧ st.regs 12 = q ∧
      (∀ r, (r < 10 ∨ 15 ≤ r) → st.regs r = s₀.regs r) ∧
      (∀ a, a ≠ arrZ → st.arrs a = s₀.arrs a) ∧
      (∀ j : Fin t, j.val < m → st.arrs arrZ j.val = s.arrs arrZ j.val + q * L idx j) ∧
      (∀ j : Fin t, m ≤ j.val → j.val < rem → st.arrs arrZ j.val = s.arrs arrZ j.val) ∧
      st.arrs arrZ rem = oldZ % K idx ∧
      (∀ j : Fin t, rem < j.val → st.arrs arrZ j.val = s.arrs arrZ j.val)
    have hIn0 : InvIn 0 ((sA.setReg 14 (RAMExpr.eval sA (.reg 10))).setReg 13 0) := by
      refine ⟨by simp [sA, h10], by simp [sA, h11], by simp [sA],
        fun r hr => by simp [sA, show r ≠ 13 by omega, show r ≠ 14 by omega,
          show r ≠ 12 by omega, hregs r hr],
        fun a ha => by ext k; simp [sA, ha, harrs a ha],
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun j _ hj => by simp [sA, show j.val ≠ rem by omega],
        by simp [sA],
        fun j hj => by simp [sA, show j.val ≠ rem by omega]⟩
    have hInStep : ∀ (j : ℕ) (st : RAMState),
        j < RAMExpr.eval sA (.reg 10) → st.regs 13 = j → st.regs 14 = RAMExpr.eval sA (.reg 10) →
        InvIn j st →
        (innerBody.execPure st).1.regs 13 = j ∧
        (innerBody.execPure st).1.regs 14 = RAMExpr.eval sA (.reg 10) ∧
        InvIn (j + 1) ((innerBody.execPure st).1.setReg 13 (j + 1)) ∧
        (innerBody.execPure st).2 ≤ 14 := by
      intro j st hjlt h13 h14 ⟨hi10, hi11, hi12, hiregs, hiarrs, hdone, htodo, hrem_eq, hhi⟩
      have hsA10 : RAMExpr.eval sA (.reg 10) = rem := by simp [sA, h10]
      have hjrem : j < rem := by rwa [hsA10] at hjlt
      have hjt : j < t := lt_trans hjrem hremt
      have hst_t : st.regs regT = t := by rw [hiregs regT (Or.inl (by decide)), ht]
      have hst_L : st.arrs arrL (rem * t + j) = L idx ⟨j, hjt⟩ := by
        rw [hiarrs arrL (by decide)]; exact hLa idx ⟨j, hjt⟩
      refine ⟨by simpa [innerBody] using h13,
        by simpa [innerBody] using h14, ?_,
        by simp [innerBody]⟩
      refine ⟨by simp [innerBody, hi10],
        by simp [innerBody, hi11],
        by simp [innerBody, hi12],
        fun r hr => by simp [innerBody, show r ≠ 13 by omega, hiregs r hr],
        fun a ha => by ext k; simp [innerBody, ha, hiarrs a ha],
        ?_, ?_, ?_, ?_⟩
      · intro l hl
        simp only [innerBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul]
        rw [RAMState.setReg_arrs, h13, hi10, hst_t, hi12, hst_L]
        by_cases hlj : l.val = j
        · rw [hlj, RAMState.setArr_arrs_same]
          have hl_eq : l = ⟨j, hjt⟩ := Fin.ext hlj
          rw [hl_eq, htodo ⟨j, hjt⟩ le_rfl hjrem]
        · rw [RAMState.setArr_arrs_ne_idx _ _ hlj]
          exact hdone l (by omega)
      · intro l hl1 hl2
        simp only [innerBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul]
        rw [RAMState.setReg_arrs, h13, RAMState.setArr_arrs_ne_idx _ _ (by omega)]
        exact htodo l (by omega) hl2
      · simp only [innerBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul]
        rw [RAMState.setReg_arrs, h13, RAMState.setArr_arrs_ne_idx _ _ (by omega)]
        exact hrem_eq
      · intro l hl
        simp only [innerBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul]
        rw [RAMState.setReg_arrs, h13, RAMState.setArr_arrs_ne_idx _ _ (by omega)]
        exact hhi l hl
    have hIn := forUpProg_spec (by decide : 13 ≠ 14) (.reg 10) innerBody sA InvIn 14 hIn0 hInStep
    have hsA10 : RAMExpr.eval sA (.reg 10) = rem := by simp [sA, h10]
    have hIn_inv : InvIn rem (innerCarry.execPure sA).1 := by simpa [hsA10] using hIn.2.2.1
    have hIn_c : (innerCarry.execPure sA).2 ≤ 1 + 6 + rem * (14 + 7) := by
      simpa [hsA10] using hIn.2.2.2
    -- Show outerBody.execPure s matches (innerCarry.execPure sA).
    have hstepEq : (outerBody.execPure s).1 = (innerCarry.execPure sA).1 ∧
        (outerBody.execPure s).2 = 13 + (innerCarry.execPure sA).2 := by
      rw [show outerBody = ramSeq
          [ .assign 12 (.div (.load arrZ (.reg 10)) (.load arrK (.reg 10))),
            .store arrZ (.reg 10) (.mod (.load arrZ (.reg 10)) (.load arrK (.reg 10))),
            innerCarry ] from rfl]
      simp only [ramSeq, execPure_seq, execPure_assign, execPure_store, RAMExpr.eval_reg,
        RAMExpr.eval_load, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.cost_reg,
        RAMExpr.cost_load, RAMExpr.cost_div, RAMExpr.cost_mod, h10, hs_K,
        RAMState.setReg_regs_ne _ (by decide : 10 ≠ 12), RAMState.setReg_arrs]
      have hsA_eq : (s.setReg 12 (s.arrs arrZ rem / K idx)).setArr arrZ rem
          (s.arrs arrZ rem % K idx) = sA := rfl
      rw [hsA_eq]
      exact ⟨rfl, by omega⟩
    rw [hstepEq.1, hstepEq.2]
    refine ⟨hIn_inv.2.1, ⟨hIn_inv.2.2.2.1, hIn_inv.2.2.2.2.1, ?_, ?_⟩, by nlinarith⟩
    · intro j hj
      by_cases hjr : j.val = rem
      · have hj_eq : j = idx := Fin.ext hjr
        rw [hjr, hIn_inv.2.2.2.2.2.2.2.1, hj_eq]
        exact Nat.mod_lt _ (hK idx)
      · rw [hIn_inv.2.2.2.2.2.2.2.2 j (by omega)]
        exact hlt_hi j (by omega)
    · rw [← hred, reduce_eq_iff]
      have hdiff : (fun j : Fin t => (((innerCarry.execPure sA).1.arrs arrZ j.val) : ℤ)) -
          (fun j : Fin t => (s.arrs arrZ j.val : ℤ)) = -((q : ℤ) • relationVec K L idx) := by
        ext j
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, relationVec_apply]
        by_cases hj_eq : j = idx
        · subst hj_eq
          have hidx_val : idx.val = rem := rfl
          simp only [↓reduceIte, hidx_val, hIn_inv.2.2.2.2.2.2.2.1]
          have hdm : (oldZ : ℤ) = (K idx : ℤ) * (q : ℤ) + ((oldZ % K idx : ℕ) : ℤ) := by
            have := (Nat.div_add_mod oldZ (K idx)).symm
            exact_mod_cast this
          change ((oldZ % K idx : ℕ) : ℤ) - (oldZ : ℤ) = -((q : ℤ) * (K idx : ℤ))
          linarith
        · by_cases hj_lt : j < idx
          · have hjv : j.val < rem := hj_lt
            simp only [hj_eq, hj_lt, ↓reduceIte, hIn_inv.2.2.2.2.2.1 j hjv]
            push_cast; ring
          · have hjv : rem < j.val := by
              have hne : j.val ≠ rem := fun h => hj_eq (Fin.ext h)
              have hnot : ¬ j.val < rem := hj_lt
              omega
            simp only [hj_eq, hj_lt, ↓reduceIte, hIn_inv.2.2.2.2.2.2.2.2 j hjv]
            ring
      rw [hdiff]
      refine AddSubgroup.neg_mem _ (AddSubgroup.zsmul_mem _ ?_ _)
      rw [relationSubgroup_eq_closure]
      exact AddSubgroup.subset_closure (Set.mem_range.mpr ⟨idx, rfl⟩)
  have hset2 : ∀ (rem : ℕ) (s : RAMState),
      rem < RAMExpr.eval s₁ (.reg regT) → Inv2 (rem + 1) s →
      Inv2 (rem + 1) ((s.setReg 11 rem).setReg 10 rem) := by
    intro rem s _ ⟨hregs, harrs, hlt_hi, hred⟩
    exact ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega, hregs r hr],
      fun a ha => by simpa using harrs a ha,
      fun j hj => by simpa only [RAMState.setReg_arrs] using hlt_hi j hj,
      by simpa only [RAMState.setReg_arrs] using hred⟩
  have h2 := forDownProg_spec (by decide : 10 ≠ 11) (.reg regT) outerBody s₁ Inv2
    (20 + 21 * t) hinit2 hstep2 hset2
  simp only [monomialMulProg, RAMStmt.execPure_seq]
  set sf := ((forDownProg 10 11 (.reg regT) outerBody).execPure s₁).1
  set c₂ := ((forDownProg 10 11 (.reg regT) outerBody).execPure s₁).2
  have h2_inv : Inv2 0 sf := h2.2.1
  have h2_c : c₂ ≤ 1 + 4 + t * (20 + 21 * t + 10) := by
    simpa [hs₁_t] using h2.2.2
  refine ⟨?_, h2_inv.1, h2_inv.2.1, by nlinarith⟩
  let zElem : MonomialGroup K L hK :=
    ⟨fun j => ⟨sf.arrs arrZ j.val, h2_inv.2.2.1 j (Nat.zero_le _)⟩⟩
  have htoInt : zElem.toIntVec = fun j => (sf.arrs arrZ j.val : ℤ) := by
    ext j; simp [monomialGroup_toIntVec_apply, zElem]
  have hz_eq : zElem = x * y := by
    rw [← reduce_toIntVec K L hK zElem, htoInt]
    exact h2_inv.2.2.2
  intro i
  rw [← hz_eq]

/-- Pure `RAMStmt` inverting `x` (in `arrX`) in `MonomialGroup K L hK`, writing `x⁻¹` into `arrZ`.
Uses scratch array `arrW` and scratch registers `10..15`, preserving all other arrays and registers
outside `10..15`. Runs in `O((t + 1)²)` RAM steps (`Lemma \ref{GamisAb}(2)`, `main.tex:187-192`). -/
def monomialInvProg : RAMStmt :=
  -- Step 1: w[i] := x[i], z[i] := 0 for i = 0 .. t - 1 (regs 10, 11)
  let initLoop := forUpProg 10 11 (.reg regT)
    (.seq (.store arrW (.reg 10) (.load arrX (.reg 10)))
          (.store arrZ (.reg 10) (.const 0)))
  -- Step 2: for i = t - 1 down to 0 (regs 10, 11):
  --   r := w[i] % K[i] (reg 15)
  --   z[i] := (K[i] - r) % K[i]
  --   q := (w[i] + z[i]) / K[i] (reg 12)
  --   for j = 0 .. i - 1 (regs 13, 14): w[j] := w[j] + q * L[i * t + j]
  let innerCarry := forUpProg 13 14 (.reg 10)
    (.store arrW (.reg 13)
      (.add (.load arrW (.reg 13))
        (.mul (.reg 12) (.load arrL (.add (.mul (.reg 10) (.reg regT)) (.reg 13))))))
  let outerBody := ramSeq
    [ .assign 15 (.mod (.load arrW (.reg 10)) (.load arrK (.reg 10))),
      .store arrZ (.reg 10) (.mod (.sub (.load arrK (.reg 10)) (.reg 15)) (.load arrK (.reg 10))),
      .assign 12 (.div (.add (.load arrW (.reg 10)) (.load arrZ (.reg 10))) (.load arrK (.reg 10))),
      innerCarry ]
  .seq initLoop (forDownProg 10 11 (.reg regT) outerBody)

/-- `monomialInvProg` is a pure (deterministic, oracle-free) `RAMStmt`. -/
theorem monomialInvProg_isPure : monomialInvProg.IsPure := by
  unfold monomialInvProg
  refine ⟨forUpProg_isPure ⟨trivial, trivial⟩, forDownProg_isPure (ramSeq_isPure ?_)⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · exact forUpProg_isPure trivial

/-- **Specification of `monomialInvProg` (`Lemma \ref{GamisAb}(2)`, `main.tex:187-192`)**:
computes `x⁻¹` into `arrZ`, preserves all registers outside `10..15` and all arrays outside
`{arrZ, arrW}`, and runs in at most `35 * (t + 1)²` RAM steps. -/
theorem monomialInvProg_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (x : MonomialGroup K L hK) (s₀ : RAMState)
    (hKL : RAMHasKL K L s₀) (hx : RAMHasElem arrX x s₀) :
    RAMHasElem arrZ x⁻¹ (monomialInvProg.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 16 ≤ r) → (monomialInvProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrZ → a ≠ arrW → (monomialInvProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (monomialInvProg.execPure s₀).2 ≤ 35 * (t + 1) ^ 2 := by
  obtain ⟨ht, hKa, hLa⟩ := hKL
  let initBody : RAMStmt :=
    .seq (.store arrW (.reg 10) (.load arrX (.reg 10)))
         (.store arrZ (.reg 10) (.const 0))
  let initLoop := forUpProg 10 11 (.reg regT) initBody
  let Inv1 (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrZ → a ≠ arrW → s.arrs a = s₀.arrs a) ∧
    (∀ i : Fin t, i.val < m → s.arrs arrW i.val = (x.exp i).val)
  have hinit1 : Inv1 0 ((s₀.setReg 11 (RAMExpr.eval s₀ (.reg regT))).setReg 10 0) :=
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ _ => by simp, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hstep1 : ∀ (i : ℕ) (s : RAMState),
      i < RAMExpr.eval s₀ (.reg regT) → s.regs 10 = i → s.regs 11 = RAMExpr.eval s₀ (.reg regT) →
      Inv1 i s →
      (initBody.execPure s).1.regs 10 = i ∧
      (initBody.execPure s).1.regs 11 = RAMExpr.eval s₀ (.reg regT) ∧
      Inv1 (i + 1) ((initBody.execPure s).1.setReg 10 (i + 1)) ∧
      (initBody.execPure s).2 ≤ 10 := by
    intro i s hilt h10 h11 ⟨hregs, harrs, hw⟩
    refine ⟨by simpa [initBody] using h10,
      by simpa [initBody] using h11, ⟨?_, ?_, ?_⟩,
      by simp [initBody]⟩
    · intro r hr
      simp [initBody, show r ≠ 10 by omega, hregs r hr]
    · intro a haZ haW
      ext k; simp [initBody, haZ, haW, harrs a haZ haW]
    · intro j hj
      simp only [initBody, RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_load]
      rw [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ (by decide : arrW ≠ arrZ), h10]
      by_cases hji : j.val = i
      · rw [hji, RAMState.setArr_arrs_same, harrs arrX (by decide) (by decide), ← hji, hx j]
      · rw [RAMState.setArr_arrs_ne_idx _ _ hji]
        exact hw j (by omega)
  have h1 := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) initBody s₀ Inv1 10 hinit1 hstep1
  set s₁ := (initLoop.execPure s₀).1
  set c₁ := (initLoop.execPure s₀).2
  have h1_inv : Inv1 t s₁ := by simpa [ht] using h1.2.2.1
  have h1_c : c₁ ≤ 1 + 6 + t * (10 + 7) := by simpa [ht] using h1.2.2.2
  have hs₁_t : RAMExpr.eval s₁ (.reg regT) = t := by
    simp [h1_inv.1 regT (Or.inl (by decide)), ht]
  let innerBody : RAMStmt :=
    .store arrW (.reg 13)
      (.add (.load arrW (.reg 13))
        (.mul (.reg 12) (.load arrL (.add (.mul (.reg 10) (.reg regT)) (.reg 13)))))
  let innerCarry := forUpProg 13 14 (.reg 10) innerBody
  let outerBody := ramSeq
    [ .assign 15 (.mod (.load arrW (.reg 10)) (.load arrK (.reg 10))),
      .store arrZ (.reg 10) (.mod (.sub (.load arrK (.reg 10)) (.reg 15)) (.load arrK (.reg 10))),
      .assign 12 (.div (.add (.load arrW (.reg 10)) (.load arrZ (.reg 10))) (.load arrK (.reg 10))),
      innerCarry ]
  -- Algebraic invariant: vector A(rem) = w_{< rem} - z_{≥ rem} satisfies reduce A(rem) = x!
  let invVec (rem : ℕ) (s : RAMState) : Fin t → ℤ :=
    fun j => if j.val < rem then (s.arrs arrW j.val : ℤ) else -(s.arrs arrZ j.val : ℤ)
  let Inv2 (rem : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 16 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrZ → a ≠ arrW → s.arrs a = s₀.arrs a) ∧
    (∀ j : Fin t, rem ≤ j.val → s.arrs arrZ j.val < K j) ∧
    reduce K L hK (invVec rem s) = x
  have hinit2 :
      Inv2 (RAMExpr.eval s₁ (.reg regT)) (s₁.setReg 11 (RAMExpr.eval s₁ (.reg regT))) := by
    refine ⟨fun r hr => by simp [show r ≠ 11 by omega, h1_inv.1 r (by omega)],
      fun a haZ haW => by simpa using h1_inv.2.1 a haZ haW,
      fun j hj => by rw [hs₁_t] at hj; omega, ?_⟩
    have hvec : invVec (RAMExpr.eval s₁ (.reg regT)) (s₁.setReg 11 (RAMExpr.eval s₁ (.reg regT))) =
        x.toIntVec := by
      ext j
      simp only [invVec, hs₁_t, j.isLt, ↓reduceIte, RAMState.setReg_arrs,
        monomialGroup_toIntVec_apply]
      rw [h1_inv.2.2 j j.isLt]
    rw [hvec, reduce_toIntVec]
  have hstep2 : ∀ (rem : ℕ) (s : RAMState),
      rem < RAMExpr.eval s₁ (.reg regT) → s.regs 11 = rem → s.regs 10 = rem → Inv2 (rem + 1) s →
      (outerBody.execPure s).1.regs 11 = rem ∧
      Inv2 rem (outerBody.execPure s).1 ∧
      (outerBody.execPure s).2 ≤ 32 + 21 * t := by
    intro rem s hrem_lt h11 h10 ⟨hregs, harrs, hlt_hi, hred⟩
    have hremt : rem < t := by rwa [hs₁_t] at hrem_lt
    let idx : Fin t := ⟨rem, hremt⟩
    set oldW := s.arrs arrW rem
    set remVal := oldW % K idx
    set zVal := (K idx - remVal) % K idx
    set q := (oldW + zVal) / K idx
    have hz_lt : zVal < K idx := Nat.mod_lt _ (hK idx)
    have hdiv_exact : K idx ∣ oldW + zVal := by
      have hdm : K idx * (oldW / K idx) + remVal = oldW := Nat.div_add_mod oldW (K idx)
      by_cases hr0 : remVal = 0
      · have hz0 : zVal = 0 := by simp [zVal, hr0]
        exact ⟨oldW / K idx, by omega⟩
      · have hrem_lt : remVal < K idx := Nat.mod_lt oldW (hK idx)
        have hltK : K idx - remVal < K idx := by omega
        have hz_eq : zVal = K idx - remVal := Nat.mod_eq_of_lt hltK
        refine ⟨oldW / K idx + 1, ?_⟩
        rw [hz_eq, mul_add, mul_one]; omega
    have hq_mul : q * K idx = oldW + zVal := by
      rw [mul_comm]; exact Nat.mul_div_cancel' hdiv_exact
    have hs_K : s.arrs arrK rem = K idx := by
      rw [harrs arrK (by decide) (by decide)]; exact hKa idx
    set sA := ((s.setReg 15 remVal).setArr arrZ rem zVal).setReg 12 q
    let InvIn (m : ℕ) (st : RAMState) : Prop :=
      st.regs 10 = rem ∧ st.regs 11 = rem ∧ st.regs 12 = q ∧
      (∀ r, (r < 10 ∨ 16 ≤ r) → st.regs r = s₀.regs r) ∧
      (∀ a, a ≠ arrZ → a ≠ arrW → st.arrs a = s₀.arrs a) ∧
      (∀ j : Fin t, j.val < m → st.arrs arrW j.val = s.arrs arrW j.val + q * L idx j) ∧
      (∀ j : Fin t, m ≤ j.val → j.val < rem → st.arrs arrW j.val = s.arrs arrW j.val) ∧
      st.arrs arrZ rem = zVal ∧
      (∀ j : Fin t, rem < j.val → st.arrs arrZ j.val = s.arrs arrZ j.val)
    have hIn0 : InvIn 0 ((sA.setReg 14 (RAMExpr.eval sA (.reg 10))).setReg 13 0) := by
      refine ⟨by simp [sA, h10], by simp [sA, h11], by simp [sA],
        fun r hr => by simp [sA, show r ≠ 13 by omega, show r ≠ 14 by omega,
          show r ≠ 12 by omega, show r ≠ 15 by omega, hregs r hr],
        fun a haZ haW => by ext k; simp [sA, haZ, harrs a haZ haW],
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun j _ _ => by simp [sA],
        by simp [sA],
        fun j hj => by simp [sA, show j.val ≠ rem by omega]⟩
    have hInStep : ∀ (j : ℕ) (st : RAMState),
        j < RAMExpr.eval sA (.reg 10) → st.regs 13 = j → st.regs 14 = RAMExpr.eval sA (.reg 10) →
        InvIn j st →
        (innerBody.execPure st).1.regs 13 = j ∧
        (innerBody.execPure st).1.regs 14 = RAMExpr.eval sA (.reg 10) ∧
        InvIn (j + 1) ((innerBody.execPure st).1.setReg 13 (j + 1)) ∧
        (innerBody.execPure st).2 ≤ 14 := by
      intro j st hjlt h13 h14 ⟨hi10, hi11, hi12, hiregs, hiarrs, hdone, htodo, hzrem, hzhi⟩
      have hsA10 : RAMExpr.eval sA (.reg 10) = rem := by simp [sA, h10]
      have hjrem : j < rem := by rwa [hsA10] at hjlt
      have hjt : j < t := lt_trans hjrem hremt
      have hst_t : st.regs regT = t := by rw [hiregs regT (Or.inl (by decide)), ht]
      have hst_L : st.arrs arrL (rem * t + j) = L idx ⟨j, hjt⟩ := by
        rw [hiarrs arrL (by decide) (by decide)]; exact hLa idx ⟨j, hjt⟩
      refine ⟨by simpa [innerBody] using h13,
        by simpa [innerBody] using h14, ?_,
        by simp [innerBody]⟩
      refine ⟨by simp [innerBody, hi10],
        by simp [innerBody, hi11],
        by simp [innerBody, hi12],
        fun r hr => by simp [innerBody, show r ≠ 13 by omega, hiregs r hr],
        fun a haZ haW => by ext k; simp [innerBody, haW, hiarrs a haZ haW],
        ?_, ?_, ?_, ?_⟩
      · intro l hl
        simp only [innerBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul]
        rw [RAMState.setReg_arrs, h13, hi10, hst_t, hi12, hst_L]
        by_cases hlj : l.val = j
        · rw [hlj, RAMState.setArr_arrs_same]
          have hl_eq : l = ⟨j, hjt⟩ := Fin.ext hlj
          rw [hl_eq, htodo ⟨j, hjt⟩ le_rfl hjrem]
        · rw [RAMState.setArr_arrs_ne_idx _ _ hlj]
          exact hdone l (by omega)
      · intro l hl1 hl2
        simp only [innerBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul]
        rw [RAMState.setReg_arrs, h13, RAMState.setArr_arrs_ne_idx _ _ (by omega)]
        exact htodo l (by omega) hl2
      · simp only [innerBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul]
        rw [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ (by decide : arrZ ≠ arrW)]
        exact hzrem
      · intro l hl
        simp only [innerBody, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul]
        rw [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ (by decide : arrZ ≠ arrW)]
        exact hzhi l hl
    have hIn := forUpProg_spec (by decide : 13 ≠ 14) (.reg 10) innerBody sA InvIn 14 hIn0 hInStep
    have hsA10 : RAMExpr.eval sA (.reg 10) = rem := by simp [sA, h10]
    have hIn_inv : InvIn rem (innerCarry.execPure sA).1 := by simpa [hsA10] using hIn.2.2.1
    have hIn_c : (innerCarry.execPure sA).2 ≤ 1 + 6 + rem * (14 + 7) := by
      simpa [hsA10] using hIn.2.2.2
    have hstepEq : (outerBody.execPure s).1 = (innerCarry.execPure sA).1 ∧
        (outerBody.execPure s).2 = 24 + (innerCarry.execPure sA).2 := by
      rw [show outerBody = ramSeq
          [ .assign 15 (.mod (.load arrW (.reg 10)) (.load arrK (.reg 10))),
            .store arrZ (.reg 10)
              (.mod (.sub (.load arrK (.reg 10)) (.reg 15)) (.load arrK (.reg 10))),
            .assign 12
              (.div (.add (.load arrW (.reg 10)) (.load arrZ (.reg 10))) (.load arrK (.reg 10))),
            innerCarry ] from rfl]
      simp only [ramSeq, execPure_seq, execPure_assign, execPure_store, RAMExpr.eval_reg,
        RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_sub, RAMExpr.eval_div,
        RAMExpr.eval_mod, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
        RAMExpr.cost_sub, RAMExpr.cost_div, RAMExpr.cost_mod, h10, hs_K,
        RAMState.setReg_regs_ne _ (by decide : 10 ≠ 15), RAMState.setReg_arrs,
        RAMState.setReg_regs_same, RAMState.setArr_regs,
        RAMState.setArr_arrs_ne_arr _ (by decide : arrW ≠ arrZ), RAMState.setArr_arrs_same,
        RAMState.setArr_arrs_ne_arr _ (by decide : arrK ≠ arrZ)]
      have hsA_eq : ((s.setReg 15 (s.arrs arrW rem % K idx)).setArr arrZ rem
          ((K idx - s.arrs arrW rem % K idx) % K idx)).setReg 12
          ((s.arrs arrW rem + (K idx - s.arrs arrW rem % K idx) % K idx) / K idx) = sA := rfl
      rw [hsA_eq]
      exact ⟨rfl, by omega⟩
    rw [hstepEq.1, hstepEq.2]
    refine ⟨hIn_inv.2.1, ⟨hIn_inv.2.2.2.1, hIn_inv.2.2.2.2.1, ?_, ?_⟩, by nlinarith⟩
    · intro j hj
      by_cases hjr : j.val = rem
      · have hj_eq : j = idx := Fin.ext hjr
        rw [hjr, hIn_inv.2.2.2.2.2.2.2.1, hj_eq]; exact hz_lt
      · rw [hIn_inv.2.2.2.2.2.2.2.2 j (by omega)]; exact hlt_hi j (by omega)
    · rw [← hred, reduce_eq_iff]
      have hdiff : invVec rem (innerCarry.execPure sA).1 - invVec (rem + 1) s =
          -((q : ℤ) • relationVec K L idx) := by
        ext j
        simp only [invVec, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          relationVec_apply]
        by_cases hj_eq : j = idx
        · subst hj_eq
          have hidx_val : idx.val = rem := rfl
          simp only [↓reduceIte, hidx_val, Nat.lt_irrefl, Nat.lt_succ_self,
            hIn_inv.2.2.2.2.2.2.2.1]
          have hqZ : (q : ℤ) * (K idx : ℤ) = (oldW : ℤ) + (zVal : ℤ) := by exact_mod_cast hq_mul
          change -(zVal : ℤ) - (oldW : ℤ) = -((q : ℤ) * (K idx : ℤ))
          linarith
        · by_cases hj_lt : j < idx
          · have hjv : j.val < rem := hj_lt
            have hjv' : j.val < rem + 1 := by omega
            simp only [hj_eq, hj_lt, hjv, hjv', ↓reduceIte, hIn_inv.2.2.2.2.2.1 j hjv]
            push_cast; ring
          · have hjv : rem < j.val := by
              have hne : j.val ≠ rem := fun h => hj_eq (Fin.ext h)
              have hnot : ¬ j.val < rem := hj_lt
              omega
            have h1' : ¬ j.val < rem := by omega
            have h2' : ¬ j.val < rem + 1 := by omega
            simp only [hj_eq, hj_lt, h1', h2', ↓reduceIte, hIn_inv.2.2.2.2.2.2.2.2 j hjv]
            ring
      rw [hdiff]
      refine AddSubgroup.neg_mem _ (AddSubgroup.zsmul_mem _ ?_ _)
      rw [relationSubgroup_eq_closure]
      exact AddSubgroup.subset_closure (Set.mem_range.mpr ⟨idx, rfl⟩)
  have hset2 : ∀ (rem : ℕ) (s : RAMState),
      rem < RAMExpr.eval s₁ (.reg regT) → Inv2 (rem + 1) s →
      Inv2 (rem + 1) ((s.setReg 11 rem).setReg 10 rem) := by
    intro rem s _ ⟨hregs, harrs, hlt_hi, hred⟩
    exact ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega, hregs r hr],
      fun a haZ haW => by simpa using harrs a haZ haW,
      fun j hj => by simpa only [RAMState.setReg_arrs] using hlt_hi j hj,
      by simpa only [invVec, RAMState.setReg_arrs] using hred⟩
  have h2 := forDownProg_spec (by decide : 10 ≠ 11) (.reg regT) outerBody s₁ Inv2
    (32 + 21 * t) hinit2 hstep2 hset2
  simp only [monomialInvProg, RAMStmt.execPure_seq]
  set sf := ((forDownProg 10 11 (.reg regT) outerBody).execPure s₁).1
  set c₂ := ((forDownProg 10 11 (.reg regT) outerBody).execPure s₁).2
  have h2_inv : Inv2 0 sf := h2.2.1
  have h2_c : c₂ ≤ 1 + 4 + t * (32 + 21 * t + 10) := by
    simpa [hs₁_t] using h2.2.2
  refine ⟨?_, h2_inv.1, h2_inv.2.1, by nlinarith⟩
  let zElem : MonomialGroup K L hK :=
    ⟨fun j => ⟨sf.arrs arrZ j.val, h2_inv.2.2.1 j (Nat.zero_le _)⟩⟩
  have hneg : invVec 0 sf = -zElem.toIntVec := by
    ext j; simp [invVec, zElem, monomialGroup_toIntVec_apply]
  have hz_eq : zElem = x⁻¹ := by
    have hrx : reduce K L hK (-zElem.toIntVec) = x := by rw [← hneg]; exact h2_inv.2.2.2
    rw [reduce_neg, reduce_toIntVec] at hrx
    rw [← hrx, inv_inv]
  intro i
  rw [← hz_eq]

/-! ### Binary Exponentiation in `MonomialGroup` (`monomialPowProg`) -/

private def monomialPowCopy (src dst : ℕ) : RAMStmt :=
  forUpProg 10 11 (.reg regT) (.store dst (.reg 10) (.load src (.reg 10)))

private def monomialPowIf : RAMStmt :=
  .ite (.mod (.reg 18) (.const 2))
    (ramSeq [monomialPowCopy arrW arrY, monomialMulProg, monomialPowCopy arrZ arrW])
    .skip

private def monomialPowBitStep : RAMStmt :=
  ramSeq
    [ monomialPowIf,
      monomialPowCopy arrX arrY,
      monomialMulProg,
      monomialPowCopy arrZ arrX,
      .assign 18 (.div (.reg 18) (.const 2)) ]

/-- Pure `RAMStmt` computing `x ^ e` in `MonomialGroup K L hK` by binary exponentiation.
Input: base `x` in `arrX`, exponent `e` in `regExp`, bit count `B` in `regBits` (`e < 2 ^ B`).
Output: `x ^ e` in `arrW`. Uses only arrays `{arrX, arrY, arrZ, arrW}` and registers `10..18`. -/
def monomialPowProg : RAMStmt :=
  let initAcc := forUpProg 10 11 (.reg regT) (.store arrW (.reg 10) (.const 0))
  ramSeq [initAcc, .assign 18 (.reg regExp), forUpProg 16 17 (.reg regBits) monomialPowBitStep]

/-- `monomialPowProg` is pure. -/
theorem monomialPowProg_isPure : monomialPowProg.IsPure := by
  unfold monomialPowProg monomialPowBitStep monomialPowIf monomialPowCopy
  refine ramSeq_isPure ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact forUpProg_isPure trivial
  · trivial
  · refine forUpProg_isPure (ramSeq_isPure ?_)
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · refine ⟨ramSeq_isPure ?_, trivial⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact forUpProg_isPure trivial
      · exact monomialMulProg_isPure
      · exact forUpProg_isPure trivial
    · exact forUpProg_isPure trivial
    · exact monomialMulProg_isPure
    · exact forUpProg_isPure trivial
    · trivial

private theorem copyArr_spec {t : ℕ} (src dst : ℕ) (hne : src ≠ dst) (s₀ : RAMState)
    (ht : s₀.regs regT = t) :
    (∀ i : Fin t, ((monomialPowCopy src dst).execPure s₀).1.arrs dst i.val = s₀.arrs src i.val) ∧
    (∀ r, (r < 10 ∨ 12 ≤ r) → ((monomialPowCopy src dst).execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ dst → ((monomialPowCopy src dst).execPure s₀).1.arrs a = s₀.arrs a) ∧
    ((monomialPowCopy src dst).execPure s₀).2 ≤ 12 * t + 7 := by
  unfold monomialPowCopy
  let body : RAMStmt := .store dst (.reg 10) (.load src (.reg 10))
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ dst → s.arrs a = s₀.arrs a) ∧
    (∀ i : Fin t, i.val < m → s.arrs dst i.val = s₀.arrs src i.val)
  have h1 := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) body s₀ Inv 5
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ => by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun i s hilt h10 h11 ⟨hregs, harrs, hcp⟩ => by
      refine ⟨by simpa [body] using h10,
        by simpa [body] using h11, ⟨?_, ?_, ?_⟩,
        by simp [body]⟩
      · intro r hr; simp [body, show r ≠ 10 by omega, hregs r hr]
      · intro a ha; ext k; simp [body, ha, harrs a ha]
      · intro j hj
        simp only [body, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load]
        rw [RAMState.setReg_arrs, h10]
        by_cases hji : j.val = i
        · rw [hji, RAMState.setArr_arrs_same, harrs src hne]
        · rw [RAMState.setArr_arrs_ne_idx _ _ hji]; exact hcp j (by omega))
  have hinv : Inv t (forUpProg 10 11 (.reg regT) body |>.execPure s₀).1 := by
    simpa [ht] using h1.2.2.1
  have hc : (forUpProg 10 11 (.reg regT) body |>.execPure s₀).2 ≤ 1 + 6 + t * (5 + 7) := by
    simpa [ht] using h1.2.2.2
  exact ⟨fun i => hinv.2.2 i i.isLt, hinv.1, hinv.2.1,
    by change (forUpProg 10 11 (.reg regT) body |>.execPure s₀).2 ≤ _; omega⟩

private theorem monomialPowIf_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) (acc base : MonomialGroup K L hK) (eCur k B : ℕ)
    (s s₀ : RAMState) (hKL : RAMHasKL K L s)
    (hacc : RAMHasElem arrW acc s) (hbase : RAMHasElem arrX base s)
    (h16 : s.regs 16 = k) (h17 : s.regs 17 = B) (h18 : s.regs 18 = eCur)
    (hregs : ∀ r, (r < 10 ∨ 19 ≤ r) → s.regs r = s₀.regs r)
    (harrs : ∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → s.arrs a = s₀.arrs a) :
    let acc' := if eCur % 2 ≠ 0 then acc * base else acc
    RAMHasElem arrW acc' (monomialPowIf.execPure s).1 ∧
    RAMHasElem arrX base (monomialPowIf.execPure s).1 ∧
    (monomialPowIf.execPure s).1.regs 16 = k ∧
    (monomialPowIf.execPure s).1.regs 17 = B ∧
    (monomialPowIf.execPure s).1.regs 18 = eCur ∧
    (∀ r, (r < 10 ∨ 19 ≤ r) → (monomialPowIf.execPure s).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW →
      (monomialPowIf.execPure s).1.arrs a = s₀.arrs a) ∧
    (monomialPowIf.execPure s).2 ≤ 25 * (t + 1) ^ 2 + 24 * t + 20 := by
  dsimp only
  rw [monomialPowIf, execPure_ite]
  simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_mod, RAMExpr.cost_const,
    RAMExpr.cost_reg, RAMExpr.cost_mod, h18]
  split_ifs with hodd
  · simp only [ramSeq, execPure_seq]
    have hcp1 := copyArr_spec arrW arrY (by decide) s hKL.1
    set u1 := ((monomialPowCopy arrW arrY).execPure s).1
    have hu1_KL : RAMHasKL K L u1 :=
      ⟨by rw [hcp1.2.1 regT (Or.inl (by decide)), hKL.1],
       fun i => by rw [hcp1.2.2.1 arrK (by decide)]; exact hKL.2.1 i,
       fun i j => by rw [hcp1.2.2.1 arrL (by decide)]; exact hKL.2.2 i j⟩
    have hu1_X : RAMHasElem arrX base u1 := fun i => by
      rw [hcp1.2.2.1 arrX (by decide)]; exact hbase i
    have hu1_Y : RAMHasElem arrY acc u1 := fun i => by rw [hcp1.1 i, hacc i]
    have hmul1 := monomialMulProg_spec K L hK base acc u1 hu1_KL hu1_X hu1_Y
    set u2 := (monomialMulProg.execPure u1).1
    have hu2_t : u2.regs regT = t := by rw [hmul1.2.1 regT (Or.inl (by decide)), hu1_KL.1]
    have hcp2 := copyArr_spec arrZ arrW (by decide) u2 hu2_t
    refine ⟨fun i => by rw [hcp2.1 i, hmul1.1 i, mul_comm],
      fun i => by
        rw [hcp2.2.2.1 arrX (by decide), hmul1.2.2.1 arrX (by decide),
          hcp1.2.2.1 arrX (by decide)]; exact hbase i,
      by rw [hcp2.2.1 16 (Or.inr (by decide)), hmul1.2.1 16 (Or.inr (by decide)),
        hcp1.2.1 16 (Or.inr (by decide)), h16],
      by rw [hcp2.2.1 17 (Or.inr (by decide)), hmul1.2.1 17 (Or.inr (by decide)),
        hcp1.2.1 17 (Or.inr (by decide)), h17],
      by rw [hcp2.2.1 18 (Or.inr (by decide)), hmul1.2.1 18 (Or.inr (by decide)),
        hcp1.2.1 18 (Or.inr (by decide)), h18],
      fun r hr => by
        rw [hcp2.2.1 r (by omega), hmul1.2.1 r (by omega), hcp1.2.1 r (by omega), hregs r hr],
      fun a haX haY haZ haW => by
        rw [hcp2.2.2.1 a haW, hmul1.2.2.1 a haZ, hcp1.2.2.1 a haY,
          harrs a haX haY haZ haW],
      by have := hcp1.2.2.2; have := hmul1.2.2.2; have := hcp2.2.2.2; omega⟩
  · simp only [execPure_skip]
    exact ⟨hacc, hbase, h16, h17, h18, hregs, harrs, by omega⟩

private theorem monomialPowBitStep_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) (x acc : MonomialGroup K L hK) (e k B : ℕ)
    (s s₀ : RAMState) (hKL₀ : RAMHasKL K L s₀)
    (hacc : RAMHasElem arrW acc s) (hbase : RAMHasElem arrX (x ^ (2 ^ k)) s)
    (h16 : s.regs 16 = k) (h17 : s.regs 17 = B) (h18 : s.regs 18 = e / 2 ^ k)
    (hprod : acc * (x ^ (2 ^ k)) ^ (e / 2 ^ k) = x ^ e)
    (hregs : ∀ r, (r < 10 ∨ 19 ≤ r) → s.regs r = s₀.regs r)
    (harrs : ∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → s.arrs a = s₀.arrs a) :
    (monomialPowBitStep.execPure s).1.regs 16 = k ∧
    (monomialPowBitStep.execPure s).1.regs 17 = B ∧
    (∃ acc' : MonomialGroup K L hK,
      RAMHasElem arrW acc' ((monomialPowBitStep.execPure s).1.setReg 16 (k + 1)) ∧
      RAMHasElem arrX (x ^ (2 ^ (k + 1))) ((monomialPowBitStep.execPure s).1.setReg 16 (k + 1)) ∧
      ((monomialPowBitStep.execPure s).1.setReg 16 (k + 1)).regs 18 = e / 2 ^ (k + 1) ∧
      acc' * (x ^ (2 ^ (k + 1))) ^ (e / 2 ^ (k + 1)) = x ^ e ∧
      (∀ r, (r < 10 ∨ 19 ≤ r) →
        ((monomialPowBitStep.execPure s).1.setReg 16 (k + 1)).regs r = s₀.regs r) ∧
      (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW →
        ((monomialPowBitStep.execPure s).1.setReg 16 (k + 1)).arrs a = s₀.arrs a)) ∧
    (monomialPowBitStep.execPure s).2 ≤ 100 * (t + 1) ^ 2 := by
  obtain ⟨ht, hKa, hLa⟩ := hKL₀
  set base : MonomialGroup K L hK := x ^ (2 ^ k)
  have hs_KL : RAMHasKL K L s :=
    ⟨by rw [hregs regT (Or.inl (by decide)), ht],
     fun i => by rw [harrs arrK (by decide) (by decide) (by decide) (by decide)]; exact hKa i,
     fun i j => by rw [harrs arrL (by decide) (by decide) (by decide) (by decide)]; exact hLa i j⟩
  have hPhase1 := monomialPowIf_spec K L hK acc base (e / 2 ^ k) k B s s₀ hs_KL hacc hbase
    h16 h17 h18 hregs harrs
  set s1 := (monomialPowIf.execPure s).1
  have hs1_KL : RAMHasKL K L s1 :=
    ⟨by rw [hPhase1.2.2.2.2.2.1 regT (Or.inl (by decide)), ht],
     fun i => by
       rw [hPhase1.2.2.2.2.2.2.1 arrK (by decide) (by decide) (by decide) (by decide)]; exact hKa i,
     fun i j => by
       rw [hPhase1.2.2.2.2.2.2.1 arrL (by decide) (by decide) (by decide) (by decide)]
       exact hLa i j⟩
  have hcp3 := copyArr_spec arrX arrY (by decide) s1 hs1_KL.1
  set s2 := ((monomialPowCopy arrX arrY).execPure s1).1
  have hs2_KL : RAMHasKL K L s2 :=
    ⟨by rw [hcp3.2.1 regT (Or.inl (by decide)), hs1_KL.1],
     fun i => by rw [hcp3.2.2.1 arrK (by decide)]; exact hs1_KL.2.1 i,
     fun i j => by rw [hcp3.2.2.1 arrL (by decide)]; exact hs1_KL.2.2 i j⟩
  have hs2_X : RAMHasElem arrX base s2 := fun i => by
    rw [hcp3.2.2.1 arrX (by decide)]; exact hPhase1.2.1 i
  have hs2_Y : RAMHasElem arrY base s2 := fun i => by rw [hcp3.1 i]; exact hPhase1.2.1 i
  have hmul2 := monomialMulProg_spec K L hK base base s2 hs2_KL hs2_X hs2_Y
  set s3 := (monomialMulProg.execPure s2).1
  have hs3_t : s3.regs regT = t := by rw [hmul2.2.1 regT (Or.inl (by decide)), hs2_KL.1]
  have hcp4 := copyArr_spec arrZ arrX (by decide) s3 hs3_t
  set s4 := ((monomialPowCopy arrZ arrX).execPure s3).1
  have hs4_18 : s4.regs 18 = e / 2 ^ k := by
    rw [hcp4.2.1 18 (Or.inr (by decide)), hmul2.2.1 18 (Or.inr (by decide)),
      hcp3.2.1 18 (Or.inr (by decide)), hPhase1.2.2.2.2.1]
  have hsq : base * base = x ^ (2 ^ (k + 1)) := by
    dsimp only [base]; rw [← sq, ← pow_mul, pow_succ]
  let acc' : MonomialGroup K L hK := if (e / 2 ^ k) % 2 ≠ 0 then acc * base else acc
  have hprod' : acc' * (x ^ (2 ^ (k + 1))) ^ (e / 2 ^ (k + 1)) = x ^ e := by
    have hdiv2 : e / 2 ^ (k + 1) = (e / 2 ^ k) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv2, ← hsq, ← sq, ← pow_mul]
    have hdm : 2 * ((e / 2 ^ k) / 2) + (e / 2 ^ k) % 2 = e / 2 ^ k :=
      Nat.div_add_mod (e / 2 ^ k) 2
    dsimp only [acc']
    split_ifs with hodd
    · have hmod1 : (e / 2 ^ k) % 2 = 1 := by omega
      rw [mul_assoc, ← pow_succ', show 2 * ((e / 2 ^ k) / 2) + 1 = e / 2 ^ k by omega, hprod]
    · have hmod0 : (e / 2 ^ k) % 2 = 0 := by omega
      rw [show 2 * ((e / 2 ^ k) / 2) = e / 2 ^ k by omega, hprod]
  rw [monomialPowBitStep]
  simp only [ramSeq, execPure_seq, execPure_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
    RAMExpr.eval_div, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_div]
  refine ⟨by rw [RAMState.setReg_regs_ne _ (by decide : 16 ≠ 18),
      hcp4.2.1 16 (Or.inr (by decide)), hmul2.2.1 16 (Or.inr (by decide)),
      hcp3.2.1 16 (Or.inr (by decide)), hPhase1.2.2.1],
    by rw [RAMState.setReg_regs_ne _ (by decide : 17 ≠ 18),
      hcp4.2.1 17 (Or.inr (by decide)), hmul2.2.1 17 (Or.inr (by decide)),
      hcp3.2.1 17 (Or.inr (by decide)), hPhase1.2.2.2.1],
    ⟨acc',
      fun i => by
        rw [RAMState.setReg_arrs, RAMState.setReg_arrs, hcp4.2.2.1 arrW (by decide),
          hmul2.2.2.1 arrW (by decide), hcp3.2.2.1 arrW (by decide)]
        exact hPhase1.1 i,
      fun i => by
        rw [RAMState.setReg_arrs, RAMState.setReg_arrs, hcp4.1 i, hmul2.1 i, hsq],
      by rw [RAMState.setReg_regs_ne _ (by decide : 18 ≠ 16), RAMState.setReg_regs_same,
          hs4_18, pow_succ, Nat.div_div_eq_div_mul],
      hprod',
      fun r hr => by
        rw [RAMState.setReg_regs_ne _ (by omega : r ≠ 16),
          RAMState.setReg_regs_ne _ (by omega : r ≠ 18),
          hcp4.2.1 r (by omega), hmul2.2.1 r (by omega), hcp3.2.1 r (by omega),
          hPhase1.2.2.2.2.2.1 r hr],
      fun a haX haY haZ haW => by
        rw [RAMState.setReg_arrs, RAMState.setReg_arrs, hcp4.2.2.1 a haX, hmul2.2.2.1 a haZ,
          hcp3.2.2.1 a haY, hPhase1.2.2.2.2.2.2.1 a haX haY haZ haW]⟩,
    ?_⟩
  have h1c := hPhase1.2.2.2.2.2.2.2
  have h2c := hcp3.2.2.2
  have h3c := hmul2.2.2.2
  have h4c := hcp4.2.2.2
  nlinarith

/-- **Specification of `monomialPowProg`**: computes `x ^ e` into `arrW` whenever `e < 2 ^ B`,
preserving all arrays outside `{arrX, arrY, arrZ, arrW}` and all registers outside `10..18`, in at
most `120 * (B + 1) * (t + 1)²` RAM steps. -/
theorem monomialPowProg_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i)
    (x : MonomialGroup K L hK) (e B : ℕ) (he : e < 2 ^ B) (s₀ : RAMState)
    (hKL : RAMHasKL K L s₀) (hx : RAMHasElem arrX x s₀)
    (hregE : s₀.regs regExp = e) (hregB : s₀.regs regBits = B) :
    RAMHasElem arrW (x ^ e) (monomialPowProg.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 19 ≤ r) → (monomialPowProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW →
      (monomialPowProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (monomialPowProg.execPure s₀).2 ≤ 120 * (B + 1) * (t + 1) ^ 2 := by
  have ht : s₀.regs regT = t := hKL.1
  have hone_exp : ∀ j : Fin t, ((1 : MonomialGroup K L hK).exp j).val = 0 := by
    intro j
    let z0 : MonomialGroup K L hK := ⟨fun m => ⟨0, hK m⟩⟩
    have hz0 : z0.toIntVec = 0 := by ext m; simp [monomialGroup_toIntVec_apply, z0]
    have h1z : (1 : MonomialGroup K L hK) = z0 := by
      rw [monomialGroup_one, ← hz0, reduce_toIntVec]
    rw [h1z]
  let initBody : RAMStmt := .store arrW (.reg 10) (.const 0)
  let initAcc := forUpProg 10 11 (.reg regT) initBody
  let Inv0 (m : ℕ) (s : RAMState) : Prop :=
    (∀ r, (r < 10 ∨ 12 ≤ r) → s.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrW → s.arrs a = s₀.arrs a) ∧
    (∀ i : Fin t, i.val < m → s.arrs arrW i.val = 0)
  have hinit0 := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) initBody s₀ Inv0 3
    ⟨fun r hr => by simp [show r ≠ 10 by omega, show r ≠ 11 by omega],
     fun _ _ => by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun i s hilt h10 h11 ⟨hregs, harrs, hz⟩ => by
      refine ⟨by simpa [initBody] using h10,
        by simpa [initBody] using h11, ⟨?_, ?_, ?_⟩,
        by simp [initBody]⟩
      · intro r hr; simp [initBody, show r ≠ 10 by omega, hregs r hr]
      · intro a ha; ext k; simp [initBody, ha, harrs a ha]
      · intro j hj
        simp only [initBody, RAMStmt.execPure_store, RAMExpr.eval_const, RAMExpr.eval_reg]
        rw [RAMState.setReg_arrs, h10]
        by_cases hji : j.val = i
        · rw [hji, RAMState.setArr_arrs_same]
        · rw [RAMState.setArr_arrs_ne_idx _ _ hji]; exact hz j (by omega))
  set sA := (initAcc.execPure s₀).1
  set cA := (initAcc.execPure s₀).2
  have hsA_inv : Inv0 t sA := by simpa [ht] using hinit0.2.2.1
  have hsA_c : cA ≤ 1 + 6 + t * (3 + 7) := by
    simpa [ht] using hinit0.2.2.2
  set sB := sA.setReg 18 e
  let InvBit (k : ℕ) (s : RAMState) : Prop :=
    ∃ acc : MonomialGroup K L hK,
      RAMHasElem arrW acc s ∧
      RAMHasElem arrX (x ^ (2 ^ k)) s ∧
      s.regs 18 = e / 2 ^ k ∧
      acc * (x ^ (2 ^ k)) ^ (e / 2 ^ k) = x ^ e ∧
      (∀ r, (r < 10 ∨ 19 ≤ r) → s.regs r = s₀.regs r) ∧
      (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → s.arrs a = s₀.arrs a)
  have hsB_bits : RAMExpr.eval sB (.reg regBits) = B := by
    simp [sB, hsA_inv.1 regBits (Or.inl (by decide)), hregB]
  have hInvBit0 : InvBit 0 ((sB.setReg 17 (RAMExpr.eval sB (.reg regBits))).setReg 16 0) := by
    refine ⟨1, fun i => by simp [sB, hsA_inv.2.2 i i.isLt, hone_exp i],
      fun i => by simp [sB, hsA_inv.2.1 arrX (by decide), hx i],
      by simp [sB], by simp,
      fun r hr => by simp [sB, show r ≠ 16 by omega, show r ≠ 17 by omega, show r ≠ 18 by omega,
        hsA_inv.1 r (by omega)],
      fun a haX haY haZ haW => by simpa [sB] using hsA_inv.2.1 a haW⟩
  have hLoop := forUpProg_spec (by decide : 16 ≠ 17) (.reg regBits) monomialPowBitStep sB InvBit
    (100 * (t + 1) ^ 2) hInvBit0 fun k s _ h16 h17 ⟨acc, hacc, hbase, heCur, hprod, hr, ha⟩ =>
      monomialPowBitStep_spec K L hK x acc e k (RAMExpr.eval sB (.reg regBits)) s s₀ hKL
        hacc hbase h16 h17 heCur hprod hr ha
  rw [monomialPowProg]
  simp only [ramSeq, execPure_seq, execPure_assign, RAMExpr.eval_reg, RAMExpr.cost_reg]
  have hsA_exp : sA.regs regExp = e := by rw [hsA_inv.1 regExp (Or.inl (by decide)), hregE]
  change RAMHasElem arrW (x ^ e) ((forUpProg 16 17 (.reg regBits) monomialPowBitStep).execPure
      (sA.setReg 18 (sA.regs regExp))).1 ∧
    (∀ r, (r < 10 ∨ 19 ≤ r) → ((forUpProg 16 17 (.reg regBits) monomialPowBitStep).execPure
      (sA.setReg 18 (sA.regs regExp))).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW →
      ((forUpProg 16 17 (.reg regBits) monomialPowBitStep).execPure
        (sA.setReg 18 (sA.regs regExp))).1.arrs a = s₀.arrs a) ∧
    cA + (2 + ((forUpProg 16 17 (.reg regBits) monomialPowBitStep).execPure
      (sA.setReg 18 (sA.regs regExp))).2) ≤ 120 * (B + 1) * (t + 1) ^ 2
  rw [hsA_exp]
  have hFinal : InvBit B ((forUpProg 16 17 (.reg regBits) monomialPowBitStep).execPure sB).1 := by
    simpa [hsB_bits] using hLoop.2.2.1
  obtain ⟨accF, haccF, _, _, hprodF, hregsF, harrsF⟩ := hFinal
  have hdiv0 : e / 2 ^ B = 0 := Nat.div_eq_of_lt he
  rw [hdiv0, pow_zero, mul_one] at hprodF
  rw [hprodF] at haccF
  have hcLoop : ((forUpProg 16 17 (.reg regBits) monomialPowBitStep).execPure (sA.setReg 18 e)).2 ≤
      1 + 6 + B * (100 * (t + 1) ^ 2 + 7) := by
    simpa [hsB_bits] using hLoop.2.2.2
  refine ⟨haccF, hregsF, harrsF, ?_⟩
  have hB7 : B * 7 ≤ 7 * B * (t + 1) ^ 2 := by
    calc B * 7 = 7 * B * 1 := by ring
      _ ≤ 7 * B * (t + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  have hBl : B * (100 * (t + 1) ^ 2 + 7) ≤ 107 * B * (t + 1) ^ 2 := by
    rw [mul_add]; linarith
  have h120 : 120 * (B + 1) * (t + 1) ^ 2 = 120 * B * (t + 1) ^ 2 + 120 * (t + 1) ^ 2 := by ring
  nlinarith

end Papers.arxiv_2606_23162
