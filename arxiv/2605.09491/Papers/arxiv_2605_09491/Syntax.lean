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

public import Cslib.Logics.LinearLogic.CLL.Basic
public import Cslib.Logics.LinearLogic.CLL.MLL

/-!
# CaMPL Syntax, Channel Polarities, Duality, and MLL Correspondence

This module defines the two-tiered syntax of CaMPL from *Categorical Message Passing Language
(CaMPL) for programmers* (`arXiv:2605.09491`, §§2–6 and Appendices A, D, E):

- Sequential types (`SeqType`, including `Int`, `Char`, lists `[A]`, `Unit`, and higher-order
  `Store`) and concurrent channel types (`ChanType`: `TopBot`, `Neg`, `Put`, `Get`, `(*)`, `(+)`,
  custom `protocol`, and custom `coprotocol`).
- Channel polarities (`Polarity`: `input` `-` vs. `output` `+`), channel duality (`ChanType.dual`
  and `ChanType.normalize`), and the polarity-action compatibility relation (`AllowsAction`)
  corresponding row-for-row to Table 1 (Appendix A, `main.tex:635–670`).
- Sequential values (`Val`), expressions (`Expr`, including `store`), processes (`Proc`, covering
  all commands from Table 1), protocol environments (`ProtoEnv`), and process definitions
  (`ProcDef`).
- A direct embedding of the multiplicative channel fragment (`TopBot`, `Neg`, `(*)`, `(+)`) and
  its typing derivations (`MLLDeriv`) into upstream `Cslib.Logic.CLL.MLL` (`MLL.Proof`).

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

open Cslib.Logic.CLL
open Cslib.Logic.InferenceSystem
open scoped Cslib.Logic.CLL.Proposition
open scoped Cslib.Logic.InferenceSystem

/-- Channel polarity (`arXiv:2605.09491` §3–§4.1, Appendix D): `input` (`-`, left of `=>`) or
`output` (`+`, right of `=>`). -/
inductive Polarity : Type
  | input
  | output
deriving DecidableEq, Repr

/-- Flip a channel polarity between input (`-`) and output (`+`). -/
@[expose]
def Polarity.dual : Polarity → Polarity
  | .input => .output
  | .output => .input

/-- Polarity duality is involutive. -/
@[simp]
theorem Polarity.dual_dual (p : Polarity) : p.dual.dual = p := by
  cases p <;> rfl

/-- No polarity equals its own dual. -/
theorem Polarity.dual_ne_self (p : Polarity) : p.dual ≠ p := by
  cases p <;> decide

/-- Whether a custom channel type is a `protocol` (handles travel `+ → -`) or a `coprotocol`
(handles travel `- → +`), per `arXiv:2605.09491` §4.3 and Appendix E (Figure 3). -/
inductive ProtoKind : Type
  | protocol
  | coprotocol
deriving DecidableEq, Repr

/-- Dualize `protocol` and `coprotocol`. -/
@[expose]
def ProtoKind.dual : ProtoKind → ProtoKind
  | .protocol => .coprotocol
  | .coprotocol => .protocol

/-- Protocol/coprotocol duality is involutive. -/
@[simp]
theorem ProtoKind.dual_dual (k : ProtoKind) : k.dual.dual = k := by
  cases k <;> rfl

mutual
  /-- Sequential data types in CaMPL, including `Int`, `Char`, lists (`[Char]` for strings),
  `Unit`, and higher-order encoded process types `Store(vars | ins => outs)` (§6). -/
  inductive SeqType : Type
    | int
    | char
    | list (elem : SeqType)
    | unit
    | store (vars : List SeqType) (ins outs : List ChanType)

  /-- Concurrent channel types in CaMPL (Table 1, Appendix A, `main.tex:635–670`):
  `TopBot`, `Neg`, `Put`, `Get`, tensor `(*)`, par `(+)`, custom `protocol`, and `coprotocol`. -/
  inductive ChanType : Type
    | topBot
    | neg (ch : ChanType)
    | put (msg : SeqType) (cont : ChanType)
    | get (msg : SeqType) (cont : ChanType)
    | tensor (left right : ChanType)
    | par (left right : ChanType)
    | protocol (name : String) (arg : SeqType)
    | coprotocol (name : String) (arg : SeqType)
end

/-- Abbreviation for CaMPL strings `[Char]` (`main.tex:367`). -/
abbrev SeqType.string : SeqType := .list .char

/-- Built-in `Console` service channel type (`main.tex:225–232`), modeled as a coprotocol. -/
abbrev ChanType.console : ChanType := .coprotocol "Console" .unit

/-- Negation-free duality on channel types (pushing `Neg` inward per Table 1, L644). -/
@[expose]
def ChanType.dual : ChanType → ChanType
  | .topBot => .topBot
  | .neg c => c
  | .put a c => .get a c.dual
  | .get a c => .put a c.dual
  | .tensor c₁ c₂ => .par c₁.dual c₂.dual
  | .par c₁ c₂ => .tensor c₁.dual c₂.dual
  | .protocol name a => .coprotocol name a
  | .coprotocol name a => .protocol name a

/-- Eliminate explicit `Neg` constructors by pushing duality inward. -/
@[expose]
def ChanType.normalize : ChanType → ChanType
  | .topBot => .topBot
  | .neg c => c.normalize.dual
  | .put a c => .put a c.normalize
  | .get a c => .get a c.normalize
  | .tensor c₁ c₂ => .tensor c₁.normalize c₂.normalize
  | .par c₁ c₂ => .par c₁.normalize c₂.normalize
  | .protocol name a => .protocol name a
  | .coprotocol name a => .coprotocol name a

/-- Predicate stating that a channel type contains no uneliminated `Neg` constructors. -/
@[expose]
def ChanType.NegFree : ChanType → Prop
  | .topBot => True
  | .neg _ => False
  | .put _ c => c.NegFree
  | .get _ c => c.NegFree
  | .tensor c₁ c₂ => c₁.NegFree ∧ c₂.NegFree
  | .par c₁ c₂ => c₁.NegFree ∧ c₂.NegFree
  | .protocol _ _ => True
  | .coprotocol _ _ => True

/-- Dualizing a negation-free channel type preserves negation-freedom. -/
theorem ChanType.negFree_dual : {c : ChanType} → c.NegFree → c.dual.NegFree
  | .topBot, _ => trivial
  | .neg _, hc => False.elim hc
  | .put _ c, hc => negFree_dual (c := c) hc
  | .get _ c, hc => negFree_dual (c := c) hc
  | .tensor c₁ c₂, hc => ⟨negFree_dual (c := c₁) hc.1, negFree_dual (c := c₂) hc.2⟩
  | .par c₁ c₂, hc => ⟨negFree_dual (c := c₁) hc.1, negFree_dual (c := c₂) hc.2⟩
  | .protocol _ _, _ => trivial
  | .coprotocol _ _, _ => trivial

/-- Normalization produces a negation-free channel type. -/
theorem ChanType.negFree_normalize : (c : ChanType) → c.normalize.NegFree
  | .topBot => trivial
  | .neg c => negFree_dual (negFree_normalize c)
  | .put _ c => negFree_normalize c
  | .get _ c => negFree_normalize c
  | .tensor c₁ c₂ => ⟨negFree_normalize c₁, negFree_normalize c₂⟩
  | .par c₁ c₂ => ⟨negFree_normalize c₁, negFree_normalize c₂⟩
  | .protocol _ _ => trivial
  | .coprotocol _ _ => trivial

/-- On negation-free channel types, `ChanType.dual` is strictly involutive. -/
theorem ChanType.dual_dual_of_negFree : {c : ChanType} → c.NegFree → c.dual.dual = c
  | .topBot, _ => rfl
  | .neg _, hc => False.elim hc
  | .put _ c, hc => by simp [ChanType.dual, dual_dual_of_negFree (c := c) hc]
  | .get _ c, hc => by simp [ChanType.dual, dual_dual_of_negFree (c := c) hc]
  | .tensor c₁ c₂, hc => by
      simp [ChanType.dual, dual_dual_of_negFree (c := c₁) hc.1,
        dual_dual_of_negFree (c := c₂) hc.2]
  | .par c₁ c₂, hc => by
      simp [ChanType.dual, dual_dual_of_negFree (c := c₁) hc.1,
        dual_dual_of_negFree (c := c₂) hc.2]
  | .protocol _ _, _ => rfl
  | .coprotocol _ _, _ => rfl

/-- Double negation `Neg(Neg(c))` normalizes to `c.normalize`. -/
@[simp]
theorem ChanType.normalize_neg_neg (c : ChanType) :
    (ChanType.neg (.neg c)).normalize = c.normalize :=
  dual_dual_of_negFree (negFree_normalize c)

/-- Process action kinds on a single channel (Table 1, Appendix A, `main.tex:635–670`). -/
inductive ActionKind : Type
  | closeOrHalt
  | negAct
  | putMsg
  | getMsg
  | forkCh
  | splitCh
  | hputHandle
  | hcaseHandle
  | raceRecv
deriving DecidableEq, Repr

/-- Polarity-action compatibility matrix corresponding to Table 1 (`main.tex:635–670`):
specifies which action kinds are legal on a channel of type `c` used with polarity `p`. -/
@[expose]
def AllowsAction : ChanType → Polarity → ActionKind → Prop
  | .topBot, _, .closeOrHalt => True
  | .neg _, _, .negAct => True
  | .put _ _, .output, .putMsg => True
  | .put _ _, .input, .getMsg => True
  | .put _ _, .input, .raceRecv => True
  | .get _ _, .input, .putMsg => True
  | .get _ _, .output, .getMsg => True
  | .get _ _, .output, .raceRecv => True
  | .tensor _ _, .output, .forkCh => True
  | .tensor _ _, .input, .splitCh => True
  | .par _ _, .output, .splitCh => True
  | .par _ _, .input, .forkCh => True
  | .protocol _ _, .output, .hputHandle => True
  | .protocol _ _, .input, .hcaseHandle => True
  | .coprotocol _ _, .input, .hputHandle => True
  | .coprotocol _ _, .output, .hcaseHandle => True
  | _, _, _ => False

/-- Two actions on opposite ends of the same channel are complementary (can synchronize). -/
@[expose]
def ComplementaryAction : ActionKind → ActionKind → Prop
  | .closeOrHalt, .closeOrHalt => True
  | .negAct, .negAct => True
  | .putMsg, .getMsg => True
  | .getMsg, .putMsg => True
  | .putMsg, .raceRecv => True
  | .raceRecv, .putMsg => True
  | .forkCh, .splitCh => True
  | .splitCh, .forkCh => True
  | .hputHandle, .hcaseHandle => True
  | .hcaseHandle, .hputHandle => True
  | _, _ => False

/-- Polarity complementarity theorem (`arXiv:2605.09491` §4.1, Appendix B):
any two legal actions on opposite polarities of the same channel type are guaranteed to be
complementary — in particular, two plugged processes can never both `get`, both `put`, or both
`race` on the same channel. -/
theorem allowsAction_complementary {c : ChanType} {p : Polarity} {a₁ a₂ : ActionKind}
    (h₁ : AllowsAction c p a₁) (h₂ : AllowsAction c p.dual a₂) :
    ComplementaryAction a₁ a₂ := by
  cases c <;> cases p <;> cases a₁ <;> cases a₂ <;> simp [AllowsAction, Polarity.dual,
    ComplementaryAction] at h₁ h₂ ⊢

/-- Opposite ends of a channel can never both legally execute `get` (`arXiv:2605.09491` §4.1,
Appendix B, `main.tex:346–349`). -/
theorem not_both_get (c : ChanType) (p : Polarity) :
    ¬ (AllowsAction c p .getMsg ∧ AllowsAction c p.dual .getMsg) := by
  rintro ⟨h₁, h₂⟩
  exact allowsAction_complementary h₁ h₂

/-- Opposite ends of a channel can never both legally `race` on that channel (`arXiv:2605.09491`
§5, `main.tex:522`, Table 1 L660). -/
theorem not_both_race (c : ChanType) (p : Polarity) :
    ¬ (AllowsAction c p .raceRecv ∧ AllowsAction c p.dual .raceRecv) := by
  rintro ⟨h₁, h₂⟩
  exact allowsAction_complementary h₁ h₂

/-!
## Multiplicative Linear Logic Correspondence (`Cslib.Logic.CLL.MLL`)

Per `arXiv:2605.09491` §1 (line 189) and §4.2.2 (line 387), the `TopBot`/`Neg`/`(*)`/`(+)`
fragment of CaMPL channel types corresponds directly to multiplicative linear logic (MLL).
We map this fragment directly into upstream `Cslib.Logic.CLL.Proposition` and
`Cslib.Logic.CLL.MLL.Proof`.
-/

/-- Predicate characterizing the multiplicative channel fragment (`TopBot`, `Neg`, `(*)`, `(+)`)
corresponding to MLL. -/
@[expose]
def ChanType.IsMultiplicative : ChanType → Prop
  | .topBot => True
  | .neg c => c.IsMultiplicative
  | .tensor c₁ c₂ => c₁.IsMultiplicative ∧ c₂.IsMultiplicative
  | .par c₁ c₂ => c₁.IsMultiplicative ∧ c₂.IsMultiplicative
  | _ => False

/-- Translate a CaMPL channel type at output polarity into a `Cslib.Logic.CLL.Proposition`.
Non-multiplicative constructors map to `1` as a default outside `IsMultiplicative`. -/
@[expose]
def ChanType.toCLLOut : ChanType → Proposition PEmpty.{1}
  | .topBot => .one
  | .neg c => c.toCLLOut⫠
  | .tensor c₁ c₂ => c₁.toCLLOut ⊗ c₂.toCLLOut
  | .par c₁ c₂ => c₁.toCLLOut ⅋ c₂.toCLLOut
  | _ => .one

/-- Translate a CaMPL channel type at polarity `p` into a `Cslib.Logic.CLL.Proposition`:
output polarity (`+`) uses `toCLLOut`, and input polarity (`-`) takes the CLL dual `⫠`. -/
@[expose]
def ChanType.toCLL : Polarity → ChanType → Proposition PEmpty.{1}
  | .output, c => c.toCLLOut
  | .input, c => c.toCLLOut⫠

/-- Flipping channel polarity corresponds exactly to CLL linear negation `⫠`. -/
theorem ChanType.toCLL_dual_polarity (p : Polarity) (c : ChanType) :
    c.toCLL p.dual = (c.toCLL p)⫠ := by
  cases p with
  | output => rfl
  | input => simp [ChanType.toCLL, Polarity.dual]

/-- The `Neg` channel constructor flips polarity in the CLL translation. -/
theorem ChanType.toCLL_neg (p : Polarity) (c : ChanType) :
    (ChanType.neg c).toCLL p = c.toCLL p.dual := by
  cases p with
  | output => rfl
  | input => simp [ChanType.toCLL, ChanType.toCLLOut, Polarity.dual]

/-- Every multiplicative CaMPL channel type translates to an MLL proposition in `Cslib`. -/
theorem ChanType.toCLLOut_isMLL : {c : ChanType} → c.IsMultiplicative → c.toCLLOut.IsMLL
  | .topBot, _ => by simp [ChanType.toCLLOut]
  | .neg _, hc => Proposition.isMLL_dual (toCLLOut_isMLL hc)
  | .tensor _ _, hc => ⟨toCLLOut_isMLL hc.1, toCLLOut_isMLL hc.2⟩
  | .par _ _, hc => ⟨toCLLOut_isMLL hc.1, toCLLOut_isMLL hc.2⟩
  | .put _ _, hc => False.elim hc
  | .get _ _, hc => False.elim hc
  | .protocol _ _, hc => False.elim hc
  | .coprotocol _ _, hc => False.elim hc

/-- Every multiplicative CaMPL channel type at any polarity translates to an MLL proposition. -/
theorem ChanType.toCLL_isMLL {c : ChanType} (p : Polarity) (hc : c.IsMultiplicative) :
    (c.toCLL p).IsMLL := by
  cases p with
  | output => exact toCLLOut_isMLL hc
  | input => exact Proposition.isMLL_dual (toCLLOut_isMLL hc)

/-- Convert a two-sided CaMPL channel signature `(ins => outs)` into a one-sided CLL sequent
(inputs negated via `⫠`, outputs positive). -/
@[expose]
def toCLLSequent (ins outs : List ChanType) : Sequent PEmpty.{1} :=
  (ins.map (ChanType.toCLL .input) : Multiset _) +
    (outs.map (ChanType.toCLL .output) : Multiset _)

/-- Core multiplicative CaMPL sequent derivations (`halt`, `close`, `ident`, `neg`, `fork`,
`split`, `plug`) over channel contexts `(ins => outs)`. -/
inductive MLLDeriv : List ChanType → List ChanType → Type
  | halt : MLLDeriv [] [.topBot]
  | close {ins outs} : MLLDeriv ins outs → MLLDeriv (.topBot :: ins) outs
  | ident (c : ChanType) (hc : c.IsMultiplicative) : MLLDeriv [c] [c]
  | negL {c ins outs} : MLLDeriv ins (c :: outs) → MLLDeriv (.neg c :: ins) outs
  | negR {c ins outs} : MLLDeriv (c :: ins) outs → MLLDeriv ins (.neg c :: outs)
  | forkTensor {c₁ c₂ ins₁ ins₂ outs₁ outs₂} :
      MLLDeriv ins₁ (c₁ :: outs₁) →
      MLLDeriv ins₂ (c₂ :: outs₂) →
      MLLDeriv (ins₁ ++ ins₂) (.tensor c₁ c₂ :: (outs₁ ++ outs₂))
  | splitTensor {c₁ c₂ ins outs} :
      MLLDeriv (c₁ :: c₂ :: ins) outs →
      MLLDeriv (.tensor c₁ c₂ :: ins) outs
  | splitPar {c₁ c₂ ins outs} :
      MLLDeriv ins (c₁ :: c₂ :: outs) →
      MLLDeriv ins (.par c₁ c₂ :: outs)
  | forkPar {c₁ c₂ ins₁ ins₂ outs₁ outs₂} :
      MLLDeriv (c₁ :: ins₁) outs₁ →
      MLLDeriv (c₂ :: ins₂) outs₂ →
      MLLDeriv (.par c₁ c₂ :: (ins₁ ++ ins₂)) (outs₁ ++ outs₂)
  | plug {c ins₁ ins₂ outs₁ outs₂} :
      MLLDeriv ins₁ (c :: outs₁) →
      MLLDeriv (c :: ins₂) outs₂ →
      MLLDeriv (ins₁ ++ ins₂) (outs₁ ++ outs₂)

private lemma toCLLSequent_cons_in (c : ChanType) (ins outs : List ChanType) :
    toCLLSequent (c :: ins) outs = c.toCLL .input ::ₘ toCLLSequent ins outs := by
  simp [toCLLSequent]

private lemma toCLLSequent_cons_out (c : ChanType) (ins outs : List ChanType) :
    toCLLSequent ins (c :: outs) = c.toCLL .output ::ₘ toCLLSequent ins outs := by
  simp [toCLLSequent]

private lemma toCLLSequent_append (ins₁ ins₂ outs₁ outs₂ : List ChanType) :
    toCLLSequent (ins₁ ++ ins₂) (outs₁ ++ outs₂) =
      toCLLSequent ins₁ outs₁ + toCLLSequent ins₂ outs₂ := by
  simp only [toCLLSequent, List.map_append, ← Multiset.coe_add]
  let a : Sequent PEmpty.{1} := ↑(List.map (ChanType.toCLL .input) ins₁)
  let b : Sequent PEmpty.{1} := ↑(List.map (ChanType.toCLL .input) ins₂)
  let c : Sequent PEmpty.{1} := ↑(List.map (ChanType.toCLL .output) outs₁)
  let d : Sequent PEmpty.{1} := ↑(List.map (ChanType.toCLL .output) outs₂)
  change (a + b) + (c + d) = (a + c) + (b + d)
  rw [Multiset.add_assoc a b (c + d), ← Multiset.add_assoc b c d,
    Multiset.add_comm b c, Multiset.add_assoc c b d, ← Multiset.add_assoc a c (b + d)]

private def mllCast {Γ Δ : Sequent PEmpty.{1}} (h : Γ = Δ) (p : MLL.Proof Γ) :
    MLL.Proof Δ :=
  h ▸ p

/-- Curry–Howard–Lambek soundness for the multiplicative fragment of CaMPL: every `MLLDeriv`
translates directly to a valid `Cslib.Logic.CLL.MLL.Proof` (`MLL⇓Γ`). -/
def MLLDeriv.toCslibMLL : {ins outs : List ChanType} → MLLDeriv ins outs →
    MLL.Proof (toCLLSequent ins outs)
  | _, _, .halt =>
    mllCast (by simp [toCLLSequent, ChanType.toCLL, ChanType.toCLLOut]; rfl)
      ⟨Proof.one, by simp [Proof.IsMLL]⟩
  | _, _, .close d =>
    let ih := d.toCslibMLL
    mllCast (by
      rw [toCLLSequent_cons_in]
      rfl)
      ⟨Proof.bot ih.1, by simpa using ih.2⟩
  | _, _, .ident c hc =>
    mllCast (by
      simp only [toCLLSequent, List.map_cons, List.map_nil, ChanType.toCLL,
        Multiset.coe_singleton, Multiset.singleton_add]
      exact Multiset.pair_comm c.toCLLOut c.toCLLOut⫠)
      ⟨Proof.ax (a := c.toCLLOut), ChanType.toCLLOut_isMLL hc⟩
  | _, _, .negL d =>
    mllCast (by
      rw [toCLLSequent_cons_out, toCLLSequent_cons_in]
      simp [ChanType.toCLL, ChanType.toCLLOut]) d.toCslibMLL
  | _, _, .negR d =>
    mllCast (by
      rw [toCLLSequent_cons_in, toCLLSequent_cons_out]
      rfl) d.toCslibMLL
  | _, _, @MLLDeriv.forkTensor c₁ c₂ ins₁ ins₂ outs₁ outs₂ d₁ d₂ =>
    let ih₁ := mllCast (toCLLSequent_cons_out c₁ ins₁ outs₁) d₁.toCslibMLL
    let ih₂ := mllCast (toCLLSequent_cons_out c₂ ins₂ outs₂) d₂.toCslibMLL
    mllCast (by
      rw [toCLLSequent_cons_out, toCLLSequent_append]
      rfl)
      ⟨Proof.tensor ih₁.1 ih₂.1, ⟨ih₁.2, ih₂.2⟩⟩
  | _, _, @MLLDeriv.splitTensor c₁ c₂ ins outs d =>
    let ih := mllCast (by
      rw [toCLLSequent_cons_in, toCLLSequent_cons_in]) d.toCslibMLL
    mllCast (by
      rw [toCLLSequent_cons_in]
      rfl)
      ⟨Proof.parr ih.1, by simpa using ih.2⟩
  | _, _, @MLLDeriv.splitPar c₁ c₂ ins outs d =>
    let ih := mllCast (by
      rw [toCLLSequent_cons_out, toCLLSequent_cons_out]) d.toCslibMLL
    mllCast (by
      rw [toCLLSequent_cons_out]
      rfl)
      ⟨Proof.parr ih.1, by simpa using ih.2⟩
  | _, _, @MLLDeriv.forkPar c₁ c₂ ins₁ ins₂ outs₁ outs₂ d₁ d₂ =>
    let ih₁ := mllCast (toCLLSequent_cons_in c₁ ins₁ outs₁) d₁.toCslibMLL
    let ih₂ := mllCast (toCLLSequent_cons_in c₂ ins₂ outs₂) d₂.toCslibMLL
    mllCast (by
      rw [toCLLSequent_cons_in, toCLLSequent_append]
      rfl)
      ⟨Proof.tensor ih₁.1 ih₂.1, ⟨ih₁.2, ih₂.2⟩⟩
  | _, _, @MLLDeriv.plug c ins₁ ins₂ outs₁ outs₂ d₁ d₂ =>
    let ih₁ := mllCast (toCLLSequent_cons_out c ins₁ outs₁) d₁.toCslibMLL
    let ih₂ := mllCast (toCLLSequent_cons_in c ins₂ outs₂) d₂.toCslibMLL
    mllCast (toCLLSequent_append ins₁ ins₂ outs₁ outs₂).symm
      ⟨Proof.cut ih₁.1 ih₂.1, ⟨ih₁.2, ih₂.2⟩⟩

/-!
## CaMPL Expressions, Values, Processes, Protocols, and Programs
-/

/-- Signature of a CaMPL process: sequential variable parameters, input-polarity channels, and
output-polarity channels (`arXiv:2605.09491` §3, `main.tex:312–315`). -/
@[ext]
structure ProcSig : Type where
  /-- Sequential parameters (variables). -/
  vars : List (String × SeqType)
  /-- Input-polarity channel parameters (left of `=>`). -/
  ins : List (String × ChanType)
  /-- Output-polarity channel parameters (right of `=>`). -/
  outs : List (String × ChanType)

mutual
  /-- Sequential runtime values in CaMPL, including higher-order stored processes (`Store`). -/
  inductive Val : Type
    | vInt (n : Int)
    | vChar (c : Char)
    | vList (xs : List Val)
    | vUnit
    | vProc (sig : ProcSig) (body : Proc)

  /-- Sequential expressions in CaMPL, including `store(procName)` and inline `store(proc)`. -/
  inductive Expr : Type
    | eVar (name : String)
    | eInt (n : Int)
    | eChar (c : Char)
    | eList (xs : List Expr)
    | eUnit
    | eStore (sig : ProcSig) (body : Proc)
    | eStoreNamed (procName : String)

  /-- CaMPL concurrent processes covering all commands in Table 1 (`main.tex:635–670`):
  `halt`, `close`, `neg`, `ident` (`|=|`), `put`, `get`, `fork`, `split`, `hput`, `hcase`,
  `plug`, `race`, named `call`, and higher-order `use`. -/
  inductive Proc : Type
    | halt (ch : String)
    | close (ch : String) (cont : Proc)
    | neg (ch newName : String) (cont : Proc)
    | ident (chIn chOut : String)
    | put (ch : String) (msg : Expr) (cont : Proc)
    | get (ch var : String) (cont : Proc)
    | fork (ch : String)
        (c₁ : String) (in₁ out₁ : List String) (p₁ : Proc)
        (c₂ : String) (in₂ out₂ : List String) (p₂ : Proc)
    | split (ch c₁ c₂ : String) (cont : Proc)
    | hput (ch handle : String) (cont : Proc)
    | hcase (ch : String) (branches : List (String × Proc))
    | plug (ch : String) (ty : ChanType)
        (in₁ out₁ : List String) (p₁ : Proc)
        (in₂ out₂ : List String) (p₂ : Proc)
    | race (branches : List (String × Proc))
    | call (procName : String) (args : List Expr) (ins outs : List String)
    | use (procExpr : Expr) (args : List Expr) (ins outs : List String)
end

/-- Encode a Lean `String` as a CaMPL `[Char]` sequential value. -/
@[expose]
def Val.ofString (s : String) : Val :=
  .vList (s.toList.map .vChar)

/-- Encode a Lean `String` as a CaMPL `[Char]` sequential expression literal. -/
@[expose]
def Expr.ofString (s : String) : Expr :=
  .eList (s.toList.map .eChar)

/-- Named CaMPL process definition (`proc name :: sig = body`). -/
@[ext]
structure ProcDef : Type where
  /-- Process identifier. -/
  name : String
  /-- Process type signature (variables, input channels, output channels). -/
  sig : ProcSig
  /-- Process body. -/
  body : Proc

/-- Declaration of a custom protocol or coprotocol parameterized by one sequential type `A`
(`arXiv:2605.09491` §4.3, Appendix E). -/
structure ProtoDecl : Type where
  /-- Protocol or coprotocol name (e.g. `"PassMessages"`, `"CoPassMessages"`, `"Console"`). -/
  name : String
  /-- Whether handles travel `+ → -` (`protocol`) or `- → +` (`coprotocol`). -/
  kind : ProtoKind
  /-- Handle table parameterized by sequential argument `A`, returning `(handle, nextType)`. -/
  branches : SeqType → List (String × ChanType)

/-- Protocol environment collecting all custom protocol and coprotocol declarations in scope. -/
abbrev ProtoEnv := List ProtoDecl

/-- Look up the handle table of a protocol or coprotocol `(k, name)` instantiated at `arg`. -/
@[expose]
def ProtoEnv.lookupBranches (penv : ProtoEnv) (k : ProtoKind) (name : String) (arg : SeqType) :
    Option (List (String × ChanType)) :=
  (penv.find? (fun d ↦ d.kind == k && d.name == name)).map (fun d ↦ d.branches arg)

/-- Look up the continuation channel type of a specific handle in a protocol/coprotocol. -/
@[expose]
def ProtoEnv.lookupHandle (penv : ProtoEnv) (k : ProtoKind) (name : String)
    (arg : SeqType) (handle : String) : Option ChanType :=
  match penv.lookupBranches k name arg with
  | none => none
  | some bs => (bs.find? (fun p ↦ p.1 == handle)).map Prod.snd

/-- Standard protocol environment containing the built-in `Console` coprotocol (`main.tex:225`),
`PassMessages` protocol (`main.tex:447–449`), and `CoPassMessages` coprotocol (`main.tex:954–956`).
-/
@[expose]
def standardProtoEnv : ProtoEnv :=
  [ { name := "Console"
      kind := .coprotocol
      branches := fun _ ↦
        [ ("ConsolePut", .get .string .console)
        , ("ConsoleClose", .topBot) ] }
  , { name := "PassMessages"
      kind := .protocol
      branches := fun a ↦
        [ ("SendMsg", .put a (.protocol "PassMessages" a))
        , ("CloseCh", .topBot) ] }
  , { name := "CoPassMessages"
      kind := .coprotocol
      branches := fun a ↦
        [ ("CoSendMsg", .get a (.coprotocol "CoPassMessages" a))
        , ("CoCloseCh", .topBot) ] } ]

/-- A complete CaMPL program: protocol/coprotocol declarations together with process definitions. -/
structure Program : Type where
  /-- Protocol and coprotocol declarations. -/
  protos : ProtoEnv
  /-- Named process definitions. -/
  procs : List ProcDef

/-- Look up a named process definition in a `Program`. -/
@[expose]
def Program.lookupProc (prog : Program) (name : String) : Option ProcDef :=
  prog.procs.find? (fun d ↦ d.name == name)

/-- If `prog.lookupProc name = some d`, then `d` is a member of `prog.procs`. -/
theorem Program.mem_of_lookupProc {prog : Program} {name : String} {d : ProcDef}
    (h : prog.lookupProc name = some d) : d ∈ prog.procs :=
  List.mem_of_find?_eq_some h

/-- If `penv.lookupBranches k name arg = some bs`, then looking up handle `h` in `penv` reduces
to finding `h` in `bs`. -/
theorem ProtoEnv.lookupHandle_of_lookupBranches {penv : ProtoEnv} {k : ProtoKind} {name : String}
    {arg : SeqType} {bs : List (String × ChanType)} {h : String}
    (hbr : penv.lookupBranches k name arg = some bs) :
    penv.lookupHandle k name arg h = (bs.find? (fun p ↦ p.1 == h)).map Prod.snd := by
  simp only [ProtoEnv.lookupHandle, hbr]

/-- If `penv.lookupHandle k name arg h = some nextTy`, then `penv.lookupBranches k name arg`
returns a handle table containing `(h, nextTy)`. -/
theorem ProtoEnv.exists_lookupBranches_of_lookupHandle {penv : ProtoEnv} {k : ProtoKind}
    {name : String} {arg : SeqType} {h : String} {nextTy : ChanType}
    (hlook : penv.lookupHandle k name arg h = some nextTy) :
    ∃ bs, penv.lookupBranches k name arg = some bs ∧ (h, nextTy) ∈ bs := by
  unfold ProtoEnv.lookupHandle at hlook
  cases hbr : penv.lookupBranches k name arg with
  | none => simp [hbr] at hlook
  | some bs =>
    simp only [hbr, Option.map_eq_some_iff] at hlook
    rcases hlook with ⟨⟨h', t'⟩, hfind, hty⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    have hheq : h' = h := beq_iff_eq.1 hpred
    dsimp only at hty
    subst hheq; subst hty
    exact ⟨bs, rfl, hmem⟩

/-- Standard `PassMessages` protocol handles match `main.tex:447–449`. -/
theorem standardProtoEnv_passMessages (a : SeqType) :
    standardProtoEnv.lookupHandle .protocol "PassMessages" a "SendMsg" =
      some (.put a (.protocol "PassMessages" a)) ∧
    standardProtoEnv.lookupHandle .protocol "PassMessages" a "CloseCh" = some .topBot := by
  constructor <;> rfl

/-- Standard `CoPassMessages` coprotocol handles match `main.tex:954–956`. -/
theorem standardProtoEnv_coPassMessages (a : SeqType) :
    standardProtoEnv.lookupHandle .coprotocol "CoPassMessages" a "CoSendMsg" =
      some (.get a (.coprotocol "CoPassMessages" a)) ∧
    standardProtoEnv.lookupHandle .coprotocol "CoPassMessages" a "CoCloseCh" = some .topBot := by
  constructor <;> rfl

/-- Built-in `Console` coprotocol handles match `main.tex:227–232`. -/
theorem standardProtoEnv_console :
    standardProtoEnv.lookupHandle .coprotocol "Console" .unit "ConsolePut" =
      some (.get .string .console) ∧
    standardProtoEnv.lookupHandle .coprotocol "Console" .unit "ConsoleClose" = some .topBot := by
  constructor <;> rfl

end Papers.arxiv_2605_09491
