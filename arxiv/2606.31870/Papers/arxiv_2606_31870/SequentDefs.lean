module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, Jim de Groot,
   "Intuitionistic Monotone Modal Logic: Proof Theory and Semantics", arXiv:2606.31870,
   https://arxiv.org/abs/2606.31870, DOI: https://doi.org/10.4204/EPTCS.447.16. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31870.AxiomInclusions

/-!
# Sequent Calculi $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$, Derivations, and
Soundness

This module formalizes Section 3.1, Proposition 3.9, and the soundness
part of Section 3.3 of Dalmonte and de Groot (`arXiv:2606.31870`): polarities, marked formulas,
blocks of size at most one, single-succedent sequents over multisets of input elements, output
pruning $\Gamma^\downarrow$ and output thinning $\Gamma^\Downarrow$, the formula interpretation
$i(\Gamma)$, height-indexed derivations in $\mathcal{C}_{\mathsf{IM}}$ and
$\mathcal{C}_{\mathsf{WM}}$, generalized initial sequents, the derivations of Example 3.5, and
soundness of $\mathcal{C}_{\mathsf{IM}}$ with respect to $\mathsf{IM}$ and of
$\mathcal{C}_{\mathsf{WM}}$ with respect to $\mathsf{WM}$.

## Main declarations

- `Papers.arxiv_2606_31870.Polarity`, `Papers.arxiv_2606_31870.MarkedFormula`,
  `Papers.arxiv_2606_31870.InputBlock`, `Papers.arxiv_2606_31870.Block`,
  `Papers.arxiv_2606_31870.InputElem`, `Papers.arxiv_2606_31870.InputContext`,
  `Papers.arxiv_2606_31870.OutputPart`, `Papers.arxiv_2606_31870.Sequent`:
  sequent syntax with multiset input contexts and single-succedent output parts.
- `Papers.arxiv_2606_31870.Sequent.prune`, `Papers.arxiv_2606_31870.Sequent.thin`,
  `Papers.arxiv_2606_31870.Sequent.fint`: output pruning $\Gamma^\downarrow$, output thinning
  $\Gamma^\Downarrow$, and formula interpretation $i(\Gamma)$.
- `Papers.arxiv_2606_31870.CalcMode`, `Papers.arxiv_2606_31870.CalcDeriv`,
  `Papers.arxiv_2606_31870.CalcDerivLe`, `Papers.arxiv_2606_31870.CalcProves`,
  `Papers.arxiv_2606_31870.CIMDeriv`, `Papers.arxiv_2606_31870.CIMProves`,
  `Papers.arxiv_2606_31870.CWMDeriv`, `Papers.arxiv_2606_31870.CWMProves`:
  exact-height, bounded-height, and unindexed derivability in $\mathcal{C}_{\mathsf{IM}}$ and
  $\mathcal{C}_{\mathsf{WM}}$.
- `Papers.arxiv_2606_31870.calcProves_gen_ax`, `Papers.arxiv_2606_31870.cimProves_axIDiam`,
  `Papers.arxiv_2606_31870.cimProves_doubleNegDiamBot`,
  `Papers.arxiv_2606_31870.cimProves_sound`, `Papers.arxiv_2606_31870.cwmProves_sound`:
  Proposition 3.9, Example 3.5, Proposition 3.7, and Theorem 3.8.

## Source correspondence

- `calculus_IM_revision.tex` (Section 3.1,
  Section 3.3 `\label{sec:CWM}`): `Polarity`, `MarkedFormula`, `InputBlock`, `Block`, `InputElem`,
  `OutputPart`, `Sequent`, `Sequent.prune`, `Sequent.thin`, `Sequent.fint`, `CalcMode`,
  `CalcDeriv`, `CIMProves`, `CWMProves`, `calcProves_gen_ax`, `cimProves_axIDiam`,
  `cimProves_doubleNegDiamBot`, `cimProves_sound`, `cwmProves_sound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u

/-! ### Polarities, Marked Formulas, Blocks, and Sequents -/

/-- Formula polarity: input $\bullet$ (`inp`) or output $\circ$ (`out`). -/
inductive Polarity : Type where
  /-- Input polarity $\bullet$. -/ | inp
  /-- Output polarity $\circ$. -/ | out
  deriving DecidableEq

/-- A formula marked with input ($\varphi^\bullet$) or output ($\varphi^\circ$) polarity. -/
structure MarkedFormula (P : Type u) : Type u where
  /-- Underlying modal formula. -/
  form : Formula P
  /-- Polarity mark. -/
  pol : Polarity
  deriving DecidableEq

namespace MarkedFormula

variable {P : Type u}

/-- Input-marked formula $\varphi^\bullet$. -/
@[expose] def mkInp (φ : Formula P) : MarkedFormula P := ⟨φ, .inp⟩

/-- Output-marked formula $\varphi^\circ$. -/
@[expose] def mkOut (φ : Formula P) : MarkedFormula P := ⟨φ, .out⟩

@[simp, grind =] theorem mkInp_form (φ : Formula P) : (mkInp φ).form = φ := by rfl
@[simp, grind =] theorem mkInp_pol (φ : Formula P) : (mkInp φ).pol = .inp := by rfl
@[simp, grind =] theorem mkOut_form (φ : Formula P) : (mkOut φ).form = φ := by rfl
@[simp, grind =] theorem mkOut_pol (φ : Formula P) : (mkOut φ).pol = .out := by rfl

/-- Formula interpretation $i^\flat$ of a marked formula. -/
@[expose] def fint (mf : MarkedFormula P) : Formula P := mf.form

@[simp, grind =] theorem fint_apply (mf : MarkedFormula P) : mf.fint = mf.form := by rfl

end MarkedFormula

/-- An input block $\mathcal{B}^\bullet$ containing zero or one input formula. -/
inductive InputBlock (P : Type u) : Type u where
  /-- Empty input block $\{\ \}$. -/ | empty
  /-- Singleton input block $\{\varphi^\bullet\}$. -/ | inp (φ : Formula P)
  deriving DecidableEq

/-- A block $\mathcal{B} = \{\Delta\}$ with $|\Delta| \le 1$, either empty, singleton input, or
singleton output. -/
inductive Block (P : Type u) : Type u where
  /-- Empty block $\{\ \}$. -/ | empty
  /-- Singleton input block $\{\varphi^\bullet\}$. -/ | inp (φ : Formula P)
  /-- Singleton output block $\{\varphi^\circ\}$. -/ | out (φ : Formula P)
  deriving DecidableEq

/-- An element of an input sequent $\Lambda$: either an input formula $\varphi^\bullet$ or an input
block $\mathcal{B}^\bullet$. -/
inductive InputElem (P : Type u) : Type u where
  /-- Input formula $\varphi^\bullet$. -/ | form (φ : Formula P)
  /-- Input block $\mathcal{B}^\bullet$. -/ | block (B : InputBlock P)
  deriving DecidableEq

/-- Multiset input context $\Lambda = \varphi_1^\bullet, \dots, \varphi_n^\bullet,
\mathcal{B}_1^\bullet, \dots, \mathcal{B}_k^\bullet$. -/
abbrev InputContext (P : Type u) : Type u := Multiset (InputElem P)

/-- Single-succedent output component $\Pi ::= \emptyset \mid \varphi^\circ \mid \{\varphi^\circ\}$.
-/
inductive OutputPart (P : Type u) : Type u where
  /-- Empty output component $\emptyset$. -/ | none
  /-- Top-level output formula $\varphi^\circ$. -/ | form (φ : Formula P)
  /-- Output block $\{\varphi^\circ\}$. -/ | block (φ : Formula P)
  deriving DecidableEq

/-- Single-succedent sequent $\Gamma = (\Lambda, \Pi)$ for $\mathcal{C}_{\mathsf{IM}}$ and
$\mathcal{C}_{\mathsf{WM}}$. -/
@[ext] structure Sequent (P : Type u) : Type u where
  /-- Multiset of input formulas and input blocks $\Lambda$. -/
  inputs : InputContext P
  /-- At-most-one output component $\Pi$. -/
  output : OutputPart P
  deriving DecidableEq

section SequentOperations

variable {P : Type u}

namespace InputBlock

/-- Embeds an `InputBlock P` into `Block P`. -/
@[expose] def toBlock : InputBlock P → Block P
  | .empty => .empty
  | .inp φ => .inp φ

@[simp, grind =] theorem toBlock_empty : (.empty : InputBlock P).toBlock = .empty := by rfl
@[simp, grind =] theorem toBlock_inp (φ : Formula P) : (inp φ).toBlock = .inp φ := by rfl

/-- Underlying input context $\Delta$ (`|\Delta| ≤ 1`) inside an input block $\{\Delta\}$. -/
@[expose] def toInputs : InputBlock P → InputContext P
  | .empty => 0
  | .inp φ => {.form φ}

@[simp, grind =] theorem toInputs_empty : (.empty : InputBlock P).toInputs = 0 := by rfl
@[simp, grind =] theorem toInputs_inp (φ : Formula P) : (inp φ).toInputs = {.form φ} := by rfl

/-- Formula interpretation $i^\flat(\mathcal{B}^\bullet)$ of an input block. -/
@[expose] def fint : InputBlock P → Formula P
  | .empty => Formula.top.box
  | .inp φ => φ.box

@[simp, grind =] theorem fint_empty : (.empty : InputBlock P).fint = Formula.top.box := by rfl
@[simp, grind =] theorem fint_inp (φ : Formula P) : (inp φ).fint = φ.box := by rfl

end InputBlock

namespace Block

/-- Singleton non-empty block $\{\Delta\}$ (`|\Delta| = 1`) built from a marked formula. -/
@[expose] def ofMarked (mf : MarkedFormula P) : Block P :=
  match mf.pol with
  | .inp => .inp mf.form
  | .out => .out mf.form

@[simp, grind =] theorem ofMarked_inp (φ : Formula P) :
    ofMarked (MarkedFormula.mkInp φ) = .inp φ := by rfl
@[simp, grind =] theorem ofMarked_out (φ : Formula P) :
    ofMarked (MarkedFormula.mkOut φ) = .out φ := by rfl

/-- Unwrapped sequent $\Delta$ (`|\Delta| ≤ 1`) inside a block $\{\Delta\}$. -/
@[expose] def innerSequent : Block P → Sequent P
  | .empty => ⟨0, .none⟩
  | .inp φ => ⟨{.form φ}, .none⟩
  | .out φ => ⟨0, .form φ⟩

@[simp, grind =] theorem innerSequent_empty :
    (.empty : Block P).innerSequent = ⟨0, .none⟩ := by rfl
@[simp, grind =] theorem innerSequent_inp (φ : Formula P) :
    (inp φ).innerSequent = ⟨{.form φ}, .none⟩ := by rfl
@[simp, grind =] theorem innerSequent_out (φ : Formula P) :
    (out φ).innerSequent = ⟨0, .form φ⟩ := by rfl
@[simp] theorem innerSequent_toBlock (B : InputBlock P) :
    B.toBlock.innerSequent = ⟨B.toInputs, .none⟩ := by cases B <;> rfl

/-- Output-pruned block $\{\Delta\}^\downarrow$ as an `InputBlock P` (`{\varphi^\circ}^\downarrow =
{\ }`). -/
@[expose] def prune : Block P → InputBlock P
  | .empty => .empty
  | .inp φ => .inp φ
  | .out _ => .empty

@[simp, grind =] theorem prune_empty : (.empty : Block P).prune = .empty := by rfl
@[simp, grind =] theorem prune_inp (φ : Formula P) : (inp φ).prune = .inp φ := by rfl
@[simp, grind =] theorem prune_out (φ : Formula P) : (out φ).prune = .empty := by rfl

/-- Formula interpretation $i^\flat(\mathcal{B})$ of a block. -/
@[expose] def fint : Block P → Formula P
  | .empty => Formula.top.box
  | .inp φ => φ.box
  | .out φ => φ.diam

@[simp, grind =] theorem fint_empty : (.empty : Block P).fint = Formula.top.box := by rfl
@[simp, grind =] theorem fint_inp (φ : Formula P) : (inp φ).fint = φ.box := by rfl
@[simp, grind =] theorem fint_out (φ : Formula P) : (out φ).fint = φ.diam := by rfl
@[simp] theorem fint_toBlock (B : InputBlock P) : B.toBlock.fint = B.fint := by cases B <;> rfl

end Block

namespace InputElem

/-- Formula interpretation $i^\flat(x)$ of an input element. -/
@[expose] def fint : InputElem P → Formula P
  | .form φ => φ
  | .block B => B.fint

@[simp, grind =] theorem fint_form (φ : Formula P) : (form φ).fint = φ := by rfl
@[simp, grind =] theorem fint_block (B : InputBlock P) : (block B).fint = B.fint := by rfl

end InputElem

namespace OutputPart

/-- Formula interpretation $i^\flat(\Pi)$ of an output component. -/
@[expose] def fint : OutputPart P → Formula P
  | .none => .bot
  | .form φ => φ
  | .block φ => φ.diam

@[simp, grind =] theorem fint_none : (.none : OutputPart P).fint = .bot := by rfl
@[simp, grind =] theorem fint_form (φ : Formula P) : (form φ).fint = φ := by rfl
@[simp, grind =] theorem fint_block (φ : Formula P) : (block φ).fint = φ.diam := by rfl

end OutputPart

/-- Calculus mode selecting output pruning ($\mathcal{C}_{\mathsf{IM}}$) or output thinning
($\mathcal{C}_{\mathsf{WM}}$) in rule $\to^\bullet$. -/
inductive CalcMode : Type where
  /-- Intuitionistic monotone calculus $\mathcal{C}_{\mathsf{IM}}$ (output pruning). -/ | cim
  /-- Wijesekera monotone calculus $\mathcal{C}_{\mathsf{WM}}$ (output thinning). -/ | cwm
  deriving DecidableEq

namespace Sequent

/-- Sequent consisting of a single output formula $\varphi^\circ$. -/
@[expose] def ofOutForm (φ : Formula P) : Sequent P := ⟨0, .form φ⟩

@[simp, grind =] theorem ofOutForm_inputs (φ : Formula P) :
    (ofOutForm φ).inputs = 0 := by rfl
@[simp, grind =] theorem ofOutForm_output (φ : Formula P) :
    (ofOutForm φ).output = .form φ := by rfl

/-- Sequent consisting of a single marked formula (`φ•` or `φ∘`). -/
@[expose] def ofMarked (mf : MarkedFormula P) : Sequent P :=
  match mf.pol with
  | .inp => ⟨{.form mf.form}, .none⟩
  | .out => ⟨0, .form mf.form⟩

@[simp, grind =] theorem ofMarked_inp (φ : Formula P) :
    ofMarked (MarkedFormula.mkInp φ) = ⟨{.form φ}, .none⟩ := by rfl
@[simp, grind =] theorem ofMarked_out (φ : Formula P) :
    ofMarked (MarkedFormula.mkOut φ) = ⟨0, .form φ⟩ := by rfl

/-- Adds an input element `x : InputElem P` to a sequent $\Gamma$. -/
@[expose] def addInput (x : InputElem P) (Γ : Sequent P) : Sequent P := ⟨x ::ₘ Γ.inputs, Γ.output⟩

@[simp, grind =] theorem addInput_inputs (x : InputElem P) (Γ : Sequent P) :
    (Γ.addInput x).inputs = x ::ₘ Γ.inputs := by rfl
@[simp, grind =] theorem addInput_output (x : InputElem P) (Γ : Sequent P) :
    (Γ.addInput x).output = Γ.output := by rfl

theorem addInput_comm (x y : InputElem P) (Γ : Sequent P) :
    (Γ.addInput x).addInput y = (Γ.addInput y).addInput x :=
  Sequent.ext (Multiset.cons_swap y x Γ.inputs) rfl

/-- Adds an input formula $\varphi^\bullet$ to $\Gamma$, forming $(\Gamma, \varphi^\bullet)$. -/
@[expose] def addInpForm (φ : Formula P) (Γ : Sequent P) : Sequent P := Γ.addInput (.form φ)

@[simp, grind =] theorem addInpForm_inputs (φ : Formula P) (Γ : Sequent P) :
    (Γ.addInpForm φ).inputs = (.form φ) ::ₘ Γ.inputs := by rfl
@[simp, grind =] theorem addInpForm_output (φ : Formula P) (Γ : Sequent P) :
    (Γ.addInpForm φ).output = Γ.output := by rfl

/-- Adds an input block $\mathcal{B}^\bullet$ to $\Gamma$, forming
$(\Gamma, \mathcal{B}^\bullet)$. -/
@[expose] def addInpBlock (B : InputBlock P) (Γ : Sequent P) : Sequent P := Γ.addInput (.block B)

@[simp, grind =] theorem addInpBlock_inputs (B : InputBlock P) (Γ : Sequent P) :
    (Γ.addInpBlock B).inputs = (.block B) ::ₘ Γ.inputs := by rfl
@[simp, grind =] theorem addInpBlock_output (B : InputBlock P) (Γ : Sequent P) :
    (Γ.addInpBlock B).output = Γ.output := by rfl

/-- Prepends a multiset of input elements $\Lambda$ to $\Delta$, forming $(\Lambda, \Delta)$. -/
@[expose] def prependInputs (Λ : InputContext P) (Δ : Sequent P) : Sequent P :=
  ⟨Λ + Δ.inputs, Δ.output⟩

@[simp, grind =] theorem prependInputs_inputs (Λ : InputContext P) (Δ : Sequent P) :
    (Δ.prependInputs Λ).inputs = Λ + Δ.inputs := by rfl
@[simp, grind =] theorem prependInputs_output (Λ : InputContext P) (Δ : Sequent P) :
    (Δ.prependInputs Λ).output = Δ.output := by rfl
@[simp] theorem prependInputs_zero (Δ : Sequent P) : Δ.prependInputs 0 = Δ := by
  ext1 <;> simp

/-- Output pruning $\Gamma^\downarrow$: deletes top-level output formulas and empties output
blocks into $\{\ \}$. -/
@[expose] def prune (Γ : Sequent P) : Sequent P :=
  match Γ.output with
  | .none => ⟨Γ.inputs, .none⟩
  | .form _ => ⟨Γ.inputs, .none⟩
  | .block _ => ⟨(.block .empty) ::ₘ Γ.inputs, .none⟩

@[simp] theorem prune_output (Γ : Sequent P) : Γ.prune.output = .none := by
  cases h : Γ.output <;> simp [prune, h]

@[simp] theorem prune_mk_none (Λ : InputContext P) : (⟨Λ, .none⟩ : Sequent P).prune = ⟨Λ, .none⟩ :=
  by rfl
@[simp] theorem prune_mk_form (Λ : InputContext P) (φ : Formula P) :
    (⟨Λ, .form φ⟩ : Sequent P).prune = ⟨Λ, .none⟩ := by rfl
@[simp] theorem prune_mk_block (Λ : InputContext P) (φ : Formula P) :
    (⟨Λ, .block φ⟩ : Sequent P).prune = ⟨(.block .empty) ::ₘ Λ, .none⟩ := by rfl

theorem prune_addInput (x : InputElem P) (Γ : Sequent P) :
    (Γ.addInput x).prune = Γ.prune.addInput x := by
  rcases Γ with ⟨Λ, _ | φ | φ⟩ <;> simp [addInput, prune, Multiset.cons_swap]

/-- Output thinning $\Gamma^\Downarrow$: deletes both output formulas and output blocks. -/
@[expose] def thin (Γ : Sequent P) : Sequent P := ⟨Γ.inputs, .none⟩

@[simp, grind =] theorem thin_inputs (Γ : Sequent P) : Γ.thin.inputs = Γ.inputs := by rfl
@[simp, grind =] theorem thin_output (Γ : Sequent P) : Γ.thin.output = .none := by rfl

theorem thin_addInput (x : InputElem P) (Γ : Sequent P) :
    (Γ.addInput x).thin = Γ.thin.addInput x := by rfl

/-- Mode-parametric context operation: `prune` for `.cim` and `thin` for `.cwm`. -/
@[expose] def ctxOp : CalcMode → Sequent P → Sequent P
  | .cim => prune
  | .cwm => thin

@[simp] theorem ctxOp_cim (Γ : Sequent P) : Γ.ctxOp .cim = Γ.prune := by rfl
@[simp] theorem ctxOp_cwm (Γ : Sequent P) : Γ.ctxOp .cwm = Γ.thin := by rfl
@[simp] theorem ctxOp_output (m : CalcMode) (Γ : Sequent P) : (Γ.ctxOp m).output = .none := by
  cases m <;> simp

theorem ctxOp_addInput (m : CalcMode) (x : InputElem P) (Γ : Sequent P) :
    (Γ.addInput x).ctxOp m = (Γ.ctxOp m).addInput x := by
  cases m
  · exact prune_addInput x Γ
  · exact thin_addInput x Γ

/-- Predicate asserting that $\Gamma$ contains at least one block (input or output). -/
def HasBlock (Γ : Sequent P) : Prop :=
  (∃ B : InputBlock P, .block B ∈ Γ.inputs) ∨ ∃ ψ : Formula P, Γ.output = .block ψ

theorem hasBlock_iff (Γ : Sequent P) :
    Γ.HasBlock ↔ (∃ B : InputBlock P, .block B ∈ Γ.inputs) ∨ ∃ ψ : Formula P, Γ.output = .block ψ :=
  by rfl

/-- Formula interpretation of an input context $\Lambda$, mapping the empty multiset to $\top$. -/
noncomputable def inputsFint (Λ : InputContext P) : Formula P :=
  Formula.multisetBigAnd (Λ.map InputElem.fint)

theorem inputsFint_def (Λ : InputContext P) :
    inputsFint Λ = Formula.multisetBigAnd (Λ.map InputElem.fint) := by rfl

@[simp] theorem inputsFint_zero : inputsFint (0 : InputContext P) = Formula.top := by
  simp [inputsFint_def]

/-- Formula interpretation $i(\Gamma) = (\bigwedge_{x \in \Lambda} i^\flat(x)) \to i^\flat(\Pi)$
of a sequent. -/
noncomputable def fint (Γ : Sequent P) : Formula P :=
  (inputsFint Γ.inputs).imp Γ.output.fint

theorem fint_def (Γ : Sequent P) : Γ.fint = (inputsFint Γ.inputs).imp Γ.output.fint := by rfl

end Sequent

/-- Relation `AddBlock Γ D Ω` expressing that single-succedent sequent `Ω` is obtained by adjoining
block `D : Block P` to `Γ` (`Ω = Γ, D`). -/
inductive AddBlock : Sequent P → Block P → Sequent P → Prop where
  /-- Adjoining an input block `B` to an arbitrary sequent `Γ`. -/
  | inp (Γ : Sequent P) (B : InputBlock P) : AddBlock Γ B.toBlock (Γ.addInpBlock B)
  /-- Adjoining an output block `{ψ∘}` to an input-only sequent `⟨Λ, .none⟩`. -/
  | out (Λ : InputContext P) (ψ : Formula P) : AddBlock ⟨Λ, .none⟩ (.out ψ) ⟨Λ, .block ψ⟩

theorem AddBlock.hasBlock {Γ Ω : Sequent P} {D : Block P} (h : AddBlock Γ D Ω) : Ω.HasBlock := by
  cases h with
  | inp Γ B => exact Or.inl ⟨B, Multiset.mem_cons_self _ _⟩
  | out Λ ψ => exact Or.inr ⟨ψ, rfl⟩

theorem Sequent.hasBlock_iff_exists_addBlock {Ω : Sequent P} :
    Ω.HasBlock ↔ ∃ Γ D, AddBlock Γ D Ω := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hAdd⟩ ↦ hAdd.hasBlock⟩
  rcases h with ⟨B, hB⟩ | ⟨ψ, hOut⟩
  · obtain ⟨Λ', hΩ⟩ := Multiset.exists_cons_of_mem hB
    refine ⟨⟨Λ', Ω.output⟩, B.toBlock, ?_⟩
    have heq : (⟨Λ', Ω.output⟩ : Sequent P).addInpBlock B = Ω := Sequent.ext hΩ.symm rfl
    exact heq ▸ AddBlock.inp ⟨Λ', Ω.output⟩ B
  · exact ⟨⟨Ω.inputs, .none⟩, .out ψ, by cases Ω; cases hOut; exact AddBlock.out _ ψ⟩

/-! ### Sequent Calculi $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$ -/

/-- Exact-height derivation `CalcDeriv m h Γ` of sequent `Γ` with height `h` in calculus mode `m`
(Figure 1 for `m = .cim`, and with output thinning in `bimp` for `m = .cwm`). -/
inductive CalcDeriv {P : Type u} (m : CalcMode) : ℕ → Sequent P → Prop where
  /-- Rule $\bot^\bullet$: $\Gamma, \bot^\bullet$ has height `0`. -/
  | bbot (Γ : Sequent P) : CalcDeriv m 0 (Γ.addInpForm .bot)
  /-- Rule $\mathsf{id}$: $\Lambda, p^\bullet, p^\circ$ has height `0`. -/
  | id (Λ : InputContext P) (p : P) : CalcDeriv m 0 ⟨(.form (.var p)) ::ₘ Λ, .form (.var p)⟩
  /-- Rule $\land^\bullet$. -/
  | bland {h : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
      (hp : CalcDeriv m h ((Γ.addInpForm φ).addInpForm ψ)) :
      CalcDeriv m (h + 1) (Γ.addInpForm (φ.and ψ))
  /-- Rule $\land^\circ$. -/
  | wland {h₁ h₂ : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
      (hp₁ : CalcDeriv m h₁ ⟨Λ, .form φ⟩) (hp₂ : CalcDeriv m h₂ ⟨Λ, .form ψ⟩) :
      CalcDeriv m (max h₁ h₂ + 1) ⟨Λ, .form (φ.and ψ)⟩
  /-- Rule $\lor^\bullet$. -/
  | blor {h₁ h₂ : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
      (hp₁ : CalcDeriv m h₁ (Γ.addInpForm φ)) (hp₂ : CalcDeriv m h₂ (Γ.addInpForm ψ)) :
      CalcDeriv m (max h₁ h₂ + 1) (Γ.addInpForm (φ.or ψ))
  /-- Left rule $\lor^\circ$. -/
  | wlorL {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
      (hp : CalcDeriv m h ⟨Λ, .form φ⟩) :
      CalcDeriv m (h + 1) ⟨Λ, .form (φ.or ψ)⟩
  /-- Right rule $\lor^\circ$. -/
  | wlorR {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
      (hp : CalcDeriv m h ⟨Λ, .form ψ⟩) :
      CalcDeriv m (h + 1) ⟨Λ, .form (φ.or ψ)⟩
  /-- Rule $\to^\bullet$ using `Γ.ctxOp m` (`prune` for $\mathcal{C}_{\mathsf{IM}}$, `thin` for
  $\mathcal{C}_{\mathsf{WM}}$). -/
  | bimp {h₁ h₂ : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
      (hp₁ : CalcDeriv m h₁ ⟨(.form (φ.imp ψ)) ::ₘ (Γ.ctxOp m).inputs, .form φ⟩)
      (hp₂ : CalcDeriv m h₂ (Γ.addInpForm ψ)) :
      CalcDeriv m (max h₁ h₂ + 1) (Γ.addInpForm (φ.imp ψ))
  /-- Rule $\to^\circ$. -/
  | wimp {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
      (hp : CalcDeriv m h ⟨(.form φ) ::ₘ Λ, .form ψ⟩) :
      CalcDeriv m (h + 1) ⟨Λ, .form (φ.imp ψ)⟩
  /-- Rule $\Box^\bullet$. -/
  | bbox {h : ℕ} {Γ : Sequent P} {φ : Formula P}
      (hp : CalcDeriv m h (Γ.addInpBlock (.inp φ))) :
      CalcDeriv m (h + 1) (Γ.addInpForm φ.box)
  /-- Rule $\Box^\circ$ (`|\Delta| ≤ 1`). -/
  | wbox {h : ℕ} (Λ : InputContext P) (B : InputBlock P) {φ : Formula P}
      (hp : CalcDeriv m h ⟨B.toInputs, .form φ⟩) :
      CalcDeriv m (h + 1) ⟨(.block B) ::ₘ Λ, .form φ.box⟩
  /-- Rule $\Diamond^\bullet$ (`|\Delta| ≤ 1`). -/
  | bdiam {h : ℕ} {Γ Ω : Sequent P} {φ : Formula P} {D : Block P}
      (hAdd : AddBlock Γ D Ω) (hp : CalcDeriv m h (D.innerSequent.addInpForm φ)) :
      CalcDeriv m (h + 1) (Ω.addInpForm φ.diam)
  /-- Rule $\Diamond^\circ$. -/
  | wdiam {h : ℕ} {Λ : InputContext P} {φ : Formula P}
      (hp : CalcDeriv m h ⟨Λ, .block φ⟩) :
      CalcDeriv m (h + 1) ⟨Λ, .form φ.diam⟩

/-- Derivability with height at most `h` in mode `m`. -/
def CalcDerivLe (m : CalcMode) (h : ℕ) (Γ : Sequent P) : Prop :=
  ∃ h' ≤ h, CalcDeriv m h' Γ

theorem calcDerivLe_def (m : CalcMode) (h : ℕ) (Γ : Sequent P) :
    CalcDerivLe m h Γ ↔ ∃ h' ≤ h, CalcDeriv m h' Γ := by rfl

/-- Derivability (at some height) in mode `m`. -/
def CalcProves (m : CalcMode) (Γ : Sequent P) : Prop :=
  ∃ h : ℕ, CalcDeriv m h Γ

theorem calcProves_def (m : CalcMode) (Γ : Sequent P) :
    CalcProves m Γ ↔ ∃ h : ℕ, CalcDeriv m h Γ := by rfl

/-- Exact-height derivation in $\mathcal{C}_{\mathsf{IM}}$. -/
abbrev CIMDeriv (h : ℕ) (Γ : Sequent P) : Prop := CalcDeriv .cim h Γ
/-- Bounded-height derivation in $\mathcal{C}_{\mathsf{IM}}$. -/
abbrev CIMDerivLe (h : ℕ) (Γ : Sequent P) : Prop := CalcDerivLe .cim h Γ
/-- Derivability $\vdash_{\mathcal{C}_{\mathsf{IM}}} \Gamma$. -/
abbrev CIMProves (Γ : Sequent P) : Prop := CalcProves .cim Γ

/-- Exact-height derivation in $\mathcal{C}_{\mathsf{WM}}$. -/
abbrev CWMDeriv (h : ℕ) (Γ : Sequent P) : Prop := CalcDeriv .cwm h Γ
/-- Bounded-height derivation in $\mathcal{C}_{\mathsf{WM}}$. -/
abbrev CWMDerivLe (h : ℕ) (Γ : Sequent P) : Prop := CalcDerivLe .cwm h Γ
/-- Derivability $\vdash_{\mathcal{C}_{\mathsf{WM}}} \Gamma$. -/
abbrev CWMProves (Γ : Sequent P) : Prop := CalcProves .cwm Γ

theorem CalcDeriv.toLe {m : CalcMode} {h : ℕ} {Γ : Sequent P} (hd : CalcDeriv m h Γ) :
    CalcDerivLe m h Γ := ⟨h, le_rfl, hd⟩

theorem CalcDeriv.toProves {m : CalcMode} {h : ℕ} {Γ : Sequent P} (hd : CalcDeriv m h Γ) :
    CalcProves m Γ := ⟨h, hd⟩

theorem CalcDerivLe.mono {m : CalcMode} {h₁ h₂ : ℕ} {Γ : Sequent P} (hle : h₁ ≤ h₂)
    (hd : CalcDerivLe m h₁ Γ) : CalcDerivLe m h₂ Γ := by
  rcases hd with ⟨h', hh', hd'⟩; exact ⟨h', hh'.trans hle, hd'⟩

theorem CalcDerivLe.toProves {m : CalcMode} {h : ℕ} {Γ : Sequent P} (hd : CalcDerivLe m h Γ) :
    CalcProves m Γ := by
  rcases hd with ⟨h', _, hd'⟩; exact ⟨h', hd'⟩

theorem calcProves_iff_exists_le {m : CalcMode} {Γ : Sequent P} :
    CalcProves m Γ ↔ ∃ h, CalcDerivLe m h Γ :=
  ⟨fun ⟨h, hd⟩ ↦ ⟨h, hd.toLe⟩, fun ⟨_, hd⟩ ↦ hd.toProves⟩

/-! ### Proposition 3.9 (Generalized Identity) and Example 3.5 -/

/-- Proposition 3.9: $\Lambda, \varphi^\bullet, \varphi^\circ$ is derivable
in both $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$ for all $\Lambda$ and
$\varphi$. -/
theorem calcProves_gen_ax (m : CalcMode) (φ : Formula P) :
    ∀ Λ : InputContext P, CalcProves m ⟨(.form φ) ::ₘ Λ, .form φ⟩ := by
  induction φ with
  | var p => intro Λ; exact ⟨0, CalcDeriv.id Λ p⟩
  | bot => intro Λ; exact ⟨0, CalcDeriv.bbot ⟨Λ, .form .bot⟩⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro Λ
    obtain ⟨h₁, d₁⟩ := ih₁ ((.form φ₂) ::ₘ Λ)
    obtain ⟨h₂, d₂⟩ := ih₂ ((.form φ₁) ::ₘ Λ)
    have d₁' : CalcDeriv m (h₁ + 1) ⟨(.form (φ₁.and φ₂)) ::ₘ Λ, .form φ₁⟩ := by
      have hp : ((⟨Λ, .form φ₁⟩ : Sequent P).addInpForm φ₁).addInpForm φ₂ =
          ⟨(.form φ₁) ::ₘ (.form φ₂) ::ₘ Λ, .form φ₁⟩ :=
        Sequent.ext (Multiset.cons_swap (InputElem.form φ₂) (InputElem.form φ₁) Λ) rfl
      exact CalcDeriv.bland (Γ := ⟨Λ, .form φ₁⟩) (hp.symm ▸ d₁)
    have d₂' : CalcDeriv m (h₂ + 1) ⟨(.form (φ₁.and φ₂)) ::ₘ Λ, .form φ₂⟩ :=
      CalcDeriv.bland (Γ := ⟨Λ, .form φ₂⟩) d₂
    exact ⟨_, CalcDeriv.wland d₁' d₂'⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro Λ
    obtain ⟨h₁, d₁⟩ := ih₁ Λ
    obtain ⟨h₂, d₂⟩ := ih₂ Λ
    exact ⟨_, CalcDeriv.blor (Γ := ⟨Λ, .form (φ₁.or φ₂)⟩)
      (CalcDeriv.wlorL d₁) (CalcDeriv.wlorR d₂)⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro Λ
    obtain ⟨h₁, d₁⟩ := ih₁ ((.form (φ₁.imp φ₂)) ::ₘ Λ)
    obtain ⟨h₂, d₂⟩ := ih₂ ((.form φ₁) ::ₘ Λ)
    have d₁' : CalcDeriv m h₁ ⟨(.form (φ₁.imp φ₂)) ::ₘ (.form φ₁) ::ₘ Λ, .form φ₁⟩ := by
      have heq : (.form φ₁) ::ₘ (.form (φ₁.imp φ₂)) ::ₘ Λ =
          (.form (φ₁.imp φ₂)) ::ₘ (.form φ₁) ::ₘ Λ := Multiset.cons_swap _ _ _
      exact heq ▸ d₁
    have db : CalcDeriv m (max h₁ h₂ + 1) ⟨(.form (φ₁.imp φ₂)) ::ₘ (.form φ₁) ::ₘ Λ, .form φ₂⟩ := by
      have hctx : ((⟨(.form φ₁) ::ₘ Λ, .form φ₂⟩ : Sequent P).ctxOp m).inputs =
          (.form φ₁) ::ₘ Λ := by cases m <;> rfl
      exact CalcDeriv.bimp (Γ := ⟨(.form φ₁) ::ₘ Λ, .form φ₂⟩) (hctx.symm ▸ d₁') d₂
    have db' : CalcDeriv m (max h₁ h₂ + 1)
        ⟨(.form φ₁) ::ₘ (.form (φ₁.imp φ₂)) ::ₘ Λ, .form φ₂⟩ := by
      have heq : (.form (φ₁.imp φ₂)) ::ₘ (.form φ₁) ::ₘ Λ =
          (.form φ₁) ::ₘ (.form (φ₁.imp φ₂)) ::ₘ Λ := Multiset.cons_swap _ _ _
      exact heq ▸ db
    exact ⟨_, CalcDeriv.wimp db'⟩
  | box φ ih =>
    intro Λ
    obtain ⟨h, d⟩ := ih 0
    exact ⟨_, CalcDeriv.bbox (Γ := ⟨Λ, .form φ.box⟩) (CalcDeriv.wbox Λ (.inp φ) d)⟩
  | diam φ ih =>
    intro Λ
    obtain ⟨h, d⟩ := ih 0
    exact ⟨_, CalcDeriv.wdiam (CalcDeriv.bdiam (AddBlock.out Λ φ) d)⟩

/-- Proposition 3.9 specialized to $\mathcal{C}_{\mathsf{IM}}$. -/
theorem cimProves_gen_ax (Λ : InputContext P) (φ : Formula P) :
    CIMProves ⟨(.form φ) ::ₘ Λ, .form φ⟩ := calcProves_gen_ax .cim φ Λ

/-- Derivability of $\top^\circ$ in both $\mathcal{C}_{\mathsf{IM}}$ and
$\mathcal{C}_{\mathsf{WM}}$. -/
theorem calcProves_top (m : CalcMode) :
    CalcProves m (Sequent.ofOutForm (.top : Formula P)) := by
  rw [Formula.top_def, Formula.neg_def]
  exact ⟨1, CalcDeriv.wimp (CalcDeriv.bbot ⟨0, .form .bot⟩)⟩

/-- Example 3.5, part 1: derivation of $(\mathsf{I}_\Diamond)^\circ$ in
$\mathcal{C}_{\mathsf{IM}}$. -/
theorem cimProves_axIDiam (φ : Formula P) :
    CIMProves (Sequent.ofOutForm (axIDiam φ)) := by
  rw [axIDiam_def]
  obtain ⟨h₀, dtop⟩ := calcProves_top (P := P) .cim
  have dwbox : CIMDeriv (h₀ + 1)
      ⟨(.block .empty) ::ₘ {.form (Formula.top.box.imp φ.diam)}, .form Formula.top.box⟩ :=
    CalcDeriv.wbox {.form (Formula.top.box.imp φ.diam)} .empty dtop
  have dwbox' : CIMDeriv (h₀ + 1)
      ⟨(.form (Formula.top.box.imp φ.diam)) ::ₘ {.block .empty}, .form Formula.top.box⟩ := by
    have heq : (.block InputBlock.empty) ::ₘ ({.form (Formula.top.box.imp φ.diam)} :
        InputContext P) = (.form (Formula.top.box.imp φ.diam)) ::ₘ {.block .empty} :=
      Multiset.cons_swap _ _ _
    exact heq ▸ dwbox
  obtain ⟨h₁, dφ⟩ := cimProves_gen_ax 0 φ
  have dbdiam : CIMDeriv (h₁ + 1) ⟨{.form φ.diam}, .block φ⟩ :=
    CalcDeriv.bdiam (AddBlock.out 0 φ) dφ
  have dbimp : CIMDeriv (max (h₀ + 1) (h₁ + 1) + 1)
      ⟨{.form (Formula.top.box.imp φ.diam)}, .block φ⟩ :=
    CalcDeriv.bimp (Γ := ⟨0, .block φ⟩) dwbox' dbdiam
  exact ⟨_, CalcDeriv.wimp (CalcDeriv.wdiam dbimp)⟩

/-- Example 3.5, part 2: derivation of
$(((\Diamond \bot \to \bot) \to \bot) \to \Diamond \bot)^\circ$ in $\mathcal{C}_{\mathsf{IM}}$. -/
theorem cimProves_doubleNegDiamBot :
    CIMProves (Sequent.ofOutForm
      (((Formula.bot.diam.imp .bot).imp .bot).imp Formula.bot.diam : Formula P)) := by
  let χ : Formula P := (Formula.bot.diam.imp .bot).imp .bot
  have dbbot₀ : CIMDeriv 0 (Block.empty.innerSequent.addInpForm (.bot : Formula P)) :=
    CalcDeriv.bbot ⟨0, .none⟩
  have dbdiam : CIMDeriv 1
      (((⟨{.form χ}, .form .bot⟩ : Sequent P).addInpBlock .empty).addInpForm Formula.bot.diam) :=
    CalcDeriv.bdiam (AddBlock.inp ⟨{.form χ}, .form .bot⟩ .empty) dbbot₀
  have dwimp₁ : CIMDeriv 2
      ⟨(.block .empty) ::ₘ {.form χ}, .form (Formula.bot.diam.imp .bot)⟩ :=
    CalcDeriv.wimp dbdiam
  have dwimp₁' : CIMDeriv 2
      ⟨(.form χ) ::ₘ {.block .empty}, .form (Formula.bot.diam.imp .bot)⟩ := by
    have heq : (.block InputBlock.empty) ::ₘ ({.form χ} : InputContext P) =
        (.form χ) ::ₘ {.block .empty} := Multiset.cons_swap _ _ _
    exact heq ▸ dwimp₁
  have dbbot₁ : CIMDeriv 0 ((⟨0, .block .bot⟩ : Sequent P).addInpForm .bot) :=
    CalcDeriv.bbot ⟨0, .block .bot⟩
  have dbimp : CIMDeriv 3 ⟨{.form χ}, .block .bot⟩ :=
    CalcDeriv.bimp (Γ := ⟨0, .block .bot⟩) dwimp₁' dbbot₁
  exact ⟨5, CalcDeriv.wimp (CalcDeriv.wdiam dbimp)⟩

/-- Derivation of $(\mathsf{mnc})^\circ$ in both $\mathcal{C}_{\mathsf{IM}}$ and
$\mathcal{C}_{\mathsf{WM}}$. -/
theorem calcProves_axMnc (m : CalcMode) (φ : Formula P) :
    CalcProves m (Sequent.ofOutForm (axMnc φ)) := by
  rw [axMnc_def]
  obtain ⟨h₀, dφ⟩ := calcProves_gen_ax m φ {.form φ.neg}
  have dφ' : CalcDeriv m h₀ ⟨(.form (φ.imp .bot)) ::ₘ {.form φ}, .form φ⟩ := by
    rw [Formula.neg_def] at dφ
    have heq : (.form φ) ::ₘ ({.form (φ.imp .bot)} : InputContext P) =
        (.form (φ.imp .bot)) ::ₘ {.form φ} := Multiset.cons_swap _ _ _
    exact heq ▸ dφ
  have dneg : CalcDeriv m (max h₀ 0 + 1) ⟨(.form φ.neg) ::ₘ {.form φ}, .none⟩ := by
    rw [Formula.neg_def]
    have hctx : ((⟨{.form φ}, .none⟩ : Sequent P).ctxOp m).inputs = {.form φ} := by
      cases m <;> rfl
    exact CalcDeriv.bimp (Γ := ⟨{.form φ}, .none⟩) (hctx.symm ▸ dφ')
      (CalcDeriv.bbot ⟨{.form φ}, .none⟩)
  have dbdiam : CalcDeriv m ((max h₀ 0 + 1) + 1)
      ⟨(.form φ.neg.diam) ::ₘ {.block (.inp φ)}, .form .bot⟩ :=
    CalcDeriv.bdiam (AddBlock.inp ⟨0, .form .bot⟩ (.inp φ)) dneg
  have dbdiam' : CalcDeriv m ((max h₀ 0 + 1) + 1)
      ⟨(.block (.inp φ)) ::ₘ {.form φ.neg.diam}, .form .bot⟩ := by
    have heq : (.form φ.neg.diam) ::ₘ ({.block (.inp φ)} : InputContext P) =
        (.block (.inp φ)) ::ₘ {.form φ.neg.diam} := Multiset.cons_swap _ _ _
    exact heq ▸ dbdiam
  have dbbox : CalcDeriv m (((max h₀ 0 + 1) + 1) + 1)
      ⟨(.form φ.box) ::ₘ {.form φ.neg.diam}, .form .bot⟩ :=
    CalcDeriv.bbox (Γ := ⟨{.form φ.neg.diam}, .form .bot⟩) dbdiam'
  have dbbox' : CalcDeriv m (((max h₀ 0 + 1) + 1) + 1)
      (((⟨0, .form .bot⟩ : Sequent P).addInpForm φ.box).addInpForm φ.neg.diam) := by
    have heq : (⟨(.form φ.box) ::ₘ {.form φ.neg.diam}, .form .bot⟩ : Sequent P) =
        ((⟨0, .form .bot⟩ : Sequent P).addInpForm φ.box).addInpForm φ.neg.diam :=
      Sequent.ext (Multiset.cons_swap (InputElem.form φ.box) (InputElem.form φ.neg.diam) 0) rfl
    exact heq ▸ dbbox
  exact ⟨_, CalcDeriv.wimp (CalcDeriv.bland dbbox')⟩

/-! ### Proposition 3.7 and Theorem 3.8 (Soundness of $\mathcal{C}_{\mathsf{IM}}$ and
$\mathcal{C}_{\mathsf{WM}}$) -/

/-- Axiom set corresponding to a calculus mode (`imAxioms` for `.cim`, `wmAxioms` for `.cwm`). -/
@[expose] def CalcMode.axioms (m : CalcMode) : Set (Formula P) :=
  match m with
  | .cim => imAxioms
  | .cwm => wmAxioms

@[simp] theorem CalcMode.axioms_cim : CalcMode.axioms .cim = (imAxioms : Set (Formula P)) := by rfl
@[simp] theorem CalcMode.axioms_cwm : CalcMode.axioms .cwm = (wmAxioms : Set (Formula P)) := by rfl

theorem CalcMode.wmAxioms_subset (m : CalcMode) :
    (wmAxioms : Set (Formula P)) ⊆ m.axioms := by
  cases m
  · exact wmAxioms_subset_imAxioms
  · exact Set.Subset.rfl

private theorem inputsFint_cons_mp {E : Set (Formula P)} (x : InputElem P) (Λ : InputContext P) :
    HilbertProv E ((Sequent.inputsFint (x ::ₘ Λ)).imp (x.fint.and (Sequent.inputsFint Λ))) := by
  rw [Sequent.inputsFint_def, Sequent.inputsFint_def, Multiset.map_cons]
  exact HilbertProv.multisetBigAnd_cons_mp x.fint (Λ.map InputElem.fint)

private theorem inputsFint_cons_mpr {E : Set (Formula P)} (x : InputElem P) (Λ : InputContext P) :
    HilbertProv E ((x.fint.and (Sequent.inputsFint Λ)).imp (Sequent.inputsFint (x ::ₘ Λ))) := by
  rw [Sequent.inputsFint_def, Sequent.inputsFint_def, Multiset.map_cons]
  exact HilbertProv.multisetBigAnd_cons_mpr x.fint (Λ.map InputElem.fint)

private theorem fint_of_imp_cons {E : Set (Formula P)} {x : InputElem P} {Λ : InputContext P}
    {π : Formula P} (h : HilbertProv E ((x.fint.and (Sequent.inputsFint Λ)).imp π)) :
    HilbertProv E ((Sequent.inputsFint (x ::ₘ Λ)).imp π) :=
  HilbertProv.imp_trans (inputsFint_cons_mp x Λ) h

private theorem imp_cons_of_fint {E : Set (Formula P)} {x : InputElem P} {Λ : InputContext P}
    {π : Formula P} (h : HilbertProv E ((Sequent.inputsFint (x ::ₘ Λ)).imp π)) :
    HilbertProv E ((x.fint.and (Sequent.inputsFint Λ)).imp π) :=
  HilbertProv.imp_trans (inputsFint_cons_mpr x Λ) h

/-- Proposition 3.7 and Section 3.3 soundness: every derivation in
`CalcDeriv m h Γ` yields a Hilbert derivation of `Γ.fint` over `m.axioms`. -/
theorem calcDeriv_sound (m : CalcMode) {h : ℕ} {Γ : Sequent P} (hd : CalcDeriv m h Γ) :
    HilbertProv m.axioms Γ.fint := by
  induction hd with
  | bbot Γ =>
    rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output]
    exact fint_of_imp_cons (HilbertProv.imp_trans
      (HilbertProv.axAndElimL _ _) (HilbertProv.axEfq _))
  | id Λ p =>
    rw [Sequent.fint_def, OutputPart.fint_form]
    exact fint_of_imp_cons (HilbertProv.axAndElimL _ _)
  | @bland _ Γ φ ψ _ ih =>
    rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output] at ih ⊢
    rw [Sequent.addInpForm_inputs, Sequent.addInpForm_output] at ih
    have h1 := imp_cons_of_fint ih
    have h2 : HilbertProv m.axioms
        (((φ.and ψ).and (Sequent.inputsFint Γ.inputs)).imp Γ.output.fint) :=
      HilbertProv.imp_trans
        (HilbertProv.and_imp_and (HilbertProv.and_comm φ ψ) (HilbertProv.imp_refl _))
        (HilbertProv.imp_trans (HilbertProv.and_assoc_mp _ _ _)
          (HilbertProv.imp_trans (HilbertProv.and_imp_and (HilbertProv.imp_refl _)
            (inputsFint_cons_mpr (.form φ) Γ.inputs)) h1))
    exact fint_of_imp_cons h2
  | wland _ _ ih₁ ih₂ =>
    rw [Sequent.fint_def, OutputPart.fint_form] at ih₁ ih₂ ⊢
    exact HilbertProv.and_intro_imp ih₁ ih₂
  | blor _ _ ih₁ ih₂ =>
    rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output] at ih₁ ih₂ ⊢
    have c₁ := HilbertProv.curry (imp_cons_of_fint ih₁)
    have c₂ := HilbertProv.curry (imp_cons_of_fint ih₂)
    exact fint_of_imp_cons (HilbertProv.uncurry (((HilbertProv.axOrElim _ _ _).mp c₁).mp c₂))
  | wlorL _ ih =>
    rw [Sequent.fint_def, OutputPart.fint_form] at ih ⊢
    exact HilbertProv.imp_trans ih (HilbertProv.axOrIntroL _ _)
  | wlorR _ ih =>
    rw [Sequent.fint_def, OutputPart.fint_form] at ih ⊢
    exact HilbertProv.imp_trans ih (HilbertProv.axOrIntroR _ _)
  | @bimp _ _ Γ φ ψ _ _ ih₁ ih₂ =>
    rw [Sequent.fint_def, OutputPart.fint_form] at ih₁
    rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output] at ih₂ ⊢
    have hψ : HilbertProv m.axioms ((Sequent.inputsFint Γ.inputs).imp (ψ.imp Γ.output.fint)) :=
      HilbertProv.imp_swap (HilbertProv.curry (imp_cons_of_fint ih₂))
    cases m with
    | cwm =>
      rw [Sequent.ctxOp_cwm, Sequent.thin_inputs] at ih₁
      have hφ : HilbertProv (CalcMode.cwm.axioms)
          (((φ.imp ψ).and (Sequent.inputsFint Γ.inputs)).imp φ) := imp_cons_of_fint ih₁
      have hmid : HilbertProv (CalcMode.cwm.axioms)
          (((φ.imp ψ).and (Sequent.inputsFint Γ.inputs)).imp ψ) :=
        ((HilbertProv.axS_ipl _ φ ψ).mp (HilbertProv.axAndElimL _ _)).mp hφ
      have hend : HilbertProv (CalcMode.cwm.axioms)
          (((φ.imp ψ).and (Sequent.inputsFint Γ.inputs)).imp (ψ.imp Γ.output.fint)) :=
        HilbertProv.imp_trans (HilbertProv.axAndElimR _ _) hψ
      exact fint_of_imp_cons (((HilbertProv.axS_ipl _ ψ _).mp hend).mp hmid)
    | cim =>
      rw [Sequent.ctxOp_cim] at ih₁
      rcases Γ with ⟨Λ, _ | χ | χ⟩
      · rw [Sequent.prune_mk_none] at ih₁
        have hφ := imp_cons_of_fint ih₁
        have hmid := ((HilbertProv.axS_ipl _ φ ψ).mp (HilbertProv.axAndElimL _ _)).mp hφ
        have hend := HilbertProv.imp_trans (HilbertProv.axAndElimR (φ.imp ψ) _) hψ
        exact fint_of_imp_cons (((HilbertProv.axS_ipl _ ψ _).mp hend).mp hmid)
      · rw [Sequent.prune_mk_form] at ih₁
        have hφ := imp_cons_of_fint ih₁
        have hmid := ((HilbertProv.axS_ipl _ φ ψ).mp (HilbertProv.axAndElimL _ _)).mp hφ
        have hend := HilbertProv.imp_trans (HilbertProv.axAndElimR (φ.imp ψ) _) hψ
        exact fint_of_imp_cons (((HilbertProv.axS_ipl _ ψ _).mp hend).mp hmid)
      · rw [Sequent.prune_mk_block] at ih₁
        rw [OutputPart.fint_block] at hψ ⊢
        have h1 := imp_cons_of_fint ih₁
        have h2 : HilbertProv imAxioms
            ((((φ.imp ψ).and (Sequent.inputsFint Λ)).and Formula.top.box).imp φ) :=
          HilbertProv.imp_trans (HilbertProv.and_assoc_mp _ _ _)
            (HilbertProv.imp_trans (HilbertProv.and_imp_and (HilbertProv.imp_refl _)
              (HilbertProv.imp_trans (HilbertProv.and_comm _ _)
                (inputsFint_cons_mpr (.block .empty) Λ))) h1)
        have hmid : HilbertProv imAxioms
            ((((φ.imp ψ).and (Sequent.inputsFint Λ)).and Formula.top.box).imp ψ) :=
          ((HilbertProv.axS_ipl _ φ ψ).mp
            (HilbertProv.imp_trans (HilbertProv.axAndElimL _ _)
              (HilbertProv.axAndElimL _ _))).mp h2
        have hend : HilbertProv imAxioms
            ((((φ.imp ψ).and (Sequent.inputsFint Λ)).and Formula.top.box).imp (ψ.imp χ.diam)) :=
          HilbertProv.imp_trans (HilbertProv.axAndElimL _ _)
            (HilbertProv.imp_trans (HilbertProv.axAndElimR _ _) hψ)
        have hboxImp : HilbertProv imAxioms
            (((φ.imp ψ).and (Sequent.inputsFint Λ)).imp (Formula.top.box.imp χ.diam)) :=
          HilbertProv.curry (((HilbertProv.axS_ipl _ ψ χ.diam).mp hend).mp hmid)
        have hax : HilbertProv imAxioms ((Formula.top.box.imp χ.diam).imp χ.diam) := by
          rw [← axIDiam_def]; exact HilbertProv.ax (axIDiam_mem_imAxioms χ)
        exact fint_of_imp_cons (HilbertProv.imp_trans hboxImp hax)
  | wimp _ ih =>
    rw [Sequent.fint_def, OutputPart.fint_form] at ih ⊢
    exact HilbertProv.imp_swap (HilbertProv.curry (imp_cons_of_fint ih))
  | bbox _ ih =>
    simpa [Sequent.fint_def, Sequent.inputsFint_def] using ih
  | @wbox _ Λ B φ hp ih =>
    rw [Sequent.fint_def, OutputPart.fint_form] at ih ⊢
    cases B with
    | empty =>
      rw [InputBlock.toInputs_empty, Sequent.inputsFint_zero] at ih
      exact fint_of_imp_cons (HilbertProv.imp_trans
        (HilbertProv.axAndElimL _ _) (HilbertProv.monBox ih))
    | inp ψ =>
      dsimp only at ih
      rw [InputBlock.toInputs_inp, ← Multiset.cons_zero] at ih
      have ih' := imp_cons_of_fint ih
      rw [InputElem.fint_form, Sequent.inputsFint_zero] at ih'
      have hψφ : HilbertProv m.axioms (ψ.imp φ) :=
        HilbertProv.imp_trans
          (HilbertProv.and_intro_imp (HilbertProv.imp_refl ψ) (HilbertProv.imp_top ψ)) ih'
      exact fint_of_imp_cons (HilbertProv.imp_trans
        (HilbertProv.axAndElimL _ _) (HilbertProv.monBox hψφ))
  | @bdiam _ Γ Ω φ D hAdd hp ih =>
    cases hAdd with
    | inp Γ B =>
      cases B with
      | empty =>
        rw [InputBlock.toBlock_empty, Block.innerSequent_empty, Sequent.fint_def,
          Sequent.addInpForm_inputs, Sequent.addInpForm_output, OutputPart.fint_none] at ih
        have hφtop : HilbertProv m.axioms ((φ.and Formula.top).imp .bot) := by
          have ih' := imp_cons_of_fint ih
          simpa [Sequent.inputsFint_zero] using ih'
        have hstr : HilbertProv m.axioms ((φ.diam.and Formula.top.box).imp .bot) :=
          HilbertProv.imp_trans (HilbertProv.and_comm _ _)
            (HilbertProv.str m.wmAxioms_subset
              (HilbertProv.imp_trans (HilbertProv.and_comm _ _) hφtop))
        rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output,
          Sequent.addInpBlock_inputs, Sequent.addInpBlock_output]
        exact fint_of_imp_cons (HilbertProv.imp_trans
          (HilbertProv.and_imp_and (HilbertProv.imp_refl _)
            (inputsFint_cons_mp (.block .empty) Γ.inputs))
          (HilbertProv.imp_trans (HilbertProv.and_assoc_mpr _ _ _)
            (HilbertProv.imp_trans (HilbertProv.axAndElimL _ _)
              (HilbertProv.imp_trans hstr (HilbertProv.axEfq _)))))
      | inp ψ =>
        rw [InputBlock.toBlock_inp, Block.innerSequent_inp, Sequent.fint_def,
          Sequent.addInpForm_inputs, Sequent.addInpForm_output, OutputPart.fint_none] at ih
        have hcons0 : HilbertProv m.axioms
            ((ψ.and Formula.top).imp (Sequent.inputsFint {.form ψ})) := by
          have hc := inputsFint_cons_mpr (E := m.axioms) (.form ψ) 0
          simpa [Sequent.inputsFint_zero] using hc
        have hφψ : HilbertProv m.axioms ((φ.and ψ).imp .bot) :=
          HilbertProv.imp_trans
            (HilbertProv.and_imp_and (HilbertProv.imp_refl φ)
              (HilbertProv.imp_trans
                (HilbertProv.and_intro_imp (HilbertProv.imp_refl ψ) (HilbertProv.imp_top ψ))
                hcons0))
            (imp_cons_of_fint ih)
        have hstr : HilbertProv m.axioms ((φ.diam.and ψ.box).imp .bot) :=
          HilbertProv.imp_trans (HilbertProv.and_comm _ _)
            (HilbertProv.str m.wmAxioms_subset
              (HilbertProv.imp_trans (HilbertProv.and_comm _ _) hφψ))
        rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output,
          Sequent.addInpBlock_inputs, Sequent.addInpBlock_output]
        exact fint_of_imp_cons (HilbertProv.imp_trans
          (HilbertProv.and_imp_and (HilbertProv.imp_refl _)
            (inputsFint_cons_mp (.block (.inp ψ)) Γ.inputs))
          (HilbertProv.imp_trans (HilbertProv.and_assoc_mpr _ _ _)
            (HilbertProv.imp_trans (HilbertProv.axAndElimL _ _)
              (HilbertProv.imp_trans hstr (HilbertProv.axEfq _)))))
    | out Λ ψ =>
      rw [Block.innerSequent_out, Sequent.fint_def, Sequent.addInpForm_inputs,
        Sequent.addInpForm_output, OutputPart.fint_form] at ih
      have ih' := imp_cons_of_fint ih
      rw [InputElem.fint_form, Sequent.inputsFint_zero] at ih'
      have hφψ : HilbertProv m.axioms (φ.imp ψ) :=
        HilbertProv.imp_trans
          (HilbertProv.and_intro_imp (HilbertProv.imp_refl φ) (HilbertProv.imp_top φ)) ih'
      rw [Sequent.fint_def, Sequent.addInpForm_inputs, Sequent.addInpForm_output,
        OutputPart.fint_block]
      exact fint_of_imp_cons (HilbertProv.imp_trans
        (HilbertProv.axAndElimL _ _) (HilbertProv.monDiam hφψ))
  | wdiam _ ih =>
    simpa [Sequent.fint_def] using ih

/-- Theorem 3.8 (Soundness of $\mathcal{C}_{\mathsf{IM}}$): if $\vdash_{\mathcal{C}_{\mathsf{IM}}}
\Gamma$, then $\vdash_{\mathsf{IM}} i(\Gamma)$. -/
theorem cimProves_sound {Γ : Sequent P} (h : CIMProves Γ) : IMProves Γ.fint := by
  rcases h with ⟨k, hd⟩
  exact (imProves_def Γ.fint).mpr (calcDeriv_sound .cim hd)

/-- Soundness of $\mathcal{C}_{\mathsf{IM}}$ specialized to output formulas $\varphi^\circ$. -/
theorem cimProves_ofOutForm_sound {φ : Formula P} (h : CIMProves (Sequent.ofOutForm φ)) :
    IMProves φ := by
  have hs := (imProves_def _).mp (cimProves_sound h)
  rw [Sequent.fint_def, Sequent.ofOutForm_inputs, Sequent.ofOutForm_output,
    Sequent.inputsFint_zero, OutputPart.fint_form] at hs
  exact (imProves_def φ).mpr (HilbertProv.of_top_imp hs)

/-- Soundness of $\mathcal{C}_{\mathsf{WM}}$ (Section 3.3): if $\vdash_{\mathcal{C}_{\mathsf{WM}}}
\Gamma$, then $\vdash_{\mathsf{WM}} i(\Gamma)$. -/
theorem cwmProves_sound {Γ : Sequent P} (h : CWMProves Γ) : WMProves Γ.fint := by
  rcases h with ⟨k, hd⟩
  exact (wmProves_def Γ.fint).mpr (calcDeriv_sound .cwm hd)

/-- Soundness of $\mathcal{C}_{\mathsf{WM}}$ specialized to output formulas $\varphi^\circ$. -/
theorem cwmProves_ofOutForm_sound {φ : Formula P} (h : CWMProves (Sequent.ofOutForm φ)) :
    WMProves φ := by
  have hs := (wmProves_def _).mp (cwmProves_sound h)
  rw [Sequent.fint_def, Sequent.ofOutForm_inputs, Sequent.ofOutForm_output,
    Sequent.inputsFint_zero, OutputPart.fint_form] at hs
  exact (wmProves_def φ).mpr (HilbertProv.of_top_imp hs)

end SequentOperations

end Papers.arxiv_2606_31870

end

