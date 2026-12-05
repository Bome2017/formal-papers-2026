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

public import Papers.arxiv_2606_31870.SequentDefs
public import Papers.arxiv_2606_31870.Semantics

/-!
# The Multiset-Block Sequent Calculus $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$

Formalization of Section 4.2 of Dalmonte and de Groot
(`arXiv:2606.31870`): multiset-block sequents, output pruning, formula interpretation,
$\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ (`CIMKDeriv`), generalized identity, Example 4.9,
soundness (Proposition 4.10), height-preserving weakening (`bwk`, `wwk`, `iwk`), and
height-preserving invertibility of $\mathsf{k}$ on input blocks together with the Erratum 2
counterexample on output blocks (Proposition 4.11).

## Main declarations

- `Papers.arxiv_2606_31870.KInputBlock`, `Papers.arxiv_2606_31870.KOutBlock`,
  `Papers.arxiv_2606_31870.KBlock`, `Papers.arxiv_2606_31870.KInputElem`,
  `Papers.arxiv_2606_31870.KInputContext`, `Papers.arxiv_2606_31870.KOutputPart`,
  `Papers.arxiv_2606_31870.KSequent`, `Papers.arxiv_2606_31870.KSequent.fint`,
  `Papers.arxiv_2606_31870.KSequent.prune`, `Papers.arxiv_2606_31870.KAddBlock`,
  `Papers.arxiv_2606_31870.KMergeBlocks`: multiset-block sequents and interpretations.
- `Papers.arxiv_2606_31870.CIMKDeriv`, `Papers.arxiv_2606_31870.CIMKDerivLe`,
  `Papers.arxiv_2606_31870.CIMKProves`: calculus $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$.
- `Papers.arxiv_2606_31870.cimkProves_gen_ax`, `Papers.arxiv_2606_31870.cimkProves_axKBox`,
  `Papers.arxiv_2606_31870.cimkProves_axKDiam`, `Papers.arxiv_2606_31870.cimkProves_axK`,
  `Papers.arxiv_2606_31870.cimkDeriv_sound`, `Papers.arxiv_2606_31870.cimkProves_sound`,
  `Papers.arxiv_2606_31870.cimkProves_ofOutForm_sound`: Example 4.9 and Proposition 4.10.
- `Papers.arxiv_2606_31870.cimkDerivLe_bwk`, `Papers.arxiv_2606_31870.cimkDerivLe_wwk`,
  `Papers.arxiv_2606_31870.cimkDerivLe_iwk_inp`,
  `Papers.arxiv_2606_31870.cimkDerivLe_iwk_out`: weakening rules `bwk`, `wwk`, `iwk`.
- `Papers.arxiv_2606_31870.erratum2Counterexample`, `Papers.arxiv_2606_31870.erratum2Premise`,
  `Papers.arxiv_2606_31870.cimkProves_erratum2Counterexample`,
  `Papers.arxiv_2606_31870.not_cimkProves_erratum2Premise`,
  `Papers.arxiv_2606_31870.cimkDerivLe_inv_rulek_inp`: Proposition 4.11 and counterexample.

## Source correspondence

- `calculus_IM_revision.tex` (Section 4.2 `\label{subsec:CIMK}`, lines 2096--2253): all
  declarations in this
  module.

## Formalization Notes

- Proposition 4.11 (`\label{prop:k-hp-adm}`, lines 2241--2243) states that $\mathsf{k}$ is
  height-preserving invertible for all blocks $\{\Delta\}, \{\Sigma\}$. This fails when one block
  is an output block (`erratum2Counterexample` vs. `erratum2Premise`). It holds whenever both blocks
  are input blocks (`cimkDerivLe_inv_rulek_inp`).
-/

public section

namespace Papers.arxiv_2606_31870

universe u v

/-! ### Multiset-Block Sequents and Formula Interpretation -/

/-- Input block $\{\varphi_1^\bullet, \dots, \varphi_k^\bullet\}$ as a finite multiset. -/
abbrev KInputBlock (P : Type u) : Type u := Multiset (Formula P)

/-- Output block $\{\varphi_1^\bullet, \dots, \varphi_k^\bullet, \psi^\circ\}$. -/
@[ext] structure KOutBlock (P : Type u) : Type u where
  /-- Multiset of input formulas inside the output block. -/ inps : Multiset (Formula P)
  /-- Single output formula inside the output block. -/ out : Formula P
  deriving DecidableEq

/-- A general multiset block $\mathcal{B} = \{\Delta\}$, either input or output. -/
inductive KBlock (P : Type u) : Type u where
  /-- Input block $\{\Delta^\bullet\}$. -/ | inp (Δ : KInputBlock P)
  /-- Output block $\{\Theta^\bullet, \psi^\circ\}$. -/ | out (B : KOutBlock P)
  deriving DecidableEq

/-- An element of an input context $\Lambda$ in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
inductive KInputElem (P : Type u) : Type u where
  /-- Input formula $\varphi^\bullet$. -/ | form (φ : Formula P)
  /-- Input block $\{\Delta^\bullet\}$. -/ | block (Δ : KInputBlock P)
  deriving DecidableEq

/-- Multiset input context $\Lambda$ in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
abbrev KInputContext (P : Type u) : Type u := Multiset (KInputElem P)

/-- Single-succedent output component $\Pi ::= \emptyset \mid \varphi^\circ \mid
\{\Theta^\bullet, \psi^\circ\}$. -/
inductive KOutputPart (P : Type u) : Type u where
  /-- Empty output component $\emptyset$. -/ | none
  /-- Top-level output formula $\varphi^\circ$. -/ | form (φ : Formula P)
  /-- Output block $\{\Theta^\bullet, \psi^\circ\}$. -/ | block (B : KOutBlock P)
  deriving DecidableEq

/-- Single-succedent sequent $\Gamma = (\Lambda, \Pi)$ for
$\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
@[ext] structure KSequent (P : Type u) : Type u where
  /-- Multiset of input formulas and input blocks $\Lambda$. -/ inputs : KInputContext P
  /-- At-most-one output component $\Pi$. -/ output : KOutputPart P
  deriving DecidableEq

section KSequentOps

variable {P : Type u}

namespace KInputBlock
/-- Converts an input block `Δ` into an input context of formulas. -/
@[expose] def toInputs (Δ : KInputBlock P) : KInputContext P := Δ.map .form
@[simp] theorem toInputs_zero : (0 : KInputBlock P).toInputs = 0 := by rfl
@[simp] theorem toInputs_cons (φ : Formula P) (Δ : KInputBlock P) :
    toInputs (φ ::ₘ Δ) = (.form φ) ::ₘ Δ.toInputs := by simp [toInputs]
@[simp] theorem toInputs_add (Δ Θ : KInputBlock P) :
    toInputs (Δ + Θ) = Δ.toInputs + Θ.toInputs := by simp [toInputs]
/-- Formula interpretation $i^\flat(\{\Delta^\bullet\}) = \Box(\bigwedge \Delta)$. -/
noncomputable def fint (Δ : KInputBlock P) : Formula P := (Formula.multisetBigAnd Δ).box
theorem fint_def (Δ : KInputBlock P) : fint Δ = (Formula.multisetBigAnd Δ).box := by rfl
@[simp] theorem fint_zero : fint (0 : KInputBlock P) = Formula.top.box := by simp [fint_def]
end KInputBlock

namespace KOutBlock
/-- Unwraps an output block $\{\Theta^\bullet, \psi^\circ\}$ into $(\Theta^\bullet, \psi^\circ)$. -/
@[expose] def toSequent (B : KOutBlock P) : KSequent P := ⟨B.inps.map .form, .form B.out⟩
/-- Formula interpretation $i^\flat(\{\Theta^\bullet, \psi^\circ\}) =
\Diamond(\bigwedge \Theta \to \psi)$. -/
noncomputable def fint (B : KOutBlock P) : Formula P :=
  ((Formula.multisetBigAnd B.inps).imp B.out).diam
theorem fint_def (B : KOutBlock P) :
    fint B = ((Formula.multisetBigAnd B.inps).imp B.out).diam := by rfl
end KOutBlock

namespace KBlock
/-- Unwraps a block $\{\Delta\}$ into a sequent $\Delta$. -/
@[expose] def innerSequent : KBlock P → KSequent P
  | .inp Δ => ⟨Δ.toInputs, .none⟩ | .out B => B.toSequent
/-- Formula interpretation $i^\flat(\mathcal{B})$ of a general multiset block. -/
noncomputable def fint : KBlock P → Formula P | .inp Δ => Δ.fint | .out B => B.fint
@[simp] theorem fint_inp (Δ : KInputBlock P) : (inp Δ).fint = Δ.fint := by rfl
@[simp] theorem fint_out (B : KOutBlock P) : (out B).fint = B.fint := by rfl
end KBlock

namespace KInputElem
/-- Formula interpretation $i^\flat(x)$ of an input element. -/
noncomputable def fint : KInputElem P → Formula P | .form φ => φ | .block Δ => Δ.fint
@[simp] theorem fint_form (φ : Formula P) : (form φ).fint = φ := by rfl
@[simp] theorem fint_block (Δ : KInputBlock P) : (block Δ).fint = Δ.fint := by rfl
end KInputElem

namespace KOutputPart
/-- Formula interpretation $i^\flat(\Pi)$ of an output component. -/
noncomputable def fint : KOutputPart P → Formula P
  | .none => .bot | .form φ => φ | .block B => B.fint
@[simp] theorem fint_none : (.none : KOutputPart P).fint = .bot := by rfl
@[simp] theorem fint_form (φ : Formula P) : (form φ).fint = φ := by rfl
@[simp] theorem fint_block (B : KOutBlock P) : (block B).fint = B.fint := by rfl
end KOutputPart

namespace KSequent
/-- Sequent consisting of a single output formula $\varphi^\circ$. -/
@[expose] def ofOutForm (φ : Formula P) : KSequent P := ⟨0, .form φ⟩
/-- Adds an input element `x` to sequent `Γ`. -/
@[expose] def addInput (x : KInputElem P) (Γ : KSequent P) : KSequent P :=
  ⟨x ::ₘ Γ.inputs, Γ.output⟩
/-- Adds an input formula $\varphi^\bullet$ to `Γ`. -/
@[expose] def addInpForm (φ : Formula P) (Γ : KSequent P) : KSequent P := Γ.addInput (.form φ)
/-- Adds an input block $\{\Delta^\bullet\}$ to `Γ`. -/
@[expose] def addInpBlock (Δ : KInputBlock P) (Γ : KSequent P) : KSequent P :=
  Γ.addInput (.block Δ)
/-- Prepends a multiset of input elements `Λ` to `Γ`. -/
@[expose] def prependInputs (Λ : KInputContext P) (Γ : KSequent P) : KSequent P :=
  ⟨Λ + Γ.inputs, Γ.output⟩
@[simp] theorem addInput_inputs (x : KInputElem P) (Γ : KSequent P) :
    (Γ.addInput x).inputs = x ::ₘ Γ.inputs := by rfl
@[simp] theorem addInput_output (x : KInputElem P) (Γ : KSequent P) :
    (Γ.addInput x).output = Γ.output := by rfl
@[simp] theorem addInpForm_inputs (φ : Formula P) (Γ : KSequent P) :
    (Γ.addInpForm φ).inputs = (.form φ) ::ₘ Γ.inputs := by rfl
@[simp] theorem addInpForm_output (φ : Formula P) (Γ : KSequent P) :
    (Γ.addInpForm φ).output = Γ.output := by rfl
@[simp] theorem addInpBlock_inputs (Δ : KInputBlock P) (Γ : KSequent P) :
    (Γ.addInpBlock Δ).inputs = (.block Δ) ::ₘ Γ.inputs := by rfl
@[simp] theorem addInpBlock_output (Δ : KInputBlock P) (Γ : KSequent P) :
    (Γ.addInpBlock Δ).output = Γ.output := by rfl
@[simp] theorem prependInputs_inputs (Λ : KInputContext P) (Γ : KSequent P) :
    (Γ.prependInputs Λ).inputs = Λ + Γ.inputs := by rfl
@[simp] theorem prependInputs_output (Λ : KInputContext P) (Γ : KSequent P) :
    (Γ.prependInputs Λ).output = Γ.output := by rfl
@[simp] theorem prependInputs_zero (Γ : KSequent P) : Γ.prependInputs 0 = Γ := by ext1 <;> simp
theorem addInput_comm (x y : KInputElem P) (Γ : KSequent P) :
    (Γ.addInput x).addInput y = (Γ.addInput y).addInput x :=
  KSequent.ext (Multiset.cons_swap y x Γ.inputs) rfl
/-- Output pruning $\Gamma^\downarrow$ for $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
@[expose] def prune (Γ : KSequent P) : KSequent P :=
  match Γ.output with
  | .none | .form _ => ⟨Γ.inputs, .none⟩ | .block _ => ⟨(.block 0) ::ₘ Γ.inputs, .none⟩
@[simp] theorem prune_output (Γ : KSequent P) : Γ.prune.output = .none := by
  cases h : Γ.output <;> simp [prune, h]
@[simp] theorem prune_mk_none (Λ : KInputContext P) :
    (⟨Λ, .none⟩ : KSequent P).prune = ⟨Λ, .none⟩ := by rfl
@[simp] theorem prune_mk_form (Λ : KInputContext P) (φ : Formula P) :
    (⟨Λ, .form φ⟩ : KSequent P).prune = ⟨Λ, .none⟩ := by rfl
@[simp] theorem prune_mk_block (Λ : KInputContext P) (B : KOutBlock P) :
    (⟨Λ, .block B⟩ : KSequent P).prune = ⟨(.block 0) ::ₘ Λ, .none⟩ := by rfl
theorem prune_addInput (x : KInputElem P) (Γ : KSequent P) :
    (Γ.addInput x).prune = Γ.prune.addInput x := by
  rcases Γ with ⟨Λ, _ | φ | B⟩ <;> simp [addInput, prune, Multiset.cons_swap]
/-- Predicate asserting that `Γ` contains at least one block (input or output). -/
def HasBlock (Γ : KSequent P) : Prop :=
  (∃ Δ : KInputBlock P, .block Δ ∈ Γ.inputs) ∨ ∃ B : KOutBlock P, Γ.output = .block B
theorem hasBlock_iff (Γ : KSequent P) : Γ.HasBlock ↔
    (∃ Δ : KInputBlock P, .block Δ ∈ Γ.inputs) ∨ ∃ B : KOutBlock P, Γ.output = .block B := by rfl
/-- Formula interpretation of an input context `Λ`. -/
noncomputable def inputsFint (Λ : KInputContext P) : Formula P :=
  Formula.multisetBigAnd (Λ.map KInputElem.fint)
theorem inputsFint_def (Λ : KInputContext P) :
    inputsFint Λ = Formula.multisetBigAnd (Λ.map KInputElem.fint) := by rfl
@[simp] theorem inputsFint_zero : inputsFint (0 : KInputContext P) = Formula.top := by
  simp [inputsFint_def]
/-- Formula interpretation $i(\Gamma)$ of a sequent in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$.
-/
noncomputable def fint (Γ : KSequent P) : Formula P := (inputsFint Γ.inputs).imp Γ.output.fint
theorem fint_def (Γ : KSequent P) : Γ.fint = (inputsFint Γ.inputs).imp Γ.output.fint := by rfl
end KSequent

/-- Adjoining a general multiset block `B` to sequent `Γ` to yield `Ω`. -/
inductive KAddBlock : KSequent P → KBlock P → KSequent P → Prop where
  /-- Adjoining an input block `{Δ•}` to `Γ`. -/
  | inp (Γ : KSequent P) (Δ : KInputBlock P) : KAddBlock Γ (.inp Δ) (Γ.addInpBlock Δ)
  /-- Adjoining an output block `{Θ•, ψ∘}` to `⟨Λ, .none⟩`. -/
  | out (Λ : KInputContext P) (B : KOutBlock P) : KAddBlock ⟨Λ, .none⟩ (.out B) ⟨Λ, .block B⟩

/-- Block merging relation `KMergeBlocks B₁ B₂ Bm` for rule $\mathsf{k}$. -/
inductive KMergeBlocks : KBlock P → KBlock P → KBlock P → Prop where
  /-- Merging two input blocks. -/
  | inp_inp (Δ Θ : KInputBlock P) : KMergeBlocks (.inp Δ) (.inp Θ) (.inp (Δ + Θ))
  /-- Merging input block with output block. -/
  | inp_out (Δ : KInputBlock P) (B : KOutBlock P) :
      KMergeBlocks (.inp Δ) (.out B) (.out ⟨Δ + B.inps, B.out⟩)
  /-- Merging output block with input block. -/
  | out_inp (B : KOutBlock P) (Θ : KInputBlock P) :
      KMergeBlocks (.out B) (.inp Θ) (.out ⟨B.inps + Θ, B.out⟩)

end KSequentOps

/-! ### The Calculus $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ -/

/-- Exact-height derivation `CIMKDeriv h Γ` in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
inductive CIMKDeriv {P : Type u} : ℕ → KSequent P → Prop where
  /-- Rule $\bot^\bullet$. -/ | bbot (Γ : KSequent P) : CIMKDeriv 0 (Γ.addInpForm .bot)
  /-- Rule $\mathsf{id}$. -/
  | id (Λ : KInputContext P) (p : P) : CIMKDeriv 0 ⟨(.form (.var p)) ::ₘ Λ, .form (.var p)⟩
  /-- Rule $\land^\bullet$. -/ | bland {h : ℕ} {Γ : KSequent P} {φ ψ : Formula P}
      (hp : CIMKDeriv h ((Γ.addInpForm φ).addInpForm ψ)) :
      CIMKDeriv (h + 1) (Γ.addInpForm (φ.and ψ))
  /-- Rule $\land^\circ$. -/ | wland {h₁ h₂ : ℕ} {Λ : KInputContext P} {φ ψ : Formula P}
      (hp₁ : CIMKDeriv h₁ ⟨Λ, .form φ⟩) (hp₂ : CIMKDeriv h₂ ⟨Λ, .form ψ⟩) :
      CIMKDeriv (max h₁ h₂ + 1) ⟨Λ, .form (φ.and ψ)⟩
  /-- Rule $\lor^\bullet$. -/ | blor {h₁ h₂ : ℕ} {Γ : KSequent P} {φ ψ : Formula P}
      (hp₁ : CIMKDeriv h₁ (Γ.addInpForm φ)) (hp₂ : CIMKDeriv h₂ (Γ.addInpForm ψ)) :
      CIMKDeriv (max h₁ h₂ + 1) (Γ.addInpForm (φ.or ψ))
  /-- Left rule $\lor^\circ$. -/ | wlorL {h : ℕ} {Λ : KInputContext P} {φ ψ : Formula P}
      (hp : CIMKDeriv h ⟨Λ, .form φ⟩) : CIMKDeriv (h + 1) ⟨Λ, .form (φ.or ψ)⟩
  /-- Right rule $\lor^\circ$. -/ | wlorR {h : ℕ} {Λ : KInputContext P} {φ ψ : Formula P}
      (hp : CIMKDeriv h ⟨Λ, .form ψ⟩) : CIMKDeriv (h + 1) ⟨Λ, .form (φ.or ψ)⟩
  /-- Rule $\to^\bullet$ with output pruning. -/
  | bimp {h₁ h₂ : ℕ} {Γ : KSequent P} {φ ψ : Formula P}
      (hp₁ : CIMKDeriv h₁ ⟨(.form (φ.imp ψ)) ::ₘ Γ.prune.inputs, .form φ⟩)
      (hp₂ : CIMKDeriv h₂ (Γ.addInpForm ψ)) : CIMKDeriv (max h₁ h₂ + 1) (Γ.addInpForm (φ.imp ψ))
  /-- Rule $\to^\circ$. -/ | wimp {h : ℕ} {Λ : KInputContext P} {φ ψ : Formula P}
      (hp : CIMKDeriv h ⟨(.form φ) ::ₘ Λ, .form ψ⟩) : CIMKDeriv (h + 1) ⟨Λ, .form (φ.imp ψ)⟩
  /-- Rule $\Box^\bullet$. -/ | bbox {h : ℕ} {Γ : KSequent P} {φ : Formula P}
      (hp : CIMKDeriv h (Γ.addInpBlock {φ})) : CIMKDeriv (h + 1) (Γ.addInpForm φ.box)
  /-- Rule $\Box^\circ$ without size restriction on `Δ`. -/
  | wbox {h : ℕ} (Λ : KInputContext P) (Δ : KInputBlock P) {φ : Formula P}
      (hp : CIMKDeriv h ⟨Δ.toInputs, .form φ⟩) : CIMKDeriv (h + 1) ⟨(.block Δ) ::ₘ Λ, .form φ.box⟩
  /-- Rule $\Diamond^\bullet$ without size restriction on block `D`. -/
  | bdiam {h : ℕ} {Γ Ω : KSequent P} {φ : Formula P} {D : KBlock P}
      (hAdd : KAddBlock Γ D Ω) (hp : CIMKDeriv h (D.innerSequent.addInpForm φ)) :
      CIMKDeriv (h + 1) (Ω.addInpForm φ.diam)
  /-- Rule $\Diamond^\circ$. -/ | wdiam {h : ℕ} {Λ : KInputContext P} {φ : Formula P}
      (hp : CIMKDeriv h ⟨Λ, .block ⟨0, φ⟩⟩) : CIMKDeriv (h + 1) ⟨Λ, .form φ.diam⟩
  /-- Rule $\mathsf{k}$ merging two blocks into one in the premise. -/
  | rulek {h : ℕ} {Γ Γ₁ Γ₂ Γm : KSequent P} {B₁ B₂ Bm : KBlock P}
      (hMerge : KMergeBlocks B₁ B₂ Bm) (hPrem : KAddBlock Γ Bm Γm)
      (h₁ : KAddBlock Γ B₁ Γ₁) (h₂ : KAddBlock Γ₁ B₂ Γ₂) (hp : CIMKDeriv h Γm) :
      CIMKDeriv (h + 1) Γ₂

/-- Bounded-height derivability in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
def CIMKDerivLe {P : Type u} (h : ℕ) (Γ : KSequent P) : Prop := ∃ h' ≤ h, CIMKDeriv h' Γ
theorem cimkDerivLe_def {P : Type u} (h : ℕ) (Γ : KSequent P) :
    CIMKDerivLe h Γ ↔ ∃ h' ≤ h, CIMKDeriv h' Γ := by rfl
/-- Derivability $\vdash_{\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}} \Gamma$. -/
def CIMKProves {P : Type u} (Γ : KSequent P) : Prop := ∃ h : ℕ, CIMKDeriv h Γ
theorem cimkProves_def {P : Type u} (Γ : KSequent P) : CIMKProves Γ ↔ ∃ h : ℕ, CIMKDeriv h Γ := by
  rfl
theorem CIMKDeriv.toLe {P : Type u} {h : ℕ} {Γ : KSequent P} (hd : CIMKDeriv h Γ) :
    CIMKDerivLe h Γ := ⟨h, le_rfl, hd⟩
theorem CIMKDeriv.toProves {P : Type u} {h : ℕ} {Γ : KSequent P} (hd : CIMKDeriv h Γ) :
    CIMKProves Γ := ⟨h, hd⟩
theorem CIMKDerivLe.mono {P : Type u} {h₁ h₂ : ℕ} {Γ : KSequent P} (hle : h₁ ≤ h₂)
    (hd : CIMKDerivLe h₁ Γ) : CIMKDerivLe h₂ Γ := let ⟨_, hh', d⟩ := hd; ⟨_, hh'.trans hle, d⟩
theorem CIMKDerivLe.toProves {P : Type u} {h : ℕ} {Γ : KSequent P} (hd : CIMKDerivLe h Γ) :
    CIMKProves Γ := let ⟨_, _, d⟩ := hd; ⟨_, d⟩
theorem cimkProves_iff_exists_le {P : Type u} {Γ : KSequent P} :
    CIMKProves Γ ↔ ∃ h, CIMKDerivLe h Γ := ⟨fun ⟨_, d⟩ ↦ ⟨_, d.toLe⟩, fun ⟨_, d⟩ ↦ d.toProves⟩

section KCoreHelpers

variable {P : Type u}

private theorem CIMKDeriv.rulek_inp {h : ℕ} (Γ : KSequent P) (Δ₁ Δ₂ : KInputBlock P)
    (hp : CIMKDeriv h (Γ.addInpBlock (Δ₁ + Δ₂))) :
    CIMKDeriv (h + 1) ((Γ.addInpBlock Δ₁).addInpBlock Δ₂) :=
  .rulek (.inp_inp Δ₁ Δ₂) (.inp Γ (Δ₁ + Δ₂)) (.inp Γ Δ₁) (.inp (Γ.addInpBlock Δ₁) Δ₂) hp
private theorem CIMKDeriv.rulek_out {h : ℕ} (Λ : KInputContext P) (Δ : KInputBlock P)
    (B : KOutBlock P) (hp : CIMKDeriv h ⟨Λ, .block ⟨Δ + B.inps, B.out⟩⟩) :
    CIMKDeriv (h + 1) ⟨(.block Δ) ::ₘ Λ, .block B⟩ :=
  .rulek (.inp_out Δ B) (.out Λ ⟨Δ + B.inps, B.out⟩) (.inp ⟨Λ, .none⟩ Δ)
    (.out ((.block Δ) ::ₘ Λ) B) hp
private theorem cimkDeriv_cast {h : ℕ} {Γ Ω : KSequent P} (d : CIMKDeriv h Γ)
    (hin : Γ.inputs = Ω.inputs) (hout : Γ.output = Ω.output) : CIMKDeriv h Ω :=
  KSequent.ext hin hout ▸ d
private theorem cimkRes_cast {Res : ℕ → KSequent P → Prop} {k : ℕ} {Γ Ω : KSequent P}
    (d : Res k Γ) (hin : Γ.inputs = Ω.inputs) (hout : Γ.output = Ω.output) : Res k Ω :=
  KSequent.ext hin hout ▸ d
private theorem kAddBlock_inp_eq {Γ Ω : KSequent P} {Δ : KInputBlock P}
    (h : KAddBlock Γ (.inp Δ) Ω) : Ω = Γ.addInpBlock Δ := by cases h; rfl
private theorem kAddBlock_out_eq {Γ Ω : KSequent P} {B : KOutBlock P}
    (h : KAddBlock Γ (.out B) Ω) : ∃ Λ, Γ = ⟨Λ, .none⟩ ∧ Ω = ⟨Λ, .block B⟩ := by
  rcases Γ with ⟨Λ, _⟩; cases h; exact ⟨Λ, rfl, rfl⟩
private theorem kRulek_shape {Γ Γ₁ Γ₂ Γm : KSequent P} {B₁ B₂ Bm : KBlock P}
    (hMerge : KMergeBlocks B₁ B₂ Bm) (hPrem : KAddBlock Γ Bm Γm)
    (h₁ : KAddBlock Γ B₁ Γ₁) (h₂ : KAddBlock Γ₁ B₂ Γ₂) :
    (∃ (Γ₀ : KSequent P) (Δ₁ Δ₂ : KInputBlock P),
      Γ₂ = (Γ₀.addInpBlock Δ₁).addInpBlock Δ₂ ∧ Γm = Γ₀.addInpBlock (Δ₁ + Δ₂)) ∨
    (∃ (Λ : KInputContext P) (Δ Θ : KInputBlock P) (ψ : Formula P),
      Γ₂ = ⟨(.block Δ) ::ₘ Λ, .block ⟨Θ, ψ⟩⟩ ∧ Γm = ⟨Λ, .block ⟨Δ + Θ, ψ⟩⟩) := by
  cases hMerge with
  | inp_inp Δ₁ Δ₂ =>
    obtain rfl := kAddBlock_inp_eq hPrem; obtain rfl := kAddBlock_inp_eq h₁
    obtain rfl := kAddBlock_inp_eq h₂; exact Or.inl ⟨Γ, Δ₁, Δ₂, rfl, rfl⟩
  | inp_out Δ B =>
    obtain ⟨Λ, rfl, rfl⟩ := kAddBlock_out_eq hPrem; obtain rfl := kAddBlock_inp_eq h₁
    obtain ⟨_, hΓ₁, rfl⟩ := kAddBlock_out_eq h₂; cases hΓ₁
    exact Or.inr ⟨Λ, Δ, B.inps, B.out, rfl, rfl⟩
  | out_inp B Θ =>
    obtain ⟨Λ, rfl, rfl⟩ := kAddBlock_out_eq hPrem; obtain ⟨_, hΓ₁, rfl⟩ := kAddBlock_out_eq h₁
    cases hΓ₁; obtain rfl := kAddBlock_inp_eq h₂
    exact Or.inr ⟨Λ, Θ, B.inps, B.out, rfl, by rw [Multiset.add_comm B.inps Θ]⟩

/-! ### Generalized Identity, Example 4.9, and Soundness (Proposition 4.10) -/

/-- Generalized identity for $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$:
$\Lambda, \varphi^\bullet, \varphi^\circ$ is derivable for all $\Lambda$ and $\varphi$. -/
theorem cimkProves_gen_ax (φ : Formula P) :
    ∀ Λ : KInputContext P, CIMKProves ⟨(.form φ) ::ₘ Λ, .form φ⟩ := by
  induction φ with
  | var p => intro Λ; exact ⟨0, .id Λ p⟩
  | bot => intro Λ; exact ⟨0, .bbot ⟨Λ, .form .bot⟩⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro Λ; obtain ⟨_, d₁⟩ := ih₁ ((.form φ₂) ::ₘ Λ); obtain ⟨_, d₂⟩ := ih₂ ((.form φ₁) ::ₘ Λ)
    exact ⟨_, .wland (.bland (Γ := ⟨Λ, .form φ₁⟩)
      (cimkDeriv_cast d₁ (Multiset.cons_swap _ _ _) rfl)) (.bland (Γ := ⟨Λ, .form φ₂⟩) d₂)⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro Λ; obtain ⟨_, d₁⟩ := ih₁ Λ; obtain ⟨_, d₂⟩ := ih₂ Λ
    exact ⟨_, .blor (Γ := ⟨Λ, .form (φ₁.or φ₂)⟩) (.wlorL d₁) (.wlorR d₂)⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro Λ; obtain ⟨_, d₁⟩ := ih₁ ((.form (φ₁.imp φ₂)) ::ₘ Λ)
    obtain ⟨_, d₂⟩ := ih₂ ((.form φ₁) ::ₘ Λ)
    have db := CIMKDeriv.bimp (Γ := ⟨(.form φ₁) ::ₘ Λ, .form φ₂⟩)
      (cimkDeriv_cast d₁ (Multiset.cons_swap _ _ _) rfl) d₂
    exact ⟨_, .wimp (Λ := (.form (φ₁.imp φ₂)) ::ₘ Λ) (φ := φ₁) (ψ := φ₂)
      (cimkDeriv_cast db (Multiset.cons_swap _ _ _) rfl)⟩
  | box φ ih =>
    intro Λ; obtain ⟨_, d⟩ := ih 0
    exact ⟨_, .bbox (Γ := ⟨Λ, .form φ.box⟩) (.wbox Λ {φ} (by simpa [KInputBlock.toInputs] using d))⟩
  | diam φ ih =>
    intro Λ; obtain ⟨_, d⟩ := ih 0
    exact ⟨_, .wdiam (.bdiam (.out Λ ⟨0, φ⟩)
      (cimkDeriv_cast d (by simp [KBlock.innerSequent, KOutBlock.toSequent]) rfl))⟩

/-- Example 4.9, part 1: derivability of $\mathsf{K}_\Box$ in
$\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
theorem cimkProves_axKBox (φ ψ : Formula P) : CIMKProves (KSequent.ofOutForm (axKBox φ ψ)) := by
  rw [axKBox_def]
  obtain ⟨_, dφ⟩ := cimkProves_gen_ax φ {.form (φ.imp ψ)}
  obtain ⟨_, dψ⟩ := cimkProves_gen_ax ψ {.form φ}
  have db := CIMKDeriv.bimp (Γ := ⟨{.form φ}, .form ψ⟩) (φ := φ) (ψ := ψ)
    (cimkDeriv_cast dφ (Multiset.cons_swap _ _ 0) rfl) dψ
  have dw := CIMKDeriv.wbox (0 : KInputContext P) ({φ.imp ψ} + {φ})
    (cimkDeriv_cast db (by simp [KInputBlock.toInputs, Multiset.singleton_add]) rfl)
  have dk : CIMKDeriv _ ⟨(.block {φ.imp ψ}) ::ₘ {.block {φ}}, .form ψ.box⟩ :=
    cimkDeriv_cast (CIMKDeriv.rulek_inp ⟨0, .form ψ.box⟩ {φ.imp ψ} {φ} dw)
      (Multiset.cons_swap (KInputElem.block {φ}) (.block {φ.imp ψ}) 0) rfl
  have db1 : CIMKDeriv _ ⟨(.block {φ}) ::ₘ {.form (φ.imp ψ).box}, .form ψ.box⟩ :=
    cimkDeriv_cast (CIMKDeriv.bbox (Γ := ⟨{.block {φ}}, .form ψ.box⟩) (φ := φ.imp ψ) dk)
      (by simp only [KSequent.addInpForm_inputs]
          exact Multiset.cons_swap (KInputElem.form (φ.imp ψ).box) (.block {φ}) 0) rfl
  exact ⟨_, .wimp (.wimp (CIMKDeriv.bbox (Γ := ⟨{.form (φ.imp ψ).box}, .form ψ.box⟩)
    (φ := φ) db1))⟩

/-- Example 4.9, part 2: derivability of $\mathsf{K}_\Diamond$ in
$\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
theorem cimkProves_axKDiam (φ ψ : Formula P) : CIMKProves (KSequent.ofOutForm (axKDiam φ ψ)) := by
  rw [axKDiam_def]
  obtain ⟨_, dφ⟩ := cimkProves_gen_ax φ {.form (φ.imp ψ)}
  obtain ⟨_, dψ⟩ := cimkProves_gen_ax ψ {.form φ}
  have db := CIMKDeriv.bimp (Γ := ⟨{.form φ}, .form ψ⟩) (φ := φ) (ψ := ψ)
    (cimkDeriv_cast dφ (Multiset.cons_swap _ _ 0) rfl) dψ
  have d1 := CIMKDeriv.bdiam (.out (0 : KInputContext P) ⟨{φ.imp ψ}, ψ⟩) (φ := φ)
    (cimkDeriv_cast db (Multiset.cons_swap (KInputElem.form φ) (.form (φ.imp ψ)) 0).symm rfl)
  have dk : CIMKDeriv _ ⟨(.form φ.diam) ::ₘ {.block {φ.imp ψ}}, .block ⟨0, ψ⟩⟩ :=
    cimkDeriv_cast (CIMKDeriv.rulek_out {.form φ.diam} {φ.imp ψ} ⟨0, ψ⟩
      (cimkDeriv_cast d1 rfl (congrArg KOutputPart.block
        (KOutBlock.ext (Multiset.add_zero _).symm rfl))))
      (Multiset.cons_swap (KInputElem.block {φ.imp ψ}) (.form φ.diam) 0) rfl
  have dw : CIMKDeriv _ ⟨(.block {φ.imp ψ}) ::ₘ {.form φ.diam}, .form ψ.diam⟩ :=
    cimkDeriv_cast (.wdiam dk)
      (Multiset.cons_swap (KInputElem.form φ.diam) (.block {φ.imp ψ}) 0) rfl
  have db2 : CIMKDeriv _ ⟨(.form φ.diam) ::ₘ {.form (φ.imp ψ).box}, .form ψ.diam⟩ :=
    cimkDeriv_cast (CIMKDeriv.bbox (Γ := ⟨{.form φ.diam}, .form ψ.diam⟩) (φ := φ.imp ψ) dw)
      (by simp only [KSequent.addInpForm_inputs]
          exact Multiset.cons_swap (KInputElem.form (φ.imp ψ).box) (.form φ.diam) 0) rfl
  exact ⟨_, .wimp (.wimp db2)⟩

/-- Derivability of $\mathsf{K}$ in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
theorem cimkProves_axK (φ ψ : Formula P) : CIMKProves (KSequent.ofOutForm (axK φ ψ)) := by
  rw [axK_def]; obtain ⟨_, d₁⟩ := cimkProves_axKBox φ ψ; obtain ⟨_, d₂⟩ := cimkProves_axKDiam φ ψ
  exact ⟨_, .wland d₁ d₂⟩

private theorem kInputsFint_cons_mp {E : Set (Formula P)} (x : KInputElem P) (Λ : KInputContext P) :
    HilbertProv E ((KSequent.inputsFint (x ::ₘ Λ)).imp (x.fint.and (KSequent.inputsFint Λ))) := by
  rw [KSequent.inputsFint_def, KSequent.inputsFint_def, Multiset.map_cons]
  exact HilbertProv.multisetBigAnd_cons_mp x.fint (Λ.map KInputElem.fint)
private theorem kInputsFint_cons_mpr {E : Set (Formula P)} (x : KInputElem P)
    (Λ : KInputContext P) :
    HilbertProv E ((x.fint.and (KSequent.inputsFint Λ)).imp (KSequent.inputsFint (x ::ₘ Λ))) := by
  rw [KSequent.inputsFint_def, KSequent.inputsFint_def, Multiset.map_cons]
  exact HilbertProv.multisetBigAnd_cons_mpr x.fint (Λ.map KInputElem.fint)
private theorem kFint_of_imp_cons {E : Set (Formula P)} {x : KInputElem P} {Λ : KInputContext P}
    {π : Formula P} (h : HilbertProv E ((x.fint.and (KSequent.inputsFint Λ)).imp π)) :
    HilbertProv E ((KSequent.inputsFint (x ::ₘ Λ)).imp π) :=
  HilbertProv.imp_trans (kInputsFint_cons_mp x Λ) h
private theorem kImp_cons_of_fint {E : Set (Formula P)} {x : KInputElem P} {Λ : KInputContext P}
    {π : Formula P} (h : HilbertProv E ((KSequent.inputsFint (x ::ₘ Λ)).imp π)) :
    HilbertProv E ((x.fint.and (KSequent.inputsFint Λ)).imp π) :=
  HilbertProv.imp_trans (kInputsFint_cons_mpr x Λ) h
private theorem kInputsFint_toInputs {E : Set (Formula P)} (Δ : KInputBlock P) :
    HilbertProv E ((KSequent.inputsFint Δ.toInputs).imp (Formula.multisetBigAnd Δ)) ∧
      HilbertProv E ((Formula.multisetBigAnd Δ).imp (KSequent.inputsFint Δ.toInputs)) := by
  rw [KSequent.inputsFint_def, KInputBlock.toInputs, Multiset.map_map]
  have hfn : (KInputElem.fint ∘ KInputElem.form : Formula P → Formula P) = id := rfl
  simp only [hfn, Multiset.map_id]; exact ⟨HilbertProv.imp_refl _, HilbertProv.imp_refl _⟩
private theorem imK_cBox_or_w (b : Bool) (φ ψ : Formula P) :
    HilbertProv (imExtAxioms ({.K} : Set ExtAxiom)) (if b then axCBox φ ψ else axW φ ψ) := by
  have hK : HilbertProv (imExtAxioms ({.K} : Set ExtAxiom)) (axK ψ (φ.and ψ)) :=
    .ax (extAxiomSet_subset_imExtAxioms {.K} ((axK_mem_extAxiomSet_iff ψ (φ.and ψ)).mpr rfl))
  rw [axK_def, axKBox_def, axKDiam_def] at hK
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, axW_def]
    exact HilbertProv.uncurry
      (HilbertProv.imp_trans (HilbertProv.monBox (.axAndIntro φ ψ)) (HilbertProv.and_elimR hK))
  · simp only [↓reduceIte, axCBox_def]
    exact HilbertProv.uncurry
      (HilbertProv.imp_trans (HilbertProv.monBox (.axAndIntro φ ψ)) (HilbertProv.and_elimL hK))
private theorem imK_rulek_out_step (Δ : KInputBlock P) (B : KOutBlock P) :
    HilbertProv (imExtAxioms ({.K} : Set ExtAxiom))
      ((Δ.fint.and ((Formula.multisetBigAnd (Δ + B.inps)).imp B.out).diam).imp B.fint) := by
  open HilbertProv in
  rw [KInputBlock.fint_def, KOutBlock.fint_def]
  have hw := imK_cBox_or_w false (Formula.multisetBigAnd Δ)
    ((Formula.multisetBigAnd (Δ + B.inps)).imp B.out)
  simp only [Bool.false_eq_true, ↓reduceIte, axW_def] at hw
  have h1 := imp_trans (and_imp_and (axAndElimL _ ((Formula.multisetBigAnd (Δ + B.inps)).imp B.out))
    (imp_refl (Formula.multisetBigAnd B.inps)))
    (multisetBigAnd_add_mpr (E := imExtAxioms {.K}) Δ B.inps)
  have h2 : HilbertProv (imExtAxioms {.K}) (((Formula.multisetBigAnd Δ).and
      ((Formula.multisetBigAnd (Δ + B.inps)).imp B.out)).and (Formula.multisetBigAnd B.inps)
        |>.imp ((Formula.multisetBigAnd (Δ + B.inps)).imp B.out)) :=
    imp_trans (axAndElimL _ _) (axAndElimR _ _)
  exact imp_trans hw (monDiam (curry (((axS_ipl _ _ _).mp h2).mp h1)))

/-- Proposition 4.10: every derivation in
$\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ translates to an $\mathsf{IM} \oplus \mathsf{K}$
theorem. -/
theorem cimkDeriv_sound {h : ℕ} {Γ : KSequent P} (hd : CIMKDeriv h Γ) :
    IMExtProves {.K} Γ.fint := by
  open HilbertProv in
  rw [imExtProves_def]
  induction hd with
  | bbot _ => exact kFint_of_imp_cons (imp_trans (axAndElimL _ _) (.axEfq _))
  | id _ _ => exact kFint_of_imp_cons (axAndElimL _ _)
  | @bland _ Γ φ ψ _ ih =>
    rw [KSequent.fint_def, KSequent.addInpForm_inputs, KSequent.addInpForm_output] at ih ⊢
    rw [KSequent.addInpForm_inputs, KSequent.addInpForm_output] at ih
    exact kFint_of_imp_cons (imp_trans (and_imp_and (and_comm φ ψ) (imp_refl _))
      (imp_trans (and_assoc_mp _ _ _) (imp_trans (and_imp_and (imp_refl _)
        (kInputsFint_cons_mpr (.form φ) Γ.inputs)) (kImp_cons_of_fint ih))))
  | wland _ _ ih₁ ih₂ => exact and_intro_imp ih₁ ih₂
  | blor _ _ ih₁ ih₂ =>
    exact kFint_of_imp_cons (uncurry (((axOrElim _ _ _).mp
      (curry (kImp_cons_of_fint ih₁))).mp (curry (kImp_cons_of_fint ih₂))))
  | wlorL _ ih => exact imp_trans ih (.axOrIntroL _ _)
  | wlorR _ ih => exact imp_trans ih (.axOrIntroR _ _)
  | @bimp _ _ Γ φ ψ _ _ ih₁ ih₂ =>
    have hψ := imp_swap (curry (kImp_cons_of_fint ih₂))
    have hplain : ∀ {out : Formula P},
        HilbertProv (imExtAxioms {.K})
          ((KSequent.inputsFint ((.form (φ.imp ψ)) ::ₘ Γ.inputs)).imp φ) →
        HilbertProv (imExtAxioms {.K}) ((KSequent.inputsFint Γ.inputs).imp (ψ.imp out)) →
        HilbertProv (imExtAxioms {.K})
          ((KSequent.inputsFint ((.form (φ.imp ψ)) ::ₘ Γ.inputs)).imp out) := fun h₁ h₂ ↦
      kFint_of_imp_cons (((axS_ipl _ ψ _).mp (imp_trans (axAndElimR (φ.imp ψ) _) h₂)).mp
        (((axS_ipl _ φ ψ).mp (axAndElimL _ _)).mp (kImp_cons_of_fint h₁)))
    rcases Γ with ⟨Λ, _ | χ | B⟩
    · exact hplain ih₁ hψ
    · exact hplain ih₁ hψ
    · rw [KSequent.fint_def, KSequent.prune_mk_block] at ih₁
      have hf0 : (KInputElem.block (0 : KInputBlock P)).fint = Formula.top.box := by
        rw [KInputElem.fint_block, KInputBlock.fint_zero]
      have h2 := imp_trans (and_assoc_mp (φ.imp ψ) _ _)
        (imp_trans (and_imp_and (imp_refl _) (imp_trans (and_comm _ _)
          (hf0 ▸ kInputsFint_cons_mpr (.block 0) Λ))) (kImp_cons_of_fint ih₁))
      have hmid := ((axS_ipl _ φ ψ).mp (imp_trans (axAndElimL _ _) (axAndElimL _ _))).mp h2
      have hend := imp_trans (axAndElimL _ Formula.top.box)
        (imp_trans (axAndElimR (φ.imp ψ) (KSequent.inputsFint Λ)) hψ)
      have hax : HilbertProv (imExtAxioms {.K})
          ((Formula.top.box.imp ((Formula.multisetBigAnd B.inps).imp B.out).diam).imp
            ((Formula.multisetBigAnd B.inps).imp B.out).diam) := by
        rw [← axIDiam_def]; exact .ax (imAxioms_subset_imExtAxioms {.K} (axIDiam_mem_imAxioms _))
      exact kFint_of_imp_cons (imp_trans (curry (((axS_ipl _ ψ _).mp hend).mp hmid)) hax)
  | wimp _ ih => exact imp_swap (curry (kImp_cons_of_fint ih))
  | @bbox _ Γ φ _ ih =>
    refine kFint_of_imp_cons (imp_trans (and_imp_and ?_ (imp_refl _)) (kImp_cons_of_fint ih))
    rw [KInputElem.fint_form, KInputElem.fint_block, KInputBlock.fint_def,
      Formula.multisetBigAnd_singleton]
    exact monBox (and_intro_imp (imp_refl _) (imp_top _))
  | @wbox _ Λ Δ φ _ ih =>
    exact kFint_of_imp_cons (imp_trans (axAndElimL _ _)
      (monBox (imp_trans (kInputsFint_toInputs Δ).2 ih)))
  | @bdiam _ Γ Ω φ D hAdd _ ih =>
    cases hAdd with
    | inp Γ Δ =>
      have hφΔ := imp_trans (and_imp_and (imp_refl φ) (kInputsFint_toInputs Δ).2)
        (kImp_cons_of_fint ih)
      have hstr := imp_trans (and_comm φ.diam (Formula.multisetBigAnd Δ).box)
        (str (wmAxioms_subset_imAxioms.trans (imAxioms_subset_imExtAxioms {.K}))
          (imp_trans (and_comm _ _) hφΔ))
      rw [KSequent.fint_def, KSequent.addInpForm_inputs, KSequent.addInpForm_output,
        KSequent.addInpBlock_inputs, KSequent.addInpBlock_output]
      exact kFint_of_imp_cons (imp_trans
        (and_imp_and (imp_refl _) (kInputsFint_cons_mp (.block Δ) Γ.inputs))
        (imp_trans (and_assoc_mpr _ _ _) (imp_trans (axAndElimL _ _) (imp_trans hstr (.axEfq _)))))
    | out Λ B =>
      have hφB := curry (imp_trans (and_imp_and (imp_refl φ) (kInputsFint_toInputs B.inps).2)
        (kImp_cons_of_fint ih))
      exact kFint_of_imp_cons (imp_trans (axAndElimL _ _) (monDiam hφB))
  | @wdiam _ Λ φ _ ih =>
    rw [KSequent.fint_def, KOutputPart.fint_block, KOutBlock.fint_def,
      Formula.multisetBigAnd_zero] at ih
    exact imp_trans ih (monDiam ((imp_swap (imp_refl (Formula.top.imp φ))).mp top_prov))
  | @rulek _ Γ Γ₁ Γ₂ Γm B₁ B₂ Bm hMerge hPrem h₁ h₂ _ ih =>
    cases hMerge with
    | inp_inp Δ₁ Δ₂ =>
      obtain rfl := kAddBlock_inp_eq hPrem; obtain rfl := kAddBlock_inp_eq h₁
      obtain rfl := kAddBlock_inp_eq h₂
      have hc0 := imK_cBox_or_w true (Formula.multisetBigAnd Δ₁) (Formula.multisetBigAnd Δ₂)
      simp only [↓reduceIte, axCBox_def] at hc0
      have hc : HilbertProv (imExtAxioms {.K}) ((Δ₁.fint.and Δ₂.fint).imp (Δ₁ + Δ₂).fint) :=
        imp_trans hc0 (monBox (multisetBigAnd_add_mpr Δ₁ Δ₂))
      rw [KSequent.fint_def, KSequent.addInpBlock_inputs, KSequent.addInpBlock_output,
        KSequent.addInpBlock_inputs, KSequent.addInpBlock_output]
      exact kFint_of_imp_cons (imp_trans (and_imp_and (imp_refl _)
        (kInputsFint_cons_mp (.block Δ₁) Γ.inputs)) (imp_trans (and_assoc_mpr _ _ _)
          (imp_trans (and_imp_and (and_comm _ _) (imp_refl _))
            (imp_trans (and_imp_and hc (imp_refl _)) (kImp_cons_of_fint ih)))))
    | inp_out Δ B =>
      obtain ⟨Λ, rfl, rfl⟩ := kAddBlock_out_eq hPrem; obtain rfl := kAddBlock_inp_eq h₁
      obtain ⟨_, hΓ₁, rfl⟩ := kAddBlock_out_eq h₂; cases hΓ₁
      exact kFint_of_imp_cons (imp_trans (and_imp_and (imp_refl _) ih) (imK_rulek_out_step Δ B))
    | out_inp B Θ =>
      obtain ⟨Λ, rfl, rfl⟩ := kAddBlock_out_eq hPrem; obtain ⟨_, hΓ₁, rfl⟩ := kAddBlock_out_eq h₁
      cases hΓ₁; obtain rfl := kAddBlock_inp_eq h₂
      rw [KSequent.fint_def, KOutputPart.fint_block, KOutBlock.fint_def,
        Multiset.add_comm B.inps Θ] at ih
      exact kFint_of_imp_cons (imp_trans (and_imp_and (imp_refl _) ih) (imK_rulek_out_step Θ B))

/-- Soundness of $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ (Proposition 4.10). -/
theorem cimkProves_sound {Γ : KSequent P} (h : CIMKProves Γ) : IMExtProves {.K} Γ.fint :=
  let ⟨_, hd⟩ := h; cimkDeriv_sound hd

/-- Soundness of $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ on single-formula sequents
$\varphi^\circ$. -/
theorem cimkProves_ofOutForm_sound {φ : Formula P} (h : CIMKProves (KSequent.ofOutForm φ)) :
    IMExtProves {.K} φ := by
  have hs := (imExtProves_def {.K} _).mp (cimkProves_sound h)
  rw [KSequent.fint_def, KSequent.ofOutForm, KSequent.inputsFint_zero, KOutputPart.fint_form] at hs
  exact (imExtProves_def {.K} φ).mpr (HilbertProv.of_top_imp hs)

/-! ### Multiset and Structural Helpers -/

private theorem multiset_cons_cancel {α : Type*} {a : α} {s t : Multiset α}
    (h : a ::ₘ s = a ::ₘ t) : s = t := (Multiset.cons_inj_right a).mp h
private theorem multiset_cons_ne_elim {α : Type*} {a b : α} {s t : Multiset α} (hne : a ≠ b)
    (h : a ::ₘ s = b ::ₘ t) : ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u := by
  rcases Multiset.cons_eq_cons.mp h with ⟨rfl, _⟩ | ⟨_, u, hs, ht⟩
  · exact absurd rfl hne
  · exact ⟨u, hs, ht⟩
private theorem multiset_cons2_ne_elim {α : Type*} {a b : α} {s t : Multiset α} (hne : a ≠ b)
    (h : a ::ₘ a ::ₘ s = b ::ₘ t) : ∃ v, s = b ::ₘ v ∧ t = a ::ₘ a ::ₘ v := by
  obtain ⟨u, h1, h2⟩ := multiset_cons_ne_elim hne h
  obtain ⟨v, hs, hu⟩ := multiset_cons_ne_elim hne h1; exact ⟨v, hs, by rw [h2, hu]⟩
private theorem multiset_cons_eq_add_cases {α : Type*} {a : α} {s old t : Multiset α}
    (h : a ::ₘ s = old + t) :
    (∃ old', old = a ::ₘ old' ∧ s = old' + t) ∨ (∃ t', t = a ::ₘ t' ∧ s = old + t') := by
  classical
  rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self a s) with hm | hm
  · obtain ⟨old', rfl⟩ := Multiset.exists_cons_of_mem hm
    exact Or.inl ⟨old', rfl, multiset_cons_cancel (h.trans (Multiset.cons_add a old' t))⟩
  · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hm
    exact Or.inr ⟨t', rfl, multiset_cons_cancel (h.trans (Multiset.add_cons a old t'))⟩
private theorem multiset_cons2_eq_cons {α : Type*} {a b c : α} {s t : Multiset α}
    (h : a ::ₘ b ::ₘ s = c ::ₘ t) :
    (a = c ∧ t = b ::ₘ s) ∨ (b = c ∧ t = a ::ₘ s) ∨ ∃ u, s = c ::ₘ u ∧ t = a ::ₘ b ::ₘ u := by
  classical
  rcases Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self c t) with rfl | hm
  · exact Or.inl ⟨rfl, (multiset_cons_cancel h).symm⟩
  · rcases Multiset.mem_cons.mp hm with rfl | hm'
    · exact Or.inr (Or.inl ⟨rfl,
        (multiset_cons_cancel ((Multiset.cons_swap a c s).symm.trans h)).symm⟩)
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hm'
      rw [Multiset.cons_swap b c u, Multiset.cons_swap a c (b ::ₘ u)] at h
      exact Or.inr (Or.inr ⟨u, rfl, (multiset_cons_cancel h).symm⟩)
private theorem multiset_cons_eq_pair {α : Type*} {x a b : α} {r : Multiset α}
    (h : a ::ₘ b ::ₘ 0 = x ::ₘ r) : (x = a ∧ r = {b}) ∨ (x = b ∧ r = {a}) := by
  classical
  rcases Multiset.mem_cons.mp (h.symm ▸ Multiset.mem_cons_self x r) with rfl | hm
  · exact Or.inl ⟨rfl, (multiset_cons_cancel h).symm⟩
  · rcases Multiset.mem_singleton.mp hm with rfl
    exact Or.inr ⟨rfl, (multiset_cons_cancel ((Multiset.cons_swap a x 0).symm.trans h)).symm⟩
private theorem multiset_cons2_eq_pair {α : Type*} {x y a b : α} {r : Multiset α}
    (h : a ::ₘ b ::ₘ 0 = x ::ₘ y ::ₘ r) : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ r = 0 := by
  have hyr : ∀ {c : α}, ({c} : Multiset α) = y ::ₘ r → y = c ∧ r = 0 := fun {c} hc ↦ by
    have hmem : y ∈ ({c} : Multiset α) := hc.symm ▸ Multiset.mem_cons_self y r
    rcases Multiset.mem_singleton.mp hmem with rfl; exact ⟨rfl, (multiset_cons_cancel hc).symm⟩
  rcases multiset_cons_eq_pair h with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · obtain ⟨rfl, rfl⟩ := hyr hr.symm; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hyr hr.symm; exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩

private theorem kdl_mk {h k : ℕ} {Γ : KSequent P} (hk : k ≤ h) (d : CIMKDeriv k Γ) :
    CIMKDerivLe h Γ := ⟨k, hk, d⟩
private theorem kAddBlock_addInput {Γ Ω : KSequent P} {D : KBlock P} (h : KAddBlock Γ D Ω)
    (x : KInputElem P) : KAddBlock (Γ.addInput x) D (Ω.addInput x) := by
  cases h with
  | inp Γ Δ => rw [KSequent.addInpBlock, KSequent.addInput_comm]; exact .inp _ Δ
  | out Λ B => exact .out (x ::ₘ Λ) B
private theorem kAddBlock_prepend {Γ Ω : KSequent P} {D : KBlock P} (h : KAddBlock Γ D Ω)
    (Λ : KInputContext P) : KAddBlock (Γ.prependInputs Λ) D (Ω.prependInputs Λ) := by
  induction Λ using Multiset.induction_on generalizing Γ Ω with
  | empty => simpa using h
  | cons x Λ ih =>
    have heq : ∀ S : KSequent P, S.prependInputs (x ::ₘ Λ) = (S.prependInputs Λ).addInput x :=
      fun S ↦ KSequent.ext (Multiset.cons_add x Λ S.inputs) rfl
    rw [heq Γ, heq Ω]; exact kAddBlock_addInput (ih h) x
private theorem kcd_bot {Γ : KSequent P} (h : KInputElem.form .bot ∈ Γ.inputs) : CIMKDeriv 0 Γ :=
  let ⟨Λ', hEq⟩ := Multiset.exists_cons_of_mem h; cimkDeriv_cast (.bbot ⟨Λ', Γ.output⟩) hEq.symm rfl
private theorem kcd_var {Γ : KSequent P} {p : P} (hi : KInputElem.form (.var p) ∈ Γ.inputs)
    (ho : Γ.output = .form (.var p)) : CIMKDeriv 0 Γ :=
  let ⟨Λ', hEq⟩ := Multiset.exists_cons_of_mem hi; cimkDeriv_cast (.id Λ' p) hEq.symm ho.symm
private theorem kPrune_add_inputs (a b : KInputContext P) (out : KOutputPart P) :
    (⟨a + b, out⟩ : KSequent P).prune.inputs = a + (⟨b, out⟩ : KSequent P).prune.inputs := by
  rcases out with _ | _ | _ <;> simp [KSequent.prune, Multiset.add_cons]
private theorem kPrepend_singleton (Γ : KSequent P) (B : KInputBlock P) :
    Γ.prependInputs (({B} : Multiset (KInputBlock P)).map .block) = Γ.addInpBlock B :=
  KSequent.ext (by simp) rfl
private theorem kPrepend_pair (Γ : KSequent P) (B₁ B₂ : KInputBlock P) :
    Γ.prependInputs (({B₂, B₁} : Multiset (KInputBlock P)).map .block) =
      (Γ.addInpBlock B₁).addInpBlock B₂ := KSequent.ext (by simp) rfl

private structure KReplCtx (Res : ℕ → KSequent P → Prop) : Prop where
  ofDeriv : ∀ {k Γ}, CIMKDeriv k Γ → Res k Γ
  mono : ∀ {k₁ k₂ Γ}, k₁ ≤ k₂ → Res k₁ Γ → Res k₂ Γ
  bland : ∀ {k : ℕ} {u : KInputContext P} {out : KOutputPart P} {φ ψ : Formula P},
    Res k ⟨(.form ψ) ::ₘ (.form φ) ::ₘ u, out⟩ → Res (k + 1) ⟨(.form (φ.and ψ)) ::ₘ u, out⟩
  wland : ∀ {k₁ k₂ : ℕ} {Λ : KInputContext P} {φ ψ : Formula P},
    Res k₁ ⟨Λ, .form φ⟩ → Res k₂ ⟨Λ, .form ψ⟩ → Res (max k₁ k₂ + 1) ⟨Λ, .form (φ.and ψ)⟩
  blor : ∀ {k₁ k₂ : ℕ} {u : KInputContext P} {out : KOutputPart P} {φ ψ : Formula P},
    Res k₁ ⟨(.form φ) ::ₘ u, out⟩ → Res k₂ ⟨(.form ψ) ::ₘ u, out⟩ →
    Res (max k₁ k₂ + 1) ⟨(.form (φ.or ψ)) ::ₘ u, out⟩
  wlorL : ∀ {k : ℕ} {Λ : KInputContext P} {φ ψ : Formula P},
    Res k ⟨Λ, .form φ⟩ → Res (k + 1) ⟨Λ, .form (φ.or ψ)⟩
  wlorR : ∀ {k : ℕ} {Λ : KInputContext P} {φ ψ : Formula P},
    Res k ⟨Λ, .form ψ⟩ → Res (k + 1) ⟨Λ, .form (φ.or ψ)⟩
  bimp : ∀ {k₁ k₂ : ℕ} {u : KInputContext P} {out : KOutputPart P} {φ ψ : Formula P},
    Res k₁ ⟨(.form (φ.imp ψ)) ::ₘ ((⟨u, out⟩ : KSequent P).prune).inputs, .form φ⟩ →
    Res k₂ ⟨(.form ψ) ::ₘ u, out⟩ → Res (max k₁ k₂ + 1) ⟨(.form (φ.imp ψ)) ::ₘ u, out⟩
  wimp : ∀ {k : ℕ} {Λ : KInputContext P} {φ ψ : Formula P},
    Res k ⟨(.form φ) ::ₘ Λ, .form ψ⟩ → Res (k + 1) ⟨Λ, .form (φ.imp ψ)⟩
  bbox : ∀ {k : ℕ} {u : KInputContext P} {out : KOutputPart P} {φ : Formula P},
    Res k ⟨(.block {φ}) ::ₘ u, out⟩ → Res (k + 1) ⟨(.form φ.box) ::ₘ u, out⟩
  wdiam : ∀ {k : ℕ} {Λ : KInputContext P} {φ : Formula P},
    Res k ⟨Λ, .block ⟨0, φ⟩⟩ → Res (k + 1) ⟨Λ, .form φ.diam⟩
  rulek_inp : ∀ {k} (Γ : KSequent P) (Δ₁ Δ₂ : KInputBlock P),
    Res k (Γ.addInpBlock (Δ₁ + Δ₂)) → Res (k + 1) ((Γ.addInpBlock Δ₁).addInpBlock Δ₂)
  rulek_out : ∀ {k} (Λ : KInputContext P) (Δ : KInputBlock P) (B : KOutBlock P),
    Res k ⟨Λ, .block ⟨Δ + B.inps, B.out⟩⟩ → Res (k + 1) ⟨(.block Δ) ::ₘ Λ, .block B⟩

private theorem kReplCtx_dl : KReplCtx (CIMKDerivLe (P := P)) where
  ofDeriv d := ⟨_, le_rfl, d⟩
  mono hle d := d.mono hle
  bland d := let ⟨_, _, d⟩ := d; ⟨_, by omega, .bland (Γ := ⟨_, _⟩) d⟩
  wland d₁ d₂ := let ⟨_, _, d₁⟩ := d₁; let ⟨_, _, d₂⟩ := d₂; ⟨_, by omega, .wland d₁ d₂⟩
  blor d₁ d₂ := let ⟨_, _, d₁⟩ := d₁; let ⟨_, _, d₂⟩ := d₂
    ⟨_, by omega, .blor (Γ := ⟨_, _⟩) d₁ d₂⟩
  wlorL d := let ⟨_, _, d⟩ := d; ⟨_, by omega, .wlorL d⟩
  wlorR d := let ⟨_, _, d⟩ := d; ⟨_, by omega, .wlorR d⟩
  bimp d₁ d₂ := let ⟨_, _, d₁⟩ := d₁; let ⟨_, _, d₂⟩ := d₂
    ⟨_, by omega, .bimp (Γ := ⟨_, _⟩) d₁ d₂⟩
  wimp d := let ⟨_, _, d⟩ := d; ⟨_, by omega, .wimp d⟩
  bbox d := let ⟨_, _, d⟩ := d; ⟨_, by omega, .bbox (Γ := ⟨_, _⟩) d⟩
  wdiam d := let ⟨_, _, d⟩ := d; ⟨_, by omega, .wdiam d⟩
  rulek_inp _ _ _ d := let ⟨_, _, d⟩ := d; ⟨_, by omega, .rulek_inp _ _ _ d⟩
  rulek_out _ _ _ d := let ⟨_, _, d⟩ := d; ⟨_, by omega, .rulek_out _ _ _ d⟩

private theorem kReplCtx_cp : KReplCtx (fun (_ : ℕ) (Γ : KSequent P) ↦ CIMKProves Γ) where
  ofDeriv d := ⟨_, d⟩
  mono _ d := d
  bland d := let ⟨_, d⟩ := d; ⟨_, .bland (Γ := ⟨_, _⟩) d⟩
  wland d₁ d₂ := let ⟨_, d₁⟩ := d₁; let ⟨_, d₂⟩ := d₂; ⟨_, .wland d₁ d₂⟩
  blor d₁ d₂ := let ⟨_, d₁⟩ := d₁; let ⟨_, d₂⟩ := d₂; ⟨_, .blor (Γ := ⟨_, _⟩) d₁ d₂⟩
  wlorL d := let ⟨_, d⟩ := d; ⟨_, .wlorL d⟩
  wlorR d := let ⟨_, d⟩ := d; ⟨_, .wlorR d⟩
  bimp d₁ d₂ := let ⟨_, d₁⟩ := d₁; let ⟨_, d₂⟩ := d₂; ⟨_, .bimp (Γ := ⟨_, _⟩) d₁ d₂⟩
  wimp d := let ⟨_, d⟩ := d; ⟨_, .wimp d⟩
  bbox d := let ⟨_, d⟩ := d; ⟨_, .bbox (Γ := ⟨_, _⟩) d⟩
  wdiam d := let ⟨_, d⟩ := d; ⟨_, .wdiam d⟩
  rulek_inp _ _ _ d := let ⟨_, d⟩ := d; ⟨_, .rulek_inp _ _ _ d⟩
  rulek_out _ _ _ d := let ⟨_, d⟩ := d; ⟨_, .rulek_out _ _ _ d⟩

/-! ### Weakening (`bwk`, `wwk`, `iwk`), Erratum 2, and Proposition 4.11 -/

/-- Exact-height input weakening $\mathsf{wk}_\bullet$ (`bwk`). -/
theorem cimkDeriv_bwk {h : ℕ} {Γ : KSequent P} (x : KInputElem P)
    (hd : CIMKDeriv h Γ) : CIMKDeriv h (Γ.addInput x) := by
  induction hd with
  | bbot _ => rw [KSequent.addInpForm, KSequent.addInput_comm]; exact .bbot _
  | id Λ p => exact cimkDeriv_cast (.id (x ::ₘ Λ) p) (Multiset.cons_swap _ _ _) rfl
  | @bland _ _ φ ψ _ ih =>
    rw [KSequent.addInpForm, KSequent.addInput_comm]
    exact .bland (cimkDeriv_cast ih (by
      simp [Multiset.cons_swap x (.form ψ), Multiset.cons_swap x (.form φ)]) rfl)
  | wland _ _ ih₁ ih₂ => exact .wland ih₁ ih₂
  | blor _ _ ih₁ ih₂ =>
    rw [KSequent.addInpForm, KSequent.addInput_comm]
    exact .blor (by rw [KSequent.addInpForm, KSequent.addInput_comm]; exact ih₁)
      (by rw [KSequent.addInpForm, KSequent.addInput_comm]; exact ih₂)
  | wlorL _ ih => exact .wlorL ih
  | wlorR _ ih => exact .wlorR ih
  | @bimp _ _ _ φ ψ _ _ ih₁ ih₂ =>
    rw [KSequent.addInpForm, KSequent.addInput_comm]
    exact .bimp
      (cimkDeriv_cast ih₁ (by rw [KSequent.prune_addInput]; simp [Multiset.cons_swap]) rfl)
      (by rw [KSequent.addInpForm, KSequent.addInput_comm]; exact ih₂)
  | @wimp _ Λ φ ψ _ ih =>
    exact .wimp (cimkDeriv_cast ih (Multiset.cons_swap (KInputElem.form φ) x Λ).symm rfl)
  | bbox _ ih =>
    rw [KSequent.addInpForm, KSequent.addInput_comm]
    exact .bbox (by rw [KSequent.addInpBlock, KSequent.addInput_comm]; exact ih)
  | @wbox _ Λ Δ _ hp => exact cimkDeriv_cast (.wbox (x ::ₘ Λ) Δ hp) (Multiset.cons_swap _ _ _) rfl
  | bdiam hAdd hp =>
    rw [KSequent.addInpForm, KSequent.addInput_comm]; exact .bdiam (kAddBlock_addInput hAdd x) hp
  | wdiam _ ih => exact .wdiam ih
  | rulek hMerge hPrem h₁ h₂ _ ih =>
    exact .rulek hMerge (kAddBlock_addInput hPrem x) (kAddBlock_addInput h₁ x)
      (kAddBlock_addInput h₂ x) ih

/-- Height-preserving input weakening `bwk` in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
theorem cimkDerivLe_bwk {h : ℕ} {Γ : KSequent P} (x : KInputElem P)
    (hd : CIMKDerivLe h Γ) : CIMKDerivLe h (Γ.addInput x) :=
  let ⟨_, hh', d⟩ := hd; ⟨_, hh', cimkDeriv_bwk x d⟩

/-- Exact-height prepending of an input context `Λ`. -/
theorem cimkDeriv_bwk_prepend {h : ℕ} {Γ : KSequent P} (Λ : KInputContext P)
    (hd : CIMKDeriv h Γ) : CIMKDeriv h (Γ.prependInputs Λ) := by
  induction Λ using Multiset.induction_on with
  | empty => simpa using hd
  | cons x Λ ih =>
    exact cimkDeriv_cast (cimkDeriv_bwk x ih) (Multiset.cons_add x Λ Γ.inputs).symm rfl

/-- Height-preserving prepending of an input context `Λ`. -/
theorem cimkDerivLe_bwk_prepend {h : ℕ} {Γ : KSequent P} (Λ : KInputContext P)
    (hd : CIMKDerivLe h Γ) : CIMKDerivLe h (Γ.prependInputs Λ) :=
  let ⟨_, hh', d⟩ := hd; ⟨_, hh', cimkDeriv_bwk_prepend Λ d⟩

private theorem cimkDeriv_wwk_exact {h : ℕ} {Λ : KInputContext P} (out : KOutputPart P)
    (d : CIMKDeriv h ⟨Λ, .none⟩) : CIMKDeriv h ⟨Λ, out⟩ := by
  generalize hΓ : (⟨Λ, .none⟩ : KSequent P) = Γ at d
  induction d generalizing Λ with
  | bbot Γ' =>
    exact cimkDeriv_cast (.bbot ⟨Γ'.inputs, out⟩) (congrArg KSequent.inputs hΓ).symm rfl
  | id _ _ | wland _ _ | wlorL _ | wlorR _ | wimp _ | wbox _ _ _ | wdiam _ =>
    cases congrArg KSequent.output hΓ
  | @bland _ Γ' _ _ _ ih =>
    rcases Γ' with ⟨Λ', _⟩; cases congrArg KSequent.output hΓ
    exact cimkDeriv_cast (.bland (Γ := ⟨Λ', out⟩) (ih rfl)) (congrArg KSequent.inputs hΓ).symm rfl
  | @blor _ _ Γ' _ _ _ _ ih₁ ih₂ =>
    rcases Γ' with ⟨Λ', _⟩; cases congrArg KSequent.output hΓ
    exact cimkDeriv_cast (.blor (Γ := ⟨Λ', out⟩) (ih₁ rfl) (ih₂ rfl))
      (congrArg KSequent.inputs hΓ).symm rfl
  | @bimp h₁ _ Γ' φ ψ hp₁ _ _ ih₂ =>
    rcases Γ' with ⟨Λ', _⟩; cases congrArg KSequent.output hΓ
    have hp₁' : CIMKDeriv h₁ ⟨(.form (φ.imp ψ)) ::ₘ (⟨Λ', out⟩ : KSequent P).prune.inputs,
        .form φ⟩ := by
      rcases out with _ | χ | B
      · exact hp₁
      · exact hp₁
      · exact cimkDeriv_cast (cimkDeriv_bwk (.block 0) hp₁) (Multiset.cons_swap _ _ _) rfl
    exact cimkDeriv_cast (.bimp (Γ := ⟨Λ', out⟩) hp₁' (ih₂ rfl))
      (congrArg KSequent.inputs hΓ).symm rfl
  | @bbox _ Γ' _ _ ih =>
    rcases Γ' with ⟨Λ', _⟩; cases congrArg KSequent.output hΓ
    exact cimkDeriv_cast (.bbox (Γ := ⟨Λ', out⟩) (ih rfl)) (congrArg KSequent.inputs hΓ).symm rfl
  | @bdiam _ Γ' Ω φ D hAdd hp _ =>
    have hΛ := (congrArg KSequent.inputs hΓ).symm
    have hΩout : Ω.output = .none := (congrArg KSequent.output hΓ).symm
    cases hAdd with
    | inp _ Δ =>
      rcases Γ' with ⟨Λ', _⟩
      exact cimkDeriv_cast (.bdiam (KAddBlock.inp ⟨Λ', out⟩ Δ) hp)
        (by simpa [KSequent.addInpBlock_inputs] using hΛ) rfl
    | out _ _ => cases hΩout
  | @rulek _ Γ' Γ₁ Γ₂ Γm B₁ B₂ Bm hMerge hPrem h₁ h₂ _ ih =>
    rcases kRulek_shape hMerge hPrem h₁ h₂ with
      ⟨⟨Λ', _⟩, Δ₁, Δ₂, rfl, rfl⟩ | ⟨_, _, _, _, hEq₂, _⟩
    · cases congrArg KSequent.output hΓ
      exact cimkDeriv_cast (CIMKDeriv.rulek_inp ⟨Λ', out⟩ Δ₁ Δ₂ (ih rfl))
        (congrArg KSequent.inputs hΓ).symm rfl
    · cases (congrArg KSequent.output hEq₂).symm.trans (congrArg KSequent.output hΓ).symm

/-- Height-preserving output weakening $\mathsf{wk}_\circ$ (`wwk`). -/
theorem cimkDerivLe_wwk {h : ℕ} {Λ : KInputContext P} (out : KOutputPart P)
    (hd : CIMKDerivLe h ⟨Λ, .none⟩) : CIMKDerivLe h ⟨Λ, out⟩ :=
  let ⟨_, hh', d⟩ := hd; ⟨_, hh', cimkDeriv_wwk_exact out d⟩

/-- Exact-height internal weakening inside an output block (`iwk`). -/
theorem cimkDeriv_iwk_out {h : ℕ} (Δ : KInputBlock P) {Λ : KInputContext P}
    {Θ : KInputBlock P} {ψ : Formula P} (hd : CIMKDeriv h ⟨Λ, .block ⟨Θ, ψ⟩⟩) :
    CIMKDeriv h ⟨Λ, .block ⟨Δ + Θ, ψ⟩⟩ := by
  generalize hΩ : (⟨Λ, .block ⟨Θ, ψ⟩⟩ : KSequent P) = Ω at hd
  induction hd generalizing Λ Θ ψ with
  | bbot Γ' =>
    exact cimkDeriv_cast (.bbot ⟨Γ'.inputs, .block ⟨Δ + Θ, ψ⟩⟩)
      (congrArg KSequent.inputs hΩ).symm rfl
  | id _ _ | wland _ _ | wlorL _ | wlorR _ | wimp _ | wbox _ _ _ | wdiam _ =>
    cases congrArg KSequent.output hΩ
  | @bland _ Γ' _ _ _ ih =>
    rcases Γ' with ⟨Λ', _⟩; cases congrArg KSequent.output hΩ
    exact cimkDeriv_cast (.bland (Γ := ⟨Λ', .block ⟨Δ + Θ, ψ⟩⟩) (ih rfl))
      (congrArg KSequent.inputs hΩ).symm rfl
  | @blor _ _ Γ' _ _ _ _ ih₁ ih₂ =>
    rcases Γ' with ⟨Λ', _⟩; cases congrArg KSequent.output hΩ
    exact cimkDeriv_cast (.blor (Γ := ⟨Λ', .block ⟨Δ + Θ, ψ⟩⟩) (ih₁ rfl) (ih₂ rfl))
      (congrArg KSequent.inputs hΩ).symm rfl
  | @bimp _ _ Γ' _ _ hp₁ _ _ ih₂ =>
    rcases Γ' with ⟨Λ', _⟩; cases congrArg KSequent.output hΩ
    exact cimkDeriv_cast (.bimp (Γ := ⟨Λ', .block ⟨Δ + Θ, ψ⟩⟩) hp₁ (ih₂ rfl))
      (congrArg KSequent.inputs hΩ).symm rfl
  | @bbox _ Γ' _ _ ih =>
    rcases Γ' with ⟨Λ', _⟩; cases congrArg KSequent.output hΩ
    exact cimkDeriv_cast (.bbox (Γ := ⟨Λ', .block ⟨Δ + Θ, ψ⟩⟩) (ih rfl))
      (congrArg KSequent.inputs hΩ).symm rfl
  | @bdiam _ Γ₀ _ φ D hAdd hp _ =>
    have hin := (congrArg KSequent.inputs hΩ).symm
    have hout := (congrArg KSequent.output hΩ).symm
    cases hAdd with
    | inp _ Δ' =>
      rcases Γ₀ with ⟨Λ0, _⟩; cases KSequent.addInpBlock_output Δ' _ ▸ hout
      exact cimkDeriv_cast (.bdiam (KAddBlock.inp ⟨Λ0, .block ⟨Δ + Θ, ψ⟩⟩ Δ') hp)
        (by simpa using hin) rfl
    | out Λ' _ =>
      cases KOutputPart.block.inj hout
      have hp' : CIMKDeriv _ ((KBlock.out ⟨Δ + Θ, ψ⟩).innerSequent.addInpForm φ) :=
        cimkDeriv_cast (cimkDeriv_bwk_prepend Δ.toInputs hp) (by
          simp only [KSequent.prependInputs_inputs, KSequent.addInpForm_inputs, KBlock.innerSequent,
            KOutBlock.toSequent, KInputBlock.toInputs, Multiset.map_add, Multiset.add_cons]) rfl
      exact cimkDeriv_cast (.bdiam (KAddBlock.out Λ' ⟨Δ + Θ, ψ⟩) hp') hin rfl
  | @rulek _ Γ' Γ₁ Γ₂ Γm B₁ B₂ Bm hMerge hPrem h₁ h₂ _ ih =>
    rcases kRulek_shape hMerge hPrem h₁ h₂ with
      ⟨⟨Λ', _⟩, Δ₁, Δ₂, rfl, rfl⟩ | ⟨Λ', Δ', Θ', ψ', hEq₂, hEqm⟩
    · cases congrArg KSequent.output hΩ
      exact cimkDeriv_cast (CIMKDeriv.rulek_inp ⟨Λ', .block ⟨Δ + Θ, ψ⟩⟩ Δ₁ Δ₂ (ih rfl))
        (congrArg KSequent.inputs hΩ).symm rfl
    · obtain ⟨rfl, rfl⟩ := KOutBlock.mk.inj (KOutputPart.block.inj
        ((congrArg KSequent.output hΩ).trans (congrArg KSequent.output hEq₂)))
      have hin : (.block Δ') ::ₘ Λ' = Λ :=
        (congrArg KSequent.inputs hEq₂).symm.trans (congrArg KSequent.inputs hΩ).symm
      have hadd : Δ + (Δ' + Θ) = Δ' + (Δ + Θ) := by ac_rfl
      exact cimkDeriv_cast (CIMKDeriv.rulek_out Λ' Δ' ⟨Δ + Θ, ψ⟩
        (hadd ▸ ih (Θ := Δ' + Θ) (hEqm ▸ rfl))) hin rfl

/-- Height-preserving internal weakening inside an output block (`iwk`). -/
theorem cimkDerivLe_iwk_out {h : ℕ} (Δ : KInputBlock P) {Λ : KInputContext P}
    {Θ : KInputBlock P} {ψ : Formula P} (hd : CIMKDerivLe h ⟨Λ, .block ⟨Θ, ψ⟩⟩) :
    CIMKDerivLe h ⟨Λ, .block ⟨Δ + Θ, ψ⟩⟩ :=
  let ⟨_, hh', d⟩ := hd; ⟨_, hh', cimkDeriv_iwk_out Δ d⟩

/-- The sequent $(\Box\Box\top \to \bot)^\bullet, \{(\Box\top)^\bullet\}, \{\bot^\circ\}$,
witnessing failure of $\mathsf{k}$-invertibility when one block is an output block. -/
def erratum2Counterexample (P : Type u) : KSequent P :=
  ⟨{.form (Formula.top.box.box.imp .bot), .block {Formula.top.box}}, .block ⟨0, .bot⟩⟩

/-- The merged premise $(\Box\Box\top \to \bot)^\bullet, \{(\Box\top)^\bullet, \bot^\circ\}$ of
applying $\mathsf{k}$ to `erratum2Counterexample`. -/
def erratum2Premise (P : Type u) : KSequent P :=
  ⟨{.form (Formula.top.box.box.imp .bot)}, .block ⟨{Formula.top.box}, .bot⟩⟩

/-- The conclusion `erratum2Counterexample` is derivable in
$\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
theorem cimkProves_erratum2Counterexample : CIMKProves (erratum2Counterexample P) := by
  let χ : Formula P := Formula.top.box.box.imp .bot
  obtain ⟨_, dboxTop⟩ := cimkProves_gen_ax (Formula.top.box : Formula P) 0
  have d1 : CIMKDeriv _ ⟨(.form χ) ::ₘ (⟨{.block {Formula.top.box}}, .block ⟨0, .bot⟩⟩ :
      KSequent P).prune.inputs, .form Formula.top.box.box⟩ :=
    cimkDeriv_cast (.wbox {.form χ, .block (0 : KInputBlock P)} {Formula.top.box}
      (cimkDeriv_cast dboxTop (by simp [KInputBlock.toInputs]) rfl))
      (by rw [KSequent.prune_mk_block]
          exact (Multiset.cons_swap (KInputElem.block {Formula.top.box}) (.form χ)
            ({.block (0 : KInputBlock P)})).trans
            (congrArg (Multiset.cons (.form χ))
              (Multiset.cons_swap (KInputElem.block {Formula.top.box}) (.block 0) 0)))
      rfl
  exact ⟨_, cimkDeriv_cast
    (.bimp (Γ := ⟨{.block {Formula.top.box}}, .block ⟨0, .bot⟩⟩) d1 (.bbot _)) rfl rfl⟩

private inductive Err2World where | w | u | u' deriving DecidableEq
private instance Err2World.instPreorder : Preorder Err2World where
  le a b := a = b ∨ (a = .u ∧ b = .u')
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with rfl | ⟨rfl, rfl⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨h, _⟩ <;> [exact Or.inr ⟨rfl, rfl⟩; exact absurd h (by decide)]
private theorem err2World_w_le {x : Err2World} (h : Err2World.w ≤ x) : x = .w := by
  rcases h with rfl | ⟨h, _⟩ <;> [rfl; exact absurd h (by decide)]
private theorem err2World_u'_le {x : Err2World} (h : Err2World.u' ≤ x) : x = .u' := by
  rcases h with rfl | ⟨h, _⟩ <;> [rfl; exact absurd h (by decide)]

/-- The merged premise `erratum2Premise` is NOT derivable in
$\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$, refuting unrestricted $\mathsf{k}$-invertibility
(Proposition 4.11) on output blocks. -/
theorem not_cimkProves_erratum2Premise : ¬ CIMKProves (erratum2Premise P) := by
  intro hp
  let F : ConstructiveNbhFrame Err2World :=
    ⟨fun x ↦ match x with | .w => {{.u}} | .u => ∅ | .u' => {{.u'}}⟩
  have hF : SatisfiesExtFrameConds {.K} F :=
    { continual := (isContinual_iff F).mpr fun x y ⟨a, ha⟩ hle ↦ by
        cases x <;> [rw [err2World_w_le hle]; simp [F] at ha; rw [err2World_u'_le hle]] <;>
          exact ⟨a, ha⟩
      nonempty_of_N := fun h ↦ by simp at h, not_empty_mem_of_P := fun h ↦ by simp at h
      mem_of_T := fun h ↦ by simp at h, inter_nonempty_of_D := fun h ↦ by simp at h
      inter_mem_of_K := fun _ x U₁ h₁ U₂ h₂ ↦ by
        cases x <;> simp only [F, Set.mem_singleton_iff] at h₁ h₂ ⊢ <;>
          [rw [h₁, h₂, Set.inter_self]; exact False.elim h₁; rw [h₁, h₂, Set.inter_self]] }
  let M : ConstructiveNbhModel P Err2World := ⟨F, fun _ ↦ ⊥⟩
  have hval := (frameValidates_iff F _).mp
    (imExtProves_sound_of_frameConds hF (cimkProves_sound hp)) M.val .w
  rw [erratum2Premise, KSequent.fint_def, KSequent.inputsFint_def, KOutputPart.fint_block,
    KOutBlock.fint_def, Multiset.map_singleton, KInputElem.fint_form,
    Formula.multisetBigAnd_singleton, Formula.multisetBigAnd_singleton, forces_imp] at hval
  have hImp : Forces M .w ((Formula.top.box.box.imp .bot).and Formula.top) := by
    rw [forces_and, forces_imp]
    refine ⟨fun v hv hbb ↦ ?_, (forces_top M .w).mpr trivial⟩
    rw [err2World_w_le hv, forces_box] at hbb
    obtain ⟨a, ha, haBox⟩ := hbb le_rfl; have ha_eq : a = {.u} := ha; rw [ha_eq] at haBox
    obtain ⟨_, hb, _⟩ := (forces_box M .u Formula.top).mp (haBox .u rfl) le_rfl; exact False.elim hb
  have hDiam := hval le_rfl hImp; rw [forces_diam] at hDiam
  obtain ⟨v, hv, hvImp⟩ := hDiam (v := .w) le_rfl {.u} (by simp [F])
  have hv_eq : v = .u := hv; subst hv_eq; rw [forces_imp] at hvImp
  have hu'Box : Forces M .u' (Formula.top.box.and Formula.top) := by
    rw [forces_and, forces_box]
    refine ⟨fun t ht ↦ ?_, (forces_top M .u').mpr trivial⟩
    rw [err2World_u'_le ht]
    exact ⟨{.u'}, by simp [M, F], fun q _ ↦ (forces_top M q).mpr trivial⟩
  exact (forces_bot M .u').mp (hvImp (Or.inr ⟨rfl, rfl⟩) hu'Box)

private theorem kMapBlock_cons {Δ : KInputBlock P} {bs bs' : Multiset (KInputBlock P)}
    (h : bs = Δ ::ₘ bs') : bs.map KInputElem.block = (.block Δ) ::ₘ bs'.map KInputElem.block := by
  rw [h, Multiset.map_cons]
private theorem kPrepend_prune_inputs (a : KInputContext P) (Γ : KSequent P) :
    (Γ.prependInputs a).prune.inputs = a + Γ.prune.inputs := by
  rcases Γ with ⟨b, _ | _ | _⟩ <;> simp [KSequent.prune, Multiset.add_cons]

private theorem cimkDerivLe_blockTransform_step (old_b new_b : Multiset (KInputBlock P)) {h : ℕ}
    (ih : ∀ {k : ℕ} {Γ' : KSequent P}, k < h →
      CIMKDerivLe k (Γ'.prependInputs (old_b.map .block)) →
      CIMKDerivLe k (Γ'.prependInputs (new_b.map .block)))
    {Γ : KSequent P} (hd : CIMKDerivLe h (Γ.prependInputs (old_b.map .block)))
    (hWbox : ∀ (Δ : KInputBlock P) (φ : Formula P) (k : ℕ), k + 1 ≤ h →
      Δ ∈ old_b → Γ.output = .form φ.box → CIMKDeriv k ⟨Δ.toInputs, .form φ⟩ →
      CIMKDerivLe (k + 1) (Γ.prependInputs (new_b.map .block)))
    (hBdiamBlk : ∀ (Λ' : KInputContext P) (φ : Formula P) (Δ : KInputBlock P) (k : ℕ),
      k + 1 ≤ h → Δ ∈ old_b → Γ.inputs = (.form φ.diam) ::ₘ Λ' →
      CIMKDeriv k ((KBlock.inp Δ).innerSequent.addInpForm φ) →
      CIMKDerivLe (k + 1) (Γ.prependInputs (new_b.map .block)))
    (hRulekBothOld : ∀ (Δ₁ Δ₂ : KInputBlock P) (old' : Multiset (KInputBlock P)) (k : ℕ),
      k + 1 ≤ h → old_b = Δ₂ ::ₘ Δ₁ ::ₘ old' →
      CIMKDeriv k ((Γ.prependInputs (old'.map .block)).addInpBlock (Δ₁ + Δ₂)) →
      CIMKDerivLe (k + 1) (Γ.prependInputs (new_b.map .block)))
    (hRulekOneOld : ∀ (Δ_old Δ_ctx : KInputBlock P) (old' : Multiset (KInputBlock P))
      (Λ' : KInputContext P) (k : ℕ), k + 1 ≤ h → old_b = Δ_old ::ₘ old' →
      Γ.inputs = (.block Δ_ctx) ::ₘ Λ' →
      CIMKDeriv k (((⟨Λ', Γ.output⟩ : KSequent P).prependInputs
        (old'.map .block)).addInpBlock (Δ_old + Δ_ctx)) →
      CIMKDerivLe (k + 1) (Γ.prependInputs (new_b.map .block)))
    (hRulekOutOld : ∀ (Δ Θ : KInputBlock P) (ψ : Formula P) (old' : Multiset (KInputBlock P))
      (k : ℕ), k + 1 ≤ h → old_b = Δ ::ₘ old' → Γ.output = .block ⟨Θ, ψ⟩ →
      CIMKDeriv k ((⟨Γ.inputs, .block ⟨Δ + Θ, ψ⟩⟩ : KSequent P).prependInputs (old'.map .block)) →
      CIMKDerivLe (k + 1) (Γ.prependInputs (new_b.map .block))) :
    CIMKDerivLe h (Γ.prependInputs (new_b.map .block)) := by
  classical
  obtain ⟨h', hh', d⟩ := hd
  generalize hS : Γ.prependInputs (old_b.map .block) = S at d
  rcases KSequent.ext_iff.mp hS with ⟨hin0, hout0⟩
  have fsplit : ∀ {φ : Formula P} {s t : KInputContext P},
      (.form φ) ::ₘ s = old_b.map .block + t →
      ∃ u, t = (.form φ) ::ₘ u ∧ s = old_b.map .block + u := fun he ↦ by
    rcases multiset_cons_eq_add_cases he with ⟨_, h1, _⟩ | h2
    · obtain ⟨_, _, h2⟩ := Multiset.mem_map.mp (h1 ▸ Multiset.mem_cons_self _ _); cases h2
    · exact h2
  have bmem : ∀ {Δ : KInputBlock P} {bs : Multiset (KInputBlock P)},
      KInputElem.block Δ ∈ bs.map KInputElem.block → ∃ bs', bs = Δ ::ₘ bs' := fun hm ↦ by
    obtain ⟨Δ', hm', hEq⟩ := Multiset.mem_map.mp hm; cases hEq
    exact Multiset.exists_cons_of_mem hm'
  let nb := new_b.map KInputElem.block
  cases d with
  | bbot _ =>
    obtain ⟨u, hu, _⟩ := fsplit (by simpa using hin0.symm)
    exact kdl_mk (Nat.zero_le h) (kcd_bot (by simp [hu]))
  | id _ p =>
    obtain ⟨u, hu, _⟩ := fsplit (by simpa using hin0.symm)
    exact kdl_mk (Nat.zero_le h) (kcd_var (by simp [hu]) hout0)
  | @bland k _ φ₀ ψ₀ hp =>
    obtain ⟨Λ', hΓ, hΓ₀⟩ := fsplit (by simpa using hin0.symm)
    have hr := ih (by omega) (Γ' := ((⟨Λ', Γ.output⟩ : KSequent P).addInpForm φ₀).addInpForm ψ₀)
      (kdl_mk le_rfl (cimkDeriv_cast hp (by
        simp only [KSequent.prependInputs_inputs, KSequent.addInpForm_inputs, hΓ₀]
        exact (Multiset.add_cons _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _)) |>.symm)
        hout0.symm))
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.bland (u := nb + Λ') (out := Γ.output)
      (φ := φ₀) (ψ := ψ₀) (cimkRes_cast hr (by
        simp only [KSequent.prependInputs_inputs, KSequent.addInpForm_inputs, Multiset.add_cons]
        rfl) rfl))
      (by simp only [KSequent.prependInputs_inputs, hΓ, Multiset.add_cons]; rfl) rfl)
  | @wland k₁ k₂ _ φ₀ ψ₀ hp₁ hp₂ =>
    rcases Γ with ⟨Γin, Γout⟩; dsimp only at hin0 hout0
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.wland
      (ih (by omega) (Γ' := ⟨Γin, .form φ₀⟩) (kdl_mk le_rfl (cimkDeriv_cast hp₁ hin0.symm rfl)))
      (ih (by omega) (Γ' := ⟨Γin, .form ψ₀⟩) (kdl_mk le_rfl (cimkDeriv_cast hp₂ hin0.symm rfl))))
      rfl hout0.symm)
  | @blor k₁ k₂ _ φ₀ ψ₀ hp₁ hp₂ =>
    obtain ⟨Λ', hΓ, hΓ₀⟩ := fsplit (by simpa using hin0.symm)
    have hr₁ := ih (by omega) (Γ' := (⟨Λ', Γ.output⟩ : KSequent P).addInpForm φ₀)
      (kdl_mk le_rfl (cimkDeriv_cast hp₁ (by
        simp only [KSequent.prependInputs_inputs, KSequent.addInpForm_inputs, hΓ₀]
        exact (Multiset.add_cons _ _ _).symm) hout0.symm))
    have hr₂ := ih (by omega) (Γ' := (⟨Λ', Γ.output⟩ : KSequent P).addInpForm ψ₀)
      (kdl_mk le_rfl (cimkDeriv_cast hp₂ (by
        simp only [KSequent.prependInputs_inputs, KSequent.addInpForm_inputs, hΓ₀]
        exact (Multiset.add_cons _ _ _).symm) hout0.symm))
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.blor (u := nb + Λ') (out := Γ.output)
      (φ := φ₀) (ψ := ψ₀) (cimkRes_cast hr₁ (Multiset.add_cons _ _ _) rfl)
      (cimkRes_cast hr₂ (Multiset.add_cons _ _ _) rfl))
      (by simp only [KSequent.prependInputs_inputs, hΓ, Multiset.add_cons]; rfl) rfl)
  | @wlorL k _ φ₀ ψ₀ hp =>
    rcases Γ with ⟨Γin, Γout⟩; dsimp only at hin0 hout0
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.wlorL
      (ih (by omega) (Γ' := ⟨Γin, .form φ₀⟩) (kdl_mk le_rfl (cimkDeriv_cast hp hin0.symm rfl))))
      rfl hout0.symm)
  | @wlorR k _ φ₀ ψ₀ hp =>
    rcases Γ with ⟨Γin, Γout⟩; dsimp only at hin0 hout0
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.wlorR
      (ih (by omega) (Γ' := ⟨Γin, .form ψ₀⟩) (kdl_mk le_rfl (cimkDeriv_cast hp hin0.symm rfl))))
      rfl hout0.symm)
  | @bimp k₁ k₂ Γ₀ φ₀ ψ₀ hp₁ hp₂ =>
    obtain ⟨Λ', hΓ, hΓ₀in⟩ := fsplit (by simpa using hin0.symm)
    have hΓ₀ : Γ₀ = (⟨Λ', Γ.output⟩ : KSequent P).prependInputs (old_b.map .block) :=
      KSequent.ext hΓ₀in hout0.symm
    have hr₁ := ih (by omega)
      (Γ' := ⟨(.form (φ₀.imp ψ₀)) ::ₘ (⟨Λ', Γ.output⟩ : KSequent P).prune.inputs, .form φ₀⟩)
      (kdl_mk le_rfl (cimkDeriv_cast hp₁ (by
        rw [hΓ₀, kPrepend_prune_inputs, KSequent.prependInputs_inputs]
        exact (Multiset.add_cons _ _ _).symm) rfl))
    have hr₂ := ih (by omega) (Γ' := (⟨Λ', Γ.output⟩ : KSequent P).addInpForm ψ₀)
      (kdl_mk le_rfl (cimkDeriv_cast hp₂ (by
        rw [hΓ₀, KSequent.addInpForm_inputs, KSequent.prependInputs_inputs]
        exact (Multiset.add_cons _ _ _).symm) hout0.symm))
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.bimp (u := nb + Λ') (out := Γ.output)
      (φ := φ₀) (ψ := ψ₀)
      (cimkRes_cast hr₁ (by
        rw [KSequent.prependInputs_inputs, kPrune_add_inputs, Multiset.add_cons]) rfl)
      (cimkRes_cast hr₂ (Multiset.add_cons _ _ _) rfl))
      (by simp only [KSequent.prependInputs_inputs, hΓ, Multiset.add_cons]; rfl) rfl)
  | @wimp k _ φ₀ ψ₀ hp =>
    rcases Γ with ⟨Γin, Γout⟩; dsimp only at hin0 hout0
    have hr := ih (by omega) (Γ' := ⟨(.form φ₀) ::ₘ Γin, .form ψ₀⟩) (kdl_mk le_rfl
      (cimkDeriv_cast hp (by
        rw [KSequent.prependInputs_inputs, ← hin0]; exact (Multiset.add_cons _ _ _).symm) rfl))
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.wimp
      (cimkRes_cast hr (Multiset.add_cons _ _ _) rfl)) rfl hout0.symm)
  | @bbox k _ φ₀ hp =>
    obtain ⟨Λ', hΓ, hΓ₀⟩ := fsplit (by simpa using hin0.symm)
    have hr := ih (by omega) (Γ' := (⟨Λ', Γ.output⟩ : KSequent P).addInpBlock {φ₀})
      (kdl_mk le_rfl (cimkDeriv_cast hp (by
        simp only [KSequent.addInpBlock_inputs, KSequent.prependInputs_inputs, hΓ₀]
        exact (Multiset.add_cons _ _ _).symm) hout0.symm))
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.bbox (u := nb + Λ') (out := Γ.output)
      (φ := φ₀) (cimkRes_cast hr (Multiset.add_cons _ _ _) rfl))
      (by simp only [KSequent.prependInputs_inputs, hΓ, Multiset.add_cons]; rfl) rfl)
  | @wbox k _ Δ₀ φ₀ hp =>
    rw [KSequent.prependInputs_inputs] at hin0
    rcases multiset_cons_eq_add_cases hin0.symm with ⟨_, h1, _⟩ | ⟨Λ', hΓ, _⟩
    · obtain ⟨_, hm', hEq⟩ := Multiset.mem_map.mp (h1 ▸ Multiset.mem_cons_self _ _); cases hEq
      exact (hWbox Δ₀ φ₀ k hh' hm' hout0 hp).mono hh'
    · exact kdl_mk hh' (cimkDeriv_cast (.wbox (nb + Λ') Δ₀ hp) (by
        rw [KSequent.prependInputs_inputs, hΓ]
        exact (Multiset.add_cons _ _ _).symm) hout0.symm)
  | @bdiam k _ Ω φ₀ _ hAdd hp =>
    obtain ⟨Λ', hΓ, hΩ⟩ := fsplit (by simpa using hin0.symm)
    cases hAdd with
    | inp _ Δ₀ =>
      rw [KSequent.addInpBlock_inputs] at hΩ
      rcases multiset_cons_eq_add_cases hΩ with ⟨_, h1, _⟩ | ⟨u, hΛ', _⟩
      · obtain ⟨_, hm', hEq⟩ := Multiset.mem_map.mp (h1 ▸ Multiset.mem_cons_self _ _); cases hEq
        exact (hBdiamBlk Λ' φ₀ Δ₀ k hh' hm' hΓ hp).mono hh'
      · exact kdl_mk hh' (cimkDeriv_cast (.bdiam (KAddBlock.inp ⟨nb + u, Γ.output⟩ Δ₀) hp) (by
          simp only [KSequent.prependInputs_inputs, KSequent.addInpForm_inputs,
            KSequent.addInpBlock_inputs, hΓ, hΛ', nb, ← Multiset.singleton_add]
          ac_rfl) rfl)
    | out _ B =>
      exact kdl_mk hh' (cimkDeriv_cast (.bdiam (KAddBlock.out (nb + Λ') B) hp)
        (by rw [KSequent.prependInputs_inputs, KSequent.addInpForm_inputs, hΓ]
            exact (Multiset.add_cons _ _ _).symm) hout0.symm)
  | @wdiam k _ _ hp =>
    rcases Γ with ⟨Γin, Γout⟩; dsimp only at hin0 hout0
    exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.wdiam (ih (by omega)
      (Γ' := ⟨Γin, .block ⟨0, _⟩⟩) (kdl_mk le_rfl (cimkDeriv_cast hp hin0.symm rfl))))
      rfl hout0.symm)
  | @rulek k _ _ _ _ _ _ _ hMerge hPrem h₁ h₂ hp =>
    rcases kRulek_shape hMerge hPrem h₁ h₂ with
      ⟨Γ₀', Δ₁, Δ₂, rfl, rfl⟩ | ⟨Λ₀, Δ₀, Θ₀, ψ₀, hEq₂, hEqm⟩
    · simp only [KSequent.addInpBlock_inputs, KSequent.prependInputs_inputs] at hin0
      rcases multiset_cons_eq_add_cases hin0.symm with ⟨w, h2old, hin1⟩ | ⟨Λ₁, hΓ, hin1⟩
      · obtain ⟨old', hold⟩ := bmem (h2old ▸ Multiset.mem_cons_self _ _)
        have hw : w = old'.map KInputElem.block :=
          multiset_cons_cancel (h2old.symm.trans (kMapBlock_cons hold))
        have hin1' : (.block Δ₁) ::ₘ Γ₀'.inputs = old'.map KInputElem.block + Γ.inputs := hw ▸ hin1
        rcases multiset_cons_eq_add_cases hin1' with ⟨w₁, h1old, hΓ₀'⟩ | ⟨Λ', hΓ, hΓ₀'⟩
        · obtain ⟨old₂, hold'⟩ := bmem (h1old ▸ Multiset.mem_cons_self _ _)
          have hw₁ : w₁ = old₂.map KInputElem.block :=
            multiset_cons_cancel (h1old.symm.trans (kMapBlock_cons hold'))
          exact (hRulekBothOld Δ₁ Δ₂ old₂ k hh' (hold.trans (by rw [hold']))
            (cimkDeriv_cast hp (by
              have heq := hw₁ ▸ hΓ₀'; rw [KSequent.addInpBlock_inputs, heq]; rfl)
              hout0.symm)).mono hh'
        · exact (hRulekOneOld Δ₂ Δ₁ old' Λ' k hh' hold hΓ (cimkDeriv_cast hp (by
            rw [KSequent.addInpBlock_inputs, KSequent.addInpBlock_inputs,
              Multiset.add_comm Δ₂ Δ₁, hΓ₀']; rfl) hout0.symm)).mono hh'
      · rcases multiset_cons_eq_add_cases hin1 with ⟨w₁, h1old, hΓ₀'⟩ | ⟨Λ', hΛ₁, hΓ₀'⟩
        · obtain ⟨old', hold⟩ := bmem (h1old ▸ Multiset.mem_cons_self _ _)
          have hw₁ : w₁ = old'.map KInputElem.block :=
            multiset_cons_cancel (h1old.symm.trans (kMapBlock_cons hold))
          exact (hRulekOneOld Δ₁ Δ₂ old' Λ₁ k hh' hold hΓ
            (cimkDeriv_cast hp (by
              have heq := hw₁ ▸ hΓ₀'; rw [KSequent.addInpBlock_inputs, heq]; rfl)
              hout0.symm)).mono hh'
        · have hr := ih (by omega) (Γ' := (⟨Λ', Γ.output⟩ : KSequent P).addInpBlock (Δ₁ + Δ₂))
            (kdl_mk le_rfl (cimkDeriv_cast hp (by
              simp only [KSequent.addInpBlock_inputs, KSequent.prependInputs_inputs, hΓ₀']
              exact (Multiset.add_cons _ _ _).symm) hout0.symm))
          exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.rulek_inp
            ((⟨Λ', Γ.output⟩ : KSequent P).prependInputs nb) Δ₁ Δ₂
            (cimkRes_cast hr (Multiset.add_cons _ _ _) rfl)) (by
              simp only [KSequent.addInpBlock_inputs, KSequent.prependInputs_inputs, hΓ, hΛ₁, nb,
                ← Multiset.singleton_add]
              ac_rfl) rfl)
    · have hin := (congrArg KSequent.inputs hEq₂).symm.trans hin0.symm
      have hout := (congrArg KSequent.output hEq₂).symm.trans hout0.symm
      dsimp only [KSequent.prependInputs_inputs, KSequent.prependInputs_output] at hin hout
      rcases multiset_cons_eq_add_cases hin with ⟨_, hold_mem, hΛ₀⟩ | ⟨Λ', hΓ, hΛ₀⟩
      · obtain ⟨old', hold⟩ := bmem (hold_mem ▸ Multiset.mem_cons_self _ _)
        have hΛ₀' := hΛ₀.trans (congrArg (· + Γ.inputs)
          (multiset_cons_cancel (hold_mem.symm.trans (kMapBlock_cons hold))))
        exact (hRulekOutOld Δ₀ Θ₀ ψ₀ old' k hh' hold hout.symm
          (cimkDeriv_cast hp (by rw [hEqm]; exact hΛ₀') (by rw [hEqm]; rfl))).mono hh'
      · have hr := ih (by omega) (Γ' := ⟨Λ', .block ⟨Δ₀ + Θ₀, ψ₀⟩⟩) (kdl_mk le_rfl
          (cimkDeriv_cast hp (by rw [hEqm]; exact hΛ₀) (by rw [hEqm]; rfl)))
        exact kReplCtx_dl.mono hh' (cimkRes_cast (kReplCtx_dl.rulek_out (nb + Λ') Δ₀ ⟨Θ₀, ψ₀⟩ hr)
          (by rw [KSequent.prependInputs_inputs, hΓ]; exact (Multiset.add_cons _ _ _).symm) hout)

/-- Height-preserving internal weakening inside an input block (`iwk`). -/
theorem cimkDerivLe_iwk_inp {h : ℕ} {Γ : KSequent P} (Δ Θ : KInputBlock P)
    (hd : CIMKDerivLe h (Γ.addInpBlock Θ)) : CIMKDerivLe h (Γ.addInpBlock (Δ + Θ)) := by
  induction h using Nat.strong_induction_on generalizing Γ Θ with
  | ind h ih =>
    have hd' : CIMKDerivLe h (Γ.prependInputs (({Θ} : Multiset (KInputBlock P)).map .block)) :=
      (kPrepend_singleton Γ Θ).symm ▸ hd
    have hres := cimkDerivLe_blockTransform_step {Θ} {Δ + Θ}
      (fun {k Γ'} hk hSub ↦ (kPrepend_singleton Γ' (Δ + Θ)).symm ▸
        ih k hk Θ ((kPrepend_singleton Γ' Θ) ▸ hSub)) hd'
      (fun Δ' φ k _ h1 hout hp ↦ by
        obtain rfl : Δ' = Θ := Multiset.mem_singleton.mp h1
        have hp' : CIMKDeriv k ⟨(Δ + Δ').toInputs, .form φ⟩ :=
          cimkDeriv_cast (cimkDeriv_bwk_prepend Δ.toInputs hp) (by simp) rfl
        exact kPrepend_singleton Γ (Δ + Δ') ▸ kdl_mk le_rfl
          (cimkDeriv_cast (.wbox Γ.inputs (Δ + Δ') hp') rfl hout.symm))
      (fun Λ' φ Δ' k _ h1 hΓ hp ↦ by
        obtain rfl : Δ' = Θ := Multiset.mem_singleton.mp h1
        have hp' : CIMKDeriv k ((KBlock.inp (Δ + Δ')).innerSequent.addInpForm φ) :=
          cimkDeriv_cast (cimkDeriv_bwk_prepend Δ.toInputs hp) (by
            simp [KBlock.innerSequent, Multiset.add_cons]) rfl
        exact kPrepend_singleton Γ (Δ + Δ') ▸ kdl_mk le_rfl (cimkDeriv_cast
          (.bdiam (KAddBlock.inp ⟨Λ', Γ.output⟩ (Δ + Δ')) hp')
          (by simp [hΓ, Multiset.cons_swap]) rfl))
      (fun _ _ _ _ _ hold _ ↦ absurd (congrArg Multiset.card hold) (by simp))
      (fun Δ_old Δ_ctx old' Λ' k _ hold hΓ hp ↦ by
        obtain rfl : Δ_old = Θ := Multiset.mem_singleton.mp (hold ▸ Multiset.mem_cons_self _ _)
        obtain rfl : old' = 0 :=
          Multiset.card_eq_zero.mp (by simpa using congrArg Multiset.card hold)
        have hr := ih k (by omega) (Δ_old + Δ_ctx) (kdl_mk le_rfl (cimkDeriv_cast hp (by simp) rfl))
        exact kPrepend_singleton Γ (Δ + Δ_old) ▸ cimkRes_cast (kReplCtx_dl.rulek_inp
          ⟨Λ', Γ.output⟩ (Δ + Δ_old) Δ_ctx (cimkRes_cast hr (by simp [add_assoc]) rfl))
          (by simp only [KSequent.addInpBlock_inputs, hΓ, Multiset.cons_swap]) rfl)
      (fun Δ' Θ' ψ old' k _ hold hout hp ↦ by
        obtain rfl : Δ' = Θ := Multiset.mem_singleton.mp (hold ▸ Multiset.mem_cons_self _ _)
        obtain rfl : old' = 0 :=
          Multiset.card_eq_zero.mp (by simpa using congrArg Multiset.card hold)
        have hp' := cimkDeriv_iwk_out Δ (cimkDeriv_cast hp (by simp) rfl)
        exact kPrepend_singleton Γ (Δ + Δ') ▸ kdl_mk le_rfl (cimkDeriv_cast
          (.rulek_out Γ.inputs (Δ + Δ') ⟨Θ', ψ⟩ (by simpa [add_assoc] using hp')) rfl hout.symm))
    exact kPrepend_singleton Γ (Δ + Θ) ▸ hres

private theorem cimkDeriv_inv_rulek_out_aux {h₀ : ℕ} {Λ : KInputContext P}
    {Δ Θ Ξ : KInputBlock P} {ψ : Formula P}
    (hd : CIMKDeriv h₀ ⟨(.block Ξ) ::ₘ Λ, .block ⟨Δ + Θ, ψ⟩⟩) :
    CIMKDerivLe (h₀ + 1) ⟨(.block (Δ + Ξ)) ::ₘ Λ, .block ⟨Θ, ψ⟩⟩ := by
  classical
  generalize hΩ : (⟨(.block Ξ) ::ₘ Λ, .block ⟨Δ + Θ, ψ⟩⟩ : KSequent P) = Ω at hd
  induction hd generalizing Λ Δ Θ Ξ ψ with
  | bbot _ =>
    obtain ⟨m₀, _, hm₁⟩ := multiset_cons_ne_elim (by simp) (congrArg KSequent.inputs hΩ).symm
    exact kdl_mk (Nat.zero_le _) (kcd_bot (by simp [hm₁]))
  | id _ _ | wland _ _ | wlorL _ | wlorR _ | wimp _ | wbox _ _ _ | wdiam _ =>
    cases congrArg KSequent.output hΩ
  | @bland _ Γ' φ χ _ ih =>
    have hout := congrArg KSequent.output hΩ
    obtain ⟨m₀, hm₀, hm₁⟩ := multiset_cons_ne_elim (by simp) (congrArg KSequent.inputs hΩ).symm
    have d := ih (Λ := (.form χ) ::ₘ (.form φ) ::ₘ m₀) (Δ := Δ) (Θ := Θ) (Ξ := Ξ) (ψ := ψ)
      (KSequent.ext (by
        rw [KSequent.addInpForm_inputs, KSequent.addInpForm_inputs, hm₀]
        simp only [← Multiset.singleton_add]; ac_rfl) hout)
    exact cimkRes_cast (kReplCtx_dl.bland (u := (.block (Δ + Ξ)) ::ₘ m₀) (out := .block ⟨Θ, ψ⟩)
      (φ := φ) (ψ := χ) (cimkRes_cast d (by simp only [← Multiset.singleton_add]; ac_rfl) rfl))
      (by rw [hm₁, Multiset.cons_swap]) rfl
  | @blor _ _ Γ' φ χ _ _ ih₁ ih₂ =>
    have hout := congrArg KSequent.output hΩ
    obtain ⟨m₀, hm₀, hm₁⟩ := multiset_cons_ne_elim (by simp) (congrArg KSequent.inputs hΩ).symm
    have d₁ := ih₁ (Λ := (.form φ) ::ₘ m₀) (Δ := Δ) (Θ := Θ) (Ξ := Ξ) (ψ := ψ)
      (KSequent.ext (by simp [hm₀, Multiset.cons_swap]) hout)
    have d₂ := ih₂ (Λ := (.form χ) ::ₘ m₀) (Δ := Δ) (Θ := Θ) (Ξ := Ξ) (ψ := ψ)
      (KSequent.ext (by simp [hm₀, Multiset.cons_swap]) hout)
    have hbl := kReplCtx_dl.blor (u := (.block (Δ + Ξ)) ::ₘ m₀) (out := .block ⟨Θ, ψ⟩)
      (φ := φ) (ψ := χ) (cimkRes_cast d₁ (Multiset.cons_swap _ _ _) rfl)
      (cimkRes_cast d₂ (Multiset.cons_swap _ _ _) rfl)
    have hRes : CIMKDerivLe _ ⟨(.block (Δ + Ξ)) ::ₘ Λ, .block ⟨Θ, ψ⟩⟩ :=
      cimkRes_cast hbl (by rw [hm₁, Multiset.cons_swap]) rfl
    exact hRes.mono (by omega)
  | @bimp h₁ _ Γ' φ χ hp₁ _ _ ih₂ =>
    have hout := congrArg KSequent.output hΩ
    obtain ⟨m₀, hm₀, hm₁⟩ := multiset_cons_ne_elim (by simp) (congrArg KSequent.inputs hΩ).symm
    have hpr : Γ'.prune.inputs = (.block 0) ::ₘ (.block Ξ) ::ₘ m₀ := by
      rcases Γ' with ⟨_, _⟩; cases hout; exact congrArg (Multiset.cons (.block 0)) hm₀
    have hp₁' : CIMKDerivLe h₁
        ((⟨(.form (φ.imp χ)) ::ₘ (.block 0) ::ₘ m₀, .form φ⟩ : KSequent P).addInpBlock Ξ) :=
      kdl_mk le_rfl (cimkDeriv_cast hp₁ (by
        rw [hpr]; simp only [KSequent.addInpBlock_inputs, ← Multiset.singleton_add]; ac_rfl) rfl)
    have hp₁'' : CIMKDerivLe h₁ ⟨(.form (φ.imp χ)) ::ₘ
        (⟨(.block (Δ + Ξ)) ::ₘ m₀, .block ⟨Θ, ψ⟩⟩ : KSequent P).prune.inputs, .form φ⟩ :=
      cimkRes_cast (cimkDerivLe_iwk_inp Δ Ξ hp₁')
        (by simp only [KSequent.addInpBlock_inputs, KSequent.prune_mk_block,
              ← Multiset.singleton_add]; ac_rfl) rfl
    have d₂ := ih₂ (Λ := (.form χ) ::ₘ m₀) (Δ := Δ) (Θ := Θ) (Ξ := Ξ) (ψ := ψ)
      (KSequent.ext (by simp [hm₀, Multiset.cons_swap]) hout)
    have hbi := kReplCtx_dl.bimp (u := (.block (Δ + Ξ)) ::ₘ m₀) (out := .block ⟨Θ, ψ⟩)
      (φ := φ) (ψ := χ) (hp₁''.mono (Nat.le_succ _))
      (cimkRes_cast d₂ (Multiset.cons_swap _ _ _) rfl)
    have hRes : CIMKDerivLe _ ⟨(.block (Δ + Ξ)) ::ₘ Λ, .block ⟨Θ, ψ⟩⟩ :=
      cimkRes_cast hbi (by rw [hm₁, Multiset.cons_swap]) rfl
    exact hRes.mono (by omega)
  | @bbox _ Γ' φ _ ih =>
    have hout := congrArg KSequent.output hΩ
    obtain ⟨m₀, hm₀, hm₁⟩ := multiset_cons_ne_elim (by simp) (congrArg KSequent.inputs hΩ).symm
    have d := ih (Λ := (.block {φ}) ::ₘ m₀) (Δ := Δ) (Θ := Θ) (Ξ := Ξ) (ψ := ψ)
      (KSequent.ext (by simp [hm₀, Multiset.cons_swap]) hout)
    exact cimkRes_cast (kReplCtx_dl.bbox (u := (.block (Δ + Ξ)) ::ₘ m₀) (out := .block ⟨Θ, ψ⟩)
      (φ := φ) (cimkRes_cast d (Multiset.cons_swap _ _ _) rfl))
      (by rw [hm₁, Multiset.cons_swap]) rfl
  | @bdiam _ _ _ φ D hAdd hp =>
    have hin := (congrArg KSequent.inputs hΩ).symm
    have hout := (congrArg KSequent.output hΩ).symm
    cases hAdd with
    | inp _ Δ' =>
      obtain ⟨m₀, hm₀, hm₁⟩ := multiset_cons_ne_elim (by simp) hin.symm
      by_cases hEq : Δ' = Ξ
      · subst hEq
        have hm' := (multiset_cons_cancel (KSequent.addInpBlock_inputs _ _ ▸ hm₁)).symm
        have hp' : CIMKDeriv _ ((KBlock.inp (Δ + Δ')).innerSequent.addInpForm φ) :=
          cimkDeriv_cast (cimkDeriv_bwk_prepend Δ.toInputs hp)
            (by simp [KBlock.innerSequent, Multiset.add_cons]) rfl
        exact kdl_mk (Nat.le_succ _) (cimkDeriv_cast
          (.bdiam (KAddBlock.inp ⟨m₀, .block ⟨Θ, ψ⟩⟩ (Δ + Δ')) hp')
          (by simp [hm₀, hm', Multiset.cons_swap]) rfl)
      · obtain ⟨m₁, _, hmr⟩ := multiset_cons_ne_elim (fun h ↦ hEq (KInputElem.block.inj h)) hm₁
        exact kdl_mk (Nat.le_succ _) (cimkDeriv_cast
          (.bdiam (KAddBlock.inp ⟨(.block (Δ + Ξ)) ::ₘ m₁, .block ⟨Θ, ψ⟩⟩ Δ') hp)
          (by simp [hm₀, hmr, Multiset.cons_swap]) rfl)
    | out Λ' _ =>
      obtain ⟨m₀, hm₀, _⟩ := multiset_cons_ne_elim (by simp) hin.symm
      cases KOutputPart.block.inj hout
      have hp' : CIMKDeriv _ ((KBlock.out ⟨(Δ + Ξ) + Θ, ψ⟩).innerSequent.addInpForm φ) :=
        cimkDeriv_cast (cimkDeriv_bwk_prepend Ξ.toInputs hp) (by
          simp only [KSequent.prependInputs_inputs, KSequent.addInpForm_inputs, KBlock.innerSequent,
            KOutBlock.toSequent, KInputBlock.toInputs, Multiset.map_add, ← Multiset.singleton_add]
          ac_rfl) rfl
      exact kdl_mk le_rfl (cimkDeriv_cast (.rulek_out ((.form φ.diam) ::ₘ m₀) (Δ + Ξ) ⟨Θ, ψ⟩
        (.bdiam (KAddBlock.out m₀ ⟨(Δ + Ξ) + Θ, ψ⟩) hp')) (by simp [hm₀]) rfl)
  | @rulek _ _ _ _ _ _ _ _ hMerge hPrem h₁ h₂ hp ih =>
    rcases kRulek_shape hMerge hPrem h₁ h₂ with
      ⟨Γ₀, Δ₁, Δ₂, rfl, rfl⟩ | ⟨Λ', Δ', Θ', ψ', hEq₂, hEqm⟩
    · have hin := (congrArg KSequent.inputs hΩ).symm
      have hout := (congrArg KSequent.output hΩ).symm
      simp only [KSequent.addInpBlock_inputs, KSequent.addInpBlock_output] at hin hout
      rcases multiset_cons2_eq_cons hin with ⟨h2, hΛ⟩ | ⟨h1, hΛ⟩ | ⟨r₀, hr₀, hm⟩
      · obtain rfl := KInputElem.block.inj h2
        have d := ih (Λ := Γ₀.inputs) (Δ := Δ) (Θ := Θ) (Ξ := Δ₁ + Δ₂) (ψ := ψ)
          (KSequent.ext rfl hout.symm)
        have hadd : Δ + (Δ₁ + Δ₂) = Δ₁ + (Δ + Δ₂) := by ac_rfl
        exact cimkRes_cast (kReplCtx_dl.rulek_inp ⟨Γ₀.inputs, .block ⟨Θ, ψ⟩⟩ Δ₁ (Δ + Δ₂)
          (hadd ▸ d)) (by simp only [KSequent.addInpBlock_inputs, hΛ, Multiset.cons_swap]) rfl
      · obtain rfl := KInputElem.block.inj h1
        have d := ih (Λ := Γ₀.inputs) (Δ := Δ) (Θ := Θ) (Ξ := Δ₁ + Δ₂) (ψ := ψ)
          (KSequent.ext rfl hout.symm)
        have hadd : Δ + (Δ₁ + Δ₂) = (Δ + Δ₁) + Δ₂ := (add_assoc _ _ _).symm
        exact cimkRes_cast (kReplCtx_dl.rulek_inp ⟨Γ₀.inputs, .block ⟨Θ, ψ⟩⟩ (Δ + Δ₁) Δ₂
          (hadd ▸ d)) (by simp only [KSequent.addInpBlock_inputs, hΛ, Multiset.cons_swap]) rfl
      · have d := ih (Λ := (.block (Δ₁ + Δ₂)) ::ₘ r₀) (Δ := Δ) (Θ := Θ) (Ξ := Ξ) (ψ := ψ)
          (KSequent.ext (by rw [KSequent.addInpBlock_inputs, hr₀, Multiset.cons_swap]) hout.symm)
        have hrk := kReplCtx_dl.rulek_inp ⟨(.block (Δ + Ξ)) ::ₘ r₀, .block ⟨Θ, ψ⟩⟩ Δ₁ Δ₂
          (cimkRes_cast d (Multiset.cons_swap _ _ _) rfl)
        exact cimkRes_cast hrk (by
          rw [hm]; simp only [KSequent.addInpBlock_inputs, ← Multiset.singleton_add]; ac_rfl) rfl
    · have hin := (congrArg KSequent.inputs hEq₂).symm.trans (congrArg KSequent.inputs hΩ).symm
      obtain ⟨hΘ', rfl⟩ := KOutBlock.mk.inj
        (KOutputPart.block.inj ((congrArg KSequent.output hEq₂).symm.trans
          (congrArg KSequent.output hΩ).symm))
      by_cases hEq : Δ' = Ξ
      · subst hEq
        have hΛ := multiset_cons_cancel hin
        have hadd : Δ' + Θ' = (Δ + Δ') + Θ := by rw [hΘ']; ac_rfl
        exact kdl_mk (Nat.le_succ _)
          (.rulek_out Λ (Δ + Δ') ⟨Θ, ψ'⟩ (hΛ ▸ hadd ▸ hEqm ▸ hp))
      · obtain ⟨m₀, hm₀, hm₁⟩ := multiset_cons_ne_elim (fun h ↦ hEq (KInputElem.block.inj h)) hin
        have hadd : Δ' + Θ' = Δ + (Δ' + Θ) := by rw [hΘ']; ac_rfl
        have d := ih (Λ := m₀) (Δ := Δ) (Θ := Δ' + Θ) (Ξ := Ξ) (ψ := ψ')
          (hEqm ▸ KSequent.ext hm₀.symm (by simp [hadd]))
        exact cimkRes_cast (kReplCtx_dl.rulek_out ((.block (Δ + Ξ)) ::ₘ m₀) Δ' ⟨Θ, ψ'⟩ d)
          (by rw [hm₁, Multiset.cons_swap]) rfl

/-- Proposition 4.11 (`\label{prop:k-hp-adm}`, sharp repair): rule $\mathsf{k}$ is
height-preserving invertible whenever both merged blocks are input blocks. -/
theorem cimkDerivLe_inv_rulek_inp :
    ∀ {h : ℕ} {Γ : KSequent P} {Δ₁ Δ₂ : KInputBlock P},
      CIMKDerivLe h ((Γ.addInpBlock Δ₁).addInpBlock Δ₂) →
        CIMKDerivLe h (Γ.addInpBlock (Δ₁ + Δ₂)) := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro Γ Δ₁ Δ₂ hd
    have hd' : CIMKDerivLe h (Γ.prependInputs (({Δ₂, Δ₁} : Multiset (KInputBlock P)).map .block)) :=
      (kPrepend_pair Γ Δ₁ Δ₂).symm ▸ hd
    have hres := cimkDerivLe_blockTransform_step {Δ₂, Δ₁} {Δ₁ + Δ₂}
      (fun {k Γ'} hk hSub ↦ (kPrepend_singleton Γ' (Δ₁ + Δ₂)).symm ▸
        ih k hk ((kPrepend_pair Γ' Δ₁ Δ₂) ▸ hSub)) hd'
      (fun Δ' φ k _ hmem hout hp ↦ by
        rcases Multiset.mem_cons.mp hmem with rfl | hmem'
        · have hp' : CIMKDeriv k ⟨(Δ₁ + Δ').toInputs, .form φ⟩ :=
            cimkDeriv_cast (cimkDeriv_bwk_prepend Δ₁.toInputs hp) (by simp) rfl
          exact kPrepend_singleton Γ (Δ₁ + Δ') ▸ kdl_mk le_rfl
            (cimkDeriv_cast (.wbox Γ.inputs (Δ₁ + Δ') hp') rfl hout.symm)
        · obtain rfl : Δ' = Δ₁ := Multiset.mem_singleton.mp hmem'
          have hp' : CIMKDeriv k ⟨(Δ' + Δ₂).toInputs, .form φ⟩ :=
            cimkDeriv_cast (cimkDeriv_bwk_prepend Δ₂.toInputs hp)
              (by simp [add_comm Δ' Δ₂]) rfl
          exact kPrepend_singleton Γ (Δ' + Δ₂) ▸ kdl_mk le_rfl
            (cimkDeriv_cast (.wbox Γ.inputs (Δ' + Δ₂) hp') rfl hout.symm))
      (fun Λ' φ Δ' k _ hmem hΓ hp ↦ by
        rcases Multiset.mem_cons.mp hmem with rfl | hmem'
        · have hp' : CIMKDeriv k ((KBlock.inp (Δ₁ + Δ')).innerSequent.addInpForm φ) :=
            cimkDeriv_cast (cimkDeriv_bwk_prepend Δ₁.toInputs hp)
              (by simp [KBlock.innerSequent, Multiset.add_cons]) rfl
          exact kPrepend_singleton Γ (Δ₁ + Δ') ▸ kdl_mk le_rfl (cimkDeriv_cast
            (.bdiam (KAddBlock.inp ⟨Λ', Γ.output⟩ (Δ₁ + Δ')) hp')
            (by simp [hΓ, Multiset.cons_swap]) rfl)
        · obtain rfl : Δ' = Δ₁ := Multiset.mem_singleton.mp hmem'
          have hp' : CIMKDeriv k ((KBlock.inp (Δ' + Δ₂)).innerSequent.addInpForm φ) :=
            cimkDeriv_cast (cimkDeriv_bwk_prepend Δ₂.toInputs hp)
              (by simp [KBlock.innerSequent, Multiset.add_cons, add_comm Δ' Δ₂]) rfl
          exact kPrepend_singleton Γ (Δ' + Δ₂) ▸ kdl_mk le_rfl (cimkDeriv_cast
            (.bdiam (KAddBlock.inp ⟨Λ', Γ.output⟩ (Δ' + Δ₂)) hp')
            (by simp [hΓ, Multiset.cons_swap]) rfl))
      (fun Δa Δb _ k _ hold hp ↦ by
        rcases multiset_cons2_eq_pair hold with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
        · exact kdl_mk (Nat.le_succ _) (cimkDeriv_cast hp (by
            simp [KSequent.prependInputs_inputs, add_comm Δa Δb]) rfl)
        · exact kdl_mk (Nat.le_succ _) (cimkDeriv_cast hp (by
            simp [KSequent.prependInputs_inputs, add_comm Δa Δb]) rfl))
      (fun Δ_old Δ_ctx _ Λ' k _ hold hΓ hp ↦ by
        rcases multiset_cons_eq_pair hold with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hr := ih k (by omega) (kdl_mk le_rfl (cimkDeriv_cast hp (by simp) rfl) :
            CIMKDerivLe k (((⟨Λ', Γ.output⟩ : KSequent P).addInpBlock Δ₁).addInpBlock
              (Δ_old + Δ_ctx)))
          exact kPrepend_singleton Γ (Δ₁ + Δ_old) ▸ cimkRes_cast (kReplCtx_dl.rulek_inp
            ⟨Λ', Γ.output⟩ (Δ₁ + Δ_old) Δ_ctx (cimkRes_cast hr (by simp [add_assoc]) rfl))
            (by simp only [KSequent.addInpBlock_inputs, hΓ, Multiset.cons_swap]) rfl
        · have hr := ih k (by omega) (kdl_mk le_rfl (cimkDeriv_cast hp (by simp) rfl) :
            CIMKDerivLe k (((⟨Λ', Γ.output⟩ : KSequent P).addInpBlock Δ₂).addInpBlock
              (Δ_old + Δ_ctx)))
          exact kPrepend_singleton Γ (Δ_old + Δ₂) ▸ cimkRes_cast (kReplCtx_dl.rulek_inp
            ⟨Λ', Γ.output⟩ (Δ_old + Δ₂) Δ_ctx
            (cimkRes_cast hr (by simp only [KSequent.addInpBlock_inputs]; ac_rfl) rfl))
            (by simp only [KSequent.addInpBlock_inputs, hΓ, Multiset.cons_swap]) rfl)
      (fun Δ' Θ ψ _ k _ hold hout hp ↦ by
        rcases multiset_cons_eq_pair hold with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have d := cimkDeriv_inv_rulek_out_aux (Λ := Γ.inputs) (Δ := Δ') (Θ := Θ) (Ξ := Δ₁)
            (ψ := ψ) (cimkDeriv_cast hp (by simp) rfl)
          exact kPrepend_singleton Γ (Δ₁ + Δ') ▸ cimkRes_cast d (by simp [add_comm]) hout.symm
        · have d := cimkDeriv_inv_rulek_out_aux (Λ := Γ.inputs) (Δ := Δ') (Θ := Θ) (Ξ := Δ₂)
            (ψ := ψ) (cimkDeriv_cast hp (by simp) rfl)
          exact kPrepend_singleton Γ (Δ' + Δ₂) ▸ cimkRes_cast d (by simp) hout.symm)
    exact kPrepend_singleton Γ (Δ₁ + Δ₂) ▸ hres

end KCoreHelpers

end Papers.arxiv_2606_31870

end
