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

public import Papers.arxiv_2606_31870.StructuralCut
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Decidability of $\mathsf{IM}$ and $\mathsf{WM}$, and Properties of $\mathcal{C}_{\mathsf{WM}}$

This module formalizes Theorem 3.14 and the remaining proof-theoretic
results of Section 3.3 of Dalmonte and de Groot (`arXiv:2606.31870`):
weighted sequent complexity $C(\Gamma)$, sequent support $\mathrm{Set}(\Gamma)$, contraction-based
support invariance, subformula preservation, loop-checked computable proof search for
$\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$ yielding decidability of $\mathsf{IM}$
and $\mathsf{WM}$, failure of empty-block elimination in $\mathcal{C}_{\mathsf{WM}}$, empty-block
avoidance in $\mathcal{C}_{\mathsf{WM}}$ derivations of formulas, coincidence of the
$\Diamond$-free fragments of $\mathsf{IM}$ and $\mathsf{WM}$, and separation of their $\Box$-free
fragments.

## Main declarations

- `Papers.arxiv_2606_31870.Formula.weightedComplexity`,
  `Papers.arxiv_2606_31870.Sequent.weightedComplexity`: weighted complexity measure $C(\Gamma)$
  and strict decrease theorems for all rules except $\to^\bullet$.
- `Papers.arxiv_2606_31870.SeqItem`, `Papers.arxiv_2606_31870.Sequent.support`,
  `Papers.arxiv_2606_31870.Sequent.subItems`, `Papers.arxiv_2606_31870.Sequent.dedupInputs`,
  `Papers.arxiv_2606_31870.RulePremise`: finite sequent support, subformula item closure,
  support invariance (`calcDerivLe_congr_support`), and subformula preservation.
- `Papers.arxiv_2606_31870.decideCalc`, `Papers.arxiv_2606_31870.decideCIM`,
  `Papers.arxiv_2606_31870.decideCWM`, `Papers.arxiv_2606_31870.decideCIM_eq_true_iff`,
  `Papers.arxiv_2606_31870.decideCWM_eq_true_iff`,
  `Papers.arxiv_2606_31870.instDecidableCIMProves`,
  `Papers.arxiv_2606_31870.instDecidableCWMProves`,
  `Papers.arxiv_2606_31870.instDecidableIMProves`,
  `Papers.arxiv_2606_31870.instDecidableWMProves`: loop-checked computable decision procedures
  and `Decidable` instances (Theorem 3.14).
- `Papers.arxiv_2606_31870.cwm_elim_not_admissible`,
  `Papers.arxiv_2606_31870.Sequent.NoEmptyBlock`,
  `Papers.arxiv_2606_31870.CWMNoEmptyDeriv`, `Papers.arxiv_2606_31870.Sequent.IsDiamFree`,
  `Papers.arxiv_2606_31870.cimDeriv_to_cwmDeriv_of_isDiamFree`,
  `Papers.arxiv_2606_31870.imProves_iff_wmProves_of_isDiamFree`,
  `Papers.arxiv_2606_31870.im_wm_distinct_boxFree`: Section 3.3 properties of
  $\mathcal{C}_{\mathsf{WM}}$ and fragment comparisons with $\mathcal{C}_{\mathsf{IM}}$.

## Source correspondence

- `calculus_IM_revision.tex` (`\label{th:decidability}`, lines 1766--1844): all declarations
  listed above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u

private theorem dl_mk {P : Type u} {m : CalcMode} {h k : ℕ} {Γ : Sequent P} (hk : k ≤ h)
    (hd : CalcDeriv m k Γ) : CalcDerivLe m h Γ := (calcDerivLe_def m h Γ).mpr ⟨k, hk, hd⟩
private theorem dl_un {P : Type u} {m : CalcMode} {h : ℕ} {Γ : Sequent P}
    (hd : CalcDerivLe m h Γ) : ∃ k ≤ h, CalcDeriv m k Γ := (calcDerivLe_def m h Γ).mp hd
private theorem cp_mk {P : Type u} {m : CalcMode} {k : ℕ} {Γ : Sequent P}
    (hd : CalcDeriv m k Γ) : CalcProves m Γ := (calcProves_def m Γ).mpr ⟨k, hd⟩
private theorem cp_un {P : Type u} {m : CalcMode} {Γ : Sequent P}
    (hp : CalcProves m Γ) : ∃ k : ℕ, CalcDeriv m k Γ := (calcProves_def m Γ).mp hp
private theorem cd_cast {P : Type u} {m : CalcMode} {h : ℕ} {Γ Δ : Sequent P}
    (d : CalcDeriv m h Γ) (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) :
    CalcDeriv m h Δ := Sequent.ext hi ho ▸ d
private theorem dl_cast {P : Type u} {m : CalcMode} {h : ℕ} {Γ Δ : Sequent P}
    (d : CalcDerivLe m h Γ) (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) :
    CalcDerivLe m h Δ := Sequent.ext hi ho ▸ d

/-! ### Weighted Complexity Measure -/

section WeightedComplexity

variable {P : Type u}

namespace Formula

/-- Weighted complexity $c'(\varphi)$ for termination analysis, assigning weight `2` to modal
operators and `1` to binary connectives. -/
def weightedComplexity : Formula P → ℕ
  | .var _ | .bot => 0
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.weightedComplexity + ψ.weightedComplexity + 1
  | .box φ | .diam φ => φ.weightedComplexity + 2

@[simp, grind =] theorem weightedComplexity_var (p : P) :
    (Formula.var p).weightedComplexity = 0 := by rfl
@[simp, grind =] theorem weightedComplexity_bot :
    (Formula.bot : Formula P).weightedComplexity = 0 := by rfl
@[simp, grind =] theorem weightedComplexity_and (φ ψ : Formula P) :
    (φ.and ψ).weightedComplexity = φ.weightedComplexity + ψ.weightedComplexity + 1 := by rfl
@[simp, grind =] theorem weightedComplexity_or (φ ψ : Formula P) :
    (φ.or ψ).weightedComplexity = φ.weightedComplexity + ψ.weightedComplexity + 1 := by rfl
@[simp, grind =] theorem weightedComplexity_imp (φ ψ : Formula P) :
    (φ.imp ψ).weightedComplexity = φ.weightedComplexity + ψ.weightedComplexity + 1 := by rfl
@[simp, grind =] theorem weightedComplexity_box (φ : Formula P) :
    φ.box.weightedComplexity = φ.weightedComplexity + 2 := by rfl
@[simp, grind =] theorem weightedComplexity_diam (φ : Formula P) :
    φ.diam.weightedComplexity = φ.weightedComplexity + 2 := by rfl

end Formula

namespace InputBlock

/-- Weighted complexity $c'(\mathcal{B}^\bullet)$ of an input block. -/
def weightedComplexity : InputBlock P → ℕ
  | .empty => 1
  | .inp φ => φ.weightedComplexity + 1

@[simp, grind =] theorem weightedComplexity_empty :
    (.empty : InputBlock P).weightedComplexity = 1 := by rfl
@[simp, grind =] theorem weightedComplexity_inp (φ : Formula P) :
    (inp φ).weightedComplexity = φ.weightedComplexity + 1 := by rfl

end InputBlock

namespace InputElem

/-- Weighted complexity of an input element. -/
def weightedComplexity : InputElem P → ℕ
  | .form φ => φ.weightedComplexity
  | .block B => B.weightedComplexity

@[simp, grind =] theorem weightedComplexity_form (φ : Formula P) :
    (form φ).weightedComplexity = φ.weightedComplexity := by rfl
@[simp, grind =] theorem weightedComplexity_block (B : InputBlock P) :
    (block B).weightedComplexity = B.weightedComplexity := by rfl

end InputElem

namespace OutputPart

/-- Weighted complexity of an output component. -/
def weightedComplexity : OutputPart P → ℕ
  | .none => 0
  | .form φ => φ.weightedComplexity
  | .block φ => φ.weightedComplexity + 1

@[simp, grind =] theorem weightedComplexity_none :
    (.none : OutputPart P).weightedComplexity = 0 := by rfl
@[simp, grind =] theorem weightedComplexity_form (φ : Formula P) :
    (form φ).weightedComplexity = φ.weightedComplexity := by rfl
@[simp, grind =] theorem weightedComplexity_block (φ : Formula P) :
    (block φ).weightedComplexity = φ.weightedComplexity + 1 := by rfl

end OutputPart

namespace Sequent

/-- Weighted complexity $C(\Gamma)$ of a sequent, summing the weights of its input multiset and
output component. -/
def weightedComplexity (Γ : Sequent P) : ℕ :=
  (Γ.inputs.map InputElem.weightedComplexity).sum + Γ.output.weightedComplexity

/-- Definitional expansion of `Sequent.weightedComplexity`. -/
theorem weightedComplexity_def (Γ : Sequent P) :
    Γ.weightedComplexity =
      (Γ.inputs.map InputElem.weightedComplexity).sum + Γ.output.weightedComplexity := by rfl

@[simp] theorem weightedComplexity_mk (Λ : InputContext P) (out : OutputPart P) :
    (⟨Λ, out⟩ : Sequent P).weightedComplexity =
      (Λ.map InputElem.weightedComplexity).sum + out.weightedComplexity := by rfl

@[simp] theorem weightedComplexity_addInput (x : InputElem P) (Γ : Sequent P) :
    (Γ.addInput x).weightedComplexity = x.weightedComplexity + Γ.weightedComplexity := by
  simp only [weightedComplexity_def, addInput_inputs, addInput_output, Multiset.map_cons,
    Multiset.sum_cons]
  exact Nat.add_assoc _ _ _

@[simp] theorem weightedComplexity_addInpForm (φ : Formula P) (Γ : Sequent P) :
    (Γ.addInpForm φ).weightedComplexity = φ.weightedComplexity + Γ.weightedComplexity := by
  rw [show Γ.addInpForm φ = Γ.addInput (.form φ) from rfl, weightedComplexity_addInput,
    InputElem.weightedComplexity_form]

@[simp] theorem weightedComplexity_addInpBlock (B : InputBlock P) (Γ : Sequent P) :
    (Γ.addInpBlock B).weightedComplexity = B.weightedComplexity + Γ.weightedComplexity := by
  rw [show Γ.addInpBlock B = Γ.addInput (.block B) from rfl, weightedComplexity_addInput,
    InputElem.weightedComplexity_block]

end Sequent

/-- Rule $\land^\bullet$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_bland_lt (Γ : Sequent P) (φ ψ : Formula P) :
    ((Γ.addInpForm φ).addInpForm ψ).weightedComplexity <
      (Γ.addInpForm (φ.and ψ)).weightedComplexity := by
  simp only [Sequent.weightedComplexity_addInpForm, Formula.weightedComplexity_and]; omega

/-- Left premise of $\land^\circ$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_wland_left_lt (Λ : InputContext P) (φ ψ : Formula P) :
    (⟨Λ, .form φ⟩ : Sequent P).weightedComplexity <
      (⟨Λ, .form (φ.and ψ)⟩ : Sequent P).weightedComplexity := by
  simp only [Sequent.weightedComplexity_mk, OutputPart.weightedComplexity_form,
    Formula.weightedComplexity_and]; omega

/-- Right premise of $\land^\circ$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_wland_right_lt (Λ : InputContext P) (φ ψ : Formula P) :
    (⟨Λ, .form ψ⟩ : Sequent P).weightedComplexity <
      (⟨Λ, .form (φ.and ψ)⟩ : Sequent P).weightedComplexity := by
  simp only [Sequent.weightedComplexity_mk, OutputPart.weightedComplexity_form,
    Formula.weightedComplexity_and]; omega

/-- Left premise of $\lor^\bullet$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_blor_left_lt (Γ : Sequent P) (φ ψ : Formula P) :
    (Γ.addInpForm φ).weightedComplexity < (Γ.addInpForm (φ.or ψ)).weightedComplexity := by
  simp only [Sequent.weightedComplexity_addInpForm, Formula.weightedComplexity_or]; omega

/-- Right premise of $\lor^\bullet$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_blor_right_lt (Γ : Sequent P) (φ ψ : Formula P) :
    (Γ.addInpForm ψ).weightedComplexity < (Γ.addInpForm (φ.or ψ)).weightedComplexity := by
  simp only [Sequent.weightedComplexity_addInpForm, Formula.weightedComplexity_or]; omega

/-- Left rule $\lor^\circ$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_wlorL_lt (Λ : InputContext P) (φ ψ : Formula P) :
    (⟨Λ, .form φ⟩ : Sequent P).weightedComplexity <
      (⟨Λ, .form (φ.or ψ)⟩ : Sequent P).weightedComplexity := by
  simp only [Sequent.weightedComplexity_mk, OutputPart.weightedComplexity_form,
    Formula.weightedComplexity_or]; omega

/-- Right rule $\lor^\circ$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_wlorR_lt (Λ : InputContext P) (φ ψ : Formula P) :
    (⟨Λ, .form ψ⟩ : Sequent P).weightedComplexity <
      (⟨Λ, .form (φ.or ψ)⟩ : Sequent P).weightedComplexity := by
  simp only [Sequent.weightedComplexity_mk, OutputPart.weightedComplexity_form,
    Formula.weightedComplexity_or]; omega

/-- Rule $\to^\circ$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_wimp_lt (Λ : InputContext P) (φ ψ : Formula P) :
    (⟨(.form φ) ::ₘ Λ, .form ψ⟩ : Sequent P).weightedComplexity <
      (⟨Λ, .form (φ.imp ψ)⟩ : Sequent P).weightedComplexity := by
  simp only [Sequent.weightedComplexity_mk, Multiset.map_cons, Multiset.sum_cons,
    InputElem.weightedComplexity_form, OutputPart.weightedComplexity_form,
    Formula.weightedComplexity_imp]; omega

/-- Rule $\Box^\bullet$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_bbox_lt (Γ : Sequent P) (φ : Formula P) :
    (Γ.addInpBlock (.inp φ)).weightedComplexity < (Γ.addInpForm φ.box).weightedComplexity := by
  simp only [Sequent.weightedComplexity_addInpBlock, InputBlock.weightedComplexity_inp,
    Sequent.weightedComplexity_addInpForm, Formula.weightedComplexity_box]; omega

/-- Rule $\Box^\circ$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_wbox_lt (Λ : InputContext P) (B : InputBlock P) (φ : Formula P) :
    (⟨B.toInputs, .form φ⟩ : Sequent P).weightedComplexity <
      (⟨(.block B) ::ₘ Λ, .form φ.box⟩ : Sequent P).weightedComplexity := by
  cases B <;> simp only [InputBlock.toInputs_empty, InputBlock.toInputs_inp,
    Sequent.weightedComplexity_mk, Multiset.map_zero, Multiset.sum_zero, Multiset.map_cons,
    Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton,
    InputElem.weightedComplexity_form, InputElem.weightedComplexity_block,
    InputBlock.weightedComplexity_empty, InputBlock.weightedComplexity_inp,
    OutputPart.weightedComplexity_form, Formula.weightedComplexity_box] <;> omega

/-- Rule $\Diamond^\bullet$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_bdiam_lt {Γ Ω : Sequent P} {φ : Formula P} {D : Block P}
    (hAdd : AddBlock Γ D Ω) :
    (D.innerSequent.addInpForm φ).weightedComplexity <
      (Ω.addInpForm φ.diam).weightedComplexity := by
  cases hAdd with
  | inp Γ B =>
    cases B <;> simp only [InputBlock.toBlock_empty, InputBlock.toBlock_inp,
      Block.innerSequent_empty, Block.innerSequent_inp, Sequent.weightedComplexity_addInpForm,
      Sequent.weightedComplexity_addInpBlock, Sequent.weightedComplexity_mk,
      Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton, Multiset.sum_singleton,
      InputElem.weightedComplexity_form, InputBlock.weightedComplexity_empty,
      InputBlock.weightedComplexity_inp, OutputPart.weightedComplexity_none,
      Formula.weightedComplexity_diam] <;> omega
  | out Λ ψ =>
    simp only [Block.innerSequent_out, Sequent.weightedComplexity_addInpForm,
      Sequent.weightedComplexity_mk, Multiset.map_zero, Multiset.sum_zero,
      OutputPart.weightedComplexity_form, OutputPart.weightedComplexity_block,
      Formula.weightedComplexity_diam]; omega

/-- Rule $\Diamond^\circ$ strictly decreases weighted sequent complexity. -/
theorem weightedComplexity_wdiam_lt (Λ : InputContext P) (φ : Formula P) :
    (⟨Λ, .block φ⟩ : Sequent P).weightedComplexity <
      (⟨Λ, .form φ.diam⟩ : Sequent P).weightedComplexity := by
  simp only [Sequent.weightedComplexity_mk, OutputPart.weightedComplexity_block,
    OutputPart.weightedComplexity_form, Formula.weightedComplexity_diam]; omega

end WeightedComplexity

/-! ### Sequent Support, Support Invariance, and Subformula Closure -/

section SupportAndSubformulas

/-- Marked sequent items forming the finite support $\mathrm{Set}(\Gamma)$ of a sequent. -/
inductive SeqItem (P : Type u) : Type u where
  /-- Input formula item $\varphi^\bullet$. -/ | inpForm (φ : Formula P)
  /-- Input block item $\mathcal{B}^\bullet$. -/ | inpBlock (B : InputBlock P)
  /-- Top-level output formula item $\varphi^\circ$. -/ | outForm (φ : Formula P)
  /-- Output block item $\{\varphi^\circ\}$. -/ | outBlock (φ : Formula P)
  deriving DecidableEq

namespace SeqItem

variable {P : Type u}

/-- Converts an `InputElem P` into the corresponding `SeqItem P`. -/
def ofInputElem : InputElem P → SeqItem P
  | .form φ => .inpForm φ
  | .block B => .inpBlock B

@[simp, grind =] theorem ofInputElem_form (φ : Formula P) :
    ofInputElem (.form φ) = .inpForm φ := by rfl
@[simp, grind =] theorem ofInputElem_block (B : InputBlock P) :
    ofInputElem (.block B) = .inpBlock B := by rfl

/-- Injectivity of `SeqItem.ofInputElem`. -/
theorem ofInputElem_injective : Function.Injective (ofInputElem (P := P))
  | .form _, .form _, h => by cases h; rfl
  | .block _, .block _, h => by cases h; rfl

@[simp] theorem ofInputElem_inj {x y : InputElem P} :
    ofInputElem x = ofInputElem y ↔ x = y := ofInputElem_injective.eq_iff

private def form? : SeqItem P → Option (Formula P)
  | .inpForm φ => some φ
  | .inpBlock (.inp φ) => some φ
  | .inpBlock .empty => none
  | .outForm φ => some φ
  | .outBlock φ => some φ

end SeqItem

namespace OutputPart

variable {P : Type u}

/-- Finite set of `SeqItem P` contributed by an output component (empty for `.none`). -/
def items : OutputPart P → Finset (SeqItem P)
  | .none => ∅
  | .form φ => {.outForm φ}
  | .block φ => {.outBlock φ}

@[simp] theorem items_none : (.none : OutputPart P).items = ∅ := by rfl
@[simp] theorem items_form (φ : Formula P) : (form φ).items = {.outForm φ} := by rfl
@[simp] theorem items_block (φ : Formula P) : (block φ).items = {.outBlock φ} := by rfl

private theorem notMem_items_inpForm (out : OutputPart P) (φ : Formula P) :
    SeqItem.inpForm φ ∉ out.items := by cases out <;> simp
private theorem notMem_items_inpBlock (out : OutputPart P) (B : InputBlock P) :
    SeqItem.inpBlock B ∉ out.items := by cases out <;> simp

end OutputPart

namespace Sequent

variable {P : Type u} [DecidableEq P]

/-- Finite support $\mathrm{Set}(\Gamma)$ of marked formulas and blocks occurring in `Γ`, ignoring
multiplicities. -/
def support (Γ : Sequent P) : Finset (SeqItem P) :=
  (Γ.inputs.map SeqItem.ofInputElem).toFinset ∪ Γ.output.items

/-- Definitional expansion of `Sequent.support`. -/
theorem support_def (Γ : Sequent P) :
    Γ.support = (Γ.inputs.map SeqItem.ofInputElem).toFinset ∪ Γ.output.items := by rfl

@[simp] theorem mem_support_inpForm (Γ : Sequent P) (φ : Formula P) :
    SeqItem.inpForm φ ∈ Γ.support ↔ InputElem.form φ ∈ Γ.inputs := by
  simp only [support_def, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_map,
    OutputPart.notMem_items_inpForm, or_false]
  exact ⟨fun ⟨x, hx, h⟩ ↦ by cases x <;> cases h; exact hx, fun h ↦ ⟨.form φ, h, rfl⟩⟩

@[simp] theorem mem_support_inpBlock (Γ : Sequent P) (B : InputBlock P) :
    SeqItem.inpBlock B ∈ Γ.support ↔ InputElem.block B ∈ Γ.inputs := by
  simp only [support_def, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_map,
    OutputPart.notMem_items_inpBlock, or_false]
  exact ⟨fun ⟨x, hx, h⟩ ↦ by cases x <;> cases h; exact hx, fun h ↦ ⟨.block B, h, rfl⟩⟩

private theorem mem_support_out_iff (Γ : Sequent P) {it : SeqItem P}
    (hno : ∀ x : InputElem P, SeqItem.ofInputElem x ≠ it) :
    it ∈ Γ.support ↔ it ∈ Γ.output.items := by
  simp only [support_def, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨fun h ↦ h.elim (fun ⟨x, _, he⟩ ↦ False.elim (hno x he)) id, Or.inr⟩

@[simp] theorem mem_support_outForm (Γ : Sequent P) (φ : Formula P) :
    SeqItem.outForm φ ∈ Γ.support ↔ Γ.output = .form φ := by
  rw [mem_support_out_iff Γ (fun x ↦ by cases x <;> simp)]
  rcases h : Γ.output with _ | ψ | ψ <;> simp [eq_comm]

@[simp] theorem mem_support_outBlock (Γ : Sequent P) (φ : Formula P) :
    SeqItem.outBlock φ ∈ Γ.support ↔ Γ.output = .block φ := by
  rw [mem_support_out_iff Γ (fun x ↦ by cases x <;> simp)]
  rcases h : Γ.output with _ | ψ | ψ <;> simp [eq_comm]

/-- Two sequents with equal support have the same output component and the same input elements up
to multiplicity. -/
theorem eq_of_support_eq {Γ Δ : Sequent P} (h : Γ.support = Δ.support) :
    Γ.output = Δ.output ∧ ∀ x : InputElem P, x ∈ Γ.inputs ↔ x ∈ Δ.inputs := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rcases hOut : Γ.output with _ | φ | φ
    · rcases hOut' : Δ.output with _ | ψ | ψ
      · rfl
      · have hm : SeqItem.outForm ψ ∈ Γ.support := h ▸ (mem_support_outForm Δ ψ).mpr hOut'
        rw [mem_support_outForm, hOut] at hm; cases hm
      · have hm : SeqItem.outBlock ψ ∈ Γ.support := h ▸ (mem_support_outBlock Δ ψ).mpr hOut'
        rw [mem_support_outBlock, hOut] at hm; cases hm
    · exact ((mem_support_outForm Δ φ).mp (h ▸ (mem_support_outForm Γ φ).mpr hOut)).symm
    · exact ((mem_support_outBlock Δ φ).mp (h ▸ (mem_support_outBlock Γ φ).mpr hOut)).symm
  · cases x with
    | form φ => rw [← mem_support_inpForm Γ φ, ← mem_support_inpForm Δ φ, h]
    | block B => rw [← mem_support_inpBlock Γ B, ← mem_support_inpBlock Δ B, h]

/-- Canonicalized sequent with duplicate input elements removed. -/
def dedupInputs (Γ : Sequent P) : Sequent P := ⟨Γ.inputs.dedup, Γ.output⟩

/-- Definitional expansion of `Sequent.dedupInputs`. -/
theorem dedupInputs_def (Γ : Sequent P) :
    Γ.dedupInputs = ⟨Γ.inputs.dedup, Γ.output⟩ := by rfl

@[simp] theorem dedupInputs_inputs (Γ : Sequent P) :
    Γ.dedupInputs.inputs = Γ.inputs.dedup := by rfl
@[simp] theorem dedupInputs_output (Γ : Sequent P) :
    Γ.dedupInputs.output = Γ.output := by rfl

@[simp] theorem support_dedupInputs (Γ : Sequent P) :
    Γ.dedupInputs.support = Γ.support := by
  ext item; cases item <;> simp [Multiset.mem_dedup]

end Sequent

private theorem calcDerivLe_absorb_of_mem {P : Type u} {m : CalcMode} {h : ℕ}
    {x : InputElem P} {Λ : InputContext P} {out : OutputPart P} (hx : x ∈ Λ)
    (hd : CalcDerivLe m h ⟨x ::ₘ Λ, out⟩) : CalcDerivLe m h ⟨Λ, out⟩ := by
  obtain ⟨Λ', hΛ⟩ := Multiset.exists_cons_of_mem hx
  have h1 : CalcDerivLe m h (((⟨Λ', out⟩ : Sequent P).addInput x).addInput x) :=
    dl_cast hd (congrArg (x ::ₘ ·) hΛ) rfl
  exact dl_cast (calcDerivLe_bctr m x h1) hΛ.symm rfl

private theorem calcDerivLe_absorb_subset {P : Type u} {m : CalcMode} {h : ℕ}
    {Ξ Λ : InputContext P} {out : OutputPart P} (hsub : ∀ x ∈ Ξ, x ∈ Λ)
    (hd : CalcDerivLe m h ⟨Ξ + Λ, out⟩) : CalcDerivLe m h ⟨Λ, out⟩ := by
  induction Ξ using Multiset.induction_on with
  | empty => simpa using hd
  | cons x Ξ' ih =>
    have hx : x ∈ Ξ' + Λ := Multiset.mem_add.mpr (Or.inr (hsub x (Multiset.mem_cons_self _ _)))
    exact ih (fun y hy ↦ hsub y (Multiset.mem_cons_of_mem hy))
      (calcDerivLe_absorb_of_mem hx (by simpa [Multiset.cons_add] using hd))

/-- Height-preserving support monotonicity: if `Γ` and `Δ` have the same output component and every
input element of `Γ` occurs in `Δ`, then derivability at height at most `h` transfers from `Γ` to
`Δ`. -/
theorem calcDerivLe_of_support_subset {P : Type u} (m : CalcMode) {h : ℕ} {Γ Δ : Sequent P}
    (hout : Γ.output = Δ.output) (hsub : ∀ x ∈ Γ.inputs, x ∈ Δ.inputs)
    (hd : CalcDerivLe m h Γ) : CalcDerivLe m h Δ := by
  have hp := calcDerivLe_prependInputs m Δ.inputs hd
  have heq : Γ.prependInputs Δ.inputs = ⟨Γ.inputs + Δ.inputs, Δ.output⟩ := by
    ext1
    · simp only [Sequent.prependInputs_inputs, Multiset.add_comm]
    · simp only [Sequent.prependInputs_output, hout]
  simpa using calcDerivLe_absorb_subset hsub (heq ▸ hp)

/-- Height-preserving support invariance: sequents with equal support have the same bounded-height
derivability. -/
theorem calcDerivLe_congr_support {P : Type u} [DecidableEq P] (m : CalcMode) {h : ℕ}
    {Γ Δ : Sequent P} (hsupp : Γ.support = Δ.support) :
    CalcDerivLe m h Γ ↔ CalcDerivLe m h Δ := by
  obtain ⟨hout, hmem⟩ := Sequent.eq_of_support_eq hsupp
  exact ⟨calcDerivLe_of_support_subset m hout (fun x hx ↦ (hmem x).mp hx),
    calcDerivLe_of_support_subset m hout.symm (fun x hx ↦ (hmem x).mpr hx)⟩

/-- Sequents with equal support have the same derivability. -/
theorem calcProves_congr_support {P : Type u} [DecidableEq P] (m : CalcMode) {Γ Δ : Sequent P}
    (hsupp : Γ.support = Δ.support) : CalcProves m Γ ↔ CalcProves m Δ := by
  simp only [calcProves_iff_exists_le]
  exact exists_congr fun _ ↦ calcDerivLe_congr_support m hsupp

/-- Bounded-height derivability is invariant under input deduplication. -/
theorem calcDerivLe_dedupInputs_iff {P : Type u} [DecidableEq P] (m : CalcMode) (h : ℕ)
    (Γ : Sequent P) : CalcDerivLe m h Γ.dedupInputs ↔ CalcDerivLe m h Γ :=
  calcDerivLe_congr_support m (Sequent.support_dedupInputs Γ)

section SubItemClosure

variable {P : Type u} [DecidableEq P]

/-- Finite set of all marked sequent items constructed from subformulas of `φ`. -/
def Formula.subItems (φ : Formula P) : Finset (SeqItem P) :=
  φ.subformulas.biUnion fun ψ ↦ {.inpForm ψ, .inpBlock (.inp ψ), .outForm ψ, .outBlock ψ}

/-- Definitional expansion of `Formula.subItems`. -/
theorem Formula.subItems_def (φ : Formula P) :
    φ.subItems = φ.subformulas.biUnion fun ψ ↦
      {.inpForm ψ, .inpBlock (.inp ψ), .outForm ψ, .outBlock ψ} := by rfl

/-- Finite set of marked sequent items contributed by an input element. -/
def InputElem.subItems : InputElem P → Finset (SeqItem P)
  | .form φ => φ.subItems
  | .block .empty => {.inpBlock .empty}
  | .block (.inp φ) => φ.subItems

@[simp] theorem InputElem.subItems_form (φ : Formula P) :
    (form φ).subItems = φ.subItems := by rfl
@[simp] theorem InputElem.subItems_block_empty :
    (block (.empty : InputBlock P)).subItems = {.inpBlock .empty} := by rfl
@[simp] theorem InputElem.subItems_block_inp (φ : Formula P) :
    (block (.inp φ)).subItems = φ.subItems := by rfl

/-- Finite set of marked sequent items contributed by an output component. -/
def OutputPart.subItems : OutputPart P → Finset (SeqItem P)
  | .none => ∅
  | .form φ | .block φ => φ.subItems

@[simp] theorem OutputPart.subItems_none : (.none : OutputPart P).subItems = ∅ := by rfl
@[simp] theorem OutputPart.subItems_form (φ : Formula P) :
    (form φ).subItems = φ.subItems := by rfl
@[simp] theorem OutputPart.subItems_block (φ : Formula P) :
    (block φ).subItems = φ.subItems := by rfl

/-- Finite subformula-item universe of a sequent `Γ₀`, containing the empty input block and all
marked subformulas of formulas occurring in `Γ₀`. -/
def Sequent.subItems (Γ₀ : Sequent P) : Finset (SeqItem P) :=
  insert (.inpBlock .empty) (Γ₀.inputs.toFinset.biUnion InputElem.subItems ∪ Γ₀.output.subItems)

/-- Definitional expansion of `Sequent.subItems`. -/
theorem Sequent.subItems_def (Γ₀ : Sequent P) :
    Γ₀.subItems = insert (.inpBlock .empty)
      (Γ₀.inputs.toFinset.biUnion InputElem.subItems ∪ Γ₀.output.subItems) := by rfl

private theorem mem_subItems_of_mem_subformulas {φ ψ : Formula P} (h : ψ ∈ φ.subformulas) :
    SeqItem.inpForm ψ ∈ φ.subItems ∧ SeqItem.inpBlock (.inp ψ) ∈ φ.subItems ∧
      SeqItem.outForm ψ ∈ φ.subItems ∧ SeqItem.outBlock ψ ∈ φ.subItems := by
  simp only [Formula.subItems_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨⟨ψ, h, Or.inl rfl⟩, ⟨ψ, h, Or.inr (Or.inl rfl)⟩,
    ⟨ψ, h, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨ψ, h, Or.inr (Or.inr (Or.inr rfl))⟩⟩

/-- Every item in `Γ₀.support` belongs to `Γ₀.subItems`. -/
theorem Sequent.support_subset_subItems (Γ₀ : Sequent P) : Γ₀.support ⊆ Γ₀.subItems := by
  intro item hitem
  rw [Sequent.subItems_def, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
  cases item with
  | inpForm φ =>
    exact Or.inr (Or.inl ⟨.form φ, Multiset.mem_toFinset.mpr
      ((Sequent.mem_support_inpForm Γ₀ φ).mp hitem),
      (mem_subItems_of_mem_subformulas (Formula.mem_subformulas_self φ)).1⟩)
  | inpBlock B =>
    have hmem := (Sequent.mem_support_inpBlock Γ₀ B).mp hitem
    cases B with
    | empty => exact Or.inl rfl
    | inp φ =>
      exact Or.inr (Or.inl ⟨.block (.inp φ), Multiset.mem_toFinset.mpr hmem,
        (mem_subItems_of_mem_subformulas (Formula.mem_subformulas_self φ)).2.1⟩)
  | outForm φ =>
    have hOut := (Sequent.mem_support_outForm Γ₀ φ).mp hitem
    exact Or.inr (Or.inr (by simp [hOut, (mem_subItems_of_mem_subformulas
      (Formula.mem_subformulas_self φ)).2.2.1]))
  | outBlock φ =>
    have hOut := (Sequent.mem_support_outBlock Γ₀ φ).mp hitem
    exact Or.inr (Or.inr (by simp [hOut, (mem_subItems_of_mem_subformulas
      (Formula.mem_subformulas_self φ)).2.2.2]))

private def IsSubItemClosed (U : Finset (SeqItem P)) : Prop :=
  SeqItem.inpBlock .empty ∈ U ∧
    ∀ {it : SeqItem P} {φ ψ : Formula P}, it ∈ U → it.form? = some φ → ψ ∈ φ.subformulas →
      SeqItem.inpForm ψ ∈ U ∧ SeqItem.inpBlock (.inp ψ) ∈ U ∧
        SeqItem.outForm ψ ∈ U ∧ SeqItem.outBlock ψ ∈ U

private theorem subItems_isSubItemClosed (Γ₀ : Sequent P) : IsSubItemClosed Γ₀.subItems := by
  refine ⟨Finset.mem_insert_self _ _, fun {it φ ψ} hit hform hψ ↦ ?_⟩
  have htrans : ∀ {χ : Formula P}, it ∈ χ.subItems →
      SeqItem.inpForm ψ ∈ χ.subItems ∧ SeqItem.inpBlock (.inp ψ) ∈ χ.subItems ∧
        SeqItem.outForm ψ ∈ χ.subItems ∧ SeqItem.outBlock ψ ∈ χ.subItems := by
    intro χ hitχ
    simp only [Formula.subItems_def, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hitχ
    rcases hitχ with ⟨θ, hθ, hEq⟩
    have hθφ : θ = φ := by rcases hEq with rfl | rfl | rfl | rfl <;> exact Option.some.inj hform
    exact mem_subItems_of_mem_subformulas (Formula.subformulas_subset_of_mem hθ (hθφ ▸ hψ))
  have wrap : ∀ {S : Finset (SeqItem P)}, (∀ z ∈ S, z ∈ Γ₀.subItems) →
      SeqItem.inpForm ψ ∈ S ∧ SeqItem.inpBlock (.inp ψ) ∈ S ∧
        SeqItem.outForm ψ ∈ S ∧ SeqItem.outBlock ψ ∈ S →
      SeqItem.inpForm ψ ∈ Γ₀.subItems ∧ SeqItem.inpBlock (.inp ψ) ∈ Γ₀.subItems ∧
        SeqItem.outForm ψ ∈ Γ₀.subItems ∧ SeqItem.outBlock ψ ∈ Γ₀.subItems :=
    fun hS h ↦ ⟨hS _ h.1, hS _ h.2.1, hS _ h.2.2.1, hS _ h.2.2.2⟩
  rw [Sequent.subItems_def, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion] at hit
  rcases hit with rfl | (⟨x, hx, hix⟩ | hOut)
  · cases hform
  · have hxS : ∀ z ∈ x.subItems, z ∈ Γ₀.subItems := fun z hz ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hx, hz⟩))
    cases x with
    | form _ => exact wrap hxS (htrans hix)
    | block B => cases B with
      | empty =>
        simp only [InputElem.subItems_block_empty, Finset.mem_singleton] at hix
        subst hix; cases hform
      | inp _ => exact wrap hxS (htrans hix)
  · have hoS : ∀ z ∈ Γ₀.output.subItems, z ∈ Γ₀.subItems := fun z hz ↦
      Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)
    rcases hOutEq : Γ₀.output with _ | _ | _ <;> rw [hOutEq] at hOut
    · exact False.elim (Finset.notMem_empty _ hOut)
    · exact wrap (by simpa [hOutEq] using hoS) (htrans hOut)
    · exact wrap (by simpa [hOutEq] using hoS) (htrans hOut)

private theorem sub_addInput {U : Finset (SeqItem P)} {Γ : Sequent P} {x : InputElem P}
    (hΓ : Γ.support ⊆ U) (hx : SeqItem.ofInputElem x ∈ U) : (Γ.addInput x).support ⊆ U := by
  intro it hit; rw [Sequent.support_def, Finset.mem_union] at hit
  rcases hit with hin | hout
  · simp only [Sequent.addInput_inputs, Multiset.map_cons, Multiset.toFinset_cons,
      Finset.mem_insert] at hin
    exact hin.elim (fun he ↦ he ▸ hx) (fun hi ↦ hΓ (Finset.mem_union_left _ hi))
  · exact hΓ (Finset.mem_union_right _ hout)

private theorem sub_dropForm {U : Finset (SeqItem P)} {Δ : Sequent P} {φ : Formula P}
    (hΓ : (Δ.addInpForm φ).support ⊆ U) : Δ.support ⊆ U := by
  intro it hit; rw [Sequent.support_def, Finset.mem_union] at hit
  rcases hit with hin | hout
  · simp only [Multiset.mem_toFinset, Multiset.mem_map] at hin
    rcases hin with ⟨y, hy, rfl⟩
    exact hΓ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨y, Multiset.mem_cons_of_mem hy, rfl⟩)))
  · exact hΓ (Finset.mem_union_right _ hout)

private theorem sub_withOut {U : Finset (SeqItem P)} {Λ : InputContext P}
    {out₁ out₂ : OutputPart P} (hS : (⟨Λ, out₁⟩ : Sequent P).support ⊆ U)
    (ho : ∀ it ∈ out₂.items, it ∈ U) : (⟨Λ, out₂⟩ : Sequent P).support ⊆ U := by
  intro it hit; rw [Sequent.support_def, Finset.mem_union] at hit
  exact hit.elim (fun hi ↦ hS (Finset.mem_union_left _ hi)) (ho it)

private theorem sub_ctxOp {U : Finset (SeqItem P)} (hU : IsSubItemClosed U)
    (m : CalcMode) {Γ : Sequent P} (hΓ : Γ.support ⊆ U) : (Γ.ctxOp m).support ⊆ U := by
  cases m with
  | cwm =>
    intro it hit; rw [Sequent.support_def, Sequent.ctxOp_cwm, Sequent.thin_inputs,
      Sequent.thin_output, OutputPart.items_none, Finset.union_empty] at hit
    exact hΓ (Finset.mem_union_left _ hit)
  | cim =>
    rcases Γ with ⟨Λ, _ | ψ | ψ⟩
    · intro it hit; rw [Sequent.support_def, Sequent.ctxOp_cim, Sequent.prune_mk_none,
        OutputPart.items_none, Finset.union_empty] at hit; exact hΓ (Finset.mem_union_left _ hit)
    · intro it hit; rw [Sequent.support_def, Sequent.ctxOp_cim, Sequent.prune_mk_form,
        OutputPart.items_none, Finset.union_empty] at hit; exact hΓ (Finset.mem_union_left _ hit)
    · intro it hit; rw [Sequent.support_def, Sequent.ctxOp_cim, Sequent.prune_mk_block,
        OutputPart.items_none, Finset.union_empty, Multiset.map_cons,
        Multiset.toFinset_cons, Finset.mem_insert] at hit
      exact hit.elim (fun he ↦ he ▸ hU.1) (fun hi ↦ hΓ (Finset.mem_union_left _ hi))

/-- Backward premise relation for the single-step inference rules of `CalcDeriv m`. -/
inductive RulePremise (m : CalcMode) : Sequent P → Sequent P → Prop where
  /-- Premise of $\land^\bullet$. -/ | bland (Γ : Sequent P) (φ ψ : Formula P) :
      RulePremise m (Γ.addInpForm (φ.and ψ)) ((Γ.addInpForm φ).addInpForm ψ)
  /-- Left premise of $\land^\circ$. -/ | wland_left (Λ : InputContext P) (φ ψ : Formula P) :
      RulePremise m ⟨Λ, .form (φ.and ψ)⟩ ⟨Λ, .form φ⟩
  /-- Right premise of $\land^\circ$. -/ | wland_right (Λ : InputContext P) (φ ψ : Formula P) :
      RulePremise m ⟨Λ, .form (φ.and ψ)⟩ ⟨Λ, .form ψ⟩
  /-- Left premise of $\lor^\bullet$. -/ | blor_left (Γ : Sequent P) (φ ψ : Formula P) :
      RulePremise m (Γ.addInpForm (φ.or ψ)) (Γ.addInpForm φ)
  /-- Right premise of $\lor^\bullet$. -/ | blor_right (Γ : Sequent P) (φ ψ : Formula P) :
      RulePremise m (Γ.addInpForm (φ.or ψ)) (Γ.addInpForm ψ)
  /-- Left premise of $\lor^\circ$. -/ | wlorL (Λ : InputContext P) (φ ψ : Formula P) :
      RulePremise m ⟨Λ, .form (φ.or ψ)⟩ ⟨Λ, .form φ⟩
  /-- Right premise of $\lor^\circ$. -/ | wlorR (Λ : InputContext P) (φ ψ : Formula P) :
      RulePremise m ⟨Λ, .form (φ.or ψ)⟩ ⟨Λ, .form ψ⟩
  /-- Left premise of $\to^\bullet$. -/ | bimp_left (Γ : Sequent P) (φ ψ : Formula P) :
      RulePremise m (Γ.addInpForm (φ.imp ψ))
        ⟨(.form (φ.imp ψ)) ::ₘ (Γ.ctxOp m).inputs, .form φ⟩
  /-- Right premise of $\to^\bullet$. -/ | bimp_right (Γ : Sequent P) (φ ψ : Formula P) :
      RulePremise m (Γ.addInpForm (φ.imp ψ)) (Γ.addInpForm ψ)
  /-- Premise of $\to^\circ$. -/ | wimp (Λ : InputContext P) (φ ψ : Formula P) :
      RulePremise m ⟨Λ, .form (φ.imp ψ)⟩ ⟨(.form φ) ::ₘ Λ, .form ψ⟩
  /-- Premise of $\Box^\bullet$. -/ | bbox (Γ : Sequent P) (φ : Formula P) :
      RulePremise m (Γ.addInpForm φ.box) (Γ.addInpBlock (.inp φ))
  /-- Premise of $\Box^\circ$. -/ | wbox (Λ : InputContext P) (B : InputBlock P) (φ : Formula P) :
      RulePremise m ⟨(.block B) ::ₘ Λ, .form φ.box⟩ ⟨B.toInputs, .form φ⟩
  /-- Premise of $\Diamond^\bullet$. -/ | bdiam {Γ Ω : Sequent P} (φ : Formula P)
      {D : Block P} (hAdd : AddBlock Γ D Ω) :
      RulePremise m (Ω.addInpForm φ.diam) (D.innerSequent.addInpForm φ)
  /-- Premise of $\Diamond^\circ$. -/ | wdiam (Λ : InputContext P) (φ : Formula P) :
      RulePremise m ⟨Λ, .form φ.diam⟩ ⟨Λ, .block φ⟩

/-- Backward rule applications preserve containment of sequent supports inside `Γ₀.subItems`. -/
theorem calcDeriv_premises_support_subset {m : CalcMode} {Γ₀ Γ Δ : Sequent P}
    (hΓ : Γ.support ⊆ Γ₀.subItems) (hp : RulePremise m Γ Δ) : Δ.support ⊆ Γ₀.subItems := by
  have hU := subItems_isSubItemClosed Γ₀
  have hEmpty : (⟨0, .none⟩ : Sequent P).support ⊆ Γ₀.subItems := by simp [Sequent.support_def]
  have ofForm : ∀ {Λ : InputContext P} {out : OutputPart P} {ψ : Formula P},
      (⟨Λ, out⟩ : Sequent P).support ⊆ Γ₀.subItems → SeqItem.outForm ψ ∈ Γ₀.subItems →
      (⟨Λ, .form ψ⟩ : Sequent P).support ⊆ Γ₀.subItems := fun hS hψ ↦
    sub_withOut hS fun _ hm ↦ (Finset.mem_singleton.mp hm).symm ▸ hψ
  have ofBlk : ∀ {Λ : InputContext P} {out : OutputPart P} {ψ : Formula P},
      (⟨Λ, out⟩ : Sequent P).support ⊆ Γ₀.subItems → SeqItem.outBlock ψ ∈ Γ₀.subItems →
      (⟨Λ, .block ψ⟩ : Sequent P).support ⊆ Γ₀.subItems := fun hS hψ ↦
    sub_withOut hS fun _ hm ↦ (Finset.mem_singleton.mp hm).symm ▸ hψ
  cases hp with
  | bland Δ₀ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_inpForm _ _).mpr (Multiset.mem_cons_self _ _))
    exact sub_addInput (sub_addInput (sub_dropForm hΓ)
      (hU.2 hm rfl (Formula.mem_subformulas_and_left (Formula.mem_subformulas_self _))).1)
      (hU.2 hm rfl (Formula.mem_subformulas_and_right (Formula.mem_subformulas_self _))).1
  | wland_left Λ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_outForm _ _).mpr rfl)
    exact ofForm hΓ
      (hU.2 hm rfl (Formula.mem_subformulas_and_left (Formula.mem_subformulas_self _))).2.2.1
  | wland_right Λ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_outForm _ _).mpr rfl)
    exact ofForm hΓ
      (hU.2 hm rfl (Formula.mem_subformulas_and_right (Formula.mem_subformulas_self _))).2.2.1
  | blor_left Δ₀ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_inpForm _ _).mpr (Multiset.mem_cons_self _ _))
    exact sub_addInput (sub_dropForm hΓ)
      (hU.2 hm rfl (Formula.mem_subformulas_or_left (Formula.mem_subformulas_self _))).1
  | blor_right Δ₀ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_inpForm _ _).mpr (Multiset.mem_cons_self _ _))
    exact sub_addInput (sub_dropForm hΓ)
      (hU.2 hm rfl (Formula.mem_subformulas_or_right (Formula.mem_subformulas_self _))).1
  | wlorL Λ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_outForm _ _).mpr rfl)
    exact ofForm hΓ
      (hU.2 hm rfl (Formula.mem_subformulas_or_left (Formula.mem_subformulas_self _))).2.2.1
  | wlorR Λ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_outForm _ _).mpr rfl)
    exact ofForm hΓ
      (hU.2 hm rfl (Formula.mem_subformulas_or_right (Formula.mem_subformulas_self _))).2.2.1
  | bimp_left Δ₀ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_inpForm _ _).mpr (Multiset.mem_cons_self _ _))
    exact ofForm (sub_addInput (sub_ctxOp hU m (sub_dropForm hΓ)) hm)
      (hU.2 hm rfl (Formula.mem_subformulas_imp_left (Formula.mem_subformulas_self _))).2.2.1
  | bimp_right Δ₀ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_inpForm _ _).mpr (Multiset.mem_cons_self _ _))
    exact sub_addInput (sub_dropForm hΓ)
      (hU.2 hm rfl (Formula.mem_subformulas_imp_right (Formula.mem_subformulas_self _))).1
  | wimp Λ φ ψ =>
    have hm := hΓ ((Sequent.mem_support_outForm _ _).mpr rfl)
    exact ofForm (sub_addInput hΓ
      (hU.2 hm rfl (Formula.mem_subformulas_imp_left (Formula.mem_subformulas_self _))).1)
      (hU.2 hm rfl (Formula.mem_subformulas_imp_right (Formula.mem_subformulas_self _))).2.2.1
  | bbox Δ₀ φ =>
    have hm := hΓ ((Sequent.mem_support_inpForm _ _).mpr (Multiset.mem_cons_self _ _))
    exact sub_addInput (sub_dropForm hΓ)
      (hU.2 hm rfl (Formula.mem_subformulas_box (Formula.mem_subformulas_self _))).2.1
  | wbox Λ B φ =>
    have hm := hΓ ((Sequent.mem_support_outForm _ _).mpr rfl)
    have hφ := (hU.2 hm rfl (Formula.mem_subformulas_box (Formula.mem_subformulas_self _))).2.2.1
    cases B with
    | empty => exact ofForm hEmpty hφ
    | inp ψ =>
      have hB := hΓ ((Sequent.mem_support_inpBlock _ _).mpr (Multiset.mem_cons_self _ _))
      exact sub_addInput (ofForm hEmpty hφ) (hU.2 hB rfl (Formula.mem_subformulas_self ψ)).1
  | @bdiam Γ₁ Ω φ D hAdd =>
    have hm := hΓ ((Sequent.mem_support_inpForm _ _).mpr (Multiset.mem_cons_self _ _))
    have hΩ := sub_dropForm hΓ
    have hφ := (hU.2 hm rfl (Formula.mem_subformulas_diam (Formula.mem_subformulas_self _))).1
    cases hAdd with
    | inp Γ₁ B =>
      cases B with
      | empty => exact sub_addInput hEmpty hφ
      | inp ψ =>
        have hB := hΩ ((Sequent.mem_support_inpBlock _ _).mpr (Multiset.mem_cons_self _ _))
        exact sub_addInput (sub_addInput hEmpty (hU.2 hB rfl (Formula.mem_subformulas_self ψ)).1)
          hφ
    | out Λ ψ =>
      have hB := hΩ ((Sequent.mem_support_outBlock _ _).mpr rfl)
      exact sub_addInput (ofForm hEmpty (hU.2 hB rfl (Formula.mem_subformulas_self ψ)).2.2.1) hφ
  | wdiam Λ φ =>
    have hm := hΓ ((Sequent.mem_support_outForm _ _).mpr rfl)
    exact ofBlk hΓ
      (hU.2 hm rfl (Formula.mem_subformulas_diam (Formula.mem_subformulas_self _))).2.2.2

end SubItemClosure

end SupportAndSubformulas

/-! ### Computable Loop-Checked Decision Procedure -/

section Decidability

variable {P : Type u} [DecidableEq P]

private def isAxiom (Γ : Sequent P) : Bool :=
  decide (InputElem.form .bot ∈ Γ.inputs) ||
    match Γ.output with
    | .form (.var p) => decide (InputElem.form (.var p) ∈ Γ.inputs)
    | _ => false

private def wboxMatch (rec : Sequent P → Bool) (φ : Formula P) : InputElem P → Bool
  | .form _ => false
  | .block B => rec ⟨B.toInputs, .form φ⟩

private def bdiamBlkMatch (rec : Sequent P → Bool) (φ : Formula P) : InputElem P → Bool
  | .form _ => false
  | .block B => rec (B.toBlock.innerSequent.addInpForm φ)

private def outStep (rec : Sequent P → Bool) (Γ : Sequent P) : Bool :=
  match Γ.output with
  | .form (.and φ ψ) => rec ⟨Γ.inputs, .form φ⟩ && rec ⟨Γ.inputs, .form ψ⟩
  | .form (.or φ ψ) => rec ⟨Γ.inputs, .form φ⟩ || rec ⟨Γ.inputs, .form ψ⟩
  | .form (.imp φ ψ) => rec ⟨(.form φ) ::ₘ Γ.inputs, .form ψ⟩
  | .form (.box φ) => decide (∃ x ∈ Γ.inputs.toFinset, wboxMatch rec φ x = true)
  | .form (.diam φ) => rec ⟨Γ.inputs, .block φ⟩
  | _ => false

private def inpElemOk (m : CalcMode) (rec : Sequent P → Bool)
    (Γ : Sequent P) (x : InputElem P) : Bool :=
  let Γ' : Sequent P := ⟨Γ.inputs.erase x, Γ.output⟩
  match x with
  | .block _ | .form (.var _) | .form .bot => false
  | .form (.and φ ψ) => rec ((Γ'.addInpForm φ).addInpForm ψ)
  | .form (.or φ ψ) => rec (Γ'.addInpForm φ) && rec (Γ'.addInpForm ψ)
  | .form (.imp φ ψ) =>
    rec ⟨(.form (φ.imp ψ)) ::ₘ (Γ'.ctxOp m).inputs, .form φ⟩ && rec (Γ'.addInpForm ψ)
  | .form (.box φ) => rec (Γ'.addInpBlock (.inp φ))
  | .form (.diam φ) =>
    let outOk := match Γ'.output with
      | .block ψ => rec ((Block.out ψ).innerSequent.addInpForm φ)
      | _ => false
    outOk || decide (∃ y ∈ Γ'.inputs.toFinset, bdiamBlkMatch rec φ y = true)

private def stepSearch (m : CalcMode) (rec : Sequent P → Bool) (Γ : Sequent P) : Bool :=
  isAxiom Γ || outStep rec Γ || decide (∃ x ∈ Γ.inputs.toFinset, inpElemOk m rec Γ x = true)

private def searchFuel (m : CalcMode) (U : Finset (SeqItem P)) :
    ℕ → Finset (Finset (SeqItem P)) → Sequent P → Bool
  | 0, _, _ => false
  | fuel + 1, visited, Γ =>
    let s := Γ.support
    if s ⊆ U ∧ s ∉ visited then
      stepSearch m (searchFuel m U fuel (insert s visited)) Γ.dedupInputs
    else false

/-- Computable loop-checked decision procedure for derivability in `CalcDeriv m`. -/
def decideCalc (m : CalcMode) (Γ : Sequent P) : Bool :=
  let U := Γ.subItems
  searchFuel m U (2 ^ U.card) ∅ Γ

/-- Computable decision procedure for derivability in $\mathcal{C}_{\mathsf{IM}}$. -/
def decideCIM (Γ : Sequent P) : Bool := decideCalc .cim Γ

/-- Definitional expansion of `decideCIM`. -/
theorem decideCIM_def (Γ : Sequent P) : decideCIM Γ = decideCalc .cim Γ := by rfl

/-- Computable decision procedure for derivability in $\mathcal{C}_{\mathsf{WM}}$. -/
def decideCWM (Γ : Sequent P) : Bool := decideCalc .cwm Γ

/-- Definitional expansion of `decideCWM`. -/
theorem decideCWM_def (Γ : Sequent P) : decideCWM Γ = decideCalc .cwm Γ := by rfl

private theorem isAxiom_sound {m : CalcMode} {Γ : Sequent P} (h : isAxiom Γ = true) :
    CalcProves m Γ := by
  rcases Γ with ⟨Λ, out⟩
  rw [isAxiom, Bool.or_eq_true] at h
  rcases h with hb | ho
  · rw [decide_eq_true_eq] at hb
    obtain ⟨Λ', hΛ⟩ := Multiset.exists_cons_of_mem hb
    exact cp_mk (cd_cast (.bbot ⟨Λ', out⟩) hΛ.symm rfl)
  · cases out with
    | none | block _ => cases ho
    | form φ => cases φ with
      | var p =>
        rw [decide_eq_true_eq] at ho
        obtain ⟨Λ', hΛ⟩ := Multiset.exists_cons_of_mem ho
        exact cp_mk (cd_cast (.id Λ' p) hΛ.symm rfl)
      | bot | and _ _ | or _ _ | imp _ _ | box _ | diam _ => cases ho

private theorem outStep_sound {m : CalcMode} {rec : Sequent P → Bool}
    (hrec : ∀ Δ : Sequent P, rec Δ = true → CalcProves m Δ) {Γ : Sequent P}
    (h : outStep rec Γ = true) : CalcProves m Γ := by
  rcases Γ with ⟨Λ, out⟩
  cases out with
  | none | block _ => cases h
  | form φ => cases φ with
    | var _ | bot => cases h
    | and φ ψ =>
      rw [outStep, Bool.and_eq_true] at h
      obtain ⟨_, d₁⟩ := cp_un (hrec _ h.1); obtain ⟨_, d₂⟩ := cp_un (hrec _ h.2)
      exact cp_mk (.wland d₁ d₂)
    | or φ ψ =>
      rw [outStep, Bool.or_eq_true] at h
      rcases h with h₁ | h₂
      · obtain ⟨_, d⟩ := cp_un (hrec _ h₁); exact cp_mk (.wlorL d)
      · obtain ⟨_, d⟩ := cp_un (hrec _ h₂); exact cp_mk (.wlorR d)
    | imp φ ψ => obtain ⟨_, d⟩ := cp_un (hrec _ h); exact cp_mk (.wimp d)
    | box φ =>
      simp only [outStep, decide_eq_true_eq, Multiset.mem_toFinset] at h
      rcases h with ⟨x, hx, hok⟩
      cases x with
      | form _ => cases hok
      | block B =>
        obtain ⟨Λ', hΛ⟩ := Multiset.exists_cons_of_mem hx
        obtain ⟨_, d⟩ := cp_un (hrec _ hok)
        exact cp_mk (cd_cast (.wbox Λ' B d) hΛ.symm rfl)
    | diam φ => obtain ⟨_, d⟩ := cp_un (hrec _ h); exact cp_mk (.wdiam d)

private theorem inpElemOk_sound {m : CalcMode} {rec : Sequent P → Bool}
    (hrec : ∀ Δ : Sequent P, rec Δ = true → CalcProves m Δ) {Γ : Sequent P} {x : InputElem P}
    (hx : x ∈ Γ.inputs) (h : inpElemOk m rec Γ x = true) : CalcProves m Γ := by
  let Γ' : Sequent P := ⟨Γ.inputs.erase x, Γ.output⟩
  have hcons := Multiset.cons_erase hx
  cases x with
  | block _ => cases h
  | form φ => cases φ with
    | var _ | bot => cases h
    | and φ ψ =>
      obtain ⟨_, d⟩ := cp_un (hrec _ h); exact cp_mk (cd_cast (.bland (Γ := Γ') d) hcons rfl)
    | or φ ψ =>
      rw [inpElemOk, Bool.and_eq_true] at h
      obtain ⟨_, d₁⟩ := cp_un (hrec _ h.1); obtain ⟨_, d₂⟩ := cp_un (hrec _ h.2)
      exact cp_mk (cd_cast (.blor (Γ := Γ') d₁ d₂) hcons rfl)
    | imp φ ψ =>
      rw [inpElemOk, Bool.and_eq_true] at h
      obtain ⟨_, d₁⟩ := cp_un (hrec _ h.1); obtain ⟨_, d₂⟩ := cp_un (hrec _ h.2)
      exact cp_mk (cd_cast (.bimp (Γ := Γ') d₁ d₂) hcons rfl)
    | box φ =>
      obtain ⟨_, d⟩ := cp_un (hrec _ h); exact cp_mk (cd_cast (.bbox (Γ := Γ') d) hcons rfl)
    | diam φ =>
      simp only [inpElemOk, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_toFinset] at h
      rcases h with hout | ⟨y, hy, hyok⟩
      · rcases hOut : Γ'.output with _ | ψ | ψ <;> rw [hOut] at hout
        · cases hout
        · cases hout
        · obtain ⟨_, d⟩ := cp_un (hrec _ hout)
          exact cp_mk (cd_cast (.bdiam (.out Γ'.inputs ψ) d) hcons hOut.symm)
      · cases y with
        | form _ => cases hyok
        | block B =>
          obtain ⟨Λ, hΛ⟩ := Multiset.exists_cons_of_mem hy
          obtain ⟨_, d⟩ := cp_un (hrec _ hyok)
          exact cp_mk (cd_cast (.bdiam (.inp ⟨Λ, Γ'.output⟩ B) d)
            ((congrArg (fun t ↦ (InputElem.form φ.diam) ::ₘ t) hΛ.symm).trans hcons) rfl)

private theorem stepSearch_sound {m : CalcMode} {rec : Sequent P → Bool}
    (hrec : ∀ Δ : Sequent P, rec Δ = true → CalcProves m Δ) {Γ : Sequent P}
    (h : stepSearch m rec Γ = true) : CalcProves m Γ := by
  simp only [stepSearch, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_toFinset] at h
  rcases h with (hax | hout) | ⟨x, hx, hok⟩
  · exact isAxiom_sound hax
  · exact outStep_sound hrec hout
  · exact inpElemOk_sound hrec hx hok

private theorem searchFuel_sound (m : CalcMode) (U : Finset (SeqItem P)) :
    ∀ (fuel : ℕ) (visited : Finset (Finset (SeqItem P))) (Γ : Sequent P),
      searchFuel m U fuel visited Γ = true → CalcProves m Γ
  | 0, _, _, h => by cases h
  | fuel + 1, visited, Γ, h => by
    simp only [searchFuel] at h
    split_ifs at h
    exact (calcProves_congr_support m (Sequent.support_dedupInputs Γ)).mp
      (stepSearch_sound (searchFuel_sound m U fuel (insert Γ.support visited)) h)

private theorem card_powerset_sdiff_insert {U : Finset (SeqItem P)}
    {visited : Finset (Finset (SeqItem P))} {s : Finset (SeqItem P)}
    (hsU : s ⊆ U) (hsV : s ∉ visited) :
    (U.powerset \ insert s visited).card + 1 = (U.powerset \ visited).card := by
  have hmem : s ∈ U.powerset \ visited :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr hsU, hsV⟩
  rw [Finset.sdiff_insert, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (U.powerset \ visited).card := Finset.card_pos.mpr ⟨s, hmem⟩
  omega

private theorem searchFuel_complete (m : CalcMode) (Γ₀ : Sequent P) :
    ∀ (h : ℕ) (fuel : ℕ) (visited : Finset (Finset (SeqItem P))) (Γ : Sequent P),
      (Γ₀.subItems.powerset \ visited).card ≤ fuel →
      Γ.support ⊆ Γ₀.subItems → CalcDerivLe m h Γ →
      (∀ Δ : Sequent P, Δ.support ∈ visited → ¬ CalcDerivLe m h Δ) →
      searchFuel m Γ₀.subItems fuel visited Γ = true := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro fuel visited Γ hfuel hsub hd hvis
    have hex : ∃ k : ℕ, CalcDeriv m k Γ := let ⟨k, _, d⟩ := dl_un hd; ⟨k, d⟩
    have hsV : Γ.support ∉ visited := fun hmem ↦ hvis Γ hmem hd
    have hcard := card_powerset_sdiff_insert hsub hsV
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hfuel' : (Γ₀.subItems.powerset \ insert Γ.support visited).card ≤ fuel' := by omega
    have hrec_call : ∀ {k r : ℕ} {Δ : Sequent P}, k ≤ h → (∀ j < k, ¬ CalcDeriv m j Γ) →
        r < k → CalcDeriv m r Δ → Δ.support ⊆ Γ₀.subItems →
        searchFuel m Γ₀.subItems fuel' (insert Γ.support visited) Δ = true := by
      intro k r Δ hk_h hmin hrk dΔ hΔsub
      refine ih (k - 1) (by omega) fuel' (insert Γ.support visited) Δ hfuel' hΔsub
        (dl_mk (by omega) dΔ) (fun Ω hΩ hΩle ↦ ?_)
      rcases Finset.mem_insert.mp hΩ with hEq | hOld
      · rcases dl_un ((calcDerivLe_congr_support m hEq).mp hΩle) with ⟨j, hj, dj⟩
        exact hmin j (by omega) dj
      · exact hvis Ω hOld (hΩle.mono (by omega))
    obtain ⟨k, hk_le, dk⟩ := dl_un ((calcDerivLe_dedupInputs_iff m (Nat.find hex) Γ).mpr
      (dl_mk le_rfl (Nat.find_spec hex)))
    have hk_h : k ≤ h := by
      rcases dl_un hd with ⟨r, hr, dr⟩; exact hk_le.trans ((Nat.find_min' hex dr).trans hr)
    have hmin : ∀ j < k, ¬ CalcDeriv m j Γ := fun j hj ↦ Nat.find_min hex (lt_of_lt_of_le hj hk_le)
    have hsub_Δ : Γ.dedupInputs.support ⊆ Γ₀.subItems := by
      simpa only [Sequent.support_dedupInputs] using hsub
    have sub : ∀ {A B : Sequent P}, A.support ⊆ Γ₀.subItems → RulePremise m A B →
        B.support ⊆ Γ₀.subItems := calcDeriv_premises_support_subset
    simp only [searchFuel, hsub, hsV, not_false_eq_true, true_and, ↓reduceIte]
    generalize Γ.dedupInputs = Δ at dk hsub_Δ ⊢
    cases dk with
    | bbot _ =>
      simp only [stepSearch, isAxiom, Sequent.addInpForm_inputs, Multiset.mem_cons_self,
        decide_true, Bool.true_or]
    | id _ _ =>
      simp only [stepSearch, isAxiom, Multiset.mem_cons_self, decide_true,
        Bool.or_true, Bool.true_or]
    | @bland _ Δ₀ φ ψ hp =>
      simp only [stepSearch, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_toFinset]
      refine Or.inr ⟨.form (φ.and ψ), Multiset.mem_cons_self _ _, ?_⟩
      simp only [inpElemOk, Sequent.addInpForm_inputs, Multiset.erase_cons_head,
        Sequent.addInpForm_output]
      exact hrec_call hk_h hmin (by omega) hp (sub hsub_Δ (.bland _ _ _))
    | @wland _ _ Λ φ ψ hp₁ hp₂ =>
      simp only [stepSearch, Bool.or_eq_true, outStep, Bool.and_eq_true]
      exact Or.inl (Or.inr
        ⟨hrec_call hk_h hmin (by omega) hp₁ (sub hsub_Δ (.wland_left _ _ _)),
         hrec_call hk_h hmin (by omega) hp₂ (sub hsub_Δ (.wland_right _ _ _))⟩)
    | @blor _ _ Δ₀ φ ψ hp₁ hp₂ =>
      simp only [stepSearch, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_toFinset]
      refine Or.inr ⟨.form (φ.or ψ), Multiset.mem_cons_self _ _, ?_⟩
      simp only [inpElemOk, Sequent.addInpForm_inputs, Multiset.erase_cons_head,
        Sequent.addInpForm_output, Bool.and_eq_true]
      exact ⟨hrec_call hk_h hmin (by omega) hp₁ (sub hsub_Δ (.blor_left _ _ _)),
        hrec_call hk_h hmin (by omega) hp₂ (sub hsub_Δ (.blor_right _ _ _))⟩
    | @wlorL _ Λ φ ψ hp =>
      simp only [stepSearch, Bool.or_eq_true, outStep]
      exact Or.inl (Or.inr (Or.inl (hrec_call hk_h hmin (by omega) hp (sub hsub_Δ (.wlorL _ _ _)))))
    | @wlorR _ Λ φ ψ hp =>
      simp only [stepSearch, Bool.or_eq_true, outStep]
      exact Or.inl (Or.inr (Or.inr (hrec_call hk_h hmin (by omega) hp (sub hsub_Δ (.wlorR _ _ _)))))
    | @bimp _ _ Δ₀ φ ψ hp₁ hp₂ =>
      simp only [stepSearch, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_toFinset]
      refine Or.inr ⟨.form (φ.imp ψ), Multiset.mem_cons_self _ _, ?_⟩
      simp only [inpElemOk, Sequent.addInpForm_inputs, Multiset.erase_cons_head,
        Sequent.addInpForm_output, Bool.and_eq_true]
      exact ⟨hrec_call hk_h hmin (by omega) hp₁ (sub hsub_Δ (.bimp_left _ _ _)),
        hrec_call hk_h hmin (by omega) hp₂ (sub hsub_Δ (.bimp_right _ _ _))⟩
    | @wimp _ Λ φ ψ hp =>
      simp only [stepSearch, Bool.or_eq_true, outStep]
      exact Or.inl (Or.inr (hrec_call hk_h hmin (by omega) hp (sub hsub_Δ (.wimp _ _ _))))
    | @bbox _ Δ₀ φ hp =>
      simp only [stepSearch, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_toFinset]
      refine Or.inr ⟨.form φ.box, Multiset.mem_cons_self _ _, ?_⟩
      simp only [inpElemOk, Sequent.addInpForm_inputs, Multiset.erase_cons_head,
        Sequent.addInpForm_output]
      exact hrec_call hk_h hmin (by omega) hp (sub hsub_Δ (.bbox _ _))
    | @wbox _ Λ B φ hp =>
      simp only [stepSearch, Bool.or_eq_true, outStep, decide_eq_true_eq, Multiset.mem_toFinset]
      exact Or.inl (Or.inr ⟨.block B, Multiset.mem_cons_self _ _,
        hrec_call hk_h hmin (by omega) hp (sub hsub_Δ (.wbox _ _ _))⟩)
    | @bdiam _ Γ₁ Ω φ D hAdd hp =>
      have hrec := hrec_call hk_h hmin (by omega) hp (sub hsub_Δ (.bdiam φ hAdd))
      simp only [stepSearch, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_toFinset]
      refine Or.inr ⟨.form φ.diam, Multiset.mem_cons_self _ _, ?_⟩
      simp only [inpElemOk, Sequent.addInpForm_inputs, Multiset.erase_cons_head,
        Sequent.addInpForm_output, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_toFinset]
      cases hAdd with
      | inp _ B =>
        exact Or.inr ⟨.block B,
          by simp only [Sequent.addInpBlock_inputs, Multiset.mem_cons_self], hrec⟩
      | out _ ψ => exact Or.inl hrec
    | @wdiam _ Λ φ hp =>
      simp only [stepSearch, Bool.or_eq_true, outStep]
      exact Or.inl (Or.inr (hrec_call hk_h hmin (by omega) hp (sub hsub_Δ (.wdiam _ _))))

/-- Soundness and completeness of `decideCalc`: `decideCalc m Γ = true ↔ CalcProves m Γ`. -/
theorem decideCalc_eq_true_iff (m : CalcMode) (Γ : Sequent P) :
    decideCalc m Γ = true ↔ CalcProves m Γ := by
  refine ⟨fun h ↦ searchFuel_sound m Γ.subItems (2 ^ Γ.subItems.card) ∅ Γ h, fun hp ↦ ?_⟩
  obtain ⟨h, d⟩ := cp_un hp
  have hfuel : (Γ.subItems.powerset \ (∅ : Finset (Finset (SeqItem P)))).card ≤
      2 ^ Γ.subItems.card := by rw [Finset.sdiff_empty, Finset.card_powerset]
  exact searchFuel_complete m Γ h (2 ^ Γ.subItems.card) ∅ Γ hfuel
    (Sequent.support_subset_subItems Γ) (dl_mk le_rfl d)
    (fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim)

/-- Soundness and completeness of `decideCIM`: `decideCIM Γ = true ↔ CIMProves Γ`. -/
theorem decideCIM_eq_true_iff (Γ : Sequent P) : decideCIM Γ = true ↔ CIMProves Γ :=
  decideCalc_eq_true_iff .cim Γ

/-- Soundness and completeness of `decideCWM`: `decideCWM Γ = true ↔ CWMProves Γ`. -/
theorem decideCWM_eq_true_iff (Γ : Sequent P) : decideCWM Γ = true ↔ CWMProves Γ :=
  decideCalc_eq_true_iff .cwm Γ

/-- Computable `Decidable` instance for derivability in `CalcProves m`. -/
instance instDecidableCalcProves (m : CalcMode) (Γ : Sequent P) : Decidable (CalcProves m Γ) :=
  decidable_of_iff (decideCalc m Γ = true) (decideCalc_eq_true_iff m Γ)

/-- Computable `Decidable` instance for derivability in $\mathcal{C}_{\mathsf{IM}}$. -/
def instDecidableCIMProves (Γ : Sequent P) : Decidable (CIMProves Γ) :=
  decidable_of_iff (decideCIM Γ = true) (decideCIM_eq_true_iff Γ)

/-- Computable `Decidable` instance for derivability in $\mathcal{C}_{\mathsf{WM}}$. -/
def instDecidableCWMProves (Γ : Sequent P) : Decidable (CWMProves Γ) :=
  decidable_of_iff (decideCWM Γ = true) (decideCWM_eq_true_iff Γ)

/-- Computable `Decidable` instance for provability in $\mathsf{IM}$. -/
instance instDecidableIMProves (φ : Formula P) : Decidable (IMProves φ) :=
  decidable_of_iff (decideCIM (Sequent.ofOutForm φ) = true)
    ((decideCIM_eq_true_iff (Sequent.ofOutForm φ)).trans (imProves_iff_cimProves φ).symm)

/-- Computable `Decidable` instance for provability in $\mathsf{WM}$. -/
instance instDecidableWMProves (φ : Formula P) : Decidable (WMProves φ) :=
  decidable_of_iff (decideCWM (Sequent.ofOutForm φ) = true)
    ((decideCWM_eq_true_iff (Sequent.ofOutForm φ)).trans (wmProves_iff_cwmProves φ).symm)

end Decidability

/-! ### Properties of $\mathcal{C}_{\mathsf{WM}}$ and Fragment Comparisons -/

section CWMProperties

variable {P : Type u}

/-- Failure of empty-block elimination `elim` in $\mathcal{C}_{\mathsf{WM}}$: the sequent
`Δ = ((□⊤ → ◇⊥)•, {⊥∘})` contains a block and `Δ, { }` is derivable in
$\mathcal{C}_{\mathsf{WM}}$, whereas `Δ` itself is not. -/
theorem cwm_elim_not_admissible (P : Type u) :
    let Δ : Sequent P := ⟨{.form (Formula.top.box.imp Formula.bot.diam)}, .block .bot⟩
    Δ.HasBlock ∧ CWMProves (Δ.addInpBlock .empty) ∧ ¬ CWMProves Δ := by
  intro Δ
  refine ⟨(Sequent.hasBlock_iff Δ).mpr (Or.inr ⟨.bot, rfl⟩), ?_, fun hΔ ↦ ?_⟩
  · obtain ⟨h₀, dtop⟩ := cp_un (calcProves_top (P := P) .cwm)
    have dwbox : CWMDeriv (h₀ + 1)
        ⟨(.form (Formula.top.box.imp Formula.bot.diam)) ::ₘ {.block .empty},
          .form Formula.top.box⟩ :=
      cd_cast (.wbox {.form (Formula.top.box.imp Formula.bot.diam)} .empty dtop)
        (Multiset.cons_swap _ _ 0) rfl
    have dbdiam : CWMDeriv 1
        ((⟨{.block .empty}, .block .bot⟩ : Sequent P).addInpForm Formula.bot.diam) :=
      .bdiam (.out {.block .empty} .bot) (.bbot ⟨0, .form .bot⟩)
    have dbimp : CWMDeriv (max (h₀ + 1) 1 + 1)
        ⟨(.form (Formula.top.box.imp Formula.bot.diam)) ::ₘ {.block .empty}, .block .bot⟩ :=
      .bimp (Γ := ⟨{.block .empty}, .block .bot⟩) dwbox dbdiam
    exact cp_mk (cd_cast dbimp (Multiset.cons_swap _ _ 0) rfl)
  · obtain ⟨_, d⟩ := cp_un hΔ
    have hax : CWMProves (Sequent.ofOutForm (axIDiam (.bot : Formula P))) := by
      rw [axIDiam_def]; exact cp_mk (.wimp (.wdiam d))
    exact not_wmProves_axIDiam_bot (cwmProves_ofOutForm_sound hax)

namespace Sequent

/-- Predicate asserting that sequent `Γ` contains no empty input block `{ }`. -/
def NoEmptyBlock (Γ : Sequent P) : Prop :=
  InputElem.block .empty ∉ Γ.inputs

/-- Definitional expansion of `Sequent.NoEmptyBlock`. -/
theorem noEmptyBlock_def (Γ : Sequent P) :
    Γ.NoEmptyBlock ↔ InputElem.block .empty ∉ Γ.inputs := by rfl

@[simp] theorem ofOutForm_noEmptyBlock (φ : Formula P) :
    (ofOutForm φ).NoEmptyBlock := by simp [noEmptyBlock_def, ofOutForm_inputs]

/-- Output thinning `Γ.thin` never introduces empty input blocks. -/
theorem NoEmptyBlock.thin {Γ : Sequent P} (h : Γ.NoEmptyBlock) : Γ.thin.NoEmptyBlock := h

end Sequent

/-- Height-indexed $\mathcal{C}_{\mathsf{WM}}$ derivations completely free of empty blocks `{ }`. -/
inductive CWMNoEmptyDeriv {P : Type u} : ℕ → Sequent P → Prop where
  /-- Rule $\bot^\bullet$. -/ | bbot {Γ : Sequent P} (hno : Γ.NoEmptyBlock) :
      CWMNoEmptyDeriv 0 (Γ.addInpForm .bot)
  /-- Rule $\mathsf{id}$. -/ | id {Λ : InputContext P}
      (hno : (⟨Λ, .none⟩ : Sequent P).NoEmptyBlock) (p : P) :
      CWMNoEmptyDeriv 0 ⟨(.form (.var p)) ::ₘ Λ, .form (.var p)⟩
  /-- Rule $\land^\bullet$. -/ | bland {h : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
      (hp : CWMNoEmptyDeriv h ((Γ.addInpForm φ).addInpForm ψ)) :
      CWMNoEmptyDeriv (h + 1) (Γ.addInpForm (φ.and ψ))
  /-- Rule $\land^\circ$. -/ | wland {h₁ h₂ : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
      (hp₁ : CWMNoEmptyDeriv h₁ ⟨Λ, .form φ⟩) (hp₂ : CWMNoEmptyDeriv h₂ ⟨Λ, .form ψ⟩) :
      CWMNoEmptyDeriv (max h₁ h₂ + 1) ⟨Λ, .form (φ.and ψ)⟩
  /-- Rule $\lor^\bullet$. -/ | blor {h₁ h₂ : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
      (hp₁ : CWMNoEmptyDeriv h₁ (Γ.addInpForm φ)) (hp₂ : CWMNoEmptyDeriv h₂ (Γ.addInpForm ψ)) :
      CWMNoEmptyDeriv (max h₁ h₂ + 1) (Γ.addInpForm (φ.or ψ))
  /-- Left rule $\lor^\circ$. -/ | wlorL {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
      (hp : CWMNoEmptyDeriv h ⟨Λ, .form φ⟩) : CWMNoEmptyDeriv (h + 1) ⟨Λ, .form (φ.or ψ)⟩
  /-- Right rule $\lor^\circ$. -/ | wlorR {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
      (hp : CWMNoEmptyDeriv h ⟨Λ, .form ψ⟩) : CWMNoEmptyDeriv (h + 1) ⟨Λ, .form (φ.or ψ)⟩
  /-- Rule $\to^\bullet$. -/ | bimp {h₁ h₂ : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
      (hp₁ : CWMNoEmptyDeriv h₁ ⟨(.form (φ.imp ψ)) ::ₘ Γ.thin.inputs, .form φ⟩)
      (hp₂ : CWMNoEmptyDeriv h₂ (Γ.addInpForm ψ)) :
      CWMNoEmptyDeriv (max h₁ h₂ + 1) (Γ.addInpForm (φ.imp ψ))
  /-- Rule $\to^\circ$. -/ | wimp {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
      (hp : CWMNoEmptyDeriv h ⟨(.form φ) ::ₘ Λ, .form ψ⟩) :
      CWMNoEmptyDeriv (h + 1) ⟨Λ, .form (φ.imp ψ)⟩
  /-- Rule $\Box^\bullet$. -/ | bbox {h : ℕ} {Γ : Sequent P} {φ : Formula P}
      (hp : CWMNoEmptyDeriv h (Γ.addInpBlock (.inp φ))) :
      CWMNoEmptyDeriv (h + 1) (Γ.addInpForm φ.box)
  /-- Rule $\Box^\circ$ on a nonempty input block. -/ | wbox {h : ℕ} (Λ : InputContext P)
      (ψ φ : Formula P) (hp : CWMNoEmptyDeriv h ⟨{.form ψ}, .form φ⟩) :
      CWMNoEmptyDeriv (h + 1) ⟨(.block (.inp ψ)) ::ₘ Λ, .form φ.box⟩
  /-- Rule $\Diamond^\bullet$ on a nonempty input block. -/ | bdiamInp {h : ℕ} {Γ : Sequent P}
      {ψ φ : Formula P} (hp : CWMNoEmptyDeriv h ((Block.inp ψ).innerSequent.addInpForm φ)) :
      CWMNoEmptyDeriv (h + 1) ((Γ.addInpBlock (.inp ψ)).addInpForm φ.diam)
  /-- Rule $\Diamond^\bullet$ on an output block. -/ | bdiamOut {h : ℕ} {Λ : InputContext P}
      {ψ φ : Formula P} (hp : CWMNoEmptyDeriv h ((Block.out ψ).innerSequent.addInpForm φ)) :
      CWMNoEmptyDeriv (h + 1) ((⟨Λ, .block ψ⟩ : Sequent P).addInpForm φ.diam)
  /-- Rule $\Diamond^\circ$. -/ | wdiam {h : ℕ} {Λ : InputContext P} {φ : Formula P}
      (hp : CWMNoEmptyDeriv h ⟨Λ, .block φ⟩) : CWMNoEmptyDeriv (h + 1) ⟨Λ, .form φ.diam⟩

/-- Every empty-block-free derivation is a $\mathcal{C}_{\mathsf{WM}}$ derivation. -/
theorem CWMNoEmptyDeriv.toCWMDeriv {h : ℕ} {Γ : Sequent P} (hd : CWMNoEmptyDeriv h Γ) :
    CWMDeriv h Γ := by
  induction hd with
  | bbot _ => exact .bbot _
  | id _ p => exact .id _ p
  | bland _ ih => exact .bland ih
  | wland _ _ ih₁ ih₂ => exact .wland ih₁ ih₂
  | blor _ _ ih₁ ih₂ => exact .blor ih₁ ih₂
  | wlorL _ ih => exact .wlorL ih
  | wlorR _ ih => exact .wlorR ih
  | bimp _ _ ih₁ ih₂ => exact .bimp ih₁ ih₂
  | wimp _ ih => exact .wimp ih
  | bbox _ ih => exact .bbox ih
  | wbox Λ ψ _ _ ih => exact .wbox Λ (.inp ψ) (InputBlock.toInputs_inp ψ ▸ ih)
  | @bdiamInp _ Γ ψ _ _ ih => exact .bdiam (.inp Γ (.inp ψ)) ih
  | @bdiamOut _ Λ ψ _ _ ih => exact .bdiam (.out Λ ψ) ih
  | wdiam _ ih => exact .wdiam ih

/-- Any $\mathcal{C}_{\mathsf{WM}}$ derivation whose conclusion contains no empty block can be
carried out without ever introducing empty blocks. -/
theorem cwmDeriv_to_noEmptyDeriv {h : ℕ} {Γ : Sequent P} (hno : Γ.NoEmptyBlock)
    (hd : CWMDeriv h Γ) : CWMNoEmptyDeriv h Γ := by
  have no_drop : ∀ {Δ : Sequent P} {θ : Formula P},
      (Δ.addInpForm θ).NoEmptyBlock → Δ.NoEmptyBlock := fun hΔ hm ↦
    hΔ (Multiset.mem_cons_of_mem hm)
  have no_form : ∀ {Δ : Sequent P} {θ : Formula P},
      Δ.NoEmptyBlock → (Δ.addInpForm θ).NoEmptyBlock := fun hΔ hm ↦
    (Multiset.mem_cons.mp hm).elim (fun hEq ↦ by cases hEq) hΔ
  have no_inp : ∀ {Δ : Sequent P} {θ : Formula P},
      Δ.NoEmptyBlock → (Δ.addInpBlock (.inp θ)).NoEmptyBlock := fun hΔ hm ↦
    (Multiset.mem_cons.mp hm).elim (fun hEq ↦ by cases hEq) hΔ
  induction hd with
  | bbot _ => exact .bbot (no_drop hno)
  | id _ p => exact .id (fun hm ↦ hno (Multiset.mem_cons_of_mem hm)) p
  | bland _ ih => exact .bland (ih (no_form (no_form (no_drop hno))))
  | wland _ _ ih₁ ih₂ => exact .wland (ih₁ hno) (ih₂ hno)
  | blor _ _ ih₁ ih₂ => exact .blor (ih₁ (no_form (no_drop hno))) (ih₂ (no_form (no_drop hno)))
  | wlorL _ ih => exact .wlorL (ih hno)
  | wlorR _ ih => exact .wlorR (ih hno)
  | bimp _ _ ih₁ ih₂ =>
    have hΔ := no_drop hno
    exact .bimp (ih₁ (no_form hΔ.thin)) (ih₂ (no_form hΔ))
  | wimp _ ih =>
    exact .wimp (ih (fun hm ↦ (Multiset.mem_cons.mp hm).elim (fun hEq ↦ by cases hEq) hno))
  | bbox _ ih => exact .bbox (ih (no_inp (no_drop hno)))
  | wbox Λ B _ ih =>
    cases B with
    | empty => exact False.elim (hno (Multiset.mem_cons_self _ _))
    | inp ψ => exact .wbox Λ ψ _ (ih (fun hm ↦ by cases Multiset.mem_singleton.mp hm))
  | @bdiam _ Γ₁ Ω φ D hAdd _ ih =>
    have hΩ := no_drop hno
    cases hAdd with
    | inp Γ₁ B =>
      cases B with
      | empty => exact False.elim (hΩ (Multiset.mem_cons_self _ _))
      | inp ψ =>
        exact .bdiamInp (ih (fun hm ↦ by
          simp only [InputBlock.toBlock_inp, Block.innerSequent_inp, Sequent.addInpForm_inputs,
            Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with hEq | hEq <;> cases hEq))
    | out Λ ψ =>
      exact .bdiamOut (ih (fun hm ↦ by
        simp only [Block.innerSequent_out, Sequent.addInpForm_inputs,
          Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
        cases hm))
  | wdiam _ ih => exact .wdiam (ih hno)

/-- Every formula derivable in $\mathcal{C}_{\mathsf{WM}}$ has an empty-block-free derivation. -/
theorem cwmProves_ofOutForm_iff_noEmpty (φ : Formula P) :
    CWMProves (Sequent.ofOutForm φ) ↔ ∃ h, CWMNoEmptyDeriv h (Sequent.ofOutForm φ) :=
  ⟨fun hp ↦
    let ⟨h, d⟩ := cp_un hp
    ⟨h, cwmDeriv_to_noEmptyDeriv (Sequent.ofOutForm_noEmptyBlock φ) d⟩,
    fun ⟨_, d⟩ ↦ cp_mk d.toCWMDeriv⟩

namespace InputBlock

/-- Predicate asserting that an input block contains no occurrence of $\Diamond$. -/
def IsDiamFree : InputBlock P → Prop
  | .empty => True
  | .inp φ => φ.IsDiamFree

@[simp, grind =] theorem isDiamFree_empty : (.empty : InputBlock P).IsDiamFree ↔ True := by rfl
@[simp, grind =] theorem isDiamFree_inp (φ : Formula P) :
    (inp φ).IsDiamFree ↔ φ.IsDiamFree := by rfl

end InputBlock

namespace InputElem

/-- Predicate asserting that an input element contains no occurrence of $\Diamond$. -/
def IsDiamFree : InputElem P → Prop
  | .form φ => φ.IsDiamFree
  | .block B => B.IsDiamFree

@[simp, grind =] theorem isDiamFree_form (φ : Formula P) :
    (form φ).IsDiamFree ↔ φ.IsDiamFree := by rfl
@[simp, grind =] theorem isDiamFree_block (B : InputBlock P) :
    (block B).IsDiamFree ↔ B.IsDiamFree := by rfl

end InputElem

namespace OutputPart

/-- Predicate asserting that an output component is $\Diamond$-free (an output block `{.block φ}`
arises only from $\Diamond^\circ$ and is never considered $\Diamond$-free). -/
def IsDiamFree : OutputPart P → Prop
  | .none => True
  | .form φ => φ.IsDiamFree
  | .block _ => False

@[simp, grind =] theorem isDiamFree_none : (.none : OutputPart P).IsDiamFree ↔ True := by rfl
@[simp, grind =] theorem isDiamFree_form (φ : Formula P) :
    (form φ).IsDiamFree ↔ φ.IsDiamFree := by rfl
@[simp, grind =] theorem isDiamFree_block (φ : Formula P) :
    (block φ).IsDiamFree ↔ False := by rfl

end OutputPart

namespace Sequent

/-- Predicate asserting that a sequent contains no occurrence of $\Diamond$ and no output block. -/
def IsDiamFree (Γ : Sequent P) : Prop :=
  (∀ x ∈ Γ.inputs, x.IsDiamFree) ∧ Γ.output.IsDiamFree

/-- Definitional expansion of `Sequent.IsDiamFree`. -/
theorem isDiamFree_def (Γ : Sequent P) :
    Γ.IsDiamFree ↔ (∀ x ∈ Γ.inputs, x.IsDiamFree) ∧ Γ.output.IsDiamFree := by rfl

@[simp] theorem ofOutForm_isDiamFree {φ : Formula P} :
    (ofOutForm φ).IsDiamFree ↔ φ.IsDiamFree := by
  simp [isDiamFree_def, ofOutForm_inputs, ofOutForm_output]

/-- For a $\Diamond$-free sequent, output pruning coincides with output thinning. -/
theorem prune_eq_thin_of_isDiamFree {Γ : Sequent P} (h : Γ.IsDiamFree) : Γ.prune = Γ.thin := by
  rcases Γ with ⟨Λ, _ | ψ | ψ⟩
  · rfl
  · rfl
  · exact False.elim h.2

end Sequent

/-- Every $\mathcal{C}_{\mathsf{IM}}$ derivation of a $\Diamond$-free sequent is simultaneously a
$\mathcal{C}_{\mathsf{WM}}$ derivation of the same height. -/
theorem cimDeriv_to_cwmDeriv_of_isDiamFree {h : ℕ} {Γ : Sequent P} (hΓ : Γ.IsDiamFree)
    (hd : CIMDeriv h Γ) : CWMDeriv h Γ := by
  have df_drop : ∀ {Δ : Sequent P} {θ : Formula P},
      (Δ.addInpForm θ).IsDiamFree → Δ.IsDiamFree ∧ θ.IsDiamFree := fun hΔ ↦
    ⟨⟨fun x hx ↦ hΔ.1 x (Multiset.mem_cons_of_mem hx), hΔ.2⟩,
      hΔ.1 (.form _) (Multiset.mem_cons_self _ _)⟩
  have df_form : ∀ {Δ : Sequent P} {θ : Formula P},
      Δ.IsDiamFree → θ.IsDiamFree → (Δ.addInpForm θ).IsDiamFree := fun hΔ hθ ↦
    ⟨fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hθ) (hΔ.1 x), hΔ.2⟩
  have df_inp : ∀ {Δ : Sequent P} {θ : Formula P},
      Δ.IsDiamFree → θ.IsDiamFree → (Δ.addInpBlock (.inp θ)).IsDiamFree := fun hΔ hθ ↦
    ⟨fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hθ) (hΔ.1 x), hΔ.2⟩
  induction hd with
  | bbot _ => exact .bbot _
  | id _ p => exact .id _ p
  | @bland _ Δ φ ψ _ ih =>
    obtain ⟨hΔ, hφψ⟩ := df_drop hΓ; rw [Formula.isDiamFree_and] at hφψ
    exact .bland (ih (df_form (df_form hΔ hφψ.1) hφψ.2))
  | wland _ _ ih₁ ih₂ =>
    have hφψ := hΓ.2; rw [OutputPart.isDiamFree_form, Formula.isDiamFree_and] at hφψ
    exact .wland (ih₁ ⟨hΓ.1, hφψ.1⟩) (ih₂ ⟨hΓ.1, hφψ.2⟩)
  | @blor _ _ Δ φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨hΔ, hφψ⟩ := df_drop hΓ; rw [Formula.isDiamFree_or] at hφψ
    exact .blor (ih₁ (df_form hΔ hφψ.1)) (ih₂ (df_form hΔ hφψ.2))
  | wlorL _ ih =>
    have hφψ := hΓ.2; rw [OutputPart.isDiamFree_form, Formula.isDiamFree_or] at hφψ
    exact .wlorL (ih ⟨hΓ.1, hφψ.1⟩)
  | wlorR _ ih =>
    have hφψ := hΓ.2; rw [OutputPart.isDiamFree_form, Formula.isDiamFree_or] at hφψ
    exact .wlorR (ih ⟨hΓ.1, hφψ.2⟩)
  | @bimp _ _ Δ φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨hΔ, hφψ⟩ := df_drop hΓ; rw [Formula.isDiamFree_imp] at hφψ
    have hpeq : Δ.prune = Δ.thin := Sequent.prune_eq_thin_of_isDiamFree hΔ
    have hctx : (Δ.ctxOp .cim).inputs = (Δ.ctxOp .cwm).inputs := by
      rw [Sequent.ctxOp_cim, Sequent.ctxOp_cwm, hpeq]
    have h1 : (⟨(.form (φ.imp ψ)) ::ₘ (Δ.ctxOp .cim).inputs, .form φ⟩ :
        Sequent P).IsDiamFree :=
      ⟨fun x hx ↦ (Multiset.mem_cons.mp hx).elim
        (fun hEq ↦ hEq ▸ hΓ.1 _ (Multiset.mem_cons_self _ _))
        (fun hm ↦ hΔ.1 x (by rwa [Sequent.ctxOp_cim, hpeq] at hm)), hφψ.1⟩
    exact .bimp (hctx ▸ ih₁ h1) (ih₂ (df_form hΔ hφψ.2))
  | @wimp _ Λ φ ψ _ ih =>
    have hφψ := hΓ.2; rw [OutputPart.isDiamFree_form, Formula.isDiamFree_imp] at hφψ
    exact .wimp (ih ⟨fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hφψ.1)
      (hΓ.1 x), hφψ.2⟩)
  | @bbox _ Δ φ _ ih =>
    obtain ⟨hΔ, hφ⟩ := df_drop hΓ; rw [Formula.isDiamFree_box] at hφ
    exact .bbox (ih (df_inp hΔ hφ))
  | @wbox _ Λ B φ _ ih =>
    have hφ : φ.IsDiamFree := by simpa using hΓ.2
    have hB : B.IsDiamFree := hΓ.1 (.block B) (Multiset.mem_cons_self _ _)
    have hprem : (⟨B.toInputs, .form φ⟩ : Sequent P).IsDiamFree := by
      cases B with
      | empty => exact ⟨fun _ hm ↦ False.elim (Multiset.notMem_zero _ hm), hφ⟩
      | inp ψ => exact ⟨fun _ hm ↦ (Multiset.mem_singleton.mp hm).symm ▸ hB, hφ⟩
    exact .wbox Λ B (ih hprem)
  | bdiam _ _ => exact False.elim (by simpa using (df_drop hΓ).2)
  | wdiam _ => exact False.elim (by simpa using hΓ.2)

/-- Derivability in $\mathcal{C}_{\mathsf{IM}}$ of a $\Diamond$-free sequent implies derivability
in $\mathcal{C}_{\mathsf{WM}}$. -/
theorem cimProves_to_cwmProves_of_isDiamFree {Γ : Sequent P} (hΓ : Γ.IsDiamFree)
    (h : CIMProves Γ) : CWMProves Γ :=
  let ⟨_, d⟩ := cp_un h; cp_mk (cimDeriv_to_cwmDeriv_of_isDiamFree hΓ d)

/-- $\mathsf{IM}$ and $\mathsf{WM}$ share the same $\Diamond$-free theorems. -/
theorem imProves_iff_wmProves_of_isDiamFree {φ : Formula P} (hφ : φ.IsDiamFree) :
    IMProves φ ↔ WMProves φ := by
  refine ⟨fun h ↦ ?_, WMProves.toIMProves⟩
  exact cwmProves_ofOutForm_sound (cimProves_to_cwmProves_of_isDiamFree
    (Sequent.ofOutForm_isDiamFree.mpr hφ) (imProves_complete_cim h))

/-- $\mathsf{IM}$ and $\mathsf{WM}$ have different $\Box$-free fragments: the $\Box$-free formula
$(((\Diamond \bot \to \bot) \to \bot) \to \Diamond \bot)$ is a theorem of $\mathsf{IM}$ but is
unprovable in $\mathsf{WM}$ and $\mathcal{C}_{\mathsf{WM}}$. -/
theorem im_wm_distinct_boxFree (P : Type u) :
    let φ : Formula P := ((Formula.bot.diam.imp .bot).imp .bot).imp Formula.bot.diam
    φ.IsBoxFree ∧ IMProves φ ∧ ¬ WMProves φ ∧ ¬ CWMProves (Sequent.ofOutForm φ) := by
  intro φ
  refine ⟨by simp [φ], cimProves_ofOutForm_sound cimProves_doubleNegDiamBot,
    not_wmProves_doubleNegDiamBot,
    fun h ↦ not_wmProves_doubleNegDiamBot (cwmProves_ofOutForm_sound h)⟩

end CWMProperties

end Papers.arxiv_2606_31870

end
