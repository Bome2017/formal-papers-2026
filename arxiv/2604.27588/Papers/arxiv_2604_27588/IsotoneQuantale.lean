module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   César López-Pastor, Tatiana Pedraza, and Jesús Rodríguez-López,
   "Quasi-pseudometric modular spaces as Q-categories", arXiv:2604.27588 (v1),
   https://arxiv.org/abs/2604.27588 (Filomat 39, no. 19 (2025), 6693-6710,
   DOI: 10.2298/FIL2519693L). Original paper copyright (c) 2025 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.CompleteLattice.ValueQuantale.ValueLattice
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Basic.ENNReal.Inv

/-!
# The Isotone Function Quantales $\nabla$ and $\nabla_L$

This file constructs the completely distributive value lattices and quantales
$\nabla$ (`Papers.arxiv_2604_27588.Nabla`) and $\nabla_L$ (`Papers.arxiv_2604_27588.NablaL`) of
isotone (and left-continuous isotone) maps $(0, +\infty) \to [0, +\infty]^{\mathrm{op}}$ endowed
with the pointwise opposite order $\le^{\mathrm{op}}$ and infimal convolution $\oplus$.

## Main declarations

- `Papers.arxiv_2604_27588.Nabla`: isotone maps $(0, +\infty) \to [0, +\infty]^{\mathrm{op}}$,
  carrying `CompleteLattice`, `CompletelyDistribLattice`, `Order.IsValueDistribLattice`,
  `CommSemigroup`, `IsQuantale`, and `Quantale.IsValueQuantale` instances, with pointwise suprema,
  infima, top $\mathbf{0}$ (`eval_top`), and bottom $\boldsymbol{\infty}$ (`eval_bot`).
- `Papers.arxiv_2604_27588.Nabla.IsLeftContinuous`,
  `Papers.arxiv_2604_27588.Nabla.leftReg`:
  left-continuity predicate $f(t) = \bigvee^{\le^{\mathrm{op}}}_{0 < s < t} f(s)$ and left
  regularization operator $\widetilde{f}$ on `Nabla`.
- `Papers.arxiv_2604_27588.Nabla.wellBelow_top_iff`,
  `Papers.arxiv_2604_27588.Nabla.wellBelow_top_iff_orderDual`: characterization of elements
  $\boldsymbol{\infty} \neq f \in \nabla$ well below $\mathbf{0}$.
- `Papers.arxiv_2604_27588.Nabla.stepFunction`,
  `Papers.arxiv_2604_27588.Nabla.stepFunction_wellBelow_top`,
  `Papers.arxiv_2604_27588.Nabla.stepFunction_wellBelow_iff`: step functions
  $f_{t, \varepsilon}$ and their exact well-below characterization
  $f_{t, \varepsilon} \lhd^{\mathrm{op}} g \iff g(t) < \varepsilon$.
- `Papers.arxiv_2604_27588.Nabla.convLe`, `Papers.arxiv_2604_27588.Nabla.convEq`,
  `Papers.arxiv_2604_27588.Nabla.convLe_eq_convEq`: infimal convolution $\oplus$ on `Nabla` and
  equality of the $\le$-indexed and $=$-indexed forms.
- `Papers.arxiv_2604_27588.Nabla.mul_top`,
  `Papers.arxiv_2604_27588.Nabla.mul_top_eq_self_iff`,
  `Papers.arxiv_2604_27588.Nabla.stepOne`,
  `Papers.arxiv_2604_27588.Nabla.stepOne_mul_top_ne`,
  `Papers.arxiv_2604_27588.Nabla.not_exists_mul_unit`: exact identity $f \oplus \mathbf{0} =
  \widetilde{f}$, explicit non-unital witness, and proof that $(\nabla, \oplus)$ admits no
  multiplicative identity.
- `Papers.arxiv_2604_27588.NablaL`: left-continuous elements of `Nabla`, proved closed under
  arbitrary suprema `sSup`, binary infima `inf`, `⊤`, `⊥`, and infimal convolution $\oplus$ in
  `Nabla`, equipped with the full CI-value quantale stack (`CompleteLattice`,
  `CompletelyDistribLattice`, `Order.IsValueDistribLattice`, `CommMonoid`, `IsQuantale`,
  `Quantale.IsIntegralQuantale`, `Quantale.IsValueQuantale`).
- `Papers.arxiv_2604_27588.NablaL.stepFunctionL`,
  `Papers.arxiv_2604_27588.NablaL.stepFunctionL_wellBelow_top`,
  `Papers.arxiv_2604_27588.NablaL.stepFunctionL_wellBelow_iff`,
  `Papers.arxiv_2604_27588.NablaL.wellBelow_top_iff`: left-continuous step functions and exact
  well-below characterizations in `NablaL`.
- `Papers.arxiv_2604_27588.exists_subset_isLeftContinuous_not_isLeftContinuous_sInf`:
  counterexample showing that `NablaL` is not closed under arbitrary pointwise infima `sInf` in
  `Nabla`.

## Source correspondence

Corresponds to Section 5 of `arXiv:2604.27588v1`:
- Lemma `\label{lem:deltacd}`: `Nabla`, `Nabla.instCompleteLattice`,
  `Nabla.instCompletelyDistribLattice`, `Nabla.eval_top`, `Nabla.eval_bot`, `Nabla.eval_sSup`,
  `Nabla.eval_sInf`.
- Proposition 5.2 (sublattice $\nabla_L$): `Nabla.IsLeftContinuous`, `NablaL`,
  `Nabla.isLeftContinuous_sSup`, `Nabla.isLeftContinuous_inf`, `Nabla.isLeftContinuous_top`,
  `Nabla.isLeftContinuous_bot`, `NablaL.instCompleteLattice`,
  `exists_subset_isLeftContinuous_not_isLeftContinuous_sInf`.
- Lemma `\label{lem:wbnabla}`: `Nabla.wellBelow_top_iff`, `Nabla.wellBelow_top_iff_orderDual`,
  `NablaL.wellBelow_top_iff`.
- Corollary 5.4: `Nabla.instIsValueDistribLattice`.
- Proposition `\label{prop:civalueq}`: `Nabla.convLe`, `Nabla.convEq`, `Nabla.convLe_eq_convEq`,
  `Nabla.instCommSemigroup`, `Nabla.instIsQuantale`, `Nabla.instIsValueQuantale`,
  `Nabla.mul_top`, `Nabla.mul_top_eq_self_iff`, `Nabla.stepOne`,
  `Nabla.stepOne_mul_top_ne`, `Nabla.not_exists_mul_unit`,
  `NablaL.instCompletelyDistribLattice`, `NablaL.instIsValueDistribLattice`,
  `NablaL.instCommMonoid`, `NablaL.instIsQuantale`, `NablaL.instIsIntegralQuantale`,
  `NablaL.instIsValueQuantale`.
- Step functions for Theorem `\label{thm:topology}`: `Nabla.stepFunction`,
  `Nabla.stepFunction_wellBelow_top`, `Nabla.stepFunction_wellBelow_iff`,
  `NablaL.stepFunctionL`, `NablaL.stepFunctionL_wellBelow_top`,
  `NablaL.stepFunctionL_wellBelow_iff`.

## Formalization Notes

Two statement discrepancies in Section 5 of `arXiv:2604.27588v1` are recorded and resolved here:
1. In Proposition 5.2, $(\nabla_L, \le^{\mathrm{op}})$ is stated to be a complete sublattice of
   $(\nabla, \le^{\mathrm{op}})$, with the proof checking closure under arbitrary pointwise
   suprema $\bigvee^{\le^{\mathrm{op}}}$. While $\nabla_L$ is closed under arbitrary pointwise
   suprema $\bigvee^{\le^{\mathrm{op}}}$, binary infima $\wedge^{\le^{\mathrm{op}}}$,
   $\mathbf{0}$, and $\boldsymbol{\infty}$ — and forms a completely distributive value lattice and
   CI-value quantale in the induced order $\le^{\mathrm{op}}$ — it is not closed under arbitrary
   pointwise infima $\bigwedge^{\le^{\mathrm{op}}}$ in $\nabla$, as witnessed by
   `exists_subset_isLeftContinuous_not_isLeftContinuous_sInf`. Arbitrary infima in $\nabla_L$ are
   given by left-regularizing the pointwise infimum in $\nabla$.
2. In Proposition `\label{prop:civalueq}`, both $(\nabla, \le^{\mathrm{op}}, \oplus)$ and
   $(\nabla_L, \le^{\mathrm{op}}, \oplus)$ are stated to be CI-value quantales with neutral element
   $\mathbf{0}$. For any $f \in \nabla$, $(f \oplus \mathbf{0})(t) = \inf_{0 < r < t} f(r) =
   \widetilde{f}(t)$ (`Nabla.mul_top`), which equals $f$ if and only if $f \in \nabla_L$
   (`Nabla.mul_top_eq_self_iff`). In fact, $(\nabla, \oplus)$ admits no multiplicative identity
   (`Nabla.not_exists_mul_unit`, witnessed by `Nabla.stepOne_mul_top_ne`), so
   $(\nabla, \le^{\mathrm{op}}, \oplus)$ is a non-unital commutative value quantale, whereas
   $(\nabla_L, \le^{\mathrm{op}}, \oplus)$ is a genuine CI-value quantale with identity
   $\mathbf{0} = \top$.
-/

@[expose] public section

namespace Papers.arxiv_2604_27588

open PaperLib
open scoped ENNReal

/-- The set $\nabla$ of isotone functions $(0, +\infty) \to [0, +\infty]^{\mathrm{op}}$,
equivalently antitone functions $(0, +\infty) \to [0, +\infty]$, ordered pointwise by
$\le^{\mathrm{op}}$. -/
@[ext]
structure Nabla where
  /-- The underlying monotone function `(0, +∞) →o ℝ≥0∞ᵒᵈ`. -/
  toOrderHom : Set.Ioi (0 : ℝ) →o ℝ≥0∞ᵒᵈ

namespace Nabla

/-- Construct an element of `Nabla` from an antitone function `(0, +∞) → ℝ≥0∞`. -/
def ofAntitone (f : Set.Ioi (0 : ℝ) → ℝ≥0∞) (hf : Antitone f) : Nabla where
  toOrderHom := ⟨fun t ↦ OrderDual.toDual (f t), fun _ _ h ↦ hf h⟩

/-- Definitional formula for `Nabla.ofAntitone`. -/
theorem ofAntitone_def (f : Set.Ioi (0 : ℝ) → ℝ≥0∞) (hf : Antitone f) :
    ofAntitone f hf = ⟨⟨fun t ↦ OrderDual.toDual (f t), fun _ _ h ↦ hf h⟩⟩ := rfl

/-- Evaluate `f : Nabla` at `t : Set.Ioi (0 : ℝ)` as a value in `[0, +∞]`. -/
def eval (f : Nabla) (t : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  OrderDual.ofDual (f.toOrderHom t)

/-- Definitional formula for `Nabla.eval`. -/
theorem eval_def (f : Nabla) (t : Set.Ioi (0 : ℝ)) :
    f.eval t = OrderDual.ofDual (f.toOrderHom t) := rfl

/-- Evaluation of `Nabla.ofAntitone`. -/
@[simp, grind =]
theorem eval_ofAntitone (f : Set.Ioi (0 : ℝ) → ℝ≥0∞) (hf : Antitone f) (t : Set.Ioi (0 : ℝ)) :
    (ofAntitone f hf).eval t = f t := rfl

/-- Evaluation of `toOrderHom` in terms of `eval`. -/
@[simp, grind =]
theorem toOrderHom_apply (f : Nabla) (t : Set.Ioi (0 : ℝ)) :
    f.toOrderHom t = OrderDual.toDual (f.eval t) := rfl

/-- Extensionality for `Nabla` via `eval`. -/
theorem ext_eval {f g : Nabla} (h : ∀ t, f.eval t = g.eval t) : f = g := by
  ext t
  exact congrArg OrderDual.toDual (h t)

/-- As a map into `[0, +∞]`, every `f : Nabla` is antitone (non-increasing). -/
theorem eval_antitone (f : Nabla) : Antitone f.eval := fun _ _ h ↦ f.toOrderHom.monotone h

/-- Pointwise opposite order `≤` ($\le^{\mathrm{op}}$) on `Nabla`. -/
instance instLE : LE Nabla := ⟨fun f g ↦ f.toOrderHom ≤ g.toOrderHom⟩

/-- Pointwise opposite strict order `<` ($<^{\mathrm{op}}$) on `Nabla`. -/
instance instLT : LT Nabla := ⟨fun f g ↦ f.toOrderHom < g.toOrderHom⟩

/-- Characterization of `≤` on `Nabla` via `toOrderHom`. -/
theorem le_iff_toOrderHom {f g : Nabla} : f ≤ g ↔ f.toOrderHom ≤ g.toOrderHom := Iff.rfl

/-- Characterization of `≤` on `Nabla` via `eval`: `f ≤ g` iff `g.eval t ≤ f.eval t` for all
`t > 0`. -/
@[simp, grind =]
theorem le_iff_forall_eval {f g : Nabla} : f ≤ g ↔ ∀ t : Set.Ioi (0 : ℝ), g.eval t ≤ f.eval t :=
  Iff.rfl

/-- Order isomorphism between `Nabla` and `Set.Ioi (0 : ℝ) →o ℝ≥0∞ᵒᵈ`. -/
def orderIsoOrderHom : Nabla ≃o (Set.Ioi (0 : ℝ) →o ℝ≥0∞ᵒᵈ) where
  toFun := toOrderHom
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `Nabla.orderIsoOrderHom`. -/
theorem orderIsoOrderHom_def :
    orderIsoOrderHom =
      { toFun := toOrderHom, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := Iff.rfl } := rfl

/-- Evaluation of `Nabla.orderIsoOrderHom`. -/
@[simp, grind =]
theorem orderIsoOrderHom_apply (f : Nabla) : orderIsoOrderHom f = f.toOrderHom := rfl

/-- Evaluation of `Nabla.orderIsoOrderHom.symm`. -/
@[simp, grind =]
theorem orderIsoOrderHom_symm_apply (f : Set.Ioi (0 : ℝ) →o ℝ≥0∞ᵒᵈ) :
    orderIsoOrderHom.symm f = mk f := rfl

/-- Pointwise binary join (`⊔`) on `Nabla`. -/
noncomputable instance instMax : Max Nabla := ⟨fun f g ↦ ⟨f.toOrderHom ⊔ g.toOrderHom⟩⟩

/-- Pointwise binary meet (`⊓`) on `Nabla`. -/
noncomputable instance instMin : Min Nabla := ⟨fun f g ↦ ⟨f.toOrderHom ⊓ g.toOrderHom⟩⟩

/-- Pointwise arbitrary supremum (`sSup`) on `Nabla`. -/
noncomputable instance instSupSet : SupSet Nabla := ⟨fun F ↦ ⟨⨆ f ∈ F, f.toOrderHom⟩⟩

/-- Pointwise arbitrary infimum (`sInf`) on `Nabla`. -/
noncomputable instance instInfSet : InfSet Nabla := ⟨fun F ↦ ⟨⨅ f ∈ F, f.toOrderHom⟩⟩

/-- Top element `⊤` ($\mathbf{0}$, constant `0`) of `Nabla`. -/
instance instTop : Top Nabla := ⟨⟨⊤⟩⟩

/-- Bottom element `⊥` ($\boldsymbol{\infty}$, constant `∞`) of `Nabla`. -/
instance instBot : Bot Nabla := ⟨⟨⊥⟩⟩

/-- Pointwise `CompleteLattice` structure on `Nabla`. -/
noncomputable instance instCompleteLattice : CompleteLattice Nabla :=
  Function.Injective.completeLattice toOrderHom (fun _ _ ↦ Nabla.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

/-- Evaluation of `⊤` ($\mathbf{0}$) in `Nabla` is `0`. -/
@[simp, grind =]
theorem eval_top (t : Set.Ioi (0 : ℝ)) : (⊤ : Nabla).eval t = 0 := rfl

/-- Evaluation of `⊥` ($\boldsymbol{\infty}$) in `Nabla` is `⊤` ($+\infty$). -/
@[simp, grind =]
theorem eval_bot (t : Set.Ioi (0 : ℝ)) : (⊥ : Nabla).eval t = ⊤ := rfl

/-- Evaluation of binary join `⊔` in `Nabla` is pointwise `min` in `[0, +∞]`. -/
@[simp, grind =]
theorem eval_sup (f g : Nabla) (t : Set.Ioi (0 : ℝ)) :
    (f ⊔ g).eval t = min (f.eval t) (g.eval t) := rfl

/-- Evaluation of binary meet `⊓` in `Nabla` is pointwise `max` in `[0, +∞]`. -/
@[simp, grind =]
theorem eval_inf (f g : Nabla) (t : Set.Ioi (0 : ℝ)) :
    (f ⊓ g).eval t = max (f.eval t) (g.eval t) := rfl

/-- Evaluation of `sSup` in `Nabla` is pointwise infimum in `[0, +∞]`. -/
@[simp, grind =]
theorem eval_sSup (F : Set Nabla) (t : Set.Ioi (0 : ℝ)) :
    (sSup F).eval t = ⨅ f ∈ F, f.eval t := by
  change OrderDual.ofDual ((⨆ f ∈ F, f.toOrderHom) t) = ⨅ f ∈ F, f.eval t
  simp only [OrderHom.iSup_apply, ofDual_iSup]
  rfl

/-- Evaluation of `iSup` in `Nabla` is pointwise indexed infimum in `[0, +∞]`. -/
@[simp, grind =]
theorem eval_iSup {ι : Sort*} (f : ι → Nabla) (t : Set.Ioi (0 : ℝ)) :
    (⨆ i, f i).eval t = ⨅ i, (f i).eval t := by
  rw [iSup, eval_sSup, iInf_range]

/-- Evaluation of `sInf` in `Nabla` is pointwise supremum in `[0, +∞]`. -/
@[simp, grind =]
theorem eval_sInf (F : Set Nabla) (t : Set.Ioi (0 : ℝ)) :
    (sInf F).eval t = ⨆ f ∈ F, f.eval t := by
  change OrderDual.ofDual ((⨅ f ∈ F, f.toOrderHom) t) = ⨆ f ∈ F, f.eval t
  simp only [OrderHom.iInf_apply, ofDual_iInf]
  rfl

/-- Evaluation of `iInf` in `Nabla` is pointwise indexed supremum in `[0, +∞]`. -/
@[simp, grind =]
theorem eval_iInf {ι : Sort*} (f : ι → Nabla) (t : Set.Ioi (0 : ℝ)) :
    (⨅ i, f i).eval t = ⨆ i, (f i).eval t := by
  rw [iInf, eval_sInf, iSup_range]

/-- `Nabla` is a completely distributive lattice (via the order isomorphism with
`(0, +∞) →o ℝ≥0∞ᵒᵈ`). -/
noncomputable instance instCompletelyDistribLattice : CompletelyDistribLattice Nabla :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun f ↦ ext_eval fun t ↦ by
        simp only [eval_iInf, eval_iSup, iSup_iInf_eq] }

/-- `Nabla` is nontrivial since `⊥ ≠ ⊤`. -/
instance instNontrivial : Nontrivial Nabla :=
  ⟨⟨⊤, ⊥, fun h ↦ by
    have h1 := congrArg (fun f : Nabla ↦ f.eval ⟨1, one_pos⟩) h
    simp only [eval_top, eval_bot] at h1
    exact ENNReal.zero_ne_top h1⟩⟩

/-- Constant function in `Nabla` with value `c : ℝ≥0∞`. -/
def const (c : ℝ≥0∞) : Nabla :=
  ofAntitone (fun _ ↦ c) antitone_const

/-- Definitional formula for `Nabla.const`. -/
theorem const_def (c : ℝ≥0∞) : const c = ofAntitone (fun _ ↦ c) antitone_const := rfl

/-- Evaluation of `Nabla.const`. -/
@[simp, grind =]
theorem eval_const (c : ℝ≥0∞) (t : Set.Ioi (0 : ℝ)) : (const c).eval t = c := rfl

/-! ### Left-continuity and left regularization on `Nabla` -/

/-- A function `f : Nabla` is **left-continuous** if
`f(t) = ⨆_{0 < s < t} f(s)` in `[0, +∞]ᵒᵖ`, i.e., `f.eval t = ⨅_{0 < s < t} f.eval s` in
`[0, +∞]`. -/
def IsLeftContinuous (f : Nabla) : Prop :=
  ∀ t : Set.Ioi (0 : ℝ), f.eval t = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1

/-- Definitional formula for `Nabla.IsLeftContinuous`. -/
theorem isLeftContinuous_def (f : Nabla) :
    f.IsLeftContinuous =
      ∀ t : Set.Ioi (0 : ℝ), f.eval t = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1 := rfl

/-- Characterization of `Nabla.IsLeftContinuous` in `[0, +∞]`. -/
@[grind =]
theorem isLeftContinuous_iff (f : Nabla) :
    f.IsLeftContinuous ↔
      ∀ t : Set.Ioi (0 : ℝ), f.eval t = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1 :=
  Iff.rfl

/-- Characterization of `Nabla.IsLeftContinuous` in `[0, +∞]ᵒᵖ`, matching
`f(t) = ⋁^{≤ᵒᵖ}_{0 < s < t} f(s)`. -/
theorem isLeftContinuous_iff_orderDual (f : Nabla) :
    f.IsLeftContinuous ↔
      ∀ t : Set.Ioi (0 : ℝ),
        f.toOrderHom t = ⨆ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.toOrderHom s.1 := by
  constructor
  · intro hf t
    apply OrderDual.ofDual.injective
    simpa only [ofDual_iSup, eval_def] using hf t
  · intro hf t
    simpa only [ofDual_iSup, eval_def] using congrArg OrderDual.ofDual (hf t)

/-- For any `f : Nabla` and `t > 0`, `f.eval t ≤ ⨅_{s < t} f.eval s`. -/
theorem eval_le_iInf_lt (f : Nabla) (t : Set.Ioi (0 : ℝ)) :
    f.eval t ≤ ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1 :=
  le_iInf fun s ↦ f.eval_antitone s.2.le

/-- Left regularization $\widetilde{f}$ of `f : Nabla`, defined by
$\widetilde{f}(t) = \inf_{0 < s < t} f(s)$. -/
noncomputable def leftReg (f : Nabla) : Nabla :=
  ofAntitone (fun t ↦ ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1) fun _ _ h ↦
    le_iInf fun s ↦ iInf_le_of_le ⟨s.1, lt_of_lt_of_le s.2 h⟩ le_rfl

/-- Definitional formula for `Nabla.leftReg`. -/
theorem leftReg_def (f : Nabla) :
    f.leftReg =
      ofAntitone (fun t ↦ ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1) fun _ _ h ↦
        le_iInf fun s ↦ iInf_le_of_le ⟨s.1, lt_of_lt_of_le s.2 h⟩ le_rfl := rfl

/-- Evaluation of `Nabla.leftReg`. -/
@[simp, grind =]
theorem eval_leftReg (f : Nabla) (t : Set.Ioi (0 : ℝ)) :
    f.leftReg.eval t = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1 := rfl

/-- In `Nabla`, `f.leftReg ≤ f` (pointwise `f.eval t ≤ f.leftReg.eval t`). -/
theorem leftReg_le (f : Nabla) : f.leftReg ≤ f :=
  le_iff_forall_eval.mpr fun t ↦ f.eval_le_iInf_lt t

/-- Left regularization is monotone on `Nabla`. -/
theorem leftReg_mono : Monotone leftReg := fun _ _ h ↦
  le_iff_forall_eval.mpr fun _ ↦ iInf_mono fun s ↦ le_iff_forall_eval.mp h s.1

/-- Left regularization always produces a left-continuous element of `Nabla`. -/
theorem isLeftContinuous_leftReg (f : Nabla) : f.leftReg.IsLeftContinuous := by
  intro t
  refine le_antisymm (f.leftReg.eval_le_iInf_lt t) ?_
  refine le_iInf fun s ↦ ?_
  have hmid : (0 : ℝ) < (s.1.1 + t.1) / 2 := half_pos (add_pos s.1.2 t.2)
  let m : Set.Ioi (0 : ℝ) := ⟨(s.1.1 + t.1) / 2, hmid⟩
  have hst : s.1.1 < t.1 := s.2
  have hs_lt : s.1 < m := by change s.1.1 < (s.1.1 + t.1) / 2; linarith
  have hm_lt : m < t := by change (s.1.1 + t.1) / 2 < t.1; linarith
  exact (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ f.leftReg.eval u.1) ⟨m, hm_lt⟩).trans
    (iInf_le (fun r : {r : Set.Ioi (0 : ℝ) // r < m} ↦ f.eval r.1) ⟨s.1, hs_lt⟩)

/-- An element of `Nabla` is left-continuous if and only if it equals its left regularization. -/
theorem isLeftContinuous_iff_leftReg_eq (f : Nabla) : f.IsLeftContinuous ↔ f.leftReg = f :=
  ⟨fun h ↦ ext_eval fun t ↦ (h t).symm, fun h t ↦ by rw [← eval_leftReg, h]⟩

/-- Left regularization is idempotent. -/
@[simp, grind =]
theorem leftReg_leftReg (f : Nabla) : f.leftReg.leftReg = f.leftReg :=
  (isLeftContinuous_iff_leftReg_eq f.leftReg).mp (isLeftContinuous_leftReg f)

/-- Adjunction property: for left-continuous `g`, `g ≤ f.leftReg ↔ g ≤ f`. -/
theorem le_leftReg_iff {g f : Nabla} (hg : g.IsLeftContinuous) : g ≤ f.leftReg ↔ g ≤ f :=
  ⟨fun h ↦ h.trans f.leftReg_le, fun h ↦ by
    rw [← (isLeftContinuous_iff_leftReg_eq g).mp hg]
    exact leftReg_mono h⟩

/-- Every constant function in `Nabla` is left-continuous. -/
theorem isLeftContinuous_const (c : ℝ≥0∞) : (const c).IsLeftContinuous := fun t ↦ by
  have _ : Nonempty {s : Set.Ioi (0 : ℝ) // s < t} :=
    ⟨⟨⟨t.1 / 2, half_pos t.2⟩, half_lt_self t.2⟩⟩
  simp only [eval_const, iInf_const]

/-- `⊤` ($\mathbf{0}$) is left-continuous. -/
theorem isLeftContinuous_top : (⊤ : Nabla).IsLeftContinuous := isLeftContinuous_const 0

/-- `⊥` ($\boldsymbol{\infty}$) is left-continuous. -/
theorem isLeftContinuous_bot : (⊥ : Nabla).IsLeftContinuous := isLeftContinuous_const ⊤

/-- Left-continuous elements of `Nabla` are closed under arbitrary suprema `sSup`. -/
theorem isLeftContinuous_sSup {F : Set Nabla} (hF : ∀ f ∈ F, f.IsLeftContinuous) :
    (sSup F).IsLeftContinuous := by
  intro t
  refine le_antisymm ((sSup F).eval_le_iInf_lt t) ?_
  rw [eval_sSup]
  refine le_iInf₂ fun f hf ↦ ?_
  rw [hF f hf t]
  refine le_iInf fun s ↦ ?_
  refine (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ (sSup F).eval u.1) s).trans ?_
  rw [eval_sSup]
  exact iInf₂_le f hf

/-- Left-continuous elements of `Nabla` are closed under indexed suprema `iSup`. -/
theorem isLeftContinuous_iSup {ι : Sort*} {f : ι → Nabla} (hf : ∀ i, (f i).IsLeftContinuous) :
    (⨆ i, f i).IsLeftContinuous :=
  isLeftContinuous_sSup fun _ ⟨i, hi⟩ ↦ hi ▸ hf i

/-- Left-continuous elements of `Nabla` are closed under binary joins `⊔`. -/
theorem isLeftContinuous_sup {f g : Nabla} (hf : f.IsLeftContinuous) (hg : g.IsLeftContinuous) :
    (f ⊔ g).IsLeftContinuous := by
  rw [← sSup_pair]
  exact isLeftContinuous_sSup fun _ hh ↦ by rcases hh with rfl | rfl <;> assumption

/-- Left-continuous elements of `Nabla` are closed under binary meets `⊓`. -/
theorem isLeftContinuous_inf {f g : Nabla} (hf : f.IsLeftContinuous) (hg : g.IsLeftContinuous) :
    (f ⊓ g).IsLeftContinuous := by
  intro t
  refine le_antisymm ((f ⊓ g).eval_le_iInf_lt t) ?_
  refine le_of_forall_gt fun c hc ↦ ?_
  rw [eval_inf, max_lt_iff, hf t, hg t, iInf_lt_iff, iInf_lt_iff] at hc
  obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := hc
  let s : Set.Ioi (0 : ℝ) := ⟨max s₁.1.1 s₂.1.1, lt_max_of_lt_left s₁.1.2⟩
  have hst : s < t := max_lt s₁.2 s₂.2
  refine lt_of_le_of_lt
    (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ (f ⊓ g).eval u.1) ⟨s, hst⟩) ?_
  rw [eval_inf]
  exact max_lt (lt_of_le_of_lt (f.eval_antitone (le_max_left s₁.1.1 s₂.1.1)) hs₁)
    (lt_of_le_of_lt (g.eval_antitone (le_max_right s₁.1.1 s₂.1.1)) hs₂)

/-- Helper: `⨅ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = 0`. -/
private theorem iInf_nat_succ_inv_eq_zero :
    (⨅ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (show (δ : ℝ≥0∞) ≠ 0 by exact_mod_cast hδ.ne')
  refine (iInf_le _ n).trans (le_trans ?_ hn.le)
  have hle_nat : (n : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ n
  exact ENNReal.inv_le_inv.mpr hle_nat

/-- Piecewise antitone function taking a higher antitone branch on a downward-closed predicate
`P` and a lower antitone branch elsewhere. -/
theorem antitone_ite_downward {P : Set.Ioi (0 : ℝ) → Prop} [DecidablePred P]
    {a b : Set.Ioi (0 : ℝ) → ℝ≥0∞} (hP : ∀ s₁ s₂, s₁ ≤ s₂ → P s₂ → P s₁)
    (ha : Antitone a) (hb : Antitone b) (hba : ∀ s, b s ≤ a s) :
    Antitone (fun s ↦ if P s then a s else b s) := fun s₁ s₂ hs ↦ by
  dsimp only
  split_ifs with h2 h1 h1
  · exact ha hs
  · exact (h1 (hP s₁ s₂ hs h2)).elim
  · exact (hb hs).trans (hba s₁)
  · exact hb hs

/-! ### Step functions and the well-below relation in `Nabla` -/

/-- Step function $f_{t, \varepsilon} \in \nabla$ taking value $+\infty$ on $(0, t)$ and
$\varepsilon$ on $[t, +\infty)$. -/
noncomputable def stepFunction (t ε : Set.Ioi (0 : ℝ)) : Nabla :=
  ofAntitone (fun s ↦ if s < t then ⊤ else ENNReal.ofReal ε.1)
    (antitone_ite_downward (fun _ _ hs h2 ↦ lt_of_le_of_lt hs h2)
      antitone_const antitone_const fun _ ↦ le_top)

/-- Definitional formula for `Nabla.stepFunction`. -/
theorem stepFunction_def (t ε : Set.Ioi (0 : ℝ)) :
    stepFunction t ε =
      ofAntitone (fun s ↦ if s < t then ⊤ else ENNReal.ofReal ε.1)
        (antitone_ite_downward (fun _ _ hs h2 ↦ lt_of_le_of_lt hs h2)
          antitone_const antitone_const fun _ ↦ le_top) := rfl

/-- Evaluation of `Nabla.stepFunction`. -/
@[simp, grind =]
theorem eval_stepFunction (t ε s : Set.Ioi (0 : ℝ)) :
    (stepFunction t ε).eval s = if s < t then ⊤ else ENNReal.ofReal ε.1 := rfl

/-- For any `t, ε > 0` and any `g : Nabla`, `stepFunction t ε` is well below `g` in `Nabla` if and
only if `g.eval t < ENNReal.ofReal ε.1`. -/
theorem stepFunction_wellBelow_iff (t ε : Set.Ioi (0 : ℝ)) (g : Nabla) :
    Order.WellBelow (stepFunction t ε) g ↔ g.eval t < ENNReal.ofReal ε.1 := by
  constructor
  · intro hwb
    by_contra hge
    have hle : ENNReal.ofReal ε.1 ≤ g.eval t := not_lt.mp hge
    let h : ℕ → Nabla := fun n ↦
      ofAntitone (fun s ↦ if s ≤ t then g.eval s + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ else g.eval s)
        (antitone_ite_downward (fun _ _ hs h2 ↦ hs.trans h2)
          (fun _ _ hs ↦ add_le_add_left (g.eval_antitone hs) _) g.eval_antitone
          fun _ ↦ le_self_add)
    have h_eval : ∀ n s, (h n).eval s =
        if s ≤ t then g.eval s + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ else g.eval s := fun _ _ ↦ rfl
    have hsup : g ≤ ⨆ n : ℕ, h n := le_iff_forall_eval.mpr fun s ↦ by
      rw [eval_iSup]
      by_cases hst : s ≤ t
      · simp only [h_eval, hst, ↓reduceIte]
        rw [← ENNReal.add_iInf, iInf_nat_succ_inv_eq_zero, add_zero]
      · simp only [h_eval, hst, ↓reduceIte, iInf_const, le_rfl]
    obtain ⟨f, ⟨n, rfl⟩, hsf⟩ := hwb (Set.range h) (by rwa [sSup_range])
    have hnt : (h n).eval t ≤ (stepFunction t ε).eval t := le_iff_forall_eval.mp hsf t
    simp only [h_eval, le_refl, ↓reduceIte, eval_stepFunction, lt_irrefl] at hnt
    have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
    have hg_ne_top : g.eval t ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hnt)
    have hlt : ENNReal.ofReal ε.1 < g.eval t + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      lt_of_le_of_lt hle (ENNReal.lt_add_right hg_ne_top hpos.ne')
    exact not_lt_of_ge hnt hlt
  · intro hlt F hF
    have hinf : (⨅ f ∈ F, f.eval t) < ENNReal.ofReal ε.1 := by
      have hle : (sSup F).eval t ≤ g.eval t := le_iff_forall_eval.mp hF t
      rw [eval_sSup] at hle
      exact lt_of_le_of_lt hle hlt
    rw [iInf_lt_iff] at hinf
    obtain ⟨f, hft⟩ := hinf
    rw [iInf_lt_iff] at hft
    obtain ⟨hfF, hft⟩ := hft
    refine ⟨f, hfF, le_iff_forall_eval.mpr fun s ↦ ?_⟩
    rw [eval_stepFunction]
    split_ifs with hst
    · exact le_top
    · exact (f.eval_antitone (not_lt.mp hst)).trans hft.le

/-- Every step function `stepFunction t ε` is well below `⊤` ($\mathbf{0}$) in `Nabla`. -/
theorem stepFunction_wellBelow_top (t ε : Set.Ioi (0 : ℝ)) :
    Order.WellBelow (stepFunction t ε) (⊤ : Nabla) := by
  rw [stepFunction_wellBelow_iff, eval_top]
  exact ENNReal.ofReal_pos.mpr ε.2

/-- Characterization of elements well below $\mathbf{0}$ in $\nabla$:
`f : Nabla` is well below `⊤` if and only if there exists `s > 0` such that `f.eval t = ⊤` for all
`0 < t < s`, and `0 < ⨅ t, f.eval t`. (This holds for all `f : Nabla`, including `f = ⊥`.) -/
theorem wellBelow_top_iff (f : Nabla) :
    Order.WellBelow f (⊤ : Nabla) ↔
      (∃ s : Set.Ioi (0 : ℝ), ∀ t : Set.Ioi (0 : ℝ), t < s → f.eval t = ⊤) ∧
        0 < ⨅ t : Set.Ioi (0 : ℝ), f.eval t := by
  constructor
  · intro hwb
    refine ⟨?_, ?_⟩
    · have hex : ∃ t₀ : Set.Ioi (0 : ℝ), f.eval t₀ = ⊤ := by
        by_contra hno
        push Not at hno
        let g : ℕ → Nabla := fun n ↦
          ofAntitone (fun t ↦ if t.1 < ((n + 1 : ℕ) : ℝ)⁻¹ then f.eval t + 1 else 0)
            (antitone_ite_downward (fun _ _ ht h2 ↦ lt_of_le_of_lt ht h2)
              (fun _ _ ht ↦ add_le_add_left (f.eval_antitone ht) 1) antitone_const
              fun _ ↦ zero_le)
        have hsup : (⊤ : Nabla) ≤ ⨆ n : ℕ, g n := le_iff_forall_eval.mpr fun t ↦ by
          rw [eval_iSup, eval_top]
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt t.2
          refine (iInf_le _ n).trans ?_
          have hnot : ¬ t.1 < ((n + 1 : ℕ) : ℝ)⁻¹ := by
            have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            rw [one_div, ← hcast] at hn
            exact not_lt.mpr hn.le
          exact le_of_eq (ite_eq_right_iff.mpr fun h' ↦ (hnot h').elim)
        obtain ⟨_, ⟨n, rfl⟩, hfu⟩ := hwb (Set.range g) (by rwa [sSup_range])
        have hinv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
        let t₀ : Set.Ioi (0 : ℝ) := ⟨(((n + 1 : ℕ) : ℝ)⁻¹) / 2, half_pos hinv⟩
        have hle := le_iff_forall_eval.mp hfu t₀
        have ht₀_lt : t₀.1 < ((n + 1 : ℕ) : ℝ)⁻¹ := half_lt_self hinv
        rw [show (g n).eval t₀ = f.eval t₀ + 1 from
          ite_eq_left_iff.mpr fun h' ↦ (h' ht₀_lt).elim] at hle
        exact not_lt_of_ge hle (ENNReal.lt_add_right (hno t₀) one_ne_zero)
      obtain ⟨t₀, ht₀⟩ := hex
      exact ⟨t₀, fun t ht ↦ top_unique (ht₀ ▸ f.eval_antitone ht.le)⟩
    · by_contra hle0
      have hinf0 : (⨅ t : Set.Ioi (0 : ℝ), f.eval t) = 0 := le_antisymm (not_lt.mp hle0) bot_le
      let h : ℕ → Nabla := fun n ↦ const (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      have hsup : (⊤ : Nabla) ≤ ⨆ n : ℕ, h n := le_iff_forall_eval.mpr fun t ↦ by
        rw [eval_iSup, eval_top]
        simpa only [h, eval_const] using iInf_nat_succ_inv_eq_zero.le
      obtain ⟨_, ⟨n, rfl⟩, hfu⟩ := hwb (Set.range h) (by rwa [sSup_range])
      have hlt : (⨅ t : Set.Ioi (0 : ℝ), f.eval t) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        hinf0.symm ▸ ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
      obtain ⟨tₙ, htₙ⟩ := iInf_lt_iff.mp hlt
      exact not_lt_of_ge (le_iff_forall_eval.mp hfu tₙ) htₙ
  · rintro ⟨⟨s, hs⟩, hinf⟩ F hF
    have hFs : (⨅ g ∈ F, g.eval s) = 0 := by
      have hle : (sSup F).eval s ≤ (⊤ : Nabla).eval s := le_iff_forall_eval.mp hF s
      rw [eval_sSup, eval_top] at hle
      exact le_antisymm hle bot_le
    have hlt : (⨅ g ∈ F, g.eval s) < ⨅ t : Set.Ioi (0 : ℝ), f.eval t := hFs.symm ▸ hinf
    obtain ⟨g, hgs⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hgF, hgs⟩ := iInf_lt_iff.mp hgs
    refine ⟨g, hgF, le_iff_forall_eval.mpr fun t ↦ ?_⟩
    by_cases hts : t < s
    · rw [hs t hts]
      exact le_top
    · exact (g.eval_antitone (not_lt.mp hts)).trans (hgs.le.trans (iInf_le _ t))

/-- Dual-order phrasing of `Nabla.wellBelow_top_iff`, matching
$\bigvee^{\le^{\mathrm{op}}} \{f(t) : t \in (0, +\infty)\} <^{\mathrm{op}} 0$. -/
theorem wellBelow_top_iff_orderDual (f : Nabla) :
    Order.WellBelow f (⊤ : Nabla) ↔
      (∃ s : Set.Ioi (0 : ℝ), ∀ t : Set.Ioi (0 : ℝ), t < s → f.eval t = ⊤) ∧
        (⨆ t : Set.Ioi (0 : ℝ), f.toOrderHom t) < (⊤ : ℝ≥0∞ᵒᵈ) := by
  rw [wellBelow_top_iff f]
  refine and_congr_right fun _ ↦ ?_
  change 0 < (⨅ t : Set.Ioi (0 : ℝ), f.eval t) ↔
    OrderDual.toDual (⨅ t : Set.Ioi (0 : ℝ), f.eval t) < OrderDual.toDual (0 : ℝ≥0∞)
  exact Iff.rfl

/-- `Nabla` is a value distributive lattice. -/
instance instIsValueDistribLattice : Order.IsValueDistribLattice Nabla where
  bot_wellBelow_top := Order.bot_wellBelow_top_iff.mpr inferInstance
  sup_wellBelow_top {f g} hf hg := by
    obtain ⟨⟨sf, hsf⟩, hinf_f⟩ := (wellBelow_top_iff f).mp hf
    obtain ⟨⟨sg, hsg⟩, hinf_g⟩ := (wellBelow_top_iff g).mp hg
    rw [wellBelow_top_iff]
    refine ⟨⟨⟨min sf.1 sg.1, lt_min sf.2 sg.2⟩, fun t ht ↦ ?_⟩, ?_⟩
    · rw [eval_sup, hsf t (lt_of_lt_of_le ht (min_le_left _ _)),
        hsg t (lt_of_lt_of_le ht (min_le_right _ _)), min_self]
    · refine lt_of_lt_of_le (lt_min hinf_f hinf_g) (le_iInf fun t ↦ ?_)
      rw [eval_sup]
      exact min_le_min (iInf_le _ t) (iInf_le _ t)

/-! ### Infimal convolution $\oplus$ and commutative value quantale structure on `Nabla` -/

/-- Infimal convolution of `f, g : Nabla` indexed by `r + s ≤ t`. -/
noncomputable def convLe (f g : Nabla) (t : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ⨅ p : {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // p.1.1 + p.2.1 ≤ t.1},
    f.eval p.1.1 + g.eval p.1.2

/-- Definitional formula for `Nabla.convLe`. -/
theorem convLe_def (f g : Nabla) (t : Set.Ioi (0 : ℝ)) :
    convLe f g t =
      ⨅ p : {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // p.1.1 + p.2.1 ≤ t.1},
        f.eval p.1.1 + g.eval p.1.2 := rfl

/-- Infimal convolution of `f, g : Nabla` indexed by `r + s = t`. -/
noncomputable def convEq (f g : Nabla) (t : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ⨅ p : {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // p.1.1 + p.2.1 = t.1},
    f.eval p.1.1 + g.eval p.1.2

/-- Definitional formula for `Nabla.convEq`. -/
theorem convEq_def (f g : Nabla) (t : Set.Ioi (0 : ℝ)) :
    convEq f g t =
      ⨅ p : {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // p.1.1 + p.2.1 = t.1},
        f.eval p.1.1 + g.eval p.1.2 := rfl

/-- The `≤`-indexed and `=`-indexed infimal convolutions on `Nabla` coincide. -/
theorem convLe_eq_convEq (f g : Nabla) (t : Set.Ioi (0 : ℝ)) :
    convLe f g t = convEq f g t := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
    exact iInf_le_of_le ⟨⟨r, s⟩, hrs.le⟩ le_rfl
  · refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
    have htr_pos : 0 < t.1 - r.1 := by
      have hs : 0 < s.1 := s.2
      linarith
    let s' : Set.Ioi (0 : ℝ) := ⟨t.1 - r.1, htr_pos⟩
    have hs_le : s ≤ s' := by change s.1 ≤ t.1 - r.1; linarith
    have hsum : r.1 + s'.1 = t.1 := by change r.1 + (t.1 - r.1) = t.1; ring
    exact iInf_le_of_le ⟨⟨r, s'⟩, hsum⟩ (add_le_add_right (g.eval_antitone hs_le) _)

/-- Infimal convolution is antitone in `t`. -/
theorem convLe_antitone (f g : Nabla) : Antitone (convLe f g) := fun _ _ ht ↦
  le_iInf fun ⟨p, hp⟩ ↦ iInf_le_of_le ⟨p, hp.trans ht⟩ le_rfl

/-- Infimal convolution multiplication (`*`, denoted $\oplus$ in the paper) on `Nabla`. -/
noncomputable instance instMul : Mul Nabla :=
  ⟨fun f g ↦ ofAntitone (convLe f g) (convLe_antitone f g)⟩

/-- Evaluation of `f * g` in `Nabla` via `convEq`. -/
@[simp, grind =]
theorem eval_mul (f g : Nabla) (t : Set.Ioi (0 : ℝ)) :
    (f * g).eval t = convEq f g t :=
  convLe_eq_convEq f g t

/-- Evaluation of `f * g` in `Nabla` via `convLe`. -/
theorem eval_mul_eq_convLe (f g : Nabla) (t : Set.Ioi (0 : ℝ)) :
    (f * g).eval t = convLe f g t := rfl

/-- Three-fold infimal convolution identity on `Nabla`. -/
private theorem eval_mul_mul_eq_triple (f g h : Nabla) (t : Set.Ioi (0 : ℝ)) :
    ((f * g) * h).eval t =
      ⨅ p : {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) //
          p.1.1 + p.2.1.1 + p.2.2.1 = t.1},
        f.eval p.1.1 + g.eval p.1.2.1 + h.eval p.1.2.2 := by
  rw [eval_mul, convEq_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨⟨u, v, s⟩, huvs⟩ ↦ ?_
    let r : Set.Ioi (0 : ℝ) := ⟨u.1 + v.1, add_pos u.2 v.2⟩
    have hrs : r.1 + s.1 = t.1 := huvs
    refine (iInf_le (fun q : {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // q.1.1 + q.2.1 = t.1} ↦
      (f * g).eval q.1.1 + h.eval q.1.2) ⟨⟨r, s⟩, hrs⟩).trans ?_
    rw [eval_mul, convEq_def]
    exact add_le_add_left (iInf_le (fun q : {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) //
      q.1.1 + q.2.1 = r.1} ↦ f.eval q.1.1 + g.eval q.1.2) ⟨⟨u, v⟩, rfl⟩) _
  · refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
    rw [eval_mul, convEq_def, ENNReal.iInf_add]
    refine le_iInf fun ⟨⟨u, v⟩, huv⟩ ↦ ?_
    have huvs : u.1 + v.1 + s.1 = t.1 := by rw [huv, hrs]
    exact iInf_le (fun p : {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) //
      p.1.1 + p.2.1.1 + p.2.2.1 = t.1} ↦ f.eval p.1.1 + g.eval p.1.2.1 + h.eval p.1.2.2)
      ⟨⟨u, v, s⟩, huvs⟩

/-- Commutative semigroup structure on `Nabla` under infimal convolution $\oplus$. -/
noncomputable instance instCommSemigroup : CommSemigroup Nabla where
  mul_comm f g := ext_eval fun t ↦ by
    simp only [eval_mul, convEq_def]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
      refine iInf_le_of_le ⟨⟨s, r⟩, by linarith⟩ ?_
      rw [add_comm]
    · refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
      refine iInf_le_of_le ⟨⟨s, r⟩, by linarith⟩ ?_
      rw [add_comm]
  mul_assoc f g h := ext_eval fun t ↦ by
    rw [eval_mul_mul_eq_triple]
    have hright :
        (f * (g * h)).eval t =
          ⨅ p : {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) //
              p.1.1 + p.2.1.1 + p.2.2.1 = t.1},
            f.eval p.1.1 + g.eval p.1.2.1 + h.eval p.1.2.2 := by
      rw [eval_mul, convEq_def]
      refine le_antisymm ?_ ?_
      · refine le_iInf fun ⟨⟨u, v, s⟩, huvs⟩ ↦ ?_
        let w : Set.Ioi (0 : ℝ) := ⟨v.1 + s.1, add_pos v.2 s.2⟩
        have huw : u.1 + w.1 = t.1 := by change u.1 + (v.1 + s.1) = t.1; linarith
        refine (iInf_le (fun q : {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // q.1.1 + q.2.1 = t.1} ↦
          f.eval q.1.1 + (g * h).eval q.1.2) ⟨⟨u, w⟩, huw⟩).trans ?_
        rw [eval_mul, convEq_def, add_assoc]
        exact add_le_add_right (iInf_le (fun q : {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) //
          q.1.1 + q.2.1 = w.1} ↦ g.eval q.1.1 + h.eval q.1.2) ⟨⟨v, s⟩, rfl⟩) _
      · refine le_iInf fun ⟨⟨u, w⟩, huw⟩ ↦ ?_
        rw [eval_mul, convEq_def, ENNReal.add_iInf]
        refine le_iInf fun ⟨⟨v, s⟩, hvs⟩ ↦ ?_
        have huvs : u.1 + v.1 + s.1 = t.1 := by linarith
        refine (iInf_le (fun p : {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) //
          p.1.1 + p.2.1.1 + p.2.2.1 = t.1} ↦ f.eval p.1.1 + g.eval p.1.2.1 + h.eval p.1.2.2)
          ⟨⟨u, v, s⟩, huvs⟩).trans ?_
        rw [add_assoc]
    exact hright.symm

/-- Left distributivity of `*` over `sSup` on `Nabla`. -/
private theorem mul_sSup_distrib_aux (f : Nabla) (S : Set Nabla) :
    f * sSup S = ⨆ g ∈ S, f * g := ext_eval fun t ↦ by
  rw [eval_mul, convEq_def, eval_iSup]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun g ↦ ?_
    rw [eval_iSup]
    refine le_iInf fun hg ↦ ?_
    rw [eval_mul, convEq_def]
    refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
    refine (iInf_le (fun q : {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // q.1.1 + q.2.1 = t.1} ↦
      f.eval q.1.1 + (sSup S).eval q.1.2) ⟨⟨r, s⟩, hrs⟩).trans ?_
    rw [eval_sSup]
    exact add_le_add_right (iInf₂_le g hg) _
  · refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
    rw [eval_sSup, ENNReal.add_iInf]
    refine le_iInf fun g ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hg ↦ ?_
    refine (iInf_le (fun u : Nabla ↦ (⨆ _ : u ∈ S, f * u).eval t) g).trans ?_
    rw [eval_iSup]
    refine (iInf_le (fun _ : g ∈ S ↦ (f * g).eval t) hg).trans ?_
    rw [eval_mul, convEq_def]
    exact iInf_le (fun q : {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // q.1.1 + q.2.1 = t.1} ↦
      f.eval q.1.1 + g.eval q.1.2) ⟨⟨r, s⟩, hrs⟩

/-- `Nabla` is a quantale under infimal convolution $\oplus$. -/
instance instIsQuantale : IsQuantale Nabla where
  mul_sSup_distrib := mul_sSup_distrib_aux
  sSup_mul_distrib S f := by
    rw [mul_comm, mul_sSup_distrib_aux]
    congr 1
    ext g
    simp only [mul_comm]

/-- `Nabla` is a commutative value quantale under infimal convolution $\oplus$. -/
instance instIsValueQuantale : Quantale.IsValueQuantale Nabla where

/-- Convolving any `f : Nabla` with `⊤` ($\mathbf{0}$) produces its left regularization
`f.leftReg`. -/
@[simp, grind =]
theorem mul_top (f : Nabla) : f * ⊤ = f.leftReg := by
  refine ext_eval fun t ↦ ?_
  rw [eval_mul, convEq_def, eval_leftReg]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨r, hr⟩ ↦ ?_
    let s : Set.Ioi (0 : ℝ) := ⟨t.1 - r.1, sub_pos.mpr hr⟩
    have hrs : r.1 + s.1 = t.1 := by change r.1 + (t.1 - r.1) = t.1; ring
    refine (iInf_le (fun q : {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // q.1.1 + q.2.1 = t.1} ↦
      f.eval q.1.1 + (⊤ : Nabla).eval q.1.2) ⟨⟨r, s⟩, hrs⟩).trans ?_
    rw [eval_top, add_zero]
  · refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
    rw [eval_top, add_zero]
    have hrt : r < t := by
      change r.1 < t.1
      have hs : 0 < s.1 := s.2
      linarith
    exact iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ f.eval u.1) ⟨r, hrt⟩

/-- Convolving `⊤` ($\mathbf{0}$) on the left with `f : Nabla` also produces `f.leftReg`. -/
@[simp, grind =]
theorem top_mul (f : Nabla) : ⊤ * f = f.leftReg := by
  rw [mul_comm, mul_top]

/-- `f * ⊤ = f` holds in `Nabla` if and only if `f` is left-continuous. -/
theorem mul_top_eq_self_iff (f : Nabla) : f * ⊤ = f ↔ f.IsLeftContinuous := by
  rw [mul_top, isLeftContinuous_iff_leftReg_eq]

/-- Concrete non-left-continuous element of `Nabla`: `1` on `(0, 1)` and `0` on `[1, +∞)`. -/
noncomputable def stepOne : Nabla :=
  ofAntitone (fun t ↦ if t.1 < 1 then 1 else 0)
    (antitone_ite_downward (fun _ _ ht h2 ↦ lt_of_le_of_lt ht h2)
      antitone_const antitone_const fun _ ↦ zero_le)

/-- Definitional formula for `Nabla.stepOne`. -/
theorem stepOne_def :
    stepOne =
      ofAntitone (fun t ↦ if t.1 < 1 then 1 else 0)
        (antitone_ite_downward (fun _ _ ht h2 ↦ lt_of_le_of_lt ht h2)
          antitone_const antitone_const fun _ ↦ zero_le) := rfl

/-- Evaluation of `Nabla.stepOne`. -/
@[simp, grind =]
theorem eval_stepOne (t : Set.Ioi (0 : ℝ)) :
    stepOne.eval t = if t.1 < 1 then 1 else 0 := rfl

/-- Explicit witness that `⊤` ($\mathbf{0}$) is not a multiplicative identity for `*` on `Nabla`:
`stepOne * ⊤ ≠ stepOne`. -/
theorem stepOne_mul_top_ne : stepOne * ⊤ ≠ stepOne := by
  intro heq
  rw [mul_top] at heq
  have h1 := congrArg (fun g : Nabla ↦ g.eval ⟨1, one_pos⟩) heq
  rw [eval_leftReg] at h1
  have hlhs : (⨅ s : {s : Set.Ioi (0 : ℝ) // s < ⟨1, one_pos⟩}, stepOne.eval s.1) = 1 := by
    have _ : Nonempty {s : Set.Ioi (0 : ℝ) // s < ⟨1, one_pos⟩} :=
      ⟨⟨⟨1 / 2, by norm_num⟩, by change (1 / 2 : ℝ) < 1; norm_num⟩⟩
    have hconst : ∀ s : {s : Set.Ioi (0 : ℝ) // s < ⟨1, one_pos⟩}, stepOne.eval s.1 = 1 :=
      fun s ↦ by
        have hs : s.1.1 < 1 := s.2
        simp only [eval_stepOne, hs, ↓reduceIte]
    simp only [hconst, iInf_const]
  have hrhs : stepOne.eval ⟨1, one_pos⟩ = 0 := by
    simp only [eval_stepOne, lt_irrefl, ↓reduceIte]
  rw [hlhs, hrhs] at h1
  exact one_ne_zero h1

/-- `(Nabla, *)` admits no right (or two-sided) multiplicative identity: any unit `e` would satisfy
`e.leftReg = ⊤ * e = ⊤`, hence `e = ⊤`, contradicting `stepOne_mul_top_ne`. -/
theorem not_exists_mul_unit : ¬ ∃ e : Nabla, ∀ f : Nabla, f * e = f := by
  rintro ⟨e, he⟩
  have he_top : e = ⊤ := by
    have h1 : e.leftReg = ⊤ := by
      rw [← top_mul]
      exact he ⊤
    exact top_unique (h1 ▸ e.leftReg_le)
  exact stepOne_mul_top_ne (he_top ▸ he stepOne)

/-- Infimal convolution preserves left-continuity: if `f` and `g` are left-continuous, so is
`f * g`. -/
theorem isLeftContinuous_mul {f g : Nabla} (hf : f.IsLeftContinuous) (hg : g.IsLeftContinuous) :
    (f * g).IsLeftContinuous := by
  intro t
  refine le_antisymm ((f * g).eval_le_iInf_lt t) ?_
  rw [eval_mul, convEq_def]
  refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
  rw [hf r, hg s, ENNReal.iInf_add]
  refine le_iInf fun ⟨r', hr'⟩ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ⟨s', hs'⟩ ↦ ?_
  let t' : Set.Ioi (0 : ℝ) := ⟨r'.1 + s'.1, add_pos r'.2 s'.2⟩
  have ht'_lt : t' < t := by
    change r'.1 + s'.1 < t.1
    have hr'1 : r'.1 < r.1 := hr'
    have hs'1 : s'.1 < s.1 := hs'
    linarith
  refine (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ (f * g).eval u.1) ⟨t', ht'_lt⟩).trans ?_
  rw [eval_mul, convEq_def]
  exact iInf_le (fun q : {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // q.1.1 + q.2.1 = t'.1} ↦
    f.eval q.1.1 + g.eval q.1.2) ⟨⟨r', s'⟩, rfl⟩

end Nabla

/-! ### Non-closure of $\nabla_L$ under arbitrary infima in $\nabla$ -/

/-- Counterexample showing that the left-continuous subset $\nabla_L \subseteq \nabla$ is not
closed under arbitrary pointwise infima (`sInf` in `Nabla`, i.e., $\bigwedge^{\le^{\mathrm{op}}}$):
the family $f_n(t) = 1$ on $(0, 1 - \frac{1}{2(n+1)}]$ and $0$ on $(1 - \frac{1}{2(n+1)}, \infty)$
lies in $\nabla_L$, while its $\nabla$-infimum takes value $1$ on $(0, 1)$ and $0$ on $[1, \infty)$
and fails to be left-continuous at $t = 1$. -/
theorem exists_subset_isLeftContinuous_not_isLeftContinuous_sInf :
    ∃ F : Set Nabla, (∀ f ∈ F, f.IsLeftContinuous) ∧ ¬ (sInf F).IsLeftContinuous := by
  let cut : ℕ → ℝ := fun n ↦ 1 - (2 * ((n + 1 : ℕ) : ℝ))⁻¹
  let f : ℕ → Nabla := fun n ↦
    Nabla.ofAntitone (fun t ↦ if t.1 ≤ cut n then 1 else 0)
      (Nabla.antitone_ite_downward (fun _ _ ht h2 ↦ le_trans ht h2)
        antitone_const antitone_const fun _ ↦ zero_le)
  have hf_eval : ∀ n t, (f n).eval t = if t.1 ≤ cut n then 1 else 0 := fun _ _ ↦ rfl
  refine ⟨Set.range f, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ t
    refine le_antisymm ((f n).eval_le_iInf_lt t) ?_
    by_cases ht : t.1 ≤ cut n
    · rw [hf_eval, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
      let s₀ : Set.Ioi (0 : ℝ) := ⟨t.1 / 2, half_pos t.2⟩
      have hs₀_lt : s₀ < t := half_lt_self t.2
      have hs₀_le : s₀.1 ≤ cut n := le_trans (le_of_lt hs₀_lt) ht
      refine (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ (f n).eval u.1)
        ⟨s₀, hs₀_lt⟩).trans ?_
      rw [hf_eval, ite_eq_left_iff.mpr fun h ↦ (h hs₀_le).elim]
    · rw [hf_eval, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
      have hgt : cut n < t.1 := lt_of_not_ge ht
      have hcut_pos : 0 < cut n := by
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        have h2n : (2 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
        have hinv : (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2n
        change 0 < 1 - (2 * ((n + 1 : ℕ) : ℝ))⁻¹
        linarith
      let s₀ : Set.Ioi (0 : ℝ) := ⟨(cut n + t.1) / 2, half_pos (add_pos hcut_pos t.2)⟩
      have hs₀_lt : s₀ < t := by change (cut n + t.1) / 2 < t.1; linarith
      have hs₀_not : ¬ s₀.1 ≤ cut n := by change ¬ (cut n + t.1) / 2 ≤ cut n; linarith
      refine (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ (f n).eval u.1)
        ⟨s₀, hs₀_lt⟩).trans ?_
      rw [hf_eval, ite_eq_right_iff.mpr fun h ↦ (hs₀_not h).elim]
  · intro hlc
    have h1 := hlc ⟨1, one_pos⟩
    have hlhs : (sInf (Set.range f)).eval ⟨1, one_pos⟩ = 0 := by
      rw [Nabla.eval_sInf]
      refine le_antisymm ?_ bot_le
      refine iSup₂_le fun g hg ↦ ?_
      obtain ⟨n, rfl⟩ := hg
      have hnot : ¬ (1 : ℝ) ≤ cut n := by
        have hpos : (0 : ℝ) < (2 * ((n + 1 : ℕ) : ℝ))⁻¹ :=
          inv_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr (Nat.succ_pos n)))
        change ¬ (1 : ℝ) ≤ 1 - (2 * ((n + 1 : ℕ) : ℝ))⁻¹
        linarith
      rw [hf_eval, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    have hrhs :
        (⨅ s : {s : Set.Ioi (0 : ℝ) // s < ⟨1, one_pos⟩}, (sInf (Set.range f)).eval s.1) = 1 := by
      have hval : ∀ s : {s : Set.Ioi (0 : ℝ) // s < ⟨1, one_pos⟩},
          (sInf (Set.range f)).eval s.1 = 1 := fun s ↦ by
        rw [Nabla.eval_sInf]
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun g hg ↦ ?_
          obtain ⟨n, rfl⟩ := hg
          rw [hf_eval]
          split_ifs
          · exact le_rfl
          · exact zero_le
        · have hs_lt : s.1.1 < 1 := s.2
          have hgap : 0 < 1 - s.1.1 := sub_pos.mpr hs_lt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
          have hs_le : s.1.1 ≤ cut n := by
            have hn_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            have h12 : (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
              rw [one_div, ← hn_cast]
              exact inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) (by linarith)
            change s.1.1 ≤ 1 - (2 * ((n + 1 : ℕ) : ℝ))⁻¹
            linarith
          refine le_iSup₂_of_le (f n) ⟨n, rfl⟩ ?_
          rw [hf_eval, ite_eq_left_iff.mpr fun h ↦ (h hs_le).elim]
      have _ : Nonempty {s : Set.Ioi (0 : ℝ) // s < ⟨1, one_pos⟩} :=
        ⟨⟨⟨1 / 2, by norm_num⟩, by change (1 / 2 : ℝ) < 1; norm_num⟩⟩
      simp only [hval, iInf_const]
    rw [hlhs, hrhs] at h1
    exact zero_ne_one h1

/-! ### The CI-value quantale $\nabla_L$ of left-continuous isotone functions -/

/-- The set $\nabla_L$ of left-continuous isotone functions
$(0, +\infty) \to [0, +\infty]^{\mathrm{op}}$, ordered pointwise by $\le^{\mathrm{op}}$. -/
@[ext]
structure NablaL where
  /-- The underlying element of `Nabla`. -/
  toNabla : Nabla
  /-- Left-continuity: `toNabla.eval t = ⨅_{0 < s < t} toNabla.eval s`. -/
  isLeftContinuous : toNabla.IsLeftContinuous

namespace NablaL

/-- Evaluate `f : NablaL` at `t : Set.Ioi (0 : ℝ)` in `[0, +∞]`. -/
def eval (f : NablaL) (t : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  f.toNabla.eval t

/-- Definitional formula for `NablaL.eval`. -/
theorem eval_def (f : NablaL) (t : Set.Ioi (0 : ℝ)) :
    f.eval t = f.toNabla.eval t := rfl

/-- Extensionality for `NablaL` via `eval`. -/
theorem ext_eval {f g : NablaL} (h : ∀ t, f.eval t = g.eval t) : f = g :=
  NablaL.ext (Nabla.ext_eval h)

/-- Every `f : NablaL` is antitone as a function `(0, +∞) → [0, +∞]`. -/
theorem eval_antitone (f : NablaL) : Antitone f.eval := f.toNabla.eval_antitone

/-- Left-continuity equation for `f : NablaL`. -/
theorem eval_eq_iInf_lt (f : NablaL) (t : Set.Ioi (0 : ℝ)) :
    f.eval t = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1 :=
  f.isLeftContinuous t

/-- Left regularization map `Nabla → NablaL`. -/
noncomputable def ofLeftReg (f : Nabla) : NablaL :=
  ⟨f.leftReg, Nabla.isLeftContinuous_leftReg f⟩

/-- Definitional formula for `NablaL.ofLeftReg`. -/
theorem ofLeftReg_def (f : Nabla) :
    ofLeftReg f = ⟨f.leftReg, Nabla.isLeftContinuous_leftReg f⟩ := rfl

/-- Evaluation of `NablaL.ofLeftReg`. -/
@[simp, grind =]
theorem eval_ofLeftReg (f : Nabla) (t : Set.Ioi (0 : ℝ)) :
    (ofLeftReg f).eval t = ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, f.eval s.1 := rfl

/-- `toNabla` of `NablaL.ofLeftReg`. -/
@[simp, grind =]
theorem toNabla_ofLeftReg (f : Nabla) : (ofLeftReg f).toNabla = f.leftReg := rfl

/-- Pointwise opposite order `≤` on `NablaL`, inherited from `Nabla`. -/
instance instLE : LE NablaL := ⟨fun f g ↦ f.toNabla ≤ g.toNabla⟩

/-- Pointwise opposite strict order `<` on `NablaL`, inherited from `Nabla`. -/
instance instLT : LT NablaL := ⟨fun f g ↦ f.toNabla < g.toNabla⟩

/-- Characterization of `≤` on `NablaL` via `toNabla`. -/
theorem le_iff_toNabla {f g : NablaL} : f ≤ g ↔ f.toNabla ≤ g.toNabla := Iff.rfl

/-- Characterization of `≤` on `NablaL` via `eval`. -/
@[simp, grind =]
theorem le_iff_forall_eval {f g : NablaL} :
    f ≤ g ↔ ∀ t : Set.Ioi (0 : ℝ), g.eval t ≤ f.eval t := Iff.rfl

/-- `PartialOrder` on `NablaL`. -/
instance instPartialOrder : PartialOrder NablaL where
  le_refl _ := le_refl (α := Nabla) _
  le_trans _ _ _ h1 h2 := le_trans (α := Nabla) h1 h2
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge (α := Nabla)
  le_antisymm _ _ h1 h2 := NablaL.ext (le_antisymm (α := Nabla) h1 h2)

/-- Binary join (`⊔`) on `NablaL`, computed pointwise as in `Nabla`. -/
noncomputable instance instMax : Max NablaL :=
  ⟨fun f g ↦
    ⟨f.toNabla ⊔ g.toNabla, Nabla.isLeftContinuous_sup f.isLeftContinuous g.isLeftContinuous⟩⟩

/-- Binary meet (`⊓`) on `NablaL`, computed pointwise as in `Nabla`. -/
noncomputable instance instMin : Min NablaL :=
  ⟨fun f g ↦
    ⟨f.toNabla ⊓ g.toNabla, Nabla.isLeftContinuous_inf f.isLeftContinuous g.isLeftContinuous⟩⟩

/-- Arbitrary supremum (`sSup`) on `NablaL`, computed pointwise as in `Nabla`. -/
noncomputable instance instSupSet : SupSet NablaL :=
  ⟨fun F ↦ ⟨sSup (toNabla '' F), Nabla.isLeftContinuous_sSup fun _ ⟨f, _, hf⟩ ↦
    hf ▸ f.isLeftContinuous⟩⟩

/-- Arbitrary infimum (`sInf`) on `NablaL`, computed as the left regularization of the `Nabla`
infimum. -/
noncomputable instance instInfSet : InfSet NablaL :=
  ⟨fun F ↦ ofLeftReg (sInf (toNabla '' F))⟩

/-- Top element `⊤` ($\mathbf{0}$) of `NablaL`. -/
instance instTop : Top NablaL := ⟨⟨⊤, Nabla.isLeftContinuous_top⟩⟩

/-- Bottom element `⊥` ($\boldsymbol{\infty}$) of `NablaL`. -/
instance instBot : Bot NablaL := ⟨⟨⊥, Nabla.isLeftContinuous_bot⟩⟩

/-- `CompleteLattice` structure on `NablaL`. -/
noncomputable instance instCompleteLattice : CompleteLattice NablaL where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  sSup := sSup
  sInf := sInf
  top := ⊤
  bot := ⊥
  le_sup_left _ _ := le_sup_left (α := Nabla)
  le_sup_right _ _ := le_sup_right (α := Nabla)
  sup_le _ _ _ h1 h2 := sup_le (α := Nabla) h1 h2
  inf_le_left _ _ := inf_le_left (α := Nabla)
  inf_le_right _ _ := inf_le_right (α := Nabla)
  le_inf _ _ _ h1 h2 := le_inf (α := Nabla) h1 h2
  isLUB_sSup _ :=
    ⟨fun _ hf ↦ le_sSup (α := Nabla) (Set.mem_image_of_mem toNabla hf),
      fun _ h ↦ sSup_le (α := Nabla) fun _ ⟨_, hf, hEq⟩ ↦ hEq ▸ h hf⟩
  isGLB_sInf F :=
    ⟨fun _ hf ↦
        (Nabla.leftReg_le (sInf (toNabla '' F))).trans
          (sInf_le (α := Nabla) (Set.mem_image_of_mem toNabla hf)),
      fun g h ↦
        (Nabla.le_leftReg_iff g.isLeftContinuous).mpr
          (le_sInf (α := Nabla) fun _ ⟨_, hf, hEq⟩ ↦ hEq ▸ h hf)⟩
  le_top _ := le_top (α := Nabla)
  bot_le _ := bot_le (α := Nabla)

/-- `toNabla` of `⊤` in `NablaL`. -/
@[simp, grind =]
theorem toNabla_top : (⊤ : NablaL).toNabla = ⊤ := rfl

/-- `toNabla` of `⊥` in `NablaL`. -/
@[simp, grind =]
theorem toNabla_bot : (⊥ : NablaL).toNabla = ⊥ := rfl

/-- `toNabla` of `⊔` in `NablaL`. -/
@[simp, grind =]
theorem toNabla_sup (f g : NablaL) : (f ⊔ g).toNabla = f.toNabla ⊔ g.toNabla := rfl

/-- `toNabla` of `⊓` in `NablaL`. -/
@[simp, grind =]
theorem toNabla_inf (f g : NablaL) : (f ⊓ g).toNabla = f.toNabla ⊓ g.toNabla := rfl

/-- `toNabla` of `sSup` in `NablaL`. -/
@[simp, grind =]
theorem toNabla_sSup (F : Set NablaL) : (sSup F).toNabla = sSup (toNabla '' F) := rfl

/-- `toNabla` of `iSup` in `NablaL`. -/
@[simp, grind =]
theorem toNabla_iSup {ι : Sort*} (f : ι → NablaL) : (⨆ i, f i).toNabla = ⨆ i, (f i).toNabla := by
  rw [iSup, toNabla_sSup, ← Set.range_comp, sSup_range]
  rfl

/-- `toNabla` of `sInf` in `NablaL`. -/
@[simp, grind =]
theorem toNabla_sInf (F : Set NablaL) : (sInf F).toNabla = (sInf (toNabla '' F)).leftReg := rfl

/-- Evaluation of `⊤` in `NablaL`. -/
@[simp, grind =]
theorem eval_top (t : Set.Ioi (0 : ℝ)) : (⊤ : NablaL).eval t = 0 := rfl

/-- Evaluation of `⊥` in `NablaL`. -/
@[simp, grind =]
theorem eval_bot (t : Set.Ioi (0 : ℝ)) : (⊥ : NablaL).eval t = ⊤ := rfl

/-- Evaluation of `⊔` in `NablaL`. -/
@[simp, grind =]
theorem eval_sup (f g : NablaL) (t : Set.Ioi (0 : ℝ)) :
    (f ⊔ g).eval t = min (f.eval t) (g.eval t) := rfl

/-- Evaluation of `⊓` in `NablaL`. -/
@[simp, grind =]
theorem eval_inf (f g : NablaL) (t : Set.Ioi (0 : ℝ)) :
    (f ⊓ g).eval t = max (f.eval t) (g.eval t) := rfl

/-- Evaluation of `sSup` in `NablaL` is pointwise infimum in `[0, +∞]`. -/
@[simp, grind =]
theorem eval_sSup (F : Set NablaL) (t : Set.Ioi (0 : ℝ)) :
    (sSup F).eval t = ⨅ f ∈ F, f.eval t := by
  rw [eval_def, toNabla_sSup, Nabla.eval_sSup, iInf_image]
  rfl

/-- Evaluation of `iSup` in `NablaL` is pointwise indexed infimum in `[0, +∞]`. -/
@[simp, grind =]
theorem eval_iSup {ι : Sort*} (f : ι → NablaL) (t : Set.Ioi (0 : ℝ)) :
    (⨆ i, f i).eval t = ⨅ i, (f i).eval t := by
  rw [iSup, eval_sSup, iInf_range]

/-- `NablaL` is nontrivial since `⊥ ≠ ⊤`. -/
instance instNontrivial : Nontrivial NablaL :=
  ⟨⟨⊤, ⊥, fun h ↦ by
    have h1 := congrArg (fun f : NablaL ↦ f.eval ⟨1, one_pos⟩) h
    simp only [eval_top, eval_bot] at h1
    exact ENNReal.zero_ne_top h1⟩⟩

/-- Left-continuous step function in `NablaL` taking value `+∞` on `(0, t]` and `ε` on `(t, +∞)`. -/
noncomputable def stepFunctionL (t ε : Set.Ioi (0 : ℝ)) : NablaL where
  toNabla := Nabla.ofAntitone (fun s ↦ if s ≤ t then ⊤ else ENNReal.ofReal ε.1)
    (Nabla.antitone_ite_downward (fun _ _ hs h2 ↦ hs.trans h2)
      antitone_const antitone_const fun _ ↦ le_top)
  isLeftContinuous := by
    intro s
    refine le_antisymm (Nabla.eval_le_iInf_lt _ s) ?_
    by_cases hst : s ≤ t
    · rw [Nabla.eval_ofAntitone, ite_eq_left_iff.mpr fun h ↦ (h hst).elim]
      let r₀ : Set.Ioi (0 : ℝ) := ⟨s.1 / 2, half_pos s.2⟩
      have hr₀_lt : r₀ < s := half_lt_self s.2
      have hr₀_le : r₀ ≤ t := le_trans hr₀_lt.le hst
      refine (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < s} ↦
        (Nabla.ofAntitone (fun s ↦ if s ≤ t then ⊤ else ENNReal.ofReal ε.1) _).eval u.1)
        ⟨r₀, hr₀_lt⟩).trans ?_
      rw [Nabla.eval_ofAntitone, ite_eq_left_iff.mpr fun h ↦ (h hr₀_le).elim]
    · rw [Nabla.eval_ofAntitone, ite_eq_right_iff.mpr fun h ↦ (hst h).elim]
      have hts1 : t.1 < s.1 := lt_of_not_ge hst
      let r₀ : Set.Ioi (0 : ℝ) := ⟨(t.1 + s.1) / 2, half_pos (add_pos t.2 s.2)⟩
      have hr₀_lt : r₀ < s := by change (t.1 + s.1) / 2 < s.1; linarith
      have hr₀_not : ¬ r₀ ≤ t := by change ¬ (t.1 + s.1) / 2 ≤ t.1; linarith
      refine (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < s} ↦
        (Nabla.ofAntitone (fun s ↦ if s ≤ t then ⊤ else ENNReal.ofReal ε.1) _).eval u.1)
        ⟨r₀, hr₀_lt⟩).trans ?_
      rw [Nabla.eval_ofAntitone, ite_eq_right_iff.mpr fun h ↦ (hr₀_not h).elim]

/-- Definitional formula for `NablaL.stepFunctionL`. -/
theorem stepFunctionL_def (t ε : Set.Ioi (0 : ℝ)) :
    (stepFunctionL t ε).toNabla =
      Nabla.ofAntitone (fun s ↦ if s ≤ t then ⊤ else ENNReal.ofReal ε.1)
        (Nabla.antitone_ite_downward (fun _ _ hs h2 ↦ hs.trans h2)
          antitone_const antitone_const fun _ ↦ le_top) := rfl

/-- Evaluation of `NablaL.stepFunctionL`. -/
@[simp, grind =]
theorem eval_stepFunctionL (t ε s : Set.Ioi (0 : ℝ)) :
    (stepFunctionL t ε).eval s = if s ≤ t then ⊤ else ENNReal.ofReal ε.1 := rfl

/-- For any `t, ε > 0` and `g : NablaL`, `stepFunctionL t ε` is well below `g` in `NablaL` if
`g.eval t < ENNReal.ofReal ε.1`. -/
theorem stepFunctionL_wellBelow_of_lt {t ε : Set.Ioi (0 : ℝ)} {g : NablaL}
    (hlt : g.eval t < ENNReal.ofReal ε.1) :
    Order.WellBelow (stepFunctionL t ε) g := by
  intro F hF
  have hinf : (⨅ f ∈ F, f.eval t) < ENNReal.ofReal ε.1 := by
    have hle : (sSup F).eval t ≤ g.eval t := le_iff_forall_eval.mp hF t
    rw [eval_sSup] at hle
    exact lt_of_le_of_lt hle hlt
  rw [iInf_lt_iff] at hinf
  obtain ⟨f, hft⟩ := hinf
  rw [iInf_lt_iff] at hft
  obtain ⟨hfF, hft⟩ := hft
  refine ⟨f, hfF, le_iff_forall_eval.mpr fun s ↦ ?_⟩
  rw [eval_stepFunctionL]
  split_ifs with hst
  · exact le_top
  · exact (f.eval_antitone (le_of_lt (lt_of_not_ge hst))).trans hft.le

/-- Exact characterization of `Order.WellBelow (stepFunctionL t ε) g` in `NablaL`: it holds if
and only if `g.eval t < ENNReal.ofReal ε.1`. -/
theorem stepFunctionL_wellBelow_iff (t ε : Set.Ioi (0 : ℝ)) (g : NablaL) :
    Order.WellBelow (stepFunctionL t ε) g ↔ g.eval t < ENNReal.ofReal ε.1 := by
  refine ⟨fun hwb ↦ ?_, stepFunctionL_wellBelow_of_lt⟩
  by_contra hge
  have hle : ENNReal.ofReal ε.1 ≤ g.eval t := not_lt.mp hge
  let raw : ℕ → Nabla := fun n ↦
    Nabla.ofAntitone
      (fun s ↦
        if hs : ((n + 1 : ℕ) : ℝ)⁻¹ < s.1 then
          g.eval ⟨s.1 - ((n + 1 : ℕ) : ℝ)⁻¹, sub_pos.mpr hs⟩ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
        else ⊤)
      fun s₁ s₂ hs ↦ by
        dsimp only
        split_ifs with h2 h1 h1
        · refine add_le_add_left (g.eval_antitone ?_) _
          change s₁.1 - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ s₂.1 - ((n + 1 : ℕ) : ℝ)⁻¹
          have hs' : s₁.1 ≤ s₂.1 := hs
          linarith
        · exact le_top
        · exact (h2 (lt_of_lt_of_le h1 hs)).elim
        · exact le_rfl
  have hraw_eval : ∀ n s, (raw n).eval s =
      if hs : ((n + 1 : ℕ) : ℝ)⁻¹ < s.1 then
        g.eval ⟨s.1 - ((n + 1 : ℕ) : ℝ)⁻¹, sub_pos.mpr hs⟩ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
      else ⊤ := fun _ _ ↦ rfl
  let h : ℕ → NablaL := fun n ↦ ofLeftReg (raw n)
  have hsup : g ≤ ⨆ n : ℕ, h n := le_iff_forall_eval.mpr fun s ↦ by
    rw [eval_iSup]
    refine le_of_forall_gt fun c hc ↦ ?_
    rw [g.eval_eq_iInf_lt s, iInf_lt_iff] at hc
    obtain ⟨⟨r, hr⟩, hgr⟩ := hc
    have hgap : 0 < (s.1 - r.1) / 2 := half_pos (sub_pos.mpr hr)
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hgap
    have hdiff_pos : 0 < c - g.eval r := tsub_pos_of_lt hgr
    obtain ⟨n₂, hn₂⟩ := ENNReal.exists_inv_nat_lt hdiff_pos.ne'
    let n : ℕ := max n₁ n₂
    refine lt_of_le_of_lt (iInf_le _ n) ?_
    rw [eval_ofLeftReg]
    have hrs : r.1 < s.1 := hr
    let u : Set.Ioi (0 : ℝ) := ⟨(r.1 + s.1) / 2, half_pos (add_pos r.2 s.2)⟩
    have hu_lt : u < s := by change (r.1 + s.1) / 2 < s.1; linarith
    refine lt_of_le_of_lt (iInf_le (fun v : {v : Set.Ioi (0 : ℝ) // v < s} ↦ (raw n).eval v.1)
      ⟨u, hu_lt⟩) ?_
    have hinv_le₁ : ((n + 1 : ℕ) : ℝ)⁻¹ < (s.1 - r.1) / 2 := by
      have hn1_cast : ((n₁ + 1 : ℕ) : ℝ) = (n₁ : ℝ) + 1 := by push_cast; ring
      have hn1_le : ((n₁ + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1
      have hinv_anti : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((n₁ + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos n₁)) hn1_le
      rw [one_div, ← hn1_cast] at hn₁
      exact lt_of_le_of_lt hinv_anti hn₁
    have hr0 : 0 < r.1 := r.2
    have hu_gt : ((n + 1 : ℕ) : ℝ)⁻¹ < u.1 := by
      change ((n + 1 : ℕ) : ℝ)⁻¹ < (r.1 + s.1) / 2
      linarith
    have hr_le_sub : r ≤ ⟨u.1 - ((n + 1 : ℕ) : ℝ)⁻¹, sub_pos.mpr hu_gt⟩ := by
      change r.1 ≤ (r.1 + s.1) / 2 - ((n + 1 : ℕ) : ℝ)⁻¹
      linarith
    have hinv_lt₂ : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < c - g.eval r := by
      have hn2_le : (n₂ : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast le_trans (le_max_right n₁ n₂) (Nat.le_succ n)
      exact lt_of_le_of_lt (ENNReal.inv_le_inv.mpr hn2_le) hn₂
    dsimp only
    rw [hraw_eval]
    split_ifs
    have hgr_ne_top : g.eval r ≠ ⊤ := ne_top_of_lt hgr
    calc
      g.eval ⟨u.1 - ((n + 1 : ℕ) : ℝ)⁻¹, sub_pos.mpr hu_gt⟩ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
          ≤ g.eval r + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := add_le_add_left (g.eval_antitone hr_le_sub) _
      _ < g.eval r + (c - g.eval r) := ENNReal.add_lt_add_left hgr_ne_top hinv_lt₂
      _ = c := add_tsub_cancel_of_le hgr.le
  obtain ⟨f, ⟨n, rfl⟩, hsf⟩ := hwb (Set.range h) (by rwa [sSup_range])
  have hinv_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  let s₀ : Set.Ioi (0 : ℝ) := ⟨t.1 + ((n + 1 : ℕ) : ℝ)⁻¹, add_pos t.2 hinv_pos⟩
  have hs₀_not : ¬ s₀ ≤ t := by change ¬ t.1 + ((n + 1 : ℕ) : ℝ)⁻¹ ≤ t.1; linarith
  have hbound : (h n).eval s₀ ≤ (stepFunctionL t ε).eval s₀ := le_iff_forall_eval.mp hsf s₀
  rw [eval_stepFunctionL, ite_eq_right_iff.mpr fun h' ↦ (hs₀_not h').elim] at hbound
  have hge_eval : g.eval t + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (h n).eval s₀ := by
    rw [eval_ofLeftReg]
    refine le_iInf fun ⟨u, hu⟩ ↦ ?_
    rw [hraw_eval]
    split_ifs with hu_gt
    · refine add_le_add_left (g.eval_antitone ?_) _
      change u.1 - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ t.1
      have hu1 : u.1 < t.1 + ((n + 1 : ℕ) : ℝ)⁻¹ := hu
      linarith
    · exact le_top
  have hcombined : g.eval t + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal ε.1 :=
    hge_eval.trans hbound
  have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
  have hg_ne_top : g.eval t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hcombined)
  have hlt : ENNReal.ofReal ε.1 < g.eval t + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    lt_of_le_of_lt hle (ENNReal.lt_add_right hg_ne_top hpos.ne')
  exact not_lt_of_ge hcombined hlt

/-- Every left-continuous step function `stepFunctionL t ε` is well below `⊤` in `NablaL`. -/
theorem stepFunctionL_wellBelow_top (t ε : Set.Ioi (0 : ℝ)) :
    Order.WellBelow (stepFunctionL t ε) (⊤ : NablaL) := by
  rw [stepFunctionL_wellBelow_iff, eval_top]
  exact ENNReal.ofReal_pos.mpr ε.2

/-- Every element `g : NablaL` equals the supremum of all elements well below `g` in `NablaL`,
yielding complete distributivity of `NablaL` via Raney's Theorem. -/
theorem eq_sSup_wellBelow_nablaL (g : NablaL) :
    g = sSup {f : NablaL | Order.WellBelow f g} := by
  refine le_antisymm ?_ (sSup_le fun _ hf ↦ Order.WellBelow.le hf)
  refine le_iff_forall_eval.mpr fun t ↦ ?_
  rw [eval_sSup]
  refine le_of_forall_gt fun c hc ↦ ?_
  rw [g.eval_eq_iInf_lt t, iInf_lt_iff] at hc
  obtain ⟨⟨t₀, ht₀⟩, hgt₀⟩ := hc
  obtain ⟨b, hgb, hbc⟩ := exists_between hgt₀
  have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hbc
  have hb_pos : 0 < b := lt_of_le_of_lt zero_le hgb
  let ε : Set.Ioi (0 : ℝ) := ⟨b.toReal, ENNReal.toReal_pos hb_pos.ne' hb_ne_top⟩
  have hε_eq : ENNReal.ofReal ε.1 = b := ENNReal.ofReal_toReal hb_ne_top
  have hwb : Order.WellBelow (stepFunctionL t₀ ε) g :=
    stepFunctionL_wellBelow_of_lt (hε_eq.symm ▸ hgb)
  have hnot : ¬ t ≤ t₀ := not_le.mpr ht₀
  refine lt_of_le_of_lt
    (iInf₂_le (f := fun f (_ : Order.WellBelow f g) ↦ f.eval t) (stepFunctionL t₀ ε) hwb) ?_
  rwa [eval_stepFunctionL, ite_eq_right_iff.mpr fun h' ↦ (hnot h').elim, hε_eq]

/-- `NablaL` is a completely distributive lattice (via Raney's Theorem). -/
noncomputable instance instCompletelyDistribLattice : CompletelyDistribLattice NablaL :=
  Order.completelyDistribLatticeOfEqsSupWellBelow eq_sSup_wellBelow_nablaL

/-- Characterization of elements well below `⊤` ($\mathbf{0}$) in `NablaL`. -/
theorem wellBelow_top_iff (f : NablaL) :
    Order.WellBelow f (⊤ : NablaL) ↔ Order.WellBelow f.toNabla (⊤ : Nabla) := by
  constructor
  · intro hwb
    rw [Nabla.wellBelow_top_iff]
    refine ⟨?_, ?_⟩
    · have hex : ∃ t₀ : Set.Ioi (0 : ℝ), f.eval t₀ = ⊤ := by
        by_contra hno
        push Not at hno
        let raw : ℕ → Nabla := fun n ↦
          Nabla.ofAntitone (fun t ↦ if t.1 < ((n + 1 : ℕ) : ℝ)⁻¹ then f.eval t + 1 else 0)
            (Nabla.antitone_ite_downward (fun _ _ ht h2 ↦ lt_of_le_of_lt ht h2)
              (fun _ _ ht ↦ add_le_add_left (f.eval_antitone ht) 1) antitone_const fun _ ↦ zero_le)
        let g : ℕ → NablaL := fun n ↦ ofLeftReg (raw n)
        have hsup : (⊤ : NablaL) ≤ ⨆ n : ℕ, g n := le_iff_forall_eval.mpr fun t ↦ by
          rw [eval_iSup, eval_top]
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos t.2)
          refine (iInf_le _ n).trans ?_
          rw [eval_ofLeftReg]
          let s₀ : Set.Ioi (0 : ℝ) := ⟨t.1 / 2, half_pos t.2⟩
          refine (iInf_le (fun u : {u : Set.Ioi (0 : ℝ) // u < t} ↦ (raw n).eval u.1)
            ⟨s₀, half_lt_self t.2⟩).trans ?_
          have hnot : ¬ s₀.1 < ((n + 1 : ℕ) : ℝ)⁻¹ := by
            have hn_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            rw [one_div, ← hn_cast] at hn
            exact not_lt.mpr hn.le
          exact le_of_eq (ite_eq_right_iff.mpr fun h' ↦ (hnot h').elim)
        obtain ⟨_, ⟨n, rfl⟩, hfu⟩ := hwb (Set.range g) (by rwa [sSup_range])
        have hinv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
        let t₀ : Set.Ioi (0 : ℝ) := ⟨(((n + 1 : ℕ) : ℝ)⁻¹) / 2, half_pos hinv⟩
        have hle := le_iff_forall_eval.mp hfu t₀
        rw [eval_ofLeftReg] at hle
        have hsimp : ∀ s : {s : Set.Ioi (0 : ℝ) // s < t₀}, (raw n).eval s.1 = f.eval s.1 + 1 :=
          fun s ↦ ite_eq_left_iff.mpr fun h' ↦ (h' (lt_trans s.2 (half_lt_self hinv))).elim
        simp only [hsimp, ← ENNReal.iInf_add, ← f.eval_eq_iInf_lt t₀] at hle
        exact not_lt_of_ge hle (ENNReal.lt_add_right (hno t₀) one_ne_zero)
      obtain ⟨t₀, ht₀⟩ := hex
      exact ⟨t₀, fun t ht ↦ top_unique (ht₀ ▸ f.eval_antitone ht.le)⟩
    · by_contra hle0
      have hinf0 : (⨅ t : Set.Ioi (0 : ℝ), f.eval t) = 0 := le_antisymm (not_lt.mp hle0) bot_le
      let h : ℕ → NablaL := fun n ↦
        ⟨Nabla.const (((n + 1 : ℕ) : ℝ≥0∞)⁻¹), Nabla.isLeftContinuous_const _⟩
      have hsup : (⊤ : NablaL) ≤ ⨆ n : ℕ, h n := le_iff_forall_eval.mpr fun t ↦ by
        rw [eval_iSup, eval_top]
        simpa only [h, eval_def, Nabla.eval_const] using Nabla.iInf_nat_succ_inv_eq_zero.le
      obtain ⟨_, ⟨n, rfl⟩, hfu⟩ := hwb (Set.range h) (by rwa [sSup_range])
      have hlt : (⨅ t : Set.Ioi (0 : ℝ), f.eval t) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        hinf0.symm ▸ ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
      obtain ⟨tₙ, htₙ⟩ := iInf_lt_iff.mp hlt
      exact not_lt_of_ge (le_iff_forall_eval.mp hfu tₙ) htₙ
  · intro hwb F hF
    have hF' : (⊤ : Nabla) ≤ sSup (toNabla '' F) := by
      simpa only [le_iff_toNabla, toNabla_top, toNabla_sSup] using hF
    obtain ⟨_, ⟨gL, hgL, rfl⟩, hfg⟩ := hwb (toNabla '' F) hF'
    exact ⟨gL, hgL, le_iff_toNabla.mpr hfg⟩

/-- `NablaL` is a value distributive lattice. -/
instance instIsValueDistribLattice : Order.IsValueDistribLattice NablaL where
  bot_wellBelow_top := Order.bot_wellBelow_top_iff.mpr inferInstance
  sup_wellBelow_top {f g} hf hg := by
    rw [wellBelow_top_iff] at hf hg ⊢
    exact Order.IsValueDistribLattice.sup_wellBelow_top hf hg

/-- Infimal convolution multiplication (`*`, denoted $\oplus$ in the paper) on `NablaL`. -/
noncomputable instance instMul : Mul NablaL :=
  ⟨fun f g ↦
    ⟨f.toNabla * g.toNabla, Nabla.isLeftContinuous_mul f.isLeftContinuous g.isLeftContinuous⟩⟩

/-- Multiplicative unit (`1`, equal to `⊤` = $\mathbf{0}$) on `NablaL`. -/
instance instOne : One NablaL := ⟨⊤⟩

/-- `toNabla` of multiplication on `NablaL`. -/
@[simp, grind =]
theorem toNabla_mul (f g : NablaL) : (f * g).toNabla = f.toNabla * g.toNabla := rfl

/-- `toNabla` of `1` on `NablaL`. -/
@[simp, grind =]
theorem toNabla_one : (1 : NablaL).toNabla = ⊤ := rfl

/-- Evaluation of `f * g` in `NablaL`. -/
@[simp, grind =]
theorem eval_mul (f g : NablaL) (t : Set.Ioi (0 : ℝ)) :
    (f * g).eval t = Nabla.convEq f.toNabla g.toNabla t :=
  Nabla.eval_mul f.toNabla g.toNabla t

/-- Evaluation of `1` in `NablaL` is `0`. -/
@[simp, grind =]
theorem eval_one (t : Set.Ioi (0 : ℝ)) : (1 : NablaL).eval t = 0 := rfl

/-- `CommMonoid` structure on `NablaL` under infimal convolution $\oplus$ with unit $\mathbf{0}$. -/
noncomputable instance instCommMonoid : CommMonoid NablaL where
  mul_assoc f g h := NablaL.ext (mul_assoc f.toNabla g.toNabla h.toNabla)
  mul_comm f g := NablaL.ext (mul_comm f.toNabla g.toNabla)
  mul_one f := NablaL.ext ((Nabla.mul_top_eq_self_iff f.toNabla).mpr f.isLeftContinuous)
  one_mul f := NablaL.ext (by
    rw [toNabla_mul, toNabla_one, Nabla.top_mul]
    exact (Nabla.isLeftContinuous_iff_leftReg_eq f.toNabla).mp f.isLeftContinuous)

/-- `NablaL` is a quantale under infimal convolution $\oplus$. -/
instance instIsQuantale : IsQuantale NablaL where
  mul_sSup_distrib f S := NablaL.ext <| by
    rw [toNabla_mul, toNabla_sSup, mul_sSup_distrib, iSup_image]
    simp only [toNabla_iSup, toNabla_mul]
  sSup_mul_distrib S f := NablaL.ext <| by
    rw [toNabla_mul, toNabla_sSup, sSup_mul_distrib, iSup_image]
    simp only [toNabla_iSup, toNabla_mul]

/-- `NablaL` is an integral quantale (`1 = ⊤`). -/
instance instIsIntegralQuantale : Quantale.IsIntegralQuantale NablaL where
  one_eq_top := rfl

/-- `NablaL` is a commutative integral value quantale (CI-value quantale). -/
instance instIsValueQuantale : Quantale.IsValueQuantale NablaL where

end NablaL

end Papers.arxiv_2604_27588
