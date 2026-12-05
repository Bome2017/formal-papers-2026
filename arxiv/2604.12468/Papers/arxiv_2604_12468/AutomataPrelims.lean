module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadrita Paul, Anwesh Ray,
   "Multivariable automatic arrays and transcendence", arXiv:2604.12468 (v4),
   https://arxiv.org/abs/2604.12468v4. Original paper copyright (c) 2026 Aadrita Paul, Anwesh Ray
   (retained under license), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   disclaimer of warranties; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensor is implied. See
   Papers/arxiv_2604_12468/README.md. -/

public import PaperLib.Computability.Automata.MyhillNerode
public import PaperLib.Computability.Automata.Substitution
public import PaperLib.Computability.AutomaticSequence.MultiArray
public import PaperLib.Computability.AutomaticSequence.Stammering
public import TauCeti.Computability.AutomaticSequence.Kernel

import PaperLib.Computability.AutomaticSequence.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Data.Nat.Digits

/-!
# Words, Morphisms, Finite Automata, Stammering Sequences, and Multidimensional Automatic Arrays

This module formalizes the automata-theoretic preliminaries of Aadrita Paul and Anwesh Ray,
*Multivariable automatic arrays and transcendence*, `arXiv:2604.12468v4` (Section 2):

1. **Words and morphisms**: finite words `List α`, infinite words `ℕ → α`, infinite periodic words
   `listOmega` ($x^\omega = x x x \cdots$), word morphisms `IsWordMorphism`, $k$-uniform word
   morphisms `IsUniformWordMorphism` (including the equivalence between $1$-uniform morphisms and
   letter-to-letter codings `List.map`, and `uniformMorphismEquiv` bridging
   `TauCeti.UniformMorphism`), the infinite-word action `uniformMorphismMapOmega`
   ($\varphi^\omega$), and the prolongable fixed-point expansion
   $w = a x \varphi(x) \varphi^2(x) \cdots$.
2. **Languages, DFAOs, $k$-kernels, and Cobham's morphic theorem**: regular languages, the
   Myhill–Nerode equivalence-class characterization `isRegular_iff_finite_nerodeClasses`, DFA
   indicator automata `dfaToIndicatorDFAO` and finite-state functions `IsFiniteStateFun`, nonempty
   base-$k$ digit expansions `digitsNonempty` (under which $(0)_k = [0]$) and their equivalence with
   `TauCeti.IsAutomatic`, the inclusive $k$-kernel `closedKernel` ($0 \le j \le k^i$) and its
   finiteness equivalence with `TauCeti.kernel` ($0 \le j < k^i$), the $\{0, 1\}$ Myhill–Nerode
   bridge via `digitValueLang` and `nerodeQuotientEquivKernel`, and Cobham's morphic theorem in
   both `TauCeti.UniformMorphism` and `IsUniformWordMorphism` forms.
3. **Stammering sequences**: fractional word powers `List.rpow`, the $1$-indexed formulation of
   Condition $(*)_w$ (`isStammeringAt_iff_one_le`, `isStammering_iff_exists_one_le`), stammering at
   every $w > 1$ for eventually periodic sequences (`isStammeringAt_of_isEventuallyPeriodicSeq`),
   and automatic stammering (`TauCeti.IsAutomatic.isStammering`,
   `exists_one_le_stammering_of_isAutomatic`).
4. **$r$-dimensional automatic arrays**: coordinatewise radix evaluation `Nat.ofMultiDigits`,
   nonempty leading-zero-padded most-significant-digit-first encodings `multiDigitsNonemptyRev` and
   their equivalence with `AutomaticSequence.IsMultiAutomatic`, parallel product DFAO evaluation,
   and coordinate synthesis of $[k_1, \dots, k_r]$-automatic arrays from one-dimensional
   $k_i$-automatic sequences (`AutomaticSequence.IsMultiAutomatic.of_coord_isAutomatic`,
   `isMultiAutomatic_fin_of_coord_isAutomatic`, and integer boundedness `exists_abs_le_of_int`).

## Main declarations

- `listOmega`, `listOmega_add_length`, `isPeriodicSeq_listOmega`,
  `isWordPrefix_rpow_listOmega`, `isWordPrefix_replicate_listOmega`.
- `IsWordMorphism`, `IsUniformWordMorphism`, `isUniformWordMorphism_one_iff`,
  `uniformMorphismEquiv`.
- `uniformMorphismMapOmega`, `isWordPrefix_mapOmega`,
  `isProlongable_iff_exists_wordBlock_eq_cons`, `mapOmega_fixedPoint`,
  `iterWord_eq_cons_flatten`, `isWordPrefix_cons_flatten`.
- `isRegular_iff_finite_nerodeClasses`, `dfaToIndicatorDFAO`, `IsFiniteStateFun`,
  `isRegular_iff_isFiniteStateFun_indicator`.
- `digitsNonempty`, `ofDigits_digitsNonempty`, `isAutomatic_iff_exists_dfao_digitsNonempty`,
  `isAutomatic_iff_exists_dfao_digitsNonempty_reverse`.
- `closedKernel`, `finite_closedKernel_iff`, `isAutomatic_iff_finite_closedKernel`,
  `digitValueLang`, `nerodeQuotientEquivKernel`,
  `isAutomatic_fin_two_iff_isRegular_digitValueLang`.
- `isAutomatic_iff_exists_prolongable_fixedPoint_comp`,
  `isAutomatic_iff_exists_isUniformWordMorphism`.
- `isStammeringAt_iff_one_le`, `isStammering_iff_exists_one_le`,
  `isStammeringAt_of_isEventuallyPeriodicSeq`, `exists_one_le_stammering_of_isAutomatic`.
- `multiDigitsNonemptyRev`, `map_coord_multiDigitsNonemptyRev`,
  `isMultiAutomatic_iff_exists_dfao_multiDigitsNonemptyRev`,
  `output_eval_pi_mapOutput_multiDigitsNonemptyRev`,
  `isMultiAutomatic_fin_of_coord_isAutomatic`, `exists_abs_le_of_int`.

## Source correspondence

Formalizes Section 2 (`v4.tex`, lines 272–521) of
`arXiv:2604.12468v4`:

- `\label{s 2.1}` (Section 2.1, lines 274–288): `listOmega`, `listOmega_add_length`,
  `isPeriodicSeq_listOmega`, `isWordPrefix_replicate_listOmega`, `IsWordMorphism`,
  `IsUniformWordMorphism`, `isUniformWordMorphism_one_iff`, `uniformMorphismEquiv`,
  `uniformMorphismMapOmega`, `isWordPrefix_mapOmega`,
  `isProlongable_iff_exists_wordBlock_eq_cons`, `mapOmega_fixedPoint`,
  `iterWord_eq_cons_flatten`, `isWordPrefix_cons_flatten`.
- `\label{DFA defn}` & `\label{regular language}` (Section 2.2, lines 289–307): `DFA`,
  `DFA.evalFrom`, `DFA.eval`, `DFA.accepts`, `Language.IsRegular`.
- `\label{myhill nerode}` (Theorem 2.3 & lines 307–335): `Language.NerodeCongruence`,
  `Language.nerodeCongruence_iff_forall`, `Language.NerodeQuotient`,
  `Language.isRegular_iff_finite_nerodeQuotient`, `isRegular_iff_finite_nerodeClasses`,
  `dfaToIndicatorDFAO`, `TauCeti.DFAO`, `TauCeti.DFAO.compute`, `IsFiniteStateFun`,
  `isRegular_iff_isFiniteStateFun_indicator`.
- `\label{bracket k notation}` & $k$-automatic sequences / $k$-kernel (lines 338–358):
  `digitsNonempty`, `ofDigits_digitsNonempty`, `TauCeti.IsAutomatic`,
  `isAutomatic_iff_exists_dfao_digitsNonempty`, `TauCeti.kernel`,
  `TauCeti.isAutomatic_iff_finite_kernel`, `closedKernel`, `finite_closedKernel_iff`,
  `isAutomatic_iff_finite_closedKernel`, `digitValueLang`, `nerodeQuotientEquivKernel`,
  `isAutomatic_fin_two_iff_isRegular_digitValueLang`.
- `\label{Cobham theorem on morphisms}` (Theorem 2.7, lines 360–369):
  `TauCeti.isAutomatic_iff_exists_uniformMorphism`,
  `isAutomatic_iff_exists_prolongable_fixedPoint_comp`,
  `isAutomatic_iff_exists_isUniformWordMorphism`.
- `\label{stammering defn}` & `\label{automatic implies stammering}` (Section 2.3, lines 371–413):
  `List.rpow`, `List.rpow_of_pos`, `List.rpow_natCast`, `AutomaticSequence.IsWordPrefix`,
  `AutomaticSequence.IsStammeringAt`, `AutomaticSequence.IsStammering`,
  `isStammeringAt_iff_one_le`, `isStammering_iff_exists_one_le`,
  `AutomaticSequence.isStammeringAt_of_eventually_periodic`,
  `isStammeringAt_of_isEventuallyPeriodicSeq`,
  `TauCeti.UniformMorphism.IsProlongable.isStammeringAt_fixedPoint`,
  `TauCeti.IsAutomatic.isStammering`, `exists_one_le_stammering_of_isAutomatic`.
- `\label{multi [w]}` & `\label{r-dim automatic}` (Section 2.4, lines 417–521):
  `Nat.ofMultiDigits`, `Nat.multiDigits`, `Nat.multiDigitsRev`, `Nat.multiDigitsNonempty`,
  `multiDigitsNonemptyRev`, `map_coord_multiDigitsNonemptyRev`, `TauCeti.DFAO.pi`,
  `AutomaticSequence.IsMultiAutomatic`,
  `AutomaticSequence.isMultiAutomatic_iff_exists_dfao_multiDigitsRev`,
  `AutomaticSequence.isMultiAutomatic_iff_exists_dfao_multiDigitsNonempty`,
  `isMultiAutomatic_iff_exists_dfao_multiDigitsNonemptyRev`,
  `output_eval_pi_mapOutput_multiDigitsNonemptyRev`,
  `AutomaticSequence.IsMultiAutomatic.of_coord_isAutomatic`,
  `isMultiAutomatic_fin_of_coord_isAutomatic`, `exists_abs_le_of_int`.

## Formalization Notes

None. (In the $k$-kernel definition on line 352, writing $0 \le j \le k^i$ rather than
$0 \le j < k^i$ adjoins at most the unit forward shifts $n \mapsto a_{k^i(n+1)}$ of $j = 0$ kernel
elements, so finiteness is unchanged; likewise, setting $(0)_k = [0]$ and reading padded
multidimensional digit expansions most- or least-significant-digit-first yield equivalent notions of
automaticity, as formalized below.)
-/

public section

universe u v

namespace Papers.arxiv_2604_12468

open AutomaticSequence Function TauCeti

/-! ### Infinite periodic words $x^\omega$ -/

section OmegaWord

variable {α : Type u} {β : Type v}

/-- The infinite periodic word $x^\omega = x x x \cdots$ (`ℕ → α`) generated by repeating a
nonempty finite word `x : List α` (`hx : x ≠ []`), indexing modulo `x.length`. -/
def listOmega (x : List α) (hx : x ≠ []) (n : ℕ) : α :=
  x[n % x.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hx))

/-- Definitional unfolding of `listOmega`. -/
theorem listOmega_def (x : List α) (hx : x ≠ []) (n : ℕ) :
    listOmega x hx n = x[n % x.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hx)) :=
  (rfl)

/-- At index `0`, `listOmega x hx 0` is the initial letter `x[0]`. -/
@[simp, grind =]
theorem listOmega_zero {x : List α} (hx : x ≠ []) :
    listOmega x hx 0 = x[0]'(List.length_pos_iff.mpr hx) := by
  simp [listOmega_def]

/-- On the initial block `n < x.length`, `listOmega x hx n` agrees with `x[n]`. -/
theorem listOmega_of_lt {x : List α} (hx : x ≠ []) {n : ℕ} (hn : n < x.length) :
    listOmega x hx n = x[n]'hn := by
  simp only [listOmega_def]
  congr 1
  exact Nat.mod_eq_of_lt hn

/-- Periodicity of `listOmega x hx` with period `x.length`. -/
@[simp, grind =]
theorem listOmega_add_length {x : List α} (hx : x ≠ []) (n : ℕ) :
    listOmega x hx (n + x.length) = listOmega x hx n := by
  simp only [listOmega_def]
  congr 1
  exact Nat.add_mod_right n x.length

/-- Repeating a single-letter word `[a]` produces the constant infinite word `fun _ ↦ a`. -/
@[simp, grind =]
theorem listOmega_singleton (a : α) (n : ℕ) :
    listOmega [a] (List.cons_ne_nil a []) n = a := by
  simp [listOmega_def]

/-- Every infinite periodic word `listOmega x hx` (`hx : x ≠ []`) is a periodic sequence. -/
theorem isPeriodicSeq_listOmega {x : List α} (hx : x ≠ []) :
    Function.IsPeriodicSeq (listOmega x hx) :=
  Function.isPeriodicSeq_iff_forall.mpr
    ⟨x.length, List.length_pos_iff.mpr hx, listOmega_add_length hx⟩

/-- Post-composing `listOmega x hx` with `f : α → β` equals `listOmega (x.map f)`. -/
theorem map_comp_listOmega (f : α → β) {x : List α} (hx : x ≠ []) :
    f ∘ listOmega x hx = listOmega (x.map f) (by simpa using hx) := by
  funext n
  simp [listOmega_def]

end OmegaWord

section OmegaWordPrefixes

variable {α : Type u}

/-- Every fractional power `x.rpow r` of a nonempty word `x` is a prefix of `listOmega x hx`. -/
theorem isWordPrefix_rpow_listOmega {x : List α} (hx : x ≠ []) (r : ℝ) :
    IsWordPrefix (x.rpow r) (listOmega x hx) := by
  rw [isWordPrefix_iff]
  intro i hi
  rw [listOmega_def, List.getElem_rpow hx i hi]

/-- Every finite $m$-fold concatenation `(List.replicate m x).flatten` of a nonempty word `x` is a
prefix of the infinite periodic word `listOmega x hx`. -/
theorem isWordPrefix_replicate_listOmega {x : List α} (hx : x ≠ []) (m : ℕ) :
    IsWordPrefix (List.replicate m x).flatten (listOmega x hx) := by
  rw [← List.rpow_natCast]
  exact isWordPrefix_rpow_listOmega hx m

/-- A nonempty finite word `x` is a prefix of `listOmega x hx`. -/
theorem isWordPrefix_self_listOmega {x : List α} (hx : x ≠ []) :
    IsWordPrefix x (listOmega x hx) := by
  simpa using isWordPrefix_rpow_listOmega hx 1

end OmegaWordPrefixes

/-! ### Word morphisms, $k$-uniform morphisms, codings, and infinite-word extensions -/

section WordMorphisms

variable {α : Type u} {β : Type v}

/-- A map `φ : List α → List β` is a **word morphism** if it preserves word concatenation:
`φ (x ++ y) = φ x ++ φ y` for all `x, y : List α`. -/
def IsWordMorphism (φ : List α → List β) : Prop :=
  ∀ x y : List α, φ (x ++ y) = φ x ++ φ y

/-- Definitional unfolding of `IsWordMorphism`. -/
theorem isWordMorphism_def (φ : List α → List β) :
    IsWordMorphism φ = ∀ x y : List α, φ (x ++ y) = φ x ++ φ y :=
  (rfl)

/-- Concatenation characterization of `IsWordMorphism`. -/
@[simp, grind =]
theorem isWordMorphism_iff {φ : List α → List β} :
    IsWordMorphism φ ↔ ∀ x y : List α, φ (x ++ y) = φ x ++ φ y :=
  Iff.rfl

/-- Every word morphism sends the empty word `[]` to `[]` by length cancellation on `[] ++ []`. -/
theorem IsWordMorphism.map_nil {φ : List α → List β} (hφ : IsWordMorphism φ) :
    φ [] = [] := by
  have hlen := congrArg List.length (hφ [] [])
  rw [List.append_nil, List.length_append] at hlen
  exact List.length_eq_zero_iff.mp (by omega)

/-- Evaluating a word morphism `φ` on `a :: w` prepends `φ [a]` to `φ w`. -/
theorem IsWordMorphism.map_cons {φ : List α → List β} (hφ : IsWordMorphism φ) (a : α)
    (w : List α) :
    φ (a :: w) = φ [a] ++ φ w := by
  rw [← List.singleton_append, hφ [a] w]

/-- A word morphism commutes with list flattening via `List.map`. -/
theorem IsWordMorphism.map_flatten {φ : List α → List β} (hφ : IsWordMorphism φ)
    (L : List (List α)) :
    φ L.flatten = (L.map φ).flatten := by
  induction L with
  | nil => simp [hφ.map_nil]
  | cons u L ih => rw [List.flatten_cons, hφ u L.flatten, ih, List.map_cons, List.flatten_cons]

/-- A map `φ : List α → List β` is a word morphism if and only if it expands every word `w` via
`w.flatMap (fun a ↦ φ [a])`. -/
theorem isWordMorphism_iff_flatMap {φ : List α → List β} :
    IsWordMorphism φ ↔ ∀ w : List α, φ w = w.flatMap (fun a ↦ φ [a]) := by
  constructor
  · intro hφ w
    induction w with
    | nil => simp [hφ.map_nil]
    | cons a w ih => rw [hφ.map_cons, ih, List.flatMap_cons]
  · intro h x y
    rw [h (x ++ y), h x, h y, List.flatMap_append]

/-- Every letter-to-letter coding `List.map π` is a word morphism. -/
theorem isWordMorphism_map (π : α → β) : IsWordMorphism (List.map π) :=
  fun _ _ ↦ List.map_append

/-- A map `φ : List α → List β` is a **$k$-uniform word morphism** if it is a word morphism and
`(φ [a]).length = k` for every letter `a : α`. -/
def IsUniformWordMorphism (k : ℕ) (φ : List α → List β) : Prop :=
  IsWordMorphism φ ∧ ∀ a : α, (φ [a]).length = k

/-- Definitional unfolding of `IsUniformWordMorphism`. -/
theorem isUniformWordMorphism_def (k : ℕ) (φ : List α → List β) :
    IsUniformWordMorphism k φ = (IsWordMorphism φ ∧ ∀ a : α, (φ [a]).length = k) :=
  (rfl)

/-- Unfolding `IsUniformWordMorphism` as a conjunction. -/
@[simp, grind =]
theorem isUniformWordMorphism_iff {k : ℕ} {φ : List α → List β} :
    IsUniformWordMorphism k φ ↔ IsWordMorphism φ ∧ ∀ a : α, (φ [a]).length = k :=
  Iff.rfl

/-- Every $k$-uniform word morphism multiplies word lengths by `k`. -/
theorem IsUniformWordMorphism.length_apply {k : ℕ} {φ : List α → List β}
    (hφ : IsUniformWordMorphism k φ) (w : List α) :
    (φ w).length = k * w.length := by
  induction w with
  | nil => simp [hφ.1.map_nil]
  | cons a w ih =>
    rw [hφ.1.map_cons, List.length_append, hφ.2 a, ih, List.length_cons]
    ring

/-- **Characterization of codings**: a map `φ : List α → List β` is a $1$-uniform word morphism if
and only if it arises as `List.map π` from a letter-to-letter function `π : α → β`. -/
theorem isUniformWordMorphism_one_iff {φ : List α → List β} :
    IsUniformWordMorphism 1 φ ↔ ∃ π : α → β, φ = List.map π := by
  constructor
  · rintro ⟨hφ, hlen⟩
    let π : α → β := fun a ↦ (φ [a])[0]'(by rw [hlen a]; exact Nat.zero_lt_one)
    have hsingle (a : α) : φ [a] = [π a] := by
      refine List.ext_getElem (by simp [hlen a]) fun i hi₁ hi₂ ↦ ?_
      obtain rfl : i = 0 := by simpa using hi₂
      rfl
    refine ⟨π, funext fun w ↦ ?_⟩
    induction w with
    | nil => exact hφ.map_nil
    | cons a w ih =>
      rw [hφ.map_cons, hsingle a, ih]
      rfl
  · rintro ⟨π, rfl⟩
    exact ⟨fun _ _ ↦ List.map_append, fun a ↦ by simp⟩

/-- Word expansion under `φ : UniformMorphism k α` is a word morphism on `List α`. -/
theorem isWordMorphism_expandWord {k : ℕ} (φ : UniformMorphism k α) :
    IsWordMorphism φ.expandWord :=
  φ.expandWord_append

/-- Word expansion under `φ : UniformMorphism k α` is a $k$-uniform word morphism on `List α`. -/
theorem isUniformWordMorphism_expandWord {k : ℕ} (φ : UniformMorphism k α) :
    IsUniformWordMorphism k φ.expandWord :=
  ⟨φ.expandWord_append, fun a ↦ by rw [φ.expandWord_singleton, φ.length_wordBlock]⟩

/-- Canonical equivalence between `TauCeti.UniformMorphism k α` and $k$-uniform word endomorphisms
`{φ : List α → List α // IsUniformWordMorphism k φ}`. -/
def uniformMorphismEquiv (k : ℕ) (α : Type u) :
    UniformMorphism k α ≃ {φ : List α → List α // IsUniformWordMorphism k φ} where
  toFun φ := ⟨φ.expandWord, isUniformWordMorphism_expandWord φ⟩
  invFun ψ := ⟨fun a d ↦ (ψ.1 [a])[d.1]'(by rw [ψ.2.2 a]; exact d.2)⟩
  left_inv φ := by
    ext a d
    simp
  right_inv := by
    rintro ⟨ψ, hψm, hψl⟩
    apply Subtype.ext
    funext w
    dsimp only
    let φ : UniformMorphism k α := ⟨fun a d ↦ (ψ [a])[d.1]'(by rw [hψl a]; exact d.2)⟩
    have hwb (a : α) : φ.wordBlock a = ψ [a] :=
      List.ext_getElem (by simp [hψl a]) fun i hi₁ hi₂ ↦ by simp [φ]
    change φ.expandWord w = ψ w
    rw [φ.expandWord_def, isWordMorphism_iff_flatMap.mp hψm w]
    congr 1
    exact funext hwb

/-- Applying `uniformMorphismEquiv k α` to `φ` yields `φ.expandWord`. -/
@[simp, grind =]
theorem coe_uniformMorphismEquiv {k : ℕ} (φ : UniformMorphism k α) :
    ((uniformMorphismEquiv k α φ : {ψ : List α → List α // IsUniformWordMorphism k ψ}) :
      List α → List α) = φ.expandWord :=
  (rfl)

/-- Applying `(uniformMorphismEquiv k α).symm` extracts the `d`-th symbol of `ψ [a]`. -/
@[simp, grind =]
theorem uniformMorphismEquiv_symm_block {k : ℕ}
    (ψ : {φ : List α → List α // IsUniformWordMorphism k φ}) (a : α) (d : Fin k) :
    ((uniformMorphismEquiv k α).symm ψ).block a d =
      (ψ.1 [a])[d.1]'(by rw [ψ.2.2 a]; exact d.2) :=
  (rfl)

end WordMorphisms

section InfiniteWordAction

variable {k : ℕ} [NeZero k] {α : Type u}

/-- Infinite-word extension $\varphi^\omega : (\mathbb{N} \to \alpha) \to (\mathbb{N} \to \alpha)$
of a $k$-uniform morphism `φ` (`k ≠ 0`), concatenating the length-`k` blocks
$\varphi(w_0)\varphi(w_1)\varphi(w_2)\cdots$. -/
def uniformMorphismMapOmega (φ : UniformMorphism k α) (w : ℕ → α) (n : ℕ) : α :=
  φ.block (w (n / k)) ⟨n % k, Nat.mod_lt n (NeZero.pos k)⟩

/-- Definitional unfolding of `uniformMorphismMapOmega`. -/
theorem uniformMorphismMapOmega_def (φ : UniformMorphism k α) (w : ℕ → α) (n : ℕ) :
    uniformMorphismMapOmega φ w n = φ.block (w (n / k)) ⟨n % k, Nat.mod_lt n (NeZero.pos k)⟩ :=
  (rfl)

/-- Block-indexing identity for `uniformMorphismMapOmega`: the `(k * n + d)`-th letter of
`uniformMorphismMapOmega φ w` is the `d`-th symbol of the block `φ(w n)`. -/
@[simp, grind =]
theorem uniformMorphismMapOmega_mul_add (φ : UniformMorphism k α) (w : ℕ → α) (n : ℕ)
    (d : Fin k) :
    uniformMorphismMapOmega φ w (k * n + d) = φ.block (w n) d := by
  simp only [uniformMorphismMapOmega_def]
  have hdiv : (k * n + (d : ℕ)) / k = n := by
    rw [add_comm, Nat.add_mul_div_left _ _ (NeZero.pos k), Nat.div_eq_of_lt d.isLt, zero_add]
  have hmod : (k * n + (d : ℕ)) % k = d := by
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
  congr 1
  · rw [hdiv]
  · ext
    exact hmod

/-- At index `0`, `uniformMorphismMapOmega φ w 0` equals `φ.block (w 0) 0`. -/
@[simp, grind =]
theorem uniformMorphismMapOmega_zero (φ : UniformMorphism k α) (w : ℕ → α) :
    uniformMorphismMapOmega φ w 0 = φ.block (w 0) 0 := by
  simpa using uniformMorphismMapOmega_mul_add φ w 0 0

/-- Prolongability characterization via word blocks: `φ` is prolongable at `a` if and only if
`φ.wordBlock a = a :: x` for some word `x : List α` of length `k - 1`. -/
theorem isProlongable_iff_exists_wordBlock_eq_cons (φ : UniformMorphism k α) (a : α) :
    φ.IsProlongable a ↔ ∃ x : List α, x.length = k - 1 ∧ φ.wordBlock a = a :: x := by
  constructor
  · intro hφ
    have hpos : 0 < (φ.wordBlock a).length := by
      rw [φ.length_wordBlock]
      exact NeZero.pos k
    have hne : φ.wordBlock a ≠ [] := List.length_pos_iff.mp hpos
    refine ⟨(φ.wordBlock a).tail, by simp, ?_⟩
    have hhead : (φ.wordBlock a).head hne = a := by
      rw [List.head_eq_getElem_zero hne, φ.getElem_wordBlock]
      exact hφ.block_zero
    simpa [hhead] using (List.cons_head_tail hne).symm
  · rintro ⟨x, -, hx⟩
    rw [φ.isProlongable_iff]
    have hpos : 0 < (φ.wordBlock a).length := by
      rw [φ.length_wordBlock]
      exact NeZero.pos k
    have h0 : (φ.wordBlock a)[0]'hpos = a := by simp [hx]
    simpa using h0

/-- For a prolongable morphism `φ` at `a₀`, `φ.wordBlock a₀` decomposes as
`a₀ :: (φ.wordBlock a₀).tail`. -/
theorem wordBlock_eq_cons_tail {φ : UniformMorphism k α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) :
    φ.wordBlock a₀ = a₀ :: (φ.wordBlock a₀).tail := by
  obtain ⟨x, -, hx⟩ := (isProlongable_iff_exists_wordBlock_eq_cons φ a₀).mp hφ
  rw [hx, List.tail_cons]

/-- For `2 ≤ k` and `φ` prolongable at `a₀`, the morphic sequence `φ.fixedPoint a₀` is fixed by the
infinite-word extension `uniformMorphismMapOmega φ`. -/
theorem mapOmega_fixedPoint {φ : UniformMorphism k α} {a₀ : α}
    (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) :
    uniformMorphismMapOmega φ (φ.fixedPoint a₀) = φ.fixedPoint a₀ := by
  funext n
  exact (hφ.fixedPoint_div_mod hk n).symm

/-- Unique infinite-word fixed-point characterization: for `2 ≤ k` and `φ` prolongable at `a₀`, an
infinite word `w : ℕ → α` satisfies `uniformMorphismMapOmega φ w = w` and `w 0 = a₀` if and only if
`w = φ.fixedPoint a₀`. -/
theorem mapOmega_eq_self_iff {φ : UniformMorphism k α} {a₀ : α} {w : ℕ → α}
    (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) :
    uniformMorphismMapOmega φ w = w ∧ w 0 = a₀ ↔ w = φ.fixedPoint a₀ := by
  rw [hφ.eq_fixedPoint_iff hk]
  constructor
  · rintro ⟨hfix, hw0⟩
    refine ⟨hw0, fun n d ↦ ?_⟩
    calc
      w (k * n + d) = uniformMorphismMapOmega φ w (k * n + d) :=
        (congrFun hfix (k * n + d)).symm
      _ = φ.block (w n) d := uniformMorphismMapOmega_mul_add φ w n d
  · rintro ⟨hw0, hstep⟩
    refine ⟨funext fun m ↦ ?_, hw0⟩
    rw [uniformMorphismMapOmega_def]
    conv_rhs => rw [← Nat.div_add_mod m k]
    exact (hstep (m / k) ⟨m % k, Nat.mod_lt m (NeZero.pos k)⟩).symm

/-- **Iterated tail-concatenation formula**: when `φ` is prolongable at `a₀` with
`φ.wordBlock a₀ = a₀ :: x` (`x = (φ.wordBlock a₀).tail`), the $m$-th iterate `φ.iterWord a₀ m`
equals $a_0 x \varphi(x) \varphi^2(x) \cdots \varphi^{m-1}(x)$. -/
theorem iterWord_eq_cons_flatten {φ : UniformMorphism k α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m : ℕ) :
    φ.iterWord a₀ m =
      a₀ :: ((List.range m).map (fun j ↦ φ.expandWord^[j] (φ.wordBlock a₀).tail)).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    let x : List α := (φ.wordBlock a₀).tail
    have hrange :
        ((List.range (m + 1)).map (fun j ↦ φ.expandWord^[j] x)).flatten =
          x ++ ((List.range m).map (fun j ↦ φ.expandWord (φ.expandWord^[j] x))).flatten := by
      rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, Function.iterate_zero_apply,
        List.map_map]
      congr 3
      funext j
      exact Function.iterate_succ_apply' φ.expandWord j x
    calc
      φ.iterWord a₀ (m + 1)
        = φ.expandWord (a₀ :: ((List.range m).map (fun j ↦ φ.expandWord^[j] x)).flatten) := by
            rw [φ.iterWord_succ, ih]
      _ = (a₀ :: x) ++
            ((List.range m).map (fun j ↦ φ.expandWord (φ.expandWord^[j] x))).flatten := by
            rw [φ.expandWord_cons, wordBlock_eq_cons_tail hφ,
              (isWordMorphism_expandWord φ).map_flatten, List.map_map]
            rfl
      _ = a₀ :: ((List.range (m + 1)).map (fun j ↦ φ.expandWord^[j] x)).flatten := by
            rw [List.cons_append, hrange]

/-- **Prolongable fixed-point prefix expansion**: for `2 ≤ k` and `φ` prolongable at `a₀`, for
every `m : ℕ` the finite word $a_0 x \varphi(x) \varphi^2(x) \cdots \varphi^{m-1}(x)$ (with
`x = (φ.wordBlock a₀).tail`) is a prefix of `φ.fixedPoint a₀`. -/
theorem isWordPrefix_cons_flatten {φ : UniformMorphism k α} {a₀ : α}
    (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) (m : ℕ) :
    IsWordPrefix
      (a₀ :: ((List.range m).map (fun j ↦ φ.expandWord^[j] (φ.wordBlock a₀).tail)).flatten)
      (φ.fixedPoint a₀) := by
  rw [← iterWord_eq_cons_flatten hφ m]
  exact isWordPrefix_iterWord hk hφ m

end InfiniteWordAction

/-- Prefix coherence of `uniformMorphismMapOmega`: if `u` is a prefix of an infinite word `w`, then
`φ.expandWord u` is a prefix of `uniformMorphismMapOmega φ w`, matching
$\varphi^\omega(w_0 w_1 \cdots) = \varphi(w_0)\varphi(w_1)\cdots$. -/
theorem isWordPrefix_mapOmega {k : ℕ} [NeZero k] {α : Type u} {u : List α} {w : ℕ → α}
    (hu : IsWordPrefix u w) (φ : UniformMorphism k α) :
    IsWordPrefix (φ.expandWord u) (uniformMorphismMapOmega φ w) := by
  rw [isWordPrefix_iff] at hu ⊢
  intro n hn
  rw [uniformMorphismMapOmega_def, φ.getElem_expandWord u n hn,
    hu (n / k) (UniformMorphism.div_lt_length_of_lt_length_expandWord hn)]

/-! ### Myhill–Nerode equivalence classes, DFA indicators, and finite-state functions -/

/-- Equivalence-class set form of the **Myhill–Nerode theorem**: a language `L : Language α` is
regular if and only if the Myhill–Nerode equivalence relation `L.NerodeCongruence` partitions
`List α` into finitely many equivalence classes `{v | L.NerodeCongruence u v}`. -/
theorem isRegular_iff_finite_nerodeClasses {α : Type*} (L : Language α) :
    L.IsRegular ↔ (Set.range fun u : List α ↦ {v : List α | L.NerodeCongruence u v}).Finite := by
  let cls : List α → Set (List α) := fun u ↦ {v : List α | L.NerodeCongruence u v}
  have hcls_eq {u v : List α} : cls u = cls v ↔ L.NerodeCongruence u v := by
    constructor
    · intro h
      have hv : v ∈ cls v := Language.NerodeCongruence.refl L v
      rwa [← h] at hv
    · intro huv
      ext w
      exact ⟨fun huw ↦ huv.symm.trans huw, fun hvw ↦ huv.trans hvw⟩
  let toRange : L.NerodeQuotient → Set.range cls :=
    Quotient.lift (fun u ↦ ⟨cls u, Set.mem_range_self u⟩)
      fun _ _ huv ↦ Subtype.ext (hcls_eq.mpr huv)
  have hbij : Function.Bijective toRange := by
    refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun u v h ↦
      Quotient.sound (hcls_eq.mp (Subtype.ext_iff.mp h)), fun s ↦ ?_⟩
    obtain ⟨u, hu⟩ := s.2
    exact ⟨L.nerodeQuotientMk u, Subtype.ext hu⟩
  rw [L.isRegular_iff_finite_nerodeQuotient, ← Set.finite_coe_iff]
  exact (Equiv.ofBijective toRange hbij).finite_iff

/-- Associate to a deterministic finite automaton `M : DFA α Q` the output automaton
`TauCeti.DFAO α Q (Fin 2)` outputting `1` on accepting states and `0` otherwise. -/
noncomputable def dfaToIndicatorDFAO {α Q : Type*} (M : DFA α Q) : TauCeti.DFAO α Q (Fin 2) := by
  classical
  exact
    { step := M.step
      start := M.start
      output := fun q ↦ if q ∈ M.accept then 1 else 0 }

/-- Definitional unfolding of `dfaToIndicatorDFAO`. -/
theorem dfaToIndicatorDFAO_def {α Q : Type*} (M : DFA α Q) [DecidablePred (· ∈ M.accept)] :
    dfaToIndicatorDFAO M =
      { step := M.step
        start := M.start
        output := fun q ↦ if q ∈ M.accept then 1 else 0 } := by
  unfold dfaToIndicatorDFAO
  congr 1
  funext q
  by_cases hq : q ∈ M.accept <;> simp [hq]

/-- Extended state evaluation on `dfaToIndicatorDFAO M` coincides with `M.evalFrom`. -/
@[simp, grind =]
theorem evalFrom_dfaToIndicatorDFAO {α Q : Type*} (M : DFA α Q) (q : Q) (w : List α) :
    (dfaToIndicatorDFAO M).evalFrom q w = M.evalFrom q w := by
  classical
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [TauCeti.DFAO.evalFrom_cons, DFA.evalFrom_cons]
    have hstep : (dfaToIndicatorDFAO M).step q a = M.step q a := by rw [dfaToIndicatorDFAO_def]
    rw [hstep]
    exact ih (M.step q a)

/-- State evaluation on `dfaToIndicatorDFAO M` coincides with `M.eval`. -/
@[simp, grind =]
theorem eval_dfaToIndicatorDFAO {α Q : Type*} (M : DFA α Q) (w : List α) :
    (dfaToIndicatorDFAO M).eval w = M.eval w := by
  classical
  rw [TauCeti.DFAO.eval_eq_evalFrom, DFA.eval]
  have hstart : (dfaToIndicatorDFAO M).start = M.start := by rw [dfaToIndicatorDFAO_def]
  rw [hstart, evalFrom_dfaToIndicatorDFAO]

/-- Word computation of `dfaToIndicatorDFAO M` outputs `1` if `w ∈ M.accepts` and `0` otherwise. -/
@[simp, grind =]
theorem compute_dfaToIndicatorDFAO {α Q : Type*} (M : DFA α Q) (w : List α)
    [Decidable (w ∈ M.accepts)] :
    (dfaToIndicatorDFAO M).compute w = if w ∈ M.accepts then 1 else 0 := by
  classical
  rw [TauCeti.DFAO.compute_def, eval_dfaToIndicatorDFAO]
  have hout (q : Q) : (dfaToIndicatorDFAO M).output q = if q ∈ M.accept then 1 else 0 := by
    rw [dfaToIndicatorDFAO_def]
  rw [hout]
  by_cases hw : w ∈ M.accepts
  · have hm : M.eval w ∈ M.accept := by rwa [← DFA.mem_accepts]
    simp [hw, hm]
  · have hm : M.eval w ∉ M.accept := by rwa [← DFA.mem_accepts]
    simp [hw, hm]

/-- A word function `f : List α → Δ` is a **finite-state function** if it is computed (`M.compute`)
by some finite-state deterministic automaton with output `M : DFAO α Q Δ`. -/
def IsFiniteStateFun {α Δ : Type*} (f : List α → Δ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : DFAO α Q Δ), f = M.compute

/-- Definitional unfolding of `IsFiniteStateFun`. -/
theorem isFiniteStateFun_def {α Δ : Type*} (f : List α → Δ) :
    IsFiniteStateFun f = ∃ (Q : Type) (_ : Fintype Q) (M : DFAO α Q Δ), f = M.compute :=
  (rfl)

/-- Unfolding `IsFiniteStateFun` as an equivalence. -/
@[simp, grind =]
theorem isFiniteStateFun_iff {α Δ : Type*} {f : List α → Δ} :
    IsFiniteStateFun f ↔ ∃ (Q : Type) (_ : Fintype Q) (M : DFAO α Q Δ), f = M.compute :=
  Iff.rfl

/-- A language `L : Language α` is regular if and only if its `{0, 1}`-valued indicator function on
`List α` is a finite-state function (`IsFiniteStateFun`). -/
theorem isRegular_iff_isFiniteStateFun_indicator {α : Type*} (L : Language α)
    [DecidablePred (· ∈ L)] :
    L.IsRegular ↔ IsFiniteStateFun (fun w : List α ↦ if w ∈ L then (1 : Fin 2) else 0) := by
  rw [Language.isRegular_iff, isFiniteStateFun_iff]
  constructor
  · rintro ⟨Q, hQ, M, rfl⟩
    exact ⟨Q, hQ, dfaToIndicatorDFAO M, funext fun w ↦ (compute_dfaToIndicatorDFAO M w).symm⟩
  · rintro ⟨Q, hQ, M, hf⟩
    refine ⟨Q, hQ, M.toDFA {1}, ?_⟩
    ext w
    rw [M.mem_accepts_toDFA, ← M.compute_def, ← congrFun hf w, Set.mem_singleton_iff]
    by_cases hw : w ∈ L <;> simp [hw]

/-! ### Nonempty base-$k$ digit expansions $(n)_k$, $k$-automaticity, and the $k$-kernel -/

section DigitsNonempty

/-- The nonempty least-significant-digit-first base-`k` digit expansion `(n)_k : List (Fin k)` of
`n : ℕ` (`k ≠ 0`), equal to `[0]` when `n = 0` and `(Nat.digits k n).map (Fin.ofNat k)` when
`n ≠ 0`. -/
def digitsNonempty (k : ℕ) [NeZero k] (n : ℕ) : List (Fin k) :=
  if n = 0 then [0] else (Nat.digits k n).map (Fin.ofNat k)

/-- Definitional unfolding of `digitsNonempty`. -/
theorem digitsNonempty_def (k : ℕ) [NeZero k] (n : ℕ) :
    digitsNonempty k n = if n = 0 then [0] else (Nat.digits k n).map (Fin.ofNat k) :=
  (rfl)

/-- Under `digitsNonempty`, `0` is represented by the single-digit word `[0]`. -/
@[simp, grind =]
theorem digitsNonempty_zero (k : ℕ) [NeZero k] : digitsNonempty k 0 = [0] :=
  (rfl)

/-- For every nonzero `n ≠ 0`, `digitsNonempty k n` coincides with
`(Nat.digits k n).map (Fin.ofNat k)`. -/
theorem digitsNonempty_of_ne_zero {k n : ℕ} [NeZero k] (hn : n ≠ 0) :
    digitsNonempty k n = (Nat.digits k n).map (Fin.ofNat k) := by
  simp [digitsNonempty_def, hn]

/-- `digitsNonempty k n` is never the empty word. -/
@[simp]
theorem digitsNonempty_ne_nil (k : ℕ) [NeZero k] (n : ℕ) : digitsNonempty k n ≠ [] := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [digitsNonempty_of_ne_zero hn, Nat.digits_ne_nil_iff_ne_zero.mpr hn]

/-- Round-trip identity $[(n)_k]_k = n$: for `2 ≤ k`, evaluating `digitsNonempty k n` in base
`k` via `Nat.ofDigits` recovers `n`. -/
@[simp, grind =]
theorem ofDigits_digitsNonempty {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    Nat.ofDigits k ((digitsNonempty k n).map Fin.val) = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [digitsNonempty_of_ne_zero hn, Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]

/-- For `2 ≤ k` and `n ≠ 0`, the most significant (final) digit of `digitsNonempty k n` is
nonzero. -/
theorem getLast_digitsNonempty_ne_zero {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : n ≠ 0) :
    (digitsNonempty k n).getLast (digitsNonempty_ne_nil k n) ≠ 0 := by
  have hne : Nat.digits k n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlt : (Nat.digits k n).getLast hne < k := Nat.digits_lt_base hk (List.getLast_mem hne)
  have hlast_ne : (Nat.digits k n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero k hn
  have heq : (digitsNonempty k n).getLast (digitsNonempty_ne_nil k n) =
      Fin.ofNat k ((Nat.digits k n).getLast hne) := by
    simp [digitsNonempty_of_ne_zero hn]
  rw [heq]
  intro h0
  have hval := congrArg Fin.val h0
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] at hval
  exact hlast_ne hval

/-- Over `Fin 1`, projecting `Nat.multiDigitsNonempty` onto coordinate `0` recovers
`digitsNonempty`. -/
theorem map_coord_zero_multiDigitsNonempty_fin_one (k : Fin 1 → ℕ) [∀ i, NeZero (k i)] (n : ℕ) :
    (Nat.multiDigitsNonempty k (fun _ ↦ n)).map (· 0) = digitsNonempty (k 0) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hz : (fun _ : Fin 1 ↦ (0 : ℕ)) = 0 := rfl
    rw [hz, Nat.multiDigitsNonempty_zero]
    rfl
  · have hnz : (fun _ : Fin 1 ↦ n) ≠ 0 := fun h ↦ hn (congrFun h 0)
    rw [Nat.multiDigitsNonempty_of_ne_zero hnz, Nat.map_coord_multiDigits,
      Nat.multiDigitsLen_fin_one, Nat.sub_self, List.replicate_zero, List.append_nil,
      digitsNonempty_of_ne_zero hn]

/-- The language of base-`k` digit words (with arbitrary trailing zeros) whose least-significant-
first value `Nat.ofDigits k (w.map Fin.val)` belongs to `S : Set ℕ`. -/
def digitValueLang (k : ℕ) (S : Set ℕ) : Language (Fin k) :=
  {w : List (Fin k) | Nat.ofDigits k (w.map Fin.val) ∈ S}

/-- Definitional unfolding of `digitValueLang`. -/
theorem digitValueLang_def (k : ℕ) (S : Set ℕ) :
    digitValueLang k S = {w : List (Fin k) | Nat.ofDigits k (w.map Fin.val) ∈ S} :=
  (rfl)

/-- Membership in `digitValueLang k S`. -/
@[simp, grind =]
theorem mem_digitValueLang {k : ℕ} {S : Set ℕ} {w : List (Fin k)} :
    w ∈ digitValueLang k S ↔ Nat.ofDigits k (w.map Fin.val) ∈ S :=
  Iff.rfl

end DigitsNonempty

section DigitsNonemptyAutomatic

variable {k : ℕ} [NeZero k] {Δ : Type*} {a : ℕ → Δ}

/-- For `2 ≤ k`, `TauCeti.IsAutomatic k a` is equivalent to DFAO generation on the nonempty
base-`k` words `digitsNonempty k n` (where `(0)_k = [0]`). -/
theorem isAutomatic_iff_exists_dfao_digitsNonempty (hk : 2 ≤ k) :
    IsAutomatic k a ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFAO (Fin k) Q Δ),
        ∀ n, a n = M.output (M.eval (digitsNonempty k n)) := by
  let k₁ : Fin 1 → ℕ := fun _ ↦ k
  let c : (Fin 1 → ℕ) → Δ := fun v ↦ a (v 0)
  have h1 : IsAutomatic k a ↔ IsMultiAutomatic k₁ c :=
    (isMultiAutomatic_fin_one_iff (k := k₁) (c := c)).symm
  rw [h1, isMultiAutomatic_iff_exists_dfao_multiDigitsNonempty (fun _ ↦ hk)]
  let liftDigit : Fin k → ∀ i : Fin 1, Fin (k₁ i) := fun d ⟨0, _⟩ ↦ d
  constructor
  · rintro ⟨Q, hQ, M, hM⟩
    refine ⟨Q, hQ, M.comap liftDigit, fun n ↦ ?_⟩
    have hMn : a n = M.output (M.eval (Nat.multiDigitsNonempty k₁ (fun _ ↦ n))) :=
      hM (fun _ ↦ n)
    rw [hMn, DFAO.comap_output, DFAO.eval_comap]
    congr 2
    rw [← map_coord_zero_multiDigitsNonempty_fin_one k₁ n, List.map_map]
    refine (List.map_injective_iff (f := (· 0)).mpr fun x y h ↦ funext fun ⟨0, _⟩ ↦ h) ?_
    rw [List.map_map]
    simp [liftDigit, Function.comp_def]
  · rintro ⟨Q, hQ, N, hN⟩
    refine ⟨Q, hQ, N.comap (· 0), fun v ↦ ?_⟩
    have hv : v = fun _ ↦ v 0 := funext fun ⟨0, _⟩ ↦ rfl
    rw [hv]
    change a (v 0) = _
    rw [hN (v 0), DFAO.comap_output, DFAO.eval_comap]
    congr 2
    exact (map_coord_zero_multiDigitsNonempty_fin_one k₁ (v 0)).symm

/-- For `2 ≤ k`, `TauCeti.IsAutomatic k a` is also equivalent to DFAO generation on the reversed
(most-significant-digit-first) nonempty base-`k` words `(digitsNonempty k n).reverse`. -/
theorem isAutomatic_iff_exists_dfao_digitsNonempty_reverse (hk : 2 ≤ k) :
    IsAutomatic k a ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFAO (Fin k) Q Δ),
        ∀ n, a n = M.output (M.eval (digitsNonempty k n).reverse) := by
  rw [isAutomatic_iff_exists_dfao_digitsNonempty hk]
  constructor
  · rintro ⟨Q, _, M, hM⟩
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Q → Set.range M.output)
    refine ⟨Fin m, inferInstance, DFAO.reindex e M.reverse, fun n ↦ ?_⟩
    simpa using hM n
  · rintro ⟨Q, _, M, hM⟩
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Q → Set.range M.output)
    refine ⟨Fin m, inferInstance, DFAO.reindex e M.reverse, fun n ↦ ?_⟩
    simpa using hM n

end DigitsNonemptyAutomatic

section ClosedKernelAndMyhillNerode

/-- The **inclusive `k`-kernel** $\{(a_{k^i n + j})_{n \ge 0} : i \ge 0,\ 0 \le j \le k^i\}$ of a
sequence `a : ℕ → Δ`, allowing the upper endpoint `j = k ^ i` alongside `0 ≤ j < k ^ i`. -/
def closedKernel (k : ℕ) {Δ : Type*} (a : ℕ → Δ) : Set (ℕ → Δ) :=
  {b | ∃ i j : ℕ, j ≤ k ^ i ∧ b = fun n ↦ a (k ^ i * n + j)}

/-- Definitional unfolding of `closedKernel`. -/
theorem closedKernel_def (k : ℕ) {Δ : Type*} (a : ℕ → Δ) :
    closedKernel k a = {b | ∃ i j : ℕ, j ≤ k ^ i ∧ b = fun n ↦ a (k ^ i * n + j)} :=
  (rfl)

/-- Membership in `closedKernel k a`. -/
@[simp, grind =]
theorem mem_closedKernel {k : ℕ} {Δ : Type*} {a b : ℕ → Δ} :
    b ∈ closedKernel k a ↔ ∃ i j : ℕ, j ≤ k ^ i ∧ b = fun n ↦ a (k ^ i * n + j) :=
  Iff.rfl

/-- Every element of `kernel k a` (`j < k ^ i`) belongs to `closedKernel k a` (`j ≤ k ^ i`). -/
theorem kernel_subset_closedKernel (k : ℕ) {Δ : Type*} (a : ℕ → Δ) :
    kernel k a ⊆ closedKernel k a := by
  rintro b hb
  obtain ⟨i, j, hj, rfl⟩ := mem_kernel.mp hb
  exact ⟨i, j, hj.le, rfl⟩

/-- For `k ≠ 0`, every element of `closedKernel k a` belongs either to `kernel k a` or to the image
of `kernel k a` under the unit forward shift `g ↦ (fun n ↦ g (n + 1))`. -/
theorem closedKernel_subset_kernel_union_shift (k : ℕ) [NeZero k] {Δ : Type*} (a : ℕ → Δ) :
    closedKernel k a ⊆ kernel k a ∪ (fun g n ↦ g (n + 1)) '' kernel k a := by
  rintro b ⟨i, j, hj, rfl⟩
  rcases lt_or_eq_of_le hj with hlt | rfl
  · exact Or.inl (mem_kernel.mpr ⟨i, j, hlt, rfl⟩)
  · refine Or.inr ⟨fun n ↦ a (k ^ i * n),
      mem_kernel.mpr ⟨i, 0, pow_pos (NeZero.pos k) i, by simp⟩, funext fun n ↦ ?_⟩
    exact congrArg a (by ring)

/-- For `k ≠ 0`, `closedKernel k a` (`0 ≤ j ≤ k ^ i`) is finite if and only if `kernel k a`
(`0 ≤ j < k ^ i`) is finite. -/
@[simp]
theorem finite_closedKernel_iff {k : ℕ} [NeZero k] {Δ : Type*} {a : ℕ → Δ} :
    (closedKernel k a).Finite ↔ (kernel k a).Finite := by
  constructor
  · exact fun h ↦ h.subset (kernel_subset_closedKernel k a)
  · intro h
    exact (h.union (h.image fun g n ↦ g (n + 1))).subset
      (closedKernel_subset_kernel_union_shift k a)

/-- **$k$-kernel characterization of automaticity (inclusive residue form)**: for `2 ≤ k`, a
sequence `a : ℕ → Δ` is $k$-automatic if and only if `closedKernel k a` is finite. -/
theorem isAutomatic_iff_finite_closedKernel {k : ℕ} [NeZero k] {Δ : Type*} {a : ℕ → Δ}
    (hk : 2 ≤ k) :
    IsAutomatic k a ↔ (closedKernel k a).Finite := by
  rw [finite_closedKernel_iff, isAutomatic_iff_finite_kernel hk]

private lemma fin_two_eq_iff_eq_one {x y : Fin 2} : x = y ↔ (x = 1 ↔ y = 1) := by
  rcases x with ⟨_ | _ | n, hn⟩ <;> rcases y with ⟨_ | _ | m, hm⟩ <;> simp
  all_goals omega

/-- **Myhill–Nerode–kernel equivalence for $\{0, 1\}$-valued sequences**: for `2 ≤ k` and
`a : ℕ → Fin 2`, the Myhill–Nerode quotient of `digitValueLang k {n | a n = 1}` is canonically
equivalent to the $k$-kernel `TauCeti.kernel k a` via `(kernelDFAO k a).eval`. -/
noncomputable def nerodeQuotientEquivKernel {k : ℕ} (hk : 2 ≤ k) (a : ℕ → Fin 2) :
    (digitValueLang k {n | a n = 1}).NerodeQuotient ≃ kernel k a := by
  have : NeZero k := ⟨by omega⟩
  let L : Language (Fin k) := digitValueLang k {n | a n = 1}
  have hcong {u v : List (Fin k)} :
      L.NerodeCongruence u v ↔ (kernelDFAO k a).eval u = (kernelDFAO k a).eval v := by
    rw [L.nerodeCongruence_iff_forall, Subtype.ext_iff, coe_kernelDFAO_eval, coe_kernelDFAO_eval,
      funext_iff]
    constructor
    · intro h n
      rw [fin_two_eq_iff_eq_one]
      have hw := h ((Nat.digits k n).map (Fin.ofNat k))
      simp only [L, mem_digitValueLang, Set.mem_ofPred_eq, List.map_append,
        Nat.ofDigits_append, Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits] at hw
      simpa [add_comm] using hw
    · intro h w
      simp only [L, mem_digitValueLang, Set.mem_ofPred_eq, List.map_append,
        Nat.ofDigits_append]
      rw [← fin_two_eq_iff_eq_one]
      simpa [add_comm] using h (Nat.ofDigits k (w.map Fin.val))
  let φ : L.NerodeQuotient → kernel k a :=
    Quotient.lift (kernelDFAO k a).eval fun _ _ huv ↦ hcong.mp huv
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun u v h ↦
      Quotient.sound (hcong.mpr h), fun b ↦ ?_⟩
    obtain ⟨w, hw⟩ := exists_eval_kernelDFAO_eq hk a b
    exact ⟨L.nerodeQuotientMk w, hw⟩
  exact Equiv.ofBijective φ hbij

/-- Evaluating `nerodeQuotientEquivKernel hk a` on the class of a digit word `w` returns
`(kernelDFAO k a).eval w`. -/
@[simp, grind =]
theorem nerodeQuotientEquivKernel_mk {k : ℕ} (hk : 2 ≤ k) (a : ℕ → Fin 2) (w : List (Fin k)) :
    nerodeQuotientEquivKernel hk a ((digitValueLang k {n | a n = 1}).nerodeQuotientMk w) =
      (kernelDFAO k a).eval w :=
  (rfl)

/-- For `2 ≤ k`, a $\{0, 1\}$-valued sequence `a : ℕ → Fin 2` is $k$-automatic if and only if the
base-$k$ digit-value language `digitValueLang k {n | a n = 1}` is regular (constructed directly
without appealing to `TauCeti.isAutomatic_iff_finite_kernel`, so that Myhill–Nerode via
`nerodeQuotientEquivKernel` yields an independent proof of kernel finiteness for $\{0, 1\}$-valued
sequences). -/
theorem isAutomatic_fin_two_iff_isRegular_digitValueLang {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (a : ℕ → Fin 2) :
    IsAutomatic k a ↔ (digitValueLang k {n | a n = 1}).IsRegular := by
  constructor
  · intro ha
    obtain ⟨σ, _, M, hM⟩ := isAutomatic_iff.mp ha
    let D : DFA (Fin k) (σ × σ) :=
      { step := fun p d ↦
          let q' := M.step p.2 d
          (if d = 0 then p.1 else q', q')
        start := (M.start, M.start)
        accept := {p | M.output p.1 = 1} }
    have hsnd (p : σ × σ) (w : List (Fin k)) : (D.evalFrom p w).2 = M.evalFrom p.2 w := by
      induction w generalizing p with
      | nil => simp
      | cons d w ih =>
        rw [DFA.evalFrom_cons, DFAO.evalFrom_cons]
        exact ih _
    have heval2 (w : List (Fin k)) : (D.eval w).2 = M.eval w := by
      rw [DFA.eval, DFAO.eval_eq_evalFrom]
      exact hsnd (M.start, M.start) w
    have hfst (w : List (Fin k)) :
        M.output (D.eval w).1 = a (Nat.ofDigits k (w.map Fin.val)) := by
      induction w using List.reverseRecOn with
      | nil => simpa [D] using (hM 0).symm
      | append_singleton u d ih =>
        have hstep_eval : D.eval (u ++ [d]) = D.step (D.eval u) d := by
          simp [DFA.eval, DFA.evalFrom_of_append]
        by_cases hd : d = 0
        · subst hd
          rw [hstep_eval]
          simp only [D, ↓reduceIte, List.map_append, List.map_singleton, Fin.val_zero,
            Nat.ofDigits_append, Nat.ofDigits_singleton, mul_zero, add_zero]
          exact ih
        · rw [hstep_eval]
          have h1 : (D.step (D.eval u) d).1 = M.eval (u ++ [d]) := by
            simp [D, hd, heval2 u]
          rw [h1]
          let L' : List ℕ := (u ++ [d]).map Fin.val
          have hlt : ∀ x ∈ L', x < k := by
            intro x hx
            obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
            exact c.isLt
          have hlast : ∀ h : L' ≠ [], L'.getLast h ≠ 0 := by
            intro hne'
            have hget : L'.getLast hne' = d.val := by simp [L']
            rw [hget]
            exact fun h0 ↦ hd (Fin.ext h0)
          have hdig : Nat.digits k (Nat.ofDigits k L') = L' :=
            Nat.digits_ofDigits k (by omega) L' hlt hlast
          have hmap : L'.map (Fin.ofNat k) = u ++ [d] := by
            dsimp only [L']
            rw [List.map_map]
            conv_rhs => rw [← List.map_id (u ++ [d])]
            refine List.map_congr_left fun c _ ↦ ?_
            ext
            exact Nat.mod_eq_of_lt c.isLt
          have hm := hM (Nat.ofDigits k L')
          rw [hdig, hmap] at hm
          exact hm.symm
    refine Language.isRegular_iff.mpr ⟨σ × σ, inferInstance, D, ?_⟩
    ext w
    simp [DFA.mem_accepts, D, hfst]
  · intro hL
    classical
    obtain ⟨Q, _, D, hD⟩ := Language.isRegular_iff.mp hL
    let M : DFAO (Fin k) Q (Fin 2) := dfaToIndicatorDFAO D
    refine isAutomatic_iff.mpr ⟨Q, inferInstance, M, fun n ↦ ?_⟩
    rw [fin_two_eq_iff_eq_one, ← M.compute_def, compute_dfaToIndicatorDFAO]
    have hmem : (Nat.digits k n).map (Fin.ofNat k) ∈ D.accepts ↔ a n = 1 := by
      rw [hD, mem_digitValueLang, Set.mem_ofPred_eq, Nat.map_val_map_ofNat_digits hk,
        Nat.ofDigits_digits]
    by_cases hn : (Nat.digits k n).map (Fin.ofNat k) ∈ D.accepts
    · simp [hn, hmem.mp hn]
    · simp [hn, mt hmem.mpr hn]

end ClosedKernelAndMyhillNerode

/-! ### Cobham's morphic theorem in `UniformMorphism` and `IsUniformWordMorphism` forms -/

section CobhamMorphismForms

variable {k : ℕ} [NeZero k] {Δ : Type*} {a : ℕ → Δ}

/-- **Cobham's morphic theorem (prolongable block & $\sigma^\omega$ form)**: for `2 ≤ k`, a
sequence `a : ℕ → Δ` is $k$-automatic if and only if there exist a finite alphabet `B`, a
$k$-uniform morphism `σ : UniformMorphism k B`, a letter `b : B` with `σ.wordBlock b = b :: w`, and
a coding `π : B → Δ` such that `uniformMorphismMapOmega σ (σ.fixedPoint b) = σ.fixedPoint b` and
`a = π ∘ σ.fixedPoint b`. -/
theorem isAutomatic_iff_exists_prolongable_fixedPoint_comp (hk : 2 ≤ k) :
    IsAutomatic k a ↔
      ∃ (B : Type) (_ : Fintype B) (σ : UniformMorphism k B) (b : B) (w : List B) (π : B → Δ),
        σ.wordBlock b = b :: w ∧ uniformMorphismMapOmega σ (σ.fixedPoint b) = σ.fixedPoint b ∧
          a = π ∘ σ.fixedPoint b := by
  rw [isAutomatic_iff_exists_uniformMorphism hk]
  constructor
  · rintro ⟨B, hB, σ, b, π, hprol, ha⟩
    obtain ⟨w, -, hw⟩ := (isProlongable_iff_exists_wordBlock_eq_cons σ b).mp hprol
    exact ⟨B, hB, σ, b, w, π, hw, mapOmega_fixedPoint hk hprol, funext ha⟩
  · rintro ⟨B, hB, σ, b, w, π, hw, -, rfl⟩
    have hlen : w.length = k - 1 := by
      have hl := congrArg List.length hw
      rw [σ.length_wordBlock, List.length_cons] at hl
      omega
    have hprol : σ.IsProlongable b :=
      (isProlongable_iff_exists_wordBlock_eq_cons σ b).mpr ⟨w, hlen, hw⟩
    exact ⟨B, hB, σ, b, π, hprol, fun _ ↦ rfl⟩

/-- **Cobham's morphic theorem ($k$-uniform word-endomorphism form)**: for `2 ≤ k`, a sequence
`a : ℕ → Δ` is $k$-automatic if and only if there exist a finite alphabet `B`, a $k$-uniform word
morphism `σ : List B → List B` with `σ [b] = b :: w`, an infinite word `u : ℕ → B` starting with
`b` whose finite prefixes include every iterate `σ^[m] [b]`, and a coding `π : B → Δ` such that
`a = π ∘ u`. -/
theorem isAutomatic_iff_exists_isUniformWordMorphism (hk : 2 ≤ k) :
    IsAutomatic k a ↔
      ∃ (B : Type) (_ : Fintype B) (σ : List B → List B) (b : B) (w : List B) (π : B → Δ)
        (u : ℕ → B),
        IsUniformWordMorphism k σ ∧ σ [b] = b :: w ∧ u 0 = b ∧
          (∀ m : ℕ, IsWordPrefix (σ^[m] [b]) u) ∧ a = π ∘ u := by
  rw [isAutomatic_iff_exists_uniformMorphism hk]
  constructor
  · rintro ⟨B, hB, φ, b, π, hprol, ha⟩
    obtain ⟨w, -, hw⟩ := (isProlongable_iff_exists_wordBlock_eq_cons φ b).mp hprol
    refine ⟨B, hB, φ.expandWord, b, w, π, φ.fixedPoint b, isUniformWordMorphism_expandWord φ,
      by rw [φ.expandWord_singleton, hw], φ.fixedPoint_zero b, fun m ↦ ?_, funext ha⟩
    rw [← φ.iterWord_def]
    exact isWordPrefix_iterWord hk hprol m
  · rintro ⟨B, hB, σ, b, w, π, u, hσ, hbw, _, hpref, rfl⟩
    let φ : UniformMorphism k B := (uniformMorphismEquiv k B).symm ⟨σ, hσ⟩
    have hexp : φ.expandWord = σ := by
      rw [← coe_uniformMorphismEquiv φ]
      exact congrArg Subtype.val ((uniformMorphismEquiv k B).apply_symm_apply ⟨σ, hσ⟩)
    have hwb : φ.wordBlock b = b :: w := by
      rw [← φ.expandWord_singleton, hexp, hbw]
    have hlen : w.length = k - 1 := by
      have hl := congrArg List.length hwb
      rw [φ.length_wordBlock, List.length_cons] at hl
      omega
    have hprol : φ.IsProlongable b :=
      (isProlongable_iff_exists_wordBlock_eq_cons φ b).mpr ⟨w, hlen, hwb⟩
    refine ⟨B, hB, φ, b, π, hprol, fun n ↦ congrArg π ?_⟩
    have hn_lt : n < k ^ (n + 1) := by
      calc
        n < n + 1 := Nat.lt_succ_self n
        _ < 2 ^ (n + 1) := Nat.lt_two_pow_self
        _ ≤ k ^ (n + 1) := Nat.pow_le_pow_left hk (n + 1)
    have hlen_iter : n < (φ.iterWord b (n + 1)).length := by
      rwa [φ.length_iterWord]
    have hu_eq : u n = (φ.iterWord b (n + 1))[n]'hlen_iter := by
      have hp := hpref (n + 1)
      rw [← hexp, ← φ.iterWord_def] at hp
      exact isWordPrefix_iff.mp hp n hlen_iter
    rw [hu_eq, hprol.getElem_iterWord hk (n + 1) hlen_iter]

end CobhamMorphismForms

/-! ### Stammering sequences ($1$-indexed Condition $(*)_w$ and eventual periodicity) -/

/-- Every eventually periodic sequence `a : ℕ → Δ` satisfies Condition $(*)_w$
(`AutomaticSequence.IsStammeringAt w a`) for every real exponent `w > 1`. -/
theorem isStammeringAt_of_isEventuallyPeriodicSeq {Δ : Type*} {a : ℕ → Δ}
    (ha : IsEventuallyPeriodicSeq a) {w : ℝ} (hw : 1 < w) :
    IsStammeringAt w a := by
  obtain ⟨N, p, hp, hper⟩ := isEventuallyPeriodicSeq_iff.mp ha
  exact isStammeringAt_of_eventually_periodic hw hp hper

/-- Every eventually periodic sequence `a : ℕ → Δ` is stammering. -/
theorem isStammering_of_isEventuallyPeriodicSeq {Δ : Type*} {a : ℕ → Δ}
    (ha : IsEventuallyPeriodicSeq a) :
    IsStammering a :=
  (isStammeringAt_of_isEventuallyPeriodicSeq ha one_lt_two).isStammering

section StammeringOneIndexed

variable {Δ : Type u}

/-- **$1$-indexed equivalence for Condition $(*)_w$**: `AutomaticSequence.IsStammeringAt w a` holds
if and only if `1 < w` and there exist $1$-indexed families `U V : {n : ℕ // 1 ≤ n} → List Δ` of
finite words such that every `V n` is nonempty, `n ↦ (V n).length` is strictly increasing, the
ratios `((U n).length : ℝ) / ((V n).length : ℝ)` are bounded above, and `U n ++ (V n).rpow w` is a
prefix of `a` for every `n ≥ 1`. -/
theorem isStammeringAt_iff_one_le {w : ℝ} {a : ℕ → Δ} :
    IsStammeringAt w a ↔
      1 < w ∧ ∃ U V : {n : ℕ // 1 ≤ n} → List Δ,
        (∀ n, V n ≠ []) ∧
        StrictMono (fun n ↦ (V n).length) ∧
        BddAbove (Set.range fun n ↦ ((U n).length : ℝ) / ((V n).length : ℝ)) ∧
        ∀ n, IsWordPrefix (U n ++ (V n).rpow w) a := by
  rw [isStammeringAt_iff]
  constructor
  · rintro ⟨hw, U₀, V₀, hVne, hVmono, ⟨C, hC⟩, hpref⟩
    refine ⟨hw, fun n ↦ U₀ (n.1 - 1), fun n ↦ V₀ (n.1 - 1), fun n ↦ hVne (n.1 - 1), ?_,
      ⟨C, ?_⟩, fun n ↦ hpref (n.1 - 1)⟩
    · rintro ⟨m, hm⟩ ⟨n, hn⟩ hlt
      change m < n at hlt
      dsimp only
      exact hVmono (by omega)
    · rintro _ ⟨n, rfl⟩
      exact hC (n.1 - 1)
  · rintro ⟨hw, U₁, V₁, hVne, hVmono, ⟨C, hC⟩, hpref⟩
    let idx : ℕ → {n : ℕ // 1 ≤ n} := fun n ↦ ⟨n + 1, Nat.le_add_left 1 n⟩
    refine ⟨hw, fun n ↦ U₁ (idx n), fun n ↦ V₁ (idx n), fun n ↦ hVne (idx n), ?_,
      ⟨C, fun n ↦ hC (Set.mem_range_self (idx n))⟩, fun n ↦ hpref (idx n)⟩
    intro m n hmn
    exact hVmono (show idx m < idx n from Nat.succ_lt_succ hmn)

/-- **$1$-indexed characterization of stammering sequences**: `AutomaticSequence.IsStammering a`
holds if and only if `a` satisfies the $1$-indexed Condition $(*)_w$ at some real exponent
`w > 1`. -/
theorem isStammering_iff_exists_one_le {a : ℕ → Δ} :
    IsStammering a ↔
      ∃ w > (1 : ℝ), ∃ U V : {n : ℕ // 1 ≤ n} → List Δ,
        (∀ n, V n ≠ []) ∧
        StrictMono (fun n ↦ (V n).length) ∧
        BddAbove (Set.range fun n ↦ ((U n).length : ℝ) / ((V n).length : ℝ)) ∧
        ∀ n, IsWordPrefix (U n ++ (V n).rpow w) a := by
  rw [isStammering_iff_exists_gt_one]
  constructor
  · rintro ⟨w, hw, hst⟩
    exact ⟨w, hw, (isStammeringAt_iff_one_le.mp hst).2⟩
  · rintro ⟨w, hw, hex⟩
    exact ⟨w, hw, isStammeringAt_iff_one_le.mpr ⟨hw, hex⟩⟩

/-- **Automatic sequences satisfy $1$-indexed Condition $(*)_w$**: for `2 ≤ k`, every
$k$-automatic sequence `a : ℕ → Δ` admits an exponent `w > 1` and $1$-indexed word sequences
`U, V : {n : ℕ // 1 ≤ n} → List Δ` witnessing Condition $(*)_w$. -/
theorem exists_one_le_stammering_of_isAutomatic {k : ℕ} [NeZero k] {a : ℕ → Δ}
    (hk : 2 ≤ k) (ha : IsAutomatic k a) :
    ∃ w > (1 : ℝ), ∃ U V : {n : ℕ // 1 ≤ n} → List Δ,
      (∀ n, V n ≠ []) ∧
      StrictMono (fun n ↦ (V n).length) ∧
      BddAbove (Set.range fun n ↦ ((U n).length : ℝ) / ((V n).length : ℝ)) ∧
      ∀ n, IsWordPrefix (U n ++ (V n).rpow w) a :=
  isStammering_iff_exists_one_le.mp (ha.isStammering hk)

end StammeringOneIndexed

/-! ### $r$-dimensional automatic arrays and leading-zero-padded multidimensional digits -/

section MultiDigitsNonemptyRev

/-- The nonempty most-significant-digit-first, leading-zero-padded base-`k` digit word
`(n)_{k_1, …, k_r}` of a tuple `n : ι → ℕ`, obtained by reversing `Nat.multiDigitsNonempty k n` so
that `0` is represented by `[0]` and shorter coordinate expansions are padded on the left with
leading zeros. -/
def multiDigitsNonemptyRev {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] (n : ι → ℕ) :
    List (∀ i, Fin (k i)) :=
  (Nat.multiDigitsNonempty k n).reverse

/-- Definitional unfolding of `multiDigitsNonemptyRev`. -/
theorem multiDigitsNonemptyRev_def {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) :
    multiDigitsNonemptyRev k n = (Nat.multiDigitsNonempty k n).reverse :=
  (rfl)

/-- Reversing `multiDigitsNonemptyRev k n` recovers `Nat.multiDigitsNonempty k n`. -/
@[simp, grind =]
theorem reverse_multiDigitsNonemptyRev {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) :
    (multiDigitsNonemptyRev k n).reverse = Nat.multiDigitsNonempty k n :=
  List.reverse_reverse _

/-- The length of `multiDigitsNonemptyRev k n` is `max 1 (Nat.multiDigitsLen k n)`. -/
@[simp, grind =]
theorem length_multiDigitsNonemptyRev {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) :
    (multiDigitsNonemptyRev k n).length = max 1 (Nat.multiDigitsLen k n) := by
  simp [multiDigitsNonemptyRev_def]

/-- Under `multiDigitsNonemptyRev`, the zero tuple `0` is represented by `[0]`. -/
@[simp]
theorem multiDigitsNonemptyRev_zero {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)] :
    multiDigitsNonemptyRev k 0 = [0] := by
  simp [multiDigitsNonemptyRev_def]

/-- For every nonzero tuple `n ≠ 0`, `multiDigitsNonemptyRev k n` coincides with
`Nat.multiDigitsRev k n`. -/
theorem multiDigitsNonemptyRev_of_ne_zero {ι : Type*} [Fintype ι] {k : ι → ℕ} [∀ i, NeZero (k i)]
    {n : ι → ℕ} (hn : n ≠ 0) :
    multiDigitsNonemptyRev k n = Nat.multiDigitsRev k n := by
  rw [multiDigitsNonemptyRev_def, Nat.multiDigitsRev_def, Nat.multiDigitsNonempty_of_ne_zero hn]

/-- Projecting `multiDigitsNonemptyRev k n` onto coordinate `i` yields the reversed
(most-significant-digit-first) base-`k i` expansion of `n i` padded on the left with
`max 1 (Nat.multiDigitsLen k n) - (Nat.digits (k i) (n i)).length` leading zeros. -/
@[simp]
theorem map_coord_multiDigitsNonemptyRev {ι : Type*} [Fintype ι] (k : ι → ℕ) [∀ i, NeZero (k i)]
    (n : ι → ℕ) (i : ι) :
    (multiDigitsNonemptyRev k n).map (· i) =
      List.replicate (max 1 (Nat.multiDigitsLen k n) - (Nat.digits (k i) (n i)).length) 0 ++
        ((Nat.digits (k i) (n i)).map (Fin.ofNat (k i))).reverse := by
  rw [multiDigitsNonemptyRev_def, List.map_reverse, Nat.map_coord_multiDigitsNonempty,
    List.reverse_append, List.reverse_replicate]

/-- When `2 ≤ k i` for every coordinate `i`, reversing `multiDigitsNonemptyRev k n` and
evaluating via `Nat.ofMultiDigits k` recovers `n`. -/
@[grind =]
theorem ofMultiDigits_reverse_multiDigitsNonemptyRev {ι : Type*} [Fintype ι] {k : ι → ℕ}
    [∀ i, NeZero (k i)] (hk : ∀ i, 2 ≤ k i) (n : ι → ℕ) :
    Nat.ofMultiDigits k (multiDigitsNonemptyRev k n).reverse = n := by
  rw [reverse_multiDigitsNonemptyRev, Nat.ofMultiDigits_multiDigitsNonempty hk]

end MultiDigitsNonemptyRev

section MultiArrayPrelims

/-- When `2 ≤ k i` for every coordinate `i`, `AutomaticSequence.IsMultiAutomatic k c` is equivalent
to computation by a finite-state `[k_1, …, k_r]`-DFAO on the nonempty leading-zero-padded
most-significant-digit-first words `multiDigitsNonemptyRev k n`. -/
theorem isMultiAutomatic_iff_exists_dfao_multiDigitsNonemptyRev {ι : Type*} [Fintype ι]
    {k : ι → ℕ} [∀ i, NeZero (k i)] {Δ : Type*} {c : (ι → ℕ) → Δ} (hk : ∀ i, 2 ≤ k i) :
    IsMultiAutomatic k c ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFAO (∀ i, Fin (k i)) σ Δ),
        ∀ n, c n = M.output (M.eval (multiDigitsNonemptyRev k n)) := by
  rw [isMultiAutomatic_iff_exists_dfao_multiDigitsNonempty hk]
  constructor
  · rintro ⟨σ, _, M, hM⟩
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (σ → Set.range M.output)
    refine ⟨Fin m, inferInstance, DFAO.reindex e M.reverse, fun n ↦ ?_⟩
    simpa [multiDigitsNonemptyRev_def] using hM n
  · rintro ⟨σ, _, M, hM⟩
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (σ → Set.range M.output)
    refine ⟨Fin m, inferInstance, DFAO.reindex e M.reverse, fun n ↦ ?_⟩
    simpa [multiDigitsNonemptyRev_def] using hM n

/-- **Product DFAO synthesis on leading-zero-padded expansions**: if for each coordinate `i : ι` an
automaton `M i : DFAO (Fin (k i)) (Q i) (Δ i)` fixes its start state on digit `0` and computes
`a i m` on the reversed base-`k i` digits of `m`, then `(DFAO.pi M).mapOutput f` computes
`f (fun i ↦ a i (n i))` on `multiDigitsNonemptyRev k n` for every `n : ι → ℕ`. -/
theorem output_eval_pi_mapOutput_multiDigitsNonemptyRev {ι : Type*} [Fintype ι]
    {k : ι → ℕ} [∀ i, NeZero (k i)] {Q Δ : ι → Type*} {Γ : Type*}
    (M : ∀ i, DFAO (Fin (k i)) (Q i) (Δ i)) (h0 : ∀ i, (M i).step (M i).start 0 = (M i).start)
    {a : ∀ i, ℕ → Δ i}
    (ha : ∀ i m,
      a i m = (M i).output ((M i).eval (((Nat.digits (k i) m).map (Fin.ofNat (k i))).reverse)))
    (f : (∀ i, Δ i) → Γ) (n : ι → ℕ) :
    ((DFAO.pi M).mapOutput f).output
        (((DFAO.pi M).mapOutput f).eval (multiDigitsNonemptyRev k n)) =
      f (fun i ↦ a i (n i)) := by
  rw [DFAO.mapOutput_output, DFAO.eval_mapOutput]
  congr 1
  funext i
  rw [DFAO.pi_output, DFAO.eval_pi, map_coord_multiDigitsNonemptyRev,
    (M i).eval_replicate_append_of_step_start_eq (h0 i), ← ha i (n i)]

/-- **$r$-dimensional coordinate synthesis**: if `2 ≤ k i` and `a i : ℕ → Δ i` is
`(k i)`-automatic for every `i : Fin r`, then for any combining map `f : (∀ i, Δ i) → Γ`, the
$r$-dimensional array `n ↦ f (fun i ↦ a i (n i))` is `[k_1, …, k_r]`-automatic
(`AutomaticSequence.IsMultiAutomatic k`). -/
theorem isMultiAutomatic_fin_of_coord_isAutomatic {r : ℕ} {k : Fin r → ℕ} [∀ i, NeZero (k i)]
    {Δ : Fin r → Type*} {Γ : Type*} {a : ∀ i, ℕ → Δ i}
    (hk : ∀ i, 2 ≤ k i) (ha : ∀ i, IsAutomatic (k i) (a i)) (f : (∀ i, Δ i) → Γ) :
    IsMultiAutomatic k (fun n : Fin r → ℕ ↦ f (fun i ↦ a i (n i))) :=
  IsMultiAutomatic.of_coord_isAutomatic hk ha f

/-- Every multidimensional `k`-automatic integer array `c : (ι → ℕ) → ℤ` has uniformly bounded
absolute values (`∃ M : ℕ, ∀ n, |c n| ≤ (M : ℤ)`). -/
theorem exists_abs_le_of_int {ι : Type*} [Fintype ι] {k : ι → ℕ}
    [∀ i, NeZero (k i)] {c : (ι → ℕ) → ℤ} (hc : IsMultiAutomatic k c) :
    ∃ M : ℕ, ∀ n : ι → ℕ, |c n| ≤ (M : ℤ) := by
  classical
  let s : Finset ℕ := hc.finite_range.toFinset.image Int.natAbs
  refine ⟨s.sup id, fun n ↦ ?_⟩
  have hmem : (c n).natAbs ∈ s :=
    Finset.mem_image.mpr ⟨c n, hc.finite_range.mem_toFinset.mpr (Set.mem_range_self n), rfl⟩
  have hle : (c n).natAbs ≤ s.sup id := Finset.le_sup (f := id) hmem
  exact (Int.abs_eq_natAbs (c n)).trans_le (Int.ofNat_le.mpr hle)

end MultiArrayPrelims

/-! ### Non-vacuity and sharpness checks -/

/-- Nonconstant periodic word witness: `listOmega ([0, 1] : List ℕ)` alternates between `0` and `1`
and begins with `[0, 1, 0, 1]`. -/
example :
    let hne : ([0, 1] : List ℕ) ≠ [] := List.cons_ne_nil 0 [1]
    listOmega ([0, 1] : List ℕ) hne 0 = 0 ∧
      listOmega ([0, 1] : List ℕ) hne 1 = 1 ∧
      IsWordPrefix [0, 1, 0, 1] (listOmega ([0, 1] : List ℕ) hne) :=
  ⟨rfl, rfl, isWordPrefix_replicate_listOmega (List.cons_ne_nil 0 [1]) 2⟩

/-- Positive and negative `closedKernel` witnesses: the parity sequence has finite inclusive
`2`-kernel, whereas the identity sequence has infinite inclusive `2`-kernel. -/
example :
    (closedKernel 2 fun n : ℕ ↦ n % 2).Finite ∧ ¬ (closedKernel 2 (id : ℕ → ℕ)).Finite := by
  refine ⟨(isAutomatic_iff_finite_closedKernel (by decide)).mp ?_, fun h ↦ ?_⟩
  · exact isAutomatic_of_eventually_periodic (N := 0) (p := 2) (by decide)
      fun n _ ↦ Nat.add_mod_right n 2
  · have ha : IsAutomatic 2 (id : ℕ → ℕ) :=
      (isAutomatic_iff_finite_closedKernel (by decide)).mpr h
    exact not_isStammering_id (ha.isStammering (by decide))

/-- Mixed-base `2`-dimensional integer array witness: combining a `2`-automatic and a `3`-automatic
integer sequence produces a `[2, 3]`-automatic integer array with uniformly bounded absolute
values. -/
example :
    let k : Fin 2 → ℕ := fun i ↦ (i : ℕ) + 2
    let c : (Fin 2 → ℕ) → ℤ := fun n ↦ 2 * ((n 0 % 2 : ℕ) : ℤ) - ((n 1 % 3 : ℕ) : ℤ)
    IsMultiAutomatic k c ∧ ∃ M : ℕ, ∀ n, |c n| ≤ (M : ℤ) := by
  have hc :
      IsMultiAutomatic (fun i : Fin 2 ↦ (i : ℕ) + 2)
        (fun n : Fin 2 → ℕ ↦ 2 * ((n 0 % 2 : ℕ) : ℤ) - ((n 1 % 3 : ℕ) : ℤ)) := by
    refine isMultiAutomatic_fin_of_coord_isAutomatic (r := 2) (Δ := fun _ ↦ ℤ)
      (a := fun i m ↦ ((m % ((i : ℕ) + 2) : ℕ) : ℤ))
      (fun _ ↦ Nat.le_add_left 2 _) ?_ (fun g ↦ 2 * g 0 - g 1)
    intro i
    exact (isAutomatic_of_eventually_periodic (N := 0) (p := (i : ℕ) + 2) (Nat.succ_pos _)
      fun m _ ↦ Nat.add_mod_right m ((i : ℕ) + 2)).map Nat.cast
  exact ⟨hc, exists_abs_le_of_int hc⟩

end Papers.arxiv_2604_12468
