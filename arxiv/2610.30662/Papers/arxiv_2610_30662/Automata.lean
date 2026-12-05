module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kharlampovich, Alina Vdovina, "Aleshin
   graphs are expanders", arXiv:2610.30662, https://arxiv.org/abs/2610.30662. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# The Aleshin and Bellaterra Automata and Their Tree Automorphisms

This module defines the Aleshin and Bellaterra three-state invertible Mealy automata over the
binary alphabet `Fin 2`, their rooted binary tree automorphisms in `TreeAut (Fin 2)`, their
generated automaton groups, the bit-complementation automorphism $\delta$, and the level-$n$
permutations on $V_n = \{0, 1\}^n$.

## Main declarations

- **Automaton states and Mealy automata**:
  `AutomatonState`, `aleshinAutomaton`, `bellaterraAutomaton`, `bellPaperAutomaton`.
- **Tree automorphisms and automaton groups**:
  `aleshinAut`, `aleshinA`, `aleshinB`, `aleshinC`, `aleshinGroup`,
  `bellaterraAut`, `bellaterraA`, `bellaterraB`, `bellaterraC`, `bellaterraGroup`,
  `bellPaperAut`, `bitComplement`.
- **Algebraic and comparison identities on $X^*$ and $V_n$**:
  `bellaterraAut_sq`, `bitComplement_sq`, `aleshinAut_eq_bitComplement_mul_bellaterraAut`,
  `bellaterraAut_mul_bellaterraAut`, `bellPaperAut_eq_conj`, `WordVec`, `aleshinLevelPerm`,
  `bellaterraLevelPerm`, `bellPaperLevelPerm`, `bitComplementLevelPerm`,
  `aleshinLevelPerm_eq_bitComplement_mul_bellaterraLevelPerm`.

## Source correspondence

Corresponds to `aleshin_graphs_are_expanders.tex`
(`arXiv:2610.30662`):
- `\eqref{eq:aleshin}`: `aleshinAutomaton`, `aleshinAut`, `aleshinA`, `aleshinB`, `aleshinC`,
  `aleshinGroup`.
- `\eqref{eq:bellaterra}`: `bellaterraAutomaton`, `bellaterraAut`, `bellaterraA`, `bellaterraB`,
  `bellaterraC`, `bellaterraGroup`, `bellaterraAut_sq`.
- `\ref{lem:comparison}` (`\eqref{eq:states}`):
  `aleshinAut_eq_bitComplement_mul_bellaterraAut`,
  `aleshinLevelPerm_eq_bitComplement_mul_bellaterraLevelPerm`.
- `\ref{cmp:singular}` (`\eqref{cmp:products}`):
  `bellaterraAut_mul_bellaterraAut`, `bellaterraLevelPerm_mul_bellaterraLevelPerm`.
- `\ref{thm:bellaterra}` (conjugation with `\cite{Bell}`):
  `bellPaperAutomaton`, `bellPaperAut`, `bellPaperAut_eq_conj`, `bellPaperLevelPerm_eq_conj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

open TreeAut

/-! ### 1. Automaton States and Invertible Mealy Automata -/

/-- The three states $\{a, b, c\}$ indexing both the Aleshin and Bellaterra Mealy automata. -/
inductive AutomatonState : Type
  | a
  | b
  | c
  deriving DecidableEq

namespace AutomatonState

/-- Equivalence between `AutomatonState` and `Fin 3`. -/
def finThreeEquiv : AutomatonState ≃ Fin 3 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
  invFun
    | 0 => .a
    | 1 => .b
    | 2 => .c
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `AutomatonState` transported from `Fin 3`. -/
instance instFintype : Fintype AutomatonState :=
  Fintype.ofEquiv (Fin 3) finThreeEquiv.symm

/-- The state set `AutomatonState` has cardinality `3`. -/
@[simp]
theorem card_eq : Fintype.card AutomatonState = 3 := by
  rw [Fintype.card_congr finThreeEquiv, Fintype.card_fin]

end AutomatonState

/-- The first-letter transposition $\sigma = (0\ 1) \in \mathrm{Sym}(\mathrm{Fin}\ 2)$. -/
def bitSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Definitional unfolding of `bitSwap`. -/
theorem bitSwap_def : bitSwap = Equiv.swap 0 1 := rfl

/-- Applying `bitSwap` twice returns the identity permutation. -/
@[simp]
theorem bitSwap_sq : bitSwap ^ 2 = 1 := by
  ext x
  fin_cases x <;> rfl

/-- Evaluation of `bitSwap` at `0`. -/
@[simp]
theorem bitSwap_zero : bitSwap 0 = 1 := rfl

/-- Evaluation of `bitSwap` at `1`. -/
@[simp]
theorem bitSwap_one : bitSwap 1 = 0 := rfl

/-- The Aleshin three-state binary Mealy automaton (`\eqref{eq:aleshin}`):
$a = (c, b)\sigma$, $b = (b, c)\sigma$, $c = (a, a)$. -/
def aleshinAutomaton : MealyAutomaton AutomatonState (Fin 2) where
  output
    | .a => bitSwap
    | .b => bitSwap
    | .c => 1
  step
    | .a, 0 => .c
    | .a, 1 => .b
    | .b, 0 => .b
    | .b, 1 => .c
    | .c, _ => .a

/-- Output permutation of `aleshinAutomaton` at state `s`. -/
theorem aleshinAutomaton_output_def (s : AutomatonState) :
    aleshinAutomaton.output s =
      match s with
      | .a => bitSwap
      | .b => bitSwap
      | .c => 1 := by
  cases s <;> rfl

/-- Transition state of `aleshinAutomaton` on `(s, x)`. -/
theorem aleshinAutomaton_step_def (s : AutomatonState) (x : Fin 2) :
    aleshinAutomaton.step s x =
      match s, x with
      | .a, 0 => .c
      | .a, 1 => .b
      | .b, 0 => .b
      | .b, 1 => .c
      | .c, _ => .a := by
  cases s <;> fin_cases x <;> rfl

/-- The Bellaterra three-state binary Mealy automaton (`\eqref{eq:bellaterra}`):
$\beta_a = (\beta_c, \beta_b)$, $\beta_b = (\beta_b, \beta_c)$,
$\beta_c = (\beta_a, \beta_a)\sigma$. -/
def bellaterraAutomaton : MealyAutomaton AutomatonState (Fin 2) where
  output
    | .a => 1
    | .b => 1
    | .c => bitSwap
  step
    | .a, 0 => .c
    | .a, 1 => .b
    | .b, 0 => .b
    | .b, 1 => .c
    | .c, _ => .a

/-- The conjugated Bellaterra Mealy automaton from `\cite{Bell}` (`\gamma_a, \gamma_b, \gamma_c`):
$\gamma_a = (\gamma_b, \gamma_c)$, $\gamma_b = (\gamma_c, \gamma_b)$,
$\gamma_c = (\gamma_a, \gamma_a)\sigma$. -/
def bellPaperAutomaton : MealyAutomaton AutomatonState (Fin 2) where
  output
    | .a => 1
    | .b => 1
    | .c => bitSwap
  step
    | .a, 0 => .b
    | .a, 1 => .c
    | .b, 0 => .c
    | .b, 1 => .b
    | .c, _ => .a

/-! ### 2. Rooted Binary Tree Automorphisms and Automaton Groups -/

/-- The rooted binary tree automorphism in `TreeAut (Fin 2)` for Aleshin state `s`. -/
def aleshinAut (s : AutomatonState) : TreeAut (Fin 2) :=
  aleshinAutomaton.toTreeAut s

/-- The Aleshin generator $a \in \mathrm{Aut}(\{0, 1\}^*)$. -/
def aleshinA : TreeAut (Fin 2) := aleshinAut .a

/-- The Aleshin generator $b \in \mathrm{Aut}(\{0, 1\}^*)$. -/
def aleshinB : TreeAut (Fin 2) := aleshinAut .b

/-- The Aleshin generator $c \in \mathrm{Aut}(\{0, 1\}^*)$. -/
def aleshinC : TreeAut (Fin 2) := aleshinAut .c

/-- The Aleshin group $\mathcal{A} = \langle a, b, c \rangle \le \mathrm{Aut}(\{0, 1\}^*)$. -/
def aleshinGroup : Subgroup (TreeAut (Fin 2)) :=
  aleshinAutomaton.automatonGroup

/-- The rooted binary tree automorphism in `TreeAut (Fin 2)` for Bellaterra state `s`. -/
def bellaterraAut (s : AutomatonState) : TreeAut (Fin 2) :=
  bellaterraAutomaton.toTreeAut s

/-- The Bellaterra generator $\beta_a \in \mathrm{Aut}(\{0, 1\}^*)$. -/
def bellaterraA : TreeAut (Fin 2) := bellaterraAut .a

/-- The Bellaterra generator $\beta_b \in \mathrm{Aut}(\{0, 1\}^*)$. -/
def bellaterraB : TreeAut (Fin 2) := bellaterraAut .b

/-- The Bellaterra generator $\beta_c \in \mathrm{Aut}(\{0, 1\}^*)$. -/
def bellaterraC : TreeAut (Fin 2) := bellaterraAut .c

/-- The Bellaterra group $\mathcal{B} = \langle \beta_a, \beta_b, \beta_c \rangle \le
\mathrm{Aut}(\{0, 1\}^*)$. -/
def bellaterraGroup : Subgroup (TreeAut (Fin 2)) :=
  bellaterraAutomaton.automatonGroup

/-- The rooted binary tree automorphism in `TreeAut (Fin 2)` for `\cite{Bell}` state `s`. -/
def bellPaperAut (s : AutomatonState) : TreeAut (Fin 2) :=
  bellPaperAutomaton.toTreeAut s

/-- The global bit-complementation automorphism $\delta \in \mathrm{Aut}(\{0, 1\}^*)$ flipping
every letter $0 \leftrightarrow 1$ of a binary word. -/
def bitComplement : TreeAut (Fin 2) :=
  (⟨fun _ : Unit ↦ bitSwap, fun _ _ ↦ ()⟩ : MealyAutomaton Unit (Fin 2)).toTreeAut ()

/-- Action of `bitComplement` on a non-empty word `x :: w`. -/
@[simp]
theorem bitComplement_cons (x : Fin 2) (w : List (Fin 2)) :
    bitComplement (x :: w) = bitSwap x :: bitComplement w := rfl

/-- Global bit-complementation is an involution: $\delta^2 = 1$ in `TreeAut (Fin 2)`. -/
@[simp]
theorem bitComplement_sq : bitComplement ^ 2 = 1 := by
  ext1 w
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [sq, TreeAut.mul_apply, TreeAut.one_apply] at ih ⊢
    rw [bitComplement_cons, bitComplement_cons, ih]
    fin_cases x <;> rfl

/-- Inverse of `bitComplement` equals itself: $\delta^{-1} = \delta$. -/
@[simp]
theorem bitComplement_inv : bitComplement⁻¹ = bitComplement := by
  rw [inv_eq_iff_mul_eq_one, ← sq, bitComplement_sq]

/-- Right-cancellation form $\delta(\delta(w)) = w$ of `bitComplement_sq`. -/
@[simp]
theorem bitComplement_apply_bitComplement (w : List (Fin 2)) :
    bitComplement (bitComplement w) = w := by
  have h := DFunLike.congr_fun bitComplement_sq w
  simpa [sq] using h

/-- Worked word evaluation $a(010) = 111$ from Section 1.2. -/
theorem aleshinA_eval_010 : aleshinA [0, 1, 0] = [1, 1, 1] := rfl

/-- Worked word evaluation $\beta_a(010) = 000$ from Section 1.2. -/
theorem bellaterraA_eval_010 : bellaterraA [0, 1, 0] = [0, 0, 0] := rfl

/-- Worked word evaluation $a(0010) = 1001$ from Section 2. -/
theorem aleshinA_eval_0010 : aleshinA [0, 0, 1, 0] = [1, 0, 0, 1] := rfl

/-- Worked word evaluation $\beta_a(0010) = 0110$ from Section 2. -/
theorem bellaterraA_eval_0010 : bellaterraA [0, 0, 1, 0] = [0, 1, 1, 0] := rfl

/-! ### 3. Involution, Comparison, Product, and Conjugation Identities on $X^*$ -/

/-- Every Bellaterra generator is an involution: $\beta_s^2 = 1$ in `TreeAut (Fin 2)`. -/
@[simp]
theorem bellaterraAut_sq (s : AutomatonState) : bellaterraAut s ^ 2 = 1 := by
  ext1 w
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [sq, TreeAut.mul_apply, bellaterraAut, MealyAutomaton.toTreeAut_cons,
      MealyAutomaton.toTreeAut_cons, TreeAut.one_apply]
    cases s <;> fin_cases x <;> exact congrArg (List.cons _) (ih _)

/-- Inverse of a Bellaterra generator equals itself: $\beta_s^{-1} = \beta_s$. -/
@[simp]
theorem bellaterraAut_inv (s : AutomatonState) : (bellaterraAut s)⁻¹ = bellaterraAut s := by
  rw [inv_eq_iff_mul_eq_one, ← sq, bellaterraAut_sq]

/-- Comparison of Aleshin and Bellaterra generators on $X^*$: $s = \delta \beta_s$
(`\eqref{eq:states}`). -/
theorem aleshinAut_eq_bitComplement_mul_bellaterraAut (s : AutomatonState) :
    aleshinAut s = bitComplement * bellaterraAut s := by
  ext1 w
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [TreeAut.mul_apply, aleshinAut, bellaterraAut, MealyAutomaton.toTreeAut_cons,
      MealyAutomaton.toTreeAut_cons, bitComplement_cons]
    cases s <;> fin_cases x <;> exact congrArg (List.cons _) (ih _)

/-- Product identity `\eqref{cmp:products}` on $X^*$: $\beta_s \beta_t = s^{-1} t$ for all
$s, t \in \{a, b, c\}$. -/
theorem bellaterraAut_mul_bellaterraAut (s t : AutomatonState) :
    bellaterraAut s * bellaterraAut t = (aleshinAut s)⁻¹ * aleshinAut t := by
  rw [aleshinAut_eq_bitComplement_mul_bellaterraAut s,
    aleshinAut_eq_bitComplement_mul_bellaterraAut t,
    mul_inv_rev, bellaterraAut_inv, bitComplement_inv, mul_assoc, ← mul_assoc bitComplement,
    ← sq, bitComplement_sq, one_mul]

/-- Conjugation relation between the Bellaterra generators $\beta_s$ and the `\cite{Bell}`
generators $\gamma_s$: $\gamma_s = \delta \beta_s \delta$. -/
theorem bellPaperAut_eq_conj (s : AutomatonState) :
    bellPaperAut s = bitComplement * bellaterraAut s * bitComplement := by
  ext1 w
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    simp only [TreeAut.mul_apply, bellPaperAut, bellaterraAut, MealyAutomaton.toTreeAut_cons,
      bitComplement_cons]
    cases s <;> fin_cases x <;> exact congrArg (List.cons _) (ih _)

/-! ### 4. Finite-Level Permutations on $V_n = \{0, 1\}^n$ -/

/-- The vertex set $V_n = \{0, 1\}^n$ at level $n$ of the rooted binary tree. -/
abbrev WordVec (n : ℕ) : Type := List.Vector (Fin 2) n

/-- Definitional unfolding of `WordVec n`. -/
theorem WordVec_def (n : ℕ) : WordVec n = List.Vector (Fin 2) n := rfl

/-- Level-$n$ permutation of $V_n$ induced by Aleshin state `s`. -/
def aleshinLevelPerm (n : ℕ) (s : AutomatonState) : Equiv.Perm (WordVec n) :=
  TreeAut.levelHom n (aleshinAut s)

/-- Level-$n$ permutation of $V_n$ induced by Bellaterra state `s`. -/
def bellaterraLevelPerm (n : ℕ) (s : AutomatonState) : Equiv.Perm (WordVec n) :=
  TreeAut.levelHom n (bellaterraAut s)

/-- Level-$n$ permutation of $V_n$ induced by `\cite{Bell}` state `s`. -/
def bellPaperLevelPerm (n : ℕ) (s : AutomatonState) : Equiv.Perm (WordVec n) :=
  TreeAut.levelHom n (bellPaperAut s)

/-- Level-$n$ bit-complementation permutation $\delta_n$ on $V_n$. -/
def bitComplementLevelPerm (n : ℕ) : Equiv.Perm (WordVec n) :=
  TreeAut.levelHom n bitComplement

/-- Every Bellaterra level-$n$ permutation is an involution: $\beta_{s, n}^2 = 1$. -/
@[simp]
theorem bellaterraLevelPerm_sq (n : ℕ) (s : AutomatonState) :
    bellaterraLevelPerm n s ^ 2 = 1 := by
  rw [bellaterraLevelPerm, ← map_pow, bellaterraAut_sq, map_one]

/-- Inverse of a Bellaterra level-$n$ permutation equals itself. -/
@[simp]
theorem bellaterraLevelPerm_inv (n : ℕ) (s : AutomatonState) :
    (bellaterraLevelPerm n s)⁻¹ = bellaterraLevelPerm n s := by
  rw [bellaterraLevelPerm, ← map_inv, bellaterraAut_inv]

/-- Level-$n$ bit-complementation is an involution: $\delta_n^2 = 1$. -/
@[simp]
theorem bitComplementLevelPerm_sq (n : ℕ) :
    bitComplementLevelPerm n ^ 2 = 1 := by
  rw [bitComplementLevelPerm, ← map_pow, bitComplement_sq, map_one]

/-- Inverse of $\delta_n$ equals $\delta_n$. -/
@[simp]
theorem bitComplementLevelPerm_inv (n : ℕ) :
    (bitComplementLevelPerm n)⁻¹ = bitComplementLevelPerm n := by
  rw [bitComplementLevelPerm, ← map_inv, bitComplement_inv]

/-- Level-$n$ state comparison (`\ref{lem:comparison}`, `\eqref{eq:states}`):
$s = \delta_n \beta_s$ on $V_n$. -/
theorem aleshinLevelPerm_eq_bitComplement_mul_bellaterraLevelPerm
    (n : ℕ) (s : AutomatonState) :
    aleshinLevelPerm n s = bitComplementLevelPerm n * bellaterraLevelPerm n s := by
  rw [aleshinLevelPerm, bitComplementLevelPerm, bellaterraLevelPerm, ← map_mul,
    aleshinAut_eq_bitComplement_mul_bellaterraAut]

/-- Level-$n$ product identity (`\ref{cmp:singular}`, `\eqref{cmp:products}`):
$\beta_s \beta_t = s^{-1} t$ on $V_n$. -/
theorem bellaterraLevelPerm_mul_bellaterraLevelPerm
    (n : ℕ) (s t : AutomatonState) :
    bellaterraLevelPerm n s * bellaterraLevelPerm n t =
      (aleshinLevelPerm n s)⁻¹ * aleshinLevelPerm n t := by
  rw [bellaterraLevelPerm, bellaterraLevelPerm, aleshinLevelPerm, aleshinLevelPerm,
    ← map_mul, ← map_inv, ← map_mul, bellaterraAut_mul_bellaterraAut]

/-- Level-$n$ conjugation between $\beta_s$ and $\gamma_s$:
$\gamma_s = \delta_n \beta_s \delta_n$ on $V_n$. -/
theorem bellPaperLevelPerm_eq_conj (n : ℕ) (s : AutomatonState) :
    bellPaperLevelPerm n s =
      bitComplementLevelPerm n * bellaterraLevelPerm n s * bitComplementLevelPerm n := by
  rw [bellPaperLevelPerm, bitComplementLevelPerm, bellaterraLevelPerm, ← map_mul, ← map_mul,
    bellPaperAut_eq_conj]

end Papers.arxiv_2610_30662
