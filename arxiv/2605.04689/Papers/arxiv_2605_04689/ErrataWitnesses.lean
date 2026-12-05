module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, David Pym, Eike Ritter, Edmund
   Robinson, "Continuations and Completeness in Proof-theoretic Semantics", arXiv:2605.04689,
   https://arxiv.org/abs/2605.04689. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04689.ContinuationsCPS

/-!
# Errata Witnesses for the Informal Typing Remark in Section 5

This module proves concrete type-separation counterexamples on `SimpleTy` and `StlcTerm` for the
informal typing remark on lines 841–843 of Section 5 (`sec:Continuations`) of
`main.tex` (`arXiv:2605.04689`) inside
`namespace Papers.«arxiv-2605.04689»`:

In Plotkin's call-by-value CPS transform `StlcTerm.cps R`, a term of type `A → B` translates to the
computation type `SimpleTy.cpsCompTy R (.arr A B) = ((A^* → (B^* → R) → R) → R) → R`, whereas
`A^* → (B^* → R) → R` is the **value** type translation `SimpleTy.cpsValueTy R (.arr A B)` of the
underlying lambda body $\lambda x.\, \db{e'}$.

## Main declarations

- `SimpleTy.size`, `simpleTy_size_cpsValueTy_lt_cpsCompTy`: structural size inequality showing
  `cpsCompTy R τ` is strictly larger than `cpsValueTy R τ`.
- `cpsCompTy_ne_cpsValueTy`, `cpsCompTy_arr_ne_source_remark`: proof that for every `R A B`,
  `cpsCompTy R (.arr A B) ≠ SimpleTy.arr A (SimpleTy.arr (SimpleTy.arr B R) R)`.
- `cps_idTerm_type_witness`: concrete `StlcTerm` typing witness distinguishing the computation type
  of $\db{\lambda x.\, x}$ from the value type $A \to (A \to R) \to R$.

## Source correspondence

- `main.tex` (`\label{sec:Continuations}`, lines 841–843):
  - Formalization note on value vs. computation CPS types: `cpsCompTy_arr_ne_source_remark`,
    `cps_idTerm_type_witness` (see `README.md#formalization-notes`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2605_04689

section ErrataWitnesses

/-- Structural node count of a simple type `SimpleTy P`. -/
def SimpleTy.size {P : Type u} : SimpleTy P → Nat
  | .base _ => 1
  | .arr A B => A.size + B.size + 1

@[simp, grind =] lemma SimpleTy.size_base {P : Type u} (p : P) :
    (SimpleTy.base p).size = 1 := rfl

@[simp, grind =] lemma SimpleTy.size_arr {P : Type u} (A B : SimpleTy P) :
    (SimpleTy.arr A B).size = A.size + B.size + 1 := rfl

/-- For every answer type `R` and type `τ`, the CBV computation type
`SimpleTy.cpsCompTy R τ = (τ^* → R) → R` has strictly greater syntactic size than the value type
`SimpleTy.cpsValueTy R τ`. -/
theorem simpleTy_size_cpsValueTy_lt_cpsCompTy {P : Type u} (R τ : SimpleTy P) :
    (SimpleTy.cpsValueTy R τ).size < (SimpleTy.cpsCompTy R τ).size := by
  rw [SimpleTy.cpsCompTy_def, SimpleTy.size_arr, SimpleTy.size_arr]
  omega

/-- For every answer type `R` and simple type `τ`, the CBV computation type `cpsCompTy R τ` is
never equal to the value type `cpsValueTy R τ`. -/
theorem cpsCompTy_ne_cpsValueTy {P : Type u} (R τ : SimpleTy P) :
    SimpleTy.cpsCompTy R τ ≠ SimpleTy.cpsValueTy R τ := by
  intro heq
  have hlt := simpleTy_size_cpsValueTy_lt_cpsCompTy R τ
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-- **Discrepancy witness for Section 5 (lines 841–843 of `main.tex`)**:
for any simple types `A B R : SimpleTy P`, the CPS computation type of `f : A → B`,
`cpsCompTy R (.arr A B) = ((A^* → (B^* → R) → R) → R) → R`, is never equal to the value-level
arrow type `A → (B → R) → R` stated for $\db{f}$ on line 843. -/
theorem cpsCompTy_arr_ne_source_remark {P : Type u} (R A B : SimpleTy P) :
    SimpleTy.cpsCompTy R (.arr A B) ≠ SimpleTy.arr A (SimpleTy.arr (SimpleTy.arr B R) R) := by
  intro heq
  rw [SimpleTy.cpsCompTy_def, SimpleTy.cpsValueTy_arr] at heq
  have hdom : SimpleTy.arr
      (SimpleTy.arr (SimpleTy.cpsValueTy R A)
        (SimpleTy.arr (SimpleTy.arr (SimpleTy.cpsValueTy R B) R) R)) R = A :=
    (SimpleTy.arr.inj heq).1
  have hsize : (SimpleTy.arr
      (SimpleTy.arr (SimpleTy.cpsValueTy R A)
        (SimpleTy.arr (SimpleTy.arr (SimpleTy.cpsValueTy R B) R) R)) R).size = A.size :=
    congrArg SimpleTy.size hdom
  have hle : ∀ T : SimpleTy P, T.size ≤ (SimpleTy.cpsValueTy R T).size := by
    intro T
    induction T with
    | base _ => simp
    | arr X Y ihX ihY =>
      simp only [SimpleTy.size_arr, SimpleTy.cpsValueTy_arr]
      omega
  have hleA := hle A
  simp only [SimpleTy.size_arr] at hsize
  omega

/-- Concrete `StlcTerm` witness (`P = Nat`, base type `A = .base 0`, answer type `R = .base 1`):
the CPS transform of the identity function `idTerm : StlcTerm [] (0 → 0)` is well-typed at the
computation type `((0 → (0 → 1) → 1) → 1) → 1`, which differs from `0 → (0 → 1) → 1`. -/
theorem cps_idTerm_type_witness :
    Nonempty (StlcTerm [] (SimpleTy.cpsCompTy (.base (1 : Nat)) (.arr (.base 0) (.base 0)))) ∧
      SimpleTy.cpsCompTy (.base (1 : Nat)) (.arr (.base 0) (.base 0)) ≠
        SimpleTy.arr (.base 0)
          (SimpleTy.arr (SimpleTy.arr (.base 0) (.base 1)) (.base 1)) := by
  let A : SimpleTy Nat := .base 0
  let R : SimpleTy Nat := .base 1
  let idTerm : StlcTerm [] (.arr A A) := .lam (.var .here)
  exact ⟨⟨idTerm.cps R⟩, cpsCompTy_arr_ne_source_remark R A A⟩

end ErrataWitnesses

end Papers.arxiv_2605_04689
