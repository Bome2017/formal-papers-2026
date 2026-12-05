module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Kondylidou, Jasmin Blanchette, Marijn
   J. H. Heule, "Tao's Equational Proof Challenge Accepted (Technical Report)",
   arXiv:2605.21200, https://arxiv.org/abs/2605.21200. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21200.Defs

import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.FinCases

/-!
# Equational Magma Theorems and Concrete Proof Reconstructions

This module formalizes all concrete magma equational theorems, intermediate lemmas, abstracted
lemmas, and non-vacuity witnesses appearing in Lydia Kondylidou, Jasmin Blanchette, and
Marijn J. H. Heule, *Tao's Equational Proof Challenge Accepted (Technical Report)*
(`arXiv:2605.21200`), using Mathlib's canonical magma typeclass `[Mul G]`:

- **Section 6 (`main.tex:829-1044`)**: Tao's Equational Proof Challenge `650 ==> 448`,
  exposing all nine intermediate lemmas (`tao_lemma1`–`tao_lemma9`) and Krympa's 20-step proof
  (`equation650_implies_equation448`), plus Kinyon's stronger consequence `∀ x y, x = x ◇ y`
  cited in Section 8 (`main.tex:1199-1202`), and a nontrivial model witness.
- **Section 7 (`main.tex:1144-1193`)**: The largest proof-length reduction example
  `947 ==> 3897` (151 steps reduced to 10), exposing `eq947_lemma1`–`eq947_lemma3` and
  `equation947_implies_equation3897`, plus a nontrivial non-projection model on `Fin 3`.
- **Section 5, Example 8 (`main.tex:756-800`)**: Departure lemma (1), arrival lemma (2), and the
  main implication, plus a nontrivial non-projection model on `Fin 3`.
- **Section 4, Example 6 (`main.tex:494-535`)**: Lemmas (1) and (2), abstracted lemmas (1) and (2),
  the conjecture, and the collapse theorem `example6_subsingleton` showing every model has at most
  one element.

## Main definitions

- `Equation650`, `Equation448`, `Equation947`, `Equation3897`: canonical magma law predicates.
- `Example6Axiom`, `Example6Conjecture`, `Example8Axiom`, `Example8Conjecture`.
- `LeftProjMagma`, `RightShiftFin3`, `LeftShiftFin3`: concrete non-degenerate magma models for
  joint-hypothesis non-vacuity.

## Main results

- `tao_lemma1` through `tao_lemma9`, `equation650_implies_equation448`,
  `equation650_implies_leftProjection`: Tao's Challenge `650 ==> 448` and Kinyon's strengthening.
- `eq947_lemma1` through `eq947_lemma3`, `equation947_implies_equation3897`: `947 ==> 3897`.
- `example8_lemma1`, `example8_lemma2`, `example8_theorem`: Example 8.
- `example6_lemma1`, `example6_subsingleton`, `example6_lemma2`, `example6_abstracted_lemma1`,
  `example6_abstracted_lemma2`, `example6_conjecture`: Example 6.
-/

namespace Papers.arxiv_2605_21200

local infixl:65 " ◇ " => HMul.hMul

public section

/-! ### Equational Law Predicates on Magmas (`[Mul G]`) -/

/-- Equational Theories Project Law 650: `∀ x y z, x = x ◇ (y ◇ ((z ◇ x) ◇ y))`
(Section 1, `main.tex:142-143`; Section 6, `main.tex:836`). -/
def Equation650 (G : Type*) [Mul G] : Prop :=
  ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y))

/-- Equational Theories Project Law 448: `∀ x y z, x = x ◇ (y ◇ (z ◇ (x ◇ z)))`
(Section 1, `main.tex:143-144`; Section 6, `main.tex:838`). -/
def Equation448 (G : Type*) [Mul G] : Prop :=
  ∀ x y z : G, x = x ◇ (y ◇ (z ◇ (x ◇ z)))

/-- Equational Theories Project Law 947: `∀ x y z, x = y ◇ ((z ◇ x) ◇ (y ◇ x))`
(Section 7, `main.tex:1154`). -/
def Equation947 (G : Type*) [Mul G] : Prop :=
  ∀ x y z : G, x = y ◇ ((z ◇ x) ◇ (y ◇ x))

/-- Equational Theories Project Law 3897: `∀ x y z, x ◇ x = (y ◇ (z ◇ x)) ◇ x`
(Section 7, `main.tex:1155`). -/
def Equation3897 (G : Type*) [Mul G] : Prop :=
  ∀ x y z : G, x ◇ x = (y ◇ (z ◇ x)) ◇ x

/-- Axiom of Example 6 (`main.tex:498`): `∀ x y z, x = y ◇ (x ◇ (z ◇ (z ◇ z)))`. -/
def Example6Axiom (G : Type*) [Mul G] : Prop :=
  ∀ x y z : G, x = y ◇ (x ◇ (z ◇ (z ◇ z)))

/-- Conjecture of Example 6 (`main.tex:504`): `∀ x y z, x = ((y ◇ (z ◇ y)) ◇ x) ◇ y`. -/
def Example6Conjecture (G : Type*) [Mul G] : Prop :=
  ∀ x y z : G, x = ((y ◇ (z ◇ y)) ◇ x) ◇ y

/-- Axiom of Example 8 (`main.tex:760`): `∀ x y z, x = ((x ◇ (y ◇ z)) ◇ z) ◇ z`. -/
def Example8Axiom (G : Type*) [Mul G] : Prop :=
  ∀ x y z : G, x = ((x ◇ (y ◇ z)) ◇ z) ◇ z

/-- Conjecture of Example 8 (`main.tex:762`): `∀ x y z, x = ((x ◇ y) ◇ (z ◇ x)) ◇ y`. -/
def Example8Conjecture (G : Type*) [Mul G] : Prop :=
  ∀ x y z : G, x = ((x ◇ y) ◇ (z ◇ x)) ◇ y

theorem equation650_iff (G : Type*) [Mul G] :
    Equation650 G ↔ ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)) := by
  rfl

theorem equation448_iff (G : Type*) [Mul G] :
    Equation448 G ↔ ∀ x y z : G, x = x ◇ (y ◇ (z ◇ (x ◇ z))) := by
  rfl

theorem equation947_iff (G : Type*) [Mul G] :
    Equation947 G ↔ ∀ x y z : G, x = y ◇ ((z ◇ x) ◇ (y ◇ x)) := by
  rfl

theorem equation3897_iff (G : Type*) [Mul G] :
    Equation3897 G ↔ ∀ x y z : G, x ◇ x = (y ◇ (z ◇ x)) ◇ x := by
  rfl

theorem example8Axiom_iff (G : Type*) [Mul G] :
    Example8Axiom G ↔ ∀ x y z : G, x = ((x ◇ (y ◇ z)) ◇ z) ◇ z := by
  rfl

theorem example8Conjecture_iff (G : Type*) [Mul G] :
    Example8Conjecture G ↔ ∀ x y z : G, x = ((x ◇ y) ◇ (z ◇ x)) ◇ y := by
  rfl

/-! ### Section 6: Tao's Challenge (`650 ==> 448`, 20-Step Krympa Proof) -/

/-- **Lemma 1** of Section 6 (`main.tex:880-882, 957-960`): derived in 1 Vampire superposition
step from two copies of Equation 650. -/
theorem tao_lemma1 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z w : G) :
    x ◇ ((y ◇ z) ◇ x) = (x ◇ ((y ◇ z) ◇ x)) ◇ (w ◇ (z ◇ w)) := by
  nth_rw 3 [op_law z x y]
  exact op_law (x ◇ ((y ◇ z) ◇ x)) w z

/-- **Lemma 2** of Section 6 (`main.tex:883-885, 962-966`): derived in 1 Vampire parallel
superposition step from Lemma 1. -/
theorem tao_lemma2 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z w v u : G) :
    x ◇ ((y ◇ ((z ◇ w) ◇ y)) ◇ x) =
      (x ◇ ((y ◇ ((z ◇ w) ◇ y)) ◇ x)) ◇ (v ◇ ((u ◇ (w ◇ u)) ◇ v)) := by
  nth_rw 1 2 [tao_lemma1 op_law y z w u]
  exact tao_lemma1 op_law x (y ◇ ((z ◇ w) ◇ y)) (u ◇ (w ◇ u)) v

/-- **Lemma 3** of Section 6 (`main.tex:886-888, 968-971`): derived in 1 Vampire superposition
step from Equation 650 and Lemma 1. -/
theorem tao_lemma3 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z w v : G) :
    x ◇ (y ◇ x) = (x ◇ (y ◇ x)) ◇ (z ◇ ((w ◇ ((v ◇ y) ◇ w)) ◇ z)) := by
  nth_rw 1 [tao_lemma1 op_law w v y x]
  exact op_law (x ◇ (y ◇ x)) z (w ◇ ((v ◇ y) ◇ w))

/-- **Lemma 4** of Section 6 (`main.tex:889-891, 973-976`): derived in 1 Vampire superposition
step from Lemma 1 and Lemma 3. -/
theorem tao_lemma4 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z w v : G) :
    x ◇ (y ◇ x) = (x ◇ (y ◇ x)) ◇ ((z ◇ (y ◇ z)) ◇ (w ◇ ((v ◇ y) ◇ w))) := by
  nth_rw 1 [tao_lemma1 op_law w v y z]
  exact tao_lemma3 op_law x y (z ◇ (y ◇ z)) w v

/-- **Lemma 5** of Section 6 (`main.tex:869-872, 978-982`): derived in 1 Vampire superposition
step from Lemma 2 and Lemma 4. -/
theorem tao_lemma5 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z w : G) :
    x ◇ ((y ◇ ((z ◇ y) ◇ y)) ◇ x) =
      (x ◇ ((y ◇ ((z ◇ y) ◇ y)) ◇ x)) ◇ (w ◇ ((y ◇ ((z ◇ y) ◇ y)) ◇ w)) := by
  nth_rw 1 [tao_lemma2 op_law w y z y x ((z ◇ y) ◇ y)]
  exact tao_lemma4 op_law x (y ◇ ((z ◇ y) ◇ y)) w x ((z ◇ y) ◇ y)

/-- **Lemma 6** of Section 6 (`main.tex:918-921, 984-989`): derived in 1 Vampire superposition
step from Equation 650 and Lemma 5. -/
theorem tao_lemma6 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z w : G) :
    (x ◇ ((y ◇ x) ◇ x)) ◇ z =
      ((x ◇ ((y ◇ x) ◇ x)) ◇ z) ◇
        ((w ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ w)) ◇ (z ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ z))) := by
  nth_rw 1 [tao_lemma5 op_law z x y w]
  exact op_law ((x ◇ ((y ◇ x) ◇ x)) ◇ z) (w ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ w)) z

/-- **Lemma 7** (departure lemma) of Section 6 (`main.tex:860-862, 991-995`): derived in 1
Vampire superposition step from Lemma 5 and Lemma 6. -/
theorem tao_lemma7 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z w : G) :
    (x ◇ ((y ◇ x) ◇ x)) ◇ z =
      ((x ◇ ((y ◇ x) ◇ x)) ◇ z) ◇ (w ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ w)) := by
  nth_rw 1 [tao_lemma5 op_law w x y z]
  exact tao_lemma6 op_law x y z w

/-- **Lemma 8** of Section 6 (`main.tex:934-938, 997-1017`): derived in a 6-step Twee equality
chain from Equation 650 and Lemma 7. -/
theorem tao_lemma8 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z w : G) :
    ((x ◇ ((y ◇ x) ◇ x)) ◇ z) ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ w) =
      (x ◇ ((y ◇ x) ◇ x)) ◇ z := by
  let T := x ◇ ((y ◇ x) ◇ x)
  have h7 := tao_lemma7 op_law
  calc
    (T ◇ z) ◇ (T ◇ w)
      = (T ◇ z) ◇ ((T ◇ w) ◇ ((T ◇ (T ◇ w)) ◇ ((w ◇ (T ◇ w)) ◇ (T ◇ (T ◇ w))))) := by
        nth_rw 1 [← op_law]
    _ = (T ◇ z) ◇ ((T ◇ w) ◇ ((T ◇ (T ◇ w)) ◇ ((w ◇ (T ◇ w)) ◇
          (T ◇ ((T ◇ w) ◇ (w ◇ (T ◇ w))))))) := by
        nth_rw 1 [← h7]
    _ = (T ◇ z) ◇ ((T ◇ w) ◇ ((T ◇ (T ◇ w)) ◇ ((w ◇ (T ◇ w)) ◇
          ((T ◇ ((T ◇ w) ◇ (w ◇ (T ◇ w)))) ◇ (((T ◇ w) ◇ (w ◇ (T ◇ w))) ◇
            (T ◇ ((T ◇ w) ◇ (w ◇ (T ◇ w))))))))) := by
        nth_rw 2 [← h7]
    _ = (T ◇ z) ◇ ((T ◇ w) ◇ ((T ◇ (T ◇ w)) ◇ (w ◇ (T ◇ w)))) := by
        nth_rw 1 [← op_law]
    _ = (T ◇ z) ◇ ((T ◇ w) ◇ (T ◇ (T ◇ w))) := by
        nth_rw 1 [← h7]
    _ = (x ◇ ((y ◇ x) ◇ x)) ◇ z := by
        nth_rw 1 [← h7]

/-- **Lemma 9** (arrival lemma) of Section 6 (`main.tex:847-849, 1019-1029`): derived in a
3-step Twee equality chain from Equation 650 and Lemma 8. -/
theorem tao_lemma9 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y)))
    (x y z : G) :
    x ◇ ((y ◇ ((z ◇ y) ◇ y)) ◇ x) = x := by
  have h8 := tao_lemma8 op_law
  calc
    x ◇ ((y ◇ ((z ◇ y) ◇ y)) ◇ x)
      = x ◇ (((y ◇ ((z ◇ y) ◇ y)) ◇ x) ◇ ((y ◇ ((z ◇ y) ◇ y)) ◇ x)) := by
        nth_rw 1 [h8]
    _ = x ◇ (((y ◇ ((z ◇ y) ◇ y)) ◇ x) ◇
          (((y ◇ ((z ◇ y) ◇ y)) ◇ x) ◇ ((y ◇ ((z ◇ y) ◇ y)) ◇ x))) := by
        nth_rw 2 [h8]
    _ = x := by
        nth_rw 1 [← op_law]

/-- **Tao's Equational Proof Challenge (`650 ==> 448`)** (Section 1, `main.tex:142-145`;
Section 6, `main.tex:832-1044`): Krympa's 20-step proof (7 Vampire superposition steps in
`tao_lemma1`–`tao_lemma7`, 6 Twee steps in `tao_lemma8`, 3 Twee steps in `tao_lemma9`, and
4 Twee steps below). -/
theorem equation650_implies_equation448 (G : Type*) [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y))) :
    ∀ x y z : G, x = x ◇ (y ◇ (z ◇ (x ◇ z))) := by
  have h5 := tao_lemma5 op_law
  have h9 := tao_lemma9 op_law
  intro x y z
  calc
    x = x ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ x) := by
        nth_rw 1 [h9]
    _ = (x ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ x)) ◇
          ((y ◇ (z ◇ (x ◇ z))) ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ (y ◇ (z ◇ (x ◇ z))))) := by
        nth_rw 1 [← h5]
    _ = x ◇ ((y ◇ (z ◇ (x ◇ z))) ◇ ((x ◇ ((y ◇ x) ◇ x)) ◇ (y ◇ (z ◇ (x ◇ z))))) := by
        nth_rw 1 [h9]
    _ = x ◇ (y ◇ (z ◇ (x ◇ z))) := by
        nth_rw 1 [h9]

/-- Predicate-level corollary of `equation650_implies_equation448`. -/
theorem equation448_of_equation650 {G : Type*} [Mul G] (h : Equation650 G) : Equation448 G :=
  equation650_implies_equation448 G h

/-- **Section 8 Strengthening** (`main.tex:1199-1202`): Equation 650 in fact implies the
left-zero band identity `∀ x y, x = x ◇ y` (Kinyon's strengthening, from which Equation 448
follows immediately by instantiation). -/
theorem equation650_implies_leftProjection (G : Type*) [Mul G]
    (op_law : ∀ x y z : G, x = x ◇ (y ◇ ((z ◇ x) ◇ y))) :
    ∀ x y : G, x = x ◇ y := by
  intro x y
  have h5 := tao_lemma5 op_law x x x y
  rw [tao_lemma9 op_law x x x, tao_lemma9 op_law y x x] at h5
  exact h5

/-! ### Section 7: Largest Proof-Length Reduction (`947 ==> 3897`, 10-Step Krympa Proof) -/

/-- **Lemma 1** of `947 ==> 3897` (Section 7, `main.tex:1156-1159`): 1 Vampire superposition
step from two copies of Equation 947. -/
theorem eq947_lemma1 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ ((z ◇ x) ◇ (y ◇ x)))
    (x y z w : G) :
    (x ◇ y) ◇ (z ◇ y) = w ◇ (y ◇ (w ◇ ((x ◇ y) ◇ (z ◇ y)))) := by
  nth_rw 3 [op_law y z x]
  exact op_law ((x ◇ y) ◇ (z ◇ y)) w z

/-- **Lemma 2** of `947 ==> 3897` (Section 7, `main.tex:1161-1164`): 1 Vampire superposition
step from Equation 947 and Lemma 1. -/
theorem eq947_lemma2 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ ((z ◇ x) ◇ (y ◇ x)))
    (x y z : G) :
    (x ◇ y) ◇ (z ◇ y) = z ◇ (y ◇ y) := by
  nth_rw 4 [op_law y z x]
  exact eq947_lemma1 op_law x y z z

/-- **Lemma 3** of `947 ==> 3897` (Section 7, `main.tex:1166-1169`): 1 Vampire superposition
step from Equation 947 and Lemma 2. -/
theorem eq947_lemma3 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ ((z ◇ x) ◇ (y ◇ x)))
    (x y : G) :
    y = x ◇ (x ◇ (y ◇ y)) := by
  nth_rw 1 [← eq947_lemma2 op_law x y x]
  exact op_law y x x

/-- **Equation `947 ==> 3897`** (Section 1, `main.tex:118-119, 187`; Section 7,
`main.tex:1144-1193`): Krympa's 10-step proof (3 Vampire superposition steps in
`eq947_lemma1`–`eq947_lemma3` plus the 7-step Twee equality chain below). -/
theorem equation947_implies_equation3897 (G : Type*) [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ ((z ◇ x) ◇ (y ◇ x))) :
    ∀ x y z : G, x ◇ x = (y ◇ (z ◇ x)) ◇ x := by
  have h2 := eq947_lemma2 op_law
  have h3 := eq947_lemma3 op_law
  intro x y z
  calc
    x ◇ x
      = (y ◇ (z ◇ x)) ◇ ((y ◇ (z ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x))) := by
        nth_rw 1 [← h3]
    _ = (y ◇ (z ◇ x)) ◇ ((y ◇ (z ◇ x)) ◇
          (z ◇ (z ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x)))))) := by
        nth_rw 2 [← h3]
    _ = (y ◇ (z ◇ x)) ◇ ((y ◇ (z ◇ x)) ◇
          (z ◇ (z ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x)))))) := by
        nth_rw 1 [h2]
    _ = (y ◇ (z ◇ x)) ◇ ((y ◇ (z ◇ x)) ◇ (z ◇ (z ◇ x))) := by
        nth_rw 1 [← h3]
    _ = (y ◇ (z ◇ x)) ◇ (z ◇ ((z ◇ x) ◇ (z ◇ x))) := by
        nth_rw 1 [h2]
    _ = (y ◇ (z ◇ x)) ◇ (z ◇ (z ◇ (x ◇ x))) := by
        nth_rw 1 [h2]
    _ = (y ◇ (z ◇ x)) ◇ x := by
        nth_rw 1 [← h3]

/-- Predicate-level corollary of `equation947_implies_equation3897`. -/
theorem equation3897_of_equation947 {G : Type*} [Mul G] (h : Equation947 G) : Equation3897 G :=
  equation947_implies_equation3897 G h

/-! ### Section 5, Example 8 (`main.tex:756-800`) -/

/-- **Example 8, Departure Lemma (1)** (`main.tex:776-796`): derived in 1 superposition step from
two copies of the axiom using MGU `{y' ↦ (x ◇ (y ◇ z)) ◇ z, z' ↦ z}`. -/
theorem example8_lemma1 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = ((x ◇ (y ◇ z)) ◇ z) ◇ z)
    (x y z : G) :
    x = ((x ◇ y) ◇ z) ◇ z := by
  have h := op_law x ((y ◇ (y ◇ z)) ◇ z) z
  nth_rw 1 [← op_law y y z] at h
  exact h

/-- **Example 8, Arrival Lemma (2)** (`main.tex:770, 797`): derived in a 2-step Twee equality
chain from Departure Lemma (1): `∀ x y z, x ◇ y = x ◇ z`. -/
theorem example8_lemma2 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = ((x ◇ (y ◇ z)) ◇ z) ◇ z)
    (x y z : G) :
    x ◇ y = x ◇ z := by
  have h1 := example8_lemma1 op_law
  calc
    x ◇ y = (((x ◇ y) ◇ z) ◇ z) ◇ z := h1 (x ◇ y) z z
    _ = x ◇ z := by rw [← h1 x y z]

/-- **Example 8 Main Theorem** (`main.tex:760-762, 798-799`): Krympa's 5-step proof (1 Vampire
step for Lemma (1), 2 Twee steps for Lemma (2), and 2 Twee steps below). -/
theorem example8_theorem (G : Type*) [Mul G]
    (op_law : ∀ x y z : G, x = ((x ◇ (y ◇ z)) ◇ z) ◇ z) :
    ∀ x y z : G, x = ((x ◇ y) ◇ (z ◇ x)) ◇ y := by
  intro x y z
  calc
    x = ((x ◇ y) ◇ y) ◇ y := example8_lemma1 op_law x y y
    _ = ((x ◇ y) ◇ (z ◇ x)) ◇ y := by rw [example8_lemma2 op_law (x ◇ y) y (z ◇ x)]

/-! ### Section 4, Example 6 (`main.tex:494-535`) -/

/-- **Example 6, Lemma (1)** (`main.tex:507-512`): derived in 1 superposition step from two
copies of the axiom `∀ x y z, x = y ◇ (x ◇ (z ◇ (z ◇ z)))`. -/
theorem example6_lemma1 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ (x ◇ (z ◇ (z ◇ z))))
    (x y z w : G) :
    w = z ◇ (w ◇ ((x ◇ (y ◇ (y ◇ y))) ◇ x)) := by
  have hsq : (x ◇ (y ◇ (y ◇ y))) ◇ (x ◇ (y ◇ (y ◇ y))) = x :=
    (op_law x (x ◇ (y ◇ (y ◇ y))) y).symm
  have h := op_law w z (x ◇ (y ◇ (y ◇ y)))
  rwa [hsq] at h

/-- Every magma satisfying Example 6's axiom is a subsingleton (`∀ a b : G, a = b`). -/
theorem example6_subsingleton {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ (x ◇ (z ◇ (z ◇ z)))) :
    ∀ a b : G, a = b := by
  have hcore (w z a : G) : w = z ◇ (w ◇ a) := by
    have h1 := example6_lemma1 op_law (a ◇ (a ◇ (a ◇ a))) a z w
    have hcancel :
        ((a ◇ (a ◇ (a ◇ a))) ◇ (a ◇ (a ◇ a))) ◇ (a ◇ (a ◇ (a ◇ a))) = a :=
      (op_law a ((a ◇ (a ◇ (a ◇ a))) ◇ (a ◇ (a ◇ a))) a).symm
    rwa [hcancel] at h1
  have hconst (a b c : G) : a ◇ a = c ◇ b := by
    calc
      a ◇ a = c ◇ ((a ◇ a) ◇ (b ◇ b)) := hcore (a ◇ a) c (b ◇ b)
      _ = c ◇ b := by rw [← hcore b (a ◇ a) b]
  intro a b
  calc
    a = a ◇ (a ◇ a) := hcore a a a
    _ = b ◇ b := (hconst b (a ◇ a) a).symm
    _ = b ◇ (b ◇ b) := hconst b (b ◇ b) b
    _ = b := (hcore b b b).symm

/-- **Example 6, Lemma (2)** (`main.tex:514-519`): `∀ x y z, z = y ◇ (y ◇ x)`. -/
theorem example6_lemma2 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ (x ◇ (z ◇ (z ◇ z))))
    (x y z : G) :
    z = y ◇ (y ◇ x) :=
  example6_subsingleton op_law z (y ◇ (y ◇ x))

/-- **Example 6, Abstracted Lemma (1)** (`main.tex:528-531`): replacing `y ◇ y` by fresh `v`. -/
theorem example6_abstracted_lemma1 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ (x ◇ (z ◇ (z ◇ z)))) :
    ∀ x y z w v : G, w = z ◇ (w ◇ ((x ◇ (y ◇ v)) ◇ x)) :=
  fun _ _ _ _ _ ↦ example6_subsingleton op_law _ _

/-- **Example 6, Abstracted Lemma (2)** (`main.tex:531-534`): replacing `y ◇ x` by fresh `w`. -/
theorem example6_abstracted_lemma2 {G : Type*} [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ (x ◇ (z ◇ (z ◇ z)))) :
    ∀ _x y z w : G, z = y ◇ w :=
  fun _ _ _ _ ↦ example6_subsingleton op_law _ _

/-- **Example 6, Conjecture** (`main.tex:501-505`):
`(∀ x y z, x = y ◇ (x ◇ (z ◇ (z ◇ z)))) → ∀ x y z, x = ((y ◇ (z ◇ y)) ◇ x) ◇ y`. -/
theorem example6_conjecture (G : Type*) [Mul G]
    (op_law : ∀ x y z : G, x = y ◇ (x ◇ (z ◇ (z ◇ z)))) :
    ∀ x y z : G, x = ((y ◇ (z ◇ y)) ◇ x) ◇ y :=
  fun _ _ _ ↦ example6_subsingleton op_law _ _

/-! ### Unconditional Non-Degenerate Model Witnesses (Non-Vacuity) -/

/-- Wrapper equipping any carrier `α` with the left-projection magma operation `a ◇ b = a`. -/
@[ext]
structure LeftProjMagma (α : Type*) where
  /-- Underlying element of the carrier. -/
  val : α

/-- Left-projection multiplication `a ◇ b = a` on `LeftProjMagma α`. -/
instance instMulLeftProjMagma (α : Type*) : Mul (LeftProjMagma α) where
  mul a _ := a

/-- Non-vacuity witness for `Equation650`: `LeftProjMagma Bool` is nontrivial and satisfies
Equation 650 (hence Equation 448). -/
theorem equation650_nonvacuity :
    Nontrivial (LeftProjMagma Bool) ∧ Equation650 (LeftProjMagma Bool) := by
  refine ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg LeftProjMagma.val h)⟩, ?_⟩
  intro x _ _
  rfl

/-- Wrapper on `Fin 3` with right-shift multiplication `a ◇ b = b + 1 (mod 3)`, a nontrivial
non-projection magma modeling Equation 947. -/
@[ext]
structure RightShiftFin3 where
  /-- Element of `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Right-shift magma operation `a ◇ b = b + 1 (mod 3)` on `RightShiftFin3`. -/
instance instMulRightShiftFin3 : Mul RightShiftFin3 where
  mul _ b := ⟨⟨(b.val.val + 1) % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Non-vacuity witness for `Equation947`: `RightShiftFin3` is nontrivial, is neither a left
nor a right projection, and satisfies Equation 947 (hence Equation 3897). -/
theorem equation947_nonvacuity :
    Nontrivial RightShiftFin3 ∧
      (∃ a b : RightShiftFin3, a ◇ b ≠ a ∧ a ◇ b ≠ b) ∧
      Equation947 RightShiftFin3 := by
  refine ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩, ⟨⟨0⟩, ⟨1⟩, by decide, by decide⟩, ?_⟩
  intro ⟨x⟩ ⟨y⟩ ⟨z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

/-- Wrapper on `Fin 3` with left-shift multiplication `a ◇ b = a + 1 (mod 3)`, a nontrivial
non-projection magma modeling Example 8's axiom. -/
@[ext]
structure LeftShiftFin3 where
  /-- Element of `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Left-shift magma operation `a ◇ b = a + 1 (mod 3)` on `LeftShiftFin3`. -/
instance instMulLeftShiftFin3 : Mul LeftShiftFin3 where
  mul a _ := ⟨⟨(a.val.val + 1) % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Non-vacuity witness for `Example8Axiom`: `LeftShiftFin3` is nontrivial, is neither a left
nor a right projection, and satisfies Example 8's axiom. -/
theorem example8_nonvacuity :
    Nontrivial LeftShiftFin3 ∧
      (∃ a b : LeftShiftFin3, a ◇ b ≠ a ∧ a ◇ b ≠ b) ∧
      Example8Axiom LeftShiftFin3 := by
  refine ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩, ⟨⟨0⟩, ⟨2⟩, by decide, by decide⟩, ?_⟩
  intro ⟨x⟩ ⟨y⟩ ⟨z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

/-- Non-vacuity witness for `Example6Axiom`: `LeftProjMagma Unit` satisfies Example 6's axiom
(and by `example6_subsingleton`, every nonempty model is uniquely a 1-element magma). -/
theorem example6_nonvacuity : Example6Axiom (LeftProjMagma Unit) := by
  intro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩
  rfl

end

end Papers.arxiv_2605_21200
