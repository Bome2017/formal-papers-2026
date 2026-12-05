module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Igor
   Mikhailovich Nikonov, "A generalisation of the Burau representation and groups $G_{n}^{3}$
   for classical braids", arXiv:2602.07890, https://arxiv.org/abs/2602.07890v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.KnotTheory.Burau.Basic
public import TauCeti.KnotTheory.Burau.Reduced.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Bigelow's Five-Strand and Six-Strand Burau-Kernel Pure Braids

This module formalizes, under standard Lean axioms, Bigelow's 5-strand pure braid $\beta \in PB_5$
and its 6-strand stabilization $\iota(\beta) \in PB_6$, together with computable signed-crossing
braid words and unconditional proofs that both braids lie in the kernel of the unreduced and reduced
Burau representations over every commutative ring $R$ and every unit $t \in R^\times$.

## Main declarations

* `Papers.arxiv_2602_07890.SignedCrossing`: computable signed elementary braid crossings
  `Fin m × Bool`.
* `Papers.arxiv_2602_07890.evalSignedCrossing`, `Papers.arxiv_2602_07890.evalSignedWord`,
  `Papers.arxiv_2602_07890.reverseSignedWord`: evaluation and inversion of signed crossing words
  in `TauCeti.BraidGroup n`.
* `Papers.arxiv_2602_07890.bigelowPsi1`, `Papers.arxiv_2602_07890.bigelowPsi2`,
  `Papers.arxiv_2602_07890.bigelowLeftFactor`, `Papers.arxiv_2602_07890.bigelowRightFactor`,
  `Papers.arxiv_2602_07890.bigelowBraid`, `Papers.arxiv_2602_07890.bigelowPureBraid`:
  Bigelow's 5-strand pure braid $\beta \in PB_5$ and its conjugating and commutator factors.
* `Papers.arxiv_2602_07890.bigelowBraidWord`, `Papers.arxiv_2602_07890.bigelowBraidSixWord`:
  explicit 122-crossing signed word decompositions of $\beta$ in $B_5$ and $B_6$.
* `Papers.arxiv_2602_07890.bigelowBraidSix`, `Papers.arxiv_2602_07890.bigelowPureBraidSix`:
  the 6-strand pure braid obtained from $\beta$ via `TauCeti.BraidGroup.strandIncl`.
* `Papers.arxiv_2602_07890.burau_five_bigelowBraid`,
  `Papers.arxiv_2602_07890.reducedBurau_four_bigelowBraid`,
  `Papers.arxiv_2602_07890.reducedBurauCol_five_bigelowBraid`: $\beta$ lies in the kernel of the
  unreduced and reduced 5-strand Burau representations over every commutative ring.
* `Papers.arxiv_2602_07890.burau_six_bigelowBraidSix`,
  `Papers.arxiv_2602_07890.reducedBurau_five_bigelowBraidSix`,
  `Papers.arxiv_2602_07890.reducedBurauCol_six_bigelowBraidSix`: the 6-strand inclusion of
  $\beta$ lies in the kernel of the unreduced and reduced 6-strand Burau representations over every
  commutative ring.

## Source correspondence

* `gnk2.tex`, lines 165–175 (Example 1) and S. Bigelow, *Geom. Topol.* **3** (1999), 397–404:
  definition of $\psi_1$, $\psi_2$, and $\beta \in PB_5$, and membership of $\beta$ in the kernel
  of the 5-strand Burau representation.
* `gnk2.tex`, lines 177–179 (Example 2): inclusion of $\beta$ into $PB_6$ and membership in the
  kernel of the 6-strand Burau representation.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped commutatorElement

namespace Papers.arxiv_2602_07890

/-! ### Computable signed braid words -/

/-- A signed elementary crossing on `m` adjacent strand pairs: `(i, true)` represents the positive
Artin generator $\sigma_i$ and `(i, false)` represents its inverse $\sigma_i^{-1}$. -/
abbrev SignedCrossing (m : ℕ) : Type := Fin m × Bool

/-- Evaluates a single signed crossing `(i, pos)` in `TauCeti.BraidGroup n` as `sigma i` when
`pos = true` and `(sigma i)⁻¹` when `pos = false`. -/
def evalSignedCrossing {n : ℕ} (c : SignedCrossing (n - 1)) : TauCeti.BraidGroup n :=
  if c.2 then TauCeti.BraidGroup.sigma c.1 else (TauCeti.BraidGroup.sigma c.1)⁻¹

/-- Defining formula for `evalSignedCrossing`. -/
theorem evalSignedCrossing_def {n : ℕ} (c : SignedCrossing (n - 1)) :
    evalSignedCrossing c =
      if c.2 then TauCeti.BraidGroup.sigma c.1 else (TauCeti.BraidGroup.sigma c.1)⁻¹ :=
  (rfl)

/-- A positive signed crossing evaluates to the corresponding elementary Artin generator. -/
@[simp, grind =]
theorem evalSignedCrossing_true {n : ℕ} (i : Fin (n - 1)) :
    evalSignedCrossing (n := n) (i, true) = TauCeti.BraidGroup.sigma i :=
  (rfl)

/-- A negative signed crossing evaluates to the inverse of the corresponding elementary Artin
generator. -/
@[simp, grind =]
theorem evalSignedCrossing_false {n : ℕ} (i : Fin (n - 1)) :
    evalSignedCrossing (n := n) (i, false) = (TauCeti.BraidGroup.sigma i)⁻¹ :=
  (rfl)

/-- Flipping the sign of a crossing inverts the corresponding braid element. -/
@[simp, grind =]
theorem evalSignedCrossing_not {n : ℕ} (c : SignedCrossing (n - 1)) :
    evalSignedCrossing (n := n) (c.1, !c.2) = (evalSignedCrossing (n := n) c)⁻¹ := by
  rcases c with ⟨i, (_ | _)⟩ <;> simp

/-- Evaluates a list of signed crossings in `TauCeti.BraidGroup n` as the ordered product of the
corresponding signed Artin generators. -/
def evalSignedWord {n : ℕ} (w : List (SignedCrossing (n - 1))) : TauCeti.BraidGroup n :=
  (w.map evalSignedCrossing).prod

/-- Defining formula for `evalSignedWord`. -/
theorem evalSignedWord_def {n : ℕ} (w : List (SignedCrossing (n - 1))) :
    evalSignedWord w = (w.map evalSignedCrossing).prod :=
  (rfl)

/-- The empty signed crossing word evaluates to the trivial braid. -/
@[simp, grind =]
theorem evalSignedWord_nil {n : ℕ} :
    evalSignedWord ([] : List (SignedCrossing (n - 1))) = 1 :=
  (rfl)

/-- Prepending a signed crossing multiplies on the left by that crossing's braid element. -/
@[simp, grind =]
theorem evalSignedWord_cons {n : ℕ} (c : SignedCrossing (n - 1))
    (w : List (SignedCrossing (n - 1))) :
    evalSignedWord (c :: w) = evalSignedCrossing c * evalSignedWord w := by
  simp [evalSignedWord]

/-- Concatenating two signed crossing words multiplies the evaluated braids. -/
@[simp, grind =]
theorem evalSignedWord_append {n : ℕ} (w₁ w₂ : List (SignedCrossing (n - 1))) :
    evalSignedWord (w₁ ++ w₂) = evalSignedWord w₁ * evalSignedWord w₂ := by
  simp [evalSignedWord]

/-- Reverses a signed crossing word and negates every crossing sign, producing a word for the
inverse braid. -/
@[expose]
def reverseSignedWord {m : ℕ} (w : List (SignedCrossing m)) : List (SignedCrossing m) :=
  w.reverse.map (fun c ↦ (c.1, !c.2))

/-- Defining formula for `reverseSignedWord`. -/
theorem reverseSignedWord_def {m : ℕ} (w : List (SignedCrossing m)) :
    reverseSignedWord w = w.reverse.map (fun c ↦ (c.1, !c.2)) :=
  (rfl)

/-- `reverseSignedWord` preserves the length of a signed crossing word. -/
@[simp]
theorem length_reverseSignedWord {m : ℕ} (w : List (SignedCrossing m)) :
    (reverseSignedWord w).length = w.length := by
  simp [reverseSignedWord]

/-- Evaluating `reverseSignedWord w` yields the group inverse of `evalSignedWord w`. -/
@[simp, grind =]
theorem evalSignedWord_reverseSignedWord {n : ℕ} (w : List (SignedCrossing (n - 1))) :
    evalSignedWord (reverseSignedWord w) = (evalSignedWord w)⁻¹ := by
  induction w with
  | nil => simp [reverseSignedWord]
  | cons c cs ih =>
    simp only [reverseSignedWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [← reverseSignedWord_def, evalSignedWord_append, ih, evalSignedWord_cons,
      evalSignedWord_nil, mul_one, evalSignedCrossing_not, evalSignedWord_cons, _root_.mul_inv_rev]

/-- Simp-normal-form specialization of `evalSignedWord_append` on `m + 1` strands. -/
@[simp]
theorem evalSignedWord_append_succ {m : ℕ} (w₁ w₂ : List (SignedCrossing m)) :
    evalSignedWord (n := m + 1) (w₁ ++ w₂) =
      evalSignedWord (n := m + 1) w₁ * evalSignedWord (n := m + 1) w₂ :=
  evalSignedWord_append (n := m + 1) w₁ w₂

/-- Specialization of `evalSignedWord_reverseSignedWord` on `m + 1` strands. -/
theorem evalSignedWord_reverseSignedWord_succ {m : ℕ} (w : List (SignedCrossing m)) :
    evalSignedWord (n := m + 1) (reverseSignedWord w) = (evalSignedWord (n := m + 1) w)⁻¹ :=
  evalSignedWord_reverseSignedWord (n := m + 1) w

/-- Image of a single signed crossing under a group homomorphism out of `TauCeti.BraidGroup n`. -/
theorem map_evalSignedCrossing {n : ℕ} {G : Type*} [Group G]
    (f : TauCeti.BraidGroup n →* G) (c : SignedCrossing (n - 1)) :
    f (evalSignedCrossing c) =
      if c.2 then f (TauCeti.BraidGroup.sigma c.1)
      else (f (TauCeti.BraidGroup.sigma c.1))⁻¹ := by
  rcases c with ⟨i, (_ | _)⟩ <;> simp

/-- Image of an evaluated signed crossing word under a group homomorphism out of
`TauCeti.BraidGroup n`. -/
theorem map_evalSignedWord {n : ℕ} {G : Type*} [Group G]
    (f : TauCeti.BraidGroup n →* G) (w : List (SignedCrossing (n - 1))) :
    f (evalSignedWord w) =
      (w.map fun c ↦ if c.2 then f (TauCeti.BraidGroup.sigma c.1)
        else (f (TauCeti.BraidGroup.sigma c.1))⁻¹).prod := by
  induction w with
  | nil => simp
  | cons c cs ih => simp [ih, map_evalSignedCrossing]

/-- Including a signed crossing word on `n + 1` strands into `n + 2` strands by `Fin.castSucc`
computes `TauCeti.BraidGroup.strandIncl` of the evaluated braid. -/
theorem evalSignedWord_map_castSucc {n : ℕ} (w : List (SignedCrossing n)) :
    evalSignedWord (n := n + 2) (w.map (fun c ↦ (c.1.castSucc, c.2))) =
      TauCeti.BraidGroup.strandIncl (evalSignedWord (n := n + 1) w) := by
  induction w with
  | nil => rw [List.map_nil, evalSignedWord_nil (n := n + 2), evalSignedWord_nil (n := n + 1),
      map_one]
  | cons c cs ih =>
    rw [List.map_cons, evalSignedWord_cons (n := n + 2), evalSignedWord_cons (n := n + 1),
      map_mul, ih]
    rcases c with ⟨i, (_ | _)⟩ <;>
      simp [evalSignedCrossing_def, TauCeti.BraidGroup.strandIncl_sigma]

/-! ### Bigelow's 5-strand pure braid and 6-strand stabilization -/

/-- First conjugating 5-strand braid $\psi_1 = \sigma_3^{-1} \sigma_2 \sigma_1^2 \sigma_2
\sigma_4^3 \sigma_3 \sigma_2$ in Bigelow's construction (written in 0-based generator indexing). -/
def bigelowPsi1 : TauCeti.BraidGroup 5 :=
  (TauCeti.BraidGroup.sigma 2)⁻¹ * TauCeti.BraidGroup.sigma 1 * TauCeti.BraidGroup.sigma 0 ^ 2 *
    TauCeti.BraidGroup.sigma 1 * TauCeti.BraidGroup.sigma 3 ^ 3 * TauCeti.BraidGroup.sigma 2 *
    TauCeti.BraidGroup.sigma 1

/-- Defining formula for `bigelowPsi1`. -/
theorem bigelowPsi1_def :
    bigelowPsi1 =
      (TauCeti.BraidGroup.sigma 2)⁻¹ * TauCeti.BraidGroup.sigma 1 *
        TauCeti.BraidGroup.sigma 0 ^ 2 * TauCeti.BraidGroup.sigma 1 *
        TauCeti.BraidGroup.sigma 3 ^ 3 * TauCeti.BraidGroup.sigma 2 *
        TauCeti.BraidGroup.sigma 1 := (rfl)

/-- Second conjugating 5-strand braid $\psi_2 = \sigma_4^{-1} \sigma_3 \sigma_2 \sigma_1^{-2}
\sigma_2 \sigma_1^2 \sigma_2^2 \sigma_1 \sigma_4^5$ in Bigelow's construction (written in 0-based
generator indexing). -/
def bigelowPsi2 : TauCeti.BraidGroup 5 :=
  (TauCeti.BraidGroup.sigma 3)⁻¹ * TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 1 *
    TauCeti.BraidGroup.sigma 0 ^ (-2 : ℤ) * TauCeti.BraidGroup.sigma 1 *
    TauCeti.BraidGroup.sigma 0 ^ 2 * TauCeti.BraidGroup.sigma 1 ^ 2 *
    TauCeti.BraidGroup.sigma 0 * TauCeti.BraidGroup.sigma 3 ^ 5

/-- Defining formula for `bigelowPsi2`. -/
theorem bigelowPsi2_def :
    bigelowPsi2 =
      (TauCeti.BraidGroup.sigma 3)⁻¹ * TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 1 *
        TauCeti.BraidGroup.sigma 0 ^ (-2 : ℤ) * TauCeti.BraidGroup.sigma 1 *
        TauCeti.BraidGroup.sigma 0 ^ 2 * TauCeti.BraidGroup.sigma 1 ^ 2 *
        TauCeti.BraidGroup.sigma 0 * TauCeti.BraidGroup.sigma 3 ^ 5 := (rfl)

/-- Left commutator factor $\psi_1^{-1} \sigma_4 \psi_1$ of Bigelow's 5-strand braid. -/
def bigelowLeftFactor : TauCeti.BraidGroup 5 :=
  bigelowPsi1⁻¹ * TauCeti.BraidGroup.sigma 3 * bigelowPsi1

/-- Defining formula for `bigelowLeftFactor`. -/
theorem bigelowLeftFactor_def :
    bigelowLeftFactor = bigelowPsi1⁻¹ * TauCeti.BraidGroup.sigma 3 * bigelowPsi1 := (rfl)

/-- Right commutator factor $\psi_2^{-1} \sigma_4 \sigma_3 \sigma_2 \sigma_1^2 \sigma_2 \sigma_3
\sigma_4 \psi_2$ of Bigelow's 5-strand braid. -/
def bigelowRightFactor : TauCeti.BraidGroup 5 :=
  bigelowPsi2⁻¹ *
    (TauCeti.BraidGroup.sigma 3 * TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 1 *
      TauCeti.BraidGroup.sigma 0 ^ 2 * TauCeti.BraidGroup.sigma 1 *
      TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 3) *
    bigelowPsi2

/-- Defining formula for `bigelowRightFactor`. -/
theorem bigelowRightFactor_def :
    bigelowRightFactor =
      bigelowPsi2⁻¹ *
        (TauCeti.BraidGroup.sigma 3 * TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 1 *
          TauCeti.BraidGroup.sigma 0 ^ 2 * TauCeti.BraidGroup.sigma 1 *
          TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 3) *
        bigelowPsi2 := (rfl)

/-- Bigelow's 5-strand braid $\beta = [\psi_1^{-1}\sigma_4\psi_1,\,
\psi_2^{-1}\sigma_4\sigma_3\sigma_2\sigma_1^2\sigma_2\sigma_3\sigma_4\psi_2]$ in $B_5$. -/
def bigelowBraid : TauCeti.BraidGroup 5 :=
  ⁅bigelowLeftFactor, bigelowRightFactor⁆

/-- Defining formula for `bigelowBraid` as a group commutator. -/
theorem bigelowBraid_def : bigelowBraid = ⁅bigelowLeftFactor, bigelowRightFactor⁆ := (rfl)

/-- Explicit multiplicative commutator expansion $u v u^{-1} v^{-1}$ of `bigelowBraid`. -/
theorem bigelowBraid_eq_mul_commutator :
    bigelowBraid =
      bigelowLeftFactor * bigelowRightFactor * bigelowLeftFactor⁻¹ * bigelowRightFactor⁻¹ := (rfl)

/-- Computable 10-crossing signed word representing `bigelowPsi1`. -/
@[expose]
def bigelowPsi1Word : List (SignedCrossing 4) :=
  [(2, false), (1, true), (0, true), (0, true), (1, true),
   (3, true), (3, true), (3, true), (2, true), (1, true)]

/-- Computable 16-crossing signed word representing `bigelowPsi2`. -/
@[expose]
def bigelowPsi2Word : List (SignedCrossing 4) :=
  [(3, false), (2, true), (1, true), (0, false), (0, false), (1, true),
   (0, true), (0, true), (1, true), (1, true), (0, true),
   (3, true), (3, true), (3, true), (3, true), (3, true)]

/-- Computable 21-crossing signed word representing `bigelowLeftFactor`. -/
@[expose]
def bigelowLeftWord : List (SignedCrossing 4) :=
  reverseSignedWord bigelowPsi1Word ++ [(3, true)] ++ bigelowPsi1Word

/-- Computable 40-crossing signed word representing `bigelowRightFactor`. -/
@[expose]
def bigelowRightWord : List (SignedCrossing 4) :=
  reverseSignedWord bigelowPsi2Word ++
    [(3, true), (2, true), (1, true), (0, true), (0, true), (1, true), (2, true), (3, true)] ++
    bigelowPsi2Word

/-- Computable 122-crossing signed word representing `bigelowBraid`. -/
@[expose]
def bigelowBraidWord : List (SignedCrossing 4) :=
  bigelowLeftWord ++ bigelowRightWord ++
    reverseSignedWord bigelowLeftWord ++ reverseSignedWord bigelowRightWord

/-- `bigelowBraidWord` has exactly 122 signed crossings. -/
@[simp]
theorem length_bigelowBraidWord : bigelowBraidWord.length = 122 := by decide

/-- `bigelowPsi1Word` evaluates in `TauCeti.BraidGroup 5` to `bigelowPsi1`. -/
theorem evalSignedWord_bigelowPsi1Word :
    evalSignedWord bigelowPsi1Word = bigelowPsi1 := by
  rw [bigelowPsi1Word, evalSignedWord_def, bigelowPsi1_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, evalSignedCrossing_def,
    Bool.false_eq_true, ↓reduceIte, pow_succ, pow_zero, one_mul, mul_one, mul_assoc]

/-- `bigelowPsi2Word` evaluates in `TauCeti.BraidGroup 5` to `bigelowPsi2`. -/
theorem evalSignedWord_bigelowPsi2Word :
    evalSignedWord bigelowPsi2Word = bigelowPsi2 := by
  rw [bigelowPsi2Word, evalSignedWord_def, bigelowPsi2_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    evalSignedCrossing_def, Bool.false_eq_true, ↓reduceIte, _root_.zpow_neg, zpow_ofNat,
    pow_succ, pow_zero, one_mul, mul_one, _root_.mul_inv_rev, mul_assoc]

/-- `bigelowLeftWord` evaluates in `TauCeti.BraidGroup 5` to `bigelowLeftFactor`. -/
theorem evalSignedWord_bigelowLeftWord :
    evalSignedWord bigelowLeftWord = bigelowLeftFactor := by
  simp only [bigelowLeftWord, evalSignedWord_append_succ, evalSignedWord_reverseSignedWord_succ,
    evalSignedWord_bigelowPsi1Word, bigelowLeftFactor_def]
  rw [evalSignedWord_def]
  simp [evalSignedCrossing_def]

/-- `bigelowRightWord` evaluates in `TauCeti.BraidGroup 5` to `bigelowRightFactor`. -/
theorem evalSignedWord_bigelowRightWord :
    evalSignedWord bigelowRightWord = bigelowRightFactor := by
  simp only [bigelowRightWord, evalSignedWord_append_succ, evalSignedWord_reverseSignedWord_succ,
    evalSignedWord_bigelowPsi2Word, bigelowRightFactor_def]
  rw [evalSignedWord_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    evalSignedCrossing_def, ↓reduceIte, sq, mul_one, mul_assoc]

/-- `bigelowBraidWord` evaluates in `TauCeti.BraidGroup 5` to `bigelowBraid`. -/
theorem evalSignedWord_bigelowBraidWord :
    evalSignedWord bigelowBraidWord = bigelowBraid := by
  simp only [bigelowBraidWord, evalSignedWord_append_succ, evalSignedWord_reverseSignedWord_succ,
    evalSignedWord_bigelowLeftWord, evalSignedWord_bigelowRightWord,
    bigelowBraid_eq_mul_commutator]

/-- The right commutator factor `bigelowRightFactor` lies in the 5-strand pure braid group. -/
theorem bigelowRightFactor_mem_pureSubgroup :
    bigelowRightFactor ∈ TauCeti.BraidGroup.pureSubgroup 5 := by
  rw [TauCeti.BraidGroup.mem_pureSubgroup, bigelowRightFactor_def]
  have hsq : TauCeti.BraidGroup.permHom 5 (TauCeti.BraidGroup.sigma 0 ^ 2) = 1 :=
    (TauCeti.BraidGroup.mem_pureSubgroup).mp (TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup 0)
  have hcore :
      TauCeti.BraidGroup.permHom 5
        (TauCeti.BraidGroup.sigma 3 * TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 1 *
          TauCeti.BraidGroup.sigma 0 ^ 2 * TauCeti.BraidGroup.sigma 1 *
          TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 3) = 1 := by
    simp only [map_mul, hsq, mul_one, TauCeti.BraidGroup.permHom_sigma,
      TauCeti.BraidGroup.mul_transposition_mul_self, TauCeti.BraidGroup.transposition_mul_self]
  rw [map_mul, map_mul, map_inv, hcore, mul_one, inv_mul_cancel]

/-- Bigelow's 5-strand braid lies in the pure braid group `TauCeti.BraidGroup.pureSubgroup 5`. -/
theorem bigelowBraid_mem_pureSubgroup :
    bigelowBraid ∈ TauCeti.BraidGroup.pureSubgroup 5 := by
  rw [TauCeti.BraidGroup.mem_pureSubgroup, bigelowBraid_eq_mul_commutator]
  have hr : TauCeti.BraidGroup.permHom 5 bigelowRightFactor = 1 :=
    (TauCeti.BraidGroup.mem_pureSubgroup).mp bigelowRightFactor_mem_pureSubgroup
  simp [hr]

/-- Bigelow's 5-strand braid packaged as an element of the pure braid subgroup $PB_5$. -/
def bigelowPureBraid : TauCeti.BraidGroup.pureSubgroup 5 :=
  ⟨bigelowBraid, bigelowBraid_mem_pureSubgroup⟩

/-- Defining formula for `bigelowPureBraid`. -/
theorem bigelowPureBraid_def :
    bigelowPureBraid = ⟨bigelowBraid, bigelowBraid_mem_pureSubgroup⟩ := (rfl)

/-- Coercing `bigelowPureBraid` from $PB_5$ to $B_5$ recovers `bigelowBraid`. -/
@[simp, grind =]
theorem coe_bigelowPureBraid : (bigelowPureBraid : TauCeti.BraidGroup 5) = bigelowBraid := (rfl)

private theorem strandIncl_mem_pureSubgroup {n : ℕ} {b : TauCeti.BraidGroup (n + 1)}
    (hb : b ∈ TauCeti.BraidGroup.pureSubgroup (n + 1)) :
    TauCeti.BraidGroup.strandIncl b ∈ TauCeti.BraidGroup.pureSubgroup (n + 2) := by
  rw [TauCeti.BraidGroup.mem_pureSubgroup] at hb ⊢
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [TauCeti.BraidGroup.permHom_strandIncl_last]
  · simp [TauCeti.BraidGroup.permHom_strandIncl_castSucc, hb]

/-- The 6-strand inclusion of Bigelow's braid obtained by adding one uncrossed strand via
`TauCeti.BraidGroup.strandIncl`. -/
def bigelowBraidSix : TauCeti.BraidGroup 6 :=
  TauCeti.BraidGroup.strandIncl bigelowBraid

/-- Defining formula for `bigelowBraidSix`. -/
theorem bigelowBraidSix_def : bigelowBraidSix = TauCeti.BraidGroup.strandIncl bigelowBraid := (rfl)

/-- The 6-strand inclusion `bigelowBraidSix` lies in the 6-strand pure braid subgroup $PB_6$. -/
theorem bigelowBraidSix_mem_pureSubgroup :
    bigelowBraidSix ∈ TauCeti.BraidGroup.pureSubgroup 6 :=
  strandIncl_mem_pureSubgroup bigelowBraid_mem_pureSubgroup

/-- The 6-strand inclusion of Bigelow's braid packaged as an element of $PB_6$. -/
def bigelowPureBraidSix : TauCeti.BraidGroup.pureSubgroup 6 :=
  ⟨bigelowBraidSix, bigelowBraidSix_mem_pureSubgroup⟩

/-- Defining formula for `bigelowPureBraidSix`. -/
theorem bigelowPureBraidSix_def :
    bigelowPureBraidSix = ⟨bigelowBraidSix, bigelowBraidSix_mem_pureSubgroup⟩ := (rfl)

/-- Coercing `bigelowPureBraidSix` from $PB_6$ to $B_6$ recovers `bigelowBraidSix`. -/
@[simp, grind =]
theorem coe_bigelowPureBraidSix :
    (bigelowPureBraidSix : TauCeti.BraidGroup 6) = bigelowBraidSix := (rfl)

/-- Computable 122-crossing signed word on 6 strands representing `bigelowBraidSix`. -/
@[expose]
def bigelowBraidSixWord : List (SignedCrossing 5) :=
  bigelowBraidWord.map (fun c ↦ (c.1.castSucc, c.2))

/-- Defining formula for `bigelowBraidSixWord`. -/
theorem bigelowBraidSixWord_def :
    bigelowBraidSixWord = bigelowBraidWord.map (fun c ↦ (c.1.castSucc, c.2)) := (rfl)

/-- `bigelowBraidSixWord` evaluates in `TauCeti.BraidGroup 6` to `bigelowBraidSix`. -/
theorem evalSignedWord_bigelowBraidSixWord :
    evalSignedWord bigelowBraidSixWord = bigelowBraidSix := by
  rw [bigelowBraidSixWord_def, evalSignedWord_map_castSucc, evalSignedWord_bigelowBraidWord,
    bigelowBraidSix_def]

/-! ### Non-vacuity of the commutator factors -/

private theorem exponentSum_five_sigma (i : Fin 4) :
    TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 4)
      (TauCeti.BraidGroup.sigma (n := 5) i) = Multiplicative.ofAdd 1 :=
  TauCeti.BraidGroup.exponentSum_sigma (n := 5) i

/-- The left commutator factor `bigelowLeftFactor` is nontrivial (its Artin exponent sum is $1$). -/
theorem bigelowLeftFactor_ne_one : bigelowLeftFactor ≠ 1 := by
  intro h
  have hexp := congrArg (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 4)) h
  rw [bigelowLeftFactor_def, map_one, map_mul, map_mul, map_inv, exponentSum_five_sigma] at hexp
  have hadd := congrArg Multiplicative.toAdd hexp
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one] at hadd
  omega

/-- The right commutator factor `bigelowRightFactor` is nontrivial (its Artin exponent sum is
$8$). -/
theorem bigelowRightFactor_ne_one : bigelowRightFactor ≠ 1 := by
  intro h
  have hexp := congrArg (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 4)) h
  rw [bigelowRightFactor_def, sq] at hexp
  simp only [map_mul, map_inv, map_one, exponentSum_five_sigma] at hexp
  have hadd := congrArg Multiplicative.toAdd hexp
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one] at hadd
  omega

/-! ### Private computable Laurent polynomial matrices for Burau commutation -/

private abbrev CPoly : Type := List (ℤ × ℤ)

private def intEqBool : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

private theorem intEqBool_eq : ∀ {x y : ℤ}, intEqBool x y = true → x = y
  | .ofNat _, .ofNat _, h => congrArg Int.ofNat (Nat.beq_eq.mp h)
  | .negSucc _, .negSucc _, h => congrArg Int.negSucc (Nat.beq_eq.mp h)

private def intLtBool : ℤ → ℤ → Bool
  | .negSucc _, .ofNat _ => true
  | .ofNat a, .ofNat b => Nat.ble a.succ b
  | .negSucc a, .negSucc b => Nat.ble b.succ a
  | .ofNat _, .negSucc _ => false

private def cpolyEqBool : CPoly → CPoly → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => intEqBool x.1 y.1 && intEqBool x.2 y.2 && cpolyEqBool xs ys
  termination_by structural p => p

private theorem cpolyEqBool_eq : ∀ {p q : CPoly}, cpolyEqBool p q = true → p = q
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cpolyEqBool, Bool.and_eq_true] at h
    rw [intEqBool_eq h.1.1, intEqBool_eq h.1.2, cpolyEqBool_eq h.2]

private def evalCPoly {R : Type*} [CommRing R] (t : Rˣ) : CPoly → R
  | [] => 0
  | (c, d) :: rest => (c : R) * ((t ^ d : Rˣ) : R) + evalCPoly t rest

private def addCPolyAux (x : ℤ × ℤ) (xs : CPoly) (ih : CPoly → CPoly) : CPoly → CPoly
  | [] => x :: xs
  | y :: ys =>
    if intLtBool x.2 y.2 then
      x :: ih (y :: ys)
    else if intEqBool x.2 y.2 then
      if intEqBool (Int.add x.1 y.1) (.ofNat 0) then ih ys
      else (Int.add x.1 y.1, x.2) :: ih ys
    else
      y :: addCPolyAux x xs ih ys
  termination_by structural q => q

private theorem evalCPoly_addCPolyAux {R : Type*} [CommRing R] (t : Rˣ) (x : ℤ × ℤ)
    (xs : CPoly) (ih : CPoly → CPoly)
    (hih : ∀ q, evalCPoly t (ih q) = evalCPoly t xs + evalCPoly t q) (q : CPoly) :
    evalCPoly t (addCPolyAux x xs ih q) = evalCPoly t (x :: xs) + evalCPoly t q := by
  rcases x with ⟨c₁, d₁⟩
  have hadd (a b : ℤ) : Int.add a b = a + b := rfl
  have hz : Int.ofNat 0 = (0 : ℤ) := rfl
  induction q with
  | nil => simp [addCPolyAux, evalCPoly]
  | cons y ys ihq =>
    rcases y with ⟨c₂, d₂⟩
    simp only [addCPolyAux, hadd, hz]
    split_ifs with hlt heq hsum
    · simp only [evalCPoly, hih]; ring
    · rw [← intEqBool_eq heq]
      have hcz : (c₁ : R) + (c₂ : R) = 0 := by
        rw [← Int.cast_add, intEqBool_eq hsum, Int.cast_zero]
      simp only [evalCPoly, hih]
      calc
        evalCPoly t xs + evalCPoly t ys =
            ((c₁ : R) + (c₂ : R)) * ((t ^ d₁ : Rˣ) : R) +
              (evalCPoly t xs + evalCPoly t ys) := by rw [hcz, zero_mul, zero_add]
        _ = (c₁ : R) * ((t ^ d₁ : Rˣ) : R) + evalCPoly t xs +
              ((c₂ : R) * ((t ^ d₁ : Rˣ) : R) + evalCPoly t ys) := by ring
    · rw [← intEqBool_eq heq]
      simp only [evalCPoly, hih, Int.cast_add]; ring
    · simp only [evalCPoly, ihq]; ring

private def addCPoly : CPoly → CPoly → CPoly
  | [], q => q
  | x :: xs, q => addCPolyAux x xs (addCPoly xs) q
  termination_by structural p => p

private theorem evalCPoly_addCPoly {R : Type*} [CommRing R] (t : Rˣ) (p : CPoly) :
    ∀ q : CPoly, evalCPoly t (addCPoly p q) = evalCPoly t p + evalCPoly t q := by
  induction p with
  | nil => intro q; simp [addCPoly, evalCPoly]
  | cons x xs ih => intro q; exact evalCPoly_addCPolyAux t x xs (addCPoly xs) ih q

private def mulTermCPoly (c : ℤ) (d : ℤ) (p : CPoly) : CPoly :=
  if intEqBool c (.ofNat 0) then []
  else p.map (fun x ↦ (Int.mul c x.1, Int.add d x.2))

private theorem evalCPoly_map_mulTerm {R : Type*} [CommRing R] (t : Rˣ) (c d : ℤ) (p : CPoly) :
    evalCPoly t (p.map (fun x ↦ (Int.mul c x.1, Int.add d x.2))) =
      (c : R) * ((t ^ d : Rˣ) : R) * evalCPoly t p := by
  have hm (a b : ℤ) : Int.mul a b = a * b := rfl
  have ha (a b : ℤ) : Int.add a b = a + b := rfl
  induction p with
  | nil => simp [evalCPoly]
  | cons x rest ih =>
    rcases x with ⟨c', d'⟩
    rw [List.map_cons, evalCPoly, evalCPoly, ih, hm, ha, Int.cast_mul, _root_.zpow_add,
      Units.val_mul]
    ring

private theorem evalCPoly_mulTermCPoly {R : Type*} [CommRing R] (t : Rˣ) (c d : ℤ) (p : CPoly) :
    evalCPoly t (mulTermCPoly c d p) = (c : R) * ((t ^ d : Rˣ) : R) * evalCPoly t p := by
  have hz : Int.ofNat 0 = (0 : ℤ) := rfl
  simp only [mulTermCPoly, hz]
  split_ifs with hc
  · rw [intEqBool_eq hc]; simp [evalCPoly]
  · exact evalCPoly_map_mulTerm t c d p

private def mulCPoly (p q : CPoly) : CPoly :=
  p.foldr (fun x acc ↦ addCPoly (mulTermCPoly x.1 x.2 q) acc) []

private theorem evalCPoly_mulCPoly {R : Type*} [CommRing R] (t : Rˣ) (p q : CPoly) :
    evalCPoly t (mulCPoly p q) = evalCPoly t p * evalCPoly t q := by
  induction p with
  | nil => simp [mulCPoly, evalCPoly]
  | cons x rest ih =>
    rcases x with ⟨c, d⟩
    rw [mulCPoly, List.foldr_cons, ← mulCPoly, evalCPoly_addCPoly, evalCPoly_mulTermCPoly,
      ih, evalCPoly]
    ring

private structure CVec5 where
  (e0 e1 e2 e3 e4 : CPoly)

private def CVec5.ofFn (f : Fin 5 → CPoly) : CVec5 := ⟨f 0, f 1, f 2, f 3, f 4⟩

private def CVec5.get (v : CVec5) : Fin 5 → CPoly
  | ⟨0, _⟩ => v.e0 | ⟨1, _⟩ => v.e1 | ⟨2, _⟩ => v.e2 | ⟨3, _⟩ => v.e3 | ⟨4, _⟩ => v.e4

private def cvec5EqBool : CVec5 → CVec5 → Bool
  | ⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩ =>
    cpolyEqBool a0 b0 && cpolyEqBool a1 b1 && cpolyEqBool a2 b2 &&
      cpolyEqBool a3 b3 && cpolyEqBool a4 b4

private theorem cvec5EqBool_eq : ∀ {u v : CVec5}, cvec5EqBool u v = true → u = v
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, h => by
    simp only [cvec5EqBool, Bool.and_eq_true] at h
    rw [cpolyEqBool_eq h.1.1.1.1, cpolyEqBool_eq h.1.1.1.2, cpolyEqBool_eq h.1.1.2,
      cpolyEqBool_eq h.1.2, cpolyEqBool_eq h.2]

private structure CMat5 where
  (r0 r1 r2 r3 r4 : CVec5)

private def CMat5.ofFn (f : Fin 5 → Fin 5 → CPoly) : CMat5 :=
  ⟨CVec5.ofFn (f 0), CVec5.ofFn (f 1), CVec5.ofFn (f 2), CVec5.ofFn (f 3), CVec5.ofFn (f 4)⟩

private def CMat5.get (M : CMat5) : Fin 5 → Fin 5 → CPoly
  | ⟨0, _⟩ => M.r0.get | ⟨1, _⟩ => M.r1.get | ⟨2, _⟩ => M.r2.get
  | ⟨3, _⟩ => M.r3.get | ⟨4, _⟩ => M.r4.get

private theorem CMat5.get_ofFn (f : Fin 5 → Fin 5 → CPoly) (i j : Fin 5) :
    (CMat5.ofFn f).get i j = f i j := by
  fin_cases i <;> fin_cases j <;> rfl

private def cmat5EqBool : CMat5 → CMat5 → Bool
  | ⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩ =>
    cvec5EqBool a0 b0 && cvec5EqBool a1 b1 && cvec5EqBool a2 b2 &&
      cvec5EqBool a3 b3 && cvec5EqBool a4 b4

private theorem cmat5EqBool_eq : ∀ {A B : CMat5}, cmat5EqBool A B = true → A = B
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, h => by
    simp only [cmat5EqBool, Bool.and_eq_true] at h
    rw [cvec5EqBool_eq h.1.1.1.1, cvec5EqBool_eq h.1.1.1.2, cvec5EqBool_eq h.1.1.2,
      cvec5EqBool_eq h.1.2, cvec5EqBool_eq h.2]

private def idCMat5 : CMat5 :=
  ⟨⟨[(1, 0)], [], [], [], []⟩,
   ⟨[], [(1, 0)], [], [], []⟩,
   ⟨[], [], [(1, 0)], [], []⟩,
   ⟨[], [], [], [(1, 0)], []⟩,
   ⟨[], [], [], [], [(1, 0)]⟩⟩

private def dotCVec5 : CVec5 → CVec5 → CPoly
  | ⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩ =>
    addCPoly (mulCPoly a0 b0)
      (addCPoly (mulCPoly a1 b1)
        (addCPoly (mulCPoly a2 b2)
          (addCPoly (mulCPoly a3 b3) (mulCPoly a4 b4))))

private def transposeCMat5 : CMat5 → CMat5
  | ⟨⟨b00, b01, b02, b03, b04⟩,
     ⟨b10, b11, b12, b13, b14⟩,
     ⟨b20, b21, b22, b23, b24⟩,
     ⟨b30, b31, b32, b33, b34⟩,
     ⟨b40, b41, b42, b43, b44⟩⟩ =>
    ⟨⟨b00, b10, b20, b30, b40⟩,
     ⟨b01, b11, b21, b31, b41⟩,
     ⟨b02, b12, b22, b32, b42⟩,
     ⟨b03, b13, b23, b33, b43⟩,
     ⟨b04, b14, b24, b34, b44⟩⟩

private def mulRowCMat5 (r : CVec5) : CMat5 → CVec5
  | ⟨c0, c1, c2, c3, c4⟩ =>
    ⟨dotCVec5 r c0, dotCVec5 r c1, dotCVec5 r c2, dotCVec5 r c3, dotCVec5 r c4⟩

private def mulCMat5 (A B : CMat5) : CMat5 :=
  match A, transposeCMat5 B with
  | ⟨r0, r1, r2, r3, r4⟩, BT@⟨_, _, _, _, _⟩ =>
    ⟨mulRowCMat5 r0 BT, mulRowCMat5 r1 BT, mulRowCMat5 r2 BT,
     mulRowCMat5 r3 BT, mulRowCMat5 r4 BT⟩

private theorem mulCMat5_get (A B : CMat5) (i j : Fin 5) :
    (mulCMat5 A B).get i j =
      addCPoly (mulCPoly (A.get i 0) (B.get 0 j))
        (addCPoly (mulCPoly (A.get i 1) (B.get 1 j))
          (addCPoly (mulCPoly (A.get i 2) (B.get 2 j))
            (addCPoly (mulCPoly (A.get i 3) (B.get 3 j))
              (mulCPoly (A.get i 4) (B.get 4 j))))) := by
  rcases A with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩,
    ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩
  rcases B with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩,
    ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩
  fin_cases i <;> fin_cases j <;> rfl

private def evalCMat5 {R : Type*} [CommRing R] (t : Rˣ) (M : CMat5) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j ↦ evalCPoly t (M.get i j)

private theorem evalCMat5_idCMat5 {R : Type*} [CommRing R] (t : Rˣ) : evalCMat5 t idCMat5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalCMat5, idCMat5, CMat5.get, CVec5.get, evalCPoly]

private theorem evalCMat5_mulCMat5 {R : Type*} [CommRing R] (t : Rˣ) (A B : CMat5) :
    evalCMat5 t (mulCMat5 A B) = evalCMat5 t A * evalCMat5 t B := by
  ext i j
  simp only [evalCMat5, Matrix.of_apply, mulCMat5_get, evalCPoly_addCPoly,
    evalCPoly_mulCPoly, Matrix.mul_apply, Fin.sum_univ_five]
  ring

private theorem evalCMat5_eq_inv_of_mul_eq_id {R : Type*} [CommRing R] (t : Rˣ)
    {A B : CMat5} {g : GL (Fin 5) R}
    (hB : evalCMat5 t B = (g : Matrix (Fin 5) (Fin 5) R))
    (hmul : mulCMat5 A B = idCMat5) :
    evalCMat5 t A = ((g⁻¹ : GL (Fin 5) R) : Matrix (Fin 5) (Fin 5) R) := by
  have hm : evalCMat5 t A * (g : Matrix (Fin 5) (Fin 5) R) = 1 := by
    rw [← hB, ← evalCMat5_mulCMat5, hmul, evalCMat5_idCMat5]
  have hgi : (g : Matrix (Fin 5) (Fin 5) R) * ((g⁻¹ : GL (Fin 5) R) : Matrix (Fin 5) (Fin 5) R) =
      1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    evalCMat5 t A = evalCMat5 t A *
        ((g : Matrix (Fin 5) (Fin 5) R) * ((g⁻¹ : GL (Fin 5) R) : Matrix (Fin 5) (Fin 5) R)) := by
      rw [hgi, Matrix.mul_one]
    _ = (evalCMat5 t A * (g : Matrix (Fin 5) (Fin 5) R)) *
        ((g⁻¹ : GL (Fin 5) R) : Matrix (Fin 5) (Fin 5) R) := by rw [Matrix.mul_assoc]
    _ = ((g⁻¹ : GL (Fin 5) R) : Matrix (Fin 5) (Fin 5) R) := by rw [hm, Matrix.one_mul]

private def burauPosEntry (i : Fin 4) (a b : Fin 5) : CPoly :=
  if a = i.castSucc then
    if b = i.castSucc then [(1, 0), (-1, 1)] else if b = i.succ then [(1, 1)] else []
  else if a = i.succ then
    if b = i.castSucc then [(1, 0)] else []
  else if a = b then [(1, 0)] else []

private def burauNegEntry (i : Fin 4) (a b : Fin 5) : CPoly :=
  if a = i.castSucc then
    if b = i.succ then [(1, 0)] else []
  else if a = i.succ then
    if b = i.castSucc then [(1, -1)] else if b = i.succ then [(-1, -1), (1, 0)] else []
  else if a = b then [(1, 0)] else []

private def burauStepCMat (c : SignedCrossing 4) : CMat5 :=
  CMat5.ofFn fun a b ↦ if c.2 then burauPosEntry c.1 a b else burauNegEntry c.1 a b

private theorem evalCMat5_burauStepCMat_true {R : Type*} [CommRing R] (t : Rˣ) (i : Fin 4) :
    evalCMat5 t (burauStepCMat (i, true)) =
      (TauCeti.KnotTheory.burau 5 t (TauCeti.BraidGroup.sigma i) : Matrix (Fin 5) (Fin 5) R) := by
  have hs : i.castSucc = TauCeti.BraidGroup.strand (n := 5) i :=
    Fin.ext (by simp [TauCeti.BraidGroup.val_strand])
  have hss : i.succ = TauCeti.BraidGroup.strandSucc (n := 5) i :=
    Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc])
  have hne : TauCeti.BraidGroup.strand (n := 5) i ≠ TauCeti.BraidGroup.strandSucc (n := 5) i :=
    TauCeti.BraidGroup.strand_ne_strandSucc (n := 5) i
  ext a b
  simp only [evalCMat5, Matrix.of_apply, burauStepCMat, CMat5.get_ofFn, ↓reduceIte, burauPosEntry,
    hs, hss, TauCeti.KnotTheory.burau_sigma, TauCeti.KnotTheory.coe_burauGL]
  rcases eq_or_ne a (TauCeti.BraidGroup.strand (n := 5) i) with rfl | ha
  · simp only [↓reduceIte]
    rcases eq_or_ne b (TauCeti.BraidGroup.strand (n := 5) i) with rfl | hb
    · simp only [↓reduceIte, evalCPoly, zpow_zero, Units.val_one, zpow_one,
        TauCeti.KnotTheory.burauMatrix_apply_strand_strand]
      ring
    · rcases eq_or_ne b (TauCeti.BraidGroup.strandSucc (n := 5) i) with rfl | hb'
      · simp [hne.symm, evalCPoly]
      · simp [hb, hb.symm, hb', evalCPoly, TauCeti.KnotTheory.burauMatrix_apply,
          TauCeti.KnotTheory.burauRow_apply]
  · simp only [ite_eq_right ha]
    rcases eq_or_ne a (TauCeti.BraidGroup.strandSucc (n := 5) i) with rfl | ha'
    · simp only [↓reduceIte]
      rcases eq_or_ne b (TauCeti.BraidGroup.strand (n := 5) i) with rfl | hb
      · simp [evalCPoly]
      · rcases eq_or_ne b (TauCeti.BraidGroup.strandSucc (n := 5) i) with rfl | hb'
        · simp [hne.symm, evalCPoly]
        · simp [hb, hb', hb'.symm, evalCPoly, TauCeti.KnotTheory.burauMatrix_apply,
            TauCeti.KnotTheory.burauRow_apply]
    · simp only [ite_eq_right ha',
        TauCeti.KnotTheory.burauMatrix_apply_of_ne (n := 5) (t : R) i ha ha']
      split_ifs <;> simp [evalCPoly]

private theorem mulCMat5_burauStepCMat_false_true (i : Fin 4) :
    mulCMat5 (burauStepCMat (i, false)) (burauStepCMat (i, true)) = idCMat5 :=
  cmat5EqBool_eq (by revert i; decide)

private theorem evalCMat5_burauStepCMat_false {R : Type*} [CommRing R] (t : Rˣ) (i : Fin 4) :
    evalCMat5 t (burauStepCMat (i, false)) =
      (TauCeti.KnotTheory.burau 5 t (TauCeti.BraidGroup.sigma i)⁻¹ : Matrix (Fin 5) (Fin 5) R) := by
  rw [map_inv]
  exact evalCMat5_eq_inv_of_mul_eq_id t (evalCMat5_burauStepCMat_true t i)
    (mulCMat5_burauStepCMat_false_true i)

private def psi1Val : CMat5 :=
  ⟨⟨[(1, 0), (-1, 1), (1, 2)], [(1, 1), (-2, 2), (1, 3)],
    [(1, 2), (-2, 3), (1, 4)], [(1, 3), (-1, 4)], []⟩,
   ⟨[(1, 0), (-2, 1), (1, 2)], [(2, 1), (-3, 2), (1, 3)],
    [(2, 2), (-2, 3), (1, 4)], [(1, 3), (-1, 4)], []⟩,
   ⟨[], [(1, 0), (-1, 1), (1, 2), (-1, 3)], [], [], [(1, 1), (-1, 2), (1, 3)]⟩,
   ⟨[(1, -1), (-1, 0)], [(-1, -1), (3, 0), (-3, 1), (2, 2), (-1, 3)],
    [(1, 1), (-1, 2)], [(1, 2)], [(-1, 0), (2, 1), (-2, 2), (1, 3)]⟩,
   ⟨[], [(1, 0), (-1, 1), (1, 2)], [], [], [(1, 1), (-1, 2)]⟩⟩

private def psi1InvVal : CMat5 :=
  ⟨⟨[(1, -1)], [], [(-1, -1), (2, 0), (-1, 1)], [(-1, 0), (1, 1)], []⟩,
   ⟨[], [], [(-1, -2), (1, -1)], [], [(1, -2), (-1, -1), (1, 0)]⟩,
   ⟨[], [(1, -2)], [(1, -3), (-3, -2), (3, -1), (-1, 0)],
    [(-1, -1), (1, 0)], [(-1, -3), (2, -2), (-2, -1), (1, 0)]⟩,
   ⟨[(-1, -4), (1, -3)], [(-1, -3), (1, -2)], [(1, -4), (-3, -2), (3, -1), (-1, 0)],
    [(1, -3), (-1, -1), (1, 0)], [(-1, -3), (2, -2), (-2, -1), (1, 0)]⟩,
   ⟨[], [], [(1, -3), (-1, -2), (1, -1)], [], [(-1, -3), (1, -2), (-1, -1), (1, 0)]⟩⟩

private def psi2Val : CMat5 :=
  ⟨⟨[(1, 0), (-1, 1), (1, 3), (-1, 4)], [(2, 1), (-2, 2), (1, 3)],
    [(-1, 1), (2, 2), (-2, 3), (1, 4)], [], []⟩,
   ⟨[(1, 0), (-1, 1), (1, 3), (-1, 4), (1, 5)],
    [(-1, 0), (3, 1), (-3, 2), (2, 3), (-1, 4)],
    [(1, 0), (-2, 1), (3, 2), (-3, 3), (2, 4), (-1, 5)], [], []⟩,
   ⟨[(1, 0), (-2, 1), (1, 2), (1, 3), (-2, 4), (1, 5)],
    [(-1, 0), (3, 1), (-4, 2), (3, 3), (-1, 4)],
    [(1, 0), (-2, 1), (3, 2), (-4, 3), (3, 4), (-1, 5)],
    [(1, 1), (-1, 2), (1, 3), (-1, 4), (1, 5), (-1, 6)],
    [(1, 2), (-1, 3), (1, 4), (-1, 5), (1, 6)]⟩,
   ⟨[], [], [], [(1, 0), (-1, 1), (1, 2), (-1, 3), (1, 4)], [(1, 1), (-1, 2), (1, 3), (-1, 4)]⟩,
   ⟨[(1, -1), (-1, 0), (1, 2), (-1, 3)], [(-1, -1), (2, 0), (-2, 1), (1, 2)],
    [(1, -1), (-1, 0), (2, 1), (-2, 2), (1, 3)],
    [(-1, -1), (2, 0), (-2, 1), (2, 2), (-2, 3), (1, 4)],
    [(-1, 0), (2, 1), (-2, 2), (2, 3), (-1, 4)]⟩⟩

private def psi2InvVal : CMat5 :=
  ⟨⟨[(-1, -3), (1, -2)], [(1, -4), (-1, -2), (1, -1)], [],
    [(-1, -4), (2, -3), (-1, -2), (-1, -1), (2, 0), (-1, 1)],
    [(-1, -3), (1, -2), (-1, 0), (1, 1)]⟩,
   ⟨[(1, -4), (-2, -3), (2, -2), (-1, -1), (1, 0)],
    [(-1, -5), (1, -4), (-1, -2), (1, -1)], [],
    [(1, -5), (-3, -4), (4, -3), (-3, -2), (1, -1)],
    [(1, -4), (-2, -3), (2, -2), (-1, -1)]⟩,
   ⟨[(1, -4), (-2, -3), (2, -2), (-1, -1)],
    [(-1, -5), (1, -4), (-1, -2), (1, -1)], [],
    [(1, -5), (-3, -4), (4, -3), (-3, -2), (1, -1), (1, 0), (-1, 1)],
    [(1, -4), (-2, -3), (2, -2), (-1, -1), (1, 1)]⟩,
   ⟨[], [], [(-1, -5), (1, -4), (-1, -3), (1, -2)],
    [(1, -5), (-2, -4), (3, -3), (-3, -2), (2, -1)],
    [(1, -4), (-2, -3), (2, -2), (-2, -1), (1, 0)]⟩,
   ⟨[], [], [(1, -6), (-1, -5), (1, -4), (-1, -3), (1, -2)],
    [(-1, -6), (2, -5), (-3, -4), (3, -3), (-3, -2), (2, -1)],
    [(-1, -5), (2, -4), (-2, -3), (2, -2), (-2, -1), (1, 0)]⟩⟩

private theorem psi1Tree_eq :
    mulCMat5
      (mulCMat5
        (mulCMat5 (burauStepCMat (2, false)) (burauStepCMat (1, true)))
        (mulCMat5 (mulCMat5 (burauStepCMat (0, true)) (burauStepCMat (0, true)))
          (burauStepCMat (1, true))))
      (mulCMat5
        (mulCMat5 (burauStepCMat (3, true))
          (mulCMat5 (burauStepCMat (3, true)) (burauStepCMat (3, true))))
        (mulCMat5 (burauStepCMat (2, true)) (burauStepCMat (1, true)))) = psi1Val :=
  cmat5EqBool_eq (by decide)

private theorem psi1InvVal_mul_psi1Val : mulCMat5 psi1InvVal psi1Val = idCMat5 :=
  cmat5EqBool_eq (by decide)

private theorem psi2Tree_eq :
    mulCMat5
      (mulCMat5
        (mulCMat5
          (mulCMat5 (burauStepCMat (3, false)) (burauStepCMat (2, true)))
          (mulCMat5 (burauStepCMat (1, true)) (burauStepCMat (0, false))))
        (mulCMat5
          (mulCMat5 (burauStepCMat (0, false)) (burauStepCMat (1, true)))
          (mulCMat5 (burauStepCMat (0, true)) (burauStepCMat (0, true)))))
      (mulCMat5
        (mulCMat5
          (mulCMat5 (burauStepCMat (1, true)) (burauStepCMat (1, true)))
          (mulCMat5 (burauStepCMat (0, true)) (burauStepCMat (3, true))))
        (mulCMat5
          (mulCMat5 (burauStepCMat (3, true)) (burauStepCMat (3, true)))
          (mulCMat5 (burauStepCMat (3, true)) (burauStepCMat (3, true))))) = psi2Val :=
  cmat5EqBool_eq (by decide)

private theorem psi2InvVal_mul_psi2Val : mulCMat5 psi2InvVal psi2Val = idCMat5 :=
  cmat5EqBool_eq (by decide)

private def leftVal : CMat5 :=
  mulCMat5 (mulCMat5 psi1InvVal (burauStepCMat (3, true))) psi1Val

private def rightCoreTree : CMat5 :=
  mulCMat5
    (mulCMat5
      (mulCMat5 (burauStepCMat (3, true)) (burauStepCMat (2, true)))
      (mulCMat5 (burauStepCMat (1, true)) (burauStepCMat (0, true))))
    (mulCMat5
      (mulCMat5 (burauStepCMat (0, true)) (burauStepCMat (1, true)))
      (mulCMat5 (burauStepCMat (2, true)) (burauStepCMat (3, true))))

private def rightVal : CMat5 :=
  mulCMat5 (mulCMat5 psi2InvVal rightCoreTree) psi2Val

private def checkLeftRightCommute : Bool :=
  match leftVal, rightVal with
  | L@⟨_, _, _, _, _⟩, R@⟨_, _, _, _, _⟩ =>
    cmat5EqBool (mulCMat5 L R) (mulCMat5 R L)

private theorem checkLeftRightCommute_eq_true : checkLeftRightCommute = true := by decide

private theorem leftVal_comm_rightVal :
    mulCMat5 leftVal rightVal = mulCMat5 rightVal leftVal := by
  have h := checkLeftRightCommute_eq_true
  unfold checkLeftRightCommute at h
  generalize leftVal = L at h ⊢
  generalize rightVal = R at h ⊢
  cases L; cases R
  exact cmat5EqBool_eq h

private theorem evalCMat5_psi1Val {R : Type*} [CommRing R] (t : Rˣ) :
    evalCMat5 t psi1Val =
      (TauCeti.KnotTheory.burau 5 t bigelowPsi1 : Matrix (Fin 5) (Fin 5) R) := by
  rw [← psi1Tree_eq, bigelowPsi1_def]
  simp only [evalCMat5_mulCMat5, evalCMat5_burauStepCMat_true, evalCMat5_burauStepCMat_false,
    pow_succ, pow_zero, one_mul, map_mul, Units.val_mul, Matrix.mul_assoc]

private theorem evalCMat5_leftVal {R : Type*} [CommRing R] (t : Rˣ) :
    evalCMat5 t leftVal =
      (TauCeti.KnotTheory.burau 5 t bigelowLeftFactor : Matrix (Fin 5) (Fin 5) R) := by
  have hinv : evalCMat5 t psi1InvVal =
      ((TauCeti.KnotTheory.burau 5 t bigelowPsi1)⁻¹ : GL (Fin 5) R) :=
    evalCMat5_eq_inv_of_mul_eq_id t (evalCMat5_psi1Val t) psi1InvVal_mul_psi1Val
  rw [leftVal, bigelowLeftFactor_def, evalCMat5_mulCMat5, evalCMat5_mulCMat5, hinv,
    evalCMat5_burauStepCMat_true, evalCMat5_psi1Val, map_mul, map_mul, map_inv,
    Units.val_mul, Units.val_mul]

private theorem evalCMat5_psi2Val {R : Type*} [CommRing R] (t : Rˣ) :
    evalCMat5 t psi2Val =
      (TauCeti.KnotTheory.burau 5 t bigelowPsi2 : Matrix (Fin 5) (Fin 5) R) := by
  rw [← psi2Tree_eq, bigelowPsi2_def]
  simp only [evalCMat5_mulCMat5, evalCMat5_burauStepCMat_true, evalCMat5_burauStepCMat_false,
    _root_.zpow_neg, zpow_ofNat, pow_succ, pow_zero, one_mul, _root_.mul_inv_rev,
    map_mul, Units.val_mul, Matrix.mul_assoc]

private theorem evalCMat5_rightVal {R : Type*} [CommRing R] (t : Rˣ) :
    evalCMat5 t rightVal =
      (TauCeti.KnotTheory.burau 5 t bigelowRightFactor : Matrix (Fin 5) (Fin 5) R) := by
  have hinv : evalCMat5 t psi2InvVal =
      ((TauCeti.KnotTheory.burau 5 t bigelowPsi2)⁻¹ : GL (Fin 5) R) :=
    evalCMat5_eq_inv_of_mul_eq_id t (evalCMat5_psi2Val t) psi2InvVal_mul_psi2Val
  rw [rightVal, rightCoreTree, bigelowRightFactor_def]
  simp only [evalCMat5_mulCMat5, hinv, evalCMat5_burauStepCMat_true, evalCMat5_psi2Val,
    sq, map_mul, map_inv, Units.val_mul, Matrix.mul_assoc]

/-! ### Kernel of the unreduced and reduced Burau representations -/

/-- Bigelow's 5-strand pure braid lies in the kernel of the unreduced Burau representation over
every commutative ring `R` and every unit `t : Rˣ`. -/
theorem burau_five_bigelowBraid {R : Type*} [CommRing R] (t : Rˣ) :
    TauCeti.KnotTheory.burau 5 t bigelowBraid = 1 := by
  have hcomm :
      TauCeti.KnotTheory.burau 5 t bigelowLeftFactor *
        TauCeti.KnotTheory.burau 5 t bigelowRightFactor =
      TauCeti.KnotTheory.burau 5 t bigelowRightFactor *
        TauCeti.KnotTheory.burau 5 t bigelowLeftFactor := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ← evalCMat5_leftVal, ← evalCMat5_rightVal,
      ← evalCMat5_mulCMat5, leftVal_comm_rightVal, evalCMat5_mulCMat5]
  rw [bigelowBraid_eq_mul_commutator, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm]
  group

private theorem reducedBurau_eq_one_of_burau_eq_one {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ)
    {b : TauCeti.BraidGroup (n + 1)} (hb : TauCeti.KnotTheory.burau (n + 1) t b = 1) :
    TauCeti.KnotTheory.reducedBurau n t b = 1 := by
  ext x j
  simp [TauCeti.KnotTheory.reducedBurau_apply, hb]

private theorem reducedBurauCol_eq_one_of_burau_eq_one {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ)
    {b : TauCeti.BraidGroup n} (hb : TauCeti.KnotTheory.burau n t b = 1) :
    TauCeti.KnotTheory.reducedBurauCol n t b = 1 := by
  apply Units.ext
  rw [TauCeti.KnotTheory.reducedBurauCol_eq, hb, Units.val_one, Matrix.mul_one,
    TauCeti.KnotTheory.burauCoordMatrix_mul_burauColMatrix, Units.val_one]

/-- Bigelow's 5-strand pure braid lies in the kernel of the reduced Burau representation in tail
coordinates over every commutative ring `R` and every unit `t : Rˣ`. -/
theorem reducedBurau_four_bigelowBraid {R : Type*} [CommRing R] (t : Rˣ) :
    TauCeti.KnotTheory.reducedBurau 4 t bigelowBraid = 1 :=
  reducedBurau_eq_one_of_burau_eq_one t (burau_five_bigelowBraid t)

/-- Bigelow's 5-strand pure braid lies in the kernel of the reduced Burau matrix homomorphism in
the Burau-column basis over every commutative ring `R` and every unit `t : Rˣ`. -/
theorem reducedBurauCol_five_bigelowBraid {R : Type*} [CommRing R] (t : Rˣ) :
    TauCeti.KnotTheory.reducedBurauCol 5 t bigelowBraid = 1 :=
  reducedBurauCol_eq_one_of_burau_eq_one t (burau_five_bigelowBraid t)

private theorem vecMul_single_last_burau_strandIncl {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ)
    (b : TauCeti.BraidGroup (n + 1)) :
    Pi.single (Fin.last (n + 1)) (1 : R) ᵥ*
        (TauCeti.KnotTheory.burau (n + 2) t (TauCeti.BraidGroup.strandIncl b) :
          Matrix (Fin (n + 2)) (Fin (n + 2)) R) =
      Pi.single (Fin.last (n + 1)) (1 : R) := by
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [TauCeti.BraidGroup.strandIncl_sigma, TauCeti.KnotTheory.burau_sigma,
      TauCeti.KnotTheory.coe_burauGL, TauCeti.KnotTheory.vecMul_burauMatrix,
      TauCeti.KnotTheory.dotProduct_burauCol, TauCeti.BraidGroup.strand_castSucc,
      TauCeti.BraidGroup.strandSucc_castSucc]
    simp
  | one => rw [map_one, map_one, Units.val_one, Matrix.vecMul_one]
  | mul b b' hb hb' => rw [map_mul, map_mul, Units.val_mul, ← Matrix.vecMul_vecMul, hb, hb']
  | inv b hb =>
    have hmul :
        (Pi.single (Fin.last (n + 1)) (1 : R) ᵥ*
          (TauCeti.KnotTheory.burau (n + 2) t (TauCeti.BraidGroup.strandIncl b) :
            Matrix (Fin (n + 2)) (Fin (n + 2)) R)) ᵥ*
          (TauCeti.KnotTheory.burau (n + 2) t (TauCeti.BraidGroup.strandIncl b⁻¹) :
            Matrix (Fin (n + 2)) (Fin (n + 2)) R) =
          Pi.single (Fin.last (n + 1)) (1 : R) := by
      rw [Matrix.vecMul_vecMul, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel,
        map_one, map_one, Units.val_one, Matrix.vecMul_one]
    rwa [hb] at hmul

private theorem burau_strandIncl_eq_one_of_burau_eq_one {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ)
    {b : TauCeti.BraidGroup (n + 1)} (hb : TauCeti.KnotTheory.burau (n + 1) t b = 1) :
    TauCeti.KnotTheory.burau (n + 2) t (TauCeti.BraidGroup.strandIncl b) = 1 := by
  apply Units.ext
  ext u v
  refine Fin.lastCases ?_ (fun a ↦ ?_) u
  · have hrow := congrFun (vecMul_single_last_burau_strandIncl t b) v
    simp only [Matrix.single_vecMul, Pi.smul_apply, one_smul, Matrix.row_apply,
      Pi.single_apply] at hrow
    rw [hrow, Units.val_one, Matrix.one_apply]
    rcases eq_or_ne v (Fin.last (n + 1)) with rfl | hv
    · simp
    · simp [hv, hv.symm]
  · refine Fin.lastCases ?_ (fun c ↦ ?_) v
    · have hcol := congrFun (TauCeti.KnotTheory.col_burau_strandIncl_last t b) a.castSucc
      simpa only [Matrix.col_apply, Units.val_one, Matrix.one_apply, Pi.single_apply] using hcol
    · have hsub := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦ M a c)
        (TauCeti.KnotTheory.submatrix_burau_strandIncl t b)
      simpa only [Matrix.submatrix_apply, hb, Units.val_one, Matrix.one_apply,
        Fin.castSucc_inj] using hsub

/-- The 6-strand inclusion of Bigelow's pure braid lies in the kernel of the unreduced 6-strand
Burau representation over every commutative ring `R` and every unit `t : Rˣ`. -/
theorem burau_six_bigelowBraidSix {R : Type*} [CommRing R] (t : Rˣ) :
    TauCeti.KnotTheory.burau 6 t bigelowBraidSix = 1 :=
  burau_strandIncl_eq_one_of_burau_eq_one t (burau_five_bigelowBraid t)

/-- The 6-strand inclusion of Bigelow's pure braid lies in the kernel of the reduced 6-strand
Burau representation in tail coordinates over every commutative ring `R` and every unit `t : Rˣ`. -/
theorem reducedBurau_five_bigelowBraidSix {R : Type*} [CommRing R] (t : Rˣ) :
    TauCeti.KnotTheory.reducedBurau 5 t bigelowBraidSix = 1 :=
  reducedBurau_eq_one_of_burau_eq_one t (burau_six_bigelowBraidSix t)

/-- The 6-strand inclusion of Bigelow's pure braid lies in the kernel of the reduced 6-strand
Burau matrix homomorphism in the Burau-column basis over every commutative ring `R` and every unit
`t : Rˣ`. -/
theorem reducedBurauCol_six_bigelowBraidSix {R : Type*} [CommRing R] (t : Rˣ) :
    TauCeti.KnotTheory.reducedBurauCol 6 t bigelowBraidSix = 1 :=
  reducedBurauCol_eq_one_of_burau_eq_one t (burau_six_bigelowBraidSix t)

end Papers.arxiv_2602_07890
