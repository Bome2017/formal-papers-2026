module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22524.BinarySize
public import Papers.arxiv_2607_22524.SignMagnitude
public import Papers.arxiv_2607_22524.Bezout
public import Papers.arxiv_2607_22524.MatrixExec
public import Papers.arxiv_2607_22524.HermiteKernel
public import Papers.arxiv_2607_22524.PrincipalHnf

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One Smith Pass, Costed Divisibility Searches, Clearing, Injection, and Smith Bounds

Formalizes the closed Smith pass, stabilization, and outer Smith recurrences (Sections 7.2--7.4,
Appendix A.3), one Smith pass (`smithPassPure`, `smithPassExec`), costed divisibility decision
and searches (`dividesDecExec`, `searchBelowPivotExec`, `searchLowerRightExec`), exact first-column
clearing (`clearFirstColumnExec`), and lower-right witness injection (`injectWitnessExec`) for
Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form
in Lean 4* (`arXiv:2607.22524`).

## Main definitions

* `passTransformRaw`, `passTransformWidth`, `passBound`, `searchBound`, `clearBound`,
  `injectBound`, `stabFactorWidth`, `stabCompWidth`, `stabTransformWidth`, `stabExecWidth`,
  `stabCompCost`, `levelBound`, `stabBound`, `smithTransformWidth`, `smithWorkBound`,
  `workWidth`, `closedExecBound`, `certWidthBound`, `outputEntryWidth`: closed recurrences
  `eq:passtransformapp`, `eq:passbound`--`eq:outputentry`.
* `smithPassPure`, `smithPassExec`: two-phase Smith pass (bounded-column HNF + transposed
  prepared principal HNF + four-product certificate composition).
* `dividesDecExec`, `searchBelowPivotPure`, `searchBelowPivotExec`, `clearFirstColumnPure`,
  `clearFirstColumnExec`, `searchLowerRightPure`, `searchLowerRightExec`, `injectWitnessPure`,
  `injectWitnessExec`: stabilization building blocks (Sections 3.4, 7.3).

## Main results

* `smithPassExec_val`, `smithPassExec_spec`: alignment, two-sided certificate, positive normalized
  pivot dividing every first-column entry, cleared first row, matrix width `≤ δ`, multiplier width
  `≤ t₀`, and trace cost `≤ Pass(k, b, δ)`.
* `searchBelowPivotExec_spec`, `clearFirstColumnExec_spec`, `searchLowerRightExec_spec`,
  `injectWitnessExec_spec`: exact alignment, postconditions, width preservation, and cost bounds.

## References

* Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form
  in Lean 4*, `arXiv:2607.22524`, Sections 3.3--3.4, 7.2--7.4, Appendix A.3.
-/

public section

namespace Papers.arxiv_2607_22524

open scoped Matrix

/-! ### Closed pass, stabilization, and outer Smith bounds (Sections 7.2--7.4, Appendix A.3) -/

/-- Unrounded pass certificate width `t₀(k, b, δ)` (`eq:passtransformapp`). -/
@[expose] def passTransformRaw (k b δ : ℕ) : ℕ :=
  let bL := colMatrixWidth (k + 1) b
  max (max (colMulWidth (k + 1) b) (colInvWidth (k + 1) b))
    (max (passMulWidth k bL δ) (passInvWidth k bL δ))

/-- Phase width `t(k, b, δ) = max 1 (t₀(k, b, δ))` used in pass certificate composition. -/
@[expose] def passTransformWidth (k b δ : ℕ) : ℕ :=
  max 1 (passTransformRaw k b δ)

/-- One Smith pass cost bound `Pass(k, b, δ)` (`eq:passbound`). -/
@[expose] def passBound (k b δ : ℕ) : ℕ :=
  let t := passTransformWidth k b δ
  columnBound (k + 1) b +
    preparedBound (k + 1) (colMatrixWidth (k + 1) b) +
    compBound (k + 1) t t

/-- Cost of one divisibility decision `Search(w) = 2 + DivCost(w, w)` (`eq:searchbound`). -/
@[expose] def searchBound (w : ℕ) : ℕ :=
  2 + divCost w w

/-- Cost of clearing the first column `Clear(d, w)` (`eq:clearbound`). -/
@[expose] def clearBound (d w : ℕ) : ℕ :=
  (d - 1) * divCost w w + matMulBound d (w + 1) w

/-- Cost of witness injection `Inject(d, w) = MatMul(d, w, 1)` (`eq:injectbound`). -/
@[expose] def injectBound (d w : ℕ) : ℕ :=
  matMulBound d w 1

/-- Single stabilization factor width `F(k, w) = max(t₀(k, w + 1, w), w + 1)`
(`eq:stabfactor`). -/
@[expose] def stabFactorWidth (k w : ℕ) : ℕ :=
  max (passTransformRaw k (w + 1) w) (w + 1)

/-- Single stabilization composition step width `W_comp(k, w) = (k + 1).size + F(k, w)`
(`eq:stabcompositionwidth`). -/
@[expose] def stabCompWidth (k w : ℕ) : ℕ :=
  (k + 1).size + stabFactorWidth k w

/-- Full stabilization certificate width `R(d, w) = (3 * w + 2) * W_comp(d - 1, w)`
(`eq:stabtransformwidth`). -/
@[expose] def stabTransformWidth (d w : ℕ) : ℕ :=
  (3 * w + 2) * stabCompWidth (d - 1) w

/-- Stabilization execution composition width `t_s(d, w) = d.size + 2 * R(d, w)`
(`eq:stabexecwidth`). -/
@[expose] def stabExecWidth (d w : ℕ) : ℕ :=
  d.size + 2 * stabTransformWidth d w

/-- Stabilization composition cost `Comp_s(d, w) = Comp(d, t_s(d, w), t_s(d, w))`
(`eq:stabcompcost`). -/
@[expose] def stabCompCost (d w : ℕ) : ℕ :=
  compBound d (stabExecWidth d w) (stabExecWidth d w)

/-- Per-descent-level stabilization cost `Level(d, w)` (`eq:levelbound`). -/
@[expose] def levelBound (d w : ℕ) : ℕ :=
  (d - 1) * searchBound w +
    (d - 1) ^ 2 * searchBound w +
    passBound (d - 1) (w + 1) w +
    clearBound d w +
    injectBound d w +
    3 * stabCompCost d w

/-- Full stabilization cost bound `Stab(d, w) = (w + 1) * Level(d, w)` (`eq:stabbound`). -/
@[expose] def stabBound (d w : ℕ) : ℕ :=
  (w + 1) * levelBound d w

/-- Outer Smith accumulated certificate width `Tr(d, w)` (`eq:transformrec0`--`eq:transformrec`). -/
@[expose] def smithTransformWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, w => (d + 1).size + stabTransformWidth (d + 1) w + max 1 (smithTransformWidth d w)

/-- Outer Smith arithmetic work bound `Smith(d, w)` (`eq:smithrec0`--`eq:smithrec`). -/
@[expose] def smithWorkBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, w =>
      stabBound (d + 1) w +
        smithWorkBound d w +
        compBound (d + 1) (stabTransformWidth (d + 1) w) (max 1 (smithTransformWidth d w))

/-- Top-level work width `W(n, b) = max(b, D(n, b))` (`eq:workwidth`). -/
@[expose] def workWidth (n b : ℕ) : ℕ :=
  max b (detWidthBound n b)

/-- Two-parameter closed execution work bound `Exec(n, b) = Smith(n, W(n, b))`
(`eq:closedexec`). -/
@[expose] def closedExecBound (n b : ℕ) : ℕ :=
  smithWorkBound n (workWidth n b)

/-- Top-level certificate width `Cert(n, b) = Tr(n, W(n, b))` (`eq:certbound`). -/
@[expose] def certWidthBound (n b : ℕ) : ℕ :=
  smithTransformWidth n (workWidth n b)

/-- Common output-entry width `b_out(n, b) = max(D(n, b), Cert(n, b))` (`eq:outputentry`). -/
@[expose] def outputEntryWidth (n b : ℕ) : ℕ :=
  max (detWidthBound n b) (certWidthBound n b)

/-! ### Monotonicity lemmas for pass and Smith bounds -/

/-- Monotonicity of `passTransformRaw`. -/
theorem passTransformRaw_mono {k₁ k₂ b₁ b₂ δ₁ δ₂ : ℕ}
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hδ : δ₁ ≤ δ₂) :
    passTransformRaw k₁ b₁ δ₁ ≤ passTransformRaw k₂ b₂ δ₂ := by
  unfold passTransformRaw
  have hk1 : k₁ + 1 ≤ k₂ + 1 := by omega
  have hbc := colMatrixWidth_mono hk1 hb
  exact max_le_max
    (max_le_max (colMulWidth_mono hk1 hb) (colInvWidth_mono hk1 hb))
    (max_le_max (passMulWidth_mono hk hbc hδ) (passInvWidth_mono hk hbc hδ))

/-- Monotonicity of `passTransformWidth`. -/
theorem passTransformWidth_mono {k₁ k₂ b₁ b₂ δ₁ δ₂ : ℕ}
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hδ : δ₁ ≤ δ₂) :
    passTransformWidth k₁ b₁ δ₁ ≤ passTransformWidth k₂ b₂ δ₂ :=
  max_le_max (le_refl 1) (passTransformRaw_mono hk hb hδ)

/-- Monotonicity of `passBound`. -/
theorem passBound_mono {k₁ k₂ b₁ b₂ δ₁ δ₂ : ℕ}
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (hδ : δ₁ ≤ δ₂) :
    passBound k₁ b₁ δ₁ ≤ passBound k₂ b₂ δ₂ := by
  unfold passBound
  dsimp only
  have hk1 : k₁ + 1 ≤ k₂ + 1 := by omega
  have ht := passTransformWidth_mono hk hb hδ
  have h1 := columnBound_mono hk1 hb
  have h2 := preparedBound_mono hk1 (colMatrixWidth_mono hk1 hb)
  have h3 := compBound_mono hk1 ht ht
  omega

/-- Monotonicity of `searchBound`. -/
theorem searchBound_mono {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) : searchBound w₁ ≤ searchBound w₂ := by
  unfold searchBound
  have := divCost_mono hw hw
  omega

/-- Monotonicity of `clearBound`. -/
theorem clearBound_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    clearBound d₁ w₁ ≤ clearBound d₂ w₂ := by
  unfold clearBound
  have h1 := Nat.mul_le_mul (show d₁ - 1 ≤ d₂ - 1 by omega) (divCost_mono hw hw)
  have h2 := matMulBound_mono hd (show w₁ + 1 ≤ w₂ + 1 by omega) hw
  omega

/-- Monotonicity of `injectBound`. -/
theorem injectBound_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    injectBound d₁ w₁ ≤ injectBound d₂ w₂ :=
  matMulBound_mono hd hw (le_refl 1)

/-- Monotonicity of `stabFactorWidth`. -/
theorem stabFactorWidth_mono {k₁ k₂ w₁ w₂ : ℕ} (hk : k₁ ≤ k₂) (hw : w₁ ≤ w₂) :
    stabFactorWidth k₁ w₁ ≤ stabFactorWidth k₂ w₂ :=
  max_le_max (passTransformRaw_mono hk (by omega) hw) (by omega)

/-- Monotonicity of `stabCompWidth`. -/
theorem stabCompWidth_mono {k₁ k₂ w₁ w₂ : ℕ} (hk : k₁ ≤ k₂) (hw : w₁ ≤ w₂) :
    stabCompWidth k₁ w₁ ≤ stabCompWidth k₂ w₂ := by
  unfold stabCompWidth
  have hs := Nat.size_le_size (show k₁ + 1 ≤ k₂ + 1 by omega)
  have hf := stabFactorWidth_mono hk hw
  omega

/-- Monotonicity of `stabTransformWidth`. -/
theorem stabTransformWidth_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    stabTransformWidth d₁ w₁ ≤ stabTransformWidth d₂ w₂ :=
  Nat.mul_le_mul (by omega) (stabCompWidth_mono (by omega) hw)

/-- Monotonicity of `stabExecWidth`. -/
theorem stabExecWidth_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    stabExecWidth d₁ w₁ ≤ stabExecWidth d₂ w₂ := by
  unfold stabExecWidth
  have hs := Nat.size_le_size hd
  have hr := stabTransformWidth_mono hd hw
  omega

/-- Monotonicity of `stabCompCost`. -/
theorem stabCompCost_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    stabCompCost d₁ w₁ ≤ stabCompCost d₂ w₂ :=
  compBound_mono hd (stabExecWidth_mono hd hw) (stabExecWidth_mono hd hw)

/-- Monotonicity of `levelBound`. -/
theorem levelBound_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    levelBound d₁ w₁ ≤ levelBound d₂ w₂ := by
  unfold levelBound
  have h1 := Nat.mul_le_mul (show d₁ - 1 ≤ d₂ - 1 by omega) (searchBound_mono hw)
  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left (show d₁ - 1 ≤ d₂ - 1 by omega) 2)
    (searchBound_mono hw)
  have h3 := passBound_mono (show d₁ - 1 ≤ d₂ - 1 by omega) (show w₁ + 1 ≤ w₂ + 1 by omega) hw
  have h4 := clearBound_mono hd hw
  have h5 := injectBound_mono hd hw
  have h6 := stabCompCost_mono hd hw
  omega

/-- Monotonicity of `stabBound`. -/
theorem stabBound_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    stabBound d₁ w₁ ≤ stabBound d₂ w₂ :=
  Nat.mul_le_mul (by omega) (levelBound_mono hd hw)

/-- Monotonicity of `smithTransformWidth` in both arguments. -/
theorem smithTransformWidth_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    smithTransformWidth d₁ w₁ ≤ smithTransformWidth d₂ w₂ := by
  have hright : ∀ d, smithTransformWidth d w₁ ≤ smithTransformWidth d w₂ := by
    intro d
    induction d with
    | zero => exact le_refl 0
    | succ k ih =>
      simp only [smithTransformWidth]
      have hr := stabTransformWidth_mono (le_refl (k + 1)) hw
      have hm := max_le_max (le_refl 1) ih
      omega
  have hleft : ∀ a b, a ≤ b → smithTransformWidth a w₂ ≤ smithTransformWidth b w₂ := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero hab
      subst this; exact le_refl 0
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · have h1 := ih (Nat.le_of_lt_succ hlt)
        simp only [smithTransformWidth]
        have : smithTransformWidth k w₂ ≤ max 1 (smithTransformWidth k w₂) := le_max_right _ _
        omega
  exact le_trans (hright d₁) (hleft d₁ d₂ hd)

/-- Monotonicity of `smithWorkBound` in both arguments. -/
theorem smithWorkBound_mono {d₁ d₂ w₁ w₂ : ℕ} (hd : d₁ ≤ d₂) (hw : w₁ ≤ w₂) :
    smithWorkBound d₁ w₁ ≤ smithWorkBound d₂ w₂ := by
  have hright : ∀ d, smithWorkBound d w₁ ≤ smithWorkBound d w₂ := by
    intro d
    induction d with
    | zero => exact le_refl 0
    | succ k ih =>
      simp only [smithWorkBound]
      have hs := stabBound_mono (le_refl (k + 1)) hw
      have hc := compBound_mono (le_refl (k + 1))
        (stabTransformWidth_mono (le_refl (k + 1)) hw)
        (max_le_max (le_refl 1) (smithTransformWidth_mono (le_refl k) hw))
      omega
  have hleft : ∀ a b, a ≤ b → smithWorkBound a w₂ ≤ smithWorkBound b w₂ := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero hab
      subst this; exact le_refl 0
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · have h1 := ih (Nat.le_of_lt_succ hlt)
        simp only [smithWorkBound]
        omega
  exact le_trans (hright d₁) (hleft d₁ d₂ hd)

/-! ### Semantic equations and width/cost comparisons for stabilization and Smith bounds -/

/-- Base case `Tr(0, w) = 0` (`eq:transformrec0`). -/
@[simp] theorem smithTransformWidth_zero (w : ℕ) : smithTransformWidth 0 w = 0 := rfl

/-- Step case `Tr(d + 1, w) = (d + 1).size + R(d + 1, w) + max 1 (Tr(d, w))`
(`eq:transformrec`). -/
theorem smithTransformWidth_succ (d w : ℕ) :
    smithTransformWidth (d + 1) w =
      (d + 1).size + stabTransformWidth (d + 1) w + max 1 (smithTransformWidth d w) := rfl

/-- Base case `Smith(0, w) = 0` (`eq:smithrec0`). -/
@[simp] theorem smithWorkBound_zero (w : ℕ) : smithWorkBound 0 w = 0 := rfl

/-- Step case `Smith(d + 1, w)` (`eq:smithrec`). -/
theorem smithWorkBound_succ (d w : ℕ) :
    smithWorkBound (d + 1) w =
      stabBound (d + 1) w + smithWorkBound d w +
        compBound (d + 1) (stabTransformWidth (d + 1) w)
          (max 1 (smithTransformWidth d w)) := rfl

/-- Stabilization width comparison `F(k, w) ≤ W_comp(k, w)`. -/
theorem stabFactorWidth_le_stabCompWidth (k w : ℕ) :
    stabFactorWidth k w ≤ stabCompWidth k w := by
  unfold stabCompWidth; omega

/-- Stabilization width comparison `R(d, w) ≤ t_s(d, w)`. -/
theorem stabTransformWidth_le_stabExecWidth (d w : ℕ) :
    stabTransformWidth d w ≤ stabExecWidth d w := by
  unfold stabExecWidth; omega

/-- Stabilization certificate width at `k + 1`: `R(k + 1, w) = (3 * w + 2) * W_comp(k, w)`. -/
theorem stabTransformWidth_succ (k w : ℕ) :
    stabTransformWidth (k + 1) w = (3 * w + 2) * stabCompWidth k w := by
  unfold stabTransformWidth; simp

/-- One certificate composition step adds one copy of `W_comp(k, w)`:
`(k + 1).size + F(k, w) + c * W_comp(k, w) = (c + 1) * W_comp(k, w)`. -/
theorem stabCompWidth_add_mul (k w c : ℕ) :
    (k + 1).size + stabFactorWidth k w + c * stabCompWidth k w =
      (c + 1) * stabCompWidth k w := by
  unfold stabCompWidth; ring

/-- Direct-repeat stabilization branch cost fits inside `Level(k + 1, w)`. -/
theorem levelBound_ge_direct (k w : ℕ) :
    k * searchBound w + passBound k (w + 1) w + stabCompCost (k + 1) w ≤
      levelBound (k + 1) w := by
  unfold levelBound; simp; omega

/-- Stable-return stabilization branch cost fits inside `Level(k + 1, w)`. -/
theorem levelBound_ge_stable (k w : ℕ) :
    k * searchBound w + clearBound (k + 1) w + k ^ 2 * searchBound w ≤
      levelBound (k + 1) w := by
  unfold levelBound; simp; omega

/-- Injection-repeat stabilization branch cost equals `Level(k + 1, w)`. -/
theorem levelBound_eq_inject (k w : ℕ) :
    k * searchBound w + clearBound (k + 1) w + k ^ 2 * searchBound w +
      injectBound (k + 1) w + passBound k (w + 1) w + 3 * stabCompCost (k + 1) w =
      levelBound (k + 1) w := by
  unfold levelBound; simp; omega

/-- Initial pass plus final composition fits inside `Level(k + 1, w)`. -/
theorem levelBound_ge_pass_comp (k w : ℕ) :
    passBound k (w + 1) w + stabCompCost (k + 1) w ≤ levelBound (k + 1) w := by
  unfold levelBound; simp; omega

/-- Full stabilization cost splits as `w * Level(d, w) + Level(d, w) = Stab(d, w)`. -/
theorem stabBound_eq_add_mul (d w : ℕ) :
    w * levelBound d w + levelBound d w = stabBound d w := by
  unfold stabBound; rw [Nat.succ_mul]

/-! ### One Smith pass (Sections 3.3, 7.2, Appendix A.3) -/

/-- Pure one Smith pass on a positive-dimensional nonsingular matrix `A`:
1. bounded-column HNF on `A`;
2. prepared principal HNF on the transpose of the result, transposed back to right multipliers;
3. pure certificate composition. -/
def smithPassPure {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hA : A.det ≠ 0) :
    SmithData (k + 1) :=
  let col := boundedColumnHnfPure A
  have hcol_valid : HnfStateValid A col := by
    dsimp only [col]
    rw [← boundedColumnHnfExec_val A]
    exact (boundedColumnHnfExec A).valid
  have hB1T_det : col.matᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hcol_valid.det_ne_zero hA
  let prep := preparedPrincipalHnfPure col.matᵀ hB1T_det
  let d1 : SmithData (k + 1) := ⟨col.mat, col.mul, col.inv, 1, 1⟩
  let d2 : SmithData (k + 1) := ⟨prep.matᵀ, 1, 1, prep.mulᵀ, prep.invᵀ⟩
  certComposePure d1 d2

/-- Instrumented one Smith pass returning `(SmithData (k + 1), trace)` (Sections 3.3, 6.2). -/
def smithPassExec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hA : A.det ≠ 0) :
    SmithData (k + 1) × List ArithCharge :=
  let col := boundedColumnHnfExec A
  have hB1T_det : col.state.matᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact col.valid.det_ne_zero hA
  let prep := preparedPrincipalHnfExec col.state.matᵀ hB1T_det
  let d1 : SmithData (k + 1) := ⟨col.state.mat, col.state.mul, col.state.inv, 1, 1⟩
  let d2 : SmithData (k + 1) := ⟨prep.1.matᵀ, 1, 1, prep.1.mulᵀ, prep.1.invᵀ⟩
  let comp := certComposeExec d1 d2
  (comp.1, col.trace ++ prep.2 ++ comp.2)

/-- Alignment: `smithPassExec` computes the exact same five matrices as `smithPassPure`. -/
theorem smithPassExec_val {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (hA : A.det ≠ 0) :
    (smithPassExec A hA).1 = smithPassPure A hA := by
  unfold smithPassExec smithPassPure
  dsimp only
  rw [certComposeExec_val]
  have hcol : (boundedColumnHnfExec A).state = boundedColumnHnfPure A := boundedColumnHnfExec_val A
  simp only [hcol, preparedPrincipalHnfExec_val]

/-- Full specification of `smithPassExec` for a nonsingular `(k + 1) × (k + 1)` matrix `A`
with `matrixBitLength A ≤ b` and `integerBitLength A.det ≤ δ`:
two-sided certificate, positive normalized pivot dividing every first-column entry of `A`,
cleared first row, output width `≤ δ`, all four multipliers bounded by `t₀(k, b, δ)`,
and trace cost `≤ Pass(k, b, δ)` (`eq:passbound`). -/
theorem smithPassExec_spec {k b δ : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : A.det ≠ 0) (hb : matrixBitLength A ≤ b) (hδ : integerBitLength A.det ≤ δ) :
    let res := smithPassExec A hA
    IsTwoSidedCert A res.1 ∧
    0 < res.1.smith 0 0 ∧
    (∀ j : Fin (k + 1), j ≠ 0 → res.1.smith 0 j = 0) ∧
    (∀ i : Fin (k + 1), res.1.smith 0 0 ∣ A i 0) ∧
    matrixBitLength res.1.smith ≤ δ ∧
    matrixBitLength res.1.leftMul ≤ passTransformRaw k b δ ∧
    matrixBitLength res.1.leftInv ≤ passTransformRaw k b δ ∧
    matrixBitLength res.1.rightMul ≤ passTransformRaw k b δ ∧
    matrixBitLength res.1.rightInv ≤ passTransformRaw k b δ ∧
    traceCost res.2 ≤ passBound k b δ := by
  have hcol := boundedColumnHnfExec_spec hA hb
  set col := boundedColumnHnfExec A
  have hB1_det : col.state.mat.det ≠ 0 := hcol.1.det_ne_zero hA
  have hB1T_det : col.state.matᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hB1T_bl : matrixBitLength col.state.matᵀ ≤ colMatrixWidth (k + 1) b := by
    rw [matrixBitLength_transpose]; exact hcol.2.2.1
  have hB1T_det_bl : integerBitLength col.state.matᵀ.det ≤ δ := by
    rw [Matrix.det_transpose]
    change col.state.mat.det.natAbs.size ≤ δ
    rw [hcol.1.natAbs_det_eq]
    exact hδ
  have hprep := preparedPrincipalHnfExec_spec hB1T_det hB1T_bl hB1T_det_bl
  set prep := preparedPrincipalHnfExec col.state.matᵀ hB1T_det
  set d1 : SmithData (k + 1) := ⟨col.state.mat, col.state.mul, col.state.inv, 1, 1⟩
  set d2 : SmithData (k + 1) := ⟨prep.1.matᵀ, 1, 1, prep.1.mulᵀ, prep.1.invᵀ⟩
  have hd1_cert : IsTwoSidedCert A d1 :=
    IsTwoSidedCert.mk_of_forward (by simp [d1, hcol.1.mul_eq])
      hcol.1.inv_mul hcol.1.mul_inv (Matrix.one_mul 1) (Matrix.one_mul 1)
  have hd2_cert : IsTwoSidedCert col.state.mat d2 := by
    refine IsTwoSidedCert.mk_of_forward ?_ (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
    · dsimp only [d2]
      rw [Matrix.one_mul, ← Matrix.transpose_transpose col.state.mat, ← Matrix.transpose_mul,
        hprep.1.mul_eq]
    · dsimp only [d2]
      rw [← Matrix.transpose_mul, hprep.1.mul_inv, Matrix.transpose_one]
    · dsimp only [d2]
      rw [← Matrix.transpose_mul, hprep.1.inv_mul, Matrix.transpose_one]
  set comp := certComposeExec d1 d2
  have hcomp_eq : comp.1 = certComposePure d1 d2 := certComposeExec_val d1 d2
  have hcomp_cert : IsTwoSidedCert A comp.1 := by
    rw [hcomp_eq]; exact certComposePure_cert hd1_cert hd2_cert
  have hsmith_eq : comp.1.smith = prep.1.matᵀ := by
    rw [hcomp_eq]; simp [d2]
  have hlm_eq : comp.1.leftMul = col.state.mul := by
    rw [hcomp_eq]; simp [d1, d2]
  have hli_eq : comp.1.leftInv = col.state.inv := by
    rw [hcomp_eq]; simp [d1, d2]
  have hrm_eq : comp.1.rightMul = prep.1.mulᵀ := by
    rw [hcomp_eq]; simp [d1, d2]
  have hri_eq : comp.1.rightInv = prep.1.invᵀ := by
    rw [hcomp_eq]; simp [d1, d2]
  have h00_pos : 0 < comp.1.smith 0 0 := by
    rw [hsmith_eq]; exact hprep.2.1.diag_pos 0
  have hrow0 : ∀ j : Fin (k + 1), j ≠ 0 → comp.1.smith 0 j = 0 := by
    intro j hj
    rw [hsmith_eq]
    exact hprep.2.1.lower_zero (Fin.pos_of_ne_zero hj)
  have hdvd_col0 : ∀ i : Fin (k + 1), comp.1.smith 0 0 ∣ A i 0 := by
    have hB1_00 : col.state.mat 0 0 = comp.1.smith 0 0 * prep.1.invᵀ 0 0 := by
      have hback := congr_fun (congr_fun hd2_cert.backward 0) 0
      dsimp only [d2] at hback
      rw [Matrix.one_mul, Matrix.mul_apply] at hback
      rw [Finset.sum_eq_single 0] at hback
      · rw [← hsmith_eq] at hback; exact hback.symm
      · intro c _ hc
        have h0c : prep.1.matᵀ 0 c = 0 := by rw [← hsmith_eq]; exact hrow0 c hc
        rw [h0c, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hdvd_B1 : comp.1.smith 0 0 ∣ col.state.mat 0 0 := ⟨prep.1.invᵀ 0 0, hB1_00⟩
    intro i
    exact dvd_trans hdvd_B1 ((hcol.2.1 (Nat.succ_pos k)).2.2 i)
  have hsmith_bl : matrixBitLength comp.1.smith ≤ δ := by
    rw [hsmith_eq, matrixBitLength_transpose]; exact hprep.2.2.1
  have hprep_muls := hprep.2.2.2.1 k rfl
  have hlm_bl : matrixBitLength comp.1.leftMul ≤ passTransformRaw k b δ := by
    rw [hlm_eq]
    exact le_trans hcol.2.2.2.1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hli_bl : matrixBitLength comp.1.leftInv ≤ passTransformRaw k b δ := by
    rw [hli_eq]
    exact le_trans hcol.2.2.2.2.1 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hrm_bl : matrixBitLength comp.1.rightMul ≤ passTransformRaw k b δ := by
    rw [hrm_eq, matrixBitLength_transpose]
    exact le_trans hprep_muls.1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hri_bl : matrixBitLength comp.1.rightInv ≤ passTransformRaw k b δ := by
    rw [hri_eq, matrixBitLength_transpose]
    exact le_trans hprep_muls.2 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcost : traceCost (col.trace ++ prep.2 ++ comp.2) ≤ passBound k b δ := by
    set t := passTransformWidth k b δ
    have h1_le_t : 1 ≤ t := le_max_left 1 _
    have ht0_le_t : passTransformRaw k b δ ≤ t := le_max_right 1 _
    have hcomp_c : traceCost comp.2 ≤
        compBound (k + 1) (passTransformWidth k b δ) (passTransformWidth k b δ) :=
      certComposeExec_cost_le
        (le_trans hcol.2.2.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht0_le_t))
        (le_trans hcol.2.2.2.2.1
          (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht0_le_t))
        (le_trans (matrixBitLength_one_le (k + 1)) h1_le_t)
        (le_trans (matrixBitLength_one_le (k + 1)) h1_le_t)
        (le_trans (matrixBitLength_one_le (k + 1)) h1_le_t)
        (le_trans (matrixBitLength_one_le (k + 1)) h1_le_t)
        (le_trans (by rw [matrixBitLength_transpose]; exact hprep_muls.1)
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht0_le_t))
        (le_trans (by rw [matrixBitLength_transpose]; exact hprep_muls.2)
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht0_le_t))
    have hc1 : traceCost col.trace ≤ columnBound (k + 1) b := hcol.2.2.2.2.2
    have hc2 : traceCost prep.2 ≤ preparedBound (k + 1) (colMatrixWidth (k + 1) b) :=
      hprep.2.2.2.2
    simp only [traceCost_append]
    unfold passBound
    dsimp only
    omega
  exact ⟨hcomp_cert, h00_pos, hrow0, hdvd_col0, hsmith_bl,
    hlm_bl, hli_bl, hrm_bl, hri_bl, hcost⟩

/-! ### Costed divisibility searches, clearing, and injection (Sections 3.4, 7.3) -/

/-- Instrumented divisibility decision `p ∣ a` (`eq:searchbound`): one zero test on `p`,
followed by either a zero test on `a` (if `p = 0`) or a `divMod` run and remainder zero test
(if `p ≠ 0`). -/
def dividesDecExec (p a : ℤ) : Bool × List ArithCharge :=
  if p = 0 then
    (decide (a = 0), [.zeroTest p, .zeroTest a])
  else
    let dm := signMagnitudeDivModRun a p
    (decide (dm.rem = 0), [.zeroTest p, .divMod a p dm rfl, .zeroTest dm.rem])

/-- Value correctness of `dividesDecExec`: returns `true` iff `p ∣ a`. -/
theorem dividesDecExec_val (p a : ℤ) :
    (dividesDecExec p a).1 = decide (p ∣ a) := by
  unfold dividesDecExec
  by_cases hp : p = 0
  · subst hp
    simp [zero_dvd_iff]
  · simp only [hp, ↓reduceIte]
    have hdm := signMagnitudeDivModRun_val a p
    rw [hdm.2, decide_eq_decide]
    exact Int.dvd_iff_emod_eq_zero.symm

/-- Cost bound of `dividesDecExec`: `≤ 2 + DivCost(w, w) = Search(w)` (`eq:searchbound`). -/
theorem dividesDecExec_cost_le {p a : ℤ} {w : ℕ}
    (hp : integerBitLength p ≤ w) (ha : integerBitLength a ≤ w) :
    traceCost (dividesDecExec p a).2 ≤ searchBound w := by
  unfold dividesDecExec searchBound
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte, traceCost_cons, traceCost_nil, ArithCharge.cost_zeroTest]
    omega
  · simp only [hp0, ↓reduceIte, traceCost_cons, traceCost_nil, ArithCharge.cost_zeroTest,
      ArithCharge.cost_divMod]
    have hdm := le_trans (signMagnitudeDivModRun_cost_le a p) (divCost_mono ha hp)
    omega

/-- Pure below-pivot search scanning rows `1, ..., m` of column `0` for an entry not
divisible by `A 0 0`. -/
def searchBelowPivotPure {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (m : ℕ) → m ≤ k → Option (Fin (k + 1))
  | 0, _ => none
  | m + 1, hm =>
      match searchBelowPivotPure A m (Nat.le_of_succ_le hm) with
      | some r => some r
      | none =>
          let r : Fin (k + 1) := ⟨m + 1, by omega⟩
          if decide (A 0 0 ∣ A r 0) then none else some r

/-- Instrumented below-pivot search scanning rows `1, ..., m` of column `0`. -/
def searchBelowPivotExec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (m : ℕ) → m ≤ k → Option (Fin (k + 1)) × List ArithCharge
  | 0, _ => (none, [])
  | m + 1, hm =>
      let prev := searchBelowPivotExec A m (Nat.le_of_succ_le hm)
      match prev.1 with
      | some _ => prev
      | none =>
          let r : Fin (k + 1) := ⟨m + 1, by omega⟩
          let chk := dividesDecExec (A 0 0) (A r 0)
          if chk.1 then (none, prev.2 ++ chk.2) else (some r, prev.2 ++ chk.2)

/-- Full specification of `searchBelowPivotExec`: alignment with `searchBelowPivotPure`,
exact divisibility witness / exhaustiveness, and cost `≤ m * Search(w)`. -/
theorem searchBelowPivotExec_spec {k w : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : matrixBitLength A ≤ w) :
    ∀ (m : ℕ) (hm : m ≤ k),
      let res := searchBelowPivotExec A m hm
      res.1 = searchBelowPivotPure A m hm ∧
      (∀ r, res.1 = some r → r ≠ 0 ∧ ¬ A 0 0 ∣ A r 0) ∧
      (res.1 = none → ∀ r : Fin (k + 1), 0 < r.val → r.val ≤ m → A 0 0 ∣ A r 0) ∧
      traceCost res.2 ≤ m * searchBound w := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [searchBelowPivotExec, searchBelowPivotPure, traceCost_nil, zero_mul]
    exact ⟨trivial, fun _ h ↦ (by cases h), fun _ _ h1 h2 ↦ (by omega), le_refl 0⟩
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    simp only [searchBelowPivotExec, searchBelowPivotPure]
    rw [hprev.1]
    cases hp : searchBelowPivotPure A m (Nat.le_of_succ_le hm) with
    | some r =>
      dsimp only
      refine ⟨by rw [hprev.1, hp],
        fun r' hr' ↦ hprev.2.1 r' hr',
        fun h0 ↦ (by rw [hprev.1, hp] at h0; cases h0),
        le_trans hprev.2.2.2 (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩
    | none =>
      dsimp only
      set r : Fin (k + 1) := ⟨m + 1, by omega⟩
      set chk := dividesDecExec (A 0 0) (A r 0)
      have hchk_val : chk.1 = decide (A 0 0 ∣ A r 0) := dividesDecExec_val (A 0 0) (A r 0)
      have hchk_cost : traceCost chk.2 ≤ searchBound w :=
        dividesDecExec_cost_le
          (le_trans (integerBitLength_entry_le_matrixBitLength A 0 0) hA)
          (le_trans (integerBitLength_entry_le_matrixBitLength A r 0) hA)
      have htr : traceCost ((searchBelowPivotExec A m (Nat.le_of_succ_le hm)).2 ++ chk.2) ≤
          (m + 1) * searchBound w := by
        rw [traceCost_append, Nat.succ_mul]
        have hpc := hprev.2.2.2
        omega
      rw [hchk_val]
      by_cases hdvd : A 0 0 ∣ A r 0
      · simp only [decide_eq_true hdvd, ↓reduceIte]
        refine ⟨trivial, fun _ h ↦ (by cases h), ?_, htr⟩
        intro _ j hjpos hjle
        by_cases hjm : j.val ≤ m
        · exact hprev.2.2.1 (by rw [hprev.1, hp]) j hjpos hjm
        · have hjeq : j = r := by ext; change j.val = m + 1; omega
          subst hjeq; exact hdvd
      · simp only [decide_eq_false hdvd, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, ?_, fun h ↦ (by cases h), htr⟩
        intro r' hr'
        cases hr'
        exact ⟨by intro h0; have := congrArg Fin.val h0; simp [r] at this, hdvd⟩

/-- Pure shear-matrix generator for clearing column `0` below pivot `A 0 0`. -/
def clearShearMatrix {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if j = 0 then -(signMagnitudeDivModRun (A i 0) (A 0 0)).quot
    else 0

/-- Inverse of `clearShearMatrix A`. -/
def clearShearInv {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if j = 0 then (signMagnitudeDivModRun (A i 0) (A 0 0)).quot
    else 0

/-- Trace of the `k` quotient/remainder runs computing the clearing multipliers for rows `1..m`. -/
def clearDivTrace {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (m : ℕ) → m ≤ k → List ArithCharge
  | 0, _ => []
  | m + 1, hm =>
      let r : Fin (k + 1) := ⟨m + 1, by omega⟩
      clearDivTrace A m (Nat.le_of_succ_le hm) ++
        [.divMod (A r 0) (A 0 0) (signMagnitudeDivModRun (A r 0) (A 0 0)) rfl]

private theorem clearDivTrace_cost_le {k w : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : matrixBitLength A ≤ w) :
    ∀ (m : ℕ) (hm : m ≤ k), traceCost (clearDivTrace A m hm) ≤ m * divCost w w := by
  intro m
  induction m with
  | zero => intro _; simp [clearDivTrace]
  | succ m ih =>
    intro hm
    simp only [clearDivTrace, traceCost_append, traceCost_cons, traceCost_nil,
      ArithCharge.cost_divMod, Nat.succ_mul]
    have hprev := ih (Nat.le_of_succ_le hm)
    have hdm := le_trans (signMagnitudeDivModRun_cost_le (A ⟨m + 1, by omega⟩ 0) (A 0 0))
      (divCost_mono (le_trans (integerBitLength_entry_le_matrixBitLength A _ 0) hA)
        (le_trans (integerBitLength_entry_le_matrixBitLength A 0 0) hA))
    omega

/-- Pure first-column clearing returning `⟨E * A, E, E⁻¹, 1, 1⟩`. -/
def clearFirstColumnPure {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    SmithData (k + 1) :=
  ⟨clearShearMatrix A * A, clearShearMatrix A, clearShearInv A, 1, 1⟩

/-- Instrumented first-column clearing executing `k` `divMod` runs and one dense product
`matMulExec E A` (`eq:clearbound`). -/
def clearFirstColumnExec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    SmithData (k + 1) × List ArithCharge :=
  let dtr := clearDivTrace A k (le_refl k)
  let E := clearShearMatrix A
  let prod := matMulExec E A
  (⟨prod.1, E, clearShearInv A, 1, 1⟩, dtr ++ prod.2)

/-- Alignment: `clearFirstColumnExec` equals `clearFirstColumnPure`. -/
theorem clearFirstColumnExec_val {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (clearFirstColumnExec A).1 = clearFirstColumnPure A := by
  unfold clearFirstColumnExec clearFirstColumnPure
  dsimp only
  rw [matMulExec_val]

private theorem clearShear_mul_apply {k : ℕ} (A M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (i j : Fin (k + 1)) :
    (clearShearMatrix A * M) i j =
      if i = 0 then M 0 j
      else M i j - (signMagnitudeDivModRun (A i 0) (A 0 0)).quot * M 0 j := by
  rw [Matrix.mul_apply]
  by_cases hi0 : i = 0
  · subst hi0
    rw [Finset.sum_eq_single 0]
    · simp [clearShearMatrix]
    · intro r _ hr; simp [clearShearMatrix, hr, Ne.symm hr]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · rw [Finset.sum_eq_add 0 i (Ne.symm hi0)
        (fun r _ hr ↦ by simp [clearShearMatrix, Ne.symm hr.2, hr.1])
        (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [clearShearMatrix, Matrix.of_apply, hi0, ↓reduceIte, one_mul]
    ring

private theorem clearShear_inv_mul {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    clearShearInv A * clearShearMatrix A = 1 ∧ clearShearMatrix A * clearShearInv A = 1 := by
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_single 0]
      · by_cases hj0 : (0 : Fin (k + 1)) = j
        · subst hj0; simp [clearShearInv, clearShearMatrix]
        · simp [clearShearInv, clearShearMatrix, hj0, Ne.symm hj0]
      · intro r _ hr; simp [clearShearInv, hr, Ne.symm hr]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · rw [Finset.sum_eq_add 0 i (Ne.symm hi0)
          (fun r _ hr ↦ by simp [clearShearInv, Ne.symm hr.2, hr.1])
          (fun h ↦ absurd (Finset.mem_univ _) h)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hj0 : j = 0
      · subst hj0; simp [clearShearInv, clearShearMatrix, hi0]
      · by_cases hij : i = j
        · subst hij; simp [clearShearInv, clearShearMatrix, hi0, Ne.symm hi0]
        · simp [clearShearInv, clearShearMatrix, hi0, hj0, hij, Ne.symm hj0]
  · ext i j
    rw [clearShear_mul_apply]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : (0 : Fin (k + 1)) = j
      · subst hj0; simp [clearShearInv]
      · simp [clearShearInv, hj0, Ne.symm hj0]
    · by_cases hj0 : j = 0
      · subst hj0; simp [clearShearInv, hi0]
      · by_cases hij : i = j
        · subst hij; simp [clearShearInv, hi0, Ne.symm hi0]
        · simp [clearShearInv, hi0, hj0, hij, Ne.symm hj0]

/-- Full specification of `clearFirstColumnExec` when row `0` is cleared and `A 0 0` divides
every entry below it in column `0`: two-sided certificate, cleared row `0` and column `0`,
unchanged pivot and lower-right block, matrix width `≤ w`, multiplier widths `≤ w + 1`,
and cost `≤ Clear(k + 1, w)` (`eq:clearbound`). -/
theorem clearFirstColumnExec_spec {k w : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : matrixBitLength A ≤ w)
    (hrow0 : ∀ j : Fin (k + 1), j ≠ 0 → A 0 j = 0)
    (hdvd : ∀ i : Fin (k + 1), i ≠ 0 → A 0 0 ∣ A i 0) :
    let res := clearFirstColumnExec A
    IsTwoSidedCert A res.1 ∧
    res.1.smith 0 0 = A 0 0 ∧
    (∀ j : Fin (k + 1), j ≠ 0 → res.1.smith 0 j = 0) ∧
    (∀ i : Fin (k + 1), i ≠ 0 → res.1.smith i 0 = 0) ∧
    (∀ i j : Fin (k + 1), i ≠ 0 → j ≠ 0 → res.1.smith i j = A i j) ∧
    matrixBitLength res.1.smith ≤ w ∧
    matrixBitLength res.1.leftMul ≤ w + 1 ∧
    matrixBitLength res.1.leftInv ≤ w + 1 ∧
    matrixBitLength res.1.rightMul ≤ 1 ∧
    matrixBitLength res.1.rightInv ≤ 1 ∧
    traceCost res.2 ≤ clearBound (k + 1) w := by
  have hinv := clearShear_inv_mul A
  have hE_bl : matrixBitLength (clearShearMatrix A) ≤ w + 1 := by
    rw [matrixBitLength_le_iff]
    intro i j
    simp only [clearShearMatrix, Matrix.of_apply]
    split_ifs
    · simp
    · rw [integerBitLength_neg, (signMagnitudeDivModRun_val (A i 0) (A 0 0)).1]
      exact le_trans (Nat.size_le_size (natAbs_ediv_le (A i 0) (A 0 0)))
        (le_trans (integerBitLength_entry_le_matrixBitLength A i 0) (by omega))
    · simp
  have hEi_bl : matrixBitLength (clearShearInv A) ≤ w + 1 := by
    rw [matrixBitLength_le_iff]
    intro i j
    simp only [clearShearInv, Matrix.of_apply]
    split_ifs
    · simp
    · rw [(signMagnitudeDivModRun_val (A i 0) (A 0 0)).1]
      exact le_trans (Nat.size_le_size (natAbs_ediv_le (A i 0) (A 0 0)))
        (le_trans (integerBitLength_entry_le_matrixBitLength A i 0) (by omega))
    · simp
  set res := clearFirstColumnExec A
  have hval : res.1 = clearFirstColumnPure A := clearFirstColumnExec_val A
  have hcert : IsTwoSidedCert A res.1 := by
    rw [hval]
    exact IsTwoSidedCert.mk_of_forward (by simp [clearFirstColumnPure])
      hinv.1 hinv.2 (Matrix.one_mul 1) (Matrix.one_mul 1)
  have h00 : res.1.smith 0 0 = A 0 0 := by
    rw [hval]; simp [clearFirstColumnPure, clearShear_mul_apply]
  have hr0 : ∀ j : Fin (k + 1), j ≠ 0 → res.1.smith 0 j = 0 := by
    intro j hj
    rw [hval]; simp [clearFirstColumnPure, clearShear_mul_apply, hrow0 j hj]
  have hc0 : ∀ i : Fin (k + 1), i ≠ 0 → res.1.smith i 0 = 0 := by
    intro i hi
    rw [hval]
    simp only [clearFirstColumnPure, clearShear_mul_apply, hi, ↓reduceIte,
      (signMagnitudeDivModRun_val (A i 0) (A 0 0)).1]
    have hm : A i 0 / A 0 0 * A 0 0 = A i 0 := Int.ediv_mul_cancel (hdvd i hi)
    linarith
  have hlr : ∀ i j : Fin (k + 1), i ≠ 0 → j ≠ 0 → res.1.smith i j = A i j := by
    intro i j hi hj
    rw [hval]
    simp [clearFirstColumnPure, clearShear_mul_apply, hi, hrow0 j hj]
  have hsm_bl : matrixBitLength res.1.smith ≤ w := by
    rw [matrixBitLength_le_iff]
    intro i j
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; rw [h00]; exact le_trans (integerBitLength_entry_le_matrixBitLength A 0 0) hA
      · rw [hr0 j hj, integerBitLength_zero]; exact Nat.zero_le w
    · by_cases hj : j = 0
      · subst hj; rw [hc0 i hi, integerBitLength_zero]; exact Nat.zero_le w
      · rw [hlr i j hi hj]; exact le_trans (integerBitLength_entry_le_matrixBitLength A i j) hA
  have hcost : traceCost res.2 ≤ clearBound (k + 1) w := by
    simp only [res, clearFirstColumnExec, traceCost_append]
    have hd := clearDivTrace_cost_le hA k (le_refl k)
    have hm := matMulExec_cost_le hE_bl hA
    unfold clearBound
    have : k + 1 - 1 = k := by omega
    rw [this]
    omega
  refine ⟨hcert, h00, hr0, hc0, hlr, hsm_bl, ?_, ?_, ?_, ?_, hcost⟩
  · rw [hval]; exact hE_bl
  · rw [hval]; exact hEi_bl
  · rw [hval]; exact matrixBitLength_one_le (k + 1)
  · rw [hval]; exact matrixBitLength_one_le (k + 1)

/-- Pure inner scan of row `r` over columns `1, ..., c` for an entry not divisible by `A 0 0`. -/
private def searchLowerRowPure {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (r : Fin (k + 1)) : (c : ℕ) → c ≤ k → Option (Fin (k + 1))
  | 0, _ => none
  | c + 1, hc =>
      match searchLowerRowPure A r c (Nat.le_of_succ_le hc) with
      | some col => some col
      | none =>
          let col : Fin (k + 1) := ⟨c + 1, by omega⟩
          if decide (A 0 0 ∣ A r col) then none else some col

/-- Instrumented inner scan of row `r` over columns `1, ..., c`. -/
private def searchLowerRowExec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (r : Fin (k + 1)) : (c : ℕ) → c ≤ k → Option (Fin (k + 1)) × List ArithCharge
  | 0, _ => (none, [])
  | c + 1, hc =>
      let prev := searchLowerRowExec A r c (Nat.le_of_succ_le hc)
      match prev.1 with
      | some _ => prev
      | none =>
          let col : Fin (k + 1) := ⟨c + 1, by omega⟩
          let chk := dividesDecExec (A 0 0) (A r col)
          if chk.1 then (none, prev.2 ++ chk.2) else (some col, prev.2 ++ chk.2)

private theorem searchLowerRowExec_spec {k w : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : matrixBitLength A ≤ w) (r : Fin (k + 1)) :
    ∀ (c : ℕ) (hc : c ≤ k),
      let res := searchLowerRowExec A r c hc
      res.1 = searchLowerRowPure A r c hc ∧
      (∀ col, res.1 = some col → col ≠ 0 ∧ ¬ A 0 0 ∣ A r col) ∧
      (res.1 = none → ∀ col : Fin (k + 1), 0 < col.val → col.val ≤ c → A 0 0 ∣ A r col) ∧
      traceCost res.2 ≤ c * searchBound w := by
  intro c
  induction c with
  | zero =>
    intro hc
    simp only [searchLowerRowExec, searchLowerRowPure, traceCost_nil, zero_mul]
    exact ⟨trivial, fun _ h ↦ (by cases h), fun _ _ h1 h2 ↦ (by omega), le_refl 0⟩
  | succ c ih =>
    intro hc
    have hprev := ih (Nat.le_of_succ_le hc)
    simp only [searchLowerRowExec, searchLowerRowPure]
    rw [hprev.1]
    cases hp : searchLowerRowPure A r c (Nat.le_of_succ_le hc) with
    | some col =>
      dsimp only
      refine ⟨by rw [hprev.1, hp],
        fun col' h' ↦ hprev.2.1 col' h',
        fun h0 ↦ (by rw [hprev.1, hp] at h0; cases h0),
        le_trans hprev.2.2.2 (Nat.mul_le_mul_right _ (Nat.le_succ c))⟩
    | none =>
      dsimp only
      set col : Fin (k + 1) := ⟨c + 1, by omega⟩
      set chk := dividesDecExec (A 0 0) (A r col)
      have hchk_val : chk.1 = decide (A 0 0 ∣ A r col) := dividesDecExec_val (A 0 0) (A r col)
      have hchk_cost : traceCost chk.2 ≤ searchBound w :=
        dividesDecExec_cost_le
          (le_trans (integerBitLength_entry_le_matrixBitLength A 0 0) hA)
          (le_trans (integerBitLength_entry_le_matrixBitLength A r col) hA)
      have htr : traceCost ((searchLowerRowExec A r c (Nat.le_of_succ_le hc)).2 ++ chk.2) ≤
          (c + 1) * searchBound w := by
        rw [traceCost_append, Nat.succ_mul]
        have hpc := hprev.2.2.2
        omega
      rw [hchk_val]
      by_cases hdvd : A 0 0 ∣ A r col
      · simp only [decide_eq_true hdvd, ↓reduceIte]
        refine ⟨trivial, fun _ h ↦ (by cases h), ?_, htr⟩
        intro _ j hjpos hjle
        by_cases hjc : j.val ≤ c
        · exact hprev.2.2.1 (by rw [hprev.1, hp]) j hjpos hjc
        · have hjeq : j = col := by ext; change j.val = c + 1; omega
          subst hjeq; exact hdvd
      · simp only [decide_eq_false hdvd, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, ?_, fun h ↦ (by cases h), htr⟩
        intro col' h'
        cases h'
        exact ⟨by intro h0; have := congrArg Fin.val h0; simp [col] at this, hdvd⟩

/-- Pure lower-right block search scanning rows `1, ..., m` and columns `1, ..., k` for an
entry not divisible by `A 0 0`. -/
def searchLowerRightPure {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (m : ℕ) → m ≤ k → Option (Fin (k + 1) × Fin (k + 1))
  | 0, _ => none
  | m + 1, hm =>
      match searchLowerRightPure A m (Nat.le_of_succ_le hm) with
      | some pair => some pair
      | none =>
          let r : Fin (k + 1) := ⟨m + 1, by omega⟩
          match searchLowerRowPure A r k (le_refl k) with
          | some col => some (r, col)
          | none => none

/-- Instrumented lower-right block search scanning rows `1, ..., m` and columns `1, ..., k`. -/
def searchLowerRightExec {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (m : ℕ) → m ≤ k → Option (Fin (k + 1) × Fin (k + 1)) × List ArithCharge
  | 0, _ => (none, [])
  | m + 1, hm =>
      let prev := searchLowerRightExec A m (Nat.le_of_succ_le hm)
      match prev.1 with
      | some _ => prev
      | none =>
          let r : Fin (k + 1) := ⟨m + 1, by omega⟩
          let rowRes := searchLowerRowExec A r k (le_refl k)
          match rowRes.1 with
          | some col => (some (r, col), prev.2 ++ rowRes.2)
          | none => (none, prev.2 ++ rowRes.2)

/-- Full specification of `searchLowerRightExec`: alignment, exact non-divisibility witness
or full lower-right divisibility, and cost `≤ m * k * Search(w)` (hence `≤ k^2 * Search(w)`). -/
theorem searchLowerRightExec_spec {k w : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : matrixBitLength A ≤ w) :
    ∀ (m : ℕ) (hm : m ≤ k),
      let res := searchLowerRightExec A m hm
      res.1 = searchLowerRightPure A m hm ∧
      (∀ r c, res.1 = some (r, c) → r ≠ 0 ∧ c ≠ 0 ∧ ¬ A 0 0 ∣ A r c) ∧
      (res.1 = none → ∀ r c : Fin (k + 1), 0 < r.val → r.val ≤ m → 0 < c.val → A 0 0 ∣ A r c) ∧
      traceCost res.2 ≤ m * k * searchBound w := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [searchLowerRightExec, searchLowerRightPure, traceCost_nil, zero_mul]
    exact ⟨trivial, fun _ _ h ↦ (by cases h), fun _ _ _ h1 h2 _ ↦ (by omega), le_refl 0⟩
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    simp only [searchLowerRightExec, searchLowerRightPure]
    rw [hprev.1]
    cases hp : searchLowerRightPure A m (Nat.le_of_succ_le hm) with
    | some pair =>
      dsimp only
      refine ⟨by rw [hprev.1, hp],
        fun r c hrc ↦ hprev.2.1 r c hrc,
        fun h0 ↦ (by rw [hprev.1, hp] at h0; cases h0),
        le_trans hprev.2.2.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ m)))⟩
    | none =>
      dsimp only
      set r : Fin (k + 1) := ⟨m + 1, by omega⟩
      have hrow := searchLowerRowExec_spec hA r k (le_refl k)
      rw [hrow.1]
      have htr : traceCost ((searchLowerRightExec A m (Nat.le_of_succ_le hm)).2 ++
          (searchLowerRowExec A r k (le_refl k)).2) ≤ (m + 1) * k * searchBound w := by
        rw [traceCost_append]
        have h1 := hprev.2.2.2
        have h2 := hrow.2.2.2
        have hring : (m + 1) * k * searchBound w = m * k * searchBound w + k * searchBound w := by
          ring
        omega
      cases hrc : searchLowerRowPure A r k (le_refl k) with
      | some col =>
        dsimp only
        refine ⟨rfl, ?_, fun h ↦ (by cases h), htr⟩
        intro r' c' heq
        have hp' : (r, col) = (r', c') := Option.some.inj heq
        cases hp'
        have hcol := hrow.2.1 col (by rw [hrow.1, hrc])
        exact ⟨by intro h0; have := congrArg Fin.val h0; simp [r] at this, hcol.1, hcol.2⟩
      | none =>
        dsimp only
        refine ⟨rfl, fun _ _ h ↦ (by cases h), ?_, htr⟩
        intro _ i j hipos hile hjpos
        by_cases him : i.val ≤ m
        · exact hprev.2.2.1 (by rw [hprev.1, hp]) i j hipos him hjpos
        · have hieq : i = r := by ext; change i.val = m + 1; omega
          subst hieq
          exact hrow.2.2.1 (by rw [hrow.1, hrc]) j hjpos (Nat.le_of_lt_succ j.isLt)

/-- Reversible column-addition step adding column `col` (`col ≠ 0`) into column `0`. -/
def injectStep {k : ℕ} (col : Fin (k + 1)) (hcol : col ≠ 0) : ReversibleStep (k + 1) where
  fwd := (rowAddStep 0 col (Ne.symm hcol) 1).fwdᵀ
  inv := (rowAddStep 0 col (Ne.symm hcol) 1).invᵀ
  inv_mul := by
    rw [← Matrix.transpose_mul, (rowAddStep 0 col (Ne.symm hcol) 1).mul_inv, Matrix.transpose_one]
  mul_inv := by
    rw [← Matrix.transpose_mul, (rowAddStep 0 col (Ne.symm hcol) 1).inv_mul, Matrix.transpose_one]

/-- Entry formula for multiplying on the right by `(injectStep col hcol).fwd`. -/
theorem injectStep_mul_apply {k : ℕ} (col : Fin (k + 1)) (hcol : col ≠ 0)
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (i j : Fin (k + 1)) :
    (C * (injectStep col hcol).fwd) i j =
      if j = 0 then C i 0 + C i col else C i j := by
  have h1 : (C * (injectStep col hcol).fwd) i j =
      ((rowAddStep 0 col (Ne.symm hcol) 1).fwd * Cᵀ) j i := by
    have htr : (C * (injectStep col hcol).fwd)ᵀ =
        (rowAddStep 0 col (Ne.symm hcol) 1).fwd * Cᵀ := by
      rw [Matrix.transpose_mul]
      simp [injectStep]
    exact congr_fun (congr_fun htr j) i
  rw [h1, rowAddStep_mul_apply]
  simp [Matrix.transpose_apply]

/-- Width of `(injectStep col hcol).fwd` and `.inv` is `≤ 1`. -/
theorem injectStep_bitLength_le {k : ℕ} (col : Fin (k + 1)) (hcol : col ≠ 0) :
    matrixBitLength (injectStep col hcol).fwd ≤ 1 ∧
    matrixBitLength (injectStep col hcol).inv ≤ 1 := by
  have hrow_fwd : matrixBitLength (rowAddStep 0 col (Ne.symm hcol) 1).fwd ≤ 1 := by
    rw [matrixBitLength_le_iff]
    intro a b
    have hmul := rowAddStep_mul_apply 0 col (Ne.symm hcol) 1 1 a b
    rw [Matrix.mul_one] at hmul; rw [hmul]
    by_cases ha : a = 0
    · subst ha
      by_cases hb0 : (0 : Fin (k + 1)) = b
      · subst hb0; simp [hcol]
      · by_cases hbc : col = b
        · subst hbc; simp [hb0]
        · simp [hb0, hbc]
    · by_cases hab : a = b
      · subst hab; simp [ha]
      · simp [ha, hab]
  have hrow_inv : matrixBitLength (rowAddStep 0 col (Ne.symm hcol) 1).inv ≤ 1 := by
    have hf1 : ∀ x y, (rowAddStep 0 col (Ne.symm hcol) 1).fwd x y =
        if x = 0 then (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) 0 y +
          (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) col y
        else (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) x y := fun x y ↦ by
      have := rowAddStep_mul_apply 0 col (Ne.symm hcol) 1 1 x y
      simpa [Matrix.mul_one] using this
    have hneg : (rowAddStep 0 col (Ne.symm hcol) 1).inv =
        (rowAddStep 0 col (Ne.symm hcol) (-1)).fwd := by
      have hprod : (rowAddStep 0 col (Ne.symm hcol) (-1)).fwd *
          (rowAddStep 0 col (Ne.symm hcol) 1).fwd = 1 := by
        ext a b
        rw [rowAddStep_mul_apply]
        by_cases ha : a = 0
        · subst ha
          rw [hf1 0 b, hf1 col b]
          simp [hcol]
        · rw [hf1 a b]
          simp [ha]
      calc (rowAddStep 0 col (Ne.symm hcol) 1).inv
          = 1 * (rowAddStep 0 col (Ne.symm hcol) 1).inv := (Matrix.one_mul _).symm
        _ = ((rowAddStep 0 col (Ne.symm hcol) (-1)).fwd *
              (rowAddStep 0 col (Ne.symm hcol) 1).fwd) *
              (rowAddStep 0 col (Ne.symm hcol) 1).inv := by rw [hprod]
        _ = (rowAddStep 0 col (Ne.symm hcol) (-1)).fwd *
              ((rowAddStep 0 col (Ne.symm hcol) 1).fwd *
              (rowAddStep 0 col (Ne.symm hcol) 1).inv) := by rw [Matrix.mul_assoc]
        _ = (rowAddStep 0 col (Ne.symm hcol) (-1)).fwd := by
              rw [(rowAddStep 0 col (Ne.symm hcol) 1).mul_inv, Matrix.mul_one]
    rw [hneg, matrixBitLength_le_iff]
    intro a b
    have hmul := rowAddStep_mul_apply 0 col (Ne.symm hcol) (-1) 1 a b
    rw [Matrix.mul_one] at hmul; rw [hmul]
    by_cases ha : a = 0
    · subst ha
      by_cases hb0 : (0 : Fin (k + 1)) = b
      · subst hb0; simp [hcol]
      · by_cases hbc : col = b
        · subst hbc; simp [hb0]
        · simp [hb0, hbc]
    · by_cases hab : a = b
      · subst hab; simp [ha]
      · simp [ha, hab]
  constructor
  · change matrixBitLength (rowAddStep 0 col (Ne.symm hcol) 1).fwdᵀ ≤ 1
    rw [matrixBitLength_transpose]; exact hrow_fwd
  · change matrixBitLength (rowAddStep 0 col (Ne.symm hcol) 1).invᵀ ≤ 1
    rw [matrixBitLength_transpose]; exact hrow_inv

/-- Pure witness injection adding column `col` (`col ≠ 0`) to column `0`. -/
def injectWitnessPure {k : ℕ} (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (col : Fin (k + 1)) (hcol : col ≠ 0) : SmithData (k + 1) :=
  let J := injectStep col hcol
  ⟨C * J.fwd, 1, 1, J.fwd, J.inv⟩

/-- Instrumented witness injection executing one dense product `matMulExec C J`
(`eq:injectbound`). -/
def injectWitnessExec {k : ℕ} (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (col : Fin (k + 1)) (hcol : col ≠ 0) : SmithData (k + 1) × List ArithCharge :=
  let J := injectStep col hcol
  let prod := matMulExec C J.fwd
  (⟨prod.1, 1, 1, J.fwd, J.inv⟩, prod.2)

/-- Alignment: `injectWitnessExec` equals `injectWitnessPure`. -/
theorem injectWitnessExec_val {k : ℕ} (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (col : Fin (k + 1)) (hcol : col ≠ 0) :
    (injectWitnessExec C col hcol).1 = injectWitnessPure C col hcol := by
  unfold injectWitnessExec injectWitnessPure
  dsimp only
  rw [matMulExec_val]

/-- Full specification of `injectWitnessExec` on a matrix `C` with cleared row `0` and
column `0`: two-sided certificate, pivot unchanged, entry `(r, col)` moved to `(r, 0)`,
matrix width `≤ w + 1`, multiplier widths `≤ 1`, and cost `≤ Inject(k + 1, w)`
(`eq:injectbound`). -/
theorem injectWitnessExec_spec {k w : ℕ} {C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hC : matrixBitLength C ≤ w)
    (hrow0 : ∀ j : Fin (k + 1), j ≠ 0 → C 0 j = 0)
    (hcol0 : ∀ i : Fin (k + 1), i ≠ 0 → C i 0 = 0)
    (col : Fin (k + 1)) (hcol : col ≠ 0) :
    let res := injectWitnessExec C col hcol
    IsTwoSidedCert C res.1 ∧
    res.1.smith 0 0 = C 0 0 ∧
    (∀ i : Fin (k + 1), i ≠ 0 → res.1.smith i 0 = C i col) ∧
    matrixBitLength res.1.smith ≤ w + 1 ∧
    matrixBitLength res.1.leftMul ≤ 1 ∧
    matrixBitLength res.1.leftInv ≤ 1 ∧
    matrixBitLength res.1.rightMul ≤ 1 ∧
    matrixBitLength res.1.rightInv ≤ 1 ∧
    traceCost res.2 ≤ injectBound (k + 1) w := by
  set res := injectWitnessExec C col hcol
  have hval : res.1 = injectWitnessPure C col hcol := injectWitnessExec_val C col hcol
  have hJbl := injectStep_bitLength_le col hcol
  have hcert : IsTwoSidedCert C res.1 := by
    rw [hval]
    exact IsTwoSidedCert.mk_of_forward (by simp [injectWitnessPure])
      (Matrix.one_mul 1) (Matrix.one_mul 1)
      (injectStep col hcol).inv_mul (injectStep col hcol).mul_inv
  have h00 : res.1.smith 0 0 = C 0 0 := by
    rw [hval]
    simp [injectWitnessPure, injectStep_mul_apply, hrow0 col hcol]
  have hmv : ∀ i : Fin (k + 1), i ≠ 0 → res.1.smith i 0 = C i col := by
    intro i hi
    rw [hval]
    simp [injectWitnessPure, injectStep_mul_apply, hcol0 i hi]
  have hsm_bl : matrixBitLength res.1.smith ≤ w + 1 := by
    rw [matrixBitLength_le_iff]
    intro i j
    rw [hval]
    simp only [injectWitnessPure, injectStep_mul_apply]
    split_ifs
    · by_cases hi : i = 0
      · subst hi; rw [hrow0 col hcol, add_zero]
        exact le_trans (integerBitLength_entry_le_matrixBitLength C 0 0) (by omega)
      · rw [hcol0 i hi, zero_add]
        exact le_trans (integerBitLength_entry_le_matrixBitLength C i col) (by omega)
    · exact le_trans (integerBitLength_entry_le_matrixBitLength C i j) (by omega)
  have hcost : traceCost res.2 ≤ injectBound (k + 1) w := by
    simp only [res, injectWitnessExec]
    exact matMulExec_cost_le hC hJbl.1
  refine ⟨hcert, h00, hmv, hsm_bl, ?_, ?_, ?_, ?_, hcost⟩
  · rw [hval]; exact matrixBitLength_one_le (k + 1)
  · rw [hval]; exact matrixBitLength_one_le (k + 1)
  · rw [hval]; exact hJbl.1
  · rw [hval]; exact hJbl.2

end Papers.arxiv_2607_22524
