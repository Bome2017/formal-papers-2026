module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "Invariant measures for
   piecewise fractional linear maps", arXiv:2602.19744 (v1), https://arxiv.org/abs/2602.19744.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19744.ThreeBranchFlips
public import Papers.arxiv_2602_19744.PartitionMeasures

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Branch Piecewise Fractional Linear Maps and Measure Invariance

Formalization of the three-branch piecewise fractional linear maps $T(\lambda, \mu, \nu)$ and
their flipped variants $S_1, S_2, S_3, S_{12}, S_{23}, S_{13}, S_{123}$ on $[0, 1]$ from
Sections 1–3 of Fritz Schweiger, *Invariant measures for piecewise fractional linear maps*
(`arXiv:2602.19744v1`), together with general `MeasureTheory.MeasurePreserving` criteria for dual
interval measures, normalized dual densities (covering both nondegenerate and singular duals), and
the boundary $(3, 3, 1)$ invariant measure. All results in this module are proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.19744».flipBranchL`, `Papers.«arxiv-2602.19744».flipBranchM`,
  `Papers.«arxiv-2602.19744».flipBranchN`, `Papers.«arxiv-2602.19744».threeBranchFlipMap`:
  parametric family of three-branch maps on $[0, 1]$ with partition $0 < 1/3 < 2/3 < 1$,
  specializing to `mapT`, `mapS1`, `mapS2`, `mapS3`, `mapS12`, `mapS23`, `mapS13`, and `mapS123`.
- `Papers.«arxiv-2602.19744».measurable_threeBranchFlipMap`,
  `Papers.«arxiv-2602.19744».flipBranchL_branch`,
  `Papers.«arxiv-2602.19744».flipBranchM_branch`,
  `Papers.«arxiv-2602.19744».flipBranchN_branch`:
  measurability and inverse-branch bijections on $(0, 1/3)$, $(1/3, 2/3)$, and $(2/3, 1)$.
- `Papers.«arxiv-2602.19744».measurePreserving_threeBranchFlipMap_of_naturalDual`:
  measure invariance of the dual interval measure for nondegenerate natural duals.
- `Papers.«arxiv-2602.19744».measurePreserving_threeBranchFlipMap_of_normDual`:
  measure invariance of the normalized dual measure `normDualDensity` for any natural dual
  (including the degenerate singular case $\det \Psi = 0$).
- `Papers.«arxiv-2602.19744».measurePreserving_threeBranchFlipMap_3_3_1`:
  strict positivity and measure invariance of the boundary $(3, 3, 1)$ measure with density
  $1 / (x (1 - x))$ whenever the first and third flip switches coincide.

## Source correspondence

- `InvariantMeasures.tex` (Sections 1–3, lines 73–152).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19744

open MeasureTheory Set
open scoped Matrix

section ThreeBranchMaps

/-- Inverse branch matrix for the first branch $[0, 1/3]$: $V_\lambda$ if `f = false`,
$W_\lambda$ if `f = true`. -/
@[expose] def flipBranchL (f : Bool) (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if f then flippedMatL l else branchMatL l

/-- Inverse branch matrix for the second branch $[1/3, 2/3]$: $V_\mu$ if `f = false`,
$W_\mu$ if `f = true`. -/
@[expose] def flipBranchM (f : Bool) (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if f then flippedMatM m else branchMatM m

/-- Inverse branch matrix for the third branch $[2/3, 1]$: $V_\nu$ if `f = false`,
$W_\nu$ if `f = true`. -/
@[expose] def flipBranchN (f : Bool) (n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if f then flippedMatN n else branchMatN n

@[simp] lemma flipBranchL_false (l : ℝ) : flipBranchL false l = branchMatL l := rfl
@[simp] lemma flipBranchL_true (l : ℝ) : flipBranchL true l = flippedMatL l := rfl
@[simp] lemma flipBranchM_false (m : ℝ) : flipBranchM false m = branchMatM m := rfl
@[simp] lemma flipBranchM_true (m : ℝ) : flipBranchM true m = flippedMatM m := rfl
@[simp] lemma flipBranchN_false (n : ℝ) : flipBranchN false n = branchMatN n := rfl
@[simp] lemma flipBranchN_true (n : ℝ) : flipBranchN true n = flippedMatN n := rfl

/-- Three-branch piecewise fractional linear map on $[0, 1]$ with partition
$0 < 1/3 < 2/3 < 1$ and boolean flip switches $(f_1, f_2, f_3)$ selecting either the
branch of $T(\lambda, \mu, \nu)$ (`false`) or the flipped branch of $1 - T$ (`true`). -/
@[expose] noncomputable def threeBranchFlipMap (f₁ f₂ f₃ : Bool) (l m n x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then
    let b := (3 * x) / (l - (3 * l - 3) * x)
    if f₁ then 1 - b else b
  else if x ≤ 2 / 3 then
    let b := (9 * x - 3) / ((2 * m - 3) - (3 * m - 9) * x)
    if f₂ then 1 - b else b
  else
    let b := (3 * x - 2) / ((n - 2) - (n - 3) * x)
    if f₃ then 1 - b else b

lemma threeBranchFlipMap_def (f₁ f₂ f₃ : Bool) (l m n x : ℝ) :
    threeBranchFlipMap f₁ f₂ f₃ l m n x =
      if x ≤ 1 / 3 then
        let b := (3 * x) / (l - (3 * l - 3) * x)
        if f₁ then 1 - b else b
      else if x ≤ 2 / 3 then
        let b := (9 * x - 3) / ((2 * m - 3) - (3 * m - 9) * x)
        if f₂ then 1 - b else b
      else
        let b := (3 * x - 2) / ((n - 2) - (n - 3) * x)
        if f₃ then 1 - b else b := rfl

/-- Unflipped three-branch map $T(\lambda, \mu, \nu)$. -/
noncomputable abbrev mapT := threeBranchFlipMap false false false

/-- Related map $S_1(\lambda, \mu, \nu)$ with the first branch flipped. -/
noncomputable abbrev mapS1 := threeBranchFlipMap true false false

/-- Related map $S_2(\lambda, \mu, \nu)$ with the second branch flipped. -/
noncomputable abbrev mapS2 := threeBranchFlipMap false true false

/-- Related map $S_3(\lambda, \mu, \nu)$ with the third branch flipped. -/
noncomputable abbrev mapS3 := threeBranchFlipMap false false true

/-- Related map $S_{12}(\lambda, \mu, \nu)$ with the first and second branches flipped. -/
noncomputable abbrev mapS12 := threeBranchFlipMap true true false

/-- Related map $S_{23}(\lambda, \mu, \nu)$ with the second and third branches flipped. -/
noncomputable abbrev mapS23 := threeBranchFlipMap false true true

/-- Related map $S_{13}(\lambda, \mu, \nu)$ with the first and third branches flipped. -/
noncomputable abbrev mapS13 := threeBranchFlipMap true false true

/-- Related map $S_{123}(\lambda, \mu, \nu)$ with all three branches flipped. -/
noncomputable abbrev mapS123 := threeBranchFlipMap true true true

/-- Measurability of `threeBranchFlipMap f₁ f₂ f₃ l m n`. -/
theorem measurable_threeBranchFlipMap (f₁ f₂ f₃ : Bool) (l m n : ℝ) :
    Measurable (threeBranchFlipMap f₁ f₂ f₃ l m n) := by
  unfold threeBranchFlipMap
  have hm1 : Measurable fun x : ℝ ↦ (3 * x) / (l - (3 * l - 3) * x) :=
    (measurable_const.mul measurable_id).div
      (measurable_const.sub (measurable_const.mul measurable_id))
  have hm2 : Measurable fun x : ℝ ↦ (9 * x - 3) / ((2 * m - 3) - (3 * m - 9) * x) :=
    ((measurable_const.mul measurable_id).sub measurable_const).div
      (measurable_const.sub (measurable_const.mul measurable_id))
  have hm3 : Measurable fun x : ℝ ↦ (3 * x - 2) / ((n - 2) - (n - 3) * x) :=
    ((measurable_const.mul measurable_id).sub measurable_const).div
      (measurable_const.sub (measurable_const.mul measurable_id))
  refine Measurable.ite measurableSet_Iic ?_ (Measurable.ite measurableSet_Iic ?_ ?_)
  · cases f₁ <;> [exact hm1; exact measurable_const.sub hm1]
  · cases f₂ <;> [exact hm2; exact measurable_const.sub hm2]
  · cases f₃ <;> [exact hm3; exact measurable_const.sub hm3]

private lemma affine_pos_Ioo {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < a * (1 - x) + b * x :=
  add_pos (mul_pos ha (sub_pos.mpr hx.2)) (mul_pos hb hx.1)

private lemma rat_linear_eq {p q a b num den rhs : ℝ} (hden : den ≠ 0)
    (h1 : a * den + b * num ≠ 0)
    (h2 : p * den + q * num = rhs * (a * den + b * num)) :
    (p + q * (num / den)) / (a + b * (num / den)) = rhs := by
  have ha : a + b * (num / den) = (a * den + b * num) / den := by
    rw [add_div, mul_div_assoc', mul_div_cancel_right₀ a hden]
  have hp : p + q * (num / den) = (p * den + q * num) / den := by
    rw [add_div, mul_div_assoc', mul_div_cancel_right₀ p hden]
  rw [hp, ha, div_div_div_cancel_right₀ hden, div_eq_iff h1]
  exact h2

private lemma branch_of_flipMat (M : Matrix (Fin 2) (Fin 2) ℝ) {I : Set ℝ} {T T' : ℝ → ℝ}
    (hT : ∀ y ∈ I, T' y = 1 - T y)
    (hbranch : (∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x ∈ I ∧ T (mobiusEval M x) = x) ∧
      (∀ y ∈ I, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x = y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, M 0 0 + M 0 1 * x ≠ 0)) :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      mobiusEval (M * flipMat (K := ℝ)) x ∈ I ∧ T' (mobiusEval (M * flipMat (K := ℝ)) x) = x) ∧
    (∀ y ∈ I, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (M * flipMat (K := ℝ)) x = y) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      (M * flipMat (K := ℝ)) 0 0 + (M * flipMat (K := ℝ)) 0 1 * x ≠ 0) := by
  have hf00 : flipMat (K := ℝ) 0 0 = 1 := rfl
  have hf01 : flipMat (K := ℝ) 0 1 = 0 := rfl
  have hf10 : flipMat (K := ℝ) 1 0 = 1 := rfl
  have hf11 : flipMat (K := ℝ) 1 1 = -1 := rfl
  have hflip : ∀ x : ℝ,
      (M * flipMat (K := ℝ)) 0 0 + (M * flipMat (K := ℝ)) 0 1 * x = M 0 0 + M 0 1 * (1 - x) := by
    intro x; simp only [Matrix.mul_apply, Fin.sum_univ_two, hf00, hf01, hf10, hf11]; ring
  have heval : ∀ x : ℝ, mobiusEval (M * flipMat (K := ℝ)) x = mobiusEval M (1 - x) := by
    intro x
    simp only [mobiusEval_def, Matrix.mul_apply, Fin.sum_univ_two, hf00, hf01, hf10, hf11]
    congr 1 <;> ring
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
    rw [heval]
    refine ⟨(hbranch.1 (1 - x) hx').1, ?_⟩
    rw [hT _ (hbranch.1 (1 - x) hx').1, (hbranch.1 (1 - x) hx').2]; ring
  · obtain ⟨x, hx, rfl⟩ := hbranch.2.1 y hy
    exact ⟨1 - x, ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩, by rw [heval]; ring_nf⟩
  · rw [hflip]
    exact hbranch.2.2 (1 - x) ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

lemma flipBranchL_branch {f₁ f₂ f₃ : Bool} {l m n : ℝ} (hl : 0 < l) :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      mobiusEval (flipBranchL f₁ l) x ∈ Ioo 0 (1 / 3) ∧
        threeBranchFlipMap f₁ f₂ f₃ l m n (mobiusEval (flipBranchL f₁ l) x) = x) ∧
    (∀ y ∈ Ioo (0 : ℝ) (1 / 3),
      ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (flipBranchL f₁ l) x = y) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      flipBranchL f₁ l 0 0 + flipBranchL f₁ l 0 1 * x ≠ 0) := by
  have hbase :
      (∀ x ∈ Ioo (0 : ℝ) 1,
        mobiusEval (branchMatL l) x ∈ Ioo 0 (1 / 3) ∧
          threeBranchFlipMap false f₂ f₃ l m n (mobiusEval (branchMatL l) x) = x) ∧
      (∀ y ∈ Ioo (0 : ℝ) (1 / 3),
        ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (branchMatL l) x = y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        branchMatL l 0 0 + branchMatL l 0 1 * x ≠ 0) := by
    have hden : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < 3 + (3 * l - 3) * x := by
      intro x hx
      have heq : 3 + (3 * l - 3) * x = 3 * (1 - x) + (3 * l) * x := by ring
      rw [heq]; exact affine_pos_Ioo (by norm_num) (by positivity) hx
    refine ⟨fun x hx ↦ ?_, fun y ⟨hy0, hy13⟩ ↦ ?_, fun x hx ↦ ?_⟩
    · have hd := hden x hx
      have hV : mobiusEval (branchMatL l) x = (l * x) / (3 + (3 * l - 3) * x) := by
        simp only [mobiusEval_def, branchMatL_00, branchMatL_01, branchMatL_10, branchMatL_11,
          zero_add]
      rw [hV]
      have hpos : 0 < (l * x) / (3 + (3 * l - 3) * x) := div_pos (mul_pos hl hx.1) hd
      have hlt : (l * x) / (3 + (3 * l - 3) * x) < 1 / 3 := by
        rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 3)]; nlinarith [hx.2]
      refine ⟨⟨hpos, hlt⟩, ?_⟩
      simp only [threeBranchFlipMap_def, le_of_lt hlt, ↓reduceIte, Bool.false_eq_true]
      set u := (l * x) / (3 + (3 * l - 3) * x)
      have heq : (3 * u) / (l - (3 * l - 3) * u) = (0 + 3 * u) / (l + -(3 * l - 3) * u) := by
        ring
      rw [heq]
      refine rat_linear_eq (ne_of_gt hd) ?_ (by ring)
      have hfac : l * (3 + (3 * l - 3) * x) + -(3 * l - 3) * (l * x) = 3 * l := by ring
      rw [hfac]; positivity
    · have hd : 0 < l - (3 * l - 3) * y := by
        have heq : l - (3 * l - 3) * y = l * (1 - 3 * y) + 3 * y := by ring
        rw [heq]; exact add_pos (mul_pos hl (by linarith)) (by linarith)
      refine ⟨(3 * y) / (l - (3 * l - 3) * y), ⟨div_pos (by linarith) hd, ?_⟩, ?_⟩
      · rw [div_lt_one hd]
        have hdiff : (l - (3 * l - 3) * y) - 3 * y = l * (1 - 3 * y) := by ring
        nlinarith [mul_pos hl (by linarith : 0 < 1 - 3 * y)]
      · simp only [mobiusEval_def, branchMatL_00, branchMatL_01, branchMatL_10, branchMatL_11]
        refine rat_linear_eq (ne_of_gt hd) ?_ (by ring)
        have hfac : 3 * (l - (3 * l - 3) * y) + (3 * l - 3) * (3 * y) = 3 * l := by ring
        rw [hfac]; positivity
    · simp only [branchMatL_00, branchMatL_01]; exact ne_of_gt (hden x hx)
  cases f₁
  · exact hbase
  · simp only [flipBranchL_true, ← branchMatL_mul_flipMat]
    refine branch_of_flipMat (branchMatL l) (fun y hy ↦ ?_) hbase
    simp only [threeBranchFlipMap_def, le_of_lt hy.2, ↓reduceIte, Bool.false_eq_true]

lemma flipBranchM_branch {f₁ f₂ f₃ : Bool} {l m n : ℝ} (hm : 0 < m) :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      mobiusEval (flipBranchM f₂ m) x ∈ Ioo (1 / 3) (2 / 3) ∧
        threeBranchFlipMap f₁ f₂ f₃ l m n (mobiusEval (flipBranchM f₂ m) x) = x) ∧
    (∀ y ∈ Ioo (1 / 3 : ℝ) (2 / 3),
      ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (flipBranchM f₂ m) x = y) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      flipBranchM f₂ m 0 0 + flipBranchM f₂ m 0 1 * x ≠ 0) := by
  have hbase :
      (∀ x ∈ Ioo (0 : ℝ) 1,
        mobiusEval (branchMatM m) x ∈ Ioo (1 / 3) (2 / 3) ∧
          threeBranchFlipMap f₁ false f₃ l m n (mobiusEval (branchMatM m) x) = x) ∧
      (∀ y ∈ Ioo (1 / 3 : ℝ) (2 / 3),
        ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (branchMatM m) x = y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        branchMatM m 0 0 + branchMatM m 0 1 * x ≠ 0) := by
    have hden : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < 9 + (3 * m - 9) * x := by
      intro x hx
      have heq : 9 + (3 * m - 9) * x = 9 * (1 - x) + (3 * m) * x := by ring
      rw [heq]; exact affine_pos_Ioo (by norm_num) (by positivity) hx
    refine ⟨fun x hx ↦ ?_, fun y ⟨hy13, hy23⟩ ↦ ?_, fun x hx ↦ ?_⟩
    · have hd := hden x hx
      have hV : mobiusEval (branchMatM m) x =
          (3 + (2 * m - 3) * x) / (9 + (3 * m - 9) * x) := by
        simp only [mobiusEval_def, branchMatM_00, branchMatM_01, branchMatM_10, branchMatM_11]
      rw [hV]
      have hgt : 1 / 3 < (3 + (2 * m - 3) * x) / (9 + (3 * m - 9) * x) := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd]; nlinarith [hx.1]
      have hlt : (3 + (2 * m - 3) * x) / (9 + (3 * m - 9) * x) < 2 / 3 := by
        rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 3)]; nlinarith [hx.2]
      refine ⟨⟨hgt, hlt⟩, ?_⟩
      simp only [threeBranchFlipMap_def, not_le.mpr hgt, le_of_lt hlt, ↓reduceIte,
        Bool.false_eq_true]
      set u := (3 + (2 * m - 3) * x) / (9 + (3 * m - 9) * x)
      have heq : (9 * u - 3) / ((2 * m - 3) - (3 * m - 9) * u) =
          (-3 + 9 * u) / ((2 * m - 3) + -(3 * m - 9) * u) := by ring
      rw [heq]
      refine rat_linear_eq (ne_of_gt hd) ?_ (by ring)
      have hfac : (2 * m - 3) * (9 + (3 * m - 9) * x) +
          -(3 * m - 9) * (3 + (2 * m - 3) * x) = 9 * m := by ring
      rw [hfac]; positivity
    · have hd : 0 < (2 * m - 3) - (3 * m - 9) * y := by
        have heq : (2 * m - 3) - (3 * m - 9) * y = m * (2 - 3 * y) + 3 * (3 * y - 1) := by ring
        rw [heq]; exact add_pos (mul_pos hm (by linarith)) (by linarith)
      refine ⟨(9 * y - 3) / ((2 * m - 3) - (3 * m - 9) * y), ⟨div_pos (by linarith) hd, ?_⟩, ?_⟩
      · rw [div_lt_one hd]
        have hdiff : ((2 * m - 3) - (3 * m - 9) * y) - (9 * y - 3) = m * (2 - 3 * y) := by ring
        nlinarith [mul_pos hm (by linarith : 0 < 2 - 3 * y)]
      · simp only [mobiusEval_def, branchMatM_00, branchMatM_01, branchMatM_10, branchMatM_11]
        refine rat_linear_eq (ne_of_gt hd) ?_ (by ring)
        have hfac : 9 * ((2 * m - 3) - (3 * m - 9) * y) + (3 * m - 9) * (9 * y - 3) = 9 * m := by
          ring
        rw [hfac]; positivity
    · simp only [branchMatM_00, branchMatM_01]; exact ne_of_gt (hden x hx)
  cases f₂
  · exact hbase
  · simp only [flipBranchM_true, ← branchMatM_mul_flipMat]
    refine branch_of_flipMat (branchMatM m) (fun y hy ↦ ?_) hbase
    simp only [threeBranchFlipMap_def, not_le.mpr hy.1, le_of_lt hy.2, ↓reduceIte,
      Bool.false_eq_true]

lemma flipBranchN_branch {f₁ f₂ f₃ : Bool} {l m n : ℝ} (hn : 0 < n) :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      mobiusEval (flipBranchN f₃ n) x ∈ Ioo (2 / 3) 1 ∧
        threeBranchFlipMap f₁ f₂ f₃ l m n (mobiusEval (flipBranchN f₃ n) x) = x) ∧
    (∀ y ∈ Ioo (2 / 3 : ℝ) 1,
      ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (flipBranchN f₃ n) x = y) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      flipBranchN f₃ n 0 0 + flipBranchN f₃ n 0 1 * x ≠ 0) := by
  have hbase :
      (∀ x ∈ Ioo (0 : ℝ) 1,
        mobiusEval (branchMatN n) x ∈ Ioo (2 / 3) 1 ∧
          threeBranchFlipMap f₁ f₂ false l m n (mobiusEval (branchMatN n) x) = x) ∧
      (∀ y ∈ Ioo (2 / 3 : ℝ) 1,
        ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval (branchMatN n) x = y) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        branchMatN n 0 0 + branchMatN n 0 1 * x ≠ 0) := by
    have hden : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < 3 + (n - 3) * x := by
      intro x hx
      have heq : 3 + (n - 3) * x = 3 * (1 - x) + n * x := by ring
      rw [heq]; exact affine_pos_Ioo (by norm_num) hn hx
    refine ⟨fun x hx ↦ ?_, fun y ⟨hy23, hy1⟩ ↦ ?_, fun x hx ↦ ?_⟩
    · have hd := hden x hx
      have hV : mobiusEval (branchMatN n) x = (2 + (n - 2) * x) / (3 + (n - 3) * x) := by
        simp only [mobiusEval_def, branchMatN_00, branchMatN_01, branchMatN_10, branchMatN_11]
      rw [hV]
      have hgt : 2 / 3 < (2 + (n - 2) * x) / (3 + (n - 3) * x) := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd]; nlinarith [hx.1]
      have hlt : (2 + (n - 2) * x) / (3 + (n - 3) * x) < 1 := by
        rw [div_lt_one hd]; linarith [hx.2]
      have hgt13 : (1 / 3 : ℝ) < (2 + (n - 2) * x) / (3 + (n - 3) * x) := by linarith
      refine ⟨⟨hgt, hlt⟩, ?_⟩
      simp only [threeBranchFlipMap_def, not_le.mpr hgt13, not_le.mpr hgt, ↓reduceIte,
        Bool.false_eq_true]
      set u := (2 + (n - 2) * x) / (3 + (n - 3) * x)
      have heq : (3 * u - 2) / ((n - 2) - (n - 3) * u) =
          (-2 + 3 * u) / ((n - 2) + -(n - 3) * u) := by ring
      rw [heq]
      refine rat_linear_eq (ne_of_gt hd) ?_ (by ring)
      have hfac : (n - 2) * (3 + (n - 3) * x) + -(n - 3) * (2 + (n - 2) * x) = n := by ring
      rw [hfac]; exact ne_of_gt hn
    · have hd : 0 < (n - 2) - (n - 3) * y := by
        have heq : (n - 2) - (n - 3) * y = n * (1 - y) + (3 * y - 2) := by ring
        rw [heq]; exact add_pos (mul_pos hn (by linarith)) (by linarith)
      refine ⟨(3 * y - 2) / ((n - 2) - (n - 3) * y), ⟨div_pos (by linarith) hd, ?_⟩, ?_⟩
      · rw [div_lt_one hd]
        have hdiff : ((n - 2) - (n - 3) * y) - (3 * y - 2) = n * (1 - y) := by ring
        nlinarith [mul_pos hn (by linarith : 0 < 1 - y)]
      · simp only [mobiusEval_def, branchMatN_00, branchMatN_01, branchMatN_10, branchMatN_11]
        refine rat_linear_eq (ne_of_gt hd) ?_ (by ring)
        have hfac : 3 * ((n - 2) - (n - 3) * y) + (n - 3) * (3 * y - 2) = n := by ring
        rw [hfac]; exact ne_of_gt hn
    · simp only [branchMatN_00, branchMatN_01]; exact ne_of_gt (hden x hx)
  cases f₃
  · exact hbase
  · simp only [flipBranchN_true, ← branchMatN_mul_flipMat]
    refine branch_of_flipMat (branchMatN n) (fun y hy ↦ ?_) hbase
    have hgt13 : (1 / 3 : ℝ) < y := by linarith [hy.1]
    simp only [threeBranchFlipMap_def, not_le.mpr hgt13, not_le.mpr hy.1, ↓reduceIte,
      Bool.false_eq_true]

private lemma hasNaturalDualMat_of_pos_scale {M : Matrix (Fin 2) (Fin 2) ℝ} {A B D c : ℝ}
    (hdual : HasNaturalDualMat M A B D) :
    HasNaturalDualMat M (c * A) (c * B) (c * D) := by
  rw [hasNaturalDualMat_iff] at hdual ⊢
  linear_combination c * hdual

private lemma affine_pos_Icc {a b t : ℝ} (h0 : 0 < a) (h1 : 0 < a + b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < a + b * t := by
  have heq : a + b * t = (1 - t) * a + t * (a + b) := by ring
  rw [heq]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · linarith
    · exact add_pos (mul_pos (sub_pos.mpr ht1) h0) (mul_pos ht0 h1)

private lemma one_add_mul_pos_of_endpoints {η θ x : ℝ}
    (hη : -1 < η) (hθ : -1 < θ) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < 1 + η * x ∧ 0 < 1 + θ * x :=
  ⟨affine_pos_Icc one_pos (by linarith) hx, affine_pos_Icc one_pos (by linarith) hx⟩

private lemma branch_adjoint_endpoints {M : Matrix (Fin 2) (Fin 2) ℝ} {A B D : ℝ}
    (hdual : HasNaturalDualMat M A B D)
    (hA0 : 0 < A) (hA1 : 0 < A + B)
    (hM0 : 0 < M 0 0) (hM1 : 0 < M 0 0 + M 0 1)
    (hM_range : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x ∈ Ioo (0 : ℝ) 1) :
    let ψ := mobiusEval (symmMobiusMat A B D)
    (∀ t ∈ Icc (0 : ℝ) 1, Mᵀ 0 0 + Mᵀ 0 1 * ψ t ≠ 0) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, A + B * mobiusEval M x ≠ 0) ∧
    ψ (mobiusEval M 0) = mobiusEval Mᵀ (ψ 0) ∧
    ψ (mobiusEval M 1) = mobiusEval Mᵀ (ψ 1) := by
  intro ψ
  have hden_ψ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < A + B * t := fun _ ↦ affine_pos_Icc hA0 hA1
  have hden_M_Icc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < M 0 0 + M 0 1 * x := fun _ ↦ affine_pos_Icc hM0 hM1
  have hM_Icc : ∀ x ∈ Icc (0 : ℝ) 1, mobiusEval M x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    have hcont : ContinuousOn (mobiusEval M) (closure (Ioo (0 : ℝ) 1)) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      intro z hz
      have heq : mobiusEval M = fun w : ℝ ↦ (M 1 0 + M 1 1 * w) / (M 0 0 + M 0 1 * w) :=
        funext (mobiusEval_def M)
      rw [heq]
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.div (by fun_prop) (by fun_prop) (ne_of_gt (hden_M_Icc z hz)))
    have hcl : mobiusEval M '' Icc 0 1 ⊆ Icc 0 1 := by
      have hsub : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      refine Subset.trans (image_mono hsub) (Subset.trans hcont.image_closure ?_)
      refine closure_minimal ?_ isClosed_Icc
      rintro y ⟨z, hz, rfl⟩
      exact Ioo_subset_Icc_self (hM_range z hz)
    exact hcl (mem_image_of_mem _ hx)
  have hcomp_Icc : ∀ x ∈ Icc (0 : ℝ) 1,
      Mᵀ 0 0 + Mᵀ 0 1 * ψ x ≠ 0 ∧ ψ (mobiusEval M x) = mobiusEval Mᵀ (ψ x) := by
    intro x hx
    have hdx : M 0 0 + M 0 1 * x ≠ 0 := ne_of_gt (hden_M_Icc x hx)
    have hψ1 : A + B * mobiusEval M x ≠ 0 := ne_of_gt (hden_ψ _ (hM_Icc x hx))
    have hψ2 : A + B * x ≠ 0 := ne_of_gt (hden_ψ x hx)
    have hadj : Mᵀ 0 0 + Mᵀ 0 1 * ψ x ≠ 0 := by
      intro h0
      have hψx : ψ x = (B + D * x) / (A + B * x) := mobiusEval_symmMobiusMat A B D x
      have hmul : A * M 0 0 + B * M 1 0 + (A * M 0 1 + B * M 1 1) * x = 0 := by
        have h1 : (M 0 0 + M 1 0 * ((B + D * x) / (A + B * x))) * (A + B * x) = 0 := by
          have h0' : M 0 0 + M 1 0 * ψ x = 0 := by simpa [Matrix.transpose_apply] using h0
          rw [← hψx, h0', zero_mul]
        rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hψ2] at h1
        rw [hasNaturalDualMat_iff] at hdual
        linear_combination h1 + x * hdual
      have hmul' : (A + B * mobiusEval M x) * (M 0 0 + M 0 1 * x) = 0 := by
        rw [mobiusEval_def, add_mul, mul_div_assoc', div_mul_cancel₀ _ hdx]
        linear_combination hmul
      exact (mul_ne_zero hψ1 hdx) hmul'
    exact ⟨hadj, mobiusEval_symmMobiusMat_comp hdual hdx hψ1 hψ2 hadj⟩
  refine ⟨fun t ht ↦ (hcomp_Icc t ht).1,
    fun x hx ↦ ne_of_gt (hden_ψ _ (hM_Icc x (Ioo_subset_Icc_self hx))),
    (hcomp_Icc 0 ⟨le_rfl, zero_le_one⟩).2, (hcomp_Icc 1 ⟨zero_le_one, le_rfl⟩).2⟩

private lemma flipBranchL_den_pos {f₁ : Bool} {l : ℝ} (hl : 0 < l) :
    0 < flipBranchL f₁ l 0 0 ∧ 0 < flipBranchL f₁ l 0 0 + flipBranchL f₁ l 0 1 := by
  cases f₁
  · simp only [flipBranchL_false, branchMatL_00, branchMatL_01]; exact ⟨by norm_num, by linarith⟩
  · simp only [flipBranchL_true, flippedMatL_00, flippedMatL_01]; exact ⟨by positivity, by linarith⟩

private lemma flipBranchM_den_pos {f₂ : Bool} {m : ℝ} (hm : 0 < m) :
    0 < flipBranchM f₂ m 0 0 ∧ 0 < flipBranchM f₂ m 0 0 + flipBranchM f₂ m 0 1 := by
  cases f₂
  · simp only [flipBranchM_false, branchMatM_00, branchMatM_01]; exact ⟨by norm_num, by linarith⟩
  · simp only [flipBranchM_true, flippedMatM_00, flippedMatM_01]; exact ⟨by positivity, by linarith⟩

private lemma flipBranchN_den_pos {f₃ : Bool} {n : ℝ} (hn : 0 < n) :
    0 < flipBranchN f₃ n 0 0 ∧ 0 < flipBranchN f₃ n 0 0 + flipBranchN f₃ n 0 1 := by
  cases f₃
  · simp only [flipBranchN_false, branchMatN_00, branchMatN_01]; exact ⟨by norm_num, by linarith⟩
  · simp only [flipBranchN_true, flippedMatN_00, flippedMatN_01]; exact ⟨by positivity, by linarith⟩

private lemma flipBranchL_endpoints {f₁ : Bool} {l : ℝ} (hl : 0 < l) :
    (0 < (flipBranchL f₁ l).det ∧
      mobiusEval (flipBranchL f₁ l) 0 = 0 ∧
      mobiusEval (flipBranchL f₁ l) 1 = 1 / 3) ∨
    ((flipBranchL f₁ l).det < 0 ∧
      mobiusEval (flipBranchL f₁ l) 0 = 1 / 3 ∧
      mobiusEval (flipBranchL f₁ l) 1 = 0) := by
  cases f₁
  · left
    simp only [flipBranchL_false, Matrix.det_fin_two, branchMatL_00, branchMatL_01,
      branchMatL_10, branchMatL_11, mobiusEval_zero, mobiusEval_one]
    refine ⟨by nlinarith, by simp, ?_⟩
    field_simp [ne_of_gt hl]; ring
  · right
    simp only [flipBranchL_true, Matrix.det_fin_two, flippedMatL_00, flippedMatL_01,
      flippedMatL_10, flippedMatL_11, mobiusEval_zero, mobiusEval_one]
    refine ⟨by nlinarith, ?_, by simp⟩
    field_simp [ne_of_gt hl]

private lemma flipBranchM_endpoints {f₂ : Bool} {m : ℝ} (hm : 0 < m) :
    (0 < (flipBranchM f₂ m).det ∧
      mobiusEval (flipBranchM f₂ m) 0 = 1 / 3 ∧ mobiusEval (flipBranchM f₂ m) 1 = 2 / 3) ∨
    ((flipBranchM f₂ m).det < 0 ∧
      mobiusEval (flipBranchM f₂ m) 0 = 2 / 3 ∧ mobiusEval (flipBranchM f₂ m) 1 = 1 / 3) := by
  cases f₂
  · left
    simp only [flipBranchM_false, Matrix.det_fin_two, branchMatM_00, branchMatM_01,
      branchMatM_10, branchMatM_11, mobiusEval_zero, mobiusEval_one]
    exact ⟨by nlinarith, by norm_num, by field_simp [ne_of_gt hm]; ring⟩
  · right
    simp only [flipBranchM_true, Matrix.det_fin_two, flippedMatM_00, flippedMatM_01,
      flippedMatM_10, flippedMatM_11, mobiusEval_zero, mobiusEval_one]
    exact ⟨by nlinarith, by field_simp [ne_of_gt hm], by norm_num⟩

private lemma flipBranchN_endpoints {f₃ : Bool} {n : ℝ} (hn : 0 < n) :
    (0 < (flipBranchN f₃ n).det ∧
      mobiusEval (flipBranchN f₃ n) 0 = 2 / 3 ∧ mobiusEval (flipBranchN f₃ n) 1 = 1) ∨
    ((flipBranchN f₃ n).det < 0 ∧
      mobiusEval (flipBranchN f₃ n) 0 = 1 ∧ mobiusEval (flipBranchN f₃ n) 1 = 2 / 3) := by
  cases f₃
  · left
    simp only [flipBranchN_false, Matrix.det_fin_two, branchMatN_00, branchMatN_01,
      branchMatN_10, branchMatN_11, mobiusEval_zero, mobiusEval_one]
    exact ⟨by nlinarith, by norm_num, by field_simp [ne_of_gt hn]; ring⟩
  · right
    simp only [flipBranchN_true, Matrix.det_fin_two, flippedMatN_00, flippedMatN_01,
      flippedMatN_10, flippedMatN_11, mobiusEval_zero, mobiusEval_one]
    exact ⟨by nlinarith, by field_simp [ne_of_gt hn], by norm_num⟩

private lemma measurable_dualIntervalDensity (η θ : ℝ) : Measurable (dualIntervalDensity η θ) := by
  rw [show dualIntervalDensity η θ = fun x : ℝ ↦ θ / (1 + θ * x) - η / (1 + η * x) from
    funext (dualIntervalDensity_def η θ)]
  exact (measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))).sub
    (measurable_const.div (measurable_const.add (measurable_const.mul measurable_id)))

/-- **Master measure-invariance theorem**: If $0 < \lambda, \mu, \nu$ and all three branches
of `threeBranchFlipMap f₁ f₂ f₃ l m n` admit a natural dual $\Psi(A, B, D)$ whose denominator
$A + B t$ has constant nonzero sign on $[0, 1]$ (equivalently $0 < A$ and $0 < A + B$, or
$A < 0$ and $A + B < 0$), with $\det \Psi \neq 0$ and endpoints $\eta = B/A > -1$ and
$\theta = (B + D)/(A + B) > -1$, then the dual interval measure
$\mu = (\mathrm{volume.restrict}\ [0, 1])\mathrm{.withDensity}\
(\mathrm{ENNReal.ofReal} \circ \lvert h_{\eta,\theta} \rvert)$
is `MeasurePreserving` for `threeBranchFlipMap f₁ f₂ f₃ l m n`. -/
theorem measurePreserving_threeBranchFlipMap_of_naturalDual
    (f₁ f₂ f₃ : Bool) {l m n A B D : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hL : HasNaturalDualMat (flipBranchL f₁ l) A B D)
    (hM : HasNaturalDualMat (flipBranchM f₂ m) A B D)
    (hN : HasNaturalDualMat (flipBranchN f₃ n) A B D)
    (hdet : A * D - B ^ 2 ≠ 0)
    (hsign : (0 < A ∧ 0 < A + B) ∨ (A < 0 ∧ A + B < 0))
    (hη_gt : -1 < B / A) (hθ_gt : -1 < (B + D) / (A + B)) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity (B / A) ((B + D) / (A + B)) x|)
    MeasurePreserving (threeBranchFlipMap f₁ f₂ f₃ l m n) μ μ := by
  intro μ
  suffices hpos_case : ∀ (A' B' D' : ℝ),
      HasNaturalDualMat (flipBranchL f₁ l) A' B' D' →
      HasNaturalDualMat (flipBranchM f₂ m) A' B' D' →
      HasNaturalDualMat (flipBranchN f₃ n) A' B' D' →
      A' * D' - B' ^ 2 ≠ 0 → 0 < A' → 0 < A' + B' →
      -1 < B' / A' → -1 < (B' + D') / (A' + B') →
      let μ' := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal |dualIntervalDensity (B' / A') ((B' + D') / (A' + B')) x|)
      MeasurePreserving (threeBranchFlipMap f₁ f₂ f₃ l m n) μ' μ' by
    rcases hsign with ⟨hA0, hA1⟩ | ⟨hA0, hA1⟩
    · exact hpos_case A B D hL hM hN hdet hA0 hA1 hη_gt hθ_gt
    · have hdet' : (-A) * (-D) - (-B) ^ 2 ≠ 0 := by convert hdet using 1; ring
      have hη' : (-B) / (-A) = B / A := neg_div_neg_eq B A
      have hθ' : ((-B) + (-D)) / ((-A) + (-B)) = (B + D) / (A + B) := by
        rw [← neg_add, ← neg_add, neg_div_neg_eq]
      have hmp := hpos_case (-A) (-B) (-D)
        (by simpa using hasNaturalDualMat_of_pos_scale (c := -1) hL)
        (by simpa using hasNaturalDualMat_of_pos_scale (c := -1) hM)
        (by simpa using hasNaturalDualMat_of_pos_scale (c := -1) hN)
        hdet' (by linarith) (by linarith) (by linarith) (by linarith)
      simpa [hη', hθ'] using hmp
  clear! A B D
  intro A B D hL hM hN hdet hA0 hA1 hη_gt hθ_gt μ'
  set ψ : ℝ → ℝ := mobiusEval (symmMobiusMat A B D)
  set y₀ : ℝ := ψ 0; set y₁ : ℝ := ψ (1 / 3); set y₂ : ℝ := ψ (2 / 3); set y₃ : ℝ := ψ 1
  have hy₀_eq : y₀ = B / A := by
    change mobiusEval (symmMobiusMat A B D) 0 = B / A; rw [mobiusEval_symmMobiusMat]; ring
  have hy₃_eq : y₃ = (B + D) / (A + B) := by
    change mobiusEval (symmMobiusMat A B D) 1 = (B + D) / (A + B)
    rw [mobiusEval_symmMobiusMat]; ring
  have hbL := flipBranchL_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (m := m) (n := n) hl
  have hbM := flipBranchM_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (l := l) (n := n) hm
  have hbN := flipBranchN_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (l := l) (m := m) hn
  obtain ⟨hL0, hL1⟩ := flipBranchL_den_pos (f₁ := f₁) hl
  obtain ⟨hM0, hM1⟩ := flipBranchM_den_pos (f₂ := f₂) hm
  obtain ⟨hN0, hN1⟩ := flipBranchN_den_pos (f₃ := f₃) hn
  have haL := branch_adjoint_endpoints hL hA0 hA1 hL0 hL1
    fun x hx ↦ ⟨(hbL.1 x hx).1.1, by linarith [(hbL.1 x hx).1.2]⟩
  have haM := branch_adjoint_endpoints hM hA0 hA1 hM0 hM1
    fun x hx ↦ ⟨by linarith [(hbM.1 x hx).1.1], by linarith [(hbM.1 x hx).1.2]⟩
  have haN := branch_adjoint_endpoints hN hA0 hA1 hN0 hN1
    fun x hx ↦ ⟨by linarith [(hbN.1 x hx).1.1], (hbN.1 x hx).1.2⟩
  have hψ_det_ne : (symmMobiusMat A B D).det ≠ 0 := by
    rw [Matrix.det_fin_two]; change A * D - B * B ≠ 0; rwa [sq] at hdet
  have hψ_mono :
      (y₀ ≤ y₁ ∧ y₁ ≤ y₂ ∧ y₂ ≤ y₃) ∨ (y₃ ≤ y₂ ∧ y₂ ≤ y₁ ∧ y₁ ≤ y₀) := by
    rcases lt_or_gt_of_ne hψ_det_ne with hneg | hpos
    · right
      have hanti := strictAntiOn_mobiusEval_Icc (symmMobiusMat A B D) hneg hA0 hA1
      exact ⟨le_of_lt (hanti ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num)),
        le_of_lt (hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)),
        le_of_lt (hanti ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))⟩
    · left
      have hmono := strictMonoOn_mobiusEval_Icc (symmMobiusMat A B D) hpos hA0 hA1
      exact ⟨le_of_lt (hmono ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)),
        le_of_lt (hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)),
        le_of_lt (hmono ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num))⟩
  have h1 : mobiusEval (flipBranchL f₁ l)ᵀ y₀ = y₀ ∧ mobiusEval (flipBranchL f₁ l)ᵀ y₃ = y₁ ∨
      mobiusEval (flipBranchL f₁ l)ᵀ y₀ = y₁ ∧ mobiusEval (flipBranchL f₁ l)ᵀ y₃ = y₀ := by
    rcases flipBranchL_endpoints (f₁ := f₁) hl with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩
    · exact Or.inl ⟨by rw [← haL.2.2.1, h0], by rw [← haL.2.2.2, h1]⟩
    · exact Or.inr ⟨by rw [← haL.2.2.1, h0], by rw [← haL.2.2.2, h1]⟩
  have h2 : mobiusEval (flipBranchM f₂ m)ᵀ y₀ = y₁ ∧ mobiusEval (flipBranchM f₂ m)ᵀ y₃ = y₂ ∨
      mobiusEval (flipBranchM f₂ m)ᵀ y₀ = y₂ ∧ mobiusEval (flipBranchM f₂ m)ᵀ y₃ = y₁ := by
    rcases flipBranchM_endpoints (f₂ := f₂) hm with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩
    · exact Or.inl ⟨by rw [← haM.2.2.1, h0], by rw [← haM.2.2.2, h1]⟩
    · exact Or.inr ⟨by rw [← haM.2.2.1, h0], by rw [← haM.2.2.2, h1]⟩
  have h3 : mobiusEval (flipBranchN f₃ n)ᵀ y₀ = y₂ ∧ mobiusEval (flipBranchN f₃ n)ᵀ y₃ = y₃ ∨
      mobiusEval (flipBranchN f₃ n)ᵀ y₀ = y₃ ∧ mobiusEval (flipBranchN f₃ n)ᵀ y₃ = y₂ := by
    rcases flipBranchN_endpoints (f₃ := f₃) hn with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩
    · exact Or.inl ⟨by rw [← haN.2.2.1, h0], by rw [← haN.2.2.2, h1]⟩
    · exact Or.inr ⟨by rw [← haN.2.2.1, h0], by rw [← haN.2.2.2, h1]⟩
  have hy_gt : -1 < y₀ ∧ -1 < y₁ ∧ -1 < y₂ ∧ -1 < y₃ := by
    have hy01 : -1 < y₀ := hy₀_eq ▸ hη_gt
    have hy31 : -1 < y₃ := hy₃_eq ▸ hθ_gt
    rcases hψ_mono with ⟨h01, h12, h23⟩ | ⟨h32, h21, h10⟩ <;>
      exact ⟨hy01, by linarith, by linarith, hy31⟩
  have hkuzmin : ∀ x ∈ Ioo (0 : ℝ) 1,
      |dualIntervalDensity (B / A) ((B + D) / (A + B)) (mobiusEval (flipBranchL f₁ l) x)| *
          mobiusJacobian (flipBranchL f₁ l) x +
        |dualIntervalDensity (B / A) ((B + D) / (A + B)) (mobiusEval (flipBranchM f₂ m) x)| *
          mobiusJacobian (flipBranchM f₂ m) x +
        |dualIntervalDensity (B / A) ((B + D) / (A + B)) (mobiusEval (flipBranchN f₃ n) x)| *
          mobiusJacobian (flipBranchN f₃ n) x =
        |dualIntervalDensity (B / A) ((B + D) / (A + B)) x| := by
    intro x hx
    rw [← hy₀_eq, ← hy₃_eq]
    have hV1 := one_add_mul_pos_of_endpoints hy_gt.1 hy_gt.2.2.2
      ⟨le_of_lt (hbL.1 x hx).1.1, by linarith [(hbL.1 x hx).1.2]⟩
    have hV2 := one_add_mul_pos_of_endpoints hy_gt.1 hy_gt.2.2.2
      (x := mobiusEval (flipBranchM f₂ m) x)
      ⟨by linarith [(hbM.1 x hx).1.1], by linarith [(hbM.1 x hx).1.2]⟩
    have hV3 := one_add_mul_pos_of_endpoints hy_gt.1 hy_gt.2.2.2
      ⟨by linarith [(hbN.1 x hx).1.1], le_of_lt (hbN.1 x hx).1.2⟩
    have hx03 := one_add_mul_pos_of_endpoints hy_gt.1 hy_gt.2.2.2 (Ioo_subset_Icc_self hx)
    have hx12 := one_add_mul_pos_of_endpoints hy_gt.2.1 hy_gt.2.2.1 (Ioo_subset_Icc_self hx)
    exact kuzmin_naturalDual_threeBranch (flipBranchL f₁ l) (flipBranchM f₂ m) (flipBranchN f₃ n)
      hψ_mono h1 h2 h3 (hbL.2.2 x hx) (hbM.2.2 x hx) (hbN.2.2 x hx)
      (by simpa [y₀, ψ, Matrix.transpose_apply] using haL.1 0 ⟨le_rfl, zero_le_one⟩)
      (by simpa [y₃, ψ, Matrix.transpose_apply] using haL.1 1 ⟨zero_le_one, le_rfl⟩)
      (by simpa [y₀, ψ, Matrix.transpose_apply] using haM.1 0 ⟨le_rfl, zero_le_one⟩)
      (by simpa [y₃, ψ, Matrix.transpose_apply] using haM.1 1 ⟨zero_le_one, le_rfl⟩)
      (by simpa [y₀, ψ, Matrix.transpose_apply] using haN.1 0 ⟨le_rfl, zero_le_one⟩)
      (by simpa [y₃, ψ, Matrix.transpose_apply] using haN.1 1 ⟨zero_le_one, le_rfl⟩)
      hx03.1 hx12.1 hx12.2 hx03.2 (ne_of_gt hV1.1) (ne_of_gt hV1.2)
      (ne_of_gt hV2.1) (ne_of_gt hV2.2) (ne_of_gt hV3.1) (ne_of_gt hV3.2)
  exact measurePreserving_of_kuzmin_threeBranch (threeBranchFlipMap f₁ f₂ f₃ l m n)
    (flipBranchL f₁ l) (flipBranchM f₂ m) (flipBranchN f₃ n)
    (fun x ↦ |dualIntervalDensity (B / A) ((B + D) / (A + B)) x|)
    (by norm_num) (by norm_num) (by norm_num)
    (measurable_threeBranchFlipMap f₁ f₂ f₃ l m n)
    (continuous_abs.measurable.comp (measurable_dualIntervalDensity (B / A) ((B + D) / (A + B))))
    (fun _ _ ↦ abs_nonneg _)
    hbL.1 hbM.1 hbN.1 hbL.2.1 hbM.2.1 hbN.2.1 hbL.2.2 hbM.2.2 hbN.2.2 hkuzmin

private lemma singular_branch_weight (M : Matrix (Fin 2) (Fin 2) ℝ) {η : ℝ}
    (hfix : mobiusEval Mᵀ η = η)
    (hd0 : M 0 0 ≠ 0) (hd1 : M 0 0 + M 0 1 ≠ 0)
    (hdenη : M 0 0 + M 1 0 * η ≠ 0) (h1η : 1 + η ≠ 0) :
    M.det / ((1 + η) * (M 0 0 + M 1 0 * η) ^ 2) =
      mobiusEval M 1 / (1 + η * mobiusEval M 1) -
        mobiusEval M 0 / (1 + η * mobiusEval M 0) := by
  have hfix' : M 0 1 + M 1 1 * η = η * (M 0 0 + M 1 0 * η) := by
    simp only [mobiusEval_def, Matrix.transpose_apply] at hfix
    exact (div_eq_iff hdenη).mp hfix
  have hdenM0 : 1 + η * mobiusEval M 0 = (M 0 0 + M 1 0 * η) / M 0 0 := by
    simp only [mobiusEval_zero]; field_simp [hd0]
  have hdenM1 : 1 + η * mobiusEval M 1 =
      (1 + η) * (M 0 0 + M 1 0 * η) / (M 0 0 + M 0 1) := by
    simp only [mobiusEval_one]; field_simp [hd1]; linear_combination hfix'
  have hnum0 : mobiusEval M 0 / (1 + η * mobiusEval M 0) = M 1 0 / (M 0 0 + M 1 0 * η) := by
    rw [hdenM0, mobiusEval_zero, div_div_div_cancel_right₀ hd0]
  have hnum1 : mobiusEval M 1 / (1 + η * mobiusEval M 1) =
      (M 1 0 + M 1 1) / ((1 + η) * (M 0 0 + M 1 0 * η)) := by
    rw [hdenM1, mobiusEval_one, div_div_div_cancel_right₀ hd1]
  rw [hnum1, hnum0, Matrix.det_fin_two]
  field_simp [h1η, hdenη]
  linear_combination -M 1 0 * hfix'

private lemma singular_branch_abs_weight (M : Matrix (Fin 2) (Fin 2) ℝ) {η a b : ℝ}
    (hfix : mobiusEval Mᵀ η = η)
    (hd0 : M 0 0 ≠ 0) (hd1 : M 0 0 + M 0 1 ≠ 0)
    (hdenη : M 0 0 + M 1 0 * η ≠ 0) (h1η : 0 < 1 + η)
    (hend : (0 < M.det ∧ mobiusEval M 0 = a ∧ mobiusEval M 1 = b) ∨
      (M.det < 0 ∧ mobiusEval M 0 = b ∧ mobiusEval M 1 = a)) :
    |M.det| / (M 0 0 + M 1 0 * η) ^ 2 / (1 + η) =
      b / (1 + η * b) - a / (1 + η * a) := by
  have hw := singular_branch_weight M hfix hd0 hd1 hdenη (ne_of_gt h1η)
  rw [div_div, mul_comm ((M 0 0 + M 1 0 * η) ^ 2)]
  rcases hend with ⟨hpos, h0, h1⟩ | ⟨hneg, h0, h1⟩
  · rw [abs_of_pos hpos, hw, h0, h1]
  · rw [abs_of_neg hneg, neg_div, hw, h0, h1]; ring

private lemma measurePreserving_threeBranchFlipMap_of_singularDual
    (f₁ f₂ f₃ : Bool) {l m n A B D : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hL : HasNaturalDualMat (flipBranchL f₁ l) A B D)
    (hM : HasNaturalDualMat (flipBranchM f₂ m) A B D)
    (hN : HasNaturalDualMat (flipBranchN f₃ n) A B D)
    (hdet : A * D - B ^ 2 = 0)
    (hA0 : 0 < A) (hA1 : 0 < A + B)
    (hη_gt : -1 < B / A) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (normDualDensity (B / A) ((B + D) / (A + B)) x))
    MeasurePreserving (threeBranchFlipMap f₁ f₂ f₃ l m n) μ μ := by
  intro μ
  set η : ℝ := B / A
  have hθ_eq : (B + D) / (A + B) = η := by
    simp only [η]; rw [div_eq_div_iff (ne_of_gt hA1) (ne_of_gt hA0)]; linear_combination hdet
  have hψ_const : ∀ t ∈ Icc (0 : ℝ) 1, mobiusEval (symmMobiusMat A B D) t = η := by
    intro t ht
    rw [mobiusEval_symmMobiusMat]; simp only [η]
    rw [div_eq_div_iff (ne_of_gt (affine_pos_Icc hA0 hA1 ht)) (ne_of_gt hA0)]
    linear_combination t * hdet
  have hbL := flipBranchL_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (m := m) (n := n) hl
  have hbM := flipBranchM_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (l := l) (n := n) hm
  have hbN := flipBranchN_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (l := l) (m := m) hn
  obtain ⟨hL0, hL1⟩ := flipBranchL_den_pos (f₁ := f₁) hl
  obtain ⟨hM0, hM1⟩ := flipBranchM_den_pos (f₂ := f₂) hm
  obtain ⟨hN0, hN1⟩ := flipBranchN_den_pos (f₃ := f₃) hn
  have haL := branch_adjoint_endpoints hL hA0 hA1 hL0 hL1
    fun x hx ↦ ⟨(hbL.1 x hx).1.1, by linarith [(hbL.1 x hx).1.2]⟩
  have haM := branch_adjoint_endpoints hM hA0 hA1 hM0 hM1
    fun x hx ↦ ⟨by linarith [(hbM.1 x hx).1.1], by linarith [(hbM.1 x hx).1.2]⟩
  have haN := branch_adjoint_endpoints hN hA0 hA1 hN0 hN1
    fun x hx ↦ ⟨by linarith [(hbN.1 x hx).1.1], (hbN.1 x hx).1.2⟩
  have hψ0 : mobiusEval (symmMobiusMat A B D) 0 = η := hψ_const 0 ⟨le_rfl, zero_le_one⟩
  have hfixL : mobiusEval (flipBranchL f₁ l)ᵀ η = η := by
    have h := haL.2.2.1; rw [hψ0] at h; rw [← h]
    rcases flipBranchL_endpoints (f₁ := f₁) hl with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;>
      · rw [h0]; exact hψ_const _ ⟨by norm_num, by norm_num⟩
  have hfixM : mobiusEval (flipBranchM f₂ m)ᵀ η = η := by
    have h := haM.2.2.1; rw [hψ0] at h; rw [← h]
    rcases flipBranchM_endpoints (f₂ := f₂) hm with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;>
      · rw [h0]; exact hψ_const _ ⟨by norm_num, by norm_num⟩
  have hfixN : mobiusEval (flipBranchN f₃ n)ᵀ η = η := by
    have h := haN.2.2.1; rw [hψ0] at h; rw [← h]
    rcases flipBranchN_endpoints (f₃ := f₃) hn with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;>
      · rw [h0]; exact hψ_const _ ⟨by norm_num, by norm_num⟩
  have hdenL : flipBranchL f₁ l 0 0 + flipBranchL f₁ l 1 0 * η ≠ 0 := by
    simpa [hψ0, Matrix.transpose_apply] using haL.1 0 ⟨le_rfl, zero_le_one⟩
  have hdenM : flipBranchM f₂ m 0 0 + flipBranchM f₂ m 1 0 * η ≠ 0 := by
    simpa [hψ0, Matrix.transpose_apply] using haM.1 0 ⟨le_rfl, zero_le_one⟩
  have hdenN : flipBranchN f₃ n 0 0 + flipBranchN f₃ n 1 0 * η ≠ 0 := by
    simpa [hψ0, Matrix.transpose_apply] using haN.1 0 ⟨le_rfl, zero_le_one⟩
  have h1η : 0 < 1 + η := by linarith
  have hwL := singular_branch_abs_weight (flipBranchL f₁ l) hfixL (ne_of_gt hL0) (ne_of_gt hL1)
    hdenL h1η (flipBranchL_endpoints hl)
  have hwM := singular_branch_abs_weight (flipBranchM f₂ m) hfixM (ne_of_gt hM0) (ne_of_gt hM1)
    hdenM h1η (flipBranchM_endpoints hm)
  have hwN := singular_branch_abs_weight (flipBranchN f₃ n) hfixN (ne_of_gt hN0) (ne_of_gt hN1)
    hdenN h1η (flipBranchN_endpoints hn)
  have hsum :
      |(flipBranchL f₁ l).det| / (flipBranchL f₁ l 0 0 + flipBranchL f₁ l 1 0 * η) ^ 2 +
        |(flipBranchM f₂ m).det| / (flipBranchM f₂ m 0 0 + flipBranchM f₂ m 1 0 * η) ^ 2 +
        |(flipBranchN f₃ n).det| / (flipBranchN f₃ n 0 0 + flipBranchN f₃ n 1 0 * η) ^ 2 = 1 := by
    refine (div_left_inj₀ (ne_of_gt h1η)).mp ?_
    rw [add_div, add_div, hwL, hwM, hwN]
    simp only [zero_div, sub_zero, mul_one]; ring
  have hdens_eq : normDualDensity (B / A) ((B + D) / (A + B)) = singularDualDensity η := by
    ext x; rw [hθ_eq, normDualDensity_def, singularDualDensity_def, sq]
  have hμ_eq : μ = (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (singularDualDensity η x)) := by
    simp only [μ, ← hdens_eq]
  rw [hμ_eq]
  refine measurePreserving_of_kuzmin_threeBranch (threeBranchFlipMap f₁ f₂ f₃ l m n)
    (flipBranchL f₁ l) (flipBranchM f₂ m) (flipBranchN f₃ n) (singularDualDensity η)
    (by norm_num) (by norm_num) (by norm_num) (measurable_threeBranchFlipMap f₁ f₂ f₃ l m n)
    (by rw [← hdens_eq]; exact measurable_normDualDensity (B / A) ((B + D) / (A + B)))
    (fun _ _ ↦ by rw [singularDualDensity_def]; exact div_nonneg zero_le_one (sq_nonneg _))
    hbL.1 hbM.1 hbN.1 hbL.2.1 hbM.2.1 hbN.2.1 hbL.2.2 hbM.2.2 hbN.2.2
    fun x hx ↦ kuzmin_singularDual_threeBranch
      (flipBranchL f₁ l) (flipBranchM f₂ m) (flipBranchN f₃ n)
      hfixL hfixM hfixN (hbL.2.2 x hx) (hbM.2.2 x hx) (hbN.2.2 x hx) hdenL hdenM hdenN hsum

/-- **Normalized master measure-invariance theorem**: If $0 < \lambda, \mu, \nu$ and all three
branches of `threeBranchFlipMap f₁ f₂ f₃ l m n` admit a natural dual $\Psi(A, B, D)$ whose
denominator $A + B t$ has constant nonzero sign on $[0, 1]$ with endpoints $\eta = B/A > -1$ and
$\theta = (B + D)/(A + B) > -1$ (without requiring $\det \Psi \neq 0$), then the normalized dual
measure $\mu = (\mathrm{volume.restrict}\ [0, 1])\mathrm{.withDensity}\
(\mathrm{ENNReal.ofReal} \circ \mathrm{normDualDensity}\ \eta\ \theta)$
is `MeasurePreserving` for `threeBranchFlipMap f₁ f₂ f₃ l m n`. -/
theorem measurePreserving_threeBranchFlipMap_of_normDual
    (f₁ f₂ f₃ : Bool) {l m n A B D : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hL : HasNaturalDualMat (flipBranchL f₁ l) A B D)
    (hM : HasNaturalDualMat (flipBranchM f₂ m) A B D)
    (hN : HasNaturalDualMat (flipBranchN f₃ n) A B D)
    (hsign : (0 < A ∧ 0 < A + B) ∨ (A < 0 ∧ A + B < 0))
    (hη_gt : -1 < B / A) (hθ_gt : -1 < (B + D) / (A + B)) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (normDualDensity (B / A) ((B + D) / (A + B)) x))
    MeasurePreserving (threeBranchFlipMap f₁ f₂ f₃ l m n) μ μ := by
  intro μ
  by_cases hdet : A * D - B ^ 2 = 0
  · rcases hsign with ⟨hA0, hA1⟩ | ⟨hA0, hA1⟩
    · exact measurePreserving_threeBranchFlipMap_of_singularDual f₁ f₂ f₃
        hl hm hn hL hM hN hdet hA0 hA1 hη_gt
    · have hdet' : (-A) * (-D) - (-B) ^ 2 = 0 := by linear_combination hdet
      have hη' : (-B) / (-A) = B / A := neg_div_neg_eq B A
      have hθ' : ((-B) + (-D)) / ((-A) + (-B)) = (B + D) / (A + B) := by
        rw [← neg_add, ← neg_add, neg_div_neg_eq]
      have hmp := measurePreserving_threeBranchFlipMap_of_singularDual f₁ f₂ f₃
        hl hm hn
        (by simpa using hasNaturalDualMat_of_pos_scale (c := -1) hL)
        (by simpa using hasNaturalDualMat_of_pos_scale (c := -1) hM)
        (by simpa using hasNaturalDualMat_of_pos_scale (c := -1) hN)
        hdet' (by linarith) (by linarith) (by linarith)
      simpa [μ, hη', hθ'] using hmp
  · have hA_ne : A ≠ 0 := by rcases hsign with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hAB_ne : A + B ≠ 0 := by rcases hsign with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hdiff_ne : (B + D) / (A + B) - B / A ≠ 0 := by
      rw [div_sub_div _ _ hAB_ne hA_ne]
      refine div_ne_zero ?_ (mul_ne_zero hAB_ne hA_ne)
      have heq : (B + D) * A - (A + B) * B = A * D - B ^ 2 := by ring
      rw [heq]; exact hdet
    have hc_pos : 0 < ENNReal.ofReal |(B + D) / (A + B) - B / A| :=
      ENNReal.ofReal_pos.mpr (abs_pos.mpr hdiff_ne)
    have hmp_dual := measurePreserving_threeBranchFlipMap_of_naturalDual f₁ f₂ f₃
      hl hm hn hL hM hN hdet hsign hη_gt hθ_gt
    have hsmul := dualIntervalMeasure_eq_smul_normDualMeasure hη_gt hθ_gt
    have hTmeas := measurable_threeBranchFlipMap f₁ f₂ f₃ l m n
    refine ⟨hTmeas, Measure.ext fun E hE ↦ ?_⟩
    have hE_eq := congrArg (fun ν : Measure ℝ ↦ ν E) hmp_dual.map_eq
    simp only [hsmul, Measure.map_apply hTmeas hE, smul_apply, smul_eq_mul] at hE_eq
    rw [Measure.map_apply hTmeas hE]
    exact (ENNReal.mul_right_inj (ne_of_gt hc_pos) ENNReal.ofReal_ne_top).mp hE_eq

private lemma boundary_density_eval (M : Matrix (Fin 2) (Fin 2) ℝ) {x num den : ℝ}
    (hd : M 0 0 + M 0 1 * x ≠ 0) (hden : den ≠ 0)
    (hprod : (M 1 0 + M 1 1 * x) * ((M 0 0 + M 0 1 * x) - (M 1 0 + M 1 1 * x)) ≠ 0)
    (heq : |M.det| * den =
      num * ((M 1 0 + M 1 1 * x) * ((M 0 0 + M 0 1 * x) - (M 1 0 + M 1 1 * x)))) :
    (1 / (mobiusEval M x * (1 - mobiusEval M x))) * mobiusJacobian M x = num / den := by
  simp only [mobiusEval_def, mobiusJacobian_def]
  have h1 : (M 1 0 + M 1 1 * x) / (M 0 0 + M 0 1 * x) *
      (1 - (M 1 0 + M 1 1 * x) / (M 0 0 + M 0 1 * x)) =
      ((M 1 0 + M 1 1 * x) * ((M 0 0 + M 0 1 * x) - (M 1 0 + M 1 1 * x))) /
        (M 0 0 + M 0 1 * x) ^ 2 := by
    rw [one_sub_div hd, div_mul_div_comm, sq]
  rw [h1, one_div_div, div_mul_div_comm, mul_comm ((M 0 0 + M 0 1 * x) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hd), div_eq_div_iff hprod hden]
  exact heq

/-- **Boundary $(3, 3, 1)$ invariant measure**: At $(\lambda, \mu, \nu) = (3, 3, 1)$ and for any
flip switches $(f_1, f_2, f_3)$ with $f_1 = f_3$ (covering $T$, $S_2$, $S_{13}$, and $S_{123}$),
the measure $\mu = (\mathrm{volume.restrict}\ [0, 1])\mathrm{.withDensity}\
(\mathrm{ENNReal.ofReal} \circ (x \mapsto 1 / (x (1 - x))))$ is strictly positive on $[0, 1]$ and
`MeasurePreserving` for `threeBranchFlipMap f₁ f₂ f₃ 3 3 1`. -/
theorem measurePreserving_threeBranchFlipMap_3_3_1
    (f₁ f₂ f₃ : Bool) (hf : f₁ = f₃) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (1 / (x * (1 - x))))
    0 < μ (Icc 0 1) ∧ MeasurePreserving (threeBranchFlipMap f₁ f₂ f₃ 3 3 1) μ μ := by
  intro μ
  have hpos : 0 < μ (Icc 0 1) := by
    simp only [μ, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_self]
    have hlower : ∀ x ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal 4 ≤ ENNReal.ofReal (1 / (x * (1 - x))) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod_pos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
      have hprod_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have h4 : (4 : ℝ) = 1 / (1 / 4) := by norm_num
      rw [h4]
      exact one_div_le_one_div_of_le hprod_pos hprod_le
    have hvol : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo]; norm_num
    calc (0 : ENNReal) < ENNReal.ofReal 4 := ENNReal.ofReal_pos.mpr (by norm_num)
      _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal 4 := by rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (x * (1 - x))) :=
          setLIntegral_mono' measurableSet_Ioo hlower
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / (x * (1 - x))) :=
          lintegral_mono_set Ioo_subset_Icc_self
  have hbL := flipBranchL_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (m := 3) (n := 1)
    (by norm_num : (0 : ℝ) < 3)
  have hbM := flipBranchM_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (l := 3) (n := 1)
    (by norm_num : (0 : ℝ) < 3)
  have hbN := flipBranchN_branch (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (l := 3) (m := 3)
    (by norm_num : (0 : ℝ) < 1)
  have hkuzmin : ∀ x ∈ Ioo (0 : ℝ) 1,
      (1 / (mobiusEval (flipBranchL f₁ 3) x * (1 - mobiusEval (flipBranchL f₁ 3) x))) *
          mobiusJacobian (flipBranchL f₁ 3) x +
        (1 / (mobiusEval (flipBranchM f₂ 3) x * (1 - mobiusEval (flipBranchM f₂ 3) x))) *
          mobiusJacobian (flipBranchM f₂ 3) x +
        (1 / (mobiusEval (flipBranchN f₃ 1) x * (1 - mobiusEval (flipBranchN f₃ 1) x))) *
          mobiusJacobian (flipBranchN f₃ 1) x =
        1 / (x * (1 - x)) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2x : 2 - x ≠ 0 := by linarith [hx.2]
    have hM_term :
        (1 / (mobiusEval (flipBranchM f₂ 3) x * (1 - mobiusEval (flipBranchM f₂ 3) x))) *
          mobiusJacobian (flipBranchM f₂ 3) x = 3 / ((1 + x) * (2 - x)) := by
      cases f₂ <;> refine boundary_density_eval _ (hbM.2.2 x hx) (mul_ne_zero hx1 h2x) ?_ ?_
      · simp only [flipBranchM_false, branchMatM_00, branchMatM_01, branchMatM_10, branchMatM_11]
        exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
      · simp only [flipBranchM_false, Matrix.det_fin_two, branchMatM_00, branchMatM_01,
          branchMatM_10, branchMatM_11]; norm_num; ring
      · simp only [flipBranchM_true, flippedMatM_00, flippedMatM_01, flippedMatM_10, flippedMatM_11]
        exact mul_ne_zero (by linarith [hx.2]) (by linarith [hx.1])
      · simp only [flipBranchM_true, Matrix.det_fin_two, flippedMatM_00, flippedMatM_01,
          flippedMatM_10, flippedMatM_11]; norm_num; ring
    rw [hM_term]
    subst hf
    cases f₁
    · have hL_term :
          (1 / (mobiusEval (flipBranchL false 3) x * (1 - mobiusEval (flipBranchL false 3) x))) *
            mobiusJacobian (flipBranchL false 3) x = 1 / (x * (1 + x)) := by
        refine boundary_density_eval _ (hbL.2.2 x hx) (mul_ne_zero hx0 hx1) ?_ ?_
        · simp only [flipBranchL_false, branchMatL_00, branchMatL_01, branchMatL_10, branchMatL_11]
          exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.1])
        · simp only [flipBranchL_false, Matrix.det_fin_two, branchMatL_00, branchMatL_01,
            branchMatL_10, branchMatL_11]; norm_num; ring
      have hN_term :
          (1 / (mobiusEval (flipBranchN false 1) x * (1 - mobiusEval (flipBranchN false 1) x))) *
            mobiusJacobian (flipBranchN false 1) x = 1 / ((2 - x) * (1 - x)) := by
        refine boundary_density_eval _ (hbN.2.2 x hx) (mul_ne_zero h2x h1x) ?_ ?_
        · simp only [flipBranchN_false, branchMatN_00, branchMatN_01, branchMatN_10, branchMatN_11]
          exact mul_ne_zero (by linarith [hx.2]) (by linarith [hx.2])
        · simp only [flipBranchN_false, Matrix.det_fin_two, branchMatN_00, branchMatN_01,
            branchMatN_10, branchMatN_11]; norm_num; ring
      rw [hL_term, hN_term]; field_simp [hx0, h1x, hx1, h2x]; ring
    · have hL_term :
          (1 / (mobiusEval (flipBranchL true 3) x * (1 - mobiusEval (flipBranchL true 3) x))) *
            mobiusJacobian (flipBranchL true 3) x = 1 / ((1 - x) * (2 - x)) := by
        refine boundary_density_eval _ (hbL.2.2 x hx) (mul_ne_zero h1x h2x) ?_ ?_
        · simp only [flipBranchL_true, flippedMatL_00, flippedMatL_01, flippedMatL_10,
            flippedMatL_11]
          exact mul_ne_zero (by linarith [hx.2]) (by linarith [hx.2])
        · simp only [flipBranchL_true, Matrix.det_fin_two, flippedMatL_00, flippedMatL_01,
            flippedMatL_10, flippedMatL_11]; norm_num; ring
      have hN_term :
          (1 / (mobiusEval (flipBranchN true 1) x * (1 - mobiusEval (flipBranchN true 1) x))) *
            mobiusJacobian (flipBranchN true 1) x = 1 / (x * (1 + x)) := by
        refine boundary_density_eval _ (hbN.2.2 x hx) (mul_ne_zero hx0 hx1) ?_ ?_
        · simp only [flipBranchN_true, flippedMatN_00, flippedMatN_01, flippedMatN_10,
            flippedMatN_11]
          exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.1])
        · simp only [flipBranchN_true, Matrix.det_fin_two, flippedMatN_00, flippedMatN_01,
            flippedMatN_10, flippedMatN_11]; norm_num; ring
      rw [hL_term, hN_term]; field_simp [hx0, h1x, hx1, h2x]; ring
  refine ⟨hpos, measurePreserving_of_kuzmin_threeBranch
    (threeBranchFlipMap f₁ f₂ f₃ 3 3 1)
    (flipBranchL f₁ 3) (flipBranchM f₂ 3) (flipBranchN f₃ 1)
    (fun x ↦ 1 / (x * (1 - x)))
    (by norm_num) (by norm_num) (by norm_num)
    (measurable_threeBranchFlipMap f₁ f₂ f₃ 3 3 1)
    (measurable_const.div (measurable_id.mul (measurable_const.sub measurable_id)))
    (fun x hx ↦ div_nonneg zero_le_one (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)))
    hbL.1 hbM.1 hbN.1 hbL.2.1 hbM.2.1 hbN.2.1 hbL.2.2 hbM.2.2 hbN.2.2 hkuzmin⟩

end ThreeBranchMaps

end Papers.arxiv_2602_19744
