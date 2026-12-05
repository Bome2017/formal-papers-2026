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

public import Papers.arxiv_2602_19744.ThreeBranchMaps

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invariant Measures for Three-Branch Piecewise Fractional Linear Maps

Measure-theoretic formalization of Theorems 1–3 and the Remark after Theorem 3 in Sections 1–3
of Fritz Schweiger, *Invariant measures for piecewise fractional linear maps*
(`arXiv:2602.19744v1`), built on `ThreeBranchMaps.lean` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.19744».theorem_1_1_measurePreserving`,
  `Papers.«arxiv-2602.19744».theorem_1_1_measurePreserving_witness`,
  `Papers.«arxiv-2602.19744».theorem_1_2_measurePreserving`,
  `Papers.«arxiv-2602.19744».theorem_1_2_boundary_3_3_1`,
  `Papers.«arxiv-2602.19744».theorem_1_2_measurePreserving_witness`,
  `Papers.«arxiv-2602.19744».theorem_1_3_measurePreserving`,
  `Papers.«arxiv-2602.19744».theorem_1_3_measurePreserving_witness`:
  general `MeasureTheory.MeasurePreserving` theorems (via `normDualDensity`, remaining strictly
  positive and finite even at $\lambda = 1$), $(3, 3, 1)$ boundary coverage, and concrete witnesses
  for Theorems 1(1)–(3).
- `Papers.«arxiv-2602.19744».theorem_2_1_measurePreserving_witness`,
  `Papers.«arxiv-2602.19744».theorem_2_2_measurePreserving_witness`:
  non-sharing witnesses for Theorems 2(1) and 2(2), proving that $T$ and $S_{12}$ (respectively
  $T$ and $S_{23}$) preserve distinct invariant measures and $S_{12}$ (respectively $S_{23}$) does
  not preserve $\mu_T$.
- `Papers.«arxiv-2602.19744».theorem_3_measurePreserving_family`,
  `Papers.«arxiv-2602.19744».theorem_3_boundary_3_3_1`,
  `Papers.«arxiv-2602.19744».theorem_2_3_measurePreserving_family`,
  `Papers.«arxiv-2602.19744».theorem_2_3_boundary_3_3_1`,
  `Papers.«arxiv-2602.19744».thm2_3_nonlinear_common_measure`:
  unconditional common `MeasurePreserving` families along $\mu = 3, \lambda\nu = 3$ for
  $\lambda \in (0, 3)$ (including Lebesgue measure at $\lambda = 1$), $(3, 3, 1)$ boundary
  coverage, and the counterexample to the linearity claim in Theorem 2(3).
- `Papers.«arxiv-2602.19744».remark_thm3_exceptional_dual_measurePreserving`:
  `MeasurePreserving` invariant measures for both $T$ (via the exceptional dual $[1/2, \xi]$) and
  $S_{123}$ (via its natural dual) at the algebraic parameters in the Remark after Theorem 3.

## Source correspondence

- `InvariantMeasures.tex` (Sections 1–3, lines 73–156).

## Formalization notes

- **Counterexample for Theorem 2(3)** (`InvariantMeasures.tex`, line 113): Theorem 2(3) asserts
  that $T$ and $S_{13}$ share an invariant measure only in the linear case $(\lambda, \mu, \nu) =
  (1, 3, 3)$, even though line 131 of the proof derives the reversed-orientation branch $\mu = 3$,
  $\lambda \nu = 3$. `thm2_3_nonlinear_common_measure` and `theorem_2_3_measurePreserving_family`
  prove rigorously that $T$ and $S_{13}$ share the exact same positive finite invariant measure on
  $[0, 1]$ at $(\lambda, \mu, \nu) = (2, 3, 3/2)$ and for every $\lambda \in (0, 3)$ with
  $\mu = 3$, $\nu = 3 / \lambda$, as well as the positive boundary measure at $(3, 3, 1)$.
-/

public section

namespace Papers.arxiv_2602_19744

open MeasureTheory Set

section WitnessesAndHelpers

private lemma condCS1_eq (l m n : ℝ) :
    condCS1 l m n = l * m * n + 3 * l * m + 12 * m - (9 * n + 27) := rfl

private lemma condCS2_eq (l m n : ℝ) : condCS2 l m n = l * m * n - 9 := rfl

private lemma condCS3_eq (l m n : ℝ) :
    condCS3 l m n = 4 * l * n - m * n - l * m * n + 3 * l + 3 := rfl

private lemma condCS12_eq (l m n : ℝ) :
    condCS12 l m n = m * n - l * n - 3 * l - 3 := rfl

private lemma condCS23_eq (l m n : ℝ) :
    condCS23 l m n = l * m * n + 3 * m - 9 * n + 3 * l * m := rfl

private lemma condCS123_eq (l m n : ℝ) :
    condCS123 l m n = l * m - 4 * l * n + m * n - 3 * l + 4 * m - 3 * n := rfl

private lemma measurePreserving_dualInterval_single
    (f₁ f₂ f₃ : Bool) {l m n A B D η θ : ℝ}
    (hL : HasNaturalDualMat (flipBranchL f₁ l) A B D)
    (hM : HasNaturalDualMat (flipBranchM f₂ m) A B D)
    (hN : HasNaturalDualMat (flipBranchN f₃ n) A B D)
    (hl : 0 < l := by norm_num) (hm : 0 < m := by norm_num) (hn : 0 < n := by norm_num)
    (hdet : A * D - B ^ 2 ≠ 0 := by norm_num)
    (hsign : (0 < A ∧ 0 < A + B) ∨ (A < 0 ∧ A + B < 0) := by
      exact Or.inl ⟨by norm_num, by norm_num⟩)
    (hne : η ≠ θ := by norm_num) (hη : -1 < η := by norm_num) (hθ : -1 < θ := by norm_num)
    (hη_eq : B / A = η := by norm_num) (hθ_eq : (B + D) / (A + B) = θ := by norm_num) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity η θ x|)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (threeBranchFlipMap f₁ f₂ f₃ l m n) μ μ := by
  intro μ
  have hmeas := dualIntervalMeasure_pos_and_finite hne hη hθ
  have hmp := measurePreserving_threeBranchFlipMap_of_naturalDual f₁ f₂ f₃
    hl hm hn hL hM hN hdet hsign (hη_eq ▸ hη) (hθ_eq ▸ hθ)
  rw [hη_eq, hθ_eq] at hmp
  exact ⟨hmeas.1, hmeas.2, hmp⟩

private lemma measurePreserving_common_dualInterval_norm {l m n A B D A' B' D' η θ : ℝ}
    (f₁ f₂ f₃ : Bool)
    (hL' : HasNaturalDualMat (flipBranchL f₁ l) A' B' D')
    (hM' : HasNaturalDualMat (flipBranchM f₂ m) A' B' D')
    (hN' : HasNaturalDualMat (flipBranchN f₃ n) A' B' D')
    (hl : 0 < l := by norm_num) (hm : 0 < m := by norm_num) (hn : 0 < n := by norm_num)
    (hL : HasNaturalDualMat (branchMatL l) A B D := by
      rw [hasNaturalDualMat_branchMatL_iff]; norm_num)
    (hM : HasNaturalDualMat (branchMatM m) A B D := by
      rw [hasNaturalDualMat_branchMatM_iff]; norm_num)
    (hN : HasNaturalDualMat (branchMatN n) A B D := by
      rw [hasNaturalDualMat_branchMatN_iff]; norm_num)
    (hdet : A * D - B ^ 2 ≠ 0 := by norm_num)
    (hsign : (0 < A ∧ 0 < A + B) ∨ (A < 0 ∧ A + B < 0) := by
      exact Or.inl ⟨by norm_num, by norm_num⟩)
    (hdet' : A' * D' - B' ^ 2 ≠ 0 := by norm_num)
    (hsign' : (0 < A' ∧ 0 < A' + B') ∨ (A' < 0 ∧ A' + B' < 0) := by
      exact Or.inl ⟨by norm_num, by norm_num⟩)
    (hne : η ≠ θ := by norm_num) (hη : -1 < η := by norm_num) (hθ : -1 < θ := by norm_num)
    (hη_eq : B / A = η := by norm_num) (hθ_eq : (B + D) / (A + B) = θ := by norm_num)
    (hη'_eq : B' / A' = η := by norm_num) (hθ'_eq : (B' + D') / (A' + B') = θ := by norm_num) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity η θ x|)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l m n) μ μ ∧
      MeasurePreserving (threeBranchFlipMap f₁ f₂ f₃ l m n) μ μ := by
  have hT := measurePreserving_dualInterval_single false false false
    hL hM hN hl hm hn hdet hsign hne hη hθ hη_eq hθ_eq
  have hS := measurePreserving_dualInterval_single f₁ f₂ f₃
    hL' hM' hN' hl hm hn hdet' hsign' hne hη hθ hη'_eq hθ'_eq
  exact ⟨hT.1, hT.2.1, hT.2.2, hS.2.2⟩

private lemma theorem_1_normDual_common (f₁ f₂ f₃ : Bool) {l m n η θ A' B' D' : ℝ}
    (hl0 : 0 < l) (hl3 : l < 3) (hm : 0 < m) (hn1 : 1 < n) (hCT : condCT l m n = 0)
    (hη_def : η = (3 * l - 3) / (3 - l)) (hθ_def : θ = (n - 3) / 2)
    (hL' : HasNaturalDualMat (flipBranchL f₁ l) A' B' D')
    (hM' : HasNaturalDualMat (flipBranchM f₂ m) A' B' D')
    (hN' : HasNaturalDualMat (flipBranchN f₃ n) A' B' D')
    (hsign' : (0 < A' ∧ 0 < A' + B') ∨ (A' < 0 ∧ A' + B' < 0))
    (hη_eq : B' / A' = η) (hθ_eq : (B' + D') / (A' + B') = θ) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (normDualDensity η θ x))
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l m n) μ μ ∧
      MeasurePreserving (threeBranchFlipMap f₁ f₂ f₃ l m n) μ μ := by
  intro μ
  subst hη_def hθ_def
  have hn0 : 0 < n := by linarith
  have h3l : 0 < 3 - l := sub_pos.mpr hl3
  have hη_gt : -1 < (3 * l - 3) / (3 - l) := by rw [lt_div_iff₀ h3l]; linarith
  have hθ_gt : -1 < (n - 3) / 2 := by linarith
  have hmeas := normDualMeasure_pos_and_finite hη_gt hθ_gt
  have hT_eq1 : (3 * l - 3) / (3 - l) = (3 * l - 3) / (3 - l) := rfl
  have hT_eq2 : ((3 * l - 3) + (3 + l * n - 6 * l)) / ((3 - l) + (3 * l - 3)) = (n - 3) / 2 := by
    have hAB : (3 - l) + (3 * l - 3) = 2 * l := by ring
    have hBD : (3 * l - 3) + (3 + l * n - 6 * l) = l * (n - 3) := by ring
    rw [hAB, hBD]
    field_simp [ne_of_gt hl0]
  have hT := measurePreserving_threeBranchFlipMap_of_normDual false false false
    (l := l) (m := m) (n := n) (A := 3 - l) (B := 3 * l - 3) (D := 3 + l * n - 6 * l)
    hl0 hm hn0
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; ring)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; rw [condCT_def] at hCT
        linear_combination 3 * hCT)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; ring)
    (Or.inl ⟨h3l, by linarith⟩) (hT_eq1 ▸ hη_gt) (hT_eq2 ▸ hθ_gt)
  have hS := measurePreserving_threeBranchFlipMap_of_normDual f₁ f₂ f₃
    (l := l) (m := m) (n := n) (A := A') (B := B') (D := D')
    hl0 hm hn0 hL' hM' hN' hsign' (hη_eq ▸ hη_gt) (hθ_eq ▸ hθ_gt)
  rw [hT_eq1, hT_eq2] at hT
  rw [hη_eq, hθ_eq] at hS
  exact ⟨hmeas.1, hmeas.2, hT, hS⟩

private lemma withDensity_Icc_lower {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hs : MeasurableSet s) (hs_sub : s ⊆ Icc (0 : ℝ) 1)
    (hc : ∀ x ∈ s, c ≤ f x) :
    ENNReal.ofReal c * volume s ≤
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (f x))) s := by
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs, inter_eq_self_of_subset_left hs_sub,
    ← setLIntegral_const s (ENNReal.ofReal c)]
  exact setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal (hc x hx)

private lemma withDensity_Icc_upper {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hs : MeasurableSet s) (hs_sub : s ⊆ Icc (0 : ℝ) 1)
    (hc : ∀ x ∈ s, f x ≤ c) :
    ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (f x))) s ≤
      ENNReal.ofReal c * volume s := by
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs, inter_eq_self_of_subset_left hs_sub,
    ← setLIntegral_const s (ENNReal.ofReal c)]
  exact setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal (hc x hx)

end WitnessesAndHelpers

section Theorem1Measures

/-- **Theorem 1(1) general measure invariance**: Whenever $0 < \lambda, \mu$, $1 < \nu$,
$(CT) = 0$, and $(CS_1) = 0$, both $T$ and $S_1$ preserve the positive finite normalized dual
measure on $[0, 1]$ with endpoints $\eta = (3\lambda - 3)/(3 - \lambda)$ and
$\theta = (\nu - 3)/2$ (which reduces to Lebesgue measure on $[0, 1]$ at $\lambda = 1$). -/
theorem theorem_1_1_measurePreserving {l m n : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hn : 1 < n)
    (hCT : condCT l m n = 0) (hCS1 : condCS1 l m n = 0) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x ↦
      ENNReal.ofReal (normDualDensity ((3 * l - 3) / (3 - l)) ((n - 3) / 2) x)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l m n) μ μ ∧
      MeasurePreserving (mapS1 l m n) μ μ := by
  have hpoly : l ^ 2 * m + l * (m + 3) - 9 = 0 :=
    (theorem_1_1 (ne_of_gt hm) hCT hCS1).2
  have hl3 : l < 3 := by by_contra! h; nlinarith
  have h3l : 0 < 3 - l := sub_pos.mpr hl3
  set A' : ℝ := 4 * m - 3 * n - 9
  set B' : ℝ := -6 * m + 3 * n + 9
  set D' : ℝ := -m * n + 9 * m - 3 * n - 9
  have hAB' : A' + B' = -2 * m := by simp only [A', B']; ring
  have hBD' : B' + D' = -m * (n - 3) := by simp only [B', D']; ring
  have hct_mul : 2 * l * A' = -2 * m * (3 - l) := by
    simp only [A']; rw [condCT_def] at hCT; linear_combination 6 * hCT
  have hA'_neg : A' < 0 := by nlinarith [mul_pos hm h3l]
  refine theorem_1_normDual_common true false false hl hl3 hm hn hCT rfl rfl
    (A' := A') (B' := B') (D' := D')
    (by rw [flipBranchL_true, hasNaturalDualMat_flippedMatL_iff]; rw [condCS1_eq] at hCS1
        linear_combination hCS1)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; ring)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; ring)
    (Or.inr ⟨hA'_neg, by rw [hAB']; linarith⟩) ?_ ?_
  · simp only [A', B']
    rw [div_eq_div_iff (by simp only [A'] at hA'_neg; exact ne_of_lt hA'_neg) (ne_of_gt h3l)]
    rw [condCT_def] at hCT; linear_combination -6 * hCT
  · rw [hAB', hBD']; field_simp [ne_of_gt hm]

/-- **Theorem 1(1) measure-preserving witness**: At $(\lambda, \mu, \nu) = (3/4, 36/7, 9)$,
both $T$ and $S_1$ preserve the same positive finite measure on $[0, 1]$. -/
theorem theorem_1_1_measurePreserving_witness :
    let l : ℝ := 3 / 4
    let m : ℝ := 36 / 7
    let n : ℝ := 9
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity (-1 / 3) 3 x|)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l m n) μ μ ∧
      MeasurePreserving (mapS1 l m n) μ μ :=
  measurePreserving_common_dualInterval_norm true false false
    (A := 9 / 4) (B := -3 / 4) (D := 21 / 4) (A' := 3) (B' := -1) (D' := 7)
    (by rw [flipBranchL_true, hasNaturalDualMat_flippedMatL_iff]; norm_num)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; norm_num)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; norm_num)

/-- **Theorem 1(2) general measure invariance**: Whenever $\lambda \in (0, 3)$, $0 < \mu, \nu$,
$(CT) = 0$, and $(CS_2) = 0$, both $T$ and $S_2$ preserve the positive finite normalized dual
measure on $[0, 1]$ with endpoints $\eta = (3\lambda - 3)/(3 - \lambda)$ and
$\theta = (\nu - 3)/2$. -/
theorem theorem_1_2_measurePreserving {l m n : ℝ}
    (hl0 : 0 < l) (hl3 : l < 3) (hm : 0 < m) (hn : 0 < n)
    (hCT : condCT l m n = 0) (hCS2 : condCS2 l m n = 0) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x ↦
      ENNReal.ofReal (normDualDensity ((3 * l - 3) / (3 - l)) ((n - 3) / 2) x)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l m n) μ μ ∧
      MeasurePreserving (mapS2 l m n) μ μ := by
  have hpoly : m ^ 2 * n + 9 * m - 9 * n - 27 = 0 := (theorem_1_2 hCT hCS2).2
  have hfac : (m - 3) * (m * n + 3 * n + 9) = 0 := by linear_combination hpoly
  have hm3 : m = 3 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by nlinarith))
  have hln : l * n = 3 := by rw [condCS2_eq, hm3] at hCS2; linear_combination hCS2 / 3
  have hn1 : 1 < n := by nlinarith
  refine theorem_1_normDual_common false true false hl0 hl3 hm hn1 hCT rfl rfl
    (A' := 3 - l) (B' := 3 * l - 3) (D' := 3 + l * n - 6 * l)
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; ring)
    (by rw [flipBranchM_true, hasNaturalDualMat_flippedMatM_iff]; rw [condCS2_eq] at hCS2
        linear_combination -2 * hCS2)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; ring)
    (Or.inl ⟨sub_pos.mpr hl3, by linarith⟩) rfl ?_
  have hAB : (3 - l) + (3 * l - 3) = 2 * l := by ring
  have hBD : (3 * l - 3) + (3 + l * n - 6 * l) = l * (n - 3) := by ring
  rw [hAB, hBD]; field_simp [ne_of_gt hl0]

/-- **Theorem 1(2) boundary $(3, 3, 1)$**: At the boundary parameters $(\lambda, \mu, \nu) =
(3, 3, 1)$, both $(CT) = 0$ and $(CS_2) = 0$ hold and both $T$ and $S_2$ preserve the positive
invariant measure with density $1 / (x (1 - x))$ on $[0, 1]$. -/
theorem theorem_1_2_boundary_3_3_1 :
    let μ₃₃₁ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (1 / (x * (1 - x))))
    condCT (3 : ℝ) 3 1 = 0 ∧
    condCS2 (3 : ℝ) 3 1 = 0 ∧
    0 < μ₃₃₁ (Icc 0 1) ∧
    MeasurePreserving (mapT 3 3 1) μ₃₃₁ μ₃₃₁ ∧
    MeasurePreserving (mapS2 3 3 1) μ₃₃₁ μ₃₃₁ := by
  have hT := measurePreserving_threeBranchFlipMap_3_3_1 false false false rfl
  have hS2 := measurePreserving_threeBranchFlipMap_3_3_1 false true false rfl
  refine ⟨?_, ?_, hT.1, hT.2, hS2.2⟩
  · rw [condCT_def]; norm_num
  · rw [condCS2_eq]; norm_num

/-- **Theorem 1(2) measure-preserving witness**: At $(\lambda, \mu, \nu) = (2, 3, 3/2)$,
both $T$ and $S_2$ preserve the same positive finite measure on $[0, 1]$. -/
theorem theorem_1_2_measurePreserving_witness :
    let l : ℝ := 2
    let m : ℝ := 3
    let n : ℝ := 3 / 2
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity 3 (-3 / 4) x|)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l m n) μ μ ∧
      MeasurePreserving (mapS2 l m n) μ μ :=
  measurePreserving_common_dualInterval_norm false true false
    (A := 1) (B := 3) (D := -6) (A' := 1) (B' := 3) (D' := -6)
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; norm_num)
    (by rw [flipBranchM_true, hasNaturalDualMat_flippedMatM_iff]; norm_num)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; norm_num)

/-- **Theorem 1(3) general measure invariance**: Whenever $\lambda \in (0, 3)$, $0 < \mu, \nu$,
$(CT) = 0$, and $(CS_3) = 0$, both $T$ and $S_3$ preserve the positive finite normalized dual
measure on $[0, 1]$ with endpoints $\eta = (3\lambda - 3)/(3 - \lambda)$ and
$\theta = (\nu - 3)/2$. -/
theorem theorem_1_3_measurePreserving {l m n : ℝ}
    (hl0 : 0 < l) (hl3 : l < 3) (hm : 0 < m) (hn : 0 < n)
    (hCT : condCT l m n = 0) (hCS3 : condCS3 l m n = 0) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x ↦
      ENNReal.ofReal (normDualDensity ((3 * l - 3) / (3 - l)) ((n - 3) / 2) x)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l m n) μ μ ∧
      MeasurePreserving (mapS3 l m n) μ μ := by
  have hpoly : l * n ^ 2 - l * n - 3 * l - 3 = 0 := (theorem_1_3 hCT hCS3).2
  have hn1 : 1 < n := by by_contra! h; nlinarith
  refine theorem_1_normDual_common false false true hl0 hl3 hm hn1 hCT rfl rfl
    (A' := 3 - l) (B' := 3 * l - 3) (D' := l * m - 9 * l + m + 3)
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; ring)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; ring)
    (by rw [flipBranchN_true, hasNaturalDualMat_flippedMatN_iff]; rw [condCS3_eq] at hCS3
        linear_combination hCS3)
    (Or.inl ⟨sub_pos.mpr hl3, by linarith⟩) rfl ?_
  have hAB : (3 - l) + (3 * l - 3) = 2 * l := by ring
  have hBD : (3 * l - 3) + (l * m - 9 * l + m + 3) = l * (n - 3) := by
    rw [condCT_def] at hCT; linear_combination hCT
  rw [hAB, hBD]; field_simp [ne_of_gt hl0]

/-- **Theorem 1(3) measure-preserving witness**: At $(\lambda, \mu, \nu) = (27/13, 153/40, 8/3)$,
both $T$ and $S_3$ preserve the same positive finite measure on $[0, 1]$. -/
theorem theorem_1_3_measurePreserving_witness :
    let l : ℝ := 27 / 13
    let m : ℝ := 153 / 40
    let n : ℝ := 8 / 3
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity (7 / 2) (-1 / 6) x|)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l m n) μ μ ∧
      MeasurePreserving (mapS3 l m n) μ μ :=
  measurePreserving_common_dualInterval_norm false false true
    (A := 12 / 13) (B := 42 / 13) (D := -51 / 13)
    (A' := 12 / 13) (B' := 42 / 13) (D' := -51 / 13)
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; norm_num)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; norm_num)
    (by rw [flipBranchN_true, hasNaturalDualMat_flippedMatN_iff]; norm_num)

end Theorem1Measures

section Theorem2NonSharing

/-- **Theorem 2(1) measure-theoretic non-sharing witness**: At $(\lambda, \mu, \nu) = (1/2, 2, 3)$,
$(CT) = (CS_{12}) = 0$, $T$ preserves the positive finite measure $\mu_T$ with density
$h_{-3/5, 0}$, $S_{12}$ preserves the positive finite measure $\mu_S$ with density $h_{0, 1}$,
and $S_{12}$ does not preserve $\mu_T$. -/
theorem theorem_2_1_measurePreserving_witness :
    let l : ℝ := 1 / 2
    let m : ℝ := 2
    let n : ℝ := 3
    let μT := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity (-3 / 5) 0 x|)
    let μS := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity 0 1 x|)
    condCT l m n = 0 ∧
    condCS12 l m n = 0 ∧
    0 < μT (Icc 0 1) ∧ μT (Icc 0 1) < ⊤ ∧
    MeasurePreserving (mapT l m n) μT μT ∧
    0 < μS (Icc 0 1) ∧ μS (Icc 0 1) < ⊤ ∧
    MeasurePreserving (mapS12 l m n) μS μS ∧
    ¬ MeasurePreserving (mapS12 l m n) μT μT := by
  intro l m n μT μS
  have hT := measurePreserving_dualInterval_single false false false
    (l := l) (m := m) (n := n) (A := 5 / 2) (B := -3 / 2) (D := 3 / 2) (η := -3 / 5) (θ := 0)
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; norm_num)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; norm_num)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; norm_num)
  have hS := measurePreserving_dualInterval_single true true false
    (l := l) (m := m) (n := n) (A := 3) (B := 3) (D := -3) (η := 1) (θ := 0)
    (by rw [flipBranchL_true, hasNaturalDualMat_flippedMatL_iff]; norm_num)
    (by rw [flipBranchM_true, hasNaturalDualMat_flippedMatM_iff]; norm_num)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; norm_num)
  rw [same_dualIntervalMeasure_of_same_endpoints (Set.pair_comm 1 0)] at hS
  refine ⟨by rw [condCT_def]; norm_num, by rw [condCS12_eq]; norm_num,
    hT.1, hT.2.1, hT.2.2, hS.1, hS.2.1, hS.2.2, ?_⟩
  intro hmp
  set E : Set ℝ := Ioo 0 (1 / 2)
  have hE_eq : μT (mapS12 l m n ⁻¹' E) = μT E := by
    have h := congrArg (fun ν : Measure ℝ ↦ ν E) hmp.map_eq
    rwa [Measure.map_apply (measurable_threeBranchFlipMap _ _ _ _ _ _) measurableSet_Ioo] at h
  have hdens_eq : ∀ x ∈ Icc (0 : ℝ) 1, |dualIntervalDensity (-3 / 5) 0 x| = 3 / (5 - 3 * x) := by
    intro x hx
    rw [dualIntervalDensity_def]
    have hden : 0 < 5 - 3 * x := by linarith [hx.2]
    have hsimp : (0 : ℝ) / (1 + 0 * x) - (-3 / 5) / (1 + (-3 / 5) * x) = 3 / (5 - 3 * x) := by
      have hne : 1 + (-3 / 5 : ℝ) * x ≠ 0 := by linarith [hx.2]
      field_simp [hne, ne_of_gt hden]; ring
    rw [hsimp, abs_of_pos (div_pos (by norm_num) hden)]
  have h_upper : μT E ≤ ENNReal.ofReal (3 / 7) := by
    have hle := withDensity_Icc_upper
      (f := fun x ↦ |dualIntervalDensity (-3 / 5) 0 x|) (s := E) (c := 6 / 7)
      measurableSet_Ioo (fun _ h ↦ ⟨le_of_lt h.1, by linarith [h.2]⟩)
      fun x hx ↦ by
        rw [hdens_eq x ⟨le_of_lt hx.1, by linarith [hx.2]⟩]
        exact (div_le_div_iff₀ (by linarith [hx.2]) (by norm_num)).mpr (by linarith [hx.2])
    have hvol : volume E = ENNReal.ofReal (1 / 2) := by
      simp only [E, Real.volume_Ioo]; norm_num
    rw [hvol, ← ENNReal.ofReal_mul (by norm_num),
      show (6 / 7 : ℝ) * (1 / 2) = 3 / 7 by norm_num] at hle
    exact hle
  set I₁ : Set ℝ := Ioo (1 / 9) (1 / 3)
  set I₂ : Set ℝ := Ioo (7 / 15) (2 / 3)
  set I₃ : Set ℝ := Ioo (2 / 3) (5 / 6)
  have hI₁_sub : I₁ ⊆ mapS12 l m n ⁻¹' E := by
    intro x ⟨hx1, hx2⟩
    change threeBranchFlipMap true true false l m n x ∈ E
    simp only [E, mem_Ioo, threeBranchFlipMap_def, l, m, n, le_of_lt hx2, ↓reduceIte]
    have hd : 0 < 1 / 2 - (3 * (1 / 2) - 3) * x := by linarith
    have heq : 1 - 3 * x / (1 / 2 - (3 * (1 / 2) - 3) * x) = (1 - 3 * x) / (1 + 3 * x) := by
      rw [one_sub_div (ne_of_gt hd), div_eq_div_iff (ne_of_gt hd) (by linarith)]; ring
    rw [heq]
    exact ⟨div_pos (by linarith) (by linarith),
      (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)⟩
  have hI₂_sub : I₂ ⊆ mapS12 l m n ⁻¹' E := by
    intro x ⟨hx1, hx2⟩
    have hnot : ¬ x ≤ 1 / 3 := by linarith
    change threeBranchFlipMap true true false l m n x ∈ E
    simp only [E, mem_Ioo, threeBranchFlipMap_def, l, m, n, hnot, le_of_lt hx2, ↓reduceIte]
    have hd : 0 < 2 * 2 - 3 - (3 * 2 - 9) * x := by linarith
    have heq : 1 - (9 * x - 3) / (2 * 2 - 3 - (3 * 2 - 9) * x) =
        (4 - 6 * x) / (1 + 3 * x) := by
      rw [one_sub_div (ne_of_gt hd), div_eq_div_iff (ne_of_gt hd) (by linarith)]; ring
    rw [heq]
    exact ⟨div_pos (by linarith) (by linarith),
      (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)⟩
  have hI₃_sub : I₃ ⊆ mapS12 l m n ⁻¹' E := by
    intro x ⟨hx1, hx2⟩
    have hnot1 : ¬ x ≤ 1 / 3 := by linarith
    have hnot2 : ¬ x ≤ 2 / 3 := by linarith
    change threeBranchFlipMap true true false l m n x ∈ E
    simp only [E, mem_Ioo, threeBranchFlipMap_def, l, m, n,
      hnot1, hnot2, ↓reduceIte, Bool.false_eq_true]
    have heq : (3 * x - 2) / (3 - 2 - (3 - 3) * x) = 3 * x - 2 := by ring
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hlower_Ioo : ∀ (a b c r : ℝ), 0 ≤ a → b ≤ 1 → a ≤ b → 0 ≤ c →
      c * (b - a) = r → (∀ x ∈ Ioo a b, c ≤ 3 / (5 - 3 * x)) →
      ENNReal.ofReal r ≤ μT (Ioo a b) := by
    intro a b c r ha hb hab hc hr hbd
    have h := withDensity_Icc_lower
      (f := fun x ↦ |dualIntervalDensity (-3 / 5) 0 x|) (s := Ioo a b) (c := c)
      measurableSet_Ioo (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      fun x hx ↦ by rw [hdens_eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩]; exact hbd x hx
    have hvol : volume (Ioo a b) = ENNReal.ofReal (b - a) := by rw [Real.volume_Ioo]
    rw [hvol, ← ENNReal.ofReal_mul hc, hr] at h; exact h
  have h1 : ENNReal.ofReal (1 / 7) ≤ μT I₁ :=
    hlower_Ioo (1 / 9) (1 / 3) (9 / 14) (1 / 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦
      (le_div_iff₀ (by linarith [hx.2])).mpr (by linarith [hx.1])
  have h2 : ENNReal.ofReal (1 / 6) ≤ μT I₂ :=
    hlower_Ioo (7 / 15) (2 / 3) (5 / 6) (1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦
      (le_div_iff₀ (by linarith [hx.2])).mpr (by linarith [hx.1])
  have h3 : ENNReal.ofReal (1 / 6) ≤ μT I₃ :=
    hlower_Ioo (2 / 3) (5 / 6) 1 (1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦
      (le_div_iff₀ (by linarith [hx.2])).mpr (by linarith [hx.1])
  have hd12 : Disjoint I₁ I₂ := disjoint_left.mpr fun _ h1' h2' ↦ by linarith [h1'.2, h2'.1]
  have hd123 : Disjoint (I₁ ∪ I₂) I₃ :=
    disjoint_union_left.mpr ⟨disjoint_left.mpr fun _ h1' h3' ↦ by linarith [h1'.2, h3'.1],
      disjoint_left.mpr fun _ h2' h3' ↦ by linarith [h2'.2, h3'.1]⟩
  have h_lower : ENNReal.ofReal (10 / 21) ≤ μT (mapS12 l m n ⁻¹' E) := by
    calc ENNReal.ofReal (10 / 21)
        = ENNReal.ofReal (1 / 7) + ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ ≤ μT I₁ + μT I₂ + μT I₃ := add_le_add (add_le_add h1 h2) h3
      _ = μT ((I₁ ∪ I₂) ∪ I₃) := by
          rw [measure_union hd123 measurableSet_Ioo, measure_union hd12 measurableSet_Ioo]
      _ ≤ μT (mapS12 l m n ⁻¹' E) :=
        measure_mono (union_subset (union_subset hI₁_sub hI₂_sub) hI₃_sub)
  have hcmp : ENNReal.ofReal (10 / 21) ≤ ENNReal.ofReal (3 / 7) :=
    h_lower.trans (hE_eq ▸ h_upper)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcmp
  norm_num at hcmp

/-- **Theorem 2(2) measure-theoretic non-sharing witness**: At $(\lambda, \mu, \nu) = (1, 9/2, 6)$,
$(CT) = (CS_{23}) = 0$, $T$ preserves the positive finite measure $\mu_T$ with density $h_{0, 3/2}$,
$S_{23}$ preserves the positive finite measure $\mu_S$ with density $h_{0, -1/2}$, and $S_{23}$
does not preserve $\mu_T$. -/
theorem theorem_2_2_measurePreserving_witness :
    let l : ℝ := 1
    let m : ℝ := 9 / 2
    let n : ℝ := 6
    let μT := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity 0 (3 / 2) x|)
    let μS := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity 0 (-1 / 2) x|)
    condCT l m n = 0 ∧
    condCS23 l m n = 0 ∧
    0 < μT (Icc 0 1) ∧ μT (Icc 0 1) < ⊤ ∧
    MeasurePreserving (mapT l m n) μT μT ∧
    0 < μS (Icc 0 1) ∧ μS (Icc 0 1) < ⊤ ∧
    MeasurePreserving (mapS23 l m n) μS μS ∧
    ¬ MeasurePreserving (mapS23 l m n) μT μT := by
  intro l m n μT μS
  have hT := measurePreserving_dualInterval_single false false false
    (l := l) (m := m) (n := n) (A := 2) (B := 0) (D := 3) (η := 0) (θ := 3 / 2)
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; norm_num)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; norm_num)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; norm_num)
  have hS := measurePreserving_dualInterval_single false true true
    (l := l) (m := m) (n := n) (A := 2) (B := 0) (D := -1) (η := 0) (θ := -1 / 2)
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; norm_num)
    (by rw [flipBranchM_true, hasNaturalDualMat_flippedMatM_iff]; norm_num)
    (by rw [flipBranchN_true, hasNaturalDualMat_flippedMatN_iff]; norm_num)
  refine ⟨by rw [condCT_def]; norm_num, by rw [condCS23_eq]; norm_num,
    hT.1, hT.2.1, hT.2.2, hS.1, hS.2.1, hS.2.2, ?_⟩
  intro hmp
  set E : Set ℝ := Ioo (1 / 2) 1
  have hE_eq : μT (mapS23 l m n ⁻¹' E) = μT E := by
    have h := congrArg (fun ν : Measure ℝ ↦ ν E) hmp.map_eq
    rwa [Measure.map_apply (measurable_threeBranchFlipMap _ _ _ _ _ _) measurableSet_Ioo] at h
  have hdens_eq : ∀ x ∈ Icc (0 : ℝ) 1, |dualIntervalDensity 0 (3 / 2) x| = 3 / (2 + 3 * x) := by
    intro x hx
    rw [dualIntervalDensity_def]
    have hden : 0 < 2 + 3 * x := by linarith [hx.1]
    have hsimp : (3 / 2 : ℝ) / (1 + (3 / 2) * x) - 0 / (1 + 0 * x) = 3 / (2 + 3 * x) := by
      have hne : 1 + (3 / 2 : ℝ) * x ≠ 0 := by linarith [hx.1]
      field_simp [hne, ne_of_gt hden]; ring
    rw [hsimp, abs_of_pos (div_pos (by norm_num) hden)]
  have hE_split : E = Ioo (1 / 2) (3 / 4) ∪ Ico (3 / 4) 1 := by
    ext x; simp only [E, mem_union, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge x (3 / 4) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hE_disj : Disjoint (Ioo (1 / 2 : ℝ) (3 / 4)) (Ico (3 / 4) 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hu1 : μT (Ioo (1 / 2) (3 / 4)) ≤ ENNReal.ofReal (3 / 14) := by
    have h := withDensity_Icc_upper
      (f := fun x ↦ |dualIntervalDensity 0 (3 / 2) x|) (s := Ioo (1 / 2) (3 / 4)) (c := 6 / 7)
      measurableSet_Ioo (fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩)
      fun x hx ↦ by
        rw [hdens_eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
        exact (div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)).mpr (by linarith [hx.1])
    have hvol : volume (Ioo (1 / 2 : ℝ) (3 / 4)) = ENNReal.ofReal (1 / 4) := by
      rw [Real.volume_Ioo]; norm_num
    rw [hvol, ← ENNReal.ofReal_mul (by norm_num),
      show (6 / 7 : ℝ) * (1 / 4) = 3 / 14 by norm_num] at h
    exact h
  have hu2 : μT (Ico (3 / 4) 1) ≤ ENNReal.ofReal (3 / 17) := by
    have h := withDensity_Icc_upper
      (f := fun x ↦ |dualIntervalDensity 0 (3 / 2) x|) (s := Ico (3 / 4) 1) (c := 12 / 17)
      measurableSet_Ico (fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩)
      fun x hx ↦ by
        rw [hdens_eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
        exact (div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)).mpr (by linarith [hx.1])
    have hvol : volume (Ico (3 / 4 : ℝ) 1) = ENNReal.ofReal (1 / 4) := by
      rw [Real.volume_Ico]; norm_num
    rw [hvol, ← ENNReal.ofReal_mul (by norm_num),
      show (12 / 17 : ℝ) * (1 / 4) = 3 / 17 by norm_num] at h
    exact h
  have h_upper : μT E ≤ ENNReal.ofReal (93 / 238) := by
    calc μT E = μT (Ioo (1 / 2) (3 / 4)) + μT (Ico (3 / 4) 1) := by
          rw [hE_split, measure_union hE_disj measurableSet_Ico]
      _ ≤ ENNReal.ofReal (3 / 14) + ENNReal.ofReal (3 / 17) := add_le_add hu1 hu2
      _ = ENNReal.ofReal (93 / 238) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  set J₁ : Set ℝ := Ioo (1 / 6) (1 / 3)
  set J₂ : Set ℝ := Ioo (1 / 3) (8 / 15)
  set J₃ : Set ℝ := Ioo (2 / 3) (8 / 9)
  have hJ₁_sub : J₁ ⊆ mapS23 l m n ⁻¹' E := by
    intro x ⟨hx1, hx2⟩
    change threeBranchFlipMap false true true l m n x ∈ E
    simp only [E, mem_Ioo, threeBranchFlipMap_def, l, m, n,
      le_of_lt hx2, ↓reduceIte, Bool.false_eq_true]
    have heq : 3 * x / (1 - (3 * 1 - 3) * x) = 3 * x := by ring
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hJ₂_sub : J₂ ⊆ mapS23 l m n ⁻¹' E := by
    intro x ⟨hx1, hx2⟩
    have hnot : ¬ x ≤ 1 / 3 := by linarith
    have hle : x ≤ 2 / 3 := by linarith
    change threeBranchFlipMap false true true l m n x ∈ E
    simp only [E, mem_Ioo, threeBranchFlipMap_def, l, m, n, hnot, hle, ↓reduceIte]
    have hd : 0 < 2 * (9 / 2) - 3 - (3 * (9 / 2) - 9) * x := by linarith
    have heq : 1 - (9 * x - 3) / (2 * (9 / 2) - 3 - (3 * (9 / 2) - 9) * x) =
        (6 - 9 * x) / (4 - 3 * x) := by
      rw [one_sub_div (ne_of_gt hd), div_eq_div_iff (ne_of_gt hd) (by linarith)]; ring
    rw [heq]
    exact ⟨(div_lt_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hJ₃_sub : J₃ ⊆ mapS23 l m n ⁻¹' E := by
    intro x ⟨hx1, hx2⟩
    have hnot1 : ¬ x ≤ 1 / 3 := by linarith
    have hnot2 : ¬ x ≤ 2 / 3 := by linarith
    change threeBranchFlipMap false true true l m n x ∈ E
    simp only [E, mem_Ioo, threeBranchFlipMap_def, l, m, n, hnot1, hnot2, ↓reduceIte]
    have hd : 0 < 6 - 2 - (6 - 3) * x := by linarith
    have heq : 1 - (3 * x - 2) / (6 - 2 - (6 - 3) * x) = (6 - 6 * x) / (4 - 3 * x) := by
      rw [one_sub_div (ne_of_gt hd), div_eq_div_iff (ne_of_gt hd) (by linarith)]; ring
    rw [heq]
    exact ⟨(div_lt_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hlower_Ioo : ∀ (a b c r : ℝ), 0 ≤ a → b ≤ 1 → a ≤ b → 0 ≤ c →
      c * (b - a) = r → (∀ x ∈ Ioo a b, c ≤ 3 / (2 + 3 * x)) →
      ENNReal.ofReal r ≤ μT (Ioo a b) := by
    intro a b c r ha hb hab hc hr hbd
    have h := withDensity_Icc_lower
      (f := fun x ↦ |dualIntervalDensity 0 (3 / 2) x|) (s := Ioo a b) (c := c)
      measurableSet_Ioo (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      fun x hx ↦ by rw [hdens_eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩]; exact hbd x hx
    have hvol : volume (Ioo a b) = ENNReal.ofReal (b - a) := by rw [Real.volume_Ioo]
    rw [hvol, ← ENNReal.ofReal_mul hc, hr] at h; exact h
  have h1 : ENNReal.ofReal (1 / 6) ≤ μT J₁ :=
    hlower_Ioo (1 / 6) (1 / 3) 1 (1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦
      (le_div_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.2])
  have h2 : ENNReal.ofReal (1 / 6) ≤ μT J₂ :=
    hlower_Ioo (1 / 3) (8 / 15) (5 / 6) (1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦
      (le_div_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.2])
  have h3 : ENNReal.ofReal (1 / 7) ≤ μT J₃ :=
    hlower_Ioo (2 / 3) (8 / 9) (9 / 14) (1 / 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦
      (le_div_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.2])
  have hd12 : Disjoint J₁ J₂ := disjoint_left.mpr fun _ h1' h2' ↦ by linarith [h1'.2, h2'.1]
  have hd123 : Disjoint (J₁ ∪ J₂) J₃ :=
    disjoint_union_left.mpr ⟨disjoint_left.mpr fun _ h1' h3' ↦ by linarith [h1'.2, h3'.1],
      disjoint_left.mpr fun _ h2' h3' ↦ by linarith [h2'.2, h3'.1]⟩
  have h_lower : ENNReal.ofReal (10 / 21) ≤ μT (mapS23 l m n ⁻¹' E) := by
    calc ENNReal.ofReal (10 / 21)
        = ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 7) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ ≤ μT J₁ + μT J₂ + μT J₃ := add_le_add (add_le_add h1 h2) h3
      _ = μT ((J₁ ∪ J₂) ∪ J₃) := by
          rw [measure_union hd123 measurableSet_Ioo, measure_union hd12 measurableSet_Ioo]
      _ ≤ μT (mapS23 l m n ⁻¹' E) :=
        measure_mono (union_subset (union_subset hJ₁_sub hJ₂_sub) hJ₃_sub)
  have hcmp : ENNReal.ofReal (10 / 21) ≤ ENNReal.ofReal (93 / 238) :=
    h_lower.trans (hE_eq ▸ h_upper)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcmp
  norm_num at hcmp

end Theorem2NonSharing

section Theorem2And3Families

private lemma measurePreserving_reversed_family (f₂ : Bool) {l : ℝ} (hl0 : 0 < l) (hl3 : l < 3) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x ↦
      ENNReal.ofReal (normDualDensity ((3 * l - 3) / (3 - l)) ((3 - 3 * l) / (2 * l)) x)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l 3 (3 / l)) μ μ ∧
      MeasurePreserving (threeBranchFlipMap true f₂ true l 3 (3 / l)) μ μ := by
  intro μ
  have hl_ne : l ≠ 0 := ne_of_gt hl0
  have hn0 : 0 < (3 / l : ℝ) := div_pos (by norm_num) hl0
  have h3l : 0 < 3 - l := sub_pos.mpr hl3
  have hη_gt : -1 < (3 * l - 3) / (3 - l) := by rw [lt_div_iff₀ h3l]; linarith
  have hθ_gt : -1 < (3 - 3 * l) / (2 * l) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * l)]; linarith
  have hmeas := normDualMeasure_pos_and_finite hη_gt hθ_gt
  have hT_eq1 : (3 * l - 3) / (3 - l) = (3 * l - 3) / (3 - l) := rfl
  have hT_eq2 : ((3 * l - 3) + (6 - 6 * l)) / ((3 - l) + (3 * l - 3)) = (3 - 3 * l) / (2 * l) := by
    rw [div_eq_div_iff (by linarith) (by positivity)]; ring
  have hS_eq1 : (3 - 3 * l) / (2 * l) = (3 - 3 * l) / (2 * l) := rfl
  have hS_eq2 : ((3 - 3 * l) + (6 * l - 6)) / ((2 * l) + (3 - 3 * l)) = (3 * l - 3) / (3 - l) := by
    have h1 : (2 * l) + (3 - 3 * l) = 3 - l := by ring
    have h2' : (3 - 3 * l) + (6 * l - 6) = 3 * l - 3 := by ring
    rw [h1, h2']
  have hinv := inv_mul_cancel₀ hl_ne
  have hn_eq : (3 / l : ℝ) = 3 * l⁻¹ := div_eq_mul_inv 3 l
  have hT := measurePreserving_threeBranchFlipMap_of_normDual false false false
    (l := l) (m := 3) (n := 3 / l) (A := 3 - l) (B := 3 * l - 3) (D := 6 - 6 * l)
    hl0 (by norm_num) hn0
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; ring)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; ring)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff, hn_eq]
        linear_combination 6 * hinv)
    (Or.inl ⟨h3l, by linarith⟩) (hT_eq1 ▸ hη_gt) (hT_eq2 ▸ hθ_gt)
  have hM : HasNaturalDualMat (flipBranchM f₂ 3) (2 * l) (3 - 3 * l) (6 * l - 6) := by
    cases f₂
    · rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; ring
    · rw [flipBranchM_true, hasNaturalDualMat_flippedMatM_iff]; ring
  have hS := measurePreserving_threeBranchFlipMap_of_normDual true f₂ true
    (l := l) (m := 3) (n := 3 / l) (A := 2 * l) (B := 3 - 3 * l) (D := 6 * l - 6)
    hl0 (by norm_num) hn0
    (by rw [flipBranchL_true, hasNaturalDualMat_flippedMatL_iff]; ring)
    hM
    (by rw [flipBranchN_true, hasNaturalDualMat_flippedMatN_iff, hn_eq]
        linear_combination -6 * hinv)
    (Or.inl ⟨by linarith, by linarith⟩) (hS_eq1 ▸ hθ_gt) (hS_eq2 ▸ hη_gt)
  rw [hT_eq1, hT_eq2] at hT
  have hcomm : (fun x ↦ ENNReal.ofReal (normDualDensity ((3 - 3 * l) / (2 * l))
      (((3 - 3 * l) + (6 * l - 6)) / (2 * l + (3 - 3 * l))) x)) =
      (fun x ↦ ENNReal.ofReal
        (normDualDensity ((3 * l - 3) / (3 - l)) ((3 - 3 * l) / (2 * l)) x)) := by
    ext x; rw [hS_eq1, hS_eq2, normDualDensity_comm]
  rw [hcomm] at hS
  exact ⟨hmeas.1, hmeas.2, hT, hS⟩

/-- **Theorem 3 measure-preserving family**: For every $\lambda \in (0, 3)$, setting $\mu = 3$ and
$\nu = 3 / \lambda$, both $T(\lambda, 3, 3/\lambda)$ and $S_{123}(\lambda, 3, 3/\lambda)$
preserve the exact same positive finite normalized dual measure on $[0, 1]$ with endpoints
$\eta = (3\lambda - 3)/(3 - \lambda)$ and $\theta = (3 - 3\lambda)/(2\lambda)$ (which reduces to
Lebesgue measure on $[0, 1]$ at $\lambda = 1$). -/
theorem theorem_3_measurePreserving_family {l : ℝ} (hl0 : 0 < l) (hl3 : l < 3) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x ↦
      ENNReal.ofReal (normDualDensity ((3 * l - 3) / (3 - l)) ((3 - 3 * l) / (2 * l)) x)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l 3 (3 / l)) μ μ ∧
      MeasurePreserving (mapS123 l 3 (3 / l)) μ μ :=
  measurePreserving_reversed_family true hl0 hl3

/-- **Theorem 3 boundary $(3, 3, 1)$**: At $(\lambda, \mu, \nu) = (3, 3, 1)$, both $(CT) = 0$ and
$(CS_{123}) = 0$ hold and both $T$ and $S_{123}$ preserve the positive invariant measure with
density $1 / (x (1 - x))$ on $[0, 1]$. -/
theorem theorem_3_boundary_3_3_1 :
    let μ₃₃₁ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (1 / (x * (1 - x))))
    condCT (3 : ℝ) 3 1 = 0 ∧
    condCS123 (3 : ℝ) 3 1 = 0 ∧
    0 < μ₃₃₁ (Icc 0 1) ∧
    MeasurePreserving (mapT 3 3 1) μ₃₃₁ μ₃₃₁ ∧
    MeasurePreserving (mapS123 3 3 1) μ₃₃₁ μ₃₃₁ := by
  have hT := measurePreserving_threeBranchFlipMap_3_3_1 false false false rfl
  have hS := measurePreserving_threeBranchFlipMap_3_3_1 true true true rfl
  refine ⟨?_, ?_, hT.1, hT.2, hS.2⟩
  · rw [condCT_def]; norm_num
  · rw [condCS123_eq]; norm_num

/-- **Theorem 2(3) measure-preserving family**: For every $\lambda \in (0, 3)$, setting $\mu = 3$
and $\nu = 3 / \lambda$, both $T(\lambda, 3, 3/\lambda)$ and $S_{13}(\lambda, 3, 3/\lambda)$
preserve the exact same positive finite normalized dual measure on $[0, 1]$ (which reduces to
Lebesgue measure on $[0, 1]$ at $\lambda = 1$). -/
theorem theorem_2_3_measurePreserving_family {l : ℝ} (hl0 : 0 < l) (hl3 : l < 3) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x ↦
      ENNReal.ofReal (normDualDensity ((3 * l - 3) / (3 - l)) ((3 - 3 * l) / (2 * l)) x)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT l 3 (3 / l)) μ μ ∧
      MeasurePreserving (mapS13 l 3 (3 / l)) μ μ :=
  measurePreserving_reversed_family false hl0 hl3

/-- **Theorem 2(3) boundary $(3, 3, 1)$**: At $(\lambda, \mu, \nu) = (3, 3, 1)$, both $(CT) = 0$
and $(CS_{13}) = 0$ hold and both $T$ and $S_{13}$ preserve the positive invariant measure with
density $1 / (x (1 - x))$ on $[0, 1]$. -/
theorem theorem_2_3_boundary_3_3_1 :
    let μ₃₃₁ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (1 / (x * (1 - x))))
    condCT (3 : ℝ) 3 1 = 0 ∧
    condCS13 (3 : ℝ) 3 1 = 0 ∧
    0 < μ₃₃₁ (Icc 0 1) ∧
    MeasurePreserving (mapT 3 3 1) μ₃₃₁ μ₃₃₁ ∧
    MeasurePreserving (mapS13 3 3 1) μ₃₃₁ μ₃₃₁ := by
  have hT := measurePreserving_threeBranchFlipMap_3_3_1 false false false rfl
  have hS := measurePreserving_threeBranchFlipMap_3_3_1 true false true rfl
  refine ⟨?_, ?_, hT.1, hT.2, hS.2⟩
  · rw [condCT_def]; norm_num
  · rw [condCS13_def]; norm_num

/-- **Counterexample for Theorem 2(3)** (`InvariantMeasures.tex`, line 113): Theorem 2(3) asserts
that $T$ and $S_{13}$ have the same invariant measure only in the linear case
$(\lambda, \mu, \nu) = (1, 3, 3)$, whereas the reversed-orientation branch $\mu = 3$,
$\lambda \nu = 3$ yields a one-parameter family of non-linear counterexamples. At the paper's own
witness $(\lambda, \mu, \nu) = (2, 3, 3/2)$, all parameters are positive, $(CT) = (CS_{13}) = 0$,
$(\lambda, \mu, \nu) \neq (1, 3, 3)$, and both $T$ and $S_{13}$ preserve the positive finite
measure $\mu = \lvert \frac{3}{1 + 3x} + \frac{3/4}{1 - \frac{3}{4} x} \rvert \, dx$ on $[0, 1]$. -/
theorem thm2_3_nonlinear_common_measure :
    0 < (2 : ℝ) ∧ 0 < (3 : ℝ) ∧ 0 < (3 / 2 : ℝ) ∧
    condCT (2 : ℝ) 3 (3 / 2) = 0 ∧
    condCS13 (2 : ℝ) 3 (3 / 2) = 0 ∧
    ¬ ((2 : ℝ) = 1 ∧ (3 : ℝ) = 3 ∧ (3 / 2 : ℝ) = 3) ∧
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity (-3 / 4) 3 x|)
    0 < μ (Icc 0 1) ∧ μ (Icc 0 1) < ⊤ ∧
      MeasurePreserving (mapT 2 3 (3 / 2)) μ μ ∧
      MeasurePreserving (mapS13 2 3 (3 / 2)) μ μ := by
  have hT := measurePreserving_dualInterval_single false false false
    (l := 2) (m := 3) (n := 3 / 2) (A := 1) (B := 3) (D := -6) (η := 3) (θ := -3 / 4)
    (by rw [flipBranchL_false, hasNaturalDualMat_branchMatL_iff]; norm_num)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; norm_num)
    (by rw [flipBranchN_false, hasNaturalDualMat_branchMatN_iff]; norm_num)
  have hS := measurePreserving_dualInterval_single true false true
    (l := 2) (m := 3) (n := 3 / 2) (A := 4) (B := -3) (D := 6) (η := -3 / 4) (θ := 3)
    (by rw [flipBranchL_true, hasNaturalDualMat_flippedMatL_iff]; norm_num)
    (by rw [flipBranchM_false, hasNaturalDualMat_branchMatM_iff]; norm_num)
    (by rw [flipBranchN_true, hasNaturalDualMat_flippedMatN_iff]; norm_num)
  rw [same_dualIntervalMeasure_of_same_endpoints (Set.pair_comm 3 (-3 / 4))] at hT
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, hS.1, hS.2.1, hT.2.2, hS.2.2⟩
  · rw [condCT_def]; norm_num
  · rw [condCS13_def]; norm_num
  · intro ⟨h1, _⟩; norm_num at h1

end Theorem2And3Families

section RemarkAfterTheorem3

/-- **Remark after Theorem 3 measure invariance**: At $\lambda = (-283 + \sqrt{2074585})/896$,
$\mu = 63/16$, $\nu = (7\lambda + 7)/4$, $T$ preserves the positive finite exceptional dual
measure $\mu_T$ with density $\lvert h_{1/2, \xi} \rvert$ ($\xi = (3\lambda - 3)/(3 - \lambda)$),
and $S_{123}$ preserves the positive finite normalized dual measure $\mu_S$ induced by its natural
dual $(A', B', D')$. -/
theorem remark_thm3_exceptional_dual_measurePreserving :
    let l : ℝ := (-283 + Real.sqrt 2074585) / 896
    let m : ℝ := 63 / 16
    let n : ℝ := (7 * l + 7) / 4
    let ξ : ℝ := (3 * l - 3) / (3 - l)
    let μT := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal |dualIntervalDensity (1 / 2) ξ x|)
    let A' : ℝ := l + l * m
    let B' : ℝ := -3 * l + 2 * m - l * m
    let D' : ℝ := 9 * l - 5 * m + l * m + 3
    let μS := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (normDualDensity (B' / A') ((B' + D') / (A' + B')) x))
    0 < μT (Icc 0 1) ∧ μT (Icc 0 1) < ⊤ ∧
    MeasurePreserving (mapT l m n) μT μT ∧
    0 < μS (Icc 0 1) ∧ μS (Icc 0 1) < ⊤ ∧
    MeasurePreserving (mapS123 l m n) μS μS := by
  intro l m n ξ μT A' B' D' μS
  have hrem := remark_thm3_exceptional_dual
  dsimp only at hrem
  rcases hrem with ⟨hl_pos, _, hCS, _, _, hξ_gt, hkuz⟩
  have hl_gt : 9 / 7 < l := by
    have hlt : (1435 : ℝ) < Real.sqrt 2074585 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1435)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [l]; linarith
  have hl_lt2 : l < 2 := by
    have hgt : Real.sqrt 2074585 < 2075 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2075)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [l]; linarith
  have hm_pos : 0 < m := by simp only [m]; norm_num
  have hn_pos : 0 < n := by simp only [n]; linarith
  have hmeasT := dualIntervalMeasure_pos_and_finite (η := 1 / 2) (θ := ξ)
    (ne_of_lt hξ_gt) (by norm_num) (by linarith)
  have hbL := flipBranchL_branch (f₁ := false) (f₂ := false) (f₃ := false)
    (m := m) (n := n) hl_pos
  have hbM := flipBranchM_branch (f₁ := false) (f₂ := false) (f₃ := false)
    (l := l) (n := n) hm_pos
  have hbN := flipBranchN_branch (f₁ := false) (f₂ := false) (f₃ := false)
    (l := l) (m := m) hn_pos
  have hkuzT : ∀ x ∈ Ioo (0 : ℝ) 1,
      |dualIntervalDensity (1 / 2) ξ (mobiusEval (flipBranchL false l) x)| *
          mobiusJacobian (flipBranchL false l) x +
        |dualIntervalDensity (1 / 2) ξ (mobiusEval (flipBranchM false m) x)| *
          mobiusJacobian (flipBranchM false m) x +
        |dualIntervalDensity (1 / 2) ξ (mobiusEval (flipBranchN false n) x)| *
          mobiusJacobian (flipBranchN false n) x =
        |dualIntervalDensity (1 / 2) ξ x| := by
    intro x hx
    have h := hkuz x (Ioo_subset_Icc_self hx)
    simp only [flipBranchL_false, flipBranchM_false, flipBranchN_false]
    linarith
  have hmpT := measurePreserving_of_kuzmin_threeBranch (mapT l m n)
    (flipBranchL false l) (flipBranchM false m) (flipBranchN false n)
    (fun x ↦ |dualIntervalDensity (1 / 2) ξ x|)
    (by norm_num) (by norm_num) (by norm_num)
    (measurable_threeBranchFlipMap false false false l m n)
    (continuous_abs.measurable.comp
      ((measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))).sub
        (measurable_const.div (measurable_const.add (measurable_const.mul measurable_id)))))
    (fun _ _ ↦ abs_nonneg _)
    hbL.1 hbM.1 hbN.1 hbL.2.1 hbM.2.1 hbN.2.1 hbL.2.2 hbM.2.2 hbN.2.2 hkuzT
  have hA'_pos : 0 < A' := by simp only [A', m]; linarith
  have hAB'_pos : 0 < A' + B' := by simp only [A', B', m]; linarith
  have hABD'_pos : 0 < (A' + B') + (B' + D') := by simp only [A', B', D', m]; linarith
  have hηS_gt : -1 < B' / A' := by rw [lt_div_iff₀ hA'_pos]; linarith
  have hθS_gt : -1 < (B' + D') / (A' + B') := by rw [lt_div_iff₀ hAB'_pos]; linarith
  have hmeasS := normDualMeasure_pos_and_finite hηS_gt hθS_gt
  have hmpS := measurePreserving_threeBranchFlipMap_of_normDual true true true
    (l := l) (m := m) (n := n) (A := A') (B := B') (D := D')
    hl_pos hm_pos hn_pos
    (by rw [flipBranchL_true, hasNaturalDualMat_flippedMatL_iff]; simp only [A', B', D']; ring)
    (by rw [flipBranchM_true, hasNaturalDualMat_flippedMatM_iff]; simp only [A', B', D']; ring)
    (by rw [flipBranchN_true, hasNaturalDualMat_flippedMatN_iff]; simp only [A', B', D']
        rw [condCS123_eq] at hCS; linear_combination hCS)
    (Or.inl ⟨hA'_pos, hAB'_pos⟩) hηS_gt hθS_gt
  exact ⟨hmeasT.1, hmeasT.2, hmpT, hmeasS.1, hmeasS.2, hmpS⟩

end RemarkAfterTheorem3

end Papers.arxiv_2602_19744
