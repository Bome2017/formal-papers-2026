module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Zassenhaus.FormalODE
public import Papers.arxiv_2607_07692.BCHTwoOperators
public import Papers.arxiv_2607_07692.LieExpressions

import all Papers.arxiv_2607_07692.BCHTwoOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Formal Word-Series BCH Identity `Φ(X₀, X₁) = log(exp(X₀) * exp(X₁))`

This module constructs the formal `WordSeries (Fin 2) ℚ` Baker--Campbell--Hausdorff series
`bchSeriesWS := ∑_{n ≥ 1} Φ_n(X₀, X₁)` from the recursive BCH polynomials `bchPhiExpr` and proves
`bchSeriesWS = logOneAdd (exp(X₀) * exp(X₁) - 1)` via formal time-series ODE uniqueness
(`FormalTimeSeries.tsOde_unique`), supporting the proof of Dynkin's explicit BCH formula in
`Papers.arxiv_2607_07692.BCHDynkin`.

## Main declarations

* `Papers.arxiv_2607_07692.wsX0`, `Papers.arxiv_2607_07692.wsX1`,
  `Papers.arxiv_2607_07692.evalBinaryLieWS`: formal two-generator word-series evaluation.
* `Papers.arxiv_2607_07692.bchPhiWS`, `Papers.arxiv_2607_07692.bchSeriesWS`: homogeneous
  degree-`n` BCH word series and filtered sum `Φ(X₀, X₁)`.
* `Papers.arxiv_2607_07692.bchSeriesWS_eq_logOneAdd`: formal BCH identity
  `bchSeriesWS = logOneAdd (exp(X₀) * exp(X₁) - 1)` (`BBCHZ.tex:84-90`).

## Source correspondence

* `BBCHZ.tex:84-90` and `BBCHZ.tex:293-325` (formal
  differential-equation identification of the BCH series).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07692

open TauCeti TauCeti.WordSeries FormalTimeSeries
open scoped Nat

section WordSeriesBCH

/-- First formal generator `X₀` in `WordSeries (Fin 2) ℚ`. -/
noncomputable def wsX0 : WordSeries (Fin 2) ℚ := WordSeries.X 0

/-- Second formal generator `X₁` in `WordSeries (Fin 2) ℚ`. -/
noncomputable def wsX1 : WordSeries (Fin 2) ℚ := WordSeries.X 1

theorem wsX0_def : wsX0 = WordSeries.X 0 := by rw [wsX0]
theorem wsX1_def : wsX1 = WordSeries.X 1 := by rw [wsX1]

theorem constantCoeff_wsX0 : constantCoeff wsX0 = 0 := constantCoeff_X 0
theorem constantCoeff_wsX1 : constantCoeff wsX1 = 0 := constantCoeff_X 1

/-- Evaluates a formal Lie bracket tree into `WordSeries (Fin 2) ℚ`. -/
noncomputable def evalBinaryLieWS : BinaryLieExpr → WordSeries (Fin 2) ℚ
  | .genA => wsX0
  | .genB => wsX1
  | .bracket e₁ e₂ =>
    evalBinaryLieWS e₁ * evalBinaryLieWS e₂ - evalBinaryLieWS e₂ * evalBinaryLieWS e₁

@[simp]
theorem evalBinaryLieWS_genA : evalBinaryLieWS .genA = wsX0 := by rw [evalBinaryLieWS]

@[simp]
theorem evalBinaryLieWS_genB : evalBinaryLieWS .genB = wsX1 := by rw [evalBinaryLieWS]

@[simp]
theorem evalBinaryLieWS_bracket (e₁ e₂ : BinaryLieExpr) :
    evalBinaryLieWS (.bracket e₁ e₂) =
      evalBinaryLieWS e₁ * evalBinaryLieWS e₂ - evalBinaryLieWS e₂ * evalBinaryLieWS e₁ := by
  rw [evalBinaryLieWS]

theorem evalBinaryLieWS_deg_pos (e : BinaryLieExpr) : 1 ≤ e.deg := by
  induction e with
  | genA => simp [BinaryLieExpr.deg_genA]
  | genB => simp [BinaryLieExpr.deg_genB]
  | bracket e₁ e₂ ih₁ ih₂ => simp only [BinaryLieExpr.deg_bracket]; omega

theorem evalBinaryLieWS_isHomogeneous (e : BinaryLieExpr) :
    (evalBinaryLieWS e).IsHomogeneous e.deg := by
  induction e with
  | genA =>
    rw [evalBinaryLieWS_genA, BinaryLieExpr.deg_genA, wsX0_def]
    exact isHomogeneous_X (ι := Fin 2) (R := ℚ) 0
  | genB =>
    rw [evalBinaryLieWS_genB, BinaryLieExpr.deg_genB, wsX1_def]
    exact isHomogeneous_X (ι := Fin 2) (R := ℚ) 1
  | bracket e₁ e₂ ih₁ ih₂ =>
    rw [evalBinaryLieWS_bracket, BinaryLieExpr.deg_bracket]
    exact (ih₁.mul ih₂).sub (by rw [add_comm e₁.deg e₂.deg]; exact ih₂.mul ih₁)

/-- Degree-`n` homogeneous BCH word series `Φ_n(X₀, X₁)` in `WordSeries (Fin 2) ℚ`. -/
noncomputable def bchPhiWS (n : ℕ) : WordSeries (Fin 2) ℚ :=
  ((bchPhiExpr n).map fun p => p.1 • evalBinaryLieWS p.2).sum

theorem bchPhiWS_def (n : ℕ) :
    bchPhiWS n = ((bchPhiExpr n).map fun p => p.1 • evalBinaryLieWS p.2).sum := by
  rw [bchPhiWS]

@[simp]
theorem bchPhiWS_zero : bchPhiWS 0 = 0 := by simp [bchPhiWS]

private theorem isHomogeneous_list_sum {ι R : Type*} [CommRing R] {d : ℕ}
    (L : List (WordSeries ι R)) (hL : ∀ S ∈ L, S.IsHomogeneous d) :
    L.sum.IsHomogeneous d := by
  induction L with
  | nil => exact isHomogeneous_zero d
  | cons hd tl ih =>
    rw [List.sum_cons]
    exact (hL hd List.mem_cons_self).add
      (ih fun S hS => hL S (List.mem_cons_of_mem hd hS))

theorem bchPhiWS_isHomogeneous (n : ℕ) : (bchPhiWS n).IsHomogeneous n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [bchPhiWS_zero]; exact isHomogeneous_zero 0
  · rw [bchPhiWS]
    refine isHomogeneous_list_sum _ fun S hS => ?_
    rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
    exact bchPhiExpr_deg hn p hp ▸ (evalBinaryLieWS_isHomogeneous p.2).smul p.1

private theorem bchPhiWS_mem_filtration (n : ℕ) : bchPhiWS n ∈ filtration n :=
  (bchPhiWS_isHomogeneous n).mem_filtration

private theorem wordSeries_map_ratCast_smul (q : ℚ) (S : WordSeries (Fin 2) ℚ) :
    WordSeries.map (Rat.castHom ℝ) (q • S) =
      (q : ℝ) • WordSeries.map (Rat.castHom ℝ) S := by
  ext w
  simp only [Algebra.smul_def, map_mul, algebraMap_eq_C, map_C]
  rfl

private theorem wordSeries_map_ratCast_bchPhiWS (n : ℕ) :
    WordSeries.map (Rat.castHom ℝ) (bchPhiWS n) =
      bchPhi n (WordSeries.X (R := ℝ) 0) (WordSeries.X (R := ℝ) 1) := by
  have hev : ∀ e : BinaryLieExpr, WordSeries.map (Rat.castHom ℝ) (evalBinaryLieWS e) =
      e.eval (WordSeries.X (R := ℝ) 0) (WordSeries.X (R := ℝ) 1) := fun e => by
    induction e with
    | genA => simp [evalBinaryLieWS_genA, wsX0_def]
    | genB => simp [evalBinaryLieWS_genB, wsX1_def]
    | bracket e₁ e₂ ih₁ ih₂ =>
      simp only [evalBinaryLieWS_bracket, map_sub, map_mul, ih₁, ih₂, BinaryLieExpr.eval_bracket]
  rw [bchPhiWS_def, bchPhi_def, evalBinaryLieList_def]
  induction bchPhiExpr n with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, map_add, wordSeries_map_ratCast_smul, hev, ih]

private theorem wordSeries_map_ratCast_bchNestedAd (Φ : ℕ → WordSeries (Fin 2) ℚ) :
    ∀ is : List ℕ,
      WordSeries.map (Rat.castHom ℝ) (bchNestedAd Φ is) =
        bchNestedAd (fun j => WordSeries.map (Rat.castHom ℝ) (Φ j)) is
  | [] => by rw [bchNestedAd_nil, bchNestedAd_nil, map_zero]
  | [_] => by rw [bchNestedAd_singleton, bchNestedAd_singleton]
  | i :: j :: rest => by
    rw [bchNestedAd_cons, bchNestedAd_cons, map_sub, map_mul, map_mul,
      wordSeries_map_ratCast_bchNestedAd Φ (j :: rest)]

private theorem bchPhiWS_recurrence {n : ℕ} (hn : 2 ≤ n) :
    ((1 : ℚ) / ((n - 1)! : ℚ)) • adPow wsX0 (n - 1) wsX1 =
      (n : ℚ) • bchPhiWS n +
        ∑ ℓ ∈ Finset.Icc 2 (n - 1), (1 / (ℓ ! : ℚ)) •
          ((bchTuples (n - 1) ℓ n).map fun is =>
            (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum := by
  have hadPow : ∀ k : ℕ, WordSeries.map (Rat.castHom ℝ) (adPow wsX0 k wsX1) =
      adPow (WordSeries.X (R := ℝ) 0) k (WordSeries.X (R := ℝ) 1) := fun k => by
    induction k with
    | zero => simp [wsX1_def]
    | succ k ih =>
      simp only [adPow_succ, map_sub, map_mul, ih]
      rw [show WordSeries.map (Rat.castHom ℝ) wsX0 = WordSeries.X (R := ℝ) 0 from
        map_X (Rat.castHom ℝ) (0 : Fin 2)]
  ext w
  apply Rat.cast_injective (α := ℝ)
  have had := congrArg (coeff w)
    (adPow_eq_bchPhi_add_bchNonlinearF hn (WordSeries.X (R := ℝ) 0) (WordSeries.X (R := ℝ) 1))
  rw [bchNonlinearF_def] at had
  have hL : coeff w (WordSeries.map (Rat.castHom ℝ)
      (((1 : ℚ) / ((n - 1)! : ℚ)) • adPow wsX0 (n - 1) wsX1)) =
      coeff w (((1 : ℝ) / ((n - 1)! : ℝ)) •
        adPow (WordSeries.X (R := ℝ) 0) (n - 1) (WordSeries.X (R := ℝ) 1)) := by
    rw [wordSeries_map_ratCast_smul, hadPow]; simp
  have hR : coeff w (WordSeries.map (Rat.castHom ℝ) ((n : ℚ) • bchPhiWS n +
      ∑ ℓ ∈ Finset.Icc 2 (n - 1), (1 / (ℓ ! : ℚ)) •
        ((bchTuples (n - 1) ℓ n).map fun is =>
          (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum)) =
      coeff w ((n : ℝ) • bchPhi n (WordSeries.X (R := ℝ) 0) (WordSeries.X (R := ℝ) 1) +
        ∑ ℓ ∈ Finset.Icc 2 (n - 1), (1 / (ℓ ! : ℝ)) •
          ((bchTuples (n - 1) ℓ n).map fun is => (is.getLastD 0 : ℝ) •
            bchNestedAd (fun j => bchPhi j (WordSeries.X (R := ℝ) 0)
              (WordSeries.X (R := ℝ) 1)) is).sum) := by
    simp only [map_add, map_sum, wordSeries_map_ratCast_smul, wordSeries_map_ratCast_bchPhiWS,
      Rat.cast_natCast, Rat.cast_div, Rat.cast_one]
    congr 2
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    congr 1
    induction bchTuples (n - 1) ℓ n with
    | nil => simp
    | cons is rest ih =>
      simp only [List.map_cons, List.sum_cons, map_add, wordSeries_map_ratCast_smul,
        wordSeries_map_ratCast_bchNestedAd, wordSeries_map_ratCast_bchPhiWS, Rat.cast_natCast, ih]
  have hcast : ∀ f : WordSeries (Fin 2) ℚ,
      ((coeff w f : ℚ) : ℝ) = coeff w (WordSeries.map (Rat.castHom ℝ) f) := fun f => by
    rw [coeff_map]; rfl
  rw [hcast, hcast]
  exact hL.trans (had.trans hR.symm)

private theorem sum_bchTuples_eq_sum_bchAllTuples_rat
    (Φ : ℕ → WordSeries (Fin 2) ℚ) (m ℓ S : ℕ) :
    ((bchTuples m ℓ S).map fun is => (is.getLastD 0 : ℚ) • bchNestedAd Φ is).sum =
      ((bchAllTuples m ℓ S).map fun is => (is.getLastD 0 : ℚ) • bchNestedAd Φ is).sum := by
  ext w
  apply Rat.cast_injective (α := ℝ)
  have hR := congrArg (coeff w)
    (sum_bchTuples_eq_sum_bchAllTuples
      (fun j => WordSeries.map (Rat.castHom ℝ) (Φ j)) m ℓ S)
  have hL : ∀ L : List (List ℕ),
      ((L.map fun is => (is.getLastD 0 : ℚ) • bchNestedAd Φ is).sum).coeff w =
        (((L.map fun is => (is.getLastD 0 : ℝ) •
          bchNestedAd (fun j => WordSeries.map (Rat.castHom ℝ) (Φ j)) is).sum).coeff w : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons is rest ih =>
      simp only [List.map_cons, List.sum_cons, coeff_add, Rat.cast_add, ih]
      congr 1
      rw [coeff_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, coeff_smul, smul_eq_mul,
        ← wordSeries_map_ratCast_bchNestedAd Φ is, coeff_map]
      rfl
  rw [hL, hL]
  exact hR

private noncomputable def tsPow (Z : ℕ → WordSeries (Fin 2) ℚ) :
    ℕ → ℕ → WordSeries (Fin 2) ℚ
  | 0 => tsConst 1
  | m + 1 => tsMul (tsPow Z m) Z

private theorem tsPow_succ_left (Z : ℕ → WordSeries (Fin 2) ℚ) :
    ∀ m : ℕ, tsPow Z (m + 1) = tsMul Z (tsPow Z m)
  | 0 => by simp [tsPow]
  | m + 1 => by
    calc tsPow Z (m + 2)
        = tsMul (tsPow Z (m + 1)) Z := rfl
      _ = tsMul (tsMul Z (tsPow Z m)) Z := by rw [tsPow_succ_left Z m]
      _ = tsMul Z (tsMul (tsPow Z m) Z) := tsMul_assoc _ _ _
      _ = tsMul Z (tsPow Z (m + 1)) := rfl

private noncomputable def tsAdPow (Z : ℕ → WordSeries (Fin 2) ℚ) :
    ℕ → (ℕ → WordSeries (Fin 2) ℚ) → ℕ → WordSeries (Fin 2) ℚ
  | 0, W => W
  | j + 1, W => tsMul Z (tsAdPow Z j W) - tsMul (tsAdPow Z j W) Z

private theorem tsMul_finset_sum {ι' : Type*} (s : Finset ι')
    (f : ι' → ℕ → WordSeries (Fin 2) ℚ) (G : ℕ → WordSeries (Fin 2) ℚ) :
    tsMul (∑ i ∈ s, f i) G = ∑ i ∈ s, tsMul (f i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => funext k; simp [tsMul_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_tsMul, ih]

private theorem finset_sum_tsMul {ι' : Type*} (s : Finset ι')
    (F : ℕ → WordSeries (Fin 2) ℚ) (g : ι' → ℕ → WordSeries (Fin 2) ℚ) :
    tsMul F (∑ i ∈ s, g i) = ∑ i ∈ s, tsMul F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext k; simp [tsMul_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tsMul_add, ih]

private theorem tsDeriv_tsPow (Z : ℕ → WordSeries (Fin 2) ℚ) :
    ∀ m : ℕ, tsDeriv (tsPow Z m) =
      ∑ i ∈ Finset.range m, tsMul (tsPow Z i) (tsMul (tsDeriv Z) (tsPow Z (m - 1 - i)))
  | 0 => by simp [tsPow]
  | m + 1 => by
    rw [tsPow, tsDeriv_tsMul, tsDeriv_tsPow Z m, tsMul_finset_sum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [tsMul_assoc, tsMul_assoc, show m - i = (m - 1 - i) + 1 by omega, tsPow]
    · simp [tsPow]

private theorem hockey_stick_rat (j m : ℕ) :
    (∑ i ∈ Finset.Ico j m, (i.choose j : ℚ)) = (m.choose (j + 1) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases le_or_gt j m with hjm | hmj
    · have hico : Finset.Ico j (m + 1) = insert m (Finset.Ico j m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), ih, Nat.choose_succ_succ m j, Nat.cast_add, add_comm]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem tsPow_tsMul (Z W : ℕ → WordSeries (Fin 2) ℚ) :
    ∀ i : ℕ, tsMul (tsPow Z i) W =
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℚ) • tsMul (tsAdPow Z j W) (tsPow Z (i - j))
  | 0 => by simp [tsPow, tsAdPow]
  | i + 1 => by
    rw [tsPow_succ_left, tsMul_assoc, tsPow_tsMul Z W i, finset_sum_tsMul]
    have hsmul : ∀ (q : ℚ) (F G : ℕ → WordSeries (Fin 2) ℚ),
        tsMul F (q • G) = q • tsMul F G := fun q F G => by
      funext k; simp only [tsMul_def, Pi.smul_apply, Algebra.mul_smul_comm, Finset.smul_sum]
    have hterm : ∀ j ∈ Finset.range (i + 1),
        tsMul Z ((i.choose j : ℚ) • tsMul (tsAdPow Z j W) (tsPow Z (i - j))) =
          (i.choose j : ℚ) • tsMul (tsAdPow Z (j + 1) W) (tsPow Z (i + 1 - (j + 1))) +
          (i.choose j : ℚ) • tsMul (tsAdPow Z j W) (tsPow Z (i + 1 - j)) := fun j hj => by
      rw [Finset.mem_range] at hj
      rw [hsmul, ← smul_add]
      congr 1
      have had : tsMul Z (tsAdPow Z j W) = tsAdPow Z (j + 1) W + tsMul (tsAdPow Z j W) Z := by
        rw [tsAdPow, sub_add_cancel]
      rw [← tsMul_assoc, had, add_tsMul, tsMul_assoc, ← tsPow_succ_left,
        show i - j = i + 1 - (j + 1) by omega,
        show i + 1 - j = (i + 1 - (j + 1)) + 1 by omega, tsPow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let T : ℕ → ℕ → WordSeries (Fin 2) ℚ := fun j => tsMul (tsAdPow Z j W) (tsPow Z (i + 1 - j))
    change (∑ j ∈ Finset.range (i + 1), (i.choose j : ℚ) • T (j + 1)) +
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℚ) • T j =
      ∑ j ∈ Finset.range (i + 2), ((i + 1).choose j : ℚ) • T j
    rw [Finset.sum_range_succ (fun j => (i.choose j : ℚ) • T (j + 1)) i,
      Finset.sum_range_succ' (fun j => (i.choose j : ℚ) • T j) i,
      Finset.sum_range_succ (fun j => ((i + 1).choose j : ℚ) • T j) (i + 1),
      Finset.sum_range_succ' (fun j => ((i + 1).choose j : ℚ) • T j) i]
    have hmid : (∑ j ∈ Finset.range i, (i.choose j : ℚ) • T (j + 1)) +
        ∑ j ∈ Finset.range i, (i.choose (j + 1) : ℚ) • T (j + 1) =
        ∑ j ∈ Finset.range i, ((i + 1).choose (j + 1) : ℚ) • T (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ i j, add_comm]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul]
    rw [← hmid]
    abel

private theorem tsPow_add (Z : ℕ → WordSeries (Fin 2) ℚ) (a b : ℕ) :
    tsMul (tsPow Z a) (tsPow Z b) = tsPow Z (a + b) := by
  induction b with
  | zero => simp [tsPow]
  | succ b ih => rw [tsPow, ← tsMul_assoc, ih, show a + (b + 1) = (a + b) + 1 by omega, tsPow]

private theorem sum_tsPow_tsMul_tsPow (Z W : ℕ → WordSeries (Fin 2) ℚ) (m : ℕ) :
    (∑ i ∈ Finset.range m, tsMul (tsPow Z i) (tsMul W (tsPow Z (m - 1 - i)))) =
      ∑ j ∈ Finset.range m,
        (m.choose (j + 1) : ℚ) • tsMul (tsAdPow Z j W) (tsPow Z (m - 1 - j)) := by
  have hsmul : ∀ (q : ℚ) (F G : ℕ → WordSeries (Fin 2) ℚ),
      tsMul (q • F) G = q • tsMul F G := fun q F G => by
    funext k; simp only [tsMul_def, Pi.smul_apply, Algebra.smul_mul_assoc, Finset.smul_sum]
  have h1 : ∀ i ∈ Finset.range m,
      tsMul (tsPow Z i) (tsMul W (tsPow Z (m - 1 - i))) =
        ∑ j ∈ Finset.range m,
          if j ≤ i then (i.choose j : ℚ) • tsMul (tsAdPow Z j W) (tsPow Z (m - 1 - j)) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← tsMul_assoc, tsPow_tsMul Z W i, tsMul_finset_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ m))
      (fun j _ hj => by rw [Finset.mem_range] at hj; simp [show ¬(j ≤ i) by omega])]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_left (by omega), hsmul, tsMul_assoc, tsPow_add,
      show i - j + (m - 1 - i) = m - 1 - j by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hsub : (∑ i ∈ Finset.range m,
        if j ≤ i then (i.choose j : ℚ) • tsMul (tsAdPow Z j W) (tsPow Z (m - 1 - j)) else 0) =
      ∑ i ∈ Finset.Ico j m,
        (i.choose j : ℚ) • tsMul (tsAdPow Z j W) (tsPow Z (m - 1 - j)) := by
    rw [← Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)]
    · exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_Ico.mp hi).1
    · intro i hi hnot
      rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hnot
      exact ite_eq_right (by omega)
  rw [hsub, ← Finset.sum_smul, hockey_stick_rat j m]

private noncomputable def tsExpSeries (Z : ℕ → WordSeries (Fin 2) ℚ) (k : ℕ) :
    WordSeries (Fin 2) ℚ :=
  ∑ m ∈ Finset.range (k + 1), (1 / (m ! : ℚ)) • tsPow Z m k

private noncomputable def dexpTS (Z : ℕ → WordSeries (Fin 2) ℚ) (k : ℕ) :
    WordSeries (Fin 2) ℚ :=
  ∑ j ∈ Finset.range (k + 1), (1 / ((j + 1)! : ℚ)) • tsAdPow Z j (tsDeriv Z) k

private theorem tsPow_eq_zero_of_lt {Z : ℕ → WordSeries (Fin 2) ℚ} (h0 : Z 0 = 0) :
    ∀ {m k : ℕ}, k < m → tsPow Z m k = 0
  | 0, _, hk => by omega
  | m + 1, k, hk => by
    rw [tsPow, tsMul_def]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.2 0 with h2 | h2
    · simp [h2, h0]
    · rw [tsPow_eq_zero_of_lt h0 (by omega), zero_mul]

private theorem tsAdPow_tsDeriv_eq_zero_of_lt {Z : ℕ → WordSeries (Fin 2) ℚ} (h0 : Z 0 = 0) :
    ∀ {j k : ℕ}, k < j → tsAdPow Z j (tsDeriv Z) k = 0
  | 0, _, hk => by omega
  | j + 1, k, hk => by
    rw [tsAdPow, Pi.sub_apply, tsMul_def, tsMul_def]
    have hs1 : (∑ p ∈ Finset.antidiagonal k, Z p.1 * tsAdPow Z j (tsDeriv Z) p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rcases eq_or_ne p.1 0 with h1 | h1
      · simp [h1, h0]
      · rw [tsAdPow_tsDeriv_eq_zero_of_lt h0 (by omega), mul_zero]
    have hs2 : (∑ p ∈ Finset.antidiagonal k, tsAdPow Z j (tsDeriv Z) p.1 * Z p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rcases eq_or_ne p.2 0 with h2 | h2
      · simp [h2, h0]
      · rw [tsAdPow_tsDeriv_eq_zero_of_lt h0 (by omega), zero_mul]
    rw [hs1, hs2, sub_zero]

private theorem tsDeriv_tsExpSeries {Z : ℕ → WordSeries (Fin 2) ℚ} (h0 : Z 0 = 0) :
    tsDeriv (tsExpSeries Z) = tsMul (dexpTS Z) (tsExpSeries Z) := by
  funext k
  rw [tsDeriv_def, tsExpSeries, Finset.smul_sum]
  have hterm : ∀ m ∈ Finset.range (k + 2),
      (k + 1) • ((1 / (m ! : ℚ)) • tsPow Z m (k + 1)) =
        (1 / (m ! : ℚ)) • tsDeriv (tsPow Z m) k := fun m _ => by
    rw [tsDeriv_def, smul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  have hzero : (1 / ((0)! : ℚ)) • tsDeriv (tsPow Z 0) k = 0 := by
    rw [tsPow, tsDeriv_tsConst, Pi.zero_apply, smul_zero]
  rw [hzero, add_zero]
  have hstep : ∀ r ∈ Finset.range (k + 1),
      (1 / ((r + 1)! : ℚ)) • tsDeriv (tsPow Z (r + 1)) k =
        ∑ j ∈ Finset.range (k + 1),
          if j ≤ r then
            ((1 / ((j + 1)! : ℚ)) * (1 / ((r - j)! : ℚ))) •
              tsMul (tsAdPow Z j (tsDeriv Z)) (tsPow Z (r - j)) k
          else 0 := fun r hr => by
    rw [Finset.mem_range] at hr
    rw [tsDeriv_tsPow, sum_tsPow_tsMul_tsPow]
    simp only [Finset.sum_apply, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ k + 1))
      (fun j _ hj => by rw [Finset.mem_range] at hj; simp [show ¬(j ≤ r) by omega])]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_left (by omega), Pi.smul_apply, smul_smul]
    congr 1
    rw [Nat.choose_eq_factorial_div_factorial (by omega : j + 1 ≤ r + 1),
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial (by omega)) (by positivity),
      Nat.cast_mul, show r + 1 - (j + 1) = r - j by omega]
    have h1 : (((r + 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (((j + 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : (((r - j)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hrhs : tsMul (dexpTS Z) (tsExpSeries Z) k =
      ∑ j ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
        ((1 / ((j + 1)! : ℚ)) * (1 / (s ! : ℚ))) •
          tsMul (tsAdPow Z j (tsDeriv Z)) (tsPow Z s) k := by
    rw [tsMul_def]
    have h1 : ∀ p ∈ Finset.antidiagonal k,
        dexpTS Z p.1 * tsExpSeries Z p.2 =
          (∑ j ∈ Finset.range (k + 1),
            (1 / ((j + 1)! : ℚ)) • tsAdPow Z j (tsDeriv Z) p.1) *
          (∑ s ∈ Finset.range (k + 1),
            (1 / (s ! : ℚ)) • tsPow Z s p.2) := fun p hp => by
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [dexpTS, tsExpSeries]
      congr 1
      · refine Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ k + 1))
          fun j _ hj => by
            rw [Finset.mem_range] at hj
            rw [tsAdPow_tsDeriv_eq_zero_of_lt h0 (by omega), smul_zero]
      · refine Finset.sum_subset (Finset.range_mono (by omega : p.2 + 1 ≤ k + 1))
          fun s _ hs => by
            rw [Finset.mem_range] at hs
            rw [tsPow_eq_zero_of_lt h0 (by omega), smul_zero]
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tsMul_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mul_comm (1 / (s ! : ℚ))]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hico : (∑ r ∈ Finset.range (k + 1),
        if j ≤ r then
          ((1 / ((j + 1)! : ℚ)) * (1 / ((r - j)! : ℚ))) •
            tsMul (tsAdPow Z j (tsDeriv Z)) (tsPow Z (r - j)) k
        else 0) =
      ∑ r ∈ Finset.Ico j (k + 1),
        ((1 / ((j + 1)! : ℚ)) * (1 / ((r - j)! : ℚ))) •
          tsMul (tsAdPow Z j (tsDeriv Z)) (tsPow Z (r - j)) k := by
    rw [← Finset.sum_subset (fun r hr => Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2)]
    · exact Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_Ico.mp hr).1
    · intro r hr hnot
      rw [Finset.mem_range] at hr; rw [Finset.mem_Ico] at hnot
      exact ite_eq_right (by omega)
  have hsub_range : (∑ s ∈ Finset.range (k + 1 - j),
        ((1 / ((j + 1)! : ℚ)) * (1 / (s ! : ℚ))) •
          tsMul (tsAdPow Z j (tsDeriv Z)) (tsPow Z s) k) =
      ∑ s ∈ Finset.range (k + 1),
        ((1 / ((j + 1)! : ℚ)) * (1 / (s ! : ℚ))) •
          tsMul (tsAdPow Z j (tsDeriv Z)) (tsPow Z s) k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun s hs hnot => ?_
    rw [Finset.mem_range] at hs hnot
    have hzero : tsMul (tsAdPow Z j (tsDeriv Z)) (tsPow Z s) k = 0 := by
      rw [tsMul_def]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rcases lt_or_ge p.1 j with h1 | h1
      · rw [tsAdPow_tsDeriv_eq_zero_of_lt h0 h1, zero_mul]
      · rw [tsPow_eq_zero_of_lt h0 (by omega), mul_zero]
    rw [hzero, smul_zero]
  rw [hico, ← hsub_range]
  exact Finset.sum_bij' (fun r _ => r - j) (fun s _ => j + s)
    (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
    (fun s hs => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hs; omega))
    (fun r hr => by have := Finset.mem_Ico.mp hr; omega)
    (fun s _ => by omega)
    (fun r _ => rfl)

private theorem sum_flatMap_eq_sum_map_sum {α M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → List M) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem bchAllTuples_one_eq {j r : ℕ} (hr : r < j) :
    bchAllTuples j 1 (r + 1) = [ [r + 1] ] := by
  rw [bchAllTuples_succ]
  have hsplit : List.range' 1 j =
      List.range' 1 r ++ [r + 1] ++ List.range' (r + 2) (j - (r + 1)) := by
    have h1 := (@List.range'_append 1 r (j - r) 1).symm
    have h2 := (@List.range'_append (r + 1) 1 (j - r - 1) 1).symm
    rw [show 1 + 1 * r = r + 1 by ring, show r + (j - r) = j by omega] at h1
    rw [show r + 1 + 1 * 1 = r + 2 by ring, show 1 + (j - r - 1) = j - r by omega,
      List.range'_one] at h2
    rw [h1, h2, ← List.append_assoc, Nat.sub_sub]
  rw [hsplit, List.flatMap_append, List.flatMap_append]
  have hempty0 : ∀ S : ℕ, 1 ≤ S → bchAllTuples j 0 S = [] := by
    intro S hS
    rw [List.eq_nil_iff_forall_not_mem]
    intro is his
    rw [mem_bchAllTuples] at his
    obtain rfl := List.length_eq_zero_iff.mp his.1
    simp at his
    omega
  have hempty1 : ((List.range' 1 r).flatMap fun i =>
      if i ≤ r + 1 then (bchAllTuples j 0 (r + 1 - i)).map (i :: ·) else []) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    simp only [List.mem_flatMap, List.mem_range'_1]
    rintro is ⟨i, ⟨_, hir⟩, his⟩
    by_cases hle : i ≤ r + 1
    · rw [ite_eq_left hle, hempty0 (r + 1 - i) (by omega)] at his
      simp at his
    · rw [ite_eq_right hle] at his
      simp at his
  have hempty2 : ((List.range' (r + 2) (j - (r + 1))).flatMap fun i =>
      if i ≤ r + 1 then (bchAllTuples j 0 (r + 1 - i)).map (i :: ·) else []) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    simp only [List.mem_flatMap, List.mem_range'_1]
    rintro is ⟨i, ⟨hir, _⟩, his⟩
    rw [ite_eq_right (by omega)] at his
    simp at his
  rw [hempty1, hempty2, List.nil_append, List.append_nil]
  simp [bchAllTuples_self (by omega : 1 ≤ j) 0]

private theorem tsAdPow_tsDeriv_bchPhiWS :
    ∀ (j r : ℕ), tsAdPow bchPhiWS j (tsDeriv bchPhiWS) r =
      ((bchAllTuples (r + 1) (j + 1) (r + 1)).map fun is =>
        (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum
  | 0, r => by
    rw [tsAdPow, tsDeriv_def, bchAllTuples_one_eq (r := r) (j := r + 1) (Nat.lt_succ_self r)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      bchNestedAd_singleton]
    change (r + 1) • bchPhiWS (r + 1) = ((r + 1 : ℕ) : ℚ) • bchPhiWS (r + 1)
    rw [Nat.cast_smul_eq_nsmul]
  | j + 1, r => by
    have hR_sum : (∑ p ∈ Finset.antidiagonal r,
        tsAdPow bchPhiWS j (tsDeriv bchPhiWS) p.1 * bchPhiWS p.2) =
        ∑ k ∈ Finset.range (r + 1),
          tsAdPow bchPhiWS j (tsDeriv bchPhiWS) (r - k) * bchPhiWS k := by
      refine Finset.sum_bij (fun p _ => p.2)
        (fun p hp => Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hp; omega))
        (fun p₁ hp₁ p₂ hp₂ h => by
          have h1 := Finset.mem_antidiagonal.mp hp₁
          have h2 := Finset.mem_antidiagonal.mp hp₂
          ext <;> omega)
        (fun k hk => ⟨(r - k, k), Finset.mem_antidiagonal.mpr (by
          rw [Finset.mem_range] at hk; omega), rfl⟩)
        (fun p hp => by
          have h1 := Finset.mem_antidiagonal.mp hp
          rw [show r - p.2 = p.1 by omega])
    rw [tsAdPow, Pi.sub_apply, tsMul_def, tsMul_def,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        bchPhiWS x * tsAdPow bchPhiWS j (tsDeriv bchPhiWS) y),
      hR_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [bchPhiWS_zero, zero_mul, mul_zero, sub_self, add_zero]
    have hrange : ∀ (N : ℕ) (f : ℕ → WordSeries (Fin 2) ℚ),
        (∑ i ∈ Finset.range N, f (i + 1)) = ((List.range' 1 N).map f).sum := fun N f => by
      induction N with
      | zero => simp
      | succ N ih =>
        have hcat : List.range' 1 (N + 1) = List.range' 1 N ++ [N + 1] := by
          simpa [Nat.add_comm 1 N] using (@List.range'_append 1 N 1 1).symm
        rw [Finset.sum_range_succ, ih, hcat, List.map_append, List.sum_append]
        simp
    rw [hrange r (fun i =>
      bchPhiWS i * tsAdPow bchPhiWS j (tsDeriv bchPhiWS) (r - i) -
        tsAdPow bchPhiWS j (tsDeriv bchPhiWS) (r - i) * bchPhiWS i)]
    have hcomm_list : ∀ (i : ℕ) (ts : List (List ℕ)),
        (∀ tl ∈ ts, tl ≠ []) →
        bchPhiWS i * (ts.map fun tl => (tl.getLastD 0 : ℚ) • bchNestedAd bchPhiWS tl).sum -
          (ts.map fun tl => (tl.getLastD 0 : ℚ) • bchNestedAd bchPhiWS tl).sum * bchPhiWS i =
        ((ts.map (i :: ·)).map fun is =>
          (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum := by
      intro i ts hne
      induction ts with
      | nil => simp
      | cons tl rest ih =>
        obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil (hne tl List.mem_cons_self)
        simp only [List.map_cons, List.sum_cons, List.getLastD_cons, mul_add, add_mul]
        rw [← sub_add_sub_comm, ih fun u hu => hne u (List.mem_cons_of_mem _ hu)]
        change bchPhiWS i * ((bs.getLastD b : ℚ) • bchNestedAd bchPhiWS (b :: bs)) -
            ((bs.getLastD b : ℚ) • bchNestedAd bchPhiWS (b :: bs)) * bchPhiWS i + _ =
          (bs.getLastD b : ℚ) • (bchPhiWS i * bchNestedAd bchPhiWS (b :: bs) -
            bchNestedAd bchPhiWS (b :: bs) * bchPhiWS i) + _
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    have hmap_i : ∀ i ∈ List.range' 1 r,
        (bchPhiWS i * tsAdPow bchPhiWS j (tsDeriv bchPhiWS) (r - i) -
          tsAdPow bchPhiWS j (tsDeriv bchPhiWS) (r - i) * bchPhiWS i) =
        (((bchAllTuples (r + 1) (j + 1) (r + 1 - i)).map (i :: ·)).map fun is =>
          (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum := by
      intro i hi
      rw [List.mem_range'_1] at hi
      rw [tsAdPow_tsDeriv_bchPhiWS j (r - i), show r - i + 1 = r + 1 - i by omega,
        ← bchAllTuples_eq_of_le (m₁ := r + 1 - i) (m₂ := r + 1) (by omega) (fun _ => by omega)]
      exact hcomm_list i (bchAllTuples (r + 1) (j + 1) (r + 1 - i)) fun tl htl => by
        rw [mem_bchAllTuples] at htl
        exact List.ne_nil_of_length_pos (by omega)
    rw [List.map_congr_left hmap_i]
    have hr_cat : List.range' 1 (r + 1) = List.range' 1 r ++ [r + 1] := by
      simpa [Nat.add_comm 1 r] using (@List.range'_append 1 r 1 1).symm
    conv_rhs =>
      rw [bchAllTuples_succ, hr_cat, List.flatMap_append, List.map_append, List.sum_append,
        List.map_flatMap, sum_flatMap_eq_sum_map_sum]
    have hlast : ((([r + 1].flatMap fun i =>
        if i ≤ r + 1 then (bchAllTuples (r + 1) (j + 1) (r + 1 - i)).map (i :: ·) else []).map
        fun is => (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum) = 0 := by
      simp [bchAllTuples_eq_nil_of_lt (by omega : 0 < j + 1)]
    rw [hlast, add_zero]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'_1] at hi
    rw [ite_eq_left (by omega)]

private theorem tsConst_neg (S : WordSeries (Fin 2) ℚ) :
    tsConst (-S) = -tsConst S := by
  funext k
  simp only [Pi.neg_apply, tsConst_def]
  split_ifs <;> simp

private theorem tsMul_sub (A B C : ℕ → WordSeries (Fin 2) ℚ) :
    tsMul A (B - C) = tsMul A B - tsMul A C := by
  funext k
  simp only [tsMul_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem sub_tsMul (A B C : ℕ → WordSeries (Fin 2) ℚ) :
    tsMul (A - B) C = tsMul A C - tsMul B C := by
  funext k
  simp only [tsMul_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem neg_tsMul (A B : ℕ → WordSeries (Fin 2) ℚ) :
    tsMul (-A) B = -tsMul A B := by
  funext k
  simp only [tsMul_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem tsMul_neg (A B : ℕ → WordSeries (Fin 2) ℚ) :
    tsMul A (-B) = -tsMul A B := by
  funext k
  simp only [tsMul_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private noncomputable def wsM1 : ℕ → WordSeries (Fin 2) ℚ :=
  tsConst wsX0 + tsMul (tsExp wsX0) (tsMul (tsConst wsX1) (tsExp (-wsX0)))

private theorem wsM1_eq :
    wsM1 = tsConst wsX0 + fun r => (1 / (r ! : ℚ)) • adPow wsX0 r wsX1 := by
  let AdX0 : ℕ → WordSeries (Fin 2) ℚ := fun r => (1 / (r ! : ℚ)) • adPow wsX0 r wsX1
  let H : ℕ → WordSeries (Fin 2) ℚ := tsMul (tsExp (-wsX0)) (tsMul AdX0 (tsExp wsX0))
  have had_deriv : tsDeriv AdX0 = tsMul (tsConst wsX0) AdX0 - tsMul AdX0 (tsConst wsX0) := by
    funext r
    simp only [tsDeriv_def, Pi.sub_apply, tsConst_mul_tsMul, tsMul_tsConst_mul, AdX0,
      adPow_succ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.factorial_succ, Nat.cast_mul]
    have h1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    congr 1; field_simp
  have hH_deriv : tsDeriv H = tsMul 0 H := by
    have hzero_mul : ∀ F : ℕ → WordSeries (Fin 2) ℚ, tsMul 0 F = 0 := fun F => by
      funext k; simp [tsMul_def]
    rw [hzero_mul]
    dsimp only [H]
    rw [tsDeriv_tsMul, tsDeriv_tsMul, tsDeriv_tsExp_right (-wsX0), tsDeriv_tsExp wsX0,
      had_deriv, tsMul_add, tsConst_neg, tsMul_neg, neg_tsMul, sub_tsMul, tsMul_sub, tsMul_assoc,
      tsMul_assoc, tsMul_assoc AdX0 (tsConst wsX0) (tsExp wsX0)]
    funext k
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply]
    abel
  have hH0 : H 0 = tsConst wsX1 0 := by simp [H, AdX0]
  have hC1 : tsDeriv (tsConst wsX1) = tsMul 0 (tsConst wsX1) := by
    funext k; simp [tsMul_def]
  have hH_eq : H = tsConst wsX1 := tsOde_unique hH_deriv hC1 hH0
  have hinv : tsMul (tsExp wsX0) (tsExp (-wsX0)) = tsConst 1 := by
    simpa using tsMul_tsExp_neg_left (-wsX0)
  have had_eq : tsMul (tsExp wsX0) (tsMul (tsConst wsX1) (tsExp (-wsX0))) = AdX0 := by
    rw [← hH_eq]
    dsimp only [H]
    rw [← tsMul_assoc (tsExp wsX0) _ (tsExp (-wsX0)),
      ← tsMul_assoc (tsExp wsX0) (tsExp (-wsX0)), hinv, tsConst_one_tsMul,
      tsMul_assoc AdX0 (tsExp wsX0) (tsExp (-wsX0)), hinv, tsMul_tsConst_one]
  rw [wsM1, had_eq]

private theorem dexpTS_bchPhiWS : dexpTS bchPhiWS = wsM1 := by
  rw [wsM1_eq]
  funext r
  rcases eq_or_ne r 0 with rfl | hr
  · simp [dexpTS, tsAdPow, bchPhiWS_def, evalBinaryLieWS_genA, evalBinaryLieWS_genB]
  · obtain ⟨n, hn, rfl⟩ : ∃ n, 2 ≤ n ∧ r = n - 1 := ⟨r + 1, by omega, by omega⟩
    simp only [Pi.add_apply, show n - 1 ≠ 0 by omega, tsConst_def, ↓reduceIte, zero_add,
      dexpTS, show n - 1 + 1 = n by omega]
    have h1 := bchAllTuples_one_eq (r := n - 1) (j := n) (by omega)
    rw [show n - 1 + 1 = n by omega] at h1
    rw [show Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), tsAdPow_tsDeriv_bchPhiWS 0 (n - 1),
      show n - 1 + 1 = n by omega, h1]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_smul,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      bchNestedAd_singleton]
    have hlead : ([n].getLastD 0 : ℚ) • bchPhiWS n = (n : ℚ) • bchPhiWS n := rfl
    rw [hlead]
    have hbij : (∑ j ∈ Finset.Icc 1 (n - 1),
          (1 / ((j + 1)! : ℚ)) • tsAdPow bchPhiWS j (tsDeriv bchPhiWS) (n - 1)) =
        ∑ ℓ ∈ Finset.Icc 2 (n - 1), (1 / (ℓ ! : ℚ)) •
          ((bchTuples (n - 1) ℓ n).map fun is =>
            (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum := by
      have hreidx : (∑ j ∈ Finset.Icc 1 (n - 1),
            (1 / ((j + 1)! : ℚ)) • tsAdPow bchPhiWS j (tsDeriv bchPhiWS) (n - 1)) =
          ∑ ℓ ∈ Finset.Icc 2 n, (1 / (ℓ ! : ℚ)) •
            ((bchAllTuples n ℓ n).map fun is =>
              (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum := by
        refine Finset.sum_bij (fun j _ => j + 1)
          (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun ℓ hℓ => ⟨ℓ - 1, by rw [Finset.mem_Icc] at hℓ ⊢; omega, by
            rw [Finset.mem_Icc] at hℓ; omega⟩)
          (fun j hj => ?_)
        rw [Finset.mem_Icc] at hj
        rw [tsAdPow_tsDeriv_bchPhiWS j (n - 1), show n - 1 + 1 = n by omega]
      rw [hreidx, show Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) by
          ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega)]
      have hn_term : ((bchAllTuples n n n).map fun is =>
          (is.getLastD 0 : ℚ) • bchNestedAd bchPhiWS is).sum = 0 := by
        rw [bchAllTuples_self (by omega : 1 ≤ n) n]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hnest : ∀ k, bchNestedAd bchPhiWS (List.replicate (k + 2) 1) = 0 := by
          intro k
          induction k with
          | zero =>
            rw [List.replicate_succ, List.replicate_succ, List.replicate_zero,
              bchNestedAd_cons, bchNestedAd_singleton, sub_self]
          | succ k ih =>
            rw [List.replicate_succ, List.replicate_succ (n := k + 1), bchNestedAd_cons,
              ← List.replicate_succ (n := k + 1), ih, mul_zero, zero_mul, sub_zero]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [hnest k, smul_zero]
      rw [hn_term, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_Icc] at hℓ
      rw [bchAllTuples_eq_of_le (m₁ := n - 1) (m₂ := n) (by omega) (fun _ => by omega),
        sum_bchTuples_eq_sum_bchAllTuples_rat]
    rw [hbij, ← bchPhiWS_recurrence hn]

/-- Formal two-generator BCH word series `Φ(X₀, X₁) = ∑_{n ≥ 1} Φ_n(X₀, X₁)`. -/
noncomputable def bchSeriesWS : WordSeries (Fin 2) ℚ :=
  tsSumFiltered bchPhiWS

theorem bchSeriesWS_def : bchSeriesWS = tsSumFiltered bchPhiWS := by rw [bchSeriesWS]

theorem coeff_bchSeriesWS_eq {n : ℕ} {w : FreeMonoid (Fin 2)} (hw : w.toList.length = n) :
    coeff w bchSeriesWS = coeff w (bchPhiWS n) := by
  rw [bchSeriesWS_def, coeff_tsSumFiltered, hw]
  exact Finset.sum_eq_single n
    (fun k _ hkn => ((isHomogeneous_iff (bchPhiWS k) k).mp (bchPhiWS_isHomogeneous k)) w (by omega))
    (fun hnot => (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim)

theorem constantCoeff_bchSeriesWS : constantCoeff bchSeriesWS = 0 := by
  rw [constantCoeff_apply, coeff_bchSeriesWS_eq (n := 0) rfl, bchPhiWS_zero, coeff_zero]

theorem constantCoeff_wsExpSubOne :
    constantCoeff (exp constantCoeff_wsX0 * exp constantCoeff_wsX1 - 1) = 0 := by
  simp

private theorem tsSumFiltered_tsExpSeries_bchPhiWS :
    tsSumFiltered (tsExpSeries bchPhiWS) = exp constantCoeff_bchSeriesWS := by
  have hfil : ∀ m k : ℕ, tsPow bchPhiWS m k ∈ filtration k := by
    intro m
    induction m with
    | zero =>
      intro k
      cases k with
      | zero => simp [tsPow]
      | succ k =>
        rw [tsPow, tsConst_succ, mem_filtration]
        intro w _; exact coeff_zero w
    | succ m ih =>
      intro k
      rw [tsPow]
      exact tsMul_mem_filtration ih bchPhiWS_mem_filtration k
  have hpow_sum : ∀ m : ℕ, tsSumFiltered (tsPow bchPhiWS m) = bchSeriesWS ^ m := by
    intro m
    induction m with
    | zero => rw [tsPow, tsSumFiltered_tsConst, pow_zero]
    | succ m ih =>
      rw [tsPow, tsSumFiltered_tsMul (hfil m) bchPhiWS_mem_filtration, ih, pow_succ,
        bchSeriesWS_def]
  have hcsum : ∀ (w : FreeMonoid (Fin 2)) (s : Finset ℕ) (f : ℕ → WordSeries (Fin 2) ℚ),
      coeff w (∑ m ∈ s, f m) = ∑ m ∈ s, coeff w (f m) := fun w s f =>
    map_sum (⟨⟨coeff w, coeff_zero w⟩, coeff_add w⟩ : WordSeries (Fin 2) ℚ →+ ℚ) f s
  ext w
  set N := w.toList.length
  rw [coeff_tsSumFiltered, coeff_exp]
  have h1 : (∑ k ∈ Finset.range (N + 1), coeff w (tsExpSeries bchPhiWS k)) =
      ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (1 / (m ! : ℚ)) * coeff w (tsPow bchPhiWS m k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [tsExpSeries, hcsum]
    simp_rw [coeff_smul, smul_eq_mul]
    refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ N + 1)) fun m _ hnot => ?_
    rw [Finset.mem_range] at hnot
    rw [tsPow_eq_zero_of_lt bchPhiWS_zero (by omega), coeff_zero, mul_zero]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, Algebra.algebraMap_self_apply, ← hpow_sum m,
    coeff_tsSumFiltered_eq_sum_of_le (hfil m) (le_rfl)]

/-- Formal BCH identity `bchSeriesWS = logOneAdd (exp(X₀) * exp(X₁) - 1)` in
`WordSeries (Fin 2) ℚ` (`BBCHZ.tex:84-90`). -/
theorem bchSeriesWS_eq_logOneAdd :
    bchSeriesWS = logOneAdd constantCoeff_wsExpSubOne := by
  have hF_deriv : tsDeriv (tsMul (tsExp wsX0) (tsExp wsX1)) =
      tsMul wsM1 (tsMul (tsExp wsX0) (tsExp wsX1)) := by
    rw [tsDeriv_tsMul, tsDeriv_tsExp wsX0, tsDeriv_tsExp wsX1, wsM1, add_tsMul,
      tsMul_assoc (tsConst wsX0), tsMul_assoc (tsExp wsX0),
      tsMul_assoc (tsConst wsX1) (tsExp (-wsX0)),
      ← tsMul_assoc (tsExp (-wsX0)) (tsExp wsX0), tsMul_tsExp_neg_left, tsConst_one_tsMul]
  have hG_deriv : tsDeriv (tsExpSeries bchPhiWS) = tsMul wsM1 (tsExpSeries bchPhiWS) := by
    rw [tsDeriv_tsExpSeries bchPhiWS_zero, dexpTS_bchPhiWS]
  have hFG0 : tsMul (tsExp wsX0) (tsExp wsX1) 0 = tsExpSeries bchPhiWS 0 := by
    simp [tsMul_zero_apply, tsExp_zero, tsExpSeries, tsPow]
  have hFG : tsMul (tsExp wsX0) (tsExp wsX1) = tsExpSeries bchPhiWS :=
    tsOde_unique hF_deriv hG_deriv hFG0
  have hexp : exp constantCoeff_wsX0 * exp constantCoeff_wsX1 =
      exp constantCoeff_bchSeriesWS := by
    rw [← tsSumFiltered_tsExp constantCoeff_wsX0, ← tsSumFiltered_tsExp constantCoeff_wsX1,
      ← tsSumFiltered_tsMul (tsExp_mem_filtration (mem_filtration_one_iff.mpr constantCoeff_wsX0))
        (tsExp_mem_filtration (mem_filtration_one_iff.mpr constantCoeff_wsX1)),
      hFG, tsSumFiltered_tsExpSeries_bchPhiWS]
  have hsub : exp constantCoeff_wsX0 * exp constantCoeff_wsX1 - 1 =
      exp constantCoeff_bchSeriesWS - 1 := by
    rw [hexp]
  have hcongr : ∀ {f g : WordSeries (Fin 2) ℚ} {hf : constantCoeff f = 0}
      {hg : constantCoeff g = 0}, f = g → logOneAdd hf = logOneAdd hg := by
    intro f g hf hg h; subst h; rfl
  exact (hcongr hsub).trans (logOneAdd_exp_sub_one constantCoeff_bchSeriesWS) |>.symm

end WordSeriesBCH

end Papers.arxiv_2607_07692
