module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_37584.AppendixSeries
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import Papers.arxiv_2609_37584.FullSpaceRotation
public import Papers.arxiv_2609_37584.FullSpaceRowSeries
public import Papers.arxiv_2609_37584.FullSpaceSetup

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Triangular-Lattice Band Evaluations and Partial-Row Stress Estimates

This module establishes the translation/scaling invariance of `fullSpaceStressLoc`, exact
evaluations of `ℓ`-row triangular bands, and uniform stress component estimates for partial
adjacent horizontal bands in Section 4.2 of Olbermann and Schönberger,
*Formation of shear bands through discrete localized plastic increments* (`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.FullSpace.tri_full_bands_eval`, `ShearBand.FullSpace.tri_band_sum_gt_neg_f1`:
  exact evaluation and lower bound for `ℓ`-row triangular bands.
- `ShearBand.FullSpace.partial_even_row_bounds`, `ShearBand.FullSpace.partial_odd_row_bounds`:
  sharp componentwise bounds for horizontal partial rows on even and odd vertical offsets.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, Section 4.2):

- Equations lines 1300–1372 (`\label{thm:thickening_bands}` estimates).

## Formalization notes

- In the TeX proof of `\label{thm:thickening_bands}` (line 1362), the sum over rows below `l`
  is written `\sum_{n=1}^{l-1} f(n)` instead of `\sum_{n=1}^{l} f(n)`.
- In the TeX proof of `\label{thm:thickening_bands}` (line 1366), the partial-row estimate at
  interior activated rows omits the non-cancelled odd-sum tail `+ 1 / 16` when `m < 0` or `k < m`;
  the tighter first-component bound here restores the strict gap across all `m : ℤ`.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-! ### Exact evaluation of `ℓ`-row triangular bands -/

private lemma tri_full_bands_row_sum (ℓ : ℕ) (l : ℤ) (h1 : l < 0 ∨ (ℓ : ℤ) ≤ l) :
    (∑ n ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs) =
      ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel
        (r + if l < 0 then (-l).natAbs else (l - ((ℓ : ℤ) - 1)).natAbs) := by
  rcases h1 with hl_neg | hl_ge
  · split_ifs
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1; omega
  · split_ifs with hlt
    · exfalso; omega
    · rw [← Finset.sum_range_reflect
        (fun n ↦ ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs) ℓ]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      congr 1; omega

/-- Exact stress evaluation for `ℓ ≥ 1` full triangular-lattice horizontal bands at any lattice
point `latticePt triLattice m l`. -/
theorem tri_full_bands_eval (μ γ γ₀ : ℝ) (ℓ : ℕ) (m l : ℤ) :
    fullSpaceStressLoc triLattice μ γ 1 (bandRowsField 0 e₂ γ₀ 1 ℓ)
        (latticePt triLattice m l) =
      (μ * (γ + γ₀ * (if _ : 0 ≤ l ∧ l < (ℓ : ℤ) then
        -(1 / 2 - Real.pi ^ 2 / 24) +
          (∑ r ∈ Finset.range l.toNat, ShearBand.Series.triBandKernel (r + 1)) +
          ∑ r ∈ Finset.range (ℓ - 1 - l.toNat), ShearBand.Series.triBandKernel (r + 1)
      else
        ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel
          (r + if l < 0 then (-l).natAbs else (l - ((ℓ : ℤ) - 1)).natAbs)))) • e₂ := by
  have h1s : ∀ m' n' : ℤ, (1 : ℝ) • latticePt triLattice m' n' = latticePt triLattice m' n' :=
    fun _ _ ↦ one_smul ℝ _
  change μ • (γ • e₂ + ∑' n' : ℤ, ∑' m' : ℤ,
      stressTerm 1 (latticeCellAvgLoc 1 (bandRowsField 0 e₂ γ₀ 1 ℓ)
          ((1 : ℝ) • latticePt triLattice m' n'))
        ((1 : ℝ) • latticePt triLattice m' n') (latticePt triLattice m l)) = _
  simp_rw [h1s]
  have hrow_zero : ∀ n' : ℤ, n' ∉ (Finset.range ℓ).image (fun n : ℕ ↦ (n : ℤ)) →
      (∑' m' : ℤ, stressTerm 1
        (latticeCellAvgLoc 1 (bandRowsField 0 e₂ γ₀ 1 ℓ) (latticePt triLattice m' n'))
        (latticePt triLattice m' n') (latticePt triLattice m l)) = 0 := by
    intro n' hn'
    have havg0 : ∀ m' : ℤ,
        latticeCellAvgLoc 1 (bandRowsField 0 e₂ γ₀ 1 ℓ) (latticePt triLattice m' n') = 0 := by
      intro m'
      have hx1 : (0 : Plane) ∈ (1 : ℝ) • triLattice := by rw [one_smul]; exact zero_mem_triLattice
      have hym : latticePt triLattice m' n' ∈ (1 : ℝ) • triLattice := by
        rw [one_smul]; exact latticePt_mem (Or.inr rfl) m' n'
      rw [latticeCellAvgLoc_bandRowsField one_pos hx1 e₂ γ₀ ℓ hym]
      split_ifs with h_ex
      · exfalso
        rcases h_ex with ⟨l', hl', j, hj⟩
        have h1 := congrArg (fun v : Plane ↦ v 1) hj
        simp only [latticePt_triLattice, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add,
          one_smul, PiLp.add_apply, PiLp.smul_apply, e₁_apply_one, smul_eq_mul, mul_zero,
          add_zero] at h1
        have hs3 : (√3 : ℝ) ≠ 0 := by positivity
        have hn_eq : (n' : ℝ) = (l' : ℝ) := mul_left_cancel₀ hs3 (h1.trans (mul_comm _ _))
        have hn_int : n' = (l' : ℤ) := by exact_mod_cast hn_eq
        exact hn' (Finset.mem_image.mpr ⟨l', hl', hn_int.symm⟩)
      · rfl
    simp [havg0]
  rw [tsum_eq_sum hrow_zero, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  have hrow_val : ∀ n ∈ Finset.range ℓ,
      (∑' m' : ℤ, stressTerm 1
        (latticeCellAvgLoc 1 (bandRowsField 0 e₂ γ₀ 1 ℓ) (latticePt triLattice m' (n : ℤ)))
        (latticePt triLattice m' (n : ℤ)) (latticePt triLattice m l)) =
      γ₀ • (if (n : ℤ) = l then (-(1 / 2 - Real.pi ^ 2 / 24)) • e₂
        else (ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs) • e₂) := by
    intro n hn
    have havg : ∀ m' : ℤ,
        latticeCellAvgLoc 1 (bandRowsField 0 e₂ γ₀ 1 ℓ) (latticePt triLattice m' (n : ℤ)) =
          γ₀ • e₂ := by
      intro m'
      have hx1 : (0 : Plane) ∈ (1 : ℝ) • triLattice := by rw [one_smul]; exact zero_mem_triLattice
      have hym : latticePt triLattice m' (n : ℤ) ∈ (1 : ℝ) • triLattice := by
        rw [one_smul]; exact latticePt_mem (Or.inr rfl) m' (n : ℤ)
      rw [latticeCellAvgLoc_bandRowsField one_pos hx1 e₂ γ₀ ℓ hym]
      split_ifs with h_ex
      · rfl
      · exfalso; apply h_ex
        refine ⟨n, hn, m', ?_⟩
        ext i; fin_cases i
        · simp [latticePt_triLattice]; ring
        · simp [latticePt_triLattice, mul_comm]
    have hpt_n : ∀ m' : ℤ, latticePt triLattice m' (n : ℤ) =
        !₂[2 * (m' : ℝ) + (n : ℝ), √3 * (n : ℝ)] := fun m' ↦ by
      rw [latticePt_triLattice]; simp
    have hfun : (fun m' : ℤ ↦ stressTerm 1
          (latticeCellAvgLoc 1 (bandRowsField 0 e₂ γ₀ 1 ℓ) (latticePt triLattice m' (n : ℤ)))
          (latticePt triLattice m' (n : ℤ)) (latticePt triLattice m l)) =
        fun m' : ℤ ↦ γ₀ • stressTerm 1 e₂ (!₂[2 * (m' : ℝ) + (n : ℝ), √3 * (n : ℝ)])
          (latticePt triLattice m l) :=
      funext fun m' ↦ by rw [havg m', hpt_n m', stressTerm_smul_dir]
    rw [hfun]
    have hsum_row : Summable (fun m' : ℤ ↦
        stressTerm 1 e₂ (!₂[2 * (m' : ℝ) + (n : ℝ), √3 * (n : ℝ)])
          (latticePt triLattice m l)) := by
      have h := summable_stressTerm_row (Or.inr rfl) one_pos
        (c := fun _ : ℤ ↦ e₂) (C := 1) (fun _ ↦ by simp) (n : ℤ) (latticePt triLattice m l)
      refine h.congr fun m' ↦ ?_
      rw [one_smul, hpt_n m']
    rw [hsum_row.tsum_const_smul γ₀]
    congr 1
    split_ifs with hnl
    · subst hnl
      have hshift : ∀ m' : ℤ,
          stressTerm 1 e₂ (!₂[2 * (m' : ℝ) + (n : ℝ), √3 * (n : ℝ)])
              (latticePt triLattice m (n : ℤ)) =
            stressTerm 1 e₂ ((2 * (m' : ℝ)) • e₁) ((2 * (m : ℝ)) • e₁) := by
        intro m'
        have h1 : !₂[2 * (m' : ℝ) + (n : ℝ), √3 * (n : ℝ)] =
            (2 * (m' : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)] := by
          ext i; fin_cases i <;> simp
        have h2 : latticePt triLattice m (n : ℤ) =
            (2 * (m : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)] := by
          ext i; fin_cases i <;> simp [latticePt_triLattice]
        rw [h1, h2]
        have hdiff : (2 * (m : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)] -
            ((2 * (m' : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)]) =
            (2 * (m : ℝ)) • e₁ - (2 * (m' : ℝ)) • e₁ := by abel
        have hmem : (2 * (m : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)] ∈
            ball ((2 * (m' : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)]) 1 ↔
            (2 * (m : ℝ)) • e₁ ∈ ball ((2 * (m' : ℝ)) • e₁) 1 := by
          simp [mem_ball, dist_eq_norm]
        change eshelbyGrad 1 e₂ ((2 * (m : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)] -
            ((2 * (m' : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)])) -
          (ball ((2 * (m' : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)]) 1).indicator
            (fun _ ↦ e₂) ((2 * (m : ℝ)) • e₁ + !₂[(n : ℝ), √3 * (n : ℝ)]) =
          eshelbyGrad 1 e₂ ((2 * (m : ℝ)) • e₁ - (2 * (m' : ℝ)) • e₁) -
          (ball ((2 * (m' : ℝ)) • e₁) 1).indicator (fun _ ↦ e₂) ((2 * (m : ℝ)) • e₁)
        rw [hdiff]
        by_cases hm : (2 * (m : ℝ)) • e₁ ∈ ball ((2 * (m' : ℝ)) • e₁) 1 <;> simp [hm, hmem]
      simp_rw [hshift]
      exact tsum_stressTerm_row_same m
    · rw [latticePt_triLattice]
      exact tsum_stressTerm_tri_off_row m l (n : ℤ) (Ne.symm hnl)
  rw [Finset.sum_congr rfl hrow_val, ← Finset.smul_sum]
  by_cases hl : 0 ≤ l ∧ l < (ℓ : ℤ)
  · rcases hl with ⟨hl0, hll⟩
    simp only [hl0, hll, and_self, ↓reduceDIte]
    let l₀ : ℕ := l.toNat
    have hl₀_eq : (l₀ : ℤ) = l := Int.toNat_of_nonneg hl0
    have hl₀_mem : l₀ ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hl₀_mem]
    simp only [hl₀_eq, ↓reduceIte]
    have hrest : ∑ n ∈ (Finset.range ℓ).erase l₀,
        (if (n : ℤ) = l then (-(1 / 2 - Real.pi ^ 2 / 24)) • e₂
          else (ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs) • e₂) =
        ((∑ r ∈ Finset.range l₀, ShearBand.Series.triBandKernel (r + 1)) +
          ∑ r ∈ Finset.range (ℓ - 1 - l₀), ShearBand.Series.triBandKernel (r + 1)) • e₂ := by
      have hsplit_er : (Finset.range ℓ).erase l₀ = Finset.range l₀ ∪ Finset.Ico (l₀ + 1) ℓ := by
        ext n; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range l₀) (Finset.Ico (l₀ + 1) ℓ) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hite : ∀ n ∈ (Finset.range ℓ).erase l₀,
          (if (n : ℤ) = l then (-(1 / 2 - Real.pi ^ 2 / 24)) • e₂
            else (ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs) • e₂) =
          (ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs) • e₂ := by
        intro n hn; rw [Finset.mem_erase] at hn
        have hne : (n : ℤ) ≠ l := by omega
        simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl hite, hsplit_er, Finset.sum_union hdisj, ← Finset.sum_smul,
        ← Finset.sum_smul, ← add_smul]
      congr 1
      have hleft : ∑ n ∈ Finset.range l₀,
          ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs =
          ∑ r ∈ Finset.range l₀, ShearBand.Series.triBandKernel (r + 1) :=
        Finset.sum_bij (fun n _ ↦ l₀ - 1 - n)
          (fun n hn ↦ by simp only [Finset.mem_range] at hn ⊢; omega)
          (fun n₁ hn₁ n₂ hn₂ h ↦ by simp only [Finset.mem_range] at hn₁ hn₂; omega)
          (fun r hr ↦ ⟨l₀ - 1 - r, by simp only [Finset.mem_range] at hr ⊢; omega,
            by simp only [Finset.mem_range] at hr; omega⟩)
          (fun n hn ↦ by simp only [Finset.mem_range] at hn; congr 1; omega)
      have hright : ∑ n ∈ Finset.Ico (l₀ + 1) ℓ,
          ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs =
          ∑ r ∈ Finset.range (ℓ - 1 - l₀), ShearBand.Series.triBandKernel (r + 1) :=
        Finset.sum_bij (fun n _ ↦ n - (l₀ + 1))
          (fun n hn ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega)
          (fun n₁ hn₁ n₂ hn₂ h ↦ by simp only [Finset.mem_Ico] at hn₁ hn₂; omega)
          (fun r hr ↦ ⟨l₀ + 1 + r, by simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega,
            by simp only [Finset.mem_range] at hr; omega⟩)
          (fun n hn ↦ by simp only [Finset.mem_Ico] at hn; congr 1; omega)
      rw [hleft, hright]
    rw [hrest, ← add_smul, smul_smul, ← add_smul, smul_smul]
    congr 1; ring
  · simp only [hl, ↓reduceDIte]
    have hneq : ∀ n ∈ Finset.range ℓ, (n : ℤ) ≠ l := fun n hn hnl ↦
      hl ⟨by omega, by rw [Finset.mem_range] at hn; omega⟩
    have hrew : ∑ n ∈ Finset.range ℓ,
        (if (n : ℤ) = l then (-(1 / 2 - Real.pi ^ 2 / 24)) • e₂
          else (ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs) • e₂) =
        (∑ n ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (l - (n : ℤ)).natAbs) • e₂ := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun n hn ↦ by
        have hne : (n : ℤ) ≠ l := hneq n hn
        simp only [hne, ↓reduceIte]
    rw [hrew, tri_full_bands_row_sum ℓ l (by omega), smul_smul, ← add_smul, smul_smul]

private lemma triBandKernel_sum_nonneg_of_odd :
    ∀ M k₀ : ℕ, 1 ≤ k₀ → Odd k₀ →
      0 ≤ ∑ r ∈ Finset.range M, ShearBand.Series.triBandKernel (r + k₀) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro k₀ hk₀ ho
    rcases M with _ | _ | M'
    · simp
    · simp [(ShearBand.Series.triBandKernel_pos_of_odd ho).le]
    · have hpair : 0 < ShearBand.Series.triBandKernel k₀ +
          ShearBand.Series.triBandKernel (k₀ + 1) := by
        have h1 := ShearBand.Series.triBandKernel_pos_of_odd ho
        have h2 := ShearBand.Series.triBandKernel_neg_of_even (by omega) ho.add_one
        have hd := ShearBand.Series.abs_triBandKernel_succ_lt hk₀
        rw [abs_of_pos h1, abs_of_neg h2] at hd
        linarith
      have hrem := ih M' (by omega) (k₀ + 2) (by omega) (ho.add_even even_two)
      rw [Nat.add_comm M' 2, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [zero_add]
      have h1 : ShearBand.Series.triBandKernel (1 + k₀) =
          ShearBand.Series.triBandKernel (k₀ + 1) := congrArg _ (by omega)
      have h2 : ∑ x ∈ Finset.range M', ShearBand.Series.triBandKernel (2 + x + k₀) =
          ∑ r ∈ Finset.range M', ShearBand.Series.triBandKernel (r + (k₀ + 2)) :=
        Finset.sum_congr rfl fun x _ ↦ congrArg _ (by omega)
      rw [h1, h2]
      linarith

/-- Lower bound `-(triBandKernel 1) < ∑_{r=0}^{ℓ-1} triBandKernel (r + l₀)` for `l₀ ≥ 2`. -/
theorem tri_band_sum_gt_neg_f1 (ℓ l₀ : ℕ) (hℓ : 1 ≤ ℓ) (hl₀ : 2 ≤ l₀) :
    -(ShearBand.Series.triBandKernel 1) <
      ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (r + l₀) := by
  have hf1_pos : 0 < ShearBand.Series.triBandKernel 1 :=
    ShearBand.Series.triBandKernel_pos_of_odd odd_one
  have hdec1 := ShearBand.Series.two_mul_abs_triBandKernel_succ_lt (k := 1) le_rfl
  rw [abs_of_pos hf1_pos] at hdec1
  have hf2_neg : ShearBand.Series.triBandKernel 2 < 0 :=
    ShearBand.Series.triBandKernel_neg_of_even (by omega) even_two
  have hf2_gt : -(ShearBand.Series.triBandKernel 1 / 2) < ShearBand.Series.triBandKernel 2 := by
    rw [abs_of_neg hf2_neg] at hdec1; linarith
  rcases Nat.even_or_odd l₀ with heven | hodd
  · obtain ⟨t, rfl⟩ := heven
    have ht : 1 ≤ t := by omega
    have hsplit : ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (r + (t + t)) =
        ShearBand.Series.triBandKernel (t + t) +
          ∑ r ∈ Finset.range (ℓ - 1), ShearBand.Series.triBandKernel (r + (t + t + 1)) := by
      rcases ℓ with _ | ℓ'
      · omega
      · rw [Finset.sum_range_succ']
        simp only [Nat.add_succ_sub_one, add_zero, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; omega
    have htail := triBandKernel_sum_nonneg_of_odd (ℓ - 1) (t + t + 1) (by omega) ⟨t, by omega⟩
    have hhead : ShearBand.Series.triBandKernel 2 ≤ ShearBand.Series.triBandKernel (t + t) := by
      have heven_mono : ∀ s : ℕ, 1 ≤ s →
          ShearBand.Series.triBandKernel 2 ≤ ShearBand.Series.triBandKernel (2 * s) := by
        intro s hs
        induction s with
        | zero => omega
        | succ s' ih =>
          rcases eq_or_lt_of_le hs with h1 | hgt
          · obtain rfl : s' = 0 := by omega
            exact le_rfl
          · have hih := ih (by omega)
            have hd1 := ShearBand.Series.abs_triBandKernel_succ_lt (by omega : 1 ≤ 2 * s')
            have hd2 := ShearBand.Series.abs_triBandKernel_succ_lt (by omega : 1 ≤ 2 * s' + 1)
            have hn1 := ShearBand.Series.triBandKernel_neg_of_even (k := 2 * s') (by omega)
              ⟨s', two_mul s'⟩
            have hp2 := ShearBand.Series.triBandKernel_pos_of_odd ⟨s', rfl⟩
            have hn3 := ShearBand.Series.triBandKernel_neg_of_even (k := 2 * (s' + 1))
              (by omega) ⟨s' + 1, by omega⟩
            rw [show 2 * s' + 1 + 1 = 2 * (s' + 1) by ring] at hd2
            rw [abs_of_neg hn1, abs_of_pos hp2] at hd1
            rw [abs_of_pos hp2, abs_of_neg hn3] at hd2
            linarith
      simpa [two_mul] using heven_mono t ht
    linarith
  · have hnn := triBandKernel_sum_nonneg_of_odd ℓ l₀ (by omega) hodd
    linarith

/-! ### Partial-row component bounds -/

private lemma sum_Icc_one_inv_sq_le (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  let f : ℕ → ℕ+ := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
  have hf : Function.Injective f := fun _ _ h ↦ by simpa [f] using congrArg PNat.val h
  let S : Finset ℕ+ := (Finset.range N).image f
  have h1 : ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 = ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
    dsimp only [S]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
    exact Finset.sum_bij (fun s _ ↦ s - 1)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
      (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Icc] at hs₁ hs₂; omega)
      (fun n hn ↦ ⟨n + 1, by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega, by omega⟩)
      (fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        have hcast : ((f (s - 1) : ℕ+) : ℝ) = (s : ℝ) := by
          change ((s - 1 + 1 : ℕ) : ℝ) = (s : ℝ)
          exact_mod_cast Nat.sub_add_cancel hs.1
        rw [hcast])
  rw [h1, ← ShearBand.Series.hasSum_pnat_inv_sq.tsum_eq]
  exact ShearBand.Series.hasSum_pnat_inv_sq.summable.sum_le_tsum S (fun _ _ ↦ by positivity)

private lemma sum_range_odd_inv_sq_le (N : ℕ) :
    ∑ s ∈ Finset.range N, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 8 := by
  rw [← ShearBand.Series.hasSum_nat_odd_inv_sq.tsum_eq]
  exact ShearBand.Series.hasSum_nat_odd_inv_sq.summable.sum_le_tsum (Finset.range N)
    (fun _ _ ↦ by positivity)

private lemma sum_Ico_one_odd_inv_sq_le (M : ℕ) :
    ∑ s ∈ Finset.Ico 1 M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 8 - 1 := by
  rcases le_or_gt M 1 with hM | hM
  · have hmt : Finset.Ico 1 M = ∅ := Finset.Ico_eq_empty_of_le hM
    rw [hmt, Finset.sum_empty]
    have hpi := Real.pi_gt_three
    nlinarith
  · have hsplit : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hle := sum_range_odd_inv_sq_le M
    rw [hsplit, Finset.sum_insert (by simp)] at hle
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, div_one] at hle
    simp only [one_div] at hle ⊢
    linarith

private lemma abs_sum_odd_cancel_any {k : ℕ} (m' : ℤ) {g : ℤ → ℝ}
    (hodd : ∀ l : ℤ, g (-l) = -g l) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s : ℕ, 1 ≤ s → |g (s : ℤ)| ≤ C * (1 / (s : ℝ) ^ 2)) :
    |∑ j ∈ Finset.range k, g (m' - j)| ≤ C * (Real.pi ^ 2 / 6) := by
  have hg0 : g 0 = 0 := by have := hodd 0; simp at this; linarith
  have hsum_Icc : ∀ M : ℕ, ∑ s ∈ Finset.Icc 1 M, |g (s : ℤ)| ≤ C * (Real.pi ^ 2 / 6) := by
    intro M
    calc ∑ s ∈ Finset.Icc 1 M, |g (s : ℤ)|
        ≤ ∑ s ∈ Finset.Icc 1 M, C * (1 / (s : ℝ) ^ 2) :=
          Finset.sum_le_sum fun s hs ↦ hg s (Finset.mem_Icc.mp hs).1
      _ = C * ∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ C * (Real.pi ^ 2 / 6) := by gcongr; exact sum_Icc_one_inv_sq_le M
  have hrange_bound : ∀ a b : ℕ, 1 ≤ a →
      ∑ j ∈ Finset.range b, |g (((a + j : ℕ) : ℤ))| ≤ C * (Real.pi ^ 2 / 6) := by
    intro a b ha
    have hinj : Function.Injective (fun j : ℕ ↦ a + j) := fun _ _ h ↦ Nat.add_left_cancel h
    calc ∑ j ∈ Finset.range b, |g (((a + j : ℕ) : ℤ))|
        = ∑ s ∈ (Finset.range b).image (fun j ↦ a + j), |g (s : ℤ)| := by
          rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
      _ ≤ ∑ s ∈ Finset.Icc 1 (a + b), |g (s : ℤ)| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
          intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]
          exact ⟨Nat.le_add_right_of_le ha, Nat.add_le_add_left hj.le a⟩
      _ ≤ C * (Real.pi ^ 2 / 6) := hsum_Icc (a + b)
  by_cases hm0 : m' < 0
  · let u : ℕ := (-m').natAbs
    calc |∑ j ∈ Finset.range k, g (m' - j)|
        ≤ ∑ j ∈ Finset.range k, |g (m' - j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range k, |g (((u + j : ℕ) : ℤ))| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (m' : ℤ) - j = -(((u + j : ℕ) : ℤ)) by omega, hodd, abs_neg]
      _ ≤ C * (Real.pi ^ 2 / 6) := hrange_bound u k (by omega)
  · by_cases hmk : m' < (k : ℤ)
    · let m₀ : ℕ := m'.toNat
      have hm₀_eq : (m₀ : ℤ) = m' := Int.toNat_of_nonneg (not_lt.mp hm0)
      have hm₀_lt : m₀ < k := by omega
      let A : ℕ := k - 1 - m₀
      let N : ℕ := max m₀ A
      have hsub : |∑ j ∈ Finset.range k, g (m' - j)| ≤ ∑ s ∈ Finset.Icc 1 N, |g (s : ℤ)| := by
        let S : Finset ℤ := (Finset.range k).image (fun j : ℕ ↦ m' - (j : ℤ))
        have heq : ∑ j ∈ Finset.range k, g (m' - j) = ∑ l ∈ S, g l := by
          dsimp only [S]
          exact (Finset.sum_image (fun _ _ _ _ h ↦ by omega)).symm
        have hS_eq : S = Finset.Icc (-(A : ℤ)) (m₀ : ℤ) := by
          ext l; simp only [S, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨j, hj, rfl⟩; omega
          · rintro ⟨hl1, hl2⟩; refine ⟨(m' - l).toNat, ?_, ?_⟩ <;> omega
        rw [heq, hS_eq]
        have hsplit_all : Finset.Icc (-(A : ℤ)) (m₀ : ℤ) =
            (Finset.Icc (-(min A m₀ : ℤ)) (min A m₀ : ℤ)) ∪
              (if m₀ ≤ A then Finset.Icc (-(A : ℤ)) (-((m₀ : ℤ) + 1))
               else Finset.Icc ((A : ℤ) + 1) (m₀ : ℤ)) := by
          ext l; simp only [Finset.mem_union, Finset.mem_Icc]
          rcases le_or_gt m₀ A with hma | hma
          · simp only [hma, ↓reduceIte, Finset.mem_Icc]
            rw [min_eq_right (Int.ofNat_le.mpr hma)]; omega
          · simp only [not_le.mpr hma, ↓reduceIte, Finset.mem_Icc]
            rw [min_eq_left (Int.ofNat_le.mpr hma.le)]; omega
        have hdisj : Disjoint (Finset.Icc (-(min A m₀ : ℤ)) (min A m₀ : ℤ))
            (if m₀ ≤ A then Finset.Icc (-(A : ℤ)) (-((m₀ : ℤ) + 1))
             else Finset.Icc ((A : ℤ) + 1) (m₀ : ℤ)) := by
          rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1
          split_ifs at h2 <;> simp only [Finset.mem_Icc] at h2 <;> omega
        have hsym : ∑ l ∈ Finset.Icc (-(min A m₀ : ℤ)) (min A m₀ : ℤ), g l = 0 := by
          have hneg : ∑ l ∈ Finset.Icc (-(min A m₀ : ℤ)) (min A m₀ : ℤ), g (-l) =
              ∑ l ∈ Finset.Icc (-(min A m₀ : ℤ)) (min A m₀ : ℤ), g l :=
            Finset.sum_bij (fun l _ ↦ -l)
              (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega)
              (fun _ _ _ _ h ↦ by omega)
              (fun l hl ↦ ⟨-l, by simp only [Finset.mem_Icc] at hl ⊢; omega, neg_neg l⟩)
              (fun _ _ ↦ rfl)
          simp_rw [hodd, Finset.sum_neg_distrib] at hneg
          linarith
        rw [hsplit_all, Finset.sum_union hdisj, hsym, zero_add]
        split_ifs with hma
        · calc |∑ l ∈ Finset.Icc (-(A : ℤ)) (-((m₀ : ℤ) + 1)), g l|
              ≤ ∑ l ∈ Finset.Icc (-(A : ℤ)) (-((m₀ : ℤ) + 1)), |g l| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ s ∈ Finset.Icc (m₀ + 1) A, |g (s : ℤ)| :=
                Finset.sum_bij (fun l _ ↦ (-l).toNat)
                  (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega)
                  (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
                  (fun s hs ↦ ⟨-(s : ℤ), by simp only [Finset.mem_Icc] at hs ⊢; omega, by omega⟩)
                  (fun l hl ↦ by
                    simp only [Finset.mem_Icc] at hl
                    rw [show ((((-l).toNat : ℕ) : ℤ)) = -l by omega, hodd, abs_neg])
            _ ≤ ∑ s ∈ Finset.Icc 1 N, |g (s : ℤ)| := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
                intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
        · calc |∑ l ∈ Finset.Icc ((A : ℤ) + 1) (m₀ : ℤ), g l|
              ≤ ∑ l ∈ Finset.Icc ((A : ℤ) + 1) (m₀ : ℤ), |g l| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ s ∈ Finset.Icc (A + 1) m₀, |g (s : ℤ)| :=
                Finset.sum_bij (fun l _ ↦ l.toNat)
                  (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega)
                  (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
                  (fun s hs ↦ ⟨(s : ℤ), by simp only [Finset.mem_Icc] at hs ⊢; omega, by omega⟩)
                  (fun l hl ↦ by
                    simp only [Finset.mem_Icc] at hl
                    rw [show (((l.toNat : ℕ) : ℤ)) = l by omega])
            _ ≤ ∑ s ∈ Finset.Icc 1 N, |g (s : ℤ)| := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
                intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
      exact hsub.trans (hsum_Icc N)
    · have hk_le : (k : ℤ) ≤ m' := not_lt.mp hmk
      obtain ⟨u, hu1, hu_eq⟩ : ∃ u : ℕ, 1 ≤ u ∧ (u : ℤ) = m' - ((k : ℤ) - 1) :=
        ⟨(m' - ((k : ℤ) - 1)).toNat, by omega, by omega⟩
      calc |∑ j ∈ Finset.range k, g (m' - j)|
          ≤ ∑ j ∈ Finset.range k, |g (m' - j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range k, |g (((u + (k - 1 - j) : ℕ) : ℤ))| := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hcast : ((u + (k - 1 - j) : ℕ) : ℤ) = m' - (j : ℤ) := by
              zify [show j ≤ k - 1 by omega, show 1 ≤ k by omega]
              linarith
            rw [hcast]
        _ = ∑ j ∈ Finset.range k, |g (((u + j : ℕ) : ℤ))| := by
            rw [← Finset.sum_range_reflect (fun j ↦ |g (((u + j : ℕ) : ℤ))|) k]
        _ ≤ C * (Real.pi ^ 2 / 6) := hrange_bound u k hu1

private lemma aTerm_pos_tail_even_le {a : ℝ} (ha : √3 ≤ a) (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, max 0 (ShearBand.Series.aTerm a (s : ℤ)) ≤
      1 / (2 * a ^ 2) + if a < 2 then 1 / 8 else 1 / a := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) ha
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  let F : ℕ := Nat.floor a
  let K : ℕ := max N F
  have hF_le : (F : ℝ) ≤ a := Nat.floor_le ha_pos.le
  have hlt_F1 : a < (F : ℝ) + 1 := Nat.lt_floor_add_one a
  have hpos_of_gt : ∀ s : ℕ, F + 1 ≤ s → 0 ≤ ShearBand.Series.aTerm a (s : ℤ) := by
    intro s hs
    have hsa : a ≤ (s : ℝ) := hlt_F1.le.trans (by exact_mod_cast hs)
    have hsq : a ^ 2 ≤ ((s : ℤ) : ℝ) ^ 2 := by push_cast; nlinarith
    rw [ShearBand.Series.aTerm_def]
    exact div_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
  have hneg_of_le : ∀ s : ℕ, s ≤ F → ShearBand.Series.aTerm a (s : ℤ) ≤ 0 := by
    intro s hs
    have hsa : (s : ℝ) ≤ a := (Nat.cast_le.mpr hs).trans hF_le
    have hsq : ((s : ℤ) : ℝ) ^ 2 ≤ a ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) s]
    rw [ShearBand.Series.aTerm_def]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (sq_nonneg _)
  have hsub_pos : ∑ s ∈ Finset.Icc 1 N, max 0 (ShearBand.Series.aTerm a (s : ℤ)) ≤
      ∑ s ∈ Finset.Icc (F + 1) K, ShearBand.Series.aTerm a (s : ℤ) := by
    calc ∑ s ∈ Finset.Icc 1 N, max 0 (ShearBand.Series.aTerm a (s : ℤ))
        = ∑ s ∈ (Finset.Icc 1 N).filter (F + 1 ≤ ·), ShearBand.Series.aTerm a (s : ℤ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs with hs
          · exact max_eq_right (hpos_of_gt s hs)
          · exact max_eq_left (hneg_of_le s (by omega))
      _ ≤ ∑ s ∈ Finset.Icc (F + 1) K, ShearBand.Series.aTerm a (s : ℤ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun s hs _ ↦ hpos_of_gt s (Finset.mem_Icc.mp hs).1)
          intro s hs; simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢; omega
  have hsplit_K : Finset.range (K + 1) = insert 0 (Finset.Icc 1 F ∪ Finset.Icc (F + 1) K) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj_0 : (0 : ℕ) ∉ Finset.Icc 1 F ∪ Finset.Icc (F + 1) K := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj_FK : Disjoint (Finset.Icc 1 F) (Finset.Icc (F + 1) K) := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hfull : HasSum (fun n : ℕ ↦ ShearBand.Series.aTerm a (n : ℤ))
      (((-Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2) + ShearBand.Series.aTerm a 0) / 2) := by
    have hnat := (ShearBand.Series.hasSum_int_sq_sub_div_sq_add_sq ha_pos).nat_add_neg
    have hnat' : HasSum (fun n : ℕ ↦ 2 * ShearBand.Series.aTerm a (n : ℤ))
        (-Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2 + ShearBand.Series.aTerm a 0) := by
      convert hnat using 1
      · ext n; simp only [ShearBand.Series.aTerm_def, Int.cast_neg, Int.cast_natCast, neg_sq]; ring
      · simp [ShearBand.Series.aTerm_def]
    exact (hnat'.div_const 2).congr_fun fun n ↦ by ring
  have hmono : ∀ M : ℕ, K + 1 ≤ M →
      ∑ n ∈ Finset.range (K + 1), ShearBand.Series.aTerm a (n : ℤ) ≤
        ∑ n ∈ Finset.range M, ShearBand.Series.aTerm a (n : ℤ) := fun M hM ↦ by
    rw [← Finset.sum_range_add_sum_Ico _ hM]
    have hnn : 0 ≤ ∑ n ∈ Finset.Ico (K + 1) M, ShearBand.Series.aTerm a (n : ℤ) :=
      Finset.sum_nonneg fun n hn ↦ hpos_of_gt n (by rw [Finset.mem_Ico] at hn; omega)
    linarith
  have hK_le := ge_of_tendsto hfull.tendsto_sum_nat (Filter.eventually_atTop.mpr ⟨K + 1, hmono⟩)
  have hterm_neg : -Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg Real.pi]) (sq_nonneg _)
  have hK_ub : ∑ n ∈ Finset.range (K + 1), ShearBand.Series.aTerm a (n : ℤ) ≤
      -(1 / (2 * a ^ 2)) := by
    rw [ShearBand.Series.aTerm_zero_right] at hK_le
    linarith [show (-(1 / a ^ 2) / 2 : ℝ) = -(1 / (2 * a ^ 2)) by ring]
  rw [hsplit_K, Finset.sum_insert hdisj_0, Finset.sum_union hdisj_FK, Nat.cast_zero,
    ShearBand.Series.aTerm_zero_right] at hK_ub
  have htail_le : ∑ s ∈ Finset.Icc (F + 1) K, ShearBand.Series.aTerm a (s : ℤ) ≤
      1 / (2 * a ^ 2) + ∑ s ∈ Finset.Icc 1 F, (-ShearBand.Series.aTerm a (s : ℤ)) := by
    have hneg_sum : -∑ s ∈ Finset.Icc 1 F, ShearBand.Series.aTerm a (s : ℤ) =
        ∑ s ∈ Finset.Icc 1 F, (-ShearBand.Series.aTerm a (s : ℤ)) := by
      rw [Finset.sum_neg_distrib]
    have hhalf : 1 / a ^ 2 - 1 / (2 * a ^ 2) = 1 / (2 * a ^ 2) := by ring
    linarith
  have hF_bound : ∑ s ∈ Finset.Icc 1 F, (-ShearBand.Series.aTerm a (s : ℤ)) ≤
      if a < 2 then 1 / 8 else 1 / a := by
    split_ifs with ha2
    · have hF1 : F = 1 := by
        have h1 : 1 ≤ F := Nat.le_floor ((Real.le_sqrt_of_sq_le (by norm_num)).trans ha)
        have h2 : F < 2 := Nat.floor_lt ha_pos.le |>.mpr ha2
        omega
      rw [hF1, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, ShearBand.Series.aTerm_def]
      have hsq3 : 3 ≤ a ^ 2 := by
        have h3 : (√3) ^ 2 ≤ a ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
        linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hnum : a ^ 2 - 1 ≤ (1 + a ^ 2) ^ 2 / 8 := by nlinarith [sq_nonneg (a ^ 2 - 3)]
      rw [← neg_div, neg_sub, div_le_iff₀ (by positivity)]
      linarith
    · have hterm_le : ∀ s ∈ Finset.Icc 1 F, -ShearBand.Series.aTerm a (s : ℤ) ≤ 1 / a ^ 2 := by
        intro s _
        rw [ShearBand.Series.aTerm_def, ← neg_div, neg_sub, div_le_div_iff₀ (by positivity) ha2_pos]
        nlinarith [sq_nonneg ((s : ℝ) * a), sq_nonneg (s : ℝ)]
      calc ∑ s ∈ Finset.Icc 1 F, (-ShearBand.Series.aTerm a (s : ℤ))
          ≤ ∑ _s ∈ Finset.Icc 1 F, (1 / a ^ 2) := Finset.sum_le_sum hterm_le
        _ = (F : ℝ) * (1 / a ^ 2) := by simp
        _ ≤ a * (1 / a ^ 2) := by gcongr
        _ = 1 / a := by field_simp [ha_pos.ne']
  linarith

private lemma sum_filter_Icc_neg_ge (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f S) (hf1 : ∀ j ∈ S, 1 ≤ f j) (N : ℕ) (hN : ∀ j ∈ S, f j ≤ N)
    (g : ℕ → ℝ) (hg : ∀ j ∈ S, -(1 / (8 * (f j : ℝ) ^ 2)) ≤ g j) :
    -(Real.pi ^ 2 / 48) ≤ ∑ j ∈ S, g j := by
  have h1 : -((1 / 8 : ℝ) * ∑ s ∈ S.image f, (1 : ℝ) / (s : ℝ) ^ 2) ≤ ∑ j ∈ S, g j := by
    rw [Finset.sum_image (fun x hx y hy h ↦ hf hx hy h), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    simpa [one_div, mul_comm, mul_assoc] using hg j hj
  have h2 : ∑ s ∈ S.image f, (1 : ℝ) / (s : ℝ) ^ 2 ≤
      ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc]; exact ⟨hf1 j hj, hN j hj⟩
  have h3 := sum_Icc_one_inv_sq_le N
  linarith

private lemma sum_filter_odd_neg_ge (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f S) (N : ℕ) (hN : ∀ j ∈ S, f j < N)
    (g : ℕ → ℝ) (hg : ∀ j ∈ S, -(1 / (8 * (2 * (f j : ℝ) + 1) ^ 2)) ≤ g j) :
    -(Real.pi ^ 2 / 64) ≤ ∑ j ∈ S, g j := by
  have h1 : -((1 / 8 : ℝ) * ∑ s ∈ S.image f, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2) ≤
      ∑ j ∈ S, g j := by
    rw [Finset.sum_image (fun x hx y hy h ↦ hf hx hy h), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    simpa [one_div, mul_comm, mul_assoc] using hg j hj
  have h2 : ∑ s ∈ S.image f, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 ≤
      ∑ s ∈ Finset.range N, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
    rw [Finset.mem_range]; exact hN j hj
  have h3 := sum_range_odd_inv_sq_le N
  linarith

/-- Component bounds for an even-offset (`d = 2t ≠ 0`) partial horizontal row. -/
theorem partial_even_row_bounds {k : ℕ} (m' t : ℤ) (ht : t ≠ 0) :
    let b' : ℝ := -(t : ℝ) * √3
    let X : ℝ := (1 / 8 : ℝ) * ∑ j ∈ Finset.range k,
      (-2 * ((m' : ℝ) - j) * b') / (((m' : ℝ) - j) ^ 2 + b' ^ 2) ^ 2
    let Y : ℝ := (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b' (m' - j)
    |X| ≤ √3 * Real.pi ^ 2 / 128 ∧
      Y ≤ (if 0 ≤ m' ∧ m' < (k : ℤ) then 0 else 1 / 20) ∧
      -(1 / 24 + Real.pi ^ 2 / 192) ≤ Y := by
  intro b' X Y
  have ht_abs : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast Int.one_le_abs ht
  have hs3 : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hb'_abs : √3 ≤ |b'| := by
    simp only [b', abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 3)]
    nlinarith [Real.sqrt_nonneg 3]
  have hb'_ge1 : 1 ≤ |b'| := hs3.trans hb'_abs
  have hb'_sq : 3 ≤ b' ^ 2 := by
    rw [← sq_abs b']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let g : ℤ → ℝ := fun s ↦ (-2 * (s : ℝ) * b') / ((s : ℝ) ^ 2 + b' ^ 2) ^ 2
  have hg_odd : ∀ s : ℤ, g (-s) = -g s := fun s ↦ by simp only [g, Int.cast_neg, neg_sq]; ring
  have hg_bound : ∀ s : ℕ, 1 ≤ s → |g (s : ℤ)| ≤ (3 * √3 / 8 : ℝ) * (1 / (s : ℝ) ^ 2) := by
    intro s hs
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    have habs : |g (s : ℤ)| = 2 * (s : ℝ) * |b'| / ((s : ℝ) ^ 2 + b' ^ 2) ^ 2 := by
      simp only [g, Int.cast_natCast, abs_div, abs_of_pos (by positivity :
        0 < ((s : ℝ) ^ 2 + b' ^ 2) ^ 2), abs_mul, abs_neg, abs_two, abs_of_pos hs_pos]
    rw [habs, show (3 * √3 / 8 : ℝ) * (1 / (s : ℝ) ^ 2) = 3 * √3 / (8 * (s : ℝ) ^ 2) by
      field_simp]
    exact ShearBand.Series.two_mul_abs_div_sq_add_sq_le hs_pos b'
  have hX : |X| ≤ √3 * Real.pi ^ 2 / 128 := by
    have hbase := abs_sum_odd_cancel_any (k := k) m' hg_odd (by positivity) hg_bound
    have hX_eq : X = (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, g (m' - j) :=
      congrArg ((1 / 8 : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ by simp [g])
    rw [hX_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    calc (1 / 8 : ℝ) * |∑ j ∈ Finset.range k, g (m' - j)|
        ≤ (1 / 8 : ℝ) * ((3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 6)) := by gcongr
      _ = √3 * Real.pi ^ 2 / 128 := by ring
  have hY_upper : Y ≤ (if 0 ≤ m' ∧ m' < (k : ℤ) then 0 else 1 / 20) := by
    split_ifs with hcond
    · rcases hcond with ⟨hm0, hmk⟩
      let m₀ : ℕ := m'.toNat
      have heq : ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b' (m' - j) =
          ∑ l ∈ Finset.Icc (-((k - 1 - m₀ : ℕ) : ℤ)) (m₀ : ℤ), ShearBand.Series.aTerm b' l :=
        Finset.sum_bij (fun j _ ↦ m' - j)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun l hl ↦ ⟨(m' - l).toNat, by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega,
            by rw [Finset.mem_Icc] at hl; omega⟩)
          (fun _ _ ↦ rfl)
      have hle0 := ShearBand.Series.sum_Icc_aTerm_nonpos_of_one_le_abs hb'_ge1 (k - 1 - m₀) m₀
      simp only [Y]; linarith [heq]
    · have hne0 : ∀ j ∈ Finset.range k, m' - (j : ℤ) ≠ 0 := fun j hj heq ↦ by
        rw [Finset.mem_range] at hj; exact hcond ⟨by omega, by omega⟩
      let N : ℕ := max (m'.natAbs + k) 1
      have hinj : ∀ j₁ ∈ Finset.range k, ∀ j₂ ∈ Finset.range k,
          (m' - (j₁ : ℤ)).natAbs = (m' - (j₂ : ℤ)).natAbs → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rw [Finset.mem_range] at hj₁ hj₂; rcases not_and_or.mp hcond with h1 | h2 <;> omega
      have hsum_abs : ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b' (m' - j) ≤
          ∑ s ∈ Finset.Icc 1 N, max 0 (ShearBand.Series.aTerm |b'| (s : ℤ)) := by
        calc ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b' (m' - j)
            ≤ ∑ j ∈ Finset.range k,
                max 0 (ShearBand.Series.aTerm |b'| (((m' - (j : ℤ)).natAbs : ℕ) : ℤ)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have heq_a : ShearBand.Series.aTerm b' (m' - j) =
                  ShearBand.Series.aTerm |b'| (((m' - (j : ℤ)).natAbs : ℕ) : ℤ) := by
                rw [← ShearBand.Series.aTerm_abs_left b']
                rcases le_or_gt 0 (m' - (j : ℤ)) with h0 | h0
                · congr 1; omega
                · rw [← ShearBand.Series.aTerm_neg_right |b'| (m' - j)]; congr 1; omega
              rw [heq_a]; exact le_max_right _ _
          _ = ∑ s ∈ ((Finset.range k).image (fun j : ℕ ↦ (m' - (j : ℤ)).natAbs) : Finset ℕ),
                max 0 (ShearBand.Series.aTerm |b'| (s : ℤ)) :=
              (Finset.sum_image (f := fun s : ℕ ↦ max 0 (ShearBand.Series.aTerm |b'| (s : ℤ)))
                hinj).symm
          _ ≤ ∑ s ∈ Finset.Icc 1 N, max 0 (ShearBand.Series.aTerm |b'| (s : ℤ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ le_max_left _ _)
              intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
              rw [Finset.mem_range] at hj; have hne := hne0 j (Finset.mem_range.mpr hj)
              rw [Finset.mem_Icc]; omega
      have htail := aTerm_pos_tail_even_le hb'_abs N
      have hnum : 1 / (2 * |b'| ^ 2) + (if |b'| < 2 then (1 / 8 : ℝ) else 1 / |b'|) ≤ 2 / 5 := by
        have hb'_sq2 : 3 ≤ |b'| ^ 2 := by nlinarith [sq_abs b']
        split_ifs with hb2
        · have h1 : 1 / (2 * |b'| ^ 2) ≤ 1 / 6 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        · have ht2 : (2 : ℝ) ≤ |(t : ℝ)| := by
            by_cases ht1 : |(t : ℝ)| = 1
            · exfalso
              have hs3_lt : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
              have heq_b : |b'| = √3 := by
                simp only [b', abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 3), ht1, one_mul]
              linarith
            · have h1' : (1 : ℤ) ≤ |t| := Int.one_le_abs ht
              have h2' : (2 : ℤ) ≤ |t| := by
                rcases eq_or_lt_of_le h1' with h_eq | h_gt
                · exfalso; apply ht1; exact_mod_cast h_eq.symm
                · omega
              exact_mod_cast h2'
          have hb2s : 2 * √3 ≤ |b'| := by
            simp only [b', abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 3)]
            nlinarith [Real.sqrt_nonneg 3]
          have h12 : 12 ≤ |b'| ^ 2 := by
            have : (2 * √3) ^ 2 ≤ |b'| ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
            have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            nlinarith
          have h1 : 1 / (2 * |b'| ^ 2) ≤ 1 / 24 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          have h1_b : 1 / |b'| ≤ 1 / (2 * √3) := one_div_le_one_div_of_le (by positivity) hb2s
          have hs3_gt : (1.7 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          have h_inv : 1 / (2 * √3) < (0.3 : ℝ) := by rw [div_lt_iff₀ (by positivity)]; linarith
          linarith
      simp only [Y]; linarith
  have hY_lower : -(1 / 24 + Real.pi ^ 2 / 192) ≤ Y := by
    have hterm_ge : ∀ l : ℤ, l ≠ 0 →
        -(1 / (8 * (l : ℝ) ^ 2)) ≤ ShearBand.Series.aTerm b' l := fun l hl ↦ by
      rw [ShearBand.Series.aTerm_def]
      exact ShearBand.Series.sq_sub_div_sq_add_sq_ge (Int.cast_ne_zero.mpr hl) b'
    let S_neg : Finset ℕ := (Finset.range k).filter (fun j : ℕ ↦ m' - (j : ℤ) < 0)
    let S_pos : Finset ℕ := (Finset.range k).filter (fun j : ℕ ↦ 0 < m' - (j : ℤ))
    let S_zero : Finset ℕ := (Finset.range k).filter (fun j : ℕ ↦ m' - (j : ℤ) = 0)
    have hsplit_s : Finset.range k = S_zero ∪ (S_neg ∪ S_pos) := by
      ext j; simp only [S_zero, S_neg, S_pos, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    have hd1 : Disjoint S_zero (S_neg ∪ S_pos) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [S_zero, S_neg, S_pos, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint S_neg S_pos := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [S_neg, S_pos, Finset.mem_filter] at h1 h2; omega
    have hz_ge : -(1 / 3 : ℝ) ≤ ∑ j ∈ S_zero, ShearBand.Series.aTerm b' (m' - j) := by
      by_cases hex : ∃ j : ℕ, j ∈ Finset.range k ∧ m' - (j : ℤ) = 0
      · rcases hex with ⟨j₀, hj₀, hmj⟩
        rw [Finset.mem_range] at hj₀
        have hS0 : S_zero = {j₀} := by
          ext j; simp only [S_zero, Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
          omega
        rw [hS0, Finset.sum_singleton, hmj, ShearBand.Series.aTerm_zero_right]
        have : 1 / b' ^ 2 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hb'_sq; linarith
      · have hS0 : S_zero = ∅ := by
          ext j; simp only [S_zero, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hj, hmj⟩; exact hex ⟨j, hj, hmj⟩
        rw [hS0, Finset.sum_empty]; norm_num
    let N : ℕ := m'.natAbs + k + 1
    have hneg_ge : -(Real.pi ^ 2 / 48) ≤ ∑ j ∈ S_neg, ShearBand.Series.aTerm b' (m' - j) := by
      refine sum_filter_Icc_neg_ge S_neg (fun j : ℕ ↦ ((j : ℤ) - m').toNat) ?_ ?_ N ?_
        (fun j ↦ ShearBand.Series.aTerm b' (m' - j)) ?_
      · intro x hx y hy h
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        dsimp only at h; omega
      · intro j hj; simp only [S_neg, Finset.mem_filter, Finset.mem_range] at hj; omega
      · intro j hj; simp only [S_neg, Finset.mem_filter, Finset.mem_range] at hj; omega
      · intro j hj; simp only [S_neg, Finset.mem_filter] at hj
        have hcast : ((((j : ℤ) - m').toNat : ℕ) : ℝ) = -((m' - (j : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (((j : ℤ) - m').toNat : ℤ) = -(m' - j))
        rw [hcast, neg_sq]
        exact hterm_ge (m' - j) (by omega)
    have hpos_ge : -(Real.pi ^ 2 / 48) ≤ ∑ j ∈ S_pos, ShearBand.Series.aTerm b' (m' - j) := by
      refine sum_filter_Icc_neg_ge S_pos (fun j : ℕ ↦ (m' - (j : ℤ)).toNat) ?_ ?_ N ?_
        (fun j ↦ ShearBand.Series.aTerm b' (m' - j)) ?_
      · intro x hx y hy h
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        dsimp only at h; omega
      · intro j hj; simp only [S_pos, Finset.mem_filter, Finset.mem_range] at hj; omega
      · intro j hj; simp only [S_pos, Finset.mem_filter, Finset.mem_range] at hj; omega
      · intro j hj; simp only [S_pos, Finset.mem_filter] at hj
        have hcast : (((m' - (j : ℤ)).toNat : ℕ) : ℝ) = ((m' - (j : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega : ((m' - (j : ℤ)).toNat : ℤ) = m' - j)
        rw [hcast]
        exact hterm_ge (m' - j) (by omega)
    simp only [Y]; rw [hsplit_s, Finset.sum_union hd1, Finset.sum_union hd2]; linarith
  exact ⟨hX, hY_upper, hY_lower⟩

private lemma aTerm_pos_tail_odd_le {d : ℕ} (hd : Odd d) (M : ℕ) :
    let a : ℝ := (d : ℝ) * √3
    ∑ s ∈ Finset.Ico 1 M, max 0 (ShearBand.Series.aTerm a (2 * (s : ℤ) + 1)) ≤
      ShearBand.Series.triBandKernel d + 1 / 8 := by
  intro a
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have ha_ge : √3 ≤ a := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    nlinarith [Real.sqrt_nonneg 3]
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) ha_ge
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  let F : ℕ := Nat.floor ((a + 1) / 2)
  let K : ℕ := max M F
  have hF_ge1 : 1 ≤ F := Nat.le_floor (by
    have hs3 : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num); linarith)
  have hpos_of_ge : ∀ s : ℕ, F ≤ s → 0 ≤ ShearBand.Series.aTerm a (2 * (s : ℤ) + 1) := by
    intro s hs
    have hlt : (a + 1) / 2 < (F : ℝ) + 1 := Nat.lt_floor_add_one _
    have hs_ge : a ≤ 2 * (s : ℝ) + 1 := by
      have : (F : ℝ) ≤ s := Nat.cast_le.mpr hs
      linarith
    have hsq : a ^ 2 ≤ ((2 * (s : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by push_cast; nlinarith
    rw [ShearBand.Series.aTerm_def]
    exact div_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
  have hneg_of_lt : ∀ s : ℕ, s < F → ShearBand.Series.aTerm a (2 * (s : ℤ) + 1) ≤ 0 := by
    intro s hs
    have hle : (F : ℝ) ≤ (a + 1) / 2 := Nat.floor_le (by positivity)
    have hs_le : 2 * (s : ℝ) + 1 ≤ a := by
      have : (s : ℝ) + 1 ≤ F := by exact_mod_cast hs
      linarith
    have hsq : ((2 * (s : ℤ) + 1 : ℤ) : ℝ) ^ 2 ≤ a ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) s]
    rw [ShearBand.Series.aTerm_def]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (sq_nonneg _)
  have hsub_pos : ∑ s ∈ Finset.Ico 1 M, max 0 (ShearBand.Series.aTerm a (2 * (s : ℤ) + 1)) ≤
      ∑ s ∈ Finset.Ico F K, ShearBand.Series.aTerm a (2 * (s : ℤ) + 1) := by
    calc ∑ s ∈ Finset.Ico 1 M, max 0 (ShearBand.Series.aTerm a (2 * (s : ℤ) + 1))
        = ∑ s ∈ (Finset.Ico 1 M).filter (F ≤ ·), ShearBand.Series.aTerm a (2 * (s : ℤ) + 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs with hs
          · exact max_eq_right (hpos_of_ge s hs)
          · exact max_eq_left (hneg_of_lt s (by omega))
      _ ≤ ∑ s ∈ Finset.Ico F K, ShearBand.Series.aTerm a (2 * (s : ℤ) + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun s hs _ ↦ hpos_of_ge s (Finset.mem_Ico.mp hs).1)
          intro s hs; simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢; omega
  have hfull : HasSum (fun n : ℕ ↦ ShearBand.Series.aTerm a (2 * (n : ℤ) + 1))
      (ShearBand.Series.triBandKernel d) := by
    have hZ := (ShearBand.Series.hasSum_int_odd_sq_sub_div_sq_add_sq ha_pos).nat_add_neg_add_one
    have hZ' : HasSum (fun n : ℕ ↦ 2 * ShearBand.Series.aTerm a (2 * (n : ℤ) + 1))
        (Real.pi ^ 2 / (4 * Real.cosh (Real.pi * a / 2) ^ 2)) := by
      refine hZ.congr_fun fun n ↦ ?_
      simp only [ShearBand.Series.aTerm_def]; push_cast; ring
    have hdiv := (hZ'.div_const 2).congr_fun fun n ↦ by ring
    convert hdiv using 1
    rw [ShearBand.Series.triBandKernel_odd hd]
    have ha_eq : Real.pi * a / 2 = Real.pi * (d : ℝ) * √3 / 2 := by simp [a]; ring
    rw [ha_eq]; field_simp; ring
  have hmono : ∀ N : ℕ, K ≤ N →
      ∑ n ∈ Finset.range K, ShearBand.Series.aTerm a (2 * (n : ℤ) + 1) ≤
        ∑ n ∈ Finset.range N, ShearBand.Series.aTerm a (2 * (n : ℤ) + 1) := fun N hN ↦ by
    rw [← Finset.sum_range_add_sum_Ico _ hN]
    have hnn : 0 ≤ ∑ n ∈ Finset.Ico K N, ShearBand.Series.aTerm a (2 * (n : ℤ) + 1) :=
      Finset.sum_nonneg fun n hn ↦ hpos_of_ge n (by rw [Finset.mem_Ico] at hn; omega)
    linarith
  have hK_ub := ge_of_tendsto hfull.tendsto_sum_nat (Filter.eventually_atTop.mpr ⟨K, hmono⟩)
  rw [← Finset.sum_range_add_sum_Ico _ (le_max_right M F : F ≤ K)] at hK_ub
  have hF_bound : ∑ s ∈ Finset.range F, (-ShearBand.Series.aTerm a (2 * (s : ℤ) + 1)) ≤ 1 / 8 := by
    by_cases hd1 : d = 1
    · subst hd1
      have ha_s3 : a = √3 := by simp [a]
      have hF1 : F = 1 := by
        have h1 : ((1 : ℕ) : ℝ) ≤ (√3 + 1) / 2 := by
          have := Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 3); norm_num; linarith
        have h2 : (√3 + 1) / 2 < 2 := by
          have : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
        have hf_lt : F < 2 := Nat.floor_lt (by positivity) |>.mpr (ha_s3 ▸ h2)
        have hf_ge : 1 ≤ F := Nat.le_floor (ha_s3 ▸ h1)
        omega
      rw [hF1, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ha_s3,
        ShearBand.Series.aTerm_def]
      norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · have hd3 : 3 ≤ d := by rcases hd with ⟨t, rfl⟩; omega
      have ha3 : 3 * √3 ≤ a := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        nlinarith [Real.sqrt_nonneg 3]
      have ha5 : 5 < a := by
        have h25 : (25 : ℝ) < (3 * √3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hsq : (3 * √3) ^ 2 ≤ a ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
        nlinarith
      have hterm_le : ∀ s ∈ Finset.range F,
          -ShearBand.Series.aTerm a (2 * (s : ℤ) + 1) ≤ 1 / a ^ 2 := fun s _ ↦ by
        rw [ShearBand.Series.aTerm_def, ← neg_div, neg_sub, div_le_div_iff₀ (by positivity) ha2_pos]
        nlinarith [sq_nonneg ((2 * (s : ℝ) + 1) * a), sq_nonneg (2 * (s : ℝ) + 1)]
      have hF_le : (F : ℝ) ≤ (a + 1) / 2 := Nat.floor_le (by positivity)
      calc ∑ s ∈ Finset.range F, (-ShearBand.Series.aTerm a (2 * (s : ℤ) + 1))
          ≤ ∑ _s ∈ Finset.range F, (1 / a ^ 2) := Finset.sum_le_sum hterm_le
        _ = (F : ℝ) * (1 / a ^ 2) := by simp
        _ ≤ ((a + 1) / 2) * (1 / a ^ 2) := by gcongr
        _ ≤ 1 / 8 := by
            rw [show ((a + 1) / 2) * (1 / a ^ 2) = (a + 1) / (2 * a ^ 2) by ring,
              div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
  rw [Finset.sum_neg_distrib] at hF_bound
  linarith

/-- Component bounds for an odd-offset (`d` odd) partial horizontal row. -/
theorem partial_odd_row_bounds {k : ℕ} (hk : 1 ≤ k) (m' d : ℤ) (hd : Odd d.natAbs) :
    let b : ℝ := -(d : ℝ) * √3
    let X : ℝ := (1 / 2 : ℝ) * ∑ j ∈ Finset.range k,
      (-2 * (2 * ((m' : ℝ) - j) - 1) * b) / ((2 * ((m' : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2
    let Y : ℝ := (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b (2 * (m' - j) - 1)
    ((0 ≤ m' ∧ m' ≤ (k : ℤ)) →
      |X| ≤ 3 * √3 * Real.pi ^ 2 / 128 ∧ Y ≤ ShearBand.Series.triBandKernel d.natAbs) ∧
    (¬ (0 ≤ m' ∧ m' ≤ (k : ℤ)) →
      |X| ≤ (3 * √3 / 16) * (Real.pi ^ 2 / 8 - 1) ∧
        Y ≤ ShearBand.Series.triBandKernel d.natAbs + 1 / 16) ∧
    -(Real.pi ^ 2 / 32) ≤ Y := by
  intro b X Y
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hd
  have hs3 : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hb_abs_eq : |b| = (d.natAbs : ℝ) * √3 := by
    have hda : |(d : ℝ)| = (d.natAbs : ℝ) := by
      rcases le_or_gt 0 d with hd0 | hd0
      · rw [abs_of_nonneg (by exact_mod_cast hd0), ← Int.cast_natCast d.natAbs,
          Int.natAbs_of_nonneg hd0]
      · rw [abs_of_neg (by exact_mod_cast hd0), ← Int.cast_natCast d.natAbs,
          Int.ofNat_natAbs_of_nonpos hd0.le, Int.cast_neg]
    simp only [b, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 3), hda]
  have hb_ge1 : 1 ≤ |b| := by
    have : (1 : ℝ) ≤ d.natAbs := by
      exact_mod_cast Nat.pos_of_ne_zero (by intro h; apply hd_ne; omega)
    rw [hb_abs_eq]; nlinarith [Real.sqrt_nonneg 3]
  let g : ℕ → ℝ := fun s ↦ (-2 * (2 * (s : ℝ) + 1) * b) / ((2 * (s : ℝ) + 1) ^ 2 + b ^ 2) ^ 2
  have hg_bound : ∀ s : ℕ, |g s| ≤ (3 * √3 / 8 : ℝ) * (1 / (2 * (s : ℝ) + 1) ^ 2) := by
    intro s
    have hs_pos : (0 : ℝ) < 2 * (s : ℝ) + 1 := by positivity
    have habs : |g s| = 2 * (2 * (s : ℝ) + 1) * |b| / ((2 * (s : ℝ) + 1) ^ 2 + b ^ 2) ^ 2 := by
      simp only [g, abs_div, abs_of_pos (by positivity :
        0 < ((2 * (s : ℝ) + 1) ^ 2 + b ^ 2) ^ 2), abs_mul, abs_neg, abs_two, abs_of_pos hs_pos]
    rw [habs, show (3 * √3 / 8 : ℝ) * (1 / (2 * (s : ℝ) + 1) ^ 2) =
        3 * √3 / (8 * (2 * (s : ℝ) + 1) ^ 2) by field_simp]
    exact ShearBand.Series.two_mul_abs_div_sq_add_sq_le hs_pos b
  have hY_lower : -(Real.pi ^ 2 / 32) ≤ Y := by
    let S_neg : Finset ℕ := (Finset.range k).filter (fun j : ℕ ↦ m' - (j : ℤ) ≤ 0)
    let S_pos : Finset ℕ := (Finset.range k).filter (fun j : ℕ ↦ 0 < m' - (j : ℤ))
    have hsplit : Finset.range k = S_neg ∪ S_pos := by
      ext j; simp only [S_neg, S_pos, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hdisj : Disjoint S_neg S_pos := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [S_neg, S_pos, Finset.mem_filter] at h1 h2; omega
    have hterm_ge : ∀ l : ℤ, -(1 / (8 * (2 * (l : ℝ) - 1) ^ 2)) ≤
        ShearBand.Series.aTerm b (2 * l - 1) := fun l ↦ by
      have hne : (2 * (l : ℝ) - 1) ≠ 0 := by
        have h1 : 2 * l - 1 ≠ 0 := by omega
        exact_mod_cast h1
      rw [ShearBand.Series.aTerm_def]
      exact_mod_cast ShearBand.Series.sq_sub_div_sq_add_sq_ge hne b
    let N : ℕ := m'.natAbs + k + 1
    have hneg_ge : -(Real.pi ^ 2 / 64) ≤
        ∑ j ∈ S_neg, ShearBand.Series.aTerm b (2 * (m' - j) - 1) := by
      refine sum_filter_odd_neg_ge S_neg (fun j : ℕ ↦ ((j : ℤ) - m').toNat) ?_ N ?_
        (fun j ↦ ShearBand.Series.aTerm b (2 * (m' - j) - 1)) ?_
      · intro x hx y hy h
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at h; omega
      · intro j hj; simp only [S_neg, Finset.mem_filter, Finset.mem_range] at hj; omega
      · intro j hj; simp only [S_neg, Finset.mem_filter] at hj
        have hcast : ((((j : ℤ) - m').toNat : ℕ) : ℝ) = ((j : ℝ) - m') := by
          exact_mod_cast (by omega : (((j : ℤ) - m').toNat : ℤ) = (j : ℤ) - m')
        rw [hcast]
        have h1 := hterm_ge (m' - j)
        have hlin : (2 * ((m' - (j : ℤ) : ℤ) : ℝ) - 1) ^ 2 = (2 * ((j : ℝ) - m') + 1) ^ 2 := by
          push_cast; ring
        rw [hlin] at h1
        exact h1
    have hpos_ge : -(Real.pi ^ 2 / 64) ≤
        ∑ j ∈ S_pos, ShearBand.Series.aTerm b (2 * (m' - j) - 1) := by
      refine sum_filter_odd_neg_ge S_pos (fun j : ℕ ↦ (m' - (j : ℤ) - 1).toNat) ?_ N ?_
        (fun j ↦ ShearBand.Series.aTerm b (2 * (m' - j) - 1)) ?_
      · intro x hx y hy h
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at h; omega
      · intro j hj; simp only [S_pos, Finset.mem_filter, Finset.mem_range] at hj; omega
      · intro j hj; simp only [S_pos, Finset.mem_filter] at hj
        have hcast : (((m' - (j : ℤ) - 1).toNat : ℕ) : ℝ) = m' - (j : ℝ) - 1 := by
          exact_mod_cast (by omega : ((m' - (j : ℤ) - 1).toNat : ℤ) = m' - j - 1)
        rw [hcast]
        have h1 := hterm_ge (m' - j)
        have hlin : (2 * ((m' - (j : ℤ) : ℤ) : ℝ) - 1) ^ 2 =
            (2 * (m' - (j : ℝ) - 1) + 1) ^ 2 := by
          push_cast; ring
        rw [hlin] at h1
        exact h1
    simp only [Y]; rw [hsplit, Finset.sum_union hdisj]
    have hpi_sq : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
    linarith
  refine ⟨?_, ?_, hY_lower⟩
  · rintro ⟨hm0, hmk⟩
    let m₀ : ℕ := m'.toNat
    have hm₀_eq : (m₀ : ℤ) = m' := Int.toNat_of_nonneg hm0
    have hm₀_real : (m₀ : ℝ) = (m' : ℝ) := by exact_mod_cast hm₀_eq
    have hm₀_le : m₀ ≤ k := by omega
    have hsplit : Finset.range k = Finset.range m₀ ∪ Finset.Ico m₀ k := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m₀) (Finset.Ico m₀ k) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hX1 : ∑ j ∈ Finset.range m₀,
          (-2 * (2 * ((m' : ℝ) - j) - 1) * b) / ((2 * ((m' : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2 =
        ∑ s ∈ Finset.range m₀, g s :=
      Finset.sum_bij (fun j _ ↦ m₀ - 1 - j)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun s hs ↦ ⟨m₀ - 1 - s, by simp only [Finset.mem_range] at hs ⊢; omega,
          by simp only [Finset.mem_range] at hs; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_range] at hj
          have hcast : ((m₀ - 1 - j : ℕ) : ℝ) = (m' : ℝ) - 1 - j := by
            rw [Nat.cast_sub (by omega : j ≤ m₀ - 1), Nat.cast_sub (by omega : 1 ≤ m₀),
              Nat.cast_one, hm₀_real]
          simp only [g, hcast]; congr 1 <;> ring)
    have hX2 : ∑ j ∈ Finset.Ico m₀ k,
          (-2 * (2 * ((m' : ℝ) - j) - 1) * b) / ((2 * ((m' : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2 =
        -∑ s ∈ Finset.range (k - m₀), g s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ j - m₀)
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun s hs ↦ ⟨m₀ + s, by simp only [Finset.mem_range, Finset.mem_Ico] at hs ⊢; omega,
          by simp only [Finset.mem_range] at hs; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_Ico] at hj; dsimp only [g]
          rw [Nat.cast_sub hj.1, hm₀_real]
          have h1 : 2 * ((m' : ℝ) - j) - 1 = -(2 * ((j : ℝ) - m') + 1) := by ring
          rw [h1, neg_sq]; ring)
    have hX_split : ∑ j ∈ Finset.range k,
          (-2 * (2 * ((m' : ℝ) - j) - 1) * b) / ((2 * ((m' : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2 =
        ∑ s ∈ Finset.range m₀, g s - ∑ s ∈ Finset.range (k - m₀), g s := by
      rw [hsplit, Finset.sum_union hdisj, hX1, hX2, sub_eq_add_neg]
    have hcancel : |∑ s ∈ Finset.range m₀, g s - ∑ s ∈ Finset.range (k - m₀), g s| ≤
        ∑ s ∈ Finset.range (max m₀ (k - m₀)), |g s| := by
      rcases le_or_gt m₀ (k - m₀) with hmk' | hmk'
      · have hsub : ∑ s ∈ Finset.range m₀, g s - ∑ s ∈ Finset.range (k - m₀), g s =
            -∑ s ∈ Finset.Ico m₀ (k - m₀), g s := by
          have hI : Finset.range (k - m₀) = Finset.range m₀ ∪ Finset.Ico m₀ (k - m₀) := by
            ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hD : Disjoint (Finset.range m₀) (Finset.Ico m₀ (k - m₀)) := by
            rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hI, Finset.sum_union hD]; ring
        rw [hsub, abs_neg]
        calc |∑ s ∈ Finset.Ico m₀ (k - m₀), g s|
            ≤ ∑ s ∈ Finset.Ico m₀ (k - m₀), |g s| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range (max m₀ (k - m₀)), |g s| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
              intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
      · have hsub : ∑ s ∈ Finset.range m₀, g s - ∑ s ∈ Finset.range (k - m₀), g s =
            ∑ s ∈ Finset.Ico (k - m₀) m₀, g s := by
          have hI : Finset.range m₀ = Finset.range (k - m₀) ∪ Finset.Ico (k - m₀) m₀ := by
            ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hD : Disjoint (Finset.range (k - m₀)) (Finset.Ico (k - m₀) m₀) := by
            rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hI, Finset.sum_union hD]; ring
        rw [hsub]
        calc |∑ s ∈ Finset.Ico (k - m₀) m₀, g s|
            ≤ ∑ s ∈ Finset.Ico (k - m₀) m₀, |g s| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range (max m₀ (k - m₀)), |g s| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
              intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
    have hX_le : |X| ≤ 3 * √3 * Real.pi ^ 2 / 128 := by
      simp only [X]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hX_split]
      calc (1 / 2 : ℝ) * |∑ s ∈ Finset.range m₀, g s - ∑ s ∈ Finset.range (k - m₀), g s|
          ≤ (1 / 2 : ℝ) * ∑ s ∈ Finset.range (max m₀ (k - m₀)), |g s| := by gcongr
        _ ≤ (1 / 2 : ℝ) * ∑ s ∈ Finset.range (max m₀ (k - m₀)),
              (3 * √3 / 8 : ℝ) * (1 / (2 * (s : ℝ) + 1) ^ 2) := by
            gcongr; exact hg_bound _
        _ = (3 * √3 / 16 : ℝ) * ∑ s ∈ Finset.range (max m₀ (k - m₀)),
              (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum]; ring
        _ ≤ (3 * √3 / 16 : ℝ) * (Real.pi ^ 2 / 8) := by
            gcongr; exact sum_range_odd_inv_sq_le _
        _ = 3 * √3 * Real.pi ^ 2 / 128 := by ring
    have hY_le : Y ≤ ShearBand.Series.triBandKernel d.natAbs := by
      have hcosh : Real.cosh (Real.pi * b / 2) ^ 2 =
          Real.cosh (Real.pi * (d.natAbs : ℝ) * √3 / 2) ^ 2 := by
        rw [← Real.cosh_abs (Real.pi * b / 2), abs_div, abs_mul, abs_of_pos Real.pi_pos,
          abs_of_pos (two_pos : (0 : ℝ) < 2), hb_abs_eq,
          ← Real.cosh_abs (Real.pi * (d.natAbs : ℝ) * √3 / 2), abs_of_nonneg (by positivity)]
        congr 2; ring
      have hhalf : (1 / 2 : ℝ) * (Real.pi ^ 2 / (4 * Real.cosh (Real.pi * b / 2) ^ 2)) =
          Real.pi ^ 2 / (8 * Real.cosh (Real.pi * b / 2) ^ 2) := by ring
      have hsum_bd : ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b (2 * (m' - j) - 1) ≤
          Real.pi ^ 2 / (4 * Real.cosh (Real.pi * b / 2) ^ 2) := by
        rcases eq_or_lt_of_le hm₀_le with hm₀_eq_k | hm₀_lt
        · have heq_Icc : ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b (2 * (m' - j) - 1) =
              ∑ l ∈ Finset.Icc (1 : ℤ) (k : ℤ), ShearBand.Series.aTerm b (2 * l - 1) :=
            Finset.sum_bij (fun j _ ↦ m' - j)
              (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
              (fun _ _ _ _ h ↦ by omega)
              (fun l hl ↦ ⟨(m' - l).toNat,
                by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega,
                by rw [Finset.mem_Icc] at hl; omega⟩)
              (fun _ _ ↦ rfl)
          have h1 := ShearBand.Series.sum_Icc_one_aTerm_two_mul_sub_one_le hb_ge1 k
          have hpi_nn : 0 ≤ Real.pi ^ 2 / (8 * Real.cosh (Real.pi * b / 2) ^ 2) := by positivity
          linarith
        · have heq_Icc : ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b (2 * (m' - j) - 1) =
              ∑ l ∈ Finset.Icc (-((k - 1 - m₀ : ℕ) : ℤ)) (m₀ : ℤ),
                ShearBand.Series.aTerm b (2 * l - 1) :=
            Finset.sum_bij (fun j _ ↦ m' - j)
              (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
              (fun _ _ _ _ h ↦ by omega)
              (fun l hl ↦ ⟨(m' - l).toNat,
                by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega,
                by rw [Finset.mem_Icc] at hl; omega⟩)
              (fun _ _ ↦ rfl)
          exact heq_Icc ▸ ShearBand.Series.sum_Icc_aTerm_two_mul_sub_one_le hb_ge1 (k - 1 - m₀) m₀
      rw [ShearBand.Series.triBandKernel_odd hd, ← hcosh]
      simp only [Y]; linarith
    exact ⟨hX_le, hY_le⟩
  · intro hnot
    have hgt1 : m' < 0 ∨ (k : ℤ) < m' := by omega
    have hsum_Ico_odd : ∀ u M : ℕ, 1 ≤ u → u + k ≤ M →
        ∑ s ∈ Finset.range k, |g (u + s)| ≤ (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 8 - 1) := by
      intro u M hu hM
      have h_img : ∑ s ∈ Finset.range k, |g (u + s)| =
          ∑ s ∈ (Finset.range k).image (fun j ↦ u + j), |g s| :=
        (Finset.sum_image (f := fun s : ℕ ↦ |g s|) (fun _ _ _ _ h ↦ by omega)).symm
      calc ∑ s ∈ Finset.range k, |g (u + s)|
          = ∑ s ∈ (Finset.range k).image (fun j ↦ u + j), |g s| := h_img
        _ ≤ ∑ s ∈ Finset.Ico 1 M, |g s| := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
            intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
            rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        _ ≤ ∑ s ∈ Finset.Ico 1 M, (3 * √3 / 8 : ℝ) * (1 / (2 * (s : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum fun s _ ↦ hg_bound s
        _ = (3 * √3 / 8 : ℝ) * ∑ s ∈ Finset.Ico 1 M, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 8 - 1) := by
            gcongr; exact sum_Ico_one_odd_inv_sq_le M
    have hX_le : |X| ≤ (3 * √3 / 16) * (Real.pi ^ 2 / 8 - 1) := by
      rcases hgt1 with hm_neg | hm_gt
      · let u : ℕ := (-m').natAbs
        have hsum_le : |∑ j ∈ Finset.range k,
              (-2 * (2 * ((m' : ℝ) - j) - 1) * b) /
                ((2 * ((m' : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2| ≤
            (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 8 - 1) := by
          calc |∑ j ∈ Finset.range k,
                (-2 * (2 * ((m' : ℝ) - j) - 1) * b) /
                  ((2 * ((m' : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2|
              ≤ ∑ j ∈ Finset.range k, |g (u + j)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                have hlin : 2 * ((m' : ℝ) - j) - 1 = -(2 * ((u + j : ℕ) : ℝ) + 1) := by
                  exact_mod_cast (by omega : 2 * (m' - j) - 1 = -(2 * ((u + j : ℕ) : ℤ) + 1))
                simp only [g, hlin, neg_sq, abs_div, abs_mul, abs_neg]; exact le_rfl
            _ ≤ (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 8 - 1) :=
                hsum_Ico_odd u (u + k) (by omega) le_rfl
        simp only [X]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · let u : ℕ := (m' - (k : ℤ)).natAbs
        have hsum_le : |∑ j ∈ Finset.range k,
              (-2 * (2 * ((m' : ℝ) - j) - 1) * b) /
                ((2 * ((m' : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2| ≤
            (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 8 - 1) := by
          calc |∑ j ∈ Finset.range k,
                (-2 * (2 * ((m' : ℝ) - j) - 1) * b) /
                  ((2 * ((m' : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2|
              ≤ ∑ j ∈ Finset.range k, |g (u + (k - 1 - j))| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
                rw [Finset.mem_range] at hj
                have hlin : 2 * ((m' : ℝ) - j) - 1 = 2 * ((u + (k - 1 - j) : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (by omega : 2 * (m' - j) - 1 =
                    2 * ((u + (k - 1 - j) : ℕ) : ℤ) + 1)
                simp only [g, hlin]; exact le_rfl
            _ = ∑ j ∈ Finset.range k, |g (u + j)| := by
                rw [← Finset.sum_range_reflect (fun j ↦ |g (u + j)|) k]
            _ ≤ (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 8 - 1) :=
                hsum_Ico_odd u (u + k) (by omega) le_rfl
        simp only [X]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have hY_le : Y ≤ ShearBand.Series.triBandKernel d.natAbs + 1 / 16 := by
      let M : ℕ := m'.natAbs + k + 2
      have hsum_sub : ∀ u : ℕ, 1 ≤ u → u + k ≤ M →
          ∑ j ∈ Finset.range k, max 0 (ShearBand.Series.aTerm |b| (2 * ((u + j : ℕ) : ℤ) + 1)) ≤
            ∑ s ∈ Finset.Ico 1 M, max 0 (ShearBand.Series.aTerm |b| (2 * (s : ℤ) + 1)) := by
        intro u hu hM
        have h_img : ∑ j ∈ Finset.range k,
              max 0 (ShearBand.Series.aTerm |b| (2 * ((u + j : ℕ) : ℤ) + 1)) =
            ∑ s ∈ (Finset.range k).image (fun j ↦ u + j),
              max 0 (ShearBand.Series.aTerm |b| (2 * (s : ℤ) + 1)) :=
          (Finset.sum_image (f := fun s : ℕ ↦
              max 0 (ShearBand.Series.aTerm |b| (2 * (s : ℤ) + 1)))
            (fun _ _ _ _ h ↦ by omega)).symm
        rw [h_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ le_max_left _ _)
        intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      have hsum_pos : ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b (2 * (m' - j) - 1) ≤
          ∑ s ∈ Finset.Ico 1 M, max 0 (ShearBand.Series.aTerm |b| (2 * (s : ℤ) + 1)) := by
        rcases hgt1 with hm_neg | hm_gt
        · let u : ℕ := (-m').natAbs
          calc ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b (2 * (m' - j) - 1)
              ≤ ∑ j ∈ Finset.range k,
                  max 0 (ShearBand.Series.aTerm |b| (2 * ((u + j : ℕ) : ℤ) + 1)) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [← ShearBand.Series.aTerm_abs_left b,
                  show 2 * (m' - (j : ℤ)) - 1 = -(2 * ((u + j : ℕ) : ℤ) + 1) by omega,
                  ShearBand.Series.aTerm_neg_right]
                exact le_max_right _ _
            _ ≤ ∑ s ∈ Finset.Ico 1 M, max 0 (ShearBand.Series.aTerm |b| (2 * (s : ℤ) + 1)) :=
                hsum_sub u (by omega) (by omega)
        · let u : ℕ := (m' - (k : ℤ)).natAbs
          calc ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b (2 * (m' - j) - 1)
              ≤ ∑ j ∈ Finset.range k,
                  max 0 (ShearBand.Series.aTerm |b| (2 * ((u + (k - 1 - j) : ℕ) : ℤ) + 1)) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                rw [← ShearBand.Series.aTerm_abs_left b,
                  show 2 * (m' - (j : ℤ)) - 1 = 2 * ((u + (k - 1 - j) : ℕ) : ℤ) + 1 by omega]
                exact le_max_right _ _
            _ = ∑ j ∈ Finset.range k,
                  max 0 (ShearBand.Series.aTerm |b| (2 * ((u + j : ℕ) : ℤ) + 1)) := by
                rw [← Finset.sum_range_reflect
                  (fun j ↦ max 0 (ShearBand.Series.aTerm |b| (2 * ((u + j : ℕ) : ℤ) + 1))) k]
            _ ≤ ∑ s ∈ Finset.Ico 1 M, max 0 (ShearBand.Series.aTerm |b| (2 * (s : ℤ) + 1)) :=
                hsum_sub u (by omega) (by omega)
      have htail := aTerm_pos_tail_odd_le hd M
      have htri_nn : 0 ≤ ShearBand.Series.triBandKernel d.natAbs :=
        (ShearBand.Series.triBandKernel_pos_of_odd hd).le
      rw [← hb_abs_eq] at htail
      simp only [Y]; linarith
    exact ⟨hX_le, hY_le⟩

end Papers.arxiv_2609_37584.ShearBand.FullSpace

end
