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
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import Papers.arxiv_2609_37584.FullSpaceRotation
public import Papers.arxiv_2609_37584.FullSpaceRowSeries
public import Papers.arxiv_2609_37584.FullSpaceSetup

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2609_37584.AppendixSeries
import Papers.arxiv_2609_37584.FullSpaceBandEstimates
import Papers.arxiv_2609_37584.FullSpacePartialBand
import Papers.arxiv_2609_37584.FullSpaceTriEstimates

/-!
# Non-Thickening on the Square Lattice and Thickening of Shear Bands on the Triangular Lattice

This module formalizes Proposition 4.4 (`\label{prop:no_fattening_quad_lattice}`) and
Theorem 4.5 (`\label{thm:thickening_bands}`) from Section 4.2 of Olbermann and Schönberger,
*Formation of shear bands through discrete localized plastic increments* (`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.FullSpace.no_fattening_quad_lattice`: Proposition 4.4 — starting from a full
  horizontal shear band `fullRowAE x₀ e₂ γ₀ δ` on `squareLattice`, zero is the unique
  minimizer and `fullSpaceAcalLoc squareLattice μ σ_c γ γ₀ δ k p = {p}` for all `k ≥ 1`.
- `ShearBand.FullSpace.thickening_bands_triLattice`: Theorem 4.5 — starting from `ℓ ≥ 1`
  adjacent horizontal shear bands `bandRowsAE x₀ e₂ γ₀ δ ℓ` on `triLattice`, every `k`-step
  permissible cascade forms a partial shear band of length `k` on row `-1` or row `ℓ`.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, Section 4.2):

- `\label{prop:no_fattening_quad_lattice}`: `no_fattening_quad_lattice`.
- `\label{thm:thickening_bands}`: `thickening_bands_triLattice`.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-! ### Proposition 4.4: Non-thickening on the square lattice -/

private lemma fullSpaceStressLoc_fullRow_unit_square (μ γ γ₀ : ℝ) (m n : ℤ) :
    fullSpaceStressLoc squareLattice μ γ 1 (fullRowField 0 e₂ γ₀ 1)
        (latticePt squareLattice m n) =
      (μ * (γ - γ₀ * (if n = 0 then 1 / 2 - Real.pi ^ 2 / 24
        else Real.pi ^ 2 / (8 * Real.sinh (Real.pi * n) ^ 2)))) • e₂ := by
  have h1s : ∀ m' n' : ℤ,
      (1 : ℝ) • latticePt squareLattice m' n' = latticePt squareLattice m' n' :=
    fun _ _ ↦ one_smul ℝ _
  change μ • (γ • e₂ + ∑' n' : ℤ, ∑' m' : ℤ,
      stressTerm 1 (latticeCellAvgLoc 1 (fullRowField 0 e₂ γ₀ 1)
          ((1 : ℝ) • latticePt squareLattice m' n'))
        ((1 : ℝ) • latticePt squareLattice m' n') (latticePt squareLattice m n)) = _
  simp_rw [h1s]
  have hrow0 : ∀ n' : ℤ, n' ≠ 0 →
      (∑' m' : ℤ, stressTerm 1
        (latticeCellAvgLoc 1 (fullRowField 0 e₂ γ₀ 1) (latticePt squareLattice m' n'))
        (latticePt squareLattice m' n') (latticePt squareLattice m n)) = 0 := by
    intro n' hn'
    have havg0 : ∀ m' : ℤ,
        latticeCellAvgLoc 1 (fullRowField 0 e₂ γ₀ 1) (latticePt squareLattice m' n') = 0 := by
      intro m'
      have hstep : ∀ j : ℤ, (0 : Plane) + (2 * (j : ℝ) * 1) • e₁ ∈ (1 : ℝ) • squareLattice := by
        intro j; rw [zero_add, mul_one, one_smul]; exact two_mul_int_smul_e₁_mem_squareLattice j
      have hym : latticePt squareLattice m' n' ∈ (1 : ℝ) • squareLattice := by
        rw [one_smul]; exact latticePt_mem (Or.inl rfl) m' n'
      rw [latticeCellAvgLoc_fullRowField (Or.inl rfl) one_pos hstep e₂ γ₀ hym]
      split_ifs with h_ex
      · exfalso
        rcases h_ex with ⟨j, hj⟩
        have h1 := congrArg (fun v : Plane ↦ v 1) hj
        simp only [latticePt_squareLattice, Matrix.cons_val_one, Matrix.cons_val_zero,
          zero_add, mul_one, PiLp.smul_apply, e₁_apply_one, smul_eq_mul, mul_zero] at h1
        exact hn' (Int.cast_eq_zero.mp (by linarith : (n' : ℝ) = 0))
      · rfl
    simp [havg0]
  rw [tsum_eq_single 0 hrow0]
  have havg_row0 : ∀ m' : ℤ,
      latticeCellAvgLoc 1 (fullRowField 0 e₂ γ₀ 1) (latticePt squareLattice m' 0) = γ₀ • e₂ := by
    intro m'
    have hstep : ∀ j : ℤ, (0 : Plane) + (2 * (j : ℝ) * 1) • e₁ ∈ (1 : ℝ) • squareLattice := by
      intro j; rw [zero_add, mul_one, one_smul]; exact two_mul_int_smul_e₁_mem_squareLattice j
    have hym : latticePt squareLattice m' 0 ∈ (1 : ℝ) • squareLattice := by
      rw [one_smul]; exact latticePt_mem (Or.inl rfl) m' 0
    rw [latticeCellAvgLoc_fullRowField (Or.inl rfl) one_pos hstep e₂ γ₀ hym]
    split_ifs with h_ex
    · rfl
    · exfalso; apply h_ex
      exact ⟨m', by ext i; fin_cases i <;> simp [latticePt_squareLattice]⟩
  have hpt_row0 : ∀ m' : ℤ, latticePt squareLattice m' 0 = (2 * (m' : ℝ)) • e₁ := by
    intro m'; ext i; fin_cases i <;> simp [latticePt_squareLattice]
  have hfun : (fun m' : ℤ ↦ stressTerm 1
        (latticeCellAvgLoc 1 (fullRowField 0 e₂ γ₀ 1) (latticePt squareLattice m' 0))
        (latticePt squareLattice m' 0) (latticePt squareLattice m n)) =
      fun m' : ℤ ↦ γ₀ • stressTerm 1 e₂ ((2 * (m' : ℝ)) • e₁) (latticePt squareLattice m n) :=
    funext fun m' ↦ by rw [havg_row0 m', hpt_row0 m', stressTerm_smul_dir]
  rw [hfun]
  have hsum_row : Summable (fun m' : ℤ ↦ stressTerm 1 e₂ ((2 * (m' : ℝ)) • e₁)
      (latticePt squareLattice m n)) := by
    have h := summable_stressTerm_row (Or.inl rfl) one_pos
      (c := fun _ : ℤ ↦ e₂) (C := 1) (fun _ ↦ by simp) 0 (latticePt squareLattice m n)
    refine h.congr fun m' ↦ ?_
    rw [one_smul, hpt_row0 m']
  rw [hsum_row.tsum_const_smul γ₀]
  by_cases hn : n = 0
  · subst hn
    have hx_eq : latticePt squareLattice m 0 = (2 * (m : ℝ)) • e₁ := by
      ext i; fin_cases i <;> simp [latticePt_squareLattice]
    rw [hx_eq, tsum_stressTerm_row_same m]
    simp only [↓reduceIte, smul_smul, ← add_smul]
    congr 1; ring
  · rw [latticePt_squareLattice, tsum_stressTerm_square_off_row hn]
    simp only [hn, ↓reduceIte, smul_smul, ← add_smul]
    congr 1; ring

/-- **Proposition 4.4 (`\label{prop:no_fattening_quad_lattice}`):**
For `Λ = squareLattice`, `μ, σ_c, γ₀, δ > 0`, `γ = σ_c / μ + γ₀ / 4 ≥ γ₀`, and any lattice
offset `x₀ ∈ δ • squareLattice`, starting from the full horizontal shear band
`p = fullRowAE x₀ e₂ γ₀ δ`, zero is the unique global minimizer of `fullSpaceEnergyChangeLoc`
and `\Acal_k(p) = {p}` for all `k ≥ 1`. -/
theorem no_fattening_quad_lattice {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ)
    {x₀ : Plane} (hx₀ : x₀ ∈ δ • squareLattice) :
    let p := fullRowAE x₀ e₂ γ₀ δ
    fullSpaceArgminLoc squareLattice μ σ_c γ γ₀ δ p = {0} ∧
      ∀ k : ℕ, 1 ≤ k → fullSpaceAcalLoc squareLattice μ σ_c γ γ₀ δ k p = {p} := by
  intro p
  rcases (mem_smul_lattice_iff (Or.inl rfl)).mp hx₀ with ⟨a, b, rfl⟩
  have hstress_lt : ∀ y ∈ δ • squareLattice,
      ‖fullSpaceStressLoc squareLattice μ γ δ p y‖ < σ_c + γ₀ * μ / 4 := by
    intro y hy
    rcases (mem_smul_lattice_iff (Or.inl rfl)).mp hy with ⟨m', n', rfl⟩
    let m : ℤ := m' - a
    let n : ℤ := n' - b
    have hpt_eq : δ • latticePt squareLattice m' n' =
        δ • (latticePt squareLattice a b + latticePt squareLattice m n) := by
      rw [← latticePt_add (Or.inl rfl) m n a b]
      rw [latticePt_squareLattice, latticePt_squareLattice]
      ext i; fin_cases i <;> simp [m, n]
    have htrans : fullSpaceStressLoc squareLattice μ γ δ p (δ • latticePt squareLattice m' n') =
        fullSpaceStressLoc squareLattice μ γ 1 (fullRowField 0 e₂ γ₀ 1)
          (latticePt squareLattice m n) := by
      rw [hpt_eq]
      refine fullSpaceStressLoc_translate_scale (Or.inl rfl) μ γ hδ fun m₁ n₁ ↦ ?_
      rw [latticeCellAvgLoc_congr_ae δ (fullRowAE_coeFn _ _ _ _)]
      exact latticeCellAvgLoc_scale_translate_fullRow (Or.inl rfl) hδ e₂ γ₀ m₁ n₁
    rw [htrans, fullSpaceStressLoc_fullRow_unit_square μ γ γ₀ m n]
    have hthr_eq : σ_c + γ₀ * μ / 4 = μ * γ := by rw [hγ_eq]; field_simp [hμ.ne']
    rw [hthr_eq]
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hpi_sq_lt : Real.pi ^ 2 < 24 := by nlinarith [Real.pi_pos]
    have h16 := ShearBand.Series.one_div_16_lt_half_sub_pi_sq_div_24
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      have hcoef_pos : 0 < 1 / 2 - Real.pi ^ 2 / 24 := by linarith
      have hcoef_lt1 : 1 / 2 - Real.pi ^ 2 / 24 < 1 := by linarith [sq_nonneg Real.pi]
      have hval_pos : 0 < γ - γ₀ * (1 / 2 - Real.pi ^ 2 / 24) := by nlinarith
      rw [norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg (mul_pos hμ hval_pos).le]
      nlinarith [mul_pos hμ hγ₀]
    · simp only [hn, ↓reduceIte]
      have hsh_pos : 0 < Real.sinh (Real.pi * n) ^ 2 := by
        have hsh_ne : Real.sinh (Real.pi * (n : ℝ)) ≠ 0 := by
          rw [Real.sinh_eq]
          intro h
          have h1 : Real.exp (Real.pi * (n : ℝ)) = Real.exp (-(Real.pi * (n : ℝ))) := by linarith
          have h2 := Real.exp_injective h1
          have h3 : Real.pi * (n : ℝ) = 0 := by linarith
          exact hn (Int.cast_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left Real.pi_pos.ne'))
        exact sq_pos_of_ne_zero hsh_ne
      have hcoef_pos : 0 < Real.pi ^ 2 / (8 * Real.sinh (Real.pi * n) ^ 2) := by positivity
      have hcoef_lt : Real.pi ^ 2 / (8 * Real.sinh (Real.pi * n) ^ 2) < 1 / 4 :=
        ShearBand.Series.pi_sq_div_eight_sinh_sq_lt_one_div_four hn
      have hval_pos : 0 < γ - γ₀ * (Real.pi ^ 2 / (8 * Real.sinh (Real.pi * n) ^ 2)) := by
        nlinarith
      rw [norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg (mul_pos hμ hval_pos).le]
      nlinarith [mul_pos hμ hγ₀]
  have hargmin : fullSpaceArgminLoc squareLattice μ σ_c γ γ₀ δ p = {0} := by
    ext q
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hq
      rcases mem_fullSpaceIncrements_of_mem_argminLoc hq with rfl | ⟨ν, y, hν, hy, rfl⟩
      · rfl
      · rw [mem_fullSpaceArgminLoc_iff (Or.inl rfl) hμ hσ hγ₀ hδ p hy hν] at hq
        exfalso
        linarith [hstress_lt y hy, hq.2.2]
    · rintro rfl
      rw [zero_mem_fullSpaceArgminLoc_iff (Or.inl rfl) hγ₀ hδ p]
      intro y hy
      exact (hstress_lt y hy).le
  refine ⟨hargmin, fun k hk ↦ ?_⟩
  have hB : ∀ m : ℕ, 1 ≤ m → fullSpaceBcalLoc squareLattice μ σ_c γ γ₀ δ m p = ∅ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [fullSpaceBcalLoc_succ, fullSpaceBcalLoc_zero, Set.biUnion_singleton, hargmin]
      simp
    | succ m _ ih =>
      rw [fullSpaceBcalLoc_succ, ih]
      simp
  induction k, hk using Nat.le_induction with
  | base =>
    rw [fullSpaceAcalLoc_succ, fullSpaceAcalLoc_zero, hB 1 le_rfl, Set.empty_union,
      Set.biUnion_singleton, hargmin]
    simp
  | succ k hk ih =>
    rw [fullSpaceAcalLoc_succ, hB (k + 1) (by omega), Set.empty_union, ih,
      Set.biUnion_singleton, hargmin]
    simp

/-! ### Theorem 4.5: Thickening of shear bands on the triangular lattice -/

private lemma fullSpaceArgminLoc_bandRows_base {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ)
    {x₀ : Plane} (hx₀ : x₀ ∈ δ • triLattice) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    fullSpaceArgminLoc triLattice μ σ_c γ γ₀ δ (bandRowsAE x₀ e₂ γ₀ δ ℓ) =
      { ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (m : ℝ) * δ) • e₁) e₂ γ₀ δ |
        (m : ℤ) (l ∈ ({-1, (ℓ : ℤ)} : Set ℤ)) } := by
  rcases (mem_smul_lattice_iff (Or.inr rfl)).mp hx₀ with ⟨a, b, rfl⟩
  let Sℓ : ℝ := ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (r + 1)
  have hSℓ_pos : 0 < Sℓ := ShearBand.Series.sum_range_triBandKernel_pos hℓ
  have hSℓ_le : Sℓ ≤ ShearBand.Series.triBandKernel 1 :=
    (ShearBand.Series.sum_range_triBandKernel_nonneg_and_le ℓ).2
  have hf1_lt : ShearBand.Series.triBandKernel 1 < 1 / 40 := ShearBand.Series.triBandKernel_one_lt
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_sq_lt : Real.pi ^ 2 < 24 := by nlinarith [Real.pi_pos]
  have hthr_eq : σ_c + γ₀ * μ / 4 = μ * γ := by rw [hγ_eq]; field_simp [hμ.ne']
  have hpos_S : 0 < μ * (γ + γ₀ * Sℓ) :=
    mul_pos hμ (add_pos_of_pos_of_nonneg (hγ₀.trans_le hγ) (mul_nonneg hγ₀.le hSℓ_pos.le))
  have hmax_val : ∀ y ∈ δ • triLattice,
      ‖fullSpaceStressLoc triLattice μ γ δ
          (bandRowsAE (δ • latticePt triLattice a b) e₂ γ₀ δ ℓ) y‖ ≤
        μ * (γ + γ₀ * Sℓ) ∧
      ((∃ (m : ℤ) (l : ℤ), l ∈ ({-1, (ℓ : ℤ)} : Set ℤ) ∧
          y = δ • latticePt triLattice a b + (l : ℝ) • (δ • !₂[1, √3]) +
            (2 * (m : ℝ) * δ) • e₁) →
        fullSpaceStressLoc triLattice μ γ δ
          (bandRowsAE (δ • latticePt triLattice a b) e₂ γ₀ δ ℓ) y =
          (μ * (γ + γ₀ * Sℓ)) • e₂) ∧
      (¬ (∃ (m : ℤ) (l : ℤ), l ∈ ({-1, (ℓ : ℤ)} : Set ℤ) ∧
          y = δ • latticePt triLattice a b + (l : ℝ) • (δ • !₂[1, √3]) +
            (2 * (m : ℝ) * δ) • e₁) →
        ‖fullSpaceStressLoc triLattice μ γ δ
          (bandRowsAE (δ • latticePt triLattice a b) e₂ γ₀ δ ℓ) y‖ <
          μ * (γ + γ₀ * Sℓ)) := by
    intro y hy
    rcases (mem_smul_lattice_iff (Or.inr rfl)).mp hy with ⟨m', l', rfl⟩
    let m : ℤ := m' - a
    let l : ℤ := l' - b
    have hy_eq : δ • latticePt triLattice m' l' =
        δ • latticePt triLattice a b + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (m : ℝ) * δ) • e₁ := by
      rw [latticePt_triLattice, latticePt_triLattice]
      ext i; fin_cases i <;> simp [m, l] <;> ring
    have hstress : fullSpaceStressLoc triLattice μ γ δ
        (bandRowsAE (δ • latticePt triLattice a b) e₂ γ₀ δ ℓ)
        (δ • latticePt triLattice m' l') =
        fullSpaceStressLoc triLattice μ γ 1 (bandRowsField 0 e₂ γ₀ 1 ℓ)
          (latticePt triLattice m l) := by
      rw [hy_eq, show δ • latticePt triLattice a b + (l : ℝ) • (δ • !₂[1, √3]) +
          (2 * (m : ℝ) * δ) • e₁ = δ • (latticePt triLattice a b + latticePt triLattice m l) by
        rw [latticePt_triLattice, latticePt_triLattice]
        ext i; fin_cases i <;> simp <;> ring]
      refine fullSpaceStressLoc_translate_scale (Or.inr rfl) μ γ hδ fun m₁ n₁ ↦ ?_
      rw [latticeCellAvgLoc_congr_ae δ (bandRowsAE_coeFn _ _ _ _ _)]
      exact latticeCellAvgLoc_scale_translate_bandRows hδ e₂ γ₀ ℓ m₁ n₁
    rw [hstress, tri_full_bands_eval μ γ γ₀ ℓ m l]
    have h_ex : (∃ (m₁ : ℤ) (l₁ : ℤ), l₁ ∈ ({-1, (ℓ : ℤ)} : Set ℤ) ∧
        δ • latticePt triLattice m' l' =
          δ • latticePt triLattice a b + (l₁ : ℝ) • (δ • !₂[1, √3]) +
            (2 * (m₁ : ℝ) * δ) • e₁) ↔
        l = -1 ∨ l = (ℓ : ℤ) := by
      constructor
      · rintro ⟨m₁, l₁, hl₁, heq⟩
        rw [hy_eq] at heq
        have h1 := congrArg (fun v : Plane ↦ v 1) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          e₁_apply_one, smul_eq_mul, mul_zero, add_zero] at h1
        have hne : (δ * √3 : ℝ) ≠ 0 := by positivity
        have hl_eq : (l : ℝ) = l₁ :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hne)
        have hl_int : l = l₁ := by exact_mod_cast hl_eq
        simpa [hl_int] using hl₁
      · intro hl_mem
        exact ⟨m, l, by simpa using hl_mem, hy_eq⟩
    by_cases hl_in : 0 ≤ l ∧ l < (ℓ : ℤ)
    · simp only [hl_in.1, hl_in.2, and_self, ↓reduceDIte]
      have hnot_ex : ¬ (∃ (m₁ : ℤ) (l₁ : ℤ), l₁ ∈ ({-1, (ℓ : ℤ)} : Set ℤ) ∧
          δ • latticePt triLattice m' l' =
            δ • latticePt triLattice a b + (l₁ : ℝ) • (δ • !₂[1, √3]) +
              (2 * (m₁ : ℝ) * δ) • e₁) := by
        rw [h_ex]; omega
      have hs1 := ShearBand.Series.sum_range_triBandKernel_nonneg_and_le l.toNat
      have hs2 := ShearBand.Series.sum_range_triBandKernel_nonneg_and_le (ℓ - 1 - l.toNat)
      have hpos_coef := ShearBand.Series.half_sub_pi_sq_div_24_sub_three_triBandKernel_one_pos
      have hf1_pos : 0 < ShearBand.Series.triBandKernel 1 :=
        ShearBand.Series.triBandKernel_pos_of_odd odd_one
      have hval_lt : γ + γ₀ * (-(1 / 2 - Real.pi ^ 2 / 24) +
          (∑ r ∈ Finset.range l.toNat, ShearBand.Series.triBandKernel (r + 1)) +
          ∑ r ∈ Finset.range (ℓ - 1 - l.toNat), ShearBand.Series.triBandKernel (r + 1)) < γ := by
        nlinarith
      have hval_pos : 0 < γ + γ₀ * (-(1 / 2 - Real.pi ^ 2 / 24) +
          (∑ r ∈ Finset.range l.toNat, ShearBand.Series.triBandKernel (r + 1)) +
          ∑ r ∈ Finset.range (ℓ - 1 - l.toNat), ShearBand.Series.triBandKernel (r + 1)) := by
        nlinarith [show -(1 / 2 - Real.pi ^ 2 / 24) ≥ -1 from by linarith [sq_nonneg Real.pi]]
      rw [norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg (mul_pos hμ hval_pos).le]
      have hstrict : μ * (γ + γ₀ * (-(1 / 2 - Real.pi ^ 2 / 24) +
          (∑ r ∈ Finset.range l.toNat, ShearBand.Series.triBandKernel (r + 1)) +
          ∑ r ∈ Finset.range (ℓ - 1 - l.toNat), ShearBand.Series.triBandKernel (r + 1))) <
          μ * (γ + γ₀ * Sℓ) := by
        nlinarith [mul_pos hμ hγ₀]
      exact ⟨hstrict.le, fun h ↦ absurd h hnot_ex, fun _ ↦ hstrict⟩
    · simp only [hl_in, ↓reduceDIte]
      set l₀ : ℕ := if l < 0 then (-l).natAbs else (l - ((ℓ : ℤ) - 1)).natAbs
      by_cases hl_edge : l = -1 ∨ l = (ℓ : ℤ)
      · have hl₀_eq1 : l₀ = 1 := by
          simp only [l₀]
          rcases hl_edge with h_eq | h_eq
          · simp only [h_eq]; norm_num
          · rw [h_eq]; simp only [show ((ℓ : ℤ) < 0) = False from eq_false (by omega),
              ↓reduceIte]; omega
        rw [hl₀_eq1]
        have h_ex_true : ∃ (m₁ : ℤ) (l₁ : ℤ), l₁ ∈ ({-1, (ℓ : ℤ)} : Set ℤ) ∧
            δ • latticePt triLattice m' l' =
              δ • latticePt triLattice a b + (l₁ : ℝ) • (δ • !₂[1, √3]) +
                (2 * (m₁ : ℝ) * δ) • e₁ := h_ex.mpr hl_edge
        refine ⟨?_, fun _ ↦ rfl, fun h ↦ absurd h_ex_true h⟩
        rw [norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos_S.le]
      · have hl₀_ge2 : 2 ≤ l₀ := by simp only [l₀]; split_ifs <;> omega
        have hlt := ShearBand.Series.sum_range_triBandKernel_add_lt hℓ hl₀_ge2
        have hgt := tri_band_sum_gt_neg_f1 ℓ l₀ hℓ hl₀_ge2
        have hval_pos : 0 < γ + γ₀ *
            ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (r + l₀) := by nlinarith
        have hstrict : μ * (γ + γ₀ *
            ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (r + l₀)) <
            μ * (γ + γ₀ * Sℓ) := by nlinarith [mul_pos hμ hγ₀]
        have hnot_ex : ¬ (∃ (m₁ : ℤ) (l₁ : ℤ), l₁ ∈ ({-1, (ℓ : ℤ)} : Set ℤ) ∧
            δ • latticePt triLattice m' l' =
              δ • latticePt triLattice a b + (l₁ : ℝ) • (δ • !₂[1, √3]) +
                (2 * (m₁ : ℝ) * δ) • e₁) := by
          rw [h_ex]; exact hl_edge
        rw [norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg (mul_pos hμ hval_pos).le]
        exact ⟨hstrict.le, fun h ↦ absurd h hnot_ex, fun _ ↦ hstrict⟩
  have hnorm_edge : μ * γ < μ * (γ + γ₀ * Sℓ) := by nlinarith [mul_pos hμ hγ₀]
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hq
    rcases mem_fullSpaceIncrements_of_mem_argminLoc hq with rfl | ⟨ν, y, hν, hy, rfl⟩
    · exfalso
      have hy_pt : δ • latticePt triLattice a b + ((-1 : ℤ) : ℝ) • (δ • !₂[1, √3]) +
          (2 * ((0 : ℤ) : ℝ) * δ) • e₁ ∈ δ • triLattice :=
        tri_row_step_mem (Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) a b)) (-1) 0
      have h0 := (zero_mem_fullSpaceArgminLoc_iff (Or.inr rfl) hγ₀ hδ _).mp hq _ hy_pt
      have h_eq := (hmax_val _ hy_pt).2.1 ⟨0, -1, Or.inl rfl, rfl⟩
      rw [h_eq, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos_S.le] at h0
      linarith
    · rw [mem_fullSpaceArgminLoc_iff (Or.inr rfl) hμ hσ hγ₀ hδ _ hy hν] at hq
      rcases hq with ⟨hν_eq, hmax, _⟩
      have hex_y : ∃ (m : ℤ) (l : ℤ), l ∈ ({-1, (ℓ : ℤ)} : Set ℤ) ∧
          y = δ • latticePt triLattice a b + (l : ℝ) • (δ • !₂[1, √3]) +
            (2 * (m : ℝ) * δ) • e₁ := by
        by_contra hnot
        have hlt := (hmax_val y hy).2.2 hnot
        have h_pt_mem : δ • latticePt triLattice a b + ((-1 : ℤ) : ℝ) • (δ • !₂[1, √3]) +
            (2 * ((0 : ℤ) : ℝ) * δ) • e₁ ∈ δ • triLattice :=
          tri_row_step_mem (Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) a b)) (-1) 0
        have hle := hmax _ h_pt_mem
        have heq_pt := (hmax_val _ h_pt_mem).2.1 ⟨0, -1, Or.inl rfl, rfl⟩
        rw [heq_pt, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos_S.le] at hle
        linarith
      rcases hex_y with ⟨m, l, hl, rfl⟩
      have heq_s := (hmax_val _ hy).2.1 ⟨m, l, hl, rfl⟩
      have hdir : ν = e₂ := by
        rw [hν_eq, heq_s, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos_S.le, smul_smul,
          inv_mul_cancel₀ hpos_S.ne', one_smul]
      subst hdir
      exact ⟨m, l, hl, rfl⟩
  · rintro ⟨m, l, hl, rfl⟩
    have hy : δ • latticePt triLattice a b + (l : ℝ) • (δ • !₂[1, √3]) +
        (2 * (m : ℝ) * δ) • e₁ ∈ δ • triLattice :=
      tri_row_step_mem (Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) a b)) l m
    rw [mem_fullSpaceArgminLoc_iff (Or.inr rfl) hμ hσ hγ₀ hδ _ hy norm_e₂]
    have heq_s := (hmax_val _ hy).2.1 ⟨m, l, hl, rfl⟩
    refine ⟨?_, fun y' hy' ↦ ?_, ?_⟩
    · rw [heq_s, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos_S.le, smul_smul,
        inv_mul_cancel₀ hpos_S.ne', one_smul]
    · rw [heq_s, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos_S.le]
      exact (hmax_val y' hy').1
    · rw [heq_s, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos_S.le, hthr_eq]
      exact hnorm_edge.le

private lemma eshelbyGrad_neg (δ : ℝ) (ν x : Plane) :
    eshelbyGrad δ ν (-x) = eshelbyGrad δ ν x := by
  rw [eshelbyGrad_def, eshelbyGrad_def, norm_neg, inner_neg_right, mul_neg, neg_smul,
    smul_neg, neg_neg]

private lemma fullSpaceStressLoc_reflect_scale {μ γ δ : ℝ} (hδ : 0 < δ)
    {pδ p₁ : Plane → Plane} {a₀ b₀ : ℤ} {x' : Plane}
    (hp : ∀ m n : ℤ,
      latticeCellAvgLoc δ pδ (δ • latticePt triLattice (a₀ - m) (b₀ - n)) =
        latticeCellAvgLoc 1 p₁ (latticePt triLattice m n)) :
    fullSpaceStressLoc triLattice μ γ δ pδ
        (δ • (latticePt triLattice a₀ b₀ - x')) =
      fullSpaceStressLoc triLattice μ γ 1 p₁ x' := by
  have h1s : ∀ m n : ℤ, (1 : ℝ) • latticePt triLattice m n = latticePt triLattice m n :=
    fun _ _ ↦ one_smul ℝ _
  change μ • (γ • e₂ + ∑' n : ℤ, ∑' m : ℤ,
      stressTerm δ (latticeCellAvgLoc δ pδ (δ • latticePt triLattice m n))
        (δ • latticePt triLattice m n) (δ • (latticePt triLattice a₀ b₀ - x'))) =
    μ • (γ • e₂ + ∑' n : ℤ, ∑' m : ℤ,
      stressTerm 1 (latticeCellAvgLoc 1 p₁ ((1 : ℝ) • latticePt triLattice m n))
        ((1 : ℝ) • latticePt triLattice m n) x')
  simp_rw [h1s]
  congr 2
  rw [← (Equiv.subLeft b₀).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← (Equiv.subLeft a₀).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Equiv.subLeft_apply, Equiv.subLeft_apply, hp m n, stressTerm_smul_arg hδ]
  have hpt_sub : latticePt triLattice (a₀ - m) (b₀ - n) =
      latticePt triLattice a₀ b₀ - latticePt triLattice m n := by
    rw [latticePt_triLattice, latticePt_triLattice, latticePt_triLattice]
    ext i; fin_cases i <;> (simp; ring)
  rw [hpt_sub]
  have hdiff : (latticePt triLattice a₀ b₀ - x') -
      (latticePt triLattice a₀ b₀ - latticePt triLattice m n) =
      -(x' - latticePt triLattice m n) := by abel
  have hmem : latticePt triLattice a₀ b₀ - x' ∈
      ball (latticePt triLattice a₀ b₀ - latticePt triLattice m n) 1 ↔
      x' ∈ ball (latticePt triLattice m n) 1 := by
    simp [mem_ball, dist_eq_norm, norm_sub_rev]
  change eshelbyGrad 1 (latticeCellAvgLoc 1 p₁ (latticePt triLattice m n))
      ((latticePt triLattice a₀ b₀ - x') -
        (latticePt triLattice a₀ b₀ - latticePt triLattice m n)) -
    (ball (latticePt triLattice a₀ b₀ - latticePt triLattice m n) 1).indicator
      (fun _ ↦ latticeCellAvgLoc 1 p₁ (latticePt triLattice m n))
      (latticePt triLattice a₀ b₀ - x') =
    eshelbyGrad 1 (latticeCellAvgLoc 1 p₁ (latticePt triLattice m n))
      (x' - latticePt triLattice m n) -
    (ball (latticePt triLattice m n) 1).indicator
      (fun _ ↦ latticeCellAvgLoc 1 p₁ (latticePt triLattice m n)) x'
  rw [hdiff, eshelbyGrad_neg]
  by_cases h : x' ∈ ball (latticePt triLattice m n) 1 <;> simp [h, hmem]

private lemma fullSpaceArgminLoc_bandRows_step {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ)
    {x₀ : Plane} (hx₀ : x₀ ∈ δ • triLattice) {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (m₀ l₀ : ℤ) (hl₀ : l₀ ∈ ({-1, (ℓ : ℤ)} : Set ℤ)) :
    let q : FullSpacePlasticity := ∑ j ∈ Finset.range k,
      ballIncR2 (x₀ + (l₀ : ℝ) • (δ • !₂[1, √3]) + (2 * ((j : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ
    let p' : Plane →ₘ[volume] Plane := bandRowsAE x₀ e₂ γ₀ δ ℓ + q.1
    fullSpaceArgminLoc triLattice μ σ_c γ γ₀ δ p' =
      { ballIncR2 (x₀ + (l₀ : ℝ) • (δ • !₂[1, √3]) +
          (2 * ((-1 : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ,
        ballIncR2 (x₀ + (l₀ : ℝ) • (δ • !₂[1, √3]) +
          (2 * ((k : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ } := by
  intro q p'
  rcases (mem_smul_lattice_iff (Or.inr rfl)).mp hx₀ with ⟨a, b, rfl⟩
  let q_can : FullSpacePlasticity := ∑ j ∈ Finset.range k,
    ballIncR2 ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) e₂ γ₀ 1
  let p_can : Plane →ₘ[volume] Plane := bandRowsAE 0 e₂ γ₀ 1 ℓ + q_can.1
  let Sℓ : ℝ := ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (r + 1)
  let M_max : ℝ := μ * (γ + γ₀ * (Sℓ + (1 / 8 : ℝ) *
    ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2))
  have hSℓ_pos : 0 < Sℓ := ShearBand.Series.sum_range_triBandKernel_pos hℓ
  have hsum_k_ge1 : 1 ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.range_one, Finset.sum_singleton]
    have hnn : 0 ≤ ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    simp only [one_div] at hnn ⊢
    linarith
  have hM_pos : 0 < M_max :=
    mul_pos hμ (add_pos_of_pos_of_nonneg (hγ₀.trans_le hγ)
      (mul_nonneg hγ₀.le (add_nonneg hSℓ_pos.le (by positivity))))
  have hthr_eq : σ_c + γ₀ * μ / 4 = μ * γ := by rw [hγ_eq]; field_simp [hμ.ne']
  have hM_gt_thr : σ_c + γ₀ * μ / 4 < M_max := by
    rw [hthr_eq]
    dsimp only [M_max]
    nlinarith [mul_pos hμ hγ₀]
  let φ : ℤ × ℤ → ℤ × ℤ := fun (m, l) ↦
    if l₀ = (ℓ : ℤ) then (m + a + m₀, l + b)
    else (a + m₀ + ((k - 1 : ℕ) : ℤ) - m, b + ((ℓ - 1 : ℕ) : ℤ) - l)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨m₁, l₁⟩ ⟨m₂, l₂⟩ h
    dsimp only [φ] at h
    split_ifs at h <;> (simp only [Prod.mk.injEq] at h; ext <;> omega)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨m', l'⟩
    dsimp only [φ]
    by_cases hl : l₀ = (ℓ : ℤ)
    · refine ⟨(m' - a - m₀, l' - b), ?_⟩
      simp only [hl, ↓reduceIte, Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · refine ⟨(a + m₀ + ((k - 1 : ℕ) : ℤ) - m', b + ((ℓ - 1 : ℕ) : ℤ) - l'), ?_⟩
      simp only [hl, ↓reduceIte, Prod.mk.injEq]; exact ⟨by omega, by omega⟩
  have h_stress_eq : ∀ m l : ℤ,
      fullSpaceStressLoc triLattice μ γ δ p' (δ • latticePt triLattice (φ (m, l)).1 (φ (m, l)).2) =
        fullSpaceStressLoc triLattice μ γ 1 p_can (latticePt triLattice m l) := by
    intro m l
    have hq_avg : ∀ m₁ n₁ : ℤ,
        latticeCellAvgLoc δ (p' : Plane → Plane)
            (δ • latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2) =
          latticeCellAvgLoc 1 (p_can : Plane → Plane) (latticePt triLattice m₁ n₁) := by
      intro m₁ n₁
      have hae1 : (p' : Plane → Plane) =ᵐ[volume]
          fun z ↦ bandRowsField (δ • latticePt triLattice a b) e₂ γ₀ δ ℓ z +
            (q : Plane → Plane) z := by
        filter_upwards [AEEqFun.coeFn_add (bandRowsAE (δ • latticePt triLattice a b) e₂ γ₀ δ ℓ) q.1,
          bandRowsAE_coeFn (δ • latticePt triLattice a b) e₂ γ₀ δ ℓ] with z hz1 hz2
        exact hz1.trans (congrArg (· + (q : Plane → Plane) z) hz2)
      have hae2 : (p_can : Plane → Plane) =ᵐ[volume]
          fun z ↦ bandRowsField 0 e₂ γ₀ 1 ℓ z + (q_can : Plane → Plane) z := by
        filter_upwards [AEEqFun.coeFn_add (bandRowsAE 0 e₂ γ₀ 1 ℓ) q_can.1,
          bandRowsAE_coeFn 0 e₂ γ₀ 1 ℓ] with z hz1 hz2
        exact hz1.trans (congrArg (· + (q_can : Plane → Plane) z) hz2)
      rw [latticeCellAvgLoc_congr_ae δ hae1, latticeCellAvgLoc_congr_ae 1 hae2]
      rw [latticeCellAvgLoc_add (integrableOn_ball_bandRowsField _ e₂ γ₀ δ ℓ δ _)
          (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact
            (isCompact_closedBall _ δ) |>.mono_set ball_subset_closedBall),
        latticeCellAvgLoc_add (integrableOn_ball_bandRowsField 0 e₂ γ₀ 1 ℓ 1 _)
          (((Lp.memLp q_can).locallyIntegrable (by norm_num)).integrableOn_isCompact
            (isCompact_closedBall _ 1) |>.mono_set ball_subset_closedBall)]
      have hband_avg :
          latticeCellAvgLoc δ (bandRowsField (δ • latticePt triLattice a b) e₂ γ₀ δ ℓ)
              (δ • latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2) =
            latticeCellAvgLoc 1 (bandRowsField 0 e₂ γ₀ 1 ℓ) (latticePt triLattice m₁ n₁) := by
        rcases hl₀ with rfl | rfl
        · have hl_ne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
          simp only [φ, hl_ne, ↓reduceIte]
          have h1 : latticePt triLattice (a + m₀ + ((k - 1 : ℕ) : ℤ) - m₁)
                (b + ((ℓ - 1 : ℕ) : ℤ) - n₁) =
              latticePt triLattice ((m₀ + ((k - 1 : ℕ) : ℤ) - m₁) + a)
                ((((ℓ - 1 : ℕ) : ℤ) - n₁) + b) := by
            congr 1 <;> omega
          rw [h1, latticeCellAvgLoc_scale_translate_bandRows hδ e₂ γ₀ ℓ]
          have hx1 : (0 : Plane) ∈ (1 : ℝ) • triLattice := by
            rw [one_smul]; exact zero_mem_triLattice
          have hy1 : latticePt triLattice (m₀ + ((k - 1 : ℕ) : ℤ) - m₁)
                (((ℓ - 1 : ℕ) : ℤ) - n₁) ∈ (1 : ℝ) • triLattice := by
            rw [one_smul]; exact latticePt_mem (Or.inr rfl) _ _
          have hy2 : latticePt triLattice m₁ n₁ ∈ (1 : ℝ) • triLattice := by
            rw [one_smul]; exact latticePt_mem (Or.inr rfl) _ _
          rw [latticeCellAvgLoc_bandRowsField one_pos hx1 e₂ γ₀ ℓ hy1,
            latticeCellAvgLoc_bandRowsField one_pos hx1 e₂ γ₀ ℓ hy2]
          have heq_ex : (∃ l' ∈ Finset.range ℓ, ∃ j' : ℤ,
                latticePt triLattice (m₀ + ((k - 1 : ℕ) : ℤ) - m₁)
                  (((ℓ - 1 : ℕ) : ℤ) - n₁) =
                  0 + (l' : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j' : ℝ) * 1) • e₁) ↔
              (∃ l' ∈ Finset.range ℓ, ∃ j' : ℤ,
                latticePt triLattice m₁ n₁ =
                  0 + (l' : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j' : ℝ) * 1) • e₁) := by
            constructor <;> rintro ⟨l', hl', j', hj'⟩
            · have h1y := congrArg (fun v : Plane ↦ v 1) hj'
              simp only [latticePt_triLattice, Matrix.cons_val_one, Matrix.cons_val_zero,
                zero_add, one_smul, PiLp.add_apply, PiLp.smul_apply, e₁_apply_one, smul_eq_mul,
                mul_zero, add_zero] at h1y
              have hs3 : (√3 : ℝ) ≠ 0 := by positivity
              have hn_eq : ((ℓ - 1 : ℕ) : ℤ) - n₁ = (l' : ℤ) := by
                exact_mod_cast mul_left_cancel₀ hs3 (h1y.trans (mul_comm _ _))
              rw [Finset.mem_range] at hl'
              refine ⟨ℓ - 1 - l', Finset.mem_range.mpr (by omega), m₁, ?_⟩
              ext i; fin_cases i
              · simp only [latticePt_triLattice, Fin.zero_eta, Fin.isValue, one_smul, zero_add,
                  mul_one, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
                  e₁_apply_zero]
                have hcast : ((ℓ - 1 - l' : ℕ) : ℝ) = n₁ := by
                  exact_mod_cast (by omega : ((ℓ - 1 - l' : ℕ) : ℤ) = n₁)
                rw [hcast]; ring
              · simp only [latticePt_triLattice, Fin.mk_one, Fin.isValue, one_smul, zero_add,
                  mul_one, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
                  Matrix.cons_val_fin_one, smul_eq_mul, e₁_apply_one, mul_zero, add_zero]
                have hcast : ((ℓ - 1 - l' : ℕ) : ℝ) = n₁ := by
                  exact_mod_cast (by omega : ((ℓ - 1 - l' : ℕ) : ℤ) = n₁)
                rw [hcast, mul_comm]
            · have h1y := congrArg (fun v : Plane ↦ v 1) hj'
              simp only [latticePt_triLattice, Matrix.cons_val_one, Matrix.cons_val_zero,
                zero_add, one_smul, PiLp.add_apply, PiLp.smul_apply, e₁_apply_one, smul_eq_mul,
                mul_zero, add_zero] at h1y
              have hs3 : (√3 : ℝ) ≠ 0 := by positivity
              have hn_eq : n₁ = (l' : ℤ) := by
                exact_mod_cast mul_left_cancel₀ hs3 (h1y.trans (mul_comm _ _))
              rw [Finset.mem_range] at hl'
              refine ⟨ℓ - 1 - l', Finset.mem_range.mpr (by omega),
                m₀ + ((k - 1 : ℕ) : ℤ) - m₁, ?_⟩
              have hcast : ((ℓ - 1 - l' : ℕ) : ℝ) = ((ℓ - 1 : ℕ) : ℝ) - n₁ := by
                exact_mod_cast (by omega : ((ℓ - 1 - l' : ℕ) : ℤ) = ((ℓ - 1 : ℕ) : ℤ) - n₁)
              have hcℓ : (((ℓ - 1 : ℕ) : ℤ) : ℝ) = ((ℓ - 1 : ℕ) : ℝ) := Int.cast_natCast _
              ext i; fin_cases i
              · simp [latticePt_triLattice, hcast]; ring
              · simp [latticePt_triLattice, hcast, mul_comm]
          by_cases h1e : ∃ l' ∈ Finset.range ℓ, ∃ j' : ℤ,
              latticePt triLattice (m₀ + ((k - 1 : ℕ) : ℤ) - m₁) (((ℓ - 1 : ℕ) : ℤ) - n₁) =
                0 + (l' : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j' : ℝ) * 1) • e₁
          · have h2e := heq_ex.mp h1e
            simp only [h1e, h2e, ↓reduceIte]
          · have h2e := mt heq_ex.mpr h1e
            simp only [h1e, h2e, ↓reduceIte]
        · simp only [φ, ↓reduceIte]
          have h1 : latticePt triLattice (m₁ + a + m₀) (n₁ + b) =
              latticePt triLattice ((m₁ + m₀) + a) (n₁ + b) := by congr 1; omega
          rw [h1, latticeCellAvgLoc_scale_translate_bandRows hδ e₂ γ₀ ℓ]
          have hx1 : (0 : Plane) ∈ (1 : ℝ) • triLattice := by
            rw [one_smul]; exact zero_mem_triLattice
          have hy1 : latticePt triLattice (m₁ + m₀) n₁ ∈ (1 : ℝ) • triLattice := by
            rw [one_smul]; exact latticePt_mem (Or.inr rfl) _ _
          have hy2 : latticePt triLattice m₁ n₁ ∈ (1 : ℝ) • triLattice := by
            rw [one_smul]; exact latticePt_mem (Or.inr rfl) _ _
          rw [latticeCellAvgLoc_bandRowsField one_pos hx1 e₂ γ₀ ℓ hy1,
            latticeCellAvgLoc_bandRowsField one_pos hx1 e₂ γ₀ ℓ hy2]
          have heq_ex : (∃ l' ∈ Finset.range ℓ, ∃ j' : ℤ,
                latticePt triLattice (m₁ + m₀) n₁ =
                  0 + (l' : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j' : ℝ) * 1) • e₁) ↔
              (∃ l' ∈ Finset.range ℓ, ∃ j' : ℤ,
                latticePt triLattice m₁ n₁ =
                  0 + (l' : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j' : ℝ) * 1) • e₁) := by
            constructor <;> rintro ⟨l', hl', j', hj'⟩
            · refine ⟨l', hl', j' - m₀, ?_⟩
              have h0 := congrArg (fun v : Plane ↦ v 0) hj'
              have h1y := congrArg (fun v : Plane ↦ v 1) hj'
              simp only [latticePt_triLattice, Matrix.cons_val_zero, Matrix.cons_val_one,
                e₁_apply_zero, e₁_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                mul_one, mul_zero, one_smul, zero_add, add_zero] at h0 h1y
              rw [latticePt_triLattice]; ext i; fin_cases i
              · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, one_smul, zero_add,
                  Int.cast_sub, mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  e₁_apply_zero]
                push_cast at h0 ⊢; linarith
              · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                  one_smul, zero_add, Int.cast_sub, mul_one, PiLp.add_apply, PiLp.smul_apply,
                  smul_eq_mul, e₁_apply_one, mul_zero, add_zero]
                exact h1y
            · refine ⟨l', hl', j' + m₀, ?_⟩
              have h0 := congrArg (fun v : Plane ↦ v 0) hj'
              have h1y := congrArg (fun v : Plane ↦ v 1) hj'
              simp only [latticePt_triLattice, Matrix.cons_val_zero, Matrix.cons_val_one,
                e₁_apply_zero, e₁_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                mul_one, mul_zero, one_smul, zero_add, add_zero] at h0 h1y
              rw [latticePt_triLattice]; ext i; fin_cases i
              · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, one_smul, zero_add,
                  Int.cast_add, mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  e₁_apply_zero]
                linarith
              · simp only [Int.cast_add, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
                  Matrix.cons_val_fin_one, one_smul, zero_add, mul_one, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul, e₁_apply_one, mul_zero, add_zero]
                exact h1y
          by_cases h1e : ∃ l' ∈ Finset.range ℓ, ∃ j' : ℤ,
              latticePt triLattice (m₁ + m₀) n₁ =
                0 + (l' : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j' : ℝ) * 1) • e₁
          · have h2e := heq_ex.mp h1e
            simp only [h1e, h2e, ↓reduceIte]
          · have h2e := mt heq_ex.mpr h1e
            simp only [h1e, h2e, ↓reduceIte]
      have hq_cell :
          latticeCellAvgLoc δ (q : Plane → Plane)
              (δ • latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2) =
            latticeCellAvgLoc 1 (q_can : Plane → Plane) (latticePt triLattice m₁ n₁) := by
        let fδ : ℕ → Plane := fun j ↦
          δ • latticePt triLattice a b + (l₀ : ℝ) • (δ • !₂[1, √3]) +
            (2 * ((j : ℤ) + m₀ : ℝ) * δ) • e₁
        let f₁ : ℕ → Plane := fun j ↦ (ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁
        have hfδ_inj : Function.Injective fδ := fun j₁ j₂ h ↦ by
          have h0 := congrArg (fun v : Plane ↦ v 0) h
          simp only [fδ, PiLp.add_apply, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one,
            Int.cast_natCast] at h0
          have hne : (2 * δ : ℝ) ≠ 0 := by positivity
          have h0' : (j₁ : ℝ) * (2 * δ) = (j₂ : ℝ) * (2 * δ) := by linarith
          exact Nat.cast_injective (mul_right_cancel₀ hne h0')
        have hf₁_inj : Function.Injective f₁ := fun j₁ j₂ h ↦ by
          have h0 := congrArg (fun v : Plane ↦ v 0) h
          simp only [f₁, PiLp.add_apply, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one] at h0
          exact Nat.cast_injective (by linarith : (j₁ : ℝ) = j₂)
        have hSδ : ((Finset.range k).image fδ : Set Plane) ⊆ δ • triLattice := by
          intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy; rcases hy with ⟨j, _, rfl⟩
          have h := tri_row_step_mem (δ := δ) (x₀ := δ • latticePt triLattice a b)
            (Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) a b)) l₀ ((j : ℤ) + m₀)
          simpa [fδ] using h
        have hS₁ : ((Finset.range k).image f₁ : Set Plane) ⊆ (1 : ℝ) • triLattice := by
          intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy; rcases hy with ⟨j, _, rfl⟩
          have hx0 : (0 : Plane) ∈ (1 : ℝ) • triLattice := by
            rw [one_smul]; exact zero_mem_triLattice
          simpa [f₁] using tri_row_step_mem hx0 ℓ j
        have hq_eq' : q = ∑ y ∈ (Finset.range k).image fδ, ballIncR2 y e₂ γ₀ δ := by
          dsimp only [q]; rw [Finset.sum_image (fun _ _ _ _ h ↦ hfδ_inj h)]
        have hqc_eq' : q_can = ∑ y ∈ (Finset.range k).image f₁, ballIncR2 y e₂ γ₀ 1 := by
          dsimp only [q_can]; rw [Finset.sum_image (fun _ _ _ _ h ↦ hf₁_inj h)]
        have havg_q : latticeCellAvgLoc δ (q : Plane → Plane)
              (δ • latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2) =
            latticeCellAvg δ q (δ • latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2) := rfl
        have havg_qc : latticeCellAvgLoc 1 (q_can : Plane → Plane) (latticePt triLattice m₁ n₁) =
            latticeCellAvg 1 q_can (latticePt triLattice m₁ n₁) := rfl
        rw [havg_q, havg_qc, hq_eq', hqc_eq', latticeCellAvg_sum, latticeCellAvg_sum]
        have hyδ : δ • latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2 ∈ δ • triLattice :=
          Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) _ _)
        have hy₁ : latticePt triLattice m₁ n₁ ∈ (1 : ℝ) • triLattice := by
          rw [one_smul]; exact latticePt_mem (Or.inr rfl) _ _
        by_cases hcond : n₁ = (ℓ : ℤ) ∧ 0 ≤ m₁ ∧ m₁ < (k : ℤ)
        · rcases hcond with ⟨rfl, hm10, hm1k⟩
          let j₁ : ℕ := m₁.toNat
          have hj₁_mem : j₁ ∈ Finset.range k := Finset.mem_range.mpr (by omega)
          have hmem₁ : latticePt triLattice m₁ (ℓ : ℤ) ∈ (Finset.range k).image f₁ := by
            rw [Finset.mem_image]; refine ⟨j₁, hj₁_mem, ?_⟩
            have hj_r : (j₁ : ℝ) = m₁ := by exact_mod_cast Int.toNat_of_nonneg hm10
            ext i; fin_cases i
            · simp [f₁, latticePt_triLattice, hj_r]; ring
            · simp [f₁, latticePt_triLattice, mul_comm]
          let jδ : ℕ := if l₀ = (ℓ : ℤ) then j₁ else k - 1 - j₁
          have hjδ_mem : jδ ∈ Finset.range k := by
            dsimp only [jδ]; split_ifs <;> rw [Finset.mem_range] <;> omega
          have hmemδ : δ • latticePt triLattice (φ (m₁, (ℓ : ℤ))).1 (φ (m₁, (ℓ : ℤ))).2 ∈
              (Finset.range k).image fδ := by
            rw [Finset.mem_image]; refine ⟨jδ, hjδ_mem, ?_⟩
            rcases hl₀ with rfl | rfl
            · have hl_ne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
              simp only [φ, fδ, jδ, hl_ne, ↓reduceIte, latticePt_triLattice]
              have hjr : ((k - 1 - j₁ : ℕ) : ℝ) = (k : ℝ) - 1 - m₁ := by
                have hj_i : (j₁ : ℤ) = m₁ := Int.toNat_of_nonneg hm10
                exact_mod_cast (by omega : ((k - 1 - j₁ : ℕ) : ℤ) = (k : ℤ) - 1 - m₁)
              have hc1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
                rw [Nat.cast_sub hℓ, Nat.cast_one]
              have hc2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                rw [Nat.cast_sub hk, Nat.cast_one]
              ext i; fin_cases i
              · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
                  Int.cast_natCast, Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
                  Matrix.cons_val_zero, smul_eq_mul, PiLp.neg_apply, mul_one, e₁_apply_zero,
                  Int.cast_sub, Int.cast_add]
                rw [hjr, hc1, hc2]; ring
              · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
                  Int.cast_natCast, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
                  Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, PiLp.neg_apply,
                  e₁_apply_one, mul_zero, add_zero, Int.cast_sub, Int.cast_add]
                rw [hc1]; ring
            · simp only [φ, fδ, jδ, ↓reduceIte, latticePt_triLattice]
              have hjr : (j₁ : ℝ) = m₁ := by exact_mod_cast Int.toNat_of_nonneg hm10
              ext i; fin_cases i
              · simp [hjr]; ring
              · simp; ring
          let yδ : Plane := δ • latticePt triLattice (φ (m₁, (ℓ : ℤ))).1 (φ (m₁, (ℓ : ℤ))).2
          let y₁ : Plane := latticePt triLattice m₁ (ℓ : ℤ)
          rw [← Finset.add_sum_erase _ _ hmemδ, ← Finset.add_sum_erase _ _ hmem₁,
            latticeCellAvg_ballIncR2_self hδ yδ e₂ γ₀,
            latticeCellAvg_ballIncR2_self one_pos y₁ e₂ γ₀]
          have hzδ : ∑ s ∈ ((Finset.range k).image fδ).erase yδ,
              latticeCellAvg δ (ballIncR2 s e₂ γ₀ δ) yδ = 0 := by
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            rw [Finset.mem_erase] at hs
            exact latticeCellAvg_ballIncR2_of_disjoint δ
              (disjoint_ball_of_mem_smul_lattice (Or.inr rfl) hδ (hSδ hs.2) hyδ hs.1) _ _
          have hz₁ : ∑ s ∈ ((Finset.range k).image f₁).erase y₁,
              latticeCellAvg 1 (ballIncR2 s e₂ γ₀ 1) y₁ = 0 := by
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            rw [Finset.mem_erase] at hs
            exact latticeCellAvg_ballIncR2_of_disjoint 1
              (disjoint_ball_of_mem_smul_lattice (Or.inr rfl) one_pos (hS₁ hs.2) hy₁ hs.1) _ _
          rw [hzδ, hz₁, add_zero]
        · have hzδ : ∑ s ∈ (Finset.range k).image fδ,
              latticeCellAvg δ (ballIncR2 s e₂ γ₀ δ)
                (δ • latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2) = 0 := by
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hne : s ≠ δ • latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2 := by
              intro heq; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
              rw [Finset.mem_range] at hj
              have h0 := congrArg (fun v : Plane ↦ v 0) heq
              have h1 := congrArg (fun v : Plane ↦ v 1) heq
              rcases hl₀ with rfl | rfl
              · have hl_ne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
                simp only [fδ, φ, hl_ne, ↓reduceIte, latticePt_triLattice, PiLp.add_apply,
                  PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e₁_apply_zero,
                  e₁_apply_one, smul_eq_mul, mul_one, mul_zero, add_zero, Int.cast_neg,
                  Int.cast_one] at h0 h1
                have hs3 : (δ * √3 : ℝ) ≠ 0 := by positivity
                have hn_eq : n₁ = (ℓ : ℤ) := by
                  have h_cast : (((ℓ - 1 : ℕ) : ℤ) : ℝ) = (ℓ : ℝ) - 1 := by
                    rw [Int.cast_natCast, Nat.cast_sub hℓ, Nat.cast_one]
                  have : (n₁ - (ℓ : ℝ)) * (δ * √3) = 0 := by
                    rw [Int.cast_sub, Int.cast_add, h_cast] at h1; linarith
                  have : (n₁ : ℝ) = ℓ := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs3)
                  exact_mod_cast this
                subst hn_eq
                have h2d : (2 * δ : ℝ) ≠ 0 := by positivity
                have hm_eq : m₁ = ((k - 1 - j : ℕ) : ℤ) := by
                  have hc1 : (((ℓ - 1 : ℕ) : ℤ) : ℝ) = (ℓ : ℝ) - 1 := by
                    rw [Int.cast_natCast, Nat.cast_sub hℓ, Nat.cast_one]
                  have hc2 : (((k - 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) - 1 := by
                    rw [Int.cast_natCast, Nat.cast_sub hk, Nat.cast_one]
                  have : ((m₁ : ℝ) - ((k : ℝ) - 1 - (j : ℝ))) * (2 * δ) = 0 := by
                    rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_sub, Int.cast_add,
                      hc1, hc2, Int.cast_natCast, Int.cast_natCast] at h0
                    linarith
                  have : (m₁ : ℝ) = ((k - 1 - j : ℕ) : ℝ) := by
                    rw [Nat.cast_sub (by omega), Nat.cast_sub hk, Nat.cast_one]
                    linarith [sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h2d)]
                  exact_mod_cast this
                exact hcond ⟨rfl, by omega, by omega⟩
              · simp only [fδ, φ, ↓reduceIte, latticePt_triLattice, PiLp.add_apply,
                  PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e₁_apply_zero,
                  e₁_apply_one, smul_eq_mul, mul_one, mul_zero, add_zero] at h0 h1
                have hs3 : (δ * √3 : ℝ) ≠ 0 := by positivity
                have hn_eq : n₁ = (ℓ : ℤ) := by
                  have : (n₁ - (ℓ : ℝ)) * (δ * √3) = 0 := by push_cast at h1; linarith
                  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs3)
                subst hn_eq
                have h2d : (2 * δ : ℝ) ≠ 0 := by positivity
                have hm_eq : m₁ = (j : ℤ) := by
                  have : ((m₁ : ℝ) - j) * (2 * δ) = 0 := by push_cast at h0; linarith
                  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h2d)
                exact hcond ⟨rfl, by omega, by omega⟩
            exact latticeCellAvg_ballIncR2_of_disjoint δ
              (disjoint_ball_of_mem_smul_lattice (Or.inr rfl) hδ (hSδ hs) hyδ hne) _ _
          have hz₁ : ∑ s ∈ (Finset.range k).image f₁,
              latticeCellAvg 1 (ballIncR2 s e₂ γ₀ 1) (latticePt triLattice m₁ n₁) = 0 := by
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hne : s ≠ latticePt triLattice m₁ n₁ := by
              intro heq; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
              rw [Finset.mem_range] at hj
              have h0 := congrArg (fun v : Plane ↦ v 0) heq
              have h1 := congrArg (fun v : Plane ↦ v 1) heq
              simp only [f₁, latticePt_triLattice, PiLp.add_apply, PiLp.smul_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, e₁_apply_zero, e₁_apply_one,
                smul_eq_mul, mul_one, mul_zero, add_zero] at h0 h1
              have hs3 : (√3 : ℝ) ≠ 0 := by positivity
              have hn_eq : n₁ = (ℓ : ℤ) := by
                exact_mod_cast mul_left_cancel₀ hs3 (h1.symm.trans (mul_comm _ _))
              subst hn_eq
              have h0' : (ℓ : ℝ) + 2 * (j : ℝ) = 2 * (m₁ : ℝ) + (ℓ : ℝ) := by simpa using h0
              have hm_eq : m₁ = (j : ℤ) := by exact_mod_cast (by linarith : (m₁ : ℝ) = j)
              exact hcond ⟨rfl, by omega, by omega⟩
            exact latticeCellAvg_ballIncR2_of_disjoint 1
              (disjoint_ball_of_mem_smul_lattice (Or.inr rfl) one_pos (hS₁ hs) hy₁ hne) _ _
          rw [hzδ, hz₁]
      rw [hband_avg, hq_cell]
    rcases hl₀ with rfl | rfl
    · have hl_ne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
      have h_pt : δ • latticePt triLattice (φ (m, l)).1 (φ (m, l)).2 =
          δ • (latticePt triLattice (a + m₀ + (k - 1 : ℕ)) (b + (ℓ - 1 : ℕ)) -
            latticePt triLattice m l) := by
        simp only [φ, hl_ne, ↓reduceIte]
        congr 1
        rw [latticePt_triLattice, latticePt_triLattice, latticePt_triLattice]
        have hc1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
        have hc2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
        ext i; fin_cases i
        · simp [hc1, hc2]; ring
        · simp [hc1]; ring
      rw [h_pt]
      refine fullSpaceStressLoc_reflect_scale hδ fun m₁ n₁ ↦ ?_
      have h1 : latticePt triLattice (a + m₀ + (k - 1 : ℕ) - m₁) (b + (ℓ - 1 : ℕ) - n₁) =
          latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2 := by
        simp only [φ, hl_ne, ↓reduceIte]
      rw [h1]
      exact hq_avg m₁ n₁
    · have h_pt : δ • latticePt triLattice (φ (m, l)).1 (φ (m, l)).2 =
          δ • (latticePt triLattice (a + m₀) b + latticePt triLattice m l) := by
        simp only [φ, ↓reduceIte, latticePt_triLattice]
        ext i; fin_cases i
        · simp; ring
        · simp; ring
      rw [h_pt]
      refine fullSpaceStressLoc_translate_scale (Or.inr rfl) μ γ hδ fun m₁ n₁ ↦ ?_
      have h1 : latticePt triLattice (m₁ + (a + m₀)) (n₁ + b) =
          latticePt triLattice (φ (m₁, n₁)).1 (φ (m₁, n₁)).2 := by
        simp only [φ, ↓reduceIte]; congr 1; omega
      rw [h1]
      exact hq_avg m₁ n₁
  have h_pt_eq : ∀ m : ℤ,
      δ • latticePt triLattice (φ (m, (ℓ : ℤ))).1 (φ (m, (ℓ : ℤ))).2 =
        δ • latticePt triLattice a b + (l₀ : ℝ) • (δ • !₂[1, √3]) +
          (2 * ((if l₀ = (ℓ : ℤ) then m else ((k - 1 : ℕ) : ℤ) - m) + m₀ : ℝ) * δ) • e₁ := by
    intro m
    rcases hl₀ with rfl | rfl
    · have hl_ne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
      simp only [φ, hl_ne, ↓reduceIte, latticePt_triLattice]
      have hc1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
      have hc2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      ext i; fin_cases i
      · simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Fin.zero_eta, Fin.isValue,
          PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, Int.reduceNeg, Int.cast_neg,
          Int.cast_one, neg_smul, one_smul, PiLp.add_apply, PiLp.neg_apply, mul_one,
          e₁_apply_zero]
        rw [hc1, hc2]; ring
      · simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Fin.mk_one, Fin.isValue,
          PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_smul, one_smul, PiLp.add_apply,
          PiLp.neg_apply, e₁_apply_one, mul_zero, add_zero]
        rw [hc1]; ring
    · simp only [φ, ↓reduceIte, latticePt_triLattice]
      ext i; fin_cases i
      · simp; ring
      · simp; ring
  have hmax := fullSpaceStressLoc_bandRows_canonical_max hμ hγ₀ hγ hℓ hk
  ext q₁
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hq₁
    rcases mem_fullSpaceIncrements_of_mem_argminLoc hq₁ with rfl | ⟨ν, y, hν, hy, rfl⟩
    · exfalso
      have hy_pt : δ • latticePt triLattice (φ (-1, (ℓ : ℤ))).1 (φ (-1, (ℓ : ℤ))).2 ∈
          δ • triLattice := Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) _ _)
      have h0 := (zero_mem_fullSpaceArgminLoc_iff (Or.inr rfl) hγ₀ hδ p').mp hq₁ _ hy_pt
      rw [h_stress_eq (-1) (ℓ : ℤ), (hmax (-1) (ℓ : ℤ)).1 ⟨rfl, Or.inl rfl⟩,
        norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos.le] at h0
      linarith
    · rw [mem_fullSpaceArgminLoc_iff (Or.inr rfl) hμ hσ hγ₀ hδ p' hy hν] at hq₁
      rcases hq₁ with ⟨hν_eq, hmax_y, _⟩
      rcases (mem_smul_lattice_iff (Or.inr rfl)).mp hy with ⟨m', l', hy_def⟩
      rcases hφ_surj (m', l') with ⟨⟨m, l⟩, hml⟩
      have hm' : m' = (φ (m, l)).1 := congrArg Prod.fst hml.symm
      have hl' : l' = (φ (m, l)).2 := congrArg Prod.snd hml.symm
      have hy_eq : y = δ • latticePt triLattice (φ (m, l)).1 (φ (m, l)).2 := by
        rw [hy_def, hm', hl']
      have hl_edge : l = (ℓ : ℤ) ∧ (m = -1 ∨ m = (k : ℤ)) := by
        by_contra hnot
        have hlt := (hmax m l).2 hnot
        have hy_m1 : δ • latticePt triLattice (φ (-1, (ℓ : ℤ))).1 (φ (-1, (ℓ : ℤ))).2 ∈
            δ • triLattice := Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) _ _)
        have hle := hmax_y _ hy_m1
        rw [hy_eq, h_stress_eq m l] at hle
        rw [h_stress_eq (-1) (ℓ : ℤ), (hmax (-1) (ℓ : ℤ)).1 ⟨rfl, Or.inl rfl⟩,
          norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos.le] at hle
        dsimp only [Sℓ, M_max] at hle
        linarith
      rcases hl_edge with ⟨rfl, rfl | rfl⟩
      · have hs : fullSpaceStressLoc triLattice μ γ δ p' y = M_max • e₂ := by
          rw [hy_eq, h_stress_eq (-1) (ℓ : ℤ), (hmax (-1) (ℓ : ℤ)).1 ⟨rfl, Or.inl rfl⟩]
        have hdir : ν = e₂ := by
          rw [hν_eq, hs, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos.le,
            smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
        subst hdir
        rw [hy_eq, h_pt_eq (-1)]
        rcases hl₀ with rfl | rfl
        · right; have hne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
          have hc2 : (((k - 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) - 1 := by
            rw [Int.cast_natCast, Nat.cast_sub hk, Nat.cast_one]
          simp only [hne, ↓reduceIte]; congr 3
          rw [Int.cast_sub, hc2]; push_cast; ring
        · left; simp only [↓reduceIte]
      · have hs : fullSpaceStressLoc triLattice μ γ δ p' y = M_max • e₂ := by
          rw [hy_eq, h_stress_eq (k : ℤ) (ℓ : ℤ), (hmax (k : ℤ) (ℓ : ℤ)).1 ⟨rfl, Or.inr rfl⟩]
        have hdir : ν = e₂ := by
          rw [hν_eq, hs, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos.le,
            smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
        subst hdir
        rw [hy_eq, h_pt_eq (k : ℤ)]
        rcases hl₀ with rfl | rfl
        · left; have hne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
          have hc2 : (((k - 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) - 1 := by
            rw [Int.cast_natCast, Nat.cast_sub hk, Nat.cast_one]
          simp only [hne, ↓reduceIte]; congr 3
          rw [Int.cast_sub, hc2]; push_cast; ring
        · right; simp only [↓reduceIte]
  · intro hmem
    have hcase : ∀ m : ℤ, m = -1 ∨ m = (k : ℤ) →
        ballIncR2 (δ • latticePt triLattice (φ (m, (ℓ : ℤ))).1 (φ (m, (ℓ : ℤ))).2) e₂ γ₀ δ ∈
          fullSpaceArgminLoc triLattice μ σ_c γ γ₀ δ p' := by
      intro m hm
      have hy_pt : δ • latticePt triLattice (φ (m, (ℓ : ℤ))).1 (φ (m, (ℓ : ℤ))).2 ∈
          δ • triLattice := Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) _ _)
      rw [mem_fullSpaceArgminLoc_iff (Or.inr rfl) hμ hσ hγ₀ hδ p' hy_pt norm_e₂]
      have hs : fullSpaceStressLoc triLattice μ γ δ p'
          (δ • latticePt triLattice (φ (m, (ℓ : ℤ))).1 (φ (m, (ℓ : ℤ))).2) = M_max • e₂ := by
        rw [h_stress_eq m (ℓ : ℤ), (hmax m (ℓ : ℤ)).1 ⟨rfl, hm⟩]
      refine ⟨?_, fun y' hy' ↦ ?_, ?_⟩
      · rw [hs, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos.le, smul_smul,
          inv_mul_cancel₀ hM_pos.ne', one_smul]
      · rcases (mem_smul_lattice_iff (Or.inr rfl)).mp hy' with ⟨m', l', rfl⟩
        rcases hφ_surj (m', l') with ⟨⟨m₁, l₁⟩, hml⟩
        have hm' : m' = (φ (m₁, l₁)).1 := congrArg Prod.fst hml.symm
        have hl' : l' = (φ (m₁, l₁)).2 := congrArg Prod.snd hml.symm
        have hy'_eq : δ • latticePt triLattice m' l' =
            δ • latticePt triLattice (φ (m₁, l₁)).1 (φ (m₁, l₁)).2 := by rw [hm', hl']
        rw [hs, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos.le, hy'_eq,
          h_stress_eq m₁ l₁]
        by_cases h1 : l₁ = (ℓ : ℤ) ∧ (m₁ = -1 ∨ m₁ = (k : ℤ))
        · rw [(hmax m₁ l₁).1 h1, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos.le]
        · exact ((hmax m₁ l₁).2 h1).le
      · rw [hs, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos.le]
        exact hM_gt_thr.le
    rcases hmem with rfl | rfl
    · rcases hl₀ with rfl | rfl
      · convert hcase (k : ℤ) (Or.inr rfl) using 2
        rw [h_pt_eq (k : ℤ)]
        have hne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
        have hc2 : (((k - 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) - 1 := by
          rw [Int.cast_natCast, Nat.cast_sub hk, Nat.cast_one]
        simp only [hne, ↓reduceIte]; congr 2
        rw [Int.cast_sub, hc2]; push_cast; ring
      · convert hcase (-1) (Or.inl rfl) using 2
        rw [h_pt_eq (-1)]; simp only [↓reduceIte]
    · rcases hl₀ with rfl | rfl
      · convert hcase (-1) (Or.inl rfl) using 2
        rw [h_pt_eq (-1)]
        have hne : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
        have hc2 : (((k - 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) - 1 := by
          rw [Int.cast_natCast, Nat.cast_sub hk, Nat.cast_one]
        simp only [hne, ↓reduceIte]; congr 2
        rw [Int.cast_sub, hc2]; push_cast; ring
      · convert hcase (k : ℤ) (Or.inr rfl) using 2
        rw [h_pt_eq (k : ℤ)]; simp only [↓reduceIte]

/-- **Theorem 4.5 (`\label{thm:thickening_bands}`):**
For `Λ = triLattice`, `μ, σ_c, γ₀, δ > 0`, `γ = σ_c / μ + γ₀ / 4 ≥ γ₀`, any lattice offset
`x₀ ∈ δ • triLattice`, and `ℓ ≥ 1` full adjacent horizontal shear bands
`p = bandRowsAE x₀ e₂ γ₀ δ ℓ`, for every `k ≥ 1` the `k`-step permissible set `\Acal_k(p)`
consists precisely of `p` extended by a contiguous `k`-zone horizontal partial band aligned with
`e₁` and shear direction `e₂` along either adjacent row `l = -1` or `l = ℓ`. -/
theorem thickening_bands_triLattice {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ)
    {x₀ : Plane} (hx₀ : x₀ ∈ δ • triLattice) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let p := bandRowsAE x₀ e₂ γ₀ δ ℓ
    ∀ k : ℕ, 1 ≤ k →
      fullSpaceAcalLoc triLattice μ σ_c γ γ₀ δ k p =
        { p + (∑ j ∈ Finset.range k,
            ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
              (2 * ((j : ℤ) + m : ℝ) * δ) • e₁) e₂ γ₀ δ).1 |
          (m : ℤ) (l ∈ ({-1, (ℓ : ℤ)} : Set ℤ)) } := by
  intro p k hk
  have hB : ∀ m : ℕ, 1 ≤ m →
      fullSpaceBcalLoc triLattice μ σ_c γ γ₀ δ m p =
        { p + (∑ j ∈ Finset.range m,
            ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
              (2 * ((j : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ).1 |
          (m₀ : ℤ) (l ∈ ({-1, (ℓ : ℤ)} : Set ℤ)) } := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [fullSpaceBcalLoc_succ, fullSpaceBcalLoc_zero, Set.biUnion_singleton]
      ext p'
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨q, hq_min, rfl⟩, hne⟩
        rw [fullSpaceArgminLoc_bandRows_base hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hℓ] at hq_min
        rcases hq_min with ⟨m₀, l, hl, rfl⟩
        refine ⟨m₀, l, hl, ?_⟩
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Int.cast_zero, zero_add]
      · rintro ⟨m₀, l, hl, rfl⟩
        refine ⟨⟨ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
            (2 * (m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ, ?_, ?_⟩, ?_⟩
        · rw [fullSpaceArgminLoc_bandRows_base hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hℓ]
          exact ⟨m₀, l, hl, rfl⟩
        · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Int.cast_zero, zero_add]
        · intro heq
          have hq0 : ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
              (2 * (m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ = 0 := by
            apply Subtype.ext
            simpa using congrArg (· - p) heq
          exact ballIncR2_ne_zero _ norm_e₂ hγ₀.ne' hδ hq0
    | succ m hm ih =>
      rw [fullSpaceBcalLoc_succ, ih]
      ext p'
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ptilde, ⟨m₀, l, hl, rfl⟩, ⟨q, hq_min, rfl⟩, _⟩
        rw [fullSpaceArgminLoc_bandRows_step hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hℓ hm m₀ l hl] at hq_min
        rcases hq_min with rfl | rfl
        · refine ⟨m₀ - 1, l, hl, ?_⟩
          have h_idx : ∀ j : ℕ, (((j + 1 : ℕ) : ℤ) : ℝ) + ((m₀ - 1 : ℤ) : ℝ) =
              ((j : ℤ) : ℝ) + (m₀ : ℝ) := fun j ↦ by push_cast; ring
          have h0_idx : (((0 : ℕ) : ℤ) : ℝ) + ((m₀ - 1 : ℤ) : ℝ) =
              ((-1 : ℤ) : ℝ) + (m₀ : ℝ) := by norm_num; ring
          have hsum_eq : ∑ j ∈ Finset.range (m + 1),
                ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
                  (2 * ((j : ℤ) + (m₀ - 1 : ℤ) : ℝ) * δ) • e₁) e₂ γ₀ δ =
              (∑ j ∈ Finset.range m,
                ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
                  (2 * ((j : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ) +
                ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
                  (2 * ((-1 : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ := by
            rw [Finset.sum_range_succ']
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [h_idx j]
            · rw [h0_idx]
          rw [hsum_eq, AddSubgroup.coe_add, ← add_assoc]
        · refine ⟨m₀, l, hl, ?_⟩
          rw [Finset.sum_range_succ, AddSubgroup.coe_add, ← add_assoc]
      · rintro ⟨m₀, l, hl, rfl⟩
        refine ⟨p + (∑ j ∈ Finset.range m,
            ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
              (2 * ((j : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ).1,
          ⟨m₀, l, hl, rfl⟩, ⟨ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
            (2 * ((m : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ, ?_, ?_⟩, ?_⟩
        · rw [fullSpaceArgminLoc_bandRows_step hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hℓ hm m₀ l hl]
          exact Or.inr rfl
        · rw [Finset.sum_range_succ, AddSubgroup.coe_add, ← add_assoc]
        · intro heq
          have hq0 : ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
              (2 * ((m : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ = 0 := by
            apply Subtype.ext
            have h1 := congrArg (· - (p + (∑ j ∈ Finset.range m,
              ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
                (2 * ((j : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ).1)) heq
            simpa [Finset.sum_range_succ, AddSubgroup.coe_add] using h1
          exact ballIncR2_ne_zero _ norm_e₂ hγ₀.ne' hδ hq0
  induction k, hk using Nat.le_induction with
  | base =>
    rw [fullSpaceAcalLoc_succ, fullSpaceAcalLoc_zero, hB 1 le_rfl]
    have hloop : (⋃ ptilde ∈ ({p} : Set (Plane →ₘ[volume] Plane)),
        ((fun q : FullSpacePlasticity ↦ ptilde + q.1) ''
          fullSpaceArgminLoc triLattice μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}) = ∅ := by
      rw [Set.biUnion_singleton, Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨q, hq_min, hadd⟩, hx⟩
      rw [hx] at hadd
      have hq0 : q = 0 := by
        apply Subtype.ext
        simpa using congrArg (· - p) hadd
      rw [hq0, fullSpaceArgminLoc_bandRows_base hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hℓ] at hq_min
      rcases hq_min with ⟨m₀, l, _, heq⟩
      exact absurd heq (ballIncR2_ne_zero (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
        (2 * (m₀ : ℝ) * δ) • e₁) norm_e₂ hγ₀.ne' hδ)
    rw [hloop, Set.union_empty]
  | succ k hk ih =>
    rw [fullSpaceAcalLoc_succ, hB (k + 1) (by omega), ih]
    have hloop : (⋃ ptilde ∈ { p + (∑ j ∈ Finset.range k,
            ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
              (2 * ((j : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ).1 |
          (m₀ : ℤ) (l ∈ ({-1, (ℓ : ℤ)} : Set ℤ)) },
        ((fun q : FullSpacePlasticity ↦ ptilde + q.1) ''
          fullSpaceArgminLoc triLattice μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hx
      rcases hx with ⟨ptilde, ⟨m₀, l, hl, rfl⟩, ⟨q, hq_min, hadd⟩, hx⟩
      rw [hx] at hadd
      have hq0 : q = 0 := by
        apply Subtype.ext
        simpa using congrArg (· - (p + (∑ j ∈ Finset.range k,
          ballIncR2 (x₀ + (l : ℝ) • (δ • !₂[1, √3]) +
            (2 * ((j : ℤ) + m₀ : ℝ) * δ) • e₁) e₂ γ₀ δ).1)) hadd
      rw [hq0, fullSpaceArgminLoc_bandRows_step hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hℓ hk m₀ l hl] at hq_min
      rcases hq_min with heq | heq
      · exact absurd heq.symm (ballIncR2_ne_zero _ norm_e₂ hγ₀.ne' hδ)
      · exact absurd heq.symm (ballIncR2_ne_zero _ norm_e₂ hγ₀.ne' hδ)
    rw [hloop, Set.union_empty]

end Papers.arxiv_2609_37584.ShearBand.FullSpace

end
