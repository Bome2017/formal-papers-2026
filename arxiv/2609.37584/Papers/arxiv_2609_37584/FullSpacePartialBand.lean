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
import Papers.arxiv_2609_37584.FullSpaceTriEstimates

/-!
# Partial-Band Stress Maximum and Lattice Symmetry Reductions

This module establishes the lattice translation/scaling reductions for `fullSpaceStressLoc`,
the partial-row stress decomposition `partial_band_sum_eq`, and the canonical partial-band
stress-maximum characterization `fullSpaceStressLoc_bandRows_canonical_max` used to prove
Proposition 4.4 and Theorem 4.5 of Olbermann and Schönberger (`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.FullSpace.latticePt_add`, `ShearBand.FullSpace.fullSpaceStressLoc_translate_scale`,
  `ShearBand.FullSpace.latticeCellAvgLoc_scale_translate_fullRow`,
  `ShearBand.FullSpace.latticeCellAvgLoc_scale_translate_bandRows`: translation and `δ`-scaling
  reductions for `fullSpaceStressLoc`.
- `ShearBand.FullSpace.partial_band_sum_eq`: splitting of `ℓ` full rows plus a `k`-zone
  partial row on row `ℓ`.
- `ShearBand.FullSpace.fullSpaceStressLoc_bandRows_canonical_max`: strict stress-maximum
  characterization at both endpoints `m = -1` and `m = k` of row `ℓ` for canonical partial bands.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, Section 4.2):

- Lines 1265–1372 (`\label{prop:no_fattening_quad_lattice}` and `\label{thm:thickening_bands}`).

## Formalization notes

See `FullSpaceTriEstimates.lean`.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-- Shifting lattice coordinates `(m, n)` by `(a, b)` adds `latticePt Λ a b` to `latticePt Λ m n`.
-/
theorem latticePt_add {Λ : Set Plane} (hΛ : Λ = squareLattice ∨ Λ = triLattice)
    (m n a b : ℤ) :
    latticePt Λ (m + a) (n + b) = latticePt Λ a b + latticePt Λ m n := by
  rcases hΛ with rfl | rfl
  · rw [latticePt_squareLattice, latticePt_squareLattice, latticePt_squareLattice]
    ext i; fin_cases i <;> simp <;> ring
  · rw [latticePt_triLattice, latticePt_triLattice, latticePt_triLattice]
    ext i; fin_cases i <;> simp <;> ring

/-- Translation and scaling invariance of `fullSpaceStressLoc` under cell-average preservation. -/
theorem fullSpaceStressLoc_translate_scale {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {pδ p₁ : Plane → Plane} {a b : ℤ} {x' : Plane}
    (hp : ∀ m n : ℤ,
      latticeCellAvgLoc δ pδ (δ • latticePt Λ (m + a) (n + b)) =
        latticeCellAvgLoc 1 p₁ (latticePt Λ m n)) :
    fullSpaceStressLoc Λ μ γ δ pδ (δ • (latticePt Λ a b + x')) =
      fullSpaceStressLoc Λ μ γ 1 p₁ x' := by
  have h1s : ∀ m n : ℤ, (1 : ℝ) • latticePt Λ m n = latticePt Λ m n :=
    fun _ _ ↦ one_smul ℝ _
  change μ • (γ • e₂ + ∑' n : ℤ, ∑' m : ℤ,
      stressTerm δ (latticeCellAvgLoc δ pδ (δ • latticePt Λ m n)) (δ • latticePt Λ m n)
        (δ • (latticePt Λ a b + x'))) =
    μ • (γ • e₂ + ∑' n : ℤ, ∑' m : ℤ,
      stressTerm 1 (latticeCellAvgLoc 1 p₁ ((1 : ℝ) • latticePt Λ m n))
        ((1 : ℝ) • latticePt Λ m n) x')
  simp_rw [h1s]
  congr 2
  rw [← (Equiv.addRight b).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Equiv.coe_addRight, Equiv.coe_addRight, hp m n, stressTerm_smul_arg hδ,
    latticePt_add hΛ m n a b]
  have hdiff : (latticePt Λ a b + x') - (latticePt Λ a b + latticePt Λ m n) =
      x' - latticePt Λ m n := by abel
  have hmem : latticePt Λ a b + x' ∈ ball (latticePt Λ a b + latticePt Λ m n) 1 ↔
      x' ∈ ball (latticePt Λ m n) 1 := by
    simp [mem_ball, dist_eq_norm]
  change eshelbyGrad 1 (latticeCellAvgLoc 1 p₁ (latticePt Λ m n))
      ((latticePt Λ a b + x') - (latticePt Λ a b + latticePt Λ m n)) -
    (ball (latticePt Λ a b + latticePt Λ m n) 1).indicator
      (fun _ ↦ latticeCellAvgLoc 1 p₁ (latticePt Λ m n)) (latticePt Λ a b + x') =
    eshelbyGrad 1 (latticeCellAvgLoc 1 p₁ (latticePt Λ m n)) (x' - latticePt Λ m n) -
    (ball (latticePt Λ m n) 1).indicator
      (fun _ ↦ latticeCellAvgLoc 1 p₁ (latticePt Λ m n)) x'
  rw [hdiff]
  by_cases h : x' ∈ ball (latticePt Λ m n) 1 <;> simp [h, hmem]

/-- Cell-average reduction for `fullRowField` under lattice shift and `δ`-scaling. -/
theorem latticeCellAvgLoc_scale_translate_fullRow {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {δ : ℝ} (hδ : 0 < δ)
    {a b : ℤ} (ν : Plane) (γ₀ : ℝ) (m n : ℤ) :
    latticeCellAvgLoc δ (fullRowField (δ • latticePt Λ a b) ν γ₀ δ)
        (δ • latticePt Λ (m + a) (n + b)) =
      latticeCellAvgLoc 1 (fullRowField 0 ν γ₀ 1) (latticePt Λ m n) := by
  have hstepδ : ∀ j : ℤ, δ • latticePt Λ a b + (2 * (j : ℝ) * δ) • e₁ ∈ δ • Λ := by
    intro j
    rw [show δ • latticePt Λ a b + (2 * (j : ℝ) * δ) • e₁ =
        δ • (latticePt Λ a b + (2 * (j : ℝ)) • e₁) by module]
    refine Set.smul_mem_smul_set ?_
    rcases hΛ with rfl | rfl
    · exact add_mem_squareLattice (latticePt_mem (Or.inl rfl) a b)
        (two_mul_int_smul_e₁_mem_squareLattice j)
    · exact add_mem_triLattice (latticePt_mem (Or.inr rfl) a b)
        (two_mul_int_smul_e₁_mem_triLattice j)
  have hstep1 : ∀ j : ℤ, (0 : Plane) + (2 * (j : ℝ) * 1) • e₁ ∈ (1 : ℝ) • Λ := by
    intro j
    rw [zero_add, mul_one, one_smul]
    rcases hΛ with rfl | rfl
    · exact two_mul_int_smul_e₁_mem_squareLattice j
    · exact two_mul_int_smul_e₁_mem_triLattice j
  have hym : δ • latticePt Λ (m + a) (n + b) ∈ δ • Λ :=
    Set.smul_mem_smul_set (latticePt_mem hΛ (m + a) (n + b))
  have hy1 : latticePt Λ m n ∈ (1 : ℝ) • Λ := by
    rw [one_smul]; exact latticePt_mem hΛ m n
  rw [latticeCellAvgLoc_fullRowField hΛ hδ hstepδ ν γ₀ hym,
    latticeCellAvgLoc_fullRowField hΛ one_pos hstep1 ν γ₀ hy1]
  have heq_ex : (∃ j : ℤ, δ • latticePt Λ (m + a) (n + b) =
      δ • latticePt Λ a b + (2 * (j : ℝ) * δ) • e₁) ↔
      (∃ j : ℤ, latticePt Λ m n = 0 + (2 * (j : ℝ) * 1) • e₁) := by
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
    · have h1 : δ • latticePt Λ (m + a) (n + b) =
          δ • (latticePt Λ a b + (2 * (j : ℝ)) • e₁) := by rw [hj]; module
      have h2 := smul_right_injective Plane hδ.ne' h1
      rw [latticePt_add hΛ m n a b] at h2
      simpa using add_left_cancel h2
    · have h1 : latticePt Λ m n = (2 * (j : ℝ)) • e₁ := by simpa using hj
      rw [latticePt_add hΛ m n a b, h1]
      module
  by_cases h1 : ∃ j : ℤ, δ • latticePt Λ (m + a) (n + b) =
      δ • latticePt Λ a b + (2 * (j : ℝ) * δ) • e₁
  · have h2 : ∃ j : ℤ, latticePt Λ m n = 0 + (2 * (j : ℝ) * 1) • e₁ := heq_ex.mp h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ ∃ j : ℤ, latticePt Λ m n = 0 + (2 * (j : ℝ) * 1) • e₁ := mt heq_ex.mpr h1
    simp only [h1, h2, ↓reduceIte]

/-- Cell-average reduction for `bandRowsField` under lattice shift and `δ`-scaling. -/
theorem latticeCellAvgLoc_scale_translate_bandRows {δ : ℝ} (hδ : 0 < δ)
    {a b : ℤ} (ν : Plane) (γ₀ : ℝ) (ℓ : ℕ) (m n : ℤ) :
    latticeCellAvgLoc δ (bandRowsField (δ • latticePt triLattice a b) ν γ₀ δ ℓ)
        (δ • latticePt triLattice (m + a) (n + b)) =
      latticeCellAvgLoc 1 (bandRowsField 0 ν γ₀ 1 ℓ) (latticePt triLattice m n) := by
  have hxδ : δ • latticePt triLattice a b ∈ δ • triLattice :=
    Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) a b)
  have hx1 : (0 : Plane) ∈ (1 : ℝ) • triLattice := by
    rw [one_smul]; exact zero_mem_triLattice
  have hyδ : δ • latticePt triLattice (m + a) (n + b) ∈ δ • triLattice :=
    Set.smul_mem_smul_set (latticePt_mem (Or.inr rfl) (m + a) (n + b))
  have hy1 : latticePt triLattice m n ∈ (1 : ℝ) • triLattice := by
    rw [one_smul]; exact latticePt_mem (Or.inr rfl) m n
  rw [latticeCellAvgLoc_bandRowsField hδ hxδ ν γ₀ ℓ hyδ,
    latticeCellAvgLoc_bandRowsField one_pos hx1 ν γ₀ ℓ hy1]
  have heq_ex : (∃ l ∈ Finset.range ℓ, ∃ j : ℤ,
      δ • latticePt triLattice (m + a) (n + b) =
        δ • latticePt triLattice a b + (l : ℝ) • (δ • !₂[1, √3]) +
          (2 * (j : ℝ) * δ) • e₁) ↔
      (∃ l ∈ Finset.range ℓ, ∃ j : ℤ,
        latticePt triLattice m n =
          0 + (l : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j : ℝ) * 1) • e₁) := by
    constructor <;> rintro ⟨l, hl, j, hj⟩ <;> refine ⟨l, hl, j, ?_⟩
    · have h1 : δ • latticePt triLattice (m + a) (n + b) =
          δ • (latticePt triLattice a b +
            ((l : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)) := by rw [hj]; module
      have h2 := smul_right_injective Plane hδ.ne' h1
      rw [latticePt_add (Or.inr rfl) m n a b] at h2
      simpa using add_left_cancel h2
    · have h1 : latticePt triLattice m n = (l : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁ := by
        simpa using hj
      rw [latticePt_add (Or.inr rfl) m n a b, h1]
      module
  by_cases h1 : ∃ l ∈ Finset.range ℓ, ∃ j : ℤ,
      δ • latticePt triLattice (m + a) (n + b) =
        δ • latticePt triLattice a b + (l : ℝ) • (δ • !₂[1, √3]) + (2 * (j : ℝ) * δ) • e₁
  · have h2 : ∃ l ∈ Finset.range ℓ, ∃ j : ℤ,
        latticePt triLattice m n =
          0 + (l : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j : ℝ) * 1) • e₁ := heq_ex.mp h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ ∃ l ∈ Finset.range ℓ, ∃ j : ℤ,
        latticePt triLattice m n =
          0 + (l : ℝ) • ((1 : ℝ) • !₂[1, √3]) + (2 * (j : ℝ) * 1) • e₁ := mt heq_ex.mpr h1
    simp only [h1, h2, ↓reduceIte]

/-- Decomposition of the stress of `ℓ` full rows plus a canonical `k`-zone partial row on row
`ℓ`. -/
theorem partial_band_sum_eq (μ γ γ₀ : ℝ) (ℓ k : ℕ) (m l : ℤ) :
    let q : FullSpacePlasticity :=
      ∑ j ∈ Finset.range k,
        ballIncR2 ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) e₂ γ₀ 1
    fullSpaceStressLoc triLattice μ γ 1
        ((bandRowsAE 0 e₂ γ₀ 1 ℓ + q.1 : Plane →ₘ[volume] Plane) : Plane → Plane)
        (latticePt triLattice m l) =
      fullSpaceStressLoc triLattice μ γ 1 (bandRowsField 0 e₂ γ₀ 1 ℓ) (latticePt triLattice m l) +
        (μ * γ₀) • ∑ j ∈ Finset.range k,
          stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
            (latticePt triLattice m l) := by
  classical
  intro q
  let p₁ : Plane → Plane := bandRowsField 0 e₂ γ₀ 1 ℓ
  let x : Plane := latticePt triLattice m l
  have hae : ((bandRowsAE 0 e₂ γ₀ 1 ℓ + q.1 : Plane →ₘ[volume] Plane) : Plane → Plane) =ᵐ[volume]
      fun z ↦ p₁ z + (q : Plane → Plane) z := by
    filter_upwards [AEEqFun.coeFn_add (bandRowsAE 0 e₂ γ₀ 1 ℓ) q.1,
      bandRowsAE_coeFn 0 e₂ γ₀ 1 ℓ] with z hz1 hz2
    simpa [p₁] using hz1.trans (congrArg (· + (q : Plane → Plane) z) hz2)
  rw [fullSpaceStressLoc_congr_ae triLattice μ γ 1 hae]
  have havg_add : ∀ y : Plane,
      latticeCellAvgLoc 1 (fun z ↦ p₁ z + (q : Plane → Plane) z) y =
        latticeCellAvgLoc 1 p₁ y + latticeCellAvg 1 q y := fun y ↦
    latticeCellAvgLoc_add (integrableOn_ball_bandRowsField 0 e₂ γ₀ 1 ℓ 1 y)
      (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall y 1) |>.mono_set ball_subset_closedBall)
  let f : ℕ → Plane := fun j ↦ (ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁
  have hfinj : Function.Injective f := by
    intro j₁ j₂ h
    have h0 := congrArg (fun v : Plane ↦ v 0) h
    simp only [f, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, e₁_apply_zero,
      smul_eq_mul, mul_one] at h0
    exact Nat.cast_injective (by linarith : (j₁ : ℝ) = j₂)
  let S : Finset Plane := (Finset.range k).image f
  have hS : (S : Set Plane) ⊆ (1 : ℝ) • triLattice := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨j, _, rfl⟩
    have hx0 : (0 : Plane) ∈ (1 : ℝ) • triLattice := by rw [one_smul]; exact zero_mem_triLattice
    have h := tri_row_step_mem hx0 ℓ j
    simpa [f] using h
  have hq_eq : q = ∑ y ∈ S, ballIncR2 y e₂ γ₀ 1 := by
    dsimp only [q, S]
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hfinj h)]
  have hq_avg : ∀ m' n' : ℤ,
      latticeCellAvg 1 q (latticePt triLattice m' n') =
        @ite _ (n' = ℓ ∧ 0 ≤ m' ∧ m' < (k : ℤ)) (Classical.propDecidable _) (γ₀ • e₂) 0 := by
    intro m' n'
    rw [hq_eq, latticeCellAvg_sum]
    have hym : latticePt triLattice m' n' ∈ (1 : ℝ) • triLattice := by
      rw [one_smul]; exact latticePt_mem (Or.inr rfl) m' n'
    split_ifs with hcond
    · rcases hcond with ⟨rfl, hm0, hmk⟩
      have hmem : latticePt triLattice m' (ℓ : ℤ) ∈ S := by
        rw [Finset.mem_image]
        refine ⟨m'.toNat, Finset.mem_range.mpr (by omega), ?_⟩
        have hm_r : (m'.toNat : ℝ) = (m' : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
        ext i; fin_cases i
        · simp [f, latticePt_triLattice, hm_r]; ring
        · simp [f, latticePt_triLattice, mul_comm]
      rw [← Finset.add_sum_erase S _ hmem]
      have hself : latticeCellAvg 1 (ballIncR2 (latticePt triLattice m' (ℓ : ℤ)) e₂ γ₀ 1)
          (latticePt triLattice m' (ℓ : ℤ)) = γ₀ • e₂ :=
        latticeCellAvg_ballIncR2_self one_pos (latticePt triLattice m' (ℓ : ℤ)) e₂ γ₀
      have hrest : ∑ s ∈ S.erase (latticePt triLattice m' (ℓ : ℤ)),
          latticeCellAvg 1 (ballIncR2 s e₂ γ₀ 1) (latticePt triLattice m' (ℓ : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_erase] at hs
        exact latticeCellAvg_ballIncR2_of_disjoint 1
          (disjoint_ball_of_mem_smul_lattice (Or.inr rfl) one_pos (hS hs.2) hym hs.1) _ _
      rw [hself, hrest, add_zero]
    · refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : s ≠ latticePt triLattice m' n' := by
        intro heq
        rw [Finset.mem_image] at hs
        rcases hs with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        have h0 := congrArg (fun v : Plane ↦ v 0) heq
        have h1 := congrArg (fun v : Plane ↦ v 1) heq
        simp only [f, latticePt_triLattice, PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, e₁_apply_zero, e₁_apply_one, smul_eq_mul,
          mul_one, mul_zero, add_zero] at h0 h1
        have hs3 : (√3 : ℝ) ≠ 0 := by positivity
        have hn_eq : n' = (ℓ : ℤ) := by
          exact_mod_cast mul_left_cancel₀ hs3 (h1.symm.trans (mul_comm _ _))
        subst hn_eq
        have h0' : (ℓ : ℝ) + 2 * (j : ℝ) = 2 * (m' : ℝ) + (ℓ : ℝ) := by simpa using h0
        have hm_eq : m' = (j : ℤ) := by exact_mod_cast (by linarith : (m' : ℝ) = j)
        exact hcond ⟨rfl, by omega, by omega⟩
      exact latticeCellAvg_ballIncR2_of_disjoint 1
        (disjoint_ball_of_mem_smul_lattice (Or.inr rfl) one_pos (hS hs) hym hne) _ _
  have h1s : ∀ m' n' : ℤ, (1 : ℝ) • latticePt triLattice m' n' = latticePt triLattice m' n' :=
    fun _ _ ↦ one_smul ℝ _
  have hrow_split : ∀ n' : ℤ,
      (∑' m' : ℤ, stressTerm 1 (latticeCellAvgLoc 1 (fun z ↦ p₁ z + (q : Plane → Plane) z)
          (latticePt triLattice m' n')) (latticePt triLattice m' n') x) =
        (∑' m' : ℤ, stressTerm 1 (latticeCellAvgLoc 1 p₁ (latticePt triLattice m' n'))
          (latticePt triLattice m' n') x) +
        (∑' m' : ℤ, stressTerm 1 (latticeCellAvg 1 q (latticePt triLattice m' n'))
          (latticePt triLattice m' n') x) := by
    intro n'
    simp_rw [havg_add, stressTerm_add]
    have hs1 : Summable (fun m' : ℤ ↦ stressTerm 1
        (latticeCellAvgLoc 1 p₁ (latticePt triLattice m' n'))
        (latticePt triLattice m' n') x) := by
      have h := summable_stressTerm_row (Or.inr rfl) one_pos (C := ‖γ₀ • e₂‖)
        (c := fun m' ↦ latticeCellAvgLoc 1 p₁ (latticePt triLattice m' n')) (fun m' ↦ ?_) n' x
      · exact h.congr fun m' ↦ by rw [one_smul]
      · have hx1 : (0 : Plane) ∈ (1 : ℝ) • triLattice := by
          rw [one_smul]; exact zero_mem_triLattice
        have hym : latticePt triLattice m' n' ∈ (1 : ℝ) • triLattice := by
          rw [one_smul]; exact latticePt_mem (Or.inr rfl) m' n'
        rw [latticeCellAvgLoc_bandRowsField one_pos hx1 e₂ γ₀ ℓ hym]
        split_ifs <;> simp
    have hs2 : Summable (fun m' : ℤ ↦ stressTerm 1
        (latticeCellAvg 1 q (latticePt triLattice m' n'))
        (latticePt triLattice m' n') x) := by
      have h := summable_stressTerm_row (Or.inr rfl) one_pos (C := ‖γ₀ • e₂‖)
        (c := fun m' ↦ latticeCellAvg 1 q (latticePt triLattice m' n')) (fun m' ↦ ?_) n' x
      · exact h.congr fun m' ↦ by rw [one_smul]
      · rw [hq_avg m' n']; split_ifs <;> simp
    exact hs1.tsum_add hs2
  let Nset : Finset ℤ := Finset.Icc 0 (ℓ : ℤ)
  have houter1 : ∀ n' : ℤ, n' ∉ Nset →
      (∑' m' : ℤ, stressTerm 1 (latticeCellAvgLoc 1 p₁ (latticePt triLattice m' n'))
        (latticePt triLattice m' n') x) = 0 := by
    intro n' hn'
    have h0 : ∀ m' : ℤ, latticeCellAvgLoc 1 p₁ (latticePt triLattice m' n') = 0 := by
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
        have hn_eq : n' = (l' : ℤ) := by
          exact_mod_cast mul_left_cancel₀ hs3 (h1.trans (mul_comm _ _))
        rw [Finset.mem_range] at hl'
        exact hn' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rfl
    simp [h0]
  have houter2 : ∀ n' : ℤ, n' ∉ Nset →
      (∑' m' : ℤ, stressTerm 1 (latticeCellAvg 1 q (latticePt triLattice m' n'))
        (latticePt triLattice m' n') x) = 0 := by
    intro n' hn'
    have h0 : ∀ m' : ℤ, latticeCellAvg 1 q (latticePt triLattice m' n') = 0 := by
      intro m'
      rw [hq_avg m' n']
      split_ifs with hcond
      · exfalso; exact hn' (Finset.mem_Icc.mpr ⟨by rw [hcond.1]; omega, hcond.1.le⟩)
      · rfl
    simp [h0]
  have hq_tsum : (∑' n' : ℤ, ∑' m' : ℤ,
      stressTerm 1 (latticeCellAvg 1 q (latticePt triLattice m' n'))
        (latticePt triLattice m' n') x) =
      γ₀ • ∑ j ∈ Finset.range k, stressTerm 1 e₂ (f j) x := by
    have h1 := fullSpaceStressLoc_sum_ballIncR2 (Or.inr rfl) 1 0 one_pos S hS
      (fun _ ↦ e₂) (fun _ ↦ γ₀) x
    rw [← hq_eq] at h1
    have h2 := fullSpaceStress_sum (Or.inr rfl) 1 0 one_pos S hS (fun _ ↦ e₂) (fun _ ↦ γ₀) x
    rw [← hq_eq] at h2
    have h3 := h1.trans h2
    change (1 : ℝ) • ((0 : ℝ) • e₂ + ∑' n' : ℤ, ∑' m' : ℤ,
        stressTerm 1 (latticeCellAvg 1 q ((1 : ℝ) • latticePt triLattice m' n'))
          ((1 : ℝ) • latticePt triLattice m' n') x) =
      (1 : ℝ) • ((0 : ℝ) • e₂ + ∑ y ∈ S, (eshelbyGrad 1 (γ₀ • e₂) (x - y) -
        (ball y 1).indicator (fun _ ↦ γ₀ • e₂) x)) at h3
    simp_rw [h1s] at h3
    simp only [zero_smul, zero_add, one_smul] at h3
    rw [h3, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hfinj h), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change stressTerm 1 (γ₀ • e₂) (f j) x = γ₀ • stressTerm 1 e₂ (f j) x
    exact stressTerm_smul_dir 1 γ₀ e₂ (f j) x
  change μ • (γ • e₂ + ∑' n' : ℤ, ∑' m' : ℤ,
      stressTerm 1 (latticeCellAvgLoc 1 (fun z ↦ p₁ z + (q : Plane → Plane) z)
        ((1 : ℝ) • latticePt triLattice m' n')) ((1 : ℝ) • latticePt triLattice m' n') x) =
    μ • (γ • e₂ + ∑' n' : ℤ, ∑' m' : ℤ,
      stressTerm 1 (latticeCellAvgLoc 1 p₁ ((1 : ℝ) • latticePt triLattice m' n'))
        ((1 : ℝ) • latticePt triLattice m' n') x) +
    (μ * γ₀) • ∑ j ∈ Finset.range k, stressTerm 1 e₂ (f j) x
  simp_rw [h1s, hrow_split]
  have h1_sum : (∑' n' : ℤ, ∑' m' : ℤ, stressTerm 1 (latticeCellAvgLoc 1 p₁
        (latticePt triLattice m' n')) (latticePt triLattice m' n') x) =
      ∑ n' ∈ Nset, ∑' m' : ℤ, stressTerm 1 (latticeCellAvgLoc 1 p₁
        (latticePt triLattice m' n')) (latticePt triLattice m' n') x := by
    refine tsum_eq_sum houter1
  have h2_sum : (∑' n' : ℤ, ∑' m' : ℤ, stressTerm 1 (latticeCellAvg 1 q
        (latticePt triLattice m' n')) (latticePt triLattice m' n') x) =
      ∑ n' ∈ Nset, ∑' m' : ℤ, stressTerm 1 (latticeCellAvg 1 q
        (latticePt triLattice m' n')) (latticePt triLattice m' n') x := by
    refine tsum_eq_sum houter2
  have hall_sum : (∑' n' : ℤ, ((∑' m' : ℤ, stressTerm 1 (latticeCellAvgLoc 1 p₁
        (latticePt triLattice m' n')) (latticePt triLattice m' n') x) +
      (∑' m' : ℤ, stressTerm 1 (latticeCellAvg 1 q
        (latticePt triLattice m' n')) (latticePt triLattice m' n') x))) =
      ∑ n' ∈ Nset, ((∑' m' : ℤ, stressTerm 1 (latticeCellAvgLoc 1 p₁
        (latticePt triLattice m' n')) (latticePt triLattice m' n') x) +
      (∑' m' : ℤ, stressTerm 1 (latticeCellAvg 1 q
        (latticePt triLattice m' n')) (latticePt triLattice m' n') x)) := by
    refine tsum_eq_sum fun n' hn' ↦ ?_
    rw [houter1 n' hn', houter2 n' hn', add_zero]
  rw [hall_sum, Finset.sum_add_distrib, ← h1_sum, ← h2_sum, hq_tsum]
  module

private lemma sum_Icc_inv_sq_le (N : ℕ) :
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

private lemma triBandKernel_three_lt :
    ShearBand.Series.triBandKernel 3 < 1 / 160 := by
  have h1 := ShearBand.Series.two_mul_abs_triBandKernel_succ_lt (k := 1) le_rfl
  have h2 := ShearBand.Series.two_mul_abs_triBandKernel_succ_lt (k := 2) (by omega)
  have hp1 := ShearBand.Series.triBandKernel_pos_of_odd odd_one
  have hn2 := ShearBand.Series.triBandKernel_neg_of_even (by omega) even_two
  have hp3 : 0 < ShearBand.Series.triBandKernel 3 :=
    ShearBand.Series.triBandKernel_pos_of_odd ⟨1, rfl⟩
  rw [show (1 + 1 : ℕ) = 2 from rfl, abs_of_pos hp1, abs_of_neg hn2] at h1
  rw [show (2 + 1 : ℕ) = 3 from rfl, abs_of_neg hn2, abs_of_pos hp3] at h2
  have hf1_lt : ShearBand.Series.triBandKernel 1 < 1 / 40 := ShearBand.Series.triBandKernel_one_lt
  linarith

private lemma triBandKernel_odd_le_three {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d) :
    ShearBand.Series.triBandKernel d ≤ ShearBand.Series.triBandKernel 3 := by
  have hmono : ∀ s : ℕ, 1 ≤ s →
      ShearBand.Series.triBandKernel (2 * s + 1) ≤ ShearBand.Series.triBandKernel 3 := by
    intro s hs
    induction s with
    | zero => omega
    | succ s' ih =>
      rcases eq_or_lt_of_le hs with h1 | hgt
      · obtain rfl : s' = 0 := by omega
        exact le_rfl
      · have hih := ih (by omega)
        have hd1 := ShearBand.Series.abs_triBandKernel_succ_lt (by omega : 1 ≤ 2 * s' + 1)
        have hd2 := ShearBand.Series.abs_triBandKernel_succ_lt (by omega : 1 ≤ 2 * s' + 2)
        have hp1 := ShearBand.Series.triBandKernel_pos_of_odd (k := 2 * s' + 1) ⟨s', rfl⟩
        have hn2 := ShearBand.Series.triBandKernel_neg_of_even (k := 2 * (s' + 1))
          (by omega) ⟨s' + 1, two_mul (s' + 1)⟩
        have hp3 := ShearBand.Series.triBandKernel_pos_of_odd (k := 2 * (s' + 1) + 1)
          ⟨s' + 1, rfl⟩
        rw [show 2 * s' + 1 + 1 = 2 * (s' + 1) by ring] at hd1
        rw [show 2 * s' + 2 + 1 = 2 * (s' + 1) + 1 by ring] at hd2
        rw [show 2 * s' + 2 = 2 * (s' + 1) by ring] at hd2
        rw [abs_of_pos hp1, abs_of_neg hn2] at hd1
        rw [abs_of_neg hn2, abs_of_pos hp3] at hd2
        linarith
  obtain ⟨t, ht⟩ := hd
  have ht1 : 1 ≤ t := by omega
  simpa [ht] using hmono t ht1

private lemma sum_range_triBandKernel_add_nonpos_of_even :
    ∀ M k₀ : ℕ, 2 ≤ k₀ → Even k₀ →
      ∑ r ∈ Finset.range M, ShearBand.Series.triBandKernel (r + k₀) ≤ 0 := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro k₀ hk₀ hev
    rcases M with _ | _ | M'
    · simp
    · simp [(ShearBand.Series.triBandKernel_neg_of_even (by omega : 1 ≤ k₀) hev).le]
    · have hpair : ShearBand.Series.triBandKernel k₀ +
          ShearBand.Series.triBandKernel (k₀ + 1) < 0 := by
        have h1 := ShearBand.Series.triBandKernel_neg_of_even (by omega : 1 ≤ k₀) hev
        have h2 := ShearBand.Series.triBandKernel_pos_of_odd hev.add_one
        have hd := ShearBand.Series.abs_triBandKernel_succ_lt (by omega : 1 ≤ k₀)
        rw [abs_of_neg h1, abs_of_pos h2] at hd
        linarith
      have hrem := ih M' (by omega) (k₀ + 2) (by omega) (hev.add even_two)
      rw [Nat.add_comm M' 2, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [zero_add]
      have h1 : ShearBand.Series.triBandKernel (1 + k₀) =
          ShearBand.Series.triBandKernel (k₀ + 1) := congrArg _ (by omega)
      have h2 : ∑ x ∈ Finset.range M', ShearBand.Series.triBandKernel (2 + x + k₀) =
          ∑ r ∈ Finset.range M', ShearBand.Series.triBandKernel (r + (k₀ + 2)) :=
        Finset.sum_congr rfl fun x _ ↦ congrArg _ (by omega)
      rw [h1, h2]
      linarith

private abbrev canonPartialQ (γ₀ : ℝ) (ℓ k : ℕ) : FullSpacePlasticity :=
  ∑ j ∈ Finset.range k, ballIncR2 ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) e₂ γ₀ 1

private abbrev canonPartialP (γ₀ : ℝ) (ℓ k : ℕ) : Plane →ₘ[volume] Plane :=
  bandRowsAE 0 e₂ γ₀ 1 ℓ + (canonPartialQ γ₀ ℓ k).1

private abbrev canonTriS (ℓ : ℕ) : ℝ :=
  ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (r + 1)

private abbrev canonPartialMax (μ γ γ₀ : ℝ) (ℓ k : ℕ) : ℝ :=
  μ * (γ + γ₀ * (canonTriS ℓ + (1 / 8 : ℝ) *
    ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2))

private lemma tri_canonical_same_row
    {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    ∀ m : ℤ,
      ((m = -1 ∨ m = (k : ℤ)) →
        fullSpaceStressLoc triLattice μ γ 1 (canonPartialP γ₀ ℓ k)
            (latticePt triLattice m (ℓ : ℤ)) = canonPartialMax μ γ γ₀ ℓ k • e₂) ∧
      (m ≠ -1 ∧ m ≠ (k : ℤ) →
        ‖fullSpaceStressLoc triLattice μ γ 1 (canonPartialP γ₀ ℓ k)
            (latticePt triLattice m (ℓ : ℤ))‖ < canonPartialMax μ γ γ₀ ℓ k) := by
  intro m
  let Sℓ : ℝ := canonTriS ℓ
  let M_max : ℝ := canonPartialMax μ γ γ₀ ℓ k
  have hSℓ_pos : 0 < Sℓ := ShearBand.Series.sum_range_triBandKernel_pos hℓ
  have hSℓ_le : Sℓ ≤ ShearBand.Series.triBandKernel 1 :=
    (ShearBand.Series.sum_range_triBandKernel_nonneg_and_le ℓ).2
  have hf1_lt : ShearBand.Series.triBandKernel 1 < 1 / 40 := ShearBand.Series.triBandKernel_one_lt
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
  have hsum_k_ge1 : 1 ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.range_one, Finset.sum_singleton]
    have hnn : 0 ≤ ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    simp only [one_div] at hnn ⊢
    linarith
  have heq_p : fullSpaceStressLoc triLattice μ γ 1 (canonPartialP γ₀ ℓ k)
        (latticePt triLattice m (ℓ : ℤ)) =
      fullSpaceStressLoc triLattice μ γ 1 (bandRowsField 0 e₂ γ₀ 1 ℓ)
          (latticePt triLattice m (ℓ : ℤ)) +
        (μ * γ₀) • ∑ j ∈ Finset.range k,
          stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
            (latticePt triLattice m (ℓ : ℤ)) :=
    partial_band_sum_eq μ γ γ₀ ℓ k m (ℓ : ℤ)
  rw [heq_p, tri_full_bands_eval μ γ γ₀ ℓ m (ℓ : ℤ)]
  have hdiff_pt : ∀ j : ℕ, latticePt triLattice m (ℓ : ℤ) -
        ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) =
      !₂[2 * ((m : ℝ) - j) + (((ℓ : ℤ) : ℝ) - ℓ), √3 * (((ℓ : ℤ) : ℝ) - ℓ)] := fun j ↦ by
    ext i; fin_cases i <;> (simp [latticePt_triLattice]; ring)
  have hsame_row :
      ∑ j ∈ Finset.range k,
          stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
            (latticePt triLattice m (ℓ : ℤ)) =
        (∑ j ∈ Finset.range k,
          if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2)) • e₂ := by
    have hterm : ∀ j ∈ Finset.range k,
        stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
            (latticePt triLattice m (ℓ : ℤ)) =
          (if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2)) • e₂ := by
      intro j _
      by_cases hjm : (j : ℤ) = m
      · subst hjm
        have hmem : latticePt triLattice (j : ℤ) (ℓ : ℤ) ∈
            ball ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) 1 := by
          rw [mem_ball, dist_eq_norm, hdiff_pt j]
          have hz : !₂[2 * (((j : ℤ) : ℝ) - j) + (((ℓ : ℤ) : ℝ) - ℓ),
              √3 * (((ℓ : ℤ) : ℝ) - ℓ)] = (0 : Plane) := by
            ext i; fin_cases i <;> simp
          rw [hz, norm_zero]; exact zero_lt_one
        have hdiff0 : latticePt triLattice (j : ℤ) (ℓ : ℤ) -
            ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) = 0 := by
          rw [hdiff_pt j]; ext i; fin_cases i <;> simp
        change eshelbyGrad 1 e₂ (latticePt triLattice (j : ℤ) (ℓ : ℤ) -
            ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)) -
          (ball ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) 1).indicator (fun _ ↦ e₂)
            (latticePt triLattice (j : ℤ) (ℓ : ℤ)) = _
        rw [hdiff0, eshelbyGrad_ball (mem_ball_self zero_lt_one), indicator_of_mem hmem]
        simp only [↓reduceIte]; module
      · have hnot : latticePt triLattice m (ℓ : ℤ) ∉
            ball ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) 1 := by
          rw [mem_ball, dist_eq_norm, hdiff_pt j, not_lt]
          have h1 : 1 ≤ |(!₂[2 * ((m : ℝ) - j) + ((ℓ : ℝ) - ℓ),
              √3 * ((ℓ : ℝ) - ℓ)] : Plane) 0| := by
            simp only [Matrix.cons_val_zero, sub_self, add_zero, abs_mul,
              abs_of_pos (two_pos : (0 : ℝ) < 2)]
            have : (1 : ℝ) ≤ |(m : ℝ) - j| := by
              exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hjm))
            linarith
          exact h1.trans (by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (!₂[2 * ((m : ℝ) - j) + ((ℓ : ℝ) - ℓ),
                √3 * ((ℓ : ℝ) - ℓ)] : Plane) 0)
        have hnot0 : !₂[2 * ((m : ℝ) - j) + ((ℓ : ℝ) - ℓ), √3 * ((ℓ : ℝ) - ℓ)] ∉
            ball (0 : Plane) 1 := by
          rw [mem_ball_zero_iff, not_lt]
          have hdiff' := hdiff_pt j
          push_cast at hdiff'
          rw [← hdiff']
          rw [mem_ball, dist_eq_norm, not_lt] at hnot; exact hnot
        change eshelbyGrad 1 e₂ (latticePt triLattice m (ℓ : ℤ) -
            ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)) -
          (ball ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) 1).indicator (fun _ ↦ e₂)
            (latticePt triLattice m (ℓ : ℤ)) = _
        rw [indicator_of_notMem hnot, sub_zero, hdiff_pt j]
        have hnot0' : !₂[2 * ((m : ℝ) - j) + (((ℓ : ℤ) : ℝ) - ℓ),
            √3 * (((ℓ : ℤ) : ℝ) - ℓ)] ∉ ball (0 : Plane) 1 := by
          push_cast; exact hnot0
        rw [eshelbyGrad_e₂_compl_ball hnot0']
        simp only [hjm, ↓reduceIte]
        have hmj : (m : ℝ) - j ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hjm)
        ext i; fin_cases i
        · simp
        · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero, smul_eq_mul, Int.cast_natCast, sub_self, mul_zero,
            add_zero, e₂_apply_one, mul_one, one_pow]
          field_simp [hmj]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_smul]
  constructor
  · rintro (rfl | rfl)
    · rw [hsame_row]
      have hl_not : ¬ (0 ≤ (ℓ : ℤ) ∧ (ℓ : ℤ) < (ℓ : ℤ)) := by omega
      simp only [hl_not, ↓reduceDIte, show ((ℓ : ℤ) < 0) = False from eq_false (by omega),
        ↓reduceIte, show ((ℓ : ℤ) - ((ℓ : ℤ) - 1)).natAbs = 1 from by omega]
      have hsum_eq : ∑ j ∈ Finset.range k,
            (if (j : ℤ) = (-1 : ℤ) then -(1 / 2 : ℝ)
             else 1 / (8 * (((-1 : ℤ) : ℝ) - j) ^ 2)) =
          (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : (j : ℤ) ≠ (-1 : ℤ) := by omega
        simp only [hne, ↓reduceIte, Int.cast_neg, Int.cast_one]
        have hneg : (-1 : ℝ) - j = -((j : ℝ) + 1) := by ring
        rw [hneg, neg_sq]; field_simp
      rw [hsum_eq, smul_smul, ← add_smul]; congr 1; ring
    · rw [hsame_row]
      have hl_not : ¬ (0 ≤ (ℓ : ℤ) ∧ (ℓ : ℤ) < (ℓ : ℤ)) := by omega
      simp only [hl_not, ↓reduceDIte, show ((ℓ : ℤ) < 0) = False from eq_false (by omega),
        ↓reduceIte, show ((ℓ : ℤ) - ((ℓ : ℤ) - 1)).natAbs = 1 from by omega]
      have hsum_eq : ∑ j ∈ Finset.range k,
            (if (j : ℤ) = (k : ℤ) then -(1 / 2 : ℝ) else 1 / (8 * (((k : ℤ) : ℝ) - j) ^ 2)) =
          (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect
          (fun j ↦ (1 / 8 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2)) k]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hne : (j : ℤ) ≠ (k : ℤ) := by omega
        simp only [hne, ↓reduceIte, Int.cast_natCast]
        have hcast : ((k - 1 - j : ℕ) : ℝ) + 1 = (k : ℝ) - j := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hk, Nat.cast_one]; ring
        rw [hcast]; field_simp
      rw [hsum_eq, smul_smul, ← add_smul]; congr 1; ring
  · intro hm_ne
    rw [hsame_row]
    have hl_not : ¬ (0 ≤ (ℓ : ℤ) ∧ (ℓ : ℤ) < (ℓ : ℤ)) := by omega
    simp only [hl_not, ↓reduceDIte, show ((ℓ : ℤ) < 0) = False from eq_false (by omega),
      ↓reduceIte, show ((ℓ : ℤ) - ((ℓ : ℤ) - 1)).natAbs = 1 from by omega]
    have hsum_lt : (∑ j ∈ Finset.range k,
          if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2)) <
        (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
      by_cases hm_in : 0 ≤ m ∧ m < (k : ℤ)
      · let m₀ : ℕ := m.toNat
        have hm₀_eq : (m₀ : ℤ) = m := Int.toNat_of_nonneg hm_in.1
        have hm₀_mem : m₀ ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hm₀_mem]
        simp only [hm₀_eq, ↓reduceIte]
        have hpos_m : ∑ j ∈ (Finset.range k).erase m₀,
              (if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2)) ≤
            Real.pi ^ 2 / 24 := by
          let S₁ := (Finset.range k).filter (fun j : ℕ ↦ (j : ℤ) < m)
          let S₂ := (Finset.range k).filter (fun j : ℕ ↦ m < (j : ℤ))
          have hsplit : (Finset.range k).erase m₀ = S₁ ∪ S₂ := by
            ext j; simp only [S₁, S₂, Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
              Finset.mem_range]; omega
          have hdisj : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
          have hite : ∀ j ∈ (Finset.range k).erase m₀,
              (if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2)) =
              1 / (8 * ((m : ℝ) - j) ^ 2) := fun j hj ↦ by
            rw [Finset.mem_erase] at hj
            have hne : (j : ℤ) ≠ m := by omega
            simp only [hne, ↓reduceIte]
          rw [Finset.sum_congr rfl hite, hsplit, Finset.sum_union hdisj]
          have hS1_le : ∑ j ∈ S₁, 1 / (8 * ((m : ℝ) - j) ^ 2) ≤ Real.pi ^ 2 / 48 := by
            let N := m₀ + k + 1
            have hinj : Set.InjOn (fun j : ℕ ↦ (m - (j : ℤ)).toNat) S₁ := by
              intro x hx y hy h; rw [Finset.mem_coe, Finset.mem_filter] at hx hy
              dsimp only at h; omega
            calc ∑ j ∈ S₁, 1 / (8 * ((m : ℝ) - j) ^ 2)
                = (1 / 8 : ℝ) * ∑ s ∈ S₁.image (fun j : ℕ ↦ (m - (j : ℤ)).toNat),
                    (1 : ℝ) / (s : ℝ) ^ 2 := by
                  rw [Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h), Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  simp only [S₁, Finset.mem_filter] at hj
                  have hc : (((m - (j : ℤ)).toNat : ℕ) : ℝ) = (m : ℝ) - j := by
                    exact_mod_cast (by omega : ((m - (j : ℤ)).toNat : ℤ) = m - j)
                  rw [hc]; field_simp
              _ ≤ (1 / 8 : ℝ) * ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 := by
                  have hsub : ∑ s ∈ S₁.image (fun j : ℕ ↦ (m - (j : ℤ)).toNat),
                        (1 : ℝ) / (s : ℝ) ^ 2 ≤
                      ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
                    intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
                    simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
                    rw [Finset.mem_Icc]; omega
                  gcongr
              _ ≤ (1 / 8 : ℝ) * (Real.pi ^ 2 / 6) := by gcongr; exact sum_Icc_inv_sq_le N
              _ = Real.pi ^ 2 / 48 := by ring
          have hS2_le : ∑ j ∈ S₂, 1 / (8 * ((m : ℝ) - j) ^ 2) ≤ Real.pi ^ 2 / 48 := by
            let N := m₀ + k + 1
            have hinj : Set.InjOn (fun j : ℕ ↦ ((j : ℤ) - m).toNat) S₂ := by
              intro x hx y hy h; rw [Finset.mem_coe, Finset.mem_filter] at hx hy
              dsimp only at h; omega
            calc ∑ j ∈ S₂, 1 / (8 * ((m : ℝ) - j) ^ 2)
                = (1 / 8 : ℝ) * ∑ s ∈ S₂.image (fun j : ℕ ↦ ((j : ℤ) - m).toNat),
                    (1 : ℝ) / (s : ℝ) ^ 2 := by
                  rw [Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h), Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  simp only [S₂, Finset.mem_filter] at hj
                  have hc : ((((j : ℤ) - m).toNat : ℕ) : ℝ) = (j : ℝ) - m := by
                    exact_mod_cast (by omega : (((j : ℤ) - m).toNat : ℤ) = j - m)
                  rw [hc, show ((m : ℝ) - j) ^ 2 = ((j : ℝ) - m) ^ 2 by ring]; field_simp
              _ ≤ (1 / 8 : ℝ) * ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 := by
                  have hsub : ∑ s ∈ S₂.image (fun j : ℕ ↦ ((j : ℤ) - m).toNat),
                        (1 : ℝ) / (s : ℝ) ^ 2 ≤
                      ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
                    intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨j, hj, rfl⟩
                    simp only [S₂, Finset.mem_filter, Finset.mem_range] at hj
                    rw [Finset.mem_Icc]; omega
                  gcongr
              _ ≤ (1 / 8 : ℝ) * (Real.pi ^ 2 / 6) := by gcongr; exact sum_Icc_inv_sq_le N
              _ = Real.pi ^ 2 / 48 := by ring
          linarith
        have h16 := ShearBand.Series.one_div_16_lt_half_sub_pi_sq_div_24
        linarith
      · have hm_far : m ≤ -2 ∨ (k : ℤ) + 1 ≤ m := by omega
        have hite : ∀ j ∈ Finset.range k,
            (if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2)) =
            1 / (8 * ((m : ℝ) - j) ^ 2) := fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have hne : (j : ℤ) ≠ m := by omega
          simp only [hne, ↓reduceIte]
        rw [Finset.sum_congr rfl hite]
        rcases hm_far with hm_neg | hm_gt
        · have hle_2 : ∑ j ∈ Finset.range k, 1 / (8 * ((m : ℝ) - j) ^ 2) ≤
              (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hge : (j : ℝ) + 2 ≤ -(m : ℝ) + j := by
              have : (2 : ℝ) ≤ -(m : ℝ) := by exact_mod_cast (by omega : 2 ≤ -m)
              linarith
            have hsq : ((j : ℝ) + 2) ^ 2 ≤ ((m : ℝ) - j) ^ 2 := by
              have h1 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
              nlinarith
            rw [show (1 / 8 : ℝ) * (1 / ((j : ℝ) + 2) ^ 2) =
                1 / (8 * ((j : ℝ) + 2) ^ 2) by field_simp]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hlt_1 : ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 <
              ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
            refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, Finset.mem_range.mpr hk, ?_⟩
            · exact one_div_le_one_div_of_le (by positivity)
                (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
            · norm_num
          linarith
        · have hle_2 : ∑ j ∈ Finset.range k, 1 / (8 * ((m : ℝ) - j) ^ 2) ≤
              (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((k : ℝ) - j + 1) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hge : (k : ℝ) - j + 1 ≤ (m : ℝ) - j := by
              have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_gt
              linarith
            have hpos : (0 : ℝ) < (k : ℝ) - j + 1 := by
              have : (j : ℝ) ≤ k := by exact_mod_cast hj.le
              linarith
            have hsq : ((k : ℝ) - j + 1) ^ 2 ≤ ((m : ℝ) - j) ^ 2 := by nlinarith
            rw [show (1 / 8 : ℝ) * (1 / ((k : ℝ) - j + 1) ^ 2) =
                1 / (8 * ((k : ℝ) - j + 1) ^ 2) by field_simp]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hlt_1 : ∑ j ∈ Finset.range k, (1 : ℝ) / ((k : ℝ) - j + 1) ^ 2 <
              ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
            rw [← Finset.sum_range_reflect (fun j ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2) k]
            refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr hk, ?_⟩
            · rw [Finset.mem_range] at hj
              have hc : ((k - 1 - j : ℕ) : ℝ) + 1 = (k : ℝ) - j := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub hk, Nat.cast_one]; ring
              rw [hc]
              have hpos : (0 : ℝ) < (k : ℝ) - j := by
                have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
                linarith
              refine one_div_le_one_div_of_le (by positivity) ?_
              nlinarith
            · have hc : ((k - 1 - 0 : ℕ) : ℝ) + 1 = (k : ℝ) := by
                rw [Nat.sub_zero, Nat.cast_sub hk, Nat.cast_one]; ring
              rw [hc, Nat.cast_zero, sub_zero]
              have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
              refine one_div_lt_one_div_of_lt (by positivity) ?_
              have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
              nlinarith
          linarith
    have hpos_val : 0 < γ + γ₀ * (Sℓ + ∑ j ∈ Finset.range k,
          if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2)) := by
      have hmin_ge : -(1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range k,
          if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2) := by
        by_cases hm_in : 0 ≤ m ∧ m < (k : ℤ)
        · let m₀ := m.toNat
          have hm₀_eq : (m₀ : ℤ) = m := Int.toNat_of_nonneg hm_in.1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : m₀ < k))]
          simp only [hm₀_eq, ↓reduceIte]
          have hnn : 0 ≤ ∑ j ∈ (Finset.range k).erase m₀,
              if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2) :=
            Finset.sum_nonneg fun j hj ↦ by
              rw [Finset.mem_erase] at hj
              have hne : (j : ℤ) ≠ m := by omega
              simp only [hne, ↓reduceIte]; positivity
          linarith
        · have hnn : 0 ≤ ∑ j ∈ Finset.range k,
              if (j : ℤ) = m then -(1 / 2 : ℝ) else 1 / (8 * ((m : ℝ) - j) ^ 2) :=
            Finset.sum_nonneg fun j hj ↦ by
              rw [Finset.mem_range] at hj
              have hne : (j : ℤ) ≠ m := by omega
              simp only [hne, ↓reduceIte]; positivity
          linarith
      nlinarith
    rw [smul_smul, ← add_smul, norm_smul, norm_e₂, mul_one,
      Real.norm_of_nonneg (by nlinarith [mul_pos hμ hγ₀])]
    dsimp only [M_max, canonPartialMax, canonTriS]
    nlinarith [mul_pos hμ hγ₀]

private lemma tri_off_row_notMem_ball (m l : ℤ) (ℓ j : ℕ) (hll : l ≠ (ℓ : ℤ)) :
    latticePt triLattice m l ∉ ball ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) 1 := by
  have hdiff_pt : latticePt triLattice m l - ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) =
      !₂[2 * ((m : ℝ) - j) + (l - ℓ), √3 * (l - ℓ)] := by
    ext i; fin_cases i <;> (simp [latticePt_triLattice]; ring)
  rw [mem_ball, dist_eq_norm, not_lt, hdiff_pt]
  have h1 : 1 ≤ |(!₂[2 * ((m : ℝ) - j) + (l - ℓ), √3 * (l - ℓ)] : Plane) 1| := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 3)]
    have hk1 : (1 : ℝ) ≤ |(l : ℝ) - ℓ| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hll)
    have hs3 : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  exact h1.trans (by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (!₂[2 * ((m : ℝ) - j) + (l - ℓ), √3 * (l - ℓ)] : Plane) 1)

private lemma tri_off_row_stressTerm_val (m l : ℤ) (ℓ j : ℕ) (hll : l ≠ (ℓ : ℤ)) :
    stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) (latticePt triLattice m l) =
      !₂[(-(2 * ((m : ℝ) - j) + (l - ℓ)) * (√3 * (l - ℓ))) /
          ((2 * ((m : ℝ) - j) + (l - ℓ)) ^ 2 + (√3 * (l - ℓ)) ^ 2) ^ 2,
        (1 / 2 : ℝ) * ShearBand.Series.aTerm (√3 * (l - ℓ))
          (2 * (m - (j : ℤ)) + (l - ℓ))] := by
  have hdiff_pt : latticePt triLattice m l - ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) =
      !₂[2 * ((m : ℝ) - j) + (l - ℓ), √3 * (l - ℓ)] := by
    ext i; fin_cases i <;> (simp [latticePt_triLattice]; ring)
  have hnot_ball := tri_off_row_notMem_ball m l ℓ j hll
  have hnot0_pt : !₂[2 * ((m : ℝ) - j) + (l - ℓ), √3 * (l - ℓ)] ∉ ball (0 : Plane) 1 := by
    rw [mem_ball_zero_iff, not_lt, ← hdiff_pt]
    rw [mem_ball, dist_eq_norm, not_lt] at hnot_ball
    exact hnot_ball
  change eshelbyGrad 1 e₂ (latticePt triLattice m l -
      ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)) -
    (ball ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) 1).indicator (fun _ ↦ e₂)
      (latticePt triLattice m l) = _
  rw [indicator_of_notMem hnot_ball, sub_zero, hdiff_pt, eshelbyGrad_e₂_compl_ball hnot0_pt]
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, one_pow]; field_simp
  · have h_int_cast : ((2 * (m - (j : ℤ)) + (l - (ℓ : ℤ)) : ℤ) : ℝ) =
        2 * ((m : ℝ) - j) + (l - ℓ) := by
      push_cast; ring
    simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, one_pow, ShearBand.Series.aTerm_def, h_int_cast]
    field_simp

private lemma tri_canonical_neg_one_lt
    {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (m : ℤ) :
    ‖fullSpaceStressLoc triLattice μ γ 1 (canonPartialP γ₀ ℓ k) (latticePt triLattice m (-1))‖ <
      canonPartialMax μ γ γ₀ ℓ k := by
  let Sℓ : ℝ := canonTriS ℓ
  let M_max : ℝ := canonPartialMax μ γ γ₀ ℓ k
  have hSℓ_pos : 0 < Sℓ := ShearBand.Series.sum_range_triBandKernel_pos hℓ
  have hll : (-1 : ℤ) ≠ (ℓ : ℤ) := by omega
  have heq_p := partial_band_sum_eq μ γ γ₀ ℓ k m (-1)
  rw [heq_p, tri_full_bands_eval μ γ γ₀ ℓ m (-1)]
  have hl_not : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < (ℓ : ℤ)) := by omega
  have hB_neg1 : (if _ : 0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < (ℓ : ℤ) then
        -(1 / 2 - Real.pi ^ 2 / 24) +
          (∑ r ∈ Finset.range (-1 : ℤ).toNat, ShearBand.Series.triBandKernel (r + 1)) +
          ∑ r ∈ Finset.range (ℓ - 1 - (-1 : ℤ).toNat), ShearBand.Series.triBandKernel (r + 1)
      else
        ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel
          (r + if (-1 : ℤ) < 0 then (-(-1 : ℤ)).natAbs
            else ((-1 : ℤ) - ((ℓ : ℤ) - 1)).natAbs)) = Sℓ := by
    simp only [hl_not, ↓reduceDIte, show ((-1 : ℤ) < 0) = True from eq_true (by omega),
      ↓reduceIte, show (-(-1 : ℤ)).natAbs = 1 from rfl]
    dsimp only [Sℓ]
  rw [hB_neg1]
  have hdiff_pt : ∀ j : ℕ, latticePt triLattice m (-1) -
        ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) =
      !₂[2 * ((m : ℝ) - j) + ((-1 : ℤ) - ℓ), √3 * ((-1 : ℤ) - ℓ)] := fun j ↦ by
    ext i; fin_cases i <;> (simp [latticePt_triLattice]; ring)
  let γ_eff : ℝ := γ + γ₀ * Sℓ
  let x_sh : Plane := !₂[2 * (m : ℝ) - ((ℓ : ℝ) + 1), -((ℓ : ℝ) + 1) * √3]
  have hx_mem : x_sh ∈ triLattice := by
    refine ⟨m, -((ℓ : ℤ) + 1), ?_⟩
    ext i; fin_cases i
    · simp [x_sh]; ring
    · simp [x_sh]; ring
  have hx_ne1 : x_sh ≠ (-2 : ℝ) • e₁ := by
    intro h
    have h1 := congrArg (fun v : Plane ↦ v 1) h
    simp only [x_sh, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
      e₁_apply_one, smul_eq_mul, mul_zero] at h1
    have : (0 : ℝ) < ((ℓ : ℝ) + 1) * √3 := by positivity
    linarith
  have hx_ne2 : x_sh ≠ (2 * (k : ℝ)) • e₁ := by
    intro h
    have h1 := congrArg (fun v : Plane ↦ v 1) h
    simp only [x_sh, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
      e₁_apply_one, smul_eq_mul, mul_zero] at h1
    have : (0 : ℝ) < ((ℓ : ℝ) + 1) * √3 := by positivity
    linarith
  have hgap := fullSpaceStress_band_gap_unit (Or.inr rfl) hμ hγ₀
    (by nlinarith : γ₀ ≤ γ_eff) hk hx_mem hx_ne1 hx_ne2
  have hS : ((Finset.range k).image (fun j : ℕ ↦ (2 * (j : ℝ)) • e₁) : Set Plane) ⊆
      (1 : ℝ) • triLattice := by
    intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨j, _, rfl⟩
    rw [one_smul]; exact two_mul_int_smul_e₁_mem_triLattice j
  have hfinj : Function.Injective (fun j : ℕ ↦ (2 * (j : ℝ)) • e₁) := by
    intro j₁ j₂ h
    have h0 := congrArg (fun v : Plane ↦ v 0) h
    simp only [PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one] at h0
    exact Nat.cast_injective (by linarith : (j₁ : ℝ) = j₂)
  have hb_eq : bandPlasticity k γ₀ 1 =
      ∑ y ∈ (Finset.range k).image (fun j : ℕ ↦ (2 * (j : ℝ)) • e₁),
        ballIncR2 y e₂ γ₀ 1 := by
    change ∑ j ∈ Finset.range k, ballIncR2 ((2 * (j : ℝ) * 1) • e₁) e₂ γ₀ 1 = _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hfinj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_one]
  have hlhs_eq : (μ * γ_eff) • e₂ + (μ * γ₀) • ∑ j ∈ Finset.range k,
        stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
          (latticePt triLattice m (-1)) =
      fullSpaceStress triLattice μ γ_eff 1 (bandPlasticity k γ₀ 1) x_sh := by
    rw [hb_eq, fullSpaceStress_sum (Or.inr rfl) μ γ_eff one_pos _ hS (fun _ ↦ e₂)
      (fun _ ↦ γ₀) x_sh, Finset.sum_image (fun _ _ _ _ h ↦ hfinj h)]
    rw [smul_add, smul_smul, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot_ball := tri_off_row_notMem_ball m (-1) ℓ j hll
    have hnot0_pt : !₂[2 * ((m : ℝ) - j) + ((-1 : ℤ) - ℓ), √3 * ((-1 : ℤ) - ℓ)] ∉
        ball (0 : Plane) 1 := by
      rw [mem_ball_zero_iff, not_lt, ← hdiff_pt j]
      rw [mem_ball, dist_eq_norm, not_lt] at hnot_ball
      exact hnot_ball
    have hsub : x_sh - (2 * (j : ℝ)) • e₁ =
        !₂[2 * ((m : ℝ) - j) + ((-1 : ℤ) - ℓ), √3 * ((-1 : ℤ) - ℓ)] := by
      ext i; fin_cases i
      · simp [x_sh]; ring
      · simp [x_sh]; ring
    have hnot_sh : x_sh ∉ ball ((2 * (j : ℝ)) • e₁) 1 := by
      rw [mem_ball, dist_eq_norm, hsub, not_lt]
      rw [mem_ball_zero_iff, not_lt] at hnot0_pt
      simpa using hnot0_pt
    have hst : stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
          (latticePt triLattice m (-1)) =
        eshelbyGrad 1 e₂ (latticePt triLattice m (-1) -
          ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)) := by
      change eshelbyGrad 1 e₂ (latticePt triLattice m (-1) -
          ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)) -
        (ball ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) 1).indicator (fun _ ↦ e₂)
          (latticePt triLattice m (-1)) = _
      rw [indicator_of_notMem hnot_ball, sub_zero]
    rw [hst, indicator_of_notMem hnot_sh, sub_zero, hsub, ← hdiff_pt j,
      eshelbyGrad_smul_dir, smul_smul]
  have hrhs_eq : fullSpaceStress triLattice μ γ_eff 1 (bandPlasticity k γ₀ 1)
        ((-2 : ℝ) • e₁) = M_max • e₂ := by
    rw [hb_eq, fullSpaceStress_sum (Or.inr rfl) μ γ_eff one_pos _ hS (fun _ ↦ e₂)
      (fun _ ↦ γ₀) ((-2 : ℝ) • e₁), Finset.sum_image (fun _ _ _ _ h ↦ hfinj h)]
    rw [smul_add, smul_smul]
    have hsum_k : ∑ j ∈ Finset.range k,
          (eshelbyGrad 1 (γ₀ • e₂) ((-2 : ℝ) • e₁ - (2 * (j : ℝ)) • e₁) -
            (ball ((2 * (j : ℝ)) • e₁) 1).indicator (fun _ ↦ γ₀ • e₂) ((-2 : ℝ) • e₁)) =
        (γ₀ * ((1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)) • e₂ := by
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnot_m2 : (-2 : ℝ) • e₁ ∉ ball ((2 * (j : ℝ)) • e₁) 1 := by
        rw [mem_ball, dist_eq_norm, show (-2 : ℝ) • e₁ - (2 * (j : ℝ)) • e₁ =
            (-(2 * ((j : ℝ) + 1))) • e₁ by module, norm_smul, norm_e₁, mul_one,
          Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hnot0_m2 : (-2 : ℝ) • e₁ - (2 * (j : ℝ)) • e₁ ∉ ball (0 : Plane) 1 := by
        rw [mem_ball_zero_iff, not_lt]; rw [mem_ball, dist_eq_norm, not_lt] at hnot_m2
        exact hnot_m2
      have hvec : (-2 : ℝ) • e₁ - (2 * (j : ℝ)) • e₁ = !₂[-2 * ((j : ℝ) + 1), 0] := by
        ext i; fin_cases i <;> simp; ring
      have hnot0_vec : !₂[-2 * ((j : ℝ) + 1), 0] ∉ ball (0 : Plane) 1 := by
        rw [← hvec]; exact hnot0_m2
      rw [indicator_of_notMem hnot_m2, sub_zero, eshelbyGrad_smul_dir, hvec,
        eshelbyGrad_e₂_compl_ball hnot0_vec]
      ext i; fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, mul_zero, e₂_apply_zero]
      · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_eq_mul, e₂_apply_one, mul_one, one_pow]
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hj1]; ring
    rw [hsum_k, smul_smul, ← add_smul]
    congr 1; dsimp only [γ_eff, M_max]; ring
  have hM_pos : 0 ≤ M_max := by
    dsimp only [M_max]
    exact mul_nonneg hμ.le (add_nonneg (hγ₀.le.trans hγ)
      (mul_nonneg hγ₀.le (add_nonneg hSℓ_pos.le (by positivity))))
  have hgap_pos : 0 < universalStressGap * μ * γ₀ :=
    mul_pos (mul_pos universalStressGap_pos hμ) hγ₀
  rw [show (μ * (γ + γ₀ * Sℓ)) • e₂ + (μ * γ₀) • ∑ j ∈ Finset.range k,
        stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
          (latticePt triLattice m (-1)) =
      (μ * γ_eff) • e₂ + (μ * γ₀) • ∑ j ∈ Finset.range k,
        stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
          (latticePt triLattice m (-1)) from rfl, hlhs_eq]
  rw [hrhs_eq, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hM_pos] at hgap
  linarith

private lemma tri_canonical_off_row_lt
    {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (m l : ℤ) (hll : l ≠ (ℓ : ℤ)) (hl_neg1 : l ≠ -1) :
    ‖fullSpaceStressLoc triLattice μ γ 1 (canonPartialP γ₀ ℓ k) (latticePt triLattice m l)‖ <
      canonPartialMax μ γ γ₀ ℓ k := by
  let Sℓ : ℝ := canonTriS ℓ
  let M_max : ℝ := canonPartialMax μ γ γ₀ ℓ k
  have hSℓ_pos : 0 < Sℓ := ShearBand.Series.sum_range_triBandKernel_pos hℓ
  have hSℓ_le : Sℓ ≤ ShearBand.Series.triBandKernel 1 :=
    (ShearBand.Series.sum_range_triBandKernel_nonneg_and_le ℓ).2
  have hf1_lt : ShearBand.Series.triBandKernel 1 < 1 / 40 := ShearBand.Series.triBandKernel_one_lt
  have hf3_lt : ShearBand.Series.triBandKernel 3 < 1 / 160 := triBandKernel_three_lt
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_sq_gt : 9 < Real.pi ^ 2 := by nlinarith
  have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith
  have hpi_4_lt : Real.pi ^ 4 < 100 := by
    have : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
    nlinarith
  have hsum_k_ge1 : 1 ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.range_one, Finset.sum_singleton]
    have hnn : 0 ≤ ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    simp only [one_div] at hnn ⊢
    linarith
  have hM_gt_8 : μ * (γ + γ₀ * (1 / 8)) < M_max := by
    dsimp only [M_max, canonPartialMax, canonTriS]
    nlinarith [mul_pos hμ hγ₀]
  have heq_p := partial_band_sum_eq μ γ γ₀ ℓ k m l
  rw [heq_p, tri_full_bands_eval μ γ γ₀ ℓ m l]
  have hterm_val : ∀ j : ℕ,
      stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) (latticePt triLattice m l) =
        !₂[(-(2 * ((m : ℝ) - j) + (l - ℓ)) * (√3 * (l - ℓ))) /
            ((2 * ((m : ℝ) - j) + (l - ℓ)) ^ 2 + (√3 * (l - ℓ)) ^ 2) ^ 2,
          (1 / 2 : ℝ) * ShearBand.Series.aTerm (√3 * (l - ℓ))
            (2 * (m - (j : ℤ)) + (l - ℓ))] := fun j ↦
    tri_off_row_stressTerm_val m l ℓ j hll
  let B : ℝ := if _ : 0 ≤ l ∧ l < (ℓ : ℤ) then
      -(1 / 2 - Real.pi ^ 2 / 24) +
        (∑ r ∈ Finset.range l.toNat, ShearBand.Series.triBandKernel (r + 1)) +
        ∑ r ∈ Finset.range (ℓ - 1 - l.toNat), ShearBand.Series.triBandKernel (r + 1)
    else
      ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel
        (r + if l < 0 then (-l).natAbs else (l - ((ℓ : ℤ) - 1)).natAbs)
  let X : ℝ := ∑ j ∈ Finset.range k,
    (-(2 * ((m : ℝ) - j) + (l - ℓ)) * (√3 * (l - ℓ))) /
      ((2 * ((m : ℝ) - j) + (l - ℓ)) ^ 2 + (√3 * (l - ℓ)) ^ 2) ^ 2
  let Y : ℝ := (1 / 2 : ℝ) * ∑ j ∈ Finset.range k,
    ShearBand.Series.aTerm (√3 * (l - ℓ)) (2 * (m - (j : ℤ)) + (l - ℓ))
  have hvec_eq : (μ * (γ + γ₀ * B)) • e₂ + (μ * γ₀) • ∑ j ∈ Finset.range k,
        stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
          (latticePt triLattice m l) =
      (μ * γ₀) • !₂[X, γ / γ₀ + B + Y] := by
    have hsum_xy : ∑ j ∈ Finset.range k,
          stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
            (latticePt triLattice m l) = !₂[X, Y] := by
      ext i; fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, WithLp.ofLp_sum, Finset.sum_apply, hterm_val,
          Matrix.cons_val_zero, X]
      · simp only [Fin.isValue, Fin.reduceFinMk, WithLp.ofLp_sum, Finset.sum_apply, hterm_val,
          Matrix.cons_val_one, Matrix.cons_val_zero, Y]
        rw [Finset.mul_sum]
    change (μ * (γ + γ₀ * B)) • e₂ + (μ * γ₀) • ∑ j ∈ Finset.range k,
        stressTerm 1 e₂ ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁)
          (latticePt triLattice m l) =
      (μ * γ₀) • !₂[X, γ / γ₀ + B + Y]
    rw [hsum_xy]
    ext i; fin_cases i
    · simp
    · simp; field_simp [hγ₀.ne']
  have hnorm_sq_eq : ‖(μ * γ₀) • !₂[X, γ / γ₀ + B + Y]‖ ^ 2 =
      (μ * γ₀) ^ 2 * (X ^ 2 + (γ / γ₀ + B + Y) ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (mul_pos hμ hγ₀).le,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hB_ge : -(1 / 2 - Real.pi ^ 2 / 24) ≤ B := by
    dsimp only [B]
    by_cases hl_in : 0 ≤ l ∧ l < (ℓ : ℤ)
    · simp only [hl_in.1, hl_in.2, and_self, ↓reduceDIte]
      have hs1 := ShearBand.Series.sum_range_triBandKernel_nonneg_and_le l.toNat
      have hs2 := ShearBand.Series.sum_range_triBandKernel_nonneg_and_le (ℓ - 1 - l.toNat)
      linarith [hs1.1, hs2.1]
    · simp only [hl_in, ↓reduceDIte]
      have hpos_c := ShearBand.Series.half_sub_pi_sq_div_24_sub_three_triBandKernel_one_pos
      by_cases hl0 : l < 0
      · simp only [hl0, ↓reduceIte]
        have hgt := tri_band_sum_gt_neg_f1 ℓ (-l).natAbs hℓ (by omega)
        linarith
      · simp only [hl0, ↓reduceIte]
        have hgt := tri_band_sum_gt_neg_f1 ℓ (l - ((ℓ : ℤ) - 1)).natAbs hℓ (by omega)
        linarith
  have hB_le_Sℓ : B ≤ Sℓ := by
    dsimp only [B]
    by_cases hl_in : 0 ≤ l ∧ l < (ℓ : ℤ)
    · simp only [hl_in.1, hl_in.2, and_self, ↓reduceDIte]
      have hs1 := ShearBand.Series.sum_range_triBandKernel_nonneg_and_le l.toNat
      have hs2 := ShearBand.Series.sum_range_triBandKernel_nonneg_and_le (ℓ - 1 - l.toNat)
      have hpos_c := ShearBand.Series.half_sub_pi_sq_div_24_sub_three_triBandKernel_one_pos
      linarith [hs1.2, hs2.2, hSℓ_pos]
    · simp only [hl_in, ↓reduceDIte]
      by_cases hl0 : l < 0
      · simp only [hl0, ↓reduceIte]
        exact (ShearBand.Series.sum_range_triBandKernel_add_lt hℓ (by omega : 2 ≤ (-l).natAbs)).le
      · simp only [hl0, ↓reduceIte]
        exact (ShearBand.Series.sum_range_triBandKernel_add_lt hℓ
          (by omega : 2 ≤ (l - ((ℓ : ℤ) - 1)).natAbs)).le
  have hr_ge1 : 1 ≤ γ / γ₀ := (one_le_div hγ₀).mpr hγ
  have hM_pos1 : 0 ≤ μ * (γ + γ₀ * (1 / 8)) :=
    mul_nonneg hμ.le (add_nonneg (hγ₀.le.trans hγ) (mul_nonneg hγ₀.le (by norm_num)))
  have hM_pos2 : 0 ≤ M_max := hM_pos1.trans hM_gt_8.le
  have hM_sq : (μ * γ₀) ^ 2 * (γ / γ₀ + 1 / 8) ^ 2 < M_max ^ 2 := by
    have h1 : (μ * γ₀) * (γ / γ₀ + 1 / 8) = μ * (γ + γ₀ * (1 / 8)) := by
      field_simp [hγ₀.ne']
    rw [← mul_pow, h1]
    nlinarith only [hM_gt_8, hM_pos1, hM_pos2]
  let d : ℤ := (ℓ : ℤ) - l
  have hd_ne : d ≠ 0 := by dsimp only [d]; omega
  rcases Int.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht_ne : t ≠ 0 := by intro h; apply hd_ne; rw [ht, h]; ring
    have hbd := partial_even_row_bounds (k := k) (m - t) t ht_ne
    have hX_eq : X = (1 / 8 : ℝ) * ∑ j ∈ Finset.range k,
        (-2 * (((m - t : ℤ) : ℝ) - j) * (-(t : ℝ) * √3)) /
          ((((m - t : ℤ) : ℝ) - j) ^ 2 + (-(t : ℝ) * √3) ^ 2) ^ 2 := by
      dsimp only [X]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd_r : (l : ℝ) - ℓ = -(2 * (t : ℝ)) := by
        exact_mod_cast (by omega : l - (ℓ : ℤ) = -(2 * t))
      rw [hd_r, Int.cast_sub]
      have hl1 : 2 * ((m : ℝ) - j) + -(2 * (t : ℝ)) = 2 * ((m : ℝ) - t - j) := by ring
      rw [hl1]; field_simp; ring
    have hY_eq : Y = (1 / 8 : ℝ) * ∑ j ∈ Finset.range k,
        ShearBand.Series.aTerm (-(t : ℝ) * √3) ((m - t) - j) := by
      dsimp only [Y]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd_r : (l : ℝ) - ℓ = -(2 * (t : ℝ)) := by
        exact_mod_cast (by omega : l - (ℓ : ℤ) = -(2 * t))
      have hd_r2 : (l : ℤ) - (ℓ : ℤ) = -(2 * t) := by omega
      simp only [ShearBand.Series.aTerm_def]
      rw [hd_r, hd_r2]
      push_cast
      have hl1 : 2 * ((m : ℝ) - j) + -(2 * (t : ℝ)) = 2 * ((m : ℝ) - t - j) := by ring
      rw [hl1]; field_simp; ring
    have hX_sq : X ^ 2 ≤ (1 / 50 : ℝ) := by
      have h1 := hbd.1; rw [← hX_eq] at h1
      have h2 : X ^ 2 ≤ (√3 * Real.pi ^ 2 / 128) ^ 2 := by
        rw [← sq_abs X]; nlinarith [abs_nonneg X]
      have h3 : (√3 * Real.pi ^ 2 / 128) ^ 2 = 3 * Real.pi ^ 4 / 16384 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [h3] at h2; linarith
    have hY_le : Y ≤ (1 / 20 : ℝ) := by
      have h1 := hbd.2.1; rw [← hY_eq] at h1
      split_ifs at h1 <;> linarith only [h1]
    have hY_ge : -(1 / 24 + Real.pi ^ 2 / 192) ≤ Y := by
      have h1 := hbd.2.2; rw [← hY_eq] at h1; exact h1
    have hu_pos : 0 ≤ γ / γ₀ + B + Y := by
      linarith only [hr_ge1, hB_ge, hY_ge, hpi_sq_gt, hpi_sq_lt]
    have hu_le : γ / γ₀ + B + Y ≤ γ / γ₀ + 3 / 40 := by
      linarith only [hB_le_Sℓ, hSℓ_le, hf1_lt, hY_le]
    have hdiff_sq : X ^ 2 + (γ / γ₀ + B + Y) ^ 2 < (γ / γ₀ + 1 / 8) ^ 2 := by
      have hsq_le : (γ / γ₀ + B + Y) ^ 2 ≤ (γ / γ₀ + 3 / 40) ^ 2 := by
        nlinarith only [hu_pos, hu_le]
      nlinarith only [hX_sq, hsq_le, hr_ge1]
    rw [hvec_eq]
    exact (sq_lt_sq₀ (norm_nonneg _) hM_pos2).mp
      (by rw [hnorm_sq_eq]; nlinarith only [hM_sq, hdiff_sq, sq_pos_of_pos (mul_pos hμ hγ₀)])
  · have hd_odd : Odd d.natAbs := by
      have : d.natAbs % 2 = 1 := by omega
      exact Nat.odd_iff.mpr this
    have hbd := partial_odd_row_bounds hk (m - t) d hd_odd
    have hX_eq : X = (1 / 2 : ℝ) * ∑ j ∈ Finset.range k,
        (-2 * (2 * (((m - t : ℤ) : ℝ) - j) - 1) * (-(d : ℝ) * √3)) /
          ((2 * (((m - t : ℤ) : ℝ) - j) - 1) ^ 2 + (-(d : ℝ) * √3) ^ 2) ^ 2 := by
      dsimp only [X]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd_r : (l : ℝ) - ℓ = -(d : ℝ) := by exact_mod_cast (by omega : l - (ℓ : ℤ) = -d)
      have hd_r2 : (d : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
      rw [hd_r, hd_r2, Int.cast_sub]
      have hl1 : 2 * ((m : ℝ) - j) + -(2 * (t : ℝ) + 1) = 2 * ((m : ℝ) - t - j) - 1 := by ring
      rw [hl1]; field_simp
    have hY_eq : Y = (1 / 2 : ℝ) * ∑ j ∈ Finset.range k,
        ShearBand.Series.aTerm (-(d : ℝ) * √3) (2 * ((m - t) - j) - 1) := by
      dsimp only [Y]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd_r : (l : ℝ) - ℓ = -(d : ℝ) := by exact_mod_cast (by omega : l - (ℓ : ℤ) = -d)
      have hd_z : l - (ℓ : ℤ) = -(2 * t + 1) := by omega
      simp only [ShearBand.Series.aTerm_def]
      rw [hd_r, hd_z]
      push_cast
      have hl1 : 2 * ((m : ℝ) - j) + -(2 * (t : ℝ) + 1) = 2 * ((m : ℝ) - t - j) - 1 := by ring
      have hd_r2 : (d : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
      rw [hd_r2, hl1]; field_simp
    have hY_ge : -(Real.pi ^ 2 / 32) ≤ Y := by
      have h1 := hbd.2.2; rw [← hY_eq] at h1; exact h1
    have hu_pos : 0 ≤ γ / γ₀ + B + Y := by
      linarith only [hr_ge1, hB_ge, hY_ge, hpi_sq_gt, hpi_sq_lt]
    have hX_sq_in : (0 ≤ m - t ∧ m - t ≤ (k : ℤ)) → X ^ 2 ≤ (0.165 : ℝ) := fun hin ↦ by
      have h1 := (hbd.1 hin).1; rw [← hX_eq] at h1
      have h2 : X ^ 2 ≤ (3 * √3 * Real.pi ^ 2 / 128) ^ 2 := by
        rw [← sq_abs X]; nlinarith only [abs_nonneg X, h1]
      have h3 : (3 * √3 * Real.pi ^ 2 / 128) ^ 2 = 27 * Real.pi ^ 4 / 16384 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [h3] at h2; linarith only [h2, hpi_4_lt]
    have hX_sq_out : ¬ (0 ≤ m - t ∧ m - t ≤ (k : ℤ)) → X ^ 2 ≤ (0.007 : ℝ) := fun hout ↦ by
      have h1 := (hbd.2.1 hout).1; rw [← hX_eq] at h1
      have h2 : X ^ 2 ≤ ((3 * √3 / 16) * (Real.pi ^ 2 / 8 - 1)) ^ 2 := by
        rw [← sq_abs X]; nlinarith only [abs_nonneg X, h1]
      have h_pi : Real.pi ^ 2 / 8 - 1 ≤ (1 / 4 : ℝ) := by linarith only [hpi_sq_lt]
      have h_pos : 0 ≤ Real.pi ^ 2 / 8 - 1 := by linarith only [hpi_sq_gt]
      have h_pos2 : 0 ≤ (3 * √3 / 16 : ℝ) := by positivity
      have h_ab : (3 * √3 / 16) * (Real.pi ^ 2 / 8 - 1) ≤ (3 * √3 / 16) * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left h_pi h_pos2
      have h_ab_nn : 0 ≤ (3 * √3 / 16) * (Real.pi ^ 2 / 8 - 1) := mul_nonneg h_pos2 h_pos
      have h3 : ((3 * √3 / 16) * (Real.pi ^ 2 / 8 - 1)) ^ 2 ≤
          ((3 * √3 / 16) * (1 / 4 : ℝ)) ^ 2 := by nlinarith only [h_ab, h_ab_nn]
      have h4 : ((3 * √3 / 16) * (1 / 4 : ℝ)) ^ 2 = 27 / 4096 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith only [h2, h3, h4]
    have hdiff_sq : X ^ 2 + (γ / γ₀ + B + Y) ^ 2 < (γ / γ₀ + 1 / 8) ^ 2 := by
      by_cases hl_in : 0 ≤ l ∧ l < (ℓ : ℤ)
      · have hB_ub : B ≤
            -(1 / 2 - Real.pi ^ 2 / 24 - 2 * ShearBand.Series.triBandKernel 1) := by
          dsimp only [B]; simp only [hl_in.1, hl_in.2, and_self, ↓reduceDIte]
          have hs1 := ShearBand.Series.sum_range_triBandKernel_nonneg_and_le l.toNat
          have hs2 := ShearBand.Series.sum_range_triBandKernel_nonneg_and_le (ℓ - 1 - l.toNat)
          linarith [hs1.2, hs2.2]
        have hfd_le : ShearBand.Series.triBandKernel d.natAbs ≤
            ShearBand.Series.triBandKernel 1 := by
          by_cases hd1 : d.natAbs = 1
          · rw [hd1]
          · have hd3 : 3 ≤ d.natAbs := by rcases hd_odd with ⟨s, hs⟩; omega
            have h3 := triBandKernel_odd_le_three hd_odd hd3
            have h12 := ShearBand.Series.abs_triBandKernel_succ_lt (k := 1) le_rfl
            have h23 := ShearBand.Series.abs_triBandKernel_succ_lt (k := 2) (by omega)
            have hp1 := ShearBand.Series.triBandKernel_pos_of_odd odd_one
            have hn2 := ShearBand.Series.triBandKernel_neg_of_even (by omega) even_two
            have hp3 : 0 < ShearBand.Series.triBandKernel 3 :=
              ShearBand.Series.triBandKernel_pos_of_odd ⟨1, rfl⟩
            rw [show (1 + 1 : ℕ) = 2 from rfl, abs_of_pos hp1, abs_of_neg hn2] at h12
            rw [show (2 + 1 : ℕ) = 3 from rfl, abs_of_neg hn2, abs_of_pos hp3] at h23
            linarith only [h3, h12, h23]
        have hpos_c := ShearBand.Series.half_sub_pi_sq_div_24_sub_three_triBandKernel_one_pos
        by_cases hin : 0 ≤ m - t ∧ m - t ≤ (k : ℤ)
        · have hY_ub := (hbd.1 hin).2; rw [← hY_eq] at hY_ub
          have hX2 := hX_sq_in hin
          have hu_le : γ / γ₀ + B + Y ≤ γ / γ₀ := by linarith only [hB_ub, hY_ub, hfd_le, hpos_c]
          have hsq_le : (γ / γ₀ + B + Y) ^ 2 ≤ (γ / γ₀) ^ 2 := by nlinarith only [hu_pos, hu_le]
          nlinarith only [hX2, hsq_le, hr_ge1]
        · have hY_ub := (hbd.2.1 hin).2; rw [← hY_eq] at hY_ub
          have hX2 := hX_sq_out hin
          have hu_le : γ / γ₀ + B + Y ≤ γ / γ₀ + 7 / 80 := by
            linarith only [hB_ub, hY_ub, hfd_le, hpos_c, hf1_lt]
          have hsq_le : (γ / γ₀ + B + Y) ^ 2 ≤ (γ / γ₀ + 7 / 80) ^ 2 := by
            nlinarith only [hu_pos, hu_le]
          nlinarith only [hX2, hsq_le, hr_ge1]
      · have hl_ext2 : l ≤ -2 ∨ (ℓ : ℤ) + 1 ≤ l := by omega
        by_cases hd1 : d.natAbs = 1
        · have hl_succ : l = (ℓ : ℤ) + 1 := by rcases hl_ext2 with h1 | h2 <;> omega
          have hB_le0 : B ≤ 0 := by
            dsimp only [B]; simp only [hl_in, ↓reduceDIte]
            have hnot_neg : ¬ l < 0 := by omega
            have hl0_eq :
                (if l < 0 then (-l).natAbs else (l - ((ℓ : ℤ) - 1)).natAbs) = 2 := by
              simp only [hnot_neg, ↓reduceIte]; omega
            rw [hl0_eq]
            exact sum_range_triBandKernel_add_nonpos_of_even ℓ 2 le_rfl even_two
          by_cases hin : 0 ≤ m - t ∧ m - t ≤ (k : ℤ)
          · have hY_ub := (hbd.1 hin).2; rw [← hY_eq, hd1] at hY_ub
            have hX2 := hX_sq_in hin
            have hu_le : γ / γ₀ + B + Y ≤ γ / γ₀ + 1 / 40 := by
              linarith only [hB_le0, hY_ub, hf1_lt]
            have hsq_le : (γ / γ₀ + B + Y) ^ 2 ≤ (γ / γ₀ + 1 / 40) ^ 2 := by
              nlinarith only [hu_pos, hu_le]
            nlinarith only [hX2, hsq_le, hr_ge1]
          · have hY_ub := (hbd.2.1 hin).2; rw [← hY_eq, hd1] at hY_ub
            have hX2 := hX_sq_out hin
            have hu_le : γ / γ₀ + B + Y ≤ γ / γ₀ + 7 / 80 := by
              linarith only [hB_le0, hY_ub, hf1_lt]
            have hsq_le : (γ / γ₀ + B + Y) ^ 2 ≤ (γ / γ₀ + 7 / 80) ^ 2 := by
              nlinarith only [hu_pos, hu_le]
            nlinarith only [hX2, hsq_le, hr_ge1]
        · have hd3 : 3 ≤ d.natAbs := by rcases hd_odd with ⟨s, hs⟩; omega
          have hfd3 := triBandKernel_odd_le_three hd_odd hd3
          by_cases hin : 0 ≤ m - t ∧ m - t ≤ (k : ℤ)
          · have hY_ub := (hbd.1 hin).2; rw [← hY_eq] at hY_ub
            have hX2 := hX_sq_in hin
            have hu_le : γ / γ₀ + B + Y ≤ γ / γ₀ + 1 / 32 := by
              linarith only [hB_le_Sℓ, hSℓ_le, hf1_lt, hY_ub, hfd3, hf3_lt]
            have hsq_le : (γ / γ₀ + B + Y) ^ 2 ≤ (γ / γ₀ + 1 / 32) ^ 2 := by
              nlinarith only [hu_pos, hu_le]
            nlinarith only [hX2, hsq_le, hr_ge1]
          · have hY_ub := (hbd.2.1 hin).2; rw [← hY_eq] at hY_ub
            have hX2 := hX_sq_out hin
            have hu_le : γ / γ₀ + B + Y ≤ γ / γ₀ + 3 / 32 := by
              linarith only [hB_le_Sℓ, hSℓ_le, hf1_lt, hY_ub, hfd3, hf3_lt]
            have hsq_le : (γ / γ₀ + B + Y) ^ 2 ≤ (γ / γ₀ + 3 / 32) ^ 2 := by
              nlinarith only [hu_pos, hu_le]
            nlinarith only [hX2, hsq_le, hr_ge1]
    rw [hvec_eq]
    exact (sq_lt_sq₀ (norm_nonneg _) hM_pos2).mp
      (by rw [hnorm_sq_eq]; nlinarith only [hM_sq, hdiff_sq, sq_pos_of_pos (mul_pos hμ hγ₀)])

/-- Strict stress-maximum characterization for the canonical `k`-zone partial band on row `ℓ`:
the stress norm achieves its unique maximum `M_max` in direction `e₂` precisely at the two
endpoints `m = -1` and `m = k` on row `ℓ`. -/
theorem fullSpaceStressLoc_bandRows_canonical_max
    {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    let q : FullSpacePlasticity :=
      ∑ j ∈ Finset.range k,
        ballIncR2 ((ℓ : ℝ) • !₂[1, √3] + (2 * (j : ℝ)) • e₁) e₂ γ₀ 1
    let p : Plane →ₘ[volume] Plane := bandRowsAE 0 e₂ γ₀ 1 ℓ + q.1
    let Sℓ : ℝ := ∑ r ∈ Finset.range ℓ, ShearBand.Series.triBandKernel (r + 1)
    let M_max : ℝ := μ * (γ + γ₀ * (Sℓ + (1 / 8 : ℝ) *
      ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2))
    (∀ m l : ℤ,
      ((l = (ℓ : ℤ) ∧ (m = -1 ∨ m = (k : ℤ))) →
        fullSpaceStressLoc triLattice μ γ 1 p (latticePt triLattice m l) = M_max • e₂) ∧
      (¬ (l = (ℓ : ℤ) ∧ (m = -1 ∨ m = (k : ℤ))) →
        ‖fullSpaceStressLoc triLattice μ γ 1 p (latticePt triLattice m l)‖ < M_max)) := by
  intro q p Sℓ M_max m l
  constructor
  · rintro ⟨rfl, hm⟩
    exact (tri_canonical_same_row hμ hγ₀ hγ hℓ hk m).1 hm
  · intro hnot
    by_cases hll : l = (ℓ : ℤ)
    · subst hll
      exact (tri_canonical_same_row hμ hγ₀ hγ hℓ hk m).2
        ⟨fun hm ↦ hnot ⟨rfl, Or.inl hm⟩, fun hm ↦ hnot ⟨rfl, Or.inr hm⟩⟩
    · by_cases hl1 : l = -1
      · subst hl1
        exact tri_canonical_neg_one_lt hμ hγ₀ hγ hℓ hk m
      · exact tri_canonical_off_row_lt hμ hγ₀ hγ hℓ hk m l hll hl1

end Papers.arxiv_2609_37584.ShearBand.FullSpace

end
