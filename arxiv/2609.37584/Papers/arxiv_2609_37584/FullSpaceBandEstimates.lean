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
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_37584.AppendixSeries
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import Papers.arxiv_2609_37584.FullSpaceSetup

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Stress Estimates on Horizontal Full-Space Shear Bands

This module establishes the explicit endpoint stress evaluations and uniform universal stress-gap
bounds on normalized (`δ = 1`, `x₀ = 0`) horizontal shear bands for both the square lattice
`squareLattice` and triangular lattice `triLattice` in Section 4.1 of Olbermann and Schönberger,
*Formation of shear bands through discrete localized plastic increments* (`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.FullSpace.bandPlasticity`: the canonical `k`-zone horizontal band starting at `0`.
- `ShearBand.FullSpace.universalStressGap`, `ShearBand.FullSpace.universalStressGap_pos`:
  universal positive constant independent of `μ, γ, γ₀, δ, Λ, k`.
- `ShearBand.FullSpace.fullSpaceStress_band_endpoint_eq`,
  `ShearBand.FullSpace.norm_fullSpaceStress_band_endpoint`: exact endpoint stress formulas at
  `(-2) • e₁` and `(2 * k) • e₁`.
- `ShearBand.FullSpace.fullSpaceStress_band_gap_unit`: uniform gap
  `universalStressGap * μ * γ₀ ≤ ‖σ(p)(-2 e₁)‖ - ‖σ(p)(x)‖` for every `x ∈ Λ` outside
  `{-2 e₁, 2k e₁}`.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, `\label{sec:formation_thickening}`):

- `\eqref{eq:3}`, `\eqref{eq:comp1estimate}`–`\eqref{eq:uppercomp2estimate}`,
  `\eqref{eq:comp1}`–`\eqref{eq:comp2}`: `fullSpaceStress_band_endpoint_eq` and
  `fullSpaceStress_band_gap_unit`.

## Formalization notes

None.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-- Canonical horizontal shear band of length `k` starting at `0` with spacing `2 * δ` and
direction `e₂`. -/
@[expose] def bandPlasticity (k : ℕ) (γ₀ δ : ℝ) : FullSpacePlasticity :=
  ∑ j ∈ Finset.range k, ballIncR2 ((2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ

/-- Definitional expansion of `bandPlasticity`. -/
theorem bandPlasticity_def (k : ℕ) (γ₀ δ : ℝ) :
    bandPlasticity k γ₀ δ =
      ∑ j ∈ Finset.range k, ballIncR2 ((2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ :=
  rfl

/-- Universal positive stress-gap constant independent of `μ, γ, γ₀, δ, Λ, k`. -/
@[expose] def universalStressGap : ℝ :=
  min (1 / 16 : ℝ)
    (1 / 8 - (ShearBand.Series.triBandKernel 1 + (3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2))

/-- Positivity of `universalStressGap`. -/
theorem universalStressGap_pos : 0 < universalStressGap :=
  lt_min (by norm_num) (sub_pos.mpr ShearBand.Series.triBandKernel_one_add_tri_const_sq_div_two_lt)

private lemma band_step_mem_one_smul {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (j : ℕ) :
    0 + (2 * (j : ℝ) * 1) • e₁ ∈ (1 : ℝ) • Λ := by
  simpa using (by
    rcases hΛ with rfl | rfl
    · exact two_mul_int_smul_e₁_mem_squareLattice j
    · exact two_mul_int_smul_e₁_mem_triLattice j)

private lemma bandPlasticity_eq_sum_zero (k : ℕ) (γ₀ : ℝ) :
    bandPlasticity k γ₀ 1 =
      ∑ j ∈ Finset.range k, ballIncR2 (0 + (2 * (j : ℝ) * 1) • e₁) e₂ γ₀ 1 := by
  simp [bandPlasticity]

private lemma fullSpaceStress_band_one_eq {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ γ₀ : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x =
      μ • (γ • e₂ +
        γ₀ • ∑ j ∈ Finset.range k,
          (eshelbyGrad 1 e₂ (x - (0 + (2 * (j : ℝ) * 1) • e₁)) -
            (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) x)) := by
  rw [bandPlasticity_eq_sum_zero]
  exact fullSpaceStress_band_eq hΛ μ γ γ₀ one_pos (band_step_mem_one_smul hΛ) k x

private lemma sqrt_sq_add_sq_le {A B : ℝ} (hA : 0 < A) :
    Real.sqrt (A ^ 2 + B ^ 2) ≤ A + B ^ 2 / (2 * A) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : (A + B ^ 2 / (2 * A)) ^ 2 = A ^ 2 + B ^ 2 + (B ^ 2 / (2 * A)) ^ 2 := by
    field_simp [hA.ne']
    ring
  nlinarith [sq_nonneg (B ^ 2 / (2 * A))]

private lemma sum_odd_cancel_bound {k m : ℕ} (hm : m < k) {f : ℤ → ℝ}
    (hodd : ∀ l : ℤ, f (-l) = -f l) :
    |∑ j ∈ Finset.range k, f ((m : ℤ) - j)| ≤
      ∑ l ∈ Finset.Icc 1 (max m (k - 1 - m)), |f (l : ℤ)| := by
  have hf0 : f 0 = 0 := by
    have := hodd 0
    simp only [neg_zero] at this
    linarith
  have hsplit : Finset.range k = Finset.range m ∪ insert m (Finset.Ico (m + 1) k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range m) (insert m (Finset.Ico (m + 1) k)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hj1 hj2
    omega
  have hleft : ∑ j ∈ Finset.range m, f ((m : ℤ) - j) = ∑ l ∈ Finset.Icc 1 m, f (l : ℤ) :=
    Finset.sum_bij (fun j _ ↦ m - j)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
      (fun l hl ↦ ⟨m - l, by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega,
        by simp only [Finset.mem_Icc] at hl; omega⟩)
      (fun j hj ↦ by simp only [Finset.mem_range] at hj; congr 1; omega)
  have hright : ∑ j ∈ Finset.Ico (m + 1) k, f ((m : ℤ) - j) =
      -∑ l ∈ Finset.Icc 1 (k - 1 - m), f (l : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j - m)
      (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun l hl ↦ ⟨m + l, by simp only [Finset.mem_Icc, Finset.mem_Ico] at hl ⊢; omega,
        by simp only [Finset.mem_Icc] at hl; omega⟩)
      (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; rw [← hodd]; congr 1; omega)
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert (by simp),
    show ((m : ℤ) - (m : ℤ)) = 0 by ring, hf0, zero_add, hleft, hright, ← sub_eq_add_neg]
  set R : ℕ := k - 1 - m
  rcases le_or_gt m R with hmR | hmR
  · have hsub : ∑ l ∈ Finset.Icc 1 m, f (l : ℤ) - ∑ l ∈ Finset.Icc 1 R, f (l : ℤ) =
        -∑ l ∈ Finset.Icc (m + 1) R, f (l : ℤ) := by
      have hI : Finset.Icc 1 R = Finset.Icc 1 m ∪ Finset.Icc (m + 1) R := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hD : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) R) := by
        rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hI, Finset.sum_union hD]
      ring
    rw [hsub, abs_neg]
    calc |∑ l ∈ Finset.Icc (m + 1) R, f (l : ℤ)|
        ≤ ∑ l ∈ Finset.Icc (m + 1) R, |f (l : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.Icc 1 (max m R), |f (l : ℤ)| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
          intro l hl
          simp only [Finset.mem_Icc] at hl ⊢
          omega
  · have hsub : ∑ l ∈ Finset.Icc 1 m, f (l : ℤ) - ∑ l ∈ Finset.Icc 1 R, f (l : ℤ) =
        ∑ l ∈ Finset.Icc (R + 1) m, f (l : ℤ) := by
      have hI : Finset.Icc 1 m = Finset.Icc 1 R ∪ Finset.Icc (R + 1) m := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hD : Disjoint (Finset.Icc 1 R) (Finset.Icc (R + 1) m) := by
        rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hI, Finset.sum_union hD]
      ring
    rw [hsub]
    calc |∑ l ∈ Finset.Icc (R + 1) m, f (l : ℤ)|
        ≤ ∑ l ∈ Finset.Icc (R + 1) m, |f (l : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.Icc 1 (max m R), |f (l : ℤ)| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
          intro l hl
          simp only [Finset.mem_Icc] at hl ⊢
          omega

private lemma sum_Icc_one_inv_sq_le (N : ℕ) :
    ∑ l ∈ Finset.Icc 1 N, (1 : ℝ) / (l : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  let S : Finset ℕ+ := (Finset.Icc 1 N).attach.map
    ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩,
      fun ⟨a, _⟩ ⟨b, _⟩ h ↦ Subtype.ext (congrArg PNat.val h)⟩
  have hsum : ∑ l ∈ Finset.Icc 1 N, (1 : ℝ) / (l : ℝ) ^ 2 =
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_map, ← Finset.sum_attach (Finset.Icc 1 N)]
    rfl
  rw [hsum, ← ShearBand.Series.tsum_pnat_inv_sq]
  exact ShearBand.Series.hasSum_pnat_inv_sq.summable.sum_le_tsum S
    (fun _ _ ↦ by positivity)

private lemma sum_Icc_odd_inv_sq_le (N : ℕ) :
    ∑ s ∈ Finset.range N, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 8 := by
  rw [← ShearBand.Series.hasSum_nat_odd_inv_sq.tsum_eq]
  exact ShearBand.Series.hasSum_nat_odd_inv_sq.summable.sum_le_tsum (Finset.range N)
    (fun _ _ ↦ by positivity)

private lemma eshelbyGrad_e₂_pair {a b : ℝ} (h : 1 ≤ a ^ 2 + b ^ 2) :
    eshelbyGrad 1 e₂ !₂[a, b] =
      !₂[(-a * b) / (a ^ 2 + b ^ 2) ^ 2, (a ^ 2 - b ^ 2) / (2 * (a ^ 2 + b ^ 2) ^ 2)] := by
  have hnot : !₂[a, b] ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, not_lt, ← sq_le_sq₀ (by positivity) (norm_nonneg _), one_pow,
      EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_two] using h
  rw [eshelbyGrad_e₂_compl_ball hnot]
  ext i
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, one_pow]
    field_simp
  · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, one_pow]
    field_simp

/-- Exact evaluation of the stress on the normalized horizontal band at both endpoints
`(-2) • e₁` and `(2 * k) • e₁`. -/
theorem fullSpaceStress_band_endpoint_eq {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ γ₀ : ℝ) (k : ℕ) :
    fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁) =
      (μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)) • e₂ ∧
    fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((2 * (k : ℝ)) • e₁) =
      (μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)) • e₂ := by
  have heval : ∀ (m : ℤ), (∀ j ∈ Finset.range k, m ≠ (j : ℤ)) →
      fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((2 * (m : ℝ)) • e₁) =
        (μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((m : ℝ) - j) ^ 2)) • e₂ := by
    intro m hm
    rw [fullSpaceStress_band_one_eq hΛ]
    have hsum : ∑ j ∈ Finset.range k,
        (eshelbyGrad 1 e₂ ((2 * (m : ℝ)) • e₁ - (0 + (2 * (j : ℝ) * 1) • e₁)) -
          (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) ((2 * (m : ℝ)) • e₁)) =
        (1 / 8 : ℝ) • (∑ j ∈ Finset.range k, (1 : ℝ) / ((m : ℝ) - j) ^ 2) • e₂ := by
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hmj : (m : ℝ) - (j : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hm j hj)
      have hdiff : (2 * (m : ℝ)) • e₁ - (0 + (2 * (j : ℝ) * 1) • e₁) =
          !₂[2 * ((m : ℝ) - j), 0] := by
        ext i; fin_cases i
        · simp; ring
        · simp
      have hge1 : 1 ≤ |(m : ℝ) - j| := by
        have h1 : (1 : ℤ) ≤ |m - (j : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr (hm j hj))
        exact_mod_cast h1
      have hge4 : 4 ≤ ‖(2 * (m : ℝ)) • e₁ - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2 := by
        rw [hdiff, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        have : 1 ≤ ((m : ℝ) - j) ^ 2 := by nlinarith [sq_abs ((m : ℝ) - j)]
        nlinarith
      have hnot_mem : (2 * (m : ℝ)) • e₁ ∉ ball (0 + (2 * (j : ℝ) * 1) • e₁) 1 := by
        rw [mem_ball, dist_eq_norm]
        nlinarith [norm_nonneg ((2 * (m : ℝ)) • e₁ - (0 + (2 * (j : ℝ) * 1) • e₁))]
      have hpair : 1 ≤ (2 * ((m : ℝ) - j)) ^ 2 + 0 ^ 2 := by
        have : 1 ≤ ((m : ℝ) - j) ^ 2 := by nlinarith [sq_abs ((m : ℝ) - j)]
        nlinarith
      rw [indicator_of_notMem hnot_mem, sub_zero, hdiff, eshelbyGrad_e₂_pair hpair]
      ext i
      fin_cases i
      · simp
      · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
          PiLp.smul_apply, e₂_apply_one, smul_eq_mul, mul_one]
        field_simp [hmj]
        ring
    rw [hsum, smul_smul, smul_smul, ← add_smul, smul_smul]
    congr 1
    ring
  have hleft := heval (-1) (fun j _ ↦ by omega)
  have hright := heval (k : ℤ) (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
  have hsum_left : ∑ j ∈ Finset.range k, (1 : ℝ) / ((-1 : ℝ) - (j : ℝ)) ^ 2 =
      ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ring
  have hsum_right : ∑ j ∈ Finset.range k, (1 : ℝ) / ((k : ℝ) - j) ^ 2 =
      ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun j ↦ (1 : ℝ) / ((k : ℝ) - j) ^ 2) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hjk : j + 1 ≤ k := hj
    have hcast : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast; ring
    rw [hcast]
    congr 1; ring
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_smul, Int.cast_natCast]
    at hleft hright
  rw [hsum_left] at hleft
  rw [hsum_right] at hright
  rw [show (-2 : ℝ) • e₁ = -((2 : ℝ) • e₁) from neg_smul 2 e₁]
  exact ⟨hleft, hright⟩

/-- Exact stress norm at the endpoints `(-2) • e₁` and `(2 * k) • e₁`, and lower bound
`μ * (γ + γ₀ / 8)`. -/
theorem norm_fullSpaceStress_band_endpoint {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ)
    (hγ₀ : 0 < γ₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ =
        μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ∧
    ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((2 * (k : ℝ)) • e₁)‖ =
        μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ∧
    μ * (γ + γ₀ / 8) ≤ ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ := by
  obtain ⟨hl, hr⟩ := fullSpaceStress_band_endpoint_eq hΛ μ γ γ₀ k
  have hsum_ge : 1 ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
    calc (1 : ℝ) = (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ 2 := by norm_num
      _ ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
          Finset.single_le_sum
            (fun (j : ℕ) _ ↦ (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) ^ 2)) h0
  have hpos : 0 ≤ μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    positivity
  rw [hl, hr, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos]
  refine ⟨rfl, rfl, mul_le_mul_of_nonneg_left ?_ hμ.le⟩
  nlinarith

private lemma notMem_ball_and_ball_zero_of_norm_sq_ge_four {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : 4 ≤ ‖x - y‖ ^ 2) :
    x ∉ ball y 1 ∧ x - y ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have h1 : x ∉ ball y 1 := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (x - y)]
  exact ⟨h1, by simpa [mem_ball, dist_eq_norm] using h1⟩

private lemma norm_fullSpaceStress_band_unactivated_le {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ)
    (hγ₀ : 0 < γ₀) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j ∈ Finset.range k, 4 ≤ ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2) :
    ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x‖ ≤
      μ * (γ + γ₀ * ∑ j ∈ Finset.range k,
        1 / (2 * ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2)) := by
  rw [fullSpaceStress_band_one_eq hΛ, norm_smul, Real.norm_of_nonneg hμ.le]
  gcongr
  have hterm : ∀ j ∈ Finset.range k,
      ‖eshelbyGrad 1 e₂ (x - (0 + (2 * (j : ℝ) * 1) • e₁)) -
        (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) x‖ =
      1 / (2 * ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2) := by
    intro j hj
    obtain ⟨hnot_mem, hnot_mem0⟩ := notMem_ball_and_ball_zero_of_norm_sq_ge_four (hx j hj)
    rw [indicator_of_notMem hnot_mem, sub_zero, norm_eshelbyGrad_notMem_ball one_pos hnot_mem0,
      norm_e₂, one_pow, mul_one, mul_one]
  calc ‖γ • e₂ + γ₀ • ∑ j ∈ Finset.range k, _‖
      ≤ ‖γ • e₂‖ + ‖γ₀ • ∑ j ∈ Finset.range k, _‖ := norm_add_le _ _
    _ ≤ γ * 1 + γ₀ * ∑ j ∈ Finset.range k,
          ‖eshelbyGrad 1 e₂ (x - (0 + (2 * (j : ℝ) * 1) • e₁)) -
            (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) x‖ := by
        rw [norm_smul, norm_e₂, Real.norm_of_nonneg hγ.le, norm_smul, Real.norm_of_nonneg hγ₀.le]
        gcongr
        exact norm_sum_le _ _
    _ = γ + γ₀ * ∑ j ∈ Finset.range k,
          1 / (2 * ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2) := by
        rw [Finset.sum_congr rfl hterm]
        ring

private lemma gap_activated {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m < k) :
    universalStressGap * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ -
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((2 * (m : ℝ)) • e₁)‖ := by
  have hm_mem : m ∈ Finset.range k := Finset.mem_range.mpr hm
  have hstress : fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((2 * (m : ℝ)) • e₁) =
      (μ * (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) *
        ∑ j ∈ (Finset.range k).erase m, (1 : ℝ) / ((m : ℝ) - j) ^ 2)) • e₂ := by
    rw [fullSpaceStress_band_one_eq hΛ]
    have hsplit : ∑ j ∈ Finset.range k,
        (eshelbyGrad 1 e₂ ((2 * (m : ℝ)) • e₁ - (0 + (2 * (j : ℝ) * 1) • e₁)) -
          (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) ((2 * (m : ℝ)) • e₁)) =
        (-(1 / 2 : ℝ)) • e₂ +
          (1 / 8 : ℝ) • (∑ j ∈ (Finset.range k).erase m, (1 : ℝ) / ((m : ℝ) - j) ^ 2) • e₂ := by
      rw [← Finset.add_sum_erase _ _ hm_mem]
      congr 1
      · have h0' : (2 * (m : ℝ)) • e₁ - (0 + (2 * (m : ℝ) * 1) • e₁) = 0 := by module
        have hmem0 : (2 * (m : ℝ)) • e₁ ∈ ball (0 + (2 * (m : ℝ) * 1) • e₁) 1 := by
          simp [mem_ball]
        rw [h0', eshelbyGrad_ball (by simp), indicator_of_mem hmem0]
        module
      · rw [Finset.sum_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_erase] at hj
        have hmj : (m : ℝ) - (j : ℝ) ≠ 0 := by
          intro h
          apply hj.1
          exact Nat.cast_injective (sub_eq_zero.mp h).symm
        have hdiff : (2 * (m : ℝ)) • e₁ - (0 + (2 * (j : ℝ) * 1) • e₁) =
            !₂[2 * ((m : ℝ) - j), 0] := by
          ext i; fin_cases i
          · simp; ring
          · simp
        have hge1 : 1 ≤ |(m : ℝ) - j| := by
          have h1 : (1 : ℤ) ≤ |(m : ℤ) - j| := Int.one_le_abs (by omega)
          exact_mod_cast h1
        have hnot_mem : (2 * (m : ℝ)) • e₁ ∉ ball (0 + (2 * (j : ℝ) * 1) • e₁) 1 := by
          rw [mem_ball, dist_eq_norm, hdiff, EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
            sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos two_pos]
          linarith
        have hpair : 1 ≤ (2 * ((m : ℝ) - j)) ^ 2 + 0 ^ 2 := by
          have : 1 ≤ ((m : ℝ) - j) ^ 2 := by nlinarith [sq_abs ((m : ℝ) - j)]
          nlinarith
        rw [indicator_of_notMem hnot_mem, sub_zero, hdiff, eshelbyGrad_e₂_pair hpair]
        ext i
        fin_cases i
        · simp
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
            PiLp.smul_apply, e₂_apply_one, smul_eq_mul, mul_one]
          field_simp [hmj]
          ring
    rw [hsplit]
    simp only [smul_add, smul_smul]
    rw [← add_assoc, ← add_smul, ← add_smul]
    congr 1
    ring
  have hsum_bound : ∑ j ∈ (Finset.range k).erase m, (1 : ℝ) / ((m : ℝ) - j) ^ 2 ≤
      Real.pi ^ 2 / 3 := by
    have hsplit_er : (Finset.range k).erase m = Finset.range m ∪ Finset.Ico (m + 1) k := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_er : Disjoint (Finset.range m) (Finset.Ico (m + 1) k) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    have h1 : ∑ j ∈ Finset.range m, (1 : ℝ) / ((m : ℝ) - j) ^ 2 =
        ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ) ^ 2 :=
      Finset.sum_bij (fun j _ ↦ m - j)
        (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun l hl ↦ ⟨m - l, by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega,
          by simp only [Finset.mem_Icc] at hl; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_range] at hj
          rw [Nat.cast_sub hj.le])
    have h2 : ∑ j ∈ Finset.Ico (m + 1) k, (1 : ℝ) / ((m : ℝ) - j) ^ 2 =
        ∑ l ∈ Finset.Icc 1 (k - 1 - m), (1 : ℝ) / (l : ℝ) ^ 2 :=
      Finset.sum_bij (fun j _ ↦ j - m)
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun l hl ↦ ⟨m + l, by simp only [Finset.mem_Icc, Finset.mem_Ico] at hl ⊢; omega,
          by simp only [Finset.mem_Icc] at hl; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_Ico] at hj
          rw [Nat.cast_sub (by omega : m ≤ j)]
          congr 1; ring)
    rw [hsplit_er, Finset.sum_union hdisj_er, h1, h2]
    linarith [sum_Icc_one_inv_sq_le m, sum_Icc_one_inv_sq_le (k - 1 - m)]
  have hsum_nn : 0 ≤ ∑ j ∈ (Finset.range k).erase m, (1 : ℝ) / ((m : ℝ) - j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpos : 0 ≤ μ * (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) *
      ∑ j ∈ (Finset.range k).erase m, (1 : ℝ) / ((m : ℝ) - j) ^ 2) := by
    have : 0 ≤ γ - γ₀ / 2 := by linarith
    positivity
  have hnorm_m : ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((2 * (m : ℝ)) • e₁)‖ =
      μ * (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) *
        ∑ j ∈ (Finset.range k).erase m, (1 : ℝ) / ((m : ℝ) - j) ^ 2) := by
    rw [hstress, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos]
  have hend := (norm_fullSpaceStress_band_endpoint hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).2.2
  have h16 := ShearBand.Series.one_div_16_lt_half_sub_pi_sq_div_24
  have hgap_uni : universalStressGap ≤ 1 / 16 := by rw [universalStressGap]; exact min_le_left _ _
  have hle_m : ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((2 * (m : ℝ)) • e₁)‖ ≤
      μ * (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) * (Real.pi ^ 2 / 3)) := by
    rw [hnorm_m]
    gcongr
  have hdiff : μ * (γ + γ₀ / 8) - μ * (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) * (Real.pi ^ 2 / 3)) ≥
      (1 / 16 : ℝ) * μ * γ₀ := by
    have heq : μ * (γ + γ₀ / 8) - μ * (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) * (Real.pi ^ 2 / 3)) =
        (1 / 8 + (1 / 2 - Real.pi ^ 2 / 24)) * μ * γ₀ := by ring
    rw [heq]
    nlinarith [mul_pos hμ hγ₀]
  nlinarith [mul_pos hμ hγ₀]

private lemma gap_outside_cols {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) {m : ℤ} {b : ℝ}
    (hm : m < 0 ∨ (k : ℤ) ≤ m) (hb : b = 0 ∨ 1 ≤ |b|)
    (hne1 : ¬ (b = 0 ∧ m = -1)) (hne2 : ¬ (b = 0 ∧ m = k)) :
    universalStressGap * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ -
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) (!₂[2 * (m : ℝ), 2 * b])‖ := by
  set x : EuclideanSpace ℝ (Fin 2) := !₂[2 * (m : ℝ), 2 * b]
  have hnsq : ∀ j : ℕ, ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2 =
      4 * (((m : ℝ) - j) ^ 2 + b ^ 2) := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, e₁_apply_zero, e₁_apply_one,
      smul_eq_mul, mul_one, mul_zero, zero_add, sub_zero, Real.norm_eq_abs, sq_abs, x,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hx4 : ∀ j ∈ Finset.range k, 4 ≤ ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hmj : (1 : ℝ) ≤ |(m : ℝ) - j| := by
      have h1 : (1 : ℤ) ≤ |m - (j : ℤ)| := Int.one_le_abs (by omega)
      exact_mod_cast h1
    have : 1 ≤ ((m : ℝ) - j) ^ 2 := by nlinarith [sq_abs ((m : ℝ) - j)]
    rw [hnsq]
    nlinarith [sq_nonneg b]
  have hnorm_le := norm_fullSpaceStress_band_unactivated_le hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ k hx4
  have hsum_rw : γ₀ * ∑ j ∈ Finset.range k, 1 / (2 * ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2) =
      (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2) := by
    simp_rw [hnsq, show ∀ j : ℕ, (1 : ℝ) / (2 * (4 * (((m : ℝ) - j) ^ 2 + b ^ 2))) =
      (1 / 8 : ℝ) * ((1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2)) from fun j ↦ by field_simp; ring]
    rw [← Finset.mul_sum]
    ring
  rw [hsum_rw] at hnorm_le
  have hend := (norm_fullSpaceStress_band_endpoint hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).1
  have hshifted_sum : ∀ d : ℕ, (b = 0 → 1 ≤ d) →
      1 / 2 ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
        ∑ j ∈ Finset.range k, (1 : ℝ) / (((d : ℝ) + j + 1) ^ 2 + b ^ 2) := by
    intro d hd_pos
    rcases hb with rfl | hb1
    · have hd1 : 1 ≤ d := hd_pos rfl
      have hstep_le : ∑ j ∈ Finset.range k, (1 : ℝ) / (((d : ℝ) + j + 1) ^ 2 + 0 ^ 2) ≤
          ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_pos : (0 : ℝ) < ((j : ℝ) + 2) ^ 2 := by positivity
        have hj_nn : (0 : ℝ) ≤ j := by positivity
        have hd_le : ((j : ℝ) + 2) ^ 2 ≤ ((d : ℝ) + j + 1) ^ 2 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          nlinarith
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact one_div_le_one_div_of_le hj_pos hd_le
      have htele : ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
          ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 =
          1 - (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have hsub : ∀ j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 - (1 : ℝ) / ((j : ℝ) + 2) ^ 2 =
            (1 : ℝ) / ((j : ℝ) + 1) ^ 2 - (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := fun j ↦ by
          push_cast; ring
        simp_rw [hsub]
        rw [Finset.sum_range_sub' (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2) k]
        norm_num
      have hk2 : (4 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hk_inv : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hk2
      linarith
    · have hb_sq : 1 ≤ b ^ 2 := by nlinarith [sq_abs b]
      have hstep_le : ∑ j ∈ Finset.range k, (1 : ℝ) / (((d : ℝ) + j + 1) ^ 2 + b ^ 2) ≤
          ∑ j ∈ Finset.range k, (1 : ℝ) / (((j : ℝ) + 1) ^ 2 + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_pos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 + 1 := by positivity
        have hj_nn : (0 : ℝ) ≤ j := by positivity
        have hd_le : ((j : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + j + 1) ^ 2 := by
          have : (0 : ℝ) ≤ d := by positivity
          nlinarith
        exact one_div_le_one_div_of_le hj_pos (add_le_add hd_le hb_sq)
      have hdiff_nn : ∀ j ∈ Finset.range k,
          0 ≤ (1 : ℝ) / ((j : ℝ) + 1) ^ 2 - (1 : ℝ) / (((j : ℝ) + 1) ^ 2 + 1) := fun j _ ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
      have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
      have hterm0 : (1 : ℝ) / 2 ≤
          (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ 2 - (1 : ℝ) / (((0 : ℕ) + 1 : ℝ) ^ 2 + 1) := by norm_num
      have hsub_ge : 1 / 2 ≤ ∑ j ∈ Finset.range k,
          ((1 : ℝ) / ((j : ℝ) + 1) ^ 2 - (1 : ℝ) / (((j : ℝ) + 1) ^ 2 + 1)) :=
        hterm0.trans (Finset.single_le_sum hdiff_nn h0_mem)
      rw [Finset.sum_sub_distrib] at hsub_ge
      linarith
  have hgap_sum : 1 / 2 ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
      ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2) := by
    rcases hm with hm_neg | hm_ge
    · let d : ℕ := (-1 - m).toNat
      have hm_eq : m = -1 - (d : ℤ) := by omega
      have hsum_eq : ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2) =
          ∑ j ∈ Finset.range k, (1 : ℝ) / (((d : ℝ) + j + 1) ^ 2 + b ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hm_real : (m : ℝ) - j = -((d : ℝ) + j + 1) := by
          have := congrArg (Int.cast (R := ℝ)) hm_eq; push_cast at this; linarith
        rw [hm_real, neg_sq]
      rw [hsum_eq]
      exact hshifted_sum d (fun hb0 ↦ by by_contra hd0; apply hne1; exact ⟨hb0, by omega⟩)
    · let d : ℕ := (m - (k : ℤ)).toNat
      have hm_eq : m = (k : ℤ) + d := by omega
      have hreflect : ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2) =
          ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - (k - 1 - j : ℕ)) ^ 2 + b ^ 2) :=
        (Finset.sum_range_reflect (fun j ↦ (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2)) k).symm
      have hsum_eq : ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2) =
          ∑ j ∈ Finset.range k, (1 : ℝ) / (((d : ℝ) + j + 1) ^ 2 + b ^ 2) := by
        rw [hreflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hcast1 : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - j := by
          rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub hk]; push_cast; ring
        have hcast2 : (m : ℝ) = (k : ℝ) + d := by exact_mod_cast hm_eq
        rw [hcast1, hcast2]
        congr 2
        ring
      rw [hsum_eq]
      exact hshifted_sum d (fun hb0 ↦ by by_contra hd0; apply hne2; exact ⟨hb0, by omega⟩)
  have hgap_uni : universalStressGap ≤ 1 / 16 := by rw [universalStressGap]; exact min_le_left _ _
  have hmul : (1 / 16 : ℝ) * μ * γ₀ ≤
      μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) -
        μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2)) := by
    have h1 : (1 / 16 : ℝ) * γ₀ ≤
        (γ₀ / 8 : ℝ) * (∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
          ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2)) := by nlinarith
    have h2 : μ * ((γ₀ / 8 : ℝ) * (∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
        ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2))) =
        μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) -
        μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / (((m : ℝ) - j) ^ 2 + b ^ 2)) := by
      ring
    nlinarith
  have h16 : (1 / 16 : ℝ) * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ -
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x‖ := by
    linarith [hend, hnorm_le, hmul]
  nlinarith [mul_pos hμ hγ₀]

private lemma gap_even_row_inside_cols {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m < k) {b : ℝ} (hb : 1 ≤ |b|) :
    universalStressGap * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ -
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) (!₂[2 * (m : ℝ), 2 * b])‖ := by
  set x : EuclideanSpace ℝ (Fin 2) := !₂[2 * (m : ℝ), 2 * b]
  set X : ℝ := ∑ j ∈ Finset.range k, (-2 * ((m : ℝ) - j) * b) / (((m : ℝ) - j) ^ 2 + b ^ 2) ^ 2
  set Y : ℝ := ∑ j ∈ Finset.range k, (((m : ℝ) - j) ^ 2 - b ^ 2) / (((m : ℝ) - j) ^ 2 + b ^ 2) ^ 2
  have hstress : fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x =
      μ • !₂[(γ₀ / 8 : ℝ) * X, γ + (γ₀ / 8 : ℝ) * Y] := by
    rw [fullSpaceStress_band_one_eq hΛ]
    have hcomp : ∀ j ∈ Finset.range k,
        eshelbyGrad 1 e₂ (x - (0 + (2 * (j : ℝ) * 1) • e₁)) -
          (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) x =
        (1 / 8 : ℝ) • !₂[(-2 * ((m : ℝ) - j) * b) / (((m : ℝ) - j) ^ 2 + b ^ 2) ^ 2,
          (((m : ℝ) - j) ^ 2 - b ^ 2) / (((m : ℝ) - j) ^ 2 + b ^ 2) ^ 2] := by
      intro j _
      have hb_sq : 1 ≤ b ^ 2 := by nlinarith [sq_abs b]
      have hdiff : x - (0 + (2 * (j : ℝ) * 1) • e₁) = !₂[2 * ((m : ℝ) - j), 2 * b] := by
        ext i; fin_cases i
        · simp [x]; ring
        · simp [x]
      have hge4 : 4 ≤ ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2 := by
        rw [hdiff, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs]
        nlinarith [sq_nonneg ((m : ℝ) - j)]
      obtain ⟨hnot_mem, _⟩ := notMem_ball_and_ball_zero_of_norm_sq_ge_four hge4
      have hpair : 1 ≤ (2 * ((m : ℝ) - j)) ^ 2 + (2 * b) ^ 2 := by
        nlinarith [sq_nonneg ((m : ℝ) - j)]
      rw [indicator_of_notMem hnot_mem, sub_zero, hdiff, eshelbyGrad_e₂_pair hpair]
      ext i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul]
        field_simp; ring
      · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
          PiLp.smul_apply, smul_eq_mul]
        field_simp; ring
    rw [Finset.sum_congr rfl hcomp, ← Finset.smul_sum, smul_smul]
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, e₂_apply_zero,
        smul_eq_mul, mul_zero, zero_add, WithLp.ofLp_sum, Finset.sum_apply, Matrix.cons_val_zero,
        X]
      ring
    · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, PiLp.add_apply, e₂_apply_one,
        smul_eq_mul, mul_one, WithLp.ofLp_sum, Finset.sum_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Y]
      ring
  have hX_bound : |X| ≤ √3 * Real.pi ^ 2 / 16 := by
    let f : ℤ → ℝ := fun l ↦ (-2 * (l : ℝ) * b) / ((l : ℝ) ^ 2 + b ^ 2) ^ 2
    have hodd : ∀ l : ℤ, f (-l) = -f l := fun l ↦ by simp only [f, Int.cast_neg, neg_sq]; ring
    have hX_eq : X = ∑ j ∈ Finset.range k, f ((m : ℤ) - j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [f]
    rw [hX_eq]
    calc |∑ j ∈ Finset.range k, f ((m : ℤ) - j)|
        ≤ ∑ l ∈ Finset.Icc 1 (max m (k - 1 - m)), |f (l : ℤ)| := sum_odd_cancel_bound hm hodd
      _ ≤ ∑ l ∈ Finset.Icc 1 (max m (k - 1 - m)), (3 * √3 / 8 : ℝ) * (1 / (l : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rw [Finset.mem_Icc] at hl
          have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl.1
          have habs : |f (l : ℤ)| = 2 * (l : ℝ) * |b| / ((l : ℝ) ^ 2 + b ^ 2) ^ 2 := by
            simp only [f, Int.cast_natCast, abs_div, abs_of_pos (by positivity :
              0 < ((l : ℝ) ^ 2 + b ^ 2) ^ 2), abs_mul, abs_neg, abs_two, abs_of_pos hl_pos]
          rw [habs, show (3 * √3 / 8 : ℝ) * (1 / (l : ℝ) ^ 2) = 3 * √3 / (8 * (l : ℝ) ^ 2) by
            field_simp]
          exact ShearBand.Series.two_mul_abs_div_sq_add_sq_le hl_pos b
      _ = (3 * √3 / 8 : ℝ) * ∑ l ∈ Finset.Icc 1 (max m (k - 1 - m)), (1 : ℝ) / (l : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 6) := by gcongr; exact sum_Icc_one_inv_sq_le _
      _ = √3 * Real.pi ^ 2 / 16 := by ring
  have hY_upper : Y ≤ 0 := by
    have hY_eq : Y = ∑ l ∈ Finset.Icc (-((k - 1 - m : ℕ) : ℤ)) (m : ℤ),
        ShearBand.Series.aTerm b l :=
      Finset.sum_bij (fun j _ ↦ (m : ℤ) - j)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun l hl ↦ ⟨(m - l).toNat, by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Icc] at hl; omega⟩)
        (fun j _ ↦ by simp [ShearBand.Series.aTerm_def])
    rw [hY_eq]
    exact ShearBand.Series.sum_Icc_aTerm_nonpos_of_one_le_abs hb (k - 1 - m) m
  have hY_lower : -2 ≤ Y := by
    have hm0 : (-1 : ℝ) ≤ ShearBand.Series.aTerm b 0 := by
      rw [ShearBand.Series.aTerm_zero_right]
      have hb2 : 1 ≤ b ^ 2 := by nlinarith [sq_abs b]
      have : 1 / b ^ 2 ≤ 1 := div_le_one_of_le₀ hb2 (by positivity)
      linarith
    have hneg_term : ∀ l : ℤ, l ≠ 0 →
        -(1 : ℝ) / (8 * (l : ℝ) ^ 2) ≤ ShearBand.Series.aTerm b l := fun l hl ↦ by
      rw [ShearBand.Series.aTerm_def, neg_div]
      exact ShearBand.Series.sq_sub_div_sq_add_sq_ge (Int.cast_ne_zero.mpr hl) b
    have hY_eq : Y = ∑ j ∈ Finset.range k, ShearBand.Series.aTerm b ((m : ℤ) - j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [ShearBand.Series.aTerm_def]
    have hsum_er : ∑ j ∈ (Finset.range k).erase m, (1 : ℝ) / (8 * ((m : ℝ) - j) ^ 2) ≤
        Real.pi ^ 2 / 24 := by
      have hsplit_er : (Finset.range k).erase m = Finset.range m ∪ Finset.Ico (m + 1) k := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj_er : Disjoint (Finset.range m) (Finset.Ico (m + 1) k) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have h1 : ∑ j ∈ Finset.range m, (1 : ℝ) / (8 * ((m : ℝ) - j) ^ 2) =
          (1 / 8 : ℝ) * ∑ l ∈ Finset.Icc 1 m, (1 : ℝ) / (l : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ m - j)
          (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
          (fun l hl ↦ ⟨m - l, by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega,
            by simp only [Finset.mem_Icc] at hl; omega⟩)
          (fun j hj ↦ by
            simp only [Finset.mem_range] at hj
            rw [Nat.cast_sub hj.le]
            field_simp)
      have h2 : ∑ j ∈ Finset.Ico (m + 1) k, (1 : ℝ) / (8 * ((m : ℝ) - j) ^ 2) =
          (1 / 8 : ℝ) * ∑ l ∈ Finset.Icc 1 (k - 1 - m), (1 : ℝ) / (l : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ j - m)
          (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
          (fun l hl ↦ ⟨m + l, by simp only [Finset.mem_Icc, Finset.mem_Ico] at hl ⊢; omega,
            by simp only [Finset.mem_Icc] at hl; omega⟩)
          (fun j hj ↦ by
            simp only [Finset.mem_Ico] at hj
            rw [Nat.cast_sub (by omega : m ≤ j)]
            field_simp
            ring)
      rw [hsplit_er, Finset.sum_union hdisj_er, h1, h2]
      linarith [sum_Icc_one_inv_sq_le m, sum_Icc_one_inv_sq_le (k - 1 - m)]
    have hsplit_sum : Y ≥ -1 - ∑ j ∈ (Finset.range k).erase m,
        (1 : ℝ) / (8 * ((m : ℝ) - j) ^ 2) := by
      rw [hY_eq, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm)]
      rw [show ((m : ℤ) - m) = 0 by ring]
      have hrest : -∑ j ∈ (Finset.range k).erase m, (1 : ℝ) / (8 * ((m : ℝ) - j) ^ 2) ≤
          ∑ j ∈ (Finset.range k).erase m, ShearBand.Series.aTerm b ((m : ℤ) - j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_erase] at hj
        have hne0 : (m : ℤ) - j ≠ 0 := by omega
        simpa [neg_div] using hneg_term ((m : ℤ) - j) hne0
      linarith
    have hpi : Real.pi ^ 2 < 24 := by
      have := Real.pi_lt_four
      nlinarith [Real.pi_pos]
    linarith
  have hy_nonneg : 0 ≤ γ + (γ₀ / 8 : ℝ) * Y := by nlinarith
  have hy_le : γ + (γ₀ / 8 : ℝ) * Y ≤ γ := by nlinarith
  have hnorm_x : ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x‖ ≤
      μ * (γ + (√3 * Real.pi ^ 2 / 128) ^ 2 / 2 * γ₀) := by
    rw [hstress, norm_smul, Real.norm_of_nonneg hμ.le, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hx_sq : ((γ₀ / 8 : ℝ) * X) ^ 2 ≤ ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 := by
      have h1 : |(γ₀ / 8 : ℝ) * X| ≤ (√3 * Real.pi ^ 2 / 128) * γ₀ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < γ₀ / 8)]
        nlinarith
      rw [← sq_abs ((γ₀ / 8 : ℝ) * X)]
      nlinarith [abs_nonneg ((γ₀ / 8 : ℝ) * X)]
    have hy_sq : (γ + (γ₀ / 8 : ℝ) * Y) ^ 2 ≤ γ ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt (((γ₀ / 8 : ℝ) * X) ^ 2 + (γ + (γ₀ / 8 : ℝ) * Y) ^ 2) ≤
        Real.sqrt (γ ^ 2 + ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq_alg := sqrt_sq_add_sq_le (lt_of_lt_of_le hγ₀ hγ) (B := (√3 * Real.pi ^ 2 / 128) * γ₀)
    have hgam : ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 / (2 * γ) ≤
        ((√3 * Real.pi ^ 2 / 128) ^ 2 / 2) * γ₀ := by
      rw [mul_pow, show (√3 * Real.pi ^ 2 / 128) ^ 2 * γ₀ ^ 2 / (2 * γ) =
          ((√3 * Real.pi ^ 2 / 128) ^ 2 / 2) * γ₀ * (γ₀ / γ) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (lt_of_lt_of_le hγ₀ hγ)).mpr hγ)
    gcongr
    linarith [hsqrt_le, hsq_alg, hgam]
  have hend := (norm_fullSpaceStress_band_endpoint hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).2.2
  have hlt16 := ShearBand.Series.sq_const_sq_div_two_lt
  have hgap_uni : universalStressGap ≤ 1 / 16 := by rw [universalStressGap]; exact min_le_left _ _
  nlinarith [mul_pos hμ hγ₀]

private lemma gap_tri_odd_outside_cols {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) {m n : ℤ} (hm : m < 0 ∨ (k : ℤ) < m) :
    universalStressGap * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ -
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1)
          (!₂[2 * (m : ℝ) - 1, (2 * (n : ℝ) - 1) * √3])‖ := by
  set x : EuclideanSpace ℝ (Fin 2) := !₂[2 * (m : ℝ) - 1, (2 * (n : ℝ) - 1) * √3]
  have hn_sq : (1 : ℝ) ≤ (2 * (n : ℝ) - 1) ^ 2 := by
    have hn_ne : 2 * n - 1 ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ |2 * n - 1| := Int.one_le_abs hn_ne
    have h2 : (1 : ℤ) ≤ (2 * n - 1) ^ 2 := by nlinarith [sq_abs (2 * n - 1)]
    exact_mod_cast h2
  have hnsq_val : ∀ j : ℕ, ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2 =
      (2 * ((m : ℝ) - j) - 1) ^ 2 + 3 * (2 * (n : ℝ) - 1) ^ 2 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, e₁_apply_zero, e₁_apply_one,
      smul_eq_mul, mul_one, mul_zero, zero_add, sub_zero, Real.norm_eq_abs, sq_abs, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hx4 : ∀ j ∈ Finset.range k, 4 ≤ ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2 := by
    intro j _
    have h1 : (1 : ℝ) ≤ (2 * ((m : ℝ) - j) - 1) ^ 2 := by
      have hne : 2 * (m - (j : ℤ)) - 1 ≠ 0 := by omega
      have h1' : (1 : ℤ) ≤ |2 * (m - (j : ℤ)) - 1| := Int.one_le_abs hne
      have h2' : (1 : ℤ) ≤ (2 * (m - (j : ℤ)) - 1) ^ 2 := by
        nlinarith [sq_abs (2 * (m - (j : ℤ)) - 1)]
      exact_mod_cast h2'
    rw [hnsq_val]
    linarith
  have hnorm_le := norm_fullSpaceStress_band_unactivated_le hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ k hx4
  simp_rw [hnsq_val] at hnorm_le
  have hgap_sum : (1 / 12 : ℝ) ≤
      (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
        ∑ j ∈ Finset.range k,
          1 / (2 * ((2 * ((m : ℝ) - j) - 1) ^ 2 + 3 * (2 * (n : ℝ) - 1) ^ 2)) := by
    have hcomp : ∀ (f : ℕ → ℝ), (∀ j ∈ Finset.range k, 2 * ((2 * (j : ℝ) + 3) ^ 2 + 3) ≤ f j) →
        (1 / 12 : ℝ) ≤ (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
          ∑ j ∈ Finset.range k, 1 / f j := by
      intro f hf
      have hterm_diff : ∀ j ∈ Finset.range k,
          0 ≤ (1 / 8 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) - 1 / f j := by
        intro j hj
        have hf_ge : 8 * ((j : ℝ) + 1) ^ 2 ≤ f j := by
          have := hf j hj
          nlinarith [show (0 : ℝ) ≤ j by positivity]
        rw [show (1 / 8 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) =
            1 / (8 * ((j : ℝ) + 1) ^ 2) by field_simp]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hf_ge)
      have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
      have h0_diff : (1 / 12 : ℝ) ≤
          (1 / 8 : ℝ) * ((1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ 2) - 1 / f 0 := by
        have hf0 : (24 : ℝ) ≤ f 0 := by
          have := hf 0 h0_mem; norm_num at this; exact this
        have : 1 / f 0 ≤ (1 / 24 : ℝ) := one_div_le_one_div_of_le (by norm_num) hf0
        rw [one_div] at this
        norm_num
        linarith
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact h0_diff.trans (Finset.single_le_sum hterm_diff h0_mem)
    rcases hm with hm_neg | hm_gt
    · let d : ℕ := (-1 - m).toNat
      have hm_eq : m = -1 - (d : ℤ) := by omega
      refine hcomp (fun j ↦ 2 * ((2 * ((m : ℝ) - j) - 1) ^ 2 + 3 * (2 * (n : ℝ) - 1) ^ 2)) ?_
      intro j _
      have hm_real : 2 * ((m : ℝ) - j) - 1 = -(2 * (d : ℝ) + 2 * j + 3) := by
        have := congrArg (Int.cast (R := ℝ)) hm_eq; push_cast at this; linarith
      rw [hm_real, neg_sq]
      have hd_nn : (0 : ℝ) ≤ d := by positivity
      have hj_nn : (0 : ℝ) ≤ j := by positivity
      nlinarith
    · let d : ℕ := (m - (k : ℤ) - 1).toNat
      have hm_eq : m = (k : ℤ) + 1 + d := by omega
      have hreflect : ∑ j ∈ Finset.range k,
            1 / (2 * ((2 * ((m : ℝ) - j) - 1) ^ 2 + 3 * (2 * (n : ℝ) - 1) ^ 2)) =
          ∑ j ∈ Finset.range k,
            1 / (2 * ((2 * ((m : ℝ) - (k - 1 - j : ℕ)) - 1) ^ 2 +
              3 * (2 * (n : ℝ) - 1) ^ 2)) :=
        (Finset.sum_range_reflect _ k).symm
      rw [hreflect]
      refine hcomp (fun j ↦ 2 * ((2 * ((m : ℝ) - (k - 1 - j : ℕ)) - 1) ^ 2 +
          3 * (2 * (n : ℝ) - 1) ^ 2)) ?_
      intro j hj
      rw [Finset.mem_range] at hj
      have hcast1 : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub hk]; push_cast; ring
      have hcast2 : (m : ℝ) = (k : ℝ) + 1 + d := by exact_mod_cast hm_eq
      have hlin : 2 * ((m : ℝ) - (k - 1 - j : ℕ)) - 1 = 2 * (d : ℝ) + 2 * j + 3 := by
        rw [hcast1, hcast2]; ring
      rw [hlin]
      have hd_nn : (0 : ℝ) ≤ d := by positivity
      have hj_nn : (0 : ℝ) ≤ j := by positivity
      nlinarith
  have hend := (norm_fullSpaceStress_band_endpoint hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).1
  have hgap_uni : universalStressGap ≤ 1 / 16 := by rw [universalStressGap]; exact min_le_left _ _
  have hmul : (1 / 12 : ℝ) * μ * γ₀ ≤
      μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) -
        μ * (γ + γ₀ * ∑ j ∈ Finset.range k,
          1 / (2 * ((2 * ((m : ℝ) - j) - 1) ^ 2 + 3 * (2 * (n : ℝ) - 1) ^ 2))) := by
    have h1 : (1 / 12 : ℝ) * γ₀ ≤
        γ₀ * ((1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
          ∑ j ∈ Finset.range k,
            1 / (2 * ((2 * ((m : ℝ) - j) - 1) ^ 2 + 3 * (2 * (n : ℝ) - 1) ^ 2))) := by
      nlinarith
    have h2 : μ * (γ₀ * ((1 / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
        ∑ j ∈ Finset.range k,
          1 / (2 * ((2 * ((m : ℝ) - j) - 1) ^ 2 + 3 * (2 * (n : ℝ) - 1) ^ 2)))) =
        μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) -
        μ * (γ + γ₀ * ∑ j ∈ Finset.range k,
          1 / (2 * ((2 * ((m : ℝ) - j) - 1) ^ 2 + 3 * (2 * (n : ℝ) - 1) ^ 2))) := by ring
    nlinarith
  have h12 : (1 / 12 : ℝ) * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ -
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x‖ := by
    linarith [hend, hnorm_le, hmul]
  nlinarith [mul_pos hμ hγ₀]

private lemma gap_tri_odd_inside_cols {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ k) (n : ℤ) :
    universalStressGap * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ -
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1)
          (!₂[2 * (m : ℝ) - 1, (2 * (n : ℝ) - 1) * √3])‖ := by
  set b : ℝ := (2 * (n : ℝ) - 1) * √3
  set x : EuclideanSpace ℝ (Fin 2) := !₂[2 * (m : ℝ) - 1, b]
  set X : ℝ := ∑ j ∈ Finset.range k,
    (-2 * (2 * ((m : ℝ) - j) - 1) * b) / ((2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2
  set Y : ℝ := ∑ j ∈ Finset.range k,
    ((2 * ((m : ℝ) - j) - 1) ^ 2 - b ^ 2) / ((2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2
  have hn_abs : (1 : ℝ) ≤ |2 * (n : ℝ) - 1| := by
    have h1 : (1 : ℤ) ≤ |2 * n - 1| := Int.one_le_abs (by omega)
    exact_mod_cast h1
  have hb_abs : √3 ≤ |b| := by
    simp only [b, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    nlinarith [Real.sqrt_nonneg 3]
  have hsqrt3_gt1 : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hb1 : 1 ≤ |b| := hsqrt3_gt1.trans hb_abs
  have hb_sq3 : 3 ≤ b ^ 2 := by
    have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [← sq_abs b]
    nlinarith [Real.sqrt_nonneg 3]
  have hstress : fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x =
      μ • !₂[(γ₀ / 2 : ℝ) * X, γ + (γ₀ / 2 : ℝ) * Y] := by
    rw [fullSpaceStress_band_one_eq hΛ]
    have hcomp : ∀ j ∈ Finset.range k,
        eshelbyGrad 1 e₂ (x - (0 + (2 * (j : ℝ) * 1) • e₁)) -
          (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) x =
        (1 / 2 : ℝ) • !₂[
          (-2 * (2 * ((m : ℝ) - j) - 1) * b) / ((2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2,
          ((2 * ((m : ℝ) - j) - 1) ^ 2 - b ^ 2) / ((2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2] := by
      intro j _
      have hdiff : x - (0 + (2 * (j : ℝ) * 1) • e₁) = !₂[2 * ((m : ℝ) - j) - 1, b] := by
        ext i; fin_cases i
        · simp [x]; ring
        · simp [x]
      have hge4 : 4 ≤ ‖x - (0 + (2 * (j : ℝ) * 1) • e₁)‖ ^ 2 := by
        rw [hdiff, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs]
        have h1 : (1 : ℝ) ≤ (2 * ((m : ℝ) - j) - 1) ^ 2 := by
          have hne : 2 * ((m : ℤ) - j) - 1 ≠ 0 := by omega
          have ha : (1 : ℤ) ≤ |2 * ((m : ℤ) - j) - 1| := Int.one_le_abs hne
          have hb' : (1 : ℤ) ≤ (2 * ((m : ℤ) - j) - 1) ^ 2 := by
            nlinarith [sq_abs (2 * ((m : ℤ) - j) - 1)]
          exact_mod_cast hb'
        nlinarith
      obtain ⟨hnot_mem, _⟩ := notMem_ball_and_ball_zero_of_norm_sq_ge_four hge4
      have hpair : 1 ≤ (2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2 := by nlinarith
      rw [indicator_of_notMem hnot_mem, sub_zero, hdiff, eshelbyGrad_e₂_pair hpair]
      ext i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul]
        field_simp
      · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
          PiLp.smul_apply, smul_eq_mul]
        field_simp
    rw [Finset.sum_congr rfl hcomp, ← Finset.smul_sum, smul_smul]
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, e₂_apply_zero,
        smul_eq_mul, mul_zero, zero_add, WithLp.ofLp_sum, Finset.sum_apply, Matrix.cons_val_zero,
        X]
      ring
    · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, PiLp.add_apply, e₂_apply_one,
        smul_eq_mul, mul_one, WithLp.ofLp_sum, Finset.sum_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Y]
      ring
  have hsplit_range : Finset.range k = Finset.range m ∪ Finset.Ico m k := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_range : Disjoint (Finset.range m) (Finset.Ico m k) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have hX_bound : |X| ≤ 3 * √3 * Real.pi ^ 2 / 64 := by
    let g : ℕ → ℝ := fun s ↦ (-2 * (2 * (s : ℝ) + 1) * b) / ((2 * (s : ℝ) + 1) ^ 2 + b ^ 2) ^ 2
    have hX1 : ∑ j ∈ Finset.range m,
          (-2 * (2 * ((m : ℝ) - j) - 1) * b) / ((2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2 =
        ∑ s ∈ Finset.range m, g s :=
      Finset.sum_bij (fun j _ ↦ m - 1 - j)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun s hs ↦ ⟨m - 1 - s, by simp only [Finset.mem_range] at hs ⊢; omega,
          by simp only [Finset.mem_range] at hs; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_range] at hj
          have hcast : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
            rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
            push_cast; ring
          simp only [g, hcast]
          congr 1 <;> ring)
    have hX2 : ∑ j ∈ Finset.Ico m k,
          (-2 * (2 * ((m : ℝ) - j) - 1) * b) / ((2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2 =
        -∑ s ∈ Finset.range (k - m), g s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ j - m)
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun s hs ↦ ⟨m + s, by simp only [Finset.mem_range, Finset.mem_Ico] at hs ⊢; omega,
          by simp only [Finset.mem_range] at hs; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_Ico] at hj
          dsimp only [g]
          rw [Nat.cast_sub hj.1]
          have h1 : 2 * ((m : ℝ) - j) - 1 = -(2 * ((j : ℝ) - m) + 1) := by ring
          rw [h1, neg_sq]
          ring)
    have hX_split : X = ∑ s ∈ Finset.range m, g s - ∑ s ∈ Finset.range (k - m), g s := by
      rw [show X = ∑ j ∈ Finset.range k, _ from rfl, hsplit_range, Finset.sum_union hdisj_range,
        hX1, hX2, sub_eq_add_neg]
    have hcancel_le : |∑ s ∈ Finset.range m, g s - ∑ s ∈ Finset.range (k - m), g s| ≤
        ∑ s ∈ Finset.range (max m (k - m)), |g s| := by
      rcases le_or_gt m (k - m) with hmk | hmk
      · have hsub : ∑ s ∈ Finset.range m, g s - ∑ s ∈ Finset.range (k - m), g s =
            -∑ s ∈ Finset.Ico m (k - m), g s := by
          have hI : Finset.range (k - m) = Finset.range m ∪ Finset.Ico m (k - m) := by
            ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hD : Disjoint (Finset.range m) (Finset.Ico m (k - m)) := by
            rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hI, Finset.sum_union hD]; ring
        rw [hsub, abs_neg]
        calc |∑ s ∈ Finset.Ico m (k - m), g s|
            ≤ ∑ s ∈ Finset.Ico m (k - m), |g s| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range (max m (k - m)), |g s| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
              intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
      · have hsub : ∑ s ∈ Finset.range m, g s - ∑ s ∈ Finset.range (k - m), g s =
            ∑ s ∈ Finset.Ico (k - m) m, g s := by
          have hI : Finset.range m = Finset.range (k - m) ∪ Finset.Ico (k - m) m := by
            ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hD : Disjoint (Finset.range (k - m)) (Finset.Ico (k - m) m) := by
            rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hI, Finset.sum_union hD]; ring
        rw [hsub]
        calc |∑ s ∈ Finset.Ico (k - m) m, g s|
            ≤ ∑ s ∈ Finset.Ico (k - m) m, |g s| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range (max m (k - m)), |g s| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
              intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
    rw [hX_split]
    calc |∑ s ∈ Finset.range m, g s - ∑ s ∈ Finset.range (k - m), g s|
        ≤ ∑ s ∈ Finset.range (max m (k - m)), |g s| := hcancel_le
      _ ≤ ∑ s ∈ Finset.range (max m (k - m)),
            (3 * √3 / 8 : ℝ) * (1 / (2 * (s : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hs_pos : (0 : ℝ) < 2 * (s : ℝ) + 1 := by positivity
          have habs : |g s| =
              2 * (2 * (s : ℝ) + 1) * |b| / ((2 * (s : ℝ) + 1) ^ 2 + b ^ 2) ^ 2 := by
            simp only [g, abs_div, abs_of_pos (by positivity :
              0 < ((2 * (s : ℝ) + 1) ^ 2 + b ^ 2) ^ 2), abs_mul, abs_neg, abs_two,
              abs_of_pos hs_pos]
          rw [habs, show (3 * √3 / 8 : ℝ) * (1 / (2 * (s : ℝ) + 1) ^ 2) =
              3 * √3 / (8 * (2 * (s : ℝ) + 1) ^ 2) by field_simp]
          exact ShearBand.Series.two_mul_abs_div_sq_add_sq_le hs_pos b
      _ = (3 * √3 / 8 : ℝ) * ∑ s ∈ Finset.range (max m (k - m)),
            (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 8) := by gcongr; exact sum_Icc_odd_inv_sq_le _
      _ = 3 * √3 * Real.pi ^ 2 / 64 := by ring
  have hY_lower : -(Real.pi ^ 2 / 32) ≤ Y := by
    have hY1 : ∑ j ∈ Finset.range m,
          ((2 * ((m : ℝ) - j) - 1) ^ 2 - b ^ 2) / ((2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2 =
        ∑ s ∈ Finset.range m, ShearBand.Series.aTerm b (2 * (s : ℤ) + 1) :=
      Finset.sum_bij (fun j _ ↦ m - 1 - j)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun s hs ↦ ⟨m - 1 - s, by simp only [Finset.mem_range] at hs ⊢; omega,
          by simp only [Finset.mem_range] at hs; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_range] at hj
          have hcast : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
            rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
            push_cast; ring
          simp only [ShearBand.Series.aTerm_def, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
            Int.cast_natCast, Int.cast_one, hcast]
          have h1 : 2 * ((m : ℝ) - 1 - j) + 1 = 2 * ((m : ℝ) - j) - 1 := by ring
          rw [h1])
    have hY2 : ∑ j ∈ Finset.Ico m k,
          ((2 * ((m : ℝ) - j) - 1) ^ 2 - b ^ 2) / ((2 * ((m : ℝ) - j) - 1) ^ 2 + b ^ 2) ^ 2 =
        ∑ s ∈ Finset.range (k - m), ShearBand.Series.aTerm b (2 * (s : ℤ) + 1) :=
      Finset.sum_bij (fun j _ ↦ j - m)
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun s hs ↦ ⟨m + s, by simp only [Finset.mem_range, Finset.mem_Ico] at hs ⊢; omega,
          by simp only [Finset.mem_range] at hs; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_Ico] at hj
          rw [ShearBand.Series.aTerm_def]
          push_cast
          rw [Nat.cast_sub hj.1]
          have h1 : (2 * ((m : ℝ) - j) - 1) ^ 2 = (2 * ((j : ℝ) - m) + 1) ^ 2 := by ring
          rw [h1])
    have hterm_ge : ∀ N : ℕ, -(Real.pi ^ 2 / 64) ≤
        ∑ s ∈ Finset.range N, ShearBand.Series.aTerm b (2 * (s : ℤ) + 1) := by
      intro N
      have hge : -(1 / 8 : ℝ) * ∑ s ∈ Finset.range N, (1 : ℝ) / (2 * (s : ℝ) + 1) ^ 2 ≤
          ∑ s ∈ Finset.range N, ShearBand.Series.aTerm b (2 * (s : ℤ) + 1) := by
        rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hs_ne : (2 * (s : ℝ) + 1) ≠ 0 := by positivity
        rw [ShearBand.Series.aTerm_def]
        push_cast
        have := ShearBand.Series.sq_sub_div_sq_add_sq_ge hs_ne b
        linarith [show (1 / 8 : ℝ) * (1 / (2 * (s : ℝ) + 1) ^ 2) =
          1 / (8 * (2 * (s : ℝ) + 1) ^ 2) by field_simp]
      linarith [sum_Icc_odd_inv_sq_le N]
    rw [show Y = ∑ j ∈ Finset.range k, _ from rfl, hsplit_range, Finset.sum_union hdisj_range,
      hY1, hY2]
    linarith [hterm_ge m, hterm_ge (k - m)]
  have hY_upper : Y ≤ 2 * ShearBand.Series.triBandKernel 1 := by
    have hcosh_le : Real.cosh (Real.pi * √3 / 2) ^ 2 ≤ Real.cosh (Real.pi * b / 2) ^ 2 := by
      have h1 : Real.pi * √3 / 2 ≤ |Real.pi * b / 2| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]
      have h2 : Real.cosh (Real.pi * √3 / 2) ≤ Real.cosh (Real.pi * b / 2) := by
        rw [Real.cosh_le_cosh, abs_of_pos (by positivity : 0 < Real.pi * √3 / 2)]
        exact h1
      have h0 : 0 ≤ Real.cosh (Real.pi * √3 / 2) := (Real.cosh_pos _).le
      nlinarith
    have hker : Real.pi ^ 2 / (4 * Real.cosh (Real.pi * b / 2) ^ 2) ≤
        2 * ShearBand.Series.triBandKernel 1 := by
      rw [ShearBand.Series.triBandKernel_odd odd_one, Nat.cast_one, mul_one]
      rw [show 2 * (Real.pi ^ 2 / (8 * Real.cosh (Real.pi * √3 / 2) ^ 2)) =
          Real.pi ^ 2 / (4 * Real.cosh (Real.pi * √3 / 2) ^ 2) by ring]
      gcongr
    have hY_icc : Y ≤ Real.pi ^ 2 / (4 * Real.cosh (Real.pi * b / 2) ^ 2) := by
      rcases eq_or_lt_of_le hm with hm_eq | hm_lt
      · subst hm_eq
        have hY_eq : Y = ∑ l ∈ Finset.Icc (1 : ℤ) (m : ℤ),
            ShearBand.Series.aTerm b (2 * l - 1) :=
          Finset.sum_bij (fun j _ ↦ (m : ℤ) - j)
            (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun l hl ↦ ⟨(m - l).toNat, by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega,
              by rw [Finset.mem_Icc] at hl; omega⟩)
            (fun j _ ↦ by simp [ShearBand.Series.aTerm_def])
        rw [hY_eq]
        have h1 := ShearBand.Series.sum_Icc_one_aTerm_two_mul_sub_one_le hb1 m
        have hpos : 0 ≤ Real.pi ^ 2 / (8 * Real.cosh (Real.pi * b / 2) ^ 2) := by positivity
        linarith [show Real.pi ^ 2 / (4 * Real.cosh (Real.pi * b / 2) ^ 2) =
          2 * (Real.pi ^ 2 / (8 * Real.cosh (Real.pi * b / 2) ^ 2)) by ring]
      · have hY_eq : Y = ∑ l ∈ Finset.Icc (-((k - 1 - m : ℕ) : ℤ)) (m : ℤ),
            ShearBand.Series.aTerm b (2 * l - 1) :=
          Finset.sum_bij (fun j _ ↦ (m : ℤ) - j)
            (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun l hl ↦ ⟨(m - l).toNat, by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega,
              by rw [Finset.mem_Icc] at hl; omega⟩)
            (fun j _ ↦ by simp [ShearBand.Series.aTerm_def])
        rw [hY_eq]
        exact ShearBand.Series.sum_Icc_aTerm_two_mul_sub_one_le hb1 (k - 1 - m) m
    exact hY_icc.trans hker
  have hpi : Real.pi ^ 2 < 16 := by
    have := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  have hy_pos : 0 < γ + (γ₀ / 2 : ℝ) * Y := by nlinarith
  have hker_pos : 0 < ShearBand.Series.triBandKernel 1 :=
    ShearBand.Series.triBandKernel_pos_of_odd odd_one
  have hy_le : γ + (γ₀ / 2 : ℝ) * Y ≤ γ + ShearBand.Series.triBandKernel 1 * γ₀ := by
    nlinarith
  set A : ℝ := γ + ShearBand.Series.triBandKernel 1 * γ₀
  set B : ℝ := (3 * √3 * Real.pi ^ 2 / 128) * γ₀
  have hA_ge : γ₀ ≤ A := by nlinarith [mul_pos hker_pos hγ₀]
  have hnorm_x : ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x‖ ≤
      μ * (γ + (ShearBand.Series.triBandKernel 1 +
        (3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2) * γ₀) := by
    rw [hstress, norm_smul, Real.norm_of_nonneg hμ.le, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hx_sq : ((γ₀ / 2 : ℝ) * X) ^ 2 ≤ B ^ 2 := by
      have h1 : |(γ₀ / 2 : ℝ) * X| ≤ B := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < γ₀ / 2)]
        simp only [B]
        nlinarith
      rw [← sq_abs ((γ₀ / 2 : ℝ) * X)]
      nlinarith [abs_nonneg ((γ₀ / 2 : ℝ) * X)]
    have hy_sq : (γ + (γ₀ / 2 : ℝ) * Y) ^ 2 ≤ A ^ 2 := by
      have h1 : 0 ≤ A := hγ₀.le.trans hA_ge
      nlinarith
    have hsqrt_le : Real.sqrt (((γ₀ / 2 : ℝ) * X) ^ 2 + (γ + (γ₀ / 2 : ℝ) * Y) ^ 2) ≤
        Real.sqrt (A ^ 2 + B ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq_alg := sqrt_sq_add_sq_le (lt_of_lt_of_le hγ₀ hA_ge) (B := B)
    have hB_div : B ^ 2 / (2 * A) ≤ ((3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2) * γ₀ := by
      have h1 : B ^ 2 / (2 * A) ≤ B ^ 2 / (2 * γ₀) :=
        div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (by linarith)
      have h2 : B ^ 2 / (2 * γ₀) = ((3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2) * γ₀ := by
        simp only [B]
        field_simp [hγ₀.ne']
      linarith
    gcongr
    have : A + B ^ 2 / (2 * A) ≤
        γ + (ShearBand.Series.triBandKernel 1 + (3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2) * γ₀ := by
      simp only [A]
      linarith
    exact hsqrt_le.trans (hsq_alg.trans this)
  have hend := (norm_fullSpaceStress_band_endpoint hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).2.2
  have hgap_uni : universalStressGap ≤
      1 / 8 - (ShearBand.Series.triBandKernel 1 + (3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2) := by
    rw [universalStressGap]; exact min_le_right _ _
  nlinarith [mul_pos hμ hγ₀]

/-- Universal stress gap on the normalized (`δ = 1`, `x₀ = 0`) horizontal shear band across every
point of `Λ \ {-2 e₁, 2k e₁}` for both square and triangular lattices. -/
theorem fullSpaceStress_band_gap_unit {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Λ)
    (hne1 : x ≠ (-2 : ℝ) • e₁) (hne2 : x ≠ (2 * (k : ℝ)) • e₁) :
    universalStressGap * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ -
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x‖ := by
  rcases hΛ with rfl | rfl
  · rcases hx with ⟨m, n, rfl⟩
    by_cases hn : n = 0
    · subst hn
      have hx_eq : !₂[2 * (m : ℝ), 2 * ((0 : ℤ) : ℝ)] = (2 * (m : ℝ)) • e₁ := by
        ext i; fin_cases i <;> simp
      rw [hx_eq]
      by_cases hm_neg : m < 0
      · rw [← hx_eq]
        refine gap_outside_cols (Or.inl rfl) hμ hγ₀ hγ hk (Or.inl hm_neg) (Or.inl (by simp))
          (fun h ↦ hne1 (by rw [hx_eq, h.2]; simp))
          (fun h ↦ hne2 (by rw [hx_eq, h.2]; simp))
      · by_cases hm_lt : m < (k : ℤ)
        · obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm_neg)
          subst hm₀
          exact gap_activated (Or.inl rfl) hμ hγ₀ hγ hk (by exact_mod_cast hm_lt)
        · rw [← hx_eq]
          refine gap_outside_cols (Or.inl rfl) hμ hγ₀ hγ hk (Or.inr (not_lt.mp hm_lt))
            (Or.inl (by simp)) (fun h ↦ hne1 (by rw [hx_eq, h.2]; simp))
            (fun h ↦ hne2 (by rw [hx_eq, h.2]; simp))
    · have hb : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      by_cases hm_neg : m < 0
      · exact gap_outside_cols (Or.inl rfl) hμ hγ₀ hγ hk (Or.inl hm_neg) (Or.inr hb)
          (fun h ↦ hn (by exact_mod_cast h.1)) (fun h ↦ hn (by exact_mod_cast h.1))
      · by_cases hm_lt : m < (k : ℤ)
        · obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm_neg)
          subst hm₀
          exact gap_even_row_inside_cols (Or.inl rfl) hμ hγ₀ hγ hk (by exact_mod_cast hm_lt) hb
        · exact gap_outside_cols (Or.inl rfl) hμ hγ₀ hγ hk (Or.inr (not_lt.mp hm_lt)) (Or.inr hb)
            (fun h ↦ hn (by exact_mod_cast h.1)) (fun h ↦ hn (by exact_mod_cast h.1))
  · rcases hx with ⟨m, n, rfl⟩
    rcases Int.even_or_odd n with ⟨n', rfl⟩ | ⟨n', rfl⟩
    · have hx_eq : !₂[2 * (m : ℝ) + ((n' + n' : ℤ) : ℝ), √3 * ((n' + n' : ℤ) : ℝ)] =
          !₂[2 * ((m + n' : ℤ) : ℝ), 2 * ((n' : ℝ) * √3)] := by
        ext i; fin_cases i <;> simp <;> ring
      rw [hx_eq]
      set m' : ℤ := m + n'
      by_cases hn' : n' = 0
      · subst hn'
        have hx_eq' : !₂[2 * (m' : ℝ), 2 * ((0 : ℤ) * √3)] = (2 * (m' : ℝ)) • e₁ := by
          ext i; fin_cases i <;> simp
        rw [hx_eq']
        by_cases hm_neg : m' < 0
        · rw [← hx_eq']
          refine gap_outside_cols (Or.inr rfl) hμ hγ₀ hγ hk (Or.inl hm_neg) (Or.inl (by simp))
            (fun h ↦ hne1 (by rw [hx_eq, hx_eq', h.2]; simp))
            (fun h ↦ hne2 (by rw [hx_eq, hx_eq', h.2]; simp))
        · by_cases hm_lt : m' < (k : ℤ)
          · obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm_neg)
            rw [hm₀]
            simpa only [Int.cast_natCast] using
              gap_activated (Or.inr rfl) hμ hγ₀ hγ hk (by exact_mod_cast (hm₀ ▸ hm_lt))
          · rw [← hx_eq']
            refine gap_outside_cols (Or.inr rfl) hμ hγ₀ hγ hk (Or.inr (not_lt.mp hm_lt))
              (Or.inl (by simp)) (fun h ↦ hne1 (by rw [hx_eq, hx_eq', h.2]; simp))
              (fun h ↦ hne2 (by rw [hx_eq, hx_eq', h.2]; simp))
      · have hn'_abs : (1 : ℝ) ≤ |(n' : ℝ)| := by exact_mod_cast Int.one_le_abs hn'
        have hsqrt3 : 1 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
        have hb : 1 ≤ |(n' : ℝ) * √3| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
          nlinarith
        have hb_ne : (n' : ℝ) * √3 ≠ 0 := by
          have : 0 < |(n' : ℝ) * √3| := by linarith
          exact abs_pos.mp this
        by_cases hm_neg : m' < 0
        · exact gap_outside_cols (Or.inr rfl) hμ hγ₀ hγ hk (Or.inl hm_neg) (Or.inr hb)
            (fun h ↦ hb_ne h.1) (fun h ↦ hb_ne h.1)
        · by_cases hm_lt : m' < (k : ℤ)
          · obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm_neg)
            rw [hm₀]
            simpa only [Int.cast_natCast] using
              gap_even_row_inside_cols (Or.inr rfl) hμ hγ₀ hγ hk
                (by exact_mod_cast (hm₀ ▸ hm_lt)) hb
          · exact gap_outside_cols (Or.inr rfl) hμ hγ₀ hγ hk (Or.inr (not_lt.mp hm_lt))
              (Or.inr hb) (fun h ↦ hb_ne h.1) (fun h ↦ hb_ne h.1)
    · have hx_eq : !₂[2 * (m : ℝ) + ((2 * n' + 1 : ℤ) : ℝ), √3 * ((2 * n' + 1 : ℤ) : ℝ)] =
          !₂[2 * ((m + n' + 1 : ℤ) : ℝ) - 1, (2 * ((n' + 1 : ℤ) : ℝ) - 1) * √3] := by
        ext i; fin_cases i <;> simp <;> ring
      rw [hx_eq]
      set m' : ℤ := m + n' + 1
      by_cases hm_neg : m' < 0
      · exact gap_tri_odd_outside_cols (Or.inr rfl) hμ hγ₀ hγ hk (Or.inl hm_neg)
      · by_cases hm_le : m' ≤ (k : ℤ)
        · obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm_neg)
          rw [hm₀]
          simpa only [Int.cast_natCast] using
            gap_tri_odd_inside_cols (Or.inr rfl) hμ hγ₀ hγ hk
              (by exact_mod_cast (hm₀ ▸ hm_le)) (n' + 1)
        · exact gap_tri_odd_outside_cols (Or.inr rfl) hμ hγ₀ hγ hk (Or.inr (not_le.mp hm_le))

end Papers.arxiv_2609_37584.ShearBand.FullSpace

end
