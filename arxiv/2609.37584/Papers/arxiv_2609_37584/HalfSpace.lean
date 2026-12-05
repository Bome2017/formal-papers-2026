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
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import Papers.arxiv_2609_37584.HalfSpaceKernel
public import Papers.arxiv_2609_37584.HalfSpaceSetup

import Papers.arxiv_2609_37584.AppendixSeries
import Papers.arxiv_2609_37584.FullSpaceBandEstimates
import Papers.arxiv_2609_37584.FullSpaceSetup

/-!
# Formation of Shear Bands in the Half-Space with Neumann Boundary Conditions

This module formalizes the uniform boundary stress-gap estimate (`\label{rem:unifestimate2}`) and
boundary-initiated shear-band formation theorem (`\label{th:shearneumann}`) from Section 5
(`\label{sec:half-space}`) of Olbermann and Schönberger, *Formation of shear bands through discrete
localized plastic increments* (`arXiv:2609.37584v1`), publicly re-exporting the kernel, Erratum 2
disproofs, stress operator, and repaired energy-change setup from `HalfSpaceKernel` and
`HalfSpaceSetup`.

## Main declarations

- `ShearBand.HalfSpace.halfSpaceUniversalGap`, `ShearBand.HalfSpace.halfSpaceUniversalGap_pos`:
  universal positive boundary stress-gap constant independent of `μ, γ, γ₀, δ, k`.
- `ShearBand.HalfSpace.halfSpaceStress_band_endpoint_eq`,
  `ShearBand.HalfSpace.norm_halfSpaceStress_band_endpoint`: exact endpoint stress formulas at the
  active tip `(2k + 1) e₁`.
- `ShearBand.HalfSpace.halfSpaceStress_band_gap_unit`,
  `ShearBand.HalfSpace.exists_pos_halfSpaceStress_gap`: uniform boundary stress gap
  `\label{rem:unifestimate2}`.
- `ShearBand.HalfSpace.shearBand_halfSpace`: boundary-initiated shear-band formation
  `\label{th:shearneumann}` characterizing `halfSpaceAcal μ σ_c γ γ₀ δ k 0` for all `k ≥ 1`.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, `\label{sec:half-space}`):

- `\label{rem:unifestimate2}`: `exists_pos_halfSpaceStress_gap`.
- `\label{th:shearneumann}`: `shearBand_halfSpace`.

## Formalization notes

See `HalfSpaceKernel.lean` and `HalfSpaceSetup.lean` for Section 5 Erratum 2 (missing reflected
direction `R ν` in `w_{ν,y}`), its compiling disproofs, and the repaired isotropic energy change.
With the repaired kernel, `\label{rem:unifestimate2}` and `\label{th:shearneumann}` hold verbatim.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.HalfSpace

open ShearBand.FullSpace

/-- Universal positive stress-gap constant for the half-space square-lattice band. -/
@[expose] def halfSpaceUniversalGap : ℝ :=
  min universalStressGap
    (min (1 / 16 - (√3 * Real.pi ^ 2 / 128) ^ 2 / 2)
      (1 / 8 + (1 / 2 - Real.pi ^ 2 / 24 - 1 / 16)))

/-- Positivity of `halfSpaceUniversalGap`. -/
theorem halfSpaceUniversalGap_pos : 0 < halfSpaceUniversalGap :=
  lt_min universalStressGap_pos
    (lt_min (sub_pos.mpr ShearBand.Series.sq_const_sq_div_two_lt)
      (by linarith [ShearBand.Series.one_div_16_lt_half_sub_pi_sq_div_24]))

/-- Exact endpoint stress on the normalized half-space band `halfSpaceBandPlasticity k γ₀ 1` at
`((2 * k + 1) : ℝ) • e₁`. -/
theorem halfSpaceStress_band_endpoint_eq (μ γ γ₀ : ℝ) (k : ℕ) :
    halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁) =
      (μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2)) •
        e₂ := by
  have hx : (2 * (k : ℝ) + 1) • e₁ ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]
    positivity
  rw [halfSpaceStress_band_one_eq_fullSpaceStress μ γ γ₀ k hx,
    show (2 * (k : ℝ) + 1) • e₁ + (2 * (k : ℝ) - 1) • e₁ = (2 * ((2 * k : ℕ) : ℝ)) • e₁ by
      push_cast; module]
  exact (fullSpaceStress_band_endpoint_eq (Or.inl rfl) μ γ γ₀ (2 * k)).2

/-- Exact endpoint stress norm and lower bound `μ * (γ + γ₀ / 8)` for `1 ≤ k`. -/
theorem norm_halfSpaceStress_band_endpoint {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ)
    (hγ₀ : 0 < γ₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ =
        μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ∧
      μ * (γ + γ₀ / 8) ≤
        ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ := by
  rw [halfSpaceStress_band_endpoint_eq]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_ge : 1 ≤ ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    calc (1 : ℝ) = (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ 2 := by norm_num
      _ ≤ ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
          Finset.single_le_sum
            (fun (j : ℕ) _ ↦ (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) ^ 2))
            (Finset.mem_range.mpr (by omega))
  have hpos : 0 ≤ μ * (γ + (γ₀ / 8 : ℝ) *
      ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by positivity
  rw [norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos]
  refine ⟨rfl, mul_le_mul_of_nonneg_left (by nlinarith) hμ.le⟩

private lemma sum_Icc_one_inv_sq_le_hs (N : ℕ) :
    ∑ l ∈ Finset.Icc 1 N, (1 : ℝ) / (l : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  let S : Finset ℕ+ := (Finset.Icc 1 N).attach.map
    ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩,
      fun ⟨a, _⟩ ⟨b, _⟩ h ↦ Subtype.ext (congrArg PNat.val h)⟩
  have hsum : ∑ l ∈ Finset.Icc 1 N, (1 : ℝ) / (l : ℝ) ^ 2 =
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_map, ← Finset.sum_attach (Finset.Icc 1 N)]; rfl
  rw [hsum, ← ShearBand.Series.tsum_pnat_inv_sq]
  exact ShearBand.Series.hasSum_pnat_inv_sq.summable.sum_le_tsum S (fun _ _ ↦ by positivity)

private lemma eshelbyGrad_e₂_pair_hs {a b : ℝ} (h : 1 ≤ a ^ 2 + b ^ 2) :
    eshelbyGrad 1 e₂ !₂[a, b] =
      !₂[(-a * b) / (a ^ 2 + b ^ 2) ^ 2, (a ^ 2 - b ^ 2) / (2 * (a ^ 2 + b ^ 2) ^ 2)] := by
  have hnot : !₂[a, b] ∉ ball (0 : Plane) 1 := by
    rw [mem_ball_zero_iff, not_lt, ← sq_le_sq₀ (by positivity) (norm_nonneg _), one_pow,
      EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_two] using h
  rw [eshelbyGrad_e₂_compl_ball hnot]
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, one_pow]; field_simp
  · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, one_pow]; field_simp

private lemma gap_hs_activated {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ)
    {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m < k) :
    halfSpaceUniversalGap * γ₀ ≤
      ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ / μ +
        γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2) -
        ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (m : ℝ) + 1) • e₁)‖ / μ -
        γ₀ / (16 * (2 * (m : ℝ) + 1) ^ 2) := by
  have hx_mem : (2 * (m : ℝ) + 1) • e₁ ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]; positivity
  rw [halfSpaceStress_band_one_eq_fullSpaceStress μ γ γ₀ k hx_mem,
    show (2 * (m : ℝ) + 1) • e₁ + (2 * (k : ℝ) - 1) • e₁ = (2 * ((m + k : ℕ) : ℝ)) • e₁ by
      push_cast; module]
  let m' : ℕ := m + k
  let K : ℕ := 2 * k
  have hm' : m' < K := by omega
  have hm'_mem : m' ∈ Finset.range K := Finset.mem_range.mpr hm'
  have hstep : ∀ s : ℕ, 0 + (2 * (s : ℝ) * 1) • e₁ ∈ (1 : ℝ) • squareLattice := fun s ↦ by
    simpa using two_mul_int_smul_e₁_mem_squareLattice s
  have hband2 : bandPlasticity K γ₀ 1 =
      ∑ s ∈ Finset.range K, ballIncR2 (0 + (2 * (s : ℝ) * 1) • e₁) e₂ γ₀ 1 := by
    rw [bandPlasticity_def]; refine Finset.sum_congr rfl fun s _ ↦ by simp
  have hstress : fullSpaceStress squareLattice μ γ 1 (bandPlasticity K γ₀ 1)
        ((2 * (m' : ℝ)) • e₁) =
      (μ * (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) *
        ∑ j ∈ (Finset.range K).erase m', (1 : ℝ) / ((m' : ℝ) - j) ^ 2)) • e₂ := by
    rw [hband2, fullSpaceStress_band_eq (Or.inl rfl) μ γ γ₀ one_pos hstep K]
    have hsplit : ∑ j ∈ Finset.range K,
        (eshelbyGrad 1 e₂ ((2 * (m' : ℝ)) • e₁ - (0 + (2 * (j : ℝ) * 1) • e₁)) -
          (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) ((2 * (m' : ℝ)) • e₁)) =
        (-(1 / 2 : ℝ)) • e₂ +
          (1 / 8 : ℝ) • (∑ j ∈ (Finset.range K).erase m', (1 : ℝ) / ((m' : ℝ) - j) ^ 2) • e₂ := by
      rw [← Finset.add_sum_erase _ _ hm'_mem]
      congr 1
      · have h0' : (2 * (m' : ℝ)) • e₁ - (0 + (2 * (m' : ℝ) * 1) • e₁) = 0 := by module
        have hmem0 : (2 * (m' : ℝ)) • e₁ ∈ ball (0 + (2 * (m' : ℝ) * 1) • e₁) 1 := by
          simp [mem_ball]
        rw [h0', eshelbyGrad_ball (by simp), indicator_of_mem hmem0]; module
      · rw [Finset.sum_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_erase] at hj
        have hmj : (m' : ℝ) - (j : ℝ) ≠ 0 := by
          intro h; apply hj.1; exact Nat.cast_injective (sub_eq_zero.mp h).symm
        have hdiff : (2 * (m' : ℝ)) • e₁ - (0 + (2 * (j : ℝ) * 1) • e₁) =
            !₂[2 * ((m' : ℝ) - j), 0] := by
          ext i; fin_cases i
          · simp; ring
          · simp
        have hge1 : 1 ≤ |(m' : ℝ) - j| := by
          have : (1 : ℤ) ≤ |(m' : ℤ) - j| := Int.one_le_abs (by omega)
          exact_mod_cast this
        have hnot_mem : (2 * (m' : ℝ)) • e₁ ∉ ball (0 + (2 * (j : ℝ) * 1) • e₁) 1 := by
          rw [mem_ball, dist_eq_norm, hdiff, EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
            sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hpair : 1 ≤ (2 * ((m' : ℝ) - j)) ^ 2 + 0 ^ 2 := by
          have : 1 ≤ ((m' : ℝ) - j) ^ 2 := by nlinarith [sq_abs ((m' : ℝ) - j)]
          nlinarith
        rw [indicator_of_notMem hnot_mem, sub_zero, hdiff, eshelbyGrad_e₂_pair_hs hpair]
        ext i; fin_cases i
        · simp
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
            PiLp.smul_apply, e₂_apply_one, smul_eq_mul, mul_one]
          field_simp [hmj]; ring
    rw [hsplit]
    simp only [smul_add, smul_smul]
    rw [← add_assoc, ← add_smul, ← add_smul]
    congr 1; ring
  have hsum_bound : ∑ j ∈ (Finset.range K).erase m', (1 : ℝ) / ((m' : ℝ) - j) ^ 2 ≤
      Real.pi ^ 2 / 3 := by
    have hsplit_er : (Finset.range K).erase m' = Finset.range m' ∪ Finset.Ico (m' + 1) K := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_er : Disjoint (Finset.range m') (Finset.Ico (m' + 1) K) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have h1 : ∑ j ∈ Finset.range m', (1 : ℝ) / ((m' : ℝ) - j) ^ 2 =
        ∑ l ∈ Finset.Icc 1 m', (1 : ℝ) / (l : ℝ) ^ 2 :=
      Finset.sum_bij (fun j _ ↦ m' - j)
        (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun l hl ↦ ⟨m' - l, by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega,
          by simp only [Finset.mem_Icc] at hl; omega⟩)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; rw [Nat.cast_sub hj.le])
    have h2 : ∑ j ∈ Finset.Ico (m' + 1) K, (1 : ℝ) / ((m' : ℝ) - j) ^ 2 =
        ∑ l ∈ Finset.Icc 1 (K - 1 - m'), (1 : ℝ) / (l : ℝ) ^ 2 :=
      Finset.sum_bij (fun j _ ↦ j - m')
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun l hl ↦ ⟨m' + l, by simp only [Finset.mem_Icc, Finset.mem_Ico] at hl ⊢; omega,
          by simp only [Finset.mem_Icc] at hl; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_Ico] at hj; rw [Nat.cast_sub (by omega : m' ≤ j)]; congr 1; ring)
    rw [hsplit_er, Finset.sum_union hdisj_er, h1, h2]
    linarith [sum_Icc_one_inv_sq_le_hs m', sum_Icc_one_inv_sq_le_hs (K - 1 - m')]
  have hsum_nn : 0 ≤ ∑ j ∈ (Finset.range K).erase m', (1 : ℝ) / ((m' : ℝ) - j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpos : 0 ≤ μ * (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) *
      ∑ j ∈ (Finset.range K).erase m', (1 : ℝ) / ((m' : ℝ) - j) ^ 2) := by
    have : 0 ≤ γ - γ₀ / 2 := by linarith
    positivity
  have hnorm_m : ‖fullSpaceStress squareLattice μ γ 1 (bandPlasticity K γ₀ 1)
        ((2 * (m' : ℝ)) • e₁)‖ / μ ≤
      γ - γ₀ / 2 + (γ₀ / 8 : ℝ) * (Real.pi ^ 2 / 3) := by
    rw [hstress, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos,
      mul_div_cancel_left₀ _ hμ.ne']
    gcongr
  have hend := (norm_halfSpaceStress_band_endpoint hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).2
  have hend_div : γ + γ₀ / 8 ≤
      ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ / μ := by
    rw [le_div_iff₀ hμ]; linarith
  have hm_sq : (1 : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have hm_bd : γ₀ / (16 * (2 * (m : ℝ) + 1) ^ 2) ≤ γ₀ / 16 :=
    div_le_div_of_nonneg_left hγ₀.le (by norm_num) (by linarith)
  have hk_nn : 0 ≤ γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2) := by positivity
  have hgap_uni : halfSpaceUniversalGap ≤ 1 / 8 + (1 / 2 - Real.pi ^ 2 / 24 - 1 / 16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h1 : (1 / 8 + (1 / 2 - Real.pi ^ 2 / 24 - 1 / 16)) * γ₀ ≤
      (γ + γ₀ / 8) - (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) * (Real.pi ^ 2 / 3)) - γ₀ / 16 := by
    linarith [show (γ + γ₀ / 8) - (γ - γ₀ / 2 + (γ₀ / 8 : ℝ) * (Real.pi ^ 2 / 3)) - γ₀ / 16 =
      (1 / 8 + (1 / 2 - Real.pi ^ 2 / 24 - 1 / 16)) * γ₀ by ring]
  nlinarith

private lemma gap_hs_even_row_inside_cols {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m < k) {n : ℤ} (hn : n ≠ 0) :
    halfSpaceUniversalGap * γ₀ ≤
      ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ / μ +
        γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2) -
        ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1)
          (!₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)])‖ / μ -
        γ₀ / (16 * (2 * (m : ℝ) + 1) ^ 2) := by
  have hx_mem : !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff]; change 0 < 2 * (m : ℝ) + 1; positivity
  rw [halfSpaceStress_band_one_eq_fullSpaceStress μ γ γ₀ k hx_mem,
    show !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] + (2 * (k : ℝ) - 1) • e₁ =
      !₂[2 * ((m + k : ℕ) : ℝ), 2 * (n : ℝ)] by
      ext i; fin_cases i
      · simp; ring
      · simp]
  let m' : ℕ := m + k
  let K : ℕ := 2 * k
  let b : ℝ := n
  let x' : Plane := !₂[2 * (m' : ℝ), 2 * b]
  have hm' : m' < K := by omega
  have hm'_mem : m' ∈ Finset.range K := Finset.mem_range.mpr hm'
  have hb : 1 ≤ |b| := by
    simpa only [b, ← Int.cast_abs, Int.cast_one] using
      (Int.cast_le (R := ℝ)).mpr (Int.one_le_abs hn)
  let X : ℝ := ∑ j ∈ Finset.range K, (-2 * ((m' : ℝ) - j) * b) / (((m' : ℝ) - j) ^ 2 + b ^ 2) ^ 2
  let Y : ℝ := ∑ j ∈ Finset.range K, (((m' : ℝ) - j) ^ 2 - b ^ 2) / (((m' : ℝ) - j) ^ 2 + b ^ 2) ^ 2
  have hstep : ∀ s : ℕ, 0 + (2 * (s : ℝ) * 1) • e₁ ∈ (1 : ℝ) • squareLattice := fun s ↦ by
    simpa using two_mul_int_smul_e₁_mem_squareLattice s
  have hband2 : bandPlasticity K γ₀ 1 =
      ∑ s ∈ Finset.range K, ballIncR2 (0 + (2 * (s : ℝ) * 1) • e₁) e₂ γ₀ 1 := by
    rw [bandPlasticity_def]; refine Finset.sum_congr rfl fun s _ ↦ by simp
  have hstress : fullSpaceStress squareLattice μ γ 1 (bandPlasticity K γ₀ 1) x' =
      μ • !₂[(γ₀ / 8 : ℝ) * X, γ + (γ₀ / 8 : ℝ) * Y] := by
    rw [hband2, fullSpaceStress_band_eq (Or.inl rfl) μ γ γ₀ one_pos hstep K]
    have hcomp : ∀ j ∈ Finset.range K,
        eshelbyGrad 1 e₂ (x' - (0 + (2 * (j : ℝ) * 1) • e₁)) -
          (ball (0 + (2 * (j : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂) x' =
        (1 / 8 : ℝ) • !₂[(-2 * ((m' : ℝ) - j) * b) / (((m' : ℝ) - j) ^ 2 + b ^ 2) ^ 2,
          (((m' : ℝ) - j) ^ 2 - b ^ 2) / (((m' : ℝ) - j) ^ 2 + b ^ 2) ^ 2] := by
      intro j _
      have hb_sq : 1 ≤ b ^ 2 := by nlinarith [sq_abs b]
      have hdiff : x' - (0 + (2 * (j : ℝ) * 1) • e₁) = !₂[2 * ((m' : ℝ) - j), 2 * b] := by
        ext i; fin_cases i
        · simp [x']; ring
        · simp [x']
      have hnot_mem : x' ∉ ball (0 + (2 * (j : ℝ) * 1) • e₁) 1 := by
        rw [mem_ball, dist_eq_norm, hdiff, not_lt, ← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow,
          EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs]
        nlinarith [sq_nonneg ((m' : ℝ) - j)]
      have hpair : 1 ≤ (2 * ((m' : ℝ) - j)) ^ 2 + (2 * b) ^ 2 := by
        nlinarith [sq_nonneg ((m' : ℝ) - j)]
      rw [indicator_of_notMem hnot_mem, sub_zero, hdiff, eshelbyGrad_e₂_pair_hs hpair]
      ext i; fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul]
        field_simp; ring
      · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
          PiLp.smul_apply, smul_eq_mul]
        field_simp; ring
    rw [Finset.sum_congr rfl hcomp, ← Finset.smul_sum, smul_smul]
    ext i; fin_cases i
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
    have hf0 : f 0 = 0 := by have := hodd 0; simp only [neg_zero] at this; linarith
    have hX_eq : X = ∑ j ∈ Finset.range K, f ((m' : ℤ) - j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [f]
    have hsplit : Finset.range K = Finset.range m' ∪ insert m' (Finset.Ico (m' + 1) K) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.range m') (insert m' (Finset.Ico (m' + 1) K)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at h1 h2; omega
    have hleft : ∑ j ∈ Finset.range m', f ((m' : ℤ) - j) =
        ∑ l ∈ Finset.Icc 1 m', f (l : ℤ) :=
      Finset.sum_bij (fun j _ ↦ m' - j)
        (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun l hl ↦ ⟨m' - l, by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega,
          by simp only [Finset.mem_Icc] at hl; omega⟩)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; congr 1; omega)
    have hright : ∑ j ∈ Finset.Ico (m' + 1) K, f ((m' : ℤ) - j) =
        -∑ l ∈ Finset.Icc 1 (K - 1 - m'), f (l : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ j - m')
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun l hl ↦ ⟨m' + l, by simp only [Finset.mem_Icc, Finset.mem_Ico] at hl ⊢; omega,
          by simp only [Finset.mem_Icc] at hl; omega⟩)
        (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; rw [← hodd]; congr 1; omega)
    have hcancel : |∑ j ∈ Finset.range K, f ((m' : ℤ) - j)| ≤
        ∑ l ∈ Finset.Icc 1 (max m' (K - 1 - m')), |f (l : ℤ)| := by
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert (by simp),
        show ((m' : ℤ) - m') = 0 by ring, hf0, zero_add, hleft, hright, ← sub_eq_add_neg]
      set R : ℕ := K - 1 - m'
      rcases le_or_gt m' R with hmR | hmR
      · have hI : Finset.Icc 1 R = Finset.Icc 1 m' ∪ Finset.Icc (m' + 1) R := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hD : Disjoint (Finset.Icc 1 m') (Finset.Icc (m' + 1) R) := by
          rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsub : ∑ l ∈ Finset.Icc 1 m', f (l : ℤ) - ∑ l ∈ Finset.Icc 1 R, f (l : ℤ) =
            -∑ l ∈ Finset.Icc (m' + 1) R, f (l : ℤ) := by rw [hI, Finset.sum_union hD]; ring
        rw [hsub, abs_neg]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega) (fun _ _ _ ↦ abs_nonneg _))
      · have hI : Finset.Icc 1 m' = Finset.Icc 1 R ∪ Finset.Icc (R + 1) m' := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hD : Disjoint (Finset.Icc 1 R) (Finset.Icc (R + 1) m') := by
          rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsub : ∑ l ∈ Finset.Icc 1 m', f (l : ℤ) - ∑ l ∈ Finset.Icc 1 R, f (l : ℤ) =
            ∑ l ∈ Finset.Icc (R + 1) m', f (l : ℤ) := by rw [hI, Finset.sum_union hD]; ring
        rw [hsub]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega) (fun _ _ _ ↦ abs_nonneg _))
    rw [hX_eq]
    calc |∑ j ∈ Finset.range K, f ((m' : ℤ) - j)|
        ≤ ∑ l ∈ Finset.Icc 1 (max m' (K - 1 - m')), |f (l : ℤ)| := hcancel
      _ ≤ ∑ l ∈ Finset.Icc 1 (max m' (K - 1 - m')), (3 * √3 / 8 : ℝ) * (1 / (l : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rw [Finset.mem_Icc] at hl
          have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl.1
          have habs : |f (l : ℤ)| = 2 * (l : ℝ) * |b| / ((l : ℝ) ^ 2 + b ^ 2) ^ 2 := by
            simp only [f, Int.cast_natCast, abs_div, abs_of_pos (by positivity :
              0 < ((l : ℝ) ^ 2 + b ^ 2) ^ 2), abs_mul, abs_neg, abs_two, abs_of_pos hl_pos]
          rw [habs, show (3 * √3 / 8 : ℝ) * (1 / (l : ℝ) ^ 2) = 3 * √3 / (8 * (l : ℝ) ^ 2) by
            field_simp]
          exact ShearBand.Series.two_mul_abs_div_sq_add_sq_le hl_pos b
      _ = (3 * √3 / 8 : ℝ) * ∑ l ∈ Finset.Icc 1 (max m' (K - 1 - m')), (1 : ℝ) / (l : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (3 * √3 / 8 : ℝ) * (Real.pi ^ 2 / 6) := by gcongr; exact sum_Icc_one_inv_sq_le_hs _
      _ = √3 * Real.pi ^ 2 / 16 := by ring
  have hY_upper : Y ≤ 0 := by
    have hY_eq : Y = ∑ l ∈ Finset.Icc (-((K - 1 - m' : ℕ) : ℤ)) (m' : ℤ),
        ShearBand.Series.aTerm b l :=
      Finset.sum_bij (fun j _ ↦ (m' : ℤ) - j)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun l hl ↦ ⟨(m' - l).toNat, by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Icc] at hl; omega⟩)
        (fun j _ ↦ by simp [ShearBand.Series.aTerm_def])
    rw [hY_eq]
    exact ShearBand.Series.sum_Icc_aTerm_nonpos_of_one_le_abs hb (K - 1 - m') m'
  have hY_lower : -2 ≤ Y := by
    have hm0 : (-1 : ℝ) ≤ ShearBand.Series.aTerm b 0 := by
      rw [ShearBand.Series.aTerm_zero_right]
      have hb2 : 1 ≤ b ^ 2 := by nlinarith [sq_abs b]
      linarith [div_le_one_of_le₀ hb2 (by positivity : (0 : ℝ) ≤ b ^ 2)]
    have hneg_term : ∀ l : ℤ, l ≠ 0 →
        -(1 : ℝ) / (8 * (l : ℝ) ^ 2) ≤ ShearBand.Series.aTerm b l := fun l hl ↦ by
      rw [ShearBand.Series.aTerm_def, neg_div]
      exact ShearBand.Series.sq_sub_div_sq_add_sq_ge (Int.cast_ne_zero.mpr hl) b
    have hY_eq : Y = ∑ j ∈ Finset.range K, ShearBand.Series.aTerm b ((m' : ℤ) - j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [ShearBand.Series.aTerm_def]
    have hsum_er : ∑ j ∈ (Finset.range K).erase m', (1 : ℝ) / (8 * ((m' : ℝ) - j) ^ 2) ≤
        Real.pi ^ 2 / 24 := by
      have hsplit_er : (Finset.range K).erase m' = Finset.range m' ∪ Finset.Ico (m' + 1) K := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj_er : Disjoint (Finset.range m') (Finset.Ico (m' + 1) K) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have h1 : ∑ j ∈ Finset.range m', (1 : ℝ) / (8 * ((m' : ℝ) - j) ^ 2) =
          (1 / 8 : ℝ) * ∑ l ∈ Finset.Icc 1 m', (1 : ℝ) / (l : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ m' - j)
          (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
          (fun l hl ↦ ⟨m' - l, by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega,
            by simp only [Finset.mem_Icc] at hl; omega⟩)
          (fun j hj ↦ by simp only [Finset.mem_range] at hj; rw [Nat.cast_sub hj.le]; field_simp)
      have h2 : ∑ j ∈ Finset.Ico (m' + 1) K, (1 : ℝ) / (8 * ((m' : ℝ) - j) ^ 2) =
          (1 / 8 : ℝ) * ∑ l ∈ Finset.Icc 1 (K - 1 - m'), (1 : ℝ) / (l : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ j - m')
          (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
          (fun l hl ↦ ⟨m' + l, by simp only [Finset.mem_Icc, Finset.mem_Ico] at hl ⊢; omega,
            by simp only [Finset.mem_Icc] at hl; omega⟩)
          (fun j hj ↦ by
            simp only [Finset.mem_Ico] at hj
            rw [Nat.cast_sub (by omega : m' ≤ j)]; field_simp; ring)
      rw [hsplit_er, Finset.sum_union hdisj_er, h1, h2]
      linarith [sum_Icc_one_inv_sq_le_hs m', sum_Icc_one_inv_sq_le_hs (K - 1 - m')]
    have hsplit_sum : Y ≥ -1 - ∑ j ∈ (Finset.range K).erase m',
        (1 : ℝ) / (8 * ((m' : ℝ) - j) ^ 2) := by
      rw [hY_eq, ← Finset.add_sum_erase _ _ hm'_mem, show ((m' : ℤ) - m') = 0 by ring]
      have hrest : -∑ j ∈ (Finset.range K).erase m', (1 : ℝ) / (8 * ((m' : ℝ) - j) ^ 2) ≤
          ∑ j ∈ (Finset.range K).erase m', ShearBand.Series.aTerm b ((m' : ℤ) - j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_erase] at hj
        simpa [neg_div] using hneg_term ((m' : ℤ) - j) (by omega)
      linarith
    have hpi : Real.pi ^ 2 < 24 := by
      linarith [ShearBand.Series.one_div_16_lt_half_sub_pi_sq_div_24]
    linarith
  have hy_nonneg : 0 ≤ γ + (γ₀ / 8 : ℝ) * Y := by nlinarith
  have hy_le : γ + (γ₀ / 8 : ℝ) * Y ≤ γ := by nlinarith
  have hnorm_x : ‖fullSpaceStress squareLattice μ γ 1 (bandPlasticity K γ₀ 1) x'‖ / μ ≤
      γ + (√3 * Real.pi ^ 2 / 128) ^ 2 / 2 * γ₀ := by
    rw [hstress, norm_smul, Real.norm_of_nonneg hμ.le, mul_div_cancel_left₀ _ hμ.ne',
      EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hx_sq : ((γ₀ / 8 : ℝ) * X) ^ 2 ≤ ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 := by
      have h1 : |(γ₀ / 8 : ℝ) * X| ≤ (√3 * Real.pi ^ 2 / 128) * γ₀ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < γ₀ / 8)]; nlinarith
      rw [← sq_abs ((γ₀ / 8 : ℝ) * X)]
      nlinarith [abs_nonneg ((γ₀ / 8 : ℝ) * X)]
    have hy_sq : (γ + (γ₀ / 8 : ℝ) * Y) ^ 2 ≤ γ ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt (((γ₀ / 8 : ℝ) * X) ^ 2 + (γ + (γ₀ / 8 : ℝ) * Y) ^ 2) ≤
        Real.sqrt (γ ^ 2 + ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hγ_pos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
    have hsq_alg : Real.sqrt (γ ^ 2 + ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2) ≤
        γ + ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 / (2 * γ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : (γ + ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 / (2 * γ)) ^ 2 =
          γ ^ 2 + ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 +
            (((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 / (2 * γ)) ^ 2 := by
        field_simp [hγ_pos.ne']; ring
      nlinarith [sq_nonneg (((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 / (2 * γ))]
    have hgam : ((√3 * Real.pi ^ 2 / 128) * γ₀) ^ 2 / (2 * γ) ≤
        ((√3 * Real.pi ^ 2 / 128) ^ 2 / 2) * γ₀ := by
      rw [mul_pow, show (√3 * Real.pi ^ 2 / 128) ^ 2 * γ₀ ^ 2 / (2 * γ) =
          ((√3 * Real.pi ^ 2 / 128) ^ 2 / 2) * γ₀ * (γ₀ / γ) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hγ_pos).mpr hγ)
    linarith
  have hend := (norm_halfSpaceStress_band_endpoint hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).2
  have hend_div : γ + γ₀ / 8 ≤
      ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ / μ := by
    rw [le_div_iff₀ hμ]; linarith
  have hm_sq : (1 : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hm_bd : γ₀ / (16 * (2 * (m : ℝ) + 1) ^ 2) ≤ γ₀ / 16 :=
    div_le_div_of_nonneg_left hγ₀.le (by norm_num) (by linarith)
  have hk_nn : 0 ≤ γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2) := by positivity
  have hgap_uni : halfSpaceUniversalGap ≤ 1 / 16 - (√3 * Real.pi ^ 2 / 128) ^ 2 / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  nlinarith

/-- Uniform stress gap on the normalized (`δ = 1`, `n₀ = 0`) half-space horizontal shear band across
every point of `halfSpaceLattice \ {(2k + 1) • e₁}`. -/
theorem halfSpaceStress_band_gap_unit {μ γ γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) {x : Plane} (hx : x ∈ halfSpaceLattice)
    (hne : x ≠ (2 * (k : ℝ) + 1) • e₁) :
    halfSpaceUniversalGap * γ₀ ≤
      ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ / μ +
        γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2) -
        ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) x‖ / μ -
        γ₀ / (16 * (x 0) ^ 2) := by
  rcases hx with ⟨m, n, rfl⟩
  by_cases hm_lt : m < k
  · by_cases hn : n = 0
    · subst hn
      have hx_eq : !₂[2 * (m : ℝ) + 1, 2 * ((0 : ℤ) : ℝ)] = (2 * (m : ℝ) + 1) • e₁ := by
        ext i; fin_cases i <;> simp
      rw [hx_eq]
      simpa [e₁_apply_zero] using gap_hs_activated hμ hγ₀ hγ hk hm_lt
    · simpa [Matrix.cons_val_zero] using gap_hs_even_row_inside_cols hμ hγ₀ hγ hk hm_lt hn
  · have hm_ge : k ≤ m := not_lt.mp hm_lt
    have hx_mem : !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] ∈ (halfSpaceOpen : Set Plane) := by
      rw [mem_halfSpaceOpen_iff]; change 0 < 2 * (m : ℝ) + 1; positivity
    have hshift_mem : !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] + (2 * (k : ℝ) - 1) • e₁ ∈
        squareLattice := by
      refine ⟨(m + k : ℤ), n, ?_⟩
      ext i; fin_cases i
      · simp; ring
      · simp
    have hne1 : !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] + (2 * (k : ℝ) - 1) • e₁ ≠ (-2 : ℝ) • e₁ := by
      intro h
      have h0 := congrArg (fun v : Plane ↦ v 0) h
      simp only [PiLp.add_apply, Matrix.cons_val_zero, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul,
        mul_one] at h0
      have : (0 : ℝ) ≤ m := by positivity
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    have hne2 : !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] + (2 * (k : ℝ) - 1) • e₁ ≠
        (2 * ((2 * k : ℕ) : ℝ)) • e₁ := by
      intro h
      apply hne
      have h0 := congrArg (fun v : Plane ↦ v 0) h
      have h1 := congrArg (fun v : Plane ↦ v 1) h
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply,
        e₁_apply_zero, e₁_apply_one, smul_eq_mul, mul_one, mul_zero, add_zero, Nat.cast_mul,
        Nat.cast_ofNat] at h0 h1
      have hm_eq : m = k := Nat.cast_injective (by linarith : (m : ℝ) = k)
      have hn_eq : n = 0 := Int.cast_injective (by
        rw [Int.cast_zero]; linarith : (n : ℝ) = ((0 : ℤ) : ℝ))
      subst hm_eq hn_eq
      ext i; fin_cases i <;> simp
    have hfull := fullSpaceStress_band_gap_unit (Or.inl rfl) hμ hγ₀ hγ
      (by omega : 1 ≤ 2 * k) hshift_mem hne1 hne2
    have hend_eq : ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1)
          ((2 * (k : ℝ) + 1) • e₁)‖ =
        ‖fullSpaceStress squareLattice μ γ 1 (bandPlasticity (2 * k) γ₀ 1) ((-2 : ℝ) • e₁)‖ := by
      rw [(norm_halfSpaceStress_band_endpoint hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).1,
        (norm_fullSpaceStress_band_endpoint (Or.inl rfl) hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀
          (by omega : 1 ≤ 2 * k)).1]
    have hdiv_gap : universalStressGap * γ₀ ≤
        ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ / μ -
          ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1)
            (!₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)])‖ / μ := by
      rw [halfSpaceStress_band_one_eq_fullSpaceStress μ γ γ₀ k hx_mem, hend_eq, ← sub_div,
        le_div_iff₀ hμ]
      linarith
    have hx0_ge : (2 * (k : ℝ) + 1) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 := by
      have : (k : ℝ) ≤ m := Nat.cast_le.mpr hm_ge
      nlinarith
    have hbd_diff : 0 ≤ γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2) -
        γ₀ / (16 * (!₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] : Plane) 0 ^ 2) := by
      simp only [Matrix.cons_val_zero]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left hγ₀.le (by positivity) (by linarith))
    have hgap_uni : halfSpaceUniversalGap ≤ universalStressGap := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hgap_uni hγ₀.le]

/-- **Remark 5.2 (`\label{rem:unifestimate2}`):** There exists a universal constant `c > 0`
(independent of `μ, γ, γ₀, δ, k`) such that for any partial horizontal boundary band of length
`k ≥ 1`, the augmented stress at the active tip `((2k + 1) δ) e₁` exceeds that at every other
point `x ∈ δ • halfSpaceLattice` by at least `c γ₀`. -/
theorem exists_pos_halfSpaceStress_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ γ γ₀ δ : ℝ), 0 < μ → 0 < γ₀ → 0 < δ → γ₀ ≤ γ →
      ∀ k : ℕ, 1 ≤ k →
      let p := ∑ j ∈ Finset.range k, ballIncHalfSpace (((2 * (j : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ
      ∀ x ∈ δ • halfSpaceLattice, x ≠ ((2 * (k : ℝ) + 1) * δ) • e₁ →
        ‖halfSpaceStress μ γ δ p (((2 * (k : ℝ) + 1) * δ) • e₁)‖ / μ +
            γ₀ * δ ^ 2 / (16 * (((2 * (k : ℝ) + 1) * δ)) ^ 2) -
          ‖halfSpaceStress μ γ δ p x‖ / μ - γ₀ * δ ^ 2 / (16 * (x 0) ^ 2) ≥ c * γ₀ := by
  refine ⟨halfSpaceUniversalGap, halfSpaceUniversalGap_pos, ?_⟩
  intro μ γ γ₀ δ hμ hγ₀ hδ hγ k hk p x hx hne
  rcases Set.mem_smul_set.mp hx with ⟨x', hx', rfl⟩
  have hp_eq : p = ∑ j ∈ Finset.range k,
      ballIncHalfSpace (δ • !₂[1, 2 * ((0 : ℤ) : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext i; fin_cases i
    · simp; ring
    · simp
  have hx_open : x' ∈ (halfSpaceOpen : Set Plane) := halfSpaceLattice_subset_halfSpaceOpen hx'
  have hend_open : (2 * (k : ℝ) + 1) • e₁ ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]; positivity
  have hzero_vec : (!₂[0, 2 * ((0 : ℤ) : ℝ)] : Plane) = 0 := by ext i; fin_cases i <;> simp
  have h1 : halfSpaceStress μ γ δ p (((2 * (k : ℝ) + 1) * δ) • e₁) =
      halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁) := by
    rw [hp_eq, show ((2 * (k : ℝ) + 1) * δ) • e₁ = δ • ((2 * (k : ℝ) + 1) • e₁) by module,
      halfSpaceStress_band_translate_scale μ γ γ₀ hδ k 0 ((2 * (k : ℝ) + 1) • e₁) hend_open,
      hzero_vec, sub_zero]
  have h2 : halfSpaceStress μ γ δ p (δ • x') =
      halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) x' := by
    rw [hp_eq, halfSpaceStress_band_translate_scale μ γ γ₀ hδ k 0 x' hx_open, hzero_vec, sub_zero]
  have hne' : x' ≠ (2 * (k : ℝ) + 1) • e₁ := fun h ↦ hne (by rw [h]; module)
  have h0_eq : (δ • x') 0 = δ * x' 0 := by simp
  have hbd1 : γ₀ * δ ^ 2 / (16 * ((2 * (k : ℝ) + 1) * δ) ^ 2) =
      γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2) := by field_simp [hδ.ne']
  have hx'0_ne : x' 0 ≠ 0 := (mem_halfSpaceOpen_iff.mp hx_open).ne'
  have hbd2 : γ₀ * δ ^ 2 / (16 * ((δ • x') 0) ^ 2) = γ₀ / (16 * (x' 0) ^ 2) := by
    rw [h0_eq]; field_simp [hδ.ne', hx'0_ne]
  rw [h1, h2, hbd1, hbd2]
  exact halfSpaceStress_band_gap_unit hμ hγ₀ hγ hk hx' hne'

private lemma halfSpaceArgmin_band_eq {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + 3 * γ₀ / 16) (hγ : γ₀ ≤ γ) (n₀ : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    let p := ∑ j ∈ Finset.range k,
      ballIncHalfSpace (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ
    halfSpaceArgmin μ σ_c γ γ₀ δ p =
      { ballIncHalfSpace (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (k : ℝ) * δ) • e₁) e₂ γ₀ δ } := by
  intro p
  let x_end : Plane := δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (k : ℝ) * δ) • e₁
  have hx_end_mem : x_end ∈ δ • halfSpaceLattice := halfSpace_step_mem_smul n₀ k
  have hx_end_open : ((2 * (k : ℝ) + 1) • e₁) ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]; positivity
  have htrans : ∀ x' ∈ halfSpaceLattice,
      halfSpaceStress μ γ δ p (δ • x') =
        halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) (x' - !₂[0, 2 * (n₀ : ℝ)]) :=
    fun x' hx' ↦ halfSpaceStress_band_translate_scale μ γ γ₀ hδ k n₀ x'
      (halfSpaceLattice_subset_halfSpaceOpen hx')
  have hx_end_eq : x_end = δ • ((2 * (k : ℝ) + 1) • e₁ + !₂[0, 2 * (n₀ : ℝ)]) := by
    ext i; fin_cases i
    · simp [x_end]; ring
    · simp [x_end]
  have hval_end : halfSpaceStress μ γ δ p x_end =
      (μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2)) •
        e₂ := by
    have hshift_open : ((2 * (k : ℝ) + 1) • e₁ + !₂[0, 2 * (n₀ : ℝ)]) ∈
        (halfSpaceOpen : Set Plane) := by
      rw [mem_halfSpaceOpen_iff, PiLp.add_apply]
      have h0 : (!₂[0, 2 * (n₀ : ℝ)] : Plane) 0 = 0 := rfl
      rw [h0, add_zero]
      exact mem_halfSpaceOpen_iff.mp hx_end_open
    rw [hx_end_eq, halfSpaceStress_band_translate_scale μ γ γ₀ hδ k n₀ _ hshift_open]
    simpa using halfSpaceStress_band_endpoint_eq μ γ γ₀ k
  have hnorm_end : ‖halfSpaceStress μ γ δ p x_end‖ =
      μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    have hpos : 0 ≤ μ * (γ + (γ₀ / 8 : ℝ) *
        ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      have : 0 ≤ γ := hγ₀.le.trans hγ
      positivity
    rw [hval_end, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos]
  have hx_end_0 : x_end 0 = δ * (2 * (k : ℝ) + 1) := by simp [x_end]; ring
  have hthr_strict : σ_c + γ₀ * μ / 4 <
      ‖halfSpaceStress μ γ δ p x_end‖ + γ₀ * μ * δ ^ 2 / (16 * (x_end 0) ^ 2) := by
    have hthr_eq : σ_c + γ₀ * μ / 4 = μ * (γ + γ₀ / 16) := by
      rw [hγ_eq]; field_simp [hμ.ne']; ring
    have hsum_ge : 1 ≤ ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
      calc (1 : ℝ) = (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ 2 := by norm_num
        _ ≤ ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
            Finset.single_le_sum
              (fun (j : ℕ) _ ↦ (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) ^ 2))
              (Finset.mem_range.mpr (by omega))
    have hbd_pos : 0 < γ₀ * μ * δ ^ 2 / (16 * (x_end 0) ^ 2) := by rw [hx_end_0]; positivity
    rw [hthr_eq, hnorm_end]
    nlinarith [mul_pos hμ hγ₀]
  have hmax_all : ∀ y' ∈ δ • halfSpaceLattice,
      ‖halfSpaceStress μ γ δ p y'‖ + γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) ≤
        ‖halfSpaceStress μ γ δ p x_end‖ + γ₀ * μ * δ ^ 2 / (16 * (x_end 0) ^ 2) ∧
      (y' ≠ x_end →
        ‖halfSpaceStress μ γ δ p y'‖ + γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) <
          ‖halfSpaceStress μ γ δ p x_end‖ + γ₀ * μ * δ ^ 2 / (16 * (x_end 0) ^ 2)) := by
    intro y' hy'
    rcases Set.mem_smul_set.mp hy' with ⟨y₀, ⟨m, n, rfl⟩, rfl⟩
    let y_sh : Plane := !₂[2 * (m : ℝ) + 1, 2 * ((n - n₀ : ℤ) : ℝ)]
    have hy_sh_mem : y_sh ∈ halfSpaceLattice := ⟨m, n - n₀, rfl⟩
    have hstress_y' : halfSpaceStress μ γ δ p (δ • !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)]) =
        halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) y_sh := by
      rw [htrans _ ⟨m, n, rfl⟩]
      congr 1
      ext i; fin_cases i
      · simp [y_sh]
      · simp [y_sh]; ring
    have hstress_end : ‖halfSpaceStress μ γ δ p x_end‖ =
        ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) ((2 * (k : ℝ) + 1) • e₁)‖ := by
      rw [hnorm_end, (norm_halfSpaceStress_band_endpoint hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk).1]
    have h0_y' : (δ • (!₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] : Plane)) 0 = δ * y_sh 0 := by
      simp [y_sh]
    have hy_sh0_ne : y_sh 0 ≠ 0 := by
      change (2 * (m : ℝ) + 1) ≠ 0
      positivity
    have hbd_y' :
        γ₀ * μ * δ ^ 2 / (16 * ((δ • (!₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] : Plane)) 0) ^ 2) =
        μ * (γ₀ / (16 * (y_sh 0) ^ 2)) := by
      rw [h0_y']; field_simp [hδ.ne', hy_sh0_ne]
    have hbd_end : γ₀ * μ * δ ^ 2 / (16 * (x_end 0) ^ 2) =
        μ * (γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2)) := by
      rw [hx_end_0]; field_simp [hδ.ne']
    by_cases heq : δ • (!₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] : Plane) = x_end
    · rw [heq]; exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
    · have hne_sh : y_sh ≠ (2 * (k : ℝ) + 1) • e₁ := by
        intro h
        apply heq
        have h0 := congrArg (fun v : Plane ↦ v 0) h
        have h1 := congrArg (fun v : Plane ↦ v 1) h
        simp only [y_sh, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply,
          e₁_apply_zero, e₁_apply_one, smul_eq_mul, mul_one, mul_zero] at h0 h1
        have hm_eq : m = k := Nat.cast_injective (by linarith : (m : ℝ) = k)
        have hn_eq : n = n₀ := by
          have hcast : ((n - n₀ : ℤ) : ℝ) = 0 := by linarith
          have hint : n - n₀ = 0 := Int.cast_injective (α := ℝ) (by simpa using hcast)
          omega
        subst hm_eq hn_eq
        ext i; fin_cases i
        · simp [x_end]; ring
        · simp [x_end]
      have hgap := halfSpaceStress_band_gap_unit hμ hγ₀ hγ hk hy_sh_mem hne_sh
      have hgap_pos : 0 < halfSpaceUniversalGap * γ₀ := mul_pos halfSpaceUniversalGap_pos hγ₀
      have hlt_div : ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) y_sh‖ / μ +
            γ₀ / (16 * (y_sh 0) ^ 2) <
          ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1)
              ((2 * (k : ℝ) + 1) • e₁)‖ / μ +
            γ₀ / (16 * (2 * (k : ℝ) + 1) ^ 2) := by linarith
      have hlt_mul := mul_lt_mul_of_pos_left hlt_div hμ
      rw [mul_add, mul_add, mul_div_cancel₀ _ hμ.ne', mul_div_cancel₀ _ hμ.ne', ← hstress_y',
        ← hstress_end, ← hbd_y', ← hbd_end] at hlt_mul
      exact ⟨hlt_mul.le, fun _ ↦ hlt_mul⟩
  have hmu_ne : μ * (γ + (γ₀ / 8 : ℝ) *
      ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≠ 0 := by
    have : 0 < γ := lt_of_lt_of_le hγ₀ hγ
    have : 0 ≤ ∑ j ∈ Finset.range (2 * k), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  ext q
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hq
    rcases mem_halfSpaceIncrements_of_mem_argmin hq with rfl | ⟨ν, y, hν, hy, rfl⟩
    · exfalso
      have h0 := (zero_mem_argmin_halfSpaceEnergyChange_iff hγ₀ hδ p).mp hq x_end hx_end_mem
      linarith
    · rw [mem_argmin_halfSpaceEnergyChange_iff hμ hσ hγ₀ hδ p hy hν] at hq
      rcases hq with ⟨hν_eq, hmax, _⟩
      have hy_eq : y = x_end := by
        by_contra hne
        have hlt := (hmax_all y hy).2 hne
        have hle := hmax x_end hx_end_mem
        linarith
      subst hy_eq
      have hdir : ν = e₂ := by
        rw [hν_eq, hnorm_end, hval_end, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]
      subst hdir
      rfl
  · rintro rfl
    rw [mem_argmin_halfSpaceEnergyChange_iff hμ hσ hγ₀ hδ p hx_end_mem norm_e₂]
    refine ⟨?_, fun y' hy' ↦ (hmax_all y' hy').1, hthr_strict.le⟩
    rw [hnorm_end, hval_end, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]

private lemma halfSpaceBcal_band {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + 3 * γ₀ / 16) (hγ : γ₀ ≤ γ) :
    ∀ k : ℕ, 1 ≤ k →
      halfSpaceBcal μ σ_c γ γ₀ δ k 0 =
        { ∑ j ∈ Finset.range k,
            ballIncHalfSpace (δ • !₂[1, 2 * (n : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ |
          n : ℤ } := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [halfSpaceBcal_succ, halfSpaceBcal_zero, Set.biUnion_singleton]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
      zero_mul, zero_smul, add_zero]
    ext p
    simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, hq_min, hadd⟩, hne⟩
      rw [zero_add] at hadd
      subst hadd
      rcases mem_halfSpaceIncrements_of_mem_argmin hq_min with hq0 | ⟨ν, y, hν, hy, hq⟩
      · exact absurd hq0 hne
      · rw [hq, mem_argmin_halfSpaceEnergyChange_iff hμ hσ hγ₀ hδ 0 hy hν,
          halfSpaceStress_zero] at hq_min
        have hpos : 0 < μ * γ := mul_pos hμ (lt_of_lt_of_le hγ₀ hγ)
        have hν_eq : ν = e₂ := by
          rw [hq_min.1, show μ • (γ • e₂) = (μ * γ) • e₂ by module, norm_smul, norm_e₂, mul_one,
            Real.norm_of_nonneg hpos.le, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        have hy_fst : y 0 = δ := by
          have hy1 : δ ≤ y 0 := le_fst_of_mem_smul_halfSpaceLattice hδ hy
          have h10 := hq_min.2.1 (δ • !₂[1, 0]) ⟨!₂[1, 0], ⟨0, 0, by simp⟩, rfl⟩
          have hnorm0 : ‖μ • (γ • e₂)‖ = μ * γ := by
            rw [show μ • (γ • e₂) = (μ * γ) • e₂ by module, norm_smul, norm_e₂, mul_one,
              Real.norm_of_nonneg hpos.le]
          rw [halfSpaceStress_zero, hnorm0] at h10
          have h0_eq : (δ • (!₂[1, 0] : Plane)) 0 = δ := by simp
          rw [h0_eq] at h10
          have hdiv_le : γ₀ * μ * δ ^ 2 / (16 * δ ^ 2) ≤ γ₀ * μ * δ ^ 2 / (16 * (y 0) ^ 2) := by
            linarith
          have hsq : (y 0) ^ 2 ≤ δ ^ 2 := by
            by_contra hlt
            push Not at hlt
            have hstrict : γ₀ * μ * δ ^ 2 / (16 * (y 0) ^ 2) < γ₀ * μ * δ ^ 2 / (16 * δ ^ 2) :=
              div_lt_div_of_pos_left (mul_pos (mul_pos hγ₀ hμ) (sq_pos_of_pos hδ))
                (by positivity) (by linarith)
            linarith
          nlinarith
        rcases Set.mem_smul_set.mp hy with ⟨y', ⟨m, n, rfl⟩, rfl⟩
        have hm0 : m = 0 := by
          have : δ * (2 * (m : ℝ) + 1) = δ := by simpa using hy_fst
          have h2m : (2 * (m : ℝ) + 1) = 1 := mul_left_cancel₀ hδ.ne' (by linarith)
          exact Nat.cast_injective (by
            rw [Nat.cast_zero]; linarith : (m : ℝ) = ((0 : ℕ) : ℝ))
        subst hm0
        refine ⟨n, ?_⟩
        rw [hq, hν_eq]
        congr 1
        ext i; fin_cases i <;> simp
    · rintro ⟨n, rfl⟩
      have hy_mem : δ • !₂[1, 2 * (n : ℝ)] ∈ δ • halfSpaceLattice :=
        ⟨!₂[1, 2 * (n : ℝ)], ⟨0, n, by simp⟩, rfl⟩
      refine ⟨⟨ballIncHalfSpace (δ • !₂[1, 2 * (n : ℝ)]) e₂ γ₀ δ, ?_, zero_add _⟩,
        ballIncHalfSpace_ne_zero hδ (le_fst_of_mem_smul_halfSpaceLattice hδ hy_mem) norm_e₂ hγ₀.ne'⟩
      rw [mem_argmin_halfSpaceEnergyChange_iff hμ hσ hγ₀ hδ 0 hy_mem norm_e₂, halfSpaceStress_zero]
      have hpos : 0 < μ * γ := mul_pos hμ (lt_of_lt_of_le hγ₀ hγ)
      have hnorm0 : ‖(μ * γ) • e₂‖ = μ * γ := by
        rw [norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos.le]
      have h0_eq : (δ • (!₂[1, 2 * (n : ℝ)] : Plane)) 0 = δ := by simp
      refine ⟨?_, fun y' hy' ↦ ?_, ?_⟩
      · rw [show μ • (γ • e₂) = (μ * γ) • e₂ by module, hnorm0, smul_smul,
          inv_mul_cancel₀ hpos.ne', one_smul]
      · rw [halfSpaceStress_zero, show μ • (γ • e₂) = (μ * γ) • e₂ by module, hnorm0, h0_eq]
        have hy'1 : δ ≤ y' 0 := le_fst_of_mem_smul_halfSpaceLattice hδ hy'
        have hy'0_pos : 0 < y' 0 := lt_of_lt_of_le hδ hy'1
        have hsq : δ ^ 2 ≤ (y' 0) ^ 2 := by nlinarith
        have hle : γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) ≤ γ₀ * μ * δ ^ 2 / (16 * δ ^ 2) :=
          div_le_div_of_nonneg_left (mul_pos (mul_pos hγ₀ hμ) (sq_pos_of_pos hδ)).le
            (by positivity) (by linarith)
        linarith
      · rw [show μ • (γ • e₂) = (μ * γ) • e₂ by module, hnorm0, h0_eq, hγ_eq]
        have hbd : γ₀ * μ * δ ^ 2 / (16 * δ ^ 2) = γ₀ * μ / 16 := by field_simp [hδ.ne']
        rw [hbd]; field_simp [hμ.ne']; ring_nf; exact le_rfl
  | succ k hk ih =>
    rw [halfSpaceBcal_succ, ih]
    ext p
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨ptilde, ⟨n₀, rfl⟩, ⟨q, hq_min, hadd⟩, _⟩
      rw [halfSpaceArgmin_band_eq hμ hσ hγ₀ hδ hγ_eq hγ n₀ hk] at hq_min
      rw [hq_min] at hadd
      rw [← hadd]
      refine ⟨n₀, ?_⟩
      rw [Finset.sum_range_succ]
    · rintro ⟨n₀, rfl⟩
      refine ⟨∑ j ∈ Finset.range k,
          ballIncHalfSpace (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ,
        ⟨n₀, rfl⟩, ⟨ballIncHalfSpace (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (k : ℝ) * δ) • e₁) e₂ γ₀ δ,
          ?_, ?_⟩, ?_⟩
      · rw [halfSpaceArgmin_band_eq hμ hσ hγ₀ hδ hγ_eq hγ n₀ hk]; rfl
      · rw [Finset.sum_range_succ]
      · intro heq
        have hq0 : ballIncHalfSpace
            (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (k : ℝ) * δ) • e₁) e₂ γ₀ δ = 0 := by
          have := congrArg (· - ∑ j ∈ Finset.range k,
            ballIncHalfSpace (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ) heq
          simpa [Finset.sum_range_succ] using this
        exact ballIncHalfSpace_ne_zero hδ
          (le_fst_of_mem_smul_halfSpaceLattice hδ (halfSpace_step_mem_smul n₀ k))
          norm_e₂ hγ₀.ne' hq0

/-- **Theorem 5.1 (`\label{th:shearneumann}`):** For `μ, σ_c, γ₀, δ > 0` and
`γ = σ_c / μ + 3 γ₀ / 16 ≥ γ₀` on the half-space `ℝ²₊` with Neumann BC on `{0} × ℝ` and
offset lattice `Λ₊`, the permissible set `\Acal_k(0)` for every `k ≥ 1` consists of `0`
together with all boundary-initiated horizontal `k`-zone shear bands starting at `δ(1, 2n)`
(`n ∈ ℤ`). -/
theorem shearBand_halfSpace {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + 3 * γ₀ / 16) (hγ : γ₀ ≤ γ) :
    ∀ k : ℕ, 1 ≤ k →
      halfSpaceAcal μ σ_c γ γ₀ δ k 0 =
        {0} ∪ { ∑ j ∈ Finset.range k,
          ballIncHalfSpace (δ • !₂[1, 2 * (n : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ |
          n : ℤ } := by
  intro k hk
  have h0_min : (0 : HalfSpacePlasticity) ∈ halfSpaceArgmin μ σ_c γ γ₀ δ 0 := by
    rw [zero_mem_argmin_halfSpaceEnergyChange_iff hγ₀ hδ 0]
    intro y' hy'
    have hpos : 0 < μ * γ := mul_pos hμ (lt_of_lt_of_le hγ₀ hγ)
    rw [halfSpaceStress_zero, show μ • (γ • e₂) = (μ * γ) • e₂ by module, norm_smul, norm_e₂,
      mul_one, Real.norm_of_nonneg hpos.le]
    have hy'1 : δ ≤ y' 0 := le_fst_of_mem_smul_halfSpaceLattice hδ hy'
    have hy'0_pos : 0 < y' 0 := lt_of_lt_of_le hδ hy'1
    have hsq : δ ^ 2 ≤ (y' 0) ^ 2 := by nlinarith
    have hle : γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) ≤ γ₀ * μ / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos hγ₀ hμ]
    rw [hγ_eq]
    have heq : μ * (σ_c / μ + 3 * γ₀ / 16) = σ_c + 3 * γ₀ * μ / 16 := by
      field_simp [hμ.ne']
    linarith
  induction k, hk using Nat.le_induction with
  | base =>
    rw [halfSpaceAcal_succ, halfSpaceBcal_band hμ hσ hγ₀ hδ hγ_eq hγ 1 le_rfl]
    have hloop : (⋃ ptilde ∈ halfSpaceAcal μ σ_c γ γ₀ δ 0 0,
        ((fun q ↦ ptilde + q) '' halfSpaceArgmin μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}) = {0} := by
      rw [halfSpaceAcal_zero, Set.biUnion_singleton]
      ext p
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨0, h0_min, zero_add 0⟩, rfl⟩
    rw [hloop, Set.union_comm]
  | succ k hk ih =>
    rw [halfSpaceAcal_succ, halfSpaceBcal_band hμ hσ hγ₀ hδ hγ_eq hγ (k + 1) (by omega), ih]
    have hloop : (⋃ ptilde ∈ ({0} ∪ { ∑ j ∈ Finset.range k,
          ballIncHalfSpace (δ • !₂[1, 2 * (n : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ |
          n : ℤ } : Set HalfSpacePlasticity),
        ((fun q ↦ ptilde + q) '' halfSpaceArgmin μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}) = {0} := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff,
        Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ptilde, hpt, ⟨q, hq_min, hadd⟩, rfl⟩
        rcases hpt with rfl | ⟨n₀, rfl⟩
        · rfl
        · exfalso
          have hq0 : q = 0 := by
            have := congrArg (· - ∑ j ∈ Finset.range k,
              ballIncHalfSpace (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ) hadd
            simpa using this
          rw [hq0, halfSpaceArgmin_band_eq hμ hσ hγ₀ hδ hγ_eq hγ n₀ hk] at hq_min
          exact ballIncHalfSpace_ne_zero hδ
            (le_fst_of_mem_smul_halfSpaceLattice hδ (halfSpace_step_mem_smul n₀ k))
            norm_e₂ hγ₀.ne' hq_min.symm
      · rintro rfl; exact ⟨0, Or.inl rfl, ⟨0, h0_min, zero_add 0⟩, rfl⟩
    rw [hloop, Set.union_comm]

end Papers.arxiv_2609_37584.ShearBand.HalfSpace

end
