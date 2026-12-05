/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.Envelope
public import Papers.arxiv_2604_05578.LimitProblem

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Barles–Perthame Half-Relaxed Limits and Core Lifted Test Functions

Defines `upperShellVal`, `lowerShellVal`, `barlesUpperHalfLimit`, `barlesLowerHalfLimit`,
`eLastProj`, and `perturbedCore`, proving semicontinuity, localization, and `C²` calculus
(`arXiv:2604.05578v1`, Section 7.2, `[BBI2, Theorem 4.1]`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius Pointwise RealInnerProductSpace

/-! ### Section 1: Barles–Perthame Shell Extrema and Half-Relaxed Limits -/

section HalfRelaxedDefinitions

/-- Shell supremum `sup {v(z) | δ ∈ (0, ε), v ∈ S δ, z ∈ closure Ω_δ, ‖x - z.fst‖ < ε}`. -/
def upperShellVal {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (S : ℝ → Set (ThinVec N → ℝ)) (ε : ℝ) (x : SpatialVec N) : ℝ :=
  sSup {r : ℝ | ∃ δ ∈ Ioo 0 ε, ∃ v ∈ S δ,
    ∃ z ∈ closure (thinDomain Ω gMinus gPlus δ), ‖x - z.fst‖ < ε ∧ r = v z}
theorem upperShellVal_def {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (S : ℝ → Set (ThinVec N → ℝ)) (ε : ℝ) : upperShellVal Ω gMinus gPlus S ε = fun x ↦ sSup
      {r : ℝ | ∃ δ ∈ Ioo 0 ε, ∃ v ∈ S δ, ∃ z ∈ closure (thinDomain Ω gMinus gPlus δ),
        ‖x - z.fst‖ < ε ∧ r = v z} := by ext x; rw [upperShellVal]
@[simp, grind =] theorem upperShellVal_apply {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (S : ℝ → Set (ThinVec N → ℝ)) (ε : ℝ) (x : SpatialVec N) :
    upperShellVal Ω gMinus gPlus S ε x = sSup {r : ℝ | ∃ δ ∈ Ioo 0 ε, ∃ v ∈ S δ, ∃ z ∈ closure
      (thinDomain Ω gMinus gPlus δ), ‖x - z.fst‖ < ε ∧ r = v z} := by rw [upperShellVal]

/-- Shell infimum `inf {v(z) | δ ∈ (0, ε), v ∈ S δ, z ∈ closure Ω_δ, ‖x - z.fst‖ < ε}`. -/
def lowerShellVal {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (S : ℝ → Set (ThinVec N → ℝ)) (ε : ℝ) (x : SpatialVec N) : ℝ :=
  sInf {r : ℝ | ∃ δ ∈ Ioo 0 ε, ∃ v ∈ S δ,
    ∃ z ∈ closure (thinDomain Ω gMinus gPlus δ), ‖x - z.fst‖ < ε ∧ r = v z}
theorem lowerShellVal_def {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (S : ℝ → Set (ThinVec N → ℝ)) (ε : ℝ) : lowerShellVal Ω gMinus gPlus S ε = fun x ↦ sInf
      {r : ℝ | ∃ δ ∈ Ioo 0 ε, ∃ v ∈ S δ, ∃ z ∈ closure (thinDomain Ω gMinus gPlus δ),
        ‖x - z.fst‖ < ε ∧ r = v z} := by ext x; rw [lowerShellVal]
@[simp, grind =] theorem lowerShellVal_apply {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (S : ℝ → Set (ThinVec N → ℝ)) (ε : ℝ) (x : SpatialVec N) :
    lowerShellVal Ω gMinus gPlus S ε x = sInf {r : ℝ | ∃ δ ∈ Ioo 0 ε, ∃ v ∈ S δ, ∃ z ∈ closure
      (thinDomain Ω gMinus gPlus δ), ‖x - z.fst‖ < ε ∧ r = v z} := by rw [lowerShellVal]

/-- Barles–Perthame upper half-relaxed limit `u^+(x) = inf_{ε ∈ (0, ε₁)} upperShellVal ε x`. -/
def barlesUpperHalfLimit {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (S : ℝ → Set (ThinVec N → ℝ)) (ε₁ : ℝ) (x : SpatialVec N) : ℝ :=
  sInf ((fun ε ↦ upperShellVal Ω gMinus gPlus S ε x) '' Ioo 0 ε₁)
theorem barlesUpperHalfLimit_def {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (S : ℝ → Set (ThinVec N → ℝ)) (ε₁ : ℝ) :
    barlesUpperHalfLimit Ω gMinus gPlus S ε₁ = fun x ↦ sInf ((fun ε ↦
      upperShellVal Ω gMinus gPlus S ε x) '' Ioo 0 ε₁) := by ext x; rw [barlesUpperHalfLimit]
@[simp, grind =] theorem barlesUpperHalfLimit_apply {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (S : ℝ → Set (ThinVec N → ℝ)) (ε₁ : ℝ) (x : SpatialVec N) :
    barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x = sInf ((fun ε ↦
      upperShellVal Ω gMinus gPlus S ε x) '' Ioo 0 ε₁) := by rw [barlesUpperHalfLimit]

/-- Barles–Perthame lower half-relaxed limit `u^-(x) = sup_{ε ∈ (0, ε₁)} lowerShellVal ε x`. -/
def barlesLowerHalfLimit {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (S : ℝ → Set (ThinVec N → ℝ)) (ε₁ : ℝ) (x : SpatialVec N) : ℝ :=
  sSup ((fun ε ↦ lowerShellVal Ω gMinus gPlus S ε x) '' Ioo 0 ε₁)
theorem barlesLowerHalfLimit_def {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (S : ℝ → Set (ThinVec N → ℝ)) (ε₁ : ℝ) :
    barlesLowerHalfLimit Ω gMinus gPlus S ε₁ = fun x ↦ sSup ((fun ε ↦
      lowerShellVal Ω gMinus gPlus S ε x) '' Ioo 0 ε₁) := by ext x; rw [barlesLowerHalfLimit]
@[simp, grind =] theorem barlesLowerHalfLimit_apply {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (S : ℝ → Set (ThinVec N → ℝ)) (ε₁ : ℝ) (x : SpatialVec N) :
    barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x = sSup ((fun ε ↦
      lowerShellVal Ω gMinus gPlus S ε x) '' Ioo 0 ε₁) := by rw [barlesLowerHalfLimit]

end HalfRelaxedDefinitions

section HalfRelaxedProperties

variable {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
  {S : ℝ → Set (ThinVec N → ℝ)} {ε₁ C₀ : ℝ}

private def shellSet (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (S : ℝ → Set (ThinVec N → ℝ)) (ε : ℝ) (x : SpatialVec N) : Set ℝ :=
  {r : ℝ | ∃ δ ∈ Ioo 0 ε, ∃ v ∈ S δ,
    ∃ z ∈ closure (thinDomain Ω gMinus gPlus δ), ‖x - z.fst‖ < ε ∧ r = v z}
private lemma lowerShellVal_eq_neg_upperShellVal (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (S : ℝ → Set (ThinVec N → ℝ)) (ε : ℝ) (x : SpatialVec N) :
    lowerShellVal Ω gMinus gPlus S ε x = -upperShellVal Ω gMinus gPlus (fun δ ↦ Neg.neg '' S δ)
      ε x := by
  have heq : shellSet Ω gMinus gPlus (fun δ ↦ Neg.neg '' S δ) ε x =
      -shellSet Ω gMinus gPlus S ε x := by
    ext r; simp only [shellSet, Set.mem_neg, mem_ofPred_eq, mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨δ, hδ, _, ⟨u, hu, rfl⟩, z, hz, hd, rfl⟩; exact ⟨δ, hδ, u, hu, z, hz, hd, by simp⟩
    · rintro ⟨δ, hδ, u, hu, z, hz, hd, _⟩; exact ⟨δ, hδ, -u, ⟨u, hu, rfl⟩, z, hz, hd,
        by simp only [Pi.neg_apply]; linarith⟩
  rw [lowerShellVal_apply, upperShellVal_apply]; change sInf (shellSet Ω gMinus gPlus S ε x) =
    -sSup (shellSet Ω gMinus gPlus (fun δ ↦ Neg.neg '' S δ) ε x); rw [heq, Real.sSup_neg, neg_neg]
private lemma barlesLowerHalfLimit_eq_neg_barlesUpperHalfLimit (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (S : ℝ → Set (ThinVec N → ℝ)) (ε₁ : ℝ) (x : SpatialVec N) :
    barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x =
      -barlesUpperHalfLimit Ω gMinus gPlus (fun δ ↦ Neg.neg '' S δ) ε₁ x := by
  rw [barlesLowerHalfLimit_apply, barlesUpperHalfLimit_apply, ← Real.sSup_neg]; congr 1; ext r
  simp only [Set.mem_neg, mem_image, lowerShellVal_eq_neg_upperShellVal, neg_eq_iff_eq_neg]
private lemma shellSet_nonempty (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ ε₁)
    {x : SpatialVec N} (hx : x ∈ closure Ω) : (shellSet Ω gMinus gPlus S ε x).Nonempty := by
  have hδ : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε0, half_lt_self hε0⟩
  obtain ⟨v, hv⟩ := hS (ε / 2) ⟨hδ.1, hδ.2.trans_le hε1⟩
  obtain ⟨x', hx'Ω, hx'd⟩ := Metric.mem_closure_iff.mp hx ε hε0
  have hx'lt := hlt x' (subset_closure hx'Ω); let y' := (ε / 2) * (gMinus x' + gPlus x') / 2
  refine ⟨v (rowVecToThin x' y'), ε / 2, hδ, v, hv, rowVecToThin x' y', subset_closure ?_, ?_, rfl⟩
  · rw [mem_thinDomain_iff, rowVecToThin_apply]
    exact ⟨hx'Ω, by dsimp [y']; nlinarith [hδ.1], by dsimp [y']; nlinarith [hδ.1]⟩
  · rwa [show (rowVecToThin x' y').fst = x' from by rw [rowVecToThin_apply]; rfl, ← dist_eq_norm]
private lemma shellSet_abs_le (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
    ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀) {ε : ℝ} (hε1 : ε ≤ ε₁)
    {x : SpatialVec N} {r : ℝ} (hr : r ∈ shellSet Ω gMinus gPlus S ε x) : |r| ≤ C₀ :=
  let ⟨δ, hδ, v, hv, z, hz, _, hr⟩ := hr; hr ▸ (hS δ ⟨hδ.1, hδ.2.trans_le hε1⟩).2 v hv z hz
private lemma shellSet_bdd (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
    ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀) {ε : ℝ} (hε1 : ε ≤ ε₁)
    (x : SpatialVec N) : BddBelow (shellSet Ω gMinus gPlus S ε x) ∧ BddAbove (shellSet Ω gMinus
      gPlus S ε x) := ⟨⟨-C₀, fun _ hr ↦ (abs_le.mp (shellSet_abs_le hS hε1 hr)).1⟩,
    ⟨C₀, fun _ hr ↦ (abs_le.mp (shellSet_abs_le hS hε1 hr)).2⟩⟩
private lemma upperShellVal_mono_ε (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀) {ε' ε : ℝ} (hε' : 0 < ε')
    (hε'ε : ε' ≤ ε) (hε1 : ε ≤ ε₁) {x : SpatialVec N} (hx : x ∈ closure Ω) :
    upperShellVal Ω gMinus gPlus S ε' x ≤ upperShellVal Ω gMinus gPlus S ε x := by
  rw [upperShellVal_apply, upperShellVal_apply]
  refine csSup_le_csSup (shellSet_bdd hS hε1 x).2 (shellSet_nonempty hlt (fun δ hδ ↦
    (hS δ hδ).1) hε' (hε'ε.trans hε1) hx) ?_
  rintro _ ⟨δ, hδ, v, hv, z, hz, hd, rfl⟩
  exact ⟨δ, ⟨hδ.1, hδ.2.trans_le hε'ε⟩, v, hv, z, hz, hd.trans_le hε'ε, rfl⟩
private lemma lowerShellVal_le_upperShellVal (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ ε₁) {x : SpatialVec N} (hx : x ∈ closure Ω) :
    -C₀ ≤ lowerShellVal Ω gMinus gPlus S ε x ∧ lowerShellVal Ω gMinus gPlus S ε x ≤
      upperShellVal Ω gMinus gPlus S ε x ∧ upperShellVal Ω gMinus gPlus S ε x ≤ C₀ := by
  have hne := shellSet_nonempty hlt (fun δ hδ ↦ (hS δ hδ).1) hε0 hε1 hx
  obtain ⟨hbel, habv⟩ := shellSet_bdd hS hε1 x; have ⟨r₀, hr₀⟩ := hne
  rw [lowerShellVal_apply, upperShellVal_apply]
  exact ⟨le_csInf hne fun _ hr ↦ (abs_le.mp (shellSet_abs_le hS hε1 hr)).1, (csInf_le hbel
    hr₀).trans (le_csSup habv hr₀), csSup_le hne fun _ hr ↦ (abs_le.mp (shellSet_abs_le hS hε1
    hr)).2⟩
private lemma neg_family_bounds (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
    ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀) : ∀ δ ∈ Ioo 0 ε₁,
    (Neg.neg '' S δ).Nonempty ∧ ∀ v ∈ Neg.neg '' S δ,
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀ := fun δ hδ ↦
  ⟨(hS δ hδ).1.image Neg.neg, fun _ ⟨u, hu, heq⟩ z hz ↦ by
    simpa only [← heq, Pi.neg_apply, abs_neg] using (hS δ hδ).2 u hu z hz⟩
private lemma bddBelow_image_upperShellVal (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ, ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ),
      |v z| ≤ C₀) {x : SpatialVec N} (hx : x ∈ closure Ω) :
    BddBelow ((fun ε ↦ upperShellVal Ω gMinus gPlus S ε x) '' Ioo 0 ε₁) :=
  ⟨-C₀, fun _ ⟨_, hε, heq⟩ ↦ heq ▸ (lowerShellVal_le_upperShellVal hlt hS hε.1 hε.2.le hx).1.trans
    (lowerShellVal_le_upperShellVal hlt hS hε.1 hε.2.le hx).2.1⟩
private lemma tendsto_rowVecToThin_zero_of_closure (hbdd : Bornology.IsBounded Ω)
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) {δ_seq : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ_seq j)
    (hδ_lim : Tendsto δ_seq atTop (𝓝 0)) {ζ_seq : ℕ → ThinVec N} (hζ_mem : ∀ j, ζ_seq j ∈ closure
      (thinDomain Ω gMinus gPlus (δ_seq j))) {x : SpatialVec N}
    (hfst : Tendsto (fun j ↦ (ζ_seq j).fst) atTop (𝓝 x)) :
    Tendsto ζ_seq atTop (𝓝 (rowVecToThin x 0)) := by
  obtain ⟨M₁, hM₁⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hgM
  obtain ⟨M₂, hM₂⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hgP
  have hsnd : ∀ j, ‖(ζ_seq j).snd‖ ≤ δ_seq j * max M₁ M₂ := fun j ↦ by
    have hz := closure_thinDomain_eq hgM hgP hlt (hδ_pos j) ▸ hζ_mem j
    have h1 := (abs_le.mp (Real.norm_eq_abs (gMinus (ζ_seq j).fst) ▸ hM₁ _ hz.1)).1
    have h2 := (abs_le.mp (Real.norm_eq_abs (gPlus (ζ_seq j).fst) ▸ hM₂ _ hz.1)).2
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by nlinarith [hz.2.1, hδ_pos j, le_max_left M₁ M₂],
      by nlinarith [hz.2.2, hδ_pos j, le_max_right M₁ M₂]⟩
  rw [show ζ_seq = fun j ↦ rowVecToThin (ζ_seq j).fst (ζ_seq j).snd from funext fun j ↦
    WithLp.ofLp_injective 2 (by simp [rowVecToThin_apply]; rfl)]
  exact continuous_rowVecToThin.continuousAt.tendsto.comp (hfst.prodMk_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hsnd
      (by simpa only [zero_mul] using hδ_lim.mul_const (max M₁ M₂)))))

section HalfRelaxedShared

variable (hε₁ : 0 < ε₁) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) (hS : ∀ δ ∈ Ioo 0 ε₁,
  (S δ).Nonempty ∧ ∀ v ∈ S δ, ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀)
include hε₁ hlt hS

private lemma abs_barlesUpperHalfLimit_le_aux {x : SpatialVec N} (hx : x ∈ closure Ω) :
    |barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x| ≤ C₀ := by
  rw [barlesUpperHalfLimit_apply]; have hh : ε₁ / 2 ∈ Ioo 0 ε₁ := ⟨half_pos hε₁, half_lt_self hε₁⟩
  refine abs_le.mpr ⟨le_csInf ⟨_, _, hh, rfl⟩ fun _ ⟨_, hε, heq⟩ ↦ heq ▸
    (lowerShellVal_le_upperShellVal hlt hS hε.1 hε.2.le hx).1.trans
      (lowerShellVal_le_upperShellVal hlt hS hε.1 hε.2.le hx).2.1,
    (csInf_le (bddBelow_image_upperShellVal hlt hS hx) ⟨_, hh, rfl⟩).trans
      (lowerShellVal_le_upperShellVal hlt hS hh.1 hh.2.le hx).2.2⟩

/-- Uniform bounds `|u⁺(x)| ≤ C₀`, `|u⁻(x)| ≤ C₀`, and `u⁻(x) ≤ u⁺(x)` on `closure Ω`. -/
theorem barlesHalfLimits_bounds {x : SpatialVec N} (hx : x ∈ closure Ω) :
    |barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x| ≤ C₀ ∧ |barlesLowerHalfLimit Ω gMinus gPlus S ε₁
      x| ≤ C₀ ∧ barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x ≤
      barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x := by
  refine ⟨abs_barlesUpperHalfLimit_le_aux hε₁ hlt hS hx, by
    rw [barlesLowerHalfLimit_eq_neg_barlesUpperHalfLimit, abs_neg]
    exact abs_barlesUpperHalfLimit_le_aux hε₁ hlt (neg_family_bounds hS) hx, ?_⟩
  rw [barlesLowerHalfLimit_apply, barlesUpperHalfLimit_apply]
  have hh : ε₁ / 2 ∈ Ioo 0 ε₁ := ⟨half_pos hε₁, half_lt_self hε₁⟩
  refine csSup_le ⟨_, _, hh, rfl⟩ fun _ ⟨ε', hε', h1⟩ ↦ h1 ▸ le_csInf ⟨_, _, hh, rfl⟩
    fun _ ⟨ε'', hε'', h2⟩ ↦ h2 ▸ ?_
  have hε₀ := lt_min hε'.1 hε''.1
  have hlow : lowerShellVal Ω gMinus gPlus S ε' x ≤ lowerShellVal Ω gMinus gPlus S (min ε' ε'')
      x := by
    rw [lowerShellVal_eq_neg_upperShellVal, lowerShellVal_eq_neg_upperShellVal, neg_le_neg_iff]
    exact upperShellVal_mono_ε hlt (neg_family_bounds hS) hε₀ (min_le_left _ _) hε'.2.le hx
  exact hlow.trans ((lowerShellVal_le_upperShellVal hlt hS hε₀ ((min_le_left _ _).trans hε'.2.le)
    hx).2.1.trans (upperShellVal_mono_ε hlt hS hε₀ (min_le_right _ _) hε''.2.le hx))

theorem abs_barlesUpperHalfLimit_le {x : SpatialVec N} (hx : x ∈ closure Ω) :
    |barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x| ≤ C₀ := (barlesHalfLimits_bounds hε₁ hlt hS hx).1
theorem abs_barlesLowerHalfLimit_le {x : SpatialVec N} (hx : x ∈ closure Ω) :
    |barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x| ≤ C₀ := (barlesHalfLimits_bounds hε₁ hlt hS hx).2.1
theorem barlesLowerHalfLimit_le_barlesUpperHalfLimit {x : SpatialVec N} (hx : x ∈ closure Ω) :
    barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x ≤ barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x :=
  (barlesHalfLimits_bounds hε₁ hlt hS hx).2.2
theorem bddBelow_barlesUpperHalfLimit_image :
    BddBelow (barlesUpperHalfLimit Ω gMinus gPlus S ε₁ '' closure Ω) :=
  ⟨-C₀, fun _ ⟨_, hx, heq⟩ ↦ heq ▸ (abs_le.mp (abs_barlesUpperHalfLimit_le hε₁ hlt hS hx)).1⟩
theorem bddAbove_barlesUpperHalfLimit_image :
    BddAbove (barlesUpperHalfLimit Ω gMinus gPlus S ε₁ '' closure Ω) :=
  ⟨C₀, fun _ ⟨_, hx, heq⟩ ↦ heq ▸ (abs_le.mp (abs_barlesUpperHalfLimit_le hε₁ hlt hS hx)).2⟩
theorem bddBelow_barlesLowerHalfLimit_image :
    BddBelow (barlesLowerHalfLimit Ω gMinus gPlus S ε₁ '' closure Ω) :=
  ⟨-C₀, fun _ ⟨_, hx, heq⟩ ↦ heq ▸ (abs_le.mp (abs_barlesLowerHalfLimit_le hε₁ hlt hS hx)).1⟩
theorem bddAbove_barlesLowerHalfLimit_image :
    BddAbove (barlesLowerHalfLimit Ω gMinus gPlus S ε₁ '' closure Ω) :=
  ⟨C₀, fun _ ⟨_, hx, heq⟩ ↦ heq ▸ (abs_le.mp (abs_barlesLowerHalfLimit_le hε₁ hlt hS hx)).2⟩

/-- Upper semicontinuity of `barlesUpperHalfLimit` on `closure Ω`. -/
theorem upperSemicontinuousOn_barlesUpperHalfLimit :
    UpperSemicontinuousOn (barlesUpperHalfLimit Ω gMinus gPlus S ε₁) (closure Ω) := by
  intro x hx a ha; rw [barlesUpperHalfLimit_apply] at ha
  obtain ⟨_, ⟨ε, hε, rfl⟩, hε_lt⟩ := (csInf_lt_iff (bddBelow_image_upperShellVal hlt hS hx)
    ⟨_, ε₁ / 2, ⟨half_pos hε₁, half_lt_self hε₁⟩, rfl⟩).mp ha; rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds x (half_pos hε.1)] with y hy_ball hy_cl
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
  have hε' : ε / 2 ∈ Ioo 0 ε₁ := ⟨half_pos hε.1, (half_lt_self hε.1).trans hε.2⟩
  rw [barlesUpperHalfLimit_apply]
  refine (csInf_le (bddBelow_image_upperShellVal hlt hS hy_cl) ⟨ε / 2, hε', rfl⟩).trans_lt
    (lt_of_le_of_lt ?_ hε_lt); dsimp only; rw [upperShellVal_apply, upperShellVal_apply]
  refine csSup_le_csSup (shellSet_bdd hS hε.2.le x).2 (shellSet_nonempty hlt
    (fun δ hδ ↦ (hS δ hδ).1) hε'.1 hε'.2.le hy_cl) ?_
  rintro _ ⟨δ, hδ, v, hv, z, hz, hd, rfl⟩
  exact ⟨δ, ⟨hδ.1, hδ.2.trans (half_lt_self hε.1)⟩, v, hv, z, hz,
    by linarith [norm_sub_le_norm_sub_add_norm_sub x y z.fst], rfl⟩

/-- Lower semicontinuity of `barlesLowerHalfLimit` on `closure Ω`. -/
theorem lowerSemicontinuousOn_barlesLowerHalfLimit :
    LowerSemicontinuousOn (barlesLowerHalfLimit Ω gMinus gPlus S ε₁) (closure Ω) := by
  rw [← upperSemicontinuousOn_neg_iff, show -barlesLowerHalfLimit Ω gMinus gPlus S ε₁ =
    barlesUpperHalfLimit Ω gMinus gPlus (fun δ ↦ Neg.neg '' S δ) ε₁ from funext fun x ↦ by
      simp only [Pi.neg_apply, barlesLowerHalfLimit_eq_neg_barlesUpperHalfLimit, neg_neg]]
  exact upperSemicontinuousOn_barlesUpperHalfLimit hε₁ hlt (neg_family_bounds hS)

/-- Sequential attainment of `barlesUpperHalfLimit` at `x₀ ∈ closure Ω`. -/
theorem exists_seq_tendsto_barlesUpperHalfLimit {x₀ : SpatialVec N} (hx₀ : x₀ ∈ closure Ω) :
    ∃ (δ_seq : ℕ → ℝ) (v_seq : ℕ → ThinVec N → ℝ) (z_seq : ℕ → ThinVec N),
      (∀ j, δ_seq j ∈ Ioo 0 ε₁) ∧ Tendsto δ_seq atTop (𝓝[>] 0) ∧ (∀ j, v_seq j ∈ S (δ_seq j)) ∧
      (∀ j, z_seq j ∈ closure (thinDomain Ω gMinus gPlus (δ_seq j))) ∧ Tendsto (fun j ↦
      (z_seq j).fst) atTop (𝓝 x₀) ∧ Tendsto (fun j ↦ v_seq j (z_seq j)) atTop (𝓝
      (barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x₀)) := by
  let uPlus := barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x₀
  have hstep : ∀ j : ℕ, ∃ (δ : ℝ) (v : ThinVec N → ℝ) (z : ThinVec N),
      δ ∈ Ioo 0 (ε₁ / ((j : ℝ) + 2)) ∧ v ∈ S δ ∧ z ∈ closure (thinDomain Ω gMinus gPlus δ) ∧
      ‖x₀ - z.fst‖ < ε₁ / ((j : ℝ) + 2) ∧ |v z - uPlus| < 1 / ((j : ℝ) + 1) := fun j ↦ by
    let d1 : ℝ := 1 / ((j : ℝ) + 1); have hd1 : 0 < d1 := by positivity
    obtain ⟨_, ⟨η, hη, rfl⟩, hη_lt⟩ := (csInf_lt_iff (bddBelow_image_upperShellVal hlt hS hx₀)
      ⟨_, ε₁ / 2, ⟨half_pos hε₁, half_lt_self hε₁⟩, rfl⟩).mp (lt_add_of_pos_right uPlus hd1)
    dsimp only at hη_lt; let μ := min η (ε₁ / ((j : ℝ) + 2))
    have hμ : 0 < μ := lt_min hη.1 (by positivity)
    have hμ_lt : μ < ε₁ := (min_le_right _ _).trans_lt (div_lt_self hε₁ (by linarith))
    have hμ_ge : uPlus ≤ upperShellVal Ω gMinus gPlus S μ x₀ :=
      csInf_le (bddBelow_image_upperShellVal hlt hS hx₀) ⟨μ, ⟨hμ, hμ_lt⟩, rfl⟩
    have hμ_lt' := (upperShellVal_mono_ε hlt hS hμ (min_le_left _ _) hη.2.le hx₀).trans_lt hη_lt
    obtain ⟨_, ⟨δ, hδ, v, hv, z, hz, hdist, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup
      (shellSet_nonempty hlt (fun δ hδ ↦ (hS δ hδ).1) hμ hμ_lt.le hx₀) (upperShellVal_apply Ω
      gMinus gPlus S μ x₀ ▸ sub_lt_self (upperShellVal Ω gMinus gPlus S μ x₀) hd1)
    rw [← upperShellVal_apply] at hr_gt
    have hr_le : v z ≤ upperShellVal Ω gMinus gPlus S μ x₀ := (upperShellVal_apply Ω gMinus gPlus S
      μ x₀).symm ▸ le_csSup (shellSet_bdd hS hμ_lt.le x₀).2 ⟨δ, hδ, v, hv, z, hz, hdist, rfl⟩
    exact ⟨δ, v, z, ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩, hv, hz, hdist.trans_le (min_le_right
      _ _), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose δ_s v_s z_s hδ hv hz hd hbd using hstep
  have ht (a b : ℝ) : Tendsto (fun j : ℕ ↦ a / ((j : ℝ) + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨δ_s, v_s, z_s, fun j ↦ ⟨(hδ j).1, (hδ j).2.trans (div_lt_self hε₁ (by linarith))⟩,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (squeeze_zero (fun j ↦ (hδ j).1.le)
      (fun j ↦ (hδ j).2.le) (ht ε₁ 2)) (.of_forall fun j ↦ (hδ j).1), hv, hz,
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by
      rw [norm_sub_rev]; exact (hd j).le) (ht ε₁ 2)), tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by rw [Real.norm_eq_abs]; exact (hbd j).le)
      (ht 1 1))⟩

/-- Sequential attainment of `barlesLowerHalfLimit` at `x₀ ∈ closure Ω`. -/
theorem exists_seq_tendsto_barlesLowerHalfLimit {x₀ : SpatialVec N} (hx₀ : x₀ ∈ closure Ω) :
    ∃ (δ_seq : ℕ → ℝ) (v_seq : ℕ → ThinVec N → ℝ) (z_seq : ℕ → ThinVec N),
      (∀ j, δ_seq j ∈ Ioo 0 ε₁) ∧ Tendsto δ_seq atTop (𝓝[>] 0) ∧ (∀ j, v_seq j ∈ S (δ_seq j)) ∧
      (∀ j, z_seq j ∈ closure (thinDomain Ω gMinus gPlus (δ_seq j))) ∧ Tendsto (fun j ↦
      (z_seq j).fst) atTop (𝓝 x₀) ∧ Tendsto (fun j ↦ v_seq j (z_seq j)) atTop (𝓝
      (barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x₀)) := by
  obtain ⟨δ_s, w_s, z_s, hδ, hδl, hwm, hzm, hzl, hwl⟩ :=
    exists_seq_tendsto_barlesUpperHalfLimit hε₁ hlt (neg_family_bounds hS) hx₀
  choose v_s hv_m hv_eq using fun j ↦ (mem_image _ _ _).mp (hwm j)
  exact ⟨δ_s, v_s, z_s, hδ, hδl, hv_m, hzm, hzl, by
    rw [barlesLowerHalfLimit_eq_neg_barlesUpperHalfLimit]
    exact hwl.neg.congr fun j ↦ by simp only [← hv_eq j, Pi.neg_apply, neg_neg]⟩

/-- Upper envelope bound along `ζ_j ∈ closure Ω_{δ_j}` with `δ_j → 0⁺`, `ζ_j.fst → x_∞`. -/
theorem eventually_uscEnvelope_lt_of_gt_barlesUpperHalfLimit
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ_seq j) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    {v_seq : ℕ → ThinVec N → ℝ} (hv_mem : ∀ j, v_seq j ∈ S (δ_seq j)) {ζ_seq : ℕ → ThinVec N}
    (hζ_mem : ∀ j, ζ_seq j ∈ closure (thinDomain Ω gMinus gPlus (δ_seq j))) {x_inf : SpatialVec N}
    (hx_inf : x_inf ∈ closure Ω) (hζ_lim : Tendsto (fun j ↦ (ζ_seq j).fst) atTop (𝓝 x_inf))
    {a : ℝ} (ha : barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x_inf < a) : ∀ᶠ j in atTop,
      uscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j))) (v_seq j) (ζ_seq j) < a := by
  rw [barlesUpperHalfLimit_apply] at ha
  obtain ⟨_, ⟨ε, hε, rfl⟩, hε_lt⟩ := (csInf_lt_iff (bddBelow_image_upperShellVal hlt hS hx_inf)
    ⟨_, ε₁ / 2, ⟨half_pos hε₁, half_lt_self hε₁⟩, rfl⟩).mp ha; dsimp only at hε_lt
  have hdist : ∀ᶠ j in atTop, ‖x_inf - (ζ_seq j).fst‖ < ε / 2 := (by simpa only [sub_self,
    norm_zero] using ((tendsto_const_nhds (x := x_inf)).sub hζ_lim).norm : Tendsto (fun j ↦
    ‖x_inf - (ζ_seq j).fst‖) atTop (𝓝 0)).eventually (Iio_mem_nhds (half_pos hε.1))
  filter_upwards [hδ_lim.eventually (Iio_mem_nhds hε.1), hdist] with j hjδ hjdist
  refine ((uscEnvelope_le_sSup (hζ_mem j) ⟨isOpen_ball, mem_ball_self (half_pos hε.1), C₀, fun _
    ⟨z, ⟨_, hzK⟩, heq⟩ ↦ heq ▸ (abs_le.mp ((hS (δ_seq j) ⟨hδ_pos j, hjδ.trans hε.2⟩).2 _
    (hv_mem j) z hzK)).2⟩).trans (csSup_le ⟨v_seq j (ζ_seq j), ζ_seq j, ⟨mem_ball_self
    (half_pos hε.1), hζ_mem j⟩, rfl⟩ ?_)).trans_lt hε_lt
  rintro _ ⟨z, ⟨hzU, hzK⟩, rfl⟩
  have hfst_le : ‖(ζ_seq j).fst - z.fst‖ ≤ ‖ζ_seq j - z‖ := le_of_pow_le_pow_left₀ two_ne_zero
    (norm_nonneg _)
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hzU; rw [upperShellVal_apply]
  exact le_csSup (shellSet_bdd hS hε.2.le x_inf).2 ⟨δ_seq j, ⟨hδ_pos j, hjδ⟩, v_seq j, hv_mem j,
    z, hzK, by linarith [norm_sub_le_norm_sub_add_norm_sub x_inf (ζ_seq j).fst z.fst], rfl⟩

/-- Lower envelope bound along `ζ_j ∈ closure Ω_{δ_j}` with `δ_j → 0⁺`, `ζ_j.fst → x_∞`. -/
theorem eventually_lt_lscEnvelope_of_lt_barlesLowerHalfLimit
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ_seq j) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    {v_seq : ℕ → ThinVec N → ℝ} (hv_mem : ∀ j, v_seq j ∈ S (δ_seq j)) {ζ_seq : ℕ → ThinVec N}
    (hζ_mem : ∀ j, ζ_seq j ∈ closure (thinDomain Ω gMinus gPlus (δ_seq j))) {x_inf : SpatialVec N}
    (hx_inf : x_inf ∈ closure Ω) (hζ_lim : Tendsto (fun j ↦ (ζ_seq j).fst) atTop (𝓝 x_inf))
    {a : ℝ} (ha : a < barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x_inf) : ∀ᶠ j in atTop,
      a < lscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j))) (v_seq j) (ζ_seq j) := by
  have hev := eventually_uscEnvelope_lt_of_gt_barlesUpperHalfLimit hε₁ hlt (neg_family_bounds hS)
    hδ_pos hδ_lim (fun j ↦ ⟨v_seq j, hv_mem j, rfl⟩) hζ_mem hx_inf hζ_lim (a := -a)
    (by rw [barlesLowerHalfLimit_eq_neg_barlesUpperHalfLimit] at ha; linarith)
  filter_upwards [hev] with j hj; rw [uscEnvelope_neg] at hj; linarith

/-- Local extremum localization for `barlesUpperHalfLimit`. -/
theorem exists_isLocalMax_tendsto_barlesUpperHalfLimit (hbdd : Bornology.IsBounded Ω)
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    {x₀ : SpatialVec N} (hx₀ : x₀ ∈ closure Ω) {r ε_loc : ℝ} (hr : 0 < r) (hε_loc : 0 < ε_loc)
    {φ₁ : SpatialVec N → ℝ} {W : ℝ → ThinVec N → ℝ}
    (hφ₁_eq : φ₁ x₀ = barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x₀) (hφ₁_strict : ∀ x ∈ closure Ω ∩
      closedBall x₀ r, x ≠ x₀ → barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x < φ₁ x)
    (hW_cont : ∀ ε ∈ Ioo 0 ε_loc, ContinuousOn (W ε) (closure (thinDomain Ω gMinus gPlus ε) ∩
      {z : ThinVec N | z.fst ∈ closedBall x₀ r})) (hW_lim : ∀ x ∈ closure Ω ∩ closedBall x₀ r,
      Tendsto (fun q : ℝ × ThinVec N ↦ W q.1 q.2) (𝓝 (0, rowVecToThin x 0)) (𝓝 (φ₁ x))) :
    ∃ (δ_seq : ℕ → ℝ) (v_seq : ℕ → ThinVec N → ℝ) (ζ_seq : ℕ → ThinVec N),
      (∀ j, δ_seq j ∈ Ioo 0 (min ε₁ ε_loc)) ∧ Tendsto δ_seq atTop (𝓝[>] 0) ∧
      (∀ j, v_seq j ∈ S (δ_seq j)) ∧ (∀ j, ζ_seq j ∈ closure (thinDomain Ω gMinus gPlus
        (δ_seq j))) ∧ (∀ j, (ζ_seq j).fst ∈ ball x₀ r) ∧
      (∀ j, TauCeti.PDE.TouchesFromAboveOn (closure (thinDomain Ω gMinus gPlus (δ_seq j)))
        (uscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j))) (v_seq j))
        (fun z ↦ W (δ_seq j) z + (uscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j)))
          (v_seq j) (ζ_seq j) - W (δ_seq j) (ζ_seq j))) (ζ_seq j)) ∧ Tendsto ζ_seq atTop
      (𝓝 (rowVecToThin x₀ 0)) ∧ Tendsto (fun j ↦ uscEnvelope (closure (thinDomain Ω gMinus gPlus
      (δ_seq j))) (v_seq j) (ζ_seq j)) atTop (𝓝 (barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x₀)) := by
  obtain ⟨δ₀, v₀, z₀, hδ₀, hδ₀_lim, hv₀, hz₀, hz₀_fst, hv₀_lim⟩ :=
    exists_seq_tendsto_barlesUpperHalfLimit hε₁ hlt hS hx₀
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (((hδ₀_lim.mono_right nhdsWithin_le_nhds).eventually
    (Iio_mem_nhds hε_loc)).and (hz₀_fst.eventually (closedBall_mem_nhds x₀ hr)))
  let δ' j := δ₀ (j + J₀); let v' j := v₀ (j + J₀); let z' j := z₀ (j + J₀)
  let K j := closure (thinDomain Ω gMinus gPlus (δ' j))
  have hδ' : ∀ j, δ' j ∈ Ioo 0 (min ε₁ ε_loc) :=
    fun j ↦ ⟨(hδ₀ _).1, lt_min (hδ₀ _).2 (hJ₀ _ (Nat.le_add_left J₀ j)).1⟩
  have hδ'_nhds := (hδ₀_lim.comp (tendsto_add_atTop_nat J₀)).mono_right nhdsWithin_le_nhds
  have hz'_lim := tendsto_rowVecToThin_zero_of_closure hbdd hgM hgP hlt (fun j ↦ (hδ' j).1)
    hδ'_nhds (fun j ↦ hz₀ (j + J₀)) (hz₀_fst.comp (tendsto_add_atTop_nat J₀))
  have hv'_lb : ∀ j, IsLocallyBoundedOn (v' j) (K j) := fun j ↦
    have hbd := fun z hz ↦ abs_le.mp ((hS _ ⟨(hδ' j).1, (hδ' j).2.trans_le
      (min_le_left _ _)⟩).2 _ (hv₀ (j + J₀)) z hz)
    isLocallyBoundedOn_of_bddBelow_of_bddAbove ⟨-C₀, fun _ ⟨z, hz, heq⟩ ↦ heq ▸ (hbd z hz).1⟩
      ⟨C₀, fun _ ⟨z, hz, heq⟩ ↦ heq ▸ (hbd z hz).2⟩
  choose ζ hζ_mem hζ_max using fun j ↦ UpperSemicontinuousOn.exists_isMaxOn
    (⟨z' j, hz₀ (j + J₀), (hJ₀ _ (Nat.le_add_left J₀ j)).2⟩ :
      (K j ∩ {z : ThinVec N | z.fst ∈ closedBall x₀ r}).Nonempty)
    ((isCompact_closure_thinDomain hbdd hgM hgP hlt (hδ' j).1).inter_right
      (isClosed_closedBall.preimage (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous))
    (((upperSemicontinuousOn_uscEnvelope (hv'_lb j)).mono inter_subset_left).add
      (upperSemicontinuousOn_neg_iff.mpr (hW_cont (δ' j) ⟨(hδ' j).1,
        (hδ' j).2.trans_le (min_le_right _ _)⟩).lowerSemicontinuousOn))
  have hζ_cl : ∀ j, (ζ j).fst ∈ closure Ω ∩ closedBall x₀ r := fun j ↦ by
    have h1 : ζ j ∈ closure (thinDomain Ω gMinus gPlus (δ' j)) := (hζ_mem j).1
    exact ⟨(closure_thinDomain_eq hgM hgP hlt (hδ' j).1 ▸ h1).1, (hζ_mem j).2⟩
  have hgap_ge : ∀ j, v' j (z' j) - W (δ' j) (z' j) ≤ uscEnvelope (K j) (v' j) (ζ j) -
      W (δ' j) (ζ j) := fun j ↦ (sub_le_sub_right (le_uscEnvelope (hv'_lb j) (hz₀ (j + J₀)))
    _).trans (hζ_max j ⟨hz₀ (j + J₀), (hJ₀ _ (Nat.le_add_left J₀ j)).2⟩)
  have hgap_lim : Tendsto (fun j ↦ v' j (z' j) - W (δ' j) (z' j)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, hφ₁_eq, sub_self] using (hv₀_lim.comp (tendsto_add_atTop_nat
      J₀)).sub ((hW_lim x₀ ⟨hx₀, mem_closedBall_self hr.le⟩).comp (hδ'_nhds.prodMk_nhds hz'_lim))
  have hζ_fst_lim : Tendsto (fun j ↦ (ζ j).fst) atTop (𝓝 x₀) := by
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
    obtain ⟨x_inf, ⟨hx_cl, hx_nb⟩, σ, hσ, hσl⟩ := ((hbdd.isCompact_closure.inter_right
      isClosed_closedBall).diff isOpen_ball).tendsto_subseq' (Filter.frequently_atTop.mpr fun a ↦
        have ⟨b, hba, hbd⟩ := hfreq a; ⟨b, hba, hζ_cl b, fun hb ↦ hbd.not_gt
          (by simpa [mem_ball] using hb)⟩)
    let η := (φ₁ x_inf - barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x_inf) / 3
    have hη : 0 < η := div_pos (sub_pos.mpr (hφ₁_strict x_inf hx_cl
      fun h ↦ hx_nb (h ▸ mem_ball_self hε₀))) (by norm_num)
    have hδσ := hδ'_nhds.comp hσ.tendsto_atTop
    have hζσ := tendsto_rowVecToThin_zero_of_closure hbdd hgM hgP hlt (fun n ↦ (hδ' (σ n)).1)
      hδσ (fun n ↦ (hζ_mem (σ n)).1) hσl
    obtain ⟨n, hn1, hn2, hn3⟩ := ((eventually_uscEnvelope_lt_of_gt_barlesUpperHalfLimit hε₁ hlt
      hS (fun n ↦ (hδ' (σ n)).1) hδσ (fun n ↦ hv₀ (σ n + J₀)) (fun n ↦ (hζ_mem (σ n)).1)
      hx_cl.1 hσl (a := barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x_inf + η) (by linarith)).and
      ((((hW_lim x_inf hx_cl).comp (hδσ.prodMk_nhds hζσ)).eventually (Ioi_mem_nhds
        (by linarith : φ₁ x_inf - η < φ₁ x_inf))).and ((hgap_lim.comp hσ.tendsto_atTop).eventually
        (Ioi_mem_nhds (by linarith : -η < 0))))).exists
    have hle := hgap_ge (σ n); dsimp only [Function.comp_apply, K] at hn1 hn2 hn3 hle
    linarith [show 3 * η = φ₁ x_inf - barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x_inf by
      dsimp [η]; ring]
  have hζ_lim := tendsto_rowVecToThin_zero_of_closure hbdd hgM hgP hlt (fun j ↦ (hδ' j).1)
    hδ'_nhds (fun j ↦ (hζ_mem j).1) hζ_fst_lim
  have hlow_lim : Tendsto (fun j ↦ v' j (z' j) - W (δ' j) (z' j) + W (δ' j) (ζ j)) atTop
      (𝓝 (barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x₀)) := by
    simpa only [Function.comp_apply, hφ₁_eq, sub_self, zero_add] using hgap_lim.add
      ((hW_lim x₀ ⟨hx₀, mem_closedBall_self hr.le⟩).comp (hδ'_nhds.prodMk_nhds hζ_lim))
  have hval_lim : Tendsto (fun j ↦ uscEnvelope (K j) (v' j) (ζ j)) atTop
      (𝓝 (barlesUpperHalfLimit Ω gMinus gPlus S ε₁ x₀)) := tendsto_order.mpr
    ⟨fun a ha ↦ (hlow_lim.eventually (Ioi_mem_nhds ha)).mono fun j hj ↦ by linarith [hgap_ge j],
     fun _ hb ↦ eventually_uscEnvelope_lt_of_gt_barlesUpperHalfLimit hε₁ hlt hS (fun j ↦ (hδ' j).1)
       hδ'_nhds (fun j ↦ hv₀ (j + J₀)) (fun j ↦ (hζ_mem j).1) hx₀ hζ_fst_lim hb⟩
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hζ_fst_lim.eventually (ball_mem_nhds x₀ hr))
  refine ⟨fun j ↦ δ' (j + J₁), fun j ↦ v' (j + J₁), fun j ↦ ζ (j + J₁), fun j ↦ hδ' (j + J₁),
    (hδ₀_lim.comp (tendsto_add_atTop_nat J₀)).comp (tendsto_add_atTop_nat J₁), fun j ↦ hv₀ (j +
    J₁ + J₀), fun j ↦ (hζ_mem (j + J₁)).1, fun j ↦ hJ₁ (j + J₁) (Nat.le_add_left J₁ j),
    fun j ↦ ?_, hζ_lim.comp (tendsto_add_atTop_nat J₁), hval_lim.comp (tendsto_add_atTop_nat J₁)⟩
  rw [TauCeti.PDE.touchesFromAboveOn_iff]
  refine ⟨(hζ_mem (j + J₁)).1, by ring, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [(isOpen_ball.preimage (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous).mem_nhds
    (hJ₁ (j + J₁) (Nat.le_add_left J₁ j))] with z hz hzK
  have hle := hζ_max (j + J₁) ⟨hzK, ball_subset_closedBall hz⟩
  simp only [mem_ofPred_eq, Pi.neg_apply, K] at hle; linarith

/-- Local extremum localization for `barlesLowerHalfLimit`. -/
theorem exists_isLocalMin_tendsto_barlesLowerHalfLimit (hbdd : Bornology.IsBounded Ω)
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    {x₀ : SpatialVec N} (hx₀ : x₀ ∈ closure Ω) {r ε_loc : ℝ} (hr : 0 < r) (hε_loc : 0 < ε_loc)
    {φ₁ : SpatialVec N → ℝ} {W : ℝ → ThinVec N → ℝ}
    (hφ₁_eq : φ₁ x₀ = barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x₀) (hφ₁_strict : ∀ x ∈ closure Ω ∩
      closedBall x₀ r, x ≠ x₀ → φ₁ x < barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x)
    (hW_cont : ∀ ε ∈ Ioo 0 ε_loc, ContinuousOn (W ε) (closure (thinDomain Ω gMinus gPlus ε) ∩
      {z : ThinVec N | z.fst ∈ closedBall x₀ r})) (hW_lim : ∀ x ∈ closure Ω ∩ closedBall x₀ r,
      Tendsto (fun q : ℝ × ThinVec N ↦ W q.1 q.2) (𝓝 (0, rowVecToThin x 0)) (𝓝 (φ₁ x))) :
    ∃ (δ_seq : ℕ → ℝ) (v_seq : ℕ → ThinVec N → ℝ) (ζ_seq : ℕ → ThinVec N),
      (∀ j, δ_seq j ∈ Ioo 0 (min ε₁ ε_loc)) ∧ Tendsto δ_seq atTop (𝓝[>] 0) ∧
      (∀ j, v_seq j ∈ S (δ_seq j)) ∧ (∀ j, ζ_seq j ∈ closure (thinDomain Ω gMinus gPlus
        (δ_seq j))) ∧ (∀ j, (ζ_seq j).fst ∈ ball x₀ r) ∧
      (∀ j, TauCeti.PDE.TouchesFromBelowOn (closure (thinDomain Ω gMinus gPlus (δ_seq j)))
        (lscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j))) (v_seq j))
        (fun z ↦ W (δ_seq j) z + (lscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j)))
          (v_seq j) (ζ_seq j) - W (δ_seq j) (ζ_seq j))) (ζ_seq j)) ∧ Tendsto ζ_seq atTop
      (𝓝 (rowVecToThin x₀ 0)) ∧ Tendsto (fun j ↦ lscEnvelope (closure (thinDomain Ω gMinus gPlus
      (δ_seq j))) (v_seq j) (ζ_seq j)) atTop (𝓝 (barlesLowerHalfLimit Ω gMinus gPlus S ε₁ x₀)) := by
  obtain ⟨δ_s, w_s, ζ_s, hδ, hδl, hw, hζ, hζb, ht, hζl, hvl⟩ :=
    exists_isLocalMax_tendsto_barlesUpperHalfLimit hε₁ hlt (neg_family_bounds hS) hbdd hgM hgP hx₀
      hr hε_loc (φ₁ := -φ₁) (W := fun ε ↦ -W ε) (by
        simp only [Pi.neg_apply, barlesLowerHalfLimit_eq_neg_barlesUpperHalfLimit] at hφ₁_eq ⊢
        linarith) (fun x hx hne ↦ by
        have hs := hφ₁_strict x hx hne; rw [barlesLowerHalfLimit_eq_neg_barlesUpperHalfLimit] at hs
        simp only [Pi.neg_apply]; linarith) (fun ε hε ↦ (hW_cont ε hε).neg)
      (fun x hx ↦ (hW_lim x hx).neg)
  choose v_s hv_m hv_eq using fun j ↦ (mem_image _ _ _).mp (hw j)
  refine ⟨δ_s, v_s, ζ_s, hδ, hδl, hv_m, hζ, hζb, fun j ↦ ?_, hζl, ?_⟩
  · rw [TauCeti.PDE.touchesFromBelowOn_iff_neg]; convert ht j using 1
    · ext z; simp only [Pi.neg_apply, ← hv_eq j, uscEnvelope_neg]
    · ext z; simp only [Pi.neg_apply, ← hv_eq j, uscEnvelope_neg]; ring
  · rw [barlesLowerHalfLimit_eq_neg_barlesUpperHalfLimit]
    exact hvl.neg.congr fun j ↦ by simp only [← hv_eq j, uscEnvelope_neg, neg_neg]

end HalfRelaxedShared

end HalfRelaxedProperties

/-! ### Section 2: Rank-One Projection `eLastProj` and Core Test Function `perturbedCore` -/

section CoreTestCalculus

open ContinuousLinearMap (adjoint_inner_left smulRight_apply)

/-- Rank-one projection `e_{N+1} ⊗ e_{N+1}` on `ThinVec N` along `rowVecToThin 0 1`. -/
def eLastProj {N : ℕ} : ThinVec N →L[ℝ] ThinVec N :=
  TauCeti.PDE.symmRankOne (rowVecToThin (0 : SpatialVec N) 1)
theorem eLastProj_def {N : ℕ} : (eLastProj : ThinVec N →L[ℝ] ThinVec N) =
    TauCeti.PDE.symmRankOne (rowVecToThin (0 : SpatialVec N) 1) := by rw [eLastProj]
@[simp, grind =] theorem eLastProj_apply {N : ℕ} (v : ThinVec N) :
    eLastProj v = v.snd • rowVecToThin (0 : SpatialVec N) 1 := by
  rw [eLastProj_def, TauCeti.PDE.symmRankOne_apply, rowVecToThin_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_left, zero_add, RCLike.inner_apply, conj_trivial, mul_one,
    ← rowVecToThin_apply]; rfl

/-- Core lifted test function `W₀(x, y) = φ(x - y γ₀(x)) + y β₀(x) + (y² / 2) q₀`. -/
def perturbedCore {N : ℕ} (φ : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (q₀ : ℝ) (z : ThinVec N) : ℝ :=
  φ (z.fst - z.snd • γ₀ z.fst) + z.snd * β₀ z.fst + (z.snd ^ 2 / 2) * q₀
theorem perturbedCore_def {N : ℕ} (φ : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (q₀ : ℝ) : perturbedCore φ γ₀ β₀ q₀ = fun z : ThinVec N ↦
      φ (z.fst - z.snd • γ₀ z.fst) + z.snd * β₀ z.fst + (z.snd ^ 2 / 2) * q₀ := by
  ext z; rw [perturbedCore]
@[simp, grind =] theorem perturbedCore_apply {N : ℕ} (φ : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ) (q₀ : ℝ) (z : ThinVec N) :
    perturbedCore φ γ₀ β₀ q₀ z = φ (z.fst - z.snd • γ₀ z.fst) + z.snd * β₀ z.fst +
      (z.snd ^ 2 / 2) * q₀ := by rw [perturbedCore]

private def thinFstL (N : ℕ) : ThinVec N →L[ℝ] SpatialVec N := WithLp.fstL 2 ℝ (SpatialVec N) ℝ
private def thinSndL (N : ℕ) : ThinVec N →L[ℝ] ℝ := WithLp.sndL 2 ℝ (SpatialVec N) ℝ
private def thinPairCLM (N : ℕ) : SpatialVec N × ℝ →L[ℝ] ThinVec N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).symm.toContinuousLinearMap
private lemma fst_rwt {N : ℕ} (r : SpatialVec N) (s : ℝ) : (rowVecToThin r s).fst = r := by
  rw [rowVecToThin_apply]; rfl
private lemma snd_rwt {N : ℕ} (r : SpatialVec N) (s : ℝ) : (rowVecToThin r s).snd = s := by
  rw [rowVecToThin_apply]; rfl
private lemma thinPairCLM_apply {N : ℕ} (p : SpatialVec N × ℝ) :
    thinPairCLM N p = rowVecToThin p.1 p.2 := by rw [thinPairCLM, rowVecToThin_apply]; rfl
private lemma inner_rowVecToThin_left {N : ℕ} (a : SpatialVec N) (b : ℝ) (v : ThinVec N) :
    ⟪rowVecToThin a b, v⟫_ℝ = ⟪a, v.fst⟫_ℝ + b * v.snd := by
  rw [rowVecToThin_apply, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm b v.snd]; rfl
private lemma obliquePullback_at_zero {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x₀ : SpatialVec N) : (rowVecToThin x₀ 0).fst - (rowVecToThin x₀ 0).snd •
      γ₀ (rowVecToThin x₀ 0).fst = x₀ := by rw [fst_rwt, snd_rwt, zero_smul, sub_zero]

/-- `C²` regularity of `perturbedCore` at `rowVecToThin x₀ 0`. -/
theorem contDiffAt_perturbedCore {N : ℕ} {φ : SpatialVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ} (q₀ : ℝ) {x₀ : SpatialVec N}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hγ₀ : ContDiffAt ℝ 2 γ₀ x₀) (hβ₀ : ContDiffAt ℝ 2 β₀ x₀) :
    ContDiffAt ℝ 2 (perturbedCore φ γ₀ β₀ q₀) (rowVecToThin x₀ 0) := by
  rw [← obliquePullback_at_zero γ₀ x₀] at hφ; rw [← fst_rwt x₀ 0] at hγ₀ hβ₀
  have hfst : ContDiffAt ℝ 2 (fun z : ThinVec N ↦ z.fst) (rowVecToThin x₀ 0) :=
    (thinFstL N).contDiff.contDiffAt.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hsnd : ContDiffAt ℝ 2 (fun z : ThinVec N ↦ z.snd) (rowVecToThin x₀ 0) :=
    (thinSndL N).contDiff.contDiffAt.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  rw [perturbedCore_def]
  exact ((hφ.comp (rowVecToThin x₀ 0) (hfst.sub (hsnd.smul (hγ₀.comp (rowVecToThin x₀ 0)
    hfst)))).add (hsnd.mul (hβ₀.comp (rowVecToThin x₀ 0) hfst))).add
    (((hsnd.pow 2).div_const 2).mul contDiffAt_const)

/-- Exact Fréchet gradient of `perturbedCore` at any differentiable point `z`. -/
theorem hasGradientAt_perturbedCore {N : ℕ} {φ : SpatialVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ} (q₀ : ℝ) {z : ThinVec N}
    (hφz : DifferentiableAt ℝ φ (z.fst - z.snd • γ₀ z.fst))
    (hγz : DifferentiableAt ℝ γ₀ z.fst) (hβz : DifferentiableAt ℝ β₀ z.fst) :
    HasGradientAt (perturbedCore φ γ₀ β₀ q₀) (rowVecToThin
      (∇ φ (z.fst - z.snd • γ₀ z.fst) - z.snd • (fderiv ℝ γ₀ z.fst).adjoint
        (∇ φ (z.fst - z.snd • γ₀ z.fst)) + z.snd • ∇ β₀ z.fst)
      (β₀ z.fst - ⟪γ₀ z.fst, ∇ φ (z.fst - z.snd • γ₀ z.fst)⟫_ℝ + z.snd * q₀)) z := by
  let Lp : ThinVec N →L[ℝ] SpatialVec N := thinFstL N -
    ((thinSndL N).smulRight (γ₀ z.fst) + z.snd • ((fderiv ℝ γ₀ z.fst).comp (thinFstL N)))
  have hpull : HasFDerivAt (fun w : ThinVec N ↦ w.fst - w.snd • γ₀ w.fst) Lp z :=
    ((thinFstL N).hasFDerivAt.sub ((thinSndL N).hasFDerivAt.smul (hγz.hasFDerivAt.comp z
      (thinFstL N).hasFDerivAt))).congr_fderiv (by ext v; simp [Lp, thinFstL, thinSndL]; abel)
  have h3 : HasFDerivAt (fun w : ThinVec N ↦ (w.snd ^ 2 / 2) * q₀) ((z.snd * q₀) • thinSndL N) z :=
    ((((thinSndL N).hasFDerivAt (x := z)).pow 2).const_mul (q₀ / 2)).congr_fderiv
      (by ext v; simp [thinSndL]; ring) |>.congr_of_eventuallyEq
      (.of_forall fun w ↦ by dsimp only [Pi.pow_apply, thinSndL]; simp; ring)
  refine hasGradientAt_iff_hasFDerivAt.mpr (((((hasGradientAt_iff_hasFDerivAt.mp
    hφz.hasGradientAt).comp z hpull).add ((thinSndL N).hasFDerivAt.mul
    ((hasGradientAt_iff_hasFDerivAt.mp hβz.hasGradientAt).comp z
      (thinFstL N).hasFDerivAt))).add h3).congr_fderiv ?_)
  ext v; rw [toDual_apply_apply, inner_rowVecToThin_left]
  simp only [add_apply, Function.comp_apply, ContinuousLinearMap.comp_apply, smul_apply,
    toDual_apply_apply, Lp, sub_apply, smulRight_apply, thinFstL, thinSndL, WithLp.fstL_apply,
    WithLp.sndL_apply, smul_eq_mul, inner_sub_left, inner_add_left, inner_sub_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, adjoint_inner_left]
  rw [real_inner_comm (∇ φ _) (γ₀ z.fst)]; ring

/-- Exact gradient of `perturbedCore` at `rowVecToThin x₀ 0`. -/
theorem gradient_perturbedCore_at {N : ℕ} {φ : SpatialVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ} (q₀ : ℝ) {x₀ : SpatialVec N}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hγ₀ : ContDiffAt ℝ 2 γ₀ x₀) (hβ₀ : ContDiffAt ℝ 2 β₀ x₀) :
    ∇ (perturbedCore φ γ₀ β₀ q₀) (rowVecToThin x₀ 0) = limitLiftVec γ₀ β₀ x₀ (∇ φ x₀) := by
  have hdφ := hφ.differentiableAt (by norm_num)
  have hdγ := hγ₀.differentiableAt (by norm_num); have hdβ := hβ₀.differentiableAt (by norm_num)
  rw [← obliquePullback_at_zero γ₀ x₀] at hdφ; rw [← fst_rwt x₀ 0] at hdγ hdβ
  rw [(hasGradientAt_perturbedCore q₀ hdφ hdγ hdβ).gradient, obliquePullback_at_zero, fst_rwt,
    snd_rwt, zero_smul, sub_zero, zero_smul, add_zero, zero_mul, add_zero, limitLiftVec_apply]

private lemma toEuclideanLin_obliqueProjMat_apply {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x₀ : SpatialVec N) (v : ThinVec N) : Matrix.toEuclideanLin (obliqueProjMat γ₀ x₀)
      ((thinSplitEquiv N).symm v) = v.fst - v.snd • γ₀ x₀ := by
  apply WithLp.ofLp_injective 2; ext i; rw [thinSplitEquiv_symm_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_castSucc, obliqueProjMat_castSucc, obliqueProjMat_last, Fin.snoc_castSucc,
    Fin.snoc_last, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun _ _ hbi ↦ by simp [hbi.symm])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  change (if i = i then (1 : ℝ) else 0) * v.fst i + -(γ₀ x₀ i) * v.snd = v.fst i - v.snd * _
  simp; ring
private lemma inner_thinMatrixToCLM_blockVec {N : ℕ} (vec : SpatialVec N) (s : ℝ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hM : M = Matrix.of (fun i j : Fin (N + 1) ↦
      Fin.lastCases (Fin.lastCases s (fun b ↦ vec b) j) (fun a ↦ Fin.lastCases (vec a) (fun _ ↦ 0)
      j) i)) (v w : ThinVec N) : ⟪thinMatrixToCLM M v, w⟫_ℝ =
      v.snd * w.snd * s + v.snd * ⟪vec, w.fst⟫_ℝ + w.snd * ⟪vec, v.fst⟫_ℝ := by
  rw [thinMatrixToCLM_apply, ← (thinSplitEquiv N).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply, thinSplitEquiv_symm_apply, thinSplitEquiv_symm_apply,
    hM, Matrix.toEuclideanCLM_apply]
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
    Fin.lastCases_last, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, mul_add, Finset.mul_sum, WithLp.fst, WithLp.snd]
  simp_rw [← mul_assoc]
  rw [Finset.sum_congr rfl (fun (_ : Fin N) _ ↦ show v.ofLp.2 * w.ofLp.1.ofLp _ * vec.ofLp _ =
      w.ofLp.1.ofLp _ * vec.ofLp _ * v.ofLp.2 by ring), Finset.sum_congr rfl (fun (_ : Fin N) _ ↦
      show w.ofLp.2 * v.ofLp.1.ofLp _ * vec.ofLp _ = w.ofLp.2 * vec.ofLp _ * v.ofLp.1.ofLp _ by
      ring)]; ring
private lemma inner_thinMatrixToCLM_limitLiftMat {N : ℕ}
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ) (x₀ p₀ : SpatialVec N)
    (X₀ : SpatialVec N →L[ℝ] SpatialVec N) (v w : ThinVec N) :
    ⟪thinMatrixToCLM (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x₀ p₀
        (spatialOpToMatrix X₀)) v, w⟫_ℝ =
      ⟪X₀ (v.fst - v.snd • γ₀ x₀), w.fst - w.snd • γ₀ x₀⟫_ℝ +
        (v.snd * w.snd * (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x₀ +
          ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x₀, p₀⟫_ℝ) -
          v.snd * ⟪p₀, fderiv ℝ γ₀ x₀ w.fst⟫_ℝ - w.snd * ⟪p₀, fderiv ℝ γ₀ x₀ v.fst⟫_ℝ +
          v.snd * ⟪∇ β₀ x₀, w.fst⟫_ℝ + w.snd * ⟪∇ β₀ x₀, v.fst⟫_ℝ) := by
  rw [limitLiftMat_def, thinMatrixToCLM_add, thinMatrixToCLM_add]
  simp only [add_apply, inner_add_left]
  have hA : ⟪thinMatrixToCLM (limitLiftMatA γ₀ x₀ (spatialOpToMatrix X₀)) v, w⟫_ℝ =
      ⟪X₀ (v.fst - v.snd • γ₀ x₀), w.fst - w.snd • γ₀ x₀⟫_ℝ := by
    rw [thinMatrixToCLM_apply, ← (thinSplitEquiv N).symm.inner_map_map,
      LinearIsometryEquiv.symm_apply_apply, limitLiftMatA_def, Matrix.toEuclideanCLM_apply]
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (obliqueProjMat γ₀ x₀)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    rw [show Matrix.toEuclideanLin ((obliqueProjMat γ₀ x₀)ᵀ * spatialOpToMatrix X₀ *
        obliqueProjMat γ₀ x₀) ((thinSplitEquiv N).symm v) = Matrix.toEuclideanLin
        (obliqueProjMat γ₀ x₀)ᵀ (Matrix.toEuclideanLin (spatialOpToMatrix X₀)
        (Matrix.toEuclideanLin (obliqueProjMat γ₀ x₀) ((thinSplitEquiv N).symm v))) by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], hadj, LinearMap.adjoint_inner_left,
      toEuclideanLin_obliqueProjMat_apply, toEuclideanLin_obliqueProjMat_apply,
      ← Matrix.toEuclideanCLM_apply, ← spatialMatrixToCLM_def, spatialMatrixToCLM_spatialOpToMatrix]
  have hw_fd : ∀ u : SpatialVec N, ⟪spatialMatrixToCLM (spatialOpToMatrix (fderiv ℝ γ₀ x₀))ᵀ p₀,
      u⟫_ℝ = ⟪p₀, fderiv ℝ γ₀ x₀ u⟫_ℝ := fun u ↦ by
    have hadj := Matrix.adjoint_toEuclideanCLM (spatialOpToMatrix (fderiv ℝ γ₀ x₀))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    rw [spatialMatrixToCLM_def, ← hadj, adjoint_inner_left, ← spatialMatrixToCLM_def,
      spatialMatrixToCLM_spatialOpToMatrix]
  have hB : ⟪thinMatrixToCLM (limitLiftMatB gMinus gPlus γ₀ kPlus kMinus x₀ p₀) v, w⟫_ℝ =
      v.snd * w.snd * ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x₀, p₀⟫_ℝ -
        v.snd * ⟪p₀, fderiv ℝ γ₀ x₀ w.fst⟫_ℝ - w.snd * ⟪p₀, fderiv ℝ γ₀ x₀ v.fst⟫_ℝ := by
    rw [inner_thinMatrixToCLM_blockVec (-(spatialMatrixToCLM (spatialOpToMatrix (fderiv ℝ γ₀ x₀))ᵀ
      p₀)) ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x₀, p₀⟫_ℝ _
      (by rw [limitLiftMatB_def]; simp only [PiLp.neg_apply])]
    simp only [inner_neg_left, hw_fd]; ring
  rw [hA, hB, inner_thinMatrixToCLM_blockVec (∇ β₀ x₀) (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus
    lMinus x₀) _ (limitLiftMatC_def _ _ _ _ _ _ _) v w]; ring

/-- Exact Hessian of `perturbedCore` at `rowVecToThin x₀ 0`, matching `limitLiftMat`. -/
theorem hessianOperator_perturbedCore_at {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    {φ : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (q₀ : ℝ) {x₀ : SpatialVec N}
    (hq₀ : q₀ = limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x₀ +
      ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x₀, ∇ φ x₀⟫_ℝ)
    (hφ : ContDiffAt ℝ 2 φ x₀) (hγ₀ : ContDiffAt ℝ 2 γ₀ x₀) (hβ₀ : ContDiffAt ℝ 2 β₀ x₀) :
    TauCeti.hessianOperator (perturbedCore φ γ₀ β₀ q₀) (rowVecToThin x₀ 0) =
      thinMatrixToCLM (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x₀ (∇ φ x₀)
        (spatialOpToMatrix (TauCeti.hessianOperator φ x₀))) := by
  let z₀ := rowVecToThin x₀ 0; let p₀ := ∇ φ x₀; let X₀ := TauCeti.hessianOperator φ x₀
  let pull : ThinVec N → SpatialVec N := fun z ↦ z.fst - z.snd • γ₀ z.fst
  let gradExpr : ThinVec N → ThinVec N := fun z ↦ rowVecToThin (∇ φ (pull z) -
    z.snd • (fderiv ℝ γ₀ z.fst).adjoint (∇ φ (pull z)) + z.snd • ∇ β₀ z.fst)
    (β₀ z.fst - ⟪γ₀ z.fst, ∇ φ (pull z)⟫_ℝ + z.snd * q₀)
  have hpull0 : pull z₀ = x₀ := obliquePullback_at_zero γ₀ x₀; have hfst0 := fst_rwt x₀ 0
  have hpt : Tendsto pull (𝓝 z₀) (𝓝 x₀) := hpull0 ▸ ((thinFstL N).contDiff.contDiffAt.sub
    ((thinSndL N).contDiff.contDiffAt.smul ((hfst0 ▸ hγ₀).comp z₀
      (thinFstL N).contDiff.contDiffAt))).continuousAt.tendsto
  have hft : Tendsto (fun z : ThinVec N ↦ z.fst) (𝓝 z₀) (𝓝 x₀) :=
    hfst0 ▸ (thinFstL N).continuous.continuousAt.tendsto
  have hev_eq : ∇ (perturbedCore φ γ₀ β₀ q₀) =ᶠ[𝓝 z₀] gradExpr :=
    ((hpt.eventually ((hφ.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt
      (by norm_num))).and ((hft.eventually ((hγ₀.eventually (by simp)).mono fun _ hx ↦
        hx.differentiableAt (by norm_num))).and (hft.eventually ((hβ₀.eventually (by simp)).mono
        fun _ hx ↦ hx.differentiableAt (by norm_num))))).mono fun z ⟨ha, hb, hc⟩ ↦
      (hasGradientAt_perturbedCore q₀ ha hb hc).gradient
  have hγ_d := hfst0 ▸ hγ₀.differentiableAt (by norm_num)
  have hβ_d := hfst0 ▸ hβ₀.differentiableAt (by norm_num)
  have hfγ := hfst0 ▸ (hγ₀.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgradβ := hfst0 ▸ (hβ₀.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpull_fd : HasFDerivAt pull (thinFstL N - (thinSndL N).smulRight (γ₀ x₀)) z₀ :=
    ((thinFstL N).hasFDerivAt.sub ((thinSndL N).hasFDerivAt.smul (hγ_d.hasFDerivAt.comp z₀
      (thinFstL N).hasFDerivAt))).congr_fderiv (by ext v; simp [z₀, thinFstL, thinSndL])
  have hp_fd := (by rw [hpull0]; exact hφ.hasFDerivAt_gradient :
    HasFDerivAt (∇ φ) X₀ (pull z₀)).comp z₀ hpull_fd
  have hadj_d : DifferentiableAt ℝ (fun z : ThinVec N ↦ (fderiv ℝ γ₀ z.fst).adjoint
      (∇ φ (pull z))) z₀ := ((ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    : (SpatialVec N →L[ℝ] SpatialVec N) →L[ℝ] _).differentiableAt.comp z₀
    (hfγ.comp z₀ (thinFstL N).differentiableAt)).clm_apply hp_fd.differentiableAt
  have hG1_2 : HasFDerivAt (fun z : ThinVec N ↦ z.snd • (fderiv ℝ γ₀ z.fst).adjoint (∇ φ (pull z)))
      ((thinSndL N).smulRight ((fderiv ℝ γ₀ x₀).adjoint p₀)) z₀ := ((thinSndL N).hasFDerivAt.smul
    hadj_d.hasFDerivAt).congr_fderiv (by ext v; simp [z₀, pull, p₀, thinSndL])
  have hG1_3 : HasFDerivAt (fun z : ThinVec N ↦ z.snd • ∇ β₀ z.fst)
      ((thinSndL N).smulRight (∇ β₀ x₀)) z₀ := ((thinSndL N).hasFDerivAt.smul
    (hgradβ.comp z₀ (thinFstL N).differentiableAt).hasFDerivAt).congr_fderiv
    (by ext v; simp [z₀, thinSndL])
  have hG2_1 : HasFDerivAt (fun z : ThinVec N ↦ β₀ z.fst)
      ((toDual ℝ (SpatialVec N) (∇ β₀ x₀)).comp (thinFstL N)) z₀ :=
    ((hasGradientAt_iff_hasFDerivAt.mp hβ_d.hasGradientAt).comp z₀
      (thinFstL N).hasFDerivAt).congr_fderiv (by ext v; simp)
  have hγ_fd : HasFDerivAt (fun z : ThinVec N ↦ γ₀ z.fst) ((fderiv ℝ γ₀ x₀).comp (thinFstL N)) z₀ :=
    (hγ_d.hasFDerivAt.comp z₀ (thinFstL N).hasFDerivAt).congr_fderiv (by ext v; simp)
  have hG2_2 : HasFDerivAt (fun z : ThinVec N ↦ ⟪γ₀ z.fst, ∇ φ (pull z)⟫_ℝ)
      ((toDual ℝ (SpatialVec N) p₀).comp ((fderiv ℝ γ₀ x₀).comp (thinFstL N)) +
        (toDual ℝ (SpatialVec N) (γ₀ x₀)).comp
          (X₀.comp (thinFstL N - (thinSndL N).smulRight (γ₀ x₀)))) z₀ :=
    (hγ_fd.inner ℝ hp_fd).congr_fderiv (by
      ext v; simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, add_apply,
        Function.comp_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply, sub_apply,
        smulRight_apply, hpull0, p₀]
      rw [hfst0, real_inner_comm _ (∇ φ x₀), add_comm])
  have hG : HasFDerivAt gradExpr _ z₀ := ((thinPairCLM N).hasFDerivAt.comp z₀
    (((hp_fd.sub hG1_2).add hG1_3).prodMk ((hG2_1.sub hG2_2).add
      ((thinSndL N).hasFDerivAt.const_mul q₀)))).congr_of_eventuallyEq (.of_forall fun z ↦ by
    dsimp only [Function.comp_apply, gradExpr, pull]; rw [thinPairCLM_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, thinSndL, WithLp.sndL_apply,
      mul_comm q₀ z.snd])
  rw [← TauCeti.fderiv_gradient, hev_eq.fderiv_eq, hG.fderiv]; ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_thinMatrixToCLM_limitLiftMat, hq₀, ContinuousLinearMap.comp_apply, thinPairCLM_apply,
    inner_rowVecToThin_left]
  simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smulRight_apply, toDual_apply_apply, thinFstL, thinSndL,
    WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul, inner_add_left, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, adjoint_inner_left, p₀]
  rw [real_inner_comm (γ₀ x₀)]; ring

end CoreTestCalculus

end Papers.arxiv_2604_05578
