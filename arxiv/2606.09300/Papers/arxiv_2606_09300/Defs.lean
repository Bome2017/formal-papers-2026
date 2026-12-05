module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo De Leonardis, Alessandro
   Mazzoccoli, Pierluigi Vellucci, "Chirp-Induced Non-Separable Gabor Windows on
   $\mathbb{R}^d$", arXiv:2606.09300, https://arxiv.org/abs/2606.09300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.DualWindow
public import PaperLib.Analysis.Gabor.Moyal
public import PaperLib.Analysis.Metaplectic.QuadraticChirp
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Shared Definitions for Chirp-Induced Non-Separable Gabor Windows

Core definitions, lattices, phase-space shear transformations, mixed Gabor reconstruction
operators, finite-section operators, and matrix Frobenius norm helpers for
`Papers.«arxiv-2606.09300»`, built on `PaperLib.Analysis.Metaplectic.QuadraticChirp`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap Module
open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2606_09300

/-! ### Multidimensional Gabor systems, frames, duality, and reconstruction operators -/

section GaborSystems

variable {d : ℕ}

/-- Multidimensional Gabor system `{M_ω T_x g : (x, ω) ∈ Λ}` in `L²(ℝᵈ, ℂ)`. -/
def gaborSystemLp (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ↥Λ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  fun p ↦ Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g

theorem gaborSystemLp_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    gaborSystemLp g Λ = fun p ↦ Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g := by rfl

@[simp] theorem gaborSystemLp_apply (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p : ↥Λ) :
    gaborSystemLp g Λ p = Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g := by rfl

/-- Predicate that `gaborSystemLp g Λ` is a `B`-Bessel family in `L²(ℝᵈ, ℂ)`. -/
def IsGaborBesselLp (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (B : ℝ) : Prop :=
  InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g Λ) B

theorem isGaborBesselLp_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (B : ℝ) :
    IsGaborBesselLp g Λ B =
      InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g Λ) B := by rfl

@[simp] theorem isGaborBesselLp_iff {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ} :
    IsGaborBesselLp g Λ B ↔
      InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g Λ) B := by rfl

theorem IsGaborBesselLp.toBesselFamily
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g Λ) B :=
  isGaborBesselLp_iff.mp hg

theorem IsGaborBesselLp.ofBesselFamily
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g Λ) B) :
    IsGaborBesselLp g Λ B :=
  isGaborBesselLp_iff.mpr hg

theorem IsGaborBesselLp.nonneg {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) : 0 ≤ B :=
  hg.toBesselFamily.nonneg

theorem IsGaborBesselLp.summable {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Summable fun p : ↥Λ ↦ ‖⟪gaborSystemLp g Λ p, f⟫_ℂ‖ ^ 2 :=
  hg.toBesselFamily.summable f

theorem IsGaborBesselLp.tsum_le {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∑' p : ↥Λ, ‖⟪gaborSystemLp g Λ p, f⟫_ℂ‖ ^ 2) ≤ B * ‖f‖ ^ 2 :=
  hg.toBesselFamily.tsum_le f

theorem IsGaborBesselLp.mono {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B B' : ℝ}
    (hg : IsGaborBesselLp g Λ B) (hBB' : B ≤ B') : IsGaborBesselLp g Λ B' :=
  IsGaborBesselLp.ofBesselFamily (hg.toBesselFamily.mono hBB')

/-- Gabor analysis operator `C_{g, Λ} : L²(ℝᵈ, ℂ) →L[ℂ] ℓ²(Λ)`. -/
def IsGaborBesselLp.analysisCLM {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] lp (fun _ : ↥Λ ↦ ℂ) 2 :=
  hg.toBesselFamily.analysisCLM

theorem IsGaborBesselLp.analysisCLM_def
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    hg.analysisCLM = hg.toBesselFamily.analysisCLM := by rfl

@[simp] theorem IsGaborBesselLp.analysisCLM_apply
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p : ↥Λ) :
    (hg.analysisCLM f : ↥Λ → ℂ) p = ⟪gaborSystemLp g Λ p, f⟫_ℂ := by
  rw [analysisCLM_def]
  exact hg.toBesselFamily.analysisCLM_apply f p

theorem IsGaborBesselLp.norm_analysisCLM_apply_sq
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖hg.analysisCLM f‖ ^ 2 = ∑' p : ↥Λ, ‖⟪gaborSystemLp g Λ p, f⟫_ℂ‖ ^ 2 := by
  rw [analysisCLM_def]
  exact hg.toBesselFamily.norm_analysisCLM_apply_sq f

theorem IsGaborBesselLp.analysisCLM_congr_bound
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B₁ B₂ : ℝ}
    (hg₁ : IsGaborBesselLp g Λ B₁) (hg₂ : IsGaborBesselLp g Λ B₂) :
    hg₁.analysisCLM = hg₂.analysisCLM := by
  rw [analysisCLM_def, analysisCLM_def]
  exact hg₁.toBesselFamily.analysisCLM_congr_bound hg₂.toBesselFamily

theorem IsGaborBesselLp.norm_analysisCLM_le
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) : ‖hg.analysisCLM‖ ≤ √B := by
  rw [analysisCLM_def]
  exact hg.toBesselFamily.norm_analysisCLM_le

/-- Gabor synthesis operator `D_{g, Λ} : ℓ²(Λ) →L[ℂ] L²(ℝᵈ, ℂ)`. -/
def IsGaborBesselLp.synthesisCLM {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    lp (fun _ : ↥Λ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  hg.toBesselFamily.synthesisCLM

theorem IsGaborBesselLp.synthesisCLM_def
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    hg.synthesisCLM = hg.toBesselFamily.synthesisCLM := by rfl

theorem IsGaborBesselLp.synthesisCLM_eq_adjoint
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    hg.synthesisCLM = hg.analysisCLM.adjoint := by
  rw [synthesisCLM_def, analysisCLM_def, InnerProductSpace.IsBesselFamily.synthesisCLM_def]

theorem IsGaborBesselLp.synthesisCLM_congr_bound
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B₁ B₂ : ℝ}
    (hg₁ : IsGaborBesselLp g Λ B₁) (hg₂ : IsGaborBesselLp g Λ B₂) :
    hg₁.synthesisCLM = hg₂.synthesisCLM := by
  rw [synthesisCLM_def, synthesisCLM_def]
  exact hg₁.toBesselFamily.synthesisCLM_congr_bound hg₂.toBesselFamily

theorem IsGaborBesselLp.norm_synthesisCLM_le
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) : ‖hg.synthesisCLM‖ ≤ √B := by
  rw [synthesisCLM_def]
  exact hg.toBesselFamily.norm_synthesisCLM_le

theorem IsGaborBesselLp.hasSum_synthesisCLM
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) (c : lp (fun _ : ↥Λ ↦ ℂ) 2) :
    HasSum (fun p : ↥Λ ↦ c p • gaborSystemLp g Λ p) (hg.synthesisCLM c) := by
  rw [synthesisCLM_def]
  exact hg.toBesselFamily.hasSum_synthesisCLM c

/-- Gabor frame operator `S_{g, Λ} = D_{g, Λ} ∘ C_{g, Λ}`. -/
def IsGaborBesselLp.frameCLM {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  hg.toBesselFamily.frameCLM

theorem IsGaborBesselLp.frameCLM_def
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    hg.frameCLM = hg.toBesselFamily.frameCLM := by rfl

theorem IsGaborBesselLp.frameCLM_eq_comp
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    hg.frameCLM = hg.synthesisCLM.comp hg.analysisCLM := by
  rw [frameCLM_def, synthesisCLM_def, analysisCLM_def,
    InnerProductSpace.IsBesselFamily.frameCLM_def]

@[simp] theorem IsGaborBesselLp.frameCLM_apply
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    hg.frameCLM f = hg.synthesisCLM (hg.analysisCLM f) := by
  rw [frameCLM_eq_comp, comp_apply]

theorem IsGaborBesselLp.frameCLM_congr_bound
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B₁ B₂ : ℝ}
    (hg₁ : IsGaborBesselLp g Λ B₁) (hg₂ : IsGaborBesselLp g Λ B₂) :
    hg₁.frameCLM = hg₂.frameCLM := by
  rw [frameCLM_def, frameCLM_def]
  exact hg₁.toBesselFamily.frameCLM_congr_bound hg₂.toBesselFamily

/-- Predicate that `gaborSystemLp g Λ` is an `(A, B)`-Gabor frame for `L²(ℝᵈ, ℂ)`. -/
def IsGaborFrameLp (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (A B : ℝ) : Prop :=
  InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g Λ) A B

theorem isGaborFrameLp_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (A B : ℝ) :
    IsGaborFrameLp g Λ A B =
      InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g Λ) A B := by rfl

@[simp] theorem isGaborFrameLp_iff {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ} :
    IsGaborFrameLp g Λ A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g Λ) A B := by rfl

theorem IsGaborFrameLp.toHilbertFrame
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g Λ) A B :=
  isGaborFrameLp_iff.mp hf

theorem IsGaborFrameLp.ofHilbertFrame
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g Λ) A B) :
    IsGaborFrameLp g Λ A B :=
  isGaborFrameLp_iff.mpr hf

/-- Every `(A, B)`-Gabor frame is a `B`-Bessel Gabor system. -/
theorem IsGaborFrameLp.isGaborBesselLp
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) : IsGaborBesselLp g Λ B :=
  IsGaborBesselLp.ofBesselFamily hf.toHilbertFrame.isBesselFamily

/-- Invertible Gabor frame operator equivalence `S_{g, Λ} : L²(ℝᵈ, ℂ) ≃L[ℂ] L²(ℝᵈ, ℂ)`. -/
def IsGaborFrameLp.frameEquiv {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  hf.toHilbertFrame.frameEquiv

theorem IsGaborFrameLp.frameEquiv_def
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) :
    hf.frameEquiv = hf.toHilbertFrame.frameEquiv := by rfl

theorem IsGaborFrameLp.coe_frameEquiv
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) :
    (hf.frameEquiv : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = hf.isGaborBesselLp.frameCLM := by
  rw [frameEquiv_def, IsGaborBesselLp.frameCLM_def]
  exact hf.toHilbertFrame.coe_frameEquiv

@[simp] theorem IsGaborFrameLp.frameEquiv_apply
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    hf.frameEquiv f = hf.isGaborBesselLp.frameCLM f := by
  rw [frameEquiv_def, IsGaborBesselLp.frameCLM_def]
  exact hf.toHilbertFrame.frameEquiv_apply f

theorem IsGaborFrameLp.norm_frameEquiv_symm_le
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) :
    ‖(hf.frameEquiv.symm : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))‖ ≤ A⁻¹ := by
  rw [frameEquiv_def]
  exact hf.toHilbertFrame.norm_frameEquiv_symm_le

/-- Optimal Bessel bound of a Gabor system `gaborSystemLp g Λ`. -/
def optimalGaborBesselBound (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf { B : ℝ | IsGaborBesselLp g Λ B }

theorem optimalGaborBesselBound_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    optimalGaborBesselBound g Λ = sInf { B : ℝ | IsGaborBesselLp g Λ B } := by rfl

theorem optimalGaborBesselBound_nonneg (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    0 ≤ optimalGaborBesselBound g Λ := by
  rw [optimalGaborBesselBound_def]
  by_cases hne : { B : ℝ | IsGaborBesselLp g Λ B }.Nonempty
  · exact le_csInf hne fun _ hB ↦ hB.nonneg
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem isGaborBesselLp_optimalGaborBesselBound
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hex : ∃ B : ℝ, IsGaborBesselLp g Λ B) :
    IsGaborBesselLp g Λ (optimalGaborBesselBound g Λ) := by
  obtain ⟨B₀, hB₀⟩ := hex
  rw [isGaborBesselLp_def, InnerProductSpace.isBesselFamily_iff]
  refine ⟨optimalGaborBesselBound_nonneg g Λ, fun f ↦ ⟨hB₀.summable f, ?_⟩⟩
  by_cases hf : f = 0
  · simp [hf]
  · have hfn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    refine (div_le_iff₀ hfn).mp (le_csInf ⟨B₀, hB₀⟩ fun B hB ↦ (div_le_iff₀ hfn).mpr ?_)
    exact hB.tsum_le f

theorem optimalGaborBesselBound_eq_opNorm_analysisCLM_sq
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    optimalGaborBesselBound g Λ = ‖hg.analysisCLM‖ ^ 2 := by
  have hmem : IsGaborBesselLp g Λ (‖hg.analysisCLM‖ ^ 2) := by
    rw [isGaborBesselLp_def, InnerProductSpace.isBesselFamily_iff]
    refine ⟨sq_nonneg _, fun f ↦ ⟨hg.summable f, ?_⟩⟩
    rw [← hg.norm_analysisCLM_apply_sq f, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg.analysisCLM.le_opNorm f) 2
  refine le_antisymm (csInf_le ⟨0, fun _ hB ↦ hB.nonneg⟩ hmem) ?_
  refine le_csInf ⟨B, hg⟩ fun B' hB' ↦ ?_
  have hnorm : ‖hg.analysisCLM‖ ≤ √B' := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt hB'.nonneg, hg.norm_analysisCLM_apply_sq]
    exact hB'.tsum_le f
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hB'.nonneg)

theorem optimalGaborBesselBound_eq_opNorm_synthesisCLM_sq
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g Λ B) :
    optimalGaborBesselBound g Λ = ‖hg.synthesisCLM‖ ^ 2 := by
  rw [optimalGaborBesselBound_eq_opNorm_analysisCLM_sq hg, hg.synthesisCLM_eq_adjoint,
    LinearIsometryEquiv.norm_map]

/-- Predicate that `g` and `γ` generate dual Gabor frames over `Λ` in `L²(ℝᵈ, ℂ)`. -/
def IsDualGaborLp (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  InnerProductSpace.IsDualFrame ℂ (gaborSystemLp g Λ) (gaborSystemLp γ Λ)

theorem isDualGaborLp_def (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsDualGaborLp g γ Λ =
      InnerProductSpace.IsDualFrame ℂ (gaborSystemLp g Λ) (gaborSystemLp γ Λ) := by rfl

@[simp] theorem isDualGaborLp_iff {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsDualGaborLp g γ Λ ↔
      InnerProductSpace.IsDualFrame ℂ (gaborSystemLp g Λ) (gaborSystemLp γ Λ) := by rfl

/-- Symmetry of dual Gabor frame pairs. -/
theorem IsDualGaborLp.symm {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hd : IsDualGaborLp g γ Λ) : IsDualGaborLp γ g Λ :=
  InnerProductSpace.IsDualFrame.symm hd

theorem isDualGaborLp_comm {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsDualGaborLp g γ Λ ↔ IsDualGaborLp γ g Λ :=
  ⟨IsDualGaborLp.symm, IsDualGaborLp.symm⟩

/-- Mixed Gabor reconstruction operator `Θ_{g, γ, Λ} := D_{γ, Λ} ∘ C_{g, Λ}`. -/
def mixedReconstructionCLM {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  hγ.synthesisCLM.comp hg.analysisCLM

theorem mixedReconstructionCLM_def
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) :
    mixedReconstructionCLM hg hγ = hγ.synthesisCLM.comp hg.analysisCLM := by rfl

@[simp] theorem mixedReconstructionCLM_apply
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    mixedReconstructionCLM hg hγ f = hγ.synthesisCLM (hg.analysisCLM f) := by rfl

/-- `mixedReconstructionCLM` is independent of the chosen Bessel bounds `Bg, Bγ`. -/
theorem mixedReconstructionCLM_congr_bound
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg₁ Bg₂ Bγ₁ Bγ₂ : ℝ}
    (hg₁ : IsGaborBesselLp g Λ Bg₁) (hg₂ : IsGaborBesselLp g Λ Bg₂)
    (hγ₁ : IsGaborBesselLp γ Λ Bγ₁) (hγ₂ : IsGaborBesselLp γ Λ Bγ₂) :
    mixedReconstructionCLM hg₁ hγ₁ = mixedReconstructionCLM hg₂ hγ₂ := by
  rw [mixedReconstructionCLM_def, mixedReconstructionCLM_def,
    hγ₁.synthesisCLM_congr_bound hγ₂, hg₁.analysisCLM_congr_bound hg₂]

theorem isDualGaborLp_iff_mixedReconstructionCLM
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) :
    IsDualGaborLp g γ Λ ↔
      mixedReconstructionCLM hg hγ = ContinuousLinearMap.id ℂ _ := by
  rw [isDualGaborLp_iff, mixedReconstructionCLM_def,
    IsGaborBesselLp.synthesisCLM_def, IsGaborBesselLp.analysisCLM_def]
  exact InnerProductSpace.isDualFrame_iff_synthesisCLM_comp_analysisCLM
    hg.toBesselFamily hγ.toBesselFamily

/-- Approximation / reconstruction error `‖I - Θ_{g, γ, Λ}‖`. -/
def approxDualError {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) : ℝ :=
  ‖ContinuousLinearMap.id ℂ _ - mixedReconstructionCLM hg hγ‖

theorem approxDualError_def {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) :
    approxDualError hg hγ =
      ‖ContinuousLinearMap.id ℂ _ - mixedReconstructionCLM hg hγ‖ := by rfl

theorem approxDualError_congr_bound
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg₁ Bg₂ Bγ₁ Bγ₂ : ℝ}
    (hg₁ : IsGaborBesselLp g Λ Bg₁) (hg₂ : IsGaborBesselLp g Λ Bg₂)
    (hγ₁ : IsGaborBesselLp γ Λ Bγ₁) (hγ₂ : IsGaborBesselLp γ Λ Bγ₂) :
    approxDualError hg₁ hγ₁ = approxDualError hg₂ hγ₂ := by
  rw [approxDualError_def, approxDualError_def, mixedReconstructionCLM_congr_bound hg₁ hg₂ hγ₁ hγ₂]

/-- Predicate that `(G(g, Λ), G(γ, Λ))` is an approximately dual pair (`‖I - Θ_{g, γ, Λ}‖ < 1`).
-/
def IsApproxDualGaborLp (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (Bg Bγ : ℝ) (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ),
    approxDualError hg hγ < 1

theorem isApproxDualGaborLp_def (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsApproxDualGaborLp g γ Λ =
      ∃ (Bg Bγ : ℝ) (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ),
        approxDualError hg hγ < 1 := by rfl

theorem isApproxDualGaborLp_iff {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsApproxDualGaborLp g γ Λ ↔
      ∃ (Bg Bγ : ℝ) (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ),
        approxDualError hg hγ < 1 := by rfl

/-- Canonical dual window `g̃ := S_{g, Λ}⁻¹ g` for a Gabor frame `hf`. -/
def canonicalDualLp {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  hf.frameEquiv.symm g

theorem canonicalDualLp_def {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g Λ A B) :
    canonicalDualLp hf = hf.frameEquiv.symm g := by rfl

theorem canonicalDualLp_congr_bound
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A₁ B₁ A₂ B₂ : ℝ}
    (hf₁ : IsGaborFrameLp g Λ A₁ B₁) (hf₂ : IsGaborFrameLp g Λ A₂ B₂) :
    canonicalDualLp hf₁ = canonicalDualLp hf₂ := by
  apply hf₁.frameEquiv.injective
  rw [canonicalDualLp_def, hf₁.frameEquiv.apply_symm_apply, hf₁.frameEquiv_apply]
  have hS : hf₁.isGaborBesselLp.frameCLM = hf₂.isGaborBesselLp.frameCLM :=
    hf₁.isGaborBesselLp.frameCLM_congr_bound hf₂.isGaborBesselLp
  rw [hS, ← hf₂.frameEquiv_apply, canonicalDualLp_def, hf₂.frameEquiv.apply_symm_apply]

end GaborSystems

/-! ### Separable windows, diagonal matrices, and sheared lattices -/

section LatticesAndSeparability

variable {d : ℕ}

/-- A function `g : ℝᵈ → ℂ` is separable if it factors as `∏ j, g_j (x_j)`. -/
def IsSeparable (g : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ f : Fin d → ℝ → ℂ, ∀ x : EuclideanSpace ℝ (Fin d), g x = ∏ j : Fin d, f j (x j)

theorem isSeparable_def (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsSeparable g = ∃ f : Fin d → ℝ → ℂ, ∀ x : EuclideanSpace ℝ (Fin d),
      g x = ∏ j : Fin d, f j (x j) := by rfl

theorem isSeparable_iff {g : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsSeparable g ↔ ∃ f : Fin d → ℝ → ℂ, ∀ x : EuclideanSpace ℝ (Fin d),
      g x = ∏ j : Fin d, f j (x j) := by rfl

/-- Diagonal matrix `diag(a_1, ..., a_d)` associated with `a : Fin d → ℝ`. -/
def diagPositiveMatrix (a : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal a

theorem diagPositiveMatrix_def (a : Fin d → ℝ) :
    diagPositiveMatrix a = Matrix.diagonal a := by rfl

@[simp] theorem diagPositiveMatrix_mulVec (a x : Fin d → ℝ) :
    diagPositiveMatrix a *ᵥ x = fun j ↦ a j * x j := by
  ext j
  rw [diagPositiveMatrix_def, Matrix.mulVec_diagonal]

/-- Sheared lower block-triangular lattice `Λ_{A, B, C} := {(Ak, CAk + Bℓ) : k, ℓ ∈ ℤᵈ}` as a
subset of `ℝᵈ × ℝᵈ`. -/
def shearedLattice (a b : Fin d → ℝ) (C : Matrix (Fin d) (Fin d) ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  { p | ∃ k l : Fin d → ℤ,
    p = (WithLp.toLp 2 (fun j ↦ a j * (k j : ℝ)),
      WithLp.toLp 2 (C *ᵥ (fun j ↦ a j * (k j : ℝ)) + fun j ↦ b j * (l j : ℝ))) }

theorem shearedLattice_def (a b : Fin d → ℝ) (C : Matrix (Fin d) (Fin d) ℝ) :
    shearedLattice a b C = { p | ∃ k l : Fin d → ℤ,
      p = (WithLp.toLp 2 (fun j ↦ a j * (k j : ℝ)),
        WithLp.toLp 2 (C *ᵥ (fun j ↦ a j * (k j : ℝ)) + fun j ↦ b j * (l j : ℝ))) } := by rfl

theorem mem_shearedLattice_iff {a b : Fin d → ℝ} {C : Matrix (Fin d) (Fin d) ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    p ∈ shearedLattice a b C ↔ ∃ k l : Fin d → ℤ,
      p = (WithLp.toLp 2 (fun j ↦ a j * (k j : ℝ)),
        WithLp.toLp 2 (C *ᵥ (fun j ↦ a j * (k j : ℝ)) + fun j ↦ b j * (l j : ℝ))) := by rfl

/-- Separable product lattice `Λ_{A, B, 0} = Aℤᵈ × Bℤᵈ`. -/
def productLattice (a b : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  shearedLattice a b 0

theorem productLattice_def (a b : Fin d → ℝ) :
    productLattice a b = shearedLattice a b 0 := by rfl

theorem mem_productLattice_iff {a b : Fin d → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    p ∈ productLattice a b ↔
      (∃ k : Fin d → ℤ, p.1 = WithLp.toLp 2 (fun j ↦ a j * (k j : ℝ))) ∧
      (∃ l : Fin d → ℤ, p.2 = WithLp.toLp 2 (fun j ↦ b j * (l j : ℝ))) := by
  simp only [productLattice_def, mem_shearedLattice_iff, Matrix.zero_mulVec, zero_add]
  constructor
  · rintro ⟨k, l, rfl⟩
    exact ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    exact ⟨k, l, Prod.ext hk hl⟩

/-- Phase-space shear map `S_C (x, ω) = (x, ω + Cx)` on `ℝᵈ × ℝᵈ`. -/
def shearMap (C : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.1, p.2 + WithLp.toLp 2 (C *ᵥ WithLp.ofLp p.1))

theorem shearMap_def (C : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    shearMap C p = (p.1, p.2 + WithLp.toLp 2 (C *ᵥ WithLp.ofLp p.1)) := by rfl

@[simp] theorem shearMap_apply (C : Matrix (Fin d) (Fin d) ℝ)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    shearMap C (x, ω) = (x, ω + WithLp.toLp 2 (C *ᵥ WithLp.ofLp x)) := by rfl

@[simp] theorem shearMap_zero (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    shearMap (0 : Matrix (Fin d) (Fin d) ℝ) p = p := by
  ext j <;> simp [shearMap_def]

theorem shearMap_add_matrix (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    shearMap (C₁ + C₂) p = shearMap C₁ (shearMap C₂ p) := by
  rcases p with ⟨x, ω⟩
  simp only [shearMap_apply, Matrix.add_mulVec, WithLp.toLp_add]
  abel_nf

theorem shearMap_neg_comp (C : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    shearMap (-C) (shearMap C p) = p := by
  rw [← shearMap_add_matrix, neg_add_cancel, shearMap_zero]

theorem shearMap_comp_neg (C : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    shearMap C (shearMap (-C) p) = p := by
  rw [← shearMap_add_matrix, add_neg_cancel, shearMap_zero]

theorem shearMap_injective (C : Matrix (Fin d) (Fin d) ℝ) : Function.Injective (shearMap C) :=
  Function.LeftInverse.injective (shearMap_neg_comp C)

theorem shearMap_surjective (C : Matrix (Fin d) (Fin d) ℝ) : Function.Surjective (shearMap C) :=
  Function.RightInverse.surjective (shearMap_comp_neg C)

theorem shearMap_bijective (C : Matrix (Fin d) (Fin d) ℝ) : Function.Bijective (shearMap C) :=
  ⟨shearMap_injective C, shearMap_surjective C⟩

/-- Continuous linear equivalence `S_C : ℝᵈ × ℝᵈ ≃L[ℝ] ℝᵈ × ℝᵈ`. -/
def shearEquiv (C : Matrix (Fin d) (Fin d) ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun := shearMap C
  invFun := shearMap (-C)
  left_inv := shearMap_neg_comp C
  right_inv := shearMap_comp_neg C
  map_add' p q := by
    rcases p with ⟨x₁, ω₁⟩; rcases q with ⟨x₂, ω₂⟩
    simp only [shearMap_apply, Prod.mk_add_mk, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
    abel_nf
  map_smul' r p := by
    rcases p with ⟨x, ω⟩
    simp only [shearMap_apply, Prod.smul_mk, RingHom.id_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
      WithLp.toLp_smul, smul_add]
  continuous_toFun := by
    refine Continuous.prodMk continuous_fst (continuous_snd.add ?_)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (Continuous.matrix_mulVec continuous_const
        ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_fst))
  continuous_invFun := by
    refine Continuous.prodMk continuous_fst (continuous_snd.add ?_)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (Continuous.matrix_mulVec continuous_const
        ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_fst))

@[simp] theorem coe_shearEquiv (C : Matrix (Fin d) (Fin d) ℝ) :
    ⇑(shearEquiv C) = shearMap C := by rfl

@[simp] theorem coe_shearEquiv_symm (C : Matrix (Fin d) (Fin d) ℝ) :
    ⇑(shearEquiv C).symm = shearMap (-C) := by rfl

/-- The sheared lattice equals the shear image of the product lattice:
`Λ_{A, B, C} = S_C (Λ_{A, B, 0})`. -/
theorem shearedLattice_eq_image_shearMap (a b : Fin d → ℝ) (C : Matrix (Fin d) (Fin d) ℝ) :
    shearedLattice a b C = shearMap C '' productLattice a b := by
  ext ⟨x, ω⟩
  simp only [mem_shearedLattice_iff, mem_image, mem_productLattice_iff, Prod.ext_iff]
  constructor
  · rintro ⟨k, l, rfl, rfl⟩
    refine ⟨(WithLp.toLp 2 (fun j ↦ a j * (k j : ℝ)),
      WithLp.toLp 2 (fun j ↦ b j * (l j : ℝ))), ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩, rfl, ?_⟩
    simp only [shearMap_apply, WithLp.toLp_add]
    abel
  · rintro ⟨⟨x', ω'⟩, ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩, rfl, rfl⟩
    refine ⟨k, l, rfl, ?_⟩
    simp only [shearMap_apply, WithLp.toLp_add]
    abel

/-- Remark (Shear, product structure, and non-separability): if `C A = B N` for an integer
matrix `N : Matrix (Fin d) (Fin d) ℤ`, then `Λ_{A, B, C} = Aℤᵈ × Bℤᵈ` as sets even when
`C ≠ 0`. -/
theorem shearedLattice_eq_productLattice_of_mul_eq (a b : Fin d → ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (N : Matrix (Fin d) (Fin d) ℤ)
    (hCA : C * diagPositiveMatrix a = diagPositiveMatrix b * N.map Int.cast) :
    shearedLattice a b C = productLattice a b := by
  ext ⟨x, ω⟩
  simp only [mem_shearedLattice_iff, mem_productLattice_iff, Prod.ext_iff]
  have hCA_vec : ∀ k : Fin d → ℤ,
      C *ᵥ (fun j ↦ a j * (k j : ℝ)) =
        fun j ↦ b j * (((N *ᵥ k) j : ℤ) : ℝ) := fun k ↦ by
    have h1 : (fun j ↦ a j * (k j : ℝ)) = diagPositiveMatrix a *ᵥ (fun j ↦ (k j : ℝ)) := by
      simp [diagPositiveMatrix_mulVec]
    rw [h1, Matrix.mulVec_mulVec, hCA, ← Matrix.mulVec_mulVec, diagPositiveMatrix_mulVec]
    ext j
    simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  constructor
  · rintro ⟨k, l, rfl, rfl⟩
    refine ⟨⟨k, rfl⟩, ⟨N *ᵥ k + l, ?_⟩⟩
    rw [hCA_vec k]
    ext j
    simp only [Pi.add_apply, Int.cast_add, mul_add]
  · rintro ⟨⟨k, rfl⟩, ⟨m, rfl⟩⟩
    refine ⟨k, m - N *ᵥ k, rfl, ?_⟩
    rw [hCA_vec k]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub, mul_sub]
    ring

private def shearedLatticeCoordEquiv {a b : Fin d → ℝ} (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) where
  toFun p := Sum.elim (fun j ↦ (a j)⁻¹ * p.1 j)
    (fun j ↦ (b j)⁻¹ * (p.2 j - (C *ᵥ WithLp.ofLp p.1) j))
  invFun u :=
    (WithLp.toLp 2 (fun j ↦ a j * u (Sum.inl j)),
      WithLp.toLp 2 (C *ᵥ (fun j ↦ a j * u (Sum.inl j)) + fun j ↦ b j * u (Sum.inr j)))
  left_inv p := by
    rcases p with ⟨x, ω⟩
    ext j
    · simp [mul_inv_cancel_left₀ (ha j)]
    · have hx : (fun m ↦ a m * ((a m)⁻¹ * x m)) = WithLp.ofLp x := by
        ext m
        simp [mul_inv_cancel_left₀ (ha m)]
      simp [hx, mul_inv_cancel_left₀ (hb j)]
  right_inv u := by
    ext i
    cases i with
    | inl j => simp [inv_mul_cancel_left₀ (ha j)]
    | inr j => simp [inv_mul_cancel_left₀ (hb j)]
  map_add' p q := by
    ext i
    cases i with
    | inl j => simp [mul_add]
    | inr j =>
      simp only [Prod.snd_add, PiLp.add_apply, Prod.fst_add, WithLp.ofLp_add, Matrix.mulVec_add,
        Pi.add_apply, Sum.elim_inr]
      ring
  map_smul' r p := by
    ext i
    cases i with
    | inl j =>
      simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, Sum.elim_inl, RingHom.id_apply,
        Pi.smul_apply]
      ring
    | inr j =>
      simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, Prod.smul_fst, WithLp.ofLp_smul,
        Matrix.mulVec_smul, Pi.smul_apply, Sum.elim_inr, RingHom.id_apply]
      ring

private def shearedLatticeContEquiv {a b : Fin d → ℝ} (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (Fin d ⊕ Fin d → ℝ) :=
  { shearedLatticeCoordEquiv ha hb C with
    continuous_toFun :=
      LinearMap.continuous_of_finiteDimensional (shearedLatticeCoordEquiv ha hb C).toLinearMap
    continuous_invFun :=
      LinearMap.continuous_of_finiteDimensional
        (shearedLatticeCoordEquiv ha hb C).symm.toLinearMap }

private def stdZLattice (d : ℕ) : Submodule ℤ (Fin d ⊕ Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d ⊕ Fin d)))

private instance instDiscreteTopologyStdZLattice (d : ℕ) : DiscreteTopology (stdZLattice d) := by
  dsimp only [stdZLattice]
  exact ZSpan.discreteTopology_pi_basisFun

private instance instIsZLatticeStdZLattice (d : ℕ) : IsZLattice ℝ (stdZLattice d) := by
  dsimp only [stdZLattice]
  infer_instance

/-- Submodule `Λ_{A, B, C} ⊂ ℝᵈ × ℝᵈ` over `ℤ`, equal to `shearedLattice a b C`. -/
def shearedLatticeSubmodule {a b : Fin d → ℝ} (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  ZLattice.comap ℝ (stdZLattice d) (shearedLatticeContEquiv ha hb C).toLinearMap

theorem coe_shearedLatticeSubmodule {a b : Fin d → ℝ} (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    (shearedLatticeSubmodule ha hb C :
      Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      shearedLattice a b C := by
  ext p
  rw [shearedLatticeSubmodule, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
    stdZLattice, (Pi.basisFun ℝ (Fin d ⊕ Fin d)).mem_span_iff_repr_mem ℤ,
    mem_shearedLattice_iff]
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, Pi.basisFun_repr]
  constructor
  · intro hz
    have hk : ∀ j : Fin d, ∃ k : ℤ,
        (shearedLatticeContEquiv ha hb C p (Sum.inl j) : ℝ) = k := fun j ↦ by
      obtain ⟨z, hz'⟩ := hz (Sum.inl j)
      exact ⟨z, hz'.symm⟩
    have hl : ∀ j : Fin d, ∃ l : ℤ,
        (shearedLatticeContEquiv ha hb C p (Sum.inr j) : ℝ) = l := fun j ↦ by
      obtain ⟨z, hz'⟩ := hz (Sum.inr j)
      exact ⟨z, hz'.symm⟩
    choose k hk using hk
    choose l hl using hl
    refine ⟨k, l, ?_⟩
    have hp := (shearedLatticeContEquiv ha hb C).symm_apply_apply p
    rw [← hp]
    have hu : shearedLatticeContEquiv ha hb C p =
        Sum.elim (fun j ↦ (k j : ℝ)) (fun j ↦ (l j : ℝ)) := by
      ext i
      cases i with
      | inl j => exact hk j
      | inr j => exact hl j
    rw [hu]
    rfl
  · rintro ⟨k, l, rfl⟩ i
    change (shearedLatticeContEquiv ha hb C)
        ((shearedLatticeContEquiv ha hb C).symm
          (Sum.elim (fun j ↦ (k j : ℝ)) (fun j ↦ (l j : ℝ)))) i ∈ _
    rw [(shearedLatticeContEquiv ha hb C).apply_symm_apply]
    cases i with
    | inl j => exact ⟨k j, rfl⟩
    | inr j => exact ⟨l j, rfl⟩

instance instDiscreteTopologyShearedLatticeSubmodule {a b : Fin d → ℝ}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (C : Matrix (Fin d) (Fin d) ℝ) :
    DiscreteTopology (shearedLatticeSubmodule ha hb C) :=
  ZLattice.comap_discreteTopology ℝ (stdZLattice d)
    (shearedLatticeContEquiv ha hb C).continuous
    (shearedLatticeContEquiv ha hb C).injective

instance instIsZLatticeShearedLatticeSubmodule {a b : Fin d → ℝ}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (C : Matrix (Fin d) (Fin d) ℝ) :
    IsZLattice ℝ (shearedLatticeSubmodule ha hb C) := by
  dsimp only [shearedLatticeSubmodule]
  infer_instance

end LatticesAndSeparability

/-! ### Phase-space shear measure preservation and unitary chirp operators -/

section ChirpAndShear

variable {d : ℕ}

/-- The phase-space shear `S_C` preserves Lebesgue measure on `ℝᵈ × ℝᵈ`. -/
theorem shearMap_measurePreserving (C : Matrix (Fin d) (Fin d) ℝ) :
    MeasurePreserving (shearMap C)
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) volume := by
  have hmeas : Measurable (shearMap C) := (shearEquiv C).continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hind : ((shearMap C ⁻¹' s).indicator
      (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ENNReal)) =
      fun p ↦ s.indicator
        (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ENNReal)
        (shearMap C p) := by
    ext p
    by_cases hp : shearMap C p ∈ s <;> simp [hp]
  rw [← lintegral_indicator_one (hmeas hs), ← lintegral_indicator_one hs, hind]
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      s.indicator (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ENNReal)
        (shearMap C p)) :=
    (measurable_one.indicator hs).comp hmeas
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω : EuclideanSpace ℝ (Fin d),
          s.indicator (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ENNReal)
            (shearMap C (x, ω)) ∂volume =
        ∫⁻ ω : EuclideanSpace ℝ (Fin d),
          s.indicator (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ENNReal)
            (x, ω) ∂volume := fun x ↦ by
    simpa only [shearMap_apply] using
      lintegral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (fun ω ↦ s.indicator
          (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ENNReal) (x, ω))
        (WithLp.toLp 2 (C *ᵥ WithLp.ofLp x))
  simp_rw [hinner]
  exact (lintegral_prod _ (measurable_one.indicator hs).aemeasurable).symm

/-- Multiplication by `Metaplectic.quadraticChirpFun C` preserves `L²(ℝᵈ, ℂ)` membership. -/
theorem memLp_quadraticChirpFun_mul {C : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 (volume : Measure _)) :
    MemLp (fun x ↦ Metaplectic.quadraticChirpFun C x * f x) 2 (volume : Measure _) :=
  hf.norm.mono'
    ((Metaplectic.continuous_quadraticChirpFun C).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul, Metaplectic.norm_quadraticChirpFun, one_mul])

/-- Compatibility of `Metaplectic.chirpLp C` with `MemLp.toLp` on pointwise functions. -/
theorem chirpLp_toLp_eq (C : Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 (volume : Measure _)) :
    Metaplectic.chirpLp C (hf.toLp f) =
      (memLp_quadraticChirpFun_mul hf).toLp
        (fun x ↦ Metaplectic.quadraticChirpFun C x * f x) := by
  refine Lp.ext ?_
  filter_upwards [Metaplectic.coeFn_chirpLp C (hf.toLp f), hf.coeFn_toLp,
    (memLp_quadraticChirpFun_mul hf).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]

end ChirpAndShear

/-! ### Finite-section Gabor operators and matrix Frobenius norm -/

section FiniteAndFrobenius

variable {d : ℕ}

/-- Finite-section analysis coefficients on `Λ_N : Finset (ℝᵈ × ℝᵈ)`. -/
def finiteAnalysis (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ↥Λ_N → ℂ :=
  fun p ↦ ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g, f⟫_ℂ

theorem finiteAnalysis_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    finiteAnalysis g Λ_N f =
      fun p ↦ ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g, f⟫_ℂ := by rfl

@[simp] theorem finiteAnalysis_apply (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p : ↥Λ_N) :
    finiteAnalysis g Λ_N f p =
      ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g, f⟫_ℂ := by rfl

/-- Finite-section synthesis map `D_{γ, Λ_N} c = ∑_{λ ∈ Λ_N} c_λ π(λ) γ`. -/
def finiteSynthesis (γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (c : ↥Λ_N → ℂ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ∑ p : ↥Λ_N, c p • Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 γ

theorem finiteSynthesis_def (γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (c : ↥Λ_N → ℂ) :
    finiteSynthesis γ Λ_N c =
      ∑ p : ↥Λ_N, c p • Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 γ := by rfl

@[simp] theorem finiteSynthesis_apply (γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (c : ↥Λ_N → ℂ) :
    finiteSynthesis γ Λ_N c =
      ∑ p : ↥Λ_N, c p • Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 γ := by rfl

/-- Finite-section mixed reconstruction operator
`Θ_{g, γ, Λ_N} f := ∑_{λ ∈ Λ_N} ⟨f, π(λ) g⟩ π(λ) γ` as a continuous linear map. -/
def finiteMixedOp (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ∑ p : ↥Λ_N, (innerSL ℂ
    (Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g)).smulRight
    (Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 γ)

theorem finiteMixedOp_def (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    finiteMixedOp g γ Λ_N =
      ∑ p : ↥Λ_N, (innerSL ℂ
        (Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g)).smulRight
        (Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 γ) := by rfl

@[simp] theorem finiteMixedOp_apply (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    finiteMixedOp g γ Λ_N f =
      finiteSynthesis γ Λ_N (finiteAnalysis g Λ_N f) := by
  simp [finiteMixedOp_def, finiteAnalysis_def]

section FrobeniusScoped

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm `‖M‖_F = √(∑ i, ∑ j, (M i j)^2)` of a real matrix `M`. -/
def matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ‖M‖

theorem matrixFrobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixFrobeniusNorm M = ‖M‖ := by rfl

theorem matrixFrobeniusNorm_eq_sqrt {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixFrobeniusNorm M = Real.sqrt (∑ i : m, ∑ j : n, (M i j) ^ 2) := by
  rw [matrixFrobeniusNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

@[simp] theorem matrixFrobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : 0 ≤ matrixFrobeniusNorm M :=
  norm_nonneg M

@[simp] theorem matrixFrobeniusNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} : matrixFrobeniusNorm M = 0 ↔ M = 0 :=
  norm_eq_zero

theorem matrixFrobeniusNorm_pos_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} : 0 < matrixFrobeniusNorm M ↔ M ≠ 0 :=
  norm_pos_iff

@[simp] theorem matrixFrobeniusNorm_smul {m n : Type*} [Fintype m] [Fintype n]
    (t : ℝ) (M : Matrix m n ℝ) :
    matrixFrobeniusNorm (t • M) = |t| * matrixFrobeniusNorm M := by
  rw [matrixFrobeniusNorm_def, matrixFrobeniusNorm_def, norm_smul, Real.norm_eq_abs]

@[simp] theorem matrixFrobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    matrixFrobeniusNorm Mᵀ = matrixFrobeniusNorm M :=
  Matrix.frobenius_norm_transpose M

end FrobeniusScoped

end FiniteAndFrobenius

end Papers.arxiv_2606_09300
