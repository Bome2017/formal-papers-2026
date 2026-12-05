module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03455.StructureFunctionPDE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Fluctuating-Coordinate Chain Rules and Dimensional Second-Order Balance

Derives the fluctuating-coordinate change-of-variables chain rules (`partialZ_flucShift`,
`radialDiv_flucShift`) and proves the dimensional second-order particle structure function balance
from the steady master PDE under standard Lean axioms.

## Source correspondence
- `appendix1.tex` (lines 75–142): fluctuating-coordinate chain
  rules and derivation of the dimensional second-order structure function balance for both
  longitudinal and vertical components.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open MeasureTheory Filter
open scoped Topology

/-! ### Fluctuating-Coordinate Change-of-Variables Chain Rules -/

/-- Shifted phase-space density in fluctuating coordinates `(w - μw, ω_∥ - μp, ω_z - μv)`. -/
def flucShift (Pfluc : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (μw μp μv : ℝ → ℝ → ℝ)
    (r z : ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  Pfluc r z (ξ.1 - μw r z, ξ.2.1 - μp r z, ξ.2.2 - μv r z)

theorem flucShift_def : flucShift = fun Pfluc μw μp μv r z ξ ↦
    Pfluc r z (ξ.1 - μw r z, ξ.2.1 - μp r z, ξ.2.2 - μv r z) := by
  rfl

@[simp]
theorem flucShift_apply (Pfluc : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (μw μp μv : ℝ → ℝ → ℝ)
    (r z : ℝ) (ξ : ℝ × ℝ × ℝ) : flucShift Pfluc μw μp μv r z ξ =
      Pfluc r z (ξ.1 - μw r z, ξ.2.1 - μp r z, ξ.2.2 - μv r z) := by
  rfl

/-- Translation by conditional means preserves `partialW`. -/
theorem partialW_flucShift (Pfluc : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (μw μp μv : ℝ → ℝ → ℝ)
    (r₀ z₀ : ℝ) (ξ : ℝ × ℝ × ℝ) : partialW (flucShift Pfluc μw μp μv r₀ z₀) ξ =
      partialW (Pfluc r₀ z₀) (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) := by
  simp only [partialW_apply, flucShift_apply]
  exact deriv_comp_sub_const
    (fun t ↦ Pfluc r₀ z₀ (t, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)) (μw r₀ z₀) ξ.1

/-- Translation by conditional means preserves `partialVel` for both components. -/
theorem partialVel_flucShift (c : SFComp) (Pfluc : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (μw μp μv : ℝ → ℝ → ℝ) (r₀ z₀ : ℝ) (ξ : ℝ × ℝ × ℝ) :
    partialVel c (flucShift Pfluc μw μp μv r₀ z₀) ξ =
      partialVel c (Pfluc r₀ z₀) (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) := by
  cases c <;> simp only [partialVel_par, partialVel_vert, flucShift_apply]
  · exact deriv_comp_sub_const
      (fun t ↦ Pfluc r₀ z₀ (ξ.1 - μw r₀ z₀, t, ξ.2.2 - μv r₀ z₀)) (μp r₀ z₀) ξ.2.1
  · exact deriv_comp_sub_const
      (fun t ↦ Pfluc r₀ z₀ (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, t)) (μv r₀ z₀) ξ.2.2

private theorem hasDerivAt_shift_comp {G : ℝ → ℝ × ℝ × ℝ → ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    {s₀ : ℝ} {ξ : ℝ × ℝ × ℝ} (hG : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ G p.1 p.2)
      (s₀, (ξ.1 - f₁ s₀, ξ.2.1 - f₂ s₀, ξ.2.2 - f₃ s₀))) (hf₁ : DifferentiableAt ℝ f₁ s₀)
    (hf₂ : DifferentiableAt ℝ f₂ s₀) (hf₃ : DifferentiableAt ℝ f₃ s₀) :
    HasDerivAt (fun s ↦ G s (ξ.1 - f₁ s, ξ.2.1 - f₂ s, ξ.2.2 - f₃ s))
      (deriv (fun s ↦ G s (ξ.1 - f₁ s₀, ξ.2.1 - f₂ s₀, ξ.2.2 - f₃ s₀)) s₀ -
        deriv f₁ s₀ * partialW (G s₀) (ξ.1 - f₁ s₀, ξ.2.1 - f₂ s₀, ξ.2.2 - f₃ s₀) -
        deriv f₂ s₀ * partialVel .par (G s₀) (ξ.1 - f₁ s₀, ξ.2.1 - f₂ s₀, ξ.2.2 - f₃ s₀) -
        deriv f₃ s₀ * partialVel .vert (G s₀)
          (ξ.1 - f₁ s₀, ξ.2.1 - f₂ s₀, ξ.2.2 - f₃ s₀)) s₀ := by
  let η₀ : ℝ × ℝ × ℝ := (ξ.1 - f₁ s₀, ξ.2.1 - f₂ s₀, ξ.2.2 - f₃ s₀)
  let L := fderiv ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ G p.1 p.2) (s₀, η₀); have hL := hG.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ G s η₀) (L (1, 0, 0, 0)) s₀ := by
    convert hL.comp_hasDerivAt s₀ ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ η₀))
      using 1; rfl
  have hw : HasDerivAt (fun t ↦ G s₀ (t, η₀.2.1, η₀.2.2)) (L (0, 1, 0, 0)) η₀.1 := by
    convert hL.comp_hasDerivAt η₀.1 ((hasDerivAt_const η₀.1 s₀).prodMk
      ((hasDerivAt_id η₀.1).prodMk (hasDerivAt_const η₀.1 (η₀.2.1, η₀.2.2)))) using 1; rfl
  have hp : HasDerivAt (fun t ↦ G s₀ (η₀.1, t, η₀.2.2)) (L (0, 0, 1, 0)) η₀.2.1 := by
    convert hL.comp_hasDerivAt η₀.2.1 ((hasDerivAt_const η₀.2.1 s₀).prodMk
      ((hasDerivAt_const η₀.2.1 η₀.1).prodMk
        ((hasDerivAt_id η₀.2.1).prodMk (hasDerivAt_const η₀.2.1 η₀.2.2)))) using 1; rfl
  have hv : HasDerivAt (fun t ↦ G s₀ (η₀.1, η₀.2.1, t)) (L (0, 0, 0, 1)) η₀.2.2 := by
    convert hL.comp_hasDerivAt η₀.2.2 ((hasDerivAt_const η₀.2.2 s₀).prodMk
      ((hasDerivAt_const η₀.2.2 η₀.1).prodMk
        ((hasDerivAt_const η₀.2.2 η₀.2.1).prodMk (hasDerivAt_id η₀.2.2)))) using 1; rfl
  have hcomp : HasDerivAt (fun s ↦ G s (ξ.1 - f₁ s, ξ.2.1 - f₂ s, ξ.2.2 - f₃ s))
      (L (1, -deriv f₁ s₀, -deriv f₂ s₀, -deriv f₃ s₀)) s₀ := by
    convert hL.comp_hasDerivAt s₀ ((hasDerivAt_id s₀).prodMk
      ((hf₁.hasDerivAt.const_sub ξ.1).prodMk ((hf₂.hasDerivAt.const_sub ξ.2.1).prodMk
        (hf₃.hasDerivAt.const_sub ξ.2.2)))) using 1; rfl
  have hvec : ((1, -deriv f₁ s₀, -deriv f₂ s₀, -deriv f₃ s₀) : ℝ × ℝ × ℝ × ℝ) = (1, 0, 0, 0) +
      (-deriv f₁ s₀) • (0, 1, 0, 0) + (-deriv f₂ s₀) • (0, 0, 1, 0) +
      (-deriv f₃ s₀) • (0, 0, 0, 1) := by ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [hvec, map_add, map_add, map_add, map_smul, map_smul, map_smul, ← h1.deriv, partialW_apply,
    ← hw.deriv, partialVel_par, ← hp.deriv, partialVel_vert, ← hv.deriv]
  simp only [smul_eq_mul]; ring

/-- Vertical chain rule under the fluctuating-velocity coordinate change. -/
theorem partialZ_flucShift (Pfluc : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (μw μp μv : ℝ → ℝ → ℝ)
    {r₀ z₀ : ℝ} {ξ : ℝ × ℝ × ℝ}
    (hP : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ Pfluc r₀ p.1 p.2)
      (z₀, (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)))
    (hμw : DifferentiableAt ℝ (fun z ↦ μw r₀ z) z₀)
    (hμp : DifferentiableAt ℝ (fun z ↦ μp r₀ z) z₀)
    (hμv : DifferentiableAt ℝ (fun z ↦ μv r₀ z) z₀) :
    partialZ (fun r z ↦ flucShift Pfluc μw μp μv r z ξ) r₀ z₀ = partialZ (fun r z ↦ Pfluc r z
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)) r₀ z₀ -
      partialZ μw r₀ z₀ * partialW (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) -
      partialZ μp r₀ z₀ * partialVel .par (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) -
      partialZ μv r₀ z₀ * partialVel .vert (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) := by
  simpa only [partialZ_apply, flucShift_apply] using
    (hasDerivAt_shift_comp (G := fun z η ↦ Pfluc r₀ z η) hP hμw hμp hμv).deriv

/-- Cylindrical radial-divergence chain rule under the fluctuating-velocity coordinates. -/
theorem radialDiv_flucShift (Pfluc : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (μw μp μv : ℝ → ℝ → ℝ)
    {r₀ z₀ : ℝ} {ξ : ℝ × ℝ × ℝ} (hr₀ : r₀ ≠ 0)
    (hP : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ Pfluc p.1 z₀ p.2)
      (r₀, (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)))
    (hμw : DifferentiableAt ℝ (fun r ↦ μw r z₀) r₀)
    (hμp : DifferentiableAt ℝ (fun r ↦ μp r z₀) r₀)
    (hμv : DifferentiableAt ℝ (fun r ↦ μv r z₀) r₀) :
    radialDiv (fun r z ↦ flucShift Pfluc μw μp μv r z ξ) r₀ z₀ = radialDiv (fun r z ↦ Pfluc r z
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)) r₀ z₀ -
      partialR μw r₀ z₀ * partialW (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) -
      partialR μp r₀ z₀ * partialVel .par (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) -
      partialR μv r₀ z₀ * partialVel .vert (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) := by
  let η₀ : ℝ × ℝ × ℝ := (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)
  have hd_c0 : HasDerivAt (fun r ↦ Pfluc r z₀ η₀)
      (fderiv ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ Pfluc p.1 z₀ p.2) (r₀, η₀) (1, 0, 0, 0)) r₀ := by
    convert hP.hasFDerivAt.comp_hasDerivAt r₀
      ((hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ η₀)) using 1; rfl
  have hm_s := (hasDerivAt_id r₀).mul
    (hasDerivAt_shift_comp (G := fun r η ↦ Pfluc r z₀ η) hP hμw hμp hμv)
  have hm_c := (hasDerivAt_id r₀).mul (hd_c0.congr_deriv hd_c0.deriv.symm)
  rw [radialDiv_apply, radialDiv_apply, show (fun s ↦ s * flucShift Pfluc μw μp μv s z₀ ξ) =
      id * fun s ↦ Pfluc s z₀ (ξ.1 - μw s z₀, ξ.2.1 - μp s z₀, ξ.2.2 - μv s z₀) from rfl,
    show (fun s ↦ s * Pfluc s z₀ η₀) = id * fun r ↦ Pfluc r z₀ η₀ from rfl,
    hm_s.deriv, hm_c.deriv]
  dsimp only [η₀]; simp only [partialR_apply, one_mul, id_eq]; field_simp [hr₀]; ring

/-- Reduced vertical chain rule when `∂_z μw(r₀, z₀) = 0`. -/
theorem partialZ_flucShift_of_const_meanW (Pfluc : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (μw μp μv : ℝ → ℝ → ℝ) {r₀ z₀ : ℝ} {ξ : ℝ × ℝ × ℝ}
    (hP : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ Pfluc r₀ p.1 p.2)
      (z₀, (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)))
    (hμw : DifferentiableAt ℝ (fun z ↦ μw r₀ z) z₀) (hμw0 : partialZ μw r₀ z₀ = 0)
    (hμp : DifferentiableAt ℝ (fun z ↦ μp r₀ z) z₀)
    (hμv : DifferentiableAt ℝ (fun z ↦ μv r₀ z) z₀) :
    partialZ (fun r z ↦ flucShift Pfluc μw μp μv r z ξ) r₀ z₀ = partialZ (fun r z ↦ Pfluc r z
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)) r₀ z₀ -
      partialZ μp r₀ z₀ * partialVel .par (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) -
      partialZ μv r₀ z₀ * partialVel .vert (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) := by
  rw [partialZ_flucShift Pfluc μw μp μv hP hμw hμp hμv, hμw0, zero_mul, sub_zero]

/-- Reduced radial-divergence chain rule when `∂_r μw(r₀, z₀) = 0`. -/
theorem radialDiv_flucShift_of_const_meanW (Pfluc : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (μw μp μv : ℝ → ℝ → ℝ) {r₀ z₀ : ℝ} {ξ : ℝ × ℝ × ℝ} (hr₀ : r₀ ≠ 0)
    (hP : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ Pfluc p.1 z₀ p.2)
      (r₀, (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)))
    (hμw : DifferentiableAt ℝ (fun r ↦ μw r z₀) r₀) (hμw0 : partialR μw r₀ z₀ = 0)
    (hμp : DifferentiableAt ℝ (fun r ↦ μp r z₀) r₀)
    (hμv : DifferentiableAt ℝ (fun r ↦ μv r z₀) r₀) :
    radialDiv (fun r z ↦ flucShift Pfluc μw μp μv r z ξ) r₀ z₀ = radialDiv (fun r z ↦ Pfluc r z
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀)) r₀ z₀ -
      partialR μp r₀ z₀ * partialVel .par (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) -
      partialR μv r₀ z₀ * partialVel .vert (Pfluc r₀ z₀)
        (ξ.1 - μw r₀ z₀, ξ.2.1 - μp r₀ z₀, ξ.2.2 - μv r₀ z₀) := by
  rw [radialDiv_flucShift Pfluc μw μp μv hr₀ hP hμw hμp hμv, hμw0, zero_mul, sub_zero]

/-! ### Moment Regularity and Dimensional Second-Order Balance -/

private abbrev PolyMk (Q : (ℝ × ℝ × ℝ → ℝ) → Prop) : Prop :=
  ∀ m, AEStronglyMeasurable m volume → ∀ C ≥ 0, ∀ k ≤ 3,
    (∀ ξ : ℝ × ℝ × ℝ, |m ξ| ≤ C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k) → Q m

private theorem velW_c : Continuous velW := by rw [velW_def]; exact continuous_fst

private theorem velP_c : Continuous velPar := by
  rw [velPar_def]; exact continuous_fst.comp continuous_snd

private theorem ifAdd {f g : ℝ × ℝ × ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun ξ ↦ f ξ + g ξ) := hf.add hg

private theorem ifSub {f g : ℝ × ℝ × ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun ξ ↦ f ξ - g ξ) := hf.sub hg

private theorem ifMul (c : ℝ) {f : ℝ × ℝ × ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun ξ ↦ c * f ξ) := hf.const_mul c

private theorem hdZ (f : ℝ → ℝ → ℝ) (r₀ z₀ : ℝ) {d : ℝ}
    (h : HasDerivAt (fun z ↦ f r₀ z) d z₀) :
    HasDerivAt (fun z ↦ f r₀ z) (partialZ f r₀ z₀) z₀ :=
  h.congr_deriv (by rw [partialZ_apply, h.deriv])

private theorem hdR (f : ℝ → ℝ → ℝ) (r₀ z₀ : ℝ) {d : ℝ}
    (h : HasDerivAt (fun r ↦ f r z₀) d r₀) :
    HasDerivAt (fun r ↦ f r z₀) (partialR f r₀ z₀) r₀ :=
  h.congr_deriv (by rw [partialR_apply, h.deriv])

private theorem moment_ball_of_reg {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r₀ z₀ : ℝ}
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀) :
    ∃ δ > 0, ∀ r ∈ Metric.ball r₀ δ, ∀ z ∈ Metric.ball z₀ δ,
      PolyMk (fun m ↦ Integrable (fun ξ : ℝ × ℝ × ℝ ↦ m ξ * P r z ξ)) := by
  rw [isMasterPDERegularAt_iff] at hreg; rcases hreg with ⟨δ, hδ, B, hB, hsp, -⟩
  refine ⟨δ, hδ, fun r hr z hz m hm C hC k hk hle ↦ ?_⟩; have hrz := hsp r hr z hz
  have hBnn : ∀ ξ, 0 ≤ B ξ := fun ξ ↦ (norm_nonneg _).trans (hrz.2.2.2.2.2.2.2.2.2 ξ).1
  refine (hB.const_mul C).mono (hm.mul hrz.1) (Eventually.of_forall fun ξ ↦ ?_)
  have hS : 1 ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
    linarith [abs_nonneg ξ.1, abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]
  rw [Real.norm_eq_abs, abs_mul,
    Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg (by positivity) (hBnn ξ)))]
  exact (mul_le_mul (hle ξ) (hrz.2.2.2.2.2.2.2.2.2 ξ).1 (abs_nonneg _) (by positivity)).trans
    (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS hk) hC, hBnn ξ])

private theorem one_le_w (ξ : ℝ × ℝ × ℝ) : |(1 : ℝ)| ≤ 1 * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) := by
  rw [abs_one, one_mul]; linarith [abs_nonneg ξ.1, abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]

private theorem abs_velComp_sub_le (c : SFComp) (μ : ℝ) (ξ : ℝ × ℝ × ℝ) :
    |velComp c ξ - μ| ≤ (1 + |μ|) * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) := by
  have hS : 1 ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
    linarith [abs_nonneg ξ.1, abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]
  have h1 : |velComp c ξ - μ| ≤ |velComp c ξ| + |μ| := by simpa using abs_sub_le (velComp c ξ) 0 μ
  linarith [abs_velComp_le c ξ, le_mul_of_one_le_right (abs_nonneg μ) hS]

private theorem abs_sq_le_w {f : ℝ × ℝ × ℝ → ℝ} {C : ℝ}
    (hf : ∀ ξ, |f ξ| ≤ C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|)) (ξ : ℝ × ℝ × ℝ) :
    |f ξ ^ 2| ≤ C ^ 2 * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 := by
  rw [abs_pow, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf ξ) 2

private theorem abs_mul_le_w {a b : ℝ × ℝ × ℝ → ℝ} {Ca Cb : ℝ} {ka kb : ℕ} (hCa : 0 ≤ Ca)
    (ha : ∀ ξ, |a ξ| ≤ Ca * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ ka)
    (hb : ∀ ξ, |b ξ| ≤ Cb * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ kb) (ξ : ℝ × ℝ × ℝ) :
    |a ξ * b ξ| ≤ (Ca * Cb) * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ (ka + kb) := by
  rw [abs_mul, pow_add]
  exact (mul_le_mul (ha ξ) (hb ξ) (abs_nonneg _) (mul_nonneg hCa (by positivity))).trans_eq
    (by ring)

private theorem poly_triple {Q : (ℝ × ℝ × ℝ → ℝ) → Prop} (c : SFComp) (mk : PolyMk Q)
    {v : ℝ × ℝ × ℝ → ℝ} (hv_c : Continuous v) (Cv : ℝ) (hCv : 0 ≤ Cv)
    (hv_le : ∀ ξ, |v ξ| ≤ Cv * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|)) :
    Q v ∧ Q (fun ξ ↦ velComp c ξ * v ξ) ∧ Q (fun ξ ↦ velComp c ξ ^ 2 * v ξ) :=
  ⟨mk v hv_c.aestronglyMeasurable Cv hCv 1 (by norm_num) fun ξ ↦ by simpa using hv_le ξ,
   mk _ ((velComp_continuous c).mul hv_c).aestronglyMeasurable (1 * Cv) (mul_nonneg zero_le_one hCv)
     2 (by norm_num) (abs_mul_le_w (ka := 1) (kb := 1) zero_le_one
       (fun ξ ↦ by simpa using abs_velComp_le c ξ) fun ξ ↦ by simpa using hv_le ξ),
   mk _ (((velComp_continuous c).pow 2).mul hv_c).aestronglyMeasurable (1 ^ 2 * Cv)
     (mul_nonneg (by positivity) hCv) 3 (by norm_num) (abs_mul_le_w (ka := 2) (kb := 1)
       (by positivity) (abs_sq_le_w (fun ξ ↦ by simpa using abs_velComp_le c ξ))
       fun ξ ↦ by simpa using hv_le ξ)⟩

private theorem poly_fluc2 {Q : (ℝ × ℝ × ℝ → ℝ) → Prop} (c : SFComp) (μ : ℝ) (mk : PolyMk Q)
    {v : ℝ × ℝ × ℝ → ℝ} (hv_c : Continuous v)
    (hv_le : ∀ ξ, |v ξ| ≤ 1 * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|)) :
    Q (fun ξ ↦ (velComp c ξ - μ) ^ 2 * v ξ) :=
  mk _ ((((velComp_continuous c).sub continuous_const).pow 2).mul hv_c).aestronglyMeasurable
    ((1 + |μ|) ^ 2 * 1) (by positivity) 3 (by norm_num) (abs_mul_le_w (ka := 2) (kb := 1)
      (by positivity) (abs_sq_le_w (abs_velComp_sub_le c μ)) fun ξ ↦ by simpa using hv_le ξ)

private theorem integral_fluc_sq_mul_eq (c : SFComp) {P1 v : ℝ × ℝ × ℝ → ℝ} (μ : ℝ)
    (hi0 : Integrable (fun ξ ↦ v ξ * P1 ξ)) (hi1 : Integrable (fun ξ ↦ (velComp c ξ * v ξ) * P1 ξ))
    (hi2 : Integrable (fun ξ ↦ (velComp c ξ ^ 2 * v ξ) * P1 ξ)) :
    ∫ ξ, (velComp c ξ - μ) ^ 2 * v ξ * P1 ξ = (∫ ξ, (velComp c ξ ^ 2 * v ξ) * P1 ξ) -
      2 * μ * (∫ ξ, (velComp c ξ * v ξ) * P1 ξ) + μ ^ 2 * (∫ ξ, v ξ * P1 ξ) := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi2 (ifMul (2 * μ) hi1),
    ← integral_add (ifSub hi2 (ifMul (2 * μ) hi1)) (ifMul (μ ^ 2) hi0)]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)

private theorem cov_of_accel_ibp {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ}
    {U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {adot : ℝ × ℝ × ℝ → ℝ} {τp r₀ z₀ : ℝ} (c : SFComp)
    (hρ : marginalDensity P r₀ z₀ ≠ 0) (hτ : τp ≠ 0)
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀)
    (hadot_m : AEStronglyMeasurable (fun ξ ↦ adot ξ * P r₀ z₀ ξ) volume)
    (hadot_i : Integrable (fun ξ : ℝ × ℝ × ℝ ↦
      (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |adot ξ * P r₀ z₀ ξ|))
    (hadot_eq : ∀ ξ, adot ξ = τp⁻¹ * (U c r₀ z₀ ξ - velComp c ξ)) :
    (-2) * ∫ ξ, (velComp c ξ - meanComp P c r₀ z₀) * (adot ξ * P r₀ z₀ ξ) = 2 * τp⁻¹ *
      (marginalDensity P r₀ z₀ * particleSoSF P c r₀ z₀ -
        marginalDensity P r₀ z₀ * fluidParticleCov P U c r₀ z₀) := by
  let μ₀ := meanComp P c r₀ z₀
  let μU := condMean P (U c) r₀ z₀
  let mk := moment_regularity_of_reg hreg
  obtain ⟨hP0, hPω, -⟩ := poly_triple c mk continuous_const 1 zero_le_one one_le_w
  obtain ⟨hPω_f, hPω_f2, -⟩ := poly_triple c mk (v := fun ξ ↦ velComp c ξ - μ₀)
    ((velComp_continuous c).sub continuous_const) (1 + |μ₀|) (by positivity)
    (abs_velComp_sub_le c μ₀)
  have hadot_fluc1 := integrable_vel_poly_of_quad hadot_m hadot_i (fun ξ ↦ velComp c ξ - μ₀)
    ((velComp_continuous c).sub continuous_const).aestronglyMeasurable (1 + |μ₀|) (by positivity)
    1 (by norm_num) fun ξ ↦ by simpa using abs_velComp_sub_le c μ₀ ξ
  have hU_fluc : Integrable (fun ξ ↦ (velComp c ξ - μ₀) * (U c r₀ z₀ ξ * P r₀ z₀ ξ)) := by
    rw [show (fun ξ ↦ (velComp c ξ - μ₀) * (U c r₀ z₀ ξ * P r₀ z₀ ξ)) = fun ξ ↦
        τp * ((velComp c ξ - μ₀) * (adot ξ * P r₀ z₀ ξ)) +
          (velComp c ξ * (velComp c ξ - μ₀)) * P r₀ z₀ ξ
      from by ext ξ; rw [hadot_eq ξ]; field_simp [hτ]; ring]
    exact (ifMul τp hadot_fluc1).add hPω_f2.1
  have hcov_int : Integrable (fun ξ ↦ (U c r₀ z₀ ξ - μU) * (velComp c ξ - μ₀) * P r₀ z₀ ξ) :=
    (ifSub hU_fluc (ifMul μU hPω_f.1)).congr (Eventually.of_forall fun ξ ↦ by dsimp only; ring)
  have hmean0 : ∫ ξ, (velComp c ξ - μ₀) * P r₀ z₀ ξ = 0 := by
    simpa only [condFluc_apply, ← meanComp_apply] using
      (condMean_fluc_eq_zero (g := fun _ _ ξ ↦ velComp c ξ) hρ
        (by simpa using hP0.1) (by simpa using hPω.1)).1
  have hI_cov : ∫ ξ, (U c r₀ z₀ ξ - μU) * (velComp c ξ - μ₀) * P r₀ z₀ ξ =
      marginalDensity P r₀ z₀ * fluidParticleCov P U c r₀ z₀ := by
    rw [fluidParticleCov_apply, condMean_apply, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
    exact integral_congr_ae
      (Eventually.of_forall fun ξ ↦ by simp only [condFluc_apply, flucComp_apply, μU, μ₀])
  have hI_sosf : ∫ ξ, (velComp c ξ - μ₀) ^ 2 * P r₀ z₀ ξ =
      marginalDensity P r₀ z₀ * particleSoSF P c r₀ z₀ := by
    rw [particleSoSF_apply, condMean_apply, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp only [flucComp_apply, μ₀])
  rw [show (fun ξ ↦ (velComp c ξ - μ₀) * (adot ξ * P r₀ z₀ ξ)) = fun ξ ↦ τp⁻¹ *
      (((U c r₀ z₀ ξ - μU) * (velComp c ξ - μ₀) * P r₀ z₀ ξ +
        (μU - μ₀) * ((velComp c ξ - μ₀) * P r₀ z₀ ξ)) - (velComp c ξ - μ₀) ^ 2 * P r₀ z₀ ξ)
      from by ext ξ; rw [hadot_eq ξ]; ring,
    integral_const_mul, integral_sub (ifAdd hcov_int (ifMul (μU - μ₀) hPω_f.1))
      (by simpa using (poly_fluc2 c μ₀ mk continuous_const one_le_w).1),
    integral_add hcov_int (ifMul (μU - μ₀) hPω_f.1), integral_const_mul, hmean0, mul_zero,
    add_zero, hI_cov, hI_sosf]
  ring

private theorem velLine_zero {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hf : Integrable (fun t ↦ (1 + |t|) * |f t|))
    (hf' : Integrable (fun t ↦ (1 + |t|) ^ 2 * |f' t|))
    (hb : Tendsto (fun t ↦ (1 + |t|) ^ 2 * f t) atBot (𝓝 0))
    (ht : Tendsto (fun t ↦ (1 + |t|) ^ 2 * f t) atTop (𝓝 0)) : ∫ t : ℝ, a * f' t = 0 := by
  simpa using integral_line_deriv_eq_zero_of_quad_bound (a := a) (b := 0) (c := 0) hd hf hf' hb ht

private theorem velLine_ibp {f f' : ℝ → ℝ} (μ₀ : ℝ) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hf : Integrable (fun t ↦ (1 + |t|) * |f t|))
    (hf' : Integrable (fun t ↦ (1 + |t|) ^ 2 * |f' t|))
    (hb : Tendsto (fun t ↦ (1 + |t|) ^ 2 * f t) atBot (𝓝 0))
    (ht : Tendsto (fun t ↦ (1 + |t|) ^ 2 * f t) atTop (𝓝 0)) :
    ∫ t : ℝ, (t - μ₀) ^ 2 * f' t + 2 * ((t - μ₀) * f t) = 0 := by
  rw [← integral_line_deriv_eq_zero_of_quad_bound
    (a := μ₀ ^ 2) (b := -2 * μ₀) (c := 1) hd hf hf' hb ht]
  congr 1; ext t; ring

private theorem int_two_fluc {adot : ℝ × ℝ × ℝ → ℝ} (c : SFComp) (μ₀ : ℝ)
    (hm : AEStronglyMeasurable adot volume)
    (hi : Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |adot ξ|)) :
    Integrable (fun ξ ↦ 2 * ((velComp c ξ - μ₀) * adot ξ)) := by
  simpa only [mul_assoc] using integrable_vel_poly_of_quad hm hi (fun ξ ↦ 2 * (velComp c ξ - μ₀))
    (aestronglyMeasurable_const.mul
      ((velComp_continuous c).sub continuous_const).aestronglyMeasurable)
    (2 * (1 + |μ₀|)) (by positivity) 1 (by norm_num) fun ξ ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using abs_velComp_sub_le c μ₀ ξ) (by positivity)

private theorem velocity_moment_ibp {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ}
    {U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {τp r₀ z₀ : ℝ} (c : SFComp)
    (hρ : marginalDensity P r₀ z₀ ≠ 0) (hτ : τp ≠ 0)
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀)
    (haccel : match c with
      | .par => ∀ ξ : ℝ × ℝ × ℝ, parDot r₀ z₀ ξ = τp⁻¹ * (U .par r₀ z₀ ξ - velComp .par ξ)
      | .vert => ∀ ξ : ℝ × ℝ × ℝ, vertDot r₀ z₀ ξ = τp⁻¹ * (U .vert r₀ z₀ ξ - velComp .vert ξ)) :
    let μ₀ := meanComp P c r₀ z₀
    Integrable (fun ξ ↦
      (velComp c ξ - μ₀) ^ 2 * partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) ∧
    Integrable (fun ξ ↦
      (velComp c ξ - μ₀) ^ 2 * partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) ∧
    Integrable (fun ξ ↦
      (velComp c ξ - μ₀) ^ 2 * partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) ∧
    (∫ ξ, (velComp c ξ - μ₀) ^ 2 * partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) +
      (∫ ξ, (velComp c ξ - μ₀) ^ 2 * partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) +
      (∫ ξ, (velComp c ξ - μ₀) ^ 2 *
        partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) =
      2 * τp⁻¹ * (marginalDensity P r₀ z₀ * particleSoSF P c r₀ z₀ -
        marginalDensity P r₀ z₀ * fluidParticleCov P U c r₀ z₀) := by
  intro μ₀; have hreg0 := hreg; rw [isMasterPDERegularAt_iff] at hreg
  rcases hreg with ⟨δ, hδ, _B, _hB, hsp, hlines, hWm, hPm, hVm, hWi, hPm', hVi⟩
  rcases hsp r₀ (Metric.mem_ball_self hδ) z₀ (Metric.mem_ball_self hδ) with
    ⟨-, -, -, -, hPar_m, hVert_m, -, hPar_i, hVert_i, -⟩
  let intF {f} hm hi := integrable_vel_poly_of_quad hm hi (f := f)
    (fun ξ : ℝ × ℝ × ℝ ↦ (velComp c ξ - μ₀) ^ 2)
    (((velComp_continuous c).sub continuous_const).pow 2).aestronglyMeasurable
    ((1 + |μ₀|) ^ 2) (by positivity) 2 (by norm_num) (abs_sq_le_w (abs_velComp_sub_le c μ₀))
  have hIW := intF hWm hWi; have hIPar := intF hPm hPm'; have hIVert := intF hVm hVi
  refine ⟨hIW, hIPar, hIVert, ?_⟩
  have hW0 : ∫ ξ, (velComp c ξ - μ₀) ^ 2 * partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ = 0 :=
    integral_velW_slice_zero hIW fun y ↦ by
      have hl := hlines (0, y.1, y.2)
      have hc : ∀ t : ℝ, velComp c (t, y.1, y.2) = velComp c (0, y.1, y.2) :=
        fun _ ↦ by cases c <;> simp
      simpa [partialW_apply, hc] using velLine_zero (a := (velComp c (0, y.1, y.2) - μ₀) ^ 2)
        (fun t ↦ (hlines (t, y.1, y.2)).2.2.2.2.2.2.1) hl.2.2.2.1
        (integrable_line_le (abs_nonneg y.1) (abs_nonneg y.2) hl.1)
        hl.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.1
  let parI (w oz : ℝ) : Integrable (fun t ↦ (1 + |t|) ^ 2 *
      |partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) (w, t, oz)|) volume :=
    integrable_line_le (abs_nonneg w) (abs_nonneg oz) <|
      (hlines (w, 0, oz)).2.1.congr (Eventually.of_forall fun t ↦ by dsimp only; ring)
  let vertI (w op : ℝ) : Integrable (fun t ↦ (1 + |t|) ^ 2 *
      |partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) (w, op, t)|) volume :=
    integrable_line_le (abs_nonneg w) (abs_nonneg op) <|
      (hlines (w, op, 0)).2.2.1.congr (Eventually.of_forall fun t ↦ by dsimp only; ring)
  cases c
  · have hVert0 : ∫ ξ, (velComp .par ξ - μ₀) ^ 2 *
        partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ = 0 :=
      integral_velVert_slice_zero hIVert fun w op ↦ by
        let l := hlines (w, op, 0)
        simpa [partialVel_vert, velComp_par] using velLine_zero (a := (op - μ₀) ^ 2)
          (fun t ↦ (hlines (w, op, t)).2.2.2.2.2.2.2.2.1) l.2.2.2.2.2.1 (vertI w op)
          l.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hPar_lin := int_two_fluc .par μ₀ hPar_m hPar_i
    have hPar_sum : ∫ ξ, ((velComp .par ξ - μ₀) ^ 2 *
          partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ +
          2 * ((velComp .par ξ - μ₀) * (parDot r₀ z₀ ξ * P r₀ z₀ ξ))) = 0 :=
      integral_velPar_slice_zero (ifAdd hIPar hPar_lin) fun w oz ↦ by
        let l := hlines (w, 0, oz)
        simpa [partialVel_par, velComp_par] using velLine_ibp μ₀
          (fun t ↦ (hlines (w, t, oz)).2.2.2.2.2.2.2.1) l.2.2.2.2.1 (parI w oz)
          l.2.2.2.2.2.2.2.2.2.2.2.1 l.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [integral_add hIPar hPar_lin, integral_const_mul] at hPar_sum
    rw [hW0, hVert0, zero_add, add_zero, show ∫ ξ, (velComp .par ξ - μ₀) ^ 2 *
        partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ =
        (-2) * ∫ ξ, (velComp .par ξ - μ₀) * (parDot r₀ z₀ ξ * P r₀ z₀ ξ) by linarith]
    exact cov_of_accel_ibp .par hρ hτ hreg0 hPar_m hPar_i haccel
  · have hPar0 : ∫ ξ, (velComp .vert ξ - μ₀) ^ 2 *
        partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ = 0 :=
      integral_velPar_slice_zero hIPar fun w oz ↦ by
        let l := hlines (w, 0, oz)
        simpa [partialVel_par, velComp_vert] using velLine_zero (a := (oz - μ₀) ^ 2)
          (fun t ↦ (hlines (w, t, oz)).2.2.2.2.2.2.2.1) l.2.2.2.2.1 (parI w oz)
          l.2.2.2.2.2.2.2.2.2.2.2.1 l.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hVert_lin := int_two_fluc .vert μ₀ hVert_m hVert_i
    have hVert_sum : ∫ ξ, ((velComp .vert ξ - μ₀) ^ 2 *
          partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ +
          2 * ((velComp .vert ξ - μ₀) * (vertDot r₀ z₀ ξ * P r₀ z₀ ξ))) = 0 :=
      integral_velVert_slice_zero (ifAdd hIVert hVert_lin) fun w op ↦ by
        let l := hlines (w, op, 0)
        simpa [partialVel_vert, velComp_vert] using velLine_ibp μ₀
          (fun t ↦ (hlines (w, op, t)).2.2.2.2.2.2.2.2.1) l.2.2.2.2.2.1 (vertI w op)
          l.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [integral_add hIVert hVert_lin, integral_const_mul] at hVert_sum
    rw [hW0, hPar0, zero_add, zero_add, show ∫ ξ, (velComp .vert ξ - μ₀) ^ 2 *
        partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ =
        (-2) * ∫ ξ, (velComp .vert ξ - μ₀) * (vertDot r₀ z₀ ξ * P r₀ z₀ ξ) by linarith]
    exact cov_of_accel_ibp .vert hρ hτ hreg0 hVert_m hVert_i haccel

private theorem cov_vel_eq {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r₀ z₀ : ℝ} (c : SFComp)
    (hρ : marginalDensity P r₀ z₀ ≠ 0) (hP_int : Integrable (fun ξ ↦ P r₀ z₀ ξ))
    (hm1_int : Integrable (fun ξ ↦ velComp c ξ * P r₀ z₀ ξ)) {v : ℝ × ℝ × ℝ → ℝ}
    (hi0 : Integrable (fun ξ ↦ v ξ * P r₀ z₀ ξ))
    (hi1 : Integrable (fun ξ ↦ (velComp c ξ * v ξ) * P r₀ z₀ ξ))
    (hi_c : Integrable (fun ξ ↦ (velComp c ξ - meanComp P c r₀ z₀) * P r₀ z₀ ξ)) :
    (∫ ξ, (velComp c ξ * v ξ) * P r₀ z₀ ξ) - meanComp P c r₀ z₀ * (∫ ξ, v ξ * P r₀ z₀ ξ) =
      marginalDensity P r₀ z₀ * condMean P (fun r' z' ξ ↦
        condFluc P (fun _ _ η ↦ v η) r' z' ξ * flucComp P c r' z' ξ) r₀ z₀ := by
  let μ₀ := meanComp P c r₀ z₀; let μv := condMean P (fun _ _ ξ ↦ v ξ) r₀ z₀
  have h0 : ∫ ξ : ℝ × ℝ × ℝ, (velComp c ξ - μ₀) * P r₀ z₀ ξ = 0 := by
    simpa only [condFluc_apply, ← meanComp_apply] using
      (condMean_fluc_eq_zero (g := fun _ _ ξ ↦ velComp c ξ) hρ hP_int hm1_int).1
  rw [condMean_apply, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul,
    show (fun ξ ↦ condFluc P (fun _ _ η ↦ v η) r₀ z₀ ξ * flucComp P c r₀ z₀ ξ * P r₀ z₀ ξ) =
      fun ξ ↦ (velComp c ξ * v ξ * P r₀ z₀ ξ - μ₀ * (v ξ * P r₀ z₀ ξ)) -
        μv * ((velComp c ξ - μ₀) * P r₀ z₀ ξ)
      from by ext ξ; simp only [condFluc_apply, flucComp_apply, μ₀, μv]; ring,
    integral_sub (ifSub hi1 (ifMul μ₀ hi0)) (ifMul μv hi_c), integral_sub hi1 (ifMul μ₀ hi0),
    integral_const_mul, integral_const_mul, h0, mul_zero, sub_zero]

private theorem hasDerivAt_quad_vel_moment {f₀ f₁ f₂ μ : ℝ → ℝ} {dP v : ℝ × ℝ × ℝ → ℝ}
    {s₀ dμ : ℝ} (c : SFComp) (hf₀ : HasDerivAt f₀ (∫ ξ, v ξ * dP ξ) s₀)
    (hf₁ : HasDerivAt f₁ (∫ ξ, (velComp c ξ * v ξ) * dP ξ) s₀)
    (hf₂ : HasDerivAt f₂ (∫ ξ, (velComp c ξ ^ 2 * v ξ) * dP ξ) s₀) (hμ : HasDerivAt μ dμ s₀)
    (hi₀ : Integrable (fun ξ ↦ v ξ * dP ξ)) (hi₁ : Integrable (fun ξ ↦ (velComp c ξ * v ξ) * dP ξ))
    (hi₂ : Integrable (fun ξ ↦ (velComp c ξ ^ 2 * v ξ) * dP ξ)) :
    HasDerivAt (fun s ↦ f₂ s - 2 * μ s * f₁ s + μ s ^ 2 * f₀ s)
      ((∫ ξ, (velComp c ξ - μ s₀) ^ 2 * v ξ * dP ξ) - 2 * dμ * (f₁ s₀ - μ s₀ * f₀ s₀)) s₀ := by
  have hμ2 : HasDerivAt (fun s ↦ μ s ^ 2) (2 * μ s₀ * dμ) s₀ :=
    ((hasDerivAt_pow 2 (μ s₀)).comp s₀ hμ).congr_deriv (by norm_num)
  refine ((hf₂.sub ((hμ.const_mul 2).mul hf₁)).add (hμ2.mul hf₀)).congr_deriv ?_
  rw [integral_fluc_sq_mul_eq c (μ s₀) hi₀ hi₁ hi₂]; ring

private theorem quad_fluc_b {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} (c : SFComp) {r z : ℝ}
    (mk : PolyMk (fun m ↦ Integrable (fun ξ ↦ m ξ * P r z ξ))) {v : ℝ × ℝ × ℝ → ℝ}
    (hv_c : Continuous v) (hv_le : ∀ ξ, |v ξ| ≤ 1 * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|)) :
    ∫ ξ, (velComp c ξ - meanComp P c r z) ^ 2 * v ξ * P r z ξ =
      (∫ ξ, (velComp c ξ ^ 2 * v ξ) * P r z ξ) -
        2 * meanComp P c r z * (∫ ξ, (velComp c ξ * v ξ) * P r z ξ) +
        meanComp P c r z ^ 2 * (∫ ξ, v ξ * P r z ξ) :=
  let t := poly_triple c mk hv_c 1 zero_le_one hv_le; integral_fluc_sq_mul_eq c _ t.1 t.2.1 t.2.2

private theorem sosf_eq_inv_mul {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} (c : SFComp) {r z : ℝ}
    (mk : PolyMk (fun m ↦ Integrable (fun ξ ↦ m ξ * P r z ξ))) (hρ : marginalDensity P r z ≠ 0) :
    particleSoSF P c r z =
      (marginalDensity P r z)⁻¹ * (∫ ξ, velComp c ξ ^ 2 * P r z ξ) - meanComp P c r z ^ 2 := by
  have hM1 : (∫ ξ, velComp c ξ * P r z ξ) = marginalDensity P r z * meanComp P c r z := by
    simp only [meanComp_apply, condMean_apply]; rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  rw [particleSoSF_apply, condMean_apply, show (∫ ξ, flucComp P c r z ξ ^ 2 * P r z ξ) =
      ∫ ξ, (velComp c ξ - meanComp P c r z) ^ 2 * 1 * P r z ξ from
    integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp only [flucComp_apply, mul_one]),
    quad_fluc_b c mk continuous_const one_le_w]
  simp only [mul_one, one_mul] at hM1 ⊢; rw [hM1, ← marginalDensity_apply]; field_simp [hρ]; ring

private theorem flux_moment_id {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} (c : SFComp) {r z : ℝ}
    (mk : PolyMk (fun m ↦ Integrable (fun ξ ↦ m ξ * P r z ξ))) (hρ : marginalDensity P r z ≠ 0)
    {v : ℝ × ℝ × ℝ → ℝ} (hv_c : Continuous v)
    (hv_le : ∀ ξ, |v ξ| ≤ 1 * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|)) :
    marginalDensity P r z * condMean P (fun r' z' ξ ↦
        condFluc P (fun _ _ η ↦ v η) r' z' ξ * flucComp P c r' z' ξ ^ 2) r z +
      (marginalDensity P r z * condMean P (fun _ _ ξ ↦ v ξ) r z) * particleSoSF P c r z =
      (∫ ξ, (velComp c ξ ^ 2 * v ξ) * P r z ξ) -
        2 * meanComp P c r z * (∫ ξ, (velComp c ξ * v ξ) * P r z ξ) +
        meanComp P c r z ^ 2 * (∫ ξ, v ξ * P r z ξ) := by
  let μ := meanComp P c r z; let μv := condMean P (fun _ _ ξ ↦ v ξ) r z
  have hi_f2 : Integrable (fun ξ ↦ (velComp c ξ - μ) ^ 2 * P r z ξ) := by
    simpa using poly_fluc2 c μ mk continuous_const one_le_w
  have hf2eq : ∫ ξ, flucComp P c r z ξ ^ 2 * P r z ξ = ∫ ξ, (velComp c ξ - μ) ^ 2 * P r z ξ :=
    integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp only [flucComp_apply, μ])
  rw [condMean_apply, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul, particleSoSF_apply,
    condMean_apply (g := fun r' z' ξ ↦ flucComp P c r' z' ξ ^ 2), hf2eq,
    mul_comm (marginalDensity P r z) μv, mul_assoc μv, mul_inv_cancel_left₀ hρ,
    show (fun ξ ↦ condFluc P (fun _ _ η ↦ v η) r z ξ * flucComp P c r z ξ ^ 2 * P r z ξ) =
      fun ξ ↦ (velComp c ξ - μ) ^ 2 * v ξ * P r z ξ - μv * ((velComp c ξ - μ) ^ 2 * P r z ξ)
      from by ext ξ; simp only [condFluc_apply, flucComp_apply, μ, μv]; ring,
    integral_sub (poly_fluc2 c μ mk hv_c hv_le) (ifMul μv hi_f2), integral_const_mul,
    sub_add_cancel]
  exact quad_fluc_b c mk hv_c hv_le

private theorem spatial_moment_identity {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ}
    {r₀ z₀ : ℝ} (c : SFComp) (hr₀ : r₀ ≠ 0) (hρ : marginalDensity P r₀ z₀ ≠ 0)
    (hpde : IsSteadyMasterPDE P wdot parDot vertDot r₀ z₀)
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀) :
    let μ₀ := meanComp P c r₀ z₀
    Integrable (fun ξ ↦
      (velComp c ξ - μ₀) ^ 2 * partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀) ∧
    Integrable (fun ξ ↦
      (velComp c ξ - μ₀) ^ 2 * radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀) ∧
    (∫ ξ, (velComp c ξ - μ₀) ^ 2 * partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀) +
      (∫ ξ, (velComp c ξ - μ₀) ^ 2 * radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀) =
      transportOp P c r₀ z₀ + meanCouplingOp P c r₀ z₀ + fluxOp P c r₀ z₀ := by
  intro μ₀; let M₀ := marginalDensity P; let mk := moment_regularity_of_reg hreg
  let I₀ r z := ∫ ξ, velW ξ * P r z ξ; let I₁ r z := ∫ ξ, (velComp c ξ * velW ξ) * P r z ξ
  let I₂ r z := ∫ ξ, (velComp c ξ ^ 2 * velW ξ) * P r z ξ
  let J₀ r z := ∫ ξ, velPar ξ * P r z ξ
  let J₁ r z := ∫ ξ, (velComp c ξ * velPar ξ) * P r z ξ
  let J₂ r z := ∫ ξ, (velComp c ξ ^ 2 * velPar ξ) * P r z ξ
  obtain ⟨hm0, hm1, hm2⟩ := poly_triple c mk continuous_const 1 zero_le_one one_le_w
  obtain ⟨hwi0, hwi1, hwi2⟩ := poly_triple c mk velW_c 1 zero_le_one
    (fun ξ ↦ by simpa using abs_velW_le ξ)
  obtain ⟨hpi0, hpi1, hpi2⟩ := poly_triple c mk velP_c 1 zero_le_one
    (fun ξ ↦ by simpa using abs_velPar_le ξ)
  obtain ⟨hm_c, -⟩ := poly_triple c mk (v := fun ξ ↦ velComp c ξ - μ₀)
    ((velComp_continuous c).sub continuous_const) (1 + |μ₀|) (by positivity)
    (abs_velComp_sub_le c μ₀)
  have hfluc2_w := poly_fluc2 c μ₀ mk velW_c (fun ξ ↦ by simpa using abs_velW_le ξ)
  have hfluc2_p := poly_fluc2 c μ₀ mk velP_c (fun ξ ↦ by simpa using abs_velPar_le ξ)
  have hM₀_z : HasDerivAt (fun z ↦ M₀ r₀ z)
      (∫ ξ, 1 * partialZ (fun _ z' ↦ P r₀ z' ξ) r₀ z₀) z₀ := by
    simpa [M₀, marginalDensity_apply] using hm0.2.2.2.2
  have hM₀_r : HasDerivAt (fun r ↦ M₀ r z₀)
      (∫ ξ, 1 * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀) r₀ := by
    simpa [M₀, marginalDensity_apply] using hm0.2.2.2.1
  have hμ_z := hdZ (meanComp P c) r₀ z₀ (((hM₀_z.inv hρ).mul hm1.2.2.2.2).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp [M₀, meanComp_apply, condMean_apply]))
  have hμ_r := hdR (meanComp P c) r₀ z₀ (((hM₀_r.inv hρ).mul hm1.2.2.2.1).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by simp [M₀, meanComp_apply, condMean_apply]))
  obtain ⟨δb, hδb, hball⟩ := moment_ball_of_reg hreg
  have hρ_nhds_z := (hM₀_z.continuousAt.eventually_ne hρ).and (Metric.ball_mem_nhds z₀ hδb)
  have hρ_nhds_r := (hM₀_r.continuousAt.eventually_ne hρ).and (Metric.ball_mem_nhds r₀ hδb)
  have hr₀_b : r₀ ∈ Metric.ball r₀ δb := Metric.mem_ball_self hδb
  have hz₀_b : z₀ ∈ Metric.ball z₀ δb := Metric.mem_ball_self hδb
  have hSoSF_z := hdZ (particleSoSF P c) r₀ z₀
    ((((hM₀_z.inv hρ).mul hm2.2.2.2.2).sub (hμ_z.pow 2)).congr_of_eventuallyEq
      (hρ_nhds_z.mono fun z hz ↦ by
        simpa only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, mul_one] using
          sosf_eq_inv_mul c (hball r₀ hr₀_b z hz.2) hz.1))
  have hSoSF_r := hdR (particleSoSF P c) r₀ z₀
    ((((hM₀_r.inv hρ).mul hm2.2.2.2.1).sub (hμ_r.pow 2)).congr_of_eventuallyEq
      (hρ_nhds_r.mono fun r hr ↦ by
        simpa only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, mul_one] using
          sosf_eq_inv_mul c (hball r hr.2 z₀ hz₀_b) hr.1))
  have hmeanW_z := hdZ (fun r z ↦ M₀ r z * meanW P r z) r₀ z₀
    (hwi0.2.2.2.2.congr_of_eventuallyEq (hρ_nhds_z.mono fun z hz ↦ by
      simp only [meanW_apply, condMean_apply, M₀]; rw [← mul_assoc, mul_inv_cancel₀ hz.1, one_mul]))
  have hmeanPar_r : HasDerivAt (fun r ↦ r * (M₀ r z₀ * meanComp P .par r z₀))
      (r₀ * radialDiv (fun r z ↦ M₀ r z * meanComp P .par r z) r₀ z₀) r₀ := by
    have hd := ((hasDerivAt_id r₀).mul hpi0.2.2.2.1).congr_of_eventuallyEq
      (f₁ := fun r ↦ r * (M₀ r z₀ * meanComp P .par r z₀)) (hρ_nhds_r.mono fun r hr ↦ by
        dsimp only [Pi.mul_apply, id_eq]
        simp only [meanComp_apply, condMean_apply, velComp_par, velPar_apply, M₀]
        rw [← mul_assoc (M₀ r z₀), mul_inv_cancel₀ hr.1, one_mul])
    exact hd.congr_deriv (by rw [radialDiv_apply, mul_inv_cancel_left₀ hr₀, hd.deriv])
  have hGZ_deriv := hasDerivAt_quad_vel_moment (f₀ := I₀ r₀) (f₁ := I₁ r₀) (f₂ := I₂ r₀) c
    hwi0.2.2.2.2 hwi1.2.2.2.2 hwi2.2.2.2.2 hμ_z hwi0.2.2.1 hwi1.2.2.1 hwi2.2.2.1
  have hGR_deriv := hasDerivAt_quad_vel_moment (f₀ := fun r ↦ J₀ r z₀) (f₁ := fun r ↦ J₁ r z₀)
    (f₂ := fun r ↦ J₂ r z₀) c hpi0.2.2.2.1 hpi1.2.2.2.1 hpi2.2.2.2.1 hμ_r hpi0.2.1 hpi1.2.1 hpi2.2.1
  have hcovW_eq : I₁ r₀ z₀ - μ₀ * I₀ r₀ z₀ = M₀ r₀ z₀ * covWComp P c r₀ z₀ := by
    dsimp only [μ₀, M₀, I₁, I₀]; rw [covWComp_apply]; simpa only [flucW_def] using
      cov_vel_eq c hρ (by simpa using hm0.1) (by simpa using hm1.1) hwi0.1 hwi1.1 hm_c.1
  have hcovP_eq : J₁ r₀ z₀ - μ₀ * J₀ r₀ z₀ = M₀ r₀ z₀ * covParComp P c r₀ z₀ := by
    dsimp only [μ₀, M₀, J₁, J₀]; rw [covParComp_apply]
    have hvp : (fun ξ ↦ velComp .par ξ) = velPar := by rw [velPar_def]; ext ξ; rw [velComp_par]
    simpa only [flucComp_def, hvp] using cov_vel_eq c hρ (by simpa using hm0.1)
      (by simpa using hm1.1) hpi0.1 hpi1.1 hm_c.1
  have hcons := zeroth_moment_conservation hr₀ hρ hpde hreg
  rw [isMasterPDERegularAt_iff] at hreg; rcases hreg with ⟨δr, hδr, _Br, _hBr, hsp, -⟩
  have h0_sp := hsp r₀ (Metric.mem_ball_self hδr) z₀ (Metric.mem_ball_self hδr)
  have hZ_pt : ∀ ξ, (velComp c ξ - μ₀) ^ 2 * partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ =
      (velComp c ξ - μ₀) ^ 2 * velW ξ * partialZ (fun _ z' ↦ P r₀ z' ξ) r₀ z₀ := fun ξ ↦ by
    rw [partialZ_const_mul_eq (m := velW) (h0_sp.2.2.2.2.2.2.2.2.2 ξ).2.2.2.2]; ring
  have hR_pt : ∀ ξ,
      (velComp c ξ - μ₀) ^ 2 * radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ =
      r₀⁻¹ * ((velComp c ξ - μ₀) ^ 2 * velPar ξ * P r₀ z₀ ξ) +
        (velComp c ξ - μ₀) ^ 2 * velPar ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀ := fun ξ ↦ by
    rw [radialDiv_const_mul_eq (m := velPar) hr₀ (h0_sp.2.2.2.2.2.2.2.2.2 ξ).2.2.2.1]; ring
  refine ⟨hfluc2_w.2.2.1.congr (Eventually.of_forall fun ξ ↦ (hZ_pt ξ).symm),
    ((ifMul r₀⁻¹ hfluc2_p.1).add hfluc2_p.2.1).congr
      (Eventually.of_forall fun ξ ↦ (hR_pt ξ).symm), ?_⟩
  have hZ_deriv : partialZ (fun r z ↦ M₀ r z * fluxWCompSq P c r z) r₀ z₀ +
        (partialZ (fun r z ↦ M₀ r z * meanW P r z) r₀ z₀ * particleSoSF P c r₀ z₀ +
          (M₀ r₀ z₀ * meanW P r₀ z₀) * partialZ (particleSoSF P c) r₀ z₀) =
        (∫ ξ, (velComp c ξ - μ₀) ^ 2 * partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀) -
          2 * M₀ r₀ z₀ * covWComp P c r₀ z₀ * partialZ (meanComp P c) r₀ z₀ := by
    have hfz := (hGZ_deriv.sub (hmeanW_z.mul hSoSF_z)).congr_of_eventuallyEq
      (f₁ := fun z ↦ M₀ r₀ z * fluxWCompSq P c r₀ z) (hρ_nhds_z.mono fun z hz ↦ by
        have h1 := flux_moment_id c (hball r₀ hr₀_b z hz.2) hz.1 velW_c
          (fun ξ ↦ by simpa using abs_velW_le ξ)
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        simp only [fluxWCompSq_apply, meanW_apply, condFluc_apply, flucW_apply, I₂, I₁, I₀]
          at h1 ⊢
        linarith)
    rw [partialZ_apply, hfz.deriv, integral_congr_ae (Eventually.of_forall hZ_pt), hcovW_eq]; ring
  have hR_deriv : radialDiv (fun r z ↦ M₀ r z * fluxParCompSq P c r z) r₀ z₀ +
        (radialDiv (fun r z ↦ M₀ r z * meanComp P .par r z) r₀ z₀ * particleSoSF P c r₀ z₀ +
          (M₀ r₀ z₀ * meanComp P .par r₀ z₀) * partialR (particleSoSF P c) r₀ z₀) =
        (∫ ξ, (velComp c ξ - μ₀) ^ 2 * radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀) -
          2 * M₀ r₀ z₀ * covParComp P c r₀ z₀ * partialR (meanComp P c) r₀ z₀ := by
    have hfr := (((hasDerivAt_id r₀).mul hGR_deriv).sub
        (hmeanPar_r.mul hSoSF_r)).congr_of_eventuallyEq
      (f₁ := fun r ↦ r * (M₀ r z₀ * fluxParCompSq P c r z₀)) (hρ_nhds_r.mono fun r hr ↦ by
        have h1 := flux_moment_id c (hball r hr.2 z₀ hz₀_b) hr.1 velP_c
          (fun ξ ↦ by simpa using abs_velPar_le ξ)
        dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
        simp only [fluxParCompSq_apply, meanComp_apply, condFluc_apply, flucComp_apply,
          velComp_par, velPar_apply, J₂, J₁, J₀] at h1 ⊢; linarith [congrArg (r * ·) h1])
    have hieq : ∫ ξ, (velComp c ξ - μ₀) ^ 2 * radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ =
        r₀⁻¹ * (∫ ξ, (velComp c ξ - μ₀) ^ 2 * velPar ξ * P r₀ z₀ ξ) +
          ∫ ξ, (velComp c ξ - μ₀) ^ 2 * velPar ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀ := by
      rw [← integral_const_mul, ← integral_add (ifMul r₀⁻¹ hfluc2_p.1) hfluc2_p.2.1]
      exact integral_congr_ae (Eventually.of_forall hR_pt)
    rw [radialDiv_apply, hfr.deriv, hieq,
      (quad_fluc_b c (hball r₀ hr₀_b z₀ hz₀_b) velP_c
        (fun ξ ↦ by simpa using abs_velPar_le ξ)).symm,
      hcovP_eq]; simp only [id_eq]; field_simp [hr₀]; ring
  simp only [transportOp_apply, meanCouplingOp_apply, fluxOp_apply]
  dsimp only [M₀, μ₀] at hZ_deriv hR_deriv ⊢
  linear_combination -hZ_deriv - hR_deriv + particleSoSF P c r₀ z₀ * hcons

/-- Dimensional second-order structure function balance equation derived from the steady
master transport PDE for both longitudinal and vertical components. -/
theorem second_order_balance_dimensional {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ}
    {U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {τp r₀ z₀ : ℝ} (c : SFComp)
    (hr₀ : r₀ ≠ 0) (hρ : marginalDensity P r₀ z₀ ≠ 0) (hτ : τp ≠ 0)
    (hpde : IsSteadyMasterPDE P wdot parDot vertDot r₀ z₀)
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀)
    (haccel : match c with
      | .par => ∀ ξ : ℝ × ℝ × ℝ, parDot r₀ z₀ ξ = τp⁻¹ * (U .par r₀ z₀ ξ - velComp .par ξ)
      | .vert => ∀ ξ : ℝ × ℝ × ℝ, vertDot r₀ z₀ ξ = τp⁻¹ * (U .vert r₀ z₀ ξ - velComp .vert ξ)) :
    marginalDensity P r₀ z₀ * particleSoSF P c r₀ z₀ =
      marginalDensity P r₀ z₀ * fluidParticleCov P U c r₀ z₀ -
        (τp / 2) * (transportOp P c r₀ z₀ + meanCouplingOp P c r₀ z₀ + fluxOp P c r₀ z₀) := by
  obtain ⟨hIZ, hIR, hsp_sum⟩ := spatial_moment_identity c hr₀ hρ hpde hreg
  obtain ⟨hIW, hIP, hIV, hvel_sum⟩ := velocity_moment_ibp c hρ hτ hreg haccel
  let w ξ := (velComp c ξ - meanComp P c r₀ z₀) ^ 2
  have hsum0 : (∫ ξ, w ξ * partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀) +
      (∫ ξ, w ξ * radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀) +
      (∫ ξ, w ξ * partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) +
      (∫ ξ, w ξ * partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) +
      (∫ ξ, w ξ * partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) = 0 := by
    rw [← integral_add hIZ hIR, ← integral_add (ifAdd hIZ hIR) hIW,
      ← integral_add (ifAdd (ifAdd hIZ hIR) hIW) hIP,
      ← integral_add (ifAdd (ifAdd (ifAdd hIZ hIR) hIW) hIP) hIV]
    trans ∫ _ : ℝ × ℝ × ℝ, (0 : ℝ)
    · exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        linear_combination w ξ * ((isSteadyMasterPDE_iff P wdot parDot vertDot r₀ z₀).mp hpde ξ))
    · exact integral_zero _ _
  have hmul := congrArg ((τp / 2) * ·) (show (transportOp P c r₀ z₀ + meanCouplingOp P c r₀ z₀ +
        fluxOp P c r₀ z₀) + 2 * τp⁻¹ * (marginalDensity P r₀ z₀ * particleSoSF P c r₀ z₀ -
        marginalDensity P r₀ z₀ * fluidParticleCov P U c r₀ z₀) = 0 by
      linarith [hsp_sum, hvel_sum, hsum0])
  rw [mul_zero, show (τp / 2) * ((transportOp P c r₀ z₀ + meanCouplingOp P c r₀ z₀ +
          fluxOp P c r₀ z₀) +
        2 * τp⁻¹ * (marginalDensity P r₀ z₀ * particleSoSF P c r₀ z₀ -
          marginalDensity P r₀ z₀ * fluidParticleCov P U c r₀ z₀)) =
      (τp / 2) * (transportOp P c r₀ z₀ + meanCouplingOp P c r₀ z₀ + fluxOp P c r₀ z₀) +
        (marginalDensity P r₀ z₀ * particleSoSF P c r₀ z₀ -
          marginalDensity P r₀ z₀ * fluidParticleCov P U c r₀ z₀) from by field_simp [hτ]]
    at hmul
  linarith [hmul]

end Papers.arxiv_2607_03455

end
end
