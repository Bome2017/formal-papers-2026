module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.HopfIdentities
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Radial-Fiber Potential Extensions and Affine-Fiber Pullback Formulas for `arXiv:2608.21053`

Smooth extension `extendRadialFiberPotential` of radial-fiber potentials `V(x, w)` to
`HopfThreefold`, affine-fiber coordinate charts, the logarithmic pullback formula
`\eqref{eq:alpha-x}`, and the Hermitian matrix entries of `ω₀ + dd^c V` for Mingchen Xia and
Kewei Zhang, *"A counterexample to the bounded mass property"* (`arXiv:2608.21053`).

## Main declarations

- `extendRadialFiberPotential`, `extendRadialFiberPotential_apply_{ne,zero}`,
  `extendRadialFiberPotential_eq_const_of_not_mem`: smooth radial-fiber extension.
- `trivLift`, `trivCoord`, `trivCoordMap`, `puncturedBaseOpen`, `fullBaseOpen`, `trivChartMap`,
  `logRadialCoord`, `muChartFun`, `fiberCoord`, `fiberConjCoord`: affine-fiber charts.
- `mpullback_trivChartMap_α`, `hermMat_mpullback_trivChartMap_perturbedForm_entries`:
  `\eqref{eq:alpha-x}` and explicit Hermitian matrix entry formulas.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §§2.2–2.3:
  `\cref{lem:extension}`, `\eqref{eq:alpha-x}`, `\eqref{eq:omegaV-explicit}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Projectivization Set TauCeti TauCeti.SmoothForm
open scoped ComplexConjugate ComplexOrder ContDiff LinearAlgebra.Projectivization
open scoped Manifold Matrix TauCeti.ComplexManifold Topology

namespace Papers.arxiv_2608_21053

/-! ### 1. Smooth Extension of Radial-Fiber Potentials -/

private def xiNormSq (ξ : Fin 2 → ℂ) : ℝ := ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2

/-- Positivity of `‖ξ 0‖^2 + ‖ξ 1‖^2` characterizes `ξ ≠ 0` on `Fin 2 → ℂ`. -/
theorem xiNormSq_pos_iff (ξ : Fin 2 → ℂ) : 0 < ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ↔ ξ ≠ 0 := by
  refine ⟨fun h h0 ↦ by subst h0; simp at h, fun h ↦ ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hj)
  fin_cases j <;> [exact add_pos_of_pos_of_nonneg hp (sq_nonneg _);
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hp]

private lemma contDiff_xiNormSq : ContDiff ℝ ∞ xiNormSq := by
  have hsq (j : Fin 2) : ContDiff ℝ ∞ (fun ξ : Fin 2 → ℂ ↦ ‖ξ j‖ ^ 2) := by
    have hc : ContDiff ℝ ∞ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).contDiff
    rw [show (fun ξ : Fin 2 → ℂ ↦ ‖ξ j‖ ^ 2) = fun ξ ↦ (ξ j).re ^ 2 + (ξ j).im ^ 2 from
      funext fun ξ ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]]
    exact ((Complex.reCLM.contDiff.comp hc).pow 2).add ((Complex.imCLM.contDiff.comp hc).pow 2)
  exact (hsq 0).add (hsq 1)

private lemma isCompact_xiNormSq_le (R : ℝ) : IsCompact {ξ : Fin 2 → ℂ | xiNormSq ξ ≤ R} := by
  refine (isCompact_closedBall (0 : Fin 2 → ℂ) (Real.sqrt (max R 0))).of_isClosed_subset
    (isClosed_Iic.preimage contDiff_xiNormSq.continuous) fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  refine fun j ↦ Real.le_sqrt_of_sq_le ((?_ : ‖ξ j‖ ^ 2 ≤ xiNormSq ξ).trans
    (hξ.trans (le_max_left R 0)))
  fin_cases j <;> dsimp [xiNormSq] <;> linarith [sq_nonneg ‖ξ 0‖, sq_nonneg ‖ξ 1‖]

private lemma exists_extendRadialFiberPotential (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w) (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c) :
    ∃ F : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ (ξ : Fin 2 → ℂ) (w : EllipticFiber), ξ ≠ 0 →
        F (hopfTrivMap (ξ, w)) = V (Real.log (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2)) w) ∧
      (∀ (x₀ : ℝ), (∀ x ≤ x₀, ∀ w, V x w = V x₀ w) → ∀ w : EllipticFiber,
        F (hopfTrivMap (0, w)) = V x₀ w) ∧
      (∀ (x₁ c : ℝ), (∀ x ≥ x₁, ∀ w, V x w = c) → ∀ p,
        p ∉ hopfProjPlane ⁻¹' ((affineChart (K := ℂ) 0).symm ''
          {ξ : Fin 2 → ℂ | ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ Real.exp x₁}) → F p = c) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hV_neg; obtain ⟨x₁, c, hx₁⟩ := hV_pos
  let g : (Fin 2 → ℂ) × EllipticFiber → ℝ := fun ⟨ξ, w⟩ ↦
    if xiNormSq ξ = 0 then V x₀ w else V (Real.log (xiNormSq ξ)) w
  have hg_smooth : ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ g := fun ⟨ξ, w⟩ ↦ by
    by_cases hξ : ξ = 0
    · subst hξ
      refine ((hV.comp ((contMDiff_const (c := x₀)).prodMk contMDiff_snd))
        (0, w)).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_Iio.preimage contDiff_xiNormSq.continuous).prod
        isOpen_univ).mem_nhds ⟨by simpa [xiNormSq] using Real.exp_pos x₀, mem_univ w⟩] with
        ⟨ζ, w'⟩ hζ
      dsimp only [g]; split_ifs with h0
      · rfl
      · exact hx₀ _ ((Real.log_lt_iff_lt_exp ((xiNormSq_pos_iff ζ).mpr fun hz ↦
          h0 (by simp [hz, xiNormSq]))).mpr hζ.1).le w'
    · have hpos := (xiNormSq_pos_iff ξ).mpr hξ
      have hlog := ((contDiffAt_id.log hpos.ne').comp ξ contDiff_xiNormSq.contDiffAt).contMDiffAt
      refine ((hV (Real.log (xiNormSq ξ), w)).comp (ξ, w)
        ((hlog.comp (ξ, w) contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_Ioi.preimage contDiff_xiNormSq.continuous).prod
        isOpen_univ).mem_nhds ⟨hpos, mem_univ w⟩] with ⟨ζ, w'⟩ hζ
      simp [g, ne_of_gt hζ.1]
  obtain ⟨F, hF_triv, hF_out⟩ := exists_extension_hopfTrivMap (isCompact_xiNormSq_le _) c
    hg_smooth fun ξ hξ w ↦ by
      have hgt : Real.exp x₁ < xiNormSq ξ := lt_of_not_ge hξ
      have hpos := lt_trans (Real.exp_pos x₁) hgt
      simp [g, hpos.ne', hx₁ _ ((Real.lt_log_iff_exp_lt hpos).mpr hgt).le w]
  refine ⟨F, fun ξ w hξ ↦ ?_, fun x₀' hx₀' w ↦ ?_, fun x₁' c' hx₁' p hp ↦ ?_⟩
  · rw [hF_triv]; dsimp only [g]; split_ifs with h0
    · exact False.elim (((xiNormSq_pos_iff ξ).mpr hξ).ne' h0)
    · rfl
  · simp only [hF_triv, g, show xiNormSq (0 : Fin 2 → ℂ) = 0 by simp [xiNormSq], ↓reduceIte]
    exact (hx₀ (min x₀ x₀') (min_le_left _ _) w).symm.trans (hx₀' _ (min_le_right _ _) w)
  · obtain rfl : c = c' := (hx₁ (max x₁ x₁') (le_max_left _ _) (ellipticProj 0)).symm.trans
      (hx₁' _ (le_max_right _ _) (ellipticProj 0))
    by_cases hp_triv : p ∈ Set.range hopfTrivMap
    · obtain ⟨⟨ξ, w⟩, rfl⟩ := hp_triv
      have hgt : Real.exp x₁' < xiNormSq ξ :=
        lt_of_not_ge fun hmem ↦ hp ⟨ξ, hmem, (hopfProjPlane_hopfTrivMap ξ w).symm⟩
      have hpos := lt_trans (Real.exp_pos x₁') hgt
      simp [hF_triv, g, hpos.ne', hx₁' _ ((Real.lt_log_iff_exp_lt hpos).mpr hgt).le w]
    · refine hF_out p fun ⟨ξ, _, hξp⟩ ↦ hp_triv ?_
      rw [range_hopfTrivMap, mem_preimage, ← hξp, affineChart_symm_apply,
        Projectivization.mk_mem_affineOpen_iff]; simp

/-- Smooth extension of a radial-fiber potential `V : ℝ → EllipticFiber → ℝ` to
`HopfThreefold`. -/
def extendRadialFiberPotential (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯ :=
  Classical.choose (exists_extendRadialFiberPotential V hV hV_neg hV_pos)

/-- Pointwise formula for `extendRadialFiberPotential` at `hopfTrivMap (ξ, w)` with `ξ ≠ 0`. -/
theorem extendRadialFiberPotential_apply_ne (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c) {ξ : Fin 2 → ℂ} (hξ : ξ ≠ 0)
    (w : EllipticFiber) :
    extendRadialFiberPotential V hV hV_neg hV_pos (hopfTrivMap (ξ, w)) =
      V (Real.log (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2)) w :=
  (Classical.choose_spec (exists_extendRadialFiberPotential V hV hV_neg hV_pos)).1 ξ w hξ

/-- Pointwise formula for `extendRadialFiberPotential` along the zero section `ξ = 0`. -/
theorem extendRadialFiberPotential_apply_zero (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c)
    {x₀ : ℝ} (hx₀ : ∀ x ≤ x₀, ∀ w, V x w = V x₀ w) (w : EllipticFiber) :
    extendRadialFiberPotential V hV hV_neg hV_pos (hopfTrivMap (0, w)) = V x₀ w :=
  (Classical.choose_spec (exists_extendRadialFiberPotential V hV hV_neg hV_pos)).2.1 x₀ hx₀ w

/-- `extendRadialFiberPotential` equals `c` outside `π⁻¹((affineChart 0).symm '' K₀)`. -/
theorem extendRadialFiberPotential_eq_const_of_not_mem (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c)
    {x₁ c : ℝ} (hx₁ : ∀ x ≥ x₁, ∀ w, V x w = c) {p : HopfThreefold}
    (hp : p ∉ hopfProjPlane ⁻¹' ((affineChart (K := ℂ) 0).symm ''
      {ξ : Fin 2 → ℂ | ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ Real.exp x₁})) :
    extendRadialFiberPotential V hV hV_neg hV_pos p = c :=
  (Classical.choose_spec (exists_extendRadialFiberPotential V hV hV_neg hV_pos)).2.2 x₁ c hx₁ p hp

/-- Eventual constancy of `extendRadialFiberPotential` outside `π⁻¹((affineChart 0).symm '' K₀)`. -/
theorem extendRadialFiberPotential_eventuallyEq_const (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w) (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c)
    {x₁ c : ℝ} (hx₁ : ∀ x ≥ x₁, ∀ w, V x w = c) {p : HopfThreefold}
    (hp : p ∉ hopfProjPlane ⁻¹' ((affineChart (K := ℂ) 0).symm ''
      {ξ : Fin 2 → ℂ | ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ Real.exp x₁})) :
    ∀ᶠ q in 𝓝 p, extendRadialFiberPotential V hV hV_neg hV_pos q = c := by
  filter_upwards [((((isCompact_xiNormSq_le (Real.exp x₁)).image
    (contMDiff_affineChart_symm_real 0 ∞).continuous).isClosed.preimage
      contMDiff_hopfProjPlane_real.continuous).isOpen_compl.mem_nhds hp)] with _ hq
  exact extendRadialFiberPotential_eq_const_of_not_mem V hV hV_neg hV_pos hx₁ hq

/-! ### 2. Affine-Fiber Coordinates and Explicit Pullback Identities -/

/-- Lift of the affine trivialization `ℂ² × ℂ → HopfThreefold`. -/
def trivLift (p : (Fin 2 → ℂ) × ℂ) : HopfThreefold := hopfTrivMap (p.1, ellipticProj p.2)

/-- Definitional formula for `trivLift`. -/
theorem trivLift_def (p : (Fin 2 → ℂ) × ℂ) :
    trivLift p = hopfTrivMap (p.1, ellipticProj p.2) := by rw [trivLift]

/-- Continuous `ℂ`-linear identification `(Fin 3 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) × ℂ`,
`z ↦ ((z 0, z 1), z 2)`. -/
def trivCoord : (Fin 3 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) × ℂ where
  toFun z := (fun j ↦ z j.castSucc, z 2); invFun p := ![p.1 0, p.1 1, p.2]
  left_inv z := by ext k; fin_cases k <;> rfl
  right_inv p := Prod.ext (funext fun j ↦ by fin_cases j <;> rfl) rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun j ↦ continuous_apply j.castSucc).prodMk (continuous_apply 2)
  continuous_invFun := continuous_pi fun k ↦ by fin_cases k <;> fun_prop

@[simp, grind =] theorem trivCoord_apply (z : Fin 3 → ℂ) :
    trivCoord z = (fun j : Fin 2 ↦ z j.castSucc, z 2) := by rw [trivCoord]; rfl

@[simp, grind =] theorem trivCoord_symm_apply (p : (Fin 2 → ℂ) × ℂ) :
    trivCoord.symm p = ![p.1 0, p.1 1, p.2] := by rw [trivCoord]; rfl

/-- Trivialization coordinate map `Fin 3 → ℂ → HopfThreefold`. -/
def trivCoordMap (z : Fin 3 → ℂ) : HopfThreefold := trivLift (trivCoord z)

/-- Definitional formula for `trivCoordMap`. -/
theorem trivCoordMap_def (z : Fin 3 → ℂ) :
    trivCoordMap z = trivLift (trivCoord z) := by rw [trivCoordMap]

/-- Holomorphic local diffeomorphism property of `trivLift`. -/
theorem isLocalDiffeomorph_trivLift :
    IsLocalDiffeomorph 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ trivLift := by
  let q : (Fin 2 → ℂ) × ℂ → (Fin 2 → ℂ) × EllipticFiber := Prod.map id ellipticProj
  have hq : IsLocalDiffeomorph 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, ℂ)) ∞ q := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ) ∞).isLocalDiffeomorph.prodMap
      isLocalDiffeomorph_ellipticProj
  exact fun p ↦ (hq p).comp (hg := isLocalDiffeomorph_hopfTrivMap (q p))

/-- Holomorphic local diffeomorphism property of `trivCoordMap`. -/
theorem isLocalDiffeomorph_trivCoordMap :
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ trivCoordMap :=
  let D : (Fin 3 → ℂ) ≃ₘ^∞⟮𝓘(ℂ, Fin 3 → ℂ), 𝓘(ℂ, (Fin 2 → ℂ) × ℂ)⟯ ((Fin 2 → ℂ) × ℂ) :=
    ⟨trivCoord.toEquiv, trivCoord.contDiff.contMDiff, trivCoord.symm.contDiff.contMDiff⟩
  fun z ↦ (D.isLocalDiffeomorph z).comp (hg := isLocalDiffeomorph_trivLift (D z))

/-- Real smoothness of `trivCoordMap`. -/
theorem contMDiff_trivCoordMap_real :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ trivCoordMap := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    isLocalDiffeomorph_trivCoordMap.contMDiff.restrictScalars ℝ

/-- Real smoothness of `z ↦ ‖z 0‖^2 + ‖z 1‖^2` on `Fin 3 → ℂ`. -/
theorem contDiff_baseNormSq : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) :=
  contDiff_xiNormSq.comp ((ContinuousLinearMap.pi fun j : Fin 2 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j.castSucc).contDiff)

private lemma diff_baseNormSq : Differentiable ℝ (fun z : Fin 3 → ℂ ↦ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) :=
  contDiff_baseNormSq.differentiable (by simp)

/-- Punctured affine-fiber open set `{z : Fin 3 → ℂ | ‖z 0‖² + ‖z 1‖² ≠ 0}`. -/
def puncturedBaseOpen : TopologicalSpace.Opens (Fin 3 → ℂ) :=
  ⟨{z : Fin 3 → ℂ | ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≠ 0}, isOpen_ne.preimage contDiff_baseNormSq.continuous⟩

/-- Full coordinate open set `⊤ : Opens (Fin 3 → ℂ)` for `ξ = 0` computations. -/
def fullBaseOpen : TopologicalSpace.Opens (Fin 3 → ℂ) := ⊤

@[simp, grind =] theorem fullBaseOpen_def :
    fullBaseOpen = (⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)) := by rw [fullBaseOpen]

theorem mem_fullBaseOpen (z : Fin 3 → ℂ) : z ∈ fullBaseOpen := by
  rw [fullBaseOpen_def]; trivial

@[simp, grind =] theorem mem_puncturedBaseOpen_iff (z : Fin 3 → ℂ) :
    z ∈ puncturedBaseOpen ↔ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≠ 0 := by rw [puncturedBaseOpen]; rfl

/-- Punctured affine-fiber coordinate chart `puncturedBaseOpen → HopfThreefold`. -/
def trivChartMap (z : puncturedBaseOpen) : HopfThreefold := trivCoordMap z.1

@[simp, grind =] theorem trivChartMap_apply (z : puncturedBaseOpen) :
    trivChartMap z = trivCoordMap z.1 := by rw [trivChartMap]

/-- Holomorphic local diffeomorphism property of `trivCoordMap` restricted to an open subset. -/
theorem isLocalDiffeomorph_trivCoordMap_open (U : TopologicalSpace.Opens (Fin 3 → ℂ)) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ (fun z : U ↦ trivCoordMap z.1) :=
  fun z ↦ (TauCeti.isLocalDiffeomorph_subtype_val z).comp
    (hg := isLocalDiffeomorph_trivCoordMap z.1)

/-- Holomorphic local diffeomorphism property of `trivChartMap`. -/
theorem isLocalDiffeomorph_trivChartMap :
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ trivChartMap :=
  isLocalDiffeomorph_trivCoordMap_open puncturedBaseOpen

/-- Real smoothness of `trivChartMap`. -/
theorem contMDiff_trivChartMap_real :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ trivChartMap := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    isLocalDiffeomorph_trivChartMap.contMDiff.restrictScalars ℝ

/-- Smooth logarithmic radial coordinate `x = log (‖z 0‖² + ‖z 1‖²)` on `puncturedBaseOpen`. -/
def logRadialCoord : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), puncturedBaseOpen; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Real.log (‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2), fun z ↦
    ((contDiffAt_id.log ((mem_puncturedBaseOpen_iff z.1).mp z.2)).comp z.1
      contDiff_baseNormSq.contDiffAt).contMDiffAt.comp z (contMDiff_subtype_val z)⟩

@[simp, grind =] theorem logRadialCoord_apply (z : puncturedBaseOpen) :
    logRadialCoord z = Real.log (‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2) := by rw [logRadialCoord]; rfl

/-- Smooth weight `μ(x) = e^x / (1 + e^x)` on `puncturedBaseOpen`. -/
def muChartFun : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), puncturedBaseOpen; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ muCoord (logRadialCoord z), by
    rw [show (fun z : puncturedBaseOpen ↦ muCoord (logRadialCoord z)) =
      (fun s ↦ Real.exp s / (1 + Real.exp s)) ∘ logRadialCoord from
        funext fun z ↦ muCoord_def (logRadialCoord z)]
    exact (Real.contDiff_exp.div (contDiff_const.add Real.contDiff_exp)
      fun _ ↦ by positivity).contMDiff.comp logRadialCoord.contMDiff⟩

@[simp, grind =] theorem muChartFun_apply (z : puncturedBaseOpen) :
    muChartFun z = muCoord (logRadialCoord z) := by rw [muChartFun]; rfl

/-- Smooth fiber coordinate `w = z 2` on `puncturedBaseOpen`. -/
def fiberCoord : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), puncturedBaseOpen; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun z ↦ z.1 2, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).contDiff
    |>.contMDiff.comp contMDiff_subtype_val⟩

/-- Smooth conjugate fiber coordinate `\bar w = conj (z 2)` on `puncturedBaseOpen`. -/
def fiberConjCoord : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), puncturedBaseOpen; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun z ↦ conj (z.1 2), (Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2)).contDiff.contMDiff.comp
      contMDiff_subtype_val⟩

@[simp, grind =] theorem fiberCoord_apply (z : puncturedBaseOpen) :
    fiberCoord z = z.1 2 := by rw [fiberCoord]; rfl

@[simp, grind =] theorem fiberConjCoord_apply (z : puncturedBaseOpen) :
    fiberConjCoord z = conj (z.1 2) := by rw [fiberConjCoord]; rfl

private def trivConeMap (z : Fin 3 → ℂ) : PuncturedNormed (Fin 3 → ℂ) :=
  ⟨Complex.exp (z 2) • Fin.cons (1 : ℂ) (fun j : Fin 2 ↦ z j.castSucc),
    smul_ne_zero (Complex.exp_ne_zero (z 2)) fun h0 ↦ by simpa using congrFun h0 0⟩

private lemma contMDiff_trivConeMap :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ trivConeMap := fun z ↦ by
  have hcd : ContDiff ℂ ∞ (fun z : Fin 3 → ℂ ↦
      Complex.exp (z 2) • Fin.cons (1 : ℂ) (fun j : Fin 2 ↦ z j.castSucc)) :=
    (Complex.contDiff_exp.comp (contDiff_apply ℂ _ 2)).smul <| contDiff_pi.mpr fun k ↦ by
      fin_cases k <;>
        [exact contDiff_const; exact contDiff_apply ℂ _ 0; exact contDiff_apply ℂ _ 1]
  rw [contMDiffAt_iff_target, show ⇑(extChartAt 𝓘(ℂ, Fin 3 → ℂ) (trivConeMap z)) =
    (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) from
      funext fun y ↦ by simp [extChartAt, PuncturedNormed.chartAt_apply]]
  exact ⟨(hcd.continuous.subtype_mk _).continuousAt, hcd.contDiffAt.contMDiffAt⟩

/-- Pullback of `uCone` along `trivCoordMap` on an open subset `U ⊆ Fin 3 → ℂ`. -/
def uPullFun (U : TopologicalSpace.Opens (Fin 3 → ℂ)) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ 2 * (z.1 2).re + Real.log (1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2), by
    have h1 : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ 2 * (z 2).re) :=
      contDiff_const.mul (Complex.reCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).contDiff)
    have hlog : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ Real.log (1 + (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))) :=
      (contDiff_const.add contDiff_baseNormSq).log fun z ↦ by positivity
    have hsum : ContDiff ℝ ∞
        (fun z : Fin 3 → ℂ ↦ 2 * (z 2).re + Real.log (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by
      simpa only [add_assoc] using h1.add hlog
    exact hsum.contMDiff.comp contMDiff_subtype_val⟩

/-- Evaluation formula for `uPullFun`. -/
@[simp, grind =] theorem uPullFun_apply (U : TopologicalSpace.Opens (Fin 3 → ℂ)) (z : U) :
    uPullFun U z = 2 * (z.1 2).re + Real.log (1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2) := by
  rw [uPullFun]; rfl

private lemma uCone_trivConeMap (z : Fin 3 → ℂ) :
    uCone (trivConeMap z) = 2 * (z 2).re + Real.log (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
  rw [uCone_apply, trivConeMap, euclideanNormSq_def, Fin.sum_univ_three]
  have h1 : (Fin.cons (1 : ℂ) (fun j : Fin 2 ↦ z j.castSucc) : Fin 3 → ℂ) 1 = z 0 := rfl
  have h2 : (Fin.cons (1 : ℂ) (fun j : Fin 2 ↦ z j.castSucc) : Fin 3 → ℂ) 2 = z 1 := rfl
  simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, h1, h2, mul_one, norm_mul,
    Complex.norm_exp, mul_pow]
  rw [show Real.exp (z 2).re ^ 2 + Real.exp (z 2).re ^ 2 * ‖z 0‖ ^ 2 +
      Real.exp (z 2).re ^ 2 * ‖z 1‖ ^ 2 =
      Real.exp (z 2).re ^ 2 * (1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) by ring,
    Real.log_mul (by positivity) (by positivity), ← Real.exp_nat_mul, Real.log_exp]; simp

private lemma mpullback_congr {E M E' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
    {k : ℕ} {f g : M → M'} (hfg : f = g) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g) (σ : SmoothForm 𝓘(ℝ, E') M' ℝ k) :
    SmoothForm.mpullback f hf σ = SmoothForm.mpullback g hg σ := by subst hfg; rfl

private lemma mpullback_trivMap_eq_trivConeMap {k : ℕ} (U : TopologicalSpace.Opens (Fin 3 → ℂ))
    (σ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold ℝ k) :
    SmoothForm.mpullback (fun z : U ↦ trivCoordMap z.1)
        (contMDiff_trivCoordMap_real.comp contMDiff_subtype_val) σ =
      SmoothForm.mpullback (fun z : U ↦ trivConeMap z.1)
        (by
          simpa only [Function.comp_def, modelWithCornersSelf_restrictScalars] using
            (contMDiff_trivConeMap.comp contMDiff_subtype_val).restrictScalars ℝ)
        (SmoothForm.mpullback hopfProjMap contMDiff_hopfProjMap_real σ) := by
  symm
  rw [SmoothForm.mpullback_mpullback]
  exact mpullback_congr (funext fun z ↦ by
    rw [trivCoordMap_def, trivLift_def, trivCoord_apply, hopfTrivMap_apply]; rfl) _ _ σ

/-- Pullback of `α` along `z ↦ trivCoordMap z.1` on an open subset `U ⊆ Fin 3 → ℂ`. -/
theorem mpullback_trivMap_α (U : TopologicalSpace.Opens (Fin 3 → ℂ)) :
    SmoothForm.mpullback (fun z : U ↦ trivCoordMap z.1)
        (contMDiff_trivCoordMap_real.comp contMDiff_subtype_val) α =
      realIDelDelBar (Fin 3 → ℂ) (uPullFun U) := by
  have hc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ (fun z : U ↦ trivConeMap z.1) :=
    contMDiff_trivConeMap.comp contMDiff_subtype_val
  rw [mpullback_trivMap_eq_trivConeMap U α, mpullback_hopfProjMap_α, αCone_def,
    TauCeti.mpullback_realIDelDelBar hc]
  exact congrArg (realIDelDelBar (Fin 3 → ℂ)) (ContMDiffMap.ext fun z ↦ uCone_trivConeMap z.1)

private lemma mpullback_trivMap_β (U : TopologicalSpace.Opens (Fin 3 → ℂ)) :
    SmoothForm.mpullback (fun z : U ↦ trivCoordMap z.1)
        (contMDiff_trivCoordMap_real.comp contMDiff_subtype_val) β =
      SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction (uPullFun U)))
        (realHalfDC (Fin 3 → ℂ) (uPullFun U)) := by
  have hc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ (fun z : U ↦ trivConeMap z.1) :=
    contMDiff_trivConeMap.comp contMDiff_subtype_val
  have hcR : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun z : U ↦ trivConeMap z.1) := by
    simpa only [modelWithCornersSelf_restrictScalars] using hc.restrictScalars ℝ
  have hof : SmoothForm.mpullback (fun z : U ↦ trivConeMap z.1) hcR
      (SmoothForm.ofFunction uCone) = SmoothForm.ofFunction (uPullFun U) := by
    ext z v; rw [Subsingleton.elim v 0, SmoothForm.mpullback_apply,
      Subsingleton.elim (fun i : Fin 0 ↦ _) 0,
      congrFun (SmoothForm.ofFunction_apply_zero uCone) _,
      congrFun (SmoothForm.ofFunction_apply_zero (uPullFun U)) z]
    exact uCone_trivConeMap z.1
  have hdu : SmoothForm.mpullback (fun z : U ↦ trivConeMap z.1) hcR
      (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction uCone)) =
      mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction (uPullFun U)) := by
    rw [← SmoothForm.mextDerivₗ_mpullback, hof]
  have hdc : SmoothForm.mpullback (fun z : U ↦ trivConeMap z.1) hcR
      (realHalfDC (Fin 3 → ℂ) uCone) = realHalfDC (Fin 3 → ℂ) (uPullFun U) :=
    (TauCeti.mpullback_realHalfDC hc uCone).trans
      (congrArg (realHalfDC (Fin 3 → ℂ)) (ContMDiffMap.ext fun z ↦ uCone_trivConeMap z.1))
  rw [mpullback_trivMap_eq_trivConeMap U β, mpullback_hopfProjMap_β]
  refine (mpullback_congr rfl _ hcR βCone).trans ?_
  rw [βCone_def]
  exact (SmoothForm.mpullback_wedge (fun z : U ↦ trivConeMap z.1) hcR
    (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction uCone))
    (realHalfDC (Fin 3 → ℂ) uCone)).trans (by rw [hdu, hdc])

private lemma hermMat_funSMulₗ {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (g : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) (σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) :
    hermMat (SmoothForm.funSMulₗ g σ) z = (g z : ℂ) • hermMat σ z := by
  have hev (u v : Fin n → ℂ) : (SmoothForm.funSMulₗ g σ).eval₂ z u v = g z * σ.eval₂ z u v := by
    let uT : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := u; let vT : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := v
    change (SmoothForm.funSMulₗ g σ).eval₂ z uT vT = g z * σ.eval₂ z uT vT
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
    change (SmoothForm.funSMulₗ g σ : RoughForm 𝓘(ℝ, Fin n → ℂ) U ℝ 2) z ![uT, vT] = _
    rw [SmoothForm.coe_funSMulₗ]; rfl
  ext a b; rw [Matrix.smul_apply, smul_eq_mul, hermMat_apply, hermMat_apply,
    hev (stdReVec a) (stdImVec b), hev (stdReVec a) (stdReVec b), Complex.ofReal_mul,
    Complex.ofReal_mul]; ring

private lemma hermMat_wedge_mextDeriv_realHalfDC {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) (z : U) (a b : Fin n) :
    hermMat (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 0 (SmoothForm.ofFunction φ))
        (realHalfDC (Fin n → ℂ) φ)) z a b =
      2 * wirtDelBar (fun u ↦ (extZero (F := ℝ) (φ : U → ℝ) u : ℂ)) z.1 a *
        wirtDel (fun u ↦ (extZero (F := ℝ) (φ : U → ℝ) u : ℂ)) z.1 b := by
  have hmd := φ.contMDiff.mdifferentiableAt (by simp) (x := z)
  have hdiff := (contDiffAt_extZero_of_contMDiffAt (φ.contMDiff z)).differentiableAt (by simp)
  have hev (u v : Fin n → ℂ) : (SmoothForm.wedge
      (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 0 (SmoothForm.ofFunction φ)) (realHalfDC (Fin n → ℂ) φ)).eval₂
      z u v = (2⁻¹ : ℝ) * (fderiv ℝ (extZero (F := ℝ) (φ : U → ℝ)) z.1 (Complex.I • u) *
          fderiv ℝ (extZero (F := ℝ) (φ : U → ℝ)) z.1 v -
        fderiv ℝ (extZero (F := ℝ) (φ : U → ℝ)) z.1 u *
          fderiv ℝ (extZero (F := ℝ) (φ : U → ℝ)) z.1 (Complex.I • v)) := by
    let uT : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := u; let vT : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := v
    change (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 0 (SmoothForm.ofFunction φ))
      (realHalfDC (Fin n → ℂ) φ)).eval₂ z uT vT = _
    have huJ : SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z uT =
        (Complex.I • u : Fin n → ℂ) := SmoothAlmostComplexStructure.ofComplexManifold_apply z u
    have hvJ : SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U z vT =
        (Complex.I • v : Fin n → ℂ) := SmoothAlmostComplexStructure.ofComplexManifold_apply z v
    rw [SmoothForm.eval₂_wedge_one_one, mextDerivₗ_zero_apply, mextDerivₗ_zero_apply,
      SmoothForm.ofFunction_apply_zero, realHalfDC_apply, realHalfDC_apply, huJ, hvJ,
      mvfderiv_eq_fderiv_extZero hmd, mvfderiv_eq_fderiv_extZero hmd,
      mvfderiv_eq_fderiv_extZero hmd, mvfderiv_eq_fderiv_extZero hmd]; ring
  rw [hermMat_apply, hev (stdReVec a) (stdImVec b), hev (stdReVec a) (stdReVec b),
    I_smul_stdReVec, I_smul_stdImVec, map_neg, wirtDelBar_def, wirtDel_def]
  simp_rw [fderiv_ofReal_apply hdiff, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma wirtDelBar_ofReal_eq_conj_wirtDel {n : ℕ} {φ : (Fin n → ℂ) → ℝ}
    {z : Fin n → ℂ} (hφ : DifferentiableAt ℝ φ z) (a : Fin n) :
    wirtDelBar (fun u ↦ (φ u : ℂ)) z a = conj (wirtDel (fun u ↦ (φ u : ℂ)) z a) := by
  simp only [wirtDelBar_def, wirtDel_def, fderiv_ofReal_apply hφ, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private lemma wirtDel_coord3 (j : Fin 3) (w : Fin 3 → ℂ) (b : Fin 3) :
    wirtDel (fun u : Fin 3 → ℂ ↦ u j) w b = if j = b then 1 else 0 := by
  let p : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  rw [wirtDel_def, show (fun u : Fin 3 → ℂ ↦ u j) = p from rfl, p.fderiv]
  simp only [p, ContinuousLinearMap.proj_apply, stdReVec_apply, stdImVec_apply]
  split_ifs with h <;> [(subst h; simp [smul_eq_mul]; ring); simp]

private lemma wirtDel_conj_coord3 (j : Fin 3) (w : Fin 3 → ℂ) (b : Fin 3) :
    wirtDel (fun u : Fin 3 → ℂ ↦ conj (u j)) w b = 0 := by
  let q : (Fin 3 → ℂ) →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j)
  rw [wirtDel_def, show (fun u : Fin 3 → ℂ ↦ conj (u j)) = q from rfl, q.fderiv]
  simp only [q, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, stdReVec_apply, stdImVec_apply]
  split_ifs with h <;> [(subst h; simp [smul_eq_mul]); simp]

private lemma wirtDelBar_conj_coord3 (j : Fin 3) (w : Fin 3 → ℂ) (a : Fin 3) :
    wirtDelBar (fun u : Fin 3 → ℂ ↦ conj (u j)) w a = if j = a then 1 else 0 := by
  let q : (Fin 3 → ℂ) →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j)
  rw [wirtDelBar_def, show (fun u : Fin 3 → ℂ ↦ conj (u j)) = q from rfl, q.fderiv]
  simp only [q, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, stdReVec_apply, stdImVec_apply]
  split_ifs with h <;> [(subst h; simp [smul_eq_mul]; ring); simp]

private lemma wirtDel_baseNormSq (u : Fin 3 → ℂ) (b : Fin 3) :
    wirtDel (fun y : Fin 3 → ℂ ↦ ((‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 : ℝ) : ℂ)) u b =
      if b = 2 then 0 else conj (u b) := by
  have hd1 (j : Fin 3) : DifferentiableAt ℝ (fun y : Fin 3 → ℂ ↦ y j) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt
  have hd2 (j : Fin 3) : DifferentiableAt ℝ (fun y : Fin 3 → ℂ ↦ conj (y j)) u :=
    Complex.conjCLE.differentiableAt.comp u (hd1 j)
  rw [show (fun y : Fin 3 → ℂ ↦ ((‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 : ℝ) : ℂ)) =
      fun y ↦ y 0 * conj (y 0) + y 1 * conj (y 1) from
      funext fun y ↦ by simp [← Complex.normSq_eq_norm_sq, Complex.mul_conj],
    wirtDel_add (f := fun y ↦ y 0 * conj (y 0)) (g := fun y ↦ y 1 * conj (y 1))
      ((hd1 0).mul (hd2 0)) ((hd1 1).mul (hd2 1)), wirtDel_mul (hd1 0) (hd2 0),
    wirtDel_mul (hd1 1) (hd2 1), wirtDel_coord3, wirtDel_conj_coord3, wirtDel_coord3,
    wirtDel_conj_coord3]
  fin_cases b <;> simp

private lemma wirtDel_logBaseShift (c : ℝ) {z : Fin 3 → ℂ} (hc : 0 < c + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)
    (b : Fin 3) :
    wirtDel (fun y : Fin 3 → ℂ ↦ (Real.log (c + ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) : ℂ)) z b =
      if b = 2 then 0 else ((c + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * conj (z b) := by
  have hdn : DifferentiableAt ℝ (fun y : Fin 3 → ℂ ↦ c + (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)) z :=
    (differentiableAt_const c).add diff_baseNormSq.differentiableAt
  have hdc : DifferentiableAt ℝ (fun y : Fin 3 → ℂ ↦ ((‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z diff_baseNormSq.differentiableAt
  have heq1 : (fun y : Fin 3 → ℂ ↦ (Real.log (c + ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) : ℂ)) =
      fun y ↦ (Real.log (c + (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)) : ℂ) :=
    funext fun y ↦ by rw [add_assoc]
  have heq2 : (fun y : Fin 3 → ℂ ↦ ((c + (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) : ℝ) : ℂ)) =
      fun y ↦ (c : ℂ) + ((‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 : ℝ) : ℂ) :=
    funext fun y ↦ by rw [Complex.ofReal_add]
  rw [heq1, TauCeti.wirtDel_ofReal_log hdn (by simpa [add_assoc] using hc) b, heq2,
    wirtDel_add (differentiableAt_const (c : ℂ)) hdc b, wirtDel_const, zero_add,
    wirtDel_baseNormSq]
  fin_cases b <;> simp [add_assoc]

/-- Wirtinger `∂` derivative of `logRadialCoord` on `puncturedBaseOpen`. -/
theorem wirtDel_logRadialCoord (z : puncturedBaseOpen) (b : Fin 3) :
    wirtDel (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ)) z.1 b =
      if b = 2 then 0 else ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * conj (z.1 b) := by
  have hpos : 0 < 0 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 := by
    rw [zero_add]
    exact lt_of_le_of_ne (by positivity) ((mem_puncturedBaseOpen_iff z.1).mp z.2).symm
  have hev : (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ)) =ᶠ[𝓝 z.1]
      fun u ↦ (Real.log (0 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) : ℂ) := by
    filter_upwards [puncturedBaseOpen.isOpen.mem_nhds z.2] with y hy
    rw [extZero_of_mem _ hy, logRadialCoord_apply, zero_add]
  rw [wirtDel_congr_of_eventuallyEq hev b, wirtDel_logBaseShift 0 hpos b, zero_add]

/-- Wirtinger `∂̄` derivative of `logRadialCoord` on `puncturedBaseOpen`. -/
theorem wirtDelBar_logRadialCoord (z : puncturedBaseOpen) (a : Fin 3) :
    wirtDelBar (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
        z.1 a =
      if a = 2 then 0 else ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * z.1 a := by
  have hdiff := (contDiffAt_extZero_of_contMDiffAt (logRadialCoord.contMDiff z)).differentiableAt
    (by simp)
  rw [wirtDelBar_ofReal_eq_conj_wirtDel hdiff a, wirtDel_logRadialCoord]; fin_cases a <;> simp

private lemma wirtDelBar_ofReal_inv {n : ℕ} {g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℝ g z) (hne : g z ≠ 0) (a : Fin n) :
    wirtDelBar (fun u ↦ (g u : ℂ)⁻¹) z a =
      -((g z : ℂ) ^ 2)⁻¹ * wirtDelBar (fun u ↦ (g u : ℂ)) z a := by
  have hinv := ((hasDerivAt_inv (Complex.ofReal_ne_zero.mpr hne)).hasFDerivAt.restrictScalars ℝ
    |>.comp z (Complex.ofRealCLM.differentiableAt.comp z hg).hasFDerivAt).fderiv
  have heq (v : Fin n → ℂ) : fderiv ℝ (fun u ↦ (g u : ℂ)⁻¹) z v =
      -((g z : ℂ) ^ 2)⁻¹ * fderiv ℝ (fun u ↦ (g u : ℂ)) z v := by
    have hd := congrArg (fun L ↦ L v) hinv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul] at hd
    linear_combination hd
  simp only [wirtDelBar_def, heq, smul_eq_mul]; ring

/-- Wirtinger `∂` derivative of `uPullFun` on `U ⊆ Fin 3 → ℂ`. -/
theorem wirtDel_uPullFun (U : TopologicalSpace.Opens (Fin 3 → ℂ)) (z : U) (b : Fin 3) :
    wirtDel (fun u ↦ (extZero (F := ℝ) (uPullFun U : U → ℝ) u : ℂ)) z.1 b =
      if b = 2 then 1 else ((1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * conj (z.1 b) := by
  let L : (Fin 3 → ℂ) →L[ℝ] ℝ :=
    (2 : ℝ) • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 2))
  have hg : DifferentiableAt ℝ (fun y : Fin 3 → ℂ ↦ 1 + (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)) z.1 :=
    (differentiableAt_const (1 : ℝ)).add diff_baseNormSq.differentiableAt
  have hpos : 0 < 1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 := by positivity
  have hw1 : wirtDel (fun y : Fin 3 → ℂ ↦ (L y : ℂ)) z.1 b = if b = 2 then 1 else 0 := by
    rw [wirtDel_def]; simp_rw [fderiv_ofReal_apply L.differentiableAt]; rw [L.fderiv]
    fin_cases b <;> simp [L, smul_eq_mul]
  have hev : (fun u ↦ (extZero (F := ℝ) (uPullFun U : U → ℝ) u : ℂ)) =ᶠ[𝓝 z.1]
      fun u : Fin 3 → ℂ ↦ (L u : ℂ) + (Real.log (1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) : ℂ) := by
    filter_upwards [U.isOpen.mem_nhds z.2] with y hy
    rw [extZero_of_mem _ hy, uPullFun_apply, Complex.ofReal_add]
    congr 1
  have hLc : DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ (L u : ℂ)) z.1 :=
    Complex.ofRealCLM.differentiableAt.comp z.1 L.differentiableAt
  have hlogc : DifferentiableAt ℝ
      (fun u : Fin 3 → ℂ ↦ (Real.log (1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) : ℂ)) z.1 :=
    Complex.ofRealCLM.differentiableAt.comp z.1 <|
      (by simpa [add_assoc] using hg.log (by simpa [add_assoc] using hpos.ne') :
        DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ Real.log (1 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)) z.1)
  rw [wirtDel_congr_of_eventuallyEq hev b, wirtDel_add hLc hlogc b, hw1,
    wirtDel_logBaseShift 1 hpos b]
  fin_cases b <;> simp

private lemma hermMat_realIDelDelBar_of_logForm {U : TopologicalSpace.Opens (Fin 3 → ℂ)}
    (φ : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ) (k : ℂ) (z : U)
    (hne : c + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 ≠ 0)
    (hw : ∀ᶠ u in 𝓝 z.1, ∀ b : Fin 3,
      wirtDel (fun y ↦ (extZero (F := ℝ) (φ : U → ℝ) y : ℂ)) u b =
        if b = 2 then k else ((c + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * conj (u b))
    (a b : Fin 3) :
    let d : ℂ := ((c + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)
    hermMat (realIDelDelBar (Fin 3 → ℂ) φ) z a b = if a = 2 ∨ b = 2 then 0
      else 2 * (d⁻¹ * (if a = b then 1 else 0) - d⁻¹ ^ 2 * z.1 a * conj (z.1 b)) := by
  rw [hermMat_realIDelDelBar]
  let g : (Fin 3 → ℂ) → ℝ := fun u ↦ c + (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)
  have hev : (fun u ↦ wirtDel (fun y ↦ (extZero (F := ℝ) (φ : U → ℝ) y : ℂ)) u b) =ᶠ[𝓝 z.1]
      fun u ↦ if b = 2 then k else (g u : ℂ)⁻¹ * conj (u b) :=
    hw.mono fun u hu ↦ by simpa [g, add_assoc] using hu b
  rw [wirtDelBar_congr_of_eventuallyEq hev a]
  by_cases hb : b = 2
  · subst hb; simp
  · simp only [hb, ↓reduceIte]
    have hg : DifferentiableAt ℝ g z.1 :=
      (differentiableAt_const c).add diff_baseNormSq.differentiableAt
    have hg_ne : g z.1 ≠ 0 := by simpa [g, add_assoc] using hne
    have hgc : DifferentiableAt ℝ (fun u ↦ ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ) : ℂ)) z.1 :=
      Complex.ofRealCLM.differentiableAt.comp z.1 diff_baseNormSq.differentiableAt
    have hgw : wirtDelBar (fun u ↦ (g u : ℂ)) z.1 a = if a = 2 then 0 else z.1 a := by
      have heq : (fun u ↦ (g u : ℂ)) = fun u ↦ (c : ℂ) + ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ) : ℂ) :=
        funext fun u ↦ by dsimp only [g]; rw [Complex.ofReal_add]
      rw [heq, wirtDelBar_add (differentiableAt_const (c : ℂ)) hgc a, wirtDelBar_const, zero_add,
        wirtDelBar_ofReal_eq_conj_wirtDel diff_baseNormSq.differentiableAt a, wirtDel_baseNormSq]
      fin_cases a <;> simp
    have hinv_d : DifferentiableAt ℝ (fun u ↦ (g u : ℂ)⁻¹) z.1 :=
      (Complex.ofRealCLM.differentiableAt.comp z.1 hg).inv (Complex.ofReal_ne_zero.mpr hg_ne)
    have hconj_d : DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ conj (u b)) z.1 :=
      Complex.conjCLE.differentiableAt.comp z.1
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) b).differentiableAt
    rw [wirtDelBar_mul hinv_d hconj_d a, wirtDelBar_ofReal_inv hg hg_ne a, hgw,
      wirtDelBar_conj_coord3]
    by_cases ha : a = 2
    · subst ha; simp [hb]
    · by_cases hab : a = b
      · subst hab; dsimp only [g]; rw [← add_assoc]; simp only [ha, or_self, ↓reduceIte, inv_pow]
        ring
      · dsimp only [g]; rw [← add_assoc]
        simp only [ha, hab, Ne.symm hab, or_self, ↓reduceIte, inv_pow]; ring

private lemma hermMat_realIDelDelBar_logRadialCoord (z : puncturedBaseOpen) (a b : Fin 3) :
    hermMat (realIDelDelBar (Fin 3 → ℂ) logRadialCoord) z a b = if a = 2 ∨ b = 2 then 0
      else 2 * (((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * (if a = b then 1 else 0) -
        (((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ * z.1 a * conj (z.1 b)) := by
  simpa only [zero_add, inv_pow] using hermMat_realIDelDelBar_of_logForm logRadialCoord 0 0 z
    (by simpa using (mem_puncturedBaseOpen_iff z.1).mp z.2)
    (by filter_upwards [puncturedBaseOpen.isOpen.mem_nhds z.2] with u hu c
        simpa using wirtDel_logRadialCoord ⟨u, hu⟩ c) a b

private lemma hermMat_wedge_logRadialCoord (z : puncturedBaseOpen) (a b : Fin 3) :
    hermMat (SmoothForm.wedge
        (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction logRadialCoord))
        (realHalfDC (Fin 3 → ℂ) logRadialCoord)) z a b =
      if a = 2 ∨ b = 2 then 0
      else 2 * (((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ * z.1 a * conj (z.1 b) := by
  rw [hermMat_wedge_mextDeriv_realHalfDC, wirtDelBar_logRadialCoord, wirtDel_logRadialCoord]
  by_cases ha : a = 2 <;> [simp [ha];
    by_cases hb : b = 2 <;> [simp [hb];
      (simp only [ha, hb, or_self, ↓reduceIte]; rw [← inv_pow]; ring)]]

/-- Explicit Hermitian matrix of `dd^c (uPullFun U)` on `U ⊆ Fin 3 → ℂ`. -/
theorem hermMat_realIDelDelBar_uPullFun_explicit (U : TopologicalSpace.Opens (Fin 3 → ℂ))
    (z : U) (a b : Fin 3) :
    let d : ℂ := ((1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)
    hermMat (realIDelDelBar (Fin 3 → ℂ) (uPullFun U)) z a b = if a = 2 ∨ b = 2 then 0
      else 2 * (d⁻¹ * (if a = b then 1 else 0) - d⁻¹ ^ 2 * z.1 a * conj (z.1 b)) :=
  hermMat_realIDelDelBar_of_logForm (uPullFun U) 1 1 z
    (by positivity : 0 < 1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2).ne'
    (by filter_upwards [U.isOpen.mem_nhds z.2] with u hu c
        exact wirtDel_uPullFun U ⟨u, hu⟩ c) a b

private lemma inv_one_add_normSq_eq (z : puncturedBaseOpen) :
    ((1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)⁻¹ =
      (muCoord (logRadialCoord z) : ℂ) * ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
  have hpos : 0 < ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 :=
    lt_of_le_of_ne (by positivity) ((mem_puncturedBaseOpen_iff z.1).mp z.2).symm
  have hμr : muCoord (logRadialCoord z) =
      (‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2) / (1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2) := by
    rw [muCoord_def, logRadialCoord_apply, Real.exp_log hpos, add_assoc]
  have hr_ne := hpos.ne'; have h1r_pos : 0 < 1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 := by positivity
  exact_mod_cast (show (1 + ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2)⁻¹ =
      muCoord (logRadialCoord z) * (‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2)⁻¹ by rw [hμr]; field_simp)

private lemma invariant_funSMulₗ {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    (g : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U)) :
    SmoothTwoForm.Invariant (SmoothForm.funSMulₗ g σ)
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U) := by
  rw [SmoothTwoForm.invariant_iff]; intro z u v
  have hev (a b : TangentSpace 𝓘(ℝ, Fin n → ℂ) z) :
      (SmoothForm.funSMulₗ g σ).eval₂ z a b = g z * σ.eval₂ z a b := by
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
    change (SmoothForm.funSMulₗ g σ : RoughForm 𝓘(ℝ, Fin n → ℂ) U ℝ 2) z ![a, b] = _
    rw [SmoothForm.coe_funSMulₗ]; rfl
  rw [hev, hev, (SmoothTwoForm.invariant_iff.mp hσ) z u v]

private lemma invariant_wedge_mextDeriv_realHalfDC {U : TopologicalSpace.Opens (Fin 3 → ℂ)}
    (φ : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm.Invariant
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction φ))
        (realHalfDC (Fin 3 → ℂ) φ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) U) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) U
  have hJ (z : U) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) : J z (J z v) = -v :=
    J.apply_apply z v
  have hev (z : U) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) :
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction φ))
        (realHalfDC (Fin 3 → ℂ) φ)).eval₂ z u v =
        (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) φ z (J z u) * mvfderiv 𝓘(ℝ, Fin 3 → ℂ) φ z v -
          mvfderiv 𝓘(ℝ, Fin 3 → ℂ) φ z u * mvfderiv 𝓘(ℝ, Fin 3 → ℂ) φ z (J z v)) := by
    rw [SmoothForm.eval₂_wedge_one_one, mextDerivₗ_zero_apply, mextDerivₗ_zero_apply,
      SmoothForm.ofFunction_apply_zero, realHalfDC_apply, realHalfDC_apply]; ring
  refine SmoothTwoForm.invariant_iff.mpr fun z u v ↦ ?_
  rw [hev, hev, hJ z u, hJ z v, map_neg, map_neg]; ring

private lemma mpullback_trivChartMap_eq (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) :
    SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real σ =
      SmoothForm.mpullback (fun z : puncturedBaseOpen ↦ trivCoordMap z.1)
        (contMDiff_trivCoordMap_real.comp contMDiff_subtype_val) σ := by
  ext z v; simp only [SmoothForm.coe_mpullback, TauCeti.mpullback_apply]; rfl

/-- Explicit logarithmic radial formula `\eqref{eq:alpha-x}` for `α = π^* ω_FS` on `ξ ≠ 0`. -/
theorem mpullback_trivChartMap_α :
    SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real α =
      SmoothForm.funSMulₗ muChartFun (realIDelDelBar (Fin 3 → ℂ) logRadialCoord) +
        SmoothForm.funSMulₗ (muChartFun * (1 - muChartFun))
          (SmoothForm.wedge
            (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction logRadialCoord))
            (realHalfDC (Fin 3 → ℂ) logRadialCoord)) := by
  rw [(mpullback_trivChartMap_eq α).trans (mpullback_trivMap_α puncturedBaseOpen)]
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  let uE : Fin 3 → ℂ := u; let vE : Fin 3 → ℂ := v
  refine eval₂_eq_of_hermMat_eq (invariant_realIDelDelBar (uPullFun puncturedBaseOpen))
    (SmoothTwoForm.Invariant.add
      (invariant_funSMulₗ muChartFun (invariant_realIDelDelBar logRadialCoord))
      (invariant_funSMulₗ (muChartFun * (1 - muChartFun))
        (invariant_wedge_mextDeriv_realHalfDC logRadialCoord))) ?_ uE vE
  rw [hermMat_add, hermMat_funSMulₗ, hermMat_funSMulₗ]; ext a b
  rw [hermMat_realIDelDelBar_uPullFun_explicit, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hermMat_realIDelDelBar_logRadialCoord,
    hermMat_wedge_logRadialCoord]
  by_cases ha : a = 2
  · simp [ha]
  · by_cases hb : b = 2
    · simp [hb]
    · simp only [ha, hb, or_self, ↓reduceIte, muChartFun_apply, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_sub, ContMDiffMap.coe_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      rw [inv_one_add_normSq_eq z, ← inv_pow]
      by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> ring

/-! ### 2C. Explicit Hermitian Matrix Entries for `ω₀ + dd^c V` -/

/-- Hermitian matrix of the pullback of `β` along `trivCoordMap` on `U`. -/
theorem hermMat_mpullback_trivMap_β (U : TopologicalSpace.Opens (Fin 3 → ℂ))
    (z : U) (a b : Fin 3) :
    hermMat (SmoothForm.mpullback (fun y : U ↦ trivCoordMap y.1)
        (contMDiff_trivCoordMap_real.comp contMDiff_subtype_val) β) z a b =
      2 * conj (wirtDel (fun u ↦ (extZero (F := ℝ) (uPullFun U : U → ℝ) u : ℂ)) z.1 a) *
        wirtDel (fun u ↦ (extZero (F := ℝ) (uPullFun U : U → ℝ) u : ℂ)) z.1 b := by
  have hdiff : DifferentiableAt ℝ (extZero (F := ℝ) (uPullFun U : U → ℝ)) z.1 :=
    (@contDiffAt_extZero_of_contMDiffAt 3 ℝ _ _ U ∞ (uPullFun U) z
      ((uPullFun U).contMDiff z)).differentiableAt (by simp)
  rw [mpullback_trivMap_β U, hermMat_wedge_mextDeriv_realHalfDC,
    wirtDelBar_ofReal_eq_conj_wirtDel hdiff a]

/-- Hermitian matrix of the pullback of `α` along `trivChartMap` on `puncturedBaseOpen`. -/
theorem hermMat_mpullback_trivChartMap_α (z : puncturedBaseOpen) (a b : Fin 3) :
    let μ := muCoord (logRadialCoord z); let r2 : ℂ := ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)
    hermMat (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real α) z a b =
      if a = 2 ∨ b = 2 then 0 else 2 * (μ : ℂ) * r2⁻¹ * (if a = b then 1 else 0) -
        2 * (μ : ℂ) ^ 2 * r2⁻¹ ^ 2 * z.1 a * conj (z.1 b) := by
  rw [mpullback_trivChartMap_eq α, mpullback_trivMap_α, hermMat_realIDelDelBar_uPullFun_explicit]
  by_cases ha : a = 2
  · simp only [ha, true_or, ↓reduceIte]
  · by_cases hb : b = 2
    · simp only [hb, or_true, ↓reduceIte]
    · rw [inv_one_add_normSq_eq z]
      by_cases hab : a = b <;> simp only [ha, hb, hab, or_self, ↓reduceIte] <;> ring

private lemma deriv_prod_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℂ → E} {x : ℝ} {w : ℂ} (hF : DifferentiableAt ℝ F (x, w)) :
    deriv (fun s ↦ F (s, w)) x = fderiv ℝ F (x, w) (1, 0) := by
  rw [← fderiv_apply_one_eq_deriv, show (fun s ↦ F (s, w)) = F ∘ (·, w) from rfl,
    (hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const w x))).fderiv]; rfl

private lemma fderiv_prod_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℂ → E} {x : ℝ} {w : ℂ} (hF : DifferentiableAt ℝ F (x, w)) (d : ℂ) :
    fderiv ℝ (fun t : ℂ ↦ F (x, t)) w d = fderiv ℝ F (x, w) (0, d) := by
  rw [show (fun t : ℂ ↦ F (x, t)) = F ∘ Prod.mk x from rfl,
    (hF.hasFDerivAt.comp w ((hasFDerivAt_const x w).prodMk (hasFDerivAt_id w))).fderiv]; rfl

private lemma fderiv_comp_prod_coord2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℂ → E} {f : (Fin 3 → ℂ) → ℝ} {u : Fin 3 → ℂ}
    (hF : DifferentiableAt ℝ F (f u, u 2)) (hf : DifferentiableAt ℝ f u) (v : Fin 3 → ℂ) :
    fderiv ℝ (fun y ↦ F (f y, y 2)) u v = fderiv ℝ f u v • deriv (fun s ↦ F (s, u 2)) (f u) +
      fderiv ℝ (fun t : ℂ ↦ F (f u, t)) (u 2) (v 2) := by
  let p2 : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 2
  have happ := congrArg (fun L ↦ L v)
    (hF.hasFDerivAt.comp u (hf.hasFDerivAt.prodMk p2.hasFDerivAt)).fderiv
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    p2, ContinuousLinearMap.proj_apply] at happ
  rw [happ, show (fderiv ℝ f u v, v 2) = fderiv ℝ f u v • ((1 : ℝ), (0 : ℂ)) + (0, v 2) by
    ext <;> simp, map_add, map_smul, deriv_prod_fst hF, fderiv_prod_snd hF]

private def logBaseNormSq (u : Fin 3 → ℂ) : ℝ := Real.log (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)

private lemma diff_logBaseNormSq {u : Fin 3 → ℂ} (hu : u ∈ puncturedBaseOpen) :
    DifferentiableAt ℝ logBaseNormSq u :=
  (Real.differentiableAt_log hu).comp u diff_baseNormSq.differentiableAt

private lemma fderiv_logBaseNormSq_coord2 {u v : Fin 3 → ℂ} (hu : u ∈ puncturedBaseOpen)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) : fderiv ℝ logBaseNormSq u v = 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hfd : HasFDerivAt logBaseNormSq (fderiv ℝ logBaseNormSq u) (u + (0 : ℝ) • v) := by
    simpa using (diff_logBaseNormSq hu).hasFDerivAt
  exact ((hfd.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp [logBaseNormSq, hv0, hv1])).unique (hasDerivAt_const 0 (logBaseNormSq u))

/-- Smoothness of the lifted radial-fiber potential `(x, w₀) ↦ V x (ellipticProj w₀)` on `ℝ × ℂ`. -/
theorem contDiff_liftPotential (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ V p.1 (ellipticProj p.2)) :=
  contMDiff_iff_contDiff.mp <| hV.comp <|
    (ContinuousLinearMap.fst ℝ ℝ ℂ).contDiff.contMDiff.prodMk
      ((isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff.comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ).contDiff.contMDiff)

/-- Smoothness of the lifted vertical derivative `(x, w₀) ↦ fiberDel (V x) (ellipticProj w₀)`
on `ℝ × ℂ`. -/
theorem contDiff_liftFiberDel (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ fiberDel (V p.1) (ellipticProj p.2)) := by
  have hd (d : ℂ) := ((contDiff_liftPotential V hV).fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const (c := (0, d)))
  have heq (p : ℝ × ℂ) : fiberDel (V p.1) (ellipticProj p.2) =
      (2⁻¹ : ℂ) * ((fderiv ℝ (fun q : ℝ × ℂ ↦ V q.1 (ellipticProj q.2)) p (0, 1) : ℂ) -
        Complex.I *
          (fderiv ℝ (fun q : ℝ × ℂ ↦ V q.1 (ellipticProj q.2)) p (0, Complex.I) : ℂ)) := by
    have hG := ((contDiff_liftPotential V hV).differentiable (by simp)) p
    rw [fiberDel_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj,
      fderiv_prod_snd hG 1, fderiv_prod_snd hG Complex.I]
  simp_rw [heq]
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (hd 1)).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hd Complex.I))))

private lemma contDiff_liftDerivX (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ deriv (fun s ↦ V s (ellipticProj p.2)) p.1) := by
  have hG := contDiff_liftPotential V hV
  rw [show (fun p : ℝ × ℂ ↦ deriv (fun s ↦ V s (ellipticProj p.2)) p.1) =
      fun p : ℝ × ℂ ↦ fderiv ℝ (fun q : ℝ × ℂ ↦ V q.1 (ellipticProj q.2)) p (1, 0) from
    funext fun p ↦ deriv_prod_fst ((hG.differentiable (by simp)) p)]
  exact (hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- Conjugation symmetry `∂_x (V_w) = conj (∂_x (V_{\bar w}))` for real `V`. -/
theorem deriv_fiberDel_eq_conj (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (x : ℝ) (w : EllipticFiber) :
    deriv (fun s ↦ fiberDel (V s) w) x = conj (deriv (fun s ↦ fiberDelBar (V s) w) x) := by
  induction w using Quotient.inductionOn with | h w₀ =>
  have hconj (p : ℝ × ℂ) :
      fiberDelBar (V p.1) (ellipticProj p.2) = conj (fiberDel (V p.1) (ellipticProj p.2)) := by
    rw [fiberDelBar_def, fiberDel_def]
    simp only [map_mul, map_inv₀, map_sub, Complex.conj_ofNat, Complex.conj_ofReal,
      Complex.conj_I]; ring
  have hcd : ContDiff ℝ ∞ (fun s ↦ fiberDelBar (V s) (ellipticProj w₀)) := by
    rw [show (fun s ↦ fiberDelBar (V s) (ellipticProj w₀)) =
        Complex.conjCLE ∘ (fun s ↦ fiberDel (V s) (ellipticProj w₀)) from
      funext fun s ↦ hconj (s, w₀)]
    exact Complex.conjCLE.contDiff.comp ((contDiff_liftFiberDel V hV).comp
      (contDiff_id.prodMk contDiff_const))
  have hd := (hcd.differentiable (by simp) x).hasDerivAt
  rw [show (fun s ↦ fiberDel (V s) (ellipticProj w₀)) =
      Complex.conjCLE ∘ (fun s ↦ fiberDelBar (V s) (ellipticProj w₀)) from
    funext fun s ↦ by rw [Function.comp_apply, Complex.conjCLE_apply, hconj (s, w₀),
      Complex.conj_conj], (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hd).deriv]; rfl

private lemma wirtSign_comp_logBaseNormSq {H : ℝ × ℂ → ℂ} {z : puncturedBaseOpen}
    (hH : DifferentiableAt ℝ H (logRadialCoord z, z.1 2)) (s : ℝ) (k : Fin 3) :
    (2⁻¹ : ℂ) * (fderiv ℝ (fun u ↦ H (logBaseNormSq u, u 2)) z.1 (stdReVec k) +
        (s : ℂ) * Complex.I * fderiv ℝ (fun u ↦ H (logBaseNormSq u, u 2)) z.1 (stdImVec k)) =
      if k = 2 then (2⁻¹ : ℂ) * (fderiv ℝ (fun t : ℂ ↦ H (logRadialCoord z, t)) (z.1 2) 1 +
          (s : ℂ) * Complex.I * fderiv ℝ (fun t : ℂ ↦ H (logRadialCoord z, t)) (z.1 2) Complex.I)
      else deriv (fun r : ℝ ↦ H (r, z.1 2)) (logRadialCoord z) * ((2⁻¹ : ℂ) *
        (fderiv ℝ (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
            z.1 (stdReVec k) + (s : ℂ) * Complex.I *
          fderiv ℝ (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
            z.1 (stdImVec k))) := by
  have hx_diff := diff_logBaseNormSq z.2
  have hev : (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ)) =ᶠ[𝓝 z.1]
      fun u ↦ (logBaseNormSq u : ℂ) := by
    filter_upwards [puncturedBaseOpen.isOpen.mem_nhds z.2] with u hu
    rw [extZero_of_mem _ hu, logRadialCoord_apply]; rfl
  rw [hev.fderiv_eq, fderiv_ofReal_apply hx_diff, fderiv_ofReal_apply hx_diff,
    fderiv_comp_prod_coord2 hH hx_diff, fderiv_comp_prod_coord2 hH hx_diff]
  by_cases hk : k = 2
  · subst hk; simp [fderiv_logBaseNormSq_coord2 z.2 (v := stdReVec 2) (by simp) (by simp),
      fderiv_logBaseNormSq_coord2 z.2 (v := stdImVec 2) (by simp) (by simp),
      logRadialCoord_apply, logBaseNormSq]
  · simp only [hk, ↓reduceIte, show (stdReVec k) 2 = 0 by simp [Ne.symm hk],
      show (stdImVec k) 2 = 0 by simp [Ne.symm hk], map_zero, add_zero, Complex.real_smul,
      logRadialCoord_apply, logBaseNormSq]; ring

private lemma wirtDel_comp_logBaseNormSq {H : ℝ × ℂ → ℂ} {z : puncturedBaseOpen}
    (hH : DifferentiableAt ℝ H (logRadialCoord z, z.1 2)) (b : Fin 3) :
    wirtDel (fun u ↦ H (logBaseNormSq u, u 2)) z.1 b =
      if b = 2 then (2⁻¹ : ℂ) * (fderiv ℝ (fun t : ℂ ↦ H (logRadialCoord z, t)) (z.1 2) 1 -
          Complex.I * fderiv ℝ (fun t : ℂ ↦ H (logRadialCoord z, t)) (z.1 2) Complex.I)
      else deriv (fun s : ℝ ↦ H (s, z.1 2)) (logRadialCoord z) *
        wirtDel (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
          z.1 b := by
  have h := wirtSign_comp_logBaseNormSq hH (-1) b
  simp only [wirtDel_def, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one] at h ⊢
  by_cases hb : b = 2 <;> simp only [hb, ↓reduceIte] at h ⊢ <;> linear_combination h

private lemma wirtDelBar_comp_logBaseNormSq {H : ℝ × ℂ → ℂ} {z : puncturedBaseOpen}
    (hH : DifferentiableAt ℝ H (logRadialCoord z, z.1 2)) (a : Fin 3) :
    wirtDelBar (fun u ↦ H (logBaseNormSq u, u 2)) z.1 a =
      if a = 2 then (2⁻¹ : ℂ) * (fderiv ℝ (fun t : ℂ ↦ H (logRadialCoord z, t)) (z.1 2) 1 +
          Complex.I * fderiv ℝ (fun t : ℂ ↦ H (logRadialCoord z, t)) (z.1 2) Complex.I)
      else deriv (fun s : ℝ ↦ H (s, z.1 2)) (logRadialCoord z) *
        wirtDelBar (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
          z.1 a := by
  simpa only [wirtDelBar_def, smul_eq_mul, Complex.ofReal_one, one_mul] using
    wirtSign_comp_logBaseNormSq hH 1 a

/-- Wirtinger `∂̄_w` of `fiberDel (V x)` equals `fiberLaplacian (V x)` in the fiber variable. -/
theorem wirtDelBar_fiberDel_coord2 (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (x : ℝ) (w₀ : ℂ) :
    (2⁻¹ : ℂ) * (fderiv ℝ (fun t : ℂ ↦ fiberDel (V x) (ellipticProj t)) w₀ 1 +
        Complex.I * fderiv ℝ (fun t : ℂ ↦ fiberDel (V x) (ellipticProj t)) w₀ Complex.I) =
      (fiberLaplacian (V x) (ellipticProj w₀) : ℂ) := by
  let Gx : ℂ → ℝ := fun t ↦ V x (ellipticProj t)
  have hGx := (contDiff_liftPotential V hV).comp ((contDiff_const (c := x)).prodMk contDiff_id)
  let A : ℂ → ℝ := fun t ↦ fderiv ℝ Gx t 1; let B : ℂ → ℝ := fun t ↦ fderiv ℝ Gx t Complex.I
  have hA : DifferentiableAt ℝ A w₀ := ((hGx.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const (c := (1 : ℂ)))).differentiable (by simp) w₀
  have hB : DifferentiableAt ℝ B w₀ := ((hGx.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const (c := Complex.I))).differentiable (by simp) w₀
  have hsym : fderiv ℝ A w₀ Complex.I = fderiv ℝ B w₀ 1 := by
    have h2 (u v : ℂ) : fderiv ℝ (fun t ↦ fderiv ℝ Gx t v) w₀ u = fderiv ℝ (fderiv ℝ Gx) w₀ u v :=
      congrArg (fun M ↦ M u) ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w₀
        ((hGx.fderiv_right (m := ∞) le_rfl).differentiable (by simp) _).hasFDerivAt).fderiv
    rw [h2 Complex.I 1, h2 1 Complex.I]; exact (hGx.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hfdL (d : ℂ) : fderiv ℝ (fun t : ℂ ↦ fiberDel (V x) (ellipticProj t)) w₀ d =
      (2⁻¹ : ℂ) * ((fderiv ℝ A w₀ d : ℂ) - Complex.I * (fderiv ℝ B w₀ d : ℂ)) := by
    have heq : (fun t : ℂ ↦ fiberDel (V x) (ellipticProj t)) =
        fun t ↦ (2⁻¹ : ℂ) • ((A t : ℂ) - Complex.I • (B t : ℂ)) := funext fun t ↦ by
      simp [fiberDel_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj, A, B, Gx]
    have hD : HasFDerivAt (fun t : ℂ ↦ (2⁻¹ : ℂ) • ((A t : ℂ) - Complex.I • (B t : ℂ)))
        ((2⁻¹ : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ A w₀) -
          Complex.I • Complex.ofRealCLM.comp (fderiv ℝ B w₀))) w₀ :=
      ((Complex.ofRealCLM.hasFDerivAt.comp w₀ hA.hasFDerivAt).sub
        ((Complex.ofRealCLM.hasFDerivAt.comp w₀ hB.hasFDerivAt).const_smul Complex.I)).const_smul
          (2⁻¹ : ℂ)
    rw [heq, hD.fderiv]; simp [smul_eq_mul]
  rw [hfdL 1, hfdL Complex.I, fiberLaplacian_ellipticProj, hsym]
  change (2⁻¹ : ℂ) * ((2⁻¹ : ℂ) * ((fderiv ℝ A w₀ 1 : ℂ) - Complex.I * (fderiv ℝ B w₀ 1 : ℂ)) +
      Complex.I * ((2⁻¹ : ℂ) * ((fderiv ℝ B w₀ 1 : ℂ) -
        Complex.I * (fderiv ℝ B w₀ Complex.I : ℂ)))) =
    (4⁻¹ * (fderiv ℝ A w₀ 1 + fderiv ℝ B w₀ Complex.I) : ℝ)
  apply Complex.ext <;> simp; ring

section
variable (V : ℝ → EllipticFiber → ℝ)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
  (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
  (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c)

/-- Pullback of `extendRadialFiberPotential V` along `trivCoordMap` on an open set `U`. -/
def vPullChart (U : TopologicalSpace.Opens (Fin 3 → ℂ)) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯ :=
  (extendRadialFiberPotential V hV hV_neg hV_pos).comp
    ⟨fun z : U ↦ trivCoordMap z.1, contMDiff_trivCoordMap_real.comp contMDiff_subtype_val⟩

/-- Definitional formula for `vPullChart`. -/
theorem vPullChart_def (U : TopologicalSpace.Opens (Fin 3 → ℂ)) :
    vPullChart V hV hV_neg hV_pos U =
      (extendRadialFiberPotential V hV hV_neg hV_pos).comp
        ⟨fun z : U ↦ trivCoordMap z.1, contMDiff_trivCoordMap_real.comp contMDiff_subtype_val⟩ := by
  rw [vPullChart]

@[simp, grind =] theorem vPullChart_apply (U : TopologicalSpace.Opens (Fin 3 → ℂ)) (z : U) :
    vPullChart V hV hV_neg hV_pos U z =
      extendRadialFiberPotential V hV hV_neg hV_pos (trivCoordMap z.1) := by
  rw [vPullChart]; rfl

private lemma wirtDel_vPullChart (z : puncturedBaseOpen) (b : Fin 3) :
    wirtDel (fun u ↦ (extZero (F := ℝ)
        (vPullChart V hV hV_neg hV_pos puncturedBaseOpen : puncturedBaseOpen → ℝ) u : ℂ))
        z.1 b =
      if b = 2 then fiberDel (V (logRadialCoord z)) (ellipticProj (z.1 2))
      else ((deriv (fun s ↦ V s (ellipticProj (z.1 2))) (logRadialCoord z) : ℝ) : ℂ) *
        wirtDel (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
          z.1 b := by
  let H : ℝ × ℂ → ℂ := fun p ↦ (V p.1 (ellipticProj p.2) : ℂ)
  have hH : DifferentiableAt ℝ H (logRadialCoord z, z.1 2) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_liftPotential V hV)).differentiable (by simp) _
  have hev : (fun u ↦ (extZero (F := ℝ) (vPullChart V hV hV_neg hV_pos puncturedBaseOpen :
      puncturedBaseOpen → ℝ) u : ℂ)) =ᶠ[𝓝 z.1] fun u ↦ H (logBaseNormSq u, u 2) := by
    filter_upwards [puncturedBaseOpen.isOpen.mem_nhds z.2] with u hu
    rw [extZero_of_mem _ hu]
    exact congrArg Complex.ofReal (extendRadialFiberPotential_apply_ne V hV hV_neg hV_pos
      (fun h0 ↦ (mem_puncturedBaseOpen_iff u).mp hu (by
        have h00 : u 0 = 0 := congrFun h0 0; have h01 : u 1 = 0 := congrFun h0 1
        simp [h00, h01])) _)
  rw [wirtDel_congr_of_eventuallyEq hev b, wirtDel_comp_logBaseNormSq hH b]
  by_cases hb : b = 2
  · subst hb
    have hGx := ((contDiff_liftPotential V hV).comp
      ((contDiff_const (c := logRadialCoord z)).prodMk contDiff_id)).differentiable (by simp)
      (z.1 2)
    have hd (d : ℂ) : fderiv ℝ (fun t : ℂ ↦ H (logRadialCoord z, t)) (z.1 2) d =
        (fderiv ℝ (fun t : ℂ ↦ V (logRadialCoord z) (ellipticProj t)) (z.1 2) d : ℂ) := by
      simpa [H, Function.comp_def] using congrArg (fun L ↦ L d)
        (Complex.ofRealCLM.hasFDerivAt.comp (z.1 2) hGx.hasFDerivAt).fderiv
    simp only [↓reduceIte, hd, fiberDel_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj]
  · have hVx :=
      (contDiff_liftPotential V hV).comp (contDiff_id.prodMk (contDiff_const (c := z.1 2)))
    have hdx : deriv (fun s : ℝ ↦ H (s, z.1 2)) (logRadialCoord z) =
        ((deriv (fun s ↦ V s (ellipticProj (z.1 2))) (logRadialCoord z) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _
        ((hVx.differentiable (by simp) _).hasDerivAt)).deriv
    simp only [hb, ↓reduceIte, hdx]

private lemma hermMat_realIDelDelBar_vPullChart_base (z : puncturedBaseOpen) {a b : Fin 3}
    (ha : a ≠ 2) (hb : b ≠ 2) :
    let x := logRadialCoord z; let w := ellipticProj (z.1 2)
    hermMat (realIDelDelBar (Fin 3 → ℂ) (vPullChart V hV hV_neg hV_pos puncturedBaseOpen))
        z a b =
      ((deriv (fun s ↦ V s w) x : ℝ) : ℂ) *
          hermMat (realIDelDelBar (Fin 3 → ℂ) logRadialCoord) z a b +
        ((deriv (fun s ↦ deriv (fun r ↦ V r w) s) x : ℝ) : ℂ) *
          hermMat (SmoothForm.wedge
            (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction logRadialCoord))
            (realHalfDC (Fin 3 → ℂ) logRadialCoord)) z a b := by
  dsimp only; let x := logRadialCoord z; let w := ellipticProj (z.1 2)
  have hFx_d : DifferentiableAt ℝ
      (fun p : ℝ × ℂ ↦ ((deriv (fun s ↦ V s (ellipticProj p.2)) p.1 : ℝ) : ℂ)) (x, z.1 2) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_liftDerivX V hV)).differentiable (by simp) _
  have h1d : DifferentiableAt ℝ
      (fun u ↦ ((deriv (fun s ↦ V s (ellipticProj (u 2))) (logBaseNormSq u) : ℝ) : ℂ)) z.1 :=
    hFx_d.comp z.1 ((diff_logBaseNormSq z.2).prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 2).differentiableAt)
  have h2d : DifferentiableAt ℝ (fun u ↦ wirtDel (fun y ↦
      (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) y : ℂ)) u b) z.1 :=
    (contDiffAt_wirtDel (Complex.ofRealCLM.contDiff.contDiffAt.comp z.1
      ((contDiffAt_extZero_of_contMDiffAt (logRadialCoord.contMDiff z)).of_le
        (show (2 : ℕ∞ω) ≤ ∞ by simp))) b).differentiableAt one_ne_zero
  have hFx_wirt : wirtDelBar
      (fun u ↦ ((deriv (fun s ↦ V s (ellipticProj (u 2))) (logBaseNormSq u) : ℝ) : ℂ)) z.1 a =
      ((deriv (fun s ↦ deriv (fun r ↦ V r w) s) x : ℝ) : ℂ) *
        wirtDelBar (fun y ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) y : ℂ))
          z.1 a := by
    rw [wirtDelBar_comp_logBaseNormSq hFx_d a]; simp only [ha, ↓reduceIte]
    have hVx := (contDiff_liftDerivX V hV).comp (contDiff_id.prodMk (contDiff_const (c := z.1 2)))
    have hcdx : deriv (fun s ↦ ((deriv (fun s ↦ V s (ellipticProj (z.1 2))) s : ℝ) : ℂ)) x =
        ((deriv (fun s ↦ deriv (fun r ↦ V r w) s) x : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hVx.differentiable (by simp) x).hasDerivAt)).deriv
    rw [← hcdx]
  have hev : (fun u ↦ wirtDel (fun y ↦ (extZero (F := ℝ) (vPullChart V hV hV_neg hV_pos
      puncturedBaseOpen : puncturedBaseOpen → ℝ) y : ℂ)) u b) =ᶠ[𝓝 z.1]
      fun u ↦ ((deriv (fun s ↦ V s (ellipticProj (u 2))) (logBaseNormSq u) : ℝ) : ℂ) *
        wirtDel (fun y ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) y : ℂ))
          u b := by
    filter_upwards [puncturedBaseOpen.isOpen.mem_nhds z.2] with u hu
    have hwu := wirtDel_vPullChart V hV hV_neg hV_pos ⟨u, hu⟩ b
    simp only [hb, ↓reduceIte] at hwu; exact hwu
  rw [hermMat_realIDelDelBar, wirtDelBar_congr_of_eventuallyEq hev a,
    wirtDelBar_mul h1d h2d a, hFx_wirt, hermMat_realIDelDelBar logRadialCoord z a b,
    hermMat_wedge_mextDeriv_realHalfDC, wirtDelBar_ofReal_eq_conj_wirtDel
      ((contDiffAt_extZero_of_contMDiffAt (logRadialCoord.contMDiff z)).differentiableAt
        (by simp))]
  dsimp only [logBaseNormSq, x, w]; rw [← logRadialCoord_apply z]; ring

private lemma hermMat_realIDelDelBar_vPullChart (z : puncturedBaseOpen) (a b : Fin 3) :
    let x := logRadialCoord z; let w := ellipticProj (z.1 2)
    let r2 : ℂ := ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)
    hermMat (realIDelDelBar (Fin 3 → ℂ) (vPullChart V hV hV_neg hV_pos puncturedBaseOpen))
        z a b =
      if a = 2 ∧ b = 2 then (2 * fiberLaplacian (V x) w : ℂ)
      else if b = 2 then 2 * conj (deriv (fun s ↦ fiberDelBar (V s) w) x) * r2⁻¹ * z.1 a
      else if a = 2 then 2 * deriv (fun s ↦ fiberDelBar (V s) w) x * r2⁻¹ * conj (z.1 b)
      else ((deriv (fun s ↦ V s w) x : ℝ) : ℂ) *
          hermMat (realIDelDelBar (Fin 3 → ℂ) logRadialCoord) z a b +
        ((deriv (fun s ↦ deriv (fun r ↦ V r w) s) x : ℝ) : ℂ) *
          hermMat (SmoothForm.wedge
            (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction logRadialCoord))
            (realHalfDC (Fin 3 → ℂ) logRadialCoord)) z a b := by
  dsimp only; let x := logRadialCoord z; let w := ellipticProj (z.1 2)
  let r2 : ℂ := ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)
  have hb2 (c : Fin 3) :
      hermMat (realIDelDelBar (Fin 3 → ℂ) (vPullChart V hV hV_neg hV_pos puncturedBaseOpen))
          z c 2 =
        if c = 2 then (2 * fiberLaplacian (V x) w : ℂ)
        else 2 * conj (deriv (fun s ↦ fiberDelBar (V s) w) x) * r2⁻¹ * z.1 c := by
    let Fd : ℝ × ℂ → ℂ := fun p ↦ fiberDel (V p.1) (ellipticProj p.2)
    have hFd := (contDiff_liftFiberDel V hV).differentiable (by simp) (x, z.1 2)
    have hev : (fun u ↦ wirtDel (fun y ↦ (extZero (F := ℝ)
        (vPullChart V hV hV_neg hV_pos puncturedBaseOpen : puncturedBaseOpen → ℝ) y : ℂ))
          u 2) =ᶠ[𝓝 z.1] fun u ↦ Fd (logBaseNormSq u, u 2) := by
      filter_upwards [puncturedBaseOpen.isOpen.mem_nhds z.2] with u hu
      simpa [Fd, logRadialCoord_apply, logBaseNormSq] using
        wirtDel_vPullChart V hV hV_neg hV_pos ⟨u, hu⟩ 2
    rw [hermMat_realIDelDelBar, wirtDelBar_congr_of_eventuallyEq hev c,
      wirtDelBar_comp_logBaseNormSq hFd c]
    by_cases hc : c = 2
    · subst hc; simp only [↓reduceIte, wirtDelBar_fiberDel_coord2 V hV _ (z.1 2)]; rfl
    · simp only [hc, ↓reduceIte, wirtDelBar_logRadialCoord z c]
      dsimp only [Fd, w, x, r2]; rw [deriv_fiberDel_eq_conj V hV]; ring
  by_cases hb : b = 2
  · subst hb; rw [hb2 a]; dsimp only [x, w, r2]
    by_cases ha : a = 2 <;> simp only [ha, and_true, ↓reduceIte]
  · by_cases ha : a = 2
    · subst ha
      have hH := hermMat_isHermitian (invariant_realIDelDelBar
        (vPullChart V hV hV_neg hV_pos puncturedBaseOpen)) z
      have h2b : hermMat (realIDelDelBar (Fin 3 → ℂ)
            (vPullChart V hV hV_neg hV_pos puncturedBaseOpen)) z 2 b =
          conj (hermMat (realIDelDelBar (Fin 3 → ℂ)
            (vPullChart V hV hV_neg hV_pos puncturedBaseOpen)) z b 2) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 2) b).symm
      rw [h2b, hb2 b]; dsimp only [r2]
      simp only [hb, and_false, ↓reduceIte, map_mul, map_inv₀, Complex.conj_ofReal,
        Complex.conj_ofNat, Complex.conj_conj]; ring
    · simp only [ha, hb, and_false, ↓reduceIte]
      exact hermMat_realIDelDelBar_vPullChart_base V hV hV_neg hV_pos z ha hb

/-- Explicit Hermitian matrix entries for `ω₀ + dd^c V` on `puncturedBaseOpen`. -/
theorem hermMat_mpullback_trivChartMap_perturbedForm_entries (z : puncturedBaseOpen)
    (a b : Fin 3) :
    let V_ext := extendRadialFiberPotential V hV hV_neg hV_pos
    let x := logRadialCoord z; let μ := muCoord x; let w := ellipticProj (z.1 2)
    let r2 : ℂ := ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)
    let A : ℂ := ((μ + deriv (fun s ↦ V s w) x : ℝ) : ℂ)
    let B : ℂ :=
      ((deriv (fun s ↦ deriv (fun r ↦ V r w) s) x - deriv (fun s ↦ V s w) x : ℝ) : ℂ)
    let C : ℂ := (μ : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x
    let D : ℂ := ((1 + fiberLaplacian (V x) w : ℝ) : ℂ)
    hermMat (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real
        (ω₀.perturbedForm V_ext)) z a b =
      if a = 2 ∧ b = 2 then 2 * D
      else if b = 2 then 2 * conj C * r2⁻¹ * z.1 a
      else if a = 2 then 2 * C * r2⁻¹ * conj (z.1 b)
      else 2 * (A * r2⁻¹ * (if a = b then 1 else 0) + B * r2⁻¹ ^ 2 * z.1 a * conj (z.1 b)) := by
  dsimp only; have h1r2_eq := inv_one_add_normSq_eq z
  rw [show SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real
        (ω₀.perturbedForm (extendRadialFiberPotential V hV hV_neg hV_pos)) =
      SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real α +
        SmoothForm.mpullback (fun z : puncturedBaseOpen ↦ trivCoordMap z.1)
          (contMDiff_trivCoordMap_real.comp contMDiff_subtype_val) β +
        realIDelDelBar (Fin 3 → ℂ) (vPullChart V hV hV_neg hV_pos puncturedBaseOpen) from by
      rw [SmoothTwoForm.perturbedForm_def, ω₀_def, map_add, map_add, mpullback_trivChartMap_eq β,
        TauCeti.mpullback_realIDelDelBar isLocalDiffeomorph_trivChartMap.contMDiff]; rfl,
    hermMat_add, hermMat_add, Matrix.add_apply, Matrix.add_apply, hermMat_mpullback_trivMap_β,
    wirtDel_uPullFun, wirtDel_uPullFun, hermMat_realIDelDelBar_vPullChart,
    hermMat_mpullback_trivChartMap_α, hermMat_realIDelDelBar_logRadialCoord,
    hermMat_wedge_logRadialCoord]
  by_cases ha : a = 2 <;> by_cases hb : b = 2
  · simp only [ha, hb, and_self, or_self, ↓reduceIte, map_one, Complex.ofReal_add,
      Complex.ofReal_one]; ring
  · simp only [ha, hb, and_false, true_or, ↓reduceIte, map_one]; rw [h1r2_eq]; ring
  · simp only [ha, hb, false_and, or_true, ↓reduceIte]; rw [h1r2_eq]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj, map_add]; ring
  · simp only [ha, hb, and_false, or_self, ↓reduceIte]; rw [h1r2_eq]
    simp only [map_mul, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_conj, ← inv_pow,
      Complex.ofReal_add, Complex.ofReal_sub]
    by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> ring

end

end Papers.arxiv_2608_21053

end
