module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.BlockStability
public import Papers.arxiv_2604_21770.Comparison
public import Papers.arxiv_2604_21770.Extended4DDefs
public import Papers.arxiv_2604_21770.Extended4DEpochs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Four-Dimensional Extended FLRW System: 2D-vs-4D Invariance and 4D Witness

Main module for the four-dimensional baryon-and-radiation cosmological extension remarked across
Section 3 of Halder et al. (`arXiv:2604.21770v2`), lines 538–540, 655, 715, 776, 857, and 928.
Re-exports `Extended4DDefs` (4D observables, regularized vector fields `vf4D_A`–`vf4D_F`, and
continuity of `qReg4D_E`/`qReg4D_F`) and `Extended4DEpochs` (4D FLRW chain-rule derivations and
radiation-to-baryon instability across Models A–F) alongside `BlockStability` and `Comparison`,
and proves the exact 2D-vs-4D invariance and 4D FLRW joint non-vacuity witness theorems:

* **Exact 2D-vs-4D invariance of accelerating scaling attractors**:
  `eq_zero_slice_of_vf4D_eq_zero`, `isLocallyAsymptoticallyStable_of_vf4D_slice`,
  `isLocallyAsymptoticallyStable_vf4D_of_slice`, `IsAcceleratingScalingAttractor4D`, and
  `acceleratingScalingAttractor4D_iff_2d` for all six models.
* **4D FLRW joint non-vacuity witness**: `flrw_nonvacuity_4d`.

## Main declarations

* `eq_zero_slice_of_vf4D_eq_zero`, `isLocallyAsymptoticallyStable_of_vf4D_slice`,
  `isLocallyAsymptoticallyStable_vf4D_of_slice`
* `IsAcceleratingScalingAttractor4D`, `acceleratingScalingAttractor4D_iff_2d`, `flrw_nonvacuity_4d`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3 baryon+radiation remarks (lines 538–540, 655, 715, 776, 857, 928).

## Formalization notes

None in the 4D qualitative invariance and cosmological-sequence claims themselves.
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-- Any equilibrium of `vf4D w α qReg` with `0 < z < 1` must lie on the baryon/radiation-free
2D invariant slice `y_b = y_r = 0`, unconditionally for every `qReg`. -/
theorem eq_zero_slice_of_vf4D_eq_zero {w α : ℝ} {qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {q : (ℝ × ℝ) × (ℝ × ℝ)} (hz : q.1.2 ∈ Ioo (0 : ℝ) 1) (hq : vf4D w α qReg q = 0) :
    q.2 = 0 := by
  have hz_reg : regZ4D w α q = 0 := by
    simpa [vf4D_apply] using congrArg (fun u ↦ u.1.2) hq
  have hyb_eq : q.2.1 *
      (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) - α * q.1.1 * q.1.2) = 0 := by
    simpa [vf4D_apply] using congrArg (fun u ↦ u.2.1) hq
  have hyr_eq : q.2.2 *
      (3 * w * omegaF4D q * (1 - q.1.2) + (q.2.2 - 1) * (1 - q.1.2) - α * q.1.1 * q.1.2) = 0 := by
    simpa [vf4D_apply] using congrArg (fun u ↦ u.2.2) hq
  have h1z_pos : 0 < 1 - q.1.2 := sub_pos.mpr hz.2
  have hpre : (3 / 2) * q.1.2 * (1 - q.1.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hz.1.ne') h1z_pos.ne'
  rw [regZ4D_apply, mul_eq_zero, or_iff_right hpre] at hz_reg
  have hbr : 3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) - α * q.1.1 * q.1.2 =
      -3 * (1 - q.1.2) := by linarith
  have hbr2 : 3 * w * omegaF4D q * (1 - q.1.2) + (q.2.2 - 1) * (1 - q.1.2) -
      α * q.1.1 * q.1.2 = -4 * (1 - q.1.2) := by linarith
  rw [hbr, mul_eq_zero] at hyb_eq
  rw [hbr2, mul_eq_zero] at hyr_eq
  ext
  · exact hyb_eq.resolve_right (by linarith)
  · exact hyr_eq.resolve_right (by linarith)

/-- Restriction of any 4D local asymptotic stability at `(p₀, 0)` onto the invariant 2D slice
`y_b = y_r = 0`. -/
theorem isLocallyAsymptoticallyStable_of_vf4D_slice {w α : ℝ}
    {qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {vf2D : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hslice : ∀ p : ℝ × ℝ, vf4D w α qReg (p, 0) = (vf2D p, 0))
    (h4 : ODE.IsLocallyAsymptoticallyStable (vf4D w α qReg) (p₀, 0)) :
    ODE.IsLocallyAsymptoticallyStable vf2D p₀ := by
  have liftLoc : ∀ T x, ODE.IsLocalForwardODESol vf2D univ (x 0) T x →
      ODE.IsLocalForwardODESol (vf4D w α qReg) univ (x 0, (0 : ℝ × ℝ)) T
        (fun s ↦ (x s, 0)) := fun T x hx ↦
    ⟨hx.nonneg, by simp, fun _ _ ↦ trivial, fun s hs ↦ by
      have hd := (hx.hasDerivWithinAt hs).prodMk (hasDerivWithinAt_const s (Icc 0 T) (0 : ℝ × ℝ))
      simpa only [hslice (x s)] using hd⟩
  have liftGlob : ∀ x, ODE.IsGlobalForwardODESol vf2D univ (x 0) x →
      ODE.IsGlobalForwardODESol (vf4D w α qReg) univ (x 0, (0 : ℝ × ℝ))
        (fun s ↦ (x s, 0)) := fun x hx ↦
    ⟨by simp, fun _ _ ↦ trivial, fun s hs ↦ by
      have hd := (hx.hasDerivWithinAt hs).prodMk (hasDerivWithinAt_const s (Ici 0) (0 : ℝ × ℝ))
      simpa only [hslice (x s)] using hd⟩
  have hnorm : ∀ p : ℝ × ℝ, ‖(p, (0 : ℝ × ℝ)) - (p₀, 0)‖ = ‖p - p₀‖ := fun p ↦ by
    change max ‖p - p₀‖ ‖(0 : ℝ × ℝ) - 0‖ = ‖p - p₀‖
    rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
  refine ⟨⟨?_, fun ε hε ↦ ?_⟩, ?_⟩
  · have := hslice p₀; rw [h4.apply_eq_zero] at this
    exact (Prod.mk.inj this.symm).1
  · obtain ⟨δ, hδ, hstab⟩ := h4.isLyapunovStable.2 ε hε
    refine ⟨δ, hδ, fun T hT x hx hinit t ht ↦ ?_⟩
    simpa [hnorm] using hstab T hT (fun s ↦ (x s, 0)) (liftLoc T x hx)
      (by simpa [hnorm] using hinit) t ht
  · obtain ⟨δ, hδ, hattr⟩ := h4.2
    refine ⟨δ, hδ, fun x hx hinit ↦ ?_⟩
    have htend := hattr (fun s ↦ (x s, 0)) (liftGlob x hx) (by simpa [hnorm] using hinit)
    exact (continuous_fst.tendsto (p₀, 0)).comp htend

/-- General lifting theorem: if `vf2D` is Hurwitz-stable at `p₀` with `0 < p₀.2 < 1`,
`regZ w α p₀ = 0`, `vf4D (p, 0) = (vf2D p, 0)`, and `qReg` is differentiable at `(p₀, 0)`, then
`(p₀, 0)` is locally asymptotically stable for the full 4D extended system `vf4D`. -/
theorem isLocallyAsymptoticallyStable_vf4D_of_slice {w α : ℝ}
    {qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {vf2D : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : ℝ × ℝ}
    (hslice : ∀ p : ℝ × ℝ, vf4D w α qReg (p, 0) = (vf2D p, 0))
    (hf0 : vf2D p₀ = 0) (hf' : HasFDerivAt vf2D (ODE.prodMatrixCLM M) p₀)
    (htr : M.trace < 0) (hdet : 0 < M.det)
    (hreg : regZ w α p₀ = 0) (hz : p₀.2 ∈ Ioo (0 : ℝ) 1)
    (hqReg : DifferentiableAt ℝ qReg (p₀, 0)) :
    ODE.IsLocallyAsymptoticallyStable (vf4D w α qReg) (p₀, 0) := by
  let g1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (vf4D w α qReg q).1
  have hg1_diff : DifferentiableAt ℝ g1 (p₀, 0) := by
    have hpol : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (q.1.1 * (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) +
          α * (1 - q.1.1) * q.1.2), regZ4D w α q)) (p₀, 0) := by
      simp only [omegaF4D_apply, regZ4D_apply]; fun_prop
    have hadd : g1 = fun q ↦ (-qReg q, 0) +
        (q.1.1 * (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) +
          α * (1 - q.1.1) * q.1.2), regZ4D w α q) := by
      ext q <;> simp [g1, vf4D_apply]
    rw [hadd]
    exact (hqReg.neg.prodMk (differentiableAt_const (0 : ℝ))).add hpol
  let Dg1 := fderiv ℝ g1 (p₀, 0)
  have hg1_deriv : HasFDerivAt g1 Dg1 (p₀, 0) := hg1_diff.hasFDerivAt
  have hcomp_inl : Dg1.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) = ODE.prodMatrixCLM M := by
    have heq : (fun p : ℝ × ℝ ↦ g1 (p, 0)) = vf2D :=
      funext fun p ↦ congrArg Prod.fst (hslice p)
    have hd_comp := hg1_deriv.comp p₀ (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
    have hd_comp' : HasFDerivAt vf2D
        (Dg1.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))) p₀ := by
      rw [← heq]
      exact hd_comp
    exact hd_comp'.unique hf'
  let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := Dg1.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ))
  let lam₁ : ℝ := -3 * (1 - p₀.2)
  let lam₂ : ℝ := -4 * (1 - p₀.2)
  have h1z : 0 < 1 - p₀.2 := sub_pos.mpr hz.2
  have hbr : 3 * w * (1 - p₀.1) * (1 - p₀.2) - α * p₀.1 * p₀.2 = lam₁ := by
    have hpre : (3 / 2) * p₀.2 * (1 - p₀.2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hz.1.ne') h1z.ne'
    have hrz := hreg
    rw [regZ_apply, mul_eq_zero, or_iff_right hpre] at hrz
    dsimp [lam₁]
    linarith
  have hbr2 : 3 * w * (1 - p₀.1) * (1 - p₀.2) + (0 - 1) * (1 - p₀.2) -
      α * p₀.1 * p₀.2 = lam₂ := by
    dsimp [lam₂]; linarith
  have h_yb : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (vf4D w α qReg q).2.1)
      (lam₁ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) (p₀, 0) := by
    let fac : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
      3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) - α * q.1.1 * q.1.2
    have hdiff : DifferentiableAt ℝ fac (p₀, 0) := by
      simp only [fac, omegaF4D_apply]; fun_prop
    have hmul := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt.mul hdiff.hasFDerivAt
    have heq : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (vf4D w α qReg q).2.1) =
        ⇑((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) * fac :=
      funext fun q ↦ by simp [vf4D_apply, fac]
    rw [heq]
    refine hmul.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    have hfac0 : fac (p₀, 0) = lam₁ := by
      simpa [fac, omegaF4D_apply] using hbr
    change (0 : ℝ) * (fderiv ℝ fac (p₀, 0) (u, v)) + fac (p₀, 0) * v.1 = lam₁ * v.1
    rw [zero_mul, zero_add, hfac0]
  have h_yr : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (vf4D w α qReg q).2.2)
      (lam₂ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) (p₀, 0) := by
    let fac2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
      3 * w * omegaF4D q * (1 - q.1.2) + (q.2.2 - 1) * (1 - q.1.2) - α * q.1.1 * q.1.2
    have hdiff2 : DifferentiableAt ℝ fac2 (p₀, 0) := by
      simp only [fac2, omegaF4D_apply]; fun_prop
    have hmul := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt.mul hdiff2.hasFDerivAt
    have heq : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (vf4D w α qReg q).2.2) =
        ⇑((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) * fac2 :=
      funext fun q ↦ by simp [vf4D_apply, fac2]
    rw [heq]
    refine hmul.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    have hfac0 : fac2 (p₀, 0) = lam₂ := by
      simpa [fac2, omegaF4D_apply] using hbr2
    change (0 : ℝ) * (fderiv ℝ fac2 (p₀, 0) (u, v)) + fac2 (p₀, 0) * v.2 = lam₂ * v.2
    rw [zero_mul, zero_add, hfac0]
  let pSnd := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  let L := Dg1.prod
    ((lam₁ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp pSnd)).prod
      (lam₂ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp pSnd)))
  have hF0 : vf4D w α qReg (p₀, 0) = 0 := by rw [hslice p₀, hf0]; rfl
  have hF' : HasFDerivAt (vf4D w α qReg) L (p₀, 0) := by
    have hp := hg1_deriv.prodMk (h_yb.prodMk h_yr)
    convert hp using 1
  have hL : ∀ u v : ℝ × ℝ, L (u, v) = (ODE.prodMatrixCLM M u + B v, (lam₁ * v.1, lam₂ * v.2)) := by
    intro u v
    have huv : (u, v) = ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ) u +
        ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ) v := by ext <;> simp
    have hD : Dg1 (u, v) = ODE.prodMatrixCLM M u + B v := by
      conv_lhs => rw [huv, map_add]
      have h1 : Dg1 (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ) u) = ODE.prodMatrixCLM M u := by
        simpa using congrArg (fun f ↦ f u) hcomp_inl
      rw [h1]; rfl
    ext <;> simp [L, pSnd, hD]
  exact isLocallyAsymptoticallyStable_blockUpper_of_hurwitz hF0 hF' hL htr hdet
    (by linarith) (by linarith)

/-- Genuine accelerating scaling attractor of a 4D extended FLRW vector field `vf4D`:
`0 < x < 1`, `0 < z < 1`, `0 ≤ y_b, y_r`, `x + y_b + y_r < 1` (`Ω_f > 0`), local asymptotic
stability, and negative deceleration `decelerationParam4D w α q < 0`. -/
def IsAcceleratingScalingAttractor4D (vf : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ))
    (w α : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  q.1.1 ∈ Ioo 0 1 ∧ q.1.2 ∈ Ioo 0 1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    q.1.1 + q.2.1 + q.2.2 < 1 ∧ ODE.IsLocallyAsymptoticallyStable vf q ∧
    decelerationParam4D w α q < 0

theorem isAcceleratingScalingAttractor4D_def
    (vf : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) (w α : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    IsAcceleratingScalingAttractor4D vf w α q =
      (q.1.1 ∈ Ioo 0 1 ∧ q.1.2 ∈ Ioo 0 1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
        q.1.1 + q.2.1 + q.2.2 < 1 ∧ ODE.IsLocallyAsymptoticallyStable vf q ∧
        decelerationParam4D w α q < 0) := by rfl

@[simp, grind =] theorem isAcceleratingScalingAttractor4D_iff
    {vf : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)} {w α : ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)} :
    IsAcceleratingScalingAttractor4D vf w α q ↔
      q.1.1 ∈ Ioo 0 1 ∧ q.1.2 ∈ Ioo 0 1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
        q.1.1 + q.2.1 + q.2.2 < 1 ∧ ODE.IsLocallyAsymptoticallyStable vf q ∧
        decelerationParam4D w α q < 0 := by rfl

private lemma vf4D_slice_A (w α μ : ℝ) (p : ℝ × ℝ) :
    vf4D w α (qReg4D_A μ) (p, 0) = (vfA w α μ p, 0) := by
  ext
  · simp [vf4D_apply, vfA_apply, qReg4D_A_apply, omegaF4D_apply]; ring
  · simp [vf4D_apply, vfA_apply, omegaF4D_apply]
  · simp [vf4D_apply]
  · simp [vf4D_apply]

private lemma vf4D_slice_B (w α β : ℝ) (p : ℝ × ℝ) :
    vf4D w α (qReg4D_B β) (p, 0) = (vfB w α β p, 0) := by
  ext
  · simp [vf4D_apply, vfB_apply, qReg4D_B_apply, omegaF4D_apply]; ring
  · simp [vf4D_apply, vfB_apply, omegaF4D_apply]
  · simp [vf4D_apply]
  · simp [vf4D_apply]

private lemma vf4D_slice_C (w α ξ : ℝ) (p : ℝ × ℝ) :
    vf4D w α (qReg4D_C ξ) (p, 0) = (vfC w α ξ p, 0) := by
  ext
  · simp [vf4D_apply, vfC_apply, qReg4D_C_apply, omegaF4D_apply]; ring
  · simp [vf4D_apply, vfC_apply, omegaF4D_apply]
  · simp [vf4D_apply]
  · simp [vf4D_apply]

private lemma vf4D_slice_D (w α γ : ℝ) (p : ℝ × ℝ) :
    vf4D w α (qReg4D_D γ) (p, 0) = (vfD w α γ p, 0) := by
  ext
  · simp [vf4D_apply, vfD_apply, qReg4D_D_apply, omegaF4D_apply]; ring
  · simp [vf4D_apply, vfD_apply, omegaF4D_apply]
  · simp [vf4D_apply]
  · simp [vf4D_apply]

private lemma vf4D_slice_E (w α δ : ℝ) (p : ℝ × ℝ) :
    vf4D w α (qReg4D_E δ) (p, 0) = (vfE w α δ p, 0) := by
  ext
  · simp [vf4D_apply, vfE_apply, -qReg4D_E_apply, qReg4D_E_slice_zero,
      omegaF4D_apply]
    ring
  · simp [vf4D_apply, vfE_apply, omegaF4D_apply]
  · simp [vf4D_apply]
  · simp [vf4D_apply]

private lemma vf4D_slice_F (w α ν : ℝ) (p : ℝ × ℝ) :
    vf4D w α (qReg4D_F ν) (p, 0) = (vfF w α ν p, 0) := by
  ext
  · simp [vf4D_apply, vfF_apply, -qReg4D_F_apply, qReg4D_F_slice_zero,
      omegaF4D_apply]
    ring
  · simp [vf4D_apply, vfF_apply, omegaF4D_apply]
  · simp [vf4D_apply]
  · simp [vf4D_apply]

/-- **4D-vs-2D Equivalence Theorem for Accelerating Scaling Attractors**: including baryons and
radiation leaves the existence, coordinates, stability, and acceleration of scaling attractors
completely invariant across all six interaction models (Sec. 3 remarks at `L538–540, 655, 715, 776,
857, 928`). -/
theorem acceleratingScalingAttractor4D_iff_2d {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    (∀ μ, IsAcceleratingScalingAttractor4D (vf4D_A w α μ) w α q ↔
      q.2 = 0 ∧ IsAcceleratingScalingAttractor (vfA w α μ) w α q.1) ∧
    (∀ β, IsAcceleratingScalingAttractor4D (vf4D_B w α β) w α q ↔
      q.2 = 0 ∧ IsAcceleratingScalingAttractor (vfB w α β) w α q.1) ∧
    (∀ ξ, IsAcceleratingScalingAttractor4D (vf4D_C w α ξ) w α q ↔
      q.2 = 0 ∧ IsAcceleratingScalingAttractor (vfC w α ξ) w α q.1) ∧
    (∀ γ, IsAcceleratingScalingAttractor4D (vf4D_D w α γ) w α q ↔
      q.2 = 0 ∧ IsAcceleratingScalingAttractor (vfD w α γ) w α q.1) ∧
    (∀ δ, IsAcceleratingScalingAttractor4D (vf4D_E w α δ) w α q ↔
      q.2 = 0 ∧ IsAcceleratingScalingAttractor (vfE w α δ) w α q.1) ∧
    (∀ ν, IsAcceleratingScalingAttractor4D (vf4D_F w α ν) w α q ↔
      q.2 = 0 ∧ IsAcceleratingScalingAttractor (vfF w α ν) w α q.1) := by
  have hvA : ∀ μ, vf4D_A w α μ = vf4D w α (qReg4D_A μ) := fun μ ↦ funext (vf4D_A_apply w α μ)
  have hvB : ∀ β, vf4D_B w α β = vf4D w α (qReg4D_B β) := fun β ↦ funext (vf4D_B_apply w α β)
  have hvC : ∀ ξ, vf4D_C w α ξ = vf4D w α (qReg4D_C ξ) := fun ξ ↦ funext (vf4D_C_apply w α ξ)
  have hvD : ∀ γ, vf4D_D w α γ = vf4D w α (qReg4D_D γ) := fun γ ↦ funext (vf4D_D_apply w α γ)
  have hvE : ∀ δ, vf4D_E w α δ = vf4D w α (qReg4D_E δ) := fun δ ↦ funext (vf4D_E_apply w α δ)
  have hvF : ∀ ν, vf4D_F w α ν = vf4D w α (qReg4D_F ν) := fun ν ↦ funext (vf4D_F_apply w α ν)
  simp only [hvA, hvB, hvC, hvD, hvE, hvF]
  have hpull : ∀ {qReg vf2D}, (∀ p, vf4D w α qReg (p, 0) = (vf2D p, 0)) →
      IsAcceleratingScalingAttractor4D (vf4D w α qReg) w α q →
      q.2 = 0 ∧ IsAcceleratingScalingAttractor vf2D w α q.1 := by
    intro qReg vf2D hslice h4d
    obtain ⟨hx, hz, _, _, _, hstab, hq⟩ := isAcceleratingScalingAttractor4D_iff.mp h4d
    have hq2 : q.2 = 0 := eq_zero_slice_of_vf4D_eq_zero hz hstab.apply_eq_zero
    have hstab2 : ODE.IsLocallyAsymptoticallyStable vf2D q.1 := by
      have hq' : q = (q.1, 0) := Prod.ext rfl hq2
      rw [hq'] at hstab
      exact isLocallyAsymptoticallyStable_of_vf4D_slice hslice hstab
    have hdec2 : decelerationParam w α q.1.1 q.1.2 < 0 := by
      have hq' : q = (q.1, 0) := Prod.ext rfl hq2
      rw [hq', decelerationParam4D_slice_zero] at hq
      exact hq
    exact ⟨hq2, isAcceleratingScalingAttractor_iff.mpr ⟨⟨hx, hz⟩, hstab2, hdec2⟩⟩
  refine ⟨fun μ ↦ ⟨hpull (vf4D_slice_A w α μ), ?_⟩,
          fun β ↦ ⟨hpull (vf4D_slice_B w α β), ?_⟩,
          fun ξ ↦ ⟨hpull (vf4D_slice_C w α ξ), fun ⟨_, h⟩ ↦
            False.elim (not_isAcceleratingScalingAttractor_vfC hα hw ξ q.1 h)⟩,
          fun γ ↦ ⟨hpull (vf4D_slice_D w α γ), fun ⟨_, h⟩ ↦
            False.elim (not_isAcceleratingScalingAttractor_vfD hα hw γ q.1 h)⟩,
          fun δ ↦ ⟨hpull (vf4D_slice_E w α δ), ?_⟩,
          fun ν ↦ ⟨hpull (vf4D_slice_F w α ν), fun ⟨_, h⟩ ↦
            False.elim (not_isAcceleratingScalingAttractor_vfF hα hw ν q.1 h)⟩⟩
  · rintro ⟨hq2, h2⟩
    rcases (acceleratingScalingAttractor_vfA_iff_eq_ptA4 hα hw q.1).mp h2 with ⟨hμ, hpt⟩
    have hq' : q = (ptA4 w α μ, 0) := Prod.ext hpt hq2
    rw [hq']
    have hmem := ptA4_mem_interior hα hw hμ
    have hdiff : DifferentiableAt ℝ (qReg4D_A μ) (ptA4 w α μ, 0) := by
      have heq : qReg4D_A μ = fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ μ * q.1.1 * (1 - q.1.2) :=
        funext (qReg4D_A_apply μ)
      rw [heq]; fun_prop
    refine ⟨hmem.1, hmem.2, le_rfl, le_rfl, by simpa using hmem.1.2,
      isLocallyAsymptoticallyStable_vf4D_of_slice (vf4D_slice_A w α μ)
        (vfA_ptA4_eq_zero hα hw hμ) (hasFDerivAt_vfA w α μ (ptA4 w α μ))
        (jacA_ptA4_trace_neg hα hw hμ) (jacA_ptA4_det_pos hα hw hμ)
        (regZ_ptA4_eq_zero hα hw hμ) hmem.2 hdiff,
      by rw [decelerationParam4D_slice_zero, decelerationParam_ptA4 hα hw hμ]; norm_num⟩
  · rintro ⟨hq2, h2⟩
    rcases (acceleratingScalingAttractor_vfB_iff_eq_ptB4 hα hw q.1).mp h2 with ⟨hβ, hβα, hpt⟩
    have hq' : q = (ptB4 w α β, 0) := Prod.ext hpt hq2
    rw [hq']
    have hmem := ptB4_mem_interior hβ hβα hw
    have hdiff : DifferentiableAt ℝ (qReg4D_B β) (ptB4 w α β, 0) := by
      have heq : qReg4D_B β = fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ β * q.1.1 * q.1.2 :=
        funext (qReg4D_B_apply β)
      rw [heq]; fun_prop
    refine ⟨hmem.1, hmem.2, le_rfl, le_rfl, by simpa using hmem.1.2,
      isLocallyAsymptoticallyStable_vf4D_of_slice (vf4D_slice_B w α β)
        (vfB_ptB4 hβ hβα hw) (hasFDerivAt_vfB w α β (ptB4 w α β))
        (jacB_ptB4_trace_neg hβ hβα hw) (jacB_ptB4_det_pos hβ hβα hw)
        (by simpa [vfB_apply, regZ_apply] using congrArg Prod.snd (vfB_ptB4 hβ hβα hw))
        hmem.2 hdiff,
      by rw [decelerationParam4D_slice_zero, decelerationParam_ptB4 hβ hβα hw]; norm_num⟩
  · rintro ⟨hq2, h2⟩
    rcases (acceleratingScalingAttractor_vfE_iff_eq_ptE5 hα hw q.1).mp h2 with ⟨hδ, hpt⟩
    have hq' : q = (ptE5 w α δ, 0) := Prod.ext hpt hq2
    rw [hq']
    have hmem := ptE5_mem_interior hα hw hδ
    have hdiff : DifferentiableAt ℝ (qReg4D_E δ) (ptE5 w α δ, 0) := by
      let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {r | (1 : ℝ) - r.2.1 - r.2.2 ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.preimage (by fun_prop)
      have hU_mem : (ptE5 w α δ, (0 : ℝ × ℝ)) ∈ U := by simp [U]
      let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r ↦
        δ * (1 - r.1.2) * (r.1.1 * (1 - r.1.1 - r.2.1 - r.2.2) / (1 - r.2.1 - r.2.2))
      have hg_diff : DifferentiableAt ℝ g (ptE5 w α δ, 0) := by
        dsimp [g]
        fun_prop (disch := (dsimp; norm_num))
      refine hg_diff.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hU_mem] with r hr
      have hsum : r.1.1 + omegaF4D r = 1 - r.2.1 - r.2.2 := by
        simp only [omegaF4D_apply]; ring
      have hne : r.1.1 + omegaF4D r ≠ 0 := by rwa [hsum]
      rw [qReg4D_E_of_add_ne_zero δ hne, hsum, omegaF4D_apply]
    have hvf0 : vfE w α δ (ptE5 w α δ) = 0 := vfE_ptE5_eq_zero (by linarith) (by linarith)
    refine ⟨hmem.1, hmem.2, le_rfl, le_rfl, by simpa using hmem.1.2,
      isLocallyAsymptoticallyStable_vf4D_of_slice (vf4D_slice_E w α δ)
        hvf0 (hasFDerivAt_vfE w α δ (ptE5 w α δ))
        (jacE_ptE5_trace_neg hα hw hδ) (jacE_ptE5_det_pos hα hw hδ)
        (by simpa [vfE_apply, regZ_apply] using congrArg Prod.snd hvf0) hmem.2 hdiff,
      by rw [decelerationParam4D_slice_zero, decelerationParam_ptE5 hα hw hδ]; norm_num⟩

/-- **4D FLRW joint non-vacuity witness**: constructs positive `(κ, H₀, w, α)` and smooth
functions `(H, ρ_dm, ρ_f, ρ_b, ρ_r, Q)` satisfying `H > 0`, `H₀ > 0`, positive densities, both 4D
Friedmann equations, all four conservation equations (with independent baryon and radiation
evolution), `Ω_dm + Ω_f + Ω_b + Ω_r = 1`, and `hasDerivAt_xzybyr_of_flrw` at `t = 0`. -/
theorem flrw_nonvacuity_4d :
    ∃ (κ H₀ w α Hdot ρdmdot ρfdot ρbdot ρrdot : ℝ) (H ρdm ρf ρb ρr Q : ℝ → ℝ),
      0 < κ ∧ 0 < H₀ ∧ 0 ≤ w ∧ 0 < α ∧
      0 < H 0 ∧ 0 < ρdm 0 ∧ 0 < ρf 0 ∧ 0 < ρb 0 ∧ 0 < ρr 0 ∧
      HasDerivAt H Hdot 0 ∧ HasDerivAt ρdm ρdmdot 0 ∧ HasDerivAt ρf ρfdot 0 ∧
      HasDerivAt ρb ρbdot 0 ∧ HasDerivAt ρr ρrdot 0 ∧
      (H 0) ^ 2 = (κ ^ 2 / 3) * (ρdm 0 + ρf 0 + ρb 0 + ρr 0) ∧
      2 * Hdot + 3 * (H 0) ^ 2 =
        -κ ^ 2 * (creationPressure (α * H₀) (H 0) (ρdm 0) + w * ρf 0 + ρr 0 / 3) ∧
      ρdmdot + 3 * H 0 * (1 - α * H₀ / (3 * H 0)) * ρdm 0 = -Q 0 ∧
      ρfdot + 3 * H 0 * (1 + w) * ρf 0 = Q 0 ∧
      ρbdot + 3 * H 0 * ρb 0 = 0 ∧
      ρrdot + 4 * H 0 * ρr 0 = 0 ∧
      HasDerivAt
        (fun s ↦ ((κ ^ 2 * ρdm s / (3 * (H s) ^ 2), H₀ / (H₀ + H s)),
          (κ ^ 2 * ρb s / (3 * (H s) ^ 2), κ ^ 2 * ρr s / (3 * (H s) ^ 2))))
        (H 0 • generalSystem4D w α (κ ^ 2 * Q 0 / (3 * (H 0) ^ 3))
          ((κ ^ 2 * ρdm 0 / (3 * (H 0) ^ 2), H₀ / (H₀ + H 0)),
           (κ ^ 2 * ρb 0 / (3 * (H 0) ^ 2), κ ^ 2 * ρr 0 / (3 * (H 0) ^ 2)))) 0 := by
  let H : ℝ → ℝ := fun s ↦ 2 - 5 * s
  let ρdm : ℝ → ℝ := fun s ↦ 3 - s
  let ρf : ℝ → ℝ := fun s ↦ 3 - 17 * s
  let ρb : ℝ → ℝ := fun s ↦ 3 - 18 * s
  let ρr : ℝ → ℝ := fun s ↦ 3 - 24 * s
  let Q : ℝ → ℝ := fun _ ↦ 1
  have hH_d : HasDerivAt H (-5) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub ((hasDerivAt_id' 0).const_mul (5 : ℝ))
    exact hd.congr_deriv (by norm_num)
  have hdm_d : HasDerivAt ρdm (-1) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (3 : ℝ)).sub (hasDerivAt_id' 0)
    exact hd.congr_deriv (by norm_num)
  have hf_d : HasDerivAt ρf (-17) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (3 : ℝ)).sub ((hasDerivAt_id' 0).const_mul (17 : ℝ))
    exact hd.congr_deriv (by norm_num)
  have hb_d : HasDerivAt ρb (-18) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (3 : ℝ)).sub ((hasDerivAt_id' 0).const_mul (18 : ℝ))
    exact hd.congr_deriv (by norm_num)
  have hr_d : HasDerivAt ρr (-24) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (3 : ℝ)).sub ((hasDerivAt_id' 0).const_mul (24 : ℝ))
    exact hd.congr_deriv (by norm_num)
  have hF1 : (H 0) ^ 2 = ((1 : ℝ) ^ 2 / 3) * (ρdm 0 + ρf 0 + ρb 0 + ρr 0) := by
    dsimp [H, ρdm, ρf, ρb, ρr]; norm_num
  have hF2 : 2 * (-5 : ℝ) + 3 * (H 0) ^ 2 =
      -(1 : ℝ) ^ 2 * (creationPressure (6 * 1) (H 0) (ρdm 0) + 0 * ρf 0 + ρr 0 / 3) := by
    dsimp [H, ρdm, ρf, ρr]; simp [creationPressure_apply]; norm_num
  have hcdm : (-1 : ℝ) + 3 * H 0 * (1 - 6 * 1 / (3 * H 0)) * ρdm 0 = -Q 0 := by
    dsimp [H, ρdm, Q]; norm_num
  have hcf : (-17 : ℝ) + 3 * H 0 * (1 + (0 : ℝ)) * ρf 0 = Q 0 := by dsimp [H, ρf, Q]; norm_num
  have hcb : (-18 : ℝ) + 3 * H 0 * ρb 0 = 0 := by dsimp [H, ρb]; norm_num
  have hcr : (-24 : ℝ) + 4 * H 0 * ρr 0 = 0 := by dsimp [H, ρr]; norm_num
  exact ⟨1, 1, 0, 6, -5, -1, -17, -18, -24, H, ρdm, ρf, ρb, ρr, Q,
    zero_lt_one, zero_lt_one, le_rfl, by norm_num,
    by dsimp [H]; norm_num, by dsimp [ρdm]; norm_num, by dsimp [ρf]; norm_num,
    by dsimp [ρb]; norm_num, by dsimp [ρr]; norm_num,
    hH_d, hdm_d, hf_d, hb_d, hr_d, hF1, hF2, hcdm, hcf, hcb, hcr,
    hasDerivAt_xzybyr_of_flrw one_ne_zero (by dsimp [H]; norm_num) (by dsimp [H]; norm_num)
      hH_d hdm_d hb_d hr_d hF1 hF2 hcdm hcb hcr⟩

end Papers.arxiv_2604_21770
