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

public import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
public import Papers.arxiv_2608_21053.BackgroundForms

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Hopf Identities, Positivity, and Chart Extension for `arXiv:2608.21053`

Cone-to-projective pullback agreement `π^* ω_FS = α`, positivity and real `(1, 1)`-type of the
background Hermitian form `ω = α + β`, the Hopf identities `\eqref{eq:hopf-identities}`, and the
affine chart extension principle `\cref{lem:extension}` for Mingchen Xia and Kewei Zhang,
*"A counterexample to the bounded mass property"* (`arXiv:2608.21053`).

## Main declarations

- `mpullback_hopfProjMap_α`, `mpullback_hopfProjMap_ω₀`: cone pullbacks of `α` and `ω₀`.
- `α_isClosed`, `α_isRealOneOne`, `β_isRealOneOne`, `ω₀_isRealOneOne`, `α_isSemipositive`,
  `β_isSemipositive`, `isHermitian_ω₀`: closedness, bidegree, and positivity properties.
- `α_wedgePow_three`, `α_wedge_α_wedge_α`, `β_wedge_β`, `β_wedgePow_two`, `ddCForm_β`,
  `ddCForm_ω₀_sq`: the Hopf differential identities `\eqref{eq:hopf-identities}`.
- `exists_extension_of_contMDiffOn`, `exists_extension_hopfTrivMap`: smooth extension lemmas on
  the affine chart `π⁻¹(U₀)`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §§2.1–2.2:
  `\eqref{eq:hopf-identities}`, `\cref{lem:extension}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Projectivization Set TauCeti TauCeti.SmoothForm
open scoped ComplexConjugate ContDiff LinearAlgebra.Projectivization Manifold Matrix Topology
open scoped TauCeti.ComplexManifold

namespace Papers.arxiv_2608_21053

private lemma one_lt_exp_one_hi : (1 : ℝ) < Real.exp 1 :=
  Real.one_lt_exp_iff.mpr one_pos

/-! ### 1. Cone vs Projective Pullback and Positivity -/

private def hopfBaseZ₀ : PuncturedNormed (Fin 3 → ℂ) :=
  ⟨Pi.single 0 1, by simp⟩

private lemma hasMFDerivAt_puncturedVal (z : PuncturedNormed (Fin 3 → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) z
      (ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) := by
  refine ⟨(contMDiff_puncturedVal ℝ z).continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) z
      (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) =ᶠ[𝓝 z.1] id := by
    filter_upwards [isOpen_compl_singleton.mem_nhds z.2] with y hy
    obtain ⟨u, rfl⟩ : ∃ u : PuncturedNormed (Fin 3 → ℂ), u.1 = y := ⟨⟨y, hy⟩, rfl⟩
    change ((chartAt (Fin 3 → ℂ) z).symm u.1).1 = u.1
    rw [PuncturedNormed.chartAt_symm_apply]
  have hpt : (extChartAt 𝓘(ℝ, Fin 3 → ℂ) z) z = z.1 := PuncturedNormed.chartAt_apply z z
  rw [hpt, modelWithCornersSelf_coe, range_id]
  exact ((hasFDerivAt_id (𝕜 := ℝ) z.1).congr_of_eventuallyEq hev).hasFDerivWithinAt

private lemma mfderiv_puncturedVal (z : PuncturedNormed (Fin 3 → ℂ))
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) :
    mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) z v = v := by
  rw [(hasMFDerivAt_puncturedVal z).mfderiv]
  rfl

private def puncturedOpen : TopologicalSpace.Opens (Fin 3 → ℂ) :=
  ⟨{z : Fin 3 → ℂ | z ≠ 0}, isOpen_ne⟩

private def puncturedOpenToCone (w : puncturedOpen) : PuncturedNormed (Fin 3 → ℂ) :=
  ⟨w.1, w.2⟩

private lemma contMDiff_puncturedOpenToCone :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ puncturedOpenToCone := by
  intro w
  rw [contMDiffAt_iff_target]
  have heq : ⇑(extChartAt 𝓘(ℂ, Fin 3 → ℂ) (puncturedOpenToCone w)) =
      (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) :=
    funext fun y ↦ by simp [extChartAt, PuncturedNormed.chartAt_apply]
  rw [heq]
  exact ⟨(continuous_subtype_val.subtype_mk _).continuousAt, contMDiff_subtype_val.contMDiffAt⟩

private lemma contMDiff_puncturedOpenToCone_real :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ puncturedOpenToCone := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    contMDiff_puncturedOpenToCone.restrictScalars ℝ

private lemma mfderiv_puncturedOpenToCone (w : puncturedOpen)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) w) :
    mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) puncturedOpenToCone w v = v := by
  have hmd_val : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) (puncturedOpenToCone w) :=
    (contMDiff_puncturedVal ℝ (puncturedOpenToCone w)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp w hmd_val
    (contMDiff_puncturedOpenToCone_real.mdifferentiableAt (by simp))
  have h1v := congrArg (fun L ↦ L v) h1
  change mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (Subtype.val : puncturedOpen → Fin 3 → ℂ) w v =
    mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) (puncturedOpenToCone w)
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) puncturedOpenToCone w v) at h1v
  have hL : mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (Subtype.val : puncturedOpen → Fin 3 → ℂ) w v = v := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    simp; rfl
  rw [mfderiv_puncturedVal, hL] at h1v
  exact h1v.symm

private lemma wirtDel_coord (j : Fin 3) (w : Fin 3 → ℂ) (b : Fin 3) :
    wirtDel (fun u : Fin 3 → ℂ ↦ u j) w b = if j = b then 1 else 0 := by
  have hp : fderiv ℝ (fun u : Fin 3 → ℂ ↦ u j) w =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).fderiv
  rw [wirtDel_def, hp]
  simp only [ContinuousLinearMap.proj_apply, stdReVec_apply, stdImVec_apply]
  split_ifs with h
  · subst h; rw [smul_eq_mul, smul_eq_mul, Complex.I_mul_I]; ring
  · simp

private lemma wirtDel_conj_coord (j : Fin 3) (w : Fin 3 → ℂ) (b : Fin 3) :
    wirtDel (fun u : Fin 3 → ℂ ↦ conj (u j)) w b = 0 := by
  have hp : fderiv ℝ (fun u : Fin 3 → ℂ ↦ conj (u j)) w =
      Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j) :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j)).fderiv
  rw [wirtDel_def, hp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, stdReVec_apply, stdImVec_apply]
  split_ifs with h
  · subst h; simp [smul_eq_mul, Complex.I_mul_I]
  · simp

private lemma wirtDelBar_conj_coord (j : Fin 3) (w : Fin 3 → ℂ) (a : Fin 3) :
    wirtDelBar (fun u : Fin 3 → ℂ ↦ conj (u j)) w a = if j = a then 1 else 0 := by
  have hp : fderiv ℝ (fun u : Fin 3 → ℂ ↦ conj (u j)) w =
      Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j) :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j)).fderiv
  rw [wirtDelBar_def, hp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, stdReVec_apply, stdImVec_apply]
  split_ifs with h
  · subst h
    simp only [map_one, Complex.conj_I, smul_eq_mul, mul_neg]
    rw [← sq, Complex.I_sq]
    ring
  · simp

private lemma wirtDelBar_coord (j : Fin 3) (w : Fin 3 → ℂ) (a : Fin 3) :
    wirtDelBar (fun u : Fin 3 → ℂ ↦ u j) w a = 0 := by
  have hp : fderiv ℝ (fun u : Fin 3 → ℂ ↦ u j) w =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).fderiv
  rw [wirtDelBar_def, hp]
  simp only [ContinuousLinearMap.proj_apply, stdReVec_apply, stdImVec_apply]
  split_ifs with h
  · subst h; simp [smul_eq_mul, Complex.I_mul_I]
  · simp

private lemma euclideanNormSq_ofReal (u : Fin 3 → ℂ) :
    (euclideanNormSq u : ℂ) = ∑ j : Fin 3, u j * conj (u j) := by
  rw [euclideanNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private lemma differentiableAt_euclideanNormSq (u : Fin 3 → ℂ) :
    DifferentiableAt ℝ euclideanNormSq u := by
  have heq : euclideanNormSq =
      fun v : Fin 3 → ℂ ↦ ∑ j : Fin 3, ((v j).re ^ 2 + (v j).im ^ 2) := by
    ext v
    rw [euclideanNormSq_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [heq]
  exact DifferentiableAt.fun_sum fun j _ ↦
    ((Complex.reCLM.differentiableAt.comp u
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt).pow 2).add
    ((Complex.imCLM.differentiableAt.comp u
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt).pow 2)

private lemma αCone_at_basepoint (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) hopfBaseZ₀) :
    αCone.eval₂ hopfBaseZ₀ u v =
      -(2 * ∑ j : Fin 2, (u : Fin 3 → ℂ) j.succ * conj ((v : Fin 3 → ℂ) j.succ)).im := by
  let w₀ : puncturedOpen := ⟨Pi.single 0 1, by simp [puncturedOpen]⟩
  have hpull : SmoothForm.mpullback puncturedOpenToCone contMDiff_puncturedOpenToCone_real αCone =
      realIDelDelBar (Fin 3 → ℂ)
        (uCone.comp ⟨puncturedOpenToCone, contMDiff_puncturedOpenToCone_real⟩) := by
    rw [αCone_def, TauCeti.mpullback_realIDelDelBar contMDiff_puncturedOpenToCone]
  let φ : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), puncturedOpen; 𝓘(ℝ, ℝ), ℝ⟯ :=
    uCone.comp ⟨puncturedOpenToCone, contMDiff_puncturedOpenToCone_real⟩
  have hφ_eq (x : Fin 3 → ℂ) (hx : x ∈ puncturedOpen) :
      φ ⟨x, hx⟩ = Real.log (euclideanNormSq x) := by
    change uCone (puncturedOpenToCone ⟨x, hx⟩) = Real.log (euclideanNormSq x)
    rw [uCone_apply]
    rfl
  have hw_del : ∀ᶠ x in 𝓝 w₀.1, ∀ b : Fin 3,
      wirtDel (fun u ↦ ((extZero (φ : puncturedOpen → ℝ) u : ℝ) : ℂ)) x b =
        (euclideanNormSq x : ℂ)⁻¹ * conj (x b) := by
    filter_upwards [puncturedOpen.isOpen.mem_nhds w₀.2] with x hx b
    have hev_x : (fun u ↦ ((extZero (φ : puncturedOpen → ℝ) u : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun u ↦ (Real.log (euclideanNormSq u) : ℂ) := by
      filter_upwards [puncturedOpen.isOpen.mem_nhds hx] with y hy
      rw [extZero_of_mem _ hy, hφ_eq y hy]
    rw [wirtDel_congr_of_eventuallyEq hev_x b,
      TauCeti.wirtDel_ofReal_log (differentiableAt_euclideanNormSq x) (euclideanNormSq_pos hx) b]
    have hsum : wirtDel (fun u ↦ (euclideanNormSq u : ℂ)) x b = conj (x b) := by
      have heq : (fun u ↦ (euclideanNormSq u : ℂ)) = fun u ↦ ∑ j : Fin 3, u j * conj (u j) :=
        funext euclideanNormSq_ofReal
      rw [heq, wirtDel_sum Finset.univ fun j _ ↦ ?_]
      · have hterm (j : Fin 3) : wirtDel (fun u ↦ u j * conj (u j)) x b =
            if j = b then conj (x b) else 0 := by
          have hj1 : DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ u j) x :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt
          have hj2 : DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ conj (u j)) x :=
            Complex.conjCLE.differentiableAt.comp x hj1
          rw [wirtDel_mul hj1 hj2 b, wirtDel_coord, wirtDel_conj_coord]
          split_ifs with h
          · subst h; simp
          · simp
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt.mul
          (Complex.conjCLE.differentiableAt.comp x
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt)
    rw [hsum]
  have hH (a b : Fin 3) : hermMat (realIDelDelBar (Fin 3 → ℂ) φ) w₀ a b =
      2 * (if a = b ∧ a ≠ 0 then 1 else 0) := by
    rw [hermMat_realIDelDelBar]
    have hev_b :
        (fun x ↦ wirtDel (fun u ↦ ((extZero (φ : puncturedOpen → ℝ) u : ℝ) : ℂ)) x b) =ᶠ[𝓝 w₀.1]
          fun x ↦ (euclideanNormSq x : ℂ)⁻¹ * conj (x b) :=
      hw_del.mono fun x hx ↦ hx b
    rw [wirtDelBar_congr_of_eventuallyEq hev_b a]
    have hg_diff : DifferentiableAt ℝ (fun x : Fin 3 → ℂ ↦ (euclideanNormSq x : ℂ)) w₀.1 :=
      Complex.ofRealCLM.differentiableAt.comp w₀.1 (differentiableAt_euclideanNormSq w₀.1)
    have hginv_diff : DifferentiableAt ℝ (fun x : Fin 3 → ℂ ↦ (euclideanNormSq x : ℂ)⁻¹) w₀.1 :=
      hg_diff.inv (Complex.ofReal_ne_zero.mpr (euclideanNormSq_pos w₀.2).ne')
    have hc_diff : DifferentiableAt ℝ (fun x : Fin 3 → ℂ ↦ conj (x b)) w₀.1 :=
      Complex.conjCLE.differentiableAt.comp w₀.1
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) b).differentiableAt
    rw [wirtDelBar_mul hginv_diff hc_diff a, wirtDelBar_conj_coord]
    have hg_w0 : (euclideanNormSq w₀.1 : ℂ) = 1 := by
      simp [w₀, euclideanNormSq_def, Fin.sum_univ_three]
    have hg_dbar : wirtDelBar (fun x : Fin 3 → ℂ ↦ (euclideanNormSq x : ℂ)) w₀.1 a = w₀.1 a := by
      have heq : (fun u ↦ (euclideanNormSq u : ℂ)) = fun u ↦ ∑ j : Fin 3, u j * conj (u j) :=
        funext euclideanNormSq_ofReal
      rw [heq, wirtDelBar_sum Finset.univ fun j _ ↦ ?_]
      · have hterm (j : Fin 3) : wirtDelBar (fun u ↦ u j * conj (u j)) w₀.1 a =
            if j = a then w₀.1 a else 0 := by
          have hj1 : DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ u j) w₀.1 :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt
          have hj2 : DifferentiableAt ℝ (fun u : Fin 3 → ℂ ↦ conj (u j)) w₀.1 :=
            Complex.conjCLE.differentiableAt.comp w₀.1 hj1
          rw [wirtDelBar_mul hj1 hj2 a, wirtDelBar_coord, wirtDelBar_conj_coord]
          split_ifs with h
          · subst h; simp
          · simp
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt.mul
          (Complex.conjCLE.differentiableAt.comp w₀.1
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt)
    have hginv_dbar :
        wirtDelBar (fun x : Fin 3 → ℂ ↦ (euclideanNormSq x : ℂ)⁻¹) w₀.1 a = -w₀.1 a := by
      have hinv := (hasDerivAt_inv (by rw [hg_w0]; exact one_ne_zero :
        (euclideanNormSq w₀.1 : ℂ) ≠ 0)).hasFDerivAt.restrictScalars ℝ |>.comp w₀.1
        hg_diff.hasFDerivAt
      have hginv_eq : fderiv ℝ (fun x : Fin 3 → ℂ ↦ (euclideanNormSq x : ℂ)⁻¹) w₀.1 =
          -(fderiv ℝ (fun x : Fin 3 → ℂ ↦ (euclideanNormSq x : ℂ)) w₀.1) := by
        rw [show (fun x : Fin 3 → ℂ ↦ (euclideanNormSq x : ℂ)⁻¹) =
            Inv.inv ∘ (fun x ↦ (euclideanNormSq x : ℂ)) from rfl, hinv.fderiv]
        ext v'
        simp [hg_w0, smul_eq_mul]
      rw [wirtDelBar_def, hginv_eq, neg_apply, neg_apply, smul_neg, ← neg_add, smul_neg,
        ← wirtDelBar_def, hg_dbar]
    rw [hginv_dbar, hg_w0, inv_one, one_mul]
    have h0a : w₀.1 a = if a = 0 then 1 else 0 := by simp [w₀, Pi.single_apply]
    have h0b : conj (w₀.1 b) = if b = 0 then 1 else 0 := by simp [w₀, Pi.single_apply]
    rw [h0a, h0b]
    fin_cases a <;> fin_cases b <;> simp
  let u₀ : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) w₀ := (u : Fin 3 → ℂ)
  let v₀ : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) w₀ := (v : Fin 3 → ℂ)
  let uE : Fin 3 → ℂ := u
  let vE : Fin 3 → ℂ := v
  have heval_eq : αCone.eval₂ hopfBaseZ₀ u v =
      (realIDelDelBar (Fin 3 → ℂ) φ).eval₂ w₀ u₀ v₀ := by
    have h := congrArg
      (fun σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) puncturedOpen ↦ σ.eval₂ w₀ u₀ v₀) hpull
    rw [SmoothForm.eval₂_mpullback, mfderiv_puncturedOpenToCone,
      mfderiv_puncturedOpenToCone] at h
    have heq1 : αCone.eval₂ (puncturedOpenToCone w₀)
        (u₀ : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) (puncturedOpenToCone w₀))
        (v₀ : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) (puncturedOpenToCone w₀)) =
        αCone.eval₂ hopfBaseZ₀ u v := rfl
    have heq2 : (realIDelDelBar (Fin 3 → ℂ)
          (uCone.comp ⟨puncturedOpenToCone, contMDiff_puncturedOpenToCone_real⟩)).eval₂ w₀ u₀ v₀ =
        (realIDelDelBar (Fin 3 → ℂ) φ).eval₂ w₀ u₀ v₀ := rfl
    exact heq1.symm.trans (h.trans heq2)
  rw [heval_eq]
  have him := congrArg Complex.im (dotProduct_star_hermMat_mulVec
    (invariant_realIDelDelBar φ) w₀ uE vE)
  have him_rhs : ((realIDelDelBar (Fin 3 → ℂ) φ).eval₂ w₀ u₀ (Complex.I • vE) +
      Complex.I * ((realIDelDelBar (Fin 3 → ℂ) φ).eval₂ w₀ u₀ v₀ : ℂ)).im =
      (realIDelDelBar (Fin 3 → ℂ) φ).eval₂ w₀ u₀ v₀ := by
    simp [Complex.add_im, Complex.mul_im]
  rw [him_rhs] at him
  rw [← him]
  have hdot : star uE ⬝ᵥ (hermMat (realIDelDelBar (Fin 3 → ℂ) φ) w₀ *ᵥ vE) =
      2 * conj (∑ j : Fin 2, uE j.succ * conj (vE j.succ)) := by
    simp only [dotProduct, Matrix.mulVec, hH, Fin.sum_univ_three, Fin.sum_univ_two,
      Pi.star_apply, Complex.star_def, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    simp only [mul_ite, mul_one, mul_zero, And.comm]
    norm_num
    ring
  rw [hdot, Complex.mul_im, Complex.conj_im]
  simp [Complex.mul_im, uE, vE]
  ring

private def hopfConeProj (z : PuncturedNormed (Fin 3 → ℂ)) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ z.1 z.2

private lemma hopfConeProj_eq : hopfConeProj = hopfProjPlane ∘ hopfProjMap :=
  funext fun z ↦ (hopfProjPlane_hopfProjMap z).symm

private lemma contMDiff_hopfConeProj :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ hopfConeProj := by
  rw [hopfConeProj_eq]
  exact contMDiff_hopfProjPlane.comp isLocalDiffeomorph_hopfProjMap.contMDiff

private lemma contMDiff_hopfConeProj_real :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ hopfConeProj := by
  simpa only [modelWithCornersSelf_restrictScalars] using contMDiff_hopfConeProj.restrictScalars ℝ

private lemma mpullback_hopfConeProj_at_basepoint
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) hopfBaseZ₀) :
    (mpullback hopfConeProj contMDiff_hopfConeProj_real (fubiniStudyKahlerForm 2)).eval₂
        hopfBaseZ₀ u v =
      -(2 * ∑ j : Fin 2, (u : Fin 3 → ℂ) j.succ * conj ((v : Fin 3 → ℂ) j.succ)).im := by
  let q : PuncturedNormed (Fin 3 → ℂ) → Fin 2 → ℂ := fun z j ↦ z.1 j.succ / z.1 0
  let L : (Fin 3 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j.succ
  have hq_ev : hopfConeProj =ᶠ[𝓝 hopfBaseZ₀] (affineChart (K := ℂ) 0).symm ∘ q := by
    have hopen : IsOpen {z : PuncturedNormed (Fin 3 → ℂ) | z.1 0 ≠ 0} :=
      isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
    filter_upwards [hopen.mem_nhds (by simp [hopfBaseZ₀])] with z hz
    simp only [Function.comp_apply, hopfConeProj, affineChart_symm_apply,
      Projectivization.mk_eq_mk_iff']
    refine ⟨z.1 0, ?_⟩
    ext k
    induction k using Fin.cases with
    | zero => simp
    | succ j => simp [q, mul_div_cancel₀ _ hz]
  let Q : (Fin 3 → ℂ) → (Fin 2 → ℂ) := fun x j ↦ x j.succ / x 0
  have hQ_fd : HasFDerivAt Q L hopfBaseZ₀.1 := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    have h1 : HasFDerivAt (fun x : Fin 3 → ℂ ↦ x j.succ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j.succ) hopfBaseZ₀.1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j.succ).hasFDerivAt
    have h0 : HasFDerivAt (fun x : Fin 3 → ℂ ↦ x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 0) hopfBaseZ₀.1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 0).hasFDerivAt
    have h0_val : hopfBaseZ₀.1 0 = 1 := by simp [hopfBaseZ₀]
    have hinv : HasFDerivAt (fun x : Fin 3 → ℂ ↦ (x 0)⁻¹)
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 0)) hopfBaseZ₀.1 := by
      have hi := (hasDerivAt_inv (by rw [h0_val]; exact one_ne_zero :
        hopfBaseZ₀.1 0 ≠ 0)).hasFDerivAt.restrictScalars ℝ |>.comp hopfBaseZ₀.1 h0
      refine hi.congr_fderiv ?_
      ext y; simp [h0_val, smul_eq_mul]
    have hmul : HasFDerivAt (fun x : Fin 3 → ℂ ↦ x j.succ * (x 0)⁻¹)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j.succ) hopfBaseZ₀.1 := by
      have hm := h1.mul hinv
      refine hm.congr_fderiv ?_
      ext y; simp [hopfBaseZ₀]
    simpa only [div_eq_mul_inv] using hmul
  have hq_deriv (w : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) hopfBaseZ₀) :
      mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) q hopfBaseZ₀ w =
        fun j : Fin 2 ↦ (w : Fin 3 → ℂ) j.succ := by
    have hq_eq : q = Q ∘ Subtype.val := rfl
    have hmd_Q : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) Q hopfBaseZ₀.1 :=
      hQ_fd.differentiableAt.mdifferentiableAt
    have hmd_val : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
        (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) hopfBaseZ₀ :=
      (contMDiff_puncturedVal ℝ hopfBaseZ₀).mdifferentiableAt (by simp)
    rw [hq_eq, mfderiv_comp hopfBaseZ₀ hmd_Q hmd_val, ContinuousLinearMap.comp_apply,
      mfderiv_puncturedVal, mfderiv_eq_fderiv, hQ_fd.fderiv]
    rfl
  have hq_md : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) q hopfBaseZ₀ :=
    hQ_fd.differentiableAt.mdifferentiableAt.comp hopfBaseZ₀
      ((contMDiff_puncturedVal ℝ hopfBaseZ₀).mdifferentiableAt (by simp))
  have hch_md : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
      (affineChart (K := ℂ) 0).symm (q hopfBaseZ₀) :=
    ((contMDiff_affineChart_symm_real 0 ∞) (q hopfBaseZ₀)).mdifferentiableAt (by simp)
  have hqz₀ : q hopfBaseZ₀ = 0 := by ext j; simp [q, hopfBaseZ₀]
  have hhopf : hopfConeProj hopfBaseZ₀ = ((affineChart (K := ℂ) 0).symm ∘ q) hopfBaseZ₀ :=
    hq_ev.self_of_nhds
  rw [SmoothForm.eval₂_mpullback, hq_ev.mfderiv_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, SmoothBundleForm.eval₂_apply]
  let castMap :=
    tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (((affineChart (K := ℂ) 0).symm ∘ q) hopfBaseZ₀)
      (hopfConeProj hopfBaseZ₀)
  have hswap :
      (fun i : Fin 2 ↦
        castMap (![(mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
              ((affineChart (K := ℂ) 0).symm ∘ q) hopfBaseZ₀) u,
            (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
              ((affineChart (K := ℂ) 0).symm ∘ q) hopfBaseZ₀) v] i)) =
        ![(castMap : _ →L[ℝ] _) ((mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
              ((affineChart (K := ℂ) 0).symm ∘ q) hopfBaseZ₀) u),
          (castMap : _ →L[ℝ] _) ((mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
              ((affineChart (K := ℂ) 0).symm ∘ q) hopfBaseZ₀) v)] := by
    ext i; fin_cases i <;> rfl
  rw [← hswap, TauCeti.RoughForm.apply_tangentSpaceCast hhopf.symm,
    ← SmoothBundleForm.eval₂_apply]
  change (fubiniStudyKahlerForm 2).eval₂ ((affineChart (K := ℂ) 0).symm (q hopfBaseZ₀))
      ((mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
        ((affineChart (K := ℂ) 0).symm ∘ q) hopfBaseZ₀) u)
      ((mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)
        ((affineChart (K := ℂ) 0).symm ∘ q) hopfBaseZ₀) v) = _
  rw [mfderiv_comp hopfBaseZ₀ hch_md hq_md, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hq_deriv u, hq_deriv v, hqz₀]
  let u₂ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (0 : Fin 2 → ℂ) := fun j ↦ (u : Fin 3 → ℂ) j.succ
  let v₂ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (0 : Fin 2 → ℂ) := fun j ↦ (v : Fin 3 → ℂ) j.succ
  have hfs := mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂ (d := 2)
    (0 : Fin 2 → ℂ) u₂ v₂
  rw [SmoothForm.eval₂_mpullback] at hfs
  change (fubiniStudyKahlerForm 2).eval₂ ((affineChart (K := ℂ) 0).symm (0 : Fin 2 → ℂ))
      (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm (0 : Fin 2 → ℂ) u₂)
      (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0).symm (0 : Fin 2 → ℂ) v₂)
      = _
  rw [hfs]
  simp [fsHerm_zero, fsHinner_def, u₂, v₂]
  rfl

private lemma βCone_eval₂ (z : PuncturedNormed (Fin 3 → ℂ))
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) :
    βCone.eval₂ z u v =
      (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
          (PuncturedNormed (Fin 3 → ℂ)) z u) * mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z v -
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z u * mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z
          (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
            (PuncturedNormed (Fin 3 → ℂ)) z v)) := by
  rw [βCone_def, SmoothForm.eval₂_wedge_one_one, mextDerivₗ_zero_apply, mextDerivₗ_zero_apply,
    SmoothForm.ofFunction_apply_zero, realHalfDC_apply, realHalfDC_apply]
  ring

private lemma βCone_at_basepoint_J (v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) hopfBaseZ₀) :
    βCone.eval₂ hopfBaseZ₀ v
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
          (PuncturedNormed (Fin 3 → ℂ)) hopfBaseZ₀ v) =
      2 * ‖(v : Fin 3 → ℂ) 0‖ ^ 2 := by
  let vE : Fin 3 → ℂ := v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
      (PuncturedNormed (Fin 3 → ℂ)) hopfBaseZ₀ v = (Complex.I • vE : Fin 3 → ℂ) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply hopfBaseZ₀ vE
  have hJ2 : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
      (PuncturedNormed (Fin 3 → ℂ)) hopfBaseZ₀ (Complex.I • vE) = -v := by
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply hopfBaseZ₀ (Complex.I • vE),
      smul_smul, Complex.I_mul_I, neg_one_smul]
    rfl
  have hd (w : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) hopfBaseZ₀) :
      mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone hopfBaseZ₀ w =
        2 * ((w : Fin 3 → ℂ) 0).re := by
    have hL : HasFDerivAt euclideanNormSq
        (2 • Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0))
        hopfBaseZ₀.1 := by
      have hterm (j : Fin 3) : HasFDerivAt (fun x : Fin 3 → ℂ ↦ ‖x j‖ ^ 2)
          (if j = 0 then 2 • Complex.reCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0) else 0)
          hopfBaseZ₀.1 := by
        have hsq : (fun x : Fin 3 → ℂ ↦ ‖x j‖ ^ 2) = fun x ↦ (x j).re ^ 2 + (x j).im ^ 2 := by
          ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
        rw [hsq]
        have hre := (Complex.reCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j)).hasFDerivAt
          (x := hopfBaseZ₀.1)
        have him := (Complex.imCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j)).hasFDerivAt
          (x := hopfBaseZ₀.1)
        refine ((hre.pow 2).add (him.pow 2)).congr_fderiv ?_
        ext y
        by_cases hj : j = 0
        · subst hj; simp [hopfBaseZ₀, smul_eq_mul]
        · simp [hopfBaseZ₀, hj]
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
      have hns : euclideanNormSq = fun x ↦ ∑ j : Fin 3, ‖x j‖ ^ 2 :=
        funext euclideanNormSq_def
      rw [hns]
      refine hsum.congr_fderiv ?_
      ext y; simp
    have hlog :=
      (Real.hasDerivAt_log (euclideanNormSq_pos hopfBaseZ₀.2).ne').hasFDerivAt.comp
        hopfBaseZ₀.1 hL
    have hns0 : euclideanNormSq hopfBaseZ₀.1 = 1 := by
      simp [hopfBaseZ₀, euclideanNormSq_def, Fin.sum_univ_three]
    have hu_eq : (uCone : PuncturedNormed (Fin 3 → ℂ) → ℝ) =
        (Real.log ∘ euclideanNormSq) ∘ Subtype.val := by
      ext y; exact uCone_apply y
    have hmfd : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ) (uCone : PuncturedNormed (Fin 3 → ℂ) → ℝ)
        hopfBaseZ₀
        (((ContinuousLinearMap.toSpanSingleton ℝ (euclideanNormSq hopfBaseZ₀.1)⁻¹).comp
          (2 • Complex.reCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0))).comp
          (ContinuousLinearMap.id ℝ (Fin 3 → ℂ))) := by
      rw [hu_eq]
      exact hlog.hasMFDerivAt.comp hopfBaseZ₀ (hasMFDerivAt_puncturedVal hopfBaseZ₀)
    have hmfd_eq : mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone hopfBaseZ₀ w =
        (((ContinuousLinearMap.toSpanSingleton ℝ (euclideanNormSq hopfBaseZ₀.1)⁻¹).comp
          (2 • Complex.reCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0))).comp
          (ContinuousLinearMap.id ℝ (Fin 3 → ℂ))) w :=
      DFunLike.congr_fun hmfd.mfderiv w
    rw [hmfd_eq]
    let wE : Fin 3 → ℂ := w
    change (((ContinuousLinearMap.toSpanSingleton ℝ (euclideanNormSq hopfBaseZ₀.1)⁻¹).comp
      (2 • Complex.reCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0))).comp
      (ContinuousLinearMap.id ℝ (Fin 3 → ℂ))) wE = 2 * (wE 0).re
    simp [hns0]
  rw [βCone_eval₂, hJ, hJ2, map_neg, hd v, hd (Complex.I • vE)]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (2⁻¹ : ℝ) * (2 * -(vE 0).im * (2 * -(vE 0).im) - 2 * (vE 0).re * -(2 * (vE 0).re)) =
    2 * ((vE 0).re * (vE 0).re + (vE 0).im * (vE 0).im)
  ring

private lemma exists_unitaryScaling_to_basepoint (z : PuncturedNormed (Fin 3 → ℂ)) :
    ∃ (U : Matrix.unitaryGroup (Fin 3) ℂ)
      (T : PuncturedNormed (Fin 3 → ℂ) → PuncturedNormed (Fin 3 → ℂ))
      (_hT_hol : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ T)
      (hTR : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ T),
      T hopfBaseZ₀ = z ∧
      Function.Surjective (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) T hopfBaseZ₀) ∧
      hopfConeProj ∘ T = unitaryBiholomorph 2 U ∘ hopfConeProj ∧
      SmoothForm.mpullback T hTR αCone = αCone ∧
      SmoothForm.mpullback T hTR βCone = βCone := by
  obtain ⟨U, hU⟩ := exists_unitaryAction_eq (Projectivization.mk ℂ z.1 z.2)
  have hU' := hU.symm
  rw [fubiniStudyBasepoint_def, unitaryBiholomorph_mk, Projectivization.mk_eq_mk_iff'] at hU'
  obtain ⟨c, hc⟩ := hU'
  have hc_ne : c ≠ 0 := fun h0 ↦ z.2 (by simpa [h0] using hc.symm)
  let Umat : Matrix (Fin 3) (Fin 3) ℂ := U
  let L : (Fin 3 → ℂ) → Fin 3 → ℂ := fun x ↦ c • (Umat *ᵥ x)
  let Linv : (Fin 3 → ℂ) → Fin 3 → ℂ := fun x ↦ c⁻¹ • ((star Umat) *ᵥ x)
  have hU1 : star Umat * Umat = 1 := Unitary.star_mul_self_of_mem U.2
  have hU2 : Umat * star Umat = 1 := Unitary.mul_star_self_of_mem U.2
  have hL_inv (x : Fin 3 → ℂ) : L (Linv x) = x := by
    simp [L, Linv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU2, hc_ne]
  have hLinv_L (x : Fin 3 → ℂ) : Linv (L x) = x := by
    simp [L, Linv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU1, hc_ne]
  have hL_ne {x : Fin 3 → ℂ} (hx : x ≠ 0) : L x ≠ 0 := fun h0 ↦
    hx (by simpa [hLinv_L x, Linv] using congrArg Linv h0)
  have hLinv_ne {x : Fin 3 → ℂ} (hx : x ≠ 0) : Linv x ≠ 0 := fun h0 ↦
    hx (by simpa [hL_inv x, L] using congrArg L h0)
  let T : PuncturedNormed (Fin 3 → ℂ) → PuncturedNormed (Fin 3 → ℂ) :=
    fun w ↦ ⟨L w.1, hL_ne w.2⟩
  let Tinv : PuncturedNormed (Fin 3 → ℂ) → PuncturedNormed (Fin 3 → ℂ) :=
    fun w ↦ ⟨Linv w.1, hLinv_ne w.2⟩
  have hT_cd : ContDiff ℂ ∞ L :=
    (contDiff_const (𝕜 := ℂ) (n := ∞) (c := c)).smul
      ((Matrix.mulVecLin Umat).toContinuousLinearMap.contDiff)
  have hTinv_cd : ContDiff ℂ ∞ Linv :=
    (contDiff_const (𝕜 := ℂ) (n := ∞) (c := c⁻¹)).smul
      ((Matrix.mulVecLin (star Umat)).toContinuousLinearMap.contDiff)
  have hT_hol : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ T := fun w ↦
    contMDiffAt_punctured_iff.mpr
      ⟨((hT_cd.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt,
        hT_cd.contDiffAt.contMDiffAt.comp w (contMDiff_puncturedVal ℂ w)⟩
  have hTinv_hol : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ Tinv := fun w ↦
    contMDiffAt_punctured_iff.mpr
      ⟨((hTinv_cd.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt,
        hTinv_cd.contDiffAt.contMDiffAt.comp w (contMDiff_puncturedVal ℂ w)⟩
  have hTR : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ T := by
    simpa only [modelWithCornersSelf_restrictScalars] using hT_hol.restrictScalars ℝ
  have hTinvR : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Tinv := by
    simpa only [modelWithCornersSelf_restrictScalars] using hTinv_hol.restrictScalars ℝ
  have hTz₀ : T hopfBaseZ₀ = z := Subtype.ext hc
  let Φ : PuncturedNormed (Fin 3 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℂ), 𝓘(ℝ, Fin 3 → ℂ)⟯
      PuncturedNormed (Fin 3 → ℂ) :=
    { toFun := T
      invFun := Tinv
      left_inv := fun y ↦ Subtype.ext (hLinv_L y.1)
      right_inv := fun y ↦ Subtype.ext (hL_inv y.1)
      contMDiff_toFun := hTR
      contMDiff_invFun := hTinvR }
  have hT_surj : Function.Surjective (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) T hopfBaseZ₀) := by
    change Function.Surjective (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) Φ hopfBaseZ₀)
    rw [← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) hopfBaseZ₀).surjective
  have hnorm_U (x : Fin 3 → ℂ) : euclideanNormSq (Umat *ᵥ x) = euclideanNormSq x := by
    apply Complex.ofReal_injective
    rw [euclideanNormSq_ofReal, euclideanNormSq_ofReal]
    have hdot (y : Fin 3 → ℂ) : ∑ j : Fin 3, y j * conj (y j) = star y ⬝ᵥ y := by
      simp [dotProduct, mul_comm]
    rw [hdot, hdot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hU1, Matrix.vecMul_one]
  let uAdd : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), PuncturedNormed (Fin 3 → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
    uCone + ContMDiffMap.const (Real.log (‖c‖ ^ 2))
  have hu_shift : uCone.comp ⟨T, hTR⟩ = uAdd := by
    ext w
    change uCone (T w) = uCone w + Real.log (‖c‖ ^ 2)
    rw [uCone_apply, uCone_apply]
    have hns : euclideanNormSq (L w.1) = ‖c‖ ^ 2 * euclideanNormSq w.1 := by
      simp only [L, euclideanNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
        ← Finset.mul_sum]
      rw [← euclideanNormSq_def, hnorm_U w.1, euclideanNormSq_def]
    rw [hns, Real.log_mul (sq_pos_of_pos (norm_pos_iff.mpr hc_ne)).ne'
      (euclideanNormSq_pos w.2).ne', add_comm]
  have hT_α : SmoothForm.mpullback T hTR αCone = αCone := by
    rw [αCone_def, TauCeti.mpullback_realIDelDelBar hT_hol uCone, hu_shift, map_add,
      realIDelDelBar_const, add_zero]
  have hT_proj : hopfConeProj ∘ T = unitaryBiholomorph 2 U ∘ hopfConeProj := by
    funext w
    simp only [Function.comp_apply, hopfConeProj, unitaryBiholomorph_mk,
      Projectivization.mk_eq_mk_iff']
    exact ⟨c, rfl⟩
  have hJ_T := isPseudoholomorphic_ofComplexManifold_iff.mpr (hT_hol.mdifferentiable (by simp))
  have hT_β : SmoothForm.mpullback T hTR βCone = βCone := by
    refine SmoothBundleForm.ext_eval₂ fun w a b ↦ ?_
    rw [SmoothForm.eval₂_mpullback, βCone_eval₂, βCone_eval₂]
    have hcomm := (isPseudoholomorphic_iff.mp hJ_T w).mfderiv_apply_commute
    have hder (u' : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) w) :
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone (T w)
            (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) T w u') =
          mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone w u' := by
      have hdf := mvfderiv_comp w (uCone.contMDiff.mdifferentiableAt (by simp))
        (hTR.mdifferentiableAt (by simp))
      have h1 := (DFunLike.congr_fun hdf u').symm
      change mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone (T w)
          (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) T w u') =
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) (uCone.comp ⟨T, hTR⟩) w u' at h1
      rw [h1, hu_shift]
      have hd1 :
          HasMFDerivAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ) uCone w (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone w) :=
        (uCone.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
      have hdadd := (hd1.add (hasMFDerivAt_const (Real.log (‖c‖ ^ 2)) w)).mfderiv
      change mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uAdd w = mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone w + 0 at hdadd
      rw [hdadd, add_zero]
    rw [← hcomm a, ← hcomm b, hder, hder, hder, hder]
  exact ⟨U, T, hT_hol, hTR, hTz₀, hT_surj, hT_proj, hT_α, hT_β⟩

private lemma mpullback_hopfConeProj_fubiniStudy :
    SmoothForm.mpullback hopfConeProj contMDiff_hopfConeProj_real (fubiniStudyKahlerForm 2) =
      αCone := by
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  obtain ⟨U, T, _, hTR, hTz₀, hT_surj, hT_proj, hT_αCone, _⟩ :=
    exists_unitaryScaling_to_basepoint z
  have hT_fs : SmoothForm.mpullback T hTR
      (SmoothForm.mpullback hopfConeProj contMDiff_hopfConeProj_real (fubiniStudyKahlerForm 2)) =
      SmoothForm.mpullback hopfConeProj contMDiff_hopfConeProj_real (fubiniStudyKahlerForm 2) := by
    rw [SmoothForm.mpullback_mpullback]
    have hcongr : SmoothForm.mpullback (hopfConeProj ∘ T) (contMDiff_hopfConeProj_real.comp hTR)
        (fubiniStudyKahlerForm 2) =
        SmoothForm.mpullback (unitaryBiholomorph 2 U ∘ hopfConeProj)
          ((((unitaryBiholomorph 2 U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff).comp
            contMDiff_hopfConeProj_real) (fubiniStudyKahlerForm 2) := by
      ext y a; simp only [SmoothForm.coe_mpullback, hT_proj]
    rw [hcongr, ← SmoothForm.mpullback_mpullback hopfConeProj (unitaryBiholomorph 2 U)
      contMDiff_hopfConeProj_real
      ((unitaryBiholomorph 2 U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff,
      mpullback_unitaryBiholomorph_fubiniStudyKahlerForm]
  have hgoal : ∀ (y : PuncturedNormed (Fin 3 → ℂ)) (hy : T hopfBaseZ₀ = y)
      (u' v' : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) y),
      (SmoothForm.mpullback hopfConeProj contMDiff_hopfConeProj_real
        (fubiniStudyKahlerForm 2)).eval₂ y u' v' = αCone.eval₂ y u' v' := by
    intro y hy u' v'
    cases hy
    obtain ⟨u₀, hu₀⟩ := hT_surj u'
    obtain ⟨v₀, hv₀⟩ := hT_surj v'
    have h1 := congrArg (fun σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) (PuncturedNormed (Fin 3 → ℂ)) ↦
      σ.eval₂ hopfBaseZ₀ u₀ v₀) hT_fs
    have h2 := congrArg (fun σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) (PuncturedNormed (Fin 3 → ℂ)) ↦
      σ.eval₂ hopfBaseZ₀ u₀ v₀) hT_αCone
    rw [SmoothForm.eval₂_mpullback, hu₀, hv₀] at h1 h2
    rw [h1, h2]
    exact (mpullback_hopfConeProj_at_basepoint u₀ v₀).trans (αCone_at_basepoint u₀ v₀).symm
  exact hgoal z hTz₀ u v

/-- Pullback of `α` along `hopfProjMap : ℂ³ \ {0} → X` equals `αCone = i ∂ ∂̄ log |z|²`. -/
@[simp, grind =]
theorem mpullback_hopfProjMap_α :
    SmoothForm.mpullback hopfProjMap contMDiff_hopfProjMap_real α = αCone := by
  rw [α_def, SmoothForm.mpullback_mpullback]
  have hcongr : SmoothForm.mpullback (hopfProjPlane ∘ hopfProjMap)
      (contMDiff_hopfProjPlane_real.comp contMDiff_hopfProjMap_real) (fubiniStudyKahlerForm 2) =
      SmoothForm.mpullback hopfConeProj contMDiff_hopfConeProj_real (fubiniStudyKahlerForm 2) := by
    ext y a; simp only [SmoothForm.coe_mpullback, hopfConeProj_eq]
  rw [hcongr, mpullback_hopfConeProj_fubiniStudy]

/-- Pullback of `ω₀` along `hopfProjMap : ℂ³ \ {0} → X` equals `αCone + βCone`. -/
@[simp, grind =]
theorem mpullback_hopfProjMap_ω₀ :
    SmoothForm.mpullback hopfProjMap contMDiff_hopfProjMap_real ω₀ = αCone + βCone := by
  rw [ω₀_def, map_add, mpullback_hopfProjMap_α, mpullback_hopfProjMap_β]

/-- `α = π^* ω_FS` is a `d`-closed real `2`-form on `HopfThreefold`. -/
theorem α_isClosed : α.IsClosed := by
  rw [α_def]
  exact (isClosed_fubiniStudyKahlerForm 2).mpullback hopfProjPlane contMDiff_hopfProjPlane_real

/-- `α` is a smooth real `(1, 1)`-form on `HopfThreefold`. -/
theorem α_isRealOneOne : α.IsRealOneOne (Fin 3 → ℂ) := by
  rw [α_def]
  exact SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic contMDiff_hopfProjPlane
    (isKahler_fubiniStudyKahlerForm 2).isHermitian.isRealOneOne

/-- `α` is semipositive everywhere on `HopfThreefold`. -/
theorem α_isSemipositive : α.IsSemipositive (Fin 3 → ℂ) := by
  rw [α_def]
  exact SmoothTwoForm.IsSemipositive.mpullback_of_holomorphic contMDiff_hopfProjPlane
    (isKahler_fubiniStudyKahlerForm 2).isHermitian.isSemipositive

private lemma βCone_isSemipositive : βCone.IsSemipositive (Fin 3 → ℂ) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
    (PuncturedNormed (Fin 3 → ℂ))
  have hJJ (z : PuncturedNormed (Fin 3 → ℂ)) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) :
      J.toEndomorphism z (J.toEndomorphism z v) = -v := J.apply_apply z v
  rw [SmoothTwoForm.isSemipositive_iff]
  refine ⟨SmoothTwoForm.invariant_iff.mpr fun z u v ↦ ?_, fun z v ↦ ?_⟩
  · simp only [βCone_eval₂]
    change (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z
          (J.toEndomorphism z (J.toEndomorphism z u)) *
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z v) -
      mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z u) *
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z (J.toEndomorphism z v))) =
      (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z u) *
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z v -
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z u *
          mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z v))
    rw [hJJ z u, hJJ z v, map_neg, map_neg]
    ring
  · simp only [βCone_eval₂]
    change 0 ≤ (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z v) *
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z v) -
      mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z v *
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z (J.toEndomorphism z v)))
    rw [hJJ z v, map_neg]
    nlinarith [sq_nonneg (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z (J.toEndomorphism z v)),
      sq_nonneg (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z v)]

/-- `β` is semipositive everywhere on `HopfThreefold`. -/
theorem β_isSemipositive : β.IsSemipositive (Fin 3 → ℂ) := by
  have hloc := isLocalDiffeomorph_hopfProjMap
  have hsurj := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_hi
  have hfR := hloc.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hloc.contMDiff.mdifferentiable (by simp))
  rw [SmoothTwoForm.isSemipositive_iff]
  refine ⟨SmoothTwoForm.invariant_iff.mpr fun y u v ↦ ?_, fun y v ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    have hinv := hfR.isInvertible_mfderiv (by simp) x
    obtain ⟨u₀, rfl⟩ := hinv.surjective u
    obtain ⟨v₀, rfl⟩ := hinv.surjective v
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
    rw [← hcomm u₀, ← hcomm v₀, ← SmoothForm.eval₂_mpullback hopfProjMap hfR.contMDiff,
      ← SmoothForm.eval₂_mpullback hopfProjMap hfR.contMDiff, mpullback_hopfProjMap_β]
    exact SmoothTwoForm.invariant_iff.mp
      (SmoothTwoForm.isRealOneOne_iff.mp βCone_isSemipositive.isRealOneOne) x u₀ v₀
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨v₀, rfl⟩ := (hfR.isInvertible_mfderiv (by simp) x).surjective v
    rw [← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v₀,
      ← SmoothForm.eval₂_mpullback hopfProjMap hfR.contMDiff, mpullback_hopfProjMap_β]
    exact βCone_isSemipositive.eval₂_nonneg x v₀

/-- `β` is a smooth real `(1, 1)`-form on `HopfThreefold`. -/
theorem β_isRealOneOne : β.IsRealOneOne (Fin 3 → ℂ) :=
  β_isSemipositive.isRealOneOne

/-- `ω₀ = α + β` is a smooth real `(1, 1)`-form on `HopfThreefold`. -/
theorem ω₀_isRealOneOne : ω₀.IsRealOneOne (Fin 3 → ℂ) :=
  ω₀_def ▸ α_isRealOneOne.add β_isRealOneOne

/-- `ω₀ = α + β` is a smooth Hermitian form on `HopfThreefold`. -/
theorem isHermitian_ω₀ : ω₀.IsHermitian (Fin 3 → ℂ) := by
  rw [← isLocalDiffeomorph_hopfProjMap.isHermitian_mpullback_iff
    (hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_hi), mpullback_hopfProjMap_ω₀]
  have hinv_α : αCone.IsRealOneOne (Fin 3 → ℂ) := by
    rw [← mpullback_hopfProjMap_α]
    exact α_isRealOneOne.mpullback_of_holomorphic isLocalDiffeomorph_hopfProjMap.contMDiff
  rw [SmoothTwoForm.isHermitian_iff]
  refine ⟨SmoothTwoForm.isRealOneOne_iff.mp (hinv_α.add βCone_isSemipositive.isRealOneOne),
    SmoothTwoForm.tames_iff.mpr fun z v hv ↦ ?_⟩
  obtain ⟨_, T, hT_hol, hTR, hTz₀, hT_surj, _, hT_αCone, hT_βCone⟩ :=
    exists_unitaryScaling_to_basepoint z
  have hJ_T := isPseudoholomorphic_ofComplexManifold_iff.mpr (hT_hol.mdifferentiable (by simp))
  have hgoal : ∀ (y : PuncturedNormed (Fin 3 → ℂ)) (hy : T hopfBaseZ₀ = y)
      (v' : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) y), v' ≠ 0 →
      0 < (αCone + βCone).eval₂ y v' (SmoothAlmostComplexStructure.ofComplexManifold
        (Fin 3 → ℂ) (PuncturedNormed (Fin 3 → ℂ)) y v') := by
    intro y hy v' hv'
    cases hy
    obtain ⟨v₀, hv₀⟩ := hT_surj v'
    let v₀E : Fin 3 → ℂ := v₀
    have hv₀_ne : v₀E ≠ 0 := fun h0 ↦ hv' (by
      have hv0_eq : v₀ = 0 := h0
      rw [← hv₀, hv0_eq, map_zero])
    have hcomm := (isPseudoholomorphic_iff.mp hJ_T hopfBaseZ₀).mfderiv_apply_commute v₀
    have hpull_eq : SmoothForm.mpullback T hTR (αCone + βCone) = αCone + βCone := by
      rw [map_add, hT_αCone, hT_βCone]
    have heval := congrArg (fun σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) (PuncturedNormed (Fin 3 → ℂ)) ↦
      σ.eval₂ hopfBaseZ₀ v₀ (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
        (PuncturedNormed (Fin 3 → ℂ)) hopfBaseZ₀ v₀)) hpull_eq
    rw [SmoothForm.eval₂_mpullback, hcomm, hv₀] at heval
    rw [heval, SmoothBundleForm.eval₂_add]
    have hα_z₀ : αCone.eval₂ hopfBaseZ₀ v₀
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
          (PuncturedNormed (Fin 3 → ℂ)) hopfBaseZ₀ v₀) =
        2 * ∑ j : Fin 2, ‖v₀E j.succ‖ ^ 2 := by
      let Iv₀ : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) hopfBaseZ₀ := (Complex.I • v₀E : Fin 3 → ℂ)
      have hJ0 : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
          (PuncturedNormed (Fin 3 → ℂ)) hopfBaseZ₀ v₀ = Iv₀ :=
        SmoothAlmostComplexStructure.ofComplexManifold_apply hopfBaseZ₀ v₀E
      rw [hJ0, αCone_at_basepoint]
      change -(2 * ∑ j : Fin 2, v₀E j.succ * conj ((Complex.I • v₀E) j.succ)).im =
        2 * ∑ j : Fin 2, ‖v₀E j.succ‖ ^ 2
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
      have hsum : ∑ j : Fin 2, v₀E j.succ * (-Complex.I * conj (v₀E j.succ)) =
          (-Complex.I) * ∑ j : Fin 2, ((‖v₀E j.succ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc v₀E j.succ * (-Complex.I * conj (v₀E j.succ))
            = (-Complex.I) * (v₀E j.succ * conj (v₀E j.succ)) := by ring
          _ = (-Complex.I) * ((‖v₀E j.succ‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h2re : (2 : ℂ).re = 2 := rfl
      have h2im : (2 : ℂ).im = 0 := rfl
      rw [hsum, ← Complex.ofReal_sum, Complex.mul_im, Complex.mul_im, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, h2re, h2im]
      ring
    rw [hα_z₀, βCone_at_basepoint_J]
    have hpos : 0 < 2 * (‖v₀E 0‖ ^ 2 + ∑ j : Fin 2, ‖v₀E j.succ‖ ^ 2) := by
      have hsum : ‖v₀E 0‖ ^ 2 + ∑ j : Fin 2, ‖v₀E j.succ‖ ^ 2 = euclideanNormSq v₀E := by
        rw [euclideanNormSq_def, Fin.sum_univ_three, Fin.sum_univ_two]
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        ring
      rw [hsum]
      exact mul_pos two_pos (euclideanNormSq_pos hv₀_ne)
    change 0 < 2 * ∑ j : Fin 2, ‖v₀E j.succ‖ ^ 2 + 2 * ‖v₀E 0‖ ^ 2
    linarith
  exact hgoal z hTz₀ v hv

/-! ### 2. Hopf Identities (`\eqref{eq:hopf-identities}`) -/

private lemma mapCoeff_ofReal_wedge {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M]
    {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge φ ψ) =
      SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (SmoothForm.mapCoeff Complex.ofRealCLM φ) (SmoothForm.mapCoeff Complex.ofRealCLM ψ) := by
  rw [SmoothForm.wedge_def, SmoothForm.mapCoeff_wedgeWith_mapCoeff,
    SmoothForm.mapCoeff_wedgeWith_eq_postcomp]
  have hμ : (ContinuousLinearMap.postcomp ℝ Complex.ofRealCLM).comp (ContinuousLinearMap.mul ℝ ℝ) =
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ).bilinearComp
        Complex.ofRealCLM Complex.ofRealCLM := by
    ext; simp
  rw [hμ]

private lemma mapCoeff_ofReal_injective {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {k : ℕ} :
    Function.Injective (SmoothForm.mapCoeff (I := I) (M := M) (k := k) Complex.ofRealCLM) := by
  intro φ ψ h
  ext x v
  have hpt := congrArg (fun η : SmoothForm I M ℂ k ↦ η.1 x v) h
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply] at hpt
  exact Complex.ofReal_injective hpt

/-- Complexification of `realHalfDCForm k η` equals `(1/2) d^c (ι_ℂ η)`. -/
theorem mapCoeff_ofReal_realHalfDCForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (k : ℕ) (η : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realHalfDCForm k η) =
      (2⁻¹ : ℝ) • (SmoothAlmostComplexStructure.ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM η) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let ηC : SmoothForm 𝓘(ℝ, E) M ℂ k := SmoothForm.mapCoeff Complex.ofRealCLM η
  have hη_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) ηC = ηC := by
    ext x v; simp [ηC]
  have hdC_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.dC ηC) = J.dC ηC := by
    rw [J.mapCoeff_conj_dC, hη_conj]
  rw [realHalfDCForm_def, map_smul]
  congr 1
  ext x v
  have hpt := congrArg (fun σ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) ↦ σ.1 x v) hdC_conj
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply] at hpt ⊢
  exact Complex.conj_eq_iff_re.mp hpt

/-- Complexification bridge: `ι_ℂ (ddCForm k η) = i ∂ ∂̄ (ι_ℂ η)`. -/
theorem mapCoeff_ofReal_ddCForm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (k : ℕ) (η : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.mapCoeff Complex.ofRealCLM (ddCForm k η) =
      Complex.I • (SmoothAlmostComplexStructure.ofComplexManifold E M).del
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM η)) := by
  rw [ddCForm_def, ← SmoothForm.mextDerivₗ_mapCoeff, mapCoeff_ofReal_realHalfDCForm,
    SmoothForm.mextDerivₗ_smul, SmoothAlmostComplexStructure.mextDerivₗ_dC_ofComplexManifold,
    ← smul_assoc]
  congr 1
  rw [Complex.real_smul]
  push_cast
  ring

/-- Naturality of `ddCForm` under holomorphic maps. -/
theorem mpullback_ddCForm {E E' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (k : ℕ)
    (η : SmoothForm 𝓘(ℝ, E') N ℝ k) :
    SmoothForm.mpullback (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E')) f
        (by simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ)
        (ddCForm k η) =
      ddCForm k (SmoothForm.mpullback (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E')) f
        (by simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ) η) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  rw [ddCForm_def, ddCForm_def, ← SmoothForm.mextDerivₗ_mpullback f hfR (k + 1),
    realHalfDCForm_def, realHalfDCForm_def, SmoothForm.mpullback_smul,
    SmoothForm.mpullback_mapCoeff,
    (SmoothAlmostComplexStructure.ofComplexManifold E M).mpullback_dC hfR hJ,
    SmoothForm.mpullback_mapCoeff]

/-- Additivity of `ddCForm`. -/
theorem ddCForm_add {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (k : ℕ) (η₁ η₂ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    ddCForm k (η₁ + η₂) = ddCForm k η₁ + ddCForm k η₂ := by
  simp only [ddCForm_def, realHalfDCForm_def, map_add, smul_add]

/-- Real scalar homogeneity of `ddCForm`. -/
theorem ddCForm_smul {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (k : ℕ) (c : ℝ) (η : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    ddCForm k (c • η) = c • ddCForm k η := by
  have hrc (σ : SmoothForm 𝓘(ℝ, E) M ℂ k) : c • σ = (c : ℂ) • σ := by
    ext x v; simp [Complex.real_smul]
  have hrc1 (σ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) : (c : ℂ) • σ = c • σ := by
    ext x v; simp [Complex.real_smul]
  have h1 : (SmoothAlmostComplexStructure.ofComplexManifold E M).dC
      (SmoothForm.mapCoeff Complex.ofRealCLM (c • η)) =
      c • (SmoothAlmostComplexStructure.ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM η) := by
    rw [map_smul, hrc, map_smul, hrc1]
  rw [ddCForm_def, ddCForm_def, realHalfDCForm_def, realHalfDCForm_def, h1, map_smul, map_smul,
    SmoothForm.mextDerivₗ_smul, SmoothForm.mextDerivₗ_smul, smul_comm (2⁻¹ : ℝ) c _]

/-- `ddCForm k η = 0` for any `d`-closed real `k`-form `η`. -/
theorem ddCForm_of_isClosed {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {k : ℕ} {η : SmoothForm 𝓘(ℝ, E) M ℝ k} (hη : η.IsClosed) :
    ddCForm k η = 0 := by
  apply mapCoeff_ofReal_injective
  rw [ddCForm_def, ← SmoothForm.mextDerivₗ_mapCoeff, mapCoeff_ofReal_realHalfDCForm,
    SmoothForm.mextDerivₗ_smul]
  have hd : mextDerivₗ 𝓘(ℝ, E) k (SmoothForm.mapCoeff Complex.ofRealCLM η) = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff, (η.isClosed_iff_mextDerivₗ_eq_zero).mp hη, map_zero]
  have hdc := SmoothAlmostComplexStructure.dC_mextDerivₗ_ofComplexManifold
    (SmoothForm.mapCoeff Complex.ofRealCLM η)
  rw [hd, map_zero] at hdc
  have hz := neg_eq_zero.mp hdc.symm
  rw [hz, smul_zero, map_zero]

/-- `α^3 = 0` on `HopfThreefold`. -/
theorem α_wedgePow_three : α.wedgePow 3 = 0 := by
  let ωFS := fubiniStudyKahlerForm 2
  have hfs3 : ωFS.wedgePow 3 = 0 := by
    apply mapCoeff_ofReal_injective
    have htype : (SmoothForm.mapCoeff Complex.ofRealCLM (ωFS.wedgePow 3)).IsOfType
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))) 3 3 := by
      rw [← SmoothTwoForm.wedgeProd_const ωFS 3]
      exact SmoothTwoForm.wedgeProd_isOfType fun _ ↦ (isKahler_fubiniStudyKahlerForm 2).invariant
    have hlt : Module.finrank ℂ (Fin 2 → ℂ) < 3 := by simp
    rw [map_zero]
    exact htype.eq_zero_of_finrank_lt_left hlt
  rw [α_def, ← TauCeti.mpullback_wedgePow hopfProjPlane contMDiff_hopfProjPlane_real ωFS 3, hfs3,
    map_zero]

/-- `(α ∧ α) ∧ α = 0` on `HopfThreefold`. -/
theorem α_wedge_α_wedge_α : SmoothForm.wedge (SmoothForm.wedge α α) α = 0 := by
  have h := α_wedgePow_three
  rwa [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_succ, SmoothForm.wedgePow_one_twoForm] at h

private lemma wedge_self_one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (η : SmoothForm I M ℝ 1) : SmoothForm.wedge η η = 0 := by
  ext x v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, SmoothForm.wedge_apply_one_one, mul_comm ((η.1 x) ![v 1]), sub_self]
  rfl

private lemma wedge_one_comm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (η₁ η₂ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge η₂ η₁ = -SmoothForm.wedge η₁ η₂ := by
  ext x v
  have hc := SmoothForm.wedge_comm η₂ η₁ x v
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 1) = v := funext fun i ↦ by fin_cases i <;> rfl
  rw [hcast, mul_one, pow_one, neg_one_smul] at hc
  exact hc

private lemma wedge_one_pair_sq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (η₁ η₂ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge (SmoothForm.wedge η₁ η₂) (SmoothForm.wedge η₁ η₂) = 0 := by
  have h3 : SmoothForm.wedge (SmoothForm.wedge η₁ η₂) η₁ = 0 := by
    ext x v
    rw [SmoothForm.wedge_assoc_apply, wedge_one_comm η₁ η₂, map_neg, SmoothForm.neg_toRoughForm,
      Pi.neg_apply, ContinuousAlternatingMap.neg_apply, ← SmoothForm.wedge_assoc_apply η₁ η₁ η₂]
    have hv : (v ∘ Fin.cast (Nat.add_assoc 1 1 1).symm) ∘ Fin.cast (Nat.add_assoc 1 1 1) = v :=
      funext fun i ↦ rfl
    have heq : (SmoothForm.wedge (SmoothForm.wedge η₁ η₁) η₂).1 x v = 0 := by
      rw [wedge_self_one η₁, LinearMap.map_zero₂]; rfl
    rw [heq, neg_zero]
    rfl
  ext x v
  have hcast := SmoothForm.wedge_assoc_apply (SmoothForm.wedge η₁ η₂) η₁ η₂ x
    (v ∘ Fin.cast (Nat.add_assoc (1 + 1) 1 1))
  have hv :
      (v ∘ Fin.cast (Nat.add_assoc (1 + 1) 1 1)) ∘ Fin.cast (Nat.add_assoc (1 + 1) 1 1).symm =
        v := funext fun i ↦ rfl
  rw [hv, h3, LinearMap.map_zero₂] at hcast
  exact hcast.symm

/-- `β ∧ β = 0` on `HopfThreefold`. -/
theorem β_wedge_β : SmoothForm.wedge β β = 0 := by
  have hinj := (isLocalDiffeomorph_hopfProjMap.restrictScalars ℝ).mpullback_injective
    (F := ℝ) (k := 4) (by simp) (hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_hi)
  have hm : SmoothForm.mpullback hopfProjMap contMDiff_hopfProjMap_real (SmoothForm.wedge β β) =
      SmoothForm.mpullback hopfProjMap contMDiff_hopfProjMap_real 0 := by
    rw [SmoothForm.mpullback_wedge, mpullback_hopfProjMap_β, βCone_def, wedge_one_pair_sq,
      map_zero]
  apply Subtype.ext
  apply hinj
  rw [← SmoothForm.coe_mpullback _ contMDiff_hopfProjMap_real,
    ← SmoothForm.coe_mpullback _ contMDiff_hopfProjMap_real]
  exact congrArg Subtype.val hm

/-- `β^2 = 0` on `HopfThreefold`. -/
theorem β_wedgePow_two : β.wedgePow 2 = 0 := by
  rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_one_twoForm]
  exact β_wedge_β

private lemma wedgeWith_mul_self_one {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (η : SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) η η = 0 := by
  ext x v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, SmoothForm.wedgeWith_apply_one_one]
  simp [mul_comm, sub_self]

private lemma wedgeWith_mul_one_comm {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (η₁ η₂ : SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) η₂ η₁ =
      -SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) η₁ η₂ := by
  ext x v
  have hc := SmoothForm.wedgeWith_comm ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
    (fun a b ↦ by simp [mul_comm]) η₂ η₁ x v
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 1) = v := funext fun i ↦ by fin_cases i <;> rfl
  rw [hcast, mul_one, pow_one, neg_one_smul] at hc
  exact hc

private lemma smoothForm_cast_eq_self {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (h : k = k)
    (η : SmoothForm I M F k) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h η = η := by
  ext x v
  rw [SmoothForm.cast_apply]
  rfl

private lemma mapCoeff_ofReal_du_wedge_realHalfDC {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u)) =
      Complex.I • SmoothForm.wedgeWith
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).del
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)))
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u))) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let fu : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)
  have hdu : SmoothForm.mapCoeff Complex.ofRealCLM
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) = J.del fu + J.delBar fu := by
    rw [← SmoothForm.mextDerivₗ_mapCoeff, ← J.del_add_delBar_eq_mextDerivₗ]
  have hdCu : SmoothForm.mapCoeff Complex.ofRealCLM (realHalfDC E u) =
      (-(2 : ℂ)⁻¹ * Complex.I) • J.del fu + ((2 : ℂ)⁻¹ * Complex.I) • J.delBar fu := by
    rw [mapCoeff_ofReal_realHalfDC, J.dC_apply]
    ext x w
    simp only [SmoothForm.smul_toRoughForm, Submodule.coe_sub, Submodule.coe_add,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast; ring
  rw [mapCoeff_ofReal_wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u),
    hdu, hdCu]
  simp only [map_add, LinearMap.add_apply, SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right]
  rw [wedgeWith_mul_self_one (J.del fu), wedgeWith_mul_self_one (J.delBar fu),
    wedgeWith_mul_one_comm (J.del fu) (J.delBar fu)]
  ext x w
  simp only [SmoothForm.smul_toRoughForm, SmoothForm.neg_toRoughForm, Submodule.coe_add,
    ZeroMemClass.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, smul_eq_mul]
  ring

private lemma delBar_mapCoeff_du_wedge_realHalfDC {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
        (SmoothForm.mapCoeff Complex.ofRealCLM
          (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))
            (realHalfDC E u))) =
      (-Complex.I) • SmoothForm.wedgeWith
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).del
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
            (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u))))
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u))) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let fu : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)
  have hμ₁ : ∀ (c : ℂ) a b,
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) (c • a) b =
        c • ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) a b :=
    fun _ _ _ ↦ by simp [mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b,
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) a (c • b) =
        c • ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) a b :=
    fun _ _ _ ↦ by simp [mul_left_comm]
  have hleib := J.delBar_wedgeWith hμ₁ hμ₂ (J.del fu) (J.delBar fu)
  rw [mapCoeff_ofReal_du_wedge_realHalfDC u, map_smul, hleib]
  have hdd : J.delBar (J.delBar fu) = 0 :=
    SmoothAlmostComplexStructure.delBar_delBar_ofComplexManifold fu
  have hdb : J.delBar (J.del fu) = -(J.del (J.delBar fu)) :=
    SmoothAlmostComplexStructure.delBar_del_ofComplexManifold fu
  rw [hdd, hdb, LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.map_neg, LinearMap.neg_apply,
    smoothForm_cast_eq_self]
  ext x w
  simp only [SmoothForm.smul_toRoughForm, Submodule.coe_add, SmoothForm.neg_toRoughForm,
    ZeroMemClass.coe_zero, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero,
    Complex.real_smul, smul_eq_mul]
  push_cast; ring

private lemma del_delBar_mapCoeff_du_wedge_realHalfDC {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).del
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM
            (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))
              (realHalfDC E u)))) =
      (-Complex.I) • SmoothForm.wedgeWith
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).del
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
            (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u))))
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).del
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
            (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)))) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let fu : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)
  have hμ₁ : ∀ (c : ℂ) a b,
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) (c • a) b =
        c • ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) a b :=
    fun _ _ _ ↦ by simp [mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b,
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) a (c • b) =
        c • ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) a b :=
    fun _ _ _ ↦ by simp [mul_left_comm]
  have hleib := J.del_wedgeWith hμ₁ hμ₂ (J.del (J.delBar fu)) (J.delBar fu)
  rw [delBar_mapCoeff_du_wedge_realHalfDC u, map_smul, hleib]
  have hdd : J.del (J.del (J.delBar fu)) = 0 :=
    SmoothAlmostComplexStructure.del_del_ofComplexManifold (J.delBar fu)
  rw [hdd, LinearMap.map_zero₂, LinearEquiv.map_zero, smoothForm_cast_eq_self]
  ext x w
  simp only [SmoothForm.smul_toRoughForm, Submodule.coe_add, ZeroMemClass.coe_zero,
    Pi.smul_apply, Pi.add_apply, Pi.zero_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero,
    Complex.real_smul, smul_eq_mul]
  push_cast; ring

private lemma ddCForm_wedge_mextDeriv_realHalfDC {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ddCForm 2 (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u))
        (realHalfDC E u)) =
      -(SmoothForm.wedge (realIDelDelBar E u) (realIDelDelBar E u)) := by
  apply mapCoeff_ofReal_injective
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let fu : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)
  have hαC : SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.wedge (realIDelDelBar E u) (realIDelDelBar E u)) =
      SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (SmoothForm.mapCoeff Complex.ofRealCLM (realIDelDelBar E u))
        (SmoothForm.mapCoeff Complex.ofRealCLM (realIDelDelBar E u)) :=
    mapCoeff_ofReal_wedge (realIDelDelBar E u) (realIDelDelBar E u)
  rw [mapCoeff_ofReal_ddCForm, del_delBar_mapCoeff_du_wedge_realHalfDC u, map_neg, hαC,
    mapCoeff_ofReal_realIDelDelBar]
  simp only [SmoothForm.wedgeWith_bilinearRestrictScalars_smul_left,
    SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right]
  ext x w
  simp only [SmoothForm.smul_toRoughForm, SmoothForm.neg_toRoughForm, Pi.smul_apply, Pi.neg_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  ring

/-- `dd^c β = -(α ∧ α)` on `HopfThreefold`. -/
theorem ddCForm_β : ddCForm 2 β = -(SmoothForm.wedge α α) := by
  have hinj := (isLocalDiffeomorph_hopfProjMap.restrictScalars ℝ).mpullback_injective
    (F := ℝ) (k := 4) (by simp) (hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_hi)
  have hm : SmoothForm.mpullback hopfProjMap contMDiff_hopfProjMap_real (ddCForm 2 β) =
      SmoothForm.mpullback hopfProjMap contMDiff_hopfProjMap_real (-(SmoothForm.wedge α α)) := by
    rw [mpullback_ddCForm isLocalDiffeomorph_hopfProjMap.contMDiff, mpullback_hopfProjMap_β,
      map_neg, SmoothForm.mpullback_wedge, mpullback_hopfProjMap_α, αCone_def, βCone_def]
    exact ddCForm_wedge_mextDeriv_realHalfDC uCone
  apply Subtype.ext
  apply hinj
  rw [← SmoothForm.coe_mpullback _ contMDiff_hopfProjMap_real,
    ← SmoothForm.coe_mpullback _ contMDiff_hopfProjMap_real]
  exact congrArg Subtype.val hm

private lemma ddCForm_wedge_of_isClosed_of_isRealOneOne {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁_cl : σ₁.IsClosed)
    (hσ₁_type : σ₁.IsRealOneOne E) :
    ddCForm 4 (SmoothForm.wedge σ₁ σ₂) = SmoothForm.wedge σ₁ (ddCForm 2 σ₂) := by
  apply mapCoeff_ofReal_injective
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set μ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
  have hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b := fun _ _ _ ↦ by simp [μ, mul_left_comm]
  set σ₁C := SmoothForm.mapCoeff Complex.ofRealCLM σ₁
  set σ₂C := SmoothForm.mapCoeff Complex.ofRealCLM σ₂
  have hσ₁_t : σ₁C.IsOfType J 1 1 :=
    SmoothTwoForm.isRealOneOne_iff_isOfType_one_one.mp hσ₁_type
  have hσ₁_d : mextDerivₗ 𝓘(ℝ, E) 2 σ₁C = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff, (σ₁.isClosed_iff_mextDerivₗ_eq_zero).mp hσ₁_cl, map_zero]
  have hσ₁_del : J.del σ₁C = 0 := by rw [hσ₁_t.del_eq, hσ₁_d, map_zero]
  have hσ₁_dbar : J.delBar σ₁C = 0 := by rw [hσ₁_t.delBar_eq, hσ₁_d, map_zero]
  have hdb := J.delBar_wedgeWith hμ₁ hμ₂ σ₁C σ₂C
  have hdl := J.del_wedgeWith hμ₁ hμ₂ σ₁C (J.delBar σ₂C)
  rw [hσ₁_dbar, LinearMap.map_zero₂, LinearEquiv.map_zero, zero_add,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul, smoothForm_cast_eq_self] at hdb
  rw [hσ₁_del, LinearMap.map_zero₂, LinearEquiv.map_zero, zero_add,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul, smoothForm_cast_eq_self] at hdl
  rw [mapCoeff_ofReal_ddCForm, mapCoeff_ofReal_wedge σ₁ σ₂]
  change Complex.I • J.del (J.delBar (SmoothForm.wedgeWith μ σ₁C σ₂C)) =
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge σ₁ (ddCForm 2 σ₂))
  rw [hdb, hdl, ← SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right,
    ← mapCoeff_ofReal_ddCForm 2 σ₂, ← mapCoeff_ofReal_wedge σ₁ (ddCForm 2 σ₂)]

private lemma ddCForm_α_wedge_β : ddCForm 4 (SmoothForm.wedge α β) = 0 := by
  rw [ddCForm_wedge_of_isClosed_of_isRealOneOne α_isClosed α_isRealOneOne, ddCForm_β, map_neg]
  have hα3 : SmoothForm.wedge α (SmoothForm.wedge α α) = 0 := by
    ext x v
    rw [SmoothForm.wedge_comm α (SmoothForm.wedge α α) x v, α_wedge_α_wedge_α]
    simp
  rw [hα3, neg_zero]

/-- `dd^c (ω₀^2) = 0` on `HopfThreefold`. -/
theorem ddCForm_ω₀_sq : ddCForm 4 (ω₀.wedgePow 2) = 0 := by
  have hcomm : SmoothForm.wedge β α = SmoothForm.wedge α β := by
    ext x v
    have hc := SmoothForm.wedge_comm β α x v
    have hcast : v ∘ Fin.cast (Nat.add_comm 2 2) = v := funext fun i ↦ by fin_cases i <;> rfl
    rw [hcast, show 2 * 2 = 2 * 2 by rfl, show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul] at hc
    exact hc
  have hω_sq : ω₀.wedgePow 2 =
      SmoothForm.wedge α α + (SmoothForm.wedge α β + SmoothForm.wedge α β) := by
    rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_one_twoForm, ω₀_def]
    simp only [map_add, LinearMap.add_apply]
    rw [hcomm, β_wedge_β, add_zero, add_assoc]
  have hα_sq_closed : (SmoothForm.wedge α α).IsClosed := by
    rw [SmoothForm.isClosed_def, ← mem_closedForms]
    exact SmoothForm.wedge_mem_closedForms
      ((mem_closedForms 𝓘(ℝ, Fin 3 → ℂ) α).mpr (α.isClosed_def.mp α_isClosed))
      ((mem_closedForms 𝓘(ℝ, Fin 3 → ℂ) α).mpr (α.isClosed_def.mp α_isClosed))
  rw [hω_sq, ddCForm_add, ddCForm_add, ddCForm_of_isClosed hα_sq_closed, ddCForm_α_wedge_β,
    zero_add, add_zero]

/-! ### 3. Extension Lemma (`\cref{lem:extension}`) -/

/-- **Chart extension lemma (`\cref{lem:extension}`).** Any smooth function on `π⁻¹(U₀)` equal to
a constant `c` outside `π⁻¹(K)` for a compact subset `K ⊆ U₀` extends smoothly to `X`. -/
theorem exists_extension_of_contMDiffOn {K : Set (ℙ ℂ (Fin 3 → ℂ))} (hK : IsCompact K)
    (hKU : K ⊆ Projectivization.affineOpen (K := ℂ) (0 : Fin 3)) (c : ℝ)
    {f : HopfThreefold → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ f
      (hopfProjPlane ⁻¹' Projectivization.affineOpen (K := ℂ) (0 : Fin 3)))
    (hfc : ∀ p ∈ (hopfProjPlane ⁻¹' Projectivization.affineOpen (K := ℂ) (0 : Fin 3)) \
      hopfProjPlane ⁻¹' K, f p = c) :
    ∃ F : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ p ∈ hopfProjPlane ⁻¹' Projectivization.affineOpen (K := ℂ) (0 : Fin 3), F p = f p) ∧
      (∀ p ∉ hopfProjPlane ⁻¹' K, F p = c) := by
  classical
  let U₀ := Projectivization.affineOpen (K := ℂ) (0 : Fin 3)
  let V₀ := hopfProjPlane ⁻¹' U₀
  let W := (hopfProjPlane ⁻¹' K)ᶜ
  have hV₀_open : IsOpen V₀ :=
    (Projectivization.isOpen_affineOpen (K := ℂ) (0 : Fin 3)).preimage
      contMDiff_hopfProjPlane_real.continuous
  have hW_open : IsOpen W :=
    (hK.isClosed.preimage contMDiff_hopfProjPlane_real.continuous).isOpen_compl
  let Ffun : HopfThreefold → ℝ := fun p ↦ if p ∈ V₀ then f p else c
  have hF_V₀ : ∀ p ∈ V₀, Ffun p = f p := fun p hp ↦ by simp [Ffun, hp]
  have hF_W : ∀ p ∈ W, Ffun p = c := fun p hp ↦ by
    by_cases hpV : p ∈ V₀
    · simp [Ffun, hpV, hfc p ⟨hpV, hp⟩]
    · simp [Ffun, hpV]
  have hF_smooth : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ Ffun := by
    intro p
    by_cases hpV : p ∈ V₀
    · exact ((hf.congr (fun q hq ↦ (hF_V₀ q hq))).contMDiffAt (hV₀_open.mem_nhds hpV))
    · have hpW : p ∈ W := fun hpK ↦ hpV (hKU hpK)
      exact ((contMDiffOn_const (c := c)).congr (fun q hq ↦ hF_W q hq)).contMDiffAt
        (hW_open.mem_nhds hpW)
  exact ⟨⟨Ffun, hF_smooth⟩, hF_V₀, fun p hp ↦ hF_W p hp⟩

/-- **Trivialization extension corollary.** Any smooth function on `ℂ² × E` equal to a constant `c`
outside `K₀ × E` for a compact set `K₀ ⊆ ℂ²` extends smoothly to `X` along `hopfTrivMap`. -/
theorem exists_extension_hopfTrivMap {K₀ : Set (Fin 2 → ℂ)} (hK₀ : IsCompact K₀) (c : ℝ)
    {g : (Fin 2 → ℂ) × EllipticFiber → ℝ}
    (hg : ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ g)
    (hgc : ∀ ξ ∉ K₀, ∀ w : EllipticFiber, g (ξ, w) = c) :
    ∃ F : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), HopfThreefold; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ (ξ : Fin 2 → ℂ) (w : EllipticFiber), F (hopfTrivMap (ξ, w)) = g (ξ, w)) ∧
      (∀ p ∉ hopfProjPlane ⁻¹' ((affineChart (K := ℂ) 0).symm '' K₀), F p = c) := by
  classical
  let K : Set (ℙ ℂ (Fin 3 → ℂ)) := (affineChart (K := ℂ) 0).symm '' K₀
  have hK : IsCompact K := hK₀.image (contMDiff_affineChart_symm_real 0 ∞).continuous
  have hKU : K ⊆ Projectivization.affineOpen (K := ℂ) (0 : Fin 3) := by
    rintro _ ⟨ξ, _, rfl⟩
    rw [affineChart_symm_apply, Projectivization.mk_mem_affineOpen_iff]
    simp
  let f : HopfThreefold → ℝ := fun p ↦
    if hp : p ∈ Set.range hopfTrivMap then g hp.choose else c
  have hf_triv : ∀ q : (Fin 2 → ℂ) × EllipticFiber, f (hopfTrivMap q) = g q := fun q ↦ by
    have hmem : hopfTrivMap q ∈ Set.range hopfTrivMap := ⟨q, rfl⟩
    simp only [f, hmem, ↓reduceDIte]
    rw [hopfTrivMap_injective hmem.choose_spec]
  have hf_smooth : ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ f
      (hopfProjPlane ⁻¹' Projectivization.affineOpen (K := ℂ) (0 : Fin 3)) := by
    intro p hp
    rw [← range_hopfTrivMap] at hp
    obtain ⟨q, rfl⟩ := hp
    have hloc := isLocalDiffeomorph_hopfTrivMap q
    have hinv_on : ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        hloc.localInverse hloc.localInverse.source := by
      simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
        hloc.localInverse.contMDiffOn_toFun.restrictScalars ℝ
    have hinv_md : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        hloc.localInverse (hopfTrivMap q) :=
      hinv_on.contMDiffAt (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)
    have hg_comp : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞
        (g ∘ hloc.localInverse) (hopfTrivMap q) :=
      (hg (hloc.localInverse (hopfTrivMap q))).comp (hopfTrivMap q) hinv_md
    refine (hg_comp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with y hy
    conv_lhs => rw [← hloc.localInverse_right_inv hy, hf_triv]
    rfl
  have hfc : ∀ p ∈ (hopfProjPlane ⁻¹' Projectivization.affineOpen (K := ℂ) (0 : Fin 3)) \
      hopfProjPlane ⁻¹' K, f p = c := by
    rintro p ⟨hpV, hpK⟩
    rw [← range_hopfTrivMap] at hpV
    obtain ⟨⟨ξ, w⟩, rfl⟩ := hpV
    have hξ : ξ ∉ K₀ := fun hmem ↦ hpK ⟨ξ, hmem, (hopfProjPlane_hopfTrivMap ξ w).symm⟩
    rw [hf_triv, hgc ξ hξ w]
  obtain ⟨F, hFV, hFK⟩ := exists_extension_of_contMDiffOn hK hKU c hf_smooth hfc
  refine ⟨F, fun ξ w ↦ ?_, hFK⟩
  have hpV : hopfTrivMap (ξ, w) ∈
      hopfProjPlane ⁻¹' Projectivization.affineOpen (K := ℂ) (0 : Fin 3) := by
    rw [← range_hopfTrivMap]; exact ⟨(ξ, w), rfl⟩
  rw [hFV _ hpV, hf_triv]

end Papers.arxiv_2608_21053

end
