module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.GrazingStage
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Grazing Candidate Normal Part, Breakpoint Times, and Series Expansions

Formalization of the candidate normal part `\label{eq:normal_part}`, breakpoint times
`\label{eq:tau_J_cone}`, constructed multipliers `\label{eq:w_constructed}`, Step 1 identities,
and Step 3 power-series expansions from Section 3.5 and Appendix B.1
of Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon, *"Continuous-time analysis and algorithms
for linear and convex quadratic programs via exactly solvable differential inclusions"*
(`arXiv:2610.30300`).

## Main declarations

- **Definitions**: `grazingNormalPart`, `grazingTauFeas`, `grazingTauJ`, `grazingTauStar`,
  `grazingMultiplier`.
- **Step 1 identities**: `mulVec_grazingCand_of_mem`, `deriv_grazingCand_eq`,
  `grazingNormalPart_eq_neg_one_sub_nullProj`, `grazingNormalPart_mem_range_transpose`.
- **Power-series & multiplier identities**: `hasSum_intExpNegNullProjQ`, `hasSum_grazingCand_sub`,
  `hasSum_grazingNormalPart`, `grazingNormalPart_eq_mul_grazingMultiplier`.

## Source correspondence

Read against `sections/3_main-results_I.tex` (lines 286–335) and
`sections/B_appendix_proofs.tex` (lines 7–96, `arXiv:2610.30300`):
- `\label{eq:normal_part}`, Step 1: `grazingNormalPart`, `mulVec_grazingCand_of_mem`,
  `deriv_grazingCand_eq`, `grazingNormalPart_mem_range_transpose`.
- `\label{eq:tau_J_cone}`: `grazingTauFeas`, `grazingTauJ`, `grazingTauStar`.
- `\label{eq:w_constructed}`: `grazingMultiplier`, `grazingNormalPart_eq_mul_grazingMultiplier`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Pointwise
open scoped RealInnerProductSpace Topology

/-! ### Private continuity and algebraic helpers -/

private lemma cont_toLp_fun {α : Type*} : Continuous (fun v : α → ℝ ↦ WithLp.toLp 2 v) := by
  simpa using PiLp.continuous_toLp 2 (fun _ : α ↦ ℝ)

private lemma cont_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous M.toEuclideanLin :=
  M.toEuclideanLin.continuous_of_finiteDimensional

private lemma cont_quadGrad {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : Continuous (quadGrad Q c) := by
  have h : quadGrad Q c = fun z ↦ Q.toEuclideanLin z + c := funext (quadGrad_def Q c)
  rw [h]; exact (cont_toEuclideanLin Q).add continuous_const

private noncomputable def mulVecMatCLM {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun M N ↦ by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun r M ↦ by apply WithLp.ofLp_injective 2; simp }
  cont := by
    refine cont_toLp_fun.comp (continuous_pi fun i ↦ ?_)
    change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, M i j * v.ofLp j
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const

private lemma mulVecMatCLM_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) : mulVecMatCLM v M = M.toEuclideanLin v := rfl

private lemma pinv_transpose_submatrixRows_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) {v : Fin n → ℝ}
    (hv : v ∈ LinearMap.range (submatrixRows A K)ᵀ.mulVecLin) :
    (submatrixRows A K)ᵀ *ᵥ ((submatrixRows A K)ᵀ.pinv *ᵥ v) = v := by
  obtain ⟨u, rfl⟩ := hv
  change (submatrixRows A K)ᵀ *ᵥ ((submatrixRows A K)ᵀ.pinv *ᵥ ((submatrixRows A K)ᵀ *ᵥ u)) =
    (submatrixRows A K)ᵀ *ᵥ u
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

private lemma abs_div_factorial (x : ℝ) (k : ℕ) :
    |x / (k.factorial : ℝ)| = |x| / (k.factorial : ℝ) := by
  have hfac : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [abs_div, hfac]

/-! ### Candidate Normal Part, Breakpoint Times, and Step 1 Identities -/

section DefinitionsAndStep1
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

theorem one_sub_nullProj_apply_eq_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i ∈ K, (A *ᵥ v.ofLp) i = 0) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A K).toEuclideanLin v = 0 := by
  apply WithLp.ofLp_injective 2
  rw [toEuclideanLin_apply_coord, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← toEuclideanLin_apply_coord, nullProj_apply_eq_self hv, sub_self]; rfl

theorem one_sub_nullProj_transpose_mul (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) (w : K → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A K).toEuclideanLin
        ((submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 w)) =
      (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 w) := by
  apply WithLp.ofLp_injective 2
  change ((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A K) *ᵥ ((submatrixRows A K)ᵀ *ᵥ w) =
    (submatrixRows A K)ᵀ *ᵥ w
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    nullProj_mul_transpose_submatrixRows, Matrix.zero_mulVec, sub_zero]

theorem cand_notMem_lt_b (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n))
    (K : Finset (Fin m)) (hx₀ : x₀ ∈ qpPolyhedron A b) {i : Fin m}
    (hneg : i ∈ equicorrelationSet A b x₀ → (A *ᵥ (slowDirection Q A b c x₀).ofLp) i < 0) :
    ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ,
      (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i < b i := by
  let h : ℝ → ℝ := fun τ ↦ (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i - b i
  have hh_cont : Continuous h := by
    have heq : h = fun τ ↦ ⟪rowVec A i, candidateCurve Q A b c x₀ K τ⟫_ℝ - b i :=
      funext fun τ ↦ by simp [h]
    rw [heq]
    exact ((innerSL ℝ (rowVec A i)).continuous.comp
      (continuous_candidateCurve Q A b c x₀ K)).sub continuous_const
  by_cases hiE : i ∈ equicorrelationSet A b x₀
  · have hd : HasDerivAt h ((A *ᵥ (slowDirection Q A b c x₀).ofLp) i) 0 := by
      have h1 := (innerSL ℝ (rowVec A i)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_candidateCurve Q A b c x₀ K 0)
      simpa [h, expNegNullProjQ_zero] using h1.sub_const (b i)
    have hi0 : h 0 = 0 := by simp [h, mem_equicorrelationSet_iff.mp hiE]
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ⁻¹ • (h (0 + τ) - h 0) < 0 :=
      hd.tendsto_slope_zero_right.eventually (Iio_mem_nhds (hneg hiE))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev
    refine ⟨δ, hδ_pos, fun τ hτ ↦ sub_neg.mp ?_⟩
    have hslope : τ⁻¹ * h τ < 0 := by
      simpa [hi0, smul_eq_mul] using
        hδ_ball (by simpa [Real.dist_eq, abs_of_pos hτ.1] using hτ.2) hτ.1
    change h τ < 0
    simpa [mul_inv_cancel_left₀ hτ.1.ne'] using mul_neg_of_pos_of_neg hτ.1 hslope
  · have hi0 : h 0 < 0 := by
      simpa [h] using sub_neg.mpr (lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx₀ hiE)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      (hh_cont.continuousAt.tendsto.eventually (Iio_mem_nhds hi0))
    exact ⟨δ, hδ_pos, fun τ hτ ↦ sub_neg.mp
      (hδ_ball (by simpa [Real.dist_eq, abs_of_pos hτ.1] using hτ.2))⟩

/-- Normal part along `candidateCurve Q A b c x₀ K τ`:
`n_K(τ) = -∇f(y_K(τ)) - y_K'(τ)`. -/
def grazingNormalPart (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  -quadGrad Q c (candidateCurve Q A b c x₀ K τ) -
    (expNegNullProjQ Q A K τ).toEuclideanLin (slowDirection Q A b c x₀)

theorem grazingNormalPart_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) (τ : ℝ) :
    grazingNormalPart Q A b c x₀ K τ =
      -quadGrad Q c (candidateCurve Q A b c x₀ K τ) -
        (expNegNullProjQ Q A K τ).toEuclideanLin (slowDirection Q A b c x₀) := by rfl

theorem continuous_grazingNormalPart (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n))
    (K : Finset (Fin m)) : Continuous (grazingNormalPart Q A b c x₀ K) := by
  have heq : grazingNormalPart Q A b c x₀ K = fun τ ↦
      -quadGrad Q c (candidateCurve Q A b c x₀ K τ) -
        (expNegNullProjQ Q A K τ).toEuclideanLin (slowDirection Q A b c x₀) :=
    funext (grazingNormalPart_def Q A b c x₀ K)
  rw [heq]
  exact ((cont_quadGrad Q c).comp (continuous_candidateCurve Q A b c x₀ K)).neg.sub
    ((mulVecMatCLM (slowDirection Q A b c x₀)).continuous.comp
      (continuous_expNegNullProjQ Q A K))

/-- Feasibility breakpoint time `τ^K_feas(x₀)` ignoring constraints identically zero along
`candidateCurve Q A b c x₀ K` on `[0, ∞)`. -/
def grazingTauFeas (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ i ∉ K,
    (∃ s : ℝ, 0 ≤ s ∧ (A *ᵥ (candidateCurve Q A b c x₀ K s).ofLp) i ≠ b i) ∧
    (A *ᵥ (candidateCurve Q A b c x₀ K τ.toReal).ofLp) i = b i}

theorem grazingTauFeas_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) :
    grazingTauFeas Q A b c x₀ K =
      sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ i ∉ K,
        (∃ s : ℝ, 0 ≤ s ∧ (A *ᵥ (candidateCurve Q A b c x₀ K s).ofLp) i ≠ b i) ∧
        (A *ᵥ (candidateCurve Q A b c x₀ K τ.toReal).ofLp) i = b i} := by rfl

/-- Normal-cone breakpoint time `τ^K_J(x₀)`. -/
def grazingTauJ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧
    candidateCurve Q A b c x₀ K τ.toReal ∈ qpPolyhedron A b ∧
    grazingNormalPart Q A b c x₀ K τ.toReal ∉
      Optimization.normalCone (qpPolyhedron A b) (candidateCurve Q A b c x₀ K τ.toReal)}

theorem grazingTauJ_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) :
    grazingTauJ Q A b c x₀ K =
      sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧
        candidateCurve Q A b c x₀ K τ.toReal ∈ qpPolyhedron A b ∧
        grazingNormalPart Q A b c x₀ K τ.toReal ∉
          Optimization.normalCone (qpPolyhedron A b) (candidateCurve Q A b c x₀ K τ.toReal)} := by
  rfl

/-- Combined grazing breakpoint time `τ^K_*(x₀) = min(τ^K_feas(x₀), τ^K_J(x₀))`. -/
def grazingTauStar (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) : ℝ≥0∞ :=
  min (grazingTauFeas Q A b c x₀ K) (grazingTauJ Q A b c x₀ K)

theorem grazingTauStar_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (K : Finset (Fin m)) :
    grazingTauStar Q A b c x₀ K =
      min (grazingTauFeas Q A b c x₀ K) (grazingTauJ Q A b c x₀ K) := by rfl

/-- Constructed multiplier vector `w(τ)` on `K`:
`w(τ) = p_K + ∑_{r=1}^{s̄} (τ^r / r!) η^(r)_K + (A_Kᵀ)† ρ(τ)`. -/
def grazingMultiplier (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) (τ : ℝ) :
    grazingActiveSet Q A (slowDirection Q A b c x₀) (activeSet p₀)
      (grazingSet Q A b c x₀ p₀) → ℝ :=
  let d₀ := slowDirection Q A b c x₀
  let J := activeSet p₀
  let G := grazingSet Q A b c x₀ p₀
  let K := grazingActiveSet Q A d₀ J G
  let sBar := grazingStopStage Q A d₀ J G
  let base : K → ℝ := fun j ↦
    p₀ j.1 + ∑ r ∈ Finset.Icc 1 sBar, (τ ^ r / (r.factorial : ℝ)) * grazingEta Q A d₀ J G r j.1
  let ρ : EuclideanSpace ℝ (Fin n) :=
    grazingNormalPart Q A b c x₀ K τ - (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 base)
  fun j ↦ base j + ((submatrixRows A K)ᵀ.pinv *ᵥ ρ.ofLp) j

theorem grazingMultiplier_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) (τ : ℝ) :
    grazingMultiplier Q A b c x₀ p₀ τ =
      let d₀ := slowDirection Q A b c x₀
      let J := activeSet p₀
      let G := grazingSet Q A b c x₀ p₀
      let K := grazingActiveSet Q A d₀ J G
      let sBar := grazingStopStage Q A d₀ J G
      let base : K → ℝ := fun j ↦
        p₀ j.1 + ∑ r ∈ Finset.Icc 1 sBar,
          (τ ^ r / (r.factorial : ℝ)) * grazingEta Q A d₀ J G r j.1
      let ρ : EuclideanSpace ℝ (Fin n) :=
        grazingNormalPart Q A b c x₀ K τ -
          (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 base)
      fun j ↦ base j + ((submatrixRows A K)ᵀ.pinv *ᵥ ρ.ofLp) j := by rfl

/-- Step 1(a): constraints in `K ⊆ E(x₀)` stay active along `candidateCurve` when
`∀ i ∈ K, [A d(x₀)]_i = 0`. -/
theorem mulVec_grazingCand_of_mem {K : Finset (Fin m)} (hKE : K ⊆ equicorrelationSet A b x₀)
    (hdK : ∀ i ∈ K, (A *ᵥ (slowDirection Q A b c x₀).ofLp) i = 0) (τ : ℝ) :
    ∀ i ∈ K, (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i = b i :=
  mulVec_candidateCurve_eq_b Q A b c x₀ hKE hdK τ

/-- Step 1(b): velocity identity `y_K'(τ) = -P^⊥_K ∇f(y_K(τ))`. -/
theorem deriv_grazingCand_eq (hx₀ : x₀ ∈ qpPolyhedron A b) (hp₀ : IsNNLSSolution Q A b c x₀ p₀)
    {K : Finset (Fin m)} (hJK : activeSet p₀ ⊆ K)
    (hdK : ∀ i ∈ K, (A *ᵥ (slowDirection Q A b c x₀).ofLp) i = 0) (τ : ℝ) :
    (expNegNullProjQ Q A K τ).toEuclideanLin (slowDirection Q A b c x₀) =
      -(nullProj A K).toEuclideanLin (quadGrad Q c (candidateCurve Q A b c x₀ K τ)) :=
  expNegNullProjQ_slowDirection_eq_neg_nullProj_quadGrad hx₀ hp₀ hJK hdK τ

/-- Step 1(c): `n_K(τ) = -(I - P^⊥_K) ∇f(y_K(τ))`. -/
theorem grazingNormalPart_eq_neg_one_sub_nullProj (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsNNLSSolution Q A b c x₀ p₀) {K : Finset (Fin m)} (hJK : activeSet p₀ ⊆ K)
    (hdK : ∀ i ∈ K, (A *ᵥ (slowDirection Q A b c x₀).ofLp) i = 0) (τ : ℝ) :
    grazingNormalPart Q A b c x₀ K τ =
      -((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A K).toEuclideanLin
        (quadGrad Q c (candidateCurve Q A b c x₀ K τ)) := by
  rw [grazingNormalPart_def, deriv_grazingCand_eq hx₀ hp₀ hJK hdK τ]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_neg, WithLp.ofLp_neg,
    toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- Step 1(d): `n_K(τ)` lies in `range (A_K)ᵀ` for every `τ`. -/
theorem grazingNormalPart_mem_range_transpose (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsNNLSSolution Q A b c x₀ p₀) {K : Finset (Fin m)} (hJK : activeSet p₀ ⊆ K)
    (hdK : ∀ i ∈ K, (A *ᵥ (slowDirection Q A b c x₀).ofLp) i = 0) (τ : ℝ) :
    (grazingNormalPart Q A b c x₀ K τ).ofLp ∈ LinearMap.range (submatrixRows A K)ᵀ.mulVecLin := by
  have hn := grazingNormalPart_eq_neg_one_sub_nullProj hx₀ hp₀ hJK hdK τ
  have horth : (grazingNormalPart Q A b c x₀ K τ) ∈
      (LinearMap.ker (submatrixRows A K).toEuclideanLin)ᗮ := by
    intro w hw
    have hw_ker : ∀ i ∈ K, (A *ᵥ w.ofLp) i = 0 := fun i hi ↦ by
      simpa using congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hw)) ⟨i, hi⟩
    have hw_proj := one_sub_nullProj_apply_eq_zero A K hw_ker
    have hsymm : ((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A K).IsSymm :=
      Matrix.isSymm_one.sub (isSymm_nullProj A K)
    rw [hn, inner_neg_right, isSymm_toEuclideanLin hsymm, hw_proj, inner_zero_left, neg_zero]
  have hrange : (LinearMap.ker (submatrixRows A K).toEuclideanLin)ᗮ =
      LinearMap.range (submatrixRows A K)ᵀ.toEuclideanLin := by
    have hadj : LinearMap.adjoint (submatrixRows A K).toEuclideanLin =
        (submatrixRows A K)ᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← hadj]; exact (submatrixRows A K).toEuclideanLin.orthogonal_ker
  rw [hrange] at horth
  obtain ⟨u, hu⟩ := horth
  exact ⟨u.ofLp, congrArg WithLp.ofLp hu⟩

end DefinitionsAndStep1

/-! ### Step 3 Power Series and Constructed Multipliers -/

section Step3Series
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

/-- Power-series `HasSum` for the integrated propagator `M_K(τ) v`:
`M_K(τ) v = ∑' k, (τ^{k+1} / (k+1)!) • (-P^⊥_K Q)^k v`. -/
theorem hasSum_intExpNegNullProjQ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    HasSum (fun k : ℕ ↦ (τ ^ (k + 1) / ((k + 1).factorial : ℝ)) •
      ((-(nullProj A K * Q)) ^ k).toEuclideanLin v)
      ((intExpNegNullProjQ Q A K τ).toEuclideanLin v) := by
  let M : Matrix (Fin n) (Fin n) ℝ := -(nullProj A K * Q)
  let F : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    ∑' k : ℕ, (t ^ (k + 1) / ((k + 1).factorial : ℝ)) • (M ^ k).toEuclideanLin v
  let G : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (intExpNegNullProjQ Q A K t).toEuclideanLin v - F t
  have hnorm_bound : ∀ k : ℕ, ‖(M ^ k).toEuclideanLin v‖ ≤ opNormMat M ^ k * ‖v‖ := fun k ↦ by
    induction k with
    | zero =>
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
        apply WithLp.ofLp_injective 2; simp
      rw [pow_zero, h1, pow_zero, one_mul]
    | succ k ih =>
      have hcomp : (M ^ (k + 1)).toEuclideanLin v =
          M.toEuclideanLin ((M ^ k).toEuclideanLin v) := by
        apply WithLp.ofLp_injective 2
        rw [pow_succ', toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
          toEuclideanLin_apply_coord, Matrix.mulVec_mulVec]
      rw [hcomp, pow_succ', mul_assoc]
      exact (norm_toEuclideanLin_le_opNormMat M _).trans
        (mul_le_mul_of_nonneg_left ih (opNormMat_nonneg M))
  have hM_nn : 0 ≤ opNormMat M := opNormMat_nonneg M
  have hF_deriv : ∀ t : ℝ, HasDerivAt F ((expNegNullProjQ Q A K t).toEuclideanLin v) t :=
    fun t ↦ by
      let u : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k s ↦
        (s ^ (k + 1) / ((k + 1).factorial : ℝ)) • (M ^ k).toEuclideanLin v
      let u' : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k s ↦
        (s ^ k / (k.factorial : ℝ)) • (M ^ k).toEuclideanLin v
      let R : ℝ := max (|t| + 1) 1
      let bound : ℕ → ℝ := fun k ↦ (R ^ k / (k.factorial : ℝ)) * ‖v‖ * opNormMat M ^ k
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hu_deriv : ∀ (k : ℕ) (s : ℝ), s ∈ ball t 1 → HasDerivAt (u k) (u' k s) s :=
        fun k s _ ↦ by
          have hs : HasDerivAt (fun r : ℝ ↦ r ^ (k + 1) / ((k + 1).factorial : ℝ))
              ((k.factorial : ℝ)⁻¹ * s ^ k) s := by
            have hp := (hasDerivAt_pow (k + 1) s).div_const ((k + 1).factorial : ℝ)
            refine hp.congr_deriv ?_
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            field_simp [hk1, hkf]
          exact (hs.smul_const ((M ^ k).toEuclideanLin v)).congr_deriv (by
            simp only [u', div_eq_mul_inv, mul_comm (s ^ k)])
      have hbound : ∀ (k : ℕ) (s : ℝ), s ∈ ball t 1 → ‖u' k s‖ ≤ bound k := fun k s hs ↦ by
        have hs_abs : |s| ≤ R := by
          have h1 : |s| ≤ |t| + 1 := by
            rw [mem_ball, Real.dist_eq] at hs; linarith [abs_sub_abs_le_abs_sub s t]
          exact h1.trans (le_max_left _ _)
        have hpow : |s ^ k| ≤ R ^ k := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs k
        calc ‖u' k s‖ = |s ^ k / (k.factorial : ℝ)| * ‖(M ^ k).toEuclideanLin v‖ := norm_smul _ _
          _ = (|s ^ k| / (k.factorial : ℝ)) * ‖(M ^ k).toEuclideanLin v‖ := by
              rw [abs_div_factorial]
          _ ≤ (R ^ k / (k.factorial : ℝ)) * (opNormMat M ^ k * ‖v‖) :=
              mul_le_mul (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) (hnorm_bound k)
                (norm_nonneg _) (by positivity)
          _ = bound k := by ring
      have hsumm_bound : Summable bound := by
        have heq : bound = fun k ↦ ‖v‖ * ((R * opNormMat M) ^ k / (k.factorial : ℝ)) := by
          ext k; simp only [bound, mul_pow]; ring
        rw [heq]; exact (Real.summable_pow_div_factorial (R * opNormMat M)).mul_left _
      have hsumm_ut : Summable (fun k ↦ u k t) := by
        refine Summable.of_norm_bounded (g := fun k ↦
            R * ((R * opNormMat M) ^ k / (k.factorial : ℝ)) * ‖v‖)
          (((Real.summable_pow_div_factorial (R * opNormMat M)).mul_left R).mul_right ‖v‖)
          fun k ↦ ?_
        have htR : |t| ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
        have hpow : |t ^ (k + 1)| ≤ R ^ (k + 1) := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) htR (k + 1)
        have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
        rw [norm_smul, Real.norm_eq_abs, abs_div_factorial]
        calc (|t ^ (k + 1)| / ((k + 1).factorial : ℝ)) * ‖(M ^ k).toEuclideanLin v‖
            ≤ (R ^ (k + 1) / (k.factorial : ℝ)) * (opNormMat M ^ k * ‖v‖) :=
              mul_le_mul (div_le_div₀ (by positivity) hpow
                (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac)
                (hnorm_bound k) (norm_nonneg _) (by positivity)
          _ = R * ((R * opNormMat M) ^ k / (k.factorial : ℝ)) * ‖v‖ := by
              rw [pow_succ', mul_pow]; ring
      have hhas_sum : HasSum (fun k ↦ u' k t) ((expNegNullProjQ Q A K t).toEuclideanLin v) := by
        have h1 := (hasSum_expNegNullProjQ Q A K t).mapL (mulVecMatCLM v)
        refine h1.congr_fun fun k ↦ ?_
        have hpow_neg : (-t • (nullProj A K * Q)) ^ k = t ^ k • M ^ k := by
          calc (-t • (nullProj A K * Q)) ^ k = (t • M) ^ k := by rw [neg_smul, smul_neg]
            _ = t ^ k • M ^ k := smul_pow t M k
        simp only [u', mulVecMatCLM_apply, hpow_neg, map_smul, smul_smul, div_eq_mul_inv,
          mul_comm (t ^ k)]
      have hfd := hasDerivAt_tsum_of_isPreconnected hsumm_bound Metric.isOpen_ball
        (convex_ball t 1).isPreconnected hu_deriv hbound (mem_ball_self zero_lt_one)
        hsumm_ut (mem_ball_self zero_lt_one)
      rwa [hhas_sum.tsum_eq] at hfd
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (intExpNegNullProjQ Q A K s).toEuclideanLin v)
        ((expNegNullProjQ Q A K t).toEuclideanLin v) t := by
      have hcomp : HasDerivAt (fun s ↦ (intExpNegNullProjQ Q A K s) *ᵥ v.ofLp)
          ((expNegNullProjQ Q A K t) *ᵥ v.ofLp) t := by
        have hi := hasDerivAt_intExpNegNullProjQ Q A K t
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        simpa [Matrix.mulVec, dotProduct] using
          HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
            ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hi i) j).mul_const (v.ofLp j))
      let equivCLM := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
      have he := equivCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      change HasDerivAt (equivCLM ∘ fun s ↦ (intExpNegNullProjQ Q A K s) *ᵥ v.ofLp)
        (equivCLM ((expNegNullProjQ Q A K t) *ᵥ v.ofLp)) t at he
      exact he
    simpa [G] using h1.fun_sub (hF_deriv t)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hG_deriv t).differentiableAt)
    (fun t ↦ (hG_deriv t).deriv) τ 0
  have hF0 : F 0 = 0 := by simp [F]
  have hG0 : G 0 = 0 := by simp [G, hF0]
  rw [sub_eq_zero.mp (hconst.trans hG0)]
  refine (Summable.of_norm ?_).hasSum
  have hbd : Summable fun k : ℕ ↦
      (|τ| ^ (k + 1) / ((k + 1).factorial : ℝ)) * (opNormMat M ^ k * ‖v‖) := by
    have heq : (fun k : ℕ ↦ (|τ| ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          (opNormMat M ^ k * ‖v‖)) =
        fun k : ℕ ↦ (|τ| * ‖v‖) * ((|τ| * opNormMat M) ^ k / ((k + 1).factorial : ℝ)) := by
      ext k; rw [mul_pow, pow_succ']; ring
    have hdom' : Summable fun k : ℕ ↦
        (|τ| * ‖v‖) * ((|τ| * opNormMat M) ^ k / ((k + 1).factorial : ℝ)) := by
      have hτ_nn : 0 ≤ |τ| := abs_nonneg τ
      refine ((Real.summable_pow_div_factorial (|τ| * opNormMat M)).mul_left
        (|τ| * ‖v‖)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
          (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))) (by positivity)
    rwa [heq]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbd
  rw [norm_smul, Real.norm_eq_abs, abs_div_factorial, abs_pow]
  exact mul_le_mul_of_nonneg_left (hnorm_bound k) (by positivity)

/-- Series expansion of `[A y_K(τ)]_i - b_i` for `i ∈ E(x₀)` using `d_k = (-P^⊥_K Q)^k d₀`:
`[A y_K(τ)]_i - b_i = ∑' k, (τ^{k+1}/(k+1)!) * [A d_k]_i`. -/
theorem hasSum_grazingCand_sub {i : Fin m} (hiE : i ∈ equicorrelationSet A b x₀) (τ : ℝ) :
    let d₀ := slowDirection Q A b c x₀
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A d₀ J G
    HasSum (fun k : ℕ ↦ (τ ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (A *ᵥ (grazingDir Q A d₀ J G k).ofLp) i)
      ((A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i - b i) := by
  intro d₀ J G K
  have hJG : Disjoint J G := by
    rw [Finset.disjoint_right]; intro j hj; exact (mem_grazingSet_iff.mp hj).2.1
  have hcand : (A *ᵥ (candidateCurve Q A b c x₀ K τ).ofLp) i - b i =
      ⟪rowVec A i, (intExpNegNullProjQ Q A K τ).toEuclideanLin d₀⟫_ℝ := by
    rw [candidateCurve_def, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply,
      mem_equicorrelationSet_iff.mp hiE, add_sub_cancel_left, inner_rowVec_left]
  rw [hcand]
  have h1 := (hasSum_intExpNegNullProjQ Q A K d₀ τ).mapL (innerSL ℝ (rowVec A i))
  refine h1.congr_fun fun k ↦ ?_
  dsimp only [K]
  simp only [innerSL_apply_apply, inner_smul_right, grazingDir_eq_pow_neg_nullProj_mul hJG k,
    inner_rowVec_left]

/-- Series expansion of the normal part `n_K(τ)` in terms of `p₀` and `η^(r)` via
`\label{lem:final_set}` and `grazingDir_eq_pow_neg_nullProj_mul`. -/
theorem hasSum_grazingNormalPart (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) (τ : ℝ) :
    let d₀ := slowDirection Q A b c x₀
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A d₀ J G
    HasSum (fun r : ℕ ↦
        if r = 0 then (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : K ↦ p₀ j.1))
        else (τ ^ r / (r.factorial : ℝ)) •
          (submatrixRows A K)ᵀ.toEuclideanLin
            (WithLp.toLp 2 (fun j : K ↦ grazingEta Q A d₀ J G r j.1)))
      (grazingNormalPart Q A b c x₀ K τ) := by
  intro d₀ J G K
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have hp₀_nonneg := (isNNLSFeasible_iff.mp (isNNLSSolution_iff.mp hp₀_sol).1).1
  have hJG : Disjoint J G := by
    rw [Finset.disjoint_right]; intro j hj; exact (mem_grazingSet_iff.mp hj).2.1
  have hJK : J ⊆ K := subset_grazingActiveSet Q A d₀ J G
  have hdK : ∀ i ∈ K, (A *ᵥ d₀.ofLp) i = 0 := fun i hiK ↦ by
    rcases Finset.mem_union.mp (grazingActiveSet_subset Q A d₀ J G hiK) with hiJ | hiG
    · exact nnls_kkt_active_zero hx₀ hp₀_sol hiJ
    · exact (mem_grazingSet_iff.mp hiG).2.2
  let P : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A K
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -(P * Q).toEuclideanLin.toContinuousLinearMap
  have hgrad0 : -P.toEuclideanLin (quadGrad Q c x₀) =
      (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : K ↦ p₀ j.1)) := by
    have hsn : -quadGrad Q c x₀ = d₀ + Aᵀ.toEuclideanLin (WithLp.toLp 2 p₀) := by
      dsimp only [d₀]; rw [slowDirection_eq_of_isNNLSSolution hx₀ hp₀_sol]; abel
    have hT := transpose_toEuclideanLin_eq_submatrixRows A K p₀ fun i hi ↦
      eq_zero_of_notMem_activeSet hp₀_nonneg fun hiJ ↦ hi (hJK hiJ)
    change -P.toEuclideanLin (quadGrad Q c x₀) = _
    rw [← map_neg P.toEuclideanLin, hsn, map_add, hT,
      show P.toEuclideanLin d₀ = 0 from one_sub_nullProj_apply_eq_zero A K hdK, zero_add]
    exact one_sub_nullProj_transpose_mul A K (fun j : K ↦ p₀ j.1)
  have hL_step : ∀ k : ℕ, L (((-(nullProj A K * Q)) ^ k).toEuclideanLin d₀) =
      (submatrixRows A K)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (fun j : K ↦ grazingEta Q A d₀ J G (k + 1) j.1)) := fun k ↦ by
    have hlem := lem_final_set (Q := Q) (A := A) (d₀ := d₀) hJG (Nat.succ_pos k)
    have hdec := hlem.2.2.2.1 _ (grazingEta_mem hJG (k + 1))
    rw [Nat.succ_sub_one, grazingDir_eq_pow_neg_nullProj_mul hJG k] at hdec
    have hPT :=
      one_sub_nullProj_transpose_mul A K (fun j : K ↦ grazingEta Q A d₀ J G (k + 1) j.1)
    have h1 := congrArg P.toEuclideanLin hdec
    rw [map_add, show P.toEuclideanLin (grazingStageZ Q A d₀ J G (k + 1)) = 0 from
      one_sub_nullProj_apply_eq_zero A K hlem.2.2.1, zero_add] at h1
    change P.toEuclideanLin _ = _ at hPT
    rw [hPT] at h1
    calc L (((-(nullProj A K * Q)) ^ k).toEuclideanLin d₀)
        = P.toEuclideanLin
            (-Q.toEuclideanLin (((-(nullProj A K * Q)) ^ k).toEuclideanLin d₀)) := by
          apply WithLp.ofLp_injective 2
          change -((P * Q) *ᵥ _) = P *ᵥ (-(Q *ᵥ _))
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      _ = _ := h1
  have hcand_split : grazingNormalPart Q A b c x₀ K τ =
      -P.toEuclideanLin (quadGrad Q c x₀) +
        L ((intExpNegNullProjQ Q A K τ).toEuclideanLin d₀) := by
    rw [grazingNormalPart_eq_neg_one_sub_nullProj hx₀ hp₀_sol hJK hdK τ,
      candidateCurve_def, quadGrad_add, map_add, neg_add]
    congr 1; apply WithLp.ofLp_injective 2
    change -(P *ᵥ (Q *ᵥ _)) = -((P * Q) *ᵥ _); rw [Matrix.mulVec_mulVec]
  have hsum_L' : HasSum (fun k : ℕ ↦ (τ ^ (k + 1) / ((k + 1).factorial : ℝ)) •
      (submatrixRows A K)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (fun j : K ↦ grazingEta Q A d₀ J G (k + 1) j.1)))
      (L ((intExpNegNullProjQ Q A K τ).toEuclideanLin d₀)) :=
    ((hasSum_intExpNegNullProjQ Q A K d₀ τ).mapL L).congr_fun fun k ↦ by
      simp only [map_smul, hL_step k]
  rw [hcand_split, hgrad0]
  exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hsum_L')

/-- Pseudoinverse multiplier identity `\label{eq:w_constructed}`:
`A_Kᵀ w(τ) = n_K(τ)` for every `τ : ℝ`. -/
theorem grazingNormalPart_eq_mul_grazingMultiplier (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) (τ : ℝ) :
    let d₀ := slowDirection Q A b c x₀
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A d₀ J G
    grazingNormalPart Q A b c x₀ K τ =
      (submatrixRows A K)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (grazingMultiplier Q A b c x₀ p₀ τ)) := by
  intro d₀ J G K
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have hJK : J ⊆ K := subset_grazingActiveSet Q A d₀ J G
  have hdK : ∀ i ∈ K, (A *ᵥ d₀.ofLp) i = 0 := fun i hiK ↦ by
    rcases Finset.mem_union.mp (grazingActiveSet_subset Q A d₀ J G hiK) with hiJ | hiG
    · exact nnls_kkt_active_zero hx₀ hp₀_sol hiJ
    · exact (mem_grazingSet_iff.mp hiG).2.2
  let sBar := grazingStopStage Q A d₀ J G
  let base : K → ℝ := fun j ↦
    p₀ j.1 + ∑ r ∈ Finset.Icc 1 sBar, (τ ^ r / (r.factorial : ℝ)) * grazingEta Q A d₀ J G r j.1
  let ρ : EuclideanSpace ℝ (Fin n) :=
    grazingNormalPart Q A b c x₀ K τ - (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 base)
  have hρ_range : ρ.ofLp ∈ LinearMap.range (submatrixRows A K)ᵀ.mulVecLin :=
    Submodule.sub_mem _ (grazingNormalPart_mem_range_transpose hx₀ hp₀_sol hJK hdK τ)
      ⟨base, rfl⟩
  have hpinv := pinv_transpose_submatrixRows_mulVec A K hρ_range
  apply WithLp.ofLp_injective 2
  rw [grazingMultiplier_def]
  change (grazingNormalPart Q A b c x₀ K τ).ofLp =
    (submatrixRows A K)ᵀ *ᵥ (base + (submatrixRows A K)ᵀ.pinv *ᵥ ρ.ofLp)
  rw [Matrix.mulVec_add, hpinv]; simp [ρ]

end Step3Series

end Papers.arxiv_2610_30300
