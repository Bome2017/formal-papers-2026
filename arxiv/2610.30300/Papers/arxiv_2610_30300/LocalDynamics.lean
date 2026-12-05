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

public import Papers.arxiv_2610_30300.LocalPropagator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local Solution, Continuation, and Breakpoint Jump for the Slow System

Formalization of the local `(SCC)` solution theorem, continuation and right-derivative
discontinuity criterion, and closed-form breakpoint formula for `Q = t • 1` from Section 3
(`\label{sec:results_I}`, Sections 3.2–3.4) of Gabriel P. Langlois, Akwum Onwunta, and
Jérôme Darbon, *"Continuous-time analysis and algorithms for linear and convex quadratic
programs via exactly solvable differential inclusions"* (`arXiv:2610.30300`).

## Main declarations

- **Local solution under `(LI)` and `(SCC)`**:
  `localMultipliers`, `localMultipliers_def`, `localMultipliers_zero`, `tauFeasSCC`,
  `tauFeasSCC_def`, `tauJSCC`, `tauJSCC_def`, `tauStarSCC`, `tauStarSCC_def`,
  `thm_local_solution`, `slowSolution_toReal_tauStarSCC`.
- **Continuation and breakpoint jump**: `prop_continuation`.
- **Closed-form breakpoint for `Q = t • 1`**: `deltaTI`,
  `deltaTI_def`, `deltaTI_zero`, `deltaTI_zero_left`, `deltaTI_of_ne_zero`, `one_sub_mul_deltaTI`,
  `hasDerivAt_deltaTI`, `deltaTI_nonneg`, `deltaTI_pos`, `deltaTI_strictMono`,
  `deltaTI_neg_log_div`, `expNegNullProjQ_smul_one_apply`, `intExpNegNullProjQ_smul_one_apply`,
  `candidateCurve_smul_one`, `tauJSCC_smul_one_eq_top`, `tauFeasSCC_smul_one_ne_top_iff`,
  `tauStarSCC_smul_one_eq`, `slowSolution_smul_one`, `tendsto_slowSolution_smul_one`,
  `tendsto_quadFun_smul_one_zero`.

## Source correspondence

Read against `sections/3_main-results_I.tex`
(`arXiv:2610.30300`, lines 140–285):
- `\label{eq:w_mexp}`–`\label{eq:tau_star}`,
  `\label{eq:local_simple_ode}`–`\label{eq:local_multipliers}`: `localMultipliers`, `tauFeasSCC`,
  `tauJSCC`, `tauStarSCC`, `thm_local_solution`, `slowSolution_toReal_tauStarSCC`.
- `\label{prop:continuation}`, `\label{eq:discontinuity}`: `prop_continuation`.
- `\label{eq:x_Q_equals_t_id}`, `\label{eq:exact_bp_time_qid}`: `deltaTI`, `deltaTI_pos`,
  `deltaTI_strictMono`, `expNegNullProjQ_smul_one_apply`, `intExpNegNullProjQ_smul_one_apply`,
  `candidateCurve_smul_one`, `tauJSCC_smul_one_eq_top`, `tauFeasSCC_smul_one_ne_top_iff`,
  `tauStarSCC_smul_one_eq`, `slowSolution_smul_one`, `tendsto_slowSolution_smul_one`,
  `tendsto_quadFun_smul_one_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Private helpers -/

private lemma cont_toLp_fun {α : Type*} : Continuous (fun v : α → ℝ ↦ WithLp.toLp 2 v) := by
  simpa using PiLp.continuous_toLp 2 (fun _ : α ↦ ℝ)

private lemma cont_ofLp_fun {α : Type*} : Continuous (fun v : EuclideanSpace ℝ α ↦ v.ofLp) := by
  simpa using PiLp.continuous_ofLp 2 (fun _ : α ↦ ℝ)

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
    (M : Matrix (Fin n) (Fin n) ℝ) :
    mulVecMatCLM v M = M.toEuclideanLin v := rfl

/-! ### Section 3.2 (cont.): Local Multipliers, Breakpoint Times, and Theorem 3.1 -/

section LocalSolutionSCC
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

/-- Local active multipliers `w(τ)` along the `(SCC)` candidate curve. -/
def localMultipliers (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) (τ : ℝ) :
    activeSet p₀ → ℝ :=
  fun j ↦
    p₀ j.1 -
      (((submatrixRows A (activeSet p₀) * (submatrixRows A (activeSet p₀))ᵀ)⁻¹ *
        submatrixRows A (activeSet p₀)) *ᵥ
        (Q.toEuclideanLin
          ((intExpNegNullProjQ Q A (activeSet p₀) τ).toEuclideanLin
            (slowDirection Q A b c x₀))).ofLp) j

/-- Definitional expansion of `localMultipliers`. -/
theorem localMultipliers_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) (τ : ℝ) :
    localMultipliers Q A b c x₀ p₀ τ =
      fun j ↦
        p₀ j.1 -
          (((submatrixRows A (activeSet p₀) * (submatrixRows A (activeSet p₀))ᵀ)⁻¹ *
            submatrixRows A (activeSet p₀)) *ᵥ
            (Q.toEuclideanLin
              ((intExpNegNullProjQ Q A (activeSet p₀) τ).toEuclideanLin
                (slowDirection Q A b c x₀))).ofLp) j := by
  ext j; rw [localMultipliers]

/-- Initial value of `localMultipliers` at `τ = 0`. -/
@[simp] theorem localMultipliers_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n))
    (p₀ : Fin m → ℝ) (j : activeSet p₀) :
    localMultipliers Q A b c x₀ p₀ 0 j = p₀ j.1 := by
  simp [localMultipliers_def]

/-- Feasibility breakpoint time `τ_feas(x₀, p₀)`. -/
def tauFeasSCC (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ i ∉ activeSet p₀,
    (A *ᵥ (candidateCurve Q A b c x₀ (activeSet p₀) τ.toReal).ofLp) i = b i}

/-- Definitional expansion of `tauFeasSCC`. -/
theorem tauFeasSCC_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) :
    tauFeasSCC Q A b c x₀ p₀ =
      sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ i ∉ activeSet p₀,
        (A *ᵥ (candidateCurve Q A b c x₀ (activeSet p₀) τ.toReal).ofLp) i = b i} := by
  rw [tauFeasSCC]

/-- Active-set breakpoint time `τ_J(x₀, p₀)`. -/
def tauJSCC (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ j : activeSet p₀,
    localMultipliers Q A b c x₀ p₀ τ.toReal j < 0}

/-- Definitional expansion of `tauJSCC`. -/
theorem tauJSCC_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) :
    tauJSCC Q A b c x₀ p₀ =
      sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ j : activeSet p₀,
        localMultipliers Q A b c x₀ p₀ τ.toReal j < 0} := by
  rw [tauJSCC]

/-- Combined local breakpoint time `τ_*(x₀, p₀) = min(τ_feas(x₀, p₀), τ_J(x₀, p₀))`. -/
def tauStarSCC (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) : ℝ≥0∞ :=
  min (tauFeasSCC Q A b c x₀ p₀) (tauJSCC Q A b c x₀ p₀)

/-- Definitional expansion of `tauStarSCC`. -/
theorem tauStarSCC_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (p₀ : Fin m → ℝ) :
    tauStarSCC Q A b c x₀ p₀ =
      min (tauFeasSCC Q A b c x₀ p₀) (tauJSCC Q A b c x₀ p₀) := by
  rw [tauStarSCC]

private lemma continuous_localMultipliers (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n))
    (p₀ : Fin m → ℝ) (j : activeSet p₀) :
    Continuous (fun τ ↦ localMultipliers Q A b c x₀ p₀ τ j) := by
  let M : Matrix (activeSet p₀) (Fin n) ℝ :=
    (submatrixRows A (activeSet p₀) * (submatrixRows A (activeSet p₀))ᵀ)⁻¹ *
      submatrixRows A (activeSet p₀)
  have h1 : Continuous fun τ : ℝ ↦
      (intExpNegNullProjQ Q A (activeSet p₀) τ).toEuclideanLin (slowDirection Q A b c x₀) :=
    (mulVecMatCLM (slowDirection Q A b c x₀)).continuous.comp
      (continuous_intExpNegNullProjQ Q A (activeSet p₀))
  have h2 : Continuous fun τ : ℝ ↦
      (M *ᵥ (Q.toEuclideanLin ((intExpNegNullProjQ Q A (activeSet p₀) τ).toEuclideanLin
        (slowDirection Q A b c x₀))).ofLp) j :=
    (continuous_apply j).comp (M.mulVecLin.continuous_of_finiteDimensional.comp
      (cont_ofLp_fun.comp ((cont_toEuclideanLin Q).comp h1)))
  exact continuous_const.sub h2

private lemma candidateCurve_lt_b_of_notMem (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hscc : SatisfiesSCC Q A b c x₀ p₀) :
    ∃ δ > 0, ∀ i ∉ activeSet p₀, ∀ τ ∈ Ioo (0 : ℝ) δ,
      (A *ᵥ (candidateCurve Q A b c x₀ (activeSet p₀) τ).ofLp) i < b i := by
  rw [satisfiesSCC_iff] at hscc
  let h : Fin m → ℝ → ℝ :=
    fun i τ ↦ (A *ᵥ (candidateCurve Q A b c x₀ (activeSet p₀) τ).ofLp) i - b i
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦ by
    have heq : h i = fun τ ↦
        ⟪rowVec A i, candidateCurve Q A b c x₀ (activeSet p₀) τ⟫_ℝ - b i :=
      funext fun τ ↦ by simp [h]
    rw [heq]
    exact ((innerSL ℝ (rowVec A i)).continuous.comp
      (continuous_candidateCurve Q A b c x₀ (activeSet p₀))).sub continuous_const
  have hh_deriv : ∀ i, HasDerivAt (h i) ((A *ᵥ (slowDirection Q A b c x₀).ofLp) i) 0 :=
    fun i ↦ by
      have hd := (innerSL ℝ (rowVec A i)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_candidateCurve Q A b c x₀ (activeSet p₀) 0)
      simpa [h, expNegNullProjQ_zero] using hd.sub_const (b i)
  have hδi : ∀ i : Fin m, i ∉ activeSet p₀ → ∃ δi > 0, ∀ τ ∈ Ioo (0 : ℝ) δi, h i τ < 0 := by
    intro i hi
    by_cases hiE : i ∈ equicorrelationSet A b x₀
    · have hi0 : h i 0 = 0 := by simp [h, mem_equicorrelationSet_iff.mp hiE]
      have hderiv_neg := hscc i (Finset.mem_sdiff.mpr ⟨hiE, hi⟩)
      have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ⁻¹ • (h i (0 + τ) - h i 0) < 0 :=
        (hh_deriv i).tendsto_slope_zero_right.eventually (Iio_mem_nhds hderiv_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δi, hδi_pos, hδi_ball⟩ := hev
      refine ⟨δi, hδi_pos, fun τ hτ ↦ ?_⟩
      have hslope : τ⁻¹ * h i τ < 0 := by
        simpa [hi0, smul_eq_mul] using
          hδi_ball (by simpa [Real.dist_eq, abs_of_pos hτ.1] using hτ.2) hτ.1
      simpa [mul_inv_cancel_left₀ hτ.1.ne'] using mul_neg_of_pos_of_neg hτ.1 hslope
    · have hi0 : h i 0 < 0 := by
        simpa [h] using sub_neg.mpr (lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx₀ hiE)
      obtain ⟨δi, hδi_pos, hδi_ball⟩ := Metric.eventually_nhds_iff.mp
        ((hh_cont i).continuousAt.tendsto.eventually (Iio_mem_nhds hi0))
      exact ⟨δi, hδi_pos, fun τ hτ ↦
        hδi_ball (by simpa [Real.dist_eq, abs_of_pos hτ.1] using hτ.2)⟩
  have hδi' : ∀ i : Fin m, ∃ δi > 0, i ∉ activeSet p₀ → ∀ τ ∈ Ioo (0 : ℝ) δi, h i τ < 0 :=
    fun i ↦ by
      by_cases hi : i ∉ activeSet p₀
      · obtain ⟨δi, hpos, hlt⟩ := hδi i hi; exact ⟨δi, hpos, fun _ ↦ hlt⟩
      · exact ⟨1, zero_lt_one, fun hnot ↦ absurd hnot hi⟩
  choose δf' hδf'_pos hδf'_lt using hδi'
  by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
  · refine ⟨(Finset.univ : Finset (Fin m)).inf' hm δf',
      (Finset.lt_inf'_iff hm).mpr fun i _ ↦ hδf'_pos i, fun i hi τ hτ ↦ ?_⟩
    exact sub_neg.mp
      (hδf'_lt i hi τ ⟨hτ.1, hτ.2.trans_le (Finset.inf'_le δf' (Finset.mem_univ i))⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hm
    exact ⟨1, zero_lt_one, fun i _ _ _ ↦ absurd (Finset.mem_univ i)
      (by rw [hm]; exact Finset.notMem_empty _)⟩

private lemma tauFeasSCC_pos (hx₀ : x₀ ∈ qpPolyhedron A b) (hscc : SatisfiesSCC Q A b c x₀ p₀) :
    0 < tauFeasSCC Q A b c x₀ p₀ := by
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := candidateCurve_lt_b_of_notMem hx₀ hscc
  have hle : ENNReal.ofReal δ ≤ tauFeasSCC Q A b c x₀ p₀ := by
    rw [tauFeasSCC_def, le_sInf_iff]
    rintro τ ⟨hτ_pos, hτ_top, i, hi, heq⟩
    by_contra! hlt
    exact (hδ_lt i hi τ.toReal ⟨ENNReal.toReal_pos hτ_pos.ne' hτ_top,
      (ENNReal.lt_ofReal_iff_toReal_lt hτ_top).mp hlt⟩).ne heq
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ_pos) hle

private lemma tauJSCC_pos (p₀ : Fin m → ℝ) : 0 < tauJSCC Q A b c x₀ p₀ := by
  have hδj : ∀ j : activeSet p₀, ∃ δj > 0, ∀ τ ∈ Ioo (0 : ℝ) δj,
      0 < localMultipliers Q A b c x₀ p₀ τ j := fun j ↦ by
    have h0 : 0 < localMultipliers Q A b c x₀ p₀ 0 j := by
      rw [localMultipliers_zero]; exact mem_activeSet_iff.mp j.2
    obtain ⟨δj, hδj_pos, hδj⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_localMultipliers Q A b c x₀ p₀ j).continuousAt.tendsto.eventually
        (Ioi_mem_nhds h0))
    exact ⟨δj, hδj_pos, fun τ hτ ↦ hδj (by simpa [Real.dist_eq, abs_of_pos hτ.1] using hτ.2)⟩
  choose δf hδf_pos hδf_pos_val using hδj
  by_cases hJ : (Finset.univ : Finset (activeSet p₀)).Nonempty
  · have hle : ENNReal.ofReal ((Finset.univ : Finset (activeSet p₀)).inf' hJ δf) ≤
        tauJSCC Q A b c x₀ p₀ := by
      rw [tauJSCC_def, le_sInf_iff]
      rintro τ ⟨hτ_pos, hτ_top, j, hj⟩
      by_contra! hlt
      have hpos := hδf_pos_val j τ.toReal ⟨ENNReal.toReal_pos hτ_pos.ne' hτ_top,
        ((ENNReal.lt_ofReal_iff_toReal_lt hτ_top).mp hlt).trans_le
          (Finset.inf'_le δf (Finset.mem_univ j))⟩
      linarith
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
      ((Finset.lt_inf'_iff hJ).mpr fun j _ ↦ hδf_pos j)) hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    have hempty : {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ j : activeSet p₀,
        localMultipliers Q A b c x₀ p₀ τ.toReal j < 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, j, _⟩ ↦
        absurd (Finset.mem_univ j) (by rw [hJ]; exact Finset.notMem_empty _)
    rw [tauJSCC_def, hempty, sInf_empty]
    exact ENNReal.zero_lt_top

private lemma candidateCurve_lt_b_of_lt_tauFeasSCC (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hscc : SatisfiesSCC Q A b c x₀ p₀) {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_lt : ENNReal.ofReal τ < tauFeasSCC Q A b c x₀ p₀) {i : Fin m} (hi : i ∉ activeSet p₀) :
    (A *ᵥ (candidateCurve Q A b c x₀ (activeSet p₀) τ).ofLp) i < b i := by
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := candidateCurve_lt_b_of_notMem hx₀ hscc
  let ε : ℝ := min (δ / 2) (τ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hτ_pos)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hε_lt_τ : ε < τ := (min_le_right _ _).trans_lt (half_lt_self hτ_pos)
  let h : ℝ → ℝ := fun s ↦ (A *ᵥ (candidateCurve Q A b c x₀ (activeSet p₀) s).ofLp) i - b i
  have hh_cont : Continuous h := by
    have heq : h = fun s ↦ ⟪rowVec A i, candidateCurve Q A b c x₀ (activeSet p₀) s⟫_ℝ - b i :=
      funext fun s ↦ by simp [h]
    rw [heq]
    exact ((innerSL ℝ (rowVec A i)).continuous.comp
      (continuous_candidateCurve Q A b c x₀ (activeSet p₀))).sub continuous_const
  by_contra hnot
  push Not at hnot
  obtain ⟨s, hsI, hs0⟩ := intermediate_value_Icc hε_lt_τ.le hh_cont.continuousOn
    ⟨(sub_neg.mpr (hδ_lt i hi ε ⟨hε_pos, hε_lt_δ⟩)).le, sub_nonneg.mpr hnot⟩
  have hs_pos : 0 < s := hε_pos.trans_le hsI.1
  have hle : tauFeasSCC Q A b c x₀ p₀ ≤ ENNReal.ofReal s := by
    rw [tauFeasSCC_def]
    exact sInf_le ⟨ENNReal.ofReal_pos.mpr hs_pos, ENNReal.ofReal_ne_top, i, hi,
      by rw [ENNReal.toReal_ofReal hs_pos.le]; exact sub_eq_zero.mp hs0⟩
  exact hle.not_gt (((ENNReal.ofReal_le_ofReal_iff hτ_pos.le).mpr hsI.2).trans_lt hτ_lt)

private lemma localMultipliers_nonneg_of_lt_tauJSCC {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ_lt : ENNReal.ofReal τ < tauJSCC Q A b c x₀ p₀) (j : activeSet p₀) :
    0 ≤ localMultipliers Q A b c x₀ p₀ τ j := by
  by_contra! hneg
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · rw [localMultipliers_zero] at hneg; exact hneg.not_ge (mem_activeSet_iff.mp j.2).le
  · have hle : tauJSCC Q A b c x₀ p₀ ≤ ENNReal.ofReal τ := by
      rw [tauJSCC_def]
      exact sInf_le ⟨ENNReal.ofReal_pos.mpr hτ_pos, ENNReal.ofReal_ne_top, j,
        by rwa [ENNReal.toReal_ofReal hτ]⟩
    exact hle.not_gt hτ_lt

/-- Local closed-form trajectory under `(LI)` and `(SCC)`: under SPSD `Q`, `(LI)`, and `(SCC)` at
`x₀ ∈ C`, `0 < tauStarSCC Q A b c x₀ p₀`, `slowSolution` equals `candidateCurve` on `[0, τ_*)`
solving the matrix-exponential IVP, and for `τ ∈ (0, τ_*)`, `E(x(τ)) = J(p₀)` and the Moreau
decomposition holds with nonnegative multipliers `localMultipliers`. -/
theorem thm_local_solution (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) (hscc : SatisfiesSCC Q A b c x₀ p₀) :
    0 < tauStarSCC Q A b c x₀ p₀ ∧
      (∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < tauStarSCC Q A b c x₀ p₀ →
        slowSolution Q A b c x₀ τ = candidateCurve Q A b c x₀ (activeSet p₀) τ ∧
        HasDerivWithinAt (slowSolution Q A b c x₀)
          ((expNegNullProjQ Q A (activeSet p₀) τ).toEuclideanLin (slowDirection Q A b c x₀))
          (Ici τ) τ) ∧
      (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < tauStarSCC Q A b c x₀ p₀ →
        equicorrelationSet A b (slowSolution Q A b c x₀ τ) = activeSet p₀ ∧
        (∀ j : activeSet p₀, 0 ≤ localMultipliers Q A b c x₀ p₀ τ j) ∧
        -quadGrad Q c (slowSolution Q A b c x₀ τ) =
          slowDirection Q A b c (slowSolution Q A b c x₀ τ) +
            (submatrixRows A (activeSet p₀))ᵀ.toEuclideanLin
              (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)) ∧
        slowDirection Q A b c (slowSolution Q A b c x₀ τ) ∈
          Optimization.bouligandTangentCone (qpPolyhedron A b) (slowSolution Q A b c x₀ τ) ∧
        (submatrixRows A (activeSet p₀))ᵀ.toEuclideanLin
          (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)) ∈
          Optimization.normalCone (qpPolyhedron A b) (slowSolution Q A b c x₀ τ)) := by
  obtain ⟨hp₀_sol, hp₀_li⟩ := isLINNLSSolution_iff.mp hp₀
  have hp₀_feas := (isNNLSSolution_iff.mp hp₀_sol).1
  set J := activeSet p₀
  set d := slowDirection Q A b c x₀
  set y := candidateCurve Q A b c x₀ J
  have hstar_pos : 0 < tauStarSCC Q A b c x₀ p₀ :=
    lt_min (tauFeasSCC_pos hx₀ hscc) (tauJSCC_pos p₀)
  have hdJ : ∀ i ∈ J, (A *ᵥ d.ofLp) i = 0 := fun i hi ↦ nnls_kkt_active_zero hx₀ hp₀_sol hi
  have hJE : J ⊆ equicorrelationSet A b x₀ := activeSet_subset_equicorrelationSet hp₀_feas
  have hy_mem_E : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < tauStarSCC Q A b c x₀ p₀ →
      y τ ∈ qpPolyhedron A b ∧ equicorrelationSet A b (y τ) = J := fun τ hτ_pos hτ_lt ↦ by
    rw [tauStarSCC_def, lt_min_iff] at hτ_lt
    have hact := mulVec_candidateCurve_eq_b Q A b c x₀ hJE hdJ τ
    have hinact : ∀ i ∉ J, (A *ᵥ (y τ).ofLp) i < b i := fun i hi ↦
      candidateCurve_lt_b_of_lt_tauFeasSCC hx₀ hscc hτ_pos hτ_lt.1 hi
    have hmem : y τ ∈ qpPolyhedron A b := mem_qpPolyhedron_iff.mpr fun i ↦
      if hi : i ∈ J then (hact i hi).le else (hinact i hi).le
    have hE : equicorrelationSet A b (y τ) = J := by
      ext i; rw [mem_equicorrelationSet_iff]
      exact ⟨fun heq ↦ by by_contra hi; exact (hinact i hi).ne heq, fun hi ↦ hact i hi⟩
    exact ⟨hmem, hE⟩
  have hy_decomp : ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < tauStarSCC Q A b c x₀ p₀ →
      -quadGrad Q c (y τ) =
        -(nullProj A J).toEuclideanLin (quadGrad Q c (y τ)) +
          (submatrixRows A J)ᵀ.toEuclideanLin
            (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)) := fun τ _ _ ↦ by
    have hls := neg_quadGrad_eq_neg_nullProj_add_lsMultiplier hp₀_li Q c (y τ)
    have hmul_eq : lsMultiplier Q A c (y τ) J = localMultipliers Q A b c x₀ p₀ τ := by
      ext j
      dsimp only [y]
      rw [lsMultiplier_def, localMultipliers_def, Pi.neg_apply, candidateCurve_def, quadGrad_add,
        WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
      have hp0_ls := nnls_explicit_formula hx₀ hp₀ j
      rw [lsMultiplier_def, Pi.neg_apply] at hp0_ls
      dsimp only [J, d]
      linarith
    rwa [hmul_eq] at hls
  have hy_dir : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < tauStarSCC Q A b c x₀ p₀ →
      slowDirection Q A b c (y τ) =
        -(nullProj A J).toEuclideanLin (quadGrad Q c (y τ)) ∧
      (submatrixRows A J)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)) ∈
        Optimization.normalCone (qpPolyhedron A b) (y τ) := fun τ hτ_pos hτ_lt ↦ by
    obtain ⟨hmem, hE⟩ := hy_mem_E τ hτ_pos hτ_lt
    have hw_nonneg := localMultipliers_nonneg_of_lt_tauJSCC hτ_pos.le
      (lt_of_lt_of_le hτ_lt (min_le_right _ _))
    let pτ : Fin m → ℝ := fun i ↦
      if hi : i ∈ J then localMultipliers Q A b c x₀ p₀ τ ⟨i, hi⟩ else 0
    have hpτ_T : Aᵀ.toEuclideanLin (WithLp.toLp 2 pτ) =
        (submatrixRows A J)ᵀ.toEuclideanLin
          (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)) := by
      rw [transpose_toEuclideanLin_eq_submatrixRows A J pτ (fun i hi ↦ by simp [pτ, hi])]
      congr 2; ext j; simp [pτ, j.2]
    have hnc_mem : (submatrixRows A J)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)) ∈
        Optimization.normalCone (qpPolyhedron A b) (y τ) := by
      rw [← hpτ_T]
      refine (mem_normalCone_qpPolyhedron_iff hmem).mpr ⟨pτ, fun i ↦ ?_, fun i hi ↦ ?_, rfl⟩
      · by_cases hiJ : i ∈ J <;> [simpa [pτ, hiJ] using hw_nonneg ⟨i, hiJ⟩; simp [pτ, hiJ]]
      · rw [hE] at hi; simp [pτ, hi]
    have htan_mem : -(nullProj A J).toEuclideanLin (quadGrad Q c (y τ)) ∈
        Optimization.bouligandTangentCone (qpPolyhedron A b) (y τ) := by
      rw [mem_bouligandTangentCone_qpPolyhedron_iff hmem, hE]
      intro i hi
      rw [WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply, mulVec_nullProj_apply_of_mem hi,
        neg_zero]
    have horth : ⟪(submatrixRows A J)ᵀ.toEuclideanLin
          (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)),
        -(nullProj A J).toEuclideanLin (quadGrad Q c (y τ))⟫_ℝ = 0 := by
      have hadj : LinearMap.adjoint (submatrixRows A J).toEuclideanLin =
          (submatrixRows A J)ᵀ.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      have hker : (submatrixRows A J).toEuclideanLin
          (-(nullProj A J).toEuclideanLin (quadGrad Q c (y τ))) = 0 := by
        apply WithLp.ofLp_injective 2; ext j
        change (submatrixRows A J *ᵥ
          (-(nullProj A J).toEuclideanLin (quadGrad Q c (y τ))).ofLp) j = 0
        rw [WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply,
          submatrixRows_mulVec_apply, mulVec_nullProj_apply_of_mem j.2, neg_zero]
      rw [← hadj, LinearMap.adjoint_inner_left, hker, inner_zero_right]
    have hpol := Optimization.polarCone_normalCone_eq_bouligandTangentCone
      (convex_qpPolyhedron A b) hmem
    have hm := (Optimization.moreau_decomp_metricProj_iff
      ⟨0, Optimization.zero_mem_normalCone hmem⟩
      (Optimization.isClosed_normalCone (qpPolyhedron A b) (y τ))
      (Optimization.convex_normalCone (qpPolyhedron A b) (y τ))
      (fun _ hr _ hu ↦ Optimization.smul_mem_normalCone hr hu)
      (z := -quadGrad Q c (y τ))
      (x := (submatrixRows A J)ᵀ.toEuclideanLin
        (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)))
      (y := -(nullProj A J).toEuclideanLin (quadGrad Q c (y τ)))).mpr
      ⟨hnc_mem, hpol ▸ htan_mem, horth,
        by rw [add_comm, ← hy_decomp τ hτ_pos.le hτ_lt]⟩
    rw [slowDirection_def, ← hpol]
    exact ⟨hm.2.symm, hnc_mem⟩
  have hy_eq_slow : ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < tauStarSCC Q A b c x₀ p₀ →
      y τ = slowSolution Q A b c x₀ τ := fun τ hτ hτ_lt ↦ by
    have hy_deriv : ∀ s ∈ Ioo (0 : ℝ) τ, ∃ v, HasDerivAt y v s ∧
        -quadGrad Q c (y s) - v ∈ Optimization.normalCone (qpPolyhedron A b) (y s) :=
      fun s hs ↦ by
      have hs_lt : ENNReal.ofReal s < tauStarSCC Q A b c x₀ p₀ :=
        ((ENNReal.ofReal_le_ofReal_iff hτ).mpr hs.2.le).trans_lt hτ_lt
      have hvel := expNegNullProjQ_slowDirection_eq_neg_nullProj_quadGrad hx₀ hp₀_sol
        Subset.rfl hdJ s
      obtain ⟨_, hnc⟩ := hy_dir s hs.1 hs_lt
      have hres : -quadGrad Q c (y s) - (expNegNullProjQ Q A J s).toEuclideanLin d =
          (submatrixRows A J)ᵀ.toEuclideanLin
            (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ s)) := by
        rw [hvel, hy_decomp s hs.1.le hs_lt]; abel
      exact ⟨(expNegNullProjQ Q A J s).toEuclideanLin d,
        hasDerivAt_candidateCurve Q A b c x₀ J s, hres ▸ hnc⟩
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · simp [y]
    · refine eq_slowSolution_of_Icc_subdiff hQ c hx₀ hτ_pos
        (continuous_candidateCurve Q A b c x₀ J).continuousOn (candidateCurve_zero Q A b c x₀ J)
        (fun s hs ↦ (hy_mem_E s hs.1
          (((ENNReal.ofReal_le_ofReal_iff hτ).mpr hs.2.le).trans_lt hτ_lt)).1)
        (fun s hs ↦ let ⟨v, hv, hnc⟩ := hy_deriv s hs; ⟨v, hv.hasDerivWithinAt, hnc⟩)
        τ ⟨hτ, le_rfl⟩
  refine ⟨hstar_pos, fun τ hτ hτ_lt ↦ ⟨(hy_eq_slow τ hτ hτ_lt).symm, ?_⟩,
    fun τ hτ_pos hτ_lt ↦ ?_⟩
  · have hderiv := (hasDerivAt_candidateCurve Q A b c x₀ J τ).hasDerivWithinAt (s := Ici τ)
    have hdelta : ∃ δ > 0, ENNReal.ofReal (τ + δ) < tauStarSCC Q A b c x₀ p₀ := by
      rcases eq_or_ne (tauStarSCC Q A b c x₀ p₀) ⊤ with htop | hfin
      · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hreal : τ < (tauStarSCC Q A b c x₀ p₀).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal hτ hfin).mp hτ_lt
        refine ⟨((tauStarSCC Q A b c x₀ p₀).toReal - τ) / 2, half_pos (sub_pos.mpr hreal), ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hfin]; linarith
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hdelta
    have hev : slowSolution Q A b c x₀ =ᶠ[𝓝[Ici τ] τ] y := by
      filter_upwards [Ico_mem_nhdsGE (by linarith : τ < τ + δ)] with s hs
      have hs_lt : ENNReal.ofReal s < tauStarSCC Q A b c x₀ p₀ :=
        ((ENNReal.ofReal_le_ofReal_iff (by linarith)).mpr hs.2.le).trans_lt hδ_lt
      exact (hy_eq_slow s (hτ.trans hs.1) hs_lt).symm
    exact hderiv.congr_of_eventuallyEq hev (hy_eq_slow τ hτ hτ_lt).symm
  · rw [← hy_eq_slow τ hτ_pos.le hτ_lt]
    obtain ⟨hmem, hE⟩ := hy_mem_E τ hτ_pos hτ_lt
    obtain ⟨hdir, hnc⟩ := hy_dir τ hτ_pos hτ_lt
    have hw := localMultipliers_nonneg_of_lt_tauJSCC hτ_pos.le
      (lt_of_lt_of_le hτ_lt (min_le_right _ _))
    have hdec := hy_decomp τ hτ_pos.le hτ_lt
    rw [← hdir] at hdec
    exact ⟨hE, hw, hdec, (moreau_decomp_qp Q c hmem).2.2.1, hnc⟩

/-- Extension of `slowSolution` by continuity to `τ_*` when `tauStarSCC Q A b c x₀ p₀ ≠ ⊤`. -/
theorem slowSolution_toReal_tauStarSCC (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) (hscc : SatisfiesSCC Q A b c x₀ p₀)
    (hfin : tauStarSCC Q A b c x₀ p₀ ≠ ⊤) :
    slowSolution Q A b c x₀ (tauStarSCC Q A b c x₀ p₀).toReal =
      candidateCurve Q A b c x₀ (activeSet p₀) (tauStarSCC Q A b c x₀ p₀).toReal := by
  obtain ⟨hpos, hloc, -⟩ := thm_local_solution hQ hx₀ hp₀ hscc
  set τStar := (tauStarSCC Q A b c x₀ p₀).toReal
  have hτStar_pos : 0 < τStar := ENNReal.toReal_pos hpos.ne' hfin
  have hlim_x : Tendsto (slowSolution Q A b c x₀) (𝓝[<] τStar)
      (𝓝 (slowSolution Q A b c x₀ τStar)) :=
    (((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn τStar
      hτStar_pos.le).mono_of_mem_nhdsWithin
      (mem_of_superset (nhdsWithin_le_nhds (Ioi_mem_nhds hτStar_pos))
        fun _ hs ↦ (mem_Ioi.mp hs).le)).tendsto
  have hlim_y : Tendsto (candidateCurve Q A b c x₀ (activeSet p₀)) (𝓝[<] τStar)
      (𝓝 (candidateCurve Q A b c x₀ (activeSet p₀) τStar)) :=
    (continuous_candidateCurve Q A b c x₀ (activeSet p₀)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : slowSolution Q A b c x₀ =ᶠ[𝓝[<] τStar]
      candidateCurve Q A b c x₀ (activeSet p₀) := by
    filter_upwards [Ico_mem_nhdsLT hτStar_pos] with s hs
    exact (hloc s hs.1 ((ENNReal.ofReal_lt_iff_lt_toReal hs.1 hfin).mpr hs.2)).1
  exact tendsto_nhds_unique hlim_x (hlim_y.congr' hev.symm)

end LocalSolutionSCC

/-! ### Section 3.3: Continuation and Breakpoint Jump -/

section Continuation
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

/-- Continuation and breakpoint jump criterion: under `(LI)` and `(SCC)` at `x₀ ∈ C`, if
`τ_* = tauStarSCC Q A b c x₀ p₀ ≠ ⊤`, let `x_* = slowSolution ... τ_*` and
`v⁻ = exp(-τ_* P^⊥_J Q) d(x₀)`. Then `v⁻` is the left limit of the right derivative
`τ ↦ derivWithin x (Ici τ) τ` as `τ → τ_*⁻`. Moreover, if `∃ i ∈ E(x_*), 0 < [A v⁻]_i`, then
the right derivative is discontinuous at `τ_*` and `‖d(x_*)‖ < ‖v⁻‖`; otherwise `d(x_*) = v⁻`
and the right derivative is continuous at `τ_*`. -/
theorem prop_continuation (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) (hscc : SatisfiesSCC Q A b c x₀ p₀)
    (hfin : tauStarSCC Q A b c x₀ p₀ ≠ ⊤) :
    let τStar := (tauStarSCC Q A b c x₀ p₀).toReal
    let xStar := slowSolution Q A b c x₀ τStar
    let vMinus := (expNegNullProjQ Q A (activeSet p₀) τStar).toEuclideanLin
      (slowDirection Q A b c x₀)
    Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) (𝓝[<] τStar) (𝓝 vMinus) ∧
      ((∃ i ∈ equicorrelationSet A b xStar, 0 < (A *ᵥ vMinus.ofLp) i) →
        ¬ ContinuousAt (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) τStar ∧
        ‖slowDirection Q A b c xStar‖ < ‖vMinus‖) ∧
      ((¬ ∃ i ∈ equicorrelationSet A b xStar, 0 < (A *ᵥ vMinus.ofLp) i) →
        slowDirection Q A b c xStar = vMinus ∧
        ContinuousAt (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) τStar) := by
  intro τStar xStar vMinus
  obtain ⟨hpos, hloc, hloc_pos⟩ := thm_local_solution hQ hx₀ hp₀ hscc
  have hτStar_pos : 0 < τStar := ENNReal.toReal_pos hpos.ne' hfin
  have hxStar_eq : xStar = candidateCurve Q A b c x₀ (activeSet p₀) τStar :=
    slowSolution_toReal_tauStarSCC hQ hx₀ hp₀ hscc hfin
  have hxStar_mem : xStar ∈ qpPolyhedron A b :=
    slowSolution_mem_qpPolyhedron hQ c hx₀ hτStar_pos.le
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have hp₀_feas := (isNNLSSolution_iff.mp hp₀_sol).1
  set J := activeSet p₀
  set d := slowDirection Q A b c x₀
  have hdJ : ∀ i ∈ J, (A *ᵥ d.ofLp) i = 0 := fun i hi ↦ nnls_kkt_active_zero hx₀ hp₀_sol hi
  have hJE : J ⊆ equicorrelationSet A b x₀ := activeSet_subset_equicorrelationSet hp₀_feas
  have hcont_exp : Tendsto (fun τ ↦ (expNegNullProjQ Q A J τ).toEuclideanLin d)
      (𝓝[<] τStar) (𝓝 vMinus) :=
    ((mulVecMatCLM d).continuous.comp
      (continuous_expNegNullProjQ Q A J)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft_lim : Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ)
      (𝓝[<] τStar) (𝓝 vMinus) := by
    have hev : (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) =ᶠ[𝓝[<] τStar]
        fun τ ↦ (expNegNullProjQ Q A J τ).toEuclideanLin d := by
      filter_upwards [Ico_mem_nhdsLT hτStar_pos] with s hs
      have hs_lt := (ENNReal.ofReal_lt_iff_lt_toReal hs.1 hfin).mpr hs.2
      exact ((hloc s hs.1 hs_lt).2).derivWithin (uniqueDiffWithinAt_Ici s)
    exact hcont_exp.congr' hev.symm
  let wStar : J → ℝ := localMultipliers Q A b c x₀ p₀ τStar
  have hwStar_nonneg : ∀ j : J, 0 ≤ wStar j := fun j ↦ by
    have hlim : Tendsto (fun τ ↦ localMultipliers Q A b c x₀ p₀ τ j) (𝓝[<] τStar)
        (𝓝 (wStar j)) :=
      (continuous_localMultipliers Q A b c x₀ p₀ j).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hτStar_pos] with s hs
    exact (hloc_pos s hs.1 ((ENNReal.ofReal_lt_iff_lt_toReal hs.1.le hfin).mpr hs.2)).2.1 j
  let pHat : Fin m → ℝ := fun i ↦ if hi : i ∈ J then wStar ⟨i, hi⟩ else 0
  have hpHat_feas : IsNNLSFeasible A b xStar pHat := by
    rw [isNNLSFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hiJ : i ∈ J <;> [simpa [pHat, hiJ] using hwStar_nonneg ⟨i, hiJ⟩; simp [pHat, hiJ]]
    · by_cases hiJ : i ∈ J
      · exfalso; apply hi; rw [mem_equicorrelationSet_iff, hxStar_eq]
        exact mulVec_candidateCurve_eq_b Q A b c x₀ hJE hdJ τStar i hiJ
      · simp [pHat, hiJ]
  have hpHat_res : -Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat) - quadGrad Q c xStar = vMinus := by
    have hT : Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat) =
        (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 wStar) := by
      rw [transpose_toEuclideanLin_eq_submatrixRows A J pHat (fun i hi ↦ by simp [pHat, hi])]
      congr 2; ext j; simp [pHat, j.2]
    have hlim_res : Tendsto
        (fun τ ↦ -quadGrad Q c (candidateCurve Q A b c x₀ J τ) -
          (submatrixRows A J)ᵀ.toEuclideanLin
            (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)))
        (𝓝[<] τStar) (𝓝 (-quadGrad Q c xStar - Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat))) := by
      have hc1 : Continuous fun τ ↦ -quadGrad Q c (candidateCurve Q A b c x₀ J τ) :=
        ((cont_quadGrad Q c).comp (continuous_candidateCurve Q A b c x₀ J)).neg
      let sumW : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
        ∑ j : J, localMultipliers Q A b c x₀ p₀ τ j • rowVec A j.1
      have hc2 : Continuous sumW :=
        continuous_finsetSum _ fun j _ ↦
          (continuous_localMultipliers Q A b c x₀ p₀ j).smul continuous_const
      have hsub_eq : (fun τ ↦ (submatrixRows A J)ᵀ.toEuclideanLin
          (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ))) = sumW := funext fun τ ↦
        transpose_submatrixRows_toEuclideanLin A J (localMultipliers Q A b c x₀ p₀ τ)
      have hcont_res : Continuous (fun τ ↦ -quadGrad Q c (candidateCurve Q A b c x₀ J τ) -
          (submatrixRows A J)ᵀ.toEuclideanLin
            (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ))) := by
        simpa only [← hsub_eq] using hc1.fun_sub hc2
      rw [hxStar_eq, hT]
      exact hcont_res.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev_res :
        (fun τ ↦ -quadGrad Q c (candidateCurve Q A b c x₀ J τ) -
          (submatrixRows A J)ᵀ.toEuclideanLin
            (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ))) =ᶠ[𝓝[<] τStar]
        fun τ ↦ (expNegNullProjQ Q A J τ).toEuclideanLin d := by
      filter_upwards [Ioo_mem_nhdsLT hτStar_pos] with s hs
      have hs_lt := (ENNReal.ofReal_lt_iff_lt_toReal hs.1.le hfin).mpr hs.2
      have h1 := (hloc s hs.1.le hs_lt).1
      have h2 := (hloc_pos s hs.1 hs_lt).2.2.1
      have h3 := ((hloc s hs.1.le hs_lt).2).derivWithin (uniqueDiffWithinAt_Ici s)
      rw [derivWithin_slowSolution hQ c hx₀ hs.1.le] at h3
      rw [← h1, h2, ← h3]; abel
    have heq := tendsto_nhds_unique hlim_res (hcont_exp.congr' hev_res.symm)
    calc -Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat) - quadGrad Q c xStar
        = -quadGrad Q c xStar - Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat) := by abel
      _ = vMinus := heq
  have hvMinus_J : ∀ i ∈ J, (A *ᵥ vMinus.ofLp) i = 0 := fun i hi ↦
    mulVec_expNegNullProjQ_eq_zero Q A J hdJ τStar i hi
  have hpHat_sol_iff : IsNNLSSolution Q A b c xStar pHat ↔
      ¬ ∃ i ∈ equicorrelationSet A b xStar, 0 < (A *ᵥ vMinus.ofLp) i := by
    rw [isNNLSSolution_iff_kkt hxStar_mem, hpHat_res]
    refine ⟨fun ⟨_, hprimal, _⟩ ⟨i, hiE, hpos_i⟩ ↦ hpos_i.not_ge (hprimal i hiE), fun hno ↦ ?_⟩
    push Not at hno
    refine ⟨hpHat_feas, hno, fun i ↦ ?_⟩
    by_cases hiJ : i ∈ J <;> [rw [hvMinus_J i hiJ, mul_zero]; simp [pHat, hiJ]]
  have hright_lim : Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ)
      (𝓝[≥] τStar) (𝓝 (slowDirection Q A b c xStar)) := by
    have hcont := continuousWithinAt_slowDirection_slowSolution hQ c hx₀ hτStar_pos.le
    have hev : (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) =ᶠ[𝓝[≥] τStar]
        fun τ ↦ slowDirection Q A b c (slowSolution Q A b c x₀ τ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : τStar ≤ s)
      exact derivWithin_slowSolution hQ c hx₀ (hτStar_pos.le.trans hs)
    exact hcont.tendsto.congr' hev.symm
  refine ⟨hleft_lim, fun hcond ↦ ?_, fun hnocond ↦ ?_⟩
  · have hnot_sol : ¬ IsNNLSSolution Q A b c xStar pHat :=
      fun h ↦ absurd hcond (hpHat_sol_iff.mp h)
    have hlt : ‖slowDirection Q A b c xStar‖ < ‖vMinus‖ := by
      have h1 := lt_nnlsObj_of_not_isNNLSSolution hxStar_mem hpHat_feas hnot_sol
      rwa [show Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat) + quadGrad Q c xStar = -vMinus by
        rw [← hpHat_res]; abel, norm_neg] at h1
    refine ⟨fun hcont ↦ ?_, hlt⟩
    have heq : slowDirection Q A b c xStar = vMinus := by
      rw [← derivWithin_slowSolution hQ c hx₀ hτStar_pos.le]
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hleft_lim
    exact hlt.ne (congrArg norm heq)
  · have hdir_eq : slowDirection Q A b c xStar = vMinus := by
      rw [slowDirection_eq_of_isNNLSSolution hxStar_mem (hpHat_sol_iff.mpr hnocond), hpHat_res]
    refine ⟨hdir_eq, continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩⟩
    · change Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) (𝓝[<] τStar)
        (𝓝 (derivWithin (slowSolution Q A b c x₀) (Ici τStar) τStar))
      rwa [derivWithin_slowSolution hQ c hx₀ hτStar_pos.le, hdir_eq]
    · exact continuousWithinAt_Ioi_iff_Ici.mpr <| by
        change Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) (𝓝[≥] τStar)
          (𝓝 (derivWithin (slowSolution Q A b c x₀) (Ici τStar) τStar))
        rw [derivWithin_slowSolution hQ c hx₀ hτStar_pos.le, hdir_eq]
        exact hdir_eq ▸ hright_lim

end Continuation

/-! ### Section 3.4: Closed-Form Breakpoint for `Q = t • 1` -/

section ClosedFormTI
variable {m n : ℕ} {t : ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

/-- Scalar displacement `Δ(τ)` for `Q = t • 1`:
`τ` if `t = 0`, and `(1 - exp(-t * τ)) / t` otherwise. -/
def deltaTI (t τ : ℝ) : ℝ := if t = 0 then τ else (1 - Real.exp (-t * τ)) / t

/-- Definitional expansion of `deltaTI`. -/
theorem deltaTI_def (t τ : ℝ) :
    deltaTI t τ = if t = 0 then τ else (1 - Real.exp (-t * τ)) / t := by
  rw [deltaTI]

/-- Value of `deltaTI` at `τ = 0`. -/
@[simp] theorem deltaTI_zero (t : ℝ) : deltaTI t 0 = 0 := by
  rw [deltaTI_def]; split_ifs <;> simp

/-- Value of `deltaTI` at `t = 0`. -/
@[simp] theorem deltaTI_zero_left (τ : ℝ) : deltaTI 0 τ = τ := by
  simp [deltaTI_def]

/-- Closed-form expression for `deltaTI t τ` when `t ≠ 0`. -/
theorem deltaTI_of_ne_zero {t : ℝ} (ht : t ≠ 0) (τ : ℝ) :
    deltaTI t τ = (1 - Real.exp (-t * τ)) / t := by
  simp [deltaTI_def, ht]

/-- Exponential residual identity `1 - t * deltaTI t τ = Real.exp (-t * τ)`. -/
theorem one_sub_mul_deltaTI (t τ : ℝ) : 1 - t * deltaTI t τ = Real.exp (-t * τ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [deltaTI_of_ne_zero ht, mul_div_cancel₀ _ ht]; ring

/-- Derivative `d/dτ deltaTI t τ = Real.exp (-t * τ)`. -/
theorem hasDerivAt_deltaTI (t τ : ℝ) :
    HasDerivAt (deltaTI t) (Real.exp (-t * τ)) τ := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hfn : deltaTI 0 = id := funext fun s ↦ by simp [deltaTI_def]
    rw [hfn]; simpa using hasDerivAt_id τ
  · have hfn : deltaTI t = fun s ↦ (1 - Real.exp (-t * s)) / t := funext (deltaTI_of_ne_zero ht)
    rw [hfn]
    have hmul : HasDerivAt (fun s ↦ -t * s) (-t) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-t)
    have hdiv := ((hasDerivAt_const τ 1).fun_sub
      ((Real.hasDerivAt_exp (-t * τ)).comp τ hmul)).div_const t
    exact hdiv.congr_deriv (by field_simp [ht]; ring)

/-- Nonnegativity of `deltaTI t τ` for `t ≥ 0` and `τ ≥ 0`. -/
theorem deltaTI_nonneg {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) : 0 ≤ deltaTI t τ := by
  rw [deltaTI_def]; split_ifs with ht0
  · exact hτ
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
      (ht.lt_of_ne' ht0).le

/-- Strict positivity of `deltaTI t τ` for `t ≥ 0` and `τ > 0`. -/
theorem deltaTI_pos {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) : 0 < deltaTI t τ := by
  rw [deltaTI_def]; split_ifs with ht0
  · exact hτ
  · exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht.lt_of_ne' ht0])))
      (ht.lt_of_ne' ht0)

/-- Strict monotonicity of `τ ↦ deltaTI t τ` for `t ≥ 0`. -/
theorem deltaTI_strictMono {t : ℝ} (ht : 0 ≤ t) : StrictMono (deltaTI t) := fun τ₁ τ₂ hlt ↦ by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [deltaTI_def] using hlt
  · simp only [deltaTI_def, ht_pos.ne', ↓reduceIte]
    rw [div_lt_div_iff_of_pos_right ht_pos]
    linarith [Real.exp_lt_exp.mpr (by nlinarith : -t * τ₂ < -t * τ₁)]

/-- Inversion formula `deltaTI t (-log (1 - t * Δ) / t) = Δ` for `t > 0` and `t * Δ < 1`. -/
theorem deltaTI_neg_log_div {t Δ : ℝ} (ht : 0 < t) (hΔ : t * Δ < 1) :
    deltaTI t (-Real.log (1 - t * Δ) / t) = Δ := by
  rw [deltaTI_of_ne_zero ht.ne']
  have hmul : -t * (-Real.log (1 - t * Δ) / t) = Real.log (1 - t * Δ) := by
    field_simp [ht.ne']
  rw [hmul, Real.exp_log (sub_pos.mpr hΔ)]
  field_simp [ht.ne']; ring

/-- Propagator action on `v ∈ ker(A_K)` for `Q = t • 1`:
`exp(-τ P^⊥_K (t • 1)) v = exp(-tτ) • v`. -/
theorem expNegNullProjQ_smul_one_apply (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i ∈ K, (A *ᵥ v.ofLp) i = 0)
    (τ : ℝ) :
    (expNegNullProjQ (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A K τ).toEuclideanLin v =
      Real.exp (-t * τ) • v := by
  have h1 : (nullProj A K * (t • (1 : Matrix (Fin n) (Fin n) ℝ))).toEuclideanLin v = t • v := by
    apply WithLp.ofLp_injective 2
    rw [toEuclideanLin_apply_coord, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    simpa [toEuclideanLin_apply_coord] using
      congrArg WithLp.ofLp (congrArg (t • ·) (nullProj_apply_eq_self hv))
  have hpow : ∀ k : ℕ,
      ((-τ • (nullProj A K * (t • (1 : Matrix (Fin n) (Fin n) ℝ)))) ^ k).toEuclideanLin v =
        (-t * τ) ^ k • v := fun k ↦ by
    induction k with
    | zero => apply WithLp.ofLp_injective 2; simp
    | succ k ih =>
      have hpow_eq :
          (-τ • (nullProj A K * (t • (1 : Matrix (Fin n) (Fin n) ℝ)))) ^ (k + 1) =
          (-τ) • ((nullProj A K * (t • 1)) *
            (-τ • (nullProj A K * (t • 1))) ^ k) := by
        rw [pow_succ']
        nth_rw 1 [neg_smul]
        rw [neg_mul, Matrix.smul_mul, ← neg_smul]
      have hmul : (((nullProj A K * (t • (1 : Matrix (Fin n) (Fin n) ℝ))) *
          (-τ • (nullProj A K * (t • (1 : Matrix (Fin n) (Fin n) ℝ)))) ^ k).toEuclideanLin v) =
          (nullProj A K * (t • (1 : Matrix (Fin n) (Fin n) ℝ))).toEuclideanLin
            (((-τ • (nullProj A K * (t • (1 : Matrix (Fin n) (Fin n) ℝ)))) ^ k).toEuclideanLin
              v) := by
        apply WithLp.ofLp_injective 2
        rw [toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
          Matrix.mulVec_mulVec]
      rw [hpow_eq, map_smul, LinearMap.smul_apply, hmul, ih, map_smul, h1,
        smul_smul, smul_smul, pow_succ]
      congr 1; ring
  have hhas : HasSum
      (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (-t * τ) ^ k) • v)
      ((expNegNullProjQ (t • 1) A K τ).toEuclideanLin v) := by
    have h := (hasSum_expNegNullProjQ (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A K τ).map
      (mulVecMatCLM v).toAddMonoidHom (mulVecMatCLM v).continuous
    refine h.congr_fun fun k ↦ ?_
    change _ = (mulVecMatCLM v) (((k.factorial : ℝ)⁻¹) •
      (-τ • (nullProj A K * (t • (1 : Matrix (Fin n) (Fin n) ℝ)))) ^ k)
    rw [map_smul, mulVecMatCLM_apply, hpow k, smul_smul]
  have hreal : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (-t * τ) ^ k) • v)
      (Real.exp (-t * τ) • v) := by
    have hexp := (Real.summable_pow_div_factorial (-t * τ)).hasSum
    have hsum_eq : ∑' k : ℕ, (-t * τ) ^ k / (k.factorial : ℝ) = Real.exp (-t * τ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hsum_eq] at hexp
    refine (hexp.smul_const v).congr_fun fun k ↦ ?_
    rw [div_eq_inv_mul, mul_comm]
  exact hhas.unique hreal

/-- Integrated propagator action on `v ∈ ker(A_K)` for `Q = t • 1`:
`M_K(τ) v = deltaTI t τ • v`. -/
theorem intExpNegNullProjQ_smul_one_apply (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (K : Finset (Fin m)) {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i ∈ K, (A *ᵥ v.ofLp) i = 0)
    (τ : ℝ) :
    (intExpNegNullProjQ (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A K τ).toEuclideanLin v =
      deltaTI t τ • v := by
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun r ↦ (intExpNegNullProjQ (t • 1) A K r).toEuclideanLin v - deltaTI t r • v) 0 s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun r ↦ (intExpNegNullProjQ (t • 1) A K r).toEuclideanLin v)
          ((expNegNullProjQ (t • 1) A K s).toEuclideanLin v) s := by
        have hcomp : HasDerivAt
            (fun r ↦ (intExpNegNullProjQ (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A K r) *ᵥ v.ofLp)
            ((expNegNullProjQ (t • 1) A K s) *ᵥ v.ofLp) s := by
          have hi := hasDerivAt_intExpNegNullProjQ (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A K s
          refine hasDerivAt_pi.mpr fun i ↦ ?_
          simpa [Matrix.mulVec, dotProduct] using
            HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
              ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hi i) j).mul_const (v.ofLp j))
        let equivCLM := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
        have he := equivCLM.hasFDerivAt.comp_hasDerivAt s hcomp
        convert he using 1
        · ext r i; rfl
        · ext i; rfl
      have h2 := (hasDerivAt_deltaTI t s).smul_const v
      rw [expNegNullProjQ_smul_one_apply t A K hv s] at h1
      convert h1.fun_sub h2 using 1
      simp
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) τ 0
  simp only [intExpNegNullProjQ_zero, map_zero, deltaTI_zero, zero_smul, sub_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- Candidate curve formula for `Q = t • 1` under NNLS: `x₀ + deltaTI t τ • d(x₀)`. -/
theorem candidateCurve_smul_one (t : ℝ) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsNNLSSolution (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀) (τ : ℝ) :
    candidateCurve (t • 1) A b c x₀ (activeSet p₀) τ =
      x₀ + deltaTI t τ • slowDirection (t • 1) A b c x₀ := by
  rw [candidateCurve_def, intExpNegNullProjQ_smul_one_apply t A (activeSet p₀)
    (fun i hi ↦ nnls_kkt_active_zero hx₀ hp₀ hi)]

/-- For `Q = t • 1`, `tauJSCC = ⊤` because `localMultipliers = p₀ > 0` for all `τ`. -/
theorem tauJSCC_smul_one_eq_top (t : ℝ) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsNNLSSolution (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀) :
    tauJSCC (t • 1) A b c x₀ p₀ = ⊤ := by
  have hw : ∀ τ j, localMultipliers (t • 1) A b c x₀ p₀ τ j = p₀ j.1 := fun τ j ↦ by
    rw [localMultipliers_def, intExpNegNullProjQ_smul_one_apply t A (activeSet p₀)
      (fun i hi ↦ nnls_kkt_active_zero hx₀ hp₀ hi)]
    have hzero : submatrixRows A (activeSet p₀) *ᵥ
        ((t • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin
          (deltaTI t τ • slowDirection (t • 1) A b c x₀)).ofLp = 0 := by
      ext k
      rw [submatrixRows_mulVec_apply, map_smul, WithLp.ofLp_smul, toEuclideanLin_apply_coord,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        nnls_kkt_active_zero hx₀ hp₀ k.2, mul_zero, mul_zero]; rfl
    rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
    dsimp only; rw [Pi.zero_apply, sub_zero]
  have hempty : {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ j : activeSet p₀,
      localMultipliers (t • 1) A b c x₀ p₀ τ.toReal j < 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨_, _, j, hj⟩ ↦ by
      rw [hw] at hj; exact hj.not_ge (mem_activeSet_iff.mp j.2).le
  rw [tauJSCC_def, hempty, sInf_empty]

private lemma exists_closedForm_tauFeas_lt {t : ℝ} (ht : 0 ≤ t) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsNNLSSolution (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀)
    (hscc : SatisfiesSCC (t • 1) A b c x₀ p₀)
    (hlt : deltaFeas (t • 1) A b c x₀ < (1 : ℝ≥0∞) / ENNReal.ofReal t) :
    let T := if t = 0 then (deltaFeas (t • 1) A b c x₀).toReal
      else -Real.log (1 - t * (deltaFeas (t • 1) A b c x₀).toReal) / t
    tauFeasSCC (t • 1) A b c x₀ p₀ = ENNReal.ofReal T := by
  intro T
  have hp₀_feas := (isNNLSSolution_iff.mp hp₀).1
  rw [satisfiesSCC_iff] at hscc
  have hfin : deltaFeas (t • 1) A b c x₀ ≠ ⊤ := hlt.ne_top
  have hΔ_feas_pos : 0 < (deltaFeas (t • 1) A b c x₀).toReal :=
    ENNReal.toReal_pos (deltaFeas_pos hx₀).ne' hfin
  have hT_pos : 0 < T := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simpa [T] using hΔ_feas_pos
    · have hΔ_lt : (deltaFeas (t • 1) A b c x₀).toReal < t⁻¹ := by
        rwa [one_div, ENNReal.ofReal_inv_of_pos ht_pos |>.symm, ← ENNReal.ofReal_toReal hfin,
          ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr ht_pos)] at hlt
      have hmul_lt : t * (deltaFeas (t • 1) A b c x₀).toReal < 1 := by
        calc t * (deltaFeas (t • 1) A b c x₀).toReal
            < t * t⁻¹ := mul_lt_mul_of_pos_left hΔ_lt ht_pos
          _ = 1 := mul_inv_cancel₀ ht_pos.ne'
      have hlog : Real.log (1 - t * (deltaFeas (t • 1) A b c x₀).toReal) < 0 :=
        Real.log_neg (sub_pos.mpr hmul_lt) (by linarith [mul_pos ht_pos hΔ_feas_pos])
      simp only [T, ht_pos.ne', ↓reduceIte]
      exact div_pos (neg_pos.mpr hlog) ht_pos
  have hdelta_T : deltaTI t T = (deltaFeas (t • 1) A b c x₀).toReal := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [T, deltaTI_def]
    · have hΔ_lt : (deltaFeas (t • 1) A b c x₀).toReal < t⁻¹ := by
        rwa [one_div, ENNReal.ofReal_inv_of_pos ht_pos |>.symm, ← ENNReal.ofReal_toReal hfin,
          ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr ht_pos)] at hlt
      have hmul_lt : t * (deltaFeas (t • 1) A b c x₀).toReal < 1 := by
        calc t * (deltaFeas (t • 1) A b c x₀).toReal
            < t * t⁻¹ := mul_lt_mul_of_pos_left hΔ_lt ht_pos
          _ = 1 := mul_inv_cancel₀ ht_pos.ne'
      simp only [T, ht_pos.ne', ↓reduceIte]
      exact deltaTI_neg_log_div ht_pos hmul_lt
  obtain ⟨j₀, hj₀_notE, _, hj₀_eq, _⟩ := exists_blocking_wall_of_deltaFeas_ne_top hx₀ hfin
  have hT_mem : ENNReal.ofReal T ∈ {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ i ∉ activeSet p₀,
      (A *ᵥ (candidateCurve (t • 1) A b c x₀ (activeSet p₀) τ.toReal).ofLp) i = b i} := by
    refine ⟨ENNReal.ofReal_pos.mpr hT_pos, ENNReal.ofReal_ne_top, j₀,
      fun hjJ ↦ hj₀_notE (activeSet_subset_equicorrelationSet hp₀_feas hjJ), ?_⟩
    rw [ENNReal.toReal_ofReal hT_pos.le, candidateCurve_smul_one t hx₀ hp₀, hdelta_T]
    exact hj₀_eq
  refine le_antisymm (sInf_le hT_mem) ?_
  rw [tauFeasSCC_def, le_sInf_iff]
  rintro τ ⟨hτ_pos, hτ_top, i, hiJ, heq⟩
  by_contra! hτ_lt
  have hτ_real_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ_top
  have hτ_real_lt : τ.toReal < T := (ENNReal.lt_ofReal_iff_toReal_lt hτ_top).mp hτ_lt
  have hΔ_pos := deltaTI_pos ht hτ_real_pos
  have hΔ_lt_feas : ENNReal.ofReal (deltaTI t τ.toReal) < deltaFeas (t • 1) A b c x₀ := by
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hΔ_feas_pos, ← hdelta_T]
    exact deltaTI_strictMono ht hτ_real_lt
  rw [candidateCurve_smul_one t hx₀ hp₀] at heq
  by_cases hiE : i ∈ equicorrelationSet A b x₀
  · have hAx := mem_equicorrelationSet_iff.mp hiE
    have hAd := hscc i (Finset.mem_sdiff.mpr ⟨hiE, hiJ⟩)
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hAx] at heq
    linarith [mul_neg_of_pos_of_neg hΔ_pos hAd]
  · exact (lt_b_of_lt_deltaFeas hx₀ hΔ_pos.le hΔ_lt_feas hiE).ne heq

/-- Breakpoint characterization for `Q = t • 1`:
`tauFeasSCC ≠ ⊤ ↔ deltaFeas < 1 / ENNReal.ofReal t`, with closed-form expression when finite. -/
theorem tauFeasSCC_smul_one_ne_top_iff {t : ℝ} (ht : 0 ≤ t) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsNNLSSolution (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀)
    (hscc : SatisfiesSCC (t • 1) A b c x₀ p₀) :
    (tauFeasSCC (t • 1) A b c x₀ p₀ ≠ ⊤ ↔
      deltaFeas (t • 1) A b c x₀ < (1 : ℝ≥0∞) / ENNReal.ofReal t) ∧
    (deltaFeas (t • 1) A b c x₀ < (1 : ℝ≥0∞) / ENNReal.ofReal t →
      tauFeasSCC (t • 1) A b c x₀ p₀ =
        ENNReal.ofReal (if t = 0 then (deltaFeas (t • 1) A b c x₀).toReal
          else -Real.log (1 - t * (deltaFeas (t • 1) A b c x₀).toReal) / t)) := by
  have hp₀_feas := (isNNLSSolution_iff.mp hp₀).1
  have hclosed := fun hlt ↦ exists_closedForm_tauFeas_lt ht hx₀ hp₀ hscc hlt
  rw [satisfiesSCC_iff] at hscc
  refine ⟨⟨fun hfin ↦ ?_, fun hlt ↦ (hclosed hlt).symm ▸ ENNReal.ofReal_ne_top⟩, hclosed⟩
  by_contra! hge
  have hΔ_lt_feas : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (deltaTI t s) < deltaFeas (t • 1) A b c x₀ := fun s _ ↦ by
    refine lt_of_lt_of_le ?_ hge
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero]; exact ENNReal.ofReal_lt_top
    · rw [one_div, ← ENNReal.ofReal_inv_of_pos ht_pos,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr ht_pos), deltaTI_of_ne_zero ht_pos.ne',
        inv_eq_one_div, div_lt_div_iff_of_pos_right ht_pos]
      linarith [Real.exp_pos (-t * s)]
  have hempty : {τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ ∃ i ∉ activeSet p₀,
      (A *ᵥ (candidateCurve (t • 1) A b c x₀ (activeSet p₀) τ.toReal).ofLp) i = b i} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨hτ_pos, hτ_top, i, hiJ, heq⟩ ↦ ?_
    have hs_pos := ENNReal.toReal_pos hτ_pos.ne' hτ_top
    have hΔ_pos := deltaTI_pos ht hs_pos
    rw [candidateCurve_smul_one t hx₀ hp₀] at heq
    by_cases hiE : i ∈ equicorrelationSet A b x₀
    · have hAx := mem_equicorrelationSet_iff.mp hiE
      have hAd := hscc i (Finset.mem_sdiff.mpr ⟨hiE, hiJ⟩)
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hAx] at heq
      linarith [mul_neg_of_pos_of_neg hΔ_pos hAd]
    · exact (lt_b_of_lt_deltaFeas hx₀ hΔ_pos.le (hΔ_lt_feas τ.toReal hs_pos) hiE).ne heq
  apply hfin
  rw [tauFeasSCC_def, hempty, sInf_empty]

/-- For `Q = t • 1`, `tauStarSCC = tauFeasSCC`. -/
theorem tauStarSCC_smul_one_eq (t : ℝ) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsNNLSSolution (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀) :
    tauStarSCC (t • 1) A b c x₀ p₀ = tauFeasSCC (t • 1) A b c x₀ p₀ := by
  rw [tauStarSCC_def, tauJSCC_smul_one_eq_top t hx₀ hp₀, min_top_right]

/-- Local slow solution trajectory for `Q = t • 1` on `[0, τ_*`:
`x(τ) = x₀ + deltaTI t τ • d(x₀)`. -/
theorem slowSolution_smul_one {t : ℝ} (ht : 0 ≤ t) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀)
    (hscc : SatisfiesSCC (t • 1) A b c x₀ p₀) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ_lt : ENNReal.ofReal τ < tauFeasSCC (t • 1) A b c x₀ p₀) :
    slowSolution (t • 1) A b c x₀ τ =
      x₀ + deltaTI t τ • slowDirection (t • 1) A b c x₀ := by
  have hQ : (t • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial t)), fun v ↦ ?_⟩
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg ht (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  rw [← tauStarSCC_smul_one_eq t hx₀ hp₀_sol] at hτ_lt
  rw [(thm_local_solution hQ hx₀ hp₀ hscc).2.1 τ hτ hτ_lt |>.1,
    candidateCurve_smul_one t hx₀ hp₀_sol τ]

/-- Asymptotic convergence when `t > 0` and `1 / t ≤ deltaFeas`:
`slowSolution (t • 1) A b c x₀ τ → x₀ + t⁻¹ • d(x₀)` as `τ → +∞`. -/
theorem tendsto_slowSolution_smul_one {t : ℝ} (ht : 0 < t) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution (t • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀)
    (hscc : SatisfiesSCC (t • 1) A b c x₀ p₀)
    (hle : (1 : ℝ≥0∞) / ENNReal.ofReal t ≤ deltaFeas (t • 1) A b c x₀) :
    Tendsto (slowSolution (t • 1) A b c x₀) atTop
      (𝓝 (x₀ + t⁻¹ • slowDirection (t • 1) A b c x₀)) := by
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have htop : tauFeasSCC (t • 1) A b c x₀ p₀ = ⊤ := by
    by_contra hfin
    exact hle.not_gt ((tauFeasSCC_smul_one_ne_top_iff ht.le hx₀ hp₀_sol hscc).1.mp hfin)
  have hev : slowSolution (t • 1) A b c x₀ =ᶠ[atTop]
      fun τ ↦ x₀ + deltaTI t τ • slowDirection (t • 1) A b c x₀ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact slowSolution_smul_one ht.le hx₀ hp₀ hscc hτ (htop ▸ ENNReal.ofReal_lt_top)
  have hlim_exp : Tendsto (fun τ : ℝ ↦ Real.exp (-t * τ)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ht)).congr
      fun τ ↦ congrArg Real.exp (by simp [mul_comm])
  have hlim_delta : Tendsto (deltaTI t) atTop (𝓝 t⁻¹) := by
    have hfn : deltaTI t = fun τ ↦ (1 - Real.exp (-t * τ)) / t :=
      funext (deltaTI_of_ne_zero ht.ne')
    rw [hfn, show t⁻¹ = (1 - 0) / t by ring]
    exact (tendsto_const_nhds.sub hlim_exp).div_const t
  exact (tendsto_const_nhds.add (hlim_delta.smul tendsto_const_nhds)).congr' hev.symm

/-- Asymptotic divergence when `t = 0`, `1 / 0 = ⊤ ≤ deltaFeas`, and `d(x₀) ≠ 0`:
`quadFun 0 c (slowSolution 0 A b c x₀ τ) → -∞` as `τ → +∞`. -/
theorem tendsto_quadFun_smul_one_zero (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution (0 : Matrix (Fin n) (Fin n) ℝ) A b c x₀ p₀)
    (hscc : SatisfiesSCC (0 : Matrix (Fin n) (Fin n) ℝ) A b c x₀ p₀)
    (htop : deltaFeas (0 : Matrix (Fin n) (Fin n) ℝ) A b c x₀ = ⊤)
    (hd : slowDirection (0 : Matrix (Fin n) (Fin n) ℝ) A b c x₀ ≠ 0) :
    Tendsto (fun τ ↦ quadFun (0 : Matrix (Fin n) (Fin n) ℝ) c
      (slowSolution (0 : Matrix (Fin n) (Fin n) ℝ) A b c x₀ τ)) atTop atBot := by
  have hp₀' : IsLINNLSSolution ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀ := by
    simpa using hp₀
  have hscc' : SatisfiesSCC ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀ := by
    simpa using hscc
  have hfeas_top : tauFeasSCC ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) A b c x₀ p₀ = ⊤ := by
    by_contra hfin
    have hlt := (tauFeasSCC_smul_one_ne_top_iff le_rfl hx₀
      (isLINNLSSolution_iff.mp hp₀').1 hscc').1.mp hfin
    rw [show ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 by simp, htop,
      ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero] at hlt
    exact lt_irrefl ⊤ hlt
  have hev : (fun τ ↦ quadFun (0 : Matrix (Fin n) (Fin n) ℝ) c
        (slowSolution (0 : Matrix (Fin n) (Fin n) ℝ) A b c x₀ τ)) =ᶠ[atTop]
      fun τ ↦ quadFun 0 c x₀ - τ * ‖slowDirection 0 A b c x₀‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have hsol := slowSolution_smul_one le_rfl hx₀ hp₀' hscc' hτ
      (hfeas_top ▸ ENNReal.ofReal_lt_top)
    simp only [zero_smul, deltaTI_def, ↓reduceIte] at hsol
    rw [hsol, quadFun_along_slowDirection (isSymm_of_posSemidef Matrix.PosSemidef.zero) hx₀ τ]
    simp
  have hd_pos : 0 < ‖slowDirection (0 : Matrix (Fin n) (Fin n) ℝ) A b c x₀‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  have hlim : Tendsto (fun τ : ℝ ↦ quadFun 0 c x₀ - τ * ‖slowDirection 0 A b c x₀‖ ^ 2)
      atTop atBot := by
    simp_rw [sub_eq_add_neg]
    exact tendsto_const_nhds.add_atBot
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hd_pos))
  exact hlim.congr' hev.symm

end ClosedFormTI

end Papers.arxiv_2610_30300
