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

public import Papers.arxiv_2610_30300.Defs
public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# NNLS Direction Evaluation, Active-Set Linear Independence, KKT, Grazing Set, and Cone Tools

Formalization of the nonnegative least squares (NNLS) evaluation of the projected steepest-descent
direction `slowDirection`, Carathéodory active-set linear independence `(LI)`, explicit
null-space projector `P^⊥_J`, compressed Hessian `S_J`, least-squares multipliers `p_J(x)`,
NNLS KKT conditions, strict complementarity `(SCC)` and the grazing set `G(x)`, the spectral-norm
bound `λ_max`, the feasibility step bound `Δ_feas`, the MSD step formulas, and the shared cone
lemmas from Sections 2.4–2.5, 3.1.1, 5.1, and Appendix B.2.1 of Gabriel P. Langlois, Akwum
Onwunta, and Jérôme Darbon (`arXiv:2610.30300`).

## Main declarations

- NNLS problem and active-set linear independence `(LI)`: `IsNNLSFeasible`, `nnlsObj`,
  `IsNNLSSolution`, `isNNLSSolution_iff_eq_slowNormal`, `slowDirection_eq_of_isNNLSSolution`,
  `nnlsObj_eq_half_norm_slowDirection_sq`, `lt_nnlsObj_of_not_isNNLSSolution`, `activeSet`,
  `submatrixRows`, `HasLinearIndependentRows`, `IsLINNLSSolution`, `exists_isLINNLSSolution`,
  `nnlsSolLI`.
- Null-space projector, compressed Hessian, and least-squares multipliers: `nullProj`,
  `nullProj_eq_one_sub_of_hasLinearIndependentRows`, `compressedHessian`,
  `posSemidef_compressedHessian`, `lsMultiplier`, `neg_quadGrad_eq_neg_nullProj_add_lsMultiplier`,
  `nnls_explicit_formula`, `slowDirection_eq_neg_nullProj_quadGrad`.
- NNLS KKT conditions, `(SCC)`, and grazing set: `nnls_kkt_primal`, `nnls_kkt_comp`,
  `nnls_kkt_active_zero`, `nnls_kkt_orth`, `isNNLSSolution_iff_kkt`, `SatisfiesSCC`,
  `eq_of_isNNLSSolution_of_satisfiesSCC`, `grazingSet`, `satisfiesSCC_iff_grazingSet_empty`.
- Largest eigenvalue / spectral norm, `deltaFeas`, and MSD steps: `opNormMat`,
  `opNormMat_eq_sup_eigenvalues`, `deltaFeas`, `deltaFeas_pos`,
  `add_smul_mem_qpPolyhedron_iff_le_deltaFeas`, `lt_b_of_lt_deltaFeas`,
  `quadFun_along_slowDirection`, `exists_blocking_wall_of_deltaFeas_ne_top`, `msdParabolaStep`,
  `msdStep`, `msdNext`, `msdIter`, `msdIter_mem_qpPolyhedron`, `msdStep_pos`.
- Shared cone lemmas: `velocity_identity`, `mem_activeRowCone_iff_exists_basis`,
  `norm_sub_proj_sq_le_of_subset_cone`.

## Source correspondence

Read against `sections/`
(`{2_preliminaries,3_main-results_I,3_main-results_III,B_appendix_proofs}.tex`,
in `arXiv:2610.30300`):
- `\label{eq:nnls_problem}`–`\label{eq:steepest_dd}`: `IsNNLSFeasible`, `nnlsObj`, `IsNNLSSolution`,
  `activeSet`, `submatrixRows`, `HasLinearIndependentRows`, `IsLINNLSSolution`, `nnlsSolLI`,
  `nullProj`, `lsMultiplier`, `nnls_explicit_formula`, `slowDirection_eq_neg_nullProj_quadGrad`.
- `\label{eq:nnls_oc_1}`–`\label{eq:nnls_oc_3}`,
  `\label{eq:grazing_set}`: `nnls_kkt_primal`, `nnls_kkt_comp`, `nnls_kkt_active_zero`,
  `nnls_kkt_orth`, `isNNLSSolution_iff_kkt`, `SatisfiesSCC`,
  `eq_of_isNNLSSolution_of_satisfiesSCC`, `grazingSet`, `satisfiesSCC_iff_grazingSet_empty`.
- `\label{eq:delta_feas}`,
  `\label{eq:blocking}`: `opNormMat`, `deltaFeas`, `quadFun_along_slowDirection`,
  `exists_blocking_wall_of_deltaFeas_ne_top`, `msdParabolaStep`, `msdStep`, `msdNext`, `msdIter`.
- `\label{eq:hessian_compressed}`, `\label{lem:nested_cones}`: `compressedHessian`,
  `velocity_identity`, `mem_activeRowCone_iff_exists_basis`, `norm_sub_proj_sq_le_of_subset_cone`.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Pointwise
open scoped RealInnerProductSpace
open scoped Topology

private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl

private lemma inner_transpose_gen {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ) (p : EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ κ) :
    ⟪Mᵀ.toEuclideanLin p, v⟫_ℝ = ⟪p, M.toEuclideanLin v⟫_ℝ := by
  have hadj : LinearMap.adjoint M.toEuclideanLin = Mᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hadj, LinearMap.adjoint_inner_left]

section NNLSSetup
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x : EuclideanSpace ℝ (Fin n)} {p q : Fin m → ℝ}

/-- Feasibility predicate for the NNLS multiplier problem at `x`: `p ≥ 0` and
`p_i = 0` outside `equicorrelationSet A b x`. -/
def IsNNLSFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ p i) ∧ ∀ i : Fin m, i ∉ equicorrelationSet A b x → p i = 0
theorem isNNLSFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) :
    IsNNLSFeasible A b x p =
      ((∀ i : Fin m, 0 ≤ p i) ∧ ∀ i : Fin m, i ∉ equicorrelationSet A b x → p i = 0) := by rfl
@[simp, grind =] theorem isNNLSFeasible_iff :
    IsNNLSFeasible A b x p ↔
      (∀ i : Fin m, 0 ≤ p i) ∧ ∀ i : Fin m, i ∉ equicorrelationSet A b x → p i = 0 := by rfl
theorem isNNLSFeasible_iff_equicorrelation :
    IsNNLSFeasible A b x p ↔
      (∀ i ∈ equicorrelationSet A b x, 0 ≤ p i) ∧
        ∀ i ∉ equicorrelationSet A b x, p i = 0 := by
  refine ⟨fun ⟨h0, hsupp⟩ ↦ ⟨fun i _ ↦ h0 i, hsupp⟩, fun ⟨hpos, hsupp⟩ ↦ ⟨fun i ↦ ?_, hsupp⟩⟩
  by_cases hi : i ∈ equicorrelationSet A b x
  · exact hpos i hi
  · rw [hsupp i hi]
theorem isNNLSFeasible_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : IsNNLSFeasible A b x 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩

/-- The quadratic NNLS objective `(1 / 2) * ‖Aᵀ p + ∇f(x)‖²`. -/
def nnlsObj (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 p) + quadGrad Q c x‖ ^ 2
theorem nnlsObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) :
    nnlsObj Q A c x p =
      (1 / 2 : ℝ) * ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 p) + quadGrad Q c x‖ ^ 2 := by rfl

/-- Optimality of an NNLS multiplier `p` for the direction problem at `x`. -/
def IsNNLSSolution (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) : Prop :=
  IsNNLSFeasible A b x p ∧ ∀ q, IsNNLSFeasible A b x q → nnlsObj Q A c x p ≤ nnlsObj Q A c x q
theorem isNNLSSolution_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) :
    IsNNLSSolution Q A b c x p =
      (IsNNLSFeasible A b x p ∧
        ∀ q, IsNNLSFeasible A b x q → nnlsObj Q A c x p ≤ nnlsObj Q A c x q) := by rfl
@[simp, grind =] theorem isNNLSSolution_iff :
    IsNNLSSolution Q A b c x p ↔
      IsNNLSFeasible A b x p ∧
        ∀ q, IsNNLSFeasible A b x q → nnlsObj Q A c x p ≤ nnlsObj Q A c x q := by rfl

/-- At `x ∈ qpPolyhedron A b`, `p` solves the NNLS problem if and only if `p` is NNLS-feasible
and `Aᵀ p = slowNormal Q A b c x`. -/
theorem isNNLSSolution_iff_eq_slowNormal (hx : x ∈ qpPolyhedron A b) :
    IsNNLSSolution Q A b c x p ↔
      IsNNLSFeasible A b x p ∧ Aᵀ.toEuclideanLin (WithLp.toLp 2 p) = slowNormal Q A b c x := by
  have hnc_ne : (Optimization.normalCone (qpPolyhedron A b) x).Nonempty :=
    ⟨0, Optimization.zero_mem_normalCone hx⟩
  have hnc_cl := Optimization.isClosed_normalCone (qpPolyhedron A b) x
  have hnc_cv := Optimization.convex_normalCone (qpPolyhedron A b) x
  have heq_proj : ∀ q, IsNNLSFeasible A b x q →
      Aᵀ.toEuclideanLin (WithLp.toLp 2 q) ∈ Optimization.normalCone (qpPolyhedron A b) x :=
    fun q hq ↦ (mem_normalCone_qpPolyhedron_iff hx).mpr ⟨q, hq.1, hq.2, rfl⟩
  have hiff_proj : IsNNLSFeasible A b x p →
      ((∀ q, IsNNLSFeasible A b x q → nnlsObj Q A c x p ≤ nnlsObj Q A c x q) ↔
        Aᵀ.toEuclideanLin (WithLp.toLp 2 p) = slowNormal Q A b c x) := by
    intro hp
    have hp_nc := heq_proj p hp
    refine ⟨fun hmin ↦ ?_, fun hsn q hq ↦ ?_⟩
    · rw [slowNormal_def, Optimization.eq_metricProj_iff hnc_ne hnc_cl hnc_cv]
      refine ⟨hp_nc, fun s hs ↦ ?_⟩
      obtain ⟨q, hq0, hqsupp, rfl⟩ := (mem_normalCone_qpPolyhedron_iff hx).mp hs
      have hmin_sq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 p) + quadGrad Q c x‖ ^ 2 ≤
            ‖((1 - t) • Aᵀ.toEuclideanLin (WithLp.toLp 2 p) +
              t • Aᵀ.toEuclideanLin (WithLp.toLp 2 q)) + quadGrad Q c x‖ ^ 2 := by
        intro t ht0 ht1
        let qt : Fin m → ℝ := fun i ↦ (1 - t) * p i + t * q i
        have hqt_feas : IsNNLSFeasible A b x qt :=
          ⟨fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp.1 i))
              (mul_nonneg ht0 (hq0 i)),
            fun i hi ↦ by simp [qt, hp.2 i hi, hqsupp i hi]⟩
        have hqt_lin : Aᵀ.toEuclideanLin (WithLp.toLp 2 qt) =
            (1 - t) • Aᵀ.toEuclideanLin (WithLp.toLp 2 p) +
              t • Aᵀ.toEuclideanLin (WithLp.toLp 2 q) := by
          rw [transpose_toEuclideanLin_toLp, transpose_toEuclideanLin_toLp,
            transpose_toEuclideanLin_toLp, Finset.smul_sum, Finset.smul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [qt, add_smul, smul_smul]
        have hle := hmin qt hqt_feas
        rw [nnlsObj_def, nnlsObj_def, hqt_lin] at hle
        linarith
      set a := Aᵀ.toEuclideanLin (WithLp.toLp 2 p)
      set b' := Aᵀ.toEuclideanLin (WithLp.toLp 2 q)
      set v := a + quadGrad Q c x
      set w := b' - a
      have hexp : ∀ t : ℝ, ‖((1 - t) • a + t • b') + quadGrad Q c x‖ ^ 2 =
          ‖v‖ ^ 2 + 2 * t * ⟪v, w⟫_ℝ + t ^ 2 * ‖w‖ ^ 2 := fun t ↦ by
        have hvec : ((1 - t) • a + t • b') + quadGrad Q c x = v + t • w := by
          dsimp [v, w]; rw [sub_smul, smul_sub, one_smul]; abel
        rw [hvec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right]; ring
      have hlin : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2 * ⟪v, w⟫_ℝ + t * ‖w‖ ^ 2 := fun t ht0 ht1 ↦ by
        have h0 := hmin_sq t ht0.le ht1
        rw [hexp t] at h0
        have hmul : 0 ≤ t * (2 * ⟪v, w⟫_ℝ + t * ‖w‖ ^ 2) := by linarith
        exact (mul_nonneg_iff_of_pos_left ht0).mp hmul
      have hvw_nonneg : 0 ≤ ⟪v, w⟫_ℝ := by
        by_contra hlt; push Not at hlt
        set t₀ : ℝ := min 1 ((-⟪v, w⟫_ℝ) / (‖w‖ ^ 2 + 1))
        have ht₀_pos : 0 < t₀ :=
          lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by positivity))
        have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
        have hbound := hlin t₀ ht₀_pos ht₀_le1
        have ht₀_le2 : t₀ * ‖w‖ ^ 2 ≤ -⟪v, w⟫_ℝ := by
          have h1 : t₀ ≤ (-⟪v, w⟫_ℝ) / (‖w‖ ^ 2 + 1) := min_le_right _ _
          have h2 : t₀ * (‖w‖ ^ 2 + 1) ≤ -⟪v, w⟫_ℝ := (le_div_iff₀ (by positivity)).mp h1
          nlinarith [ht₀_pos.le]
        linarith
      have hneg : -quadGrad Q c x - a = -v := by dsimp [v]; abel
      rw [hneg, inner_neg_left]; linarith
    · rw [nnlsObj_def, nnlsObj_def, hsn]
      have hd_sub : slowNormal Q A b c x + quadGrad Q c x = -slowDirection Q A b c x := by
        have hsum := (moreau_decomp_qp Q c hx).1
        calc slowNormal Q A b c x + quadGrad Q c x
            = (slowNormal Q A b c x + slowDirection Q A b c x) + quadGrad Q c x -
                slowDirection Q A b c x := by abel
          _ = -slowDirection Q A b c x := by rw [← hsum]; abel
      have hmem :
          Aᵀ.toEuclideanLin (WithLp.toLp 2 q) ∈ Optimization.normalCone (qpPolyhedron A b) x :=
        heq_proj q hq
      have hdiff : Aᵀ.toEuclideanLin (WithLp.toLp 2 q) + quadGrad Q c x =
          -slowDirection Q A b c x +
            (Aᵀ.toEuclideanLin (WithLp.toLp 2 q) - slowNormal Q A b c x) := by
        rw [← hd_sub]; abel
      have hle_nc : ⟪-quadGrad Q c x - slowNormal Q A b c x,
          Aᵀ.toEuclideanLin (WithLp.toLp 2 q) - slowNormal Q A b c x⟫_ℝ ≤ 0 := by
        rw [slowNormal_def]
        exact Optimization.inner_sub_metricProj_le_zero hnc_ne hnc_cl hnc_cv (-quadGrad Q c x) hmem
      have hdir_eq : -quadGrad Q c x - slowNormal Q A b c x = slowDirection Q A b c x := by
        rw [(moreau_decomp_qp Q c hx).1]; abel
      rw [hdir_eq] at hle_nc
      rw [hd_sub, hdiff, norm_add_sq_real, norm_neg, inner_neg_left]
      have hsq := sq_nonneg ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 q) - slowNormal Q A b c x‖
      linarith
  exact ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp, (hiff_proj hp).mp hmin⟩,
    fun ⟨hp, hsn⟩ ↦ ⟨hp, (hiff_proj hp).mpr hsn⟩⟩

theorem slowDirection_eq_of_isNNLSSolution (hx : x ∈ qpPolyhedron A b)
    (hp : IsNNLSSolution Q A b c x p) :
    slowDirection Q A b c x = -Aᵀ.toEuclideanLin (WithLp.toLp 2 p) - quadGrad Q c x := by
  have hsn := ((isNNLSSolution_iff_eq_slowNormal hx).mp hp).2
  have hsum := (moreau_decomp_qp Q c hx).1
  rw [← hsn] at hsum
  calc slowDirection Q A b c x
      = (Aᵀ.toEuclideanLin (WithLp.toLp 2 p) + slowDirection Q A b c x) -
          Aᵀ.toEuclideanLin (WithLp.toLp 2 p) := by abel
    _ = -Aᵀ.toEuclideanLin (WithLp.toLp 2 p) - quadGrad Q c x := by rw [← hsum]; abel

theorem nnlsObj_eq_half_norm_slowDirection_sq (hx : x ∈ qpPolyhedron A b)
    (hp : IsNNLSSolution Q A b c x p) :
    nnlsObj Q A c x p = (1 / 2 : ℝ) * ‖slowDirection Q A b c x‖ ^ 2 := by
  rw [nnlsObj_def, show Aᵀ.toEuclideanLin (WithLp.toLp 2 p) + quadGrad Q c x =
    -slowDirection Q A b c x by rw [slowDirection_eq_of_isNNLSSolution hx hp]; abel, norm_neg]

theorem lt_nnlsObj_of_not_isNNLSSolution (hx : x ∈ qpPolyhedron A b)
    (hq : IsNNLSFeasible A b x q) (hnot : ¬ IsNNLSSolution Q A b c x q) :
    ‖slowDirection Q A b c x‖ < ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 q) + quadGrad Q c x‖ := by
  have hne : Aᵀ.toEuclideanLin (WithLp.toLp 2 q) ≠ slowNormal Q A b c x :=
    fun heq ↦ hnot ((isNNLSSolution_iff_eq_slowNormal hx).mpr ⟨hq, heq⟩)
  have hnc_ne : (Optimization.normalCone (qpPolyhedron A b) x).Nonempty :=
    ⟨0, Optimization.zero_mem_normalCone hx⟩
  have hnc_cl := Optimization.isClosed_normalCone (qpPolyhedron A b) x
  have hnc_cv := Optimization.convex_normalCone (qpPolyhedron A b) x
  have hmem : Aᵀ.toEuclideanLin (WithLp.toLp 2 q) ∈ Optimization.normalCone (qpPolyhedron A b) x :=
    (mem_normalCone_qpPolyhedron_iff hx).mpr ⟨q, hq.1, hq.2, rfl⟩
  have hle_nc : ⟪slowDirection Q A b c x,
      Aᵀ.toEuclideanLin (WithLp.toLp 2 q) - slowNormal Q A b c x⟫_ℝ ≤ 0 := by
    have h := Optimization.inner_sub_metricProj_le_zero hnc_ne hnc_cl hnc_cv (-quadGrad Q c x) hmem
    rwa [← slowNormal_def, show -quadGrad Q c x - slowNormal Q A b c x = slowDirection Q A b c x by
      rw [(moreau_decomp_qp Q c hx).1]; abel] at h
  have hdiff_pos : 0 < ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 q) - slowNormal Q A b c x‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hsq_eq : Aᵀ.toEuclideanLin (WithLp.toLp 2 q) + quadGrad Q c x =
      -slowDirection Q A b c x + (Aᵀ.toEuclideanLin (WithLp.toLp 2 q) - slowNormal Q A b c x) := by
    have hsum := (moreau_decomp_qp Q c hx).1
    calc Aᵀ.toEuclideanLin (WithLp.toLp 2 q) + quadGrad Q c x
        = (slowNormal Q A b c x + slowDirection Q A b c x) + quadGrad Q c x -
            slowDirection Q A b c x +
            (Aᵀ.toEuclideanLin (WithLp.toLp 2 q) - slowNormal Q A b c x) := by abel
      _ = -slowDirection Q A b c x +
            (Aᵀ.toEuclideanLin (WithLp.toLp 2 q) - slowNormal Q A b c x) := by rw [← hsum]; abel
  have hsq_lt : ‖slowDirection Q A b c x‖ ^ 2 <
      ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 q) + quadGrad Q c x‖ ^ 2 := by
    rw [hsq_eq, norm_add_sq_real, norm_neg, inner_neg_left]; linarith
  exact abs_of_nonneg (norm_nonneg (Aᵀ.toEuclideanLin (WithLp.toLp 2 q) + quadGrad Q c x)) ▸
    abs_of_nonneg (norm_nonneg (slowDirection Q A b c x)) ▸ sq_lt_sq.mp hsq_lt

/-- Active multiplier index set `J(p) = {i ∈ [m] : 0 < p_i}`. -/
def activeSet (p : Fin m → ℝ) : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < p i)
theorem activeSet_def (p : Fin m → ℝ) : activeSet p = Finset.univ.filter (fun i ↦ 0 < p i) := by
  rfl
@[simp, grind =] theorem mem_activeSet_iff {i : Fin m} : i ∈ activeSet p ↔ 0 < p i := by
  simp [activeSet_def]
theorem activeSet_subset_equicorrelationSet (hp : IsNNLSFeasible A b x p) :
    activeSet p ⊆ equicorrelationSet A b x := by
  intro i hi; by_contra hnot
  have hz := hp.2 i hnot
  exact (mem_activeSet_iff.mp hi).ne' hz
theorem eq_zero_of_notMem_activeSet (hp0 : ∀ i, 0 ≤ p i) {i : Fin m} (hi : i ∉ activeSet p) :
    p i = 0 :=
  le_antisymm (not_lt.mp (by simpa using hi)) (hp0 i)

/-- Submatrix `A_J` consisting of the rows of `A` indexed by `J : Finset (Fin m)`. -/
def submatrixRows (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) : Matrix J (Fin n) ℝ :=
  A.submatrix Subtype.val id
theorem submatrixRows_def (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    submatrixRows A J = A.submatrix Subtype.val id := by rfl
@[simp, grind =] theorem submatrixRows_mulVec_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (v : Fin n → ℝ) (j : J) :
    (submatrixRows A J *ᵥ v) j = (A *ᵥ v) j.1 := by
  simp [submatrixRows_def, Matrix.mulVec, dotProduct]
theorem transpose_submatrixRows_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (w : J → ℝ) :
    (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 w) = ∑ j : J, w j • rowVec A j.1 := by
  apply WithLp.ofLp_injective 2; ext k
  simp [submatrixRows_def, Matrix.mulVec, dotProduct, mul_comm]
theorem transpose_toEuclideanLin_eq_submatrixRows (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (p : Fin m → ℝ) (hp : ∀ i ∉ J, p i = 0) :
    Aᵀ.toEuclideanLin (WithLp.toLp 2 p) =
      (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : J ↦ p j.1)) := by
  rw [transpose_toEuclideanLin_toLp, transpose_submatrixRows_toEuclideanLin]
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ i ∈ J) fun i _ h0 ↦ by
    by_contra hi; exact h0 (by simp [hp i hi])]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
    (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- Condition `(LI)`: the rows of `A_J` indexed by `J` are linearly independent in `ℝⁿ`. -/
def HasLinearIndependentRows (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) : Prop :=
  LinearIndependent ℝ (fun j : J ↦ rowVec A j.1)
theorem hasLinearIndependentRows_def (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    HasLinearIndependentRows A J = LinearIndependent ℝ (fun j : J ↦ rowVec A j.1) := by rfl
theorem hasLinearIndependentRows_iff_injective_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) :
    HasLinearIndependentRows A J ↔ Function.Injective (submatrixRows A J)ᵀ.mulVec := by
  rw [hasLinearIndependentRows_def, Fintype.linearIndependent_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h g hg j ↦ ?_⟩
  · funext j; rw [← sub_eq_zero]
    have hzero : (submatrixRows A J)ᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hsum : ∑ j : J, (u - v) j • rowVec A j.1 = 0 := by
      rw [← transpose_submatrixRows_toEuclideanLin]
      exact WithLp.ofLp_injective 2 (by rw [ofLp_toEuclideanLin]; exact hzero)
    exact h (u - v) hsum j
  · have hzero : (submatrixRows A J)ᵀ *ᵥ g = (submatrixRows A J)ᵀ *ᵥ 0 := by
      rw [Matrix.mulVec_zero]; ext k
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k) hg
      rw [← transpose_submatrixRows_toEuclideanLin] at hk
      simpa using hk
    exact congrFun (h hzero) j
theorem hasLinearIndependentRows_empty (A : Matrix (Fin m) (Fin n) ℝ) :
    HasLinearIndependentRows A ∅ := by
  rw [hasLinearIndependentRows_def, Fintype.linearIndependent_iff]
  intro g _ j; exact Fin.elim0 (absurd j.2 (Finset.notMem_empty _))
theorem hasLinearIndependentRows_mono {J₁ J₂ : Finset (Fin m)} (h12 : J₁ ⊆ J₂)
    (h2 : HasLinearIndependentRows A J₂) : HasLinearIndependentRows A J₁ := by
  rw [hasLinearIndependentRows_def] at h2 ⊢
  exact h2.comp (fun j : J₁ ↦ ⟨j.1, h12 j.2⟩) fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _)
theorem posDef_gram_of_hasLinearIndependentRows {J : Finset (Fin m)}
    (hJ : HasLinearIndependentRows A J) :
    (submatrixRows A J * (submatrixRows A J)ᵀ).PosDef :=
  Optimization.posDef_mul_transpose_of_injective
    ((hasLinearIndependentRows_iff_injective_transpose A J).mp hJ)
theorem isUnit_gram_of_hasLinearIndependentRows {J : Finset (Fin m)}
    (hJ : HasLinearIndependentRows A J) :
    IsUnit (submatrixRows A J * (submatrixRows A J)ᵀ) :=
  Optimization.isUnit_mul_transpose_of_injective
    ((hasLinearIndependentRows_iff_injective_transpose A J).mp hJ)

/-- An NNLS solution `p` satisfying condition `(LI)` on its active set `activeSet p`. -/
def IsLINNLSSolution (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) : Prop :=
  IsNNLSSolution Q A b c x p ∧ HasLinearIndependentRows A (activeSet p)
theorem isLINNLSSolution_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) :
    IsLINNLSSolution Q A b c x p =
      (IsNNLSSolution Q A b c x p ∧ HasLinearIndependentRows A (activeSet p)) := by rfl
@[simp, grind =] theorem isLINNLSSolution_iff :
    IsLINNLSSolution Q A b c x p ↔
      IsNNLSSolution Q A b c x p ∧ HasLinearIndependentRows A (activeSet p) := by rfl

/-- Carathéodory existence of an NNLS solution satisfying `(LI)` at every `x ∈ qpPolyhedron A b`. -/
theorem exists_isLINNLSSolution (hx : x ∈ qpPolyhedron A b) :
    ∃ p : Fin m → ℝ, IsLINNLSSolution Q A b c x p := by
  classical
  obtain ⟨q, hq0, hqsupp, hq_sn⟩ :=
    (mem_normalCone_qpPolyhedron_iff hx).mp (moreau_decomp_qp Q c hx).2.2.2.1
  rw [transpose_toEuclideanLin_toLp] at hq_sn
  obtain ⟨J, μ, hli, hμ0, hμsupp, hq0_zero, hμ_sum⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq (a := rowVec A)
      (v := slowNormal Q A b c x) hq0 hq_sn
  have hμ_feas : IsNNLSFeasible A b x μ := ⟨hμ0, fun i hi ↦ hq0_zero i (hqsupp i hi)⟩
  have hμ_lin : Aᵀ.toEuclideanLin (WithLp.toLp 2 μ) = slowNormal Q A b c x := by
    rw [transpose_toEuclideanLin_toLp,
      ← Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by simp [hμsupp i hi], ← hμ_sum]
  have hJ_sub : activeSet μ ⊆ J := fun i hi ↦ by
    by_contra hiJ; exact (mem_activeSet_iff.mp hi).ne' (hμsupp i hiJ)
  exact ⟨μ, (isNNLSSolution_iff_eq_slowNormal hx).mpr ⟨hμ_feas, hμ_lin⟩,
    hasLinearIndependentRows_mono hJ_sub hli⟩

/-- Chosen `(LI)` NNLS solution at `x` (defaults to `0` if `x ∉ qpPolyhedron A b`). -/
def nnlsSolLI (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  @dite (Fin m → ℝ) (x ∈ qpPolyhedron A b) (Classical.propDecidable _)
    (fun hx ↦ (exists_isLINNLSSolution (Q := Q) (c := c) hx).choose) (fun _ ↦ 0)
theorem nnlsSolLI_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    nnlsSolLI Q A b c x = @dite (Fin m → ℝ) (x ∈ qpPolyhedron A b) (Classical.propDecidable _)
      (fun hx ↦ (exists_isLINNLSSolution (Q := Q) (c := c) hx).choose) (fun _ ↦ 0) := by rfl
theorem isLINNLSSolution_nnlsSolLI (hx : x ∈ qpPolyhedron A b) :
    IsLINNLSSolution Q A b c x (nnlsSolLI Q A b c x) := by
  rw [nnlsSolLI_def, dite_eq_left_of_eq_true (eq_true hx)]
  exact (exists_isLINNLSSolution (Q := Q) (c := c) hx).choose_spec

end NNLSSetup

section NullProjAndMultipliers
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x v : EuclideanSpace ℝ (Fin n)} {J : Finset (Fin m)} {p : Fin m → ℝ}

/-- Orthogonal projection matrix `P^⊥_J` onto `ker(A_J)` via `Optimization.kerProjector`. -/
def nullProj (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.kerProjector (submatrixRows A J)
theorem nullProj_def (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    nullProj A J = Optimization.kerProjector (submatrixRows A J) := by rfl
theorem isHermitian_nullProj (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    (nullProj A J).IsHermitian := Optimization.isHermitian_kerProjector (submatrixRows A J)
theorem isSymm_nullProj (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    (nullProj A J).IsSymm := Matrix.isHermitian_iff_isSymm.mp (isHermitian_nullProj A J)
theorem nullProj_mul_self (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    nullProj A J * nullProj A J = nullProj A J := Optimization.kerProjector_mul_self _
theorem posSemidef_nullProj (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    (nullProj A J).PosSemidef := Optimization.posSemidef_kerProjector _
theorem submatrixRows_mul_nullProj (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    submatrixRows A J * nullProj A J = 0 := Optimization.mul_kerProjector _
theorem nullProj_mul_transpose_submatrixRows (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) : nullProj A J * (submatrixRows A J)ᵀ = 0 :=
  Optimization.kerProjector_mul_transpose _

theorem mulVec_nullProj_apply_of_mem {i : Fin m} (hi : i ∈ J) :
    (A *ᵥ ((nullProj A J).toEuclideanLin v).ofLp) i = 0 := by
  have hmul : submatrixRows A J *ᵥ ((nullProj A J).toEuclideanLin v).ofLp = 0 := by
    rw [toEuclideanLin_apply_coord, Matrix.mulVec_mulVec, submatrixRows_mul_nullProj,
      Matrix.zero_mulVec]
  simpa using congrFun hmul ⟨i, hi⟩

theorem nullProj_apply_eq_self_iff (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    (nullProj A J).toEuclideanLin v = v ↔ ∀ i ∈ J, (A *ᵥ v.ofLp) i = 0 := by
  rw [nullProj_def, Optimization.toEuclideanLin_kerProjector_apply]
  have hker : v ∈ LinearMap.ker (submatrixRows A J).toEuclideanLin ↔
      ∀ i ∈ J, (A *ᵥ v.ofLp) i = 0 := by
    rw [LinearMap.mem_ker]
    refine ⟨fun hv i hi ↦ ?_, fun hv ↦ ?_⟩
    · simpa using congrFun (congrArg WithLp.ofLp hv) ⟨i, hi⟩
    · apply WithLp.ofLp_injective 2; ext j; exact hv j.1 j.2
  rw [← hker, Submodule.starProjection_eq_self_iff]

theorem nullProj_apply_eq_self {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i ∈ J, (A *ᵥ v.ofLp) i = 0) :
    (nullProj A J).toEuclideanLin v = v := (nullProj_apply_eq_self_iff A J v).mpr hv

theorem inner_nullProj_self_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪v, (nullProj A J).toEuclideanLin v⟫_ℝ :=
  inner_toEuclideanLin_nonneg (posSemidef_nullProj A J) v

theorem l2_opNorm_nullProj_le_one (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    ‖nullProj A J‖ ≤ 1 := Optimization.l2_opNorm_kerProjector_le_one (submatrixRows A J)

theorem norm_nullProj_apply_le (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : ‖(nullProj A J).toEuclideanLin v‖ ≤ ‖v‖ := by
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (nullProj A J) v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (nullProj A J)‖ * ‖v‖ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (nullProj A J)).le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
  calc ‖(nullProj A J).toEuclideanLin v‖
      = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (nullProj A J) v‖ := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
    _ ≤ ‖nullProj A J‖ * ‖v‖ := hle
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (l2_opNorm_nullProj_le_one A J) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

@[simp] theorem nullProj_empty (A : Matrix (Fin m) (Fin n) ℝ) : nullProj A ∅ = 1 := by
  apply Matrix.toEuclideanLin.injective; ext1 v
  simpa using nullProj_apply_eq_self (J := ∅) fun _ hi ↦ absurd hi (Finset.notMem_empty _)

theorem nullProj_eq_one_sub_of_hasLinearIndependentRows (hJ : HasLinearIndependentRows A J) :
    nullProj A J =
      1 - (submatrixRows A J)ᵀ * (submatrixRows A J * (submatrixRows A J)ᵀ)⁻¹ *
        submatrixRows A J :=
  Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul
    ((hasLinearIndependentRows_iff_injective_transpose A J).mp hJ)

/-- Compressed SPSD Hessian `S_J = P^⊥_J Q P^⊥_J`. -/
def compressedHessian (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  nullProj A J * Q * nullProj A J
theorem compressedHessian_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) :
    compressedHessian Q A J = nullProj A J * Q * nullProj A J := by rfl

theorem isSymm_compressedHessian (hQ : Q.IsSymm) (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) : (compressedHessian Q A J).IsSymm := by
  rw [Matrix.IsSymm, compressedHessian_def, Matrix.transpose_mul, Matrix.transpose_mul, hQ.eq,
    (isSymm_nullProj A J).eq, Matrix.mul_assoc]

theorem posSemidef_compressedHessian (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) : (compressedHessian Q A J).PosSemidef := by
  rw [compressedHessian_def]
  have heq : nullProj A J * Q * nullProj A J = nullProj A J * Q * (nullProj A J)ᴴ := by
    rw [(isHermitian_nullProj A J).eq]
  rw [heq]; exact hQ.mul_mul_conjTranspose_same (nullProj A J)

theorem mulVec_compressedHessian_of_mem {i : Fin m} (hi : i ∈ J) :
    (A *ᵥ ((compressedHessian Q A J).toEuclideanLin v).ofLp) i = 0 := by
  rw [compressedHessian_def, Matrix.mul_assoc, toEuclideanLin_apply_coord,
    ← Matrix.mulVec_mulVec, ← toEuclideanLin_apply_coord (nullProj A J)]
  exact mulVec_nullProj_apply_of_mem hi

theorem compressedHessian_apply_of_mem_ker {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i ∈ J, (A *ᵥ v.ofLp) i = 0) :
    (compressedHessian Q A J).toEuclideanLin v =
      (nullProj A J).toEuclideanLin (Q.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  have hv0 : ((nullProj A J).toEuclideanLin v).ofLp = v.ofLp :=
    congrArg WithLp.ofLp (nullProj_apply_eq_self hv)
  rw [compressedHessian_def, toEuclideanLin_apply_coord (nullProj A J * Q * nullProj A J),
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← toEuclideanLin_apply_coord (nullProj A J) v, hv0,
    ← toEuclideanLin_apply_coord Q v,
    ← toEuclideanLin_apply_coord (nullProj A J) (Q.toEuclideanLin v)]

/-- Least-squares multiplier vector `p_J(x) = -(A_J A_Jᵀ)⁻¹ A_J ∇f(x)`. -/
def lsMultiplier (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin m)) : J → ℝ :=
  -(((submatrixRows A J * (submatrixRows A J)ᵀ)⁻¹ * submatrixRows A J) *ᵥ (quadGrad Q c x).ofLp)
theorem lsMultiplier_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin m)) :
    lsMultiplier Q A c x J =
      -(((submatrixRows A J * (submatrixRows A J)ᵀ)⁻¹ * submatrixRows A J) *ᵥ
        (quadGrad Q c x).ofLp) := by rfl

theorem neg_quadGrad_eq_neg_nullProj_add_lsMultiplier (hJ : HasLinearIndependentRows A J)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    -quadGrad Q c x = -(nullProj A J).toEuclideanLin (quadGrad Q c x) +
      (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 (lsMultiplier Q A c x J)) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_neg, WithLp.ofLp_add, WithLp.ofLp_neg,
    ofLp_toEuclideanLin (nullProj A J),
    ofLp_toEuclideanLin (submatrixRows A J)ᵀ, WithLp.ofLp_toLp,
    nullProj_eq_one_sub_of_hasLinearIndependentRows hJ, lsMultiplier_def]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.mul_assoc,
    Matrix.mulVec_mulVec]
  abel

theorem nnls_explicit_formula (hx : x ∈ qpPolyhedron A b)
    (hp : IsLINNLSSolution Q A b c x p) :
    ∀ j : activeSet p, p j.1 = lsMultiplier Q A c x (activeSet p) j := by
  have hp_sn := ((isNNLSSolution_iff_eq_slowNormal hx).mp hp.1).2
  have hsum := (moreau_decomp_qp Q c hx).1
  have horth := (moreau_decomp_qp Q c hx).2.1
  have hd_ker : ∀ j ∈ activeSet p, (A *ᵥ (slowDirection Q A b c x).ofLp) j = 0 := fun j hj ↦ by
    have hproj := (mem_bouligandTangentCone_qpPolyhedron_iff hx).mp
      (moreau_decomp_qp Q c hx).2.2.1
    have hle := hproj j (activeSet_subset_equicorrelationSet hp.1.1 hj)
    have hsum_orth : ∑ i : Fin m, p i * (A *ᵥ (slowDirection Q A b c x).ofLp) i = 0 := by
      calc ∑ i : Fin m, p i * (A *ᵥ (slowDirection Q A b c x).ofLp) i
          = ⟪WithLp.toLp 2 p, A.toEuclideanLin (slowDirection Q A b c x)⟫_ℝ := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        _ = ⟪Aᵀ.toEuclideanLin (WithLp.toLp 2 p), slowDirection Q A b c x⟫_ℝ :=
            (inner_transpose_toEuclideanLin A _ _).symm
        _ = 0 := by rw [hp_sn, horth]
    have hnonpos : ∀ i ∈ Finset.univ, p i * (A *ᵥ (slowDirection Q A b c x).ofLp) i ≤ 0 :=
      fun i _ ↦ by
        by_cases hi : i ∈ equicorrelationSet A b x
        · exact mul_nonpos_of_nonneg_of_nonpos (hp.1.1.1 i) (hproj i hi)
        · simp [hp.1.1.2 i hi]
    have hterm0 : p j * (A *ᵥ (slowDirection Q A b c x).ofLp) j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum_orth j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm0).resolve_left (mem_activeSet_iff.mp hj).ne'
  have hJ_sub : (submatrixRows A (activeSet p))ᵀ.mulVec (fun j : activeSet p ↦ p j.1) =
      (submatrixRows A (activeSet p))ᵀ.mulVec (lsMultiplier Q A c x (activeSet p)) := by
    have hleft : Aᵀ.toEuclideanLin (WithLp.toLp 2 p) =
        (submatrixRows A (activeSet p))ᵀ.toEuclideanLin (WithLp.toLp 2 fun j ↦ p j.1) :=
      transpose_toEuclideanLin_eq_submatrixRows A (activeSet p) p
        (fun i hi ↦ eq_zero_of_notMem_activeSet hp.1.1.1 hi)
    have h_ls := neg_quadGrad_eq_neg_nullProj_add_lsMultiplier hp.2 Q c x
    have hker_proj : (submatrixRows A (activeSet p)).toEuclideanLin
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 p)) =
        (submatrixRows A (activeSet p)).toEuclideanLin (-quadGrad Q c x) := by
      have hd0 : (submatrixRows A (activeSet p)).toEuclideanLin (slowDirection Q A b c x) = 0 := by
        apply WithLp.ofLp_injective 2; ext j; exact hd_ker j.1 j.2
      rw [hp_sn]
      calc (submatrixRows A (activeSet p)).toEuclideanLin (slowNormal Q A b c x)
          = (submatrixRows A (activeSet p)).toEuclideanLin
              (slowNormal Q A b c x + slowDirection Q A b c x) := by rw [map_add, hd0, add_zero]
        _ = (submatrixRows A (activeSet p)).toEuclideanLin (-quadGrad Q c x) := by rw [← hsum]
    have hg_proj : (submatrixRows A (activeSet p)).toEuclideanLin
        ((nullProj A (activeSet p)).toEuclideanLin (quadGrad Q c x)) = 0 := by
      apply WithLp.ofLp_injective 2; ext j; exact mulVec_nullProj_apply_of_mem j.2
    have h_ls_proj : (submatrixRows A (activeSet p)).toEuclideanLin
        ((submatrixRows A (activeSet p))ᵀ.toEuclideanLin
          (WithLp.toLp 2 (lsMultiplier Q A c x (activeSet p)))) =
        (submatrixRows A (activeSet p)).toEuclideanLin (-quadGrad Q c x) := by
      have h1 := congrArg (submatrixRows A (activeSet p)).toEuclideanLin h_ls
      simp only [map_add, map_neg, hg_proj, neg_zero, zero_add] at h1
      simpa [map_neg] using h1.symm
    have hgram : (submatrixRows A (activeSet p) * (submatrixRows A (activeSet p))ᵀ) *ᵥ
        (fun j ↦ p j.1) =
        (submatrixRows A (activeSet p) * (submatrixRows A (activeSet p))ᵀ) *ᵥ
          lsMultiplier Q A c x (activeSet p) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hvec : (submatrixRows A (activeSet p)).toEuclideanLin
          ((submatrixRows A (activeSet p))ᵀ.toEuclideanLin (WithLp.toLp 2 fun j ↦ p j.1)) =
          (submatrixRows A (activeSet p)).toEuclideanLin
            ((submatrixRows A (activeSet p))ᵀ.toEuclideanLin
              (WithLp.toLp 2 (lsMultiplier Q A c x (activeSet p)))) := by
        rw [← hleft, hker_proj, h_ls_proj]
      simpa [ofLp_toEuclideanLin] using congrArg WithLp.ofLp hvec
    have heq_w : (fun j : activeSet p ↦ p j.1) = lsMultiplier Q A c x (activeSet p) :=
      Matrix.mulVec_injective_of_isUnit (isUnit_gram_of_hasLinearIndependentRows hp.2) hgram
    change (submatrixRows A (activeSet p))ᵀ *ᵥ (fun j : activeSet p ↦ p j.1) =
      (submatrixRows A (activeSet p))ᵀ *ᵥ lsMultiplier Q A c x (activeSet p)
    rw [heq_w]
  exact congrFun ((hasLinearIndependentRows_iff_injective_transpose A (activeSet p)).mp hp.2 hJ_sub)

theorem slowDirection_eq_neg_nullProj_quadGrad (hx : x ∈ qpPolyhedron A b)
    (hp : IsLINNLSSolution Q A b c x p) :
    slowDirection Q A b c x = -(nullProj A (activeSet p)).toEuclideanLin (quadGrad Q c x) := by
  have hp_sn := ((isNNLSSolution_iff_eq_slowNormal hx).mp hp.1).2
  have hsum := (moreau_decomp_qp Q c hx).1
  have hleft : slowNormal Q A b c x =
      (submatrixRows A (activeSet p))ᵀ.toEuclideanLin
        (WithLp.toLp 2 (lsMultiplier Q A c x (activeSet p))) := by
    rw [← hp_sn, transpose_toEuclideanLin_eq_submatrixRows A (activeSet p) p
      (fun i hi ↦ eq_zero_of_notMem_activeSet hp.1.1.1 hi)]
    congr 2; ext j; exact nnls_explicit_formula hx hp j
  have h_ls := neg_quadGrad_eq_neg_nullProj_add_lsMultiplier hp.2 Q c x
  rw [hsum, hleft] at h_ls
  exact add_right_cancel ((add_comm (slowDirection Q A b c x) _).trans h_ls)

end NullProjAndMultipliers

section KKTAndSCC
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x : EuclideanSpace ℝ (Fin n)} {p q : Fin m → ℝ}

/-- NNLS KKT condition (3a): `[A d(x)]_{E(x)} ≤ 0`. -/
theorem nnls_kkt_primal (hx : x ∈ qpPolyhedron A b) :
    ∀ i ∈ equicorrelationSet A b x, (A *ᵥ (slowDirection Q A b c x).ofLp) i ≤ 0 :=
  (mem_bouligandTangentCone_qpPolyhedron_iff hx).mp (moreau_decomp_qp Q c hx).2.2.1

/-- NNLS KKT condition (3b): `p_i * [A d(x)]_i = 0` for all `i : Fin m`. -/
theorem nnls_kkt_comp (hx : x ∈ qpPolyhedron A b) (hp : IsNNLSSolution Q A b c x p) :
    ∀ i : Fin m, p i * (A *ᵥ (slowDirection Q A b c x).ofLp) i = 0 := by
  have hsn := ((isNNLSSolution_iff_eq_slowNormal hx).mp hp).2
  have horth := (moreau_decomp_qp Q c hx).2.1
  have hsum0 : ∑ i : Fin m, p i * (A *ᵥ (slowDirection Q A b c x).ofLp) i = 0 := by
    calc ∑ i : Fin m, p i * (A *ᵥ (slowDirection Q A b c x).ofLp) i
        = ⟪WithLp.toLp 2 p, A.toEuclideanLin (slowDirection Q A b c x)⟫_ℝ := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      _ = ⟪Aᵀ.toEuclideanLin (WithLp.toLp 2 p), slowDirection Q A b c x⟫_ℝ :=
          (inner_transpose_toEuclideanLin A _ _).symm
      _ = 0 := by rw [hsn, horth]
  have hnonpos : ∀ i ∈ Finset.univ, p i * (A *ᵥ (slowDirection Q A b c x).ofLp) i ≤ 0 :=
    fun i _ ↦ by
      by_cases hi : i ∈ equicorrelationSet A b x
      · exact mul_nonpos_of_nonneg_of_nonpos (hp.1.1 i) (nnls_kkt_primal hx i hi)
      · simp [hp.1.2 i hi]
  exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0 i (Finset.mem_univ i)

/-- NNLS KKT condition (3c): `[A d(x)]_i = 0` for every `i ∈ activeSet p`. -/
theorem nnls_kkt_active_zero (hx : x ∈ qpPolyhedron A b) (hp : IsNNLSSolution Q A b c x p)
    {i : Fin m} (hi : i ∈ activeSet p) : (A *ᵥ (slowDirection Q A b c x).ofLp) i = 0 :=
  (mul_eq_zero.mp (nnls_kkt_comp hx hp i)).resolve_left (mem_activeSet_iff.mp hi).ne'

/-- NNLS KKT condition (3d): `‖d(x)‖² + ⟪∇f(x), d(x)⟫ = 0`. -/
theorem nnls_kkt_orth (hx : x ∈ qpPolyhedron A b) :
    ‖slowDirection Q A b c x‖ ^ 2 + ⟪quadGrad Q c x, slowDirection Q A b c x⟫_ℝ = 0 := by
  have hsum := (moreau_decomp_qp Q c hx).1
  have horth := (moreau_decomp_qp Q c hx).2.1
  have hgrad : quadGrad Q c x = -slowNormal Q A b c x - slowDirection Q A b c x := by
    calc quadGrad Q c x
        = -(-quadGrad Q c x) := by abel
      _ = -(slowNormal Q A b c x + slowDirection Q A b c x) := by rw [hsum]
      _ = -slowNormal Q A b c x - slowDirection Q A b c x := by abel
  rw [hgrad, inner_sub_left, inner_neg_left, horth, neg_zero, zero_sub,
    real_inner_self_eq_norm_sq]; ring

/-- Necessary and sufficient KKT characterization of NNLS optimality at `x ∈ qpPolyhedron A b`. -/
theorem isNNLSSolution_iff_kkt (hx : x ∈ qpPolyhedron A b) :
    IsNNLSSolution Q A b c x p ↔
      IsNNLSFeasible A b x p ∧
        (∀ i ∈ equicorrelationSet A b x,
          (A *ᵥ (-Aᵀ.toEuclideanLin (WithLp.toLp 2 p) - quadGrad Q c x).ofLp) i ≤ 0) ∧
        ∀ i : Fin m,
          p i * (A *ᵥ (-Aᵀ.toEuclideanLin (WithLp.toLp 2 p) - quadGrad Q c x).ofLp) i = 0 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hp_feas, hprimal, hcomp⟩ ↦ ?_⟩
  · rw [← slowDirection_eq_of_isNNLSSolution hx hp]
    exact ⟨hp.1, nnls_kkt_primal hx, nnls_kkt_comp hx hp⟩
  · set d := -Aᵀ.toEuclideanLin (WithLp.toLp 2 p) - quadGrad Q c x
    have hn_mem :
        Aᵀ.toEuclideanLin (WithLp.toLp 2 p) ∈ Optimization.normalCone (qpPolyhedron A b) x :=
      (mem_normalCone_qpPolyhedron_iff hx).mpr ⟨p, hp_feas.1, hp_feas.2, rfl⟩
    have hd_mem : d ∈ Optimization.bouligandTangentCone (qpPolyhedron A b) x :=
      (mem_bouligandTangentCone_qpPolyhedron_iff hx).mpr hprimal
    have horth : ⟪Aᵀ.toEuclideanLin (WithLp.toLp 2 p), d⟫_ℝ = 0 := by
      rw [inner_transpose_toEuclideanLin]
      change ∑ i : Fin m, (A *ᵥ d.ofLp) i * p i = 0
      simp_rw [mul_comm ((A *ᵥ d.ofLp) _) (p _), hcomp, Finset.sum_const_zero]
    have hpol := Optimization.polarCone_normalCone_eq_bouligandTangentCone
      (convex_qpPolyhedron A b) hx
    have hnc_ne : (Optimization.normalCone (qpPolyhedron A b) x).Nonempty :=
      ⟨0, Optimization.zero_mem_normalCone hx⟩
    have hnc_cl := Optimization.isClosed_normalCone (qpPolyhedron A b) x
    have hnc_cv := Optimization.convex_normalCone (qpPolyhedron A b) x
    have hmoreau := (Optimization.moreau_decomp_metricProj_iff hnc_ne hnc_cl hnc_cv
      (fun _ hr _ hu ↦ Optimization.smul_mem_normalCone hr hu)
      (z := -quadGrad Q c x) (x := Aᵀ.toEuclideanLin (WithLp.toLp 2 p)) (y := d)).mpr
      ⟨hn_mem, hpol ▸ hd_mem, horth, by dsimp [d]; abel⟩
    exact (isNNLSSolution_iff_eq_slowNormal hx).mpr
      ⟨hp_feas, by rw [slowNormal_def]; exact hmoreau.1⟩

/-- Strict complementarity `(SCC)` for an NNLS solution `p` at `x`: every row in `E(x) \ J(p)`
satisfies `[A d(x)]_i < 0`. -/
def SatisfiesSCC (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) : Prop :=
  ∀ i ∈ equicorrelationSet A b x \ activeSet p, (A *ᵥ (slowDirection Q A b c x).ofLp) i < 0
theorem satisfiesSCC_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) :
    SatisfiesSCC Q A b c x p =
      (∀ i ∈ equicorrelationSet A b x \ activeSet p,
        (A *ᵥ (slowDirection Q A b c x).ofLp) i < 0) := by
  rfl
@[simp, grind =] theorem satisfiesSCC_iff :
    SatisfiesSCC Q A b c x p ↔
      ∀ i ∈ equicorrelationSet A b x \ activeSet p,
        (A *ᵥ (slowDirection Q A b c x).ofLp) i < 0 := by
  rfl

/-- Any two NNLS solutions under `(SCC)` + `(LI)` agree on `activeSet` and on all components. -/
theorem eq_of_isNNLSSolution_of_satisfiesSCC (hx : x ∈ qpPolyhedron A b)
    (hp : IsLINNLSSolution Q A b c x p) (hscc : SatisfiesSCC Q A b c x p)
    (hq : IsNNLSSolution Q A b c x q) : q = p := by
  have hsub : activeSet q ⊆ activeSet p := fun i hi ↦ by
    by_contra hi_not
    have hiE : i ∈ equicorrelationSet A b x := activeSet_subset_equicorrelationSet hq.1 hi
    have hlt := hscc i (Finset.mem_sdiff.mpr ⟨hiE, hi_not⟩)
    exact hlt.ne (nnls_kkt_active_zero hx hq hi)
  have hsum_eq : Aᵀ.toEuclideanLin (WithLp.toLp 2 q) = Aᵀ.toEuclideanLin (WithLp.toLp 2 p) := by
    rw [((isNNLSSolution_iff_eq_slowNormal hx).mp hq).2,
      ((isNNLSSolution_iff_eq_slowNormal hx).mp hp.1).2]
  have hsub_eq : (submatrixRows A (activeSet p))ᵀ.mulVec (fun j : activeSet p ↦ q j.1) =
      (submatrixRows A (activeSet p))ᵀ.mulVec (fun j : activeSet p ↦ p j.1) := by
    have h1 := transpose_toEuclideanLin_eq_submatrixRows A (activeSet p) q (fun i hi ↦
      eq_zero_of_notMem_activeSet hq.1.1 fun hq_act ↦ hi (hsub hq_act))
    have h2 := transpose_toEuclideanLin_eq_submatrixRows A (activeSet p) p (fun i hi ↦
      eq_zero_of_notMem_activeSet hp.1.1.1 hi)
    have h3 : (submatrixRows A (activeSet p))ᵀ.toEuclideanLin (WithLp.toLp 2 fun j ↦ q j.1) =
        (submatrixRows A (activeSet p))ᵀ.toEuclideanLin (WithLp.toLp 2 fun j ↦ p j.1) := by
      rw [← h1, ← h2, hsum_eq]
    simpa [ofLp_toEuclideanLin] using congrArg WithLp.ofLp h3
  have hJ_eq := (hasLinearIndependentRows_iff_injective_transpose A (activeSet p)).mp hp.2 hsub_eq
  funext i
  by_cases hi : i ∈ activeSet p
  · exact congrFun hJ_eq ⟨i, hi⟩
  · have hqi : q i = 0 := eq_zero_of_notMem_activeSet hq.1.1 fun hq_act ↦ hi (hsub hq_act)
    have hpi : p i = 0 := eq_zero_of_notMem_activeSet hp.1.1.1 hi
    rw [hqi, hpi]

/-- The grazing set `G(x) = {i ∈ E(x) \ J(p) : [A d(x)]_i = 0}` where `(SCC)` fails. -/
def grazingSet (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) : Finset (Fin m) :=
  (equicorrelationSet A b x \ activeSet p).filter
    (fun i ↦ (A *ᵥ (slowDirection Q A b c x).ofLp) i = 0)
theorem grazingSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) (p : Fin m → ℝ) :
    grazingSet Q A b c x p =
      (equicorrelationSet A b x \ activeSet p).filter
        (fun i ↦ (A *ᵥ (slowDirection Q A b c x).ofLp) i = 0) := by rfl
@[simp, grind =] theorem mem_grazingSet_iff {i : Fin m} :
    i ∈ grazingSet Q A b c x p ↔
      i ∈ equicorrelationSet A b x ∧ i ∉ activeSet p ∧
        (A *ᵥ (slowDirection Q A b c x).ofLp) i = 0 := by
  simp [grazingSet_def, and_assoc]

theorem satisfiesSCC_iff_grazingSet_empty (hx : x ∈ qpPolyhedron A b) :
    SatisfiesSCC Q A b c x p ↔ grazingSet Q A b c x p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun hscc i hi ↦ ?_, fun hnot i hi ↦ ?_⟩
  · rw [mem_grazingSet_iff] at hi
    exact (hscc i (Finset.mem_sdiff.mpr ⟨hi.1, hi.2.1⟩)).ne hi.2.2
  · rw [Finset.mem_sdiff] at hi
    exact lt_of_le_of_ne (nnls_kkt_primal hx i hi.1) fun h0 ↦
      hnot i (mem_grazingSet_iff.mpr ⟨hi.1, hi.2, h0⟩)

theorem activeSet_union_grazingSet_eq (hx : x ∈ qpPolyhedron A b)
    (hp : IsNNLSSolution Q A b c x p) :
    activeSet p ∪ grazingSet Q A b c x p =
      (equicorrelationSet A b x).filter (fun i ↦ (A *ᵥ (slowDirection Q A b c x).ofLp) i = 0) := by
  ext i
  rw [Finset.mem_union, Finset.mem_filter, mem_grazingSet_iff]
  refine ⟨?_, ?_⟩
  · rintro (hi | ⟨hiE, _, h0⟩)
    · exact ⟨activeSet_subset_equicorrelationSet hp.1 hi, nnls_kkt_active_zero hx hp hi⟩
    · exact ⟨hiE, h0⟩
  · rintro ⟨hiE, h0⟩
    by_cases hi : i ∈ activeSet p
    · exact Or.inl hi
    · exact Or.inr ⟨hiE, hi, h0⟩

end KKTAndSCC

section SpectralAndSteps
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x : EuclideanSpace ℝ (Fin n)}

/-- Euclidean operator norm of a real matrix `M : Matrix (Fin m) (Fin n) ℝ`. -/
def opNormMat (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖M.toEuclideanLin.toContinuousLinearMap‖
theorem opNormMat_def (M : Matrix (Fin m) (Fin n) ℝ) :
    opNormMat M = ‖M.toEuclideanLin.toContinuousLinearMap‖ := by rfl
theorem opNormMat_eq_norm (M : Matrix (Fin m) (Fin n) ℝ) : opNormMat M = ‖M‖ := by
  rw [opNormMat_def, Matrix.l2_opNorm_def]; rfl
theorem opNormMat_nonneg (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ opNormMat M := norm_nonneg _
theorem norm_toEuclideanLin_le_opNormMat (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ opNormMat M * ‖v‖ :=
  M.toEuclideanLin.toContinuousLinearMap.le_opNorm v
theorem inner_toEuclideanLin_le_opNormMat (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪v, Q.toEuclideanLin v⟫_ℝ ≤ opNormMat Q * ‖v‖ ^ 2 := by
  have h1 := (real_inner_le_norm v (Q.toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNormMat Q v) (norm_nonneg v))
  nlinarith [sq_nonneg ‖v‖]

theorem opNormMat_compressedHessian_le (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    opNormMat (compressedHessian Q A J) ≤ opNormMat Q := by
  rw [opNormMat_eq_norm, compressedHessian_def]
  have h1 := (Matrix.l2_opNorm_mul (nullProj A J * Q) (nullProj A J)).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_nullProj_le_one A J) (norm_nonneg _))
  have h2 := (Matrix.l2_opNorm_mul (nullProj A J) Q).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_nullProj_le_one A J) (norm_nonneg _))
  linarith [opNormMat_eq_norm Q]

theorem norm_compressedHessian_apply_le (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(compressedHessian Q A J).toEuclideanLin v‖ ≤ opNormMat Q * ‖v‖ :=
  (norm_toEuclideanLin_le_opNormMat _ v).trans
    (mul_le_mul_of_nonneg_right (opNormMat_compressedHessian_le Q A J) (norm_nonneg v))

theorem norm_nullProj_mul_apply_le (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(nullProj A J * Q).toEuclideanLin v‖ ≤ opNormMat Q * ‖v‖ := by
  have hmul : (nullProj A J * Q).toEuclideanLin v =
      (nullProj A J).toEuclideanLin (Q.toEuclideanLin v) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_mulVec]
  rw [hmul]
  exact (norm_nullProj_apply_le A J _).trans (norm_toEuclideanLin_le_opNormMat Q v)

/-- For SPSD `Q` with `0 < n`, `opNormMat Q` equals the largest eigenvalue of `Q`. -/
theorem opNormMat_eq_sup_eigenvalues [NeZero n] (hQ : Q.PosSemidef) :
    opNormMat Q = Finset.univ.sup' Finset.univ_nonempty hQ.1.eigenvalues := by
  rw [opNormMat_eq_norm, hQ.l2_opNorm_eq_eigenvalues₀_zero]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have h0 : hQ.1.eigenvalues (e ⟨0, Fintype.card_pos⟩) = hQ.1.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    congrArg hQ.1.eigenvalues₀ (e.symm_apply_apply _)
  refine le_antisymm ?_ ?_
  · rw [← h0]; exact Finset.le_sup' hQ.1.eigenvalues (Finset.mem_univ _)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact hQ.1.eigenvalues₀_antitone (Fin.zero_le _)

/-- Maximum feasible step length `Δ_feas(x)` along the direction `d(x)`. -/
def deltaFeas (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (Finset.univ \ equicorrelationSet A b x).inf fun i ↦
    ENNReal.ofReal (b i - (A *ᵥ x.ofLp) i) /
      ENNReal.ofReal (max 0 ((A *ᵥ (slowDirection Q A b c x).ofLp) i))
theorem deltaFeas_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    deltaFeas Q A b c x =
      (Finset.univ \ equicorrelationSet A b x).inf fun i ↦
        ENNReal.ofReal (b i - (A *ᵥ x.ofLp) i) /
          ENNReal.ofReal (max 0 ((A *ᵥ (slowDirection Q A b c x).ofLp) i)) := by rfl

theorem deltaFeas_pos (hx : x ∈ qpPolyhedron A b) : 0 < deltaFeas Q A b c x := by
  rw [deltaFeas_def, Finset.lt_inf_iff]
  · intro i hi
    have hlt := lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx (Finset.mem_sdiff.mp hi).2
    have hnum : 0 < ENNReal.ofReal (b i - (A *ᵥ x.ofLp) i) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    exact ENNReal.div_pos hnum.ne' ENNReal.ofReal_ne_top
  · exact ENNReal.zero_lt_top

theorem add_smul_mem_qpPolyhedron_iff_le_deltaFeas (hx : x ∈ qpPolyhedron A b) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    x + Δ • slowDirection Q A b c x ∈ qpPolyhedron A b ↔
      ENNReal.ofReal Δ ≤ deltaFeas Q A b c x := by
  rw [mem_qpPolyhedron_iff, deltaFeas_def, Finset.le_inf_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hxi : (A *ᵥ (x + Δ • slowDirection Q A b c x).ofLp) i ≤ b i := h i
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi
    by_cases hAd : (A *ᵥ (slowDirection Q A b c x).ofLp) i ≤ 0
    · have hmax : max 0 ((A *ᵥ (slowDirection Q A b c x).ofLp) i) = 0 := max_eq_left hAd
      rw [hmax, ENNReal.ofReal_zero, ENNReal.div_zero
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr
          (lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx
            (Finset.mem_sdiff.mp hi).2))).ne']
      exact le_top
    · push Not at hAd
      have hmax : max 0 ((A *ᵥ (slowDirection Q A b c x).ofLp) i) =
          (A *ᵥ (slowDirection Q A b c x).ofLp) i := max_eq_right hAd.le
      rw [hmax, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hAd).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hΔ,
        ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (mem_qpPolyhedron_iff.mp hx i))]
      linarith
  · rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hiE : i ∈ equicorrelationSet A b x
    · have hAx : (A *ᵥ x.ofLp) i = b i := mem_equicorrelationSet_iff.mp hiE
      have hAd : (A *ᵥ (slowDirection Q A b c x).ofLp) i ≤ 0 := nnls_kkt_primal hx i hiE
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hΔ hAd]
    · have hi_sdiff : i ∈ Finset.univ \ equicorrelationSet A b x :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiE⟩
      have hle := h i hi_sdiff
      by_cases hAd : (A *ᵥ (slowDirection Q A b c x).ofLp) i ≤ 0
      · linarith [mem_qpPolyhedron_iff.mp hx i, mul_nonpos_of_nonneg_of_nonpos hΔ hAd]
      · push Not at hAd
        have hmax : max 0 ((A *ᵥ (slowDirection Q A b c x).ofLp) i) =
            (A *ᵥ (slowDirection Q A b c x).ofLp) i := max_eq_right hAd.le
        rw [hmax, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hAd).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hΔ,
          ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (mem_qpPolyhedron_iff.mp hx i))] at hle
        linarith

theorem lt_b_of_lt_deltaFeas (hx : x ∈ qpPolyhedron A b) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hΔ_lt : ENNReal.ofReal Δ < deltaFeas Q A b c x) {i : Fin m}
    (hi : i ∉ equicorrelationSet A b x) :
    (A *ᵥ (x + Δ • slowDirection Q A b c x).ofLp) i < b i := by
  have hi_sdiff : i ∈ Finset.univ \ equicorrelationSet A b x :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
  have hlt := lt_of_lt_of_le hΔ_lt (Finset.inf_le hi_sdiff)
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hAd : (A *ᵥ (slowDirection Q A b c x).ofLp) i ≤ 0
  · linarith [lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx hi,
      mul_nonpos_of_nonneg_of_nonpos hΔ hAd]
  · push Not at hAd
    have hmax : max 0 ((A *ᵥ (slowDirection Q A b c x).ofLp) i) =
        (A *ᵥ (slowDirection Q A b c x).ofLp) i := max_eq_right hAd.le
    rw [hmax, ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hAd).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hΔ,
      ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr
        (lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx hi))] at hlt
    linarith

/-- Exact quadratic objective expansion along `x + Δ • d(x)` at `x ∈ C`. -/
theorem quadFun_along_slowDirection (hQ : Q.IsSymm) (hx : x ∈ qpPolyhedron A b) (Δ : ℝ) :
    quadFun Q c (x + Δ • slowDirection Q A b c x) =
      quadFun Q c x - Δ * ‖slowDirection Q A b c x‖ ^ 2 +
        (Δ ^ 2 / 2) * ⟪slowDirection Q A b c x, Q.toEuclideanLin (slowDirection Q A b c x)⟫_ℝ := by
  rw [quadFun_add_smul hQ c x (slowDirection Q A b c x) Δ]
  have horth : ⟪quadGrad Q c x, slowDirection Q A b c x⟫_ℝ = -‖slowDirection Q A b c x‖ ^ 2 := by
    linarith [nnls_kkt_orth (Q := Q) (A := A) (b := b) (c := c) hx]
  rw [horth]; ring

/-- Whenever `deltaFeas Q A b c x ≠ ⊤`, some constraint `i ∉ E(x)` blocks the ray at
`Δ = (deltaFeas Q A b c x).toReal` with `[A d(x)]_i > 0`. -/
theorem exists_blocking_wall_of_deltaFeas_ne_top (hx : x ∈ qpPolyhedron A b)
    (hfin : deltaFeas Q A b c x ≠ ⊤) :
    ∃ i : Fin m, i ∉ equicorrelationSet A b x ∧
      0 < (A *ᵥ (slowDirection Q A b c x).ofLp) i ∧
      (A *ᵥ (x + (deltaFeas Q A b c x).toReal • slowDirection Q A b c x).ofLp) i = b i ∧
      (deltaFeas Q A b c x).toReal =
        (b i - (A *ᵥ x.ofLp) i) / (A *ᵥ (slowDirection Q A b c x).ofLp) i := by
  set S := Finset.univ \ equicorrelationSet A b x
  let f : Fin m → ℝ≥0∞ := fun i ↦
    ENNReal.ofReal (b i - (A *ᵥ x.ofLp) i) /
      ENNReal.ofReal (max 0 ((A *ᵥ (slowDirection Q A b c x).ofLp) i))
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    apply hfin
    rw [deltaFeas_def]
    change S.inf f = ⊤
    rw [h_empty, Finset.inf_empty]
  obtain ⟨i, hiS, hi_eq⟩ := Finset.exists_mem_eq_inf S hS_ne f
  have hi_not : i ∉ equicorrelationSet A b x := (Finset.mem_sdiff.mp hiS).2
  have hi_eq' : deltaFeas Q A b c x = f i := by rw [deltaFeas_def]; exact hi_eq
  have hfi_ne_top : f i ≠ ⊤ := hi_eq' ▸ hfin
  have hAd_pos : 0 < (A *ᵥ (slowDirection Q A b c x).ofLp) i := by
    by_contra hle; push Not at hle
    apply hfi_ne_top
    dsimp [f]; rw [max_eq_left hle, ENNReal.ofReal_zero, ENNReal.div_zero]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr
      (lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx hi_not))).ne'
  have hmax : max 0 ((A *ᵥ (slowDirection Q A b c x).ofLp) i) =
      (A *ᵥ (slowDirection Q A b c x).ofLp) i := max_eq_right hAd_pos.le
  have hreal : (deltaFeas Q A b c x).toReal =
      (b i - (A *ᵥ x.ofLp) i) / (A *ᵥ (slowDirection Q A b c x).ofLp) i := by
    have hnum_nonneg : 0 ≤ b i - (A *ᵥ x.ofLp) i :=
      sub_nonneg.mpr (mem_qpPolyhedron_iff.mp hx i)
    rw [hi_eq']; dsimp [f]; rw [hmax, ← ENNReal.ofReal_div_of_pos hAd_pos, ENNReal.toReal_ofReal
      (div_nonneg hnum_nonneg hAd_pos.le)]
  refine ⟨i, hi_not, hAd_pos, ?_, hreal⟩
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hreal, div_mul_cancel₀ _ hAd_pos.ne']
  ring

/-- Parabola-minimizing step size `‖d(x)‖² / ⟪d(x), Q d(x)⟫` in `ℝ≥0∞`. -/
def msdParabolaStep (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖slowDirection Q A b c x‖ ^ 2) /
    ENNReal.ofReal ⟪slowDirection Q A b c x, Q.toEuclideanLin (slowDirection Q A b c x)⟫_ℝ
theorem msdParabolaStep_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    msdParabolaStep Q A b c x =
      ENNReal.ofReal (‖slowDirection Q A b c x‖ ^ 2) /
        ENNReal.ofReal ⟪slowDirection Q A b c x, Q.toEuclideanLin (slowDirection Q A b c x)⟫_ℝ := by
  rfl

/-- Minimal selection descent (MSD) step length `min Δ_feas Δ_*`. -/
def msdStep (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  min (deltaFeas Q A b c x) (msdParabolaStep Q A b c x)
theorem msdStep_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    msdStep Q A b c x = min (deltaFeas Q A b c x) (msdParabolaStep Q A b c x) := by rfl

/-- Single-step update map of minimal selection descent (MSD with `ε = 0`). -/
def msdNext (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if slowDirection Q A b c x = 0 ∨ msdStep Q A b c x = ⊤ then x
  else x + (msdStep Q A b c x).toReal • slowDirection Q A b c x
theorem msdNext_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    msdNext Q A b c x =
      if slowDirection Q A b c x = 0 ∨ msdStep Q A b c x = ⊤ then x
      else x + (msdStep Q A b c x).toReal • slowDirection Q A b c x := by rfl

/-- Sequence of iterates of minimal selection descent (MSD with `ε = 0`) initialized at `x₀`. -/
def msdIter (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => msdNext Q A b c (msdIter Q A b c x₀ k)
@[simp] theorem msdIter_zero (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) :
    msdIter Q A b c x₀ 0 = x₀ := by rfl
@[simp] theorem msdIter_succ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    msdIter Q A b c x₀ (k + 1) = msdNext Q A b c (msdIter Q A b c x₀ k) := by rfl

theorem msdNext_mem_qpPolyhedron (hx : x ∈ qpPolyhedron A b) :
    msdNext Q A b c x ∈ qpPolyhedron A b := by
  rw [msdNext_def]; split_ifs with h
  · exact hx
  · push Not at h
    exact (add_smul_mem_qpPolyhedron_iff_le_deltaFeas hx ENNReal.toReal_nonneg).mpr
      ((ENNReal.ofReal_toReal h.2).le.trans (min_le_left _ _))

theorem msdIter_mem_qpPolyhedron {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ qpPolyhedron A b) :
    ∀ k : ℕ, msdIter Q A b c x₀ k ∈ qpPolyhedron A b
  | 0 => hx₀
  | k + 1 => msdNext_mem_qpPolyhedron (msdIter_mem_qpPolyhedron hx₀ k)

theorem msdStep_pos (hx : x ∈ qpPolyhedron A b) (hd : slowDirection Q A b c x ≠ 0) :
    0 < msdStep Q A b c x := by
  rw [msdStep_def, lt_min_iff]
  refine ⟨deltaFeas_pos hx, ?_⟩
  rw [msdParabolaStep_def]
  exact ENNReal.div_pos
    (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))).ne'
    ENNReal.ofReal_ne_top

end SpectralAndSteps

section SharedConeLemmas
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x : EuclideanSpace ℝ (Fin n)} {J E : Finset (Fin m)}

/-- Cone-projection velocity identity: for linearly independent rows `J` with `p_J(x) ≥ 0`,
`-P^⊥_J ∇f(x) = proj_{A_J s ≤ 0}(-∇f(x))`. -/
theorem velocity_identity (hJ : HasLinearIndependentRows A J)
    (hp_nonneg : ∀ j : J, 0 ≤ lsMultiplier Q A c x J j) :
    -(nullProj A J).toEuclideanLin (quadGrad Q c x) =
      Optimization.metricProj
        {s : EuclideanSpace ℝ (Fin n) | ∀ j : J, (A *ᵥ s.ofLp) j.1 ≤ 0}
        (-quadGrad Q c x) := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := {s | ∀ j : J, (A *ᵥ s.ofLp) j.1 ≤ 0}
  have hK_ne : K.Nonempty := ⟨0, fun j ↦ by simp⟩
  have hK_cl : IsClosed K := by
    have heq : K = ⋂ j : J, {s : EuclideanSpace ℝ (Fin n) | ⟪rowVec A j.1, s⟫_ℝ ≤ 0} := by
      ext s; simp [K]
    rw [heq]; exact isClosed_iInter fun j ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const
  have hK_cv : Convex ℝ K := fun u hu v hv a b ha hb _ j ↦ by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hv j))
  rw [Optimization.eq_metricProj_iff hK_ne hK_cl hK_cv]
  refine ⟨fun j ↦ ?_, fun y hy ↦ ?_⟩
  · rw [WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply,
      mulVec_nullProj_apply_of_mem j.2, neg_zero]
  have hdecomp : -quadGrad Q c x - (-(nullProj A J).toEuclideanLin (quadGrad Q c x)) =
      (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 (lsMultiplier Q A c x J)) := by
    have h1 := neg_quadGrad_eq_neg_nullProj_add_lsMultiplier hJ Q c x
    calc -quadGrad Q c x - (-(nullProj A J).toEuclideanLin (quadGrad Q c x))
        = (-(nullProj A J).toEuclideanLin (quadGrad Q c x) +
            (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 (lsMultiplier Q A c x J))) -
            (-(nullProj A J).toEuclideanLin (quadGrad Q c x)) := by rw [← h1]
      _ = (submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 (lsMultiplier Q A c x J)) := by abel
  rw [hdecomp, inner_sub_right]
  have horth : ⟪(submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 (lsMultiplier Q A c x J)),
      -(nullProj A J).toEuclideanLin (quadGrad Q c x)⟫_ℝ = 0 := by
    rw [inner_transpose_gen (submatrixRows A J) (WithLp.toLp 2 (lsMultiplier Q A c x J))
      (-(nullProj A J).toEuclideanLin (quadGrad Q c x))]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simpa [ofLp_toEuclideanLin] using
      Or.inl (mulVec_nullProj_apply_of_mem (A := A) (J := J) (v := quadGrad Q c x) j.2)
  have hle :
      ⟪(submatrixRows A J)ᵀ.toEuclideanLin (WithLp.toLp 2 (lsMultiplier Q A c x J)), y⟫_ℝ ≤
        0 := by
    rw [inner_transpose_gen (submatrixRows A J)
      (WithLp.toLp 2 (lsMultiplier Q A c x J)) y]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg ?_ (hp_nonneg j)
    simpa [ofLp_toEuclideanLin] using hy j
  linarith

/-- Conic hull of rows `A_iᵀ` for `i ∈ E`, inside `EuclideanSpace ℝ (Fin n)`. -/
def activeRowCone (A : Matrix (Fin m) (Fin n) ℝ) (E : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i ∉ E, μ i = 0) ∧
    v = ∑ i ∈ E, μ i • rowVec A i}
theorem activeRowCone_def (A : Matrix (Fin m) (Fin n) ℝ) (E : Finset (Fin m)) :
    activeRowCone A E =
      {v | ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i ∉ E, μ i = 0) ∧
        v = ∑ i ∈ E, μ i • rowVec A i} := by rfl
@[simp, grind =] theorem mem_activeRowCone_iff {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ activeRowCone A E ↔
      ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i ∉ E, μ i = 0) ∧
        v = ∑ i ∈ E, μ i • rowVec A i := by rfl

private lemma exists_row_basis_extension (A : Matrix (Fin m) (Fin n) ℝ)
    {L E : Finset (Fin m)} (hLE : L ⊆ E) (hL : HasLinearIndependentRows A L) :
    ∃ B : Finset (Fin m), L ⊆ B ∧ B ⊆ E ∧ HasLinearIndependentRows A B ∧
      Submodule.span ℝ ((fun i ↦ rowVec A i) '' (B : Set (Fin m))) =
        Submodule.span ℝ ((fun i ↦ rowVec A i) '' (E : Set (Fin m))) := by
  classical
  have hind : ∀ k : ℕ, ∀ B : Finset (Fin m), B ⊆ E → HasLinearIndependentRows A B →
      (E \ B).card = k →
      ∃ B' : Finset (Fin m), B ⊆ B' ∧ B' ⊆ E ∧ HasLinearIndependentRows A B' ∧
        Submodule.span ℝ ((fun i ↦ rowVec A i) '' (B' : Set (Fin m))) =
          Submodule.span ℝ ((fun i ↦ rowVec A i) '' (E : Set (Fin m))) := by
    intro k
    induction k with
    | zero =>
      intro B hBE hB hcard
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact ⟨B, Finset.Subset.rfl, hBE, hB, by rw [Finset.Subset.antisymm hBE hcard]⟩
    | succ k ih =>
      intro B hBE hB hcard
      by_cases hspan :
          Submodule.span ℝ ((fun i ↦ rowVec A i) '' (B : Set (Fin m))) =
            Submodule.span ℝ ((fun i ↦ rowVec A i) '' (E : Set (Fin m)))
      · exact ⟨B, Finset.Subset.rfl, hBE, hB, hspan⟩
      · have hex : ∃ i ∈ E \ B,
            rowVec A i ∉ Submodule.span ℝ ((fun j ↦ rowVec A j) '' (B : Set (Fin m))) := by
          by_contra hall; push Not at hall
          apply hspan
          refine le_antisymm (Submodule.span_mono (Set.image_mono hBE)) (Submodule.span_le.mpr ?_)
          rintro _ ⟨i, hiE, rfl⟩
          by_cases hiB : i ∈ B
          · exact Submodule.subset_span ⟨i, hiB, rfl⟩
          · exact hall i (Finset.mem_sdiff.mpr ⟨hiE, hiB⟩)
        obtain ⟨i₀, hi₀, hnotmem⟩ := hex
        have hi₀E : i₀ ∈ E := (Finset.mem_sdiff.mp hi₀).1
        have hi₀B : i₀ ∉ B := (Finset.mem_sdiff.mp hi₀).2
        have hsum_split : ∀ g : ↥(insert i₀ B) → ℝ,
            ∑ j : ↥(insert i₀ B), g j • rowVec A j.1 =
              g ⟨i₀, Finset.mem_insert_self i₀ B⟩ • rowVec A i₀ +
                ∑ j : ↥B, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • rowVec A j.1 := by
          intro g
          let f : Fin m → EuclideanSpace ℝ (Fin n) := fun k ↦
            if hk : k ∈ insert i₀ B then g ⟨k, hk⟩ • rowVec A k else 0
          have hL : ∑ j : ↥(insert i₀ B), g j • rowVec A j.1 = ∑ k ∈ insert i₀ B, f k := by
            rw [← Finset.sum_coe_sort (insert i₀ B) f]
            exact Finset.sum_congr rfl fun j _ ↦ by
              dsimp [f]; split_ifs with hmem
              · rfl
              · exact absurd j.2 hmem
          have hR : ∑ j : ↥B, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • rowVec A j.1 =
              ∑ k ∈ B, f k := by
            rw [← Finset.sum_coe_sort B f]
            exact Finset.sum_congr rfl fun j _ ↦ by
              dsimp [f]; split_ifs with hmem
              · rfl
              · exact absurd (Finset.mem_insert_of_mem j.2) hmem
          rw [hL, hR, Finset.sum_insert hi₀B]
          dsimp [f]; split_ifs with hmem
          · rfl
          · exact absurd (Finset.mem_insert_self i₀ B) hmem
        have hBi₀_li : HasLinearIndependentRows A (insert i₀ B) := by
          rw [hasLinearIndependentRows_def, Fintype.linearIndependent_iff]
          intro g hg j
          have hg0 : g ⟨i₀, Finset.mem_insert_self i₀ B⟩ = 0 := by
            by_contra hgne
            have hmem_row : rowVec A i₀ ∈
                Submodule.span ℝ ((fun j ↦ rowVec A j) '' (B : Set (Fin m))) := by
              have hcomb : rowVec A i₀ =
                  -(g ⟨i₀, Finset.mem_insert_self i₀ B⟩)⁻¹ •
                    ∑ j : ↥B, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • rowVec A j.1 := by
                have hadd : g ⟨i₀, Finset.mem_insert_self i₀ B⟩ • rowVec A i₀ =
                    -(∑ j : ↥B, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • rowVec A j.1) :=
                  eq_neg_of_add_eq_zero_left ((hsum_split g) ▸ hg)
                rw [neg_smul, ← smul_neg, ← hadd, smul_smul, inv_mul_cancel₀ hgne, one_smul]
              rw [hcomb]
              exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, j.2, rfl⟩))
            exact hnotmem hmem_row
          have hjB : ∑ k : ↥B, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • rowVec A k.1 = 0 := by
            have hs := (hsum_split g).symm.trans hg
            rwa [hg0, zero_smul, zero_add] at hs
          have hB_coeffs := (Fintype.linearIndependent_iff.mp hB) _ hjB
          rcases Finset.mem_insert.mp j.2 with hj_eq | hj_mem
          · have hjeq : j = ⟨i₀, Finset.mem_insert_self i₀ B⟩ := Subtype.ext hj_eq
            rw [hjeq, hg0]
          · exact hB_coeffs ⟨j.1, hj_mem⟩
        have hcard_ins : (E \ insert i₀ B).card = k := by
          rw [show E \ insert i₀ B = (E \ B).erase i₀ by ext a; aesop,
            Finset.card_erase_of_mem hi₀, hcard, Nat.add_sub_cancel]
        obtain ⟨B', hB'sub, hB'E, hB'li, hB'span⟩ :=
          ih (insert i₀ B) (Finset.insert_subset_iff.mpr ⟨hi₀E, hBE⟩) hBi₀_li hcard_ins
        exact ⟨B', Finset.Subset.trans (Finset.subset_insert i₀ B) hB'sub, hB'E, hB'li, hB'span⟩
  exact hind (E \ L).card L hLE hL rfl

/-- Row-basis characterization in `activeRowCone`: for `v ∈ span {rowVec A i : i ∈ E}`,
`v ∈ activeRowCone A E` iff there exists a row basis `B ⊆ E` with `(A_B A_Bᵀ)⁻¹ A_B v ≥ 0`. -/
theorem mem_activeRowCone_iff_exists_basis {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Submodule.span ℝ ((fun i ↦ rowVec A i) '' (E : Set (Fin m)))) :
    v ∈ activeRowCone A E ↔
      ∃ B : Finset (Fin m), B ⊆ E ∧ HasLinearIndependentRows A B ∧
        Submodule.span ℝ ((fun i ↦ rowVec A i) '' (B : Set (Fin m))) =
          Submodule.span ℝ ((fun i ↦ rowVec A i) '' (E : Set (Fin m))) ∧
        ∀ j : B, 0 ≤
          (((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ v.ofLp) j := by
  classical
  refine ⟨fun hcone ↦ ?_, fun ⟨B, hBE, hB_li, hB_span, hnonneg⟩ ↦ ?_⟩
  · obtain ⟨μ, hμ0, _, hv_sum⟩ := hcone
    let μE : Fin m → ℝ := fun i ↦ if i ∈ E then μ i else 0
    have hμE0 : ∀ i, 0 ≤ μE i := fun i ↦ by dsimp [μE]; split_ifs <;> [exact hμ0 i; exact le_rfl]
    have hv_univ : v = ∑ i : Fin m, μE i • rowVec A i := by
      rw [hv_sum, ← Finset.sum_subset (Finset.subset_univ E) fun i _ hi ↦ by simp [μE, hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [μE, hi]
    obtain ⟨L₀, ν, hL₀_li, hν0, hνsupp, hμE_zero, hν_sum⟩ :=
      TauCeti.exists_linearIndependent_nonneg_sum_eq (a := rowVec A) hμE0 hv_univ
    let L := L₀ ∩ E
    have hLE : L ⊆ E := Finset.inter_subset_right
    have hL_li : HasLinearIndependentRows A L :=
      hasLinearIndependentRows_mono Finset.inter_subset_left hL₀_li
    have hν_outside : ∀ i ∉ L, ν i = 0 := fun i hi ↦ by
      rw [Finset.mem_inter, not_and] at hi
      by_cases hiL₀ : i ∈ L₀
      · exact hμE_zero i (by simp [μE, hi hiL₀])
      · exact hνsupp i hiL₀
    obtain ⟨B, hLB, hBE, hB_li, hB_span⟩ := exists_row_basis_extension A hLE hL_li
    let wB : B → ℝ := fun j ↦ ν j.1
    have hv_B : v = (submatrixRows A B)ᵀ.toEuclideanLin (WithLp.toLp 2 wB) := by
      rw [transpose_submatrixRows_toEuclideanLin, hν_sum]
      have h1 : ∑ j ∈ L₀, ν j • rowVec A j = ∑ i : Fin m, ν i • rowVec A i :=
        Finset.sum_subset (Finset.subset_univ L₀) fun i _ hi ↦ by simp [hνsupp i hi]
      have h2 : ∑ i : Fin m, ν i • rowVec A i = ∑ i ∈ L, ν i • rowVec A i :=
        (Finset.sum_subset (Finset.subset_univ L) fun i _ hi ↦ by simp [hν_outside i hi]).symm
      have h3 : ∑ i ∈ L, ν i • rowVec A i = ∑ i ∈ B, ν i • rowVec A i :=
        Finset.sum_subset hLB fun i _ hi ↦ by simp [hν_outside i hi]
      have hB_coe : ∑ j : B, wB j • rowVec A j.1 = ∑ i ∈ B, ν i • rowVec A i :=
        Finset.sum_coe_sort B (fun i ↦ ν i • rowVec A i)
      rw [h1, h2, h3, hB_coe]
    have hgram_eq :
        ((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ v.ofLp = wB := by
      have hv_coord : v.ofLp = (submatrixRows A B)ᵀ *ᵥ wB := by
        simpa [ofLp_toEuclideanLin] using congrArg WithLp.ofLp hv_B
      have hdet : IsUnit (submatrixRows A B * (submatrixRows A B)ᵀ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram_of_hasLinearIndependentRows hB_li)
      rw [hv_coord, Matrix.mulVec_mulVec, Matrix.mul_assoc _ (submatrixRows A B),
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    refine ⟨B, hBE, hB_li, hB_span, fun j ↦ ?_⟩
    rw [congrFun hgram_eq j]; exact hν0 j.1
  · have hv_B : v ∈ Submodule.span ℝ ((fun i ↦ rowVec A i) '' (B : Set (Fin m))) :=
      hB_span ▸ hv
    rw [Submodule.mem_span_image_iff_exists_fun] at hv_B
    obtain ⟨t, htB, c', hc'⟩ := hv_B
    let w : B → ℝ := fun j ↦ if hj : j.1 ∈ t then c' ⟨j.1, hj⟩ else 0
    have hv_mul : v = (submatrixRows A B)ᵀ.toEuclideanLin (WithLp.toLp 2 w) := by
      rw [transpose_submatrixRows_toEuclideanLin, ← hc']
      let f : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
        if hi : i ∈ t then c' ⟨i, hi⟩ • rowVec A i else 0
      have hL : ∑ i : t, c' i • rowVec A i.1 = ∑ i ∈ t, f i := by
        rw [← Finset.sum_coe_sort t f]; exact Finset.sum_congr rfl fun i _ ↦ by simp [f]
      have hR : ∑ j : B, w j • rowVec A j.1 = ∑ i ∈ B, f i := by
        rw [← Finset.sum_coe_sort B f]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w, f]; split_ifs <;> simp
      have hsub : t ⊆ B := fun i hi ↦ htB hi
      rw [hL, hR]
      refine Finset.sum_subset hsub fun i _ hi ↦ by simp [f, hi]
    have hw_eq :
        w = ((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ v.ofLp := by
      have hv_coord : v.ofLp = (submatrixRows A B)ᵀ *ᵥ w := by
        simpa [ofLp_toEuclideanLin] using congrArg WithLp.ofLp hv_mul
      have hdet : IsUnit (submatrixRows A B * (submatrixRows A B)ᵀ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram_of_hasLinearIndependentRows hB_li)
      rw [hv_coord, Matrix.mulVec_mulVec, Matrix.mul_assoc _ (submatrixRows A B),
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    let μ : Fin m → ℝ := fun i ↦ if hi : i ∈ B then w ⟨i, hi⟩ else 0
    refine ⟨μ, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · dsimp [μ]; split_ifs with hi
      · rw [hw_eq]; exact hnonneg ⟨i, hi⟩
      · exact le_rfl
    · dsimp [μ]; split_ifs with hiB
      · exact absurd (hBE hiB) hi
      · rfl
    · rw [hv_mul, transpose_submatrixRows_toEuclideanLin]
      have hB_sum : ∑ j : B, w j • rowVec A j.1 = ∑ i ∈ B, μ i • rowVec A i := by
        rw [← Finset.sum_coe_sort B (fun i ↦ μ i • rowVec A i)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [μ]
      rw [hB_sum]
      exact Finset.sum_subset hBE fun i _ hi ↦ by simp [μ, hi]

/-- Nested-cone Pythagorean bound: for nested closed convex cones `K₂ ⊆ K₁` containing `0`,
`‖proj_{K₁}(z) - proj_{K₂}(z)‖² ≤ ‖proj_{K₁}(z)‖² - ‖proj_{K₂}(z)‖²`. -/
theorem norm_sub_proj_sq_le_of_subset_cone {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hK₁_ne : K₁.Nonempty) (hK₁_cl : IsClosed K₁) (hK₁_cv : Convex ℝ K₁)
    (hK₁_cone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K₁, c • u ∈ K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂_cl : IsClosed K₂) (hK₂_cv : Convex ℝ K₂)
    (hK₂_cone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K₂, c • u ∈ K₂)
    (hsub : K₂ ⊆ K₁) (z : EuclideanSpace ℝ (Fin n)) :
    ‖Optimization.metricProj K₁ z - Optimization.metricProj K₂ z‖ ^ 2 ≤
      ‖Optimization.metricProj K₁ z‖ ^ 2 - ‖Optimization.metricProj K₂ z‖ ^ 2 := by
  set z₁ := Optimization.metricProj K₁ z
  set z₂ := Optimization.metricProj K₂ z
  have hz₂_mem : z₂ ∈ K₁ := hsub (Optimization.metricProj_mem hK₂_ne hK₂_cl hK₂_cv z)
  have horth₂ : ⟪z - z₂, z₂⟫_ℝ = 0 := by
    have h0 : ⟪z - z₂, (0 : EuclideanSpace ℝ (Fin n)) - z₂⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hK₂_ne hK₂_cl hK₂_cv z
        (by simpa using hK₂_cone 0 le_rfl z₂ (Optimization.metricProj_mem hK₂_ne hK₂_cl hK₂_cv z))
    have h2 : ⟪z - z₂, (2 : ℝ) • z₂ - z₂⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hK₂_ne hK₂_cl hK₂_cv z
        (hK₂_cone 2 (by norm_num) z₂ (Optimization.metricProj_mem hK₂_ne hK₂_cl hK₂_cv z))
    rw [zero_sub, inner_neg_right] at h0
    rw [show (2 : ℝ) • z₂ - z₂ = z₂ by rw [two_smul]; abel] at h2
    linarith
  have hK₁_le : ⟪z - z₁, z₂ - z₁⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hK₁_ne hK₁_cl hK₁_cv z hz₂_mem
  have horth₁ : ⟪z - z₁, z₁⟫_ℝ = 0 := by
    have h0 : ⟪z - z₁, (0 : EuclideanSpace ℝ (Fin n)) - z₁⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hK₁_ne hK₁_cl hK₁_cv z
        (by simpa using hK₁_cone 0 le_rfl z₁ (Optimization.metricProj_mem hK₁_ne hK₁_cl hK₁_cv z))
    have h2 : ⟪z - z₁, (2 : ℝ) • z₁ - z₁⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hK₁_ne hK₁_cl hK₁_cv z
        (hK₁_cone 2 (by norm_num) z₁ (Optimization.metricProj_mem hK₁_ne hK₁_cl hK₁_cv z))
    rw [zero_sub, inner_neg_right] at h0
    rw [show (2 : ℝ) • z₁ - z₁ = z₁ by rw [two_smul]; abel] at h2
    linarith
  have hinner_nonneg : 0 ≤ ⟪z₁ - z₂, z₂⟫_ℝ := by
    have hsum : ⟪z - z₁, z₂ - z₁⟫_ℝ = ⟪z - z₁, z₂⟫_ℝ := by
      rw [inner_sub_right, horth₁, sub_zero]
    rw [hsum] at hK₁_le
    calc 0 ≤ ⟪z₁ - z, z₂⟫_ℝ := by rw [show z₁ - z = -(z - z₁) by abel, inner_neg_left]; linarith
      _ = ⟪z₁ - z, z₂⟫_ℝ + ⟪z - z₂, z₂⟫_ℝ := by rw [horth₂, add_zero]
      _ = ⟪z₁ - z₂, z₂⟫_ℝ := by rw [← inner_add_left, show (z₁ - z) + (z - z₂) = z₁ - z₂ by abel]
  have hsq : ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ := by
    rw [norm_sub_sq_real]
    have h1 : ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ =
        ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * (⟪z₁, z₂⟫_ℝ - ‖z₂‖ ^ 2) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [h1]; ring
  linarith

end SharedConeLemmas

end Papers.arxiv_2610_30300
