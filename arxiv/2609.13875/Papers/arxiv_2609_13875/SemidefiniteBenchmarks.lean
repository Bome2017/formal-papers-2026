module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Generation of
   Custom Solvers in Rust for Convex Optimization", arXiv:2609.13875v1,
   https://arxiv.org/abs/2609.13875v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Papers.arxiv_2609_13875.ParameterizedConvex

/-!
# Semidefinite Programming Benchmarks: Trace-Constrained SDP and Covariance Estimation

This module formalizes the two parameterized semidefinite programming (SDP) benchmark problem
families and their Clarabel `svec` quadratic-cone canonicalizations under standard Lean axioms:

1. **Trace-constrained SDP over the spectraplex**: minimizes $\mathrm{tr}(C^\top X)$ over symmetric
   matrices $X \in \mathbb{S}^n$ (`Matrix.SymmFrobenius (Fin n)`) subject to $X \succeq 0$ and
   $\mathrm{tr}(X) = 1$, parameterized by $C \in \mathbb{S}^n$. We establish the Frobenius
   inner-product representation of the objective, the dimension dichotomy (`n > 0` versus `n = 0`)
   for feasibility, convexity, closedness, Frobenius norm bound $\lVert X \rVert_F \le 1$, and
   compactness of the spectraplex, attainment of global minimizers, the rank-one unit-sphere
   Rayleigh-quotient variational characterization and minimum-eigenvalue attainment, the exact
   Clarabel `svec` affine canonicalizer `Optimization.traceSDPCanonicalizer`, and a concrete
   non-diagonal $2 \times 2$ witness.
2. **Covariance estimation with off-diagonal penalty**: minimizes
   $\lVert X - S \rVert_F^2 + \frac{3}{20} \sum_{i \neq j} (X_{ij} - S_{ij})^2$ over
   $X \in \mathbb{S}^n$ subject to $X \succeq 0$ and $X_{ii} = S_{ii}$ for $i = 1, \ldots, n$,
   parameterized by the noisy observation $S \in \mathbb{S}^n$. We prove the sharp diagonal
   nonnegativity characterization of feasibility, compactness of the feasible set, the exact
   positive-definite diagonal-matrix representation of the objective in Clarabel's $\sqrt{2}$-scaled
   `svec` coordinates (`Optimization.covEstWeightDiag`, entries $2$ on the diagonal and $23/10$ on
   the strict upper triangle), strict convexity and unique attainment of the optimal covariance
   estimate whenever $S_{ii} \ge 0$, the exact residual-split Clarabel affine canonicalizer
   `Optimization.covEstCanonicalizer`, and a concrete $2 \times 2$ indefinite-correlation clipping
   witness.

## Main declarations

- **Trace-constrained SDP**: `Optimization.traceSDPObj`, `Optimization.traceSDPObj_eq_inner`,
  `Optimization.traceSDPFeasibleSet`, `Optimization.traceSDPFeasibleSet_nonempty_iff`,
  `Optimization.traceSDP_norm_le_one`, `Optimization.convex_traceSDPFeasibleSet`,
  `Optimization.isClosed_traceSDPFeasibleSet`, `Optimization.isCompact_traceSDPFeasibleSet`,
  `Optimization.exists_isMinOn_traceSDP`, `Optimization.traceSDPRayleigh`,
  `Optimization.traceSDP_outerSelf_mem_iff`, `Optimization.traceSDPObj_outerSelf`,
  `Optimization.isMinOn_traceSDP_outerSelf_iff`,
  `Optimization.traceSDP_sInf_eq_sphere_rayleigh_sInf`,
  `Optimization.exists_unit_outerSelf_isMinOn_traceSDP`, `Optimization.traceSDPCone`,
  `Optimization.traceSDPConstraintCLM`, `Optimization.traceSDPCanonicalizer`,
  `Optimization.posSemidef_traceSDPCanonicalizer_P`,
  `Optimization.isExactFamily_traceSDPCanonicalizer`, `Optimization.traceSDPOffDiagCost`,
  `Optimization.traceSDPOffDiagUnitVec`, `Optimization.traceSDPOffDiagOpt`,
  `Optimization.isMinOn_traceSDP_offDiagOpt`,
  `Optimization.isOptimal_traceSDPCanonicalizer_offDiagOpt`.
- **Covariance estimation**: `Optimization.covEstObj`, `Optimization.covEstFeasibleSet`,
  `Optimization.covEstDiagWitness`, `Optimization.covEstFeasibleSet_nonempty_iff`,
  `Optimization.covEst_norm_le_trace`, `Optimization.convex_covEstFeasibleSet`,
  `Optimization.isClosed_covEstFeasibleSet`, `Optimization.isCompact_covEstFeasibleSet`,
  `Optimization.covEstWeight`, `Optimization.covEstWeightDiag`,
  `Optimization.covEstWeightDiag_posDef`, `Optimization.covEstObj_eq_svec_quadForm`,
  `Optimization.strictConvexOn_covEstObj`, `Optimization.existsUnique_isMinOn_covEst`,
  `Optimization.covEstSlackSpace`, `Optimization.covEstCone`, `Optimization.covEstFstSymm`,
  `Optimization.covEstSndSymm`, `Optimization.covEstDiagLin`, `Optimization.covEstConstraintCLM`,
  `Optimization.covEstRhsAffineMap`, `Optimization.covEstCanonicalizer`,
  `Optimization.posSemidef_covEstCanonicalizer_P`,
  `Optimization.isExactFamily_covEstCanonicalizer`,
  `Optimization.existsUnique_isOptimal_covEstCanonicalizer`,
  `Optimization.covEstIndefiniteObs`, `Optimization.covEstIndefiniteObs_not_mem_psdCone`,
  `Optimization.covEstClippedOpt`, `Optimization.isMinOn_covEst_clippedOpt`,
  `Optimization.eq_covEstClippedOpt_of_isMinOn`,
  `Optimization.isOptimal_covEstCanonicalizer_clippedOpt`.

## Source correspondence

Formalizes the two semidefinite programming benchmark problem families and their Clarabel conic
canonicalizations from Hao Zhu and Joschka Boedecker, *Generation of Custom Solvers in Rust for
Convex Optimization*, `article.tex` (`arXiv:2609.13875v1`):

- `\label{sec:eg_sdp}`, `\label{sec:bench_prob}`, `\label{prob:cone_qp}` (§5.2, paragraph *Trace
  constrained SDP*): `Optimization.traceSDPObj`, `Optimization.traceSDPObj_eq_inner`,
  `Optimization.traceSDPFeasibleSet`, `Optimization.traceSDPFeasibleSet_nonempty_iff`,
  `Optimization.convex_traceSDPFeasibleSet`, `Optimization.isClosed_traceSDPFeasibleSet`,
  `Optimization.isCompact_traceSDPFeasibleSet`, `Optimization.exists_isMinOn_traceSDP`,
  `Optimization.traceSDPRayleigh`, `Optimization.traceSDP_sInf_eq_sphere_rayleigh_sInf`,
  `Optimization.exists_unit_outerSelf_isMinOn_traceSDP`, `Optimization.traceSDPCanonicalizer`,
  `Optimization.posSemidef_traceSDPCanonicalizer_P`,
  `Optimization.isExactFamily_traceSDPCanonicalizer`, and
  `Optimization.isOptimal_traceSDPCanonicalizer_offDiagOpt`.
- `\label{sec:eg_sdp}`, `\label{sec:bench_prob}`, `\label{prob:cone_qp}` (§5.2, paragraph
  *Covariance estimation*): `Optimization.covEstObj`, `Optimization.covEstFeasibleSet`,
  `Optimization.covEstFeasibleSet_nonempty_iff`, `Optimization.isCompact_covEstFeasibleSet`,
  `Optimization.covEstWeightDiag`, `Optimization.covEstWeightDiag_posDef`,
  `Optimization.covEstObj_eq_svec_quadForm`, `Optimization.existsUnique_isMinOn_covEst`,
  `Optimization.covEstCanonicalizer`, `Optimization.posSemidef_covEstCanonicalizer_P`,
  `Optimization.isExactFamily_covEstCanonicalizer`,
  `Optimization.existsUnique_isOptimal_covEstCanonicalizer`, and
  `Optimization.isOptimal_covEstCanonicalizer_clippedOpt`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_13875

namespace Optimization

/-! ### Spectral norm helper on `ProperCone.psdCone` -/

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma trace_outerSelf_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (Matrix.SymmFrobenius.outerSelf v).toMatrix.trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Real.norm_eq_abs,
    sq_abs, sq]

private lemma symmFrobenius_eq_sum_eigenvalues_outerSelf {n : ℕ}
    (X : Matrix.SymmFrobenius (Fin n)) :
    X = ∑ i : Fin n, X.isHermitian_toMatrix.eigenvalues i •
      Matrix.SymmFrobenius.outerSelf (X.isHermitian_toMatrix.eigenvectorBasis i) := by
  let hH := X.isHermitian_toMatrix; let e := hH.eigenvectorBasis; let ev := hH.eigenvalues
  let R : Matrix.SymmFrobenius (Fin n) := ∑ i : Fin n, ev i • Matrix.SymmFrobenius.outerSelf (e i)
  change X = R
  have hbasis : ∀ k : Fin n, X.toMatrix *ᵥ (e k).ofLp = R.toMatrix *ᵥ (e k).ofLp := fun k ↦ by
    rw [hH.mulVec_eigenvectorBasis k]
    have hR : R.toMatrix = ∑ i : Fin n, ev i • (Matrix.SymmFrobenius.outerSelf (e i)).toMatrix := by
      simp [R, map_sum, map_smul]
    ext p; rw [hR, Matrix.sum_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.smul_mulVec, Matrix.mulVec,
      dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    have hterm : ∀ i : Fin n, ev i * (∑ q : Fin n, (e i).ofLp p * (e i).ofLp q * (e k).ofLp q) =
        if i = k then ev k * (e k).ofLp p else 0 := fun i ↦ by
      have hpull : (∑ q : Fin n, (e i).ofLp p * (e i).ofLp q * (e k).ofLp q) =
          (e i).ofLp p * inner ℝ (e i) (e k) := by
        rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [hpull, orthonormal_iff_ite.mp e.orthonormal i k]
      by_cases hik : i = k <;> simp [hik]
    simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ k]
    simp only [Finset.mem_univ, ↓reduceIte]; rfl
  have hall : ∀ u : EuclideanSpace ℝ (Fin n),
      X.toMatrix *ᵥ u.ofLp = R.toMatrix *ᵥ u.ofLp := fun u ↦ by
    have hrepr : u.ofLp = ∑ k : Fin n, inner ℝ (e k) u • (e k).ofLp := by
      conv_lhs => rw [(e.sum_repr' u).symm]
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hrepr, Matrix.mulVec_sum, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis k]
  ext p q
  have huq := congrFun (hall (WithLp.toLp 2 (Pi.single q 1))) p
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at huq
  exact huq

private lemma norm_le_trace_of_mem_psdCone {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ ProperCone.psdCone (Fin n)) : ‖X‖ ≤ X.toMatrix.trace := by
  let hH := X.isHermitian_toMatrix; let e := hH.eigenvectorBasis; let ev := hH.eigenvalues
  have hev_nn : ∀ i : Fin n, 0 ≤ ev i :=
    fun i ↦ (ProperCone.mem_psdCone_iff.mp hX).eigenvalues_nonneg i
  have hdecomp := symmFrobenius_eq_sum_eigenvalues_outerSelf X
  have htr : X.toMatrix.trace = ∑ i : Fin n, ev i := by
    conv_lhs => rw [hdecomp]
    rw [map_sum, Matrix.trace_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Matrix.trace_smul, trace_outerSelf_eq_norm_sq, e.orthonormal.1 i,
      one_pow, smul_eq_mul, mul_one]
  calc
    ‖X‖ = ‖∑ i : Fin n, ev i • Matrix.SymmFrobenius.outerSelf (e i)‖ := by rw [← hdecomp]
    _ ≤ ∑ i : Fin n, ‖ev i • Matrix.SymmFrobenius.outerSelf (e i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ev i := Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hev_nn i), Matrix.SymmFrobenius.norm_outerSelf,
        e.orthonormal.1 i, one_pow, mul_one]
    _ = X.toMatrix.trace := htr.symm

/-! ### 1. Benchmark 5: Trace-Constrained SDP -/

section TraceConstrainedSDP

/-- Linear objective $\mathrm{tr}(C^\top X)$ of the trace-constrained SDP over
`Matrix.SymmFrobenius (Fin n)`. -/
def traceSDPObj {n : ℕ} (C X : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  (C.toMatrixᵀ * X.toMatrix).trace

/-- Definitional matrix-trace formula for `Optimization.traceSDPObj`. -/
lemma traceSDPObj_def {n : ℕ} (C X : Matrix.SymmFrobenius (Fin n)) :
    traceSDPObj C X = (C.toMatrixᵀ * X.toMatrix).trace := rfl

/-- Because `C` is symmetric, `traceSDPObj C X` equals `(C.toMatrix * X.toMatrix).trace`. -/
theorem traceSDPObj_eq_trace_mul {n : ℕ} (C X : Matrix.SymmFrobenius (Fin n)) :
    traceSDPObj C X = (C.toMatrix * X.toMatrix).trace := by
  rw [traceSDPObj_def, C.transpose_toMatrix]

/-- `Optimization.traceSDPObj C X` coincides with the Frobenius inner product `inner ℝ C X`. -/
theorem traceSDPObj_eq_inner {n : ℕ} (C X : Matrix.SymmFrobenius (Fin n)) :
    traceSDPObj C X = inner ℝ C X := by
  rw [traceSDPObj_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Continuity of `X ↦ traceSDPObj C X` on `Matrix.SymmFrobenius (Fin n)`. -/
theorem continuous_traceSDPObj {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) :
    Continuous (traceSDPObj C) := by
  rw [show traceSDPObj C = fun X ↦ inner ℝ C X from funext (traceSDPObj_eq_inner C)]
  exact continuous_const.inner continuous_id

/-- Convexity of the linear objective `X ↦ traceSDPObj C X` on `Matrix.SymmFrobenius (Fin n)`. -/
theorem convexOn_traceSDPObj {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) :
    ConvexOn ℝ Set.univ (traceSDPObj C) := by
  refine ⟨convex_univ, fun X _ Y _ a b _ _ _ ↦ ?_⟩
  simp only [traceSDPObj_eq_inner, inner_add_right, real_inner_smul_right, smul_eq_mul]
  exact le_rfl

/-- Spectraplex feasible set $\{X \in \mathbb{S}^n : X \succeq 0 \text{ and } \mathrm{tr}(X) = 1\}$
of the trace-constrained SDP. -/
def traceSDPFeasibleSet (n : ℕ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | X ∈ ProperCone.psdCone (Fin n) ∧ X.toMatrix.trace = 1}

/-- Definitional set equality for `Optimization.traceSDPFeasibleSet`. -/
lemma traceSDPFeasibleSet_def (n : ℕ) :
    traceSDPFeasibleSet n = {X | X ∈ ProperCone.psdCone (Fin n) ∧ X.toMatrix.trace = 1} := rfl

@[simp, grind =] lemma mem_traceSDPFeasibleSet_iff {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ traceSDPFeasibleSet n ↔ X ∈ ProperCone.psdCone (Fin n) ∧ X.toMatrix.trace = 1 := .rfl

/-- Every diagonal symmetric matrix unit `symmSingle i i` (`i : Fin n`) belongs to the spectraplex
`traceSDPFeasibleSet n`. -/
theorem traceSDP_symmSingle_self_mem {n : ℕ} (i : Fin n) :
    Matrix.SymmFrobenius.symmSingle i i ∈ traceSDPFeasibleSet n := by
  refine ⟨ProperCone.symmSingle_self_mem_psdCone i, ?_⟩
  rw [Matrix.SymmFrobenius.toMatrix_symmSingle_self]; simp [Matrix.trace]

/-- When `n = 0`, the spectraplex `traceSDPFeasibleSet 0` is empty. -/
@[simp] theorem traceSDPFeasibleSet_zero : traceSDPFeasibleSet 0 = ∅ := by
  ext X; simp [Matrix.trace]

/-- The spectraplex `traceSDPFeasibleSet n` is nonempty if and only if `0 < n`. -/
theorem traceSDPFeasibleSet_nonempty_iff {n : ℕ} :
    (traceSDPFeasibleSet n).Nonempty ↔ 0 < n := by
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun hn ↦ ⟨Matrix.SymmFrobenius.symmSingle ⟨0, hn⟩ ⟨0, hn⟩,
    traceSDP_symmSingle_self_mem ⟨0, hn⟩⟩⟩
  by_contra h0; obtain rfl := Nat.eq_zero_of_not_pos h0; simp at hX

/-- Every feasible matrix `X ∈ traceSDPFeasibleSet n` has Frobenius norm bounded by `1`. -/
theorem traceSDP_norm_le_one {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ traceSDPFeasibleSet n) : ‖X‖ ≤ 1 :=
  (norm_le_trace_of_mem_psdCone hX.1).trans_eq hX.2

/-- The spectraplex `traceSDPFeasibleSet n` is convex. -/
theorem convex_traceSDPFeasibleSet (n : ℕ) : Convex ℝ (traceSDPFeasibleSet n) := by
  rintro X ⟨hX_psd, hX_tr⟩ Y ⟨hY_psd, hY_tr⟩ a b ha hb hab
  refine ⟨(ProperCone.psdCone (Fin n)).convex hX_psd hY_psd ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    hX_tr, hY_tr, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

/-- The spectraplex `traceSDPFeasibleSet n` is closed in `Matrix.SymmFrobenius (Fin n)`. -/
theorem isClosed_traceSDPFeasibleSet (n : ℕ) : IsClosed (traceSDPFeasibleSet n) := by
  have htr_cont : Continuous fun X : Matrix.SymmFrobenius (Fin n) ↦ X.toMatrix.trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finset_sum_real _ fun i _ ↦ Matrix.SymmFrobenius.continuous_toMatrix_apply i i
  exact (ProperCone.psdCone (Fin n)).isClosed.inter (isClosed_eq htr_cont continuous_const)

/-- The spectraplex `traceSDPFeasibleSet n` is bounded in `Matrix.SymmFrobenius (Fin n)`. -/
theorem isBounded_traceSDPFeasibleSet (n : ℕ) : Bornology.IsBounded (traceSDPFeasibleSet n) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun X hX ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; exact traceSDP_norm_le_one hX

/-- The spectraplex `traceSDPFeasibleSet n` is compact in `Matrix.SymmFrobenius (Fin n)`. -/
theorem isCompact_traceSDPFeasibleSet (n : ℕ) : IsCompact (traceSDPFeasibleSet n) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_traceSDPFeasibleSet n) (isBounded_traceSDPFeasibleSet n)

/-- Whenever `0 < n`, the trace-constrained SDP attains a global minimizer over the spectraplex
`traceSDPFeasibleSet n` for every cost matrix `C`. -/
theorem exists_isMinOn_traceSDP {n : ℕ} (hn : 0 < n) (C : Matrix.SymmFrobenius (Fin n)) :
    ∃ X ∈ traceSDPFeasibleSet n, IsMinOn (traceSDPObj C) (traceSDPFeasibleSet n) X :=
  (isCompact_traceSDPFeasibleSet n).exists_isMinOn
    (traceSDPFeasibleSet_nonempty_iff.mpr hn) (continuous_traceSDPObj C).continuousOn

/-! #### Rank-one outer-product and Rayleigh-quotient variational characterization -/

/-- Rayleigh quadratic form $v^\top C v = \langle v, C v \rangle$ associated with the cost matrix
`C : Matrix.SymmFrobenius (Fin n)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def traceSDPRayleigh {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ v (WithLp.toLp 2 (C.toMatrix *ᵥ v.ofLp))

/-- Definitional formula for `Optimization.traceSDPRayleigh`. -/
lemma traceSDPRayleigh_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    traceSDPRayleigh C v = inner ℝ v (WithLp.toLp 2 (C.toMatrix *ᵥ v.ofLp)) := rfl

/-- A rank-one symmetric outer product `outerSelf v` belongs to `traceSDPFeasibleSet n` if and only
if `‖v‖ = 1`. -/
theorem traceSDP_outerSelf_mem_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    Matrix.SymmFrobenius.outerSelf v ∈ traceSDPFeasibleSet n ↔ ‖v‖ = 1 := by
  rw [mem_traceSDPFeasibleSet_iff, trace_outerSelf_eq_norm_sq]
  exact ⟨fun ⟨_, hsq⟩ ↦ by nlinarith [norm_nonneg v],
    fun hv ↦ ⟨ProperCone.outerSelf_mem_psdCone v, by rw [hv, one_pow]⟩⟩

/-- For every unit vector `v : EuclideanSpace ℝ (Fin n)` (`‖v‖ = 1`), `outerSelf v` belongs to
`traceSDPFeasibleSet n`. -/
theorem traceSDP_outerSelf_mem_of_norm_eq_one {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) : Matrix.SymmFrobenius.outerSelf v ∈ traceSDPFeasibleSet n :=
  traceSDP_outerSelf_mem_iff.mpr hv

/-- Evaluating `traceSDPObj C` on any rank-one outer product `outerSelf v` yields the quadratic
form `traceSDPRayleigh C v = inner ℝ v (WithLp.toLp 2 (C.toMatrix *ᵥ v.ofLp))`. -/
theorem traceSDPObj_outerSelf {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    traceSDPObj C (Matrix.SymmFrobenius.outerSelf v) = traceSDPRayleigh C v := by
  rw [traceSDPObj_eq_inner, real_inner_comm, Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp,
    traceSDPRayleigh_def]

/-- Any uniform lower bound `μ` on `traceSDPRayleigh C` over the unit sphere `Metric.sphere 0 1`
extends by spectral convex decomposition to all `X ∈ traceSDPFeasibleSet n`. -/
theorem traceSDP_le_traceSDPObj_of_forall_sphere {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {μ : ℝ} (hμ : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, μ ≤ traceSDPRayleigh C u)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ traceSDPFeasibleSet n) :
    μ ≤ traceSDPObj C X := by
  let hH := X.isHermitian_toMatrix; let e := hH.eigenvectorBasis; let ev := hH.eigenvalues
  have hev_nn : ∀ i : Fin n, 0 ≤ ev i :=
    fun i ↦ (ProperCone.mem_psdCone_iff.mp hX.1).eigenvalues_nonneg i
  have hdecomp := symmFrobenius_eq_sum_eigenvalues_outerSelf X
  have hsum_ev : ∑ i : Fin n, ev i = 1 := by
    rw [← hX.2]; conv_rhs => rw [hdecomp]
    rw [map_sum, Matrix.trace_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Matrix.trace_smul, trace_outerSelf_eq_norm_sq, e.orthonormal.1 i,
      one_pow, smul_eq_mul, mul_one]
  calc
    μ = (∑ i : Fin n, ev i) * μ := by rw [hsum_ev, one_mul]
    _ = ∑ i : Fin n, ev i * μ := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin n, ev i * traceSDPRayleigh C (e i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (hμ (e i) (by simp [e.orthonormal.1 i])) (hev_nn i)
    _ = traceSDPObj C X := by
      conv_rhs => rw [hdecomp]
      rw [traceSDPObj_eq_inner, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, ← traceSDPObj_eq_inner, traceSDPObj_outerSelf]

/-- For any vector `v : EuclideanSpace ℝ (Fin n)`, `outerSelf v` minimizes `traceSDPObj C` over
`traceSDPFeasibleSet n` if and only if `v` minimizes `traceSDPRayleigh C` over the unit sphere. -/
theorem isMinOn_traceSDP_outerSelf_iff {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} :
    IsMinOn (traceSDPObj C) (traceSDPFeasibleSet n) (Matrix.SymmFrobenius.outerSelf v) ↔
      IsMinOn (traceSDPRayleigh C) (Metric.sphere 0 1) v := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun h u hu ↦ ?_, fun h X hX ↦ ?_⟩
  · have hle := h (Matrix.SymmFrobenius.outerSelf u)
      (traceSDP_outerSelf_mem_of_norm_eq_one (by simpa using hu))
    rwa [traceSDPObj_outerSelf, traceSDPObj_outerSelf] at hle
  · rw [traceSDPObj_outerSelf]; exact traceSDP_le_traceSDPObj_of_forall_sphere h hX

/-- Whenever `0 < n`, `traceSDPObj C` attains its minimum over `traceSDPFeasibleSet n` at a
rank-one unit outer product `outerSelf v` whose objective value equals the minimum eigenvalue of
`C.toMatrix`. -/
theorem exists_unit_outerSelf_isMinOn_traceSDP {n : ℕ} (hn : 0 < n)
    (C : Matrix.SymmFrobenius (Fin n)) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      Matrix.SymmFrobenius.outerSelf v ∈ traceSDPFeasibleSet n ∧
      IsMinOn (traceSDPObj C) (traceSDPFeasibleSet n) (Matrix.SymmFrobenius.outerSelf v) ∧
      traceSDPObj C (Matrix.SymmFrobenius.outerSelf v) =
        Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ C.isHermitian_toMatrix.eigenvalues := by
  let hC := C.isHermitian_toMatrix; let e := hC.eigenvectorBasis
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let lmin : ℝ := Finset.univ.inf' hne hC.eigenvalues
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne hC.eigenvalues
  let v := e i₀
  have hv_norm : ‖v‖ = 1 := e.orthonormal.1 i₀
  have hv_ray : traceSDPRayleigh C v = lmin := by
    rw [traceSDPRayleigh_def]
    have hmv : WithLp.toLp 2 (C.toMatrix *ᵥ v.ofLp) = hC.eigenvalues i₀ • v := by
      ext j; simpa [v, Pi.smul_apply] using congrFun (hC.mulVec_eigenvectorBasis i₀) j
    rw [hmv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    exact hi₀.symm
  have hsphere : IsMinOn (traceSDPRayleigh C) (Metric.sphere 0 1) v := by
    rw [isMinOn_iff]; intro u hu
    have hu_norm : ‖u‖ = 1 := by simpa using hu
    rw [hv_ray, traceSDPRayleigh_def]
    have hCu : WithLp.toLp 2 (C.toMatrix *ᵥ u.ofLp) =
        ∑ i : Fin n, (inner ℝ (e i) u * hC.eigenvalues i) • e i := by
      conv_lhs => rw [(e.sum_repr' u).symm]
      have hlin : ∀ w : EuclideanSpace ℝ (Fin n),
          WithLp.toLp 2 (C.toMatrix *ᵥ w.ofLp) = C.toMatrix.toEuclideanLin w := fun _ ↦ rfl
      rw [hlin, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← hlin]
      have hmv : WithLp.toLp 2 (C.toMatrix *ᵥ (e i).ofLp) = hC.eigenvalues i • e i := by
        ext j; simpa [e, Pi.smul_apply] using congrFun (hC.mulVec_eigenvectorBasis i) j
      rw [hmv, smul_smul]
    have hparseval : ∑ i : Fin n, inner ℝ (e i) u ^ 2 = 1 := by
      have hp := e.sum_sq_norm_inner_right u
      simp only [Real.norm_eq_abs, sq_abs] at hp; rw [hp, hu_norm, one_pow]
    rw [hCu, inner_sum]
    calc
      lmin = ∑ i : Fin n, lmin * inner ℝ (e i) u ^ 2 := by rw [← Finset.mul_sum, hparseval, mul_one]
      _ ≤ ∑ i : Fin n, hC.eigenvalues i * inner ℝ (e i) u ^ 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
      _ = ∑ i : Fin n, inner ℝ u ((inner ℝ (e i) u * hC.eigenvalues i) • e i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, real_inner_comm u (e i)]; ring
  refine ⟨v, hv_norm, traceSDP_outerSelf_mem_of_norm_eq_one hv_norm,
    (isMinOn_traceSDP_outerSelf_iff C).mpr hsphere, ?_⟩
  rw [traceSDPObj_outerSelf, hv_ray]

/-- Extended-real variational identity: for every dimension `n : ℕ` (including `n = 0`, where both
sides equal `⊤`), the optimal value of the trace-constrained SDP equals the infimum of the Rayleigh
quotient over the Euclidean unit sphere. -/
theorem traceSDP_sInf_eq_sphere_rayleigh_sInf {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) :
    sInf ((fun X ↦ (traceSDPObj C X : EReal)) '' traceSDPFeasibleSet n) =
      sInf ((fun v ↦ (traceSDPRayleigh C v : EReal)) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsph : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
      ext v; simp [Subsingleton.elim v 0]
    rw [traceSDPFeasibleSet_zero, hsph]; simp
  · obtain ⟨v₀, hv₀_norm, _, hv₀_min, _⟩ := exists_unit_outerSelf_isMinOn_traceSDP hn C
    have hv₀_sph : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [hv₀_norm]
    apply le_antisymm
    · rw [le_sInf_iff, Set.forall_mem_image]; intro u hu
      rw [← traceSDPObj_outerSelf]
      exact sInf_le ⟨Matrix.SymmFrobenius.outerSelf u,
        traceSDP_outerSelf_mem_of_norm_eq_one (by simpa using hu), rfl⟩
    · rw [le_sInf_iff, Set.forall_mem_image]; intro X hX
      refine (sInf_le (Set.mem_image_of_mem _ hv₀_sph)).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [← traceSDPObj_outerSelf]; exact hv₀_min hX

/-! #### Clarabel `svec` affine canonicalizer and `Fin 2` witness -/

/-- Product cone $\{0\}^1 \times \mathbb{S}_+^n$ inside
`WithLp 2 (EuclideanSpace ℝ (Fin 1) × Matrix.SymmFrobenius (Fin n))` for the trace equality
$\mathrm{tr}(X) = 1$ and positive semidefinite constraint $X \succeq 0$. -/
noncomputable def traceSDPCone (n : ℕ) :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Matrix.SymmFrobenius (Fin n))) :=
  (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))).prodLp (ProperCone.psdCone (Fin n))

/-- Continuous linear constraint operator `xt ↦ (tr(svec⁻¹(xt)), -svec⁻¹(xt))` of the canonicalized
trace-constrained SDP. -/
noncomputable def traceSDPConstraintCLM (n : ℕ) :
    EuclideanSpace ℝ (Matrix.UpperTriIdx n) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × Matrix.SymmFrobenius (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xt ↦
        let X := (Matrix.SymmFrobenius.svecLinearIsometryEquiv n).symm xt
        WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ X.toMatrix.trace), -X)
      map_add' := fun u v ↦ by
        apply (WithLp.equiv 2 _).injective; ext i
        · simp [map_add, Matrix.trace_add]
        · simp [map_add, add_comm]
      map_smul' := fun r u ↦ by
        apply (WithLp.equiv 2 _).injective; ext i
        · simp [map_smul, Matrix.trace_smul]
        · simp [map_smul] }

/-- Exact Clarabel `AffineCanonicalizer` for the `n × n` trace-constrained SDP over
`Matrix.UpperTriIdx n` using `Matrix.SymmFrobenius.svecLinearIsometryEquiv`: `P = 0`,
`q(C) = svec(C)`, `A` is parameter-constant (`traceSDPConstraintCLM n`), and `b = (1, 0)`. -/
noncomputable def traceSDPCanonicalizer (n : ℕ) :
    AffineCanonicalizer (Matrix.SymmFrobenius (Fin n)) (Matrix.SymmFrobenius (Fin n))
      (Matrix.UpperTriIdx n)
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Matrix.SymmFrobenius (Fin n))) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _ 0)
    (Matrix.SymmFrobenius.svecLinearIsometryEquiv n).toLinearEquiv.toLinearMap.toAffineMap
    (AffineMap.const ℝ _ (traceSDPConstraintCLM n))
    (AffineMap.const ℝ _
      (WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), (0 : Matrix.SymmFrobenius (Fin n)))))
  extract :=
    (Matrix.SymmFrobenius.svecLinearIsometryEquiv n).symm.toLinearEquiv.toLinearMap.toAffineMap
  lift _ X := Matrix.SymmFrobenius.svecLinearIsometryEquiv n X

/-- Positive semidefiniteness of the canonical quadratic matrix `P = 0` produced by
`Optimization.traceSDPCanonicalizer n` at every cost matrix `C`. -/
theorem posSemidef_traceSDPCanonicalizer_P {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) :
    ((traceSDPCanonicalizer n).paramMap C).P.PosSemidef := by
  change (QuadraticConeProgram.mkAffineMap _ _ _ _ C).P.PosSemidef
  rw [QuadraticConeProgram.mkAffineMap_P]; exact Matrix.PosSemidef.zero

private lemma traceSDPCanonicalizer_evalObj {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (xt : EuclideanSpace ℝ (Matrix.UpperTriIdx n)) :
    ((traceSDPCanonicalizer n).paramMap C).evalObj xt =
      traceSDPObj C ((Matrix.SymmFrobenius.svecLinearIsometryEquiv n).symm xt) := by
  let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n
  rw [QuadraticConeProgram.evalObj_def]
  have hP : ((traceSDPCanonicalizer n).paramMap C).P = 0 := rfl
  have hq : ((traceSDPCanonicalizer n).paramMap C).q = e C := rfl
  have h0 : (WithLp.toLp 2 (0 : Matrix.UpperTriIdx n → ℝ) :
      EuclideanSpace ℝ (Matrix.UpperTriIdx n)) = 0 := rfl
  rw [hP, hq, Matrix.zero_mulVec, h0, inner_zero_right, mul_zero, zero_add]
  conv_lhs => rw [← e.apply_symm_apply xt]
  rw [e.inner_map_map, traceSDPObj_eq_inner]

/-- `Optimization.traceSDPCanonicalizer n` is an exact affine canonicalizer across all parameter
matrices `C : Matrix.SymmFrobenius (Fin n)` for `(traceSDPFeasibleSet n, traceSDPObj)`. -/
theorem isExactFamily_traceSDPCanonicalizer (n : ℕ) :
    (traceSDPCanonicalizer n).IsExactFamily (traceSDPCone n)
      (fun _ ↦ traceSDPFeasibleSet n) traceSDPObj := by
  let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n
  intro C; rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ?_, fun X ⟨hX_psd, hX_tr⟩ ↦ ⟨?_, e.symm_apply_apply X, ?_⟩⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      traceSDPCone, ProperCone.mem_prodLp_iff] at hxt
    obtain ⟨heq_zero, hpsd⟩ := hxt
    have htr_sub : (((traceSDPCanonicalizer n).paramMap C).b -
        ((traceSDPCanonicalizer n).paramMap C).A xt).fst.ofLp 0 = 0 := by
      rw [show (_ : EuclideanSpace ℝ (Fin 1)) = 0 from heq_zero]; rfl
    change (1 : ℝ) - (e.symm xt).toMatrix.trace = 0 at htr_sub
    have hpsd' : e.symm xt ∈ ProperCone.psdCone (Fin n) := by
      simpa [traceSDPCanonicalizer, traceSDPConstraintCLM, e] using hpsd
    have hex : ((traceSDPCanonicalizer n).toReduction C).extract xt = e.symm xt := rfl
    rw [hex]; refine ⟨⟨hpsd', by linarith⟩, ?_⟩
    rw [AffineCanonicalizer.toReduction_program, traceSDPCanonicalizer_evalObj]
  · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
      QuadraticConeProgram.mem_feasibleSet_iff, traceSDPCone, ProperCone.mem_prodLp_iff]
    refine ⟨?_, by simpa [traceSDPCanonicalizer, traceSDPConstraintCLM, e] using hX_psd⟩
    ext i; fin_cases i
    change (1 : ℝ) - (e.symm (e X)).toMatrix.trace = 0
    rw [e.symm_apply_apply, hX_tr, sub_self]
  · have hlift : ((traceSDPCanonicalizer n).toReduction C).lift X = e X := rfl
    rw [AffineCanonicalizer.toReduction_program, hlift, traceSDPCanonicalizer_evalObj,
      e.symm_apply_apply]

/-- Concrete off-diagonal `2 × 2` cost matrix $C = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ in
`Matrix.SymmFrobenius (Fin 2)`. -/
noncomputable def traceSDPOffDiagCost : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.symmSingle 0 1

/-- Unit eigenvector $v^\star = (1/\sqrt{2}, -1/\sqrt{2})^\top \in \mathbb{R}^2$ corresponding to
the minimum eigenvalue $-1$ of `traceSDPOffDiagCost`. -/
noncomputable def traceSDPOffDiagUnitVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / √2 : ℝ), -(1 / √2 : ℝ)]

/-- Concrete non-diagonal `2 × 2` rank-one optimal solution
$X^\star = \frac{1}{2} \begin{bmatrix} 1 & -1 \\ -1 & 1 \end{bmatrix}$ for `traceSDPOffDiagCost`. -/
noncomputable def traceSDPOffDiagOpt : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.outerSelf traceSDPOffDiagUnitVec

/-- `Optimization.traceSDPOffDiagOpt` belongs to `traceSDPFeasibleSet 2` and achieves global minimum
value `-1` for `traceSDPObj traceSDPOffDiagCost` over `traceSDPFeasibleSet 2`. -/
theorem isMinOn_traceSDP_offDiagOpt :
    traceSDPOffDiagOpt ∈ traceSDPFeasibleSet 2 ∧
      IsMinOn (traceSDPObj traceSDPOffDiagCost) (traceSDPFeasibleSet 2) traceSDPOffDiagOpt ∧
      traceSDPObj traceSDPOffDiagCost traceSDPOffDiagOpt = -1 := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hv_norm : ‖traceSDPOffDiagUnitVec‖ = 1 := by
    have hsq : ‖traceSDPOffDiagUnitVec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [traceSDPOffDiagUnitVec, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [div_pow, neg_sq, div_pow, hsq2]; norm_num
    nlinarith [norm_nonneg traceSDPOffDiagUnitVec]
  have hval : traceSDPObj traceSDPOffDiagCost traceSDPOffDiagOpt = -1 := by
    rw [traceSDPObj_eq_inner, traceSDPOffDiagCost,
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide)]
    simp only [traceSDPOffDiagOpt, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      traceSDPOffDiagUnitVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (1 / √2 : ℝ) * -(1 / √2) = -(1 / (√2 ^ 2)) by ring, hsq2]; norm_num
  refine ⟨traceSDP_outerSelf_mem_of_norm_eq_one hv_norm, fun X hX ↦ ?_, hval⟩
  change traceSDPObj traceSDPOffDiagCost traceSDPOffDiagOpt ≤ traceSDPObj traceSDPOffDiagCost X
  rw [hval, traceSDPObj_eq_inner, traceSDPOffDiagCost,
    Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide)]
  have hquad : 0 ≤ (![(1 : ℝ), 1] : Fin 2 → ℝ) ⬝ᵥ (X.toMatrix *ᵥ ![(1 : ℝ), 1]) := by
    simpa only [star_trivial] using
      (ProperCone.mem_psdCone_iff.mp hX.1).dotProduct_mulVec_nonneg ![(1 : ℝ), 1]
  have htr : X.toMatrix 0 0 + X.toMatrix 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hX.2
  have hsymm : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hquad
  linarith

/-- Lifted canonical optimality of `traceSDPOffDiagOpt` in `traceSDPCanonicalizer 2` at cost matrix
`traceSDPOffDiagCost`. -/
theorem isOptimal_traceSDPCanonicalizer_offDiagOpt :
    ((traceSDPCanonicalizer 2).paramMap traceSDPOffDiagCost).IsOptimal (traceSDPCone 2)
      ((traceSDPCanonicalizer 2).lift traceSDPOffDiagCost traceSDPOffDiagOpt) :=
  (isExactFamily_traceSDPCanonicalizer 2).isOptimal_lift_of_isMinOn
    isMinOn_traceSDP_offDiagOpt.1 isMinOn_traceSDP_offDiagOpt.2.1

end TraceConstrainedSDP

/-! ### 2. Benchmark 6: Covariance Estimation -/

section CovarianceEstimation

/-- Penalized Frobenius objective
$\lVert X - S \rVert_F^2 + \frac{3}{20} \sum_{i \neq j} (X_{ij} - S_{ij})^2$ of the covariance
estimation benchmark over `Matrix.SymmFrobenius (Fin n)`. -/
noncomputable def covEstObj {n : ℕ} (S X : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  ‖X - S‖ ^ 2 + (3 / 20 : ℝ) *
    ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, (X.toMatrix p.1.1 p.1.2 - S.toMatrix p.1.1 p.1.2) ^ 2

/-- Definitional formula for `Optimization.covEstObj`. -/
lemma covEstObj_def {n : ℕ} (S X : Matrix.SymmFrobenius (Fin n)) :
    covEstObj S X = ‖X - S‖ ^ 2 + (3 / 20 : ℝ) *
      ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        (X.toMatrix p.1.1 p.1.2 - S.toMatrix p.1.1 p.1.2) ^ 2 := rfl

@[simp] lemma covEstObj_self {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) : covEstObj S S = 0 := by
  simp [covEstObj_def]

/-- Squared Frobenius residual bound `‖X - S‖ ^ 2 ≤ covEstObj S X`. -/
theorem norm_sub_sq_le_covEstObj {n : ℕ} (S X : Matrix.SymmFrobenius (Fin n)) :
    ‖X - S‖ ^ 2 ≤ covEstObj S X := by
  rw [covEstObj_def]
  have hnn : 0 ≤ (3 / 20 : ℝ) * ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2},
      (X.toMatrix p.1.1 p.1.2 - S.toMatrix p.1.1 p.1.2) ^ 2 := by positivity
  linarith

/-- Continuity of `X ↦ covEstObj S X` on `Matrix.SymmFrobenius (Fin n)`. -/
theorem continuous_covEstObj {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    Continuous (covEstObj S) := by
  unfold covEstObj
  refine ((continuous_id.sub continuous_const).norm.pow 2).add (continuous_const.mul ?_)
  exact continuous_finset_sum_real _ fun p _ ↦
    ((Matrix.SymmFrobenius.continuous_toMatrix_apply p.1.1 p.1.2).sub continuous_const).pow 2

/-- Feasible set $\{X \in \mathbb{S}^n : X \succeq 0 \text{ and } \forall i,\, X_{ii} = S_{ii}\}$
of the covariance estimation benchmark at noisy observation `S`. -/
def covEstFeasibleSet {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | X ∈ ProperCone.psdCone (Fin n) ∧ ∀ i : Fin n, X.toMatrix i i = S.toMatrix i i}

/-- Definitional set equality for `Optimization.covEstFeasibleSet`. -/
lemma covEstFeasibleSet_def {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    covEstFeasibleSet S =
      {X | X ∈ ProperCone.psdCone (Fin n) ∧ ∀ i : Fin n, X.toMatrix i i = S.toMatrix i i} := rfl

@[simp, grind =] lemma mem_covEstFeasibleSet_iff {n : ℕ} {S X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ covEstFeasibleSet S ↔
      X ∈ ProperCone.psdCone (Fin n) ∧ ∀ i : Fin n, X.toMatrix i i = S.toMatrix i i := .rfl

/-- Diagonal symmetric matrix with diagonal entries `S.toMatrix i i`, serving as a canonical
feasibility witness whenever `S` has nonnegative diagonal. -/
def covEstDiagWitness {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal fun i ↦ S.toMatrix i i) (Matrix.isSymm_diagonal _)

/-- When `∀ i, 0 ≤ S.toMatrix i i`, the diagonal matrix `covEstDiagWitness S` belongs to
`covEstFeasibleSet S`. -/
theorem covEstDiagWitness_mem_covEstFeasibleSet {n : ℕ} {S : Matrix.SymmFrobenius (Fin n)}
    (hS : ∀ i : Fin n, 0 ≤ S.toMatrix i i) : covEstDiagWitness S ∈ covEstFeasibleSet S := by
  refine ⟨ProperCone.mem_psdCone_iff.mpr ?_, fun i ↦ by simp [covEstDiagWitness]⟩
  rw [covEstDiagWitness, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)) fun u ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hS i, sq_nonneg (u i)]

/-- Sharp feasibility dichotomy for covariance estimation: `covEstFeasibleSet S` is nonempty if and
only if every diagonal entry `S.toMatrix i i` is nonnegative. -/
theorem covEstFeasibleSet_nonempty_iff {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    (covEstFeasibleSet S).Nonempty ↔ ∀ i : Fin n, 0 ≤ S.toMatrix i i := by
  refine ⟨fun ⟨X, hX_psd, hX_diag⟩ i ↦ ?_, fun hS ↦
    ⟨covEstDiagWitness S, covEstDiagWitness_mem_covEstFeasibleSet hS⟩⟩
  rw [← hX_diag i, ← Matrix.SymmFrobenius.inner_symmSingle_self_left i X]
  exact ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.symmSingle_self_mem_psdCone i) hX_psd

/-- Every feasible covariance matrix `X ∈ covEstFeasibleSet S` satisfies
`‖X‖ ≤ S.toMatrix.trace`. -/
theorem covEst_norm_le_trace {n : ℕ} {S X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ covEstFeasibleSet S) : ‖X‖ ≤ S.toMatrix.trace :=
  (norm_le_trace_of_mem_psdCone hX.1).trans_eq (Finset.sum_congr rfl fun i _ ↦ hX.2 i)

/-- `Optimization.covEstFeasibleSet S` is convex for every observation matrix `S`. -/
theorem convex_covEstFeasibleSet {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    Convex ℝ (covEstFeasibleSet S) := by
  rintro X ⟨hX_psd, hX_diag⟩ Y ⟨hY_psd, hY_diag⟩ a b ha hb hab
  refine ⟨(ProperCone.psdCone (Fin n)).convex hX_psd hY_psd ha hb hab, fun i ↦ ?_⟩
  rw [map_add, map_smul, map_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hX_diag i, hY_diag i]
  rw [← add_mul, hab, one_mul]

/-- `Optimization.covEstFeasibleSet S` is closed in `Matrix.SymmFrobenius (Fin n)`. -/
theorem isClosed_covEstFeasibleSet {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    IsClosed (covEstFeasibleSet S) := by
  have heq : {X : Matrix.SymmFrobenius (Fin n) | ∀ i : Fin n, X.toMatrix i i = S.toMatrix i i} =
      ⋂ i : Fin n, {X | X.toMatrix i i = S.toMatrix i i} := by ext X; simp
  rw [covEstFeasibleSet_def, Set.ofPred_and, heq]
  exact (ProperCone.psdCone (Fin n)).isClosed.inter
    (isClosed_iInter fun i ↦
      isClosed_eq (Matrix.SymmFrobenius.continuous_toMatrix_apply i i) continuous_const)

/-- `Optimization.covEstFeasibleSet S` is bounded in `Matrix.SymmFrobenius (Fin n)` for all `S`. -/
theorem isBounded_covEstFeasibleSet {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    Bornology.IsBounded (covEstFeasibleSet S) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨S.toMatrix.trace, fun X hX ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; exact covEst_norm_le_trace hX

/-- `Optimization.covEstFeasibleSet S` is compact in `Matrix.SymmFrobenius (Fin n)` for all `S`. -/
theorem isCompact_covEstFeasibleSet {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    IsCompact (covEstFeasibleSet S) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_covEstFeasibleSet S) (isBounded_covEstFeasibleSet S)

/-! #### Diagonal-weighted `svec` quadratic form and unique attainment -/

/-- Upper-triangular weight vector on `Matrix.UpperTriIdx n` equal to `2` on diagonal indices
`i = j` and `23 / 10` (`= 2 * (1 + 0.15)`) on strictly upper-triangular indices `i < j`. -/
noncomputable def covEstWeight (n : ℕ) (u : Matrix.UpperTriIdx n) : ℝ :=
  if u.1.1 = u.1.2 then 2 else 23 / 10

/-- Definitional formula for `Optimization.covEstWeight`. -/
lemma covEstWeight_def (n : ℕ) (u : Matrix.UpperTriIdx n) :
    covEstWeight n u = if u.1.1 = u.1.2 then 2 else 23 / 10 := rfl

/-- Every coordinate of `Optimization.covEstWeight n` is strictly positive. -/
theorem covEstWeight_pos (n : ℕ) (u : Matrix.UpperTriIdx n) : 0 < covEstWeight n u := by
  rw [covEstWeight_def]; split_ifs <;> norm_num

/-- Diagonal quadratic-form matrix `Matrix.diagonal (covEstWeight n)` representing `covEstObj` in
Clarabel's `svec` coordinates on `Matrix.UpperTriIdx n`. -/
noncomputable def covEstWeightDiag (n : ℕ) :
    Matrix (Matrix.UpperTriIdx n) (Matrix.UpperTriIdx n) ℝ :=
  Matrix.diagonal (covEstWeight n)

/-- Definitional formula for `Optimization.covEstWeightDiag`. -/
lemma covEstWeightDiag_def (n : ℕ) : covEstWeightDiag n = Matrix.diagonal (covEstWeight n) := rfl

/-- `Optimization.covEstWeightDiag n` is symmetric. -/
theorem covEstWeightDiag_isSymm (n : ℕ) : (covEstWeightDiag n).IsSymm := Matrix.isSymm_diagonal _

/-- `Optimization.covEstWeightDiag n` is positive definite for every dimension `n : ℕ`. -/
theorem covEstWeightDiag_posDef (n : ℕ) : (covEstWeightDiag n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (covEstWeightDiag_isSymm n)) fun v hv ↦ ?_
  have hex : ∃ u : Matrix.UpperTriIdx n, v u ≠ 0 := by by_contra! hall; exact hv (funext hall)
  obtain ⟨u₀, hu₀⟩ := hex
  rw [covEstWeightDiag_def]; simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_pos' (fun u _ ↦ by nlinarith [covEstWeight_pos n u, sq_nonneg (v u)])
    ⟨u₀, Finset.mem_univ u₀, ?_⟩
  nlinarith [mul_self_pos.mpr hu₀, covEstWeight_pos n u₀]

private lemma covEst_offDiag_sum_eq_svec {n : ℕ} (Y : Matrix.SymmFrobenius (Fin n)) :
    (∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, Y.toMatrix p.1.1 p.1.2 ^ 2) =
      ∑ u : Matrix.UpperTriIdx n,
        if u.1.1 = u.1.2 then 0
        else (Matrix.SymmFrobenius.svecLinearIsometryEquiv n Y).ofLp u ^ 2 := by
  let y := Matrix.SymmFrobenius.svecLinearIsometryEquiv n Y
  let g : Fin n × Fin n → ℝ := fun p ↦ Y.toMatrix p.1 p.2 ^ 2
  have hnorm_Y : ‖Y‖ ^ 2 = (∑ i : Fin n, Y.toMatrix i i ^ 2) +
      ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, Y.toMatrix p.1.1 p.1.2 ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, (Fintype.sum_prod_type g).symm,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 = p.2) g]
    congr 1
    · refine Finset.sum_bij (fun (p : Fin n × Fin n) _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ Prod.ext h
          (((Finset.mem_filter.mp ha).2).symm.trans (h.trans (Finset.mem_filter.mp hb).2)))
        (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp ↦ by dsimp [g]; rw [(Finset.mem_filter.mp hp).2])
    · exact Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 = p.2))
        (fun p ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))) g
  have hnorm_y : ‖y‖ ^ 2 = (∑ i : Fin n, Y.toMatrix i i ^ 2) +
      ∑ u : Matrix.UpperTriIdx n, if u.1.1 = u.1.2 then 0 else y.ofLp u ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : (∑ u : Matrix.UpperTriIdx n, ‖y.ofLp u‖ ^ 2) =
        (∑ u : Matrix.UpperTriIdx n, if u.1.1 = u.1.2 then y.ofLp u ^ 2 else 0) +
          ∑ u : Matrix.UpperTriIdx n, if u.1.1 = u.1.2 then 0 else y.ofLp u ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
    rw [hsplit]; congr 1; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (u : Matrix.UpperTriIdx n) _ ↦ u.1.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Subtype.ext <| Prod.ext h
        (((Finset.mem_filter.mp ha).2).symm.trans (h.trans (Finset.mem_filter.mp hb).2)))
      (fun i _ ↦ ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun ⟨⟨i, j⟩, hij⟩ hu ↦ ?_)
    obtain rfl : i = j := (Finset.mem_filter.mp hu).2
    rw [show y.ofLp ⟨(i, i), le_rfl⟩ = Y.toMatrix i i from by
      rw [Matrix.SymmFrobenius.svecLinearIsometryEquiv_apply, Matrix.svec_apply_diag]]
  have hiso : ‖y‖ ^ 2 = ‖Y‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
  linarith

/-- Diagonal-weighted `svec` representation of `Optimization.covEstObj`: in Clarabel's isometric
upper-triangular coordinates `y = svecLinearIsometryEquiv n (X - S)`, the off-diagonal $\sqrt{2}$
scaling collapses `covEstObj S X` to `(1 / 2) * yᵀ (covEstWeightDiag n) y`. -/
theorem covEstObj_eq_svec_quadForm {n : ℕ} (S X : Matrix.SymmFrobenius (Fin n)) :
    covEstObj S X =
      (1 / 2 : ℝ) * dotProduct
        (Matrix.SymmFrobenius.svecLinearIsometryEquiv n (X - S)).ofLp
        (covEstWeightDiag n *ᵥ
          (Matrix.SymmFrobenius.svecLinearIsometryEquiv n (X - S)).ofLp) := by
  let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n; let y := e (X - S)
  have hsub : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2},
      (X.toMatrix p.1.1 p.1.2 - S.toMatrix p.1.1 p.1.2) ^ 2 =
        (X - S).toMatrix p.1.1 p.1.2 ^ 2 := fun p ↦ by rw [map_sub, Matrix.sub_apply]
  rw [covEstObj_def]; simp_rw [hsub]
  rw [covEst_offDiag_sum_eq_svec (X - S), ← e.norm_map (X - S), EuclideanSpace.norm_sq_eq,
    covEstWeightDiag_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change y.ofLp u ^ 2 + (3 / 20 : ℝ) * (if u.1.1 = u.1.2 then 0 else y.ofLp u ^ 2) =
    (1 / 2 : ℝ) * (y.ofLp u * (covEstWeight n u * y.ofLp u))
  rw [covEstWeight_def]; split_ifs <;> ring

/-- Strict convexity of `X ↦ covEstObj S X` on `Matrix.SymmFrobenius (Fin n)`. -/
theorem strictConvexOn_covEstObj {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    StrictConvexOn ℝ Set.univ (covEstObj S) := by
  let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n
  let Qred : QuadraticConeProgram (Matrix.UpperTriIdx n) (EuclideanSpace ℝ (Fin 0)) :=
    ⟨covEstWeightDiag n, 0, 0, 0⟩
  have hQ_strict := Qred.strictConvexOn_evalObj_of_posDef (covEstWeightDiag_posDef n)
  have hQ_eq : ∀ X : Matrix.SymmFrobenius (Fin n), covEstObj S X = Qred.evalObj (e (X - S)) := by
    intro X; rw [covEstObj_eq_svec_quadForm, QuadraticConeProgram.evalObj_eq_dotProduct]
    have hq0 : Qred.q = 0 := rfl; have hP0 : Qred.P = covEstWeightDiag n := rfl
    rw [hq0, hP0, WithLp.ofLp_zero, zero_dotProduct, add_zero]
  refine ⟨convex_univ, fun X _ Y _ hXY a b ha hb hab ↦ ?_⟩
  change covEstObj S (a • X + b • Y) < a * covEstObj S X + b * covEstObj S Y
  rw [hQ_eq, hQ_eq, hQ_eq]
  have hcomb : e ((a • X + b • Y) - S) = a • e (X - S) + b • e (Y - S) := by
    have hlin : (a • X + b • Y) - S = a • (X - S) + b • (Y - S) := calc
      (a • X + b • Y) - S = a • X + b • Y - (a + b) • S := by rw [hab, one_smul]
      _ = a • (X - S) + b • (Y - S) := by module
    rw [hlin, map_add, map_smul, map_smul]
  rw [hcomb]
  exact hQ_strict.2 trivial trivial (fun h ↦ hXY (sub_left_inj.mp (e.injective h))) ha hb hab

/-- Whenever every diagonal entry `S.toMatrix i i` is nonnegative, the covariance estimation
problem admits a unique globally optimal covariance matrix in `covEstFeasibleSet S`. -/
theorem existsUnique_isMinOn_covEst {n : ℕ} {S : Matrix.SymmFrobenius (Fin n)}
    (hS : ∀ i : Fin n, 0 ≤ S.toMatrix i i) :
    ∃! X, X ∈ covEstFeasibleSet S ∧ IsMinOn (covEstObj S) (covEstFeasibleSet S) X := by
  obtain ⟨X₀, hX₀_mem, hX₀_min⟩ := (isCompact_covEstFeasibleSet S).exists_isMinOn
    ((covEstFeasibleSet_nonempty_iff S).mpr hS) (continuous_covEstObj S).continuousOn
  refine ⟨X₀, ⟨hX₀_mem, hX₀_min⟩, fun X ⟨hX_mem, hX_min⟩ ↦ ?_⟩
  by_contra hne_X
  let M : Matrix.SymmFrobenius (Fin n) := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • X₀
  have hM_mem : M ∈ covEstFeasibleSet S :=
    convex_covEstFeasibleSet S hX_mem hX₀_mem (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_covEstObj S).2 trivial trivial hne_X
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have h1 : covEstObj S X ≤ covEstObj S M := hX_min hM_mem
  have h2 : covEstObj S X₀ ≤ covEstObj S M := hX₀_min hM_mem
  simp only [smul_eq_mul] at hstrict; linarith

/-! #### Clarabel residual-split `svec` affine canonicalizer and `Fin 2` witness -/

/-- Slack inner product space $\mathbb{S}^n \times (\mathbb{R}^n \times \mathbb{S}^n)$ for the
residual equality $X - Y = S$, diagonal equality $\mathrm{diag}(X) = \mathrm{diag}(S)$, and
semidefinite constraint $X \succeq 0$ of `Optimization.covEstCanonicalizer`. -/
abbrev covEstSlackSpace (n : ℕ) : Type :=
  WithLp 2 (Matrix.SymmFrobenius (Fin n) ×
    WithLp 2 (EuclideanSpace ℝ (Fin n) × Matrix.SymmFrobenius (Fin n)))

/-- Product proper cone $\{0\}^{\mathbb{S}^n} \times (\{0\}^n \times \mathbb{S}_+^n)$ inside
`covEstSlackSpace n`. -/
noncomputable def covEstCone (n : ℕ) : ProperCone ℝ (covEstSlackSpace n) :=
  (⊥ : ProperCone ℝ (Matrix.SymmFrobenius (Fin n))).prodLp
    ((⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin n))).prodLp (ProperCone.psdCone (Fin n)))

/-- Linear projection extracting the first `svec⁻¹` matrix component `X = svec⁻¹(x)` from
`(x, y) ∈ EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n)`. -/
noncomputable def covEstFstSymm (n : ℕ) :
    EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n) →ₗ[ℝ]
      Matrix.SymmFrobenius (Fin n) where
  toFun xy := (Matrix.SymmFrobenius.svecLinearIsometryEquiv n).symm
    (WithLp.toLp 2 (fun u ↦ xy.ofLp (Sum.inl u)))
  map_add' u v := by rw [← map_add]; congr 1
  map_smul' r u := by rw [← map_smul]; congr 1

/-- Linear projection extracting the residual `svec⁻¹` matrix component `Y = svec⁻¹(y)` from
`(x, y) ∈ EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n)`. -/
noncomputable def covEstSndSymm (n : ℕ) :
    EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n) →ₗ[ℝ]
      Matrix.SymmFrobenius (Fin n) where
  toFun xy := (Matrix.SymmFrobenius.svecLinearIsometryEquiv n).symm
    (WithLp.toLp 2 (fun u ↦ xy.ofLp (Sum.inr u)))
  map_add' u v := by rw [← map_add]; congr 1
  map_smul' r u := by rw [← map_smul]; congr 1

/-- Linear diagonal-extraction map `X ↦ diag(X) ∈ EuclideanSpace ℝ (Fin n)` on
`Matrix.SymmFrobenius (Fin n)`. -/
noncomputable def covEstDiagLin (n : ℕ) :
    Matrix.SymmFrobenius (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun X := WithLp.toLp 2 (fun i : Fin n ↦ X.toMatrix i i)
  map_add' X Y := by ext i; simp [map_add]
  map_smul' r X := by ext i; simp [map_smul]

/-- Continuous linear constraint operator `(x, y) ↦ (X - Y, (diag(X), -X))` of the canonicalized
covariance estimation problem, where `X = svec⁻¹(x)` and `Y = svec⁻¹(y)`. -/
noncomputable def covEstConstraintCLM (n : ℕ) :
    EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n) →L[ℝ] covEstSlackSpace n :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
      (covEstFstSymm n - covEstSndSymm n).prod <|
        (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
          ((covEstDiagLin n).comp (covEstFstSymm n)).prod (-covEstFstSymm n)

/-- Affine (linear) right-hand side parameter map `S ↦ (S, (diag(S), 0))` for
`Optimization.covEstCanonicalizer`. -/
noncomputable def covEstRhsAffineMap (n : ℕ) :
    Matrix.SymmFrobenius (Fin n) →ᵃ[ℝ] covEstSlackSpace n :=
  LinearMap.toAffineMap <|
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
      LinearMap.id.prod <|
        (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
          (covEstDiagLin n).prod 0

/-- Exact Clarabel `AffineCanonicalizer` for `n × n` covariance estimation over
`Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n` via residual vector `y = svec(X - S)`:
`P = fromBlocks 0 0 0 (covEstWeightDiag n)`, `q = 0`, `A = covEstConstraintCLM n`, and
`b(S) = covEstRhsAffineMap n S`. -/
noncomputable def covEstCanonicalizer (n : ℕ) :
    AffineCanonicalizer (Matrix.SymmFrobenius (Fin n)) (Matrix.SymmFrobenius (Fin n))
      (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n) (covEstSlackSpace n) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _ (Matrix.fromBlocks 0 0 0 (covEstWeightDiag n)))
    (AffineMap.const ℝ _ 0)
    (AffineMap.const ℝ _ (covEstConstraintCLM n))
    (covEstRhsAffineMap n)
  extract := LinearMap.toAffineMap (covEstFstSymm n)
  lift S X :=
    let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n
    WithLp.toLp 2 (Sum.elim (e X).ofLp (e (X - S)).ofLp)

/-- Positive semidefiniteness of the block-diagonal canonical quadratic matrix
`P = fromBlocks 0 0 0 (covEstWeightDiag n)` produced by `Optimization.covEstCanonicalizer n`. -/
theorem posSemidef_covEstCanonicalizer_P {n : ℕ} (S : Matrix.SymmFrobenius (Fin n)) :
    ((covEstCanonicalizer n).paramMap S).P.PosSemidef := by
  have hP_eq : ((covEstCanonicalizer n).paramMap S).P =
      Matrix.fromBlocks 0 0 0 (covEstWeightDiag n) := rfl
  rw [hP_eq]
  have hsymm : (Matrix.fromBlocks (0 : Matrix (Matrix.UpperTriIdx n) (Matrix.UpperTriIdx n) ℝ)
      0 0 (covEstWeightDiag n)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      (covEstWeightDiag_isSymm n).eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun w ↦ ?_
  let w₁ : Matrix.UpperTriIdx n → ℝ := fun u ↦ w (Sum.inl u)
  let w₂ : Matrix.UpperTriIdx n → ℝ := fun u ↦ w (Sum.inr u)
  have hw : w = Sum.elim w₁ w₂ := by ext (u | u) <;> rfl
  have hdot : Sum.elim w₁ w₂ ⬝ᵥ
      (Matrix.fromBlocks (0 : Matrix (Matrix.UpperTriIdx n) (Matrix.UpperTriIdx n) ℝ)
        0 0 (covEstWeightDiag n) *ᵥ Sum.elim w₁ w₂) = w₂ ⬝ᵥ (covEstWeightDiag n *ᵥ w₂) := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  rw [star_trivial, hw, hdot]
  simpa only [star_trivial] using
    (covEstWeightDiag_posDef n).posSemidef.dotProduct_mulVec_nonneg w₂

private lemma covEstCanonicalizer_evalObj {n : ℕ} (S : Matrix.SymmFrobenius (Fin n))
    (xy : EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n)) :
    ((covEstCanonicalizer n).paramMap S).evalObj xy =
      (1 / 2 : ℝ) * dotProduct (fun u ↦ xy.ofLp (Sum.inr u))
        (covEstWeightDiag n *ᵥ (fun u ↦ xy.ofLp (Sum.inr u))) := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct]
  have hP : ((covEstCanonicalizer n).paramMap S).P =
      Matrix.fromBlocks 0 0 0 (covEstWeightDiag n) := rfl
  have hq : ((covEstCanonicalizer n).paramMap S).q = 0 := rfl
  let w₁ : Matrix.UpperTriIdx n → ℝ := fun u ↦ xy.ofLp (Sum.inl u)
  let w₂ : Matrix.UpperTriIdx n → ℝ := fun u ↦ xy.ofLp (Sum.inr u)
  have hxy : xy.ofLp = Sum.elim w₁ w₂ := by ext (u | u) <;> rfl
  rw [hP, hq, hxy, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    WithLp.ofLp_zero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero]

private lemma covEstCanonicalizer_slack_fst {n : ℕ} (S : Matrix.SymmFrobenius (Fin n))
    (xy : EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n)) :
    (((covEstCanonicalizer n).paramMap S).b - ((covEstCanonicalizer n).paramMap S).A xy).fst =
      S - (covEstFstSymm n xy - covEstSndSymm n xy) := rfl

private lemma covEstCanonicalizer_slack_diag {n : ℕ} (S : Matrix.SymmFrobenius (Fin n))
    (xy : EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n)) (i : Fin n) :
    (((covEstCanonicalizer n).paramMap S).b -
      ((covEstCanonicalizer n).paramMap S).A xy).snd.fst.ofLp i =
        S.toMatrix i i - (covEstFstSymm n xy).toMatrix i i := rfl

private lemma covEstCanonicalizer_slack_psd {n : ℕ} (S : Matrix.SymmFrobenius (Fin n))
    (xy : EuclideanSpace ℝ (Matrix.UpperTriIdx n ⊕ Matrix.UpperTriIdx n)) :
    (((covEstCanonicalizer n).paramMap S).b - ((covEstCanonicalizer n).paramMap S).A xy).snd.snd =
      covEstFstSymm n xy := by
  change (0 : Matrix.SymmFrobenius (Fin n)) - -(covEstFstSymm n xy) = covEstFstSymm n xy; abel

private lemma covEstFstSymm_lift {n : ℕ} (S X : Matrix.SymmFrobenius (Fin n)) :
    covEstFstSymm n ((covEstCanonicalizer n).lift S X) = X := by
  let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n
  have h1 : (WithLp.toLp 2 fun u ↦ ((covEstCanonicalizer n).lift S X).ofLp (Sum.inl u)) = e X :=
    rfl
  change e.symm (WithLp.toLp 2 fun u ↦ ((covEstCanonicalizer n).lift S X).ofLp (Sum.inl u)) = X
  rw [h1, e.symm_apply_apply]

private lemma covEstSndSymm_lift {n : ℕ} (S X : Matrix.SymmFrobenius (Fin n)) :
    covEstSndSymm n ((covEstCanonicalizer n).lift S X) = X - S := by
  let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n
  have h1 : (WithLp.toLp 2 fun u ↦ ((covEstCanonicalizer n).lift S X).ofLp (Sum.inr u)) =
      e (X - S) := rfl
  change e.symm (WithLp.toLp 2 fun u ↦ ((covEstCanonicalizer n).lift S X).ofLp (Sum.inr u)) = X - S
  rw [h1, e.symm_apply_apply]

/-- `Optimization.covEstCanonicalizer n` is an exact affine canonicalizer across all observation
matrices `S : Matrix.SymmFrobenius (Fin n)` for `(covEstFeasibleSet, covEstObj)`. -/
theorem isExactFamily_covEstCanonicalizer (n : ℕ) :
    (covEstCanonicalizer n).IsExactFamily (covEstCone n) covEstFeasibleSet covEstObj := by
  let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n
  intro S; rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun xy hxy ↦ ?_, fun X ⟨hX_psd, hX_diag⟩ ↦ ⟨?_, covEstFstSymm_lift S X, ?_⟩⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      covEstCone, ProperCone.mem_prodLp_iff, ProperCone.mem_prodLp_iff,
      covEstCanonicalizer_slack_fst, covEstCanonicalizer_slack_psd] at hxy
    obtain ⟨hres_zero, hdiag_zero, hpsd⟩ := hxy
    have hres_eq : S - (covEstFstSymm n xy - covEstSndSymm n xy) = 0 := hres_zero
    have hY_eq : covEstSndSymm n xy = covEstFstSymm n xy - S := calc
      covEstSndSymm n xy =
          (covEstFstSymm n xy - S) + (S - (covEstFstSymm n xy - covEstSndSymm n xy)) := by abel
      _ = covEstFstSymm n xy - S := by rw [hres_eq, add_zero]
    let yVec : EuclideanSpace ℝ (Matrix.UpperTriIdx n) :=
      WithLp.toLp 2 (fun u ↦ xy.ofLp (Sum.inr u))
    have hyVec_eq : yVec = e (covEstFstSymm n xy - S) := by
      have hy_def : e.symm yVec = covEstSndSymm n xy := rfl
      rw [← hY_eq, ← hy_def, e.apply_symm_apply]
    have hdiag_eq : ∀ i : Fin n, (covEstFstSymm n xy).toMatrix i i = S.toMatrix i i := fun i ↦ by
      have hi : (((covEstCanonicalizer n).paramMap S).b -
          ((covEstCanonicalizer n).paramMap S).A xy).snd.fst.ofLp i = 0 := by
        rw [show (_ : EuclideanSpace ℝ (Fin n)) = 0 from hdiag_zero]; rfl
      rw [covEstCanonicalizer_slack_diag] at hi; linarith
    have hex : ((covEstCanonicalizer n).toReduction S).extract xy = covEstFstSymm n xy := rfl
    rw [hex]; refine ⟨⟨hpsd, hdiag_eq⟩, ?_⟩
    rw [AffineCanonicalizer.toReduction_program, covEstCanonicalizer_evalObj]
    change covEstObj S (covEstFstSymm n xy) ≤
      (1 / 2 : ℝ) * dotProduct yVec.ofLp (covEstWeightDiag n *ᵥ yVec.ofLp)
    rw [covEstObj_eq_svec_quadForm, ← hyVec_eq]
  · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
      QuadraticConeProgram.mem_feasibleSet_iff, covEstCone, ProperCone.mem_prodLp_iff,
      ProperCone.mem_prodLp_iff, covEstCanonicalizer_slack_fst, covEstCanonicalizer_slack_psd,
      covEstFstSymm_lift, covEstSndSymm_lift]
    refine ⟨by change S - (X - (X - S)) = 0; abel, ?_, hX_psd⟩
    change (((covEstCanonicalizer n).paramMap S).b -
      ((covEstCanonicalizer n).paramMap S).A ((covEstCanonicalizer n).lift S X)).snd.fst = 0
    ext i; rw [covEstCanonicalizer_slack_diag, covEstFstSymm_lift, hX_diag i, sub_self]; rfl
  · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
      covEstCanonicalizer_evalObj, covEstObj_eq_svec_quadForm]; rfl

/-- Whenever `∀ i, 0 ≤ S.toMatrix i i`, the canonicalized cone program
`(covEstCanonicalizer n).paramMap S` admits a unique optimal solution over `covEstCone n`. -/
theorem existsUnique_isOptimal_covEstCanonicalizer {n : ℕ} {S : Matrix.SymmFrobenius (Fin n)}
    (hS : ∀ i : Fin n, 0 ≤ S.toMatrix i i) :
    ∃! xy, ((covEstCanonicalizer n).paramMap S).IsOptimal (covEstCone n) xy := by
  let e := Matrix.SymmFrobenius.svecLinearIsometryEquiv n
  obtain ⟨XOpt, ⟨hXOpt_feas, hXOpt_min⟩, hXOpt_uniq⟩ := existsUnique_isMinOn_covEst hS
  refine ⟨(covEstCanonicalizer n).lift S XOpt,
    (isExactFamily_covEstCanonicalizer n).isOptimal_lift_of_isMinOn hXOpt_feas hXOpt_min,
    fun xy hxy ↦ ?_⟩
  obtain ⟨hmem, hmin, _⟩ := (isExactFamily_covEstCanonicalizer n).extract_mem_and_isMinOn hxy
  have hex_eq : covEstFstSymm n xy = XOpt := hXOpt_uniq _ ⟨hmem, hmin⟩
  have hfeas := hxy.1
  rw [QuadraticConeProgram.mem_feasibleSet_iff, covEstCone, ProperCone.mem_prodLp_iff,
    covEstCanonicalizer_slack_fst] at hfeas
  let xVec : EuclideanSpace ℝ (Matrix.UpperTriIdx n) := WithLp.toLp 2 (fun u ↦ xy.ofLp (Sum.inl u))
  let yVec : EuclideanSpace ℝ (Matrix.UpperTriIdx n) := WithLp.toLp 2 (fun u ↦ xy.ofLp (Sum.inr u))
  have hx_eq : e.symm xVec = XOpt := hex_eq
  have hxVec : xVec = e XOpt := by rw [← hx_eq, e.apply_symm_apply]
  have hres : S - (covEstFstSymm n xy - covEstSndSymm n xy) = 0 := hfeas.1
  have hy_eq : e.symm yVec = XOpt - S := by
    change covEstSndSymm n xy = XOpt - S
    calc
      covEstSndSymm n xy =
          (covEstFstSymm n xy - S) + (S - (covEstFstSymm n xy - covEstSndSymm n xy)) := by abel
      _ = XOpt - S := by rw [hres, add_zero, hex_eq]
  have hyVec : yVec = e (XOpt - S) := by rw [← hy_eq, e.apply_symm_apply]
  ext (u | u)
  · exact congrFun (congrArg WithLp.ofLp hxVec) u
  · exact congrFun (congrArg WithLp.ofLp hyVec) u

/-- Concrete indefinite `2 × 2` noisy observation matrix
$S = \begin{bmatrix} 1 & 2 \\ 2 & 1 \end{bmatrix}$ with nonnegative diagonal entries `S₀₀ = S₁₁ = 1`
and eigenvalues `3` and `-1`. -/
noncomputable def covEstIndefiniteObs : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1 +
    (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 0 1

/-- `Optimization.covEstIndefiniteObs` is indefinite (does not belong to
`ProperCone.psdCone (Fin 2)`), even though both of its diagonal entries equal `1 ≥ 0`. -/
theorem covEstIndefiniteObs_not_mem_psdCone :
    covEstIndefiniteObs ∉ ProperCone.psdCone (Fin 2) ∧
      ∀ i : Fin 2, 0 ≤ covEstIndefiniteObs.toMatrix i i := by
  refine ⟨fun hpsd ↦ ?_, fun i ↦ ?_⟩
  · have hq : 0 ≤ (![(1 : ℝ), -1] : Fin 2 → ℝ) ⬝ᵥ
        (covEstIndefiniteObs.toMatrix *ᵥ ![(1 : ℝ), -1]) := by
      simpa only [star_trivial] using
        (ProperCone.mem_psdCone_iff.mp hpsd).dotProduct_mulVec_nonneg ![(1 : ℝ), -1]
    have hval : (![(1 : ℝ), -1] : Fin 2 → ℝ) ⬝ᵥ
        (covEstIndefiniteObs.toMatrix *ᵥ ![(1 : ℝ), -1]) = -2 := by
      simp [covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply,
        dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
    linarith
  · fin_cases i <;> simp [covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

/-- Concrete clipped `2 × 2` positive semidefinite correlation matrix
$X^\star = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$ (`outerSelf !₂[1, 1]`). -/
noncomputable def covEstClippedOpt : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 ![(1 : ℝ), 1])

private lemma covEstObj_indefiniteObs_of_diag_eq {X : Matrix.SymmFrobenius (Fin 2)}
    (h00 : X.toMatrix 0 0 = 1) (h11 : X.toMatrix 1 1 = 1) :
    covEstObj covEstIndefiniteObs X = (23 / 10 : ℝ) * (X.toMatrix 0 1 - 2) ^ 2 := by
  have hS00 : covEstIndefiniteObs.toMatrix 0 0 = 1 := by
    simp [covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hS11 : covEstIndefiniteObs.toMatrix 1 1 = 1 := by
    simp [covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hS01 : covEstIndefiniteObs.toMatrix 0 1 = 2 := by
    simp [covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hS10 : covEstIndefiniteObs.toMatrix 1 0 = 2 := by
    simp [covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hX10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  have hnorm : ‖X - covEstIndefiniteObs‖ ^ 2 = 2 * (X.toMatrix 0 1 - 2) ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [map_sub, Matrix.sub_apply, h00, h11, hX10, hS00, hS11, hS01, hS10]; ring
  let g : Fin 2 × Fin 2 → ℝ :=
    fun p ↦ (X.toMatrix p.1 p.2 - covEstIndefiniteObs.toMatrix p.1 p.2) ^ 2
  have hoff : (∑ p : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}, g p.1) = 2 * (X.toMatrix 0 1 - 2) ^ 2 := by
    trans (∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2), g p)
    · exact (Finset.sum_subtype (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2))
        (fun p ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))) g).symm
    · rw [show Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide)]
      dsimp [g]; rw [hX10, hS01, hS10]; ring
  rw [covEstObj_def, hnorm]
  exact congrArg (fun t ↦ 2 * (X.toMatrix 0 1 - 2) ^ 2 + (3 / 20 : ℝ) * t) hoff |>.trans (by ring)

/-- `Optimization.covEstClippedOpt` (`[[1, 1], [1, 1]]`) is feasible and globally minimizes
`covEstObj covEstIndefiniteObs` over `covEstFeasibleSet covEstIndefiniteObs` with optimal value
`23 / 10`. -/
theorem isMinOn_covEst_clippedOpt :
    covEstClippedOpt ∈ covEstFeasibleSet covEstIndefiniteObs ∧
      IsMinOn (covEstObj covEstIndefiniteObs)
        (covEstFeasibleSet covEstIndefiniteObs) covEstClippedOpt ∧
      covEstObj covEstIndefiniteObs covEstClippedOpt = 23 / 10 := by
  have hC00 : covEstClippedOpt.toMatrix 0 0 = 1 := by simp [covEstClippedOpt]
  have hC11 : covEstClippedOpt.toMatrix 1 1 = 1 := by simp [covEstClippedOpt]
  have hC01 : covEstClippedOpt.toMatrix 0 1 = 1 := by simp [covEstClippedOpt]
  have hfeas : covEstClippedOpt ∈ covEstFeasibleSet covEstIndefiniteObs := by
    refine ⟨ProperCone.outerSelf_mem_psdCone _, fun i ↦ ?_⟩
    fin_cases i <;>
      simp [covEstClippedOpt, covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hval : covEstObj covEstIndefiniteObs covEstClippedOpt = 23 / 10 := by
    rw [covEstObj_indefiniteObs_of_diag_eq hC00 hC11, hC01]; norm_num
  refine ⟨hfeas, fun X hX ↦ ?_, hval⟩
  change covEstObj covEstIndefiniteObs covEstClippedOpt ≤ covEstObj covEstIndefiniteObs X
  have hX00 : X.toMatrix 0 0 = 1 := by
    simpa [covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using hX.2 0
  have hX11 : X.toMatrix 1 1 = 1 := by
    simpa [covEstIndefiniteObs, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using hX.2 1
  have hX10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  have hquad : 0 ≤ (![(1 : ℝ), -1] : Fin 2 → ℝ) ⬝ᵥ (X.toMatrix *ᵥ ![(1 : ℝ), -1]) := by
    simpa only [star_trivial] using
      (ProperCone.mem_psdCone_iff.mp hX.1).dotProduct_mulVec_nonneg ![(1 : ℝ), -1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hX00, hX11, hX10] at hquad
  rw [hval, covEstObj_indefiniteObs_of_diag_eq hX00 hX11]
  nlinarith

/-- `Optimization.covEstClippedOpt` is the unique global minimizer of
`covEstObj covEstIndefiniteObs` over `covEstFeasibleSet covEstIndefiniteObs`. -/
theorem eq_covEstClippedOpt_of_isMinOn {X : Matrix.SymmFrobenius (Fin 2)}
    (hX_feas : X ∈ covEstFeasibleSet covEstIndefiniteObs)
    (hX_min : IsMinOn (covEstObj covEstIndefiniteObs)
      (covEstFeasibleSet covEstIndefiniteObs) X) :
    X = covEstClippedOpt := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_covEst covEstIndefiniteObs_not_mem_psdCone.2
  obtain ⟨hc_feas, hc_min, _⟩ := isMinOn_covEst_clippedOpt
  exact (huniq X ⟨hX_feas, hX_min⟩).trans (huniq covEstClippedOpt ⟨hc_feas, hc_min⟩).symm

/-- Lifted canonical optimality of `covEstClippedOpt` in `covEstCanonicalizer 2` at observation
`covEstIndefiniteObs`. -/
theorem isOptimal_covEstCanonicalizer_clippedOpt :
    ((covEstCanonicalizer 2).paramMap covEstIndefiniteObs).IsOptimal (covEstCone 2)
      ((covEstCanonicalizer 2).lift covEstIndefiniteObs covEstClippedOpt) :=
  (isExactFamily_covEstCanonicalizer 2).isOptimal_lift_of_isMinOn
    isMinOn_covEst_clippedOpt.1 isMinOn_covEst_clippedOpt.2.1

end CovarianceEstimation

end Optimization

end Papers.arxiv_2609_13875
