module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, and Chenghua Liu,
   "A Correlation-Gap Bound for Nonlinear Gaussian PCA",
   arXiv:2607.15035 (v1), https://arxiv.org/abs/2607.15035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Submodular.CorrelationGap.UniformMatroid
public import Papers.arxiv_2607_15035.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Convex.PermutationOrbit
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Preliminaries, Karhunen--Loève Feasibility, and Low-Rank Equality

This module formalizes Section 1 (equivalence of the reconstruction-error and retained-energy forms
of Conjecture 1, ), the remaining Section 2 preliminary characterizations
($d$-subset variational formula for $\mathrm{Top}_d$, prefix-sum and permutohedron majorization
equivalences, uniform-matroid rank $\rho_d(S) = \min(d, |S|)$, Parseval norm preservation, and
Karhunen--Loève feasibility $\mathrm{KL}_d(\Sigma) \le \mathrm{OPT}_d(\Sigma)$), and the low-rank
branch ($r \le d$) of Theorem 2 of *A Correlation-Gap Bound for Nonlinear
Gaussian PCA* (`arXiv:2607.15035v1`).

## Main declarations

* `Papers.arxiv_2607_15035.topEnergy_eq_max_subset`: variational $d$-subset identity
  $\mathrm{Top}_d(a) = \max_{S \subseteq [p], |S|=d} \sum_{i \in S} a_i$.
* `Papers.arxiv_2607_15035.majorizedBy_iff_prefixSum`,
  `Papers.arxiv_2607_15035.majorizedBy_iff_mem_convexHull`: prefix-sum ($1 \le \ell < p$) and
  permutohedron characterizations of `TauCeti.MajorizedBy`.
* `Papers.arxiv_2607_15035.uniformMatroidRank_eq_min`: $(Matroid.unif\ d\ r).\mathrm{finsetRk}\ S
  = \min(d, |S|)$.
* `Papers.arxiv_2607_15035.mallat_zeitouni_conjecture_equiv`: equivalence between
  `ProbabilityTheory.MallatZeitouniConjecture` and
  `ProbabilityTheory.MallatZeitouniRetainedEnergyConjecture`.
* `Papers.arxiv_2607_15035.retainedEnergy_le_trace`,
  `Papers.arxiv_2607_15035.optRetainedEnergy_le_trace`,
  `Papers.arxiv_2607_15035.exists_orthogonalGroup_retainedEnergy_eq_klRetainedEnergy`,
  `Papers.arxiv_2607_15035.klRetainedEnergy_le_optRetainedEnergy`: Parseval trace upper bounds
  and Karhunen--Loève feasibility.
* `Papers.arxiv_2607_15035.klRetainedEnergy_eq_trace_of_rank_le`,
  `Papers.arxiv_2607_15035.optRetainedEnergy_eq_trace_of_rank_le`,
  `Papers.arxiv_2607_15035.optRetainedEnergy_eq_klRetainedEnergy_of_rank_le`: low-rank ($r \le d$)
  branch $\mathrm{OPT}_d(\Sigma) = \mathrm{KL}_d(\Sigma) = \mathrm{Tr}(\Sigma)$.

## Source correspondence

* `main.tex` lines 187--200, 214--221: Conjecture 1 and
  retained-energy equivalence.
* `main.tex` lines 269--273, 298--327: Section 2 preliminaries and KL feasibility.
* `main.tex` lines 349--356, 728--741: low-rank branch ($r \le d$) of Theorem 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15035

open PaperLib
open MeasureTheory Matrix Finset Function ProbabilityTheory
open scoped BigOperators RealInnerProductSpace NNReal MatrixOrder

/-! ### Section 1 & Section 2 preliminary identities -/

/-- Variational $d$-subset characterization of $\mathrm{Top}_d(a)$: for $d \le p$,
$\mathrm{Top}_d(a) = \max_{S \subseteq [p], |S| = d} \sum_{i \in S} a_i$. -/
theorem topEnergy_eq_max_subset {p d : ℕ} (hd : d ≤ p) (a : Fin p → ℝ) :
    topEnergy d a =
      (Finset.powersetCard d (Finset.univ : Finset (Fin p))).sup'
        (Finset.powersetCard_nonempty.2 (by simpa using hd)) (fun S ↦ ∑ i ∈ S, a i) :=
  topEnergy_eq_sup'_powersetCard hd a

/-- Equivalence of `TauCeti.MajorizedBy x y` with prefix-sum dominance over $1 \le \ell < p$
together with equality of total sums. -/
theorem majorizedBy_iff_prefixSum {p : ℕ} {x y : Fin p → ℝ} :
    TauCeti.MajorizedBy x y ↔
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < p →
        TauCeti.prefixSum ℓ (TauCeti.decSort x) ≤
          TauCeti.prefixSum ℓ (TauCeti.decSort y)) ∧
      ∑ i : Fin p, x i = ∑ i : Fin p, y i := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff]
  refine ⟨fun ⟨hle, hsum⟩ ↦ ⟨fun ℓ _ _ ↦ hle ℓ, hsum⟩, fun ⟨hle, hsum⟩ ↦ ⟨fun k ↦ ?_, hsum⟩⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rcases lt_or_ge k p with hkp | hpk
  · exact hle k (Nat.one_le_iff_ne_zero.2 hk0) hkp
  · rw [TauCeti.prefixSum_of_le hpk, TauCeti.prefixSum_of_le hpk,
      TauCeti.sum_decSort, TauCeti.sum_decSort, hsum]

/-- Permutohedron convex-hull characterization of majorization for antitone $y \in \mathbb{R}^p$. -/
theorem majorizedBy_iff_mem_convexHull {p : ℕ} {x y : Fin p → ℝ} (hy : Antitone y) :
    TauCeti.MajorizedBy x y ↔
      x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin p) ↦ y ∘ σ) := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff,
    TauCeti.mem_convexHull_range_comp_perm_iff hy, TauCeti.decSort_eq_self_of_antitone hy,
    TauCeti.decSort_eq_comp_sortDesc]

/-- The finset rank function of the canonical rank-$d$ uniform matroid `Matroid.unif d r` equals
$\rho_d(S) = \min(d, |S|)$. -/
theorem uniformMatroidRank_eq_min {r : ℕ} (d : ℕ) (S : Finset (Fin r)) :
    (Matroid.unif d r).finsetRk S = min d S.card :=
  (Matroid.finsetRk_unif d r S).trans (min_comm S.card d)

/-- Equivalence between the reconstruction-error formulation and the retained-energy formulation
of the Mallat--Zeitouni conjecture. -/
theorem mallat_zeitouni_conjecture_equiv :
    MallatZeitouniConjecture ↔ MallatZeitouniRetainedEnergyConjecture :=
  mallatZeitouniConjecture_iff_retainedEnergy

/-! ### Parseval norm preservation, trace bounds, and Karhunen--Loève feasibility -/

/-- An orthogonal matrix $U \in O(p)$ preserves the sum of squared coordinates:
$\sum_{i=1}^p ((U x)_i)^2 = \sum_{i=1}^p x_i^2$. -/
theorem sum_sq_mulVec_of_mem_orthogonalGroup {p : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin p) ℝ) (x : Fin p → ℝ) :
    ∑ i : Fin p, ((U *ᵥ x) i) ^ 2 = ∑ i : Fin p, (x i) ^ 2 := by
  have hnorm := (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩).norm_map (WithLp.toLp 2 x)
  have hsq : ‖Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩ (WithLp.toLp 2 x)‖ ^ 2 =
      ‖WithLp.toLp 2 x‖ ^ 2 := by rw [hnorm]
  simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    EuclideanSpace.real_norm_sq_eq] using hsq

/-- For $V \in O(p)$ and $g \in \mathbb{R}^p$, the squared projections onto the columns of $V$
sum to $\|g\|_2^2$: $\sum_{i=1}^p (v_i^\top g)^2 = \|g\|_2^2$. -/
theorem sum_sqProjVec_eq_norm_sq {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (g : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin p, sqProjVec V g i = ‖g‖ ^ 2 := by
  have hVt : Vᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ := Unitary.star_mem hV
  simpa [sqProjVec_apply, EuclideanSpace.real_norm_sq_eq] using
    sum_sq_mulVec_of_mem_orthogonalGroup hVt g.ofLp

/-- Under $g \sim N(0, \Sigma)$ with $\Sigma \succeq 0$, the expected squared Euclidean norm
is $\mathbb{E}\|g\|_2^2 = \mathrm{Tr}(\Sigma)$. -/
theorem integral_norm_sq_multivariateGaussian_zero {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) :
    ∫ g, ‖g‖ ^ 2 ∂multivariateGaussian 0 S = S.trace := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian 0 S) IsGaussian.memLp_two_id 0
  simpa [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] using h

/-- For every orthonormal basis $V \in O(p)$ and covariance matrix $\Sigma \succeq 0$,
$\mathcal{R}_d(V; \Sigma) \le \mathrm{Tr}(\Sigma)$. -/
theorem retainedEnergy_le_trace {p : ℕ} (d : ℕ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) : retainedEnergy d V S ≤ S.trace := by
  rw [retainedEnergy_def, ← integral_norm_sq_multivariateGaussian_zero hS]
  have hint_norm : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ ‖g‖ ^ 2)
      (multivariateGaussian 0 S) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 IsGaussian.memLp_two_id
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun g ↦ topEnergy_nonneg d (sqProjVec_nonneg V g))
    hint_norm (Filter.Eventually.of_forall fun g ↦ ?_)
  exact (topEnergy_le_sum d (sqProjVec_nonneg V g)).trans_eq (sum_sqProjVec_eq_norm_sq hV g)

/-- The range of $V \mapsto \mathcal{R}_d(V; \Sigma)$ over $V \in O(p)$ is bounded above
when $\Sigma \succeq 0$. -/
theorem bddAbove_range_retainedEnergy {p : ℕ} (d : ℕ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) :
    BddAbove (Set.range fun V : Matrix.orthogonalGroup (Fin p) ℝ ↦ retainedEnergy d V.1 S) :=
  ⟨S.trace, by rintro _ ⟨V, rfl⟩; exact retainedEnergy_le_trace d V.2 hS⟩

/-- Every orthonormal basis $V \in O(p)$ satisfies
$\mathcal{R}_d(V; \Sigma) \le \mathrm{OPT}_d(\Sigma)$ for $\Sigma \succeq 0$. -/
theorem retainedEnergy_le_optRetainedEnergy {p : ℕ} (d : ℕ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) : retainedEnergy d V S ≤ optRetainedEnergy d S := by
  rw [optRetainedEnergy_def]
  exact le_ciSup (bddAbove_range_retainedEnergy d hS) ⟨V, hV⟩

/-- The optimal nonlinear retained energy satisfies $\mathrm{OPT}_d(\Sigma) \le \mathrm{Tr}(\Sigma)$
for $\Sigma \succeq 0$. -/
theorem optRetainedEnergy_le_trace {p : ℕ} (d : ℕ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) : optRetainedEnergy d S ≤ S.trace := by
  rw [optRetainedEnergy_def]
  exact ciSup_le fun V ↦ retainedEnergy_le_trace d V.2 hS

private noncomputable def klEigenbasisMatrix {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsHermitian) : Matrix (Fin p) (Fin p) ℝ :=
  (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.toMatrix
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p))).toBasis

private theorem klEigenbasisMatrix_mem_orthogonalGroup {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsHermitian) : klEigenbasisMatrix hS ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
  (EuclideanSpace.basisFun (Fin p) ℝ).toMatrix_orthonormalBasis_mem_unitary
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p)))

private theorem transpose_klEigenbasisMatrix_mul_mul {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsHermitian) :
    (klEigenbasisMatrix hS)ᵀ * S * klEigenbasisMatrix hS =
      Matrix.diagonal (sortedEigenvalues S) := by
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  set hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p)
  set b := hT.eigenvectorBasis hn
  ext i j
  have hV (k l : Fin p) : klEigenbasisMatrix hS k l = (b l).ofLp k := by
    simp [klEigenbasisMatrix, b, Module.Basis.toMatrix_apply]
  have hSb (l : Fin p) : S *ᵥ (b l).ofLp = sortedEigenvalues S l • (b l).ofLp := by
    have hev : (S.toEuclideanLin (b l)).ofLp = (hT.eigenvalues hn l • b l).ofLp :=
      congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn l)
    rw [← congrFun (sortedEigenvalues_eq_eigenvalues hS) l] at hev
    exact hev
  have hmul : (S * klEigenbasisMatrix hS) =
      Matrix.of fun k l ↦ sortedEigenvalues S l * (b l).ofLp k := by
    ext k l
    have hcol : (S *ᵥ (b l).ofLp) k = ∑ m, S k m * (b l).ofLp m := by
      simp [mulVec, dotProduct]
    simp only [Matrix.mul_apply, hV, ← hcol, hSb l, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [Matrix.mul_assoc, hmul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hV, Matrix.of_apply]
  have hinner : ∑ k : Fin p, (b i).ofLp k * (sortedEigenvalues S j * (b j).ofLp k) =
      sortedEigenvalues S j * ⟪b i, b j⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sum]
    refine sum_congr rfl fun k _ ↦ by ring
  rw [hinner, orthonormal_iff_ite.1 b.orthonormal i j]
  by_cases hij : i = j <;> simp [hij, Matrix.diagonal]

/-- **Karhunen--Loève eigenbasis realization**: for every positive-semidefinite covariance matrix
$\Sigma \succeq 0$, there exists an orthonormal eigenbasis $V_{\mathrm{KL}} \in O(p)$ whose
retained energy equals $\mathrm{KL}_d(\Sigma)$. -/
theorem exists_orthogonalGroup_retainedEnergy_eq_klRetainedEnergy {p : ℕ} (d : ℕ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∃ V ∈ Matrix.orthogonalGroup (Fin p) ℝ, retainedEnergy d V S = klRetainedEnergy d S := by
  set V := klEigenbasisMatrix hS.isHermitian
  refine ⟨V, klEigenbasisMatrix_mem_orthogonalGroup hS.isHermitian, ?_⟩
  set lam := sortedEigenvalues S
  set D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun i ↦ √(lam i)
  have hDsq : D * (1 : Matrix (Fin p) (Fin p) ℝ) * Dᵀ = Matrix.diagonal lam := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (sortedEigenvalues_nonneg hS i)
  have hmapV : (multivariateGaussian 0 S).map Vᵀ.toEuclideanLin =
      multivariateGaussian 0 (Matrix.diagonal lam) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p)) hS Vᵀ 0
    simp only [add_zero, map_zero, Matrix.transpose_transpose] at h
    rw [h, transpose_klEigenbasisMatrix_mul_mul hS.isHermitian]
  have hmapD : (Analysis.stdGaussianPiMeasure p).map (D.toEuclideanLin ∘ WithLp.toLp 2) =
      multivariateGaussian 0 (Matrix.diagonal lam) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p)) Matrix.PosSemidef.one D 0
    simp only [map_zero, add_zero, hDsq] at h
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    simpa [Analysis.stdGaussianPiMeasure_def] using h
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦
      topEnergy d (fun i ↦ (x.ofLp i) ^ 2)) := by
    have hsq1_apply (x : EuclideanSpace ℝ (Fin p)) :
        (fun i : Fin p ↦ (x.ofLp i) ^ 2) = sqProjVec 1 x := by
      ext i
      simp [sqProjVec_apply]
    simp_rw [hsq1_apply]
    exact (continuous_topEnergy d).comp (continuous_sqProjVec 1)
  have hlhs : retainedEnergy d V S =
      ∫ x, topEnergy d (fun i ↦ (x.ofLp i) ^ 2)
        ∂multivariateGaussian 0 (Matrix.diagonal lam) := by
    rw [← hmapV, integral_map (by fun_prop) hf_cont.aestronglyMeasurable, retainedEnergy_def]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [Matrix.toLpLin_apply]
    rw [sqProjVec_def]
  have hrhs : klRetainedEnergy d S =
      ∫ x, topEnergy d (fun i ↦ (x.ofLp i) ^ 2)
        ∂multivariateGaussian 0 (Matrix.diagonal lam) := by
    rw [← hmapD, integral_map (by fun_prop) hf_cont.aestronglyMeasurable,
      klRetainedEnergy_def, klRetainedEnergyVec_def]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1
    ext i
    simp [D, lam, toLpLin_apply, mulVec_diagonal, mul_pow,
      Real.sq_sqrt (sortedEigenvalues_nonneg hS i)]
  exact hlhs.trans hrhs.symm

/-- **Karhunen--Loève feasibility**: for every positive-semidefinite covariance matrix
$\Sigma \succeq 0$, $\mathrm{KL}_d(\Sigma) \le \mathrm{OPT}_d(\Sigma)$. -/
theorem klRetainedEnergy_le_optRetainedEnergy {p : ℕ} (d : ℕ) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) : klRetainedEnergy d S ≤ optRetainedEnergy d S := by
  obtain ⟨V, hV, hVeq⟩ := exists_orthogonalGroup_retainedEnergy_eq_klRetainedEnergy d hS
  rw [← hVeq]
  exact retainedEnergy_le_optRetainedEnergy d hV hS

/-! ### Low-rank equality ($r \le d$) -/

private theorem card_filter_val_lt {p d : ℕ} (hd : d ≤ p) :
    #{j : Fin p | j.val < d} = d := by
  have hmap : (univ.filter fun j : Fin p ↦ j.val < d) =
      (univ : Finset (Fin d)).map (Fin.castLEEmb hd) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hmap, card_map, card_fin]

/-- When $r = \mathrm{rank}(\Sigma) \le d$, the Karhunen--Loève basis retains all nonzero
coordinates, so $\mathrm{KL}_d(\Sigma) = \mathrm{Tr}(\Sigma)$. -/
theorem klRetainedEnergy_eq_trace_of_rank_le {p d : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hr : S.rank ≤ d) :
    klRetainedEnergy d S = S.trace := by
  rw [klRetainedEnergy_def, klRetainedEnergyVec_def,
    ← sum_sortedEigenvalues_eq_trace hS.isHermitian,
    ← integral_sum_mul_sq_stdGaussianPiMeasure (sortedEigenvalues S)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  set a : Fin p → ℝ := fun i ↦ sortedEigenvalues S i * z i ^ 2
  have ha_nn (i : Fin p) : 0 ≤ a i := mul_nonneg (sortedEigenvalues_nonneg hS i) (sq_nonneg _)
  have ha_zero (i : Fin p) (hi : d ≤ i.val) : a i = 0 := by
    have h0 : sortedEigenvalues S i = 0 :=
      (sortedEigenvalues_eq_zero_iff_rank_le_val hS i).2 (hr.trans hi)
    simp [a, h0]
  rcases le_total d p with hdp | hpd
  · refine le_antisymm (topEnergy_le_sum d ha_nn) ?_
    set T : Finset (Fin p) := univ.filter fun i : Fin p ↦ i.val < d
    have hTsum : ∑ i : Fin p, a i = ∑ i ∈ T, a i := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin p ↦ i.val < d) a]
      have htail : ∑ i : Fin p with ¬ i.val < d, a i = 0 :=
        sum_eq_zero fun i hi ↦ ha_zero i (not_lt.1 (mem_filter.1 hi).2)
      rw [htail, add_zero]
    rw [hTsum]
    exact sum_finset_le_topEnergy a T (card_filter_val_lt hdp)
  · exact topEnergy_of_le hpd a

/-- When $r = \mathrm{rank}(\Sigma) \le d$,
$\mathrm{OPT}_d(\Sigma) = \mathrm{Tr}(\Sigma)$. -/
theorem optRetainedEnergy_eq_trace_of_rank_le {p d : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hr : S.rank ≤ d) :
    optRetainedEnergy d S = S.trace :=
  le_antisymm (optRetainedEnergy_le_trace d hS)
    ((klRetainedEnergy_eq_trace_of_rank_le hS hr).symm.trans_le
      (klRetainedEnergy_le_optRetainedEnergy d hS))

/-- When $r = \mathrm{rank}(\Sigma) \le d$,
$\mathrm{OPT}_d(\Sigma) = \mathrm{KL}_d(\Sigma)$. -/
theorem optRetainedEnergy_eq_klRetainedEnergy_of_rank_le {p d : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hr : S.rank ≤ d) :
    optRetainedEnergy d S = klRetainedEnergy d S := by
  rw [optRetainedEnergy_eq_trace_of_rank_le hS hr, klRetainedEnergy_eq_trace_of_rank_le hS hr]

end Papers.arxiv_2607_15035

end
