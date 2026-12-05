module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Farnia, Mohammad Jalali, Azim
   Ospanov, "Exposing Diversity Bias in Deep Generative Models: Statistical Origins and
   Correction of Diversity Error", arXiv:2602.14682 (v1), https://arxiv.org/abs/2602.14682v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2602_14682.AudenaertContinuity
public import Papers.arxiv_2602_14682.Preliminaries
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.McDiarmid.Basic

/-!
# Finite-Sample Concentration of the Logarithmic and Multiplicative Vendi Scores

This module formalizes Appendix A.2 (`prop:vendi_concentration_single_eval_app`) of Farnia,
Jalali, and Ospanov (`arXiv:2602.14682v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Scaling of the Hermitian trace norm under nonnegative scalars, rank bounds for empirical
   kernel covariance operators, and the sharp trace-norm bound $\|uu^\top - vv^\top\|_1 \le 2$
   for unit vectors $u, v \in \mathbb{R}^d$.
2. The bounded-differences sensitivity bound
   $|\mathsf{Ent}_m(x^{(j \leftarrow b)}) - \mathsf{Ent}_m(x)| \le c_m$ for $m \ge 2$ via
   Audenaert's von Neumann entropy continuity theorem.
3. Sub-Gaussian MGF concentration via McDiarmid's inequality and Proposition 2
   (`vendi_concentration_single_eval`) for both $\mathsf{Ent}_m$ and $\mathsf{Vendi}_m$.
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_14682

/-! ### Trace-norm scaling, rank bounds, and rank-one difference bound -/

private lemma sum_abs_eigenvalues_eq_hermitianTraceNorm {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) :
    ∑ k : N, |hA.eigenvalues k| = hermitianTraceNorm hA := by
  let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card N))
  rw [hermitianTraceNorm_apply]
  symm
  refine Fintype.sum_equiv e (fun i ↦ |hA.eigenvalues₀ i|) (fun k ↦ |hA.eigenvalues k|) fun i ↦ ?_
  rw [hA.eigenvalues_apply_equivOfCardEq i]

private lemma trace_eq_sum_inner_eigenvectorBasis {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) (B : Matrix N N ℝ) :
    B.trace = ∑ i : N, ⟪hA.eigenvectorBasis i, B.toEuclideanLin (hA.eigenvectorBasis i)⟫ := by
  rw [← Matrix.trace_toLin_eq B (EuclideanSpace.basisFun N ℝ).toBasis]
  exact LinearMap.trace_eq_sum_inner B.toEuclideanLin hA.eigenvectorBasis

/-- Nonnegative homogeneity $\|c A\|_1 = c \|A\|_1$ of the Hermitian trace norm. -/
theorem hermitianTraceNorm_smul {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    hermitianTraceNorm (hA.smul (star_trivial c)) = c * hermitianTraceNorm hA := by
  let b := hA.eigenvectorBasis
  have heig : ∀ i : N, (c • A).toEuclideanLin (b i) = (c * hA.eigenvalues i) • b i := fun i ↦ by
    dsimp [b]
    rw [map_smul, LinearMap.smul_apply, hA.toEuclideanLin_eigenvectorBasis i, smul_smul]
    simp
  have hcfc : ∀ i : N,
      (cfc (fun x : ℝ ↦ |x|) (c • A)).toEuclideanLin (b i) =
        (|c * hA.eigenvalues i|) • b i := fun i ↦
    (hA.smul (star_trivial c)).toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun x : ℝ ↦ |x|) (heig i)
  have htr_lhs :
      (cfc (fun x : ℝ ↦ |x|) (c • A)).trace = hermitianTraceNorm (hA.smul (star_trivial c)) := by
    have htr := (hA.smul (star_trivial c)).trace_cfc (fun x : ℝ ↦ |x|)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [htr, sum_abs_eigenvalues_eq_hermitianTraceNorm (hA.smul (star_trivial c))]
  have htr_rhs :
      (cfc (fun x : ℝ ↦ |x|) (c • A)).trace = c * hermitianTraceNorm hA := by
    rw [trace_eq_sum_inner_eigenvectorBasis hA]
    dsimp [b] at hcfc
    have hinner : ∀ i : N, ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis i⟫ = 1 := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
    simp_rw [hcfc, inner_smul_right, hinner, mul_one,
      abs_mul, abs_of_nonneg hc, ← Finset.mul_sum,
      sum_abs_eigenvalues_eq_hermitianTraceNorm hA]
  exact htr_lhs.symm.trans htr_rhs

/-- The empirical kernel covariance matrix has rank at most the sample size `m`. -/
theorem rank_empiricalKernelCovariance_le {X : Type*} {d m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin m → X) :
    (empiricalKernelCovariance φ x).rank ≤ m := by
  rw [empiricalKernelCovariance_def]
  have hsmul : (((m : ℝ)⁻¹) • ((featureMatrix φ x)ᵀ * featureMatrix φ x)).rank ≤
      ((featureMatrix φ x)ᵀ * featureMatrix φ x).rank := by
    rw [Matrix.rank, Matrix.rank]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨((m : ℝ)⁻¹) • v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.smul_mulVec]
  calc
    (((m : ℝ)⁻¹) • ((featureMatrix φ x)ᵀ * featureMatrix φ x)).rank ≤
        ((featureMatrix φ x)ᵀ * featureMatrix φ x).rank := hsmul
    _ ≤ (featureMatrix φ x)ᵀ.rank :=
        Matrix.rank_mul_le_left (featureMatrix φ x)ᵀ (featureMatrix φ x)
    _ ≤ m := Matrix.rank_le_width (featureMatrix φ x)ᵀ

/-- For any real vector `u`, the outer product `Matrix.vecMulVec u u` is Hermitian. -/
theorem isHermitian_vecMulVec_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma trace_vecMulVec_mul_vecMulVec {d : ℕ}
    (a b c e : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec a b * Matrix.vecMulVec c e).trace = ⟪b, c⟫ * ⟪a, e⟫ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  calc
    ∑ i : Fin d, ∑ k : Fin d, a i * b k * (c k * e i) =
        ∑ i : Fin d, (∑ k : Fin d, b k * c k) * (a i * e i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : Fin d, b k * c k) * ∑ i : Fin d, a i * e i := by
      rw [← Finset.mul_sum]
    _ = (∑ k : Fin d, c k * b k) * ∑ i : Fin d, e i * a i := by
      simp_rw [mul_comm (b _) (c _), mul_comm (a _) (e _)]

/-- **Rank-one trace-norm difference bound** (`Z-proofs.tex` lines 88–96): for unit vectors
$u, v \in \mathbb{R}^d$, $\|uu^\top - vv^\top\|_1 \le 2$. -/
theorem traceNorm_rankOne_sub_le {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    hermitianTraceNorm ((isHermitian_vecMulVec_self u).sub (isHermitian_vecMulVec_self v)) ≤ 2 := by
  set U : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec u u
  set V : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec v v
  set Δ : Matrix (Fin d) (Fin d) ℝ := U - V
  have hΔ : Δ.IsHermitian := (isHermitian_vecMulVec_self u).sub (isHermitian_vecMulVec_self v)
  have hΔ_rank : Δ.rank ≤ 2 := by
    have hnegV : -V = Matrix.vecMulVec (-v) v := by
      ext i j
      simp [V, Matrix.vecMulVec_apply]
    have hsplit : Δ = U + Matrix.vecMulVec (-v) v := by
      rw [← hnegV]
      exact sub_eq_add_neg U V
    rw [hsplit]
    calc
      (U + Matrix.vecMulVec (-v) v).rank ≤ U.rank + (Matrix.vecMulVec (-v) v).rank :=
        Matrix.rank_add_le U (Matrix.vecMulVec (-v) v)
      _ ≤ 1 + 1 := add_le_add (Matrix.rank_vecMulVec_le u u) (Matrix.rank_vecMulVec_le (-v) v)
      _ = 2 := rfl
  let S : Finset (Fin (Fintype.card (Fin d))) :=
    Finset.univ.filter fun i ↦ hΔ.eigenvalues₀ i ≠ 0
  have hS_card : S.card ≤ 2 := by
    have hcard :
        S.card = Fintype.card {i : Fin (Fintype.card (Fin d)) // hΔ.eigenvalues₀ i ≠ 0} := by
      rw [Fintype.card_subtype]
    rw [hcard, ← hΔ.rank_eq_card_non_zero_eigenvalues₀]
    exact hΔ_rank
  have hu_inner : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hv_inner : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hΔ_sq_tr : (Δ ^ 2).trace = 2 - 2 * ⟪u, v⟫ ^ 2 := by
    have hsq : Δ ^ 2 = U * U - U * V - V * U + V * V := by
      dsimp [Δ]
      rw [sq, sub_mul, mul_sub, mul_sub]
      abel
    rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      trace_vecMulVec_mul_vecMulVec u u u u, trace_vecMulVec_mul_vecMulVec u u v v,
      trace_vecMulVec_mul_vecMulVec v v u u, trace_vecMulVec_mul_vecMulVec v v v v,
      hu_inner, hv_inner, real_inner_comm v u]
    ring
  have hsum_sq : ∑ i : Fin (Fintype.card (Fin d)), (hΔ.eigenvalues₀ i) ^ 2 ≤ 2 := by
    let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    have h1 :
        ∑ i : Fin (Fintype.card (Fin d)), (hΔ.eigenvalues₀ i) ^ 2 =
          ∑ k : Fin d, (hΔ.eigenvalues k) ^ 2 := by
      refine Fintype.sum_equiv e (fun i ↦ (hΔ.eigenvalues₀ i) ^ 2)
        (fun k ↦ (hΔ.eigenvalues k) ^ 2) fun i ↦ ?_
      rw [hΔ.eigenvalues_apply_equivOfCardEq i]
    have htr2 := hΔ.trace_pow_eq_sum_eigenvalues_pow 2
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr2
    rw [h1, ← htr2, hΔ_sq_tr]
    nlinarith [sq_nonneg ⟪u, v⟫]
  have hsum_S : hermitianTraceNorm hΔ = ∑ i ∈ S, 1 * |hΔ.eigenvalues₀ i| := by
    rw [hermitianTraceNorm_apply]
    symm
    simp only [one_mul, S]
    exact Finset.sum_filter_of_ne fun i _ hne ↦ abs_ne_zero.mp hne
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ |hΔ.eigenvalues₀ i|)
  have hS_sq_le : ∑ i ∈ S, |hΔ.eigenvalues₀ i| ^ 2 ≤ 2 := by
    calc
      ∑ i ∈ S, |hΔ.eigenvalues₀ i| ^ 2 = ∑ i ∈ S, (hΔ.eigenvalues₀ i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ sq_abs (hΔ.eigenvalues₀ i)
      _ ≤ ∑ i : Fin (Fintype.card (Fin d)), (hΔ.eigenvalues₀ i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ sq_nonneg _
      _ ≤ 2 := hsum_sq
  have h1_sum : ∑ _i ∈ S, (1 : ℝ) ^ 2 ≤ 2 := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hS_card
  have hnorm_sq : (hermitianTraceNorm hΔ) ^ 2 ≤ 2 ^ 2 := by
    rw [hsum_S]
    calc
      (∑ i ∈ S, 1 * |hΔ.eigenvalues₀ i|) ^ 2 ≤
          (∑ _i ∈ S, (1 : ℝ) ^ 2) * ∑ i ∈ S, |hΔ.eigenvalues₀ i| ^ 2 := hcs
      _ ≤ 2 * 2 := mul_le_mul h1_sum hS_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_two
      _ = 2 ^ 2 := by norm_num
  have hnn : 0 ≤ hermitianTraceNorm hΔ := by
    rw [hermitianTraceNorm_apply]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

/-! ### Bounded differences of `sampleLogVendi` -/

private lemma empiricalKernelCovariance_update_sub {X : Type*} {d m : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin m → X) (j : Fin m) (b : X) :
    empiricalKernelCovariance φ (Function.update x j b) - empiricalKernelCovariance φ x =
      ((m : ℝ)⁻¹) •
        (Matrix.vecMulVec (φ b) (φ b) - Matrix.vecMulVec (φ (x j)) (φ (x j))) := by
  rw [empiricalKernelCovariance_eq_avg_vecMulVec, empiricalKernelCovariance_eq_avg_vecMulVec,
    ← smul_sub]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  have herase :
      ∑ i ∈ Finset.univ.erase j,
          Matrix.vecMulVec (φ (Function.update x j b i)) (φ (Function.update x j b i)) =
        ∑ i ∈ Finset.univ.erase j, Matrix.vecMulVec (φ (x i)) (φ (x i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase]
  abel

private lemma sampleLogVendi_bounded_differences_of_featureMap {X : Type*} {d m : ℕ}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ (Fin d)}
    (hφ : HasFeatureMap k φ) (hm : 2 ≤ m) (x : Fin m → X) (j : Fin m) (b : X) :
    |sampleLogVendi k (Function.update x j b) - sampleLogVendi k x| ≤ vendiStabilityConst m := by
  rw [sampleLogVendi_eq_empiricalKernelCovariance hφ,
    sampleLogVendi_eq_empiricalKernelCovariance hφ]
  set C' := empiricalKernelCovariance φ (Function.update x j b)
  set C := empiricalKernelCovariance φ x
  have hC' : C'.PosSemidef := empiricalKernelCovariance_posSemidef φ (Function.update x j b)
  have hC : C.PosSemidef := empiricalKernelCovariance_posSemidef φ x
  have hC'_tr : C'.trace = 1 := trace_empiricalKernelCovariance hk hφ (by omega) _
  have hC_tr : C.trace = 1 := trace_empiricalKernelCovariance hk hφ (by omega) _
  have hrank : C'.rank + C.rank ≤ 2 * m := by
    have hr1 : C'.rank ≤ m := rank_empiricalKernelCovariance_le φ (Function.update x j b)
    have hr2 : C.rank ≤ m := rank_empiricalKernelCovariance_le φ x
    omega
  set Δ0 : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.vecMulVec (φ b) (φ b) - Matrix.vecMulVec (φ (x j)) (φ (x j))
  have hΔ0 : Δ0.IsHermitian :=
    (isHermitian_vecMulVec_self (φ b)).sub (isHermitian_vecMulVec_self (φ (x j)))
  have hdiff_eq : C' - C = ((m : ℝ)⁻¹) • Δ0 :=
    empiricalKernelCovariance_update_sub φ x j b
  have htr_diff : hermitianTraceNorm (hC'.1.sub hC.1) ≤ 2 * (m : ℝ)⁻¹ := by
    have hproof_eq : hermitianTraceNorm (hC'.1.sub hC.1) =
        hermitianTraceNorm (hΔ0.smul (star_trivial ((m : ℝ)⁻¹))) := by
      congr!
    rw [hproof_eq, hermitianTraceNorm_smul hΔ0 (inv_nonneg.mpr (Nat.cast_nonneg m)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (traceNorm_rankOne_sub_le (norm_feature_eq_one hk hφ b) (norm_feature_eq_one hk hφ (x j)))
      (inv_nonneg.mpr (Nat.cast_nonneg m))
  have hT_norm : (1 / 2 : ℝ) * hermitianTraceNorm (hC'.1.sub hC.1) ≤ 1 / (m : ℝ) := by
    linarith [show (1 / (m : ℝ)) = (m : ℝ)⁻¹ by exact one_div (m : ℝ)]
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hT_le : 1 / (m : ℝ) ≤ 1 - 1 / ((2 * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hpos2m : (0 : ℝ) < 2 * (m : ℝ) := by linarith
    have hdiff_nn : 0 ≤ (1 - 1 / (2 * (m : ℝ))) - 1 / (m : ℝ) := by
      have : (1 - 1 / (2 * (m : ℝ))) - 1 / (m : ℝ) = (2 * (m : ℝ) - 3) / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']
        ring
      rw [this]
      exact div_nonneg (by linarith) hpos2m.le
    linarith
  have haud := audenaert_vonNeumannEntropy_continuity (by omega : 2 ≤ 2 * m)
    hC' hC hC'_tr hC_tr hrank hT_norm hT_le
  simpa [vendiStabilityConst_apply, Nat.cast_mul, Nat.cast_ofNat] using haud

/-- **Bounded differences of `sampleLogVendi`** (`Z-proofs.tex` lines 69–124): for any normalized
positive semidefinite kernel `k` (including infinite-dimensional RKHS kernels), replacing any
single sample coordinate changes `sampleLogVendi k x` by at most `vendiStabilityConst m`. -/
theorem sampleLogVendi_bounded_differences {X : Type*} {m : ℕ} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hm : 2 ≤ m) (x : Fin m → X) (j : Fin m) (b : X) :
    |sampleLogVendi k (Function.update x j b) - sampleLogVendi k x| ≤ vendiStabilityConst m := by
  let z : Fin (m + 1) → X := Fin.snoc x b
  let kz : Fin (m + 1) → Fin (m + 1) → ℝ := fun p q ↦ k (z p) (z q)
  have hkz : IsNormalizedPDKernel kz := hk.comp z
  have hφz : HasFeatureMap kz (gramSqrtFeature (sampleGramMatrix k z)) :=
    hasFeatureMap_gramSqrtFeature (sampleGramMatrix_posSemidef hk z)
  have hx_eq : sampleLogVendi kz Fin.castSucc = sampleLogVendi k x := by
    have hmat : normalizedKernelMatrix kz Fin.castSucc = normalizedKernelMatrix k x := by
      ext p q
      simp [kz, z]
    rw [sampleLogVendi_def, sampleLogVendi_def, hmat]
  have hupd_eq : sampleLogVendi kz (Function.update Fin.castSucc j (Fin.last m)) =
      sampleLogVendi k (Function.update x j b) := by
    have hz_upd : ∀ p : Fin m,
        z (Function.update Fin.castSucc j (Fin.last m) p) = Function.update x j b p := fun p ↦ by
      by_cases hpj : p = j
      · subst hpj; simp [z]
      · simp [hpj, z]
    have hmat : normalizedKernelMatrix kz (Function.update Fin.castSucc j (Fin.last m)) =
        normalizedKernelMatrix k (Function.update x j b) := by
      ext p q
      simp [kz, hz_upd]
    rw [sampleLogVendi_def, sampleLogVendi_def, hmat]
  rw [← hupd_eq, ← hx_eq]
  exact sampleLogVendi_bounded_differences_of_featureMap hkz hφz hm Fin.castSucc j (Fin.last m)

/-! ### Proposition 2: Single-evaluation concentration of log-Vendi and Vendi scores -/

/-- The deviation radius $c_m \sqrt{\frac{m}{2}\log(2/\delta)}$ in Proposition 2 of
`arXiv:2602.14682v1`. -/
def vendiDevRadius (m : ℕ) (delta : ℝ) : ℝ :=
  vendiStabilityConst m * Real.sqrt (((m : ℝ) / 2) * Real.log (2 / delta))

/-- Definitional unfolding of `vendiDevRadius`. -/
theorem vendiDevRadius_def :
    vendiDevRadius = fun (m : ℕ) (delta : ℝ) ↦
      vendiStabilityConst m * Real.sqrt (((m : ℝ) / 2) * Real.log (2 / delta)) := by
  funext m delta
  rw [vendiDevRadius]

/-- Pointwise evaluation of `vendiDevRadius`. -/
@[simp]
theorem vendiDevRadius_apply (m : ℕ) (delta : ℝ) :
    vendiDevRadius m delta =
      vendiStabilityConst m * Real.sqrt (((m : ℝ) / 2) * Real.log (2 / delta)) := by
  rw [vendiDevRadius]

/-- The simplified deviation radius $t_\delta = \sqrt{\frac{2 \log^2(em) \log(2/\delta)}{m}}$
(repaired with factor $2$ matching $c_m \le 2\log(em)/m$). -/
def vendiSimplifiedRadius (m : ℕ) (delta : ℝ) : ℝ :=
  Real.sqrt (2 * (Real.log (Real.exp 1 * (m : ℝ))) ^ 2 * Real.log (2 / delta) / (m : ℝ))

/-- Definitional unfolding of `vendiSimplifiedRadius`. -/
theorem vendiSimplifiedRadius_def :
    vendiSimplifiedRadius = fun (m : ℕ) (delta : ℝ) ↦
      Real.sqrt (2 * (Real.log (Real.exp 1 * (m : ℝ))) ^ 2 * Real.log (2 / delta) / (m : ℝ)) := by
  funext m delta
  rw [vendiSimplifiedRadius]

/-- Pointwise evaluation of `vendiSimplifiedRadius`. -/
@[simp]
theorem vendiSimplifiedRadius_apply (m : ℕ) (delta : ℝ) :
    vendiSimplifiedRadius m delta =
      Real.sqrt (2 * (Real.log (Real.exp 1 * (m : ℝ))) ^ 2 * Real.log (2 / delta) / (m : ℝ)) := by
  rw [vendiSimplifiedRadius]

/-- Upper bound `vendiDevRadius m delta ≤ vendiSimplifiedRadius m delta` for `m ≥ 2` and
`δ ∈ (0, 1)`. -/
theorem vendiDevRadius_le_vendiSimplifiedRadius {m : ℕ} (hm : 2 ≤ m)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    vendiDevRadius m delta ≤ vendiSimplifiedRadius m delta := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 * (m : ℝ) := by
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (m : ℝ)) := Real.log_nonneg hexp_ge1
  have hlog2d_pos : 0 < Real.log (2 / delta) :=
    Real.log_pos ((one_lt_div hdelta0).mpr (by linarith))
  have hrad_nn : 0 ≤ ((m : ℝ) / 2) * Real.log (2 / delta) :=
    mul_nonneg (div_nonneg hm_pos.le zero_le_two) hlog2d_pos.le
  set A : ℝ := 2 * Real.log (Real.exp 1 * (m : ℝ)) / (m : ℝ)
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    positivity
  have h1 : vendiDevRadius m delta ≤ A * Real.sqrt (((m : ℝ) / 2) * Real.log (2 / delta)) := by
    rw [vendiDevRadius_apply]
    exact mul_le_mul_of_nonneg_right (vendiStabilityConst_le hm) (Real.sqrt_nonneg _)
  have h2 : A * Real.sqrt (((m : ℝ) / 2) * Real.log (2 / delta)) =
      vendiSimplifiedRadius m delta := by
    rw [← Real.sqrt_sq hA_nn, ← Real.sqrt_mul' _ hrad_nn, vendiSimplifiedRadius_apply]
    congr 1
    dsimp [A]
    field_simp [hm_pos.ne']
  exact h1.trans_eq h2

private lemma measurable_sampleLogVendi {X : Type*} [MeasurableSpace X] {m : ℕ}
    {k : X → X → ℝ} (hmeas : Measurable (Function.uncurry k)) :
    Measurable (fun x : Fin m → X ↦ sampleLogVendi k x) := by
  have hmat : Measurable (fun x : Fin m → X ↦ normalizedKernelMatrix k x) := by
    change Measurable (fun x : Fin m → X ↦ fun i j ↦ normalizedKernelMatrix k x i j)
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    have hkij : Measurable (fun x : Fin m → X ↦ k (x i) (x j)) := by
      change Measurable ((Function.uncurry k) ∘ fun x : Fin m → X ↦ (x i, x j))
      exact hmeas.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    simp_rw [normalizedKernelMatrix_apply]
    exact measurable_const.mul hkij
  have hent : Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.vonNeumannEntropy) := by
    have hcfc : Measurable (cfc Real.negMulLog :
        Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) :=
      TauCeti.measurable_matrix_cfc Real.continuous_negMulLog
    have htr : Measurable (fun B : Matrix (Fin m) (Fin m) ℝ ↦ B.trace) := by
      change Measurable (fun B : Matrix (Fin m) (Fin m) ℝ ↦ ∑ i : Fin m, B i i)
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact (measurable_pi_apply i).comp (measurable_pi_apply i)
    simp_rw [Matrix.vonNeumannEntropy_def]
    exact htr.comp hcfc
  simp_rw [sampleLogVendi_def]
  exact hent.comp hmat

/-- Sub-Gaussian moment generating function bound for the centered log-Vendi estimator under
i.i.d. sampling (`Z-proofs.tex` lines 126–135), valid for any normalized jointly measurable
positive semidefinite kernel `k` (including infinite-dimensional RKHS kernels). -/
theorem hasSubgaussianMGF_sampleLogVendi {X : Type*} [MeasurableSpace X] {m : ℕ}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    (hmeas : Measurable (Function.uncurry k)) (hm : 2 ≤ m)
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] :
    ProbabilityTheory.HasSubgaussianMGF
      (fun x : Fin m → X ↦
        sampleLogVendi k x - ∫ y, sampleLogVendi k y ∂(MeasureTheory.Measure.pi fun _ : Fin m ↦ μ))
      ((m : ℝ≥0) * ((vendiStabilityConst m).toNNReal / 2) ^ 2)
      (MeasureTheory.Measure.pi fun _ : Fin m ↦ μ) :=
  TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin (fun _ : Fin m ↦ μ)
    (fun x : Fin m → X ↦ sampleLogVendi k x) (measurable_sampleLogVendi hmeas)
    (vendiStabilityConst m) (sampleLogVendi_bounded_differences hk hm)

private lemma vendiStabilityConst_pos {m : ℕ} (hm : 2 ≤ m) : 0 < vendiStabilityConst m := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlog : 0 < Real.log (2 * (m : ℝ) - 1) := Real.log_pos (by linarith)
  have hterm1 : 0 < (1 / (m : ℝ)) * Real.log (2 * (m : ℝ) - 1) :=
    mul_pos (one_div_pos.mpr hm_pos) hlog
  have hterm2 : 0 ≤ binaryEntropy (1 / (m : ℝ)) :=
    binaryEntropy_nonneg ⟨(one_div_pos.mpr hm_pos).le,
      (one_div_le_one_div_of_le (by norm_num) hm_real).trans (by norm_num)⟩
  rw [vendiStabilityConst_apply]
  linarith

/-- **Proposition 2 (`prop:vendi_concentration_single_eval_app`, `arXiv:2602.14682v1`)**:
for any normalized jointly measurable positive semidefinite kernel $k$ (including
infinite-dimensional RKHS kernels such as the Gaussian RBF kernel), sample size $m \ge 2$, and
confidence parameter $\delta \in (0, 1)$, the single-sample log-Vendi estimator $\mathsf{Ent}_m$
satisfies
$$\mathbb{P}\!\left(|\mathsf{Ent}_m - \mathbb{E}[\mathsf{Ent}_m]| \ge
c_m \sqrt{\tfrac{m}{2}\log(2/\delta)}\right) \le \delta,$$
and with probability at least $1 - \delta$ the multiplicative Vendi score satisfies
$$e^{\mathbb{E}[\mathsf{Ent}_m] - t_\delta} \le \mathsf{Vendi}_m \le
e^{\mathbb{E}[\mathsf{Ent}_m] + t_\delta}$$
with $t_\delta = \sqrt{2 \log^2(em) \log(2/\delta) / m}$. -/
theorem vendi_concentration_single_eval {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    {m : ℕ} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    (hmeas : Measurable (Function.uncurry k)) (hm : 2 ≤ m)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    let π := MeasureTheory.Measure.pi (fun _ : Fin m ↦ μ)
    let meanEnt := ∫ y, sampleLogVendi k y ∂π
    π.real {x | vendiDevRadius m delta ≤ |sampleLogVendi k x - meanEnt|} ≤ delta ∧
      (∀ x : Fin m → X, |sampleLogVendi k x - meanEnt| ≤ vendiDevRadius m delta →
        Real.exp (meanEnt - vendiSimplifiedRadius m delta) ≤ sampleVendi k x ∧
          sampleVendi k x ≤ Real.exp (meanEnt + vendiSimplifiedRadius m delta)) ∧
      1 - delta ≤ π.real {x |
        Real.exp (meanEnt - vendiSimplifiedRadius m delta) ≤ sampleVendi k x ∧
          sampleVendi k x ≤ Real.exp (meanEnt + vendiSimplifiedRadius m delta)} := by
  intro π meanEnt
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hcm_pos : 0 < vendiStabilityConst m := vendiStabilityConst_pos hm
  have h2d_gt1 : 1 < 2 / delta := (one_lt_div hdelta0).mpr (by linarith)
  have hlog2d_pos : 0 < Real.log (2 / delta) := Real.log_pos h2d_gt1
  have hrad_nn : 0 ≤ ((m : ℝ) / 2) * Real.log (2 / delta) := by positivity
  have hε_nn : 0 ≤ vendiDevRadius m delta := by
    rw [vendiDevRadius_apply]
    exact mul_nonneg hcm_pos.le (Real.sqrt_nonneg _)
  set c : ℝ≥0 := (m : ℝ≥0) * ((vendiStabilityConst m).toNNReal / 2) ^ 2
  have hmgf := hasSubgaussianMGF_sampleLogVendi hk hmeas hm μ
  change ProbabilityTheory.HasSubgaussianMGF
    (fun x : Fin m → X ↦ sampleLogVendi k x - meanEnt) c π at hmgf
  have hexp_eq :
      Real.exp (-(vendiDevRadius m delta) ^ 2 / (2 * (c : ℝ))) = delta / 2 := by
    have hc_coe : (c : ℝ) = (m : ℝ) * (vendiStabilityConst m / 2) ^ 2 := by
      dsimp [c]
      simp only [NNReal.coe_natCast, max_eq_left hcm_pos.le]
    have hε_sq :
        (vendiDevRadius m delta) ^ 2 =
          (vendiStabilityConst m) ^ 2 * (((m : ℝ) / 2) * Real.log (2 / delta)) := by
      rw [vendiDevRadius_apply, mul_pow, Real.sq_sqrt hrad_nn]
    have hquot :
        -(vendiDevRadius m delta) ^ 2 / (2 * (c : ℝ)) = -Real.log (2 / delta) := by
      rw [hε_sq, hc_coe]
      field_simp [hm_pos.ne', hcm_pos.ne']
    rw [hquot, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 / delta)]
    field_simp [hdelta0.ne']
  have hupper :
      π.real {x | vendiDevRadius m delta ≤ sampleLogVendi k x - meanEnt} ≤ delta / 2 :=
    (hmgf.measure_ge_le hε_nn).trans_eq hexp_eq
  have hlower :
      π.real {x | vendiDevRadius m delta ≤ -(sampleLogVendi k x - meanEnt)} ≤ delta / 2 := by
    have h := hmgf.neg.measure_ge_le hε_nn
    rw [← hexp_eq]
    simpa [Pi.neg_apply] using h
  have htail : π.real {x | vendiDevRadius m delta ≤ |sampleLogVendi k x - meanEnt|} ≤ delta := by
    have hsub :
        {x : Fin m → X | vendiDevRadius m delta ≤ |sampleLogVendi k x - meanEnt|} ⊆
          {x | vendiDevRadius m delta ≤ sampleLogVendi k x - meanEnt} ∪
            {x | vendiDevRadius m delta ≤ -(sampleLogVendi k x - meanEnt)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
      exact le_abs.mp hx
    calc
      π.real {x | vendiDevRadius m delta ≤ |sampleLogVendi k x - meanEnt|} ≤
          π.real ({x | vendiDevRadius m delta ≤ sampleLogVendi k x - meanEnt} ∪
            {x | vendiDevRadius m delta ≤ -(sampleLogVendi k x - meanEnt)}) :=
        MeasureTheory.measureReal_mono hsub
      _ ≤ π.real {x | vendiDevRadius m delta ≤ sampleLogVendi k x - meanEnt} +
            π.real {x | vendiDevRadius m delta ≤ -(sampleLogVendi k x - meanEnt)} :=
        MeasureTheory.measureReal_union_le _ _
      _ ≤ delta / 2 + delta / 2 := add_le_add hupper hlower
      _ = delta := add_halves delta
  have hmult : ∀ x : Fin m → X, |sampleLogVendi k x - meanEnt| ≤ vendiDevRadius m delta →
      Real.exp (meanEnt - vendiSimplifiedRadius m delta) ≤ sampleVendi k x ∧
        sampleVendi k x ≤ Real.exp (meanEnt + vendiSimplifiedRadius m delta) := by
    intro x hx
    have hx' : |sampleLogVendi k x - meanEnt| ≤ vendiSimplifiedRadius m delta :=
      hx.trans (vendiDevRadius_le_vendiSimplifiedRadius hm hdelta0 hdelta1)
    have hbounds := abs_sub_le_iff.mp hx'
    rw [sampleVendi_def]
    exact ⟨Real.exp_le_exp.mpr (by linarith [hbounds.2]),
      Real.exp_le_exp.mpr (by linarith [hbounds.1])⟩
  refine ⟨htail, hmult, ?_⟩
  let bad : Set (Fin m → X) := {x | vendiDevRadius m delta ≤ |sampleLogVendi k x - meanEnt|}
  have hbad_meas : MeasurableSet bad :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_sampleLogVendi hmeas).sub_const meanEnt))
  have hcompl_prob : π.real badᶜ = 1 - π.real bad := by
    have hunion : (π (bad ∪ badᶜ)).toReal = π.real bad + π.real badᶜ := by
      rw [MeasureTheory.measure_union disjoint_compl_right hbad_meas.compl,
        ENNReal.toReal_add (MeasureTheory.measure_ne_top π bad)
          (MeasureTheory.measure_ne_top π badᶜ)]
      rfl
    rw [Set.union_compl_self, MeasureTheory.measure_univ, ENNReal.toReal_one] at hunion
    linarith
  have hcompl_sub : badᶜ ⊆ {x |
      Real.exp (meanEnt - vendiSimplifiedRadius m delta) ≤ sampleVendi k x ∧
        sampleVendi k x ≤ Real.exp (meanEnt + vendiSimplifiedRadius m delta)} := by
    intro x hx
    have hlt : |sampleLogVendi k x - meanEnt| < vendiDevRadius m delta :=
      not_le.mp hx
    exact hmult x hlt.le
  calc 1 - delta ≤ 1 - π.real bad := by linarith [htail]
    _ = π.real badᶜ := hcompl_prob.symm
    _ ≤ π.real {x |
          Real.exp (meanEnt - vendiSimplifiedRadius m delta) ≤ sampleVendi k x ∧
            sampleVendi k x ≤ Real.exp (meanEnt + vendiSimplifiedRadius m delta)} :=
      MeasureTheory.measureReal_mono hcompl_sub

/-- Specialization of Proposition 2 (`vendi_concentration_single_eval`) to the
infinite-dimensional Gaussian RBF kernel `gaussianRBFKernel σ` (`0 < σ`). -/
theorem vendi_concentration_gaussianRBFKernel {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    {m : ℕ} (hm : 2 ≤ m) {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    let π := MeasureTheory.Measure.pi (fun _ : Fin m ↦ μ)
    let meanEnt := ∫ y, sampleLogVendi (gaussianRBFKernel σ) y ∂π
    1 - delta ≤ π.real {x |
      Real.exp (meanEnt - vendiSimplifiedRadius m delta) ≤ sampleVendi (gaussianRBFKernel σ) x ∧
        sampleVendi (gaussianRBFKernel σ) x ≤
          Real.exp (meanEnt + vendiSimplifiedRadius m delta)} :=
  (vendi_concentration_single_eval (isNormalizedPDKernel_gaussianRBFKernel hσ)
    (measurable_uncurry_gaussianRBFKernel σ) hm hdelta0 hdelta1).2.2

end Papers.arxiv_2602_14682
