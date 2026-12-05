module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Sample Covariance Matrices from Large Fold Tensor Vectors: Core Definitions
Core definitions, standing assumptions, moment graphs, and canonical expectations for sample
covariance matrices formed from $k$-fold Kronecker tensor products of $n$-dimensional complex random
vectors.
## Main declarations
- `rankOneHermitian`, `trace_listProd_rankOneHermitian`: rank-one Hermitian outer
  products $v v^*$ and the closed-walk trace identity for a product of $p$ rank-one Hermitian
  matrices.
- `tensorFoldVec`, `scaledBaseVec`,
  `scaledTensorFoldVec`, `tensorSampleCov`,
  `normalizedTensorSampleCov`: $k$-fold tensor vectors, normalized vectors, raw
  and normalized sample covariance matrices, and deterministic Kronecker trace factorization
  (`trace_tensorSampleCov_pow_eq_sum`).
- `tensorESD`, `expectedTensorESD`,
  `tensorMaxEigenvalue`: empirical spectral distribution, expected intensity
  spectral distribution, largest eigenvalue, and the PSD trace-ratio bound
  (`div_re_trace_normalizedTensorSampleCov_pow_le_tensorMaxEigenvalue`).
- `absMoment`, `IsAdmissibleBaseEntry`,
  `IsUnitDiffMixedMomentZero`, `IsOffDiagMixedMomentZero`,
  `IsIIDBaseCopyFamily`, `IsAsymptoticTensorRegime`,
  `IsConvergentWeightSeq`, `normMomentSum`,
  `normMomentPoly`: standing assumptions and the norm-moment polynomial $H_n(d)$.
- `seqCard`, `sSeqFinset`, `seqDeg`,
  `SeqEquiv`, `IsCanonicalSeq`,
  `canonicalSeqFinset`, `embedSeq`,
  `canonicalizeSeq`, `IsCrossingSeq`,
  `IsNoncrossingSeq`: sequence multiplicities, canonical sequences, first-visit
  canonicalization, and non-crossing sequences.
- `downEdgeMult`, `upEdgeMult`,
  `MomentGraphEquiv`, `splitIVertexSeq`,
  `Papers.arxiv_2610_33687.glueIVerticesByPartition`, `IsBalancedMomentGraph`,
  `IsUnbalancedMomentGraph`, `reducedEdgeMult`,
  `simplifiedGraph`, `IsLeadingTreeMomentGraph`,
  `leadingCanonicalSeqFinset`: $\Delta(p; \alpha)$ moment-graph multiplicities,
  splitting/gluing operations, simplified graphs, and $\Delta_0^{(1)}(p; \alpha)$ leading trees.
- `walkEntryMoment`, `singleFactorMoment`,
  `jointWalkEntryMoment`, `crossingMomentRemainder`,
  `asymptoticMomentMainTerm`, `normalizedMomentMainTerm`:
  canonical product-space walk expectations, i.i.d. moment and second-moment expansions, and
  main-term sums.
## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 1: `\label{eq:matrix}`,
    `\label{eq-main-asymptotic}`.
  - Section 2: `\label{eq-0.3}`, `\label{lem-Bai}`.
  - Section 3: `\label{eq-moment-1}`, `\label{eq-E-factorization}`.
  - Section 5: `\label{eq-def-E'}`, `\label{eq-variance-expansion}`.
  - Section 6: `\label{eq-example-normalized-moment}`.
## Formalization notes
None.
-/

public section

open BoundedContinuousFunction Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2610_33687

/-- Rank-one Hermitian matrix $v v^*$ with $(i, j)$ entry $v_i \overline{v_j}$. -/
def rankOneHermitian {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ v i * star (v j)
theorem rankOneHermitian_def {ι : Type*} (v : ι → ℂ) :
    rankOneHermitian v = Matrix.of fun i j ↦ v i * star (v j) := by rfl
@[simp, grind =]
theorem rankOneHermitian_apply {ι : Type*} (v : ι → ℂ) (i j : ι) :
    rankOneHermitian v i j = v i * star (v j) := by rfl
@[simp]
theorem rankOneHermitian_zero {ι : Type*} :
    rankOneHermitian (0 : ι → ℂ) = 0 := by ext i j; simp
theorem rankOneHermitian_smul {ι : Type*} (c : ℂ) (v : ι → ℂ) :
    rankOneHermitian (c • v) = ((‖c‖ ^ 2 : ℝ) : ℂ) • rankOneHermitian v := by
  ext i j; simp only [rankOneHermitian_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  calc
    c * v i * (star c * star (v j)) = (c * star c) * (v i * star (v j)) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (v i * star (v j)) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
theorem isHermitian_rankOneHermitian {ι : Type*} (v : ι → ℂ) :
    (rankOneHermitian v).IsHermitian := by ext i j; simp [Matrix.conjTranspose_apply, mul_comm]
theorem posSemidef_rankOneHermitian {ι : Type*} (v : ι → ℂ) :
    (rankOneHermitian v).PosSemidef := by
  refine ⟨isHermitian_rankOneHermitian v, fun x ↦ ?_⟩
  let S : ℂ := x.sum fun i xi ↦ star xi * v i
  have hS : star S = x.sum fun j xj ↦ star (v j) * xj := by
    simp only [S, Finsupp.sum, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul', star_star, mul_comm]
  have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * rankOneHermitian v i j * xj) =
      S * star S := by
    rw [hS]; simp only [S, Finsupp.sum, rankOneHermitian_apply]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]; have hnn : 0 ≤ star (star S) * star S := star_mul_self_nonneg (star S)
  rwa [star_star] at hnn
theorem trace_rankOneHermitian {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (rankOneHermitian v).trace = ∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.diag_apply, RCLike.star_def, Complex.mul_conj']
private lemma listProd_ofFn_succ_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] :
    ∀ (q : ℕ) (A : Fin (q + 1) → Matrix ι ι R) (a b : ι),
      ((List.ofFn A).prod) a b = ∑ w : Fin q → ι, ∏ t : Fin (q + 1),
        A t ((Fin.cons a w : Fin (q + 1) → ι) t) ((Fin.snoc w b : Fin (q + 1) → ι) t)
  | 0, A, a, b => by simp [Fin.snoc]
  | q + 1, A, a, b => by
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
        ← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [listProd_ofFn_succ_apply q (fun t ↦ A t.succ) l b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fin.consEquiv_apply, ← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ (n := q + 1)]; simp
private lemma trace_listProd_ofFn {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {p : ℕ} (hp : 1 ≤ p) (A : Fin p → Matrix ι ι R) :
    ((List.ofFn A).prod).trace = ∑ j : Fin p → ι, ∏ t : Fin p, A t (j t) (j (finRotate p t)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.mpr hp
  simp_rw [Matrix.trace, Matrix.diag_apply, listProd_ofFn_succ_apply, Fin.snoc_eq_cons_rotate]
  rw [← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]; simp [Fin.consEquiv_apply]
/-- Closed-walk trace expansion of a product of $p \ge 1$ rank-one Hermitian matrices. -/
theorem trace_listProd_rankOneHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hp : 1 ≤ p) (v : Fin p → ι → ℂ) :
    ((List.ofFn fun t : Fin p ↦ rankOneHermitian (v t)).prod).trace =
      ∑ i : Fin p → ι, ∏ t : Fin p, star (v t (i t)) * v (finRotate p t) (i t) := by
  rw [trace_listProd_ofFn hp]
  let e : (Fin p → ι) ≃ (Fin p → ι) :=
    { toFun := fun i t ↦ i ((finRotate p).symm t), invFun := fun j t ↦ j (finRotate p t),
      left_inv := fun i ↦ by ext t; exact congrArg i ((finRotate p).symm_apply_apply t),
      right_inv := fun j ↦ by ext t; exact congrArg j ((finRotate p).apply_symm_apply t) }
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj : ∀ t : Fin p, e i (finRotate p t) = i t := fun t ↦
    congrArg i ((finRotate p).symm_apply_apply t)
  simp_rw [rankOneHermitian_apply, hj, Finset.prod_mul_distrib]; rw [mul_comm]; congr 1
  exact Fintype.prod_equiv (finRotate p).symm (fun t ↦ v t (e i t))
    (fun s ↦ v (finRotate p s) (i s)) fun t ↦ by rw [(finRotate p).apply_symm_apply]; rfl


/-- The $k$-fold Kronecker tensor product vector $Y = y^{(1)} \otimes \cdots \otimes y^{(k)}$. -/
def tensorFoldVec {n k : ℕ} (y : Fin k → Fin n → ℂ) : (Fin k → Fin n) → ℂ :=
  fun j ↦ ∏ l : Fin k, y l (j l)
theorem tensorFoldVec_def {n k : ℕ} (y : Fin k → Fin n → ℂ) :
    tensorFoldVec y = fun j ↦ ∏ l : Fin k, y l (j l) := by rfl
@[simp, grind =]
theorem tensorFoldVec_apply {n k : ℕ} (y : Fin k → Fin n → ℂ) (j : Fin k → Fin n) :
    tensorFoldVec y j = ∏ l : Fin k, y l (j l) := by rfl
/-- Normalized base vector $\widetilde{y} = n^{-1/2} y \in \mathbb{C}^n$. -/
noncomputable def scaledBaseVec {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ ((Real.sqrt n : ℝ) : ℂ)⁻¹ * v j
theorem scaledBaseVec_def {n : ℕ} (v : Fin n → ℂ) :
    scaledBaseVec v = fun j ↦ ((Real.sqrt n : ℝ) : ℂ)⁻¹ * v j := by rfl
@[simp, grind =]
theorem scaledBaseVec_apply {n : ℕ} (v : Fin n → ℂ) (j : Fin n) :
    scaledBaseVec v j = ((Real.sqrt n : ℝ) : ℂ)⁻¹ * v j := by rfl
/-- Normalized $k$-fold tensor vector
$\widetilde{Y} = \widetilde{y}^{(1)} \otimes \cdots \otimes \widetilde{y}^{(k)}$. -/
noncomputable def scaledTensorFoldVec {n k : ℕ} (y : Fin k → Fin n → ℂ) : (Fin k → Fin n) → ℂ :=
  tensorFoldVec (fun l ↦ scaledBaseVec (y l))
theorem scaledTensorFoldVec_def {n k : ℕ} (y : Fin k → Fin n → ℂ) :
    scaledTensorFoldVec y = tensorFoldVec (fun l ↦ scaledBaseVec (y l)) := by rfl
@[simp, grind =]
theorem scaledTensorFoldVec_apply {n k : ℕ} (y : Fin k → Fin n → ℂ) (j : Fin k → Fin n) :
    scaledTensorFoldVec y j = ∏ l : Fin k, (((Real.sqrt n : ℝ) : ℂ)⁻¹ * y l (j l)) := by rfl
theorem scaledTensorFoldVec_eq_smul {n k : ℕ} (hn : 1 ≤ n) (y : Fin k → Fin n → ℂ) :
    scaledTensorFoldVec y = (((n : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) • tensorFoldVec y := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  ext j; simp only [scaledTensorFoldVec_apply, Pi.smul_apply, tensorFoldVec_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
  have hreal : ((Real.sqrt n)⁻¹) ^ k = (n : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hn_pos.le]; congr 1; ring
  exact_mod_cast hreal
private lemma coe_real_smul_matrix {ι : Type*} (r : ℝ) (M : Matrix ι ι ℂ) :
    (r : ℂ) • M = r • M := by ext i j; simp [Complex.real_smul]
theorem rankOneHermitian_scaledTensorFoldVec {n k : ℕ} (hn : 1 ≤ n) (y : Fin k → Fin n → ℂ) :
    rankOneHermitian (scaledTensorFoldVec y) =
      (((n : ℝ) ^ k)⁻¹ : ℝ) • rankOneHermitian (tensorFoldVec y) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [scaledTensorFoldVec_eq_smul hn, rankOneHermitian_smul]
  have hnorm : ‖(((n : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 = ((n : ℝ) ^ k)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
    have hexp : -(k : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(k : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  rw [hnorm, coe_real_smul_matrix]
/-- Raw tensor sample covariance matrix
$M_{n,k,m} = \sum_{\alpha} \tau_\alpha Y_\alpha Y_\alpha^*$. -/
def tensorSampleCov {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ :=
  ∑ α : Fin m, (τ α : ℂ) • rankOneHermitian (tensorFoldVec (y α))
theorem tensorSampleCov_def {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ) :
    tensorSampleCov τ y =
      ∑ α : Fin m, (τ α : ℂ) • rankOneHermitian (tensorFoldVec (y α)) := by rfl
@[simp, grind =]
theorem tensorSampleCov_apply {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ)
    (i j : Fin k → Fin n) : tensorSampleCov τ y i j =
      ∑ α : Fin m, (τ α : ℂ) * (tensorFoldVec (y α) i * star (tensorFoldVec (y α) j)) := by
  simp [tensorSampleCov, Matrix.sum_apply]
/-- Normalized tensor sample covariance matrix $\widetilde{M}_{n,k,m} = n^{-k} M_{n,k,m}$. -/
noncomputable def normalizedTensorSampleCov {n k m : ℕ} (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ :=
  (((n : ℝ) ^ k)⁻¹ : ℝ) • tensorSampleCov τ y
theorem normalizedTensorSampleCov_def {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ) :
    normalizedTensorSampleCov τ y = (((n : ℝ) ^ k)⁻¹ : ℝ) • tensorSampleCov τ y := by rfl
@[simp, grind =]
theorem normalizedTensorSampleCov_apply {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ)
    (i j : Fin k → Fin n) :
    normalizedTensorSampleCov τ y i j = (((n : ℝ) ^ k)⁻¹ : ℝ) • tensorSampleCov τ y i j := by rfl
theorem isHermitian_tensorSampleCov {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ) :
    (tensorSampleCov τ y).IsHermitian := by
  rw [tensorSampleCov_def]; refine Finset.sum_induction _ (fun A : Matrix _ _ ℂ ↦ A.IsHermitian)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.isHermitian_zero fun α _ ↦ ?_
  rw [coe_real_smul_matrix]; exact IsSelfAdjoint.smul (TrivialStar.star_trivial _)
    (isHermitian_rankOneHermitian (tensorFoldVec (y α)))
theorem posSemidef_tensorSampleCov {n k m : ℕ} {τ : ℕ → ℝ} (hτ : ∀ j < m, 0 ≤ τ j)
    (y : Fin m → Fin k → Fin n → ℂ) : (tensorSampleCov τ y).PosSemidef := by
  rw [tensorSampleCov_def]; refine Finset.sum_induction _ (fun A : Matrix _ _ ℂ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun α _ ↦ ?_
  rw [coe_real_smul_matrix]; exact (posSemidef_rankOneHermitian _).smul (hτ α α.isLt)
theorem isHermitian_normalizedTensorSampleCov {n k m : ℕ} (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) : (normalizedTensorSampleCov τ y).IsHermitian := by
  rw [normalizedTensorSampleCov_def]
  exact IsSelfAdjoint.smul (TrivialStar.star_trivial _) (isHermitian_tensorSampleCov τ y)
theorem posSemidef_normalizedTensorSampleCov {n k m : ℕ} {τ : ℕ → ℝ} (hτ : ∀ j < m, 0 ≤ τ j)
    (y : Fin m → Fin k → Fin n → ℂ) : (normalizedTensorSampleCov τ y).PosSemidef := by
  rw [normalizedTensorSampleCov_def]; exact (posSemidef_tensorSampleCov hτ y).smul (by positivity)
theorem normalizedTensorSampleCov_eq_sum_scaled {n k m : ℕ} (hn : 1 ≤ n) (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) : normalizedTensorSampleCov τ y =
      ∑ α : Fin m, (τ α : ℂ) • rankOneHermitian (scaledTensorFoldVec (y α)) := by
  rw [normalizedTensorSampleCov_def, tensorSampleCov_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [rankOneHermitian_scaledTensorFoldVec hn, coe_real_smul_matrix (τ α), smul_comm,
    ← coe_real_smul_matrix (τ α)]
private lemma im_trace_pow_eq_zero_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℕ) : ((A ^ p).trace).im = 0 := by
  have hpow : (A ^ p).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hA.eq]
  have htr : star ((A ^ p).trace) = (A ^ p).trace := by
    calc
      star ((A ^ p).trace) = ((A ^ p)ᴴ).trace := (Matrix.trace_conjTranspose (A ^ p)).symm
      _ = (A ^ p).trace := by rw [hpow.eq]
  rw [RCLike.star_def] at htr; exact Complex.conj_eq_iff_im.mp htr
theorem im_trace_tensorSampleCov_pow {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ)
    (p : ℕ) : ((tensorSampleCov τ y ^ p).trace).im = 0 :=
  im_trace_pow_eq_zero_of_isHermitian (isHermitian_tensorSampleCov τ y) p
theorem coe_re_trace_tensorSampleCov_pow {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ)
    (p : ℕ) : (((tensorSampleCov τ y ^ p).trace.re : ℝ) : ℂ) = (tensorSampleCov τ y ^ p).trace :=
  Complex.ext rfl (by simp [im_trace_tensorSampleCov_pow])
theorem im_trace_normalizedTensorSampleCov_pow {n k m : ℕ} (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) (p : ℕ) :
    ((normalizedTensorSampleCov τ y ^ p).trace).im = 0 :=
  im_trace_pow_eq_zero_of_isHermitian (isHermitian_normalizedTensorSampleCov τ y) p
theorem coe_re_trace_normalizedTensorSampleCov_pow {n k m : ℕ} (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) (p : ℕ) :
    (((normalizedTensorSampleCov τ y ^ p).trace.re : ℝ) : ℂ) =
      (normalizedTensorSampleCov τ y ^ p).trace :=
  Complex.ext rfl (by simp [im_trace_normalizedTensorSampleCov_pow])
/-- $\mathrm{Tr}(\widetilde{M}_{n,k,m}^p) = n^{-pk}\, \mathrm{Tr}(M_{n,k,m}^p)$. -/
theorem trace_normalizedTensorSampleCov_pow {n k m : ℕ} (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) (p : ℕ) : (normalizedTensorSampleCov τ y ^ p).trace =
      ((((n : ℝ) ^ (p * k))⁻¹ : ℝ) : ℂ) * (tensorSampleCov τ y ^ p).trace := by
  rw [normalizedTensorSampleCov_def, smul_pow, Matrix.trace_smul, Complex.real_smul, inv_pow,
    ← pow_mul, mul_comm k p]
theorem re_trace_normalizedTensorSampleCov_pow {n k m : ℕ} (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) (p : ℕ) : ((normalizedTensorSampleCov τ y ^ p).trace).re =
      (((n : ℝ) ^ (p * k))⁻¹) * ((tensorSampleCov τ y ^ p).trace).re := by
  rw [trace_normalizedTensorSampleCov_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
private lemma semiring_sum_pow_eq_sum_listProd {R : Type*} [Semiring R] {m : ℕ} (B : Fin m → R) :
    ∀ p : ℕ, (∑ a : Fin m, B a) ^ p = ∑ α : Fin p → Fin m, (List.ofFn fun t ↦ B (α t)).prod
  | 0 => by simp
  | p + 1 => by
      rw [pow_succ', semiring_sum_pow_eq_sum_listProd B p, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type' (fun a (i : Fin p → Fin m) ↦
        B a * (List.ofFn fun t ↦ B (i t)).prod), ← (Fin.consEquiv fun _ ↦ Fin m).symm.sum_comp]
      refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [List.ofFn_succ, List.prod_cons]; rfl
private lemma listProd_ofFn_smul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {p : ℕ} (c : Fin p → ℂ) (M : Fin p → Matrix ι ι ℂ),
      (List.ofFn fun t ↦ c t • M t).prod = (∏ t : Fin p, c t) • (List.ofFn M).prod
  | 0, _, _ => by simp
  | p + 1, c, M => by
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
        listProd_ofFn_smul (fun t ↦ c t.succ) (fun t ↦ M t.succ), List.ofFn_succ, List.prod_cons,
        smul_mul_smul_comm]
/-- Kronecker trace factorization for a product of $p \ge 1$ rank-one Hermitian tensor matrices. -/
theorem trace_listProd_rankOneHermitian_tensorFoldVec {n k p : ℕ} (hp : 1 ≤ p)
    (z : Fin p → Fin k → Fin n → ℂ) :
    ((List.ofFn fun t : Fin p ↦ rankOneHermitian (tensorFoldVec (z t))).prod).trace =
      ∏ l : Fin k, ((List.ofFn fun t : Fin p ↦ rankOneHermitian (z t l)).prod).trace := by
  rw [trace_listProd_rankOneHermitian hp]
  simp_rw [trace_listProd_rankOneHermitian hp, tensorFoldVec_apply, star_prod,
    ← Finset.prod_mul_distrib]
  simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin p)))
    (t := (Finset.univ : Finset (Fin k)))]
  let e : (Fin p → Fin k → Fin n) ≃ (Fin k → Fin p → Fin n) :=
    Equiv.piComm (fun (_ : Fin p) (_ : Fin k) ↦ Fin n)
  rw [← e.symm.sum_comp]
  exact (Fintype.prod_sum fun (l : Fin k) (i : Fin p → Fin n) ↦
    ∏ t : Fin p, star (z t l (i t)) * z (finRotate p t) l (i t)).symm
/-- Deterministic Kronecker trace expansion of $M_{n,k,m}^p$ for $p \ge 1$. -/
theorem trace_tensorSampleCov_pow_eq_sum {n k m p : ℕ} (hp : 1 ≤ p) (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) : (tensorSampleCov τ y ^ p).trace =
      ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t) : ℂ)) * ∏ l : Fin k,
        ((List.ofFn fun t : Fin p ↦ rankOneHermitian (y (α t) l)).prod).trace := by
  rw [tensorSampleCov_def, semiring_sum_pow_eq_sum_listProd, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [listProd_ofFn_smul, Matrix.trace_smul, smul_eq_mul,
    trace_listProd_rankOneHermitian_tensorFoldVec hp (fun t ↦ y (α t))]

section SpectralHelpers

/-- Empirical spectral distribution of $\widetilde{M}_{n,k,m}$ for $n \in \mathbb{N}_+$. -/
noncomputable def tensorESD {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) : ProbabilityMeasure ℝ :=
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  (normalizedTensorSampleCov τ y).spectralMeasure (isHermitian_normalizedTensorSampleCov τ y)
theorem tensorESD_def {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ) :
    tensorESD n τ y = have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
      (normalizedTensorSampleCov τ y).spectralMeasure
        (isHermitian_normalizedTensorSampleCov τ y) := by rfl
private lemma continuous_normalizedTensorSampleCov {n k m : ℕ} (τ : ℕ → ℝ) :
    Continuous (fun y : Fin m → Fin k → Fin n → ℂ ↦ normalizedTensorSampleCov τ y) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [normalizedTensorSampleCov_apply, tensorSampleCov_apply, tensorFoldVec_apply]; fun_prop
@[fun_prop]
theorem continuous_tensorESD {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ) :
    Continuous (fun y : Fin m → Fin k → Fin n → ℂ ↦ tensorESD n τ y) := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  let f : (Fin m → Fin k → Fin n → ℂ) →
      {A : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ // A.IsHermitian} :=
    fun y ↦ ⟨normalizedTensorSampleCov τ y, isHermitian_normalizedTensorSampleCov τ y⟩
  exact Matrix.continuous_spectralMeasure.comp
    (Continuous.subtype_mk (continuous_normalizedTensorSampleCov τ) _ : Continuous f)
@[fun_prop]
theorem measurable_tensorESD {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ) :
    Measurable (fun y : Fin m → Fin k → Fin n → ℂ ↦ tensorESD n τ y) := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  let f : (Fin m → Fin k → Fin n → ℂ) →
      {A : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ // A.IsHermitian} :=
    fun y ↦ ⟨normalizedTensorSampleCov τ y, isHermitian_normalizedTensorSampleCov τ y⟩
  exact Matrix.measurable_spectralMeasure.comp
    ((continuous_normalizedTensorSampleCov τ).measurable.subtype_mk : Measurable f)
@[fun_prop]
theorem measurable_tensorESD_toMeasure {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ) :
    Measurable (fun y : Fin m → Fin k → Fin n → ℂ ↦ (tensorESD n τ y : Measure ℝ)) :=
  measurable_subtype_coe.comp (measurable_tensorESD n τ)
theorem integral_pow_tensorESD {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → ℂ)
    (p : ℕ) : ∫ x, x ^ p ∂(tensorESD n τ y : Measure ℝ) =
      (1 / ((n : ℝ) ^ k)) * ((normalizedTensorSampleCov τ y ^ p).trace).re := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  change ∫ x, x ^ p ∂((normalizedTensorSampleCov τ y).spectralMeasure
    (isHermitian_normalizedTensorSampleCov τ y) : Measure ℝ) = _
  rw [Matrix.integral_pow_spectralMeasure]; simp [Fintype.card_pi, Fintype.card_fin, one_div]
private lemma aemeasurable_tensorESD_comp {Ω : Type*} [MeasurableSpace Ω] {k m : ℕ} (n : ℕ+)
    (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ} {P : Measure Ω}
    (hy : ∀ α l j, AEMeasurable (y α l j) P) :
    AEMeasurable (fun ω ↦ (tensorESD n τ (fun α l j ↦ y α l j ω) : Measure ℝ)) P :=
  (measurable_tensorESD_toMeasure n τ).comp_aemeasurable (aemeasurable_pi_iff.mpr fun α ↦
    aemeasurable_pi_iff.mpr fun l ↦ aemeasurable_pi_iff.mpr fun j ↦ hy α l j)
/-- Expected empirical spectral distribution of a random family `y` on `(Ω, P)`. -/
noncomputable def expectedTensorESD {Ω : Type*} [MeasurableSpace Ω] {k m : ℕ} (n : ℕ+)
    (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hy : ∀ α l j, AEMeasurable (y α l j) P) : ProbabilityMeasure ℝ :=
  ⟨P.bind (fun ω ↦ (tensorESD n τ (fun α l j ↦ y α l j ω) : Measure ℝ)),
    MeasureTheory.isProbabilityMeasure_bind (aemeasurable_tensorESD_comp n τ hy)
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)⟩
theorem expectedTensorESD_def {Ω : Type*} [MeasurableSpace Ω] {k m : ℕ} (n : ℕ+)
    (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hy : ∀ α l j, AEMeasurable (y α l j) P) : (expectedTensorESD n τ y P hy : Measure ℝ) =
      P.bind (fun ω ↦ (tensorESD n τ (fun α l j ↦ y α l j ω) : Measure ℝ)) := by rfl
@[simp, grind =]
theorem expectedTensorESD_toMeasure {Ω : Type*} [MeasurableSpace Ω] {k m : ℕ} (n : ℕ+)
    (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hy : ∀ α l j, AEMeasurable (y α l j) P) : (expectedTensorESD n τ y P hy : Measure ℝ) =
      P.bind (fun ω ↦ (tensorESD n τ (fun α l j ↦ y α l j ω) : Measure ℝ)) := by rfl
theorem integral_bcf_expectedTensorESD {Ω : Type*} [MeasurableSpace Ω] {k m : ℕ} (n : ℕ+)
    (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hy : ∀ α l j, AEMeasurable (y α l j) P) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(expectedTensorESD n τ y P hy : Measure ℝ) =
      ∫ ω, (∫ x, f x ∂(tensorESD n τ (fun α l j ↦ y α l j ω) : Measure ℝ)) ∂P := by
  have hint : Integrable (fun x : ℝ ↦ f x) (expectedTensorESD n τ y P hy : Measure ℝ) :=
    f.integrable _
  rw [expectedTensorESD_toMeasure] at hint ⊢
  exact Measure.integral_bind (aemeasurable_tensorESD_comp n τ hy) hint
theorem integral_pow_expectedTensorESD {Ω : Type*} [MeasurableSpace Ω] {k m : ℕ} (n : ℕ+)
    (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hy : ∀ α l j, AEMeasurable (y α l j) P) (p : ℕ)
    (hint : Integrable (fun x : ℝ ↦ x ^ p) (expectedTensorESD n τ y P hy : Measure ℝ)) :
    ∫ x, x ^ p ∂(expectedTensorESD n τ y P hy : Measure ℝ) = (1 / ((n : ℝ) ^ k)) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l j ↦ y α l j ω) ^ p).trace).re ∂P := by
  rw [expectedTensorESD_toMeasure] at hint ⊢
  rw [Measure.integral_bind (aemeasurable_tensorESD_comp n τ hy) hint]
  simp_rw [integral_pow_tensorESD, integral_const_mul]
theorem integrable_pow_expectedTensorESD_of_integrable_trace {Ω : Type*} [MeasurableSpace Ω]
    {k m : ℕ} (n : ℕ+) {τ : ℕ → ℝ} (hτ : ∀ j < m, 0 ≤ τ j)
    (y : Fin m → Fin k → Fin n → Ω → ℂ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hy : ∀ α l j, AEMeasurable (y α l j) P) (p : ℕ)
    (hint : Integrable
      (fun ω ↦ ((normalizedTensorSampleCov τ (fun α l j ↦ y α l j ω) ^ p).trace).re) P) :
    Integrable (fun x : ℝ ↦ x ^ p) (expectedTensorESD n τ y P hy : Measure ℝ) := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  have hy_am : AEMeasurable (fun ω α l j ↦ y α l j ω) P := aemeasurable_pi_iff.mpr fun α ↦
    aemeasurable_pi_iff.mpr fun l ↦ aemeasurable_pi_iff.mpr fun j ↦ hy α l j
  let Ym := hy_am.mk (fun ω α l j ↦ y α l j ω)
  let K : Ω → Measure ℝ := fun ω ↦ (tensorESD n τ (Ym ω) : Measure ℝ)
  have hbind_eq : (expectedTensorESD n τ y P hy : Measure ℝ) = P.bind K := by
    rw [expectedTensorESD_toMeasure]; refine Measure.bind_congr_right (hy_am.ae_eq_mk.mono
      fun ω hω ↦ ?_); dsimp only at hω; dsimp only [K]; rw [hω]
  rw [hbind_eq]
  refine (Measure.integrable_bind_iff
    ((measurable_tensorESD_toMeasure n τ).comp hy_am.measurable_mk)
    (continuous_id.pow p).aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall fun ω ↦ ?_, ?_⟩
  · change Integrable (fun x : ℝ ↦ x ^ p) ((normalizedTensorSampleCov τ (Ym ω)).spectralMeasure
      (isHermitian_normalizedTensorSampleCov τ (Ym ω)) : Measure ℝ)
    rw [Matrix.spectralMeasure_def,
      ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure, integrable_finsetSum_measure]
    exact fun idx _ ↦ (integrable_dirac (by simp)).smul_measure (by simp)
  · have hnorm_eq : (fun ω ↦ ∫ x : ℝ, ‖x ^ p‖ ∂K ω) =ᵐ[P] fun ω ↦ (1 / ((n : ℝ) ^ k)) *
        ((normalizedTensorSampleCov τ (fun α l j ↦ y α l j ω) ^ p).trace).re := by
      filter_upwards [hy_am.ae_eq_mk] with ω hω
      have hae := (posSemidef_normalizedTensorSampleCov hτ (Ym ω)).ae_mem_Ici_spectralMeasure
      have hcongr : ∫ x : ℝ, ‖x ^ p‖ ∂K ω = ∫ x : ℝ, x ^ p ∂K ω := integral_congr_ae
        (hae.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg (pow_nonneg hx p)])
      rw [hcongr, integral_pow_tensorESD, hω]
    exact (hint.const_mul (1 / ((n : ℝ) ^ k))).congr hnorm_eq.symm
/-- Largest eigenvalue $\lambda_{\max}(\widetilde{M}_{n,k,m})$ for $n \in \mathbb{N}_+$. -/
noncomputable def tensorMaxEigenvalue {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) : ℝ :=
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  (isHermitian_normalizedTensorSampleCov τ y).eigenvalues₀ ⟨0, Fintype.card_pos⟩
theorem tensorMaxEigenvalue_def {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → ℂ) : tensorMaxEigenvalue n τ y =
      have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
      (isHermitian_normalizedTensorSampleCov τ y).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl
@[fun_prop]
theorem continuous_tensorMaxEigenvalue {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ) :
    Continuous (fun y : Fin m → Fin k → Fin n → ℂ ↦ tensorMaxEigenvalue n τ y) := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  let f : (Fin m → Fin k → Fin n → ℂ) →
      {A : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ // A.IsHermitian} :=
    fun y ↦ ⟨normalizedTensorSampleCov τ y, isHermitian_normalizedTensorSampleCov τ y⟩
  exact ((continuous_apply ⟨0, Fintype.card_pos⟩).comp Matrix.continuous_eigenvalues₀).comp
    (Continuous.subtype_mk (continuous_normalizedTensorSampleCov τ) _ : Continuous f)
@[fun_prop]
theorem measurable_tensorMaxEigenvalue {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ) :
    Measurable (fun y : Fin m → Fin k → Fin n → ℂ ↦ tensorMaxEigenvalue n τ y) :=
  (continuous_tensorMaxEigenvalue n τ).measurable
theorem tensorMaxEigenvalue_nonneg {k m : ℕ} (n : ℕ+) {τ : ℕ → ℝ} (hτ : ∀ j < m, 0 ≤ τ j)
    (y : Fin m → Fin k → Fin n → ℂ) : 0 ≤ tensorMaxEigenvalue n τ y := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  have hop := (posSemidef_normalizedTensorSampleCov hτ y).l2_opNorm_eq_eigenvalues₀_zero
  change 0 ≤ (isHermitian_normalizedTensorSampleCov τ y).eigenvalues₀ ⟨0, Fintype.card_pos⟩
  rw [← hop]; exact norm_nonneg _
/-- PSD trace-ratio lower bound on the largest eigenvalue. -/
theorem div_re_trace_normalizedTensorSampleCov_pow_le_tensorMaxEigenvalue {k m p : ℕ} (n : ℕ+)
    {τ : ℕ → ℝ} (hτ : ∀ j < m, 0 ≤ τ j) (y : Fin m → Fin k → Fin n → ℂ)
    (htr : 0 < ((normalizedTensorSampleCov τ y ^ p).trace).re) :
    ((normalizedTensorSampleCov τ y ^ (p + 1)).trace).re /
        ((normalizedTensorSampleCov τ y ^ p).trace).re ≤ tensorMaxEigenvalue n τ y := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  let hA := isHermitian_normalizedTensorSampleCov τ y
  have hpsd := posSemidef_normalizedTensorSampleCov hτ y
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k → Fin n)))
  have htr_eq : ∀ q : ℕ, ((normalizedTensorSampleCov τ y ^ q).trace).re =
      ∑ idx, (hA.eigenvalues idx) ^ q := fun q ↦ by
    rw [hA.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [← RCLike.ofReal_pow]; rfl
  rw [div_le_iff₀ htr, mul_comm, htr_eq (p + 1), htr_eq p, Finset.sum_mul]
  refine Finset.sum_le_sum fun idx _ ↦ ?_; rw [pow_succ]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hpsd.eigenvalues_nonneg idx) p)
  have heig : hA.eigenvalues idx = hA.eigenvalues₀ (e.symm idx) := by
    rw [Matrix.IsHermitian.eigenvalues]
  rw [heig]; exact hA.eigenvalues₀_antitone (Fin.zero_le (e.symm idx))

end SpectralHelpers

section Assumptions

/-- Absolute $p$-th moment $m_p = \mathbb{E}[\|\xi\|^p]$. -/
noncomputable def absMoment {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    (p : ℕ) : ℝ := ∫ ω, ‖ξ ω‖ ^ p ∂P
theorem absMoment_def {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω) (p : ℕ) :
    absMoment ξ P p = ∫ ω, ‖ξ ω‖ ^ p ∂P := by rfl
@[simp, grind =]
theorem absMoment_zero {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    [IsProbabilityMeasure P] : absMoment ξ P 0 = 1 := by simp [absMoment]
theorem absMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    (p : ℕ) : 0 ≤ absMoment ξ P p := integral_nonneg fun _ ↦ by positivity
/-- Standing distributional assumption on the base entry $\xi_1$. -/
structure IsAdmissibleBaseEntry {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ)
    (P : Measure Ω) : Prop where
  /-- Almost-everywhere strong measurability of $\xi$. -/
  aestronglyMeasurable : AEStronglyMeasurable ξ P
  /-- Membership in $L^p(P)$ for every integer $p \ge 1$. -/
  memLp : ∀ p : ℕ, 1 ≤ p → MemLp ξ p P
  /-- Centering condition $\mathbb{E}[\xi] = 0$. -/
  integral_eq_zero : ∫ ω, ξ ω ∂P = 0
  /-- Unit second absolute moment $\mathbb{E}[\|\xi\|^2] = 1$. -/
  second_moment_eq_one : absMoment ξ P 2 = 1
theorem isAdmissibleBaseEntry_iff {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} :
    IsAdmissibleBaseEntry ξ P ↔ AEStronglyMeasurable ξ P ∧ (∀ p : ℕ, 1 ≤ p → MemLp ξ p P) ∧
      ∫ ω, ξ ω ∂P = 0 ∧ absMoment ξ P 2 = 1 :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
theorem IsAdmissibleBaseEntry.integrable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} (h : IsAdmissibleBaseEntry ξ P) : Integrable ξ P :=
  memLp_one_iff_integrable.mp (by simpa using h.memLp 1 le_rfl)
theorem IsAdmissibleBaseEntry.integrable_norm_pow {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsFiniteMeasure P] (h : IsAdmissibleBaseEntry ξ P) (p : ℕ) :
    Integrable (fun ω ↦ ‖ξ ω‖ ^ p) P := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (h.memLp p (Nat.one_le_iff_ne_zero.mpr hp)).integrable_norm_pow hp
theorem IsAdmissibleBaseEntry.integrable_pow_mul_conj_pow {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsFiniteMeasure P] (h : IsAdmissibleBaseEntry ξ P)
    (p q : ℕ) : Integrable (fun ω ↦ ξ ω ^ p * star (ξ ω) ^ q) P := by
  refine (h.integrable_norm_pow (p + q)).mono'
    ((h.aestronglyMeasurable.pow p).mul (h.aestronglyMeasurable.star.pow q))
    (Filter.Eventually.of_forall fun ω ↦ ?_); simp [pow_add]
theorem IsAdmissibleBaseEntry.integrable_conj_pow_mul_pow {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsFiniteMeasure P] (h : IsAdmissibleBaseEntry ξ P)
    (p q : ℕ) : Integrable (fun ω ↦ star (ξ ω) ^ p * ξ ω ^ q) P := by
  simpa [mul_comm] using h.integrable_pow_mul_conj_pow q p
theorem IsAdmissibleBaseEntry.integral_conj_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} (h : IsAdmissibleBaseEntry ξ P) :
    ∫ ω, star (ξ ω) ∂P = 0 := by
  simp_rw [RCLike.star_def, integral_conj, h.integral_eq_zero, map_zero]
/-- Mixed-moment condition:
$\mathbb{E}[\xi^p \overline{\xi}^q] = 0$ for all $p, q \ge 1$ with $|p - q| = 1$. -/
def IsUnitDiffMixedMomentZero {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω) : Prop :=
  ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → |(p : ℤ) - (q : ℤ)| = 1 → ∫ ω, ξ ω ^ p * star (ξ ω) ^ q ∂P = 0
theorem isUnitDiffMixedMomentZero_def {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω) :
    IsUnitDiffMixedMomentZero ξ P = ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → |(p : ℤ) - (q : ℤ)| = 1 →
      ∫ ω, ξ ω ^ p * star (ξ ω) ^ q ∂P = 0 := by rfl
@[simp, grind =]
theorem isUnitDiffMixedMomentZero_iff {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} :
    IsUnitDiffMixedMomentZero ξ P ↔ ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → |(p : ℤ) - (q : ℤ)| = 1 →
      ∫ ω, ξ ω ^ p * star (ξ ω) ^ q ∂P = 0 := by rfl
/-- Stronger off-diagonal mixed-moment condition. -/
def IsOffDiagMixedMomentZero {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω) : Prop :=
  ∀ p q : ℕ, p ≠ q → ∫ ω, ξ ω ^ p * star (ξ ω) ^ q ∂P = 0
theorem isOffDiagMixedMomentZero_def {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω) :
    IsOffDiagMixedMomentZero ξ P = ∀ p q : ℕ, p ≠ q →
      ∫ ω, ξ ω ^ p * star (ξ ω) ^ q ∂P = 0 := by rfl
@[simp, grind =]
theorem isOffDiagMixedMomentZero_iff {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} :
    IsOffDiagMixedMomentZero ξ P ↔ ∀ p q : ℕ, p ≠ q →
      ∫ ω, ξ ω ^ p * star (ξ ω) ^ q ∂P = 0 := by rfl
theorem IsOffDiagMixedMomentZero.isUnitDiffMixedMomentZero {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} (h : IsOffDiagMixedMomentZero ξ P) :
    IsUnitDiffMixedMomentZero ξ P := fun p q _ _ habs ↦ h p q fun hpq ↦ by simp [hpq] at habs
theorem IsAdmissibleBaseEntry.integral_conj_pow_mul_pow_eq_zero_of_abs_sub_eq_one {Ω : Type*}
    [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {p q : ℕ} (habs : |(p : ℤ) - (q : ℤ)| = 1) :
    ∫ ω, star (ξ ω) ^ p * ξ ω ^ q ∂P = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hq : q = 1 := Int.ofNat.inj (by simpa [abs_of_nonneg (Int.natCast_nonneg q)] using habs)
    subst hq; simpa using hξ.integral_eq_zero
  · rcases eq_or_ne q 0 with rfl | hq
    · have hp1 : p = 1 :=
        Int.ofNat.inj (by simpa [abs_of_nonneg (Int.natCast_nonneg p)] using habs)
      subst hp1; simpa using hξ.integral_conj_eq_zero
    · have hswap : |(q : ℤ) - (p : ℤ)| = 1 := by rw [← abs_neg, neg_sub]; exact habs
      simpa [mul_comm] using
        hmix q p (Nat.one_le_iff_ne_zero.mpr hq) (Nat.one_le_iff_ne_zero.mpr hp) hswap
/-- Family of $m \times k \times n$ mutually independent copies of a base random variable $\xi$. -/
structure IsIIDBaseCopyFamily {Ω : Type*} [MeasurableSpace Ω] {n k m : ℕ} (ξ : Ω → ℂ)
    (y : Fin m → Fin k → Fin n → Ω → ℂ) (P : Measure Ω) : Prop where
  /-- Mutual independence across all $(\alpha, l, j)$. -/
  indep : iIndepFun (fun idx : Fin m × Fin k × Fin n ↦ y idx.1 idx.2.1 idx.2.2) P
  /-- Each entry has the same distribution as $\xi$ under $P$. -/
  ident : ∀ α l j, IdentDistrib (y α l j) ξ P P
theorem isIIDBaseCopyFamily_iff {Ω : Type*} [MeasurableSpace Ω] {n k m : ℕ} {ξ : Ω → ℂ}
    {y : Fin m → Fin k → Fin n → Ω → ℂ} {P : Measure Ω} : IsIIDBaseCopyFamily ξ y P ↔
      iIndepFun (fun idx : Fin m × Fin k × Fin n ↦ y idx.1 idx.2.1 idx.2.2) P ∧
        ∀ α l j, IdentDistrib (y α l j) ξ P P :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
theorem IsIIDBaseCopyFamily.aemeasurable_entry {Ω : Type*} [MeasurableSpace Ω] {n k m : ℕ}
    {ξ : Ω → ℂ} {y : Fin m → Fin k → Fin n → Ω → ℂ} {P : Measure Ω}
    (hy : IsIIDBaseCopyFamily ξ y P) : ∀ α l j, AEMeasurable (y α l j) P :=
  fun α l j ↦ (hy.ident α l j).aemeasurable_fst
/-- Asymptotic dimension regime: $n, k(n), m(n) \to \infty$ with
$m(n) / n^{k(n)} \to c \in (0, \infty)$. -/
structure IsAsymptoticTensorRegime (k m : ℕ+ → ℕ) (c : ℝ) : Prop where
  /-- Positivity of $c > 0$. -/
  c_pos : 0 < c
  /-- Divergence $k(n) \to \infty$. -/
  tendsto_k : Filter.Tendsto k Filter.atTop Filter.atTop
  /-- Divergence $m(n) \to \infty$. -/
  tendsto_m : Filter.Tendsto m Filter.atTop Filter.atTop
  /-- Ratio convergence $m(n) / n^{k(n)} \to c$. -/
  tendsto_ratio :
    Filter.Tendsto (fun n : ℕ+ ↦ (m n : ℝ) / ((n : ℕ) : ℝ) ^ k n) Filter.atTop (nhds c)
theorem isAsymptoticTensorRegime_iff {k m : ℕ+ → ℕ} {c : ℝ} :
    IsAsymptoticTensorRegime k m c ↔ 0 < c ∧ Filter.Tendsto k Filter.atTop Filter.atTop ∧
      Filter.Tendsto m Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (m n : ℝ) / ((n : ℕ) : ℝ) ^ k n) Filter.atTop (nhds c) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
/-- Nonnegative weight sequence $\tau$ with convergent positive empirical moments. -/
structure IsConvergentWeightSeq (τ : ℕ → ℝ) (mTau : ℕ → ℝ) : Prop where
  /-- Nonnegativity $\tau_j \ge 0$. -/
  nonneg : ∀ j : ℕ, 0 ≤ τ j
  /-- Positivity $m_q^{(\tau)} > 0$ for $q \ge 1$. -/
  limit_pos : ∀ q : ℕ, 1 ≤ q → 0 < mTau q
  /-- Convergence $m^{-1} \sum_{j < m} \tau_j^q \to m_q^{(\tau)}$. -/
  tendsto_moment : ∀ q : ℕ, 1 ≤ q →
    Filter.Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ q)
      Filter.atTop (nhds (mTau q))
theorem isConvergentWeightSeq_iff {τ mTau : ℕ → ℝ} :
    IsConvergentWeightSeq τ mTau ↔ (∀ j : ℕ, 0 ≤ τ j) ∧ (∀ q : ℕ, 1 ≤ q → 0 < mTau q) ∧
      ∀ q : ℕ, 1 ≤ q → Filter.Tendsto
        (fun m : ℕ ↦ (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ q)
        Filter.atTop (nhds (mTau q)) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- Explicit partition sum $H_n(d)$. -/
def normMomentSum (mSeq : ℕ → ℝ) (n d : ℕ) : ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin d)),
    (Nat.descFactorial n #π.parts : ℝ) * ∏ B ∈ π.parts, mSeq (2 * #B)
theorem normMomentSum_def (mSeq : ℕ → ℝ) (n d : ℕ) :
    normMomentSum mSeq n d = ∑ π : Finpartition (Finset.univ : Finset (Fin d)),
      (Nat.descFactorial n #π.parts : ℝ) * ∏ B ∈ π.parts, mSeq (2 * #B) := by rfl
@[simp, grind =]
theorem normMomentSum_zero (mSeq : ℕ → ℝ) (n : ℕ) : normMomentSum mSeq n 0 = 1 := by
  have hempty : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
  rw [normMomentSum_def]
  have huniq : Unique (Finpartition (Finset.univ : Finset (Fin 0))) := hempty ▸ inferInstance
  rw [Fintype.sum_unique]
  have hparts : (default : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ := by
    ext B; exact ⟨fun hB ↦ False.elim ((default : Finpartition
      (Finset.univ : Finset (Fin 0))).ne_bot hB (Subsingleton.elim B ⊥)), by simp⟩
  simp [hparts]
/-- Polynomial $P_d(X) \in \mathbb{R}[X]$ evaluating to `normMomentSum mSeq n d`. -/
noncomputable def normMomentPoly (mSeq : ℕ → ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin d)),
    Polynomial.C (∏ B ∈ π.parts, mSeq (2 * #B)) *
      ∏ j ∈ Finset.range #π.parts, (Polynomial.X - Polynomial.C (j : ℝ))
theorem normMomentPoly_def (mSeq : ℕ → ℝ) (d : ℕ) :
    normMomentPoly mSeq d = ∑ π : Finpartition (Finset.univ : Finset (Fin d)),
      Polynomial.C (∏ B ∈ π.parts, mSeq (2 * #B)) *
        ∏ j ∈ Finset.range #π.parts, (Polynomial.X - Polynomial.C (j : ℝ)) := by rfl
private lemma prod_range_sub_eq_descFactorial (n : ℕ) :
    ∀ r : ℕ, (∏ j ∈ Finset.range r, ((n : ℝ) - (j : ℝ))) = (Nat.descFactorial n r : ℝ)
  | 0 => by simp
  | r + 1 => by
      rw [Finset.prod_range_succ, prod_range_sub_eq_descFactorial n r, Nat.descFactorial_succ]
      rcases le_or_gt r n with hr | hr
      · rw [Nat.cast_mul, Nat.cast_sub hr, mul_comm]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hr]; simp
theorem eval_normMomentPoly (mSeq : ℕ → ℝ) (d n : ℕ) :
    (normMomentPoly mSeq d).eval (n : ℝ) = normMomentSum mSeq n d := by
  rw [normMomentPoly_def, normMomentSum_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    prod_range_sub_eq_descFactorial]
  exact mul_comm _ _

end Assumptions

section MomentGraphs

/-- Number of distinct values $|\alpha|$ in $\alpha : \mathrm{Fin}\, p \to \mathrm{Fin}\, m$. -/
def seqCard {p m : ℕ} (α : Fin p → Fin m) : ℕ := #(Finset.univ.image α)
theorem seqCard_def {p m : ℕ} (α : Fin p → Fin m) :
    seqCard α = #(Finset.univ.image α) := by rfl
/-- Set $\mathcal{J}_{s,p}(m)$ of all $s$-sequences in $[\,m\,]^p$. -/
def sSeqFinset (s p m : ℕ) : Finset (Fin p → Fin m) := Finset.univ.filter fun α ↦ seqCard α = s
theorem sSeqFinset_def (s p m : ℕ) :
    sSeqFinset s p m = Finset.univ.filter fun α ↦ seqCard α = s := by rfl
@[simp, grind =]
theorem mem_sSeqFinset {s p m : ℕ} {α : Fin p → Fin m} :
    α ∈ sSeqFinset s p m ↔ seqCard α = s := by simp [sSeqFinset]
/-- Frequency $\deg_t(\alpha)$. -/
def seqDeg {p : ℕ} {αType : Type*} [DecidableEq αType] (t : αType) (α : Fin p → αType) : ℕ :=
  #{j : Fin p | α j = t}
theorem seqDeg_def {p : ℕ} {αType : Type*} [DecidableEq αType] (t : αType) (α : Fin p → αType) :
    seqDeg t α = #{j : Fin p | α j = t} := by rfl
theorem sum_seqDeg_eq {p : ℕ} {αType : Type*} [Fintype αType] [DecidableEq αType]
    (α : Fin p → αType) : ∑ t : αType, seqDeg t α = p := by
  simp_rw [seqDeg_def]
  have h := Finset.card_eq_sum_card_image α (Finset.univ : Finset (Fin p))
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc
    ∑ t : αType, #{j : Fin p | α j = t} =
        ∑ t ∈ Finset.univ.image α, #{j : Fin p | α j = t} := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ hjt ↦ ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hjt⟩)
    _ = p := h.symm
/-- Equivalence of sequences up to a permutation of $\mathrm{Fin}\, m$. -/
def SeqEquiv {p m : ℕ} (α β : Fin p → Fin m) : Prop := ∃ π : Equiv.Perm (Fin m), ∀ j, β j = π (α j)
theorem seqEquiv_def {p m : ℕ} (α β : Fin p → Fin m) :
    SeqEquiv α β = ∃ π : Equiv.Perm (Fin m), ∀ j, β j = π (α j) := by rfl
@[simp, grind =]
theorem seqEquiv_iff {p m : ℕ} {α β : Fin p → Fin m} :
    SeqEquiv α β ↔ ∃ π : Equiv.Perm (Fin m), ∀ j, β j = π (α j) := by rfl
theorem SeqEquiv.refl {p m : ℕ} (α : Fin p → Fin m) : SeqEquiv α α := ⟨Equiv.refl _, fun _ ↦ rfl⟩
theorem SeqEquiv.symm {p m : ℕ} {α β : Fin p → Fin m} (h : SeqEquiv α β) : SeqEquiv β α := by
  obtain ⟨π, hπ⟩ := h; exact ⟨π.symm, fun j ↦ by simp [hπ j]⟩
theorem SeqEquiv.trans {p m : ℕ} {α β γ : Fin p → Fin m} (h₁ : SeqEquiv α β)
    (h₂ : SeqEquiv β γ) : SeqEquiv α γ := by
  obtain ⟨π₁, hπ₁⟩ := h₁; obtain ⟨π₂, hπ₂⟩ := h₂
  exact ⟨π₁.trans π₂, fun j ↦ by simp [hπ₁ j, hπ₂ j]⟩
/-- Canonical $s$-sequence predicate. -/
def IsCanonicalSeq {s p : ℕ} (α : Fin p → Fin s) : Prop :=
  Function.Surjective α ∧ ∀ u : Fin p, (α u : ℕ) = 0 ∨ ∃ v < u, (α u : ℕ) ≤ (α v : ℕ) + 1
theorem isCanonicalSeq_def {s p : ℕ} (α : Fin p → Fin s) : IsCanonicalSeq α =
    (Function.Surjective α ∧
      ∀ u : Fin p, (α u : ℕ) = 0 ∨ ∃ v < u, (α u : ℕ) ≤ (α v : ℕ) + 1) := by rfl
@[simp, grind =]
theorem isCanonicalSeq_iff {s p : ℕ} {α : Fin p → Fin s} : IsCanonicalSeq α ↔
    Function.Surjective α ∧
      ∀ u : Fin p, (α u : ℕ) = 0 ∨ ∃ v < u, (α u : ℕ) ≤ (α v : ℕ) + 1 := by rfl
instance instDecidableIsCanonicalSeq {s p : ℕ} (α : Fin p → Fin s) :
    Decidable (IsCanonicalSeq α) := by rw [isCanonicalSeq_def]; infer_instance
theorem IsCanonicalSeq.seqCard_eq {s p : ℕ} {α : Fin p → Fin s} (hα : IsCanonicalSeq α) :
    seqCard α = s := by
  rw [seqCard_def]
  have himg : Finset.univ.image α = Finset.univ := Finset.eq_univ_of_forall fun a ↦
    Finset.mem_image.mpr ⟨(hα.1 a).choose, Finset.mem_univ _, (hα.1 a).choose_spec⟩
  rw [himg, Finset.card_univ, Fintype.card_fin]
/-- Finite set $\mathcal{C}_{s,p}$ of all canonical $s$-sequences of length $p$. -/
def canonicalSeqFinset (s p : ℕ) : Finset (Fin p → Fin s) := Finset.univ.filter IsCanonicalSeq
theorem canonicalSeqFinset_def (s p : ℕ) :
    canonicalSeqFinset s p = Finset.univ.filter IsCanonicalSeq := by rfl
@[simp, grind =]
theorem mem_canonicalSeqFinset {s p : ℕ} {α : Fin p → Fin s} :
    α ∈ canonicalSeqFinset s p ↔ IsCanonicalSeq α := by simp [canonicalSeqFinset]
/-- Embedding $\varphi(\alpha)$ along an injection $\varphi : \mathrm{Fin}\, s \hookrightarrow
\mathrm{Fin}\, m$. -/
def embedSeq {s p m : ℕ} (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) : Fin p → Fin m :=
  fun t ↦ φ (α t)
theorem embedSeq_def {s p m : ℕ} (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) :
    embedSeq φ α = fun t ↦ φ (α t) := by rfl
@[simp, grind =]
theorem embedSeq_apply {s p m : ℕ} (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) (t : Fin p) :
    embedSeq φ α t = φ (α t) := by rfl
@[simp, grind =]
theorem seqDeg_embedSeq {s p m : ℕ} (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) (a : Fin s) :
    seqDeg (φ a) (embedSeq φ α) = seqDeg a α := by simp [seqDeg_def, φ.injective.eq_iff]
private def firstOccPos {p : ℕ} {αType : Type*} [DecidableEq αType] (α : Fin p → αType)
    (u : Fin p) : Fin p := (Finset.univ.filter fun t : Fin p ↦ α t = α u).min' ⟨u, by simp⟩
private lemma apply_firstOccPos {p : ℕ} {αType : Type*} [DecidableEq αType] (α : Fin p → αType)
    (u : Fin p) : α (firstOccPos α u) = α u :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun t : Fin p ↦ α t = α u)
    ⟨u, by simp⟩)).2
private lemma firstOccPos_le {p : ℕ} {αType : Type*} [DecidableEq αType] (α : Fin p → αType)
    {u t : Fin p} (ht : α t = α u) : firstOccPos α u ≤ t :=
  Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
private lemma firstOccPos_eq_iff {p : ℕ} {αType : Type*} [DecidableEq αType] (α : Fin p → αType)
    (u v : Fin p) : firstOccPos α u = firstOccPos α v ↔ α u = α v :=
  ⟨fun h ↦ by rw [← apply_firstOccPos α u, h, apply_firstOccPos α v],
   fun h ↦ by simp only [firstOccPos, h]⟩
private lemma card_image_lt_firstOccPos {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) (u : Fin p) :
    #((Finset.univ.filter fun t : Fin p ↦ t < firstOccPos α u).image α) <
      #(Finset.univ.image α) := by
  refine Finset.card_lt_card ⟨Finset.image_subset_image (Finset.subset_univ _), fun hsub ↦ ?_⟩
  obtain ⟨t, ht, htu⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem α (Finset.mem_univ u)))
  exact (firstOccPos_le α htu).not_gt (Finset.mem_filter.mp ht).2
/-- Canonical relabeling of $\alpha$ onto $\mathrm{Fin}\, \#(\mathrm{image}\, \alpha)$ ordered by
first appearance. -/
def canonicalizeSeq {p : ℕ} {αType : Type*} [DecidableEq αType] (α : Fin p → αType) :
    Fin p → Fin #(Finset.univ.image α) :=
  fun u ↦ ⟨#((Finset.univ.filter fun t : Fin p ↦ t < firstOccPos α u).image α),
    card_image_lt_firstOccPos α u⟩
private lemma canonicalizeSeq_lt_of_firstOccPos_lt {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) {u v : Fin p} (h : firstOccPos α u < firstOccPos α v) :
    canonicalizeSeq α u < canonicalizeSeq α v := by
  let S := Finset.univ.filter fun t : Fin p ↦ t < firstOccPos α u
  let T := Finset.univ.filter fun t : Fin p ↦ t < firstOccPos α v
  change #(S.image α) < #(T.image α)
  refine Finset.card_lt_card ⟨Finset.image_subset_image fun t ht ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.trans h
  · have hmem : α u ∈ T.image α := Finset.mem_image.mpr
      ⟨firstOccPos α u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, apply_firstOccPos α u⟩
    obtain ⟨t, ht, htu⟩ := Finset.mem_image.mp (hsub hmem)
    exact (firstOccPos_le α htu).not_gt (Finset.mem_filter.mp ht).2
@[simp, grind =]
theorem canonicalizeSeq_eq_iff {p : ℕ} {αType : Type*} [DecidableEq αType] (α : Fin p → αType)
    (u v : Fin p) : canonicalizeSeq α u = canonicalizeSeq α v ↔ α u = α v := by
  constructor
  · intro heq; rcases lt_trichotomy (firstOccPos α u) (firstOccPos α v) with hlt | hfp | hgt
    · exact absurd heq (canonicalizeSeq_lt_of_firstOccPos_lt α hlt).ne
    · exact (firstOccPos_eq_iff α u v).mp hfp
    · exact absurd heq (canonicalizeSeq_lt_of_firstOccPos_lt α hgt).ne'
  · intro h; ext
    change #((Finset.univ.filter fun t : Fin p ↦ t < firstOccPos α u).image α) =
      #((Finset.univ.filter fun t : Fin p ↦ t < firstOccPos α v).image α)
    rw [(firstOccPos_eq_iff α u v).mpr h]
/-- Canonicalizing any sequence yields a canonical sequence (`IsCanonicalSeq`). -/
theorem isCanonicalSeq_canonicalizeSeq {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) : IsCanonicalSeq (canonicalizeSeq α) := by
  refine ⟨?_, fun u ↦ ?_⟩
  · let f : ↥(Finset.univ.image α) → Fin #(Finset.univ.image α) := fun x ↦
      canonicalizeSeq α (Finset.mem_image.mp x.2).choose
    have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext
      ((Finset.mem_image.mp x.2).choose_spec.2.symm.trans
        (((canonicalizeSeq_eq_iff α _ _).mp hxy).trans (Finset.mem_image.mp y.2).choose_spec.2))
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [Fintype.card_coe]⟩
    intro b; obtain ⟨x, rfl⟩ := hf_bij.2 b; exact ⟨(Finset.mem_image.mp x.2).choose, rfl⟩
  · let w := firstOccPos α u; have hw_le : w ≤ u := firstOccPos_le α rfl
    have hw_eq : canonicalizeSeq α w = canonicalizeSeq α u :=
      (canonicalizeSeq_eq_iff α w u).mpr (apply_firstOccPos α u)
    let S := Finset.univ.filter fun t : Fin p ↦ t < w
    by_cases hne : S.Nonempty
    · obtain ⟨v, hv_mem, hv_max⟩ := S.exists_max_image (fun t ↦ (canonicalizeSeq α t : ℕ)) hne
      refine Or.inr ⟨v, (Finset.mem_filter.mp hv_mem).2.trans_le hw_le, ?_⟩; rw [← hw_eq]
      change #((Finset.univ.filter fun t : Fin p ↦ t < firstOccPos α w).image α) ≤
        #((Finset.univ.filter fun s : Fin p ↦ s < firstOccPos α v).image α) + 1
      rw [(firstOccPos_eq_iff α w u).mpr (apply_firstOccPos α u)]
      have hsub : (Finset.univ.filter fun t : Fin p ↦ t < w).image α ⊆
          insert (α v) ((Finset.univ.filter fun s : Fin p ↦ s < firstOccPos α v).image α) := by
        intro y hy; obtain ⟨t, ht_mem, rfl⟩ := Finset.mem_image.mp hy
        have ht_le : (canonicalizeSeq α t : ℕ) ≤ (canonicalizeSeq α v : ℕ) :=
          hv_max t (by simpa [S] using ht_mem)
        rcases lt_trichotomy (firstOccPos α t) (firstOccPos α v) with hlt | hfp | hgt
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨firstOccPos α t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
              apply_firstOccPos α t⟩)
        · rw [(firstOccPos_eq_iff α t v).mp hfp]; exact Finset.mem_insert_self _ _
        · exact absurd (canonicalizeSeq_lt_of_firstOccPos_lt α hgt) (not_lt.mpr ht_le)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; left; rw [← hw_eq]
      change #((Finset.univ.filter fun t : Fin p ↦ t < firstOccPos α w).image α) = 0
      rw [(firstOccPos_eq_iff α w u).mpr (apply_firstOccPos α u)]
      change #(S.image α) = 0; rw [hne]; simp
/-- Inverse embedding from canonical labels back to original values of $\alpha$. -/
noncomputable def canonicalizeEmbedding {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) : Fin #(Finset.univ.image α) ↪ αType where
  toFun b := α ((isCanonicalSeq_canonicalizeSeq α).1 b).choose
  inj' b₁ b₂ h := ((isCanonicalSeq_canonicalizeSeq α).1 b₁).choose_spec.symm.trans
    (((canonicalizeSeq_eq_iff α _ _).mpr h).trans
      ((isCanonicalSeq_canonicalizeSeq α).1 b₂).choose_spec)
@[simp, grind =]
theorem canonicalizeEmbedding_canonicalizeSeq {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) (u : Fin p) : canonicalizeEmbedding α (canonicalizeSeq α u) = α u :=
  (canonicalizeSeq_eq_iff α _ u).mp
    ((isCanonicalSeq_canonicalizeSeq α).1 (canonicalizeSeq α u)).choose_spec
@[simp, grind =]
theorem seqDeg_canonicalizeSeq {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) (u : Fin p) :
    seqDeg (canonicalizeSeq α u) (canonicalizeSeq α) = seqDeg (α u) α := by
  simp [seqDeg_def, canonicalizeSeq_eq_iff]
@[simp, grind =]
theorem seqDeg_canonicalizeEmbedding {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) (b : Fin #(Finset.univ.image α)) :
    seqDeg (canonicalizeEmbedding α b) α = seqDeg b (canonicalizeSeq α) := by
  obtain ⟨u, rfl⟩ := (isCanonicalSeq_canonicalizeSeq α).1 b
  rw [canonicalizeEmbedding_canonicalizeSeq, seqDeg_canonicalizeSeq]
/-- Crossing sequence predicate. -/
def IsCrossingSeq {p : ℕ} {αType : Type*} (α : Fin p → αType) : Prop :=
  ∃ j₁ j₂ j₃ j₄ : Fin p,
    j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < j₄ ∧ α j₁ = α j₃ ∧ α j₁ ≠ α j₂ ∧ α j₂ = α j₄
theorem isCrossingSeq_def {p : ℕ} {αType : Type*} (α : Fin p → αType) :
    IsCrossingSeq α = ∃ j₁ j₂ j₃ j₄ : Fin p,
      j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < j₄ ∧ α j₁ = α j₃ ∧ α j₁ ≠ α j₂ ∧ α j₂ = α j₄ := by rfl
@[simp, grind =]
theorem isCrossingSeq_iff {p : ℕ} {αType : Type*} {α : Fin p → αType} :
    IsCrossingSeq α ↔ ∃ j₁ j₂ j₃ j₄ : Fin p,
      j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < j₄ ∧ α j₁ = α j₃ ∧ α j₁ ≠ α j₂ ∧ α j₂ = α j₄ := by rfl
instance instDecidableIsCrossingSeq {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) : Decidable (IsCrossingSeq α) := by rw [isCrossingSeq_def]; infer_instance
/-- Non-crossing sequence predicate. -/
def IsNoncrossingSeq {p : ℕ} {αType : Type*} (α : Fin p → αType) : Prop := ¬ IsCrossingSeq α
theorem isNoncrossingSeq_def {p : ℕ} {αType : Type*} (α : Fin p → αType) :
    IsNoncrossingSeq α = ¬ IsCrossingSeq α := by rfl
@[simp, grind =]
theorem isNoncrossingSeq_iff {p : ℕ} {αType : Type*} {α : Fin p → αType} :
    IsNoncrossingSeq α ↔ ¬ IsCrossingSeq α := by rfl
instance instDecidableIsNoncrossingSeq {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) : Decidable (IsNoncrossingSeq α) := by
  rw [isNoncrossingSeq_def]; infer_instance
@[grind =]
theorem isNoncrossingSeq_canonicalizeSeq_iff {p : ℕ} {αType : Type*} [DecidableEq αType]
    (α : Fin p → αType) : IsNoncrossingSeq (canonicalizeSeq α) ↔ IsNoncrossingSeq α := by
  simp [IsNoncrossingSeq, IsCrossingSeq, canonicalizeSeq_eq_iff]
/-- Down-edge multiplicity $e_d(a, b)$ from $\alpha$-vertex $a$ to $i$-vertex $b$. -/
def downEdgeMult {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (a : Fin m)
    (b : Fin n) : ℕ := #{u : Fin p | α u = a ∧ i u = b}
theorem downEdgeMult_def {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (a : Fin m)
    (b : Fin n) : downEdgeMult i α a b = #{u : Fin p | α u = a ∧ i u = b} := by rfl
/-- Up-edge multiplicity $e_u(a, b)$ from $i$-vertex $b$ to $\alpha$-vertex $a$. -/
def upEdgeMult {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (a : Fin m)
    (b : Fin n) : ℕ := #{u : Fin p | α (finRotate p u) = a ∧ i u = b}
theorem upEdgeMult_def {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (a : Fin m)
    (b : Fin n) : upEdgeMult i α a b = #{u : Fin p | α (finRotate p u) = a ∧ i u = b} := by rfl
/-- Equivalence $g(i, \alpha) \sim g(i', \alpha')$ of $\Delta(p; \alpha)$-graphs. -/
def MomentGraphEquiv {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (i' : Fin p → Fin n) (α' : Fin p → Fin m) : Prop := SeqEquiv i i' ∧ SeqEquiv α α'
theorem momentGraphEquiv_def {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (i' : Fin p → Fin n) (α' : Fin p → Fin m) :
    MomentGraphEquiv i α i' α' = (SeqEquiv i i' ∧ SeqEquiv α α') := by rfl
@[simp, grind =]
theorem momentGraphEquiv_iff {p m n : ℕ} {i i' : Fin p → Fin n} {α α' : Fin p → Fin m} :
    MomentGraphEquiv i α i' α' ↔ SeqEquiv i i' ∧ SeqEquiv α α' := by rfl
/-- Pre-canonical $i$-vertex splitting sequence replacing $v$ on $J$ by `Fin.last r`. -/
def rawSplitIVertex {p r : ℕ} (i : Fin p → Fin r) (v : Fin r) (J : Finset (Fin p)) :
    Fin p → Fin (r + 1) := fun u ↦ if i u = v ∧ u ∈ J then Fin.last r else (i u).castSucc
@[simp, grind =]
theorem rawSplitIVertex_apply {p r : ℕ} (i : Fin p → Fin r) (v : Fin r) (J : Finset (Fin p))
    (u : Fin p) :
    rawSplitIVertex i v J u = if i u = v ∧ u ∈ J then Fin.last r else (i u).castSucc := by rfl
/-- Canonicalized $i$-vertex splitting operation splitting $i$-vertex $v$ along $J$. -/
def splitIVertexSeq {p r : ℕ} (i : Fin p → Fin r) (v : Fin r) (J : Finset (Fin p)) :
    Fin p → Fin #(Finset.univ.image (rawSplitIVertex i v J)) :=
  canonicalizeSeq (rawSplitIVertex i v J)
theorem splitIVertexSeq_def {p r : ℕ} (i : Fin p → Fin r) (v : Fin r) (J : Finset (Fin p)) :
    splitIVertexSeq i v J = canonicalizeSeq (rawSplitIVertex i v J) := by rfl
theorem isCanonicalSeq_splitIVertexSeq {p r : ℕ} (i : Fin p → Fin r) (v : Fin r)
    (J : Finset (Fin p)) : IsCanonicalSeq (splitIVertexSeq i v J) :=
  isCanonicalSeq_canonicalizeSeq (rawSplitIVertex i v J)
theorem card_image_rawSplitIVertex {p r : ℕ} {i : Fin p → Fin r} (hi : Function.Surjective i)
    {v : Fin r} {J : Finset (Fin p)} (hJ_ne : J.Nonempty)
    (hJ_ssub : J ⊂ Finset.univ.filter fun u ↦ i u = v) :
    #(Finset.univ.image (rawSplitIVertex i v J)) = r + 1 := by
  have himg : Finset.univ.image (rawSplitIVertex i v J) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun w ↦ Finset.mem_image.mpr ?_
    refine Fin.lastCases ?_ (fun w₀ ↦ ?_) w
    · obtain ⟨u, huJ⟩ := hJ_ne
      exact ⟨u, Finset.mem_univ u, by simp [(Finset.mem_filter.mp (hJ_ssub.1 huJ)).2, huJ]⟩
    · by_cases hw : w₀ = v
      · subst hw; obtain ⟨u, hu_mem, huJ⟩ := Finset.exists_of_ssubset hJ_ssub
        exact ⟨u, Finset.mem_univ u, by simp [(Finset.mem_filter.mp hu_mem).2, huJ]⟩
      · obtain ⟨u, rfl⟩ := hi w₀; exact ⟨u, Finset.mem_univ u, by simp [hw]⟩
  rw [himg, Finset.card_univ, Fintype.card_fin]
/-- Canonicalized $i$-vertex gluing operation along a partition $\pi$ of $\mathrm{Fin}\, r$. -/
def glueIVerticesByPartition {p r : ℕ} (i : Fin p → Fin r)
    (π : Finpartition (Finset.univ : Finset (Fin r))) :
    Fin p → Fin #(Finset.univ.image (fun u ↦ π.part (i u))) :=
  canonicalizeSeq (fun u ↦ π.part (i u))
theorem glueIVerticesByPartition_def {p r : ℕ} (i : Fin p → Fin r)
    (π : Finpartition (Finset.univ : Finset (Fin r))) :
    glueIVerticesByPartition i π = canonicalizeSeq (fun u ↦ π.part (i u)) := by rfl
theorem isCanonicalSeq_glueIVerticesByPartition {p r : ℕ} (i : Fin p → Fin r)
    (π : Finpartition (Finset.univ : Finset (Fin r))) :
    IsCanonicalSeq (glueIVerticesByPartition i π) := isCanonicalSeq_canonicalizeSeq _
@[simp, grind =]
theorem glueIVerticesByPartition_eq_iff {p r : ℕ} (i : Fin p → Fin r)
    (π : Finpartition (Finset.univ : Finset (Fin r))) (u₁ u₂ : Fin p) :
    glueIVerticesByPartition i π u₁ = glueIVerticesByPartition i π u₂ ↔
      π.part (i u₁) = π.part (i u₂) := canonicalizeSeq_eq_iff _ u₁ u₂
theorem card_image_part_comp_eq {p r : ℕ} {i : Fin p → Fin r} (hi : Function.Surjective i)
    (π : Finpartition (Finset.univ : Finset (Fin r))) :
    #(Finset.univ.image (fun u ↦ π.part (i u))) = #π.parts := by
  congr 1; ext B; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ π.part_mem.mpr (Finset.mem_univ _), fun hB ↦
    let ⟨b, _, hb⟩ := π.part_surjOn hB; let ⟨u, hu⟩ := hi b; ⟨u, hu ▸ hb⟩⟩
/-- Balanced moment graph class $\Delta^{(1)}(p; \alpha)$. -/
def IsBalancedMomentGraph {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) : Prop :=
  ∀ a b, upEdgeMult i α a b = downEdgeMult i α a b
theorem isBalancedMomentGraph_def {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    IsBalancedMomentGraph i α = ∀ a b, upEdgeMult i α a b = downEdgeMult i α a b := by rfl
@[simp, grind =]
theorem isBalancedMomentGraph_iff {p m n : ℕ} {i : Fin p → Fin n} {α : Fin p → Fin m} :
    IsBalancedMomentGraph i α ↔ ∀ a b, upEdgeMult i α a b = downEdgeMult i α a b := by rfl
instance instDecidableIsBalancedMomentGraph {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) : Decidable (IsBalancedMomentGraph i α) := by
  rw [isBalancedMomentGraph_def]; infer_instance
/-- Unbalanced moment graph class $\Delta^{(2)}(p; \alpha)$. -/
def IsUnbalancedMomentGraph {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) : Prop :=
  ¬ IsBalancedMomentGraph i α
theorem isUnbalancedMomentGraph_def {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    IsUnbalancedMomentGraph i α = ¬ IsBalancedMomentGraph i α := by rfl
@[simp, grind =]
theorem isUnbalancedMomentGraph_iff {p m n : ℕ} {i : Fin p → Fin n} {α : Fin p → Fin m} :
    IsUnbalancedMomentGraph i α ↔ ¬ IsBalancedMomentGraph i α := by rfl
instance instDecidableIsUnbalancedMomentGraph {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) : Decidable (IsUnbalancedMomentGraph i α) := by
  rw [isUnbalancedMomentGraph_def]; infer_instance
/-- Reduced undirected edge multiplicity $e(a, b) = e_u(a, b)$. -/
def reducedEdgeMult {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (a : Fin m)
    (b : Fin n) : ℕ := upEdgeMult i α a b
theorem reducedEdgeMult_def {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (a : Fin m)
    (b : Fin n) : reducedEdgeMult i α a b = upEdgeMult i α a b := by rfl
theorem IsBalancedMomentGraph.reducedEdgeMult_eq_downEdgeMult {p m n : ℕ} {i : Fin p → Fin n}
    {α : Fin p → Fin m} (h : IsBalancedMomentGraph i α) (a : Fin m) (b : Fin n) :
    reducedEdgeMult i α a b = downEdgeMult i α a b := h a b
/-- Gluing $i$-vertices along any partition preserves the balanced moment graph property. -/
theorem IsBalancedMomentGraph.glueIVerticesByPartition {p m r : ℕ} {i : Fin p → Fin r}
    {α : Fin p → Fin m} (h : IsBalancedMomentGraph i α)
    (π : Finpartition (Finset.univ : Finset (Fin r))) :
    IsBalancedMomentGraph (Papers.arxiv_2610_33687.glueIVerticesByPartition i π) α := by
  let g := Papers.arxiv_2610_33687.glueIVerticesByPartition i π
  intro a b'; obtain ⟨u₀, rfl⟩ := (isCanonicalSeq_glueIVerticesByPartition i π).1 b'
  let B : Finset (Fin r) := π.part (i u₀)
  have hmem_iff : ∀ u : Fin p, g u = g u₀ ↔ i u ∈ B := fun u ↦ by
    rw [glueIVerticesByPartition_eq_iff, π.part_eq_iff_mem (π.part_mem.mpr (Finset.mem_univ _))]
  have hdown : downEdgeMult g α a (g u₀) = ∑ v ∈ B, downEdgeMult i α a v := by
    simp only [downEdgeMult_def, hmem_iff]; rw [← Finset.card_biUnion]
    · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨ha, huB⟩ ↦ ⟨i u, huB, ha, rfl⟩, fun ⟨v, hvB, ha, huv⟩ ↦ ⟨ha, huv ▸ hvB⟩⟩
    · intro v₁ _ v₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
      exact hne ((Finset.mem_filter.mp hu₁).2.2.symm.trans (Finset.mem_filter.mp hu₂).2.2)
  have hup : upEdgeMult g α a (g u₀) = ∑ v ∈ B, upEdgeMult i α a v := by
    simp only [upEdgeMult_def, hmem_iff]; rw [← Finset.card_biUnion]
    · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨ha, huB⟩ ↦ ⟨i u, huB, ha, rfl⟩, fun ⟨v, hvB, ha, huv⟩ ↦ ⟨ha, huv ▸ hvB⟩⟩
    · intro v₁ _ v₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
      exact hne ((Finset.mem_filter.mp hu₁).2.2.symm.trans (Finset.mem_filter.mp hu₂).2.2)
  change upEdgeMult g α a (g u₀) = downEdgeMult g α a (g u₀)
  rw [hup, hdown]; exact Finset.sum_congr rfl fun v _ ↦ h a v
/-- Adjacency relation for `simplifiedGraph i α`. -/
@[expose] def simplifiedGraphAdj {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    ↥(Finset.univ.image α) ⊕ ↥(Finset.univ.image i) →
      ↥(Finset.univ.image α) ⊕ ↥(Finset.univ.image i) → Prop
  | Sum.inl a, Sum.inr b => 0 < downEdgeMult i α a.1 b.1 + upEdgeMult i α a.1 b.1
  | Sum.inr b, Sum.inl a => 0 < downEdgeMult i α a.1 b.1 + upEdgeMult i α a.1 b.1
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False
/-- Simplified bipartite graph $g^{\mathrm{simp}}(i, \alpha)$ on visited vertices. -/
@[expose] def simplifiedGraph {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    SimpleGraph (↥(Finset.univ.image α) ⊕ ↥(Finset.univ.image i)) where
  Adj := simplifiedGraphAdj i α
  symm := ⟨fun {x y} h ↦ by rcases x with a | b <;> rcases y with a' | b' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with a | b <;> exact h⟩
instance instDecidableRelSimplifiedGraphAdj {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) : DecidableRel (simplifiedGraph i α).Adj := fun x y ↦ by
  rcases x with a | b <;> rcases y with a' | b'
  · exact instDecidableFalse
  · exact Nat.decLt _ _
  · exact Nat.decLt _ _
  · exact instDecidableFalse
@[simp, grind =]
theorem simplifiedGraph_adj_inl_inr {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (a : ↥(Finset.univ.image α)) (b : ↥(Finset.univ.image i)) :
    (simplifiedGraph i α).Adj (Sum.inl a) (Sum.inr b) ↔
      0 < downEdgeMult i α a.1 b.1 + upEdgeMult i α a.1 b.1 := Iff.rfl
@[simp, grind =]
theorem simplifiedGraph_adj_inr_inl {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (b : ↥(Finset.univ.image i)) (a : ↥(Finset.univ.image α)) :
    (simplifiedGraph i α).Adj (Sum.inr b) (Sum.inl a) ↔
      0 < downEdgeMult i α a.1 b.1 + upEdgeMult i α a.1 b.1 := Iff.rfl
@[simp]
theorem simplifiedGraph_not_adj_inl_inl {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (a a' : ↥(Finset.univ.image α)) : ¬ (simplifiedGraph i α).Adj (Sum.inl a) (Sum.inl a') := id
@[simp]
theorem simplifiedGraph_not_adj_inr_inr {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (b b' : ↥(Finset.univ.image i)) : ¬ (simplifiedGraph i α).Adj (Sum.inr b) (Sum.inr b') := id
/-- Leading-order tree moment graph class $\Delta_0^{(1)}(p; \alpha)$. -/
def IsLeadingTreeMomentGraph {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) : Prop :=
  IsBalancedMomentGraph i α ∧ (∀ a b, upEdgeMult i α a b ≤ 1) ∧ (simplifiedGraph i α).IsAcyclic
theorem isLeadingTreeMomentGraph_def {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    IsLeadingTreeMomentGraph i α = (IsBalancedMomentGraph i α ∧
      (∀ a b, upEdgeMult i α a b ≤ 1) ∧ (simplifiedGraph i α).IsAcyclic) := by rfl
@[simp, grind =]
theorem isLeadingTreeMomentGraph_iff {p m n : ℕ} {i : Fin p → Fin n} {α : Fin p → Fin m} :
    IsLeadingTreeMomentGraph i α ↔ IsBalancedMomentGraph i α ∧
      (∀ a b, upEdgeMult i α a b ≤ 1) ∧ (simplifiedGraph i α).IsAcyclic := by rfl
/-- Subset $\mathcal{C}_{s,p}^{(1)} \subseteq \mathcal{C}_{s,p}$. -/
noncomputable def leadingCanonicalSeqFinset (s p : ℕ) : Finset (Fin p → Fin s) :=
  @Finset.filter _
    (fun α ↦ ∃ i ∈ canonicalSeqFinset (p + 1 - s) p, IsLeadingTreeMomentGraph i α)
    (Classical.decPred _) (canonicalSeqFinset s p)
theorem leadingCanonicalSeqFinset_def (s p : ℕ) : leadingCanonicalSeqFinset s p = @Finset.filter _
    (fun α ↦ ∃ i ∈ canonicalSeqFinset (p + 1 - s) p, IsLeadingTreeMomentGraph i α)
    (Classical.decPred _) (canonicalSeqFinset s p) := by rfl
@[simp, grind =]
theorem mem_leadingCanonicalSeqFinset {s p : ℕ} {α : Fin p → Fin s} :
    α ∈ leadingCanonicalSeqFinset s p ↔ α ∈ canonicalSeqFinset s p ∧
      ∃ i ∈ canonicalSeqFinset (p + 1 - s) p, IsLeadingTreeMomentGraph i α := by
  rw [leadingCanonicalSeqFinset_def, @Finset.mem_filter]
theorem leadingCanonicalSeqFinset_subset_canonicalSeqFinset (s p : ℕ) :
    leadingCanonicalSeqFinset s p ⊆ canonicalSeqFinset s p := fun _ hα ↦
  (mem_leadingCanonicalSeqFinset.mp hα).1

end MomentGraphs

section CanonicalExpectations

/-- Canonical i.i.d. product probability measure on `(Fin m × Fin n) → Ω`. -/
noncomputable def iidMatrixMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m n : ℕ) : Measure (Fin m × Fin n → Ω) := Measure.pi fun _ : Fin m × Fin n ↦ P
theorem iidMatrixMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m n : ℕ) :
    iidMatrixMeasure P m n = Measure.pi fun _ : Fin m × Fin n ↦ P := by rfl
instance instIsProbabilityMeasureIidMatrixMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m n : ℕ) : IsProbabilityMeasure (iidMatrixMeasure P m n) := by
  rw [iidMatrixMeasure_def]; infer_instance
/-- Canonical closed-walk expectation $E(i, \alpha)$. -/
noncomputable def walkEntryMoment {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) : ℂ :=
  ∫ ω : Fin m × Fin n → Ω, ∏ t : Fin p, star (ξ (ω (α t, i t))) *
    ξ (ω (α (finRotate p t), i t)) ∂iidMatrixMeasure P m n
theorem walkEntryMoment_def {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    walkEntryMoment ξ P i α = ∫ ω : Fin m × Fin n → Ω, ∏ t : Fin p,
      star (ξ (ω (α t, i t))) * ξ (ω (α (finRotate p t), i t)) ∂iidMatrixMeasure P m n := by rfl
/-- Canonical single-factor trace moment $S_n(\alpha)$. -/
noncomputable def singleFactorMoment {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    (n : ℕ) {p m : ℕ} (α : Fin p → Fin m) : ℂ :=
  ∫ ω : Fin m × Fin n → Ω, ((List.ofFn fun t : Fin p ↦
    rankOneHermitian (fun b : Fin n ↦ ξ (ω (α t, b)))).prod).trace
      ∂iidMatrixMeasure P m n
theorem singleFactorMoment_def {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    (n : ℕ) {p m : ℕ} (α : Fin p → Fin m) :
    singleFactorMoment ξ P n α = ∫ ω : Fin m × Fin n → Ω, ((List.ofFn fun t : Fin p ↦
      rankOneHermitian (fun b : Fin n ↦ ξ (ω (α t, b)))).prod).trace
        ∂iidMatrixMeasure P m n := by rfl
/-- Canonical joint closed-walk expectation $E'(i, \alpha; j, \beta)$. -/
noncomputable def jointWalkEntryMoment {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (j : Fin p → Fin n)
    (β : Fin p → Fin m) : ℂ :=
  ∫ ω : Fin m × Fin n → Ω, ∏ t : Fin p,
    star (ξ (ω (α t, i t))) * ξ (ω (α (finRotate p t), i t)) *
      (star (ξ (ω (β t, j t))) * ξ (ω (β (finRotate p t), j t))) ∂iidMatrixMeasure P m n
theorem jointWalkEntryMoment_def {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (j : Fin p → Fin n) (β : Fin p → Fin m) :
    jointWalkEntryMoment ξ P i α j β = ∫ ω : Fin m × Fin n → Ω, ∏ t : Fin p,
      star (ξ (ω (α t, i t))) * ξ (ω (α (finRotate p t), i t)) *
        (star (ξ (ω (β t, j t))) * ξ (ω (β (finRotate p t), j t)))
        ∂iidMatrixMeasure P m n := by rfl
private lemma aemeasurable_coord_iid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m n : ℕ} {ξ : Ω → ℂ} (hξ : AEStronglyMeasurable ξ P)
    (idx : Fin m × Fin n) :
    AEStronglyMeasurable (fun ω : Fin m × Fin n → Ω ↦ ξ (ω idx)) (iidMatrixMeasure P m n) := by
  rw [iidMatrixMeasure_def]
  exact hξ.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ idx)
private lemma prod_walk_eq_prod_edgeMult {Ω : Type*} (ξ : Ω → ℂ) {p m n : ℕ}
    (i : Fin p → Fin n) (α : Fin p → Fin m) (ω : Fin m × Fin n → Ω) :
    (∏ t : Fin p, star (ξ (ω (α t, i t))) * ξ (ω (α (finRotate p t), i t))) =
      ∏ idx : Fin m × Fin n, star (ξ (ω idx)) ^ downEdgeMult i α idx.1 idx.2 *
        ξ (ω idx) ^ upEdgeMult i α idx.1 idx.2 := by
  rw [Finset.prod_mul_distrib]
  have hdown : (∏ t : Fin p, star (ξ (ω (α t, i t)))) =
      ∏ idx : Fin m × Fin n, star (ξ (ω idx)) ^ downEdgeMult i α idx.1 idx.2 := by
    let f : Fin p → Fin m × Fin n := fun t ↦ (α t, i t)
    rw [← Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin p))) f
      (fun t ↦ star (ξ (ω (α t, i t))))]; refine Finset.prod_congr rfl fun idx _ ↦ ?_
    have hcon : (∏ x ∈ Finset.univ.filter (fun x : Fin p ↦ f x = idx),
        star (ξ (ω (α x, i x)))) =
        ∏ _x ∈ Finset.univ.filter (fun x : Fin p ↦ f x = idx), star (ξ (ω idx)) :=
      Finset.prod_congr rfl fun x hx ↦ by
        have hfx := (Finset.mem_filter.mp hx).2; simp only [f, Prod.ext_iff] at hfx
        rw [hfx.1, hfx.2]
    rw [hcon, Finset.prod_const]; rfl
  have hup : (∏ t : Fin p, ξ (ω (α (finRotate p t), i t))) =
      ∏ idx : Fin m × Fin n, ξ (ω idx) ^ upEdgeMult i α idx.1 idx.2 := by
    let f : Fin p → Fin m × Fin n := fun t ↦ (α (finRotate p t), i t)
    rw [← Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin p))) f
      (fun t ↦ ξ (ω (α (finRotate p t), i t)))]; refine Finset.prod_congr rfl fun idx _ ↦ ?_
    have hcon : (∏ x ∈ Finset.univ.filter (fun x : Fin p ↦ f x = idx),
        ξ (ω (α (finRotate p x), i x))) =
        ∏ _x ∈ Finset.univ.filter (fun x : Fin p ↦ f x = idx), ξ (ω idx) :=
      Finset.prod_congr rfl fun x hx ↦ by
        have hfx := (Finset.mem_filter.mp hx).2; simp only [f, Prod.ext_iff] at hfx
        rw [hfx.1, hfx.2]
    rw [hcon, Finset.prod_const]; rfl
  rw [hdown, hup, ← Finset.prod_mul_distrib]
private lemma prod_jointWalk_eq_prod_edgeMult {Ω : Type*} (ξ : Ω → ℂ) {p m n : ℕ}
    (i : Fin p → Fin n) (α : Fin p → Fin m) (j : Fin p → Fin n) (β : Fin p → Fin m)
    (ω : Fin m × Fin n → Ω) :
    (∏ t : Fin p, star (ξ (ω (α t, i t))) * ξ (ω (α (finRotate p t), i t)) *
      (star (ξ (ω (β t, j t))) * ξ (ω (β (finRotate p t), j t)))) =
      ∏ idx : Fin m × Fin n,
        star (ξ (ω idx)) ^ (downEdgeMult i α idx.1 idx.2 + downEdgeMult j β idx.1 idx.2) *
          ξ (ω idx) ^ (upEdgeMult i α idx.1 idx.2 + upEdgeMult j β idx.1 idx.2) := by
  rw [Finset.prod_mul_distrib, prod_walk_eq_prod_edgeMult ξ i α ω,
    prod_walk_eq_prod_edgeMult ξ j β ω, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun idx _ ↦ by rw [pow_add, pow_add]; ring
private lemma integrable_edgeMult_prod_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℂ} (hξ : IsAdmissibleBaseEntry ξ P) {m n : ℕ}
    (d u : Fin m × Fin n → ℕ) : Integrable (fun ω : Fin m × Fin n → Ω ↦
      ∏ idx : Fin m × Fin n, star (ξ (ω idx)) ^ d idx * ξ (ω idx) ^ u idx)
      (iidMatrixMeasure P m n) := by
  rw [iidMatrixMeasure_def]; exact Integrable.fintype_prod_dep (E := fun _ ↦ Ω) (μ := fun _ ↦ P)
    (f := fun idx x ↦ star (ξ x) ^ d idx * ξ x ^ u idx) fun idx ↦
    hξ.integrable_conj_pow_mul_pow (d idx) (u idx)
private lemma integrable_walkTerm_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℂ} (hξ : IsAdmissibleBaseEntry ξ P) {p m n : ℕ}
    (i : Fin p → Fin n) (α : Fin p → Fin m) : Integrable (fun ω : Fin m × Fin n → Ω ↦
      ∏ t : Fin p, star (ξ (ω (α t, i t))) * ξ (ω (α (finRotate p t), i t)))
      (iidMatrixMeasure P m n) := by
  simp_rw [prod_walk_eq_prod_edgeMult]; exact integrable_edgeMult_prod_iid hξ _ _
private lemma integrable_jointWalkTerm_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℂ} (hξ : IsAdmissibleBaseEntry ξ P) {p m n : ℕ}
    (i : Fin p → Fin n) (α : Fin p → Fin m) (j : Fin p → Fin n) (β : Fin p → Fin m) :
    Integrable (fun ω : Fin m × Fin n → Ω ↦
      ∏ t : Fin p, star (ξ (ω (α t, i t))) * ξ (ω (α (finRotate p t), i t)) *
        (star (ξ (ω (β t, j t))) * ξ (ω (β (finRotate p t), j t))))
      (iidMatrixMeasure P m n) := by
  simp_rw [prod_jointWalk_eq_prod_edgeMult]; exact integrable_edgeMult_prod_iid hξ _ _
/-- For $p \ge 1$ and an admissible base entry $\xi$, $S_n(\alpha) = \sum_i E(i, \alpha)$. -/
theorem singleFactorMoment_eq_sum_walkEntryMoment {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {n p m : ℕ}
    (hp : 1 ≤ p) (α : Fin p → Fin m) :
    singleFactorMoment ξ P n α = ∑ i : Fin p → Fin n, walkEntryMoment ξ P i α := by
  rw [singleFactorMoment_def]; simp_rw [trace_listProd_rankOneHermitian hp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_walkTerm_iid hξ i α]; simp_rw [walkEntryMoment_def]
/-- Factorization of $E(i, \alpha)$ across i.i.d. entries. -/
theorem walkEntryMoment_eq_prod {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) : walkEntryMoment ξ P i α = ∏ a : Fin m, ∏ b : Fin n,
      ∫ ω, star (ξ ω) ^ downEdgeMult i α a b * ξ ω ^ upEdgeMult i α a b ∂P := by
  rw [walkEntryMoment_def, iidMatrixMeasure_def]; simp_rw [prod_walk_eq_prod_edgeMult]
  let f : (Fin m × Fin n) → Ω → ℂ :=
    fun idx x ↦ star (ξ x) ^ downEdgeMult i α idx.1 idx.2 * ξ x ^ upEdgeMult i α idx.1 idx.2
  calc
    (∫ ω : Fin m × Fin n → Ω, ∏ idx, f idx (ω idx) ∂Measure.pi fun _ ↦ P) =
        ∏ idx : Fin m × Fin n, ∫ x, f idx x ∂P := MeasureTheory.integral_fintype_prod_eq_prod f
    _ = ∏ a : Fin m, ∏ b : Fin n,
          ∫ ω, star (ξ ω) ^ downEdgeMult i α a b * ξ ω ^ upEdgeMult i α a b ∂P :=
      Fintype.prod_prod_type _
/-- Factorization of $E'(i, \alpha; j, \beta)$ across i.i.d. entries. -/
theorem jointWalkEntryMoment_eq_prod {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) (j : Fin p → Fin n) (β : Fin p → Fin m) :
    jointWalkEntryMoment ξ P i α j β = ∏ a : Fin m, ∏ b : Fin n,
      ∫ ω, star (ξ ω) ^ (downEdgeMult i α a b + downEdgeMult j β a b) *
        ξ ω ^ (upEdgeMult i α a b + upEdgeMult j β a b) ∂P := by
  rw [jointWalkEntryMoment_def, iidMatrixMeasure_def]; simp_rw [prod_jointWalk_eq_prod_edgeMult]
  let f : (Fin m × Fin n) → Ω → ℂ := fun idx x ↦
    star (ξ x) ^ (downEdgeMult i α idx.1 idx.2 + downEdgeMult j β idx.1 idx.2) *
      ξ x ^ (upEdgeMult i α idx.1 idx.2 + upEdgeMult j β idx.1 idx.2)
  calc
    (∫ ω : Fin m × Fin n → Ω, ∏ idx, f idx (ω idx) ∂Measure.pi fun _ ↦ P) =
        ∏ idx : Fin m × Fin n, ∫ x, f idx x ∂P := MeasureTheory.integral_fintype_prod_eq_prod f
    _ = ∏ a : Fin m, ∏ b : Fin n,
          ∫ ω, star (ξ ω) ^ (downEdgeMult i α a b + downEdgeMult j β a b) *
            ξ ω ^ (upEdgeMult i α a b + upEdgeMult j β a b) ∂P :=
      Fintype.prod_prod_type _
private lemma identDistrib_family_iid {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] {n k m : ℕ} {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) (hξ : IsAdmissibleBaseEntry ξ P) :
    IdentDistrib (fun ω (idx : Fin m × Fin k × Fin n) ↦ y idx.1 idx.2.1 idx.2.2 ω)
      (fun (ω : Fin k → (Fin m × Fin n → Ω)) (idx : Fin m × Fin k × Fin n) ↦
        ξ (ω idx.2.1 (idx.1, idx.2.2)))
      P (Measure.pi fun _ : Fin k ↦ iidMatrixMeasure P m n) := by
  let Q := Measure.pi fun _ : Fin k ↦ iidMatrixMeasure P m n
  let Y₀ : (Fin m × Fin k × Fin n) → (Fin k → (Fin m × Fin n → Ω)) → ℂ :=
    fun idx ω ↦ ξ (ω idx.2.1 (idx.1, idx.2.2))
  have hmY₀ : ∀ idx, AEStronglyMeasurable (Y₀ idx) Q := fun idx ↦
    (aemeasurable_coord_iid P hξ.aestronglyMeasurable (idx.1, idx.2.2)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ idx.2.1)
  have hmap_eval : ∀ (p : Fin k × (Fin m × Fin n)), Q.map (fun ω ↦ ξ (ω p.1 p.2)) = P.map ξ :=
    fun p ↦ by
      have hmp1 := measurePreserving_eval (fun _ : Fin k ↦ iidMatrixMeasure P m n) p.1
      have hmp2 := measurePreserving_eval (fun _ : Fin m × Fin n ↦ P) p.2
      have hm1 : AEMeasurable (fun f : Fin m × Fin n → Ω ↦ ξ (f p.2))
          (Q.map (Function.eval p.1)) := by
        rw [hmp1.map_eq]; exact (aemeasurable_coord_iid P hξ.aestronglyMeasurable p.2).aemeasurable
      have hm2 : AEMeasurable ξ
          ((Measure.pi fun _ : Fin m × Fin n ↦ P).map (Function.eval p.2)) := by
        rw [hmp2.map_eq]; exact hξ.aestronglyMeasurable.aemeasurable
      rw [show (fun ω : Fin k → (Fin m × Fin n → Ω) ↦ ξ (ω p.1 p.2)) =
          (fun f : Fin m × Fin n → Ω ↦ ξ (f p.2)) ∘ Function.eval p.1 from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hm1 hmp1.measurable.aemeasurable, hmp1.map_eq,
        iidMatrixMeasure_def, show (fun f : Fin m × Fin n → Ω ↦ ξ (f p.2)) =
          ξ ∘ Function.eval p.2 from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hm2 hmp2.measurable.aemeasurable, hmp2.map_eq]
  have hindY₀ : iIndepFun Y₀ Q := by
    let e : (Fin m × Fin k × Fin n) ≃ (Fin k × (Fin m × Fin n)) :=
      ⟨fun idx ↦ (idx.2.1, (idx.1, idx.2.2)), fun p ↦ (p.2.1, p.1, p.2.2),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    let Z : (Fin k × (Fin m × Fin n)) → (Fin k → (Fin m × Fin n → Ω)) → ℂ :=
      fun p ω ↦ ξ (ω p.1 p.2)
    have hZ_ind : iIndepFun Z Q := by
      refine (iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ (hmY₀ (e.symm p)).aemeasurable)).mpr ?_
      have hind_pi : iIndepFun (fun q : Fin m × Fin n ↦ fun f : Fin m × Fin n → Ω ↦ ξ (f q))
          (iidMatrixMeasure P m n) := by
        rw [iidMatrixMeasure_def]
        exact iIndepFun_pi (X := fun _ ↦ ξ) fun _ ↦ hξ.aestronglyMeasurable.aemeasurable
      have hcoord : (iidMatrixMeasure P m n).map (fun (f : Fin m × Fin n → Ω) q ↦ ξ (f q)) =
          Measure.pi fun _ : Fin m × Fin n ↦ P.map ξ := by
        rw [hind_pi.map_fun_eq_pi_map fun q ↦
          (aemeasurable_coord_iid P hξ.aestronglyMeasurable q).aemeasurable]
        congr 1; ext q; rw [iidMatrixMeasure_def]
        have hmp := measurePreserving_eval (fun _ : Fin m × Fin n ↦ P) q
        have hmq : AEMeasurable ξ
            ((Measure.pi fun _ : Fin m × Fin n ↦ P).map (Function.eval q)) := by
          rw [hmp.map_eq]; exact hξ.aestronglyMeasurable.aemeasurable
        rw [show (fun f : Fin m × Fin n → Ω ↦ ξ (f q)) = ξ ∘ Function.eval q from rfl,
          ← AEMeasurable.map_map_of_aemeasurable hmq hmp.measurable.aemeasurable, hmp.map_eq]
      have hmap_k : Q.map (fun ω l q ↦ ξ (ω l q)) =
          Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m × Fin n ↦ P.map ξ := by
        have hcomp := Measure.pi_map_pi (μ := fun _ : Fin k ↦ iidMatrixMeasure P m n)
          (f := fun (_ : Fin k) (f : Fin m × Fin n → Ω) q ↦ ξ (f q))
          (fun _ ↦ aemeasurable_pi_iff.mpr fun q ↦
            (aemeasurable_coord_iid P hξ.aestronglyMeasurable q).aemeasurable)
        simpa only [Q, hcoord] using hcomp
      have hmap_eq : Q.map (fun ω p ↦ Z p ω) =
          Measure.pi fun _ : Fin k × (Fin m × Fin n) ↦ P.map ξ := by
        refine (Measure.pi_eq fun s hs ↦ ?_).symm
        have hmZ : AEMeasurable (fun ω p ↦ Z p ω) Q :=
          aemeasurable_pi_iff.mpr fun p ↦ (hmY₀ (e.symm p)).aemeasurable
        rw [Measure.map_apply_of_aemeasurable hmZ (MeasurableSet.univ_pi hs)]
        let s' : Fin k → Set (Fin m × Fin n → ℂ) := fun l ↦ Set.univ.pi fun q ↦ s (l, q)
        have hs' : ∀ l, MeasurableSet (s' l) := fun l ↦ MeasurableSet.univ_pi fun q ↦ hs (l, q)
        have hpre : (fun ω p ↦ Z p ω) ⁻¹' (Set.univ.pi s) =
            (fun ω l q ↦ ξ (ω l q)) ⁻¹' (Set.univ.pi s') := by ext ω; simp [s', Z, Set.mem_pi]
        have hm_k : AEMeasurable (fun ω l q ↦ ξ (ω l q)) Q := aemeasurable_pi_iff.mpr fun l ↦
          aemeasurable_pi_iff.mpr fun q ↦
            (aemeasurable_coord_iid P hξ.aestronglyMeasurable
              q).aemeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ l)
        rw [hpre, ← Measure.map_apply_of_aemeasurable hm_k (MeasurableSet.univ_pi hs'),
          hmap_k, Measure.pi_pi]
        simp_rw [s', Measure.pi_pi, Fintype.prod_prod_type]
      have hZ_eq : (fun ω i ↦ Y₀ (e.symm i) ω) = (fun ω p ↦ Z p ω) := rfl
      rw [hZ_eq, hmap_eq]; congr 1; ext1 p; exact (hmap_eval p).symm
    exact hZ_ind.precomp e.injective
  have hident : ∀ idx : Fin m × Fin k × Fin n,
      IdentDistrib (fun ω ↦ y idx.1 idx.2.1 idx.2.2 ω) (Y₀ idx) P Q := fun idx ↦
    (hy.ident idx.1 idx.2.1 idx.2.2).trans
      ⟨hξ.aestronglyMeasurable.aemeasurable, (hmY₀ idx).aemeasurable,
        (hmap_eval (idx.2.1, (idx.1, idx.2.2))).symm⟩
  exact IdentDistrib.pi hident hy.indep hindY₀
/-- Expectation of the $p$-th trace moment ($p \ge 1$) of $M_{n,k,m}$ for an i.i.d. admissible
base copy family. -/
theorem integral_trace_tensorSampleCov_pow_eq_sum_singleFactorMoment {Ω : Type*}
    [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsAdmissibleBaseEntry ξ P) {n k m p : ℕ} (hp : 1 ≤ p) (τ : ℕ → ℝ)
    {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P) :
    ∫ ω, (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P =
      ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t) : ℂ)) * (singleFactorMoment ξ P n α) ^ k := by
  simp_rw [trace_tensorSampleCov_pow_eq_sum hp]
  let Q := Measure.pi fun _ : Fin k ↦ iidMatrixMeasure P m n
  have hid := identDistrib_family_iid hy hξ
  let T : (Fin p → Fin m) → Fin k → ((Fin m × Fin k × Fin n) → ℂ) → ℂ := fun α l w ↦
    ((List.ofFn fun t : Fin p ↦ rankOneHermitian (fun b ↦ w (α t, l, b))).prod).trace
  let G : ((Fin m × Fin k × Fin n) → ℂ) → ℂ := fun w ↦
    ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t) : ℂ)) * ∏ l : Fin k, T α l w
  have hT_cont : ∀ α l, Continuous (T α l) := fun α l ↦ by
    simp_rw [T, trace_listProd_rankOneHermitian hp]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetProd _ fun t _ ↦
      (continuous_star.comp (continuous_apply _)).mul (continuous_apply _)
  have hG_cont : Continuous G := continuous_finsetSum _ fun α _ ↦
    Continuous.mul continuous_const (continuous_finsetProd _ fun l _ ↦ hT_cont α l)
  have heq_int := (hid.comp hG_cont.measurable).integral_eq
  dsimp only [Function.comp_def, G, T] at heq_int; rw [heq_int]
  let F : (Fin p → Fin m) → (Fin m × Fin n → Ω) → ℂ := fun α f ↦
    ((List.ofFn fun t : Fin p ↦ rankOneHermitian (fun b ↦ ξ (f (α t, b)))).prod).trace
  have hslice : ∀ α, Integrable (F α) (iidMatrixMeasure P m n) := fun α ↦ by
    simp_rw [F, trace_listProd_rankOneHermitian hp]
    exact integrable_finsetSum _ fun i _ ↦ integrable_walkTerm_iid hξ i α
  have hprod_int : ∀ α, Integrable (fun ω : Fin k → (Fin m × Fin n → Ω) ↦
      ∏ l : Fin k, F α (ω l)) Q := fun α ↦
    Integrable.fintype_prod_dep (E := fun _ ↦ Fin m × Fin n → Ω)
      (μ := fun _ ↦ iidMatrixMeasure P m n) (fun _ ↦ hslice α)
  rw [integral_finsetSum _ fun α _ ↦ (hprod_int α).const_mul _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [integral_const_mul]; congr 1
  have hQ := MeasureTheory.integral_fintype_prod_eq_prod
    (E := fun _ ↦ Fin m × Fin n → Ω) (μ := fun _ ↦ iidMatrixMeasure P m n)
    (fun (_ : Fin k) f ↦ F α f)
  change (∫ ω : Fin k → (Fin m × Fin n → Ω), ∏ l : Fin k, F α (ω l) ∂Q) = _
  rw [hQ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
/-- Second-moment trace expansion for $p \ge 1$ under an i.i.d.
admissible base copy family. -/
theorem integral_trace_tensorSampleCov_pow_mul_self_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    {n k m p : ℕ} (hp : 1 ≤ p) (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) :
    ∫ ω, (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace *
        (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P =
      ∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m,
        (∏ t : Fin p, (τ (α t) * τ (β t) : ℂ)) *
          (∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n, jointWalkEntryMoment ξ P i α j β) ^ k := by
  simp_rw [trace_tensorSampleCov_pow_eq_sum hp]
  let Q := Measure.pi fun _ : Fin k ↦ iidMatrixMeasure P m n
  have hid := identDistrib_family_iid hy hξ
  let T : (Fin p → Fin m) → Fin k → ((Fin m × Fin k × Fin n) → ℂ) → ℂ := fun α l w ↦
    ((List.ofFn fun t : Fin p ↦ rankOneHermitian (fun b ↦ w (α t, l, b))).prod).trace
  let G : ((Fin m × Fin k × Fin n) → ℂ) → ℂ := fun w ↦
    ∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m,
      (∏ t : Fin p, (τ (α t) * τ (β t) : ℂ)) * ∏ l : Fin k, (T α l w * T β l w)
  have hG_eq : ∀ w : (Fin m × Fin k × Fin n) → ℂ,
      (∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t) : ℂ)) * ∏ l : Fin k, T α l w) *
        (∑ β : Fin p → Fin m, (∏ t : Fin p, (τ (β t) : ℂ)) * ∏ l : Fin k, T β l w) = G w := by
    intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    calc
      ((∏ t, (τ (α t) : ℂ)) * ∏ l, T α l w) * ((∏ t, (τ (β t) : ℂ)) * ∏ l, T β l w) =
          ((∏ t, (τ (α t) : ℂ)) * ∏ t, (τ (β t) : ℂ)) * ((∏ l, T α l w) * ∏ l, T β l w) := by ring
      _ = (∏ t : Fin p, (τ (α t) * τ (β t) : ℂ)) * ∏ l : Fin k, (T α l w * T β l w) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hT_cont : ∀ α l, Continuous (T α l) := fun α l ↦ by
    simp_rw [T, trace_listProd_rankOneHermitian hp]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetProd _ fun t _ ↦
      (continuous_star.comp (continuous_apply _)).mul (continuous_apply _)
  have hG_cont : Continuous G := continuous_finsetSum _ fun α _ ↦ continuous_finsetSum _ fun β _ ↦
    Continuous.mul continuous_const
      (continuous_finsetProd _ fun l _ ↦ (hT_cont α l).mul (hT_cont β l))
  have heq_int : ∫ ω, G (fun idx ↦ y idx.1 idx.2.1 idx.2.2 ω) ∂P =
      ∫ ω, G (fun idx ↦ ξ (ω idx.2.1 (idx.1, idx.2.2))) ∂Q :=
    (hid.comp hG_cont.measurable).integral_eq
  have hlhs_eq :
      (∫ ω, (∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t) : ℂ)) *
          ∏ l : Fin k, ((List.ofFn fun t : Fin p ↦
            rankOneHermitian (fun b : Fin n ↦ y (α t) l b ω)).prod).trace) *
        (∑ β : Fin p → Fin m, (∏ t : Fin p, (τ (β t) : ℂ)) *
          ∏ l : Fin k, ((List.ofFn fun t : Fin p ↦
            rankOneHermitian (fun b : Fin n ↦ y (β t) l b ω)).prod).trace) ∂P) =
      ∫ ω, G (fun idx ↦ y idx.1 idx.2.1 idx.2.2 ω) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      hG_eq (fun idx ↦ y idx.1 idx.2.1 idx.2.2 ω))
  rw [hlhs_eq, heq_int]; dsimp only [G, T]
  let F : (Fin p → Fin m) → (Fin p → Fin m) → (Fin m × Fin n → Ω) → ℂ := fun α β f ↦
    ((List.ofFn fun t : Fin p ↦ rankOneHermitian (fun b ↦ ξ (f (α t, b)))).prod).trace *
      ((List.ofFn fun t : Fin p ↦ rankOneHermitian (fun b ↦ ξ (f (β t, b)))).prod).trace
  have hpair : ∀ α β, Integrable (F α β) (iidMatrixMeasure P m n) := fun α β ↦ by
    simp_rw [F, trace_listProd_rankOneHermitian hp, Finset.sum_mul, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    simp_rw [← Finset.prod_mul_distrib]; exact integrable_jointWalkTerm_iid hξ i α j β
  have hprod_int : ∀ α β, Integrable (fun ω : Fin k → (Fin m × Fin n → Ω) ↦
      ∏ l : Fin k, F α β (ω l)) Q := fun α β ↦
    Integrable.fintype_prod_dep (E := fun _ ↦ Fin m × Fin n → Ω)
      (μ := fun _ ↦ iidMatrixMeasure P m n) (fun _ ↦ hpair α β)
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦
    (hprod_int α β).const_mul _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum _ fun β _ ↦ (hprod_int α β).const_mul _]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [integral_const_mul]; congr 1
  have hQ := MeasureTheory.integral_fintype_prod_eq_prod
    (E := fun _ ↦ Fin m × Fin n → Ω) (μ := fun _ ↦ iidMatrixMeasure P m n)
    (fun (_ : Fin k) f ↦ F α β f)
  change (∫ ω : Fin k → (Fin m × Fin n → Ω), ∏ l : Fin k, F α β (ω l) ∂Q) = _
  rw [hQ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
  simp_rw [F, trace_listProd_rankOneHermitian hp, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_finsetSum _ fun j _ ↦ ?_]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [jointWalkEntryMoment_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun f ↦ (Finset.prod_mul_distrib).symm)
    · simp_rw [← Finset.prod_mul_distrib]; exact integrable_jointWalkTerm_iid hξ i α j β
  · simp_rw [← Finset.prod_mul_distrib]; exact integrable_jointWalkTerm_iid hξ i α j β
/-- Crossing-sequence remainder $R_{n,k,m}^{(p)}$. -/
noncomputable def crossingMomentRemainder {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ)
    (P : Measure Ω) (τ : ℕ → ℝ) (n k m p : ℕ) : ℂ :=
  ((n : ℂ) ^ k)⁻¹ * ∑ s ∈ Finset.Icc 1 p,
    ∑ α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p,
      (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, (τ (φ (α t)) : ℂ)) * (singleFactorMoment ξ P n α) ^ k
theorem crossingMomentRemainder_def {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ)
    (P : Measure Ω) (τ : ℕ → ℝ) (n k m p : ℕ) :
    crossingMomentRemainder ξ P τ n k m p = ((n : ℂ) ^ k)⁻¹ * ∑ s ∈ Finset.Icc 1 p,
      ∑ α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p,
        (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, (τ (φ (α t)) : ℂ)) *
          (singleFactorMoment ξ P n α) ^ k := by rfl
/-- Bracketed asymptotic main term for raw moments. -/
noncomputable def asymptoticMomentMainTerm (mSeq mTau : ℕ → ℝ) (c : ℝ) (n k p : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
    (∏ a : Fin s, mTau (seqDeg a α)) * (∏ a : Fin s, normMomentSum mSeq n (seqDeg a α)) ^ k
theorem asymptoticMomentMainTerm_def (mSeq mTau : ℕ → ℝ) (c : ℝ) (n k p : ℕ) :
    asymptoticMomentMainTerm mSeq mTau c n k p = ∑ s ∈ Finset.Icc 1 p, c ^ s *
      ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          (∏ a : Fin s, normMomentSum mSeq n (seqDeg a α)) ^ k := by rfl
/-- Bracketed asymptotic main term for the normalized sample covariance matrix. -/
noncomputable def normalizedMomentMainTerm (mSeq mTau : ℕ → ℝ) (c : ℝ) (n k p : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
    (∏ a : Fin s, mTau (seqDeg a α)) *
      (∏ a : Fin s, normMomentSum mSeq n (seqDeg a α) / (n : ℝ) ^ seqDeg a α) ^ k
theorem normalizedMomentMainTerm_def (mSeq mTau : ℕ → ℝ) (c : ℝ) (n k p : ℕ) :
    normalizedMomentMainTerm mSeq mTau c n k p = ∑ s ∈ Finset.Icc 1 p, c ^ s *
      ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          (∏ a : Fin s, normMomentSum mSeq n (seqDeg a α) / (n : ℝ) ^ seqDeg a α) ^ k := by rfl

end CanonicalExpectations

end Papers.arxiv_2610_33687
