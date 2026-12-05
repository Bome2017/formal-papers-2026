module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Souza, Wagner da Rocha, Carlile
   Lavor, "A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem",
   arXiv:2607.27213, https://arxiv.org/abs/2607.27213. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27213.Defs
public import Papers.arxiv_2607_27213.Lateration
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Real-Analyticity of Nondegenerate Lateration and Branch Embeddings

This module proves that on any open locus of nondegenerate `(p, r)` configurations, the local
`K`-lateration map `laterate` and the resulting recursive `branchEmbedding` depend
real-analytically on analytic parameters `(x₀, d)` (Remark
, `results.tex`).

## Main declarations

- `Papers.arxiv_2607_27213.analyticOnNhd_laterate`: Real-analyticity of `laterate` on any open
  locus of nondegenerate sphere intersections.
- `Papers.arxiv_2607_27213.analyticOnNhd_branchEmbedding`: Real-analyticity of
  `branchEmbedding` on any open nondegenerate parameter locus for analytic `(x₀, d)`.
-/

public section

namespace Papers.arxiv_2607_27213

section

open scoped Matrix

private def laterateFrame {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (x : EuclideanSpace ℝ (Fin K)) :
    Fin K → EuclideanSpace ℝ (Fin K) :=
  fun k ↦
    (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin K))
      (fun j : Fin (K - 1) ↦ p ⟨j.1 + 1, by lia⟩ - p ⟨0, hK⟩)
      (x - p ⟨0, hK⟩)) (finCongr (by lia) k)

private lemma laterateFrame_of_lt {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (x : EuclideanSpace ℝ (Fin K))
    {k : Fin K} (hk : k.1 < K - 1) :
    laterateFrame hK p x k = p ⟨k.1 + 1, by lia⟩ - p ⟨0, hK⟩ := by
  have hcast : finCongr (by lia) k = (⟨k.1, hk⟩ : Fin (K - 1)).castSucc := by
    ext
    rfl
  simp only [laterateFrame, hcast, Fin.snoc_castSucc]

private lemma laterateFrame_last {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (x : EuclideanSpace ℝ (Fin K)) :
    laterateFrame hK p x ⟨K - 1, by lia⟩ = x - p ⟨0, hK⟩ := by
  have hcast : finCongr (by lia) (⟨K - 1, by lia⟩ : Fin K) = Fin.last (K - 1) := by
    ext
    rfl
  simp only [laterateFrame, hcast, Fin.snoc_last]

private lemma laterateFrame_eq_update {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (w : EuclideanSpace ℝ (Fin K)) :
    laterateFrame hK p (p ⟨0, hK⟩ + w) =
      Function.update (laterateFrame hK p (p ⟨0, hK⟩)) ⟨K - 1, by lia⟩ w := by
  funext k
  by_cases hk : k.1 < K - 1
  · have hne : k ≠ ⟨K - 1, by lia⟩ := fun h ↦ by
      have h1 := congrArg Fin.val h
      dsimp at h1
      lia
    rw [Function.update_of_ne hne, laterateFrame_of_lt hK p _ hk, laterateFrame_of_lt hK p _ hk]
  · have hklast : k = ⟨K - 1, by lia⟩ := Fin.ext (by lia)
    rw [hklast, Function.update_self, laterateFrame_last, add_sub_cancel_left]

private lemma orientationDet_eq_basisDet {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (x : EuclideanSpace ℝ (Fin K)) :
    orientationDet hK p x =
      (EuclideanSpace.basisFun (Fin K) ℝ).toBasis.det (laterateFrame hK p x) :=
  orientationDet_def hK p x

private lemma sum_coord_smul_single {K : ℕ} (w : EuclideanSpace ℝ (Fin K)) :
    ∑ k : Fin K, w.ofLp k • EuclideanSpace.single k (1 : ℝ) = w := by
  have hsum := (EuclideanSpace.basisFun (Fin K) ℝ).sum_repr w
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

private lemma orientationDet_eq_det {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (x : EuclideanSpace ℝ (Fin K)) :
    orientationDet hK p x =
      Matrix.det (Matrix.of fun i j : Fin K ↦ (laterateFrame hK p x j).ofLp i) := by
  rw [orientationDet_eq_basisDet, Module.Basis.det_apply]
  rfl

private noncomputable def laterateNormal {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ orientationDet hK p (p ⟨0, hK⟩ + EuclideanSpace.single k 1))

private lemma inner_laterateNormal {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (w : EuclideanSpace ℝ (Fin K)) :
    inner ℝ (laterateNormal hK p) w = orientationDet hK p (p ⟨0, hK⟩ + w) := by
  rw [orientationDet_eq_basisDet, laterateFrame_eq_update]
  conv_rhs => rw [← sum_coord_smul_single w]
  rw [AlternatingMap.map_update_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AlternatingMap.map_update_smul, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply,
    star_trivial]
  have hk : (laterateNormal hK p).ofLp k =
      orientationDet hK p (p ⟨0, hK⟩ + EuclideanSpace.single k 1) := rfl
  have hdetk : orientationDet hK p (p ⟨0, hK⟩ + EuclideanSpace.single k 1) =
      (EuclideanSpace.basisFun (Fin K) ℝ).toBasis.det
        (Function.update (laterateFrame hK p (p ⟨0, hK⟩)) ⟨K - 1, by lia⟩
          (EuclideanSpace.single k 1)) := by
    rw [orientationDet_eq_basisDet, laterateFrame_eq_update]
  change w.ofLp k * (laterateNormal hK p).ofLp k = _
  rw [hk, hdetk]

private lemma inner_pred_diff_laterateNormal {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) {i : Fin K} (hi : i.1 < K - 1) :
    inner ℝ (p ⟨i.1 + 1, by lia⟩ - p ⟨0, hK⟩) (laterateNormal hK p) = 0 := by
  rw [real_inner_comm, inner_laterateNormal]
  have hadd : p ⟨0, hK⟩ + (p ⟨i.1 + 1, by lia⟩ - p ⟨0, hK⟩) = p ⟨i.1 + 1, by lia⟩ := by
    abel
  rw [hadd, orientationDet_eq_basisDet]
  have hne : i ≠ ⟨K - 1, by lia⟩ := fun h ↦ by
    have h1 := congrArg Fin.val h
    dsimp at h1
    lia
  refine AlternatingMap.map_eq_zero_of_eq _ (laterateFrame hK p (p ⟨i.1 + 1, by lia⟩))
    (i := i) (j := ⟨K - 1, by lia⟩) ?_ hne
  rw [laterateFrame_of_lt hK p _ hi, laterateFrame_last]

private noncomputable def laterateMatrix {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ (laterateFrame hK p (p ⟨0, hK⟩ + laterateNormal hK p) i).ofLp j

private lemma det_laterateMatrix {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) :
    (laterateMatrix hK p).det = ∑ k : Fin K, ((laterateNormal hK p).ofLp k) ^ 2 := by
  rw [← Matrix.det_transpose]
  have ht : (laterateMatrix hK p).transpose =
      Matrix.of fun i j : Fin K ↦
        (laterateFrame hK p (p ⟨0, hK⟩ + laterateNormal hK p) j).ofLp i := rfl
  rw [ht, ← orientationDet_eq_det, ← inner_laterateNormal, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]

private lemma mulVec_laterateMatrix_of_lt {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (w : EuclideanSpace ℝ (Fin K))
    {i : Fin K} (hi : i.1 < K - 1) :
    (laterateMatrix hK p *ᵥ w.ofLp) i =
      inner ℝ (p ⟨i.1 + 1, by lia⟩ - p ⟨0, hK⟩) w := by
  rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laterateMatrix, Matrix.of_apply, laterateFrame_of_lt hK p _ hi,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private lemma mulVec_laterateMatrix_last {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (w : EuclideanSpace ℝ (Fin K)) :
    (laterateMatrix hK p *ᵥ w.ofLp) ⟨K - 1, by lia⟩ =
      orientationDet hK p (p ⟨0, hK⟩ + w) := by
  rw [← inner_laterateNormal, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laterateMatrix, Matrix.of_apply, laterateFrame_last, add_sub_cancel_left,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private noncomputable def laterateRhs {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (r : Fin K → ℝ) : Fin K → ℝ :=
  fun i ↦
    if _hi : i.1 < K - 1 then
      (1 / 2 : ℝ) * (r ⟨0, hK⟩ ^ 2 - r ⟨i.1 + 1, by lia⟩ ^ 2 +
        ∑ k : Fin K, ((p ⟨i.1 + 1, by lia⟩ - p ⟨0, hK⟩).ofLp k) ^ 2)
    else 0

private noncomputable def lateratePar {K : ℕ} (hK : 1 ≤ K)
    (p : Fin K → EuclideanSpace ℝ (Fin K)) (r : Fin K → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2
    ((laterateMatrix hK p).det⁻¹ • ((laterateMatrix hK p).adjugate *ᵥ laterateRhs hK p r))

private lemma mulVec_laterateMatrix_lateratePar {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (r : Fin K → ℝ)
    (hdet : (laterateMatrix hK p).det ≠ 0) :
    laterateMatrix hK p *ᵥ (lateratePar hK p r).ofLp = laterateRhs hK p r := by
  have hof : (lateratePar hK p r).ofLp =
      (laterateMatrix hK p).det⁻¹ •
        ((laterateMatrix hK p).adjugate *ᵥ laterateRhs hK p r) := rfl
  rw [hof, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma inner_laterateNormal_lateratePar {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} (r : Fin K → ℝ)
    (hdet : (laterateMatrix hK p).det ≠ 0) :
    inner ℝ (laterateNormal hK p) (lateratePar hK p r) = 0 := by
  have h1 := congrFun (mulVec_laterateMatrix_lateratePar hK r hdet) ⟨K - 1, by lia⟩
  rw [mulVec_laterateMatrix_last, ← inner_laterateNormal] at h1
  rw [h1]
  simp only [laterateRhs, lt_self_iff_false, ↓reduceDIte]

private lemma mulVec_laterateMatrix_sub_eq_rhs {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} {r : Fin K → ℝ}
    {y : EuclideanSpace ℝ (Fin K)} (hy : y ∈ sphereInter p r)
    {i : Fin K} (hi : i.1 < K - 1) :
    (laterateMatrix hK p *ᵥ (y - p ⟨0, hK⟩).ofLp) i = laterateRhs hK p r i := by
  rw [mulVec_laterateMatrix_of_lt hK p (y - p ⟨0, hK⟩) hi]
  dsimp only [laterateRhs]
  rw [dite_eq_left_of_eq_true (eq_true hi)]
  have h0 : dist y (p ⟨0, hK⟩) = r ⟨0, hK⟩ := mem_sphereInter.mp hy ⟨0, hK⟩
  have hi1 : dist y (p ⟨i.1 + 1, by lia⟩) = r ⟨i.1 + 1, by lia⟩ :=
    mem_sphereInter.mp hy ⟨i.1 + 1, by lia⟩
  have hsq0 : ‖y - p ⟨0, hK⟩‖ ^ 2 = r ⟨0, hK⟩ ^ 2 := by
    rw [← dist_eq_norm, h0]
  have hsqi : ‖y - p ⟨i.1 + 1, by lia⟩‖ ^ 2 = r ⟨i.1 + 1, by lia⟩ ^ 2 := by
    rw [← dist_eq_norm, hi1]
  have hsub : y - p ⟨i.1 + 1, by lia⟩ =
      (y - p ⟨0, hK⟩) - (p ⟨i.1 + 1, by lia⟩ - p ⟨0, hK⟩) := by
    abel
  have hnorm_p : ‖p ⟨i.1 + 1, by lia⟩ - p ⟨0, hK⟩‖ ^ 2 =
      ∑ k : Fin K, ((p ⟨i.1 + 1, by lia⟩ - p ⟨0, hK⟩).ofLp k) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsub, norm_sub_sq_real, hsq0, hnorm_p, real_inner_comm] at hsqi
  linarith

private lemma laterate_eq_explicit {K : ℕ} (hK : 1 ≤ K)
    {p : Fin K → EuclideanSpace ℝ (Fin K)} {r : Fin K → ℝ}
    {a b : EuclideanSpace ℝ (Fin K)} (hab : a ≠ b) (hsph : sphereInter p r = {a, b})
    (bit : ZMod 2) :
    0 < ∑ k : Fin K, ((laterateNormal hK p).ofLp k) ^ 2 ∧
      0 < r ⟨0, hK⟩ ^ 2 - ∑ k : Fin K, ((lateratePar hK p r).ofLp k) ^ 2 ∧
      laterate hK p r bit =
        p ⟨0, hK⟩ + lateratePar hK p r +
          ((if bit = 0 then (1 : ℝ) else -1) *
            (Real.sqrt (r ⟨0, hK⟩ ^ 2 - ∑ k : Fin K, ((lateratePar hK p r).ofLp k) ^ 2) /
              Real.sqrt (∑ k : Fin K, ((laterateNormal hK p).ofLp k) ^ 2))) •
            laterateNormal hK p := by
  obtain ⟨hp_indep, ha_not, _, _⟩ := affineIndependent_of_two_mem_sphereInter hK hab hsph
  have ha_mem : a ∈ sphereInter p r := by
    rw [hsph]
    exact Set.mem_insert a {b}
  let hex : ∃ x ∉ affineSpan ℝ (Set.range p), x ∈ sphereInter p r := ⟨a, ha_not, ha_mem⟩
  let y₀ := laterate hK p r bit
  have hy₀_mem : y₀ ∈ sphereInter p r := laterate_mem_sphereInter hK hp_indep hex bit
  have hy₀_not : y₀ ∉ affineSpan ℝ (Set.range p) :=
    laterate_notMem_affineSpan hK hp_indep hex bit
  have hy₀_bit : orientationBit hK p y₀ = bit := laterate_orientationBit hK hp_indep hex bit
  have hy₀_det : orientationDet hK p y₀ ≠ 0 :=
    orientationDet_ne_zero_of_affineIndependent hK hp_indep hy₀_not
  have hinner_y₀ : inner ℝ (laterateNormal hK p) (y₀ - p ⟨0, hK⟩) = orientationDet hK p y₀ := by
    rw [inner_laterateNormal]
    congr 1
    abel
  have hnorm_ne : laterateNormal hK p ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hinner_y₀
    exact hy₀_det hinner_y₀.symm
  let N : ℝ := ∑ k : Fin K, ((laterateNormal hK p).ofLp k) ^ 2
  have hN_eq : N = ‖laterateNormal hK p‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hN_pos : 0 < N := by
    rw [hN_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hnorm_ne)
  have hdet_ne : (laterateMatrix hK p).det ≠ 0 := by
    rw [det_laterateMatrix]
    exact hN_pos.ne'
  let α : ℝ := orientationDet hK p y₀ / N
  have hmulVec_eq :
      laterateMatrix hK p *ᵥ (lateratePar hK p r + α • laterateNormal hK p).ofLp =
        laterateMatrix hK p *ᵥ (y₀ - p ⟨0, hK⟩).ofLp := by
    ext i
    have hof : (lateratePar hK p r + α • laterateNormal hK p).ofLp =
        (lateratePar hK p r).ofLp + α • (laterateNormal hK p).ofLp := rfl
    rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_laterateMatrix_lateratePar hK r hdet_ne]
    by_cases hi : i.1 < K - 1
    · rw [mulVec_laterateMatrix_of_lt hK p _ hi, inner_pred_diff_laterateNormal hK p hi,
        mul_zero, add_zero, mulVec_laterateMatrix_sub_eq_rhs hK hy₀_mem hi]
    · have hilast : i = ⟨K - 1, by lia⟩ := Fin.ext (by lia)
      rw [hilast]
      dsimp only [laterateRhs]
      rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _)), zero_add,
        mulVec_laterateMatrix_last, mulVec_laterateMatrix_last, ← inner_laterateNormal]
      have hadd_y₀ : p ⟨0, hK⟩ + (y₀ - p ⟨0, hK⟩) = y₀ := by abel
      rw [hadd_y₀]
      have hself : inner ℝ (laterateNormal hK p) (laterateNormal hK p) = N := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
      rw [hself]
      exact div_mul_cancel₀ _ hN_pos.ne'
  have hsub_eq : y₀ - p ⟨0, hK⟩ = lateratePar hK p r + α • laterateNormal hK p := by
    have h1 := congrArg ((laterateMatrix hK p).adjugate *ᵥ ·) hmulVec_eq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    have h2 := congrArg ((laterateMatrix hK p).det⁻¹ • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul, one_smul] at h2
    exact (WithLp.ofLp_injective 2 h2).symm
  let D : ℝ := r ⟨0, hK⟩ ^ 2 - ∑ k : Fin K, ((lateratePar hK p r).ofLp k) ^ 2
  have hnorm_par : ‖lateratePar hK p r‖ ^ 2 =
      ∑ k : Fin K, ((lateratePar hK p r).ofLp k) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hD_eq : D = α ^ 2 * N := by
    have hdist0 : ‖y₀ - p ⟨0, hK⟩‖ ^ 2 = r ⟨0, hK⟩ ^ 2 := by
      rw [← dist_eq_norm, mem_sphereInter.mp hy₀_mem ⟨0, hK⟩]
    have horth : inner ℝ (lateratePar hK p r) (α • laterateNormal hK p) = 0 := by
      rw [inner_smul_right, real_inner_comm, inner_laterateNormal_lateratePar hK r hdet_ne,
        mul_zero]
    rw [hsub_eq, norm_add_sq_real, horth, hnorm_par, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, ← hN_eq] at hdist0
    linarith
  have hα_ne : α ≠ 0 := div_ne_zero hy₀_det hN_pos.ne'
  have hD_pos : 0 < D := by
    rw [hD_eq]
    exact mul_pos (sq_pos_of_ne_zero hα_ne) hN_pos
  have hsqrt_abs : Real.sqrt D / Real.sqrt N = |α| := by
    rw [← Real.sqrt_div hD_pos.le, hD_eq, mul_div_cancel_right₀ _ hN_pos.ne',
      Real.sqrt_sq_eq_abs]
  have hα_eq : α = (if bit = 0 then (1 : ℝ) else -1) * (Real.sqrt D / Real.sqrt N) := by
    rw [hsqrt_abs]
    have hbit : bit = 0 ∨ bit = 1 := by
      fin_cases bit <;> [left; right] <;> rfl
    rcases hbit with rfl | rfl
    · have hnonneg : 0 ≤ orientationDet hK p y₀ := by
        by_contra hlt
        rw [orientationBit_def, ite_eq_right_iff.mpr (fun hP ↦ absurd hP hlt)] at hy₀_bit
        exact absurd hy₀_bit (by decide)
      have hα_nonneg : 0 ≤ α := div_nonneg hnonneg hN_pos.le
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, abs_of_nonneg hα_nonneg]
    · have hlt : orientationDet hK p y₀ < 0 := by
        by_contra hle
        have hnonneg : 0 ≤ orientationDet hK p y₀ := not_lt.mp hle
        rw [orientationBit_def, ite_eq_left_iff.mpr (fun h ↦ absurd hnonneg h)] at hy₀_bit
        exact absurd hy₀_bit (by decide)
      have hα_neg : α < 0 := div_neg_of_neg_of_pos hlt hN_pos
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), abs_of_neg hα_neg]
      ring
  refine ⟨hN_pos, hD_pos, ?_⟩
  change y₀ = _
  calc
    y₀ = p ⟨0, hK⟩ + (y₀ - p ⟨0, hK⟩) := by abel
    _ = p ⟨0, hK⟩ + (lateratePar hK p r + α • laterateNormal hK p) := by rw [hsub_eq]
    _ = p ⟨0, hK⟩ + lateratePar hK p r +
          ((if bit = 0 then (1 : ℝ) else -1) * (Real.sqrt D / Real.sqrt N)) •
            laterateNormal hK p := by
        rw [hα_eq, ← add_assoc]

private lemma analyticAt_ofLp_coord {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} {v : P → EuclideanSpace ℝ (Fin K)} {θ₀ : P}
    (hv : AnalyticAt ℝ v θ₀) (k : Fin K) :
    AnalyticAt ℝ (fun θ ↦ (v θ).ofLp k) θ₀ := by
  have hofLp : AnalyticOn ℝ (WithLp.ofLp : EuclideanSpace ℝ (Fin K) → Fin K → ℝ) Set.univ :=
    PiLp.analyticOn_ofLp 2 Set.univ
  have hofLpAt : AnalyticAt ℝ WithLp.ofLp (v θ₀) :=
    analyticOn_univ.mp hofLp (v θ₀) (Set.mem_univ _)
  exact analyticAt_pi_iff.mp (hofLpAt.comp hv) k

private lemma analyticAt_toLp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} {f : P → Fin K → ℝ} {θ₀ : P}
    (hf : ∀ k, AnalyticAt ℝ (fun θ ↦ f θ k) θ₀) :
    AnalyticAt ℝ (fun θ ↦ WithLp.toLp 2 (f θ)) θ₀ := by
  have htoLp : AnalyticOn ℝ (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K)) Set.univ :=
    PiLp.analyticOn_toLp 2 Set.univ
  have htoLpAt : AnalyticAt ℝ (WithLp.toLp 2) (f θ₀) :=
    analyticOn_univ.mp htoLp (f θ₀) (Set.mem_univ _)
  exact htoLpAt.comp (AnalyticAt.pi hf)

private lemma analyticAt_matrix_det {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} {M : P → Matrix (Fin K) (Fin K) ℝ} {θ₀ : P}
    (hM : ∀ i j, AnalyticAt ℝ (fun θ ↦ M θ i j) θ₀) :
    AnalyticAt ℝ (fun θ ↦ (M θ).det) θ₀ := by
  have hfun : (fun θ ↦ (M θ).det) =
      fun θ ↦ ∑ σ : Equiv.Perm (Fin K),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin K, M θ (σ i) i :=
    funext fun θ ↦ Matrix.det_apply' (M θ)
  rw [hfun]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
  refine analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_)
  exact hM (σ i) i

private lemma analyticAt_matrix_adjugate {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} {M : P → Matrix (Fin K) (Fin K) ℝ} {θ₀ : P}
    (hM : ∀ i j, AnalyticAt ℝ (fun θ ↦ M θ i j) θ₀) (i j : Fin K) :
    AnalyticAt ℝ (fun θ ↦ (M θ).adjugate i j) θ₀ := by
  have hfun : (fun θ ↦ (M θ).adjugate i j) =
      fun θ ↦ ((M θ).updateRow j (Pi.single i 1)).det :=
    funext fun θ ↦ Matrix.adjugate_apply (M θ) i j
  rw [hfun]
  refine analyticAt_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · have hconst : (fun θ ↦ (M θ).updateRow j (Pi.single i (1 : ℝ)) a b) =
        fun _ ↦ (Pi.single i (1 : ℝ) : Fin K → ℝ) b :=
      funext fun θ ↦ by rw [ha, Matrix.updateRow_self]
    rw [hconst]
    exact analyticAt_const
  · have heq : (fun θ ↦ (M θ).updateRow j (Pi.single i (1 : ℝ)) a b) = fun θ ↦ M θ a b :=
      funext fun θ ↦ by rw [Matrix.updateRow_ne ha]
    rw [heq]
    exact hM a b

private lemma analyticAt_sqrt_pos {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → ℝ} {θ₀ : P} (hg : AnalyticAt ℝ g θ₀) (hg0 : 0 < g θ₀) :
    AnalyticAt ℝ (fun θ ↦ Real.sqrt (g θ)) θ₀ := by
  have hlog : AnalyticAt ℝ (fun θ ↦ Real.log (g θ)) θ₀ :=
    (_root_.analyticAt_log hg0).comp hg
  have hexp_arg : AnalyticAt ℝ (fun θ ↦ Real.log (g θ) * (1 / 2 : ℝ)) θ₀ :=
    hlog.mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun θ ↦ Real.exp (Real.log (g θ) * (1 / 2 : ℝ))) θ₀ := by
    have hrexp : AnalyticAt ℝ Real.exp (Real.log (g θ₀) * (1 / 2 : ℝ)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.exp_analytic _
    exact AnalyticAt.comp (g := Real.exp) (f := fun θ ↦ Real.log (g θ) * (1 / 2 : ℝ))
      hrexp hexp_arg
  have hev : (fun θ ↦ Real.exp (Real.log (g θ) * (1 / 2 : ℝ))) =ᶠ[nhds θ₀]
      fun θ ↦ Real.sqrt (g θ) := by
    have hpos : ∀ᶠ θ in nhds θ₀, 0 < g θ :=
      hg.continuousAt.eventually (isOpen_Ioi.mem_nhds hg0)
    filter_upwards [hpos] with θ hθ
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hθ]
  exact hexp.congr hev

private lemma analyticAt_laterateNormal {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} (hK : 1 ≤ K) {p : P → Fin K → EuclideanSpace ℝ (Fin K)} {θ₀ : P}
    (hp : ∀ j, AnalyticAt ℝ (fun θ ↦ p θ j) θ₀) :
    AnalyticAt ℝ (fun θ ↦ laterateNormal hK (p θ)) θ₀ := by
  refine analyticAt_toLp fun k ↦ ?_
  have hfun :
      (fun θ ↦ orientationDet hK (p θ) (p θ ⟨0, hK⟩ + EuclideanSpace.single k 1)) =
        fun θ ↦ Matrix.det (Matrix.of fun i j : Fin K ↦
          (laterateFrame hK (p θ) (p θ ⟨0, hK⟩ + EuclideanSpace.single k 1) j).ofLp i) :=
    funext fun θ ↦ orientationDet_eq_det hK (p θ) _
  rw [hfun]
  refine analyticAt_matrix_det fun i j ↦ ?_
  by_cases hj : j.1 < K - 1
  · have heq : (fun θ ↦ (Matrix.of fun a b : Fin K ↦
        (laterateFrame hK (p θ) (p θ ⟨0, hK⟩ + EuclideanSpace.single k 1) b).ofLp a) i j) =
        fun θ ↦ (p θ ⟨j.1 + 1, by lia⟩).ofLp i - (p θ ⟨0, hK⟩).ofLp i :=
      funext fun θ ↦ by
        rw [Matrix.of_apply, laterateFrame_of_lt hK (p θ) _ hj]
        rfl
    rw [heq]
    exact (analyticAt_ofLp_coord (hp ⟨j.1 + 1, by lia⟩) i).sub
      (analyticAt_ofLp_coord (hp ⟨0, hK⟩) i)
  · have hjlast : j = ⟨K - 1, by lia⟩ := Fin.ext (by lia)
    have heq : (fun θ ↦ (Matrix.of fun a b : Fin K ↦
        (laterateFrame hK (p θ) (p θ ⟨0, hK⟩ + EuclideanSpace.single k 1) b).ofLp a) i j) =
        fun _ ↦ (EuclideanSpace.single k (1 : ℝ)).ofLp i :=
      funext fun θ ↦ by
        rw [hjlast, Matrix.of_apply, laterateFrame_last, add_sub_cancel_left]
    rw [heq]
    exact analyticAt_const

private lemma analyticAt_laterateMatrix {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} (hK : 1 ≤ K) {p : P → Fin K → EuclideanSpace ℝ (Fin K)} {θ₀ : P}
    (hp : ∀ j, AnalyticAt ℝ (fun θ ↦ p θ j) θ₀) (i j : Fin K) :
    AnalyticAt ℝ (fun θ ↦ laterateMatrix hK (p θ) i j) θ₀ := by
  by_cases hi : i.1 < K - 1
  · have heq : (fun θ ↦ laterateMatrix hK (p θ) i j) =
        fun θ ↦ (p θ ⟨i.1 + 1, by lia⟩).ofLp j - (p θ ⟨0, hK⟩).ofLp j :=
      funext fun θ ↦ by
        rw [laterateMatrix, Matrix.of_apply, laterateFrame_of_lt hK (p θ) _ hi]
        rfl
    rw [heq]
    exact (analyticAt_ofLp_coord (hp ⟨i.1 + 1, by lia⟩) j).sub
      (analyticAt_ofLp_coord (hp ⟨0, hK⟩) j)
  · have hilast : i = ⟨K - 1, by lia⟩ := Fin.ext (by lia)
    have heq : (fun θ ↦ laterateMatrix hK (p θ) i j) =
        fun θ ↦ (laterateNormal hK (p θ)).ofLp j :=
      funext fun θ ↦ by
        rw [hilast, laterateMatrix, Matrix.of_apply, laterateFrame_last, add_sub_cancel_left]
    rw [heq]
    exact analyticAt_ofLp_coord (analyticAt_laterateNormal hK hp) j

private lemma analyticAt_laterateRhs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} (hK : 1 ≤ K) {p : P → Fin K → EuclideanSpace ℝ (Fin K)} {r : P → Fin K → ℝ}
    {θ₀ : P} (hp : ∀ j, AnalyticAt ℝ (fun θ ↦ p θ j) θ₀)
    (hr : ∀ j, AnalyticAt ℝ (fun θ ↦ r θ j) θ₀) (i : Fin K) :
    AnalyticAt ℝ (fun θ ↦ laterateRhs hK (p θ) (r θ) i) θ₀ := by
  by_cases hi : i.1 < K - 1
  · have heq : (fun θ ↦ laterateRhs hK (p θ) (r θ) i) =
        fun θ ↦ (1 / 2 : ℝ) * (r θ ⟨0, hK⟩ ^ 2 - r θ ⟨i.1 + 1, by lia⟩ ^ 2 +
          ∑ k : Fin K, ((p θ ⟨i.1 + 1, by lia⟩).ofLp k - (p θ ⟨0, hK⟩).ofLp k) ^ 2) :=
      funext fun θ ↦ by
        dsimp only [laterateRhs]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        rfl
    rw [heq]
    refine analyticAt_const.mul
      (((hr ⟨0, hK⟩).pow 2 |>.sub ((hr ⟨i.1 + 1, by lia⟩).pow 2)).add ?_)
    refine Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ ?_
    exact ((analyticAt_ofLp_coord (hp ⟨i.1 + 1, by lia⟩) k).sub
      (analyticAt_ofLp_coord (hp ⟨0, hK⟩) k)).pow 2
  · have heq : (fun θ ↦ laterateRhs hK (p θ) (r θ) i) = fun _ ↦ 0 :=
      funext fun θ ↦ by
        dsimp only [laterateRhs]
        exact dite_eq_right_of_eq_false (eq_false hi)
    rw [heq]
    exact analyticAt_const

private lemma analyticAt_lateratePar {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} (hK : 1 ≤ K) {p : P → Fin K → EuclideanSpace ℝ (Fin K)} {r : P → Fin K → ℝ}
    {θ₀ : P} (hp : ∀ j, AnalyticAt ℝ (fun θ ↦ p θ j) θ₀)
    (hr : ∀ j, AnalyticAt ℝ (fun θ ↦ r θ j) θ₀)
    (hdet : (laterateMatrix hK (p θ₀)).det ≠ 0) :
    AnalyticAt ℝ (fun θ ↦ lateratePar hK (p θ) (r θ)) θ₀ := by
  have hM : ∀ i j, AnalyticAt ℝ (fun θ ↦ laterateMatrix hK (p θ) i j) θ₀ :=
    analyticAt_laterateMatrix hK hp
  have hdet_an : AnalyticAt ℝ (fun θ ↦ (laterateMatrix hK (p θ)).det) θ₀ :=
    analyticAt_matrix_det hM
  have hdet_inv : AnalyticAt ℝ (fun θ ↦ (laterateMatrix hK (p θ)).det⁻¹) θ₀ :=
    hdet_an.inv hdet
  refine analyticAt_toLp fun i ↦ ?_
  have heq : (fun θ ↦ ((laterateMatrix hK (p θ)).det⁻¹ •
        ((laterateMatrix hK (p θ)).adjugate *ᵥ laterateRhs hK (p θ) (r θ))) i) =
      fun θ ↦ (laterateMatrix hK (p θ)).det⁻¹ *
        ∑ j : Fin K,
          (laterateMatrix hK (p θ)).adjugate i j * laterateRhs hK (p θ) (r θ) j :=
    funext fun θ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [heq]
  refine hdet_inv.mul (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_)
  exact (analyticAt_matrix_adjugate hM i j).mul (analyticAt_laterateRhs hK hp hr j)

end

/-- On any open set of nondegenerate `(p, r)` configurations (where each `K`-sphere intersection
consists of two distinct points), `laterate` depends real-analytically on analytic `(p, r)`. -/
theorem analyticOnNhd_laterate {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} (hK : 1 ≤ K) {Θ : Set P} (hΘ : IsOpen Θ)
    {p : P → Fin K → EuclideanSpace ℝ (Fin K)} {r : P → Fin K → ℝ}
    (hp : ∀ j, AnalyticOnNhd ℝ (fun θ ↦ p θ j) Θ)
    (hr : ∀ j, AnalyticOnNhd ℝ (fun θ ↦ r θ j) Θ)
    (hnd : ∀ θ ∈ Θ, ∃ a b, a ≠ b ∧ sphereInter (p θ) (r θ) = {a, b})
    (bit : ZMod 2) :
    AnalyticOnNhd ℝ (fun θ ↦ laterate hK (p θ) (r θ) bit) Θ := by
  intro θ₀ hθ₀
  have hp₀ : ∀ j, AnalyticAt ℝ (fun θ ↦ p θ j) θ₀ := fun j ↦ hp j θ₀ hθ₀
  have hr₀ : ∀ j, AnalyticAt ℝ (fun θ ↦ r θ j) θ₀ := fun j ↦ hr j θ₀ hθ₀
  obtain ⟨a₀, b₀, hab₀, hsph₀⟩ := hnd θ₀ hθ₀
  obtain ⟨hN₀_pos, hD₀_pos, _⟩ := laterate_eq_explicit hK hab₀ hsph₀ bit
  have hdet₀_ne : (laterateMatrix hK (p θ₀)).det ≠ 0 := by
    rw [det_laterateMatrix]
    exact hN₀_pos.ne'
  have hnorm_an : AnalyticAt ℝ (fun θ ↦ laterateNormal hK (p θ)) θ₀ :=
    analyticAt_laterateNormal hK hp₀
  have hpar_an : AnalyticAt ℝ (fun θ ↦ lateratePar hK (p θ) (r θ)) θ₀ :=
    analyticAt_lateratePar hK hp₀ hr₀ hdet₀_ne
  let N : P → ℝ := fun θ ↦ ∑ k : Fin K, ((laterateNormal hK (p θ)).ofLp k) ^ 2
  let D : P → ℝ := fun θ ↦
    r θ ⟨0, hK⟩ ^ 2 - ∑ k : Fin K, ((lateratePar hK (p θ) (r θ)).ofLp k) ^ 2
  have hN_an : AnalyticAt ℝ N θ₀ :=
    Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ (analyticAt_ofLp_coord hnorm_an k).pow 2
  have hD_an : AnalyticAt ℝ D θ₀ :=
    ((hr₀ ⟨0, hK⟩).pow 2).sub
      (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ (analyticAt_ofLp_coord hpar_an k).pow 2)
  have hsqrtD_an : AnalyticAt ℝ (fun θ ↦ Real.sqrt (D θ)) θ₀ :=
    analyticAt_sqrt_pos hD_an hD₀_pos
  have hsqrtN_an : AnalyticAt ℝ (fun θ ↦ Real.sqrt (N θ)) θ₀ :=
    analyticAt_sqrt_pos hN_an hN₀_pos
  let sgn : ℝ := if bit = 0 then 1 else -1
  let L : P → EuclideanSpace ℝ (Fin K) := fun θ ↦
    p θ ⟨0, hK⟩ + lateratePar hK (p θ) (r θ) +
      (sgn * (Real.sqrt (D θ) / Real.sqrt (N θ))) • laterateNormal hK (p θ)
  have hL_an : AnalyticAt ℝ L θ₀ := by
    have hcoeff : AnalyticAt ℝ (fun θ ↦ sgn * (Real.sqrt (D θ) / Real.sqrt (N θ))) θ₀ :=
      analyticAt_const.mul (hsqrtD_an.fun_div hsqrtN_an (Real.sqrt_pos.mpr hN₀_pos).ne')
    exact ((hp₀ ⟨0, hK⟩).add hpar_an).add (hcoeff.smul hnorm_an)
  have hev : L =ᶠ[nhds θ₀] fun θ ↦ laterate hK (p θ) (r θ) bit := by
    filter_upwards [hΘ.mem_nhds hθ₀] with θ hθ
    obtain ⟨a, b, hab, hsph⟩ := hnd θ hθ
    exact (laterate_eq_explicit hK hab hsph bit).2.2.symm
  exact hL_an.congr hev

/-- For any real-analytic family `(x₀, d)` on an open set `Θ` satisfying `IsNondegenerateParams`
pointwise on `Θ`, every vertex position `θ ↦ branchEmbedding hK hU (x₀ θ) (d θ) s i` is
real-analytic on `Θ`. -/
theorem analyticOnNhd_branchEmbedding {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {Θ : Set P} (hΘ : IsOpen Θ)
    {x₀ : P → {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)}
    {d : P → Sym2 (Fin n) → ℝ}
    (hx₀ : ∀ i, AnalyticOnNhd ℝ (fun θ ↦ x₀ θ i) Θ)
    (hd : ∀ e, AnalyticOnNhd ℝ (fun θ ↦ d θ e) Θ)
    (hnd : ∀ θ ∈ Θ, IsNondegenerateParams hK hU (x₀ θ) (d θ))
    (s : ↥(branchVertices K n) → ZMod 2) (i : Fin n) :
    AnalyticOnNhd ℝ (fun θ ↦ branchEmbedding hK hU (x₀ θ) (d θ) s i) Θ := by
  suffices h : ∀ m (hm : m < n) (i : Fin n), i.val = m →
      AnalyticOnNhd ℝ (fun θ ↦ branchEmbedding hK hU (x₀ θ) (d θ) s i) Θ from
    h i.val i.isLt i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm i hival
    by_cases hiK : i.val < K
    · have hfun : (fun θ ↦ branchEmbedding hK hU (x₀ θ) (d θ) s i) =
          fun θ ↦ x₀ θ ⟨i, hiK⟩ :=
        funext fun θ ↦ branchEmbedding_seed hK hU (x₀ θ) (d θ) s hiK
      rw [hfun]
      exact hx₀ ⟨i, hiK⟩
    · have hi : K ≤ i.val := Nat.le_of_not_lt hiK
      have hfun : (fun θ ↦ branchEmbedding hK hU (x₀ θ) (d θ) s i) =
          fun θ ↦ laterate hK
            (fun j ↦ branchEmbedding hK hU (x₀ θ) (d θ) s (predEnum hU hi j))
            (fun j ↦ d θ s(predEnum hU hi j, i))
            (s ⟨i, mem_branchVertices.mpr hi⟩) :=
        funext fun θ ↦ branchEmbedding_succ hK hU (x₀ θ) (d θ) s hi
      rw [hfun]
      refine analyticOnNhd_laterate hK hΘ ?_ ?_ ?_ (s ⟨i, mem_branchVertices.mpr hi⟩)
      · intro j
        have hlt : (predEnum hU hi j).val < m := hival ▸ predEnum_lt hU hi j
        exact ih (predEnum hU hi j).val hlt (predEnum hU hi j).isLt (predEnum hU hi j) rfl
      · intro j
        exact hd s(predEnum hU hi j, i)
      · intro θ hθ
        exact (isNondegenerateParams_def hK hU (x₀ θ) (d θ)).mp (hnd θ hθ) s i hi

end Papers.arxiv_2607_27213
