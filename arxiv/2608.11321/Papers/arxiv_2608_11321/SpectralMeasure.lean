module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.TopEigenfunction
public import Papers.arxiv_2608_11321.BlockOperator

/-!
# Limiting Spectral Measure, Spectral Gap, and Two-Cluster Specialization

Limiting spectral counting measure `spectralMeasure` (`ν` and `ν̃`), finiteness and spectral gap
lemma `exists_spectral_gap` away from `0` and `frontier B`, and the two-cluster specialization
(`TwoClusterModel`, eq. `eq:MadImp`) for Avrachenkov, Sibemberg, and Van Werde,
*Spectral graph clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`),
Section 3 and Appendix A.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

namespace MultiClusterModel

variable {d k : ℕ} (M : MultiClusterModel d k)

/-- Limiting spectral counting measure `ν̃ = ∑_{j, i} δ_{τ_j κ_i}` (`main.tex`, eq. (39)). -/
noncomputable def spectralMeasure : Measure ℝ :=
  Measure.sum fun p : Fin k × M.kernelEigenIdx ↦ Measure.dirac (M.blockEigenvaluePair p)

/-- Integer spectral count `ν̃(B)` for a set `B ⊆ ℝ` of finite spectral measure. -/
noncomputable def spectralCount (B : Set ℝ) : ℕ := Nat.floor (M.spectralMeasure B).toReal

lemma finite_blockEigenvaluePair_ge {δ : ℝ} (hδ : 0 < δ) :
    Set.Finite {p : Fin k × M.kernelEigenIdx | δ ≤ |M.blockEigenvaluePair p|} := by
  let C : ℝ := (∑ j : Fin k, |M.blockEigenvalues j|) + 1
  have hC : 0 < C := by positivity
  have hleC : ∀ j : Fin k, |M.blockEigenvalues j| ≤ C := fun j ↦ by
    linarith [Finset.single_le_sum (f := fun r : Fin k ↦ |M.blockEigenvalues r|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)]
  have hfin_i : Set.Finite {i : M.kernelEigenIdx | δ / C ≤ |M.kernelEigenvalues i|} := by
    refine (M.summable_sq_kernelEigenvalues.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (sq_pos_of_pos (div_pos hδ hC)))).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq] at hi ⊢
    intro hlt
    have hlt' : (M.kernelEigenvalues i) ^ 2 < (δ / C) ^ 2 := hlt
    have hsq : (δ / C) ^ 2 ≤ (M.kernelEigenvalues i) ^ 2 := by
      have : (δ / C) ^ 2 ≤ |M.kernelEigenvalues i| ^ 2 :=
        pow_le_pow_left₀ (div_pos hδ hC).le hi 2
      simpa [sq_abs] using this
    linarith
  refine (Set.finite_univ.prod hfin_i).subset fun p hp ↦ ⟨Set.mem_univ p.1, ?_⟩
  simp only [Set.mem_ofPred_eq, blockEigenvaluePair_apply, abs_mul] at hp ⊢
  rw [div_le_iff₀ hC]
  calc δ ≤ |M.blockEigenvalues p.1| * |M.kernelEigenvalues p.2| := hp
    _ ≤ C * |M.kernelEigenvalues p.2| := mul_le_mul_of_nonneg_right (hleC p.1) (abs_nonneg _)
    _ = |M.kernelEigenvalues p.2| * C := mul_comm _ _

lemma finite_blockEigenvaluePair_mem {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B) :
    Set.Finite {p : Fin k × M.kernelEigenIdx | M.blockEigenvaluePair p ∈ B} := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0
  refine (M.finite_blockEigenvaluePair_ge hδ).subset fun p hp ↦ ?_
  by_contra hlt
  exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using not_le.mp hlt) (subset_closure hp)

lemma spectralMeasure_apply_eq_card {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B) :
    M.spectralMeasure B = ((M.finite_blockEigenvaluePair_mem h0).toFinset.card : ℝ≥0∞) := by
  rw [spectralMeasure, Measure.sum_apply _ hB]
  let S := (M.finite_blockEigenvaluePair_mem h0).toFinset
  rw [tsum_eq_sum (s := S) fun p hp ↦ by
    simp [Measure.dirac_apply' _ hB, Set.indicator_of_notMem
      (show M.blockEigenvaluePair p ∉ B by simpa [S, Set.Finite.mem_toFinset] using hp)]]
  have h1 : ∑ p ∈ S, Measure.dirac (M.blockEigenvaluePair p) B = ∑ _ ∈ S, (1 : ℝ≥0∞) :=
    Finset.sum_congr rfl fun p hp ↦ by
      simp [Measure.dirac_apply' _ hB, Set.indicator_of_mem
        (show M.blockEigenvaluePair p ∈ B by simpa [S, Set.Finite.mem_toFinset] using hp)]
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma spectralCount_eq_card {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B) :
    M.spectralCount B = (M.finite_blockEigenvaluePair_mem h0).toFinset.card := by
  rw [spectralCount, M.spectralMeasure_apply_eq_card hB h0, ENNReal.toReal_natCast,
    Nat.floor_natCast]

lemma spectralMeasure_ne_top {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B) :
    M.spectralMeasure B ≠ ⊤ := by
  have hcl : (0 : ℝ) ∉ closure (closure B) := by simpa [closure_closure] using h0
  have hlt : M.spectralMeasure (closure B) < ⊤ := by
    rw [M.spectralMeasure_apply_eq_card isClosed_closure.measurableSet hcl]
    exact ENNReal.natCast_lt_top _
  exact ne_top_of_le_ne_top hlt.ne (measure_mono subset_closure)

lemma hasEigenvalue_blockKernelOp_iff (lam : ℝ) :
    Module.End.HasEigenvalue (M.blockKernelOp : Module.End ℝ (Lp ℝ 2 M.latentClusterMeasure)) lam ↔
      ∃ p : Fin k × M.kernelEigenIdx, M.blockEigenvaluePair p = lam := by
  constructor
  · intro hlam
    obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
    have hv_eq : M.blockKernelOp v = lam • v := hv.apply_eq_smul
    have hcoeff : ∃ p, M.blockEigenbasis.repr v p ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv.2 (M.blockEigenbasis.repr.injective (by ext p; simpa using hall p))
    rcases hcoeff with ⟨p, hp⟩
    refine ⟨p, (mul_right_cancel₀ (by simpa [HilbertBasis.repr_apply_apply] using hp) ?_).symm⟩
    calc lam * ⟪M.blockEigenbasis p, v⟫_ℝ
        = ⟪M.blockEigenbasis p, M.blockKernelOp v⟫_ℝ := by
          rw [hv_eq, real_inner_smul_right]
      _ = ⟪M.blockKernelOp (M.blockEigenbasis p), v⟫_ℝ := (M.isSymmetric_blockKernelOp _ _).symm
      _ = M.blockEigenvaluePair p * ⟪M.blockEigenbasis p, v⟫_ℝ := by
          rw [M.blockKernelOp_blockEigenbasis p, real_inner_smul_left]
  · rintro ⟨p, rfl⟩
    have hne : M.blockEigenbasis p ≠ 0 := fun h0 ↦ by
      have := M.blockEigenbasis.orthonormal.1 p; rw [h0, norm_zero] at this; norm_num at this
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (M.blockKernelOp_blockEigenbasis p), hne⟩

/-- Spectral gap lemma: if `0 ∉ closure B` and `spectralMeasure (frontier B) = 0`, then `B` is
bounded away from `0` and every eigenvalue of `𝔸̃` (including `0`) has a `2Δ`-ball strictly inside
or disjoint from `B`. -/
theorem exists_spectral_gap {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B)
    (hfront : M.spectralMeasure (frontier B) = 0) :
    ∃ Δ : ℝ, 0 < Δ ∧ (∀ y ∈ B, 2 * Δ ≤ |y|) ∧
      ∀ lam : ℝ, (lam = 0 ∨
          Module.End.HasEigenvalue
            (M.blockKernelOp : Module.End ℝ (Lp ℝ 2 M.latentClusterMeasure)) lam) →
        (lam ∈ B → Metric.ball lam (2 * Δ) ⊆ B) ∧
        (lam ∉ B → Disjoint (Metric.ball lam (2 * Δ)) B) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0
  have hno_front : ∀ p : Fin k × M.kernelEigenIdx, M.blockEigenvaluePair p ∉ frontier B := by
    intro p hp
    have h1 : (1 : ℝ≥0∞) ≤ M.spectralMeasure (frontier B) := by
      rw [spectralMeasure, Measure.sum_apply _ isClosed_frontier.measurableSet]
      calc (1 : ℝ≥0∞) = Measure.dirac (M.blockEigenvaluePair p) (frontier B) := by
            simp [Measure.dirac_apply' _ isClosed_frontier.measurableSet, hp]
        _ ≤ ∑' q, Measure.dirac (M.blockEigenvaluePair q) (frontier B) :=
            le_tsum (fun q ↦ Measure.dirac (M.blockEigenvaluePair q) (frontier B)) p
    rw [hfront] at h1; exact absurd h1 (by simp)
  have hF_fin := M.finite_blockEigenvaluePair_ge (half_pos hr₀)
  have hrad : ∀ p : Fin k × M.kernelEigenIdx, ∃ r : ℝ, 0 < r ∧
      (M.blockEigenvaluePair p ∈ B → Metric.ball (M.blockEigenvaluePair p) r ⊆ B) ∧
      (M.blockEigenvaluePair p ∉ B → Disjoint (Metric.ball (M.blockEigenvaluePair p) r) B) := by
    intro p
    by_cases hpB : M.blockEigenvaluePair p ∈ B
    · have hint : M.blockEigenvaluePair p ∈ interior B := by
        by_contra hni; exact hno_front p ⟨subset_closure hpB, hni⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      exact ⟨r, hr, fun _ ↦ hsub.trans interior_subset, fun h ↦ (h hpB).elim⟩
    · have hnotcl : M.blockEigenvaluePair p ∉ closure B :=
        fun hcl ↦ hno_front p ⟨hcl, fun hint ↦ hpB (interior_subset hint)⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ hnotcl
      exact ⟨r, hr, fun h ↦ (hpB h).elim,
        fun _ ↦ Set.disjoint_left.mpr fun _ hy hyB ↦ hsub hy (subset_closure hyB)⟩
  choose rad hrad_pos hrad_in hrad_out using hrad
  let Rset : Finset ℝ := insert (r₀ / 2) (hF_fin.toFinset.image rad)
  let rmin : ℝ := Rset.min' (Finset.insert_nonempty _ _)
  have hrmin_pos : 0 < rmin := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact half_pos hr₀
    · rcases Finset.mem_image.mp hr' with ⟨p, _, rfl⟩; exact hrad_pos p
  have hrmin_le : rmin ≤ r₀ / 2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨rmin / 2, half_pos hrmin_pos, fun y hyB ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hge : r₀ ≤ |y| := by
      by_contra hlt
      exact hball₀
        (by simpa [Metric.mem_ball, Real.dist_eq] using not_le.mp hlt) (subset_closure hyB)
    linarith
  · rw [show 2 * (rmin / 2) = rmin by ring]
    rcases hlam with rfl | heig
    · exact ⟨fun h ↦ (h0 (subset_closure h)).elim,
        fun _ ↦ Set.disjoint_left.mpr fun _ hy hyB ↦
          hball₀ (Metric.ball_subset_ball (by linarith) hy) (subset_closure hyB)⟩
    · rcases (M.hasEigenvalue_blockKernelOp_iff lam).mp heig with ⟨p, rfl⟩
      by_cases hpF : p ∈ hF_fin.toFinset
      · have hle : rmin ≤ rad p :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad hpF))
        exact ⟨fun h ↦ (Metric.ball_subset_ball hle).trans (hrad_in p h),
          fun h ↦ (hrad_out p h).mono_left (Metric.ball_subset_ball hle)⟩
      · have hlt : |M.blockEigenvaluePair p| < r₀ / 2 :=
          not_le.mp (by simpa [hF_fin.mem_toFinset] using hpF)
        have hdisj : Disjoint (Metric.ball (M.blockEigenvaluePair p) rmin) B :=
          Set.disjoint_left.mpr fun y hy hyB ↦ by
            rw [Metric.mem_ball, Real.dist_eq] at hy
            refine hball₀ ?_ (subset_closure hyB)
            rw [Metric.mem_ball, Real.dist_eq, sub_zero]
            have htri := abs_add_le (y - M.blockEigenvaluePair p) (M.blockEigenvaluePair p)
            simp only [sub_add_cancel] at htri
            linarith
        exact ⟨fun h ↦ (Set.disjoint_left.mp hdisj (Metric.mem_ball_self hrmin_pos) h).elim,
          fun _ ↦ hdisj⟩

end MultiClusterModel

/-! ### Two-Cluster Specialization (`TwoClusterModel`) -/

namespace TwoClusterModel

variable {d : ℕ} (M : TwoClusterModel d)

/-- Symmetric cluster eigenvector `(1, 1)` for `(a + b) / 2`. -/
def eigenvecPlus : Fin 2 → ℝ := fun _ ↦ 1

/-- Antisymmetric cluster eigenvector `(1, -1)` for `(a - b) / 2`. -/
def eigenvecMinus : Fin 2 → ℝ := ![1, -1]

lemma tildeP_mulVec_eigenvecPlus :
    M.toMultiCluster.tildeP *ᵥ eigenvecPlus = ((M.a + M.b) / 2) • eigenvecPlus := by
  ext s
  fin_cases s <;> simp [Matrix.mulVec, dotProduct, eigenvecPlus, Fin.sum_univ_two] <;> ring

lemma tildeP_mulVec_eigenvecMinus :
    M.toMultiCluster.tildeP *ᵥ eigenvecMinus = ((M.a - M.b) / 2) • eigenvecMinus := by
  ext s
  fin_cases s <;> simp [Matrix.mulVec, dotProduct, eigenvecMinus, Fin.sum_univ_two] <;> ring

lemma eigenvecPlus_orthonormal :
    ∑ s : Fin 2, M.toMultiCluster.q s * eigenvecPlus s * eigenvecPlus s = 1 := by
  simp [eigenvecPlus]

lemma eigenvecMinus_orthonormal :
    ∑ s : Fin 2, M.toMultiCluster.q s * eigenvecMinus s * eigenvecMinus s = 1 := by
  simp [Fin.sum_univ_two, eigenvecMinus]; norm_num

lemma eigenvecPlus_orthogonal_minus :
    ∑ s : Fin 2, M.toMultiCluster.q s * eigenvecPlus s * eigenvecMinus s = 0 := by
  simp [Fin.sum_univ_two, eigenvecPlus, eigenvecMinus]

lemma blockEigenvalues_cases :
    (M.toMultiCluster.blockEigenvalues 0 = (M.a + M.b) / 2 ∧
      M.toMultiCluster.blockEigenvalues 1 = (M.a - M.b) / 2) ∨
    (M.toMultiCluster.blockEigenvalues 0 = (M.a - M.b) / 2 ∧
      M.toMultiCluster.blockEigenvalues 1 = (M.a + M.b) / 2) := by
  have hsq : √(1 / 2 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have ha : √(1 / 2 : ℝ) * M.a * √(1 / 2 : ℝ) = M.a / 2 := by linear_combination M.a * hsq
  have hb : √(1 / 2 : ℝ) * M.b * √(1 / 2 : ℝ) = M.b / 2 := by linear_combination M.b * hsq
  have htr : M.toMultiCluster.blockEigenvalues 0 + M.toMultiCluster.blockEigenvalues 1 = M.a := by
    have h := M.toMultiCluster.symmBlockMatrix_isHermitian.trace_eq_sum_eigenvalues
    simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      MultiClusterModel.symmBlockMatrix_apply, toMultiCluster_P, toMultiCluster_q,
      blockMatrix_zero_zero, blockMatrix_one_one, RCLike.ofReal_real_eq_id, id_eq,
      ← MultiClusterModel.blockEigenvalues_apply] at h
    rw [ha] at h
    linarith
  have hdet : M.toMultiCluster.blockEigenvalues 0 * M.toMultiCluster.blockEigenvalues 1 =
      ((M.a + M.b) / 2) * ((M.a - M.b) / 2) := by
    have h := M.toMultiCluster.symmBlockMatrix_isHermitian.det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_two, Matrix.det_fin_two, MultiClusterModel.symmBlockMatrix_apply,
      toMultiCluster_P, toMultiCluster_q, blockMatrix_zero_zero, blockMatrix_zero_one,
      blockMatrix_one_zero, blockMatrix_one_one, RCLike.ofReal_real_eq_id, id_eq,
      ← MultiClusterModel.blockEigenvalues_apply] at h
    rw [ha, hb] at h
    linarith
  have hfac : (M.toMultiCluster.blockEigenvalues 0 - (M.a + M.b) / 2) *
      (M.toMultiCluster.blockEigenvalues 0 - (M.a - M.b) / 2) = 0 := by
    linear_combination M.toMultiCluster.blockEigenvalues 0 * htr - hdet
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- Multiset of eigenvalues of `M.toMultiCluster.tildeP` equals `{(a + b)/2, (a - b)/2}`. -/
theorem blockEigenvalues_multiset :
    Finset.univ.val.map M.toMultiCluster.blockEigenvalues =
      {(M.a + M.b) / 2, (M.a - M.b) / 2} := by
  have huniv : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
  rw [huniv]
  rcases M.blockEigenvalues_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [h0, h1]
  · simpa [h0, h1] using Multiset.pair_comm ((M.a - M.b) / 2) ((M.a + M.b) / 2)

/-- When `b ≠ 0`, each `Q`-orthonormal right eigenvector `ϱ_j` of `M.toMultiCluster.tildeP` is
`±(1, 1)` or `±(1, -1)` according to whether its eigenvalue is `(a + b) / 2` or `(a - b) / 2`. -/
theorem blockRightEigenvec_eq_pm_of_b_ne_zero (hb : M.b ≠ 0) (j : Fin 2) :
    (M.toMultiCluster.blockEigenvalues j = (M.a + M.b) / 2 →
      M.toMultiCluster.blockRightEigenvec j = eigenvecPlus ∨
        M.toMultiCluster.blockRightEigenvec j = -eigenvecPlus) ∧
    (M.toMultiCluster.blockEigenvalues j = (M.a - M.b) / 2 →
      M.toMultiCluster.blockRightEigenvec j = eigenvecMinus ∨
        M.toMultiCluster.blockRightEigenvec j = -eigenvecMinus) := by
  have h0 := congrFun (M.toMultiCluster.tildeP_mulVec_blockRightEigenvec j) 0
  have hnorm := M.toMultiCluster.blockRightEigenvec_orthonormal j j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, MultiClusterModel.tildeP_apply,
    toMultiCluster_P, toMultiCluster_q, blockMatrix_zero_zero, blockMatrix_zero_one,
    Pi.smul_apply, smul_eq_mul, ↓reduceIte] at h0 hnorm
  constructor
  · intro hj; rw [hj] at h0
    have heq :
        M.toMultiCluster.blockRightEigenvec j 0 = M.toMultiCluster.blockRightEigenvec j 1 := by
      have : M.b * (M.toMultiCluster.blockRightEigenvec j 1 -
          M.toMultiCluster.blockRightEigenvec j 0) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hb]
    have hsq : M.toMultiCluster.blockRightEigenvec j 0 ^ 2 = 1 := by
      rw [← heq] at hnorm; nlinarith
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exact Or.inl (by ext s; fin_cases s <;> simp [eigenvecPlus, hpos, ← heq])
    · exact Or.inr (by ext s; fin_cases s <;> simp [eigenvecPlus, hneg, ← heq])
  · intro hj; rw [hj] at h0
    have heq : M.toMultiCluster.blockRightEigenvec j 1 =
        -M.toMultiCluster.blockRightEigenvec j 0 := by
      have : M.b * (M.toMultiCluster.blockRightEigenvec j 1 +
          M.toMultiCluster.blockRightEigenvec j 0) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hb]
    have hsq : M.toMultiCluster.blockRightEigenvec j 0 ^ 2 = 1 := by
      rw [heq] at hnorm; nlinarith
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exact Or.inl (by ext s; fin_cases s <;> simp [eigenvecMinus, hpos, heq])
    · exact Or.inr (by ext s; fin_cases s <;> simp [eigenvecMinus, hneg, heq])

/-- Two-cluster limiting spectral measure formula (`main.tex`, eq. (5) `eq:MadImp`):
`ν = ∑_i (δ_{(a+b)/2 · κ_i} + δ_{(a-b)/2 · κ_i})`. -/
theorem spectralMeasure_eq :
    M.toMultiCluster.spectralMeasure =
      Measure.sum fun i : M.toMultiCluster.kernelEigenIdx ↦
        Measure.dirac ((M.a + M.b) / 2 * M.toMultiCluster.kernelEigenvalues i) +
          Measure.dirac ((M.a - M.b) / 2 * M.toMultiCluster.kernelEigenvalues i) := by
  ext s hs
  rw [MultiClusterModel.spectralMeasure, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  have hprod : ∑' p : Fin 2 × M.toMultiCluster.kernelEigenIdx,
      Measure.dirac (M.toMultiCluster.blockEigenvaluePair p) s =
      ∑' (i : M.toMultiCluster.kernelEigenIdx) (j : Fin 2),
        Measure.dirac (M.toMultiCluster.blockEigenvaluePair (j, i)) s := by
    rw [tsum_prod (f := fun j i ↦ Measure.dirac (M.toMultiCluster.blockEigenvaluePair (j, i)) s),
      tsum_comm]
  rw [hprod]
  refine tsum_congr fun i ↦ ?_
  simp only [tsum_fintype, Fin.sum_univ_two, add_apply,
    MultiClusterModel.blockEigenvaluePair_apply]
  rcases M.blockEigenvalues_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1, add_comm]

end TwoClusterModel

end Papers.arxiv_2608_11321
