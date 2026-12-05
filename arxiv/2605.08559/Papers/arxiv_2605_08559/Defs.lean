module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, "Structure-Preserving
   Reconstruction of Convex Lipschitz Functionals on Hilbert Spaces from Finite Samples",
   arXiv:2605.08559, https://arxiv.org/abs/2605.08559. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Set.Card

/-!
# Deep Learning Models, PReLU–Max Networks, and Convex Neural Functionals

This module formalizes the preliminary notation, deep learning architectures, and structural
regularity lemma for `arXiv:2605.08559` under standard Lean axioms:

1. **Euclidean operator norm, optimal Lipschitz constant, and sparse parameter counts**:
   `euclidOpNorm`, `optimalLip`, and the sparse nonzero parameter count `nnzCount` (with
   constituents `nnzVec`, `nnzMatrix`, `nnzLayer`, `nnzChain`) on `NeuralNetwork.ANN`.
2. **Parametric ReLU and max-pooling layers**: `prelu`, `preluVec`, `IsLayerPartition`, and
   `maxPool`, together with their monotonicity, convexity, and `1`-Lipschitz contractivity on
   Euclidean spaces.
3. **Positive-weight PReLU–max networks**: `PReLUMaxHiddenLayer`, `PReLUMaxChain`, and the proof
   that every admissible positive-weight PReLU–max network is convex, coordinatewise
   non-decreasing, and Lipschitz with constant bounded by the product of its Euclidean layer
   operator norms.
4. **Convex neural functionals (CNFs)**: `ConvexNeuralFunctional`, `IsCNF`, the depth-`2`
   max-envelope head constructor `maxAffineHeadChain`, and concrete positive and negative
   benchmarks on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2605_08559.euclidOpNorm`: Euclidean `2 → 2` matrix operator norm.
- `Papers.arxiv_2605_08559.optimalLip`: optimal nonnegative Lipschitz constant `sInf` of a map.
- `Papers.arxiv_2605_08559.nnzVec`, `Papers.arxiv_2605_08559.nnzMatrix`,
  `Papers.arxiv_2605_08559.nnzLayer`, `Papers.arxiv_2605_08559.nnzChain`,
  `Papers.arxiv_2605_08559.nnzCount`: sparse nonzero parameter count on `NeuralNetwork.ANN`.
- `Papers.arxiv_2605_08559.prelu`, `Papers.arxiv_2605_08559.preluVec`: scalar and vector
  parametric ReLU activations.
- `Papers.arxiv_2605_08559.IsLayerPartition`, `Papers.arxiv_2605_08559.maxPool`: non-empty
  pairwise-disjoint pooling partitions and coordinatewise max-pooling layers.
- `Papers.arxiv_2605_08559.PReLUMaxHiddenLayer`, `Papers.arxiv_2605_08559.PReLUMaxChain`,
  `Papers.arxiv_2605_08559.PReLUMaxChain.convexOn_eval`,
  `Papers.arxiv_2605_08559.PReLUMaxChain.monotone_eval`,
  `Papers.arxiv_2605_08559.PReLUMaxChain.lipschitzWith_evalEuclid`,
  `Papers.arxiv_2605_08559.PReLUMaxChain.optimalLip_evalEuclid_le`: finite-dimensional
  positive-weight PReLU–max networks and their convexity, monotonicity, and Lipschitz bounds.
- `Papers.arxiv_2605_08559.ConvexNeuralFunctional`, `Papers.arxiv_2605_08559.IsCNF`,
  `Papers.arxiv_2605_08559.maxAffineHeadChain`, `Papers.arxiv_2605_08559.coordMaxCNF₂`:
  infinite-dimensional convex neural functionals on real Hilbert spaces and benchmarks.

## Source correspondence

From `Main.tex`:

- `\label{s:Notation}`: `euclidOpNorm`, `optimalLip`, `nnzCount`.
- `\label{s:Prelims__ss:DeepLearningModels}`, `\label{eq:max_pooling}`: `prelu`, `preluVec`,
  `IsLayerPartition`, `maxPool`.
- `\label{defn:CNFs}`, `\label{eq:maxpooling}`: `PReLUMaxHiddenLayer`,
  `PReLUMaxChain`, `ConvexNeuralFunctional`, `IsCNF`.
- `\label{lem:positive_weight_relu_max_convex_monotone}`:
  `PReLUMaxChain.convexOn_eval`, `PReLUMaxChain.convexOn_evalEuclid`,
  `PReLUMaxChain.monotone_eval`, `PReLUMaxChain.lipschitzWith_evalEuclid`,
  `PReLUMaxChain.optimalLip_evalEuclid_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08559

open scoped Function RealInnerProductSpace

/-! ### 1. Euclidean Operator Norm, Optimal Lipschitz Constant, and Sparse Parameter Count -/

section NormsAndSparsity

/-- Operator norm `‖A‖_{2 → 2}` of a real matrix `A ∈ ℝ^{n × m}` acting as a continuous linear
map from `EuclideanSpace ℝ (Fin m)` to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclidOpNorm {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

lemma euclidOpNorm_def {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    euclidOpNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := rfl

lemma euclidOpNorm_nonneg {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ euclidOpNorm A :=
  norm_nonneg _

@[simp, grind =] lemma euclidOpNorm_zero {m n : ℕ} :
    euclidOpNorm (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by simp [euclidOpNorm]

/-- Submultiplicative action bound `‖A x‖_2 ≤ ‖A‖_{2 → 2} ‖x‖_2` on Euclidean space. -/
theorem norm_toLp_mulVec_le_euclidOpNorm {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ≤ euclidOpNorm A * ‖x‖ :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm x

/-- Every matrix `A` acts as an `(euclidOpNorm A)`-Lipschitz map between Euclidean spaces. -/
theorem lipschitzWith_toEuclideanLin {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    LipschitzWith (euclidOpNorm A).toNNReal
      (fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (A.mulVec x.ofLp)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (euclidOpNorm_nonneg A), dist_eq_norm, dist_eq_norm]
  have hsub : WithLp.toLp 2 (A.mulVec x.ofLp) - WithLp.toLp 2 (A.mulVec y.ofLp) =
      WithLp.toLp 2 (A.mulVec (x - y).ofLp) := by ext i; simp [Matrix.mulVec_sub]
  rw [hsub]
  exact norm_toLp_mulVec_le_euclidOpNorm A (x - y)

/-- The `m × m` identity matrix has Euclidean operator norm at most `1`. -/
theorem euclidOpNorm_one_le {m : ℕ} :
    euclidOpNorm (1 : Matrix (Fin m) (Fin m) ℝ) ≤ 1 := by
  have hid : (Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    ext x i
    change ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec x.ofLp) i = x i
    rw [Matrix.one_mulVec]
  rw [euclidOpNorm_def, hid]
  exact ContinuousLinearMap.norm_id_le

/-- For `0 < m`, the `m × m` identity matrix has Euclidean operator norm equal to `1`. -/
theorem euclidOpNorm_one {m : ℕ} (hm : 0 < m) :
    euclidOpNorm (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  refine le_antisymm euclidOpNorm_one_le ?_
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hbound := norm_toLp_mulVec_le_euclidOpNorm (1 : Matrix (Fin m) (Fin m) ℝ) e₀
  rw [Matrix.one_mulVec, WithLp.toLp_ofLp, he₀, mul_one] at hbound
  exact hbound

/-- Optimal (smallest nonnegative) Lipschitz constant `\mathrm{Lip}(f)` of a map `f : X → Y`
between pseudometric spaces. -/
noncomputable def optimalLip {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : ℝ :=
  sInf { K : ℝ | 0 ≤ K ∧ LipschitzWith K.toNNReal f }

lemma optimalLip_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    optimalLip f = sInf { K : ℝ | 0 ≤ K ∧ LipschitzWith K.toNNReal f } := rfl

/-- The optimal Lipschitz constant is always nonnegative. -/
theorem optimalLip_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : 0 ≤ optimalLip f :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Any nonnegative Lipschitz constant `K` upper-bounds `optimalLip f`. -/
theorem optimalLip_le_of_lipschitzWith {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {K : ℝ} (hK : 0 ≤ K) (hf : LipschitzWith K.toNNReal f) :
    optimalLip f ≤ K :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hK, hf⟩

/-- Any `NNReal` Lipschitz constant `K` upper-bounds `optimalLip f`. -/
theorem optimalLip_le_of_lipschitzWith_nnreal {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {K : NNReal} (hf : LipschitzWith K f) :
    optimalLip f ≤ K :=
  optimalLip_le_of_lipschitzWith K.coe_nonneg (by simpa using hf)

/-- Every Lipschitz map achieves its infimal Lipschitz constant `optimalLip f`. -/
theorem lipschitzWith_optimalLip {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : ∃ K : ℝ, 0 ≤ K ∧ LipschitzWith K.toNNReal f) :
    LipschitzWith (optimalLip f).toNNReal f := by
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ (optimalLip_nonneg f)]
  intro x y
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hzero | hpos
  · obtain ⟨K, hK₀, hKLip⟩ := hf
    have hd := (lipschitzWith_iff_dist_le_mul.mp hKLip) x y
    rw [Real.coe_toNNReal _ hK₀, ← hzero, mul_zero] at hd
    exact le_trans hd (by rw [← hzero, mul_zero])
  · rw [← div_le_iff₀ hpos]
    obtain ⟨K₀, hK₀, hLip₀⟩ := hf
    refine le_csInf ⟨K₀, hK₀, hLip₀⟩ fun K hK ↦ ?_
    rw [div_le_iff₀ hpos]
    have hd := (lipschitzWith_iff_dist_le_mul.mp hK.2) x y
    rwa [Real.coe_toNNReal _ hK.1] at hd

/-- Distance bound `dist (f x) (f y) ≤ optimalLip f * dist x y` for any Lipschitz map `f`. -/
theorem dist_le_optimalLip_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : ∃ K : ℝ, 0 ≤ K ∧ LipschitzWith K.toNNReal f) (x y : X) :
    dist (f x) (f y) ≤ optimalLip f * dist x y := by
  have h := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_optimalLip hf)) x y
  rwa [Real.coe_toNNReal _ (optimalLip_nonneg f)] at h

/-- Number of nonzero entries in a coordinate vector `v : Fin n → ℝ`. -/
noncomputable def nnzVec {n : ℕ} (v : Fin n → ℝ) : ℕ :=
  Set.ncard { i : Fin n | v i ≠ 0 }

lemma nnzVec_def {n : ℕ} (v : Fin n → ℝ) : nnzVec v = Set.ncard { i : Fin n | v i ≠ 0 } := rfl

@[simp, grind =] lemma nnzVec_zero {n : ℕ} : nnzVec (0 : Fin n → ℝ) = 0 := by simp [nnzVec]

lemma nnzVec_le {n : ℕ} (v : Fin n → ℝ) : nnzVec v ≤ n := by
  rw [nnzVec_def]; exact (Set.ncard_le_card _).trans_eq (by simp)

lemma nnzVec_add_le {n : ℕ} (u v : Fin n → ℝ) : nnzVec (u + v) ≤ nnzVec u + nnzVec v := by
  have hsub : { i : Fin n | (u + v) i ≠ 0 } ⊆
      { i : Fin n | u i ≠ 0 } ∪ { i : Fin n | v i ≠ 0 } := by
    intro i hi
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hi
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra h; push Not at h; exact hi (by simp [h.1, h.2])
  exact le_trans (Set.ncard_le_ncard hsub) (Set.ncard_union_le _ _)

lemma nnzVec_smul_le {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : nnzVec (c • v) ≤ nnzVec v := by
  refine Set.ncard_le_ncard fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hi ⊢
  exact right_ne_zero_of_mul hi

@[simp, grind =]
lemma nnzVec_append {m₁ m₂ : ℕ} (u : Fin m₁ → ℝ) (v : Fin m₂ → ℝ) :
    nnzVec (Fin.append u v) = nnzVec u + nnzVec v := by
  have hinj₁ : Function.Injective (Fin.castAdd m₂ : Fin m₁ → Fin (m₁ + m₂)) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hinj₂ : Function.Injective (Fin.natAdd m₁ : Fin m₂ → Fin (m₁ + m₂)) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  let s₁ : Set (Fin (m₁ + m₂)) := Fin.castAdd m₂ '' { i : Fin m₁ | u i ≠ 0 }
  let s₂ : Set (Fin (m₁ + m₂)) := Fin.natAdd m₁ '' { j : Fin m₂ | v j ≠ 0 }
  have hunion : { k : Fin (m₁ + m₂) | Fin.append u v k ≠ 0 } = s₁ ∪ s₂ := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Set.mem_ofPred_eq, Fin.append_left, Set.mem_union, s₁, s₂, Set.mem_image]
      refine ⟨fun hi ↦ Or.inl ⟨i, hi, rfl⟩, ?_⟩
      rintro (⟨i', hi', heq⟩ | ⟨j', _, heq⟩)
      · cases hinj₁ heq; exact hi'
      · exfalso; have hv := congrArg Fin.val heq; simp at hv; omega
    · simp only [Set.mem_ofPred_eq, Fin.append_right, Set.mem_union, s₁, s₂, Set.mem_image]
      refine ⟨fun hj ↦ Or.inr ⟨j, hj, rfl⟩, ?_⟩
      rintro (⟨i', _, heq⟩ | ⟨j', hj', heq⟩)
      · exfalso; have hv := congrArg Fin.val heq; simp at hv; omega
      · cases hinj₂ heq; exact hj'
  have hinter : s₁ ∩ s₂ = ∅ := by
    ext k; simp only [Set.mem_inter_iff, s₁, s₂, Set.mem_image, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨i, _, rfl⟩, ⟨j, _, heq⟩⟩
    have hv := congrArg Fin.val heq; simp at hv; omega
  have hcard := Set.ncard_union_add_ncard_inter s₁ s₂
  rw [hinter, Set.ncard_empty, add_zero, Set.ncard_image_of_injective _ hinj₁,
    Set.ncard_image_of_injective _ hinj₂] at hcard
  rw [nnzVec_def, nnzVec_def, nnzVec_def, hunion, hcard]

/-- Number of nonzero entries in a matrix `W : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def nnzMatrix {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : ℕ :=
  Set.ncard { p : Fin n × Fin m | W p.1 p.2 ≠ 0 }

lemma nnzMatrix_def {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    nnzMatrix W = Set.ncard { p : Fin n × Fin m | W p.1 p.2 ≠ 0 } := rfl

@[simp, grind =] lemma nnzMatrix_zero {m n : ℕ} :
    nnzMatrix (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by simp [nnzMatrix]

lemma nnzMatrix_le {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : nnzMatrix W ≤ n * m := by
  rw [nnzMatrix_def]; exact (Set.ncard_le_card _).trans_eq (by simp [Nat.mul_comm])

lemma nnzMatrix_smul_le {m n : ℕ} (c : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    nnzMatrix (c • W) ≤ nnzMatrix W := by
  refine Set.ncard_le_ncard fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul] at hp ⊢
  exact right_ne_zero_of_mul hp

@[simp, grind =] lemma nnzMatrix_one (n : ℕ) :
    nnzMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = n := by
  have heq : { p : Fin n × Fin n | (1 : Matrix (Fin n) (Fin n) ℝ) p.1 p.2 ≠ 0 } =
      (fun i : Fin n ↦ (i, i)) '' Set.univ := by ext ⟨i, j⟩; simp [Matrix.one_apply, eq_comm]
  rw [nnzMatrix_def, heq, Set.ncard_image_of_injective _ (fun i j h ↦ (Prod.mk.inj h).1)]; simp

lemma nnzVec_mulVec_le {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    nnzVec (W.mulVec v) ≤ nnzMatrix W := by
  have hsub : { i : Fin n | (W.mulVec v) i ≠ 0 } ⊆
      Prod.fst '' { p : Fin n × Fin m | W p.1 p.2 ≠ 0 } := by
    intro i hi
    simp only [Set.mem_ofPred_eq, Matrix.mulVec, dotProduct] at hi
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact ⟨(i, j), left_ne_zero_of_mul hj, rfl⟩
  exact le_trans (Set.ncard_le_ncard hsub) Set.ncard_image_le

lemma nnzMatrix_mul_le {l m n : ℕ} (W₁ : Matrix (Fin n) (Fin m) ℝ)
    (W₂ : Matrix (Fin m) (Fin l) ℝ) :
    nnzMatrix (W₁ * W₂) ≤ nnzMatrix W₁ * nnzMatrix W₂ := by
  let s₁ := { p : Fin n × Fin m | W₁ p.1 p.2 ≠ 0 }
  let s₂ := { q : Fin m × Fin l | W₂ q.1 q.2 ≠ 0 }
  have hsub : { r : Fin n × Fin l | (W₁ * W₂) r.1 r.2 ≠ 0 } ⊆
      (fun pq : (Fin n × Fin m) × (Fin m × Fin l) ↦ (pq.1.1, pq.2.2)) '' (s₁ ×ˢ s₂) := by
    rintro ⟨i, k⟩ hik
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply] at hik
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hik
    exact ⟨((i, j), (j, k)), ⟨left_ne_zero_of_mul hj, right_ne_zero_of_mul hj⟩, rfl⟩
  calc nnzMatrix (W₁ * W₂)
      ≤ Set.ncard ((fun pq : (Fin n × Fin m) × (Fin m × Fin l) ↦ (pq.1.1, pq.2.2)) ''
          (s₁ ×ˢ s₂)) := Set.ncard_le_ncard hsub
    _ ≤ Set.ncard (s₁ ×ˢ s₂) := Set.ncard_image_le
    _ = nnzMatrix W₁ * nnzMatrix W₂ := Set.ncard_prod

private lemma piSingle_castAdd_eq_append {m₁ m₂ : ℕ} (j₁ : Fin m₁) :
    Pi.single (Fin.castAdd m₂ j₁) (1 : ℝ) = Fin.append (Pi.single j₁ 1) (0 : Fin m₂ → ℝ) := by
  ext k; refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
  · simp [Pi.single_apply, Fin.ext_iff]
  · rw [Fin.append_right, Pi.zero_apply, Pi.single_eq_of_ne]
    intro h; have hv := congrArg Fin.val h; simp at hv; have := j₁.isLt; omega

private lemma piSingle_natAdd_eq_append {m₁ m₂ : ℕ} (j₂ : Fin m₂) :
    Pi.single (Fin.natAdd m₁ j₂) (1 : ℝ) = Fin.append (0 : Fin m₁ → ℝ) (Pi.single j₂ 1) := by
  ext k; refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
  · rw [Fin.append_left, Pi.zero_apply, Pi.single_eq_of_ne]
    intro h; have hv := congrArg Fin.val h; simp at hv; have := k₁.isLt; omega
  · simp [Pi.single_apply, Fin.ext_iff]

@[simp, grind =]
lemma nnzMatrix_blockDiag₂ {m₁ n₁ m₂ n₂ : ℕ}
    (W₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (W₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    nnzMatrix (NeuralNetwork.blockDiag₂Matrix W₁ W₂) = nnzMatrix W₁ + nnzMatrix W₂ := by
  let f₁ : Fin n₁ × Fin m₁ → Fin (n₁ + n₂) × Fin (m₁ + m₂) :=
    fun p ↦ (Fin.castAdd n₂ p.1, Fin.castAdd m₂ p.2)
  let f₂ : Fin n₂ × Fin m₂ → Fin (n₁ + n₂) × Fin (m₁ + m₂) :=
    fun p ↦ (Fin.natAdd n₁ p.1, Fin.natAdd m₁ p.2)
  have hf₁ : Function.Injective f₁ := fun p q h ↦
    Prod.ext (Fin.ext (by simpa [f₁] using congrArg (Fin.val ∘ Prod.fst) h))
      (Fin.ext (by simpa [f₁] using congrArg (Fin.val ∘ Prod.snd) h))
  have hf₂ : Function.Injective f₂ := fun p q h ↦
    Prod.ext (Fin.ext (by simpa [f₂] using congrArg (Fin.val ∘ Prod.fst) h))
      (Fin.ext (by simpa [f₂] using congrArg (Fin.val ∘ Prod.snd) h))
  let s₁ := f₁ '' { p : Fin n₁ × Fin m₁ | W₁ p.1 p.2 ≠ 0 }
  let s₂ := f₂ '' { p : Fin n₂ × Fin m₂ | W₂ p.1 p.2 ≠ 0 }
  have hunion : { p : Fin (n₁ + n₂) × Fin (m₁ + m₂) |
      NeuralNetwork.blockDiag₂Matrix W₁ W₂ p.1 p.2 ≠ 0 } = s₁ ∪ s₂ := by
    ext ⟨i, j⟩
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · have hentry : NeuralNetwork.blockDiag₂Matrix W₁ W₂
          (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁) = W₁ i₁ j₁ := by
        calc NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁)
            = ((NeuralNetwork.blockDiag₂Matrix W₁ W₂).mulVec
                (Pi.single (Fin.castAdd m₂ j₁) 1)) (Fin.castAdd n₂ i₁) := by
                  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          _ = W₁ i₁ j₁ := by
                  rw [piSingle_castAdd_eq_append, NeuralNetwork.mulVec_blockDiag₂Matrix,
                    Fin.append_left]
                  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [Set.mem_ofPred_eq, hentry, Set.mem_union, s₁, s₂, Set.mem_image]
      refine ⟨fun h ↦ Or.inl ⟨(i₁, j₁), h, rfl⟩, ?_⟩
      rintro (⟨⟨i', j'⟩, h', heq⟩ | ⟨⟨i', _⟩, _, heq⟩)
      · have h'eq : f₁ (i', j') = f₁ (i₁, j₁) := heq; cases hf₁ h'eq; exact h'
      · exfalso; have hv := congrArg (Fin.val ∘ Prod.fst) heq; simp [f₂] at hv; omega
    · have hentry : NeuralNetwork.blockDiag₂Matrix W₁ W₂
          (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂) = 0 := by
        calc NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂)
            = ((NeuralNetwork.blockDiag₂Matrix W₁ W₂).mulVec
                (Pi.single (Fin.natAdd m₁ j₂) 1)) (Fin.castAdd n₂ i₁) := by
                  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          _ = 0 := by
                  rw [piSingle_natAdd_eq_append, NeuralNetwork.mulVec_blockDiag₂Matrix,
                    Fin.append_left]
                  simp
      simp only [Set.mem_ofPred_eq, hentry, ne_eq, not_true_eq_false, Set.mem_union, s₁, s₂,
        Set.mem_image, false_iff]
      rintro (⟨⟨_, j'⟩, _, heq⟩ | ⟨⟨i', _⟩, _, heq⟩)
      · have hv := congrArg (Fin.val ∘ Prod.snd) heq; simp [f₁] at hv; omega
      · have hv := congrArg (Fin.val ∘ Prod.fst) heq; simp [f₂] at hv; omega
    · have hentry : NeuralNetwork.blockDiag₂Matrix W₁ W₂
          (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁) = 0 := by
        calc NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁)
            = ((NeuralNetwork.blockDiag₂Matrix W₁ W₂).mulVec
                (Pi.single (Fin.castAdd m₂ j₁) 1)) (Fin.natAdd n₁ i₂) := by
                  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          _ = 0 := by
                  rw [piSingle_castAdd_eq_append, NeuralNetwork.mulVec_blockDiag₂Matrix,
                    Fin.append_right]
                  simp
      simp only [Set.mem_ofPred_eq, hentry, ne_eq, not_true_eq_false, Set.mem_union, s₁, s₂,
        Set.mem_image, false_iff]
      rintro (⟨⟨i', _⟩, _, heq⟩ | ⟨⟨_, j'⟩, _, heq⟩)
      · have hv := congrArg (Fin.val ∘ Prod.fst) heq; simp [f₁] at hv; omega
      · have hv := congrArg (Fin.val ∘ Prod.snd) heq; simp [f₂] at hv; omega
    · have hentry : NeuralNetwork.blockDiag₂Matrix W₁ W₂
          (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂) = W₂ i₂ j₂ := by
        calc NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂)
            = ((NeuralNetwork.blockDiag₂Matrix W₁ W₂).mulVec
                (Pi.single (Fin.natAdd m₁ j₂) 1)) (Fin.natAdd n₁ i₂) := by
                  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          _ = W₂ i₂ j₂ := by
                  rw [piSingle_natAdd_eq_append, NeuralNetwork.mulVec_blockDiag₂Matrix,
                    Fin.append_right]
                  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [Set.mem_ofPred_eq, hentry, Set.mem_union, s₁, s₂, Set.mem_image]
      refine ⟨fun h ↦ Or.inr ⟨(i₂, j₂), h, rfl⟩, ?_⟩
      rintro (⟨⟨i', _⟩, _, heq⟩ | ⟨⟨i', j'⟩, h', heq⟩)
      · exfalso; have hv := congrArg (Fin.val ∘ Prod.fst) heq; simp [f₁] at hv; omega
      · have h'eq : f₂ (i', j') = f₂ (i₂, j₂) := heq; cases hf₂ h'eq; exact h'
  have hinter : s₁ ∩ s₂ = ∅ := by
    ext p; simp only [Set.mem_inter_iff, s₁, s₂, Set.mem_image, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨i₁, j₁⟩, _, rfl⟩, ⟨⟨i₂, j₂⟩, _, heq⟩⟩
    have hv := congrArg (Fin.val ∘ Prod.fst) heq; simp [f₁, f₂] at hv; omega
  have hcard := Set.ncard_union_add_ncard_inter s₁ s₂
  rw [hinter, Set.ncard_empty, add_zero, Set.ncard_image_of_injective _ hf₁,
    Set.ncard_image_of_injective _ hf₂] at hcard
  rw [nnzMatrix_def, nnzMatrix_def, nnzMatrix_def, hunion, hcard]

/-- Number of nonzero affine parameters (weights plus biases) in a single `AffineLayer`. -/
noncomputable def nnzLayer {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℕ :=
  nnzMatrix L.weight + nnzVec L.bias

lemma nnzLayer_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    nnzLayer L = nnzMatrix L.weight + nnzVec L.bias := rfl

@[simp, grind =] lemma nnzLayer_mk {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ) :
    nnzLayer ⟨W, B⟩ = nnzMatrix W + nnzVec B := rfl

lemma nnzLayer_le_paramCount {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    nnzLayer L ≤ L.paramCount := by
  rw [nnzLayer_def, NeuralNetwork.AffineLayer.paramCount_eq]
  have hw := nnzMatrix_le L.weight
  have hb := nnzVec_le L.bias
  nlinarith

lemma nnzLayer_comp_le {m k n : ℕ} (L₂ : NeuralNetwork.AffineLayer k n)
    (L₁ : NeuralNetwork.AffineLayer m k) :
    nnzLayer (L₂.comp L₁) ≤ nnzMatrix L₂.weight * nnzMatrix L₁.weight + nnzLayer L₂ := by
  rw [nnzLayer_def, NeuralNetwork.AffineLayer.weight_comp, NeuralNetwork.AffineLayer.bias_comp,
    nnzLayer_def]
  have hw := nnzMatrix_mul_le L₂.weight L₁.weight
  have hb := le_trans (nnzVec_add_le (L₂.weight.mulVec L₁.bias) L₂.bias)
    (Nat.add_le_add_right (nnzVec_mulVec_le L₂.weight L₁.bias) _)
  omega

@[simp, grind =] lemma nnzLayer_parallel₂ {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer m₁ n₁) (L₂ : NeuralNetwork.AffineLayer m₂ n₂) :
    nnzLayer (L₁.parallel₂ L₂) = nnzLayer L₁ + nnzLayer L₂ := by
  have hw : (L₁.parallel₂ L₂).weight = NeuralNetwork.blockDiag₂Matrix L₁.weight L₂.weight := rfl
  have hb : (L₁.parallel₂ L₂).bias = Fin.append L₁.bias L₂.bias := rfl
  rw [nnzLayer_def, hw, hb, nnzMatrix_blockDiag₂, nnzVec_append, nnzLayer_def, nnzLayer_def]
  omega

/-- Sparse nonzero parameter count across a chain of affine layers `ANNChain`. -/
noncomputable def nnzChain : {m n : ℕ} → NeuralNetwork.ANNChain m n → ℕ
  | _, _, .single L => nnzLayer L
  | _, _, .cons head tail => nnzLayer head + nnzChain tail

@[simp, grind =] lemma nnzChain_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    nnzChain (.single L) = nnzLayer L := rfl

@[simp, grind =] lemma nnzChain_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    nnzChain (.cons head tail) = nnzLayer head + nnzChain tail := rfl

lemma nnzChain_le_paramCount {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    nnzChain c ≤ c.paramCount := by
  induction c with
  | single L => exact nnzLayer_le_paramCount L
  | cons head tail ih =>
    rw [nnzChain_cons, NeuralNetwork.ANNChain.paramCount_cons]
    exact Nat.add_le_add (nnzLayer_le_paramCount head) ih

lemma nnzChain_prependComp_le {m k n : ℕ} (c₁ : NeuralNetwork.ANNChain k n)
    (L₂ : NeuralNetwork.AffineLayer m k) :
    nnzChain (c₁.prependComp L₂) ≤ nnzChain c₁ + nnzChain c₁ * nnzLayer L₂ := by
  cases c₁ with
  | single L₁ =>
    rw [NeuralNetwork.ANNChain.prependComp_single, nnzChain_single, nnzChain_single]
    have hc := nnzLayer_comp_le L₁ L₂
    have hmul : nnzMatrix L₁.weight * nnzMatrix L₂.weight ≤ nnzLayer L₁ * nnzLayer L₂ :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    omega
  | cons head₁ tail₁ =>
    rw [NeuralNetwork.ANNChain.prependComp_cons, nnzChain_cons, nnzChain_cons]
    have hc := nnzLayer_comp_le head₁ L₂
    have hmul : nnzMatrix head₁.weight * nnzMatrix L₂.weight ≤
        (nnzLayer head₁ + nnzChain tail₁) * nnzLayer L₂ :=
      Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_add_right _ _)
    omega

lemma nnzChain_comp_le {m k n : ℕ} (c₁ : NeuralNetwork.ANNChain k n)
    (c₂ : NeuralNetwork.ANNChain m k) :
    nnzChain (c₁.comp c₂) ≤ nnzChain c₁ + nnzChain c₂ + nnzChain c₁ * nnzChain c₂ := by
  induction c₂ with
  | single L₂ =>
    rw [NeuralNetwork.ANNChain.comp_single, nnzChain_single]
    have hp := nnzChain_prependComp_le c₁ L₂
    omega
  | cons head₂ tail₂ ih =>
    calc nnzChain (c₁.comp (.cons head₂ tail₂))
        = nnzLayer head₂ + nnzChain (c₁.comp tail₂) := rfl
      _ ≤ nnzLayer head₂ + (nnzChain c₁ + nnzChain tail₂ + nnzChain c₁ * nnzChain tail₂) :=
          Nat.add_le_add_left (ih c₁) _
      _ ≤ nnzChain c₁ + (nnzLayer head₂ + nnzChain tail₂) +
            nnzChain c₁ * (nnzLayer head₂ + nnzChain tail₂) := by
          have hmul : nnzChain c₁ * nnzChain tail₂ ≤
              nnzChain c₁ * (nnzLayer head₂ + nnzChain tail₂) :=
            Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
          omega

@[simp, grind =]
lemma nnzChain_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : NeuralNetwork.ANNChain m₁ n₁)
    (c₂ : NeuralNetwork.ANNChain m₂ n₂) (h : c₁.length = c₂.length) :
    nnzChain (c₁.parallel₂ c₂ h) = nnzChain c₁ + nnzChain c₂ := by
  induction c₁ generalizing m₂ n₂ with
  | single L₁ =>
    cases c₂ with
    | single L₂ => exact nnzLayer_parallel₂ L₁ L₂
    | cons _ t₂ =>
      have := t₂.one_le_length
      simp only [NeuralNetwork.ANNChain.length_single, NeuralNetwork.ANNChain.length_cons] at h
      omega
  | cons h₁ t₁ ih =>
    cases c₂ with
    | single _ =>
      have := t₁.one_le_length
      simp only [NeuralNetwork.ANNChain.length_cons, NeuralNetwork.ANNChain.length_single] at h
      omega
    | cons h₂ t₂ =>
      have hpar : (NeuralNetwork.ANNChain.cons h₁ t₁).parallel₂ (.cons h₂ t₂) h =
          .cons (h₁.parallel₂ h₂) (t₁.parallel₂ t₂ (Nat.succ.inj h)) := rfl
      rw [hpar, nnzChain_cons, nnzLayer_parallel₂, ih t₂ (Nat.succ.inj h), nnzChain_cons,
        nnzChain_cons]
      omega

/-- Total number of nonzero affine parameters across all layers of a `NeuralNetwork.ANN`. -/
noncomputable def nnzCount (Φ : NeuralNetwork.ANN) : ℕ :=
  nnzChain Φ.chain

lemma nnzCount_def (Φ : NeuralNetwork.ANN) : nnzCount Φ = nnzChain Φ.chain := rfl

@[simp, grind =] lemma nnzCount_mk (m n : ℕ) (c : NeuralNetwork.ANNChain m n) :
    nnzCount ⟨m, n, c⟩ = nnzChain c := rfl

@[simp, grind =] lemma nnzCount_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    nnzCount (NeuralNetwork.ANN.single L) = nnzLayer L := rfl

/-- Sparse nonzero parameter count is bounded above by the dense parameter count. -/
theorem nnzCount_le_paramCount (Φ : NeuralNetwork.ANN) : nnzCount Φ ≤ Φ.paramCount :=
  nnzChain_le_paramCount Φ.chain

/-- Sparse nonzero parameter count of a serial composition `Φ₁.comp Φ₂ h`. -/
theorem nnzCount_comp_le (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    nnzCount (Φ₁.comp Φ₂ h) ≤ nnzCount Φ₁ + nnzCount Φ₂ + nnzCount Φ₁ * nnzCount Φ₂ := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  rcases Φ₂ with ⟨m₂, n₂, c₂⟩
  change m₁ = n₂ at h
  subst h
  exact nnzChain_comp_le c₁ c₂

/-- Sparse nonzero parameter count is additive under synchronous binary parallelization. -/
@[simp, grind =]
theorem nnzCount_parallel₂ (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.length = Φ₂.length) :
    nnzCount (Φ₁.parallel₂ Φ₂ h) = nnzCount Φ₁ + nnzCount Φ₂ :=
  nnzChain_parallel₂ Φ₁.chain Φ₂.chain h

end NormsAndSparsity

/-! ### 2. Parametric ReLU and Max-Pooling Layers -/

section PReLUAndMaxPool

/-- Scalar parametric ReLU activation `\mathrm{PReLU}_\alpha(x) = \mathrm{ReLU}(x) - \alpha \,
\mathrm{ReLU}(-x)`. -/
def prelu (α x : ℝ) : ℝ :=
  NeuralNetwork.relu x - α * NeuralNetwork.relu (-x)

lemma prelu_def (α x : ℝ) :
    prelu α x = NeuralNetwork.relu x - α * NeuralNetwork.relu (-x) := rfl

@[simp, grind =] lemma prelu_zero_right (α : ℝ) : prelu α 0 = 0 := by simp [prelu]
@[simp, grind =] lemma prelu_zero_left (x : ℝ) : prelu 0 x = NeuralNetwork.relu x := by simp [prelu]

@[simp, grind =] lemma prelu_one_left (x : ℝ) : prelu 1 x = x := by
  rw [prelu_def, one_mul, NeuralNetwork.relu_sub_relu_neg]

lemma prelu_of_nonneg {x : ℝ} (α : ℝ) (hx : 0 ≤ x) : prelu α x = x := by
  rw [prelu_def, NeuralNetwork.relu_eq_self_of_nonneg hx,
    NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonpos.mpr hx), mul_zero, sub_zero]

lemma prelu_of_nonpos {x : ℝ} (α : ℝ) (hx : x ≤ 0) : prelu α x = α * x := by
  rw [prelu_def, NeuralNetwork.relu_eq_zero_of_nonpos hx,
    NeuralNetwork.relu_eq_self_of_nonneg (neg_nonneg.mpr hx)]; ring

/-- When `α ≤ 1`, `prelu α x` coincides with the two-piece upper envelope `max x (α * x)`. -/
theorem prelu_eq_max_of_le_one {α : ℝ} (hα : α ≤ 1) (x : ℝ) :
    prelu α x = max x (α * x) := by
  rcases le_total 0 x with hx | hx
  · rw [prelu_of_nonneg α hx, eq_comm, max_eq_left_iff]; nlinarith
  · rw [prelu_of_nonpos α hx, eq_comm, max_eq_right_iff]; nlinarith

/-- For slope `α ∈ [0, 1]`, `prelu α` is monotone on `ℝ`. -/
theorem monotone_prelu {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : Monotone (prelu α) := by
  have heq : prelu α = fun x ↦ max x (α * x) := funext (prelu_eq_max_of_le_one hα.2)
  rw [heq]; exact monotone_id.max (monotone_id.const_mul hα.1)

/-- For slope `α ∈ [0, 1]`, `prelu α` is convex on `ℝ`. -/
theorem convexOn_univ_prelu {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (prelu α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  rw [prelu_eq_max_of_le_one hα.2, prelu_eq_max_of_le_one hα.2, prelu_eq_max_of_le_one hα.2]
  simp only [smul_eq_mul]
  refine max_le ?_ ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · calc α * (a * x + b * y) = a * (α * x) + b * (α * y) := by ring
      _ ≤ a * max x (α * x) + b * max y (α * y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

/-- For slope `α ∈ [0, 1]`, `prelu α` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_prelu {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith 1 (prelu α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [prelu_of_nonneg α hx, prelu_of_nonneg α hy]
  · rw [prelu_of_nonneg α hx, prelu_of_nonpos α hy,
      abs_of_nonneg (by nlinarith [hα.1, hα.2]), abs_of_nonneg (by linarith)]
    nlinarith [hα.1, hα.2]
  · rw [prelu_of_nonpos α hx, prelu_of_nonneg α hy,
      abs_of_nonpos (by nlinarith [hα.1, hα.2]), abs_of_nonpos (by linarith)]
    nlinarith [hα.1, hα.2]
  · rw [prelu_of_nonpos α hx, prelu_of_nonpos α hy, ← mul_sub, abs_mul, abs_of_nonneg hα.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hα.2

/-- Coordinatewise parametric ReLU activation on `Fin n → ℝ` with slope vector `α : Fin n → ℝ`. -/
def preluVec {n : ℕ} (α u : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ prelu (α i) (u i)

lemma preluVec_def {n : ℕ} (α u : Fin n → ℝ) : preluVec α u = fun i ↦ prelu (α i) (u i) := rfl

@[simp, grind =] lemma preluVec_apply {n : ℕ} (α u : Fin n → ℝ) (i : Fin n) :
    preluVec α u i = prelu (α i) (u i) := rfl

@[simp, grind =] lemma preluVec_ones {n : ℕ} (u : Fin n → ℝ) : preluVec (fun _ ↦ 1) u = u := by
  ext i; simp

@[simp, grind =] lemma preluVec_zeros {n : ℕ} (u : Fin n → ℝ) :
    preluVec 0 u = NeuralNetwork.multidimAct NeuralNetwork.relu u := by ext i; simp

/-- Coordinatewise monotonicity of `preluVec α` when all slopes lie in `[0, 1]`. -/
theorem monotone_preluVec {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (preluVec α) :=
  fun _ _ huv i ↦ monotone_prelu (hα i) (huv i)

/-- Coordinatewise Jensen inequality for `preluVec α` when all slopes lie in `[0, 1]`. -/
theorem preluVec_combo_le {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    {u v : Fin n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    preluVec α (a • u + b • v) ≤ a • preluVec α u + b • preluVec α v :=
  fun i ↦ (convexOn_univ_prelu (hα i)).2 trivial trivial ha hb hab

/-- Componentwise convexity of `preluVec α` when all slopes lie in `[0, 1]`. -/
theorem convexOn_univ_preluVec_coord {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    ConvexOn ℝ Set.univ (fun u : Fin n → ℝ ↦ preluVec α u i) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ preluVec_combo_le hα ha hb hab i⟩

/-- Euclidean `1`-Lipschitz contractivity of `preluVec α` when all slopes lie in `[0, 1]`. -/
theorem norm_toLp_preluVec_sub_le {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (preluVec α x.ofLp) - WithLp.toLp 2 (preluVec α y.ofLp)‖ ≤ ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlip := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_one_prelu (hα i)))
    (x.ofLp i) (y.ofLp i)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
  exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using hlip)

/-- Bundled `LipschitzWith 1` statement for `preluVec α` on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_one_preluVec {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (preluVec α x.ofLp)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa [dist_eq_norm] using norm_toLp_preluVec_sub_le hα x y

/-- Predicate asserting that `P : Fin d → Finset (Fin d')` partitions `Fin d'` into `d`
non-empty pairwise-disjoint subsets. -/
def IsLayerPartition {d' d : ℕ} (P : Fin d → Finset (Fin d')) : Prop :=
  (∀ k, (P k).Nonempty) ∧ Pairwise (Disjoint on P) ∧ ∀ i : Fin d', ∃ k, i ∈ P k

lemma isLayerPartition_def {d' d : ℕ} (P : Fin d → Finset (Fin d')) :
    IsLayerPartition P =
      ((∀ k, (P k).Nonempty) ∧ Pairwise (Disjoint on P) ∧ ∀ i : Fin d', ∃ k, i ∈ P k) := rfl

@[simp, grind =] lemma isLayerPartition_iff {d' d : ℕ} (P : Fin d → Finset (Fin d')) :
    IsLayerPartition P ↔
      (∀ k, (P k).Nonempty) ∧ Pairwise (Disjoint on P) ∧ ∀ i : Fin d', ∃ k, i ∈ P k := Iff.rfl

namespace IsLayerPartition

lemma nonempty {d' d : ℕ} {P : Fin d → Finset (Fin d')} (hP : IsLayerPartition P) (k : Fin d) :
    (P k).Nonempty := hP.1 k

lemma pairwiseDisjoint {d' d : ℕ} {P : Fin d → Finset (Fin d')} (hP : IsLayerPartition P) :
    Pairwise (Disjoint on P) := hP.2.1

lemma cover {d' d : ℕ} {P : Fin d → Finset (Fin d')} (hP : IsLayerPartition P) (i : Fin d') :
    ∃ k, i ∈ P k := hP.2.2 i

/-- Every partition of `Fin d'` into `d` non-empty parts satisfies `d ≤ d'`. -/
theorem le_dim {d' d : ℕ} {P : Fin d → Finset (Fin d')} (hP : IsLayerPartition P) :
    d ≤ d' := by
  have hp : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint P :=
    fun _ _ _ _ hne ↦ hP.pairwiseDisjoint hne
  calc d = ∑ _k : Fin d, 1 := by simp
    _ ≤ ∑ k : Fin d, (P k).card := Finset.sum_le_sum fun k _ ↦ (hP.nonempty k).card_pos
    _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion hp).symm
    _ ≤ (Finset.univ : Finset (Fin d')).card := Finset.card_le_card (Finset.subset_univ _)
    _ = d' := Fintype.card_fin d'

end IsLayerPartition

/-- The trivial single-block partition `fun _ : Fin 1 ↦ Finset.univ` is a valid layer partition
whenever `0 < d'`. -/
theorem isLayerPartition_univ {d' : ℕ} (hd' : 0 < d') :
    IsLayerPartition (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin d'))) :=
  ⟨fun _ ↦ ⟨⟨0, hd'⟩, Finset.mem_univ _⟩,
   fun k₁ k₂ hne ↦ absurd (Subsingleton.elim k₁ k₂) hne,
   fun i ↦ ⟨0, Finset.mem_univ i⟩⟩

/-- Max-pooling layer mapping `z : Fin d' → ℝ` to `k ↦ max_{i ∈ P k} z i` (returning `0` if
`P k` is empty). -/
def maxPool {d' d : ℕ} (P : Fin d → Finset (Fin d')) (z : Fin d' → ℝ) : Fin d → ℝ :=
  fun k ↦ if h : (P k).Nonempty then (P k).sup' h z else 0

lemma maxPool_def {d' d : ℕ} (P : Fin d → Finset (Fin d')) (z : Fin d' → ℝ) :
    maxPool P z = fun k ↦ if h : (P k).Nonempty then (P k).sup' h z else 0 := rfl

@[simp, grind =] lemma maxPool_apply {d' d : ℕ} (P : Fin d → Finset (Fin d')) (z : Fin d' → ℝ)
    (k : Fin d) : maxPool P z k = if h : (P k).Nonempty then (P k).sup' h z else 0 := rfl

lemma maxPool_apply_of_nonempty {d' d : ℕ} (P : Fin d → Finset (Fin d')) (z : Fin d' → ℝ)
    {k : Fin d} (hk : (P k).Nonempty) : maxPool P z k = (P k).sup' hk z := by
  simp [maxPool, hk]

lemma maxPool_univ {d' : ℕ} (hd' : 0 < d') (z : Fin d' → ℝ) (k : Fin 1) :
    maxPool (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin d'))) z k =
      Finset.univ.sup' ⟨⟨0, hd'⟩, Finset.mem_univ _⟩ z := by
  exact maxPool_apply_of_nonempty _ z ⟨⟨0, hd'⟩, Finset.mem_univ _⟩

/-- Coordinatewise monotonicity of `maxPool P`. -/
theorem monotone_maxPool {d' d : ℕ} (P : Fin d → Finset (Fin d')) : Monotone (maxPool P) := by
  intro z₁ z₂ hz k; simp only [maxPool_apply]; split_ifs with hk
  · exact Finset.sup'_le hk _ fun i hi ↦ le_trans (hz i) (Finset.le_sup' z₂ hi)
  · exact le_rfl

/-- Coordinatewise Jensen inequality for `maxPool P`. -/
theorem maxPool_combo_le {d' d : ℕ} (P : Fin d → Finset (Fin d')) {z₁ z₂ : Fin d' → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    maxPool P (a • z₁ + b • z₂) ≤ a • maxPool P z₁ + b • maxPool P z₂ := by
  intro k; simp only [maxPool_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hk
  · exact Finset.sup'_le hk _ fun i hi ↦ add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' z₁ hi) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' z₂ hi) hb)
  · linarith

/-- Componentwise convexity of `maxPool P`. -/
theorem convexOn_univ_maxPool_coord {d' d : ℕ} (P : Fin d → Finset (Fin d')) (k : Fin d) :
    ConvexOn ℝ Set.univ (fun z : Fin d' → ℝ ↦ maxPool P z k) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ maxPool_combo_le P ha hb k⟩

/-- Euclidean `1`-Lipschitz contractivity of `maxPool P` whenever `P` has pairwise-disjoint
pooling blocks. -/
theorem norm_toLp_maxPool_sub_le {d' d : ℕ} {P : Fin d → Finset (Fin d')}
    (hdisj : Pairwise (Disjoint on P)) (x y : EuclideanSpace ℝ (Fin d')) :
    ‖WithLp.toLp 2 (maxPool P x.ofLp) - WithLp.toLp 2 (maxPool P y.ofLp)‖ ≤ ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hblock : ∀ k : Fin d,
      ‖maxPool P x.ofLp k - maxPool P y.ofLp k‖ ^ 2 ≤
        ∑ i ∈ P k, ‖x.ofLp i - y.ofLp i‖ ^ 2 := fun k ↦ by
    simp only [maxPool_apply]; split_ifs with hk
    · obtain ⟨i₁, hi₁, hxi₁⟩ := Finset.exists_mem_eq_sup' hk x.ofLp
      obtain ⟨i₂, hi₂, hyi₂⟩ := Finset.exists_mem_eq_sup' hk y.ofLp
      rw [hxi₁, hyi₂]
      rcases le_total (y.ofLp i₂) (x.ofLp i₁) with hle | hle
      · have hy_le : y.ofLp i₁ ≤ y.ofLp i₂ := by rw [← hyi₂]; exact Finset.le_sup' y.ofLp hi₁
        have habs : |x.ofLp i₁ - y.ofLp i₂| ≤ |x.ofLp i₁ - y.ofLp i₁| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonneg (sub_nonneg.mpr (le_trans hy_le hle))]; linarith
        exact le_trans (sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using habs))
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x.ofLp i - y.ofLp i‖) hi₁)
      · have hx_le : x.ofLp i₂ ≤ x.ofLp i₁ := by rw [← hxi₁]; exact Finset.le_sup' x.ofLp hi₂
        have habs : |x.ofLp i₁ - y.ofLp i₂| ≤ |x.ofLp i₂ - y.ofLp i₂| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle),
            abs_of_nonpos (sub_nonpos.mpr (le_trans hx_le hle))]; linarith
        exact le_trans (sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using habs))
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x.ofLp i - y.ofLp i‖) hi₂)
    · simpa using Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x.ofLp i - y.ofLp i‖
  have hp : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint P :=
    fun _ _ _ _ hne ↦ hdisj hne
  calc ∑ k : Fin d, ‖(WithLp.toLp 2 (maxPool P x.ofLp) - WithLp.toLp 2 (maxPool P y.ofLp)) k‖ ^ 2
      = ∑ k : Fin d, ‖maxPool P x.ofLp k - maxPool P y.ofLp k‖ ^ 2 := rfl
    _ ≤ ∑ k ∈ Finset.univ, ∑ i ∈ P k, ‖x.ofLp i - y.ofLp i‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hblock k
    _ = ∑ i ∈ Finset.univ.biUnion P, ‖x.ofLp i - y.ofLp i‖ ^ 2 := (Finset.sum_biUnion hp).symm
    _ ≤ ∑ i ∈ Finset.univ, ‖x.ofLp i - y.ofLp i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Bundled `LipschitzWith 1` statement for `maxPool P` under pairwise disjointness. -/
theorem lipschitzWith_one_maxPool {d' d : ℕ} {P : Fin d → Finset (Fin d')}
    (hdisj : Pairwise (Disjoint on P)) :
    LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin d') ↦ WithLp.toLp 2 (maxPool P x.ofLp)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa [dist_eq_norm] using norm_toLp_maxPool_sub_le hdisj x y

end PReLUAndMaxPool

/-! ### 3. Positive-Weight PReLU–Max Networks and Regularity Lemma -/

section PReLUMaxNetworks

/-- Pure-data representation of a single hidden PReLU–max-pooling layer mapping `ℝ^{inDim}` to
`ℝ^{outDim}` via `prePoolDim` pre-pooling PReLU neurons. -/
@[ext]
structure PReLUMaxHiddenLayer (inDim prePoolDim outDim : ℕ) where
  /-- Pre-pooling weight matrix `A ∈ ℝ^{prePoolDim × inDim}`. -/
  weight : Matrix (Fin prePoolDim) (Fin inDim) ℝ
  /-- Pre-pooling bias vector `b ∈ ℝ^{prePoolDim}`. -/
  bias : Fin prePoolDim → ℝ
  /-- PReLU gating/slope vector `α ∈ ℝ^{prePoolDim}`. -/
  slope : Fin prePoolDim → ℝ
  /-- Max-pooling partition grouping `Fin prePoolDim` into `outDim` subsets. -/
  pool : Fin outDim → Finset (Fin prePoolDim)

namespace PReLUMaxHiddenLayer

/-- Forward evaluation `z ↦ maxPool pool (preluVec slope (weight *ᵥ z + bias))` of a hidden
PReLU–max-pooling layer. -/
def eval {d d' dNext : ℕ} (L : PReLUMaxHiddenLayer d d' dNext) (z : Fin d → ℝ) : Fin dNext → ℝ :=
  maxPool L.pool (preluVec L.slope (L.weight.mulVec z + L.bias))

lemma eval_def {d d' dNext : ℕ} (L : PReLUMaxHiddenLayer d d' dNext) (z : Fin d → ℝ) :
    L.eval z = maxPool L.pool (preluVec L.slope (L.weight.mulVec z + L.bias)) := rfl

/-- Structural and parameter admissibility of a `PReLUMaxHiddenLayer`: positive input/output
dimensions, `outDim ≤ prePoolDim`, entrywise nonnegative weights, slopes in `[0, 1]`, and a
valid non-empty pairwise-disjoint pooling partition. -/
def IsAdmissible {d d' dNext : ℕ} (L : PReLUMaxHiddenLayer d d' dNext) : Prop :=
  0 < d ∧ 0 < dNext ∧ dNext ≤ d' ∧
    (∀ i j, 0 ≤ L.weight i j) ∧ (∀ i, L.slope i ∈ Set.Icc (0 : ℝ) 1) ∧ IsLayerPartition L.pool

lemma isAdmissible_def {d d' dNext : ℕ} (L : PReLUMaxHiddenLayer d d' dNext) :
    L.IsAdmissible = (0 < d ∧ 0 < dNext ∧ dNext ≤ d' ∧
      (∀ i j, 0 ≤ L.weight i j) ∧ (∀ i, L.slope i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsLayerPartition L.pool) := rfl

@[simp, grind =] lemma isAdmissible_iff {d d' dNext : ℕ} (L : PReLUMaxHiddenLayer d d' dNext) :
    L.IsAdmissible ↔ 0 < d ∧ 0 < dNext ∧ dNext ≤ d' ∧
      (∀ i j, 0 ≤ L.weight i j) ∧ (∀ i, L.slope i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsLayerPartition L.pool := Iff.rfl

/-- Every admissible hidden PReLU–max layer is coordinatewise non-decreasing. -/
theorem monotone_eval {d d' dNext : ℕ} {L : PReLUMaxHiddenLayer d d' dNext}
    (hL : L.IsAdmissible) : Monotone L.eval := by
  obtain ⟨_, _, _, hW, hα, _⟩ := hL
  intro u v huv
  refine monotone_maxPool L.pool (monotone_preluVec hα fun i ↦ ?_)
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  exact add_le_add_left
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hW i j)) (L.bias i)

/-- Coordinatewise Jensen inequality for an admissible hidden PReLU–max layer. -/
theorem eval_combo_le {d d' dNext : ℕ} {L : PReLUMaxHiddenLayer d d' dNext}
    (hL : L.IsAdmissible) {u v : Fin d → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    L.eval (a • u + b • v) ≤ a • L.eval u + b • L.eval v := by
  obtain ⟨_, _, _, _, hα, _⟩ := hL
  have haff : L.weight.mulVec (a • u + b • v) + L.bias =
      a • (L.weight.mulVec u + L.bias) + b • (L.weight.mulVec v + L.bias) := by
    ext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (L.weight.mulVec u) i + b * (L.weight.mulVec v) i + L.bias i
        = a * (L.weight.mulVec u) i + b * (L.weight.mulVec v) i + (a + b) * L.bias i := by
            rw [hab, one_mul]
      _ = a * ((L.weight.mulVec u) i + L.bias i) +
            b * ((L.weight.mulVec v) i + L.bias i) := by ring
  rw [eval_def, haff]
  exact le_trans
    (monotone_maxPool L.pool (preluVec_combo_le hα ha hb hab))
    (maxPool_combo_le L.pool ha hb)

/-- Every admissible hidden PReLU–max layer is `(euclidOpNorm L.weight)`-Lipschitz between
Euclidean spaces. -/
theorem lipschitzWith_evalEuclid {d d' dNext : ℕ} {L : PReLUMaxHiddenLayer d d' dNext}
    (hL : L.IsAdmissible) :
    LipschitzWith (euclidOpNorm L.weight).toNNReal
      (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (L.eval x.ofLp)) := by
  obtain ⟨_, _, _, _, hα, hP⟩ := hL
  have haff : LipschitzWith (euclidOpNorm L.weight).toNNReal
      (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (L.weight.mulVec x.ofLp + L.bias)) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    have hsub : WithLp.toLp 2 (L.weight.mulVec x.ofLp + L.bias) -
        WithLp.toLp 2 (L.weight.mulVec y.ofLp + L.bias) =
        WithLp.toLp 2 (L.weight.mulVec x.ofLp) - WithLp.toLp 2 (L.weight.mulVec y.ofLp) := by
      ext i; simp
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_toEuclideanLin L.weight)) x y
  have hcomp := (lipschitzWith_one_maxPool hP.pairwiseDisjoint).comp
    ((lipschitzWith_one_preluVec hα).comp haff)
  simpa [Function.comp_def, eval_def] using hcomp

end PReLUMaxHiddenLayer

/-- Pure-data inductive representation of a finite-dimensional scalar-valued PReLU–max network
mapping `ℝ^d` to `ℝ`. -/
inductive PReLUMaxChain : ℕ → Type
  /-- Final affine readout layer `z ↦ (weight *ᵥ z) 0 + bias` from `ℝ^d` to `ℝ`. -/
  | readout {d : ℕ} (weight : Matrix (Fin 1) (Fin d) ℝ) (bias : ℝ) : PReLUMaxChain d
  /-- Prepending a hidden PReLU–max layer `head` before a scalar-valued chain `tail`. -/
  | cons {d d' dNext : ℕ} (head : PReLUMaxHiddenLayer d d' dNext)
      (tail : PReLUMaxChain dNext) : PReLUMaxChain d

namespace PReLUMaxChain

/-- Total number of affine transformations (depth `L ≥ 1`) in a `PReLUMaxChain`. -/
def depth : {d : ℕ} → PReLUMaxChain d → ℕ
  | _, readout _ _ => 1
  | _, cons _ tail => tail.depth + 1

@[simp, grind =] lemma depth_readout {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : ℝ) :
    (readout W b).depth = 1 := rfl

@[simp, grind =] lemma depth_cons {d d' dNext : ℕ} (head : PReLUMaxHiddenLayer d d' dNext)
    (tail : PReLUMaxChain dNext) : (cons head tail).depth = tail.depth + 1 := rfl

lemma one_le_depth {d : ℕ} (c : PReLUMaxChain d) : 1 ≤ c.depth := by cases c <;> simp
lemma depth_pos {d : ℕ} (c : PReLUMaxChain d) : 0 < c.depth := c.one_le_depth

/-- Maximal post-pooling hidden-layer width `max_{ℓ=1..L-1} d_ℓ` of a `PReLUMaxChain` (`0` for a
depth-`1` readout without hidden layers). -/
def width : {d : ℕ} → PReLUMaxChain d → ℕ
  | _, readout _ _ => 0
  | _, cons (dNext := dNext) _ tail => max dNext tail.width

@[simp, grind =] lemma width_readout {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : ℝ) :
    (readout W b).width = 0 := rfl

@[simp, grind =] lemma width_cons {d d' dNext : ℕ} (head : PReLUMaxHiddenLayer d d' dNext)
    (tail : PReLUMaxChain dNext) : (cons head tail).width = max dNext tail.width := rfl

/-- Scalar realization `ℝ^d → ℝ` of a `PReLUMaxChain` on coordinate vectors `Fin d → ℝ`. -/
def eval : {d : ℕ} → PReLUMaxChain d → (Fin d → ℝ) → ℝ
  | _, readout W b, z => (W.mulVec z) 0 + b
  | _, cons head tail, z => tail.eval (head.eval z)

@[simp, grind =] lemma eval_readout {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : ℝ)
    (z : Fin d → ℝ) : (readout W b).eval z = (W.mulVec z) 0 + b := rfl

@[simp, grind =] lemma eval_cons {d d' dNext : ℕ} (head : PReLUMaxHiddenLayer d d' dNext)
    (tail : PReLUMaxChain dNext) (z : Fin d → ℝ) :
    (cons head tail).eval z = tail.eval (head.eval z) := rfl

/-- Scalar realization of a `PReLUMaxChain` on `EuclideanSpace ℝ (Fin d)`. -/
def evalEuclid {d : ℕ} (c : PReLUMaxChain d) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c.eval u.ofLp

lemma evalEuclid_def {d : ℕ} (c : PReLUMaxChain d) (u : EuclideanSpace ℝ (Fin d)) :
    c.evalEuclid u = c.eval u.ofLp := rfl

@[simp, grind =] lemma evalEuclid_toLp {d : ℕ} (c : PReLUMaxChain d) (z : Fin d → ℝ) :
    c.evalEuclid (WithLp.toLp 2 z) = c.eval z := rfl

/-- Product `‖A^{(L-1)}‖_{2 → 2} ∏_{ℓ=0}^{L-2} ‖A^{(ℓ)}‖_{2 → 2}` of Euclidean layer operator
norms along a `PReLUMaxChain`. -/
noncomputable def opNormProd : {d : ℕ} → PReLUMaxChain d → ℝ
  | _, readout W _ => euclidOpNorm W
  | _, cons head tail => tail.opNormProd * euclidOpNorm head.weight

@[simp, grind =] lemma opNormProd_readout {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : ℝ) :
    (readout W b).opNormProd = euclidOpNorm W := rfl

@[simp, grind =] lemma opNormProd_cons {d d' dNext : ℕ} (head : PReLUMaxHiddenLayer d d' dNext)
    (tail : PReLUMaxChain dNext) :
    (cons head tail).opNormProd = tail.opNormProd * euclidOpNorm head.weight := rfl

lemma opNormProd_nonneg {d : ℕ} (c : PReLUMaxChain d) : 0 ≤ c.opNormProd := by
  induction c with
  | readout W _ => exact euclidOpNorm_nonneg W
  | cons head tail ih => exact mul_nonneg ih (euclidOpNorm_nonneg head.weight)

/-- Admissibility predicate for a `PReLUMaxChain`: positive layer dimensions, entrywise
nonnegative hidden and readout weights, slopes in `[0, 1]`, and valid pooling partitions. -/
def IsAdmissible : {d : ℕ} → PReLUMaxChain d → Prop
  | d, readout W _ => 0 < d ∧ ∀ j, 0 ≤ W 0 j
  | _, cons head tail => head.IsAdmissible ∧ tail.IsAdmissible

@[simp, grind =] lemma isAdmissible_readout {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : ℝ) :
    (readout W b).IsAdmissible ↔ 0 < d ∧ ∀ j, 0 ≤ W 0 j := Iff.rfl

@[simp, grind =] lemma isAdmissible_cons {d d' dNext : ℕ} (head : PReLUMaxHiddenLayer d d' dNext)
    (tail : PReLUMaxChain dNext) :
    (cons head tail).IsAdmissible ↔ head.IsAdmissible ∧ tail.IsAdmissible := Iff.rfl

lemma inDim_pos_of_isAdmissible {d : ℕ} {c : PReLUMaxChain d} (hc : c.IsAdmissible) : 0 < d := by
  cases c with
  | readout _ _ => exact hc.1
  | cons _ _ => exact hc.1.1

/-- Every admissible positive-weight PReLU–max network is coordinatewise non-decreasing. -/
theorem monotone_eval {d₀ : ℕ} {c : PReLUMaxChain d₀} (hc : c.IsAdmissible) :
    Monotone c.eval := by
  induction c with
  | readout W b =>
    intro u v huv; simp only [eval_readout, Matrix.mulVec, dotProduct]
    exact add_le_add_left
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hc.2 j)) b
  | cons head tail ih => exact (ih hc.2).comp (head.monotone_eval hc.1)

/-- Every admissible positive-weight PReLU–max network is convex on `Fin d₀ → ℝ`. -/
theorem convexOn_eval {d₀ : ℕ} {c : PReLUMaxChain d₀} (hc : c.IsAdmissible) :
    ConvexOn ℝ Set.univ c.eval := by
  induction c with
  | readout W b =>
    refine ⟨convex_univ, fun u _ v _ a₁ a₂ _ _ hab ↦ ?_⟩
    simp only [eval_readout, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    calc a₁ * (W.mulVec u) 0 + a₂ * (W.mulVec v) 0 + b
        = a₁ * (W.mulVec u) 0 + a₂ * (W.mulVec v) 0 + (a₁ + a₂) * b := by rw [hab, one_mul]
      _ ≤ a₁ * ((W.mulVec u) 0 + b) + a₂ * ((W.mulVec v) 0 + b) := by linarith
  | cons head tail ih =>
    refine ⟨convex_univ, fun _ _ _ _ _ _ ha₁ ha₂ hab ↦ ?_⟩
    simp only [eval_cons]
    exact le_trans
      (tail.monotone_eval hc.2 (head.eval_combo_le hc.1 ha₁ ha₂ hab))
      ((ih hc.2).2 trivial trivial ha₁ ha₂ hab)

/-- Every admissible positive-weight PReLU–max network is convex on `EuclideanSpace ℝ (Fin d₀)`. -/
theorem convexOn_evalEuclid {d₀ : ℕ} {c : PReLUMaxChain d₀} (hc : c.IsAdmissible) :
    ConvexOn ℝ Set.univ c.evalEuclid :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha₁ ha₂ hab ↦
    (c.convexOn_eval hc).2 trivial trivial ha₁ ha₂ hab⟩

/-- Every admissible positive-weight PReLU–max network is `c.opNormProd`-Lipschitz on
`EuclideanSpace ℝ (Fin d₀)`. -/
theorem lipschitzWith_evalEuclid {d₀ : ℕ} {c : PReLUMaxChain d₀} (hc : c.IsAdmissible) :
    LipschitzWith c.opNormProd.toNNReal c.evalEuclid := by
  induction c with
  | readout W b =>
    rw [lipschitzWith_iff_dist_le_mul, opNormProd_readout,
      Real.coe_toNNReal _ (euclidOpNorm_nonneg W)]
    intro x y
    have hdiff : (readout W b).evalEuclid x - (readout W b).evalEuclid y =
        (W.mulVec (x - y).ofLp) 0 := by simp [evalEuclid_def, Matrix.mulVec_sub]
    rw [Real.dist_eq, hdiff, dist_eq_norm]
    have hcoord : ‖(WithLp.toLp 2 (W.mulVec (x - y).ofLp)) 0‖ ≤
        ‖WithLp.toLp 2 (W.mulVec (x - y).ofLp)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 (W.mulVec (x - y).ofLp)) 0
    exact le_trans (by simpa [Real.norm_eq_abs] using hcoord)
      (norm_toLp_mulVec_le_euclidOpNorm W (x - y))
  | cons head tail ih =>
    have hcomp := (ih hc.2).comp (head.lipschitzWith_evalEuclid hc.1)
    have hprod : (tail.opNormProd * euclidOpNorm head.weight).toNNReal =
        tail.opNormProd.toNNReal * (euclidOpNorm head.weight).toNNReal :=
      Real.toNNReal_mul tail.opNormProd_nonneg
    rw [opNormProd_cons, hprod]
    change LipschitzWith _ (fun x : EuclideanSpace ℝ _ ↦ tail.eval (head.eval x.ofLp))
    exact hcomp

/-- Optimal Lipschitz bound `\mathrm{Lip}(c) ≤ c.opNormProd` on `EuclideanSpace ℝ (Fin d₀)` for
every admissible positive-weight PReLU–max network. -/
theorem optimalLip_evalEuclid_le {d₀ : ℕ} {c : PReLUMaxChain d₀} (hc : c.IsAdmissible) :
    optimalLip c.evalEuclid ≤ c.opNormProd :=
  optimalLip_le_of_lipschitzWith c.opNormProd_nonneg (c.lipschitzWith_evalEuclid hc)

end PReLUMaxChain

/-- Canonical depth-`2`, width-`1` PReLU–max head network on `ℝ^M` realizing the coordinate
maximum `z ↦ max_{m} z_m` via identity PReLU slopes `1`, full-set pooling, and unit readout. -/
def maxAffineHeadChain (M : ℕ) : PReLUMaxChain M :=
  PReLUMaxChain.cons
    { weight := (1 : Matrix (Fin M) (Fin M) ℝ)
      bias := 0
      slope := fun _ ↦ 1
      pool := fun _ : Fin 1 ↦ Finset.univ }
    (PReLUMaxChain.readout (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)

@[simp, grind =] lemma depth_maxAffineHeadChain (M : ℕ) : (maxAffineHeadChain M).depth = 2 := rfl
@[simp, grind =] lemma width_maxAffineHeadChain (M : ℕ) : (maxAffineHeadChain M).width = 1 := rfl

/-- `maxAffineHeadChain M` is admissible whenever `0 < M`. -/
theorem isAdmissible_maxAffineHeadChain {M : ℕ} (hM : 0 < M) :
    (maxAffineHeadChain M).IsAdmissible := by
  refine ⟨⟨hM, zero_lt_one, hM, ?_, fun _ ↦ ⟨zero_le_one, le_rfl⟩, isLayerPartition_univ hM⟩,
    ⟨zero_lt_one, ?_⟩⟩
  · intro i j; simp only [Matrix.one_apply]; split_ifs <;> norm_num
  · intro j; simp only [Matrix.one_apply]; split_ifs <;> norm_num

/-- Evaluation of `maxAffineHeadChain M` for `0 < M` computes `Finset.univ.sup'` of its input. -/
@[simp] theorem eval_maxAffineHeadChain {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) :
    (maxAffineHeadChain M).eval z = Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ z := by
  change ((1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec
    (maxPool (fun _ : Fin 1 ↦ Finset.univ)
      (preluVec (fun _ ↦ 1) ((1 : Matrix (Fin M) (Fin M) ℝ).mulVec z + 0)))) 0 + 0 = _
  rw [Matrix.one_mulVec, add_zero, preluVec_ones, Matrix.one_mulVec, add_zero, maxPool_univ hM]

/-- For `0 < M`, the operator-norm product of `maxAffineHeadChain M` equals `1`. -/
@[simp] theorem opNormProd_maxAffineHeadChain {M : ℕ} (hM : 0 < M) :
    (maxAffineHeadChain M).opNormProd = 1 := by
  simp [maxAffineHeadChain, euclidOpNorm_one zero_lt_one, euclidOpNorm_one hM]

end PReLUMaxNetworks

/-! ### 4. Convex Neural Functionals on Hilbert Spaces -/

section ConvexNeuralFunctionals

/-- Pure-data representation of a Convex Neural Functional (CNF) on a real inner product space
`H`, combining `inFeatures` affine Hilbert-space measurements in a `rankDim`-dimensional subspace
`subspace ≤ H` with a positive-weight PReLU–max head network `headNet`. -/
@[ext]
structure ConvexNeuralFunctional (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  /-- Effective linear rank `d` of the feature subspace. -/
  rankDim : ℕ
  /-- Number `M` of affine inner-product input coordinates. -/
  inFeatures : ℕ
  /-- Linear subspace `V ⊆ H` containing all measurement directions. -/
  subspace : Submodule ℝ H
  /-- Measurement direction vectors `p₁, ..., p_M ∈ H`. -/
  directions : Fin inFeatures → H
  /-- Scalar input offsets `q₁, ..., q_M ∈ ℝ`. -/
  offsets : Fin inFeatures → ℝ
  /-- Finite-dimensional PReLU–max head network mapping `ℝ^M → ℝ`. -/
  headNet : PReLUMaxChain inFeatures

namespace ConvexNeuralFunctional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Depth `L` of the MLP head of a `ConvexNeuralFunctional`. -/
def depth (Φ : ConvexNeuralFunctional H) : ℕ := Φ.headNet.depth

lemma depth_def (Φ : ConvexNeuralFunctional H) : Φ.depth = Φ.headNet.depth := rfl

/-- Hidden-layer width `Υ` of the MLP head of a `ConvexNeuralFunctional`. -/
def width (Φ : ConvexNeuralFunctional H) : ℕ := Φ.headNet.width

lemma width_def (Φ : ConvexNeuralFunctional H) : Φ.width = Φ.headNet.width := rfl

/-- Input feature map `x ↦ (⟪p_m, x⟫ + q_m)_{m=1}^M` from `H` to `Fin Φ.inFeatures → ℝ`. -/
noncomputable def inputLayer (Φ : ConvexNeuralFunctional H) (x : H) : Fin Φ.inFeatures → ℝ :=
  fun m ↦ ⟪Φ.directions m, x⟫ + Φ.offsets m

lemma inputLayer_def (Φ : ConvexNeuralFunctional H) (x : H) :
    Φ.inputLayer x = fun m ↦ ⟪Φ.directions m, x⟫ + Φ.offsets m := rfl

@[simp, grind =] lemma inputLayer_apply (Φ : ConvexNeuralFunctional H) (x : H)
    (m : Fin Φ.inFeatures) : Φ.inputLayer x m = ⟪Φ.directions m, x⟫ + Φ.offsets m := rfl

/-- Functional `H → ℝ` realized by a `ConvexNeuralFunctional`. -/
noncomputable def eval (Φ : ConvexNeuralFunctional H) (x : H) : ℝ :=
  Φ.headNet.eval (Φ.inputLayer x)

lemma eval_def (Φ : ConvexNeuralFunctional H) (x : H) :
    Φ.eval x = Φ.headNet.eval (Φ.inputLayer x) := rfl

@[simp, grind =] lemma eval_apply (Φ : ConvexNeuralFunctional H) (x : H) :
    Φ.eval x = Φ.headNet.eval (fun m ↦ ⟪Φ.directions m, x⟫ + Φ.offsets m) := rfl

/-- Architectural admissibility predicate for a `ConvexNeuralFunctional`: positive rank `d ≥ 1`,
positive feature count `M ≥ 1`, depth `L ≥ 2`, finite-dimensional subspace `V` of dimension `d`
containing all directions `p_m`, and an admissible positive-weight PReLU–max head network. -/
def IsAdmissible (Φ : ConvexNeuralFunctional H) : Prop :=
  0 < Φ.rankDim ∧ 0 < Φ.inFeatures ∧ 2 ≤ Φ.headNet.depth ∧
    FiniteDimensional ℝ Φ.subspace ∧ Module.finrank ℝ Φ.subspace = Φ.rankDim ∧
    (∀ m, Φ.directions m ∈ Φ.subspace) ∧ Φ.headNet.IsAdmissible

lemma isAdmissible_def (Φ : ConvexNeuralFunctional H) :
    Φ.IsAdmissible = (0 < Φ.rankDim ∧ 0 < Φ.inFeatures ∧ 2 ≤ Φ.headNet.depth ∧
      FiniteDimensional ℝ Φ.subspace ∧ Module.finrank ℝ Φ.subspace = Φ.rankDim ∧
      (∀ m, Φ.directions m ∈ Φ.subspace) ∧ Φ.headNet.IsAdmissible) := rfl

@[simp, grind =] lemma isAdmissible_iff (Φ : ConvexNeuralFunctional H) :
    Φ.IsAdmissible ↔ 0 < Φ.rankDim ∧ 0 < Φ.inFeatures ∧ 2 ≤ Φ.headNet.depth ∧
      FiniteDimensional ℝ Φ.subspace ∧ Module.finrank ℝ Φ.subspace = Φ.rankDim ∧
      (∀ m, Φ.directions m ∈ Φ.subspace) ∧ Φ.headNet.IsAdmissible := Iff.rfl

end ConvexNeuralFunctional

/-- Predicate asserting that a functional `f : H → ℝ` is realized by an admissible
`ConvexNeuralFunctional` on `H`. -/
def IsCNF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H → ℝ) : Prop :=
  ∃ Φ : ConvexNeuralFunctional H, Φ.IsAdmissible ∧ f = Φ.eval

lemma isCNF_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H → ℝ) :
    IsCNF f = (∃ Φ : ConvexNeuralFunctional H, Φ.IsAdmissible ∧ f = Φ.eval) := rfl

@[simp, grind =] lemma isCNF_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) : IsCNF f ↔ ∃ Φ : ConvexNeuralFunctional H, Φ.IsAdmissible ∧ f = Φ.eval := Iff.rfl

/-! #### Benchmarks on Two-Dimensional Euclidean Space -/

/-- Concrete rank-`2`, depth-`2` Convex Neural Functional on `EuclideanSpace ℝ (Fin 2)` realizing
`x ↦ max (x 0) (x 1)`. -/
noncomputable def coordMaxCNF₂ : ConvexNeuralFunctional (EuclideanSpace ℝ (Fin 2)) where
  rankDim := 2
  inFeatures := 2
  subspace := ⊤
  directions := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  offsets := 0
  headNet := maxAffineHeadChain 2

/-- `coordMaxCNF₂` satisfies all CNF admissibility requirements. -/
theorem isAdmissible_coordMaxCNF₂ : coordMaxCNF₂.IsAdmissible := by
  refine ⟨by decide, by decide, le_rfl, inferInstance, ?_, fun _ ↦ Submodule.mem_top,
    isAdmissible_maxAffineHeadChain (by decide)⟩
  change Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 2
  rw [finrank_top, finrank_euclideanSpace, Fintype.card_fin]

/-- `coordMaxCNF₂` evaluates to `max (x 0) (x 1)` on every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem eval_coordMaxCNF₂ (x : EuclideanSpace ℝ (Fin 2)) :
    coordMaxCNF₂.eval x = max (x 0) (x 1) := by
  rw [ConvexNeuralFunctional.eval_def, coordMaxCNF₂, eval_maxAffineHeadChain (by decide)]
  have hf : ∀ i : Fin 2, coordMaxCNF₂.inputLayer x i = x i := by
    intro i; fin_cases i <;> simp [coordMaxCNF₂, PiLp.inner_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_of_eq_of_le (by simpa [coordMaxCNF₂] using hf 0) (le_max_left _ _)
    · exact le_of_eq_of_le (by simpa [coordMaxCNF₂] using hf 1) (le_max_right _ _)
  · exact le_of_eq_of_le (by simpa [coordMaxCNF₂] using (hf 0).symm)
      (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
  · exact le_of_eq_of_le (by simpa [coordMaxCNF₂] using (hf 1).symm)
      (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))

/-- Positive benchmark: `x ↦ max (x 0) (x 1)` on `EuclideanSpace ℝ (Fin 2)` belongs to `IsCNF`. -/
theorem isCNF_max_coord₂ : IsCNF (fun x : EuclideanSpace ℝ (Fin 2) ↦ max (x 0) (x 1)) :=
  ⟨coordMaxCNF₂, isAdmissible_coordMaxCNF₂, funext fun x ↦ (eval_coordMaxCNF₂ x).symm⟩

/-- Negative benchmark: the strictly concave functional `x ↦ -(x 0 ^ 2)` on
`EuclideanSpace ℝ (Fin 2)` is not a Convex Neural Functional. -/
theorem not_isCNF_neg_sq_coord₂ :
    ¬ IsCNF (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0 ^ 2)) := by
  rintro ⟨Φ, hΦ, hfeq⟩
  have hconv := Φ.headNet.convexOn_eval hΦ.2.2.2.2.2.2
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
  have haff : Φ.inputLayer ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₁) =
      (1 / 2 : ℝ) • Φ.inputLayer x₀ + (1 / 2 : ℝ) • Φ.inputLayer x₁ := by
    ext m
    simp only [ConvexNeuralFunctional.inputLayer_apply, inner_add_right, inner_smul_right,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hjensen : Φ.eval ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₁) ≤
      (1 / 2 : ℝ) * Φ.eval x₀ + (1 / 2 : ℝ) * Φ.eval x₁ := by
    rw [ConvexNeuralFunctional.eval_def, haff]
    exact hconv.2 trivial trivial (by norm_num) (by norm_num) (by norm_num)
  have hval := fun x ↦ congrFun hfeq x
  rw [← hval, ← hval, ← hval] at hjensen
  have hx₀ : x₀ 0 = 0 := rfl
  have hx₁ : x₁ 0 = 2 := by simp [x₁]
  have hmid : ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₁) 0 = 1 := by simp [hx₀, hx₁]
  rw [hmid, hx₀, hx₁] at hjensen
  norm_num at hjensen

end ConvexNeuralFunctionals

end Papers.arxiv_2605_08559
