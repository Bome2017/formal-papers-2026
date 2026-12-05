module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
import all Papers.arxiv_2606_12202.Defs
public import Papers.arxiv_2606_12202.SparseSpaces
public import Papers.arxiv_2606_12202.AlphaConnected
public import Papers.arxiv_2606_12202.SparseEnds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 4 Sparse-Skeleton Invariance, Quasi-Ray Erratum, and Binary Tree Ends

This module formalizes three topics from Section 4 of William Geller and Michał Misiurewicz,
*Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`):

* **Remark 4.9 (sparse-skeleton invariance of $\alpha$-ends)**: for $\alpha \ge 0$, any sparse
  skeleton $S \subseteq X$ has $\mathcal{E}^\alpha_\infty(X) \simeq_{\mathrm{top}}
  \mathcal{E}^\alpha_\infty(S)$, and any two sparse skeletons of $X$ have homeomorphic spaces of
  $\alpha$-ends.
* **Quasi-ray unique unbounded component and unrestricted quasi-ray erratum**: for every
  $(\alpha, K)$-quasi-ray $x$ in $S$ and $R > 0$, `range x \ Metric.ball x₀ R` has a unique
  unbounded $(\alpha, K)$-component (`isAlphaKQuasiRay_unique_unbounded_component`), whereas
  without tail-chaining `interleavedRays` in $\mathbb{R}^2$ is a $(0, 1)$-connected
  quasi-isometric image of a real $(0, 1/2)$-ray whose complement outside $B(0, 4)$ has two
  distinct unbounded $(0, 1)$-components
  (`not_unique_unbounded_component_of_unrestricted_quasiRay`).
* **Binary tree example and $K < 1/2$ threshold erratum**: the vertex set `BinaryTreeVertex` of the
  infinite rooted binary tree with its graph metric has empty $\mathcal{E}^0_K$ for
  $0 < K < 1 / 2$, while for all $K \ge 1 / 2$ both $\mathcal{E}^0_K$ and $\mathcal{E}^0_\infty$
  are homeomorphic to the Cantor space $\mathbb{N} \to \mathrm{Bool}$ (refuting the literal
  $K < 1$ emptiness threshold via $K = 1 / 2$).
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Part A: Remark 4.9 — Sparse-Skeleton Invariance of $\alpha$-Ends -/

/-- **Remark 4.9**: For $\alpha \ge 0$, any sparse skeleton $S \subseteq X$ of a metric space $X$
has $\mathcal{E}^\alpha_\infty(X) \simeq_{\mathrm{top}} \mathcal{E}^\alpha_\infty(S)$. -/
theorem remark_4_9_alphaEndHomeomorphOfSparseSkeleton {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : IsSparseSkeleton S) (x₀ : X) (s₀ : S) {α : ℝ} (hα : 0 ≤ α) :
    Nonempty (AlphaEnd x₀ α (univ : Set X) ≃ₜ AlphaEnd s₀ α (univ : Set S)) := by
  classical
  rw [isSparseSkeleton_iff] at hS
  rcases hS with ⟨-, A, hA, hAdense⟩
  let ψ : X → S := fun x ↦
    if hx : x ∈ S then ⟨x, hx⟩
    else ⟨Classical.choose (hAdense x), (Classical.choose_spec (hAdense x)).1⟩
  have hψ_dist : ∀ x : X, dist x (ψ x).1 ≤ A := by
    intro x
    dsimp only [ψ]
    split_ifs with hx
    · simpa [dist_self] using hA
    · exact (Classical.choose_spec (hAdense x)).2
  have hψ_self : ∀ s : S, ψ s.1 = s := by
    intro s
    dsimp only [ψ]
    simp [s.2]
  have hψ_img : ψ '' (univ : Set X) = (univ : Set S) := by
    ext s
    refine ⟨fun _ ↦ mem_univ s, fun _ ↦ ⟨s.1, mem_univ s.1, hψ_self s⟩⟩
  have hψ_qi : Metric.IsQuasiIsometry 1 (2 * A) ψ := by
    rw [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff]
    refine ⟨⟨le_rfl, by linarith, fun x y ↦ ?_⟩, fun s ↦ ?_⟩
    · have hx : dist x (ψ x).1 ≤ A := hψ_dist x
      have hy : dist y (ψ y).1 ≤ A := hψ_dist y
      have hdist : dist (ψ x) (ψ y) = dist (ψ x).1 (ψ y).1 := rfl
      rw [hdist, inv_one, one_mul]
      have htri1 : dist x y ≤ dist x (ψ x).1 + dist (ψ x).1 (ψ y).1 + dist (ψ y).1 y :=
        dist_triangle4 x (ψ x).1 (ψ y).1 y
      have htri2 : dist (ψ x).1 (ψ y).1 ≤ dist (ψ x).1 x + dist x y + dist y (ψ y).1 :=
        dist_triangle4 (ψ x).1 x y (ψ y).1
      rw [dist_comm (ψ y).1 y] at htri1
      rw [dist_comm (ψ x).1 x] at htri2
      constructor <;> linarith
    · refine ⟨s.1, ?_⟩
      rw [hψ_self s, dist_self]
      linarith
  have e := proposition_4_7_alphaEndHomeomorphOfQuasiIsometry x₀ s₀ (univ : Set X) hψ_qi hα
  rw [hψ_img] at e
  exact ⟨e⟩

/-- **Remark 4.9 (between skeletons)**: For $\alpha \ge 0$, any two sparse skeletons $S_1, S_2$
of a metric space $X$ have homeomorphic spaces of $\alpha$-ends. -/
theorem remark_4_9_alphaEndHomeomorphBetweenSparseSkeletons {X : Type*} [PseudoMetricSpace X]
    {S₁ S₂ : Set X} (hS₁ : IsSparseSkeleton S₁) (hS₂ : IsSparseSkeleton S₂)
    (s₁ : S₁) (s₂ : S₂) {α : ℝ} (hα : 0 ≤ α) :
    Nonempty (AlphaEnd s₁ α (univ : Set S₁) ≃ₜ AlphaEnd s₂ α (univ : Set S₂)) := by
  obtain ⟨e₁⟩ := remark_4_9_alphaEndHomeomorphOfSparseSkeleton hS₁ s₁.1 s₁ hα
  obtain ⟨e₂⟩ := remark_4_9_alphaEndHomeomorphOfSparseSkeleton hS₂ s₁.1 s₂ hα
  exact ⟨e₁.symm.trans e₂⟩

/-! ### Part B: Quasi-Ray Unique Unbounded Component and Unrestricted Quasi-Ray Erratum -/

/-- **Unique unbounded component of an $(\alpha, K)$-quasi-ray** (`sparse.tex`, lines 879–880):
if $x$ is an $(\alpha, K)$-quasi-ray in $S \subseteq X$, then for every $R > 0$ the tail
`range x \ Metric.ball x₀ R` contains a unique unbounded $(\alpha, K)$-component. -/
theorem isAlphaKQuasiRay_unique_unbounded_component {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {S : Set X} {x : ℕ → X}
    (hx : IsAlphaKQuasiRay x₀ α K S x) {R : ℝ} (hR : 0 < R) :
    ∃! C : Set X,
      (∃ y ∈ range x \ Metric.ball x₀ R,
        C = alphaKComponent x₀ α K (range x \ Metric.ball x₀ R) y) ∧
      ¬Bornology.IsBounded C := by
  classical
  rcases hx with ⟨_, _, _, htail, K', L, C₀, hK', hL, _, hqi⟩
  obtain ⟨N, hN⟩ := htail R hR
  let U : Set X := range x \ Metric.ball x₀ R
  let Ctail : Set X := alphaKComponent x₀ α K U (x N)
  have hxNU : x N ∈ U := ⟨mem_range_self N, (hN N le_rfl).1⟩
  have hCtail_unbdd : ¬Bornology.IsBounded Ctail := by
    intro hb
    obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp hb
    have hLpos : 0 < L := zero_lt_one.trans_le hL
    obtain ⟨m, hm⟩ := exists_nat_gt (L * (M + C₀) + realAlphaKRay α K' N + 1)
    let n : ℕ := max N (Nat.ceil ((L * (M + C₀) + realAlphaKRay α K' N + 1) / K'))
    have hnN : N ≤ n := le_max_left _ _
    have hxnC : x n ∈ Ctail := mem_alphaKComponent_iff.mpr (hN n hnN).2
    have hxNC : x N ∈ Ctail := mem_alphaKComponent_self hxNU
    have hdist_le : dist (x N) (x n) ≤ M := hM hxNC hxnC
    have hlow := (hqi N n).1
    have hray_le : realAlphaKRay α K' N ≤ realAlphaKRay α K' n :=
      (realAlphaKRay_strictMono hK').monotone hnN
    have hray_dist :
        dist (realAlphaKRay α K' N) (realAlphaKRay α K' n) =
          realAlphaKRay α K' n - realAlphaKRay α K' N := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hray_le), neg_sub]
    have hmul_le : (n : ℝ) * K' ≤ realAlphaKRay α K' n := mul_le_realAlphaKRay hK'.le n
    have hceil : (L * (M + C₀) + realAlphaKRay α K' N + 1) / K' ≤ (n : ℝ) := by
      calc
        (L * (M + C₀) + realAlphaKRay α K' N + 1) / K'
            ≤ (Nat.ceil ((L * (M + C₀) + realAlphaKRay α K' N + 1) / K') : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast le_max_right N _
    have hnK : L * (M + C₀) + realAlphaKRay α K' N + 1 ≤ (n : ℝ) * K' :=
      (div_le_iff₀ hK').mp hceil
    have hinv : L⁻¹ * dist (realAlphaKRay α K' N) (realAlphaKRay α K' n) ≤ M + C₀ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hinv hLpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul, hray_dist] at hmul
    linarith
  refine ⟨Ctail, ⟨⟨x N, hxNU, rfl⟩, hCtail_unbdd⟩, ?_⟩
  rintro C ⟨⟨y, hyU, rfl⟩, hC_unbdd⟩
  have hex : ∃ n ≥ N, x n ∈ alphaKComponent x₀ α K U y := by
    by_contra! hno
    have hsub : alphaKComponent x₀ α K U y ⊆ ((Finset.range N).image x : Set X) := by
      intro z hz
      have hzU : z ∈ U := alphaKComponent_subset hz
      rcases hzU.1 with ⟨k, rfl⟩
      have hkN : k < N := by
        by_contra hge
        exact hno k (not_lt.mp hge) hz
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkN, rfl⟩)
    exact hC_unbdd ((Finset.finite_toSet _).subset hsub).isBounded
  obtain ⟨n, hnN, hyn⟩ := hex
  have hyxN : IsAlphaKChained x₀ α K U y (x N) :=
    (mem_alphaKComponent_iff.mp hyn).trans (hN n hnN).2.symm
  ext z
  simp only [mem_alphaKComponent_iff]
  exact ⟨fun hyz ↦ hyxN.symm.trans hyz, fun hNz ↦ hyxN.trans hNz⟩

/-- Two parallel rays along $y = 0$ and $y = 3$ joined near the origin by $(0, 3 / 2)$ and
interleaved by index, witnessing that a $(0, 1)$-connected quasi-isometric image of a real
$(0, K')$-ray can have two distinct unbounded $(0, 1)$-components outside a ball. -/
noncomputable def interleavedRays : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![0, 3 / 2]
  | 2 => WithLp.toLp 2 ![0, 3]
  | n + 3 =>
    if n % 2 = 0 then WithLp.toLp 2 ![((2 * (n / 2 + 1) : ℕ) : ℝ), 0]
    else WithLp.toLp 2 ![((2 * (n / 2 + 1) : ℕ) : ℝ), 3]

private theorem dist_euclidean_fin2_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem abs_coord0_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 0 - q 0| ≤ dist p q := by
  rw [dist_euclidean_fin2_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem abs_coord1_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 1 - q 1| ≤ dist p q := by
  rw [dist_euclidean_fin2_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem dist_le_abs_coord_add (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [dist_euclidean_fin2_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (p 0 - q 0) ^ 2 = |p 0 - q 0| ^ 2 := (sq_abs _).symm
  have h2 : (p 1 - q 1) ^ 2 = |p 1 - q 1| ^ 2 := (sq_abs _).symm
  have hprod : 0 ≤ |p 0 - q 0| * |p 1 - q 1| := by positivity
  nlinarith

private theorem isAlphaKClose_zero_iff {X : Type*} [PseudoMetricSpace X]
    {x₀ x y : X} {K : ℝ} :
    IsAlphaKClose x₀ 0 K x y ↔ dist x y ≤ 2 * K := by
  rw [isAlphaKClose_iff, Real.rpow_zero, mul_one]
  constructor <;> intro h <;> linarith

private theorem realAlphaKRay_zero_half (n : ℕ) :
    realAlphaKRay 0 (1 / 2) n = (n : ℝ) := by
  induction n with
  | zero => simp [realAlphaKRay_zero]
  | succ k ih =>
    rw [realAlphaKRay_succ, ih, Real.rpow_zero, mul_one, Nat.cast_add, Nat.cast_one]
    ring

private theorem interleavedRays_coord0_bound (m : ℕ) :
    |interleavedRays m 0 - (m : ℝ)| ≤ 2 := by
  rcases m with _ | _ | _ | n
  · simp [interleavedRays]
  · simp [interleavedRays]
  · simp [interleavedRays]
  · dsimp only [interleavedRays]
    split_ifs with h
    · have hcast : ((2 * (n / 2 + 1) : ℕ) : ℝ) = (n : ℝ) + 2 := by
        exact_mod_cast (by omega : 2 * (n / 2 + 1) = n + 2)
      simp only [Matrix.cons_val_zero, hcast]
      have hsub : (n : ℝ) + 2 - ((n + 3 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [hsub]
      norm_num
    · have hcast : ((2 * (n / 2 + 1) : ℕ) : ℝ) = (n : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * (n / 2 + 1) = n + 1)
      simp only [Matrix.cons_val_zero, hcast]
      have hsub : (n : ℝ) + 1 - ((n + 3 : ℕ) : ℝ) = -2 := by push_cast; ring
      rw [hsub]
      norm_num

private theorem interleavedRays_coord1_bounds (m : ℕ) :
    0 ≤ interleavedRays m 1 ∧ interleavedRays m 1 ≤ 3 := by
  rcases m with _ | _ | _ | n
  · simp [interleavedRays]
  · simp [interleavedRays]; norm_num
  · simp [interleavedRays]
  · dsimp only [interleavedRays]
    split_ifs <;> simp

private theorem interleavedRays_even (k : ℕ) :
    interleavedRays (2 * k + 3) = WithLp.toLp 2 ![((2 * (k + 1) : ℕ) : ℝ), 0] := by
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  change (if (2 * k) % 2 = 0 then WithLp.toLp 2 ![((2 * ((2 * k) / 2 + 1) : ℕ) : ℝ), 0]
    else WithLp.toLp 2 ![((2 * ((2 * k) / 2 + 1) : ℕ) : ℝ), 3]) = _
  simp [hmod, hdiv]

private theorem interleavedRays_odd (k : ℕ) :
    interleavedRays (2 * k + 4) = WithLp.toLp 2 ![((2 * (k + 1) : ℕ) : ℝ), 3] := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  change (if (2 * k + 1) % 2 = 0 then WithLp.toLp 2 ![((2 * ((2 * k + 1) / 2 + 1) : ℕ) : ℝ), 0]
    else WithLp.toLp 2 ![((2 * ((2 * k + 1) / 2 + 1) : ℕ) : ℝ), 3]) = _
  simp [hdiv]

private theorem dist_toLp_fin2 (a₁ b₁ a₂ b₂ : ℝ) :
    dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a₂, b₂]) =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [dist_euclidean_fin2_eq]
  simp

private theorem interleavedRays_even_step_close (k : ℕ) :
    IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 1
      (interleavedRays (2 * k + 3)) (interleavedRays (2 * (k + 1) + 3)) := by
  rw [isAlphaKClose_zero_iff, interleavedRays_even, interleavedRays_even, dist_toLp_fin2]
  have hdiff : ((2 * (k + 1) : ℕ) : ℝ) - ((2 * (k + 1 + 1) : ℕ) : ℝ) = -2 := by
    push_cast; ring
  rw [hdiff]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem interleavedRays_odd_step_close (k : ℕ) :
    IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 1
      (interleavedRays (2 * k + 4)) (interleavedRays (2 * (k + 1) + 4)) := by
  rw [isAlphaKClose_zero_iff, interleavedRays_odd, interleavedRays_odd, dist_toLp_fin2]
  have hdiff : ((2 * (k + 1) : ℕ) : ℝ) - ((2 * (k + 1 + 1) : ℕ) : ℝ) = -2 := by
    push_cast; ring
  rw [hdiff]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem interleavedRays_even_chained_to_zero (k : ℕ) :
    IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1 (range interleavedRays)
      (interleavedRays 0) (interleavedRays (2 * k + 3)) := by
  induction k with
  | zero =>
    rw [isAlphaKChained_iff]
    refine ⟨mem_range_self 0, mem_range_self 3, Relation.ReflTransGen.single
      ⟨mem_range_self 0, mem_range_self 3, ?_⟩⟩
    rw [isAlphaKClose_zero_iff, interleavedRays_even 0]
    change dist (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) _ ≤ 2 * 1
    rw [dist_toLp_fin2]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  | succ k ih =>
    refine ih.trans ?_
    rw [isAlphaKChained_iff]
    exact ⟨mem_range_self _, mem_range_self _, Relation.ReflTransGen.single
      ⟨mem_range_self _, mem_range_self _, interleavedRays_even_step_close k⟩⟩

private theorem interleavedRays_odd_chained_to_two (k : ℕ) :
    IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1 (range interleavedRays)
      (interleavedRays 2) (interleavedRays (2 * k + 4)) := by
  induction k with
  | zero =>
    rw [isAlphaKChained_iff]
    refine ⟨mem_range_self 2, mem_range_self 4, Relation.ReflTransGen.single
      ⟨mem_range_self 2, mem_range_self 4, ?_⟩⟩
    rw [isAlphaKClose_zero_iff, interleavedRays_odd 0]
    change dist (WithLp.toLp 2 ![0, 3] : EuclideanSpace ℝ (Fin 2)) _ ≤ 2 * 1
    rw [dist_toLp_fin2]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  | succ k ih =>
    refine ih.trans ?_
    rw [isAlphaKChained_iff]
    exact ⟨mem_range_self _, mem_range_self _, Relation.ReflTransGen.single
      ⟨mem_range_self _, mem_range_self _, interleavedRays_odd_step_close k⟩⟩

private theorem interleavedRays_even_outside_ball {k : ℕ} (hk : 1 ≤ k) :
    interleavedRays (2 * k + 3) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
  rw [Metric.mem_ball, not_lt, interleavedRays_even]
  have h1 : |((2 * (k + 1) : ℕ) : ℝ) - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤
      dist (WithLp.toLp 2 ![((2 * (k + 1) : ℕ) : ℝ), 0]) (0 : EuclideanSpace ℝ (Fin 2)) := by
    simpa using abs_coord0_sub_le_dist
      (WithLp.toLp 2 ![((2 * (k + 1) : ℕ) : ℝ), 0]) (0 : EuclideanSpace ℝ (Fin 2))
  have h2 : (4 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * (k + 1))
  have h0 : (0 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [PiLp.zero_apply, sub_zero] at h1
  rw [abs_of_nonneg h0] at h1
  linarith

private theorem interleavedRays_odd_outside_ball {k : ℕ} (hk : 1 ≤ k) :
    interleavedRays (2 * k + 4) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
  rw [Metric.mem_ball, not_lt, interleavedRays_odd]
  have h1 : |((2 * (k + 1) : ℕ) : ℝ) - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤
      dist (WithLp.toLp 2 ![((2 * (k + 1) : ℕ) : ℝ), 3]) (0 : EuclideanSpace ℝ (Fin 2)) := by
    simpa using abs_coord0_sub_le_dist
      (WithLp.toLp 2 ![((2 * (k + 1) : ℕ) : ℝ), 3]) (0 : EuclideanSpace ℝ (Fin 2))
  have h2 : (4 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * (k + 1))
  have h0 : (0 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [PiLp.zero_apply, sub_zero] at h1
  rw [abs_of_nonneg h0] at h1
  linarith

private theorem interleavedRays_even_chained_outside {k : ℕ} (hk : 1 ≤ k) :
    IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1
      (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
      (interleavedRays 5) (interleavedRays (2 * k + 3)) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4
  have hmem : ∀ m : ℕ, 1 ≤ m → interleavedRays (2 * m + 3) ∈ S := fun m hm ↦
    ⟨mem_range_self _, interleavedRays_even_outside_ball hm⟩
  change IsAlphaKChained 0 0 1 S (interleavedRays (2 * 1 + 3)) (interleavedRays (2 * k + 3))
  induction k, hk using Nat.le_induction with
  | base => exact IsAlphaKChained.refl (hmem 1 le_rfl)
  | succ m hm ih =>
    refine ih.trans ?_
    rw [isAlphaKChained_iff]
    exact ⟨hmem m hm, hmem (m + 1) (Nat.le_succ_of_le hm),
      Relation.ReflTransGen.single
        ⟨hmem m hm, hmem (m + 1) (Nat.le_succ_of_le hm), interleavedRays_even_step_close m⟩⟩

private theorem interleavedRays_odd_chained_outside {k : ℕ} (hk : 1 ≤ k) :
    IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1
      (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
      (interleavedRays 6) (interleavedRays (2 * k + 4)) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4
  have hmem : ∀ m : ℕ, 1 ≤ m → interleavedRays (2 * m + 4) ∈ S := fun m hm ↦
    ⟨mem_range_self _, interleavedRays_odd_outside_ball hm⟩
  change IsAlphaKChained 0 0 1 S (interleavedRays (2 * 1 + 4)) (interleavedRays (2 * k + 4))
  induction k, hk using Nat.le_induction with
  | base => exact IsAlphaKChained.refl (hmem 1 le_rfl)
  | succ m hm ih =>
    refine ih.trans ?_
    rw [isAlphaKChained_iff]
    exact ⟨hmem m hm, hmem (m + 1) (Nat.le_succ_of_le hm),
      Relation.ReflTransGen.single
        ⟨hmem m hm, hmem (m + 1) (Nat.le_succ_of_le hm), interleavedRays_odd_step_close m⟩⟩

/-- **Erratum counterexample for unrestricted quasi-rays**: `interleavedRays` is $(0, 1)$-connected
and is the $(1, 7)$-quasi-isometric image of the real $(0, 1/2)$-ray, yet outside $B(0, 4)$ its
range contains two distinct unbounded $(0, 1)$-components (containing `interleavedRays 5 = (4, 0)`
and `interleavedRays 6 = (4, 3)`). -/
theorem not_unique_unbounded_component_of_unrestricted_quasiRay :
    IsAlphaKConnected (0 : EuclideanSpace ℝ (Fin 2)) 0 1 (range interleavedRays) ∧
    (∃ (K' L C : ℝ), 0 < K' ∧ 1 ≤ L ∧ 0 ≤ C ∧
      ∀ m n : ℕ,
        L⁻¹ * dist (realAlphaKRay 0 K' m) (realAlphaKRay 0 K' n) - C ≤
          dist (interleavedRays m) (interleavedRays n) ∧
        dist (interleavedRays m) (interleavedRays n) ≤
          L * dist (realAlphaKRay 0 K' m) (realAlphaKRay 0 K' n) + C) ∧
    interleavedRays 5 ∈ range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 ∧
    interleavedRays 6 ∈ range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 ∧
    ¬Bornology.IsBounded
      (alphaKComponent (0 : EuclideanSpace ℝ (Fin 2)) 0 1
        (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
        (interleavedRays 5)) ∧
    ¬Bornology.IsBounded
      (alphaKComponent (0 : EuclideanSpace ℝ (Fin 2)) 0 1
        (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
        (interleavedRays 6)) ∧
    ¬IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1
      (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
      (interleavedRays 5) (interleavedRays 6) := by
  have h01 : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1 (range interleavedRays)
      (interleavedRays 0) (interleavedRays 1) := by
    rw [isAlphaKChained_iff]
    refine ⟨mem_range_self 0, mem_range_self 1, Relation.ReflTransGen.single
      ⟨mem_range_self 0, mem_range_self 1, ?_⟩⟩
    rw [isAlphaKClose_zero_iff]
    change dist (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![0, 3 / 2]) ≤ 2 * 1
    rw [dist_toLp_fin2]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h12 : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1 (range interleavedRays)
      (interleavedRays 1) (interleavedRays 2) := by
    rw [isAlphaKChained_iff]
    refine ⟨mem_range_self 1, mem_range_self 2, Relation.ReflTransGen.single
      ⟨mem_range_self 1, mem_range_self 2, ?_⟩⟩
    rw [isAlphaKClose_zero_iff]
    change dist (WithLp.toLp 2 ![0, 3 / 2] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![0, 3]) ≤ 2 * 1
    rw [dist_toLp_fin2]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h02 := h01.trans h12
  have hchain0 : ∀ m : ℕ, IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 0 1 (range interleavedRays)
      (interleavedRays 0) (interleavedRays m) := by
    intro m
    rcases m with _ | _ | _ | n
    · exact IsAlphaKChained.refl (mem_range_self 0)
    · exact h01
    · exact h02
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hidx : k + k + 3 = 2 * k + 3 := by omega
        rw [hidx]
        exact interleavedRays_even_chained_to_zero k
      · have hidx : 2 * k + 1 + 3 = 2 * k + 4 := by omega
        rw [hidx]
        exact h02.trans (interleavedRays_odd_chained_to_two k)
  have h5_eq : interleavedRays 5 = interleavedRays (2 * 1 + 3) := rfl
  have h6_eq : interleavedRays 6 = interleavedRays (2 * 1 + 4) := rfl
  refine ⟨?_, ?_,
    ⟨mem_range_self 5, h5_eq ▸ interleavedRays_even_outside_ball (k := 1) le_rfl⟩,
    ⟨mem_range_self 6, h6_eq ▸ interleavedRays_odd_outside_ball (k := 1) le_rfl⟩, ?_, ?_, ?_⟩
  · rw [isAlphaKConnected_iff]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact (hchain0 m).symm.trans (hchain0 n)
  · refine ⟨1 / 2, 1, 7, by norm_num, le_rfl, by norm_num, fun m n ↦ ?_⟩
    rw [realAlphaKRay_zero_half, realAlphaKRay_zero_half, Real.dist_eq, inv_one, one_mul]
    have hm0 := interleavedRays_coord0_bound m
    have hn0 := interleavedRays_coord0_bound n
    have hm1 := interleavedRays_coord1_bounds m
    have hn1 := interleavedRays_coord1_bounds n
    have hlow := abs_coord0_sub_le_dist (interleavedRays m) (interleavedRays n)
    have hhigh := dist_le_abs_coord_add (interleavedRays m) (interleavedRays n)
    have hsub1 : |interleavedRays m 1 - interleavedRays n 1| ≤ 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have htri_up : |interleavedRays m 0 - interleavedRays n 0| ≤
        |(m : ℝ) - (n : ℝ)| + 4 := by
      have h1 : interleavedRays m 0 - interleavedRays n 0 =
          (interleavedRays m 0 - (m : ℝ)) + ((m : ℝ) - (n : ℝ)) -
            (interleavedRays n 0 - (n : ℝ)) := by ring
      rw [h1]
      have h2 := abs_sub ((interleavedRays m 0 - (m : ℝ)) + ((m : ℝ) - (n : ℝ)))
        (interleavedRays n 0 - (n : ℝ))
      have h3 := abs_add_le (interleavedRays m 0 - (m : ℝ)) ((m : ℝ) - (n : ℝ))
      linarith
    have htri_lo : |(m : ℝ) - (n : ℝ)| - 4 ≤
        |interleavedRays m 0 - interleavedRays n 0| := by
      have h1 : (m : ℝ) - (n : ℝ) =
          (interleavedRays m 0 - interleavedRays n 0) -
            (interleavedRays m 0 - (m : ℝ)) + (interleavedRays n 0 - (n : ℝ)) := by ring
      have h2 := abs_add_le ((interleavedRays m 0 - interleavedRays n 0) -
        (interleavedRays m 0 - (m : ℝ))) (interleavedRays n 0 - (n : ℝ))
      have h3 := abs_sub (interleavedRays m 0 - interleavedRays n 0)
        (interleavedRays m 0 - (m : ℝ))
      rw [h1]
      linarith
    constructor <;> linarith
  · intro hb
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hb
    obtain ⟨k, hk⟩ := exists_nat_gt (max C 0 + 4)
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
      exact_mod_cast this
    have hmem5 : interleavedRays 5 ∈ alphaKComponent (0 : EuclideanSpace ℝ (Fin 2)) 0 1
        (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
        (interleavedRays 5) :=
      mem_alphaKComponent_iff.mpr (h5_eq ▸ interleavedRays_even_chained_outside (k := 1) le_rfl)
    have hmemk : interleavedRays (2 * k + 3) ∈ alphaKComponent (0 : EuclideanSpace ℝ (Fin 2)) 0 1
        (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
        (interleavedRays 5) :=
      mem_alphaKComponent_iff.mpr (interleavedRays_even_chained_outside hk1)
    have hdist_le : dist (interleavedRays (2 * k + 3)) (interleavedRays 5) ≤ C :=
      hC hmemk hmem5
    have hcoord := abs_coord0_sub_le_dist (interleavedRays (2 * k + 3)) (interleavedRays 5)
    rw [h5_eq, interleavedRays_even k, interleavedRays_even 1] at hcoord hdist_le
    simp only [Matrix.cons_val_zero] at hcoord
    have hpos : (0 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) - ((2 * (1 + 1) : ℕ) : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast (by omega : 2 * (1 + 1) ≤ 2 * (k + 1)))
    have hdiff : (2 * (k : ℝ) - 2) ≤ |((2 * (k + 1) : ℕ) : ℝ) - ((2 * (1 + 1) : ℕ) : ℝ)| := by
      rw [abs_of_nonneg hpos]
      push_cast
      linarith
    have hmax : C ≤ max C 0 := le_max_left C 0
    have hmax0 : 0 ≤ max C 0 := le_max_right C 0
    linarith
  · intro hb
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hb
    obtain ⟨k, hk⟩ := exists_nat_gt (max C 0 + 4)
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
      exact_mod_cast this
    have hmem6 : interleavedRays 6 ∈ alphaKComponent (0 : EuclideanSpace ℝ (Fin 2)) 0 1
        (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
        (interleavedRays 6) :=
      mem_alphaKComponent_iff.mpr (h6_eq ▸ interleavedRays_odd_chained_outside (k := 1) le_rfl)
    have hmemk : interleavedRays (2 * k + 4) ∈ alphaKComponent (0 : EuclideanSpace ℝ (Fin 2)) 0 1
        (range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4)
        (interleavedRays 6) :=
      mem_alphaKComponent_iff.mpr (interleavedRays_odd_chained_outside hk1)
    have hdist_le : dist (interleavedRays (2 * k + 4)) (interleavedRays 6) ≤ C :=
      hC hmemk hmem6
    have hcoord := abs_coord0_sub_le_dist (interleavedRays (2 * k + 4)) (interleavedRays 6)
    rw [h6_eq, interleavedRays_odd k, interleavedRays_odd 1] at hcoord hdist_le
    simp only [Matrix.cons_val_zero] at hcoord
    have hpos : (0 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) - ((2 * (1 + 1) : ℕ) : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast (by omega : 2 * (1 + 1) ≤ 2 * (k + 1)))
    have hdiff : (2 * (k : ℝ) - 2) ≤ |((2 * (k + 1) : ℕ) : ℝ) - ((2 * (1 + 1) : ℕ) : ℝ)| := by
      rw [abs_of_nonneg hpos]
      push_cast
      linarith
    have hmax : C ≤ max C 0 := le_max_left C 0
    have hmax0 : 0 ≤ max C 0 := le_max_right C 0
    linarith
  · intro hch
    have hy_zero_or_three :
        ∀ p ∈ range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
          p 1 = 0 ∨ p 1 = 3 := by
      rintro p ⟨⟨m, rfl⟩, hout⟩
      rcases m with _ | _ | _ | n
      · left; simp [interleavedRays]
      · exfalso
        apply hout
        rw [Metric.mem_ball]
        change dist (WithLp.toLp 2 ![0, 3 / 2] : EuclideanSpace ℝ (Fin 2)) 0 < 4
        have hle := dist_le_abs_coord_add
          (WithLp.toLp 2 ![0, 3 / 2] : EuclideanSpace ℝ (Fin 2)) 0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.zero_apply, sub_zero, abs_zero, zero_add] at hle
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hle
        linarith
      · right; simp [interleavedRays]
      · dsimp only [interleavedRays]
        split_ifs
        · left; simp
        · right; simp
    have hpres : ∀ a b : EuclideanSpace ℝ (Fin 2),
        Relation.ReflTransGen
          (fun u v ↦
            u ∈ range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 ∧
            v ∈ range interleavedRays \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 ∧
            IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 1 u v) a b →
        a 1 = b 1 := by
      intro a b hrel
      induction hrel with
      | refl => rfl
      | @tail c d _ hcd ih =>
        rw [ih]
        have hc := hy_zero_or_three c hcd.1
        have hd := hy_zero_or_three d hcd.2.1
        have hclose : dist c d ≤ 2 := by
          have := isAlphaKClose_zero_iff.mp hcd.2.2
          linarith
        have hcoord : |c 1 - d 1| ≤ 2 := (abs_coord1_sub_le_dist c d).trans hclose
        rcases hc with hc0 | hc3 <;> rcases hd with hd0 | hd3
        · rw [hc0, hd0]
        · rw [hc0, hd3] at hcoord; norm_num at hcoord
        · rw [hc3, hd0] at hcoord; norm_num at hcoord
        · rw [hc3, hd3]
    have heq := hpres _ _ (isAlphaKChained_iff.mp hch).2.2
    rw [h5_eq, h6_eq, interleavedRays_even 1, interleavedRays_odd 1] at heq
    simp at heq

/-! ### Part C: Binary Tree Metric Space, Cantor Space of Ends, and $K < 1/2$ Threshold -/

/-- A vertex of the infinite rooted binary tree, identified with its finite path of binary choices
from the root. -/
@[ext]
structure BinaryTreeVertex where
  /-- The finite sequence of left/right steps from the root to this vertex. -/
  path : List Bool

/-- The root vertex of the infinite binary tree, represented by the empty path `[]`. -/
def binaryTreeRoot : BinaryTreeVertex :=
  ⟨[]⟩

theorem binaryTreeRoot_def : binaryTreeRoot = ⟨[]⟩ := by
  rfl

@[simp]
theorem binaryTreeRoot_path : binaryTreeRoot.path = [] := by
  rfl

/-- The length of the longest common prefix of two binary lists. -/
def listCommonPrefixLen : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then listCommonPrefixLen as bs + 1 else 0

@[simp]
theorem listCommonPrefixLen_nil_left (v : List Bool) : listCommonPrefixLen [] v = 0 := by
  rfl

@[simp]
theorem listCommonPrefixLen_nil_right (u : List Bool) : listCommonPrefixLen u [] = 0 := by
  cases u <;> rfl

theorem listCommonPrefixLen_cons (a b : Bool) (as bs : List Bool) :
    listCommonPrefixLen (a :: as) (b :: bs) =
      if a = b then listCommonPrefixLen as bs + 1 else 0 := by
  rfl

/-- The longest common prefix length is bounded above by the length of the left list. -/
theorem listCommonPrefixLen_le_left :
    ∀ u v : List Bool, listCommonPrefixLen u v ≤ u.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: as, b :: bs => by
    rw [listCommonPrefixLen_cons, List.length_cons]
    split_ifs
    · exact Nat.succ_le_succ (listCommonPrefixLen_le_left as bs)
    · exact Nat.zero_le _

/-- The longest common prefix length is bounded above by the length of the right list. -/
theorem listCommonPrefixLen_le_right :
    ∀ u v : List Bool, listCommonPrefixLen u v ≤ v.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: as, b :: bs => by
    rw [listCommonPrefixLen_cons, List.length_cons]
    split_ifs
    · exact Nat.succ_le_succ (listCommonPrefixLen_le_right as bs)
    · exact Nat.zero_le _

/-- Commutativity of `listCommonPrefixLen`. -/
theorem listCommonPrefixLen_comm :
    ∀ u v : List Bool, listCommonPrefixLen u v = listCommonPrefixLen v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    rw [listCommonPrefixLen_cons, listCommonPrefixLen_cons]
    by_cases h : a = b
    · subst h; simp [listCommonPrefixLen_comm as bs]
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']

/-- Every list has longest common prefix with itself equal to its length. -/
@[simp]
theorem listCommonPrefixLen_self : ∀ u : List Bool, listCommonPrefixLen u u = u.length
  | [] => rfl
  | a :: as => by
    simp [listCommonPrefixLen_cons, listCommonPrefixLen_self as]

/-- Ultrametric prefix inequality for `listCommonPrefixLen`. -/
theorem min_listCommonPrefixLen_le :
    ∀ u w v : List Bool,
      min (listCommonPrefixLen u w) (listCommonPrefixLen w v) ≤ listCommonPrefixLen u v
  | [], _, _ => by simp
  | _, [], _ => by simp
  | _, _, [] => by simp
  | a :: as, c :: cs, b :: bs => by
    rw [listCommonPrefixLen_cons, listCommonPrefixLen_cons, listCommonPrefixLen_cons]
    by_cases hac : a = c
    · by_cases hcb : c = b
      · have hab : a = b := hac.trans hcb
        simp only [hac, hcb, ↓reduceIte]
        have hih := min_listCommonPrefixLen_le as cs bs
        omega
      · simp [hcb]
    · simp [hac]

private theorem take_eq_take_of_le_listCommonPrefixLen :
    ∀ {u v : List Bool} {m : ℕ}, m ≤ listCommonPrefixLen u v → u.take m = v.take m
  | _, _, 0, _ => by simp
  | [], _, _ + 1, hm => by simp at hm
  | _ :: _, [], _ + 1, hm => by simp at hm
  | a :: as, b :: bs, m + 1, hm => by
    rw [listCommonPrefixLen_cons] at hm
    split_ifs at hm with hab
    · subst hab
      simp only [List.take_succ_cons, List.cons.injEq, true_and]
      exact take_eq_take_of_le_listCommonPrefixLen (Nat.le_of_succ_le_succ hm)
    · omega

private theorem le_listCommonPrefixLen_of_take_eq :
    ∀ {m : ℕ} {u v : List Bool},
      m ≤ u.length → m ≤ v.length → u.take m = v.take m → m ≤ listCommonPrefixLen u v
  | 0, _, _, _, _, _ => Nat.zero_le _
  | _ + 1, [], _, hu, _, _ => by simp at hu
  | _ + 1, _ :: _, [], _, hv, _ => by simp at hv
  | m + 1, a :: as, b :: bs, hu, hv, h => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    rcases h with ⟨hab, htake⟩
    subst hab
    simp only [listCommonPrefixLen_cons, ↓reduceIte]
    exact Nat.succ_le_succ
      (le_listCommonPrefixLen_of_take_eq (Nat.le_of_succ_le_succ hu)
        (Nat.le_of_succ_le_succ hv) htake)

private def binaryTreeDistNat (u v : BinaryTreeVertex) : ℕ :=
  u.path.length + v.path.length - 2 * listCommonPrefixLen u.path v.path

private theorem binaryTreeDistNat_self (u : BinaryTreeVertex) :
    binaryTreeDistNat u u = 0 := by
  dsimp [binaryTreeDistNat]
  rw [listCommonPrefixLen_self]
  omega

private theorem binaryTreeDistNat_comm (u v : BinaryTreeVertex) :
    binaryTreeDistNat u v = binaryTreeDistNat v u := by
  dsimp [binaryTreeDistNat]
  rw [add_comm u.path.length v.path.length, listCommonPrefixLen_comm]

private theorem binaryTreeDistNat_triangle (u w v : BinaryTreeVertex) :
    binaryTreeDistNat u v ≤ binaryTreeDistNat u w + binaryTreeDistNat w v := by
  dsimp [binaryTreeDistNat]
  have h1 := listCommonPrefixLen_le_left u.path w.path
  have h2 := listCommonPrefixLen_le_right u.path w.path
  have h3 := listCommonPrefixLen_le_left w.path v.path
  have h4 := listCommonPrefixLen_le_right w.path v.path
  have h5 := listCommonPrefixLen_le_left u.path v.path
  have h6 := listCommonPrefixLen_le_right u.path v.path
  have hmin := min_listCommonPrefixLen_le u.path w.path v.path
  omega

private theorem eq_of_binaryTreeDistNat_eq_zero {u v : BinaryTreeVertex}
    (h : binaryTreeDistNat u v = 0) : u = v := by
  dsimp [binaryTreeDistNat] at h
  have h1 := listCommonPrefixLen_le_left u.path v.path
  have h2 := listCommonPrefixLen_le_right u.path v.path
  have hlen_u : u.path.length = listCommonPrefixLen u.path v.path := by omega
  have hlen_v : v.path.length = listCommonPrefixLen u.path v.path := by omega
  have htake : u.path.take (listCommonPrefixLen u.path v.path) =
      v.path.take (listCommonPrefixLen u.path v.path) :=
    take_eq_take_of_le_listCommonPrefixLen le_rfl
  have htake' : u.path = v.path := by
    have hu : u.path.take (listCommonPrefixLen u.path v.path) = u.path := by
      rw [← hlen_u, List.take_length]
    have hv : v.path.take (listCommonPrefixLen u.path v.path) = v.path := by
      rw [← hlen_v, List.take_length]
    rw [hu, hv] at htake
    exact htake
  exact BinaryTreeVertex.ext htake'

/-- Tree graph metric on `BinaryTreeVertex`, given by
$d(u, v) = |u| + |v| - 2 \cdot \mathrm{lcp}(u, v)$. -/
instance instMetricSpaceBinaryTreeVertex : MetricSpace BinaryTreeVertex where
  dist u v := ((u.path.length + v.path.length - 2 * listCommonPrefixLen u.path v.path : ℕ) : ℝ)
  dist_self u := by exact_mod_cast binaryTreeDistNat_self u
  dist_comm u v := by exact_mod_cast binaryTreeDistNat_comm u v
  dist_triangle u w v := by exact_mod_cast binaryTreeDistNat_triangle u w v
  eq_of_dist_eq_zero {u v} h := by
    have hnat : binaryTreeDistNat u v = 0 := by exact_mod_cast h
    exact eq_of_binaryTreeDistNat_eq_zero hnat

theorem dist_binaryTreeVertex_eq (u v : BinaryTreeVertex) :
    dist u v =
      ((u.path.length + v.path.length -
        2 * listCommonPrefixLen u.path v.path : ℕ) : ℝ) :=
  rfl

@[simp]
theorem dist_binaryTreeRoot (u : BinaryTreeVertex) :
    dist u binaryTreeRoot = (u.path.length : ℝ) := by
  rw [dist_binaryTreeVertex_eq, binaryTreeRoot_path]
  simp

private theorem one_le_dist_of_ne {u v : BinaryTreeVertex} (h : u ≠ v) :
    (1 : ℝ) ≤ dist u v := by
  have hne : binaryTreeDistNat u v ≠ 0 := fun h0 ↦ h (eq_of_binaryTreeDistNat_eq_zero h0)
  have h1 : 1 ≤ binaryTreeDistNat u v := Nat.pos_of_ne_zero hne
  rw [dist_binaryTreeVertex_eq]
  exact_mod_cast h1

/-- For $0 < K < 1 / 2$, the space $\mathcal{E}^0_K(V)$ of $(0, K)$-ends of the infinite binary
tree vertex set is empty (since distinct vertices lie at distance at least $1 > 2 K$). -/
theorem isEmpty_alphaKEnd_binaryTree_of_lt_half {K : ℝ} (hK0 : 0 < K) (hK : K < 1 / 2) :
    IsEmpty (AlphaKEnd binaryTreeRoot 0 K (univ : Set BinaryTreeVertex)) := by
  refine ⟨fun e ↦ ?_⟩
  refine Quotient.inductionOn e fun ⟨q, hq⟩ ↦ ?_
  rw [isAlphaKQuasiRay_def] at hq
  rcases hq with ⟨-, -, hconn, -, K', L, C, hK', hL, hC, hqi⟩
  have hconst : ∀ n : ℕ, q n = q 0 := by
    intro n
    have hch := (isAlphaKConnected_iff.mp hconn) (q 0) (mem_range_self 0) (q n) (mem_range_self n)
    have hrel := (isAlphaKChained_iff.mp hch).2.2
    have hv : ∀ v, Relation.ReflTransGen
        (fun a b ↦ a ∈ range q ∧ b ∈ range q ∧ IsAlphaKClose binaryTreeRoot 0 K a b)
        (q 0) v → q 0 = v := by
      intro v hrel'
      induction hrel' with
      | refl => rfl
      | @tail b c _ hbc ih =>
        have hbc' := hbc
        rw [← ih] at hbc'
        by_contra hne
        have h1 : (1 : ℝ) ≤ dist (q 0) c := one_le_dist_of_ne hne
        have hclose : dist (q 0) c ≤ 2 * K := isAlphaKClose_zero_iff.mp hbc'.2.2
        linarith
    exact (hv (q n) hrel).symm
  obtain ⟨n, hn⟩ := exists_nat_gt (L * (C + 1) / K')
  have hdist0 : dist (q 0) (q n) = 0 := by rw [hconst n, dist_self]
  have hlow := (hqi 0 n).1
  rw [hdist0, realAlphaKRay_zero, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (realAlphaKRay_nonneg hK'.le n)] at hlow
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have h1 : L⁻¹ * realAlphaKRay 0 K' n ≤ C := by linarith
  have h2 : realAlphaKRay 0 K' n ≤ L * C := by
    have := mul_le_mul_of_nonneg_left h1 hLpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at this
  have h3 : (n : ℝ) * K' ≤ realAlphaKRay 0 K' n := mul_le_realAlphaKRay hK'.le n
  have h4 : L * (C + 1) < (n : ℝ) * K' := (div_lt_iff₀ hK').mp hn
  linarith

/-- The geodesic ray in `BinaryTreeVertex` following an infinite binary branch $f : \mathbb{N} \to
\mathrm{Bool}$. -/
def binaryTreeRay (f : ℕ → Bool) (n : ℕ) : BinaryTreeVertex :=
  ⟨List.ofFn (fun i : Fin n ↦ f i)⟩

@[simp]
theorem binaryTreeRay_path_length (f : ℕ → Bool) (n : ℕ) :
    (binaryTreeRay f n).path.length = n := by
  simp [binaryTreeRay]

private theorem binaryTreeRay_take (f : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    (binaryTreeRay f n).path.take m = (binaryTreeRay f m).path := by
  apply List.ext_getElem
  · simp [hmn]
  · intro i hi₁ hi₂
    simp only [binaryTreeRay, List.getElem_take, List.getElem_ofFn]

private theorem listCommonPrefixLen_binaryTreeRay (f : ℕ → Bool) (m n : ℕ) :
    listCommonPrefixLen (binaryTreeRay f m).path (binaryTreeRay f n).path = min m n := by
  refine le_antisymm ?_ ?_
  · exact le_min
      ((listCommonPrefixLen_le_left _ _).trans_eq (binaryTreeRay_path_length f m))
      ((listCommonPrefixLen_le_right _ _).trans_eq (binaryTreeRay_path_length f n))
  · refine le_listCommonPrefixLen_of_take_eq
      (by rw [binaryTreeRay_path_length]; exact min_le_left m n)
      (by rw [binaryTreeRay_path_length]; exact min_le_right m n) ?_
    rw [binaryTreeRay_take f (min_le_left m n), binaryTreeRay_take f (min_le_right m n)]

/-- Along any infinite branch $f : \mathbb{N} \to \mathrm{Bool}$, the ray `binaryTreeRay f` is an
isometric embedding of $\mathbb{N}$ into `BinaryTreeVertex`. -/
theorem dist_binaryTreeRay (f : ℕ → Bool) (m n : ℕ) :
    dist (binaryTreeRay f m) (binaryTreeRay f n) = |(m : ℝ) - (n : ℝ)| := by
  rw [dist_binaryTreeVertex_eq, binaryTreeRay_path_length, binaryTreeRay_path_length,
    listCommonPrefixLen_binaryTreeRay]
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
    have hnat : m + n - 2 * m = n - m := by omega
    rw [hnat, Nat.cast_sub hmn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]
  · rw [min_eq_right hnm]
    have hnat : m + n - 2 * n = m - n := by omega
    rw [hnat, Nat.cast_sub hnm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]

private theorem isAlphaKChained_seq_of_le {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {S : Set X} {a : ℕ → X} {m n : ℕ} (hmn : m ≤ n)
    (hmem : ∀ k, m ≤ k → k ≤ n → a k ∈ S)
    (hstep : ∀ k, m ≤ k → k < n → IsAlphaKClose x₀ α K (a k) (a (k + 1))) :
    IsAlphaKChained x₀ α K S (a m) (a n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact IsAlphaKChained.refl (hmem m le_rfl le_rfl)
  | succ k hmk ih =>
    have ih' := ih (fun j hmj hjk ↦ hmem j hmj (hjk.trans (Nat.le_succ k)))
      (fun j hmj hjk ↦ hstep j hmj (lt_of_lt_of_le hjk (Nat.le_succ k)))
    refine ih'.trans ?_
    rw [isAlphaKChained_iff]
    exact ⟨hmem k hmk (Nat.le_succ k), hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl,
      Relation.ReflTransGen.single
        ⟨hmem k hmk (Nat.le_succ k), hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl,
          hstep k hmk (Nat.lt_succ_self k)⟩⟩

/-- For every $K \ge 1 / 2$ and every infinite binary branch $f : \mathbb{N} \to \mathrm{Bool}$,
`binaryTreeRay f` is a $(0, K)$-quasi-ray in `BinaryTreeVertex`. -/
theorem isAlphaKQuasiRay_binaryTreeRay {K : ℝ} (hK : 1 / 2 ≤ K) (f : ℕ → Bool) :
    IsAlphaKQuasiRay binaryTreeRoot 0 K (univ : Set BinaryTreeVertex) (binaryTreeRay f) := by
  have hstep : ∀ n : ℕ,
      IsAlphaKClose binaryTreeRoot 0 K (binaryTreeRay f n) (binaryTreeRay f (n + 1)) := by
    intro n
    rw [isAlphaKClose_zero_iff, dist_binaryTreeRay]
    push_cast
    rw [show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    linarith
  rw [isAlphaKQuasiRay_def]
  refine ⟨by linarith, subset_univ _, ?_, ?_, 1 / 2, 1, 0, by norm_num, le_rfl, le_rfl, ?_⟩
  · rw [isAlphaKConnected_iff]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with hmn | hnm
    · exact isAlphaKChained_seq_of_le hmn (fun k _ _ ↦ mem_range_self k) (fun k _ _ ↦ hstep k)
    · exact (isAlphaKChained_seq_of_le hnm (fun k _ _ ↦ mem_range_self k)
        (fun k _ _ ↦ hstep k)).symm
  · intro R hR
    let N : ℕ := Nat.ceil R
    have hRN : R ≤ (N : ℝ) := Nat.le_ceil R
    have hout : ∀ k ≥ N, binaryTreeRay f k ∉ Metric.ball binaryTreeRoot R := by
      intro k hk
      rw [Metric.mem_ball, dist_binaryTreeRoot, binaryTreeRay_path_length, not_lt]
      exact hRN.trans (Nat.cast_le.mpr hk)
    refine ⟨N, fun n hn ↦ ⟨hout n hn, ?_⟩⟩
    exact isAlphaKChained_seq_of_le hn (fun k hNk _ ↦ ⟨mem_range_self k, hout k hNk⟩)
      (fun k _ _ ↦ hstep k)
  · intro m n
    rw [realAlphaKRay_zero_half, realAlphaKRay_zero_half, Real.dist_eq, dist_binaryTreeRay]
    simp

/-- The $(0, K)$-end of `BinaryTreeVertex` represented by an infinite binary branch
$f : \mathbb{N} \to \mathrm{Bool}$, for $K \ge 1 / 2$. -/
def binaryTreeBranchEnd (K : ℝ) (hK : 1 / 2 ≤ K) (f : ℕ → Bool) :
    AlphaKEnd binaryTreeRoot 0 K (univ : Set BinaryTreeVertex) :=
  Quotient.mk (alphaKQuasiRaySetoid binaryTreeRoot 0 K (univ : Set BinaryTreeVertex))
    ⟨binaryTreeRay f, isAlphaKQuasiRay_binaryTreeRay hK f⟩

private theorem take_eq_of_isAlphaKClose_outside {K R : ℝ} {m : ℕ} {u v : BinaryTreeVertex}
    (hu : u ∉ Metric.ball binaryTreeRoot R) (hv : v ∉ Metric.ball binaryTreeRoot R)
    (hclose : IsAlphaKClose binaryTreeRoot 0 K u v) (hm : (m : ℝ) ≤ R - K) :
    u.path.take m = v.path.take m := by
  rw [Metric.mem_ball, dist_binaryTreeRoot, not_lt] at hu hv
  rw [isAlphaKClose_zero_iff, dist_binaryTreeVertex_eq] at hclose
  have hlcp_le : 2 * listCommonPrefixLen u.path v.path ≤ u.path.length + v.path.length := by
    have h1 := listCommonPrefixLen_le_left u.path v.path
    have h2 := listCommonPrefixLen_le_right u.path v.path
    omega
  have hcast : ((u.path.length + v.path.length - 2 * listCommonPrefixLen u.path v.path : ℕ) : ℝ) =
      (u.path.length : ℝ) + (v.path.length : ℝ) - 2 * (listCommonPrefixLen u.path v.path : ℝ) := by
    rw [Nat.cast_sub hlcp_le]
    push_cast
    rfl
  rw [hcast] at hclose
  have hm_le : (m : ℝ) ≤ (listCommonPrefixLen u.path v.path : ℝ) := by linarith
  exact take_eq_take_of_le_listCommonPrefixLen (Nat.cast_le.mp hm_le)

private theorem take_eq_of_isAlphaKChained_outside {K R : ℝ} {m : ℕ} {u v : BinaryTreeVertex}
    (hch : IsAlphaKChained binaryTreeRoot 0 K
      ((univ : Set BinaryTreeVertex) \ Metric.ball binaryTreeRoot R) u v)
    (hm : (m : ℝ) ≤ R - K) :
    u.path.take m = v.path.take m := by
  have hrel := (isAlphaKChained_iff.mp hch).2.2
  clear hch
  induction hrel with
  | refl => rfl
  | @tail b c _ hbc ih =>
    exact ih.trans (take_eq_of_isAlphaKClose_outside hbc.1.2 hbc.2.1.2 hbc.2.2 hm)

private theorem isAlphaKChained_to_take_outside {K R : ℝ} (hK : 1 / 2 ≤ K)
    {m : ℕ} (hmR : R ≤ (m : ℝ)) {w : BinaryTreeVertex} (hmw : m ≤ w.path.length) :
    IsAlphaKChained binaryTreeRoot 0 K
      ((univ : Set BinaryTreeVertex) \ Metric.ball binaryTreeRoot R)
      ⟨w.path.take m⟩ w := by
  let a : ℕ → BinaryTreeVertex := fun i ↦ ⟨w.path.take (m + i)⟩
  have hlen : ∀ i ≤ w.path.length - m, (a i).path.length = m + i := by
    intro i hi
    dsimp [a]
    rw [List.length_take]
    omega
  have hmem : ∀ i, 0 ≤ i → i ≤ w.path.length - m →
      a i ∈ (univ : Set BinaryTreeVertex) \ Metric.ball binaryTreeRoot R := by
    intro i _ hi
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_ball, dist_binaryTreeRoot, hlen i hi, not_lt]
    have : (m : ℝ) ≤ ((m + i : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right m i)
    linarith
  have hstep : ∀ i, 0 ≤ i → i < w.path.length - m →
      IsAlphaKClose binaryTreeRoot 0 K (a i) (a (i + 1)) := by
    intro i _ hi
    rw [isAlphaKClose_zero_iff, dist_binaryTreeVertex_eq]
    have hli := hlen i (le_of_lt hi)
    have hli1 := hlen (i + 1) hi
    have hlcp : listCommonPrefixLen (a i).path (a (i + 1)).path = m + i := by
      refine le_antisymm ((listCommonPrefixLen_le_left _ _).trans_eq hli) ?_
      refine le_listCommonPrefixLen_of_take_eq (by rw [hli]) (by rw [hli1]; omega) ?_
      dsimp [a]
      rw [List.take_take, List.take_take, min_eq_left le_rfl,
        min_eq_left (by omega : m + i ≤ m + (i + 1))]
    rw [hli, hli1, hlcp]
    have hnat : m + i + (m + (i + 1)) - 2 * (m + i) = 1 := by omega
    rw [hnat]
    norm_num
    linarith
  have hch := isAlphaKChained_seq_of_le (Nat.zero_le (w.path.length - m)) hmem hstep
  have ha0 : a 0 = ⟨w.path.take m⟩ := by simp [a]
  have haend : a (w.path.length - m) = w := by
    apply BinaryTreeVertex.ext
    dsimp [a]
    rw [Nat.add_sub_of_le hmw, List.take_length]
  rwa [ha0, haend] at hch

private theorem isAlphaKChained_of_take_eq_outside {K R : ℝ} (hK : 1 / 2 ≤ K)
    {m : ℕ} (hmR : R ≤ (m : ℝ)) {u v : BinaryTreeVertex}
    (hmu : m ≤ u.path.length) (hmv : m ≤ v.path.length)
    (htake : u.path.take m = v.path.take m) :
    IsAlphaKChained binaryTreeRoot 0 K
      ((univ : Set BinaryTreeVertex) \ Metric.ball binaryTreeRoot R) u v := by
  have hu := isAlphaKChained_to_take_outside hK hmR hmu
  have hv := isAlphaKChained_to_take_outside hK hmR hmv
  rw [htake] at hu
  exact hu.symm.trans hv

private theorem binaryTreeBranchEnd_injective {K : ℝ} (hK : 1 / 2 ≤ K) :
    Function.Injective (binaryTreeBranchEnd K hK) := by
  intro f g hfg
  have heq : AlphaKQuasiRayEquiv binaryTreeRoot 0 K (univ : Set BinaryTreeVertex)
      (binaryTreeRay f) (binaryTreeRay g) := Quotient.exact hfg
  funext i
  set R : ℝ := (i + 1 : ℕ) + K
  have hR : 0 < R := by positivity
  obtain ⟨N, hN⟩ := heq R hR
  have hch := hN N le_rfl
  have htake := take_eq_of_isAlphaKChained_outside hch (m := i + 1) (by dsimp [R]; linarith)
  have hout := (isAlphaKChained_iff.mp hch).1.2
  rw [Metric.mem_ball, dist_binaryTreeRoot, binaryTreeRay_path_length, not_lt] at hout
  have hiN : i + 1 ≤ N := by
    have : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by dsimp [R] at hout; linarith
    exact_mod_cast this
  rw [binaryTreeRay_take f hiN, binaryTreeRay_take g hiN] at htake
  have hget := congrArg (fun l : List Bool ↦ l[i]?) htake
  simp only [binaryTreeRay, List.getElem?_ofFn, Nat.lt_succ_self, ↓reduceDIte] at hget
  exact Option.some.inj hget

private theorem binaryTreeBranchEnd_surjective {K : ℝ} (hK : 1 / 2 ≤ K) :
    Function.Surjective (binaryTreeBranchEnd K hK) := by
  intro e
  refine Quotient.inductionOn e fun ⟨q, hq⟩ ↦ ?_
  have htail := (isAlphaKQuasiRay_def _ _ _ _ _).mp hq |>.2.2.2.1
  have hKpos : 0 < K := by linarith
  have hexN : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      q n ∉ Metric.ball binaryTreeRoot (((m + 1 : ℕ) : ℝ) + K) ∧
      IsAlphaKChained binaryTreeRoot 0 K
        ((univ : Set BinaryTreeVertex) \ Metric.ball binaryTreeRoot (((m + 1 : ℕ) : ℝ) + K))
        (q N) (q n) := by
    intro m
    obtain ⟨N, hN⟩ := htail (((m + 1 : ℕ) : ℝ) + K) (by positivity)
    refine ⟨N, fun n hn ↦ ⟨(hN n hn).1, ?_⟩⟩
    exact (hN n hn).2.mono_set (sdiff_subset_sdiff_left (subset_univ _))
  choose N hN using hexN
  have hlen_ge : ∀ m n, N m ≤ n → m + 1 ≤ (q n).path.length := by
    intro m n hn
    have hout := (hN m n hn).1
    rw [Metric.mem_ball, dist_binaryTreeRoot, not_lt] at hout
    have : ((m + 1 : ℕ) : ℝ) ≤ ((q n).path.length : ℝ) := by linarith
    exact_mod_cast this
  have htake_const : ∀ m n, N m ≤ n →
      (q n).path.take (m + 1) = (q (N m)).path.take (m + 1) := by
    intro m n hn
    exact (take_eq_of_isAlphaKChained_outside (hN m n hn).2 (m := m + 1) (by linarith)).symm
  let f : ℕ → Bool := fun i ↦ (q (N i)).path[i]'(Nat.lt_of_succ_le (hlen_ge i (N i) le_rfl))
  refine ⟨f, ?_⟩
  apply Quotient.sound
  intro R hR
  rw [alphaKQuasiRaySameComponentAt_iff]
  let m : ℕ := Nat.ceil R
  have hmR : R ≤ (m : ℝ) := Nat.le_ceil R
  refine ⟨max m (N m), fun n hn ↦ ?_⟩
  have hmn : m ≤ n := (le_max_left m (N m)).trans hn
  have hNmn : N m ≤ n := (le_max_right m (N m)).trans hn
  have hlen_qn : m ≤ (q n).path.length := Nat.le_of_succ_le (hlen_ge m n hNmn)
  refine isAlphaKChained_of_take_eq_outside hK hmR
    (by rw [binaryTreeRay_path_length]; exact hmn) hlen_qn ?_
  apply List.ext_getElem
  · simp [hmn, hlen_qn]
  · intro i hi₁ hi₂
    have him : i < m := by simpa [binaryTreeRay, hmn] using hi₁
    have hq_idx : ∀ (k : ℕ) (hk : N i ≤ k),
        (q k).path[i]'(Nat.lt_of_succ_le (hlen_ge i k hk)) = f i := by
      intro k hk
      have ht := htake_const i k hk
      have hget := congrArg (fun l : List Bool ↦ l[i]?) ht
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self i),
        List.getElem?_take_of_lt (Nat.lt_succ_self i),
        List.getElem?_eq_getElem (Nat.lt_of_succ_le (hlen_ge i k hk)),
        List.getElem?_eq_getElem (Nat.lt_of_succ_le (hlen_ge i (N i) le_rfl))] at hget
      exact Option.some.inj hget
    let k : ℕ := max n (N i)
    have hkn : N m ≤ k := hNmn.trans (le_max_left n (N i))
    have hki : N i ≤ k := le_max_right n (N i)
    have ht_nk : (q n).path.take (m + 1) = (q k).path.take (m + 1) := by
      rw [htake_const m n hNmn, htake_const m k hkn]
    have hget_nk := congrArg (fun l : List Bool ↦ l[i]?) ht_nk
    rw [List.getElem?_take_of_lt (Nat.lt_succ_of_lt him),
      List.getElem?_take_of_lt (Nat.lt_succ_of_lt him),
      List.getElem?_eq_getElem (lt_of_lt_of_le him hlen_qn),
      List.getElem?_eq_getElem (Nat.lt_of_succ_le (hlen_ge i k hki))] at hget_nk
    have hqn_eq : (q n).path[i]'(lt_of_lt_of_le him hlen_qn) = f i :=
      (Option.some.inj hget_nk).trans (hq_idx k hki)
    simp only [binaryTreeRay, List.getElem_take, List.getElem_ofFn, hqn_eq]

private noncomputable def binaryTreeCantorHomeomorph (K : ℝ) (hK : 1 / 2 ≤ K) :
    (ℕ → Bool) ≃ₜ AlphaKEnd binaryTreeRoot 0 K (univ : Set BinaryTreeVertex) :=
  let e : (ℕ → Bool) ≃ AlphaKEnd binaryTreeRoot 0 K (univ : Set BinaryTreeVertex) :=
    Equiv.ofBijective (binaryTreeBranchEnd K hK)
      ⟨binaryTreeBranchEnd_injective hK, binaryTreeBranchEnd_surjective hK⟩
  { toEquiv := e
    continuous_toFun := by
      rw [continuous_generateFrom_iff]
      rintro _ ⟨R, hR, e₀, rfl⟩
      rw [isOpen_iff_forall_mem_open]
      intro f hf
      let m : ℕ := Nat.ceil R
      have hmR : R ≤ (m : ℝ) := Nat.le_ceil R
      let V : Set (ℕ → Bool) := ⋂ i ∈ Finset.range m, (fun g : ℕ → Bool ↦ g i) ⁻¹' {f i}
      refine ⟨V, ?_, ?_, ?_⟩
      · intro g hg
        simp only [V, mem_iInter, Finset.mem_range, mem_preimage, mem_singleton_iff] at hg
        have hfg : AlphaKQuasiRaySameComponentAt binaryTreeRoot 0 K (univ : Set BinaryTreeVertex)
            R (binaryTreeRay f) (binaryTreeRay g) := by
          refine ⟨m, fun n hn ↦ ?_⟩
          refine isAlphaKChained_of_take_eq_outside hK hmR
            (by rw [binaryTreeRay_path_length]; exact hn)
            (by rw [binaryTreeRay_path_length]; exact hn) ?_
          rw [binaryTreeRay_take f hn, binaryTreeRay_take g hn]
          apply List.ext_getElem
          · simp
          · intro i hi₁ _
            have him : i < m := by simpa [binaryTreeRay] using hi₁
            simp [binaryTreeRay, hg i him]
        have hsame_fg : AlphaKEndSameComponentAt binaryTreeRoot 0 K (univ : Set BinaryTreeVertex)
            R (e f) (e g) := fun _ ↦ hfg
        change AlphaKEndSameComponentAt binaryTreeRoot 0 K (univ : Set BinaryTreeVertex) R e₀ (e f)
          at hf
        change AlphaKEndSameComponentAt binaryTreeRoot 0 K (univ : Set BinaryTreeVertex) R e₀ (e g)
        refine Quotient.inductionOn₃ e₀ (e f) (e g)
          (fun _ _ _ h₁ h₂ hR' ↦ (h₁ hR').trans (h₂ hR')) hf hsame_fg
      · exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete {f i}).preimage (continuous_apply i)
      · simp [V]
    continuous_invFun := by
      rw [continuous_pi_iff]
      intro i
      rw [continuous_def]
      intro U _
      rw [isOpen_iff_forall_mem_open]
      intro e₀ he₀
      set R : ℝ := ((i + 1 : ℕ) : ℝ) + K
      have hR : 0 < R := by positivity
      refine ⟨alphaKEndBasicOpen binaryTreeRoot 0 K (univ : Set BinaryTreeVertex) R e₀,
        ?_, TopologicalSpace.isOpen_generateFrom_of_mem ⟨R, hR, e₀, rfl⟩, ?_⟩
      · intro e₁ he₁
        have hf₀ : e (e.symm e₀) = e₀ := e.apply_symm_apply e₀
        have hf₁ : e (e.symm e₁) = e₁ := e.apply_symm_apply e₁
        rw [mem_alphaKEndBasicOpen_iff, ← hf₀, ← hf₁] at he₁
        have hsame : AlphaKQuasiRaySameComponentAt binaryTreeRoot 0 K (univ : Set BinaryTreeVertex)
            R (binaryTreeRay (e.symm e₀)) (binaryTreeRay (e.symm e₁)) := he₁ hR
        obtain ⟨N, hN⟩ := hsame
        have hch := hN N le_rfl
        have htake := take_eq_of_isAlphaKChained_outside hch (m := i + 1) (by dsimp [R]; linarith)
        have hout := (isAlphaKChained_iff.mp hch).1.2
        rw [Metric.mem_ball, dist_binaryTreeRoot, binaryTreeRay_path_length, not_lt] at hout
        have hiN : i + 1 ≤ N := by
          have : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by dsimp [R] at hout; linarith
          exact_mod_cast this
        rw [binaryTreeRay_take _ hiN, binaryTreeRay_take _ hiN] at htake
        have hget := congrArg (fun l : List Bool ↦ l[i]?) htake
        simp only [binaryTreeRay, List.getElem?_ofFn, Nat.lt_succ_self, ↓reduceDIte] at hget
        have heq_i : e.symm e₀ i = e.symm e₁ i := Option.some.inj hget
        change e.symm e₁ i ∈ U
        rw [← heq_i]
        exact he₀
      · rw [mem_alphaKEndBasicOpen_iff]
        refine Quotient.inductionOn e₀ fun x hR' ↦ AlphaKQuasiRaySameComponentAt.refl hR' x }

/-- For every $K \ge 1 / 2$, the space $\mathcal{E}^0_K(V)$ of $(0, K)$-ends of the infinite
binary tree vertex set is homeomorphic to the Cantor space $\mathbb{N} \to \mathrm{Bool}$. -/
theorem nonempty_alphaKEnd_binaryTree_homeomorph_cantor {K : ℝ} (hK : 1 / 2 ≤ K) :
    Nonempty (AlphaKEnd binaryTreeRoot 0 K (univ : Set BinaryTreeVertex) ≃ₜ (ℕ → Bool)) :=
  ⟨(binaryTreeCantorHomeomorph K hK).symm⟩

/-- The direct limit space $\mathcal{E}^0_\infty(V)$ of $0$-ends of the infinite binary tree vertex
set is homeomorphic to the Cantor space $\mathbb{N} \to \mathrm{Bool}$. -/
theorem nonempty_alphaEnd_binaryTree_homeomorph_cantor :
    Nonempty (AlphaEnd binaryTreeRoot 0 (univ : Set BinaryTreeVertex) ≃ₜ (ℕ → Bool)) := by
  let K₀ : {K : ℝ // 0 < K} := ⟨1 / 2, by norm_num⟩
  let h₀ := binaryTreeCantorHomeomorph (1 / 2) le_rfl
  let Ψ : (ℕ → Bool) → AlphaEnd binaryTreeRoot 0 (univ : Set BinaryTreeVertex) :=
    fun f ↦ alphaKEndToAlphaEnd binaryTreeRoot 0 (univ : Set BinaryTreeVertex) K₀ (h₀ f)
  have hΨ_eq : ∀ (K : {K : ℝ // 0 < K}) (hK : 1 / 2 ≤ K.1) (f : ℕ → Bool),
      alphaKEndToAlphaEnd binaryTreeRoot 0 (univ : Set BinaryTreeVertex) K
        (binaryTreeCantorHomeomorph K.1 hK f) = Ψ f := by
    intro K hK f
    apply Quotient.sound
    refine ⟨K.1, le_rfl, hK, fun R hR ↦ ?_⟩
    exact AlphaKQuasiRaySameComponentAt.refl hR
      ⟨binaryTreeRay f, isAlphaKQuasiRay_binaryTreeRay hK f⟩
  have hΨ_inj : Function.Injective Ψ := by
    intro f g hfg
    rcases Quotient.exact hfg with ⟨L, hL1, -, heqv⟩
    have hL_half : 1 / 2 ≤ L := hL1
    have hEndEq : binaryTreeBranchEnd L hL_half f = binaryTreeBranchEnd L hL_half g :=
      Quotient.sound heqv
    exact binaryTreeBranchEnd_injective hL_half hEndEq
  have hΨ_surj : Function.Surjective Ψ := by
    intro e
    refine Quotient.inductionOn e fun ⟨K, eK⟩ ↦ ?_
    rcases lt_or_ge K.1 (1 / 2) with hlt | hge
    · exact ((isEmpty_alphaKEnd_binaryTree_of_lt_half K.2 hlt).false eK).elim
    · refine ⟨(binaryTreeCantorHomeomorph K.1 hge).symm eK, ?_⟩
      rw [← hΨ_eq K hge, Homeomorph.apply_symm_apply]
      rfl
  let eEquiv : (ℕ → Bool) ≃ AlphaEnd binaryTreeRoot 0 (univ : Set BinaryTreeVertex) :=
    Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  have hΨ_cont : Continuous eEquiv :=
    (continuous_alphaKEndToAlphaEnd binaryTreeRoot 0 (univ : Set BinaryTreeVertex) K₀).comp
      h₀.continuous
  have hΨ_inv_cont : Continuous eEquiv.symm := by
    rw [continuous_from_alphaEnd_iff]
    intro K
    rcases lt_or_ge K.1 (1 / 2) with hlt | hge
    · have _ : IsEmpty (AlphaKEnd binaryTreeRoot 0 K.1 (univ : Set BinaryTreeVertex)) :=
        isEmpty_alphaKEnd_binaryTree_of_lt_half K.2 hlt
      rw [continuous_def]
      intro U _
      rw [eq_empty_of_isEmpty
        ((eEquiv.symm ∘ alphaKEndToAlphaEnd binaryTreeRoot 0
          (univ : Set BinaryTreeVertex) K) ⁻¹' U)]
      exact isOpen_empty
    · have hcomp : eEquiv.symm ∘ alphaKEndToAlphaEnd binaryTreeRoot 0
          (univ : Set BinaryTreeVertex) K =
          (binaryTreeCantorHomeomorph K.1 hge).symm := by
        funext eK
        dsimp [Function.comp]
        set f := (binaryTreeCantorHomeomorph K.1 hge).symm eK
        have heK : eK = binaryTreeCantorHomeomorph K.1 hge f :=
          ((binaryTreeCantorHomeomorph K.1 hge).apply_symm_apply eK).symm
        rw [heK, hΨ_eq K hge f]
        exact eEquiv.symm_apply_apply f
      rw [hcomp]
      exact (binaryTreeCantorHomeomorph K.1 hge).symm.continuous
  let H : (ℕ → Bool) ≃ₜ AlphaEnd binaryTreeRoot 0 (univ : Set BinaryTreeVertex) :=
    { toEquiv := eEquiv, continuous_toFun := hΨ_cont, continuous_invFun := hΨ_inv_cont }
  exact ⟨H.symm⟩

/-- **Erratum counterexample for the literal $K < 1$ threshold**: at $K = 1 / 2 < 1$, the space
$\mathcal{E}^0_{1/2}(V)$ of $(0, 1/2)$-ends of the infinite binary tree vertex set is already
nonempty (in fact homeomorphic to the Cantor space), because the $(0, K)$-closeness threshold
$K \cdot 1 + K = 2 K$ reaches the edge length $1$ at $K = 1 / 2$. -/
theorem nonempty_alphaKEnd_binaryTree_half :
    (1 / 2 : ℝ) < 1 ∧
      Nonempty (AlphaKEnd binaryTreeRoot 0 (1 / 2) (univ : Set BinaryTreeVertex)) :=
  ⟨by norm_num, ⟨binaryTreeBranchEnd (1 / 2) le_rfl (fun _ ↦ false)⟩⟩

end Papers.arxiv_2606_12202
