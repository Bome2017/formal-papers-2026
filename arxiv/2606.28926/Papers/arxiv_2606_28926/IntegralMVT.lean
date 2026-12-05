module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2606_28926.Calculus

/-!
# Second-Derivative Test, Eigenvalue Continuity, and Multivariable Integral MVT

Proves the multivariable second-derivative test at interior local maxima, global strong-concavity
propagation along convex domains under $\sigma_{\min}(\nabla^2 \varphi) \ge c_2 > 0$, and the exact
multivariable integral mean-value theorem for gradients, replacing the invalid single-point vector
MVT for $K \ge 2$ in the proof of Theorem 1 of *A Theoretical Interpretation of In-Context Learning
via Probabilistic Modeling* (Zhenyu Liu, Huaze Tang, Shao-Lun Huang, `arXiv:2606.28926v1`).

## Main declarations

* `posSemidef_neg_hessian_of_isLocalMax`: $-\nabla^2 \varphi(\alpha^*) \succeq 0$ at an interior
  local maximum.
* `posSemidef_sub_of_minSingularValue_of_isLocalMax`: $-\nabla^2 \varphi(\alpha) \succeq c_2 I$ on
  all of an open convex set $\mathcal{A}$ when $\sigma_{\min}(\nabla^2 \varphi) \ge c_2 > 0$ and
  $\varphi$ attains an interior local maximum in $\mathcal{A}$.
* `integralHessian`, `integralHessian_mulVec_sub_eq_grad_sub`,
  `posSemidef_neg_integralHessian_sub`, `frobeniusNorm_integralHessian_sub_le`: exact integrated
  Hessian identity and perturbation bounds.
-/

@[expose] public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory
open scoped Real InnerProductSpace ContDiff BigOperators

/-- Second-derivative test at an interior local maximum: if $\varphi$ is differentiable with
continuous symmetric Hessian near a local maximum $\alpha^*$ on an open set $\mathcal{A}$, then
$-\nabla^2 \varphi(\alpha^*)$ is positive semidefinite. -/
theorem posSemidef_neg_hessian_of_isLocalMax {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜) {αStar : Fin K → ℝ} (hαStar : αStar ∈ 𝒜)
    (hMax : IsLocalMax φ αStar)
    (hdiff₀ : ∀ α ∈ 𝒜, DifferentiableAt ℝ φ α)
    (hdiff₁ : ∀ α ∈ 𝒜, ∀ j : Fin K, DifferentiableAt ℝ (partialDeriv j φ) α)
    (hcontH : ∀ j k : Fin K, ContinuousAt (fun α ↦ hessian φ α j k) αStar)
    (hSymm : (hessian φ αStar).IsSymm) :
    (-hessian φ αStar).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm.neg.eq, fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff]
  have hgrad0 : grad φ αStar = 0 := by
    ext k
    have hcont : Filter.Tendsto (fun t : ℝ ↦ Function.update αStar k t)
        (nhds (αStar k)) (nhds αStar) := by
      simpa only [Function.update_eq_self] using
        (_root_.hasDerivAt_update αStar k (αStar k)).continuousAt.tendsto
    have hloc1 : IsLocalMax (fun t : ℝ ↦ φ (Function.update αStar k t)) (αStar k) := by
      simpa only [IsLocalMax, IsMaxFilter, Function.update_eq_self] using hcont.eventually hMax
    have hd := hasDerivAt_update_of_differentiableAt k (hdiff₀ αStar hαStar)
    rw [grad_apply, ← hd.deriv]
    exact hloc1.deriv_eq_zero
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpen αStar hαStar
  obtain ⟨r', hr', hmax_ball⟩ := Metric.eventually_nhds_iff.mp hMax
  let ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  let q : (Fin K → ℝ) → ℝ := fun ξ ↦ v ⬝ᵥ (hessian φ ξ *ᵥ v)
  have hq_cont : ContinuousAt q αStar := by
    have hfun : q = fun ξ ↦ ∑ j : Fin K, ∑ k : Fin K, v j * (hessian φ ξ j k * v k) := by
      ext ξ; simp [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hfun]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun k _ ↦
        continuousAt_const.mul ((hcontH j k).mul continuousAt_const)
  by_contra hpos
  push Not at hpos
  obtain ⟨δ, hδ, hq_pos⟩ := Metric.continuousAt_iff.mp hq_cont (q αStar / 2) (half_pos hpos)
  let t : ℝ := min (ρ / (2 * (‖v‖ + 1))) (δ / (2 * (‖v‖ + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have htv_lt_ρ : ‖t • v‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht1 : t ≤ ρ / (2 * (‖v‖ + 1)) := min_le_left _ _
    have hden : 0 < 2 * (‖v‖ + 1) := by positivity
    calc t * ‖v‖ ≤ (ρ / (2 * (‖v‖ + 1))) * ‖v‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg v)
      _ < (ρ / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) := by
          apply mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) (div_pos hρ hden)
      _ = ρ := div_mul_cancel₀ ρ hden.ne'
  have htv_lt_δ : ‖t • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht2 : t ≤ δ / (2 * (‖v‖ + 1)) := min_le_right _ _
    have hden : 0 < 2 * (‖v‖ + 1) := by positivity
    calc t * ‖v‖ ≤ (δ / (2 * (‖v‖ + 1))) * ‖v‖ := mul_le_mul_of_nonneg_right ht2 (norm_nonneg v)
      _ < (δ / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) := by
          apply mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) (div_pos hδ hden)
      _ = δ := div_mul_cancel₀ δ hden.ne'
  have hseg_sub : ∀ ξ, MemLineSegment αStar (αStar + t • v) ξ → ξ ∈ 𝒜 := by
    intro ξ hξ
    rcases (memLineSegment_iff_add_smul_sub αStar (αStar + t • v) ξ).mp hξ with
      ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt (htv_lt_ρ.trans_le (min_le_left _ _))
  obtain ⟨ξ, hξ_seg, hTaylor⟩ := exists_memLineSegment_taylor_second_order_of_segment
    (fun ξ hξ ↦ hdiff₀ ξ (hseg_sub ξ hξ)) (fun ξ hξ j ↦ hdiff₁ ξ (hseg_sub ξ hξ) j)
  rw [hgrad0, zero_dotProduct, sub_zero, add_sub_cancel_left] at hTaylor
  have hle0 : φ (αStar + t • v) - φ αStar ≤ 0 := by
    have hd : dist (αStar + t • v) αStar < r' := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact htv_lt_ρ.trans_le (min_le_right _ _)
    linarith [hmax_ball hd]
  have hξ_dist : dist ξ αStar < δ := by
    rcases (memLineSegment_iff_add_smul_sub αStar (αStar + t • v) ξ).mp hξ_seg with
      ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt htv_lt_δ
  have hqξ_pos : 0 < q ξ := by
    have hclose := hq_pos hξ_dist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hquad_eq : (t • v) ⬝ᵥ (hessian φ ξ *ᵥ (t • v)) = t ^ 2 * q ξ := by
    simp only [q, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hquad_eq] at hTaylor
  have hpos_rhs : 0 < (1 / 2 : ℝ) * (t ^ 2 * q ξ) := by positivity
  linarith

/-- Minimum eigenvalue of a symmetric real $K \times K$ matrix ($K \ge 1$) via the Rayleigh
quotient infimum on the unit sphere, used to propagate positive definiteness along continuous paths
of symmetric matrices with singular values bounded below by $c_2 > 0$. -/
private noncomputable def minRayleigh {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin K) ↦ (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)) ''
    {v : EuclideanSpace ℝ (Fin K) | ‖v‖ = 1})

private lemma rayleigh_le_frobeniusNorm {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    {v : EuclideanSpace ℝ (Fin K)} (hv : ‖v‖ = 1) :
    |(WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)| ≤ frobeniusNorm A := by
  have h1 := abs_dotProduct_le_vecNorm_mul_vecNorm (WithLp.ofLp v) (A *ᵥ WithLp.ofLp v)
  have h2 := vecNorm_mulVec_le_frobeniusNorm_mul_vecNorm A (WithLp.ofLp v)
  have hnv : vecNorm (WithLp.ofLp v) = 1 := hv
  rw [hnv, one_mul] at h1
  rw [hnv, mul_one] at h2
  exact h1.trans h2

private lemma minRayleigh_le_of_norm_eq_one {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    {v : EuclideanSpace ℝ (Fin K)} (hv : ‖v‖ = 1) :
    minRayleigh A ≤ (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v) := by
  refine csInf_le ⟨-frobeniusNorm A, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact neg_le_of_abs_le (rayleigh_le_frobeniusNorm A hw)

private lemma le_minRayleigh_iff {K : ℕ} [NeZero K] (A : Matrix (Fin K) (Fin K) ℝ) (c : ℝ) :
    c ≤ minRayleigh A ↔
      ∀ v : EuclideanSpace ℝ (Fin K), ‖v‖ = 1 → c ≤ (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v) := by
  have hne : ({v : EuclideanSpace ℝ (Fin K) | ‖v‖ = 1}).Nonempty := by
    let e0 : Fin K → ℝ := Pi.single ⟨0, NeZero.pos K⟩ 1
    refine ⟨WithLp.toLp 2 e0, ?_⟩
    change ‖WithLp.toLp 2 e0‖ = 1
    rw [← vecNorm_eq_norm_toLp, vecNorm_def]
    simp [e0, Pi.single_apply]
  constructor
  · intro hc v hv; exact hc.trans (minRayleigh_le_of_norm_eq_one A hv)
  · intro h
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩; exact h v hv

private lemma abs_minRayleigh_sub_le_frobeniusNorm {K : ℕ} [NeZero K]
    (A B : Matrix (Fin K) (Fin K) ℝ) :
    |minRayleigh A - minRayleigh B| ≤ frobeniusNorm (A - B) := by
  have h1 : ∀ M N : Matrix (Fin K) (Fin K) ℝ,
      minRayleigh N - frobeniusNorm (M - N) ≤ minRayleigh M := by
    intro M N
    rw [le_minRayleigh_iff]
    intro v hv
    have hdiff : |(WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v) -
        (WithLp.ofLp v) ⬝ᵥ (N *ᵥ WithLp.ofLp v)| ≤ frobeniusNorm (M - N) := by
      have hsub : (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v) -
          (WithLp.ofLp v) ⬝ᵥ (N *ᵥ WithLp.ofLp v) =
          (WithLp.ofLp v) ⬝ᵥ ((M - N) *ᵥ WithLp.ofLp v) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      rw [hsub]
      exact rayleigh_le_frobeniusNorm (M - N) hv
    have hle := minRayleigh_le_of_norm_eq_one N hv
    linarith [(abs_le.mp hdiff).1]
  rw [abs_le]
  constructor
  · have := h1 A B; linarith
  · have := h1 B A
    rw [show B - A = -(A - B) by abel, frobeniusNorm_neg] at this
    linarith

private lemma le_abs_minRayleigh_of_isSymm {K : ℕ} [NeZero K]
    {A : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hSymm : A.IsSymm) (hsv : c₂ ≤ A.minSingularValue) :
    c₂ ≤ |minRayleigh A| := by
  let T := Matrix.toEuclideanLin A
  have hadj : LinearMap.adjoint T = T := by
    have h1 : Matrix.toEuclideanLin Aᴴ = LinearMap.adjoint T :=
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    rw [← h1, Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq]
  have hT_symm : T.IsSymmetric := by
    intro x y; rw [← LinearMap.adjoint_inner_left, hadj]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K := finrank_euclideanSpace_fin
  let b := hT_symm.eigenvectorBasis hn
  let μ := hT_symm.eigenvalues hn
  let last : Fin K := ⟨K - 1, Nat.sub_one_lt (NeZero.ne K)⟩
  have hinner_eq : ∀ x y : EuclideanSpace ℝ (Fin K),
      ⟪T x, y⟫_ℝ = (WithLp.ofLp y) ⬝ᵥ (A *ᵥ WithLp.ofLp x) := by
    intro x y; rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [T, mul_comm]
  have hmin_eq : minRayleigh A = μ last := by
    apply le_antisymm
    · have hbn : ‖b last‖ = 1 := b.norm_eq_one last
      have h1 := minRayleigh_le_of_norm_eq_one A hbn
      have heig : (WithLp.ofLp (b last)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b last)) = μ last := by
        rw [← hinner_eq, hT_symm.apply_eigenvectorBasis hn last, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hbn, one_pow, mul_one]
        rfl
      rwa [heig] at h1
    · rw [le_minRayleigh_iff]
      intro v hv
      have hv_mem : v ∈ b.spanIndices Set.univ := by
        rw [OrthonormalBasis.mem_spanIndices_iff]; simp
      have hle := hT_symm.le_re_inner_apply_self_of_mem_spanIndices hn (s := Set.univ)
        (c := μ last) (fun i _ ↦ hT_symm.eigenvalues_antitone hn (Nat.le_sub_one_of_lt i.isLt))
        hv_mem
      have hre : RCLike.re ⟪T v, v⟫_ℝ = (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v) := hinner_eq v v
      rw [hre, hv, one_pow, mul_one] at hle
      exact hle
  rw [hmin_eq]
  have hbn : ‖b last‖ = 1 := b.norm_eq_one last
  have hstretch := A.minSingularValue_mul_norm_le (b last)
  rw [hbn, mul_one] at hstretch
  have hTb : ‖T (b last)‖ = |μ last| := by
    rw [hT_symm.apply_eigenvectorBasis hn last, norm_smul, Real.norm_eq_abs, hbn, mul_one]
    rfl
  exact hsv.trans (hstretch.trans (le_of_eq hTb))

/-- **Global strong-concavity propagation**: if $\mathcal{A}$ is open and convex, $\varphi$ is
$C^2$-smooth on $\mathcal{A}$, $\alpha^* \in \mathcal{A}$ is a local maximum of $\varphi$, and
$\sigma_{\min}(\nabla^2 \varphi(\alpha)) \ge c_2 > 0$ for all $\alpha \in \mathcal{A}$, then
$-\nabla^2 \varphi(\alpha) \succeq c_2 I$ for EVERY $\alpha \in \mathcal{A}$. -/
theorem posSemidef_sub_of_minSingularValue_of_isLocalMax {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜) (hConv : Convex ℝ 𝒜)
    (hφ : ContDiffOn ℝ 2 φ 𝒜) {αStar : Fin K → ℝ} (hαStar : αStar ∈ 𝒜)
    (hMax : IsLocalMax φ αStar) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hsv : ∀ α ∈ 𝒜, c₂ ≤ (hessian φ α).minSingularValue)
    {α : Fin K → ℝ} (hα : α ∈ 𝒜) :
    (-hessian φ α - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef := by
  have hdiff₀ : ∀ β ∈ 𝒜, DifferentiableAt ℝ φ β :=
    fun β hβ ↦ (hφ.differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds hβ)
  have hpd1 : ∀ j : Fin K, ContDiffOn ℝ (0 + 1) (partialDeriv j φ) 𝒜 :=
    fun j ↦ contDiffOn_partialDeriv j hOpen hφ
  have hdiff₁ : ∀ β ∈ 𝒜, ∀ j : Fin K, DifferentiableAt ℝ (partialDeriv j φ) β :=
    fun β hβ j ↦ ((hpd1 j).differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds hβ)
  have hcontH : ∀ j k : Fin K, ContinuousOn (fun β ↦ hessian φ β j k) 𝒜 := by
    intro j k
    have hpd2 : ContDiffOn ℝ 0 (partialDeriv k (partialDeriv j φ)) 𝒜 :=
      contDiffOn_partialDeriv k hOpen (hpd1 j)
    exact hpd2.continuousOn
  have hSymm_all : ∀ β ∈ 𝒜, (-hessian φ β).IsSymm :=
    fun β hβ ↦ (isSymm_hessian_of_contDiffOn hOpen hφ hβ).neg
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    have h1 : (-hessian φ α - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).IsSymm :=
      (hSymm_all α hα).sub ((Matrix.isSymm_one).smul c₂)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h1.eq, fun v ↦ ?_⟩
  rcases eq_or_ne K 0 with rfl | hK
  · have hv0 : v = 0 := Subsingleton.elim v 0; simp [hv0]
  · have : NeZero K := ⟨hK⟩
    have hpsd0 : (-hessian φ αStar).PosSemidef :=
      posSemidef_neg_hessian_of_isLocalMax hOpen hαStar hMax hdiff₀ hdiff₁
        (fun j k ↦ (hcontH j k).continuousAt (hOpen.mem_nhds hαStar))
        (isSymm_hessian_of_contDiffOn hOpen hφ hαStar)
    let γ : ℝ → Fin K → ℝ := fun t ↦ (1 - t) • αStar + t • α
    let F : ℝ → ℝ := fun t ↦ minRayleigh (-hessian φ (γ t))
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ 𝒜 :=
      fun t ⟨ht0, ht1⟩ ↦ hConv hαStar hα (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
      intro t ht
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hH_cont : ∀ j k : Fin K,
          ContinuousWithinAt (fun s ↦ (-hessian φ (γ s)) j k) (Set.Icc 0 1) t := by
        intro j k
        have hcomp : ContinuousOn (fun s ↦ -(hessian φ (γ s) j k)) (Set.Icc 0 1) :=
          ((hcontH j k).comp hγ_cont.continuousOn hγ_mem).neg
        exact hcomp t ht
      have hFrob_tendsto : Filter.Tendsto
          (fun s ↦ frobeniusNorm (-hessian φ (γ s) - (-hessian φ (γ t))))
          (nhdsWithin t (Set.Icc 0 1)) (nhds 0) := by
        have hsum : Filter.Tendsto
            (fun s ↦ ∑ j : Fin K, ∑ k : Fin K,
              ((-hessian φ (γ s)) j k - (-hessian φ (γ t)) j k) ^ 2)
            (nhdsWithin t (Set.Icc 0 1)) (nhds 0) := by
          have h0 : (0 : ℝ) = ∑ _j : Fin K, ∑ _k : Fin K, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_finsetSum Finset.univ fun j _ ↦
            tendsto_finsetSum Finset.univ fun k _ ↦ ?_
          have hsub := (hH_cont j k).tendsto.sub
            (tendsto_const_nhds (x := (-hessian φ (γ t)) j k))
          simpa using hsub.pow 2
        simpa [frobeniusNorm_def] using hsum.sqrt
      obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hFrob_tendsto ε hε
      refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
      rw [Real.dist_eq]
      have hle := abs_minRayleigh_sub_le_frobeniusNorm (-hessian φ (γ s)) (-hessian φ (γ t))
      have hlt := hclose hs hst
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobeniusNorm_nonneg _)] at hlt
      exact hle.trans_lt hlt
    have hF0_nonneg : 0 ≤ F 0 := by
      have hγ0 : γ 0 = αStar := by simp [γ]
      change 0 ≤ minRayleigh (-hessian φ (γ 0))
      rw [hγ0, le_minRayleigh_iff]
      intro w _; exact hpsd0.dotProduct_mulVec_nonneg (WithLp.ofLp w)
    have hF_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, c₂ ≤ |F t| := by
      intro t ht
      refine le_abs_minRayleigh_of_isSymm (hSymm_all (γ t) (hγ_mem t ht)) ?_
      rw [minSingularValue_neg]
      exact hsv (γ t) (hγ_mem t ht)
    have hF0_pos : 0 < F 0 := by
      have h0 := hF_abs 0 ⟨le_rfl, zero_le_one⟩
      rw [abs_of_nonneg hF0_nonneg] at h0
      exact hc₂.trans_le h0
    have hF1_ge : c₂ ≤ F 1 := by
      by_contra hlt
      push Not at hlt
      have hF1_neg : F 1 ≤ -c₂ := by
        have h1 := hF_abs 1 ⟨zero_le_one, le_rfl⟩
        rcases le_or_gt 0 (F 1) with hnn | hneg
        · rw [abs_of_nonneg hnn] at h1; linarith
        · rw [abs_of_neg hneg] at h1; linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (F 1) (F 0) := ⟨by linarith, hF0_pos.le⟩
      obtain ⟨t, ht, hFt0⟩ := intermediate_value_Icc' zero_le_one hF_cont h0_mem
      have habs := hF_abs t ht
      rw [hFt0, abs_zero] at habs
      linarith
    have hγ1 : γ 1 = α := by simp [γ]
    change c₂ ≤ minRayleigh (-hessian φ (γ 1)) at hF1_ge
    rw [hγ1] at hF1_ge
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
    by_cases hv0 : vecNorm v = 0
    · have hv_eq : v = 0 := by
        have h2 : WithLp.toLp 2 v = 0 := norm_eq_zero.mp hv0
        exact congrArg WithLp.ofLp h2
      simp [hv_eq]
    · have hv_pos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm hv0)
      let u : EuclideanSpace ℝ (Fin K) := (vecNorm v)⁻¹ • WithLp.toLp 2 v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), ← vecNorm_eq_norm_toLp,
          inv_mul_cancel₀ hv_pos.ne']
      have hu_le := (le_minRayleigh_iff (-hessian φ α) c₂).mp hF1_ge u hu_norm
      have hu_eval : (WithLp.ofLp u) ⬝ᵥ ((-hessian φ α) *ᵥ WithLp.ofLp u) =
          ((vecNorm v)⁻¹) ^ 2 * (v ⬝ᵥ ((-hessian φ α) *ᵥ v)) := by
        have hu_of : WithLp.ofLp u = (vecNorm v)⁻¹ • v := rfl
        rw [hu_of, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
        ring
      rw [hu_eval] at hu_le
      have hvv : v ⬝ᵥ v = vecNorm v ^ 2 := by
        rw [sq_vecNorm, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hvv]
      have hmul := mul_le_mul_of_nonneg_right hu_le (sq_nonneg (vecNorm v))
      have hsimp : ((vecNorm v)⁻¹) ^ 2 * (v ⬝ᵥ ((-hessian φ α) *ᵥ v)) * vecNorm v ^ 2 =
          v ⬝ᵥ ((-hessian φ α) *ᵥ v) := by
        have hne : vecNorm v ≠ 0 := hv_pos.ne'
        field_simp [hne]
      linarith

/-- The integrated Jacobian/Hessian matrix along the line segment from $\alpha_0$ to $\alpha_1$:
$$\bar{H} = \int_0^1 \nabla^2 \varphi\bigl(\alpha_0 + t (\alpha_1 - \alpha_0)\bigr)\,\mathrm{d}t.$$
-/
noncomputable def integralHessian {K : ℕ} (φ : (Fin K → ℝ) → ℝ) (α₀ α₁ : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦ ∫ t in (0 : ℝ)..1, hessian φ (α₀ + t • (α₁ - α₀)) j k

/-- Entrywise evaluation of `integralHessian`. -/
@[simp] theorem integralHessian_apply {K : ℕ} (φ : (Fin K → ℝ) → ℝ) (α₀ α₁ : Fin K → ℝ)
    (j k : Fin K) :
    integralHessian φ α₀ α₁ j k = ∫ t in (0 : ℝ)..1, hessian φ (α₀ + t • (α₁ - α₀)) j k := rfl

/-- **Multivariable integral mean-value theorem for the gradient**: for a $C^2$ function $\varphi$
on an open convex set $\mathcal{A}$ and $\alpha_0, \alpha_1 \in \mathcal{A}$,
$$\nabla \varphi(\alpha_1) - \nabla \varphi(\alpha_0) =
  \left(\int_0^1 \nabla^2 \varphi\bigl(\alpha_0 + t (\alpha_1 - \alpha_0)\bigr)\,\mathrm{d}t\right)
  (\alpha_1 - \alpha_0).$$ -/
theorem integralHessian_mulVec_sub_eq_grad_sub {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜) (hConv : Convex ℝ 𝒜)
    (hφ : ContDiffOn ℝ 2 φ 𝒜) {α₀ α₁ : Fin K → ℝ} (h₀ : α₀ ∈ 𝒜) (h₁ : α₁ ∈ 𝒜) :
    integralHessian φ α₀ α₁ *ᵥ (α₁ - α₀) = grad φ α₁ - grad φ α₀ := by
  have hpd1 : ∀ j : Fin K, ContDiffOn ℝ (0 + 1) (partialDeriv j φ) 𝒜 :=
    fun j ↦ contDiffOn_partialDeriv j hOpen hφ
  have hdiff₁ : ∀ β ∈ 𝒜, ∀ j : Fin K, DifferentiableAt ℝ (partialDeriv j φ) β :=
    fun β hβ j ↦ ((hpd1 j).differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds hβ)
  have hcontH : ∀ j k : Fin K, ContinuousOn (fun β ↦ hessian φ β j k) 𝒜 :=
    fun j k ↦ (contDiffOn_partialDeriv k hOpen (hpd1 j)).continuousOn
  let v := α₁ - α₀
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, α₀ + t • v ∈ 𝒜 := by
    intro t ⟨ht0, ht1⟩
    have heq : α₀ + t • v = (1 - t) • α₀ + t • α₁ := by ext k; simp [v]; ring
    rw [heq]; exact hConv h₀ h₁ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hγ_cont : Continuous (fun t : ℝ ↦ α₀ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  ext j
  simp only [Matrix.mulVec, dotProduct, integralHessian_apply, Pi.sub_apply, grad_apply]
  have hint : ∀ k : Fin K, IntervalIntegrable
      (fun t : ℝ ↦ hessian φ (α₀ + t • v) j k * v k) volume 0 1 := by
    intro k
    have hcont : ContinuousOn (fun t : ℝ ↦ hessian φ (α₀ + t • v) j k * v k) (Set.Icc 0 1) :=
      ((hcontH j k).comp hγ_cont.continuousOn hγ_mem).mul continuousOn_const
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hsum_int :
      (∑ k : Fin K, (∫ t in (0 : ℝ)..1, hessian φ (α₀ + t • v) j k) * v k) =
        ∫ t in (0 : ℝ)..1, ∑ k : Fin K, hessian φ (α₀ + t • v) j k * v k := by
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ hint k)]
    refine Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_mul_const (v k) _).symm
  change (∑ k : Fin K, (∫ t in (0 : ℝ)..1, hessian φ (α₀ + t • v) j k) * v k) = _
  rw [hsum_int]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ partialDeriv j φ (α₀ + s • v))
        (∑ k : Fin K, hessian φ (α₀ + t • v) j k * v k) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa [dotProduct, grad_apply, hessian_apply] using
      hasDerivAt_line_eq_grad_dotProduct α₀ v t (hdiff₁ _ (hγ_mem t ht) j)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by
      convert IntervalIntegrable.sum Finset.univ fun k _ ↦ hint k using 1
      ext t; simp)
  simpa [v] using hftc

/-- Symmetry of the integrated Hessian `integralHessian φ α₀ α₁`. -/
theorem isSymm_integralHessian {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜) (hConv : Convex ℝ 𝒜)
    (hφ : ContDiffOn ℝ 2 φ 𝒜) {α₀ α₁ : Fin K → ℝ} (h₀ : α₀ ∈ 𝒜) (h₁ : α₁ ∈ 𝒜) :
    (integralHessian φ α₀ α₁).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, integralHessian_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hmem : α₀ + t • (α₁ - α₀) ∈ 𝒜 :=
    mem_of_memLineSegment hConv h₀ h₁ ((memLineSegment_iff_add_smul_sub α₀ α₁ _).mpr ⟨t, ht, rfl⟩)
  exact (isSymm_hessian_of_contDiffOn hOpen hφ hmem).apply j k

/-- If $-\nabla^2 \varphi(\xi) \succeq c_2 I$ along the line segment $[\alpha_0, \alpha_1]$, then
the negative integrated Hessian also satisfies $-\bar{H} \succeq c_2 I$. -/
theorem posSemidef_neg_integralHessian_sub {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜) (hConv : Convex ℝ 𝒜)
    (hφ : ContDiffOn ℝ 2 φ 𝒜) {α₀ α₁ : Fin K → ℝ} (h₀ : α₀ ∈ 𝒜) (h₁ : α₁ ∈ 𝒜) {c₂ : ℝ}
    (hlb : ∀ ξ, MemLineSegment α₀ α₁ ξ →
      (-hessian φ ξ - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef) :
    (-integralHessian φ α₀ α₁ - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef := by
  have hpd1 : ∀ j : Fin K, ContDiffOn ℝ (0 + 1) (partialDeriv j φ) 𝒜 :=
    fun j ↦ contDiffOn_partialDeriv j hOpen hφ
  have hcontH : ∀ j k : Fin K, ContinuousOn (fun β ↦ hessian φ β j k) 𝒜 :=
    fun j k ↦ (contDiffOn_partialDeriv k hOpen (hpd1 j)).continuousOn
  let v := α₁ - α₀
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, α₀ + t • v ∈ 𝒜 :=
    fun t ht ↦ mem_of_memLineSegment hConv h₀ h₁
      ((memLineSegment_iff_add_smul_sub α₀ α₁ _).mpr ⟨t, ht, rfl⟩)
  have hγ_cont : Continuous (fun t : ℝ ↦ α₀ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    have h1 : (-integralHessian φ α₀ α₁ - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).IsSymm :=
      (isSymm_integralHessian hOpen hConv hφ h₀ h₁).neg.sub ((Matrix.isSymm_one).smul c₂)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h1.eq, fun w ↦ ?_⟩
  have hint : ∀ j k : Fin K, IntervalIntegrable
      (fun t : ℝ ↦ w j * ((-hessian φ (α₀ + t • v) j k) * w k)) volume 0 1 := by
    intro j k
    have hcont : ContinuousOn
        (fun t : ℝ ↦ w j * ((-hessian φ (α₀ + t • v) j k) * w k)) (Set.Icc 0 1) :=
      continuousOn_const.mul ((((hcontH j k).comp hγ_cont.continuousOn hγ_mem).neg).mul
        continuousOn_const)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hquad : w ⬝ᵥ ((-integralHessian φ α₀ α₁) *ᵥ w) =
      ∫ t in (0 : ℝ)..1, w ⬝ᵥ ((-hessian φ (α₀ + t • v)) *ᵥ w) := by
    have hrhs : (fun t : ℝ ↦ w ⬝ᵥ ((-hessian φ (α₀ + t • v)) *ᵥ w)) =
        fun t ↦ ∑ j : Fin K, ∑ k : Fin K, w j * ((-hessian φ (α₀ + t • v) j k) * w k) := by
      ext t; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hrhs, intervalIntegral.integral_finsetSum]
    · simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, integralHessian_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (fun k _ ↦ hint j k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_neg]
    · intro j _
      convert IntervalIntegrable.sum Finset.univ fun k _ ↦ hint j k using 1
      ext t; simp
  have hcont_q :
      ContinuousOn (fun t : ℝ ↦ w ⬝ᵥ ((-hessian φ (α₀ + t • v)) *ᵥ w)) (Set.Icc 0 1) := by
    have hfun : (fun t : ℝ ↦ w ⬝ᵥ ((-hessian φ (α₀ + t • v)) *ᵥ w)) =
        fun t ↦ ∑ j : Fin K, ∑ k : Fin K, w j * ((-hessian φ (α₀ + t • v) j k) * w k) := by
      ext t; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hfun]
    exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun k _ ↦
      continuousOn_const.mul ((((hcontH j k).comp hγ_cont.continuousOn hγ_mem).neg).mul
        continuousOn_const)
  have hmono : c₂ * (w ⬝ᵥ w) ≤ ∫ t in (0 : ℝ)..1, w ⬝ᵥ ((-hessian φ (α₀ + t • v)) *ᵥ w) := by
    have hconst : ∫ _t in (0 : ℝ)..1, (c₂ * (w ⬝ᵥ w)) = c₂ * (w ⬝ᵥ w) := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hcont_q.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
    have hseg : MemLineSegment α₀ α₁ (α₀ + t • v) :=
      (memLineSegment_iff_add_smul_sub α₀ α₁ _).mpr ⟨t, ht, rfl⟩
    have hq := (hlb _ hseg).dotProduct_mulVec_nonneg w
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    exact hq
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
  rwa [hquad]

/-- Frobenius-norm bound between the integrated Hessian $\bar{H}$ on $[\alpha_0, \alpha_1]$ and
the endpoint Hessian $\nabla^2 \varphi(\alpha_1)$ under bounded third partial derivatives:
$$\|\bar{H} - \nabla^2 \varphi(\alpha_1)\|_{\mathrm{F}} \le
  c_3 K^{1.5} \|\alpha_1 - \alpha_0\|.$$ -/
theorem frobeniusNorm_integralHessian_sub_le {K : ℕ} {φ : (Fin K → ℝ) → ℝ}
    {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜) (hConv : Convex ℝ 𝒜)
    (hφ : ContDiffOn ℝ 3 φ 𝒜) {α₀ α₁ : Fin K → ℝ} (h₀ : α₀ ∈ 𝒜) (h₁ : α₁ ∈ 𝒜)
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (h₃ : ∀ ξ ∈ 𝒜, ∀ j k l : Fin K, |partialDeriv3 j k l φ ξ| ≤ c₃) :
    frobeniusNorm (integralHessian φ α₀ α₁ - hessian φ α₁) ≤
      c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (α₁ - α₀) := by
  have hφ2 : ContDiffOn ℝ (2 + 1) φ 𝒜 := hφ
  have hpd1 : ∀ j : Fin K, ContDiffOn ℝ (1 + 1) (partialDeriv j φ) 𝒜 :=
    fun j ↦ contDiffOn_partialDeriv j hOpen hφ2
  have hpd2 : ∀ j k : Fin K, ContDiffOn ℝ 1 (partialDeriv k (partialDeriv j φ)) 𝒜 :=
    fun j k ↦ contDiffOn_partialDeriv k hOpen (hpd1 j)
  let v := α₁ - α₀
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, α₀ + t • v ∈ 𝒜 :=
    fun t ht ↦ mem_of_memLineSegment hConv h₀ h₁
      ((memLineSegment_iff_add_smul_sub α₀ α₁ _).mpr ⟨t, ht, rfl⟩)
  have hγ_cont : Continuous (fun t : ℝ ↦ α₀ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hentry : ∀ j k : Fin K,
      |integralHessian φ α₀ α₁ j k - hessian φ α₁ j k| ≤ c₃ * vecL1Norm (α₁ - α₀) := by
    intro j k
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ hessian φ (α₀ + t • v) j k) volume 0 1 :=
      ((hpd2 j k).continuousOn.comp hγ_cont.continuousOn hγ_mem).intervalIntegrable_of_Icc
        zero_le_one
    have hsub : integralHessian φ α₀ α₁ j k - hessian φ α₁ j k =
        ∫ t in (0 : ℝ)..1, (hessian φ (α₀ + t • v) j k - hessian φ α₁ j k) := by
      rw [integralHessian_apply, intervalIntegral.integral_sub hint1 intervalIntegrable_const]
      simp [v]
    rw [hsub]
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖hessian φ (α₀ + t • v) j k - hessian φ α₁ j k‖ ≤ c₃ * vecL1Norm (α₁ - α₀) := by
      intro t ht
      rw [Real.norm_eq_abs, ← abs_neg, neg_sub]
      have hseg_mem : ∀ ζ, MemLineSegment (α₀ + t • v) α₁ ζ → ζ ∈ 𝒜 :=
        fun ζ hζ ↦ mem_of_memLineSegment hConv (hγ_mem t ht) h₁ hζ
      have h1 := abs_hessian_sub_le_of_segment j k
        (fun ζ hζ ↦ ((hpd2 j k).differentiableOn (by decide)).differentiableAt
          (hOpen.mem_nhds (hseg_mem ζ hζ)))
        (fun ζ hζ l ↦ h₃ ζ (hseg_mem ζ hζ) j k l)
      have hdiff_eq : α₁ - (α₀ + t • v) = (1 - t) • (α₁ - α₀) := by
        ext m; simp [v]; ring
      rw [hdiff_eq, vecL1Norm_smul, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
      have hle1 : (1 - t) * vecL1Norm (α₁ - α₀) ≤ vecL1Norm (α₁ - α₀) :=
        mul_le_of_le_one_left (vecL1Norm_nonneg _) (by linarith [ht.1])
      exact h1.trans (mul_le_mul_of_nonneg_left hle1 hc₃)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := c₃ * vecL1Norm (α₁ - α₀)) (fun t ht ↦ hbound t (by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩))
    simpa [Real.norm_eq_abs] using hnorm
  have hrhs_nonneg : 0 ≤ c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (α₁ - α₀) :=
    mul_nonneg (mul_nonneg hc₃ (Real.rpow_nonneg (Nat.cast_nonneg K) _)) (vecNorm_nonneg _)
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt; rw [sq_frobeniusNorm]
  have hsq : ∀ j k : Fin K,
      ((integralHessian φ α₀ α₁ - hessian φ α₁) j k) ^ 2 ≤
        (c₃ * Real.sqrt K * vecNorm (α₁ - α₀)) ^ 2 := by
    intro j k
    change (integralHessian φ α₀ α₁ j k - hessian φ α₁ j k) ^ 2 ≤ _
    rw [← sq_abs]
    have h1 := hentry j k
    have h2 : c₃ * vecL1Norm (α₁ - α₀) ≤ c₃ * (Real.sqrt K * vecNorm (α₁ - α₀)) :=
      mul_le_mul_of_nonneg_left (vecL1Norm_le_sqrt_mul_vecNorm (α₁ - α₀)) hc₃
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (by linarith)) 2
  calc ∑ j : Fin K, ∑ k : Fin K, ((integralHessian φ α₀ α₁ - hessian φ α₁) j k) ^ 2
      ≤ ∑ _j : Fin K, ∑ _k : Fin K, (c₃ * Real.sqrt K * vecNorm (α₁ - α₀)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hsq j k
    _ = (K : ℝ) * ((K : ℝ) * (c₃ * Real.sqrt K * vecNorm (α₁ - α₀)) ^ 2) := by simp
    _ = (c₃ * ((K : ℝ) * Real.sqrt K) * vecNorm (α₁ - α₀)) ^ 2 := by ring
    _ = (c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (α₁ - α₀)) ^ 2 := by rw [natCast_mul_sqrt_natCast]

end Papers.arxiv_2606_28926

end
