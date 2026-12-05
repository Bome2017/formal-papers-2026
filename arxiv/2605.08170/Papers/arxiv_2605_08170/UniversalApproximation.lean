module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Papers.arxiv_2605_08170.Defs
public import Papers.arxiv_2605_08170.SobolevFoundations
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Papers.arxiv_2605_08170.SobolevCompactness

/-!
# Universal Approximation for ReLU Neural Operators in Sobolev Norms

This module formalizes Section 3 (, Theorem 2 ,
`main.tex:161-213`) of `arXiv:2605.08170v2` under standard Lean axioms, building on
`FiniteRankNeuralOperator` from `Defs.lean`:

1. Truncating the input expansion `P_N(f) = ∑_{i=0}^N ⟪φ_i, f⟫ φ_i` uniformly on `K` so that
   `‖𝒢(f) - 𝒢(P_N(f))‖ < ε / 2`.
2. Projecting the reduced finite-dimensional map `c ↦ 𝒢(∑_{i=0}^N c_i φ_i)` onto the first
   `M + 1` output modes `{ψ_0, ..., ψ_M}` uniformly on the compact coefficient image `c_N(K)`.
3. Approximating the continuous modal coordinate functions `g_j(c) = ⟪ψ_j, 𝒢(∑_{i=0}^N c_i φ_i)⟫`
   uniformly on `c_N(K)` by a feedforward ReLU neural network (`not_isPolynomialFun_relu` +
   Pinkus's universal approximation theorem).

## Main declarations

* `Papers.arxiv_2605_08170.not_isPolynomialFun_relu`: proof that `NeuralNetwork.relu` is not
  realized by any real polynomial.
* `Papers.arxiv_2605_08170.uniform_tendsto_finiteProjection_of_isCompact`: uniform convergence of
  finite-rank orthogonal basis projections `b.finiteProjection N f → f` on compact subsets `K`.
* `Papers.arxiv_2605_08170.uniform_tendsto_comp_finiteProjection_of_isCompact`: uniform
  convergence of `𝒢 (bX.finiteProjection N f) → 𝒢 f` on compact subsets `K`.
* `Papers.arxiv_2605_08170.universal_approximation_hilbert`: Section 3 three-step universal
  approximation theorem for continuous operators between separable real Hilbert spaces.
* `Papers.arxiv_2605_08170.universal_approximation_sobolev_operator`: universal approximation
  theorem for continuous nonlinear operators `𝒢 : H^s(Ω₁) → H^t(Ω₂)` on compact sets
  `K ⊂ H^s(Ω₁)`.
* `Papers.arxiv_2605_08170.universal_approximation_sobolev_of_bounded_higher_order`: corollary
  for norm-bounded subsets `K_hi ⊂ H^{s'}(Ω₁)` (`s' > s + d₁ / 2`) over bounded Lipschitz
  domains `Ω₁`, deduced via Rellich–Kondrachov compactness.

## Source correspondence

* Section 3 (, Theorem 2 , eq. (1), `main.tex:161-213`):
  `not_isPolynomialFun_relu`, `uniform_tendsto_finiteProjection_of_isCompact`,
  `universal_approximation_hilbert`, `universal_approximation_sobolev_operator`,
  `universal_approximation_sobolev_of_bounded_higher_order`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace NNReal Topology

/-! ### Single-Hidden-Layer Basis Constructor -/

namespace FiniteRankNeuralOperator

/-- Construct a `FiniteRankNeuralOperator` from the first `N + 1` input basis elements of `bX`,
the first `M + 1` output basis elements of `bY`, and a single-hidden-layer network
`singleHiddenLayerMulti W₁ b₁ W₂`. -/
def ofBasisSingleHiddenLayer
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {N M H : ℕ} (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (b₁ : Fin H → ℝ)
    (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ) :
    FiniteRankNeuralOperator X Y where
  net := NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂
  encoder := fun i ↦ bX i.1
  decoder := fun j ↦ bY j.1

@[simp]
lemma inModes_ofBasisSingleHiddenLayer
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {N M H : ℕ} (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (b₁ : Fin H → ℝ)
    (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ) :
    (ofBasisSingleHiddenLayer bX bY W₁ b₁ W₂).inModes = N + 1 := by
  simp [inModes_def, ofBasisSingleHiddenLayer]

@[simp]
lemma outModes_ofBasisSingleHiddenLayer
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {N M H : ℕ} (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (b₁ : Fin H → ℝ)
    (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ) :
    (ofBasisSingleHiddenLayer bX bY W₁ b₁ W₂).outModes = M + 1 := by
  simp [outModes_def, ofBasisSingleHiddenLayer]

@[simp]
lemma paramCount_ofBasisSingleHiddenLayer
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {N M H : ℕ} (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (b₁ : Fin H → ℝ)
    (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ) :
    (ofBasisSingleHiddenLayer bX bY W₁ b₁ W₂).paramCount =
      H * (N + 1 + 1) + (M + 1) * (H + 1) := by
  simp [paramCount_def, ofBasisSingleHiddenLayer, NeuralNetwork.ANN.singleHiddenLayerMulti_def]

/-- Explicit modal expansion of `ofBasisSingleHiddenLayer bX bY W₁ b₁ W₂`. -/
theorem eval_ofBasisSingleHiddenLayer
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {N M H : ℕ} (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (b₁ : Fin H → ℝ)
    (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ) (f : X) :
    (ofBasisSingleHiddenLayer bX bY W₁ b₁ W₂).eval f =
      ∑ j : Fin (M + 1),
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize
          NeuralNetwork.relu (fun i : Fin (N + 1) ↦ ⟪bX i.1, f⟫_ℝ) j • bY j.1 := by
  rw [eval_apply]
  rfl

end FiniteRankNeuralOperator

/-! ### Non-Polynomiality of ReLU and Uniform Basis Projection -/

section Preliminaries

/-- The rectifier activation `NeuralNetwork.relu` (`x ↦ max x 0`) is not a polynomial function
on `ℝ`: any polynomial vanishing on `-ℕ` is identically zero, contradicting `relu 1 = 1`. -/
theorem not_isPolynomialFun_relu : ¬ NeuralNetwork.IsPolynomialFun NeuralNetwork.relu := by
  rw [NeuralNetwork.isPolynomialFun_iff]
  rintro ⟨p, hp⟩
  have hp0 : p = 0 := by
    by_contra hne
    have hroots : Set.range (fun n : ℕ ↦ -(n : ℝ)) ⊆ {x : ℝ | x ∈ p.roots} := by
      rintro _ ⟨n, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.mem_roots hne, Polynomial.IsRoot, hp]
      exact NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℝ)) :=
      fun m n hmn ↦ Nat.cast_injective (neg_injective hmn)
    exact (Set.infinite_range_of_injective hinj).mono hroots (Multiset.finite_toSet p.roots)
  have h1 : p.eval 1 = NeuralNetwork.relu 1 := hp 1
  rw [hp0, Polynomial.eval_zero, NeuralNetwork.relu_eq_self_of_nonneg zero_le_one] at h1
  exact zero_ne_one h1

/-- **Uniform Convergence of Basis Projections on Compact Sets (`Section 3`)**: for any
`ℕ`-indexed orthonormal `HilbertBasis` `b` of a real Hilbert space `H`, any compact set `K ⊂ H`,
and any `ε > 0`, there exists a truncation level `N : ℕ` such that `‖P_N(f) - f‖ < ε` for all
`f ∈ K`. -/
theorem uniform_tendsto_finiteProjection_of_isCompact
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) {K : Set H} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ f ∈ K, ‖b.finiteProjection N f - f‖ < ε := by
  classical
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 3) hε3
  let F : Finset H := hS_fin.toFinset
  have hN_ex : ∀ c ∈ F, ∃ Nc : ℕ, ∀ n ≥ Nc, ‖b.finiteProjection n c - c‖ < ε / 3 := by
    intro c _
    have hlim := Metric.tendsto_atTop.mp (b.tendsto_finiteProjection c) (ε / 3) hε3
    obtain ⟨Nc, hNc⟩ := hlim
    refine ⟨Nc, fun n hn ↦ ?_⟩
    simpa only [dist_eq_norm] using hNc n hn
  choose Nc hNc using hN_ex
  let N : ℕ := F.sup fun c ↦ if hc : c ∈ F then Nc c hc else 0
  refine ⟨N, fun f hfK ↦ ?_⟩
  have hf_mem : f ∈ ⋃ c ∈ S, Metric.ball c (ε / 3) := hS_cov hfK
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hf_mem
  obtain ⟨c, hcS, hfc⟩ := hf_mem
  have hcF : c ∈ F := hS_fin.mem_toFinset.mpr hcS
  have hle_N : Nc c hcF ≤ N := by
    have h1 := Finset.le_sup (f := fun x ↦ if hx : x ∈ F then Nc x hx else 0) hcF
    simpa [hcF] using h1
  have hproj_c : ‖b.finiteProjection N c - c‖ < ε / 3 := hNc c hcF N hle_N
  have hproj_diff : ‖b.finiteProjection N (f - c)‖ ≤ ‖f - c‖ := by
    refine ((b.finiteProjection N).le_opNorm (f - c)).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (b.norm_finiteProjection_le N)
  have hfc_norm : ‖f - c‖ < ε / 3 := by rwa [dist_eq_norm] at hfc
  have hdecomp :
      b.finiteProjection N f - f =
        b.finiteProjection N (f - c) + (b.finiteProjection N c - c) + (c - f) := by
    rw [map_sub]
    abel
  calc
    ‖b.finiteProjection N f - f‖
      = ‖b.finiteProjection N (f - c) + (b.finiteProjection N c - c) + (c - f)‖ := by
        rw [hdecomp]
    _ ≤ ‖b.finiteProjection N (f - c) + (b.finiteProjection N c - c)‖ + ‖c - f‖ :=
        norm_add_le _ _
    _ ≤ ‖b.finiteProjection N (f - c)‖ + ‖b.finiteProjection N c - c‖ + ‖c - f‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖f - c‖ + ‖b.finiteProjection N c - c‖ + ‖f - c‖ := by
        rw [norm_sub_rev c f]
        gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Uniform Continuity Along Finite-Rank Projections (`Section 3`, Step 1)**: if `𝒢 : X → Y` is
continuous and `K ⊂ X` is compact, then `𝒢(P_N(f)) → 𝒢(f)` uniformly for `f ∈ K`. -/
theorem uniform_tendsto_comp_finiteProjection_of_isCompact
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y]
    (bX : HilbertBasis ℕ ℝ X) {𝒢 : X → Y} (h𝒢 : Continuous 𝒢)
    {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ f ∈ K, ‖𝒢 (bX.finiteProjection N f) - 𝒢 f‖ < δ := by
  classical
  have hδ4 : 0 < δ / 4 := by linarith
  have hcont : ∀ f : X, ∃ r : ℝ, 0 < r ∧ ∀ x : X, dist x f < r → dist (𝒢 x) (𝒢 f) < δ / 4 :=
    fun f ↦ Metric.continuousAt_iff.mp h𝒢.continuousAt (δ / 4) hδ4
  choose r hr_pos hr_bound using hcont
  obtain ⟨S, _, hS_fin, hS_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun f hf ↦ Set.mem_iUnion₂.mpr ⟨f, hf, Metric.mem_ball_self (half_pos (hr_pos f))⟩)
  let F : Finset X := hS_fin.toFinset
  let ρ : ℝ := if hF : F.Nonempty then F.inf' hF (fun f ↦ r f / 2) else 1
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    split_ifs with hF
    · exact (Finset.lt_inf'_iff hF).mpr fun f _ ↦ half_pos (hr_pos f)
    · exact zero_lt_one
  obtain ⟨N, hN⟩ := uniform_tendsto_finiteProjection_of_isCompact bX hK hρ_pos
  refine ⟨N, fun x hxK ↦ ?_⟩
  have hx_mem : x ∈ ⋃ f ∈ S, Metric.ball f (r f / 2) := hS_cov hxK
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hx_mem
  obtain ⟨f, hfS, hxf⟩ := hx_mem
  have hfF : f ∈ F := hS_fin.mem_toFinset.mpr hfS
  have hF_ne : F.Nonempty := ⟨f, hfF⟩
  have hρ_le : ρ ≤ r f / 2 := by
    dsimp [ρ]
    split_ifs
    exact Finset.inf'_le (fun g ↦ r g / 2) hfF
  have hproj_x : dist (bX.finiteProjection N x) x < r f / 2 := by
    rw [dist_eq_norm]
    exact (hN x hxK).trans_le hρ_le
  have hproj_f : dist (bX.finiteProjection N x) f < r f := by
    calc
      dist (bX.finiteProjection N x) f
        ≤ dist (bX.finiteProjection N x) x + dist x f := dist_triangle _ _ _
      _ < r f / 2 + r f / 2 := add_lt_add hproj_x hxf
      _ = r f := add_halves _
  have hxf_lt : dist x f < r f := hxf.trans (half_lt_self (hr_pos f))
  have h1 : dist (𝒢 (bX.finiteProjection N x)) (𝒢 f) < δ / 4 :=
    hr_bound f (bX.finiteProjection N x) hproj_f
  have h2 : dist (𝒢 f) (𝒢 x) < δ / 4 := by
    rw [dist_comm]
    exact hr_bound f x hxf_lt
  rw [← dist_eq_norm]
  calc
    dist (𝒢 (bX.finiteProjection N x)) (𝒢 x)
      ≤ dist (𝒢 (bX.finiteProjection N x)) (𝒢 f) + dist (𝒢 f) (𝒢 x) := dist_triangle _ _ _
    _ < δ / 4 + δ / 4 := add_lt_add h1 h2
    _ = δ / 2 := by ring
    _ < δ := half_lt_self hδ

end Preliminaries

/-! ### Universal Approximation Theorems (`Section 3`, ) -/

section UniversalApproximation

/-- **Universal Approximation Theorem on Separable Real Hilbert Spaces (`Section 3`,
)**: given countable orthonormal bases `bX = {φ_k}_{k=0}^∞` of `X` and
`bY = {ψ_k}_{k=0}^∞` of `Y`, any continuous operator `𝒢 : X → Y`, any compact subset `K ⊂ X`,
and any `ε > 0`, there exist truncation ranks `N + 1, M + 1`, hidden width `H`, and ReLU network
parameters `(W₁, bias₁, W₂)` such that the finite-rank ReLU neural operator
`𝒢_θ(f) = ∑_{j=0}^M g_{j,θ}(⟪φ_0, f⟫, ..., ⟪φ_N, f⟫) ψ_j` satisfies
`‖𝒢(f) - 𝒢_θ(f)‖ < ε` uniformly for all `f ∈ K`. -/
theorem universal_approximation_hilbert
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {𝒢 : X → Y} (h𝒢 : Continuous 𝒢) {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M H : ℕ) (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (bias₁ : Fin H → ℝ)
      (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ),
      ∀ f ∈ K,
        ‖𝒢 f -
          (FiniteRankNeuralOperator.ofBasisSingleHiddenLayer bX bY W₁ bias₁ W₂).eval f‖ < ε := by
  have hε4 : 0 < ε / 4 := by linarith
  -- Step 1: Truncate the input basis expansion so `‖𝒢(P_N(f)) - 𝒢(f)‖ < ε / 2` on `K`.
  obtain ⟨N, hStep1⟩ :=
    uniform_tendsto_comp_finiteProjection_of_isCompact bX h𝒢 hK (half_pos hε)
  -- Step 2: Reduce `𝒢 ∘ P_N` to `F : ℝ^{N+1} → Y` and truncate the output expansion on `K_out`.
  let K_coord : Set (EuclideanSpace ℝ (Fin (N + 1))) := bX.coordinateCutoff N '' K
  have hK_coord : IsCompact K_coord := hK.image (bX.coordinateCutoff N).continuous
  let F : EuclideanSpace ℝ (Fin (N + 1)) → Y := fun c ↦ 𝒢 (bX.finiteInclusion N c)
  have hF : Continuous F := h𝒢.comp (bX.finiteInclusion N).continuous
  let K_out : Set Y := F '' K_coord
  have hK_out : IsCompact K_out := hK_coord.image hF
  obtain ⟨M, hStep2⟩ := uniform_tendsto_finiteProjection_of_isCompact bY hK_out hε4
  -- Step 3: Approximate the continuous modal functions `g_j(c) = ⟪ψ_j, F(c)⟫` on `K_coord`
  -- by a multi-output single-hidden-layer ReLU neural network.
  let g : EuclideanSpace ℝ (Fin (N + 1)) → (Fin (M + 1) → ℝ) :=
    fun c j ↦ bY.repr (F c) j.1
  have hg_cont : ∀ j : Fin (M + 1), ContinuousOn (fun c ↦ g c j) K_coord := by
    intro j
    have heq : (fun c ↦ g c j) = fun c ↦ ⟪bY j.1, F c⟫_ℝ := by
      ext c
      exact bY.repr_apply_apply (F c) j.1
    rw [heq]
    exact (continuous_const.inner hF).continuousOn
  obtain ⟨H, W₁, bias₁, W₂, hNN⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      NeuralNetwork.continuous_relu not_isPolynomialFun_relu hK_coord hg_cont hε4
  refine ⟨N, M, H, W₁, bias₁, W₂, fun f hfK ↦ ?_⟩
  let 𝒢_θ := FiniteRankNeuralOperator.ofBasisSingleHiddenLayer bX bY W₁ bias₁ W₂
  let c : EuclideanSpace ℝ (Fin (N + 1)) := bX.coordinateCutoff N f
  have hc_mem : c ∈ K_coord := ⟨f, hfK, rfl⟩
  have hFc : F c = 𝒢 (bX.finiteProjection N f) := by
    dsimp [F, c]
    rw [bX.finiteInclusion_coordinateCutoff]
  have hc_coords : (fun i : Fin (N + 1) ↦ ⟪bX i.1, f⟫_ℝ) = c.ofLp := by
    ext i
    have h1 : c i = bX.repr f i.1 := bX.coordinateCutoff_apply N f i
    rw [← bX.repr_apply_apply f i.1, ← h1]
  let Δ : EuclideanSpace ℝ (Fin (M + 1)) :=
    WithLp.toLp 2 (fun j : Fin (M + 1) ↦
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ bias₁ W₂).realize
        NeuralNetwork.relu c.ofLp j) -
    WithLp.toLp 2 (g c)
  have hΔ_norm : ‖Δ‖ < ε / 4 := (hNN c hc_mem).1
  have hdiff_out : 𝒢_θ.eval f - bY.finiteProjection M (F c) = bY.finiteInclusion M Δ := by
    rw [FiniteRankNeuralOperator.eval_ofBasisSingleHiddenLayer, hc_coords,
      bY.finiteProjection_apply, bY.finiteInclusion_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Δ, g, sub_smul]
  have hStep3 : ‖bY.finiteProjection M (F c) - 𝒢_θ.eval f‖ < ε / 4 := by
    rw [norm_sub_rev, hdiff_out, (bY.finiteInclusion M).norm_map]
    exact hΔ_norm
  have hStep1' : ‖𝒢 f - 𝒢 (bX.finiteProjection N f)‖ < ε / 2 := by
    rw [norm_sub_rev]
    exact hStep1 f hfK
  have hStep2' : ‖𝒢 (bX.finiteProjection N f) - bY.finiteProjection M (F c)‖ < ε / 4 := by
    rw [← hFc, norm_sub_rev]
    exact hStep2 (F c) ⟨c, hc_mem, rfl⟩
  have htri :
      𝒢 f - 𝒢_θ.eval f =
        (𝒢 f - 𝒢 (bX.finiteProjection N f)) +
        (𝒢 (bX.finiteProjection N f) - bY.finiteProjection M (F c)) +
        (bY.finiteProjection M (F c) - 𝒢_θ.eval f) := by
    abel
  calc
    ‖𝒢 f - 𝒢_θ.eval f‖
      = ‖(𝒢 f - 𝒢 (bX.finiteProjection N f)) +
          (𝒢 (bX.finiteProjection N f) - bY.finiteProjection M (F c)) +
          (bY.finiteProjection M (F c) - 𝒢_θ.eval f)‖ := by rw [htri]
    _ ≤ ‖(𝒢 f - 𝒢 (bX.finiteProjection N f)) +
          (𝒢 (bX.finiteProjection N f) - bY.finiteProjection M (F c))‖ +
        ‖bY.finiteProjection M (F c) - 𝒢_θ.eval f‖ := norm_add_le _ _
    _ ≤ ‖𝒢 f - 𝒢 (bX.finiteProjection N f)‖ +
        ‖𝒢 (bX.finiteProjection N f) - bY.finiteProjection M (F c)‖ +
        ‖bY.finiteProjection M (F c) - 𝒢_θ.eval f‖ := by
      gcongr
      exact norm_add_le _ _
    _ < ε / 2 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

/-- Existential corollary of `universal_approximation_hilbert` packaged directly as a
`FiniteRankNeuralOperator X Y`. -/
theorem exists_finiteRankNeuralOperator_approx
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {𝒢 : X → Y} (h𝒢 : Continuous 𝒢) {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒢_θ : FiniteRankNeuralOperator X Y, ∀ f ∈ K, ‖𝒢 f - 𝒢_θ.eval f‖ < ε := by
  obtain ⟨N, M, H, W₁, bias₁, W₂, happrox⟩ :=
    universal_approximation_hilbert bX bY h𝒢 hK hε
  exact ⟨FiniteRankNeuralOperator.ofBasisSingleHiddenLayer bX bY W₁ bias₁ W₂, happrox⟩

/-- **Universal Approximation in Sobolev Norms With Fixed Orthonormal Bases (`Section 3`,
)**: given fixed orthonormal bases `b₁` of `H^s(Ω₁)` and `b₂` of `H^t(Ω₂)`,
any continuous operator `𝒢 : H^s(Ω₁) → H^t(Ω₂)`, any compact set `K ⊂ H^s(Ω₁)`, and any `ε > 0`,
there exists a finite-rank ReLU neural operator `𝒢_θ` built from `b₁` and `b₂` such that
`‖𝒢(f) - 𝒢_θ(f)‖_{H^t(Ω₂)} < ε` for all `f ∈ K`. -/
theorem universal_approximation_sobolev_operator_of_basis
    {d₁ d₂ : ℕ} {Ω₁ : Opens (EuclideanSpace ℝ (Fin d₁))}
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin d₂))} {s t : ℕ}
    (b₁ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₁ s))
    (b₂ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₂ t))
    {𝒢 : HilbertSobolevSpace Ω₁ s → HilbertSobolevSpace Ω₂ t}
    (h𝒢 : Continuous 𝒢) {K : Set (HilbertSobolevSpace Ω₁ s)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M H : ℕ) (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (bias₁ : Fin H → ℝ)
      (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ),
      ∀ f ∈ K,
        ‖𝒢 f -
          (FiniteRankNeuralOperator.ofBasisSingleHiddenLayer b₁ b₂ W₁ bias₁ W₂).eval f‖ < ε :=
  universal_approximation_hilbert b₁ b₂ h𝒢 hK hε

/-- **Universal Approximation in Sobolev Norms (`Section 3`, )**:
for nonempty open domains `Ω₁ ⊆ ℝ^{d₁}` and `Ω₂ ⊆ ℝ^{d₂}` (`d₁, d₂ > 0`), any continuous
nonlinear operator `𝒢 : H^s(Ω₁) → H^t(Ω₂)`, any compact subset `K ⊂ H^s(Ω₁)`, and any `ε > 0`,
there exist countable orthonormal bases `b₁` of `H^s(Ω₁)` and `b₂` of `H^t(Ω₂)` and a finite-rank
ReLU neural operator `𝒢_θ` such that `‖𝒢(f) - 𝒢_θ(f)‖_{H^t(Ω₂)} < ε` uniformly on `K`. -/
theorem universal_approximation_sobolev_operator
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin d₁))}
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin d₂))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin d₁))).Nonempty)
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin d₂))).Nonempty)
    {s t : ℕ} {𝒢 : HilbertSobolevSpace Ω₁ s → HilbertSobolevSpace Ω₂ t}
    (h𝒢 : Continuous 𝒢) {K : Set (HilbertSobolevSpace Ω₁ s)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (b₁ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₁ s))
      (b₂ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₂ t))
      (N M H : ℕ) (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (bias₁ : Fin H → ℝ)
      (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ),
      ∀ f ∈ K,
        ‖𝒢 f -
          (FiniteRankNeuralOperator.ofBasisSingleHiddenLayer b₁ b₂ W₁ bias₁ W₂).eval f‖ < ε := by
  obtain ⟨b₁⟩ := exists_nat_hilbertBasis_hilbertSobolevSpace hd₁ hne₁ s
  obtain ⟨b₂⟩ := exists_nat_hilbertBasis_hilbertSobolevSpace hd₂ hne₂ t
  obtain ⟨N, M, H, W₁, bias₁, W₂, happrox⟩ :=
    universal_approximation_sobolev_operator_of_basis b₁ b₂ h𝒢 hK hε
  exact ⟨b₁, b₂, N, M, H, W₁, bias₁, W₂, happrox⟩

private lemma pos_dim_of_isBoundedLipschitzDomain'
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) : 0 < d := by
  rcases (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).2 with ⟨_, _, hLip⟩
  exact (MeasureTheory.hasLipschitzBoundary_iff.mp hLip).1

/-- **Universal Approximation on Bounded Higher-Order Sobolev Sets (`Section 2.2` & `Section 3`)**:
if `Ω₁ ⊆ ℝ^{d₁}` is a nonempty bounded Lipschitz domain, `s' > s + d₁ / 2`, and
`K_hi ⊂ H^{s'}(Ω₁)` is norm-bounded, then `K = closure (sobolevEmbedL hle '' K_hi)` is compact in
`H^s(Ω₁)` by Rellich–Kondrachov compactness, so every continuous operator
`𝒢 : H^s(Ω₁) → H^t(Ω₂)` is uniformly approximated within `ε > 0` on `K` by a finite-rank ReLU
neural operator. -/
theorem universal_approximation_sobolev_of_bounded_higher_order
    {d₁ d₂ : ℕ} (hd₂ : 0 < d₂)
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin d₁))}
    (hΩ₁ : MeasureTheory.IsBoundedLipschitzDomain
      (Ω₁ : Set (EuclideanSpace ℝ (Fin d₁))))
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin d₁))).Nonempty)
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin d₂))}
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin d₂))).Nonempty)
    {s s' t : ℕ} (hss' : (s : ℝ) + (d₁ : ℝ) / 2 < (s' : ℝ))
    {𝒢 : HilbertSobolevSpace Ω₁ s → HilbertSobolevSpace Ω₂ t}
    (h𝒢 : Continuous 𝒢)
    {K_hi : Set (HilbertSobolevSpace Ω₁ s')} (hK_hi : Bornology.IsBounded K_hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (hle : s ≤ s')
      (b₁ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₁ s))
      (b₂ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₂ t))
      (N M H : ℕ) (W₁ : Matrix (Fin H) (Fin (N + 1)) ℝ) (bias₁ : Fin H → ℝ)
      (W₂ : Matrix (Fin (M + 1)) (Fin H) ℝ),
      ∀ f ∈ closure (sobolevEmbedL hle '' K_hi),
        ‖𝒢 f -
          (FiniteRankNeuralOperator.ofBasisSingleHiddenLayer b₁ b₂ W₁ bias₁ W₂).eval f‖ < ε := by
  have hd₁ : 0 < d₁ := pos_dim_of_isBoundedLipschitzDomain' hΩ₁
  obtain ⟨hle, hcompOp⟩ := rellich_kondrachov_compact_embedding hΩ₁ hss'
  obtain ⟨R, hR⟩ := hK_hi.subset_closedBall (0 : HilbertSobolevSpace Ω₁ s')
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := by positivity
  have hsub_ball : K_hi ⊆ Metric.closedBall (0 : HilbertSobolevSpace Ω₁ s') R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hK_ball : IsCompact
      (closure (sobolevEmbedL (Ω := Ω₁) hle '' Metric.closedBall 0 R')) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall _ hR'_pos).mp hcompOp
  have hK : IsCompact (closure (sobolevEmbedL hle '' K_hi)) :=
    IsCompact.of_isClosed_subset hK_ball isClosed_closure
      (closure_mono (Set.image_mono hsub_ball))
  obtain ⟨b₁, b₂, N, M, H, W₁, bias₁, W₂, happrox⟩ :=
    universal_approximation_sobolev_operator hd₁ hd₂ hne₁ hne₂ h𝒢 hK hε
  exact ⟨hle, b₁, b₂, N, M, H, W₁, bias₁, W₂, happrox⟩

end UniversalApproximation

end Papers.arxiv_2605_08170
