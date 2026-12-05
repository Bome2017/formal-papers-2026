module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, "Optimal Online Discrepancy
   Minimization in Linear Time", arXiv:2607.04388, https://arxiv.org/abs/2607.04388. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2607_04388.TripletWalk
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Real

/-!
# Online Prefix Discrepancy and Offline Komlós Bound (Section 3, Theorem 2 and Corollary 3)

Formalization of Section 3 of Ishaq Aden-Ali, *Optimal Online Discrepancy Minimization in Linear
Time* (`arXiv:2607.04388`):

- `prefixSubspace`: the subspace `E_t = span {v_0, ..., v_{t-1}} ⊆ ℝ^d` with dimension
  `d_t ≤ min(d, t)` and orthogonal projection `P_t = (prefixSubspace v t).starProjection`.
- `prefixSum_hasSubgaussianMGF` and `prefixSum_mgf_le`: the `3`-subgaussian MGF bound (`eq:holder`)
  `E[exp(⟪S_t, θ⟫)] ≤ exp(9 ‖P_t θ‖₂² / 2)` derived from Theorem 1 and Hölder's inequality via
  Mathlib's `HasSubgaussianMGF.add`.
- `sum_norm_sq_starProjection_single`: the projection trace identity
  `∑_{k=1}^d ‖P_t e_k‖₂² = dim E_t`.
- `exp_neg_div_le_mul_exp_neg`: the elementary bound `exp(-x/a) ≤ a * exp(-x)` for `0 < a ≤ 1`
  and `x ≥ 1`.
- `prefixSum_linfNorm_tail_bound`: the dimension-free tail bound
  `Pr(‖S_t‖_∞ > u) ≤ 2 d_t exp(-u² / 18)` for `u ≥ √18`.
- `prefix_discrepancy`: Theorem 2 (`thm:prefix_discrepancy`), proving that for `1 ≤ T` and
  `δ ∈ (0, 1/2)`, with probability at least `1 - δ`,
  `max_{1 ≤ t ≤ T} ‖∑_{i=1}^t ε_i v_i‖_∞ ≤ √(18 log(2 T² / δ))`, in `O(dT)` real-RAM time.
- `offline_komlos`: Corollary 3 (`cor:offline_komlos`), proving the linear-time algorithmic
  Banaszczyk–Komlós bound `‖A ε‖_∞ ≤ √(18 log(2 min(d, T) / δ))` with probability at least `1 - δ`.
- `headline_nonvacuity_witness`: non-degenerate intended-domain witness (`d = 2, T = 3, δ = 1/4`)
  jointly inhabiting all main theorem hypotheses.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_04388

/-! ## Prefix subspaces, orthogonal projections, and trace identity -/

/-- Subspace `E_t = span {v_i | i < t} ⊆ ℝ^d` spanned by the first `t` arriving vectors. -/
noncomputable def prefixSubspace {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ ((Finset.univ.filter (fun i : Fin T ↦ i.1 < t.1)).image v :
    Set (EuclideanSpace ℝ (Fin d)))

/-- Every prefix sum `S_t = ∑_{i < t} ε_i v_i` lies in `prefixSubspace v t`. -/
theorem tripletPrefixSum_mem_prefixSubspace {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) (ω : GaussianTripletSpace d T) :
    tripletPrefixSum v t ω ∈ prefixSubspace v t := by
  refine Fin.inductionOn t ?_ ?_
  · rw [tripletPrefixSum_zero]
    exact Submodule.zero_mem _
  · intro i ih
    rw [tripletPrefixSum_succ]
    have hmono : prefixSubspace v i.castSucc ≤ prefixSubspace v i.succ := by
      unfold prefixSubspace
      refine Submodule.span_mono ?_
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx ⊢
      rcases hx with ⟨j, hj, rfl⟩
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_succ] at hj ⊢
      omega
    have hvi : v i ∈ prefixSubspace v i.succ := by
      unfold prefixSubspace
      refine Submodule.subset_span ?_
      rw [Finset.mem_coe]
      refine Finset.mem_image_of_mem v ?_
      simp [Fin.val_succ]
    exact Submodule.add_mem _ (hmono ih) (Submodule.smul_mem _ _ hvi)

/-- `dim E_t ≤ d`. -/
theorem finrank_prefixSubspace_le_dim {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) : Module.finrank ℝ (prefixSubspace v t) ≤ d := by
  calc
    Module.finrank ℝ (prefixSubspace v t) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.finrank_le _
    _ = d := finrank_euclideanSpace_fin

/-- `dim E_t ≤ t`. -/
theorem finrank_prefixSubspace_le_step {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) : Module.finrank ℝ (prefixSubspace v t) ≤ t.1 := by
  classical
  set s : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ.filter (fun i : Fin T ↦ i.1 < t.1)).image v
  have h1 : Module.finrank ℝ (Submodule.span ℝ (s : Set (EuclideanSpace ℝ (Fin d)))) ≤
      (s : Set (EuclideanSpace ℝ (Fin d))).toFinset.card :=
    finrank_span_le_card (s : Set (EuclideanSpace ℝ (Fin d)))
  rw [Finset.toFinset_coe] at h1
  have h2 : s.card ≤ (Finset.univ.filter (fun i : Fin T ↦ i.1 < t.1)).card :=
    Finset.card_image_le
  have h3 : (Finset.univ.filter (fun i : Fin T ↦ i.1 < t.1)).card ≤ (Finset.range t.1).card := by
    refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hi ⊢
      exact hi
    · intro i _ j _ hij
      exact Fin.ext hij
  rw [Finset.card_range] at h3
  exact le_trans h1 (le_trans h2 h3)

/-- `dim E_t ≤ min d T`. -/
theorem finrank_prefixSubspace_le_min {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) : Module.finrank ℝ (prefixSubspace v t) ≤ min d T :=
  le_min (finrank_prefixSubspace_le_dim v t)
    (le_trans (finrank_prefixSubspace_le_step v t) (Nat.le_of_lt_succ t.2))

/-- Since `S_t ∈ E_t`, projecting `θ` onto `E_t` preserves the inner product `⟪S_t, θ⟫`. -/
theorem inner_tripletPrefixSum_eq_starProjection {d T : ℕ} (v : Fin T → EuclideanSpace ℝ (Fin d))
    (t : Fin (T + 1)) (ω : GaussianTripletSpace d T) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪tripletPrefixSum v t ω, θ⟫ =
      ⟪tripletPrefixSum v t ω, (prefixSubspace v t).starProjection θ⟫ := by
  have horth : θ - (prefixSubspace v t).starProjection θ ∈ (prefixSubspace v t)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal θ
  have hzero : ⟪tripletPrefixSum v t ω, θ - (prefixSubspace v t).starProjection θ⟫ = 0 :=
    horth _ (tripletPrefixSum_mem_prefixSubspace v t ω)
  rw [inner_sub_right] at hzero
  linarith

/-- **Projection trace identity**: for any subspace `U ⊆ ℝ^d`,
`∑_{k : Fin d} ‖P_U e_k‖₂² = dim U`. -/
theorem sum_norm_sq_starProjection_single {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∑ k : Fin d, ‖U.starProjection (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 =
      (Module.finrank ℝ U : ℝ) := by
  let b := stdOrthonormalBasis ℝ U
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖U.starProjection x‖ ^ 2 =
        ∑ r : Fin (Module.finrank ℝ U), ⟪(b r : EuclideanSpace ℝ (Fin d)), x⟫ ^ 2 := by
    intro x
    have hproj : U.starProjection x =
        ∑ r : Fin (Module.finrank ℝ U),
          ⟪(b r : EuclideanSpace ℝ (Fin d)), x⟫ • (b r : EuclideanSpace ℝ (Fin d)) := by
      rw [b.starProjection_eq_sum_rankOne]
      simp [InnerProductSpace.rankOne_apply]
    rw [hproj, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum]
    have hortho : ∀ r' : Fin (Module.finrank ℝ U),
        ⟪⟪(b r : EuclideanSpace ℝ (Fin d)), x⟫ • (b r : EuclideanSpace ℝ (Fin d)),
         ⟪(b r' : EuclideanSpace ℝ (Fin d)), x⟫ • (b r' : EuclideanSpace ℝ (Fin d))⟫ =
        if r = r' then ⟪(b r : EuclideanSpace ℝ (Fin d)), x⟫ ^ 2 else 0 := by
      intro r'
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have hb_inner : ⟪(b r : EuclideanSpace ℝ (Fin d)), (b r' : EuclideanSpace ℝ (Fin d))⟫ =
          if r = r' then 1 else 0 := by
        have hsub : ⟪(b r : EuclideanSpace ℝ (Fin d)), (b r' : EuclideanSpace ℝ (Fin d))⟫ =
            ⟪b r, b r'⟫ := rfl
        rw [hsub]
        exact orthonormal_iff_ite.mp b.orthonormal r r'
      rw [hb_inner]
      split_ifs with hrr'
      · subst hrr'; ring
      · ring
    simp_rw [hortho]
    simp
  simp_rw [hnorm_sq]
  rw [Finset.sum_comm]
  have hcoord : ∀ r : Fin (Module.finrank ℝ U),
      ∑ k : Fin d, ⟪(b r : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single k (1 : ℝ)⟫ ^ 2 = 1 := by
    intro r
    have hsingle : ∀ k : Fin d,
        ⟪(b r : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single k (1 : ℝ)⟫ =
          (b r : EuclideanSpace ℝ (Fin d)) k := fun k ↦ by
      rw [EuclideanSpace.inner_single_right]
      simp
    simp_rw [hsingle]
    have hnorm : ‖(b r : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
        ∑ k : Fin d, ((b r : EuclideanSpace ℝ (Fin d)) k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [← hnorm]
    have hunit : ‖(b r : EuclideanSpace ℝ (Fin d))‖ = 1 := b.orthonormal.1 r
    rw [hunit, one_pow]
  simp_rw [hcoord]
  simp

/-! ## Subgaussian MGF bound (`eq:holder`) and single-step $\ell_\infty$ tail bound -/

/-- A standard Gaussian vector projected onto `u` is `‖u‖²`-subgaussian. -/
private theorem hasSubgaussianMGF_inner_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {G : Ω → EuclideanSpace ℝ (Fin d)}
    (hG : HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasSubgaussianMGF (fun ω ↦ ⟪G ω, u⟫) (‖u‖₊ ^ 2) P := by
  have hlaw : HasLaw (fun ω ↦ ⟪G ω, u⟫) (gaussianReal 0 (‖u‖₊ ^ 2)) P := by
    have hcomm : (fun ω ↦ ⟪G ω, u⟫) = (fun x ↦ ⟪u, x⟫) ∘ G := by
      funext ω; exact real_inner_comm _ _
    have hf : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) := by fun_prop
    refine ⟨?_, ?_⟩
    · rw [hcomm]
      exact hf.comp_aemeasurable hG.aemeasurable
    · rw [hcomm, ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hG.aemeasurable,
        hG.map_eq, stdGaussian_map_inner u]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 (‖u‖₊ ^ 2)) := by
      apply integrable_exp_mul_gaussianReal
    rw [← hlaw.map_eq] at hint
    exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp hint
  · have hmgf : mgf (fun ω ↦ ⟪G ω, u⟫) P t = mgf id (gaussianReal 0 (‖u‖₊ ^ 2)) t := by
      rw [← hlaw.map_eq]
      unfold mgf
      symm
      exact integral_map hlaw.aemeasurable (by fun_prop)
    rw [hmgf, mgf_id_gaussianReal]
    simp

/-- **Subgaussian MGF bound (`eq:holder`)**: every prefix sum `S_t` is `3`-subgaussian along the
projected direction `P_t θ`, i.e., `HasSubgaussianMGF (⟪S_t, θ⟫) (9 * ‖P_t θ‖²)` under
`gaussianTripletMeasure d T`. -/
theorem prefixSum_hasSubgaussianMGF {d T : ℕ} {v : Fin T → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i : Fin T, ‖v i‖ ≤ 1) (t : Fin (T + 1)) (θ : EuclideanSpace ℝ (Fin d)) :
    HasSubgaussianMGF (fun ω ↦ ⟪tripletPrefixSum v t ω, θ⟫)
      (9 * ‖(prefixSubspace v t).starProjection θ‖₊ ^ 2) (gaussianTripletMeasure d T) := by
  set u := (prefixSubspace v t).starProjection θ
  have h0 : HasSubgaussianMGF (fun ω ↦ ⟪tripletState v t ω 0, u⟫) (‖u‖₊ ^ 2)
      (gaussianTripletMeasure d T) :=
    hasSubgaussianMGF_inner_of_hasLaw_stdGaussian (tripletState_hasLaw_stdGaussian hv t 0) u
  have h1 : HasSubgaussianMGF (fun ω ↦ ⟪tripletState v t ω 1, u⟫) (‖u‖₊ ^ 2)
      (gaussianTripletMeasure d T) :=
    hasSubgaussianMGF_inner_of_hasLaw_stdGaussian (tripletState_hasLaw_stdGaussian hv t 1) u
  have h2 : HasSubgaussianMGF (fun ω ↦ ⟪tripletState v t ω 2, u⟫) (‖u‖₊ ^ 2)
      (gaussianTripletMeasure d T) :=
    hasSubgaussianMGF_inner_of_hasLaw_stdGaussian (tripletState_hasLaw_stdGaussian hv t 2) u
  have h01 := h0.add h1
  have h012 := h01.add h2
  have hparam : (((‖u‖₊ ^ 2).sqrt + (‖u‖₊ ^ 2).sqrt) ^ 2).sqrt + (‖u‖₊ ^ 2).sqrt = 3 * ‖u‖₊ := by
    have hsq1 : (‖u‖₊ ^ 2).sqrt = ‖u‖₊ := NNReal.sqrt_sq ‖u‖₊
    rw [hsq1]
    have hsq2 : ((‖u‖₊ + ‖u‖₊) ^ 2).sqrt = ‖u‖₊ + ‖u‖₊ := NNReal.sqrt_sq (‖u‖₊ + ‖u‖₊)
    rw [hsq2]
    ring
  have hparam_sq : ((((‖u‖₊ ^ 2).sqrt + (‖u‖₊ ^ 2).sqrt) ^ 2).sqrt + (‖u‖₊ ^ 2).sqrt) ^ 2 =
      9 * ‖u‖₊ ^ 2 := by
    rw [hparam]; ring
  rw [hparam_sq] at h012
  refine h012.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_tripletPrefixSum_eq_starProjection v t ω θ,
    tripletPrefixSum_eq_sum_tripletState v t ω, inner_add_left, inner_add_left]

/-- **Equation (`eq:holder`)**: `E[exp(⟪S_t, θ⟫)] ≤ exp(9 * ‖P_t θ‖₂² / 2)`. -/
theorem prefixSum_mgf_le {d T : ℕ} {v : Fin T → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i : Fin T, ‖v i‖ ≤ 1) (t : Fin (T + 1)) (θ : EuclideanSpace ℝ (Fin d)) :
    mgf (fun ω ↦ ⟪tripletPrefixSum v t ω, θ⟫) (gaussianTripletMeasure d T) 1 ≤
      Real.exp (9 * ‖(prefixSubspace v t).starProjection θ‖ ^ 2 / 2) := by
  have h := (prefixSum_hasSubgaussianMGF hv t θ).mgf_le 1
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, coe_nnNorm, one_pow,
    mul_one] using h

/-- Elementary inequality used in Section 3 (line 659): `exp(-x / a) ≤ a * exp(-x)` for
`0 < a ≤ 1` and `1 ≤ x`. -/
theorem exp_neg_div_le_mul_exp_neg {a x : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hx : 1 ≤ x) :
    Real.exp (-x / a) ≤ a * Real.exp (-x) := by
  have hy1 : 1 ≤ 1 / a := (one_le_div ha0).mpr ha1
  have h1 : 1 / a ≤ Real.exp (1 / a - 1) := by
    linarith [Real.add_one_le_exp (1 / a - 1)]
  have h2 : Real.exp (1 / a - 1) ≤ Real.exp (x * (1 / a - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : 1 / a ≤ Real.exp (x * (1 / a - 1)) := le_trans h1 h2
  have hpos : 0 < a * Real.exp (-x / a) := mul_pos ha0 (Real.exp_pos _)
  have hmul : (1 / a) * (a * Real.exp (-x / a)) ≤
      Real.exp (x * (1 / a - 1)) * (a * Real.exp (-x / a)) :=
    mul_le_mul_of_nonneg_right h3 hpos.le
  have hlhs : (1 / a) * (a * Real.exp (-x / a)) = Real.exp (-x / a) := by
    field_simp
  have hrhs : Real.exp (x * (1 / a - 1)) * (a * Real.exp (-x / a)) = a * Real.exp (-x) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring
  linarith

/-- Single-step dimension-free $\ell_\infty$ tail bound (Section 3, lines 657 and 676):
for any `t : Fin (T + 1)` and `u ≥ √18`,
`Pr(‖S_t‖_∞ > u) ≤ 2 * (dim E_t) * exp(-u² / 18)`. -/
theorem prefixSum_linfNorm_tail_bound {d T : ℕ} {v : Fin T → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i : Fin T, ‖v i‖ ≤ 1) (t : Fin (T + 1)) {u : ℝ} (hu : Real.sqrt 18 ≤ u) :
    (gaussianTripletMeasure d T).real {ω | u < linfNorm (tripletPrefixSum v t ω)} ≤
      2 * (Module.finrank ℝ (prefixSubspace v t) : ℝ) * Real.exp (-u ^ 2 / 18) := by
  have hu0 : 0 ≤ u := le_trans (Real.sqrt_nonneg 18) hu
  have hu_sq : 18 ≤ u ^ 2 := by
    have hsq : Real.sqrt 18 ^ 2 = 18 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 18]
  set P := gaussianTripletMeasure d T
  set E_t := prefixSubspace v t
  -- Step 1: Decompose `{u < ‖S_t‖_∞}` into the union over `k : Fin d` of `{u < |S_t k|}`.
  have hunion : {ω | u < linfNorm (tripletPrefixSum v t ω)} =
      ⋃ k : Fin d, {ω | u < |(tripletPrefixSum v t ω) k|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lt_linfNorm_iff hu0]
  rw [hunion]
  have h1 : P.real (⋃ k : Fin d, {ω | u < |(tripletPrefixSum v t ω) k|}) ≤
      ∑ k : Fin d, P.real {ω | u < |(tripletPrefixSum v t ω) k|} :=
    measureReal_iUnion_fintype_le _
  -- Step 2: Bound each coordinate tail by `2 * ‖P_t e_k‖² * exp(-u² / 18)`.
  have hcoord : ∀ k : Fin d,
      P.real {ω | u < |(tripletPrefixSum v t ω) k|} ≤
        2 * ‖E_t.starProjection (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 *
          Real.exp (-u ^ 2 / 18) := by
    intro k
    set ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
    set pek : EuclideanSpace ℝ (Fin d) := E_t.starProjection ek
    have hinner_eq : ∀ ω, (tripletPrefixSum v t ω) k = ⟪tripletPrefixSum v t ω, ek⟫ := fun ω ↦ by
      rw [EuclideanSpace.inner_single_right]
      simp
    by_cases hpek : pek = 0
    · have hzero : ∀ ω, (tripletPrefixSum v t ω) k = 0 := fun ω ↦ by
        rw [hinner_eq ω, inner_tripletPrefixSum_eq_starProjection v t ω ek]
        change ⟪tripletPrefixSum v t ω, pek⟫ = 0
        rw [hpek, inner_zero_right]
      have hempty : {ω | u < |(tripletPrefixSum v t ω) k|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hzero ω, abs_zero]
        linarith
      rw [hempty, measureReal_empty]
      positivity
    · have hnorm_pos : 0 < ‖pek‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpek)
      have hnorm_le1 : ‖pek‖ ^ 2 ≤ 1 := by
        have h1 : ‖pek‖ ≤ ‖E_t.starProjection‖ * ‖ek‖ :=
          ContinuousLinearMap.le_opNorm E_t.starProjection ek
        have h2 : ‖E_t.starProjection‖ ≤ 1 := Submodule.starProjection_norm_le E_t
        have h3 : ‖ek‖ = 1 := by simp [ek]
        have h4 : ‖pek‖ ≤ 1 := by nlinarith [norm_nonneg pek]
        nlinarith [norm_nonneg pek]
      have hsplit : {ω | u < |(tripletPrefixSum v t ω) k|} ⊆
          {ω | u ≤ ⟪tripletPrefixSum v t ω, ek⟫} ∪ {ω | u ≤ ⟪tripletPrefixSum v t ω, -ek⟫} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union, hinner_eq ω, inner_neg_right] at hω ⊢
        rcases lt_abs.mp hω with hlt | hlt
        · exact Or.inl hlt.le
        · exact Or.inr (by linarith)
      have hsub1 : P.real {ω | u < |(tripletPrefixSum v t ω) k|} ≤
          P.real {ω | u ≤ ⟪tripletPrefixSum v t ω, ek⟫} +
          P.real {ω | u ≤ ⟪tripletPrefixSum v t ω, -ek⟫} :=
        le_trans (measureReal_mono hsplit) (measureReal_union_le _ _)
      have hpos_tail : P.real {ω | u ≤ ⟪tripletPrefixSum v t ω, ek⟫} ≤
          Real.exp (-u ^ 2 / (18 * ‖pek‖ ^ 2)) := by
        have htail := (prefixSum_hasSubgaussianMGF hv t ek).measure_ge_le hu0
        have hden : (2 : ℝ) * ((9 * ‖pek‖₊ ^ 2 : ℝ≥0) : ℝ) = 18 * ‖pek‖ ^ 2 := by
          push_cast; ring
        rw [← hden]
        exact htail
      have hneg_tail : P.real {ω | u ≤ ⟪tripletPrefixSum v t ω, -ek⟫} ≤
          Real.exp (-u ^ 2 / (18 * ‖pek‖ ^ 2)) := by
        have htail := (prefixSum_hasSubgaussianMGF hv t (-ek)).measure_ge_le hu0
        have hneg_norm : ‖E_t.starProjection (-ek)‖₊ = ‖pek‖₊ := by
          rw [map_neg, nnNorm_neg]
        rw [hneg_norm] at htail
        have hden : (2 : ℝ) * ((9 * ‖pek‖₊ ^ 2 : ℝ≥0) : ℝ) = 18 * ‖pek‖ ^ 2 := by
          push_cast; ring
        rw [← hden]
        exact htail
      have hexp_bound : Real.exp (-u ^ 2 / (18 * ‖pek‖ ^ 2)) ≤
          ‖pek‖ ^ 2 * Real.exp (-u ^ 2 / 18) := by
        have hrewrite : -u ^ 2 / (18 * ‖pek‖ ^ 2) = -(u ^ 2 / 18) / ‖pek‖ ^ 2 := by ring
        have hrewrite2 : -u ^ 2 / 18 = -(u ^ 2 / 18) := by ring
        rw [hrewrite, hrewrite2]
        exact exp_neg_div_le_mul_exp_neg hnorm_pos hnorm_le1 (by linarith)
      linarith
  -- Step 3: Sum over `k : Fin d` and apply the trace identity `∑ ‖P_t e_k‖² = dim E_t`.
  calc
    P.real (⋃ k : Fin d, {ω | u < |(tripletPrefixSum v t ω) k|})
        ≤ ∑ k : Fin d, P.real {ω | u < |(tripletPrefixSum v t ω) k|} := h1
    _ ≤ ∑ k : Fin d,
          2 * ‖E_t.starProjection (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 *
            Real.exp (-u ^ 2 / 18) :=
        Finset.sum_le_sum fun k _ ↦ hcoord k
    _ = 2 * (∑ k : Fin d, ‖E_t.starProjection (EuclideanSpace.single k (1 : ℝ))‖ ^ 2) *
          Real.exp (-u ^ 2 / 18) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = 2 * (Module.finrank ℝ E_t : ℝ) * Real.exp (-u ^ 2 / 18) := by
        rw [sum_norm_sq_starProjection_single]

/-! ## Theorem 2 (`thm:prefix_discrepancy`) and Corollary 3 (`cor:offline_komlos`) -/

private lemma sqrt_eighteen_le_sqrt_log {M δ : ℝ} (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.sqrt 18 ≤ Real.sqrt (18 * Real.log (2 * M / δ)) := by
  have hgt4 : (4 : ℝ) < 2 * M / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith
  have hexp1 : Real.exp 1 < 2 * M / δ :=
    lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) hgt4
  have hlog : 1 ≤ Real.log (2 * M / δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1.le
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Theorem 2 (`thm:prefix_discrepancy`)**: Fix `1 ≤ T` and vectors `v_0, ..., v_{T-1} ∈ ℝ^d`
with `‖v_t‖₂ ≤ 1`. For any `δ ∈ (0, 1/2)`, Algorithm 2 produces online signs `ε_t ∈ {-1, 1}` such
that, with probability at least `1 - δ`, every prefix sum satisfies
`‖∑_{i < t} ε_i v_i‖_∞ ≤ √(18 log(2 T² / δ))`. Moreover, Algorithm 2 runs in `O(dT)` real-RAM
operations (`≤ 116 * d * T` for `1 ≤ d`). -/
theorem prefix_discrepancy {d T : ℕ} (hT : 1 ≤ T) (v : Fin T → EuclideanSpace ℝ (Fin d))
    (hv : ∀ t : Fin T, ‖v t‖ ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∀ ω : GaussianTripletSpace d T, ∀ t : Fin T, tripletSign v t ω ∈ ({-1, 1} : Set ℤ)) ∧
    1 - δ ≤ (gaussianTripletMeasure d T).real
      {ω | ∀ t : Fin (T + 1),
        linfNorm (tripletPrefixSum v t ω) ≤ Real.sqrt (18 * Real.log (2 * (T : ℝ) ^ 2 / δ))} ∧
    (∀ ω : GaussianTripletSpace d T,
      (gaussianTripletWalkProg v).eval (RealRAMOp.honest ω) =
        (fun t : Fin T ↦ tripletSign v t ω, tripletPrefixSum v (Fin.last T) ω)) ∧
    (1 ≤ d → ∀ oracle : {ι : Type} → RealRAMOp ι → ι,
      (gaussianTripletWalkProg v).countQueries oracle ≤ 116 * (d * T)) := by
  refine ⟨fun ω t ↦ (tripletSign_mem_pm_one hv t ω).2, ?_,
    fun ω ↦ gaussianTripletWalkProg_eval_honest ω v,
    fun hd oracle ↦ gaussianTripletWalkProg_countQueries_linear oracle hd hT v⟩
  set P := gaussianTripletMeasure d T
  set u : ℝ := Real.sqrt (18 * Real.log (2 * (T : ℝ) ^ 2 / δ))
  have hT_real : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have hu : Real.sqrt 18 ≤ u := sqrt_eighteen_le_sqrt_log hT_real hδ0 hδ1
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have harg_pos : 0 < 2 * (T : ℝ) ^ 2 / δ := by positivity
  have hlog_ge1 : 1 ≤ Real.log (2 * (T : ℝ) ^ 2 / δ) := by
    have hgt4 : (4 : ℝ) < 2 * (T : ℝ) ^ 2 / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) hgt4).le
  have hu_sq : u ^ 2 = 18 * Real.log (2 * (T : ℝ) ^ 2 / δ) :=
    Real.sq_sqrt (by linarith)
  -- Step 1: Bound the bad event by a union bound over `t : Fin T` (using `S_0 = 0`).
  set good : Set (GaussianTripletSpace d T) :=
    {ω | ∀ t : Fin (T + 1), linfNorm (tripletPrefixSum v t ω) ≤ u}
  have hgood_meas : MeasurableSet good := by
    have heq : good = ⋂ t : Fin (T + 1), {ω | linfNorm (tripletPrefixSum v t ω) ≤ u} := by
      ext ω; simp [good]
    rw [heq]
    refine MeasurableSet.iInter fun t ↦
      measurableSet_le ((measurable_linfNorm d).comp (measurable_tripletPrefixSum v t))
        measurable_const
  have hcompl_eq : goodᶜ = ⋃ t : Fin T, {ω | u < linfNorm (tripletPrefixSum v t.succ ω)} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, good]
    push Not
    constructor
    · rintro ⟨t, ht⟩
      refine Fin.cases ?_ ?_ t ht
      · intro h0
        exfalso
        rw [tripletPrefixSum_zero, linfNorm_zero] at h0
        linarith
      · intro s hs
        exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨s.succ, hs⟩
  have hbad : P.real goodᶜ ≤ δ := by
    rw [hcompl_eq]
    calc
      P.real (⋃ t : Fin T, {ω | u < linfNorm (tripletPrefixSum v t.succ ω)})
          ≤ ∑ t : Fin T, P.real {ω | u < linfNorm (tripletPrefixSum v t.succ ω)} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ t : Fin T,
            2 * (Module.finrank ℝ (prefixSubspace v t.succ) : ℝ) * Real.exp (-u ^ 2 / 18) :=
          Finset.sum_le_sum fun t _ ↦ prefixSum_linfNorm_tail_bound hv t.succ hu
      _ ≤ ∑ _t : Fin T, 2 * (T : ℝ) * Real.exp (-u ^ 2 / 18) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hdim : (Module.finrank ℝ (prefixSubspace v t.succ) : ℝ) ≤ (T : ℝ) := by
            exact_mod_cast le_trans (finrank_prefixSubspace_le_step v t.succ)
              (Nat.succ_le_of_lt t.2)
          gcongr
      _ = 2 * (T : ℝ) ^ 2 * Real.exp (-u ^ 2 / 18) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = δ := by
          have hexp : Real.exp (-u ^ 2 / 18) = (2 * (T : ℝ) ^ 2 / δ)⁻¹ := by
            rw [hu_sq, show -(18 * Real.log (2 * (T : ℝ) ^ 2 / δ)) / 18 =
                -Real.log (2 * (T : ℝ) ^ 2 / δ) by ring,
              Real.exp_neg, Real.exp_log harg_pos]
          rw [hexp]
          field_simp
  -- Step 2: Convert `P.real goodᶜ ≤ δ` into `1 - δ ≤ P.real good`.
  have hcompl_real : P.real goodᶜ = 1 - P.real good := by
    rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hgood_meas,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

/-- Explicit maximum-over-prefixes form of Theorem 2 (`thm:prefix_discrepancy`, eq. (1)):
for `1 ≤ T` and `δ ∈ (0, 1/2)`, with probability at least `1 - δ`,
`max_{t ∈ Fin T} ‖∑_{i ≤ t} ε_i v_i‖_∞ ≤ √(18 log(2 T² / δ))`. -/
theorem prefix_discrepancy_sup' {d T : ℕ} (hT : 1 ≤ T) (v : Fin T → EuclideanSpace ℝ (Fin d))
    (hv : ∀ t : Fin T, ‖v t‖ ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 - δ ≤ (gaussianTripletMeasure d T).real
      {ω | (Finset.univ : Finset (Fin T)).sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
          (fun t ↦ linfNorm (tripletPrefixSum v t.succ ω)) ≤
        Real.sqrt (18 * Real.log (2 * (T : ℝ) ^ 2 / δ))} := by
  have hmain := (prefix_discrepancy hT v hv hδ0 hδ1).2.1
  refine le_trans hmain (measureReal_mono fun ω hω ↦ ?_)
  exact Finset.sup'_le _ _ fun (t : Fin T) _ ↦ hω t.succ

/-- Extract the `j`-th column of a matrix `A : Matrix (Fin d) (Fin T) ℝ` as a vector in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matrixCol {d T : ℕ} (A : Matrix (Fin d) (Fin T) ℝ) (j : Fin T) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ A i j)

/-- Offline Komlós sign vector `ε = (ε_0, ..., ε_{T-1})` obtained by feeding the columns of `A`
into Algorithm 2 (`Gaussian-Triplet-Walk`). -/
noncomputable def offlineKomlosSigns {d T : ℕ} (A : Matrix (Fin d) (Fin T) ℝ)
    (ω : GaussianTripletSpace d T) : Fin T → ℤ :=
  fun t ↦ tripletSign (matrixCol A) t ω

/-- Unit-cost real-RAM program for Corollary 3 (`cor:offline_komlos`), running Algorithm 2 on the
columns of `A` and returning the sign vector `ε ∈ {-1, 1}^T`. -/
noncomputable def offlineKomlosProg {d T : ℕ} (A : Matrix (Fin d) (Fin T) ℝ) :
    Cslib.FreeM RealRAMOp (Fin T → ℤ) :=
  Prod.fst <$> gaussianTripletWalkProg (matrixCol A)

/-- The final sum of Algorithm 2 on the columns of `A` equals the matrix-vector product `A *ᵥ ε`. -/
theorem ofLp_tripletPrefixSum_matrixCol {d T : ℕ} (A : Matrix (Fin d) (Fin T) ℝ)
    (ω : GaussianTripletSpace d T) :
    WithLp.ofLp (tripletPrefixSum (matrixCol A) (Fin.last T) ω) =
      A.mulVec (fun t : Fin T ↦ (offlineKomlosSigns A ω t : ℝ)) := by
  ext i
  rw [tripletPrefixSum_last]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    matrixCol, Matrix.mulVec, dotProduct, offlineKomlosSigns]
  refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

/-- **Corollary 3 (`cor:offline_komlos`)**: Let `A ∈ ℝ^{d × T}` (`1 ≤ d, 1 ≤ T`) be a matrix whose
columns have $\ell_2$ norm at most `1`. Feeding the columns of `A` into Algorithm 2 outputs signs
`ε ∈ {-1, 1}^T` such that, for any `δ ∈ (0, 1/2)`, with probability at least `1 - δ`,
`‖A ε‖_∞ ≤ √(18 log(2 min(d, T) / δ))`. Moreover, the algorithm runs in `O(dT)` real-RAM
operations (`≤ 116 * d * T`). -/
theorem offline_komlos {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T) (A : Matrix (Fin d) (Fin T) ℝ)
    (hA : ∀ j : Fin T, ‖matrixCol A j‖ ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∀ ω : GaussianTripletSpace d T, ∀ t : Fin T, offlineKomlosSigns A ω t ∈ ({-1, 1} : Set ℤ)) ∧
    1 - δ ≤ (gaussianTripletMeasure d T).real
      {ω | ‖A.mulVec (fun t : Fin T ↦ (offlineKomlosSigns A ω t : ℝ))‖ ≤
        Real.sqrt (18 * Real.log (2 * (min d T : ℝ) / δ))} ∧
    (∀ ω : GaussianTripletSpace d T,
      (offlineKomlosProg A).eval (RealRAMOp.honest ω) = offlineKomlosSigns A ω) ∧
    (∀ oracle : {ι : Type} → RealRAMOp ι → ι,
      (offlineKomlosProg A).countQueries oracle ≤ 116 * (d * T)) := by
  refine ⟨fun ω t ↦ (tripletSign_mem_pm_one hA t ω).2, ?_, ?_, ?_⟩
  · set P := gaussianTripletMeasure d T
    set u : ℝ := Real.sqrt (18 * Real.log (2 * (min d T : ℝ) / δ))
    have hmin1 : (1 : ℝ) ≤ (min d T : ℝ) := by
      have : 1 ≤ min d T := le_min hd hT
      exact_mod_cast this
    have hu : Real.sqrt 18 ≤ u := sqrt_eighteen_le_sqrt_log hmin1 hδ0 hδ1
    have harg_pos : 0 < 2 * (min d T : ℝ) / δ := by positivity
    have hlog_ge1 : 1 ≤ Real.log (2 * (min d T : ℝ) / δ) := by
      have hgt4 : (4 : ℝ) < 2 * (min d T : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1)
        (lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) hgt4).le
    have hu_sq : u ^ 2 = 18 * Real.log (2 * (min d T : ℝ) / δ) :=
      Real.sq_sqrt (by linarith)
    set good : Set (GaussianTripletSpace d T) :=
      {ω | ‖A.mulVec (fun t : Fin T ↦ (offlineKomlosSigns A ω t : ℝ))‖ ≤ u}
    have hnorm_eq : ∀ ω, ‖A.mulVec (fun t : Fin T ↦ (offlineKomlosSigns A ω t : ℝ))‖ =
        linfNorm (tripletPrefixSum (matrixCol A) (Fin.last T) ω) := fun ω ↦ by
      rw [← ofLp_tripletPrefixSum_matrixCol A ω, linfNorm_eq_norm_ofLp]
    have hgood_eq : good = {ω | linfNorm (tripletPrefixSum (matrixCol A) (Fin.last T) ω) ≤ u} := by
      ext ω; simp [good, hnorm_eq]
    have hgood_meas : MeasurableSet good := by
      rw [hgood_eq]
      exact measurableSet_le
        ((measurable_linfNorm d).comp (measurable_tripletPrefixSum (matrixCol A) (Fin.last T)))
        measurable_const
    have hcompl_eq : goodᶜ =
        {ω | u < linfNorm (tripletPrefixSum (matrixCol A) (Fin.last T) ω)} := by
      ext ω; simp [hgood_eq, not_le]
    have hbad : P.real goodᶜ ≤ δ := by
      rw [hcompl_eq]
      calc
        P.real {ω | u < linfNorm (tripletPrefixSum (matrixCol A) (Fin.last T) ω)}
            ≤ 2 * (Module.finrank ℝ (prefixSubspace (matrixCol A) (Fin.last T)) : ℝ) *
                Real.exp (-u ^ 2 / 18) :=
            prefixSum_linfNorm_tail_bound hA (Fin.last T) hu
        _ ≤ 2 * (min d T : ℝ) * Real.exp (-u ^ 2 / 18) := by
            have hdim : (Module.finrank ℝ (prefixSubspace (matrixCol A) (Fin.last T)) : ℝ) ≤
                (min d T : ℝ) := by
              have hle := finrank_prefixSubspace_le_min (matrixCol A) (Fin.last T)
              exact_mod_cast hle
            gcongr
        _ = δ := by
            have hexp : Real.exp (-u ^ 2 / 18) = (2 * (min d T : ℝ) / δ)⁻¹ := by
              rw [hu_sq, show -(18 * Real.log (2 * (min d T : ℝ) / δ)) / 18 =
                  -Real.log (2 * (min d T : ℝ) / δ) by ring,
                Real.exp_neg, Real.exp_log harg_pos]
            rw [hexp]
            field_simp
    have hcompl_real : P.real goodᶜ = 1 - P.real good := by
      rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hgood_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  · intro ω
    simp only [offlineKomlosProg, Cslib.FreeM.eval_map, gaussianTripletWalkProg_eval_honest]
    rfl
  · intro oracle
    simp only [offlineKomlosProg, Cslib.FreeM.countQueries_map]
    exact gaussianTripletWalkProg_countQueries_linear oracle hd hT (matrixCol A)

/-! ## Non-degenerate intended-domain joint non-vacuity witness -/

/-- Non-degenerate `2 × 3` matrix with unit-norm non-collinear columns `(1, 0)`, `(0, 1)`, and
`(3/5, 4/5)`, jointly inhabiting all hypotheses of `three_gaussians`, `prefix_discrepancy`, and
`offline_komlos` at `d = 2, T = 3, δ = 1/4`. -/
noncomputable def witnessMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => 0
    | 0, 1 => 0
    | 1, 1 => 1
    | 0, 2 => 3 / 5
    | _, _ => 4 / 5

/-- Non-vacuity witness confirming all standing hypotheses of Theorems 1–2 and Corollary 3 hold
jointly on the concrete non-degenerate `2 × 3` matrix `witnessMatrix` with `δ = 1/4`. -/
theorem headline_nonvacuity_witness :
    (∀ j : Fin 3, ‖matrixCol witnessMatrix j‖ = 1) ∧
    (matrixCol witnessMatrix 0 ≠ matrixCol witnessMatrix 1) ∧
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 / 2) ∧
    1 - (1 / 4 : ℝ) ≤ (gaussianTripletMeasure 2 3).real
      {ω | ‖witnessMatrix.mulVec
          (fun t : Fin 3 ↦ (offlineKomlosSigns witnessMatrix ω t : ℝ))‖ ≤
        Real.sqrt (18 * Real.log (2 * (min 2 3 : ℕ) / (1 / 4 : ℝ)))} := by
  have hnorm : ∀ j : Fin 3, ‖matrixCol witnessMatrix j‖ = 1 := by
    intro j
    have hsq : ‖matrixCol witnessMatrix j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases j
      · simp [matrixCol, witnessMatrix, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      · simp [matrixCol, witnessMatrix, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      · simp [matrixCol, witnessMatrix, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        norm_num
    nlinarith [norm_nonneg (matrixCol witnessMatrix j)]
  have hne : matrixCol witnessMatrix 0 ≠ matrixCol witnessMatrix 1 := by
    intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    simp [matrixCol, witnessMatrix] at h0
  have hkom := offline_komlos (d := 2) (T := 3) (by norm_num) (by norm_num)
    witnessMatrix (fun j ↦ (hnorm j).le) (δ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨hnorm, hne, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hmin : (min (2 : ℝ) 3) = ((min 2 3 : ℕ) : ℝ) := by norm_num
  simpa [hmin] using hkom.2.1

end Papers.arxiv_2607_04388
