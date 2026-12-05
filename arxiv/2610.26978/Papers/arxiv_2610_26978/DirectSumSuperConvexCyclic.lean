module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Wang, Ze-Hua Zhou, "Convex-cyclic and
   super convex-cyclic weighted shifts", arXiv:2610.26978, https://arxiv.org/abs/2610.26978.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26978.DirectSumWeightedShifts

/-!
# Super Convex-Cyclic Direct Sums of Bilateral Weighted Shifts (`arXiv:2610.26978`, Section 4)

This module formalizes Theorem 4.5 and the joint non-vacuity witnesses for Section 4 of Cui Wang
and Ze-Hua Zhou, *Convex-cyclic and super convex-cyclic weighted shifts*, `arXiv:2610.26978`
(`superconvex-cyclic_WZ_.tex`, lines 334–340):

1. **Theorem 4.5 (`isSuperConvexTransitive_prodMap_bilateralWeightedBackwardShift`,
   `isSuperConvexCyclic_prodMap_bilateralWeightedBackwardShift`,
   `isSuperConvexCyclic_self_prodMap_bilateralWeightedBackwardShift`)**: super convex-transitivity
   and super convex-cyclicity of the direct sum $B_1 \oplus B_2$ (`B₁.prodMap B₂`) on
   $\ell^p(\mathbb{Z}, \mathbb{K}) \times \ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$)
   under the four repaired limit conditions on $(a_n)$ and $(b_n)$ alone (with no cross-ratio
   hypotheses between $a$ and $b$), proved by a pigeonhole cross-product extraction and two-stage
   Cesàro convex polynomial perturbation.
2. **Joint non-vacuity witnesses**:
   `nonvacuity_invertible_and_prodMap_bilateralWeightedBackwardShift` and
   `nonvacuity_distinct_prodMap_bilateralWeightedBackwardShift`, verifying Theorems 4.3, 4.4, 4.5,
   and 4.6 on $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$), including a pair of distinct
   weight sequences $a \neq b$ whose cross-ratio $(\prod_{s=0}^n b_{-s})(\prod_{s=0}^n a_s)^{-1}
   \to +\infty$.

## Formalization Notes

In `superconvex-cyclic_WZ_.tex`, Theorem 4.5 (lines 334–340)
inherits an extraneous $1/n$ factor in the first weight-product terms from equation `(3.5)` of
Theorem 3.2; see `README.md#formalization-notes` and the direct-sum counterexample
`not_isSuperConvexCyclic_prodMap_bilateralWeightedBackwardShift_constTwo` in
`Papers/arxiv_2610_26978/WeightedShiftCyclicity.lean`. This module formalizes the sharp repaired
four-limit statement with the duplicated $1/n$ factor removed.
-/

public section

open Filter Topology Polynomial
open scoped ENNReal
open Dynamics

namespace Papers.arxiv_2610_26978

section DirectSumSuperConvexCyclic

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma real_weight_upper_bound_of_norm_bdd {w : ℤ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M) : ∃ M : ℝ, ∀ m : ℤ, w m ≤ M := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨M, fun m ↦ (le_abs_self (w m)).trans (by simpa only [RCLike.norm_ofReal] using hM m)⟩

private lemma norm_ofReal_eq_of_pos {w : ℤ → ℝ} (hw_pos : ∀ m : ℤ, 0 < w m) (m : ℤ) :
    ‖((w m : ℝ) : 𝕜)‖ = w m := by
  rw [RCLike.norm_ofReal, abs_of_pos (hw_pos m)]

private lemma fwd_prod_inv_nonneg {w : ℤ → ℝ} (hw_pos : ∀ m : ℤ, 0 < w m) (n : ℕ) (j : ℤ) :
    0 ≤ (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹ :=
  inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hw_pos _).le)

private lemma isSuperConvexTransitive_prodMap_symm {X₁ X₂ : Type*}
    [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁] [ContinuousAdd X₁]
    [ContinuousSMul 𝕜 X₁] [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]
    [ContinuousAdd X₂] [ContinuousSMul 𝕜 X₂] {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂}
    (hT : IsSuperConvexTransitive (T₂.prodMap T₁)) :
    IsSuperConvexTransitive (T₁.prodMap T₂) := by
  rw [isSuperConvexTransitive_iff] at hT ⊢
  intro U V hU hUne hV hVne
  obtain ⟨u, hu⟩ := hUne
  obtain ⟨v, hv⟩ := hVne
  obtain ⟨P, c, hP, _, ⟨x, hxU, rfl⟩, hxV⟩ := hT (Prod.swap ⁻¹' U) (Prod.swap ⁻¹' V)
    (hU.preimage continuous_swap) ⟨u.swap, by simpa using hu⟩
    (hV.preimage continuous_swap) ⟨v.swap, by simpa using hv⟩
  refine ⟨P, c, hP, c • evalRealPoly P (T₁.prodMap T₂) x.swap, ⟨x.swap, hxU, rfl⟩, ?_⟩
  have hswap :
      c • evalRealPoly P (T₁.prodMap T₂) x.swap =
        (c • evalRealPoly P (T₂.prodMap T₁) x).swap := by
    rw [evalRealPoly_prodMap_apply, evalRealPoly_prodMap_apply]
    rfl
  rw [hswap]
  exact hxV

private lemma exists_subseq_cross_prod_tendsto_zero {a b : ℤ → ℝ}
    (ha_pos : ∀ m : ℤ, 0 < a m) (hb_pos : ∀ m : ℤ, 0 < b m)
    (ha_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹) atTop (nhds 0))
    (hb_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), b (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹) atTop (nhds 0)) :
    (∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹) atTop (nhds 0)) ∨
    (∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ))) *
        (∏ s ∈ Finset.range (N k + 1), a (s : ℤ))⁻¹) atTop (nhds 0)) := by
  let u : ℕ → ℝ := fun n ↦ (∏ s ∈ Finset.range (n + 1), a (-(s : ℤ))) *
    (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹
  let v : ℕ → ℝ := fun n ↦ (∏ s ∈ Finset.range (n + 1), b (-(s : ℤ))) *
    (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹
  let ε : ℕ → ℝ := fun n ↦ Real.sqrt (u n * v n)
  have hu_nonneg (n : ℕ) : 0 ≤ u n :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (ha_pos _).le)
      (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hb_pos _).le))
  have hv_nonneg (n : ℕ) : 0 ≤ v n :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hb_pos _).le)
      (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (ha_pos _).le))
  have huv_eq (n : ℕ) : u n * v n =
      ((∏ s ∈ Finset.range (n + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹) *
      ((∏ s ∈ Finset.range (n + 1), b (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹) := by
    dsimp only [u, v]; ring
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    have hmul : Tendsto (fun n ↦ u n * v n) atTop (nhds 0) := by
      simp_rw [huv_eq]
      simpa only [mul_zero] using ha_prod.mul hb_prod
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hmul
  have hor (n : ℕ) : u n ≤ ε n ∨ v n ≤ ε n := by
    by_contra h
    push Not at h
    have h1 : ε n * ε n < u n * v n :=
      mul_lt_mul'' h.1 h.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (mul_nonneg (hu_nonneg n) (hv_nonneg n))] at h1
    exact lt_irrefl _ h1
  by_cases hfreq : ∃ᶠ n : ℕ in atTop, u n ≤ ε n
  · left
    have hex (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ u n ≤ ε n :=
      Filter.frequently_atTop.mp hfreq k
    let N : ℕ → ℕ := fun k ↦ Classical.choose (hex k)
    have hN_spec (k : ℕ) := Classical.choose_spec (hex k)
    have hN_top : Tendsto N atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hN_spec k).1) tendsto_id
    refine ⟨N, hN_top, squeeze_zero (fun k ↦ hu_nonneg (N k)) (fun k ↦ (hN_spec k).2)
      (hε_lim.comp hN_top)⟩
  · right
    rw [Filter.not_frequently] at hfreq
    have hv_ev : ∀ᶠ n : ℕ in atTop, v n ≤ ε n :=
      hfreq.mono fun n hn ↦ (hor n).resolve_left hn
    exact ⟨id, tendsto_id, squeeze_zero' (Eventually.of_forall hv_nonneg) hv_ev hε_lim⟩

private lemma isSuperConvexTransitive_prodMap_of_one_cross_subseq (hp : p ≠ ⊤)
    {a b : ℤ → ℝ} (ha_pos : ∀ m : ℤ, 0 < a m) (habdd : ∃ M : ℝ, ∀ m : ℤ, ‖((a m : ℝ) : 𝕜)‖ ≤ M)
    (ha_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ a r)
    (hb_pos : ∀ m : ℤ, 0 < b m) (hbbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((b m : ℝ) : 𝕜)‖ ≤ M)
    (hb_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ b r)
    (ha_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹) atTop (nhds 0))
    (ha_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹)
      atTop (nhds 0))
    (hb_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), b (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹) atTop (nhds 0))
    (hb_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹)
      atTop (nhds 0))
    {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop)
    (hab_subseq : Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹) atTop (nhds 0)) :
    let B₁ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (a m : 𝕜)) habdd
    let B₂ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (b m : 𝕜)) hbbdd
    IsSuperConvexTransitive (B₁.prodMap B₂) := by
  intro B₁ B₂
  have hb_fwd_all := tendsto_fwd_all_indices_of_tendsto_zero hb_pos hbbdd hb_lb hb_fwd
  have hY₂_dense : Dense (⇑(1 - B₂) '' (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p))) :=
    dense_image_one_sub_of_fwd_all hp hb_pos hbbdd hb_fwd_all
  rw [isSuperConvexTransitive_iff]
  intro U V hU ⟨u₀, hu₀⟩ hV ⟨v₀, hv₀⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hu₀₁, hu₀₂, hUsub⟩ := isOpen_prod_iff.mp hU u₀.1 u₀.2 hu₀
  obtain ⟨V₁, V₂, hV₁, hV₂, hv₀₁, hv₀₂, hVsub⟩ := isOpen_prod_iff.mp hV v₀.1 v₀.2 hv₀
  obtain ⟨m, hm, μ₁, hμ₁_ne, u₁', hu₁'Z, hx₁U₁, hx₁V₁⟩ :=
    exists_cesaro_ne_zero_smul_mem_open hp ha_pos habdd ha_lb ha_prod ha_fwd
      hU₁ ⟨u₀.1, hu₀₁⟩ hV₁ ⟨v₀.1, hv₀₁⟩
  let R₁ : ℝ[X] := cesaroConvexPoly m
  have hR₁ : IsConvexPolynomial R₁ := isConvexPolynomial_cesaroConvexPoly hm
  let x₁ : lp (fun _ : ℤ ↦ 𝕜) p := (1 - B₁) u₁'
  obtain ⟨y₂, hy₂U₂, ⟨u₂', hu₂'Z, rfl⟩⟩ := hY₂_dense.inter_open_nonempty U₂ hU₂ ⟨u₀.2, hu₀₂⟩
  let W₂ : Set (lp (fun _ : ℤ ↦ 𝕜) p) :=
    (fun w ↦ μ₁ • evalRealPoly R₁ B₂ ((1 - B₂) u₂') + w) ⁻¹' V₂
  have hW₂_open : IsOpen W₂ := hV₂.preimage (continuous_const.add continuous_id)
  have hW₂_ne : W₂.Nonempty := ⟨v₀.2 - μ₁ • evalRealPoly R₁ B₂ ((1 - B₂) u₂'), by
    change μ₁ • evalRealPoly R₁ B₂ ((1 - B₂) u₂') +
        (v₀.2 - μ₁ • evalRealPoly R₁ B₂ ((1 - B₂) u₂')) ∈ V₂
    simpa only [add_sub_cancel] using hv₀₂⟩
  have hR₁B₂_dense : Dense (⇑(evalRealPoly R₁ B₂) ''
      (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p))) :=
    dense_image_evalRealPoly_cesaroConvexPoly_finiteSupportSpan hp hb_pos hbbdd hb_fwd_all hm
  obtain ⟨_, hz₂W₂, ⟨z₂, hz₂Z, rfl⟩⟩ := hR₁B₂_dense.inter_open_nonempty W₂ hW₂_open hW₂_ne
  let v₁ : lp (fun _ : ℤ ↦ 𝕜) p := evalRealPoly R₁ B₁ u₁'
  let v₂ : lp (fun _ : ℤ ↦ 𝕜) p := evalRealPoly R₁ B₂ u₂'
  have hv₁Z : v₁ ∈ finiteSupportSpan 𝕜 p :=
    evalRealPoly_bilateralWeightedBackwardShift_mem_finiteSupportSpan R₁ hu₁'Z
  have hv₂Z : v₂ ∈ finiteSupportSpan 𝕜 p :=
    evalRealPoly_bilateralWeightedBackwardShift_mem_finiteSupportSpan R₁ hu₂'Z
  obtain ⟨q₁, hv₁_q⟩ := exists_Icc_bound_of_mem_finiteSupportSpan hv₁Z
  obtain ⟨q₂, hv₂_q⟩ := exists_Icc_bound_of_mem_finiteSupportSpan hv₂Z
  obtain ⟨q₃, hz₂_q⟩ := exists_Icc_bound_of_mem_finiteSupportSpan hz₂Z
  let q : ℕ := max q₁ (max q₂ q₃)
  have hv₁_span : v₁ ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ)) :=
    Submodule.span_mono (Set.image_mono fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj ⊢; omega) hv₁_q
  have hv₂_span : v₂ ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ)) :=
    Submodule.span_mono (Set.image_mono fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj ⊢; omega) hv₂_q
  have hz₂_span : z₂ ∈ Submodule.span 𝕜
      ((lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ)) :=
    Submodule.span_mono (Set.image_mono fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj ⊢; omega) hz₂_q
  obtain ⟨Ca, hCa1, hCa⟩ := bwdWeightProd_and_fwdWeightProdInv_shift_le
    ha_pos (real_weight_upper_bound_of_norm_bdd habdd) ha_lb q
  obtain ⟨Cb, hCb1, hCb⟩ := bwdWeightProd_and_fwdWeightProdInv_shift_le
    hb_pos (real_weight_upper_bound_of_norm_bdd hbbdd) hb_lb q
  let M : ℕ → ℕ := fun k ↦ max (N k - q) 1
  let Q : ℕ → ℝ[X] := fun k ↦ cesaroConvexPoly (M k)
  have hQ (k : ℕ) : IsConvexPolynomial (Q k) :=
    isConvexPolynomial_cesaroConvexPoly (le_max_right _ 1)
  have hN_ge : ∀ᶠ k : ℕ in atTop, 2 * q + 1 ≤ N k :=
    hN_top.eventually (eventually_ge_atTop (2 * q + 1))
  let A₁ : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ ((evalRealPoly (Q k) B₁).comp (1 - B₁)).toLinearMap
  let A₂ : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ ((evalRealPoly (Q k) B₂).comp (1 - B₂)).toLinearMap
  let S₂ : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ weightedShiftRightInverseOp (p := p) (fun r : ℤ ↦ (b r : 𝕜)) hbbdd q (M k)
  have hb_inv_N : Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹)
      atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hb_pos _).le))
      (hN_ge.mono fun k hk ↦ ?_) (hb_fwd.comp hN_top)
    have h1 : (1 : ℝ) ≤ (N k : ℝ) := Nat.one_le_cast.mpr (by omega)
    exact le_mul_of_one_le_left
      (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hb_pos _).le)) h1
  have hS₂_lim : Tendsto (fun k : ℕ ↦ S₂ k z₂) atTop (nhds 0) := by
    refine tendsto_span_Icc_of_basis (q := q) (A := S₂) (fun j hj ↦ ?_) hz₂_span
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun k : ℕ ↦ (1 + ‖B₂‖) * Cb *
        ((N k : ℝ) * (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹)) atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (hb_fwd.comp hN_top).const_mul ((1 + ‖B₂‖) * Cb)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hN_ge.mono fun k hk ↦ ?_) hdom
    have hM_eq : M k = N k - q := max_eq_left (by omega)
    have hle := norm_weightedShiftRightInverseOp_lpBasisVec_le (p := p) hj
      (fun r : ℤ ↦ (b r : 𝕜)) hbbdd (M k)
    simp_rw [norm_ofReal_eq_of_pos hb_pos] at hle
    have hfwd := (hCb (N k) hk j hj).2
    rw [← hM_eq] at hfwd
    have hMN : (M k : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (show M k ≤ N k by rw [hM_eq]; omega)
    calc
      ‖S₂ k (lpBasisVec p j)‖
        ≤ (1 + ‖B₂‖) * (M k : ℝ) * (∏ s ∈ Finset.range (M k), b (j + (s : ℤ) + 1))⁻¹ := hle
      _ ≤ (1 + ‖B₂‖) * (N k : ℝ) * (Cb * (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMN (by positivity)) hfwd
            (fwd_prod_inv_nonneg hb_pos _ _) (by positivity)
      _ = (1 + ‖B₂‖) * Cb * ((N k : ℝ) * (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹) := by ring
  have hA₁S₂_lim : Tendsto (fun k : ℕ ↦ ‖A₁ k v₁‖ * ‖S₂ k z₂‖) atTop (nhds 0) := by
    refine tendsto_mul_norm_span_Icc_of_basis (q := q) (A := A₁) (C := S₂)
      (fun h hh j hj ↦ ?_) hv₁_span hz₂_span
    have hdom : Tendsto (fun k : ℕ ↦ (1 + ‖B₂‖) * Cb *
        ((∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹ +
          Ca * ((∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) *
            (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹))) atTop (nhds 0) := by
      have h0 := hb_inv_N.add (by simpa only [mul_zero] using hab_subseq.const_mul Ca)
      rw [add_zero] at h0
      simpa only [mul_zero] using h0.const_mul ((1 + ‖B₂‖) * Cb)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (hN_ge.mono fun k hk ↦ ?_) hdom
    have hM_eq : M k = N k - q := max_eq_left (by omega)
    have hM_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
    have hbwd := (hCa (N k) hk h hh).1
    have hfwd := (hCb (N k) hk j hj).2
    rw [← hM_eq] at hbwd hfwd
    have hA_le := norm_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_le (p := p)
      (fun r : ℤ ↦ (a r : 𝕜)) habdd (M k) h
    have hS_le := norm_weightedShiftRightInverseOp_lpBasisVec_le (p := p) hj
      (fun r : ℤ ↦ (b r : 𝕜)) hbbdd (M k)
    simp_rw [norm_ofReal_eq_of_pos ha_pos] at hA_le
    simp_rw [norm_ofReal_eq_of_pos hb_pos] at hS_le
    have h1 : ‖A₁ k (lpBasisVec p h)‖ ≤ ((M k : ℝ))⁻¹ *
        (1 + Ca * ∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) := by
      calc
        ‖A₁ k (lpBasisVec p h)‖
          ≤ ((M k : ℝ))⁻¹ + ((M k : ℝ))⁻¹ * ∏ s ∈ Finset.range (M k), a (h - (s : ℤ)) := hA_le
        _ ≤ ((M k : ℝ))⁻¹ + ((M k : ℝ))⁻¹ *
              (Ca * ∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hbwd (by positivity)) _
        _ = ((M k : ℝ))⁻¹ * (1 + Ca * ∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) := by ring
    have h2 : ‖S₂ k (lpBasisVec p j)‖ ≤
        (1 + ‖B₂‖) * (M k : ℝ) * (Cb * (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹) :=
      hS_le.trans (mul_le_mul_of_nonneg_left hfwd (by positivity))
    have h1_nonneg : 0 ≤ ((M k : ℝ))⁻¹ *
        (1 + Ca * ∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) :=
      mul_nonneg (by positivity)
        (add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans hCa1)
          (Finset.prod_nonneg fun _ _ ↦ (ha_pos _).le)))
    calc
      ‖A₁ k (lpBasisVec p h)‖ * ‖S₂ k (lpBasisVec p j)‖
        ≤ (((M k : ℝ))⁻¹ * (1 + Ca * ∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ)))) *
            ((1 + ‖B₂‖) * (M k : ℝ) *
              (Cb * (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹)) :=
          mul_le_mul h1 h2 (norm_nonneg _) h1_nonneg
      _ = (1 + ‖B₂‖) * Cb * ((((M k : ℝ))⁻¹ * (M k : ℝ)) *
            ((∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹ +
              Ca * ((∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) *
                (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹))) := by ring
      _ = (1 + ‖B₂‖) * Cb *
            ((∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹ +
              Ca * ((∏ s ∈ Finset.range (N k + 1), a (-(s : ℤ))) *
                (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹)) := by
          rw [inv_mul_cancel₀ hM_ne, one_mul]
  have hA₂S₂_lim : Tendsto (fun k : ℕ ↦ ‖A₂ k v₂‖ * ‖S₂ k z₂‖) atTop (nhds 0) := by
    refine tendsto_mul_norm_span_Icc_of_basis (q := q) (A := A₂) (C := S₂)
      (fun h hh j hj ↦ ?_) hv₂_span hz₂_span
    have hdom : Tendsto (fun k : ℕ ↦ (1 + ‖B₂‖) * Cb *
        ((∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹ +
          Cb * ((∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ))) *
            (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹))) atTop (nhds 0) := by
      have h0 := hb_inv_N.add
        (by simpa only [mul_zero, Function.comp_def] using (hb_prod.comp hN_top).const_mul Cb)
      rw [add_zero] at h0
      simpa only [mul_zero, Function.comp_def] using h0.const_mul ((1 + ‖B₂‖) * Cb)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (hN_ge.mono fun k hk ↦ ?_) hdom
    have hM_eq : M k = N k - q := max_eq_left (by omega)
    have hM_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
    have hbwd := (hCb (N k) hk h hh).1
    have hfwd := (hCb (N k) hk j hj).2
    rw [← hM_eq] at hbwd hfwd
    have hA_le := norm_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_le (p := p)
      (fun r : ℤ ↦ (b r : 𝕜)) hbbdd (M k) h
    have hS_le := norm_weightedShiftRightInverseOp_lpBasisVec_le (p := p) hj
      (fun r : ℤ ↦ (b r : 𝕜)) hbbdd (M k)
    simp_rw [norm_ofReal_eq_of_pos hb_pos] at hA_le hS_le
    have h1 : ‖A₂ k (lpBasisVec p h)‖ ≤ ((M k : ℝ))⁻¹ *
        (1 + Cb * ∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ))) := by
      calc
        ‖A₂ k (lpBasisVec p h)‖
          ≤ ((M k : ℝ))⁻¹ + ((M k : ℝ))⁻¹ * ∏ s ∈ Finset.range (M k), b (h - (s : ℤ)) := hA_le
        _ ≤ ((M k : ℝ))⁻¹ + ((M k : ℝ))⁻¹ *
              (Cb * ∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hbwd (by positivity)) _
        _ = ((M k : ℝ))⁻¹ * (1 + Cb * ∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ))) := by ring
    have h2 : ‖S₂ k (lpBasisVec p j)‖ ≤
        (1 + ‖B₂‖) * (M k : ℝ) * (Cb * (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹) :=
      hS_le.trans (mul_le_mul_of_nonneg_left hfwd (by positivity))
    have h1_nonneg : 0 ≤ ((M k : ℝ))⁻¹ *
        (1 + Cb * ∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ))) :=
      mul_nonneg (by positivity)
        (add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans hCb1)
          (Finset.prod_nonneg fun _ _ ↦ (hb_pos _).le)))
    calc
      ‖A₂ k (lpBasisVec p h)‖ * ‖S₂ k (lpBasisVec p j)‖
        ≤ (((M k : ℝ))⁻¹ * (1 + Cb * ∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ)))) *
            ((1 + ‖B₂‖) * (M k : ℝ) *
              (Cb * (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹)) :=
          mul_le_mul h1 h2 (norm_nonneg _) h1_nonneg
      _ = (1 + ‖B₂‖) * Cb * ((((M k : ℝ))⁻¹ * (M k : ℝ)) *
            ((∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹ +
              Cb * ((∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ))) *
                (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹))) := by ring
      _ = (1 + ‖B₂‖) * Cb *
            ((∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹ +
              Cb * ((∏ s ∈ Finset.range (N k + 1), b (-(s : ℤ))) *
                (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹)) := by
          rw [inv_mul_cancel₀ hM_ne, one_mul]
  have hQ₂S₂_lim : Tendsto (fun k : ℕ ↦ evalRealPoly (Q k) B₂ (S₂ k z₂)) atTop (nhds z₂) := by
    have hb_ne : ∀ r : ℤ, ((b r : ℝ) : 𝕜) ≠ 0 := fun r ↦ RCLike.ofReal_ne_zero.mpr (hb_pos r).ne'
    let E : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      fun k ↦ (evalRealPoly (Q k) B₂).toLinearMap.comp (S₂ k)
    refine tendsto_self_span_Icc_of_basis (q := q) (A := E) (fun j hj ↦ ?_) hz₂_span
    have hrem : Tendsto (fun k : ℕ ↦ truncatedForwardShiftPow p
        (fun r : ℤ ↦ (b r : 𝕜)) q (M k) (lpBasisVec p j)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun k : ℕ ↦ Cb * (∏ s ∈ Finset.range (N k + 1), b (s : ℤ))⁻¹)
          atTop (nhds 0) := by simpa only [mul_zero] using hb_inv_N.const_mul Cb
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hN_ge.mono fun k hk ↦ ?_) hdom
      rw [norm_truncatedForwardShiftPow_lpBasisVec hj]
      simp_rw [norm_ofReal_eq_of_pos hb_pos]
      have hM_eq : M k = N k - q := max_eq_left (by omega)
      rw [hM_eq]
      exact (hCb (N k) hk j hj).2
    have hdiff : Tendsto (fun k : ℕ ↦ (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) -
        truncatedForwardShiftPow p (fun r : ℤ ↦ (b r : 𝕜)) q (M k) (lpBasisVec p j))
        atTop (nhds (lpBasisVec p j)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hrem
    refine hdiff.congr fun k ↦ ?_
    dsimp only [E, S₂, Q]; rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    exact (evalRealPoly_cesaroConvexPoly_weightedShiftRightInverseOp_lpBasisVec hj
      (fun r : ℤ ↦ (b r : 𝕜)) hb_ne hbbdd (le_max_right _ 1)).symm
  let w₁ : ℕ → lp (fun _ : ℤ ↦ 𝕜) p := fun k ↦ μ₁ • A₁ k v₁
  let w₂ : ℕ → lp (fun _ : ℤ ↦ 𝕜) p := fun k ↦ μ₁ • A₂ k v₂
  let s₂ : ℕ → lp (fun _ : ℤ ↦ 𝕜) p := fun k ↦ μ₁⁻¹ • S₂ k z₂
  let α : ℕ → ℝ := fun k ↦ ‖w₁ k‖ + ‖w₂ k‖ + 1
  let β : ℕ → ℝ := fun k ↦ ‖s₂ k‖
  have hβ_lim : Tendsto β atTop (nhds 0) := by
    have hs₂0 : Tendsto s₂ atTop (nhds 0) := by
      simpa only [smul_zero] using hS₂_lim.const_smul μ₁⁻¹
    exact tendsto_zero_iff_norm_tendsto_zero.mp hs₂0
  have hαβ_lim : Tendsto (fun k ↦ α k * β k) atTop (nhds 0) := by
    have hw₁s₂ : Tendsto (fun k ↦ ‖w₁ k‖ * ‖s₂ k‖) atTop (nhds 0) := by
      have heq : (fun k ↦ ‖w₁ k‖ * ‖s₂ k‖) =
          fun k ↦ (‖μ₁‖ * ‖μ₁⁻¹‖) * (‖A₁ k v₁‖ * ‖S₂ k z₂‖) := by
        ext k; dsimp only [w₁, s₂]; rw [norm_smul, norm_smul]; ring
      rw [heq]; simpa only [mul_zero] using hA₁S₂_lim.const_mul (‖μ₁‖ * ‖μ₁⁻¹‖)
    have hw₂s₂ : Tendsto (fun k ↦ ‖w₂ k‖ * ‖s₂ k‖) atTop (nhds 0) := by
      have heq : (fun k ↦ ‖w₂ k‖ * ‖s₂ k‖) =
          fun k ↦ (‖μ₁‖ * ‖μ₁⁻¹‖) * (‖A₂ k v₂‖ * ‖S₂ k z₂‖) := by
        ext k; dsimp only [w₂, s₂]; rw [norm_smul, norm_smul]; ring
      rw [heq]; simpa only [mul_zero] using hA₂S₂_lim.const_mul (‖μ₁‖ * ‖μ₁⁻¹‖)
    have heq : (fun k ↦ α k * β k) = fun k ↦ ‖w₁ k‖ * ‖s₂ k‖ + ‖w₂ k‖ * ‖s₂ k‖ + β k := by
      ext k; dsimp only [α, β]; ring
    rw [heq]; simpa only [add_zero] using (hw₁s₂.add hw₂s₂).add hβ_lim
  obtain ⟨hθ_pos, hθ_lim, hθα_lim, hθinvβ_lim⟩ :=
    pos_balancing_seq (α := α) (β := β)
      (fun k ↦ by dsimp [α]; linarith [norm_nonneg (w₁ k), norm_nonneg (w₂ k)])
      (fun _ ↦ norm_nonneg _) hβ_lim hαβ_lim
  let θ : ℕ → ℝ := fun k ↦ Real.sqrt (β k) / Real.sqrt (α k) + ((2 : ℝ) ^ k * α k)⁻¹
  let P : ℕ → ℝ[X] := fun k ↦ R₁ * ((1 - θ k) • (1 : ℝ[X]) + θ k • Q k)
  have hθ_le1 : ∀ᶠ k : ℕ in atTop, θ k ≤ 1 :=
    (hθ_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have h1_sub_θ : Tendsto (fun k : ℕ ↦ (((1 - θ k : ℝ) : 𝕜))) atTop (nhds (1 : 𝕜)) := by
    have hr : Tendsto (fun k : ℕ ↦ (1 : ℝ) - θ k) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hθ_lim
    simpa only [RCLike.ofReal_one, Function.comp_def] using
      (RCLike.continuous_ofReal.tendsto 1).comp hr
  have hθw₁_lim : Tendsto (fun k ↦ ((θ k : ℝ) : 𝕜) • w₁ k) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hθα_lim
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hθ_pos k)]
    exact mul_le_mul_of_nonneg_left (by dsimp [α]; linarith [norm_nonneg (w₂ k)]) (hθ_pos k).le
  have hθw₂_lim : Tendsto (fun k ↦ ((θ k : ℝ) : 𝕜) • w₂ k) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hθα_lim
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hθ_pos k)]
    exact mul_le_mul_of_nonneg_left (by dsimp [α]; linarith [norm_nonneg (w₁ k)]) (hθ_pos k).le
  have hθinvs₂_lim : Tendsto (fun k ↦ (((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hθinvβ_lim
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hθ_pos k))]
  let u₂ : ℕ → lp (fun _ : ℤ ↦ 𝕜) p := fun k ↦ (1 - B₂) u₂' + (((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k
  have hu₂_lim : Tendsto u₂ atTop (nhds ((1 - B₂) u₂')) := by
    simpa only [add_zero] using tendsto_const_nhds.add hθinvs₂_lim
  have hP_apply (T : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) (k : ℕ)
      (x : lp (fun _ : ℤ ↦ 𝕜) p) :
      evalRealPoly (P k) T x =
        ((1 - θ k : ℝ) : 𝕜) • evalRealPoly R₁ T x +
          ((θ k : ℝ) : 𝕜) • evalRealPoly (Q k) T (evalRealPoly R₁ T x) := by
    dsimp only [P]
    rw [evalRealPoly_mul]
    change evalRealPoly R₁ T (evalRealPoly ((1 - θ k) • (1 : ℝ[X]) + θ k • Q k) T x) = _
    rw [evalRealPoly_add, add_apply, evalRealPoly_smul_apply, evalRealPoly_smul_apply,
      evalRealPoly_one, one_apply_eq_self, map_add, map_smul, map_smul]
    congr 1
    change (((θ k : ℝ) : 𝕜) • ((evalRealPoly R₁ T * evalRealPoly (Q k) T) x)) =
      ((θ k : ℝ) : 𝕜) • ((evalRealPoly (Q k) T * evalRealPoly R₁ T) x)
    rw [← evalRealPoly_mul, ← evalRealPoly_mul, mul_comm R₁ (Q k)]
  have hcoord1_lim : Tendsto (fun k ↦ μ₁ • evalRealPoly (P k) B₁ x₁)
      atTop (nhds (μ₁ • evalRealPoly R₁ B₁ x₁)) := by
    have heq : (fun k ↦ μ₁ • evalRealPoly (P k) B₁ x₁) =
        fun k ↦ ((1 - θ k : ℝ) : 𝕜) • (μ₁ • evalRealPoly R₁ B₁ x₁) + ((θ k : ℝ) : 𝕜) • w₁ k := by
      funext k
      rw [hP_apply B₁ k x₁, smul_add, smul_comm μ₁, smul_comm μ₁]
      congr 2
      dsimp only [w₁, A₁, v₁, x₁]
      rw [evalRealPoly_comm_one_sub R₁ B₁ u₁']
      rfl
    rw [heq]
    have h1 := h1_sub_θ.smul_const (μ₁ • evalRealPoly R₁ B₁ x₁)
    simpa only [one_smul, add_zero] using h1.add hθw₁_lim
  have hcoord2_lim : Tendsto (fun k ↦ μ₁ • evalRealPoly (P k) B₂ (u₂ k))
      atTop (nhds (μ₁ • evalRealPoly R₁ B₂ ((1 - B₂) u₂') + evalRealPoly R₁ B₂ z₂)) := by
    have hpart1 : Tendsto (fun k ↦ μ₁ • evalRealPoly (P k) B₂ ((1 - B₂) u₂'))
        atTop (nhds (μ₁ • evalRealPoly R₁ B₂ ((1 - B₂) u₂'))) := by
      have heq : (fun k ↦ μ₁ • evalRealPoly (P k) B₂ ((1 - B₂) u₂')) =
          fun k ↦ ((1 - θ k : ℝ) : 𝕜) • (μ₁ • evalRealPoly R₁ B₂ ((1 - B₂) u₂')) +
            ((θ k : ℝ) : 𝕜) • w₂ k := by
        funext k
        rw [hP_apply B₂ k ((1 - B₂) u₂'), smul_add, smul_comm μ₁, smul_comm μ₁]
        congr 2
        dsimp only [w₂, A₂, v₂]
        rw [evalRealPoly_comm_one_sub R₁ B₂ u₂']
        rfl
      rw [heq]
      have h1 := h1_sub_θ.smul_const (μ₁ • evalRealPoly R₁ B₂ ((1 - B₂) u₂'))
      simpa only [one_smul, add_zero] using h1.add hθw₂_lim
    have hpart2 : Tendsto (fun k ↦ μ₁ • evalRealPoly (P k) B₂ ((((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k))
        atTop (nhds (evalRealPoly R₁ B₂ z₂)) := by
      have hsub1 : Tendsto (fun k ↦
          ((1 - θ k : ℝ) : 𝕜) • evalRealPoly R₁ B₂ (μ₁ • ((((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k)))
          atTop (nhds 0) := by
        have h0 : Tendsto (fun k ↦ evalRealPoly R₁ B₂ (μ₁ • ((((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k)))
            atTop (nhds 0) := by
          have hs0 : Tendsto (fun k ↦ μ₁ • ((((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k)) atTop (nhds 0) := by
            simpa only [smul_zero] using hθinvs₂_lim.const_smul μ₁
          simpa only [map_zero, Function.comp_def] using
            ((evalRealPoly R₁ B₂).continuous.tendsto 0).comp hs0
        simpa only [smul_zero] using h1_sub_θ.smul h0
      have hsub2 : Tendsto (fun k ↦ evalRealPoly R₁ B₂ (evalRealPoly (Q k) B₂ (S₂ k z₂)))
          atTop (nhds (evalRealPoly R₁ B₂ z₂)) :=
        ((evalRealPoly R₁ B₂).continuous.tendsto z₂).comp hQ₂S₂_lim
      have heq : (fun k ↦ μ₁ • evalRealPoly (P k) B₂ ((((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k)) =
          fun k ↦ ((1 - θ k : ℝ) : 𝕜) • evalRealPoly R₁ B₂ (μ₁ • ((((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k)) +
            evalRealPoly R₁ B₂ (evalRealPoly (Q k) B₂ (S₂ k z₂)) := by
        funext k
        rw [hP_apply B₂ k, smul_add, smul_comm μ₁, ← map_smul (evalRealPoly R₁ B₂) μ₁]
        congr 1
        dsimp only [s₂]
        rw [map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul, smul_smul]
        have hθ_ne : ((θ k : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hθ_pos k).ne'
        have hscalar : μ₁ * ((θ k : ℝ) : 𝕜) * (((θ k)⁻¹ : ℝ) : 𝕜) * μ₁⁻¹ = 1 := by
          rw [RCLike.ofReal_inv, mul_assoc μ₁, mul_inv_cancel₀ hθ_ne, mul_one,
            mul_inv_cancel₀ hμ₁_ne]
        rw [hscalar, one_smul]
        change ((evalRealPoly (Q k) B₂ * evalRealPoly R₁ B₂) (S₂ k z₂)) =
          ((evalRealPoly R₁ B₂ * evalRealPoly (Q k) B₂) (S₂ k z₂))
        rw [← evalRealPoly_mul, ← evalRealPoly_mul, mul_comm (Q k) R₁]
      rw [heq]; simpa only [zero_add] using hsub1.add hsub2
    have heq : (fun k ↦ μ₁ • evalRealPoly (P k) B₂ (u₂ k)) =
        fun k ↦ μ₁ • evalRealPoly (P k) B₂ ((1 - B₂) u₂') +
          μ₁ • evalRealPoly (P k) B₂ ((((θ k)⁻¹ : ℝ) : 𝕜) • s₂ k) := by
      funext k; dsimp only [u₂]; rw [map_add, smul_add]
    rw [heq]; exact hpart1.add hpart2
  obtain ⟨k, ⟨hk1, hkU₂⟩, ⟨hkV₁, hkV₂⟩⟩ :=
    ((hθ_le1.and (hu₂_lim.eventually (hU₂.mem_nhds hy₂U₂))).and
      ((hcoord1_lim.eventually (hV₁.mem_nhds hx₁V₁)).and
        (hcoord2_lim.eventually (hV₂.mem_nhds hz₂W₂)))).exists
  have hPk : IsConvexPolynomial (P k) :=
    hR₁.mul (isConvexPolynomial_one.convexCombo (hQ k) (by linarith) (hθ_pos k).le (by ring))
  refine ⟨P k, μ₁, hPk, μ₁ • evalRealPoly (P k) (B₁.prodMap B₂) (x₁, u₂ k),
    ⟨(x₁, u₂ k), hUsub ⟨hx₁U₁, hkU₂⟩, rfl⟩, ?_⟩
  rw [evalRealPoly_prodMap_apply]
  exact hVsub ⟨hkV₁, hkV₂⟩

/-- **Theorem 4.5 (Repaired super convex-transitivity of $B_1 \oplus B_2$)**
(`superconvex-cyclic_WZ_.tex`, lines 334–340): let $B_1, B_2$ be bilateral weighted backward shifts
on $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$) with positive bounded weight sequences
$(a_n)_{n \in \mathbb{Z}}$ and $(b_n)_{n \in \mathbb{Z}}$ bounded below by $m > 0$ on negative
indices (in particular, when $B_1, B_2$ are invertible). If the four repaired limits
$(\prod_{s=0}^n a_{-s})(\prod_{s=0}^n a_s)^{-1} \to 0$, $n(\prod_{s=0}^n a_s)^{-1} \to 0$,
$(\prod_{s=0}^n b_{-s})(\prod_{s=0}^n b_s)^{-1} \to 0$, and $n(\prod_{s=0}^n b_s)^{-1} \to 0$
hold as $n \to \infty$, then $B_1 \oplus B_2$ (`B₁.prodMap B₂`) is super convex-transitive. -/
theorem isSuperConvexTransitive_prodMap_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (a b : ℤ → ℝ) (ha_pos : ∀ m : ℤ, 0 < a m) (habdd : ∃ M : ℝ, ∀ m : ℤ, ‖((a m : ℝ) : 𝕜)‖ ≤ M)
    (ha_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ a r)
    (hb_pos : ∀ m : ℤ, 0 < b m) (hbbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((b m : ℝ) : 𝕜)‖ ≤ M)
    (hb_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ b r)
    (ha_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹) atTop (nhds 0))
    (ha_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹)
      atTop (nhds 0))
    (hb_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), b (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹) atTop (nhds 0))
    (hb_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹)
      atTop (nhds 0)) :
    let B₁ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (a m : 𝕜)) habdd
    let B₂ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (b m : 𝕜)) hbbdd
    IsSuperConvexTransitive (B₁.prodMap B₂) := by
  rcases exists_subseq_cross_prod_tendsto_zero ha_pos hb_pos ha_prod hb_prod with
    ⟨N, hN_top, hab_subseq⟩ | ⟨N, hN_top, hba_subseq⟩
  · exact isSuperConvexTransitive_prodMap_of_one_cross_subseq hp ha_pos habdd ha_lb hb_pos hbbdd
      hb_lb ha_prod ha_fwd hb_prod hb_fwd hN_top hab_subseq
  · exact isSuperConvexTransitive_prodMap_symm
      (isSuperConvexTransitive_prodMap_of_one_cross_subseq hp hb_pos hbbdd hb_lb ha_pos habdd
        ha_lb hb_prod hb_fwd ha_prod ha_fwd hN_top hba_subseq)

/-- **Theorem 4.5 (Repaired super convex-cyclicity of $B_1 \oplus B_2$)**
(`superconvex-cyclic_WZ_.tex`, lines 334–340): under the four repaired limit conditions on $(a_n)$
and $(b_n)$ alone, the direct sum $B_1 \oplus B_2$ (`B₁.prodMap B₂`) on
$\ell^p(\mathbb{Z}, \mathbb{K}) \times \ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$) is
super convex-cyclic. -/
theorem isSuperConvexCyclic_prodMap_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (a b : ℤ → ℝ) (ha_pos : ∀ m : ℤ, 0 < a m) (habdd : ∃ M : ℝ, ∀ m : ℤ, ‖((a m : ℝ) : 𝕜)‖ ≤ M)
    (ha_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ a r)
    (hb_pos : ∀ m : ℤ, 0 < b m) (hbbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((b m : ℝ) : 𝕜)‖ ≤ M)
    (hb_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ b r)
    (ha_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), a (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹) atTop (nhds 0))
    (ha_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), a (s : ℤ))⁻¹)
      atTop (nhds 0))
    (hb_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), b (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹) atTop (nhds 0))
    (hb_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), b (s : ℤ))⁻¹)
      atTop (nhds 0)) :
    let B₁ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (a m : 𝕜)) habdd
    let B₂ := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (b m : 𝕜)) hbbdd
    IsSuperConvexCyclic (B₁.prodMap B₂) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isSuperConvexCyclic_of_isSuperConvexTransitive
    (isSuperConvexTransitive_prodMap_bilateralWeightedBackwardShift hp a b ha_pos habdd ha_lb
      hb_pos hbbdd hb_lb ha_prod ha_fwd hb_prod hb_fwd)

/-- **Theorem 4.5 (Self-direct-sum specialization $B \oplus B$)**: if $B$ satisfies the repaired
limit hypotheses of Theorem 4.5, then $B \oplus B$ is super convex-cyclic. -/
theorem isSuperConvexCyclic_self_prodMap_bilateralWeightedBackwardShift (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((w m : ℝ) : 𝕜)‖ ≤ M)
    (hw_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ w r)
    (hw_prod : Tendsto (fun n : ℕ ↦ (∏ s ∈ Finset.range (n + 1), w (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), w (s : ℤ))⁻¹) atTop (nhds 0))
    (hw_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (s : ℤ))⁻¹)
      atTop (nhds 0)) :
    let B := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd
    IsSuperConvexCyclic (B.prodMap B) :=
  isSuperConvexCyclic_prodMap_bilateralWeightedBackwardShift hp w w hw_pos hbdd hw_lb hw_pos
    hbdd hw_lb hw_prod hw_fwd hw_prod hw_fwd

end DirectSumSuperConvexCyclic

section NonVacuityWitness

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical invertible bilateral weight sequence $w_m = 1/2$ ($m \le 0$) and $w_m = 2$ ($m > 0$),
which jointly satisfies all hypotheses of Theorems 4.3, 4.4, 4.5, and 4.6 on
$\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$). -/
noncomputable def canonicalInvertibleShiftWeight (m : ℤ) : ℝ :=
  if m ≤ 0 then (2 : ℝ)⁻¹ else 2

/-- Definitional equality for `canonicalInvertibleShiftWeight`. -/
lemma canonicalInvertibleShiftWeight_def (m : ℤ) :
    canonicalInvertibleShiftWeight m = if m ≤ 0 then (2 : ℝ)⁻¹ else 2 := by
  rfl

/-- Scaled invertible bilateral weight sequence $b_m = 8 \cdot a_m$ ($b_m = 4$ for $m \le 0$ and
$b_m = 16$ for $m > 0$), illustrating Theorem 4.5 for distinct shifts $B_1 \neq B_2$ whose
cross-ratio $(\prod_{s=0}^n b_{-s})(\prod_{s=0}^n a_s)^{-1} = 2^{n+3} \to +\infty$. -/
noncomputable def scaledCanonicalInvertibleShiftWeight (m : ℤ) : ℝ :=
  8 * canonicalInvertibleShiftWeight m

/-- Definitional equality for `scaledCanonicalInvertibleShiftWeight`. -/
lemma scaledCanonicalInvertibleShiftWeight_def (m : ℤ) :
    scaledCanonicalInvertibleShiftWeight m = 8 * canonicalInvertibleShiftWeight m := by
  rfl

private lemma prod_canonicalInvertibleShiftWeight_neg (n : ℕ) :
    (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (-(s : ℤ))) =
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have h1 : ∀ s ∈ Finset.range (n + 1),
      canonicalInvertibleShiftWeight (-(s : ℤ)) = (2 : ℝ)⁻¹ := fun s _ ↦ by
    rw [canonicalInvertibleShiftWeight_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (show -(s : ℤ) ≤ 0 by omega) h
  rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range, inv_pow]

private lemma prod_canonicalInvertibleShiftWeight_pos (n : ℕ) :
    (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ)) =
      (2 : ℝ)⁻¹ * (2 : ℝ) ^ n := by
  rw [Finset.prod_range_succ']
  have h0 : canonicalInvertibleShiftWeight (0 : ℤ) = (2 : ℝ)⁻¹ := by
    rw [canonicalInvertibleShiftWeight_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
  have h1 : ∀ s ∈ Finset.range n,
      canonicalInvertibleShiftWeight (((s + 1 : ℕ) : ℤ)) = 2 := fun s _ ↦ by
    rw [canonicalInvertibleShiftWeight_def]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [Nat.cast_zero, h0, Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range, mul_comm]

private lemma tendsto_inv_two_pow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
  simpa only [inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

private lemma tendsto_nat_mul_inv_two_pow :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (2 : ℝ)⁻¹) (by norm_num)
    simpa only [pow_one] using h1
  simpa only [inv_pow] using hpow

private lemma canonicalInvertibleShiftWeight_limits :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ *
        ∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (-(s : ℤ))) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦
        (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹)
        atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine squeeze_zero (fun n ↦ by rw [prod_canonicalInvertibleShiftWeight_neg]; positivity)
      (fun n ↦ ?_) (tendsto_inv_two_pow.comp (tendsto_add_atTop_nat 1))
    rw [prod_canonicalInvertibleShiftWeight_neg]
    change ((n : ℝ))⁻¹ * ((2 : ℝ) ^ (n + 1))⁻¹ ≤ ((2 : ℝ) ^ (n + 1))⁻¹
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h1 : ((n : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (by positivity)
  · have heq : (fun n : ℕ ↦
        (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (-(s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹) =
        fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
      ext n
      rw [prod_canonicalInvertibleShiftWeight_neg, prod_canonicalInvertibleShiftWeight_pos]
      rw [pow_succ, mul_inv_rev, mul_inv_rev, inv_inv]
      ring
    rw [heq]; simpa only [mul_zero] using tendsto_inv_two_pow.mul tendsto_inv_two_pow
  · have heq : (fun n : ℕ ↦ (n : ℝ) *
        (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹) =
        fun n : ℕ ↦ 2 * ((n : ℝ) * ((2 : ℝ) ^ n)⁻¹) := by
      ext n
      rw [prod_canonicalInvertibleShiftWeight_pos, mul_inv_rev, inv_inv]
      ring
    rw [heq]; simpa only [mul_zero] using tendsto_nat_mul_inv_two_pow.const_mul 2

/-- **Joint non-vacuity witness for Section 4 (Theorems 4.3, 4.4, 4.5, and 4.6)**: on
$\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$), the invertible bilateral weighted backward
shift $B$ with weight `canonicalInvertibleShiftWeight` jointly satisfies the hypotheses and
conclusions of Theorems 4.3(i)–(ii), 4.4, 4.5, and 4.6(i)–(ii). -/
theorem nonvacuity_invertible_and_prodMap_bilateralWeightedBackwardShift (hp : p ≠ ⊤) :
    ∃ hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((canonicalInvertibleShiftWeight m : ℝ) : 𝕜)‖ ≤ M,
      let B := bilateralWeightedBackwardShift p
        (fun m : ℤ ↦ (canonicalInvertibleShiftWeight m : 𝕜)) hbdd
      IsConvexCyclic B ∧ IsSuperConvexCyclic B ∧
        IsConvexCyclic (B.prodMap B) ∧ IsSuperConvexCyclic (B.prodMap B) := by
  have hw_pos (m : ℤ) : 0 < canonicalInvertibleShiftWeight m := by
    rw [canonicalInvertibleShiftWeight_def]; split_ifs <;> positivity
  have hw_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, m ≤ canonicalInvertibleShiftWeight r :=
    ⟨(2 : ℝ)⁻¹, by positivity, fun r ↦ by
      rw [canonicalInvertibleShiftWeight_def]; split_ifs <;> norm_num⟩
  have hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((canonicalInvertibleShiftWeight m : ℝ) : 𝕜)‖ ≤ M :=
    ⟨2, fun m ↦ by
      rw [RCLike.norm_ofReal, abs_of_pos (hw_pos m), canonicalInvertibleShiftWeight_def]
      split_ifs <;> norm_num⟩
  obtain ⟨hbwd, hprod, hfwd⟩ := canonicalInvertibleShiftWeight_limits
  refine ⟨hbdd, ?_, ?_, ?_, ?_⟩
  · refine isConvexCyclic_invertible_bilateralWeightedBackwardShift hp
      canonicalInvertibleShiftWeight hbdd hw_lb fun ε hε ↦ ?_
    exact ((hbwd.eventually (gt_mem_nhds hε)).and
      (hfwd.eventually (gt_mem_nhds hε))).frequently.mono fun _ ⟨h1, h2⟩ ↦ max_lt h1 h2
  · refine isSuperConvexCyclic_invertible_bilateralWeightedBackwardShift hp
      canonicalInvertibleShiftWeight hbdd hw_lb fun ε hε ↦ ?_
    exact ((hprod.eventually (gt_mem_nhds hε)).and
      (hfwd.eventually (gt_mem_nhds hε))).frequently.mono fun _ ⟨h1, h2⟩ ↦ max_lt h1 h2
  · exact isConvexCyclic_prodMap_bilateralWeightedBackwardShift hp canonicalInvertibleShiftWeight
      canonicalInvertibleShiftWeight hw_pos hbdd ⟨(2 : ℝ)⁻¹, by positivity, fun r _ ↦ by
        rw [canonicalInvertibleShiftWeight_def]; split_ifs <;> norm_num⟩
      hw_pos hbdd ⟨(2 : ℝ)⁻¹, by positivity, fun r _ ↦ by
        rw [canonicalInvertibleShiftWeight_def]; split_ifs <;> norm_num⟩
      hbwd hfwd hbwd hfwd
  · exact isSuperConvexCyclic_self_prodMap_bilateralWeightedBackwardShift hp
      canonicalInvertibleShiftWeight hw_pos hbdd ⟨(2 : ℝ)⁻¹, by positivity, fun r _ ↦ by
        rw [canonicalInvertibleShiftWeight_def]; split_ifs <;> norm_num⟩
      hprod hfwd

/-- **Distinct-shift non-vacuity witness for Theorem 4.5**: on $\ell^p(\mathbb{Z}, \mathbb{K})$
($1 \le p < \infty$), the distinct invertible shifts $B_1$ (weight
`canonicalInvertibleShiftWeight`) and $B_2$ (weight `scaledCanonicalInvertibleShiftWeight`, where
$b_m = 8 a_m$ so the cross-ratio $(\prod_{s=0}^n b_{-s})(\prod_{s=0}^n a_s)^{-1} \to +\infty$)
jointly satisfy the four-limit Theorem 4.5, yielding `IsSuperConvexCyclic (B₁.prodMap B₂)`. -/
theorem nonvacuity_distinct_prodMap_bilateralWeightedBackwardShift (hp : p ≠ ⊤) :
    ∃ habdd : ∃ M : ℝ, ∀ m : ℤ, ‖((canonicalInvertibleShiftWeight m : ℝ) : 𝕜)‖ ≤ M,
    ∃ hbbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((scaledCanonicalInvertibleShiftWeight m : ℝ) : 𝕜)‖ ≤ M,
      let B₁ := bilateralWeightedBackwardShift p
        (fun m : ℤ ↦ (canonicalInvertibleShiftWeight m : 𝕜)) habdd
      let B₂ := bilateralWeightedBackwardShift p
        (fun m : ℤ ↦ (scaledCanonicalInvertibleShiftWeight m : 𝕜)) hbbdd
      IsSuperConvexCyclic (B₁.prodMap B₂) := by
  have ha_pos (m : ℤ) : 0 < canonicalInvertibleShiftWeight m := by
    rw [canonicalInvertibleShiftWeight_def]; split_ifs <;> positivity
  have hb_pos (m : ℤ) : 0 < scaledCanonicalInvertibleShiftWeight m := by
    rw [scaledCanonicalInvertibleShiftWeight_def]; exact mul_pos (by norm_num) (ha_pos m)
  have habdd : ∃ M : ℝ, ∀ m : ℤ, ‖((canonicalInvertibleShiftWeight m : ℝ) : 𝕜)‖ ≤ M :=
    ⟨2, fun m ↦ by
      rw [RCLike.norm_ofReal, abs_of_pos (ha_pos m), canonicalInvertibleShiftWeight_def]
      split_ifs <;> norm_num⟩
  have hbbdd : ∃ M : ℝ, ∀ m : ℤ, ‖((scaledCanonicalInvertibleShiftWeight m : ℝ) : 𝕜)‖ ≤ M :=
    ⟨16, fun m ↦ by
      rw [RCLike.norm_ofReal, abs_of_pos (hb_pos m), scaledCanonicalInvertibleShiftWeight_def,
        canonicalInvertibleShiftWeight_def]
      split_ifs <;> norm_num⟩
  have ha_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ canonicalInvertibleShiftWeight r :=
    ⟨(2 : ℝ)⁻¹, by positivity, fun r _ ↦ by
      rw [canonicalInvertibleShiftWeight_def]; split_ifs <;> norm_num⟩
  have hb_lb : ∃ m : ℝ, 0 < m ∧ ∀ r : ℤ, r < 0 → m ≤ scaledCanonicalInvertibleShiftWeight r :=
    ⟨4, by positivity, fun r _ ↦ by
      rw [scaledCanonicalInvertibleShiftWeight_def, canonicalInvertibleShiftWeight_def]
      split_ifs <;> norm_num⟩
  obtain ⟨_, ha_prod, ha_fwd⟩ := canonicalInvertibleShiftWeight_limits
  have hb_prod : Tendsto (fun n : ℕ ↦
      (∏ s ∈ Finset.range (n + 1), scaledCanonicalInvertibleShiftWeight (-(s : ℤ))) *
      (∏ s ∈ Finset.range (n + 1), scaledCanonicalInvertibleShiftWeight (s : ℤ))⁻¹)
      atTop (nhds 0) := by
    refine ha_prod.congr fun n ↦ ?_
    simp_rw [scaledCanonicalInvertibleShiftWeight_def, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, mul_inv_rev]
    have h8 : (8 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    calc
      (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (-(s : ℤ))) *
          (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹
        = ((8 : ℝ) ^ (n + 1) * ((8 : ℝ) ^ (n + 1))⁻¹) *
            ((∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (-(s : ℤ))) *
              (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹) := by
          rw [mul_inv_cancel₀ h8, one_mul]
      _ = (8 : ℝ) ^ (n + 1) *
            (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (-(s : ℤ))) *
            ((∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹ *
              ((8 : ℝ) ^ (n + 1))⁻¹) := by ring
  have hb_fwd : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (∏ s ∈ Finset.range (n + 1), scaledCanonicalInvertibleShiftWeight (s : ℤ))⁻¹)
      atTop (nhds 0) := by
    refine squeeze_zero
      (fun n ↦ mul_nonneg (Nat.cast_nonneg n)
        (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (hb_pos _).le)))
      (fun n ↦ ?_) ha_fwd
    simp_rw [scaledCanonicalInvertibleShiftWeight_def, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, mul_inv_rev]
    have h8_le : ((8 : ℝ) ^ (n + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8))
    have hnn : 0 ≤ (n : ℝ) *
        (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹ :=
      mul_nonneg (Nat.cast_nonneg n)
        (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ (ha_pos _).le))
    calc
      (n : ℝ) * ((∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹ *
          ((8 : ℝ) ^ (n + 1))⁻¹)
        = ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹) *
            ((8 : ℝ) ^ (n + 1))⁻¹ := by ring
      _ ≤ ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left h8_le hnn
      _ = (n : ℝ) * (∏ s ∈ Finset.range (n + 1), canonicalInvertibleShiftWeight (s : ℤ))⁻¹ :=
          mul_one _
  exact ⟨habdd, hbbdd, isSuperConvexCyclic_prodMap_bilateralWeightedBackwardShift hp
    canonicalInvertibleShiftWeight scaledCanonicalInvertibleShiftWeight
    ha_pos habdd ha_lb hb_pos hbbdd hb_lb ha_prod ha_fwd hb_prod hb_fwd⟩

end NonVacuityWitness

end Papers.arxiv_2610_26978
