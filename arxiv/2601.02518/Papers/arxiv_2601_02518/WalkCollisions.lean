module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2601_02518.Defs

/-!
# Walk Collisions and Birthday-Scale Analysis for Independent Restarts

Formalization of Section 7 of Cadavid, Hoyos, Jorgenson, Smajlović, and Vélez
(`arXiv:2601.02518v1`): the product sample space $\Omega = G^T$ of $T$ independent restarts of
the half-lazy dyadic walk on $G = \mathrm{Subgroup.zpowers}\, b$,
coordinate projections $X_i(\omega) = \omega_i$, the product probability mass function
(`iidWalkProb` and `iidWalkPMF`), the collision event, the collision parameter
$s_2(t) = \sum_{x \in G} p_t(x)^2$, the colliding-pair count $Z(\omega)$, the exact
birthday-scale expectation identity $\mathrm{E}[Z] = \binom{T}{2} s_2(t)$, the universal
Cauchy--Schwarz lower bound $T(T - 1)/(2r) \le \mathrm{E}[Z]$, and large-time convergence as
$t \to \infty$.

## Main declarations

- `Papers.arxiv_2601_02518.walkCoord`,
  `Papers.arxiv_2601_02518.iidWalkProb`,
  `Papers.arxiv_2601_02518.iidWalkPMF`: product sample space, coordinate projections, real-valued
  independent-restart weights, and canonical Mathlib `PMF`.
- `Papers.arxiv_2601_02518.sum_iidWalkProb`,
  `Papers.arxiv_2601_02518.sum_iidWalkProb_coord_eq`,
  `Papers.arxiv_2601_02518.sum_iidWalkProb_pair_eq`: normalization, marginal laws, and pairwise
  independence of distinct coordinates.
- `Papers.arxiv_2601_02518.HasSampleCollision`,
  `Papers.arxiv_2601_02518.collisionParam`,
  `Papers.arxiv_2601_02518.collidingPairCount`,
  `Papers.arxiv_2601_02518.expectedCollidingPairs`: collision event, collision parameter $s_2(t)$,
  colliding-pair count $Z$, and expected colliding pairs $\mathrm{E}[Z]$.
- `Papers.arxiv_2601_02518.expectedCollidingPairs_eq`,
  `Papers.arxiv_2601_02518.tendsto_collisionParam`,
  `Papers.arxiv_2601_02518.tendsto_expectedCollidingPairs`,
  `Papers.arxiv_2601_02518.uniform_limit_le_expectedCollidingPairs`: exact expectation formula,
  large-time limits, and universal Cauchy--Schwarz lower bound.

## Source correspondence

Corresponds to Section 7 of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open scoped BigOperators
open Filter ProbabilityTheory Topology

/-! ### Private heat-kernel probability and ergodicity helpers via `GroupWalkMixing` -/

private noncomputable def dyadicHalfLazyDist (N : ℕ) (b : (ZMod N)ˣ)
    (s : Subgroup.zpowers b) : ℝ :=
  (1 / 2 : ℝ) * ((if s = 1 then (1 : ℝ) else 0) + dyadicStepDist N b s)

private lemma isProbDist_dyadicStepDist (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) :
    IsProbDist (dyadicStepDist N b) := by
  have hden_pos : (0 : ℝ) < 2 * (Nat.log 2 N + 2 : ℝ) := by positivity
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [dyadicStepDist_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  · simp_rw [dyadicStepDist_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hterm : ∀ t : ℕ, ∑ s : Subgroup.zpowers b,
        ((if s = dyadicStep b t then (1 : ℝ) else 0) +
          (if s = (dyadicStep b t)⁻¹ then (1 : ℝ) else 0)) = 2 := fun _ ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp [hden_pos.ne']

private lemma isProbDist_dyadicHalfLazyDist (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) :
    IsProbDist (dyadicHalfLazyDist N b) := by
  have hstep := isProbDist_dyadicStepDist N b
  refine ⟨fun s ↦ mul_nonneg (by norm_num)
    (add_nonneg (by split_ifs <;> norm_num) (hstep.nonneg s)), ?_⟩
  simp_rw [dyadicHalfLazyDist]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', hstep.sum_eq_one]
  simp; norm_num

private lemma dyadicHalfLazyDist_symm (N : ℕ) (b : (ZMod N)ˣ) (s : Subgroup.zpowers b) :
    dyadicHalfLazyDist N b s⁻¹ = dyadicHalfLazyDist N b s := by
  dsimp [dyadicHalfLazyDist]
  have h1 : (if s⁻¹ = (1 : Subgroup.zpowers b) then (1 : ℝ) else 0) = if s = 1 then 1 else 0 := by
    by_cases hs : s = 1 <;> simp [hs]
  have h2 : dyadicStepDist N b s⁻¹ = dyadicStepDist N b s := by
    rw [dyadicStepDist_apply, dyadicStepDist_apply]; congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [inv_eq_iff_eq_inv]
    rw [inv_inv, add_comm]
  rw [h1, h2]

private lemma dyadicHalfLazyMatrix_eq_groupWalkMatrix (N : ℕ) (b : (ZMod N)ˣ) :
    dyadicHalfLazyMatrix N b = groupWalkMatrix (dyadicHalfLazyDist N b) := by
  ext x y
  rw [dyadicHalfLazyMatrix_def, dyadicWalkMatrix_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, groupWalkMatrix_apply, groupWalkMatrix_apply, dyadicHalfLazyDist,
    smul_eq_mul]
  have hxy : x = y ↔ y * x⁻¹ = 1 :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ (eq_of_mul_inv_eq_one h).symm⟩
  simp [hxy]

private lemma dyadicHeatKernel_eq_groupConvPow (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) :
    dyadicHeatKernel N b t = TauCeti.groupConvPow (dyadicHalfLazyDist N b) t := by
  have hsymm : (dyadicHalfLazyMatrix N b ^ t).IsSymm := by
    rw [dyadicHalfLazyMatrix_eq_groupWalkMatrix]
    exact ((isSymm_groupWalkMatrix_iff _).mpr (dyadicHalfLazyDist_symm N b)).pow t
  ext x
  rw [dyadicHeatKernel_def, ← pi_single_one_vecMul_groupWalkMatrix_pow,
    ← dyadicHalfLazyMatrix_eq_groupWalkMatrix]
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hsymm.apply y x, mul_comm]

private lemma dyadicHeatKernel_nonneg_aux (N : ℕ) [NeZero N] (b : (ZMod N)ˣ)
    (t : ℕ) (x : Subgroup.zpowers b) : 0 ≤ dyadicHeatKernel N b t x :=
  dyadicHeatKernel_eq_groupConvPow N b t ▸
    (TauCeti.isProbDist_groupConvPow (isProbDist_dyadicHalfLazyDist N b) t).nonneg x

private lemma sum_dyadicHeatKernel_aux (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) :
    ∑ x : Subgroup.zpowers b, dyadicHeatKernel N b t x = 1 :=
  dyadicHeatKernel_eq_groupConvPow N b t ▸
    (TauCeti.isProbDist_groupConvPow (isProbDist_dyadicHalfLazyDist N b) t).sum_eq_one

private lemma tendsto_dyadicHeatKernel_aux {N : ℕ} [NeZero N] (b : (ZMod N)ˣ)
    (x : Subgroup.zpowers b) :
    Tendsto (fun t ↦ dyadicHeatKernel N b t x) atTop (𝓝 (1 / (orderOf b : ℝ))) := by
  set ν := dyadicHalfLazyDist N b
  have hν : IsProbDist ν := isProbDist_dyadicHalfLazyDist N b
  have h1_supp : (1 : Subgroup.zpowers b) ∈ walkSupport ν := by
    rw [mem_walkSupport_iff]; dsimp [ν, dyadicHalfLazyDist]; simp only [↓reduceIte]
    linarith [(isProbDist_dyadicStepDist N b).nonneg 1]
  have hstep0_supp : dyadicStep b 0 ∈ walkSupport ν := by
    rw [mem_walkSupport_iff]; dsimp [ν, dyadicHalfLazyDist]; rw [dyadicStepDist_apply]
    have hsingle := Finset.single_le_sum
      (f := fun t ↦ (if dyadicStep b 0 = dyadicStep b t then (1 : ℝ) else 0) +
        (if dyadicStep b 0 = (dyadicStep b t)⁻¹ then (1 : ℝ) else 0))
      (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_range.mpr (by omega : 0 < Nat.log 2 N + 2))
    have hterm0 : (1 : ℝ) ≤ (if dyadicStep b 0 = dyadicStep b 0 then (1 : ℝ) else 0) +
        (if dyadicStep b 0 = (dyadicStep b 0)⁻¹ then (1 : ℝ) else 0) := by
      simp only [↓reduceIte]; split_ifs <;> norm_num
    have hden_pos : (0 : ℝ) < 2 * (Nat.log 2 N + 2 : ℝ) := by positivity
    have hstep_pos : 0 < (1 / (2 * (Nat.log 2 N + 2 : ℝ))) *
        ∑ t ∈ Finset.range (Nat.log 2 N + 2),
          ((if dyadicStep b 0 = dyadicStep b t then (1 : ℝ) else 0) +
            (if dyadicStep b 0 = (dyadicStep b t)⁻¹ then (1 : ℝ) else 0)) :=
      mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hterm0.trans hsingle))
    have h0_nn : (0 : ℝ) ≤ if dyadicStep b 0 = 1 then 1 else 0 := by split_ifs <;> norm_num
    linarith
  have hgen : Subgroup.closure (walkSupport ν : Set (Subgroup.zpowers b)) = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
    rw [← show (dyadicStep b 0) ^ k = z from Subtype.ext (by simpa using hk)]
    exact zpow_mem (Subgroup.subset_closure hstep0_supp) k
  obtain ⟨n₀, hn₀_pos, hn₀_pos_all⟩ := isErgodicWalk_of_one_mem_walkSupport hν h1_supp hgen
  set L : ℝ := Finset.univ.inf' Finset.univ_nonempty (TauCeti.groupConvPow ν n₀)
  have hL_pos : 0 < L := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hn₀_pos_all s
  have hL_le : ∀ s : Subgroup.zpowers b, L ≤ TauCeti.groupConvPow ν n₀ s := fun s ↦
    Finset.inf'_le _ (Finset.mem_univ s)
  set cardG : ℝ := (Fintype.card (Subgroup.zpowers b) : ℝ)
  have hcardG_pos : 0 < cardG := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := 1 - cardG * L
  have hc_nn : 0 ≤ c := by
    have hsum := (TauCeti.isProbDist_groupConvPow hν n₀).sum_eq_one
    have hle : cardG * L ≤ ∑ s : Subgroup.zpowers b, TauCeti.groupConvPow ν n₀ s := by
      calc cardG * L = ∑ _s : Subgroup.zpowers b, L := by
            simp [cardG, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ ↦ hL_le s
    dsimp [c]; linarith
  have hc_lt_one : c < 1 := by dsimp [c]; nlinarith
  have hsubseq : Tendsto (fun k ↦ tvDistVec (TauCeti.groupConvPow ν (k * n₀))
      (TauCeti.uniformProb (Subgroup.zpowers b))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt_one) (fun _ ↦ tvDistVec_nonneg _ _)
      fun k ↦ (tvDistVec_le_sepDist (TauCeti.isProbDist_groupConvPow hν (k * n₀))).trans
        (sepDist_groupConvPow_mul_le_of_lower hν hL_le k)
  have htv : Tendsto (fun t ↦ tvDistVec (TauCeti.groupConvPow ν t)
      (TauCeti.uniformProb (Subgroup.zpowers b))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsubseq.comp (Nat.tendsto_div_const_atTop hn₀_pos.ne')) (fun _ ↦ tvDistVec_nonneg _ _)
      fun t ↦ tvDistVec_groupConvPow_antitone hν (Nat.div_mul_le_self t n₀)
  have hunif_x : TauCeti.uniformProb (Subgroup.zpowers b) x = 1 / (orderOf b : ℝ) := by
    rw [TauCeti.uniformProb_apply, Fintype.card_zpowers, one_div]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul htv)
    (fun _ ↦ norm_nonneg _) fun t ↦ ?_)
  rw [Real.norm_eq_abs, dyadicHeatKernel_eq_groupConvPow, ← hunif_x, tvDistVec_apply]
  have hle_sum := Finset.single_le_sum
    (f := fun y : Subgroup.zpowers b ↦
      |TauCeti.groupConvPow ν t y - TauCeti.uniformProb (Subgroup.zpowers b) y|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
  linarith

/-! ### Independent-restart sample space, coordinates, and product law -/

/-- Coordinate projection $X_i : G^T \to G$ sending $\omega = (x_1, \dots, x_T)$ to $x_i$, where
$G = \mathrm{Subgroup.zpowers}\, b$. -/
def walkCoord {N T : ℕ} {b : (ZMod N)ˣ} (i : Fin T)
    (ω : Fin T → Subgroup.zpowers b) : Subgroup.zpowers b :=
  ω i

/-- Unfolding lemma for `walkCoord`. -/
lemma walkCoord_def {N T : ℕ} {b : (ZMod N)ˣ} (i : Fin T)
    (ω : Fin T → Subgroup.zpowers b) :
    walkCoord i ω = ω i := by
  unfold walkCoord; rfl

/-- Evaluation lemma for `walkCoord`. -/
@[simp, grind =]
lemma walkCoord_apply {N T : ℕ} {b : (ZMod N)ˣ} (i : Fin T)
    (ω : Fin T → Subgroup.zpowers b) :
    walkCoord i ω = ω i := by
  unfold walkCoord; rfl

/-- Product probability weight of $T$ independent restarts at time $t$ of the half-lazy dyadic
walk on $G = \mathrm{Subgroup.zpowers}\, b$ started at the identity:
$\Pr((X_1, \dots, X_T) = \omega) = \prod_{i=1}^T p(1, \omega_i; t)$. -/
noncomputable def iidWalkProb (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    (ω : Fin T → Subgroup.zpowers b) : ℝ :=
  ∏ i : Fin T, dyadicTransitionProb N b 1 (ω i) t

/-- Unfolding lemma for `iidWalkProb`. -/
lemma iidWalkProb_def (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    (ω : Fin T → Subgroup.zpowers b) :
    iidWalkProb N b t T ω = ∏ i : Fin T, dyadicTransitionProb N b 1 (ω i) t := by
  unfold iidWalkProb; rfl

/-- `iidWalkProb` written in terms of the heat kernel `dyadicHeatKernel N b t`. -/
theorem iidWalkProb_eq_prod_heatKernel (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    (ω : Fin T → Subgroup.zpowers b) :
    iidWalkProb N b t T ω = ∏ i : Fin T, dyadicHeatKernel N b t (ω i) := by
  simp [iidWalkProb_def]

/-- Every probability weight `iidWalkProb N b t T ω` is nonnegative. -/
theorem iidWalkProb_nonneg (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    (ω : Fin T → Subgroup.zpowers b) :
    0 ≤ iidWalkProb N b t T ω := by
  rw [iidWalkProb_eq_prod_heatKernel]
  exact Finset.prod_nonneg fun i _ ↦ dyadicHeatKernel_nonneg_aux N b t (ω i)

/-- The independent-restart weights `iidWalkProb N b t T` sum to `1` over all $\omega \in G^T$. -/
@[simp]
theorem sum_iidWalkProb (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ) :
    ∑ ω : Fin T → Subgroup.zpowers b, iidWalkProb N b t T ω = 1 := by
  simp_rw [iidWalkProb_eq_prod_heatKernel]
  rw [← Fintype.prod_sum (fun (_ : Fin T) (x : Subgroup.zpowers b) ↦ dyadicHeatKernel N b t x)]
  simp [sum_dyadicHeatKernel_aux]

/-- Canonical Mathlib `PMF` on $\Omega = (\mathrm{Fin}\, T \to \mathrm{Subgroup.zpowers}\, b)$
induced by $T$ independent restarts at time $t$ of the half-lazy dyadic walk. -/
noncomputable def iidWalkPMF (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ) :
    PMF (Fin T → Subgroup.zpowers b) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (iidWalkProb N b t T ω)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ iidWalkProb_nonneg N b t T ω),
      sum_iidWalkProb, ENNReal.ofReal_one]

/-- Pointwise evaluation of `iidWalkPMF`. -/
lemma iidWalkPMF_apply (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    (ω : Fin T → Subgroup.zpowers b) :
    iidWalkPMF N b t T ω = ENNReal.ofReal (iidWalkProb N b t T ω) := by
  unfold iidWalkPMF
  exact PMF.ofFintype_apply _ ω

/-- Real value of `iidWalkPMF N b t T ω` recovers `iidWalkProb N b t T ω`. -/
@[simp]
theorem toReal_iidWalkPMF_apply (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    (ω : Fin T → Subgroup.zpowers b) :
    (iidWalkPMF N b t T ω).toReal = iidWalkProb N b t T ω := by
  rw [iidWalkPMF_apply, ENNReal.toReal_ofReal (iidWalkProb_nonneg N b t T ω)]

/-- Marginal law of coordinate `i` under independent restarts:
$\Pr(X_i = x) = p_t(x) = \mathrm{dyadicHeatKernel}\, N\, b\, t\, x$. -/
theorem sum_iidWalkProb_coord_eq {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    (i : Fin T) (x : Subgroup.zpowers b) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Subgroup.zpowers b ↦ walkCoord i ω = x),
        iidWalkProb N b t T ω =
      dyadicHeatKernel N b t x := by
  let g : Fin T → Subgroup.zpowers b → ℝ := fun k z ↦
    if k = i then (if z = x then dyadicHeatKernel N b t z else 0) else dyadicHeatKernel N b t z
  have hsum_eq :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Subgroup.zpowers b ↦ walkCoord i ω = x),
          iidWalkProb N b t T ω =
        ∑ ω : Fin T → Subgroup.zpowers b, ∏ k : Fin T, g k (ω k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω i = x
    · have hω' : walkCoord i ω = x := hω
      simp only [hω', ↓reduceIte, iidWalkProb_eq_prod_heatKernel]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [g, hω]
      · simp [g, hki]
    · have hω' : ¬ walkCoord i ω = x := hω
      simp only [hω', ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [g, hω]
  rw [hsum_eq, ← Fintype.prod_sum g]
  have hfactor : ∀ k : Fin T,
      ∑ z : Subgroup.zpowers b, g k z = if k = i then dyadicHeatKernel N b t x else 1 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [g]
    · simp [g, hki, sum_dyadicHeatKernel_aux]
  simp_rw [hfactor]
  simp

/-- Pairwise independence of distinct coordinates `i ≠ j` under independent restarts:
$\Pr(X_i = x,\ X_j = y) = p_t(x) p_t(y)$. -/
theorem sum_iidWalkProb_pair_eq {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    {i j : Fin T} (hij : i ≠ j) (x y : Subgroup.zpowers b) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin T → Subgroup.zpowers b ↦ walkCoord i ω = x ∧ walkCoord j ω = y),
        iidWalkProb N b t T ω =
      dyadicHeatKernel N b t x * dyadicHeatKernel N b t y := by
  let g : Fin T → Subgroup.zpowers b → ℝ := fun k z ↦
    if k = i then (if z = x then dyadicHeatKernel N b t z else 0)
    else if k = j then (if z = y then dyadicHeatKernel N b t z else 0)
    else dyadicHeatKernel N b t z
  have hsum_eq :
      ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin T → Subgroup.zpowers b ↦ walkCoord i ω = x ∧ walkCoord j ω = y),
          iidWalkProb N b t T ω =
        ∑ ω : Fin T → Subgroup.zpowers b, ∏ k : Fin T, g k (ω k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω i = x ∧ ω j = y
    · have hω' : walkCoord i ω = x ∧ walkCoord j ω = y := hω
      simp only [hω', and_self, ↓reduceIte, iidWalkProb_eq_prod_heatKernel]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [g, hω.1]
      · by_cases hkj : k = j
        · subst hkj; simp [g, hki, hω.2]
        · simp [g, hki, hkj]
    · have hω' : ¬ (walkCoord i ω = x ∧ walkCoord j ω = y) := hω
      simp only [hω', ↓reduceIte]
      symm
      by_cases hi : ω i = x
      · have hj : ω j ≠ y := fun hj ↦ hω ⟨hi, hj⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [g, hij.symm, hj]
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [g, hi]
  rw [hsum_eq, ← Fintype.prod_sum g]
  have hfactor : ∀ k : Fin T,
      ∑ z : Subgroup.zpowers b, g k z =
        if k = i then dyadicHeatKernel N b t x
        else if k = j then dyadicHeatKernel N b t y
        else 1 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [g]
    · by_cases hkj : k = j
      · subst hkj; simp [g, hki]
      · simp [g, hki, hkj, sum_dyadicHeatKernel_aux]
  simp_rw [hfactor]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  simp only [hij.symm, ↓reduceIte]
  have hrest :
      ∏ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then dyadicHeatKernel N b t x
          else if k = j then dyadicHeatKernel N b t y else 1) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  rw [hrest, mul_one]

/-! ### Collision event, collision parameter $s_2(t)$, and birthday-scale expectation -/

/-- Collision event in a $T$-tuple of independent walk endpoints: there exist indices $i < j$
such that $X_i(\omega) = X_j(\omega)$. -/
def HasSampleCollision {N T : ℕ} {b : (ZMod N)ˣ}
    (ω : Fin T → Subgroup.zpowers b) : Prop :=
  ∃ i j : Fin T, i < j ∧ walkCoord i ω = walkCoord j ω

/-- Characterization of `HasSampleCollision`. -/
@[simp]
lemma hasSampleCollision_iff {N T : ℕ} {b : (ZMod N)ˣ}
    (ω : Fin T → Subgroup.zpowers b) :
    HasSampleCollision ω ↔ ∃ i j : Fin T, i < j ∧ walkCoord i ω = walkCoord j ω := by
  unfold HasSampleCollision; rfl

/-- Equivalent vertex-quantified characterization of `HasSampleCollision`: there exist indices
$i < j$ and a group element $x \in \mathrm{Subgroup.zpowers}\, b$ with
$X_i(\omega) = x$ and $X_j(\omega) = x$. -/
theorem hasSampleCollision_iff_exists_vertex {N T : ℕ} {b : (ZMod N)ˣ}
    (ω : Fin T → Subgroup.zpowers b) :
    HasSampleCollision ω ↔
      ∃ i j : Fin T, i < j ∧ ∃ x : Subgroup.zpowers b, walkCoord i ω = x ∧ walkCoord j ω = x := by
  rw [hasSampleCollision_iff]
  exact ⟨fun ⟨i, j, hij, heq⟩ ↦ ⟨i, j, hij, walkCoord i ω, rfl, heq.symm⟩,
    fun ⟨i, j, hij, x, hx1, hx2⟩ ↦ ⟨i, j, hij, hx1.trans hx2.symm⟩⟩

/-- Collision parameter at time `t`:
$s_2(t) = \sum_{x \in G} p_t(x)^2 = \sum_{x \in G} p(1, x; t)^2$. -/
noncomputable def collisionParam (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) : ℝ :=
  ∑ x : Subgroup.zpowers b, (dyadicHeatKernel N b t x) ^ 2

/-- Unfolding lemma for `collisionParam`. -/
lemma collisionParam_def (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) :
    collisionParam N b t = ∑ x : Subgroup.zpowers b, (dyadicHeatKernel N b t x) ^ 2 := by
  unfold collisionParam; rfl

/-- `collisionParam` expressed in terms of `dyadicTransitionProb`. -/
theorem collisionParam_eq_sum_transitionProb (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) :
    collisionParam N b t = ∑ x : Subgroup.zpowers b, (dyadicTransitionProb N b 1 x t) ^ 2 := by
  simp [collisionParam_def]

/-- At time `t = 0`, the walk is concentrated at `1`, so `collisionParam N b 0 = 1`. -/
@[simp]
theorem collisionParam_zero (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) :
    collisionParam N b 0 = 1 := by
  rw [collisionParam_def, dyadicHeatKernel_eq_groupConvPow, TauCeti.groupConvPow_zero,
    Finset.sum_eq_single (1 : Subgroup.zpowers b)]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact (h (Finset.mem_univ 1)).elim

/-- `collisionParam N b t` is nonnegative for all `t`. -/
theorem collisionParam_nonneg (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) :
    0 ≤ collisionParam N b t := by
  rw [collisionParam_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- By Cauchy--Schwarz, `collisionParam N b t` is always at least the uniform value
`1 / orderOf b`. -/
theorem inv_orderOf_le_collisionParam (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) :
    1 / (orderOf b : ℝ) ≤ collisionParam N b t := by
  have hr_pos : (0 : ℝ) < (orderOf b : ℝ) := by exact_mod_cast orderOf_pos b
  rw [div_le_iff₀ hr_pos, collisionParam_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Subgroup.zpowers b))
    (fun x ↦ dyadicHeatKernel N b t x) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, sum_dyadicHeatKernel_aux, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_zpowers, nsmul_eq_mul] at hcs
  linarith

/-- Since `dyadicHeatKernel N b t` is a probability distribution, `collisionParam N b t ≤ 1`. -/
theorem collisionParam_le_one (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t : ℕ) :
    collisionParam N b t ≤ 1 := by
  rw [collisionParam_def]
  have hle : ∀ x : Subgroup.zpowers b, dyadicHeatKernel N b t x ≤ 1 := fun x ↦ by
    have hsum := sum_dyadicHeatKernel_aux N b t
    have hsingle : dyadicHeatKernel N b t x ≤ ∑ y : Subgroup.zpowers b, dyadicHeatKernel N b t y :=
      Finset.single_le_sum (fun y _ ↦ dyadicHeatKernel_nonneg_aux N b t y) (Finset.mem_univ x)
    linarith
  calc ∑ x : Subgroup.zpowers b, (dyadicHeatKernel N b t x) ^ 2
      ≤ ∑ x : Subgroup.zpowers b, dyadicHeatKernel N b t x := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hnn := dyadicHeatKernel_nonneg_aux N b t x
        nlinarith [hle x]
    _ = 1 := sum_dyadicHeatKernel_aux N b t

/-- Number of colliding pairs $Z(\omega) = \#\{(i, j) : i < j,\ X_i(\omega) = X_j(\omega)\}$
among $T$ independent walk endpoints. -/
def collidingPairCount {N T : ℕ} {b : (ZMod N)ˣ}
    (ω : Fin T → Subgroup.zpowers b) : ℕ :=
  ((Finset.univ.product Finset.univ).filter
    fun p : Fin T × Fin T ↦ p.1 < p.2 ∧ walkCoord p.1 ω = walkCoord p.2 ω).card

/-- Unfolding lemma for `collidingPairCount`. -/
lemma collidingPairCount_def {N T : ℕ} {b : (ZMod N)ˣ}
    (ω : Fin T → Subgroup.zpowers b) :
    collidingPairCount ω =
      ((Finset.univ.product Finset.univ).filter
        fun p : Fin T × Fin T ↦ p.1 < p.2 ∧ walkCoord p.1 ω = walkCoord p.2 ω).card := by
  unfold collidingPairCount; rfl

/-- The colliding-pair count is positive if and only if a collision occurs. -/
theorem collidingPairCount_pos_iff {N T : ℕ} {b : (ZMod N)ˣ}
    (ω : Fin T → Subgroup.zpowers b) :
    0 < collidingPairCount ω ↔ HasSampleCollision ω := by
  rw [collidingPairCount_def, Finset.card_pos, hasSampleCollision_iff]
  constructor
  · rintro ⟨⟨i, j⟩, hmem⟩
    obtain ⟨_, hij, heq⟩ := Finset.mem_filter.mp hmem
    exact ⟨i, j, hij, heq⟩
  · rintro ⟨i, j, hij, heq⟩
    exact ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij, heq⟩⟩

/-- Expected number of colliding pairs $\mathrm{E}[Z]$ among $T$ independent restarts at time `t`
of the half-lazy dyadic walk on `Subgroup.zpowers b`. -/
noncomputable def expectedCollidingPairs (N : ℕ) [NeZero N] (b : (ZMod N)ˣ)
    (t T : ℕ) : ℝ :=
  ∑ ω : Fin T → Subgroup.zpowers b, iidWalkProb N b t T ω * (collidingPairCount ω : ℝ)

/-- Unfolding lemma for `expectedCollidingPairs`. -/
lemma expectedCollidingPairs_def (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ) :
    expectedCollidingPairs N b t T =
      ∑ ω : Fin T → Subgroup.zpowers b, iidWalkProb N b t T ω * (collidingPairCount ω : ℝ) := by
  unfold expectedCollidingPairs; rfl

/-- Expresses `expectedCollidingPairs` directly in terms of the canonical Mathlib `PMF`
`iidWalkPMF`. -/
theorem expectedCollidingPairs_eq_sum_pmf (N : ℕ) [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ) :
    expectedCollidingPairs N b t T =
      ∑ ω : Fin T → Subgroup.zpowers b,
        (iidWalkPMF N b t T ω).toReal * (collidingPairCount ω : ℝ) := by
  simp [expectedCollidingPairs_def]

/-- Probability that two distinct independent restarts `i ≠ j` land at the same vertex equals the
collision parameter `collisionParam N b t`. -/
theorem sum_iidWalkProb_collision_pair {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ)
    {i j : Fin T} (hij : i ≠ j) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin T → Subgroup.zpowers b ↦ walkCoord i ω = walkCoord j ω),
        iidWalkProb N b t T ω =
      collisionParam N b t := by
  have hfiber :
      ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin T → Subgroup.zpowers b ↦ walkCoord i ω = walkCoord j ω),
          iidWalkProb N b t T ω =
        ∑ x : Subgroup.zpowers b,
          ∑ ω ∈ Finset.univ.filter
            (fun ω : Fin T → Subgroup.zpowers b ↦ walkCoord i ω = x ∧ walkCoord j ω = x),
            iidWalkProb N b t T ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω ↦ walkCoord i ω) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨heq, hx⟩ ↦ ⟨hx, heq.symm.trans hx⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1.trans hx2.symm, hx1⟩⟩
  rw [hfiber, collisionParam_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_iidWalkProb_pair_eq b t T hij x x, sq]

private lemma card_orderedPairs_fin (T : ℕ) :
    ((Finset.univ.product Finset.univ).filter fun p : Fin T × Fin T ↦ p.1 < p.2).card =
      Nat.choose T 2 := by
  have hbi :
      ((Finset.univ.product Finset.univ).filter fun p : Fin T × Fin T ↦ p.1 < p.2) =
        Finset.univ.biUnion (fun j : Fin T ↦
          (Finset.univ.filter fun i : Fin T ↦ i < j).image (fun i ↦ (i, j))) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_univ,
      and_self, true_and, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨fun hij ↦ ⟨j, i, hij, rfl⟩, fun ⟨j', i', hi', heq⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hi'⟩
  rw [hbi, Finset.card_biUnion]
  · have hterm : ∀ j : Fin T,
        ((Finset.univ.filter fun i : Fin T ↦ i < j).image (fun i ↦ (i, j))).card = j.1 := by
      intro j
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      have hcard :
          (Finset.univ.filter fun i : Fin T ↦ i < j).card = (Finset.range j.1).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro k hk
          have hlt : k < j.1 := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_trans hlt j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [hcard, Finset.card_range]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) T, Finset.sum_range_id, Nat.choose_two_right]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp₂
    exact hne (Prod.mk.inj h2).2.symm

/-- Exact birthday-scale expectation identity: the expected number of colliding pairs among $T$
independent restarts at time `t` equals $\binom{T}{2} \cdot s_2(t)$. -/
theorem expectedCollidingPairs_eq {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ) :
    expectedCollidingPairs N b t T = (Nat.choose T 2 : ℝ) * collisionParam N b t := by
  let P : Finset (Fin T × Fin T) :=
    (Finset.univ.product Finset.univ).filter fun p : Fin T × Fin T ↦ p.1 < p.2
  have hcount : ∀ ω : Fin T → Subgroup.zpowers b,
      (collidingPairCount ω : ℝ) =
        ∑ p ∈ P, if walkCoord p.1 ω = walkCoord p.2 ω then (1 : ℝ) else 0 := by
    intro ω
    rw [collidingPairCount_def, ← Finset.sum_filter]
    have hsub :
        (P.filter fun p : Fin T × Fin T ↦ walkCoord p.1 ω = walkCoord p.2 ω) =
          (Finset.univ.product Finset.univ).filter
            fun p : Fin T × Fin T ↦ p.1 < p.2 ∧ walkCoord p.1 ω = walkCoord p.2 ω := by
      ext p
      simp [P]
    rw [hsub]
    simp
  rw [expectedCollidingPairs_def]
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpair : ∀ p ∈ P,
      ∑ ω : Fin T → Subgroup.zpowers b,
          iidWalkProb N b t T ω * (if walkCoord p.1 ω = walkCoord p.2 ω then (1 : ℝ) else 0) =
        collisionParam N b t := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hrewrite :
        ∑ ω : Fin T → Subgroup.zpowers b,
            iidWalkProb N b t T ω * (if walkCoord p.1 ω = walkCoord p.2 ω then (1 : ℝ) else 0) =
          ∑ ω ∈ Finset.univ.filter
            (fun ω : Fin T → Subgroup.zpowers b ↦ walkCoord p.1 ω = walkCoord p.2 ω),
            iidWalkProb N b t T ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      split_ifs <;> ring
    rw [hrewrite, sum_iidWalkProb_collision_pair b t T (ne_of_lt hlt)]
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul, card_orderedPairs_fin T]

/-- As $t \to \infty$, the collision parameter $s_2(t)$ converges to $1 / \mathrm{orderOf}\, b$. -/
theorem tendsto_collisionParam {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) :
    Tendsto (fun t ↦ collisionParam N b t) atTop (𝓝 (1 / (orderOf b : ℝ))) := by
  have hr_pos : (0 : ℝ) < (orderOf b : ℝ) := by exact_mod_cast orderOf_pos b
  have hsum :
      Tendsto (fun t ↦ ∑ x : Subgroup.zpowers b, (dyadicHeatKernel N b t x) ^ 2) atTop
        (𝓝 (∑ _x : Subgroup.zpowers b, (1 / (orderOf b : ℝ)) ^ 2)) :=
    tendsto_finsetSum _ fun x _ ↦ (tendsto_dyadicHeatKernel_aux b x).pow 2
  have hlim :
      ∑ _x : Subgroup.zpowers b, (1 / (orderOf b : ℝ)) ^ 2 = 1 / (orderOf b : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_zpowers, nsmul_eq_mul]
    field_simp [hr_pos.ne']
  rw [hlim] at hsum
  exact hsum.congr fun t ↦ (collisionParam_def N b t).symm

private lemma cast_choose_two (T : ℕ) :
    (Nat.choose T 2 : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  cases T with
  | zero => simp
  | succ k =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hdvd : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    rw [Nat.cast_div hdvd (by norm_num)]; push_cast; ring

/-- Large-time birthday-scale asymptotics: as $t \to \infty$, the expected number of colliding
pairs among $T$ independent restarts converges to $T(T - 1) / (2 \, \mathrm{orderOf}\, b)$. -/
theorem tendsto_expectedCollidingPairs {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (T : ℕ) :
    Tendsto (fun t ↦ expectedCollidingPairs N b t T) atTop
      (𝓝 (((T : ℝ) * ((T : ℝ) - 1)) / (2 * (orderOf b : ℝ)))) := by
  have hmul := (tendsto_const_nhds (x := (Nat.choose T 2 : ℝ))).mul (tendsto_collisionParam b)
  rw [show (Nat.choose T 2 : ℝ) * (1 / (orderOf b : ℝ)) =
      ((T : ℝ) * ((T : ℝ) - 1)) / (2 * (orderOf b : ℝ)) by rw [cast_choose_two T]; ring] at hmul
  exact hmul.congr fun t ↦ (expectedCollidingPairs_eq b t T).symm

/-- Universal finite-time lower bound: for every time $t$ and sample size $T$, the expected number
of colliding pairs is at least the uniform limit $T(T - 1) / (2 \, \mathrm{orderOf}\, b)$. -/
theorem uniform_limit_le_expectedCollidingPairs {N : ℕ} [NeZero N] (b : (ZMod N)ˣ) (t T : ℕ) :
    ((T : ℝ) * ((T : ℝ) - 1)) / (2 * (orderOf b : ℝ)) ≤ expectedCollidingPairs N b t T := by
  rw [expectedCollidingPairs_eq,
    show ((T : ℝ) * ((T : ℝ) - 1)) / (2 * (orderOf b : ℝ)) =
      (Nat.choose T 2 : ℝ) * (1 / (orderOf b : ℝ)) by rw [cast_choose_two T]; ring]
  exact mul_le_mul_of_nonneg_left (inv_orderOf_le_collisionParam N b t) (Nat.cast_nonneg _)

/-! ### Concrete intended-domain witness -/

/-- Concrete intended-domain witness for collision bounds at $N = 21$, $b = 4$ (order $3$), and
$T = 2$: at $t = 0$ the expected colliding-pair count equals $1$, at every time $t$ it equals
$s_2(t)$, and as $t \to \infty$ it converges to $1 / 3$. -/
theorem witness_collisions_twentyOne :
    ∃ b : (ZMod 21)ˣ, orderOf b = 3 ∧
      expectedCollidingPairs 21 b 0 2 = 1 ∧
      (∀ t : ℕ, expectedCollidingPairs 21 b t 2 = collisionParam 21 b t) ∧
      Tendsto (fun t ↦ expectedCollidingPairs 21 b t 2) atTop (𝓝 (1 / 3 : ℝ)) := by
  let b : (ZMod 21)ˣ := Units.mkOfMulEqOne (4 : ZMod 21) 16 (by decide)
  have hord : orderOf b = 3 := by
    have hpow : b ^ 3 = 1 := by ext; change (4 : ZMod 21) ^ 3 = 1; decide
    have hne1 : b ^ 1 ≠ 1 := fun h ↦ absurd (congrArg Units.val (by simpa using h)) (by decide)
    have hne2 : b ^ 2 ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by decide)
    have hpos : 0 < orderOf b := orderOf_pos b
    have hle : orderOf b ≤ 3 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hpow)
    interval_cases h : orderOf b
    · exact absurd (h ▸ pow_orderOf_eq_one b) hne1
    · exact absurd (h ▸ pow_orderOf_eq_one b) hne2
    · rfl
  refine ⟨b, hord, by rw [expectedCollidingPairs_eq, collisionParam_zero]; norm_num,
    fun t ↦ by rw [expectedCollidingPairs_eq]; norm_num, ?_⟩
  have htend := tendsto_expectedCollidingPairs (N := 21) b 2
  rw [hord] at htend
  rwa [show (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) / (2 * ((3 : ℕ) : ℝ)) = (1 / 3 : ℝ) by norm_num]
    at htend

end Papers.arxiv_2601_02518
