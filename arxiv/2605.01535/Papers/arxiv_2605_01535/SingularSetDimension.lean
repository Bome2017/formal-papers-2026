module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.SingularSetTower

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Singular Set Hausdorff Dimension Lower Bounds

This module formalizes the singular-set Hausdorff dimension theorem (`\label{dimension}`, lines
266–279 and 469–553) of Stanislav Hencl and Yi Ru-Ya Zhang, *Bounded Continuous weak quasiregular
mappings that fail to be quasiregular* (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`):

1. **Local $W^{1, p}_{\mathrm{loc}}$ convergence and global weak quasiregularity**
   (`exists_weaklyQuasiregular_cantor_singularSet`):
   localizing the Cantor-branching exact ball-packing tower (`exists_cantor_packing_tower`) to
   bounded stage-0 ball hulls $W_B$ and passing to a countable ball exhaustion of $\Omega$, the
   iterated limit $f$ lies in $W^{1, p}_{\mathrm{loc}}(\Omega; E)$, is weakly $K$-quasiregular,
   and satisfies $\dim_{\mathcal{H}}(S_f) \ge s_{\mathrm{target}}$.
2. **Main singular-set dimension bounds** (`theorem_dimension_first`, `theorem_dimension_second`,
   `theorem_dimension`):
   * For every $n \ge 3$, $K \ge 1$, $\epsilon > 0$, and nonempty open $\Omega \subseteq E$,
     there exists a weakly $K$-quasiregular map $f \in W^{1, 1}_{\mathrm{loc}}(\Omega; E)$
     with $\dim_{\mathcal{H}}(S_f) \ge \min\{nK/(K + 1), n - 1\} - \epsilon$.
   * For every $n \ge 3$, $\epsilon > 0$, nonempty open $\Omega \subseteq E$, and $p \in (1, n)$,
     there exist $K_p \ge 1$ and a weakly $K_p$-quasiregular map
     $f \in W^{1, p}_{\mathrm{loc}}(\Omega; E)$ with
     $\dim_{\mathcal{H}}(S_f) \ge n - p - \epsilon$.

## Main declarations

* `Papers.«arxiv-2605.01535».theorem_dimension_first`,
  `Papers.«arxiv-2605.01535».theorem_dimension_second`,
  `Papers.«arxiv-2605.01535».theorem_dimension`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 266–279, 469–553 (`\begin{thm}\label{dimension}`):
    `theorem_dimension_first`, `theorem_dimension_second`, `theorem_dimension`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section SingularSetDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every finite-stage approximation `iteratedApprox c r a α k` belongs to `W^{1, p}(W)` on any
bounded open set `W : Opens E`. -/
private lemma memW1p_iteratedApprox_of_isBounded
    {W : Opens E} (hWbdd : Bornology.IsBounded (W : Set E))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) {p : ℝ≥0∞} (k : ℕ) :
    MemW1p p W (iteratedApprox c r a α k) := by
  obtain ⟨M, hM⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα k
  obtain ⟨K₀, hK₀⟩ := hWbdd.subset_closedBall (0 : E)
  have hloc : LocallyLipschitzOn (W : Set E) (iteratedApprox c r a α k) := fun x _ ↦
    let ⟨K', t, ht, hKt⟩ := hM.locallyLipschitz x
    ⟨K', t, mem_nhdsWithin_of_mem_nhds ht, hKt⟩
  have hw1p_loc : MemW1pLoc volume W p (iteratedApprox c r a α k) :=
    (hloc.memW1pLoc (q := p)).1
  have : IsFiniteMeasure (volume.restrict (W : Set E)) :=
    ⟨by simpa using hWbdd.measure_lt_top⟩
  have hmem_f : MemLp (iteratedApprox c r a α k) p (volume.restrict (W : Set E)) := by
    refine MemLp.of_bound hM.continuous.aestronglyMeasurable
      ((M : ℝ) * max K₀ 0 + ‖iteratedApprox c r a α k 0‖) ?_
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    have hx_cb : ‖x‖ ≤ max K₀ 0 :=
      (mem_closedBall_zero_iff.1 (hK₀ hx)).trans (le_max_left _ _)
    have hlip0 := hM.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip0
    have hmul_cb : (M : ℝ) * ‖x‖ ≤ (M : ℝ) * max K₀ 0 :=
      mul_le_mul_of_nonneg_left hx_cb (NNReal.coe_nonneg M)
    calc ‖iteratedApprox c r a α k x‖
        = ‖(iteratedApprox c r a α k x - iteratedApprox c r a α k 0) +
            iteratedApprox c r a α k 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖iteratedApprox c r a α k x - iteratedApprox c r a α k 0‖ +
            ‖iteratedApprox c r a α k 0‖ := norm_add_le _ _
      _ ≤ (M : ℝ) * max K₀ 0 + ‖iteratedApprox c r a α k 0‖ := by linarith
  have hmem_df : MemLp (weakFDeriv W (iteratedApprox c r a α k)) p
      (volume.restrict (W : Set E)) := by
    have hae : weakFDeriv W (iteratedApprox c r a α k) =ᵐ[volume.restrict (W : Set E)]
        fderiv ℝ (iteratedApprox c r a α k) :=
      (hloc.memW1pLoc (q := p)).2
    have hbound : ∀ x ∈ (W : Set E), ‖fderiv ℝ (iteratedApprox c r a α k) x‖ ≤ M := fun x _ ↦
      norm_fderiv_le_of_lipschitz ℝ hM
    have htop : MemLp (fderiv ℝ (iteratedApprox c r a α k)) ∞ (volume.restrict (W : Set E)) :=
      memLp_top_of_bound (measurable_fderiv ℝ _).aestronglyMeasurable M
        ((ae_restrict_mem W.isOpen.measurableSet).mono hbound)
    exact (htop.mono_exponent le_top).ae_eq hae.symm
  exact memW1p_def.2 ⟨hmem_f, weakFDeriv W (iteratedApprox c r a α k),
    memW1pLoc_hasWeakFDerivOn_weakFDeriv hw1p_loc, hmem_df⟩

/-- **Core parametric construction for singular-set dimension bounds**: for `3 ≤ n`, nonempty
open `Ω ⊆ E`, `1 ≤ K`, `1 < α` with `max 1 (α - 1) / min 1 (α - 1) ≤ K`, `1 < p` with
`p * α < n`, and any `s_target < n * (α - 1) / α`, there exists a weakly `K`-quasiregular mapping
`f ∈ W^{1, p}_loc(Ω; E)` with `ENNReal.ofReal s_target ≤ dimH (singularSet Ω f)`. -/
private lemma exists_weaklyQuasiregular_cantor_singularSet (hn : 3 ≤ finrank ℝ E)
    {Ω : Opens E} (hΩne : (Ω : Set E).Nonempty)
    {K α : ℝ} (hK : 1 ≤ K) (hα : 1 < α)
    (hK_dil : max 1 (α - 1) / min 1 (α - 1) ≤ K)
    {p : ℝ} (hp1 : 1 < p) (hcrit : p * α < (finrank ℝ E : ℝ))
    {s_target : ℝ} (hs_target : s_target < (finrank ℝ E : ℝ) * (α - 1) / α) :
    ∃ f : E → E,
      MemW1pLoc volume Ω (ENNReal.ofReal p) f ∧
        IsWeaklyQuasiregular K Ω f ∧
        ENNReal.ofReal s_target ≤ dimH (singularSet Ω f) := by
  have hdim_pos : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hn_real : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  obtain ⟨a, r₀, lam, M, U, c, r, z_tree, idx, ha, ha_le_eighth, ha1, hr₀, hlam0, hlam1,
    hlam_eq, hM_ge2, hU0, hUsucc, hpack, hr_le', hidx_c, hidx_r, htree, hcantor_sub, hcenter_lb',
    hcoeff_pos', hsum_Lp', hs_le_max, hdim_crit⟩ :=
    exists_cantor_packing_tower hn hΩne hα hp1 hs_target
  let δ : ℝ := 1 / 8
  have hδ : 0 < δ := by norm_num
  have h1δ : 1 + δ = 9 / 8 := by dsimp [δ]; norm_num
  let δ_seq : ℕ → ℝ := fun k ↦ r₀ * lam ^ k
  have hδ_seq_nonneg : ∀ k, 0 ≤ δ_seq k := fun k ↦ by dsimp [δ_seq]; positivity
  have hr_le : ∀ k j, r k j ≤ δ_seq k := hr_le'
  have hsum_Lp : Summable (fun k : ℕ ↦
      a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ_seq k * (a ^ (k * finrank ℝ E)) ^ (1 / p)) := hsum_Lp'
  let s : ℝ := max s_target 0
  let f : E → E := iteratedPointwiseLimit c r a α
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  -- Local `W^{1, p}` regularity on any ball `ball y R` via its bounded stage-0 ball hull `W_B`.
  have hball_hull : ∀ (y : E) (R : ℝ), 0 < R →
      ∃ W_B : Opens E,
        (W_B : Set E) ⊆ (Ω : Set E) ∧
        volume ((ball y R ∩ (Ω : Set E)) \ (W_B : Set E)) = 0 ∧
        MemW1p (ENNReal.ofReal p) W_B f ∧
        weakFDeriv W_B f =ᵐ[volume.restrict (W_B : Set E)] iteratedDerivField c r a α ∧
        Tendsto (fun k₀ ↦ ∫⁻ x in (W_B : Set E), ‖iteratedApprox c r a α k₀ x - f x‖ₑ ^ p)
          atTop (𝓝 0) ∧
        Tendsto (fun k₀ ↦ ∫⁻ x in (W_B : Set E),
          ‖weakFDeriv W_B (iteratedApprox c r a α k₀) x - iteratedDerivField c r a α x‖ₑ ^ p)
          atTop (𝓝 0) ∧
        volume ((W_B : Set E) \ ⋃ k, ⋃ j,
          (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) = 0 := by
    intro y R hR
    let J_B : Set ℕ := {j : ℕ | (ball (c 0 j) (r 0 j) ∩ ball y R).Nonempty}
    let W_B : Opens E := ⟨⋃ j ∈ J_B, ball (c 0 j) (r 0 j),
      isOpen_biUnion fun _ _ ↦ isOpen_ball⟩
    have hWB_sub_Ω : (W_B : Set E) ⊆ (Ω : Set E) :=
      iUnion₂_subset fun j _ ↦ hU0 ▸ (hpack 0).ball_subset j
    have hWB_bdd : Bornology.IsBounded (W_B : Set E) := by
      refine (isBounded_ball (x := y) (r := R + 2 * r₀)).subset ?_
      intro x hx
      rcases mem_iUnion₂.1 hx with ⟨j, hjB, hxj⟩
      obtain ⟨z, hzj, hzB⟩ := hjB
      rw [mem_ball] at hxj hzj hzB ⊢
      have hrj : r 0 j ≤ r₀ := by simpa [δ_seq] using hr_le 0 j
      calc dist x y ≤ dist x (c 0 j) + dist (c 0 j) z + dist z y := by
            linarith [dist_triangle x z y, dist_triangle x (c 0 j) z]
        _ < r 0 j + r 0 j + R := by
            rw [dist_comm (c 0 j) z]
            linarith
        _ ≤ R + 2 * r₀ := by linarith
    have hWB_fin : volume (W_B : Set E) ≠ ⊤ := hWB_bdd.measure_lt_top.ne
    have hB_diff_WB : volume ((ball y R ∩ (Ω : Set E)) \ (W_B : Set E)) = 0 := by
      have hsub_n : (ball y R ∩ (Ω : Set E)) \ (W_B : Set E) ⊆
          (Ω : Set E) \ ⋃ j, ball (c 0 j) (r 0 j) := by
        intro x ⟨⟨hxB, hxΩ⟩, hxnot⟩
        refine ⟨hxΩ, fun hmem ↦ hxnot ?_⟩
        rcases mem_iUnion.1 hmem with ⟨j, hxj⟩
        exact mem_iUnion₂.2 ⟨j, ⟨x, hxj, hxB⟩, hxj⟩
      exact measure_mono_null hsub_n (hU0 ▸ (hpack 0).volume_sdiff_iUnion_eq_zero)
    -- Dichotomy: every ball `ball (c k j) (r k j)` is either `⊆ W_B` or `Disjoint` from `W_B`.
    have hdich : ∀ (k j : ℕ),
        ball (c k j) (r k j) ⊆ (W_B : Set E) ∨ Disjoint (ball (c k j) (r k j)) (W_B : Set E) := by
      intro k
      induction k with
      | zero =>
        intro j
        by_cases hj : j ∈ J_B
        · exact Or.inl (subset_iUnion₂ (s := fun j _ ↦ ball (c 0 j) (r 0 j)) j hj)
        · refine Or.inr (disjoint_left.2 fun x hxj hxW ↦ hj ?_)
          rcases mem_iUnion₂.1 hxW with ⟨j', hj', hxj'⟩
          have heq : j = j' := by
            by_contra hne
            exact disjoint_left.mp ((hpack 0).pairwise_disjoint hne) hxj hxj'
          rwa [heq]
      | succ k ih =>
        intro j
        have hsub_Uk1 : ball (c (k + 1) j) (r (k + 1) j) ⊆ ⋃ i, ball (c k i) (a * r k i) :=
          hUsucc k ▸ (hpack (k + 1)).ball_subset j
        obtain ⟨z₀, hz₀⟩ : (ball (c (k + 1) j) (r (k + 1) j)).Nonempty :=
          ⟨c (k + 1) j, mem_ball_self ((hpack (k + 1)).radius_pos j)⟩
        rcases mem_iUnion.1 (hsub_Uk1 hz₀) with ⟨i₀, hzi₀⟩
        have hsub_parent : ball (c (k + 1) j) (r (k + 1) j) ⊆ ball (c k i₀) (a * r k i₀) := by
          have hconn : IsConnected (ball (c (k + 1) j) (r (k + 1) j)) :=
            (convex_ball (c (k + 1) j) (r (k + 1) j)).isConnected
              (nonempty_ball.2 ((hpack (k + 1)).radius_pos j))
          have hdisj_i₀ : Disjoint (ball (c k i₀) (a * r k i₀))
              (⋃ (i : ℕ) (_ : i ≠ i₀), ball (c k i) (a * r k i)) :=
            disjoint_iUnion₂_right.2 fun i hi ↦
              (hpack k).pairwise_disjoint_scaled_ball ha1.le hi.symm
          have hcov_ball : ball (c (k + 1) j) (r (k + 1) j) ⊆
              ball (c k i₀) (a * r k i₀) ∪
                ⋃ (i : ℕ) (_ : i ≠ i₀), ball (c k i) (a * r k i) := by
            intro x hx
            rcases mem_iUnion.1 (hsub_Uk1 hx) with ⟨i, hxi⟩
            by_cases hi : i = i₀
            · exact Or.inl (hi ▸ hxi)
            · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, hxi⟩)
          have hnot_other : ¬(ball (c (k + 1) j) (r (k + 1) j) ∩
              ⋃ (i : ℕ) (_ : i ≠ i₀), ball (c k i) (a * r k i)).Nonempty := by
            intro hne_other
            obtain ⟨w, _, hw1, hw2⟩ := hconn.isPreconnected
              (ball (c k i₀) (a * r k i₀))
              (⋃ (i : ℕ) (_ : i ≠ i₀), ball (c k i) (a * r k i))
              isOpen_ball (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball) hcov_ball
              ⟨z₀, hz₀, hzi₀⟩ hne_other
            exact disjoint_left.mp hdisj_i₀ hw1 hw2
          intro x hx
          rcases hcov_ball hx with h1 | h2
          · exact h1
          · exact False.elim (hnot_other ⟨x, hx, h2⟩)
        have hsub_full : ball (c (k + 1) j) (r (k + 1) j) ⊆ ball (c k i₀) (r k i₀) :=
          hsub_parent.trans (ball_subset_ball (by nlinarith [(hpack k).radius_pos i₀]))
        rcases ih i₀ with h_in | h_out
        · exact Or.inl (hsub_full.trans h_in)
        · exact Or.inr (h_out.mono_left hsub_full)
    let U_W : ℕ → Set E := fun k ↦ U k ∩ (W_B : Set E)
    have hUW_open : ∀ k, IsOpen (U_W k) := fun k ↦
      (MeasureTheory.isOpen_iteratedPacking Ω.isOpen hU0 hUsucc k).inter W_B.isOpen
    have hUW0 : U_W 0 = (W_B : Set E) := by
      dsimp [U_W]; rw [hU0]; exact inter_eq_right.2 hWB_sub_Ω
    have hUW_null_step : ∀ k, volume (U_W k \ (U_W (k + 1) ∪
        ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)))) = 0 := fun k ↦ by
      have hsub : U_W k \ (U_W (k + 1) ∪
          ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) ⊆
          U k \ (U (k + 1) ∪
            ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) := by
        intro x ⟨hxUW, hxnot⟩
        refine ⟨hxUW.1, fun hmem ↦ hxnot ?_⟩
        rcases hmem with hUk1 | hAnn
        · exact Or.inl ⟨hUk1, hxUW.2⟩
        · exact Or.inr hAnn
      refine measure_mono_null hsub ?_
      rw [hUsucc k]
      exact (hpack k).volume_sdiff_scaled_ball_union_annuli_eq_zero a
    let J_k : ℕ → Set ℕ := fun k ↦ {j : ℕ | ball (c k j) (r k j) ⊆ (W_B : Set E)}
    have hUk_eq_Jk : ∀ k, U_W k =ᵐ[volume] ⋃ j ∈ J_k k, ball (c k j) (r k j) := fun k ↦ by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · have hsub1 : U_W k \ (⋃ j ∈ J_k k, ball (c k j) (r k j)) ⊆
            U k \ ⋃ j, ball (c k j) (r k j) := by
          intro x ⟨hxUW, hxnot⟩
          refine ⟨hxUW.1, fun hmem ↦ hxnot ?_⟩
          rcases mem_iUnion.1 hmem with ⟨j, hxj⟩
          refine mem_iUnion₂.2 ⟨j, ?_, hxj⟩
          rcases hdich k j with hsub | hdisj
          · exact hsub
          · exact False.elim (disjoint_left.mp hdisj hxj hxUW.2)
        exact measure_mono_null hsub1 (hpack k).volume_sdiff_iUnion_eq_zero
      · have hemp : (⋃ j ∈ J_k k, ball (c k j) (r k j)) \ U_W k = ∅ := by
          ext x
          simp only [Set.mem_sdiff, mem_iUnion, exists_prop, mem_empty_iff_false,
            iff_false, not_and, not_not]
          rintro ⟨j, hj, hxj⟩
          exact ⟨(hpack k).ball_subset j hxj, hj hxj⟩
        simp [hemp]
    have hdisj_Jk : ∀ k, (J_k k).PairwiseDisjoint (fun j ↦ ball (c k j) (r k j)) := fun k ↦
      fun i _ j _ hij ↦ (hpack k).pairwise_disjoint hij
    have hsum_full_Jk : ∀ k,
        volume (U_W k) = ∑' j : J_k k, volume (ball (c k j.1) (r k j.1)) := fun k ↦ by
      rw [measure_congr (hUk_eq_Jk k), measure_biUnion (Set.to_countable (J_k k)) (hdisj_Jk k)
        (fun _ _ ↦ isOpen_ball.measurableSet)]
    have hUW_vol : ∀ k,
        volume (U_W k) = ENNReal.ofReal (a ^ (k * finrank ℝ E)) * volume (W_B : Set E) := by
      intro k
      induction k with
      | zero => simp [hUW0]
      | succ k ih =>
        have hUk1_eq : U_W (k + 1) = ⋃ j ∈ J_k k, ball (c k j) (a * r k j) := by
          ext x
          simp only [U_W, hUsucc k, mem_inter_iff, mem_iUnion, exists_prop, J_k]
          constructor
          · rintro ⟨⟨j, hxj⟩, hxW⟩
            refine ⟨j, ?_, hxj⟩
            rcases hdich k j with hsub | hdisj
            · exact hsub
            · exact False.elim (disjoint_left.mp hdisj
                (ball_subset_ball (by nlinarith [(hpack k).radius_pos j]) hxj) hxW)
          · rintro ⟨j, hj, hxj⟩
            exact ⟨⟨j, hxj⟩, hj (ball_subset_ball (by nlinarith [(hpack k).radius_pos j]) hxj)⟩
        have hdisj_scaled : (J_k k).PairwiseDisjoint (fun j ↦ ball (c k j) (a * r k j)) :=
          fun i _ j _ hij ↦ (hpack k).pairwise_disjoint_scaled_ball ha1.le hij
        have hsum_scaled : volume (U_W (k + 1)) =
            ∑' j : J_k k, volume (ball (c k j.1) (a * r k j.1)) := by
          rw [hUk1_eq, measure_biUnion (Set.to_countable (J_k k)) hdisj_scaled
            (fun _ _ ↦ isOpen_ball.measurableSet)]
        have hball_ratio : ∀ j : J_k k, volume (ball (c k j.1) (a * r k j.1)) =
            ENNReal.ofReal (a ^ finrank ℝ E) * volume (ball (c k j.1) (r k j.1)) := fun j ↦ by
          have hr_nn : 0 ≤ r k j.1 := ((hpack k).radius_pos j.1).le
          rw [Measure.addHaar_ball volume (c k j.1) (mul_nonneg ha.le hr_nn),
            Measure.addHaar_ball volume (c k j.1) hr_nn,
            mul_pow, ENNReal.ofReal_mul (pow_nonneg ha.le _), mul_assoc]
        rw [hsum_scaled]
        simp_rw [hball_ratio]
        rw [ENNReal.tsum_mul_left, ← hsum_full_Jk k, ih, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← pow_add,
          Nat.succ_mul, Nat.add_comm]
    have hWB_ann_null : volume ((W_B : Set E) \ ⋃ k, ⋃ j,
        (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) = 0 := by
      have hsub_u : (W_B : Set E) \ ⋃ k, ⋃ j,
          (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) ⊆
          (⋂ k : ℕ, U_W k) ∪ ⋃ k : ℕ, (U_W k \ (U_W (k + 1) ∪
            ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)))) := by
        intro x ⟨hxW, hxnot⟩
        by_cases hall : ∀ k, x ∈ U_W k
        · exact Or.inl (mem_iInter.2 hall)
        · push Not at hall
          classical
          let S_k := (Finset.range (Classical.choose hall + 1)).filter fun k ↦ x ∉ U_W k
          have hSne : S_k.Nonempty := ⟨Classical.choose hall, Finset.mem_filter.2
            ⟨Finset.mem_range.2 (Nat.lt_succ_self _), Classical.choose_spec hall⟩⟩
          let k₀ := S_k.min' hSne
          have hk₀_not : x ∉ U_W k₀ := (Finset.mem_filter.1 (Finset.min'_mem S_k hSne)).2
          have hk₀_pos : 0 < k₀ := by
            by_contra h0
            exact hk₀_not ((by omega : k₀ = 0) ▸ hUW0 ▸ hxW)
          have hprev : x ∈ U_W (k₀ - 1) := by
            by_contra hnp
            have hk₀_lt := Finset.mem_range.1
              (Finset.mem_filter.1 (Finset.min'_mem S_k hSne)).1
            have hmemS : k₀ - 1 ∈ S_k :=
              Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hnp⟩
            exact not_lt_of_ge (Finset.min'_le S_k (k₀ - 1) hmemS) (by omega)
          refine Or.inr (mem_iUnion.2 ⟨k₀ - 1, hprev, fun hmem ↦ ?_⟩)
          rcases hmem with hUk0 | hAnn
          · rw [Nat.sub_add_cancel hk₀_pos] at hUk0; exact hk₀_not hUk0
          · exact hxnot (mem_iUnion.2 ⟨k₀ - 1, hAnn⟩)
      have hinter_null : volume (⋂ k : ℕ, U_W k) = 0 := by
        refine le_antisymm ?_ bot_le
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have ht : Tendsto (fun k : ℕ ↦
            ENNReal.ofReal (a ^ (k * finrank ℝ E)) * volume (W_B : Set E)) atTop (𝓝 0) := by
          have hpow : Tendsto (fun k : ℕ ↦ (a ^ finrank ℝ E) ^ k) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg ha.le _)
              (pow_lt_one₀ ha.le ha1 (by omega))
          have h1 : Tendsto (fun k : ℕ ↦
              ENNReal.ofReal ((a ^ finrank ℝ E) ^ k) * volume (W_B : Set E)) atTop (𝓝 0) := by
            simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hpow) (Or.inr hWB_fin)
          refine h1.congr fun k ↦ ?_
          rw [← pow_mul, mul_comm (finrank ℝ E) k]
        obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (ENNReal.coe_pos.2 hε)))
        calc volume (⋂ m : ℕ, U_W m) ≤ volume (U_W k) := measure_mono (iInter_subset _ k)
          _ = ENNReal.ofReal (a ^ (k * finrank ℝ E)) * volume (W_B : Set E) := hUW_vol k
          _ ≤ 0 + (ε : ℝ≥0∞) := by rw [zero_add]; exact (hk k le_rfl).le
      refine measure_mono_null hsub_u ?_
      rw [measure_union_null hinter_null (measure_iUnion_null hUW_null_step)]
    -- Apply `memW1p_of_tendsto_lintegral` on `W_B`.
    let F_seq : ℕ → E → E := iteratedApprox c r a α
    have hlip_WB : ∀ k, MemW1p (ENNReal.ofReal p) W_B (F_seq k) :=
      memW1p_iteratedApprox_of_isBounded hWB_bdd ha ha1 hUsucc hpack hα.le
    let b : ℕ → ℝ := fun k ↦
      2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ_seq k *
        (a ^ (k * finrank ℝ E)) ^ (1 / p) * (volume.real (W_B : Set E)) ^ (1 / p)
    have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by dsimp [b]; positivity
    have hb_sum : Summable b := by
      have h1 : Summable (fun k : ℕ ↦ 2 * (a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ_seq k *
          (a ^ (k * finrank ℝ E)) ^ (1 / p)) * (volume.real (W_B : Set E)) ^ (1 / p)) :=
        (hsum_Lp.mul_left 2).mul_right _
      exact h1.congr fun k ↦ by dsimp [b]; ring
    have hstep_eLp : ∀ k : ℕ,
        eLpNorm (fun x ↦ F_seq (k + 1) x - F_seq k x) (ENNReal.ofReal p)
          (volume.restrict (W_B : Set E)) ≤ ENNReal.ofReal (b k) := fun k ↦ by
      have hmeas_d : AEStronglyMeasurable (fun x ↦ F_seq (k + 1) x - F_seq k x)
          (volume.restrict (W_B : Set E)) :=
        ((hlip_WB (k + 1)).memLp.sub (hlip_WB k).memLp).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
        hptop hmeas_d, ENNReal.toReal_ofReal hp_pos.le]
      have hsupp : ∫⁻ x in (W_B : Set E), ‖F_seq (k + 1) x - F_seq k x‖ₑ ^ p ≤
          ENNReal.ofReal ((2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ_seq k) ^ p) *
            volume (U_W k) := by
        have hUW_sub : U_W k ⊆ (W_B : Set E) := inter_subset_right
        have hUW_meas : MeasurableSet (U_W k) := (hUW_open k).measurableSet
        rw [← lintegral_inter_add_sdiff _ _ hUW_meas, inter_eq_right.2 hUW_sub,
          setLIntegral_congr_fun (g := fun _ ↦ (0 : ℝ≥0∞))
            (W_B.isOpen.measurableSet.diff hUW_meas) (fun x hx ↦ by
              have hnot_ball : x ∉ ⋃ j, ball (c k j) (r k j) := fun hm ↦
                hx.2 ⟨(hpack k).iUnion_ball_subset hm, hx.1⟩
              simp [F_seq, iteratedApprox_succ_of_not_mem_iUnion c r a α k hnot_ball,
                ENNReal.zero_rpow_of_pos hp_pos]),
          lintegral_zero, add_zero]
        refine (setLIntegral_mono' hUW_meas fun x _ ↦ ?_).trans_eq (setLIntegral_const _ _)
        have hbd := norm_iteratedApprox_succ_sub_le ha ha1 hUsucc hpack hα.le
          hδ_seq_nonneg hr_le k x
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hbd hp_pos.le)
      have hvol_Uk : volume (U_W k) =
          ENNReal.ofReal (a ^ (k * finrank ℝ E) * volume.real (W_B : Set E)) := by
        rw [hUW_vol k, ← ENNReal.ofReal_toReal hWB_fin, ← ENNReal.ofReal_mul (pow_nonneg ha.le _)]
        rfl
      calc (∫⁻ x in (W_B : Set E), ‖F_seq (k + 1) x - F_seq k x‖ₑ ^ p) ^ (1 / p)
          ≤ (ENNReal.ofReal ((2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ_seq k) ^ p) *
              ENNReal.ofReal (a ^ (k * finrank ℝ E) * volume.real (W_B : Set E))) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (hvol_Uk ▸ hsupp) (one_div_nonneg.2 hp_pos.le)
        _ = ENNReal.ofReal (((2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ_seq k) ^ p *
              (a ^ (k * finrank ℝ E) * volume.real (W_B : Set E))) ^ (1 / p)) := by
            rw [← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hp_pos.le)]
        _ = ENNReal.ofReal (b k) := by
            congr 1
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
              Real.mul_rpow (pow_nonneg ha.le _) measureReal_nonneg]
            dsimp [b]; ring
    have hrange_eLp : ∀ {k₀ m : ℕ}, k₀ ≤ m →
        eLpNorm (fun x ↦ F_seq m x - F_seq k₀ x) (ENNReal.ofReal p)
          (volume.restrict (W_B : Set E)) ≤ ∑ i ∈ Finset.Ico k₀ m, ENNReal.ofReal (b i) := by
      intro k₀ m hkm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        have hfun_eq : (fun x ↦ F_seq (k₀ + d + 1) x - F_seq k₀ x) =
            (fun x ↦ F_seq (k₀ + d + 1) x - F_seq (k₀ + d) x) +
              (fun x ↦ F_seq (k₀ + d) x - F_seq k₀ x) := by ext x; simp
        rw [hfun_eq]
        calc eLpNorm ((fun x ↦ F_seq (k₀ + d + 1) x - F_seq (k₀ + d) x) +
                (fun x ↦ F_seq (k₀ + d) x - F_seq k₀ x)) (ENNReal.ofReal p)
              (volume.restrict (W_B : Set E))
            ≤ eLpNorm (fun x ↦ F_seq (k₀ + d + 1) x - F_seq (k₀ + d) x) (ENNReal.ofReal p)
                (volume.restrict (W_B : Set E)) +
              eLpNorm (fun x ↦ F_seq (k₀ + d) x - F_seq k₀ x) (ENNReal.ofReal p)
                (volume.restrict (W_B : Set E)) := eLpNorm_add_le hp_ge1
          _ ≤ ENNReal.ofReal (b (k₀ + d)) +
                ∑ i ∈ Finset.Ico k₀ (k₀ + d), ENNReal.ofReal (b i) :=
              add_le_add (hstep_eLp (k₀ + d)) (ih (Nat.le_add_right k₀ d))
          _ = ∑ i ∈ Finset.Ico k₀ (k₀ + d + 1), ENNReal.ofReal (b i) := by
              rw [Finset.sum_Ico_succ_top (Nat.le_add_right k₀ d), add_comm]
    have hae_lim : ∀ᵐ x ∂volume.restrict (W_B : Set E),
        Tendsto (fun m ↦ F_seq m x) atTop (𝓝 (f x)) := by
      have hnull_ann : ∀ᵐ x ∂volume.restrict (W_B : Set E),
          x ∈ ⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
        rw [ae_iff, Measure.restrict_apply' W_B.isOpen.measurableSet]
        have hset : {x | ¬ x ∈ ⋃ k, ⋃ j,
            (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))} ∩ (W_B : Set E) =
            (W_B : Set E) \ ⋃ k, ⋃ j,
              (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
          ext x; simp [and_comm]
        rw [hset]; exact hWB_ann_null
      filter_upwards [hnull_ann] with x hx
      rcases mem_iUnion.1 hx with ⟨k, hxk⟩
      rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
      have hev : ∀ᶠ m in atTop, F_seq m x = f x := by
        filter_upwards [eventually_ge_atTop (k + 1)] with m hm
        dsimp [F_seq, f]
        rw [iteratedApprox_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hxj hm,
          iteratedPointwiseLimit_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hxj]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hfatou_tail : ∀ k₀ : ℕ,
        ∫⁻ x in (W_B : Set E), ‖F_seq k₀ x - f x‖ₑ ^ p ≤
          (ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)) ^ p := fun k₀ ↦ by
      have hae_eq_liminf :
          (fun x ↦ ‖F_seq k₀ x - f x‖ₑ ^ p) =ᵐ[volume.restrict (W_B : Set E)]
            fun x ↦ liminf (fun m ↦ ‖F_seq k₀ x - F_seq m x‖ₑ ^ p) atTop := by
        filter_upwards [hae_lim] with x hx
        exact (((ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto).comp
          ((tendsto_const_nhds.sub hx).eNorm)).liminf_eq.symm
      have hmeas_seq : ∀ m : ℕ, Measurable (fun x ↦ ‖F_seq k₀ x - F_seq m x‖ₑ ^ p) := fun m ↦ by
        obtain ⟨M₁, hM₁⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα.le k₀
        obtain ⟨M₂, hM₂⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα.le m
        exact ((ENNReal.continuous_rpow_const (y := p)).comp
          (hM₁.continuous.sub hM₂.continuous).eNorm).measurable
      have hle_const : ∀ᶠ m in atTop,
          ∫⁻ x in (W_B : Set E), ‖F_seq k₀ x - F_seq m x‖ₑ ^ p ≤
            (ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)) ^ p := by
        filter_upwards [eventually_ge_atTop k₀] with m hm
        have hmeas_d : AEStronglyMeasurable (fun x ↦ F_seq m x - F_seq k₀ x)
            (volume.restrict (W_B : Set E)) :=
          ((hlip_WB m).memLp.sub (hlip_WB k₀).memLp).aestronglyMeasurable
        have hnorm_symm : ∫⁻ x in (W_B : Set E), ‖F_seq k₀ x - F_seq m x‖ₑ ^ p =
            (eLpNorm (fun x ↦ F_seq m x - F_seq k₀ x) (ENNReal.ofReal p)
              (volume.restrict (W_B : Set E))) ^ p := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
            hptop hmeas_d, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
          exact lintegral_congr fun x ↦ by rw [eNorm_sub_rev]
        rw [hnorm_symm]
        refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        calc eLpNorm (fun x ↦ F_seq m x - F_seq k₀ x) (ENNReal.ofReal p)
                (volume.restrict (W_B : Set E))
            ≤ ∑ i ∈ Finset.Ico k₀ m, ENNReal.ofReal (b i) := hrange_eLp hm
          _ = ENNReal.ofReal (∑ i ∈ Finset.Ico k₀ m, b i) :=
              (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hb_nn i).symm
          _ ≤ ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hle_tsum := hb_sum.sum_le_tsum (Finset.range m) (fun i _ ↦ hb_nn i)
              rw [Finset.sum_Ico_eq_sub _ hm]
              linarith
      calc ∫⁻ x in (W_B : Set E), ‖F_seq k₀ x - f x‖ₑ ^ p
          = ∫⁻ x in (W_B : Set E), liminf (fun m ↦ ‖F_seq k₀ x - F_seq m x‖ₑ ^ p) atTop :=
            lintegral_congr_ae hae_eq_liminf
        _ ≤ liminf (fun m ↦ ∫⁻ x in (W_B : Set E), ‖F_seq k₀ x - F_seq m x‖ₑ ^ p) atTop :=
            lintegral_liminf_le hmeas_seq
        _ ≤ (ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)) ^ p :=
            liminf_le_of_le (by isBoundedDefault) fun b₁ hb₁ ↦ by
              obtain ⟨m, hm⟩ := (hb₁.and hle_const).exists
              exact hm.1.trans hm.2
    have hmemLp_f_WB : MemLp f (ENNReal.ofReal p) (volume.restrict (W_B : Set E)) := by
      have hae_m : AEStronglyMeasurable f (volume.restrict (W_B : Set E)) :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun m ↦ (hlip_WB m).memLp.aestronglyMeasurable) hae_lim
      have hdiff0 : MemLp (fun x ↦ F_seq 0 x - f x) (ENNReal.ofReal p)
          (volume.restrict (W_B : Set E)) := by
        have hmeas_diff : AEStronglyMeasurable (fun x ↦ F_seq 0 x - f x)
            (volume.restrict (W_B : Set E)) :=
          (hlip_WB 0).memLp.aestronglyMeasurable.sub hae_m
        refine memLp_iff.2 ?_
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
          hptop hmeas_diff, ENNReal.toReal_ofReal hp_pos.le]
        exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le)
          (lt_of_le_of_lt (hfatou_tail 0)
            (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_lt_top.ne)).ne
      have heq_sub : f = F_seq 0 - fun x ↦ F_seq 0 x - f x := by ext x; simp
      rw [heq_sub]; exact (hlip_WB 0).memLp.sub hdiff0
    have hf_lim_WB : Tendsto (fun k₀ ↦ ∫⁻ x in (W_B : Set E), ‖F_seq k₀ x - f x‖ₑ ^ p)
        atTop (𝓝 0) := by
      have ht : Tendsto (fun k₀ : ℕ ↦
          (ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)) ^ p) atTop (𝓝 0) := by
        have hsub : Tendsto (fun k₀ : ℕ ↦ (∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)
            atTop (𝓝 0) := by
          have hlim : Tendsto (fun k₀ : ℕ ↦ (∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)
              atTop (𝓝 ((∑' i : ℕ, b i) - ∑' i : ℕ, b i)) :=
            tendsto_const_nhds.sub hb_sum.hasSum.tendsto_sum_nat
          rwa [sub_self] at hlim
        have hc := ((ENNReal.continuous_rpow_const (y := p)).continuousAt (x := 0)).tendsto
        rw [ENNReal.zero_rpow_of_pos hp_pos] at hc
        exact hc.comp (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsub)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le)
        hfatou_tail
    -- Derivative `L^p` bound and convergence on `W_B`.
    let q_exp : ℝ := (a ^ (-(p * α))) * (a ^ (finrank ℝ E : ℝ))
    have hq_exp_lt1 : q_exp < 1 := by
      have h1 : a ^ (-(p * α)) * a ^ (finrank ℝ E : ℝ) =
          a ^ ((finrank ℝ E : ℝ) - p * α) := by
        rw [← Real.rpow_add ha]; congr 1; ring
      dsimp [q_exp]; rw [h1]
      exact Real.rpow_lt_one ha.le ha1 (sub_pos.2 hcrit)
    have hq_exp_nn : 0 ≤ q_exp := by dsimp [q_exp]; positivity
    have hfd_WB : ∀ k₀ : ℕ,
        weakFDeriv W_B (F_seq k₀) =ᵐ[volume.restrict (W_B : Set E)]
          fun x ↦
            have _ : Decidable (x ∈ partialAnnuli c r a k₀) := Classical.dec _
            if x ∈ partialAnnuli c r a k₀ then iteratedDerivField c r a α x
            else (a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E := fun k₀ ↦ by
      have hfd_Ω := weakFDeriv_iteratedApprox_ae_eq (by omega) ha ha1 hU0 hUsucc hpack hα.le k₀
      have hwd_Ω_sub : HasWeakFDerivOn volume W_B (F_seq k₀) (weakFDeriv Ω (F_seq k₀)) := by
        obtain ⟨M_lip, hlip⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα.le k₀
        have hloc_Ω : LocallyLipschitzOn (Ω : Set E) (F_seq k₀) := fun x _ ↦
          let ⟨K', t, ht, hKt⟩ := hlip.locallyLipschitz x
          ⟨K', t, mem_nhdsWithin_of_mem_nhds ht, hKt⟩
        exact (memW1pLoc_hasWeakFDerivOn_weakFDeriv
          (hloc_Ω.memW1pLoc (q := ENNReal.ofReal p)).1).mono hWB_sub_Ω
      exact (ae_eq_weakFDeriv_of_hasWeakFDerivOn hwd_Ω_sub).symm.trans
        (ae_mono (Measure.restrict_mono hWB_sub_Ω le_rfl) hfd_Ω)
    have hmeas_wk : AEStronglyMeasurable (iteratedDerivField c r a α)
        (volume.restrict (W_B : Set E)) := by
      have hlim_wk : ∀ᵐ x ∂volume.restrict (W_B : Set E),
          Tendsto (fun k₀ ↦ weakFDeriv W_B (F_seq k₀) x) atTop
            (𝓝 (iteratedDerivField c r a α x)) := by
        have hnull_ann : ∀ᵐ x ∂volume.restrict (W_B : Set E),
            x ∈ ⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
          rw [ae_iff, Measure.restrict_apply' W_B.isOpen.measurableSet]
          have hset : {x | ¬ x ∈ ⋃ k, ⋃ j,
              (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))} ∩ (W_B : Set E) =
              (W_B : Set E) \ ⋃ k, ⋃ j,
                (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
            ext x; simp [and_comm]
          rw [hset]; exact hWB_ann_null
        filter_upwards [ae_all_iff.2 hfd_WB, hnull_ann] with x hx_fd hx_ann
        rcases mem_iUnion.1 hx_ann with ⟨k, hxk⟩
        rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
        have hev : ∀ᶠ k₀ in atTop,
            weakFDeriv W_B (F_seq k₀) x = iteratedDerivField c r a α x := by
          filter_upwards [eventually_ge_atTop (k + 1)] with k₀ hk₀
          rw [hx_fd k₀]
          have hmem_p : x ∈ partialAnnuli c r a k₀ :=
            mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨by omega, mem_iUnion.2 ⟨j, hxj⟩⟩⟩
          dsimp only
          split_ifs
          rfl
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun k₀ ↦ (hlip_WB k₀).memLp_weakFDeriv.aestronglyMeasurable) hlim_wk
    have hwk_tail : ∀ k₀ : ℕ,
        ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
            ‖weakFDeriv W_B (F_seq k₀) x‖ₑ ^ p ≤
          ENNReal.ofReal (q_exp ^ k₀) * volume (W_B : Set E) := fun k₀ ↦ by
      have hsub_u : (W_B : Set E) \ partialAnnuli c r a k₀ ⊆
          U_W k₀ ∪ ((W_B : Set E) \ (U_W k₀ ∪ partialAnnuli c r a k₀)) := by
        intro x hx
        by_cases hxU : x ∈ U_W k₀
        · exact Or.inl hxU
        · exact Or.inr ⟨hx.1, fun hmem ↦ hmem.elim hxU hx.2⟩
      have hWB_sdiff_U_ann : ∀ k₀,
          volume ((W_B : Set E) \ (U_W k₀ ∪ partialAnnuli c r a k₀)) = 0 := by
        intro m
        induction m with
        | zero =>
          have hemp : (W_B : Set E) \ (U_W 0 ∪ partialAnnuli c r a 0) = ∅ := by
            rw [hUW0]; exact sdiff_eq_empty.2 subset_union_left
          simp [hemp]
        | succ m ih =>
          have hsub_step :
              (W_B : Set E) \ (U_W (m + 1) ∪ partialAnnuli c r a (m + 1)) ⊆
                ((W_B : Set E) \ (U_W m ∪ partialAnnuli c r a m)) ∪
                  (U_W m \ (U_W (m + 1) ∪
                    ⋃ j, (ball (c m j) (r m j) \ closedBall (c m j) (a * r m j)))) := by
            intro x ⟨hxW, hxnot⟩
            by_cases hxUm : x ∈ U_W m
            · refine Or.inr ⟨hxUm, fun hmem ↦ hxnot ?_⟩
              rcases hmem with hUm1 | hAnn
              · exact Or.inl hUm1
              · refine Or.inr (mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨Nat.lt_succ_self m, hAnn⟩⟩)
            · refine Or.inl ⟨hxW, fun hmem ↦ hxnot ?_⟩
              rcases hmem with hUm | hPart
              · exact False.elim (hxUm hUm)
              · refine Or.inr ?_
                rcases mem_iUnion₂.1 hPart with ⟨i, hi, hxi⟩
                exact mem_iUnion₂.2 ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
          exact measure_mono_null hsub_step (measure_union_null ih (hUW_null_step m))
      have hvol_le : volume ((W_B : Set E) \ partialAnnuli c r a k₀) ≤
          ENNReal.ofReal (a ^ (k₀ * finrank ℝ E)) * volume (W_B : Set E) := by
        calc volume ((W_B : Set E) \ partialAnnuli c r a k₀)
            ≤ volume (U_W k₀ ∪ ((W_B : Set E) \ (U_W k₀ ∪ partialAnnuli c r a k₀))) :=
              measure_mono hsub_u
          _ ≤ volume (U_W k₀) + volume ((W_B : Set E) \ (U_W k₀ ∪ partialAnnuli c r a k₀)) :=
              measure_union_le _ _
          _ = ENNReal.ofReal (a ^ (k₀ * finrank ℝ E)) * volume (W_B : Set E) := by
              rw [hWB_sdiff_U_ann k₀, add_zero, hUW_vol k₀]
      have hfd_sub : weakFDeriv W_B (F_seq k₀) =ᵐ[
          volume.restrict ((W_B : Set E) \ partialAnnuli c r a k₀)]
          fun x ↦
            have _ : Decidable (x ∈ partialAnnuli c r a k₀) := Classical.dec _
            if x ∈ partialAnnuli c r a k₀ then iteratedDerivField c r a α x
            else (a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E :=
        ae_mono (Measure.restrict_mono sdiff_subset le_rfl) (hfd_WB k₀)
      have hconst_val : ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
          ‖weakFDeriv W_B (F_seq k₀) x‖ₑ ^ p =
          ∫⁻ _ in (W_B : Set E) \ partialAnnuli c r a k₀,
            ‖(a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E‖ₑ ^ p := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfd_sub, ae_restrict_mem
          (W_B.isOpen.measurableSet.diff (measurableSet_partialAnnuli c r a k₀))] with x hx hx_d
        rw [hx]
        congr 1
        dsimp only
        split_ifs with hmem
        · exact absurd hmem hx_d.2
        · rfl
      rw [hconst_val, setLIntegral_const]
      have hnorm_id : ‖(a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E‖ₑ ^ p =
          ENNReal.ofReal ((a ^ (-(k₀ : ℝ) * α)) ^ p) := by
        rw [← ofReal_norm, norm_smul, ContinuousLinearMap.norm_id, mul_one,
          Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha.le _) hp_pos.le]
      rw [hnorm_id]
      calc ENNReal.ofReal ((a ^ (-(k₀ : ℝ) * α)) ^ p) *
              volume ((W_B : Set E) \ partialAnnuli c r a k₀)
          ≤ ENNReal.ofReal ((a ^ (-(k₀ : ℝ) * α)) ^ p) *
              (ENNReal.ofReal (a ^ (k₀ * finrank ℝ E)) * volume (W_B : Set E)) := by
            gcongr
        _ = ENNReal.ofReal (q_exp ^ k₀) * volume (W_B : Set E) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            dsimp [q_exp]
            rw [mul_pow, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a (k₀ * finrank ℝ E),
              ← Real.rpow_natCast (a ^ (-(p * α))) k₀, ← Real.rpow_mul ha.le,
              ← Real.rpow_natCast (a ^ (finrank ℝ E : ℝ)) k₀, ← Real.rpow_mul ha.le,
              Nat.cast_mul]
            congr 1
            · congr 1; ring
            · congr 1; ring
    -- Annular `L^p` summability of `iteratedDerivField` over `Σ k, J_k k`.
    let A : ℕ × ℕ → Set E := fun p' ↦
      ball (c p'.1 p'.2) (r p'.1 p'.2) \ closedBall (c p'.1 p'.2) (a * r p'.1 p'.2)
    have hA_meas : ∀ p', MeasurableSet (A p') := fun p' ↦
      measurableSet_ball.diff isClosed_closedBall.measurableSet
    have hA_disj : Pairwise (Function.onFun Disjoint A) :=
      pairwise_disjoint_iteratedPacking_annuli ha1 hUsucc hpack
    let IdxW := Σ k : ℕ, J_k k
    let A_W : IdxW → Set E := fun u ↦ A (u.1, u.2.1)
    have hAW_meas : ∀ u : IdxW, MeasurableSet (A_W u) := fun u ↦ hA_meas (u.1, u.2.1)
    have hAW_disj : Pairwise (Function.onFun Disjoint A_W) := fun u₁ u₂ hne ↦
      hA_disj (fun h ↦ hne (by
        rcases u₁ with ⟨k₁, j₁, hj₁⟩
        rcases u₂ with ⟨k₂, j₂, hj₂⟩
        cases h
        rfl))
    have hAW_sub : (⋃ u : IdxW, A_W u) ⊆ (W_B : Set E) :=
      iUnion_subset fun u ↦ sdiff_subset.trans u.2.2
    have hAW_null : volume ((W_B : Set E) \ ⋃ u : IdxW, A_W u) = 0 := by
      have hsub : (W_B : Set E) \ ⋃ u : IdxW, A_W u ⊆
          (W_B : Set E) \ ⋃ k, ⋃ j,
            (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
        intro x ⟨hxW, hxnot⟩
        refine ⟨hxW, fun hmem ↦ hxnot ?_⟩
        rcases mem_iUnion.1 hmem with ⟨k, hxk⟩
        rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
        have hj_in : j ∈ J_k k := by
          rcases hdich k j with hsub | hdisj
          · exact hsub
          · exact False.elim (disjoint_left.mp hdisj (sdiff_subset hxj) hxW)
        exact mem_iUnion.2 ⟨⟨k, ⟨j, hj_in⟩⟩, hxj⟩
      exact measure_mono_null hsub hWB_ann_null
    have hcongr_WB : volume.restrict (⋃ u : IdxW, A_W u) = volume.restrict (W_B : Set E) := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      have hemp : (⋃ u : IdxW, A_W u) \ (W_B : Set E) = ∅ := sdiff_eq_empty.2 hAW_sub
      refine ⟨?_, hAW_null⟩
      rw [hemp]; simp
    set C₀ : ℝ := (finrank ℝ E : ℝ) * max 1 (α - 1) ^ p / ((finrank ℝ E : ℝ) - p * α)
    have hC₀ : 0 ≤ C₀ := by
      have hden : 0 < (finrank ℝ E : ℝ) - p * α := sub_pos.2 hcrit
      have hM : 0 ≤ max 1 (α - 1) := le_trans zero_le_one (le_max_left _ _)
      positivity
    set C₁ : ℝ := C₀ * volume.real (ball (0 : E) 1)
    have hC₁ : 0 ≤ C₁ := mul_nonneg hC₀ measureReal_nonneg
    have hann_bound : ∀ (k j : ℕ),
        ∫⁻ x in A (k, j), ‖iteratedDerivField c r a α x‖ₑ ^ p ≤
          ENNReal.ofReal (C₁ * (a ^ (-(k : ℝ) * α)) ^ p * (r k j) ^ finrank ℝ E) := by
      intro k j
      let g : E → ℝ := fun x ↦
        ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x‖ ^ p
      have hcont_r : ContinuousOn
          (radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α) (A (k, j)) := by
        have hsmulR_cont : Continuous (fun x : E ↦
            (innerSL ℝ (x - c k j)).smulRight (x - c k j)) := by
          have hcomp : (fun x : E ↦ (innerSL ℝ (x - c k j)).smulRight (x - c k j)) =
              fun x : E ↦
                ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (x - c k j)) (x - c k j) := by
            ext x v; simp [sub_smul]
          rw [hcomp]
          exact (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
            (((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).prodMk
              (continuous_id.sub continuous_const))
        have hnorm_ne : ∀ x ∈ A (k, j), ‖x - c k j‖ ≠ 0 := by
          intro x hx h0
          have hnot := hx.2
          rw [mem_closedBall, dist_eq_norm, h0, not_le] at hnot
          linarith [mul_pos ha ((hpack k).radius_pos j)]
        have hc_cont : ContinuousOn (fun x ↦ a ^ (-(k : ℝ) * α) * (r k j / ‖x - c k j‖) ^ α)
            (A (k, j)) :=
          continuousOn_const.mul (ContinuousOn.rpow_const
            (continuousOn_const.div (by fun_prop) hnorm_ne) fun _ _ ↦ Or.inr (by linarith))
        have hcoef_cont : ContinuousOn (fun x ↦ α / ‖x - c k j‖ ^ 2) (A (k, j)) :=
          continuousOn_const.div (by fun_prop) fun x hx ↦ pow_ne_zero 2 (hnorm_ne x hx)
        have hrad_eq : radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α =
            fun x : E ↦ (a ^ (-(k : ℝ) * α) * (r k j / ‖x - c k j‖) ^ α) •
              (ContinuousLinearMap.id ℝ E -
                (α / ‖x - c k j‖ ^ 2) • (innerSL ℝ (x - c k j)).smulRight (x - c k j)) := by
          ext x v
          simp only [radialInversionDeriv_apply, smul_apply, sub_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, smul_smul]
        rw [hrad_eq]
        exact hc_cont.smul (continuousOn_const.sub (hcoef_cont.smul hsmulR_cont.continuousOn))
      have hg_cont : ContinuousOn g (A (k, j)) :=
        hcont_r.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le
      have hg_bdd : ∀ x ∈ A (k, j),
          ‖g x‖ ≤ (max 1 (α - 1) * a ^ (-(k : ℝ) * α) * a ^ (-α)) ^ p := by
        intro x hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hxa : a * r k j ≤ ‖x - c k j‖ := by
          have hnot := hx.2; rw [mem_closedBall, dist_eq_norm, not_le] at hnot; exact hnot.le
        have hxy : x ≠ c k j := by
          intro hceq; rw [hceq, sub_self, norm_zero] at hxa
          linarith [mul_pos ha ((hpack k).radius_pos j)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
        calc ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x‖
            ≤ max 1 (α - 1) * a ^ (-(k : ℝ) * α) * (r k j / ‖x - c k j‖) ^ α :=
              opNorm_radialInversionDeriv_le ((hpack k).radius_pos j)
                (Real.rpow_nonneg ha.le _) hα.le hxy
          _ ≤ max 1 (α - 1) * a ^ (-(k : ℝ) * α) * a ^ (-α) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hdiv : r k j / ‖x - c k j‖ ≤ a⁻¹ := by
                rw [div_le_iff₀ ((mul_pos ha ((hpack k).radius_pos j)).trans_le hxa)]
                calc r k j = a⁻¹ * (a * r k j) := by
                      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
                  _ ≤ a⁻¹ * ‖x - c k j‖ := mul_le_mul_of_nonneg_left hxa (inv_nonneg.2 ha.le)
              rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le]
              exact Real.rpow_le_rpow
                (div_nonneg ((hpack k).radius_pos j).le
                  ((mul_pos ha ((hpack k).radius_pos j)).trans_le hxa).le)
                hdiv (by linarith)
      have hA_fin : volume (A (k, j)) < ∞ :=
        lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
      have hg_int : IntegrableOn g (A (k, j)) :=
        IntegrableOn.of_bound hA_fin (hg_cont.aestronglyMeasurable (hA_meas (k, j))) _
          ((ae_restrict_mem (hA_meas (k, j))).mono fun x hx ↦ hg_bdd x hx)
      have hcongr_fun :
          ∫⁻ x in A (k, j), ‖iteratedDerivField c r a α x‖ₑ ^ p =
            ∫⁻ x in A (k, j), ENNReal.ofReal (g x) := by
        refine setLIntegral_congr_fun (hA_meas (k, j)) fun x hx ↦ ?_
        rw [iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus ha1 hUsucc hpack α hx]
        dsimp [g]
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      rw [hcongr_fun, ← ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      have hint_le := setIntegral_opNorm_radialInversion_le (by omega) (c k j)
        ((hpack k).radius_pos j) ha ha1 (t := a ^ (-(k : ℝ) * α)) (Real.rpow_nonneg ha.le _)
        hα.le hp_pos.le hcrit
      have hconst_eq :
          ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) * max 1 (α - 1) ^ p /
              ((finrank ℝ E : ℝ) - p * α)) * (a ^ (-(k : ℝ) * α)) ^ p *
            r k j ^ finrank ℝ E =
          C₁ * (a ^ (-(k : ℝ) * α)) ^ p * r k j ^ finrank ℝ E := by
        dsimp [C₁, C₀]; ring
      rw [hconst_eq] at hint_le
      exact ENNReal.ofReal_le_ofReal hint_le
    have hlevel_WB : ∀ k : ℕ,
        (∑' j : J_k k, ∫⁻ x in A (k, j.1), ‖iteratedDerivField c r a α x‖ₑ ^ p) ≤
          ENNReal.ofReal (C₀ * volume.real (W_B : Set E) * q_exp ^ k) := by
      intro k
      have hUk_fin : volume (U_W k) ≠ ⊤ := by
        rw [hUW_vol k]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWB_fin
      have hω_pos : 0 < volume (ball (0 : E) 1) := measure_ball_pos volume (0 : E) zero_lt_one
      have hvol_ball : ∀ j : J_k k,
          volume (ball (c k j.1) (r k j.1)) =
            ENNReal.ofReal ((r k j.1) ^ finrank ℝ E) * volume (ball (0 : E) 1) := fun j ↦
        Measure.addHaar_ball volume (c k j.1) ((hpack k).radius_pos j.1).le
      have htsum_eq :
          (∑' j : J_k k, ENNReal.ofReal ((r k j.1) ^ finrank ℝ E)) * volume (ball (0 : E) 1) =
            volume (U_W k) := by
        rw [← ENNReal.tsum_mul_right]
        simp_rw [← hvol_ball]
        exact (hsum_full_Jk k).symm
      have htsum_ne_top : (∑' j : J_k k, ENNReal.ofReal ((r k j.1) ^ finrank ℝ E)) ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.top_mul hω_pos.ne'] at htsum_eq
        exact hUk_fin htsum_eq.symm
      have hsum_r : Summable (fun j : J_k k ↦ (r k j.1) ^ finrank ℝ E) :=
        (ENNReal.summable_toReal htsum_ne_top).congr fun j ↦
          ENNReal.toReal_ofReal (pow_nonneg ((hpack k).radius_pos j.1).le _)
      have htsum_r :
          (∑' j : J_k k, (r k j.1) ^ finrank ℝ E) * volume.real (ball (0 : E) 1) =
            volume.real (U_W k) := by
        have hnn_r : ∀ j : J_k k, 0 ≤ (r k j.1) ^ finrank ℝ E := fun j ↦
          pow_nonneg ((hpack k).radius_pos j.1).le _
        have hofReal_tsum :
            ENNReal.ofReal (∑' j : J_k k, (r k j.1) ^ finrank ℝ E) =
              ∑' j : J_k k, ENNReal.ofReal ((r k j.1) ^ finrank ℝ E) :=
          ENNReal.ofReal_tsum_of_nonneg hnn_r hsum_r
        have htoReal := congrArg ENNReal.toReal htsum_eq
        rw [ENNReal.toReal_mul, ← hofReal_tsum,
          ENNReal.toReal_ofReal (tsum_nonneg hnn_r)] at htoReal
        exact htoReal
      have hsum_term : Summable (fun j : J_k k ↦
          C₁ * (a ^ (-(k : ℝ) * α)) ^ p * (r k j.1) ^ finrank ℝ E) := hsum_r.mul_left _
      have hnn_term : ∀ j : J_k k,
          0 ≤ C₁ * (a ^ (-(k : ℝ) * α)) ^ p * (r k j.1) ^ finrank ℝ E := fun j ↦
        mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg (Real.rpow_nonneg ha.le _) _))
          (pow_nonneg ((hpack k).radius_pos j.1).le _)
      calc (∑' j : J_k k, ∫⁻ x in A (k, j.1), ‖iteratedDerivField c r a α x‖ₑ ^ p)
          ≤ ∑' j : J_k k, ENNReal.ofReal
              (C₁ * (a ^ (-(k : ℝ) * α)) ^ p * (r k j.1) ^ finrank ℝ E) :=
            tsum_le_tsum fun j ↦ hann_bound k j.1
        _ = ENNReal.ofReal (∑' j : J_k k,
              C₁ * (a ^ (-(k : ℝ) * α)) ^ p * (r k j.1) ^ finrank ℝ E) :=
            (ENNReal.ofReal_tsum_of_nonneg hnn_term hsum_term).symm
        _ = ENNReal.ofReal (C₁ * (a ^ (-(k : ℝ) * α)) ^ p *
              (∑' j : J_k k, (r k j.1) ^ finrank ℝ E)) := by rw [tsum_mul_left]
        _ = ENNReal.ofReal (C₀ * volume.real (W_B : Set E) * q_exp ^ k) := by
            congr 1
            have hpow_q : (a ^ (-(k : ℝ) * α)) ^ p * a ^ (k * finrank ℝ E) = q_exp ^ k := by
              dsimp [q_exp]
              rw [mul_pow, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a (k * finrank ℝ E),
                ← Real.rpow_natCast (a ^ (-(p * α))) k, ← Real.rpow_mul ha.le,
                ← Real.rpow_natCast (a ^ (finrank ℝ E : ℝ)) k, ← Real.rpow_mul ha.le,
                Nat.cast_mul]
              congr 1
              · congr 1; ring
              · congr 1; ring
            calc C₁ * (a ^ (-(k : ℝ) * α)) ^ p * (∑' j : J_k k, (r k j.1) ^ finrank ℝ E)
                = C₀ * (a ^ (-(k : ℝ) * α)) ^ p *
                    ((∑' j : J_k k, (r k j.1) ^ finrank ℝ E) * volume.real (ball (0 : E) 1)) := by
                  dsimp [C₁]; ring
              _ = C₀ * (a ^ (-(k : ℝ) * α)) ^ p * volume.real (U_W k) := by rw [htsum_r]
              _ = C₀ * (a ^ (-(k : ℝ) * α)) ^ p *
                    (a ^ (k * finrank ℝ E) * volume.real (W_B : Set E)) := by
                  change C₀ * (a ^ (-(k : ℝ) * α)) ^ p * (volume (U_W k)).toReal = _
                  rw [hUW_vol k, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
                  rfl
              _ = C₀ * volume.real (W_B : Set E) *
                    ((a ^ (-(k : ℝ) * α)) ^ p * a ^ (k * finrank ℝ E)) := by ring
              _ = C₀ * volume.real (W_B : Set E) * q_exp ^ k := by rw [hpow_q]
    have hgeom_WB : Summable (fun k : ℕ ↦ C₀ * volume.real (W_B : Set E) * q_exp ^ k) :=
      (summable_geometric_of_lt_one hq_exp_nn hq_exp_lt1).mul_left _
    have htotal_WB :
        ∫⁻ x in (W_B : Set E), ‖iteratedDerivField c r a α x‖ₑ ^ p < ∞ := by
      rw [← hcongr_WB, lintegral_iUnion hAW_meas hAW_disj,
        tsum_sigma' (f := fun u : IdxW ↦ ∫⁻ x in A_W u, ‖iteratedDerivField c r a α x‖ₑ ^ p)]
      calc (∑' k : ℕ, ∑' j : J_k k, ∫⁻ x in A (k, j.1), ‖iteratedDerivField c r a α x‖ₑ ^ p)
          ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * volume.real (W_B : Set E) * q_exp ^ k) :=
            tsum_le_tsum hlevel_WB
        _ = ENNReal.ofReal (∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun k ↦ mul_nonneg (mul_nonneg hC₀ measureReal_nonneg) (pow_nonneg hq_exp_nn _))
              hgeom_WB).symm
        _ < ∞ := ENNReal.ofReal_lt_top
    have hmemLp_wk_WB : MemLp (iteratedDerivField c r a α) (ENNReal.ofReal p)
        (volume.restrict (W_B : Set E)) :=
      memLp_iff.2 <| by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
          hptop hmeas_wk, ENNReal.toReal_ofReal hp_pos.le]
        exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le) htotal_WB.ne
    let twoPow : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p
    have htwoPow_ne_top : twoPow ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top
    let tail1 : ℕ → ℝ≥0∞ := fun k₀ ↦
      twoPow * (ENNReal.ofReal (q_exp ^ k₀) * volume (W_B : Set E))
    let tail2 : ℕ → ℝ≥0∞ := fun k₀ ↦
      twoPow *
        ENNReal.ofReal ((∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k) -
          ∑ k ∈ Finset.range k₀, C₀ * volume.real (W_B : Set E) * q_exp ^ k)
    have hbound_k₀_WB : ∀ k₀ : ℕ,
        ∫⁻ x in (W_B : Set E),
            ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p ≤
          tail1 k₀ + tail2 k₀ := fun k₀ ↦ by
      have hsplit_set :
          ∫⁻ x in (W_B : Set E),
              ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p =
            (∫⁻ x in (W_B : Set E) ∩ partialAnnuli c r a k₀,
                ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p) +
              ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p :=
        (lintegral_inter_add_sdiff _ _ (measurableSet_partialAnnuli c r a k₀)).symm
      have hterm_zero :
          ∫⁻ x in (W_B : Set E) ∩ partialAnnuli c r a k₀,
              ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p = 0 := by
        have hfd_int : weakFDeriv W_B (F_seq k₀) =ᵐ[
            volume.restrict ((W_B : Set E) ∩ partialAnnuli c r a k₀)]
            fun x ↦
              have _ : Decidable (x ∈ partialAnnuli c r a k₀) := Classical.dec _
              if x ∈ partialAnnuli c r a k₀ then iteratedDerivField c r a α x
              else (a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E :=
          ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hfd_WB k₀)
        have hae_zero :
            (fun x ↦ ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p) =ᵐ[
              volume.restrict ((W_B : Set E) ∩ partialAnnuli c r a k₀)] fun _ ↦ 0 := by
          have hmem_ae : ∀ᵐ x ∂volume.restrict ((W_B : Set E) ∩ partialAnnuli c r a k₀),
              x ∈ (W_B : Set E) ∩ partialAnnuli c r a k₀ :=
            ae_restrict_mem
              (W_B.isOpen.measurableSet.inter (measurableSet_partialAnnuli c r a k₀))
          filter_upwards [hfd_int, hmem_ae] with x hx hx_int
          rw [hx]
          dsimp only
          split_ifs with hmem
          · simp [sub_self, ENNReal.zero_rpow_of_pos hp_pos]
          · exact absurd hx_int.2 hmem
        rw [lintegral_congr_ae hae_zero, lintegral_zero]
      have hterm_diff :
          ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
              ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p ≤
            twoPow *
              ((∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                  ‖weakFDeriv W_B (F_seq k₀) x‖ₑ ^ p) +
                ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                  ‖iteratedDerivField c r a α x‖ₑ ^ p) := by
        have hmeas_w : AEStronglyMeasurable (weakFDeriv W_B (F_seq k₀))
            (volume.restrict ((W_B : Set E) \ partialAnnuli c r a k₀)) :=
          (hlip_WB k₀).memLp_weakFDeriv.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono sdiff_subset le_rfl)
        calc ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p
            ≤ ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                (twoPow *
                  (‖weakFDeriv W_B (F_seq k₀) x‖ₑ ^ p +
                    ‖iteratedDerivField c r a α x‖ₑ ^ p)) :=
              lintegral_mono fun x ↦ by
                calc ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p
                    ≤ (‖weakFDeriv W_B (F_seq k₀) x‖ₑ +
                        ‖iteratedDerivField c r a α x‖ₑ) ^ p :=
                      ENNReal.rpow_le_rpow eNorm_sub_le hp_pos.le
                  _ ≤ (2 * max ‖weakFDeriv W_B (F_seq k₀) x‖ₑ
                        ‖iteratedDerivField c r a α x‖ₑ) ^ p :=
                      ENNReal.rpow_le_rpow
                        (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
                        hp_pos.le
                  _ = twoPow * max (‖weakFDeriv W_B (F_seq k₀) x‖ₑ ^ p)
                        (‖iteratedDerivField c r a α x‖ₑ ^ p) := by
                      dsimp [twoPow]
                      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
                        (ENNReal.monotone_rpow_of_nonneg hp_pos.le).map_max]
                  _ ≤ twoPow * (‖weakFDeriv W_B (F_seq k₀) x‖ₑ ^ p +
                        ‖iteratedDerivField c r a α x‖ₑ ^ p) := by
                      gcongr
                      exact max_le le_self_add le_add_self
          _ = twoPow *
                ((∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                    ‖weakFDeriv W_B (F_seq k₀) x‖ₑ ^ p) +
                  ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                    ‖iteratedDerivField c r a α x‖ₑ ^ p) := by
              rw [lintegral_const_mul' _ _ htwoPow_ne_top,
                lintegral_add_left' (hmeas_w.eNorm.pow_const p)]
      have hg_tail :
          ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
              ‖iteratedDerivField c r a α x‖ₑ ^ p ≤
            ENNReal.ofReal ((∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k) -
              ∑ k ∈ Finset.range k₀, C₀ * volume.real (W_B : Set E) * q_exp ^ k) := by
        have hsub_ann : (W_B : Set E) \ partialAnnuli c r a k₀ ⊆
            (⋃ u : {u : IdxW // k₀ ≤ u.1}, A_W u.1) ∪ ((W_B : Set E) \ ⋃ u : IdxW, A_W u) := by
          intro x hx
          by_cases hx_all : x ∈ ⋃ u : IdxW, A_W u
          · rcases mem_iUnion.1 hx_all with ⟨u, hxu⟩
            by_cases hk : k₀ ≤ u.1
            · exact Or.inl (mem_iUnion.2 ⟨⟨u, hk⟩, hxu⟩)
            · push Not at hk
              exact False.elim (hx.2 (mem_iUnion₂.2 ⟨u.1, hk, mem_iUnion.2 ⟨u.2.1, hxu⟩⟩))
          · exact Or.inr ⟨hx.1, hx_all⟩
        have hdisj_sub :
            Pairwise (Function.onFun Disjoint fun u : {u : IdxW // k₀ ≤ u.1} ↦ A_W u.1) :=
          fun u₁ u₂ hne ↦ hAW_disj (fun h ↦ hne (Subtype.ext h))
        calc ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                ‖iteratedDerivField c r a α x‖ₑ ^ p
            ≤ ∫⁻ x in (⋃ u : {u : IdxW // k₀ ≤ u.1}, A_W u.1) ∪
                  ((W_B : Set E) \ ⋃ u : IdxW, A_W u),
                ‖iteratedDerivField c r a α x‖ₑ ^ p := lintegral_mono_set hsub_ann
          _ ≤ (∫⁻ x in ⋃ u : {u : IdxW // k₀ ≤ u.1}, A_W u.1,
                  ‖iteratedDerivField c r a α x‖ₑ ^ p) +
                ∫⁻ x in (W_B : Set E) \ ⋃ u : IdxW, A_W u,
                  ‖iteratedDerivField c r a α x‖ₑ ^ p := lintegral_union_le _ _ _
          _ = ∑' u : {u : IdxW // k₀ ≤ u.1},
                ∫⁻ x in A_W u.1, ‖iteratedDerivField c r a α x‖ₑ ^ p := by
              rw [setLIntegral_measure_zero _ _ hAW_null, add_zero,
                lintegral_iUnion (s := fun u : {u : IdxW // k₀ ≤ u.1} ↦ A_W u.1)
                  (fun u ↦ hAW_meas u.1) hdisj_sub]
          _ = ∑' u : IdxW,
                if k₀ ≤ u.1 then ∫⁻ x in A_W u, ‖iteratedDerivField c r a α x‖ₑ ^ p else 0 := by
              have hsub_eq := tsum_subtype {u : IdxW | k₀ ≤ u.1}
                (fun u ↦ ∫⁻ x in A_W u, ‖iteratedDerivField c r a α x‖ₑ ^ p)
              simp only [Set.indicator_apply] at hsub_eq
              exact hsub_eq
          _ = ∑' k : ℕ, ∑' j : J_k k,
                if k₀ ≤ k then ∫⁻ x in A (k, j.1), ‖iteratedDerivField c r a α x‖ₑ ^ p else 0 :=
              tsum_sigma'
                (f := fun u : IdxW ↦
                  if k₀ ≤ u.1 then ∫⁻ x in A_W u, ‖iteratedDerivField c r a α x‖ₑ ^ p else 0)
          _ ≤ ∑' k : ℕ, ENNReal.ofReal
                (if k₀ ≤ k then C₀ * volume.real (W_B : Set E) * q_exp ^ k else 0) := by
              refine tsum_le_tsum fun k ↦ ?_
              by_cases hk : k₀ ≤ k
              · simp only [hk, ↓reduceIte]; exact hlevel_WB k
              · simp [hk]
          _ = ENNReal.ofReal (∑' k : ℕ,
                if k₀ ≤ k then C₀ * volume.real (W_B : Set E) * q_exp ^ k else 0) :=
              (ENNReal.ofReal_tsum_of_nonneg
                (fun k ↦ by
                  split_ifs
                  · exact mul_nonneg (mul_nonneg hC₀ measureReal_nonneg) (pow_nonneg hq_exp_nn _)
                  · exact le_rfl)
                (hgeom_WB.indicator {k | k₀ ≤ k} |>.congr fun k ↦ by
                  simp [Set.indicator_apply])).symm
          _ = ENNReal.ofReal ((∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k) -
                ∑ k ∈ Finset.range k₀, C₀ * volume.real (W_B : Set E) * q_exp ^ k) := by
              congr 1
              have hsplit_sum := hgeom_WB.sum_add_tsum_nat_add k₀
              have hshift :
                  (∑' k : ℕ, if k₀ ≤ k then C₀ * volume.real (W_B : Set E) * q_exp ^ k else 0) =
                    ∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ (k + k₀) := by
                have hcomp :
                    (fun k : ℕ ↦ C₀ * volume.real (W_B : Set E) * q_exp ^ (k + k₀)) =
                    (fun m : ℕ ↦
                      if k₀ ≤ m then C₀ * volume.real (W_B : Set E) * q_exp ^ m else 0) ∘
                      (fun k : ℕ ↦ k + k₀) := by
                  ext k; simp
                rw [hcomp]
                refine (Function.Injective.tsum_eq
                  (fun _ _ h ↦ Nat.add_right_cancel h) fun m hm ↦ ?_).symm
                by_contra hnot_mem
                have hlt : ¬ k₀ ≤ m := fun hle ↦ hnot_mem ⟨m - k₀, Nat.sub_add_cancel hle⟩
                simp [hlt] at hm
              rw [hshift]
              linarith
      rw [hsplit_set, hterm_zero, zero_add]
      calc ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
              ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p
          ≤ twoPow *
              ((∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                  ‖weakFDeriv W_B (F_seq k₀) x‖ₑ ^ p) +
                ∫⁻ x in (W_B : Set E) \ partialAnnuli c r a k₀,
                  ‖iteratedDerivField c r a α x‖ₑ ^ p) := hterm_diff
        _ ≤ twoPow *
              (ENNReal.ofReal (q_exp ^ k₀) * volume (W_B : Set E) +
                ENNReal.ofReal ((∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k) -
                  ∑ k ∈ Finset.range k₀, C₀ * volume.real (W_B : Set E) * q_exp ^ k)) := by
            gcongr
            exact hwk_tail k₀
        _ = tail1 k₀ + tail2 k₀ := mul_add _ _ _
    have hG_lim_WB : Tendsto (fun k₀ ↦ ∫⁻ x in (W_B : Set E),
        ‖weakFDeriv W_B (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p) atTop (𝓝 0) := by
      have htend1 : Tendsto tail1 atTop (𝓝 0) := by
        have hq_lim : Tendsto (fun k₀ : ℕ ↦ ENNReal.ofReal (q_exp ^ k₀)) atTop (𝓝 0) := by
          simpa only [ENNReal.ofReal_zero] using
            ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq_exp_nn hq_exp_lt1)
        simpa [tail1] using ENNReal.Tendsto.const_mul
          (ENNReal.Tendsto.mul_const hq_lim (Or.inr hWB_fin)) (Or.inr htwoPow_ne_top)
      have htend2 : Tendsto tail2 atTop (𝓝 0) := by
        have hsub_lim : Tendsto (fun k₀ : ℕ ↦
            (∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k) -
              ∑ k ∈ Finset.range k₀, C₀ * volume.real (W_B : Set E) * q_exp ^ k) atTop (𝓝 0) := by
          have hlim : Tendsto (fun k₀ : ℕ ↦
              (∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k) -
                ∑ k ∈ Finset.range k₀, C₀ * volume.real (W_B : Set E) * q_exp ^ k) atTop
              (𝓝 ((∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k) -
                ∑' k : ℕ, C₀ * volume.real (W_B : Set E) * q_exp ^ k)) :=
            tendsto_const_nhds.sub hgeom_WB.hasSum.tendsto_sum_nat
          rwa [sub_self] at hlim
        simpa [tail2, ENNReal.ofReal_zero] using ENNReal.Tendsto.const_mul
          (ENNReal.tendsto_ofReal hsub_lim) (Or.inr htwoPow_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htend1.add htend2) (fun _ ↦ bot_le) hbound_k₀_WB
    obtain ⟨hW1p_WB, hfd_lim_WB⟩ := Sobolev.memW1p_of_tendsto_lintegral hp_ge1 hptop hlip_WB
      hmemLp_f_WB hmemLp_wk_WB
      (by simpa only [ENNReal.toReal_ofReal hp_pos.le] using hf_lim_WB)
      (by simpa only [ENNReal.toReal_ofReal hp_pos.le] using hG_lim_WB)
    exact ⟨W_B, hWB_sub_Ω, hB_diff_WB, hW1p_WB, hfd_lim_WB, hf_lim_WB, hG_lim_WB, hWB_ann_null⟩
  -- Restrict from `W_B` to any ball `ball y R` with `closedBall y R ⊆ Ω`.
  have hball_local : ∀ (y : E) (R : ℝ), 0 < R → closedBall y R ⊆ (Ω : Set E) →
      MemW1p (ENNReal.ofReal p) ⟨ball y R, isOpen_ball⟩ f ∧
      weakFDeriv ⟨ball y R, isOpen_ball⟩ f =ᵐ[volume.restrict (ball y R)]
        iteratedDerivField c r a α ∧
      volume (ball y R \ ⋃ k, ⋃ j,
        (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) = 0 := by
    intro y R hR hBΩ
    obtain ⟨W_B, -, hB_diff_WB', hW1p_WB, hfd_lim_WB, hf_lim_WB, hG_lim_WB, hWB_ann_null⟩ :=
      hball_hull y R hR
    let B_op : Opens E := ⟨ball y R, isOpen_ball⟩
    have hB_sub_Ω : (B_op : Set E) ⊆ (Ω : Set E) := ball_subset_closedBall.trans hBΩ
    have hB_diff_WB : volume ((B_op : Set E) \ (W_B : Set E)) = 0 := by
      have heq : (B_op : Set E) ∩ (Ω : Set E) = (B_op : Set E) := inter_eq_left.2 hB_sub_Ω
      change volume ((ball y R) \ (W_B : Set E)) = 0
      change (ball y R) ∩ (Ω : Set E) = ball y R at heq
      rwa [← heq]
    have hB_le_WB : volume.restrict (B_op : Set E) ≤ volume.restrict (W_B : Set E) := by
      have hcongr_BW : volume.restrict (B_op : Set E) =
          volume.restrict ((B_op : Set E) ∩ (W_B : Set E)) := by
        refine Measure.restrict_congr_set ?_
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · rw [Set.sdiff_self_inter]
          exact hB_diff_WB
        · have hemp : ((B_op : Set E) ∩ (W_B : Set E)) \ (B_op : Set E) = ∅ :=
            sdiff_eq_empty.2 inter_subset_left
          simp [hemp]
      rw [hcongr_BW]
      exact Measure.restrict_mono inter_subset_right le_rfl
    let F_seq : ℕ → E → E := iteratedApprox c r a α
    have hlip_B : ∀ k, MemW1p (ENNReal.ofReal p) B_op (F_seq k) :=
      memW1p_iteratedApprox_of_isBounded isBounded_ball ha ha1 hUsucc hpack hα.le
    have hfd_B_WB : ∀ k₀, weakFDeriv B_op (F_seq k₀) =ᵐ[volume.restrict (B_op : Set E)]
        weakFDeriv W_B (F_seq k₀) := fun k₀ ↦ by
      obtain ⟨M_lip, hlip⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα.le k₀
      have hloc_E : LocallyLipschitzOn univ (F_seq k₀) := fun x _ ↦
        let ⟨K', t, ht, hKt⟩ := hlip.locallyLipschitz x
        ⟨K', t, mem_nhdsWithin_of_mem_nhds ht, hKt⟩
      have hae_B : weakFDeriv B_op (F_seq k₀) =ᵐ[volume.restrict (B_op : Set E)]
          fderiv ℝ (F_seq k₀) :=
        ((hloc_E.mono (subset_univ _)).memW1pLoc (q := ENNReal.ofReal p)).2
      have hae_WB : weakFDeriv W_B (F_seq k₀) =ᵐ[volume.restrict (W_B : Set E)]
          fderiv ℝ (F_seq k₀) :=
        ((hloc_E.mono (subset_univ _)).memW1pLoc (q := ENNReal.ofReal p)).2
      exact hae_B.trans (ae_mono hB_le_WB hae_WB.symm)
    have hf_lim_B : Tendsto (fun k₀ ↦ ∫⁻ x in (B_op : Set E), ‖F_seq k₀ x - f x‖ₑ ^ p)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf_lim_WB
        (fun _ ↦ bot_le) (fun k₀ ↦ lintegral_mono' hB_le_WB le_rfl)
    have hG_lim_B : Tendsto (fun k₀ ↦ ∫⁻ x in (B_op : Set E),
        ‖weakFDeriv B_op (F_seq k₀) x - iteratedDerivField c r a α x‖ₑ ^ p) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_lim_WB
        (fun _ ↦ bot_le) fun k₀ ↦ ?_
      rw [lintegral_congr_ae ((hfd_B_WB k₀).mono fun x hx ↦ by rw [hx])]
      exact lintegral_mono' hB_le_WB le_rfl
    obtain ⟨hW1p_B, hfd_lim_B⟩ := Sobolev.memW1p_of_tendsto_lintegral hp_ge1 hptop hlip_B
      (hW1p_WB.memLp.mono_measure hB_le_WB)
      ((hW1p_WB.memLp_weakFDeriv.ae_eq hfd_lim_WB).mono_measure hB_le_WB)
      (by simpa only [ENNReal.toReal_ofReal hp_pos.le] using hf_lim_B)
      (by simpa only [ENNReal.toReal_ofReal hp_pos.le] using hG_lim_B)
    have hB_ann_null : volume ((B_op : Set E) \ ⋃ k, ⋃ j,
        (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) = 0 :=
      measure_mono_null (fun x ⟨hxB, hxnot⟩ ↦ by_cases (fun hxW : x ∈ (W_B : Set E) ↦
        Or.inr ⟨hxW, hxnot⟩) fun hxW ↦ Or.inl ⟨hxB, hxW⟩)
        (measure_union_null hB_diff_WB hWB_ann_null)
    exact ⟨hW1p_B, hfd_lim_B, hB_ann_null⟩
  -- Global `W^{1, p}_loc(Ω; E)` regularity and weak derivative identification.
  have hf_W1pLoc : MemW1pLoc volume Ω (ENNReal.ofReal p) f := by
    refine Sobolev.memW1pLoc_iff_locally.2 fun x hx ↦ ?_
    obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    exact ⟨⟨ball x R, isOpen_ball⟩, mem_ball_self hR, ball_subset_closedBall.trans hRΩ,
      (hball_local x R hR hRΩ).1.memW1pLoc⟩
  let ℬ : Set (Set E) := {B : Set E | ∃ (y : E) (R : ℝ), 0 < R ∧
    closedBall y R ⊆ (Ω : Set E) ∧ B = ball y R}
  have hℬ_open : ∀ B ∈ ℬ, IsOpen B := by rintro _ ⟨y, R, -, -, rfl⟩; exact isOpen_ball
  have hℬ_cov : ⋃₀ ℬ = (Ω : Set E) := by
    ext x; simp only [mem_sUnion, ℬ]; constructor
    · rintro ⟨_, ⟨y, R, -, hRΩ, rfl⟩, hxB⟩; exact hRΩ (ball_subset_closedBall hxB)
    · intro hx; obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
      exact ⟨ball x R, ⟨x, R, hR, hRΩ, rfl⟩, mem_ball_self hR⟩
  obtain ⟨ℱ, hℱ_cnt, hℱℬ, hℱ_cov⟩ := isOpen_sUnion_countable ℬ hℬ_open
  rw [hℬ_cov] at hℱ_cov
  have : Countable ℱ := hℱ_cnt
  have hf_fderiv : weakFDeriv Ω f =ᵐ[volume.restrict (Ω : Set E)] iteratedDerivField c r a α := by
    have hℱ_open : IsOpen (⋃₀ ℱ) := isOpen_sUnion fun B hB ↦ hℬ_open B (hℱℬ hB)
    rw [← hℱ_cov, EventuallyEq, ae_iff, Measure.restrict_apply' hℱ_open.measurableSet]
    have hsub : {x | weakFDeriv Ω f x ≠ iteratedDerivField c r a α x} ∩ ⋃₀ ℱ ⊆
        ⋃ B : ℱ, ({x | weakFDeriv Ω f x ≠ iteratedDerivField c r a α x} ∩ B.1) := by
      rintro x ⟨hxne, hxU⟩; obtain ⟨B, hBℱ, hxB⟩ := mem_sUnion.1 hxU
      exact mem_iUnion.2 ⟨⟨B, hBℱ⟩, hxne, hxB⟩
    refine measure_mono_null hsub (measure_iUnion_null fun B ↦ ?_)
    obtain ⟨y, R, hR, hRΩ, hBeq⟩ := hℱℬ B.2
    rw [hBeq]
    obtain ⟨hW1p_B, hfd_B, -⟩ := hball_local y R hR hRΩ
    have hres : weakFDeriv Ω f =ᵐ[volume.restrict (ball y R)]
        weakFDeriv ⟨ball y R, isOpen_ball⟩ f :=
      ((memW1pLoc_hasWeakFDerivOn_weakFDeriv hf_W1pLoc).mono
        (ball_subset_closedBall.trans hRΩ)).ae_eq hW1p_B.hasWeakFDerivOn_weakFDeriv
    have htrans := hres.trans hfd_B
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' isOpen_ball.measurableSet] at htrans
    exact htrans
  have hΩ_ann_null : volume ((Ω : Set E) \ ⋃ k, ⋃ j,
      (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) = 0 := by
    rw [← hℱ_cov]
    have hsub : (⋃₀ ℱ) \ (⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) ⊆
        ⋃ B : ℱ, (B.1 \ ⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))) := by
      rintro x ⟨hxU, hxnot⟩; obtain ⟨B, hBℱ, hxB⟩ := mem_sUnion.1 hxU
      exact mem_iUnion.2 ⟨⟨B, hBℱ⟩, hxB, hxnot⟩
    refine measure_mono_null hsub (measure_iUnion_null fun B ↦ ?_)
    obtain ⟨y, R, hR, hRΩ, hBeq⟩ := hℱℬ B.2
    rw [hBeq]; exact (hball_local y R hR hRΩ).2.2
  have hf_wqr : IsWeaklyQuasiregular K Ω f := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega)
    have hnull_ann : ∀ᵐ x ∂volume.restrict (Ω : Set E),
        x ∈ ⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
      rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet,
        show {x | ¬ x ∈ ⋃ k, ⋃ j,
          (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))} ∩ (Ω : Set E) =
          (Ω : Set E) \ ⋃ k, ⋃ j,
            (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) by ext x; simp [and_comm]]
      exact hΩ_ann_null
    have hae_ann : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∃ k j, x ≠ c k j ∧
        weakFDeriv Ω f x = radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x := by
      filter_upwards [hf_fderiv, hnull_ann] with x hfd hx
      rcases mem_iUnion.1 hx with ⟨k, hxk⟩
      rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
      have hx_ne : x ≠ c k j := by
        intro hceq; have hnot := hxj.2
        rw [mem_closedBall, dist_eq_norm, hceq, sub_self, norm_zero, not_le] at hnot
        linarith [mul_pos ha ((hpack k).radius_pos j)]
      exact ⟨k, j, hx_ne, hfd.trans
        (iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus ha1 hUsucc hpack α hxj)⟩
    rw [isWeaklyQuasiregular_iff]
    refine ⟨hK, hf_W1pLoc.mono_exponent hp_ge1, Or.inr ?_, ?_⟩
    · filter_upwards [hae_ann] with x ⟨k, j, hx_ne, hfd⟩
      rw [hfd, det_radialInversionDeriv (by omega) (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α hx_ne]
      have h1 : 0 ≤ α - 1 := by linarith
      have h2 : 0 ≤ (a ^ (-(k : ℝ) * α) * (r k j / ‖x - c k j‖) ^ α) ^ finrank ℝ E :=
        pow_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
          (Real.rpow_nonneg (div_nonneg ((hpack k).radius_pos j).le (norm_nonneg _)) _)) _
      nlinarith
    · filter_upwards [hae_ann] with x ⟨k, j, hx_ne, hfd⟩ ξ hξ η hη
      rw [hfd]
      calc ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x ξ‖
          ≤ (max 1 (α - 1) / min 1 (α - 1)) *
              ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x η‖ :=
            radialInversionDeriv_sphere_bound ((hpack k).radius_pos j)
              (Real.rpow_nonneg ha.le _) hα hx_ne hξ hη
        _ ≤ K * ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x η‖ :=
            mul_le_mul_of_nonneg_right hK_dil (norm_nonneg _)
  have hcantor_blowup : cantorBallSet z_tree δ_seq ⊆ singularSet Ω f := by
    refine cantorBallSet_subset_singularSet (by omega) ha ha1 hα hr₀ hδ
      (by rw [h1δ, ← hlam_eq]; exact hlam1)
      (fun _ ↦ by dsimp [δ_seq]; rw [h1δ, ← hlam_eq]) hUsucc hpack hcantor_sub idx hidx_c hidx_r
      (c_T := r₀ * a ^ (1 - α) / (12 * Real.sqrt (finrank ℝ E : ℝ)))
      (by simpa only [h1δ] using hcenter_lb') (by simpa only [h1δ] using hcoeff_pos')
      fun y r_b hr_b hcb_sub ↦ ?_
    have : IsFiniteMeasure (volume.restrict (ball y r_b)) := ⟨by simp [measure_ball_lt_top]⟩
    exact ((hball_local y r_b hr_b hcb_sub).1.memLp.mono_exponent hp_ge1).integrable
      le_rfl |>.norm
  exact ⟨f, hf_W1pLoc, hf_wqr, hs_le_max.trans ((dimH_cantorBallSet_ge hM_ge2 htree hr₀ hlam0 hlam1
    (fun _ ↦ rfl) (le_max_right s_target 0) hdim_crit).trans (dimH_mono hcantor_blowup))⟩

/-- **Singular-set Hausdorff dimension lower bound in `W^{1, 1}_loc`**: for every `3 ≤ n`,
`1 ≤ K`, `0 < ε`, and nonempty open `Ω ⊆ E`, there exists a weakly `K`-quasiregular mapping
`f ∈ W^{1, 1}_loc(Ω; E)` whose singular set satisfies
`ENNReal.ofReal (min (n * K / (K + 1)) (n - 1) - ε) ≤ dimH (singularSet Ω f)`. -/
theorem theorem_dimension_first (hn : 3 ≤ finrank ℝ E) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε)
    {Ω : Opens E} (hΩ : (Ω : Set E).Nonempty) :
    ∃ f : E → E, MemW1pLoc volume Ω 1 f ∧ IsWeaklyQuasiregular K Ω f ∧
      ENNReal.ofReal (min ((finrank ℝ E : ℝ) * K / (K + 1)) ((finrank ℝ E : ℝ) - 1) - ε) ≤
        dimH (singularSet Ω f) := by
  have hn_real : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  let s_target : ℝ := min ((finrank ℝ E : ℝ) * K / (K + 1)) ((finrank ℝ E : ℝ) - 1) - ε
  by_cases hK1 : K = 1
  · let p : ℝ := (1 + (finrank ℝ E : ℝ) / 2) / 2
    have hp1 : 1 < p := by dsimp [p]; linarith
    have hs_target : s_target < (finrank ℝ E : ℝ) * ((2 : ℝ) - 1) / 2 := by
      have : min ((finrank ℝ E : ℝ) * K / (K + 1)) ((finrank ℝ E : ℝ) - 1) ≤
          (finrank ℝ E : ℝ) / 2 := (min_le_left _ _).trans_eq (by subst hK1; ring)
      dsimp [s_target]; linarith
    obtain ⟨f, hf_W1p, hf_wqr, hdim⟩ := exists_weaklyQuasiregular_cantor_singularSet hn hΩ hK
      (by norm_num : (1 : ℝ) < 2) (by subst hK1; norm_num) hp1 (by dsimp [p]; linarith) hs_target
    exact ⟨f, hf_W1p.mono_exponent (ENNReal.ofReal_one.symm.trans_le
      (ENNReal.ofReal_le_ofReal hp1.le)), hf_wqr, hdim⟩
  · have hK_gt1 : 1 < K := lt_of_le_of_ne hK (Ne.symm hK1)
    let K_eff : ℝ := min K ((finrank ℝ E : ℝ) - 1)
    have hK_eff_gt1 : 1 < K_eff := lt_min hK_gt1 (by linarith)
    have hK_eff_leK : K_eff ≤ K := min_le_left _ _
    have hK_eff_len : K_eff ≤ (finrank ℝ E : ℝ) - 1 := min_le_right _ _
    let δ_α : ℝ := min ((K_eff - 1) / 2) (ε / (2 * (finrank ℝ E : ℝ)))
    have hδ_pos : 0 < δ_α := lt_min (by linarith) (by positivity)
    have hδ_le1 : δ_α ≤ (K_eff - 1) / 2 := min_le_left _ _
    let α : ℝ := 1 + K_eff - δ_α
    have hα : 1 < α := by dsimp [α]; linarith
    have hα_lt_n : α < (finrank ℝ E : ℝ) := by dsimp [α]; linarith
    have hα_pos : 0 < α := zero_lt_one.trans hα
    have hK_dil : max 1 (α - 1) / min 1 (α - 1) ≤ K := by
      have h1 : 1 ≤ α - 1 := by dsimp [α]; linarith
      rw [max_eq_right h1, min_eq_left h1, div_one]
      exact (by dsimp [α]; linarith : α - 1 ≤ K_eff).trans hK_eff_leK
    let p : ℝ := (1 + (finrank ℝ E : ℝ) / α) / 2
    have hnp_gt1 : 1 < (finrank ℝ E : ℝ) / α := (one_lt_div hα_pos).2 hα_lt_n
    have hp1 : 1 < p := by dsimp [p]; linarith
    have hcrit : p * α < (finrank ℝ E : ℝ) :=
      (lt_div_iff₀ hα_pos).1 (by dsimp [p]; linarith : p < (finrank ℝ E : ℝ) / α)
    have hs_target : s_target < (finrank ℝ E : ℝ) * (α - 1) / α := by
      have hmin_eq : min ((finrank ℝ E : ℝ) * K / (K + 1)) ((finrank ℝ E : ℝ) - 1) =
          (finrank ℝ E : ℝ) * K_eff / (K_eff + 1) := by
        by_cases hKn : K ≤ (finrank ℝ E : ℝ) - 1
        · rw [show K_eff = K from min_eq_left hKn, min_eq_left]
          rw [div_le_iff₀ (by linarith)]; nlinarith
        · push Not at hKn
          rw [show K_eff = (finrank ℝ E : ℝ) - 1 from min_eq_right hKn.le, min_eq_right]
          · have : ((finrank ℝ E : ℝ) - 1) + 1 = (finrank ℝ E : ℝ) := by ring
            rw [this, mul_div_cancel_left₀ _ (by linarith)]
          · rw [le_div_iff₀ (by linarith)]; nlinarith
      have hdiv_ge : (finrank ℝ E : ℝ) * (K_eff - δ_α) / (K_eff + 1) ≤
          (finrank ℝ E : ℝ) * (α - 1) / α := by
        rw [show K_eff - δ_α = α - 1 by dsimp [α]; ring]
        exact div_le_div_of_nonneg_left (by positivity) hα_pos (by dsimp [α]; linarith)
      have hδ_eps : (finrank ℝ E : ℝ) * δ_α / (K_eff + 1) < ε := by
        have h2 : (finrank ℝ E : ℝ) * δ_α ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
            (by field_simp [show (finrank ℝ E : ℝ) ≠ 0 by linarith])
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      dsimp [s_target]; rw [hmin_eq]
      have hsplit : (finrank ℝ E : ℝ) * K_eff / (K_eff + 1) -
          (finrank ℝ E : ℝ) * (K_eff - δ_α) / (K_eff + 1) =
          (finrank ℝ E : ℝ) * δ_α / (K_eff + 1) := by ring
      linarith
    obtain ⟨f, hf_W1p, hf_wqr, hdim⟩ :=
      exists_weaklyQuasiregular_cantor_singularSet hn hΩ hK hα hK_dil hp1 hcrit hs_target
    exact ⟨f, hf_W1p.mono_exponent (ENNReal.ofReal_one.symm.trans_le
      (ENNReal.ofReal_le_ofReal hp1.le)), hf_wqr, hdim⟩

/-- **Singular-set Hausdorff dimension lower bound in `W^{1, p}_loc` (`1 < p < n`)**: for every
`3 ≤ n` and `1 < p < n`, there exists `K_p = K(n, p) ≥ 1` such that for every `0 < ε` and nonempty
open `Ω ⊆ E`, there is a weakly `K_p`-quasiregular mapping `f ∈ W^{1, p}_loc(Ω; E)` with
`ENNReal.ofReal (n - p - ε) ≤ dimH (singularSet Ω f)`. -/
theorem theorem_dimension_second (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hpn : p < (finrank ℝ E : ℝ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {Ω : Opens E}, (Ω : Set E).Nonempty →
      ∃ f : E → E, MemW1pLoc volume Ω (ENNReal.ofReal p) f ∧ IsWeaklyQuasiregular K Ω f ∧
        ENNReal.ofReal ((finrank ℝ E : ℝ) - p - ε) ≤ dimH (singularSet Ω f) := by
  have hn_real : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hnp_gt1 : 1 < (finrank ℝ E : ℝ) / p := (one_lt_div hp_pos).2 hpn
  let K : ℝ := max (2 * p / ((finrank ℝ E : ℝ) - p)) ((finrank ℝ E : ℝ) / p - 1)
  have hK : 1 ≤ K := by
    by_cases h : (finrank ℝ E : ℝ) / 2 ≤ p
    · exact ((le_div_iff₀ (by linarith)).2 (by linarith)).trans (le_max_left _ _)
    · push Not at h
      have : 2 < (finrank ℝ E : ℝ) / p := (lt_div_iff₀ hp_pos).2 (by linarith)
      exact (by linarith : 1 ≤ (finrank ℝ E : ℝ) / p - 1).trans (le_max_right _ _)
  refine ⟨K, hK, fun {ε} hε {Ω} hΩ ↦ ?_⟩
  let δ₀ : ℝ := if (finrank ℝ E : ℝ) / 2 ≤ p then ((finrank ℝ E : ℝ) / p - 1) / 2
    else ((finrank ℝ E : ℝ) / p - 2) / 2
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]; split_ifs with h
    · linarith
    · push Not at h; have : 2 < (finrank ℝ E : ℝ) / p :=
      (lt_div_iff₀ hp_pos).2 (by linarith); linarith
  let δ_α : ℝ := min δ₀ (ε / (2 * (finrank ℝ E : ℝ) * p))
  have hδ_pos : 0 < δ_α := lt_min hδ₀ (by positivity)
  have hδ_le₀ : δ_α ≤ δ₀ := min_le_left _ _
  have hδ_le : δ_α ≤ ε / (2 * (finrank ℝ E : ℝ) * p) := min_le_right _ _
  let α : ℝ := (finrank ℝ E : ℝ) / p - δ_α
  have hα : 1 < α := by
    dsimp [α, δ₀] at *; split_ifs at hδ_le₀ with h
    · linarith
    · push Not at h; have : 2 < (finrank ℝ E : ℝ) / p :=
      (lt_div_iff₀ hp_pos).2 (by linarith); linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hK_dil : max 1 (α - 1) / min 1 (α - 1) ≤ K := by
    by_cases h : (finrank ℝ E : ℝ) / 2 ≤ p
    · have hlt1 : α - 1 ≤ 1 := by
        have : (finrank ℝ E : ℝ) / p ≤ 2 := (div_le_iff₀ hp_pos).2 (by linarith)
        dsimp [α]; linarith
      rw [max_eq_left hlt1, min_eq_right hlt1, one_div]
      have hlow : ((finrank ℝ E : ℝ) - p) / (2 * p) ≤ α - 1 := by
        have hd : δ_α ≤ ((finrank ℝ E : ℝ) / p - 1) / 2 := by simpa [δ₀, h] using hδ_le₀
        have heq : (((finrank ℝ E : ℝ) / p - 1) / 2) = ((finrank ℝ E : ℝ) - p) / (2 * p) := by
          field_simp [hp_pos.ne']
        dsimp [α]; linarith
      exact (by simpa [inv_div] using inv_anti₀ (by positivity : 0 < ((finrank ℝ E : ℝ) - p) /
        (2 * p)) hlow : (α - 1)⁻¹ ≤ 2 * p / ((finrank ℝ E : ℝ) - p)).trans (le_max_left _ _)
    · push Not at h
      have hnp2 : 2 < (finrank ℝ E : ℝ) / p := (lt_div_iff₀ hp_pos).2 (by linarith)
      have hd : δ_α ≤ ((finrank ℝ E : ℝ) / p - 2) / 2 := by simpa [δ₀, not_le.2 h] using hδ_le₀
      have hgt1 : 1 ≤ α - 1 := by dsimp [α]; linarith
      rw [max_eq_right hgt1, min_eq_left hgt1, div_one]
      exact (by dsimp [α]; linarith : α - 1 ≤ (finrank ℝ E : ℝ) / p - 1).trans (le_max_right _ _)
  have hcrit : p * α < (finrank ℝ E : ℝ) := by
    have h1 := (lt_div_iff₀ hp_pos).1 (by dsimp [α]; linarith : α < (finrank ℝ E : ℝ) / p)
    linarith [mul_comm α p]
  have hs_target : (finrank ℝ E : ℝ) - p - ε < (finrank ℝ E : ℝ) * (α - 1) / α := by
    have h1 : (finrank ℝ E : ℝ) * (α - 1) / α = (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / α := by
      field_simp [hα_pos.ne']
    have h2 : (finrank ℝ E : ℝ) / α - p = p * δ_α / α := by
      rw [show (finrank ℝ E : ℝ) = p * (α + δ_α) by dsimp [α]; field_simp [hp_pos.ne']; ring]
      field_simp [hα_pos.ne']; ring
    have h3 : p * δ_α / α < ε := by
      have hnum : p * δ_α ≤ ε / 2 := ((mul_le_mul_of_nonneg_left hδ_le hp_pos.le).trans_eq
        (by field_simp [show (finrank ℝ E : ℝ) ≠ 0 by linarith, hp_pos.ne'] :
          p * (ε / (2 * (finrank ℝ E : ℝ) * p)) = ε / (2 * (finrank ℝ E : ℝ)))).trans
        (div_le_div_of_nonneg_left hε.le zero_lt_two (by linarith))
      rw [div_lt_iff₀ hα_pos]; nlinarith
    linarith
  exact exists_weaklyQuasiregular_cantor_singularSet hn hΩ hK hα hK_dil hp1 hcrit hs_target

/-- **Singular-set Hausdorff dimension lower bounds**: combined statement of both regimes of
the singular-set dimension theorem (`theorem_dimension_first` and `theorem_dimension_second`). -/
theorem theorem_dimension (hn : 3 ≤ finrank ℝ E) :
    (∀ {ε : ℝ}, 0 < ε → ∀ {Ω : Opens E}, (Ω : Set E).Nonempty →
      ∀ {K : ℝ}, 1 ≤ K → ∃ f : E → E, MemW1pLoc volume Ω 1 f ∧ IsWeaklyQuasiregular K Ω f ∧
        ENNReal.ofReal (min ((finrank ℝ E : ℝ) * K / (K + 1)) ((finrank ℝ E : ℝ) - 1) - ε) ≤
          dimH (singularSet Ω f)) ∧
    (∀ {p : ℝ}, 1 < p → p < (finrank ℝ E : ℝ) → ∃ K : ℝ, 1 ≤ K ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ {Ω : Opens E}, (Ω : Set E).Nonempty →
        ∃ f : E → E, MemW1pLoc volume Ω (ENNReal.ofReal p) f ∧ IsWeaklyQuasiregular K Ω f ∧
          ENNReal.ofReal ((finrank ℝ E : ℝ) - p - ε) ≤ dimH (singularSet Ω f)) :=
  ⟨fun {_} hε {_} hΩ {_} hK ↦ theorem_dimension_first hn hK hε hΩ,
    fun {_} hp1 hpn ↦ theorem_dimension_second hn hp1 hpn⟩

end SingularSetDimension

end Papers.arxiv_2605_01535
