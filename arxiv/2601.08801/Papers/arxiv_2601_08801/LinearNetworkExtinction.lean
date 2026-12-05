module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08801.DeficiencyZeroExtinction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Barbalat's Lemma and Strong Extinction in Linear Reaction Networks

Formalization of Lemma 3.17 and Theorem 1.3 of Agarwal, Craciun, Deshpande, and Jin
(`arXiv:2601.08801`, 2026):

- **Barbalat's lemma** (Lemma 3.17): `barbalat_lemma`.
- **Linear (first-order) reaction networks** (`IsLinearReactionNetwork`): every source complex is
  a single species `X_i` (`Pi.single i 1`) and every target complex is either `∅` (`0`) or a single
  species `X_j` (`Pi.single j 1`). Includes mass dissipation `∑ i, f_i(x) ≤ 0` and global forward
  existence on the compact simplex `D = {x ∈ ℝ_{≥0}^σ | ∑ i, x_i ≤ ∑ i, x₀_i}`.
- **Strong extinction outside terminal strongly connected components** (Theorem 1.3):
  `ReactionNetwork.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory`,
  `ReactionNetwork.exists_globalForward_strong_extinction_of_linear`,
  `ReactionNetwork.exhibitsStrongExtinctionIn_of_linear_of_not_weaklyReversible`, and
  `ReactionNetwork.exhibitsStrongExtinction_of_linear_of_not_weaklyReversible`.

## Main declarations

- `Papers.arxiv_2601_08801.barbalat_lemma`.
- `ReactionNetwork.IsLinearReactionNetwork`,
  `ReactionNetwork.IsLinearReactionNetwork.hasNatComplexes`,
  `ReactionNetwork.IsLinearReactionNetwork.existsUnique_globalForward`,
  `ReactionNetwork.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory`,
  `ReactionNetwork.exists_globalForward_strong_extinction_of_linear`,
  `ReactionNetwork.exhibitsStrongExtinctionIn_of_linear_of_not_weaklyReversible`,
  `ReactionNetwork.exhibitsStrongExtinction_of_linear_of_not_weaklyReversible`,
  `linearNetwork_strongExtinction_witness`.

## Source correspondence

- `final.tex` (`arXiv:2601.08801`):
  - Lemma 3.17: `barbalat_lemma`.
  - Theorem 1.3:
    `ReactionNetwork.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory`,
    `ReactionNetwork.exists_globalForward_strong_extinction_of_linear`,
    `ReactionNetwork.exhibitsStrongExtinctionIn_of_linear_of_not_weaklyReversible`,
    `ReactionNetwork.exhibitsStrongExtinction_of_linear_of_not_weaklyReversible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_08801

open Filter Finset Relation Set Topology

/-! ### 1. Barbalat's Lemma (Lemma 3.17) -/

section Barbalat

/-- **Barbalat's Lemma**: If `f : ℝ → ℝ` is differentiable on `[0, ∞)` with derivative `f'`,
`lim_{t → ∞} f(t) = c` for a finite `c : ℝ`, and `f'` is uniformly continuous on `[0, ∞)`, then
`lim_{t → ∞} f'(t) = 0`. -/
theorem barbalat_lemma {f f' : ℝ → ℝ} {c : ℝ}
    (hf_deriv : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hf_lim : Tendsto f atTop (𝓝 c))
    (hf'_uc : UniformContinuousOn f' (Ici 0)) :
    Tendsto f' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hf'_uc (ε / 2) (half_pos hε)
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ_pos
  have hdiff_lim : Tendsto (fun t : ℝ ↦ f (t + h) - f t) atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℝ ↦ f (t + h)) atTop (𝓝 c) :=
      hf_lim.comp (tendsto_atTop_add_const_right atTop h tendsto_id)
    simpa [sub_self] using hshift.sub hf_lim
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hdiff_lim (ε * h / 2) (by positivity)
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have htT₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have hlt_ab : t < t + h := by linarith
  have hcont_Icc : ContinuousOn f (Icc t (t + h)) := fun s hs ↦
    (hf_deriv s (ht0.trans hs.1)).continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ s ∈ Ioo t (t + h), HasDerivAt f (f' s) s := fun s hs ↦
    hf_deriv s (ht0.trans hs.1.le)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt_ab hcont_Icc hderiv_Ioo
  have hξ0 : 0 ≤ ξ := ht0.trans hξ_mem.1.le
  have hdist_ξt : dist ξ t < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ_mem.1.le)]
    have h1 : ξ - t < h := by linarith [hξ_mem.2]
    dsimp [h] at h1
    linarith
  have hf'_close : dist (f' ξ) (f' t) < ε / 2 := huc ξ hξ0 t ht0 hdist_ξt
  have hdiff_bound : |f (t + h) - f t| < ε * h / 2 := by
    simpa [Real.dist_eq] using hT₀ t htT₀
  have hf'ξ_bound : |f' ξ| < ε / 2 := by
    have hsub_ne : (t + h) - t ≠ 0 := by linarith
    have hsub_eq : (t + h) - t = h := by ring
    rw [hξ_eq, hsub_eq, abs_div, abs_of_pos hh_pos, div_lt_iff₀ hh_pos]
    linarith
  rw [Real.dist_eq, sub_zero]
  rw [Real.dist_eq] at hf'_close
  have htri : |f' t| ≤ |f' ξ - f' t| + |f' ξ| := by
    have h1 : f' t = -(f' ξ - f' t) + f' ξ := by ring
    calc |f' t|
      _ = |-(f' ξ - f' t) + f' ξ| := congrArg abs h1
      _ ≤ |-(f' ξ - f' t)| + |f' ξ| := abs_add_le _ _
      _ = |f' ξ - f' t| + |f' ξ| := by rw [abs_neg]
  linarith

end Barbalat

/-! ### 2. Linear Reaction Networks and Strong Extinction (Theorem 1.3) -/

section LinearNetworkExtinction

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (G : ReactionNetwork σ)

/-- A reaction network `G = (V, E)` is **linear** (first-order) if every source complex consists
of a single species `Pi.single i 1` and every target complex is either `∅` (`0`) or a single
species `Pi.single j 1`. -/
@[expose] def ReactionNetwork.IsLinearReactionNetwork : Prop :=
  (∀ e ∈ G.E, ∃ i : σ, e.1 = Pi.single i 1) ∧
    (∀ e ∈ G.E, e.2 = 0 ∨ ∃ j : σ, e.2 = Pi.single j 1)

omit [Fintype σ] in
/-- Every linear reaction network has nonnegative integer complex coordinates
(`G.HasNatComplexes`). -/
theorem ReactionNetwork.IsLinearReactionNetwork.hasNatComplexes
    (hlin : G.IsLinearReactionNetwork) : G.HasNatComplexes := by
  intro y hy m
  obtain ⟨e, he, rfl | rfl⟩ := G.no_isolated y hy
  · obtain ⟨i, hi⟩ := hlin.1 e he
    rw [hi]
    by_cases hmi : m = i
    · subst hmi; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hmi]⟩
  · rcases hlin.2 e he with h0 | ⟨j, hj⟩
    · rw [h0]; exact ⟨0, by simp⟩
    · rw [hj]
      by_cases hmj : m = j
      · subst hmj; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hmj]⟩

/-- In a linear reaction network with nonnegative rates, total mass `∑ i, x_i` is non-increasing
along `G.massActionDrift k` on `ℝ_{≥0}^σ`. -/
theorem ReactionNetwork.IsLinearReactionNetwork.sum_massActionDrift_nonpos
    (hlin : G.IsLinearReactionNetwork) {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e)
    {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i : σ, G.massActionDrift k x i ≤ 0 := by
  simp only [ReactionNetwork.massActionDrift_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun e _ ↦ ?_
  rw [← Finset.mul_sum]
  obtain ⟨i, hi⟩ := hlin.1 e e.2
  have hpow_nn : 0 ≤ ReactionNetwork.complexPower x e.1.1 := by
    rw [hi, ReactionNetwork.complexPower_def]
    refine Finset.prod_nonneg fun m _ ↦ ?_
    by_cases hmi : m = i
    · subst hmi; simp [hx m]
    · simp [hmi]
  have hsum_le : ∑ m : σ, (e.1.2 m - e.1.1 m) ≤ 0 := by
    rw [Finset.sum_sub_distrib, hi, Finset.sum_pi_single']
    simp only [Finset.mem_univ, ↓reduceIte]
    rcases hlin.2 e e.2 with h0 | ⟨j, hj⟩
    · simp [h0]
    · rw [hj, Finset.sum_pi_single']
      simp
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk e) hpow_nn) hsum_le

/-- Global forward existence, uniqueness, positivity, and total-mass conservation bound
`∑ i, x_i(t) ≤ ∑ i, x₀_i` for linear reaction networks starting in `ℝ_{>0}^σ`. -/
theorem ReactionNetwork.IsLinearReactionNetwork.existsUnique_globalForward
    (hlin : G.IsLinearReactionNetwork) {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e)
    {x₀ : σ → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    ∃ x : ℝ → σ → ℝ,
      IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x ∧
      (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
      (∀ t ≥ 0, ∑ i : σ, x t i ≤ ∑ i : σ, x₀ i) ∧
      ∀ y : ℝ → σ → ℝ, IsGlobalForwardTrajectory (G.massActionDrift k) x₀ y →
        EqOn y x (Ici 0) := by
  let α : ℝ := ∑ i : σ, x₀ i
  let K : Set (σ → ℝ) := {z : σ → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i : σ, z i ≤ α}
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K := by
      have h1 : IsClosed (nonnegOrthant (σ := σ)) := by
        have heq : nonnegOrthant (σ := σ) = ⋂ i : σ, {z : σ → ℝ | 0 ≤ z i} := by
          ext z; simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_nonnegOrthant_iff]
        rw [heq]
        exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {z : σ → ℝ | ∑ i : σ, z i ≤ α} := by
        have hsum_cont : Continuous (fun z : σ → ℝ ↦ ∑ i : σ, z i) := by
          induction (Finset.univ : Finset σ) using Finset.induction_on with
          | empty => simp [continuous_const]
          | insert i s hi ih =>
            simp only [Finset.sum_insert hi]
            exact (continuous_apply i).add ih
        exact isClosed_le hsum_cont continuous_const
      exact h1.inter h2
    have hbdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : σ → ℝ)]
      refine ⟨max α 0, fun z hz ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right α 0)]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hz.1 i)]
      have hle : z i ≤ ∑ j : σ, z j :=
        Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)
      exact hle.trans (hz.2.trans (le_max_left α 0))
    exact hbdd.isCompact_closure.of_isClosed_subset hclosed subset_closure
  have hnat := hlin.hasNatComplexes
  have hv : ContDiffOn ℝ 1 (G.massActionDrift k) Set.univ := by
    have heq : G.massActionDrift k = (G.toMassActionNetwork hnat k).massActionDrift :=
      funext fun z ↦ (G.toMassActionNetwork_massActionDrift_eq_all hnat k z).symm
    rw [heq]
    exact ((G.toMassActionNetwork hnat k).contDiff_massActionDrift.of_le le_top).contDiffOn
  have hx₀K : x₀ ∈ K := ⟨fun i ↦ (hx₀ i).le, le_rfl⟩
  have htrap : ∀ (T : ℝ) (γ : ℝ → σ → ℝ), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ Set.univ ∧ HasDerivWithinAt γ (G.massActionDrift k (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hcont_t : ContinuousOn γ (Icc 0 t) :=
      fun s hs ↦ ((hγ s (hsub hs)).2.mono Icc_subset_Ici_self).continuousWithinAt
    have hderiv_t : ∀ s ∈ Ioo 0 t, HasDerivAt γ (G.massActionDrift k (γ s)) s :=
      fun s hs ↦ (hγ s (hsub (Ioo_subset_Icc_self hs))).2.hasDerivAt (Ici_mem_nhds hs.1)
    have hpos_t := G.posOrthant_invariant_Icc_of_hasNatComplexes hnat hk hcont_t hderiv_t
      (hγ0 ▸ hx₀)
    refine ⟨fun i ↦ (hpos_t t ⟨ht.1, le_rfl⟩ i).le, ?_⟩
    have hanti : AntitoneOn (fun s ↦ ∑ i : σ, γ s i) (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ ∑ i : σ, G.massActionDrift k (γ s) i) (convex_Icc 0 t) ?_ ?_ ?_
      · induction (Finset.univ : Finset σ) using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          exact ((continuous_apply i).comp_continuousOn hcont_t).add ih
      · intro s hs
        rw [interior_Icc] at hs
        let Lsum : (σ → ℝ) →L[ℝ] ℝ :=
          ∑ i : σ, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i
        have hLsum : (fun r ↦ ∑ i : σ, γ r i) = fun r ↦ Lsum (γ r) := by
          ext r; simp [Lsum]
        have hLsum_val : Lsum (G.massActionDrift k (γ s)) =
            ∑ i : σ, G.massActionDrift k (γ s) i := by
          simp [Lsum]
        rw [hLsum, ← hLsum_val]
        simpa [Function.comp_def] using
          (HasFDerivAt.comp s Lsum.hasFDerivAt (hderiv_t s hs)).hasDerivAt.hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact ReactionNetwork.IsLinearReactionNetwork.sum_massActionDrift_nonpos G hlin hk fun i ↦
          (hpos_t s (Ioo_subset_Icc_self hs) i).le
    have hle := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simpa [hγ0, α] using hle
  obtain ⟨x, hx0, hx_sol, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv (mem_univ x₀) hK_compact
      (subset_univ K) htrap
  have hx_traj : IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x :=
    ⟨hx0, fun t ht ↦ (hx_sol t ht).2.2.hasDerivWithinAt⟩
  have hx_pos : ∀ t ≥ 0, ∀ i, 0 < x t i :=
    isForwardInvariant_iff_forall_trajectory.mp
      (G.posOrthant_forwardInvariant_of_hasNatComplexes hnat hk) x hx_traj.2 (hx0 ▸ hx₀)
  refine ⟨x, hx_traj, hx_pos, fun t ht ↦ (hx_sol t ht).2.1.2, fun y hy ↦ ?_⟩
  exact huniq y hy.1 fun t ht ↦ ⟨mem_univ _, hy.2 t ht⟩

/-- Let `G = (V, E)` be a linear reaction network that is not weakly reversible. For any
positive rate constants `k` and any global forward trajectory `x(t)` starting in `ℝ_{>0}^σ`,
every species `X_i` (`Pi.single i 1 ∈ V`) not belonging to a terminal strongly connected
component of `G` satisfies `lim_{t → ∞} x_i(t) = 0`. -/
theorem ReactionNetwork.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory
    (hlin : G.IsLinearReactionNetwork) {k : G.E → ℝ} (hk : G.HasPosRates k)
    {x₀ : σ → ℝ} (hx₀ : ∀ i, 0 < x₀ i)
    {x : ℝ → σ → ℝ} (hx : IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x) :
    ∀ (i : σ) (hV : Pi.single i 1 ∈ G.V),
      ¬ G.IsTerminalSCC (G.toSCC ⟨Pi.single i 1, hV⟩) →
      Tendsto (fun t ↦ x t i) atTop (𝓝 0) := by
  classical
  obtain ⟨x', _, hx'_pos, hx'_sum, huniq⟩ :=
    hlin.existsUnique_globalForward G (fun e ↦ (hk e).le) hx₀
  have hx_eq : EqOn x x' (Ici 0) := huniq x hx
  have hx_pos : ∀ t ≥ 0, ∀ j, 0 < x t j := fun t ht j ↦ by
    rw [hx_eq ht]; exact hx'_pos t ht j
  have hx_sum_le : ∀ t ≥ 0, ∑ j : σ, x t j ≤ ∑ j : σ, x₀ j := fun t ht ↦ by
    simpa only [hx_eq ht] using hx'_sum t ht
  -- First, along the trajectory `x(t)`, every species `x_j(t)` is bounded in `[0, ∑ m, x₀ m]`
  -- and has bounded derivative on `(0, ∞)`, hence is uniformly continuous on `[0, ∞)`.
  let α : ℝ := ∑ j : σ, x₀ j
  have hx_bound : ∀ t ≥ 0, ∀ j : σ, 0 ≤ x t j ∧ x t j ≤ α := by
    intro t ht j
    refine ⟨(hx_pos t ht j).le, ?_⟩
    have hle : x t j ≤ ∑ m : σ, x t m :=
      Finset.single_le_sum (fun m _ ↦ (hx_pos t ht m).le) (Finset.mem_univ j)
    exact hle.trans (hx_sum_le t ht)
  let K_box : Set (σ → ℝ) := {z : σ → ℝ | ∀ j : σ, 0 ≤ z j ∧ z j ≤ α}
  have hK_compact : IsCompact K_box := by
    have hclosed : IsClosed K_box := by
      have heq : K_box = ⋂ j : σ, {z : σ → ℝ | 0 ≤ z j ∧ z j ≤ α} := by
        ext z; simp [K_box]
      rw [heq]
      exact isClosed_iInter fun j ↦
        (isClosed_le continuous_const (continuous_apply j)).inter
          (isClosed_le (continuous_apply j) continuous_const)
    have hbdd : Bornology.IsBounded K_box := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : σ → ℝ)]
      refine ⟨max α 0, fun z hz ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right α 0)]
      intro j
      rw [Real.norm_eq_abs, abs_of_nonneg (hz j).1]
      exact (hz j).2.trans (le_max_left α 0)
    exact hbdd.isCompact_closure.of_isClosed_subset hclosed subset_closure
  have hxK : ∀ t ≥ 0, x t ∈ K_box := fun t ht j ↦ hx_bound t ht j
  have hnat := hlin.hasNatComplexes
  have hdrift_cont : Continuous (G.massActionDrift k) := by
    have heq : G.massActionDrift k = (G.toMassActionNetwork hnat k).massActionDrift :=
      funext fun z ↦ (G.toMassActionNetwork_massActionDrift_eq_all hnat k z).symm
    rw [heq]
    exact (G.toMassActionNetwork hnat k).contDiff_massActionDrift.continuous
  obtain ⟨M_f, hM_f⟩ := (hK_compact.image hdrift_cont).isBounded.exists_norm_le
  let M' : ℝ := max M_f 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M_f 1)
  -- Every coordinate `t ↦ x t j` is `M'`-Lipschitz (hence uniformly continuous) on `[0, ∞)`.
  have hx_coord_uc : ∀ j : σ, UniformContinuousOn (fun t ↦ x t j) (Ici 0) := by
    intro j
    have hlip : ∀ s ≥ 0, ∀ t ≥ 0, dist (x t j) (x s j) ≤ M' * dist t s := by
      suffices hle : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |x b j - x a j| ≤ M' * (b - a) by
        intro s hs t ht
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total s t with hst | hts
        · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
          exact hle hs hst
        · rw [abs_sub_comm (x t j), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
          exact hle ht hts
      intro a b ha hab
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · simp
      have hcont_ab : ContinuousOn (fun u ↦ x u j) (Icc a b) :=
        (continuous_apply j).comp_continuousOn (hx.2.continuousOn.mono fun _ hr ↦ ha.trans hr.1)
      have hderiv_ab : ∀ r ∈ Ioo a b, HasDerivAt (fun u ↦ x u j) (G.massActionDrift k (x r) j) r :=
        fun r hr ↦ by
          simpa [Function.comp_def] using (HasFDerivAt.comp r
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j).hasFDerivAt
            (hx.hasDerivAt (ha.trans_lt hr.1))).hasDerivAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ x u j)
        (fun u ↦ G.massActionDrift k (x u) j) hab_lt hcont_ab hderiv_ab
      have hdiff_eq : x b j - x a j = G.massActionDrift k (x ξ) j * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab_lt.ne')]
      rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hab_lt)]
      have hnr1 := norm_le_pi_norm (G.massActionDrift k (x ξ)) j
      have hnr2 := hM_f (G.massActionDrift k (x ξ)) ⟨x ξ, hxK ξ (ha.trans hξ.1.le), rfl⟩
      rw [Real.norm_eq_abs] at hnr1
      exact mul_le_mul_of_nonneg_right (hnr1.trans (hnr2.trans (le_max_left M_f 1)))
        (sub_nonneg.mpr hab)
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / M', div_pos hε hM'_pos, fun t ht s hs hdist ↦ ?_⟩
    calc dist (x t j) (x s j)
      _ ≤ M' * dist t s := hlip s hs t ht
      _ < M' * (ε / M') := mul_lt_mul_of_pos_left hdist hM'_pos
      _ = ε := mul_div_cancel₀ ε hM'_pos.ne'
  -- Helper for `∑ j ∈ S, Pi.single a (1 : ℝ) j`.
  have hsum_single : ∀ (S : Finset σ) (a : σ),
      ∑ j ∈ S, (Pi.single a (1 : ℝ)) j = if a ∈ S then 1 else 0 := by
    intro S a
    simp only [Pi.single_apply, Finset.sum_ite_eq']
  -- Define the subset `N : Finset σ` of species `j` with `Pi.single j 1 ∈ G.V` in non-terminal
  -- SCCs.
  let N : Finset σ := Finset.univ.filter fun j : σ ↦
    ∃ hV : Pi.single j 1 ∈ G.V, ¬ G.IsTerminalSCC (G.toSCC ⟨Pi.single j 1, hV⟩)
  have hmem_N_iff : ∀ j : σ, j ∈ N ↔
      ∃ hV : Pi.single j 1 ∈ G.V, ¬ G.IsTerminalSCC (G.toSCC ⟨Pi.single j 1, hV⟩) := by
    intro j; simp [N]
  -- Step 1: Total mass in `N`, `V_all(z) := ∑ j ∈ N, z j`, satisfies `V_all(x t) → C` as `t → ∞`.
  have hV_all_deriv : ∀ z : σ → ℝ,
      lieDeriv (G.massActionDrift k) (fun y ↦ ∑ j ∈ N, y j) z =
        ∑ e : G.E, k e * ReactionNetwork.complexPower z e.1.1 *
          ((∑ j ∈ N, e.1.2 j) - ∑ j ∈ N, e.1.1 j) := by
    intro z
    have hlin_eq : (fun y : σ → ℝ ↦ ∑ j ∈ N, y j) =
        fun y ↦ ∑ j : σ, (if j ∈ N then (1 : ℝ) else 0) * y j := by
      ext y; simp [Finset.sum_ite_mem]
    rw [hlin_eq, lieDeriv_linear]
    simp only [ReactionNetwork.massActionDrift_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hV_all_nonpos : ∀ z : σ → ℝ, (∀ j, 0 ≤ z j) →
      lieDeriv (G.massActionDrift k) (fun y ↦ ∑ j ∈ N, y j) z ≤ 0 := by
    intro z hz
    rw [hV_all_deriv]
    refine Finset.sum_nonpos fun e _ ↦ ?_
    obtain ⟨a, ha⟩ := hlin.1 e e.2
    have hpow_nn : 0 ≤ ReactionNetwork.complexPower z e.1.1 := by
      rw [ha, ReactionNetwork.complexPower_def]
      refine Finset.prod_nonneg fun m _ ↦ ?_
      by_cases hma : m = a
      · subst hma; simp [hz m]
      · simp [hma]
    have hdiff_le : (∑ j ∈ N, e.1.2 j) - ∑ j ∈ N, e.1.1 j ≤ 0 := by
      by_cases haN : a ∈ N
      · have hsrc1 : ∑ j ∈ N, e.1.1 j = 1 := by
          rw [ha, hsum_single]; simp [haN]
        have htgt_le : ∑ j ∈ N, e.1.2 j ≤ 1 := by
          rcases hlin.2 e e.2 with h0 | ⟨b, hb⟩
          · simp [h0]
          · rw [hb, hsum_single]; split_ifs <;> norm_num
        linarith
      · have hsrc0 : ∑ j ∈ N, e.1.1 j = 0 := by
          rw [ha, hsum_single]; simp [haN]
        have htgt0 : ∑ j ∈ N, e.1.2 j = 0 := by
          rcases hlin.2 e e.2 with h0 | ⟨b, hb⟩
          · simp [h0]
          · rw [hb, hsum_single]
            by_cases hbN : b ∈ N
            · exfalso
              obtain ⟨hbV, hb_not_term⟩ := (hmem_N_iff b).mp hbN
              have haV : Pi.single a 1 ∈ G.V := ha ▸ G.source_mem e.1 e.2
              have ha_term : G.IsTerminalSCC (G.toSCC ⟨Pi.single a 1, haV⟩) := by
                by_contra hnot
                exact haN ((hmem_N_iff a).mpr ⟨haV, hnot⟩)
              have hadj : G.toDigraph.Adj ⟨Pi.single a 1, haV⟩ ⟨Pi.single b 1, hbV⟩ := by
                rw [ReactionNetwork.toDigraph_adj_iff]
                dsimp only
                rw [← ha, ← hb]
                exact e.2
              have hb_in : (⟨Pi.single b 1, hbV⟩ : G.V) ∈
                  (G.toSCC ⟨Pi.single a 1, haV⟩).carrier :=
                (Digraph.SCC.isSink_iff_forall_adj.mp ha_term) _ rfl _ hadj
              have hscc_eq : G.toSCC ⟨Pi.single b 1, hbV⟩ = G.toSCC ⟨Pi.single a 1, haV⟩ := hb_in
              exact hb_not_term (hscc_eq ▸ ha_term)
            · simp [hbN]
        linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk e).le hpow_nn) hdiff_le
  have hV_all_contDiff : ContDiff ℝ 1 (fun y : σ → ℝ ↦ ∑ j ∈ N, y j) := by
    let L : (σ → ℝ) →L[ℝ] ℝ :=
      ∑ j ∈ N, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j
    have hL : (fun y : σ → ℝ ↦ ∑ j ∈ N, y j) = L := by
      ext y; simp [L]
    rw [hL]
    exact L.contDiff
  have hV_all_anti : AntitoneOn (fun t ↦ ∑ j ∈ N, x t j) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ lieDeriv (G.massActionDrift k) (fun y ↦ ∑ j ∈ N, y j) (x t))
      (convex_Ici 0) ?_ ?_ ?_
    · exact hV_all_contDiff.continuous.comp_continuousOn hx.2.continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      exact (hasDerivAt_comp_trajectory (hV_all_contDiff.differentiable one_ne_zero (x t))
        (hx.hasDerivAt ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact hV_all_nonpos (x t) fun j ↦ (hx_pos t ht.le j).le
  have hV_all_bddBelow : BddBelow ((fun t ↦ ∑ j ∈ N, x t j) '' Ici 0) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact Finset.sum_nonneg fun j _ ↦ (hx_pos t ht j).le⟩
  have hV_all_lim : ∃ C : ℝ, Tendsto (fun t ↦ ∑ j ∈ N, x t j) atTop (𝓝 C) := by
    have hne : ((fun t ↦ ∑ j ∈ N, x t j) '' Ici 0).Nonempty := ⟨_, ⟨0, le_rfl, rfl⟩⟩
    refine ⟨sInf ((fun t ↦ ∑ j ∈ N, x t j) '' Ici 0),
      tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        ha.trans_le (csInf_le hV_all_bddBelow ⟨t, ht, rfl⟩)
    · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
      exact (eventually_ge_atTop t₁).mono fun t ht ↦
        (hV_all_anti ht₁ (ht₁.trans ht) ht).trans_lt hlt
  obtain ⟨C, hC⟩ := hV_all_lim
  -- Step 2: Prove by induction on `n : ℕ` that every species `i ∈ N` that can reach an essential
  -- vertex of `G.toDigraph` in `≤ n` directed edges satisfies
  -- `Tendsto (fun t ↦ x t i) atTop (𝓝 0)`.
  let ReachesEssentialIn : ℕ → σ → Prop := fun n i ↦
    ∃ hV : Pi.single i 1 ∈ G.V,
      ∃ (m : ℕ) (f : Fin (m + 1) → G.V),
        m ≤ n ∧ f 0 = ⟨Pi.single i 1, hV⟩ ∧
        G.toDigraph.IsEssential (f (Fin.last m)) ∧
        ∀ r : Fin m, G.toDigraph.Adj (f r.castSucc) (f r.succ)
  have hlayer_ind : ∀ n : ℕ, ∀ i ∈ N, ReachesEssentialIn n i →
      Tendsto (fun t ↦ x t i) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero =>
      intro i hiN ⟨hV, m, f, hm0, hf0, hf_ess, _⟩
      have hm_eq : m = 0 := Nat.le_zero.mp hm0
      subst hm_eq
      simp only [Fin.last_zero] at hf_ess
      rw [hf0] at hf_ess
      obtain ⟨_, hnot_term⟩ := (hmem_N_iff i).mp hiN
      exact absurd ((G.toDigraph.isEssential_iff_isSink_toSCC ⟨Pi.single i 1, hV⟩).mp hf_ess)
        hnot_term
    | succ n ih =>
      -- Let `S_prev : Finset σ` be the subset of `N` reaching an essential vertex in `≤ n` steps.
      let S_prev : Finset σ := N.filter fun j ↦ ReachesEssentialIn n j
      have hS_prev_sub : S_prev ⊆ N := Finset.filter_subset _ _
      have hS_prev_lim : ∀ j ∈ S_prev, Tendsto (fun t ↦ x t j) atTop (𝓝 0) := by
        intro j hj
        obtain ⟨hjN, hj_reach⟩ := Finset.mem_filter.mp hj
        exact ih j hjN hj_reach
      let R : Finset σ := N \ S_prev
      -- `∑ j ∈ R, x t j = (∑ j ∈ N, x t j) - ∑ j ∈ S_prev, x t j → C - 0 = C`.
      have hVR_lim : Tendsto (fun t ↦ ∑ j ∈ R, x t j) atTop (𝓝 C) := by
        have heq : (fun t ↦ ∑ j ∈ R, x t j) =
            fun t ↦ (∑ j ∈ N, x t j) - ∑ j ∈ S_prev, x t j := by
          ext t
          rw [eq_sub_iff_add_eq, Finset.sum_sdiff hS_prev_sub]
        rw [heq]
        have htend_sum : ∀ T : Finset σ, (∀ j ∈ T, Tendsto (fun t ↦ x t j) atTop (𝓝 0)) →
            Tendsto (fun t ↦ ∑ j ∈ T, x t j) atTop (𝓝 0) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ihs =>
            intro hT
            simp only [Finset.sum_insert ha]
            simpa using (hT a (Finset.mem_insert_self a s)).add
              (ihs fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))
        simpa using hC.sub (htend_sum S_prev hS_prev_lim)
      -- Differentiate `V_R(x t) = ∑ j ∈ R, x t j` and apply `barbalat_lemma`.
      let VR : (σ → ℝ) → ℝ := fun y ↦ ∑ j ∈ R, y j
      let dVR : ℝ → ℝ := fun t ↦ lieDeriv (G.massActionDrift k) VR (x t)
      have hdVR_formula : ∀ z : σ → ℝ,
          lieDeriv (G.massActionDrift k) VR z =
            (∑ e : G.E, k e * ReactionNetwork.complexPower z e.1.1 *
              ((∑ j ∈ R, e.1.2 j) - ∑ j ∈ R, e.1.1 j)) := by
        intro z
        have hlin_eq : VR = fun y ↦ ∑ j : σ, (if j ∈ R then (1 : ℝ) else 0) * y j := by
          ext y; simp [VR, Finset.sum_ite_mem]
        rw [hlin_eq, lieDeriv_linear]
        simp only [ReactionNetwork.massActionDrift_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      -- Every reaction `e` has `complexPower z e.1.1 = z a` where `e.1.1 = Pi.single a 1`, so
      -- `dVR t` is a linear combination of `x t a` (`a : σ`), hence uniformly continuous on
      -- `[0, ∞)`!
      have hdVR_lin_x : ∀ z : σ → ℝ,
          lieDeriv (G.massActionDrift k) VR z =
            ∑ e : G.E, k e * z (hlin.1 e e.2).choose *
              ((∑ j ∈ R, e.1.2 j) - ∑ j ∈ R, e.1.1 j) := by
        intro z
        rw [hdVR_formula]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have ha : e.1.1 = Pi.single (hlin.1 e e.2).choose 1 := (hlin.1 e e.2).choose_spec
        have hpow : ReactionNetwork.complexPower z e.1.1 = z (hlin.1 e e.2).choose := by
          conv_lhs => rw [ha]
          rw [ReactionNetwork.complexPower_def, Finset.prod_eq_single (hlin.1 e e.2).choose]
          · simp
          · intro b _ hb; simp [hb]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hpow]
      have hdVR_uc : UniformContinuousOn dVR (Ici 0) := by
        have heq : dVR = fun t ↦ ∑ e : G.E,
            (k e * ((∑ j ∈ R, e.1.2 j) - ∑ j ∈ R, e.1.1 j)) * x t (hlin.1 e e.2).choose := by
          ext t
          change lieDeriv (G.massActionDrift k) VR (x t) = _
          rw [hdVR_lin_x]
          refine Finset.sum_congr rfl fun e _ ↦ by ring
        rw [heq]
        have huc_const : UniformContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) := by
          rw [Metric.uniformContinuousOn_iff]
          intro ε hε
          exact ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simpa using hε⟩
        have huc_smul : ∀ (c : ℝ) (j : σ),
            UniformContinuousOn (fun t ↦ c * x t j) (Ici 0) := by
          intro c j
          by_cases hc : c = 0
          · subst hc; simpa using huc_const
          · rw [Metric.uniformContinuousOn_iff]
            intro ε hε
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hx_coord_uc j)
              (ε / |c|) (div_pos hε (abs_pos.mpr hc))
            refine ⟨δ, hδ_pos, fun t ht s hs hdist ↦ ?_⟩
            rw [Real.dist_eq, ← mul_sub, abs_mul]
            calc |c| * |x t j - x s j|
              _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hδ t ht s hs hdist) (abs_pos.mpr hc)
              _ = ε := mul_div_cancel₀ ε (abs_ne_zero.mpr hc)
        have huc_add : ∀ {f g : ℝ → ℝ},
            UniformContinuousOn f (Ici 0) → UniformContinuousOn g (Ici 0) →
            UniformContinuousOn (fun t ↦ f t + g t) (Ici 0) := by
          intro f g hf hg
          rw [Metric.uniformContinuousOn_iff] at hf hg ⊢
          intro ε hε
          obtain ⟨δ₁, hδ₁, hf'⟩ := hf (ε / 2) (half_pos hε)
          obtain ⟨δ₂, hδ₂, hg'⟩ := hg (ε / 2) (half_pos hε)
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht s hs hdist ↦ ?_⟩
          have h1 := hf' t ht s hs (lt_of_lt_of_le hdist (min_le_left _ _))
          have h2 := hg' t ht s hs (lt_of_lt_of_le hdist (min_le_right _ _))
          rw [Real.dist_eq] at h1 h2 ⊢
          have htri : |(f t + g t) - (f s + g s)| ≤ |f t - f s| + |g t - g s| := by
            simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
              abs_add_le (f t - f s) (g t - g s)
          linarith
        induction (Finset.univ : Finset G.E) using Finset.induction_on with
        | empty => simpa using huc_const
        | insert e s he ihs =>
          have hfun : (fun t ↦ ∑ e' ∈ insert e s,
              (k e' * ((∑ j ∈ R, e'.1.2 j) - ∑ j ∈ R, e'.1.1 j)) *
                x t (hlin.1 e' e'.2).choose) =
              fun t ↦
                (k e * ((∑ j ∈ R, e.1.2 j) - ∑ j ∈ R, e.1.1 j)) *
                  x t (hlin.1 e e.2).choose +
                ∑ e' ∈ s, (k e' * ((∑ j ∈ R, e'.1.2 j) - ∑ j ∈ R, e'.1.1 j)) *
                  x t (hlin.1 e' e'.2).choose :=
            funext fun t ↦ Finset.sum_insert he
          rw [hfun]
          exact huc_add (huc_smul _ _) ihs
      have hVR_contDiff : ContDiff ℝ 1 VR := by
        let L : (σ → ℝ) →L[ℝ] ℝ :=
          ∑ j ∈ R, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j
        have hL : VR = L := by
          ext y; simp [VR, L]
        rw [hL]
        exact L.contDiff
      have hdVR_shift_lim : Tendsto (fun t : ℝ ↦ dVR (t + 1)) atTop (𝓝 0) := by
        refine barbalat_lemma (fun t ht ↦ ?_)
          (hVR_lim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
          (hdVR_uc.comp ((uniformContinuous_id.add_const (1 : ℝ)).uniformContinuousOn)
            (fun _ (ht0 : 0 ≤ _) ↦ show 0 ≤ _ + (1 : ℝ) by linarith))
        have hshift : HasDerivAt (fun s : ℝ ↦ x (s + 1)) (G.massActionDrift k (x (t + 1))) t := by
          simpa [Function.comp_def] using
            (HasFDerivAt.comp t (hx.hasDerivAt (by linarith))
              ((hasDerivAt_id' t).add_const (1 : ℝ))).hasDerivAt
        simpa [dVR, VR, lieDeriv_def, Function.comp_def] using
          (HasFDerivAt.comp t
            ((hVR_contDiff.differentiable one_ne_zero (x (t + 1))).hasFDerivAt) hshift).hasDerivAt
      have hdVR_lim : Tendsto dVR atTop (𝓝 0) := by
        have h1 := hdVR_shift_lim.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
        simpa [Function.comp_def] using h1
      -- Split `dVR t` into outflow from `R` (`≤ 0`) plus inflow from `S_prev` (`→ 0`).
      let outflow : ℝ → ℝ := fun t ↦
        ∑ e : G.E, if (hlin.1 e e.2).choose ∈ R ∧ ∑ j ∈ R, e.1.2 j = 0 then
          k e * x t (hlin.1 e e.2).choose else 0
      let inflow : ℝ → ℝ := fun t ↦
        ∑ e : G.E, if (hlin.1 e e.2).choose ∉ R ∧ ∑ j ∈ R, e.1.2 j = 1 then
          k e * x t (hlin.1 e e.2).choose else 0
      have hdVR_split : ∀ t ≥ 0, dVR t = inflow t - outflow t := by
        intro t _
        rw [show dVR t = lieDeriv (G.massActionDrift k) VR (x t) from rfl, hdVR_lin_x]
        dsimp [inflow, outflow]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        set a := (hlin.1 e e.2).choose
        have ha : e.1.1 = Pi.single a 1 := (hlin.1 e e.2).choose_spec
        have hsrc_sum : ∑ j ∈ R, e.1.1 j = if a ∈ R then 1 else 0 := by
          rw [ha, hsum_single]
        have htgt_cases : ∑ j ∈ R, e.1.2 j = 0 ∨ ∑ j ∈ R, e.1.2 j = 1 := by
          rcases hlin.2 e e.2 with h0 | ⟨b, hb⟩
          · left; simp [h0]
          · rw [hb, hsum_single]; by_cases hbR : b ∈ R <;> simp [hbR]
        rcases htgt_cases with ht0 | ht1
        · by_cases haR : a ∈ R <;> simp [haR, ht0, hsrc_sum]
        · by_cases haR : a ∈ R <;> simp [haR, ht1, hsrc_sum]
      -- For any edge `e` with `a ∉ R` and `∑ j ∈ R, e.1.2 j = 1`, `a` must lie in `S_prev`!
      have hinflow_mem : ∀ e : G.E, (hlin.1 e e.2).choose ∉ R →
          ∑ j ∈ R, e.1.2 j = 1 → (hlin.1 e e.2).choose ∈ S_prev := by
        intro e ha_notR htgt1
        set a := (hlin.1 e e.2).choose
        have ha : e.1.1 = Pi.single a 1 := (hlin.1 e e.2).choose_spec
        rcases hlin.2 e e.2 with h0 | ⟨b, hb⟩
        · exfalso; simp [h0] at htgt1
        · have hbR : b ∈ R := by
            by_contra hb_notR
            rw [hb, hsum_single] at htgt1
            split_ifs at htgt1
            norm_num at htgt1
          have hbN : b ∈ N := (Finset.mem_sdiff.mp hbR).1
          obtain ⟨hbV, hb_not_term⟩ := (hmem_N_iff b).mp hbN
          have haV : Pi.single a 1 ∈ G.V := ha ▸ G.source_mem e.1 e.2
          have hadj : G.toDigraph.Adj ⟨Pi.single a 1, haV⟩ ⟨Pi.single b 1, hbV⟩ := by
            rw [ReactionNetwork.toDigraph_adj_iff]
            dsimp only
            rw [← ha, ← hb]
            exact e.2
          have haN : a ∈ N := by
            refine (hmem_N_iff a).mpr ⟨haV, fun ha_term ↦ ?_⟩
            have hb_in : (⟨Pi.single b 1, hbV⟩ : G.V) ∈
                (G.toSCC ⟨Pi.single a 1, haV⟩).carrier :=
              (Digraph.SCC.isSink_iff_forall_adj.mp ha_term) _ rfl _ hadj
            have hscc_eq : G.toSCC ⟨Pi.single b 1, hbV⟩ = G.toSCC ⟨Pi.single a 1, haV⟩ := hb_in
            exact hb_not_term (hscc_eq ▸ ha_term)
          by_contra ha_not_S
          exact ha_notR (Finset.mem_sdiff.mpr ⟨haN, ha_not_S⟩)
      have hinflow_lim : Tendsto inflow atTop (𝓝 0) := by
        have htend_edge : ∀ T : Finset G.E,
            Tendsto (fun t ↦ ∑ e ∈ T,
              (if (hlin.1 e e.2).choose ∉ R ∧ ∑ j ∈ R, e.1.2 j = 1 then
                k e * x t (hlin.1 e e.2).choose else 0)) atTop (𝓝 0) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert e s he ihs =>
            have hfun : (fun t ↦ ∑ e' ∈ insert e s,
                (if (hlin.1 e' e'.2).choose ∉ R ∧ ∑ j ∈ R, e'.1.2 j = 1 then
                  k e' * x t (hlin.1 e' e'.2).choose else 0)) =
                fun t ↦
                  (if (hlin.1 e e.2).choose ∉ R ∧ ∑ j ∈ R, e.1.2 j = 1 then
                    k e * x t (hlin.1 e e.2).choose else 0) +
                  ∑ e' ∈ s,
                    (if (hlin.1 e' e'.2).choose ∉ R ∧ ∑ j ∈ R, e'.1.2 j = 1 then
                      k e' * x t (hlin.1 e' e'.2).choose else 0) :=
              funext fun t ↦ Finset.sum_insert he
            have hterm : Tendsto (fun t ↦
                (if (hlin.1 e e.2).choose ∉ R ∧ ∑ j ∈ R, e.1.2 j = 1 then
                  k e * x t (hlin.1 e e.2).choose else 0)) atTop (𝓝 0) := by
              split_ifs with hcond
              · simpa using (tendsto_const_nhds (x := k e)).mul
                  (hS_prev_lim _ (hinflow_mem e hcond.1 hcond.2))
              · exact tendsto_const_nhds
            rw [hfun]
            simpa using hterm.add ihs
        exact htend_edge Finset.univ
      have houtflow_lim : Tendsto outflow atTop (𝓝 0) := by
        have hev : ∀ᶠ t in atTop, outflow t = inflow t - dVR t :=
          (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by linarith [hdVR_split t ht]
        simpa using (hinflow_lim.sub hdVR_lim).congr' (hev.mono fun _ h ↦ h.symm)
      -- Now take any `i ∈ N` with `ReachesEssentialIn (n + 1) i`.
      intro i hiN ⟨hV, m, f, hm_le, hf0, hf_ess, hadj⟩
      by_cases hi_prev : ReachesEssentialIn n i
      · exact ih i hiN hi_prev
      have hiR : i ∈ R :=
        Finset.mem_sdiff.mpr ⟨hiN, fun hmem ↦ hi_prev (Finset.mem_filter.mp hmem).2⟩
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        exact hi_prev ⟨hV, 0, f, Nat.zero_le n, hf0, hf_ess, hadj⟩
      let idx0 : Fin m := ⟨0, hm_pos⟩
      have hadj0 : G.toDigraph.Adj (f idx0.castSucc) (f idx0.succ) := hadj idx0
      have hf0_eq : f idx0.castSucc = ⟨Pi.single i 1, hV⟩ := hf0
      rw [hf0_eq, ReactionNetwork.toDigraph_adj_iff] at hadj0
      let e₀ : G.E := ⟨(Pi.single i 1, (f idx0.succ).1), hadj0⟩
      have he₀_src : (hlin.1 e₀ e₀.2).choose = i := by
        have h1 : (Pi.single (hlin.1 e₀ e₀.2).choose (1 : ℝ) : σ → ℝ) = Pi.single i 1 :=
          (hlin.1 e₀ e₀.2).choose_spec.symm
        by_contra hne
        have hval := congrFun h1 i
        simp [Ne.symm hne] at hval
      -- Show `f idx0.succ` does not lie in `R` (either essential, or reaches essential in `≤ n`).
      have htgt_sum0 : ∑ j ∈ R, e₀.1.2 j = 0 := by
        rcases hlin.2 e₀ e₀.2 with h0 | ⟨b, hb⟩
        · simp [h0]
        · rw [hb, hsum_single]
          have hb_notR : b ∉ R := by
            intro hbR
            have hbN : b ∈ N := (Finset.mem_sdiff.mp hbR).1
            have hb_not_prev : ¬ ReachesEssentialIn n b := fun hr ↦
              (Finset.mem_sdiff.mp hbR).2 (Finset.mem_filter.mpr ⟨hbN, hr⟩)
            obtain ⟨hbV, _⟩ := (hmem_N_iff b).mp hbN
            have hf1_eq : f idx0.succ = ⟨Pi.single b 1, hbV⟩ := Subtype.ext hb
            refine hb_not_prev ⟨hbV, m - 1, fun r ↦ f ⟨r.1 + 1, by omega⟩, by omega, ?_, ?_, ?_⟩
            · convert hf1_eq using 2; ext; simp [idx0]
            · convert hf_ess using 2; ext; simp; omega
            · intro r
              convert hadj ⟨r.1 + 1, by omega⟩ using 2 <;> ext <;> simp
          simp [hb_notR]
      -- Squeeze `0 ≤ k e₀ * x t i ≤ outflow t → 0`.
      have hterm_le : ∀ t ≥ 0, 0 ≤ k e₀ * x t i ∧ k e₀ * x t i ≤ outflow t := by
        intro t ht
        refine ⟨mul_nonneg (hk e₀).le (hx_pos t ht i).le, ?_⟩
        have hsingle : (if (hlin.1 e₀ e₀.2).choose ∈ R ∧ ∑ j ∈ R, e₀.1.2 j = 0 then
            k e₀ * x t (hlin.1 e₀ e₀.2).choose else 0) ≤ outflow t :=
          Finset.single_le_sum (f := fun e : G.E ↦
              if (hlin.1 e e.2).choose ∈ R ∧ ∑ j ∈ R, e.1.2 j = 0 then
                k e * x t (hlin.1 e e.2).choose else 0)
            (fun e _ ↦ by
              split_ifs
              · exact mul_nonneg (hk e).le (hx_pos t ht _).le
              · exact le_rfl)
            (Finset.mem_univ e₀)
        simpa [he₀_src, hiR, htgt_sum0] using hsingle
      have hprod_lim : Tendsto (fun t ↦ k e₀ * x t i) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds houtflow_lim
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hterm_le t ht).1)
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hterm_le t ht).2)
      have hcancel := (tendsto_const_nhds (x := (k e₀)⁻¹)).mul hprod_lim
      simpa [(hk e₀).ne'] using hcancel
  intro i hV hnot_term
  have hiN : i ∈ N := (hmem_N_iff i).mpr ⟨hV, hnot_term⟩
  -- Every vertex `u : G.V` reaches some essential vertex `w : G.V` (`Digraph.exists_isSink_le`).
  obtain ⟨S, hS_sink, huS⟩ := G.toDigraph.exists_isSink_le (G.toSCC ⟨Pi.single i 1, hV⟩)
  obtain ⟨w, hwS⟩ := S.carrier_nonempty
  have hreach : ReflTransGen G.toDigraph.Adj ⟨Pi.single i 1, hV⟩ w :=
    Digraph.toSCC_le_iff.mp (hwS ▸ huS)
  have hw_ess : G.toDigraph.IsEssential w :=
    (G.toDigraph.isEssential_iff_isSink_toSCC w).mpr (hwS ▸ hS_sink)
  -- Convert `ReflTransGen` into a finite chain `f : Fin (m + 1) → G.V`.
  have hchain : ∀ {a b : G.V}, ReflTransGen G.toDigraph.Adj a b →
      ∃ (m : ℕ) (f : Fin (m + 1) → G.V),
        f 0 = a ∧ f (Fin.last m) = b ∧ ∀ r : Fin m, G.toDigraph.Adj (f r.castSucc) (f r.succ) := by
    intro a b hab
    induction hab with
    | refl =>
      exact ⟨0, fun _ ↦ a, rfl, rfl, fun r ↦ Fin.elim0 r⟩
    | @tail y z _ hyz ih =>
      obtain ⟨m, f, hf0, hflast, hadj⟩ := ih
      refine ⟨m + 1, Fin.snoc f z, ?_, by simp [Fin.snoc_last], fun r ↦ ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hf0]
      · refine Fin.lastCases ?_ ?_ r
        · rw [Fin.snoc_castSucc, hflast, Fin.succ_last, Fin.snoc_last]
          exact hyz
        · intro r'
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hadj r'
  obtain ⟨m, f, hf0, hflast, hadj⟩ := hchain hreach
  exact hlayer_ind m i hiN ⟨hV, m, f, le_rfl, hf0, hflast ▸ hw_ess, hadj⟩

/-- If `G` is a linear reaction network that is not weakly reversible, then for any positive
rate constants `k`, `(G, k)` exhibits strong extinction in every species `i : σ` with
`Pi.single i 1 ∈ G.V` outside a terminal strongly connected component of `G`. -/
theorem ReactionNetwork.exhibitsStrongExtinctionIn_of_linear_of_not_weaklyReversible
    (hlin : G.IsLinearReactionNetwork) {k : G.E → ℝ} (hk : G.HasPosRates k)
    (i : σ) (hV : Pi.single i 1 ∈ G.V)
    (hnot_term : ¬ G.IsTerminalSCC (G.toSCC ⟨Pi.single i 1, hV⟩)) :
    G.ExhibitsStrongExtinctionIn k i := by
  let x₀ : σ → ℝ := fun _ ↦ 1
  have hx₀ : ∀ j, 0 < x₀ j := fun _ ↦ zero_lt_one
  obtain ⟨x, hx_traj, hx_pos, _, _⟩ :=
    hlin.existsUnique_globalForward G (fun e ↦ (hk e).le) hx₀
  exact G.exhibitsStrongExtinctionIn_iff.mpr
    ⟨x₀, hx₀, x, hx_traj, hx_pos,
      G.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory
        hlin hk hx₀ hx_traj i hV hnot_term⟩

/-- Existential-trajectory form of Theorem 1.3: for any linear reaction network `G`, any
positive rate vector `k`, and any initial condition `x₀ ∈ ℝ_{>0}^σ`, the unique global forward
trajectory `x(t)` starting at `x₀` remains in `ℝ_{>0}^σ` for all `t ≥ 0` and exhibits strong
extinction `lim_{t → ∞} x_i(t) = 0` in every species `X_i` (`Pi.single i 1 ∈ G.V`) not
belonging to a terminal strongly connected component of `G`. -/
theorem ReactionNetwork.exists_globalForward_strong_extinction_of_linear
    (hlin : G.IsLinearReactionNetwork) {k : G.E → ℝ} (hk : G.HasPosRates k)
    {x₀ : σ → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    ∃ x : ℝ → σ → ℝ,
      IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x ∧
      (∀ t ≥ 0, ∀ j, 0 < x t j) ∧
      (∀ (i : σ) (hV : Pi.single i 1 ∈ G.V),
        ¬ G.IsTerminalSCC (G.toSCC ⟨Pi.single i 1, hV⟩) →
        Tendsto (fun t ↦ x t i) atTop (𝓝 0)) := by
  obtain ⟨x, hx_traj, hx_pos, _, _⟩ :=
    hlin.existsUnique_globalForward G (fun e ↦ (hk e).le) hx₀
  exact ⟨x, hx_traj, hx_pos,
    G.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory hlin hk hx₀ hx_traj⟩

/-- Every linear reaction network `G` that is not weakly reversible exhibits strong extinction for
every positive rate vector `k`. -/
theorem ReactionNetwork.exhibitsStrongExtinction_of_linear_of_not_weaklyReversible
    (hlin : G.IsLinearReactionNetwork) (hnwr : ¬ G.IsWeaklyReversible)
    {k : G.E → ℝ} (hk : G.HasPosRates k) :
    G.ExhibitsStrongExtinction k := by
  rw [ReactionNetwork.isWeaklyReversible_iff_forall_isTerminalSCC] at hnwr
  push Not at hnwr
  obtain ⟨SC, hnot_term⟩ := hnwr
  obtain ⟨u, huSC⟩ := SC.carrier_nonempty
  have hscc_u : G.toSCC u = SC := huSC
  obtain ⟨e, he, hsrc | htgt⟩ := G.no_isolated u.1 u.2
  · obtain ⟨i, hi⟩ := hlin.1 e he
    have hV : Pi.single i 1 ∈ G.V := hi ▸ hsrc ▸ u.2
    have hu_eq : (⟨Pi.single i 1, hV⟩ : G.V) = u := Subtype.ext (hi.symm.trans hsrc)
    have hnot_i : ¬ G.IsTerminalSCC (G.toSCC ⟨Pi.single i 1, hV⟩) := by
      rw [hu_eq, hscc_u]; exact hnot_term
    exact G.exhibitsStrongExtinction_iff.mpr
      ⟨i, G.exhibitsStrongExtinctionIn_of_linear_of_not_weaklyReversible hlin hk i hV hnot_i⟩
  · rcases hlin.2 e he with h0 | ⟨j, hj⟩
    · -- `u.1 = 0` cannot have any outgoing edges because every source in `G.E` is
      -- `Pi.single i 1 ≠ 0`, contradicting `¬ G.IsTerminalSCC SC`!
      have hno_out : ∀ w : G.V, ¬ G.toDigraph.Adj u w := by
        intro w huw
        obtain ⟨i, hi⟩ := hlin.1 _ huw
        have h0_eq : (0 : σ → ℝ) = Pi.single i 1 := by
          calc (0 : σ → ℝ) = e.2 := h0.symm
            _ = u.1 := htgt
            _ = Pi.single i 1 := hi
        exact absurd (congrFun h0_eq i) (by simp)
      exfalso
      apply hnot_term
      rw [ReactionNetwork.isTerminalSCC_def, Digraph.SCC.isSink_iff_forall_adj]
      intro v hv w hvw
      exfalso
      have huv : ReflTransGen G.toDigraph.Adj u v :=
        (Digraph.toSCC_eq_iff.mp (hv.trans huSC.symm)).2
      induction huv using ReflTransGen.head_induction_on with
      | refl => exact hno_out w hvw
      | head hub _ => exact hno_out _ hub
    · have hV : Pi.single j 1 ∈ G.V := hj ▸ htgt ▸ u.2
      have hu_eq : (⟨Pi.single j 1, hV⟩ : G.V) = u := Subtype.ext (hj.symm.trans htgt)
      have hnot_j : ¬ G.IsTerminalSCC (G.toSCC ⟨Pi.single j 1, hV⟩) := by
        rw [hu_eq, hscc_u]; exact hnot_term
      exact G.exhibitsStrongExtinction_iff.mpr
        ⟨j, G.exhibitsStrongExtinctionIn_of_linear_of_not_weaklyReversible hlin hk j hV hnot_j⟩

/-- Non-degenerate joint-hypothesis witness for Theorem 1.3: the two-species linear cascade
`X₀ → X₁ → ∅` on `Fin 2` is linear, not weakly reversible, satisfies `HasPosRates (fun _ ↦ 1)`,
exhibits strong extinction in both species `0` and `1`, and along any global forward trajectory
starting at `![1, 1]` satisfies `x(t) 0 → 0` and `x(t) 1 → 0` as `t → ∞`. -/
theorem linearNetwork_strongExtinction_witness :
    let G : ReactionNetwork (Fin 2) :=
      { V := ({(![1, 0] : Fin 2 → ℝ), ![0, 1], 0} : Finset (Fin 2 → ℝ))
        E := ({((![1, 0] : Fin 2 → ℝ), ![0, 1]), ((![0, 1] : Fin 2 → ℝ), (0 : Fin 2 → ℝ))} :
          Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        source_mem := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
          rcases he with rfl | rfl <;> simp only [true_or, or_true]
        target_mem := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
          rcases he with rfl | rfl <;> simp only [true_or, or_true]
        no_self_loop := by
          intro e he h; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact absurd (congrFun h 0) (by norm_num)
          · exact absurd (congrFun h 1) (by norm_num)
        no_isolated := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact ⟨(![1, 0], ![0, 1]), by simp, Or.inl rfl⟩
          · exact ⟨(![1, 0], ![0, 1]), by simp, Or.inr rfl⟩
          · exact ⟨(![0, 1], 0), by simp, Or.inr rfl⟩ }
    G.IsLinearReactionNetwork ∧
      ¬ G.IsWeaklyReversible ∧
      G.HasPosRates (fun _ ↦ 1) ∧
      G.ExhibitsStrongExtinction (fun _ ↦ 1) ∧
      G.ExhibitsStrongExtinctionIn (fun _ ↦ 1) 0 ∧
      G.ExhibitsStrongExtinctionIn (fun _ ↦ 1) 1 ∧
      ∀ x : ℝ → Fin 2 → ℝ,
        IsGlobalForwardTrajectory (G.massActionDrift (fun _ ↦ 1)) ![1, 1] x →
          Tendsto (fun t ↦ x t 0) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
  intro G
  have hs0 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) = ![1, 0] := by
    ext i; fin_cases i <;> simp
  have hs1 : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) = ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hV0 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ∈ G.V := by
    rw [hs0]; simp [G]
  have hV1 : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ G.V := by
    rw [hs1]; simp [G]
  have hlin : G.IsLinearReactionNetwork := by
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · simp only [G, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨0, hs0.symm⟩
      · exact ⟨1, hs1.symm⟩
    · simp only [G, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inr ⟨1, hs1.symm⟩
      · exact Or.inl rfl
  let v₀ : G.V := ⟨Pi.single 0 1, hV0⟩
  let v₁ : G.V := ⟨Pi.single 1 1, hV1⟩
  let v₂ : G.V := ⟨0, by simp [G]⟩
  have hadj01 : G.toDigraph.Adj v₀ v₁ := by
    rw [ReactionNetwork.toDigraph_adj_iff]
    dsimp [v₀, v₁]
    rw [hs0, hs1]
    simp [G]
  have hadj12 : G.toDigraph.Adj v₁ v₂ := by
    rw [ReactionNetwork.toDigraph_adj_iff]
    dsimp [v₁, v₂]
    rw [hs1]
    simp [G]
  have hno_from_zero : ∀ w : G.V, ¬ G.toDigraph.Adj v₂ w := by
    intro w hw
    rw [ReactionNetwork.toDigraph_adj_iff] at hw
    simp only [G, v₂, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · exact absurd (congrFun (congrArg Prod.fst h) 0) (by norm_num)
    · exact absurd (congrFun (congrArg Prod.fst h) 1) (by norm_num)
  have hno_ret12 : ¬ ReflTransGen G.toDigraph.Adj v₂ v₁ := by
    intro h
    rcases ReflTransGen.cases_head h with hv | ⟨w, hw, _⟩
    · have := congrFun (congrArg Subtype.val hv) 1
      simp only [v₂, v₁, hs1, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      norm_num at this
    · exact hno_from_zero w hw
  have hno_ret01 : ¬ ReflTransGen G.toDigraph.Adj v₁ v₀ := by
    intro h
    rcases ReflTransGen.cases_head h with hv | ⟨w, hw, hrest⟩
    · have := congrFun (congrArg Subtype.val hv) 0
      simp only [v₁, v₀, hs0, hs1, Matrix.cons_val_zero] at this
      norm_num at this
    · rw [ReactionNetwork.toDigraph_adj_iff] at hw
      simp only [G, v₁, hs1, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw1 | hw2
      · exact absurd (congrFun (congrArg Prod.fst hw1) 0) (by norm_num)
      · have hw_eq : w = v₂ := Subtype.ext (congrArg Prod.snd hw2)
        rw [hw_eq] at hrest
        rcases ReflTransGen.cases_head hrest with hv | ⟨u, hu, _⟩
        · have := congrFun (congrArg Subtype.val hv) 0
          simp only [v₂, v₀, hs0, Pi.zero_apply, Matrix.cons_val_zero] at this
          norm_num at this
        · exact hno_from_zero u hu
  have hnot_term0 : ¬ G.IsTerminalSCC (G.toSCC v₀) := by
    intro hterm
    rw [ReactionNetwork.isTerminalSCC_def, Digraph.SCC.isSink_iff_forall_adj] at hterm
    have hv₁_in : v₁ ∈ (G.toSCC v₀).carrier := hterm v₀ rfl v₁ hadj01
    exact hno_ret01 (Digraph.toSCC_eq_iff.mp hv₁_in).1
  have hnot_term1 : ¬ G.IsTerminalSCC (G.toSCC v₁) := by
    intro hterm
    rw [ReactionNetwork.isTerminalSCC_def, Digraph.SCC.isSink_iff_forall_adj] at hterm
    have hv₂_in : v₂ ∈ (G.toSCC v₁).carrier := hterm v₁ rfl v₂ hadj12
    exact hno_ret12 (Digraph.toSCC_eq_iff.mp hv₂_in).1
  have hnwr : ¬ G.IsWeaklyReversible := by
    intro hwr
    exact hno_ret01 ((ReactionNetwork.isWeaklyReversible_iff_forall_adj G).mp hwr v₀ v₁ hadj01)
  have hk : G.HasPosRates (fun _ ↦ 1) := fun _ ↦ zero_lt_one
  have hext0 : G.ExhibitsStrongExtinctionIn (fun _ ↦ 1) 0 :=
    G.exhibitsStrongExtinctionIn_of_linear_of_not_weaklyReversible hlin hk 0 hV0 hnot_term0
  have hext1 : G.ExhibitsStrongExtinctionIn (fun _ ↦ 1) 1 :=
    G.exhibitsStrongExtinctionIn_of_linear_of_not_weaklyReversible hlin hk 1 hV1 hnot_term1
  have hext : G.ExhibitsStrongExtinction (fun _ ↦ 1) :=
    G.exhibitsStrongExtinction_of_linear_of_not_weaklyReversible hlin hnwr hk
  have hx₀ : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hlin, hnwr, hk, hext, hext0, hext1, fun x hx ↦ ?_⟩
  exact ⟨G.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory
      hlin hk hx₀ hx 0 hV0 hnot_term0,
    G.strong_extinction_of_linear_of_not_weaklyReversible_of_trajectory
      hlin hk hx₀ hx 1 hV1 hnot_term1⟩

end LinearNetworkExtinction

end Papers.arxiv_2601_08801
