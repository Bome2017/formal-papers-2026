module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_14980.ChronologicalSets

import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Topology.OmegaLimit

/-!
# Order Structure of $\omega$-Limit Sets

This module formalizes Subsection 4.1 (`\label{s3.1}`) of `arXiv:2608.14980v1` inside
`Papers.«arxiv-2608.14980»`:

* `IsHomogeneousSDPSystem.pseudoordered_posSemiorbit_stronglyOrdered_fwd` and
  `IsHomogeneousSDPSystem.pseudoordered_posSemiorbit_stronglyOrdered_bwd`: if
  $x \in \mathcal{R}(\varphi)$ admits $T > 0$ with $x <_M \varphi_T(x)$ (or
  $\varphi_T(x) <_M x$), then there exists $y \in O^+(x)$ such that $y \ll_M \varphi_t(y)$
  for all $t > 0$ (or $\varphi_t(y) \ll_M y$ for all $t > 0$).
* `IsHomogeneousSDPSystem.omegaLimitPt_mutual_conalLe_of_pseudoordered` and
  `IsHomogeneousSDPSystem.omegaLimitPt_isConalOrderedSet_of_pseudoordered`: under the same
  hypothesis, $\omega_\varphi(x)$ is ordered and satisfies $y_1 \le_M y_2$ and $y_2 \le_M y_1$
  for all $y_1, y_2 \in \omega_\varphi(x)$ (Proposition `\ref{pseudoorder-orbit}`).
* `IsHomogeneousSDPSystem.notMem_omegaLimitPt_of_mem_chronologicalBoundary`: for
  $z \in \mathcal{R}(\varphi)$ with $z \in (\partial I^+(x) \cup \partial I^-(x)) \setminus \{x\}$,
  $x \notin \omega_\varphi(z)$ (Proposition 4.4; see `README.md#formalization-notes`).
* `IsHomogeneousSDPSystem.omegaLimitPt_stronglyOrdered_or_unordered`: for every
  $x \in \mathcal{R}(\varphi)$, $\omega_\varphi(x)$ is either strongly ordered or unordered
  (Proposition `\ref{ou}`).

## Main declarations

* `IsHomogeneousSDPSystem.omegaLimitPt_mutual_conalLe_of_pseudoordered`
* `IsHomogeneousSDPSystem.omegaLimitPt_isConalOrderedSet_of_pseudoordered`
* `IsHomogeneousSDPSystem.notMem_omegaLimitPt_of_mem_chronologicalBoundary`
* `IsHomogeneousSDPSystem.omegaLimitPt_stronglyOrdered_or_unordered`

## Source correspondence

* `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`), Subsection 4.1 (`\label{s3.1}`):
  * Proposition `\ref{pseudoorder-orbit}`:
    `IsHomogeneousSDPSystem.omegaLimitPt_mutual_conalLe_of_pseudoordered`,
    `IsHomogeneousSDPSystem.omegaLimitPt_isConalOrderedSet_of_pseudoordered`.
  * Proposition `\ref{notin}`:
    `IsHomogeneousSDPSystem.notMem_omegaLimitPt_of_mem_chronologicalBoundary`.
  * Proposition `\ref{ou}`:
    `IsHomogeneousSDPSystem.omegaLimitPt_stronglyOrdered_or_unordered`.
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace IsHomogeneousSDPSystem

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G} [I_G.Boundaryless]
  {G : Type*} [Group G] [PseudoMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [ConnectedSpace G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M] [MulAction.IsPretransitive G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {C : ConeField I M} {φ : Flow ℝ M}

section OmegaLimitOrder

/-- Every recurrent point admits a sequence of times `τ n ≥ 1` tending to infinity with
`φ (τ n) z → z`. -/
private lemma exists_seq_ge_one_tendsto_of_isRecurrentPt (φ : Flow ℝ M) {z : M}
    (hz : z ∈ recurrentSet φ) :
    ∃ τ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ τ n) ∧ Tendsto (fun n ↦ φ (τ n) z) atTop (𝓝 z) := by
  have hrec_seq : ∀ n : ℕ,
      ∃ t : ℝ, (n : ℝ) + 1 ≤ t ∧ φ t z ∈ Metric.ball z (1 / ((n : ℝ) + 1)) := by
    intro n
    have hcl := mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp hz)
      (Metric.ball z (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds z (by positivity))
    exact frequently_atTop.mp hcl ((n : ℝ) + 1)
  choose τ hτ_ge hτ_ball using hrec_seq
  refine ⟨τ, fun n ↦ le_trans (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (hτ_ge n),
    ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := Metric.mem_ball.mp (hτ_ball n)
  refine hlt.trans_le ?_
  have hN' : (1 : ℝ) < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
  have hn' : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_trans hn (Nat.le_succ _)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  nlinarith

/-- Any `z ∈ ω_φ(y)` is the limit of `φ (t n) y` for a strictly increasing sequence `t n → ∞`. -/
private lemma exists_seq_tendsto_of_mem_omegaLimitPt (φ : Flow ℝ M) {y z : M}
    (hz : z ∈ φ.omegaLimitPt y) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n ↦ φ (t n) y) atTop (𝓝 z) := by
  classical
  have hcl := mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp hz)
  have hnext : ∀ (n : ℕ) (M0 : ℝ),
      ∃ t : ℝ, M0 + 1 ≤ t ∧ (n : ℝ) + 1 ≤ t ∧ φ t y ∈ Metric.ball z (1 / ((n : ℝ) + 1)) := by
    intro n M0
    obtain ⟨t, ht1, ht2⟩ := frequently_atTop.mp
      (hcl (Metric.ball z (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds z (by positivity)))
      (max (M0 + 1) ((n : ℝ) + 1))
    exact ⟨t, (le_max_left _ _).trans ht1, (le_max_right _ _).trans ht1, ht2⟩
  let build : ∀ n : ℕ, {t : ℝ // (n : ℝ) + 1 ≤ t ∧ φ t y ∈ Metric.ball z (1 / ((n : ℝ) + 1))} :=
    Nat.rec
      ⟨(hnext 0 0).choose, (hnext 0 0).choose_spec.2.1, (hnext 0 0).choose_spec.2.2⟩
      fun n prev ↦
        ⟨(hnext (n + 1) prev.1).choose,
          by simpa [Nat.cast_succ, add_assoc] using (hnext (n + 1) prev.1).choose_spec.2.1,
          by simpa [Nat.cast_succ, add_assoc] using (hnext (n + 1) prev.1).choose_spec.2.2⟩
  have hlt_step : ∀ n : ℕ, (build n).1 < (build (n + 1)).1 := fun n ↦ by
    have hge := (hnext (n + 1) (build n).1).choose_spec.1
    change (build n).1 + 1 ≤ (hnext (n + 1) (build n).1).choose at hge
    linarith
  let t : ℕ → ℝ := fun n ↦ (build n).1
  refine ⟨t, strictMono_nat_of_lt_succ hlt_step, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun n ↦ (build n).2.1) ?_
    exact tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := Metric.mem_ball.mp (build n).2.2
    refine hlt.trans_le ?_
    have hN' : (1 : ℝ) < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
    have hn' : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_trans hn (Nat.le_succ _)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    nlinarith

/-- Uniform continuity of `(s, y) ↦ φ (t + s) y` around `(0, x)`: given an open neighborhood `V`
of `φ t x`, there exist `δ > 0` and `l > 0` such that `φ (t + s) y ∈ V` for all `y ∈ ball x δ`
and `s ∈ Icc (-l) l`. -/
private lemma exists_ball_Icc_mapsTo_flow (φ : Flow ℝ M)
    (t : ℝ) (x : M) {V : Set M} (hVopen : IsOpen V) (hxV : φ t x ∈ V) :
    ∃ δ l : ℝ, 0 < δ ∧ 0 < l ∧
      ∀ s ∈ Icc (-l) l, ∀ y ∈ Metric.ball x δ, φ (t + s) y ∈ V := by
  have hcont : ContinuousAt (fun p : ℝ × M ↦ φ p.1 p.2) (t, x) :=
    (φ.continuous continuous_fst continuous_snd).continuousAt
  have hnhds : (fun p : ℝ × M ↦ φ p.1 p.2) ⁻¹' V ∈ 𝓝 (t, x) :=
    hcont.preimage_mem_nhds (hVopen.mem_nhds hxV)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hnhds
  obtain ⟨l', hl', hl'_sub⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU₂
  refine ⟨δ, l' / 2, hδ, half_pos hl', fun s hs y hy ↦ ?_⟩
  have hts_ball : t + s ∈ Metric.ball t l' := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact hsub (mk_mem_prod (hl'_sub hts_ball) (hδ_sub hy))

/-- If `x ∈ R(φ)` and `φ a x <_M φ b x`, then `φ a x ≪_M φ (b + s) x` for all sufficiently small
`|s| ≤ l`. -/
private lemma exists_nhds_conalSLe_flow_shift_right (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    {x : M} (hx : x ∈ recurrentSet φ) {a b : ℝ} (hab : ConalLt C (φ a x) (φ b x)) :
    ∃ l > 0, ∀ s ∈ Icc (-l) l, ConalSLe C (φ a x) (φ (b + s) x) := by
  obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hUV₀⟩ := hs.exists_nhds_forall_ge_conalSLe hab zero_lt_one
  obtain ⟨U₁, V₁, hU₁_open, hV₁_open, haU₁, hbV₁, hdisj⟩ := t2_separation hab.ne
  let U := U₀ ∩ U₁
  let V := V₀ ∩ V₁
  have hU : IsOpen U := hU₀.inter hU₁_open
  have hV : IsOpen V := hV₀.inter hV₁_open
  have haU : φ a x ∈ U := ⟨haU₀, haU₁⟩
  have hbV : φ b x ∈ V := ⟨hbV₀, hbV₁⟩
  have hUV_disj : Disjoint U V := hdisj.mono inter_subset_right inter_subset_right
  have hUV : ∀ t : ℝ, 1 ≤ t → ∀ x' ∈ U, ∀ y' ∈ V, ConalSLe C (φ t x') (φ t y') :=
    fun t ht x' hx' y' hy' ↦ hUV₀ t ht x' hx'.1 y' hy'.1
  have hcont_flow : ContinuousAt (fun ε : ℝ ↦ φ (-ε) (φ a x)) 0 :=
    (φ.continuous continuous_id.neg continuous_const).continuousAt
  have heps_nhds : (fun ε : ℝ ↦ φ (-ε) (φ a x)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    refine hcont_flow.preimage_mem_nhds ?_
    simpa [φ.map_zero_apply] using hU.mem_nhds haU
  obtain ⟨δ, l, hδ, hl, hmaps⟩ := exists_ball_Icc_mapsTo_flow φ (b - a) (φ a x) hV
    (by rw [← φ.map_add, sub_add_cancel]; exact hbV)
  have hball_nhds : (fun ε : ℝ ↦ φ (-ε) (φ a x)) ⁻¹' Metric.ball (φ a x) δ ∈ 𝓝 (0 : ℝ) := by
    refine hcont_flow.preimage_mem_nhds ?_
    simpa [φ.map_zero_apply] using Metric.ball_mem_nhds (φ a x) hδ
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem heps_nhds hball_nhds)
  let ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (by norm_num)
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  obtain ⟨hεU, hεball⟩ := hε₀_sub hε_ball
  let z : M := φ (-ε) (φ a x)
  have hzU : z ∈ U := hεU
  have hz_rec : z ∈ recurrentSet φ := by
    rw [mem_recurrentSet_iff, isRecurrentPt_apply_iff, isRecurrentPt_apply_iff]
    exact hx
  obtain ⟨τ, hτ_ge, hτ_tend⟩ := exists_seq_ge_one_tendsto_of_isRecurrentPt φ hz_rec
  refine ⟨l, hl, fun s hsmem ↦ ?_⟩
  have hzV : φ (b - a + s) z ∈ V := hmaps s hsmem z hεball
  have hle_z : ConalLe C z (φ (b - a + s) z) := by
    refine hs.hQuasiClosed hτ_tend
      (((φ.continuous_toFun (b - a + s)).continuousAt.tendsto).comp hτ_tend) fun n ↦ ?_
    change ConalSLe C (φ (τ n) z) (φ (b - a + s) (φ (τ n) z))
    have hcomm : φ (τ n) (φ (b - a + s) z) = φ (b - a + s) (φ (τ n) z) := by
      rw [← φ.map_add (τ n) (b - a + s) z, add_comm (τ n) (b - a + s),
        φ.map_add (b - a + s) (τ n) z]
    rw [← hcomm]
    exact hUV (τ n) (hτ_ge n) z hzU (φ (b - a + s) z) hzV
  have hne_z : z ≠ φ (b - a + s) z :=
    fun heq ↦ disjoint_left.mp hUV_disj hzU (heq ▸ hzV)
  have hsle_eps := hs.conalSLe_flow ⟨hle_z, hne_z⟩ hε_pos
  have hlhs : φ ε z = φ a x := by
    dsimp only [z]; rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]
  have hrhs : φ ε (φ (b - a + s) z) = φ (b + s) x := by
    dsimp only [z]
    rw [← φ.map_add, ← φ.map_add, ← φ.map_add]
    congr 1; ring
  rwa [hlhs, hrhs] at hsle_eps

/-- Symmetric form: if `x ∈ R(φ)` and `φ a x <_M φ b x`, then `φ (a + s) x ≪_M φ b x` for all
sufficiently small `|s| ≤ l`. -/
private lemma exists_nhds_conalSLe_flow_shift_left (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    {x : M} (hx : x ∈ recurrentSet φ) {a b : ℝ} (hab : ConalLt C (φ a x) (φ b x)) :
    ∃ l > 0, ∀ s ∈ Icc (-l) l, ConalSLe C (φ (a + s) x) (φ b x) := by
  obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hUV₀⟩ := hs.exists_nhds_forall_ge_conalSLe hab zero_lt_one
  obtain ⟨U₁, V₁, hU₁_open, hV₁_open, haU₁, hbV₁, hdisj⟩ := t2_separation hab.ne
  let U := U₀ ∩ U₁
  let V := V₀ ∩ V₁
  have hU : IsOpen U := hU₀.inter hU₁_open
  have hV : IsOpen V := hV₀.inter hV₁_open
  have haU : φ a x ∈ U := ⟨haU₀, haU₁⟩
  have hbV : φ b x ∈ V := ⟨hbV₀, hbV₁⟩
  have hUV_disj : Disjoint U V := hdisj.mono inter_subset_right inter_subset_right
  have hUV : ∀ t : ℝ, 1 ≤ t → ∀ x' ∈ U, ∀ y' ∈ V, ConalSLe C (φ t x') (φ t y') :=
    fun t ht x' hx' y' hy' ↦ hUV₀ t ht x' hx'.1 y' hy'.1
  have hcont_flow : ContinuousAt (fun ε : ℝ ↦ φ (-ε) (φ b x)) 0 :=
    (φ.continuous continuous_id.neg continuous_const).continuousAt
  have heps_nhds : (fun ε : ℝ ↦ φ (-ε) (φ b x)) ⁻¹' V ∈ 𝓝 (0 : ℝ) := by
    refine hcont_flow.preimage_mem_nhds ?_
    simpa [φ.map_zero_apply] using hV.mem_nhds hbV
  obtain ⟨δ, l, hδ, hl, hmaps⟩ := exists_ball_Icc_mapsTo_flow φ (a - b) (φ b x) hU
    (by rw [← φ.map_add, sub_add_cancel]; exact haU)
  have hball_nhds : (fun ε : ℝ ↦ φ (-ε) (φ b x)) ⁻¹' Metric.ball (φ b x) δ ∈ 𝓝 (0 : ℝ) := by
    refine hcont_flow.preimage_mem_nhds ?_
    simpa [φ.map_zero_apply] using Metric.ball_mem_nhds (φ b x) hδ
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem heps_nhds hball_nhds)
  let ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (by norm_num)
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  obtain ⟨hεV, hεball⟩ := hε₀_sub hε_ball
  let z : M := φ (-ε) (φ b x)
  have hzV : z ∈ V := hεV
  have hz_rec : z ∈ recurrentSet φ := by
    rw [mem_recurrentSet_iff, isRecurrentPt_apply_iff, isRecurrentPt_apply_iff]
    exact hx
  obtain ⟨τ, hτ_ge, hτ_tend⟩ := exists_seq_ge_one_tendsto_of_isRecurrentPt φ hz_rec
  refine ⟨l, hl, fun s hsmem ↦ ?_⟩
  have hzU : φ (a - b + s) z ∈ U := hmaps s hsmem z hεball
  have hle_z : ConalLe C (φ (a - b + s) z) z := by
    refine hs.hQuasiClosed
      (((φ.continuous_toFun (a - b + s)).continuousAt.tendsto).comp hτ_tend) hτ_tend fun n ↦ ?_
    change ConalSLe C (φ (a - b + s) (φ (τ n) z)) (φ (τ n) z)
    have hcomm : φ (τ n) (φ (a - b + s) z) = φ (a - b + s) (φ (τ n) z) := by
      rw [← φ.map_add (τ n) (a - b + s) z, add_comm (τ n) (a - b + s),
        φ.map_add (a - b + s) (τ n) z]
    rw [← hcomm]
    exact hUV (τ n) (hτ_ge n) (φ (a - b + s) z) hzU z hzV
  have hne_z : φ (a - b + s) z ≠ z :=
    fun heq ↦ disjoint_left.mp hUV_disj (heq ▸ hzU) hzV
  have hsle_eps := hs.conalSLe_flow ⟨hle_z, hne_z⟩ hε_pos
  have hlhs : φ ε (φ (a - b + s) z) = φ (a + s) x := by
    dsimp only [z]
    rw [← φ.map_add, ← φ.map_add, ← φ.map_add]
    congr 1; ring
  have hrhs : φ ε z = φ b x := by
    dsimp only [z]; rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]
  rwa [hlhs, hrhs] at hsle_eps

/-- Forward strongly ordered core of Proposition `\ref{pseudoorder-orbit}`: if `x ∈ R(φ)` and
`ConalLt C x (φ T x)` for some `T > 0`, then there exists `y ∈ O^+(x)` such that
`ConalSLe C y (φ t y)` for all `t > 0`. -/
theorem pseudoordered_posSemiorbit_stronglyOrdered_fwd
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ)
    {T : ℝ} (hT : 0 < T) (hlt : ConalLt C x (φ T x)) :
    ∃ y ∈ posSemiorbit φ x, ∀ t : ℝ, 0 < t → ConalSLe C y (φ t y) := by
  have hxT_sle : ConalSLe C x (φ T x) := by
    have h := (exists_nhds_conalSLe_flow_shift_right hs hx (a := 0) (b := T)
      (by simpa [φ.map_zero_apply] using hlt)).choose_spec
    simpa [φ.map_zero_apply] using h.2 0 ⟨neg_nonpos.mpr h.1.le, h.1.le⟩
  let S₁ : Set ℝ := {t : ℝ | 0 < t ∧ t ≤ T ∧ ∀ τ ∈ Icc t T, ConalSLe C x (φ τ x)}
  have hTS₁ : T ∈ S₁ := ⟨hT, le_rfl, fun τ hτ ↦ by
    obtain rfl : τ = T := le_antisymm hτ.2 hτ.1
    exact hxT_sle⟩
  have hS₁_ne : S₁.Nonempty := ⟨T, hTS₁⟩
  have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ ht ↦ ht.1.le⟩
  let T₁ : ℝ := sInf S₁
  have hT₁_ge : 0 ≤ T₁ := le_csInf hS₁_ne fun _ ht ↦ ht.1.le
  have hT₁_le : T₁ ≤ T := csInf_le hS₁_bdd hTS₁
  have hT₁_lt : T₁ < T := by
    obtain ⟨U, V, hU, hV, hxU, hTV, hsub⟩ :=
      exists_nhds_conalSLe_of_conalSLe hs.hSolid hs.isContinuous hxT_sle
    have hcont : ContinuousAt (fun t : ℝ ↦ φ t x) T :=
      (φ.continuous continuous_id continuous_const).continuousAt
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (hV.mem_nhds hTV))
    let t₀ : ℝ := max (T / 2) (T - r / 2)
    have ht₀_pos : 0 < t₀ := lt_max_of_lt_left (half_pos hT)
    have ht₀_lt : t₀ < T := max_lt (half_lt_self hT) (by linarith)
    have ht₀_S₁ : t₀ ∈ S₁ := ⟨ht₀_pos, ht₀_lt.le, fun τ hτ ↦ by
      have hτ_ball : τ ∈ Metric.ball T r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : T - r / 2 ≤ τ := (le_max_right _ _).trans hτ.1
        exact ⟨by linarith, by linarith [hτ.2]⟩
      exact hsub x hxU (φ τ x) (hr_sub hτ_ball)⟩
    exact (csInf_le hS₁_bdd ht₀_S₁).trans_lt ht₀_lt
  have hIoc_sle : ∀ τ ∈ Ioc T₁ T, ConalSLe C x (φ τ x) := fun τ hτ ↦ by
    obtain ⟨t, htS₁, htτ⟩ := exists_lt_of_csInf_lt hS₁_ne hτ.1
    exact htS₁.2.2 τ ⟨htτ.le, hτ.2⟩
  have hx_le_T₁ : ConalLe C x (φ T₁ x) := by
    let u : ℕ → ℝ := fun n ↦ T₁ + (T - T₁) / ((n : ℝ) + 1)
    have hu_mem : ∀ n : ℕ, u n ∈ Ioc T₁ T := fun n ↦ by
      dsimp [u]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hT_sub : 0 < T - T₁ := sub_pos.mpr hT₁_lt
      refine ⟨by linarith [div_pos hT_sub (by linarith : (0 : ℝ) < (n : ℝ) + 1)], ?_⟩
      have hdiv : (T - T₁) / ((n : ℝ) + 1) ≤ T - T₁ := div_le_self hT_sub.le hn
      linarith
    have hu_tend : Tendsto (fun n ↦ φ (u n) x) atTop (𝓝 (φ T₁ x)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ φ t x) T₁ :=
        (φ.continuous continuous_id continuous_const).continuousAt
      refine hcont.tendsto.comp ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hdiv : Tendsto (fun n : ℕ ↦ (T - T₁) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((T - T₁) * 0)) :=
        tendsto_const_nhds.mul hinv
      simpa [u, div_eq_mul_inv] using (tendsto_const_nhds (x := T₁)).add hdiv
    exact hs.hQuasiClosed.conalLe_of_tendsto_right hu_tend fun n ↦ hIoc_sle (u n) (hu_mem n)
  have hx_eq_T₁ : x = φ T₁ x := by
    by_contra hne
    have hlt' : ConalLt C (φ 0 x) (φ T₁ x) := by
      simpa [φ.map_zero_apply] using (show ConalLt C x (φ T₁ x) from ⟨hx_le_T₁, hne⟩)
    obtain ⟨l, hl, hl_sle⟩ := exists_nhds_conalSLe_flow_shift_right hs hx hlt'
    let t₀ : ℝ := max (T₁ / 2) (T₁ - min l (T - T₁) / 2)
    have ht₀_lt_T₁ : t₀ < T₁ := max_lt (by
      by_cases h0 : T₁ = 0
      · exfalso; exact hne (by rw [h0, φ.map_zero_apply])
      · exact half_lt_self (lt_of_le_of_ne hT₁_ge (Ne.symm h0)))
      (by linarith [lt_min hl (sub_pos.mpr hT₁_lt)])
    have ht₀_pos : 0 < t₀ := by
      by_cases h0 : T₁ = 0
      · exfalso; exact hne (by rw [h0, φ.map_zero_apply])
      · exact lt_max_of_lt_left (half_pos (lt_of_le_of_ne hT₁_ge (Ne.symm h0)))
    have ht₀_S₁ : t₀ ∈ S₁ := by
      refine ⟨ht₀_pos, ht₀_lt_T₁.le.trans hT₁_le, fun τ hτ ↦ ?_⟩
      by_cases hτ_T₁ : T₁ < τ
      · exact hIoc_sle τ ⟨hτ_T₁, hτ.2⟩
      · have hτ_le : τ ≤ T₁ := not_lt.mp hτ_T₁
        have hs_mem : τ - T₁ ∈ Icc (-l) l := by
          have h1 : T₁ - min l (T - T₁) / 2 ≤ τ := (le_max_right _ _).trans hτ.1
          have h2 : min l (T - T₁) ≤ l := min_le_left _ _
          exact ⟨by linarith, by linarith⟩
        simpa [φ.map_zero_apply, add_sub_cancel] using hl_sle (τ - T₁) hs_mem
    exact not_lt_of_ge (csInf_le hS₁_bdd ht₀_S₁) ht₀_lt_T₁
  let y : M := φ T₁ x
  have hy_pos : y ∈ posSemiorbit φ x := ⟨T₁, hT₁_ge, rfl⟩
  have hy_rec : y ∈ recurrentSet φ := posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hx hy_pos
  have hT_sub_pos : 0 < T - T₁ := sub_pos.mpr hT₁_lt
  have hy_sle_Ioc : ∀ t ∈ Ioc 0 (T - T₁), ConalSLe C y (φ t y) := fun t ht ↦ by
    have hmem : T₁ + t ∈ Ioc T₁ T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsle := hIoc_sle (T₁ + t) hmem
    dsimp only [y]
    rw [← φ.map_add, add_comm t T₁]
    conv_lhs => rw [← hx_eq_T₁]
    exact hsle
  let T_tilde : ℝ := T - T₁
  let S₂ : Set ℝ := {t : ℝ | T_tilde ≤ t ∧ ∀ τ ∈ Icc T_tilde t, ConalSLe C y (φ τ y)}
  have hTS₂ : T_tilde ∈ S₂ := ⟨le_rfl, fun τ hτ ↦ by
    obtain rfl : τ = T_tilde := le_antisymm hτ.2 hτ.1
    exact hy_sle_Ioc T_tilde ⟨hT_sub_pos, le_rfl⟩⟩
  by_cases hbdd : BddAbove S₂
  · let T₂ : ℝ := sSup S₂
    have hT₂_ge : T_tilde ≤ T₂ := le_csSup hbdd hTS₂
    have hT₂_pos : 0 < T₂ := hT_sub_pos.trans_le hT₂_ge
    have hIco_sle : ∀ τ ∈ Ico T_tilde T₂, ConalSLe C y (φ τ y) := fun τ hτ ↦ by
      obtain ⟨t, htS₂, hτt⟩ := exists_lt_of_lt_csSup ⟨T_tilde, hTS₂⟩ hτ.2
      exact htS₂.2 τ ⟨hτ.1, hτt.le⟩
    have hy_Ico_all : ∀ τ ∈ Ico 0 T₂, 0 < τ → ConalSLe C y (φ τ y) := fun τ hτ hτpos ↦ by
      rcases le_or_gt τ T_tilde with hle | hgt
      · exact hy_sle_Ioc τ ⟨hτpos, hle⟩
      · exact hIco_sle τ ⟨hgt.le, hτ.2⟩
    have hy_le_T₂ : ConalLe C y (φ T₂ y) := by
      let u : ℕ → ℝ := fun n ↦ T₂ / (1 + 1 / ((n : ℝ) + 1))
      have hu_lt : ∀ n : ℕ, u n < T₂ := fun n ↦ by
        dsimp [u]
        refine div_lt_self hT₂_pos ?_
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by dsimp [u]; positivity
      have hu_tend : Tendsto (fun n ↦ φ (u n) y) atTop (𝓝 (φ T₂ y)) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ φ t y) T₂ :=
          (φ.continuous continuous_id continuous_const).continuousAt
        refine hcont.tendsto.comp ?_
        have hinv : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hdiv : Tendsto (fun n : ℕ ↦ T₂ / (1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (T₂ / (1 + 0))) :=
          tendsto_const_nhds.div hinv (by norm_num)
        simpa [u, one_div] using hdiv
      exact hs.hQuasiClosed.conalLe_of_tendsto_right hu_tend fun n ↦
        hy_Ico_all (u n) ⟨(hu_pos n).le, hu_lt n⟩ (hu_pos n)
    by_cases hy_eq : y = φ T₂ y
    · refine ⟨y, hy_pos, fun t ht ↦ ?_⟩
      let k : ℕ := Nat.floor (t / T₂)
      let r : ℝ := t - k * T₂
      have hk_le : (k : ℝ) * T₂ ≤ t :=
        (le_div_iff₀ hT₂_pos).mp (Nat.floor_le (div_nonneg ht.le hT₂_pos.le))
      have hk_lt : t < ((k : ℝ) + 1) * T₂ := (div_lt_iff₀ hT₂_pos).mp (Nat.lt_floor_add_one _)
      have hr_lt : r < T₂ := by dsimp [r]; linarith
      have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
      have hper : ∀ m : ℕ, φ (m * T₂) y = y := fun m ↦ by
        induction m with
        | zero => simp [φ.map_zero_apply]
        | succ m ihm =>
          rw [Nat.cast_succ, add_mul, one_mul, φ.map_add, ← hy_eq, ihm]
      have hft_eq : φ t y = φ r y := by
        rw [show t = r + k * T₂ by dsimp [r]; ring, φ.map_add, hper k]
      rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
      · have hr_zero : r = 0 := hr0.symm
        rw [hft_eq, hr_zero, φ.map_zero_apply]
        have hmid_pos : 0 < T₂ / 2 := half_pos hT₂_pos
        have hmid_lt : T₂ / 2 < T₂ := half_lt_self hT₂_pos
        have h1 := hy_Ico_all (T₂ / 2) ⟨hmid_pos.le, hmid_lt⟩ hmid_pos
        have h2 := hy_Ico_all (T₂ / 2) ⟨hmid_pos.le, hmid_lt⟩ hmid_pos
        have h2' := hs.mem_chronologicalFuture_flow_of_mem h2 hmid_pos.le
        change ConalSLe C (φ (T₂ / 2) y) (φ (T₂ / 2) (φ (T₂ / 2) y)) at h2'
        rw [← φ.map_add (T₂ / 2) (T₂ / 2) y, add_halves, ← hy_eq] at h2'
        exact h1.trans hs.hSolid h2'
      · rw [hft_eq]
        exact hy_Ico_all r ⟨hr_nonneg, hr_lt⟩ hrpos
    · exfalso
      have hlt' : ConalLt C (φ 0 y) (φ T₂ y) := by
        simpa [φ.map_zero_apply] using (show ConalLt C y (φ T₂ y) from ⟨hy_le_T₂, hy_eq⟩)
      obtain ⟨l, hl, hl_sle⟩ := exists_nhds_conalSLe_flow_shift_right hs hy_rec hlt'
      let t₀ : ℝ := T₂ + l / 2
      have ht₀_gt : T₂ < t₀ := by dsimp [t₀]; linarith
      have ht₀_S₂ : t₀ ∈ S₂ := by
        refine ⟨hT₂_ge.trans ht₀_gt.le, fun τ hτ ↦ ?_⟩
        rcases lt_or_ge τ T₂ with hτ_lt | hτ_ge
        · exact hIco_sle τ ⟨hτ.1, hτ_lt⟩
        · have hs_mem : τ - T₂ ∈ Icc (-l) l :=
            ⟨by linarith, by dsimp [t₀] at hτ; linarith [hτ.2]⟩
          simpa [φ.map_zero_apply, add_sub_cancel] using hl_sle (τ - T₂) hs_mem
      exact not_lt_of_ge (le_csSup hbdd ht₀_S₂) ht₀_gt
  · refine ⟨y, hy_pos, fun t ht ↦ ?_⟩
    rcases le_or_gt t T_tilde with hle | hgt
    · exact hy_sle_Ioc t ⟨ht, hle⟩
    · rw [not_bddAbove_iff] at hbdd
      obtain ⟨t', ht'S₂, htt'⟩ := hbdd t
      exact ht'S₂.2 t ⟨hgt.le, htt'.le⟩

/-- Backward strongly ordered core of Proposition `\ref{pseudoorder-orbit}`: if `x ∈ R(φ)` and
`ConalLt C (φ T x) x` for some `T > 0`, then there exists `y ∈ O^+(x)` such that
`ConalSLe C (φ t y) y` for all `t > 0`. -/
theorem pseudoordered_posSemiorbit_stronglyOrdered_bwd
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ)
    {T : ℝ} (hT : 0 < T) (hlt : ConalLt C (φ T x) x) :
    ∃ y ∈ posSemiorbit φ x, ∀ t : ℝ, 0 < t → ConalSLe C (φ t y) y := by
  have hTx_sle : ConalSLe C (φ T x) x := by
    have h := (exists_nhds_conalSLe_flow_shift_left hs hx (a := T) (b := 0)
      (by simpa [φ.map_zero_apply] using hlt)).choose_spec
    simpa [φ.map_zero_apply] using h.2 0 ⟨neg_nonpos.mpr h.1.le, h.1.le⟩
  let S₁ : Set ℝ := {t : ℝ | 0 < t ∧ t ≤ T ∧ ∀ τ ∈ Icc t T, ConalSLe C (φ τ x) x}
  have hTS₁ : T ∈ S₁ := ⟨hT, le_rfl, fun τ hτ ↦ by
    obtain rfl : τ = T := le_antisymm hτ.2 hτ.1
    exact hTx_sle⟩
  have hS₁_ne : S₁.Nonempty := ⟨T, hTS₁⟩
  have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ ht ↦ ht.1.le⟩
  let T₁ : ℝ := sInf S₁
  have hT₁_ge : 0 ≤ T₁ := le_csInf hS₁_ne fun _ ht ↦ ht.1.le
  have hT₁_le : T₁ ≤ T := csInf_le hS₁_bdd hTS₁
  have hT₁_lt : T₁ < T := by
    obtain ⟨U, V, hU, hV, hTU, hxV, hsub⟩ :=
      exists_nhds_conalSLe_of_conalSLe hs.hSolid hs.isContinuous hTx_sle
    have hcont : ContinuousAt (fun t : ℝ ↦ φ t x) T :=
      (φ.continuous continuous_id continuous_const).continuousAt
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (hU.mem_nhds hTU))
    let t₀ : ℝ := max (T / 2) (T - r / 2)
    have ht₀_pos : 0 < t₀ := lt_max_of_lt_left (half_pos hT)
    have ht₀_lt : t₀ < T := max_lt (half_lt_self hT) (by linarith)
    have ht₀_S₁ : t₀ ∈ S₁ := ⟨ht₀_pos, ht₀_lt.le, fun τ hτ ↦ by
      have hτ_ball : τ ∈ Metric.ball T r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : T - r / 2 ≤ τ := (le_max_right _ _).trans hτ.1
        exact ⟨by linarith, by linarith [hτ.2]⟩
      exact hsub (φ τ x) (hr_sub hτ_ball) x hxV⟩
    exact (csInf_le hS₁_bdd ht₀_S₁).trans_lt ht₀_lt
  have hIoc_sle : ∀ τ ∈ Ioc T₁ T, ConalSLe C (φ τ x) x := fun τ hτ ↦ by
    obtain ⟨t, htS₁, htτ⟩ := exists_lt_of_csInf_lt hS₁_ne hτ.1
    exact htS₁.2.2 τ ⟨htτ.le, hτ.2⟩
  have hT₁_le_x : ConalLe C (φ T₁ x) x := by
    let u : ℕ → ℝ := fun n ↦ T₁ + (T - T₁) / ((n : ℝ) + 1)
    have hu_mem : ∀ n : ℕ, u n ∈ Ioc T₁ T := fun n ↦ by
      dsimp [u]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hT_sub : 0 < T - T₁ := sub_pos.mpr hT₁_lt
      refine ⟨by linarith [div_pos hT_sub (by linarith : (0 : ℝ) < (n : ℝ) + 1)], ?_⟩
      have hdiv : (T - T₁) / ((n : ℝ) + 1) ≤ T - T₁ := div_le_self hT_sub.le hn
      linarith
    have hu_tend : Tendsto (fun n ↦ φ (u n) x) atTop (𝓝 (φ T₁ x)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ φ t x) T₁ :=
        (φ.continuous continuous_id continuous_const).continuousAt
      refine hcont.tendsto.comp ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hdiv : Tendsto (fun n : ℕ ↦ (T - T₁) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((T - T₁) * 0)) :=
        tendsto_const_nhds.mul hinv
      simpa [u, div_eq_mul_inv] using (tendsto_const_nhds (x := T₁)).add hdiv
    exact hs.hQuasiClosed.conalLe_of_tendsto_left hu_tend fun n ↦ hIoc_sle (u n) (hu_mem n)
  have hT₁_eq_x : φ T₁ x = x := by
    by_contra hne
    have hlt' : ConalLt C (φ T₁ x) (φ 0 x) := by
      simpa [φ.map_zero_apply] using (show ConalLt C (φ T₁ x) x from ⟨hT₁_le_x, hne⟩)
    obtain ⟨l, hl, hl_sle⟩ := exists_nhds_conalSLe_flow_shift_left hs hx hlt'
    let t₀ : ℝ := max (T₁ / 2) (T₁ - min l (T - T₁) / 2)
    have ht₀_lt_T₁ : t₀ < T₁ := max_lt (by
      by_cases h0 : T₁ = 0
      · exfalso; exact hne (by rw [h0, φ.map_zero_apply])
      · exact half_lt_self (lt_of_le_of_ne hT₁_ge (Ne.symm h0)))
      (by linarith [lt_min hl (sub_pos.mpr hT₁_lt)])
    have ht₀_pos : 0 < t₀ := by
      by_cases h0 : T₁ = 0
      · exfalso; exact hne (by rw [h0, φ.map_zero_apply])
      · exact lt_max_of_lt_left (half_pos (lt_of_le_of_ne hT₁_ge (Ne.symm h0)))
    have ht₀_S₁ : t₀ ∈ S₁ := by
      refine ⟨ht₀_pos, ht₀_lt_T₁.le.trans hT₁_le, fun τ hτ ↦ ?_⟩
      by_cases hτ_T₁ : T₁ < τ
      · exact hIoc_sle τ ⟨hτ_T₁, hτ.2⟩
      · have hτ_le : τ ≤ T₁ := not_lt.mp hτ_T₁
        have hs_mem : τ - T₁ ∈ Icc (-l) l := by
          have h1 : T₁ - min l (T - T₁) / 2 ≤ τ := (le_max_right _ _).trans hτ.1
          have h2 : min l (T - T₁) ≤ l := min_le_left _ _
          exact ⟨by linarith, by linarith⟩
        simpa [φ.map_zero_apply, add_sub_cancel] using hl_sle (τ - T₁) hs_mem
    exact not_lt_of_ge (csInf_le hS₁_bdd ht₀_S₁) ht₀_lt_T₁
  let y : M := φ T₁ x
  have hy_pos : y ∈ posSemiorbit φ x := ⟨T₁, hT₁_ge, rfl⟩
  have hy_rec : y ∈ recurrentSet φ := posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hx hy_pos
  have hT_sub_pos : 0 < T - T₁ := sub_pos.mpr hT₁_lt
  have hy_sle_Ioc : ∀ t ∈ Ioc 0 (T - T₁), ConalSLe C (φ t y) y := fun t ht ↦ by
    have hmem : T₁ + t ∈ Ioc T₁ T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsle := hIoc_sle (T₁ + t) hmem
    dsimp only [y]
    rw [← φ.map_add, add_comm t T₁]
    conv_rhs => rw [hT₁_eq_x]
    exact hsle
  let T_tilde : ℝ := T - T₁
  let S₂ : Set ℝ := {t : ℝ | T_tilde ≤ t ∧ ∀ τ ∈ Icc T_tilde t, ConalSLe C (φ τ y) y}
  have hTS₂ : T_tilde ∈ S₂ := ⟨le_rfl, fun τ hτ ↦ by
    obtain rfl : τ = T_tilde := le_antisymm hτ.2 hτ.1
    exact hy_sle_Ioc T_tilde ⟨hT_sub_pos, le_rfl⟩⟩
  by_cases hbdd : BddAbove S₂
  · let T₂ : ℝ := sSup S₂
    have hT₂_ge : T_tilde ≤ T₂ := le_csSup hbdd hTS₂
    have hT₂_pos : 0 < T₂ := hT_sub_pos.trans_le hT₂_ge
    have hIco_sle : ∀ τ ∈ Ico T_tilde T₂, ConalSLe C (φ τ y) y := fun τ hτ ↦ by
      obtain ⟨t, htS₂, hτt⟩ := exists_lt_of_lt_csSup ⟨T_tilde, hTS₂⟩ hτ.2
      exact htS₂.2 τ ⟨hτ.1, hτt.le⟩
    have hy_Ico_all : ∀ τ ∈ Ico 0 T₂, 0 < τ → ConalSLe C (φ τ y) y := fun τ hτ hτpos ↦ by
      rcases le_or_gt τ T_tilde with hle | hgt
      · exact hy_sle_Ioc τ ⟨hτpos, hle⟩
      · exact hIco_sle τ ⟨hgt.le, hτ.2⟩
    have hT₂_le_y : ConalLe C (φ T₂ y) y := by
      let u : ℕ → ℝ := fun n ↦ T₂ / (1 + 1 / ((n : ℝ) + 1))
      have hu_lt : ∀ n : ℕ, u n < T₂ := fun n ↦ by
        dsimp [u]
        refine div_lt_self hT₂_pos ?_
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by dsimp [u]; positivity
      have hu_tend : Tendsto (fun n ↦ φ (u n) y) atTop (𝓝 (φ T₂ y)) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ φ t y) T₂ :=
          (φ.continuous continuous_id continuous_const).continuousAt
        refine hcont.tendsto.comp ?_
        have hinv : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hdiv : Tendsto (fun n : ℕ ↦ T₂ / (1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (T₂ / (1 + 0))) :=
          tendsto_const_nhds.div hinv (by norm_num)
        simpa [u, one_div] using hdiv
      exact hs.hQuasiClosed.conalLe_of_tendsto_left hu_tend fun n ↦
        hy_Ico_all (u n) ⟨(hu_pos n).le, hu_lt n⟩ (hu_pos n)
    by_cases hy_eq : φ T₂ y = y
    · refine ⟨y, hy_pos, fun t ht ↦ ?_⟩
      let k : ℕ := Nat.floor (t / T₂)
      let r : ℝ := t - k * T₂
      have hk_le : (k : ℝ) * T₂ ≤ t :=
        (le_div_iff₀ hT₂_pos).mp (Nat.floor_le (div_nonneg ht.le hT₂_pos.le))
      have hk_lt : t < ((k : ℝ) + 1) * T₂ := (div_lt_iff₀ hT₂_pos).mp (Nat.lt_floor_add_one _)
      have hr_lt : r < T₂ := by dsimp [r]; linarith
      have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
      have hper : ∀ m : ℕ, φ (m * T₂) y = y := fun m ↦ by
        induction m with
        | zero => simp [φ.map_zero_apply]
        | succ m ihm =>
          rw [Nat.cast_succ, add_mul, one_mul, φ.map_add, hy_eq, ihm]
      have hft_eq : φ t y = φ r y := by
        rw [show t = r + k * T₂ by dsimp [r]; ring, φ.map_add, hper k]
      rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
      · have hr_zero : r = 0 := hr0.symm
        rw [hft_eq, hr_zero, φ.map_zero_apply]
        have hmid_pos : 0 < T₂ / 2 := half_pos hT₂_pos
        have hmid_lt : T₂ / 2 < T₂ := half_lt_self hT₂_pos
        have h1 := hy_Ico_all (T₂ / 2) ⟨hmid_pos.le, hmid_lt⟩ hmid_pos
        have h2 := hy_Ico_all (T₂ / 2) ⟨hmid_pos.le, hmid_lt⟩ hmid_pos
        have h1' := hs.mem_chronologicalPast_flow_of_mem h1 hmid_pos.le
        change ConalSLe C (φ (T₂ / 2) (φ (T₂ / 2) y)) (φ (T₂ / 2) y) at h1'
        rw [← φ.map_add (T₂ / 2) (T₂ / 2) y, add_halves, hy_eq] at h1'
        exact h1'.trans hs.hSolid h2
      · rw [hft_eq]
        exact hy_Ico_all r ⟨hr_nonneg, hr_lt⟩ hrpos
    · exfalso
      have hlt' : ConalLt C (φ T₂ y) (φ 0 y) := by
        simpa [φ.map_zero_apply] using (show ConalLt C (φ T₂ y) y from ⟨hT₂_le_y, hy_eq⟩)
      obtain ⟨l, hl, hl_sle⟩ := exists_nhds_conalSLe_flow_shift_left hs hy_rec hlt'
      let t₀ : ℝ := T₂ + l / 2
      have ht₀_gt : T₂ < t₀ := by dsimp [t₀]; linarith
      have ht₀_S₂ : t₀ ∈ S₂ := by
        refine ⟨hT₂_ge.trans ht₀_gt.le, fun τ hτ ↦ ?_⟩
        rcases lt_or_ge τ T₂ with hτ_lt | hτ_ge
        · exact hIco_sle τ ⟨hτ.1, hτ_lt⟩
        · have hs_mem : τ - T₂ ∈ Icc (-l) l :=
            ⟨by linarith, by dsimp [t₀] at hτ; linarith [hτ.2]⟩
          simpa [φ.map_zero_apply, add_sub_cancel] using hl_sle (τ - T₂) hs_mem
      exact not_lt_of_ge (le_csSup hbdd ht₀_S₂) ht₀_gt
  · refine ⟨y, hy_pos, fun t ht ↦ ?_⟩
    rcases le_or_gt t T_tilde with hle | hgt
    · exact hy_sle_Ioc t ⟨ht, hle⟩
    · rw [not_bddAbove_iff] at hbdd
      obtain ⟨t', ht'S₂, htt'⟩ := hbdd t
      exact ht'S₂.2 t ⟨hgt.le, htt'.le⟩

/-- **Proposition `\ref{pseudoorder-orbit}`**: if $x \in \mathcal{R}(\varphi)$ has a pseudo-ordered
orbit (there exists $T > 0$ with $x <_M \varphi_T(x)$ or $\varphi_T(x) <_M x$), then any two
points $y_1, y_2 \in \omega_\varphi(x)$ satisfy both $y_1 \le_M y_2$ and $y_2 \le_M y_1$. In
particular, $\omega_\varphi(x)$ is ordered. -/
theorem omegaLimitPt_mutual_conalLe_of_pseudoordered
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ)
    {T : ℝ} (hT : 0 < T) (hord : ConalLt C x (φ T x) ∨ ConalLt C (φ T x) x) :
    ∀ y₁ ∈ φ.omegaLimitPt x, ∀ y₂ ∈ φ.omegaLimitPt x, ConalLe C y₁ y₂ := by
  have hy_fwd_bwd :
      (∃ y ∈ posSemiorbit φ x, ∀ t : ℝ, 0 < t → ConalSLe C y (φ t y)) ∨
      (∃ y ∈ posSemiorbit φ x, ∀ t : ℝ, 0 < t → ConalSLe C (φ t y) y) := by
    rcases hord with hlt | hlt
    · exact Or.inl (pseudoordered_posSemiorbit_stronglyOrdered_fwd hs hx hT hlt)
    · exact Or.inr (pseudoordered_posSemiorbit_stronglyOrdered_bwd hs hx hT hlt)
  have h_ω : ∀ {y : M}, y ∈ posSemiorbit φ x → φ.omegaLimitPt x = φ.omegaLimitPt y := by
    rintro y ⟨s, -, rfl⟩
    exact (φ.omegaLimitPt_apply s x).symm
  rcases hy_fwd_bwd with ⟨y, hy, hstr⟩ | ⟨y, hy, hstr⟩
  · have hpos_ord : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ < t₂ → ConalSLe C (φ t₁ y) (φ t₂ y) := by
      intro t₁ t₂ ht₁ ht₁₂
      have ht_pos : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
      have h := hs.mem_chronologicalFuture_flow_of_mem (hstr (t₂ - t₁) ht_pos) ht₁
      change ConalSLe C (φ t₁ y) (φ t₁ (φ (t₂ - t₁) y)) at h
      rw [← φ.map_add, add_comm t₁ (t₂ - t₁), sub_add_cancel] at h
      exact h
    intro y₁ hy₁ y₂ hy₂
    rw [h_ω hy] at hy₁ hy₂
    obtain ⟨t₁, _, ht₁_top, ht₁_tend⟩ := exists_seq_tendsto_of_mem_omegaLimitPt φ hy₁
    obtain ⟨t₂, _, ht₂_top, ht₂_tend⟩ := exists_seq_tendsto_of_mem_omegaLimitPt φ hy₂
    have hchoose : ∀ k : ℕ, ∃ l : ℕ, max 0 (t₁ k) < t₂ l := fun k ↦
      (ht₂_top.eventually_gt_atTop (max 0 (t₁ k))).exists
    choose l hl using hchoose
    have ht₁_pos : ∀ᶠ k in atTop, 0 ≤ t₁ k := ht₁_top.eventually_ge_atTop 0
    obtain ⟨K, hK⟩ := eventually_atTop.mp ht₁_pos
    have htend1 : Tendsto (fun k ↦ φ (t₁ (k + K)) y) atTop (𝓝 y₁) :=
      ht₁_tend.comp (tendsto_add_atTop_nat K)
    have hl_top : Tendsto (fun k ↦ l (k + K)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      have ht2_bdd : ∃ B : ℝ, ∀ j < N, t₂ j ≤ B := by
        by_cases hN0 : N = 0
        · exact ⟨0, fun j hj ↦ absurd (hN0 ▸ hj) (Nat.not_lt_zero j)⟩
        · obtain ⟨B, hB⟩ := ((Finset.range N).image t₂).bddAbove
          exact ⟨B, fun j hj ↦ hB (Finset.mem_image_of_mem t₂ (Finset.mem_range.mpr hj))⟩
      obtain ⟨B, hB⟩ := ht2_bdd
      obtain ⟨M₁, hM₁⟩ := tendsto_atTop_atTop.mp ht₁_top (max B 0 + 1)
      refine ⟨M₁, fun k hk ↦ ?_⟩
      by_contra hlt_N
      push Not at hlt_N
      have h1 : B < t₁ (k + K) := by
        have hm := hM₁ (k + K) (hk.trans (Nat.le_add_right k K))
        exact lt_of_le_of_lt (le_max_left B 0) (by linarith)
      have h2 := hl (k + K)
      have h3 := hB (l (k + K)) hlt_N
      linarith [le_max_right 0 (t₁ (k + K))]
    have htend2 : Tendsto (fun k ↦ φ (t₂ (l (k + K))) y) atTop (𝓝 y₂) :=
      ht₂_tend.comp hl_top
    refine hs.hQuasiClosed htend1 htend2 fun k ↦ ?_
    exact hpos_ord (hK (k + K) (Nat.le_add_left K k))
      ((le_max_right 0 (t₁ (k + K))).trans_lt (hl (k + K)))
  · have hpos_ord : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ < t₂ → ConalSLe C (φ t₂ y) (φ t₁ y) := by
      intro t₁ t₂ ht₁ ht₁₂
      have ht_pos : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
      have h := hs.mem_chronologicalPast_flow_of_mem (hstr (t₂ - t₁) ht_pos) ht₁
      change ConalSLe C (φ t₁ (φ (t₂ - t₁) y)) (φ t₁ y) at h
      rw [← φ.map_add, add_comm t₁ (t₂ - t₁), sub_add_cancel] at h
      exact h
    intro y₁ hy₁ y₂ hy₂
    rw [h_ω hy] at hy₁ hy₂
    obtain ⟨t₁, _, ht₁_top, ht₁_tend⟩ := exists_seq_tendsto_of_mem_omegaLimitPt φ hy₁
    obtain ⟨t₂, _, ht₂_top, ht₂_tend⟩ := exists_seq_tendsto_of_mem_omegaLimitPt φ hy₂
    have hchoose : ∀ k : ℕ, ∃ l : ℕ, max 0 (t₂ k) < t₁ l := fun k ↦
      (ht₁_top.eventually_gt_atTop (max 0 (t₂ k))).exists
    choose l hl using hchoose
    have ht₂_pos : ∀ᶠ k in atTop, 0 ≤ t₂ k := ht₂_top.eventually_ge_atTop 0
    obtain ⟨K, hK⟩ := eventually_atTop.mp ht₂_pos
    have htend2 : Tendsto (fun k ↦ φ (t₂ (k + K)) y) atTop (𝓝 y₂) :=
      ht₂_tend.comp (tendsto_add_atTop_nat K)
    have hl_top : Tendsto (fun k ↦ l (k + K)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      have ht1_bdd : ∃ B : ℝ, ∀ j < N, t₁ j ≤ B := by
        by_cases hN0 : N = 0
        · exact ⟨0, fun j hj ↦ absurd (hN0 ▸ hj) (Nat.not_lt_zero j)⟩
        · obtain ⟨B, hB⟩ := ((Finset.range N).image t₁).bddAbove
          exact ⟨B, fun j hj ↦ hB (Finset.mem_image_of_mem t₁ (Finset.mem_range.mpr hj))⟩
      obtain ⟨B, hB⟩ := ht1_bdd
      obtain ⟨M₁, hM₁⟩ := tendsto_atTop_atTop.mp ht₂_top (max B 0 + 1)
      refine ⟨M₁, fun k hk ↦ ?_⟩
      by_contra hlt_N
      push Not at hlt_N
      have h1 : B < t₂ (k + K) := by
        have hm := hM₁ (k + K) (hk.trans (Nat.le_add_right k K))
        exact lt_of_le_of_lt (le_max_left B 0) (by linarith)
      have h2 := hl (k + K)
      have h3 := hB (l (k + K)) hlt_N
      linarith [le_max_right 0 (t₂ (k + K))]
    have htend1 : Tendsto (fun k ↦ φ (t₁ (l (k + K))) y) atTop (𝓝 y₁) :=
      ht₁_tend.comp hl_top
    refine hs.hQuasiClosed htend1 htend2 fun k ↦ ?_
    exact hpos_ord (hK (k + K) (Nat.le_add_left K k))
      ((le_max_right 0 (t₂ (k + K))).trans_lt (hl (k + K)))

/-- **Proposition `\ref{pseudoorder-orbit}` (orderedness)**: if $x \in \mathcal{R}(\varphi)$ has
a pseudo-ordered orbit, then $\omega_\varphi(x)$ is conal ordered. -/
theorem omegaLimitPt_isConalOrderedSet_of_pseudoordered
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ)
    {T : ℝ} (hT : 0 < T) (hord : ConalLt C x (φ T x) ∨ ConalLt C (φ T x) x) :
    IsConalOrderedSet C (φ.omegaLimitPt x) := by
  intro y₁ y₂ hy₁ hy₂ _
  exact Or.inl (hs.omegaLimitPt_mutual_conalLe_of_pseudoordered hx hT hord y₁ hy₁ y₂ hy₂)

/-- **Proposition `\ref{notin}`**: if $z \in \mathcal{R}(\varphi)$ and
$z \in (\partial I^+(x) \cup \partial I^-(x)) \setminus \{x\}$, then $x \notin \omega_\varphi(z)$.
-/
theorem notMem_omegaLimitPt_of_mem_chronologicalBoundary
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x z : M} (hz : z ∈ recurrentSet φ)
    (hbd : z ∈ chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x)
    (hne : z ≠ x) :
    x ∉ φ.omegaLimitPt z := by
  intro hxω
  have h1ω : φ 1 x ∈ φ.omegaLimitPt z := φ.isInvariant_omegaLimitPt z 1 hxω
  have h1_ne : φ 1 x ≠ φ 1 z := (φ.toHomeomorph 1).injective.ne hne.symm
  have hcl := mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1ω)
  have hxz_mutual : ∀ y₁ ∈ φ.omegaLimitPt z, ∀ y₂ ∈ φ.omegaLimitPt z, ConalLe C y₁ y₂ := by
    rcases hbd with hbd_f | hbd_p
    · have hlt : ConalLt C x z :=
        conalLt_of_mem_chronologicalFutureBoundary hs.hQuasiClosed hbd_f hne
      have hsle : ConalSLe C (φ 1 x) (φ 1 z) := hs.conalSLe_flow hlt zero_lt_one
      obtain ⟨U, _, hU, _, hxU, hzV, hsub⟩ :=
        exists_nhds_conalSLe_of_conalSLe hs.hSolid hs.isContinuous hsle
      have hU' : U ∩ {φ 1 z}ᶜ ∈ 𝓝 (φ 1 x) :=
        (hU.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hxU, h1_ne⟩
      obtain ⟨t₁, ht₁_ge, ht₁_mem⟩ := frequently_atTop.mp (hcl _ hU') (2 : ℝ)
      have htz_sle : ConalSLe C (φ t₁ z) (φ 1 z) := hsub (φ t₁ z) ht₁_mem.1 (φ 1 z) hzV
      have hT_pos : 0 < t₁ - 1 := by linarith
      have hlt_0 : ConalLt C (φ (t₁ - 1) (φ 1 z)) (φ 1 z) := by
        simpa [← φ.map_add, sub_add_cancel] using ⟨htz_sle.conalLe, ht₁_mem.2⟩
      have h1z_rec : φ 1 z ∈ recurrentSet φ := (isRecurrentPt_apply_iff φ 1 z).mpr hz
      have hmut := hs.omegaLimitPt_mutual_conalLe_of_pseudoordered h1z_rec hT_pos (Or.inr hlt_0)
      simpa [φ.omegaLimitPt_apply] using hmut
    · have hlt : ConalLt C z x :=
        conalLt_of_mem_chronologicalPastBoundary hs.hQuasiClosed hbd_p hne
      have hsle : ConalSLe C (φ 1 z) (φ 1 x) := hs.conalSLe_flow hlt zero_lt_one
      obtain ⟨_, V, _, hV, hzU, hxV, hsub⟩ :=
        exists_nhds_conalSLe_of_conalSLe hs.hSolid hs.isContinuous hsle
      have hV' : V ∩ {φ 1 z}ᶜ ∈ 𝓝 (φ 1 x) :=
        (hV.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hxV, h1_ne⟩
      obtain ⟨t₁, ht₁_ge, ht₁_mem⟩ := frequently_atTop.mp (hcl _ hV') (2 : ℝ)
      have hzt_sle : ConalSLe C (φ 1 z) (φ t₁ z) := hsub (φ 1 z) hzU (φ t₁ z) ht₁_mem.1
      have hT_pos : 0 < t₁ - 1 := by linarith
      have hlt_0 : ConalLt C (φ 1 z) (φ (t₁ - 1) (φ 1 z)) := by
        simpa [← φ.map_add, sub_add_cancel] using ⟨hzt_sle.conalLe, fun h ↦ ht₁_mem.2 h.symm⟩
      have h1z_rec : φ 1 z ∈ recurrentSet φ := (isRecurrentPt_apply_iff φ 1 z).mpr hz
      have hmut := hs.omegaLimitPt_mutual_conalLe_of_pseudoordered h1z_rec hT_pos (Or.inl hlt_0)
      simpa [φ.omegaLimitPt_apply] using hmut
  rcases hbd with hbd_f | hbd_p
  · have hne' : φ (-1 : ℝ) x ≠ φ (-1 : ℝ) z := (φ.toHomeomorph (-1)).injective.ne hne.symm
    have hm1_x : φ (-1 : ℝ) x ∈ φ.omegaLimitPt z := φ.isInvariant_omegaLimitPt z (-1) hxω
    have hm1_z : φ (-1 : ℝ) z ∈ φ.omegaLimitPt z := φ.isInvariant_omegaLimitPt z (-1) hz
    have hm1_lt : ConalLt C (φ (-1 : ℝ) x) (φ (-1 : ℝ) z) :=
      ⟨hxz_mutual _ hm1_x _ hm1_z, hne'⟩
    have h_sle : ConalSLe C x z := by
      simpa [← φ.map_add, add_neg_cancel, φ.map_zero_apply] using
        hs.conalSLe_flow hm1_lt zero_lt_one
    exact hbd_f.2 h_sle
  · have hne' : φ (-1 : ℝ) z ≠ φ (-1 : ℝ) x := (φ.toHomeomorph (-1)).injective.ne hne
    have hm1_x : φ (-1 : ℝ) x ∈ φ.omegaLimitPt z := φ.isInvariant_omegaLimitPt z (-1) hxω
    have hm1_z : φ (-1 : ℝ) z ∈ φ.omegaLimitPt z := φ.isInvariant_omegaLimitPt z (-1) hz
    have hm1_lt : ConalLt C (φ (-1 : ℝ) z) (φ (-1 : ℝ) x) :=
      ⟨hxz_mutual _ hm1_z _ hm1_x, hne'⟩
    have h_sle : ConalSLe C z x := by
      simpa [← φ.map_add, add_neg_cancel, φ.map_zero_apply] using
        hs.conalSLe_flow hm1_lt zero_lt_one
    exact hbd_p.2 h_sle

/-- **Proposition `\ref{ou}`**: for any recurrent point $x \in \mathcal{R}(\varphi)$, its
$\omega$-limit set $\omega_\varphi(x)$ is either strongly ordered or unordered. -/
theorem omegaLimitPt_stronglyOrdered_or_unordered
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ) :
    IsStronglyConalOrderedSet C (φ.omegaLimitPt x) ∨
      IsConalUnorderedSet C (φ.omegaLimitPt x) := by
  by_cases hun : IsConalUnorderedSet C (φ.omegaLimitPt x)
  · exact Or.inr hun
  left
  rw [isConalUnorderedSet_iff] at hun
  push Not at hun
  obtain ⟨a, b, ha, hb, hab_ne, hab_ord⟩ := hun
  have hab_lt : ConalLt C a b ∨ ConalLt C b a := by
    by_cases h1 : ConalLe C a b
    · exact Or.inl ⟨h1, hab_ne⟩
    · exact Or.inr ⟨hab_ord h1, hab_ne.symm⟩
  have h1_sle : ConalSLe C (φ 1 a) (φ 1 b) ∨ ConalSLe C (φ 1 b) (φ 1 a) :=
    hab_lt.imp (fun h ↦ hs.conalSLe_flow h zero_lt_one)
      (fun h ↦ hs.conalSLe_flow h zero_lt_one)
  have h1_ne : φ 1 a ≠ φ 1 b := (φ.toHomeomorph 1).injective.ne hab_ne
  obtain ⟨S₁, S₂, hS₁_open, hS₂_open, haS₁, hbS₂, hdisj⟩ := t2_separation h1_ne
  have h_pos_ord : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ ≠ t₂ ∧ φ t₁ x ≠ φ t₂ x ∧
      (ConalLe C (φ t₁ x) (φ t₂ x) ∨ ConalLe C (φ t₂ x) (φ t₁ x)) := by
    have h1a_ω : φ 1 a ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x 1 ha
    have h1b_ω : φ 1 b ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x 1 hb
    rcases h1_sle with h | h
    · obtain ⟨U, V, hU, hV, haU, hbV, hsub⟩ :=
        exists_nhds_conalSLe_of_conalSLe hs.hSolid hs.isContinuous h
      obtain ⟨t₁, ht₁_ge, ht₁_mem⟩ := frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1a_ω)
          (U ∩ S₁) ((hU.inter hS₁_open).mem_nhds ⟨haU, haS₁⟩)) (0 : ℝ)
      obtain ⟨t₂, ht₂_ge, ht₂_mem⟩ := frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1b_ω)
          (V ∩ S₂) ((hV.inter hS₂_open).mem_nhds ⟨hbV, hbS₂⟩)) (t₁ + 1)
      have hne_pt : φ t₁ x ≠ φ t₂ x :=
        fun heq ↦ disjoint_left.mp hdisj ht₁_mem.2 (heq ▸ ht₂_mem.2)
      exact ⟨t₁, t₂, ht₁_ge, by linarith, by linarith, hne_pt,
        Or.inl (hsub (φ t₁ x) ht₁_mem.1 (φ t₂ x) ht₂_mem.1).conalLe⟩
    · obtain ⟨U, V, hU, hV, hbU, haV, hsub⟩ :=
        exists_nhds_conalSLe_of_conalSLe hs.hSolid hs.isContinuous h
      obtain ⟨t₂, ht₂_ge, ht₂_mem⟩ := frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1b_ω)
          (U ∩ S₂) ((hU.inter hS₂_open).mem_nhds ⟨hbU, hbS₂⟩)) (0 : ℝ)
      obtain ⟨t₁, ht₁_ge, ht₁_mem⟩ := frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1a_ω)
          (V ∩ S₁) ((hV.inter hS₁_open).mem_nhds ⟨haV, haS₁⟩)) (t₂ + 1)
      have hne_pt : φ t₁ x ≠ φ t₂ x :=
        fun heq ↦ disjoint_left.mp hdisj ht₁_mem.2 (heq ▸ ht₂_mem.2)
      exact ⟨t₁, t₂, by linarith, ht₂_ge, by linarith, hne_pt,
        Or.inr (hsub (φ t₂ x) ht₂_mem.1 (φ t₁ x) ht₁_mem.1).conalLe⟩
  obtain ⟨t₁, t₂, _, _, ht_ne, hne_pt, h_le_t⟩ := h_pos_ord
  have hmutual : ∀ y₁ ∈ φ.omegaLimitPt x, ∀ y₂ ∈ φ.omegaLimitPt x, ConalLe C y₁ y₂ := by
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have ht1_rec : φ t₁ x ∈ recurrentSet φ := (isRecurrentPt_apply_iff φ t₁ x).mpr hx
      have hT_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
      have h_pseudo : ConalLt C (φ t₁ x) (φ (t₂ - t₁) (φ t₁ x)) ∨
          ConalLt C (φ (t₂ - t₁) (φ t₁ x)) (φ t₁ x) := by
        rw [← φ.map_add, sub_add_cancel]
        rcases h_le_t with h12 | h21
        · exact Or.inl ⟨h12, hne_pt⟩
        · exact Or.inr ⟨h21, hne_pt.symm⟩
      have hmut := hs.omegaLimitPt_mutual_conalLe_of_pseudoordered ht1_rec hT_pos h_pseudo
      simpa [φ.omegaLimitPt_apply] using hmut
    · have ht2_rec : φ t₂ x ∈ recurrentSet φ := (isRecurrentPt_apply_iff φ t₂ x).mpr hx
      have hT_pos : 0 < t₁ - t₂ := sub_pos.mpr hgt
      have h_pseudo : ConalLt C (φ t₂ x) (φ (t₁ - t₂) (φ t₂ x)) ∨
          ConalLt C (φ (t₁ - t₂) (φ t₂ x)) (φ t₂ x) := by
        rw [← φ.map_add, sub_add_cancel]
        rcases h_le_t with h12 | h21
        · exact Or.inr ⟨h12, hne_pt⟩
        · exact Or.inl ⟨h21, hne_pt.symm⟩
      have hmut := hs.omegaLimitPt_mutual_conalLe_of_pseudoordered ht2_rec hT_pos h_pseudo
      simpa [φ.omegaLimitPt_apply] using hmut
  intro y₁ y₂ hy₁ hy₂ hne
  have hm1_y₁ : φ (-1 : ℝ) y₁ ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x (-1) hy₁
  have hm1_y₂ : φ (-1 : ℝ) y₂ ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x (-1) hy₂
  have hm1_ne : φ (-1 : ℝ) y₁ ≠ φ (-1 : ℝ) y₂ := (φ.toHomeomorph (-1)).injective.ne hne
  have hsle : ConalSLe C y₁ y₂ := by
    have h := hs.conalSLe_flow ⟨hmutual _ hm1_y₁ _ hm1_y₂, hm1_ne⟩ zero_lt_one
    simpa [← φ.map_add, add_neg_cancel, φ.map_zero_apply] using h
  exact Or.inl hsle

end OmegaLimitOrder

end IsHomogeneousSDPSystem

end Papers.arxiv_2608_14980

end
