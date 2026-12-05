module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2606_23351.Preliminary

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Split Profile Continuity and Threshold Split-Partition (Claim 3.6)

Formalization of the continuity of $s(\beta)$ on $[0, 1]$ and the canonical clique--tail split
partition of finite threshold graphs (`\label{fact:threshold-exact-count}`, Claim 3.6) in
Section 3.3 of `arXiv:2606.23351` (*Fixed-density profiles for the semi-induced 4-vertex star* by
Jinghua Deng and Jianfeng Hou) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_23351.mem_splitFeasibleSet_iff_jBeta`, `splitProfile_nonneg`,
  `splitProfile_le_two_mul`, `continuousOn_splitProfile`: one-parameter characterization of
  `splitFeasibleSet β` for $\beta \in (0, 1]$ over $J_\beta$ and continuity of $s(\beta)$ on
  $[0, 1]$.
* `Papers.arxiv_2606_23351.thresholdDegreeOrder`, `thresholdAdjCutSet`, `thresholdCliqueSize`,
  `thresholdTailSize`, `thresholdCliqueVert`, `thresholdTailVert`, `thresholdCliqueSet`,
  `thresholdTailSet`, `thresholdTailDeg`: canonical split-partition of a threshold graph into a
  clique $K$ of size $t$ and an independent tail $T$ of size $s = n - t$.
* `Papers.arxiv_2606_23351.threshold_exact_s21Count`, `threshold_twice_edge_card`: Claim 3.6 exact
  $N(S_{2,1}, G)$ and $2 e(G)$ formulas for finite threshold graphs.

## Source correspondence

* `main.tex`:
  * Section 3.3 (`\label{subsec:prove-lemma3.3}`, lines 1099--1175):
    * Canonical threshold split-partition and Claim 3.6 (`\label{fact:threshold-exact-count}`,
      `\eqref{eq:threshold-exact-upper}`, `\eqref{eq:threshold-edge-upper}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 1. Continuity of the Split-Graph Profile $s(\beta)$ on $[0, 1]$ -/

private lemma zBeta_pos_of_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : 0 < zBeta β := by
  rw [zBeta_apply]
  have hs_sq : (√(1 - β)) ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  have hs_lt1 : √(1 - β) < 1 := by
    by_contra! hge
    nlinarith
  linarith

private lemma zBeta_le_sqrt_local {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : zBeta β ≤ √β := by
  rw [zBeta_apply]
  have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
  have hsq : (√β) ^ 2 = β := Real.sq_sqrt hβ.1
  have hs1 : √β ≤ 1 := by nlinarith [hβ.2]
  have hsqrt : 1 - √β ≤ √(1 - β) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

private lemma image_param_eq_jBeta_local {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    (fun t : ℝ ↦ (1 - t) * zBeta β + t * √β) '' Set.Icc 0 1 = jBeta β := by
  have hle : zBeta β ≤ √β := zBeta_le_sqrt_local hβ
  ext y
  simp only [Set.mem_image, Set.mem_Icc, mem_jBeta_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [zBeta_apply] at hle ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hy_lo, hy_hi⟩
    rw [← zBeta_apply] at hy_lo
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · refine ⟨(y - zBeta β) / (√β - zBeta β), ?_, ?_⟩
      · have hpos : 0 < √β - zBeta β := by linarith
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · have hne : √β - zBeta β ≠ 0 := by linarith
        field_simp
        ring

/-- For $\beta \in (0, 1]$, a pair $(x, y)$ belongs to `splitFeasibleSet β` if and only if
$y \in J_\beta = [1 - \sqrt{1 - \beta}, \sqrt{\beta}]$ and $x = (\beta - y^2) / (2y)$. -/
theorem mem_splitFeasibleSet_iff_jBeta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {p : ℝ × ℝ} :
    p ∈ splitFeasibleSet β ↔ p.2 ∈ jBeta β ∧ p.1 = (β - p.2 ^ 2) / (2 * p.2) := by
  rw [mem_splitFeasibleSet_iff, mem_jBeta_iff]
  have hsq_b : (√β) ^ 2 = β := Real.sq_sqrt hβ0.le
  have hsq_1b : (√(1 - β)) ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  constructor
  · rintro ⟨hx0, hy0, hxy1, hquad⟩
    have hy_pos : 0 < p.2 := by
      rcases eq_or_lt_of_le hy0 with h0 | hpos
      · exfalso
        rw [← h0] at hquad
        linarith
      · exact hpos
    have hy_le_sqrt : p.2 ≤ √β := by
      have hle : p.2 ^ 2 ≤ β := by nlinarith [mul_nonneg hx0 hy0]
      exact Real.le_sqrt_of_sq_le hle
    have h1y_le : 1 - p.2 ≤ √(1 - β) := by
      have hle : (1 - p.2) ^ 2 ≤ 1 - β := by nlinarith
      exact Real.le_sqrt_of_sq_le hle
    have hx_eq : p.1 = (β - p.2 ^ 2) / (2 * p.2) := by
      have h2y_ne : 2 * p.2 ≠ 0 := by positivity
      field_simp
      linarith
    exact ⟨⟨by linarith, hy_le_sqrt⟩, hx_eq⟩
  · rintro ⟨⟨hy_lo, hy_hi⟩, hx_eq⟩
    have hz_pos : 0 < zBeta β := zBeta_pos_of_pos hβ0 hβ1
    rw [zBeta_apply] at hz_pos
    have hy_pos : 0 < p.2 := by linarith
    have hs_le1 : √β ≤ 1 := by
      have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
      nlinarith
    have hy_sq_le : p.2 ^ 2 ≤ β := by nlinarith
    have h1y_nn : 0 ≤ 1 - p.2 := by linarith
    have h1y_le : 1 - p.2 ≤ √(1 - β) := by linarith
    have h1y_sq : (1 - p.2) ^ 2 ≤ 1 - β := by
      nlinarith [Real.sqrt_nonneg (1 - β)]
    have h2y_pos : 0 < 2 * p.2 := by positivity
    have h2y_ne : 2 * p.2 ≠ 0 := h2y_pos.ne'
    refine ⟨?_, hy_pos.le, ?_, ?_⟩
    · rw [hx_eq]
      exact div_nonneg (by linarith) h2y_pos.le
    · rw [hx_eq]
      have hsum : (β - p.2 ^ 2) / (2 * p.2) + p.2 = (β + p.2 ^ 2) / (2 * p.2) := by
        field_simp
        ring
      rw [hsum, div_le_one h2y_pos]
      nlinarith
    · rw [hx_eq]
      field_simp
      ring

/-- Nonnegativity $0 \le s(\beta)$ of the split profile on $[0, 1]$. -/
theorem splitProfile_nonneg {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : 0 ≤ splitProfile β := by
  have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
  have hs1 : √β ≤ 1 := by nlinarith [Real.sq_sqrt hβ.1, hβ.2]
  have hqc : 0 ≤ quasiCliqueProfile β := by
    rw [quasiCliqueProfile_apply]
    have h1s : 0 ≤ 1 - √β := by linarith
    positivity
  exact hqc.trans (quasiCliqueProfile_le_splitProfile hβ)

/-- Linear upper bound $s(\beta) \le 2\beta$ on $[0, 1]$. -/
theorem splitProfile_le_two_mul {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : splitProfile β ≤ 2 * β := by
  refine splitProfile_le_of_forall hβ fun p hp ↦ ?_
  rw [mem_splitFeasibleSet_iff] at hp
  rcases hp with ⟨hx0, hy0, hxy1, hquad⟩
  rw [splitObj_apply]
  have hxy_le : p.1 * p.2 ≤ β := by nlinarith [sq_nonneg p.2, mul_nonneg hx0 hy0]
  have hy_xy_le : p.2 * (p.1 + p.2) ≤ β := by nlinarith [mul_nonneg hx0 hy0]
  have hy_1y : p.2 * (1 - p.2) ≤ 1 := by nlinarith [sq_nonneg p.2]
  have hxy_1xy : (p.1 + p.2) * (1 - p.1 - p.2) ≤ 1 := by nlinarith [sq_nonneg (p.1 + p.2)]
  have ht1 : p.1 * p.2 ^ 2 * (1 - p.2) ≤ β := by
    calc
      p.1 * p.2 ^ 2 * (1 - p.2) = (p.1 * p.2) * (p.2 * (1 - p.2)) := by ring
      _ ≤ β * 1 := mul_le_mul hxy_le hy_1y (by nlinarith) hβ.1
      _ = β := mul_one β
  have ht2 : p.2 * (p.1 + p.2) ^ 2 * (1 - p.1 - p.2) ≤ β := by
    calc
      p.2 * (p.1 + p.2) ^ 2 * (1 - p.1 - p.2)
        = (p.2 * (p.1 + p.2)) * ((p.1 + p.2) * (1 - p.1 - p.2)) := by ring
      _ ≤ β * 1 := mul_le_mul hy_xy_le hxy_1xy (by nlinarith) hβ.1
      _ = β := mul_one β
  linarith

private lemma continuousOn_splitProfile_Icc_of_pos {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn splitProfile (Set.Icc a 1) := by
  let yt : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) * zBeta p.1 + p.2 * √p.1
  let xt : ℝ × ℝ → ℝ := fun p ↦ (p.1 - yt p ^ 2) / (2 * yt p)
  let F : ℝ × ℝ → ℝ := fun p ↦ splitObj (xt p) (yt p)
  let K : Set (ℝ × ℝ) := Set.Icc a 1 ×ˢ Set.Icc 0 1
  have hyt_mem : ∀ p ∈ K, yt p ∈ jBeta p.1 := by
    intro p ⟨hp1, hp2⟩
    have hp1' : p.1 ∈ Set.Icc 0 1 := ⟨ha0.le.trans hp1.1, hp1.2⟩
    rw [← image_param_eq_jBeta_local hp1']
    exact ⟨p.2, hp2, rfl⟩
  have hyt_pos : ∀ p ∈ K, 0 < yt p := by
    intro p hp
    have hz_pos : 0 < zBeta p.1 := zBeta_pos_of_pos (lt_of_lt_of_le ha0 hp.1.1) hp.1.2
    have hmem := (mem_jBeta_iff.mp (hyt_mem p hp)).1
    rw [← zBeta_apply] at hmem
    linarith
  have hden_ne : ∀ p ∈ K, 2 * yt p ≠ 0 := fun p hp ↦ (mul_pos two_pos (hyt_pos p hp)).ne'
  have hpair_mem : ∀ p ∈ K, (xt p, yt p) ∈ splitFeasibleSet p.1 := by
    intro p hp
    rw [mem_splitFeasibleSet_iff_jBeta (lt_of_lt_of_le ha0 hp.1.1) hp.1.2]
    exact ⟨hyt_mem p hp, rfl⟩
  have hyt_cont : Continuous yt := by
    have heq : yt = fun p : ℝ × ℝ ↦ (1 - p.2) * (1 - √(1 - p.1)) + p.2 * √p.1 := by
      funext p
      simp [yt, zBeta_apply]
    rw [heq]
    fun_prop
  have hxt_cont : ContinuousOn xt K :=
    (continuousOn_fst.sub (hyt_cont.continuousOn.pow 2)).div
      (continuousOn_const.mul hyt_cont.continuousOn) hden_ne
  have hF_cont : ContinuousOn F K := by
    have heq : F = fun p : ℝ × ℝ ↦
        xt p * yt p ^ 2 * (1 - yt p) + yt p * (xt p + yt p) ^ 2 * (1 - xt p - yt p) := by
      funext p
      exact splitObj_apply (xt p) (yt p)
    rw [heq]
    exact (((hxt_cont.mul (hyt_cont.continuousOn.pow 2)).mul
      (continuousOn_const.sub hyt_cont.continuousOn)).add
      ((hyt_cont.continuousOn.mul ((hxt_cont.add hyt_cont.continuousOn).pow 2)).mul
        ((continuousOn_const.sub hxt_cont).sub hyt_cont.continuousOn)))
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF_uc : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hF_cont
  rw [Metric.continuousOn_iff]
  intro β₁ hβ₁ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hF_uc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun β₂ hβ₂ hdist ↦ ?_⟩
  have hstep : ∀ {u v : ℝ}, u ∈ Set.Icc a 1 → v ∈ Set.Icc a 1 → dist u v < δ →
      splitProfile u ≤ splitProfile v + ε / 2 := by
    intro u v hu hv huv
    have hu' : u ∈ Set.Icc 0 1 := ⟨ha0.le.trans hu.1, hu.2⟩
    refine splitProfile_le_of_forall hu' fun p hp ↦ ?_
    obtain ⟨hyp_mem, hxp_eq⟩ :=
      (mem_splitFeasibleSet_iff_jBeta (lt_of_lt_of_le ha0 hu.1) hu.2).mp hp
    rw [← image_param_eq_jBeta_local hu'] at hyp_mem
    obtain ⟨t, ht, hyt_eq⟩ := hyp_mem
    have hpu : (u, t) ∈ K := ⟨hu, ht⟩
    have hpv : (v, t) ∈ K := ⟨hv, ht⟩
    have hd_prod : dist (u, t) (v, t) < δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using huv
    have hclose : dist (F (u, t)) (F (v, t)) < ε / 2 := huc (u, t) hpu (v, t) hpv hd_prod
    have hFu : F (u, t) = splitObj p.1 p.2 := by
      change splitObj (xt (u, t)) (yt (u, t)) = splitObj p.1 p.2
      have hyt_u : yt (u, t) = p.2 := hyt_eq
      have hxt_u : xt (u, t) = p.1 := by
        dsimp [xt]
        rw [hyt_u, hxp_eq]
      rw [hxt_u, hyt_u]
    have hFv_le : F (v, t) ≤ splitProfile v := le_splitProfile_of_mem (hpair_mem (v, t) hpv)
    rw [hFu, Real.dist_eq] at hclose
    linarith [abs_lt.mp hclose]
  have h1 : splitProfile β₂ ≤ splitProfile β₁ + ε / 2 := hstep hβ₂ hβ₁ hdist
  have h2 : splitProfile β₁ ≤ splitProfile β₂ + ε / 2 := hstep hβ₁ hβ₂ (by rwa [dist_comm])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The split-graph upper profile $s(\beta)$ is continuous on $[0, 1]$. -/
theorem continuousOn_splitProfile : ContinuousOn splitProfile (Set.Icc 0 1) := by
  intro β₀ hβ₀
  rcases eq_or_lt_of_le hβ₀.1 with rfl | hβ₀_pos
  · rw [ContinuousWithinAt, splitProfile_zero]
    have h2_lim : Tendsto (fun β : ℝ ↦ 2 * β) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
      have hcont : Continuous (fun β : ℝ ↦ 2 * β) := by fun_prop
      have hcw : Tendsto (fun β : ℝ ↦ 2 * β) (𝓝[Set.Icc 0 1] 0) (𝓝 ((fun β : ℝ ↦ 2 * β) 0)) :=
        hcont.continuousWithinAt
      simpa only [mul_zero] using hcw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact splitProfile_nonneg hβ
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact splitProfile_le_two_mul hβ
  · have ha0 : 0 < β₀ / 2 := half_pos hβ₀_pos
    have hβ₀_a : β₀ ∈ Set.Icc (β₀ / 2) 1 := ⟨by linarith, hβ₀.2⟩
    have hcont_a := continuousOn_splitProfile_Icc_of_pos ha0 β₀ hβ₀_a
    refine hcont_a.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioi (β₀ / 2), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith), ?_⟩
    rintro x ⟨hx_gt, hx_icc⟩
    exact ⟨le_of_lt hx_gt, hx_icc.2⟩

/-! ### 2. Split-Partition of Threshold Graphs and Claim 3.6 -/

/-- Canonical degree-nonincreasing vertex enumeration $w : \mathrm{Fin}\,|V| \simeq V$ of a finite
simple graph $G$. -/
noncomputable def thresholdDegreeOrder {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fin (Fintype.card V) ≃ V :=
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  (Tuple.sort (fun i : Fin (Fintype.card V) ↦ Fintype.card V - G.degree (e i))).trans e

theorem thresholdDegreeOrder_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    thresholdDegreeOrder G =
      let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      (Tuple.sort (fun i : Fin (Fintype.card V) ↦ Fintype.card V - G.degree (e i))).trans e := by
  rfl

/-- Vertex degrees along `thresholdDegreeOrder G` are nonincreasing (`Antitone`). -/
theorem degree_thresholdDegreeOrder_antitone {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Antitone (fun i : Fin (Fintype.card V) ↦ G.degree (thresholdDegreeOrder G i)) := by
  intro i j hij
  dsimp only
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let g : Fin (Fintype.card V) → ℕ := fun k ↦ Fintype.card V - G.degree (e k)
  have hmono : g (Tuple.sort g i) ≤ g (Tuple.sort g j) := Tuple.monotone_sort g hij
  have hdi : G.degree (thresholdDegreeOrder G i) < Fintype.card V := G.degree_lt_card_verts _
  have hdj : G.degree (thresholdDegreeOrder G j) < Fintype.card V := G.degree_lt_card_verts _
  change Fintype.card V - G.degree (thresholdDegreeOrder G i) ≤
      Fintype.card V - G.degree (thresholdDegreeOrder G j) at hmono
  omega

/-- In a threshold graph, earlier vertices in `thresholdDegreeOrder G` dominate later vertices. -/
theorem dominates_thresholdDegreeOrder {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) {i j : Fin (Fintype.card V)} (hij : i ≤ j) :
    G.Dominates (thresholdDegreeOrder G j) (thresholdDegreeOrder G i) :=
  hG.dominates_of_degree_le (degree_thresholdDegreeOrder_antitone G hij)

/-- Indices $k \in \{1, \dots, |V| - 1\}$ where consecutive vertices $w_{k-1}, w_k$ in
`thresholdDegreeOrder G` are adjacent. -/
noncomputable def thresholdAdjCutSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset ℕ :=
  let n := Fintype.card V
  let w := thresholdDegreeOrder G
  (Finset.Ico 1 n).filter fun k ↦ ∃ hk : k < n, G.Adj (w ⟨k - 1, by omega⟩) (w ⟨k, hk⟩)

/-- Clique size $t \in \{1, \dots, |V|\}$ of the canonical split-partition of $G$ (`main.tex` lines
1104--1106): largest $t \ge 2$ with $w_{t-1} w_t \in E(G)$, or $1$ if none exists ($0$ when
$V = \emptyset$). -/
noncomputable def thresholdCliqueSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  if hS : (thresholdAdjCutSet G).Nonempty then (thresholdAdjCutSet G).max' hS + 1
  else if 0 < Fintype.card V then 1 else 0

theorem thresholdCliqueSize_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    thresholdCliqueSize G =
      if hS : (thresholdAdjCutSet G).Nonempty then (thresholdAdjCutSet G).max' hS + 1
      else if 0 < Fintype.card V then 1 else 0 := by rfl

/-- For every finite graph $G$, `thresholdCliqueSize G ≤ Fintype.card V`. -/
theorem thresholdCliqueSize_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    thresholdCliqueSize G ≤ Fintype.card V := by
  rw [thresholdCliqueSize_def]
  split_ifs with hS hn
  · have hmem := Finset.max'_mem (thresholdAdjCutSet G) hS
    have hico : (thresholdAdjCutSet G).max' hS ∈ Finset.Ico 1 (Fintype.card V) :=
      (Finset.mem_filter.mp hmem).1
    have hk_lt : (thresholdAdjCutSet G).max' hS < Fintype.card V := (Finset.mem_Ico.mp hico).2
    omega
  · exact hn
  · exact Nat.zero_le _

/-- On a nonempty vertex set, `1 ≤ thresholdCliqueSize G`. -/
theorem thresholdCliqueSize_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    1 ≤ thresholdCliqueSize G := by
  rw [thresholdCliqueSize_def]
  split_ifs with hS
  · omega
  · exact le_rfl

/-- Tail size $s = |V| - t$ of the canonical split-partition of $G$. -/
noncomputable def thresholdTailSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  Fintype.card V - thresholdCliqueSize G

theorem thresholdTailSize_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    thresholdTailSize G = Fintype.card V - thresholdCliqueSize G := by rfl

/-- The $q$-th clique vertex $h_q = w_q$ ($q \in \mathrm{Fin}\,t$) of the canonical split-partition.
-/
noncomputable def thresholdCliqueVert {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : Fin (thresholdCliqueSize G)) : V :=
  thresholdDegreeOrder G ⟨q.1, lt_of_lt_of_le q.isLt (thresholdCliqueSize_le_card G)⟩

theorem thresholdCliqueVert_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : Fin (thresholdCliqueSize G)) :
    thresholdCliqueVert G q =
      thresholdDegreeOrder G ⟨q.1, lt_of_lt_of_le q.isLt (thresholdCliqueSize_le_card G)⟩ := by
  rfl

/-- Index bound $t + i < |V|$ for $i \in \mathrm{Fin}\,s$. -/
theorem thresholdTail_idx_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (thresholdTailSize G)) :
    thresholdCliqueSize G + i.1 < Fintype.card V := by
  have hi : i.1 < Fintype.card V - thresholdCliqueSize G := i.isLt
  have ht : thresholdCliqueSize G ≤ Fintype.card V := thresholdCliqueSize_le_card G
  omega

/-- The $i$-th tail vertex $v_i = w_{t + i}$ ($i \in \mathrm{Fin}\,s$) of the canonical
split-partition. -/
noncomputable def thresholdTailVert {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (thresholdTailSize G)) : V :=
  thresholdDegreeOrder G ⟨thresholdCliqueSize G + i.1, thresholdTail_idx_lt G i⟩

theorem thresholdTailVert_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (thresholdTailSize G)) :
    thresholdTailVert G i =
      thresholdDegreeOrder G ⟨thresholdCliqueSize G + i.1, thresholdTail_idx_lt G i⟩ := by
  rfl

/-- Clique vertex set $K = \{h_1, \dots, h_t\}$ of the canonical split-partition. -/
noncomputable def thresholdCliqueSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Set V :=
  Set.range (thresholdCliqueVert G)

theorem thresholdCliqueSet_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    thresholdCliqueSet G = Set.range (thresholdCliqueVert G) := by rfl

/-- Tail vertex set $T = \{v_1, \dots, v_s\} = V \setminus K$ of the canonical split-partition. -/
noncomputable def thresholdTailSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Set V :=
  Set.range (thresholdTailVert G)

theorem thresholdTailSet_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    thresholdTailSet G = Set.range (thresholdTailVert G) := by rfl

/-- Degree $b_i = d_G(v_i)$ of the $i$-th tail vertex in $G$. -/
noncomputable def thresholdTailDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (thresholdTailSize G)) : ℕ :=
  G.degree (thresholdTailVert G i)

theorem thresholdTailDeg_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    thresholdTailDeg G = fun i ↦ G.degree (thresholdTailVert G i) := by rfl

@[simp, grind =]
theorem thresholdTailDeg_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (thresholdTailSize G)) :
    thresholdTailDeg G i = G.degree (thresholdTailVert G i) := by rfl

/-- In a finite threshold graph, any two distinct vertices in `thresholdCliqueSet G` are adjacent.
-/
theorem thresholdCliqueSet_isClique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) :
    G.IsClique (thresholdCliqueSet G) := by
  rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
  have hq_ne : q₁.1 ≠ q₂.1 := fun h ↦ hne (congrArg (thresholdCliqueVert G) (Fin.ext h))
  wlog hlt : q₁.1 < q₂.1 generalizing q₁ q₂
  · exact (this q₂ q₁ hne.symm (Ne.symm hq_ne) (by omega)).symm
  have hq₂_lt : q₂.1 < thresholdCliqueSize G := q₂.isLt
  have ht2 : 2 ≤ thresholdCliqueSize G := by omega
  have ht_def := thresholdCliqueSize_def G
  by_cases hS : (thresholdAdjCutSet G).Nonempty
  · simp only [hS, ↓reduceDIte] at ht_def
    let k := (thresholdAdjCutSet G).max' hS
    have hk_eq : (thresholdAdjCutSet G).max' hS = k := rfl
    rw [hk_eq] at ht_def
    have hk_mem : k ∈ thresholdAdjCutSet G := Finset.max'_mem (thresholdAdjCutSet G) hS
    obtain ⟨hk_ico, hkn, hadj_k⟩ := Finset.mem_filter.mp hk_mem
    obtain ⟨hk1, _⟩ := Finset.mem_Ico.mp hk_ico
    have hq₂_le_k : q₂.1 ≤ k := by omega
    let a : Fin (Fintype.card V) := ⟨k - 1, by omega⟩
    let b : Fin (Fintype.card V) := ⟨k, hkn⟩
    let p₁ : Fin (Fintype.card V) :=
      ⟨q₁.1, lt_of_lt_of_le q₁.isLt (thresholdCliqueSize_le_card G)⟩
    let p₂ : Fin (Fintype.card V) :=
      ⟨q₂.1, lt_of_lt_of_le q₂.isLt (thresholdCliqueSize_le_card G)⟩
    have hp₁_le_a : p₁ ≤ a := Fin.mk_le_mk.mpr (by omega)
    have hp₂_le_b : p₂ ≤ b := Fin.mk_le_mk.mpr hq₂_le_k
    have hdom1 : G.Dominates (thresholdDegreeOrder G a) (thresholdDegreeOrder G p₁) :=
      dominates_thresholdDegreeOrder hG hp₁_le_a
    have hbp₁ : thresholdDegreeOrder G b ≠ thresholdDegreeOrder G p₁ :=
      (thresholdDegreeOrder G).injective.ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega)))
    have hadj_p₁b : G.Adj (thresholdDegreeOrder G p₁) (thresholdDegreeOrder G b) :=
      hdom1 (thresholdDegreeOrder G b) hbp₁ hadj_k
    have hdom2 : G.Dominates (thresholdDegreeOrder G b) (thresholdDegreeOrder G p₂) :=
      dominates_thresholdDegreeOrder hG hp₂_le_b
    have hp₁p₂ : thresholdDegreeOrder G p₁ ≠ thresholdDegreeOrder G p₂ :=
      (thresholdDegreeOrder G).injective.ne (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hlt))
    exact (hdom2 (thresholdDegreeOrder G p₁) hp₁p₂ hadj_p₁b.symm).symm
  · exfalso
    simp only [hS, ↓reduceDIte] at ht_def
    split_ifs at ht_def <;> omega

/-- In a finite threshold graph, `thresholdTailSet G` is an independent set. -/
theorem thresholdTailSet_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) :
    G.IsIndepSet (thresholdTailSet G) := by
  rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne hadj
  have hi_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (congrArg (thresholdTailVert G) (Fin.ext h))
  wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm hadj.symm (Ne.symm hi_ne) (by omega)
  have hqn : thresholdCliqueSize G + i₂.1 < Fintype.card V := thresholdTail_idx_lt G i₂
  have hn : 0 < Fintype.card V := by omega
  have ht1 : 1 ≤ thresholdCliqueSize G := thresholdCliqueSize_pos G hn
  let p := thresholdCliqueSize G + i₁.1
  let q := thresholdCliqueSize G + i₂.1
  have hpn : p < Fintype.card V := by omega
  let prev : Fin (Fintype.card V) := ⟨p - 1, by omega⟩
  let pf : Fin (Fintype.card V) := ⟨p, hpn⟩
  let qf : Fin (Fintype.card V) := ⟨q, hqn⟩
  have hdom : G.Dominates (thresholdDegreeOrder G qf) (thresholdDegreeOrder G prev) :=
    dominates_thresholdDegreeOrder hG (Fin.mk_le_mk.mpr (by omega))
  have hne_prev : thresholdDegreeOrder G pf ≠ thresholdDegreeOrder G prev :=
    (thresholdDegreeOrder G).injective.ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega)))
  have hadj_step : G.Adj (thresholdDegreeOrder G prev) (thresholdDegreeOrder G pf) :=
    hdom (thresholdDegreeOrder G pf) hne_prev hadj.symm
  have hp_mem : p ∈ thresholdAdjCutSet G := by
    simp only [thresholdAdjCutSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, hpn⟩, hpn, hadj_step⟩
  have hS : (thresholdAdjCutSet G).Nonempty := ⟨p, hp_mem⟩
  have hp_le : p ≤ (thresholdAdjCutSet G).max' hS := Finset.le_max' _ p hp_mem
  have ht_eq := thresholdCliqueSize_def G
  simp only [hS, ↓reduceDIte] at ht_eq
  omega

/-- Tail vertex degrees $b_0 \ge \dots \ge b_{s-1}$ are nonincreasing. -/
theorem thresholdTailDeg_antitone {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Antitone (thresholdTailDeg G) := by
  intro i j hij
  simp only [thresholdTailDeg_apply]
  rw [thresholdTailVert_def, thresholdTailVert_def]
  exact degree_thresholdDegreeOrder_antitone G (Fin.mk_le_mk.mpr (by omega))

private lemma card_filter_val_lt (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter (fun q : Fin m ↦ q.1 < k)).card = k := by
  have heq : (Finset.univ.filter (fun q : Fin m ↦ q.1 < k)).image Fin.val = Finset.range k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨q, hq, hx⟩ ↦ hx ▸ hq, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hk⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private lemma downward_closed_fin_eq_lt {m : ℕ} (Q : Finset (Fin m))
    (hdown : ∀ ⦃q₁ q₂ : Fin m⦄, q₁ ≤ q₂ → q₂ ∈ Q → q₁ ∈ Q) :
    ∀ q : Fin m, q ∈ Q ↔ q.1 < Q.card := by
  by_cases hQ : Q.Nonempty
  · let qmax := Q.max' hQ
    have hqm_mem : qmax ∈ Q := Finset.max'_mem Q hQ
    have hqm_lt : qmax.1 < m := qmax.isLt
    have hmem_iff : ∀ q : Fin m, q ∈ Q ↔ q.1 < qmax.1 + 1 := by
      intro q
      refine ⟨fun hq ↦ Nat.lt_succ_of_le (Finset.le_max' Q q hq), fun hq ↦ ?_⟩
      exact hdown (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hq)) hqm_mem
    have hQ_eq : Q = Finset.univ.filter (fun q : Fin m ↦ q.1 < qmax.1 + 1) := by
      ext q; simp [hmem_iff]
    have hcard : Q.card = qmax.1 + 1 := by
      rw [hQ_eq]; exact card_filter_val_lt m (qmax.1 + 1) (by omega)
    intro q
    rw [hcard, hmem_iff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    subst hQ; simp

private lemma sum_clique_add_tail {V α : Type*} [Fintype V] [AddCommMonoid α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → α) :
    (∑ v : V, f v) =
      (∑ q : Fin (thresholdCliqueSize G), f (thresholdCliqueVert G q)) +
        ∑ i : Fin (thresholdTailSize G), f (thresholdTailVert G i) := by
  have ht_le : thresholdCliqueSize G ≤ Fintype.card V := thresholdCliqueSize_le_card G
  have hts : thresholdCliqueSize G + thresholdTailSize G = Fintype.card V := by
    rw [thresholdTailSize_def]; omega
  let e_ts : Fin (thresholdCliqueSize G) ⊕ Fin (thresholdTailSize G) ≃ Fin (Fintype.card V) :=
    finSumFinEquiv.trans (finCongr hts)
  rw [← Equiv.sum_comp (thresholdDegreeOrder G), ← Equiv.sum_comp e_ts, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ congrArg f ?_)
    (Finset.sum_congr rfl fun i _ ↦ congrArg f ?_)
  · rw [thresholdCliqueVert_def]
    exact congrArg (thresholdDegreeOrder G) (Fin.ext (by simp [e_ts]))
  · rw [thresholdTailVert_def]
    exact congrArg (thresholdDegreeOrder G) (Fin.ext (by simp [e_ts]))

private lemma degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
  classical
  have hflt : G.neighborFinset u = Finset.univ.filter (fun v : V ↦ G.Adj u v) := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hflt, Finset.card_filter]

private lemma neighborFinset_thresholdTailVert_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsThresholdGraph)
    (i : Fin (thresholdTailSize G)) :
    (Finset.univ.filter (fun q : Fin (thresholdCliqueSize G) ↦
      G.Adj (thresholdTailVert G i) (thresholdCliqueVert G q))).card =
      thresholdTailDeg G i := by
  classical
  rw [thresholdTailDeg_apply, degree_eq_sum_ite G, sum_clique_add_tail G, Finset.card_filter]
  have h0 : (∑ j : Fin (thresholdTailSize G),
      if G.Adj (thresholdTailVert G i) (thresholdTailVert G j) then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hadj ↦ ?_
    exact absurd hadj
      (thresholdTailSet_isIndepSet hG ⟨i, rfl⟩ ⟨j, rfl⟩ (G.ne_of_adj hadj))
  omega

/-- Each tail vertex degree $b_i$ is at most the clique size $t$, and $v_i$ is adjacent to $h_q$
if and only if $q < b_i$ (`main.tex` lines 1117--1118). -/
theorem adj_thresholdTailVert_thresholdCliqueVert_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (i : Fin (thresholdTailSize G))
    (q : Fin (thresholdCliqueSize G)) :
    (G.Adj (thresholdTailVert G i) (thresholdCliqueVert G q) ↔ q.1 < thresholdTailDeg G i) ∧
      thresholdTailDeg G i ≤ thresholdCliqueSize G := by
  classical
  let Q := Finset.univ.filter (fun p : Fin (thresholdCliqueSize G) ↦
    G.Adj (thresholdTailVert G i) (thresholdCliqueVert G p))
  have hcard : Q.card = thresholdTailDeg G i := neighborFinset_thresholdTailVert_card hG i
  have hle : thresholdTailDeg G i ≤ thresholdCliqueSize G := by
    rw [← hcard]
    exact (Finset.card_le_univ Q).trans (by simp)
  have hdown : ∀ ⦃p₁ p₂ : Fin (thresholdCliqueSize G)⦄, p₁ ≤ p₂ → p₂ ∈ Q → p₁ ∈ Q := by
    intro p₁ p₂ hp hp₂
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp₂ ⊢
    have hdom : G.Dominates (thresholdCliqueVert G p₂) (thresholdCliqueVert G p₁) :=
      dominates_thresholdDegreeOrder hG (Fin.mk_le_mk.mpr hp)
    have hne : thresholdTailVert G i ≠ thresholdCliqueVert G p₁ := by
      rw [thresholdTailVert_def, thresholdCliqueVert_def]
      exact (thresholdDegreeOrder G).injective.ne
        (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by have := p₁.isLt; omega)))
    exact (hdom (thresholdTailVert G i) hne hp₂.symm).symm
  have hiff := downward_closed_fin_eq_lt Q hdown q
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, hcard] at hiff
  exact ⟨hiff, hle⟩

private lemma degree_thresholdCliqueVert {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (q : Fin (thresholdCliqueSize G)) :
    G.degree (thresholdCliqueVert G q) =
      (thresholdCliqueSize G - 1) +
        (Finset.univ.filter (fun i : Fin (thresholdTailSize G) ↦
          q.1 < thresholdTailDeg G i)).card := by
  classical
  rw [degree_eq_sum_ite G, sum_clique_add_tail G]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hrew : ∀ p : Fin (thresholdCliqueSize G),
        (if G.Adj (thresholdCliqueVert G q) (thresholdCliqueVert G p) then 1 else 0) =
          if p ≠ q then 1 else 0 := by
      intro p
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : thresholdCliqueVert G q ≠ thresholdCliqueVert G p :=
          fun h ↦ hpq (Fin.ext (Fin.mk.inj ((thresholdDegreeOrder G).injective h.symm)))
        simp [hpq, thresholdCliqueSet_isClique hG ⟨q, rfl⟩ ⟨p, rfl⟩ hne]
    simp_rw [hrew, ← Finset.card_filter]
    have hflt : (Finset.univ.filter fun p : Fin (thresholdCliqueSize G) ↦ p ≠ q) =
        (Finset.univ : Finset (Fin (thresholdCliqueSize G))).erase q := by
      ext p; simp [and_comm]
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [G.adj_comm (thresholdCliqueVert G q),
      (adj_thresholdTailVert_thresholdCliqueVert_iff hG i q).1]

private lemma phiInt_add_nat (n a : ℤ) (m : ℕ) :
    phiInt n (a + m) = phiInt n a + ∑ j ∈ Finset.range m, mInt n (a + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Finset.sum_range_succ, ← add_assoc, ← ih]
    linarith [phiInt_add_one_sub n (a + m)]

/-- **Claim 3.6** (`\label{fact:threshold-exact-count}`, `\eqref{eq:threshold-exact-upper}`):
exact formula for $N(S_{2,1}, G)$ on any nonempty finite threshold graph $G$ in terms of its
clique size $t$ and tail degrees $b_0, \dots, b_{s-1}$:
$N(S_{2,1}, G) = t \Phi_n(t - 1) + \sum_{i=0}^{s-1} (\Phi_n(b_i) + b_i M_n(t + i - 1))$. -/
theorem threshold_exact_s21Count {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V) :
    (s21Count G : ℤ) =
      (thresholdCliqueSize G : ℤ) *
          phiInt (Fintype.card V : ℤ) ((thresholdCliqueSize G : ℤ) - 1) +
        ∑ i : Fin (thresholdTailSize G),
          (phiInt (Fintype.card V : ℤ) (thresholdTailDeg G i : ℤ) +
            (thresholdTailDeg G i : ℤ) *
              mInt (Fintype.card V : ℤ) ((thresholdCliqueSize G : ℤ) + (i.1 : ℤ) - 1)) := by
  classical
  let n := Fintype.card V
  let t := thresholdCliqueSize G
  let s := thresholdTailSize G
  let b := thresholdTailDeg G
  have ht1 : 1 ≤ t := thresholdCliqueSize_pos G hn
  let c : Fin t → ℕ := fun q ↦ (Finset.univ.filter (fun i : Fin s ↦ q.1 < b i)).card
  have hc_iff : ∀ (q : Fin t) (i : Fin s), i.1 < c q ↔ q.1 < b i := by
    intro q i
    let Iq := Finset.univ.filter (fun j : Fin s ↦ q.1 < b j)
    have hdown : ∀ ⦃j₁ j₂ : Fin s⦄, j₁ ≤ j₂ → j₂ ∈ Iq → j₁ ∈ Iq := by
      intro j₁ j₂ hj hj₂
      simp only [Iq, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂ ⊢
      exact lt_of_lt_of_le hj₂ (thresholdTailDeg_antitone G hj)
    simpa [Iq, c] using (downward_closed_fin_eq_lt Iq hdown i).symm
  rw [s21Count_eq_sum_phiInt G, sum_clique_add_tail G]
  have hK_sum : (∑ q : Fin t, phiInt (n : ℤ) (G.degree (thresholdCliqueVert G q) : ℤ)) =
      (t : ℤ) * phiInt (n : ℤ) ((t : ℤ) - 1) +
        ∑ i : Fin s, (b i : ℤ) * mInt (n : ℤ) ((t : ℤ) + (i.1 : ℤ) - 1) := by
    have hstep : ∀ q : Fin t, phiInt (n : ℤ) (G.degree (thresholdCliqueVert G q) : ℤ) =
        phiInt (n : ℤ) ((t : ℤ) - 1) +
          ∑ i : Fin s, if i.1 < c q then mInt (n : ℤ) ((t : ℤ) + (i.1 : ℤ) - 1) else 0 := by
      intro q
      rw [degree_thresholdCliqueVert hG q]
      have hcast : (((t - 1) + c q : ℕ) : ℤ) = ((t : ℤ) - 1) + (c q : ℤ) := by omega
      rw [hcast, phiInt_add_nat (n : ℤ) ((t : ℤ) - 1) (c q)]
      congr 1
      have hcq_le : c q ≤ s := (Finset.card_le_univ _).trans (by simp)
      have hbij : (Finset.univ.filter (fun i : Fin s ↦ i.1 < c q)).image Fin.val =
          Finset.range (c q) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨i, hi, hj⟩ ↦ hj ▸ hi, fun hj ↦ ⟨⟨j, lt_of_lt_of_le hj hcq_le⟩, hj, rfl⟩⟩
      rw [← hbij, Finset.sum_image (fun _ _ _ _ h ↦ Fin.val_injective h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (t : ℤ) - 1 + (i.1 : ℤ) = (t : ℤ) + (i.1 : ℤ) - 1 by ring]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrew : (∑ q : Fin t,
        if i.1 < c q then mInt (n : ℤ) ((t : ℤ) + (i.1 : ℤ) - 1) else 0) =
        ∑ q : Fin t, if q.1 < b i then mInt (n : ℤ) ((t : ℤ) + (i.1 : ℤ) - 1) else 0 :=
      Finset.sum_congr rfl fun q _ ↦ by simp only [hc_iff q i]
    rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_val_lt t (b i) (adj_thresholdTailVert_thresholdCliqueVert_iff hG i ⟨0, ht1⟩).2]
  rw [hK_sum, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg ((t : ℤ) * phiInt (n : ℤ) ((t : ℤ) - 1) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← thresholdTailDeg_apply]
  ring

/-- Exact edge-count identity $2 e(G) = t(t - 1) + 2 \sum_{i=0}^{s-1} b_i$
(`\eqref{eq:threshold-edge-upper}`) on any nonempty finite threshold graph $G$. -/
theorem threshold_twice_edge_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V) :
    2 * G.edgeFinset.card =
      thresholdCliqueSize G * (thresholdCliqueSize G - 1) +
        2 * ∑ i : Fin (thresholdTailSize G), thresholdTailDeg G i := by
  classical
  let t := thresholdCliqueSize G
  let s := thresholdTailSize G
  let b := thresholdTailDeg G
  have ht1 : 1 ≤ t := thresholdCliqueSize_pos G hn
  rw [← G.sum_degrees_eq_twice_card_edges, sum_clique_add_tail G]
  have hK : (∑ q : Fin t, G.degree (thresholdCliqueVert G q)) =
      t * (t - 1) + ∑ i : Fin s, b i := by
    simp_rw [degree_thresholdCliqueVert hG, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.card_filter]
    exact card_filter_val_lt t (b i)
      (adj_thresholdTailVert_thresholdCliqueVert_iff hG i ⟨0, ht1⟩).2
  simp_rw [← thresholdTailDeg_apply]
  rw [hK]
  ring

end Papers.arxiv_2606_23351

end
