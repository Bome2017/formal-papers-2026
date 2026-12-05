module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yui Asai, Taiki Yamada, "Ollivier Ricci
   curvature on graphs obtained by removing edges from complete graphs", arXiv:2605.30830 (v2),
   https://arxiv.org/abs/2605.30830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.OllivierRicci
public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport

/-!
# Ollivier–Ricci Curvature on Finite Simple Graphs and Jost–Liu Bounds

This module formalizes the Ollivier–Ricci curvature framework of Asai and Yamada
(`arXiv:2605.30830v2`, Sections 2–3) directly on canonical `SimpleGraph.ollivierRicci`,
`SimpleGraph.neighborUniformMeasure`, `SimpleGraph.graphTransportDist`, and
`SimpleGraph.commonNeighborCount` carriers:

1. **Discrete-coupling & Kantorovich–Rubinstein bridges**:
   - `graphTransportDist_eq_wassersteinEDist_toReal`,
     `graphTransportDist_eq_sSup_dist_lipschitz`, and
     `wassersteinEDist_finiteProbMeasure_toReal_eq_sSup_lipschitz`: equivalence between the finite
     linear-programming transport distance `SimpleGraph.graphTransportDist`, the `1`-Wasserstein
     metric on `WithGraphMetric G`, and the Kantorovich–Rubinstein dual supremum over metric and
     edge `1`-Lipschitz functions (`Proposition 3.2`).
   - `ollivierRicci_ge_of_isDiscreteCoupling`, `ollivierRicci_le_of_lipschitz`, and
     `ollivierRicci_eq_one_sub_sSup_lipschitz`: primal coupling lower bounds and dual
     Kantorovich–Rubinstein upper bounds for `SimpleGraph.ollivierRicci`.
2. **Jost–Liu triangle bounds**:
   - `ollivierRicci_le_commonNeighborCount_div_max` (`Theorem 3.6`): upper bound
     `κ(x, y) ≤ #(x, y) / max(d_x, d_y)`.
   - `jost_liu_lower_bound_le_ollivierRicci` (`Theorem 3.5`): Jost–Liu lower bound in terms of
     `#(x, y)`, `d_x`, and `d_y`.
   - `ollivierRicci_eq_of_jost_liu_tight`: exact equality `κ(x, y) = #(x, y) / max(d_x, d_y)` when
     both positive parts in the Jost–Liu lower bound vanish.

## Main declarations

- `Papers.arxiv_2605_30830.graphTransportDist_eq_wassersteinEDist_toReal`,
  `Papers.arxiv_2605_30830.graphTransportDist_eq_sSup_dist_lipschitz`,
  `Papers.arxiv_2605_30830.wassersteinEDist_finiteProbMeasure_toReal_eq_sSup_lipschitz`,
  `Papers.arxiv_2605_30830.ollivierRicci_eq_one_sub_graphTransportDist_div`,
  `Papers.arxiv_2605_30830.ollivierRicci_ge_of_isDiscreteCoupling`,
  `Papers.arxiv_2605_30830.ollivierRicci_le_of_lipschitz`,
  `Papers.arxiv_2605_30830.ollivierRicci_eq_one_sub_sSup_lipschitz`,
  `Papers.arxiv_2605_30830.ollivierRicci_eq_one_sub_sSup_dist_lipschitz`,
  `Papers.arxiv_2605_30830.ollivierRicci_le_commonNeighborCount_div_max`,
  `Papers.arxiv_2605_30830.jost_liu_lower_bound_le_ollivierRicci`,
  `Papers.arxiv_2605_30830.ollivierRicci_eq_of_jost_liu_tight`.

## Source correspondence

- `main.tex` (`arXiv:2605.30830v2`, Sections 2–3):
  - Section 2 (Preliminaries): `SimpleGraph.deleteEdges`, `SimpleGraph.neighborFinset`,
    `SimpleGraph.degree`, `SimpleGraph.dist`, `SimpleGraph.Connected`, and
    `SimpleGraph.commonNeighborCount`.
  - Section 3 (Definitions 3.1, 3.3, 3.4, Equation (1), Proposition 3.2):
    `SimpleGraph.graphTransportDist`, `SimpleGraph.neighborUniformMeasure`,
    `SimpleGraph.ollivierRicci`, `graphTransportDist_eq_wassersteinEDist_toReal`,
    `graphTransportDist_eq_sSup_dist_lipschitz`,
    `wassersteinEDist_finiteProbMeasure_toReal_eq_sSup_lipschitz`,
    `ollivierRicci_eq_one_sub_graphTransportDist_div`,
    `ollivierRicci_eq_one_sub_sSup_lipschitz`, and
    `ollivierRicci_eq_one_sub_sSup_dist_lipschitz`.
  - Section 3 (Theorems 3.5–3.6):
    `jost_liu_lower_bound_le_ollivierRicci` and `ollivierRicci_le_commonNeighborCount_div_max`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2605_30830

section TransportAndDuality

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private lemma sum_ofReal_mul_edist_eq_ofReal_cost (hconn : G.Connected)
    (W : V → V → ℝ) (hW : ∀ x y : V, 0 ≤ W x y) :
    (∑ x : V, ∑ y : V,
        ENNReal.ofReal (W x y) * EDist.edist (G.toGraphMetric x) (G.toGraphMetric y)) =
      ENNReal.ofReal (∑ x : V, ∑ y : V, (G.dist x y : ℝ) * W x y) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hW x y))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (Nat.cast_nonneg _) (hW x y))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [G.edist_withGraphMetric, G.ofGraphMetric_toGraphMetric, G.ofGraphMetric_toGraphMetric,
    ← (hconn x y).coe_dist_eq_edist, ENat.toENNReal_coe, mul_comm (G.dist x y : ℝ),
    ENNReal.ofReal_mul (hW x y), ENNReal.ofReal_natCast]

/-- On a connected finite graph `G`, the shortest-path linear-programming transport distance
`G.graphTransportDist a b` coincides with the real value of the `1`-Wasserstein distance between
`finiteProbMeasure G.toGraphMetric a` and `finiteProbMeasure G.toGraphMetric b` on
`WithGraphMetric G`. -/
theorem graphTransportDist_eq_wassersteinEDist_toReal (hconn : G.Connected)
    {a b : V → ℝ} (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    G.graphTransportDist a b =
      (TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure G.toGraphMetric a)
        (MeasureTheory.finiteProbMeasure G.toGraphMetric b)).toReal := by
  have hle :
      (TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure G.toGraphMetric a)
        (MeasureTheory.finiteProbMeasure G.toGraphMetric b)).toReal ≤ G.graphTransportDist a b := by
    obtain ⟨P, hP, hPeq⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq ha hb
    have hw := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      (p := 1) one_ne_zero ENNReal.one_ne_top G.toGraphMetric G.toGraphMetric hP
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hw
    rw [sum_ofReal_mul_edist_eq_ofReal_cost G hconn P hP.nonneg, hPeq] at hw
    have hnn := G.graphTransportDist_nonneg ha hb
    simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
  have hge :
      G.graphTransportDist a b ≤
        (TauCeti.wassersteinEDist 1
          (MeasureTheory.finiteProbMeasure G.toGraphMetric a)
          (MeasureTheory.finiteProbMeasure G.toGraphMetric b)).toReal := by
    obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
      (p := 1) one_ne_zero ENNReal.one_ne_top G.toGraphMetric G.toGraphMetric ha hb
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
    rw [sum_ofReal_mul_edist_eq_ofReal_cost G hconn W hW.nonneg] at hWeq
    have hnn : 0 ≤ ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * W x y :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hW.nonneg x y)
    have htoReal :
        (TauCeti.wassersteinEDist 1
          (MeasureTheory.finiteProbMeasure G.toGraphMetric a)
          (MeasureTheory.finiteProbMeasure G.toGraphMetric b)).toReal =
          ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * W x y := by
      rw [hWeq, ENNReal.toReal_ofReal hnn]
    rw [htoReal]
    exact G.graphTransportDist_le_of_isDiscreteCoupling hW
  exact le_antisymm hge hle

/-- Kantorovich–Rubinstein duality for finite probability weight vectors `a` and `b` on a
connected finite simple graph `G`: `G.graphTransportDist a b` equals the supremum of
`∑ u, f u * (a u - b u)` over metric `1`-Lipschitz potentials `f : V → ℝ`. -/
theorem graphTransportDist_eq_sSup_dist_lipschitz (hconn : G.Connected)
    {a b : V → ℝ} (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    G.graphTransportDist a b =
      sSup {r : ℝ | ∃ f : V → ℝ, (∀ u v : V, |f u - f v| ≤ (G.dist u v : ℝ)) ∧
        r = ∑ u : V, f u * (a u - b u)} := by
  simp_rw [G.abs_sub_le_dist_iff_adj_le_one hconn]
  exact G.graphTransportDist_eq_sSup_lipschitz hconn ha hb

/-- Kantorovich–Rubinstein duality for arbitrary finite probability weight vectors `a` and `b` on
a connected finite simple graph `G`: the `1`-Wasserstein distance between
`finiteProbMeasure G.toGraphMetric a` and `finiteProbMeasure G.toGraphMetric b` equals the
supremum of `∑ x, f x * (a x - b x)` over `1`-Lipschitz potentials `f : V → ℝ`. -/
theorem wassersteinEDist_finiteProbMeasure_toReal_eq_sSup_lipschitz (hconn : G.Connected)
    {a b : V → ℝ} (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    (TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure G.toGraphMetric a)
        (MeasureTheory.finiteProbMeasure G.toGraphMetric b)).toReal =
      sSup {r : ℝ | ∃ f : V → ℝ, (∀ u v : V, |f u - f v| ≤ (G.dist u v : ℝ)) ∧
        r = ∑ u : V, f u * (a u - b u)} := by
  rw [← graphTransportDist_eq_wassersteinEDist_toReal G hconn ha hb,
    graphTransportDist_eq_sSup_dist_lipschitz G hconn ha hb]

variable [DecidableRel G.Adj]

private lemma isWeightVec_neighborWeight {x y : V} (hxy : G.Adj x y) :
    MeasureTheory.IsWeightVec (fun u : V ↦ if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0) := by
  have hx := G.degree_pos_of_adj hxy
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> positivity
  · have hsum : (∑ u : V, if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0) =
        ∑ u ∈ G.neighborFinset x, (G.degree x : ℝ)⁻¹ := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset x))]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [SimpleGraph.mem_neighborFinset] at hu
        simp [hu]
      · intro u _ hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        simp [hu]
    rw [hsum, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hx.ne')

private lemma finiteProbMeasure_neighborWeight_eq (x : V) :
    MeasureTheory.finiteProbMeasure G.toGraphMetric
        (fun u : V ↦ if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0) =
      G.neighborUniformMeasure x := by
  rw [MeasureTheory.finiteProbMeasure_def, G.neighborUniformMeasure_def, Finset.smul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset x))]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hu
    have hpos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.2 (G.degree_pos_of_adj hu)
    simp only [hu, ↓reduceIte, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
  · intro u _ hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    simp [hu]

/-- On a connected finite simple graph `G`, for any distinct vertices `x ≠ y`,
`G.ollivierRicci x y` equals `1 - W(m_x, m_y) / d(x, y)` written in terms of the finite
linear-programming transport distance `G.graphTransportDist` between the uniform neighbor weight
vectors `m_x` and `m_y`. -/
theorem ollivierRicci_eq_one_sub_graphTransportDist_div (hconn : G.Connected)
    {x y : V} (hxy : x ≠ y) :
    G.ollivierRicci x y =
      1 - G.graphTransportDist
        (fun u ↦ if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0)
        (fun v ↦ if G.Adj y v then (G.degree y : ℝ)⁻¹ else 0) / (G.dist x y : ℝ) := by
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ w _ hxw _ =>
    obtain ⟨q⟩ := hconn y x
    cases q with
    | nil => exact absurd rfl hxy.symm
    | @cons _ z _ hyz _ =>
      have hx := isWeightVec_neighborWeight G hxw
      have hy := isWeightVec_neighborWeight G hyz
      rw [G.ollivierRicci_def, graphTransportDist_eq_wassersteinEDist_toReal G hconn hx hy,
        finiteProbMeasure_neighborWeight_eq G x, finiteProbMeasure_neighborWeight_eq G y]

/-- Lower bound on `G.ollivierRicci x y` for adjacent `x, y` from any discrete coupling `A` of the
uniform neighbor distributions `m_x` and `m_y`. -/
theorem ollivierRicci_ge_of_isDiscreteCoupling {x y : V} (hxy : G.Adj x y)
    {A : V → V → ℝ}
    (hA : MeasureTheory.IsDiscreteCoupling
      (fun u ↦ if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0)
      (fun v ↦ if G.Adj y v then (G.degree y : ℝ)⁻¹ else 0) A) :
    1 - ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * A u v ≤ G.ollivierRicci x y := by
  have hx := G.degree_pos_of_adj hxy
  have hy := G.degree_pos_of_adj hxy.symm
  have hmem : (fun p : V × V ↦ A p.1 p.2) ∈
      TauCeti.RealPlans (G.neighborUniformPMF x hx) (G.neighborUniformPMF y hy) := by
    refine ⟨fun q ↦ hA.nonneg q.1 q.2, fun u ↦ ?_, fun v ↦ ?_⟩
    · rw [G.neighborUniformPMF_apply_eq_ite, hA.sum_snd u]
      by_cases hxu : G.Adj x u
      · simp [hxu]
      · simp [hxu]
    · rw [G.neighborUniformPMF_apply_eq_ite, hA.sum_fst v]
      by_cases hyv : G.Adj y v
      · simp [hyv]
      · simp [hyv]
  let T := TauCeti.TransportMatrix.ofRealFun hmem
  have hTcost : T.cost (fun p ↦ (G.dist p.1 p.2 : ℝ)) =
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * A u v := by
    rw [TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type]
  have hWle : (TauCeti.wassersteinEDist 1
      (G.neighborUniformMeasure x) (G.neighborUniformMeasure y)).toReal ≤
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * A u v := by
    rw [G.wassersteinEDist_neighborUniformMeasure_toReal_eq_sInf_transportMatrix hxy, ← hTcost]
    refine csInf_le ⟨0, ?_⟩ ⟨T, rfl⟩
    rintro r ⟨B, rfl⟩
    rw [B.cost_def]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (B.toRealFun_nonneg q)
  rw [G.ollivierRicci_of_adj hxy]
  linarith

/-- Upper bound on `G.ollivierRicci x y` for adjacent `x, y` from any edge-`1`-Lipschitz witness
`f : V → ℝ`. -/
theorem ollivierRicci_le_of_lipschitz {x y : V} (hxy : G.Adj x y)
    {f : V → ℝ} (hf : ∀ u v : V, G.Adj u v → |f u - f v| ≤ 1) :
    G.ollivierRicci x y ≤
      1 - ((G.degree x : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset x, f u -
        (G.degree y : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset y, f v) := by
  rw [G.ollivierRicci_of_adj hxy]
  linarith [G.avg_sub_avg_le_wassersteinEDist_toReal hxy hf]

/-- Kantorovich–Rubinstein representation for adjacent Ollivier–Ricci curvature
`G.ollivierRicci x y` on a finite simple graph `G` in terms of edge-`1`-Lipschitz functions. -/
theorem ollivierRicci_eq_one_sub_sSup_lipschitz {x y : V} (hxy : G.Adj x y) :
    G.ollivierRicci x y =
      1 - sSup {r : ℝ | ∃ f : V → ℝ, (∀ u v : V, G.Adj u v → |f u - f v| ≤ 1) ∧
        r = (G.degree x : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset x, f u -
          (G.degree y : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset y, f v} := by
  rw [G.ollivierRicci_of_adj hxy,
    G.wassersteinEDist_neighborUniformMeasure_toReal_eq_sSup_lipschitz hxy]

/-- Kantorovich–Rubinstein representation for adjacent Ollivier–Ricci curvature
`G.ollivierRicci x y` on a connected finite simple graph `G` in terms of metric `1`-Lipschitz
functions `|f u - f v| ≤ d(u, v)`. -/
theorem ollivierRicci_eq_one_sub_sSup_dist_lipschitz (hconn : G.Connected) {x y : V}
    (hxy : G.Adj x y) :
    G.ollivierRicci x y =
      1 - sSup {r : ℝ | ∃ f : V → ℝ, (∀ u v : V, |f u - f v| ≤ (G.dist u v : ℝ)) ∧
        r = (G.degree x : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset x, f u -
          (G.degree y : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset y, f v} := by
  simp_rw [G.abs_sub_le_dist_iff_adj_le_one hconn]
  exact ollivierRicci_eq_one_sub_sSup_lipschitz G hxy

end TransportAndDuality

section JostLiuBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma ollivierRicci_le_commonNeighborCount_div_left {x y : V} (hxy : G.Adj x y) :
    G.ollivierRicci x y ≤ (G.commonNeighborCount x y : ℝ) / (G.degree x : ℝ) := by
  classical
  let f : V → ℝ := fun u ↦ if G.Adj x u ∧ ¬ G.Adj y u then 1 else 0
  have hf : ∀ u v : V, G.Adj u v → |f u - f v| ≤ 1 := by
    intro u v _
    dsimp only [f]
    split_ifs <;> norm_num
  have hle := ollivierRicci_le_of_lipschitz G hxy hf
  let S : Finset V := G.neighborFinset x \ G.commonNeighborFinset x y
  have hScard : S.card = G.degree x - G.commonNeighborCount x y := by
    have hsub : G.commonNeighborFinset x y ⊆ G.neighborFinset x := fun w hw ↦ by
      rw [SimpleGraph.mem_commonNeighborFinset] at hw
      exact (SimpleGraph.mem_neighborFinset G x w).2 hw.1
    rw [Finset.card_sdiff_of_subset hsub, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.commonNeighborCount_def]
  have hsum_x : ∑ u ∈ G.neighborFinset x, f u = (S.card : ℝ) := by
    have hsplit : G.neighborFinset x = S ∪ G.commonNeighborFinset x y := by
      ext w
      simp only [S, Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_commonNeighborFinset]
      tauto
    have hdisj : Disjoint S (G.commonNeighborFinset x y) := Finset.sdiff_disjoint
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ u ∈ S, f u = (S.card : ℝ) := by
      have hterm : ∀ u ∈ S, f u = 1 := fun u hu ↦ by
        simp only [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
          SimpleGraph.mem_commonNeighborFinset] at hu
        have hyu : ¬ G.Adj y u := fun h ↦ hu.2 ⟨hu.1, h⟩
        simp [f, hu.1, hyu]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ u ∈ G.commonNeighborFinset x y, f u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        rw [SimpleGraph.mem_commonNeighborFinset] at hu
        simp [f, hu.2]
    rw [h1, h2, add_zero]
  have hsum_y : ∑ v ∈ G.neighborFinset y, f v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hv
      simp [f, hv]
  have hdx_pos : (0 : ℝ) < (G.degree x : ℝ) := by
    exact_mod_cast G.degree_pos_of_adj hxy
  have hScast : (S.card : ℝ) = (G.degree x : ℝ) - (G.commonNeighborCount x y : ℝ) := by
    rw [hScard, Nat.cast_sub (G.commonNeighborCount_le_degree_left x y)]
  rw [hsum_x, hsum_y, mul_zero, sub_zero, hScast] at hle
  have hrew : 1 - (G.degree x : ℝ)⁻¹ * ((G.degree x : ℝ) - (G.commonNeighborCount x y : ℝ)) =
      (G.commonNeighborCount x y : ℝ) / (G.degree x : ℝ) := by
    field_simp [hdx_pos.ne']
    ring
  linarith

/-- Jost–Liu upper bound on Ollivier–Ricci curvature: for neighboring vertices `x, y` in a
finite simple graph `G`, `κ(x, y) ≤ #(x, y) / max(d_x, d_y)`. -/
theorem ollivierRicci_le_commonNeighborCount_div_max {x y : V} (hxy : G.Adj x y) :
    G.ollivierRicci x y ≤
      (G.commonNeighborCount x y : ℝ) / max (G.degree x : ℝ) (G.degree y : ℝ) := by
  have h1 := ollivierRicci_le_commonNeighborCount_div_left G hxy
  have h2 : G.ollivierRicci x y ≤ (G.commonNeighborCount x y : ℝ) / (G.degree y : ℝ) := by
    rw [G.ollivierRicci_comm, G.commonNeighborCount_symm]
    exact ollivierRicci_le_commonNeighborCount_div_left G hxy.symm
  rcases le_total (G.degree x : ℝ) (G.degree y : ℝ) with hdeg | hdeg
  · rwa [max_eq_right hdeg]
  · rwa [max_eq_left hdeg]

private lemma min_add_eq_add_min {a c d : ℝ} (hc : 0 ≤ c) :
    min (a + c) d = min a d + min c (d - min a d) := by
  rcases le_total a d with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total c (d - a) with h2 | h2
    · rw [min_eq_left h2, min_eq_left (by linarith)]
    · rw [min_eq_right h2, min_eq_right (by linarith)]
      ring
  · rw [min_eq_right h1, sub_self, min_eq_right hc, add_zero, min_eq_right (by linarith)]

private lemma jost_liu_lower_bound_of_degree_le {x y : V} (hxy : G.Adj x y)
    (hdeg : G.degree x ≤ G.degree y) :
    -max (1 - (G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹ -
        (G.commonNeighborCount x y : ℝ) / (G.degree x : ℝ)) 0 -
      max (1 - (G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹ -
        (G.commonNeighborCount x y : ℝ) / (G.degree y : ℝ)) 0 +
      (G.commonNeighborCount x y : ℝ) / (G.degree y : ℝ) ≤
    G.ollivierRicci x y := by
  classical
  let dx : ℝ := (G.degree x : ℝ)
  let dy : ℝ := (G.degree y : ℝ)
  let T : ℝ := (G.commonNeighborCount x y : ℝ)
  have hdx_pos : 0 < dx := Nat.cast_pos.2 (G.degree_pos_of_adj hxy)
  have hdx_le_dy : dx ≤ dy := Nat.cast_le.2 hdeg
  have hdy_pos : 0 < dy := lt_of_lt_of_le hdx_pos hdx_le_dy
  let C : Finset V := G.commonNeighborFinset x y
  let A0 : Finset V := (G.neighborFinset x \ G.neighborFinset y).erase y
  let B0 : Finset V := (G.neighborFinset y \ G.neighborFinset x).erase x
  have hC_sub_x : C ⊆ G.neighborFinset x := fun w hw ↦ by
    rw [SimpleGraph.mem_commonNeighborFinset] at hw
    exact (SimpleGraph.mem_neighborFinset G x w).2 hw.1
  have hC_sub_y : C ⊆ G.neighborFinset y := fun w hw ↦ by
    rw [SimpleGraph.mem_commonNeighborFinset] at hw
    exact (SimpleGraph.mem_neighborFinset G y w).2 hw.2
  have hNx_sdiff_C : G.neighborFinset x \ G.neighborFinset y = G.neighborFinset x \ C := by
    ext w
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, C,
      SimpleGraph.mem_commonNeighborFinset]
    tauto
  have hNy_sdiff_C : G.neighborFinset y \ G.neighborFinset x = G.neighborFinset y \ C := by
    ext w
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, C,
      SimpleGraph.mem_commonNeighborFinset]
    tauto
  have hy_mem_sdiff : y ∈ G.neighborFinset x \ G.neighborFinset y := by
    simp [SimpleGraph.mem_neighborFinset, hxy]
  have hx_mem_sdiff : x ∈ G.neighborFinset y \ G.neighborFinset x := by
    simp [SimpleGraph.mem_neighborFinset, hxy.symm]
  have hA0_card : (A0.card : ℝ) = dx - T - 1 := by
    have h1 : A0.card = (G.neighborFinset x \ G.neighborFinset y).card - 1 :=
      Finset.card_erase_of_mem hy_mem_sdiff
    have h2 : (G.neighborFinset x \ G.neighborFinset y).card =
        G.degree x - G.commonNeighborCount x y := by
      rw [hNx_sdiff_C, Finset.card_sdiff_of_subset hC_sub_x,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.commonNeighborCount_def]
    have h3 : 1 ≤ (G.neighborFinset x \ G.neighborFinset y).card :=
      Finset.card_pos.2 ⟨y, hy_mem_sdiff⟩
    have h4 : G.commonNeighborCount x y ≤ G.degree x := G.commonNeighborCount_le_degree_left x y
    rw [h1, Nat.cast_sub h3, h2, Nat.cast_sub h4]
    simp [dx, T]
  have hB0_card : (B0.card : ℝ) = dy - T - 1 := by
    have h1 : B0.card = (G.neighborFinset y \ G.neighborFinset x).card - 1 :=
      Finset.card_erase_of_mem hx_mem_sdiff
    have h2 : (G.neighborFinset y \ G.neighborFinset x).card =
        G.degree y - G.commonNeighborCount x y := by
      rw [hNy_sdiff_C, Finset.card_sdiff_of_subset hC_sub_y,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.commonNeighborCount_def]
    have h3 : 1 ≤ (G.neighborFinset y \ G.neighborFinset x).card :=
      Finset.card_pos.2 ⟨x, hx_mem_sdiff⟩
    have h4 : G.commonNeighborCount x y ≤ G.degree y := G.commonNeighborCount_le_degree_right x y
    rw [h1, Nat.cast_sub h3, h2, Nat.cast_sub h4]
    simp [dy, T]
  have hC_card : (C.card : ℝ) = T := by
    simp [C, T, SimpleGraph.commonNeighborCount_def]
  let a : ℝ := (A0.card : ℝ) * dx⁻¹
  let c : ℝ := T * (dx⁻¹ - dy⁻¹)
  let b : ℝ := (B0.card : ℝ) * dy⁻¹
  have ha_nonneg : 0 ≤ a := by positivity
  have hc_nonneg : 0 ≤ c := by
    have : dy⁻¹ ≤ dx⁻¹ := inv_anti₀ hdx_pos hdx_le_dy
    have : 0 ≤ T := Nat.cast_nonneg _
    nlinarith
  have hb_nonneg : 0 ≤ b := by positivity
  have ha_eq : a = 1 - (T + 1) * dx⁻¹ := by
    dsimp only [a]
    rw [hA0_card]
    field_simp [hdx_pos.ne']
    ring
  have hb_eq : b = 1 - (T + 1) * dy⁻¹ := by
    dsimp only [b]
    rw [hB0_card]
    field_simp [hdy_pos.ne']
    ring
  have hac_eq : a + c = 1 - dx⁻¹ - T * dy⁻¹ := by
    rw [ha_eq]
    dsimp only [c]
    ring
  have hac_le_b : a + c ≤ b := by
    have : dy⁻¹ ≤ dx⁻¹ := inv_anti₀ hdx_pos hdx_le_dy
    linarith [hac_eq, hb_eq]
  have hdy_le_dx : dy⁻¹ ≤ dx⁻¹ := inv_anti₀ hdx_pos hdx_le_dy
  let t1 : ℝ := min a dy⁻¹
  let t2 : ℝ := min c (dy⁻¹ - t1)
  let t3 : ℝ := dy⁻¹ - t1 - t2
  have ht1_nonneg : 0 ≤ t1 := le_min ha_nonneg (by positivity)
  have ht1_le_a : t1 ≤ a := min_le_left _ _
  have ht1_le_dy : t1 ≤ dy⁻¹ := min_le_right _ _
  have ht2_nonneg : 0 ≤ t2 := le_min hc_nonneg (sub_nonneg.2 ht1_le_dy)
  have ht2_le_c : t2 ≤ c := min_le_left _ _
  have ht2_le_rem : t2 ≤ dy⁻¹ - t1 := min_le_right _ _
  have ht3_nonneg : 0 ≤ t3 := by dsimp only [t3]; linarith
  have h12 : min (a + c) dy⁻¹ = t1 + t2 := min_add_eq_add_min hc_nonneg
  have ht3_le_dx : t3 ≤ dx⁻¹ := by
    have ht3_alt : t3 = max (dy⁻¹ - (a + c)) 0 := by
      dsimp only [t3]
      rcases le_total (a + c) dy⁻¹ with h | h
      · have hmin : t1 + t2 = a + c := by rw [← h12, min_eq_left h]
        rw [max_eq_left (sub_nonneg.2 h)]
        linarith
      · have hmin : t1 + t2 = dy⁻¹ := by rw [← h12, min_eq_right h]
        rw [max_eq_right (sub_nonpos.2 h)]
        linarith
    rw [ht3_alt]
    refine max_le ?_ (by positivity)
    linarith [hac_le_b, hb_nonneg]
  let α : ℝ := if a = 0 then 0 else t1 / a
  let β : ℝ := if c = 0 then 0 else t2 / c
  let γ : ℝ := t3 / dx⁻¹
  have hα_nonneg : 0 ≤ α := by dsimp only [α]; split_ifs <;> positivity
  have hα_le_one : α ≤ 1 := by
    dsimp only [α]
    split_ifs with ha0
    · norm_num
    · exact (div_le_one (lt_of_le_of_ne ha_nonneg (Ne.symm ha0))).2 ht1_le_a
  have hα_mul : α * a = t1 := by
    dsimp only [α]
    split_ifs with ha0
    · have : t1 = 0 := le_antisymm (ha0 ▸ ht1_le_a) ht1_nonneg
      simp [ha0, this]
    · exact div_mul_cancel₀ _ ha0
  have hβ_nonneg : 0 ≤ β := by dsimp only [β]; split_ifs <;> positivity
  have hβ_le_one : β ≤ 1 := by
    dsimp only [β]
    split_ifs with hc0
    · norm_num
    · exact (div_le_one (lt_of_le_of_ne hc_nonneg (Ne.symm hc0))).2 ht2_le_c
  have hβ_mul : β * c = t2 := by
    dsimp only [β]
    split_ifs with hc0
    · have : t2 = 0 := le_antisymm (hc0 ▸ ht2_le_c) ht2_nonneg
      simp [hc0, this]
    · exact div_mul_cancel₀ _ hc0
  have hγ_nonneg : 0 ≤ γ := by positivity
  have hγ_le_one : γ ≤ 1 := (div_le_one (by positivity)).2 ht3_le_dx
  have hγ_mul : γ * dx⁻¹ = t3 := div_mul_cancel₀ _ (inv_ne_zero hdx_pos.ne')
  let sx : V → ℝ := fun u ↦
    if u ∈ A0 then α * dx⁻¹
    else if u ∈ C then β * (dx⁻¹ - dy⁻¹)
    else if u = y then γ * dx⁻¹
    else 0
  let sB : V → ℝ := fun u ↦
    if u ∈ A0 then (1 - α) * dx⁻¹
    else if u ∈ C then (1 - β) * (dx⁻¹ - dy⁻¹)
    else if u = y then (1 - γ) * dx⁻¹
    else 0
  have hA0_disj_C : Disjoint A0 C := by
    rw [Finset.disjoint_left]
    intro u huA huC
    have hu1 : u ∈ G.neighborFinset x \ G.neighborFinset y := Finset.mem_of_mem_erase huA
    rw [Finset.mem_sdiff] at hu1
    exact hu1.2 (hC_sub_y huC)
  have hy_not_A0 : y ∉ A0 := Finset.notMem_erase y _
  have hy_not_C : y ∉ C := fun hy ↦ by
    rw [SimpleGraph.mem_commonNeighborFinset] at hy
    exact G.ne_of_adj hy.2 rfl
  have hsx_nonneg : ∀ u, 0 ≤ sx u := by
    intro u
    dsimp only [sx]
    split_ifs
    · positivity
    · have : 0 ≤ dx⁻¹ - dy⁻¹ := sub_nonneg.2 hdy_le_dx
      positivity
    · positivity
    · exact le_rfl
  have hsB_nonneg : ∀ u, 0 ≤ sB u := by
    intro u
    dsimp only [sB]
    split_ifs
    · have : 0 ≤ 1 - α := sub_nonneg.2 hα_le_one
      positivity
    · have : 0 ≤ 1 - β := sub_nonneg.2 hβ_le_one
      have : 0 ≤ dx⁻¹ - dy⁻¹ := sub_nonneg.2 hdy_le_dx
      positivity
    · have : 0 ≤ 1 - γ := sub_nonneg.2 hγ_le_one
      positivity
    · exact le_rfl
  have hs_partition : ∀ u : V,
      (if u ∈ C then dy⁻¹ else 0) + sx u + sB u =
        (if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0) := by
    intro u
    by_cases huC : u ∈ C
    · have huA : u ∉ A0 := Finset.disjoint_right.1 hA0_disj_C huC
      have huy : u ≠ y := fun h ↦ hy_not_C (h ▸ huC)
      have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).1 (hC_sub_x huC)
      simp only [huC, ↓reduceIte, sx, huA, sB, hxu, dx]
      ring
    · by_cases huA : u ∈ A0
      · have hxu : G.Adj x u := by
          have : u ∈ G.neighborFinset x \ G.neighborFinset y := Finset.mem_of_mem_erase huA
          exact (SimpleGraph.mem_neighborFinset G x u).1 (Finset.mem_sdiff.1 this).1
        simp only [huC, ↓reduceIte, sx, huA, sB, hxu, dx]
        ring
      · by_cases huy : u = y
        · subst huy
          simp only [huC, ↓reduceIte, sx, huA, sB, hxy, dx]
          ring
        · have hnxu : ¬ G.Adj x u := by
            intro hxu
            by_cases hyu : G.Adj y u
            · exact huC ((SimpleGraph.mem_commonNeighborFinset).2 ⟨hxu, hyu⟩)
            · have hmem : u ∈ G.neighborFinset x \ G.neighborFinset y :=
                Finset.mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset G x u).2 hxu,
                  fun h ↦ hyu ((SimpleGraph.mem_neighborFinset G y u).1 h)⟩
              exact huA (Finset.mem_erase.2 ⟨huy, hmem⟩)
          simp [huC, sx, huA, huy, sB, hnxu]
  let S_src : Finset V := A0 ∪ C ∪ {y}
  have hsx_sum : ∑ u : V, sx u = dy⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ S_src)]
    · have hdisj1 : Disjoint A0 C := hA0_disj_C
      have hdisj2 : Disjoint (A0 ∪ C) {y} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union]
        tauto
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      have hA_sum : ∑ u ∈ A0, sx u = t1 := by
        have hterm : ∀ u ∈ A0, sx u = α * dx⁻¹ := fun u hu ↦ by simp [sx, hu]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ α,
          ← hα_mul]
        dsimp only [a]
        ring
      have hC_sum : ∑ u ∈ C, sx u = t2 := by
        have hterm : ∀ u ∈ C, sx u = β * (dx⁻¹ - dy⁻¹) := fun u hu ↦ by
          have huA : u ∉ A0 := Finset.disjoint_right.1 hA0_disj_C hu
          simp [sx, huA, hu]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hC_card, ← mul_assoc,
          mul_comm _ β, ← hβ_mul]
        dsimp only [c]
        ring
      have hy_sum : sx y = t3 := by
        simp [sx, hy_not_A0, hy_not_C, hγ_mul]
      rw [hA_sum, hC_sum, hy_sum]
      dsimp only [t3]
      ring
    · intro u _ hu
      simp only [S_src, Finset.mem_union, Finset.mem_singleton] at hu
      push Not at hu
      simp [sx, hu.1.1, hu.1.2, hu.2]
  have hsB_sum : ∑ u : V, sB u = b := by
    have htot : ∑ u : V, ((if u ∈ C then dy⁻¹ else 0) + sx u + sB u) = 1 := by
      simp_rw [hs_partition]
      exact (isWeightVec_neighborWeight G hxy).sum_eq_one
    simp_rw [Finset.sum_add_distrib] at htot
    have hC_part : ∑ u : V, (if u ∈ C then dy⁻¹ else 0) = T * dy⁻¹ := by
      simp [Finset.sum_ite_mem, hC_card]
    rw [hC_part, hsx_sum] at htot
    linarith [hac_eq, hb_eq]
  let A : V → V → ℝ := fun u v ↦
    (if u = v ∧ u ∈ C then dy⁻¹ else 0) +
    (if v = x then sx u else 0) +
    (if v ∈ B0 then sB u / (B0.card : ℝ) else 0)
  have hx_not_C : x ∉ C := fun hx ↦ by
    rw [SimpleGraph.mem_commonNeighborFinset] at hx
    exact G.ne_of_adj hx.1 rfl
  have hx_not_B0 : x ∉ B0 := Finset.notMem_erase x _
  have hB0_disj_C : Disjoint B0 C := by
    rw [Finset.disjoint_left]
    intro v hvB hvC
    have hv1 : v ∈ G.neighborFinset y \ G.neighborFinset x := Finset.mem_of_mem_erase hvB
    rw [Finset.mem_sdiff] at hv1
    exact hv1.2 (hC_sub_x hvC)
  have hA_coup : MeasureTheory.IsDiscreteCoupling
      (fun u ↦ if G.Adj x u then (G.degree x : ℝ)⁻¹ else 0)
      (fun v ↦ if G.Adj y v then (G.degree y : ℝ)⁻¹ else 0) A := by
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · dsimp only [A]
      have h1 : 0 ≤ (if u = v ∧ u ∈ C then dy⁻¹ else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if v = x then sx u else 0) := by
        split_ifs
        · exact hsx_nonneg u
        · exact le_rfl
      have h3 : 0 ≤ (if v ∈ B0 then sB u / (B0.card : ℝ) else 0) := by
        split_ifs
        · exact div_nonneg (hsB_nonneg u) (Nat.cast_nonneg _)
        · exact le_rfl
      linarith
    · dsimp only [A]
      simp_rw [Finset.sum_add_distrib]
      have h1 : ∑ v : V, (if u = v ∧ u ∈ C then dy⁻¹ else 0) = if u ∈ C then dy⁻¹ else 0 := by
        by_cases huC : u ∈ C <;> simp [huC]
      have h2 : ∑ v : V, (if v = x then sx u else 0) = sx u := by simp
      have h3 : ∑ v : V, (if v ∈ B0 then sB u / (B0.card : ℝ) else 0) = sB u := by
        by_cases hb0 : B0.card = 0
        · have hBempty : B0 = ∅ := Finset.card_eq_zero.1 hb0
          have hb_zero : b = 0 := by simp [b, hb0]
          have hsB_zero : sB u = 0 := by
            have hle : sB u ≤ ∑ w : V, sB w :=
              Finset.single_le_sum (fun w _ ↦ hsB_nonneg w) (Finset.mem_univ u)
            linarith [hsB_nonneg u, hsB_sum, hb_zero]
          simp [hBempty, hsB_zero]
        · simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hb0)
      rw [h1, h2, h3, hs_partition]
    · dsimp only [A]
      simp_rw [Finset.sum_add_distrib]
      by_cases hvC : v ∈ C
      · have hvx : v ≠ x := fun h ↦ hx_not_C (h ▸ hvC)
        have hvB : v ∉ B0 := Finset.disjoint_right.1 hB0_disj_C hvC
        have hyv : G.Adj y v := (SimpleGraph.mem_neighborFinset G y v).1 (hC_sub_y hvC)
        have h1 : ∑ u : V, (if u = v ∧ u ∈ C then dy⁻¹ else 0) = dy⁻¹ := by
          have : ∀ u : V, (if u = v ∧ u ∈ C then dy⁻¹ else 0) = if u = v then dy⁻¹ else 0 :=
            fun u ↦ by by_cases huv : u = v <;> simp [huv, hvC]
          simp_rw [this]
          simp
        simp [h1, hvx, hvB, hyv, dy]
      · by_cases hvx : v = x
        · subst hvx
          have h1 : ∑ u : V, (if u = v ∧ u ∈ C then dy⁻¹ else 0) = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            by_cases huv : u = v <;> simp [huv, hvC]
          simp [h1, hx_not_B0, hsx_sum, hxy.symm, dy]
        · by_cases hvB : v ∈ B0
          · have hyv : G.Adj y v := by
              have : v ∈ G.neighborFinset y \ G.neighborFinset x := Finset.mem_of_mem_erase hvB
              exact (SimpleGraph.mem_neighborFinset G y v).1 (Finset.mem_sdiff.1 this).1
            have h1 : ∑ u : V, (if u = v ∧ u ∈ C then dy⁻¹ else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              by_cases huv : u = v <;> simp [huv, hvC]
            have hBpos : B0.card ≠ 0 := Finset.card_ne_zero.2 ⟨v, hvB⟩
            have hcard_ne : (B0.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hBpos
            have hsumB : ∑ u : V, sB u / (B0.card : ℝ) = dy⁻¹ := by
              rw [← Finset.sum_div, hsB_sum]
              dsimp only [b]
              rw [mul_comm]
              exact mul_div_cancel_right₀ _ hcard_ne
            simp [h1, hvx, hvB, hsumB, hyv, dy]
          · have hnyv : ¬ G.Adj y v := by
              intro hyv
              by_cases hxv : G.Adj x v
              · exact hvC ((SimpleGraph.mem_commonNeighborFinset).2 ⟨hxv, hyv⟩)
              · have hmem : v ∈ G.neighborFinset y \ G.neighborFinset x :=
                  Finset.mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset G y v).2 hyv,
                    fun h ↦ hxv ((SimpleGraph.mem_neighborFinset G x v).1 h)⟩
                exact hvB (Finset.mem_erase.2 ⟨hvx, hmem⟩)
            have h1 : ∑ u : V, (if u = v ∧ u ∈ C then dy⁻¹ else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              by_cases huv : u = v <;> simp [huv, hvC]
            simp [h1, hvx, hvB, hnyv]
  let rA : ℝ := ∑ u ∈ A0, sB u
  let rC : ℝ := ∑ u ∈ C, sB u
  let ry : ℝ := sB y
  have hTdx : T / dx = T * dx⁻¹ := div_eq_mul_inv T dx
  have hTdy : T / dy = T * dy⁻¹ := div_eq_mul_inv T dy
  have hrA_eq : rA = max (1 - dx⁻¹ - dy⁻¹ - T / dx) 0 := by
    have hterm : ∀ u ∈ A0, sB u = (1 - α) * dx⁻¹ := fun u hu ↦ by simp [sB, hu]
    have hsum : rA = a - t1 := by
      dsimp only [rA]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        mul_comm _ (1 - α), sub_mul, one_mul, ← hα_mul]
      dsimp only [a]
      ring
    rw [hsum, hTdx]
    dsimp only [t1]
    rcases le_total a dy⁻¹ with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (by linarith [ha_eq])]
    · rw [min_eq_right h, max_eq_left (by linarith [ha_eq])]
      linarith [ha_eq]
  have hrC_nonneg : 0 ≤ rC := Finset.sum_nonneg fun u _ ↦ hsB_nonneg u
  have hr_sum : rA + rC + ry = b := by
    have hdisj1 : Disjoint A0 C := hA0_disj_C
    have hdisj2 : Disjoint (A0 ∪ C) {y} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]
      tauto
    have hsub : ∑ u ∈ S_src, sB u = ∑ u : V, sB u := by
      refine Finset.sum_subset (Finset.subset_univ S_src) fun u _ hu ↦ ?_
      simp only [S_src, Finset.mem_union, Finset.mem_singleton] at hu
      push Not at hu
      simp [sB, hu.1.1, hu.1.2, hu.2]
    rw [← hsB_sum, ← hsub]
    dsimp only [S_src, rA, rC, ry]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hry_eq : ry = dx⁻¹ - t3 := by
    dsimp only [ry]
    simp [sB, hy_not_A0, hy_not_C, sub_mul, hγ_mul]
  let wB : V → ℝ := fun u ↦
    if u = y then sB u else if u ∈ C then 2 * sB u else if u ∈ A0 then 3 * sB u else 0
  have hcost_le : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * A u v ≤
      dy⁻¹ + ry + 2 * rC + 3 * rA := by
    have hterm_le : ∀ u : V, ∑ v : V, (G.dist u v : ℝ) * A u v ≤ sx u + wB u := by
      intro u
      have hpair : ∀ v : V, (G.dist u v : ℝ) * A u v ≤
          (if v = x then sx u else 0) +
          (if v ∈ B0 then
            (if u = y then 1 else if u ∈ C then 2 else if u ∈ A0 then 3 else 0) *
              (sB u / (B0.card : ℝ)) else 0) := by
        intro v
        dsimp only [A]
        rw [mul_add, mul_add]
        have hdiag : (G.dist u v : ℝ) * (if u = v ∧ u ∈ C then dy⁻¹ else 0) = 0 := by
          split_ifs with h
          · rcases h with ⟨rfl, _⟩; simp
          · simp
        have hx_part : (G.dist u v : ℝ) * (if v = x then sx u else 0) ≤
            (if v = x then sx u else 0) := by
          split_ifs with hvx
          · subst hvx
            by_cases huS : u ∈ S_src
            · have hxu : G.Adj v u := by
                simp only [S_src, Finset.mem_union, Finset.mem_singleton] at huS
                rcases huS with (huA | huC) | rfl
                · have : u ∈ G.neighborFinset v \ G.neighborFinset y := Finset.mem_of_mem_erase huA
                  exact (SimpleGraph.mem_neighborFinset G v u).1 (Finset.mem_sdiff.1 this).1
                · exact (SimpleGraph.mem_neighborFinset G v u).1 (hC_sub_x huC)
                · exact hxy
              rw [SimpleGraph.dist_eq_one_iff_adj.2 hxu.symm]
              simp
            · have hsx0 : sx u = 0 := by
                simp only [S_src, Finset.mem_union, Finset.mem_singleton] at huS
                push Not at huS
                simp [sx, huS.1.1, huS.1.2, huS.2]
              simp [hsx0]
          · simp
        have hB_part : (G.dist u v : ℝ) * (if v ∈ B0 then sB u / (B0.card : ℝ) else 0) ≤
            (if v ∈ B0 then
              (if u = y then 1 else if u ∈ C then 2 else if u ∈ A0 then 3 else 0) *
                (sB u / (B0.card : ℝ)) else 0) := by
          split_ifs with hvB huy huC huA
          · have hyv : G.Adj y v := by
              have : v ∈ G.neighborFinset y \ G.neighborFinset x := Finset.mem_of_mem_erase hvB
              exact (SimpleGraph.mem_neighborFinset G y v).1 (Finset.mem_sdiff.1 this).1
            rw [huy, SimpleGraph.dist_eq_one_iff_adj.2 hyv]
            simp
          · have hzv : G.dist u v ≤ 2 := by
              have hzy : G.Adj u y :=
                ((SimpleGraph.mem_neighborFinset G y u).1 (hC_sub_y huC)).symm
              have hyv : G.Adj y v := by
                have : v ∈ G.neighborFinset y \ G.neighborFinset x := Finset.mem_of_mem_erase hvB
                exact (SimpleGraph.mem_neighborFinset G y v).1 (Finset.mem_sdiff.1 this).1
              exact (G.dist_le (SimpleGraph.Walk.cons hzy
                (SimpleGraph.Walk.cons hyv SimpleGraph.Walk.nil))).trans_eq (by simp)
            have hdistR : (G.dist u v : ℝ) ≤ 2 := by exact_mod_cast hzv
            exact mul_le_mul_of_nonneg_right hdistR (div_nonneg (hsB_nonneg u) (Nat.cast_nonneg _))
          · have huv : G.dist u v ≤ 3 := by
              have hux : G.Adj x u := by
                have : u ∈ G.neighborFinset x \ G.neighborFinset y := Finset.mem_of_mem_erase huA
                exact (SimpleGraph.mem_neighborFinset G x u).1 (Finset.mem_sdiff.1 this).1
              have hyv : G.Adj y v := by
                have : v ∈ G.neighborFinset y \ G.neighborFinset x := Finset.mem_of_mem_erase hvB
                exact (SimpleGraph.mem_neighborFinset G y v).1 (Finset.mem_sdiff.1 this).1
              exact G.dist_le_three_of_adj_of_adj hxy hux hyv
            have hdistR : (G.dist u v : ℝ) ≤ 3 := by exact_mod_cast huv
            exact mul_le_mul_of_nonneg_right hdistR (div_nonneg (hsB_nonneg u) (Nat.cast_nonneg _))
          · have hsB0 : sB u = 0 := by simp [sB, huA, huC, huy]
            simp [hsB0]
          · simp
        linarith
      refine (Finset.sum_le_sum fun v _ ↦ hpair v).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x]
      simp only [Finset.mem_univ, ↓reduceIte, add_right_inj]
      by_cases hb0 : B0.card = 0
      · have hBempty : B0 = ∅ := Finset.card_eq_zero.1 hb0
        have hb_zero : b = 0 := by simp [b, hb0]
        have hsB_zero : sB u = 0 := by
          have hle : sB u ≤ ∑ w : V, sB w :=
            Finset.single_le_sum (fun w _ ↦ hsB_nonneg w) (Finset.mem_univ u)
          linarith [hsB_nonneg u, hsB_sum, hb_zero]
        simp [wB, hBempty, hsB_zero]
      · simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have hcard_ne : (B0.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb0
        have hcancel : (B0.card : ℝ) * ((if u = y then (1 : ℝ) else if u ∈ C then 2
            else if u ∈ A0 then 3 else 0) * (sB u / (B0.card : ℝ))) =
            (if u = y then (1 : ℝ) else if u ∈ C then 2 else if u ∈ A0 then 3 else 0) *
              sB u := by
          calc (B0.card : ℝ) * ((if u = y then (1 : ℝ) else if u ∈ C then 2
                else if u ∈ A0 then 3 else 0) * (sB u / (B0.card : ℝ)))
              = (if u = y then (1 : ℝ) else if u ∈ C then 2 else if u ∈ A0 then 3 else 0) *
                  ((B0.card : ℝ) * (sB u / (B0.card : ℝ))) := by ring
            _ = (if u = y then (1 : ℝ) else if u ∈ C then 2 else if u ∈ A0 then 3 else 0) *
                  sB u := by rw [mul_div_cancel₀ _ hcard_ne]
        rw [hcancel]
        dsimp only [wB]
        split_ifs <;> ring
    refine (Finset.sum_le_sum fun u _ ↦ hterm_le u).trans_eq ?_
    rw [Finset.sum_add_distrib, hsx_sum, add_assoc, add_assoc]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S_src)]
    · have hdisj1 : Disjoint A0 C := hA0_disj_C
      have hdisj2 : Disjoint (A0 ∪ C) {y} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union]
        tauto
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      have hy_t : wB y = ry := by simp [wB, ry]
      have hC_t : ∑ u ∈ C, wB u = 2 * rC := by
        have hterm : ∀ u ∈ C, wB u = 2 * sB u := fun u hu ↦ by
          have huy : u ≠ y := fun h ↦ hy_not_C (h ▸ hu)
          simp [wB, huy, hu]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hA_t : ∑ u ∈ A0, wB u = 3 * rA := by
        have hterm : ∀ u ∈ A0, wB u = 3 * sB u := fun u hu ↦ by
          have huy : u ≠ y := fun h ↦ hy_not_A0 (h ▸ hu)
          have huC : u ∉ C := Finset.disjoint_left.1 hA0_disj_C hu
          simp [wB, huy, huC, hu]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      rw [hy_t, hC_t, hA_t]
      ring
    · intro u _ hu
      simp only [S_src, Finset.mem_union, Finset.mem_singleton] at hu
      push Not at hu
      simp [wB, hu.2, hu.1.2, hu.1.1]
  have hcurv : 1 - (dy⁻¹ + ry + 2 * rC + 3 * rA) ≤ G.ollivierRicci x y :=
    (sub_le_sub_left hcost_le 1).trans (ollivierRicci_ge_of_isDiscreteCoupling G hxy hA_coup)
  have hrAC_eq : rA + rC = max (1 - dx⁻¹ - dy⁻¹ - T / dy) 0 := by
    have : rA + rC = b - ry := by linarith [hr_sum]
    rw [this, hry_eq, hTdy]
    dsimp only [t3]
    rcases le_total (a + c) dy⁻¹ with h | h
    · have hmin : t1 + t2 = a + c := by rw [← h12, min_eq_left h]
      rw [max_eq_right (by linarith [hac_eq])]
      linarith [hb_eq, hac_eq]
    · have hmin : t1 + t2 = dy⁻¹ := by rw [← h12, min_eq_right h]
      rw [max_eq_left (by linarith [hac_eq])]
      linarith [hb_eq, hac_eq]
  have hcost_eq : dy⁻¹ + ry + 2 * rC + 3 * rA =
      1 - T / dy + max (1 - dx⁻¹ - dy⁻¹ - T / dy) 0 + max (1 - dx⁻¹ - dy⁻¹ - T / dx) 0 := by
    have hsplit : dy⁻¹ + ry + 2 * rC + 3 * rA = (dy⁻¹ + b) + (rA + rC) + rA := by
      linarith [hr_sum]
    rw [hsplit, hrAC_eq, hrA_eq, hTdy]
    linarith [hb_eq]
  dsimp only [dx, dy, T] at hcost_eq hcurv
  linarith

/-- Jost–Liu lower bound on Ollivier–Ricci curvature: for any pair of neighboring vertices
`x, y` in a finite simple graph `G`,
`κ(x, y) ≥ -(1 - 1/d_x - 1/d_y - #(x,y)/min(d_x, d_y))_+`
` - (1 - 1/d_x - 1/d_y - #(x,y)/max(d_x, d_y))_+ + #(x,y)/max(d_x, d_y)`. -/
theorem jost_liu_lower_bound_le_ollivierRicci {x y : V} (hxy : G.Adj x y) :
    -max (1 - (G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹ -
        (G.commonNeighborCount x y : ℝ) / min (G.degree x : ℝ) (G.degree y : ℝ)) 0 -
      max (1 - (G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹ -
        (G.commonNeighborCount x y : ℝ) / max (G.degree x : ℝ) (G.degree y : ℝ)) 0 +
      (G.commonNeighborCount x y : ℝ) / max (G.degree x : ℝ) (G.degree y : ℝ) ≤
    G.ollivierRicci x y := by
  rcases le_total (G.degree x) (G.degree y) with hdeg | hdeg
  · have hdegR : (G.degree x : ℝ) ≤ (G.degree y : ℝ) := Nat.cast_le.2 hdeg
    rw [min_eq_left hdegR, max_eq_right hdegR]
    exact jost_liu_lower_bound_of_degree_le G hxy hdeg
  · have hdegR : (G.degree y : ℝ) ≤ (G.degree x : ℝ) := Nat.cast_le.2 hdeg
    rw [min_eq_right hdegR, max_eq_left hdegR, G.ollivierRicci_comm,
      SimpleGraph.commonNeighborCount_symm]
    have hsym := jost_liu_lower_bound_of_degree_le G hxy.symm hdeg
    have hswap : 1 - (G.degree y : ℝ)⁻¹ - (G.degree x : ℝ)⁻¹ =
        1 - (G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹ := by ring
    simpa only [hswap] using hsym

/-- **Tightness squeeze** for the Jost–Liu bounds: whenever both positive parts in the Jost–Liu
lower bound vanish, Ollivier–Ricci curvature equals `#(x, y) / max(d_x, d_y)`. -/
theorem ollivierRicci_eq_of_jost_liu_tight {x y : V} (hxy : G.Adj x y)
    (h1 : 1 - (G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹ -
      (G.commonNeighborCount x y : ℝ) / min (G.degree x : ℝ) (G.degree y : ℝ) ≤ 0)
    (h2 : 1 - (G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹ -
      (G.commonNeighborCount x y : ℝ) / max (G.degree x : ℝ) (G.degree y : ℝ) ≤ 0) :
    G.ollivierRicci x y =
      (G.commonNeighborCount x y : ℝ) / max (G.degree x : ℝ) (G.degree y : ℝ) := by
  have hup := ollivierRicci_le_commonNeighborCount_div_max G hxy
  have hlow := jost_liu_lower_bound_le_ollivierRicci G hxy
  rw [max_eq_right h1, max_eq_right h2] at hlow
  linarith

end JostLiuBounds

end Papers.arxiv_2605_30830
