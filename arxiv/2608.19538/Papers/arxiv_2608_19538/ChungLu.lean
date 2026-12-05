module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Mao, "A simple and practical
   $o(\sqrt{n})$-time algorithm for shortest paths in power law graphs", arXiv:2608.19538,
   https://arxiv.org/abs/2608.19538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Chung–Lu Random Graph Model, Set-Edge Bound (Lemma 2.3), and Incident Chernoff Bounds

This module formalizes the Chung–Lu random graph model $G(\mathcal{W})$ from Section 2
(`main.tex`, lines 520–555) of `arXiv:2608.19538`, proves
Lemma 2.3 (`\label{lem:set-edge}`, Chung–Lu Lemma 9), and establishes exact expectation,
two-hop common-neighbor, and Chernoff concentration inequalities for incident edge sums
under the Chung–Lu probability measure.

## Main definitions

- `Papers.arxiv_2608_19538.ChungLuWeights`: Valid Chung–Lu expected-degree weight sequence
  with nonnegative weights, positive total weight $W = \sum_v w_v$, and $\max_v w_v^2 \le W$.
- `Papers.arxiv_2608_19538.totalWeight`, `normFactor`, `edgeProb`, `volumePow`, `volume`,
  `secondOrderAvgDeg`, `vertexDegree`, `incidentWeightSum`, `degreeVolume`,
  `neighborDegreeVolume`.
- `Papers.arxiv_2608_19538.chungLuMeasure`: Product Bernoulli probability measure on
  `SimpleGraph V` with independent edge probabilities $p_{uv} = w_u w_v / W$.

## Main results

- `Papers.arxiv_2608_19538.lem_set_edge`: Lemma 2.3: for disjoint
  $S, T \subseteq V$ with $\mathrm{Vol}(S)\mathrm{Vol}(T)/W \ge c$,
  $\Pr(\mathrm{dist}(S, T) > 1) \le e^{-c}$.
- `Papers.arxiv_2608_19538.chungLuMeasure_real_no_common_neighbor`: Exact product formula
  for the probability that two distinct vertices share no common neighbor in a disjoint set $T$.
- `Papers.arxiv_2608_19538.chungLu_weighted_incident_upper_chernoff`,
  `Papers.arxiv_2608_19538.chungLu_incident_lower_chernoff`,
  `Papers.arxiv_2608_19538.chungLu_degree_lower_chernoff`, and
  `Papers.arxiv_2608_19538.chungLu_degree_upper_chernoff`: Exponential concentration bounds
  for weighted and unweighted sums over incident edges of a vertex.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2608_19538

section Weights

/-- A valid Chung–Lu expected-degree weight sequence on a finite vertex set `V`
(`main.tex`, lines 520–526): nonnegative weights $w_v \ge 0$ with positive total weight
$W = \sum_v w_v > 0$ and $\max_v w_v^2 \le W$. -/
@[ext]
structure ChungLuWeights (V : Type*) [Fintype V] where
  /-- Expected-degree weight $w_v$ assigned to vertex `v`. -/
  weight : V → ℝ
  /-- All vertex weights are nonnegative. -/
  weight_nonneg : ∀ v : V, 0 ≤ weight v
  /-- The total vertex weight $W = \sum_v w_v$ is strictly positive. -/
  totalWeight_pos : 0 < ∑ v : V, weight v
  /-- Chung–Lu normalization condition $w_v^2 \le W$ ensuring $w_u w_v / W \le 1$. -/
  max_sq_le_total : ∀ v : V, (weight v) ^ 2 ≤ ∑ u : V, weight u

variable {V : Type*} [Fintype V]

/-- Total vertex weight $W = \sum_{v \in V} w_v$ (`main.tex`, line 524). -/
def totalWeight (W : ChungLuWeights V) : ℝ := ∑ v : V, W.weight v

/-- Chung–Lu normalization factor $\rho = 1 / W$ (`main.tex`, line 638). -/
noncomputable def normFactor (W : ChungLuWeights V) : ℝ := (totalWeight W)⁻¹

/-- Independent Chung–Lu edge probability $p_{uv} = w_u w_v / W$ (`main.tex`, line 522). -/
noncomputable def edgeProb (W : ChungLuWeights V) (u v : V) : ℝ :=
  W.weight u * W.weight v / totalWeight W

/-- Higher-order weight volume $\mathrm{Vol}_k(S) = \sum_{v \in S} w_v^k$ (`main.tex`, line 528). -/
def volumePow (W : ChungLuWeights V) (k : ℕ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, (W.weight v) ^ k

/-- Weight volume $\mathrm{Vol}(S) = \mathrm{Vol}_1(S) = \sum_{v \in S} w_v$
(`main.tex`, lines 526, 530). -/
def volume (W : ChungLuWeights V) (S : Finset V) : ℝ := volumePow W 1 S

/-- Second-order average degree $\widetilde{d} = \mathrm{Vol}_2(V) / \mathrm{Vol}(V)$
(`main.tex`, line 532). -/
noncomputable def secondOrderAvgDeg (W : ChungLuWeights V) : ℝ :=
  volumePow W 2 Finset.univ / volume W Finset.univ

/-- Noncomputable classical vertex degree `deg_G(u)` requiring no `DecidableRel G.Adj`. -/
noncomputable def vertexDegree (G : SimpleGraph V) (u : V) : ℕ := by
  classical
  exact G.degree u

/-- Classical count of neighbors of `u` inside a finset `T`. -/
noncomputable def incidentCount (G : SimpleGraph V) (u : V) (T : Finset V) : ℕ := by
  classical
  exact (T.filter fun v ↦ G.Adj u v).card

/-- Classical weighted sum $\sum_{v \in T} a_v \mathbf{1}_{u \sim v}$ over neighbors of `u`. -/
noncomputable def incidentWeightSum (G : SimpleGraph V) (u : V) (T : Finset V) (a : V → ℝ) : ℝ := by
  classical
  exact ∑ v ∈ T, if G.Adj u v then a v else 0

/-- Graph degree volume $\mathrm{Vol}(S) = \sum_{v \in S} \deg_G(v)$
(`main.tex`, lines 655–657). -/
def degreeVolume (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ∑ v ∈ S, (G.degree v : ℝ)

/-- Total degree volume of the neighborhood of `u`, $D_{\delta(u)} = \sum_{v \in \delta(u)} \deg(v)$
(`main.tex`, lines 667–669, 699). -/
def neighborDegreeVolume (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℝ :=
  degreeVolume G (G.neighborFinset u)

/-- Classical degree volume $\sum_{v \in S} \deg_G(v)$ requiring no `DecidableRel G.Adj`. -/
noncomputable def degreeVolumeClassical (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ v ∈ S, (vertexDegree G v : ℝ)

/-- `vertexDegree` agrees with `SimpleGraph.degree` whenever `[DecidableRel G.Adj]` is present. -/
@[simp]
theorem vertexDegree_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    vertexDegree G u = G.degree u := by
  classical
  simp only [vertexDegree, SimpleGraph.degree]
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset]

omit [Fintype V] in
/-- `incidentCount` agrees with `(T.filter (G.Adj u)).card` whenever `[DecidableRel G.Adj]`. -/
@[simp]
theorem incidentCount_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (T : Finset V) :
    incidentCount G u T = (T.filter fun v ↦ G.Adj u v).card := by
  classical
  simp only [incidentCount]
  congr 1
  ext v
  simp only [Finset.mem_filter]

/-- `degreeVolumeClassical` agrees with `degreeVolume` whenever `[DecidableRel G.Adj]`. -/
@[simp]
theorem degreeVolumeClassical_eq_degreeVolume (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : degreeVolumeClassical G S = degreeVolume G S := by
  simp only [degreeVolumeClassical, degreeVolume, vertexDegree_eq_degree]

omit [Fintype V] in
/-- `incidentWeightSum` on constant weight `1` equals `incidentCount`. -/
theorem incidentWeightSum_one (G : SimpleGraph V) (u : V) (T : Finset V) :
    incidentWeightSum G u T (fun _ ↦ 1) = (incidentCount G u T : ℝ) := by
  classical
  simp only [incidentWeightSum, incidentCount, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `vertexDegree G u` equals `incidentCount G u (Finset.univ.erase u)`. -/
theorem vertexDegree_eq_incidentCount_erase [DecidableEq V] (G : SimpleGraph V) (u : V) :
    vertexDegree G u = incidentCount G u (Finset.univ.erase u) := by
  classical
  rw [vertexDegree_eq_degree, incidentCount_eq_card, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
    and_true]
  exact ⟨fun h ↦ ⟨h.ne.symm, h⟩, fun h ↦ h.2⟩

/-- Positivity of `totalWeight W`. -/
theorem totalWeight_pos (W : ChungLuWeights V) : 0 < totalWeight W :=
  W.totalWeight_pos

/-- Positivity of `normFactor W`. -/
theorem normFactor_pos (W : ChungLuWeights V) : 0 < normFactor W :=
  inv_pos.mpr W.totalWeight_pos

/-- Formula for `edgeProb W u v`. -/
theorem edgeProb_eq (W : ChungLuWeights V) (u v : V) :
    edgeProb W u v = W.weight u * W.weight v / totalWeight W := by
  simp only [edgeProb]

/-- Formula for `volumePow W k S`. -/
theorem volumePow_eq_sum (W : ChungLuWeights V) (k : ℕ) (S : Finset V) :
    volumePow W k S = ∑ v ∈ S, (W.weight v) ^ k := by
  simp only [volumePow]

/-- Formula for `degreeVolume G S`. -/
theorem degreeVolume_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    degreeVolume G S = ∑ v ∈ S, (G.degree v : ℝ) := by
  simp only [degreeVolume]

/-- Formula for `neighborDegreeVolume G u`. -/
theorem neighborDegreeVolume_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    neighborDegreeVolume G u = degreeVolume G (G.neighborFinset u) := by
  simp only [neighborDegreeVolume]

omit [Fintype V] in
/-- Monotonicity of `incidentWeightSum` in the vertex subset for nonnegative weights. -/
theorem incidentWeightSum_mono_subset (G : SimpleGraph V) (u : V) {S T : Finset V} (h : S ⊆ T)
    {a : V → ℝ} (ha : ∀ v ∈ T, 0 ≤ a v) :
    incidentWeightSum G u S a ≤ incidentWeightSum G u T a := by
  classical
  simp only [incidentWeightSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun v hv _ ↦ by
    split_ifs <;> [exact ha v hv; exact le_rfl]

omit [Fintype V] in
/-- Monotonicity of `incidentWeightSum` in the weight function. -/
theorem incidentWeightSum_mono_weight (G : SimpleGraph V) (u : V) (T : Finset V)
    {a b : V → ℝ} (hab : ∀ v ∈ T, a v ≤ b v) :
    incidentWeightSum G u T a ≤ incidentWeightSum G u T b := by
  classical
  simp only [incidentWeightSum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  split_ifs
  · exact hab v hv
  · exact le_rfl

omit [Fintype V] in
/-- Scaling of `incidentWeightSum` by a constant factor. -/
theorem incidentWeightSum_const_mul (G : SimpleGraph V) (u : V) (T : Finset V)
    (c : ℝ) (a : V → ℝ) :
    incidentWeightSum G u T (fun v ↦ c * a v) = c * incidentWeightSum G u T a := by
  classical
  simp only [incidentWeightSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

omit [Fintype V] in
/-- Additivity of `incidentWeightSum` in the weight function. -/
theorem incidentWeightSum_add_weight (G : SimpleGraph V) (u : V) (T : Finset V)
    (a b : V → ℝ) :
    incidentWeightSum G u T (fun v ↦ a v + b v) =
      incidentWeightSum G u T a + incidentWeightSum G u T b := by
  classical
  simp only [incidentWeightSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

omit [Fintype V] in
/-- Additivity of `incidentWeightSum` over disjoint finsets. -/
theorem incidentWeightSum_union_of_disjoint [DecidableEq V] (G : SimpleGraph V) (u : V)
    {S T : Finset V} (h : Disjoint S T) (a : V → ℝ) :
    incidentWeightSum G u (S ∪ T) a =
      incidentWeightSum G u S a + incidentWeightSum G u T a := by
  classical
  simp only [incidentWeightSum, Finset.sum_union h]

omit [Fintype V] in
/-- `incidentWeightSum` vanishes when `u` has no neighbors in `T`. -/
theorem incidentWeightSum_eq_zero_of_no_adj (G : SimpleGraph V) (u : V) (T : Finset V)
    (a : V → ℝ) (hno : ∀ v ∈ T, ¬ G.Adj u v) :
    incidentWeightSum G u T a = 0 := by
  classical
  simp only [incidentWeightSum]
  exact Finset.sum_eq_zero fun v hv ↦ by simp [hno v hv]

omit [Fintype V] in
/-- Single-neighbor lower bound for `incidentWeightSum` with nonnegative weights. -/
theorem single_le_incidentWeightSum (G : SimpleGraph V) (u : V) {T : Finset V}
    {v : V} (hv : v ∈ T) (hadj : G.Adj u v) {a : V → ℝ} (ha : ∀ w ∈ T, 0 ≤ a w) :
    a v ≤ incidentWeightSum G u T a := by
  classical
  simp only [incidentWeightSum]
  have h1 : (if G.Adj u v then a v else 0) = a v := by simp [hadj]
  rw [← h1]
  exact Finset.single_le_sum (f := fun w ↦ if G.Adj u w then a w else 0)
    (fun w hw ↦ by split_ifs <;> [exact ha w hw; exact le_rfl]) hv

omit [Fintype V] in
/-- Monotonicity of `incidentCount` in the vertex subset. -/
theorem incidentCount_mono_subset (G : SimpleGraph V) (u : V) {S T : Finset V} (h : S ⊆ T) :
    incidentCount G u S ≤ incidentCount G u T := by
  classical
  simp only [incidentCount]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- `edgeProb` is symmetric in its two vertices. -/
theorem edgeProb_comm (W : ChungLuWeights V) (u v : V) :
    edgeProb W u v = edgeProb W v u := by
  simp only [edgeProb, mul_comm]

/-- `edgeProb` is nonnegative. -/
theorem edgeProb_nonneg (W : ChungLuWeights V) (u v : V) : 0 ≤ edgeProb W u v :=
  div_nonneg (mul_nonneg (W.weight_nonneg u) (W.weight_nonneg v)) W.totalWeight_pos.le

/-- `edgeProb` is at most `1`, by $\max_v w_v^2 \le W$. -/
theorem edgeProb_le_one (W : ChungLuWeights V) (u v : V) : edgeProb W u v ≤ 1 := by
  rw [edgeProb, div_le_one (totalWeight_pos W)]
  have hu : (W.weight u) ^ 2 ≤ totalWeight W := W.max_sq_le_total u
  have hv : (W.weight v) ^ 2 ≤ totalWeight W := W.max_sq_le_total v
  have hsq : (W.weight u * W.weight v) ^ 2 ≤ (totalWeight W) ^ 2 := by
    calc (W.weight u * W.weight v) ^ 2
        = (W.weight u) ^ 2 * (W.weight v) ^ 2 := by ring
      _ ≤ totalWeight W * totalWeight W :=
          mul_le_mul hu hv (sq_nonneg _) W.totalWeight_pos.le
      _ = (totalWeight W) ^ 2 := by ring
  nlinarith [mul_nonneg (W.weight_nonneg u) (W.weight_nonneg v), totalWeight_pos W]

/-- `volume` equals the sum of vertex weights on `S`. -/
theorem volume_eq_sum (W : ChungLuWeights V) (S : Finset V) :
    volume W S = ∑ v ∈ S, W.weight v := by
  simp only [volume, volumePow, pow_one]

/-- `volume` is nonnegative. -/
theorem volume_nonneg (W : ChungLuWeights V) (S : Finset V) : 0 ≤ volume W S := by
  rw [volume_eq_sum]
  exact Finset.sum_nonneg fun v _ ↦ W.weight_nonneg v

/-- `volumePow` is nonnegative. -/
theorem volumePow_nonneg (W : ChungLuWeights V) (k : ℕ) (S : Finset V) :
    0 ≤ volumePow W k S :=
  Finset.sum_nonneg fun v _ ↦ pow_nonneg (W.weight_nonneg v) k

/-- `volume` on the entire vertex set equals `totalWeight`. -/
@[simp]
theorem volume_univ (W : ChungLuWeights V) : volume W Finset.univ = totalWeight W := by
  rw [volume_eq_sum, totalWeight]

/-- `volume` is monotone with respect to subset inclusion. -/
@[gcongr]
theorem volume_mono (W : ChungLuWeights V) {S T : Finset V} (h : S ⊆ T) :
    volume W S ≤ volume W T := by
  rw [volume_eq_sum, volume_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ ↦ W.weight_nonneg v

/-- `volume` of a disjoint union is the sum of volumes. -/
theorem volume_union_of_disjoint [DecidableEq V] (W : ChungLuWeights V) {S T : Finset V}
    (h : Disjoint S T) : volume W (S ∪ T) = volume W S + volume W T := by
  rw [volume_eq_sum, volume_eq_sum, volume_eq_sum, Finset.sum_union h]

/-- `degreeVolume` is nonnegative. -/
theorem degreeVolume_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    0 ≤ degreeVolume G S :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `degreeVolume` is monotone with respect to subset inclusion. -/
@[gcongr]
theorem degreeVolume_mono (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (h : S ⊆ T) : degreeVolume G S ≤ degreeVolume G T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Nat.cast_nonneg _

/-- `degreeVolume` of a disjoint union is the sum of degree volumes. -/
theorem degreeVolume_union_of_disjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (h : Disjoint S T) :
    degreeVolume G (S ∪ T) = degreeVolume G S + degreeVolume G T :=
  Finset.sum_union h

end Weights

section MeasureConstruction

/-- Non-diagonal unordered vertex pairs on `V`. -/
abbrev NonDiagPair (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

/-- Canonical bijection between Boolean edge assignments on `NonDiagPair V` and `SimpleGraph V`. -/
noncomputable def edgeBoolEquiv (V : Type*) : (NonDiagPair V → Bool) ≃ SimpleGraph V where
  toFun ω :=
    { Adj := fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
      symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  invFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  left_inv ω := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      cases hval : ω ⟨s(u, v), he⟩ <;> simp [huv, hval]
  right_inv G := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl]
    · classical
      simp only [huv, ne_eq, not_false_eq_true, exists_true_left, SimpleGraph.mem_edgeSet,
        decide_eq_true_eq]

/-- Adjacency characterization for `edgeBoolEquiv`. -/
@[simp]
theorem edgeBoolEquiv_adj (V : Type*) (ω : NonDiagPair V → Bool) (u v : V) :
    (edgeBoolEquiv V ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
  simp [edgeBoolEquiv]

/-- Edge-membership characterization for `edgeBoolEquiv`. -/
@[simp]
theorem edgeBoolEquiv_mem_edgeSet (V : Type*) (ω : NonDiagPair V → Bool) (e : NonDiagPair V) :
    e.1 ∈ (edgeBoolEquiv V ω).edgeSet ↔ ω e = true := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    simp [huv]

private lemma measurableSet_pi_bool {ι : Type*} [Finite ι] (s : Set (ι → Bool)) :
    MeasurableSet s :=
  (Set.toFinite s).measurableSet

private lemma measurable_of_finite_simpleGraph {U α : Type*} [Finite U] [MeasurableSpace α]
    (f : SimpleGraph U → α) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Measurable equivalence between Boolean edge configurations and `SimpleGraph V`. -/
noncomputable def edgeBoolMeasurableEquiv (V : Type*) [Fintype V] :
    (NonDiagPair V → Bool) ≃ᵐ SimpleGraph V where
  toEquiv := edgeBoolEquiv V
  measurable_toFun := fun _ _ ↦ measurableSet_pi_bool _
  measurable_invFun := measurable_of_finite_simpleGraph _

variable {V : Type*} [Fintype V]

/-- Edge probability associated to an unordered pair `e : Sym2 V`. -/
noncomputable def edgeProbSym2 (W : ChungLuWeights V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨edgeProb W, edgeProb_comm W⟩ e

/-- Evaluating `edgeProbSym2` on `s(u, v)` yields `edgeProb W u v`. -/
@[simp]
theorem edgeProbSym2_mk (W : ChungLuWeights V) (u v : V) :
    edgeProbSym2 W s(u, v) = edgeProb W u v := by
  simp [edgeProbSym2]

/-- `edgeProbSym2` is nonnegative. -/
theorem edgeProbSym2_nonneg (W : ChungLuWeights V) (e : Sym2 V) : 0 ≤ edgeProbSym2 W e := by
  induction e using Sym2.ind with
  | _ u v => exact edgeProb_nonneg W u v

/-- `edgeProbSym2` is at most `1`. -/
theorem edgeProbSym2_le_one (W : ChungLuWeights V) (e : Sym2 V) : edgeProbSym2 W e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v => exact edgeProb_le_one W u v

private noncomputable def edgeProbUnit (W : ChungLuWeights V) (e : NonDiagPair V) : unitInterval :=
  ⟨edgeProbSym2 W e.1, edgeProbSym2_nonneg W e.1, edgeProbSym2_le_one W e.1⟩

private noncomputable def edgeBernoulliMeasure (W : ChungLuWeights V) (e : NonDiagPair V) :
    Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (edgeProbUnit W e)

private lemma isProbabilityMeasure_edgeBernoulliMeasure (W : ChungLuWeights V) (e : NonDiagPair V) :
    IsProbabilityMeasure (edgeBernoulliMeasure W e) := by
  unfold edgeBernoulliMeasure
  infer_instance

/-- Product Bernoulli measure on Boolean edge configurations for Chung–Lu weights `W`. -/
noncomputable def chungLuConfigMeasure (W : ChungLuWeights V) :
    Measure (NonDiagPair V → Bool) := by
  classical
  let _ : Fintype (NonDiagPair V) := Fintype.ofFinite (NonDiagPair V)
  exact Measure.pi fun e : NonDiagPair V ↦ edgeBernoulliMeasure W e

/-- `chungLuConfigMeasure W` is a probability measure. -/
instance instIsProbabilityMeasureChungLuConfigMeasure (W : ChungLuWeights V) :
    IsProbabilityMeasure (chungLuConfigMeasure W) := by
  classical
  unfold chungLuConfigMeasure
  let _ : ∀ e : NonDiagPair V, IsProbabilityMeasure (edgeBernoulliMeasure W e) :=
    isProbabilityMeasure_edgeBernoulliMeasure W
  infer_instance

/-- The Chung–Lu random graph probability measure $G(\mathcal{W})$ on `SimpleGraph V`
(`main.tex`, lines 520–526), where each unordered pair $\{u, v\}$ ($u \ne v$) is included
independently with probability $p_{uv} = w_u w_v / W$. -/
noncomputable def chungLuMeasure (W : ChungLuWeights V) : Measure (SimpleGraph V) :=
  (chungLuConfigMeasure W).map (edgeBoolMeasurableEquiv V)

/-- `chungLuMeasure W` is a probability measure. -/
instance instIsProbabilityMeasureChungLuMeasure (W : ChungLuWeights V) :
    IsProbabilityMeasure (chungLuMeasure W) :=
  ⟨by
    rw [chungLuMeasure, Measure.map_apply (edgeBoolMeasurableEquiv V).measurable .univ,
      Set.preimage_univ, measure_univ]⟩

/-- Real-valued event probability under `chungLuMeasure W` via configuration preimages. -/
theorem chungLuMeasure_real_apply (W : ChungLuWeights V) (A : Set (SimpleGraph V)) :
    (chungLuMeasure W).real A =
      (chungLuConfigMeasure W).real ((edgeBoolEquiv V) ⁻¹' A) := by
  rw [chungLuMeasure, measureReal_def,
    Measure.map_apply (edgeBoolMeasurableEquiv V).measurable (Set.toFinite A).measurableSet,
    ← measureReal_def]
  rfl

/-- Real-valued weight of a Boolean outcome `b` for a single edge `e`. -/
noncomputable def edgeOutcomeWeight (W : ChungLuWeights V) (e : NonDiagPair V) (b : Bool) : ℝ :=
  if b then edgeProbSym2 W e.1 else 1 - edgeProbSym2 W e.1

private lemma sum_edgeOutcomeWeight_bool (W : ChungLuWeights V) (e : NonDiagPair V) :
    ∑ b : Bool, edgeOutcomeWeight W e b = 1 := by
  simp [edgeOutcomeWeight]

private lemma edgeBernoulliMeasure_singleton_toReal (W : ChungLuWeights V)
    (e : NonDiagPair V) (b : Bool) :
    ((edgeBernoulliMeasure W e) {b}).toReal = edgeOutcomeWeight W e b := by
  rw [edgeBernoulliMeasure, ProbabilityTheory.bernoulliMeasure_apply (edgeProbUnit W e)
    (measurableSet_singleton b)]
  cases b <;> simp [edgeOutcomeWeight, edgeProbUnit, unitInterval.symm]

private lemma chungLuConfigMeasure_singleton_toReal [Fintype (NonDiagPair V)]
    (W : ChungLuWeights V) (ω : NonDiagPair V → Bool) :
    ((chungLuConfigMeasure W) {ω}).toReal =
      ∏ e : NonDiagPair V, edgeOutcomeWeight W e (ω e) := by
  classical
  have hpi : {ω} = Set.univ.pi (fun e : NonDiagPair V ↦ {ω e}) := by
    ext η; simp [funext_iff]
  unfold chungLuConfigMeasure
  have hinst : Fintype.ofFinite (NonDiagPair V) = ‹Fintype (NonDiagPair V)› := Subsingleton.elim _ _
  let _ : ∀ e : NonDiagPair V, IsProbabilityMeasure (edgeBernoulliMeasure W e) :=
    isProbabilityMeasure_edgeBernoulliMeasure W
  rw [hinst, hpi, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact edgeBernoulliMeasure_singleton_toReal W e (ω e)

private lemma integral_chungLuConfigMeasure [Fintype (NonDiagPair V)] [DecidableEq (NonDiagPair V)]
    (W : ChungLuWeights V) (f : (NonDiagPair V → Bool) → ℝ) :
    ∫ ω, f ω ∂(chungLuConfigMeasure W) =
      ∑ ω : NonDiagPair V → Bool, (∏ e : NonDiagPair V, edgeOutcomeWeight W e (ω e)) * f ω := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.real_def, chungLuConfigMeasure_singleton_toReal, smul_eq_mul]

private lemma integral_chungLuMeasure_eq_sum [Fintype (NonDiagPair V)] [DecidableEq (NonDiagPair V)]
    (W : ChungLuWeights V) (f : SimpleGraph V → ℝ) :
    ∫ G, f G ∂(chungLuMeasure W) =
      ∑ ω : NonDiagPair V → Bool,
        (∏ e : NonDiagPair V, edgeOutcomeWeight W e (ω e)) * f (edgeBoolEquiv V ω) := by
  unfold chungLuMeasure
  rw [integral_map (edgeBoolMeasurableEquiv V).measurable.aemeasurable
    (measurable_of_finite_simpleGraph f).aestronglyMeasurable]
  exact integral_chungLuConfigMeasure W (fun ω ↦ f (edgeBoolEquiv V ω))

private lemma integral_chungLuConfig_prod [Fintype (NonDiagPair V)]
    (W : ChungLuWeights V) (g : NonDiagPair V → Bool → ℝ) :
    ∫ ω, (∏ e : NonDiagPair V, g e (ω e)) ∂(chungLuConfigMeasure W) =
      ∏ e : NonDiagPair V,
        (edgeProbSym2 W e.1 * g e true + (1 - edgeProbSym2 W e.1) * g e false) := by
  classical
  rw [integral_chungLuConfigMeasure]
  have h1 : ∀ ω : NonDiagPair V → Bool,
      (∏ e : NonDiagPair V, edgeOutcomeWeight W e (ω e)) * (∏ e : NonDiagPair V, g e (ω e)) =
        ∏ e : NonDiagPair V, (edgeOutcomeWeight W e (ω e) * g e (ω e)) := fun ω ↦ by
    rw [← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun e b ↦ edgeOutcomeWeight W e b * g e b)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp [edgeOutcomeWeight]

/-- Product expectation over a subset `E` of non-diagonal edges under `chungLuMeasure W`. -/
theorem integral_chungLuMeasure_prod_edges (W : ChungLuWeights V)
    (E : Finset (NonDiagPair V)) (g : NonDiagPair V → Bool → ℝ) :
    ∫ G, (∏ e ∈ E, g e (@decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)))
      ∂(chungLuMeasure W) =
      ∏ e ∈ E, (edgeProbSym2 W e.1 * g e true + (1 - edgeProbSym2 W e.1) * g e false) := by
  classical
  let _ : Fintype (NonDiagPair V) := Fintype.ofFinite (NonDiagPair V)
  rw [integral_chungLuMeasure_eq_sum]
  let g' : NonDiagPair V → Bool → ℝ := fun e b ↦ if e ∈ E then g e b else 1
  have hfun : ∀ ω : NonDiagPair V → Bool,
      (∏ e ∈ E, g e (@decide (e.1 ∈ (edgeBoolEquiv V ω).edgeSet) (Classical.propDecidable _))) =
        ∏ e : NonDiagPair V, g' e (ω e) := fun ω ↦ by
    rw [← Finset.prod_subset (Finset.subset_univ E)]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [g', he]
    · intro e _ he; simp [g', he]
  simp_rw [hfun]
  rw [← integral_chungLuConfigMeasure, integral_chungLuConfig_prod]
  rw [← Finset.prod_subset (Finset.subset_univ E)]
  · refine Finset.prod_congr rfl fun e he ↦ ?_
    simp [g', he]
  · intro e _ he; simp [g', he]

/-- Real event probability as the expectation of its `0`/`1` indicator under `chungLuMeasure W`. -/
theorem chungLuMeasure_real_eq_integral_indicator (W : ChungLuWeights V)
    (A : Set (SimpleGraph V)) :
    (chungLuMeasure W).real A =
      ∫ G, A.indicator (fun _ ↦ (1 : ℝ)) G ∂(chungLuMeasure W) := by
  have hm : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]

/-- Exact cylinder probability for fixing edge states on a finset `E` of non-diagonal pairs. -/
theorem chungLuMeasure_real_cylinder (W : ChungLuWeights V)
    (E : Finset (NonDiagPair V)) (b : NonDiagPair V → Bool) :
    (chungLuMeasure W).real {G : SimpleGraph V | ∀ e ∈ E, (e.1 ∈ G.edgeSet ↔ b e = true)} =
      ∏ e ∈ E, (if b e then edgeProbSym2 W e.1 else 1 - edgeProbSym2 W e.1) := by
  classical
  rw [chungLuMeasure_real_eq_integral_indicator]
  let g : NonDiagPair V → Bool → ℝ := fun e x ↦ if x = b e then 1 else 0
  have hind : ∀ G : SimpleGraph V,
      {G : SimpleGraph V | ∀ e ∈ E, (e.1 ∈ G.edgeSet ↔ b e = true)}.indicator (fun _ ↦ (1 : ℝ)) G =
        ∏ e ∈ E, g e (@decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) := fun G ↦ by
    by_cases hG : ∀ e ∈ E, (e.1 ∈ G.edgeSet ↔ b e = true)
    · rw [Set.indicator_of_mem hG]
      symm
      refine Finset.prod_eq_one fun e he ↦ ?_
      have heq : @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _) = b e := by
        cases hb : b e
        · have hnot : e.1 ∉ G.edgeSet := fun hm ↦ Bool.false_ne_true (hb ▸ (hG e he).mp hm)
          simp [hnot]
        · have hmem : e.1 ∈ G.edgeSet := (hG e he).mpr hb
          simp [hmem]
      simp [g, heq]
    · rw [Set.indicator_of_notMem hG]
      push Not at hG
      rcases hG with ⟨e, he, hne⟩
      symm
      refine Finset.prod_eq_zero he ?_
      have hne' : @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _) ≠ b e := by
        intro heq
        rcases hne with ⟨hmem, hbf⟩ | ⟨hnot, hbt⟩
        · have : true = b e := by simpa [hmem] using heq
          exact hbf this.symm
        · have : false = b e := by simpa [hnot] using heq
          exact Bool.false_ne_true (this.trans hbt)
      simp [g, hne']
  simp_rw [hind]
  rw [integral_chungLuMeasure_prod_edges]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases hb : b e <;> simp [g, hb]

/-- Exact single-edge probability: for $u \ne v$, $\Pr(u \sim v) = w_u w_v / W$. -/
theorem chungLuMeasure_real_adj (W : ChungLuWeights V) {u v : V} (huv : u ≠ v) :
    (chungLuMeasure W).real {G : SimpleGraph V | G.Adj u v} = edgeProb W u v := by
  classical
  let e₀ : NonDiagPair V := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  have hset : {G : SimpleGraph V | G.Adj u v} =
      {G : SimpleGraph V | ∀ e ∈ ({e₀} : Finset (NonDiagPair V)),
        (e.1 ∈ G.edgeSet ↔ (fun _ ↦ true) e = true)} := by
    ext G; simp [e₀]
  rw [hset, chungLuMeasure_real_cylinder]
  simp [e₀]

/-- Exact probability that a vertex `u` has no neighbors in `T` (for `u ∉ T`). -/
theorem chungLuMeasure_real_no_edges_from (W : ChungLuWeights V)
    (u : V) (T : Finset V) (hu : u ∉ T) :
    (chungLuMeasure W).real {G : SimpleGraph V | ∀ v ∈ T, ¬ G.Adj u v} =
      ∏ v ∈ T, (1 - edgeProb W u v) := by
  classical
  let emb : {x // x ∈ T} → NonDiagPair V := fun v ↦
    ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hu (h ▸ v.2))⟩
  let E : Finset (NonDiagPair V) := T.attach.image emb
  have hset : {G : SimpleGraph V | ∀ v ∈ T, ¬ G.Adj u v} =
      {G : SimpleGraph V | ∀ e ∈ E, (e.1 ∈ G.edgeSet ↔ (fun _ ↦ false) e = true)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Bool.false_eq_true, iff_false, E, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, forall_exists_index]
    constructor
    · intro h e v hv he; rw [← he]; exact h v hv
    · intro h v hv
      exact h (emb ⟨v, hv⟩) v hv rfl
  rw [hset, chungLuMeasure_real_cylinder]
  have hinj : ∀ a ∈ T.attach, ∀ b ∈ T.attach, emb a = emb b → a = b := by
    intro a _ b _ hab
    have hpair : s(u, a.1) = s(u, b.1) := congrArg Subtype.val hab
    rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · exfalso; exact hu (h1 ▸ b.2)
  rw [Finset.prod_image hinj, ← Finset.prod_attach T (fun v ↦ 1 - edgeProb W u v)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp [emb]

/-- Exact probability that no edge crosses between two disjoint vertex sets `S` and `T`. -/
theorem chungLuMeasure_real_no_edges_between (W : ChungLuWeights V)
    (S T : Finset V) (hST : Disjoint S T) :
    (chungLuMeasure W).real {G : SimpleGraph V | ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v} =
      ∏ u ∈ S, ∏ v ∈ T, (1 - edgeProb W u v) := by
  classical
  have hne : ∀ x ∈ S ×ˢ T, x.1 ≠ x.2 := fun x hx h ↦
    Finset.disjoint_left.mp hST (Finset.mem_product.mp hx).1 (h ▸ (Finset.mem_product.mp hx).2)
  let emb : {x // x ∈ S ×ˢ T} → NonDiagPair V := fun x ↦
    ⟨s(x.1.1, x.1.2), Sym2.mk_isDiag_iff.not.mpr (hne x.1 x.2)⟩
  let E : Finset (NonDiagPair V) := (S ×ˢ T).attach.image emb
  have hset : {G : SimpleGraph V | ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v} =
      {G : SimpleGraph V | ∀ e ∈ E, (e.1 ∈ G.edgeSet ↔ (fun _ ↦ false) e = true)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Bool.false_eq_true, iff_false, E, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, forall_exists_index]
    constructor
    · intro h e x hx he
      rw [← he]
      exact h x.1 (Finset.mem_product.mp hx).1 x.2 (Finset.mem_product.mp hx).2
    · intro h u hu v hv
      have hmem : (u, v) ∈ S ×ˢ T := Finset.mem_product.mpr ⟨hu, hv⟩
      exact h (emb ⟨(u, v), hmem⟩) (u, v) hmem rfl
  rw [hset, chungLuMeasure_real_cylinder]
  have hinj : ∀ a ∈ (S ×ˢ T).attach, ∀ b ∈ (S ×ˢ T).attach, emb a = emb b → a = b := by
    intro a _ b _ hab
    have hpair : s(a.1.1, a.1.2) = s(b.1.1, b.1.2) := congrArg Subtype.val hab
    rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso
      exact Finset.disjoint_left.mp hST (Finset.mem_product.mp a.2).1
        (h1 ▸ (Finset.mem_product.mp b.2).2)
  rw [Finset.prod_image hinj]
  rw [← Finset.prod_product', ← Finset.prod_attach (S ×ˢ T) (fun x ↦ 1 - edgeProb W x.1 x.2)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp [emb]

end MeasureConstruction

section LemmaSetEdge

/-- For disjoint sets `S, T`, `1 < G.edistSets S T` holds iff no edge joins `S` and `T`. -/
theorem one_lt_edistSets_iff_no_adj {V : Type*} (G : SimpleGraph V) {S T : Finset V}
    (hST : Disjoint S T) :
    (1 : ℕ∞) < G.edistSets (S : Set V) (T : Set V) ↔ ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v := by
  have h2 : (1 : ℕ∞) < G.edistSets (S : Set V) (T : Set V) ↔
      (2 : ℕ∞) ≤ G.edistSets (S : Set V) (T : Set V) := by
    cases h : G.edistSets (S : Set V) (T : Set V) with
    | top => simp
    | coe d =>
      constructor
      · intro hd
        have hd' : 1 < d := by exact_mod_cast hd
        exact_mod_cast (show 2 ≤ d by omega)
      · intro hd
        have hd' : 2 ≤ d := by exact_mod_cast hd
        exact_mod_cast (show 1 < d by omega)
  rw [h2, SimpleGraph.le_edistSets_iff]
  constructor
  · intro h u hu v hv hadj
    have hle := h u hu v hv
    have h1 : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    rw [h1] at hle
    exact absurd hle (by decide)
  · intro h u hu v hv
    have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hST hu (heq ▸ hv)
    have hne0 : G.edist u v ≠ 0 := fun h0 ↦ huv (SimpleGraph.edist_eq_zero_iff.mp h0)
    have hne1 : G.edist u v ≠ 1 := fun h1 ↦
      h u hu v hv (SimpleGraph.edist_eq_one_iff_adj.mp h1)
    rcases eq_or_ne (G.edist u v) ⊤ with htop | hfin
    · rw [htop]; exact le_top
    · lift G.edist u v to ℕ using hfin with d hd
      have hd0 : d ≠ 0 := by intro h0; apply hne0; simp [h0]
      have hd1 : d ≠ 1 := by intro h1; apply hne1; simp [h1]
      exact_mod_cast (show 2 ≤ d by omega)

/-- **Lemma 2.3** (`\label{lem:set-edge}`, `main.tex`, lines 546–555; Lemma 9 in Chung–Lu 2002):
for disjoint vertex subsets $S, T \subseteq V$, if $\mathrm{Vol}(S)\mathrm{Vol}(T)/W \ge c$,
then $\Pr(\mathrm{dist}(S, T) > 1) \le e^{-c}$. -/
theorem lem_set_edge {V : Type*} [Fintype V] (W : ChungLuWeights V) (S T : Finset V)
    (hST : Disjoint S T) {c : ℝ}
    (hc : c ≤ volume W S * volume W T / totalWeight W) :
    (chungLuMeasure W).real
        {G : SimpleGraph V | (1 : ℕ∞) < G.edistSets (S : Set V) (T : Set V)} ≤
      Real.exp (-c) := by
  classical
  have hset : {G : SimpleGraph V | (1 : ℕ∞) < G.edistSets (S : Set V) (T : Set V)} =
      {G : SimpleGraph V | ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v} := by
    ext G; exact one_lt_edistSets_iff_no_adj G hST
  rw [hset, chungLuMeasure_real_no_edges_between W S T hST]
  have hprod : ∏ u ∈ S, ∏ v ∈ T, (1 - edgeProb W u v) ≤
      ∏ u ∈ S, ∏ v ∈ T, Real.exp (-edgeProb W u v) := by
    refine Finset.prod_le_prod₀ (fun u _ ↦ Finset.prod_nonneg fun v _ ↦
      sub_nonneg.mpr (edgeProb_le_one W u v)) fun u _ ↦ ?_
    exact Finset.prod_le_prod₀ (fun v _ ↦ sub_nonneg.mpr (edgeProb_le_one W u v)) fun v _ ↦ by
      linarith [Real.add_one_le_exp (-edgeProb W u v)]
  have hexp : ∏ u ∈ S, ∏ v ∈ T, Real.exp (-edgeProb W u v) =
      Real.exp (-(volume W S * volume W T / totalWeight W)) := by
    have hinner : ∀ u ∈ S, ∏ v ∈ T, Real.exp (-edgeProb W u v) =
        Real.exp (∑ v ∈ T, -edgeProb W u v) := fun u _ ↦ (Real.exp_sum T _).symm
    rw [Finset.prod_congr rfl hinner, ← Real.exp_sum]
    congr 1
    simp only [Finset.sum_neg_distrib]
    congr 1
    rw [volume_eq_sum, volume_eq_sum, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_div]
    rfl
  calc ∏ u ∈ S, ∏ v ∈ T, (1 - edgeProb W u v)
      ≤ ∏ u ∈ S, ∏ v ∈ T, Real.exp (-edgeProb W u v) := hprod
    _ = Real.exp (-(volume W S * volume W T / totalWeight W)) := hexp
    _ ≤ Real.exp (-c) := Real.exp_le_exp.mpr (neg_le_neg hc)

end LemmaSetEdge

section CommonNeighborsAndChernoff

variable {V : Type*} [Fintype V]

/-- Exact probability that two distinct vertices `u, v` have no common neighbor in a set `T`
disjoint from `{u, v}`. -/
theorem chungLuMeasure_real_no_common_neighbor (W : ChungLuWeights V)
    {u v : V} (huv : u ≠ v) (T : Finset V) (hu : u ∉ T) (hv : v ∉ T) :
    (chungLuMeasure W).real {G : SimpleGraph V | ∀ x ∈ T, ¬ (G.Adj u x ∧ G.Adj v x)} =
      ∏ x ∈ T, (1 - edgeProb W u x * edgeProb W v x) := by
  classical
  let _ : Fintype (NonDiagPair V) := Fintype.ofFinite (NonDiagPair V)
  rw [chungLuMeasure_real_eq_integral_indicator, integral_chungLuMeasure_eq_sum]
  suffices hgen : ∀ (S : Finset V), u ∉ S → v ∉ S →
      ∑ ω : NonDiagPair V → Bool,
        (∏ e : NonDiagPair V, edgeOutcomeWeight W e (ω e)) *
          (∏ x ∈ S, (if (edgeBoolEquiv V ω).Adj u x ∧ (edgeBoolEquiv V ω).Adj v x
            then (0 : ℝ) else 1)) =
        ∏ x ∈ S, (1 - edgeProb W u x * edgeProb W v x) by
    have hind : ∀ ω : NonDiagPair V → Bool,
        {G : SimpleGraph V | ∀ x ∈ T, ¬ (G.Adj u x ∧ G.Adj v x)}.indicator (fun _ ↦ (1 : ℝ))
          (edgeBoolEquiv V ω) =
          ∏ x ∈ T, (if (edgeBoolEquiv V ω).Adj u x ∧ (edgeBoolEquiv V ω).Adj v x
            then (0 : ℝ) else 1) := fun ω ↦ by
      by_cases hT : ∀ x ∈ T, ¬ ((edgeBoolEquiv V ω).Adj u x ∧ (edgeBoolEquiv V ω).Adj v x)
      · rw [Set.indicator_of_mem hT]
        symm
        exact Finset.prod_eq_one fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hT x hx)
      · rw [Set.indicator_of_notMem hT]
        push Not at hT
        rcases hT with ⟨x, hx, hux, hvx⟩
        symm
        exact Finset.prod_eq_zero hx (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hux, hvx⟩ h)
    simp_rw [hind]
    exact hgen T hu hv
  intro S huS hvS
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun e _ ↦ sum_edgeOutcomeWeight_bool W e
  | @insert x₀ S hx₀ ih =>
    have hux₀ : u ≠ x₀ := fun h ↦ huS (h ▸ Finset.mem_insert_self x₀ S)
    have hvx₀ : v ≠ x₀ := fun h ↦ hvS (h ▸ Finset.mem_insert_self x₀ S)
    have huS' : u ∉ S := fun h ↦ huS (Finset.mem_insert_of_mem h)
    have hvS' : v ∉ S := fun h ↦ hvS (Finset.mem_insert_of_mem h)
    let e₁ : NonDiagPair V := ⟨s(u, x₀), Sym2.mk_isDiag_iff.not.mpr hux₀⟩
    let e₂ : NonDiagPair V := ⟨s(v, x₀), Sym2.mk_isDiag_iff.not.mpr hvx₀⟩
    have he₁₂ : e₁ ≠ e₂ := by
      intro heq
      have hpair : s(u, x₀) = s(v, x₀) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact hux₀ h1
    have hsplit : ∀ ω : NonDiagPair V → Bool,
        (if (edgeBoolEquiv V ω).Adj u x₀ ∧ (edgeBoolEquiv V ω).Adj v x₀ then (0 : ℝ) else 1) =
          1 - (if ω e₁ = true then (1 : ℝ) else 0) * (if ω e₂ = true then (1 : ℝ) else 0) := by
      intro ω
      have h1 : (edgeBoolEquiv V ω).Adj u x₀ ↔ ω e₁ = true := by simp [e₁, hux₀]
      have h2 : (edgeBoolEquiv V ω).Adj v x₀ ↔ ω e₂ = true := by simp [e₂, hvx₀]
      rw [h1, h2]
      cases ω e₁ <;> cases ω e₂ <;> norm_num
    let restEquiv : (NonDiagPair V → Bool) ≃
        (Bool × Bool) × ({e : NonDiagPair V // e ≠ e₁ ∧ e ≠ e₂} → Bool) :=
      { toFun := fun ω ↦ ((ω e₁, ω e₂), fun e ↦ ω e.1)
        invFun := fun p e ↦
          if h1 : e = e₁ then p.1.1
          else if h2 : e = e₂ then p.1.2
          else p.2 ⟨e, h1, h2⟩
        left_inv := fun ω ↦ by
          ext e
          by_cases h1 : e = e₁
          · subst h1; simp
          · by_cases h2 : e = e₂
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨⟨b₁, b₂⟩, η⟩ ↦ by
          ext
          · simp
          · simp [he₁₂.symm]
          · rename_i e
            simp [e.2.1, e.2.2] }
    have hS_indep : ∀ (b₁ b₂ : Bool) (η : {e : NonDiagPair V // e ≠ e₁ ∧ e ≠ e₂} → Bool),
        (∏ x ∈ S, (if (edgeBoolEquiv V (restEquiv.symm ((b₁, b₂), η))).Adj u x ∧
            (edgeBoolEquiv V (restEquiv.symm ((b₁, b₂), η))).Adj v x then (0 : ℝ) else 1)) =
        (∏ x ∈ S, (if (edgeBoolEquiv V (restEquiv.symm ((false, false), η))).Adj u x ∧
            (edgeBoolEquiv V (restEquiv.symm ((false, false), η))).Adj v x
            then (0 : ℝ) else 1)) := by
      intro b₁ b₂ η
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxx₀ : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
      have hux : u ≠ x := fun h ↦ huS' (h ▸ hx)
      have hvx : v ≠ x := fun h ↦ hvS' (h ▸ hx)
      have heux1 : (⟨s(u, x), Sym2.mk_isDiag_iff.not.mpr hux⟩ : NonDiagPair V) ≠ e₁ := by
        intro h; have hp := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hxx₀ h2
        · exact hux₀ h1
      have heux2 : (⟨s(u, x), Sym2.mk_isDiag_iff.not.mpr hux⟩ : NonDiagPair V) ≠ e₂ := by
        intro h; have hp := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact hux₀ h1
      have hevx1 : (⟨s(v, x), Sym2.mk_isDiag_iff.not.mpr hvx⟩ : NonDiagPair V) ≠ e₁ := by
        intro h; have hp := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1.symm
        · exact hvx₀ h1
      have hevx2 : (⟨s(v, x), Sym2.mk_isDiag_iff.not.mpr hvx⟩ : NonDiagPair V) ≠ e₂ := by
        intro h; have hp := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hxx₀ h2
        · exact hvx₀ h1
      simp only [edgeBoolEquiv_adj, restEquiv, Equiv.coe_fn_symm_mk, heux1, heux2, hevx1, hevx2,
        ↓reduceDIte]
    have hprod_split : ∀ (b₁ b₂ : Bool) (η : {e : NonDiagPair V // e ≠ e₁ ∧ e ≠ e₂} → Bool),
        (∏ e : NonDiagPair V, edgeOutcomeWeight W e (restEquiv.symm ((b₁, b₂), η) e)) =
          edgeOutcomeWeight W e₁ b₁ * edgeOutcomeWeight W e₂ b₂ *
            ∏ e : {e : NonDiagPair V // e ≠ e₁ ∧ e ≠ e₂}, edgeOutcomeWeight W e.1 (η e) := by
      intro b₁ b₂ η
      have h1 : (Finset.univ : Finset (NonDiagPair V)) =
          insert e₁ (insert e₂ ((Finset.univ.erase e₁).erase e₂)) := by
        ext e; by_cases h1 : e = e₁ <;> by_cases h2 : e = e₂ <;> simp [h1, h2]
      rw [h1, Finset.prod_insert (by simp [he₁₂]), Finset.prod_insert (by simp)]
      have hrest : ∏ e ∈ (Finset.univ.erase e₁).erase e₂,
          edgeOutcomeWeight W e (restEquiv.symm ((b₁, b₂), η) e) =
          ∏ e : {e : NonDiagPair V // e ≠ e₁ ∧ e ≠ e₂}, edgeOutcomeWeight W e.1 (η e) := by
        refine Finset.prod_bij (fun e he ↦ ⟨e, (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1,
          (Finset.mem_erase.mp he).1⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro e _
          refine ⟨e.1,
            Finset.mem_erase.mpr ⟨e.2.2, Finset.mem_erase.mpr ⟨e.2.1, Finset.mem_univ _⟩⟩,
            Subtype.ext rfl⟩
        · intro e he
          have hne2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
          have hne1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
          simp [restEquiv, hne1, hne2]
      rw [hrest]
      simp [restEquiv, he₁₂.symm, mul_assoc]
    let gS : ({e : NonDiagPair V // e ≠ e₁ ∧ e ≠ e₂} → Bool) → ℝ := fun η ↦
      (∏ e : {e : NonDiagPair V // e ≠ e₁ ∧ e ≠ e₂}, edgeOutcomeWeight W e.1 (η e)) *
        (∏ x ∈ S, (if (edgeBoolEquiv V (restEquiv.symm ((false, false), η))).Adj u x ∧
          (edgeBoolEquiv V (restEquiv.symm ((false, false), η))).Adj v x then (0 : ℝ) else 1))
    have hih_sum : ∑ η, gS η = ∏ x ∈ S, (1 - edgeProb W u x * edgeProb W v x) := by
      rw [← ih huS' hvS']
      rw [← Equiv.sum_comp restEquiv.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hterm : ∀ b₁ b₂ η,
          (∏ e : NonDiagPair V, edgeOutcomeWeight W e (restEquiv.symm ((b₁, b₂), η) e)) *
            (∏ x ∈ S, (if (edgeBoolEquiv V (restEquiv.symm ((b₁, b₂), η))).Adj u x ∧
              (edgeBoolEquiv V (restEquiv.symm ((b₁, b₂), η))).Adj v x then (0 : ℝ) else 1)) =
            (edgeOutcomeWeight W e₁ b₁ * edgeOutcomeWeight W e₂ b₂) * gS η := by
        intro b₁ b₂ η
        rw [hprod_split, hS_indep b₁ b₂ η]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hprod1 : ∑ b₁ : Bool, ∑ b₂ : Bool,
          edgeOutcomeWeight W e₁ b₁ * edgeOutcomeWeight W e₂ b₂ = 1 := by
        simp_rw [← Finset.mul_sum, sum_edgeOutcomeWeight_bool, mul_one]
        exact sum_edgeOutcomeWeight_bool W e₁
      rw [hprod1, one_mul]
    rw [Finset.prod_insert hx₀]
    rw [← Equiv.sum_comp restEquiv.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hterm2 : ∀ b₁ b₂ η,
        (∏ e : NonDiagPair V, edgeOutcomeWeight W e (restEquiv.symm ((b₁, b₂), η) e)) *
          ((if (edgeBoolEquiv V (restEquiv.symm ((b₁, b₂), η))).Adj u x₀ ∧
              (edgeBoolEquiv V (restEquiv.symm ((b₁, b₂), η))).Adj v x₀ then (0 : ℝ) else 1) *
            ∏ x ∈ S, (if (edgeBoolEquiv V (restEquiv.symm ((b₁, b₂), η))).Adj u x ∧
              (edgeBoolEquiv V (restEquiv.symm ((b₁, b₂), η))).Adj v x then (0 : ℝ) else 1)) =
          (edgeOutcomeWeight W e₁ b₁ * edgeOutcomeWeight W e₂ b₂ *
            (1 - (if b₁ = true then (1 : ℝ) else 0) * (if b₂ = true then (1 : ℝ) else 0))) *
            gS η := by
      intro b₁ b₂ η
      rw [hsplit, hprod_split, hS_indep b₁ b₂ η]
      have h1 : restEquiv.symm ((b₁, b₂), η) e₁ = b₁ := by simp [restEquiv]
      have h2 : restEquiv.symm ((b₁, b₂), η) e₂ = b₂ := by simp [restEquiv, he₁₂.symm]
      rw [h1, h2]; ring
    simp_rw [Finset.prod_insert hx₀, hterm2, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hih_sum]
    congr 1
    simp [edgeOutcomeWeight, e₁, e₂]
    ring

/-- Expected value of a weighted sum over edges incident to a vertex `u` in `T` (`u ∉ T`). -/
theorem integral_chungLu_weighted_incident (W : ChungLuWeights V)
    (u : V) (T : Finset V) (hu : u ∉ T) (a : V → ℝ) :
    ∫ G, incidentWeightSum G u T a ∂(chungLuMeasure W) =
      ∑ v ∈ T, a v * edgeProb W u v := by
  classical
  have hdef : (fun G : SimpleGraph V ↦ incidentWeightSum G u T a) =
      fun G ↦ ∑ v ∈ T, if G.Adj u v then a v else 0 := by
    ext G; simp [incidentWeightSum]
  rw [hdef, MeasureTheory.integral_finsetSum _ fun v _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := fun h ↦ hu (h ▸ hv)
  have hfun : (fun G : SimpleGraph V ↦ if G.Adj u v then a v else 0) =
      {G : SimpleGraph V | G.Adj u v}.indicator (fun _ ↦ a v) := by
    ext G; simp [Set.indicator]
  rw [hfun, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul,
    chungLuMeasure_real_adj W huv, mul_comm]

/-- Exponential MGF factorization for a weighted sum of edges incident to a vertex `u` in `T`. -/
theorem integral_chungLu_exp_weighted_incident (W : ChungLuWeights V)
    (u : V) (T : Finset V) (hu : u ∉ T) (a : V → ℝ) (θ : ℝ) :
    ∫ G, Real.exp (θ * incidentWeightSum G u T a) ∂(chungLuMeasure W) =
      ∏ v ∈ T, (edgeProb W u v * Real.exp (θ * a v) + (1 - edgeProb W u v)) := by
  classical
  let emb : {v // v ∈ T} → NonDiagPair V := fun v ↦
    ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hu (h ▸ v.2))⟩
  let E : Finset (NonDiagPair V) := T.attach.image emb
  have hinj : ∀ x ∈ T.attach, ∀ y ∈ T.attach, emb x = emb y → x = y := by
    intro x _ y _ hxy
    have hp : s(u, x.1) = s(u, y.1) := congrArg Subtype.val hxy
    rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · exfalso; exact hu (h1 ▸ y.2)
  let aEdge : NonDiagPair V → ℝ := fun e ↦
    if h : ∃ v : {x // x ∈ T}, emb v = e then a (Classical.choose h).1 else 0
  have haEdge : ∀ v : {x // x ∈ T}, aEdge (emb v) = a v.1 := fun v ↦ by
    have hex : ∃ w : {x // x ∈ T}, emb w = emb v := ⟨v, rfl⟩
    simp only [aEdge, hex, ↓reduceDIte]
    have hch := hinj (Classical.choose hex) (Finset.mem_attach _ _) v (Finset.mem_attach _ _)
      (Classical.choose_spec hex)
    rw [hch]
  let g : NonDiagPair V → Bool → ℝ := fun e b ↦
    if b then Real.exp (θ * aEdge e) else 1
  have hfun : ∀ G : SimpleGraph V,
      Real.exp (θ * incidentWeightSum G u T a) =
        ∏ e ∈ E, g e (@decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) := fun G ↦ by
    simp only [incidentWeightSum]
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_image hinj,
      ← Finset.prod_attach T (fun v ↦ Real.exp (θ * if G.Adj u v then a v else 0))]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hmem : (emb v).1 ∈ G.edgeSet ↔ G.Adj u v.1 := by simp [emb]
    by_cases hadj : G.Adj u v.1
    · simp [g, haEdge v, hadj, hmem.mpr hadj]
    · simp [g, hadj, show (emb v).1 ∉ G.edgeSet from fun h ↦ hadj (hmem.mp h)]
  simp_rw [hfun]
  rw [integral_chungLuMeasure_prod_edges W E g, Finset.prod_image hinj,
    ← Finset.prod_attach T (fun v ↦ edgeProb W u v * Real.exp (θ * a v) + (1 - edgeProb W u v))]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp [g, haEdge v, emb]

private lemma exp_log_two_mul_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (Real.log 2 * x) - 1 ≤ x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  rw [mul_comm (Real.log 2) x]
  linarith

/-- Upper Chernoff bound for a nonnegative bounded weighted sum over incident edges of `u`:
if $0 \le a_v \le M$ for all $v \in T$ ($u \notin T$) and $\mu = \sum_{v \in T} a_v p_{uv}$,
then for all $\lambda \in \mathbb{R}$,
$\Pr(\sum_{v \in T} a_v \mathbf{1}_{u \sim v} \ge \lambda) \le \exp((\mu - \lambda \log 2)/M)$. -/
theorem chungLu_weighted_incident_upper_chernoff (W : ChungLuWeights V)
    (u : V) (T : Finset V) (hu : u ∉ T) (a : V → ℝ) {M : ℝ} (hM : 0 < M)
    (ha0 : ∀ v ∈ T, 0 ≤ a v) (haM : ∀ v ∈ T, a v ≤ M) (lam : ℝ) :
    (chungLuMeasure W).real {G : SimpleGraph V | lam ≤ incidentWeightSum G u T a} ≤
      Real.exp (((∑ v ∈ T, a v * edgeProb W u v) - lam * Real.log 2) / M) := by
  classical
  let θ : ℝ := Real.log 2 / M
  have hθ : 0 < θ := div_pos (Real.log_pos (by norm_num)) hM
  let X : SimpleGraph V → ℝ := fun G ↦ incidentWeightSum G u T a
  let A : Set (SimpleGraph V) := {G : SimpleGraph V | lam ≤ X G}
  have hmarkov : Real.exp (θ * lam) * (chungLuMeasure W).real A ≤
      ∫ G, Real.exp (θ * X G) ∂(chungLuMeasure W) := by
    rw [chungLuMeasure_real_eq_integral_indicator, ← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_
    by_cases hG : G ∈ A
    · rw [Set.indicator_of_mem hG, mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hG hθ.le)
    · rw [Set.indicator_of_notMem hG, mul_zero]
      exact (Real.exp_pos _).le
  have hmgf : ∫ G, Real.exp (θ * X G) ∂(chungLuMeasure W) ≤
      Real.exp ((∑ v ∈ T, a v * edgeProb W u v) / M) := by
    rw [integral_chungLu_exp_weighted_incident W u T hu a θ]
    have hprod : ∏ v ∈ T, (edgeProb W u v * Real.exp (θ * a v) + (1 - edgeProb W u v)) ≤
        ∏ v ∈ T, Real.exp (a v * edgeProb W u v / M) := by
      refine Finset.prod_le_prod₀ (fun v _ ↦ by
        nlinarith [edgeProb_nonneg W u v, edgeProb_le_one W u v, Real.exp_pos (θ * a v)])
        fun v hv ↦ ?_
      have hx0 : 0 ≤ a v / M := div_nonneg (ha0 v hv) hM.le
      have hx1 : a v / M ≤ 1 := (div_le_one hM).mpr (haM v hv)
      have hconv : Real.exp (θ * a v) - 1 ≤ a v / M := by
        have hθa : θ * a v = Real.log 2 * (a v / M) := by simp only [θ]; ring
        rw [hθa]
        exact exp_log_two_mul_sub_one_le hx0 hx1
      have hstep : edgeProb W u v * Real.exp (θ * a v) + (1 - edgeProb W u v) ≤
          1 + a v * edgeProb W u v / M := by
        have hmul := mul_le_mul_of_nonneg_left hconv (edgeProb_nonneg W u v)
        have heq : edgeProb W u v * (a v / M) = a v * edgeProb W u v / M := by ring
        linarith
      exact hstep.trans (by linarith [Real.add_one_le_exp (a v * edgeProb W u v / M)])
    exact hprod.trans_eq (by rw [← Real.exp_sum, ← Finset.sum_div])
  have hdiv : (chungLuMeasure W).real A ≤
      Real.exp ((∑ v ∈ T, a v * edgeProb W u v) / M) / Real.exp (θ * lam) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hmgf)
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  simp only [θ]
  ring

/-- Simplified upper Chernoff bound: for $0 \le a_v \le M$ and $r \ge 0$,
$\Pr(\sum_{v \in T} a_v \mathbf{1}_{u \sim v} \ge 3 \mu + 2 M r) \le e^{-r}$. -/
theorem chungLu_weighted_incident_upper_chernoff_simple (W : ChungLuWeights V)
    (u : V) (T : Finset V) (hu : u ∉ T) (a : V → ℝ) {M : ℝ} (hM : 0 < M)
    (ha0 : ∀ v ∈ T, 0 ≤ a v) (haM : ∀ v ∈ T, a v ≤ M) {r : ℝ} (hr : 0 ≤ r) :
    (chungLuMeasure W).real
        {G : SimpleGraph V |
          3 * (∑ v ∈ T, a v * edgeProb W u v) + 2 * M * r ≤ incidentWeightSum G u T a} ≤
      Real.exp (-r) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hμ : 0 ≤ ∑ v ∈ T, a v * edgeProb W u v :=
    Finset.sum_nonneg fun v hv ↦ mul_nonneg (ha0 v hv) (edgeProb_nonneg W u v)
  refine (chungLu_weighted_incident_upper_chernoff W u T hu a hM ha0 haM _).trans ?_
  refine Real.exp_le_exp.mpr ?_
  rw [div_le_iff₀ hM]
  have h1 : (3 / 2 : ℝ) * (∑ v ∈ T, a v * edgeProb W u v) ≤
      3 * (∑ v ∈ T, a v * edgeProb W u v) * Real.log 2 := by nlinarith
  have h2 : M * r ≤ 2 * M * r * Real.log 2 := by
    have hMr : 0 ≤ M * r := mul_nonneg hM.le hr
    nlinarith
  nlinarith

/-- Lower Chernoff bound for an unweighted incident-neighbor count:
if $\mu = \sum_{v \in T} p_{uv}$, then
$\Pr(|\delta_G(u) \cap T| \le \mu / 2) \le e^{-\mu / 8}$. -/
theorem chungLu_incident_lower_chernoff (W : ChungLuWeights V)
    (u : V) (T : Finset V) (hu : u ∉ T) :
    (chungLuMeasure W).real
        {G : SimpleGraph V |
          (incidentCount G u T : ℝ) ≤ (∑ v ∈ T, edgeProb W u v) / 2} ≤
      Real.exp (-(∑ v ∈ T, edgeProb W u v) / 8) := by
  classical
  let μ : ℝ := ∑ v ∈ T, edgeProb W u v
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun v _ ↦ edgeProb_nonneg W u v
  let θ : ℝ := -Real.log 2
  have hθ_neg : θ < 0 := neg_lt_zero.mpr (Real.log_pos (by norm_num))
  let X : SimpleGraph V → ℝ := fun G ↦ incidentWeightSum G u T (fun _ ↦ 1)
  let A : Set (SimpleGraph V) := {G : SimpleGraph V | X G ≤ μ / 2}
  have hset : {G : SimpleGraph V | (incidentCount G u T : ℝ) ≤ μ / 2} = A := by
    ext G; simp [A, X, incidentWeightSum_one]
  rw [hset]
  have hmarkov : Real.exp (θ * (μ / 2)) * (chungLuMeasure W).real A ≤
      ∫ G, Real.exp (θ * X G) ∂(chungLuMeasure W) := by
    rw [chungLuMeasure_real_eq_integral_indicator, ← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_
    by_cases hG : G ∈ A
    · rw [Set.indicator_of_mem hG, mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hG hθ_neg.le)
    · rw [Set.indicator_of_notMem hG, mul_zero]
      exact (Real.exp_pos _).le
  have hmgf : ∫ G, Real.exp (θ * X G) ∂(chungLuMeasure W) ≤ Real.exp (-(μ / 2)) := by
    rw [integral_chungLu_exp_weighted_incident W u T hu (fun _ ↦ 1) θ]
    have hexpθ : Real.exp (θ * 1) = 1 / 2 := by
      rw [mul_one, show θ = -Real.log 2 from rfl, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    have hprod : ∏ v ∈ T, (edgeProb W u v * Real.exp (θ * 1) + (1 - edgeProb W u v)) ≤
        ∏ v ∈ T, Real.exp (-edgeProb W u v / 2) := by
      refine Finset.prod_le_prod₀ (fun v _ ↦ by
        rw [hexpθ]; linarith [edgeProb_nonneg W u v, edgeProb_le_one W u v]) fun v _ ↦ ?_
      rw [hexpθ]
      have hlin : edgeProb W u v * (1 / 2) + (1 - edgeProb W u v) =
          -edgeProb W u v / 2 + 1 := by ring
      rw [hlin]
      exact Real.add_one_le_exp _
    refine hprod.trans_eq ?_
    rw [← Real.exp_sum]
    congr 1
    simp only [μ, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  have hdiv : (chungLuMeasure W).real A ≤ Real.exp (-(μ / 2)) / Real.exp (θ * (μ / 2)) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hmgf)
  refine hdiv.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have hlog2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  simp only [θ]
  nlinarith

/-- Lower tail bound for vertex degree $\deg_G(u)$: letting $\mu_u = \sum_{v \ne u} p_{uv}$,
$\Pr(\deg_G(u) \le \mu_u / 2) \le e^{-\mu_u / 8}$. -/
theorem chungLu_degree_lower_chernoff (W : ChungLuWeights V) [DecidableEq V] (u : V) :
    (chungLuMeasure W).real
        {G : SimpleGraph V |
          (vertexDegree G u : ℝ) ≤ (∑ v ∈ Finset.univ.erase u, edgeProb W u v) / 2} ≤
      Real.exp (-(∑ v ∈ Finset.univ.erase u, edgeProb W u v) / 8) := by
  have hset : {G : SimpleGraph V |
      (vertexDegree G u : ℝ) ≤ (∑ v ∈ Finset.univ.erase u, edgeProb W u v) / 2} =
      {G : SimpleGraph V |
        (incidentCount G u (Finset.univ.erase u) : ℝ) ≤
          (∑ v ∈ Finset.univ.erase u, edgeProb W u v) / 2} := by
    ext G
    simp only [Set.mem_ofPred_eq, vertexDegree_eq_incidentCount_erase]
  rw [hset]
  exact chungLu_incident_lower_chernoff W u (Finset.univ.erase u) (Finset.notMem_erase u _)

/-- Upper tail bound for vertex degree $\deg_G(u)$: for any $r \ge 0$,
$\Pr(\deg_G(u) \ge 3 w_u + 2 r) \le e^{-r}$. -/
theorem chungLu_degree_upper_chernoff (W : ChungLuWeights V)
    (u : V) {r : ℝ} (hr : 0 ≤ r) :
    (chungLuMeasure W).real {G : SimpleGraph V | 3 * W.weight u + 2 * r ≤ (vertexDegree G u : ℝ)} ≤
      Real.exp (-r) := by
  classical
  have hμ_le : ∑ v ∈ Finset.univ.erase u, 1 * edgeProb W u v ≤ W.weight u := by
    simp only [one_mul, edgeProb, ← Finset.sum_div, ← Finset.mul_sum]
    have hsub : ∑ v ∈ Finset.univ.erase u, W.weight v ≤ totalWeight W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u Finset.univ)
        fun v _ _ ↦ W.weight_nonneg v
    calc (W.weight u * ∑ v ∈ Finset.univ.erase u, W.weight v) / totalWeight W
        ≤ (W.weight u * totalWeight W) / totalWeight W := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsub (W.weight_nonneg u)) (totalWeight_pos W).le
      _ = W.weight u := mul_div_cancel_right₀ _ (totalWeight_pos W).ne'
  have hsub_ev : {G : SimpleGraph V | 3 * W.weight u + 2 * r ≤ (vertexDegree G u : ℝ)} ⊆
      {G : SimpleGraph V |
        3 * (∑ v ∈ Finset.univ.erase u, 1 * edgeProb W u v) + 2 * 1 * r ≤
          incidentWeightSum G u (Finset.univ.erase u) (fun _ ↦ 1)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [incidentWeightSum_one, ← vertexDegree_eq_incidentCount_erase]
    linarith
  have hmono : (chungLuMeasure W).real
      {G : SimpleGraph V | 3 * W.weight u + 2 * r ≤ (vertexDegree G u : ℝ)} ≤
      (chungLuMeasure W).real
        {G : SimpleGraph V |
          3 * (∑ v ∈ Finset.univ.erase u, 1 * edgeProb W u v) + 2 * 1 * r ≤
            incidentWeightSum G u (Finset.univ.erase u) (fun _ ↦ 1)} :=
    measureReal_mono hsub_ev (measure_ne_top _ _)
  exact hmono.trans (chungLu_weighted_incident_upper_chernoff_simple W u (Finset.univ.erase u)
    (Finset.notMem_erase u _) (fun _ ↦ 1) one_pos (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ le_rfl) hr)

end CommonNeighborsAndChernoff

end Papers.arxiv_2608_19538
