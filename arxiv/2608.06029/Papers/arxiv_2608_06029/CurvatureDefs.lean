module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06029.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Optimal Transport, Lazy Random Walks, Curvature, and Piecewise-Affine Predicates

Foundational definitions and structural lemmas for `1`-Wasserstein optimal transport,
`1`-Lipschitz Kantorovich potentials, neighbor-supported random walk kernels (EE, EN, WE),
lazy random-walk probability measures, Ollivier--Ricci and Lin--Lu--Yau curvatures, and
piecewise-affine function predicates.

## Main declarations

- `Papers.arxiv_2608_06029.wassersteinEDist1`, `Papers.arxiv_2608_06029.wassersteinDist1`,
  `Papers.arxiv_2608_06029.HasFiniteSupportMeasure`,
  `Papers.arxiv_2608_06029.IsOptimalCoupling`,
  `Papers.arxiv_2608_06029.IsOneLipschitz`,
  `Papers.arxiv_2608_06029.IsOptimalPotential`: `1`-Wasserstein cost, finite-support
  measures, optimal couplings, `1`-Lipschitz functions, and optimal Kantorovich potentials.
- `Papers.arxiv_2608_06029.IsNeighborStepKernel`, `Papers.arxiv_2608_06029.codegree`,
  `Papers.arxiv_2608_06029.enStepProb`, `Papers.arxiv_2608_06029.eeStepProb`,
  `Papers.arxiv_2608_06029.weStepProb`, `Papers.arxiv_2608_06029.lazyWalkMeasure`,
  `Papers.arxiv_2608_06029.lazyEEMeasure`, `Papers.arxiv_2608_06029.lazyENMeasure`,
  `Papers.arxiv_2608_06029.lazyWEMeasure`, `Papers.arxiv_2608_06029.graphLazyMeasure`:
  neighbor-supported step kernels, hypergraph lazy walks, and simple-graph lazy walks.
- `Papers.arxiv_2608_06029.walkOllivierRicci`, `Papers.arxiv_2608_06029.walkLinLuYau`,
  `Papers.arxiv_2608_06029.ollivierRicci`, `Papers.arxiv_2608_06029.linLuYauCurvature`,
  `Papers.arxiv_2608_06029.graphLazyOllivierRicci`,
  `Papers.arxiv_2608_06029.graphLazyLinLuYau`,
  `Papers.arxiv_2608_06029.HasNonnegLLYCurvature`,
  `Papers.arxiv_2608_06029.HasPosLLYCurvature`, `Papers.arxiv_2608_06029.IsAffineOn`,
  `Papers.arxiv_2608_06029.IsPiecewiseAffineOnIcc`: Ollivier--Ricci / Lin--Lu--Yau curvatures
  and piecewise-affine predicates.

## Source correspondence

- `\label{eq:wasserstein}`, `\label{eq:kantorovich}` (`arXiv:2608.06029`):
  `wassersteinEDist1`, `wassersteinDist1`, `IsOptimalCoupling`, `IsOneLipschitz`,
  `IsOptimalPotential`.
- `\label{eq:lazy-measure}`, `\label{subsec:other-walks}`: `eeStepProb`, `enStepProb`,
  `weStepProb`, `lazyWalkMeasure`, `lazyEEMeasure`, `lazyENMeasure`, `lazyWEMeasure`.
- `\label{eq:alpha-curvature}`, `\label{eq:LLY}`: `ollivierRicci`, `linLuYauCurvature`,
  `walkOllivierRicci`, `walkLinLuYau`, `HasNonnegLLYCurvature`, `HasPosLLYCurvature`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Hypergraph ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2608_06029

section OptimalTransportAndCurvature

variable {V W : Type*}

/-- The `1`-Wasserstein extended transportation cost on `HypergraphMetric H`. -/
noncomputable def wassersteinEDist1 (H : Hypergraph V)
    (μ ν : Measure (HypergraphMetric H)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 μ ν

/-- Definitional unfolding of `wassersteinEDist1`. -/
lemma wassersteinEDist1_def (H : Hypergraph V) (μ ν : Measure (HypergraphMetric H)) :
    wassersteinEDist1 H μ ν = TauCeti.wassersteinEDist 1 μ ν := rfl

/-- The real-valued `1`-Wasserstein transportation cost on `HypergraphMetric H`. -/
noncomputable def wassersteinDist1 (H : Hypergraph V)
    (μ ν : Measure (HypergraphMetric H)) : ℝ :=
  (wassersteinEDist1 H μ ν).toReal

/-- Definitional unfolding of `wassersteinDist1`. -/
lemma wassersteinDist1_def (H : Hypergraph V) (μ ν : Measure (HypergraphMetric H)) :
    wassersteinDist1 H μ ν = (wassersteinEDist1 H μ ν).toReal := rfl

/-- A measure `μ` has *finite atomic support* if `{x | μ {x} ≠ 0}` is finite. -/
def HasFiniteSupportMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  {x : X | μ {x} ≠ 0}.Finite

/-- Definitional unfolding of `HasFiniteSupportMeasure`. -/
lemma hasFiniteSupportMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    HasFiniteSupportMeasure μ ↔ {x : X | μ {x} ≠ 0}.Finite := Iff.rfl

/-- `π` is an *optimal transport coupling* between `μ` and `ν` on `HypergraphMetric H` if `π`
couples `μ` and `ν` and attains `wassersteinEDist1 H μ ν`. -/
def IsOptimalCoupling (H : Hypergraph V)
    (π : Measure (HypergraphMetric H × HypergraphMetric H))
    (μ ν : Measure (HypergraphMetric H)) : Prop :=
  TauCeti.IsCoupling π μ ν ∧ (∫⁻ p, edist p.1 p.2 ∂π) = wassersteinEDist1 H μ ν

/-- Definitional unfolding of `IsOptimalCoupling`. -/
lemma isOptimalCoupling_def (H : Hypergraph V)
    (π : Measure (HypergraphMetric H × HypergraphMetric H))
    (μ ν : Measure (HypergraphMetric H)) :
    IsOptimalCoupling H π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ (∫⁻ p, edist p.1 p.2 ∂π) = wassersteinEDist1 H μ ν := Iff.rfl

/-- A vertex function `f : V(H) → ℝ` is *`1`-Lipschitz* on `H` if adjacent vertices in `H` have
values differing by at most `1`. -/
def IsOneLipschitz (H : Hypergraph V) (f : V(H) → ℝ) : Prop :=
  ∀ u v : V(H), HAdj H u.1 v.1 → |f u - f v| ≤ 1

/-- Definitional unfolding of `IsOneLipschitz`. -/
lemma isOneLipschitz_def (H : Hypergraph V) (f : V(H) → ℝ) :
    IsOneLipschitz H f ↔ ∀ u v : V(H), HAdj H u.1 v.1 → |f u - f v| ≤ 1 := Iff.rfl

/-- Equivalence between `IsOneLipschitz H f` and `LipschitzWith 1 (f ∘ ofHypergraphMetric H)`. -/
theorem isOneLipschitz_iff_lipschitzWith (H : Hypergraph V) (f : V(H) → ℝ) :
    IsOneLipschitz H f ↔ LipschitzWith 1 (f ∘ ofHypergraphMetric H) := by
  rw [SimpleGraph.lipschitzWith_one_withGraphMetric_iff]; rfl

/-- Equivalence between `IsOneLipschitz H f` and distance bound along reachable pairs. -/
theorem isOneLipschitz_iff_forall_vertReachable (H : Hypergraph V) (f : V(H) → ℝ) :
    IsOneLipschitz H f ↔
      ∀ u v : V(H), H.VertReachable u.1 v.1 → |f u - f v| ≤ (H.dist u.1 v.1 : ℝ) := by
  refine ⟨fun hf u v hvr ↦ ?_, fun hf u v huv ↦ ?_⟩
  · obtain ⟨p, hp⟩ := (twoSection_reachable_iff.mpr hvr).exists_walk_length_eq_dist
    have hbound := SimpleGraph.abs_sub_le_walk_length_of_adj_bound (twoSection H) hf p
    rwa [hp, twoSection_dist] at hbound
  · simpa [huv.dist_eq_one] using hf u v huv.vertReachable

/-- `f : V(H) → ℝ` is an *optimal Kantorovich potential* from `μ` to `ν` on `H` if `f` is
`1`-Lipschitz and attains `wassersteinDist1 H μ ν`. -/
def IsOptimalPotential (H : Hypergraph V) (f : V(H) → ℝ)
    (μ ν : Measure (HypergraphMetric H)) : Prop :=
  IsOneLipschitz H f ∧
    (∫ z, f (ofHypergraphMetric H z) ∂μ - ∫ z, f (ofHypergraphMetric H z) ∂ν) =
      wassersteinDist1 H μ ν

/-- Definitional unfolding of `IsOptimalPotential`. -/
lemma isOptimalPotential_def (H : Hypergraph V) (f : V(H) → ℝ)
    (μ ν : Measure (HypergraphMetric H)) :
    IsOptimalPotential H f μ ν ↔
      IsOneLipschitz H f ∧
        (∫ z, f (ofHypergraphMetric H z) ∂μ - ∫ z, f (ofHypergraphMetric H z) ∂ν) =
          wassersteinDist1 H μ ν := Iff.rfl

/-- A transition kernel `P : V → V → ℝ` is a *neighbor-supported step kernel* on `H` if at every
nonisolated vertex `x ∈ V(H)`, `P x` is nonnegative, supported on strict neighbors of `x`, and
sums to `1`. -/
def IsNeighborStepKernel (H : Hypergraph V) (P : V → V → ℝ) : Prop :=
  ∀ x ∈ V(H), ¬ H.IsIsolated x →
    (∀ z, 0 ≤ P x z) ∧ (∀ z, P x z ≠ 0 → HAdj H x z) ∧ (∑ᶠ z, P x z = 1)

/-- Definitional unfolding of `IsNeighborStepKernel`. -/
lemma isNeighborStepKernel_def (H : Hypergraph V) (P : V → V → ℝ) :
    IsNeighborStepKernel H P ↔
      ∀ x ∈ V(H), ¬ H.IsIsolated x →
        (∀ z, 0 ≤ P x z) ∧ (∀ z, P x z ≠ 0 → HAdj H x z) ∧ (∑ᶠ z, P x z = 1) := Iff.rfl

/-- The *codegree* `c_{xy}` of vertices `x` and `y` in `H`: the number of hyperedges containing
both `x` and `y`. -/
noncomputable def codegree (H : Hypergraph V) (x y : V) : ℕ :=
  {e ∈ E(H) | x ∈ e ∧ y ∈ e}.ncard

/-- Definitional unfolding of `codegree`. -/
lemma codegree_def (H : Hypergraph V) (x y : V) :
    codegree H x y = {e ∈ E(H) | x ∈ e ∧ y ∈ e}.ncard := rfl

/-- Symmetry of `codegree`. -/
theorem codegree_comm (H : Hypergraph V) (x y : V) : codegree H x y = codegree H y x := by
  simp only [codegree_def, and_comm]

/-- Non-lazy transition probability of the *equal-nodes* (EN) random walk on `H`. -/
noncomputable def enStepProb (H : Hypergraph V) (x z : V) : ℝ :=
  let _ := Classical.propDecidable
  if HAdj H x z then ((H.neighborSet x).ncard : ℝ)⁻¹ else 0

/-- Definitional unfolding of `enStepProb`. -/
lemma enStepProb_def (H : Hypergraph V) (x z : V) :
    enStepProb H x z =
      let _ := Classical.propDecidable
      if HAdj H x z then ((H.neighborSet x).ncard : ℝ)⁻¹ else 0 := rfl

/-- Non-lazy transition probability of the *equal-edges* (EE) random walk on `H`. -/
noncomputable def eeStepProb (H : Hypergraph V) (x z : V) : ℝ :=
  let _ := Classical.propDecidable
  if HAdj H x z then
    (H.degree x : ℝ)⁻¹ * ∑ᶠ e ∈ {e ∈ E(H) | x ∈ e ∧ z ∈ e}, ((e.ncard - 1 : ℕ) : ℝ)⁻¹
  else 0

/-- Definitional unfolding of `eeStepProb`. -/
lemma eeStepProb_def (H : Hypergraph V) (x z : V) :
    eeStepProb H x z =
      let _ := Classical.propDecidable
      if HAdj H x z then
        (H.degree x : ℝ)⁻¹ * ∑ᶠ e ∈ {e ∈ E(H) | x ∈ e ∧ z ∈ e}, ((e.ncard - 1 : ℕ) : ℝ)⁻¹
      else 0 := rfl

/-- Non-lazy transition probability of the *weighted-edges* (WE) random walk on `H`. -/
noncomputable def weStepProb (H : Hypergraph V) (x z : V) : ℝ :=
  let _ := Classical.propDecidable
  if HAdj H x z then
    (codegree H x z : ℝ) / (∑ᶠ e ∈ H.incEdges x, ((e.ncard - 1 : ℕ) : ℝ))
  else 0

/-- Definitional unfolding of `weStepProb`. -/
lemma weStepProb_def (H : Hypergraph V) (x z : V) :
    weStepProb H x z =
      let _ := Classical.propDecidable
      if HAdj H x z then
        (codegree H x z : ℝ) / (∑ᶠ e ∈ H.incEdges x, ((e.ncard - 1 : ℕ) : ℝ))
      else 0 := rfl

private lemma exists_hAdj_of_not_isIsolated {H : Hypergraph V} (hFL : IsFiniteLoopless H)
    {x : V} (hniso : ¬ H.IsIsolated x) : ∃ y, HAdj H x y := by
  simp only [Hypergraph.IsIsolated, not_forall, Classical.not_not] at hniso
  obtain ⟨e, he, hxe⟩ := hniso
  have h2 := hFL.two_le_ncard he
  obtain ⟨y, hye, hyx⟩ := (Set.ncard_pos (hFL.finite_of_mem he).sdiff).mp
    (by rw [Set.ncard_sdiff_singleton_of_mem hxe]; omega)
  exact ⟨y, Ne.symm hyx, e, he, hxe, hye⟩

/-- In a locally finite loopless hypergraph, the equal-nodes walk `enStepProb H` is a
neighbor-supported step kernel. -/
theorem isNeighborStepKernel_enStepProb {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) : IsNeighborStepKernel H (enStepProb H) := by
  classical
  intro x _ hniso
  have hfinN : (H.neighborSet x).Finite := finite_neighborSet_of_isLocallyFinite hLF hFL x
  obtain ⟨y₀, hy₀⟩ := exists_hAdj_of_not_isIsolated hFL hniso
  have hposN : 0 < (H.neighborSet x).ncard :=
    (Set.ncard_pos hfinN).mpr ⟨y₀, mem_neighborSet_iff_hAdj.mpr hy₀⟩
  refine ⟨fun z ↦ by dsimp only [enStepProb]; split_ifs <;> positivity,
    fun z hz ↦ by dsimp only [enStepProb] at hz; by_contra hna; exact hz (ite_eq_right hna), ?_⟩
  let N₀ := hfinN.toFinset
  have hsupp : Function.support (enStepProb H x) ⊆ (N₀ : Set V) := fun z hz ↦ by
    rw [Function.mem_support] at hz; dsimp only [enStepProb] at hz
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_neighborSet_iff_hAdj]
    by_contra hna; exact hz (ite_eq_right hna)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hcongr : ∀ z ∈ N₀, enStepProb H x z = ((H.neighborSet x).ncard : ℝ)⁻¹ := fun z hz ↦ by
    have hadj : HAdj H x z := mem_neighborSet_iff_hAdj.mp ((Set.Finite.mem_toFinset hfinN).mp hz)
    dsimp only [enStepProb]; exact ite_eq_left hadj
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfinN]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hposN.ne')

/-- In a locally finite loopless hypergraph, the equal-edges walk `eeStepProb H` is a
neighbor-supported step kernel. -/
theorem isNeighborStepKernel_eeStepProb {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) : IsNeighborStepKernel H (eeStepProb H) := by
  classical
  intro x _ hniso
  have hfinE : (H.incEdges x).Finite := hLF.finite_incEdges x
  have hfinN : (H.neighborSet x).Finite := finite_neighborSet_of_isLocallyFinite hLF hFL x
  obtain ⟨y₀, hy₀⟩ := exists_hAdj_of_not_isIsolated hFL hniso
  have hdeg_pos : 0 < H.degree x := hy₀.degree_pos_left hLF
  let E₀ := hfinE.toFinset
  let N₀ := hfinN.toFinset
  have hco_eq : ∀ z ∈ N₀,
      (∑ᶠ e ∈ {e ∈ E(H) | x ∈ e ∧ z ∈ e}, ((e.ncard - 1 : ℕ) : ℝ)⁻¹) =
        ∑ e ∈ E₀, if z ∈ e then ((e.ncard - 1 : ℕ) : ℝ)⁻¹ else 0 := fun z _ ↦ by
    have hfco : {e ∈ E(H) | x ∈ e ∧ z ∈ e}.Finite := hfinE.subset fun e he ↦ ⟨he.1, he.2.1⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hfco, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Hypergraph.mem_incEdges_iff,
      Set.mem_ofPred_eq, E₀]
    tauto
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · dsimp only [eeStepProb]; split_ifs
    · have hfco : {e ∈ E(H) | x ∈ e ∧ z ∈ e}.Finite := hfinE.subset fun e he ↦ ⟨he.1, he.2.1⟩
      rw [finsum_mem_eq_finite_toFinset_sum _ hfco]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · exact le_rfl
  · dsimp only [eeStepProb] at hz; by_contra hna; exact hz (ite_eq_right hna)
  · have hsupp : Function.support (eeStepProb H x) ⊆ (N₀ : Set V) := fun z hz ↦ by
      rw [Function.mem_support] at hz; dsimp only [eeStepProb] at hz
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_neighborSet_iff_hAdj]
      by_contra hna; exact hz (ite_eq_right hna)
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hterm : ∀ z ∈ N₀, eeStepProb H x z =
        (H.degree x : ℝ)⁻¹ * ∑ e ∈ E₀, if z ∈ e then ((e.ncard - 1 : ℕ) : ℝ)⁻¹ else 0 :=
      fun z hz ↦ by
        have hadj : HAdj H x z :=
          mem_neighborSet_iff_hAdj.mp ((Set.Finite.mem_toFinset hfinN).mp hz)
        dsimp only [eeStepProb]; rw [ite_eq_left hadj, hco_eq z hz]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have dinner : ∀ e ∈ E₀,
        (∑ z ∈ N₀, if z ∈ e then ((e.ncard - 1 : ℕ) : ℝ)⁻¹ else 0) = 1 := fun e he ↦ by
      obtain ⟨heE, hxe⟩ := (Set.Finite.mem_toFinset hfinE).mp he
      have h2 := hFL.two_le_ncard heE
      have hfilt : N₀.filter (fun z ↦ z ∈ e) =
          ((hFL.finite_of_mem heE).sdiff (t := {x})).toFinset := by
        ext z
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_neighborSet_iff_hAdj,
          hAdj_def, Hypergraph.Adj, Set.mem_sdiff, Set.mem_singleton_iff, N₀]
        exact ⟨fun ⟨⟨hxz, _⟩, hze⟩ ↦ ⟨hze, hxz.symm⟩,
          fun ⟨hze, hzx⟩ ↦ ⟨⟨Ne.symm hzx, e, heE, hxe, hze⟩, hze⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ (hFL.finite_of_mem heE).sdiff,
        Set.ncard_sdiff_singleton_of_mem hxe]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    rw [Finset.sum_congr rfl dinner, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card _ hfinE, ← Hypergraph.degree_def]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdeg_pos.ne')

/-- In a locally finite loopless hypergraph, the weighted-edges walk `weStepProb H` is a
neighbor-supported step kernel. -/
theorem isNeighborStepKernel_weStepProb {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) : IsNeighborStepKernel H (weStepProb H) := by
  classical
  intro x _ hniso
  have hfinE : (H.incEdges x).Finite := hLF.finite_incEdges x
  have hfinN : (H.neighborSet x).Finite := finite_neighborSet_of_isLocallyFinite hLF hFL x
  obtain ⟨y₀, hy₀⟩ := exists_hAdj_of_not_isIsolated hFL hniso
  obtain ⟨e₀, he₀E, hxe₀, _⟩ := hy₀.2
  let E₀ := hfinE.toFinset
  let N₀ := hfinN.toFinset
  have hdenom_eq :
      (∑ᶠ e ∈ H.incEdges x, ((e.ncard - 1 : ℕ) : ℝ)) = ∑ e ∈ E₀, ((e.ncard - 1 : ℕ) : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum _ hfinE
  have hdenom_pos : 0 < ∑ e ∈ E₀, ((e.ncard - 1 : ℕ) : ℝ) := by
    refine Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
      ⟨e₀, (Set.Finite.mem_toFinset hfinE).mpr ⟨he₀E, hxe₀⟩, ?_⟩
    have h2 := hFL.two_le_ncard he₀E; exact Nat.cast_pos.mpr (by omega)
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · dsimp only [weStepProb]; split_ifs
    · rw [hdenom_eq]; exact div_nonneg (Nat.cast_nonneg _) hdenom_pos.le
    · exact le_rfl
  · dsimp only [weStepProb] at hz; by_contra hna; exact hz (ite_eq_right hna)
  · have hsupp : Function.support (weStepProb H x) ⊆ (N₀ : Set V) := fun z hz ↦ by
      rw [Function.mem_support] at hz; dsimp only [weStepProb] at hz
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_neighborSet_iff_hAdj]
      by_contra hna; exact hz (ite_eq_right hna)
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hterm : ∀ z ∈ N₀, weStepProb H x z =
        (∑ e ∈ E₀, if z ∈ e then (1 : ℝ) else 0) / ∑ e ∈ E₀, ((e.ncard - 1 : ℕ) : ℝ) :=
      fun z hz ↦ by
        have hadj : HAdj H x z :=
          mem_neighborSet_iff_hAdj.mp ((Set.Finite.mem_toFinset hfinN).mp hz)
        have hfco : {e ∈ E(H) | x ∈ e ∧ z ∈ e}.Finite := hfinE.subset fun e he ↦ ⟨he.1, he.2.1⟩
        have hco : (codegree H x z : ℝ) = ∑ e ∈ E₀, if z ∈ e then (1 : ℝ) else 0 := by
          rw [codegree_def, Set.ncard_eq_toFinset_card _ hfco, ← Finset.sum_filter]
          have hfeq : E₀.filter (fun e ↦ z ∈ e) = hfco.toFinset := by
            ext e
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Hypergraph.mem_incEdges_iff,
              Set.mem_ofPred_eq, E₀]
            tauto
          rw [hfeq, Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp only [weStepProb]; rw [ite_eq_left hadj, hdenom_eq, hco]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm]
    have dinner : ∀ e ∈ E₀,
        (∑ z ∈ N₀, if z ∈ e then (1 : ℝ) else 0) = ((e.ncard - 1 : ℕ) : ℝ) := fun e he ↦ by
      obtain ⟨heE, hxe⟩ := (Set.Finite.mem_toFinset hfinE).mp he
      have hfilt : N₀.filter (fun z ↦ z ∈ e) =
          ((hFL.finite_of_mem heE).sdiff (t := {x})).toFinset := by
        ext z
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_neighborSet_iff_hAdj,
          hAdj_def, Hypergraph.Adj, Set.mem_sdiff, Set.mem_singleton_iff, N₀]
        exact ⟨fun ⟨⟨hxz, _⟩, hze⟩ ↦ ⟨hze, hxz.symm⟩,
          fun ⟨hze, hzx⟩ ↦ ⟨⟨Ne.symm hzx, e, heE, hxe, hze⟩, hze⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Set.ncard_eq_toFinset_card _ (hFL.finite_of_mem heE).sdiff,
        Set.ncard_sdiff_singleton_of_mem hxe]
    rw [Finset.sum_congr rfl dinner]
    exact div_self hdenom_pos.ne'

/-- On an `r`-uniform hypergraph, `eeStepProb` and `weStepProb` coincide. -/
theorem eeStepProb_eq_weStepProb_of_isUniform {H : Hypergraph V} {r : ℕ} (hLF : IsLocallyFinite H)
    (hu : H.IsUniform r) (x z : V) : eeStepProb H x z = weStepProb H x z := by
  classical
  dsimp only [eeStepProb, weStepProb]
  by_cases hadj : HAdj H x z
  · rw [ite_eq_left hadj, ite_eq_left hadj]
    have hr2 : 2 ≤ r := hadj.two_le_of_isUniform hu
    have hfinE : (H.incEdges x).Finite := hLF.finite_incEdges x
    have hfco : {e ∈ E(H) | x ∈ e ∧ z ∈ e}.Finite := hfinE.subset fun e he ↦ ⟨he.1, he.2.1⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hfco, finsum_mem_eq_finite_toFinset_sum _ hfinE]
    have hc1 : ∀ e ∈ hfco.toFinset, ((e.ncard - 1 : ℕ) : ℝ)⁻¹ = ((r - 1 : ℕ) : ℝ)⁻¹ :=
      fun e he ↦ by rw [hu.ncard_eq ((Set.Finite.mem_toFinset hfco).mp he).1]
    have hc2 : ∀ e ∈ hfinE.toFinset, ((e.ncard - 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) :=
      fun e he ↦ by rw [hu.ncard_eq ((Set.Finite.mem_toFinset hfinE).mp he).1]
    rw [Finset.sum_congr rfl hc1, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfco, ← codegree_def,
      Finset.sum_congr rfl hc2, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfinE, ← Hypergraph.degree_def]
    have hdeg : (H.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hadj.degree_pos_left hLF).ne'
    have hr1 : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hdeg, hr1]
  · rw [ite_eq_right hadj, ite_eq_right hadj]

/-- Atomic weight of an `α`-lazy random walk driven by transition kernel `P`. -/
noncomputable def lazyStepWeight (P : V → V → ℝ) (α : ℝ) (x z : V) : ℝ :=
  let _ := Classical.propDecidable
  if z = x then α else (1 - α) * P x z

/-- Definitional unfolding of `lazyStepWeight`. -/
lemma lazyStepWeight_def (P : V → V → ℝ) (α : ℝ) (x z : V) :
    lazyStepWeight P α x z =
      let _ := Classical.propDecidable
      if z = x then α else (1 - α) * P x z := rfl

/-- The `α`-lazy random-walk measure on `HypergraphMetric H` associated to step kernel `P` at
vertex `x`. -/
noncomputable def lazyWalkMeasure (H : Hypergraph V) (P : V → V → ℝ) (α : ℝ) (x : V) :
    Measure (HypergraphMetric H) :=
  Measure.sum fun z : V(H) ↦
    ENNReal.ofReal (lazyStepWeight P α x z.1) • Measure.dirac (toHypergraphMetric H z)

/-- Definitional unfolding of `lazyWalkMeasure`. -/
lemma lazyWalkMeasure_def (H : Hypergraph V) (P : V → V → ℝ) (α : ℝ) (x : V) :
    lazyWalkMeasure H P α x =
      Measure.sum fun z : V(H) ↦
        ENNReal.ofReal (lazyStepWeight P α x z.1) • Measure.dirac (toHypergraphMetric H z) := rfl

/-- The `α`-lazy equal-edges (EE) random-walk measure `\mu_x^{\alpha,\mathcal{H}}`. -/
noncomputable def lazyEEMeasure (H : Hypergraph V) (α : ℝ) (x : V) :
    Measure (HypergraphMetric H) :=
  lazyWalkMeasure H (eeStepProb H) α x

/-- Definitional unfolding of `lazyEEMeasure`. -/
lemma lazyEEMeasure_def (H : Hypergraph V) (α : ℝ) (x : V) :
    lazyEEMeasure H α x = lazyWalkMeasure H (eeStepProb H) α x := rfl

/-- The `α`-lazy equal-nodes (EN) random-walk measure on `H`. -/
noncomputable def lazyENMeasure (H : Hypergraph V) (α : ℝ) (x : V) :
    Measure (HypergraphMetric H) :=
  lazyWalkMeasure H (enStepProb H) α x

/-- Definitional unfolding of `lazyENMeasure`. -/
lemma lazyENMeasure_def (H : Hypergraph V) (α : ℝ) (x : V) :
    lazyENMeasure H α x = lazyWalkMeasure H (enStepProb H) α x := rfl

/-- The `α`-lazy weighted-edges (WE) random-walk measure on `H`. -/
noncomputable def lazyWEMeasure (H : Hypergraph V) (α : ℝ) (x : V) :
    Measure (HypergraphMetric H) :=
  lazyWalkMeasure H (weStepProb H) α x

/-- Definitional unfolding of `lazyWEMeasure`. -/
lemma lazyWEMeasure_def (H : Hypergraph V) (α : ℝ) (x : V) :
    lazyWEMeasure H α x = lazyWalkMeasure H (weStepProb H) α x := rfl

/-- Evaluation of `lazyWalkMeasure` on a singleton `{toHypergraphMetric H z}`. -/
@[simp, grind =]
theorem lazyWalkMeasure_singleton (H : Hypergraph V) (P : V → V → ℝ) (α : ℝ) (x : V)
    (z : V(H)) :
    lazyWalkMeasure H P α x {toHypergraphMetric H z} =
      ENNReal.ofReal (lazyStepWeight P α x z.1) := by
  classical
  rw [lazyWalkMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_single z]
  · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  · intro w hw
    have hne : toHypergraphMetric H w ≠ toHypergraphMetric H z :=
      (toHypergraphMetric H).injective.ne hw
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]

/-- Explicit case-split evaluation of `lazyEEMeasure` on a singleton `{toHypergraphMetric H z}`. -/
theorem lazyEEMeasure_singleton (H : Hypergraph V) (α : ℝ) (x : V) (z : V(H)) :
    lazyEEMeasure H α x {toHypergraphMetric H z} =
      let _ := Classical.propDecidable
      ENNReal.ofReal (if z.1 = x then α else if HAdj H x z.1 then
        (1 - α) * ((H.degree x : ℝ)⁻¹ *
          ∑ᶠ e ∈ {e ∈ E(H) | x ∈ e ∧ z.1 ∈ e}, ((e.ncard - 1 : ℕ) : ℝ)⁻¹)
      else 0) := by
  classical
  rw [lazyEEMeasure_def, lazyWalkMeasure_singleton]; congr 1
  dsimp only [lazyStepWeight, eeStepProb]; split_ifs <;> ring

/-- At idleness `α = 1`, `lazyWalkMeasure H P 1 x` is the Dirac measure at `x` for `x ∈ V(H)`. -/
@[simp]
theorem lazyWalkMeasure_one (H : Hypergraph V) (P : V → V → ℝ) {x : V} (hx : x ∈ V(H)) :
    lazyWalkMeasure H P 1 x = Measure.dirac (toHypergraphMetric H ⟨x, hx⟩) := by
  classical
  ext s _
  rw [lazyWalkMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_single ⟨x, hx⟩]
  · simp [lazyStepWeight]
  · intro z hz
    have hzx : z.1 ≠ x := fun h ↦ hz (Subtype.ext h)
    simp [lazyStepWeight, hzx]

/-- At idleness `α = 1`, `lazyEEMeasure H 1 x` is the Dirac measure at `x` for `x ∈ V(H)`. -/
@[simp]
theorem lazyEEMeasure_one (H : Hypergraph V) {x : V} (hx : x ∈ V(H)) :
    lazyEEMeasure H 1 x = Measure.dirac (toHypergraphMetric H ⟨x, hx⟩) :=
  lazyWalkMeasure_one H (eeStepProb H) hx

/-- Finite representation of `lazyWalkMeasure` over `{x} ∪ N(x)` in `V(H)`. -/
theorem lazyWalkMeasure_eq_finset_sum {H : Hypergraph V} {P : V → V → ℝ} {x : V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hsupp : ∀ z, P x z ≠ 0 → HAdj H x z) (α : ℝ) (hx : x ∈ V(H)) :
    ∃ (S : Finset V(H)),
      ⟨x, hx⟩ ∈ S ∧
      (∀ z : V(H), HAdj H x z.1 → z ∈ S) ∧
      (∀ z : V(H), lazyStepWeight P α x z.1 ≠ 0 → z ∈ S) ∧
      lazyWalkMeasure H P α x =
        ∑ z ∈ S, ENNReal.ofReal (lazyStepWeight P α x z.1) •
          Measure.dirac (toHypergraphMetric H z) := by
  classical
  have hfinN : ((twoSection H).neighborSet ⟨x, hx⟩).Finite := by
    let _ := twoSectionLocallyFinite hLF hFL; exact Set.toFinite _
  let S : Finset V(H) := insert ⟨x, hx⟩ hfinN.toFinset
  have hxS : (⟨x, hx⟩ : V(H)) ∈ S := Finset.mem_insert_self _ _
  have hNS : ∀ z : V(H), HAdj H x z.1 → z ∈ S := fun z hz ↦
    Finset.mem_insert.mpr (Or.inr ((Set.Finite.mem_toFinset hfinN).mpr hz))
  have hmemS : ∀ z : V(H), lazyStepWeight P α x z.1 ≠ 0 → z ∈ S := fun z hz ↦ by
    by_cases hzx : z.1 = x
    · exact (Subtype.ext hzx : z = ⟨x, hx⟩) ▸ hxS
    · dsimp only [lazyStepWeight] at hz; rw [ite_eq_right hzx] at hz
      exact hNS z (hsupp z.1 (right_ne_zero_of_mul hz))
  refine ⟨S, hxS, hNS, hmemS, ?_⟩
  let μz : V(H) → Measure (HypergraphMetric H) := fun z ↦
    ENNReal.ofReal (lazyStepWeight P α x z.1) • Measure.dirac (toHypergraphMetric H z)
  change Measure.sum μz = ∑ z ∈ S, μz z
  rw [← Measure.sum_add_sum_compl (S : Set V(H)) μz]
  have hcompl : (Measure.sum fun i : ↥(S : Set V(H))ᶜ ↦ μz i.1) = 0 := by
    rw [Measure.sum_eq_zero]; intro i
    have h0 : lazyStepWeight P α x i.1.1 = 0 := by by_contra hne; exact i.2 (hmemS i.1 hne)
    simp [μz, h0]
  rw [hcompl, add_zero]
  exact Measure.sum_coe_finset S μz

/-- Every neighbor-supported `lazyWalkMeasure` on a locally finite loopless hypergraph has finite
atomic support. -/
theorem hasFiniteSupportMeasure_lazyWalkMeasure {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) (α : ℝ) {x : V} (hx : x ∈ V(H))
    (hniso : ¬ H.IsIsolated x) :
    HasFiniteSupportMeasure (lazyWalkMeasure H P α x) := by
  obtain ⟨_, hsupp, _⟩ := hP x hx hniso
  obtain ⟨S, _, _, hmemS, _⟩ := lazyWalkMeasure_eq_finset_sum hLF hFL hsupp α hx
  refine (S.finite_toSet.image (toHypergraphMetric H)).subset fun y hy ↦ ?_
  let z := ofHypergraphMetric H y
  have hy_eq : y = toHypergraphMetric H z := (toHypergraphMetric_ofHypergraphMetric H y).symm
  rw [Set.mem_ofPred_eq, hy_eq, lazyWalkMeasure_singleton] at hy
  exact ⟨z, hmemS z (fun h0 ↦ hy (by simp [h0])), hy_eq.symm⟩

private lemma measure_finset_sum_apply_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    {f : α → ℝ} {s : Finset ι} {μ : ι → Measure α}
    (h : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sum_stepKernel_erase_eq_finsum {H : Hypergraph V} {P : V → V → ℝ} {x : V}
    (hsupp : ∀ z, P x z ≠ 0 → HAdj H x z) (hx : x ∈ V(H))
    {S : Finset V(H)} [DecidableEq V(H)] (hNS : ∀ z : V(H), HAdj H x z.1 → z ∈ S) (g : V → ℝ) :
    ∑ z ∈ S.erase ⟨x, hx⟩, P x z.1 * g z.1 = ∑ᶠ w, P x w * g w := by
  classical
  let T : Finset V := (S.erase ⟨x, hx⟩).image Subtype.val
  have hsubT : Function.support (fun w ↦ P x w * g w) ⊆ (T : Set V) := fun w hw ↦ by
    have hadj : HAdj H x w := hsupp w (left_ne_zero_of_mul hw)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨w, hadj.mem_right⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ hadj.ne (congrArg Subtype.val h).symm, hNS ⟨w, hadj.mem_right⟩ hadj⟩, rfl⟩)
  rw [finsum_eq_sum_of_support_subset _ hsubT, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]

/-- When `α ∈ Set.Icc 0 1`, `x ∈ V(H)` is nonisolated, and `P` is a neighbor-supported step
kernel, `lazyWalkMeasure H P α x` is a probability measure. -/
theorem isProbabilityMeasure_lazyWalkMeasure {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) {α : ℝ} (hα : α ∈ Set.Icc 0 1) {x : V} (hx : x ∈ V(H))
    (hniso : ¬ H.IsIsolated x) :
    IsProbabilityMeasure (lazyWalkMeasure H P α x) := by
  classical
  obtain ⟨hnn, hsupp, hsum1⟩ := hP x hx hniso
  obtain ⟨S, hxS, hNS, _, hmeas⟩ := lazyWalkMeasure_eq_finset_sum hLF hFL hsupp α hx
  refine ⟨?_⟩
  rw [hmeas, measure_finset_sum_apply_aux]
  have hnnW : ∀ z : V(H), 0 ≤ lazyStepWeight P α x z.1 := fun z ↦ by
    dsimp only [lazyStepWeight]; split_ifs
    · exact hα.1
    · exact mul_nonneg (sub_nonneg.mpr hα.2) (hnn z.1)
  have hterm : ∀ z ∈ S,
      (ENNReal.ofReal (lazyStepWeight P α x z.1) •
        Measure.dirac (toHypergraphMetric H z)) Set.univ =
        ENNReal.ofReal (lazyStepWeight P α x z.1) := fun z _ ↦ by
    simp [Measure.dirac_apply' _ MeasurableSet.univ]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnnW z),
    ← Finset.add_sum_erase _ _ hxS]
  have h1 : lazyStepWeight P α x (⟨x, hx⟩ : V(H)).1 = α := by simp [lazyStepWeight]
  have h2 : ∀ z ∈ S.erase ⟨x, hx⟩, lazyStepWeight P α x z.1 = (1 - α) * P x z.1 := fun z hz ↦ by
    have hzx : z.1 ≠ x := fun h ↦ Finset.ne_of_mem_erase hz (Subtype.ext h)
    dsimp only [lazyStepWeight]; exact ite_eq_right hzx
  have hsumP : ∑ z ∈ S.erase ⟨x, hx⟩, P x z.1 = 1 := by
    simpa [hsum1] using sum_stepKernel_erase_eq_finsum hsupp hx hNS (fun _ ↦ 1)
  rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, hsumP, mul_one, add_sub_cancel,
    ENNReal.ofReal_one]

/-- Integrability of any real function against a neighbor-supported `lazyWalkMeasure`. -/
theorem integrable_lazyWalkMeasure {H : Hypergraph V} {P : V → V → ℝ} {x : V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hsupp : ∀ z, P x z ≠ 0 → HAdj H x z) (α : ℝ) (hx : x ∈ V(H))
    (f : HypergraphMetric H → ℝ) :
    Integrable f (lazyWalkMeasure H P α x) := by
  obtain ⟨S, _, _, _, hmeas⟩ := lazyWalkMeasure_eq_finset_sum hLF hFL hsupp α hx
  rw [hmeas]
  exact integrable_finset_sum_measure_aux fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integral against `lazyWalkMeasure` when `α ∈ Set.Icc 0 1` and `P` is a
neighbor-supported step kernel. -/
theorem integral_lazyWalkMeasure {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) {α : ℝ} (hα : α ∈ Set.Icc 0 1) {x : V} (hx : x ∈ V(H))
    (hniso : ¬ H.IsIsolated x) (f : HypergraphMetric H → ℝ) :
    ∫ y, f y ∂(lazyWalkMeasure H P α x) =
      let _ := Classical.propDecidable
      α * f (toHypergraphMetric H ⟨x, hx⟩) +
        (1 - α) * ∑ᶠ w, P x w *
          (if hw : w ∈ V(H) then f (toHypergraphMetric H ⟨w, hw⟩) else 0) := by
  classical
  obtain ⟨hnn, hsupp, _⟩ := hP x hx hniso
  obtain ⟨S, hxS, hNS, _, hmeas⟩ := lazyWalkMeasure_eq_finset_sum hLF hFL hsupp α hx
  have hnnW : ∀ z : V(H), 0 ≤ lazyStepWeight P α x z.1 := fun z ↦ by
    dsimp only [lazyStepWeight]; split_ifs
    · exact hα.1
    · exact mul_nonneg (sub_nonneg.mpr hα.2) (hnn z.1)
  rw [hmeas, integral_finsetSum_measure
    (fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  have hterm : ∀ z ∈ S,
      (∫ y, f y ∂(ENNReal.ofReal (lazyStepWeight P α x z.1) •
        Measure.dirac (toHypergraphMetric H z))) =
        lazyStepWeight P α x z.1 * f (toHypergraphMetric H z) := fun z _ ↦ by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hnnW z)]
  rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hxS]
  have h1 : lazyStepWeight P α x (⟨x, hx⟩ : V(H)).1 * f (toHypergraphMetric H ⟨x, hx⟩) =
      α * f (toHypergraphMetric H ⟨x, hx⟩) := by simp [lazyStepWeight]
  let g : V → ℝ := fun w ↦ if hw : w ∈ V(H) then f (toHypergraphMetric H ⟨w, hw⟩) else 0
  have h2 : ∀ z ∈ S.erase ⟨x, hx⟩,
      lazyStepWeight P α x z.1 * f (toHypergraphMetric H z) =
        (1 - α) * (P x z.1 * g z.1) := fun z hz ↦ by
    have hzx : z.1 ≠ x := fun h ↦ Finset.ne_of_mem_erase hz (Subtype.ext h)
    dsimp only [lazyStepWeight, g]; rw [ite_eq_right hzx, dite_eq_left z.2, mul_assoc]
  rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum,
    sum_stepKernel_erase_eq_finsum hsupp hx hNS g]

/-- The `α`-lazy simple random-walk measure on a locally finite simple graph `G`. -/
noncomputable def graphLazyMeasure (G : SimpleGraph W) [G.LocallyFinite] (α : ℝ) (x : W) :
    Measure (SimpleGraph.WithGraphMetric G) :=
  ENNReal.ofReal α • Measure.dirac (SimpleGraph.toGraphMetric G x) +
    ENNReal.ofReal (1 - α) • G.neighborUniformMeasure x

/-- Definitional unfolding of `graphLazyMeasure`. -/
lemma graphLazyMeasure_def (G : SimpleGraph W) [G.LocallyFinite] (α : ℝ) (x : W) :
    graphLazyMeasure G α x =
      ENNReal.ofReal α • Measure.dirac (SimpleGraph.toGraphMetric G x) +
        ENNReal.ofReal (1 - α) • G.neighborUniformMeasure x := rfl

/-- At `α = 0`, `graphLazyMeasure` equals `SimpleGraph.neighborUniformMeasure`. -/
@[simp]
theorem graphLazyMeasure_zero (G : SimpleGraph W) [G.LocallyFinite] (x : W) :
    graphLazyMeasure G 0 x = G.neighborUniformMeasure x := by simp [graphLazyMeasure_def]

/-- At `α = 1`, `graphLazyMeasure` equals the Dirac measure at `x`. -/
@[simp]
theorem graphLazyMeasure_one (G : SimpleGraph W) [G.LocallyFinite] (x : W) :
    graphLazyMeasure G 1 x = Measure.dirac (SimpleGraph.toGraphMetric G x) := by
  simp [graphLazyMeasure_def]

/-- Evaluation of `graphLazyMeasure` on a singleton `{SimpleGraph.toGraphMetric G z}` for
`α ∈ Set.Icc 0 1` and `0 < G.degree x`. -/
theorem graphLazyMeasure_singleton (G : SimpleGraph W) [G.LocallyFinite] {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) {x : W} (hdeg : 0 < G.degree x) (z : W) :
    graphLazyMeasure G α x {SimpleGraph.toGraphMetric G z} =
      let _ := Classical.propDecidable
      ENNReal.ofReal
        (if z = x then α else if G.Adj x z then (1 - α) / (G.degree x : ℝ) else 0) := by
  classical
  dsimp only
  rw [graphLazyMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    G.neighborUniformMeasure_singleton, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hzx : z = x
  · subst hzx; simp
  · have hneq : SimpleGraph.toGraphMetric G x ≠ SimpleGraph.toGraphMetric G z :=
      (SimpleGraph.toGraphMetric G).injective.ne (Ne.symm hzx)
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hneq), mul_zero, zero_add,
      ite_eq_right hzx]
    by_cases hadj : G.Adj x z
    · rw [ite_eq_left hadj, ite_eq_left hadj, div_eq_mul_inv,
        ENNReal.ofReal_mul (sub_nonneg.mpr hα.2),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hdeg), ENNReal.ofReal_natCast]
    · rw [ite_eq_right hadj, ite_eq_right hadj, mul_zero, ENNReal.ofReal_zero]

/-- `α`-lazy Ollivier--Ricci curvature on a locally finite simple graph `G`. -/
noncomputable def graphLazyOllivierRicci (G : SimpleGraph W) [G.LocallyFinite]
    (α : ℝ) (x y : W) : ℝ :=
  1 - (TauCeti.wassersteinEDist 1 (graphLazyMeasure G α x) (graphLazyMeasure G α y)).toReal /
    (G.dist x y : ℝ)

/-- Definitional unfolding of `graphLazyOllivierRicci`. -/
lemma graphLazyOllivierRicci_def (G : SimpleGraph W) [G.LocallyFinite] (α : ℝ) (x y : W) :
    graphLazyOllivierRicci G α x y =
      1 - (TauCeti.wassersteinEDist 1 (graphLazyMeasure G α x) (graphLazyMeasure G α y)).toReal /
        (G.dist x y : ℝ) := rfl

/-- At `α = 0`, `graphLazyOllivierRicci` coincides with `SimpleGraph.ollivierRicci`. -/
@[simp]
theorem graphLazyOllivierRicci_zero (G : SimpleGraph W) [G.LocallyFinite] (x y : W) :
    graphLazyOllivierRicci G 0 x y = G.ollivierRicci x y := by
  simp [graphLazyOllivierRicci_def, SimpleGraph.ollivierRicci_def]

/-- Lin--Lu--Yau curvature of a locally finite simple graph defined via the left-hand limit
`\lim_{\alpha \uparrow 1} \kappa_\alpha^G(x, y) / (1 - \alpha)`. -/
noncomputable def graphLazyLinLuYau (G : SimpleGraph W) [G.LocallyFinite] (x y : W) : ℝ :=
  limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1)) (fun α ↦ graphLazyOllivierRicci G α x y / (1 - α))

/-- Definitional unfolding of `graphLazyLinLuYau`. -/
lemma graphLazyLinLuYau_def (G : SimpleGraph W) [G.LocallyFinite] (x y : W) :
    graphLazyLinLuYau G x y =
      limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (fun α ↦ graphLazyOllivierRicci G α x y / (1 - α)) := rfl

/-- `α`-Ollivier--Ricci curvature on `H` driven by transition kernel `P`. -/
noncomputable def walkOllivierRicci (H : Hypergraph V) (P : V → V → ℝ) (α : ℝ) (x y : V) : ℝ :=
  1 - wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) / (H.dist x y : ℝ)

/-- Definitional unfolding of `walkOllivierRicci`. -/
lemma walkOllivierRicci_def (H : Hypergraph V) (P : V → V → ℝ) (α : ℝ) (x y : V) :
    walkOllivierRicci H P α x y =
      1 - wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y) /
        (H.dist x y : ℝ) := rfl

/-- Lin--Lu--Yau curvature on `H` driven by transition kernel `P`, defined as the left-hand limit
as `α` approaches `1` from below. -/
noncomputable def walkLinLuYau (H : Hypergraph V) (P : V → V → ℝ) (x y : V) : ℝ :=
  limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1)) (fun α ↦ walkOllivierRicci H P α x y / (1 - α))

/-- Definitional unfolding of `walkLinLuYau`. -/
lemma walkLinLuYau_def (H : Hypergraph V) (P : V → V → ℝ) (x y : V) :
    walkLinLuYau H P x y =
      limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (fun α ↦ walkOllivierRicci H P α x y / (1 - α)) := rfl

/-- The `α`-Ollivier--Ricci curvature `\kappa_\alpha^{\mathcal{H}}(x, y)` on `H` (equal-edges
random walk). -/
noncomputable def ollivierRicci (H : Hypergraph V) (α : ℝ) (x y : V) : ℝ :=
  walkOllivierRicci H (eeStepProb H) α x y

/-- Definitional unfolding of `ollivierRicci`. -/
lemma ollivierRicci_def (H : Hypergraph V) (α : ℝ) (x y : V) :
    ollivierRicci H α x y = walkOllivierRicci H (eeStepProb H) α x y := rfl

/-- On strictly adjacent vertices `HAdj H x y`,
`ollivierRicci H α x y = 1 - wassersteinDist1 H (lazyEEMeasure H α x) (lazyEEMeasure H α y)`. -/
theorem ollivierRicci_of_hAdj {H : Hypergraph V} (α : ℝ) {x y : V} (hxy : HAdj H x y) :
    ollivierRicci H α x y =
      1 - wassersteinDist1 H (lazyEEMeasure H α x) (lazyEEMeasure H α y) := by
  rw [ollivierRicci_def, walkOllivierRicci_def, ← lazyEEMeasure_def, ← lazyEEMeasure_def,
    hxy.dist_eq_one, Nat.cast_one, div_one]

/-- At idleness `α = 1`, `walkOllivierRicci H P 1 x y = 0` for strictly adjacent `x` and `y`. -/
theorem walkOllivierRicci_one_of_hAdj {H : Hypergraph V} (P : V → V → ℝ) {x y : V}
    (hxy : HAdj H x y) : walkOllivierRicci H P 1 x y = 0 := by
  rw [walkOllivierRicci_def, lazyWalkMeasure_one H P hxy.mem_left,
    lazyWalkMeasure_one H P hxy.mem_right, wassersteinDist1_def, wassersteinEDist1_def,
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_toHypergraphMetric, hxy.edist_eq_one,
    hxy.dist_eq_one]
  simp

/-- At idleness `α = 1`, `ollivierRicci H 1 x y = 0` for strictly adjacent `x` and `y`. -/
theorem ollivierRicci_one_of_hAdj {H : Hypergraph V} {x y : V} (hxy : HAdj H x y) :
    ollivierRicci H 1 x y = 0 := walkOllivierRicci_one_of_hAdj (eeStepProb H) hxy

/-- The Lin--Lu--Yau curvature `\kappa_{\mathrm{LLY}}^{\mathcal{H}}(x, y)` on `H`, defined as the
left-hand limit of `ollivierRicci H α x y / (1 - α)` as `α` tends to `1` from below. -/
noncomputable def linLuYauCurvature (H : Hypergraph V) (x y : V) : ℝ :=
  walkLinLuYau H (eeStepProb H) x y

/-- Definitional unfolding of `linLuYauCurvature`. -/
lemma linLuYauCurvature_def (H : Hypergraph V) (x y : V) :
    linLuYauCurvature H x y =
      limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (fun α ↦ ollivierRicci H α x y / (1 - α)) := rfl

/-- `H` has *nonnegative Lin--Lu--Yau curvature* if `0 ≤ linLuYauCurvature H x y` for every
strictly adjacent pair `HAdj H x y`. -/
def HasNonnegLLYCurvature (H : Hypergraph V) : Prop :=
  ∀ x y, HAdj H x y → 0 ≤ linLuYauCurvature H x y

/-- Definitional unfolding of `HasNonnegLLYCurvature`. -/
lemma hasNonnegLLYCurvature_def (H : Hypergraph V) :
    HasNonnegLLYCurvature H ↔ ∀ x y, HAdj H x y → 0 ≤ linLuYauCurvature H x y := Iff.rfl

/-- `H` has *positive Lin--Lu--Yau curvature* if `0 < linLuYauCurvature H x y` for every strictly
adjacent pair `HAdj H x y`. -/
def HasPosLLYCurvature (H : Hypergraph V) : Prop :=
  ∀ x y, HAdj H x y → 0 < linLuYauCurvature H x y

/-- Definitional unfolding of `HasPosLLYCurvature`. -/
lemma hasPosLLYCurvature_def (H : Hypergraph V) :
    HasPosLLYCurvature H ↔ ∀ x y, HAdj H x y → 0 < linLuYauCurvature H x y := Iff.rfl

/-- Positive Lin--Lu--Yau curvature implies nonnegative Lin--Lu--Yau curvature. -/
theorem HasPosLLYCurvature.hasNonnegLLYCurvature {H : Hypergraph V}
    (hpos : HasPosLLYCurvature H) : HasNonnegLLYCurvature H :=
  fun x y hxy ↦ (hpos x y hxy).le

/-- A function `g : ℝ → ℝ` is *affine on `I`* if `g α = m * α + c` for all `α ∈ I` for some
`m, c : ℝ`. -/
def IsAffineOn (I : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ m c : ℝ, ∀ α ∈ I, g α = m * α + c

/-- Definitional unfolding of `IsAffineOn`. -/
lemma isAffineOn_def (I : Set ℝ) (g : ℝ → ℝ) :
    IsAffineOn I g ↔ ∃ m c : ℝ, ∀ α ∈ I, g α = m * α + c := Iff.rfl

/-- `IsAffineOn` is preserved under `c₀ - g ·`. -/
theorem IsAffineOn.const_sub {I : Set ℝ} {g : ℝ → ℝ} (c₀ : ℝ) (hg : IsAffineOn I g) :
    IsAffineOn I (fun x ↦ c₀ - g x) := by
  obtain ⟨m, c, hmc⟩ := hg
  exact ⟨-m, c₀ - c, fun α hα ↦ by dsimp only; rw [hmc α hα]; ring⟩

/-- Monotonicity of `IsAffineOn` under subset inclusion. -/
theorem IsAffineOn.mono {I J : Set ℝ} {g : ℝ → ℝ} (hIJ : I ⊆ J) (hg : IsAffineOn J g) :
    IsAffineOn I g :=
  let ⟨m, c, hmc⟩ := hg; ⟨m, c, fun α hα ↦ hmc α (hIJ hα)⟩

/-- On any closed interval `Set.Icc a b`, `g` is affine if and only if `g` is both convex and
concave on `Set.Icc a b`. -/
theorem isAffineOn_Icc_iff_convexOn_and_concaveOn {a b : ℝ} {g : ℝ → ℝ} :
    IsAffineOn (Set.Icc a b) g ↔
      ConvexOn ℝ (Set.Icc a b) g ∧ ConcaveOn ℝ (Set.Icc a b) g := by
  constructor
  · rintro ⟨m, c, hmc⟩
    refine ⟨⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩,
      ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩⟩ <;>
    · rw [hmc _ ((convex_Icc a b) hx hy hu hv huv), hmc x hx, hmc y hy]
      simp only [smul_eq_mul]; linarith [congrArg (· * c) huv]
  · rintro ⟨hconv, hconc⟩
    rcases lt_or_ge b a with hba | hab
    · exact ⟨0, 0, fun _ hx ↦ False.elim (not_le_of_gt hba (hx.1.trans hx.2))⟩
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact ⟨0, g a, fun x hx ↦ by obtain rfl : x = a := le_antisymm hx.2 hx.1; ring⟩
      · let m := (g b - g a) / (b - a)
        refine ⟨m, g a - m * a, fun x hx ↦ ?_⟩
        let t := (x - a) / (b - a)
        have hba_pos : 0 < b - a := sub_pos.mpr hlt
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le
        have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hba_pos).mpr (by linarith [hx.2]))
        have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
        have hcomb : (1 - t) • a + t • b = x := by
          simp only [smul_eq_mul, t]; field_simp [hba_pos.ne']; ring
        have hle := hconv.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht1 ht0 hsum
        have hge := hconc.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht1 ht0 hsum
        rw [hcomb] at hle hge
        have heq : g x = (1 - t) * g a + t * g b := by
          simpa [smul_eq_mul] using le_antisymm hle hge
        rw [heq]; dsimp only [t, m]; field_simp [hba_pos.ne']; ring

/-- A function `g : ℝ → ℝ` is *piecewise affine with at most `k` pieces on `[a, b]`* if there is a
monotone partition `a = t 0 ≤ t 1 ≤ ⋯ ≤ t k = b` such that `g` is affine on `[t i, t (i + 1)]` for
each `i : Fin k`. -/
def IsPiecewiseAffineOnIcc (k : ℕ) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ t : Fin (k + 1) → ℝ,
    t 0 = a ∧ t (Fin.last k) = b ∧ Monotone t ∧
    ∀ i : Fin k, IsAffineOn (Set.Icc (t i.castSucc) (t i.succ)) g

/-- Definitional unfolding of `IsPiecewiseAffineOnIcc`. -/
lemma isPiecewiseAffineOnIcc_def (k : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    IsPiecewiseAffineOnIcc k a b g ↔
      ∃ t : Fin (k + 1) → ℝ,
        t 0 = a ∧ t (Fin.last k) = b ∧ Monotone t ∧
        ∀ i : Fin k, IsAffineOn (Set.Icc (t i.castSucc) (t i.succ)) g := Iff.rfl

/-- An affine function on `[a, b]` (`a ≤ b`) is piecewise affine with `1` piece. -/
theorem IsAffineOn.isPiecewiseAffineOnIcc_one {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IsAffineOn (Set.Icc a b) g) : IsPiecewiseAffineOnIcc 1 a b g := by
  refine ⟨![a, b], rfl, rfl, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i; simpa using hg

/-- `IsPiecewiseAffineOnIcc` is preserved under `c₀ - g ·`. -/
theorem IsPiecewiseAffineOnIcc.const_sub {k : ℕ} {a b : ℝ} {g : ℝ → ℝ} (c₀ : ℝ)
    (hg : IsPiecewiseAffineOnIcc k a b g) :
    IsPiecewiseAffineOnIcc k a b (fun x ↦ c₀ - g x) :=
  let ⟨t, ht0, htk, hmono, haff⟩ := hg
  ⟨t, ht0, htk, hmono, fun i ↦ (haff i).const_sub c₀⟩

private lemma isPiecewiseAffineOnIcc_succ {k : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg : IsPiecewiseAffineOnIcc k a b g) : IsPiecewiseAffineOnIcc (k + 1) a b g := by
  obtain ⟨t, ht0, htk, hmono, haff⟩ := hg
  let t' : Fin (k + 2) → ℝ := fun i ↦ if hi : i.1 < k + 1 then t ⟨i.1, hi⟩ else b
  have ht'_lt : ∀ i : Fin (k + 1), t' i.castSucc = t i := fun i ↦ by
    dsimp only [t']; rw [Fin.val_castSucc, dite_eq_left i.isLt]
  have ht'_last : t' (Fin.last (k + 1)) = b := by
    dsimp only [t']; exact dite_eq_right (Nat.lt_irrefl _)
  refine ⟨t', ?_, ht'_last, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simpa [ht0] using ht'_lt 0
  · by_cases hj : j.1 < k + 1
    · have hi : i.1 < k + 1 := Nat.lt_of_le_of_lt hij hj
      dsimp only [t']; rw [dite_eq_left hi, dite_eq_left hj]; exact hmono hij
    · by_cases hi : i.1 < k + 1
      · dsimp only [t']; rw [dite_eq_left hi, dite_eq_right hj, ← htk]
        exact hmono (Fin.le_last ⟨i.1, hi⟩)
      · dsimp only [t']; rw [dite_eq_right hi, dite_eq_right hj]
  · by_cases hi : i.1 < k
    · have h1 : t' i.castSucc = t ⟨i.1, Nat.lt_succ_of_lt hi⟩ := ht'_lt i
      have h2 : t' i.succ = t ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ := by
        dsimp only [t']
        have hlt : (i.succ).1 < k + 1 := Nat.succ_lt_succ hi
        rw [dite_eq_left hlt]; rfl
      rw [h1, h2]
      exact haff ⟨i.1, hi⟩
    · have hik : i = Fin.last k := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      subst hik
      rw [ht'_lt (Fin.last k), htk]
      have hlast : t' (Fin.last k).succ = b := ht'_last
      rw [hlast]
      exact ⟨0, g b, fun x hx ↦ by obtain rfl : x = b := le_antisymm hx.2 hx.1; ring⟩

/-- Monotonicity of `IsPiecewiseAffineOnIcc` in the piece bound `k`. -/
theorem IsPiecewiseAffineOnIcc.mono_pieces {k₁ k₂ : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hk : k₁ ≤ k₂) (hg : IsPiecewiseAffineOnIcc k₁ a b g) :
    IsPiecewiseAffineOnIcc k₂ a b g := by
  induction hk with
  | refl => exact hg
  | step _ ih => exact isPiecewiseAffineOnIcc_succ ih

end OptimalTransportAndCurvature

end Papers.arxiv_2608_06029
