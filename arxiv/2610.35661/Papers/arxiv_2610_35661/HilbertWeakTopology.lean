module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "The Riesz representation
   in submetric spaces and its probabilistic aspects", arXiv:2610.35661,
   https://arxiv.org/abs/2610.35661. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2610_35661.RieszRepresentation
public import Papers.arxiv_2610_35661.Submetric

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Weak Topology on Separable Hilbert Spaces and Fernique's Counterexample

This module formalizes Example `\ref{ExHilb}` (Section 3) and Fernique's counterexample
(`[Fern67, Exemple 1.6.4]`, Section 4) from Adam Jakubowski, *"The Riesz representation in
submetric spaces and its probabilistic aspects"* (`arXiv:2610.35661`).

## Main declarations

* `t2Space_weakSpace`, `completelyRegularSpace_weakSpace`, `t35Space_weakSpace`: the weak
  topology `(H, τ_w)` on any real inner product space `H` is Hausdorff, completely regular (via
  the right uniformity of the topological additive group `WeakSpace ℝ H`), and Tychonoff
  (`T35Space`).
* `isSubmetricSpace_weakSpace_of_separable`: on a separable real inner product space `H`,
  `(H, τ_w)` is submetric via a countable dense family of inner product functionals.
* `isClosed_toWeakSpace_closedBall`, `borel_weakSpace_eq_map`, `toWeakSpaceBorelEquiv`: norm
  closed balls are weakly closed, and on a separable real inner product space the weak and norm
  Borel `σ`-algebras coincide (`B_{τ_w} = B_{‖·‖}`).
* `isCompact_toWeakSpace_closedBall`, `weakSpace_isTightMeasureSet_range_iff_norm_tail`,
  `weakSpace_isTightMeasureSet_range_iff_nat_norm_tail`: characterization of weak compactness via
  norm-boundedness and of uniform `τ_w`-tightness via uniform norm-tail decay `\eqref{eq:L464}`.
* `individual_norm_tight_of_weak_strictContinuous`,
  `strictlyEquicontinuous_dirac_basis_weakSpace`,
  `not_uniform_norm_strictContinuous_of_weak_equicontinuous`: every individual strictly
  `τ_w`-continuous positive linear functional on a separable Hilbert space extends to a strictly
  `‖·‖`-continuous functional, whereas an equicontinuous family `{Λ_n}` in the strict
  `τ_w`-topology on `ℓ²(ℕ)` need not admit a uniform dominating weight in `V_∞(‖·‖)`.
* `ferniqueMeasure`, `ferniqueProbMeasure`, `tendsto_ferniqueProbMeasure_dirac_zero`,
  `tendsto_ferniqueMeasure_norm_gt`, `not_isTightMeasureSet_subseq_ferniqueMeasure`,
  `fernique_counterexample`: Fernique's sequence of uniform finite-support probability measures on
  `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` converging weakly (`⇒_{τ_w}`) to `δ_0` while pushing all
  mass outside every norm ball (`ν_n({‖x‖ > R}) → 1`), so no subsequence is uniformly `τ_w`-tight.

## Source correspondence

* Section 3: `t35Space_weakSpace`, `isSubmetricSpace_weakSpace_of_separable`,
  `borel_weakSpace_eq_map`, `weakSpace_isTightMeasureSet_range_iff_nat_norm_tail`,
  `individual_norm_tight_of_weak_strictContinuous`,
  `not_uniform_norm_strictContinuous_of_weak_equicontinuous`.
* Section 4 (`[Fern67, Exemple 1.6.4]`): `ferniqueMeasure`,
  `tendsto_ferniqueProbMeasure_dirac_zero`, `tendsto_ferniqueMeasure_norm_gt`,
  `not_isTightMeasureSet_subseq_ferniqueMeasure`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_35661

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal Topology

noncomputable section

/-! ### Tychonoff and submetric structure of `(H, τ_w)` -/

/-- The weak topology on any real inner product space `H` is Hausdorff (`T2Space`). -/
theorem t2Space_weakSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    T2Space (WeakSpace ℝ H) := by
  let φ : WeakSpace ℝ H → (H → ℝ) := fun x y ↦ ⟪y, (toWeakSpace ℝ H).symm x⟫_ℝ
  have hcont : Continuous φ :=
    continuous_pi fun y ↦ WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ y)
  have hinj : Function.Injective φ := by
    intro x₁ x₂ h
    apply (toWeakSpace ℝ H).symm.injective
    refine ext_inner_left ℝ fun y ↦ ?_
    exact congrFun h y
  exact T2Space.of_injective_continuous hinj hcont

/-- The weak topology on any real inner product space `H` is completely regular, obtained from the
right uniformity on the topological additive group `WeakSpace ℝ H`. -/
theorem completelyRegularSpace_weakSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : CompletelyRegularSpace (WeakSpace ℝ H) := by
  let _ : UniformSpace (WeakSpace ℝ H) :=
    IsTopologicalAddGroup.rightUniformSpace (WeakSpace ℝ H)
  infer_instance

/-- The weak topology `(H, τ_w)` on any real inner product space `H` is Tychonoff
(`T35Space`). -/
theorem t35Space_weakSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    T35Space (WeakSpace ℝ H) := by
  have _ : T2Space (WeakSpace ℝ H) := t2Space_weakSpace H
  have _ : CompletelyRegularSpace (WeakSpace ℝ H) := completelyRegularSpace_weakSpace H
  exact ⟨⟩

/-- On a separable real inner product space `H`, `(H, τ_w)` is a submetric space, constructed from
a countable dense sequence of inner-product functionals via `\eqref{eq:4}`. -/
theorem isSubmetricSpace_weakSpace_of_separable (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] :
    IsSubmetricSpace (WeakSpace ℝ H) := by
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq H
  let f : ℕ → C(WeakSpace ℝ H, ℝ) := fun n ↦
    ⟨fun x ↦ ⟪s n, (toWeakSpace ℝ H).symm x⟫_ℝ,
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (s n))⟩
  refine isSubmetricSpace_of_countable_separating f fun x y hxy ↦ ?_
  apply (toWeakSpace ℝ H).symm.injective
  let u : H := (toWeakSpace ℝ H).symm x
  let v : H := (toWeakSpace ℝ H).symm y
  have hzero : ∀ n : ℕ, ⟪s n, u - v⟫_ℝ = 0 := fun n ↦ by
    have hn : ⟪s n, u⟫_ℝ = ⟪s n, v⟫_ℝ := hxy n
    rw [inner_sub_right, hn, sub_self]
  have hclosed : IsClosed {z : H | ⟪z, u - v⟫_ℝ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hrange : Set.range s ⊆ {z : H | ⟪z, u - v⟫_ℝ = 0} := by
    rintro _ ⟨n, rfl⟩
    exact hzero n
  have huniv : {z : H | ⟪z, u - v⟫_ℝ = 0} = Set.univ := by
    rw [← Set.univ_subset_iff, ← hs.closure_range]
    exact hclosed.closure_subset_iff.mpr hrange
  have hself : ⟪u - v, u - v⟫_ℝ = 0 := by
    have hmem : u - v ∈ {z : H | ⟪z, u - v⟫_ℝ = 0} := huniv ▸ Set.mem_univ _
    exact hmem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Neighborhood basis characterization at `0` in `WeakSpace ℝ H` for a real Hilbert space `H`:
every weak neighborhood of `0` contains a finite intersection of inner-product strips
`{ x | ∀ y ∈ s, |⟪y, (toWeakSpace ℝ H).symm x⟫_ℝ| < ε }`, and every such strip is a weak
neighborhood of `0`. -/
theorem weakSpace_mem_nhds_zero_iff (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : Set (WeakSpace ℝ H)) :
    U ∈ 𝓝 (0 : WeakSpace ℝ H) ↔
      ∃ (s : Finset H) (ε : ℝ), 0 < ε ∧
        {x : WeakSpace ℝ H | ∀ y ∈ s, |⟪y, (toWeakSpace ℝ H).symm x⟫_ℝ| < ε} ⊆ U := by
  classical
  constructor
  · intro hU
    have hnhds : U ∈ @nhds (WeakBilin (topDualPairing ℝ H).flip)
        (WeakBilin.instTopologicalSpace _) 0 := hU
    rw [nhds_induced] at hnhds
    obtain ⟨t, ht, htU⟩ := Filter.mem_comap.mp hnhds
    rw [nhds_pi, Filter.mem_pi'] at ht
    obtain ⟨J, p, hp, hp_sub⟩ := ht
    have hrad : ∀ l : StrongDual ℝ H, ∃ δ : ℝ, 0 < δ ∧
        (l ∈ J → Metric.ball (0 : ℝ) δ ⊆ p l) := by
      intro l
      by_cases hl : l ∈ J
      · have hpl : p l ∈ 𝓝 (0 : ℝ) := by
          convert hp l using 2
          symm
          change ((topDualPairing ℝ H).flip (0 : H)) l = 0
          rw [map_zero, LinearMap.zero_apply]
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hpl
        exact ⟨δ, hδ, fun _ ↦ hsub⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hl⟩
    choose δ hδ_pos hδ_sub using hrad
    let ε : ℝ := if hJ : J.Nonempty then J.inf' hJ δ else 1
    have hε_pos : 0 < ε := by
      dsimp [ε]
      split_ifs with hJ
      · exact (Finset.lt_inf'_iff hJ).mpr fun l _ ↦ hδ_pos l
      · exact one_pos
    let s : Finset H := J.image (InnerProductSpace.toDual ℝ H).symm
    refine ⟨s, ε, hε_pos, fun x hx ↦ htU ?_⟩
    refine hp_sub fun l hl ↦ hδ_sub l hl ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change |l ((toWeakSpace ℝ H).symm x)| < δ l
    have hy_mem : (InnerProductSpace.toDual ℝ H).symm l ∈ s :=
      Finset.mem_image_of_mem _ hl
    have hinner := hx ((InnerProductSpace.toDual ℝ H).symm l) hy_mem
    rw [InnerProductSpace.toDual_symm_apply] at hinner
    have hε_le : ε ≤ δ l := by
      dsimp [ε]
      split_ifs with hJ
      · exact Finset.inf'_le δ hl
      · exact absurd ⟨l, hl⟩ hJ
    exact hinner.trans_le hε_le
  · rintro ⟨s, ε, hε, hsub⟩
    have hopen : IsOpen {x : WeakSpace ℝ H | ∀ y ∈ s, |⟪y, (toWeakSpace ℝ H).symm x⟫_ℝ| < ε} := by
      have heq : {x : WeakSpace ℝ H | ∀ y ∈ s, |⟪y, (toWeakSpace ℝ H).symm x⟫_ℝ| < ε} =
          ⋂ y ∈ s, (fun x : WeakSpace ℝ H ↦ |⟪y, (toWeakSpace ℝ H).symm x⟫_ℝ|) ⁻¹' Iio ε := by
        ext x
        simp
      rw [heq]
      refine isOpen_biInter_finset fun y _ ↦ ?_
      have hcont : Continuous (fun x : WeakSpace ℝ H ↦ |⟪y, (toWeakSpace ℝ H).symm x⟫_ℝ|) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ y)).abs
      exact isOpen_Iio.preimage hcont
    have hmem0 : (0 : WeakSpace ℝ H) ∈
        {x : WeakSpace ℝ H | ∀ y ∈ s, |⟪y, (toWeakSpace ℝ H).symm x⟫_ℝ| < ε} := by
      intro y _
      simp [hε]
    exact Filter.mem_of_superset (hopen.mem_nhds hmem0) hsub

/-! ### Coincidence of weak and norm Borel `σ`-algebras -/

private lemma norm_le_iff_forall_inner_unit_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : ℕ → H} (hs : DenseRange s) {r : ℝ} (hr : 0 ≤ r) (y : H) :
    ‖y‖ ≤ r ↔
      ∀ n : ℕ,
        ⟪if ‖s n‖ ≤ 1 then s n else (‖s n‖)⁻¹ • s n, y⟫_ℝ ≤ r := by
  let u : ℕ → H := fun n ↦ if ‖s n‖ ≤ 1 then s n else (‖s n‖)⁻¹ • s n
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ 1 := fun n ↦ by
    dsimp [u]
    split_ifs with hsn
    · exact hsn
    · have hpos : 0 < ‖s n‖ := lt_trans zero_lt_one (lt_of_not_ge hsn)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  constructor
  · intro hy n
    calc
      ⟪u n, y⟫_ℝ ≤ ‖u n‖ * ‖y‖ := real_inner_le_norm (u n) y
      _ ≤ 1 * r := mul_le_mul (hu_norm n) hy (norm_nonneg y) zero_le_one
      _ = r := one_mul r
  · intro hinner
    by_cases hy0 : y = 0
    · simpa [hy0] using hr
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let z : H := (‖y‖)⁻¹ • y
      have hz_norm : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hzy : ⟪z, y⟫_ℝ = ‖y‖ := by
        dsimp [z]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul]
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let δ : ℝ := ε / (2 * ‖y‖)
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hs z δ hδ_pos
      have hsn_dist : ‖s n - z‖ < δ := by
        rw [dist_comm, dist_eq_norm] at hn
        exact hn
      have hun_dist : ‖u n - z‖ < 2 * δ := by
        dsimp [u]
        split_ifs with hsn
        · exact hsn_dist.trans (by linarith)
        · have hpos : 0 < ‖s n‖ := lt_trans zero_lt_one (lt_of_not_ge hsn)
          have hus : ‖(‖s n‖)⁻¹ • s n - s n‖ ≤ ‖s n‖ - 1 := by
            have heq : (‖s n‖)⁻¹ • s n - s n = ((‖s n‖)⁻¹ - 1) • s n := by
              rw [sub_smul, one_smul]
            rw [heq, norm_smul, Real.norm_of_nonpos]
            · have : -((‖s n‖)⁻¹ - 1) * ‖s n‖ = ‖s n‖ - 1 := by
                field_simp [hpos.ne']
                ring
              exact this.le
            · rw [sub_nonpos]
              exact inv_le_one_of_one_le₀ (le_of_not_ge hsn)
          have hnorm_sub : ‖s n‖ - 1 ≤ ‖s n - z‖ := by
            rw [← hz_norm]
            exact norm_sub_norm_le _ _
          calc
            ‖(‖s n‖)⁻¹ • s n - z‖
              ≤ ‖(‖s n‖)⁻¹ • s n - s n‖ + ‖s n - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ (‖s n‖ - 1) + ‖s n - z‖ := add_le_add hus le_rfl
            _ ≤ ‖s n - z‖ + ‖s n - z‖ := add_le_add hnorm_sub le_rfl
            _ < δ + δ := add_lt_add hsn_dist hsn_dist
            _ = 2 * δ := by ring
      have hle : ‖y‖ ≤ r + ‖z - u n‖ * ‖y‖ := by
        calc
          ‖y‖ = ⟪z, y⟫_ℝ := hzy.symm
          _ = ⟪u n, y⟫_ℝ + ⟪z - u n, y⟫_ℝ := by rw [inner_sub_left]; ring
          _ ≤ r + ‖z - u n‖ * ‖y‖ := add_le_add (hinner n) (real_inner_le_norm _ _)
      have hdist_lt : ‖z - u n‖ * ‖y‖ < ε := by
        rw [norm_sub_rev]
        calc
          ‖u n - z‖ * ‖y‖ < (2 * δ) * ‖y‖ := mul_lt_mul_of_pos_right hun_dist hy_pos
          _ = ε := by
            dsimp [δ]
            field_simp [hy_pos.ne']
      linarith

/-- In a separable real inner product space `H`, every norm-closed ball has weakly closed image in
`WeakSpace ℝ H`. -/
theorem isClosed_toWeakSpace_closedBall (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] (c : H) (r : ℝ) :
    IsClosed (toWeakSpace ℝ H '' Metric.closedBall c r) := by
  have hzero : IsClosed (toWeakSpace ℝ H '' Metric.closedBall (0 : H) r) := by
    by_cases hr : 0 ≤ r
    · obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq H
      let u : ℕ → H := fun n ↦ if ‖s n‖ ≤ 1 then s n else (‖s n‖)⁻¹ • s n
      have heq : toWeakSpace ℝ H '' Metric.closedBall (0 : H) r =
          ⋂ n : ℕ, {x : WeakSpace ℝ H | ⟪u n, (toWeakSpace ℝ H).symm x⟫_ℝ ≤ r} := by
        ext x
        simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_iInter,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy, rfl⟩ n
          exact (norm_le_iff_forall_inner_unit_le hs hr y).mp hy n
        · intro hx
          refine ⟨(toWeakSpace ℝ H).symm x, ?_, (toWeakSpace ℝ H).apply_symm_apply x⟩
          exact (norm_le_iff_forall_inner_unit_le hs hr ((toWeakSpace ℝ H).symm x)).mpr hx
      rw [heq]
      refine isClosed_iInter fun n ↦ ?_
      exact isClosed_le (WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (u n)))
        continuous_const
    · have hempty : Metric.closedBall (0 : H) r = ∅ := by
        ext y
        simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_empty_iff_false, iff_false]
        linarith [norm_nonneg y]
      rw [hempty, Set.image_empty]
      exact isClosed_empty
  have hshift : toWeakSpace ℝ H '' Metric.closedBall c r =
      (fun x : WeakSpace ℝ H ↦ x - toWeakSpace ℝ H c) ⁻¹'
        (toWeakSpace ℝ H '' Metric.closedBall (0 : H) r) := by
    ext x
    simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [dist_eq_norm] at hy
      refine ⟨y - c, ?_, ?_⟩
      · simpa [dist_zero_right] using hy
      · simp
    · rintro ⟨y, hy, hyx⟩
      rw [dist_zero_right] at hy
      refine ⟨y + c, ?_, ?_⟩
      · simpa [dist_eq_norm] using hy
      · have heq := congrArg (· + toWeakSpace ℝ H c) hyx
        simpa [sub_add_cancel] using heq
  rw [hshift]
  exact hzero.preimage (continuous_id.sub continuous_const)

private lemma isOpen_eq_biUnion_closedBall_of_separable {H : Type*} [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] {U : Set H} (hU : IsOpen U) :
    ∃ s : ℕ → H, ∃ I : Set (ℕ × ℕ),
      U = ⋃ p ∈ I, Metric.closedBall (s p.1) (1 / ((p.2 : ℝ) + 1)) := by
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq H
  let I : Set (ℕ × ℕ) := {p : ℕ × ℕ | Metric.closedBall (s p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
  refine ⟨s, I, Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun p hp ↦ hp)⟩
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr_pos)
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hs x δ hδ_pos
  have hn' : dist (s n) x < δ := by rwa [dist_comm]
  have hball_sub : Metric.closedBall (s n) δ ⊆ U := by
    intro y hy
    refine hr_sub ?_
    rw [Metric.mem_ball]
    calc
      dist y x ≤ dist y (s n) + dist (s n) x := dist_triangle y (s n) x
      _ < δ + δ := add_lt_add_of_le_of_lt hy hn'
      _ < r / 2 + r / 2 := add_lt_add hk hk
      _ = r := add_halves r
  exact Set.mem_iUnion₂.mpr ⟨(n, k), hball_sub, Metric.mem_closedBall.mpr hn.le⟩

/-- On a separable real inner product space `H`, the norm Borel `σ`-algebra equals the comap of
the weak Borel `σ`-algebra along `toWeakSpace ℝ H`. -/
theorem borel_eq_comap_toWeakSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] :
    @borel H _ = MeasurableSpace.comap (toWeakSpace ℝ H) (@borel (WeakSpace ℝ H) _) := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) ↦ ?_
    obtain ⟨s, I, rfl⟩ := isOpen_eq_biUnion_closedBall_of_separable hU
    refine ⟨toWeakSpace ℝ H '' ⋃ p ∈ I, Metric.closedBall (s p.1) (1 / ((p.2 : ℝ) + 1)), ?_, ?_⟩
    · rw [Set.image_iUnion₂]
      let _ : MeasurableSpace (WeakSpace ℝ H) := borel (WeakSpace ℝ H)
      have _ : BorelSpace (WeakSpace ℝ H) := ⟨rfl⟩
      refine MeasurableSet.biUnion (Set.to_countable I) fun p _ ↦ ?_
      exact (isClosed_toWeakSpace_closedBall H (s p.1) (1 / ((p.2 : ℝ) + 1))).measurableSet
    · exact Set.preimage_image_eq _ (toWeakSpace ℝ H).injective
  · have hmeas : @Measurable H (WeakSpace ℝ H) (@borel H _) (@borel (WeakSpace ℝ H) _)
        (toWeakSpace ℝ H) := by
      let _ : MeasurableSpace H := borel H
      have _ : BorelSpace H := ⟨rfl⟩
      let _ : MeasurableSpace (WeakSpace ℝ H) := borel (WeakSpace ℝ H)
      have _ : BorelSpace (WeakSpace ℝ H) := ⟨rfl⟩
      exact (toWeakSpaceCLM ℝ H).continuous.measurable
    exact hmeas.comap_le

/-- On a separable real inner product space `H`, the weak Borel `σ`-algebra equals the pushforward
of the norm Borel `σ`-algebra along `toWeakSpace ℝ H` (`B_{τ_w} = B_{‖·‖}`,
cf. `[ItNi68, Prop. 2.1]`). -/
theorem borel_weakSpace_eq_map (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] :
    @borel (WeakSpace ℝ H) _ = MeasurableSpace.map (toWeakSpace ℝ H) (@borel H _) := by
  rw [borel_eq_comap_toWeakSpace H]
  ext s
  constructor
  · intro hs
    exact ⟨s, hs, rfl⟩
  · rintro ⟨t, ht, hpre⟩
    have hts : t = s := by
      ext y
      obtain ⟨x, rfl⟩ := (toWeakSpace ℝ H).surjective y
      exact Set.ext_iff.mp hpre x
    rwa [← hts]

/-- Measurability of `(toWeakSpace ℝ H).symm : WeakSpace ℝ H → H` for the Borel `σ`-algebras on a
separable real inner product space `H`. -/
theorem measurable_toWeakSpace_symm (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [mH : MeasurableSpace H] [hbH : BorelSpace H]
    [mW : MeasurableSpace (WeakSpace ℝ H)] [hbW : BorelSpace (WeakSpace ℝ H)] :
    Measurable ((toWeakSpace ℝ H).symm : WeakSpace ℝ H → H) := by
  intro s hs
  rw [hbH.measurable_eq, borel_eq_comap_toWeakSpace H] at hs
  obtain ⟨t, ht, hpre⟩ := hs
  rw [hbW.measurable_eq]
  have hpre_eq : (toWeakSpace ℝ H).symm ⁻¹' s = t := by
    ext x
    rw [Set.mem_preimage, ← hpre, Set.mem_preimage, (toWeakSpace ℝ H).apply_symm_apply]
  rwa [hpre_eq]

/-- A subset `s` of a separable real inner product space `H` is norm-Borel if and only if its
image in `WeakSpace ℝ H` is weakly Borel (`B_{τ_w} = B_{‖·‖}`). -/
theorem measurableSet_weakSpace_borel_iff (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [mH : MeasurableSpace H] [hbH : BorelSpace H]
    [mW : MeasurableSpace (WeakSpace ℝ H)] [hbW : BorelSpace (WeakSpace ℝ H)] (s : Set H) :
    MeasurableSet (toWeakSpace ℝ H '' s) ↔ MeasurableSet s := by
  constructor
  · intro hs
    have hpre : MeasurableSet (toWeakSpace ℝ H ⁻¹' (toWeakSpace ℝ H '' s)) :=
      (toWeakSpaceCLM ℝ H).continuous.measurable hs
    rwa [Set.preimage_image_eq s (toWeakSpace ℝ H).injective] at hpre
  · intro hs
    have hpre := measurable_toWeakSpace_symm H hs
    rwa [show (toWeakSpace ℝ H).symm ⁻¹' s = toWeakSpace ℝ H '' s from
      (toWeakSpace ℝ H).toEquiv.image_eq_preimage_symm s |>.symm] at hpre

/-- Preimage form of `measurableSet_weakSpace_borel_iff`. -/
theorem measurableSet_toWeakSpace_preimage_iff (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [mH : MeasurableSpace H] [hbH : BorelSpace H]
    [mW : MeasurableSpace (WeakSpace ℝ H)] [hbW : BorelSpace (WeakSpace ℝ H)]
    (t : Set (WeakSpace ℝ H)) :
    MeasurableSet (toWeakSpace ℝ H ⁻¹' t) ↔ MeasurableSet t := by
  have heq : toWeakSpace ℝ H '' (toWeakSpace ℝ H ⁻¹' t) = t :=
    (toWeakSpace ℝ H).surjective.image_preimage t
  rw [← measurableSet_weakSpace_borel_iff H, heq]

/-- Borel measurable equivalence `H ≃ᵐ WeakSpace ℝ H` on a separable real inner product space
`H`. -/
def toWeakSpaceBorelEquiv (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (WeakSpace ℝ H)] [BorelSpace (WeakSpace ℝ H)] :
    H ≃ᵐ WeakSpace ℝ H where
  toEquiv := (toWeakSpace ℝ H).toEquiv
  measurable_toFun := (toWeakSpaceCLM ℝ H).continuous.measurable
  measurable_invFun := measurable_toWeakSpace_symm H

/-- Defining equivalence characterization of `toWeakSpaceBorelEquiv`. -/
theorem toWeakSpaceBorelEquiv_toEquiv (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (WeakSpace ℝ H)] [BorelSpace (WeakSpace ℝ H)] :
    (toWeakSpaceBorelEquiv H).toEquiv = (toWeakSpace ℝ H).toEquiv := by
  unfold toWeakSpaceBorelEquiv
  rfl

/-- Forward application formula for `toWeakSpaceBorelEquiv`. -/
@[simp]
theorem toWeakSpaceBorelEquiv_apply (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (WeakSpace ℝ H)] [BorelSpace (WeakSpace ℝ H)] (x : H) :
    toWeakSpaceBorelEquiv H x = toWeakSpace ℝ H x := by
  unfold toWeakSpaceBorelEquiv
  rfl

/-- Inverse application formula for `toWeakSpaceBorelEquiv`. -/
@[simp]
theorem toWeakSpaceBorelEquiv_symm_apply (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (WeakSpace ℝ H)] [BorelSpace (WeakSpace ℝ H)] (x : WeakSpace ℝ H) :
    (toWeakSpaceBorelEquiv H).symm x = (toWeakSpace ℝ H).symm x := by
  unfold toWeakSpaceBorelEquiv
  rfl

/-! ### Weak compactness and uniform `τ_w`-tightness (`\ref{ExHilb}`, eq. L463–464) -/

/-- In a real Hilbert space `H`, every norm-closed ball has weakly compact image in
`WeakSpace ℝ H` (via uniform convexity and Milman–Pettis). -/
theorem isCompact_toWeakSpace_closedBall (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : H) (r : ℝ) :
    IsCompact (toWeakSpace ℝ H '' Metric.closedBall c r) :=
  TauCeti.isCompact_toWeakSpace_closedBall
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace c r

/-- Every weakly compact subset `K` of `WeakSpace ℝ H` is contained in the image of a closed ball
of finite nonnegative radius. -/
theorem exists_closedBall_superset_of_isCompact_weakSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set (WeakSpace ℝ H)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ toWeakSpace ℝ H '' Metric.closedBall (0 : H) R := by
  obtain ⟨C, hC⟩ := hK.isBounded_toWeakSpace_preimage.subset_closedBall 0
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro x hx
  refine ⟨(toWeakSpace ℝ H).symm x, ?_, (toWeakSpace ℝ H).apply_symm_apply x⟩
  exact Metric.closedBall_subset_closedBall (le_max_left C 0) (hC hx)

/-- In a real Hilbert space `H`, a set `K : Set (WeakSpace ℝ H)` is weakly compact if and only if
it is weakly closed and norm-bounded. -/
theorem isCompact_weakSpace_iff_isClosed_and_isBounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set (WeakSpace ℝ H)} :
    IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded (toWeakSpace ℝ H ⁻¹' K) := by
  have _ : T2Space (WeakSpace ℝ H) := t2Space_weakSpace H
  constructor
  · intro hK
    exact ⟨hK.isClosed, hK.isBounded_toWeakSpace_preimage⟩
  · rintro ⟨hK_closed, hK_bdd⟩
    obtain ⟨C, hC⟩ := hK_bdd.subset_closedBall 0
    have hK_sub : K ⊆ toWeakSpace ℝ H '' Metric.closedBall (0 : H) C := by
      intro x hx
      exact ⟨(toWeakSpace ℝ H).symm x, hC hx, (toWeakSpace ℝ H).apply_symm_apply x⟩
    exact (isCompact_toWeakSpace_closedBall H 0 C).of_isClosed_subset hK_closed hK_sub

/-- **Uniform `τ_w`-tightness criterion (`\ref{ExHilb}` eq. L464)**: a family `{μ_i}_{i ∈ ι}` of
Borel measures on `WeakSpace ℝ H` (for a real Hilbert space `H`) is uniformly `τ_w`-tight if and
only if `⨆ i, μ i { x | R < ‖(toWeakSpace ℝ H).symm x‖ } → 0` as `R → ∞`. -/
theorem weakSpace_isTightMeasureSet_range_iff_norm_tail (H : Type*) {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace (WeakSpace ℝ H)]
    (μ : ι → MeasureTheory.Measure (WeakSpace ℝ H)) :
    IsTightMeasureSet (Set.range μ) ↔
      Tendsto (fun R : ℝ ↦ ⨆ i : ι, μ i {x : WeakSpace ℝ H | R < ‖(toWeakSpace ℝ H).symm x‖})
        atTop (𝓝 0) := by
  constructor
  · intro htight
    rw [ENNReal.tendsto_nhds ENNReal.zero_ne_top]
    intro ε hε
    obtain ⟨K, hKc, hKμ⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) ε hε
    obtain ⟨R₀, -, hKR₀⟩ := exists_closedBall_superset_of_isCompact_weakSpace hKc
    refine Filter.eventually_atTop.mpr ⟨R₀, fun R hR ↦ ⟨by simp, ?_⟩⟩
    rw [zero_add]
    refine iSup_le fun i ↦ ?_
    have hsub : {x : WeakSpace ℝ H | R < ‖(toWeakSpace ℝ H).symm x‖} ⊆ Kᶜ := by
      intro x hx hxK
      have hx_ball := hKR₀ hxK
      rcases hx_ball with ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hx' : R < ‖y‖ := by simpa using hx
      linarith
    exact (MeasureTheory.measure_mono hsub).trans (hKμ (μ i) ⟨i, rfl⟩)
  · intro hlim
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hmem : ∀ᶠ R : ℝ in atTop,
        (⨆ i : ι, μ i {x : WeakSpace ℝ H | R < ‖(toWeakSpace ℝ H).symm x‖}) ∈
          Icc (0 - ε) (0 + ε) :=
      (ENNReal.tendsto_nhds ENNReal.zero_ne_top).mp hlim ε hε
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hmem
    let R : ℝ := max R₀ 0
    have hR : R₀ ≤ R := le_max_left R₀ 0
    refine ⟨toWeakSpace ℝ H '' Metric.closedBall (0 : H) R,
      isCompact_toWeakSpace_closedBall H 0 R, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hcompl : (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)ᶜ =
        {x : WeakSpace ℝ H | R < ‖(toWeakSpace ℝ H).symm x‖} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
        Set.mem_ofPred_eq]
      constructor
      · intro hx
        by_contra! hle
        exact hx ⟨(toWeakSpace ℝ H).symm x, hle, (toWeakSpace ℝ H).apply_symm_apply x⟩
      · rintro hx ⟨y, hy, rfl⟩
        have hx' : R < ‖y‖ := by simpa using hx
        linarith
    rw [hcompl]
    have hbound := (hR₀ R hR).2
    rw [zero_add] at hbound
    exact (le_iSup (fun j ↦ μ j {x : WeakSpace ℝ H | R < ‖(toWeakSpace ℝ H).symm x‖}) i).trans
      hbound

/-- Sequential (`n : ℕ`) form of `weakSpace_isTightMeasureSet_range_iff_norm_tail`, matching
`\lim_{n → ∞} \sup_i \mu_i(\{x : \|x\| > n\}) = 0` in `\ref{ExHilb}` (eq. L464). -/
theorem weakSpace_isTightMeasureSet_range_iff_nat_norm_tail (H : Type*) {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace (WeakSpace ℝ H)]
    (μ : ι → MeasureTheory.Measure (WeakSpace ℝ H)) :
    IsTightMeasureSet (Set.range μ) ↔
      Tendsto
        (fun n : ℕ ↦ ⨆ i : ι, μ i {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖})
        atTop (𝓝 0) := by
  constructor
  · intro htight
    have hreal := (weakSpace_isTightMeasureSet_range_iff_norm_tail H μ).mp htight
    exact hreal.comp tendsto_natCast_atTop_atTop
  · intro hlim
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hmem : ∀ᶠ n : ℕ in atTop,
        (⨆ i : ι, μ i {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖}) ∈
          Icc (0 - ε) (0 + ε) :=
      (ENNReal.tendsto_nhds ENNReal.zero_ne_top).mp hlim ε hε
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hmem
    refine ⟨toWeakSpace ℝ H '' Metric.closedBall (0 : H) (n : ℝ),
      isCompact_toWeakSpace_closedBall H 0 (n : ℝ), ?_⟩
    rintro _ ⟨i, rfl⟩
    have hcompl : (toWeakSpace ℝ H '' Metric.closedBall (0 : H) (n : ℝ))ᶜ =
        {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
        Set.mem_ofPred_eq]
      constructor
      · intro hx
        by_contra! hle
        exact hx ⟨(toWeakSpace ℝ H).symm x, hle, (toWeakSpace ℝ H).apply_symm_apply x⟩
      · rintro hx ⟨y, hy, rfl⟩
        have hx' : (n : ℝ) < ‖y‖ := by simpa using hx
        linarith
    rw [hcompl]
    have hbound := (hn n le_rfl).2
    rw [zero_add] at hbound
    exact (le_iSup (fun j ↦ μ j {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖})
      i).trans hbound

/-- Real-valued probability form of `weakSpace_isTightMeasureSet_range_iff_nat_norm_tail`
matching `\lim_{n → ∞} \sup_i \mu_i(\{x : \|x\| > n\}) = 0`. -/
theorem weakSpace_isTightMeasureSet_range_iff_real_nat_norm_tail (H : Type*) {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace (WeakSpace ℝ H)]
    (μ : ι → MeasureTheory.Measure (WeakSpace ℝ H))
    (hprob : ∀ i, MeasureTheory.IsProbabilityMeasure (μ i)) :
    IsTightMeasureSet (Set.range μ) ↔
      Tendsto
        (fun n : ℕ ↦
          ⨆ i : ι, (μ i).real {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖})
        atTop (𝓝 0) := by
  have hle1 : ∀ (n : ℕ) (i : ι),
      μ i {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖} ≤ 1 := fun n i ↦ by
    have _ := hprob i
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq MeasureTheory.measure_univ
  have hreal_eq : ∀ n : ℕ,
      (⨆ i : ι, (μ i).real {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖}) =
        (⨆ i : ι, μ i {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖}).toReal := by
    intro n
    rcases isEmpty_or_nonempty ι with _ | _
    · simp
    · have hne : ∀ i : ι,
          μ i {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖} ≠ ⊤ := fun i ↦
        ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 n i)
      exact (ENNReal.toReal_iSup hne).symm
  rw [weakSpace_isTightMeasureSet_range_iff_nat_norm_tail H μ]
  simp_rw [hreal_eq]
  constructor
  · intro hlim
    change Tendsto
      (ENNReal.toReal ∘
        fun n : ℕ ↦ ⨆ i : ι, μ i {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖})
      atTop (𝓝 (0 : ℝ≥0∞).toReal)
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  · intro hlim
    have hof : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal
          (⨆ i : ι, μ i {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖}).toReal)
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun n ↦ ?_
    have hsup_le :
        (⨆ i : ι, μ i {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖}) ≤ 1 :=
      iSup_le (hle1 n)
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hsup_le)

/-! ### Individual vs. uniform `‖·‖`-strict continuity (`\ref{ExHilb}` lines 454–461) -/

/-- Every function `u : H → ℝ` vanishing at infinity in the norm topology also vanishes at
infinity in the weak topology `WeakSpace ℝ H` (`V_∞(‖·‖) ⊆ V_∞(τ_w)`). -/
theorem vanishesAtInfinity_comp_toWeakSpace_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : H → ℝ} (hu : VanishesAtInfinity u) :
    VanishesAtInfinity (fun w : WeakSpace ℝ H ↦ u ((toWeakSpace ℝ H).symm w)) := by
  rw [vanishesAtInfinity_iff]
  refine ⟨fun w ↦ hu.nonneg _, ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hu.bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hM ⟨(toWeakSpace ℝ H).symm w, rfl⟩
  · have heq : {w : WeakSpace ℝ H | ε ≤ u ((toWeakSpace ℝ H).symm w)} =
        toWeakSpace ℝ H '' {x : H | ε ≤ u x} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hw
        exact ⟨(toWeakSpace ℝ H).symm w, hw, (toWeakSpace ℝ H).apply_symm_apply w⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [heq]
    exact (hu.isCompact_superlevel hε).image (toWeakSpaceCLM ℝ H).continuous

/-- **Individual `‖·‖`-strict continuity on separable Hilbert space (`\ref{ExHilb}`
lines 454–458)**: every strictly `τ_w`-continuous normalized positive linear functional `Λ` on
`WeakSpace ℝ H →ᵇ ℝ` is represented by a norm-tight Borel probability measure `μ` on `H`, and
therefore extends to a strictly `‖·‖`-continuous functional on `H →ᵇ ℝ` witnessed by some
`u ∈ V_∞(‖·‖) ⊆ V_∞(τ_w)`. -/
theorem individual_norm_tight_of_weak_strictContinuous (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (WeakSpace ℝ H)] [BorelSpace (WeakSpace ℝ H)]
    (Λ : (WeakSpace ℝ H →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1)
    (hcont : IsStrictlyContinuous (fun f ↦ Λ f)) :
    ∃ (μ : MeasureTheory.Measure H) (u : H → ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      IsTightMeasureSet {μ} ∧
      VanishesAtInfinity u ∧
      (∀ f : WeakSpace ℝ H →ᵇ ℝ, Λ f = ∫ x, f (toWeakSpace ℝ H x) ∂μ) ∧
      (∀ g : H →ᵇ ℝ, |∫ x, g x ∂μ| ≤ strictSupNorm u g) := by
  have hsub : IsSubmetricSpace (WeakSpace ℝ H) := isSubmetricSpace_weakSpace_of_separable H
  obtain ⟨μ_w, hprob_w, -, hrep_w⟩ :=
    exists_tauTight_measure_of_strictlyContinuous hsub Λ h1 hcont
  let e := toWeakSpaceBorelEquiv H
  let μ : MeasureTheory.Measure H := μ_w.map e.symm
  have hprob_norm : MeasureTheory.IsProbabilityMeasure μ :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff
      e.symm.measurable.aemeasurable).mpr hprob_w
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have htight_norm : IsTightMeasureSet {μ} := MeasureTheory.isTightMeasureSet_singleton
  obtain ⟨u, hu_van, hu_bound⟩ :=
    (isStrictlyContinuous_iff _).mp (strictlyContinuous_of_tauTight μ hprob_norm htight_norm)
  refine ⟨μ, u, hprob_norm, htight_norm, hu_van, fun f ↦ ?_, hu_bound⟩
  rw [hrep_w f]
  have hmap_int : ∫ x, f (toWeakSpace ℝ H x) ∂μ =
      ∫ y, f (toWeakSpace ℝ H (e.symm y)) ∂μ_w := by
    refine MeasureTheory.integral_map e.symm.measurable.aemeasurable ?_
    exact (f.continuous.comp (toWeakSpaceCLM ℝ H).continuous).aestronglyMeasurable
  rw [hmap_int]
  simp [e]

/-- The standard unit basis vector evaluation functionals on `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`,
`Λ_n(f) = f(toWeakSpace ℝ E (lp.single 2 n 1))`, representing integration against
`δ_{toWeakSpace e_n}`. -/
def unitBasisEvalFunctional (n : ℕ) :
    (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ f (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun _ hf ↦ hf _

/-- Defining evaluation formula for `unitBasisEvalFunctional`. -/
@[simp]
theorem unitBasisEvalFunctional_apply (n : ℕ)
    (f : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ) :
    unitBasisEvalFunctional n f =
      f (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ))) := by
  unfold unitBasisEvalFunctional
  rfl

/-- Unapplied function-valued characterization of `unitBasisEvalFunctional`. -/
theorem unitBasisEvalFunctional_def (n : ℕ) :
    (unitBasisEvalFunctional n : (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ) → ℝ) =
      fun f ↦ f (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ))) := by
  unfold unitBasisEvalFunctional
  rfl

/-- Each `unitBasisEvalFunctional n` is normalized (`Λ_n 1 = 1`). -/
theorem unitBasisEvalFunctional_one (n : ℕ) : unitBasisEvalFunctional n 1 = 1 := by
  unfold unitBasisEvalFunctional
  rfl

/-- The family of Dirac measures on the standard orthonormal basis vectors of `ℓ²(ℕ)` is uniformly
`τ_w`-tight, and `unitBasisEvalFunctional` is strictly `τ_w`-equicontinuous. -/
theorem strictlyEquicontinuous_dirac_basis_weakSpace :
    @IsTightMeasureSet (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _) _
      (Set.range (fun n : ℕ ↦
        @MeasureTheory.Measure.dirac (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _)
          (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ))))) ∧
      IsStrictlyEquicontinuous
        (fun n (f : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ) ↦ unitBasisEvalFunctional n f) := by
  let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
  have _ : BorelSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := ⟨rfl⟩
  have _ : T2Space (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    t2Space_weakSpace (lp (fun _ : ℕ ↦ ℝ) 2)
  let μ : ℕ → MeasureTheory.Measure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := fun n ↦
    MeasureTheory.Measure.dirac (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ)))
  have htight : IsTightMeasureSet (Set.range μ) := by
    rw [isTightMeasureSet_range_iff_ofReal]
    intro ε _
    refine ⟨toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ''
        Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      isCompact_toWeakSpace_closedBall (lp (fun _ : ℕ ↦ ℝ) 2) 0 1, fun n ↦ ?_⟩
    have hmem : toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ)) ∈
        toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ''
          Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
      refine ⟨lp.single 2 n (1 : ℝ), ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]
      norm_num
    have hmeas : MeasurableSet (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ''
        Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
      (isCompact_toWeakSpace_closedBall (lp (fun _ : ℕ ↦ ℝ) 2) 0 1).isClosed.measurableSet
    rw [MeasureTheory.Measure.dirac_apply' _ hmeas.compl]
    simp [hmem]
  have heq := strictlyEquicontinuous_of_uniformly_tauTight μ
    (fun _ ↦ MeasureTheory.Measure.dirac.isProbabilityMeasure) htight
  refine ⟨htight, ?_⟩
  have hfun : (fun n (f : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ) ↦ ∫ x, f x ∂(μ n)) =
      fun n (f : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ) ↦ unitBasisEvalFunctional n f := by
    ext n f
    rw [MeasureTheory.integral_dirac' _ _ f.continuous.stronglyMeasurable,
      unitBasisEvalFunctional_apply]
  rwa [← hfun]

/-- **Failure of uniform `‖·‖`-strict continuity (`\ref{ExHilb}` lines 459–461)**:
although `unitBasisEvalFunctional` is strictly `τ_w`-equicontinuous on `WeakSpace ℝ ℓ²(ℕ) →ᵇ ℝ`,
no single function `u ∈ V_∞(‖·‖)` can dominate `|unitBasisEvalFunctional n f|` uniformly in `n`
over all `f ∈ CB(ℓ²(ℕ), τ_w)`. -/
theorem not_uniform_norm_strictContinuous_of_weak_equicontinuous :
    ¬ ∃ u : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ,
      VanishesAtInfinity u ∧
      ∀ (n : ℕ) (f : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ),
        |unitBasisEvalFunctional n f| ≤
          strictSupNorm (fun w ↦ u ((toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm w)) f := by
  classical
  rintro ⟨u, hu_van, hbound⟩
  let K : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | (1 / 2 : ℝ) ≤ u x}
  have hK_comp : IsCompact K := hu_van.isCompact_superlevel (by norm_num)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hK_comp.totallyBounded (1 / 4 : ℝ) (by norm_num)
  have hcoord_zero : ∀ y ∈ t, ∃ N_y : ℕ, ∀ n ≥ N_y, |y n| < 1 / 4 := by
    intro y _
    have hsum : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp y).summable (by norm_num)
    have hsq_tendsto : Tendsto (fun n : ℕ ↦ (y n) ^ 2) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs, sq_abs] using hsum.tendsto_atTop_zero
    have hlt := hsq_tendsto (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 4 : ℝ) ^ 2))
    obtain ⟨N_y, hNy⟩ := Filter.eventually_atTop.mp hlt
    refine ⟨N_y, fun n hn ↦ ?_⟩
    have hsq : |y n| ^ 2 < (1 / 4 : ℝ) ^ 2 := by simpa [sq_abs] using hNy n hn
    nlinarith [abs_nonneg (y n)]
  choose N_fun hN_fun using hcoord_zero
  let N : ℕ := ht_fin.toFinset.sup (fun y ↦ if hy : y ∈ t then N_fun y hy else 0)
  let eN : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 N (1 : ℝ)
  have hinner_small : ∀ x ∈ K, |⟪eN, x⟫_ℝ| < 1 / 2 := by
    intro x hx
    obtain ⟨y, hy_t, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    rw [Metric.mem_ball, dist_eq_norm] at hx_ball
    have hy_mem : y ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hy_t
    have hN_ge : N_fun y hy_t ≤ N := by
      have hle := Finset.le_sup (f := fun z ↦ if hz : z ∈ t then N_fun z hz else 0) hy_mem
      simpa [hy_t] using hle
    have hyN : |y N| < 1 / 4 := hN_fun y hy_t N hN_ge
    have hxyN : |x N - y N| < 1 / 4 := by
      have h1 : ‖(x - y) N‖ ≤ ‖x - y‖ := lp.norm_apply_le_norm (by norm_num) (x - y) N
      simpa [Real.norm_eq_abs] using h1.trans_lt hx_ball
    have hinner_eq : ⟪eN, x⟫_ℝ = x N := by
      dsimp [eN]
      rw [lp.inner_single_left]
      simp
    rw [hinner_eq]
    calc
      |x N| = |(x N - y N) + y N| := by ring_nf
      _ ≤ |x N - y N| + |y N| := abs_add_le _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hxyN hyN
      _ = 1 / 2 := by norm_num
  let gFun : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) → ℝ := fun w ↦
    max (0 : ℝ) (min (1 : ℝ) (2 * ⟪eN, (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm w⟫_ℝ - 1))
  have hg_cont : Continuous gFun := by
    have hlin : Continuous (fun w : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
        ⟪eN, (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm w⟫_ℝ) :=
      WeakBilin.eval_continuous (topDualPairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).flip (innerSL ℝ eN)
    exact continuous_const.max
      (continuous_const.min ((continuous_const.mul hlin).sub continuous_const))
  let f : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨gFun, hg_cont⟩ 1 fun w₁ w₂ ↦ by
      rw [Real.dist_eq]
      change |gFun w₁ - gFun w₂| ≤ 1
      have h1 : 0 ≤ gFun w₁ ∧ gFun w₁ ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have h2 : 0 ≤ gFun w₂ ∧ gFun w₂ ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hf_at_eN : f (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) eN) = 1 := by
    change max (0 : ℝ) (min (1 : ℝ) (2 * ⟪eN, eN⟫_ℝ - 1)) = 1
    dsimp [eN]
    rw [lp.inner_single_left]
    simp only [lp.single_apply, Pi.single_eq_same, inner_self_eq_norm_sq_to_K, norm_one,
      one_pow, RCLike.ofReal_one, mul_one]
    norm_num
  have hf_on_K : ∀ x ∈ K, f (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x) = 0 := fun x hx ↦ by
    change max (0 : ℝ) (min (1 : ℝ) (2 * ⟪eN, x⟫_ℝ - 1)) = 0
    have hlt := (abs_lt.mp (hinner_small x hx)).2
    have hle0 : min (1 : ℝ) (2 * ⟪eN, x⟫_ℝ - 1) ≤ 0 :=
      min_le_of_right_le (by linarith)
    exact max_eq_left hle0
  let v : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) → ℝ :=
    fun w ↦ u ((toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm w)
  have hsup_le : strictSupNorm v f ≤ 1 / 2 := by
    refine strictSupNorm_le f (by norm_num) fun w ↦ ?_
    let x : lp (fun _ : ℕ ↦ ℝ) 2 := (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm w
    by_cases hx : x ∈ K
    · have hfw : f w = 0 := by
        simpa [x] using hf_on_K x hx
      simp [hfw]
    · have hux_lt : u x < 1 / 2 := lt_of_not_ge hx
      have hux_nn : 0 ≤ u x := hu_van.nonneg x
      have hf01 : 0 ≤ f w ∧ f w ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hvw : v w = u x := rfl
      rw [hvw, abs_mul, abs_of_nonneg hf01.1, abs_of_nonneg hux_nn]
      exact (mul_le_mul hf01.2 hux_lt.le hux_nn zero_le_one).trans (by norm_num)
  have hcontra := hbound N f
  rw [unitBasisEvalFunctional_apply] at hcontra
  change |f (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) eN)| ≤ strictSupNorm v f at hcontra
  rw [hf_at_eN, abs_one] at hcontra
  linarith

/-! ### Fernique's counterexample (`[Fern67, Exemple 1.6.4]`, lines 608–613) -/

/-- Support points `toWeakSpace ℝ ℓ²(ℕ) (((n : ℝ) + 1) • e_k)` in Fernique's counterexample. -/
def ferniquePoint (n k : ℕ) : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (((n : ℝ) + 1) • lp.single 2 k (1 : ℝ))

/-- Defining formula for `ferniquePoint`. -/
theorem ferniquePoint_def (n k : ℕ) :
    ferniquePoint n k =
      toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (((n : ℝ) + 1) • lp.single 2 k (1 : ℝ)) := by
  unfold ferniquePoint
  rfl

/-- Inverse image of `ferniquePoint n k` under `toWeakSpace`. -/
@[simp]
theorem toWeakSpace_symm_ferniquePoint (n k : ℕ) :
    (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm (ferniquePoint n k) =
      ((n : ℝ) + 1) • lp.single 2 k (1 : ℝ) := by
  unfold ferniquePoint
  rfl

/-- Uniform Borel probability measures `ν_n` on `WeakSpace ℝ ℓ²(ℕ)` for Fernique's counterexample:
the average of Dirac masses at `(n + 1) • e_k` for `0 ≤ k < (n + 1)^3`. -/
def ferniqueMeasure (n : ℕ) :
    @MeasureTheory.Measure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _) :=
  let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
  (((n + 1) ^ 3 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ k ∈ Finset.range ((n + 1) ^ 3), MeasureTheory.Measure.dirac (ferniquePoint n k)

/-- Defining formula for `ferniqueMeasure`. -/
theorem ferniqueMeasure_def (n : ℕ) :
    ferniqueMeasure n =
      let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
      (((n + 1) ^ 3 : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ k ∈ Finset.range ((n + 1) ^ 3), MeasureTheory.Measure.dirac (ferniquePoint n k) := by
  unfold ferniqueMeasure
  rfl

private lemma finsetSum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → MeasureTheory.Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, add_apply, Finset.sum_insert hat, ih]

/-- Each `ferniqueMeasure n` is a Borel probability measure on `WeakSpace ℝ ℓ²(ℕ)`. -/
theorem isProbabilityMeasure_ferniqueMeasure (n : ℕ) :
    @MeasureTheory.IsProbabilityMeasure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _)
      (ferniqueMeasure n) := by
  let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
  refine ⟨?_⟩
  rw [ferniqueMeasure_def, smul_apply, smul_eq_mul, finsetSum_measure_apply]
  have hsum : ∑ k ∈ Finset.range ((n + 1) ^ 3),
      MeasureTheory.Measure.dirac (ferniquePoint n k) Set.univ = (((n + 1) ^ 3 : ℕ) : ℝ≥0∞) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hne0 : (((n + 1) ^ 3 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (pow_pos (Nat.succ_pos n) 3).ne'
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)

/-- `ferniqueMeasure n` packaged as a `MeasureTheory.ProbabilityMeasure` on
`WeakSpace ℝ ℓ²(ℕ)`. -/
def ferniqueProbMeasure (n : ℕ) :
    @MeasureTheory.ProbabilityMeasure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _) :=
  ⟨ferniqueMeasure n, isProbabilityMeasure_ferniqueMeasure n⟩

/-- Underlying measure of `ferniqueProbMeasure n`. -/
@[simp]
theorem ferniqueProbMeasure_toMeasure (n : ℕ) :
    ((ferniqueProbMeasure n :
      @MeasureTheory.ProbabilityMeasure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _)) :
      @MeasureTheory.Measure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _)) =
      ferniqueMeasure n := by
  unfold ferniqueProbMeasure
  rfl

/-- Integration formula against `ferniqueMeasure n` for bounded weakly continuous functions. -/
theorem integral_ferniqueMeasure (n : ℕ) (f : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ) :
    @MeasureTheory.integral (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ℝ _ _ (borel _)
      (ferniqueMeasure n) (fun x ↦ f x) =
      (((n : ℝ) + 1) ^ 3)⁻¹ * ∑ k ∈ Finset.range ((n + 1) ^ 3), f (ferniquePoint n k) := by
  let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
  have _ : BorelSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := ⟨rfl⟩
  rw [ferniqueMeasure_def, MeasureTheory.integral_smul_measure]
  have hint : ∀ k ∈ Finset.range ((n + 1) ^ 3),
      MeasureTheory.Integrable (fun x ↦ f x) (MeasureTheory.Measure.dirac (ferniquePoint n k)) :=
    fun k _ ↦ MeasureTheory.Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
  rw [MeasureTheory.integral_finsetSum_measure hint]
  simp_rw [MeasureTheory.integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- Every bounded weakly continuous function `f : WeakSpace ℝ ℓ²(ℕ) →ᵇ ℝ` satisfies
`∫ f d(ferniqueMeasure n) → f 0` as `n → ∞`. -/
theorem tendsto_integral_ferniqueMeasure (f : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →ᵇ ℝ) :
    Tendsto
      (fun n : ℕ ↦
        @MeasureTheory.integral (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ℝ _ _ (borel _)
          (ferniqueMeasure n) (fun x ↦ f x))
      atTop (𝓝 (f 0)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro η hη
  have hf_cont : ContinuousAt f 0 := f.continuous.continuousAt
  have hball : f ⁻¹' Metric.ball (f 0) (η / 2) ∈
      𝓝 (0 : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    hf_cont (Metric.ball_mem_nhds (f 0) (half_pos hη))
  obtain ⟨s, ε, hε_pos, hW_sub⟩ := (weakSpace_mem_nhds_zero_iff (lp (fun _ : ℕ ↦ ℝ) 2) _).mp hball
  let S_norm : ℝ := ∑ y ∈ s, ‖y‖ ^ 2
  have hS_nn : 0 ≤ S_norm := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let C : ℝ := 2 * ‖f‖ * S_norm / ε ^ 2
  have hC_nn : 0 ≤ C := by positivity
  obtain ⟨N, hN⟩ :=
    exists_nat_one_div_lt (div_pos (half_pos hη) (add_pos_of_nonneg_of_pos hC_nn zero_lt_one))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, integral_ferniqueMeasure]
  let m : ℕ := (n + 1) ^ 3
  have hm_cast : ((m : ℝ)) = ((n : ℝ) + 1) ^ 3 := by dsimp [m]; push_cast; ring
  have hcard : (((Finset.range m).card : ℝ)) = ((n : ℝ) + 1) ^ 3 := by
    rw [Finset.card_range, hm_cast]
  have hdiff : (((n : ℝ) + 1) ^ 3)⁻¹ * ∑ k ∈ Finset.range m, f (ferniquePoint n k) - f 0 =
      (((n : ℝ) + 1) ^ 3)⁻¹ * ∑ k ∈ Finset.range m, (f (ferniquePoint n k) - f 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hdiff]
  let P : ℕ → Prop := fun k ↦
    ∀ y ∈ s, |⟪y, ((n : ℝ) + 1) • lp.single 2 k (1 : ℝ)⟫_ℝ| < ε
  let bad : Finset ℕ := (Finset.range m).filter (fun k ↦ ¬ P k)
  have hbad_card : (bad.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * S_norm / ε ^ 2 := by
    let bad_y : lp (fun _ : ℕ ↦ ℝ) 2 → Finset ℕ := fun y ↦
      (Finset.range m).filter fun k ↦ ε ≤ ((n : ℝ) + 1) * |y k|
    have hbad_sub : bad ⊆ s.biUnion bad_y := by
      intro k hk
      rw [Finset.mem_filter] at hk
      dsimp only [P] at hk
      push Not at hk
      rcases hk.2 with ⟨y, hys, hyk⟩
      refine Finset.mem_biUnion.mpr ⟨y, hys, Finset.mem_filter.mpr ⟨hk.1, ?_⟩⟩
      rw [inner_smul_right, lp.inner_single_right] at hyk
      simp only [Real.inner_apply, mul_one, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hyk
      exact hyk
    have hbad_y_bound : ∀ y ∈ s, (bad_y y).card * (ε / ((n : ℝ) + 1)) ^ 2 ≤ ‖y‖ ^ 2 := by
      intro y _
      have hterm : ∀ k ∈ bad_y y, (ε / ((n : ℝ) + 1)) ^ 2 ≤ ‖y k‖ ^ 2 := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : ε / ((n : ℝ) + 1) ≤ |y k| := (div_le_iff₀' hn1).mpr hk'
        have hsq : (ε / ((n : ℝ) + 1)) ^ 2 ≤ |y k| ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hε_pos.le hn1.le) hle 2
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      calc
        ((bad_y y).card : ℝ) * (ε / ((n : ℝ) + 1)) ^ 2
          = ∑ _k ∈ bad_y y, (ε / ((n : ℝ) + 1)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ bad_y y, ‖y k‖ ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ‖y‖ ^ 2 := by
          simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y (bad_y y)
    have hbad_y_card : ∀ y ∈ s, ((bad_y y).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * ‖y‖ ^ 2 / ε ^ 2 := by
      intro y hys
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hden_pos : 0 < (ε / ((n : ℝ) + 1)) ^ 2 := pow_pos (div_pos hε_pos hn1) 2
      have hle := (le_div_iff₀ hden_pos).mpr (hbad_y_bound y hys)
      refine hle.trans_eq ?_
      field_simp [hε_pos.ne', hn1.ne']
    calc
      (bad.card : ℝ) ≤ ((s.biUnion bad_y).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hbad_sub
      _ ≤ ∑ y ∈ s, ((bad_y y).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ y ∈ s, ((n : ℝ) + 1) ^ 2 * ‖y‖ ^ 2 / ε ^ 2 := Finset.sum_le_sum hbad_y_card
      _ = ((n : ℝ) + 1) ^ 2 * S_norm / ε ^ 2 := by
        simp only [S_norm, Finset.mul_sum, Finset.sum_div]
  have hsum_abs :
      ∑ k ∈ Finset.range m, |f (ferniquePoint n k) - f 0| ≤
        ((n : ℝ) + 1) ^ 3 * (η / 2) + (bad.card : ℝ) * (2 * ‖f‖) := by
    have hpt : ∀ k ∈ Finset.range m,
        |f (ferniquePoint n k) - f 0| ≤ η / 2 + (if k ∈ bad then 2 * ‖f‖ else 0) := by
      intro k hk
      split_ifs with hk_bad
      · have hle : |f (ferniquePoint n k) - f 0| ≤ 2 * ‖f‖ := calc
          |f (ferniquePoint n k) - f 0| ≤ |f (ferniquePoint n k)| + |f 0| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ = 2 * ‖f‖ := by ring
        linarith [half_pos hη]
      · rw [add_zero]
        have hP : P k := by
          by_contra hnP
          exact hk_bad (Finset.mem_filter.mpr ⟨hk, hnP⟩)
        have hmemW : ferniquePoint n k ∈
            {x : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) |
              ∀ y ∈ s, |⟪y, (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm x⟫_ℝ| < ε} := by
          intro y hys
          rw [toWeakSpace_symm_ferniquePoint]
          exact hP y hys
        have hmem_ball := hW_sub hmemW
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hmem_ball
        exact hmem_ball.le
    have hbad_sum : ∑ k ∈ Finset.range m, (if k ∈ bad then 2 * ‖f‖ else 0) =
        (bad.card : ℝ) * (2 * ‖f‖) := by
      have hinter : (Finset.range m ∩ bad) = bad :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hinter, Finset.sum_const, nsmul_eq_mul]
    calc
      ∑ k ∈ Finset.range m, |f (ferniquePoint n k) - f 0|
        ≤ ∑ k ∈ Finset.range m, (η / 2 + (if k ∈ bad then 2 * ‖f‖ else 0)) :=
          Finset.sum_le_sum hpt
      _ = ∑ _k ∈ Finset.range m, (η / 2) +
            ∑ k ∈ Finset.range m, (if k ∈ bad then 2 * ‖f‖ else 0) :=
          Finset.sum_add_distrib
      _ = ((n : ℝ) + 1) ^ 3 * (η / 2) + (bad.card : ℝ) * (2 * ‖f‖) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, hbad_sum]
  have htotal : |(((n : ℝ) + 1) ^ 3)⁻¹ * ∑ k ∈ Finset.range m, (f (ferniquePoint n k) - f 0)| ≤
      η / 2 + C / ((n : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 3))]
    have h1 := (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans hsum_abs)
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3)))
    have hgood_part : (((n : ℝ) + 1) ^ 3)⁻¹ * (((n : ℝ) + 1) ^ 3 * (η / 2)) = η / 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hbad_part : (((n : ℝ) + 1) ^ 3)⁻¹ * ((bad.card : ℝ) * (2 * ‖f‖)) ≤
        C / ((n : ℝ) + 1) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc
        (((n : ℝ) + 1) ^ 3)⁻¹ * ((bad.card : ℝ) * (2 * ‖f‖))
          ≤ (((n : ℝ) + 1) ^ 3)⁻¹ * (((n : ℝ) + 1) ^ 2 * S_norm / ε ^ 2 * (2 * ‖f‖)) := by
            gcongr
        _ = C / ((n : ℝ) + 1) := by
          dsimp [C]
          field_simp [hn1.ne', hε_pos.ne']
    rw [mul_add, hgood_part] at h1
    exact h1.trans (add_le_add le_rfl hbad_part)
  have hC_tail : C / ((n : ℝ) + 1) < η / 2 := by
    have hN_le : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hn 1
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hN_le
    have h2 : 1 / ((N : ℝ) + 1) < (η / 2) / (C + 1) := hN
    calc
      C / ((n : ℝ) + 1) = C * (1 / ((n : ℝ) + 1)) := by ring
      _ ≤ (C + 1) * (1 / ((N : ℝ) + 1)) := by
        refine mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ < (C + 1) * ((η / 2) / (C + 1)) :=
        mul_lt_mul_of_pos_left h2 (add_pos_of_nonneg_of_pos hC_nn zero_lt_one)
      _ = η / 2 := mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos hC_nn zero_lt_one).ne'
  linarith

/-- Weak convergence `ν_n ⇒_{τ_w} δ_0` in `MeasureTheory.ProbabilityMeasure (WeakSpace ℝ ℓ²(ℕ))`
for Fernique's counterexample (`[Fern67, Exemple 1.6.4]`, line 608). -/
theorem tendsto_ferniqueProbMeasure_dirac_zero :
    let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
    have _ : BorelSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := ⟨rfl⟩
    Tendsto ferniqueProbMeasure atTop
      (𝓝 ((MeasureTheory.Measure.dirac
        (0 : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).toProbabilityMeasure)) := by
  let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
  have _ : BorelSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := ⟨rfl⟩
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simpa [MeasureTheory.integral_dirac' _ _ f.continuous.stronglyMeasurable] using
    tendsto_integral_ferniqueMeasure f

/-- For `n + 1 > R`, `ferniqueMeasure n` concentrates its entire unit mass on
`{ x : WeakSpace ℝ ℓ²(ℕ) | R < ‖(toWeakSpace ℝ ℓ²(ℕ)).symm x‖ }`. -/
theorem ferniqueMeasure_norm_gt_eq_one {R : ℝ} {n : ℕ} (hn : R < (n : ℝ) + 1) :
    ferniqueMeasure n
      {x : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) |
        R < ‖(toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm x‖} = 1 := by
  let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
  let S : Set (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    {x | R < ‖(toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm x‖}
  have hmem : ∀ k : ℕ, ferniquePoint n k ∈ S := fun k ↦ by
    dsimp [S]
    rw [toWeakSpace_symm_ferniquePoint, norm_smul,
      Real.norm_of_nonneg (by positivity), lp.norm_single (by norm_num)]
    simpa using hn
  rw [ferniqueMeasure_def, smul_apply, smul_eq_mul, finsetSum_measure_apply]
  have hdirac : ∀ k ∈ Finset.range ((n + 1) ^ 3),
      MeasureTheory.Measure.dirac (ferniquePoint n k) S = 1 := fun k _ ↦
    MeasureTheory.Measure.dirac_apply_of_mem (hmem k)
  rw [Finset.sum_congr rfl hdirac, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hne0 : (((n + 1) ^ 3 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (pow_pos (Nat.succ_pos n) 3).ne'
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)

/-- **Mass escape to infinity (`[Fern67, Exemple 1.6.4]`, lines 609–611)**: for every `R : ℝ`,
`ferniqueMeasure n { x | R < ‖(toWeakSpace ℝ ℓ²(ℕ)).symm x‖ } → 1` as `n → ∞`. -/
theorem tendsto_ferniqueMeasure_norm_gt (R : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ferniqueMeasure n
          {x : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) |
            R < ‖(toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm x‖})
      atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hn' : R < (n : ℝ) + 1 := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact ferniqueMeasure_norm_gt_eq_one hn'

/-- **No subsequence is uniformly `τ_w`-tight (`[Fern67, Exemple 1.6.4]`, line 612)**: for every
strictly increasing `φ : ℕ → ℕ`, the subsequence `{ferniqueMeasure (φ k)}` fails uniform
`τ_w`-tightness. -/
theorem not_isTightMeasureSet_subseq_ferniqueMeasure (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ @IsTightMeasureSet (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _) _
        (Set.range (fun k : ℕ ↦ ferniqueMeasure (φ k))) := by
  let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
  intro htight
  have hlim :=
    (weakSpace_isTightMeasureSet_range_iff_norm_tail _
      (fun k ↦ ferniqueMeasure (φ k))).mp htight
  have hconst : ∀ R : ℝ,
      (⨆ k : ℕ, ferniqueMeasure (φ k)
        {x : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) |
          R < ‖(toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm x‖}) = 1 := fun R ↦ by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · have _ := isProbabilityMeasure_ferniqueMeasure (φ k)
      exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq MeasureTheory.measure_univ
    · obtain ⟨k, hk⟩ := exists_nat_gt R
      have hk_le : k ≤ φ k := hφ.id_le k
      have hφk : R < (φ k : ℝ) + 1 := by
        have hk' : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk_le
        linarith
      rw [← ferniqueMeasure_norm_gt_eq_one hφk]
      exact le_iSup (fun j ↦ ferniqueMeasure (φ j)
        {x : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) |
          R < ‖(toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm x‖}) k
  simp_rw [hconst] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hlim)

/-- **Fernique's counterexample (`[Fern67, Exemple 1.6.4]`, lines 608–613)**: on the separable
Hilbert space `E := lp (fun _ : ℕ ↦ ℝ) 2` equipped with the weak topology `τ_w`, there exists a
sequence `ν : ℕ → ProbabilityMeasure (WeakSpace ℝ E)` such that `ν n ⇒_{τ_w} δ_0`, yet for every
`R : ℝ`, `(ν n)({ x | R < ‖x‖ }) → 1`, and consequently no subsequence of `ν` is uniformly
`τ_w`-tight. -/
theorem fernique_counterexample :
    let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
    have _ : BorelSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := ⟨rfl⟩
    ∃ ν : ℕ → MeasureTheory.ProbabilityMeasure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      Tendsto ν atTop
        (𝓝 ((MeasureTheory.Measure.dirac
          (0 : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).toProbabilityMeasure)) ∧
      (∀ R : ℝ, Tendsto
        (fun n : ℕ ↦
          (ν n : MeasureTheory.Measure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
            {x : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) |
              R < ‖(toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm x‖})
        atTop (𝓝 1)) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ IsTightMeasureSet (Set.range (fun k : ℕ ↦
          (ν (φ k) : MeasureTheory.Measure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))))) :=
  ⟨ferniqueProbMeasure, tendsto_ferniqueProbMeasure_dirac_zero,
    tendsto_ferniqueMeasure_norm_gt, not_isTightMeasureSet_subseq_ferniqueMeasure⟩

end

end

end Papers.arxiv_2610_35661
