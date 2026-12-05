module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala,
   "Universal approximation of continuous maps between topological vector spaces",
   arXiv:2609.07942 (v2), https://arxiv.org/abs/2609.07942v2. Original paper copyright (c) 2026
   Emanuele Zappala, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Topology.Compactness.Paracompact
public import Papers.arxiv_2609_07942.NeuralNetwork
public import Papers.arxiv_2609_07942.TVS

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Topology.PartitionOfUnity

/-!
# Universal Approximation in Locally Convex Topological Vector Spaces

Formalization of Section 3 of Emanuele Zappala, *Universal approximation of continuous maps
between topological vector spaces* (`arXiv:2609.07942v2`).

## Main declarations

* `Papers.arxiv_2609_07942.exists_seminorm_partition_of_unity_open`,
  `Papers.arxiv_2609_07942.exists_seminorm_partition_of_unity`,
  `Papers.arxiv_2609_07942.exists_seminorm_partition_of_unity_fin`: explicit seminorm-based
  partitions of unity on an open neighborhood $W \supseteq K$ of a compact subset $K$ of a
  locally convex real TVS, subordinate to a finite open cover (`lem:no_paracompact`).
* `Papers.arxiv_2609_07942.exists_uniformContinuousAddGroup_approx_locallyConvex_paracompact`,
  `Papers.arxiv_2609_07942.universal_approximation_uniformContinuous_locallyConvex_paracompact`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_paracompact_of_continuousOn`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_paracompact`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_paracompact_exists`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_paracompact_tanh`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_paracompact_relu`: Katětov
  uniform approximation reduction and universal approximation between paracompact Hausdorff
  locally convex real TVSs (`thm:Universal`), including the continuous-on-compact and
  canonical-coordinate forms and unconditional `Real.tanh` and `Real.relu` specializations.
* `Papers.arxiv_2609_07942.exists_uniformContinuousAddGroup_approx_locallyConvex`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_of_continuousOn`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_exists`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_tanh`,
  `Papers.arxiv_2609_07942.universal_approximation_locallyConvex_relu`: removal of
  paracompactness from both domain and codomain using seminorm partitions of unity
  (`thm:Universal_no-paracompact`), producing projections $P_X : X \to E_n$ continuous on an open
  neighborhood $W \supseteq K$.

## Source correspondence

* `arXiv:2609.07942v2` (`universal_tvs_v2.tex`), Section 3 (lines 206–291):
  - `thm:Universal`: Katětov uniform approximation on $K$ followed by finite-dimensional
    partition-of-unity projections $P_X : X \to E_n$, $P_Y : Y \to E_m$ and Pinkus Euclidean
    approximation.
  - `lem:no_paracompact`: seminorm-based partitions of unity on an open neighborhood of $K$.
  - `thm:Universal_no-paracompact`: universal approximation for locally convex real TVSs without
    paracompactness hypotheses (and with `[T2Space]` used in `_exists` for coordinate charts).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_07942

/-! ### 1. Seminorm Partitions of Unity on Neighborhoods of Compact Sets -/

private lemma continuousOn_sum_fin {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {W : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) W) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_fin {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuousOn_univ.mp (continuousOn_sum_fin s fun i hi ↦ (hf i hi).continuousOn)

section SeminormPartitions

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

private lemma exists_seminorm_partition_of_unity_open_aux
    {K : Set X} (hK : IsCompact K) {m : ℕ} (O : Fin m → Set X)
    (hO_open : ∀ i, IsOpen (O i)) (hOK : K ⊆ ⋃ i, O i) :
    ∃ (n : ℕ) (W : Set X) (η : Fin n → X → ℝ) (j : Fin n → Fin m),
      IsOpen W ∧ K ⊆ W ∧
      (∀ i, ContinuousOn (η i) W) ∧
      (∀ i x, η i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, ∑ i : Fin n, η i x ≤ 1) ∧
      (∀ x ∈ W, ∑ i : Fin n, η i x = 1) ∧
      (∀ i, tsupport (η i) ⊆ O (j i)) := by
  obtain ⟨ι, p, hp⟩ := (locallyConvexSpace_iff_exists_withSeminorms (X := X)).mp inferInstance
  have hj_ex : ∀ x : K, ∃ i : Fin m, x.1 ∈ O i := fun x ↦ mem_iUnion.mp (hOK x.2)
  choose j₀ hj₀ using hj_ex
  have hball_ex :
      ∀ x : K, ∃ (s : Finset ι) (ε : ℝ), 0 < ε ∧ (s.sup p).ball x.1 (2 * ε) ⊆ O (j₀ x) :=
    fun x ↦ exists_finset_seminorm_ball_subset hp (hO_open (j₀ x)) (hj₀ x)
  choose s ε hε hball_sub using hball_ex
  let q : K → Seminorm ℝ X := fun x ↦ (s x).sup p
  let B : K → Set X := fun x ↦ (q x).ball x.1 (ε x)
  have hq_cont : ∀ x : K, Continuous (q x) := fun x ↦ hp.continuous_finsetSup_seminorm (s x)
  have hB_open : ∀ x : K, IsOpen (B x) := fun x ↦ by
    have hset : B x = (fun y : X ↦ q x (x.1 - y)) ⁻¹' Iio (ε x) :=
      Set.ext fun _ ↦ mem_seminorm_ball_iff (q x)
    rw [hset]
    exact isOpen_Iio.preimage ((hq_cont x).comp (continuous_const.sub continuous_id))
  have hB_cover : K ⊆ ⋃ x : K, B x := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, by
    rw [mem_seminorm_ball_iff, sub_self, map_zero]; exact hε ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover B hB_open hB_cover
  let n : ℕ := t.card
  let c : Fin n → K := fun i ↦ ((Finset.equivFin t).symm i).1
  let W : Set X := ⋃ i : Fin n, B (c i)
  have hW_open : IsOpen W := isOpen_iUnion fun i ↦ hB_open (c i)
  have hKW : K ⊆ W := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion.mpr ⟨Finset.equivFin t ⟨x, hx⟩, by simpa [c] using hyx⟩
  let h : Fin n → X → ℝ := fun i y ↦ max 0 (ε (c i) - q (c i) (y - (c i).1))
  let H : X → ℝ := fun y ↦ ∑ i : Fin n, h i y
  let η : Fin n → X → ℝ := fun i y ↦ h i y / H y
  let j : Fin n → Fin m := fun i ↦ j₀ (c i)
  have hh_cont : ∀ i, Continuous (h i) := fun i ↦
    continuous_const.max
      (continuous_const.sub ((hq_cont (c i)).comp (continuous_id.sub continuous_const)))
  have hH_cont : Continuous H := continuous_sum_fin Finset.univ fun i _ ↦ hh_cont i
  have hh_nonneg : ∀ i y, 0 ≤ h i y := fun i y ↦ le_max_left _ _
  have hH_nonneg : ∀ y, 0 ≤ H y := fun y ↦ Finset.sum_nonneg fun i _ ↦ hh_nonneg i y
  have hH_pos : ∀ y ∈ W, 0 < H y := fun y hy ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rw [mem_seminorm_ball_iff, map_sub_rev] at hi
    exact (lt_max_of_lt_right (sub_pos.mpr hi)).trans_le
      (Finset.single_le_sum (fun k _ ↦ hh_nonneg k y) (Finset.mem_univ i))
  refine ⟨n, W, η, j, hW_open, hKW, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ (hh_cont i).continuousOn.div hH_cont.continuousOn fun y hy ↦ (hH_pos y hy).ne'
  · exact fun i y ↦ ⟨div_nonneg (hh_nonneg i y) (hH_nonneg y),
      div_le_one_of_le₀ (Finset.single_le_sum (fun k _ ↦ hh_nonneg k y) (Finset.mem_univ i))
        (hH_nonneg y)⟩
  · intro y; rw [← Finset.sum_div]; exact div_le_one_of_le₀ le_rfl (hH_nonneg y)
  · intro y hy; rw [← Finset.sum_div, div_self (hH_pos y hy).ne']
  · intro i
    let S : Set X := {y : X | q (c i) ((c i).1 - y) ≤ ε (c i)}
    have hS_closed : IsClosed S :=
      isClosed_le ((hq_cont (c i)).comp (continuous_const.sub continuous_id)) continuous_const
    have hsupp : Function.support (η i) ⊆ S := fun y hy ↦ by
      by_contra hyS
      rw [mem_ofPred_eq, not_le] at hyS
      have hzero : h i y = 0 := max_eq_left (sub_nonpos.mpr (by rw [map_sub_rev]; exact hyS.le))
      exact hy (by simp [η, hzero])
    refine (closure_minimal hsupp hS_closed).trans fun y hy ↦ hball_sub (c i) ?_
    rw [mem_seminorm_ball_iff]
    exact lt_of_le_of_lt hy (by linarith [hε (c i)])

/-- Explicit seminorm partition of unity on an open neighborhood `W` of a compact set `K` in a
locally convex real TVS, subordinate to a finite open cover `O : Fin m → Set X` of `K`. -/
theorem exists_seminorm_partition_of_unity_open
    {K : Set X} (hK : IsCompact K) {m : ℕ} (O : Fin m → Set X)
    (hO_open : ∀ i, IsOpen (O i)) (hOK : K ⊆ ⋃ i, O i) :
    ∃ (n : ℕ) (W : Set X) (η : Fin n → X → ℝ) (j : Fin n → Fin m),
      IsOpen W ∧ K ⊆ W ∧ (∀ i, ContinuousOn (η i) W) ∧ (∀ i x, η i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W, ∑ i : Fin n, η i x = 1) ∧ (∀ i, tsupport (η i) ⊆ O (j i)) := by
  obtain ⟨n, W, η, j, hW_open, hKW, hη_cont, hη_Icc, _, hη_sum, hη_sub⟩ :=
    exists_seminorm_partition_of_unity_open_aux hK O hO_open hOK
  exact ⟨n, W, η, j, hW_open, hKW, hη_cont, hη_Icc, hη_sum, hη_sub⟩

private lemma exists_open_cover_of_subtype {Z : Type*} [TopologicalSpace Z] {K : Set Z} {m : ℕ}
    (A : Fin m → Set K) (hA_open : ∀ i, IsOpen (A i)) (hA_cover : (⋃ i, A i) = univ) :
    ∃ O : Fin m → Set Z, (∀ i, IsOpen (O i)) ∧ (∀ i, (Subtype.val : K → Z) ⁻¹' O i = A i) ∧
      K ⊆ ⋃ i, O i := by
  choose O hO_open hO_eq using fun i : Fin m ↦ isOpen_induced_iff.mp (hA_open i)
  refine ⟨O, hO_open, hO_eq, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hA_cover ▸ mem_univ (⟨x, hx⟩ : K))
  exact mem_iUnion.mpr ⟨i, by rw [← hO_eq i] at hi; exact hi⟩

/-- Seminorm partition of unity on an open neighborhood `W` of a compact subset `K` of a locally
convex real TVS, subordinate to a finite relatively open covering `A : Fin m → Set K` of `K`. -/
theorem exists_seminorm_partition_of_unity
    {K : Set X} (hK : IsCompact K) {m : ℕ} (A : Fin m → Set K)
    (hA_open : ∀ i, IsOpen (A i)) (hA_cover : (⋃ i, A i) = univ) :
    ∃ (n : ℕ) (W : Set X) (η : Fin n → X → ℝ) (j : Fin n → Fin m),
      IsOpen W ∧ K ⊆ W ∧ (∀ i, ContinuousOn (η i) W) ∧ (∀ i x, η i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W, ∑ i : Fin n, η i x = 1) ∧ (∀ i, ∀ x : K, x.1 ∈ tsupport (η i) → x ∈ A (j i)) := by
  obtain ⟨O, hO_open, hO_eq, hOK⟩ := exists_open_cover_of_subtype A hA_open hA_cover
  obtain ⟨n, W, η, j, hW_open, hKW, hη_cont, hη_Icc, hη_sum, hη_sub⟩ :=
    exists_seminorm_partition_of_unity_open hK O hO_open hOK
  refine ⟨n, W, η, j, hW_open, hKW, hη_cont, hη_Icc, hη_sum, fun i x hx ↦ ?_⟩
  rw [← hO_eq (j i)]; exact hη_sub i hx

/-- Seminorm partition of unity grouped by the index set `Fin m` of the covering `A`. -/
theorem exists_seminorm_partition_of_unity_fin
    {K : Set X} (hK : IsCompact K) {m : ℕ} (A : Fin m → Set K)
    (hA_open : ∀ i, IsOpen (A i)) (hA_cover : (⋃ i, A i) = univ) :
    ∃ (W : Set X) (η : Fin m → X → ℝ),
      IsOpen W ∧ K ⊆ W ∧ (∀ k, ContinuousOn (η k) W) ∧ (∀ k x, η k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W, ∑ k : Fin m, η k x = 1) ∧ (∀ k, ∀ x : K, x.1 ∈ tsupport (η k) → x ∈ A k) := by
  obtain ⟨O, hO_open, hO_eq, hOK⟩ := exists_open_cover_of_subtype A hA_open hA_cover
  obtain ⟨n, W, η₀, j, hW_open, hKW, hη_cont, hη_Icc, hη_le, hη_sum, hη_sub⟩ :=
    exists_seminorm_partition_of_unity_open_aux hK O hO_open hOK
  let η : Fin m → X → ℝ := fun k x ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ j i = k), η₀ i x
  refine ⟨W, η, hW_open, hKW, fun k ↦ continuousOn_sum_fin _ fun i _ ↦ hη_cont i, fun k x ↦ ?_,
    fun x hx ↦ ?_, fun k x hx ↦ ?_⟩
  · refine ⟨Finset.sum_nonneg fun i _ ↦ (hη_Icc i x).1, ?_⟩
    calc η k x ≤ ∑ i : Fin n, η₀ i x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ ↦ (hη_Icc i x).1)
      _ ≤ 1 := hη_le x
  · have hfib : (∑ k : Fin m, η k x) = ∑ i : Fin n, η₀ i x :=
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := j)
        (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ η₀ i x)
    rw [hfib, hη_sum x hx]
  · have hsupp : Function.support (η k) ⊆ ⋃ i ∈ Finset.univ.filter (fun i ↦ j i = k),
        tsupport (η₀ i) := fun y hy ↦ by
      obtain ⟨i, hi, hiy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      exact mem_iUnion₂.mpr ⟨i, hi, subset_closure hiy⟩
    have hclosed : IsClosed (⋃ i ∈ Finset.univ.filter (fun i ↦ j i = k), tsupport (η₀ i)) :=
      isClosed_biUnion_finset fun i _ ↦ isClosed_closure
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (closure_minimal hsupp hclosed hx)
    have hji : j i = k := (Finset.mem_filter.mp hi).2
    rw [← hji, ← hO_eq (j i)]
    exact hη_sub i hix

end SeminormPartitions

/-! ### 2. Shared Convexity and Katětov Helpers -/

private lemma sub_sum_smul_mem_of_convex {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {V : Set Z} (hVconv : Convex ℝ V) {r : ℕ} {w : Fin r → ℝ} {z : Fin r → Z} {x : Z}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin r, w i = 1)
    (hz_mem : ∀ i, w i ≠ 0 → x - z i ∈ V) :
    x - ∑ i : Fin r, w i • z i ∈ V := by
  let t : Finset (Fin r) := Finset.univ.filter (fun i ↦ w i ≠ 0)
  have ht_sum : ∑ i ∈ t, w i = 1 :=
    hw_sum ▸ Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i ↦ w i ≠ 0)
      (f := w) fun i _ hi ↦ hi
  have hdiff : x - ∑ i : Fin r, w i • z i = ∑ i ∈ t, w i • (x - z i) := by
    calc x - ∑ i : Fin r, w i • z i
        = (∑ i : Fin r, w i • x) - ∑ i : Fin r, w i • z i := by
          rw [← Finset.sum_smul, hw_sum, one_smul]
      _ = ∑ i : Fin r, w i • (x - z i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) x (z i)).symm
      _ = ∑ i ∈ t, w i • (x - z i) := by
          refine (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i ↦ w i ≠ 0)
            (f := fun i ↦ w i • (x - z i)) fun i _ hi h0 ↦ hi ?_).symm
          rw [h0, zero_smul]
  rw [hdiff]
  exact hVconv.sum_mem (fun i _ ↦ hw_nonneg i) ht_sum fun i hi ↦
    hz_mem i (Finset.mem_filter.mp hi).2

private lemma exists_finite_cover_continuousOn_diff_mem
    {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y]
    {K : Set X} (hK : IsCompact K) {T : X → Y} (hT : ContinuousOn T K)
    {W : Set Y} (hW0 : (0 : Y) ∈ W) (hWo : IsOpen W) :
    ∃ (r : ℕ) (c : Fin r → K) (O : Fin r → Set X),
      (∀ i, IsOpen (O i)) ∧ (K ⊆ ⋃ i, O i) ∧ (∀ i, ∀ y ∈ O i ∩ K, T (c i).1 - T y ∈ W) := by
  have hO_ex : ∀ x : K, ∃ O : Set X,
      IsOpen O ∧ x.1 ∈ O ∧ O ∩ K ⊆ (fun y ↦ T x.1 - T y) ⁻¹' W := fun x ↦ by
    have hcat : ContinuousWithinAt (fun y ↦ T x.1 - T y) K x.1 :=
      continuousWithinAt_const.sub (hT x.1 x.2)
    exact mem_nhdsWithin.mp
      (hcat.preimage_mem_nhdsWithin (by simpa only [sub_self] using hWo.mem_nhds hW0))
  choose O₀ hO₀_open hxO₀ hO₀_sub using hO_ex
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O₀ hO₀_open
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxO₀ ⟨y, hy⟩⟩)
  refine ⟨t.card, fun i ↦ ((Finset.equivFin t).symm i).1,
    fun i ↦ O₀ ((Finset.equivFin t).symm i).1, fun i ↦ hO₀_open _, fun y hy ↦ ?_,
    fun i y hy ↦ hO₀_sub _ hy⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (ht hy)
  exact mem_iUnion.mpr ⟨Finset.equivFin t ⟨x, hx⟩, by simpa using hyx⟩

/-! ### 3. Paracompact Locally Convex Katětov Reduction (`thm:Universal`) -/

/-- Stage 1 (Katětov reduction) in the paracompact case: any map `T : X → Y` continuous on a
compact subset `K` of a paracompact Hausdorff topological additive group `X` into a locally convex
real TVS `Y` can be approximated on `K` within any `U ∈ 𝓝 0` by a globally
`UniformContinuousAddGroup` map `Ttilde : X → Y`. -/
theorem exists_uniformContinuousAddGroup_approx_locallyConvex_paracompact
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X]
    [ParacompactSpace X] [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {K : Set X} (hK : IsCompact K) {T : X → Y} (hT : ContinuousOn T K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ Ttilde : X → Y, UniformContinuousAddGroup Ttilde ∧ ∀ x ∈ K, T x - Ttilde x ∈ U := by
  obtain ⟨W, hW0, hWo, hWbal, hWconv, hWU⟩ := exists_open_balanced_convex_nhds_zero_subset hU
  obtain ⟨r, c, O, hO_open, hK_cover, hO_sub⟩ :=
    exists_finite_cover_continuousOn_diff_mem hK hT hW0 hWo
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate hK.isClosed O hO_open hK_cover
  obtain ⟨ηHat, hηHat_eq, _, huc, _⟩ :=
    exists_uniformContinuousAddGroup_sum_smul_of_continuousOn hK
      (fun i ↦ (ρ i).continuous.continuousOn) (fun i x _ ↦ ⟨ρ.nonneg i x, ρ.le_one i x⟩)
      (fun i ↦ T (c i).1)
  refine ⟨fun x ↦ ∑ i : Fin r, ηHat i x • T (c i).1, huc, fun x hx ↦ hWU ?_⟩
  dsimp only
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hηHat_eq i hx]]
  refine sub_sum_smul_mem_of_convex hWconv (fun i ↦ ρ.nonneg i x)
    (by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx) fun i hi ↦ ?_
  have hneg : (-1 : ℝ) • (T (c i).1 - T x) ∈ W :=
    balanced_iff_abs_le_one_smul_mem.mp hWbal (by norm_num)
      (hO_sub i x ⟨hρ_sub i (subset_closure hi), hx⟩)
  simpa only [neg_one_smul, neg_sub] using hneg

private lemma exists_continuous_proj_sub_mem
    {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [Module ℝ Z]
    [ContinuousSMul ℝ Z] [T2Space Z] [ParacompactSpace Z]
    {L : Set Z} (hL : IsCompact L) {V : Set Z} (hV0 : (0 : Z) ∈ V)
    (hVo : IsOpen V) (hVconv : Convex ℝ V) :
    ∃ (E : Submodule ℝ Z) (P : C(Z, E)),
      FiniteDimensional ℝ E ∧ ∀ z ∈ L, z - (P z : Z) ∈ V := by
  let B : L → Set Z := fun z ↦ (fun y : Z ↦ y - z.1) ⁻¹' V
  have hB_open : ∀ z : L, IsOpen (B z) := fun z ↦
    hVo.preimage (continuous_id.sub continuous_const)
  have hcover : L ⊆ ⋃ z : L, B z := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, by
    simpa only [B, mem_preimage, sub_self] using hV0⟩
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover B hB_open hcover
  let r : ℕ := t.card
  let z₀ : Fin r → Z := fun i ↦ ((Finset.equivFin t).symm i).1.1
  let U : Option (Fin r) → Set Z
    | some i => B ((Finset.equivFin t).symm i).1
    | none => Lᶜ
  have hU_open : ∀ o, IsOpen (U o)
    | some i => hB_open _
    | none => hL.isClosed.isOpen_compl
  have hU_cover : univ ⊆ ⋃ o, U o := fun y _ ↦ by
    by_cases hy : y ∈ L
    · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht hy)
      exact mem_iUnion.mpr ⟨some (Finset.equivFin t ⟨z, hz⟩), by simpa [U] using hyz⟩
    · exact mem_iUnion.mpr ⟨none, hy⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU_open hU_cover
  let E : Submodule ℝ Z := Submodule.span ℝ (Set.range z₀)
  have hP_mem : ∀ y : Z, (∑ i : Fin r, ρ (some i) y • z₀ i) ∈ E := fun y ↦
    Submodule.sum_mem E fun i _ ↦ Submodule.smul_mem E _ (Submodule.subset_span ⟨i, rfl⟩)
  have hP_cont : Continuous (fun y : Z ↦ ∑ i : Fin r, ρ (some i) y • z₀ i) :=
    continuous_sum_fin Finset.univ fun i _ ↦ (ρ (some i)).continuous.smul continuous_const
  let P : C(Z, E) := ⟨fun y ↦ ⟨∑ i : Fin r, ρ (some i) y • z₀ i, hP_mem y⟩, hP_cont.subtype_mk _⟩
  refine ⟨E, P, FiniteDimensional.span_of_finite ℝ (Set.finite_range z₀), fun z hz ↦ ?_⟩
  have hnone : ρ none z = 0 := by_contra fun hne ↦ hρ_sub none (subset_closure hne) hz
  have hsum : ∑ i : Fin r, ρ (some i) z = 1 := by
    have htot : (∑ o : Option (Fin r), ρ o z) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ z)
    rwa [Fintype.sum_option, hnone, zero_add] at htot
  exact sub_sum_smul_mem_of_convex hVconv (fun i ↦ ρ.nonneg (some i) z) hsum
    fun i hi ↦ hρ_sub (some i) (subset_closure hi)

section Paracompact

variable {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X] [ParacompactSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [Module ℝ Y]
  [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [T2Space Y] [ParacompactSpace Y]

private lemma universal_approximation_uniformContinuous_paracompact_core
    {T : X → Y} (hT : UniformContinuousAddGroup T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {Q : ∀ {n m : ℕ}, FeedForwardNet σ n m → Prop}
    (hNN : ∀ {E₁ : Submodule ℝ X} {E₂ : Submodule ℝ Y} {n m : ℕ}
      (φ₁ : E₁ ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ₂ : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (K₁ : Set E₁), IsCompact K₁ → ∀ (G : K₁ → E₂), Continuous G →
      ∀ (V : Set Y), V ∈ 𝓝 (0 : Y) →
      ∃ f : FeedForwardNet σ n m, Q f ∧ ∀ z : K₁, (G z : Y) - (φ₂.symm (f (φ₁ z.1)) : Y) ∈ V) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧ ∃ P_X : C(X, E_n),
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet σ n m, Q f ∧
          Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨V, hV0, hVo, _, hVconv, hVVV⟩ :=
    exists_open_balanced_convex_nhds_zero_add_add_add_subset hU
  obtain ⟨V₀, hV₀, hT_unif⟩ :=
    uniformContinuousAddGroup_iff_nhds_zero.mp hT V (hVo.mem_nhds hV0)
  obtain ⟨V', hV'0, hV'o, _, hV'conv, hV'V₀⟩ := exists_open_balanced_convex_nhds_zero_subset hV₀
  obtain ⟨E_n, P_X, hfin_n, hPX_sub⟩ := exists_continuous_proj_sub_mem hK hV'0 hV'o hV'conv
  let L : Set Y := (fun x : X ↦ T (P_X x : X)) '' K
  have hL : IsCompact L :=
    hK.image (hT.continuous.comp (continuous_subtype_val.comp P_X.continuous))
  obtain ⟨E_m, P_Y, hfin_m, hPY_sub⟩ := exists_continuous_proj_sub_mem hL hV0 hVo hVconv
  refine ⟨Module.finrank ℝ E_n, Module.finrank ℝ E_m, E_n, E_m, hfin_n, hfin_m, rfl, rfl,
    P_X, fun φ_n φ_m ↦ ?_⟩
  let K₁ : Set E_n := P_X '' K
  have hK₁ : IsCompact K₁ := hK.image P_X.continuous
  let G : K₁ → E_m := fun z ↦ P_Y (T z.1.1)
  have hG : Continuous G :=
    P_Y.continuous.comp (hT.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
  obtain ⟨f, hQ, hf⟩ := hNN φ_n φ_m K₁ hK₁ G hG V (hVo.mem_nhds hV0)
  refine ⟨f, hQ, FeedForwardNet.continuous_symm_comp φ_n φ_m P_X.continuous hσ f, fun x hx ↦ ?_⟩
  have h1 : T x - T (P_X x : X) ∈ V := hT_unif x (P_X x : X) (hV'V₀ (hPX_sub x hx))
  have h2 : T (P_X x : X) - (P_Y (T (P_X x : X)) : Y) ∈ V := hPY_sub _ ⟨x, hx, rfl⟩
  have h3 : (P_Y (T (P_X x : X)) : Y) - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ V :=
    hf ⟨P_X x, ⟨x, hx, rfl⟩⟩
  rw [show T x - (φ_m.symm (f (φ_n (P_X x))) : Y) =
      (T x - T (P_X x : X)) + (T (P_X x : X) - (P_Y (T (P_X x : X)) : Y)) +
        ((P_Y (T (P_X x : X)) : Y) - (φ_m.symm (f (φ_n (P_X x))) : Y)) by abel]
  exact hVVV (Set.add_mem_add (Set.add_mem_add h1 h2) h3)

private lemma universal_approximation_locallyConvex_paracompact_core
    {T : X → Y} {K : Set X} (hK : IsCompact K) (hT : ContinuousOn T K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {Q : ∀ {n m : ℕ}, FeedForwardNet σ n m → Prop}
    (hNN : ∀ {E₁ : Submodule ℝ X} {E₂ : Submodule ℝ Y} {n m : ℕ}
      (φ₁ : E₁ ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ₂ : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (K₁ : Set E₁), IsCompact K₁ → ∀ (G : K₁ → E₂), Continuous G →
      ∀ (V : Set Y), V ∈ 𝓝 (0 : Y) →
      ∃ f : FeedForwardNet σ n m, Q f ∧ ∀ z : K₁, (G z : Y) - (φ₂.symm (f (φ₁ z.1)) : Y) ∈ V) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧ ∃ P_X : C(X, E_n),
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet σ n m, Q f ∧
          Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨U₀, hU₀0, hU₀o, _, _, hU₀U⟩ := exists_open_balanced_convex_nhds_zero_add_add_subset hU
  obtain ⟨Ttilde, hTtilde_uc, hTtilde_approx⟩ :=
    exists_uniformContinuousAddGroup_approx_locallyConvex_paracompact hK hT (hU₀o.mem_nhds hU₀0)
  obtain ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, hPX⟩ :=
    universal_approximation_uniformContinuous_paracompact_core hTtilde_uc hK
      (hU₀o.mem_nhds hU₀0) hσ hNN
  refine ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, fun φ_n φ_m ↦ ?_⟩
  obtain ⟨f, hQ, hcont, hf⟩ := hPX φ_n φ_m
  refine ⟨f, hQ, hcont, fun x hx ↦ hU₀U ?_⟩
  rw [← sub_add_sub_cancel (T x) (Ttilde x) _]
  exact Set.add_mem_add (hTtilde_approx x hx) (hf x hx)

/-- Stage 2 (paracompact locally convex universal approximation for `UniformContinuousAddGroup`
maps): given a uniformly continuous map `T : X → Y` between paracompact Hausdorff locally convex
real TVSs, any compact `K ⊆ X`, and any `U ∈ 𝓝 0`, there exist finite-dimensional subspaces
`E_n ⊆ X` and `E_m ⊆ Y`, a global continuous map `P_X : C(X, E_n)`, and for any linear
homeomorphisms `φ_n, φ_m` a two-layer feed-forward network `f` approximating `T` within `U` on
`K`. -/
theorem universal_approximation_uniformContinuous_locallyConvex_paracompact
    {T : X → Y} (hT : UniformContinuousAddGroup T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧ ∃ P_X : C(X, E_n),
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet σ n m, f.hiddenDepth = 0 ∧
          Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_uniformContinuous_paracompact_core hT hK hU hσ
    (fun φ₁ φ₂ _ hK₁ _ hG _ hV ↦ exists_feedForwardNet_sub_symm_mem_of_isCompact φ₁ φ₂ hK₁ hG hV
      hσ hbdd hnc)

/-- Continuous-on-compact variant of `universal_approximation_locallyConvex_paracompact`. -/
theorem universal_approximation_locallyConvex_paracompact_of_continuousOn
    {T : X → Y} {K : Set X} (hK : IsCompact K) (hT : ContinuousOn T K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧ ∃ P_X : C(X, E_n),
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet σ n m, f.hiddenDepth = 0 ∧
          Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_locallyConvex_paracompact_core hK hT hU hσ
    (fun φ₁ φ₂ _ hK₁ _ hG _ hV ↦ exists_feedForwardNet_sub_symm_mem_of_isCompact φ₁ φ₂ hK₁ hG hV
      hσ hbdd hnc)

/-- Universal approximation theorem in paracompact Hausdorff locally convex real TVSs
(`thm:Universal`): for a globally continuous map `T : X → Y`, a compact `K ⊆ X`, any
neighborhood `U ∈ 𝓝 0`, and any continuous bounded non-constant activation `σ`, there exist
finite-dimensional subspaces `E_n ⊆ X` and `E_m ⊆ Y` and a global continuous map `P_X : C(X, E_n)`
such that for all linear homeomorphisms `φ_n, φ_m`, a two-layer feed-forward network `f` makes
`x ↦ φ_m.symm (f (φ_n (P_X x)))` globally continuous and `U`-close to `T` on `K`. -/
theorem universal_approximation_locallyConvex_paracompact
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧ ∃ P_X : C(X, E_n),
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet σ n m, f.hiddenDepth = 0 ∧
          Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_locallyConvex_paracompact_of_continuousOn hK hT.continuousOn hU hσ
    hbdd hnc

/-- Existential-chart variant of `universal_approximation_locallyConvex_paracompact`. -/
theorem universal_approximation_locallyConvex_paracompact_exists
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ (P_X : C(X, E_n)) (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (f : FeedForwardNet σ n m),
        f.hiddenDepth = 0 ∧ Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
        ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, hPX⟩ :=
    universal_approximation_locallyConvex_paracompact hT hK hU hσ hbdd hnc
  obtain ⟨φ_n⟩ := (nonempty_continuousLinearEquiv_euclideanSpace_iff E_n n).mpr hn
  obtain ⟨φ_m⟩ := (nonempty_continuousLinearEquiv_euclideanSpace_iff E_m m).mpr hm
  obtain ⟨f, hdepth, hcont, hf⟩ := hPX φ_n φ_m
  exact ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, φ_n, φ_m, f, hdepth, hcont, hf⟩

/-- Unconditional `Real.tanh` specialization of
`universal_approximation_locallyConvex_paracompact`. -/
theorem universal_approximation_locallyConvex_paracompact_tanh
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧ ∃ P_X : C(X, E_n),
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet Real.tanh n m, f.hiddenDepth = 0 ∧
          Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_locallyConvex_paracompact hT hK hU
    ShallowNetwork.contDiff_tanh.continuous ⟨1, ShallowNetwork.abs_tanh_le_one⟩
    ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩

/-- Unconditional `Real.relu` specialization of
`universal_approximation_locallyConvex_paracompact`. -/
theorem universal_approximation_locallyConvex_paracompact_relu
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧ ∃ P_X : C(X, E_n),
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet Real.relu n m,
          Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, hPX⟩ :=
    universal_approximation_locallyConvex_paracompact_core hK hT.continuousOn hU
      Real.continuous_relu (Q := fun _ ↦ True) (fun φ₁ φ₂ _ hK₁ _ hG _ hV ↦ by
        obtain ⟨f, hf⟩ := exists_feedForwardNet_relu_sub_symm_mem_of_isCompact φ₁ φ₂ hK₁ hG hV
        exact ⟨f, trivial, hf⟩)
  refine ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, P_X, fun φ_n φ_m ↦ ?_⟩
  obtain ⟨f, _, hcont, hf⟩ := hPX φ_n φ_m
  exact ⟨f, hcont, hf⟩

end Paracompact

/-! ### 4. Universal Approximation Without Paracompactness (`thm:Universal_no-paracompact`) -/

private lemma exists_continuousOn_proj_sub_mem
    {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [Module ℝ Z]
    [ContinuousSMul ℝ Z] [LocallyConvexSpace ℝ Z]
    {L : Set Z} (hL : IsCompact L) {V : Set Z} (hV0 : (0 : Z) ∈ V)
    (hVo : IsOpen V) (hVconv : Convex ℝ V) :
    ∃ (E : Submodule ℝ Z) (W : Set Z) (P : Z → E),
      FiniteDimensional ℝ E ∧ IsOpen W ∧ L ⊆ W ∧ ContinuousOn P W ∧
      ∀ z ∈ L, z - (P z : Z) ∈ V := by
  let B : L → Set Z := fun z ↦ (fun y : Z ↦ y - z.1) ⁻¹' V
  have hB_open : ∀ z : L, IsOpen (B z) := fun z ↦
    hVo.preimage (continuous_id.sub continuous_const)
  have hcover : L ⊆ ⋃ z : L, B z := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, by
    simpa only [B, mem_preimage, sub_self] using hV0⟩
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover B hB_open hcover
  let z₀ : Fin t.card → L := fun i ↦ ((Finset.equivFin t).symm i).1
  have hL_cover : L ⊆ ⋃ i : Fin t.card, B (z₀ i) := fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion.mpr ⟨Finset.equivFin t ⟨z, hz⟩, by simpa [z₀] using hyz⟩
  obtain ⟨n, W, η, j, hW_open, hLW, hη_cont, hη_Icc, hη_sum, hη_sub⟩ :=
    exists_seminorm_partition_of_unity_open hL (fun i ↦ B (z₀ i)) (fun i ↦ hB_open _) hL_cover
  let E : Submodule ℝ Z := Submodule.span ℝ (Set.range fun i : Fin n ↦ (z₀ (j i)).1)
  have hP_mem : ∀ z : Z, (∑ i : Fin n, η i z • (z₀ (j i)).1) ∈ E := fun z ↦
    Submodule.sum_mem E fun i _ ↦ Submodule.smul_mem E _ (Submodule.subset_span ⟨i, rfl⟩)
  let P : Z → E := fun z ↦ ⟨∑ i : Fin n, η i z • (z₀ (j i)).1, hP_mem z⟩
  have hP_cont : ContinuousOn P W :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_sum_fin Finset.univ
          fun i _ ↦ (hη_cont i).smul continuousOn_const)).codRestrict fun z ↦ hP_mem z.1)
  refine ⟨E, W, P, FiniteDimensional.span_of_finite ℝ (Set.finite_range _), hW_open, hLW,
    hP_cont, fun z hz ↦ ?_⟩
  exact sub_sum_smul_mem_of_convex hVconv (fun i ↦ (hη_Icc i z).1) (hη_sum z (hLW hz))
    fun i hi ↦ hη_sub i (subset_closure hi)

section NonParacompact

variable {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [Module ℝ Y]
  [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- Stage 1 (Katětov reduction) without paracompactness: any map `T : X → Y` continuous on a
compact subset `K` of a locally convex real TVS `X` into a locally convex real TVS `Y` can be
approximated on `K` within any `U ∈ 𝓝 0` by a globally `UniformContinuousAddGroup` map
`Ttilde : X → Y`, constructed via `exists_seminorm_partition_of_unity_open`. -/
theorem exists_uniformContinuousAddGroup_approx_locallyConvex
    {K : Set X} (hK : IsCompact K) {T : X → Y} (hT : ContinuousOn T K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ Ttilde : X → Y, UniformContinuousAddGroup Ttilde ∧ ∀ x ∈ K, T x - Ttilde x ∈ U := by
  obtain ⟨W, hW0, hWo, hWbal, hWconv, hWU⟩ := exists_open_balanced_convex_nhds_zero_subset hU
  obtain ⟨r, c, O, hO_open, hK_cover, hO_sub⟩ :=
    exists_finite_cover_continuousOn_diff_mem hK hT hW0 hWo
  obtain ⟨n, W_X, η, j, _, hKW_X, hη_cont, hη_Icc, hη_sum, hη_sub⟩ :=
    exists_seminorm_partition_of_unity_open hK O hO_open hK_cover
  obtain ⟨ηHat, hηHat_eq, _, huc, _⟩ :=
    exists_uniformContinuousAddGroup_sum_smul_of_continuousOn hK
      (fun i ↦ (hη_cont i).mono hKW_X) (fun i x _ ↦ hη_Icc i x) (fun i ↦ T (c (j i)).1)
  refine ⟨fun x ↦ ∑ i : Fin n, ηHat i x • T (c (j i)).1, huc, fun x hx ↦ hWU ?_⟩
  dsimp only
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hηHat_eq i hx]]
  refine sub_sum_smul_mem_of_convex hWconv (fun i ↦ (hη_Icc i x).1) (hη_sum x (hKW_X hx))
    fun i hi ↦ ?_
  have hneg : (-1 : ℝ) • (T (c (j i)).1 - T x) ∈ W :=
    balanced_iff_abs_le_one_smul_mem.mp hWbal (by norm_num)
      (hO_sub (j i) x ⟨hη_sub i (subset_closure hi), hx⟩)
  simpa only [neg_one_smul, neg_sub] using hneg

private lemma universal_approximation_locallyConvex_core
    {T : X → Y} {K : Set X} (hK : IsCompact K) (hT : ContinuousOn T K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {Q : ∀ {n m : ℕ}, FeedForwardNet σ n m → Prop}
    (hNN : ∀ {E₁ : Submodule ℝ X} {E₂ : Submodule ℝ Y} {n m : ℕ}
      (φ₁ : E₁ ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ₂ : E₂ ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (K₁ : Set E₁), IsCompact K₁ → ∀ (G : K₁ → E₂), Continuous G →
      ∀ (V : Set Y), V ∈ 𝓝 (0 : Y) →
      ∃ f : FeedForwardNet σ n m, Q f ∧ ∀ z : K₁, (G z : Y) - (φ₂.symm (f (φ₁ z.1)) : Y) ∈ V) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ (W : Set X) (P_X : X → E_n), IsOpen W ∧ K ⊆ W ∧ ContinuousOn P_X W ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet σ n m, Q f ∧
          ContinuousOn (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) W ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨U₀, hU₀0, hU₀o, _, _, hU₀U⟩ := exists_open_balanced_convex_nhds_zero_add_add_subset hU
  obtain ⟨Ttilde, hTtilde_uc, hTtilde_approx⟩ :=
    exists_uniformContinuousAddGroup_approx_locallyConvex hK hT (hU₀o.mem_nhds hU₀0)
  obtain ⟨V, hV0, hVo, _, hVconv, hVVV⟩ :=
    exists_open_balanced_convex_nhds_zero_add_add_add_subset (hU₀o.mem_nhds hU₀0)
  obtain ⟨V₀, hV₀, hTtilde_unif⟩ :=
    uniformContinuousAddGroup_iff_nhds_zero.mp hTtilde_uc V (hVo.mem_nhds hV0)
  obtain ⟨V', hV'0, hV'o, _, hV'conv, hV'V₀⟩ := exists_open_balanced_convex_nhds_zero_subset hV₀
  obtain ⟨E_n, W_X, P_X, hfin_n, hWX_open, hKWX, hPX_cont, hPX_sub⟩ :=
    exists_continuousOn_proj_sub_mem hK hV'0 hV'o hV'conv
  let K₁ : Set E_n := P_X '' K
  have hK₁ : IsCompact K₁ := hK.image_of_continuousOn (hPX_cont.mono hKWX)
  let L : Set Y := (fun z : E_n ↦ Ttilde (z : X)) '' K₁
  have hL : IsCompact L := hK₁.image (hTtilde_uc.continuous.comp continuous_subtype_val)
  obtain ⟨E_m, W_Y, P_Y, hfin_m, _, hLWY, hPY_cont, hPY_sub⟩ :=
    exists_continuousOn_proj_sub_mem hL hV0 hVo hVconv
  refine ⟨Module.finrank ℝ E_n, Module.finrank ℝ E_m, E_n, E_m, hfin_n, hfin_m, rfl, rfl,
    W_X, P_X, hWX_open, hKWX, hPX_cont, fun φ_n φ_m ↦ ?_⟩
  let G : K₁ → E_m := fun z ↦ P_Y (Ttilde z.1.1)
  have hG : Continuous G :=
    hPY_cont.comp_continuous
      (hTtilde_uc.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
      fun z ↦ hLWY ⟨z.1, z.2, rfl⟩
  obtain ⟨f, hQ, hf⟩ := hNN φ_n φ_m K₁ hK₁ G hG V (hVo.mem_nhds hV0)
  have hcomp_cont : ContinuousOn (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) W_X :=
    continuous_subtype_val.comp_continuousOn
      (φ_m.symm.continuous.comp_continuousOn
        ((f.continuous_eval hσ).comp_continuousOn (φ_n.continuous.comp_continuousOn hPX_cont)))
  refine ⟨f, hQ, hcomp_cont, fun x hx ↦ hU₀U ?_⟩
  have h1 : Ttilde x - Ttilde (P_X x : X) ∈ V := hTtilde_unif x (P_X x : X) (hV'V₀ (hPX_sub x hx))
  have h2 : Ttilde (P_X x : X) - (P_Y (Ttilde (P_X x : X)) : Y) ∈ V :=
    hPY_sub _ ⟨P_X x, ⟨x, hx, rfl⟩, rfl⟩
  have h3 : (P_Y (Ttilde (P_X x : X)) : Y) - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ V :=
    hf ⟨P_X x, ⟨x, hx, rfl⟩⟩
  have htail : Ttilde x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U₀ := by
    rw [show Ttilde x - (φ_m.symm (f (φ_n (P_X x))) : Y) =
        (Ttilde x - Ttilde (P_X x : X)) +
          (Ttilde (P_X x : X) - (P_Y (Ttilde (P_X x : X)) : Y)) +
          ((P_Y (Ttilde (P_X x : X)) : Y) - (φ_m.symm (f (φ_n (P_X x))) : Y)) by abel]
    exact hVVV (Set.add_mem_add (Set.add_mem_add h1 h2) h3)
  rw [← sub_add_sub_cancel (T x) (Ttilde x) _]
  exact Set.add_mem_add (hTtilde_approx x hx) htail

/-- Continuous-on-compact variant of `universal_approximation_locallyConvex` without
paracompactness. -/
theorem universal_approximation_locallyConvex_of_continuousOn
    {T : X → Y} {K : Set X} (hK : IsCompact K) (hT : ContinuousOn T K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ (W : Set X) (P_X : X → E_n), IsOpen W ∧ K ⊆ W ∧ ContinuousOn P_X W ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet σ n m, f.hiddenDepth = 0 ∧
          ContinuousOn (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) W ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_locallyConvex_core hK hT hU hσ
    (fun φ₁ φ₂ _ hK₁ _ hG _ hV ↦ exists_feedForwardNet_sub_symm_mem_of_isCompact φ₁ φ₂ hK₁ hG hV
      hσ hbdd hnc)

/-- Universal approximation theorem in locally convex real topological vector spaces without
paracompactness (`thm:Universal_no-paracompact`): for locally convex real TVSs `X` and `Y`, a
continuous map `T : X → Y`, a compact `K ⊆ X`, any `U ∈ 𝓝 0`, and any continuous bounded
non-constant `σ`, there exist finite-dimensional subspaces `E_n ⊆ X` and `E_m ⊆ Y`, an open
neighborhood `W ⊇ K`, and a map `P_X : X → E_n` continuous on `W` (explicitly built from finitely
many seminorms) such that for all linear homeomorphisms `φ_n, φ_m`, a two-layer feed-forward
network `f` makes `x ↦ φ_m.symm (f (φ_n (P_X x)))` continuous on `W` and `U`-close to `T` on
`K`. -/
theorem universal_approximation_locallyConvex
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ (W : Set X) (P_X : X → E_n), IsOpen W ∧ K ⊆ W ∧ ContinuousOn P_X W ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet σ n m, f.hiddenDepth = 0 ∧
          ContinuousOn (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) W ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_locallyConvex_of_continuousOn hK hT.continuousOn hU hσ hbdd hnc

/-- Unconditional `Real.tanh` specialization of `universal_approximation_locallyConvex`. -/
theorem universal_approximation_locallyConvex_tanh
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ (W : Set X) (P_X : X → E_n), IsOpen W ∧ K ⊆ W ∧ ContinuousOn P_X W ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet Real.tanh n m, f.hiddenDepth = 0 ∧
          ContinuousOn (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) W ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_locallyConvex hT hK hU
    ShallowNetwork.contDiff_tanh.continuous ⟨1, ShallowNetwork.abs_tanh_le_one⟩
    ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩

/-- Unconditional `Real.relu` specialization of `universal_approximation_locallyConvex`. -/
theorem universal_approximation_locallyConvex_relu
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ (W : Set X) (P_X : X → E_n), IsOpen W ∧ K ⊆ W ∧ ContinuousOn P_X W ∧
      ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
        ∃ f : FeedForwardNet Real.relu n m,
          ContinuousOn (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) W ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, W, P_X, hW, hKW, hPX_cont, hPX⟩ :=
    universal_approximation_locallyConvex_core hK hT.continuousOn hU Real.continuous_relu
      (Q := fun _ ↦ True) (fun φ₁ φ₂ _ hK₁ _ hG _ hV ↦ by
        obtain ⟨f, hf⟩ := exists_feedForwardNet_relu_sub_symm_mem_of_isCompact φ₁ φ₂ hK₁ hG hV
        exact ⟨f, trivial, hf⟩)
  refine ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, W, P_X, hW, hKW, hPX_cont, fun φ_n φ_m ↦ ?_⟩
  obtain ⟨f, _, hcont, hf⟩ := hPX φ_n φ_m
  exact ⟨f, hcont, hf⟩

end NonParacompact

/-- Existential-chart variant of `universal_approximation_locallyConvex` for Hausdorff locally
convex real TVSs. -/
theorem universal_approximation_locallyConvex_exists
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [Module ℝ Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [T2Space Y]
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ (W : Set X) (P_X : X → E_n), IsOpen W ∧ K ⊆ W ∧ ContinuousOn P_X W ∧
        ∃ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m))
          (f : FeedForwardNet σ n m), f.hiddenDepth = 0 ∧
          ContinuousOn (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) W ∧
          ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, W, P_X, hW, hKW, hPX_cont, hPX⟩ :=
    universal_approximation_locallyConvex hT hK hU hσ hbdd hnc
  obtain ⟨φ_n⟩ := (nonempty_continuousLinearEquiv_euclideanSpace_iff E_n n).mpr hn
  obtain ⟨φ_m⟩ := (nonempty_continuousLinearEquiv_euclideanSpace_iff E_m m).mpr hm
  obtain ⟨f, hdepth, hcont, hf⟩ := hPX φ_n φ_m
  exact ⟨n, m, E_n, E_m, hfin_n, hfin_m, hn, hm, W, P_X, hW, hKW, hPX_cont,
    φ_n, φ_m, f, hdepth, hcont, hf⟩

end Papers.arxiv_2609_07942
