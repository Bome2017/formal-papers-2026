module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Constructive Notes
   on Locally Convex Spaces", arXiv:2606.12746, https://arxiv.org/abs/2606.12746. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12746.Normable
public import Papers.arxiv_2606_12746.TotalBounded
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Sequential Completeness, Unit Balls, and Section 4 Applications

Formalizes Section 4 of Douglas S. Bridges, *Constructive Notes on Locally Convex Spaces*
(`arXiv:2606.12746`), including sequential Cauchy/convergence/completeness in locally convex
spaces, unit balls in `B(X, Y)`, `X*`, and `B(H)`, the Banach–Alaoglu theorem (`jan30t1`),
weak$^\ast$ representation (`jan30t2`), and weak-operator functional representation (`jan30t3`).

## Main declarations

- **Sequential completeness and unit balls**: `LocallyConvex.IsLCCauchySeq`,
  `LocallyConvex.LCTendsto`, `LocallyConvex.LCTendsto.unique`,
  `LocallyConvex.IsLCSeqCompleteOn`, `LocallyConvex.IsLCSeqComplete`,
  `LocallyConvex.isLCCauchySeq_iff_cauchySeq`, `LocallyConvex.lcTendsto_iff_tendsto`,
  `LocallyConvex.opUnitBall`, `LocallyConvex.dualUnitBall`, `LocallyConvex.hilbertOpUnitBall`.
- **Banach–Alaoglu (`jan30t1`)**: `LocallyConvex.isLCTotallyBounded_of_isCompact`,
  `LocallyConvex.dualUnitBall_isLCTotallyBounded`,
  `LocallyConvex.dualUnitBall_isLCSeqCompleteOn`, `LocallyConvex.banachAlaoglu_dualUnitBall`.
- **Weak$^\ast$ representation (`jan30t2`)**:
  `LocallyConvex.weakStar_continuous_linearFunctional_eq_eval`.
- **WOT functional representation (`jan30t3`)**:
  `LocallyConvex.wot_continuous_linearFunctional_rep`.

## Source correspondence

- `locally_convex_spaces_110626.tex`, Section 4:
  - Cauchy sequences, convergent sequences, completeness, and unit balls `B_1(X, Y)`, `X_1^*`,
    `B_1(H)` (lines 944–980).
  - Theorem `\ref{jan30t1}` (lines 982–992): `LocallyConvex.banachAlaoglu_dualUnitBall`.
  - Theorem `\ref{jan30t2}` (lines 994–998):
    `LocallyConvex.weakStar_continuous_linearFunctional_eq_eval` (without redundant classical
    separability/completeness assumptions).
  - Theorem `\ref{jan30t3}` (lines 1015–1028):
    `LocallyConvex.wot_continuous_linearFunctional_rep` (omitting the classically redundant
    `u ≠ 0` and `δ > 0` hypotheses).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Uniformity

namespace Papers.arxiv_2606_12746.LocallyConvex

section SequentialCompleteness

variable {𝕜 X ι : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- A sequence `x : ℕ → X` is Cauchy in `(X, p)` if for every nonempty finite `F ⊆ ι` and
`ε > 0`, `∑ i ∈ F, p i (x m - x n) < ε` for all sufficiently large `m, n`. -/
def IsLCCauchySeq (x : ℕ → X) : Prop :=
  ∀ F : Finset ι, F.Nonempty → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    ∑ i ∈ F, p i (x m - x n) < ε

/-- Definitional unfolding of `LocallyConvex.IsLCCauchySeq`. -/
theorem isLCCauchySeq_def (x : ℕ → X) :
    IsLCCauchySeq p x =
      ∀ F : Finset ι, F.Nonempty → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ∑ i ∈ F, p i (x m - x n) < ε := rfl

/-- Characterization of `LocallyConvex.IsLCCauchySeq`. -/
@[simp, grind =]
theorem isLCCauchySeq_iff (x : ℕ → X) :
    IsLCCauchySeq p x ↔
      ∀ F : Finset ι, F.Nonempty → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ∑ i ∈ F, p i (x m - x n) < ε := Iff.rfl

/-- A sequence `x : ℕ → X` converges to `l : X` in `(X, p)` if for every nonempty finite
`F ⊆ ι` and `ε > 0`, `∑ i ∈ F, p i (x n - l) < ε` for all sufficiently large `n`. -/
def LCTendsto (x : ℕ → X) (l : X) : Prop :=
  ∀ F : Finset ι, F.Nonempty → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∑ i ∈ F, p i (x n - l) < ε

/-- Definitional unfolding of `LocallyConvex.LCTendsto`. -/
theorem lcTendsto_def (x : ℕ → X) (l : X) :
    LCTendsto p x l =
      ∀ F : Finset ι, F.Nonempty → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∑ i ∈ F, p i (x n - l) < ε :=
  rfl

/-- Characterization of `LocallyConvex.LCTendsto`. -/
@[simp, grind =]
theorem lcTendsto_iff (x : ℕ → X) (l : X) :
    LCTendsto p x l ↔
      ∀ F : Finset ι, F.Nonempty → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∑ i ∈ F, p i (x n - l) < ε :=
  Iff.rfl

/-- Limits of sequences in a separating locally convex space are unique. -/
theorem LCTendsto.unique {p : SeminormFamily 𝕜 X ι} (hp : IsSeparating p) {x : ℕ → X}
    {l₁ l₂ : X} (h₁ : LCTendsto p x l₁) (h₂ : LCTendsto p x l₂) : l₁ = l₂ := by
  by_contra hne
  obtain ⟨i, hi⟩ := (hp (l₁ - l₂)).mp (sub_ne_zero.mpr hne)
  obtain ⟨N₁, hN₁⟩ := h₁ {i} (Finset.singleton_nonempty i) (p i (l₁ - l₂) / 2) (half_pos hi)
  obtain ⟨N₂, hN₂⟩ := h₂ {i} (Finset.singleton_nonempty i) (p i (l₁ - l₂) / 2) (half_pos hi)
  set N := max N₁ N₂
  have h1 : p i (x N - l₁) < p i (l₁ - l₂) / 2 := by simpa using hN₁ N (le_max_left _ _)
  have h2 : p i (x N - l₂) < p i (l₁ - l₂) / 2 := by simpa using hN₂ N (le_max_right _ _)
  have h3 : p i (l₁ - l₂) ≤ p i (l₁ - x N) + p i (x N - l₂) := by
    calc p i (l₁ - l₂) = p i ((l₁ - x N) + (x N - l₂)) := by simp [sub_add_sub_cancel]
      _ ≤ p i (l₁ - x N) + p i (x N - l₂) := map_add_le_add _ _ _
  rw [← neg_sub (x N) l₁, map_neg_eq_map] at h3
  linarith

/-- A subset `S ⊆ X` is sequentially complete in `(X, p)` if every Cauchy sequence in `S`
converges to a limit in `S`. -/
def IsLCSeqCompleteOn (S : Set X) : Prop :=
  ∀ x : ℕ → X, (∀ n : ℕ, x n ∈ S) → IsLCCauchySeq p x → ∃ l ∈ S, LCTendsto p x l

/-- Definitional unfolding of `LocallyConvex.IsLCSeqCompleteOn`. -/
theorem isLCSeqCompleteOn_def (S : Set X) :
    IsLCSeqCompleteOn p S =
      ∀ x : ℕ → X, (∀ n : ℕ, x n ∈ S) → IsLCCauchySeq p x → ∃ l ∈ S, LCTendsto p x l := rfl

/-- Characterization of `LocallyConvex.IsLCSeqCompleteOn`. -/
@[simp, grind =]
theorem isLCSeqCompleteOn_iff (S : Set X) :
    IsLCSeqCompleteOn p S ↔
      ∀ x : ℕ → X, (∀ n : ℕ, x n ∈ S) → IsLCCauchySeq p x → ∃ l ∈ S, LCTendsto p x l := Iff.rfl

/-- `(X, p)` is sequentially complete if every Cauchy sequence in `X` converges in `X`. -/
def IsLCSeqComplete : Prop :=
  IsLCSeqCompleteOn p Set.univ

/-- Definitional unfolding of `LocallyConvex.IsLCSeqComplete`. -/
theorem isLCSeqComplete_def : IsLCSeqComplete p = IsLCSeqCompleteOn p Set.univ := rfl

/-- Characterization of `LocallyConvex.IsLCSeqComplete`. -/
@[simp, grind =]
theorem isLCSeqComplete_iff :
    IsLCSeqComplete p ↔ ∀ x : ℕ → X, IsLCCauchySeq p x → ∃ l : X, LCTendsto p x l := by
  simp [IsLCSeqComplete]

end SequentialCompleteness

section SequentialEquivalences

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Sequential convergence in the `F`-ball sense coincides with topological convergence
`Tendsto x atTop (𝓝 l)` under `WithSeminorms p`. -/
theorem lcTendsto_iff_tendsto [TopologicalSpace X] [Nonempty ι] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (x : ℕ → X) (l : X) :
    LCTendsto p x l ↔ Tendsto x atTop (𝓝 l) := by
  rw [lcTendsto_iff, _root_.tendsto_nhds]
  refine ⟨fun h U hU hl ↦ ?_, fun h F hF ε hε ↦ ?_⟩
  · obtain ⟨F, hF, ε, hε, hFU⟩ := (mem_nhds_iff_openFBall hp l U).mp (hU.mem_nhds hl)
    obtain ⟨N, hN⟩ := h F hF ε hε
    exact Filter.mem_atTop_sets.mpr ⟨N, fun n hn ↦ hFU (by simpa [mem_openFBall_iff] using hN n hn)⟩
  · have hU : openFBall p F l ε ∈ 𝓝 l :=
      (mem_nhds_iff_openFBall hp l _).mpr ⟨F, hF, ε, hε, Subset.rfl⟩
    obtain ⟨U, hUl, hUopen, hUF⟩ := mem_nhds_iff.mp hU
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h U hUopen hUF)
    exact ⟨N, fun n hn ↦ by simpa [mem_openFBall_iff] using hUl (hN n hn)⟩

/-- Sequential Cauchyness in the `F`-ball sense coincides with Mathlib's uniform `CauchySeq`
under `WithSeminorms p`. -/
theorem isLCCauchySeq_iff_cauchySeq [UniformSpace X] [IsUniformAddGroup X] [Nonempty ι]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) (x : ℕ → X) :
    IsLCCauchySeq p x ↔ CauchySeq x := by
  have hbas : (𝓤 X).HasBasis (fun sr : Finset ι × ℝ ↦ sr.1.Nonempty ∧ 0 < sr.2)
      (fun sr ↦ (fun xy : X × X ↦ xy.2 - xy.1) ⁻¹' openFBall p sr.1 0 sr.2) := by
    have h0 : (𝓝 (0 : X)).HasBasis (fun sr : Finset ι × ℝ ↦ sr.1.Nonempty ∧ 0 < sr.2)
        (fun sr ↦ openFBall p sr.1 0 sr.2) := by
      refine ⟨fun U ↦ ?_⟩
      rw [mem_nhds_iff_openFBall hp 0 U]
      exact ⟨fun ⟨F, hF, r, hr, h⟩ ↦ ⟨⟨F, r⟩, ⟨hF, hr⟩, h⟩,
        fun ⟨⟨F, r⟩, ⟨hF, hr⟩, h⟩ ↦ ⟨F, hF, r, hr, h⟩⟩
    rw [uniformity_eq_comap_nhds_zero X]
    exact h0.comap (fun xy : X × X ↦ xy.2 - xy.1)
  rw [isLCCauchySeq_iff, CauchySeq, cauchy_iff]
  refine ⟨fun h ↦ ⟨inferInstance, fun U hU ↦ ?_⟩, fun ⟨_, h⟩ F hF ε hε ↦ ?_⟩
  · obtain ⟨⟨F, ε⟩, ⟨hF, hε⟩, hsub⟩ := hbas.mem_iff.mp hU
    obtain ⟨N, hN⟩ := h F hF ε hε
    refine ⟨x '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
    rintro ⟨a, b⟩ ⟨⟨n, hn, rfl⟩, ⟨m, hm, rfl⟩⟩
    exact hsub (by simpa [mem_openFBall_iff, sub_zero] using hN m hm n hn)
  · obtain ⟨s, hs, hsub⟩ := h _ (hbas.mem_of_mem (i := (F, ε)) ⟨hF, hε⟩)
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa [mem_openFBall_iff, sub_zero] using
      hsub (Set.mk_mem_prod (Set.mem_preimage.mp (hN n hn)) (Set.mem_preimage.mp (hN m hm)))

end SequentialEquivalences

section UnitBallsAndBanachAlaoglu

/-- The operator-norm unit ball `B₁(X, Y)` inside `X →Lₚₜ[𝕜] Y`. -/
def opUnitBall (𝕜 X Y : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Set (X →Lₚₜ[𝕜] Y) :=
  { T : X →Lₚₜ[𝕜] Y | ∀ x : X, ‖T x‖ ≤ ‖x‖ }

/-- Definitional unfolding of `LocallyConvex.opUnitBall`. -/
theorem opUnitBall_def (𝕜 X Y : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    opUnitBall 𝕜 X Y = { T : X →Lₚₜ[𝕜] Y | ∀ x : X, ‖T x‖ ≤ ‖x‖ } := rfl

@[simp, grind =]
theorem mem_opUnitBall_iff {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →Lₚₜ[𝕜] Y) :
    T ∈ opUnitBall 𝕜 X Y ↔ ∀ x : X, ‖T x‖ ≤ ‖x‖ := Iff.rfl

/-- The dual unit ball `X₁*` inside `WeakDual 𝕜 X`. -/
def dualUnitBall (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Set (WeakDual 𝕜 X) :=
  { u : WeakDual 𝕜 X | ∀ x : X, ‖u x‖ ≤ ‖x‖ }

/-- Definitional unfolding of `LocallyConvex.dualUnitBall`. -/
theorem dualUnitBall_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    dualUnitBall 𝕜 X = { u : WeakDual 𝕜 X | ∀ x : X, ‖u x‖ ≤ ‖x‖ } := rfl

@[simp, grind =]
theorem mem_dualUnitBall_iff {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (u : WeakDual 𝕜 X) :
    u ∈ dualUnitBall 𝕜 X ↔ ∀ x : X, ‖u x‖ ≤ ‖x‖ := Iff.rfl

/-- `dualUnitBall 𝕜 X` coincides with the preimage of `Metric.closedBall (0 : StrongDual 𝕜 X) 1`
under `WeakDual.toStrongDual`. -/
theorem dualUnitBall_eq_preimage_closedBall (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    dualUnitBall 𝕜 X = WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
  ext u
  rw [mem_dualUnitBall_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun h ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_, fun h x ↦ ?_⟩
  · simpa using h x
  · calc ‖u x‖ = ‖(WeakDual.toStrongDual u) x‖ := rfl
      _ ≤ ‖WeakDual.toStrongDual u‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg x)
      _ = ‖x‖ := one_mul _

/-- The operator-norm unit ball `B₁(H)` inside `H →WOT[𝕜] H`. -/
def hilbertOpUnitBall (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] : Set (H →WOT[𝕜] H) :=
  { T : H →WOT[𝕜] H | ∀ x : H, ‖T x‖ ≤ ‖x‖ }

/-- Definitional unfolding of `LocallyConvex.hilbertOpUnitBall`. -/
theorem hilbertOpUnitBall_def (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] :
    hilbertOpUnitBall 𝕜 H = { T : H →WOT[𝕜] H | ∀ x : H, ‖T x‖ ≤ ‖x‖ } := rfl

@[simp, grind =]
theorem mem_hilbertOpUnitBall_iff {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (T : H →WOT[𝕜] H) :
    T ∈ hilbertOpUnitBall 𝕜 H ↔ ∀ x : H, ‖T x‖ ≤ ‖x‖ := Iff.rfl

private lemma isOpen_openFBall {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p)
    (F : Finset ι) (y : E) (ε : ℝ) : IsOpen (openFBall p F y ε) := by
  classical
  have hgrp : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
  have hcont : Continuous fun x : E ↦ ∑ i ∈ F, p i (x - y) := by
    induction F using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i F hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((hp.continuous_seminorm i).comp (continuous_id.sub continuous_const)).add ih
  simpa [openFBall_def] using isOpen_lt hcont continuous_const

/-- Every nonempty compact subset of a locally convex space is totally bounded. -/
theorem isLCTotallyBounded_of_isCompact {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) {K : Set E}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) : IsLCTotallyBounded p K := by
  classical
  intro F _ ε hε
  let U : E → Set E := fun y ↦ openFBall p F y ε
  have hU_open : ∀ y : E, IsOpen (U y) := fun y ↦ isOpen_openFBall hp F y ε
  have hU_cov : K ⊆ ⋃ y ∈ K, U y := fun y hy ↦
    Set.mem_iUnion₂.mpr ⟨y, hy, mem_openFBall_self p F y hε⟩
  obtain ⟨t, htK, htf, htcov⟩ := hK_cpt.elim_finite_subcover_image (fun y _ ↦ hU_open y) hU_cov
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (htcov hx₀)
    exact ⟨y, hy⟩
  have htf_ne : htf.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := ht_ne
    exact ⟨y, htf.mem_toFinset.mpr hy⟩
  refine ⟨htf.toFinset, htf_ne, ?_, fun x hxK ↦ ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact htK
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (htcov hxK)
    exact ⟨y, htf.mem_toFinset.mpr hy, (mem_openFBall_iff p F y x ε).mp hxy⟩

/-- The weak-$^\ast$ dual unit ball `dualUnitBall 𝕜 X` is totally bounded relative to
`weakStarSeminormFamily 𝕜 X`. -/
theorem dualUnitBall_isLCTotallyBounded (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsLCTotallyBounded (weakStarSeminormFamily 𝕜 X) (dualUnitBall 𝕜 X) := by
  have hne : (dualUnitBall 𝕜 X).Nonempty := by
    rw [dualUnitBall_eq_preimage_closedBall]
    exact ⟨0, by simp⟩
  have hcpt : IsCompact (dualUnitBall 𝕜 X) := by
    rw [dualUnitBall_eq_preimage_closedBall]
    exact WeakDual.isCompact_closedBall 0 1
  exact isLCTotallyBounded_of_isCompact (withSeminorms_weakStarSeminormFamily 𝕜 X) hne hcpt

/-- The weak-$^\ast$ dual unit ball `dualUnitBall 𝕜 X` is sequentially complete relative to
`weakStarSeminormFamily 𝕜 X`. -/
theorem dualUnitBall_isLCSeqCompleteOn (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsLCSeqCompleteOn (weakStarSeminormFamily 𝕜 X) (dualUnitBall 𝕜 X) := by
  intro u hu hcauchy
  have hx_cauchy : ∀ x : X, CauchySeq fun n : ℕ ↦ u n x := by
    intro x
    let c : ℝ := ‖x‖ + 1
    have hc : 0 < c := by positivity
    let x' : Metric.closedBall (0 : X) 1 := ⟨((c⁻¹ : ℝ) : 𝕜) • x, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hc)]
      calc c⁻¹ * ‖x‖ ≤ c⁻¹ * c := by gcongr; dsimp [c]; linarith [norm_nonneg x]
        _ = 1 := inv_mul_cancel₀ hc.ne'⟩
    have hx_eq : x = (c : 𝕜) • (x' : X) := by
      change x = (c : 𝕜) • ((c⁻¹ : ℝ) : 𝕜) • x
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc.ne', RCLike.ofReal_one, one_smul]
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy {x'} (Finset.singleton_nonempty x') (ε / c) (div_pos hε hc)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1_raw := hN m hm n hn
    simp only [Finset.sum_singleton, weakStarSeminormFamily_apply] at h1_raw
    have h1 : ‖u m (x' : X) - u n (x' : X)‖ < ε / c := h1_raw
    have hux : ∀ k : ℕ, u k x = (c : 𝕜) • u k (x' : X) := fun k ↦ by
      conv_lhs => rw [hx_eq]
      rw [map_smul]
    have hdiff : u m x - u n x = (c : 𝕜) • (u m (x' : X) - u n (x' : X)) := by
      rw [hux m, hux n, ← smul_sub]
    rw [dist_eq_norm, hdiff, norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
    calc c * ‖u m (x' : X) - u n (x' : X)‖ < c * (ε / c) := mul_lt_mul_of_pos_left h1 hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  have hlim_ex : ∀ x : X, ∃ l : 𝕜, Tendsto (fun n : ℕ ↦ u n x) atTop (𝓝 l) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hx_cauchy x)
  choose lFun hlFun using hlim_ex
  let lLin : X →ₗ[𝕜] 𝕜 :=
    { toFun := lFun
      map_add' := fun x y ↦ tendsto_nhds_unique (hlFun (x + y)) (by
        simpa only [map_add] using (hlFun x).add (hlFun y))
      map_smul' := fun a x ↦ tendsto_nhds_unique (hlFun (a • x)) (by
        simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using
          tendsto_const_nhds.mul (hlFun x)) }
  let lStrong : StrongDual 𝕜 X := lLin.mkContinuous 1 fun x ↦ by
    have hle : ‖lFun x‖ ≤ ‖x‖ := le_of_tendsto (hlFun x).norm
      (Filter.Eventually.of_forall fun n ↦ hu n x)
    simpa [lLin] using hle
  let lWeak : WeakDual 𝕜 X := StrongDual.toWeakDual lStrong
  refine ⟨lWeak, fun x ↦ ?_, fun F hF ε hε ↦ ?_⟩
  · exact le_of_tendsto (hlFun x).norm (Filter.Eventually.of_forall fun n ↦ hu n x)
  · have hF_ev : ∀ x' ∈ F,
        ∃ N : ℕ, ∀ n ≥ N, ‖u n (x' : X) - lWeak (x' : X)‖ < ε / (F.card : ℝ) := by
      intro x' _
      have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
      have hlim : Tendsto (fun n : ℕ ↦ u n (x' : X)) atTop (𝓝 (lWeak (x' : X))) := hlFun (x' : X)
      have ht0 : Tendsto (fun n : ℕ ↦ u n (x' : X) - lWeak (x' : X)) atTop (𝓝 0) := by
        simpa using hlim.sub_const (lWeak (x' : X))
      have ht : Tendsto (fun n : ℕ ↦ ‖u n (x' : X) - lWeak (x' : X)‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp ht0
      exact Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (div_pos hε hcard)))
    choose N_of hN_of using fun x' (hx' : x' ∈ F) ↦ hF_ev x' hx'
    refine ⟨F.attach.sup fun x' ↦ N_of x'.1 x'.2, fun n hn ↦ ?_⟩
    have hterm : ∀ x' ∈ F, ‖u n (x' : X) - lWeak (x' : X)‖ < ε / (F.card : ℝ) := by
      intro x' hx'
      exact hN_of x' hx' n ((Finset.le_sup (f := fun y : { x' // x' ∈ F } ↦ N_of y.1 y.2)
        (Finset.mem_attach F ⟨x', hx'⟩)).trans hn)
    calc ∑ x' ∈ F, weakStarSeminormFamily 𝕜 X x' (u n - lWeak)
        = ∑ x' ∈ F, ‖u n (x' : X) - lWeak (x' : X)‖ := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          change ‖(u n - lWeak) (x' : X)‖ = ‖u n (x' : X) - lWeak (x' : X)‖
          rfl
      _ < ∑ _ ∈ F, (ε / (F.card : ℝ)) := Finset.sum_lt_sum_of_nonempty hF hterm
      _ = (F.card : ℝ) * (ε / (F.card : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ε := mul_div_cancel₀ ε (Nat.cast_pos.mpr hF.card_pos).ne'

/-- For a separable normed space `X`, the weak-$^\ast$ dual unit ball `X₁*` is sequentially
complete, totally bounded, compact, sequentially compact, and metrizable in `WeakDual 𝕜 X`. -/
theorem banachAlaoglu_dualUnitBall (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X] :
    IsLCSeqCompleteOn (weakStarSeminormFamily 𝕜 X) (dualUnitBall 𝕜 X) ∧
      IsLCTotallyBounded (weakStarSeminormFamily 𝕜 X) (dualUnitBall 𝕜 X) ∧
      IsCompact (dualUnitBall 𝕜 X) ∧
      IsSeqCompact (dualUnitBall 𝕜 X) ∧
      TopologicalSpace.MetrizableSpace (dualUnitBall 𝕜 X) := by
  have hcpt : IsCompact (dualUnitBall 𝕜 X) := by
    rw [dualUnitBall_eq_preimage_closedBall]
    exact WeakDual.isCompact_closedBall 0 1
  have hseq : IsSeqCompact (dualUnitBall 𝕜 X) := by
    rw [dualUnitBall_eq_preimage_closedBall]
    exact WeakDual.isSeqCompact_closedBall 𝕜 X 0 1
  have hmet : TopologicalSpace.MetrizableSpace (dualUnitBall 𝕜 X) :=
    WeakDual.metrizable_of_isCompact 𝕜 X (dualUnitBall 𝕜 X) hcpt
  exact ⟨dualUnitBall_isLCSeqCompleteOn 𝕜 X, dualUnitBall_isLCTotallyBounded 𝕜 X,
    hcpt, hseq, hmet⟩

end UnitBallsAndBanachAlaoglu

section RepresentationTheorems

/-- Weak$^\ast$ continuous linear functionals on `WeakDual 𝕜 X` are evaluations at points of
`X`. -/
theorem weakStar_continuous_linearFunctional_eq_eval {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (f : StrongDual 𝕜 (WeakDual 𝕜 X)) :
    ∃ x : X, ∀ u : WeakDual 𝕜 X, f u = u x := by
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing 𝕜 X) f
  exact ⟨x, fun u ↦ (DFunLike.congr_fun hx u).symm⟩

/-- Weak-operator continuous linear functionals on `H →WOT[𝕜] H` bounded by
`δ * ∑ k, ‖⟪ζ k, T (ξ k)⟫_𝕜‖` with linearly independent `ξ` and nonzero `ζ` are represented as
`∑ k, ⟪ζ k, T (x k)⟫_𝕜` with `x k ∈ 𝕜 ∙ ξ k`. -/
theorem wot_continuous_linearFunctional_rep {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {N : ℕ}
    (u : (H →WOT[𝕜] H) →L[𝕜] 𝕜) (δ : ℝ) (ξ ζ : Fin N → H)
    (hξ : LinearIndependent 𝕜 ξ) (hζ : ∀ k : Fin N, ζ k ≠ 0)
    (hbound : ∀ T : H →WOT[𝕜] H, ‖u T‖ ≤ δ * ∑ k : Fin N, ‖⟪ζ k, T (ξ k)⟫_𝕜‖) :
    ∃ x : Fin N → H, (∀ k : Fin N, x k ∈ 𝕜 ∙ ξ k) ∧
      ∀ T : H →WOT[𝕜] H, u T = ∑ k : Fin N, ⟪ζ k, T (x k)⟫_𝕜 := by
  let V : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range ξ)
  have hfin : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range ξ)
  have hcomp : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let b : Module.Basis (Fin N) 𝕜 V := Module.Basis.span hξ
  let φ : Fin N → (H →L[𝕜] 𝕜) := fun k ↦
    ((⟨b.coord k, (b.coord k).continuous_of_finiteDimensional⟩ : V →L[𝕜] 𝕜)).comp
      V.orthogonalProjectionOnto
  have hφ_apply : ∀ k j : Fin N, φ k (ξ j) = if k = j then 1 else 0 := by
    intro k j
    have hproj : V.orthogonalProjectionOnto (ξ j) = b j := by
      apply Subtype.ext
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Module.Basis.coe_span_apply,
        Submodule.starProjection_eq_self_iff]
      exact Submodule.subset_span ⟨j, rfl⟩
    change b.coord k (V.orthogonalProjectionOnto (ξ j)) = if k = j then 1 else 0
    rw [hproj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  let T_op : Fin N → (H →WOT[𝕜] H) := fun k ↦
    ContinuousLinearMapWOT.ofCLM (((‖ζ k‖ ^ 2 : ℝ)⁻¹ : 𝕜) • (φ k).smulRight (ζ k))
  have hT_inner : ∀ k j : Fin N, ⟪ζ j, T_op k (ξ j)⟫_𝕜 = if k = j then 1 else 0 := by
    intro k j
    have happly : T_op k (ξ j) =
        (((‖ζ k‖ ^ 2 : ℝ)⁻¹ : 𝕜) * φ k (ξ j)) • ζ k := by
      simp [T_op, smul_smul]
    rw [happly, inner_smul_right, hφ_apply k j]
    split_ifs with hkj
    · subst hkj
      rw [mul_one, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_inv,
        ← RCLike.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hζ k))),
        RCLike.ofReal_one]
    · simp
  refine ⟨fun k ↦ u (T_op k) • ξ k, fun k ↦ ?_, fun T ↦ ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · let S : H →WOT[𝕜] H := T - ∑ k : Fin N, ⟪ζ k, T (ξ k)⟫_𝕜 • T_op k
    have hS_zero : ∀ j : Fin N, ⟪ζ j, S (ξ j)⟫_𝕜 = 0 := by
      intro j
      have hS_sum : (∑ k : Fin N, ⟪ζ k, T (ξ k)⟫_𝕜 • T_op k) (ξ j) =
          ∑ k : Fin N, ⟪ζ k, T (ξ k)⟫_𝕜 • T_op k (ξ j) := by
        suffices ∀ s : Finset (Fin N), (∑ k ∈ s, ⟪ζ k, T (ξ k)⟫_𝕜 • T_op k) (ξ j) =
            ∑ k ∈ s, ⟪ζ k, T (ξ k)⟫_𝕜 • T_op k (ξ j) from this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMapWOT.add_apply,
            ContinuousLinearMapWOT.smul_apply, ih]
      have hS_eval : S (ξ j) = T (ξ j) - ∑ k : Fin N, ⟪ζ k, T (ξ k)⟫_𝕜 • T_op k (ξ j) := by
        change (T - ∑ k : Fin N, ⟪ζ k, T (ξ k)⟫_𝕜 • T_op k) (ξ j) = _
        rw [ContinuousLinearMapWOT.sub_apply, hS_sum]
      rw [hS_eval, inner_sub_right, inner_sum]
      simp_rw [inner_smul_right, hT_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    have huS : u S = 0 := by
      have hle : ‖u S‖ ≤ 0 := by
        calc ‖u S‖ ≤ δ * ∑ j : Fin N, ‖⟪ζ j, S (ξ j)⟫_𝕜‖ := hbound S
          _ = 0 := by simp [hS_zero]
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have huT : u T = ∑ k : Fin N, ⟪ζ k, T (ξ k)⟫_𝕜 * u (T_op k) := by
      have hsub : u T - u (∑ k : Fin N, ⟪ζ k, T (ξ k)⟫_𝕜 • T_op k) = 0 := by
        simpa [S] using huS
      rw [sub_eq_zero] at hsub
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [huT]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]

end RepresentationTheorems

end Papers.arxiv_2606_12746.LocallyConvex
