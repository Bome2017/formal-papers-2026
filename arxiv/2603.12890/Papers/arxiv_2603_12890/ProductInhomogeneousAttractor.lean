module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alamgir Hossain, "Study of attractors and
   fractal functions on the product spaces and Dimensional aspects", arXiv:2603.12890,
   https://arxiv.org/abs/2603.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.SelfSimilarDimension
public import PaperLib.MeasureTheory.Geometric.ProductDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Inhomogeneous Attractors on Product Spaces and Dimension Bounds

Formalization of Section 4 of Alamgir Hossain, *Study of attractors and
fractal functions on the product spaces and Dimensional aspects*, `arXiv:2603.12890v1`, under
standard Lean axioms.

## Main declarations

- `coordInhomOp`, `coordInhomBranchSet`, `contractingWith_coordInhomOp`, `coordInhomAttractor`,
  `coordOrbitalSet`, `coe_coordInhomAttractor_eq_orbital_union_attractor`: coordinate Hutchinson
  operator with condensation set $C$, its unique fixed point $F_C$, and $F_C = O \cup F_\emptyset$
  (Lemma `Rbhia`).
- `prodInhomBranchSet`, `prodInhomHutchinsonOp`, `iUnion_prodInhomBranchSet_eq_pi`,
  `prodInhomContractivity`, `contractingWith_prodInhomHutchinsonOp`, `prodInhomAttractor`,
  `prodInhomAttractorSet`, `prodInhomAttractor_eq_pi`, `prodInhomAttractor_eq_pi_orbital_union`:
  product inhomogeneous operator $T_\theta$, contractivity in $H_0$, and factorization
  $F_C = \prod_{k=1}^m F_{C_k} = \prod_{k=1}^m (O_k \cup F_k)$ (Theorem `rbiatt`).
- `cantorIccMap`, `cantorCondensationIcc`, `cantorProdBranch_zero_zero`,
  `cantorProdBranch_zero_one`, `cantorProdBranch_zero_two`, `cantorProdBranch_one_zero`,
  `cantorProdBranch_two_zero`: product middle-third Cantor IFS branch images on $[0, 1]^2$.
- `pairwise_disjoint_prodInhomBranch_iff`, `dimH_and_packingDim_prodInhomAttractor`,
  `upperBoxDim_prodInhomAttractor_le_sum`: branch disjointness equivalence (Lemma `tdict`) and
  Hausdorff, packing, and Euclidean upper box dimension bounds (Theorem `dotinha`).
-/

@[expose] public section

namespace Papers.arxiv_2603_12890

open Set Filter TopologicalSpace Metric MeasureTheory
open scoped NNReal ENNReal Topology

section CoordinateInhomogeneous

/-- Coordinate Hutchinson operator with condensation set $C$:
$W_{\theta}(B) = C \cup \bigcup_i w_i(B)$. -/
def coordInhomOp {ι Y : Type*} [Finite ι] [Nonempty ι] [TopologicalSpace Y]
    (w : ι → Y → Y) (hw : ∀ i, Continuous (w i)) (C B : NonemptyCompacts Y) :
    NonemptyCompacts Y :=
  C ⊔ Dynamics.hutchinsonOp w hw B

lemma coordInhomOp_def {ι Y : Type*} [Finite ι] [Nonempty ι] [TopologicalSpace Y]
    (w : ι → Y → Y) (hw : ∀ i, Continuous (w i)) (C B : NonemptyCompacts Y) :
    coordInhomOp w hw C B = C ⊔ Dynamics.hutchinsonOp w hw B := rfl

@[simp]
lemma coe_coordInhomOp {ι Y : Type*} [Finite ι] [Nonempty ι] [TopologicalSpace Y]
    (w : ι → Y → Y) (hw : ∀ i, Continuous (w i)) (C B : NonemptyCompacts Y) :
    (coordInhomOp w hw C B : Set Y) = (C : Set Y) ∪ ⋃ i : ι, w i '' (B : Set Y) := by
  simp [coordInhomOp, Dynamics.coe_hutchinsonOp]

/-- Branch image $w_i(B)$ for $i \in \{0, 1, \ldots, N\}$, where $i = 0$ selects $C$ and
$i = i' + 1$ selects $w_{i'}(B)$. -/
def coordInhomBranchSet {Y : Type*} [TopologicalSpace Y] {N : ℕ} (w : Fin N → Y → Y)
    (C : NonemptyCompacts Y) (i : Fin (N + 1)) (B : Set Y) : Set Y :=
  Fin.cases (C : Set Y) (fun i' ↦ w i' '' B) i

lemma coordInhomBranchSet_zero {Y : Type*} [TopologicalSpace Y] {N : ℕ} (w : Fin N → Y → Y)
    (C : NonemptyCompacts Y) (B : Set Y) : coordInhomBranchSet w C 0 B = (C : Set Y) := rfl

lemma coordInhomBranchSet_succ {Y : Type*} [TopologicalSpace Y] {N : ℕ} (w : Fin N → Y → Y)
    (C : NonemptyCompacts Y) (i : Fin N) (B : Set Y) :
    coordInhomBranchSet w C i.succ B = w i '' B := rfl

lemma coe_coordInhomOp_eq_iUnion_fin {Y : Type*} [TopologicalSpace Y] {N : ℕ} [NeZero N]
    (w : Fin N → Y → Y) (hw : ∀ i, Continuous (w i)) (C B : NonemptyCompacts Y) :
    (coordInhomOp w hw C B : Set Y) =
      ⋃ i : Fin (N + 1), coordInhomBranchSet w C i (B : Set Y) := by
  ext x; simp only [coe_coordInhomOp, mem_union, mem_iUnion]
  exact ⟨by rintro (hx | ⟨i, hx⟩); exacts [⟨0, hx⟩, ⟨i.succ, hx⟩],
    fun ⟨i, hx⟩ ↦ Fin.cases Or.inl (fun i' hx' ↦ Or.inr ⟨i', hx'⟩) i hx⟩

private lemma edist_sup_left_le {Y : Type*} [EMetricSpace Y] (C A B : NonemptyCompacts Y) :
    edist (C ⊔ A) (C ⊔ B) ≤ edist A B :=
  hausdorffEDist_union_le.trans (max_le (by simp) le_rfl)

/-- Contractivity of the coordinate Hutchinson operator with condensation set $C$. -/
theorem contractingWith_coordInhomOp {ι Y : Type*} [Finite ι] [Nonempty ι] [MetricSpace Y]
    {r : ℝ≥0} {w : ι → Y → Y} (hr : Dynamics.IsHyperbolicIFSWith r w)
    (C : NonemptyCompacts Y) : ContractingWith r (coordInhomOp w hr.continuous C) :=
  ⟨hr.1, fun A B ↦
    (edist_sup_left_le C _ _).trans ((Dynamics.lipschitzWith_hutchinsonOp hr).edist_le_mul A B)⟩

/-- The unique inhomogeneous attractor $F_C$ of a hyperbolic IFS with condensation set $C$. -/
noncomputable def coordInhomAttractor {ι Y : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) : NonemptyCompacts Y :=
  (contractingWith_coordInhomOp hr C).fixedPoint _

theorem coordInhomOp_coordInhomAttractor {ι Y : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    coordInhomOp w hr.continuous C (coordInhomAttractor hr C) = coordInhomAttractor hr C :=
  (contractingWith_coordInhomOp hr C).fixedPoint_isFixedPt

theorem eq_coordInhomAttractor_of_fixedPoint {ι Y : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C B : NonemptyCompacts Y)
    (hB : coordInhomOp w hr.continuous C B = B) : B = coordInhomAttractor hr C :=
  (contractingWith_coordInhomOp hr C).fixedPoint_unique hB

theorem tendsto_iterate_coordInhomOp {ι Y : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C B₀ : NonemptyCompacts Y) :
    Tendsto (fun n ↦ (coordInhomOp w hr.continuous C)^[n] B₀) atTop
      (𝓝 (coordInhomAttractor hr C)) :=
  (contractingWith_coordInhomOp hr C).tendsto_iterate_fixedPoint B₀

/-- Orbital set $O = C \cup \bigcup_{n \ge 1} W^n(C)$ generated by iterating the IFS on $C$. -/
def coordOrbitalSet {ι Y : Type*} [TopologicalSpace Y] (w : ι → Y → Y)
    (C : NonemptyCompacts Y) : Set Y :=
  ⋃ n : ℕ, (Dynamics.setHutchinsonOp w)^[n] (C : Set Y)

lemma coordOrbitalSet_def {ι Y : Type*} [TopologicalSpace Y] (w : ι → Y → Y)
    (C : NonemptyCompacts Y) :
    coordOrbitalSet w C = ⋃ n : ℕ, (Dynamics.setHutchinsonOp w)^[n] (C : Set Y) := rfl

lemma mem_coordOrbitalSet_iff {ι Y : Type*} [TopologicalSpace Y] (w : ι → Y → Y)
    (C : NonemptyCompacts Y) (x : Y) :
    x ∈ coordOrbitalSet w C ↔ ∃ n : ℕ, x ∈ (Dynamics.setHutchinsonOp w)^[n] (C : Set Y) :=
  mem_iUnion

lemma subset_coordOrbitalSet {ι Y : Type*} [TopologicalSpace Y] (w : ι → Y → Y)
    (C : NonemptyCompacts Y) : (C : Set Y) ⊆ coordOrbitalSet w C :=
  subset_iUnion (fun n : ℕ ↦ (Dynamics.setHutchinsonOp w)^[n] (C : Set Y)) 0

lemma iterate_hutchinsonOp_coe {ι Y : Type*} [Finite ι] [Nonempty ι] [TopologicalSpace Y]
    (w : ι → Y → Y) (hw : ∀ i, Continuous (w i)) (C : NonemptyCompacts Y) (n : ℕ) :
    (((Dynamics.hutchinsonOp w hw)^[n] C : NonemptyCompacts Y) : Set Y) =
      (Dynamics.setHutchinsonOp w)^[n] (C : Set Y) := by
  induction n generalizing C with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      Dynamics.coe_hutchinsonOp_eq_setHutchinsonOp]

private lemma iterate_coordInhomOp_coe {ι Y : Type*} [Finite ι] [Nonempty ι]
    [TopologicalSpace Y] (w : ι → Y → Y) (hw : ∀ i, Continuous (w i))
    (C : NonemptyCompacts Y) (n : ℕ) :
    (((coordInhomOp w hw C)^[n] C : NonemptyCompacts Y) : Set Y) =
      ⋃ k ≤ n, (Dynamics.setHutchinsonOp w)^[k] (C : Set Y) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_coordInhomOp, ih, ← Dynamics.setHutchinsonOp_apply]
    ext x
    simp only [mem_union, mem_iUnion, Dynamics.mem_setHutchinsonOp_iff, exists_prop,
      Nat.le_succ_iff]
    refine ⟨?_, ?_⟩
    · rintro (hxC | ⟨i, y, ⟨k, hkn, hy⟩, rfl⟩)
      · exact ⟨0, Or.inl (Nat.zero_le _), hxC⟩
      · refine ⟨k + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Dynamics.mem_setHutchinsonOp_iff.mpr ⟨i, y, hy, rfl⟩
    · rintro ⟨k, hkn | rfl, hx⟩
      · rcases k with _ | k
        · exact Or.inl hx
        · rw [Function.iterate_succ_apply'] at hx
          rcases Dynamics.mem_setHutchinsonOp_iff.mp hx with ⟨i, y, hy, rfl⟩
          exact Or.inr ⟨i, y, ⟨k, by omega, hy⟩, rfl⟩
      · rw [Function.iterate_succ_apply'] at hx
        rcases Dynamics.mem_setHutchinsonOp_iff.mp hx with ⟨i, y, hy, rfl⟩
        exact Or.inr ⟨i, y, ⟨n, le_rfl, hy⟩, rfl⟩

/-- Decomposition of the inhomogeneous attractor into the orbital set and the homogeneous
attractor: $F_C = O \cup F_\emptyset$ (Lemma `Rbhia`). -/
theorem coe_coordInhomAttractor_eq_orbital_union_attractor {ι Y : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    (coordInhomAttractor hr C : Set Y) = coordOrbitalSet w C ∪ (hr.attractor : Set Y) := by
  apply Subset.antisymm
  · intro x hx
    have htend := Metric.tendsto_nhds.mp (tendsto_iterate_coordInhomOp hr C C)
    have hstep : ∀ m : ℕ, ∃ n : ℕ,
        dist (coordInhomAttractor hr C) ((coordInhomOp w hr.continuous C)^[n] C) <
          1 / ((m : ℝ) + 1) := fun m ↦ by
      obtain ⟨n, hn⟩ := (htend (1 / ((m : ℝ) + 1)) (by positivity)).exists
      exact ⟨n, by rwa [dist_comm] at hn⟩
    choose N hN using hstep
    have hpt : ∀ m : ℕ, ∃ y ∈ (((coordInhomOp w hr.continuous C)^[N m] C :
        NonemptyCompacts Y) : Set Y), dist x y < 1 / ((m : ℝ) + 1) := fun m ↦
      (Metric.infDist_lt_iff ((coordInhomOp w hr.continuous C)^[N m] C).nonempty).mp
        ((Metric.infDist_le_hausdorffDist_of_mem hx
          (edist_ne_top _ ((coordInhomOp w hr.continuous C)^[N m] C))).trans_lt (hN m))
    choose y hy_mem hy_dist using hpt
    have hy_lim : Tendsto y atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      filter_upwards [Filter.eventually_ge_atTop M] with m hm; rw [dist_comm]
      have hm1 : (1 : ℝ) / ε < (m : ℝ) + 1 := by
        have : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
      exact (hy_dist m).trans (by
        rw [div_lt_iff₀ (by positivity)]; have h1 := (div_lt_iff₀ hε).mp hm1; linarith)
    have hk_ex : ∀ m : ℕ, ∃ k ≤ N m, y m ∈ (Dynamics.setHutchinsonOp w)^[k] (C : Set Y) := by
      intro m; have hmem := hy_mem m; rw [iterate_coordInhomOp_coe] at hmem
      simpa only [mem_iUnion, exists_prop] using hmem
    choose k _ hk_mem using hk_ex
    by_cases hbdd : ∃ K : ℕ, ∀ m : ℕ, k m ≤ K
    · rcases hbdd with ⟨K, hK⟩
      have hxK : x ∈ (((coordInhomOp w hr.continuous C)^[K] C :
          NonemptyCompacts Y) : Set Y) :=
        ((coordInhomOp w hr.continuous C)^[K] C).isCompact.isClosed.mem_of_tendsto hy_lim
          (Filter.Eventually.of_forall fun m ↦ by
            rw [iterate_coordInhomOp_coe]
            exact mem_iUnion.mpr ⟨k m, mem_iUnion.mpr ⟨hK m, hk_mem m⟩⟩)
      rw [iterate_coordInhomOp_coe] at hxK
      rcases mem_iUnion.mp hxK with ⟨j, hj⟩; rcases mem_iUnion.mp hj with ⟨_, hxj⟩
      exact Or.inl (mem_iUnion.mpr ⟨j, hxj⟩)
    · push Not at hbdd
      have hstep_seq : ∀ (j m₀ : ℕ), ∃ m > m₀, j ≤ k m := fun j m₀ ↦ by
        obtain ⟨m, hm⟩ := hbdd ((Finset.range (m₀ + 1)).sup k + j + 1)
        refine ⟨m, ?_, by omega⟩; by_contra hle
        have := Finset.le_sup (f := k) (Finset.mem_range.mpr (by omega : m < m₀ + 1)); omega
      choose next hnext_gt hnext_le using hstep_seq
      let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun j prev ↦ next (j + 1) prev)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ hnext_gt (j + 1) (φ j)
      have hφ_ge : ∀ j, j ≤ k (φ j) := fun j ↦ by
        cases j with | zero => exact hnext_le 0 0 | succ j => exact hnext_le (j + 1) (φ j)
      have htend_hom : Tendsto (fun j ↦ (Dynamics.hutchinsonOp w hr.continuous)^[k (φ j)] C)
          atTop (𝓝 hr.attractor) := by
        rw [hr.attractor_eq]
        exact (Dynamics.tendsto_iterate_hutchinsonOp hr.isHyperbolicIFS C).comp
          (tendsto_atTop_mono hφ_ge tendsto_id)
      have hinf_lim : Tendsto (fun j ↦ Metric.infDist (y (φ j)) (hr.attractor : Set Y))
          atTop (𝓝 0) := by
        rw [hr.attractor_eq]
        refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun j ↦ ?_)
          (by simpa using tendsto_iff_dist_tendsto_zero.mp htend_hom)
        rw [TopologicalSpace.NonemptyCompacts.dist_eq]
        have hmem_iter : y (φ j) ∈
            (((Dynamics.hutchinsonOp w hr.continuous)^[k (φ j)] C :
              NonemptyCompacts Y) : Set Y) := by
          rw [iterate_hutchinsonOp_coe]; exact hk_mem (φ j)
        have htop : hausdorffEDist
            (((Dynamics.hutchinsonOp w hr.continuous)^[k (φ j)] C :
              NonemptyCompacts Y) : Set Y)
            (hr.isHyperbolicIFS.attractor : Set Y) ≠ ⊤ := by
          rw [← TopologicalSpace.NonemptyCompacts.edist_eq]; exact edist_ne_top _ _
        exact Metric.infDist_le_hausdorffDist_of_mem hmem_iter htop
      have hinf_zero : Metric.infDist x (hr.attractor : Set Y) = 0 := by
        refine le_antisymm ?_ Metric.infDist_nonneg
        have hlim0 := ((tendsto_iff_dist_tendsto_zero.mp (hy_lim.comp hφ_mono.tendsto_atTop)).congr
          fun j ↦ dist_comm _ _).add hinf_lim
        rw [add_zero] at hlim0
        refine ge_of_tendsto' hlim0 fun j ↦ ?_
        rw [add_comm]; exact Metric.infDist_le_infDist_add_dist
      exact Or.inr ((hr.attractor.isCompact.isClosed.mem_iff_infDist_zero
        hr.attractor.nonempty).mpr hinf_zero)
  · refine union_subset (iUnion_subset fun n ↦ ?_) ?_
    · induction n with
      | zero =>
        rw [Function.iterate_zero_apply, ← coordInhomOp_coordInhomAttractor hr C, coe_coordInhomOp]
        exact subset_union_left
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← coordInhomOp_coordInhomAttractor hr C,
          coe_coordInhomOp, ← Dynamics.setHutchinsonOp_apply]
        exact (Dynamics.setHutchinsonOp_mono ih).trans subset_union_right
    · rw [hr.attractor_eq]
      exact Dynamics.attractor_le_of_hutchinsonOp_le hr.isHyperbolicIFS
        (le_sup_right.trans_eq (coordInhomOp_coordInhomAttractor hr C))

end CoordinateInhomogeneous

section ProductInhomogeneous

/-- Product inhomogeneous branch set $T_{i_1 \dots i_m}(B) = \prod_{k=1}^m w_{k, i_k}(B_k)$
embedded into `PiLp 2 X`, where $i_k = 0$ selects $C_k$ and $i_k = i' + 1$ selects
$w_{k, i'}(B_k)$. -/
def prodInhomBranchSet {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {N : Fin m → ℕ} (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (C : ∀ k : Fin m, NonemptyCompacts (X k))
    (idx : ∀ k : Fin m, Fin (N k + 1)) (B : ∀ k : Fin m, Set (X k)) : Set (PiLp 2 X) :=
  (WithLp.equiv 2 (∀ k, X k)).symm ''
    Set.univ.pi (fun k ↦ Fin.cases (C k : Set (X k)) (fun i ↦ w k i '' B k) (idx k))

lemma mem_prodInhomBranchSet_iff {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {N : Fin m → ℕ} (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (C : ∀ k : Fin m, NonemptyCompacts (X k))
    (idx : ∀ k : Fin m, Fin (N k + 1)) (B : ∀ k : Fin m, Set (X k)) (x : PiLp 2 X) :
    x ∈ prodInhomBranchSet w C idx B ↔
      ∀ k : Fin m, x.ofLp k ∈ coordInhomBranchSet (w k) (C k) (idx k) (B k) := by
  simp only [prodInhomBranchSet, coordInhomBranchSet, mem_image, Set.mem_pi, mem_univ,
    forall_true_left]
  exact ⟨by rintro ⟨y, hy, rfl⟩ k; exact hy k, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩

/-- Product inhomogeneous Hutchinson operator $T_\theta$ acting on the product hyperspace
`PiLp 2 (fun k ↦ NonemptyCompacts (X k))`. -/
def prodInhomHutchinsonOp {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {N : Fin m → ℕ} [∀ k, NeZero (N k)]
    (w : ∀ k : Fin m, Fin (N k) → X k → X k) (hw : ∀ k i, Continuous (w k i))
    (C : ∀ k : Fin m, NonemptyCompacts (X k))
    (B : PiLp 2 (fun k ↦ NonemptyCompacts (X k))) :
    PiLp 2 (fun k ↦ NonemptyCompacts (X k)) :=
  WithLp.toLp 2 fun k ↦ coordInhomOp (w k) (hw k) (C k) (B.ofLp k)

@[simp]
lemma prodInhomHutchinsonOp_ofLp {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {N : Fin m → ℕ} [∀ k, NeZero (N k)]
    (w : ∀ k : Fin m, Fin (N k) → X k → X k) (hw : ∀ k i, Continuous (w k i))
    (C : ∀ k : Fin m, NonemptyCompacts (X k))
    (B : PiLp 2 (fun k ↦ NonemptyCompacts (X k))) (k : Fin m) :
    (prodInhomHutchinsonOp w hw C B).ofLp k = coordInhomOp (w k) (hw k) (C k) (B.ofLp k) := rfl

/-- Union formula $T_\theta(B) = \bigcup_{i_1 \dots i_m} T_{i_1 \dots i_m}(B) =
\prod_{k=1}^m W_{\theta, k}(B_k)$. -/
theorem iUnion_prodInhomBranchSet_eq_pi {m : ℕ} {X : Fin m → Type*}
    [∀ k, TopologicalSpace (X k)] {N : Fin m → ℕ} [∀ k, NeZero (N k)]
    (w : ∀ k : Fin m, Fin (N k) → X k → X k) (hw : ∀ k i, Continuous (w k i))
    (C : ∀ k : Fin m, NonemptyCompacts (X k))
    (B : PiLp 2 (fun k ↦ NonemptyCompacts (X k))) :
    (⋃ idx : ∀ k : Fin m, Fin (N k + 1),
      prodInhomBranchSet w C idx (fun k ↦ (B.ofLp k : Set (X k)))) =
    (WithLp.equiv 2 (∀ k, X k)).symm ''
      Set.univ.pi (fun k ↦ (coordInhomOp (w k) (hw k) (C k) (B.ofLp k) : Set (X k))) := by
  ext x
  simp only [mem_iUnion, mem_prodInhomBranchSet_iff, mem_image, Set.mem_pi, mem_univ,
    forall_true_left, coe_coordInhomOp_eq_iUnion_fin]
  exact ⟨by rintro ⟨idx, hx⟩; exact ⟨x.ofLp, fun k ↦ ⟨idx k, hx k⟩, rfl⟩,
    by rintro ⟨y, hy, rfl⟩; choose idx hidx using hy; exact ⟨idx, hidx⟩⟩

/-- Product contractivity factor $c = \max_k r_k < 1$ for $T_\theta$ with respect to the
product Hausdorff metric $H_0$. -/
def prodInhomContractivity {m : ℕ} (r : Fin m → ℝ≥0) : ℝ≥0 := Finset.univ.sup r

lemma prodInhomContractivity_lt_one {m : ℕ} {r : Fin m → ℝ≥0} (hr : ∀ k, r k < 1) :
    prodInhomContractivity r < 1 :=
  (Finset.sup_lt_iff zero_lt_one).mpr fun k _ ↦ hr k

/-- $T_\theta$ is a contraction on `PiLp 2 (fun k ↦ NonemptyCompacts (X k))` with respect to
the $\ell^2$ product Hausdorff metric $H_0$. -/
theorem contractingWith_prodInhomHutchinsonOp {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] {N : Fin m → ℕ} [∀ k, NeZero (N k)]
    {r : Fin m → ℝ≥0} {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k, Dynamics.IsHyperbolicIFSWith (r k) (w k))
    (C : ∀ k : Fin m, NonemptyCompacts (X k)) :
    ContractingWith (prodInhomContractivity r)
      (prodInhomHutchinsonOp w (fun k ↦ (hr k).continuous) C) := by
  refine ⟨prodInhomContractivity_lt_one fun k ↦ (hr k).1, fun A B ↦ ?_⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [PiLp.edist_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    PiLp.edist_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), h2]
  have hsum :
      (∑ k : Fin m,
        edist ((prodInhomHutchinsonOp w (fun k ↦ (hr k).continuous) C A).ofLp k)
          ((prodInhomHutchinsonOp w (fun k ↦ (hr k).continuous) C B).ofLp k) ^ (2 : ℝ)) ≤
      (prodInhomContractivity r : ℝ≥0∞) ^ (2 : ℝ) *
        ∑ k : Fin m, edist (A.ofLp k) (B.ofLp k) ^ (2 : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le := ((contractingWith_coordInhomOp (hr k) (C k)).2.edist_le_mul (A.ofLp k)
      (B.ofLp k)).trans (mul_le_mul_of_nonneg_right
        (ENNReal.coe_le_coe.mpr (Finset.le_sup (f := r) (Finset.mem_univ k))) zero_le)
    exact (ENNReal.rpow_le_rpow hk_le (by norm_num)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
  refine (ENNReal.rpow_le_rpow hsum (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num

/-- The unique inhomogeneous product attractor tuple in
`PiLp 2 (fun k ↦ NonemptyCompacts (X k))`. -/
noncomputable def prodInhomAttractor {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)]
    {N : Fin m → ℕ} [∀ k, NeZero (N k)] {r : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k, Dynamics.IsHyperbolicIFSWith (r k) (w k))
    (C : ∀ k : Fin m, NonemptyCompacts (X k)) : PiLp 2 (fun k ↦ NonemptyCompacts (X k)) :=
  have : Nonempty (PiLp 2 (fun k ↦ NonemptyCompacts (X k))) := ⟨WithLp.toLp 2 C⟩
  (contractingWith_prodInhomHutchinsonOp hr C).fixedPoint _

theorem prodInhomAttractor_ofLp {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)] [∀ k, Nonempty (X k)]
    {N : Fin m → ℕ} [∀ k, NeZero (N k)] {r : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k, Dynamics.IsHyperbolicIFSWith (r k) (w k))
    (C : ∀ k : Fin m, NonemptyCompacts (X k)) (k : Fin m) :
    (prodInhomAttractor hr C).ofLp k = coordInhomAttractor (hr k) (C k) := by
  have : Nonempty (PiLp 2 (fun k ↦ NonemptyCompacts (X k))) := ⟨WithLp.toLp 2 C⟩
  have hfix : prodInhomHutchinsonOp w (fun k ↦ (hr k).continuous) C
      (WithLp.toLp 2 fun k ↦ coordInhomAttractor (hr k) (C k)) =
      WithLp.toLp 2 fun k ↦ coordInhomAttractor (hr k) (C k) :=
    PiLp.ext fun j ↦ coordInhomOp_coordInhomAttractor (hr j) (C j)
  exact congrArg (fun z ↦ z.ofLp k)
    ((contractingWith_prodInhomHutchinsonOp hr C).fixedPoint_unique hfix).symm

/-- The inhomogeneous product attractor $F_C \subseteq \prod_{k=1}^m X_k$ realized as a
subset of `PiLp 2 X`. -/
noncomputable def prodInhomAttractorSet {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)]
    {N : Fin m → ℕ} [∀ k, NeZero (N k)] {r : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k, Dynamics.IsHyperbolicIFSWith (r k) (w k))
    (C : ∀ k : Fin m, NonemptyCompacts (X k)) : Set (PiLp 2 X) :=
  (WithLp.equiv 2 (∀ k, X k)).symm ''
    Set.univ.pi (fun k ↦ ((prodInhomAttractor hr C).ofLp k : Set (X k)))

/-- Factorization of the inhomogeneous product attractor as $F_C = \prod_{k=1}^m F_{C_k}$
(Theorem `rbiatt`, first equality). -/
theorem prodInhomAttractor_eq_pi {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)] [∀ k, Nonempty (X k)]
    {N : Fin m → ℕ} [∀ k, NeZero (N k)] {r : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k, Dynamics.IsHyperbolicIFSWith (r k) (w k))
    (C : ∀ k : Fin m, NonemptyCompacts (X k)) :
    prodInhomAttractorSet hr C =
      (WithLp.equiv 2 (∀ k, X k)).symm ''
        Set.univ.pi (fun k ↦ (coordInhomAttractor (hr k) (C k) : Set (X k))) := by
  simp [prodInhomAttractorSet, prodInhomAttractor_ofLp]

/-- Orbital-set factorization $F_C = \prod_{k=1}^m (O_k \cup F_k)$ (Theorem `rbiatt`,
second equality). -/
theorem prodInhomAttractor_eq_pi_orbital_union {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)] [∀ k, Nonempty (X k)]
    {N : Fin m → ℕ} [∀ k, NeZero (N k)] {r : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k, Dynamics.IsHyperbolicIFSWith (r k) (w k))
    (C : ∀ k : Fin m, NonemptyCompacts (X k)) :
    prodInhomAttractorSet hr C =
      (WithLp.equiv 2 (∀ k, X k)).symm ''
        Set.univ.pi (fun k ↦ coordOrbitalSet (w k) (C k) ∪ ((hr k).attractor : Set (X k))) := by
  rw [prodInhomAttractor_eq_pi]; congr 1 with y
  simp [coe_coordInhomAttractor_eq_orbital_union_attractor]

end ProductInhomogeneous

section CantorProductExample

/-- Middle-third Cantor IFS maps $w_1(x) = x / 3$ and $w_2(x) = x / 3 + 2 / 3$ restricted to
$X_k = [0, 1]$. -/
noncomputable def cantorIccMap (_k : Fin 2) (i : Fin 2) (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 / 3 : ℝ) * x.1 + if i = 0 then 0 else (2 / 3 : ℝ), by
    rcases x with ⟨x, hx0, hx1⟩
    fin_cases i <;> simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero] <;>
      constructor <;> linarith⟩

lemma cantorIccMap_zero_val (k : Fin 2) (x : Icc (0 : ℝ) 1) :
    (cantorIccMap k 0 x).1 = x.1 / 3 := by simp [cantorIccMap]; ring

lemma cantorIccMap_one_val (k : Fin 2) (x : Icc (0 : ℝ) 1) :
    (cantorIccMap k 1 x).1 = x.1 / 3 + 2 / 3 := by simp [cantorIccMap]; ring

theorem isHyperbolicIFSWith_cantorIccMap (k : Fin 2) :
    Dynamics.IsHyperbolicIFSWith (1 / 3 : ℝ≥0) (cantorIccMap k) := by
  refine Dynamics.isHyperbolicIFSWith_of_dist_le (by norm_num) (by norm_num) fun i x y ↦ ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  fin_cases i <;> simp only [cantorIccMap, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte]
  all_goals
    have hd : ∀ a : ℝ, (1 / 3 : ℝ) * x.1 + a - ((1 / 3 : ℝ) * y.1 + a) =
        (1 / 3 : ℝ) * (x.1 - y.1) := fun _ ↦ by ring
    rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]; norm_num

/-- Condensation set $C_k = [4/9, 5/9] \subseteq [0, 1]$ for the Cantor product example. -/
def cantorCondensationIcc (_k : Fin 2) : NonemptyCompacts (Icc (0 : ℝ) 1) :=
  ⟨⟨{x : Icc (0 : ℝ) 1 | x.1 ∈ Icc (4 / 9 : ℝ) (5 / 9)},
    (isClosed_Icc.preimage continuous_subtype_val).isCompact⟩,
   ⟨⟨4 / 9, by norm_num, by norm_num⟩, by simp; norm_num⟩⟩

private lemma image_cantorIccMap_zero_univ (k : Fin 2) :
    cantorIccMap k 0 '' (univ : Set (Icc (0 : ℝ) 1)) =
      {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc (0 : ℝ) (1 / 3)} := by
  ext ⟨y, hy0, hy1⟩
  simp only [mem_image, mem_univ, true_and, Set.mem_ofPred_eq, mem_Icc, Subtype.ext_iff,
    cantorIccMap_zero_val]
  exact ⟨by rintro ⟨⟨x, hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
    by rintro ⟨hy0', hy1'⟩; exact ⟨⟨3 * y, by linarith, by linarith⟩, by ring⟩⟩

private lemma image_cantorIccMap_one_univ (k : Fin 2) :
    cantorIccMap k 1 '' (univ : Set (Icc (0 : ℝ) 1)) =
      {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc (2 / 3 : ℝ) 1} := by
  ext ⟨y, hy0, hy1⟩
  simp only [mem_image, mem_univ, true_and, Set.mem_ofPred_eq, mem_Icc, Subtype.ext_iff,
    cantorIccMap_one_val]
  exact ⟨by rintro ⟨⟨x, hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
    by rintro ⟨hy0', hy1'⟩; exact ⟨⟨3 * y - 2, by linarith, by linarith⟩, by ring⟩⟩

/-- Projection of a subset of `[0, 1] × [0, 1]` in `PiLp 2` to `ℝ × ℝ`. -/
def cantorSquareImage (S : Set (PiLp 2 (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1))) : Set (ℝ × ℝ) :=
  (fun x : PiLp 2 (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) ↦ ((x.ofLp 0).1, (x.ofLp 1).1)) '' S

private lemma cantorSquareImage_branch (idx : Fin 2 → Fin 3) (A₀ A₁ : Set ℝ)
    (hA₀ : A₀ ⊆ Icc 0 1) (hA₁ : A₁ ⊆ Icc 0 1)
    (h0 : coordInhomBranchSet (cantorIccMap 0) (cantorCondensationIcc 0) (idx 0) univ =
      {x : Icc (0 : ℝ) 1 | x.1 ∈ A₀})
    (h1 : coordInhomBranchSet (cantorIccMap 1) (cantorCondensationIcc 1) (idx 1) univ =
      {x : Icc (0 : ℝ) 1 | x.1 ∈ A₁}) :
    cantorSquareImage (prodInhomBranchSet cantorIccMap cantorCondensationIcc idx
      (fun _ ↦ univ)) = A₀ ×ˢ A₁ := by
  ext ⟨u, v⟩
  simp only [cantorSquareImage, mem_image, mem_prodInhomBranchSet_iff, Fin.forall_fin_two,
    h0, h1, Set.mem_ofPred_eq, mem_prod, Prod.mk.injEq]
  exact ⟨by rintro ⟨x, ⟨hu, hv⟩, rfl, rfl⟩; exact ⟨hu, hv⟩,
    fun ⟨hu, hv⟩ ↦ ⟨WithLp.toLp 2 (![⟨u, hA₀ hu⟩, ⟨v, hA₁ hv⟩]), ⟨hu, hv⟩, rfl, rfl⟩⟩

/-- Branch image $T_{00}(X) = [4/9, 5/9] \times [4/9, 5/9]$. -/
theorem cantorProdBranch_zero_zero :
    cantorSquareImage (prodInhomBranchSet cantorIccMap cantorCondensationIcc ![0, 0]
      (fun _ ↦ univ)) = Icc (4 / 9 : ℝ) (5 / 9) ×ˢ Icc (4 / 9 : ℝ) (5 / 9) :=
  cantorSquareImage_branch ![0, 0] _ _ (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num)) rfl rfl

/-- Branch image $T_{01}(X) = [4/9, 5/9] \times [0, 1/3]$. -/
theorem cantorProdBranch_zero_one :
    cantorSquareImage (prodInhomBranchSet cantorIccMap cantorCondensationIcc ![0, 1]
      (fun _ ↦ univ)) = Icc (4 / 9 : ℝ) (5 / 9) ×ˢ Icc (0 : ℝ) (1 / 3) :=
  cantorSquareImage_branch ![0, 1] _ _ (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num)) rfl (image_cantorIccMap_zero_univ 1)

/-- Branch image $T_{02}(X) = [4/9, 5/9] \times [2/3, 1]$. -/
theorem cantorProdBranch_zero_two :
    cantorSquareImage (prodInhomBranchSet cantorIccMap cantorCondensationIcc ![0, 2]
      (fun _ ↦ univ)) = Icc (4 / 9 : ℝ) (5 / 9) ×ˢ Icc (2 / 3 : ℝ) 1 :=
  cantorSquareImage_branch ![0, 2] _ _ (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num)) rfl (image_cantorIccMap_one_univ 1)

/-- Branch image $T_{10}(X) = [0, 1/3] \times [4/9, 5/9]$. -/
theorem cantorProdBranch_one_zero :
    cantorSquareImage (prodInhomBranchSet cantorIccMap cantorCondensationIcc ![1, 0]
      (fun _ ↦ univ)) = Icc (0 : ℝ) (1 / 3) ×ˢ Icc (4 / 9 : ℝ) (5 / 9) :=
  cantorSquareImage_branch ![1, 0] _ _ (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num)) (image_cantorIccMap_zero_univ 0) rfl

/-- Branch image $T_{20}(X) = [2/3, 1] \times [4/9, 5/9]$. -/
theorem cantorProdBranch_two_zero :
    cantorSquareImage (prodInhomBranchSet cantorIccMap cantorCondensationIcc ![2, 0]
      (fun _ ↦ univ)) = Icc (2 / 3 : ℝ) 1 ×ˢ Icc (4 / 9 : ℝ) (5 / 9) :=
  cantorSquareImage_branch ![2, 0] _ _ (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num)) (image_cantorIccMap_one_univ 0) rfl

end CantorProductExample

section ProductInhomogeneousDimension

/-- Coordinatewise branch disjointness is equivalent to product branch disjointness
(Lemma `tdict`). -/
theorem pairwise_disjoint_prodInhomBranch_iff {m : ℕ} {X : Fin m → Type*}
    [∀ k, TopologicalSpace (X k)] {N : Fin m → ℕ}
    (w : ∀ k : Fin m, Fin (N k) → X k → X k) (C : ∀ k : Fin m, NonemptyCompacts (X k))
    (B : ∀ k : Fin m, Set (X k)) :
    (∀ k : Fin m, Pairwise fun i j : Fin (N k + 1) ↦
      Disjoint (coordInhomBranchSet (w k) (C k) i (B k))
        (coordInhomBranchSet (w k) (C k) j (B k))) ↔
    Pairwise fun idx₁ idx₂ : ∀ k : Fin m, Fin (N k + 1) ↦
      Disjoint (prodInhomBranchSet w C idx₁ B) (prodInhomBranchSet w C idx₂ B) := by
  classical
  constructor
  · intro hcoord idx₁ idx₂ hne
    have hex : ∃ k : Fin m, idx₁ k ≠ idx₂ k := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨k₀, hk₀⟩
    rw [disjoint_left]; intro x hx₁ hx₂; rw [mem_prodInhomBranchSet_iff] at hx₁ hx₂
    exact disjoint_left.mp (hcoord k₀ hk₀) (hx₁ k₀) (hx₂ k₀)
  · intro hprod k₀ i j hij
    rw [disjoint_left]; intro x₀ hxi hxj
    let idx₁ : ∀ k : Fin m, Fin (N k + 1) := Function.update (fun _ ↦ 0) k₀ i
    let idx₂ : ∀ k : Fin m, Fin (N k + 1) := Function.update (fun _ ↦ 0) k₀ j
    have hne : idx₁ ≠ idx₂ := fun heq ↦ hij (by
      have hk := congrFun heq k₀; dsimp [idx₁, idx₂] at hk; simpa using hk)
    choose yC hyC using fun k : Fin m ↦ (C k).nonempty
    let p : PiLp 2 X := (WithLp.equiv 2 (∀ k, X k)).symm (Function.update yC k₀ x₀)
    have hmem : ∀ (idx : ∀ k : Fin m, Fin (N k + 1)) (i₀ : Fin (N k₀ + 1)),
        idx = Function.update (fun _ ↦ 0) k₀ i₀ →
        x₀ ∈ coordInhomBranchSet (w k₀) (C k₀) i₀ (B k₀) → p ∈ prodInhomBranchSet w C idx B := by
      rintro idx i₀ rfl hx₀; rw [mem_prodInhomBranchSet_iff]; intro k
      by_cases hk : k = k₀
      · subst hk; simpa [p] using hx₀
      · simpa [p, hk, coordInhomBranchSet_zero] using hyC k
    exact disjoint_left.mp (hprod hne) (hmem idx₁ i rfl hxi) (hmem idx₂ j rfl hxj)

private def wordEval {ι Y : Type*} (w : ι → Y → Y) (l : List ι) (y : Y) : Y :=
  l.foldr (fun i acc ↦ w i acc) y

private lemma wordEval_mem_iterate {ι Y : Type*} (w : ι → Y → Y) (S : Set Y)
    (l : List ι) {y : Y} (hy : y ∈ S) :
    wordEval w l y ∈ (Dynamics.setHutchinsonOp w)^[l.length] S := by
  induction l with
  | nil => simpa [wordEval] using hy
  | cons i l ih =>
    simp only [wordEval, List.foldr_cons, List.length_cons, Function.iterate_succ_apply']
    exact Dynamics.mem_setHutchinsonOp_iff.mpr ⟨i, wordEval w l y, ih, rfl⟩

private lemma exists_wordEval_of_mem_iterate {ι Y : Type*} (w : ι → Y → Y) (S : Set Y)
    (n : ℕ) {z : Y} (hz : z ∈ (Dynamics.setHutchinsonOp w)^[n] S) :
    ∃ l : List ι, l.length = n ∧ ∃ y ∈ S, wordEval w l y = z := by
  induction n generalizing z with
  | zero => exact ⟨[], rfl, z, hz, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hz
    rcases Dynamics.mem_setHutchinsonOp_iff.mp hz with ⟨i, u, hu, rfl⟩
    rcases ih hu with ⟨l, hl, y, hy, rfl⟩; exact ⟨i :: l, by simp [hl], y, hy, rfl⟩

private lemma lipschitzWith_wordEval {ι Y : Type*} [PseudoEMetricSpace Y]
    {r : ℝ≥0} {w : ι → Y → Y} (hw : ∀ i, LipschitzWith r (w i)) (l : List ι) :
    LipschitzWith (r ^ l.length) (wordEval w l) := by
  induction l with
  | nil => dsimp [wordEval]; exact LipschitzWith.id
  | cons i l ih => dsimp [wordEval]; rw [pow_succ']; exact (hw i).comp ih

private lemma iterate_setHutchinsonOp_subset_iUnion_wordEval {ι Y : Type*}
    (w : ι → Y → Y) (S : Set Y) (n : ℕ) :
    (Dynamics.setHutchinsonOp w)^[n] S ⊆
      ⋃ l : {l : List ι // l.length = n}, wordEval w l.1 '' S := by
  intro z hz; rcases exists_wordEval_of_mem_iterate w S n hz with ⟨l, hl, y, hy, rfl⟩
  exact mem_iUnion.mpr ⟨⟨l, hl⟩, mem_image_of_mem _ hy⟩

private lemma finite_word_of_length {ι : Type*} [Finite ι] (n : ℕ) :
    Finite {l : List ι // l.length = n} :=
  Finite.of_equiv (Fin n → ι)
    { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
      invFun := fun l k ↦ l.1[k.1]'(by omega)
      left_inv := fun f ↦ by ext k; simp
      right_inv := fun l ↦ by
        ext1; refine List.ext_getElem (by simp [l.2]) fun k _ _ ↦ by simp }

/-- Hausdorff dimension formula $\dim_H F_C = \max\{\dim_H F_\emptyset, \dim_H C\}$. -/
theorem dimH_coordInhomAttractor {ι Y : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    dimH (coordInhomAttractor hr C : Set Y) =
      max (dimH (hr.attractor : Set Y)) (dimH (C : Set Y)) := by
  rw [coe_coordInhomAttractor_eq_orbital_union_attractor, dimH_union, max_comm]; congr 1
  refine le_antisymm ?_ (dimH_mono (subset_coordOrbitalSet w C))
  rw [coordOrbitalSet, dimH_iUnion]; refine iSup_le fun n ↦ ?_
  have := finite_word_of_length (ι := ι) n
  exact (dimH_mono (iterate_setHutchinsonOp_subset_iUnion_wordEval w _ n)).trans
    ((dimH_iUnion _).trans_le (iSup_le fun l ↦
      (lipschitzWith_wordEval hr.lipschitzWith l.1).dimH_image_le (C : Set Y)))

/-- Packing dimension formula $\dim_P F_C = \max\{\dim_P F_\emptyset, \dim_P C\}$. -/
theorem packingDim_coordInhomAttractor {ι Y : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    Metric.packingDim (coordInhomAttractor hr C : Set Y) =
      max (Metric.packingDim (hr.attractor : Set Y)) (Metric.packingDim (C : Set Y)) := by
  rw [coe_coordInhomAttractor_eq_orbital_union_attractor, Metric.packingDim_union, max_comm]
  congr 1; refine le_antisymm ?_ (Metric.packingDim_mono (subset_coordOrbitalSet w C))
  rw [coordOrbitalSet, Metric.packingDim_iUnion]; refine iSup_le fun n ↦ ?_
  have := finite_word_of_length (ι := ι) n
  exact (Metric.packingDim_mono (iterate_setHutchinsonOp_subset_iUnion_wordEval w _ n)).trans
    ((Metric.packingDim_iUnion _).trans_le (iSup_le fun l ↦
      (lipschitzWith_wordEval hr.lipschitzWith l.1).packingDim_image_le (C : Set Y)))

/-- Hausdorff and packing dimension bounds for the inhomogeneous product attractor on arbitrary
complete metric spaces (Theorem `dotinha`, Part 1). -/
theorem dimH_and_packingDim_prodInhomAttractor {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)] [∀ k, Nonempty (X k)]
    {N : Fin m → ℕ} [∀ k, NeZero (N k)]
    {r : Fin m → ℝ≥0} {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k, Dynamics.IsHyperbolicIFSWith (r k) (w k))
    (C : ∀ k : Fin m, NonemptyCompacts (X k)) :
    (∑ k : Fin m, max (dimH ((hr k).attractor : Set (X k))) (dimH (C k : Set (X k)))) ≤
        dimH (prodInhomAttractorSet hr C) ∧
      dimH (prodInhomAttractorSet hr C) ≤ Metric.packingDim (prodInhomAttractorSet hr C) ∧
      Metric.packingDim (prodInhomAttractorSet hr C) ≤
        ∑ k : Fin m,
          max (Metric.packingDim ((hr k).attractor : Set (X k)))
            (Metric.packingDim (C k : Set (X k))) := by
  refine ⟨?_, Metric.dimH_le_packingDim _, ?_⟩
  · rw [prodInhomAttractor_eq_pi]
    simpa only [dimH_coordInhomAttractor] using MeasureTheory.sum_dimH_le_dimH_piLp
      (fun k ↦ (coordInhomAttractor (hr k) (C k) : Set (X k)))
      (fun k ↦ (coordInhomAttractor (hr k) (C k)).nonempty)
  · rw [prodInhomAttractor_eq_pi]
    simpa only [packingDim_coordInhomAttractor] using Metric.packingDim_piLp_le_sum
      (fun k ↦ (coordInhomAttractor (hr k) (C k) : Set (X k)))

private lemma wordProd_nonneg {ι : Type*} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (v : Dynamics.Word ι) : 0 ≤ Dynamics.wordProd c v := by
  induction v with
  | nil => simp
  | cons i v ih => rw [Dynamics.wordProd_cons]; exact mul_nonneg (hc i) ih

private lemma wordProd_pos {ι : Type*} {c : ι → ℝ} (hc0 : ∀ i, 0 < c i)
    (v : Dynamics.Word ι) : 0 < Dynamics.wordProd c v := by
  induction v with
  | nil => simp
  | cons i v ih => rw [Dynamics.wordProd_cons]; exact mul_pos (hc0 i) ih

private lemma wordMap_lipschitzWith {ι Y : Type*} [PseudoMetricSpace Y]
    {c : ι → ℝ} {w : ι → Y → Y} (hc : ∀ i, 0 ≤ c i)
    (hw : ∀ i, LipschitzWith (Real.toNNReal (c i)) (w i)) (v : Dynamics.Word ι) :
    LipschitzWith (Real.toNNReal (Dynamics.wordProd c v)) (Dynamics.wordMap w v) := by
  induction v with
  | nil => simpa using (LipschitzWith.id : LipschitzWith 1 (fun x : Y ↦ x))
  | cons i v ih =>
    rw [Dynamics.wordMap_cons, Dynamics.wordProd_cons, Real.toNNReal_mul (hc i)]
    exact (hw i).comp ih

private lemma wordMap_append_singleton {ι Y : Type*} (w : ι → Y → Y)
    (v : Dynamics.Word ι) (i : ι) (x : Y) :
    Dynamics.wordMap w (v ++ [i]) x = Dynamics.wordMap w v (w i x) := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    simp only [List.cons_append, Dynamics.wordMap_cons, Function.comp_apply] at ih ⊢
    exact congrArg (w j) ih

private lemma wordsOfLengthFinset_length {ι : Type*} [Fintype ι] {k : ℕ} {w : Dynamics.Word ι}
    (hw : w ∈ Dynamics.wordsOfLengthFinset ι k) : w.length = k :=
  Dynamics.mem_wordsOfLengthFinset_iff.mp hw

private lemma wordsOfLengthFinset_card {ι : Type*} [Fintype ι] (k : ℕ) :
    (Dynamics.wordsOfLengthFinset ι k).card = (Fintype.card ι) ^ k :=
  Dynamics.card_wordsOfLengthFinset ι k

private lemma coordInhomAttractor_subset_stopping_union {d N : ℕ} [NeZero N]
    {c : Fin N → ℝ} {w : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (c i) (w i))
    {r : ℝ≥0} (hr : Dynamics.IsHyperbolicIFSWith r w)
    (C : NonemptyCompacts (EuclideanSpace ℝ (Fin d))) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (⋃ v ∈ Dynamics.stoppingPrefixes c u, Dynamics.wordMap w v '' (C : Set _)) ∪
      (⋃ v ∈ Dynamics.stoppingWords c u,
        Dynamics.wordMap w v '' (coordInhomAttractor hr C : Set _)) := by
  classical
  have hc0 : ∀ i, 0 < c i := fun i ↦ (hsim i).pos
  have hc1 : ∀ i, c i < 1 := fun i ↦ (hsim i).lt_one
  have hL : ∀ L : ℕ,
      (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (⋃ v ∈ (Dynamics.stoppingPrefixes c u).filter (·.length < L),
          Dynamics.wordMap w v '' (C : Set _)) ∪
        (⋃ v ∈ (Dynamics.stoppingWords c u).filter (·.length ≤ L),
          Dynamics.wordMap w v '' (coordInhomAttractor hr C : Set _)) ∪
        (⋃ v ∈ (Dynamics.stoppingPrefixes c u).filter (·.length = L),
          Dynamics.wordMap w v '' (coordInhomAttractor hr C : Set _)) := by
    intro L; induction L with
    | zero =>
      intro x hx
      refine Or.inr (mem_iUnion.mpr ⟨[], mem_iUnion.mpr ⟨?_, ⟨x, hx, by simp⟩⟩⟩)
      rw [Finset.mem_filter, Dynamics.mem_stoppingPrefixes_iff hc0 hc1 hu0]
      exact ⟨by simpa using hu1, rfl⟩
    | succ L ih =>
      intro x hx; rcases ih hx with (h1 | h2) | h3
      · refine Or.inl (Or.inl ?_); simp only [mem_iUnion, exists_prop] at h1 ⊢
        rcases h1 with ⟨v, hvf, hxv⟩; rw [Finset.mem_filter] at hvf
        exact ⟨v, Finset.mem_filter.mpr ⟨hvf.1, Nat.lt_succ_of_lt hvf.2⟩, hxv⟩
      · refine Or.inl (Or.inr ?_); simp only [mem_iUnion, exists_prop] at h2 ⊢
        rcases h2 with ⟨v, hvf, hxv⟩; rw [Finset.mem_filter] at hvf
        exact ⟨v, Finset.mem_filter.mpr ⟨hvf.1, Nat.le_succ_of_le hvf.2⟩, hxv⟩
      · simp only [mem_iUnion, exists_prop] at h3
        rcases h3 with ⟨v, hvf, y, hy, rfl⟩; rw [Finset.mem_filter] at hvf
        rw [← coordInhomOp_coordInhomAttractor hr C, coe_coordInhomOp] at hy
        rcases hy with hyC | hyW
        · refine Or.inl (Or.inl ?_); simp only [mem_iUnion, exists_prop]
          exact ⟨v, Finset.mem_filter.mpr ⟨hvf.1, by omega⟩, mem_image_of_mem _ hyC⟩
        · simp only [mem_iUnion, mem_image] at hyW
          rcases hyW with ⟨i, z, hz, rfl⟩; rw [← wordMap_append_singleton]
          by_cases hle : Dynamics.wordProd c (v ++ [i]) ≤ u
          · refine Or.inl (Or.inr ?_); simp only [mem_iUnion, exists_prop]
            refine ⟨v ++ [i], ?_, mem_image_of_mem _ hz⟩
            rw [Finset.mem_filter, Dynamics.mem_stoppingWords_iff hc0 hc1 ⟨hu0, hu1⟩]
            have hpref := (Dynamics.mem_stoppingPrefixes_iff hc0 hc1 hu0 v).mp hvf.1
            exact ⟨⟨by simp, hle, by simpa using hpref⟩, by simp [hvf.2]⟩
          · push Not at hle; refine Or.inr ?_; simp only [mem_iUnion, exists_prop]
            refine ⟨v ++ [i], ?_, mem_image_of_mem _ hz⟩
            rw [Finset.mem_filter, Dynamics.mem_stoppingPrefixes_iff hc0 hc1 hu0]
            exact ⟨hle, by simp [hvf.2]⟩
  intro x hx; rcases hL (Dynamics.stoppingLen c u) hx with (h1 | h2) | h3
  · simp only [mem_iUnion, exists_prop] at h1; rcases h1 with ⟨v, hvf, hxv⟩
    exact Or.inl (mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨(Finset.mem_filter.mp hvf).1, hxv⟩⟩)
  · simp only [mem_iUnion, exists_prop] at h2; rcases h2 with ⟨v, hvf, hxv⟩
    exact Or.inr (mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨(Finset.mem_filter.mp hvf).1, hxv⟩⟩)
  · simp only [mem_iUnion, exists_prop] at h3; rcases h3 with ⟨v, hvf, _⟩
    simp only [Finset.mem_filter, Dynamics.stoppingPrefixes_def, Finset.mem_biUnion,
      Finset.mem_range] at hvf
    rcases hvf with ⟨⟨⟨k, hk, hvk⟩, _⟩, _⟩
    have := wordsOfLengthFinset_length hvk; omega

private lemma coveringNumber_union_le_add {Y : Type*} [PseudoEMetricSpace Y]
    (ε : ℝ≥0) (A B : Set Y) :
    Metric.coveringNumber ε (A ∪ B) ≤ Metric.coveringNumber ε A + Metric.coveringNumber ε B := by
  by_cases hA : Metric.coveringNumber ε A = ⊤; · simp [hA]
  by_cases hB : Metric.coveringNumber ε B = ⊤; · simp [hB]
  have hcov : Metric.IsCover ε (A ∪ B) (Metric.minimalCover ε A ∪ Metric.minimalCover ε B) := by
    rintro x (hxA | hxB)
    · rcases Metric.isCover_minimalCover hA hxA with ⟨c, hc, hxc⟩; exact ⟨c, Or.inl hc, hxc⟩
    · rcases Metric.isCover_minimalCover hB hxB with ⟨c, hc, hxc⟩; exact ⟨c, Or.inr hc, hxc⟩
  exact (hcov.coveringNumber_le_encard
    (union_subset_union Metric.minimalCover_subset Metric.minimalCover_subset)).trans
    ((encard_union_le _ _).trans_eq
      (by rw [Metric.encard_minimalCover hA, Metric.encard_minimalCover hB]))

private lemma coveringNumber_iUnion_finset_le {Y : Type*} [PseudoEMetricSpace Y]
    {α : Type*} (S : Finset α) (f : α → Set Y) (ε : ℝ≥0) :
    (Metric.coveringNumber ε (⋃ a ∈ S, f a) : ℝ≥0∞) ≤
      ∑ a ∈ S, (Metric.coveringNumber ε (f a) : ℝ≥0∞) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hunion := ENat.toENNReal_mono (coveringNumber_union_le_add ε (f a) (⋃ b ∈ S, f b))
    rw [ENat.toENNReal_add] at hunion; exact hunion.trans (add_le_add le_rfl ih)

private lemma sum_rpow_lt_one_of_similarityDim_lt {N : ℕ} [NeZero N] {c : Fin N → ℝ}
    (hc0 : ∀ i, 0 < c i) (hc1 : ∀ i, c i < 1) {s : ℝ} (hs : Dynamics.similarityDim c < s) :
    ∑ i : Fin N, (c i) ^ s < 1 := by
  rw [← Dynamics.sum_rpow_similarityDim_eq_one hc0 hc1]
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  exact Finset.sum_lt_sum (fun i _ ↦ Real.rpow_le_rpow_of_exponent_ge (hc0 i) (hc1 i).le hs.le)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_lt_rpow_of_exponent_gt (hc0 i₀) (hc1 i₀) hs⟩

private lemma wordProd_ofFn_rpow {N : ℕ} {c : Fin N → ℝ} (hc0 : ∀ i, 0 < c i) (s : ℝ) :
    ∀ (k : ℕ) (f : Fin k → Fin N),
      (Dynamics.wordProd c (List.ofFn f)) ^ s = ∏ j : Fin k, (c (f j)) ^ s
  | 0, _ => by simp
  | k + 1, f => by
    rw [List.ofFn_succ, Dynamics.wordProd_cons, Fin.prod_univ_succ,
      Real.mul_rpow (hc0 _).le (wordProd_pos hc0 _).le, wordProd_ofFn_rpow hc0 s k]

private lemma sum_pi_prod_rpow {N : ℕ} (c : Fin N → ℝ) (s : ℝ) :
    ∀ k : ℕ, ∑ f : Fin k → Fin N, ∏ j : Fin k, (c (f j)) ^ s = (∑ i : Fin N, (c i) ^ s) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin N)).sum_comp
      (fun f : Fin (k + 1) → Fin N ↦ ∏ j : Fin (k + 1), (c (f j)) ^ s),
      Fintype.sum_prod_type]
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ← Finset.mul_sum, sum_pi_prod_rpow c s k, ← Finset.sum_mul, pow_succ']

private lemma sum_wordsOfLength_rpow {N : ℕ} {c : Fin N → ℝ}
    (hc0 : ∀ i, 0 < c i) (s : ℝ) (k : ℕ) :
    ∑ v ∈ Dynamics.wordsOfLengthFinset (Fin N) k, (Dynamics.wordProd c v) ^ s =
      (∑ i : Fin N, (c i) ^ s) ^ k := by
  let e : (Fin k → Fin N) ≃ {v : Dynamics.Word (Fin N) // v.length = k} :=
    { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
      invFun := fun v j ↦ v.1[j.1]'(by omega)
      left_inv := fun f ↦ by ext j; simp
      right_inv := fun v ↦ by
        ext1; refine List.ext_getElem (by simp [v.2]) fun j _ _ ↦ by simp }
  let _ : Fintype {v : Dynamics.Word (Fin N) // v.length = k} := Fintype.ofEquiv _ e
  rw [Finset.sum_subtype (Dynamics.wordsOfLengthFinset (Fin N) k)
    (fun _ ↦ Dynamics.mem_wordsOfLengthFinset_iff)
    (fun v : Dynamics.Word (Fin N) ↦ (Dynamics.wordProd c v) ^ s)]
  rw [← e.sum_comp (fun v : {v : Dynamics.Word (Fin N) // v.length = k} ↦
    (Dynamics.wordProd c v.1) ^ s)]
  simp_rw [e, Equiv.coe_fn_mk, wordProd_ofFn_rpow hc0 s k]
  exact sum_pi_prod_rpow c s k

private lemma coveringNumber_stoppingWords_le {d N : ℕ} [NeZero N]
    {c : Fin N → ℝ} {w : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (c i) (w i))
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F)
    {D : ℝ} (hD2 : 2 ≤ D) (hdiam : Metric.diam F ≤ D)
    {s' : ℝ≥0} (hsim_lt : Dynamics.similarityDim c < (s' : ℝ))
    {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Metric.coveringNumber δ
      (⋃ v ∈ Dynamics.stoppingWords c ((δ : ℝ) / D), Dynamics.wordMap w v '' F) : ℝ≥0∞) ≤
      ENNReal.ofReal ((Finset.univ.inf' Finset.univ_nonempty c) ^ (-Dynamics.similarityDim c) *
        D ^ (s' : ℝ) * (δ : ℝ)⁻¹ ^ (s' : ℝ)) := by
  have hc0 : ∀ i, 0 < c i := fun i ↦ (hsim i).pos
  have hc1 : ∀ i, c i < 1 := fun i ↦ (hsim i).lt_one
  have hD_pos : 0 < D := by linarith
  have hu0 : 0 < (δ : ℝ) / D := div_pos hδ0 hD_pos
  have hu1 : (δ : ℝ) / D < 1 := by
    rw [div_lt_one hD_pos]; have : (δ : ℝ) ≤ 1 := hδ1; linarith
  refine (coveringNumber_iUnion_finset_le _ _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun v hv ↦ ?_).trans ?_
  · have hwv := (Dynamics.mem_stoppingWords_iff hc0 hc1 ⟨hu0, hu1⟩ v).mp hv
    have hlip := wordMap_lipschitzWith (fun i ↦ (hc0 i).le) (fun i ↦ (hsim i).lipschitzWith) v
    have hprod_nn : 0 ≤ Dynamics.wordProd c v := (wordProd_pos hc0 v).le
    have hmul : Dynamics.wordProd c v * Metric.diam F ≤ (δ : ℝ) :=
      (mul_le_mul hwv.2.1 hdiam Metric.diam_nonneg hu0.le).trans_eq
        (div_mul_cancel₀ (δ : ℝ) hD_pos.ne')
    have he : Metric.ediam (Dynamics.wordMap w v '' F) ≤ (δ : ℝ≥0∞) := by
      rw [Metric.ediam_le_iff]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ((hlip.dist_le_mul x y).trans ?_)
      rw [Real.coe_toNNReal _ hprod_nn]
      exact (mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hF_bdd hx hy) hprod_nn).trans hmul
    rw [Metric.coveringNumber_eq_one_of_ediam_le (hF_ne.image _) he]; simp
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard := Dynamics.card_stoppingWords_le hc0 hc1 (Dynamics.similarityDim_nonneg c)
      (Dynamics.sum_rpow_similarityDim_eq_one hc0 hc1) ⟨hu0, hu1.le⟩
    have hcmin : 0 < Finset.univ.inf' Finset.univ_nonempty c :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc0 i
    have h1 : D ^ Dynamics.similarityDim c ≤ D ^ (s' : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hsim_lt.le
    have h2 : (δ : ℝ)⁻¹ ^ Dynamics.similarityDim c ≤ (δ : ℝ)⁻¹ ^ (s' : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_inv₀ hδ0 |>.mpr hδ1) hsim_lt.le
    refine hcard.trans ?_
    have hmul_rpow : (D * (δ : ℝ)⁻¹) ^ Dynamics.similarityDim c =
        D ^ Dynamics.similarityDim c * (δ : ℝ)⁻¹ ^ Dynamics.similarityDim c :=
      Real.mul_rpow hD_pos.le (inv_nonneg.mpr hδ0.le)
    rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le, inv_div, div_eq_mul_inv,
      hmul_rpow, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hcmin.le _))
      (Real.rpow_nonneg (inv_nonneg.mpr hδ0.le) _)).trans
      (mul_le_mul_of_nonneg_left h2
        (mul_nonneg (Real.rpow_nonneg hcmin.le _) (Real.rpow_nonneg hD_pos.le _)))

private lemma coveringNumber_stoppingPrefixes_le {d N : ℕ} [NeZero N]
    {c : Fin N → ℝ} {w : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (c i) (w i))
    (C : NonemptyCompacts (EuclideanSpace ℝ (Fin d)))
    {D : ℝ} (hD2 : 2 ≤ D) {C₀ s₀ s' : ℝ≥0}
    (hboxC : ∀ {r : ℝ≥0}, 0 < r → r ≤ 1 →
      (Metric.coveringNumber r (C : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞) ≤
        ↑(C₀ * r⁻¹ ^ (s₀ : ℝ)))
    (hs₀ : s₀ ≤ s') (hρ'_lt1 : ∑ i : Fin N, (c i) ^ (s' : ℝ) < 1)
    {δ : ℝ≥0} (hδ0 : 0 < δ) :
    (Metric.coveringNumber δ
      (⋃ v ∈ Dynamics.stoppingPrefixes c ((δ : ℝ) / D),
        Dynamics.wordMap w v '' (C : Set (EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞) ≤
      ENNReal.ofReal ((C₀ : ℝ) * (D ^ (s' : ℝ) /
        (1 - ∑ i : Fin N, (c i) ^ (s' : ℝ))) * (δ : ℝ)⁻¹ ^ (s' : ℝ)) := by
  have hc0 : ∀ i, 0 < c i := fun i ↦ (hsim i).pos
  have hc1 : ∀ i, c i < 1 := fun i ↦ (hsim i).lt_one
  have hD_pos : 0 < D := by linarith
  have hu0 : 0 < (δ : ℝ) / D := div_pos hδ0 hD_pos
  have hρ'_nn : 0 ≤ ∑ i : Fin N, (c i) ^ (s' : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hc0 i).le _
  have hterm : ∀ v ∈ Dynamics.stoppingPrefixes c ((δ : ℝ) / D),
      (Metric.coveringNumber δ
        (Dynamics.wordMap w v '' (C : Set (EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞) ≤
        ENNReal.ofReal ((C₀ : ℝ) * D ^ (s' : ℝ) * (δ : ℝ)⁻¹ ^ (s' : ℝ) *
          (Dynamics.wordProd c v) ^ (s' : ℝ)) := by
    intro v hv
    have hu_lt := (Dynamics.mem_stoppingPrefixes_iff hc0 hc1 hu0 v).mp hv
    have hprod_pos := wordProd_pos hc0 v
    let rv : ℝ≥0 := Real.toNNReal (Dynamics.wordProd c v)
    have hrv_pos : 0 < rv := Real.toNNReal_pos.mpr hprod_pos
    have hrv_coe : (rv : ℝ) = Dynamics.wordProd c v := Real.coe_toNNReal _ hprod_pos.le
    let η : ℝ≥0 := min 1 (δ / rv)
    have hη0 : 0 < η := lt_min zero_lt_one (div_pos hδ0 hrv_pos)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hrvη : rv * η ≤ δ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le).trans_eq
        (mul_div_cancel₀ δ hrv_pos.ne')
    have hlip := wordMap_lipschitzWith (fun i ↦ (hc0 i).le) (fun i ↦ (hsim i).lipschitzWith) v
    have hcov := (ENat.toENNReal_mono ((Metric.coveringNumber_anti hrvη).trans
      (Metric.coveringNumber_image_le_of_lipschitzOnWith hlip.lipschitzOnWith))).trans
      (hboxC hη0 hη1)
    rw [← ENNReal.ofReal_coe_nnreal] at hcov; refine hcov.trans (ENNReal.ofReal_le_ofReal ?_)
    have hη_inv : (η : ℝ)⁻¹ ≤ D * (Dynamics.wordProd c v) * (δ : ℝ)⁻¹ := by
      classical
      dsimp only [η]; rw [NNReal.coe_min, NNReal.coe_one, NNReal.coe_div, hrv_coe]
      by_cases hmin : (1 : ℝ) ≤ (δ : ℝ) / Dynamics.wordProd c v
      · rw [min_eq_left hmin, inv_one]
        have h1 : 1 ≤ D * ((δ : ℝ) / D) * (δ : ℝ)⁻¹ := by
          rw [mul_div_cancel₀ _ hD_pos.ne', mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hδ0.ne')]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_lt.le hD_pos.le) (inv_nonneg.mpr hδ0.le))
      · push Not at hmin; rw [min_eq_right hmin.le, inv_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by nlinarith [hprod_pos]) (inv_nonneg.mpr hδ0.le)
    have hp1 : (η : ℝ)⁻¹ ^ (s₀ : ℝ) ≤ (η : ℝ)⁻¹ ^ (s' : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_inv₀ hη0 |>.mpr hη1) (NNReal.coe_le_coe.mpr hs₀)
    have hp2 : (η : ℝ)⁻¹ ^ (s' : ℝ) ≤ (D * Dynamics.wordProd c v * (δ : ℝ)⁻¹) ^ (s' : ℝ) :=
      Real.rpow_le_rpow (by positivity) hη_inv (NNReal.coe_nonneg s')
    have hp3 : (D * Dynamics.wordProd c v * (δ : ℝ)⁻¹) ^ (s' : ℝ) =
        D ^ (s' : ℝ) * (δ : ℝ)⁻¹ ^ (s' : ℝ) * (Dynamics.wordProd c v) ^ (s' : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hD_pos.le hprod_pos.le]; ring
    push_cast
    exact (mul_le_mul_of_nonneg_left ((hp1.trans hp2).trans_eq hp3)
      (NNReal.coe_nonneg C₀)).trans_eq (by ring)
  have hsum_pref :
      ∑ v ∈ Dynamics.stoppingPrefixes c ((δ : ℝ) / D), (Dynamics.wordProd c v) ^ (s' : ℝ) ≤
        1 / (1 - ∑ i : Fin N, (c i) ^ (s' : ℝ)) := by
    have hsub : Dynamics.stoppingPrefixes c ((δ : ℝ) / D) ⊆
        (Finset.range (Dynamics.stoppingLen c ((δ : ℝ) / D))).biUnion
          (Dynamics.wordsOfLengthFinset (Fin N)) := by
      intro v hv; rw [Dynamics.stoppingPrefixes_def, Finset.mem_filter] at hv
      simpa only [Finset.mem_biUnion] using hv.1
    have hdisj : Set.PairwiseDisjoint
        ↑(Finset.range (Dynamics.stoppingLen c ((δ : ℝ) / D)))
        (Dynamics.wordsOfLengthFinset (Fin N)) := by
      intro k₁ _ k₂ _ hne
      change Disjoint (Dynamics.wordsOfLengthFinset (Fin N) k₁)
        (Dynamics.wordsOfLengthFinset (Fin N) k₂)
      rw [Finset.disjoint_left]; intro v hv₁ hv₂
      exact hne ((wordsOfLengthFinset_length hv₁).symm.trans (wordsOfLengthFinset_length hv₂))
    have hgeom : ∑ k ∈ Finset.range (Dynamics.stoppingLen c ((δ : ℝ) / D)),
        (∑ i : Fin N, (c i) ^ (s' : ℝ)) ^ k ≤ 1 / (1 - ∑ i : Fin N, (c i) ^ (s' : ℝ)) := by
      rw [le_div_iff₀ (sub_pos.mpr hρ'_lt1), geom_sum_mul_neg]
      linarith [pow_nonneg hρ'_nn (Dynamics.stoppingLen c ((δ : ℝ) / D))]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦
      Real.rpow_nonneg (wordProd_pos hc0 v).le _).trans
      ((Finset.sum_biUnion hdisj).trans_le (le_of_eq_of_le (Finset.sum_congr rfl fun k _ ↦
        sum_wordsOfLength_rpow hc0 (s' : ℝ) k) hgeom))
  have hfac_nn : 0 ≤ (C₀ : ℝ) * D ^ (s' : ℝ) * (δ : ℝ)⁻¹ ^ (s' : ℝ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg C₀) (Real.rpow_nonneg hD_pos.le _))
      (Real.rpow_nonneg (inv_nonneg.mpr hδ0.le) _)
  refine (coveringNumber_iUnion_finset_le _ _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ mul_nonneg hfac_nn
    (Real.rpow_nonneg (wordProd_pos hc0 v).le _), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsum_pref hfac_nn).trans_eq (by ring))

private lemma hasBoxScaling_coordInhomAttractor_aux {d N : ℕ} [NeZero N]
    {c : Fin N → ℝ} {w : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (c i) (w i))
    {r : ℝ≥0} (hr : Dynamics.IsHyperbolicIFSWith r w)
    (C : NonemptyCompacts (EuclideanSpace ℝ (Fin d)))
    {C₀ s₀ s' : ℝ≥0}
    (hboxC : Metric.HasBoxScaling C₀ s₀ (C : Set (EuclideanSpace ℝ (Fin d))))
    (hs₀ : s₀ ≤ s') (hsim_lt : Dynamics.similarityDim c < (s' : ℝ))
    {D : ℝ} (hD2 : 2 ≤ D)
    (hdiam : Metric.diam (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) ≤ D) :
    ∃ K : ℝ≥0,
      Metric.HasBoxScaling K s' (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) := by
  have hc0 : ∀ i, 0 < c i := fun i ↦ (hsim i).pos
  have hc1 : ∀ i, c i < 1 := fun i ↦ (hsim i).lt_one
  have hD_pos : 0 < D := by linarith
  have hρ'_lt1 : ∑ i : Fin N, (c i) ^ (s' : ℝ) < 1 :=
    sum_rpow_lt_one_of_similarityDim_lt hc0 hc1 hsim_lt
  have hsub : 0 < 1 - ∑ i : Fin N, (c i) ^ (s' : ℝ) := sub_pos.mpr hρ'_lt1
  have hcmin : 0 < Finset.univ.inf' Finset.univ_nonempty c :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hc0 i
  have hF_ne : (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    (coordInhomAttractor hr C).nonempty
  have hF_bdd : Bornology.IsBounded
      (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) :=
    (coordInhomAttractor hr C).isCompact.isBounded
  have hF_sub : ∀ {u : ℝ}, 0 < u → u < 1 →
      (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (⋃ v ∈ Dynamics.stoppingPrefixes c u, Dynamics.wordMap w v '' (C : Set _)) ∪
        (⋃ v ∈ Dynamics.stoppingWords c u,
          Dynamics.wordMap w v '' (coordInhomAttractor hr C : Set _)) :=
    fun hu0 hu1 ↦ coordInhomAttractor_subset_stopping_union hsim hr C hu0 hu1
  generalize (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) = F at *
  rw [Metric.hasBoxScaling_iff] at hboxC
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ,
      B₁ = (Finset.univ.inf' Finset.univ_nonempty c) ^ (-Dynamics.similarityDim c) * D ^ (s' : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℝ,
      B₂ = (C₀ : ℝ) * (D ^ (s' : ℝ) / (1 - ∑ i : Fin N, (c i) ^ (s' : ℝ))) := ⟨_, rfl⟩
  refine ⟨Real.toNNReal (2 ^ (s' : ℝ) * (B₁ + B₂)),
    Metric.hasBoxScaling_iff.mpr ⟨hF_bdd, fun ε hε0 hε1 ↦ ?_⟩⟩
  let δ : ℝ≥0 := ε / 2
  have hδ0 : 0 < δ := half_pos hε0
  have hδ1 : δ ≤ 1 := (half_le_self zero_le).trans hε1
  have hu0 : 0 < (δ : ℝ) / D := div_pos hδ0 hD_pos
  have hu1 : (δ : ℝ) / D < 1 := by
    rw [div_lt_one hD_pos]; have : (δ : ℝ) ≤ 1 := hδ1; linarith
  have h1 :
      (Metric.coveringNumber δ
        (⋃ v ∈ Dynamics.stoppingPrefixes c ((δ : ℝ) / D),
          Dynamics.wordMap w v '' (C : Set (EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞) ≤
        ENNReal.ofReal (B₂ * (δ : ℝ)⁻¹ ^ (s' : ℝ)) := by
    rw [hB₂]
    exact coveringNumber_stoppingPrefixes_le hsim C hD2 (fun {r} hr0 hr1 ↦ hboxC.2 hr0 hr1)
      hs₀ hρ'_lt1 hδ0
  have h2 :
      (Metric.coveringNumber δ
        (⋃ v ∈ Dynamics.stoppingWords c ((δ : ℝ) / D), Dynamics.wordMap w v '' F) : ℝ≥0∞) ≤
        ENNReal.ofReal (B₁ * (δ : ℝ)⁻¹ ^ (s' : ℝ)) := by
    rw [hB₁]; exact coveringNumber_stoppingWords_le hsim hF_ne hF_bdd hD2 hdiam hsim_lt hδ0 hδ1
  have hcov_union := ENat.toENNReal_mono (coveringNumber_union_le_add δ
    (⋃ v ∈ Dynamics.stoppingPrefixes c ((δ : ℝ) / D), Dynamics.wordMap w v '' (C : Set _))
    (⋃ v ∈ Dynamics.stoppingWords c ((δ : ℝ) / D), Dynamics.wordMap w v '' F))
  rw [ENat.toENNReal_add] at hcov_union
  have h2δ : 2 * δ = ε := mul_div_cancel₀ ε two_ne_zero
  have hsub_cov : Metric.coveringNumber ε F ≤
      Metric.coveringNumber δ
        ((⋃ v ∈ Dynamics.stoppingPrefixes c ((δ : ℝ) / D), Dynamics.wordMap w v '' (C : Set _)) ∪
          ⋃ v ∈ Dynamics.stoppingWords c ((δ : ℝ) / D), Dynamics.wordMap w v '' F) := by
    have h : Metric.coveringNumber (2 * δ) F ≤ Metric.coveringNumber ((2 * δ) / 2) _ :=
      Metric.coveringNumber_subset_le (hF_sub hu0 hu1)
    rwa [mul_div_cancel_left₀ δ two_ne_zero, h2δ] at h
  have hcov : (Metric.coveringNumber ε F : ℝ≥0∞) ≤
      ENNReal.ofReal (B₂ * (δ : ℝ)⁻¹ ^ (s' : ℝ)) + ENNReal.ofReal (B₁ * (δ : ℝ)⁻¹ ^ (s' : ℝ)) :=
    (ENat.toENNReal_mono hsub_cov).trans
      (hcov_union.trans (add_le_add h1 h2))
  have hB₁_nn : 0 ≤ B₁ := by
    rw [hB₁]; exact mul_nonneg (Real.rpow_nonneg hcmin.le _) (Real.rpow_nonneg hD_pos.le _)
  have hB₂_nn : 0 ≤ B₂ := by
    rw [hB₂]; exact mul_nonneg (NNReal.coe_nonneg C₀)
      (div_nonneg (Real.rpow_nonneg hD_pos.le _) hsub.le)
  have hδ_inv_pow : (δ : ℝ)⁻¹ ^ (s' : ℝ) = 2 ^ (s' : ℝ) * (ε : ℝ)⁻¹ ^ (s' : ℝ) := by
    have hδ_eq : (δ : ℝ)⁻¹ = 2 * (ε : ℝ)⁻¹ := by
      dsimp [δ]; rw [inv_div, div_eq_mul_inv]
    rw [hδ_eq]
    exact Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr hε0.le)
  have hadd := (ENNReal.ofReal_add
    (mul_nonneg hB₂_nn (Real.rpow_nonneg (inv_nonneg.mpr hδ0.le) (s' : ℝ)))
    (mul_nonneg hB₁_nn (Real.rpow_nonneg (inv_nonneg.mpr hδ0.le) (s' : ℝ)))).symm
  refine hcov.trans (hadd.trans_le ?_)
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul,
    Real.coe_toNNReal _ (by positivity), NNReal.coe_rpow, NNReal.coe_inv]
  refine ENNReal.ofReal_le_ofReal ?_
  simp [hδ_inv_pow]; ring_nf; exact le_rfl

/-- Coordinatewise upper box dimension bound $\overline{\dim}_B F_C \le
\max\{\overline{\dim}_B F_\emptyset, \overline{\dim}_B C\}$ for Euclidean contracting-similarity
IFSs with pairwise disjoint inhomogeneous branches. -/
theorem upperBoxDim_coordInhomAttractor_le_max_of_isContractingSimilarity {d N : ℕ} [NeZero N]
    {c : Fin N → ℝ} {w : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (c i) (w i))
    {r : ℝ≥0} (hr : Dynamics.IsHyperbolicIFSWith r w)
    (C : NonemptyCompacts (EuclideanSpace ℝ (Fin d)))
    (hdisj : Pairwise fun i j : Fin (N + 1) ↦
      Disjoint (coordInhomBranchSet w C i (coordInhomAttractor hr C : Set _))
        (coordInhomBranchSet w C j (coordInhomAttractor hr C : Set _))) :
    Metric.upperBoxDim (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) ≤
      max (Metric.upperBoxDim (hr.attractor : Set (EuclideanSpace ℝ (Fin d))))
        (Metric.upperBoxDim (C : Set (EuclideanSpace ℝ (Fin d)))) := by
  let hsim_hyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim
  have hattr_eq : hsim_hyp.attractor = hr.attractor :=
    hsim_hyp.attractor_eq.trans hr.attractor_eq.symm
  have hle_op : Dynamics.hutchinsonOp w hsim_hyp.isHyperbolicIFS.continuous
      (coordInhomAttractor hr C) ≤ coordInhomAttractor hr C := by
    calc Dynamics.hutchinsonOp w hsim_hyp.isHyperbolicIFS.continuous (coordInhomAttractor hr C)
        ≤ coordInhomOp w hr.continuous C (coordInhomAttractor hr C) := le_sup_right
      _ = coordInhomAttractor hr C := coordInhomOp_coordInhomAttractor hr C
  have hsub_inhom : (hsim_hyp.attractor : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hsim_hyp.attractor_eq]
    exact Dynamics.attractor_le_of_hutchinsonOp_le hsim_hyp.isHyperbolicIFS hle_op
  have hdisj_hom : Pairwise fun i j : Fin N ↦
      Disjoint (w i '' (hsim_hyp.attractor : Set (EuclideanSpace ℝ (Fin d))))
        (w j '' (hsim_hyp.attractor : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro i j hij
    have hbranch := hdisj (Fin.succ_inj.ne.mpr hij)
    dsimp only at hbranch
    rw [coordInhomBranchSet_succ, coordInhomBranchSet_succ] at hbranch
    exact hbranch.mono (image_mono hsub_inhom) (image_mono hsub_inhom)
  have hub_hom : Metric.upperBoxDim (hr.attractor : Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (Dynamics.similarityDim c) := by
    rw [← hattr_eq]
    exact Dynamics.upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC hsim
      (Dynamics.satisfiesOSC_of_pairwise_disjoint_attractor hsim_hyp hdisj_hom)
  set M := max (Metric.upperBoxDim (hr.attractor : Set (EuclideanSpace ℝ (Fin d))))
    (Metric.upperBoxDim (C : Set (EuclideanSpace ℝ (Fin d))))
  by_cases hM : M = ⊤; · simp [hM]
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ≥0, M = (m₀ : ℝ≥0∞) := ⟨M.toNNReal, (ENNReal.coe_toNNReal hM).symm⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s' : ℝ≥0 := m₀ + ε
  have hM_lt : M < (s' : ℝ≥0∞) := by
    rw [hm₀]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right m₀ hε)
  have hsim_lt : Dynamics.similarityDim c < (s' : ℝ) := by
    have h1 : ENNReal.ofReal (Dynamics.similarityDim c) < (s' : ℝ≥0∞) := by
      rw [← hub_hom]; exact lt_of_le_of_lt (le_max_left _ _) hM_lt
    rwa [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr (pos_of_gt (lt_add_of_pos_right m₀ hε)))]
      at h1
  obtain ⟨s₀, hs₀_lt, C₀, hboxC⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt
    (lt_of_le_of_lt (le_max_right _ _) hM_lt)
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ,
      D = max 2 (Metric.diam (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨_, rfl⟩
  have hD2 : 2 ≤ D := hD_def ▸ le_max_left _ _
  have hdiam : Metric.diam (coordInhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) ≤ D :=
    hD_def ▸ le_max_right _ _
  obtain ⟨K, hboxF⟩ := hasBoxScaling_coordInhomAttractor_aux hsim hr C hboxC
    (ENNReal.coe_le_coe.mp hs₀_lt.le) hsim_lt hD2 hdiam
  exact (Metric.upperBoxDim_le_of_hasBoxScaling hboxF).trans_eq (by simp [s', hm₀])

/-- Upper box dimension bound for the inhomogeneous product attractor on Euclidean spaces when
the coordinate IFSs consist of contracting similarities and the inhomogeneous product branches are
pairwise disjoint (Theorem `dotinha`, Part 2). -/
theorem upperBoxDim_prodInhomAttractor_le_sum {m : ℕ} {M : Fin m → ℕ} {N : Fin m → ℕ}
    [∀ k, NeZero (N k)]
    {c : ∀ k : Fin m, Fin (N k) → ℝ}
    {w : ∀ k : Fin m, Fin (N k) → EuclideanSpace ℝ (Fin (M k)) → EuclideanSpace ℝ (Fin (M k))}
    (hsim : ∀ k i, Dynamics.IsContractingSimilarity (c k i) (w k i))
    {r : Fin m → ℝ≥0} (hr : ∀ k, Dynamics.IsHyperbolicIFSWith (r k) (w k))
    (C : ∀ k : Fin m, NonemptyCompacts (EuclideanSpace ℝ (Fin (M k))))
    (hdisj : Pairwise fun idx₁ idx₂ : ∀ k : Fin m, Fin (N k + 1) ↦
      Disjoint
        (prodInhomBranchSet w C idx₁ (fun k ↦ (coordInhomAttractor (hr k) (C k) : Set _)))
        (prodInhomBranchSet w C idx₂ (fun k ↦ (coordInhomAttractor (hr k) (C k) : Set _)))) :
    Metric.upperBoxDim (prodInhomAttractorSet hr C) ≤
      ∑ k : Fin m,
        max (Metric.upperBoxDim ((hr k).attractor : Set (EuclideanSpace ℝ (Fin (M k)))))
          (Metric.upperBoxDim (C k : Set (EuclideanSpace ℝ (Fin (M k))))) := by
  have hcoord := (pairwise_disjoint_prodInhomBranch_iff w C
    (fun k ↦ (coordInhomAttractor (hr k) (C k) : Set _))).mpr hdisj
  rw [prodInhomAttractor_eq_pi]
  exact (Metric.upperBoxDim_piLp_le_sum _).trans (Finset.sum_le_sum fun k _ ↦
    upperBoxDim_coordInhomAttractor_le_max_of_isContractingSimilarity (hsim k) (hr k) (C k)
      (hcoord k))

end ProductInhomogeneousDimension

end Papers.arxiv_2603_12890
