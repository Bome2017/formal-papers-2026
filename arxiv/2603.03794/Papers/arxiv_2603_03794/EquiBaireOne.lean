module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandipan Dutta, Vanlalruatkimi, Jonathan
   Ramdikpuia, "Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups
   of $\mathrm{PSL}(2,\mathbb{C}$)", arXiv:2603.03794, https://arxiv.org/abs/2603.03794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Baire.BaireClassOne
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Attracting Basins, Baire-One Functions, and Equi-Baire One Families

This module formalizes Section 2.3 and Section 2.4 of `arXiv:2603.03794` (*Equi-Baire One Families
of Möbius Transformations and One-Parameter Subgroups of $\mathrm{PSL}(2,\mathbb{C})$* by Sandipan
Dutta, Vanlalruatkimi, and Jonathan Ramdikpuia):

1. **Attracting basin (Definition 2.2)**: `attractingBasin f p` consisting of points
   `x : OnePoint ℂ` whose forward iterates `f^[n] x` converge to `p`.
2. **Baire class one functions (Definition 2.3)**: reuses the canonical `IsBaireClassOne` predicate
   from `PaperLib.Topology.Baire.BaireClassOne`.
3. **Equi-Baire one families (Definitions 2.4 and 2.5)**:
   - `IsSingleSeqEquiBaireOne` (Definition 2.4, requiring a single approximating continuous sequence
     for the entire family) and `IsSingleSeqEquiBaireOne.eq_of_t2Space`, showing that on Hausdorff
     targets this forces all family members to coincide (illustrated by the uniformly convergent
     sequence `x ↦ x / (n + 1)` on `[0, 1]`).
   - `IsEquiBaireOne` (Definition 2.5, the $\varepsilon$-$\delta(x)$ characterization of
     Alikhani-Koopaei [Ali20]), together with `Equicontinuous.isEquiBaireOne`.
4. **Uniformly convergent sequences of Baire-one maps on compact metric spaces (Lemma 2.6 /
   [Ali20, Theorem 3.9])**: `IsEquiBaireOne.of_tendstoUniformly`.

## Main declarations

- `Papers.arxiv_2603_03794.attractingBasin`, `mem_attractingBasin_iff`.
- `Papers.arxiv_2603_03794.IsSingleSeqEquiBaireOne`,
  `IsSingleSeqEquiBaireOne.eq_of_t2Space`, `not_isSingleSeqEquiBaireOne_scaled_id`.
- `Papers.arxiv_2603_03794.IsEquiBaireOne`, `Equicontinuous.isEquiBaireOne`,
  `IsBaireClassOne.exists_delta_bound_of_compactSpace`, `IsEquiBaireOne.of_tendstoUniformly`.

## Source correspondence

- `aruati3.tex` (`arXiv:2603.03794`, Section 2):
  - Definition 2.2 (attracting basin $\mathcal{A}(p)$)
  - Definition 2.3 (Baire-one function, via `IsBaireClassOne`)
  - Definition 2.4 (`\label{equi-baire_def}`, single-sequence formulation)
  - Definition 2.5 ($\varepsilon$-$\delta(x)$ Equi-Baire one formulation)
  - Lemma 2.6 (`\label{3.9}`, uniformly convergent sequence of Baire-one maps on a compact
    metric space)

## Formalization Notes

- Definition 2.4 requires a single continuous sequence `g_n` to
  converge pointwise to every `f_i ∈ F`, which on Hausdorff targets forces `f_i = f_j` for all
  `i, j` (`IsSingleSeqEquiBaireOne.eq_of_t2Space`). Lemma 2.6 fails under
  Definition 2.4 (`not_isSingleSeqEquiBaireOne_scaled_id`) and holds under the paper's
  $\varepsilon$-$\delta(x)$ characterization in Definition 2.5
  (`IsEquiBaireOne.of_tendstoUniformly`).
-/

namespace Papers.arxiv_2603_03794

public section

open Filter Function Metric Set TopologicalSpace
open scoped Topology

/-! ### Attracting basin (Definition 2.2) -/

/-- The attracting basin `𝒜(p)` of a point `p : OnePoint ℂ` under a map
`f : OnePoint ℂ → OnePoint ℂ` (Definition 2.2): all points `x` whose forward iterates `f^[n] x`
converge to `p`. -/
def attractingBasin (f : OnePoint ℂ → OnePoint ℂ) (p : OnePoint ℂ) : Set (OnePoint ℂ) :=
  {x : OnePoint ℂ | Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)}

theorem attractingBasin_def (f : OnePoint ℂ → OnePoint ℂ) (p : OnePoint ℂ) :
    attractingBasin f p = {x : OnePoint ℂ | Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)} := by
  rfl

@[simp]
theorem mem_attractingBasin_iff {f : OnePoint ℂ → OnePoint ℂ} {p x : OnePoint ℂ} :
    x ∈ attractingBasin f p ↔ Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p) := by
  rfl

/-! ### Equi-Baire one families (Definitions 2.4 and 2.5) -/

/-- The single-sequence formulation of Equi-Baire one families stated in Definition 2.4: a
single sequence of continuous functions `g_n : X → Y` converges
pointwise to every member `F i` of the family. -/
def IsSingleSeqEquiBaireOne {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : ι → X → Y) : Prop :=
  ∃ g : ℕ → X → Y, (∀ n, Continuous (g n)) ∧ ∀ i x, Tendsto (fun n ↦ g n x) atTop (𝓝 (F i x))

theorem isSingleSeqEquiBaireOne_def {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : ι → X → Y) :
    IsSingleSeqEquiBaireOne F =
      (∃ g : ℕ → X → Y, (∀ n, Continuous (g n)) ∧
        ∀ i x, Tendsto (fun n ↦ g n x) atTop (𝓝 (F i x))) := by
  rfl

@[simp]
theorem isSingleSeqEquiBaireOne_iff {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : ι → X → Y} :
    IsSingleSeqEquiBaireOne F ↔
      ∃ g : ℕ → X → Y, (∀ n, Continuous (g n)) ∧
        ∀ i x, Tendsto (fun n ↦ g n x) atTop (𝓝 (F i x)) := by
  rfl

/-- On a Hausdorff target space, `IsSingleSeqEquiBaireOne F` forces all functions `F i` in the
family to be equal by uniqueness of limits. -/
theorem IsSingleSeqEquiBaireOne.eq_of_t2Space {ι X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {F : ι → X → Y} (hF : IsSingleSeqEquiBaireOne F) (i j : ι) :
    F i = F j := by
  obtain ⟨g, _, hgt⟩ := hF
  ext x
  exact tendsto_nhds_unique (hgt i x) (hgt j x)

/-- Counterexample showing that Lemma 2.6 fails under the single-sequence
Definition 2.4: the sequence `fₙ(x) = x / (n + 1)` on `[0, 1]` consists of continuous (hence
Baire-one) maps converging uniformly to `0`, yet `f₀ ≠ f₁` so no single sequence can converge
pointwise to both. -/
theorem not_isSingleSeqEquiBaireOne_scaled_id :
    ¬ IsSingleSeqEquiBaireOne
      (fun (n : ℕ) (x : Set.Icc (0 : ℝ) 1) ↦ (x : ℝ) / ((n : ℝ) + 1)) := by
  intro hF
  have heq := hF.eq_of_t2Space 0 1
  have h1 := congr_fun heq ⟨1, zero_le_one, le_rfl⟩
  norm_num at h1

/-- The $\varepsilon$-$\delta(x)$ characterization of Equi-Baire one families (Definition 2.5;
Alikhani-Koopaei [Ali20]): for every `ε > 0`, there exists a strictly positive gauge
`δ : X → ℝ` such that `dist x y < min (δ x) (δ y)` implies `dist (F i x) (F i y) ≤ ε` for
all `i`. -/
def IsEquiBaireOne {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ι → X → Y) : Prop :=
  ∀ ε > 0, ∃ δ : X → ℝ, (∀ x, 0 < δ x) ∧
    ∀ x y, dist x y < min (δ x) (δ y) → ∀ i, dist (F i x) (F i y) ≤ ε

theorem isEquiBaireOne_def {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ι → X → Y) :
    IsEquiBaireOne F =
      (∀ ε > 0, ∃ δ : X → ℝ, (∀ x, 0 < δ x) ∧
        ∀ x y, dist x y < min (δ x) (δ y) → ∀ i, dist (F i x) (F i y) ≤ ε) := by
  rfl

@[simp]
theorem isEquiBaireOne_iff {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} :
    IsEquiBaireOne F ↔
      ∀ ε > 0, ∃ δ : X → ℝ, (∀ x, 0 < δ x) ∧
        ∀ x y, dist x y < min (δ x) (δ y) → ∀ i, dist (F i x) (F i y) ≤ ε := by
  rfl

/-- Every equicontinuous family of maps between pseudometric spaces is `IsEquiBaireOne`
(witnessed by a constant gauge `δ(x) = δ₀ > 0`). -/
theorem Equicontinuous.isEquiBaireOne {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} (hF : Equicontinuous F) :
    IsEquiBaireOne F := by
  intro ε hε
  choose δ hδ_pos hδ_dist using fun x : X ↦ Metric.equicontinuousAt_iff.1 (hF x) ε hε
  refine ⟨δ, hδ_pos, fun x y hxy i ↦ ?_⟩
  have hyx : dist y x < δ x := by
    rw [dist_comm]
    exact lt_of_lt_of_le hxy (min_le_left _ _)
  simpa [dist_comm] using (hδ_dist x y hyx i).le

/-- Precomposing an `IsEquiBaireOne` family with a continuous map preserves `IsEquiBaireOne`. -/
theorem IsEquiBaireOne.comp_continuous {ι X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : ι → Y → Z} (hF : IsEquiBaireOne F) {h : X → Y} (hh : Continuous h) :
    IsEquiBaireOne (fun i x ↦ F i (h x)) := by
  intro ε hε
  obtain ⟨δY, hδY_pos, hδY⟩ := hF ε hε
  choose δX hδX_pos hδX using fun x : X ↦
    Metric.continuousAt_iff.1 hh.continuousAt (δY (h x)) (hδY_pos (h x))
  refine ⟨δX, hδX_pos, fun x y hxy i ↦ ?_⟩
  have hx : dist (h y) (h x) < δY (h x) :=
    hδX x (by rw [dist_comm]; exact lt_of_lt_of_le hxy (min_le_left _ _))
  have hy : dist (h x) (h y) < δY (h y) :=
    hδX y (lt_of_lt_of_le hxy (min_le_right _ _))
  exact hδY (h x) (h y) (lt_min (by simpa [dist_comm] using hx) hy) i

/-- Postcomposing an `IsEquiBaireOne` family with a uniformly continuous map preserves
`IsEquiBaireOne`. -/
theorem IsEquiBaireOne.comp_uniformContinuous {ι X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : ι → X → Y} (hF : IsEquiBaireOne F) {k : Y → Z} (hk : UniformContinuous k) :
    IsEquiBaireOne (fun i x ↦ k (F i x)) := by
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.1 hk ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hF (η / 2) (half_pos hη_pos)
  refine ⟨δ, hδ_pos, fun x y hxy i ↦ ?_⟩
  exact (hη ((hδ x y hxy i).trans_lt (half_lt_self hη_pos))).le

/-- Restricting an `IsEquiBaireOne` family to a subset `S : Set X` preserves `IsEquiBaireOne`. -/
theorem IsEquiBaireOne.restrict {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} (hF : IsEquiBaireOne F) (S : Set X) :
    IsEquiBaireOne (fun i (x : S) ↦ F i x) :=
  hF.comp_continuous continuous_subtype_val

/-- Any Baire class one map `f : X → Y` from a compact metric space into a metric space satisfies
the point-dependent $\varepsilon$-$\delta(x)$ oscillation bound of Definition 2.5. -/
theorem IsBaireClassOne.exists_delta_bound_of_compactSpace {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsBaireClassOne f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : X → ℝ, (∀ x, 0 < δ x) ∧
      ∀ x y, dist x y < min (δ x) (δ y) → dist (f x) (f y) ≤ ε := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun x ↦ IsEmpty.elim hX x, fun x ↦ IsEmpty.elim hX x, fun x ↦ IsEmpty.elim hX x⟩
  obtain ⟨x₀⟩ := hX
  obtain ⟨g, hgc, hgt⟩ := isBaireClassOne_iff.mp hf
  obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨e, he⟩ := hEc.exists_eq_range (hEd.nonempty_iff.mpr ⟨x₀⟩)
  let c : ℕ → Y := fun k ↦ g (Nat.unpair k).1 (e (Nat.unpair k).2)
  have hcov_ball : ∀ x : X, ∃ k : ℕ, f x ∈ Metric.ball (c k) (ε / 2) := by
    intro x
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hgt x) (ε / 4) (by positivity)
    obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp (hgc N).continuousAt (ε / 4)
      (by positivity)
    obtain ⟨y, hyE, hyx⟩ := Metric.mem_closure_iff.mp (hEd.closure_eq ▸ mem_univ x) r hr
    rw [he] at hyE
    obtain ⟨m, rfl⟩ := hyE
    refine ⟨Nat.pair N m, Metric.mem_ball.mpr ?_⟩
    have hc_eq : c (Nat.pair N m) = g N (e m) := by simp [c]
    rw [hc_eq]
    calc dist (f x) (g N (e m))
        ≤ dist (f x) (g N x) + dist (g N x) (g N (e m)) := dist_triangle _ _ _
      _ = dist (g N x) (f x) + dist (g N (e m)) (g N x) := by
          rw [dist_comm (f x) (g N x), dist_comm (g N x) (g N (e m))]
      _ < ε / 4 + ε / 4 := add_lt_add (hN N le_rfl) (hcont (by simpa [dist_comm] using hyx))
      _ = ε / 2 := by ring
  choose F hFc hF_eq using fun k : ℕ ↦
    hf.exists_isClosed_iUnion_eq_preimage (Metric.isOpen_ball (x := c k) (ε := ε / 2))
  let C : ℕ → Set X := fun n ↦ F (Nat.unpair n).1 (Nat.unpair n).2
  have hCc : ∀ n : ℕ, IsClosed (C n) := fun n ↦ hFc _ _
  have hC_cov : ∀ x : X, ∃ n : ℕ, x ∈ C n := by
    intro x
    obtain ⟨k, hk⟩ := hcov_ball x
    have hmem : x ∈ f ⁻¹' Metric.ball (c k) (ε / 2) := hk
    rw [hF_eq k] at hmem
    obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
    refine ⟨Nat.pair k m, ?_⟩
    simpa [C] using hm
  have hC_diam : ∀ n : ℕ, ∀ x ∈ C n, ∀ y ∈ C n, dist (f x) (f y) ≤ ε := by
    intro n x hx y hy
    have hfx : f x ∈ Metric.ball (c (Nat.unpair n).1) (ε / 2) := by
      have : x ∈ f ⁻¹' Metric.ball (c (Nat.unpair n).1) (ε / 2) := by
        rw [hF_eq]; exact mem_iUnion.2 ⟨(Nat.unpair n).2, hx⟩
      exact this
    have hfy : f y ∈ Metric.ball (c (Nat.unpair n).1) (ε / 2) := by
      have : y ∈ f ⁻¹' Metric.ball (c (Nat.unpair n).1) (ε / 2) := by
        rw [hF_eq]; exact mem_iUnion.2 ⟨(Nat.unpair n).2, hy⟩
      exact this
    calc dist (f x) (f y)
        ≤ dist (f x) (c (Nat.unpair n).1) + dist (c (Nat.unpair n).1) (f y) := dist_triangle _ _ _
      _ = dist (f x) (c (Nat.unpair n).1) + dist (f y) (c (Nat.unpair n).1) := by
          rw [dist_comm (c _)]
      _ ≤ ε / 2 + ε / 2 := add_le_add (Metric.mem_ball.mp hfx).le (Metric.mem_ball.mp hfy).le
      _ = ε := add_halves ε
  classical
  let idx : X → ℕ := fun x ↦ Nat.find (hC_cov x)
  have hidx_mem : ∀ x : X, x ∈ C (idx x) := fun x ↦ Nat.find_spec (hC_cov x)
  have hidx_min : ∀ x : X, ∀ j < idx x, x ∉ C j := fun x j hj ↦ Nat.find_min (hC_cov x) hj
  let prev : ℕ → Set X := fun n ↦ ⋃ j ∈ Finset.range n, C j
  have hprev_closed : ∀ n : ℕ, IsClosed (prev n) := fun n ↦
    isClosed_biUnion_finset fun j _ ↦ hCc j
  have hnot_prev : ∀ x : X, x ∈ (prev (idx x))ᶜ := by
    intro x hx
    simp only [prev, mem_iUnion, Finset.mem_range] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    exact hidx_min x j hj hxj
  choose δ hδ_pos hδ_sub using fun x : X ↦
    Metric.isOpen_iff.1 (hprev_closed (idx x)).isOpen_compl x (hnot_prev x)
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  have hxy_x : y ∈ Metric.ball x (δ x) :=
    Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_lt_of_le hxy (min_le_left _ _))
  have hyx_y : x ∈ Metric.ball y (δ y) :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hxy (min_le_right _ _))
  have hle1 : idx x ≤ idx y := by
    by_contra hlt
    push Not at hlt
    have hy_prev : y ∈ prev (idx x) :=
      mem_iUnion.2 ⟨idx y, mem_iUnion.2 ⟨Finset.mem_range.2 hlt, hidx_mem y⟩⟩
    exact hδ_sub x hxy_x hy_prev
  have hle2 : idx y ≤ idx x := by
    by_contra hlt
    push Not at hlt
    have hx_prev : x ∈ prev (idx y) :=
      mem_iUnion.2 ⟨idx x, mem_iUnion.2 ⟨Finset.mem_range.2 hlt, hidx_mem x⟩⟩
    exact hδ_sub y hyx_y hx_prev
  have heq_idx : idx x = idx y := le_antisymm hle1 hle2
  exact hC_diam (idx x) x (hidx_mem x) y (heq_idx ▸ hidx_mem y)

/-! ### Uniformly convergent sequences of Baire-one maps (Lemma 2.6 / [Ali20, Thm. 3.9]) -/

/-- **Lemma 2.6 ([Ali20, Theorem 3.9])**: If `{fₙ}_{n ≥ 0}` is a uniformly convergent sequence of
Baire class one maps on a compact metric space `X` into a metric space `Y`, then `{fₙ}_{n ≥ 0}`
is an Equi-Baire one family in the sense of Definition 2.5 (`IsEquiBaireOne`). -/
theorem IsEquiBaireOne.of_tendstoUniformly {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : ℕ → X → Y} {f₀ : X → Y}
    (hbaire : ∀ n, IsBaireClassOne (f n))
    (hunif : TendstoUniformly f f₀ atTop) :
    IsEquiBaireOne f := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif) (ε / 6)
    (by positivity))
  obtain ⟨δN, hδN_pos, hδN⟩ :=
    IsBaireClassOne.exists_delta_bound_of_compactSpace (hbaire N) (ε := ε / 3) (by positivity)
  choose δk hδk_pos hδk using fun k : Fin (N + 1) ↦
    IsBaireClassOne.exists_delta_bound_of_compactSpace (hbaire k) (ε := ε) hε
  let δ : X → ℝ := fun x ↦
    min (δN x) (Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ δk k x))
  have hδ_pos : ∀ x : X, 0 < δ x := by
    intro x
    refine lt_min (hδN_pos x) ?_
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ ↦ hδk_pos k x
  refine ⟨δ, hδ_pos, fun x y hxy n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have hxyN : dist x y < min (δN x) (δN y) := by
      refine lt_of_lt_of_le hxy (min_le_min (min_le_left _ _) (min_le_left _ _))
    have h1 : dist (f n x) (f N x) ≤ ε / 3 := by
      calc dist (f n x) (f N x)
          ≤ dist (f n x) (f₀ x) + dist (f₀ x) (f N x) := dist_triangle _ _ _
        _ = dist (f₀ x) (f n x) + dist (f₀ x) (f N x) := by rw [dist_comm (f n x)]
        _ ≤ ε / 6 + ε / 6 := add_le_add (hN n hn x).le (hN N le_rfl x).le
        _ = ε / 3 := by ring
    have h2 : dist (f N y) (f n y) ≤ ε / 3 := by
      calc dist (f N y) (f n y)
          ≤ dist (f N y) (f₀ y) + dist (f₀ y) (f n y) := dist_triangle _ _ _
        _ = dist (f₀ y) (f N y) + dist (f₀ y) (f n y) := by rw [dist_comm (f N y)]
        _ ≤ ε / 6 + ε / 6 := add_le_add (hN N le_rfl y).le (hN n hn y).le
        _ = ε / 3 := by ring
    calc dist (f n x) (f n y)
        ≤ dist (f n x) (f N x) + dist (f N x) (f n y) := dist_triangle _ _ _
      _ ≤ dist (f n x) (f N x) + (dist (f N x) (f N y) + dist (f N y) (f n y)) := by
          gcongr; exact dist_triangle _ _ _
      _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add h1 (add_le_add (hδN x y hxyN) h2)
      _ = ε := by ring
  · push Not at hn
    let k : Fin (N + 1) := ⟨n, Nat.lt_succ_of_lt hn⟩
    have hle_x : δ x ≤ δk k x :=
      le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ k))
    have hle_y : δ y ≤ δk k y :=
      le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ k))
    exact hδk k x y (lt_of_lt_of_le hxy (min_le_min hle_x hle_y))

end

end Papers.arxiv_2603_03794
