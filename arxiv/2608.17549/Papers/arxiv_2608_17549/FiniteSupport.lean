module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jerzy Kąkol,
   "Pointwise function spaces over compacta are not weak Banach spaces", arXiv:2608.17549,
   https://arxiv.org/abs/2608.17549. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import PaperLib.Topology.Hyperspace.FiniteSubset
public import Papers.arxiv_2608_17549.Arc

import PaperLib.Analysis.NormedSpace.WeakTopology
import PaperLib.Topology.Hyperspace.Ganea
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite-Support Relation, Compact Cover, and Fixed-Support Bound

This module formalizes the finite-support relation and its topological and linear-algebraic
properties from Section 3 of Kania and Kąkol, *Pointwise function spaces over compacta are not
weak Banach spaces* (`arXiv:2608.17549`), under standard Lean axioms.

Given a compact Hausdorff space `K`, an infinite-dimensional real normed space `E` with the
linearly independent norm-compact dual arc `P = arcSet hE`, and a map
`h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E`, we define:
* `pointwiseCyl F m`: basic pointwise cylinder `{f ∈ C_p(K) | ∀ x ∈ F, |f x| < 1 / m}`;
* `dualSlab μ`: weak closed slab `{y ∈ E_w | |μ y| ≤ 1}`;
* `supportRel hE h k m`: finite-support relation `Z_{k,m} ⊆ 𝓕_k(K) × P` on the Vietoris
  hyperspace `TopologicalSpace.FiniteSubsets K k`;
* `supportProj hE h k m`: second-coordinate projection `D_{k,m} = π₂(Z_{k,m}) ⊆ P` (which
  satisfies `D_{0,m} = ∅` automatically since `FiniteSubsets K 0` is empty).

We then prove compactness of `Z_{k,m}`, compactness and closedness of `D_{k,m}`, monotonicity
`D_{k-1,m} ⊆ D_{k,m}`, the countable cover `P = ⋃_{k ≥ 1, m ≥ 1} D_{k,m}`, and the finite-rank
fiber bound `|{\mu ∈ P : (F, \mu) ∈ Z_{k,m}}| ≤ r` for fixed `(F, m)`.

## Main declarations

* `Papers.arxiv_2608_17549.pointwiseCyl`
* `Papers.arxiv_2608_17549.dualSlab`
* `Papers.arxiv_2608_17549.supportRel`
* `Papers.arxiv_2608_17549.supportProj`
* `Papers.arxiv_2608_17549.prop_closed_cover`
* `Papers.arxiv_2608_17549.lem_fixed_support`
* `Papers.arxiv_2608_17549.finite_fiber_supportRel`

## Source correspondence

* `main.tex` (lines 248–273): `pointwiseCyl`, `dualSlab`,
  `supportRel`, `supportProj`, `pointwiseCyl_empty`, `supportProj_zero`.
* `main.tex` (`\label{prop:closed-cover}`, lines 278–312):
  `isCompact_supportRel`, `isCompact_supportProj`, `isClosed_supportProj`,
  `supportProj_sub_one_subset`, `iUnion_supportProj_eq_univ`, and `prop_closed_cover`.
* `main.tex` (`\label{lem:fixed-support}`, lines 314–350):
  `exists_dual_span_of_finite_set`, `lem_fixed_support`, and `finite_fiber_supportRel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17549

open Filter Set TopologicalSpace Topology

/-! ### 1. Pointwise Cylinders, Dual Slabs, and the Finite-Support Relation -/

section Definitions

/-- Pointwise neighborhood cylinder `U(F, m) = {f ∈ C_p(K) | ∀ x ∈ F, |f x| < 1 / m}`. -/
def pointwiseCyl {K : Type*} [TopologicalSpace K] (F : Set K) (m : ℕ) :
    Set (PointwiseContinuousMap K ℝ) :=
  {f : PointwiseContinuousMap K ℝ | ∀ x ∈ F, |f x| < 1 / (m : ℝ)}

theorem pointwiseCyl_def {K : Type*} [TopologicalSpace K] (F : Set K) (m : ℕ) :
    pointwiseCyl F m = {f : PointwiseContinuousMap K ℝ | ∀ x ∈ F, |f x| < 1 / (m : ℝ)} := by
  rfl

@[simp]
theorem mem_pointwiseCyl_iff {K : Type*} [TopologicalSpace K] {F : Set K} {m : ℕ}
    {f : PointwiseContinuousMap K ℝ} :
    f ∈ pointwiseCyl F m ↔ ∀ x ∈ F, |f x| < 1 / (m : ℝ) := by
  exact Iff.rfl

@[simp]
theorem pointwiseCyl_empty {K : Type*} [TopologicalSpace K] (m : ℕ) :
    pointwiseCyl (∅ : Set K) m = Set.univ := by
  ext f
  simp [pointwiseCyl_def]

/-- `0` lies in `pointwiseCyl F m` for every `m ≥ 1`. -/
theorem zero_mem_pointwiseCyl {K : Type*} [TopologicalSpace K] (F : Set K) {m : ℕ}
    (hm : 1 ≤ m) :
    (0 : PointwiseContinuousMap K ℝ) ∈ pointwiseCyl F m := by
  intro x _
  simp
  omega

/-- For any finite subset `F ⊆ K`, `pointwiseCyl F m` is open in `PointwiseContinuousMap K ℝ`. -/
theorem isOpen_pointwiseCyl {K : Type*} [TopologicalSpace K] {F : Set K} (hF : F.Finite)
    (m : ℕ) :
    IsOpen (pointwiseCyl F m) := by
  have heq : pointwiseCyl F m =
      ⋂ x ∈ F, {f : PointwiseContinuousMap K ℝ | |f x| < 1 / (m : ℝ)} := by
    ext f
    simp [pointwiseCyl_def]
  rw [heq]
  refine hF.isOpen_biInter fun x _ ↦ ?_
  exact isOpen_lt (continuous_abs.comp (PointwiseContinuousMap.continuous_eval_const x))
    continuous_const

/-- Weak closed slab `H(μ) = {y ∈ E_w | |μ y| ≤ 1}` associated with `μ : StrongDual ℝ E`. -/
def dualSlab {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (μ : StrongDual ℝ E) :
    Set (WeakSpace ℝ E) :=
  {y : WeakSpace ℝ E | |μ ((toWeakSpace ℝ E).symm y)| ≤ 1}

theorem dualSlab_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : StrongDual ℝ E) :
    dualSlab μ = {y : WeakSpace ℝ E | |μ ((toWeakSpace ℝ E).symm y)| ≤ 1} := by
  rfl

@[simp]
theorem mem_dualSlab_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : StrongDual ℝ E} {y : WeakSpace ℝ E} :
    y ∈ dualSlab μ ↔ |μ ((toWeakSpace ℝ E).symm y)| ≤ 1 := by
  exact Iff.rfl

theorem toWeakSpace_mem_dualSlab_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : StrongDual ℝ E} {x : E} :
    toWeakSpace ℝ E x ∈ dualSlab μ ↔ |μ x| ≤ 1 := by
  simp

/-- Finite-support relation `Z_{k,m} = {(F, μ) ∈ 𝓕_k(K) × P | h(U(F, m)) ⊆ H(μ)}`. -/
noncomputable def supportRel {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    Set (FiniteSubsets K k × arcSet hE) :=
  {p | h '' pointwiseCyl (p.1 : Set K) m ⊆ dualSlab p.2.1}

theorem supportRel_def {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    supportRel hE h k m =
      {p : FiniteSubsets K k × arcSet hE |
        h '' pointwiseCyl (p.1 : Set K) m ⊆ dualSlab p.2.1} := by
  rfl

@[simp]
theorem mem_supportRel_iff {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {hE : ¬ FiniteDimensional ℝ E}
    {h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E} {k m : ℕ}
    {p : FiniteSubsets K k × arcSet hE} :
    p ∈ supportRel hE h k m ↔ h '' pointwiseCyl (p.1 : Set K) m ⊆ dualSlab p.2.1 := by
  exact Iff.rfl

/-- Second-coordinate projection `D_{k,m} = π₂(Z_{k,m}) ⊆ P` (with `D_{0,m} = ∅`). -/
noncomputable def supportProj {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    Set (arcSet hE) :=
  Prod.snd '' supportRel hE h k m

theorem supportProj_def {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    supportProj hE h k m = Prod.snd '' supportRel hE h k m := by
  rfl

@[simp]
theorem mem_supportProj_iff {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {hE : ¬ FiniteDimensional ℝ E}
    {h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E} {k m : ℕ} {μ : arcSet hE} :
    μ ∈ supportProj hE h k m ↔ ∃ F : FiniteSubsets K k, (F, μ) ∈ supportRel hE h k m := by
  simp [supportProj_def]

@[simp]
theorem supportProj_zero {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (m : ℕ) :
    supportProj hE h 0 m = ∅ := by
  ext μ
  simp

end Definitions

/-! ### 2. Compact Cover of the Dual Arc -/

section ClosedCover

/-- `supportRel hE h k m` is closed in `FiniteSubsets K k × arcSet hE`. -/
theorem isClosed_supportRel {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    IsClosed (supportRel hE h k m) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨F, μ⟩ hnot
  rw [Set.mem_compl_iff, mem_supportRel_iff, Set.not_subset] at hnot
  obtain ⟨_, ⟨f, hf_cyl, rfl⟩, hf_slab⟩ := hnot
  rw [mem_dualSlab_iff, not_le] at hf_slab
  let V : Set K := {x : K | |f x| < 1 / (m : ℝ)}
  have hV_open : IsOpen V :=
    isOpen_lt (continuous_abs.comp f.continuous) continuous_const
  let U₁ : Set (FiniteSubsets K k) := FiniteSubsets.vietorisBasic (fun _ : Fin 1 ↦ V)
  have hU₁_open : IsOpen U₁ := FiniteSubsets.isOpen_vietorisBasic fun _ ↦ hV_open
  have hF_mem : F ∈ U₁ := by
    rw [FiniteSubsets.mem_vietorisBasic_iff]
    refine ⟨fun x hx ↦ Set.mem_iUnion.mpr ⟨0, hf_cyl x hx⟩, fun _ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := F.nonempty
    exact ⟨x₀, hx₀, hf_cyl x₀ hx₀⟩
  let y : E := (toWeakSpace ℝ E).symm (h f)
  let U₂ : Set (arcSet hE) := {ν : arcSet hE | 1 < |ν.1 y|}
  have hU₂_open : IsOpen U₂ := by
    have hcont_eval : Continuous (fun ν : arcSet hE ↦ |ν.1 y|) :=
      continuous_abs.comp
        ((ContinuousLinearMap.apply ℝ ℝ y).continuous.comp continuous_subtype_val)
    exact isOpen_lt continuous_const hcont_eval
  refine ⟨U₁ ×ˢ U₂, ?_, hU₁_open.prod hU₂_open, ⟨hF_mem, hf_slab⟩⟩
  rintro ⟨F', ν⟩ ⟨hF'U₁, hνU₂⟩ hmem
  rw [FiniteSubsets.mem_vietorisBasic_iff] at hF'U₁
  have hf_F' : f ∈ pointwiseCyl (F' : Set K) m := by
    intro x hx
    obtain ⟨_, hxV⟩ := Set.mem_iUnion.mp (hF'U₁.1 hx)
    exact hxV
  have hle : |ν.1 y| ≤ 1 := mem_dualSlab_iff.mp (hmem ⟨f, hf_F', rfl⟩)
  exact not_lt_of_ge hle hνU₂

/-- On a compact space `K`, `supportRel hE h k m` is compact. -/
theorem isCompact_supportRel {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    IsCompact (supportRel hE h k m) := by
  have : CompactSpace (arcSet hE) := isCompact_iff_compactSpace.mp (isCompact_arcSet hE)
  exact (isClosed_supportRel hE h k m).isCompact

/-- On a compact space `K`, `supportProj hE h k m` is compact in `arcSet hE`. -/
theorem isCompact_supportProj {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    IsCompact (supportProj hE h k m) := by
  rw [supportProj_def]
  exact (isCompact_supportRel hE h k m).image continuous_snd

/-- On a compact space `K`, `supportProj hE h k m` is closed in `arcSet hE`. -/
theorem isClosed_supportProj {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    IsClosed (supportProj hE h k m) := by
  exact (isCompact_supportProj hE h k m).isClosed

/-- Monotonicity `supportProj hE h k₁ m ⊆ supportProj hE h k₂ m` for `k₁ ≤ k₂`. -/
theorem supportProj_mono_left {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m : ℕ) :
    supportProj hE h k₁ m ⊆ supportProj hE h k₂ m := by
  intro μ hμ
  rw [mem_supportProj_iff] at hμ ⊢
  obtain ⟨F, hF⟩ := hμ
  refine ⟨FiniteSubsets.castLe hk F, ?_⟩
  simpa [mem_supportRel_iff, FiniteSubsets.coe_castLe] using hF

/-- Inclusion `D_{k-1,m} ⊆ D_{k,m}` for every `k, m : ℕ`. -/
theorem supportProj_sub_one_subset {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (k m : ℕ) :
    supportProj hE h (k - 1) m ⊆ supportProj hE h k m := by
  exact supportProj_mono_left hE h (Nat.sub_le k 1) m

/-- For any nonzero `μ : StrongDual ℝ E`, there exists `y : E` with `μ y = 2`. -/
private lemma exists_eval_eq_two {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : StrongDual ℝ E} (hμ : μ ≠ 0) :
    ∃ y : E, μ y = 2 := by
  have hne : ∃ y₀ : E, μ y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ (ContinuousLinearMap.ext hall)
  obtain ⟨y₀, hy₀⟩ := hne
  refine ⟨(2 / μ y₀) • y₀, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ 2 hy₀]

/-- When `h : C_p(K) → E_w` is continuous and surjective with `h 0 = 0`, the sets `D_{k,m}`
for `k, m ≥ 1` cover `arcSet hE`. -/
theorem iUnion_supportProj_eq_univ {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    {h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E}
    (hcont : Continuous h) (hsurj : Function.Surjective h) (h0 : h 0 = 0) :
    (⋃ k ∈ {k : ℕ | 1 ≤ k}, ⋃ m ∈ {m : ℕ | 1 ≤ m}, supportProj hE h k m) = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.mpr fun μ ↦ ?_
  have hμ_ne : μ.1 ≠ 0 := fun hzero ↦ zero_notMem_arcSet hE (hzero ▸ μ.2)
  let φ : PointwiseContinuousMap K ℝ → ℝ := fun f ↦ μ.1 ((toWeakSpace ℝ E).symm (h f))
  have hφ_cont : Continuous φ :=
    (WeakBilin.eval_continuous (topDualPairing ℝ E).flip μ.1).comp hcont
  have hφ0 : φ 0 = 0 := by simp [φ, h0]
  have hnhds_cp : {f : PointwiseContinuousMap K ℝ | |φ f| < 1} ∈
      𝓝 (0 : PointwiseContinuousMap K ℝ) := by
    refine (isOpen_lt (continuous_abs.comp hφ_cont) continuous_const).mem_nhds ?_
    simp [hφ0]
  rw [PointwiseContinuousMap.isInducing_coeFn.nhds_eq_comap, Filter.mem_comap] at hnhds_cp
  obtain ⟨S_pi, hS_pi, hS_sub⟩ := hnhds_cp
  have h0_coe : (⇑(0 : PointwiseContinuousMap K ℝ) : K → ℝ) = 0 := rfl
  rw [h0_coe, nhds_pi, Filter.mem_pi] at hS_pi
  obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hS_pi
  have hI_ne : I.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hI_emp
    subst hI_emp
    obtain ⟨y, hy⟩ := exists_eval_eq_two hμ_ne
    obtain ⟨f, hf⟩ := hsurj (toWeakSpace ℝ E y)
    have hf_mem : (f : K → ℝ) ∈ (∅ : Set K).pi t := by simp
    have hlt : |φ f| < 1 := hS_sub (ht_sub hf_mem)
    have hφf : φ f = 2 := by simp [φ, hf, hy]
    rw [hφf] at hlt
    norm_num at hlt
  have hball : ∀ x : K, ∃ r : ℝ, 0 < r ∧ (x ∈ I → Metric.ball (0 : ℝ) r ⊆ t x) := by
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (ht_nhds x)
      exact ⟨r, hr_pos, fun _ ↦ hr_sub⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hx⟩
  choose r hr_pos hr_sub using hball
  let I_fin : Finset K := hI_fin.toFinset
  have hIfin_ne : I_fin.Nonempty := hI_fin.toFinset_nonempty.mpr hI_ne
  let ε : ℝ := I_fin.inf' hIfin_ne r
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hIfin_ne).mpr fun x _ ↦ hr_pos x
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε_pos
  let m : ℕ := n + 1
  have hm_ge : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
  let k : ℕ := I.ncard
  have hk_ge : 1 ≤ k := Nat.succ_le_of_lt (hI_ne.ncard_pos hI_fin)
  let F : FiniteSubsets K k := ⟨I, hI_fin, hI_ne, le_rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨k, hk_ge, Set.mem_iUnion₂.mpr ⟨m, hm_ge, ?_⟩⟩
  rw [mem_supportProj_iff]
  refine ⟨F, ?_⟩
  rintro _ ⟨f, hf_cyl, rfl⟩
  rw [mem_dualSlab_iff]
  have hf_pi : (f : K → ℝ) ∈ I.pi t := by
    rw [Set.mem_pi]
    intro x hx
    have hfx_lt : |f x| < 1 / (m : ℝ) := hf_cyl x hx
    have hm_cast : (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast rfl
    rw [hm_cast] at hfx_lt
    have hε_le : ε ≤ r x := Finset.inf'_le r (hI_fin.mem_toFinset.mpr hx)
    have hfx_r : |f x| < r x := (hfx_lt.trans hn).trans_le hε_le
    refine hr_sub x hx ?_
    simpa [Metric.mem_ball, Real.dist_eq] using hfx_r
  exact le_of_lt (hS_sub (ht_sub hf_pi))

/-- **Compact closed cover of the dual arc**: for every `k, m ∈ ℕ`, `Z_{k,m}` is compact,
`D_{k,m}` is compact and closed in `P`, `D_{k-1,m} ⊆ D_{k,m}`, and `P` is covered by the sets
`D_{k,m}` over `k, m ≥ 1`. -/
theorem prop_closed_cover {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    {h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E}
    (hcont : Continuous h) (hsurj : Function.Surjective h) (h0 : h 0 = 0) :
    (∀ k m : ℕ,
      IsCompact (supportRel hE h k m) ∧
        IsCompact (supportProj hE h k m) ∧
        IsClosed (supportProj hE h k m) ∧
        supportProj hE h (k - 1) m ⊆ supportProj hE h k m) ∧
      (⋃ k ∈ {k : ℕ | 1 ≤ k}, ⋃ m ∈ {m : ℕ | 1 ≤ m}, supportProj hE h k m) = Set.univ := by
  exact ⟨fun k m ↦ ⟨isCompact_supportRel hE h k m, isCompact_supportProj hE h k m,
    isClosed_supportProj hE h k m, supportProj_sub_one_subset hE h k m⟩,
    iUnion_supportProj_eq_univ hE hcont hsurj h0⟩

end ClosedCover

/-! ### 3. Fixed-Support Finite-Rank Fiber Bound -/

section FixedSupport

/-- Weak-neighborhood extraction at `0 : WeakSpace ℝ E`: every weak neighborhood of `0` contains
a basic weak neighborhood defined by a nonempty finite tuple `φ : Fin r → StrongDual ℝ E`
(`1 ≤ r`) and a positive radius `η > 0`. -/
private lemma exists_dual_tuple_subset_of_mem_nhds_zero
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (WeakSpace ℝ E)} (hU : U ∈ 𝓝 (0 : WeakSpace ℝ E)) :
    ∃ (r : ℕ) (φ : Fin r → StrongDual ℝ E) (η : ℝ),
      1 ≤ r ∧ 0 < η ∧
        {w : WeakSpace ℝ E | ∀ i : Fin r, |φ i ((toWeakSpace ℝ E).symm w)| < η} ⊆ U := by
  classical
  let p : SeminormFamily ℝ (WeakSpace ℝ E) (StrongDual ℝ E) :=
    (topDualPairing ℝ E).flip.toSeminormFamily
  have hp : WithSeminorms p := LinearMap.weakBilin_withSeminorms (topDualPairing ℝ E).flip
  obtain ⟨V, hV_mem, hV_sub⟩ := hp.hasBasis.mem_iff.mp hU
  obtain ⟨S, η, hη_pos, hV_eq⟩ := p.basisSets_iff.mp hV_mem
  let S' : Finset (StrongDual ℝ E) := insert 0 S
  let r : ℕ := S'.card
  have hr_ge : 1 ≤ r := Finset.one_le_card.mpr ⟨0, Finset.mem_insert_self 0 S⟩
  let e : Fin r ≃ S' := S'.equivFin.symm
  let φ : Fin r → StrongDual ℝ E := fun i ↦ (e i).1
  refine ⟨r, φ, η, hr_ge, hη_pos, fun w hw ↦ hV_sub ?_⟩
  dsimp only [id]
  rw [hV_eq, Seminorm.ball_finset_sup_eq_iInter _ _ _ hη_pos, Set.mem_iInter₂]
  intro f hf
  rw [Seminorm.mem_ball_zero]
  have hf' : f ∈ S' := Finset.mem_insert_of_mem hf
  have hval : p f w = |f ((toWeakSpace ℝ E).symm w)| := by
    change ‖f ((toWeakSpace ℝ E).symm w)‖ = _
    exact Real.norm_eq_abs _
  rw [hval]
  simpa [φ] using hw (e.symm ⟨f, hf'⟩)

/-- Fixed-support span inclusion depending only on `(F, m)` (independent of `k`): for any finite
set `F ⊆ K` and `m ≥ 1`, there exist `r ≥ 1` and `φ : Fin r → StrongDual ℝ E` such that every
`μ : StrongDual ℝ E` satisfying `h(U(F, m)) ⊆ H(μ)` lies in `span (range φ)`. -/
theorem exists_dual_span_of_finite_set {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E}
    (hbij : Function.Bijective h) (h0 : h 0 = 0)
    (hinv : ContinuousAt (Equiv.ofBijective h hbij).symm 0)
    {F : Set K} (hF : F.Finite) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (r : ℕ) (φ : Fin r → StrongDual ℝ E),
      1 ≤ r ∧
        ∀ μ : StrongDual ℝ E, h '' pointwiseCyl F m ⊆ dualSlab μ →
          μ ∈ Submodule.span ℝ (Set.range φ) := by
  classical
  let e := Equiv.ofBijective h hbij
  have he0 : e.symm 0 = 0 := e.symm_apply_eq.mpr h0.symm
  have hcyl_nhds : pointwiseCyl F m ∈ 𝓝 (0 : PointwiseContinuousMap K ℝ) :=
    (isOpen_pointwiseCyl hF m).mem_nhds (zero_mem_pointwiseCyl F hm)
  have hpre_nhds : e.symm ⁻¹' pointwiseCyl F m ∈ 𝓝 (0 : WeakSpace ℝ E) :=
    hinv.preimage_mem_nhds (he0.symm ▸ hcyl_nhds)
  obtain ⟨r, φ, η, hr_ge, hη_pos, hW_sub⟩ := exists_dual_tuple_subset_of_mem_nhds_zero hpre_nhds
  refine ⟨r, φ, hr_ge, fun μ hμ_slab ↦ ?_⟩
  let S : Finset (StrongDual ℝ E) := Finset.univ.image φ
  have hspan_eq : (S : Set (StrongDual ℝ E)) = Set.range φ := by
    ext ψ
    simp [S]
  rw [← hspan_eq]
  refine NormedSpace.mem_span_of_iInter_ker_subset_ker S μ fun y₀ hy₀ ↦ ?_
  by_contra hμ_ne
  let y : E := (2 / μ y₀) • y₀
  have hφy : ∀ i : Fin r, φ i y = 0 := by
    intro i
    have hi : φ i y₀ = 0 := hy₀ (φ i) (Finset.mem_image_of_mem φ (Finset.mem_univ i))
    simp [y, map_smul, hi]
  have hy_W : toWeakSpace ℝ E y ∈ e.symm ⁻¹' pointwiseCyl F m := by
    refine hW_sub fun i ↦ ?_
    simp [hφy i, hη_pos]
  have hy_img : toWeakSpace ℝ E y ∈ h '' pointwiseCyl F m := by
    refine ⟨e.symm (toWeakSpace ℝ E y), hy_W, ?_⟩
    exact e.apply_symm_apply _
  have hle : |μ y| ≤ 1 := toWeakSpace_mem_dualSlab_iff.mp (hμ_slab hy_img)
  have hμy : μ y = 2 := by
    simp [y, map_smul, smul_eq_mul, div_mul_cancel₀ 2 hμ_ne]
  rw [hμy] at hle
  norm_num at hle

/-- **Fixed-support fiber bound**: for every `k : ℕ`, `m ≥ 1`, and `F : FiniteSubsets K k`, there
exist `r ≥ 1` and `φ : Fin r → StrongDual ℝ E` (depending only on `(F : Set K)` and `m`) such
that the `F`-fiber `{μ ∈ P | (F, μ) ∈ Z_{k,m}}` is contained in `P ∩ span (range φ)` and is
finite of cardinality at most `r`. -/
theorem lem_fixed_support {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    {h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E}
    (hbij : Function.Bijective h) (h0 : h 0 = 0)
    (hinv : ContinuousAt (Equiv.ofBijective h hbij).symm 0)
    {k m : ℕ} (hm : 1 ≤ m) (F : FiniteSubsets K k) :
    ∃ (r : ℕ) (φ : Fin r → StrongDual ℝ E),
      1 ≤ r ∧
        {μ : StrongDual ℝ E | ∃ hμ : μ ∈ arcSet hE, (F, ⟨μ, hμ⟩) ∈ supportRel hE h k m} ⊆
          arcSet hE ∩ (Submodule.span ℝ (Set.range φ) : Set (StrongDual ℝ E)) ∧
        {μ : StrongDual ℝ E | ∃ hμ : μ ∈ arcSet hE, (F, ⟨μ, hμ⟩) ∈ supportRel hE h k m}.Finite ∧
        {μ : StrongDual ℝ E | ∃ hμ : μ ∈ arcSet hE, (F, ⟨μ, hμ⟩) ∈ supportRel hE h k m}.ncard ≤
          r := by
  classical
  obtain ⟨r, φ, hr_ge, hspan⟩ :=
    exists_dual_span_of_finite_set hbij h0 hinv F.finite hm
  let V : Submodule ℝ (StrongDual ℝ E) := Submodule.span ℝ (Set.range φ)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hsub : {μ : StrongDual ℝ E | ∃ hμ : μ ∈ arcSet hE, (F, ⟨μ, hμ⟩) ∈ supportRel hE h k m} ⊆
      arcSet hE ∩ (V : Set (StrongDual ℝ E)) := by
    rintro μ ⟨hμ, hrel⟩
    exact ⟨hμ, hspan μ hrel⟩
  have hsub_comm : arcSet hE ∩ (V : Set (StrongDual ℝ E)) =
      (V : Set (StrongDual ℝ E)) ∩ arcSet hE := Set.inter_comm _ _
  obtain ⟨hVP_fin, hVP_card⟩ := finite_and_ncard_inter_arcSet_le hE V
  have hfib_fin :
      {μ : StrongDual ℝ E | ∃ hμ : μ ∈ arcSet hE, (F, ⟨μ, hμ⟩) ∈ supportRel hE h k m}.Finite :=
    (hsub_comm ▸ hVP_fin).subset hsub
  have hrank_le : Module.finrank ℝ V ≤ r := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
        ≤ (Set.range φ).toFinset.card := finrank_span_le_card (Set.range φ)
      _ = (Finset.univ.image φ).card := by congr 1; ext x; simp
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Fintype.card_fin r
  have hfib_card :
      {μ : StrongDual ℝ E | ∃ hμ : μ ∈ arcSet hE, (F, ⟨μ, hμ⟩) ∈ supportRel hE h k m}.ncard ≤
        r :=
    ((Set.ncard_le_ncard hsub (hsub_comm ▸ hVP_fin)).trans
      (by simpa [hsub_comm] using hVP_card)).trans hrank_le
  exact ⟨r, φ, hr_ge, hsub, hfib_fin, hfib_card⟩

/-- Subtype-fiber finiteness consequence of `lem_fixed_support`: for fixed `F ∈ 𝓕_k(K)` and
`m ≥ 1`, `{μ : arcSet hE | (F, μ) ∈ supportRel hE h k m}` is finite. -/
theorem finite_fiber_supportRel {K : Type*} [TopologicalSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    {h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E}
    (hbij : Function.Bijective h) (h0 : h 0 = 0)
    (hinv : ContinuousAt (Equiv.ofBijective h hbij).symm 0)
    {k m : ℕ} (hm : 1 ≤ m) (F : FiniteSubsets K k) :
    {μ : arcSet hE | (F, μ) ∈ supportRel hE h k m}.Finite := by
  obtain ⟨_, _, _, _, hfin, _⟩ := lem_fixed_support hE hbij h0 hinv hm F
  refine hfin.preimage (Subtype.val_injective.injOn) |>.subset ?_
  intro μ hμ
  exact ⟨μ.2, hμ⟩

end FixedSupport

end Papers.arxiv_2608_17549
