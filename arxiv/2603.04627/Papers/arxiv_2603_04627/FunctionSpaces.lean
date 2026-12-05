module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_04627.SetOpenTopologies
public import Papers.arxiv_2603_04627.FunctionCompleteness

/-!
# Continuous and Uniform Limit Theorems on Function Base Spaces

Formalization of Lemma 5.11, Theorem 5.12, and
Remark 5.13 (lines 836–884) of Earnest Akofor, *Completeness of topological spaces: An
induction-free review* (`arXiv:2603.04627v1`, `Completeness.tex`),
verified under standard Lean axioms.

## Main declarations

- **Bi-net evaluation lemmas**:
  `BaseSpace.approaches_bi_eval_of_continuous`, `BaseSpace.approaches_bi_eval_of_isUniformMap`.
- **Continuous and uniform limit theorems**:
  `BaseSpace.continuous_of_tendstoUniformlyBase`, `BaseSpace.continuousFunctionsSet`,
  `BaseSpace.isClosed_continuousFunctionsSet`, `BaseSpace.isComplete_continuousFunctionsSet`,
  `BaseSpace.isUniformMap_of_tendstoUniformlyBase`, `BaseSpace.uniformFunctionsSet`,
  `BaseSpace.isClosed_uniformFunctionsSet`, `BaseSpace.isComplete_uniformFunctionsSet`.
- **Compact-convergence extension and Remark 5.13 counterexample**:
  `BaseSpace.continuous_of_tendstoUniformlyOnFamily_compact`,
  `BaseSpace.continuousCompactConvSet`, `BaseSpace.isClosed_continuousCompactConvSet`,
  `BaseSpace.isComplete_continuousCompactConvSet`, `BaseSpace.boolPartitionBase`,
  `BaseSpace.isPartitionBase_boolPartitionBase`, `BaseSpace.isComplete_boolPartitionBase`,
  `BaseSpace.exists_continuous_isUniformMap_tendsto_pi_not_continuous_onePointNat`.
- **Joint non-vacuity witnesses (`OnePoint ℕ → Bool`)**:
  `BaseSpace.isComplete_continuousFunctionsSet_onePointNat_bool`,
  `BaseSpace.isComplete_uniformFunctionsSet_onePointNat_bool`,
  `BaseSpace.isComplete_continuousCompactConvSet_onePointNat_bool`.

## Source correspondence

- `Completeness.tex` (`arXiv:2603.04627v1`, lines 836–884):
  - `\label{ContUlmLmm}` (lines 836–850): `approaches_bi_eval_of_continuous`,
    `approaches_bi_eval_of_isUniformMap`.
  - `\label{ContUlmThm}` (lines 852–880): `continuous_of_tendstoUniformlyBase`,
    `isClosed_continuousFunctionsSet`, `isComplete_continuousFunctionsSet`,
    `isUniformMap_of_tendstoUniformlyBase`, `isClosed_uniformFunctionsSet`,
    `isComplete_uniformFunctionsSet`.
  - Remark 5.13 (lines 882–884): `continuous_of_tendstoUniformlyOnFamily_compact`,
    `isClosed_continuousCompactConvSet`, `isComplete_continuousCompactConvSet`,
    `exists_continuous_isUniformMap_tendsto_pi_not_continuous_onePointNat`.

## Formalization notes

- In `\label{ContUlmLmm}` and `\label{ContUlmThm}` (lines 837 & 853), the target graded base
  `BX` must be a partition base (`BX.IsPartitionBase`, not merely `IsLocallySymmetric`), since
  completeness and local symmetry of `(X^Y, \tau_{uc}, \mathcal{B})` require `IsPartitionBase`
  (`not_isComplete_homUniformGradedBase_natBoolOverlap`). Meanwhile, `BX.IsComplete` is not needed
  for `approaches_bi_eval_of_*` or for the limit map to stay continuous/uniform, only for
  completeness of the ambient function space `C(Y, X)` and `UC(Y, X)`.
- In Remark 5.13 (lines 882–884), Lemma 5.11 and Theorem 5.12 do not extend to arbitrary
  topologies `\tau \supseteq \tau_p` such as `\tau_p = \tau_{uc|_{\mathrm{Singlt}(Y)}}`
  (`exists_continuous_isUniformMap_tendsto_pi_not_continuous_onePointNat`), though they do extend
  to `\tau_{cc} = \tau_{uc|_{K(Y)}}` on any locally compact domain `Y`
  (`continuous_of_tendstoUniformlyOnFamily_compact`, `isComplete_continuousCompactConvSet`).
-/

public section

namespace Papers.arxiv_2603_04627

open Filter Set Topology

universe u v w

namespace BaseSpace

section LimitTheoremsAndRemark

variable {Y X : Type u} {E : Type v} {EY : Type w}

/-- Lemma 5.11(i) (`\label{ContUlmLmm}`, repaired with `BX.IsPartitionBase`): if `u` is a net
of continuous maps converging uniformly to `f` (`TendstoUniformlyBase BX u f`) and `yNet`
converges to `y₀` in `Y`, then the bi-net `(i, j) ↦ u i (yNet j)` approaches `i ↦ u i y₀` in
`BX`. -/
theorem approaches_bi_eval_of_continuous [TopologicalSpace Y] [TopologicalSpace X]
    {BX : GradedBase X E} (hBX : BX.IsPartitionBase)
    {u : DirectedNet (Y → X)} {f : Y → X}
    (hcont : ∀ i : u.index, Continuous (u.toFun i))
    (hu : TendstoUniformlyBase BX u f)
    {yNet : DirectedNet Y} {y₀ : Y} (hy : yNet.Tendsto y₀) :
    BX.Approaches
      (DirectedNet.bi u.directed yNet.directed fun i j ↦ u.toFun i (yNet.toFun j))
      (u.comp fun g ↦ g y₀) := by
  classical
  let u_fn : DirectedNet (UniformSpaceFn (Y := Y) BX) := u.comp (WithTopology.toTopology _)
  have hu_tend : u_fn.Tendsto (WithTopology.toTopology _ f) := by
    rw [tendsto_uniformSpaceFn_iff]
    exact hu
  have hu_cauchy : (homUniformGradedBase (Y := Y) BX).IsCauchy u_fn :=
    GradedBase.tendsto_isCauchy_of_isLocallySymmetric
      (isPartitionBase_homUniformGradedBase hBX).isLocallySymmetric hu_tend
  have hcomp_eval : u_fn.comp (evalUniform BX y₀) = u.comp (fun g ↦ g y₀) := by
    cases u with
    | mk idx rel dir g =>
      dsimp only [u_fn]
      rw [DirectedNet.comp_def, DirectedNet.comp_def]
      congr 1
      funext i
      simp only [Function.comp_apply, evalUniform_apply]
  have hpt_cauchy : BX.IsCauchy (u.comp fun g ↦ g y₀) :=
    hcomp_eval ▸ isCauchy_evalUniform BX hu_cauchy y₀
  intro ε O
  obtain ⟨i₁, hi₁⟩ := (GradedBase.isCauchy_iff_approaches_self.mp hpt_cauchy) ε O
  obtain ⟨i₀, hi₀⟩ := u.directed.directed i₁ i₁
  refine ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨i₂, hi₂⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hi₁ i (u.directed.trans hi hi₀.1))
  let Of : Y → Set X := fun y ↦ (BX.isCover ε (f y)).choose
  have hOf : ∀ y : Y, Of y ∈ BX.cover ε ∧ f y ∈ Of y := fun y ↦
    (BX.isCover ε (f y)).choose_spec
  obtain ⟨i_u, hi_u⟩ := tendstoUniformlyBase_iff.mp hu ε Of hOf
  obtain ⟨i_com, hi_com_u, hi_com_2⟩ := u.directed.directed i_u i₂
  have hOf_eq_Oi : Of y₀ = O i :=
    hBX ε (Of y₀) (O i) (u.toFun i_com y₀) (hOf y₀).1 (O.mem_cover i)
      (hi_u i_com hi_com_u y₀) (hi₂ i_com hi_com_2)
  have h_open_Of : IsOpen (Of y₀) := BX.isOpen_mem ε (Of y₀) (hOf y₀).1
  obtain ⟨j_u, hj_u⟩ := DirectedNet.tendsto_iff.mp (hy.comp (hcont i_com)) (Of y₀)
    (h_open_Of.mem_nhds (hi_u i_com hi_com_u y₀))
  refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨(i_u, j_u), fun p hp ↦ ?_⟩
  have hOf_p2_eq : Of (yNet.toFun p.2) = Of y₀ :=
    hBX ε (Of (yNet.toFun p.2)) (Of y₀) (u.toFun i_com (yNet.toFun p.2))
      (hOf (yNet.toFun p.2)).1 (hOf y₀).1 (hi_u i_com hi_com_u (yNet.toFun p.2)) (hj_u p.2 hp.2)
  rw [← hOf_eq_Oi, ← hOf_p2_eq]
  exact hi_u p.1 hp.1 (yNet.toFun p.2)

/-- Lemma 5.11(ii) (`\label{ContUlmLmm}`, repaired with `BX.IsPartitionBase`): if `u` is a net
of uniform maps `(Y, BY) → (X, BX)` converging uniformly to `f` (`TendstoUniformlyBase BX u f`)
and `BY.Approaches y₁ y₂`, then the bi-net `(i, j) ↦ u i (y₁ j)` approaches `(i, k) ↦ u i (y₂ k)`
in `BX`. -/
theorem approaches_bi_eval_of_isUniformMap [TopologicalSpace Y] [TopologicalSpace X]
    {BY : GradedBase Y EY} {BX : GradedBase X E} (hBX : BX.IsPartitionBase)
    {u : DirectedNet (Y → X)} {f : Y → X}
    (hunif : ∀ i : u.index, BY.IsUniformMap BX (u.toFun i))
    (hu : TendstoUniformlyBase BX u f)
    {y₁ y₂ : DirectedNet Y} (hy : BY.Approaches y₁ y₂) :
    BX.Approaches
      (DirectedNet.bi u.directed y₁.directed fun i j ↦ u.toFun i (y₁.toFun j))
      (DirectedNet.bi u.directed y₂.directed fun i k ↦ u.toFun i (y₂.toFun k)) := by
  classical
  intro ε P
  let Of : Y → Set X := fun y ↦ (BX.isCover ε (f y)).choose
  have hOf : ∀ y : Y, Of y ∈ BX.cover ε ∧ f y ∈ Of y := fun y ↦
    (BX.isCover ε (f y)).choose_spec
  obtain ⟨i_u, hi_u⟩ := tendstoUniformlyBase_iff.mp hu ε Of hOf
  obtain ⟨i₁, hi₁, _⟩ := u.directed.directed i_u i_u
  have h_y2_app : BX.Approaches (y₁.comp (u.toFun i₁)) (y₂.comp (u.toFun i₁)) := hunif i₁ hy
  let Q : GradedBase.HomogeneousSelection BX ε (y₂.comp (u.toFun i₁)) :=
    { toFun := fun k ↦ Of (y₂.toFun k)
      mem_cover := fun k ↦ (hOf (y₂.toFun k)).1
      mem_toFun := fun k ↦ hi_u i₁ hi₁ (y₂.toFun k) }
  obtain ⟨k₀, hk₀⟩ := h_y2_app ε Q
  refine ⟨(i_u, k₀), fun q hq ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hk₀ q.2 hq.2)
  refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨(i_u, j₀), fun p hp ↦ ?_⟩
  have h_y2_eq : Of (y₂.toFun q.2) = P q :=
    hBX ε (Of (y₂.toFun q.2)) (P q) (u.toFun q.1 (y₂.toFun q.2))
      (hOf (y₂.toFun q.2)).1 (P.mem_cover q) (hi_u q.1 hq.1 (y₂.toFun q.2)) (P.mem_toFun q)
  have h_y1_eq : Of (y₁.toFun p.2) = Of (y₂.toFun q.2) :=
    hBX ε (Of (y₁.toFun p.2)) (Of (y₂.toFun q.2)) (u.toFun i₁ (y₁.toFun p.2))
      (hOf (y₁.toFun p.2)).1 (hOf (y₂.toFun q.2)).1 (hi_u i₁ hi₁ (y₁.toFun p.2)) (hj₀ p.2 hp.2)
  rw [← h_y2_eq, ← h_y1_eq]
  exact hi_u p.1 hp.1 (y₁.toFun p.2)

/-- Uniform limit of a net of continuous maps is continuous (Theorem 5.12(i),
repaired with `BX.IsPartitionBase`, without requiring `BX.IsComplete`). -/
theorem continuous_of_tendstoUniformlyBase [TopologicalSpace Y] [TopologicalSpace X]
    {BX : GradedBase X E} (hBX : BX.IsPartitionBase)
    {u : DirectedNet (Y → X)} {f : Y → X}
    (hcont : ∀ i : u.index, Continuous (u.toFun i))
    (hu : TendstoUniformlyBase BX u f) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  rw [← closure_subset_iff_isClosed]
  intro y₀ hy₀
  obtain ⟨D, r, y, hr, hyC, hy_tend⟩ := mem_closure_iff_exists_isNetTendsto.mp hy₀
  let yNet : DirectedNet Y := DirectedNet.ofRel r hr y
  have hyNet_tend : yNet.Tendsto y₀ := hy_tend
  have hbi := approaches_bi_eval_of_continuous hBX hcont hu hyNet_tend
  let u_fn : DirectedNet (UniformSpaceFn (Y := Y) BX) := u.comp (WithTopology.toTopology _)
  have hu_tend : u_fn.Tendsto (WithTopology.toTopology _ f) :=
    (tendsto_uniformSpaceFn_iff BX u_fn _).mpr hu
  have hpt : ∀ y_idx : Y, (u.comp fun g ↦ g y_idx).Tendsto (f y_idx) := fun y_idx ↦ by
    have hev := tendsto_evalUniform BX hu_tend y_idx
    have hcomp_eq : u_fn.comp (evalUniform BX y_idx) = u.comp (fun g ↦ g y_idx) := by
      cases u with
      | mk idx rel dir g =>
        dsimp only [u_fn]
        rw [DirectedNet.comp_def, DirectedNet.comp_def]
        congr 1
        funext i
        simp only [Function.comp_apply, evalUniform_apply]
    rw [hcomp_eq] at hev
    simpa only [evalUniform_apply] using hev
  let r_punit : PUnit.{u + 1} → PUnit.{u + 1} → Prop := fun _ _ ↦ True
  have hdir_punit : IsDirectedRel r_punit :=
    ⟨⟨PUnit.unit⟩, fun _ _ _ _ _ ↦ trivial, fun _ _ ↦ ⟨PUnit.unit, trivial, trivial⟩⟩
  let v_bi : u.index → PUnit.{u + 1} → X := fun i _ ↦ u.toFun i y₀
  have hbi' : BX.Approaches
      (DirectedNet.bi u.directed yNet.directed fun i j ↦ u.toFun i (yNet.toFun j))
      (DirectedNet.bi u.directed hdir_punit v_bi) := by
    intro ε O
    let O' : GradedBase.HomogeneousSelection BX ε (u.comp fun g ↦ g y₀) :=
      ⟨fun i ↦ O (i, PUnit.unit), fun i ↦ O.mem_cover (i, PUnit.unit),
        fun i ↦ O.mem_toFun (i, PUnit.unit)⟩
    obtain ⟨i₀, hi₀⟩ := hbi ε O'
    exact ⟨(i₀, PUnit.unit), fun p hp ↦ hi₀ p.1 hp.1⟩
  have hmarg := hBX.isLocallySymmetric.approaches_of_bi_marginal u.directed yNet.directed
    u.directed hdir_punit hbi' (fun j ↦ hpt (yNet.toFun j)) (fun _ ↦ hpt y₀)
  have hfy_tend : (yNet.comp f).Tendsto (f y₀) := by
    rw [← BX.approaches_const_iff_tendsto]
    intro ε O
    let O' : GradedBase.HomogeneousSelection BX ε
        (DirectedNet.ofRel r_punit hdir_punit (fun _ : PUnit.{u + 1} ↦ f y₀)) :=
      ⟨fun _ ↦ O PUnit.unit, fun _ ↦ O.mem_cover PUnit.unit, fun _ ↦ O.mem_toFun PUnit.unit⟩
    obtain ⟨_, hj₀⟩ := hmarg ε O'
    exact ⟨PUnit.unit, fun _ _ ↦ hj₀ PUnit.unit trivial⟩
  exact mem_preimage.mpr (hC.closure_eq ▸ mem_closure_iff_exists_isNetTendsto.mpr
    ⟨yNet.index, yNet.rel, (yNet.comp f).toFun, yNet.directed, fun d ↦ hyC d, hfy_tend⟩)

/-- The subset of continuous functions `Y → X` inside `UniformSpaceFn BX`. -/
def continuousFunctionsSet [TopologicalSpace Y] [TopologicalSpace X] (BX : GradedBase X E) :
    Set (UniformSpaceFn (Y := Y) BX) :=
  {g : UniformSpaceFn (Y := Y) BX | Continuous (WithTopology.ofTopology g)}

@[simp, grind =]
theorem mem_continuousFunctionsSet_iff [TopologicalSpace Y] [TopologicalSpace X]
    {BX : GradedBase X E} {g : UniformSpaceFn (Y := Y) BX} :
    g ∈ continuousFunctionsSet BX ↔ Continuous (WithTopology.ofTopology g) := by exact Iff.rfl

/-- Theorem 5.12(i): `C(Y, X)` is closed in `UniformSpaceFn BX` when
`BX.IsPartitionBase`. -/
theorem isClosed_continuousFunctionsSet [TopologicalSpace Y] [TopologicalSpace X]
    {BX : GradedBase X E} (hBX : BX.IsPartitionBase) :
    IsClosed (continuousFunctionsSet (Y := Y) BX) := by
  rw [isClosed_uniformOnSpace_iff, isUniformlyClosedOnFamilyUniv_iff]
  intro u f hu hconv
  rw [← tendstoUniformlyBase_iff_singleton_univ] at hconv
  have hu' : ∀ i : u.index, Continuous (u.toFun i) := fun i ↦ by
    have hi := hu i
    rwa [Set.mem_preimage, mem_continuousFunctionsSet_iff] at hi
  rw [Set.mem_preimage, mem_continuousFunctionsSet_iff]
  exact continuous_of_tendstoUniformlyBase hBX hu' hconv

/-- Theorem 5.12(i): when `BX` is a complete partition graded base, the
subspace `C(Y, X)` is complete in `(homUniformGradedBase BX).restrict`. -/
theorem isComplete_continuousFunctionsSet [TopologicalSpace Y] [TopologicalSpace X]
    {BX : GradedBase X E} (hBX : BX.IsPartitionBase) (hcomp : BX.IsComplete) :
    ((homUniformGradedBase (Y := Y) BX).restrict (continuousFunctionsSet (Y := Y) BX)).IsComplete :=
  (isComplete_homUniformGradedBase hBX hcomp).isComplete_restrict_of_isClosed
    (isClosed_continuousFunctionsSet hBX)

/-- Uniform limit of a net of uniform maps `(Y, BY) → (X, BX)` is uniform (Theorem 5.12(ii),
repaired with `BX.IsPartitionBase`, without requiring `BX.IsComplete`). -/
theorem isUniformMap_of_tendstoUniformlyBase [TopologicalSpace Y] [TopologicalSpace X]
    {BY : GradedBase Y EY} {BX : GradedBase X E} (hBX : BX.IsPartitionBase)
    {u : DirectedNet (Y → X)} {f : Y → X}
    (hunif : ∀ i : u.index, BY.IsUniformMap BX (u.toFun i))
    (hu : TendstoUniformlyBase BX u f) : BY.IsUniformMap BX f := by
  intro y₁ y₂ hy
  have hbi := approaches_bi_eval_of_isUniformMap hBX hunif hu hy
  let u_fn : DirectedNet (UniformSpaceFn (Y := Y) BX) := u.comp (WithTopology.toTopology _)
  have hu_tend : u_fn.Tendsto (WithTopology.toTopology _ f) :=
    (tendsto_uniformSpaceFn_iff BX u_fn _).mpr hu
  have hpt : ∀ y_idx : Y, (u.comp fun g ↦ g y_idx).Tendsto (f y_idx) := fun y_idx ↦ by
    have hev := tendsto_evalUniform BX hu_tend y_idx
    have hcomp_eq : u_fn.comp (evalUniform BX y_idx) = u.comp (fun g ↦ g y_idx) := by
      cases u with
      | mk idx rel dir g =>
        dsimp only [u_fn]
        rw [DirectedNet.comp_def, DirectedNet.comp_def]
        congr 1
        funext i
        simp only [Function.comp_apply, evalUniform_apply]
    rw [hcomp_eq] at hev
    simpa only [evalUniform_apply] using hev
  exact hBX.isLocallySymmetric.approaches_of_bi_marginal u.directed y₁.directed
    u.directed y₂.directed hbi (fun j ↦ hpt (y₁.toFun j)) (fun k ↦ hpt (y₂.toFun k))

/-- The subset of `(BY, BX)`-uniform functions `Y → X` inside `UniformSpaceFn BX`. -/
def uniformFunctionsSet [TopologicalSpace Y] [TopologicalSpace X] (BY : GradedBase Y EY)
    (BX : GradedBase X E) : Set (UniformSpaceFn (Y := Y) BX) :=
  {g : UniformSpaceFn (Y := Y) BX | BY.IsUniformMap BX (WithTopology.ofTopology g)}

@[simp, grind =]
theorem mem_uniformFunctionsSet_iff [TopologicalSpace Y] [TopologicalSpace X]
    {BY : GradedBase Y EY} {BX : GradedBase X E} {g : UniformSpaceFn (Y := Y) BX} :
    g ∈ uniformFunctionsSet BY BX ↔ BY.IsUniformMap BX (WithTopology.ofTopology g) := by
  exact Iff.rfl

/-- Theorem 5.12(ii): `UC(Y, X)` is closed in `UniformSpaceFn BX` when
`BX.IsPartitionBase`. -/
theorem isClosed_uniformFunctionsSet [TopologicalSpace Y] [TopologicalSpace X]
    (BY : GradedBase Y EY) {BX : GradedBase X E} (hBX : BX.IsPartitionBase) :
    IsClosed (uniformFunctionsSet (Y := Y) BY BX) := by
  rw [isClosed_uniformOnSpace_iff, isUniformlyClosedOnFamilyUniv_iff]
  intro u f hu hconv
  rw [← tendstoUniformlyBase_iff_singleton_univ] at hconv
  have hu' : ∀ i : u.index, BY.IsUniformMap BX (u.toFun i) := fun i ↦ by
    have hi := hu i
    rwa [Set.mem_preimage, mem_uniformFunctionsSet_iff] at hi
  rw [Set.mem_preimage, mem_uniformFunctionsSet_iff]
  exact isUniformMap_of_tendstoUniformlyBase hBX hu' hconv

/-- Theorem 5.12(ii): when `BX` is a complete partition graded base, the
subspace `UC(Y, X)` is complete in `(homUniformGradedBase BX).restrict`. -/
theorem isComplete_uniformFunctionsSet [TopologicalSpace Y] [TopologicalSpace X]
    (BY : GradedBase Y EY) {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) (hcomp : BX.IsComplete) :
    ((homUniformGradedBase (Y := Y) BX).restrict
      (uniformFunctionsSet (Y := Y) BY BX)).IsComplete :=
  (isComplete_homUniformGradedBase hBX hcomp).isComplete_restrict_of_isClosed
    (isClosed_uniformFunctionsSet BY hBX)

/-- Remark 5.13 (positive compact-convergence version): on a locally compact domain `Y`, a net of
continuous maps converging uniformly on compact sets (`homCompactConvTopology BX`) has continuous
limit. -/
theorem continuous_of_tendstoUniformlyOnFamily_compact [TopologicalSpace Y] [TopologicalSpace X]
    [WeaklyLocallyCompactSpace Y] {BX : GradedBase X E} (hBX : BX.IsPartitionBase)
    {u : DirectedNet (Y → X)} {f : Y → X}
    (hcont : ∀ i : u.index, Continuous (u.toFun i))
    (hu : TendstoUniformlyOnFamily BX u f (compactFamily Y)) : Continuous f := by
  classical
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨K, hK, hKy₀⟩ := exists_compact_mem_nhds y₀
  let uK : DirectedNet (K → X) := u.comp (fun g (k : K) ↦ g k.1)
  have hcontK : ∀ i : uK.index, Continuous (uK.toFun i) := fun i ↦
    (hcont i).comp continuous_subtype_val
  have huK : TendstoUniformlyBase BX uK (fun k : K ↦ f k.1) := by
    rw [tendstoUniformlyBase_iff]
    intro ε O hO
    let O' : Y → Set X := fun y ↦
      if hy : y ∈ K then O ⟨y, hy⟩ else (BX.isCover ε (f y)).choose
    have hO' : ∀ y ∈ K, O' y ∈ BX.cover ε ∧ f y ∈ O' y := fun y hy ↦ by
      simp only [O', hy, ↓reduceDIte]
      exact hO ⟨y, hy⟩
    obtain ⟨i₀, hi₀⟩ := tendstoUniformlyOnBase_iff.mp
      (tendstoUniformlyOnFamily_iff.mp hu K (mem_compactFamily_iff.mpr hK)) ε O' hO'
    refine ⟨i₀, fun i hi k ↦ ?_⟩
    have hm := hi₀ i hi k.1 k.2
    simp only [O', k.2, ↓reduceDIte] at hm
    exact hm
  have hcont_fK : Continuous (fun k : K ↦ f k.1) :=
    continuous_of_tendstoUniformlyBase hBX hcontK huK
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_fK).continuousAt hKy₀

/-- The subset of continuous functions `Y → X` inside `UniformOnSpace BX (compactFamily Y)`. -/
def continuousCompactConvSet [TopologicalSpace Y] [TopologicalSpace X] (BX : GradedBase X E) :
    Set (UniformOnSpace (Y := Y) BX (compactFamily Y)) :=
  {g | Continuous (WithTopology.ofTopology g)}

@[simp, grind =]
theorem mem_continuousCompactConvSet_iff [TopologicalSpace Y] [TopologicalSpace X]
    {BX : GradedBase X E} {g : UniformOnSpace (Y := Y) BX (compactFamily Y)} :
    g ∈ continuousCompactConvSet BX ↔ Continuous (WithTopology.ofTopology g) := by exact Iff.rfl

/-- Remark 5.13 (positive part): on a locally compact domain `Y`, `C(Y, X)` is closed in
`UniformOnSpace BX (compactFamily Y)` when `BX.IsPartitionBase`. -/
theorem isClosed_continuousCompactConvSet [TopologicalSpace Y] [TopologicalSpace X]
    [WeaklyLocallyCompactSpace Y] {BX : GradedBase X E} (hBX : BX.IsPartitionBase) :
    IsClosed (continuousCompactConvSet (Y := Y) BX) := by
  rw [isClosed_uniformOnSpace_iff, isUniformlyClosedOnFamilyUniv_iff]
  intro u f hu hconv
  have hu' : ∀ i : u.index, Continuous (u.toFun i) := fun i ↦ by
    have hi := hu i
    rwa [Set.mem_preimage, mem_continuousCompactConvSet_iff] at hi
  rw [Set.mem_preimage, mem_continuousCompactConvSet_iff]
  exact continuous_of_tendstoUniformlyOnFamily_compact hBX hu' hconv

/-- Remark 5.13 (positive completeness part): on a locally compact domain `Y`, when `BX` is a
complete partition graded base, `C(Y, X)` is complete in
`(homUniformOnGradedBase BX (compactFamily Y)).restrict`. -/
theorem isComplete_continuousCompactConvSet [TopologicalSpace Y] [TopologicalSpace X]
    [WeaklyLocallyCompactSpace Y] {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) (hcomp : BX.IsComplete) :
    ((homUniformOnGradedBase (Y := Y) BX (compactFamily Y)).restrict
      (continuousCompactConvSet (Y := Y) BX)).IsComplete :=
  (isComplete_homUniformOnGradedBase hBX hcomp sUnion_compactFamily_eq_univ)
    |>.isComplete_restrict_of_isClosed (isClosed_continuousCompactConvSet hBX)

/-- Canonical discrete partition graded base on `Bool` graded by `Unit` (`{{false}, {true}}`). -/
def boolPartitionBase : GradedBase Bool Unit :=
  GradedBase.ofBasis
    (fun _ ↦ {({false} : Set Bool), ({true} : Set Bool)})
    (fun _ _ _ ↦ isOpen_discrete _)
    (fun _ b ↦ by
      cases b
      · exact ⟨{false}, Or.inl rfl, rfl⟩
      · exact ⟨{true}, Or.inr rfl, rfl⟩)
    (fun b _ hb _ ↦ by
      cases b
      · exact ⟨(), {false}, Or.inl rfl, rfl, by simpa using hb⟩
      · exact ⟨(), {true}, Or.inr rfl, rfl, by simpa using hb⟩)

/-- `boolPartitionBase` is a partition graded base on discrete `Bool`. -/
theorem isPartitionBase_boolPartitionBase : boolPartitionBase.IsPartitionBase := by
  intro _ s₁ s₂ b hs₁ hs₂ hb₁ hb₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · rfl
  · exact absurd (Set.mem_singleton_iff.mp hb₁ ▸ hb₂) Bool.false_ne_true
  · exact absurd (Set.mem_singleton_iff.mp hb₂ ▸ hb₁) Bool.false_ne_true
  · rfl

/-- `boolPartitionBase` is complete (finite compact `sb`-space). -/
theorem isComplete_boolPartitionBase : boolPartitionBase.IsComplete :=
  isPartitionBase_boolPartitionBase.isLocallySymmetric.isComplete_of_finite

/-- Joint non-vacuity witness for `isComplete_continuousFunctionsSet` on `OnePoint ℕ → Bool`. -/
theorem isComplete_continuousFunctionsSet_onePointNat_bool :
    ((homUniformGradedBase (Y := OnePoint ℕ) boolPartitionBase).restrict
      (continuousFunctionsSet (Y := OnePoint ℕ) boolPartitionBase)).IsComplete :=
  isComplete_continuousFunctionsSet isPartitionBase_boolPartitionBase isComplete_boolPartitionBase

/-- Joint non-vacuity witness for `isComplete_uniformFunctionsSet` on `OnePoint ℕ → Bool`. -/
theorem isComplete_uniformFunctionsSet_onePointNat_bool :
    ((homUniformGradedBase (Y := OnePoint ℕ) boolPartitionBase).restrict
      (uniformFunctionsSet (Y := OnePoint ℕ) onePointNatGradedBase boolPartitionBase)).IsComplete :=
  isComplete_uniformFunctionsSet onePointNatGradedBase isPartitionBase_boolPartitionBase
    isComplete_boolPartitionBase

/-- Joint non-vacuity witness for `isComplete_continuousCompactConvSet` on `OnePoint ℕ → Bool`.
-/
theorem isComplete_continuousCompactConvSet_onePointNat_bool :
    ((homUniformOnGradedBase (Y := OnePoint ℕ) boolPartitionBase
        (compactFamily (OnePoint ℕ))).restrict
      (continuousCompactConvSet (Y := OnePoint ℕ) boolPartitionBase)).IsComplete :=
  isComplete_continuousCompactConvSet isPartitionBase_boolPartitionBase isComplete_boolPartitionBase

/-- Erratum witness for Remark 5.13: Lemma 5.11 and Theorem 5.12 do not extend to arbitrary
topologies `τ ⊇ τ_p` such as `τ_p` itself! On compact Hausdorff `sb`-spaces `OnePoint ℕ` and
`Bool`, the sequence `f_k y := decide (y ∉ some '' range k)` consists of continuous uniform maps
converging in `Pi.topologicalSpace` (`τ_p`) to the discontinuous non-uniform indicator of `∞`. -/
theorem exists_continuous_isUniformMap_tendsto_pi_not_continuous_onePointNat :
    ∃ (fSeq : ℕ → (OnePoint ℕ → Bool)) (f : OnePoint ℕ → Bool),
      (∀ k : ℕ, Continuous (fSeq k) ∧
        onePointNatGradedBase.IsUniformMap boolPartitionBase (fSeq k)) ∧
      @DirectedNet.Tendsto (OnePoint ℕ → Bool) Pi.topologicalSpace (DirectedNet.ofSeq fSeq) f ∧
      ¬ Continuous f ∧
      ¬ onePointNatGradedBase.IsUniformMap boolPartitionBase f := by
  classical
  let fSeq : ℕ → (OnePoint ℕ → Bool) := fun k y ↦
    decide (y ∉ (OnePoint.some : ℕ → OnePoint ℕ) '' (Finset.range k : Set ℕ))
  let f : OnePoint ℕ → Bool := fun y ↦ decide (y = OnePoint.infty)
  have hfSeq_cont : ∀ k : ℕ, Continuous (fSeq k) := fun k ↦ by
    rw [continuous_discrete_rng]
    intro b
    have hpre : fSeq k ⁻¹' {b} =
        if b = true then ((OnePoint.some : ℕ → OnePoint ℕ) '' (Finset.range k : Set ℕ))ᶜ
        else (OnePoint.some : ℕ → OnePoint ℕ) '' (Finset.range k : Set ℕ) := by
      ext y; cases b <;> simp [fSeq]
    rw [hpre]
    split_ifs
    · exact OnePoint.isOpen_compl_image_coe.mpr
        ⟨isClosed_discrete _, (Finset.range k).finite_toSet.isCompact⟩
    · exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)
  have hfSeq_unif : ∀ k : ℕ, onePointNatGradedBase.IsUniformMap boolPartitionBase (fSeq k) :=
    fun k ↦ GradedBase.isUniformMap_of_compact_sb isSymmetric_onePointNatGradedBase
      isPartitionBase_boolPartitionBase.isLocallySymmetric (hfSeq_cont k)
  have hconv_pi : @DirectedNet.Tendsto (OnePoint ℕ → Bool) Pi.topologicalSpace
      (DirectedNet.ofSeq fSeq) f := by
    rw [DirectedNet.tendsto_ofSeq_iff, tendsto_pi_nhds]
    intro y
    induction y using OnePoint.rec with
    | infty =>
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      simp [fSeq, f]
    | coe n =>
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨n + 1, fun k hk ↦ ?_⟩
      dsimp only [fSeq, f]
      rw [decide_eq_false (OnePoint.coe_ne_infty n),
        decide_eq_false (fun h ↦ h ⟨n, Finset.mem_range.mpr (Nat.lt_of_succ_le hk), rfl⟩)]
  have hf_not_cont : ¬ Continuous f := fun hcont ↦ by
    have hopen : IsOpen (f ⁻¹' {true}) := hcont.isOpen_preimage {true} (isOpen_discrete _)
    have hpre : f ⁻¹' {true} = ({OnePoint.infty} : Set (OnePoint ℕ)) := by
      ext y; simp [f]
    rw [hpre] at hopen
    have hmem : (OnePoint.infty : OnePoint ℕ) ∈ ({OnePoint.infty} : Set (OnePoint ℕ)) := rfl
    have hfin := ((OnePoint.isOpen_iff_of_mem' hmem).mp hopen).1.finite_of_discrete
    have huniv : ((OnePoint.some : ℕ → OnePoint ℕ) ⁻¹' {OnePoint.infty})ᶜ = Set.univ := by
      ext n; simp
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  have hf_not_unif : ¬ onePointNatGradedBase.IsUniformMap boolPartitionBase f := fun hunif ↦
    hf_not_cont hunif.continuous
  exact ⟨fSeq, f, fun k ↦ ⟨hfSeq_cont k, hfSeq_unif k⟩, hconv_pi, hf_not_cont, hf_not_unif⟩

end LimitTheoremsAndRemark

end BaseSpace

end Papers.arxiv_2603_04627
