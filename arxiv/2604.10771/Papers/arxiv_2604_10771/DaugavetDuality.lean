module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import PaperLib.Analysis.Normed.Daugavet.Basic
public import PaperLib.Analysis.Normed.Daugavet.Examples
public import PaperLib.MeasureTheory.Measure.ScalarRieszMarkov
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_10771.Preliminaries

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Daugavet Duality, Codimension Bounds, and Hyperplane Norm-Attainment Criterion

This module formalizes the weak* coordinate coding of finite-rank operators on $M(K) = C(K)^*$,
the Daugavet duality theorem for finite-codimensional subspaces of Banach spaces with the Daugavet
property, universal codimension bounds, the hyperplane norm-attainment criterion, concrete
non-attaining hyperplanes in $C([0, 1], \mathbb{K})$ and $L^1([0, 1], \mathbb{K})$, and the
annihilator specialization on $C([0, 1], \mathbb{K})$.

## Main declarations

- `Papers.arxiv_2604_10771.preAnnihilator`, `Papers.arxiv_2604_10771.commonKer`,
  `Papers.arxiv_2604_10771.spanDual`: pre-annihilators, finite kernel intersections, and dual
  spans with codimension formulas `finrank_quotient_commonKer_of_linearIndependent` and
  `finrank_quotient_preAnnihilator`.
- `Papers.arxiv_2604_10771.isWeakStarContinuous_regularSubmodule_iff_basis`,
  `Papers.arxiv_2604_10771.isWeakStarContinuous_regularSubmodule_iff_exists_basis`: Lemma 2.2
  characterizing weak*-continuous finite-rank operators on `VectorMeasure.regularSubmodule K 𝕜`.
- `Papers.arxiv_2604_10771.dualRetractionOfPreAnnihilator`,
  `Papers.arxiv_2604_10771.relativeProjectionConstant_preAnnihilator`,
  `Papers.arxiv_2604_10771.exists_isMinimalProjection_preAnnihilator_iff`,
  `Papers.arxiv_2604_10771.relativeProjectionConstant_commonKer`,
  `Papers.arxiv_2604_10771.isMinimalProjection_commonKer_iff`,
  `Papers.arxiv_2604_10771.exists_isMinimalProjection_commonKer_iff`: Theorems 3.1 and 1.1
  establishing `λ(Y, X) = 1 + λ(W, X*)` and the correspondence `Q = (Id_X - P)*`.
- `Papers.arxiv_2604_10771.relativeProjectionConstant_bounds_of_finrank_quotient`,
  `Papers.arxiv_2604_10771.relativeProjectionConstant_ker_eq_two`,
  `Papers.arxiv_2604_10771.exists_isMinimalProjection_ker_iff`: Corollaries 3.2 and 3.3.
- `Papers.arxiv_2604_10771.diracSeriesFunctional`,
  `Papers.arxiv_2604_10771.linearWeightFunctional`: Example 3.4(a) and 3.4(b).
- `relativeProjectionConstant_preAnnihilator_continuousMap_unitInterval`,
  `not_exists_isMinimalProjection_preAnnihilator_continuousMap_unitInterval`,
  `relativeProjectionConstant_preAnnihilator_map_rieszIsometryEquiv_unitInterval`,
  `not_exists_isMinimalProjection_preAnnihilator_map_rieszIsometryEquiv_unitInterval`
  (in `Papers.arxiv_2604_10771`): Corollary 3.5 for finite-codimensional annihilators in
  `C([0, 1], 𝕜)`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1.1 (`\label{thm:intro-duality}`, `lines 145–158`)
- Lemma 2.2 (`\label{lem:wstar-coded}`, `lines 246–267`)
- Theorem 3.1 (`\label{thm:daugavet-duality}`, `lines 278–409`)
- Corollary 3.2 (`\label{thm:daugavet-bounds}`, `lines 411–426`)
- Corollary 3.3 (`\label{cor:hyperplane}`, `lines 428–458`)
- Example 3.4 (`\label{ex:hyperplanes}`, `lines 460–488`)
- Corollary 3.5 (`\label{cor:C01-annihilator}`, `lines 490–505`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Filter Function MeasureTheory Module NormedSpace PaperLib Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Pre-annihilators, common kernels, and dual spans -/

section PreAnnihilator

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The **pre-annihilator** `{x : X | ∀ f ∈ W, f x = 0}` in `X` of a subspace
`W : Submodule 𝕜 (StrongDual 𝕜 X)`. -/
@[expose] def preAnnihilator (W : Submodule 𝕜 (StrongDual 𝕜 X)) : Submodule 𝕜 X where
  carrier := {x : X | ∀ f ∈ W, f x = 0}
  zero_mem' f _ := map_zero f
  add_mem' hx hy f hf := by rw [map_add, hx f hf, hy f hf, add_zero]
  smul_mem' {c x} hx f hf := by rw [map_smul, hx f hf, smul_zero]

@[simp, grind =]
theorem mem_preAnnihilator_iff {W : Submodule 𝕜 (StrongDual 𝕜 X)} {x : X} :
    x ∈ preAnnihilator W ↔ ∀ f ∈ W, f x = 0 :=
  Iff.rfl

/-- The pre-annihilator of any subspace `W : Submodule 𝕜 (StrongDual 𝕜 X)` is closed in `X`. -/
theorem isClosed_preAnnihilator (W : Submodule 𝕜 (StrongDual 𝕜 X)) :
    IsClosed (preAnnihilator W : Set X) := by
  have heq : (preAnnihilator W : Set X) = ⋂ f : W, {x : X | (f : StrongDual 𝕜 X) x = 0} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_eq (f : StrongDual 𝕜 X).continuous continuous_const

/-- The **common kernel** `⋂ j, ker (f j)` in `X` of an indexed family `f : ι → StrongDual 𝕜 X`. -/
@[expose] def commonKer {ι : Type*} (f : ι → StrongDual 𝕜 X) : Submodule 𝕜 X :=
  ⨅ j : ι, LinearMap.ker (f j).toLinearMap

@[simp, grind =]
theorem mem_commonKer_iff {ι : Type*} {f : ι → StrongDual 𝕜 X} {x : X} :
    x ∈ commonKer f ↔ ∀ j : ι, f j x = 0 := by
  simp [commonKer, Submodule.mem_iInf]

/-- The common kernel of any family of bounded linear functionals is closed in `X`. -/
theorem isClosed_commonKer {ι : Type*} (f : ι → StrongDual 𝕜 X) :
    IsClosed (commonKer f : Set X) := by
  have heq : (commonKer f : Set X) = ⋂ j : ι, {x : X | f j x = 0} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_eq (f j).continuous continuous_const

/-- The `𝕜`-linear span in `StrongDual 𝕜 X` of a family `f : ι → StrongDual 𝕜 X`. -/
@[expose] def spanDual {ι : Type*} (f : ι → StrongDual 𝕜 X) : Submodule 𝕜 (StrongDual 𝕜 X) :=
  Submodule.span 𝕜 (Set.range f)

/-- `commonKer f` equals the pre-annihilator of `spanDual f`. -/
theorem commonKer_eq_preAnnihilator_spanDual {ι : Type*} (f : ι → StrongDual 𝕜 X) :
    commonKer f = preAnnihilator (spanDual f) := by
  ext x
  simp only [mem_commonKer_iff, mem_preAnnihilator_iff, spanDual]
  refine ⟨fun hx g hg ↦ Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ hx j) (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) hg,
    fun hx j ↦ hx (f j) (Submodule.subset_span ⟨j, rfl⟩)⟩

private def evalFamilyLinear {ι : Type*} (f : ι → StrongDual 𝕜 X) : X →ₗ[𝕜] (ι → 𝕜) :=
  LinearMap.pi fun j : ι ↦ (f j).toLinearMap

private theorem ker_evalFamilyLinear {ι : Type*} (f : ι → StrongDual 𝕜 X) :
    LinearMap.ker (evalFamilyLinear f) = commonKer f := by
  ext x; simp [evalFamilyLinear, funext_iff]

private theorem surjective_evalFamilyLinear_of_linearIndependent {ι : Type*} [Finite ι]
    {f : ι → StrongDual 𝕜 X} (hf : LinearIndependent 𝕜 f) :
    Function.Surjective (evalFamilyLinear f) := by
  cases nonempty_fintype ι
  classical
  let L : X →ₗ[𝕜] (ι → 𝕜) := evalFamilyLinear f
  let R : Submodule 𝕜 (ι → 𝕜) := LinearMap.range L
  let dualComp : Module.Dual 𝕜 (ι → 𝕜) →ₗ[𝕜] Module.Dual 𝕜 X :=
    (L.rangeRestrict).dualMap.comp (R.subtype).dualMap
  have hcomp_inj : Function.Injective dualComp := by
    intro α β hαβ
    have hsum : ∑ j : ι, (α - β) (Pi.single j 1) • f j = 0 := by
      ext x
      have hx' : (α - β) (L x) = 0 :=
        sub_eq_zero.mpr (congrArg (fun φ : X →ₗ[𝕜] 𝕜 ↦ φ x) hαβ)
      have hx_decomp : L x = ∑ j : ι, (f j x) • Pi.single j (1 : 𝕜) := by
        ext i; simp [L, evalFamilyLinear, Finset.sum_apply, Pi.single_apply]
      rw [hx_decomp, map_sum] at hx'
      simpa [map_smul, smul_eq_mul, mul_comm, FunLike.coe_sum, Finset.sum_apply] using hx'
    have hcoord := Fintype.linearIndependent_iff.mp hf _ hsum
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ j : ι, v j • Pi.single j (1 : 𝕜) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hsub0 : (α - β) v = 0 := by
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [map_smul, hcoord j]
    exact sub_eq_zero.mp hsub0
  have hsub_inj : Function.Injective (R.subtype).dualMap :=
    fun a b hab ↦ hcomp_inj (by simp [dualComp, hab])
  have hfin_le : Module.finrank 𝕜 (Module.Dual 𝕜 (ι → 𝕜)) ≤ Module.finrank 𝕜 (Module.Dual 𝕜 R) :=
    LinearMap.finrank_le_finrank_of_injective hsub_inj
  rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hfin_le
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le R) hfin_le)

/-- For a finite linearly independent family `f : ι → StrongDual 𝕜 X`, there exists a biorthogonal
family `x : ι → X` satisfying `f i (x j) = if i = j then 1 else 0`. -/
theorem exists_dual_kronecker_of_linearIndependent {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ι → StrongDual 𝕜 X} (hf : LinearIndependent 𝕜 f) :
    ∃ x : ι → X, ∀ i j : ι, f i (x j) = if i = j then 1 else 0 := by
  cases nonempty_fintype ι
  have hsurj := surjective_evalFamilyLinear_of_linearIndependent hf
  choose x hx using fun j : ι ↦ hsurj (Pi.single j 1)
  refine ⟨x, fun i j ↦ ?_⟩
  rw [show f i (x j) = (Pi.single j (1 : 𝕜) : ι → 𝕜) i from congrFun (hx j) i,
    Pi.single_apply, eq_comm]

/-- For a finite linearly independent family `f : ι → StrongDual 𝕜 X`, the codimension of
`commonKer f` equals `Fintype.card ι`. -/
theorem finrank_quotient_commonKer_of_linearIndependent {ι : Type*} [Fintype ι]
    {f : ι → StrongDual 𝕜 X} (hf : LinearIndependent 𝕜 f) :
    Module.finrank 𝕜 (X ⧸ commonKer f) = Fintype.card ι := by
  classical
  have hsurj := surjective_evalFamilyLinear_of_linearIndependent hf
  have hquot : (X ⧸ commonKer f) ≃ₗ[𝕜] (ι → 𝕜) := by
    rw [← ker_evalFamilyLinear f]
    exact (LinearMap.quotKerEquivRange (evalFamilyLinear f)).trans
      (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj))
  rw [hquot.finrank_eq]; simp

private theorem spanDual_singleton_finrank_and_preAnnihilator (f : StrongDual 𝕜 X) (hf : f ≠ 0) :
    let W := Submodule.span 𝕜 {f}
    Module.finrank 𝕜 W = 1 ∧ FiniteDimensional 𝕜 W ∧
      preAnnihilator W = LinearMap.ker f.toLinearMap := by
  intro W
  have hW_dim : Module.finrank 𝕜 W = 1 := finrank_span_singleton hf
  refine ⟨hW_dim, FiniteDimensional.of_finrank_pos (by omega), ?_⟩
  ext x
  rw [mem_preAnnihilator_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hx ↦ hx f (Submodule.mem_span_singleton_self f), ?_⟩
  rintro hx g hg
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
  simp [hx]

private theorem basis_coe_sum_repr {ι : Type*} [Fintype ι] (W : Submodule 𝕜 (StrongDual 𝕜 X))
    (b : Module.Basis ι 𝕜 W) {w : StrongDual 𝕜 X} (hw : w ∈ W) :
    w = ∑ j, b.repr ⟨w, hw⟩ j • (b j : StrongDual 𝕜 X) := by
  have h : ((⟨w, hw⟩ : W) : StrongDual 𝕜 X) =
      ((∑ j, b.repr ⟨w, hw⟩ j • b j : W) : StrongDual 𝕜 X) :=
    congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
  simpa only [Submodule.coe_sum, SetLike.val_smul] using h

/-- For any finite-dimensional subspace `W : Submodule 𝕜 (StrongDual 𝕜 X)`, the quotient
`X ⧸ preAnnihilator W` has dimension equal to `Module.finrank 𝕜 W`. -/
theorem finrank_quotient_preAnnihilator (W : Submodule 𝕜 (StrongDual 𝕜 X))
    [FiniteDimensional 𝕜 W] :
    Module.finrank 𝕜 (X ⧸ preAnnihilator W) = Module.finrank 𝕜 W := by
  let b := Module.finBasis 𝕜 W
  let f : Fin (Module.finrank 𝕜 W) → StrongDual 𝕜 X := fun j ↦ (b j : StrongDual 𝕜 X)
  have hf_li : LinearIndependent 𝕜 f :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hspan : spanDual f = W := by
    apply le_antisymm
    · rw [spanDual, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (b j).2
    · intro w hw
      rw [basis_coe_sum_repr W b hw]
      exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [show preAnnihilator W = commonKer f by rw [commonKer_eq_preAnnihilator_spanDual, hspan],
    finrank_quotient_commonKer_of_linearIndependent hf_li, Fintype.card_fin]

/-- The **annihilator** `{f : StrongDual 𝕜 X | ∀ y ∈ Y, f y = 0}` in `StrongDual 𝕜 X` of a
subspace `Y : Submodule 𝕜 X`. -/
@[expose] def dualAnnihilatorSubmodule (Y : Submodule 𝕜 X) : Submodule 𝕜 (StrongDual 𝕜 X) where
  carrier := {f : StrongDual 𝕜 X | ∀ y ∈ Y, f y = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg y hy := by simp [hf y hy, hg y hy]
  smul_mem' {c f} hf y hy := by simp [hf y hy]

@[simp, grind =]
theorem mem_dualAnnihilatorSubmodule_iff {Y : Submodule 𝕜 X} {f : StrongDual 𝕜 X} :
    f ∈ dualAnnihilatorSubmodule Y ↔ ∀ y ∈ Y, f y = 0 :=
  Iff.rfl

end PreAnnihilator

section ClosedSubspaceAnnihilator

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every closed subspace `Y : Submodule 𝕜 X` equals the pre-annihilator of its dual annihilator
`dualAnnihilatorSubmodule Y`. -/
theorem preAnnihilator_dualAnnihilatorSubmodule (Y : Submodule 𝕜 X) (hY : IsClosed (Y : Set X)) :
    preAnnihilator (dualAnnihilatorSubmodule Y) = Y := by
  have : IsClosed (Y : Set X) := hY
  refine le_antisymm (fun x hx ↦ ?_) (fun _ hy _ hf ↦ hf _ hy)
  by_contra hxY
  have hmk : Y.mkQ x ≠ 0 := by rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, -, hφx⟩ := exists_dual_vector 𝕜 (Y.mkQ x) (norm_ne_zero_iff.mpr hmk)
  let f : StrongDual 𝕜 X := φ.comp Y.mkQL
  have hfW : f ∈ dualAnnihilatorSubmodule Y := fun y hy ↦ by
    change φ (Y.mkQ y) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).mpr hy, map_zero]
  have hfx : f x = 0 := hx f hfW
  change φ (Y.mkQ x) = 0 at hfx
  rw [hφx] at hfx
  exact hmk (norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hfx))

/-- For a closed subspace `Y : Submodule 𝕜 X` of finite codimension, `dualAnnihilatorSubmodule Y`
is finite-dimensional with
`Module.finrank 𝕜 (dualAnnihilatorSubmodule Y) = Module.finrank 𝕜 (X ⧸ Y)`. -/
theorem finrank_dualAnnihilatorSubmodule_of_isClosed (Y : Submodule 𝕜 X)
    (hY : IsClosed (Y : Set X)) [FiniteDimensional 𝕜 (X ⧸ Y)] :
    FiniteDimensional 𝕜 (dualAnnihilatorSubmodule Y) ∧
      Module.finrank 𝕜 (dualAnnihilatorSubmodule Y) = Module.finrank 𝕜 (X ⧸ Y) := by
  have : IsClosed (Y : Set X) := hY
  let e : StrongDual 𝕜 (X ⧸ Y) ≃ₗ[𝕜] dualAnnihilatorSubmodule Y :=
    { toFun := fun φ ↦ ⟨φ.comp Y.mkQL, fun y hy ↦ by
        change φ (Y.mkQ y) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).mpr hy, map_zero]⟩
      invFun := fun f ↦ (Y.liftQ (f : StrongDual 𝕜 X).toLinearMap
        (fun y hy ↦ f.2 y hy)).toContinuousLinearMap
      left_inv := fun φ ↦ by ext q; obtain ⟨x, rfl⟩ := Y.mkQ_surjective q; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let eDual : Module.Dual 𝕜 (X ⧸ Y) ≃ₗ[𝕜] dualAnnihilatorSubmodule Y :=
    (LinearMap.toContinuousLinearMap :
      Module.Dual 𝕜 (X ⧸ Y) ≃ₗ[𝕜] StrongDual 𝕜 (X ⧸ Y)).trans e
  refine ⟨Module.Finite.equiv eDual, ?_⟩
  rw [← eDual.finrank_eq, Subspace.dual_finrank_eq]

end ClosedSubspaceAnnihilator

/-! ### Lemma 2.2: Weak*-continuous finite-rank operators on `M(K) = C(K)^*` -/

section RieszWeakStarCoding

variable {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [RCLike 𝕜]

/-- **Lemma 2.2 (given basis).** Weak*-continuous finite-rank operators
`P : VectorMeasure.regularSubmodule K 𝕜 →L[𝕜] E` are represented by continuous coding functions
`g : ι → C(K, 𝕜)` via `P ν = ∑ j, (∫ x, g j x dν) • μ j`. -/
theorem isWeakStarContinuous_regularSubmodule_iff_basis {ι : Type*} [Fintype ι]
    {E : Submodule 𝕜 (MeasureTheory.VectorMeasure.regularSubmodule K 𝕜)}
    (μ : Module.Basis ι 𝕜 E)
    (P : MeasureTheory.VectorMeasure.regularSubmodule K 𝕜 →L[𝕜] E) :
    let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv K 𝕜
    isWeakStarContinuous
        (R.toLinearIsometry.toContinuousLinearMap.comp
          ((E.subtypeL.comp P).comp R.symm.toLinearIsometry.toContinuousLinearMap)) ↔
      ∃ g : ι → C(K, 𝕜), ∀ ν : MeasureTheory.VectorMeasure.regularSubmodule K 𝕜,
        P ν = ∑ j : ι,
          (∫ᵛ x, g j x ∂[ContinuousLinearMap.mul ℝ 𝕜; (ν : MeasureTheory.VectorMeasure K 𝕜)]) •
            μ j := by
  intro R
  let W : Submodule 𝕜 (StrongDual 𝕜 C(K, 𝕜)) := E.map R.toLinearEquiv.toLinearMap
  let eE : E ≃ₗᵢ[𝕜] W := R.submoduleMap E
  let b : Module.Basis ι 𝕜 W := μ.map eE.toLinearEquiv
  let Q : StrongDual 𝕜 C(K, 𝕜) →L[𝕜] W := conjProjection R E P
  have hWQ : W.subtypeL.comp Q =
      R.toLinearIsometry.toContinuousLinearMap.comp
        ((E.subtypeL.comp P).comp R.symm.toLinearIsometry.toContinuousLinearMap) := by
    ext Λ f; exact coe_conjProjection_apply R E P Λ ▸ rfl
  rw [← hWQ, isWeakStarContinuous_subtypeL_comp_iff_basis b Q]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, fun ν ↦ eE.injective ?_⟩
    change eE.toLinearEquiv (P ν) = eE.toLinearEquiv _
    have hleft : eE.toLinearEquiv (P ν) = Q (R ν) :=
      Subtype.ext (by rw [coe_conjProjection_apply, R.symm_apply_apply]; rfl)
    rw [hleft, hg (R ν), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    exact congrArg (· • b j)
      (MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv_apply ν (g j))
  · rintro ⟨g, hg⟩
    refine ⟨g, fun Λ ↦ ?_⟩
    have hmap := congrArg eE.toLinearEquiv (hg (R.symm Λ))
    have hleft : eE.toLinearEquiv (P (R.symm Λ)) = Q Λ :=
      Subtype.ext (coe_conjProjection_apply R E P Λ).symm
    rw [hleft, map_sum] at hmap
    rw [hmap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    exact congrArg (· • b j)
      (MeasureTheory.VectorMeasure.regularSubmodule.integral_rieszIsometryEquiv_symm Λ (g j))

/-- **Lemma 2.2 (existential basis).** -/
theorem isWeakStarContinuous_regularSubmodule_iff_exists_basis
    (E : Submodule 𝕜 (MeasureTheory.VectorMeasure.regularSubmodule K 𝕜))
    [FiniteDimensional 𝕜 E]
    (P : MeasureTheory.VectorMeasure.regularSubmodule K 𝕜 →L[𝕜] E) :
    let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv K 𝕜
    isWeakStarContinuous
        (R.toLinearIsometry.toContinuousLinearMap.comp
          ((E.subtypeL.comp P).comp R.symm.toLinearIsometry.toContinuousLinearMap)) ↔
      ∃ (μ : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
        (g : Fin (Module.finrank 𝕜 E) → C(K, 𝕜)),
        ∀ ν : MeasureTheory.VectorMeasure.regularSubmodule K 𝕜,
          P ν = ∑ j,
            (∫ᵛ x, g j x ∂[ContinuousLinearMap.mul ℝ 𝕜; (ν : MeasureTheory.VectorMeasure K 𝕜)]) •
              μ j := by
  intro R
  exact ⟨fun hP ↦ let μ := Module.finBasis 𝕜 E;
    let ⟨g, hg⟩ := (isWeakStarContinuous_regularSubmodule_iff_basis μ P).mp hP; ⟨μ, g, hg⟩,
    fun ⟨μ, g, hg⟩ ↦ (isWeakStarContinuous_regularSubmodule_iff_basis μ P).mpr ⟨g, hg⟩⟩

end RieszWeakStarCoding

/-! ### Theorem 3.1 and Theorem 1.1: Daugavet duality -/

section DaugavetDuality

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem norm_isometry_comp_clm {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E →ₗᵢ[𝕜] F) (P : X →L[𝕜] E) :
    ‖e.toContinuousLinearMap.comp P‖ = ‖P‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ ?_
    change ‖e (P x)‖ ≤ ‖P‖ * ‖x‖; rw [e.norm_map]; exact P.le_opNorm x
  · refine P.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    rw [← e.norm_map (P x)]; exact (e.toContinuousLinearMap.comp P).le_opNorm x

private theorem norm_precomp_eq (T : X →L[𝕜] X) :
    ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).opNorm_le_bound
      (norm_nonneg T) fun g ↦ ?_
    refine (ContinuousLinearMap.precomp 𝕜 T g).opNorm_le_bound
      (mul_nonneg (norm_nonneg T) (norm_nonneg g)) fun x ↦ ?_
    calc ‖g (T x)‖ ≤ ‖g‖ * ‖T x‖ := g.le_opNorm (T x)
      _ ≤ ‖g‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg g)
      _ = (‖T‖ * ‖g‖) * ‖x‖ := by ring
  · refine T.opNorm_le_bound
      (norm_nonneg (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X))
      fun x ↦ ?_
    by_cases hx : T x = 0
    · simp [hx, mul_nonneg (norm_nonneg _) (norm_nonneg x)]
    · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector 𝕜 (T x) (norm_ne_zero_iff.mpr hx)
      have hstep : ‖g (T x)‖ ≤ ‖ContinuousLinearMap.precomp 𝕜 T g‖ * ‖x‖ :=
        (ContinuousLinearMap.precomp 𝕜 T g).le_opNorm x
      calc ‖T x‖ = ‖g (T x)‖ := by rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
        _ ≤ ‖ContinuousLinearMap.precomp 𝕜 T g‖ * ‖x‖ := hstep
        _ ≤ (‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)‖ *
              ‖g‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X).le_opNorm g)
              (norm_nonneg x)
        _ = ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)‖ * ‖x‖ := by
            rw [hg_norm, mul_one]

/-- Finite-rank structure of `Id_X - P` for any retraction `P : X →L[𝕜] preAnnihilator W`. -/
theorem finiteDimensional_range_id_sub_of_retraction
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W]
    (P : X →L[𝕜] preAnnihilator W) (hP : ∀ y : preAnnihilator W, P y = y) :
    let Y := preAnnihilator W
    let T : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - Y.subtypeL.comp P
    FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) ∧
      ∀ g : StrongDual 𝕜 X, ContinuousLinearMap.precomp 𝕜 T g ∈ W := by
  intro Y T
  let d := Module.finrank 𝕜 W
  let b := Module.finBasis 𝕜 W
  let f : Fin d → StrongDual 𝕜 X := fun j ↦ (b j : StrongDual 𝕜 X)
  have hf_li : LinearIndependent 𝕜 f :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨x, hx⟩ := exists_dual_kronecker_of_linearIndependent hf_li
  let φ : Fin d → X := fun j ↦ T (x j)
  have hfi_φ : ∀ i j : Fin d, f i (φ j) = if j = i then 1 else 0 := by
    intro i j
    have hP_zero : f i (P (x j) : X) = 0 := (mem_preAnnihilator_iff.mp (P (x j)).2) (b i) (b i).2
    change f i (x j - (P (x j) : X)) = _
    rw [map_sub, hP_zero, sub_zero, hx i j]
    simp [eq_comm]
  have hT_eq : ∀ u : X, T u = ∑ j : Fin d, f j u • φ j := by
    intro u
    let z : X := T u - ∑ j : Fin d, f j u • φ j
    have hPT : ∀ v : X, P (T v) = 0 := fun v ↦ by
      change P (v - (P v : X)) = 0; rw [map_sub, hP (P v), sub_self]
    have hz_ker : P z = 0 := by
      simp only [z, φ, map_sub, map_sum, map_smul, hPT, smul_zero, Finset.sum_const_zero, sub_self]
    have hz_Y : z ∈ Y := by
      intro w hw
      rw [basis_coe_sum_repr W b hw]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfi_z : f i z = 0 := by
        have hP_zero : f i (P u : X) = 0 := (mem_preAnnihilator_iff.mp (P u).2) (b i) (b i).2
        have hsum : ∑ j : Fin d, f j u * f i (φ j) = f i u := by
          calc ∑ j : Fin d, f j u * f i (φ j)
              = ∑ j : Fin d, f j u * (if j = i then 1 else 0) :=
                  Finset.sum_congr rfl fun j _ ↦ by rw [hfi_φ i j]
            _ = f i u * (if i = i then 1 else 0) :=
                  Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
                    (fun hi ↦ absurd (Finset.mem_univ i) hi)
            _ = f i u := by simp
        change f i (u - (P u : X) - ∑ j : Fin d, f j u • φ j) = 0
        rw [map_sub, map_sub, hP_zero, sub_zero, map_sum]
        simp_rw [map_smul, smul_eq_mul]
        rw [hsum, sub_self]
      rw [hfi_z, mul_zero]
    let zY : Y := ⟨z, hz_Y⟩
    exact sub_eq_zero.mp ((congrArg Subtype.val (hP zY)).symm.trans (congrArg Subtype.val hz_ker))
  have hrange : LinearMap.range T.toLinearMap ≤ Submodule.span 𝕜 (Set.range φ) := by
    rintro _ ⟨u, rfl⟩
    change T u ∈ _; rw [hT_eq u]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfd_span : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range φ)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range φ)
  refine ⟨Submodule.finiteDimensional_of_le hrange, fun g ↦ ?_⟩
  have hpre : ContinuousLinearMap.precomp 𝕜 T g = ∑ j : Fin d, g (φ j) • f j := by
    ext u; change g (T u) = _; rw [hT_eq u, map_sum]; simp [map_smul, smul_eq_mul, mul_comm]
  rw [hpre]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (b j).2

/-- Given a finite-dimensional subspace `W : Submodule 𝕜 (StrongDual 𝕜 X)` and a continuous linear
retraction `P : X →L[𝕜] preAnnihilator W` (`hP : ∀ y : preAnnihilator W, P y = y`),
`dualRetractionOfPreAnnihilator W P hP` is the weak*-continuous dual projection
`Q = (Id_X - P)* : StrongDual 𝕜 X →L[𝕜] W`. -/
@[expose] noncomputable def dualRetractionOfPreAnnihilator (W : Submodule 𝕜 (StrongDual 𝕜 X))
    [FiniteDimensional 𝕜 W] (P : X →L[𝕜] preAnnihilator W)
    (hP : ∀ y : preAnnihilator W, P y = y) : StrongDual 𝕜 X →L[𝕜] W :=
  (ContinuousLinearMap.precomp 𝕜
    (ContinuousLinearMap.id 𝕜 X - (preAnnihilator W).subtypeL.comp P)).codRestrict W
      (finiteDimensional_range_id_sub_of_retraction W P hP).2

/-- Defining transpose formula `Q = (Id_X - P)*` for `dualRetractionOfPreAnnihilator`. -/
theorem subtypeL_comp_dualRetractionOfPreAnnihilator (W : Submodule 𝕜 (StrongDual 𝕜 X))
    [FiniteDimensional 𝕜 W] (P : X →L[𝕜] preAnnihilator W)
    (hP : ∀ y : preAnnihilator W, P y = y) :
    W.subtypeL.comp (dualRetractionOfPreAnnihilator W P hP) =
      ContinuousLinearMap.precomp 𝕜
        (ContinuousLinearMap.id 𝕜 X - (preAnnihilator W).subtypeL.comp P) := by
  ext g x; rfl

/-- `dualRetractionOfPreAnnihilator W P hP` is a weak*-continuous projection onto `W`. -/
theorem isWeakStarContinuousProjection_dualRetractionOfPreAnnihilator
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W]
    (P : X →L[𝕜] preAnnihilator W) (hP : ∀ y : preAnnihilator W, P y = y) :
    isWeakStarContinuousProjection W (dualRetractionOfPreAnnihilator W P hP) := by
  rw [isWeakStarContinuousProjection_iff]
  refine ⟨fun w ↦ Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_), ?_⟩
  · have hPx : (w : StrongDual 𝕜 X) (P x : X) = 0 :=
      (mem_preAnnihilator_iff.mp (P x).2) w w.2
    change (w : StrongDual 𝕜 X) (x - (P x : X)) = (w : StrongDual 𝕜 X) x
    rw [map_sub, hPx, sub_zero]
  · rw [subtypeL_comp_dualRetractionOfPreAnnihilator]; exact isWeakStarContinuous_precomp _

/-- In a Banach space `X` with the Daugavet property, every retraction
`P : X →L[𝕜] preAnnihilator W` satisfies `‖P‖ = 1 + ‖(Id_X - P)*‖`. -/
theorem norm_eq_one_add_norm_dualRetractionOfPreAnnihilator
    [Daugavet.HasDaugavetProperty 𝕜 X] (W : Submodule 𝕜 (StrongDual 𝕜 X))
    [FiniteDimensional 𝕜 W] (P : X →L[𝕜] preAnnihilator W)
    (hP : ∀ y : preAnnihilator W, P y = y) :
    ‖P‖ = 1 + ‖dualRetractionOfPreAnnihilator W P hP‖ := by
  let Y := preAnnihilator W
  let T : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - Y.subtypeL.comp P
  have hT_fd : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
    (finiteDimensional_range_id_sub_of_retraction W P hP).1
  have hId_sub_T : ContinuousLinearMap.id 𝕜 X - T = Y.subtypeL.comp P := by ext x; simp [T]
  have hWQ : W.subtypeL.comp (dualRetractionOfPreAnnihilator W P hP) =
      W.subtypeₗᵢ.toContinuousLinearMap.comp (dualRetractionOfPreAnnihilator W P hP) := rfl
  calc ‖P‖ = ‖Y.subtypeL.comp P‖ := (norm_isometry_comp_clm Y.subtypeₗᵢ P).symm
    _ = ‖ContinuousLinearMap.id 𝕜 X - T‖ := by rw [hId_sub_T]
    _ = 1 + ‖T‖ := Daugavet.HasDaugavetProperty.norm_id_sub_of_finiteDimensional_range T
    _ = 1 + ‖(ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)‖ := by
          rw [norm_precomp_eq T]
    _ = 1 + ‖W.subtypeL.comp (dualRetractionOfPreAnnihilator W P hP)‖ := by
          rw [subtypeL_comp_dualRetractionOfPreAnnihilator]
    _ = 1 + ‖dualRetractionOfPreAnnihilator W P hP‖ := by
          rw [hWQ, norm_isometry_comp_clm W.subtypeₗᵢ]

/-- Conversely, every weak*-continuous projection `Q : StrongDual 𝕜 X →L[𝕜] W` onto a
finite-dimensional subspace `W` arises as `dualRetractionOfPreAnnihilator W P hP` for a retraction
`P : X →L[𝕜] preAnnihilator W` satisfying `‖P‖ = 1 + ‖Q‖` when `X` has the Daugavet property. -/
theorem exists_retraction_preAnnihilator_of_isWeakStarContinuousProjection
    [Daugavet.HasDaugavetProperty 𝕜 X] (W : Submodule 𝕜 (StrongDual 𝕜 X))
    [FiniteDimensional 𝕜 W] {Q : StrongDual 𝕜 X →L[𝕜] W}
    (hQ : isWeakStarContinuousProjection W Q) :
    ∃ (P : X →L[𝕜] preAnnihilator W) (hP : ∀ y : preAnnihilator W, P y = y),
      dualRetractionOfPreAnnihilator W P hP = Q ∧ ‖P‖ = 1 + ‖Q‖ := by
  classical
  let d := Module.finrank 𝕜 W
  let b := Module.finBasis 𝕜 W
  obtain ⟨φ, hdiag, hoff, hQ_repr⟩ := (isWeakStarContinuousProjection_iff_basis b Q).mp hQ
  let T : X →L[𝕜] X := ∑ j : Fin d, (b j : StrongDual 𝕜 X).smulRight (φ j)
  have hT_apply : ∀ x : X, T x = ∑ j : Fin d, (b j : StrongDual 𝕜 X) x • φ j := fun x ↦ by simp [T]
  let Y := preAnnihilator W
  let P₀ : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - T
  have hP₀_mem : ∀ x : X, P₀ x ∈ Y := by
    intro x w hw
    rw [basis_coe_sum_repr W b hw]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hbi_P₀ : (b i : StrongDual 𝕜 X) (P₀ x) = 0 := by
      have hsum : ∑ j : Fin d, (b j : StrongDual 𝕜 X) x * (b i : StrongDual 𝕜 X) (φ j) =
          (b i : StrongDual 𝕜 X) x := by
        calc ∑ j : Fin d, (b j : StrongDual 𝕜 X) x * (b i : StrongDual 𝕜 X) (φ j)
            = ∑ j : Fin d, (b j : StrongDual 𝕜 X) x * (if j = i then 1 else 0) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  by_cases hji : j = i
                  · subst hji; simp [hdiag j]
                  · simp [hji, hoff i j (Ne.symm hji)]
          _ = (b i : StrongDual 𝕜 X) x * (if i = i then 1 else 0) :=
                Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
                  (fun hi ↦ absurd (Finset.mem_univ i) hi)
          _ = (b i : StrongDual 𝕜 X) x := by simp
      change (b i : StrongDual 𝕜 X) (x - T x) = 0
      rw [map_sub, hT_apply, map_sum]; simp_rw [map_smul, smul_eq_mul]; rw [hsum, sub_self]
    rw [hbi_P₀, mul_zero]
  let P : X →L[𝕜] Y := P₀.codRestrict Y hP₀_mem
  have hP_retract : ∀ y : Y, P y = y := fun y ↦ Subtype.ext <| by
    have hTy : T y = 0 := by
      rw [hT_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [(mem_preAnnihilator_iff.mp y.2) (b j) (b j).2, zero_smul]
    change (y : X) - T y = (y : X); rw [hTy, sub_zero]
  have hdual_eq : dualRetractionOfPreAnnihilator W P hP_retract = Q := by
    refine ContinuousLinearMap.ext fun g ↦ Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)
    have hId_P : ContinuousLinearMap.id 𝕜 X - Y.subtypeL.comp P = T := by
      ext u; change u - (u - T u) = T u; exact sub_sub_self u (T u)
    change ContinuousLinearMap.precomp 𝕜
      (ContinuousLinearMap.id 𝕜 X - Y.subtypeL.comp P) g x = (Q g : StrongDual 𝕜 X) x
    rw [hId_P, hQ_repr g]; change g (T x) = _; rw [hT_apply, map_sum]
    simp [map_smul, smul_eq_mul, mul_comm]; congr
  refine ⟨P, hP_retract, hdual_eq, ?_⟩
  rw [norm_eq_one_add_norm_dualRetractionOfPreAnnihilator W P hP_retract, hdual_eq]

/-- **Daugavet duality for relative projection constants (`ℝ≥0∞`).** -/
theorem relativeProjectionConstant_preAnnihilator [Daugavet.HasDaugavetProperty 𝕜 X]
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W] :
    (preAnnihilator W).relativeProjectionConstant = 1 + W.relativeProjectionConstant := by
  let Y := preAnnihilator W
  have hwstar : weakStarProjectionConstant W = W.relativeProjectionConstant :=
    weakStarProjectionConstant_eq_relativeProjectionConstant W
  refine le_antisymm ?_ ?_
  · rw [← hwstar]
    have hle_all : ∀ Q : StrongDual 𝕜 X →L[𝕜] W,
        isWeakStarContinuousProjection W Q → Y.relativeProjectionConstant - 1 ≤ ‖Q‖ₑ := by
      intro Q hQ
      obtain ⟨P, hP, -, hnorm⟩ :=
        exists_retraction_preAnnihilator_of_isWeakStarContinuousProjection W hQ
      have hYP : Y.relativeProjectionConstant ≤ 1 + ‖Q‖ₑ := by
        calc Y.relativeProjectionConstant
            ≤ ‖P‖ₑ := Y.relativeProjectionConstant_le_of_retraction P hP
          _ = ENNReal.ofReal (1 + ‖Q‖) := by rw [← ofReal_norm, hnorm]
          _ = 1 + ‖Q‖ₑ := by
                rw [ENNReal.ofReal_add zero_le_one (norm_nonneg Q), ENNReal.ofReal_one, ofReal_norm]
      exact tsub_le_iff_left.mpr (add_comm (1 : ℝ≥0∞) ‖Q‖ₑ ▸ hYP)
    calc Y.relativeProjectionConstant ≤ 1 + (Y.relativeProjectionConstant - 1) := by
          rw [add_comm]; exact le_tsub_add
      _ ≤ 1 + weakStarProjectionConstant W :=
          add_le_add_right (le_weakStarProjectionConstant_iff.mpr hle_all) 1
  · rw [← hwstar, Submodule.le_relativeProjectionConstant_iff]
    intro P hP
    let Q := dualRetractionOfPreAnnihilator W P hP
    calc 1 + weakStarProjectionConstant W ≤ 1 + ‖Q‖ₑ :=
          add_le_add_right (weakStarProjectionConstant_le_of_projection Q
            (isWeakStarContinuousProjection_dualRetractionOfPreAnnihilator W P hP)) 1
      _ = ENNReal.ofReal (1 + ‖Q‖) := by
          rw [ENNReal.ofReal_add zero_le_one (norm_nonneg Q), ENNReal.ofReal_one, ofReal_norm]
      _ = ‖P‖ₑ := by rw [← norm_eq_one_add_norm_dualRetractionOfPreAnnihilator W P hP, ofReal_norm]

/-- **Daugavet duality for relative projection constants (`ℝ`).** -/
theorem relativeProjectionConstant_preAnnihilator_toReal [Daugavet.HasDaugavetProperty 𝕜 X]
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W] :
    (preAnnihilator W).relativeProjectionConstant.toReal =
      1 + W.relativeProjectionConstant.toReal := by
  have hW_fin : W.relativeProjectionConstant ≠ ⊤ :=
    (W.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  rw [relativeProjectionConstant_preAnnihilator W, ENNReal.toReal_add ENNReal.one_ne_top hW_fin,
    ENNReal.toReal_one]

/-- A retraction `P : X →L[𝕜] preAnnihilator W` is minimal iff `Q = (Id_X - P)*`
is weak*-minimal. -/
theorem isMinimalProjection_preAnnihilator_iff [Daugavet.HasDaugavetProperty 𝕜 X]
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W]
    (P : X →L[𝕜] preAnnihilator W) (hP : ∀ y : preAnnihilator W, P y = y) :
    isMinimalProjection (preAnnihilator W) P ↔
      isWeakStarMinimalProjection W (dualRetractionOfPreAnnihilator W P hP) := by
  let Q := dualRetractionOfPreAnnihilator W P hP
  have hQ_parts := isWeakStarContinuousProjection_iff.mp
    (isWeakStarContinuousProjection_dualRetractionOfPreAnnihilator W P hP)
  have hnorm : ‖P‖ₑ = 1 + ‖Q‖ₑ := by
    rw [← ofReal_norm, norm_eq_one_add_norm_dualRetractionOfPreAnnihilator W P hP,
      ENNReal.ofReal_add zero_le_one (norm_nonneg Q), ENNReal.ofReal_one, ofReal_norm]
  rw [isMinimalProjection_iff, isWeakStarMinimalProjection_iff, isMinimalProjection_iff,
    relativeProjectionConstant_preAnnihilator W, hnorm]
  exact ⟨fun ⟨_, heq⟩ ↦ ⟨⟨hQ_parts.1, (ENNReal.add_right_inj ENNReal.one_ne_top).mp heq⟩,
    hQ_parts.2⟩, fun ⟨⟨_, heq⟩, _⟩ ↦ ⟨hP, congrArg (1 + ·) heq⟩⟩

/-- **Theorem 3.1 (minimal projection equivalence for `preAnnihilator W`).** -/
theorem exists_isMinimalProjection_preAnnihilator_iff [Daugavet.HasDaugavetProperty 𝕜 X]
    (W : Submodule 𝕜 (StrongDual 𝕜 X)) [FiniteDimensional 𝕜 W] :
    (∃ P : X →L[𝕜] preAnnihilator W, isMinimalProjection (preAnnihilator W) P) ↔
      ∃ Q : StrongDual 𝕜 X →L[𝕜] W, isWeakStarMinimalProjection W Q := by
  constructor
  · rintro ⟨P, hP⟩
    have hP_parts := isMinimalProjection_iff.mp hP
    exact ⟨dualRetractionOfPreAnnihilator W P hP_parts.1,
      (isMinimalProjection_preAnnihilator_iff W P hP_parts.1).mp hP⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨P, hP, hdual_eq, _⟩ :=
      exists_retraction_preAnnihilator_of_isWeakStarContinuousProjection W
        (isWeakStarMinimalProjection_isWeakStarContinuousProjection hQ)
    refine ⟨P, (isMinimalProjection_preAnnihilator_iff W P hP).mpr ?_⟩
    rwa [hdual_eq]

/-- **Theorem 1.1, projection constant equality.** -/
theorem relativeProjectionConstant_commonKer [Daugavet.HasDaugavetProperty 𝕜 X]
    {n : ℕ} (f : Fin n → StrongDual 𝕜 X) :
    (commonKer f).relativeProjectionConstant = 1 + (spanDual f).relativeProjectionConstant := by
  have : FiniteDimensional 𝕜 (spanDual f) := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  rw [commonKer_eq_preAnnihilator_spanDual f]
  exact relativeProjectionConstant_preAnnihilator (spanDual f)

/-- **Theorem 1.1, real-valued projection constant equality.** -/
theorem relativeProjectionConstant_commonKer_toReal [Daugavet.HasDaugavetProperty 𝕜 X]
    {n : ℕ} (f : Fin n → StrongDual 𝕜 X) :
    (commonKer f).relativeProjectionConstant.toReal =
      1 + (spanDual f).relativeProjectionConstant.toReal := by
  have : FiniteDimensional 𝕜 (spanDual f) := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  rw [commonKer_eq_preAnnihilator_spanDual f]
  exact relativeProjectionConstant_preAnnihilator_toReal (spanDual f)

/-- **Theorem 1.1, minimal projection equivalence.** -/
theorem exists_isMinimalProjection_commonKer_iff [Daugavet.HasDaugavetProperty 𝕜 X]
    {n : ℕ} (f : Fin n → StrongDual 𝕜 X) :
    (∃ P : X →L[𝕜] commonKer f, isMinimalProjection (commonKer f) P) ↔
      ∃ Q : StrongDual 𝕜 X →L[𝕜] spanDual f, isWeakStarMinimalProjection (spanDual f) Q := by
  have : FiniteDimensional 𝕜 (spanDual f) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  rw [commonKer_eq_preAnnihilator_spanDual f]
  exact exists_isMinimalProjection_preAnnihilator_iff (spanDual f)

/-- **Theorem 3.1, explicit operator correspondence
`Q = (Id_X - P)*`.** -/
theorem isMinimalProjection_commonKer_iff
    [Daugavet.HasDaugavetProperty 𝕜 X] {n : ℕ} (f : Fin n → StrongDual 𝕜 X)
    (P : X →L[𝕜] commonKer f) (hP : ∀ y : commonKer f, P y = y) :
    let e : commonKer f ≃ₗᵢ[𝕜] preAnnihilator (spanDual f) :=
      LinearIsometryEquiv.ofEq _ _ (commonKer_eq_preAnnihilator_spanDual f)
    have : FiniteDimensional 𝕜 (spanDual f) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
    let P' : X →L[𝕜] preAnnihilator (spanDual f) :=
      e.toLinearIsometry.toContinuousLinearMap.comp P
    have hP' : ∀ y : preAnnihilator (spanDual f), P' y = y := by
      intro y
      apply e.symm.injective
      have hy_val : ((e.symm y : commonKer f) : X) = (y : X) := rfl
      simpa [P', hy_val] using hP (e.symm y)
    isMinimalProjection (commonKer f) P ↔
      isWeakStarMinimalProjection (spanDual f)
        (dualRetractionOfPreAnnihilator (spanDual f) P' hP') := by
  intro e hfd P' hP'
  have : FiniteDimensional 𝕜 (spanDual f) := hfd
  rw [← isMinimalProjection_preAnnihilator_iff (spanDual f) P' hP', isMinimalProjection_iff,
    isMinimalProjection_iff]
  have hrc : (commonKer f).relativeProjectionConstant =
      (preAnnihilator (spanDual f)).relativeProjectionConstant := by
    rw [commonKer_eq_preAnnihilator_spanDual]
  have hnorm : ‖P'‖ₑ = ‖P‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (norm_isometry_comp_clm e.toLinearIsometry P)
  rw [hrc, hnorm]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hP', h⟩, fun ⟨_, h⟩ ↦ ⟨hP, h⟩⟩

end DaugavetDuality

/-! ### Corollary 3.2 and Corollary 3.3: Codimension bounds and hyperplanes -/

section BoundsAndHyperplanes

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Daugavet.HasDaugavetProperty 𝕜 X]

/-- **Corollary 3.2, `ℝ≥0∞` form.** Every proper closed subspace `Y`
of finite codimension `n ≥ 1` in a Daugavet space `X` satisfies `2 ≤ λ(Y, X) ≤ 1 + √n`. -/
theorem relativeProjectionConstant_bounds_of_finrank_quotient (Y : Submodule 𝕜 X)
    (hY : IsClosed (Y : Set X)) {n : ℕ} (hcodim : Module.finrank 𝕜 (X ⧸ Y) = n) (hn : 1 ≤ n) :
    2 ≤ Y.relativeProjectionConstant ∧
      Y.relativeProjectionConstant ≤ 1 + ENNReal.ofReal (Real.sqrt n) := by
  have : FiniteDimensional 𝕜 (X ⧸ Y) := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨hfdW, hdimW⟩ := finrank_dualAnnihilatorSubmodule_of_isClosed Y hY
  have : FiniteDimensional 𝕜 (dualAnnihilatorSubmodule Y) := hfdW
  have hY_eq := preAnnihilator_dualAnnihilatorSubmodule Y hY
  have hduality : Y.relativeProjectionConstant =
      1 + (dualAnnihilatorSubmodule Y).relativeProjectionConstant := by
    nth_rw 1 [← hY_eq]; exact relativeProjectionConstant_preAnnihilator (dualAnnihilatorSubmodule Y)
  have hposW : 0 < Module.finrank 𝕜 (dualAnnihilatorSubmodule Y) := by
    rw [hdimW, hcodim]; omega
  have : Nontrivial (dualAnnihilatorSubmodule Y) := Module.nontrivial_of_finrank_pos hposW
  have hlow := (dualAnnihilatorSubmodule Y).one_le_relativeProjectionConstant
  have hhigh : (dualAnnihilatorSubmodule Y).relativeProjectionConstant ≤
      ENNReal.ofReal (Real.sqrt n) := by
    rw [← hcodim, ← hdimW]
    exact (dualAnnihilatorSubmodule Y).relativeProjectionConstant_le_sqrt_finrank
  rw [hduality]
  refine ⟨?_, add_le_add_right hhigh 1⟩
  calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
    _ ≤ 1 + (dualAnnihilatorSubmodule Y).relativeProjectionConstant := add_le_add_right hlow 1

/-- **Corollary 3.2, real-valued form.** -/
theorem relativeProjectionConstant_toReal_bounds_of_finrank_quotient (Y : Submodule 𝕜 X)
    (hY : IsClosed (Y : Set X)) {n : ℕ} (hcodim : Module.finrank 𝕜 (X ⧸ Y) = n) (hn : 1 ≤ n) :
    2 ≤ Y.relativeProjectionConstant.toReal ∧
      Y.relativeProjectionConstant.toReal ≤ 1 + Real.sqrt n := by
  obtain ⟨hlow, hhigh⟩ := relativeProjectionConstant_bounds_of_finrank_quotient Y hY hcodim hn
  have htop : (1 + ENNReal.ofReal (Real.sqrt n)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  refine ⟨?_, ?_⟩
  · simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top htop hhigh) hlow
  · have h1 := ENNReal.toReal_mono htop hhigh
    rwa [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg n)] at h1

/-- **Corollary 3.2 (`n = 1` specialization).** -/
theorem relativeProjectionConstant_eq_two_of_finrank_quotient_eq_one (Y : Submodule 𝕜 X)
    (hY : IsClosed (Y : Set X)) (hcodim : Module.finrank 𝕜 (X ⧸ Y) = 1) :
    Y.relativeProjectionConstant = 2 := by
  obtain ⟨hlow, hhigh⟩ := relativeProjectionConstant_bounds_of_finrank_quotient Y hY hcodim le_rfl
  exact le_antisymm (by simpa [show (1 : ℝ≥0∞) + 1 = 2 by norm_num] using hhigh) hlow

/-- **Corollary 3.3, first assertion (`ℝ≥0∞`).** -/
theorem relativeProjectionConstant_ker_eq_two {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    (LinearMap.ker f.toLinearMap).relativeProjectionConstant = 2 := by
  obtain ⟨hW_dim, hW_fd, hker⟩ := spanDual_singleton_finrank_and_preAnnihilator f hf
  have hcodim : Module.finrank 𝕜 (X ⧸ LinearMap.ker f.toLinearMap) = 1 := by
    rw [← hker, finrank_quotient_preAnnihilator _, hW_dim]
  exact relativeProjectionConstant_eq_two_of_finrank_quotient_eq_one _ f.isClosed_ker hcodim

/-- **Corollary 3.3, first assertion (`ℝ`).** -/
theorem relativeProjectionConstant_ker_toReal_eq_two {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    (LinearMap.ker f.toLinearMap).relativeProjectionConstant.toReal = 2 := by
  rw [relativeProjectionConstant_ker_eq_two hf]; norm_num

/-- **Corollary 3.3, hyperplane norm-attainment criterion.** -/
theorem exists_isMinimalProjection_ker_iff {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    (∃ P : X →L[𝕜] LinearMap.ker f.toLinearMap,
      isMinimalProjection (LinearMap.ker f.toLinearMap) P) ↔
      ∃ x : X, ‖x‖ = 1 ∧ ‖f x‖ = ‖f‖ := by
  let W : Submodule 𝕜 (StrongDual 𝕜 X) := Submodule.span 𝕜 {f}
  obtain ⟨hW_dim, hW_fd, hker⟩ := spanDual_singleton_finrank_and_preAnnihilator f hf
  have hker_two : (preAnnihilator W).relativeProjectionConstant = 2 := by
    rw [hker]; exact relativeProjectionConstant_ker_eq_two hf
  have hW_one : W.relativeProjectionConstant = 1 := by
    have hduality := relativeProjectionConstant_preAnnihilator W
    rw [hker_two] at hduality
    have h2 : (1 : ℝ≥0∞) + 1 = 1 + W.relativeProjectionConstant := by
      calc (1 : ℝ≥0∞) + 1 = 2 := by norm_num
        _ = 1 + W.relativeProjectionConstant := hduality
    exact ((ENNReal.add_right_inj ENNReal.one_ne_top).mp h2).symm
  let f₀ : W := ⟨f, Submodule.mem_span_singleton_self f⟩
  have hf₀ : f₀ ≠ 0 := Subtype.coe_ne_coe.mp hf
  have hli0 : LinearIndependent 𝕜 (fun _ : Fin 1 ↦ f₀) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Fin.sum_univ_one] at hg; rw [Subsingleton.elim i 0]
      exact (smul_eq_zero.mp hg).resolve_right hf₀
  have hspan0 : ⊤ ≤ Submodule.span 𝕜 (Set.range (fun _ : Fin 1 ↦ f₀)) := by
    rintro ⟨g, hg⟩ _
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))
  let b : Module.Basis (Fin 1) 𝕜 W := Module.Basis.mk hli0 hspan0
  have hb0 : (b 0 : StrongDual 𝕜 X) = f := by simp [b, f₀]
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  rw [← hker, exists_isMinimalProjection_preAnnihilator_iff W]
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨φ, hdiag, -, hQ_repr⟩ := (isWeakStarContinuousProjection_iff_basis b Q).mp
      (isWeakStarMinimalProjection_isWeakStarContinuousProjection hQ)
    let x₀ : X := φ 0
    have hfx₀ : f x₀ = 1 := by simpa [hb0] using hdiag 0
    have hQ_norm_one : ‖Q‖ = 1 := by
      have hQ_enorm : ‖Q‖ₑ = 1 :=
        (isMinimalProjection_enorm_eq (isWeakStarMinimalProjection_iff.mp hQ).1).trans hW_one
      rw [← ofReal_norm] at hQ_enorm
      simpa using congrArg ENNReal.toReal hQ_enorm
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at hfx₀)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    obtain ⟨g₀, hg₀_norm, hg₀_x₀⟩ := exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr hx₀_ne)
    have hQg₀ : ‖Q g₀‖ = ‖x₀‖ * ‖f‖ := by
      have hval : (Q g₀ : StrongDual 𝕜 X) = g₀ x₀ • f := by
        simpa [hb0, x₀] using congrArg Subtype.val (hQ_repr g₀)
      change ‖(Q g₀ : StrongDual 𝕜 X)‖ = ‖x₀‖ * ‖f‖
      rw [hval, hg₀_x₀, norm_smul, RCLike.norm_ofReal, abs_of_pos hx₀_pos]
    have hprod_le : ‖x₀‖ * ‖f‖ ≤ 1 := by
      calc ‖x₀‖ * ‖f‖ = ‖Q g₀‖ := hQg₀.symm
        _ ≤ ‖Q‖ * ‖g₀‖ := Q.le_opNorm g₀
        _ = 1 := by rw [hQ_norm_one, hg₀_norm, mul_one]
    have hprod_ge : 1 ≤ ‖x₀‖ * ‖f‖ := by
      calc (1 : ℝ) = ‖f x₀‖ := by rw [hfx₀, norm_one]
        _ ≤ ‖f‖ * ‖x₀‖ := f.le_opNorm x₀
        _ = ‖x₀‖ * ‖f‖ := mul_comm _ _
    have hprod_eq : ‖x₀‖ * ‖f‖ = 1 := le_antisymm hprod_le hprod_ge
    refine ⟨((‖x₀‖ : 𝕜)⁻¹) • x₀, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx₀_pos, inv_mul_cancel₀ hx₀_pos.ne']
    · rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx₀_pos, hfx₀, norm_one,
        mul_one]
      exact inv_eq_of_mul_eq_one_right hprod_eq
  · rintro ⟨x, hx_norm, hfx_norm⟩
    have hfx_ne : f x ≠ 0 := norm_ne_zero_iff.mp (hfx_norm ▸ hf_pos.ne')
    let x₀ : X := (f x)⁻¹ • x
    have hfx₀ : f x₀ = 1 := by simp [x₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hfx_ne]
    have hx₀_norm : ‖x₀‖ = ‖f‖⁻¹ := by rw [norm_smul, norm_inv, hfx_norm, hx_norm, mul_one]
    let Q : StrongDual 𝕜 X →L[𝕜] W := (ContinuousLinearMap.apply 𝕜 𝕜 x₀).smulRight f₀
    have hQ_proj : isWeakStarContinuousProjection W Q :=
      (isWeakStarContinuousProjection_iff_basis b Q).mpr
        ⟨fun _ ↦ x₀, fun i ↦ by rw [Subsingleton.elim i 0, hb0]; exact hfx₀,
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun g ↦ by simp [Q, b]⟩
    have hQ_norm_le : ‖Q‖ ≤ 1 := by
      refine Q.opNorm_le_bound zero_le_one fun g ↦ ?_
      rw [one_mul]; change ‖g x₀ • f‖ ≤ ‖g‖; rw [norm_smul]
      calc ‖g x₀‖ * ‖f‖ ≤ (‖g‖ * ‖x₀‖) * ‖f‖ :=
            mul_le_mul_of_nonneg_right (g.le_opNorm x₀) (norm_nonneg f)
        _ = ‖g‖ * (‖f‖⁻¹ * ‖f‖) := by rw [hx₀_norm, mul_assoc]
        _ = ‖g‖ := by rw [inv_mul_cancel₀ hf_pos.ne', mul_one]
    have hQ_parts := isWeakStarContinuousProjection_iff.mp hQ_proj
    refine ⟨Q, isWeakStarMinimalProjection_iff.mpr
      ⟨isMinimalProjection_iff.mpr ⟨hQ_parts.1, ?_⟩, hQ_parts.2⟩⟩
    rw [hW_one]
    refine le_antisymm ?_ ?_
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hQ_norm_le
    · rw [← hW_one]; exact W.relativeProjectionConstant_le_of_retraction Q hQ_parts.1

end BoundsAndHyperplanes

/-! ### Example 3.4: Concrete non-attaining hyperplanes in `C([0, 1])` and `L¹([0, 1])` -/

section HyperplaneExamples

/-- The point `1 / (m + 1)` in `unitInterval`. -/
@[expose] noncomputable def invSuccUnit (m : ℕ) : unitInterval :=
  ⟨1 / ((m + 1 : ℕ) : ℝ), ⟨by positivity,
    div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩⟩

private theorem tendsto_invSuccUnit : Tendsto invSuccUnit atTop (𝓝 (0 : unitInterval)) :=
  tendsto_subtype_rng.mpr
    (by simpa [invSuccUnit] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

private noncomputable def halfScalar : ℝ := (2 : ℝ)⁻¹
private theorem halfScalar_nonneg : 0 ≤ halfScalar := inv_nonneg.mpr (by norm_num)
private theorem halfScalar_lt_one : halfScalar < 1 := inv_lt_one_of_one_lt₀ (by norm_num)
private theorem halfScalar_ne_zero : halfScalar ≠ 0 := inv_ne_zero (by norm_num)

private theorem summable_half_pow_succ : Summable (fun m : ℕ ↦ halfScalar ^ (m + 1)) :=
  (summable_geometric_of_lt_one halfScalar_nonneg halfScalar_lt_one).comp_injective
    (add_left_injective 1)

private theorem tsum_half_pow_succ : (∑' m : ℕ, halfScalar ^ (m + 1)) = 1 := by
  have hshift : (fun m : ℕ ↦ halfScalar ^ (m + 1)) = fun m : ℕ ↦ halfScalar * halfScalar ^ m :=
    funext fun m ↦ by ring
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one halfScalar_nonneg halfScalar_lt_one]
  norm_num [halfScalar]

/-- Summand `2^{-(m+1)} δ_{1/(m+1)}` in `StrongDual 𝕜 C(unitInterval, 𝕜)`. -/
@[expose] noncomputable def diracSeriesTerm (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    StrongDual 𝕜 C(unitInterval, 𝕜) :=
  (((1 / 2 : ℝ) ^ (m + 1) : ℝ) : 𝕜) • ContinuousMap.evalCLM 𝕜 (invSuccUnit m)

private theorem diracSeriesTerm_eq_halfScalar (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    diracSeriesTerm 𝕜 m =
      ((halfScalar ^ (m + 1) : ℝ) : 𝕜) • ContinuousMap.evalCLM 𝕜 (invSuccUnit m) := by
  have h : (1 / 2 : ℝ) = halfScalar := one_div 2; rw [diracSeriesTerm, h]

private theorem norm_evalCLM_unitInterval_le_one (𝕜 : Type*) [RCLike 𝕜] (t : unitInterval) :
    ‖(ContinuousMap.evalCLM 𝕜 t : StrongDual 𝕜 C(unitInterval, 𝕜))‖ ≤ 1 :=
  (ContinuousMap.evalCLM 𝕜 t : StrongDual 𝕜 C(unitInterval, 𝕜)).opNorm_le_bound zero_le_one
    fun g ↦ by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm g t

private theorem summable_diracSeriesTerm (𝕜 : Type*) [RCLike 𝕜] :
    Summable (diracSeriesTerm 𝕜) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ halfScalar ^ (m + 1))
    summable_half_pow_succ fun m ↦ ?_
  have hpow : 0 ≤ halfScalar ^ (m + 1) := pow_nonneg halfScalar_nonneg _
  rw [diracSeriesTerm_eq_halfScalar, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hpow]
  exact (mul_le_mul_of_nonneg_left (norm_evalCLM_unitInterval_le_one 𝕜 (invSuccUnit m))
    hpow).trans_eq (mul_one _)

/-- **Example 3.4(a) functional.** The bounded linear functional on `C(unitInterval, 𝕜)`
representing `μ = (1/2) * (∑_{m=1}^∞ 2^{-m} δ_{1/m} - δ_0)`. -/
@[expose] noncomputable def diracSeriesFunctional (𝕜 : Type*) [RCLike 𝕜] :
    StrongDual 𝕜 C(unitInterval, 𝕜) :=
  ((1 / 2 : ℝ) : 𝕜) • ((∑' m : ℕ, diracSeriesTerm 𝕜 m) - ContinuousMap.evalCLM 𝕜 0)

/-- Pointwise evaluation of `diracSeriesFunctional 𝕜` on `h : C(unitInterval, 𝕜)`. -/
theorem diracSeriesFunctional_apply (𝕜 : Type*) [RCLike 𝕜] (h : C(unitInterval, 𝕜)) :
    diracSeriesFunctional 𝕜 h =
      ((1 / 2 : ℝ) : 𝕜) *
        ((∑' m : ℕ, (((1 / 2 : ℝ) ^ (m + 1) : ℝ) : 𝕜) * h (invSuccUnit m)) - h 0) := by
  have heval_tsum : (∑' m : ℕ, diracSeriesTerm 𝕜 m) h =
      ∑' m : ℕ, (((1 / 2 : ℝ) ^ (m + 1) : ℝ) : 𝕜) * h (invSuccUnit m) := by
    simpa [diracSeriesTerm] using
      (ContinuousLinearMap.apply 𝕜 𝕜 h).map_tsum (summable_diracSeriesTerm 𝕜)
  change ((1 / 2 : ℝ) : 𝕜) * ((∑' m : ℕ, diracSeriesTerm 𝕜 m) h - h 0) = _
  rw [heval_tsum]

private theorem diracSeriesFunctional_apply_halfScalar (𝕜 : Type*) [RCLike 𝕜]
    (h : C(unitInterval, 𝕜)) :
    diracSeriesFunctional 𝕜 h =
      (halfScalar : 𝕜) *
        ((∑' m : ℕ, ((halfScalar ^ (m + 1) : ℝ) : 𝕜) * h (invSuccUnit m)) - h 0) := by
  have h12 : (1 / 2 : ℝ) = halfScalar := one_div 2; rw [diracSeriesFunctional_apply, h12]

private theorem summable_half_pow_mul_unit (𝕜 : Type*) [RCLike 𝕜] (h : C(unitInterval, 𝕜)) :
    Summable (fun m : ℕ ↦ ((halfScalar ^ (m + 1) : ℝ) : 𝕜) * h (invSuccUnit m)) := by
  refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right ‖h‖) fun m ↦ ?_
  have hpow : 0 ≤ halfScalar ^ (m + 1) := pow_nonneg halfScalar_nonneg _
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hpow]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _) hpow

/-- **Example 3.4(a), norm identity:** `‖diracSeriesFunctional 𝕜‖ = 1`. -/
theorem norm_diracSeriesFunctional (𝕜 : Type*) [RCLike 𝕜] :
    ‖diracSeriesFunctional 𝕜‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (diracSeriesFunctional 𝕜).opNorm_le_bound zero_le_one fun h ↦ ?_
    rw [one_mul, diracSeriesFunctional_apply_halfScalar, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg halfScalar_nonneg]
    have hsum_h := summable_half_pow_mul_unit 𝕜 h
    have htsum_le : ‖∑' m : ℕ, ((halfScalar ^ (m + 1) : ℝ) : 𝕜) * h (invSuccUnit m)‖ ≤ ‖h‖ := by
      calc ‖∑' m : ℕ, ((halfScalar ^ (m + 1) : ℝ) : 𝕜) * h (invSuccUnit m)‖
          ≤ ∑' m : ℕ, ‖((halfScalar ^ (m + 1) : ℝ) : 𝕜) * h (invSuccUnit m)‖ :=
            norm_tsum_le_tsum_norm hsum_h.norm
        _ ≤ ∑' m : ℕ, halfScalar ^ (m + 1) * ‖h‖ := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_) hsum_h.norm
              (summable_half_pow_succ.mul_right ‖h‖)
            have hpow : 0 ≤ halfScalar ^ (m + 1) := pow_nonneg halfScalar_nonneg _
            rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hpow]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h _) hpow
        _ = (∑' m : ℕ, halfScalar ^ (m + 1)) * ‖h‖ := tsum_mul_right
        _ = ‖h‖ := by rw [tsum_half_pow_succ, one_mul]
    have htri : ‖(∑' m : ℕ, ((halfScalar ^ (m + 1) : ℝ) : 𝕜) * h (invSuccUnit m)) - h 0‖ ≤
        ‖h‖ + ‖h‖ :=
      (norm_sub_le _ _).trans (add_le_add htsum_le (ContinuousMap.norm_coe_le_norm h 0))
    have hhalf2 : halfScalar * (‖h‖ + ‖h‖) = ‖h‖ := by norm_num [halfScalar]; ring
    nlinarith [halfScalar_nonneg]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε halfScalar_lt_one
    let a : ℝ := 1 / ((N + 2 : ℕ) : ℝ)
    let b : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
    have hba_pos : 0 < b - a := by
      have : a < b := one_div_lt_one_div_of_lt (by positivity) (by norm_cast; omega); linarith
    let ramp : ℝ → ℝ := fun t ↦ max (-1) (min 1 ((2 * t - (a + b)) / (b - a)))
    let hN_fun : C(unitInterval, 𝕜) :=
      ⟨fun t : unitInterval ↦ ((ramp (t : ℝ) : ℝ) : 𝕜),
        RCLike.continuous_ofReal.comp ((by unfold ramp; fun_prop : Continuous ramp).comp
          continuous_subtype_val)⟩
    have hhN_norm : ‖hN_fun‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ by
      change ‖((ramp (t : ℝ) : ℝ) : 𝕜)‖ ≤ 1; rw [RCLike.norm_ofReal, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hhN_zero : hN_fun 0 = -1 := by
      have hquot : (2 * (0 : ℝ) - (a + b)) / (b - a) ≤ -1 := by
        rw [div_le_iff₀ hba_pos]; linarith [show 0 < a by positivity]
      have hramp : ramp 0 = -1 := max_eq_left ((min_le_right _ _).trans hquot)
      change ((ramp (0 : ℝ) : ℝ) : 𝕜) = -1; rw [hramp, RCLike.ofReal_neg, RCLike.ofReal_one]
    have hhN_head : ∀ m : ℕ, m ≤ N → hN_fun (invSuccUnit m) = 1 := fun m hm ↦ by
      have hb_le : b ≤ (invSuccUnit m : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
      have hquot : 1 ≤ (2 * (invSuccUnit m : ℝ) - (a + b)) / (b - a) := by
        rw [le_div_iff₀ hba_pos]; linarith
      have hramp : ramp (invSuccUnit m : ℝ) = 1 := by simp [ramp, min_eq_left hquot]
      change ((ramp (invSuccUnit m : ℝ) : ℝ) : 𝕜) = 1; rw [hramp, RCLike.ofReal_one]
    have hsum_hN := summable_half_pow_mul_unit 𝕜 hN_fun
    have hsplit := Summable.sum_add_tsum_nat_add (N + 1) hsum_hN
    have hhead_sum :
        (∑ m ∈ Finset.range (N + 1), ((halfScalar ^ (m + 1) : ℝ) : 𝕜) * hN_fun (invSuccUnit m)) =
        (((∑ m ∈ Finset.range (N + 1), halfScalar ^ (m + 1)) : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [hhN_head m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), mul_one]
    have hgeom_head :
        (∑ m ∈ Finset.range (N + 1), halfScalar ^ (m + 1)) = 1 - halfScalar ^ (N + 1) := by
      have hshift : (∑ m ∈ Finset.range (N + 1), halfScalar ^ (m + 1)) =
          halfScalar * ∑ m ∈ Finset.range (N + 1), halfScalar ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hshift, geom_sum_eq halfScalar_lt_one.ne]; norm_num [halfScalar]; ring
    have htail_bound :
        ‖∑' k : ℕ, ((halfScalar ^ (k + (N + 1) + 1) : ℝ) : 𝕜) *
          hN_fun (invSuccUnit (k + (N + 1)))‖ ≤ halfScalar ^ (N + 1) := by
      have hsum_tail := (summable_nat_add_iff (N + 1)).mpr hsum_hN
      have hsum_tail_real : Summable (fun k : ℕ ↦ halfScalar ^ (k + (N + 1) + 1)) :=
        (summable_nat_add_iff (N + 1)).mpr summable_half_pow_succ
      calc ‖∑' k : ℕ, ((halfScalar ^ (k + (N + 1) + 1) : ℝ) : 𝕜) *
              hN_fun (invSuccUnit (k + (N + 1)))‖
          ≤ ∑' k : ℕ, ‖((halfScalar ^ (k + (N + 1) + 1) : ℝ) : 𝕜) *
              hN_fun (invSuccUnit (k + (N + 1)))‖ := norm_tsum_le_tsum_norm hsum_tail.norm
        _ ≤ ∑' k : ℕ, halfScalar ^ (k + (N + 1) + 1) := by
            refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_tail.norm hsum_tail_real
            have hpow : 0 ≤ halfScalar ^ (k + (N + 1) + 1) := pow_nonneg halfScalar_nonneg _
            rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hpow]
            exact (mul_le_mul_of_nonneg_left
              ((ContinuousMap.norm_coe_le_norm hN_fun _).trans hhN_norm) hpow).trans_eq (mul_one _)
        _ = halfScalar ^ (N + 1) * ∑' k : ℕ, halfScalar ^ (k + 1) := by
            rw [← tsum_mul_left]; congr 1; ext k; ring
        _ = halfScalar ^ (N + 1) := by rw [tsum_half_pow_succ, mul_one]
    have hre_ge : 1 - halfScalar ^ (N + 1) ≤ RCLike.re (diracSeriesFunctional 𝕜 hN_fun) := by
      rw [diracSeriesFunctional_apply_halfScalar, ← hsplit, hhead_sum, hgeom_head, hhN_zero,
        sub_neg_eq_add, RCLike.re_ofReal_mul, map_add, map_add, RCLike.ofReal_re, RCLike.one_re]
      have hre_tail : -(halfScalar ^ (N + 1)) ≤ RCLike.re (∑' k : ℕ,
          ((halfScalar ^ (k + (N + 1) + 1) : ℝ) : 𝕜) * hN_fun (invSuccUnit (k + (N + 1)))) :=
        (abs_le.mp ((RCLike.abs_re_le_norm _).trans htail_bound)).1
      have h2half : halfScalar * 2 = 1 := by norm_num [halfScalar]
      have hcalc : 1 - halfScalar ^ (N + 1) =
          halfScalar * (1 - halfScalar ^ (N + 1) + -(halfScalar ^ (N + 1)) + 1) := by
        conv_lhs =>
          rw [show 1 - halfScalar ^ (N + 1) = (halfScalar * 2) * (1 - halfScalar ^ (N + 1)) by
            rw [h2half, one_mul]]
        ring
      rw [hcalc]; exact mul_le_mul_of_nonneg_left (by linarith) halfScalar_nonneg
    have hnorm_ge : 1 - halfScalar ^ (N + 1) ≤ ‖diracSeriesFunctional 𝕜‖ :=
      hre_ge.trans ((RCLike.re_le_norm _).trans (((diracSeriesFunctional 𝕜).le_opNorm hN_fun).trans
        ((mul_le_mul_of_nonneg_left hhN_norm (norm_nonneg _)).trans_eq (mul_one _))))
    have hpow_lt : halfScalar ^ (N + 1) < ε := by
      rw [pow_succ]
      nlinarith [pow_nonneg halfScalar_nonneg N, halfScalar_nonneg, halfScalar_lt_one]
    linarith

private theorem diracSeriesFunctional_ne_zero (𝕜 : Type*) [RCLike 𝕜] :
    diracSeriesFunctional 𝕜 ≠ 0 := fun h0 ↦ by
  have := norm_diracSeriesFunctional 𝕜; rw [h0] at this; simp at this

/-- **Example 3.4(a), non-attainment.** -/
theorem not_exists_norm_attaining_diracSeriesFunctional (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ h : C(unitInterval, 𝕜),
      ‖h‖ = 1 ∧ ‖diracSeriesFunctional 𝕜 h‖ = ‖diracSeriesFunctional 𝕜‖ := by
  rintro ⟨h, hh_norm, hh_att⟩
  rw [norm_diracSeriesFunctional] at hh_att
  have hval_ne : diracSeriesFunctional 𝕜 h ≠ 0 := norm_ne_zero_iff.mp (by rw [hh_att]; norm_num)
  let ω : 𝕜 := (diracSeriesFunctional 𝕜 h)⁻¹
  have hω_norm : ‖ω‖ = 1 := by simp [ω, hh_att]
  let h' : C(unitInterval, 𝕜) := ω • h
  have hh'_norm : ‖h'‖ = 1 := by simp [h', norm_smul, hω_norm, hh_norm]
  have hh'_val : diracSeriesFunctional 𝕜 h' = 1 := by
    simp [h', ω, map_smul, smul_eq_mul, inv_mul_cancel₀ hval_ne]
  have hsum_h' := summable_half_pow_mul_unit 𝕜 h'
  have hsum_re : Summable (fun m : ℕ ↦ halfScalar ^ (m + 1) * RCLike.re (h' (invSuccUnit m))) := by
    simpa [RCLike.reCLM_apply, RCLike.re_ofReal_mul] using
      (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).summable hsum_h'
  have hre_eq : halfScalar *
      ((∑' m : ℕ, halfScalar ^ (m + 1) * RCLike.re (h' (invSuccUnit m))) -
        RCLike.re (h' 0)) = 1 := by
    have h1 := congrArg RCLike.re hh'_val
    rw [diracSeriesFunctional_apply_halfScalar, RCLike.re_ofReal_mul, map_sub, RCLike.one_re] at h1
    change halfScalar * ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
        (∑' m : ℕ, ((halfScalar ^ (m + 1) : ℝ) : 𝕜) * h' (invSuccUnit m)) -
      RCLike.re (h' 0)) = 1 at h1
    rw [(RCLike.reCLM : 𝕜 →L[ℝ] ℝ).map_tsum hsum_h'] at h1
    simpa [RCLike.reCLM_apply, RCLike.re_ofReal_mul] using h1
  have hre_zero_le : -RCLike.re (h' 0) ≤ 1 := by
    have h1 : |RCLike.re (h' 0)| ≤ 1 :=
      (RCLike.abs_re_le_norm _).trans ((ContinuousMap.norm_coe_le_norm h' 0).trans_eq hh'_norm)
    linarith [(abs_le.mp h1).1]
  have hre_term_le :
      ∀ m : ℕ, halfScalar ^ (m + 1) * RCLike.re (h' (invSuccUnit m)) ≤ halfScalar ^ (m + 1) :=
    fun m ↦ mul_le_of_le_one_right (pow_nonneg halfScalar_nonneg _)
      ((RCLike.re_le_norm _).trans ((ContinuousMap.norm_coe_le_norm h' _).trans_eq hh'_norm))
  have htsum_re_le :
      (∑' m : ℕ, halfScalar ^ (m + 1) * RCLike.re (h' (invSuccUnit m))) ≤ 1 :=
    (Summable.tsum_le_tsum hre_term_le hsum_re summable_half_pow_succ).trans_eq tsum_half_pow_succ
  have h2half : halfScalar * 2 = 1 := by norm_num [halfScalar]
  have htsum_re_eq : (∑' m : ℕ, halfScalar ^ (m + 1) * RCLike.re (h' (invSuccUnit m))) = 1 := by
    nlinarith [halfScalar_nonneg]
  have hre_zero_eq : RCLike.re (h' 0) = -1 := by nlinarith [halfScalar_nonneg]
  have hrew : (fun m : ℕ ↦ halfScalar ^ (m + 1) * (1 - RCLike.re (h' (invSuccUnit m)))) =
      fun m : ℕ ↦ halfScalar ^ (m + 1) -
        halfScalar ^ (m + 1) * RCLike.re (h' (invSuccUnit m)) := funext fun m ↦ by ring
  have hdiff_summable :
      Summable (fun m : ℕ ↦ halfScalar ^ (m + 1) * (1 - RCLike.re (h' (invSuccUnit m)))) := by
    rw [hrew]; exact summable_half_pow_succ.sub hsum_re
  have hdiff_tsum :
      (∑' m : ℕ, halfScalar ^ (m + 1) * (1 - RCLike.re (h' (invSuccUnit m)))) = 0 := by
    rw [hrew, Summable.tsum_sub summable_half_pow_succ hsum_re, tsum_half_pow_succ,
      htsum_re_eq, sub_self]
  have hall_one : ∀ m : ℕ, RCLike.re (h' (invSuccUnit m)) = 1 := by
    intro m
    have hdiff_nonneg : ∀ k : ℕ, 0 ≤ halfScalar ^ (k + 1) * (1 - RCLike.re (h' (invSuccUnit k))) :=
      fun k ↦ mul_nonneg (pow_nonneg halfScalar_nonneg _)
        (sub_nonneg.mpr ((RCLike.re_le_norm _).trans
          ((ContinuousMap.norm_coe_le_norm h' (invSuccUnit k)).trans_eq hh'_norm)))
    have hterm_zero : halfScalar ^ (m + 1) * (1 - RCLike.re (h' (invSuccUnit m))) = 0 :=
      le_antisymm ((hdiff_summable.le_tsum m fun k _ ↦ hdiff_nonneg k).trans_eq hdiff_tsum)
        (hdiff_nonneg m)
    have hsub0 : 1 - RCLike.re (h' (invSuccUnit m)) = 0 :=
      (mul_eq_zero.mp hterm_zero).resolve_left (pow_ne_zero (m + 1) halfScalar_ne_zero)
    linarith
  have ht_cont :
      Tendsto (fun m : ℕ ↦ RCLike.re (h' (invSuccUnit m))) atTop (𝓝 (RCLike.re (h' 0))) :=
    ((RCLike.continuous_re.comp h'.continuous).tendsto 0).comp tendsto_invSuccUnit
  have ht_const : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (-1 : ℝ)) := by
    simpa [hall_one, hre_zero_eq] using ht_cont
  exact absurd (tendsto_nhds_unique ht_const tendsto_const_nhds) (by norm_num)

/-- **Example 3.4(a), projection constant and non-attainment.** -/
theorem relativeProjectionConstant_ker_diracSeriesFunctional (𝕜 : Type*) [RCLike 𝕜] :
    (LinearMap.ker (diracSeriesFunctional 𝕜).toLinearMap).relativeProjectionConstant = 2 :=
  have := ContinuousMap.hasDaugavetProperty_unitInterval 𝕜
  relativeProjectionConstant_ker_eq_two (diracSeriesFunctional_ne_zero 𝕜)

theorem finrank_quotient_ker_diracSeriesFunctional (𝕜 : Type*) [RCLike 𝕜] :
    Module.finrank 𝕜 (C(unitInterval, 𝕜) ⧸ LinearMap.ker (diracSeriesFunctional 𝕜).toLinearMap) =
      1 := by
  obtain ⟨hW_dim, _, hker⟩ :=
    spanDual_singleton_finrank_and_preAnnihilator _ (diracSeriesFunctional_ne_zero 𝕜)
  rw [← hker, finrank_quotient_preAnnihilator _, hW_dim]

theorem not_exists_isMinimalProjection_ker_diracSeriesFunctional (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ P : C(unitInterval, 𝕜) →L[𝕜] LinearMap.ker (diracSeriesFunctional 𝕜).toLinearMap,
      isMinimalProjection (LinearMap.ker (diracSeriesFunctional 𝕜).toLinearMap) P := by
  have := ContinuousMap.hasDaugavetProperty_unitInterval 𝕜
  rw [exists_isMinimalProjection_ker_iff (diracSeriesFunctional_ne_zero 𝕜)]
  exact not_exists_norm_attaining_diracSeriesFunctional 𝕜

private theorem integrable_unitInterval_mul (𝕜 : Type*) [RCLike 𝕜]
    (g : Lp 𝕜 1 (volume : Measure unitInterval)) :
    Integrable (fun t : unitInterval ↦ ((t : ℝ) : 𝕜) * (g : unitInterval → 𝕜) t) :=
  (L1.integrable_coeFn g).bdd_mul
    (RCLike.continuous_ofReal.comp continuous_subtype_val).aestronglyMeasurable (c := 1)
    (ae_of_all _ fun t ↦ by
      change ‖((t : ℝ) : 𝕜)‖ ≤ 1; rw [RCLike.norm_ofReal, abs_of_nonneg t.2.1]; exact t.2.2)

/-- **Example 3.4(b) functional.** The bounded linear functional on
`Lp 𝕜 1 (volume : Measure unitInterval)` given by
`g ↦ ∫ t : unitInterval, (t : 𝕜) * g t ∂volume`. -/
@[expose] noncomputable def linearWeightFunctional (𝕜 : Type*) [RCLike 𝕜] :
    StrongDual 𝕜 (Lp 𝕜 1 (volume : Measure unitInterval)) :=
  LinearMap.mkContinuous
    { toFun := fun g : Lp 𝕜 1 (volume : Measure unitInterval) ↦
        ∫ t : unitInterval, ((t : ℝ) : 𝕜) * (g : unitInterval → 𝕜) t
      map_add' := fun g₁ g₂ ↦ by
        rw [← integral_add (integrable_unitInterval_mul 𝕜 g₁) (integrable_unitInterval_mul 𝕜 g₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with t ht
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring }
    1
    (fun g ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae (integrable_unitInterval_mul 𝕜 g).norm
        (L1.integrable_coeFn g).norm (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2)

/-- Pointwise evaluation of `linearWeightFunctional 𝕜`. -/
theorem linearWeightFunctional_apply (𝕜 : Type*) [RCLike 𝕜]
    (g : Lp 𝕜 1 (volume : Measure unitInterval)) :
    linearWeightFunctional 𝕜 g = ∫ t : unitInterval, ((t : ℝ) : 𝕜) * (g : unitInterval → 𝕜) t :=
  rfl

/-- **Example 3.4(b), norm identity:** `‖linearWeightFunctional 𝕜‖ = 1`. -/
theorem norm_linearWeightFunctional (𝕜 : Type*) [RCLike 𝕜] :
    ‖linearWeightFunctional 𝕜‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  let m : ℕ := n + 2
  have hm_pos : 0 < (m : ℝ) := by positivity
  let a : unitInterval := ⟨1 - 1 / (m : ℝ), ⟨by
    have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) hm_pos.le
    linarith, by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith⟩⟩
  let s : Set unitInterval := Set.Ici a
  have hs : MeasurableSet s := measurableSet_Ici
  have hvol : (volume : Measure unitInterval) s = ENNReal.ofReal (1 / (m : ℝ)) := by
    simp [s, a, unitInterval.volume_Ici]
  have hvol_fin : (volume : Measure unitInterval) s ≠ ∞ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  let g_n : Lp 𝕜 1 (volume : Measure unitInterval) :=
    ((m : ℝ) : 𝕜) • indicatorConstLp 1 hs hvol_fin (1 : 𝕜)
  have hg_norm : ‖g_n‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hm_pos,
      norm_indicatorConstLp (p := 1) one_ne_zero ENNReal.one_ne_top (hs := hs) (hμs := hvol_fin)]
    simp [measureReal_def, hvol]
  have hval : linearWeightFunctional 𝕜 g_n = ((m : ℝ) : 𝕜) * ∫ t in s, ((t : ℝ) : 𝕜) := by
    rw [linearWeightFunctional_apply]
    have hae : (fun t : unitInterval ↦ ((t : ℝ) : 𝕜) * (g_n : unitInterval → 𝕜) t) =ᵐ[volume]
        s.indicator (fun t : unitInterval ↦ ((m : ℝ) : 𝕜) * ((t : ℝ) : 𝕜)) := by
      filter_upwards [Lp.coeFn_smul ((m : ℝ) : 𝕜) (indicatorConstLp 1 hs hvol_fin (1 : 𝕜)),
        indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hvol_fin) (c := (1 : 𝕜))] with t hsm hind
      rw [hsm, Pi.smul_apply, hind]
      by_cases ht : t ∈ s
      · simp only [ht, indicator_of_mem, mul_one, smul_eq_mul]
        exact mul_comm ((t : ℝ) : 𝕜) ((m : ℝ) : 𝕜)
      · simp [ht]
    rw [integral_congr_ae hae, integral_indicator hs, integral_const_mul]
  have hre_ge : 1 - 1 / (m : ℝ) ≤ RCLike.re (linearWeightFunctional 𝕜 g_n) := by
    rw [hval, RCLike.re_ofReal_mul]
    have hint_sK : Integrable (fun t : unitInterval ↦ ((t : ℝ) : 𝕜)) (volume.restrict s) :=
      (RCLike.continuous_ofReal.comp continuous_subtype_val).continuousOn.integrableOn_compact
        isClosed_Ici.isCompact
    have hint_sR : IntegrableOn (fun t : unitInterval ↦ (t : ℝ)) s volume :=
      (continuous_subtype_val : Continuous fun t : unitInterval ↦ (t : ℝ)).continuousOn
        |>.integrableOn_compact isClosed_Ici.isCompact
    rw [show RCLike.re (∫ t in s, ((t : ℝ) : 𝕜)) = ∫ t in s, (t : ℝ) by
      simpa using ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm hint_sK).symm]
    have hlow_int : (1 - 1 / (m : ℝ)) * (1 / (m : ℝ)) ≤ ∫ t in s, (t : ℝ) := by
      have hconst : ∫ _t in s, (1 - 1 / (m : ℝ)) = (1 - 1 / (m : ℝ)) * (1 / (m : ℝ)) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol,
          ENNReal.toReal_ofReal (by positivity), mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := hvol_fin)) hint_sR hs fun t ht ↦ ht
    calc 1 - 1 / (m : ℝ) = (m : ℝ) * ((1 - 1 / (m : ℝ)) * (1 / (m : ℝ))) := by
          field_simp [hm_pos.ne']
      _ ≤ (m : ℝ) * ∫ t in s, (t : ℝ) := mul_le_mul_of_nonneg_left hlow_int hm_pos.le
  have hnorm_ge : 1 - 1 / (m : ℝ) ≤ ‖linearWeightFunctional 𝕜‖ := by
    calc 1 - 1 / (m : ℝ) ≤ RCLike.re (linearWeightFunctional 𝕜 g_n) := hre_ge
      _ ≤ ‖linearWeightFunctional 𝕜 g_n‖ := RCLike.re_le_norm _
      _ ≤ ‖linearWeightFunctional 𝕜‖ * ‖g_n‖ := (linearWeightFunctional 𝕜).le_opNorm g_n
      _ = ‖linearWeightFunctional 𝕜‖ := by rw [hg_norm, mul_one]
  have hm_gt : 1 / ε < (m : ℝ) := by
    have : (n : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : n < m)
    linarith
  have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
  have hinv_lt : 1 / (m : ℝ) < ε := by rw [div_lt_iff₀ hm_pos]; linarith
  linarith

private theorem linearWeightFunctional_ne_zero (𝕜 : Type*) [RCLike 𝕜] :
    linearWeightFunctional 𝕜 ≠ 0 := fun h0 ↦ by
  have := norm_linearWeightFunctional 𝕜; rw [h0] at this; simp at this

/-- **Example 3.4(b), non-attainment.** -/
theorem not_exists_norm_attaining_linearWeightFunctional (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ g : Lp 𝕜 1 (volume : Measure unitInterval),
      ‖g‖ = 1 ∧ ‖linearWeightFunctional 𝕜 g‖ = ‖linearWeightFunctional 𝕜‖ := by
  rintro ⟨g, hg_norm, hg_att⟩
  rw [norm_linearWeightFunctional, linearWeightFunctional_apply] at hg_att
  have hint_t_norm : Integrable (fun t : unitInterval ↦ (t : ℝ) * ‖(g : unitInterval → 𝕜) t‖) := by
    have heq : (fun t : unitInterval ↦ (t : ℝ) * ‖(g : unitInterval → 𝕜) t‖) =
        fun t : unitInterval ↦ ‖((t : ℝ) : 𝕜) * (g : unitInterval → 𝕜) t‖ := by
      ext t; simp [norm_mul, abs_of_nonneg t.2.1]
    rw [heq]; exact (integrable_unitInterval_mul 𝕜 g).norm
  have hchain_le : ∫ t : unitInterval, (t : ℝ) * ‖(g : unitInterval → 𝕜) t‖ ≤ 1 := by
    calc ∫ t : unitInterval, (t : ℝ) * ‖(g : unitInterval → 𝕜) t‖
        ≤ ∫ t : unitInterval, ‖(g : unitInterval → 𝕜) t‖ :=
          integral_mono_ae hint_t_norm (L1.integrable_coeFn g).norm (ae_of_all _ fun t ↦
            mul_le_of_le_one_left (norm_nonneg _) t.2.2)
      _ = ‖g‖ := (L1.norm_eq_integral_norm g).symm
      _ = 1 := hg_norm
  have hchain_ge : 1 ≤ ∫ t : unitInterval, (t : ℝ) * ‖(g : unitInterval → 𝕜) t‖ := by
    calc (1 : ℝ) = ‖∫ t : unitInterval, ((t : ℝ) : 𝕜) * (g : unitInterval → 𝕜) t‖ := hg_att.symm
      _ ≤ ∫ t : unitInterval, ‖((t : ℝ) : 𝕜) * (g : unitInterval → 𝕜) t‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : unitInterval, (t : ℝ) * ‖(g : unitInterval → 𝕜) t‖ :=
          integral_congr_ae (ae_of_all _ fun t ↦ by simp [norm_mul, abs_of_nonneg t.2.1])
  have hdiff_zero : (∫ t : unitInterval, (1 - (t : ℝ)) * ‖(g : unitInterval → 𝕜) t‖) = 0 := by
    have hrew : (fun t : unitInterval ↦ (1 - (t : ℝ)) * ‖(g : unitInterval → 𝕜) t‖) =
        fun t : unitInterval ↦
          ‖(g : unitInterval → 𝕜) t‖ - (t : ℝ) * ‖(g : unitInterval → 𝕜) t‖ := by ext t; ring
    rw [hrew, integral_sub (L1.integrable_coeFn g).norm hint_t_norm,
      ← L1.norm_eq_integral_norm g, hg_norm]; linarith
  have hae_zero :
      (fun t : unitInterval ↦ (1 - (t : ℝ)) * ‖(g : unitInterval → 𝕜) t‖) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun t : unitInterval ↦ mul_nonneg (sub_nonneg.mpr t.2.2) (norm_nonneg _))
      ((L1.integrable_coeFn g).norm.sub hint_t_norm |>.congr (ae_of_all _ fun t ↦ by
        dsimp only [Pi.sub_apply]; ring))).mp hdiff_zero
  have hno_one : ∀ᵐ t : unitInterval ∂volume, t ≠ (1 : unitInterval) := by
    rw [ae_iff]; push Not; exact measure_singleton (1 : unitInterval)
  have hg_zero : g = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [hae_zero, hno_one,
      Lp.coeFn_zero 𝕜 1 (volume : Measure unitInterval)] with t ht ht1 hz
    rw [hz]
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (Subtype.coe_ne_coe.mpr ht1)
    exact norm_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by linarith))
  rw [hg_zero, norm_zero] at hg_norm; norm_num at hg_norm

/-- **Example 3.4(b), projection constant and non-attainment.** -/
theorem relativeProjectionConstant_ker_linearWeightFunctional (𝕜 : Type*) [RCLike 𝕜] :
    (LinearMap.ker (linearWeightFunctional 𝕜).toLinearMap).relativeProjectionConstant = 2 := by
  have := MeasureTheory.Lp.hasDaugavetProperty_one_unitInterval 𝕜
  exact relativeProjectionConstant_ker_eq_two (linearWeightFunctional_ne_zero 𝕜)

theorem not_exists_isMinimalProjection_ker_linearWeightFunctional (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ P : Lp 𝕜 1 (volume : Measure unitInterval) →L[𝕜]
        LinearMap.ker (linearWeightFunctional 𝕜).toLinearMap,
      isMinimalProjection (LinearMap.ker (linearWeightFunctional 𝕜).toLinearMap) P := by
  have := MeasureTheory.Lp.hasDaugavetProperty_one_unitInterval 𝕜
  rw [exists_isMinimalProjection_ker_iff (linearWeightFunctional_ne_zero 𝕜)]
  exact not_exists_norm_attaining_linearWeightFunctional 𝕜

end HyperplaneExamples

/-! ### Corollary 3.5: Finite-codimensional annihilators in `C([0, 1])` -/

section C01Annihilator

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Corollary 3.5:** projection constant on
`C(unitInterval, 𝕜)`. -/
theorem relativeProjectionConstant_preAnnihilator_continuousMap_unitInterval
    (W : Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜))) [FiniteDimensional 𝕜 W] :
    (preAnnihilator W).relativeProjectionConstant = 1 + W.relativeProjectionConstant :=
  have := ContinuousMap.hasDaugavetProperty_unitInterval 𝕜
  relativeProjectionConstant_preAnnihilator W

/-- **Corollary 3.5:** real-valued projection constant. -/
theorem relativeProjectionConstant_preAnnihilator_continuousMap_unitInterval_toReal
    (W : Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜))) [FiniteDimensional 𝕜 W] :
    (preAnnihilator W).relativeProjectionConstant.toReal =
      1 + W.relativeProjectionConstant.toReal :=
  have := ContinuousMap.hasDaugavetProperty_unitInterval 𝕜
  relativeProjectionConstant_preAnnihilator_toReal W

/-- **Corollary 3.5:** codimension formula. -/
theorem finrank_quotient_preAnnihilator_continuousMap_unitInterval
    (W : Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜))) [FiniteDimensional 𝕜 W] :
    Module.finrank 𝕜 (C(unitInterval, 𝕜) ⧸ preAnnihilator W) = Module.finrank 𝕜 W :=
  finrank_quotient_preAnnihilator W

/-- **Corollary 3.5:** non-attainment transfer. -/
theorem not_exists_isMinimalProjection_preAnnihilator_continuousMap_unitInterval
    (W : Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜))) [FiniteDimensional 𝕜 W]
    (hno : ¬ ∃ Q : StrongDual 𝕜 C(unitInterval, 𝕜) →L[𝕜] W, isWeakStarMinimalProjection W Q) :
    ¬ ∃ P : C(unitInterval, 𝕜) →L[𝕜] preAnnihilator W,
      isMinimalProjection (preAnnihilator W) P := by
  have := ContinuousMap.hasDaugavetProperty_unitInterval 𝕜
  rwa [exists_isMinimalProjection_preAnnihilator_iff W]

/-- Membership characterization of the pre-annihilator in `C(unitInterval, 𝕜)` of a subspace
`W : Submodule 𝕜 (MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜)`. -/
theorem mem_preAnnihilator_map_rieszIsometryEquiv_iff
    (W : Submodule 𝕜 (MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜))
    (f : C(unitInterval, 𝕜)) :
    let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜
    f ∈ preAnnihilator (W.map R.toLinearEquiv.toLinearMap) ↔ ∀ μ ∈ W, R μ f = 0 := by
  intro R; simp only [mem_preAnnihilator_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv]
  exact ⟨fun h μ hμ ↦ h (R μ) ⟨μ, hμ, rfl⟩, by rintro h _ ⟨μ, hμ, rfl⟩; exact h μ hμ⟩

/-- **Corollary 3.5:** measure-space projection constant. -/
theorem relativeProjectionConstant_preAnnihilator_map_rieszIsometryEquiv_unitInterval
    (W : Submodule 𝕜 (MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜))
    [FiniteDimensional 𝕜 W] :
    let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜
    (preAnnihilator (W.map R.toLinearEquiv.toLinearMap)).relativeProjectionConstant =
      1 + W.relativeProjectionConstant := by
  intro R
  let W' : Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜)) := W.map R.toLinearEquiv.toLinearMap
  have : FiniteDimensional 𝕜 W' := Module.Finite.equiv (R.toLinearEquiv.submoduleMap W)
  rw [relativeProjectionConstant_preAnnihilator_continuousMap_unitInterval W',
    Submodule.relativeProjectionConstant_map_linearIsometryEquiv W R]

/-- **Corollary 3.5:** measure-space codimension formula. -/
theorem finrank_quotient_preAnnihilator_map_rieszIsometryEquiv_unitInterval
    (W : Submodule 𝕜 (MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜))
    [FiniteDimensional 𝕜 W] :
    let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜
    Module.finrank 𝕜
      (C(unitInterval, 𝕜) ⧸ preAnnihilator (W.map R.toLinearEquiv.toLinearMap)) =
      Module.finrank 𝕜 W := by
  intro R
  let W' : Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜)) := W.map R.toLinearEquiv.toLinearMap
  have : FiniteDimensional 𝕜 W' := Module.Finite.equiv (R.toLinearEquiv.submoduleMap W)
  rw [finrank_quotient_preAnnihilator_continuousMap_unitInterval W',
    (R.toLinearEquiv.submoduleMap W).finrank_eq]

/-- **Corollary 3.5:** measure-space non-attainment transfer. -/
theorem not_exists_isMinimalProjection_preAnnihilator_map_rieszIsometryEquiv_unitInterval
    (W : Submodule 𝕜 (MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜))
    [FiniteDimensional 𝕜 W]
    (hno : ¬ ∃ Q : MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜 →L[𝕜] W,
      let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜
      isMinimalProjection W Q ∧
        isWeakStarContinuous
          (R.toLinearIsometry.toContinuousLinearMap.comp
            ((W.subtypeL.comp Q).comp R.symm.toLinearIsometry.toContinuousLinearMap))) :
    let R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜
    ¬ ∃ P : C(unitInterval, 𝕜) →L[𝕜] preAnnihilator (W.map R.toLinearEquiv.toLinearMap),
      isMinimalProjection (preAnnihilator (W.map R.toLinearEquiv.toLinearMap)) P := by
  intro R
  let W' : Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜)) := W.map R.toLinearEquiv.toLinearMap
  have : FiniteDimensional 𝕜 W' := Module.Finite.equiv (R.toLinearEquiv.submoduleMap W)
  refine not_exists_isMinimalProjection_preAnnihilator_continuousMap_unitInterval W' ?_
  rintro ⟨Q', hQ'⟩; have hQ'_parts := isWeakStarMinimalProjection_iff.mp hQ'
  refine hno ⟨(conjProjection R W).symm Q', (isMinimalProjection_map_iff R W Q').mp hQ'_parts.1, ?_⟩
  have hcomp : R.toLinearIsometry.toContinuousLinearMap.comp
      ((W.subtypeL.comp ((conjProjection R W).symm Q')).comp
        R.symm.toLinearIsometry.toContinuousLinearMap) = W'.subtypeL.comp Q' := by
    ext Λ f
    change R (((conjProjection R W).symm Q') (R.symm Λ)) f =
      ((Q' Λ : W') : StrongDual 𝕜 C(unitInterval, 𝕜)) f
    simp [coe_conjProjection_symm_apply, R.apply_symm_apply]
  rw [hcomp]; exact hQ'_parts.2
end C01Annihilator
end Papers.arxiv_2604_10771
