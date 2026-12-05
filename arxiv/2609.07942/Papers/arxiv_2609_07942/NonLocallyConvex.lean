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

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.Compactness.Paracompact
public import Papers.arxiv_2609_07942.NeuralNetwork
public import Papers.arxiv_2609_07942.TVS

import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Universal Approximation in Non-Locally Convex Topological Vector Spaces

Formalization of Section 4 of Emanuele Zappala, *Universal approximation of continuous maps between
topological vector spaces* (`arXiv:2609.07942v2`, `universal_tvs_v2.tex`), treating continuous maps
on compact subsets of finite Lebesgue covering dimension from paracompact Hausdorff real TVSs into
general (possibly non-locally convex) real topological vector spaces.

## Main declarations

* `Papers.arxiv_2609_07942.exists_finite_open_subcover_order_le_of_isCompact`: arbitrary open
  cover reduction on compact subsets of finite Lebesgue covering dimension (`HasCoveringDimLE`).
* `Papers.arxiv_2609_07942.nonlocal_T_approx_of_continuousOn`,
  `Papers.arxiv_2609_07942.nonlocal_T_approx`, and
  `exists_uniformContinuousAddGroup_finiteDimensional_approx_of_isCompact`
  (all in `Papers.arxiv_2609_07942`):
  finite-dimensional continuous approximation on compact sets of finite covering dimension and
  Katětov uniformly continuous extension to the ambient space (generalized without
  `ParacompactSpace Y`).
* `Papers.arxiv_2609_07942.universal_approximation_nonLocallyConvex_of_continuousOn`,
  `Papers.arxiv_2609_07942.universal_approximation_nonLocallyConvex`,
  `Papers.arxiv_2609_07942.universal_approximation_nonLocallyConvex_exists`,
  `Papers.arxiv_2609_07942.universal_approximation_nonLocallyConvex_tanh`,
  `Papers.arxiv_2609_07942.universal_approximation_nonLocallyConvex_relu`: universal
  neural-network approximation for continuous maps on compact subsets of finite covering dimension
  from a paracompact Hausdorff real TVS `X` into a general (possibly non-locally convex) real TVS
  `Y` (without local convexity on `X` or `Y`, assuming `[T2Space Y]` only in `_exists`), plus
  unconditional `Real.tanh` and `Real.relu` specializations.

## Source correspondence

* `arXiv:2609.07942v2` (`universal_tvs_v2.tex`):
  - Section 2 (line 193): Lebesgue covering dimension (`HasCoveringDimLE`, `HasFiniteCoveringDim`).
  - Section 4, Lemma `lem:nonlocal_T_approx` (lines 298–318): finite-dimensional approximation on
    compact subsets of finite covering dimension and Katětov uniform extension; formalized in full
    generality for `ContinuousOn T K` without assuming `ParacompactSpace Y`, which is unused in the
    proof.
  - Section 4, Theorem `thm:Universal_NLC` (lines 338–354): universal approximation in non-locally
    convex TVSs on compact subsets of finite topological dimension.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_07942

/-! ### 1. Compact Finite-Covering-Dimension Open Cover Reduction -/

/-- Given a compact subset `K ⊆ X` with Lebesgue covering dimension at most `d`, any arbitrary
open cover `{U i}` of `K` admits a finite open refinement `{O j}_{j < r}` covering `K` with
`O j ⊆ U (c j)` and pointwise multiplicity `{j | x ∈ O j}.ncard ≤ d + 1` at every `x ∈ K`. -/
theorem exists_finite_open_subcover_order_le_of_isCompact
    {X ι : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {d : ℕ}
    (hdim : HasCoveringDimLE K d) {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : K ⊆ ⋃ i, U i) :
    ∃ (r : ℕ) (c : Fin r → ι) (O : Fin r → Set X),
      (∀ j, IsOpen (O j)) ∧ (∀ j, O j ⊆ U (c j)) ∧ K ⊆ ⋃ j, O j ∧
        ∀ x ∈ K, {j : Fin r | x ∈ O j}.ncard ≤ d + 1 := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcov
  let e : Fin s.card ≃ s := s.equivFin.symm
  let c : Fin s.card → ι := fun j ↦ (e j).1
  let UK : Fin s.card → Set K := fun j ↦ (Subtype.val : K → X) ⁻¹' U (c j)
  have hUK_open : ∀ j, IsOpen (UK j) := fun j ↦ (hU (c j)).preimage continuous_subtype_val
  have hUK_cov : (⋃ j, UK j) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs x.2)
    refine mem_iUnion.mpr ⟨e.symm ⟨i, hi⟩, ?_⟩
    change x.1 ∈ U (e (e.symm ⟨i, hi⟩)).1
    simpa only [Equiv.apply_symm_apply] using hxi
  obtain ⟨V, hV_open, hV_sub, hV_cov, hV_card⟩ := hdim s.card UK hUK_open hUK_cov
  choose O' hO'_open hO'_pre using fun j ↦ isOpen_induced_iff.mp (hV_open j)
  let O : Fin s.card → Set X := fun j ↦ O' j ∩ U (c j)
  refine ⟨s.card, c, O, fun j ↦ (hO'_open j).inter (hU (c j)), fun j ↦ inter_subset_right,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (hV_cov ▸ mem_univ (⟨x, hx⟩ : K))
    have hxO' : x ∈ O' j := by
      have : (⟨x, hx⟩ : K) ∈ (Subtype.val : K → X) ⁻¹' O' j := (hO'_pre j).symm ▸ hj
      exact this
    exact mem_iUnion.mpr ⟨j, hxO', hV_sub j hj⟩
  · have heq : {j : Fin s.card | x ∈ O j} = {j : Fin s.card | (⟨x, hx⟩ : K) ∈ V j} := by
      ext j
      simp only [mem_ofPred_eq, O, mem_inter_iff]
      refine ⟨fun ⟨hxO', _⟩ ↦ ?_, fun hj ↦ ⟨?_, hV_sub j hj⟩⟩
      · rw [← hO'_pre j]
        exact hxO'
      · have : (⟨x, hx⟩ : K) ∈ (Subtype.val : K → X) ⁻¹' O' j := (hO'_pre j).symm ▸ hj
        exact this
    rw [heq]
    exact hV_card ⟨x, hx⟩

/-! ### 2. Finite-Dimensional Uniform Approximation via Covering Dimension -/

/-- On a compact subset `K` of finite Lebesgue covering dimension in a paracompact Hausdorff
topological additive group `X`, any continuous map `T : K → Y` into a real TVS `Y` (without
assuming local convexity, paracompactness, or Hausdorffness of `Y`) can be approximated within any
`U ∈ 𝓝 0` on `K` by a continuous map `F : K → E` into a finite-dimensional subspace `E ≤ Y`,
together with a uniformly continuous extension `Fhat : X → E`. -/
theorem nonlocal_T_approx_of_continuousOn
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y]
    {T : X → Y} {K : Set X} (hT : ContinuousOn T K) (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (E : Submodule ℝ Y) (F : K → Y) (Fhat : X → E),
      FiniteDimensional ℝ E ∧
      Continuous F ∧
      (∀ x : K, F x ∈ E) ∧
      (∀ x : K, T x.1 - F x ∈ U) ∧
      UniformContinuousAddGroup Fhat ∧
      ∀ x : K, (Fhat x.1 : Y) = F x := by
  obtain ⟨d, hd⟩ := hdim
  obtain ⟨W, hW0, hWo, hWbal, hWsub⟩ := exists_open_balanced_iteratedAddSet_subset d hU
  let S : K → Set K := fun x ↦ {y : K | T y.1 - T x.1 ∈ W}
  have hS_open : ∀ x : K, IsOpen (S x) := fun x ↦
    hWo.preimage ((continuousOn_iff_continuous_domRestrict.mp hT).sub continuous_const)
  choose Ux hUx_open hUx_pre using fun x : K ↦ isOpen_induced_iff.mp (hS_open x)
  have hUx_cov : K ⊆ ⋃ x : K, Ux x := fun x hx ↦ by
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hmem : (⟨x, hx⟩ : K) ∈ S ⟨x, hx⟩ := by
      simp only [S, mem_ofPred_eq, sub_self]
      exact hW0
    rw [← hUx_pre ⟨x, hx⟩] at hmem
    exact hmem
  obtain ⟨r, c, O, hO_open, hO_sub, hO_cov, hO_ord⟩ :=
    exists_finite_open_subcover_order_le_of_isCompact hK hd hUx_open hUx_cov
  let Ucov : Option (Fin r) → Set X := Option.elim' Kᶜ O
  have hUcov_open : ∀ a, IsOpen (Ucov a) :=
    Option.rec hK.isClosed.isOpen_compl hO_open
  have hUcov_cov : (univ : Set X) ⊆ ⋃ a, Ucov a := fun x _ ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hO_cov hx)
      exact mem_iUnion.mpr ⟨some j, hj⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
  obtain ⟨η, hη_sub⟩ :=
    PartitionOfUnity.exists_isSubordinate isClosed_univ Ucov hUcov_open hUcov_cov
  let ηFin : Fin r → X → ℝ := fun j x ↦ η (some j) x
  let y : Fin r → Y := fun j ↦ T (c j).1
  let F : K → Y := fun x ↦ ∑ j : Fin r, ηFin j x.1 • y j
  let E : Submodule ℝ Y := Submodule.span ℝ (Set.range y)
  have hη_cont : ∀ j, ContinuousOn (ηFin j) K := fun j ↦ (η (some j)).continuous.continuousOn
  have hη_Icc : ∀ j, ∀ x ∈ K, ηFin j x ∈ Icc (0 : ℝ) 1 :=
    fun j x _ ↦ ⟨η.nonneg (some j) x, η.le_one (some j) x⟩
  obtain ⟨ηHat, hηHat_eq, _, hηHat_uc, hηHat_span⟩ :=
    exists_uniformContinuousAddGroup_sum_smul_of_continuousOn hK hη_cont hη_Icc y
  let Fhat : X → E := fun x ↦ ⟨∑ j : Fin r, ηHat j x • y j, hηHat_span x⟩
  refine ⟨E, F, Fhat, FiniteDimensional.span_of_finite ℝ (Set.finite_range y), ?_, ?_, ?_,
    hηHat_uc.codRestrict hηHat_span, ?_⟩
  · have hF_eq : F = ∑ j : Fin r, fun x : K ↦ ηFin j x.1 • y j :=
      funext fun x ↦ by simp [F]
    rw [hF_eq]
    refine Finset.sum_induction (p := fun g : K → Y ↦ Continuous g)
      _ (fun _ _ ha hb ↦ ha.add hb) continuous_const fun j _ ↦ ?_
    exact ((η (some j)).continuous.comp continuous_subtype_val).smul continuous_const
  · exact fun x ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro x
    have hnone : η none x.1 = 0 := by
      by_contra hne
      have hxsupp : x.1 ∈ tsupport (η none) := subset_closure (Function.mem_support.mpr hne)
      exact hη_sub none hxsupp x.2
    have hsum_one : ∑ j : Fin r, ηFin j x.1 = 1 := by
      have htot := η.sum_eq_one (mem_univ x.1)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_option, hnone, zero_add] at htot
      exact htot
    have hdiff : T x.1 - F x = ∑ j : Fin r, ηFin j x.1 • (T x.1 - y j) := by
      calc T x.1 - F x
          = (1 : ℝ) • T x.1 - ∑ j : Fin r, ηFin j x.1 • y j := by rw [one_smul]
        _ = (∑ j : Fin r, ηFin j x.1) • T x.1 - ∑ j : Fin r, ηFin j x.1 • y j := by
          rw [hsum_one]
        _ = ∑ j : Fin r, (ηFin j x.1 • T x.1 - ηFin j x.1 • y j) := by
          rw [Finset.sum_smul, Finset.sum_sub_distrib]
        _ = ∑ j : Fin r, ηFin j x.1 • (T x.1 - y j) :=
          Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    let I : Finset (Fin r) := Finset.univ.filter (fun j ↦ ηFin j x.1 ≠ 0)
    have hI_sum : (∑ j : Fin r, ηFin j x.1 • (T x.1 - y j)) =
        ∑ j ∈ I, ηFin j x.1 • (T x.1 - y j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ I) fun j _ hjI ↦ ?_
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjI
      rw [hjI, zero_smul]
    have hI_card : I.card ≤ d + 1 := by
      have hsub : (I : Set (Fin r)) ⊆ {j : Fin r | x.1 ∈ O j} := by
        intro j hjI
        have hjne : η (some j) x.1 ≠ 0 := by
          simpa only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hjI
        exact hη_sub (some j) (subset_closure (Function.mem_support.mpr hjne))
      rw [← Set.ncard_coe_finset I]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hO_ord x.1 x.2)
    have hI_mem : ∀ j ∈ I, T x.1 - y j ∈ W := by
      intro j hjI
      have hjne : η (some j) x.1 ≠ 0 := by
        simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hjI
      have hxO : x.1 ∈ O j := hη_sub (some j) (subset_closure (Function.mem_support.mpr hjne))
      have hxUx : x ∈ (Subtype.val : K → X) ⁻¹' Ux (c j) := hO_sub j hxO
      rwa [hUx_pre (c j)] at hxUx
    rw [hdiff, hI_sum]
    exact hWsub (sum_smul_mem_iteratedAddSet hW0 hWbal hI_card
      (fun j _ ↦ hη_Icc j x.1 x.2) hI_mem)
  · intro x
    simp only [Fhat, F]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hηHat_eq j x.2]

/-- Global continuous specialization of `nonlocal_T_approx_of_continuousOn`. -/
theorem nonlocal_T_approx
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y]
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (E : Submodule ℝ Y) (F : K → Y) (Fhat : X → E),
      FiniteDimensional ℝ E ∧
      Continuous F ∧
      (∀ x : K, F x ∈ E) ∧
      (∀ x : K, T x.1 - F x ∈ U) ∧
      UniformContinuousAddGroup Fhat ∧
      ∀ x : K, (Fhat x.1 : Y) = F x :=
  nonlocal_T_approx_of_continuousOn hT.continuousOn hK hdim hU

/-- Streamlined finite-dimensional uniformly continuous approximation on compact sets of finite
Lebesgue covering dimension: returns `(E, Fhat)` with `Fhat : X → E` `UniformContinuousAddGroup`
and `T x - (Fhat x : Y) ∈ U` for all `x ∈ K`. -/
theorem exists_uniformContinuousAddGroup_finiteDimensional_approx_of_isCompact
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y]
    {T : X → Y} {K : Set X} (hT : ContinuousOn T K) (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (E : Submodule ℝ Y) (Fhat : X → E),
      FiniteDimensional ℝ E ∧
      UniformContinuousAddGroup Fhat ∧
      ∀ x ∈ K, T x - (Fhat x : Y) ∈ U := by
  obtain ⟨E, F, Fhat, hE, -, -, hTF, hFhat_uc, hFhat_eq⟩ :=
    nonlocal_T_approx_of_continuousOn hT hK hdim hU
  refine ⟨E, Fhat, hE, hFhat_uc, fun x hx ↦ ?_⟩
  rw [hFhat_eq ⟨x, hx⟩]
  exact hTF ⟨x, hx⟩

/-! ### 3. Universal Approximation in Non-Locally Convex TVSs -/

private lemma nonLocallyConvex_twoStage_reduction
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y]
    {T : X → Y} {K : Set X} (hT : ContinuousOn T K) (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (V : Set Y) (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y)
      (P_X : C(X, E_n)) (Ttilde : X → E_m),
      V ∈ 𝓝 (0 : Y) ∧ V + V + V ⊆ U ∧
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      Continuous Ttilde ∧
      (∀ x ∈ K, T x - (Ttilde x : Y) ∈ V) ∧
      ∀ x ∈ K, (Ttilde x : Y) - (Ttilde (P_X x : X) : Y) ∈ V := by
  obtain ⟨V, hV0, hVo, _, hVVV⟩ := exists_open_balanced_nhds_zero_add_add_add_subset hU
  have hV : V ∈ 𝓝 (0 : Y) := hVo.mem_nhds hV0
  obtain ⟨E_m, Ttilde, hEm, hTtilde_uc, hTtilde_approx⟩ :=
    exists_uniformContinuousAddGroup_finiteDimensional_approx_of_isCompact hT hK hdim hV
  have hV_Em : (Subtype.val : E_m → Y) ⁻¹' V ∈ 𝓝 (0 : E_m) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨V', hV', hTtilde_mod⟩ := (uniformContinuousAddGroup_iff_nhds_zero.mp hTtilde_uc) _ hV_Em
  obtain ⟨E_n, P_X_hat, hEn, hPX_uc, hPX_approx⟩ :=
    exists_uniformContinuousAddGroup_finiteDimensional_approx_of_isCompact
      continuousOn_id hK hdim hV'
  let P_X : C(X, E_n) := ⟨P_X_hat, hPX_uc.continuous⟩
  refine ⟨V, Module.finrank ℝ E_n, Module.finrank ℝ E_m, E_n, E_m, P_X, Ttilde, hV, hVVV,
    hEn, hEm, rfl, rfl, hTtilde_uc.continuous, hTtilde_approx, fun x hx ↦ ?_⟩
  exact hTtilde_mod x (P_X x : X) (hPX_approx x hx)

private lemma add_three_mem_of_sub {Y : Type*} [AddCommGroup Y] {V U : Set Y}
    (hVVV : V + V + V ⊆ U) {a b c d : Y}
    (hab : a - b ∈ V) (hbc : b - c ∈ V) (hcd : c - d ∈ V) : a - d ∈ U := by
  have heq : a - d = (a - b) + (b - c) + (c - d) := by abel
  rw [heq]
  exact hVVV (Set.add_mem_add (Set.add_mem_add hab hbc) hcd)

/-- Universal approximation for `ContinuousOn T K` on compact subsets `K` of finite Lebesgue
covering dimension from a paracompact Hausdorff real TVS `X` into a general (possibly non-locally
convex, non-Hausdorff) real TVS `Y`, using two-layer (`hiddenDepth = 0`) feed-forward networks with
any continuous bounded non-constant activation `σ`. -/
theorem universal_approximation_nonLocallyConvex_of_continuousOn
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y]
    {T : X → Y} {K : Set X} (hT : ContinuousOn T K) (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ P_X : C(X, E_n),
        ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
          (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
          ∃ f : FeedForwardNet σ n m,
            f.hiddenDepth = 0 ∧
            Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
            ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨V, n, m, E_n, E_m, P_X, Ttilde, hV, hVVV, hEn, hEm, hn, hm, hTtilde_cont,
    hTtilde_approx, hTtilde_PX⟩ := nonLocallyConvex_twoStage_reduction hT hK hdim hU
  refine ⟨n, m, E_n, E_m, hEn, hEm, hn, hm, P_X, fun φ_n φ_m ↦ ?_⟩
  let K₁ : Set E_n := P_X '' K
  have hK₁ : IsCompact K₁ := hK.image P_X.continuous
  let G : K₁ → E_m := fun z ↦ Ttilde z.1
  have hG : Continuous G := hTtilde_cont.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨f, hf_depth, hf_approx⟩ :=
    exists_feedForwardNet_sub_symm_mem_of_isCompact φ_n φ_m hK₁ hG hV hσ hbdd hnc
  refine ⟨f, hf_depth, f.continuous_symm_comp φ_n φ_m P_X.continuous hσ, fun x hx ↦ ?_⟩
  exact add_three_mem_of_sub hVVV (hTtilde_approx x hx) (hTtilde_PX x hx)
    (hf_approx ⟨P_X x, x, hx, rfl⟩)

/-- Universal approximation of globally continuous maps `T : X → Y` on compact subsets `K ⊆ X` of
finite Lebesgue covering dimension from a paracompact Hausdorff real TVS `X` into a general
(possibly non-locally convex, non-Hausdorff) real TVS `Y`. -/
theorem universal_approximation_nonLocallyConvex
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y]
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ P_X : C(X, E_n),
        ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
          (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
          ∃ f : FeedForwardNet σ n m,
            f.hiddenDepth = 0 ∧
            Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
            ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_nonLocallyConvex_of_continuousOn
    hT.continuousOn hK hdim hU hσ hbdd hnc

/-- Existential linear-homeomorphism formulation of `universal_approximation_nonLocallyConvex`,
explicitly exhibiting `φ_n`, `φ_m`, `P_X`, and `f`. -/
theorem universal_approximation_nonLocallyConvex_exists
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y] [T2Space Y]
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      ∃ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m))
        (P_X : C(X, E_n)) (f : FeedForwardNet σ n m),
        f.hiddenDepth = 0 ∧
        Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
        ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨n, m, E_n, E_m, hEn, hEm, hn, hm, P_X, h⟩ :=
    universal_approximation_nonLocallyConvex hT hK hdim hU hσ hbdd hnc
  obtain ⟨φ_n⟩ := (nonempty_continuousLinearEquiv_euclideanSpace_iff E_n n).mpr hn
  obtain ⟨φ_m⟩ := (nonempty_continuousLinearEquiv_euclideanSpace_iff E_m m).mpr hm
  obtain ⟨f, hf_depth, hf_cont, hf_approx⟩ := h φ_n φ_m
  exact ⟨n, m, E_n, E_m, hEn, hEm, φ_n, φ_m, P_X, f, hf_depth, hf_cont, hf_approx⟩

/-- Unconditional `Real.tanh` specialization of `universal_approximation_nonLocallyConvex` with
zero activation hypotheses. -/
theorem universal_approximation_nonLocallyConvex_tanh
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y]
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ P_X : C(X, E_n),
        ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
          (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
          ∃ f : FeedForwardNet Real.tanh n m,
            f.hiddenDepth = 0 ∧
            Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
            ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U :=
  universal_approximation_nonLocallyConvex hT hK hdim hU Real.continuous_tanh
    ⟨1, fun t ↦ abs_le.mpr ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩⟩
    ⟨0, 1, Real.tanh_strictMono.injective.ne zero_ne_one⟩

/-- Unconditional `Real.relu` specialization of `universal_approximation_nonLocallyConvex` with
zero activation hypotheses. -/
theorem universal_approximation_nonLocallyConvex_relu
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [Module ℝ Y] [ContinuousSMul ℝ Y]
    {T : X → Y} (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    (hdim : HasFiniteCoveringDim K) {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) :
    ∃ (n m : ℕ) (E_n : Submodule ℝ X) (E_m : Submodule ℝ Y),
      FiniteDimensional ℝ E_n ∧ FiniteDimensional ℝ E_m ∧
      Module.finrank ℝ E_n = n ∧ Module.finrank ℝ E_m = m ∧
      ∃ P_X : C(X, E_n),
        ∀ (φ_n : E_n ≃L[ℝ] EuclideanSpace ℝ (Fin n))
          (φ_m : E_m ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
          ∃ f : FeedForwardNet Real.relu n m,
            Continuous (fun x : X ↦ (φ_m.symm (f (φ_n (P_X x))) : Y)) ∧
            ∀ x ∈ K, T x - (φ_m.symm (f (φ_n (P_X x))) : Y) ∈ U := by
  obtain ⟨V, n, m, E_n, E_m, P_X, Ttilde, hV, hVVV, hEn, hEm, hn, hm, hTtilde_cont,
    hTtilde_approx, hTtilde_PX⟩ :=
    nonLocallyConvex_twoStage_reduction hT.continuousOn hK hdim hU
  refine ⟨n, m, E_n, E_m, hEn, hEm, hn, hm, P_X, fun φ_n φ_m ↦ ?_⟩
  let K₁ : Set E_n := P_X '' K
  have hK₁ : IsCompact K₁ := hK.image P_X.continuous
  let G : K₁ → E_m := fun z ↦ Ttilde z.1
  have hG : Continuous G := hTtilde_cont.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨f, hf_approx⟩ :=
    exists_feedForwardNet_relu_sub_symm_mem_of_isCompact φ_n φ_m hK₁ hG hV
  refine ⟨f, f.continuous_symm_comp φ_n φ_m P_X.continuous Real.continuous_relu, fun x hx ↦ ?_⟩
  exact add_three_mem_of_sub hVVV (hTtilde_approx x hx) (hTtilde_PX x hx)
    (hf_approx ⟨P_X x, x, hx, rfl⟩)

end Papers.arxiv_2609_07942
