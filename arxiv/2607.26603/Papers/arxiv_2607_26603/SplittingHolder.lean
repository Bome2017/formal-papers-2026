module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.AdaptedNorm

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Basewise Hölder Regularity of Hyperbolic Splitting Projections

This module proves that for a hyperbolic vector bundle automorphism `A` covering a bi-Lipschitz
homeomorphism `f` over a compact metric base `X` whose linear action is basewise `β`-Hölder in a
finite cover of linear trivializations, the invariant hyperbolic splitting projections `P_x` and
`Q_x = id - P_x` are automatically basewise `γ`-Hölder for an explicit exponent `0 < γ ≤ β`
(`γ < 1`). It also establishes global chart norm bounds across the full base sets of a finite
linear trivializing cover when `A` satisfies the basewise Hölder condition.

All declarations live in `namespace Papers.arxiv_2607_26603` and rely only on standard Lean
axioms.

## Main declarations

- `exists_uniform_opBound_on_bundle`: proves a uniform fiberwise operator norm bound for any
  continuous linear bundle map over a compact metric base.
- `exists_chart_norm_bounds_on_baseSet`: upgrades compact-subcover trivialization norm bounds to
  the full base sets of a finite linear trivializing cover using basewise Hölder regularity of `A`.
- `exists_baseHolder_splittingProj`: derives `IsBaseHolderAuto id P e M_P γ` and
  `IsBaseHolderAuto id (fun x ↦ id - P x) e M_P γ` (`0 < M_P`, `0 < γ ≤ β`, `γ < 1`) from
  hyperbolicity, bi-Lipschitzness of `f`, and basewise `β`-Hölder regularity of `A`.

## Source correspondence

- Section 1, Theorem 2 (`thm2`, `arXiv:2607.26603`, lines 240–260): basewise Hölder assumptions
  `(1.7)`–`(1.8)` without assuming Hölder regularity of the splitting projections `P_x` a priori.
- Section 3, Lemma 3.2 (`lm-Holder-along.base`, `arXiv:2607.26603`, lines 656–726): uses basewise
  Hölder regularity of the hyperbolic splitting projections along the base.

## Formalization Notes

- None. This module supplies the implicit regularity step showing that the hyperbolic splitting
  projections inherit basewise Hölder regularity from `(1.7)` and bi-Lipschitzness of `f`.
-/

public section

open Bundle Function Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2607_26603

section AlgebraicIterates

variable {X : Type*} {E : X → Type*} [TopologicalSpace X]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]

private lemma homeo_symm_iter_apply_iter (f : X ≃ₜ X) :
    ∀ (k : ℕ) (x : X), (f.symm^[k]) ((f^[k]) x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply' f k x, Function.iterate_succ_apply f.symm k,
      f.symm_apply_apply, homeo_symm_iter_apply_iter f k x]

private lemma homeo_iter_apply_symm_iter (f : X ≃ₜ X) :
    ∀ (k : ℕ) (x : X), (f^[k]) ((f.symm^[k]) x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply' f.symm k x, Function.iterate_succ_apply f k,
      f.apply_symm_apply, homeo_iter_apply_symm_iter f k x]

private lemma bundleFiberTransport_A (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    {a b : X} (h : a = b) (v : E a) :
    A b (bundleFiberTransport E h v) = bundleFiberTransport E (congrArg f h) (A a v) := by
  subst h; rfl

private lemma bundleFiberTransport_invStep (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    {a b : X} (h : a = b) (v : E a) :
    bundleInvStep f A b (bundleFiberTransport E h v) =
      bundleFiberTransport E (congrArg f.symm h) (bundleInvStep f A a v) := by
  subst h; rfl

private lemma bundleFiberTransport_fwdIter (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (k : ℕ) {a b : X} (h : a = b) (v : E a) :
    bundleFwdIter f A k b (bundleFiberTransport E h v) =
      bundleFiberTransport E (congrArg (f^[k]) h) (bundleFwdIter f A k a v) := by
  subst h; rfl

private lemma bundleFiberTransport_bwdIter (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x))
    (k : ℕ) {a b : X} (h : a = b) (v : E a) :
    bundleBwdIter f A k b (bundleFiberTransport E h v) =
      bundleFiberTransport E (congrArg (f.symm^[k]) h) (bundleBwdIter f A k a v) := by
  subst h; rfl

private lemma bundleFwdIter_succ_right (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) :
    ∀ (k : ℕ) (x : X) (v : E x),
      bundleFwdIter f A (k + 1) x v =
        bundleFiberTransport E (Function.iterate_succ_apply' f k x).symm
          (A ((f^[k]) x) (bundleFwdIter f A k x v))
  | 0, _, _ => rfl
  | k + 1, x, v => by
    rw [bundleFwdIter_succ, bundleFwdIter_succ_right f A k (f x) (A x v)]
    rfl

private lemma bundleBwdIter_succ_right (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) :
    ∀ (k : ℕ) (x : X) (v : E x),
      bundleBwdIter f A (k + 1) x v =
        bundleFiberTransport E (Function.iterate_succ_apply' f.symm k x).symm
          (bundleInvStep f A ((f.symm^[k]) x) (bundleBwdIter f A k x v))
  | 0, _, _ => rfl
  | k + 1, x, v => by
    rw [bundleBwdIter_succ, bundleBwdIter_succ_right f A k (f.symm x) (bundleInvStep f A x v)]
    rfl

private lemma bundleBwdIter_comp_fwdIter (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) :
    ∀ (k : ℕ) (x : X) (v : E x),
      bundleBwdIter f A k ((f^[k]) x) (bundleFwdIter f A k x v) =
        bundleFiberTransport E (homeo_symm_iter_apply_iter f k x).symm v
  | 0, _, _ => rfl
  | k + 1, x, v => by
    rw [bundleBwdIter_succ, bundleFwdIter_succ_right, bundleFiberTransport_invStep,
      bundleInvStep_apply_A, bundleFiberTransport_trans, bundleFiberTransport_bwdIter,
      bundleBwdIter_comp_fwdIter f A k x v, bundleFiberTransport_trans]
    rfl

private lemma bundleFwdIter_comp_bwdIter (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) :
    ∀ (k : ℕ) (x : X) (v : E x),
      bundleFwdIter f A k ((f.symm^[k]) x) (bundleBwdIter f A k x v) =
        bundleFiberTransport E (homeo_iter_apply_symm_iter f k x).symm v
  | 0, _, _ => rfl
  | k + 1, x, v => by
    rw [bundleFwdIter_succ, bundleBwdIter_succ_right, bundleFiberTransport_A,
      A_apply_bundleInvStep, bundleFiberTransport_trans, bundleFiberTransport_fwdIter,
      bundleFwdIter_comp_bwdIter f A k x v, bundleFiberTransport_trans]
    rfl

private lemma continuousLinearMapAt_bundleFiberTransport {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {a b : X} (h : a = b) (v : E a) :
    e.continuousLinearMapAt ℝ b (bundleFiberTransport E h v) = e.continuousLinearMapAt ℝ a v := by
  subst h; rfl

private lemma comp_sub_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T₁ T₂ S₁ S₂ : F →L[ℝ] F) :
    ‖T₁.comp S₁ - T₂.comp S₂‖ ≤ ‖T₁ - T₂‖ * ‖S₁‖ + ‖T₂‖ * ‖S₁ - S₂‖ := by
  have hsplit : T₁.comp S₁ - T₂.comp S₂ = (T₁ - T₂).comp S₁ + T₂.comp (S₁ - S₂) := by
    ext v; simp
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))

private lemma bundleFwdIter_commute_sub {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {P : ∀ x : X, E x →L[ℝ] E x}
    (hcomm : ∀ x : X, (A x).toContinuousLinearMap.comp (P x) =
      (P (f x)).comp (A x).toContinuousLinearMap) (n : ℕ) (x : X) (v : E x) :
    bundleFwdIter f A n x (v - P x v) =
      bundleFwdIter f A n x v - P ((f^[n]) x) (bundleFwdIter f A n x v) := by
  rw [map_sub, bundleFwdIter_commute f A hcomm]

end AlgebraicIterates

section CoverAndCompactBounds

variable {X F : Type*} {E : X → Type*}

private lemma dist_iterate_le [PseudoMetricSpace X] {g : X → X} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y : X, dist (g x) (g y) ≤ L * dist x y) (k : ℕ) (x y : X) :
    dist ((g^[k]) x) ((g^[k]) y) ≤ L ^ k * dist x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc dist (g ((g^[k]) x)) (g ((g^[k]) y))
        ≤ L * dist ((g^[k]) x) ((g^[k]) y) := hg _ _
      _ ≤ L * (L ^ k * dist x y) := mul_le_mul_of_nonneg_left ih hL
      _ = L * L ^ k * dist x y := (mul_assoc _ _ _).symm

private lemma exists_lebesgue_compact_subcover
    [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [TopologicalSpace (TotalSpace F E)]
    {ι : Type*} (e : ι → Trivialization F (π F E))
    (hcover : (⋃ i : ι, (e i).baseSet) = Set.univ) :
    ∃ (r₀ : ℝ) (K : ι → Set X), 0 < r₀ ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).baseSet) ∧
      (∀ x : X, ∃ i : ι, Metric.closedBall x r₀ ⊆ K i) := by
  have hcov : Set.univ ⊆ ⋃ i : ι, (e i).baseSet := by rw [hcover]
  obtain ⟨r₁, hr₁, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i ↦ (e i).open_baseSet) hcov
  let r₀ : ℝ := r₁ / 4
  have hr₀ : 0 < r₀ := by positivity
  let K : ι → Set X := fun i ↦ {x : X | Metric.ball x (r₁ / 2) ⊆ (e i).baseSet}
  have hK_closed : ∀ i, IsClosed (K i) := by
    intro i
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    simp only [K, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_subset] at hx
    obtain ⟨y, hy_ball, hy_not⟩ := hx
    rw [Metric.mem_ball] at hy_ball
    refine ⟨r₁ / 2 - dist y x, sub_pos.mpr hy_ball, fun z hz ↦ ?_⟩
    simp only [K, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_subset]
    refine ⟨y, ?_, hy_not⟩
    rw [Metric.mem_ball] at hz ⊢
    have htri : dist y z ≤ dist y x + dist z x := by
      simpa only [dist_comm x z] using dist_triangle y x z
    linarith
  refine ⟨r₀, K, hr₀, fun i ↦ ⟨(hK_closed i).isCompact, fun x hx ↦ ?_⟩, fun x ↦ ?_⟩
  · exact hx (Metric.mem_ball_self (by positivity))
  · obtain ⟨i, hi⟩ := hleb x (Set.mem_univ x)
    refine ⟨i, fun y hy z hz ↦ hi ?_⟩
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball] at hz ⊢
    have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
    dsimp only [r₀] at hy
    linarith

/-- Every continuous linear bundle map covering a base map over a compact metric space has a
uniform fiberwise operator norm bound with respect to the Riemannian fiber norm. -/
theorem exists_uniform_opBound_on_bundle
    [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    (g : X → X) (T : ∀ x : X, E x →L[ℝ] E (g x))
    (hT : IsContinuousBundleMap F E g (fun x v ↦ T x v)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x : X) (v : E x), ‖T x v‖ ≤ M * ‖v‖ := by
  let nrm₀ := riemannianBundleNorm E
  have hnrm₀ : IsContinuousBundleNorm F E nrm₀ := isContinuousBundleNorm_riemannian
  let nrmT : ∀ x : X, E x → ℝ := fun x v ↦ ‖v‖ + ‖T x v‖
  have hnrmT_norm : IsBundleNorm nrmT := by
    rw [isBundleNorm_iff]
    refine ⟨fun _ _ ↦ by positivity, fun _ v hv ↦ ?_, fun _ c v ↦ ?_, fun _ u v ↦ ?_⟩
    · exact norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (T _ v)]) (norm_nonneg v))
    · simp only [nrmT, map_smul, norm_smul, Real.norm_eq_abs, mul_add]
    · simp only [nrmT, map_add]; linarith [norm_add_le u v, norm_add_le (T _ u) (T _ v)]
  have hnrmT_cont : IsContinuousBundleNorm F E nrmT := by
    rw [isContinuousBundleNorm_iff]
    exact ⟨hnrmT_norm, (isContinuousBundleNorm_iff.mp hnrm₀).2.add
      ((isContinuousBundleNorm_iff.mp hnrm₀).2.comp ((isContinuousBundleMap_iff).mp hT))⟩
  obtain ⟨_, M, _, hM, hbd⟩ := hnrm₀.isUniformlyEquivBundleNorms hnrmT_cont
  refine ⟨M, hM, fun x v ↦ ?_⟩
  have hv := (hbd x v).2
  dsimp only [nrmT, nrm₀] at hv
  rw [riemannianBundleNorm_apply] at hv
  linarith [norm_nonneg v]

private lemma exists_chart_norm_bounds_from_cover
    [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {ι : Type*} [Finite ι] (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).baseSet) :
    ∃ C_e : ℝ, 1 ≤ C_e ∧
      (∀ i, ∀ x ∈ K i, ∀ v : F, ‖(e i).symmL ℝ x v‖ ≤ C_e * ‖v‖) ∧
      (∀ i, ∀ x ∈ K i, ∀ w : E x, ‖(e i).continuousLinearMapAt ℝ x w‖ ≤ C_e * ‖w‖) := by
  obtain ⟨c₁, c₂, hc₁, _, hbd⟩ :=
    exists_bundleTrivCover_norm_bounds isContinuousBundleNorm_riemannian e K hK
  let C_e : ℝ := max 1 (max c₂ c₁⁻¹)
  have hCe1 : 1 ≤ C_e := le_max_left _ _
  have hc2_le : c₂ ≤ C_e := (le_max_left _ _).trans (le_max_right _ _)
  have hc1inv_le : c₁⁻¹ ≤ C_e := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C_e, hCe1, fun i x hx v ↦ ?_, fun i x hx w ↦ ?_⟩
  · simpa only [riemannianBundleNorm_apply] using
      ((hbd i x hx v).2).trans (mul_le_mul_of_nonneg_right hc2_le (norm_nonneg v))
  · let u : F := (e i).continuousLinearMapAt ℝ x w
    have hu : (e i).symmL ℝ x u = w := (e i).symmL_continuousLinearMapAt (R := ℝ) ((hK i).2 hx) w
    have h1 := (hbd i x hx u).1
    rw [riemannianBundleNorm_apply, hu] at h1
    exact ((le_inv_mul_iff₀ hc₁).mpr h1).trans
      (mul_le_mul_of_nonneg_right hc1inv_le (norm_nonneg w))

private lemma chart_invStep_holder_on_compacts
    [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {ℓf Lf M_A β C_e C_inv : ℝ}
    (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hCe : 0 ≤ C_e) (hCinv : 0 ≤ C_inv)
    {K : ι → Set X} (hK : ∀ k, K k ⊆ (e k).baseSet)
    (hSymm : ∀ k, ∀ y ∈ K k, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_e * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ K k, ∀ w : E y, ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_e * ‖w‖)
    (hInvBd : ∀ (y : X) (w : E y), ‖bundleInvStep f A y w‖ ≤ C_inv * ‖w‖)
    {i j : ι} {x x' : X}
    (hx : x ∈ K i) (hx' : x' ∈ K i) (hfx : f.symm x ∈ K j) (hfx' : f.symm x' ∈ K j) :
    ‖((e j).continuousLinearMapAt ℝ (f.symm x)).comp
        ((bundleInvStep f A x).toContinuousLinearMap.comp ((e i).symmL ℝ x)) -
      ((e j).continuousLinearMapAt ℝ (f.symm x')).comp
        ((bundleInvStep f A x').toContinuousLinearMap.comp ((e i).symmL ℝ x'))‖ ≤
      (C_e ^ 2 * C_inv) ^ 2 * M_A * ℓf ^ β * dist x x' ^ β := by
  let B : X → (F →L[ℝ] F) := fun y ↦
    ((e j).continuousLinearMapAt ℝ (f.symm y)).comp
      ((bundleInvStep f A y).toContinuousLinearMap.comp ((e i).symmL ℝ y))
  let T : X → (F →L[ℝ] F) := fun y ↦
    ((e i).continuousLinearMapAt ℝ (f (f.symm y))).comp
      ((A (f.symm y)).toContinuousLinearMap.comp ((e j).symmL ℝ (f.symm y)))
  have hTB : ∀ y : X, y ∈ (e i).baseSet → f.symm y ∈ (e j).baseSet →
      (T y).comp (B y) = ContinuousLinearMap.id ℝ F := by
    intro y hy hfy; ext v
    simp only [T, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [(e j).symmL_continuousLinearMapAt (R := ℝ) hfy, A_apply_bundleInvStep,
      continuousLinearMapAt_bundleFiberTransport, (e i).continuousLinearMapAt_symmL (R := ℝ) hy]
  have hBT : ∀ y : X, y ∈ (e i).baseSet → f.symm y ∈ (e j).baseSet →
      (B y).comp (T y) = ContinuousLinearMap.id ℝ F := by
    intro y hy hfy; ext v
    simp only [T, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    have hstep1 : (e i).symmL ℝ y ((e i).continuousLinearMapAt ℝ (f (f.symm y))
        (A (f.symm y) ((e j).symmL ℝ (f.symm y) v))) =
        bundleFiberTransport E (f.apply_symm_apply y)
          (A (f.symm y) ((e j).symmL ℝ (f.symm y) v)) := by
      rw [← continuousLinearMapAt_bundleFiberTransport (e i) (f.apply_symm_apply y),
        (e i).symmL_continuousLinearMapAt (R := ℝ) hy]
    rw [hstep1]
    have hinv : bundleInvStep f A y
        (bundleFiberTransport E (f.apply_symm_apply y)
          (A (f.symm y) ((e j).symmL ℝ (f.symm y) v))) = (e j).symmL ℝ (f.symm y) v := by
      apply (A (f.symm y)).injective
      rw [A_apply_bundleInvStep, bundleFiberTransport_trans]; rfl
    rw [hinv, (e j).continuousLinearMapAt_symmL (R := ℝ) hfy]
  have hdiff : B x - B x' = (B x).comp ((T x' - T x).comp (B x')) := by
    have h1 : (B x).comp ((T x' - T x).comp (B x')) =
        (B x).comp ((T x').comp (B x')) - ((B x).comp (T x)).comp (B x') := by ext v; simp
    rw [h1, hTB x' (hK i hx') (hK j hfx'), hBT x (hK i hx) (hK j hfx),
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hBbd : ∀ y : X, y ∈ K i → f.symm y ∈ K j → ‖B y‖ ≤ C_e ^ 2 * C_inv := by
    intro y hy hfy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    calc ‖(e j).continuousLinearMapAt ℝ (f.symm y) (bundleInvStep f A y ((e i).symmL ℝ y v))‖
        ≤ C_e * ‖bundleInvStep f A y ((e i).symmL ℝ y v)‖ := hCLM j _ hfy _
      _ ≤ C_e * (C_inv * ‖(e i).symmL ℝ y v‖) := mul_le_mul_of_nonneg_left (hInvBd _ _) hCe
      _ ≤ C_e * (C_inv * (C_e * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSymm i y hy v) hCinv) hCe
      _ = C_e ^ 2 * C_inv * ‖v‖ := by ring
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, hβ0, _, hA_hold⟩
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨hℓf, _, _, hfsymm⟩
  have hTdiff : ‖T x' - T x‖ ≤ M_A * ℓf ^ β * dist x x' ^ β := by
    have h1 := hA_hold j i (f.symm x') (f.symm x) (hK j hfx') (hK j hfx)
      (by simpa [f.apply_symm_apply] using hK i hx')
      (by simpa [f.apply_symm_apply] using hK i hx)
    have hdist : dist (f.symm x') (f.symm x) ≤ ℓf * dist x x' := by
      rw [dist_comm x x']; exact hfsymm x' x
    have hrpow : dist (f.symm x') (f.symm x) ^ β ≤ ℓf ^ β * dist x x' ^ β := by
      calc dist (f.symm x') (f.symm x) ^ β
          ≤ (ℓf * dist x x') ^ β := Real.rpow_le_rpow dist_nonneg hdist hβ0.le
        _ = ℓf ^ β * dist x x' ^ β := Real.mul_rpow hℓf.le dist_nonneg
    calc ‖T x' - T x‖ ≤ M_A * dist (f.symm x') (f.symm x) ^ β := h1
      _ ≤ M_A * (ℓf ^ β * dist x x' ^ β) := mul_le_mul_of_nonneg_left hrpow hMA.le
      _ = M_A * ℓf ^ β * dist x x' ^ β := (mul_assoc _ _ _).symm
  change ‖B x - B x'‖ ≤ _
  rw [hdiff]
  have hBx := hBbd x hx hfx
  have hBx' := hBbd x' hx' hfx'
  calc ‖(B x).comp ((T x' - T x).comp (B x'))‖
      ≤ ‖B x‖ * ‖(T x' - T x).comp (B x')‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B x‖ * (‖T x' - T x‖ * ‖B x'‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (C_e ^ 2 * C_inv) * ((M_A * ℓf ^ β * dist x x' ^ β) * (C_e ^ 2 * C_inv)) :=
        mul_le_mul hBx (mul_le_mul hTdiff hBx' (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = (C_e ^ 2 * C_inv) ^ 2 * M_A * ℓf ^ β * dist x x' ^ β := by ring

end CoverAndCompactBounds

section CocycleTelescoping

variable {X F : Type*} {E : X → Type*}

private lemma chart_fwdIter_norm_le
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {K : ι → Set X} {C_e C_A : ℝ} (hCe : 0 ≤ C_e) (hCA : 0 ≤ C_A)
    (hSymm : ∀ k, ∀ y ∈ K k, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_e * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ K k, ∀ w : E y, ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_e * ‖w‖)
    (hABd : ∀ (y : X) (w : E y), ‖A y w‖ ≤ C_A * ‖w‖)
    (k : ℕ) {i₀ ik : ι} {y : X} (hy₀ : y ∈ K i₀) (hyk : (f^[k]) y ∈ K ik) :
    ‖((e ik).continuousLinearMapAt ℝ ((f^[k]) y)).comp
      ((bundleFwdIter f A k y).toContinuousLinearMap.comp ((e i₀).symmL ℝ y))‖ ≤
        C_e ^ 2 * C_A ^ k := by
  have hiter : ∀ (m : ℕ) (z : X) (w : E z), ‖bundleFwdIter f A m z w‖ ≤ C_A ^ m * ‖w‖ := by
    intro m; induction m with
    | zero => intro z w; rw [bundleFwdIter_zero, pow_zero, one_mul]; exact le_rfl
    | succ m ih =>
      intro z w; rw [bundleFwdIter_succ, pow_succ]
      calc ‖bundleFwdIter f A m (f z) (A z w)‖
          ≤ C_A ^ m * ‖A z w‖ := ih (f z) (A z w)
        _ ≤ C_A ^ m * (C_A * ‖w‖) := mul_le_mul_of_nonneg_left (hABd z w) (pow_nonneg hCA m)
        _ = C_A ^ m * C_A * ‖w‖ := (mul_assoc _ _ _).symm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  calc ‖(e ik).continuousLinearMapAt ℝ ((f^[k]) y) (bundleFwdIter f A k y ((e i₀).symmL ℝ y v))‖
      ≤ C_e * ‖bundleFwdIter f A k y ((e i₀).symmL ℝ y v)‖ := hCLM ik _ hyk _
    _ ≤ C_e * (C_A ^ k * ‖(e i₀).symmL ℝ y v‖) := mul_le_mul_of_nonneg_left (hiter k y _) hCe
    _ ≤ C_e * (C_A ^ k * (C_e * ‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hSymm i₀ y hy₀ v) (pow_nonneg hCA k)) hCe
    _ = C_e ^ 2 * C_A ^ k * ‖v‖ := by ring

private lemma bundleBwdIter_eq_fwdIter
    [TopologicalSpace X] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (f : X ≃ₜ X) (A : ∀ x : X, E x ≃L[ℝ] E (f x)) :
    ∀ (k : ℕ) (x : X), bundleBwdIter f A k x = bundleFwdIter f.symm (bundleInvStep f A) k x
  | 0, _ => rfl
  | k + 1, x => by
    ext v
    change bundleBwdIter f A k (f.symm x) (bundleInvStep f A x v) =
      bundleFwdIter f.symm (bundleInvStep f A) k (f.symm x) (bundleInvStep f A x v)
    rw [bundleBwdIter_eq_fwdIter f A k (f.symm x)]

private lemma chart_fwdIter_telescope
    [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {K : ι → Set X} (hK : ∀ k, K k ⊆ (e k).baseSet)
    {C_e C_A L_f M_A β : ℝ}
    (hCe : 1 ≤ C_e) (hCA : 1 ≤ C_A) (hLf : 1 ≤ L_f) (hMA : 0 < M_A) (hβ : 0 < β)
    (hSymm : ∀ k, ∀ y ∈ K k, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_e * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ K k, ∀ w : E y, ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_e * ‖w‖)
    (hABd : ∀ (y : X) (w : E y), ‖A y w‖ ≤ C_A * ‖w‖)
    (hfLip : ∀ x y : X, dist (f x) (f y) ≤ L_f * dist x y)
    (hAHold : ∀ (i j : ι) (x x' : X),
      x ∈ K i → x' ∈ K i → f x ∈ K j → f x' ∈ K j →
      ‖((e j).continuousLinearMapAt ℝ (f x)).comp
          ((A x).toContinuousLinearMap.comp ((e i).symmL ℝ x)) -
        ((e j).continuousLinearMapAt ℝ (f x')).comp
          ((A x').toContinuousLinearMap.comp ((e i).symmL ℝ x'))‖ ≤ M_A * dist x x' ^ β)
    (idx : ℕ → ι) {x x' : X} (k : ℕ)
    (hmem : ∀ m ≤ k, (f^[m]) x ∈ K (idx m) ∧ (f^[m]) x' ∈ K (idx m)) :
    ‖((e (idx k)).continuousLinearMapAt ℝ ((f^[k]) x)).comp
        ((bundleFwdIter f A k x).toContinuousLinearMap.comp ((e (idx 0)).symmL ℝ x)) -
      ((e (idx k)).continuousLinearMapAt ℝ ((f^[k]) x')).comp
        ((bundleFwdIter f A k x').toContinuousLinearMap.comp ((e (idx 0)).symmL ℝ x'))‖ ≤
      C_e ^ 2 * M_A * (C_e ^ 2 * C_A * L_f ^ β) ^ k * dist x x' ^ β * (k : ℝ) := by
  let R : ℝ := C_e ^ 2 * C_A * L_f ^ β
  have hLf_beta : 1 ≤ L_f ^ β := Real.one_le_rpow hLf hβ.le
  have hCe2 : 1 ≤ C_e ^ 2 := one_le_pow₀ hCe
  have hR1 : 1 ≤ R :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCe2 hCA) hLf_beta
  have hCe2CA_le_R : C_e ^ 2 * C_A ≤ R := by
    calc C_e ^ 2 * C_A = (C_e ^ 2 * C_A) * 1 := (mul_one _).symm
      _ ≤ (C_e ^ 2 * C_A) * L_f ^ β := mul_le_mul_of_nonneg_left hLf_beta (by positivity)
  induction k with
  | zero =>
    have hm0 := hmem 0 le_rfl
    have hx0 : x ∈ (e (idx 0)).baseSet := hK _ hm0.1
    have hx'0 : x' ∈ (e (idx 0)).baseSet := hK _ hm0.2
    have hzero : ((e (idx 0)).continuousLinearMapAt ℝ ((f^[0]) x)).comp
          ((bundleFwdIter f A 0 x).toContinuousLinearMap.comp ((e (idx 0)).symmL ℝ x)) -
        ((e (idx 0)).continuousLinearMapAt ℝ ((f^[0]) x')).comp
          ((bundleFwdIter f A 0 x').toContinuousLinearMap.comp ((e (idx 0)).symmL ℝ x')) = 0 := by
      ext v
      change (e (idx 0)).continuousLinearMapAt ℝ x ((e (idx 0)).symmL ℝ x v) -
        (e (idx 0)).continuousLinearMapAt ℝ x' ((e (idx 0)).symmL ℝ x' v) = 0
      rw [(e (idx 0)).continuousLinearMapAt_symmL (R := ℝ) hx0,
        (e (idx 0)).continuousLinearMapAt_symmL (R := ℝ) hx'0, sub_self]
    rw [hzero, norm_zero]; simp
  | succ k ih =>
    have hih := ih fun m hm ↦ hmem m (hm.trans (Nat.le_succ k))
    let S : X → (F →L[ℝ] F) := fun y ↦
      ((e (idx k)).continuousLinearMapAt ℝ ((f^[k]) y)).comp
        ((bundleFwdIter f A k y).toContinuousLinearMap.comp ((e (idx 0)).symmL ℝ y))
    let T : X → (F →L[ℝ] F) := fun y ↦
      ((e (idx (k + 1))).continuousLinearMapAt ℝ (f ((f^[k]) y))).comp
        ((A ((f^[k]) y)).toContinuousLinearMap.comp ((e (idx k)).symmL ℝ ((f^[k]) y)))
    have hcomp : ∀ y : X, (f^[k]) y ∈ (e (idx k)).baseSet →
        ((e (idx (k + 1))).continuousLinearMapAt ℝ ((f^[k + 1]) y)).comp
          ((bundleFwdIter f A (k + 1) y).toContinuousLinearMap.comp ((e (idx 0)).symmL ℝ y)) =
            (T y).comp (S y) := by
      intro y hyk; ext v
      simp only [T, S, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [(e (idx k)).symmL_continuousLinearMapAt (R := ℝ) hyk, bundleFwdIter_succ_right,
        continuousLinearMapAt_bundleFiberTransport]
    have hmk := hmem k (Nat.le_succ k)
    have hmk1 := hmem (k + 1) le_rfl
    rw [hcomp x (hK _ hmk.1), hcomp x' (hK _ hmk.2)]
    have hTdiff : ‖T x - T x'‖ ≤ M_A * (L_f ^ β) ^ k * dist x x' ^ β := by
      have h1 := hAHold (idx k) (idx (k + 1)) ((f^[k]) x) ((f^[k]) x') hmk.1 hmk.2
        (by simpa [Function.iterate_succ_apply'] using hmk1.1)
        (by simpa [Function.iterate_succ_apply'] using hmk1.2)
      have hdist := dist_iterate_le (by positivity : 0 ≤ L_f) hfLip k x x'
      have hrpow : dist ((f^[k]) x) ((f^[k]) x') ^ β ≤ (L_f ^ β) ^ k * dist x x' ^ β := by
        calc dist ((f^[k]) x) ((f^[k]) x') ^ β
            ≤ (L_f ^ k * dist x x') ^ β := Real.rpow_le_rpow dist_nonneg hdist hβ.le
          _ = (L_f ^ k) ^ β * dist x x' ^ β :=
              Real.mul_rpow (pow_nonneg (by positivity) k) dist_nonneg
          _ = (L_f ^ β) ^ k * dist x x' ^ β := by
              congr 1
              rw [← Real.rpow_natCast L_f k, ← Real.rpow_natCast (L_f ^ β) k,
                ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
      calc ‖T x - T x'‖ ≤ M_A * dist ((f^[k]) x) ((f^[k]) x') ^ β := h1
        _ ≤ M_A * ((L_f ^ β) ^ k * dist x x' ^ β) := mul_le_mul_of_nonneg_left hrpow hMA.le
        _ = M_A * (L_f ^ β) ^ k * dist x x' ^ β := (mul_assoc _ _ _).symm
    have hSx : ‖S x‖ ≤ C_e ^ 2 * C_A ^ k :=
      chart_fwdIter_norm_le e (by positivity) (by positivity) hSymm hCLM hABd k
        (hmem 0 (Nat.zero_le _)).1 hmk.1
    have hTx' : ‖T x'‖ ≤ C_e ^ 2 * C_A := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have hfkx' : f ((f^[k]) x') ∈ K (idx (k + 1)) := by
        simpa [Function.iterate_succ_apply'] using hmk1.2
      calc ‖(e (idx (k + 1))).continuousLinearMapAt ℝ (f ((f^[k]) x'))
              (A ((f^[k]) x') ((e (idx k)).symmL ℝ ((f^[k]) x') v))‖
          ≤ C_e * ‖A ((f^[k]) x') ((e (idx k)).symmL ℝ ((f^[k]) x') v)‖ :=
            hCLM (idx (k + 1)) _ hfkx' _
        _ ≤ C_e * (C_A * ‖(e (idx k)).symmL ℝ ((f^[k]) x') v‖) :=
            mul_le_mul_of_nonneg_left (hABd _ _) (by positivity)
        _ ≤ C_e * (C_A * (C_e * ‖v‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hSymm (idx k) _ hmk.2 v) (by positivity))
              (by positivity)
        _ = C_e ^ 2 * C_A * ‖v‖ := by ring
    have hterm1 : ‖T x - T x'‖ * ‖S x‖ ≤ C_e ^ 2 * M_A * R ^ (k + 1) * dist x x' ^ β := by
      have hpow : (L_f ^ β) ^ k * C_A ^ k ≤ R ^ (k + 1) := by
        rw [← mul_pow]
        have hbase : L_f ^ β * C_A ≤ R := by
          calc L_f ^ β * C_A = 1 * C_A * L_f ^ β := by ring
            _ ≤ C_e ^ 2 * C_A * L_f ^ β := by gcongr
        calc (L_f ^ β * C_A) ^ k ≤ R ^ k := pow_le_pow_left₀ (by positivity) hbase k
          _ ≤ R ^ (k + 1) := pow_le_pow_right₀ hR1 (Nat.le_succ k)
      calc ‖T x - T x'‖ * ‖S x‖
          ≤ (M_A * (L_f ^ β) ^ k * dist x x' ^ β) * (C_e ^ 2 * C_A ^ k) :=
            mul_le_mul hTdiff hSx (norm_nonneg _) (by positivity)
        _ = C_e ^ 2 * M_A * ((L_f ^ β) ^ k * C_A ^ k) * dist x x' ^ β := by ring
        _ ≤ C_e ^ 2 * M_A * R ^ (k + 1) * dist x x' ^ β := by gcongr
    have hterm2 : ‖T x'‖ * ‖S x - S x'‖ ≤
        C_e ^ 2 * M_A * R ^ (k + 1) * dist x x' ^ β * (k : ℝ) := by
      calc ‖T x'‖ * ‖S x - S x'‖
          ≤ (C_e ^ 2 * C_A) * (C_e ^ 2 * M_A * R ^ k * dist x x' ^ β * (k : ℝ)) :=
            mul_le_mul hTx' hih (norm_nonneg _) (by positivity)
        _ ≤ R * (C_e ^ 2 * M_A * R ^ k * dist x x' ^ β * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hCe2CA_le_R (by positivity)
        _ = C_e ^ 2 * M_A * R ^ (k + 1) * dist x x' ^ β * (k : ℝ) := by rw [pow_succ']; ring
    have htotal := (comp_sub_comp_le (T x) (T x') (S x) (S x')).trans (add_le_add hterm1 hterm2)
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]; linarith

end CocycleTelescoping

section SplittingEstimate

variable {X F : Type*} {E : X → Type*}

private lemma nat_cast_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith

private lemma hyperbolic_lower_bound_unstable
    [TopologicalSpace X] [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ}
    (hwith : IsHyperbolicBundleAutoWith F E f A P C lam) (k : ℕ) (x : X) (u : E x) :
    ‖u - P x u‖ ≤ C * lam ^ k * ‖bundleFwdIter f A k x (u - P x u)‖ := by
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with ⟨_, _, _, _, hP_idem, hcomm, _, _, hbwd⟩
  have hker : bundleFwdIter f A k x (u - P x u) ∈
      LinearMap.ker (P ((f^[k]) x) : E ((f^[k]) x) →ₗ[ℝ] E ((f^[k]) x)) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← bundleFwdIter_commute f A hcomm]
    have hPP : P x (P x u) = P x u := DFunLike.congr_fun (hP_idem x).eq u
    rw [map_sub, hPP, sub_self, map_zero]
  have hb := hbwd ((f^[k]) x) k (bundleFwdIter f A k x (u - P x u)) hker
  rwa [bundleBwdIter_comp_fwdIter, norm_bundleFiberTransport] at hb

private lemma hyperbolic_lower_bound_stable
    [TopologicalSpace X] [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ}
    (hwith : IsHyperbolicBundleAutoWith F E f A P C lam) (k : ℕ) (x : X) (u : E x) :
    ‖P x u‖ ≤ C * lam ^ k * ‖bundleBwdIter f A k x (P x u)‖ := by
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with ⟨_, _, _, _, _, hcomm, _, hfwd, _⟩
  have hrange : bundleBwdIter f A k x (P x u) ∈
      LinearMap.range (P ((f.symm^[k]) x) : E ((f.symm^[k]) x) →ₗ[ℝ] E ((f.symm^[k]) x)) :=
    ⟨bundleBwdIter f A k x u, (bundleBwdIter_commute f A hcomm k x u).symm⟩
  have hf := hfwd ((f.symm^[k]) x) k (bundleBwdIter f A k x (P x u)) hrange
  rwa [bundleFwdIter_comp_bwdIter, norm_bundleFiberTransport] at hf

private lemma cross_proj_abstract_bound
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (gk : X → X) (Iter : ∀ y : X, E y ≃L[ℝ] E (gk y)) (R₁ R₂ : ∀ y : X, E y →L[ℝ] E y)
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {K : ι → Set X} (hK : ∀ k, K k ⊆ (e k).baseSet)
    {C lam C_e C₁ C₂ B : ℝ}
    (hC : 0 ≤ C) (hlam0 : 0 ≤ lam) (hCe : 1 ≤ C_e) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B)
    (hSymm : ∀ k, ∀ y ∈ K k, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_e * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ K k, ∀ w : E y, ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_e * ‖w‖)
    (hR₁Bd : ∀ (y : X) (w : E y), ‖R₁ y w‖ ≤ C₁ * ‖w‖)
    (hR₂Bd : ∀ (y : X) (w : E y), ‖R₂ y w‖ ≤ C₂ * ‖w‖)
    {i₀ ik : ι} {x x' : X} (k : ℕ)
    (hx₀ : x ∈ K i₀) (hxk : gk x ∈ K ik) (hx'k : gk x' ∈ K ik)
    (hDiff : ‖((e ik).continuousLinearMapAt ℝ (gk x)).comp
        ((Iter x).toContinuousLinearMap.comp ((e i₀).symmL ℝ x)) -
      ((e ik).continuousLinearMapAt ℝ (gk x')).comp
        ((Iter x').toContinuousLinearMap.comp ((e i₀).symmL ℝ x'))‖ ≤ B)
    (v : F)
    (hContract : ‖Iter x (R₁ x ((e i₀).symmL ℝ x v))‖ ≤
      C * lam ^ k * ‖R₁ x ((e i₀).symmL ℝ x v)‖)
    (hExpand : ∀ w' : E x', ‖R₂ x' w'‖ ≤ C * lam ^ k * ‖R₂ (gk x') (Iter x' w')‖) :
    let u : F := (e i₀).continuousLinearMapAt ℝ x (R₁ x ((e i₀).symmL ℝ x v))
    ‖R₂ x' ((e i₀).symmL ℝ x' u)‖ ≤
      C * C₂ * C_e ^ 4 * C₁ * (C * lam ^ (2 * k) + lam ^ k * B) * ‖v‖ := by
  intro u
  let w : E x := R₁ x ((e i₀).symmL ℝ x v)
  let w' : E x' := (e i₀).symmL ℝ x' u
  have hw_eq : (e i₀).symmL ℝ x u = w := (e i₀).symmL_continuousLinearMapAt (R := ℝ) (hK _ hx₀) w
  have hw_le : ‖w‖ ≤ C_e * C₁ * ‖v‖ := by
    calc ‖w‖ ≤ C₁ * ‖(e i₀).symmL ℝ x v‖ := hR₁Bd x _
      _ ≤ C₁ * (C_e * ‖v‖) := mul_le_mul_of_nonneg_left (hSymm i₀ x hx₀ v) hC₁
      _ = C_e * C₁ * ‖v‖ := by ring
  have hu_le : ‖u‖ ≤ C_e ^ 2 * C₁ * ‖v‖ := by
    calc ‖u‖ ≤ C_e * ‖w‖ := hCLM i₀ x hx₀ w
      _ ≤ C_e * (C_e * C₁ * ‖v‖) := mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = C_e ^ 2 * C₁ * ‖v‖ := by ring
  have hiter_w : ‖Iter x w‖ ≤ C * lam ^ k * (C_e * C₁ * ‖v‖) :=
    hContract.trans (mul_le_mul_of_nonneg_left hw_le (by positivity))
  let Fk : X → (F →L[ℝ] F) := fun y ↦
    ((e ik).continuousLinearMapAt ℝ (gk y)).comp
      ((Iter y).toContinuousLinearMap.comp ((e i₀).symmL ℝ y))
  have hFk_w' : ‖Fk x' u‖ ≤ C_e * C * lam ^ k * (C_e * C₁ * ‖v‖) + B * ‖u‖ := by
    have htri : ‖Fk x' u‖ ≤ ‖Fk x u‖ + ‖(Fk x - Fk x') u‖ := by
      have heq : Fk x' u = Fk x u - (Fk x - Fk x') u := by simp
      rw [heq]; exact norm_sub_le _ _
    have h1 : ‖Fk x u‖ ≤ C_e * C * lam ^ k * (C_e * C₁ * ‖v‖) := by
      simp only [Fk, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hw_eq]
      calc ‖(e ik).continuousLinearMapAt ℝ (gk x) (Iter x w)‖
          ≤ C_e * ‖Iter x w‖ := hCLM ik _ hxk _
        _ ≤ C_e * (C * lam ^ k * (C_e * C₁ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hiter_w (by positivity)
        _ = C_e * C * lam ^ k * (C_e * C₁ * ‖v‖) := by ring
    exact htri.trans (add_le_add h1 ((ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right hDiff (norm_nonneg u))))
  have hiter_w' : ‖Iter x' w'‖ ≤ C_e ^ 3 * C₁ * (C * lam ^ k + B) * ‖v‖ := by
    have hsymm_eq : (e ik).symmL ℝ (gk x') (Fk x' u) = Iter x' w' := by
      simp only [Fk, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, w']
      exact (e ik).symmL_continuousLinearMapAt (R := ℝ) (hK _ hx'k) _
    rw [← hsymm_eq]
    calc ‖(e ik).symmL ℝ (gk x') (Fk x' u)‖ ≤ C_e * ‖Fk x' u‖ := hSymm ik _ hx'k _
      _ ≤ C_e * (C_e * C * lam ^ k * (C_e * C₁ * ‖v‖) + B * ‖u‖) :=
          mul_le_mul_of_nonneg_left hFk_w' (by positivity)
      _ ≤ C_e * (C_e * C * lam ^ k * (C_e * C₁ * ‖v‖) + B * (C_e ^ 2 * C₁ * ‖v‖)) := by gcongr
      _ = C_e ^ 3 * C₁ * (C * lam ^ k + B) * ‖v‖ := by ring
  have hCe_le : C_e ^ 3 ≤ C_e ^ 4 := pow_le_pow_right₀ hCe (by norm_num)
  calc ‖R₂ x' w'‖ ≤ C * lam ^ k * ‖R₂ (gk x') (Iter x' w')‖ := hExpand w'
    _ ≤ C * lam ^ k * (C₂ * ‖Iter x' w'‖) :=
        mul_le_mul_of_nonneg_left (hR₂Bd _ _) (by positivity)
    _ ≤ C * lam ^ k * (C₂ * (C_e ^ 3 * C₁ * (C * lam ^ k + B) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hiter_w' hC₂) (by positivity)
    _ = C * C₂ * C_e ^ 3 * C₁ * (C * lam ^ (2 * k) + lam ^ k * B) * ‖v‖ := by
        rw [two_mul, pow_add]; ring
    _ ≤ C * C₂ * C_e ^ 4 * C₁ * (C * lam ^ (2 * k) + lam ^ k * B) * ‖v‖ := by
        have hnn : 0 ≤ C * lam ^ (2 * k) + lam ^ k * B := by positivity
        gcongr

private lemma cross_proj_unstable_stable_bound
    [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ}
    (hwith : IsHyperbolicBundleAutoWith F E f A P C lam)
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {K : ι → Set X} (hK : ∀ k, K k ⊆ (e k).baseSet)
    {C_e C_P C_Q B_fwd : ℝ}
    (hCe : 1 ≤ C_e) (hCP : 0 ≤ C_P) (hCQ : 0 ≤ C_Q) (hBfwd : 0 ≤ B_fwd)
    (hSymm : ∀ k, ∀ y ∈ K k, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_e * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ K k, ∀ w : E y, ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_e * ‖w‖)
    (hPBd : ∀ (y : X) (w : E y), ‖P y w‖ ≤ C_P * ‖w‖)
    (hQBd : ∀ (y : X) (w : E y), ‖w - P y w‖ ≤ C_Q * ‖w‖)
    {i₀ ik : ι} {x x' : X} (k : ℕ)
    (hx₀ : x ∈ K i₀) (hxk : (f^[k]) x ∈ K ik) (hx'k : (f^[k]) x' ∈ K ik)
    (hFwdDiff : ‖((e ik).continuousLinearMapAt ℝ ((f^[k]) x)).comp
        ((bundleFwdIter f A k x).toContinuousLinearMap.comp ((e i₀).symmL ℝ x)) -
      ((e ik).continuousLinearMapAt ℝ ((f^[k]) x')).comp
        ((bundleFwdIter f A k x').toContinuousLinearMap.comp ((e i₀).symmL ℝ x'))‖ ≤ B_fwd)
    (v : F) :
    let u : F := (e i₀).continuousLinearMapAt ℝ x (P x ((e i₀).symmL ℝ x v))
    ‖(e i₀).symmL ℝ x' u - P x' ((e i₀).symmL ℝ x' u)‖ ≤
      C * C_Q * C_e ^ 4 * C_P * (C * lam ^ (2 * k) + lam ^ k * B_fwd) * ‖v‖ := by
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with ⟨hC, hlam0, _, _, _, hcomm, _, hfwd, _⟩
  exact cross_proj_abstract_bound (f^[k]) (bundleFwdIter f A k) P
    (fun y ↦ ContinuousLinearMap.id ℝ (E y) - P y) e hK hC.le hlam0.le hCe hCP hCQ hBfwd hSymm
    hCLM hPBd hQBd k hx₀ hxk hx'k hFwdDiff v (hfwd x k _ ⟨_, rfl⟩) fun w' ↦ by
      have h := hyperbolic_lower_bound_unstable hwith k x' w'
      rwa [bundleFwdIter_commute_sub hcomm] at h

private lemma cross_proj_stable_unstable_bound
    [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ}
    (hwith : IsHyperbolicBundleAutoWith F E f A P C lam)
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {K : ι → Set X} (hK : ∀ k, K k ⊆ (e k).baseSet)
    {C_e C_P C_Q B_bwd : ℝ} (hCe : 1 ≤ C_e) (hCP : 0 ≤ C_P) (hCQ : 0 ≤ C_Q) (hBbwd : 0 ≤ B_bwd)
    (hSymm : ∀ k, ∀ y ∈ K k, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_e * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ K k, ∀ w : E y, ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_e * ‖w‖)
    (hPBd : ∀ (y : X) (w : E y), ‖P y w‖ ≤ C_P * ‖w‖)
    (hQBd : ∀ (y : X) (w : E y), ‖w - P y w‖ ≤ C_Q * ‖w‖)
    {i₀ ik : ι} {x x' : X} (k : ℕ)
    (hx₀ : x ∈ K i₀) (hxk : (f.symm^[k]) x ∈ K ik) (hx'k : (f.symm^[k]) x' ∈ K ik)
    (hBwdDiff : ‖((e ik).continuousLinearMapAt ℝ ((f.symm^[k]) x)).comp
        ((bundleBwdIter f A k x).toContinuousLinearMap.comp ((e i₀).symmL ℝ x)) -
      ((e ik).continuousLinearMapAt ℝ ((f.symm^[k]) x')).comp
        ((bundleBwdIter f A k x').toContinuousLinearMap.comp ((e i₀).symmL ℝ x'))‖ ≤ B_bwd)
    (v : F) :
    let u : F := (e i₀).continuousLinearMapAt ℝ x ((e i₀).symmL ℝ x v - P x ((e i₀).symmL ℝ x v))
    ‖P x' ((e i₀).symmL ℝ x' u)‖ ≤
      C * C_P * C_e ^ 4 * C_Q * (C * lam ^ (2 * k) + lam ^ k * B_bwd) * ‖v‖ := by
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with ⟨hC, hlam0, _, _, hP_idem, hcomm, _, _, hbwd⟩
  have hw_ker : (e i₀).symmL ℝ x v - P x ((e i₀).symmL ℝ x v) ∈
      LinearMap.ker (P x : E x →ₗ[ℝ] E x) := by
    have hPP : P x (P x ((e i₀).symmL ℝ x v)) = P x ((e i₀).symmL ℝ x v) :=
      DFunLike.congr_fun (hP_idem x).eq _
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
  exact cross_proj_abstract_bound (f.symm^[k]) (bundleBwdIter f A k)
    (fun y ↦ ContinuousLinearMap.id ℝ (E y) - P y) P e hK hC.le hlam0.le hCe hCQ hCP hBbwd hSymm
    hCLM hQBd hPBd k hx₀ hxk hx'k hBwdDiff v (hbwd x k _ hw_ker) fun w' ↦ by
      have h := hyperbolic_lower_bound_stable hwith k x' w'
      rwa [bundleBwdIter_commute f A hcomm] at h

private lemma chart_proj_diff_from_cross
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (P : ∀ x : X, E x →L[ℝ] E x) (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x x' : X} (hx : x ∈ e.baseSet) (hx' : x' ∈ e.baseSet) (v : F) :
    let u₁ : F := e.continuousLinearMapAt ℝ x (P x (e.symmL ℝ x v))
    let u₂ : F := e.continuousLinearMapAt ℝ x (e.symmL ℝ x v - P x (e.symmL ℝ x v))
    e.continuousLinearMapAt ℝ x (P x (e.symmL ℝ x v)) -
        e.continuousLinearMapAt ℝ x' (P x' (e.symmL ℝ x' v)) =
      e.continuousLinearMapAt ℝ x' (e.symmL ℝ x' u₁ - P x' (e.symmL ℝ x' u₁)) -
        e.continuousLinearMapAt ℝ x' (P x' (e.symmL ℝ x' u₂)) := by
  intro u₁ u₂
  have hu12 : u₁ + u₂ = v := by
    dsimp only [u₁, u₂]; rw [← map_add, add_sub_cancel, e.continuousLinearMapAt_symmL (R := ℝ) hx]
  have h1 : e.continuousLinearMapAt ℝ x' (e.symmL ℝ x' u₁ - P x' (e.symmL ℝ x' u₁)) =
      u₁ - e.continuousLinearMapAt ℝ x' (P x' (e.symmL ℝ x' u₁)) := by
    rw [map_sub, e.continuousLinearMapAt_symmL (R := ℝ) hx']
  have h2 : e.continuousLinearMapAt ℝ x' (P x' (e.symmL ℝ x' v)) =
      e.continuousLinearMapAt ℝ x' (P x' (e.symmL ℝ x' u₁)) +
        e.continuousLinearMapAt ℝ x' (P x' (e.symmL ℝ x' u₂)) := by
    rw [← hu12, map_add, map_add, map_add]
  change u₁ - e.continuousLinearMapAt ℝ x' (P x' (e.symmL ℝ x' v)) = _
  rw [h1, h2]; abel

private lemma chart_coordChange_holder_on_compacts
    [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {K : ι → Set X} (hK : ∀ k, K k ⊆ (e k).baseSet) {M_A β C_e C_inv : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hCe : 0 ≤ C_e) (hCinv : 0 ≤ C_inv)
    (hSymm : ∀ k, ∀ y ∈ K k, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_e * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ K k, ∀ w : E y, ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_e * ‖w‖)
    (hInvBd : ∀ (y : X) (w : E y), ‖bundleInvStep f A y w‖ ≤ C_inv * ‖w‖)
    {i j k : ι} {x x' : X} (hxi : x ∈ (e i).baseSet) (hx'i : x' ∈ K i)
    (hxj : x ∈ K j) (hx'j : x' ∈ K j) (hfxk : f x ∈ K k) (hfx'k : f x' ∈ (e k).baseSet) :
    ‖((e j).continuousLinearMapAt ℝ x).comp ((e i).symmL ℝ x) -
      ((e j).continuousLinearMapAt ℝ x').comp ((e i).symmL ℝ x')‖ ≤
      C_e ^ 2 * C_inv * (1 + C_e ^ 2) * M_A * dist x x' ^ β := by
  let S : X → (F →L[ℝ] F) := fun y ↦
    ((e k).continuousLinearMapAt ℝ (f y)).comp ((A y).toContinuousLinearMap.comp ((e i).symmL ℝ y))
  let T : X → (F →L[ℝ] F) := fun y ↦
    ((e k).continuousLinearMapAt ℝ (f y)).comp ((A y).toContinuousLinearMap.comp ((e j).symmL ℝ y))
  let U : X → (F →L[ℝ] F) := fun y ↦
    ((e j).continuousLinearMapAt ℝ y).comp
      (((A y).symm.toContinuousLinearMap).comp ((e k).symmL ℝ (f y)))
  let G : X → (F →L[ℝ] F) := fun y ↦ ((e j).continuousLinearMapAt ℝ y).comp ((e i).symmL ℝ y)
  have hUS : ∀ y : X, f y ∈ (e k).baseSet → (U y).comp (S y) = G y := by
    intro y hfy; ext v
    simp only [U, S, G, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [(e k).symmL_continuousLinearMapAt (R := ℝ) hfy, ContinuousLinearEquiv.symm_apply_apply]
  have hUT : ∀ y : X, y ∈ (e j).baseSet → f y ∈ (e k).baseSet →
      (U y).comp (T y) = ContinuousLinearMap.id ℝ F := by
    intro y hy hfy; ext v
    simp only [U, T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [(e k).symmL_continuousLinearMapAt (R := ℝ) hfy, ContinuousLinearEquiv.symm_apply_apply,
      (e j).continuousLinearMapAt_symmL (R := ℝ) hy]
  have hTG : ∀ y : X, y ∈ (e j).baseSet → (T y).comp (G y) = S y := by
    intro y hy; ext v
    simp only [T, G, S, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [(e j).symmL_continuousLinearMapAt (R := ℝ) hy]
  have hdiff : G x - G x' = (U x).comp ((S x - S x') + (T x' - T x).comp (G x')) := by
    have h1 : (U x).comp ((S x - S x') + (T x' - T x).comp (G x')) =
        (U x).comp (S x) - (U x).comp (S x') + (U x).comp ((T x').comp (G x')) -
          ((U x).comp (T x)).comp (G x') := by ext v; simp; abel
    rw [h1, hUS x (hK _ hfxk), hTG x' (hK _ hx'j), hUT x (hK _ hxj) (hK _ hfxk),
      ContinuousLinearMap.id_comp]; abel
  have hUbd : ‖U x‖ ≤ C_e ^ 2 * C_inv := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [U, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hinv_norm : ‖(A x).symm ((e k).symmL ℝ (f x) v)‖ ≤ C_inv * ‖(e k).symmL ℝ (f x) v‖ := by
      have heq : bundleInvStep f A (f x) ((e k).symmL ℝ (f x) v) =
          bundleFiberTransport E (f.symm_apply_apply x).symm
            ((A x).symm ((e k).symmL ℝ (f x) v)) := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using
          bundleInvStep_apply_A f A x ((A x).symm ((e k).symmL ℝ (f x) v))
      have hn := hInvBd (f x) ((e k).symmL ℝ (f x) v)
      rwa [heq, norm_bundleFiberTransport] at hn
    calc ‖(e j).continuousLinearMapAt ℝ x ((A x).symm ((e k).symmL ℝ (f x) v))‖
        ≤ C_e * ‖(A x).symm ((e k).symmL ℝ (f x) v)‖ := hCLM j x hxj _
      _ ≤ C_e * (C_inv * ‖(e k).symmL ℝ (f x) v‖) := mul_le_mul_of_nonneg_left hinv_norm hCe
      _ ≤ C_e * (C_inv * (C_e * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSymm k _ hfxk v) hCinv) hCe
      _ = C_e ^ 2 * C_inv * ‖v‖ := by ring
  have hGbd : ‖G x'‖ ≤ C_e ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [G, ContinuousLinearMap.comp_apply]
    calc ‖(e j).continuousLinearMapAt ℝ x' ((e i).symmL ℝ x' v)‖
        ≤ C_e * ‖(e i).symmL ℝ x' v‖ := hCLM j x' hx'j _
      _ ≤ C_e * (C_e * ‖v‖) := mul_le_mul_of_nonneg_left (hSymm i x' hx'i v) hCe
      _ = C_e ^ 2 * ‖v‖ := by ring
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, _, _, hA_hold⟩
  have hSdiff : ‖S x - S x'‖ ≤ M_A * dist x x' ^ β :=
    hA_hold i k x x' hxi (hK _ hx'i) (hK _ hfxk) hfx'k
  have hTdiff : ‖T x' - T x‖ ≤ M_A * dist x x' ^ β := by
    have h1 := hA_hold j k x' x (hK _ hx'j) (hK _ hxj) hfx'k (hK _ hfxk); rwa [dist_comm] at h1
  change ‖G x - G x'‖ ≤ _; rw [hdiff]
  have hsum : ‖(S x - S x') + (T x' - T x).comp (G x')‖ ≤
      (1 + C_e ^ 2) * M_A * dist x x' ^ β := by
    calc ‖(S x - S x') + (T x' - T x).comp (G x')‖
        ≤ ‖S x - S x'‖ + ‖T x' - T x‖ * ‖G x'‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ M_A * dist x x' ^ β + (M_A * dist x x' ^ β) * C_e ^ 2 :=
          add_le_add hSdiff (mul_le_mul hTdiff hGbd (norm_nonneg _) (by positivity))
      _ = (1 + C_e ^ 2) * M_A * dist x x' ^ β := by ring
  calc ‖(U x).comp ((S x - S x') + (T x' - T x).comp (G x'))‖
      ≤ (C_e ^ 2 * C_inv) * ((1 + C_e ^ 2) * M_A * dist x x' ^ β) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hUbd hsum (norm_nonneg _) (by positivity))
    _ = C_e ^ 2 * C_inv * (1 + C_e ^ 2) * M_A * dist x x' ^ β := by ring

private lemma log_floor_balance_ineq
    {lam Λ_tot β r₀ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hΛ : 2 ≤ Λ_tot) (hβ0 : 0 < β) (hβ1 : β < 1) (hr₀ : 0 < r₀) :
    ∃ (γ δ₀ : ℝ), 0 < γ ∧ γ ≤ β / 2 ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ d : ℝ, 0 < d → d < δ₀ → ∃ k : ℕ, Λ_tot ^ k * d < r₀ ∧
        lam ^ (2 * k) ≤ lam⁻¹ ^ 2 * d ^ γ ∧ (lam * Λ_tot) ^ k * d ^ β ≤ lam⁻¹ * d ^ γ := by
  have hΛ_pos : 0 < Λ_tot := by linarith
  have hlogΛ : 0 < Real.log Λ_tot := Real.log_pos (by linarith)
  have hloglam_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  let γ₁ : ℝ := β * (-Real.log lam) / Real.log Λ_tot
  have hγ₁_pos : 0 < γ₁ := div_pos (mul_pos hβ0 (neg_pos.mpr hloglam_neg)) hlogΛ
  let γ : ℝ := min (β / 2) (γ₁ / 2)
  have hγ_pos : 0 < γ := lt_min (half_pos hβ0) (half_pos hγ₁_pos)
  have hγ_le_half : γ ≤ β / 2 := min_le_left _ _
  have hγ_le_γ₁ : γ ≤ γ₁ := (min_le_right _ _).trans (by linarith)
  let δ₀ : ℝ := min (1 / 2) (r₀ ^ (2 : ℕ))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (pow_pos hr₀ 2)
  have hδ₀_lt1 : δ₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨γ, δ₀, hγ_pos, hγ_le_half, hδ₀_pos, hδ₀_lt1, fun d hd0 hdδ ↦ ?_⟩
  have hd_lt_half : d < 1 / 2 := hdδ.trans_le (min_le_left _ _)
  have hd_lt_r0sq : d < r₀ ^ (2 : ℕ) := hdδ.trans_le (min_le_right _ _)
  have hd_lt1 : d < 1 := hd_lt_half.trans (by norm_num)
  have hlogd_neg : Real.log d < 0 := Real.log_neg hd0 hd_lt1
  let t : ℝ := (β / 2) * (-Real.log d) / Real.log Λ_tot
  have ht_pos : 0 < t := div_pos (mul_pos (half_pos hβ0) (neg_pos.mpr hlogd_neg)) hlogΛ
  let k : ℕ := ⌊t⌋₊
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  refine ⟨k, ?_, ?_, ?_⟩
  · have hk_log : (k : ℝ) * Real.log Λ_tot ≤ (β / 2) * (-Real.log d) := (le_div_iff₀ hlogΛ).mp hk_le
    have hpow_le : Λ_tot ^ k ≤ d ^ (-(β / 2)) := by
      rw [← Real.rpow_natCast Λ_tot k, Real.rpow_def_of_pos hΛ_pos, Real.rpow_def_of_pos hd0]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmul_le : Λ_tot ^ k * d ≤ d ^ (1 - β / 2) := by
      calc Λ_tot ^ k * d ≤ d ^ (-(β / 2)) * d ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hpow_le hd0.le
        _ = d ^ (-(β / 2) + 1) := (Real.rpow_add hd0 _ _).symm
        _ = d ^ (1 - β / 2) := by ring_nf
    have hd_rpow_le : d ^ (1 - β / 2) ≤ d ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd0 hd_lt1.le (by linarith)
    have hd_half_lt : d ^ (1 / 2 : ℝ) < r₀ := by
      have h1 : d ^ (1 / 2 : ℝ) < (r₀ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow hd0.le hd_lt_r0sq (by norm_num)
      rwa [← Real.rpow_natCast r₀ 2, ← Real.rpow_mul hr₀.le,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h1
    exact (hmul_le.trans hd_rpow_le).trans_lt hd_half_lt
  · have ht_log : (β / 2) * (-Real.log d) < ((k : ℝ) + 1) * Real.log Λ_tot :=
      (div_lt_iff₀ hlogΛ).mp ht_lt
    have h2k_log : 2 * ((k : ℝ) + 1) * Real.log lam ≤ γ * Real.log d := by
      have hmul : ((k : ℝ) + 1) * (-Real.log lam) ≥
          (β / 2) * (-Real.log d) * (-Real.log lam) / Real.log Λ_tot := by
        have h2 := mul_le_mul_of_nonneg_right ht_lt.le (neg_pos.mpr hloglam_neg).le
        rwa [div_mul_eq_mul_div] at h2
      have hγ_bound : γ * (-Real.log d) ≤
          2 * ((β / 2) * (-Real.log d) * (-Real.log lam) / Real.log Λ_tot) := by
        have h2 : 2 * ((β / 2) * (-Real.log d) * (-Real.log lam) / Real.log Λ_tot) =
            γ₁ * (-Real.log d) := by dsimp only [γ₁]; ring
        rw [h2]; exact mul_le_mul_of_nonneg_right hγ_le_γ₁ (neg_pos.mpr hlogd_neg).le
      linarith
    have hexp_ineq : lam ^ (2 * (k + 1)) ≤ d ^ γ := by
      rw [← Real.rpow_natCast lam (2 * (k + 1)), Real.rpow_def_of_pos hlam0,
        Real.rpow_def_of_pos hd0]
      refine Real.exp_le_exp.mpr ?_
      have hcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rw [hcast]; linarith
    have hpow_split : lam ^ (2 * (k + 1)) = lam ^ (2 * k) * lam ^ 2 := by
      rw [mul_add, mul_one, pow_add]
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos hlam0 2), mul_comm (lam ^ 2), ← hpow_split]
    exact hexp_ineq
  · by_cases hcase : lam * Λ_tot ≤ 1
    · have h1 : (lam * Λ_tot) ^ k ≤ 1 := pow_le_one₀ (by positivity) hcase
      have hd_pow : d ^ β ≤ d ^ γ :=
        Real.rpow_le_rpow_of_exponent_ge hd0 hd_lt1.le (hγ_le_half.trans (by linarith))
      have hlam_inv_ge1 : 1 ≤ lam⁻¹ := one_le_inv₀ hlam0 |>.mpr hlam1.le
      calc (lam * Λ_tot) ^ k * d ^ β ≤ 1 * d ^ β :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd0.le β)
        _ ≤ d ^ γ := by rw [one_mul]; exact hd_pow
        _ ≤ lam⁻¹ * d ^ γ := by
            simpa using mul_le_mul_of_nonneg_right hlam_inv_ge1 (Real.rpow_nonneg hd0.le γ)
    · push Not at hcase
      have hlog_prod_eq : Real.log (lam * Λ_tot) = Real.log lam + Real.log Λ_tot :=
        Real.log_mul hlam0.ne' hΛ_pos.ne'
      have hk_prod : (k : ℝ) * Real.log (lam * Λ_tot) ≤ (β / 2) * (-Real.log d) := by
        calc (k : ℝ) * Real.log (lam * Λ_tot)
            ≤ (k : ℝ) * Real.log Λ_tot :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
          _ ≤ (β / 2) * (-Real.log d) := (le_div_iff₀ hlogΛ).mp hk_le
      have hprod_le : (lam * Λ_tot) ^ k ≤ d ^ (-(β / 2)) := by
        rw [← Real.rpow_natCast (lam * Λ_tot) k,
          Real.rpow_def_of_pos (mul_pos hlam0 hΛ_pos), Real.rpow_def_of_pos hd0]
        exact Real.exp_le_exp.mpr (by linarith)
      have hmul_le : (lam * Λ_tot) ^ k * d ^ β ≤ d ^ (β / 2) := by
        calc (lam * Λ_tot) ^ k * d ^ β
            ≤ d ^ (-(β / 2)) * d ^ β :=
              mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg hd0.le β)
          _ = d ^ (-(β / 2) + β) := (Real.rpow_add hd0 _ _).symm
          _ = d ^ (β / 2) := by ring_nf
      have hd_pow : d ^ (β / 2) ≤ d ^ γ :=
        Real.rpow_le_rpow_of_exponent_ge hd0 hd_lt1.le hγ_le_half
      have hlam_inv_ge1 : 1 ≤ lam⁻¹ := one_le_inv₀ hlam0 |>.mpr hlam1.le
      calc (lam * Λ_tot) ^ k * d ^ β ≤ d ^ γ := hmul_le.trans hd_pow
        _ ≤ lam⁻¹ * d ^ γ := by
            simpa using mul_le_mul_of_nonneg_right hlam_inv_ge1 (Real.rpow_nonneg hd0.le γ)

/-- For a finite linear trivializing cover over a compact metric base on which a continuous
bundle automorphism `A` satisfies the basewise Hölder estimate, the trivialization maps `symmL`
and `continuousLinearMapAt` are uniformly bounded across the entire base set of every chart. -/
theorem exists_chart_norm_bounds_on_baseSet
    [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    (hA_cont : IsContinuousBundleMap F E f (fun x v ↦ A x v))
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A β : ℝ} (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β) :
    ∃ C_all : ℝ, 1 ≤ C_all ∧
      (∀ i, ∀ x ∈ (e i).baseSet, ∀ v : F, ‖(e i).symmL ℝ x v‖ ≤ C_all * ‖v‖) ∧
      (∀ i, ∀ x ∈ (e i).baseSet, ∀ w : E x,
        ‖(e i).continuousLinearMapAt ℝ x w‖ ≤ C_all * ‖w‖) := by
  classical
  obtain ⟨r₀, K, hr₀, hK, hleb⟩ :=
    exists_lebesgue_compact_subcover e (isLinearTrivCover_iff.mp hcover).2
  obtain ⟨C_e, hCe, hSymm, hCLM⟩ := exists_chart_norm_bounds_from_cover e K hK
  obtain ⟨C_inv, hCinv, hInvBd⟩ := exists_uniform_opBound_on_bundle f.symm
    (fun x ↦ (bundleInvStep f A x).toContinuousLinearMap) (continuous_bundleInvStep f A hA_cont)
  have hK_cov : ∀ y : X, ∃ k : ι, y ∈ K k := fun y ↦
    let ⟨k, hk⟩ := hleb y; ⟨k, hk (Metric.mem_closedBall_self hr₀.le)⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨C_e, hCe, fun _ x ↦ IsEmpty.elim hX x, fun _ x ↦ IsEmpty.elim hX x⟩
  obtain ⟨z₀⟩ := hX
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨C_e, hCe, fun i ↦ IsEmpty.elim hι i, fun i ↦ IsEmpty.elim hι i⟩
  have ⟨i₀⟩ := hι
  let _ := Fintype.ofFinite ι
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, hβ0, _, hA_hold⟩
  let D : ℝ := max 1 (Metric.diam (Set.univ : Set X))
  have hdistD : ∀ x y : X, dist x y ^ β ≤ D ^ β := fun x y ↦
    Real.rpow_le_rpow dist_nonneg
      ((Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x)
        (Set.mem_univ y)).trans (le_max_right _ _)) hβ0.le
  let S : ι → ι → X → (F →L[ℝ] F) := fun i k y ↦
    ((e k).continuousLinearMapAt ℝ (f y)).comp
      ((A y).toContinuousLinearMap.comp ((e i).symmL ℝ y))
  let U : ι × ι → Set X := fun p ↦ (e p.1).baseSet ∩ f ⁻¹' K p.2
  let V : ι × ι → Set X := fun p ↦ K p.1 ∩ f ⁻¹' (e p.2).baseSet
  let yU : ι × ι → X := fun p ↦ if h : (U p).Nonempty then h.some else z₀
  let yV : ι × ι → X := fun p ↦ if h : (V p).Nonempty then h.some else z₀
  let cU : ι × ι → ℝ := fun p ↦ ‖S p.1 p.2 (yU p)‖
  let cV : ι × ι → ℝ := fun p ↦ ‖S p.1 p.2 (yV p)‖
  let BU : ℝ := Finset.univ.sup' Finset.univ_nonempty cU
  let BV : ℝ := Finset.univ.sup' Finset.univ_nonempty cV
  have hBU0 : 0 ≤ BU := (norm_nonneg _).trans (Finset.le_sup' cU (Finset.mem_univ (i₀, i₀)))
  have hBV0 : 0 ≤ BV := (norm_nonneg _).trans (Finset.le_sup' cV (Finset.mem_univ (i₀, i₀)))
  let C_all : ℝ := max C_e
    (max (C_inv * C_e * (M_A * D ^ β + BU)) ((M_A * D ^ β + BV) * C_e * C_inv))
  refine ⟨C_all, hCe.trans (le_max_left _ _), fun i x hxi v ↦ ?_, fun j x hxj w ↦ ?_⟩
  · obtain ⟨k, hfxk⟩ := hK_cov (f x)
    have hne : (U (i, k)).Nonempty := ⟨x, hxi, hfxk⟩
    have hyU : yU (i, k) ∈ U (i, k) := by simp only [yU, hne, ↓reduceDIte]; exact hne.some_mem
    have hS_diff : ‖S i k x - S i k (yU (i, k))‖ ≤ M_A * D ^ β :=
      (hA_hold i k x (yU (i, k)) hxi hyU.1 ((hK k).2 hfxk) ((hK k).2 hyU.2)).trans
        (mul_le_mul_of_nonneg_left (hdistD x (yU (i, k))) hMA.le)
    have hSx : ‖S i k x‖ ≤ M_A * D ^ β + BU := by
      have h1 := norm_add_le (S i k x - S i k (yU (i, k))) (S i k (yU (i, k)))
      rw [sub_add_cancel] at h1
      exact h1.trans (add_le_add hS_diff (Finset.le_sup' cU (Finset.mem_univ (i, k))))
    have hsymm_eq : (e i).symmL ℝ x v = (A x).symm ((e k).symmL ℝ (f x) (S i k x v)) := by
      simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [(e k).symmL_continuousLinearMapAt (R := ℝ) ((hK k).2 hfxk),
        ContinuousLinearEquiv.symm_apply_apply]
    let u := (e k).symmL ℝ (f x) (S i k x v)
    have hinv_norm : ‖(A x).symm u‖ ≤ C_inv * ‖u‖ := by
      have heq : bundleInvStep f A (f x) u =
          bundleFiberTransport E (f.symm_apply_apply x).symm ((A x).symm u) := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using
          bundleInvStep_apply_A f A x ((A x).symm u)
      have hn : ‖bundleInvStep f A (f x) u‖ ≤ C_inv * ‖u‖ := hInvBd (f x) u
      rwa [heq, norm_bundleFiberTransport] at hn
    rw [hsymm_eq]
    calc ‖(A x).symm u‖ ≤ C_inv * ‖u‖ := hinv_norm
      _ ≤ C_inv * (C_e * ‖S i k x v‖) := mul_le_mul_of_nonneg_left (hSymm k (f x) hfxk _) hCinv.le
      _ ≤ C_inv * (C_e * (‖S i k x‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (by positivity)) hCinv.le
      _ ≤ C_inv * (C_e * ((M_A * D ^ β + BU) * ‖v‖)) := by gcongr
      _ = C_inv * C_e * (M_A * D ^ β + BU) * ‖v‖ := by ring
      _ ≤ C_all * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg v)
  · let y : X := f.symm x
    obtain ⟨k, hyk⟩ := hK_cov y
    have hfy_j : f y ∈ (e j).baseSet := by simpa only [y, f.apply_symm_apply] using hxj
    have hne : (V (k, j)).Nonempty := ⟨y, hyk, hfy_j⟩
    have hyV : yV (k, j) ∈ V (k, j) := by simp only [yV, hne, ↓reduceDIte]; exact hne.some_mem
    have hS_diff : ‖S k j y - S k j (yV (k, j))‖ ≤ M_A * D ^ β :=
      (hA_hold k j y (yV (k, j)) ((hK k).2 hyk) ((hK k).2 hyV.1) hfy_j hyV.2).trans
        (mul_le_mul_of_nonneg_left (hdistD y (yV (k, j))) hMA.le)
    have hSy : ‖S k j y‖ ≤ M_A * D ^ β + BV := by
      have h1 := norm_add_le (S k j y - S k j (yV (k, j))) (S k j (yV (k, j)))
      rw [sub_add_cancel] at h1
      exact h1.trans (add_le_add hS_diff (Finset.le_sup' cV (Finset.mem_univ (k, j))))
    let u : F := (e k).continuousLinearMapAt ℝ y (bundleInvStep f A x w)
    have hclm_eq : (e j).continuousLinearMapAt ℝ x w = S k j y u := by
      simp only [S, u, y, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [(e k).symmL_continuousLinearMapAt (R := ℝ) ((hK k).2 hyk), A_apply_bundleInvStep,
        continuousLinearMapAt_bundleFiberTransport]
    have hu_le : ‖u‖ ≤ C_e * (C_inv * ‖w‖) :=
      (hCLM k y hyk _).trans (mul_le_mul_of_nonneg_left (hInvBd x w) (by positivity))
    rw [hclm_eq]
    calc ‖S k j y u‖ ≤ ‖S k j y‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
      _ ≤ (M_A * D ^ β + BV) * (C_e * (C_inv * ‖w‖)) :=
          mul_le_mul hSy hu_le (norm_nonneg u) (by positivity)
      _ = (M_A * D ^ β + BV) * C_e * C_inv * ‖w‖ := by ring
      _ ≤ C_all * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg w)

private lemma chart_id_norm_le
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {C_all : ℝ} (hCall : 0 ≤ C_all)
    (hSymm : ∀ k, ∀ y ∈ (e k).baseSet, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_all * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ (e k).baseSet, ∀ w : E y,
      ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    {i j : ι} {y : X} (hyi : y ∈ (e i).baseSet) (hyj : y ∈ (e j).baseSet) :
    ‖((e j).continuousLinearMapAt ℝ y).comp ((e i).symmL ℝ y)‖ ≤ C_all ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  calc ‖(e j).continuousLinearMapAt ℝ y ((e i).symmL ℝ y v)‖
      ≤ C_all * ‖(e i).symmL ℝ y v‖ := hCLM j y hyj _
    _ ≤ C_all * (C_all * ‖v‖) := mul_le_mul_of_nonneg_left (hSymm i y hyi v) hCall
    _ = C_all ^ 2 * ‖v‖ := by ring

private lemma exists_baseHolder_id_of_bounds
    [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)}
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {M_A β r₀ L_max C_all C_inv γ δ₁ : ℝ}
    (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β)
    (hr₀ : 0 < r₀) (hleb : ∀ z : X, ∃ k : ι, Metric.closedBall z r₀ ⊆ (e k).baseSet)
    (hLmax0 : 0 ≤ L_max) (hfLip : ∀ x y : X, dist (f x) (f y) ≤ L_max * dist x y)
    (hCall : 1 ≤ C_all) (hCinv : 0 ≤ C_inv)
    (hSymm : ∀ k, ∀ y ∈ (e k).baseSet, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_all * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ (e k).baseSet, ∀ w : E y,
      ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (hInvBd : ∀ (y : X) (w : E y), ‖bundleInvStep f A y w‖ ≤ C_inv * ‖w‖)
    (hγ0 : 0 < γ) (hγβ : γ ≤ β) (hδ₁_pos : 0 < δ₁) (hδ₁_lt1 : δ₁ < 1)
    (hδ₁_r0 : L_max * δ₁ ≤ r₀) :
    ∃ M_id : ℝ, 0 < M_id ∧
      ∀ (i j : ι) (x x' : X),
        x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
        x ∈ (e j).baseSet → x' ∈ (e j).baseSet →
        ‖((e j).continuousLinearMapAt ℝ x).comp ((e i).symmL ℝ x) -
          ((e j).continuousLinearMapAt ℝ x').comp ((e i).symmL ℝ x')‖ ≤
          M_id * dist x x' ^ γ := by
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, _, _, _⟩
  let C_G : ℝ := C_all ^ 2 * C_inv * (1 + C_all ^ 2) * M_A
  let M_id : ℝ := max 1 (max C_G (2 * C_all ^ 2 / δ₁ ^ γ))
  have hMid_pos : 0 < M_id := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨M_id, hMid_pos, fun i j x x' hxi hx'i hxj hx'j ↦ ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := x')) with hd0 | hd_pos
  · rw [dist_eq_zero.mp hd0.symm, sub_self, norm_zero]; positivity
  · by_cases hd_lt : dist x x' < δ₁
    · obtain ⟨k, hk⟩ := hleb (f x)
      have hfxk : f x ∈ (e k).baseSet := hk (Metric.mem_closedBall_self hr₀.le)
      have hfx'k : f x' ∈ (e k).baseSet := by
        refine hk (Metric.mem_closedBall.mpr ?_)
        rw [dist_comm]
        exact (hfLip x x').trans ((mul_le_mul_of_nonneg_left hd_lt.le hLmax0).trans hδ₁_r0)
      have hG := chart_coordChange_holder_on_compacts e (fun _ ↦ Subset.rfl) hHolderA
        (by positivity) hCinv hSymm hCLM hInvBd hxi hx'i hxj hx'j hfxk hfx'k
      have hrpow := Real.rpow_le_rpow_of_exponent_ge hd_pos (hd_lt.trans hδ₁_lt1).le hγβ
      calc _ ≤ C_G * dist x x' ^ β := hG
        _ ≤ C_G * dist x x' ^ γ := mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ M_id * dist x x' ^ γ :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg dist_nonneg γ)
    · push Not at hd_lt
      have hδγ_pos : 0 < δ₁ ^ γ := Real.rpow_pos_of_pos hδ₁_pos γ
      have hδ_le_d : δ₁ ^ γ ≤ dist x x' ^ γ := Real.rpow_le_rpow hδ₁_pos.le hd_lt hγ0.le
      calc _ ≤ C_all ^ 2 + C_all ^ 2 :=
            (norm_sub_le _ _).trans (add_le_add
              (chart_id_norm_le e (by positivity) hSymm hCLM hxi hxj)
              (chart_id_norm_le e (by positivity) hSymm hCLM hx'i hx'j))
        _ = (2 * C_all ^ 2 / δ₁ ^ γ) * δ₁ ^ γ := by rw [div_mul_cancel₀ _ hδγ_pos.ne']; ring
        _ ≤ (2 * C_all ^ 2 / δ₁ ^ γ) * dist x x' ^ γ :=
            mul_le_mul_of_nonneg_left hδ_le_d (by positivity)
        _ ≤ M_id * dist x x' ^ γ :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg dist_nonneg γ)

private lemma chart_fwdIter_bound_of_small_dist
    [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (g : X ≃ₜ X) (B : ∀ x : X, E x ≃L[ℝ] E (g x))
    {ι : Type*} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {r₀ C_all C_B L_max M_B β Λ_tot : ℝ}
    (hr₀ : 0 < r₀) (hleb : ∀ z : X, ∃ k : ι, Metric.closedBall z r₀ ⊆ (e k).baseSet)
    (hCall : 1 ≤ C_all) (hCB : 1 ≤ C_B) (hLmax1 : 1 ≤ L_max) (hMB : 0 < M_B) (hβ0 : 0 < β)
    (hLmax_Λ : L_max ≤ Λ_tot) (hR_Λ : 2 * (C_all ^ 2 * C_B * L_max ^ β) ≤ Λ_tot)
    (hSymm : ∀ k, ∀ y ∈ (e k).baseSet, ∀ v : F, ‖(e k).symmL ℝ y v‖ ≤ C_all * ‖v‖)
    (hCLM : ∀ k, ∀ y ∈ (e k).baseSet, ∀ w : E y,
      ‖(e k).continuousLinearMapAt ℝ y w‖ ≤ C_all * ‖w‖)
    (hBBd : ∀ (y : X) (w : E y), ‖B y w‖ ≤ C_B * ‖w‖)
    (hgLip : ∀ x y : X, dist (g x) (g y) ≤ L_max * dist x y)
    (hBHold : ∀ (i j : ι) (x x' : X),
      x ∈ (e i).baseSet → x' ∈ (e i).baseSet → g x ∈ (e j).baseSet → g x' ∈ (e j).baseSet →
      ‖((e j).continuousLinearMapAt ℝ (g x)).comp
          ((B x).toContinuousLinearMap.comp ((e i).symmL ℝ x)) -
        ((e j).continuousLinearMapAt ℝ (g x')).comp
          ((B x').toContinuousLinearMap.comp ((e i).symmL ℝ x'))‖ ≤ M_B * dist x x' ^ β)
    {i : ι} {x x' : X} (hxi : x ∈ (e i).baseSet) (hx'i : x' ∈ (e i).baseSet)
    (k : ℕ) (hk_r0 : Λ_tot ^ k * dist x x' < r₀) :
    ∃ ik : ι, (g^[k]) x ∈ (e ik).baseSet ∧ (g^[k]) x' ∈ (e ik).baseSet ∧
      ‖((e ik).continuousLinearMapAt ℝ ((g^[k]) x)).comp
          ((bundleFwdIter g B k x).toContinuousLinearMap.comp ((e i).symmL ℝ x)) -
        ((e ik).continuousLinearMapAt ℝ ((g^[k]) x')).comp
          ((bundleFwdIter g B k x').toContinuousLinearMap.comp ((e i).symmL ℝ x'))‖ ≤
        C_all ^ 2 * M_B * Λ_tot ^ k * dist x x' ^ β := by
  classical
  let idx : ℕ → ι
    | 0 => i
    | m + 1 => (hleb ((g^[m + 1]) x)).choose
  have hmem : ∀ m ≤ k, (g^[m]) x ∈ (e (idx m)).baseSet ∧ (g^[m]) x' ∈ (e (idx m)).baseSet := by
    rintro (_ | m) hm
    · exact ⟨hxi, hx'i⟩
    · have hsub := (hleb ((g^[m + 1]) x)).choose_spec
      refine ⟨hsub (Metric.mem_closedBall_self hr₀.le), hsub (Metric.mem_closedBall.mpr ?_)⟩
      rw [dist_comm]
      calc dist ((g^[m + 1]) x) ((g^[m + 1]) x')
          ≤ L_max ^ (m + 1) * dist x x' :=
            dist_iterate_le (zero_le_one.trans hLmax1) hgLip (m + 1) x x'
        _ ≤ Λ_tot ^ (m + 1) * dist x x' :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (zero_le_one.trans hLmax1) hLmax_Λ _) dist_nonneg
        _ ≤ Λ_tot ^ k * dist x x' :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hLmax1.trans hLmax_Λ) hm) dist_nonneg
        _ ≤ r₀ := hk_r0.le
  refine ⟨idx k, (hmem k le_rfl).1, (hmem k le_rfl).2, ?_⟩
  have hpow : (C_all ^ 2 * C_B * L_max ^ β) ^ k * (k : ℝ) ≤ Λ_tot ^ k := by
    calc (C_all ^ 2 * C_B * L_max ^ β) ^ k * (k : ℝ)
        ≤ (C_all ^ 2 * C_B * L_max ^ β) ^ k * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (nat_cast_le_two_pow k) (by positivity)
      _ = (2 * (C_all ^ 2 * C_B * L_max ^ β)) ^ k := by rw [← mul_pow, mul_comm]
      _ ≤ Λ_tot ^ k := pow_le_pow_left₀ (by positivity) hR_Λ k
  have htel := chart_fwdIter_telescope e (fun _ ↦ Subset.rfl) hCall hCB hLmax1 hMB hβ0
    hSymm hCLM hBBd hgLip hBHold idx k hmem
  calc _ ≤ C_all ^ 2 * M_B * ((C_all ^ 2 * C_B * L_max ^ β) ^ k * (k : ℝ)) * dist x x' ^ β := by
        linarith
    _ ≤ C_all ^ 2 * M_B * Λ_tot ^ k * dist x x' ^ β := by gcongr

/-- For a hyperbolic vector bundle automorphism `A` covering a bi-Lipschitz homeomorphism `f`
over a compact metric base `X` whose linear action satisfies the basewise `β`-Hölder condition on
a finite linear trivializing cover `e`, both invariant splitting projections `P` and `id - P` are
basewise `γ`-Hölder for an exponent `0 < γ ≤ β` (`γ < 1`). -/
theorem exists_baseHolder_splittingProj
    [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]
    {f : X ≃ₜ X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {P : ∀ x : X, E x →L[ℝ] E x} {C lam : ℝ}
    (hwith : IsHyperbolicBundleAutoWith F E f A P C lam)
    {ℓf Lf : ℝ} (hf : IsBiLipschitzHomeomorph f ℓf Lf)
    {ι : Type*} [Finite ι] {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    (hcover : IsLinearTrivCover F E e)
    {M_A β : ℝ} (hHolderA : IsBaseHolderAuto f (fun x ↦ (A x).toContinuousLinearMap) e M_A β) :
    ∃ M_P γ : ℝ,
      0 < M_P ∧ 0 < γ ∧ γ ≤ β ∧ γ < 1 ∧
      IsBaseHolderAuto id P e M_P γ ∧
      IsBaseHolderAuto id (fun x ↦ ContinuousLinearMap.id ℝ (E x) - P x) e M_P γ := by
  classical
  rcases isHyperbolicBundleAutoWith_iff.mp hwith with
    ⟨hC, hlam0, hlam1, hA_cont, _, _, hP_cont, _, _⟩
  rcases isBiLipschitzHomeomorph_iff.mp hf with ⟨hℓf, hLf, hfLip, hfSymmLip⟩
  rcases isBaseHolderAuto_iff.mp hHolderA with ⟨hMA, hβ0, hβ1, hA_hold⟩
  obtain ⟨r₀, K_sub, hr₀, hK_sub, hleb₀⟩ :=
    exists_lebesgue_compact_subcover e (isLinearTrivCover_iff.mp hcover).2
  have hleb : ∀ z : X, ∃ k : ι, Metric.closedBall z r₀ ⊆ (e k).baseSet := fun z ↦
    let ⟨k, hk⟩ := hleb₀ z; ⟨k, hk.trans (hK_sub k).2⟩
  obtain ⟨C_A₀, hCA₀, hABd₀⟩ :=
    exists_uniform_opBound_on_bundle f (fun x ↦ (A x).toContinuousLinearMap) hA_cont
  let C_A : ℝ := max 1 C_A₀
  have hCA : 1 ≤ C_A := le_max_left _ _
  have hABd : ∀ (y : X) (w : E y), ‖A y w‖ ≤ C_A * ‖w‖ := fun y w ↦
    (hABd₀ y w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w))
  obtain ⟨C_inv₀, hCinv₀, hInvBd₀⟩ := exists_uniform_opBound_on_bundle f.symm
    (fun x ↦ (bundleInvStep f A x).toContinuousLinearMap) (continuous_bundleInvStep f A hA_cont)
  let C_inv : ℝ := max 1 C_inv₀
  have hCinv : 1 ≤ C_inv := le_max_left _ _
  have hInvBd : ∀ (y : X) (w : E y), ‖bundleInvStep f A y w‖ ≤ C_inv * ‖w‖ := fun y w ↦
    (hInvBd₀ y w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w))
  obtain ⟨C_P, hCP, hPBd⟩ := exists_uniform_opBound_on_bundle id P hP_cont
  let C_Q : ℝ := 1 + C_P
  have hCQ : 0 < C_Q := by positivity
  have hQBd : ∀ (y : X) (w : E y), ‖w - P y w‖ ≤ C_Q * ‖w‖ := fun y w ↦ by
    calc ‖w - P y w‖ ≤ ‖w‖ + ‖P y w‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + C_P * ‖w‖ := add_le_add le_rfl (hPBd y w)
      _ = C_Q * ‖w‖ := by dsimp only [C_Q]; ring
  obtain ⟨C_all, hCall, hSymm, hCLM⟩ :=
    exists_chart_norm_bounds_on_baseSet hA_cont hcover hHolderA
  let L_max : ℝ := max 2 (max Lf ℓf)
  have hLmax2 : 2 ≤ L_max := le_max_left _ _
  have hLmax_pos : 0 < L_max := by linarith
  have hfLip_max : ∀ x y : X, dist (f x) (f y) ≤ L_max * dist x y := fun x y ↦
    (hfLip x y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  have hfSymm_max : ∀ x y : X, dist (f.symm x) (f.symm y) ≤ L_max * dist x y := fun x y ↦
    (hfSymmLip x y).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)
  let M_inv : ℝ := (C_all ^ 2 * C_inv) ^ 2 * M_A * ℓf ^ β
  have hMinv : 0 < M_inv := by positivity
  let Λ_tot : ℝ := max L_max
    (max (2 * (C_all ^ 2 * C_A * L_max ^ β)) (2 * (C_all ^ 2 * C_inv * L_max ^ β)))
  have hΛ2 : 2 ≤ Λ_tot := hLmax2.trans (le_max_left _ _)
  obtain ⟨γ, δ₀, hγ0, hγ_half, hδ₀_pos, hδ₀_lt1, hbal⟩ :=
    log_floor_balance_ineq hlam0 hlam1 hΛ2 hβ0 hβ1 hr₀
  have hγβ : γ ≤ β := hγ_half.trans (by linarith)
  have hγ1 : γ < 1 := hγβ.trans_lt hβ1
  let δ₁ : ℝ := min δ₀ (r₀ / L_max)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (div_pos hr₀ hLmax_pos)
  have hδ₁_lt1 : δ₁ < 1 := (min_le_left _ _).trans_lt hδ₀_lt1
  have hδ₁_r0 : L_max * δ₁ ≤ r₀ := by
    calc L_max * δ₁ ≤ L_max * (r₀ / L_max) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hLmax_pos.le
      _ = r₀ := mul_div_cancel₀ r₀ hLmax_pos.ne'
  obtain ⟨M_id, hMid, hG_hold⟩ := exists_baseHolder_id_of_bounds e hHolderA hr₀ hleb hLmax_pos.le
    hfLip_max hCall (by positivity) hSymm hCLM hInvBd hγ0 hγβ hδ₁_pos hδ₁_lt1 hδ₁_r0
  let M_diag : ℝ :=
    C_all ^ 5 * C * C_P * C_Q * (2 * C * lam⁻¹ ^ 2 + C_all ^ 2 * (M_A + M_inv) * lam⁻¹)
  have hMdiag_pos : 0 < M_diag := by positivity
  have hP_diag : ∀ (i : ι) (x x' : X), x ∈ (e i).baseSet → x' ∈ (e i).baseSet →
      0 < dist x x' → dist x x' < δ₀ →
      ‖((e i).continuousLinearMapAt ℝ x).comp ((P x).comp ((e i).symmL ℝ x)) -
        ((e i).continuousLinearMapAt ℝ x').comp ((P x').comp ((e i).symmL ℝ x'))‖ ≤
        M_diag * dist x x' ^ γ := by
    intro i x x' hxi hx'i hd_pos hd_lt
    let d : ℝ := dist x x'
    obtain ⟨k, hk_r0, hk_lam2, hk_prod⟩ := hbal d hd_pos hd_lt
    obtain ⟨ik_f, hfk_x, hfk_x', hFwdDiff⟩ := chart_fwdIter_bound_of_small_dist f A e hr₀ hleb
      hCall hCA (by linarith) hMA hβ0 (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) hSymm hCLM hABd hfLip_max hA_hold hxi hx'i k
      hk_r0
    have hInvHold : ∀ (i₁ j₁ : ι) (y y' : X),
        y ∈ (e i₁).baseSet → y' ∈ (e i₁).baseSet →
        f.symm y ∈ (e j₁).baseSet → f.symm y' ∈ (e j₁).baseSet →
        ‖((e j₁).continuousLinearMapAt ℝ (f.symm y)).comp
            ((bundleInvStep f A y).toContinuousLinearMap.comp ((e i₁).symmL ℝ y)) -
          ((e j₁).continuousLinearMapAt ℝ (f.symm y')).comp
            ((bundleInvStep f A y').toContinuousLinearMap.comp ((e i₁).symmL ℝ y'))‖ ≤
          M_inv * dist y y' ^ β := fun i₁ j₁ y y' hy hy' hfy hfy' ↦
      chart_invStep_holder_on_compacts e hf hHolderA (by positivity) (by positivity)
        (fun _ ↦ Subset.rfl) hSymm hCLM hInvBd hy hy' hfy hfy'
    obtain ⟨ik_b, hbk_x, hbk_x', hBwdDiff₀⟩ :=
      chart_fwdIter_bound_of_small_dist f.symm (bundleInvStep f A) e hr₀ hleb hCall hCinv
        (by linarith) hMinv hβ0 (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
        hSymm hCLM hInvBd hfSymm_max hInvHold hxi hx'i k hk_r0
    have hBwdDiff :
        ‖((e ik_b).continuousLinearMapAt ℝ ((f.symm^[k]) x)).comp
            ((bundleBwdIter f A k x).toContinuousLinearMap.comp ((e i).symmL ℝ x)) -
          ((e ik_b).continuousLinearMapAt ℝ ((f.symm^[k]) x')).comp
            ((bundleBwdIter f A k x').toContinuousLinearMap.comp ((e i).symmL ℝ x'))‖ ≤
          C_all ^ 2 * M_inv * Λ_tot ^ k * d ^ β := by
      rwa [bundleBwdIter_eq_fwdIter, bundleBwdIter_eq_fwdIter]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
    rw [chart_proj_diff_from_cross P (e i) hxi hx'i v]
    have hc1 := cross_proj_unstable_stable_bound hwith e (fun _ ↦ Subset.rfl) hCall hCP.le hCQ.le
      (by positivity) hSymm hCLM hPBd hQBd k hxi hfk_x hfk_x' hFwdDiff v
    have hc2 := cross_proj_stable_unstable_bound hwith e (fun _ ↦ Subset.rfl) hCall hCP.le hCQ.le
      (by positivity) hSymm hCLM hPBd hQBd k hxi hbk_x hbk_x' hBwdDiff v
    have hlam_est : ∀ {M_op : ℝ}, 0 ≤ M_op →
        C * lam ^ (2 * k) + lam ^ k * (C_all ^ 2 * M_op * Λ_tot ^ k * d ^ β) ≤
          (C * lam⁻¹ ^ 2 + C_all ^ 2 * M_op * lam⁻¹) * d ^ γ := by
      intro M_op hMop
      have h1 : lam ^ k * (C_all ^ 2 * M_op * Λ_tot ^ k * d ^ β) =
          C_all ^ 2 * M_op * ((lam * Λ_tot) ^ k * d ^ β) := by rw [mul_pow]; ring
      have h2 := mul_le_mul_of_nonneg_left hk_prod (by positivity : 0 ≤ C_all ^ 2 * M_op)
      have h3 := mul_le_mul_of_nonneg_left hk_lam2 hC.le
      linarith
    have hlam_fwd := hlam_est hMA.le
    have hlam_bwd := hlam_est hMinv.le
    let u₁ : F := (e i).continuousLinearMapAt ℝ x (P x ((e i).symmL ℝ x v))
    let u₂ : F := (e i).continuousLinearMapAt ℝ x ((e i).symmL ℝ x v - P x ((e i).symmL ℝ x v))
    calc ‖(e i).continuousLinearMapAt ℝ x' ((e i).symmL ℝ x' u₁ - P x' ((e i).symmL ℝ x' u₁)) -
            (e i).continuousLinearMapAt ℝ x' (P x' ((e i).symmL ℝ x' u₂))‖
        ≤ C_all * ‖(e i).symmL ℝ x' u₁ - P x' ((e i).symmL ℝ x' u₁)‖ +
            C_all * ‖P x' ((e i).symmL ℝ x' u₂)‖ :=
          (norm_sub_le _ _).trans (add_le_add (hCLM i x' hx'i _) (hCLM i x' hx'i _))
      _ ≤ C_all * (C * C_Q * C_all ^ 4 * C_P *
              (C * lam ^ (2 * k) + lam ^ k * (C_all ^ 2 * M_A * Λ_tot ^ k * d ^ β)) * ‖v‖) +
            C_all * (C * C_P * C_all ^ 4 * C_Q *
              (C * lam ^ (2 * k) + lam ^ k * (C_all ^ 2 * M_inv * Λ_tot ^ k * d ^ β)) * ‖v‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hc1 (by positivity))
            (mul_le_mul_of_nonneg_left hc2 (by positivity))
      _ ≤ C_all * (C * C_Q * C_all ^ 4 * C_P *
              ((C * lam⁻¹ ^ 2 + C_all ^ 2 * M_A * lam⁻¹) * d ^ γ) * ‖v‖) +
            C_all * (C * C_P * C_all ^ 4 * C_Q *
              ((C * lam⁻¹ ^ 2 + C_all ^ 2 * M_inv * lam⁻¹) * d ^ γ) * ‖v‖) := by gcongr
      _ = M_diag * d ^ γ * ‖v‖ := by dsimp only [M_diag]; ring
  let M_P0 : ℝ := max (M_id * (C_all ^ 2 * C_P) + C_all ^ 2 * M_diag)
    (2 * C_all ^ 2 * C_P / δ₁ ^ γ)
  have hMP0_pos : 0 < M_P0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hP_all : ∀ (i j : ι) (x x' : X),
      x ∈ (e i).baseSet → x' ∈ (e i).baseSet → x ∈ (e j).baseSet → x' ∈ (e j).baseSet →
      ‖((e j).continuousLinearMapAt ℝ x).comp ((P x).comp ((e i).symmL ℝ x)) -
        ((e j).continuousLinearMapAt ℝ x').comp ((P x').comp ((e i).symmL ℝ x'))‖ ≤
        M_P0 * dist x x' ^ γ := by
    intro i j x x' hxi hx'i hxj hx'j
    have hP_bd : ∀ (k₁ k₂ : ι) (y : X), y ∈ (e k₁).baseSet → y ∈ (e k₂).baseSet →
        ‖((e k₂).continuousLinearMapAt ℝ y).comp ((P y).comp ((e k₁).symmL ℝ y))‖ ≤
          C_all ^ 2 * C_P := by
      intro k₁ k₂ y hy1 hy2
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      calc ‖(e k₂).continuousLinearMapAt ℝ y (P y ((e k₁).symmL ℝ y v))‖
          ≤ C_all * ‖P y ((e k₁).symmL ℝ y v)‖ := hCLM k₂ y hy2 _
        _ ≤ C_all * (C_P * ‖(e k₁).symmL ℝ y v‖) :=
            mul_le_mul_of_nonneg_left (hPBd y _) (by positivity)
        _ ≤ C_all * (C_P * (C_all * ‖v‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hSymm k₁ y hy1 v) hCP.le) (by positivity)
        _ = C_all ^ 2 * C_P * ‖v‖ := by ring
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := x')) with hd0 | hd_pos
    · rw [dist_eq_zero.mp hd0.symm, sub_self, norm_zero]; positivity
    · by_cases hd_lt : dist x x' < δ₁
      · have hfac : ∀ y : X, y ∈ (e i).baseSet →
            ((e j).continuousLinearMapAt ℝ y).comp ((P y).comp ((e i).symmL ℝ y)) =
              (((e j).continuousLinearMapAt ℝ y).comp ((e i).symmL ℝ y)).comp
                (((e i).continuousLinearMapAt ℝ y).comp ((P y).comp ((e i).symmL ℝ y))) := by
          intro y hyi; ext v; simp only [ContinuousLinearMap.comp_apply]
          rw [(e i).symmL_continuousLinearMapAt (R := ℝ) hyi]
        rw [hfac x hxi, hfac x' hx'i]
        have hGx' := chart_id_norm_le e (by positivity) hSymm hCLM hx'i hx'j
        have hGdiff := hG_hold i j x x' hxi hx'i hxj hx'j
        have hPdiff := hP_diag i x x' hxi hx'i hd_pos (hd_lt.trans_le (min_le_left _ _))
        have hPx := hP_bd i i x hxi hxi
        calc _ ≤ _ := comp_sub_comp_le _ _ _ _
          _ ≤ (M_id * dist x x' ^ γ) * (C_all ^ 2 * C_P) +
                C_all ^ 2 * (M_diag * dist x x' ^ γ) :=
              add_le_add (mul_le_mul hGdiff hPx (norm_nonneg _) (by positivity))
                (mul_le_mul hGx' hPdiff (norm_nonneg _) (by positivity))
          _ = (M_id * (C_all ^ 2 * C_P) + C_all ^ 2 * M_diag) * dist x x' ^ γ := by ring
          _ ≤ M_P0 * dist x x' ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg γ)
      · push Not at hd_lt
        have hδγ_pos : 0 < δ₁ ^ γ := Real.rpow_pos_of_pos hδ₁_pos γ
        have hδ_le_d : δ₁ ^ γ ≤ dist x x' ^ γ := Real.rpow_le_rpow hδ₁_pos.le hd_lt hγ0.le
        calc _ ≤ C_all ^ 2 * C_P + C_all ^ 2 * C_P :=
              (norm_sub_le _ _).trans (add_le_add (hP_bd i j x hxi hxj) (hP_bd i j x' hx'i hx'j))
          _ = (2 * C_all ^ 2 * C_P / δ₁ ^ γ) * δ₁ ^ γ := by
              rw [div_mul_cancel₀ _ hδγ_pos.ne']; ring
          _ ≤ (2 * C_all ^ 2 * C_P / δ₁ ^ γ) * dist x x' ^ γ :=
              mul_le_mul_of_nonneg_left hδ_le_d (by positivity)
          _ ≤ M_P0 * dist x x' ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg γ)
  let M_P : ℝ := M_id + M_P0
  have hMP_pos : 0 < M_P := add_pos hMid hMP0_pos
  refine ⟨M_P, γ, hMP_pos, hγ0, hγβ, hγ1,
    isBaseHolderAuto_iff.mpr ⟨hMP_pos, hγ0, hγ1, fun i j x x' hxi hx'i hxj hx'j ↦ ?_⟩,
    isBaseHolderAuto_iff.mpr ⟨hMP_pos, hγ0, hγ1, fun i j x x' hxi hx'i hxj hx'j ↦ ?_⟩⟩
  · dsimp only [id_eq] at hxj hx'j ⊢
    exact (hP_all i j x x' hxi hx'i hxj hx'j).trans
      (mul_le_mul_of_nonneg_right (by linarith : M_P0 ≤ M_P) (Real.rpow_nonneg dist_nonneg γ))
  · dsimp only [id_eq] at hxj hx'j ⊢
    have hQ_eq : ((e j).continuousLinearMapAt ℝ x).comp
          ((ContinuousLinearMap.id ℝ (E x) - P x).comp ((e i).symmL ℝ x)) -
        ((e j).continuousLinearMapAt ℝ x').comp
          ((ContinuousLinearMap.id ℝ (E x') - P x').comp ((e i).symmL ℝ x')) =
        (((e j).continuousLinearMapAt ℝ x).comp ((e i).symmL ℝ x) -
          ((e j).continuousLinearMapAt ℝ x').comp ((e i).symmL ℝ x')) -
        (((e j).continuousLinearMapAt ℝ x).comp ((P x).comp ((e i).symmL ℝ x)) -
          ((e j).continuousLinearMapAt ℝ x').comp ((P x').comp ((e i).symmL ℝ x'))) := by
      ext v; simp; abel
    rw [hQ_eq]
    calc _ ≤ M_id * dist x x' ^ γ + M_P0 * dist x x' ^ γ :=
          (norm_sub_le _ _).trans
            (add_le_add (hG_hold i j x x' hxi hx'i hxj hx'j) (hP_all i j x x' hxi hx'i hxj hx'j))
      _ = M_P * dist x x' ^ γ := by dsimp only [M_P]; ring

end SplittingEstimate

end Papers.arxiv_2607_26603
