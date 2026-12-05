module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Clarice Poon, Jingwei Liang,
   "Adaptive Dimension Reduction for Overlapping Group Sparsity", arXiv:2601.20697 (v1),
   https://arxiv.org/abs/2601.20697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20697.LiftingProperties
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# AdaDROPS: Adaptive Dimension Reduction for Overlapping Group Sparsity

Formalization of Section 4 of `arXiv:2601.20697v1`: restricted
operators and restricted subproblems, the AdaDROPS framework (Options I and II, correlation-test
initialization, and incremental updates), finite-time support stabilization, the inactive-group
dual norm bound, global optimality of the limit point, and a non-degenerate concrete witness.

## Main declarations

* `restrictedDataOp`, `restrictedLiftOp`, `restrictedGroupLassoObj`,
  `restrictedGroupLassoObj_eq_of_mem_coordSubspace`, `isMinOn_restrictedGroupLassoObj_iff`:
  restricted operators $A_k, L_k$, restricted objective $\Phi_k$, and restricted optimality.
* `AdaDropsOption`, `adaDropsNextSupport`, `adaDropsIncrementalNextSupport`, `AdaDropsState`,
  `IsAdaDropsTrajectory`, `corrInitScore`, `corrInitSupport`: AdaDROPS algorithm, correlation
  initialization, and incremental support update.
* `exists_stabilization_of_monotone_finset`, `adaDrops_support_stabilizes`: finite-time monotone
  support stabilization.
* `norm_liftedBlock_uHatMin_le`, `norm_liftedBlock_uHatMin_lt_one_of_notMem_nextSupport`,
  `uHatMin_inactive_norm_le_one`: inactive-group dual norm bound.
* `adaDropsDualU`, `liftOp_adjoint_adaDropsDualU`, `adaDropsDualU_mem_subdifferential`,
  `adaDrops_global_optimality`, `adaDrops_global_optimality_of_exact_steps`,
  `adaDrops_nondegenerate_witness`: global optimality and witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.20697v1`, §4):
, , ,
, , ,
, .

## Formalization notes

None.
-/

open Filter Finset Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2601_20697

public section

noncomputable section

section RestrictedProblem

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Restricted data operator $A_I = A \circ P_{\mathcal{T}_x(I)}$. -/
def restrictedDataOp (G : γ → Finset ι) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (I : Finset γ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  A.comp (coordProj (extCoordSupp G I))

theorem restrictedDataOp_def (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (I : Finset γ) :
    restrictedDataOp G A I = A.comp (coordProj (extCoordSupp G I)) := by
  rfl

@[simp, grind =]
theorem restrictedDataOp_apply (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (I : Finset γ)
    (x : EuclideanSpace ℝ ι) :
    restrictedDataOp G A I x = A (coordProj (extCoordSupp G I) x) := by
  rfl

/-- Restricted lifting operator $L_I = L \circ P_{\mathcal{T}_x(I)}$. -/
def restrictedLiftOp (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (LiftedIdx G) :=
  (liftOp G w).comp (coordProj (extCoordSupp G I))

theorem restrictedLiftOp_def (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    restrictedLiftOp G w I = (liftOp G w).comp (coordProj (extCoordSupp G I)) := by
  rfl

@[simp, grind =]
theorem restrictedLiftOp_apply (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (x : EuclideanSpace ℝ ι) :
    restrictedLiftOp G w I x = liftOp G w (coordProj (extCoordSupp G I) x) := by
  rfl

/-- Restricted overlapping group LASSO objective
$\Phi_I(x) = \frac{1}{2\lambda} \|A_I x - y\|^2 + R(P_{\mathcal{T}_x(I)} x)$. -/
def restrictedGroupLassoObj [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (I : Finset γ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / lam) * dataFidelity (restrictedDataOp G A I) y x +
    overlappingGroupNorm G w (coordProj (extCoordSupp G I) x)

theorem restrictedGroupLassoObj_def [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (I : Finset γ) (x : EuclideanSpace ℝ ι) :
    restrictedGroupLassoObj G w A y lam I x =
      (1 / lam) * dataFidelity (restrictedDataOp G A I) y x +
        overlappingGroupNorm G w (coordProj (extCoordSupp G I) x) := by
  rfl

/-- Lifted representation $\Phi_I(x) = \frac{1}{2\lambda} \|A_I x - y\|^2 + \|L_I x\|_{1,2}$
for nonnegative weights. -/
theorem restrictedGroupLassoObj_eq_lifted [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ℝ) (I : Finset γ) (x : EuclideanSpace ℝ ι) :
    restrictedGroupLassoObj G w A y lam I x =
      (1 / lam) * dataFidelity (restrictedDataOp G A I) y x +
        liftedGroupL12Norm G (restrictedLiftOp G w I x) := by
  rw [restrictedGroupLassoObj_def, restrictedLiftOp_apply,
    overlappingGroupNorm_eq_liftedGroupL12Norm G hw]

/-- Projecting onto $\mathcal{T}_x(I)$ leaves $\Phi_I$ invariant. -/
@[simp, grind =]
theorem restrictedGroupLassoObj_coordProj [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (I : Finset γ) (x : EuclideanSpace ℝ ι) :
    restrictedGroupLassoObj G w A y lam I (coordProj (extCoordSupp G I) x) =
      restrictedGroupLassoObj G w A y lam I x := by
  have hP : coordProj (extCoordSupp G I) (coordProj (extCoordSupp G I) x) =
      coordProj (extCoordSupp G I) x := by
    rw [← ContinuousLinearMap.comp_apply, coordProj_comp_self]
  rw [restrictedGroupLassoObj_def, restrictedGroupLassoObj_def, dataFidelity_def,
    dataFidelity_def, restrictedDataOp_apply, restrictedDataOp_apply, hP]

/-- On $\mathcal{T}_x(I)$, the restricted data operator agrees with $A$. -/
theorem restrictedDataOp_eq_of_mem_coordSubspace (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {I : Finset γ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ coordSubspace (extCoordSupp G I)) :
    restrictedDataOp G A I x = A x := by
  rw [restrictedDataOp_apply, coordProj_eq_self_iff.mpr hx]

/-- On $\mathcal{T}_x(I)$, the restricted lifting operator agrees with $L$. -/
theorem restrictedLiftOp_eq_of_mem_coordSubspace (G : γ → Finset ι) (w : γ → ℝ) {I : Finset γ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ coordSubspace (extCoordSupp G I)) :
    restrictedLiftOp G w I x = liftOp G w x := by
  rw [restrictedLiftOp_apply, coordProj_eq_self_iff.mpr hx]

/-- On $\mathcal{T}_x(I)$, the restricted objective agrees with the full objective $\Phi$. -/
theorem restrictedGroupLassoObj_eq_of_mem_coordSubspace [Fintype κ] (G : γ → Finset ι)
    (w : γ → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam : ℝ) {I : Finset γ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ coordSubspace (extCoordSupp G I)) :
    restrictedGroupLassoObj G w A y lam I x = groupLassoObj G w A y lam x := by
  rw [restrictedGroupLassoObj_def, groupLassoObj_def, dataFidelity_def, dataFidelity_def,
    restrictedDataOp_eq_of_mem_coordSubspace G A hx, coordProj_eq_self_iff.mpr hx]

private lemma convex_epigraph_zero (ι : Type*) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (((fun _ ↦ (0 : ℝ)) p.1 : ℝ) : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
    EReal.coe_le_coe_iff] at hp hq ⊢
  nlinarith

/-- Continuity of `restrictedGroupLassoObj G w A y lam I`. -/
@[continuity, fun_prop]
theorem continuous_restrictedGroupLassoObj [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (I : Finset γ) :
    Continuous (restrictedGroupLassoObj G w A y lam I) := by
  have h1 : Continuous fun x ↦ (1 / lam) * dataFidelity (restrictedDataOp G A I) y x := by
    simp only [dataFidelity_def]
    fun_prop
  have h2 : Continuous fun x ↦ overlappingGroupNorm G w (coordProj (extCoordSupp G I) x) :=
    (continuous_overlappingGroupNorm G w).comp (coordProj (extCoordSupp G I)).continuous
  rw [show restrictedGroupLassoObj G w A y lam I =
      (fun x ↦ (1 / lam) * dataFidelity (restrictedDataOp G A I) y x) +
        (fun x ↦ overlappingGroupNorm G w (coordProj (extCoordSupp G I) x)) from
    funext fun x ↦ by rw [Pi.add_apply, restrictedGroupLassoObj_def]]
  exact h1.add h2

/-- First-order optimality condition for $x \in \mathcal{T}_x(I)$ minimizing the restricted
problem $\Phi_I$: $P_{\mathcal{T}_x(I)} \tilde{\beta} = P_{\mathcal{T}_x(I)} L^\top u$ for some
$u \in \partial \|L x\|_{1,2}$. -/
theorem isMinOn_restrictedGroupLassoObj_iff [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) (I : Finset γ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ coordSubspace (extCoordSupp G I)) :
    IsMinOn (restrictedGroupLassoObj G w A y lam I) Set.univ x ↔
      ∃ u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x),
        coordProj (extCoordSupp G I) (lassoCert A y lam x) =
          coordProj (extCoordSupp G I) ((liftOp G w).adjoint u) := by
  let P := coordProj (extCoordSupp G I)
  let F_I := fun z ↦ (1 / lam) * dataFidelity (restrictedDataOp G A I) y z
  let R_I := fun z ↦ overlappingGroupNorm G w (P z)
  have hF_conv : ConvexOn ℝ Set.univ F_I := by
    simpa only [F_I, smul_eq_mul] using
      (convexOn_dataFidelity (restrictedDataOp G A I) y).smul (by positivity : 0 ≤ 1 / lam)
  have hR_conv : ConvexOn ℝ Set.univ R_I :=
    (convexOn_overlappingGroupNorm G hw).comp_linearMap P.toLinearMap
  have hF_grad : HasGradientAt F_I ((1 / lam) • (restrictedDataOp G A I).adjoint
      (restrictedDataOp G A I x - y)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_dataFidelity (restrictedDataOp G A I) y x).hasFDerivAt.const_smul
      (1 / lam)
  have hneg : -((1 / lam) • (restrictedDataOp G A I).adjoint (restrictedDataOp G A I x - y)) =
      P (lassoCert A y lam x) := by
    rw [restrictedDataOp_eq_of_mem_coordSubspace G A hx, restrictedDataOp_def,
      ContinuousLinearMap.adjoint_comp, coordProj_adjoint, ContinuousLinearMap.comp_apply,
      lassoCert_def, map_smul, neg_smul]
  have hsub : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (R_I z : EReal)) x =
      (P.comp (liftOp G w).adjoint) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
          (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) := by
    have hqual : ∃ x₀ : EuclideanSpace ℝ ι, ((0 : ℝ) : EReal) ≠ ⊤ ∧
        (liftedGroupL12Norm G (restrictedLiftOp G w I x₀) : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ z in 𝓝 (restrictedLiftOp G w I x₀),
          (liftedGroupL12Norm G z : EReal) ≤ M :=
      ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, 1,
        ((continuous_liftedGroupL12Norm G).continuousAt.eventually
          (isOpen_Iio.mem_nhds
            (by simp : liftedGroupL12Norm G (restrictedLiftOp G w I 0) < 1))).mono
            fun _ hz ↦ EReal.coe_le_coe_iff.mpr hz.le⟩
    have hc := TauCeti.subdifferential_innerₗ_add_comp_eq (restrictedLiftOp G w I)
      (convex_epigraph_zero ι) (convex_epigraph_liftedGroupL12Norm G)
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x
    have hR_eq : ∀ z, ((0 : ℝ) : EReal) +
        (liftedGroupL12Norm G (restrictedLiftOp G w I z) : EReal) = (R_I z : EReal) := fun z ↦ by
      rw [← EReal.coe_add, zero_add, restrictedLiftOp_apply,
        ← overlappingGroupNorm_eq_liftedGroupL12Norm G hw]
    simp_rw [hR_eq] at hc
    have hzero : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun _ ↦ ((0 : ℝ) : EReal)) x = {0} := by
      ext v
      rw [Set.mem_singleton_iff, TauCeti.mem_subdifferential_coe_iff]
      refine ⟨fun hv ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg v)),
        fun h ↦ h ▸ fun _ ↦ by simp⟩
      have h1 := hv (x + v)
      simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq,
        zero_add] at h1
      nlinarith [norm_nonneg v]
    rw [hzero, Set.singleton_add, restrictedLiftOp_eq_of_mem_coordSubspace G w hx] at hc
    simpa [P, restrictedLiftOp_def, ContinuousLinearMap.adjoint_comp, coordProj_adjoint] using hc
  rw [show restrictedGroupLassoObj G w A y lam I = fun z ↦ F_I z + R_I z from
      funext fun z ↦ restrictedGroupLassoObj_def G w A y lam I z,
    isMinOn_add_iff_neg_gradient_mem_subdifferential hF_conv hR_conv hF_grad, hneg, hsub,
    Set.mem_image]
  constructor
  · rintro ⟨u, hu, heq⟩
    exact ⟨u, hu, heq.symm⟩
  · rintro ⟨u, hu, heq⟩
    exact ⟨u, hu, heq.symm⟩

/-- Limit of exact minimizers along a stabilized support minimizes the limit restricted problem. -/
theorem isMinOn_restrictedGroupLassoObj_of_tendsto [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    {x : ℕ → EuclideanSpace ℝ ι} {I : ℕ → Finset γ} {IBar : Finset γ} {K : ℕ}
    {tildeX : EuclideanSpace ℝ ι}
    (hstab : ∀ k ≥ K, I k = IBar)
    (hmin : ∀ k ≥ K, IsMinOn (restrictedGroupLassoObj G w A y lam (I k)) Set.univ (x (k + 1)))
    (hconv : Tendsto x atTop (𝓝 tildeX)) :
    IsMinOn (restrictedGroupLassoObj G w A y lam IBar) Set.univ tildeX := by
  rw [isMinOn_univ_iff]
  intro z
  have hcont : Continuous (restrictedGroupLassoObj G w A y lam IBar) :=
    continuous_restrictedGroupLassoObj G w A y lam IBar
  have hlim : Tendsto (fun k ↦ restrictedGroupLassoObj G w A y lam IBar (x (k + 1)))
      atTop (𝓝 (restrictedGroupLassoObj G w A y lam IBar tildeX)) :=
    (hcont.continuousAt.tendsto).comp (hconv.comp (tendsto_add_atTop_nat 1))
  refine le_of_tendsto hlim ?_
  rw [eventually_atTop]
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [← hstab k hk]
  exact (isMinOn_univ_iff.mp (hmin k hk)) z

end RestrictedProblem

section AdaDROPSAlgorithm

variable {ι γ κ : Type*}

/-- Certificate option for AdaDROPS support updates:
LASSO certificate (`Option I`) or OGN certificate (`Option II`). -/
inductive AdaDropsOption : Type
  | lassoOption
  | ognOption
  deriving DecidableEq, Repr

/-- Support update $\mathcal{I}_x^{(k+1)}$ in AdaDROPS (, Lines 4–5). -/
def adaDropsNextSupport [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (opt : AdaDropsOption) (I : Finset γ)
    (beta : EuclideanSpace ℝ ι) : Finset γ :=
  match opt with
  | .lassoOption => I ∪ Finset.univ.filter fun t ↦ w t ≤ ‖groupSlice G beta t‖
  | .ognOption =>
      let u := uHatMin G w I beta
      I ∪ Finset.univ.filter fun t ↦ 1 ≤ ‖liftedBlock G u t‖

theorem adaDropsNextSupport_lassoOption [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) (beta : EuclideanSpace ℝ ι) :
    adaDropsNextSupport G w .lassoOption I beta =
      I ∪ Finset.univ.filter fun t ↦ w t ≤ ‖groupSlice G beta t‖ := by
  rfl

theorem adaDropsNextSupport_ognOption [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) (beta : EuclideanSpace ℝ ι) :
    adaDropsNextSupport G w .ognOption I beta =
      I ∪ Finset.univ.filter fun t ↦ 1 ≤ ‖liftedBlock G (uHatMin G w I beta) t‖ := by
  rfl

theorem subset_adaDropsNextSupport [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (opt : AdaDropsOption) (I : Finset γ)
    (beta : EuclideanSpace ℝ ι) :
    I ⊆ adaDropsNextSupport G w opt I beta := by
  cases opt <;> simp [adaDropsNextSupport_lassoOption, adaDropsNextSupport_ognOption]

/-- Candidate violating groups for AdaDROPS support expansion. -/
def adaDropsCandidates [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (opt : AdaDropsOption) (I : Finset γ)
    (beta : EuclideanSpace ℝ ι) : Finset γ :=
  match opt with
  | .lassoOption => Finset.univ.filter fun t ↦ t ∉ I ∧ w t ≤ ‖groupSlice G beta t‖
  | .ognOption =>
      let u := uHatMin G w I beta
      Finset.univ.filter fun t ↦ t ∉ I ∧ 1 ≤ ‖liftedBlock G u t‖

/-- Incremental support update (`main.tex:769-771`), adding a selected subset `S` of the
violating candidate groups rather than all violating groups at once. -/
def adaDropsIncrementalNextSupport [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (opt : AdaDropsOption) (I : Finset γ)
    (beta : EuclideanSpace ℝ ι) (S : Finset γ) : Finset γ :=
  I ∪ (adaDropsCandidates G w opt I beta ∩ S)

theorem subset_adaDropsIncrementalNextSupport [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] (G : γ → Finset ι) (w : γ → ℝ) (opt : AdaDropsOption) (I : Finset γ)
    (beta : EuclideanSpace ℝ ι) (S : Finset γ) :
    I ⊆ adaDropsIncrementalNextSupport G w opt I beta S :=
  Finset.subset_union_left

theorem adaDropsCandidates_eq_empty_of_incremental_eq [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] {G : γ → Finset ι} {w : γ → ℝ} {opt : AdaDropsOption} {I : Finset γ}
    {beta : EuclideanSpace ℝ ι} {S : Finset γ}
    (hsel : (adaDropsCandidates G w opt I beta).Nonempty →
      (adaDropsCandidates G w opt I beta ∩ S).Nonempty)
    (heq : adaDropsIncrementalNextSupport G w opt I beta S = I) :
    adaDropsCandidates G w opt I beta = ∅ := by
  by_contra hne
  obtain ⟨t, ht⟩ := hsel (Finset.nonempty_iff_ne_empty.mpr hne)
  have htI : t ∈ I := heq ▸ Finset.mem_union_right I ht
  have htnI : t ∉ I := by
    have hcand := (Finset.mem_inter.mp ht).1
    cases opt <;> simp only [adaDropsCandidates, Finset.mem_filter, Finset.mem_univ,
      true_and] at hcand <;> exact hcand.1
  exact htnI htI

/-- State of AdaDROPS at iteration `k`: current iterate, estimated support, and restricted
operators $(A_k, L_k, \widehat{L}_k)$. -/
structure AdaDropsState {ι γ κ : Type*} (G : γ → Finset ι) where
  /-- Current primal iterate $x^{(k)}$. -/
  x : EuclideanSpace ℝ ι
  /-- Active group support $I_k$. -/
  support : Finset γ
  /-- Restricted data fidelity operator $A_k$. -/
  dataOp : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ
  /-- Restricted lifting operator $L_k$. -/
  liftOp : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (LiftedIdx G)
  /-- Effective lifting operator $\widehat{L}_k$. -/
  effLift : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (LiftedIdx G)

/-- Construct the AdaDROPS state corresponding to `(I, x)` (, Line 6). -/
def mkAdaDropsState [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (I : Finset γ) (x : EuclideanSpace ℝ ι) : AdaDropsState (κ := κ) G where
  x := x
  support := I
  dataOp := restrictedDataOp G A I
  liftOp := restrictedLiftOp G w I
  effLift := effLiftOp G w I

/-- Predicate characterizing an AdaDROPS trajectory `(x, I)` (,
Lines 2–6): each iterate `x (k + 1)` lies in the active restricted subspace $\mathcal{T}_x^{(k)}$
and `I (k + 1)` follows Option I or Option II using $\beta^{(k+1)}$. -/
structure IsAdaDropsTrajectory [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [Fintype κ]
    (G : γ → Finset ι) (w : γ → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (lam : ℝ) (opt : AdaDropsOption)
    (x : ℕ → EuclideanSpace ℝ ι) (I : ℕ → Finset γ) : Prop where
  mem_subspace : ∀ k : ℕ, x (k + 1) ∈ coordSubspace (extCoordSupp G (I k))
  support_update : ∀ k : ℕ,
    I (k + 1) = adaDropsNextSupport G w opt (I k) (lassoCert A y lam (x (k + 1)))

/-- Frobenius norm $\|A_{G_t}\|_F$ of the columns of $A$ indexed by group $G_t$. -/
def groupFrobeniusNorm [DecidableEq ι] [Fintype κ] (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (t : γ) : ℝ :=
  Real.sqrt (∑ i ∈ G t, ‖A (WithLp.toLp 2 (Pi.single i (1 : ℝ)))‖ ^ 2)

theorem groupFrobeniusNorm_def [DecidableEq ι] [Fintype κ] (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (t : γ) :
    groupFrobeniusNorm G A t =
      Real.sqrt (∑ i ∈ G t, ‖A (WithLp.toLp 2 (Pi.single i (1 : ℝ)))‖ ^ 2) := by
  rfl

theorem groupFrobeniusNorm_nonneg [DecidableEq ι] [Fintype κ] (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (t : γ) :
    0 ≤ groupFrobeniusNorm G A t :=
  Real.sqrt_nonneg _

/-- Correlation-test initialization score $\frac{\|A_{G_t}^\top y\|}{\|A_{G_t}\|_F \|y\|}$
(`main.tex:764-766`). -/
def corrInitScore [Fintype ι] [DecidableEq ι] [Fintype κ] (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (t : γ) : ℝ :=
  ‖groupSlice G (A.adjoint y) t‖ / (groupFrobeniusNorm G A t * ‖y‖)

theorem corrInitScore_def [Fintype ι] [DecidableEq ι] [Fintype κ] (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (t : γ) :
    corrInitScore G A y t =
      ‖groupSlice G (A.adjoint y) t‖ / (groupFrobeniusNorm G A t * ‖y‖) := by
  rfl

/-- Correlation-test initial support $\mathcal{I}_x^{(0)} = \{ t \mid \tau \le s_t \}$. -/
def corrInitSupport [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype κ] (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (tau : ℝ) :
    Finset γ :=
  Finset.univ.filter fun t ↦ tau ≤ corrInitScore G A y t

theorem corrInitScore_nonneg [Fintype ι] [DecidableEq ι] [Fintype κ] (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (t : γ) :
    0 ≤ corrInitScore G A y t := by
  rw [corrInitScore_def]
  exact div_nonneg (norm_nonneg _) (mul_nonneg (groupFrobeniusNorm_nonneg G A t) (norm_nonneg y))

/-- By Cauchy–Schwarz, the correlation-test initialization score is at most `1`. -/
theorem corrInitScore_le_one [Fintype ι] [DecidableEq ι] [Fintype κ] (G : γ → Finset ι)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (t : γ) :
    corrInitScore G A y t ≤ 1 := by
  rw [corrInitScore_def]
  by_cases hden : groupFrobeniusNorm G A t * ‖y‖ = 0
  · simp [hden]
  · have hpos : 0 < groupFrobeniusNorm G A t * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (groupFrobeniusNorm_nonneg G A t) (norm_nonneg y)) (Ne.symm hden)
    rw [div_le_one hpos, ← sq_le_sq₀ (norm_nonneg _) hpos.le, mul_pow]
    rw [norm_sq_groupSlice, groupFrobeniusNorm_def,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hinner : A.adjoint y i = ⟪y, A e⟫_ℝ := by
      have hlhs : ⟪A.adjoint y, e⟫_ℝ = A.adjoint y i := by
        rw [PiLp.inner_apply, Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [← hlhs, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [hinner]
    change ⟪y, A e⟫_ℝ ^ 2 ≤ ‖A e‖ ^ 2 * ‖y‖ ^ 2
    rw [mul_comm, ← mul_pow, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg y) (norm_nonneg (A e)))).mpr
      (abs_real_inner_le_norm y (A e))

end AdaDROPSAlgorithm

section MonotoneStabilization

/-- Any monotone sequence of finsets in a finite universe stabilizes in finitely many steps. -/
theorem exists_stabilization_of_monotone_finset {γ : Type*} [Finite γ]
    {I : ℕ → Finset γ} (hmono : ∀ k : ℕ, I k ⊆ I (k + 1)) :
    ∃ K : ℕ, ∀ k ≥ K, I k = I K := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  let Mset : Finset ℕ :=
    (Finset.range (Fintype.card γ + 1)).filter fun m ↦ ∃ k : ℕ, (I k).card = m
  have hne : Mset.Nonempty := by
    refine ⟨(I 0).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨0, rfl⟩⟩⟩
    exact Nat.lt_succ_of_le (Finset.card_le_univ (I 0))
  obtain ⟨K, hK⟩ := (Finset.mem_filter.mp (Mset.max'_mem hne)).2
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsub : I K ⊆ I k := by
    induction hk with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  have hle : (I k).card ≤ Mset.max' hne := by
    refine Finset.le_max' Mset (I k).card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨k,
      rfl⟩⟩)
    exact Nat.lt_succ_of_le (Finset.card_le_univ (I k))
  exact (Finset.eq_of_subset_of_card_le hsub (hK ▸ hle)).symm

/-- Every AdaDROPS support sequence stabilizes to a fixed set $\overline{\mathcal{I}}_x$
in finitely many steps. -/
theorem adaDrops_support_stabilizes {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ] {G : γ → Finset ι} {w : γ → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} {y : EuclideanSpace ℝ κ} {lam : ℝ}
    {opt : AdaDropsOption} {x : ℕ → EuclideanSpace ℝ ι} {I : ℕ → Finset γ}
    (htraj : IsAdaDropsTrajectory G w A y lam opt x I) :
    ∃ IBar : Finset γ, ∃ K : ℕ, ∀ k ≥ K, I k = IBar := by
  have hmono : ∀ k : ℕ, I k ⊆ I (k + 1) := fun k ↦ by
    rw [htraj.support_update k]
    exact subset_adaDropsNextSupport G w opt (I k) _
  obtain ⟨K, hK⟩ := exists_stabilization_of_monotone_finset hmono
  exact ⟨I K, K, hK⟩

end MonotoneStabilization

section DualNormBound

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Link inequality for the minimal-norm solution $\widehat{u}_{\min}$ on inactive groups
$t \notin I$: $\|(\widehat{u}_{\min})_{J_t}\| \le \|\beta_{G_t}\| / w_t$. -/
theorem norm_liftedBlock_uHatMin_le {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, 0 < w s) {I : Finset γ}
    (beta : EuclideanSpace ℝ ι) {t : γ} (ht : t ∉ I) :
    ‖liftedBlock G (uHatMin G w I beta) t‖ ≤ ‖groupSlice G beta t‖ / w t := by
  have hwne : ∀ s : γ, w s ≠ 0 := fun s ↦ (hw s).ne'
  have hsq : ‖liftedBlock G (uHatMin G w I beta) t‖ ^ 2 ≤ (‖groupSlice G beta t‖ / w t) ^ 2 := by
    rw [div_pow, div_eq_mul_inv, EuclideanSpace.norm_sq_eq, norm_sq_groupSlice]
    simp only [Real.norm_eq_abs, sq_abs, liftedBlock_apply, uHatMin_def, effLiftOp_apply,
      groupOf_mk, coordOf_mk, ht, false_and, ↓reduceIte]
    change (∑ i : G t, (w t *
      ((Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta) i.1)) ^ 2) ≤ _
    have hinv : ∀ i : ι,
        (Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta) i =
          beta i / effGramDiag G w I i := fun i ↦ by
      change (((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ *ᵥ beta) i = _
      exact effLiftMatrix_gram_inv_apply hcov hwne I beta i
    simp_rw [hinv]
    rw [Finset.sum_coe_sort (G t) fun i ↦ (w t * (beta i / effGramDiag G w I i)) ^ 2,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_not : i ∉ extCoordSupp G I := by
      rw [mem_extCoordSupp_iff]
      push Not
      exact ⟨t, hi, ht⟩
    have hdiag_ge : (w t) ^ 2 ≤ effGramDiag G w I i := by
      rw [effGramDiag_def, ite_eq_right (fun h ↦ absurd h hi_not), Finset.sum_filter]
      exact Finset.single_le_sum (fun s _ ↦ by split_ifs <;> positivity)
        (Finset.mem_univ t) |>.trans_eq'
        (by simp [ht, hi])
    have hwt_pos : 0 < w t := hw t
    have hdiag_pos : 0 < effGramDiag G w I i := lt_of_lt_of_le (sq_pos_of_pos hwt_pos) hdiag_ge
    have hratio : (w t / effGramDiag G w I i) ^ 2 ≤ ((w t) ^ 2)⁻¹ := by
      rw [div_pow, inv_eq_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hdiag_pos) (sq_pos_of_pos hwt_pos)]
      calc (w t) ^ 2 * (w t) ^ 2 ≤ (w t) ^ 2 * effGramDiag G w I i :=
            mul_le_mul_of_nonneg_left hdiag_ge (sq_nonneg _)
        _ ≤ effGramDiag G w I i * effGramDiag G w I i :=
            mul_le_mul_of_nonneg_right hdiag_ge hdiag_pos.le
        _ = 1 * (effGramDiag G w I i) ^ 2 := by ring
    calc (w t * (beta i / effGramDiag G w I i)) ^ 2
        = (w t / effGramDiag G w I i) ^ 2 * (beta i) ^ 2 := by ring
      _ ≤ ((w t) ^ 2)⁻¹ * (beta i) ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = (beta i) ^ 2 * ((w t) ^ 2)⁻¹ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (hw t).le)).mp hsq

/-- Finite-step strict inequality: if `t` is not selected by `adaDropsNextSupport`, then
$\|(\widehat{u}_{\min})_{J_t}\| < 1$ under both Option I and Option II. -/
theorem norm_liftedBlock_uHatMin_lt_one_of_notMem_nextSupport {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, 0 < w s) {opt : AdaDropsOption}
    {I : Finset γ} {beta : EuclideanSpace ℝ ι} {t : γ}
    (ht : t ∉ adaDropsNextSupport G w opt I beta) :
    ‖liftedBlock G (uHatMin G w I beta) t‖ < 1 := by
  cases opt with
  | lassoOption =>
    rw [adaDropsNextSupport_lassoOption, Finset.mem_union, Finset.mem_filter, not_or] at ht
    have htI : t ∉ I := ht.1
    have hbeta : ‖groupSlice G beta t‖ < w t := by
      have h2 := ht.2
      simp only [Finset.mem_univ, true_and, not_le] at h2
      exact h2
    calc ‖liftedBlock G (uHatMin G w I beta) t‖
        ≤ ‖groupSlice G beta t‖ / w t := norm_liftedBlock_uHatMin_le hcov hw beta htI
      _ < 1 := (div_lt_one (hw t)).mpr hbeta
  | ognOption =>
    rw [adaDropsNextSupport_ognOption, Finset.mem_union, Finset.mem_filter, not_or] at ht
    have h2 := ht.2
    simp only [Finset.mem_univ, true_and, not_le] at h2
    exact h2

/-- Continuity of the block norm $z \mapsto \|(\widehat{u}_{\min}(I, \beta(z)))_{J_t}\|$. -/
@[continuity, fun_prop]
theorem continuous_norm_liftedBlock_uHatMin_lassoCert [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (I : Finset γ) (t : γ) :
    Continuous fun z : EuclideanSpace ℝ ι ↦
      ‖liftedBlock G (uHatMin G w I (lassoCert A y lam z)) t‖ := by
  have hcert : Continuous fun z : EuclideanSpace ℝ ι ↦ lassoCert A y lam z := by
    simp only [lassoCert_def]
    fun_prop
  have hu : Continuous fun beta : EuclideanSpace ℝ ι ↦ uHatMin G w I beta := by
    simp only [uHatMin_def]
    have hlin : Continuous
        (Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
      LinearMap.continuous_of_finiteDimensional _
    exact (effLiftOp G w I).continuous.comp hlin
  have hblk : Continuous fun u : EuclideanSpace ℝ (LiftedIdx G) ↦ liftedBlock G u t := by
    simp_rw [liftedBlock_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i : G t ↦
        (continuous_apply (⟨t, i⟩ : LiftedIdx G)).comp (PiLp.continuous_ofLp 2 _))
  exact continuous_norm.comp (hblk.comp (hu.comp hcert))

/-- Stabilized-step strict bound: if $I_{K+1} = I_K = \overline{\mathcal{I}}_x$ and
$x^{(K+1)} = \tilde{x}$,
  then $\|(\bar{u})_{J_t}\| < 1$ for every $t \notin \overline{\mathcal{I}}_x$. -/
theorem norm_liftedBlock_uHatMin_lt_one_of_stabilized_step [Fintype κ] {G : γ → Finset ι}
    {w : γ → ℝ} (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, 0 < w s)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} {y : EuclideanSpace ℝ κ} {lam : ℝ}
    {opt : AdaDropsOption} {x : ℕ → EuclideanSpace ℝ ι} {I : ℕ → Finset γ}
    {IBar : Finset γ} {tildeX : EuclideanSpace ℝ ι} {K : ℕ}
    (htraj : IsAdaDropsTrajectory G w A y lam opt x I)
    (hK0 : I K = IBar) (hK1 : I (K + 1) = IBar) (hxK : x (K + 1) = tildeX)
    {t : γ} (ht : t ∉ IBar) :
    ‖liftedBlock G (uHatMin G w IBar (lassoCert A y lam tildeX)) t‖ < 1 := by
  have hupd := htraj.support_update K
  rw [hK0, hK1, hxK] at hupd
  exact norm_liftedBlock_uHatMin_lt_one_of_notMem_nextSupport hcov hw (hupd ▸ ht)

/-- Inactive-group dual norm bound: for a convergent AdaDROPS
trajectory stabilizing at $\overline{\mathcal{I}}_x$, the minimal-norm solution $\bar{u}$
satisfies $\|\bar{u}_{J_t}\| \le 1$ for every $t \notin \overline{\mathcal{I}}_x$. -/
theorem uHatMin_inactive_norm_le_one [Fintype κ] {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, 0 < w s)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} {y : EuclideanSpace ℝ κ} {lam : ℝ}
    {opt : AdaDropsOption} {x : ℕ → EuclideanSpace ℝ ι} {I : ℕ → Finset γ}
    {IBar : Finset γ} {K : ℕ} {tildeX : EuclideanSpace ℝ ι}
    (htraj : IsAdaDropsTrajectory G w A y lam opt x I)
    (hstab : ∀ k ≥ K, I k = IBar) (hconv : Tendsto x atTop (𝓝 tildeX))
    {t : γ} (ht : t ∉ IBar) :
    ‖liftedBlock G (uHatMin G w IBar (lassoCert A y lam tildeX)) t‖ ≤ 1 := by
  have hcont := continuous_norm_liftedBlock_uHatMin_lassoCert G w A y lam IBar t
  have hlim : Tendsto
      (fun k ↦ ‖liftedBlock G (uHatMin G w IBar (lassoCert A y lam (x (k + 1)))) t‖)
      atTop (𝓝 ‖liftedBlock G (uHatMin G w IBar (lassoCert A y lam tildeX)) t‖) :=
    (hcont.continuousAt.tendsto).comp (hconv.comp (tendsto_add_atTop_nat 1))
  refine le_of_tendsto hlim ?_
  rw [eventually_atTop]
  refine ⟨K, fun k hk ↦ ?_⟩
  have hupd := htraj.support_update k
  rw [hstab k hk, hstab (k + 1) (Nat.le_succ_of_le hk)] at hupd
  exact (norm_liftedBlock_uHatMin_lt_one_of_notMem_nextSupport hcov hw (hupd ▸ ht)).le

end DualNormBound

section GlobalOptimality

variable {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Dual variable $\tilde{u}$ constructed in  (`main.tex:863-868`):
$\tilde{u}_{\bar{\mathcal{E}}_z} = (P_{\bar{\mathcal{T}}_L} u)_{\bar{\mathcal{E}}_z}$ and
$\tilde{u}_{\bar{\mathcal{E}}_z^c} = \bar{u}_{\bar{\mathcal{E}}_z^c}$. -/
def adaDropsDualU (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (u uBar : EuclideanSpace ℝ (LiftedIdx G)) : EuclideanSpace ℝ (LiftedIdx G) :=
  WithLp.toLp 2 fun k : LiftedIdx G ↦
    if k ∈ extGroupSupp G I then coordProj (extLiftedCoordSupp G w I) u k else uBar k

theorem adaDropsDualU_def (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (u uBar : EuclideanSpace ℝ (LiftedIdx G)) :
    adaDropsDualU G w I u uBar = WithLp.toLp 2 fun k : LiftedIdx G ↦
      if k ∈ extGroupSupp G I then coordProj (extLiftedCoordSupp G w I) u k else uBar k := by
  rfl

@[simp, grind =]
theorem adaDropsDualU_apply (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (u uBar : EuclideanSpace ℝ (LiftedIdx G)) (k : LiftedIdx G) :
    adaDropsDualU G w I u uBar k =
      if k ∈ extGroupSupp G I then coordProj (extLiftedCoordSupp G w I) u k else uBar k := by
  rfl

theorem coordProj_extGroup_adaDropsDualU (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (u uBar : EuclideanSpace ℝ (LiftedIdx G)) :
    coordProj (extGroupSupp G I) (adaDropsDualU G w I u uBar) =
      coordProj (extLiftedCoordSupp G w I) u := by
  ext k
  simp only [coordProj_apply, adaDropsDualU_apply]
  by_cases hkG : k ∈ extGroupSupp G I <;> by_cases hkL : k ∈ extLiftedCoordSupp G w I
  · simp [hkG, hkL]
  · simp [hkG, hkL]
  · exact absurd (extLiftedCoordSupp_subset_extGroupSupp G w I hkL) hkG
  · simp [hkG, hkL]

theorem coordProj_extGroup_compl_adaDropsDualU (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (u uBar : EuclideanSpace ℝ (LiftedIdx G)) :
    coordProj (extGroupSupp G I)ᶜ (adaDropsDualU G w I u uBar) =
      coordProj (extGroupSupp G I)ᶜ uBar := by
  ext k
  simp only [coordProj_apply, Finset.mem_compl, adaDropsDualU_apply]
  by_cases hkG : k ∈ extGroupSupp G I <;> simp [hkG]

theorem adaDropsDualU_eq_add_proj (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (u uBar : EuclideanSpace ℝ (LiftedIdx G)) :
    adaDropsDualU G w I u uBar =
      coordProj (extLiftedCoordSupp G w I) u + coordProj (extGroupSupp G I)ᶜ uBar := by
  rw [← coordProj_extGroup_adaDropsDualU G w I u uBar,
    ← coordProj_extGroup_compl_adaDropsDualU G w I u uBar]
  ext k
  simp only [PiLp.add_apply, coordProj_apply, Finset.mem_compl]
  by_cases hk : k ∈ extGroupSupp G I <;> simp [hk]

/-- Adjoint identity $L^\top \widehat{u}_{\min}(I, \beta) = \beta$. -/
theorem liftOp_adjoint_uHatMin {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, w s ≠ 0) (I : Finset γ)
    (beta : EuclideanSpace ℝ ι) :
    (liftOp G w).adjoint (uHatMin G w I beta) = beta := by
  ext i
  rw [uHatMin_def, ← ContinuousLinearMap.comp_apply, liftOp_adjoint_comp_effLiftOp,
    ContinuousLinearMap.comp_apply, effLiftOp_adjoint_effLiftOp_apply]
  have hinv :
      (Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta) i =
        beta i / effGramDiag G w I i := by
    change (((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ *ᵥ beta) i = _
    exact effLiftMatrix_gram_inv_apply hcov hw I beta i
  rw [hinv, mul_div_cancel₀ _ (effGramDiag_pos hcov hw I i).ne']

/-- Vanishing of $P_{\mathcal{T}_x(I)^\bot} L^\top P_{\mathcal{T}_z(I)} \widehat{u}_{\min}$. -/
theorem coordProj_extCoord_compl_liftOp_adjoint_extGroup_uHatMin (G : γ → Finset ι) (w : γ → ℝ)
    (I : Finset γ) (beta : EuclideanSpace ℝ ι) :
    coordProj (extCoordSupp G I)ᶜ
        ((liftOp G w).adjoint (coordProj (extGroupSupp G I) (uHatMin G w I beta))) = 0 := by
  let v := Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta
  have hPz : coordProj (extGroupSupp G I) (uHatMin G w I beta) =
      coordProj (extGroupSupp G I) (liftOp G w (coordProj (extCoordSupp G I) v)) := by
    ext k
    simp only [uHatMin_def, coordProj_apply, effLiftOp_apply, liftOp_apply]
    by_cases hk : k ∈ extGroupSupp G I
    · rw [mem_extGroupSupp_iff] at hk
      by_cases hc : coordOf k ∈ extCoordSupp G I <;> simp [hk, hc, v]
    · simp [hk]
  rw [hPz]
  ext i
  simp only [coordProj_apply, Finset.mem_compl, PiLp.zero_apply]
  by_cases hi : i ∈ extCoordSupp G I
  · simp [hi]
  · simp only [hi, not_false_eq_true, ↓reduceIte]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_assoc, liftOp_adjoint_coordProj_extGroup_liftOp_apply]
    simp [hi]

/-- Dual feasibility equality $L^\top \tilde{u} = \tilde{\beta}$ (`main.tex:871-885`). -/
theorem liftOp_adjoint_adaDropsDualU {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, 0 < w s) (IBar : Finset γ)
    {beta : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hproj : coordProj (extCoordSupp G IBar) beta =
      coordProj (extCoordSupp G IBar) ((liftOp G w).adjoint u)) :
    (liftOp G w).adjoint (adaDropsDualU G w IBar u (uHatMin G w IBar beta)) = beta := by
  let uBar := uHatMin G w IBar beta
  have hu_eq : adaDropsDualU G w IBar u uBar =
      coordProj (extLiftedCoordSupp G w IBar) u + coordProj (extGroupSupp G IBar)ᶜ uBar :=
    adaDropsDualU_eq_add_proj G w IBar u uBar
  rw [hu_eq, map_add]
  have hT1 : coordProj (extCoordSupp G IBar)
      ((liftOp G w).adjoint (coordProj (extLiftedCoordSupp G w IBar) u) +
        (liftOp G w).adjoint (coordProj (extGroupSupp G IBar)ᶜ uBar)) =
      coordProj (extCoordSupp G IBar) beta := by
    rw [map_add]
    have h1 : coordProj (extCoordSupp G IBar)
        ((liftOp G w).adjoint (coordProj (extLiftedCoordSupp G w IBar) u)) =
        coordProj (extCoordSupp G IBar) beta := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_assoc, coordProj_extCoord_comp_liftOp_adjoint_extLifted,
        ContinuousLinearMap.comp_apply, ← hproj]
    have h2 : coordProj (extCoordSupp G IBar)
        ((liftOp G w).adjoint (coordProj (extGroupSupp G IBar)ᶜ uBar)) = 0 := by
      have hcomp := congrArg (fun f ↦ f uBar)
        (coordProj_extCoord_comp_liftOp_adjoint_extGroup G w IBar)
      simp only [ContinuousLinearMap.comp_apply] at hcomp
      rw [coordProj_compl, sub_apply, ContinuousLinearMap.id_apply, map_sub, map_sub, hcomp,
        sub_self]
    rw [h1, h2, add_zero]
  have hT2 : coordProj (extCoordSupp G IBar)ᶜ
      ((liftOp G w).adjoint (coordProj (extLiftedCoordSupp G w IBar) u) +
        (liftOp G w).adjoint (coordProj (extGroupSupp G IBar)ᶜ uBar)) =
      coordProj (extCoordSupp G IBar)ᶜ beta := by
    rw [map_add]
    have h1 : coordProj (extCoordSupp G IBar)ᶜ
        ((liftOp G w).adjoint (coordProj (extLiftedCoordSupp G w IBar) u)) = 0 := by
      have hadj := congrArg ContinuousLinearMap.adjoint
        (coordProj_extLifted_comp_liftOp_coordProj_compl G w IBar)
      simp only [ContinuousLinearMap.adjoint_comp, coordProj_adjoint, map_zero] at hadj
      exact congrArg (fun f ↦ f u) hadj
    have h2 : coordProj (extCoordSupp G IBar)ᶜ
        ((liftOp G w).adjoint (coordProj (extGroupSupp G IBar)ᶜ uBar)) =
        coordProj (extCoordSupp G IBar)ᶜ beta := by
      rw [coordProj_compl (extGroupSupp G IBar), sub_apply, ContinuousLinearMap.id_apply, map_sub,
        map_sub, liftOp_adjoint_uHatMin hcov (fun s ↦ (hw s).ne') IBar beta,
        coordProj_extCoord_compl_liftOp_adjoint_extGroup_uHatMin, sub_zero]
    rw [h1, h2, zero_add]
  ext i
  by_cases hi : i ∈ extCoordSupp G IBar
  · have h := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hT1
    simpa [coordProj_apply, hi] using h
  · have h := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hT2
    simpa [coordProj_apply, hi] using h

/-- Subdifferential membership $\tilde{u} \in \partial \|L \tilde{x}\|_{1,2}$
(`main.tex:887-899`). -/
theorem adaDropsDualU_mem_subdifferential {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s : γ, 0 < w s)
    (IBar : Finset γ) {tildeX : EuclideanSpace ℝ ι}
    (hx_sub : tildeX ∈ coordSubspace (extCoordSupp G IBar))
    {u uBar : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w tildeX))
    (huBar_bd : ∀ t ∉ IBar, ‖liftedBlock G uBar t‖ ≤ 1) :
    adaDropsDualU G w IBar u uBar ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w tildeX) := by
  rw [mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw tildeX] at hu ⊢
  refine ⟨fun t ↦ ?_, fun t htx ↦ ?_⟩
  · by_cases ht : t ∈ IBar
    · have hnorm_le : ‖liftedBlock G (adaDropsDualU G w IBar u uBar) t‖ ≤ ‖liftedBlock G u t‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_liftedBlock, norm_sq_liftedBlock]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [mem_liftedGroup_iff] at hk
        have hkG : k ∈ extGroupSupp G IBar := mem_extGroupSupp_iff.mpr (hk ▸ ht)
        simp only [adaDropsDualU_apply, hkG, ↓reduceIte, coordProj_apply]
        split_ifs <;> simp [sq_nonneg]
      exact hnorm_le.trans (hu.1 t)
    · have hblk : liftedBlock G (adaDropsDualU G w IBar u uBar) t = liftedBlock G uBar t := by
        ext ⟨i, hi⟩
        have hkG : (⟨t, ⟨i, hi⟩⟩ : LiftedIdx G) ∉ extGroupSupp G IBar := by
          rw [mem_extGroupSupp_iff, groupOf_mk]
          exact ht
        simp [liftedBlock_apply, adaDropsDualU_apply, hkG]
      rw [hblk]
      exact huBar_bd t ht
  · have htI : t ∈ IBar := by
      by_contra hnt
      apply htx
      rw [groupSlice_eq_zero_iff]
      intro i hi
      refine (mem_coordSubspace_iff.mp hx_sub) i ?_
      rw [mem_extCoordSupp_iff]
      push Not
      exact ⟨t, hi, hnt⟩
    have hu_eq := hu.2 t htx
    ext ⟨i, hi⟩
    have hkG : (⟨t, ⟨i, hi⟩⟩ : LiftedIdx G) ∈ extGroupSupp G IBar := by
      rw [mem_extGroupSupp_iff, groupOf_mk]
      exact htI
    simp only [liftedBlock_apply, adaDropsDualU_apply, hkG, ↓reduceIte, coordProj_apply,
      PiLp.smul_apply, smul_eq_mul, groupSlice_apply]
    have hpt := congrArg (fun v : EuclideanSpace ℝ (G t) ↦ v ⟨i, hi⟩) hu_eq
    simp only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply] at hpt
    by_cases hxi : tildeX i = 0
    · split_ifs <;> simp [hpt, hxi]
    · have hiE : i ∈ extCoordSupp G IBar := by
        by_contra hni
        exact hxi ((mem_coordSubspace_iff.mp hx_sub) i hni)
      have hkL : (⟨t, ⟨i, hi⟩⟩ : LiftedIdx G) ∈ extLiftedCoordSupp G w IBar := by
        rw [mem_extLiftedCoordSupp_iff (fun s ↦ (hw s).ne'), coordOf_mk]
        exact hiE
      simp [hkL, hpt]

/-- Global optimality criterion: any $\tilde{x} \in \mathcal{T}_x(\overline{\mathcal{I}}_x)$
minimizing the restricted problem $\overline{\Phi}$ whose minimal-norm certificate $\bar{u}$
satisfies $\|\bar{u}_{J_t}\| \le 1$ on $\overline{\mathcal{I}}_x^c$ is a global minimizer of the
original overlapping group LASSO problem. -/
theorem isMinOn_groupLassoObj_of_restricted_min [Fintype κ] {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, 0 < w s)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) (IBar : Finset γ) {tildeX : EuclideanSpace ℝ ι}
    (hx_sub : tildeX ∈ coordSubspace (extCoordSupp G IBar))
    (hmin_res : IsMinOn (restrictedGroupLassoObj G w A y lam IBar) Set.univ tildeX)
    (huBar_bd : ∀ t ∉ IBar,
      ‖liftedBlock G (uHatMin G w IBar (lassoCert A y lam tildeX)) t‖ ≤ 1) :
    IsMinOn (groupLassoObj G w A y lam) Set.univ tildeX := by
  have hw0 : ∀ s : γ, 0 ≤ w s := fun s ↦ (hw s).le
  obtain ⟨u, hu_sub, hu_proj⟩ :=
    (isMinOn_restrictedGroupLassoObj_iff G hw0 A y hlam IBar hx_sub).mp hmin_res
  let tildeBeta := lassoCert A y lam tildeX
  let uBar := uHatMin G w IBar tildeBeta
  let tildeU := adaDropsDualU G w IBar u uBar
  rw [isMinOn_groupLassoObj_iff_exists_lifted_subgrad G hw0 A y hlam tildeX]
  refine ⟨tildeU, ?_, ?_⟩
  · exact adaDropsDualU_mem_subdifferential hw IBar hx_sub hu_sub huBar_bd
  · exact liftOp_adjoint_adaDropsDualU hcov hw IBar hu_proj

/-- Global optimality of AdaDROPS (, `main.tex:833-836`): if an AdaDROPS
trajectory converges to a minimizer $\tilde{x}$ of the stabilized restricted problem
$\overline{\Phi}$, then $\tilde{x}$ is a global minimizer of the original problem
. -/
theorem adaDrops_global_optimality [Fintype κ] {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, 0 < w s)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} {y : EuclideanSpace ℝ κ}
    {lam : ℝ} (hlam : 0 < lam) {opt : AdaDropsOption} {x : ℕ → EuclideanSpace ℝ ι}
    {I : ℕ → Finset γ} {IBar : Finset γ} {K : ℕ} {tildeX : EuclideanSpace ℝ ι}
    (htraj : IsAdaDropsTrajectory G w A y lam opt x I)
    (hstab : ∀ k ≥ K, I k = IBar) (hconv : Tendsto x atTop (𝓝 tildeX))
    (hmin_res : IsMinOn (restrictedGroupLassoObj G w A y lam IBar) Set.univ tildeX) :
    IsMinOn (groupLassoObj G w A y lam) Set.univ tildeX := by
  have hx_sub : tildeX ∈ coordSubspace (extCoordSupp G IBar) := by
    have hclosed : IsClosed (coordSubspace (extCoordSupp G IBar) : Set (EuclideanSpace ℝ ι)) := by
      have hker : (coordSubspace (extCoordSupp G IBar) : Set (EuclideanSpace ℝ ι)) =
          {z | coordProj (extCoordSupp G IBar) z - z = 0} := by
        ext z
        simp [sub_eq_zero, coordProj_eq_self_iff]
      rw [hker]
      exact isClosed_eq ((coordProj (extCoordSupp G IBar)).continuous.sub continuous_id)
        continuous_const
    refine hclosed.mem_of_tendsto (hconv.comp (tendsto_add_atTop_nat 1)) ?_
    rw [eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    change x (k + 1) ∈ coordSubspace (extCoordSupp G IBar)
    simpa only [hstab k hk] using htraj.mem_subspace k
  have huBar_bd : ∀ t ∉ IBar,
      ‖liftedBlock G (uHatMin G w IBar (lassoCert A y lam tildeX)) t‖ ≤ 1 :=
    fun t ht ↦ uHatMin_inactive_norm_le_one hcov hw htraj hstab hconv ht
  exact isMinOn_groupLassoObj_of_restricted_min hcov hw A y hlam IBar hx_sub hmin_res huBar_bd

/-- End-to-end global optimality of AdaDROPS when each step solves the restricted problem
exactly and the iterates converge. -/
theorem adaDrops_global_optimality_of_exact_steps [Fintype κ] {G : γ → Finset ι} {w : γ → ℝ}
    (hcov : ∀ i : ι, ∃ s : γ, i ∈ G s) (hw : ∀ s : γ, 0 < w s)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} {y : EuclideanSpace ℝ κ}
    {lam : ℝ} (hlam : 0 < lam) {opt : AdaDropsOption} {x : ℕ → EuclideanSpace ℝ ι}
    {I : ℕ → Finset γ} {tildeX : EuclideanSpace ℝ ι}
    (htraj : IsAdaDropsTrajectory G w A y lam opt x I)
    (hmin_step : ∀ k : ℕ, IsMinOn (restrictedGroupLassoObj G w A y lam (I k)) Set.univ (x (k + 1)))
    (hconv : Tendsto x atTop (𝓝 tildeX)) :
    IsMinOn (groupLassoObj G w A y lam) Set.univ tildeX := by
  obtain ⟨IBar, K, hstab⟩ := adaDrops_support_stabilizes htraj
  have hmin_res := isMinOn_restrictedGroupLassoObj_of_tendsto G w A y lam hstab
    (fun k _ ↦ hmin_step k) hconv
  exact adaDrops_global_optimality hcov hw hlam htraj hstab hconv hmin_res

end GlobalOptimality

section NondegenerateWitness

/-- Concrete overlapping group structure $G_0 = \{0, 1\}$, $G_1 = \{1, 2\}$ on $\mathrm{Fin}\, 3$
for the non-degeneracy witness. -/
def witnessG : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}

private lemma witnessG_cov (i : Fin 3) : ∃ t : Fin 2, i ∈ witnessG t := by
  fin_cases i
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private lemma extCoordSupp_witnessG_empty : extCoordSupp witnessG ∅ = ∅ := by
  ext i
  simp only [mem_extCoordSupp_iff, Finset.notMem_empty, iff_false]
  fin_cases i
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 1 (by decide)

private lemma extCoordSupp_witnessG_singleton_zero : extCoordSupp witnessG {0} = {0} := by
  ext i
  rw [mem_extCoordSupp_iff, Finset.mem_singleton]
  fin_cases i
  · exact ⟨fun _ ↦ rfl, fun _ t ht ↦ by fin_cases t <;> simp_all [witnessG]⟩
  · exact ⟨fun h ↦ absurd (h 1 (by decide)) (by decide), by decide⟩
  · exact ⟨fun h ↦ absurd (h 1 (by decide)) (by decide), by decide⟩

/-- Non-degenerate joint-hypothesis witness for AdaDROPS on
overlapping groups $G_0 = \{0, 1\}, G_1 = \{1, 2\}$ in $\mathbb{R}^3$, exercising a nontrivial
support expansion $\emptyset \to \{0\} \subsetneq \{0, 1\}$ and working simultaneously for both
Option I and Option II. -/
theorem adaDrops_nondegenerate_witness (opt : AdaDropsOption) :
    let G := witnessG
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.id ℝ _
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 0]
    let lam : ℝ := 1
    let tildeX : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    (∀ i : Fin 3, ∃ t : Fin 2, i ∈ G t) ∧
    (∀ t : Fin 2, 0 < w t) ∧
    (0 < lam) ∧
    tildeX ≠ 0 ∧
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 3)) (I : ℕ → Finset (Fin 2)) (IBar : Finset (Fin 2)),
      IBar ≠ Finset.univ ∧
      IsAdaDropsTrajectory G w A y lam opt x I ∧
      (∀ k ≥ 1, I k = IBar) ∧
      Tendsto x atTop (𝓝 tildeX) ∧
      (∀ k : ℕ, IsMinOn (restrictedGroupLassoObj G w A y lam (I k)) Set.univ (x (k + 1))) ∧
      IsMinOn (groupLassoObj G w A y lam) Set.univ tildeX := by
  intro G w A y lam tildeX
  have hw : ∀ t : Fin 2, 0 < w t := fun _ ↦ zero_lt_one
  have hlam : 0 < lam := zero_lt_one
  have hx_ne : tildeX ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [tildeX] at h0
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ if k ≤ 1 then 0 else tildeX
  let I : ℕ → Finset (Fin 2) := fun k ↦ if k = 0 then ∅ else {0}
  let IBar : Finset (Fin 2) := {0}
  have hIBar_ne : IBar ≠ Finset.univ := by decide
  have hstab : ∀ k ≥ 1, I k = IBar := fun k hk ↦ by
    simp [I, IBar, Nat.ne_of_gt hk]
  have hconv : Tendsto x atTop (𝓝 tildeX) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_
    simp [x, show ¬(k ≤ 1) by omega]
  have hmem : ∀ k : ℕ, x (k + 1) ∈ coordSubspace (extCoordSupp G (I k)) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [x]
    · simp only [x, I, hk, ↓reduceIte, show ¬(k + 1 ≤ 1) by omega]
      rw [show G = witnessG from rfl, extCoordSupp_witnessG_singleton_zero, mem_coordSubspace_iff]
      intro i hi
      fin_cases i
      · simp at hi
      · simp [tildeX]
      · simp [tildeX]
  have hmin0 : IsMinOn (restrictedGroupLassoObj G w A y lam ∅) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro z
    have hp : coordProj (extCoordSupp G ∅) z = 0 := by
      ext i
      rw [show G = witnessG from rfl, extCoordSupp_witnessG_empty]
      simp
    have hp0 : coordProj (extCoordSupp G ∅) (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by simp
    simp only [restrictedGroupLassoObj_def, dataFidelity_def, restrictedDataOp_apply, hp, hp0]
    exact le_refl _
  have hmin1 : IsMinOn (restrictedGroupLassoObj G w A y lam {0}) Set.univ tildeX := by
    rw [isMinOn_univ_iff]
    intro z
    simp only [restrictedGroupLassoObj_def, dataFidelity_def, restrictedDataOp_apply,
      overlappingGroupNorm_def]
    rw [show G = witnessG from rfl, extCoordSupp_witnessG_singleton_zero]
    have h0 : coordProj {0} tildeX = tildeX := by
      ext i; fin_cases i <;> simp [coordProj_apply, tildeX]
    have hnorm_x : ‖A (coordProj {0} tildeX) - y‖ ^ 2 = 1 := by
      rw [h0, EuclideanSpace.norm_sq_eq]
      simp [A, tildeX, y, Fin.sum_univ_three]
      norm_num
    have hRx : ∑ t : Fin 2, w t * ‖groupSlice witnessG (coordProj {0} tildeX) t‖ = 2 := by
      rw [h0, Fin.sum_univ_two]
      have hs0 : ‖groupSlice witnessG tildeX 0‖ = 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_groupSlice]
        simp [witnessG, tildeX]
      have hs1 : ‖groupSlice witnessG tildeX 1‖ = 0 := by
        rw [norm_eq_zero, groupSlice_eq_zero_iff]
        intro i hi
        simp only [witnessG, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [tildeX]
      simp [w, hs0, hs1]
    have hnorm_z : ‖A (coordProj {0} z) - y‖ ^ 2 = (z 0 - 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [A, y, Fin.sum_univ_three, coordProj_apply]
    have hRz : ∑ t : Fin 2, w t * ‖groupSlice witnessG (coordProj {0} z) t‖ = |z 0| := by
      rw [Fin.sum_univ_two]
      have hs0 : ‖groupSlice witnessG (coordProj {0} z) 0‖ = |z 0| := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_groupSlice, sq_abs]
        simp [witnessG, coordProj_apply]
      have hs1 : ‖groupSlice witnessG (coordProj {0} z) 1‖ = 0 := by
        rw [norm_eq_zero, groupSlice_eq_zero_iff]
        intro i hi
        simp only [witnessG, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [coordProj_apply]
      simp [w, hs0, hs1]
    rw [hnorm_x, hRx, hnorm_z, hRz]
    simp only [lam, one_div, inv_one, one_mul]
    nlinarith [sq_nonneg (z 0 - 2), le_abs_self (z 0), neg_le_abs (z 0)]
  have hmin_step : ∀ k : ℕ,
      IsMinOn (restrictedGroupLassoObj G w A y lam (I k)) Set.univ (x (k + 1)) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simpa [x, I] using hmin0
    · simpa [x, I, hk, show ¬(k + 1 ≤ 1) by omega] using hmin1
  have hcert0 : lassoCert A y lam (0 : EuclideanSpace ℝ (Fin 3)) = y := by
    ext i; simp [lassoCert_def, A, lam, ContinuousLinearMap.adjoint_id]
  have hcert1 : lassoCert A y lam tildeX = WithLp.toLp 2 ![1, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [lassoCert_def, A, lam, tildeX, y, ContinuousLinearMap.adjoint_id]
    norm_num
  have hstep0 : adaDropsNextSupport G w opt ∅ y = {0} := by
    cases opt with
    | lassoOption =>
      rw [adaDropsNextSupport_lassoOption, Finset.empty_union]
      ext t
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      fin_cases t
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        have h3 : ‖groupSlice G y 0‖ = 3 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_groupSlice]
          simp [G, witnessG, y]
        simp [h3, w]
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        have h0 : ‖groupSlice G y 1‖ = 0 := by
          rw [norm_eq_zero, groupSlice_eq_zero_iff]
          intro i hi
          change i ∈ witnessG 1 at hi
          simp only [witnessG, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [y]
        simp [h0, w]
    | ognOption =>
      rw [adaDropsNextSupport_ognOption, Finset.empty_union]
      ext t
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      have hu : ∀ (i : Fin 3) (s : Fin 2) (hi : i ∈ G s),
          uHatMin G w ∅ y ⟨s, ⟨i, hi⟩⟩ = y i / effGramDiag G w ∅ i := fun i s hi ↦ by
        rw [uHatMin_def, effLiftOp_apply, groupOf_mk, coordOf_mk]
        have hinv : (Matrix.toEuclideanLin ((effLiftMatrix G w ∅)ᵀ * effLiftMatrix G w ∅)⁻¹ y) i =
            y i / effGramDiag G w ∅ i := by
          change (((effLiftMatrix G w ∅)ᵀ * effLiftMatrix G w ∅)⁻¹ *ᵥ y) i = _
          exact effLiftMatrix_gram_inv_apply witnessG_cov (fun s' ↦ (hw s').ne') ∅ y i
        simp only [Finset.notMem_empty, false_and, ↓reduceIte]
        change w s * _ = _
        rw [hinv]; simp [w]
      have hd0 : effGramDiag G w ∅ 0 = 1 := by
        have h0not : (0 : Fin 3) ∉ extCoordSupp G ∅ := by
          rw [show G = witnessG from rfl, extCoordSupp_witnessG_empty]
          exact Finset.notMem_empty _
        rw [effGramDiag_def, ite_eq_right (fun h ↦ absurd h h0not), Finset.sum_filter,
          Fin.sum_univ_two]
        simp [G, witnessG, w]
      fin_cases t
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        have hnorm : ‖liftedBlock G (uHatMin G w ∅ y) 0‖ = 3 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
          have hs : ∀ i : G 0, ‖liftedBlock G (uHatMin G w ∅ y) 0 i‖ ^ 2 = (y i.1) ^ 2 := by
            intro ⟨i, hi⟩
            simp only [liftedBlock_apply, Real.norm_eq_abs, sq_abs, hu i 0 hi]
            have hi01 : i = 0 ∨ i = 1 := by simpa [G, witnessG] using hi
            rcases hi01 with rfl | rfl
            · simp [hd0, y]
            · simp [y]
          have hsum : (∑ i : G 0, ‖liftedBlock G (uHatMin G w ∅ y) 0 i‖ ^ 2) =
              ∑ i : G 0, (y i.1) ^ 2 := Finset.sum_congr rfl fun i _ ↦ hs i
          rw [hsum, Finset.sum_coe_sort (G 0) fun i ↦ (y i) ^ 2]
          simp [G, witnessG, y]
        simp [hnorm]
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        have hnorm : ‖liftedBlock G (uHatMin G w ∅ y) 1‖ = 0 := by
          rw [norm_eq_zero]
          ext ⟨i, hi⟩
          simp only [liftedBlock_apply, PiLp.zero_apply, hu i 1 hi]
          have hi12 : i = 1 ∨ i = 2 := by simpa [G, witnessG] using hi
          rcases hi12 with rfl | rfl <;> simp [y]
        simp [hnorm]
  let beta1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hstep1 : adaDropsNextSupport G w opt {0} beta1 = {0} := by
    cases opt with
    | lassoOption =>
      rw [adaDropsNextSupport_lassoOption]
      ext t
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      fin_cases t
      · simp
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        have h0 : ‖groupSlice G beta1 1‖ = 0 := by
          rw [norm_eq_zero, groupSlice_eq_zero_iff]
          intro i hi
          change i ∈ witnessG 1 at hi
          simp only [witnessG, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [beta1]
        simp [h0, w]
    | ognOption =>
      rw [adaDropsNextSupport_ognOption]
      ext t
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      fin_cases t
      · simp
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        have h0 : ‖liftedBlock G (uHatMin G w {0} beta1) 1‖ = 0 := by
          rw [norm_eq_zero]
          ext ⟨i, hi⟩
          simp only [liftedBlock_apply, PiLp.zero_apply, uHatMin_def, effLiftOp_apply,
            groupOf_mk, coordOf_mk, Finset.mem_singleton]
          rw [ite_eq_right (fun h ↦ absurd h.1 (by decide))]
          have hinv : (Matrix.toEuclideanLin ((effLiftMatrix G w {0})ᵀ *
              effLiftMatrix G w {0})⁻¹ beta1) i =
              beta1 i / effGramDiag G w {0} i := by
            change (((effLiftMatrix G w {0})ᵀ * effLiftMatrix G w {0})⁻¹ *ᵥ beta1) i = _
            exact effLiftMatrix_gram_inv_apply witnessG_cov (fun s' ↦ (hw s').ne') {0} _ i
          change w 1 * _ = 0
          rw [hinv]
          have hi12 : i = 1 ∨ i = 2 := by simpa [G, witnessG] using hi
          rcases hi12 with rfl | rfl <;> simp [beta1]
        simp [h0]
  have htraj : IsAdaDropsTrajectory G w A y lam opt x I := by
    refine ⟨hmem, fun k ↦ ?_⟩
    by_cases hk : k = 0
    · subst hk; simp [x, I, hcert0, hstep0]
    · simp only [x, I, hk, ↓reduceIte, show ¬(k + 1 ≤ 1) by omega, hcert1]
      change {0} = adaDropsNextSupport G w opt {0} beta1
      exact hstep1.symm
  refine ⟨witnessG_cov, hw, hlam, hx_ne, x, I, IBar, hIBar_ne, htraj, hstab, hconv, hmin_step, ?_⟩
  exact adaDrops_global_optimality_of_exact_steps witnessG_cov hw hlam htraj hmin_step hconv

end NondegenerateWitness

end

end

end Papers.arxiv_2601_20697
