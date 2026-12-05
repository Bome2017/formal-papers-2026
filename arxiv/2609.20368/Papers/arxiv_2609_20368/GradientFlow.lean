module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Niederer, Christoph Hansknecht,
   Andreas Potschka, Ekaterina Kostina, "Constraint Qualifications and Gradient Flows for Block
   Vanishing Constraint Problems", arXiv:2609.20368, https://arxiv.org/abs/2609.20368. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20368.Defs
public import PaperLib.Optimization.NonlinearProgramming.VanishingConstraints.Stationarity

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Block Vanishing Constraint Problems: Vertical Form, Piecewise Gradient Flows, and Theorem 14

Section 3 of Niederer, Hansknecht, Potschka, and Kostina,
*Constraint Qualifications and Gradient Flows for Block Vanishing Constraint Problems*
(`arXiv:2609.20368`), proved under standard Lean axioms:

- **Vertical form `(MPBVCS)`** (`VerticalMPBVC`, `equalityResidual`, `IsFeasible`,
  `normalLagrangian`, `augmentedLagrangian`) and exact gradient identities at equality-feasible
  points (`gradient_augmentedLagrangian_x`, `gradient_augmentedLagrangian_s`,
  `gradient_augmentedLagrangian_y`).
- **Strong stationarity and stationarity residual** (`HasMPBVCSMultiplierSigns`,
  `IsStronglyStationaryMPBVCS`, `stationarityResidual`), linked via Moreau decomposition
  (`isStronglyStationaryMPBVCS_iff_exists_stationarityResidual_eq_zero`).
- **Convex branch decomposition** (`BranchSignature`, `upperBlockIndices`, `branchSlackSet`,
  `mem_branchSlackSet_iff`, `convex_branchSlackSet`, `isClosed_branchSlackSet`,
  `branchSlackSet_subset_feasibleSlacks`).
- **Piecewise projected gradient flow, switching strategy, reduced multipliers, and Theorem 14**
  (`primalFlow`, `slackFlow`, `dualFlow`, `switchSignature`, `mem_branchSlackSet_switchSignature`,
  `HasReducedMultipliers`, `IsZeroFlowPoint`, `PreservesBVCStructure`,
  `isStronglyStationaryMPBVCS_iff_isZeroFlowPoint_of_compatible`,
  `isStronglyStationaryMPBVCS_iff_exists_isZeroFlowPoint`), together with a concrete bi-active
  non-vacuity witness (`exists_biactive_stronglyStationary_and_zeroFlow_witness`).
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2609_20368

/-! ### 0. Private Box Normal-Cone and Cone-Projection Utilities -/

section BoxConeHelpers

private lemma mem_normalCone_extendedBox_iff {ι : Type*} [Fintype ι]
    {l u : ι → EReal} {x v : EuclideanSpace ℝ ι} (hx : x ∈ BoxProjection.extendedBox l u) :
    v ∈ Optimization.normalCone (BoxProjection.extendedBox l u) x ↔
      ∀ k, (l k < (x k : EReal) → 0 ≤ v k) ∧ ((x k : EReal) < u k → v k ≤ 0) := by
  classical
  rw [Optimization.mem_normalCone_iff]
  constructor
  · rintro ⟨_, hvi⟩ k
    constructor
    · intro hlt
      obtain ⟨r, hlr, hrlt⟩ : ∃ r : ℝ, l k ≤ (r : EReal) ∧ r < x k := by
        cases hlk : l k with
        | bot => exact ⟨x k - 1, bot_le, by linarith⟩
        | top => exact (not_top_lt (hlk ▸ hlt)).elim
        | coe a =>
          rw [hlk, EReal.coe_lt_coe_iff] at hlt
          exact ⟨a, le_rfl, hlt⟩
      let y : EuclideanSpace ℝ ι := x + (r - x k) • EuclideanSpace.single k (1 : ℝ)
      have hy : y ∈ BoxProjection.extendedBox l u := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          have hyj : y j = r := by simp [y]
          rw [BoxProjection.mem_extendedScalarInterval_iff, hyj]
          exact ⟨hlr, (EReal.coe_lt_coe_iff.mpr hrlt).le.trans (hx j).2⟩
        · have hyj : y j = x j := by simp [y, hjk]
          rw [hyj]; exact hx j
      have hle : ⟪v, y - x⟫_ℝ ≤ 0 := hvi y hy
      have hsub : y - x = (r - x k) • EuclideanSpace.single k (1 : ℝ) := by simp [y]
      rw [hsub, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
        conj_trivial] at hle
      nlinarith
    · intro hlt
      obtain ⟨r, hru, hlt_r⟩ : ∃ r : ℝ, (r : EReal) ≤ u k ∧ x k < r := by
        cases huk : u k with
        | bot => exact (not_lt_bot (huk ▸ hlt)).elim
        | top => exact ⟨x k + 1, le_top, by linarith⟩
        | coe b =>
          rw [huk, EReal.coe_lt_coe_iff] at hlt
          exact ⟨b, le_rfl, hlt⟩
      let y : EuclideanSpace ℝ ι := x + (r - x k) • EuclideanSpace.single k (1 : ℝ)
      have hy : y ∈ BoxProjection.extendedBox l u := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          have hyj : y j = r := by simp [y]
          rw [BoxProjection.mem_extendedScalarInterval_iff, hyj]
          exact ⟨(hx j).1.trans (EReal.coe_lt_coe_iff.mpr hlt_r).le, hru⟩
        · have hyj : y j = x j := by simp [y, hjk]
          rw [hyj]; exact hx j
      have hle : ⟪v, y - x⟫_ℝ ≤ 0 := hvi y hy
      have hsub : y - x = (r - x k) • EuclideanSpace.single k (1 : ℝ) := by simp [y]
      rw [hsub, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
        conj_trivial] at hle
      nlinarith
  · intro h
    refine ⟨hx, fun y hy ↦ ?_⟩
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rcases lt_trichotomy (y k) (x k) with hlt | heq | hgt
    · have hlx : l k < (x k : EReal) := (hy k).1.trans_lt (EReal.coe_lt_coe_iff.mpr hlt)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) ((h k).1 hlx)
    · simp [heq]
    · have hxu : (x k : EReal) < u k := (EReal.coe_lt_coe_iff.mpr hgt).trans_le (hy k).2
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) ((h k).2 hxu)

private lemma mem_polarCone_tangentConeAt_extendedBox_iff {ι : Type*} [Fintype ι]
    {l u : ι → EReal} {x v : EuclideanSpace ℝ ι} (hx : x ∈ BoxProjection.extendedBox l u) :
    v ∈ Optimization.polarCone (tangentConeAt ℝ≥0 (BoxProjection.extendedBox l u) x) ↔
      ∀ k, (l k < (x k : EReal) → 0 ≤ v k) ∧ ((x k : EReal) < u k → v k ≤ 0) := by
  rw [← Optimization.bouligandTangentCone_def,
    Optimization.polarCone_bouligandTangentCone_eq_normalCone
      (BoxProjection.convex_extendedBox l u) hx,
    mem_normalCone_extendedBox_iff hx]

private lemma metricProj_tangentConeAt_eq_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) (v : H) :
    Optimization.metricProj (tangentConeAt ℝ≥0 Ω x) v = 0 ↔
      v ∈ Optimization.polarCone (tangentConeAt ℝ≥0 Ω x) := by
  have hpg := Optimization.projectedGradient_eq_zero_iff hconv hx (-v)
  rw [Optimization.projectedGradient_def, neg_neg, Optimization.bouligandTangentCone_def,
    ← Optimization.polarCone_bouligandTangentCone_eq_normalCone hconv hx,
    Optimization.bouligandTangentCone_def] at hpg
  exact hpg

private lemma sub_metricProj_polarCone_tangentConeAt_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) (v : H) :
    v - Optimization.metricProj (Optimization.polarCone (tangentConeAt ℝ≥0 Ω x)) v =
      Optimization.metricProj (tangentConeAt ℝ≥0 Ω x) v := by
  have hadd := Optimization.add_polarCone_metricProj_eq_self
    ⟨0, Optimization.zero_mem_bouligandTangentCone hx⟩
    (Optimization.isClosed_bouligandTangentCone Ω x)
    (Optimization.convex_bouligandTangentCone hconv hx)
    (fun _ hc _ hd ↦ Optimization.smul_mem_bouligandTangentCone hconv hx hc hd) v
  rw [Optimization.bouligandTangentCone_def] at hadd
  exact sub_eq_of_eq_add hadd.symm

end BoxConeHelpers

/-! ### 1. Vertical Form `(MPBVCS)` and Augmented Lagrangian Calculus -/

/-- Slack vector space `ℝ^{n_H + n_H n_G}` indexed by `Fin nH ⊕ (Fin nH × Fin nG)`. -/
abbrev SlackVec (nH nG : ℕ) :=
  EuclideanSpace ℝ (Fin nH ⊕ (Fin nH × Fin nG))

/-- Dual multiplier space `ℝ^{n_Eq + n_H + n_H n_G}` for the equality constraints of `(MPBVCS)`. -/
abbrev DualVec (nEq nH nG : ℕ) :=
  EuclideanSpace ℝ (Fin nEq ⊕ (Fin nH ⊕ (Fin nH × Fin nG)))

/-- Vertical-form Mathematical Program with Blocks of Vanishing Constraints `(MPBVCS)`
(`eq:mpbvcs`), with primal box `𝒞 = [xL, xU]` and slack box `𝒞^s = [sL, sU]`. -/
@[ext]
structure VerticalMPBVC (n nEq nH nG : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint functions `g_k(x) = 0`. -/
  eqCon : Fin nEq → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Controlling constraint functions `H_i(x)`. -/
  controlCon : Fin nH → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Block vanishing constraint functions `G_{i,j}(x)`. -/
  vanishCon : Fin nH → Fin nG → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Extended-real primal lower bounds `x_l`. -/
  xL : Fin n → EReal
  /-- Extended-real primal upper bounds `x_u`. -/
  xU : Fin n → EReal
  /-- Extended-real slack lower bounds `s_l`. -/
  sL : (Fin nH ⊕ (Fin nH × Fin nG)) → EReal
  /-- Extended-real slack upper bounds `s_u`. -/
  sU : (Fin nH ⊕ (Fin nH × Fin nG)) → EReal

namespace VerticalMPBVC

section CoreDefs

variable {n nEq nH nG : ℕ}

/-- Primal box constraint set `𝒞 = {x | xL ≤ x ≤ xU}`. -/
def primalBox (V : VerticalMPBVC n nEq nH nG) : Set (EuclideanSpace ℝ (Fin n)) :=
  BoxProjection.extendedBox V.xL V.xU

theorem primalBox_def (V : VerticalMPBVC n nEq nH nG) :
    V.primalBox = BoxProjection.extendedBox V.xL V.xU := by rfl

@[simp]
theorem mem_primalBox_iff (V : VerticalMPBVC n nEq nH nG) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ V.primalBox ↔ ∀ k, V.xL k ≤ (x k : EReal) ∧ (x k : EReal) ≤ V.xU k := by rfl

/-- Slack box constraint set `𝒞^s = {s | sL ≤ s ≤ sU}`. -/
def slackBox (V : VerticalMPBVC n nEq nH nG) : Set (SlackVec nH nG) :=
  BoxProjection.extendedBox V.sL V.sU

theorem slackBox_def (V : VerticalMPBVC n nEq nH nG) :
    V.slackBox = BoxProjection.extendedBox V.sL V.sU := by rfl

@[simp]
theorem mem_slackBox_iff (V : VerticalMPBVC n nEq nH nG) {s : SlackVec nH nG} :
    s ∈ V.slackBox ↔ ∀ q, V.sL q ≤ (s q : EReal) ∧ (s q : EReal) ≤ V.sU q := by rfl

/-- Equality constraint residual `c(x, s) = (g(x), H(x) - s^H, G(x) - s^G)` of `(MPBVCS)`. -/
def equalityResidual (V : VerticalMPBVC n nEq nH nG) (x : EuclideanSpace ℝ (Fin n))
    (s : SlackVec nH nG) : DualVec nEq nH nG :=
  WithLp.toLp 2 (Sum.elim (fun k ↦ V.eqCon k x)
    (Sum.elim (fun i ↦ V.controlCon i x - s (Sum.inl i))
      (fun p ↦ V.vanishCon p.1 p.2 x - s (Sum.inr p))))

theorem equalityResidual_def (V : VerticalMPBVC n nEq nH nG) :
    V.equalityResidual = fun x s ↦ WithLp.toLp 2 (Sum.elim (fun k ↦ V.eqCon k x)
      (Sum.elim (fun i ↦ V.controlCon i x - s (Sum.inl i))
        (fun p ↦ V.vanishCon p.1 p.2 x - s (Sum.inr p)))) := by rfl

@[simp]
theorem equalityResidual_apply_inl (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (k : Fin nEq) :
    V.equalityResidual x s (Sum.inl k) = V.eqCon k x := by rfl

@[simp]
theorem equalityResidual_apply_inr_inl (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (i : Fin nH) :
    V.equalityResidual x s (Sum.inr (Sum.inl i)) = V.controlCon i x - s (Sum.inl i) := by rfl

@[simp]
theorem equalityResidual_apply_inr_inr (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (p : Fin nH × Fin nG) :
    V.equalityResidual x s (Sum.inr (Sum.inr p)) = V.vanishCon p.1 p.2 x - s (Sum.inr p) := by rfl

/-- Componentwise characterization of `V.equalityResidual x s = 0`. -/
theorem equalityResidual_eq_zero_iff (V : VerticalMPBVC n nEq nH nG)
    {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG} :
    V.equalityResidual x s = 0 ↔
      (∀ k, V.eqCon k x = 0) ∧ (∀ i, V.controlCon i x = s (Sum.inl i)) ∧
        (∀ i j, V.vanishCon i j x = s (Sum.inr (i, j))) := by
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hk := congrArg (fun v : DualVec nEq nH nG ↦ v (Sum.inl k)) h
      simpa using hk
    · have hi := congrArg (fun v : DualVec nEq nH nG ↦ v (Sum.inr (Sum.inl i))) h
      exact sub_eq_zero.mp (by simpa using hi)
    · have hij := congrArg (fun v : DualVec nEq nH nG ↦ v (Sum.inr (Sum.inr (i, j)))) h
      exact sub_eq_zero.mp (by simpa using hij)
  · rintro ⟨hEq, hH, hG⟩
    ext q
    rcases q with k | i | ⟨i, j⟩
    · simp [hEq k]
    · simp [hH i]
    · simp [hG i j]

/-- Feasibility predicate for the vertical-form problem `(MPBVCS)` (`eq:mpbvcs`). -/
def IsFeasible (V : VerticalMPBVC n nEq nH nG) (x : EuclideanSpace ℝ (Fin n))
    (s : SlackVec nH nG) : Prop :=
  x ∈ V.primalBox ∧ s ∈ V.slackBox ∧ V.equalityResidual x s = 0 ∧
    (∀ i, 0 ≤ s (Sum.inl i)) ∧ (∀ i j, 0 ≤ s (Sum.inr (i, j)) * s (Sum.inl i))

theorem isFeasible_def (V : VerticalMPBVC n nEq nH nG) (x : EuclideanSpace ℝ (Fin n))
    (s : SlackVec nH nG) :
    V.IsFeasible x s = (x ∈ V.primalBox ∧ s ∈ V.slackBox ∧ V.equalityResidual x s = 0 ∧
      (∀ i, 0 ≤ s (Sum.inl i)) ∧ (∀ i j, 0 ≤ s (Sum.inr (i, j)) * s (Sum.inl i))) := by rfl

@[simp]
theorem isFeasible_iff (V : VerticalMPBVC n nEq nH nG) (x : EuclideanSpace ℝ (Fin n))
    (s : SlackVec nH nG) :
    V.IsFeasible x s ↔ x ∈ V.primalBox ∧ s ∈ V.slackBox ∧ V.equalityResidual x s = 0 ∧
      (∀ i, 0 ≤ s (Sum.inl i)) ∧ (∀ i j, 0 ≤ s (Sum.inr (i, j)) * s (Sum.inl i)) := by rfl

/-- Normal Lagrangian `L(x, s, y) = f(x) + ⟪y, c(x, s)⟫` of `(MPBVCS)`. -/
noncomputable def normalLagrangian (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) : ℝ :=
  V.obj x + ⟪y, V.equalityResidual x s⟫_ℝ

theorem normalLagrangian_def (V : VerticalMPBVC n nEq nH nG) :
    V.normalLagrangian = fun x s y ↦ V.obj x + ⟪y, V.equalityResidual x s⟫_ℝ := by rfl

@[simp]
theorem normalLagrangian_apply (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    V.normalLagrangian x s y = V.obj x + ⟪y, V.equalityResidual x s⟫_ℝ := by rfl

/-- Augmented Lagrangian `L^ρ(x, s, y) = L(x, s, y) + (ρ / 2) * ‖c(x, s)‖^2`. -/
noncomputable def augmentedLagrangian (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) : ℝ :=
  V.normalLagrangian x s y + (ρ / 2) * ‖V.equalityResidual x s‖ ^ 2

theorem augmentedLagrangian_def (V : VerticalMPBVC n nEq nH nG) :
    V.augmentedLagrangian = fun ρ x s y ↦
      V.normalLagrangian x s y + (ρ / 2) * ‖V.equalityResidual x s‖ ^ 2 := by rfl

@[simp]
theorem augmentedLagrangian_apply (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    V.augmentedLagrangian ρ x s y =
      V.normalLagrangian x s y + (ρ / 2) * ‖V.equalityResidual x s‖ ^ 2 := by rfl

end CoreDefs

section LagrangianGradients

variable {n nEq nH nG : ℕ}

private lemma inner_dual_equalityResidual (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    ⟪y, V.equalityResidual x s⟫_ℝ =
      (∑ k, y (Sum.inl k) * V.eqCon k x) +
        (∑ i, y (Sum.inr (Sum.inl i)) * (V.controlCon i x - s (Sum.inl i))) +
        (∑ p : Fin nH × Fin nG,
          y (Sum.inr (Sum.inr p)) * (V.vanishCon p.1 p.2 x - s (Sum.inr p))) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    equalityResidual_apply_inl, equalityResidual_apply_inr_inl, equalityResidual_apply_inr_inr]
  simp_rw [mul_comm]
  ring

private lemma hasFDerivAt_norm_sq_equalityResidual_x (V : VerticalMPBVC n nEq nH nG)
    {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG} (hc : V.equalityResidual x s = 0)
    (hEq : ∀ k, DifferentiableAt ℝ (V.eqCon k) x)
    (hH : ∀ i, DifferentiableAt ℝ (V.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (V.vanishCon i j) x) :
    HasFDerivAt (fun z ↦ ‖V.equalityResidual z s‖ ^ 2)
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) x := by
  have heq : (fun z ↦ ‖V.equalityResidual z s‖ ^ 2) =
      fun z ↦ ∑ q, (V.equalityResidual z s q) ^ 2 := by
    ext z; exact EuclideanSpace.real_norm_sq_eq (V.equalityResidual z s)
  rw [heq]
  have hcomp : ∀ q, HasFDerivAt (fun z ↦ (V.equalityResidual z s q) ^ 2)
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) x := by
    intro q
    have hq0 : V.equalityResidual x s q = 0 := by rw [hc]; rfl
    have hdiff : DifferentiableAt ℝ (fun z ↦ V.equalityResidual z s q) x := by
      rcases q with k | i | ⟨i, j⟩
      · simpa using hEq k
      · simpa using (hH i).sub_const (s (Sum.inl i))
      · simpa using (hG i j).sub_const (s (Sum.inr (i, j)))
    simpa [hq0] using hdiff.hasFDerivAt.pow 2
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ hcomp q
  simpa using hsum

private lemma hasFDerivAt_normalLagrangian_x (V : VerticalMPBVC n nEq nH nG)
    {x : EuclideanSpace ℝ (Fin n)} (s : SlackVec nH nG) (y : DualVec nEq nH nG)
    (hf : DifferentiableAt ℝ V.obj x) (hEq : ∀ k, DifferentiableAt ℝ (V.eqCon k) x)
    (hH : ∀ i, DifferentiableAt ℝ (V.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (V.vanishCon i j) x) :
    HasFDerivAt (fun z ↦ V.normalLagrangian z s y)
      (fderiv ℝ V.obj x + (∑ k, y (Sum.inl k) • fderiv ℝ (V.eqCon k) x) +
        (∑ i, y (Sum.inr (Sum.inl i)) • fderiv ℝ (V.controlCon i) x) +
        (∑ p : Fin nH × Fin nG,
          y (Sum.inr (Sum.inr p)) • fderiv ℝ (V.vanishCon p.1 p.2) x)) x := by
  have hfun : (fun z ↦ V.normalLagrangian z s y) =
      fun z ↦ V.obj z + ((∑ k, y (Sum.inl k) * V.eqCon k z) +
        (∑ i, y (Sum.inr (Sum.inl i)) * (V.controlCon i z - s (Sum.inl i))) +
        (∑ p : Fin nH × Fin nG,
          y (Sum.inr (Sum.inr p)) * (V.vanishCon p.1 p.2 z - s (Sum.inr p)))) := by
    ext z; rw [normalLagrangian_apply, inner_dual_equalityResidual]
  rw [hfun]
  have h1 := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    (hEq k).hasFDerivAt.const_mul (y (Sum.inl k))
  have h2 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    ((hH i).hasFDerivAt.sub_const (s (Sum.inl i))).const_mul (y (Sum.inr (Sum.inl i)))
  have h3 := HasFDerivAt.fun_sum fun p (_ : p ∈ (Finset.univ : Finset (Fin nH × Fin nG))) ↦
    ((hG p.1 p.2).hasFDerivAt.sub_const (s (Sum.inr p))).const_mul (y (Sum.inr (Sum.inr p)))
  have hsum := hf.hasFDerivAt.fun_add ((h1.fun_add h2).fun_add h3)
  convert hsum using 1
  abel

/-- Gradient of `normalLagrangian` with respect to `x`. -/
theorem gradient_normalLagrangian_x (V : VerticalMPBVC n nEq nH nG)
    {x : EuclideanSpace ℝ (Fin n)} (s : SlackVec nH nG) (y : DualVec nEq nH nG)
    (hf : DifferentiableAt ℝ V.obj x) (hEq : ∀ k, DifferentiableAt ℝ (V.eqCon k) x)
    (hH : ∀ i, DifferentiableAt ℝ (V.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (V.vanishCon i j) x) :
    ∇ (fun z ↦ V.normalLagrangian z s y) x =
      ∇ V.obj x + (∑ k, y (Sum.inl k) • ∇ (V.eqCon k) x) +
        (∑ i, y (Sum.inr (Sum.inl i)) • ∇ (V.controlCon i) x) +
        (∑ p : Fin nH × Fin nG, y (Sum.inr (Sum.inr p)) • ∇ (V.vanishCon p.1 p.2) x) := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  have hdual : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ φ x) = fderiv ℝ φ x := fun φ ↦ by
    ext v; simp [gradient]
  simp only [map_add, map_sum, map_smul, hdual]
  exact (V.hasFDerivAt_normalLagrangian_x s y hf hEq hH hG).fderiv

/-- At an equality-feasible point `c(x, s) = 0`, `∇_x L^ρ(x, s, y) = ∇_x L(x, s, y)`. -/
theorem gradient_augmentedLagrangian_x_eq_normal (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG} (y : DualVec nEq nH nG)
    (hc : V.equalityResidual x s = 0)
    (hf : DifferentiableAt ℝ V.obj x) (hEq : ∀ k, DifferentiableAt ℝ (V.eqCon k) x)
    (hH : ∀ i, DifferentiableAt ℝ (V.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (V.vanishCon i j) x) :
    ∇ (fun z ↦ V.augmentedLagrangian ρ z s y) x = ∇ (fun z ↦ V.normalLagrangian z s y) x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  have hdual : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ φ x) = fderiv ℝ φ x := fun φ ↦ by
    ext v; simp [gradient]
  rw [hdual, hdual]
  have h1 := V.hasFDerivAt_normalLagrangian_x s y hf hEq hH hG
  have h2 := (V.hasFDerivAt_norm_sq_equalityResidual_x hc hEq hH hG).const_mul (ρ / 2)
  have haug : HasFDerivAt (fun z ↦ V.augmentedLagrangian ρ z s y)
      (fderiv ℝ (fun z ↦ V.normalLagrangian z s y) x) x := by
    rw [h1.fderiv]
    simpa [augmentedLagrangian_apply] using h1.fun_add h2
  exact haug.fderiv

/-- Exact formula for `∇_x L^ρ(x, s, y)` when `V.equalityResidual x s = 0`. -/
theorem gradient_augmentedLagrangian_x (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG} (y : DualVec nEq nH nG)
    (hc : V.equalityResidual x s = 0)
    (hf : DifferentiableAt ℝ V.obj x) (hEq : ∀ k, DifferentiableAt ℝ (V.eqCon k) x)
    (hH : ∀ i, DifferentiableAt ℝ (V.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (V.vanishCon i j) x) :
    ∇ (fun z ↦ V.augmentedLagrangian ρ z s y) x =
      ∇ V.obj x + (∑ k, y (Sum.inl k) • ∇ (V.eqCon k) x) +
        (∑ i, y (Sum.inr (Sum.inl i)) • ∇ (V.controlCon i) x) +
        (∑ p : Fin nH × Fin nG, y (Sum.inr (Sum.inr p)) • ∇ (V.vanishCon p.1 p.2) x) := by
  rw [V.gradient_augmentedLagrangian_x_eq_normal ρ y hc hf hEq hH hG,
    V.gradient_normalLagrangian_x s y hf hEq hH hG]

private lemma hasGradientAt_normalLagrangian_s (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    HasGradientAt (fun w ↦ V.normalLagrangian x w y)
      (-WithLp.toLp 2 (fun q ↦ y (Sum.inr q))) s := by
  have hfun : (fun w ↦ V.normalLagrangian x w y) =
      fun w ↦ (V.obj x + ⟪y, V.equalityResidual x 0⟫_ℝ) +
        ⟪-WithLp.toLp 2 (fun q ↦ y (Sum.inr q)), w⟫_ℝ := by
    ext w
    rw [normalLagrangian_apply, inner_dual_equalityResidual, inner_dual_equalityResidual]
    simp only [PiLp.inner_apply, PiLp.neg_apply, PiLp.zero_apply, RCLike.inner_apply,
      conj_trivial, Fintype.sum_sum_type, sub_zero, mul_neg, Finset.sum_neg_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm]
    ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hlin := (InnerProductSpace.toDual ℝ (SlackVec nH nG)
    (-WithLp.toLp 2 (fun q ↦ y (Sum.inr q)))).hasFDerivAt (x := s)
  have hadd := (hasFDerivAt_const (V.obj x + ⟪y, V.equalityResidual x 0⟫_ℝ) s).fun_add hlin
  simpa only [zero_add, InnerProductSpace.toDual_apply_apply] using hadd

/-- Gradient of `normalLagrangian` with respect to `s`: `∇_s L(x, s, y) = -(y^H, y^G)`. -/
theorem gradient_normalLagrangian_s (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    ∇ (fun w ↦ V.normalLagrangian x w y) s = -WithLp.toLp 2 (fun q ↦ y (Sum.inr q)) :=
  (V.hasGradientAt_normalLagrangian_s x s y).gradient

/-- At `c(x, s) = 0`, `∇_s L^ρ(x, s, y) = -(y^H, y^G)`. -/
theorem gradient_augmentedLagrangian_s (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG} (y : DualVec nEq nH nG)
    (hc : V.equalityResidual x s = 0) :
    ∇ (fun w ↦ V.augmentedLagrangian ρ x w y) s = -WithLp.toLp 2 (fun q ↦ y (Sum.inr q)) := by
  have hnorm : HasFDerivAt (fun w ↦ ‖V.equalityResidual x w‖ ^ 2)
      (0 : StrongDual ℝ (SlackVec nH nG)) s := by
    have heq : (fun w ↦ ‖V.equalityResidual x w‖ ^ 2) =
        fun w ↦ ∑ q, (V.equalityResidual x w q) ^ 2 := by
      ext w; exact EuclideanSpace.real_norm_sq_eq (V.equalityResidual x w)
    rw [heq]
    have hcomp : ∀ q, HasFDerivAt (fun w ↦ (V.equalityResidual x w q) ^ 2)
        (0 : StrongDual ℝ (SlackVec nH nG)) s := by
      intro q
      have hq0 : V.equalityResidual x s q = 0 := by rw [hc]; rfl
      have hdiff : DifferentiableAt ℝ (fun w ↦ V.equalityResidual x w q) s := by
        rcases q with k | i | ⟨i, j⟩
        · simp
        · simpa using (differentiableAt_const (V.controlCon i x)).sub
            (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).differentiableAt
        · simpa using (differentiableAt_const (V.vanishCon i j x)).sub
            (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (i, j))).differentiableAt
      simpa [hq0] using hdiff.hasFDerivAt.pow 2
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ hcomp q
    simpa using hsum
  have hgrad : HasGradientAt (fun w ↦ V.augmentedLagrangian ρ x w y)
      (-WithLp.toLp 2 (fun q ↦ y (Sum.inr q))) s := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (V.hasGradientAt_normalLagrangian_s x s y)
    have h2 := hnorm.const_mul (ρ / 2)
    simpa [augmentedLagrangian_apply] using h1.fun_add h2
  exact hgrad.gradient

/-- Gradient of `augmentedLagrangian` with respect to `y`: `∇_y L^ρ(x, s, y) = c(x, s)`. -/
theorem gradient_augmentedLagrangian_y (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    ∇ (fun y' ↦ V.augmentedLagrangian ρ x s y') y = V.equalityResidual x s := by
  have hfun : (fun y' ↦ V.augmentedLagrangian ρ x s y') =
      fun y' ↦ (V.obj x + (ρ / 2) * ‖V.equalityResidual x s‖ ^ 2) +
        ⟪V.equalityResidual x s, y'⟫_ℝ := by
    ext y'
    rw [augmentedLagrangian_apply, normalLagrangian_apply, real_inner_comm]
    ring
  have hgrad : HasGradientAt (fun y' ↦ V.augmentedLagrangian ρ x s y')
      (V.equalityResidual x s) y := by
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    have hlin := (InnerProductSpace.toDual ℝ (DualVec nEq nH nG)
      (V.equalityResidual x s)).hasFDerivAt (x := y)
    have hadd := (hasFDerivAt_const (V.obj x + (ρ / 2) * ‖V.equalityResidual x s‖ ^ 2) y).fun_add
      hlin
    simpa only [zero_add, InnerProductSpace.toDual_apply_apply] using hadd
  exact hgrad.gradient

end LagrangianGradients

/-! ### 2. Strong Stationarity and Stationarity Residual for `(MPBVCS)` -/

section StrongStationarityMPBVCS

variable {n nEq nH nG : ℕ}

/-- Strong-stationarity sign conditions for the vertical-form BVC multipliers `(μH, μG)` at `s`. -/
def HasMPBVCSMultiplierSigns (s : SlackVec nH nG) (μH : Fin nH → ℝ)
    (μG : Fin nH → Fin nG → ℝ) : Prop :=
  (∀ i, 0 < s (Sum.inl i) → μH i = 0) ∧
    (∀ i, s (Sum.inl i) = 0 → (∀ j, 0 ≤ s (Sum.inr (i, j))) → 0 ≤ μH i) ∧
    (∀ i j, 0 < s (Sum.inl i) → s (Sum.inr (i, j)) = 0 → 0 ≤ μG i j) ∧
    (∀ i j, ¬ (0 < s (Sum.inl i) ∧ s (Sum.inr (i, j)) = 0) → μG i j = 0)

theorem hasMPBVCSMultiplierSigns_def (s : SlackVec nH nG) (μH : Fin nH → ℝ)
    (μG : Fin nH → Fin nG → ℝ) :
    HasMPBVCSMultiplierSigns s μH μG =
      ((∀ i, 0 < s (Sum.inl i) → μH i = 0) ∧
        (∀ i, s (Sum.inl i) = 0 → (∀ j, 0 ≤ s (Sum.inr (i, j))) → 0 ≤ μH i) ∧
        (∀ i j, 0 < s (Sum.inl i) → s (Sum.inr (i, j)) = 0 → 0 ≤ μG i j) ∧
        (∀ i j, ¬ (0 < s (Sum.inl i) ∧ s (Sum.inr (i, j)) = 0) → μG i j = 0)) := by rfl

@[simp]
theorem hasMPBVCSMultiplierSigns_iff (s : SlackVec nH nG) (μH : Fin nH → ℝ)
    (μG : Fin nH → Fin nG → ℝ) :
    HasMPBVCSMultiplierSigns s μH μG ↔
      (∀ i, 0 < s (Sum.inl i) → μH i = 0) ∧
        (∀ i, s (Sum.inl i) = 0 → (∀ j, 0 ≤ s (Sum.inr (i, j))) → 0 ≤ μH i) ∧
        (∀ i j, 0 < s (Sum.inl i) → s (Sum.inr (i, j)) = 0 → 0 ≤ μG i j) ∧
        (∀ i j, ¬ (0 < s (Sum.inl i) ∧ s (Sum.inr (i, j)) = 0) → μG i j = 0) := by rfl

/-- Strong stationarity for the vertical-form problem `(MPBVCS)` at `(x, s, y)`. -/
def IsStronglyStationaryMPBVCS (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) : Prop :=
  V.IsFeasible x s ∧
    ∃ (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ),
      HasMPBVCSMultiplierSigns s μH μG ∧
        -∇ (fun z ↦ V.normalLagrangian z s y) x ∈
          Optimization.polarCone (tangentConeAt ℝ≥0 V.primalBox x) ∧
        WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + μH i)
            (fun p ↦ y (Sum.inr (Sum.inr p)) + μG p.1 p.2)) ∈
          Optimization.polarCone (tangentConeAt ℝ≥0 V.slackBox s)

theorem isStronglyStationaryMPBVCS_def (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    V.IsStronglyStationaryMPBVCS x s y =
      (V.IsFeasible x s ∧
        ∃ (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ),
          HasMPBVCSMultiplierSigns s μH μG ∧
            -∇ (fun z ↦ V.normalLagrangian z s y) x ∈
              Optimization.polarCone (tangentConeAt ℝ≥0 V.primalBox x) ∧
            WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + μH i)
                (fun p ↦ y (Sum.inr (Sum.inr p)) + μG p.1 p.2)) ∈
              Optimization.polarCone (tangentConeAt ℝ≥0 V.slackBox s)) := by rfl

@[simp]
theorem isStronglyStationaryMPBVCS_iff (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    V.IsStronglyStationaryMPBVCS x s y ↔
      V.IsFeasible x s ∧
        ∃ (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ),
          HasMPBVCSMultiplierSigns s μH μG ∧
            -∇ (fun z ↦ V.normalLagrangian z s y) x ∈
              Optimization.polarCone (tangentConeAt ℝ≥0 V.primalBox x) ∧
            WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + μH i)
                (fun p ↦ y (Sum.inr (Sum.inr p)) + μG p.1 p.2)) ∈
              Optimization.polarCone (tangentConeAt ℝ≥0 V.slackBox s) := by rfl

/-- Primal stationarity residual `Δξ_x^{MPBVCS} = ξ_x - P_{T(𝒞, x)°}(ξ_x)` (`alg:distance`). -/
noncomputable def primalStationarityResidual (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    EuclideanSpace ℝ (Fin n) :=
  let ξx := -∇ (fun z ↦ V.normalLagrangian z s y) x
  ξx - Optimization.metricProj (Optimization.polarCone (tangentConeAt ℝ≥0 V.primalBox x)) ξx

theorem primalStationarityResidual_def (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    V.primalStationarityResidual x s y =
      -∇ (fun z ↦ V.normalLagrangian z s y) x -
        Optimization.metricProj (Optimization.polarCone (tangentConeAt ℝ≥0 V.primalBox x))
          (-∇ (fun z ↦ V.normalLagrangian z s y) x) := by rfl

/-- Slack stationarity residual `Δξ_s^{MPBVCS} = ξ_s - P_{T(𝒞^s, s)°}(ξ_s)` (`alg:distance`). -/
noncomputable def slackStationarityResidual (V : VerticalMPBVC n nEq nH nG)
    (s : SlackVec nH nG) (y : DualVec nEq nH nG) (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ) :
    SlackVec nH nG :=
  let ξs : SlackVec nH nG := WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + μH i)
    (fun p ↦ y (Sum.inr (Sum.inr p)) + μG p.1 p.2))
  ξs - Optimization.metricProj (Optimization.polarCone (tangentConeAt ℝ≥0 V.slackBox s)) ξs

theorem slackStationarityResidual_def (V : VerticalMPBVC n nEq nH nG)
    (s : SlackVec nH nG) (y : DualVec nEq nH nG) (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ) :
    V.slackStationarityResidual s y μH μG =
      WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + μH i)
          (fun p ↦ y (Sum.inr (Sum.inr p)) + μG p.1 p.2)) -
        Optimization.metricProj (Optimization.polarCone (tangentConeAt ℝ≥0 V.slackBox s))
          (WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + μH i)
            (fun p ↦ y (Sum.inr (Sum.inr p)) + μG p.1 p.2))) := by rfl

/-- Joint stationarity residual `Δξ^{MPBVCS} = (Δξ_x^{MPBVCS}, Δξ_s^{MPBVCS})` (`alg:distance`). -/
noncomputable def stationarityResidual (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG)
    (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ) :
    EuclideanSpace ℝ (Fin n) × SlackVec nH nG :=
  (V.primalStationarityResidual x s y, V.slackStationarityResidual s y μH μG)

theorem stationarityResidual_def (V : VerticalMPBVC n nEq nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG)
    (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ) :
    V.stationarityResidual x s y μH μG =
      (V.primalStationarityResidual x s y, V.slackStationarityResidual s y μH μG) := by rfl

/-- By Moreau decomposition, `Δξ_x^{MPBVCS}` equals the projection of `-∇_x L` onto
`tangentConeAt ℝ≥0 V.primalBox x`. -/
theorem primalStationarityResidual_eq_metricProj (V : VerticalMPBVC n nEq nH nG)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V.primalBox) (s : SlackVec nH nG)
    (y : DualVec nEq nH nG) :
    V.primalStationarityResidual x s y =
      Optimization.metricProj (tangentConeAt ℝ≥0 V.primalBox x)
        (-∇ (fun z ↦ V.normalLagrangian z s y) x) :=
  sub_metricProj_polarCone_tangentConeAt_eq (BoxProjection.convex_extendedBox V.xL V.xU) hx _

/-- `Δξ_x^{MPBVCS} = 0` iff `-∇_x L ∈ (tangentConeAt ℝ≥0 V.primalBox x)°`. -/
theorem primalStationarityResidual_eq_zero_iff (V : VerticalMPBVC n nEq nH nG)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V.primalBox) (s : SlackVec nH nG)
    (y : DualVec nEq nH nG) :
    V.primalStationarityResidual x s y = 0 ↔
      -∇ (fun z ↦ V.normalLagrangian z s y) x ∈
        Optimization.polarCone (tangentConeAt ℝ≥0 V.primalBox x) := by
  rw [V.primalStationarityResidual_eq_metricProj hx, primalBox_def,
    metricProj_tangentConeAt_eq_zero_iff (BoxProjection.convex_extendedBox V.xL V.xU) hx]

/-- By Moreau decomposition, `Δξ_s^{MPBVCS}` equals the projection onto
`tangentConeAt ℝ≥0 V.slackBox s`. -/
theorem slackStationarityResidual_eq_metricProj (V : VerticalMPBVC n nEq nH nG)
    {s : SlackVec nH nG} (hs : s ∈ V.slackBox) (y : DualVec nEq nH nG)
    (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ) :
    V.slackStationarityResidual s y μH μG =
      Optimization.metricProj (tangentConeAt ℝ≥0 V.slackBox s)
        (WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + μH i)
          (fun p ↦ y (Sum.inr (Sum.inr p)) + μG p.1 p.2))) :=
  sub_metricProj_polarCone_tangentConeAt_eq (BoxProjection.convex_extendedBox V.sL V.sU) hs _

/-- `Δξ_s^{MPBVCS} = 0` iff the slack stationarity vector lies in
`(tangentConeAt ℝ≥0 V.slackBox s)°`. -/
theorem slackStationarityResidual_eq_zero_iff (V : VerticalMPBVC n nEq nH nG)
    {s : SlackVec nH nG} (hs : s ∈ V.slackBox) (y : DualVec nEq nH nG)
    (μH : Fin nH → ℝ) (μG : Fin nH → Fin nG → ℝ) :
    V.slackStationarityResidual s y μH μG = 0 ↔
      WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + μH i)
          (fun p ↦ y (Sum.inr (Sum.inr p)) + μG p.1 p.2)) ∈
        Optimization.polarCone (tangentConeAt ℝ≥0 V.slackBox s) := by
  rw [V.slackStationarityResidual_eq_metricProj hs, slackBox_def,
    metricProj_tangentConeAt_eq_zero_iff (BoxProjection.convex_extendedBox V.sL V.sU) hs]

/-- Moreau characterization of `(MPBVCS)` strong stationarity via `stationarityResidual = 0`
(`alg:distance`). -/
theorem isStronglyStationaryMPBVCS_iff_exists_stationarityResidual_eq_zero
    (V : VerticalMPBVC n nEq nH nG) {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG}
    (y : DualVec nEq nH nG) :
    V.IsStronglyStationaryMPBVCS x s y ↔
      V.IsFeasible x s ∧ ∃ μH μG, HasMPBVCSMultiplierSigns s μH μG ∧
        V.stationarityResidual x s y μH μG = 0 := by
  rw [isStronglyStationaryMPBVCS_iff]
  refine and_congr_right fun hfeas ↦ exists_congr fun μH ↦ exists_congr fun μG ↦
    and_congr_right fun _ ↦ ?_
  rw [stationarityResidual_def, Prod.mk_eq_zero,
    V.primalStationarityResidual_eq_zero_iff hfeas.1,
    V.slackStationarityResidual_eq_zero_iff hfeas.2.1]

end StrongStationarityMPBVCS

/-! ### 3. Branch Decomposition (`eq: convex pieces`, `eq: convex pieces BVC`) -/

section BranchDecomposition

variable {n nEq nH nG : ℕ}

/-- Branch signature `σ ∈ {0, 1}^{n_H × n_G}` (`true` = upper branch `𝒞_+`,
`false` = lower branch `𝒞_0`). -/
abbrev BranchSignature (nH nG : ℕ) := Fin nH → Fin nG → Bool

/-- Upper-block index set `ℐ_UB^H(σ) = {i | ∀ j, σ i j = true}` (blocks with no vanishing
constraint assigned to the lower branch). -/
def upperBlockIndices (σ : BranchSignature nH nG) : Set (Fin nH) :=
  {i | ∀ j, σ i j = true}

theorem upperBlockIndices_def (σ : BranchSignature nH nG) :
    upperBlockIndices σ = {i | ∀ j, σ i j = true} := by rfl

@[simp]
theorem mem_upperBlockIndices_iff (σ : BranchSignature nH nG) {i : Fin nH} :
    i ∈ upperBlockIndices σ ↔ ∀ j, σ i j = true := by rfl

/-- Extended-real lower bounds for the convex branch slack set `𝒞^b(σ)`. -/
noncomputable def branchSlackLower (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG) :
    (Fin nH ⊕ (Fin nH × Fin nG)) → EReal
  | Sum.inl i => max (V.sL (Sum.inl i)) 0
  | Sum.inr (i, j) =>
      if σ i j = true then max (V.sL (Sum.inr (i, j))) 0 else V.sL (Sum.inr (i, j))

theorem branchSlackLower_def (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG) :
    V.branchSlackLower σ = fun q ↦ match q with
      | Sum.inl i => max (V.sL (Sum.inl i)) 0
      | Sum.inr (i, j) =>
          if σ i j = true then max (V.sL (Sum.inr (i, j))) 0 else V.sL (Sum.inr (i, j)) := by rfl

@[simp]
theorem branchSlackLower_inl (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG)
    (i : Fin nH) :
    V.branchSlackLower σ (Sum.inl i) = max (V.sL (Sum.inl i)) 0 := by rfl

@[simp]
theorem branchSlackLower_inr (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG)
    (i : Fin nH) (j : Fin nG) :
    V.branchSlackLower σ (Sum.inr (i, j)) =
      if σ i j = true then max (V.sL (Sum.inr (i, j))) 0 else V.sL (Sum.inr (i, j)) := by rfl

/-- Extended-real upper bounds for the convex branch slack set `𝒞^b(σ)`. -/
noncomputable def branchSlackUpper (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG) :
    (Fin nH ⊕ (Fin nH × Fin nG)) → EReal
  | Sum.inl i => if ∀ j, σ i j = true then V.sU (Sum.inl i) else min (V.sU (Sum.inl i)) 0
  | Sum.inr (i, j) =>
      if σ i j = true then V.sU (Sum.inr (i, j)) else min (V.sU (Sum.inr (i, j))) 0

theorem branchSlackUpper_def (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG) :
    V.branchSlackUpper σ = fun q ↦ match q with
      | Sum.inl i => if ∀ j, σ i j = true then V.sU (Sum.inl i) else min (V.sU (Sum.inl i)) 0
      | Sum.inr (i, j) =>
          if σ i j = true then V.sU (Sum.inr (i, j)) else min (V.sU (Sum.inr (i, j))) 0 := by rfl

@[simp]
theorem branchSlackUpper_inl (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG)
    (i : Fin nH) :
    V.branchSlackUpper σ (Sum.inl i) =
      if ∀ j, σ i j = true then V.sU (Sum.inl i) else min (V.sU (Sum.inl i)) 0 := by rfl

@[simp]
theorem branchSlackUpper_inr (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG)
    (i : Fin nH) (j : Fin nG) :
    V.branchSlackUpper σ (Sum.inr (i, j)) =
      if σ i j = true then V.sU (Sum.inr (i, j)) else min (V.sU (Sum.inr (i, j))) 0 := by rfl

/-- Branch slack set `𝒞^b(σ) = 𝒞^s ∩ ∏_i 𝒞^{BVC}(σ, i)` represented as an extended box. -/
noncomputable def branchSlackSet (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG) :
    Set (SlackVec nH nG) :=
  BoxProjection.extendedBox (V.branchSlackLower σ) (V.branchSlackUpper σ)

theorem branchSlackSet_def (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG) :
    V.branchSlackSet σ =
      BoxProjection.extendedBox (V.branchSlackLower σ) (V.branchSlackUpper σ) := by rfl

/-- Exact membership characterization of `V.branchSlackSet σ` (`eq: convex pieces BVC`). -/
theorem mem_branchSlackSet_iff (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG)
    {s : SlackVec nH nG} :
    s ∈ V.branchSlackSet σ ↔
      s ∈ V.slackBox ∧
        (∀ i, (i ∈ upperBlockIndices σ → 0 ≤ s (Sum.inl i)) ∧
          (i ∉ upperBlockIndices σ → s (Sum.inl i) = 0)) ∧
        (∀ i j, (σ i j = true → 0 ≤ s (Sum.inr (i, j))) ∧
          (σ i j = false → s (Sum.inr (i, j)) ≤ 0)) := by
  rw [branchSlackSet_def, BoxProjection.mem_extendedBox_iff, mem_slackBox_iff]
  constructor
  · intro hs
    refine ⟨fun q ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rcases q with i | ⟨i, j⟩
      · have hi := hs (Sum.inl i)
        rw [BoxProjection.mem_extendedScalarInterval_iff, branchSlackLower_inl,
          branchSlackUpper_inl] at hi
        refine ⟨(le_max_left _ _).trans hi.1, ?_⟩
        by_cases hup : ∀ j, σ i j = true
        · simpa [hup] using hi.2
        · simp only [hup, ↓reduceIte] at hi
          exact hi.2.trans (min_le_left _ _)
      · have hij := hs (Sum.inr (i, j))
        rw [BoxProjection.mem_extendedScalarInterval_iff, branchSlackLower_inr,
          branchSlackUpper_inr] at hij
        cases hσ : σ i j
        · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hij
          exact ⟨hij.1, hij.2.trans (min_le_left _ _)⟩
        · simp only [hσ, ↓reduceIte] at hij
          exact ⟨(le_max_left _ _).trans hij.1, hij.2⟩
    · have hi := hs (Sum.inl i)
      rw [BoxProjection.mem_extendedScalarInterval_iff, branchSlackLower_inl,
        branchSlackUpper_inl] at hi
      have hnonneg : (0 : ℝ) ≤ s (Sum.inl i) := by
        exact_mod_cast (le_max_right _ _).trans hi.1
      refine ⟨fun _ ↦ hnonneg, fun hnot ↦ ?_⟩
      simp only [mem_upperBlockIndices_iff] at hnot
      simp only [hnot, ↓reduceIte] at hi
      have hnonpos : s (Sum.inl i) ≤ 0 := by
        exact_mod_cast hi.2.trans (min_le_right _ _)
      exact le_antisymm hnonpos hnonneg
    · have hij := hs (Sum.inr (i, j))
      rw [BoxProjection.mem_extendedScalarInterval_iff, branchSlackLower_inr,
        branchSlackUpper_inr] at hij
      constructor
      · intro htrue
        simp only [htrue, ↓reduceIte] at hij
        exact_mod_cast (le_max_right _ _).trans hij.1
      · intro hfalse
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hij
        exact_mod_cast hij.2.trans (min_le_right _ _)
  · rintro ⟨hbox, hH, hG⟩ q
    rw [BoxProjection.mem_extendedScalarInterval_iff]
    rcases q with i | ⟨i, j⟩
    · rw [branchSlackLower_inl, branchSlackUpper_inl]
      have h0le : (0 : EReal) ≤ (s (Sum.inl i) : EReal) := by
        by_cases hup : i ∈ upperBlockIndices σ
        · exact_mod_cast (hH i).1 hup
        · rw [(hH i).2 hup]; rfl
      refine ⟨max_le (hbox (Sum.inl i)).1 h0le, ?_⟩
      by_cases hup : ∀ j, σ i j = true
      · simp [hup, (hbox (Sum.inl i)).2]
      · simp only [hup, ↓reduceIte]
        have hle0 : (s (Sum.inl i) : EReal) ≤ 0 := by
          rw [(hH i).2 hup]; rfl
        exact le_min (hbox (Sum.inl i)).2 hle0
    · rw [branchSlackLower_inr, branchSlackUpper_inr]
      cases hσ : σ i j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hle0 : (s (Sum.inr (i, j)) : EReal) ≤ 0 := by
          exact_mod_cast (hG i j).2 hσ
        exact ⟨(hbox (Sum.inr (i, j))).1, le_min (hbox (Sum.inr (i, j))).2 hle0⟩
      · simp only [↓reduceIte]
        have h0le : (0 : EReal) ≤ (s (Sum.inr (i, j)) : EReal) := by
          exact_mod_cast (hG i j).1 hσ
        exact ⟨max_le (hbox (Sum.inr (i, j))).1 h0le, (hbox (Sum.inr (i, j))).2⟩

/-- Every branch slack set `V.branchSlackSet σ` is convex. -/
theorem convex_branchSlackSet (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG) :
    Convex ℝ (V.branchSlackSet σ) :=
  BoxProjection.convex_extendedBox _ _

/-- Every branch slack set `V.branchSlackSet σ` is closed. -/
theorem isClosed_branchSlackSet (V : VerticalMPBVC n nEq nH nG) (σ : BranchSignature nH nG) :
    IsClosed (V.branchSlackSet σ) :=
  BoxProjection.isClosed_extendedBox _ _

/-- Every branch slack set is contained in `V.slackBox`. -/
theorem branchSlackSet_subset_slackBox (V : VerticalMPBVC n nEq nH nG)
    (σ : BranchSignature nH nG) :
    V.branchSlackSet σ ⊆ V.slackBox :=
  fun _ hs ↦ ((V.mem_branchSlackSet_iff σ).mp hs).1

/-- Every slack vector in `V.branchSlackSet σ` satisfies the vertical BVC inequalities
`0 ≤ s^H_i` and `0 ≤ s^G_{i,j} * s^H_i`. -/
theorem branchSlackSet_subset_feasibleSlacks (V : VerticalMPBVC n nEq nH nG)
    (σ : BranchSignature nH nG) {s : SlackVec nH nG} (hs : s ∈ V.branchSlackSet σ) :
    (∀ i, 0 ≤ s (Sum.inl i)) ∧ (∀ i j, 0 ≤ s (Sum.inr (i, j)) * s (Sum.inl i)) := by
  rcases (V.mem_branchSlackSet_iff σ).mp hs with ⟨_, hH, hG⟩
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hup : i ∈ upperBlockIndices σ
    · exact (hH i).1 hup
    · rw [(hH i).2 hup]
  · by_cases hup : i ∈ upperBlockIndices σ
    · exact mul_nonneg ((hG i j).1 (hup j)) ((hH i).1 hup)
    · rw [(hH i).2 hup, mul_zero]

end BranchDecomposition

/-! ### 4. Projected Gradient Flow, Switching Strategy, and Theorem 14 -/

section ProjectedGradientFlow

variable {n nEq nH nG : ℕ}

/-- Primal projected gradient flow `P_{T(𝒞, x)}(-∇_x L^ρ(x, s, y))`. -/
noncomputable def primalFlow (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (tangentConeAt ℝ≥0 V.primalBox x)
    (-∇ (fun z ↦ V.augmentedLagrangian ρ z s y) x)

theorem primalFlow_def (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    V.primalFlow ρ x s y = Optimization.metricProj (tangentConeAt ℝ≥0 V.primalBox x)
      (-∇ (fun z ↦ V.augmentedLagrangian ρ z s y) x) := by rfl

/-- Slack projected gradient flow `P_{T(𝒞^b(σ), s)}(-∇_s L^ρ(x, s, y))`. -/
noncomputable def slackFlow (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (σ : BranchSignature nH nG) (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG)
    (y : DualVec nEq nH nG) : SlackVec nH nG :=
  Optimization.metricProj (tangentConeAt ℝ≥0 (V.branchSlackSet σ) s)
    (-∇ (fun w ↦ V.augmentedLagrangian ρ x w y) s)

theorem slackFlow_def (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (σ : BranchSignature nH nG) (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG)
    (y : DualVec nEq nH nG) :
    V.slackFlow ρ σ x s y = Optimization.metricProj (tangentConeAt ℝ≥0 (V.branchSlackSet σ) s)
      (-∇ (fun w ↦ V.augmentedLagrangian ρ x w y) s) := by rfl

/-- Dual anti-gradient flow `∇_y L^ρ(x, s, y) = c(x, s)`. -/
def dualFlow (V : VerticalMPBVC n nEq nH nG) (x : EuclideanSpace ℝ (Fin n))
    (s : SlackVec nH nG) : DualVec nEq nH nG :=
  V.equalityResidual x s

theorem dualFlow_def (V : VerticalMPBVC n nEq nH nG) (x : EuclideanSpace ℝ (Fin n))
    (s : SlackVec nH nG) :
    V.dualFlow x s = V.equalityResidual x s := by rfl

/-- Exact bi-active branch switching rule (`σ ↦ σ'`, Section 3.2). -/
noncomputable def switchSignature (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (σ : BranchSignature nH nG) (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG)
    (y : DualVec nEq nH nG) : BranchSignature nH nG :=
  let ξs := -∇ (fun w ↦ V.augmentedLagrangian ρ x w y) s
  fun i j ↦
    @ite Bool (s (Sum.inl i) = 0 ∧ s (Sum.inr (i, j)) = 0) (Classical.propDecidable _)
      (@ite Bool (σ i j = true ∧ ξs (Sum.inl i) ≤ 0 ∧ ξs (Sum.inr (i, j)) < 0)
        (Classical.propDecidable _) false
        (@ite Bool (σ i j = false ∧
            (0 < ξs (Sum.inr (i, j)) ∨ (ξs (Sum.inr (i, j)) = 0 ∧ 0 < ξs (Sum.inl i))))
          (Classical.propDecidable _) true (σ i j)))
      (σ i j)

theorem switchSignature_def (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (σ : BranchSignature nH nG) (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG)
    (y : DualVec nEq nH nG) :
    V.switchSignature ρ σ x s y =
      let ξs := -∇ (fun w ↦ V.augmentedLagrangian ρ x w y) s
      fun i j ↦
        @ite Bool (s (Sum.inl i) = 0 ∧ s (Sum.inr (i, j)) = 0) (Classical.propDecidable _)
          (@ite Bool (σ i j = true ∧ ξs (Sum.inl i) ≤ 0 ∧ ξs (Sum.inr (i, j)) < 0)
            (Classical.propDecidable _) false
            (@ite Bool (σ i j = false ∧
                (0 < ξs (Sum.inr (i, j)) ∨ (ξs (Sum.inr (i, j)) = 0 ∧ 0 < ξs (Sum.inl i))))
              (Classical.propDecidable _) true (σ i j)))
          (σ i j) := by rfl

/-- Branch-intersection preservation: switching modifies only bi-active entries, so
`s ∈ 𝒞^b(σ) ∩ 𝒞^b(σ')`. -/
theorem mem_branchSlackSet_switchSignature (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (σ : BranchSignature nH nG) (x : EuclideanSpace ℝ (Fin n)) {s : SlackVec nH nG}
    (y : DualVec nEq nH nG) (hs : s ∈ V.branchSlackSet σ) :
    s ∈ V.branchSlackSet (V.switchSignature ρ σ x s y) := by
  classical
  have hchg : ∀ i j, V.switchSignature ρ σ x s y i j ≠ σ i j →
      s (Sum.inl i) = 0 ∧ s (Sum.inr (i, j)) = 0 := by
    intro i j hne
    by_contra hnot
    apply hne
    rw [switchSignature_def]; dsimp only
    split_ifs with hbi <;> first | exact (hnot hbi).elim | rfl
  rcases (V.mem_branchSlackSet_iff σ).mp hs with ⟨hbox, hH, hG⟩
  rw [V.mem_branchSlackSet_iff]
  refine ⟨hbox, fun i ↦ ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩, fun i j ↦ ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩⟩
  · by_cases hup : i ∈ upperBlockIndices σ
    · exact (hH i).1 hup
    · rw [(hH i).2 hup]
  · simp only [mem_upperBlockIndices_iff, not_forall] at hnot
    rcases hnot with ⟨j, hj⟩
    by_cases heq : V.switchSignature ρ σ x s y i j = σ i j
    · exact (hH i).2 (fun hup ↦ hj (heq.trans (hup j)))
    · exact (hchg i j heq).1
  · by_cases heq : V.switchSignature ρ σ x s y i j = σ i j
    · exact (hG i j).1 (heq ▸ ht)
    · rw [(hchg i j heq).2]
  · by_cases heq : V.switchSignature ρ σ x s y i j = σ i j
    · exact (hG i j).2 (heq ▸ hf)
    · rw [(hchg i j heq).2]

/-- Reduced-subproblem multiplier condition: vanishing constraints in blocks outside `ℐ_UB^H(σ)`
are assigned zero dual multipliers. -/
def HasReducedMultipliers (σ : BranchSignature nH nG) (y : DualVec nEq nH nG) : Prop :=
  ∀ i, i ∉ upperBlockIndices σ → ∀ j, y (Sum.inr (Sum.inr (i, j))) = 0

theorem hasReducedMultipliers_def (σ : BranchSignature nH nG) (y : DualVec nEq nH nG) :
    HasReducedMultipliers σ y =
      (∀ i, i ∉ upperBlockIndices σ → ∀ j, y (Sum.inr (Sum.inr (i, j))) = 0) := by rfl

@[simp]
theorem hasReducedMultipliers_iff (σ : BranchSignature nH nG) (y : DualVec nEq nH nG) :
    HasReducedMultipliers σ y ↔
      ∀ i, i ∉ upperBlockIndices σ → ∀ j, y (Sum.inr (Sum.inr (i, j))) = 0 := by rfl

/-- Zero-flow equilibrium predicate under the piecewise flow, reduced-subproblem multiplier
assignment, and bi-active switching strategy. -/
def IsZeroFlowPoint (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ) (σ : BranchSignature nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) : Prop :=
  x ∈ V.primalBox ∧ s ∈ V.branchSlackSet σ ∧ HasReducedMultipliers σ y ∧
    V.dualFlow x s = 0 ∧ V.primalFlow ρ x s y = 0 ∧
    V.slackFlow ρ σ x s y = 0 ∧ V.slackFlow ρ (V.switchSignature ρ σ x s y) x s y = 0

theorem isZeroFlowPoint_def (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ) (σ : BranchSignature nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    V.IsZeroFlowPoint ρ σ x s y =
      (x ∈ V.primalBox ∧ s ∈ V.branchSlackSet σ ∧ HasReducedMultipliers σ y ∧
        V.dualFlow x s = 0 ∧ V.primalFlow ρ x s y = 0 ∧
        V.slackFlow ρ σ x s y = 0 ∧
        V.slackFlow ρ (V.switchSignature ρ σ x s y) x s y = 0) := by rfl

@[simp]
theorem isZeroFlowPoint_iff (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ) (σ : BranchSignature nH nG)
    (x : EuclideanSpace ℝ (Fin n)) (s : SlackVec nH nG) (y : DualVec nEq nH nG) :
    V.IsZeroFlowPoint ρ σ x s y ↔
      x ∈ V.primalBox ∧ s ∈ V.branchSlackSet σ ∧ HasReducedMultipliers σ y ∧
        V.dualFlow x s = 0 ∧ V.primalFlow ρ x s y = 0 ∧
        V.slackFlow ρ σ x s y = 0 ∧
        V.slackFlow ρ (V.switchSignature ρ σ x s y) x s y = 0 := by rfl

/-- BVC-structure-preserving slack bounds: `sL^H_i ≤ 0 < sU^H_i` and unconstrained `G`-slacks
`sL^G_{i,j} = ⊥`, `sU^G_{i,j} = ⊤`. -/
def PreservesBVCStructure (V : VerticalMPBVC n nEq nH nG) : Prop :=
  (∀ i, V.sL (Sum.inl i) ≤ 0 ∧ (0 : EReal) < V.sU (Sum.inl i)) ∧
    (∀ i j, V.sL (Sum.inr (i, j)) = ⊥ ∧ V.sU (Sum.inr (i, j)) = ⊤)

theorem preservesBVCStructure_def (V : VerticalMPBVC n nEq nH nG) :
    V.PreservesBVCStructure =
      ((∀ i, V.sL (Sum.inl i) ≤ 0 ∧ (0 : EReal) < V.sU (Sum.inl i)) ∧
        (∀ i j, V.sL (Sum.inr (i, j)) = ⊥ ∧ V.sU (Sum.inr (i, j)) = ⊤)) := by rfl

@[simp]
theorem preservesBVCStructure_iff (V : VerticalMPBVC n nEq nH nG) :
    V.PreservesBVCStructure ↔
      (∀ i, V.sL (Sum.inl i) ≤ 0 ∧ (0 : EReal) < V.sU (Sum.inl i)) ∧
        (∀ i j, V.sL (Sum.inr (i, j)) = ⊥ ∧ V.sU (Sum.inr (i, j)) = ⊤) := by rfl

private lemma branchSlackLower_inl_of_bvc {V : VerticalMPBVC n nEq nH nG}
    (hbvc : V.PreservesBVCStructure) (σ : BranchSignature nH nG) (i : Fin nH) :
    V.branchSlackLower σ (Sum.inl i) = 0 := by
  rw [branchSlackLower_inl, max_eq_right (hbvc.1 i).1]

private lemma branchSlackUpper_inl_of_not_upper {V : VerticalMPBVC n nEq nH nG}
    (hbvc : V.PreservesBVCStructure) {σ : BranchSignature nH nG} {i : Fin nH}
    (hnot : i ∉ upperBlockIndices σ) :
    V.branchSlackUpper σ (Sum.inl i) = 0 := by
  rw [branchSlackUpper_inl]
  simp only [mem_upperBlockIndices_iff] at hnot
  simp only [hnot, ↓reduceIte, min_eq_right (hbvc.1 i).2.le]

private lemma branchSlackUpper_inl_of_upper {V : VerticalMPBVC n nEq nH nG}
    {σ : BranchSignature nH nG} {i : Fin nH} (hup : i ∈ upperBlockIndices σ) :
    V.branchSlackUpper σ (Sum.inl i) = V.sU (Sum.inl i) := by
  rw [branchSlackUpper_inl]
  simp only [mem_upperBlockIndices_iff] at hup
  simp [hup]

private lemma branchSlackLower_inr_of_bvc {V : VerticalMPBVC n nEq nH nG}
    (hbvc : V.PreservesBVCStructure) (σ : BranchSignature nH nG) (i : Fin nH) (j : Fin nG) :
    V.branchSlackLower σ (Sum.inr (i, j)) = if σ i j = true then 0 else ⊥ := by
  rw [branchSlackLower_inr, (hbvc.2 i j).1]
  cases σ i j <;> simp

private lemma branchSlackUpper_inr_of_bvc {V : VerticalMPBVC n nEq nH nG}
    (hbvc : V.PreservesBVCStructure) (σ : BranchSignature nH nG) (i : Fin nH) (j : Fin nG) :
    V.branchSlackUpper σ (Sum.inr (i, j)) = if σ i j = true then ⊤ else 0 := by
  rw [branchSlackUpper_inr, (hbvc.2 i j).2]
  cases σ i j <;> simp

private lemma slackFlow_eq_zero_iff_coords (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    (σ : BranchSignature nH nG) {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG}
    (y : DualVec nEq nH nG) (hbvc : V.PreservesBVCStructure)
    (hc : V.equalityResidual x s = 0) (hs : s ∈ V.branchSlackSet σ) :
    V.slackFlow ρ σ x s y = 0 ↔
      (∀ i, i ∈ upperBlockIndices σ →
        (0 < s (Sum.inl i) → 0 ≤ y (Sum.inr (Sum.inl i))) ∧
        ((s (Sum.inl i) : EReal) < V.sU (Sum.inl i) → y (Sum.inr (Sum.inl i)) ≤ 0)) ∧
      (∀ i j,
        (σ i j = true → y (Sum.inr (Sum.inr (i, j))) ≤ 0 ∧
          (0 < s (Sum.inr (i, j)) → 0 ≤ y (Sum.inr (Sum.inr (i, j))))) ∧
        (σ i j = false → 0 ≤ y (Sum.inr (Sum.inr (i, j))) ∧
          (s (Sum.inr (i, j)) < 0 → y (Sum.inr (Sum.inr (i, j))) ≤ 0))) := by
  classical
  rw [slackFlow_def, V.gradient_augmentedLagrangian_s ρ y hc, neg_neg,
    metricProj_tangentConeAt_eq_zero_iff (V.convex_branchSlackSet σ) hs,
    branchSlackSet_def, mem_polarCone_tangentConeAt_extendedBox_iff hs]
  constructor
  · intro h
    refine ⟨fun i hup ↦ ?_, fun i j ↦ ?_⟩
    · have hi := h (Sum.inl i)
      rw [branchSlackLower_inl_of_bvc hbvc, branchSlackUpper_inl_of_upper hup] at hi
      exact ⟨fun hpos ↦ hi.1 (EReal.coe_lt_coe_iff.mpr hpos), hi.2⟩
    · have hij := h (Sum.inr (i, j))
      rw [branchSlackLower_inr_of_bvc hbvc, branchSlackUpper_inr_of_bvc hbvc] at hij
      refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
      · simp only [ht, ↓reduceIte] at hij
        exact ⟨hij.2 (EReal.coe_lt_top _), fun hpos ↦ hij.1 (EReal.coe_lt_coe_iff.mpr hpos)⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hij
        exact ⟨hij.1 (EReal.bot_lt_coe _), fun hneg ↦ hij.2 (EReal.coe_lt_coe_iff.mpr hneg)⟩
  · rintro ⟨hH, hG⟩ q
    rcases q with i | ⟨i, j⟩
    · rw [branchSlackLower_inl_of_bvc hbvc]
      by_cases hup : i ∈ upperBlockIndices σ
      · rw [branchSlackUpper_inl_of_upper hup]
        exact ⟨fun hlt ↦ (hH i hup).1 (EReal.coe_lt_coe_iff.mp hlt), (hH i hup).2⟩
      · rw [branchSlackUpper_inl_of_not_upper hbvc hup]
        have hs0 : s (Sum.inl i) = 0 := (((V.mem_branchSlackSet_iff σ).mp hs).2.1 i).2 hup
        rw [hs0]; simp
    · rw [branchSlackLower_inr_of_bvc hbvc, branchSlackUpper_inr_of_bvc hbvc]
      cases hσ : σ i j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ ↦ ((hG i j).2 hσ).1,
          fun hlt ↦ ((hG i j).2 hσ).2 (EReal.coe_lt_coe_iff.mp hlt)⟩
      · simp only [↓reduceIte]
        exact ⟨fun hlt ↦ ((hG i j).1 hσ).2 (EReal.coe_lt_coe_iff.mp hlt),
          fun _ ↦ ((hG i j).1 hσ).1⟩

private lemma isStronglyStationaryMPBVCS_iff_coords (V : VerticalMPBVC n nEq nH nG)
    {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG} {y : DualVec nEq nH nG}
    (hbvc : V.PreservesBVCStructure) :
    V.IsStronglyStationaryMPBVCS x s y ↔
      V.IsFeasible x s ∧
        -∇ (fun z ↦ V.normalLagrangian z s y) x ∈
          Optimization.polarCone (tangentConeAt ℝ≥0 V.primalBox x) ∧
        (∀ i, 0 < s (Sum.inl i) →
          0 ≤ y (Sum.inr (Sum.inl i)) ∧
            ((s (Sum.inl i) : EReal) < V.sU (Sum.inl i) → y (Sum.inr (Sum.inl i)) ≤ 0)) ∧
        (∀ i, s (Sum.inl i) = 0 → (∀ j, 0 ≤ s (Sum.inr (i, j))) →
          y (Sum.inr (Sum.inl i)) ≤ 0) ∧
        (∀ i j, 0 < s (Sum.inl i) → s (Sum.inr (i, j)) = 0 →
          y (Sum.inr (Sum.inr (i, j))) ≤ 0) ∧
        (∀ i j, ¬ (0 < s (Sum.inl i) ∧ s (Sum.inr (i, j)) = 0) →
          y (Sum.inr (Sum.inr (i, j))) = 0) := by
  classical
  rw [isStronglyStationaryMPBVCS_iff]
  refine and_congr_right fun hfeas ↦ ?_
  constructor
  · rintro ⟨μH, μG, hsigns, hxstat, hsstat⟩
    rw [slackBox_def, mem_polarCone_tangentConeAt_extendedBox_iff hfeas.2.1] at hsstat
    refine ⟨hxstat, fun i hpos ↦ ?_, fun i h0 hall ↦ ?_, fun i j hpos hG0 ↦ ?_, fun i j hnot ↦ ?_⟩
    · have hi := hsstat (Sum.inl i)
      have hμ0 : μH i = 0 := hsigns.1 i hpos
      have hl : V.sL (Sum.inl i) < (s (Sum.inl i) : EReal) :=
        (hbvc.1 i).1.trans_lt (EReal.coe_lt_coe_iff.mpr hpos)
      refine ⟨?_, fun hu ↦ ?_⟩
      · simpa [hμ0] using hi.1 hl
      · simpa [hμ0] using hi.2 hu
    · have hi := hsstat (Sum.inl i)
      have hu : (s (Sum.inl i) : EReal) < V.sU (Sum.inl i) := by rw [h0]; exact (hbvc.1 i).2
      have hle : y (Sum.inr (Sum.inl i)) + μH i ≤ 0 := by simpa using hi.2 hu
      linarith [hsigns.2.1 i h0 hall]
    · have hij := hsstat (Sum.inr (i, j))
      rw [(hbvc.2 i j).1, (hbvc.2 i j).2] at hij
      have hle : y (Sum.inr (Sum.inr (i, j))) + μG i j ≤ 0 := by
        simpa using hij.2 (EReal.coe_lt_top _)
      linarith [hsigns.2.2.1 i j hpos hG0]
    · have hij := hsstat (Sum.inr (i, j))
      rw [(hbvc.2 i j).1, (hbvc.2 i j).2] at hij
      have hμ0 : μG i j = 0 := hsigns.2.2.2 i j hnot
      have hge : 0 ≤ y (Sum.inr (Sum.inr (i, j))) := by
        simpa [hμ0] using hij.1 (EReal.bot_lt_coe _)
      have hle : y (Sum.inr (Sum.inr (i, j))) ≤ 0 := by
        simpa [hμ0] using hij.2 (EReal.coe_lt_top _)
      exact le_antisymm hle hge
  · rintro ⟨hxstat, hHpos, hH0, hGpos0, hGother⟩
    let μH : Fin nH → ℝ := fun i ↦ if 0 < s (Sum.inl i) then 0 else -y (Sum.inr (Sum.inl i))
    let μG : Fin nH → Fin nG → ℝ := fun i j ↦ -y (Sum.inr (Sum.inr (i, j)))
    refine ⟨μH, μG, ?_, hxstat, ?_⟩
    · refine ⟨fun i hpos ↦ by simp [μH, hpos], fun i h0 hall ↦ ?_, fun i j hpos hG0 ↦ ?_,
        fun i j hnot ↦ ?_⟩
      · simp only [μH, h0, lt_irrefl, ↓reduceIte, neg_nonneg]
        exact hH0 i h0 hall
      · simp only [μG, neg_nonneg]; exact hGpos0 i j hpos hG0
      · simp only [μG, neg_eq_zero]; exact hGother i j hnot
    · rw [slackBox_def, mem_polarCone_tangentConeAt_extendedBox_iff hfeas.2.1]
      intro q
      rcases q with i | ⟨i, j⟩
      · by_cases hpos : 0 < s (Sum.inl i)
        · simp only [μH, hpos, ↓reduceIte, Sum.elim_inl, add_zero]
          exact ⟨fun _ ↦ (hHpos i hpos).1, (hHpos i hpos).2⟩
        · simp [μH, hpos]
      · simp [μG]

/-- **Theorem 14** (`vanishing: alg thm`, compatible-signature form): for a differentiable vertical
MPBVC with BVC-preserving slack bounds, at a point `(x, s, y)` compatible with signature `σ` and
reduced multipliers, strong stationarity of `(MPBVCS)` is equivalent to being a zero-flow point
under the piecewise projected gradient flow and bi-active switching strategy. -/
theorem isStronglyStationaryMPBVCS_iff_isZeroFlowPoint_of_compatible
    (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ) (σ : BranchSignature nH nG)
    {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG} {y : DualVec nEq nH nG}
    (hbvc : V.PreservesBVCStructure)
    (hf : DifferentiableAt ℝ V.obj x)
    (hEq : ∀ k, DifferentiableAt ℝ (V.eqCon k) x)
    (hH : ∀ i, DifferentiableAt ℝ (V.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (V.vanishCon i j) x)
    (hx : x ∈ V.primalBox) (hs : s ∈ V.branchSlackSet σ)
    (hred : HasReducedMultipliers σ y) :
    V.IsStronglyStationaryMPBVCS x s y ↔ V.IsZeroFlowPoint ρ σ x s y := by
  classical
  rw [V.isStronglyStationaryMPBVCS_iff_coords hbvc, isZeroFlowPoint_iff]
  have hs_box : s ∈ V.slackBox := V.branchSlackSet_subset_slackBox σ hs
  have hs_feas := V.branchSlackSet_subset_feasibleSlacks σ hs
  have hs_sw : s ∈ V.branchSlackSet (V.switchSignature ρ σ x s y) :=
    V.mem_branchSlackSet_switchSignature ρ σ x y hs
  have hprimal_iff : ∀ (hc : V.equalityResidual x s = 0),
      V.primalFlow ρ x s y = 0 ↔
        -∇ (fun z ↦ V.normalLagrangian z s y) x ∈
          Optimization.polarCone (tangentConeAt ℝ≥0 V.primalBox x) := fun hc ↦ by
    rw [primalFlow_def, V.gradient_augmentedLagrangian_x_eq_normal ρ y hc hf hEq hH hG,
      primalBox_def,
      metricProj_tangentConeAt_eq_zero_iff (BoxProjection.convex_extendedBox V.xL V.xU) hx]
  constructor
  · rintro ⟨hfeas, hxstat, hHpos, hH0, hGpos0, hGother⟩
    have hc : V.equalityResidual x s = 0 := hfeas.2.2.1
    have hslack_zero : ∀ τ, s ∈ V.branchSlackSet τ → V.slackFlow ρ τ x s y = 0 := by
      intro τ hsτ
      rw [V.slackFlow_eq_zero_iff_coords ρ τ y hbvc hc hsτ]
      refine ⟨fun i hup ↦ ⟨fun hpos ↦ (hHpos i hpos).1, fun hu ↦ ?_⟩, fun i j ↦ ?_⟩
      · rcases eq_or_lt_of_le (hs_feas.1 i) with h0 | hpos
        · exact hH0 i h0.symm fun j ↦ (((V.mem_branchSlackSet_iff τ).mp hsτ).2.2 i j).1 (hup j)
        · exact (hHpos i hpos).2 hu
      · refine ⟨fun _ ↦ ⟨?_, fun hGpos ↦ ?_⟩, fun hfalse ↦ ?_⟩
        · by_cases hcase : 0 < s (Sum.inl i) ∧ s (Sum.inr (i, j)) = 0
          · exact hGpos0 i j hcase.1 hcase.2
          · exact (hGother i j hcase).le
        · exact (hGother i j (fun h ↦ hGpos.ne' h.2)).ge
        · have hnotup : i ∉ upperBlockIndices τ := fun hup ↦ by
            have := hup j; rw [hfalse] at this; exact Bool.noConfusion this
          have hs0 : s (Sum.inl i) = 0 := (((V.mem_branchSlackSet_iff τ).mp hsτ).2.1 i).2 hnotup
          have hy0 : y (Sum.inr (Sum.inr (i, j))) = 0 := hGother i j (fun h ↦ h.1.ne' hs0)
          simp [hy0]
    exact ⟨hx, hs, hred, hc, (hprimal_iff hc).mpr hxstat, hslack_zero σ hs, hslack_zero _ hs_sw⟩
  · rintro ⟨_, _, _, hc, hpf, hsf, hsf'⟩
    have hfeas : V.IsFeasible x s := ⟨hx, hs_box, hc, hs_feas.1, hs_feas.2⟩
    have hxstat := (hprimal_iff hc).mp hpf
    rw [V.slackFlow_eq_zero_iff_coords ρ σ y hbvc hc hs] at hsf
    rw [V.slackFlow_eq_zero_iff_coords ρ _ y hbvc hc hs_sw] at hsf'
    have hξs : -∇ (fun w ↦ V.augmentedLagrangian ρ x w y) s =
        WithLp.toLp 2 (fun q ↦ y (Sum.inr q)) := by
      rw [V.gradient_augmentedLagrangian_s ρ y hc, neg_neg]
    refine ⟨hfeas, hxstat, fun i hpos ↦ ?_, fun i h0 hall ↦ ?_, fun i j hpos hG0 ↦ ?_,
      fun i j hnot ↦ ?_⟩
    · have hup : i ∈ upperBlockIndices σ := by
        by_contra hnotup
        exact hpos.ne' ((((V.mem_branchSlackSet_iff σ).mp hs).2.1 i).2 hnotup)
      exact ⟨(hsf.1 i hup).1 hpos, (hsf.1 i hup).2⟩
    · by_cases hup : i ∈ upperBlockIndices σ
      · exact (hsf.1 i hup).2 (by rw [h0]; exact (hbvc.1 i).2)
      · by_contra hgt
        push Not at hgt
        have hup' : i ∈ upperBlockIndices (V.switchSignature ρ σ x s y) := by
          intro j
          have hyG0 : y (Sum.inr (Sum.inr (i, j))) = 0 := hred i hup j
          rw [switchSignature_def]; dsimp only; rw [hξs]
          cases hσ : σ i j
          · have hsG0 : s (Sum.inr (i, j)) = 0 :=
              le_antisymm ((((V.mem_branchSlackSet_iff σ).mp hs).2.2 i j).2 hσ) (hall j)
            split_ifs with h1 h2 h3
            · exact h2.1.elim
            · rfl
            · exact (h3 ⟨rfl, Or.inr ⟨hyG0, hgt⟩⟩).elim
            · exact (h1 ⟨h0, hsG0⟩).elim
          · split_ifs with h1 h2 h3
            · linarith [h2.2.2]
            · rfl
            · rfl
            · rfl
        have hle := (hsf'.1 i hup').2 (by rw [h0]; exact (hbvc.1 i).2)
        linarith
    · have hup : i ∈ upperBlockIndices σ := by
        by_contra hnotup
        exact hpos.ne' ((((V.mem_branchSlackSet_iff σ).mp hs).2.1 i).2 hnotup)
      exact ((hsf.2 i j).1 (hup j)).1
    · by_cases hup : i ∈ upperBlockIndices σ
      · have htrue : σ i j = true := hup j
        have hle : y (Sum.inr (Sum.inr (i, j))) ≤ 0 := ((hsf.2 i j).1 htrue).1
        rcases eq_or_lt_of_le ((((V.mem_branchSlackSet_iff σ).mp hs).2.2 i j).1 htrue) with
            hG0 | hGpos
        · have hH0 : s (Sum.inl i) = 0 := by
            rcases eq_or_lt_of_le (hs_feas.1 i) with h0 | hpos
            · exact h0.symm
            · exact (hnot ⟨hpos, hG0.symm⟩).elim
          have hyHle : y (Sum.inr (Sum.inl i)) ≤ 0 :=
            (hsf.1 i hup).2 (by rw [hH0]; exact (hbvc.1 i).2)
          by_contra hne
          have hlt : y (Sum.inr (Sum.inr (i, j))) < 0 := lt_of_le_of_ne hle hne
          have hsw : V.switchSignature ρ σ x s y i j = false := by
            rw [switchSignature_def]; dsimp only; rw [hξs]
            split_ifs with h1 h2 h3
            · rfl
            · exact (h2 ⟨htrue, hyHle, hlt⟩).elim
            · exact (h2 ⟨htrue, hyHle, hlt⟩).elim
            · exact (h1 ⟨hH0, hG0.symm⟩).elim
          have hge : 0 ≤ y (Sum.inr (Sum.inr (i, j))) := ((hsf'.2 i j).2 hsw).1
          linarith
        · exact le_antisymm hle (((hsf.2 i j).1 htrue).2 hGpos)
      · exact hred i hup j

/-- **Theorem 14** (`vanishing: alg thm`, existential form): a point `(x, s, y)` is strongly
stationary for `(MPBVCS)` if and only if there exists a branch signature `σ` for which `(x, s, y)`
is a zero-flow equilibrium point. -/
theorem isStronglyStationaryMPBVCS_iff_exists_isZeroFlowPoint
    (V : VerticalMPBVC n nEq nH nG) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {s : SlackVec nH nG} {y : DualVec nEq nH nG}
    (hbvc : V.PreservesBVCStructure)
    (hf : DifferentiableAt ℝ V.obj x)
    (hEq : ∀ k, DifferentiableAt ℝ (V.eqCon k) x)
    (hH : ∀ i, DifferentiableAt ℝ (V.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (V.vanishCon i j) x) :
    V.IsStronglyStationaryMPBVCS x s y ↔ ∃ σ, V.IsZeroFlowPoint ρ σ x s y := by
  classical
  constructor
  · intro hstat
    let σ : BranchSignature nH nG := fun i j ↦ decide (0 ≤ s (Sum.inr (i, j)))
    have hcoords := (V.isStronglyStationaryMPBVCS_iff_coords hbvc).mp hstat
    have hfeas := hcoords.1
    have hsσ : s ∈ V.branchSlackSet σ := by
      rw [V.mem_branchSlackSet_iff]
      refine ⟨hfeas.2.1, fun i ↦ ⟨fun _ ↦ hfeas.2.2.2.1 i, fun hnot ↦ ?_⟩,
        fun i j ↦ ⟨fun ht ↦ ?_, fun hf' ↦ ?_⟩⟩
      · simp only [mem_upperBlockIndices_iff, not_forall, σ, decide_eq_true_eq] at hnot
        rcases hnot with ⟨j, hj⟩
        have hneg : s (Sum.inr (i, j)) < 0 := lt_of_not_ge hj
        rcases eq_or_lt_of_le (hfeas.2.2.2.1 i) with h0 | hpos
        · exact h0.symm
        · linarith [mul_neg_of_neg_of_pos hneg hpos, hfeas.2.2.2.2 i j]
      · simpa [σ] using ht
      · simp only [σ, decide_eq_false_iff_not] at hf'
        exact le_of_not_ge hf'
    have hred : HasReducedMultipliers σ y := by
      intro i hnot j
      have hs0 : s (Sum.inl i) = 0 := (((V.mem_branchSlackSet_iff σ).mp hsσ).2.1 i).2 hnot
      exact hcoords.2.2.2.2.2 i j (fun h ↦ h.1.ne' hs0)
    exact ⟨σ, (V.isStronglyStationaryMPBVCS_iff_isZeroFlowPoint_of_compatible ρ σ hbvc
      hf hEq hH hG hfeas.1 hsσ hred).mp hstat⟩
  · rintro ⟨σ, hzf⟩
    exact (V.isStronglyStationaryMPBVCS_iff_isZeroFlowPoint_of_compatible ρ σ hbvc
      hf hEq hH hG hzf.1 hzf.2.1 hzf.2.2.1).mpr hzf

/-! ### 5. Bi-Active Non-Vacuity Witness for Theorem 14 -/

/-- Concrete bi-active non-vacuity witness for Theorem 14 (`n = 2`, `nEq = 0`, `nH = 1`, `nG = 2`):
there exists a differentiable BVC-preserving `VerticalMPBVC`, a bi-active point `(x, s)` with
`s (Sum.inl 0) = 0` and `s (Sum.inr (0, 0)) = 0`, a nontrivial dual vector `y`, and a signature `σ`
satisfying both `IsStronglyStationaryMPBVCS` and `IsZeroFlowPoint`. -/
theorem exists_biactive_stronglyStationary_and_zeroFlow_witness :
    ∃ (V : VerticalMPBVC 2 0 1 2) (ρ : ℝ) (σ : BranchSignature 1 2)
      (x : EuclideanSpace ℝ (Fin 2)) (s : SlackVec 1 2) (y : DualVec 0 1 2),
      0 < ρ ∧ V.PreservesBVCStructure ∧
        s (Sum.inl 0) = 0 ∧ s (Sum.inr (0, 0)) = 0 ∧
        V.IsStronglyStationaryMPBVCS x s y ∧ V.IsZeroFlowPoint ρ σ x s y := by
  let V : VerticalMPBVC 2 0 1 2 :=
    { obj := fun z ↦ z 0
      eqCon := Fin.elim0
      controlCon := fun _ z ↦ z 0
      vanishCon := fun _ j z ↦ if j = 0 then z 1 else z 1 + 1
      xL := ![⊥, ⊥]
      xU := ![⊤, ⊤]
      sL := fun q ↦ match q with | Sum.inl _ => (-1 : ℝ) | Sum.inr _ => ⊥
      sU := fun q ↦ match q with | Sum.inl _ => (2 : ℝ) | Sum.inr _ => ⊤ }
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let s : SlackVec 1 2 :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun p ↦ if p.2 = 0 then 0 else 1))
  let y : DualVec 0 1 2 :=
    WithLp.toLp 2 (Sum.elim Fin.elim0 (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)))
  let σ : BranchSignature 1 2 := fun _ _ ↦ true
  have hbvc : V.PreservesBVCStructure := by
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    · change ((-1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]; norm_num
    · change ((0 : ℝ) : EReal) < ((2 : ℝ) : EReal)
      rw [EReal.coe_lt_coe_iff]; norm_num
  have hfeas : V.IsFeasible x s := by
    refine ⟨fun k ↦ by fin_cases k <;> simp [V, x], fun q ↦ ?_, ?_, fun _ ↦ le_rfl, fun _ _ ↦ by
      simp [s]⟩
    · rcases q with i | ⟨i, j⟩
      · change ((-1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
      · exact ⟨bot_le, le_top⟩
    · rw [V.equalityResidual_eq_zero_iff]
      refine ⟨fun k ↦ Fin.elim0 k, fun _ ↦ by simp [V, x, s], fun _ j ↦ ?_⟩
      fin_cases j <;> simp [V, x, s]
  have hgradx : ∇ (fun z ↦ V.normalLagrangian z s y) x = 0 := by
    have hzero : (fun z ↦ V.normalLagrangian z s y) = fun _ ↦ (0 : ℝ) := by
      ext z
      rw [normalLagrangian_apply, inner_dual_equalityResidual]
      simp [V, s, y]
    rw [hzero]
    simp [gradient]
  have hstat : V.IsStronglyStationaryMPBVCS x s y := by
    refine ⟨hfeas, fun _ ↦ 1, fun _ _ ↦ 0, ?_, ?_, ?_⟩
    · refine ⟨fun _ h ↦ by simp [s] at h, fun _ _ _ ↦ by norm_num,
        fun _ _ h ↦ by simp [s] at h, fun _ _ _ ↦ rfl⟩
    · rw [hgradx, neg_zero]; exact Optimization.zero_mem_polarCone _
    · have hzero : WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inr (Sum.inl i)) + (1 : ℝ))
          (fun p ↦ y (Sum.inr (Sum.inr p)) + (0 : ℝ))) = (0 : SlackVec 1 2) := by
        ext q
        rcases q with i | ⟨i, j⟩ <;> simp [y]
      rw [hzero]; exact Optimization.zero_mem_polarCone _
  have hsσ : s ∈ V.branchSlackSet σ := by
    rw [V.mem_branchSlackSet_iff]
    refine ⟨hfeas.2.1, fun _ ↦ ⟨fun _ ↦ le_rfl, fun h ↦ (h fun _ ↦ rfl).elim⟩,
      fun _ j ↦ ⟨fun _ ↦ ?_, fun h ↦ Bool.noConfusion h⟩⟩
    fin_cases j <;> simp [s]
  have hred : HasReducedMultipliers σ y := fun _ h ↦ (h fun _ ↦ rfl).elim
  have hdiff_proj : ∀ k : Fin 2,
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hzf : V.IsZeroFlowPoint 1 σ x s y :=
    (V.isStronglyStationaryMPBVCS_iff_isZeroFlowPoint_of_compatible 1 σ hbvc
      (hdiff_proj 0) (fun k ↦ Fin.elim0 k) (fun _ ↦ hdiff_proj 0)
      (fun _ j ↦ by
        fin_cases j
        · simpa [V] using hdiff_proj 1
        · simpa [V] using (hdiff_proj 1).add_const 1)
      hfeas.1 hsσ hred).mp hstat
  exact ⟨V, 1, σ, x, s, y, zero_lt_one, hbvc, rfl, rfl, hstat, hzf⟩

end ProjectedGradientFlow

end VerticalMPBVC

end Papers.arxiv_2609_20368
