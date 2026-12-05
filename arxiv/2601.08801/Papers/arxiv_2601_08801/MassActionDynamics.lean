module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.LaSalleInvariance
public import Papers.arxiv_2601_08801.ReactionNetworks

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Mass-Action Trajectories, Invariance, Omega-Limit Sets, Extinction, and Lyapunov Functions

Dynamical foundations from Definitions 2.3(b), 2.8, 3.1, and 3.2 of Agarwal, Craciun, Deshpande,
and Jin (`arXiv:2601.08801`, 2026), reusing `PaperLib.Analysis.ODE.LaSalleInvariance` and
`PaperLib.Analysis.ODE.AutonomousFlow`:

- **Trajectories and invariance** (Def. 2.3(b) & Footnote 1, recalled from `ODE`):
  `IsTrajectoryOn`, `IsGlobalForwardTrajectory`, `IsTwoSidedTrajectory`, `IsForwardInvariant`,
  `IsInvariant`.
- **Sontag (2001) orthant and compatibility-class invariance** (Def. 2.3(b)):
  `posOrthant`, `nonnegOrthant`, `ReactionNetwork.continuous_massActionDrift_of_hasNatComplexes`,
  `ReactionNetwork.posOrthant_forwardInvariant_of_hasNatComplexes`,
  `ReactionNetwork.sub_mem_stoichiometricSubspace_of_Icc`,
  `ReactionNetwork.stoichiometricCompatibilityClass_forwardInvariant`,
  `ReactionNetwork.mem_closure_stoichiometricCompatibilityClass_of_nonneg`,
  `ReactionNetwork.closure_stoichiometricCompatibilityClass_forwardInvariant`,
  `ReactionNetwork.existsUnique_globalForward_of_bounded_compatibilityClass`.
- **Omega-limit sets** (Def. 2.8): `omegaLimitSet`, `mem_omegaLimitSet_iff_exists_strictMono_seq`,
  `omegaLimitSet_nonempty_of_isBounded`, `omegaLimitSet_isCompact_of_isBounded`,
  `omegaLimitSet_isConnected_of_isBounded`, `tendsto_of_omegaLimitSet_eq_singleton`.
- **Weak and strong extinction** (Def. 3.1):
  `ReactionNetwork.ExhibitsWeakExtinctionIn`, `ReactionNetwork.ExhibitsWeakExtinction`,
  `ReactionNetwork.ExhibitsStrongExtinctionIn`, `ReactionNetwork.ExhibitsStrongExtinction`,
  `liminf_coord_eq_zero_iff_exists_omegaLimitSet_coord_eq_zero`,
  `liminf_coord_eq_zero_frequently_lt`.
- **Lyapunov functions** (Def. 3.2, recalled from `ODE`):
  `lieDeriv`, `IsLyapunovFunctionOn`, `IsStrictLyapunovFunctionOn`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_08801

open Filter Finset Set Topology

/-! ### 1. Trajectories and Invariant Sets (Definition 2.3(b) & Footnote 1) -/

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a trajectory of `ẋ = f(x)` on `I : Set ℝ`. -/
abbrev IsTrajectoryOn := @ODE.IsTrajectoryOn
theorem IsTrajectoryOn.continuousOn {f : E → E} {I : Set ℝ} {x : ℝ → E}
    (hx : IsTrajectoryOn f I x) : ContinuousOn x I := ODE.IsTrajectoryOn.continuousOn hx
theorem IsTrajectoryOn.hasDerivAt_of_mem_interior {f : E → E} {I : Set ℝ} {x : ℝ → E}
    (hx : IsTrajectoryOn f I x) {t : ℝ} (ht : t ∈ interior I) : HasDerivAt x (f (x t)) t :=
  ODE.IsTrajectoryOn.hasDerivAt_of_mem_interior hx ht

/-- A global forward trajectory of `ẋ = f(x)` on `[0, ∞)` starting at `x₀`. -/
abbrev IsGlobalForwardTrajectory := @ODE.IsGlobalForwardTrajectory
theorem IsGlobalForwardTrajectory.hasDerivAt {f : E → E} {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalForwardTrajectory f x₀ x) {t : ℝ} (ht : 0 < t) : HasDerivAt x (f (x t)) t :=
  ODE.IsGlobalForwardTrajectory.hasDerivAt hx ht

/-- A two-sided trajectory of `ẋ = f(x)` defined on all of `ℝ`. -/
abbrev IsTwoSidedTrajectory := @ODE.IsTwoSidedTrajectory
theorem IsTwoSidedTrajectory.continuous {f : E → E} {x : ℝ → E} (hx : IsTwoSidedTrajectory f x) :
    Continuous x := ODE.IsTwoSidedTrajectory.continuous hx
theorem IsTwoSidedTrajectory.isGlobalForwardTrajectory {f : E → E} {x : ℝ → E}
    (hx : IsTwoSidedTrajectory f x) : IsGlobalForwardTrajectory f (x 0) x :=
  ODE.IsTwoSidedTrajectory.isGlobalForwardTrajectory hx

/-- `T ⊆ E` is forward-invariant for `ẋ = f(x)`. -/
abbrev IsForwardInvariant := @ODE.IsForwardInvariant
theorem isForwardInvariant_iff_forall_trajectory {f : E → E} {T : Set E} :
    IsForwardInvariant f T ↔
      ∀ x : ℝ → E, IsTrajectoryOn f (Ici 0) x → x 0 ∈ T → ∀ t ≥ 0, x t ∈ T :=
  ODE.isForwardInvariant_iff_forall_trajectory

/-- `T ⊆ E` is invariant for `ẋ = f(x)` via two-sided trajectories in `T`. -/
abbrev IsInvariant := @ODE.IsInvariant

end Trajectories

/-! ### 2. Sontag (2001) Orthant and Stoichiometric Compatibility Class Invariance -/

section Orthants

/-- The positive orthant `ℝ_{>0}^σ`. -/
@[expose] def posOrthant {σ : Type*} : Set (σ → ℝ) := {x : σ → ℝ | ∀ i, 0 < x i}
/-- The nonnegative orthant `ℝ_{≥0}^σ`. -/
@[expose] def nonnegOrthant {σ : Type*} : Set (σ → ℝ) := {x : σ → ℝ | ∀ i, 0 ≤ x i}
theorem mem_posOrthant_iff {σ : Type*} {x : σ → ℝ} : x ∈ posOrthant ↔ ∀ i, 0 < x i := Iff.rfl
theorem mem_nonnegOrthant_iff {σ : Type*} {x : σ → ℝ} :
    x ∈ nonnegOrthant ↔ ∀ i, 0 ≤ x i := Iff.rfl
theorem posOrthant_subset_nonnegOrthant {σ : Type*} : posOrthant (σ := σ) ⊆ nonnegOrthant :=
  fun _ hx i ↦ (hx i).le
theorem isClosed_nonnegOrthant {σ : Type*} : IsClosed (nonnegOrthant (σ := σ)) := by
  have heq : nonnegOrthant (σ := σ) = ⋂ i : σ, {x : σ → ℝ | 0 ≤ x i} := by
    ext x; simp [nonnegOrthant]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

theorem closure_posOrthant {σ : Type*} [Finite σ] :
    closure (posOrthant (σ := σ)) = nonnegOrthant := by
  let _ := Fintype.ofFinite σ
  refine le_antisymm (closure_minimal posOrthant_subset_nonnegOrthant isClosed_nonnegOrthant) ?_
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨fun i ↦ x i + ε / 2, fun i ↦ by linarith [hx i], ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, show x i - (x i + ε / 2) = -(ε / 2) by ring, abs_neg,
    abs_of_pos (half_pos hε)]
  exact half_lt_self hε

end Orthants

section MassActionInvariance

variable {σ : Type*} [Fintype σ] (G : ReactionNetwork σ)

/-- When `G.HasNatComplexes`, `G.massActionDrift k` agrees with
`(G.toMassActionNetwork hnat k).massActionDrift` on all of `σ → ℝ`. -/
theorem ReactionNetwork.toMassActionNetwork_massActionDrift_eq_all (hnat : G.HasNatComplexes)
    (k : G.E → ℝ) (x : σ → ℝ) :
    (G.toMassActionNetwork hnat k).massActionDrift x = G.massActionDrift k x :=
  G.toMassActionNetwork_massActionDrift_eq hnat k x

/-- When `G.HasNatComplexes`, `G.massActionDrift k` is locally Lipschitz on `σ → ℝ`. -/
theorem ReactionNetwork.locallyLipschitz_massActionDrift (hnat : G.HasNatComplexes) (k : G.E → ℝ) :
    LocallyLipschitz (G.massActionDrift k) := by
  have heq : G.massActionDrift k = (G.toMassActionNetwork hnat k).massActionDrift :=
    funext fun x ↦ (G.toMassActionNetwork_massActionDrift_eq_all hnat k x).symm
  rw [heq]
  exact (G.toMassActionNetwork hnat k).locallyLipschitz_massActionDrift

/-- When `G.HasNatComplexes`, `G.massActionDrift k` is continuous on `σ → ℝ`. -/
theorem ReactionNetwork.continuous_massActionDrift_of_hasNatComplexes (hnat : G.HasNatComplexes)
    (k : G.E → ℝ) : Continuous (G.massActionDrift k) :=
  (G.locallyLipschitz_massActionDrift hnat k).continuous

private noncomputable def localMassActionNetwork (hnat : G.HasNatComplexes) (k : G.E → ℝ) :
    ODE.MassActionNetwork σ G.V G.E ℝ where
  complexMatrix := Matrix.of fun i u ↦ (hnat u.1 u.2 i).choose
  sourceComplex e := ⟨e.1.1, G.source_mem e.1 e.2⟩
  targetComplex e := ⟨e.1.2, G.target_mem e.1 e.2⟩
  rate := k

private lemma localMassActionNetwork_drift_eq (hnat : G.HasNatComplexes) (k : G.E → ℝ)
    (x : σ → ℝ) : (localMassActionNetwork G hnat k).massActionDrift x = G.massActionDrift k x := by
  ext i
  rw [ODE.MassActionNetwork.massActionDrift_apply, ReactionNetwork.massActionDrift_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hmon : (localMassActionNetwork G hnat k).complexMonomial x
      ((localMassActionNetwork G hnat k).sourceComplex e) =
        ReactionNetwork.complexPower x e.1.1 := by
    rw [ODE.MassActionNetwork.complexMonomial_def, ReactionNetwork.complexPower_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hm := (hnat e.1.1 (G.source_mem e.1 e.2) j).choose_spec
    simp only [localMassActionNetwork, Matrix.of_apply]
    conv_rhs => rw [hm, Real.rpow_natCast]
  have hstoich : (localMassActionNetwork G hnat k).stoichiometricMatrixRing ℝ i e =
      e.1.2 i - e.1.1 i := by
    rw [ODE.MassActionNetwork.stoichiometricMatrixRing_apply]
    simp only [localMassActionNetwork, Matrix.of_apply]
    rw [← (hnat e.1.2 (G.target_mem e.1 e.2) i).choose_spec,
      ← (hnat e.1.1 (G.source_mem e.1 e.2) i).choose_spec]
  rw [hstoich, ODE.MassActionNetwork.massActionFlux_def, hmon]
  simp only [localMassActionNetwork]; ring

private lemma nonneg_along_trajectory_of_hasNatComplexes (hnat : G.HasNatComplexes) {k : G.E → ℝ}
    (hk : ∀ e : G.E, 0 ≤ k e) {a b : ℝ} {x : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (G.massActionDrift k (x t)) t)
    (hxa : ∀ i, 0 ≤ x a i) : ∀ t ∈ Icc a b, ∀ i, 0 ≤ x t i :=
  (localMassActionNetwork G hnat k).nonneg_along_trajectory_of_hasDerivAt hk hx_cont
    (fun t ht ↦ by rw [localMassActionNetwork_drift_eq]; exact hx_deriv t ht) hxa

/-- **Sontag (2001) forward invariance of the positive orthant on `[a, b]`**: if `G` has
nonnegative integer complexes (`V ⊂ ℤ_{≥0}^σ`) and nonnegative rate constants, then every
trajectory starting in `ℝ_{>0}^σ` at time `a` stays in `ℝ_{>0}^σ` on `[a, b]`. -/
theorem ReactionNetwork.posOrthant_invariant_Icc_of_hasNatComplexes (hnat : G.HasNatComplexes)
    {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e) {a b : ℝ} {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (G.massActionDrift k (x t)) t)
    (hxa : ∀ i, 0 < x a i) : ∀ t ∈ Icc a b, ∀ i, 0 < x t i := by
  classical
  have hnonneg : ∀ t ∈ Icc a b, ∀ i, 0 ≤ x t i :=
    nonneg_along_trajectory_of_hasNatComplexes G hnat hk hx_cont hx_deriv fun i ↦ (hxa i).le
  intro t ht i
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hxa i
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  obtain ⟨R, hR⟩ :=
    (isCompact_Icc.image_of_continuousOn (hx_cont.mono hsub)).isBounded.subset_closedBall
      (0 : σ → ℝ)
  let B : ℝ := max R 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hx_bd : ∀ s ∈ Icc a t, ∀ j, x s j ≤ B := fun s hs j ↦ by
    have hmem := hR (mem_image_of_mem x hs)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact (le_abs_self (x s j)).trans
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (x s) j).trans (hmem.trans (le_max_left R 1)))
  let c_e : G.E → ℝ := fun e ↦
    k e * B ^ (∑ j : σ, (hnat e.1.1 (G.source_mem e.1 e.2) j).choose) * |e.1.2 i - e.1.1 i|
  let C : ℝ := ∑ e : G.E, c_e e
  have hdrift_lb : ∀ s ∈ Icc a t, -C * x s i ≤ G.massActionDrift k (x s) i := by
    intro s hs
    dsimp only [C]
    rw [ReactionNetwork.massActionDrift_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    let mSrc : σ → ℕ := fun j ↦ (hnat e.1.1 (G.source_mem e.1 e.2) j).choose
    have hmSrc_eq : ∀ j, e.1.1 j = (mSrc j : ℝ) :=
      fun j ↦ (hnat e.1.1 (G.source_mem e.1 e.2) j).choose_spec
    have hpow_nonneg : 0 ≤ ReactionNetwork.complexPower (x s) e.1.1 := by
      rw [ReactionNetwork.complexPower_def]
      refine Finset.prod_nonneg fun j _ ↦ ?_
      rw [hmSrc_eq j, Real.rpow_natCast]
      exact pow_nonneg (hnonneg s (hsub hs) j) _
    cases hm_i : mSrc i with
    | zero =>
      have hdiff_nn : 0 ≤ e.1.2 i - e.1.1 i := by
        rw [hmSrc_eq i, hm_i, Nat.cast_zero, sub_zero,
          (hnat e.1.2 (G.target_mem e.1 e.2) i).choose_spec]
        exact Nat.cast_nonneg _
      have hterm_nn : 0 ≤ k e * ReactionNetwork.complexPower (x s) e.1.1 * (e.1.2 i - e.1.1 i) :=
        mul_nonneg (mul_nonneg (hk e) hpow_nonneg) hdiff_nn
      have hce_nn : 0 ≤ c_e e * x s i :=
        mul_nonneg (mul_nonneg (mul_nonneg (hk e) (pow_nonneg hB_pos.le _)) (abs_nonneg _))
          (hnonneg s (hsub hs) i)
      linarith
    | succ m =>
      have hrest_le : (x s i) ^ m * (∏ j ∈ Finset.univ.erase i, (x s j) ^ mSrc j) ≤
          B ^ (∑ j : σ, mSrc j) := by
        have hsum_split : (∑ j : σ, mSrc j) = m + 1 + ∑ j ∈ Finset.univ.erase i, mSrc j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hm_i]
        have hprod_le : (∏ j ∈ Finset.univ.erase i, (x s j) ^ mSrc j) ≤
            ∏ j ∈ Finset.univ.erase i, B ^ mSrc j :=
          Finset.prod_le_prod₀
            (fun j _ ↦ pow_nonneg (hnonneg s (hsub hs) j) _)
            (fun j _ ↦ pow_le_pow_left₀ (hnonneg s (hsub hs) j) (hx_bd s hs j) _)
        have hpow_le := mul_le_mul (pow_le_pow_left₀ (hnonneg s (hsub hs) i) (hx_bd s hs i) m)
          hprod_le (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hnonneg s (hsub hs) j) _)
          (pow_nonneg hB_pos.le m)
        have hm_le : B ^ m ≤ B ^ (m + 1) := pow_le_pow_right₀ (le_max_right R 1) (Nat.le_succ m)
        have hB_prod : B ^ m * (∏ j ∈ Finset.univ.erase i, B ^ mSrc j) ≤ B ^ (∑ j : σ, mSrc j) :=
          (mul_le_mul_of_nonneg_right hm_le
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hB_pos.le _)).trans_eq (by
              rw [hsum_split, pow_add, pow_add, pow_one, Finset.prod_pow_eq_pow_sum]; ring)
        exact hpow_le.trans hB_prod
      have hmon_eq : ReactionNetwork.complexPower (x s) e.1.1 =
          x s i * ((x s i) ^ m * (∏ j ∈ Finset.univ.erase i, (x s j) ^ mSrc j)) := by
        rw [ReactionNetwork.complexPower_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          show (x s i) ^ (e.1.1 i) = x s i * (x s i) ^ m by
            rw [hmSrc_eq i, hm_i, Real.rpow_natCast, pow_succ'], mul_assoc]
        congr 2; exact Finset.prod_congr rfl fun j _ ↦ by rw [hmSrc_eq j, Real.rpow_natCast]
      have habs : |k e * ReactionNetwork.complexPower (x s) e.1.1 * (e.1.2 i - e.1.1 i)| ≤
          c_e e * x s i := by
        rw [hmon_eq, abs_mul, abs_mul, abs_of_nonneg (hk e),
          abs_of_nonneg (mul_nonneg (hnonneg s (hsub hs) i)
            (mul_nonneg (pow_nonneg (hnonneg s (hsub hs) i) m)
              (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hnonneg s (hsub hs) j) _)))]
        have hprod1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrest_le (hnonneg s (hsub hs) i)) (hk e)
        exact (mul_le_mul_of_nonneg_right hprod1 (abs_nonneg _)).trans_eq
          (by dsimp [c_e, mSrc]; ring)
      linarith [neg_abs_le (k e * ReactionNetwork.complexPower (x s) e.1.1 * (e.1.2 i - e.1.1 i))]
  let g : ℝ → ℝ := fun s ↦ Real.exp (C * s) * x s i
  have hg_cont : ContinuousOn g (Icc a t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_apply i).comp_continuousOn (hx_cont.mono hsub))
  have hg_deriv : ∀ s ∈ interior (Icc a t), HasDerivWithinAt g
      (Real.exp (C * s) * (G.massActionDrift k (x s) i + C * x s i)) (interior (Icc a t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (C * r)) (Real.exp (C * s) * C) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul C).exp
    have hd_x : HasDerivAt (fun r ↦ x r i) (G.massActionDrift k (x s) i) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        s (hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    convert (hd_exp.mul hd_x).hasDerivWithinAt using 1
    ring
  have hg_mono : MonotoneOn g (Icc a t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hg_cont hg_deriv fun s hs ↦ by
      rw [interior_Icc] at hs
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hdrift_lb s (Ioo_subset_Icc_self hs)])
  have hgt_pos : 0 < Real.exp (C * t) * x t i :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hxa i))
      (hg_mono ⟨le_rfl, hat.le⟩ ⟨hat.le, le_rfl⟩ hat.le)
  exact pos_of_mul_pos_right hgt_pos (Real.exp_pos _).le

/-- Forward invariance of `ℝ_{>0}^σ` on `[0, ∞)` for mass-action kinetics with integer
complexes (`G.HasNatComplexes`, Sontag 2001). -/
theorem ReactionNetwork.posOrthant_forwardInvariant_of_hasNatComplexes (hnat : G.HasNatComplexes)
    {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e) :
    IsForwardInvariant (G.massActionDrift k) posOrthant :=
  ODE.isForwardInvariant_iff_forall_trajectory.mpr fun x hx hx0 t ht ↦
    G.posOrthant_invariant_Icc_of_hasNatComplexes hnat hk
      (hx.continuousOn.mono fun _ hs ↦ hs.1)
      (fun s hs ↦ hx.hasDerivAt_of_mem_interior (by rw [interior_Ici]; exact hs.1))
      hx0 t ⟨ht, le_rfl⟩

/-- Any mass-action trajectory on `[a, t]` stays inside its affine stoichiometric shift:
`x t - x a ∈ G.stoichiometricSubspace`. -/
theorem ReactionNetwork.sub_mem_stoichiometricSubspace_of_Icc
    {k : G.E → ℝ} {a t : ℝ} {x : ℝ → σ → ℝ} (hat : a < t)
    (hx_cont : ContinuousOn x (Icc a t))
    (hx_deriv : ∀ s ∈ Ioo a t, HasDerivAt x (G.massActionDrift k (x s)) s) :
    x t - x a ∈ G.stoichiometricSubspace := by
  by_contra hnot
  obtain ⟨φ, hφ_ne, hφ_bot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hφ_zero : ∀ v ∈ G.stoichiometricSubspace, φ v = 0 :=
    fun v hv ↦ (Submodule.mem_bot ℝ).mp (hφ_bot ▸ Submodule.mem_map_of_mem hv)
  let ψ : (σ → ℝ) →L[ℝ] ℝ := φ.toContinuousLinearMap
  have hcont : ContinuousOn (fun s ↦ ψ (x s)) (Icc a t) := ψ.continuous.comp_continuousOn hx_cont
  have hderiv : ∀ s ∈ interior (Icc a t),
      HasDerivWithinAt (fun r ↦ ψ (x r)) 0 (interior (Icc a t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have h1 : HasDerivWithinAt (fun r ↦ ψ (x r)) (ψ (G.massActionDrift k (x s)))
        (interior (Icc a t)) s :=
      (ψ.hasFDerivAt.comp_hasDerivAt s (hx_deriv s hs)).hasDerivWithinAt
    have h0 : ψ (G.massActionDrift k (x s)) = 0 :=
      hφ_zero _ (G.massActionDrift_mem_stoichiometricSubspace k (x s))
    rw [h0] at h1
    exact h1
  have hmono : MonotoneOn (fun s ↦ ψ (x s)) (Icc a t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hcont hderiv (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn (fun s ↦ ψ (x s)) (Icc a t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t) hcont hderiv (fun _ _ ↦ le_rfl)
  have heq : φ (x t) = φ (x a) :=
    le_antisymm (hanti (left_mem_Icc.mpr hat.le) (right_mem_Icc.mpr hat.le) hat.le)
      (hmono (left_mem_Icc.mpr hat.le) (right_mem_Icc.mpr hat.le) hat.le)
  exact hφ_ne (by rw [map_sub, heq, sub_self])

/-- Stoichiometric compatibility class forward invariance: if `G.HasNatComplexes` and
`∀ e, 0 ≤ k e`, then `G.stoichiometricCompatibilityClass x₀` is forward-invariant under
`G.massActionDrift k`. -/
theorem ReactionNetwork.stoichiometricCompatibilityClass_forwardInvariant (hnat : G.HasNatComplexes)
    {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e) (x₀ : σ → ℝ) :
    IsForwardInvariant (G.massActionDrift k) (G.stoichiometricCompatibilityClass x₀) := by
  refine ODE.isForwardInvariant_iff_forall_trajectory.mpr fun x hx hx0 t ht ↦ ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hx0.1
    have hdiff_mem : x t - x 0 ∈ G.stoichiometricSubspace :=
      G.sub_mem_stoichiometricSubspace_of_Icc ht_pos
        (hx.continuousOn.mono fun _ hs ↦ hs.1)
        (fun s hs ↦ hx.hasDerivAt_of_mem_interior (by rw [interior_Ici]; exact hs.1))
    rw [show x t - x₀ = (x t - x 0) + (x 0 - x₀) by abel]
    exact Submodule.add_mem _ hdiff_mem hx0.1
  · exact (ODE.isForwardInvariant_iff_forall_trajectory.mp
      (G.posOrthant_forwardInvariant_of_hasNatComplexes hnat hk)) x hx hx0.2 t ht

end MassActionInvariance

section StoichClosure

variable {σ : Type*} (G : ReactionNetwork σ)

/-- The closure of `G.stoichiometricCompatibilityClass x₀` is contained in
`(x₀ + 𝒮_G) ∩ ℝ_{≥0}^σ`. -/
theorem ReactionNetwork.closure_stoichiometricCompatibilityClass_subset (x₀ : σ → ℝ) :
    closure (G.stoichiometricCompatibilityClass x₀) ⊆
      {x : σ → ℝ | (x - x₀ ∈ G.stoichiometricSubspace) ∧ ∀ i, 0 ≤ x i} := by
  refine closure_minimal (fun x hx ↦ ⟨hx.1, fun i ↦ (hx.2 i).le⟩) ?_
  have haff_closed : IsClosed {x : σ → ℝ | x - x₀ ∈ G.stoichiometricSubspace} := by
    have hfd : FiniteDimensional ℝ G.stoichiometricSubspace :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    exact (Submodule.isClosed_of_finiteDimensional G.stoichiometricSubspace).preimage
      (continuous_id.sub continuous_const)
  exact haff_closed.inter isClosed_nonnegOrthant

/-- Any nonnegative vector `z` in `xhat + 𝒮_G` lies in
`closure (G.stoichiometricCompatibilityClass xhat)` whenever that compatibility class is
inhabited by some `x₀`. -/
theorem ReactionNetwork.mem_closure_stoichiometricCompatibilityClass_of_nonneg
    {xhat x₀ z : σ → ℝ} (hx₀ : x₀ ∈ G.stoichiometricCompatibilityClass xhat)
    (hz_sub : z - xhat ∈ G.stoichiometricSubspace) (hz_nn : ∀ i, 0 ≤ z i) :
    z ∈ closure (G.stoichiometricCompatibilityClass xhat) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let y : ℕ → σ → ℝ := fun n ↦ (1 - δ n) • z + δ n • x₀
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hδ_lt : ∀ n : ℕ, δ n < 1 := fun n ↦ by
    dsimp [δ]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hy_mem : ∀ n : ℕ, y n ∈ G.stoichiometricCompatibilityClass xhat := fun n ↦ by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [show y n - xhat = (1 - δ n) • (z - xhat) + δ n • (x₀ - xhat) by ext i; simp [y]; ring]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz_sub) (Submodule.smul_mem _ _ hx₀.1)
    · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg (by linarith [hδ_lt n] : 0 ≤ 1 - δ n) (hz_nn i),
        mul_pos (hδ_pos n) (hx₀.2 i)]
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hy_lim : Tendsto y atTop (𝓝 z) := by
    have h1 : Tendsto (fun n ↦ (1 - δ n) • z) atTop (𝓝 ((1 - (0 : ℝ)) • z)) :=
      (tendsto_const_nhds.sub hδ_lim).smul tendsto_const_nhds
    have h2 : Tendsto (fun n ↦ δ n • x₀) atTop (𝓝 ((0 : ℝ) • x₀)) :=
      hδ_lim.smul tendsto_const_nhds
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using h1.add h2
  exact mem_closure_of_tendsto hy_lim (Eventually.of_forall hy_mem)

end StoichClosure

section MassActionClosureInvariance

variable {σ : Type*} [Fintype σ] (G : ReactionNetwork σ)

/-- `closure (G.stoichiometricCompatibilityClass x₀)` is invariant on `[a, b]` under
`G.massActionDrift k` when `G.HasNatComplexes` and `∀ e, 0 ≤ k e`. -/
theorem ReactionNetwork.closure_stoichiometricCompatibilityClass_invariant_Icc
    (hnat : G.HasNatComplexes) {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e) (x₀ : σ → ℝ)
    {a b : ℝ} {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (G.massActionDrift k (x t)) t)
    (hxa : x a ∈ closure (G.stoichiometricCompatibilityClass x₀)) :
    ∀ t ∈ Icc a b, x t ∈ closure (G.stoichiometricCompatibilityClass x₀) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hxa
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsub_cl := G.closure_stoichiometricCompatibilityClass_subset x₀ hxa
  have hnonneg : ∀ s ∈ Icc a t, ∀ i, 0 ≤ x s i :=
    nonneg_along_trajectory_of_hasNatComplexes G hnat hk (hx_cont.mono hsub)
      (fun s hs ↦ hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) hsub_cl.2
  have hdiff_mem : x t - x a ∈ G.stoichiometricSubspace :=
    G.sub_mem_stoichiometricSubspace_of_Icc hat (hx_cont.mono hsub)
      (fun s hs ↦ hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have haff_t : x t - x₀ ∈ G.stoichiometricSubspace := by
    rw [show x t - x₀ = (x t - x a) + (x a - x₀) by abel]
    exact Submodule.add_mem _ hdiff_mem hsub_cl.1
  obtain ⟨y₀, hy₀_mem⟩ := closure_nonempty_iff.mp ⟨x a, hxa⟩
  exact G.mem_closure_stoichiometricCompatibilityClass_of_nonneg hy₀_mem haff_t
    (hnonneg t ⟨hat.le, le_rfl⟩)

/-- `closure (G.stoichiometricCompatibilityClass x₀)` is forward-invariant under
`G.massActionDrift k` when `G.HasNatComplexes` and `∀ e, 0 ≤ k e`. -/
theorem ReactionNetwork.closure_stoichiometricCompatibilityClass_forwardInvariant
    (hnat : G.HasNatComplexes) {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e) (x₀ : σ → ℝ) :
    IsForwardInvariant (G.massActionDrift k)
      (closure (G.stoichiometricCompatibilityClass x₀)) :=
  ODE.isForwardInvariant_iff_forall_trajectory.mpr fun x hx hx0 t ht ↦
    G.closure_stoichiometricCompatibilityClass_invariant_Icc hnat hk x₀
      (hx.continuousOn.mono fun _ hs ↦ hs.1)
      (fun s hs ↦ hx.hasDerivAt_of_mem_interior (by rw [interior_Ici]; exact hs.1))
      hx0 t ⟨ht, le_rfl⟩

/-- **Global forward existence and uniqueness on bounded compatibility classes**: if
`G.HasNatComplexes`, `∀ e, 0 ≤ k e`, `x₀ ∈ G.stoichiometricCompatibilityClass x₀`, and
`G.stoichiometricCompatibilityClass x₀` is bounded, then there exists a unique global forward
trajectory `x : ℝ → σ → ℝ` of `G.massActionDrift k` starting at `x₀`, and it stays in
`G.stoichiometricCompatibilityClass x₀` for all `t ≥ 0`. -/
theorem ReactionNetwork.existsUnique_globalForward_of_bounded_compatibilityClass
    (hnat : G.HasNatComplexes) {k : G.E → ℝ} (hk : ∀ e : G.E, 0 ≤ k e)
    {x₀ : σ → ℝ} (hx₀ : x₀ ∈ G.stoichiometricCompatibilityClass x₀)
    (hbdd : Bornology.IsBounded (G.stoichiometricCompatibilityClass x₀)) :
    ∃ x : ℝ → σ → ℝ,
      IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x ∧
      (∀ t ≥ 0, x t ∈ G.stoichiometricCompatibilityClass x₀) ∧
      ∀ y : ℝ → σ → ℝ, IsGlobalForwardTrajectory (G.massActionDrift k) x₀ y →
        EqOn y x (Ici 0) := by
  let K : Set (σ → ℝ) := closure (G.stoichiometricCompatibilityClass x₀)
  have hv : ContDiffOn ℝ 1 (G.massActionDrift k) Set.univ := by
    have heq : G.massActionDrift k = (G.toMassActionNetwork hnat k).massActionDrift :=
      funext fun z ↦ (G.toMassActionNetwork_massActionDrift_eq_all hnat k z).symm
    rw [heq]
    exact ((G.toMassActionNetwork hnat k).contDiff_massActionDrift.of_le le_top).contDiffOn
  have htrap : ∀ (T : ℝ) (γ : ℝ → σ → ℝ), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ Set.univ ∧ HasDerivWithinAt γ (G.massActionDrift k (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    refine G.closure_stoichiometricCompatibilityClass_invariant_Icc hnat hk x₀
      (fun s hs ↦ ((hγ s (hsub hs)).2.mono Icc_subset_Ici_self).continuousWithinAt)
      (fun s hs ↦ (hγ s (hsub (Ioo_subset_Icc_self hs))).2.hasDerivAt (Ici_mem_nhds hs.1))
      (by rw [hγ0]; exact subset_closure hx₀) t ⟨ht.1, le_rfl⟩
  obtain ⟨x, hx0, hx_sol, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv (mem_univ x₀)
      hbdd.isCompact_closure (subset_univ K) htrap
  have hx_traj : IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x :=
    ⟨hx0, fun t ht ↦ (hx_sol t ht).2.2.hasDerivWithinAt⟩
  refine ⟨x, hx_traj, fun t ht ↦ ?_, fun y hy ↦ huniq y hy.1 fun t ht ↦ ⟨mem_univ _, hy.2 t ht⟩⟩
  exact (ODE.isForwardInvariant_iff_forall_trajectory.mp
    (G.stoichiometricCompatibilityClass_forwardInvariant hnat hk x₀)) x hx_traj.2
    (by rw [hx_traj.1]; exact hx₀) t ht

end MassActionClosureInvariance

/-! ### 3. Omega-Limit Sets (Definition 2.8) -/

section OmegaLimitSet

/-- The omega-limit set `ω(x₀) = {x ∈ ℝ_{≥0}^σ | ∃ t_k → ∞, lim_{k→∞} x(t_k) = x}` of a
trajectory `x : ℝ → σ → ℝ`. -/
def omegaLimitSet {σ : Type*} (x : ℝ → σ → ℝ) : Set (σ → ℝ) :=
  {z ∈ nonnegOrthant | z ∈ ODE.omegaLimitSet x}

theorem mem_omegaLimitSet_iff {σ : Type*} {x : ℝ → σ → ℝ} {z : σ → ℝ} :
    z ∈ omegaLimitSet x ↔ z ∈ nonnegOrthant ∧ z ∈ ODE.omegaLimitSet x := Iff.rfl

theorem omegaLimitSet_def {σ : Type*} (x : ℝ → σ → ℝ) :
    omegaLimitSet x = {z ∈ nonnegOrthant | z ∈ ODE.omegaLimitSet x} :=
  Set.ext fun _ ↦ mem_omegaLimitSet_iff

theorem omegaLimitSet_subset_nonnegOrthant {σ : Type*} (x : ℝ → σ → ℝ) :
    omegaLimitSet x ⊆ nonnegOrthant :=
  fun _ hz ↦ hz.1

theorem omegaLimitSet_subset_ODE_omegaLimitSet {σ : Type*} (x : ℝ → σ → ℝ) :
    omegaLimitSet x ⊆ ODE.omegaLimitSet x :=
  fun _ hz ↦ hz.2

theorem isClosed_omegaLimitSet {σ : Type*} (x : ℝ → σ → ℝ) :
    IsClosed (omegaLimitSet x) :=
  isClosed_nonnegOrthant.inter (ODE.isClosed_omegaLimitSet x)

/-- Sequential characterization of `omegaLimitSet x`. -/
theorem mem_omegaLimitSet_iff_exists_seq {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ} {z : σ → ℝ} :
    z ∈ omegaLimitSet x ↔
      (∀ i, 0 ≤ z i) ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (x ∘ t) atTop (𝓝 z) := by
  simp only [omegaLimitSet, Set.mem_ofPred_eq, nonnegOrthant, ODE.mem_omegaLimitSet_iff_exists_seq]

/-- Increasing-sequence characterization of `omegaLimitSet x` (Definition 2.8). -/
theorem mem_omegaLimitSet_iff_exists_strictMono_seq {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ}
    {z : σ → ℝ} :
    z ∈ omegaLimitSet x ↔
      (∀ i, 0 ≤ z i) ∧ ∃ t : ℕ → ℝ,
        StrictMono t ∧ Tendsto t atTop atTop ∧ Tendsto (x ∘ t) atTop (𝓝 z) := by
  simp only [omegaLimitSet, Set.mem_ofPred_eq, nonnegOrthant,
    ODE.mem_omegaLimitSet_iff_exists_strictMono_seq]

/-- When `x t ∈ ℝ_{≥0}^σ` for all `t ≥ 0`, `omegaLimitSet x` coincides with
`ODE.omegaLimitSet x`. -/
theorem omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg {σ : Type*} {x : ℝ → σ → ℝ}
    (hnonneg : ∀ t ≥ 0, ∀ i, 0 ≤ x t i) :
    omegaLimitSet x = ODE.omegaLimitSet x := by
  refine le_antisymm (omegaLimitSet_subset_ODE_omegaLimitSet x) fun z hz ↦ ⟨?_, hz⟩
  have hcl : z ∈ closure (x '' Ici 0) :=
    (ODE.omegaLimitSet_eq_iInter_closure x ▸ hz) |> fun h ↦ mem_iInter.mp h 0
  exact closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hnonneg t ht) isClosed_nonnegOrthant hcl

theorem omegaLimitSet_subset_closure_stoichiometricCompatibilityClass
    {σ : Type*} (G : ReactionNetwork σ) {x₀ : σ → ℝ} {x : ℝ → σ → ℝ}
    (hx : ∀ t ≥ 0, x t ∈ G.stoichiometricCompatibilityClass x₀) :
    omegaLimitSet x ⊆ closure (G.stoichiometricCompatibilityClass x₀) := by
  intro z hz
  have hcl : z ∈ closure (x '' Ici 0) :=
    (ODE.omegaLimitSet_eq_iInter_closure x ▸ hz.2) |> fun h ↦ mem_iInter.mp h 0
  exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hx t ht) hcl

theorem omegaLimitSet_nonempty_of_isBounded {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ}
    (hnonneg : ∀ t ≥ 0, ∀ i, 0 ≤ x t i) (hbdd : Bornology.IsBounded (x '' Ici 0)) :
    (omegaLimitSet x).Nonempty := by
  let _ := Fintype.ofFinite σ
  rw [omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg hnonneg]
  exact ODE.nonempty_omegaLimitSet_of_isBounded hbdd

theorem omegaLimitSet_isCompact_of_isBounded {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ}
    (hbdd : Bornology.IsBounded (x '' Ici 0)) :
    IsCompact (omegaLimitSet x) := by
  let _ := Fintype.ofFinite σ
  exact (ODE.isCompact_omegaLimitSet_of_isBounded hbdd).of_isClosed_subset
    (isClosed_omegaLimitSet x) (omegaLimitSet_subset_ODE_omegaLimitSet x)

theorem omegaLimitSet_isConnected_of_isBounded {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ}
    (hnonneg : ∀ t ≥ 0, ∀ i, 0 ≤ x t i)
    (hcont : ContinuousOn x (Ici 0)) (hbdd : Bornology.IsBounded (x '' Ici 0)) :
    IsConnected (omegaLimitSet x) := by
  let _ := Fintype.ofFinite σ
  rw [omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg hnonneg]
  exact ODE.isConnected_omegaLimitSet_of_isBounded hcont hbdd

/-- If `x` is bounded on `[0, ∞)` in `ℝ^σ` (`[Finite σ]`) and `omegaLimitSet x = {z}`, then
`x t → z` as `t → ∞`. -/
theorem tendsto_of_omegaLimitSet_eq_singleton {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ}
    (hnonneg : ∀ t ≥ 0, ∀ i, 0 ≤ x t i) (hbdd : Bornology.IsBounded (x '' Ici 0))
    {z : σ → ℝ} (hω : omegaLimitSet x = {z}) :
    Tendsto x atTop (𝓝 z) := by
  let _ := Fintype.ofFinite σ
  have hω' : ODE.omegaLimitSet x = {z} :=
    (omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg hnonneg).symm.trans hω
  have hdist := ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd
  rw [hω'] at hdist
  simp only [Metric.infDist_singleton] at hdist
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

end OmegaLimitSet

/-! ### 4. Weak and Strong Extinction (Definition 3.1) -/

section Extinction

variable {σ : Type*} [Fintype σ] (G : ReactionNetwork σ)

/-- `(G, k)` exhibits **weak extinction in species `i`** if for some initial condition
`x₀ ∈ ℝ_{>0}^σ`, there exists a positive global forward trajectory `x(t)` with
`liminf_{t → ∞} x_i(t) = 0` and `∀ ε > 0, ∃ᶠ t in atTop, x t i < ε` (ruling out divergence
to `+∞`). -/
def ReactionNetwork.ExhibitsWeakExtinctionIn (k : G.E → ℝ) (i : σ) : Prop :=
  ∃ x₀ : σ → ℝ, (∀ j, 0 < x₀ j) ∧
    ∃ x : ℝ → σ → ℝ,
      IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x ∧
      (∀ t ≥ 0, ∀ j, 0 < x t j) ∧
      Filter.liminf (fun t ↦ x t i) atTop = 0 ∧
      ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε

theorem ReactionNetwork.exhibitsWeakExtinctionIn_iff {k : G.E → ℝ} {i : σ} :
    G.ExhibitsWeakExtinctionIn k i ↔
      ∃ x₀ : σ → ℝ, (∀ j, 0 < x₀ j) ∧
        ∃ x : ℝ → σ → ℝ,
          IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x ∧
          (∀ t ≥ 0, ∀ j, 0 < x t j) ∧
          Filter.liminf (fun t ↦ x t i) atTop = 0 ∧
          ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε := Iff.rfl

/-- `(G, k)` exhibits **weak extinction** if it exhibits weak extinction in some species `i : σ`. -/
def ReactionNetwork.ExhibitsWeakExtinction (k : G.E → ℝ) : Prop :=
  ∃ i : σ, G.ExhibitsWeakExtinctionIn k i
theorem ReactionNetwork.exhibitsWeakExtinction_iff {k : G.E → ℝ} :
    G.ExhibitsWeakExtinction k ↔ ∃ i : σ, G.ExhibitsWeakExtinctionIn k i := Iff.rfl

/-- `(G, k)` exhibits **strong extinction in species `i`** if for some initial condition
`x₀ ∈ ℝ_{>0}^σ`, there exists a positive global forward trajectory `x(t)` with
`lim_{t → ∞} x_i(t) = 0`. -/
def ReactionNetwork.ExhibitsStrongExtinctionIn (k : G.E → ℝ) (i : σ) : Prop :=
  ∃ x₀ : σ → ℝ, (∀ j, 0 < x₀ j) ∧
    ∃ x : ℝ → σ → ℝ,
      IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x ∧
      (∀ t ≥ 0, ∀ j, 0 < x t j) ∧
      Tendsto (fun t ↦ x t i) atTop (𝓝 0)
theorem ReactionNetwork.exhibitsStrongExtinctionIn_iff {k : G.E → ℝ} {i : σ} :
    G.ExhibitsStrongExtinctionIn k i ↔
      ∃ x₀ : σ → ℝ, (∀ j, 0 < x₀ j) ∧
        ∃ x : ℝ → σ → ℝ,
          IsGlobalForwardTrajectory (G.massActionDrift k) x₀ x ∧
          (∀ t ≥ 0, ∀ j, 0 < x t j) ∧
          Tendsto (fun t ↦ x t i) atTop (𝓝 0) := Iff.rfl

/-- `(G, k)` exhibits **strong extinction** if it exhibits strong extinction in some species
`i : σ`. -/
def ReactionNetwork.ExhibitsStrongExtinction (k : G.E → ℝ) : Prop :=
  ∃ i : σ, G.ExhibitsStrongExtinctionIn k i
theorem ReactionNetwork.exhibitsStrongExtinction_iff {k : G.E → ℝ} :
    G.ExhibitsStrongExtinction k ↔ ∃ i : σ, G.ExhibitsStrongExtinctionIn k i := Iff.rfl

/-- Strong extinction in species `i` implies weak extinction in species `i`. -/
theorem ReactionNetwork.ExhibitsStrongExtinctionIn.exhibitsWeakExtinctionIn {k : G.E → ℝ} {i : σ}
    (h : G.ExhibitsStrongExtinctionIn k i) : G.ExhibitsWeakExtinctionIn k i := by
  obtain ⟨x₀, hx₀, x, hx, hpos, hlim⟩ := h
  exact ⟨x₀, hx₀, x, hx, hpos, hlim.liminf_eq,
    fun ε hε ↦ (hlim.eventually_lt_const hε).frequently⟩

/-- Strong extinction implies weak extinction. -/
theorem ReactionNetwork.ExhibitsStrongExtinction.exhibitsWeakExtinction {k : G.E → ℝ}
    (h : G.ExhibitsStrongExtinction k) : G.ExhibitsWeakExtinction k := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.exhibitsWeakExtinctionIn⟩

end Extinction

private lemma isCoboundedUnder_coord_of_isBounded {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ}
    (hbdd : Bornology.IsBounded (x '' Ici 0)) (i : σ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ x t i) := by
  let _ := Fintype.ofFinite σ
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : σ → ℝ)
  refine ⟨|R| + 1, fun a ha ↦ ?_⟩
  rw [eventually_map] at ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ha.and (eventually_ge_atTop (0 : ℝ)))
  have hmem := hR (mem_image_of_mem x (le_max_right T 0))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hle : x (max T 0) i ≤ |R| :=
    (le_abs_self _).trans
      ((Real.norm_eq_abs (x (max T 0) i) ▸ norm_le_pi_norm (x (max T 0)) i).trans
        (hmem.trans (le_abs_self R)))
  linarith [(hT (max T 0) (le_max_left T 0)).1]

/-- For a bounded nonnegative trajectory `x : ℝ → σ → ℝ`, `liminf_{t→∞} x_i(t) = 0`
iff there exists `z ∈ omegaLimitSet x` with `z i = 0`. -/
theorem liminf_coord_eq_zero_iff_exists_omegaLimitSet_coord_eq_zero
    {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ} (hnonneg : ∀ t ≥ 0, ∀ j, 0 ≤ x t j)
    (hbdd : Bornology.IsBounded (x '' Ici 0)) (i : σ) :
    Filter.liminf (fun t ↦ x t i) atTop = 0 ↔ ∃ z ∈ omegaLimitSet x, z i = 0 := by
  let _ := Fintype.ofFinite σ
  have hcobdd := isCoboundedUnder_coord_of_isBounded hbdd i
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (fun t ↦ x t i) :=
    ⟨0, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hnonneg t ht i⟩
  constructor
  · intro hliminf
    have hex : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧ x t i < 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hfreq : ∃ᶠ t in atTop, x t i < 1 / ((k : ℝ) + 1) :=
        frequently_lt_of_liminf_lt hcobdd (hliminf.symm ▸ by positivity)
      exact frequently_atTop.mp hfreq k
    choose t ht_ge ht_lt using hex
    obtain ⟨z, _, φ, hφ, hconv⟩ := hbdd.isCompact_closure.tendsto_subseq (x := x ∘ t) fun k ↦
      subset_closure ⟨t k, (Nat.cast_nonneg k).trans (ht_ge k), rfl⟩
    have hzω : z ∈ omegaLimitSet x := by
      rw [mem_omegaLimitSet_iff_exists_seq]
      refine ⟨fun j ↦ ?_, t ∘ φ,
        (tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop, hconv⟩
      exact ge_of_tendsto' ((continuous_apply j).continuousAt.tendsto.comp hconv) fun k ↦
        hnonneg (t (φ k)) ((Nat.cast_nonneg _).trans (ht_ge (φ k))) j
    refine ⟨z, hzω, le_antisymm ?_ (hzω.1 i)⟩
    have hbound_i : Tendsto (fun k : ℕ ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
    exact le_of_tendsto_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hconv) hbound_i
      fun k ↦ (ht_lt (φ k)).le
  · rintro ⟨z, hzω, hzi⟩
    rw [mem_omegaLimitSet_iff_exists_seq] at hzω
    obtain ⟨_, t, ht_lim, hconv⟩ := hzω
    have hconv_i : Tendsto (fun k ↦ x (t k) i) atTop (𝓝 0) := by
      rw [← hzi]; exact (continuous_apply i).continuousAt.tendsto.comp hconv
    refine le_antisymm ?_ (le_liminf_of_le hcobdd <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hnonneg t ht i)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine liminf_le_of_frequently_le ?_ hbdd_below
    rw [frequently_atTop]
    intro T
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_lim.eventually (eventually_ge_atTop (max T 0)))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hconv_i ε hε
    have hTN : max T 0 ≤ t (max N₁ N₂) := hN₁ _ (le_max_left _ _)
    refine ⟨t (max N₁ N₂), (le_max_left T 0).trans hTN, ?_⟩
    have hd := hN₂ (max N₁ N₂) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (hnonneg _ ((le_max_right T 0).trans hTN) i)] at hd
    exact hd.le

/-- For a bounded nonnegative trajectory `x : ℝ → σ → ℝ` with `liminf_{t→∞} x_i(t) = 0`,
`x_i(t)` visits `(0, ε)` for arbitrarily large `t`. -/
theorem liminf_coord_eq_zero_frequently_lt
    {σ : Type*} [Finite σ] {x : ℝ → σ → ℝ} (hnonneg : ∀ t ≥ 0, ∀ j, 0 ≤ x t j)
    (hbdd : Bornology.IsBounded (x '' Ici 0)) {i : σ}
    (hlim : Filter.liminf (fun t ↦ x t i) atTop = 0) :
    ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε := by
  obtain ⟨z, hzω, hzi⟩ :=
    (liminf_coord_eq_zero_iff_exists_omegaLimitSet_coord_eq_zero hnonneg hbdd i).mp hlim
  rw [mem_omegaLimitSet_iff_exists_seq] at hzω
  obtain ⟨_, t, ht_lim, hconv⟩ := hzω
  have hconv_i : Tendsto (fun k ↦ x (t k) i) atTop (𝓝 0) := by
    rw [← hzi]; exact (continuous_apply i).continuousAt.tendsto.comp hconv
  intro ε hε
  rw [frequently_atTop]
  intro T
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_lim.eventually (eventually_ge_atTop T))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hconv_i.eventually_lt_const hε)
  exact ⟨t (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

/-! ### 5. Lyapunov and Strict Lyapunov Functions (Definition 3.2) -/

section LyapunovFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional (Lie) derivative `V̇(x) = ∇V(x) · f(x)` of `V : E → ℝ` along `f : E → E`. -/
noncomputable abbrev lieDeriv := @ODE.lieDeriv
theorem lieDeriv_def (f : E → E) (V : E → ℝ) (x : E) : lieDeriv f V x = fderiv ℝ V x (f x) :=
  ODE.lieDeriv_def f V x
theorem hasDerivAt_comp_trajectory {V : E → ℝ} {f : E → E} {x : ℝ → E} {t : ℝ}
    (hV : DifferentiableAt ℝ V (x t)) (hx : HasDerivAt x (f (x t)) t) :
    HasDerivAt (fun s ↦ V (x s)) (lieDeriv f V (x t)) t := ODE.hasDerivAt_comp_trajectory hV hx
theorem lieDeriv_linear {σ : Type*} [Fintype σ] (w : σ → ℝ)
    (f : (σ → ℝ) → (σ → ℝ)) (x : σ → ℝ) :
    lieDeriv f (fun z : σ → ℝ ↦ ∑ i : σ, w i * z i) x = ∑ i : σ, w i * f x i :=
  ODE.lieDeriv_linear w f x

/-- A function `V` is a **Lyapunov function** for `ẋ = f(x)` on `D` (recalled from `ODE`). -/
abbrev IsLyapunovFunctionOn := @ODE.IsLyapunovFunctionOn
theorem IsLyapunovFunctionOn.of_contDiff {f : E → E} {D : Set E} {V : E → ℝ}
    (hV : ContDiff ℝ 1 V) (hnonconst : ¬ ∃ c : ℝ, ∀ x ∈ D, V x = c)
    (hnonpos : ∀ x ∈ D, lieDeriv f V x ≤ 0) : IsLyapunovFunctionOn f D V :=
  ODE.IsLyapunovFunctionOn.of_contDiff hV hnonconst hnonpos

/-- A Lyapunov function `V` on `D` is a **strict Lyapunov function** on `D` if
`lieDeriv f V x = 0 ↔ f x = 0` for all `x ∈ D`. -/
abbrev IsStrictLyapunovFunctionOn := @ODE.IsStrictLyapunovFunctionOn

end LyapunovFunctions

end Papers.arxiv_2601_08801
