module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margherita Bertè, Thierry Njougouo, Paolo
   Sarti, Tommaso Gili, "Conditional preservation of chimera states under equitable network
   coarse-graining", arXiv:2609.28733 (v1), https://arxiv.org/abs/2609.28733v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28733.EquitableQuotient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transverse Stability, Stabilization, and Macroscopic Chimera Diagnostics

This module formalizes the orthogonal transverse decomposition, transverse stabilization and
Lyapunov exponent shift, and macroscopic chimera diagnostics from `arXiv:2609.28733v1`:

1. **Cluster averaging and orthogonal transverse decomposition (`SM IV`, Eqs. (13)–(15))**:
   Given a partition `π : V → K`, we define the cluster mean `clusterMean π X α`, the cluster
   projection `clusterProj π X = liftState π (clusterMean π X)` onto the cluster-synchronous
   subspace `Δ_π`, and the orthogonal transverse component `transverseComponent π X = X -
   clusterProj π X`. We prove idempotence, exact characterization `transverseComponent π X = 0 ↔
   X ∈ Δ_π`, orthogonality `clusterInner (clusterProj π X) (transverseComponent π X) = 0`, the
   Pythagorean identity, and bounds `0 ≤ relativeTransverseDist π X ≤ 1` for `d_⊥`.
2. **Transverse stabilization and variational Lyapunov shift (`SM IV`, Eqs. (16)–(17))**:
   We define the stabilized vector field `stabilizedVectorField π F γ_⊥ X = F X - γ_⊥ • X_⊥`,
   prove that it agrees identically with `F` on `Δ_π` (leaving exact FHN and Stuart–Landau
   cluster-synchronous trajectories invariant), and prove that the stabilized variational operator
   `DF - γ_⊥ • transverseProjLM π` shifts every transverse eigenvalue by `-γ_⊥`, rescales
   transverse variational trajectories by `exp (-γ_⊥ * t)`, and shifts finite-time and asymptotic
   transverse growth rates by `-γ_⊥`.
3. **Macroscopic diagnostics (`Eq. (6)`, `SM III`, `SM VI`)**:
   We formalize the incoherent percentage `incoherentPercentage` (`N_incoh`), the 1D empirical
   first Wasserstein distance `empiricalWasserstein1` (`W_1`) via `Tuple.sort`, and the
   coherent-reference-centered Wasserstein distance `centeredEmpiricalWasserstein1`
   (`W_1^{(Δω)}`), proving metric axioms, permutation invariance, and shift invariance.

## Main declarations

- `Papers.arxiv_2609_28733.clusterMean`: Cell average `\bar{X}_α` on cluster `C_α`.
- `Papers.arxiv_2609_28733.clusterProj`: Orthogonal projection onto `Δ_π`.
- `Papers.arxiv_2609_28733.transverseComponent`: Transverse deviation `X_⊥ = X - clusterProj π X`.
- `Papers.arxiv_2609_28733.clusterInner_clusterProj_transverseComponent`: Orthogonality of
  `Δ_π` and `Δ_π^⊥`.
- `Papers.arxiv_2609_28733.relativeTransverseDist`: Relative transverse distance
  `d_⊥ = ‖X_⊥‖_2 / ‖X‖_2`.
- `Papers.arxiv_2609_28733.stabilizedVectorField`: Transverse-stabilized vector field
  `F(X) - γ_⊥ X_⊥`.
- `Papers.arxiv_2609_28733.stabilizedVariationalOp_eigenpair`: Transverse eigenvalue shift
  `λ_0 ↦ λ_0 - γ_⊥`.
- `Papers.arxiv_2609_28733.finiteTimeGrowthRate_stabilized`: Transverse growth-rate shift
  `λ_⊥(γ_⊥) = λ_⊥(0) - γ_⊥`.
- `Papers.arxiv_2609_28733.incoherentPercentage`: Macroscopic incoherent fraction `N_incoh (%)`.
- `Papers.arxiv_2609_28733.empiricalWasserstein1`: 1D empirical first Wasserstein distance `W_1`.
- `Papers.arxiv_2609_28733.centeredEmpiricalWasserstein1`: Centered empirical Wasserstein
  distance `W_1^{(Δω)}`.

## Source correspondence

- `Arxiv_main_with_supplement.tex`, Eq. (`eq:eqninc`) (lines 198–206) and Transverse stability
  discussion (lines 279–285).
- `Arxiv_main_with_supplement.tex`, Supplemental Material `sec:full-quotient-agreement`
  Eqs. (`eq:paired-nincoh`), (`eq:w1-nincoh`) (lines 512–538).
- `Arxiv_main_with_supplement.tex`, Supplemental Material `sec:transverse-stability`
  Eqs. (`eq:transverse-component`), (`eq:dperp`), (`eq:transverse-stabilization`),
  (`eq:gamma-shift`) (lines 585–629).
- `Arxiv_main_with_supplement.tex`, Supplemental Material `app:approximate-ep`
  Eqs. (`eq:w1-omega`), (`eq:w1-omega-centered`) (lines 716–737).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28733

open scoped BigOperators

section TransverseDecomposition

/-- Cluster average `\bar{X}_α = |C_α|⁻¹ ∑_{j ∈ C_α} X_j` of a network state `X : V → ℝ × ℝ`
over cluster `α` (`SM IV`, Eq. (13)). -/
noncomputable def clusterMean {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) (α : K) : ℝ × ℝ :=
  (((cellCard π α : ℝ))⁻¹ * ∑ j ∈ clusterFinset π α, (X j).1,
   ((cellCard π α : ℝ))⁻¹ * ∑ j ∈ clusterFinset π α, (X j).2)

theorem clusterMean_def {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) (α : K) :
    clusterMean π X α =
      (((cellCard π α : ℝ))⁻¹ * ∑ j ∈ clusterFinset π α, (X j).1,
       ((cellCard π α : ℝ))⁻¹ * ∑ j ∈ clusterFinset π α, (X j).2) := by
  unfold clusterMean
  rfl

@[simp]
theorem clusterMean_fst {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) (α : K) :
    (clusterMean π X α).1 = ((cellCard π α : ℝ))⁻¹ * ∑ j ∈ clusterFinset π α, (X j).1 := by
  unfold clusterMean
  rfl

@[simp]
theorem clusterMean_snd {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) (α : K) :
    (clusterMean π X α).2 = ((cellCard π α : ℝ))⁻¹ * ∑ j ∈ clusterFinset π α, (X j).2 := by
  unfold clusterMean
  rfl

@[simp]
theorem clusterMean_zero {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) (α : K) :
    clusterMean π 0 α = 0 := by
  ext <;> simp [clusterMean_fst, clusterMean_snd]

theorem clusterMean_add {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X Y : V → ℝ × ℝ) (α : K) :
    clusterMean π (X + Y) α = clusterMean π X α + clusterMean π Y α := by
  ext <;> simp [clusterMean_fst, clusterMean_snd, Finset.sum_add_distrib, mul_add]

theorem clusterMean_sub {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X Y : V → ℝ × ℝ) (α : K) :
    clusterMean π (X - Y) α = clusterMean π X α - clusterMean π Y α := by
  ext <;> simp [clusterMean_fst, clusterMean_snd, Finset.sum_sub_distrib, mul_sub]

theorem clusterMean_smul {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (c : ℝ) (X : V → ℝ × ℝ) (α : K) :
    clusterMean π (c • X) α = c • clusterMean π X α := by
  ext
  · simp only [clusterMean_fst, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, ← Finset.mul_sum]
    ring
  · simp only [clusterMean_snd, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, ← Finset.mul_sum]
    ring

private lemma cellCard_pos_at {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) (i : V) :
    0 < cellCard π (π i) := by
  rw [cellCard_eq_card_clusterFinset]
  exact Finset.card_pos.mpr ⟨i, mem_clusterFinset.mpr rfl⟩

private lemma cellCard_ne_zero_at {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) (i : V) :
    (cellCard π (π i) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (cellCard_pos_at π i).ne'

/-- On any cluster-synchronous state `X ∈ Δ_π`, the cluster mean at `π i` recovers `X i`. -/
theorem clusterMean_eq_of_mem_clusterSyncSubspace {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {X : V → ℝ × ℝ} (hX : X ∈ clusterSyncSubspace π) (i : V) :
    clusterMean π X (π i) = X i := by
  have h1 : ∀ j ∈ clusterFinset π (π i), (X j).1 = (X i).1 := fun j hj ↦
    congrArg Prod.fst ((mem_clusterSyncSubspace_iff.mp hX) j i (mem_clusterFinset.mp hj))
  have h2 : ∀ j ∈ clusterFinset π (π i), (X j).2 = (X i).2 := fun j hj ↦
    congrArg Prod.snd ((mem_clusterSyncSubspace_iff.mp hX) j i (mem_clusterFinset.mp hj))
  have hcard : (clusterFinset π (π i)).card = cellCard π (π i) :=
    (cellCard_eq_card_clusterFinset π (π i)).symm
  ext
  · simp only [clusterMean_fst, Finset.sum_congr rfl h1, Finset.sum_const, hcard, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (cellCard_ne_zero_at π i) (X i).1
  · simp only [clusterMean_snd, Finset.sum_congr rfl h2, Finset.sum_const, hcard, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (cellCard_ne_zero_at π i) (X i).2

/-- For a surjective partition `π`, the cluster mean of a lifted state `liftState π U` equals `U`.
-/
theorem clusterMean_liftState {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) (U : K → ℝ × ℝ) (α : K) :
    clusterMean π (liftState π U) α = U α := by
  obtain ⟨i, rfl⟩ := hπ α
  rw [clusterMean_eq_of_mem_clusterSyncSubspace (liftState_mem_clusterSyncSubspace π U) i,
    liftState_apply]

/-- Orthogonal projection `P_{\Delta_\pi}(X)` of a network state onto the cluster-synchronous
subspace `Δ_π`, assigning the cluster average `\bar{X}_{π(i)}` to every node `i`. -/
noncomputable def clusterProj {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) : V → ℝ × ℝ :=
  liftState π (clusterMean π X)

theorem clusterProj_def {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    clusterProj π X = liftState π (clusterMean π X) := by
  unfold clusterProj
  rfl

@[simp]
theorem clusterProj_apply {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) (i : V) :
    clusterProj π X i = clusterMean π X (π i) := by
  unfold clusterProj
  rw [liftState_apply]

/-- Transverse component `(X_⊥)_i = X_i - \bar{X}_{π(i)}` measuring within-cluster departure
from `Δ_π` (`SM IV`, Eq. (14)). -/
noncomputable def transverseComponent {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) : V → ℝ × ℝ :=
  X - clusterProj π X

theorem transverseComponent_def {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    transverseComponent π X = X - clusterProj π X := by
  unfold transverseComponent
  rfl

@[simp]
theorem transverseComponent_apply {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) (i : V) :
    transverseComponent π X i = X i - clusterMean π X (π i) := by
  unfold transverseComponent clusterProj
  simp only [Pi.sub_apply, liftState_apply]

/-- Every network state decomposes as `X = clusterProj π X + transverseComponent π X`. -/
theorem clusterProj_add_transverseComponent {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    clusterProj π X + transverseComponent π X = X :=
  add_sub_cancel (clusterProj π X) X

/-- The cluster projection `clusterProj π X` always lies in `Δ_π`. -/
theorem clusterProj_mem_clusterSyncSubspace {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    clusterProj π X ∈ clusterSyncSubspace π :=
  liftState_mem_clusterSyncSubspace π (clusterMean π X)

/-- On `Δ_π`, `clusterProj π` acts as the identity and `transverseComponent π` vanishes. -/
theorem clusterProj_eq_self_of_mem_clusterSyncSubspace {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {X : V → ℝ × ℝ} (hX : X ∈ clusterSyncSubspace π) :
    clusterProj π X = X := by
  funext i
  rw [clusterProj_apply]
  exact clusterMean_eq_of_mem_clusterSyncSubspace hX i

/-- A state `X` belongs to `Δ_π` if and only if its transverse component vanishes (`X_⊥ = 0`). -/
theorem transverseComponent_eq_zero_iff {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    transverseComponent π X = 0 ↔ X ∈ clusterSyncSubspace π := by
  constructor
  · intro h
    have heq : X = clusterProj π X := sub_eq_zero.mp h
    rw [heq]
    exact clusterProj_mem_clusterSyncSubspace π X
  · intro hX
    rw [transverseComponent_def, clusterProj_eq_self_of_mem_clusterSyncSubspace hX, sub_self]

@[simp]
theorem transverseComponent_liftState {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (U : K → ℝ × ℝ) :
    transverseComponent π (liftState π U) = 0 :=
  (transverseComponent_eq_zero_iff π (liftState π U)).mpr (liftState_mem_clusterSyncSubspace π U)

@[simp]
theorem clusterProj_zero {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) :
    clusterProj π 0 = 0 := by
  funext i
  simp [clusterProj_apply]

theorem clusterProj_add {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X Y : V → ℝ × ℝ) :
    clusterProj π (X + Y) = clusterProj π X + clusterProj π Y := by
  funext i
  simp [clusterProj_apply, clusterMean_add]

theorem clusterProj_sub {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X Y : V → ℝ × ℝ) :
    clusterProj π (X - Y) = clusterProj π X - clusterProj π Y := by
  funext i
  simp [clusterProj_apply, clusterMean_sub]

theorem clusterProj_smul {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (c : ℝ) (X : V → ℝ × ℝ) :
    clusterProj π (c • X) = c • clusterProj π X := by
  funext i
  simp [clusterProj_apply, clusterMean_smul]

@[simp]
theorem transverseComponent_zero {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) :
    transverseComponent π 0 = 0 := by
  simp [transverseComponent_def]

theorem transverseComponent_add {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X Y : V → ℝ × ℝ) :
    transverseComponent π (X + Y) = transverseComponent π X + transverseComponent π Y := by
  simp only [transverseComponent_def, clusterProj_add]
  abel

theorem transverseComponent_sub {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X Y : V → ℝ × ℝ) :
    transverseComponent π (X - Y) = transverseComponent π X - transverseComponent π Y := by
  simp only [transverseComponent_def, clusterProj_sub]
  abel

theorem transverseComponent_smul {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (c : ℝ) (X : V → ℝ × ℝ) :
    transverseComponent π (c • X) = c • transverseComponent π X := by
  simp only [transverseComponent_def, clusterProj_smul, smul_sub]

/-- Every cluster mean of the transverse component `X_⊥` vanishes identically. -/
@[simp]
theorem clusterMean_transverseComponent {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) (α : K) :
    clusterMean π (transverseComponent π X) α = 0 := by
  by_cases hcard : (cellCard π α : ℝ) = 0
  · ext
    · rw [clusterMean_fst, hcard, inv_zero, zero_mul, Prod.fst_zero]
    · rw [clusterMean_snd, hcard, inv_zero, zero_mul, Prod.snd_zero]
  · have hsum1 :
        ∑ j ∈ clusterFinset π α, (transverseComponent π X j).1 = 0 := by
      have hcongr :
          ∑ j ∈ clusterFinset π α, (transverseComponent π X j).1 =
            ∑ j ∈ clusterFinset π α, ((X j).1 - (clusterMean π X α).1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [transverseComponent_apply, mem_clusterFinset.mp hj]
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard' : ((clusterFinset π α).card : ℝ) = (cellCard π α : ℝ) := by
        rw [cellCard_eq_card_clusterFinset]
      rw [hcard', clusterMean_fst, mul_inv_cancel_left₀ hcard, sub_self]
    have hsum2 :
        ∑ j ∈ clusterFinset π α, (transverseComponent π X j).2 = 0 := by
      have hcongr :
          ∑ j ∈ clusterFinset π α, (transverseComponent π X j).2 =
            ∑ j ∈ clusterFinset π α, ((X j).2 - (clusterMean π X α).2) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [transverseComponent_apply, mem_clusterFinset.mp hj]
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard' : ((clusterFinset π α).card : ℝ) = (cellCard π α : ℝ) := by
        rw [cellCard_eq_card_clusterFinset]
      rw [hcard', clusterMean_snd, mul_inv_cancel_left₀ hcard, sub_self]
    ext
    · rw [clusterMean_fst, hsum1, mul_zero, Prod.fst_zero]
    · rw [clusterMean_snd, hsum2, mul_zero, Prod.snd_zero]

@[simp]
theorem clusterProj_transverseComponent {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    clusterProj π (transverseComponent π X) = 0 := by
  funext i
  simp [clusterProj_apply]

/-- The transverse projection operator `X ↦ X_⊥` is idempotent: `(X_⊥)_⊥ = X_⊥`. -/
@[simp]
theorem transverseComponent_idempotent {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    transverseComponent π (transverseComponent π X) = transverseComponent π X := by
  rw [transverseComponent_def, clusterProj_transverseComponent, sub_zero]

/-- Linear cluster-projection operator `P_{\Delta_\pi}` on `V → ℝ × ℝ`. -/
noncomputable def clusterProjLM {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) : (V → ℝ × ℝ) →ₗ[ℝ] (V → ℝ × ℝ) where
  toFun := clusterProj π
  map_add' := clusterProj_add π
  map_smul' := clusterProj_smul π

@[simp]
theorem clusterProjLM_apply {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    clusterProjLM π X = clusterProj π X := by
  unfold clusterProjLM
  rfl

/-- Linear transverse-projection operator `I - P_{\Delta_\pi}` mapping `X` to `X_⊥`. -/
noncomputable def transverseProjLM {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) : (V → ℝ × ℝ) →ₗ[ℝ] (V → ℝ × ℝ) where
  toFun := transverseComponent π
  map_add' := transverseComponent_add π
  map_smul' := transverseComponent_smul π

@[simp]
theorem transverseProjLM_apply {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    transverseProjLM π X = transverseComponent π X := by
  unfold transverseProjLM
  rfl

/-- The transverse subspace `Δ_π^⊥ = ker(clusterProjLM π)` of zero-cluster-mean perturbations. -/
noncomputable def transverseSubspace {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) : Submodule ℝ (V → ℝ × ℝ) :=
  LinearMap.ker (clusterProjLM π)

@[simp]
theorem mem_transverseSubspace_iff {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {Y : V → ℝ × ℝ} :
    Y ∈ transverseSubspace π ↔ clusterProj π Y = 0 := by
  unfold transverseSubspace
  rw [LinearMap.mem_ker, clusterProjLM_apply]

theorem mem_transverseSubspace_iff_transverseComponent_eq_self {V K : Type*} [Fintype V]
    [DecidableEq K] {π : V → K} {Y : V → ℝ × ℝ} :
    Y ∈ transverseSubspace π ↔ transverseComponent π Y = Y := by
  rw [mem_transverseSubspace_iff, transverseComponent_def, sub_eq_self]

theorem transverseComponent_mem_transverseSubspace {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    transverseComponent π X ∈ transverseSubspace π :=
  mem_transverseSubspace_iff.mpr (clusterProj_transverseComponent π X)

/-- Euclidean inner product `⟨X, Y⟩ = ∑_i (x_i^{(1)} y_i^{(1)} + x_i^{(2)} y_i^{(2)})` on
`V → ℝ × ℝ`. -/
def clusterInner {V : Type*} [Fintype V] (X Y : V → ℝ × ℝ) : ℝ :=
  ∑ i : V, ((X i).1 * (Y i).1 + (X i).2 * (Y i).2)

theorem clusterInner_def {V : Type*} [Fintype V] (X Y : V → ℝ × ℝ) :
    clusterInner X Y = ∑ i : V, ((X i).1 * (Y i).1 + (X i).2 * (Y i).2) := by
  unfold clusterInner
  rfl

theorem clusterInner_symm {V : Type*} [Fintype V] (X Y : V → ℝ × ℝ) :
    clusterInner X Y = clusterInner Y X := by
  unfold clusterInner
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem clusterInner_add_left {V : Type*} [Fintype V] (X Y Z : V → ℝ × ℝ) :
    clusterInner (X + Y) Z = clusterInner X Z + clusterInner Y Z := by
  unfold clusterInner
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem clusterInner_add_right {V : Type*} [Fintype V] (X Y Z : V → ℝ × ℝ) :
    clusterInner X (Y + Z) = clusterInner X Y + clusterInner X Z := by
  rw [clusterInner_symm, clusterInner_add_left, clusterInner_symm Y X, clusterInner_symm Z X]

theorem clusterInner_smul_left {V : Type*} [Fintype V] (c : ℝ) (X Y : V → ℝ × ℝ) :
    clusterInner (c • X) Y = c * clusterInner X Y := by
  unfold clusterInner
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem clusterInner_smul_right {V : Type*} [Fintype V] (c : ℝ) (X Y : V → ℝ × ℝ) :
    clusterInner X (c • Y) = c * clusterInner X Y := by
  rw [clusterInner_symm, clusterInner_smul_left, clusterInner_symm]

/-- Squared Euclidean norm `‖X‖_2^2 = clusterInner X X`. -/
def stateNormSq {V : Type*} [Fintype V] (X : V → ℝ × ℝ) : ℝ :=
  clusterInner X X

/-- Euclidean norm `‖X‖_2 = √(‖X‖_2^2)` on `V → ℝ × ℝ`. -/
noncomputable def stateNorm {V : Type*} [Fintype V] (X : V → ℝ × ℝ) : ℝ :=
  Real.sqrt (stateNormSq X)

theorem stateNormSq_nonneg {V : Type*} [Fintype V] (X : V → ℝ × ℝ) : 0 ≤ stateNormSq X := by
  unfold stateNormSq clusterInner
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem stateNorm_nonneg {V : Type*} [Fintype V] (X : V → ℝ × ℝ) : 0 ≤ stateNorm X :=
  Real.sqrt_nonneg _

theorem stateNormSq_eq_zero_iff {V : Type*} [Fintype V] (X : V → ℝ × ℝ) :
    stateNormSq X = 0 ↔ X = 0 := by
  unfold stateNormSq clusterInner
  constructor
  · intro h
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp h
    funext i
    have hi := hterm i (Finset.mem_univ i)
    have h1 : (X i).1 = 0 :=
      mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (X i).1, mul_self_nonneg (X i).2])
    have h2 : (X i).2 = 0 :=
      mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (X i).1, mul_self_nonneg (X i).2])
    ext <;> simp [h1, h2]
  · intro h
    simp [h]

theorem stateNorm_eq_zero_iff {V : Type*} [Fintype V] (X : V → ℝ × ℝ) :
    stateNorm X = 0 ↔ X = 0 := by
  unfold stateNorm
  rw [Real.sqrt_eq_zero (stateNormSq_nonneg X), stateNormSq_eq_zero_iff]

theorem stateNorm_smul {V : Type*} [Fintype V] (c : ℝ) (X : V → ℝ × ℝ) :
    stateNorm (c • X) = |c| * stateNorm X := by
  unfold stateNorm stateNormSq
  rw [clusterInner_smul_left, clusterInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Any cluster-synchronous state `Z ∈ Δ_π` is orthogonal to every transverse state
`Y ∈ Δ_π^⊥`. -/
theorem clusterInner_of_mem_clusterSyncSubspace_of_mem_transverseSubspace {V K : Type*}
    [Fintype V] [DecidableEq K] {π : V → K} {Z Y : V → ℝ × ℝ}
    (hZ : Z ∈ clusterSyncSubspace π) (hY : Y ∈ transverseSubspace π) :
    clusterInner Z Y = 0 := by
  unfold clusterInner
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image π)
    (fun i _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hα
  have hYmean : clusterMean π Y (π i₀) = 0 := by
    have h0 : clusterProj π Y = 0 := mem_transverseSubspace_iff.mp hY
    simpa only [clusterProj_apply, Pi.zero_apply] using congr_fun h0 i₀
  have hY1 : ∑ j ∈ clusterFinset π (π i₀), (Y j).1 = 0 := by
    have h1 := congrArg Prod.fst hYmean
    simp only [clusterMean_fst, Prod.fst_zero, mul_eq_zero] at h1
    exact h1.resolve_left (inv_ne_zero (cellCard_ne_zero_at π i₀))
  have hY2 : ∑ j ∈ clusterFinset π (π i₀), (Y j).2 = 0 := by
    have h2 := congrArg Prod.snd hYmean
    simp only [clusterMean_snd, Prod.snd_zero, mul_eq_zero] at h2
    exact h2.resolve_left (inv_ne_zero (cellCard_ne_zero_at π i₀))
  have hcongr :
      ∑ j ∈ clusterFinset π (π i₀), ((Z j).1 * (Y j).1 + (Z j).2 * (Y j).2) =
        ∑ j ∈ clusterFinset π (π i₀), ((Z i₀).1 * (Y j).1 + (Z i₀).2 * (Y j).2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(mem_clusterSyncSubspace_iff.mp hZ) j i₀ (mem_clusterFinset.mp hj)]
  simp only [← clusterFinset_def]
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hY1, hY2,
    mul_zero, mul_zero, add_zero]

/-- Orthogonality of the cluster projection and transverse component:
`⟨clusterProj π X, transverseComponent π X⟩ = 0`. -/
theorem clusterInner_clusterProj_transverseComponent {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    clusterInner (clusterProj π X) (transverseComponent π X) = 0 :=
  clusterInner_of_mem_clusterSyncSubspace_of_mem_transverseSubspace
    (clusterProj_mem_clusterSyncSubspace π X) (transverseComponent_mem_transverseSubspace π X)

/-- Pythagorean identity `‖X‖_2^2 = ‖clusterProj π X‖_2^2 + ‖X_⊥‖_2^2`. -/
theorem stateNormSq_pythagoras {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    stateNormSq X = stateNormSq (clusterProj π X) + stateNormSq (transverseComponent π X) := by
  have hdecomp : X = clusterProj π X + transverseComponent π X :=
    (clusterProj_add_transverseComponent π X).symm
  unfold stateNormSq
  conv_lhs => rw [hdecomp]
  rw [clusterInner_add_left, clusterInner_add_right, clusterInner_add_right,
    clusterInner_clusterProj_transverseComponent, clusterInner_symm (transverseComponent π X),
    clusterInner_clusterProj_transverseComponent]
  ring

theorem stateNorm_transverseComponent_le {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    stateNorm (transverseComponent π X) ≤ stateNorm X := by
  refine Real.sqrt_le_sqrt ?_
  linarith [stateNormSq_pythagoras π X, stateNormSq_nonneg (clusterProj π X)]

/-- Relative transverse distance `d_⊥(X) = ‖X_⊥‖_2 / ‖X‖_2` (`SM IV`, Eq. (15)). -/
noncomputable def relativeTransverseDist {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) : ℝ :=
  stateNorm (transverseComponent π X) / stateNorm X

theorem relativeTransverseDist_nonneg {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    0 ≤ relativeTransverseDist π X :=
  div_nonneg (stateNorm_nonneg _) (stateNorm_nonneg _)

theorem relativeTransverseDist_le_one {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (X : V → ℝ × ℝ) :
    relativeTransverseDist π X ≤ 1 := by
  unfold relativeTransverseDist
  by_cases hX : X = 0
  · subst hX
    simp [stateNorm, stateNormSq, clusterInner]
  · have hpos : 0 < stateNorm X :=
      lt_of_le_of_ne (stateNorm_nonneg X) (Ne.symm ((stateNorm_eq_zero_iff X).not.mpr hX))
    exact (div_le_one hpos).mpr (stateNorm_transverseComponent_le π X)

/-- For any nonzero state `X ≠ 0`, `d_⊥(X) = 0` holds if and only if `X ∈ Δ_π`. -/
theorem relativeTransverseDist_eq_zero_iff {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) {X : V → ℝ × ℝ} (hX : X ≠ 0) :
    relativeTransverseDist π X = 0 ↔ X ∈ clusterSyncSubspace π := by
  unfold relativeTransverseDist
  have hden : stateNorm X ≠ 0 := (stateNorm_eq_zero_iff X).not.mpr hX
  rw [div_eq_zero_iff, or_iff_left hden, stateNorm_eq_zero_iff, transverseComponent_eq_zero_iff]

end TransverseDecomposition

section TransverseStabilization

/-- Transverse-stabilized vector field `F_γ(X) = F(X) - γ_⊥ X_⊥` (`SM IV`, Eq. (16)). -/
noncomputable def stabilizedVectorField {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (F : (V → ℝ × ℝ) → (V → ℝ × ℝ)) (γ : ℝ) (X : V → ℝ × ℝ) : V → ℝ × ℝ :=
  F X - γ • transverseComponent π X

theorem stabilizedVectorField_def {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (F : (V → ℝ × ℝ) → (V → ℝ × ℝ)) (γ : ℝ) (X : V → ℝ × ℝ) :
    stabilizedVectorField π F γ X = F X - γ • transverseComponent π X := by
  unfold stabilizedVectorField
  rfl

/-- On the cluster-synchronous subspace `Δ_π`, transverse stabilization leaves the vector field
completely unchanged: `F_γ(X) = F(X)`. -/
theorem stabilizedVectorField_eq_of_mem_clusterSyncSubspace {V K : Type*} [Fintype V]
    [DecidableEq K] {π : V → K} (F : (V → ℝ × ℝ) → (V → ℝ × ℝ)) (γ : ℝ)
    {X : V → ℝ × ℝ} (hX : X ∈ clusterSyncSubspace π) :
    stabilizedVectorField π F γ X = F X := by
  rw [stabilizedVectorField_def, (transverseComponent_eq_zero_iff π X).mpr hX, smul_zero, sub_zero]

@[simp]
theorem stabilizedVectorField_liftState {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (F : (V → ℝ × ℝ) → (V → ℝ × ℝ)) (γ : ℝ) (U : K → ℝ × ℝ) :
    stabilizedVectorField π F γ (liftState π U) = F (liftState π U) :=
  stabilizedVectorField_eq_of_mem_clusterSyncSubspace F γ (liftState_mem_clusterSyncSubspace π U)

/-- Exact FHN ODE trajectories on `Δ_π` are completely invariant under transverse stabilization
`-γ_⊥ X_⊥`. -/
theorem fhn_stabilized_hasDerivAt_liftState_iff {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] {π : V → K} (hπ : Function.Surjective π) {M : Matrix K K ℝ}
    {A : Matrix V V ℝ} (h : Matrix.IsEquitablePartition π M A) (ε a σ φ γ : ℝ)
    (U : ℝ → K → ℝ × ℝ) (s : Set ℝ) :
    (∀ t ∈ s, HasDerivAt U (fhnVectorField ε a σ φ M (U t)) t) ↔
      (∀ t ∈ s, HasDerivAt (fun τ ↦ liftState π (U τ))
        (stabilizedVectorField π (fhnVectorField ε a σ φ A) γ (liftState π (U t))) t) := by
  simp only [stabilizedVectorField_liftState]
  exact fhn_hasDerivAt_liftState_iff hπ h ε a σ φ U s

/-- Exact Stuart–Landau ODE trajectories on `Δ_π` are completely invariant under transverse
stabilization `-γ_⊥ X_⊥`. -/
theorem sl_stabilized_hasDerivAt_liftState_iff {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] {π : V → K} (hπ : Function.Surjective π) {M : Matrix K K ℝ}
    {A : Matrix V V ℝ} (h : Matrix.IsEquitablePartition π M A) (lam ω ε_SL γ : ℝ)
    (U : ℝ → K → ℝ × ℝ) (s : Set ℝ) :
    (∀ t ∈ s, HasDerivAt U (slVectorField lam ω ε_SL M (U t)) t) ↔
      (∀ t ∈ s, HasDerivAt (fun τ ↦ liftState π (U τ))
        (stabilizedVectorField π (slVectorField lam ω ε_SL A) γ (liftState π (U t))) t) := by
  simp only [stabilizedVectorField_liftState]
  exact sl_hasDerivAt_liftState_iff hπ h lam ω ε_SL U s

/-- Stabilized variational linear operator `DF_γ = DF - γ_⊥ • transverseProjLM π` (`SM IV`,
Eq. (17)). -/
noncomputable def stabilizedVariationalOp {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (DF : (V → ℝ × ℝ) →ₗ[ℝ] (V → ℝ × ℝ)) (γ : ℝ) :
    (V → ℝ × ℝ) →ₗ[ℝ] (V → ℝ × ℝ) :=
  DF - γ • transverseProjLM π

/-- On any transverse perturbation `Y ∈ Δ_π^⊥`, `DF_γ Y = DF Y - γ_⊥ • Y`. -/
theorem stabilizedVariationalOp_apply_of_mem_transverseSubspace {V K : Type*} [Fintype V]
    [DecidableEq K] {π : V → K} (DF : (V → ℝ × ℝ) →ₗ[ℝ] (V → ℝ × ℝ)) (γ : ℝ)
    {Y : V → ℝ × ℝ} (hY : Y ∈ transverseSubspace π) :
    stabilizedVariationalOp π DF γ Y = DF Y - γ • Y := by
  unfold stabilizedVariationalOp
  rw [LinearMap.sub_apply, LinearMap.smul_apply, transverseProjLM_apply,
    (mem_transverseSubspace_iff_transverseComponent_eq_self.mp hY)]

/-- Every transverse eigenpair `(λ₀, Y)` of `DF` shifts to `(λ₀ - γ_⊥, Y)` under `DF_γ`. -/
theorem stabilizedVariationalOp_eigenpair {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {DF : (V → ℝ × ℝ) →ₗ[ℝ] (V → ℝ × ℝ)} (γ lam₀ : ℝ)
    {Y : V → ℝ × ℝ} (hY : Y ∈ transverseSubspace π) (heig : DF Y = lam₀ • Y) :
    stabilizedVariationalOp π DF γ Y = (lam₀ - γ) • Y := by
  rw [stabilizedVariationalOp_apply_of_mem_transverseSubspace DF γ hY, heig, sub_smul]

/-- Exact variational trajectory rescaling under transverse stabilization: a transverse curve `δ`
solves `δ' = DF(δ)` if and only if `t ↦ exp(-γ_⊥ t) • δ(t)` solves `δ_γ' = DF_γ(δ_γ)`. -/
theorem transverse_variational_hasDerivAt_iff {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} (DF : (V → ℝ × ℝ) →ₗ[ℝ] (V → ℝ × ℝ)) (γ : ℝ)
    (δ : ℝ → V → ℝ × ℝ) (hδ : ∀ t, δ t ∈ transverseSubspace π) (t : ℝ) :
    HasDerivAt δ (DF (δ t)) t ↔
      HasDerivAt (fun τ ↦ Real.exp (-γ * τ) • δ τ)
        (stabilizedVariationalOp π DF γ (Real.exp (-γ * t) • δ t)) t := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-γ * τ)) (-γ * Real.exp (-γ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ)).exp
  have hmem : Real.exp (-γ * t) • δ t ∈ transverseSubspace π :=
    (transverseSubspace π).smul_mem _ (hδ t)
  have hval :
      stabilizedVariationalOp π DF γ (Real.exp (-γ * t) • δ t) =
        Real.exp (-γ * t) • DF (δ t) + (-γ * Real.exp (-γ * t)) • δ t := by
    rw [stabilizedVariationalOp_apply_of_mem_transverseSubspace DF γ hmem, DF.map_smul,
      smul_smul, sub_eq_add_neg, ← neg_smul, ← neg_mul]
  constructor
  · intro h
    rw [hval]
    exact hexp.smul h
  · intro h
    have hexp' : HasDerivAt (fun τ ↦ Real.exp (γ * τ)) (γ * Real.exp (γ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul γ).exp
    have hprod := hexp'.smul h
    have hfun : ((fun τ ↦ Real.exp (γ * τ)) • fun τ ↦ Real.exp (-γ * τ) • δ τ) = δ := by
      funext τ
      simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
      have harg : γ * τ + -γ * τ = 0 := by ring
      rw [harg, Real.exp_zero, one_smul]
    rw [hfun, hval] at hprod
    have hderiv :
        Real.exp (γ * t) • (Real.exp (-γ * t) • DF (δ t) + (-γ * Real.exp (-γ * t)) • δ t) +
          (γ * Real.exp (γ * t)) • (Real.exp (-γ * t) • δ t) =
          DF (δ t) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, ← Real.exp_add]
      have harg : γ * t + -γ * t = 0 := by ring
      rw [harg, Real.exp_zero, one_smul, add_comm (DF (δ t)), add_right_comm, ← add_smul]
      have hcoeff :
          Real.exp (γ * t) * (-γ * Real.exp (-γ * t)) +
            γ * Real.exp (γ * t) * Real.exp (-γ * t) = 0 := by ring
      rw [hcoeff, zero_smul, zero_add]
    rwa [hderiv] at hprod

/-- Finite-time transverse growth rate `T⁻¹ log(‖δ(T)‖_2 / ‖δ(0)‖_2)` over `[0, T]`. -/
noncomputable def finiteTimeGrowthRate {V : Type*} [Fintype V]
    (δ : ℝ → V → ℝ × ℝ) (T : ℝ) : ℝ :=
  T⁻¹ * Real.log (stateNorm (δ T) / stateNorm (δ 0))

/-- Finite-time and asymptotic transverse Lyapunov exponent shift `λ_⊥(γ_⊥) = λ_⊥(0) - γ_⊥`
(`SM IV`, Eq. (17)). -/
theorem finiteTimeGrowthRate_stabilized {V : Type*} [Fintype V]
    (δ : ℝ → V → ℝ × ℝ) (γ T : ℝ) (hT : T ≠ 0) (h0 : δ 0 ≠ 0) (h1 : δ T ≠ 0) :
    finiteTimeGrowthRate (fun t ↦ Real.exp (-γ * t) • δ t) T =
      finiteTimeGrowthRate δ T - γ := by
  unfold finiteTimeGrowthRate
  have hn0 : stateNorm (δ 0) ≠ 0 := (stateNorm_eq_zero_iff (δ 0)).not.mpr h0
  have hn1 : stateNorm (δ T) ≠ 0 := (stateNorm_eq_zero_iff (δ T)).not.mpr h1
  rw [stateNorm_smul, stateNorm_smul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have h0arg : (-γ * (0 : ℝ)) = 0 := by ring
  rw [h0arg, Real.exp_zero, one_mul, mul_div_assoc,
    Real.log_mul (Real.exp_ne_zero _) (div_ne_zero hn1 hn0), Real.log_exp, mul_add]
  have hcancel : T⁻¹ * (-γ * T) = -γ := by
    field_simp [hT]
  rw [hcancel]
  ring

end TransverseStabilization

section MacroscopicDiagnostics

/-- Macroscopic incoherent percentage `N_incoh (%) = (100 / N_*) ∑_i H(|ω_i - ω_coh| - δ_ω)`
(`Eq. (6)`), using the convention `H(x) = 1` for `x ≥ 0` and `H(x) = 0` for `x < 0`. -/
noncomputable def incoherentPercentage {n : Type*} [Fintype n]
    (ω : n → ℝ) (ω_coh δ_ω : ℝ) : ℝ :=
  100 * ((Finset.univ.filter fun i ↦ δ_ω ≤ |ω i - ω_coh|).card : ℝ) / (Fintype.card n : ℝ)

theorem incoherentPercentage_def {n : Type*} [Fintype n]
    (ω : n → ℝ) (ω_coh δ_ω : ℝ) :
    incoherentPercentage ω ω_coh δ_ω =
      100 * ((Finset.univ.filter fun i ↦ δ_ω ≤ |ω i - ω_coh|).card : ℝ) / (Fintype.card n : ℝ) := by
  unfold incoherentPercentage
  rfl

theorem incoherentPercentage_nonneg {n : Type*} [Fintype n] (ω : n → ℝ) (ω_coh δ_ω : ℝ) :
    0 ≤ incoherentPercentage ω ω_coh δ_ω := by
  unfold incoherentPercentage
  positivity

theorem incoherentPercentage_le_hundred {n : Type*} [Fintype n] (ω : n → ℝ) (ω_coh δ_ω : ℝ) :
    incoherentPercentage ω ω_coh δ_ω ≤ 100 := by
  unfold incoherentPercentage
  by_cases hn : Fintype.card n = 0
  · simp [hn]
  · have hpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcard : ((Finset.univ.filter fun i ↦ δ_ω ≤ |ω i - ω_coh|).card : ℝ) ≤
        (Fintype.card n : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    rw [div_le_iff₀ hpos]
    nlinarith

/-- A fully synchronized frequency profile `ω_i = ω_coh` has `N_incoh = 0` whenever `0 < δ_ω`. -/
theorem incoherentPercentage_const_eq_zero {n : Type*} [Fintype n] (ω_coh : ℝ) {δ_ω : ℝ}
    (hδ : 0 < δ_ω) :
    incoherentPercentage (fun _ : n ↦ ω_coh) ω_coh δ_ω = 0 := by
  have hemp : (Finset.univ.filter fun _ : n ↦ δ_ω ≤ |ω_coh - ω_coh|) = ∅ := by
    ext i
    simp [not_le.mpr hδ]
  rw [incoherentPercentage_def, hemp]
  simp

/-- One-dimensional empirical first Wasserstein distance
`W_1(x, y) = n⁻¹ ∑_{r=1}^n |x_{(r)} - y_{(r)}|` between two equal-size empirical samples
(`SM III`, Eq. (15); `SM VI`, Eq. (18)). -/
noncomputable def empiricalWasserstein1 {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ r : Fin n, |(x ∘ Tuple.sort x) r - (y ∘ Tuple.sort y) r|

theorem empiricalWasserstein1_def {n : ℕ} (x y : Fin n → ℝ) :
    empiricalWasserstein1 x y =
      (n : ℝ)⁻¹ * ∑ r : Fin n, |(x ∘ Tuple.sort x) r - (y ∘ Tuple.sort y) r| := by
  unfold empiricalWasserstein1
  rfl

theorem empiricalWasserstein1_nonneg {n : ℕ} (x y : Fin n → ℝ) :
    0 ≤ empiricalWasserstein1 x y := by
  unfold empiricalWasserstein1
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun r _ ↦ abs_nonneg _)

@[simp]
theorem empiricalWasserstein1_self {n : ℕ} (x : Fin n → ℝ) :
    empiricalWasserstein1 x x = 0 := by
  unfold empiricalWasserstein1
  simp

theorem empiricalWasserstein1_symm {n : ℕ} (x y : Fin n → ℝ) :
    empiricalWasserstein1 x y = empiricalWasserstein1 y x := by
  unfold empiricalWasserstein1
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ abs_sub_comm _ _

theorem empiricalWasserstein1_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    empiricalWasserstein1 x z ≤ empiricalWasserstein1 x y + empiricalWasserstein1 y z := by
  unfold empiricalWasserstein1
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine Finset.sum_le_sum fun r _ ↦ abs_sub_le _ _ _

/-- Identity of indiscernibles up to sorting: `W_1(x, y) = 0` iff the sorted samples coincide. -/
theorem empiricalWasserstein1_eq_zero_iff {n : ℕ} (x y : Fin n → ℝ) :
    empiricalWasserstein1 x y = 0 ↔ x ∘ Tuple.sort x = y ∘ Tuple.sort y := by
  unfold empiricalWasserstein1
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, inv_zero, zero_mul, true_iff]
    funext r
    exact Fin.elim0 r
  · have hinv : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
    rw [mul_eq_zero, or_iff_right hinv,
      Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ abs_nonneg _]
    simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero, funext_iff]

/-- `W_1` is invariant under arbitrary permutations of the left sample. -/
@[simp]
theorem empiricalWasserstein1_perm_left {n : ℕ} (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    empiricalWasserstein1 (x ∘ σ) y = empiricalWasserstein1 x y := by
  unfold empiricalWasserstein1
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- `W_1` is invariant under arbitrary permutations of the right sample. -/
@[simp]
theorem empiricalWasserstein1_perm_right {n : ℕ} (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    empiricalWasserstein1 x (y ∘ σ) = empiricalWasserstein1 x y := by
  unfold empiricalWasserstein1
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort]

private lemma comp_sort_add_const {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    (fun i ↦ x i + a) ∘ Tuple.sort (fun i ↦ x i + a) = (fun i ↦ x i + a) ∘ Tuple.sort x := by
  refine Tuple.unique_monotone (Tuple.monotone_sort _) ?_
  intro r₁ r₂ hr
  exact add_le_add_left (Tuple.monotone_sort x hr) a

/-- Adding the same constant shift `a` to both samples preserves `W_1`. -/
theorem empiricalWasserstein1_add_const {n : ℕ} (x y : Fin n → ℝ) (a : ℝ) :
    empiricalWasserstein1 (fun i ↦ x i + a) (fun i ↦ y i + a) = empiricalWasserstein1 x y := by
  unfold empiricalWasserstein1
  rw [comp_sort_add_const, comp_sort_add_const]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Function.comp_apply, add_sub_add_right_eq_sub]

/-- Coherent-reference-centered empirical Wasserstein distance
`W_1^{(Δω)}(x, y; c_x, c_y) = W_1(x - c_x, y - c_y)` (`SM VI`, Eqs. (19)–(20)). -/
noncomputable def centeredEmpiricalWasserstein1 {n : ℕ}
    (x y : Fin n → ℝ) (c_x c_y : ℝ) : ℝ :=
  empiricalWasserstein1 (fun i ↦ x i - c_x) (fun i ↦ y i - c_y)

theorem centeredEmpiricalWasserstein1_def {n : ℕ}
    (x y : Fin n → ℝ) (c_x c_y : ℝ) :
    centeredEmpiricalWasserstein1 x y c_x c_y =
      empiricalWasserstein1 (fun i ↦ x i - c_x) (fun i ↦ y i - c_y) := by
  unfold centeredEmpiricalWasserstein1
  rfl

theorem centeredEmpiricalWasserstein1_nonneg {n : ℕ}
    (x y : Fin n → ℝ) (c_x c_y : ℝ) :
    0 ≤ centeredEmpiricalWasserstein1 x y c_x c_y :=
  empiricalWasserstein1_nonneg _ _

theorem centeredEmpiricalWasserstein1_symm {n : ℕ}
    (x y : Fin n → ℝ) (c_x c_y : ℝ) :
    centeredEmpiricalWasserstein1 x y c_x c_y = centeredEmpiricalWasserstein1 y x c_y c_x :=
  empiricalWasserstein1_symm _ _

theorem centeredEmpiricalWasserstein1_triangle {n : ℕ}
    (x y z : Fin n → ℝ) (c_x c_y c_z : ℝ) :
    centeredEmpiricalWasserstein1 x z c_x c_z ≤
      centeredEmpiricalWasserstein1 x y c_x c_y + centeredEmpiricalWasserstein1 y z c_y c_z :=
  empiricalWasserstein1_triangle _ _ _

/-- Centering removes independent uniform frequency offsets `(a, b)` when the reference
frequencies shift correspondingly by `(c_x + a, c_y + b)` (`SM VI`, Eqs. (19)–(20)). -/
theorem centeredEmpiricalWasserstein1_add_const {n : ℕ}
    (x y : Fin n → ℝ) (c_x c_y a b : ℝ) :
    centeredEmpiricalWasserstein1 (fun i ↦ x i + a) (fun i ↦ y i + b) (c_x + a) (c_y + b) =
      centeredEmpiricalWasserstein1 x y c_x c_y := by
  unfold centeredEmpiricalWasserstein1
  have hx : (fun i ↦ x i + a - (c_x + a)) = fun i ↦ x i - c_x := by
    funext i
    ring
  have hy : (fun i ↦ y i + b - (c_y + b)) = fun i ↦ y i - c_y := by
    funext i
    ring
  rw [hx, hy]

end MacroscopicDiagnostics

end Papers.arxiv_2609_28733
