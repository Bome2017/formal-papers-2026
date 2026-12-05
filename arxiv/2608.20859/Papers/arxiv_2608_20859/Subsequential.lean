module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tao, "Counterexamples to Whole-Sequence
   Convergence of Variable-Smoothing Full-Splitting Methods", arXiv:2608.20859,
   https://arxiv.org/abs/2608.20859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2608_20859.Algorithm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Subsequential Convergence Analysis of the S-FSPS Algorithm

This module formalizes the refined subsequential convergence theorem (Section 2 and Appendix B) for
the smoothing-based full-splitting proximal subgradient algorithm (S-FSPS) from Min Tao,
*Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting Methods*,
`arXiv:2608.20859`, under standard Lean axioms, without imposing the interiority condition
$A(\mathcal{S}) \subseteq \mathrm{int}(\mathrm{dom}\, g)$.

## Main declarations

- `Papers.arxiv_2608_20859.sfspsXi`, `Papers.arxiv_2608_20859.sfspsTildeC`: smoothing-gap term
  $\Xi^{k+1} = \frac{\gamma_{k-1} - \gamma_k}{2} \|z^{k+1}\|^2$ and quadratic descent coefficient
  $\widetilde{c}_k = \frac{\chi - 1}{2} (L_{\nabla h} + \|A\|^2 / \gamma_k)$.
- `Papers.arxiv_2608_20859.sfspsTripleSeq`, `Papers.arxiv_2608_20859.sfspsClusterSet`,
  `Papers.arxiv_2608_20859.sfspsClusterSet_eq_clusterPts_tripleSeq`: primal-dual-auxiliary
  iterate triples $V^k = (x^k, y^k, z^k)$ and cluster-point set $\Omega$.
- `Papers.arxiv_2608_20859.sfsps_potential_descent`: Lyapunov potential descent inequality.
- `Papers.arxiv_2608_20859.sfsps_tripleSeq_isBounded`,
  `Papers.arxiv_2608_20859.sfspsClusterSet_nonempty`: boundedness of $\{V^k\}_{k \ge 1}$ and
  nonemptiness of $\Omega$.
- `Papers.arxiv_2608_20859.sfsps_theta_eventually_nonneg`,
  `Papers.arxiv_2608_20859.sfsps_theta_converges`: eventual nonnegativity and convergence of the
  fractional ratio sequence $\{\theta_k\}$ to $\overline{\theta} \ge 0$.
- `Papers.arxiv_2608_20859.sfsps_liminf_delta_step_eq_zero`:
  $\liminf_{k \to \infty} \delta_k \|x^{k+1} - x^k\| = 0$ and vanishing-residual subsequence.
- `Papers.arxiv_2608_20859.sfsps_clusterPt_objective_eq`: fractional objective identification on
  every cluster point $(\overline{x}, \overline{y}, \overline{z}) \in \Omega$.
- `Papers.arxiv_2608_20859.sfsps_subseq_clusterPt_limitingLiftedStationary`,
  `Papers.arxiv_2608_20859.sfsps_subsequential_convergence`: limiting lifted stationarity of
  vanishing-step subsequence cluster points and combined subsequential convergence theorem.

## Source correspondence

Anchored to `FGCounter20260827f.tex`:

- `\label{PriTheo2R}` (`\label{desineqRR}`, L1163–1196): `sfspsXi`, `sfspsTildeC`,
  `sfspsTripleSeq`, `sfspsClusterSet`, `sfsps_potential_descent`, `sfsps_tripleSeq_isBounded`,
  `sfsps_theta_eventually_nonneg`, `sfsps_theta_converges`, `sfsps_liminf_delta_step_eq_zero`,
  `sfsps_clusterPt_objective_eq`, `sfsps_subseq_clusterPt_limitingLiftedStationary`,
  `sfsps_subsequential_convergence`.
- Appendix B (`\label{appB}`, L2752–2850): proofs of objective convergence on $\Omega$ and
  limiting lifted
  stationarity without $A(\mathcal{S}) \subseteq \mathrm{int}(\mathrm{dom}\, g)$.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2608_20859

/-! ### Auxiliary Lyapunov quantities and cluster-point set -/

section AuxiliaryQuantities

/-- Smoothing-gap remainder $\Xi^{k+1} = \frac{\gamma_{k-1} - \gamma_k}{2} \|z^{k+1}\|^2$ in the
S-FSPS potential descent inequality (`k ≥ 1`). -/
noncomputable def sfspsXi {s : ℕ} (γ : ℕ → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin s)) (k : ℕ) : ℝ :=
  ((γ (k - 1) - γ k) / 2) * ‖z (k + 1)‖ ^ 2

theorem sfspsXi_def {s : ℕ} (γ : ℕ → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin s)) (k : ℕ) :
    sfspsXi γ z k = ((γ (k - 1) - γ k) / 2) * ‖z (k + 1)‖ ^ 2 := by rfl

@[simp, grind =]
theorem sfspsXi_apply {s : ℕ} (γ : ℕ → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin s)) (k : ℕ) :
    sfspsXi γ z k = ((γ (k - 1) - γ k) / 2) * ‖z (k + 1)‖ ^ 2 := by rfl

/-- Quadratic descent modulus
$\widetilde{c}_k = \frac{\chi - 1}{2} (L_{\nabla h} + \|A\|^2 / \gamma_k)$ in the S-FSPS potential
descent inequality. -/
noncomputable def sfspsTildeC {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (L_h χ : ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((χ - 1) / 2) * (L_h + ‖A‖ ^ 2 / γ k)

theorem sfspsTildeC_def {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (L_h χ : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    sfspsTildeC A L_h χ γ k = ((χ - 1) / 2) * (L_h + ‖A‖ ^ 2 / γ k) := by rfl

@[simp, grind =]
theorem sfspsTildeC_apply {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (L_h χ : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    sfspsTildeC A L_h χ γ k = ((χ - 1) / 2) * (L_h + ‖A‖ ^ 2 / γ k) := by rfl

/-- Primal-dual-auxiliary iterate triple $V^k = (x^k, y^k, z^k)$ of S-FSPS. -/
def sfspsTripleSeq {n p s : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) (z : ℕ → EuclideanSpace ℝ (Fin s)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin s) :=
  (x k, y k, z k)

theorem sfspsTripleSeq_def {n p s : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) (z : ℕ → EuclideanSpace ℝ (Fin s)) (k : ℕ) :
    sfspsTripleSeq x y z k = (x k, y k, z k) := by rfl

@[simp, grind =]
theorem sfspsTripleSeq_apply {n p s : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) (z : ℕ → EuclideanSpace ℝ (Fin s)) (k : ℕ) :
    sfspsTripleSeq x y z k = (x k, y k, z k) := by rfl

/-- Set $\Omega$ of cluster points of $\{V^{k+1}\}_{k \ge 0} = \{(x^k, y^k, z^k)\}_{k \ge 1}$. -/
def sfspsClusterSet {n p s : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) (z : ℕ → EuclideanSpace ℝ (Fin s)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin s)) :=
  {V | MapClusterPt V atTop (fun k ↦ (x (k + 1), y (k + 1), z (k + 1)))}

theorem sfspsClusterSet_def {n p s : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) (z : ℕ → EuclideanSpace ℝ (Fin s)) :
    sfspsClusterSet x y z =
      {V | MapClusterPt V atTop (fun k ↦ (x (k + 1), y (k + 1), z (k + 1)))} := by rfl

@[simp, grind =]
theorem mem_sfspsClusterSet_iff {n p s : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin p)} {z : ℕ → EuclideanSpace ℝ (Fin s)}
    {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin s)} :
    V ∈ sfspsClusterSet x y z ↔
      MapClusterPt V atTop (fun k ↦ (x (k + 1), y (k + 1), z (k + 1))) := by rfl

/-- Shift invariance of the cluster-point set: cluster points of
`k ↦ (x (k + 1), y (k + 1), z (k + 1))` coincide with cluster points of `sfspsTripleSeq x y z`. -/
theorem sfspsClusterSet_eq_clusterPts_tripleSeq {n p s : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) (z : ℕ → EuclideanSpace ℝ (Fin s)) :
    sfspsClusterSet x y z = {V | MapClusterPt V atTop (sfspsTripleSeq x y z)} := by
  ext V; simp only [mem_sfspsClusterSet_iff, mem_ofPred_eq, MapClusterPt]
  have hcomp : (fun k ↦ (x (k + 1), y (k + 1), z (k + 1))) =
      sfspsTripleSeq x y z ∘ fun k ↦ k + 1 := rfl
  rw [hcomp, ← Filter.map_map, Filter.map_add_atTop_eq_nat 1]

end AuxiliaryQuantities

/-! ### Subsequential convergence of S-FSPS -/

section SubsequentialConvergence

private theorem exists_strictMono_lt_of_frequently {u : ℕ → ℝ}
    (hfreq : ∀ ε > 0, ∃ᶠ k in atTop, u k < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, u (φ j) < 1 / ((j : ℝ) + 1) := by
  have hex : ∀ (j N : ℕ), ∃ k ≥ N, u k < 1 / ((j : ℝ) + 1) := fun j N ↦
    Filter.frequently_atTop.1 (hfreq (1 / ((j : ℝ) + 1)) (by positivity)) N
  classical
  let φ : ℕ → ℕ := fun j ↦
    Nat.recOn j (Classical.choose (hex 0 0))
      (fun j' prev ↦ Classical.choose (hex (j' + 1) (prev + 1)))
  have hφ_lt : ∀ j, φ j < φ (j + 1) := fun j ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (j + 1) (φ j + 1))).1
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_lt, fun j ↦ ?_⟩
  cases j with
  | zero => exact (Classical.choose_spec (hex 0 0)).2
  | succ j' => exact (Classical.choose_spec (hex (j' + 1) (φ j' + 1))).2

private theorem tendsto_inv_nat_add_one :
    Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

private theorem exists_strictMono_tendsto_of_mapClusterPt {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} {a : α} (hcl : MapClusterPt a atTop u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ u (φ j)) atTop (𝓝 a) := by
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := exists_strictMono_lt_of_frequently (u := fun k ↦ dist (u k) a)
    (fun ε hε ↦ by
      simpa only [Metric.mem_ball] using
        (Metric.nhds_basis_ball.mapClusterPt_iff_frequently.1 hcl) ε hε)
  refine ⟨φ, hφ_mono, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ (hφ_lt j).le) tendsto_inv_nat_add_one

private theorem mapClusterPt_of_strictMono_tendsto {α : Type*} [TopologicalSpace α]
    {u : ℕ → α} {φ : ℕ → ℕ} {a : α} (hφ : StrictMono φ)
    (htend : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 a)) :
    MapClusterPt a atTop u :=
  MapClusterPt.of_comp hφ.tendsto_atTop (ClusterPt.of_le_nhds htend)

private theorem exists_strictMono_tendsto_of_bounded {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] [FiniteDimensional ℝ α] {u : ℕ → α}
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun j ↦ u (φ j)) atTop (𝓝 a) := by
  obtain ⟨a, -, φ, hφ_mono, hφ_tend⟩ :=
    hbdd.isCompact_closure.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨a, φ, hφ_mono, hφ_tend⟩

section OrbitTheorems

variable {n p s : ℕ}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
  {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {g : EuclideanSpace ℝ (Fin s) → EReal}
  {f : EuclideanSpace ℝ (Fin p) → EReal}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {L_h ℓ χ : ℝ} {γ : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)}
  {y : ℕ → EuclideanSpace ℝ (Fin p)}
  {z : ℕ → EuclideanSpace ℝ (Fin s)}
  {θ : ℕ → ℝ}

private theorem norm_z_succ_le (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) (k : ℕ) : ‖z (k + 1)‖ ≤ ℓ := by
  rw [hOrbit.z_succ_eq_gradient_moreauYosida hAss.g_proper hAss.g_convex hAss.g_lsc k]
  exact norm_gradient_toReal_moreauYosida_le hAss.g_proper hAss.g_convex hAss.g_lsc
    hAss.ell_pos hAss.A_image_subset_dom_subdiff hAss.dist_subdiff_le
    (mem_image_of_mem A (hOrbit.x_mem hAss.S_isClosed hAss.S_convex (k + 1)))
    (Real.toNNReal_pos.2 (hOrbit.schedule.pos k))

private theorem smoothedPotentialReal_orbit_succ_eq (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) (m : ℕ) :
    smoothedPotentialReal A g h (x (m + 1)) (z (m + 1)) (γ m) =
      (TauCeti.moreauYosida g (Real.toNNReal (γ m)) (A (x (m + 1)))).toReal + h (x (m + 1)) := by
  have hγm : 0 < γ m := hOrbit.schedule.pos m
  have heq := smoothedPotentialReal_proximalOp_fenchelConjugate A h
    hAss.g_proper hAss.g_convex hAss.g_lsc (Real.toNNReal_pos.2 hγm) (x (m + 1))
  rw [Real.coe_toNNReal (γ m) hγm.le] at heq; rwa [hOrbit.z_succ_eq m]

private theorem sfspsXi_nonneg_of_schedule (hγ : IsSFSPSSchedule γ)
    (z : ℕ → EuclideanSpace ℝ (Fin s)) (k : ℕ) : 0 ≤ sfspsXi γ z k :=
  mul_nonneg (div_nonneg (sub_nonneg.2 (hγ.antitone (Nat.sub_le k 1))) zero_le_two) (sq_nonneg _)

private theorem sfspsTildeC_pos_of_orbit
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) (k : ℕ) :
    0 < sfspsTildeC A L_h χ γ k := by
  rw [sfspsTildeC_def]
  have := sub_pos.2 hOrbit.one_lt_chi; have := hOrbit.schedule.pos k; have := hOrbit.L_h_pos
  positivity

/-- Lyapunov descent inequality for the smoothed potential $\Psi(x^{k+1}, z^{k+1}; \gamma_k)$ for
all $k \ge 1$, together with nonnegativity of $\Xi^{k+1}$, strict positivity of $\widetilde{c}_k$,
and finiteness of $f^*(y^{k+1})$. -/
theorem sfsps_potential_descent (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ sfspsXi γ z k ∧ 0 < sfspsTildeC A L_h χ γ k ∧
      TauCeti.fenchelConjugate (innerₗ _) f (y (k + 1)) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ _) f (y (k + 1)) ≠ ⊥ ∧
      smoothedPotentialReal A g h (x (k + 1)) (z (k + 1)) (γ k) +
          θ k * ((f (K (x k))).toReal - (⟪K (x (k + 1)), y (k + 1)⟫_ℝ -
            (TauCeti.fenchelConjugate (innerₗ _) f (y (k + 1))).toReal)) ≤
        smoothedPotentialReal A g h (x k) (z k) (γ (k - 1)) -
          sfspsTildeC A L_h χ γ k * ‖x k - x (k + 1)‖ ^ 2 + sfspsXi γ z k := by
  have hy_mem := hOrbit.y_succ_mem k
  refine ⟨sfspsXi_nonneg_of_schedule hOrbit.schedule z k, sfspsTildeC_pos_of_orbit hOrbit k,
    TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ _) hy_mem,
    TauCeti.fenchelConjugate_ne_bot (innerₗ _)
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hy_mem) (y (k + 1)), ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [Nat.add_sub_cancel]
  have hxk : x (m + 1) ∈ S := hOrbit.x_mem hAss.S_isClosed hAss.S_convex (m + 1)
  have hxk1 : x (m + 1 + 1) ∈ S := hOrbit.x_mem hAss.S_isClosed hAss.S_convex (m + 1 + 1)
  have hγm_pos : 0 < γ m := hOrbit.schedule.pos m
  have hγk_pos : 0 < γ (m + 1) := hOrbit.schedule.pos (m + 1)
  have hΨ_prev := smoothedPotentialReal_orbit_succ_eq hAss hOrbit m
  have hΨ_next := smoothedPotentialReal_orbit_succ_eq hAss hOrbit (m + 1)
  have hz_prev := hOrbit.z_succ_eq_gradient_moreauYosida hAss.g_proper hAss.g_convex hAss.g_lsc m
  have hz_next :=
    hOrbit.z_succ_eq_gradient_moreauYosida hAss.g_proper hAss.g_convex hAss.g_lsc (m + 1)
  have hdesc := moreau_comp_linear_add_h_descent_on_S hAss (Real.toNNReal_pos.2 hγm_pos) hxk hxk1
  rw [← hz_prev, Real.coe_toNNReal (γ m) hγm_pos.le,
    norm_sub_rev (x (m + 1 + 1)) (x (m + 1))] at hdesc
  have hγ_cmp := toReal_moreauYosida_le_add_sq_norm_gradient hAss.g_proper hAss.g_convex
    hAss.g_lsc (Real.toNNReal_pos.2 hγm_pos) (Real.toNNReal_pos.2 hγk_pos) (A (x (m + 1 + 1)))
  rw [← hz_next, Real.coe_toNNReal (γ m) hγm_pos.le,
    Real.coe_toNNReal (γ (m + 1)) hγk_pos.le] at hγ_cmp
  have hstep := hOrbit.inner_step_le hAss.S_isClosed hAss.S_convex (m + 1)
  have hfy_eq := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
    (innerₗ _) hy_mem
  rw [innerₗ_apply_apply] at hfy_eq
  have hadj : ⟪K.adjoint (y (m + 1 + 1)), x (m + 1 + 1) - x (m + 1)⟫_ℝ =
      ⟪K (x (m + 1 + 1)), y (m + 1 + 1)⟫_ℝ - ⟪K (x (m + 1)), y (m + 1 + 1)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_right,
      real_inner_comm (y (m + 1 + 1)) (K (x (m + 1 + 1))),
      real_inner_comm (y (m + 1 + 1)) (K (x (m + 1)))]
  have htheta_term : θ (m + 1) * ⟪K.adjoint (y (m + 1 + 1)), x (m + 1 + 1) - x (m + 1)⟫_ℝ =
      -(θ (m + 1) * ((f (K (x (m + 1)))).toReal - (⟪K (x (m + 1 + 1)), y (m + 1 + 1)⟫_ℝ -
        (TauCeti.fenchelConjugate (innerₗ _) f (y (m + 1 + 1))).toReal))) := by
    rw [hadj, ← hfy_eq]; ring
  have hdiv_le : ‖A‖ ^ 2 / γ m ≤ ‖A‖ ^ 2 / γ (m + 1) :=
    div_le_div_of_nonneg_left (sq_nonneg ‖A‖) hγk_pos (hOrbit.schedule.antitone (Nat.le_succ m))
  have hquad_le : ((L_h + ‖A‖ ^ 2 / γ m) / 2 - sfspsDelta A L_h χ γ (m + 1)) *
        ‖x (m + 1) - x (m + 1 + 1)‖ ^ 2 ≤
      -(sfspsTildeC A L_h χ γ (m + 1) * ‖x (m + 1) - x (m + 1 + 1)‖ ^ 2) := by
    have hcoeff : (L_h + ‖A‖ ^ 2 / γ m) / 2 - sfspsDelta A L_h χ γ (m + 1) ≤
        -sfspsTildeC A L_h χ γ (m + 1) := by
      rw [sfspsDelta_def, sfspsTildeC_def]
      have : 0 ≤ L_h + ‖A‖ ^ 2 / γ (m + 1) := by have := hOrbit.L_h_pos; positivity
      nlinarith [hOrbit.one_lt_chi]
    linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖x (m + 1) - x (m + 1 + 1)‖)]
  have hxi_eq : ((γ m - γ (m + 1)) / 2) * ‖z (m + 1 + 1)‖ ^ 2 = sfspsXi γ z (m + 1) := by simp
  linarith

/-- The triple sequence $\{V^k\}_{k \ge 1}$ generated by S-FSPS is bounded. -/
theorem sfsps_tripleSeq_isBounded (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) :
    Bornology.IsBounded (Set.range (fun k ↦ (x (k + 1), y (k + 1), z (k + 1)))) := by
  obtain ⟨R_x, hRx⟩ := isBounded_iff_forall_norm_le.1 hAss.S_compact.isBounded
  obtain ⟨R_f, hRf⟩ := hAss.exists_norm_le_subdifferential_f
  rw [isBounded_iff_forall_norm_le]; refine ⟨max R_x (max R_f ℓ), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hnx : ‖x (k + 1)‖ ≤ R_x := hRx _ (hOrbit.x_mem hAss.S_isClosed hAss.S_convex (k + 1))
  have hny : ‖y (k + 1)‖ ≤ R_f :=
    hRf (x k) (hOrbit.x_mem hAss.S_isClosed hAss.S_convex k) (y (k + 1)) (hOrbit.y_succ_mem k)
  have hnz : ‖z (k + 1)‖ ≤ ℓ := norm_z_succ_le hAss hOrbit k
  simp only [Prod.norm_def]
  exact max_le (hnx.trans (le_max_left _ _))
    ((max_le (hny.trans (le_max_left _ _)) (hnz.trans (le_max_right _ _))).trans
      (le_max_right _ _))

/-- Under `StandingAssumption` and `IsSFSPSOrbit`, the cluster-point set `sfspsClusterSet x y z`
is nonempty. -/
theorem sfspsClusterSet_nonempty (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) :
    (sfspsClusterSet x y z).Nonempty := by
  obtain ⟨V, φ, hφ_mono, hφ_tend⟩ :=
    exists_strictMono_tendsto_of_bounded (sfsps_tripleSeq_isBounded hAss hOrbit)
  exact ⟨V, mem_sfspsClusterSet_iff.2 (mapClusterPt_of_strictMono_tendsto hφ_mono hφ_tend)⟩

/-- Eventual nonnegativity of the fractional ratio sequence: there exists an index $K_1 \ge 1$ such
that $\theta_k \ge 0$ for all $k \ge K_1$. -/
theorem sfsps_theta_eventually_nonneg (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) :
    ∃ K₁ : ℕ, 1 ≤ K₁ ∧ ∀ k ≥ K₁, 0 ≤ θ k := by
  obtain ⟨m_num, hm_num_pos, hm_num_le⟩ := hAss.exists_pos_le_toReal_add
  obtain ⟨m_f, _, hm_f_pos, hm_f_le⟩ := hAss.exists_bounds_toReal_f_comp
  have htend : Tendsto (fun m ↦ γ m * ℓ ^ 2 / 2) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using
      (hOrbit.schedule.tendsto_zero.mul_const (ℓ ^ 2)).div_const 2
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hm_num_pos))
  refine ⟨M₀ + 1, Nat.succ_le_succ (Nat.zero_le M₀), fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.succ_le_succ (Nat.zero_le M₀)) hk)
  have hxm1 : x (m + 1) ∈ S := hOrbit.x_mem hAss.S_isClosed hAss.S_convex (m + 1)
  have hγm : 0 < γ m := hOrbit.schedule.pos m
  have hgap := (toReal_sub_toReal_moreauYosida_bounds hAss.g_proper hAss.g_convex hAss.g_lsc
    hAss.ell_pos hAss.A_image_subset_dom_subdiff hAss.dist_subdiff_le
    (mem_image_of_mem A hxm1) (Real.toNNReal_pos.2 hγm)).2
  rw [Real.coe_toNNReal (γ m) hγm.le] at hgap
  have hΨ_eq := smoothedPotentialReal_orbit_succ_eq hAss hOrbit m
  have hnum_lb : 0 ≤ smoothedPotentialReal A g h (x (m + 1)) (z (m + 1)) (γ m) := by
    linarith [hm_num_le (x (m + 1)) hxm1, hM₀ m (Nat.le_of_succ_le_succ hk)]
  rw [hOrbit.theta_succ_eq m]
  exact div_nonneg hnum_lb (hm_f_pos.trans_le (hm_f_le (x (m + 1)) hxm1).1).le

private theorem theta_step_le_of_nonneg (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) {m_f M_f : ℝ} (hm_f_pos : 0 < m_f)
    (hf_bds : ∀ u ∈ S, m_f ≤ (f (K u)).toReal ∧ (f (K u)).toReal ≤ M_f)
    {k : ℕ} (hk : 1 ≤ k) (hθk : 0 ≤ θ k) :
    θ (k + 1) - θ k + (sfspsTildeC A L_h χ γ k / M_f) * ‖x k - x (k + 1)‖ ^ 2 ≤
      sfspsXi γ z k / m_f := by
  obtain ⟨hxi_nn, htc_pos, hfstar_top, -, hdesc⟩ := sfsps_potential_descent hAss hOrbit hk
  have hxk : x k ∈ S := hOrbit.x_mem hAss.S_isClosed hAss.S_convex k
  have hxk1 : x (k + 1) ∈ S := hOrbit.x_mem hAss.S_isClosed hAss.S_convex (k + 1)
  have hfk_pos : 0 < (f (K (x k))).toReal := hm_f_pos.trans_le (hf_bds (x k) hxk).1
  have hfk1_mf : m_f ≤ (f (K (x (k + 1)))).toReal := (hf_bds (x (k + 1)) hxk1).1
  have hfk1_Mf : (f (K (x (k + 1)))).toReal ≤ M_f := (hf_bds (x (k + 1)) hxk1).2
  have hfk1_pos : 0 < (f (K (x (k + 1)))).toReal := hm_f_pos.trans_le hfk1_mf
  have hΨ_k : θ k * (f (K (x k))).toReal = smoothedPotentialReal A g h (x k) (z k) (γ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [Nat.add_sub_cancel]
    rw [hOrbit.theta_succ_eq m, div_mul_cancel₀ _ hfk_pos.ne']
  have hΨ_k1 : θ (k + 1) * (f (K (x (k + 1)))).toReal =
      smoothedPotentialReal A g h (x (k + 1)) (z (k + 1)) (γ k) := by
    rw [hOrbit.theta_succ_eq k, div_mul_cancel₀ _ hfk1_pos.ne']
  have hfk1_ne_top : f (K (x (k + 1))) ≠ ⊤ :=
    interior_subset (hAss.K_image_subset_interior (mem_image_of_mem K hxk1))
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ _) hfk1_ne_top hfstar_top
  rw [innerₗ_apply_apply] at hfy
  have hmul_fy := mul_le_mul_of_nonneg_left (show ⟪K (x (k + 1)), y (k + 1)⟫_ℝ -
    (TauCeti.fenchelConjugate (innerₗ _) f (y (k + 1))).toReal ≤ (f (K (x (k + 1)))).toReal by
      linarith) hθk
  have hraw : (θ (k + 1) - θ k) * (f (K (x (k + 1)))).toReal +
      sfspsTildeC A L_h χ γ k * ‖x k - x (k + 1)‖ ^ 2 ≤ sfspsXi γ z k := by linarith
  have hdiv : θ (k + 1) - θ k +
      (sfspsTildeC A L_h χ γ k / (f (K (x (k + 1)))).toReal) * ‖x k - x (k + 1)‖ ^ 2 ≤
      sfspsXi γ z k / (f (K (x (k + 1)))).toReal := by
    have h1 := (div_le_div_iff_of_pos_right hfk1_pos).2 hraw
    rwa [show ((θ (k + 1) - θ k) * (f (K (x (k + 1)))).toReal +
        sfspsTildeC A L_h χ γ k * ‖x k - x (k + 1)‖ ^ 2) / (f (K (x (k + 1)))).toReal =
      θ (k + 1) - θ k +
        (sfspsTildeC A L_h χ γ k / (f (K (x (k + 1)))).toReal) * ‖x k - x (k + 1)‖ ^ 2 by
      field_simp [hfk1_pos.ne']] at h1
  have hlhs := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left htc_pos.le hfk1_pos hfk1_Mf) (sq_nonneg ‖x k - x (k + 1)‖)
  have hrhs := div_le_div_of_nonneg_left hxi_nn hm_f_pos hfk1_mf
  linarith

private theorem sum_sfspsXi_shift_le (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) {K₁ : ℕ} (hK₁ : 1 ≤ K₁) (N : ℕ) :
    ∑ j ∈ Finset.range N, sfspsXi γ z (j + K₁) ≤ (ℓ ^ 2 / 2) * γ (K₁ - 1) := by
  obtain ⟨M₀, rfl⟩ := Nat.exists_eq_add_of_le' hK₁; simp only [Nat.add_sub_cancel]
  have hterm : ∀ j ∈ Finset.range N,
      sfspsXi γ z (j + (M₀ + 1)) ≤ (ℓ ^ 2 / 2) * (γ (j + M₀) - γ (j + 1 + M₀)) := fun j _ ↦ by
    rw [sfspsXi_def, show j + (M₀ + 1) - 1 = j + M₀ by omega,
      show j + 1 + M₀ = j + (M₀ + 1) by omega]
    have hγ_le : 0 ≤ γ (j + M₀) - γ (j + (M₀ + 1)) :=
      sub_nonneg.2 (hOrbit.schedule.antitone (by omega))
    have hnz := pow_le_pow_left₀ (norm_nonneg _) (norm_z_succ_le hAss hOrbit (j + (M₀ + 1))) 2
    nlinarith
  calc ∑ j ∈ Finset.range N, sfspsXi γ z (j + (M₀ + 1))
      ≤ ∑ j ∈ Finset.range N, (ℓ ^ 2 / 2) * (γ (j + M₀) - γ (j + 1 + M₀)) :=
        Finset.sum_le_sum hterm
    _ = (ℓ ^ 2 / 2) * (γ M₀ - γ (N + M₀)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ γ (j + M₀)) N, zero_add]
    _ ≤ (ℓ ^ 2 / 2) * γ M₀ := by
        have : 0 ≤ ℓ ^ 2 / 2 := by positivity
        nlinarith [(hOrbit.schedule.pos (N + M₀)).le]

/-- Convergence of the fractional parameter sequence $\{\theta_k\}$ to a nonnegative limit
$\overline{\theta} \ge 0$. -/
theorem sfsps_theta_converges (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) :
    ∃ θ_bar : ℝ, 0 ≤ θ_bar ∧ Tendsto θ atTop (𝓝 θ_bar) := by
  obtain ⟨K₁, hK₁, hθ_nonneg⟩ := sfsps_theta_eventually_nonneg hAss hOrbit
  obtain ⟨m_f, M_f, hm_f_pos, hf_bds⟩ := hAss.exists_bounds_toReal_f_comp
  have hMf_pos : 0 < M_f :=
    (hm_f_pos.trans_le (hf_bds (x 0) hOrbit.x_zero_mem).1).trans_le
      (hf_bds (x 0) hOrbit.x_zero_mem).2
  let xiDiv : ℕ → ℝ := fun j ↦ sfspsXi γ z (j + K₁) / m_f
  have hxi_nn : ∀ j, 0 ≤ xiDiv j := fun j ↦
    div_nonneg (sfspsXi_nonneg_of_schedule hOrbit.schedule z (j + K₁)) hm_f_pos.le
  set B : ℝ := ((ℓ ^ 2 / 2) * γ (K₁ - 1)) / m_f
  have hxi_sum_le : ∀ N, ∑ j ∈ Finset.range N, xiDiv j ≤ B := fun N ↦ by
    dsimp only [xiDiv, B]; rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (sum_sfspsXi_shift_le hAss hOrbit hK₁ N) hm_f_pos.le
  have hxi_summable : Summable xiDiv := summable_of_sum_range_le hxi_nn hxi_sum_le
  let u : ℕ → ℝ := fun N ↦ θ (N + K₁) - ∑ j ∈ Finset.range N, xiDiv j
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun N ↦ by
    have hstep := theta_step_le_of_nonneg hAss hOrbit hm_f_pos hf_bds
      (le_trans hK₁ (Nat.le_add_left K₁ N)) (hθ_nonneg (N + K₁) (Nat.le_add_left K₁ N))
    have htc_nn : 0 ≤ (sfspsTildeC A L_h χ γ (N + K₁) / M_f) *
        ‖x (N + K₁) - x (N + K₁ + 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg (sfspsTildeC_pos_of_orbit hOrbit (N + K₁)).le hMf_pos.le)
        (sq_nonneg _)
    dsimp only [u]; rw [Finset.sum_range_succ, show N + 1 + K₁ = N + K₁ + 1 by omega]
    dsimp only [xiDiv] at *; linarith
  have hu_bdd : BddBelow (Set.range u) := ⟨-B, by
    rintro _ ⟨N, rfl⟩; dsimp only [u]
    linarith [hθ_nonneg (N + K₁) (Nat.le_add_left K₁ N), hxi_sum_le N]⟩
  set θ_bar : ℝ := (⨅ N, u N) + ∑' j, xiDiv j
  have hθ_shift_tend : Tendsto (fun N ↦ θ (N + K₁)) atTop (𝓝 θ_bar) :=
    ((tendsto_atTop_ciInf hu_anti hu_bdd).add hxi_summable.hasSum.tendsto_sum_nat).congr
      fun N ↦ by dsimp only [u]; ring
  have hθ_bar_nn : 0 ≤ θ_bar :=
    ge_of_tendsto hθ_shift_tend (Eventually.of_forall fun N ↦
      hθ_nonneg (N + K₁) (Nat.le_add_left K₁ N))
  exact ⟨θ_bar, hθ_bar_nn, (tendsto_add_atTop_iff_nat K₁).1 hθ_shift_tend⟩

private theorem summable_sfspsDelta_mul_norm_sub_sq (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) :
    Summable (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖ ^ 2) := by
  obtain ⟨K₁, hK₁, hθ_nonneg⟩ := sfsps_theta_eventually_nonneg hAss hOrbit
  obtain ⟨m_f, M_f, hm_f_pos, hf_bds⟩ := hAss.exists_bounds_toReal_f_comp
  have hMf_pos : 0 < M_f :=
    (hm_f_pos.trans_le (hf_bds (x 0) hOrbit.x_zero_mem).1).trans_le
      (hf_bds (x 0) hOrbit.x_zero_mem).2
  let term : ℕ → ℝ := fun j ↦
    (sfspsTildeC A L_h χ γ (j + K₁) / M_f) * ‖x (j + K₁ + 1) - x (j + K₁)‖ ^ 2
  have hterm_nn : ∀ j, 0 ≤ term j := fun j ↦
    mul_nonneg (div_nonneg (sfspsTildeC_pos_of_orbit hOrbit (j + K₁)).le hMf_pos.le) (sq_nonneg _)
  set B : ℝ := θ K₁ + ((ℓ ^ 2 / 2) * γ (K₁ - 1)) / m_f
  have hterm_sum_le : ∀ N, ∑ j ∈ Finset.range N, term j ≤ B := fun N ↦ by
    have hstep_j : ∀ j ∈ Finset.range N,
        term j ≤ (θ (j + K₁) - θ (j + 1 + K₁)) + sfspsXi γ z (j + K₁) / m_f := fun j _ ↦ by
      have hst := theta_step_le_of_nonneg hAss hOrbit hm_f_pos hf_bds
        (le_trans hK₁ (Nat.le_add_left K₁ j)) (hθ_nonneg (j + K₁) (Nat.le_add_left K₁ j))
      rw [norm_sub_rev (x (j + K₁)) (x (j + K₁ + 1))] at hst; dsimp only [term]
      rw [show j + 1 + K₁ = j + K₁ + 1 by omega]; linarith
    have hsum1 := Finset.sum_le_sum hstep_j
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun j ↦ θ (j + K₁)) N,
      ← Finset.sum_div, zero_add] at hsum1
    dsimp only [B]
    linarith [hθ_nonneg (N + K₁) (Nat.le_add_left K₁ N),
      div_le_div_of_nonneg_right (sum_sfspsXi_shift_le hAss hOrbit hK₁ N) hm_f_pos.le]
  have hχ_pos : 0 < χ - 1 := sub_pos.2 hOrbit.one_lt_chi
  have hscale := (summable_of_sum_range_le hterm_nn hterm_sum_le).mul_left
    ((2 * χ / (χ - 1)) * M_f)
  refine (summable_nat_add_iff K₁).1 (hscale.congr fun j ↦ ?_)
  dsimp only [term]; rw [sfspsTildeC_def, sfspsDelta_def]; field_simp [hχ_pos.ne', hMf_pos.ne']

/-- Vanishing lower limit of the scaled primal step residuals:
$\liminf_{k \to +\infty} \delta_k \|x^{k+1} - x^k\| = 0$, together with existence of a strictly
increasing subsequence along which $\delta_{k_j} \|x^{k_j+1} - x^{k_j}\| \to 0$. -/
theorem sfsps_liminf_delta_step_eq_zero (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) ∧
      Filter.liminf (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) atTop = 0 ∧
      ∃ k_seq : ℕ → ℕ, StrictMono k_seq ∧
        Tendsto (fun j ↦ sfspsDelta A L_h χ γ (k_seq j) * ‖x (k_seq j + 1) - x (k_seq j)‖)
          atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (hOrbit.delta_pos k).le (norm_nonneg _)
  have hsum_sq := summable_sfspsDelta_mul_norm_sub_sq hAss hOrbit
  have hnot_inv := not_summable_one_div_sfspsDelta A hOrbit.L_h_pos hOrbit.one_lt_chi
    hOrbit.schedule
  have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, a k < ε := fun ε hε ↦ by
    by_contra hnot
    rw [Filter.not_frequently] at hnot; simp only [not_lt] at hnot
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hnot
    have hsq_shift := ((summable_nat_add_iff K₂).2 hsum_sq).mul_left (1 / ε ^ 2)
    have hinv_le : ∀ j, 1 / sfspsDelta A L_h χ γ (j + K₂) ≤
        (1 / ε ^ 2) * (sfspsDelta A L_h χ γ (j + K₂) * ‖x (j + K₂ + 1) - x (j + K₂)‖ ^ 2) :=
      fun j ↦ by
        have hδ_pos := hOrbit.delta_pos (j + K₂)
        have hsq : ε ^ 2 ≤ (a (j + K₂)) ^ 2 :=
          pow_le_pow_left₀ hε.le (hK₂ (j + K₂) (Nat.le_add_left K₂ j)) 2
        rw [show (a (j + K₂)) ^ 2 = sfspsDelta A L_h χ γ (j + K₂) *
          (sfspsDelta A L_h χ γ (j + K₂) * ‖x (j + K₂ + 1) - x (j + K₂)‖ ^ 2) by
            dsimp only [a]; ring] at hsq
        calc 1 / sfspsDelta A L_h χ γ (j + K₂)
            ≤ (sfspsDelta A L_h χ γ (j + K₂) * ‖x (j + K₂ + 1) - x (j + K₂)‖ ^ 2) / ε ^ 2 :=
              (div_le_div_iff₀ hδ_pos (sq_pos_of_pos hε)).2 (by linarith)
          _ = (1 / ε ^ 2) * (sfspsDelta A L_h χ γ (j + K₂) * ‖x (j + K₂ + 1) - x (j + K₂)‖ ^ 2) :=
              by ring
    exact hnot_inv ((summable_nat_add_iff K₂).1 (Summable.of_nonneg_of_le
      (fun j ↦ one_div_nonneg.2 (hOrbit.delta_pos (j + K₂)).le) hinv_le hsq_shift))
  have hev_le_zero : ∀ c : ℝ, (∀ᶠ k in atTop, c ≤ a k) → c ≤ 0 := fun c hc ↦ by
    by_contra! hc_pos
    obtain ⟨k, hk_lt, hk_ge⟩ := ((hfreq c hc_pos).and_eventually hc).exists; linarith
  obtain ⟨k_seq, hk_mono, hk_lt⟩ := exists_strictMono_lt_of_frequently hfreq
  refine ⟨⟨0, Filter.eventually_map.2 (Eventually.of_forall ha_nn)⟩,
    ⟨0, fun c hc ↦ hev_le_zero c (Filter.eventually_map.1 hc)⟩, ?_, k_seq, hk_mono,
    squeeze_zero (fun j ↦ ha_nn (k_seq j)) (fun j ↦ (hk_lt j).le) tendsto_inv_nat_add_one⟩
  rw [Filter.liminf_eq]
  exact IsGreatest.csSup_eq ⟨Eventually.of_forall ha_nn, fun c hc ↦ hev_le_zero c hc⟩

/-- Objective-quotient identification on cluster points: at every cluster point
$(\overline{x}, \overline{y}, \overline{z}) \in \Omega$, $\overline{x} \in \mathcal{S}$ and
$\frac{g(A\overline{x}) + h(\overline{x}) + \iota_{\mathcal{S}}(\overline{x})}{f(K\overline{x})}
  = \overline{\theta}$. -/
theorem sfsps_clusterPt_objective_eq (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) {θ_bar : ℝ}
    (hθ : Tendsto θ atTop (𝓝 θ_bar))
    {x_bar : EuclideanSpace ℝ (Fin n)} {y_bar : EuclideanSpace ℝ (Fin p)}
    {z_bar : EuclideanSpace ℝ (Fin s)} (hV : (x_bar, y_bar, z_bar) ∈ sfspsClusterSet x y z) :
    x_bar ∈ S ∧
      ((g (A x_bar)).toReal + h x_bar + (Optimization.erealIndicator S x_bar).toReal) /
          (f (K x_bar)).toReal = θ_bar := by
  obtain ⟨φ, hφ_mono, hφ_tend⟩ :=
    exists_strictMono_tendsto_of_mapClusterPt (mem_sfspsClusterSet_iff.1 hV)
  have hx_tend : Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝 x_bar) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hx_mem_j : ∀ j, x (φ j + 1) ∈ S := fun j ↦
    hOrbit.x_mem hAss.S_isClosed hAss.S_convex (φ j + 1)
  have hx_bar : x_bar ∈ S := hAss.S_isClosed.mem_of_tendsto hx_tend (Eventually.of_forall hx_mem_j)
  refine ⟨hx_bar, ?_⟩
  have hγ_sub : Tendsto (fun j ↦ γ (φ j)) atTop (𝓝 0) :=
    hOrbit.schedule.tendsto_zero.comp hφ_mono.tendsto_atTop
  have hAx_tend : Tendsto (fun j ↦ A (x (φ j + 1))) atTop (𝓝 (A x_bar)) :=
    (A.continuous.tendsto x_bar).comp hx_tend
  have hmoreau_tend : Tendsto
      (fun j ↦ (TauCeti.moreauYosida g (Real.toNNReal (γ (φ j))) (A (x (φ j + 1)))).toReal)
      atTop (𝓝 (g (A x_bar)).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hub : ∀ j,
        ‖(TauCeti.moreauYosida g (Real.toNNReal (γ (φ j))) (A (x (φ j + 1)))).toReal -
            (g (A x_bar)).toReal‖ ≤
          γ (φ j) * ℓ ^ 2 / 2 + ℓ * ‖A (x (φ j + 1)) - A x_bar‖ := fun j ↦ by
      have hγj : 0 < γ (φ j) := hOrbit.schedule.pos (φ j)
      have hgap := toReal_sub_toReal_moreauYosida_bounds hAss.g_proper hAss.g_convex hAss.g_lsc
        hAss.ell_pos hAss.A_image_subset_dom_subdiff hAss.dist_subdiff_le
        (mem_image_of_mem A (hx_mem_j j)) (Real.toNNReal_pos.2 hγj)
      rw [Real.coe_toNNReal (γ (φ j)) hγj.le] at hgap
      have hlip := abs_toReal_sub_le_of_mem_image hAss.A_image_subset_dom_subdiff
        hAss.dist_subdiff_le (mem_image_of_mem A (hx_mem_j j)) (mem_image_of_mem A hx_bar)
      rw [Real.norm_eq_abs]
      have htri := abs_sub_le
        (TauCeti.moreauYosida g (Real.toNNReal (γ (φ j))) (A (x (φ j + 1)))).toReal
        (g (A (x (φ j + 1)))).toReal (g (A x_bar)).toReal
      have h1 : |(TauCeti.moreauYosida g (Real.toNNReal (γ (φ j))) (A (x (φ j + 1)))).toReal -
          (g (A (x (φ j + 1)))).toReal| ≤ γ (φ j) * ℓ ^ 2 / 2 := by
        rw [abs_sub_comm, abs_of_nonneg hgap.1]; exact hgap.2
      linarith
    have h1 : Tendsto (fun j ↦ γ (φ j) * ℓ ^ 2 / 2) atTop (𝓝 0) := by
      simpa only [zero_mul, zero_div] using (hγ_sub.mul_const (ℓ ^ 2)).div_const 2
    have h2 : Tendsto (fun j ↦ ℓ * ‖A (x (φ j + 1)) - A x_bar‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 hAx_tend)).const_mul ℓ
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hub (by simpa only [add_zero] using h1.add h2)
  have hx_within : Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝[S] x_bar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
      (Eventually.of_forall hx_mem_j)
  have hh_tend : Tendsto (fun j ↦ h (x (φ j + 1))) atTop (𝓝 (h x_bar)) :=
    (hAss.continuousOn_h x_bar hx_bar).tendsto.comp hx_within
  have hf_cont_S : ContinuousOn (fun u ↦ (f (K u)).toReal) S :=
    (continuousOn_toReal_of_subset_interior hAss.f_proper.ne_bot hAss.f_convex
      hAss.K_image_subset_interior).comp K.continuous.continuousOn (mapsTo_image K S)
  have hf_tend : Tendsto (fun j ↦ (f (K (x (φ j + 1)))).toReal) atTop (𝓝 (f (K x_bar)).toReal) :=
    (hf_cont_S x_bar hx_bar).tendsto.comp hx_within
  obtain ⟨m_f, _, hm_f_pos, hf_bds⟩ := hAss.exists_bounds_toReal_f_comp
  have hf_bar_ne : (f (K x_bar)).toReal ≠ 0 := (hm_f_pos.trans_le (hf_bds x_bar hx_bar).1).ne'
  have hΨ_tend := (hmoreau_tend.add hh_tend).congr fun j ↦
    (smoothedPotentialReal_orbit_succ_eq hAss hOrbit (φ j)).symm
  have hθ_sub1 := (hΨ_tend.div hf_tend hf_bar_ne).congr fun j ↦ (hOrbit.theta_succ_eq (φ j)).symm
  have hφ1_mono : StrictMono (fun j ↦ φ j + 1) := fun _ _ hab ↦ Nat.add_lt_add_right (hφ_mono hab) 1
  rw [Optimization.erealIndicator_of_mem hx_bar, EReal.toReal_zero, add_zero]
  exact tendsto_nhds_unique hθ_sub1 (hθ.comp hφ1_mono.tendsto_atTop)

/-- Limiting lifted stationarity of vanishing-step subsequence cluster points: for any subsequence
$\{x^{k_j}\}$ satisfying $\lim_{j \to +\infty} \delta_{k_j} \|x^{k_j + 1} - x^{k_j}\| = 0$, a
cluster point of $\{x^{k_j}\}$ exists and every cluster point $\overline{x}$ is a limiting lifted
stationary point of the fractional optimization problem. -/
theorem sfsps_subseq_clusterPt_limitingLiftedStationary
    (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ)
    {k_seq : ℕ → ℕ} (hk_mono : StrictMono k_seq)
    (hk_step : Tendsto
      (fun j ↦ sfspsDelta A L_h χ γ (k_seq j) * ‖x (k_seq j + 1) - x (k_seq j)‖) atTop (𝓝 0)) :
    (∃ x_bar, MapClusterPt x_bar atTop (fun j ↦ x (k_seq j))) ∧
      ∀ x_bar, MapClusterPt x_bar atTop (fun j ↦ x (k_seq j)) →
        IsLimitingLiftedStationary S A K g f h x_bar := by
  have hx_bdd : Bornology.IsBounded (Set.range (fun j ↦ x (k_seq j))) :=
    hAss.S_compact.isBounded.subset
      (by rintro _ ⟨j, rfl⟩; exact hOrbit.x_mem hAss.S_isClosed hAss.S_convex (k_seq j))
  obtain ⟨x₀, ψ₀, hψ₀_mono, hψ₀_tend⟩ := exists_strictMono_tendsto_of_bounded hx_bdd
  refine ⟨⟨x₀, mapClusterPt_of_strictMono_tendsto hψ₀_mono hψ₀_tend⟩, fun x_bar hx_cl ↦ ?_⟩
  obtain ⟨θ_bar, -, hθ_tend⟩ := sfsps_theta_converges hAss hOrbit
  obtain ⟨φ₀, hφ₀_mono, hφ₀_tend⟩ := exists_strictMono_tendsto_of_mapClusterPt hx_cl
  let φ : ℕ → ℕ := fun s ↦ φ₀ (s + 1)
  have hφ_mono : StrictMono φ := hφ₀_mono.comp (strictMono_id.add_const 1)
  let idx₁ : ℕ → ℕ := fun s ↦ k_seq (φ s)
  have hidx₁_mono : StrictMono idx₁ := hk_mono.comp hφ_mono
  have hidx₁_ge : ∀ s, 1 ≤ idx₁ s := fun s ↦
    le_trans (Nat.succ_le_succ (Nat.zero_le s))
      (le_trans (hφ₀_mono.id_le (s + 1)) (hk_mono.id_le (φ s)))
  have hx_idx₁_tend : Tendsto (fun s ↦ x (idx₁ s)) atTop (𝓝 x_bar) :=
    hφ₀_tend.comp (tendsto_add_atTop_nat 1)
  have hx_bar : x_bar ∈ S := hAss.S_isClosed.mem_of_tendsto hx_idx₁_tend
    (Eventually.of_forall fun s ↦ hOrbit.x_mem hAss.S_isClosed hAss.S_convex (idx₁ s))
  have hstep_idx₁ : Tendsto
      (fun s ↦ sfspsDelta A L_h χ γ (idx₁ s) * ‖x (idx₁ s + 1) - x (idx₁ s)‖) atTop (𝓝 0) :=
    hk_step.comp hφ_mono.tendsto_atTop
  have hχL_pos : 0 < χ * L_h := mul_pos (zero_lt_one.trans hOrbit.one_lt_chi) hOrbit.L_h_pos
  have hdiff_tend : Tendsto (fun s ↦ x (idx₁ s + 1) - x (idx₁ s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : ∀ s, ‖x (idx₁ s + 1) - x (idx₁ s)‖ ≤
        (1 / (χ * L_h)) * (sfspsDelta A L_h χ γ (idx₁ s) * ‖x (idx₁ s + 1) - x (idx₁ s)‖) :=
      fun s ↦ by
        rw [one_div_mul_eq_div, le_div_iff₀' hχL_pos]
        exact mul_le_mul_of_nonneg_right
          (mul_le_sfspsDelta A (L_h := L_h) (zero_lt_one.trans hOrbit.one_lt_chi)
            (hOrbit.schedule.pos (idx₁ s))) (norm_nonneg _)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hub
      (by simpa only [mul_zero] using hstep_idx₁.const_mul (1 / (χ * L_h)))
  have hx_succ_tend : Tendsto (fun s ↦ x (idx₁ s + 1)) atTop (𝓝 x_bar) := by
    simpa only [zero_add, sub_add_cancel] using hdiff_tend.add hx_idx₁_tend
  obtain ⟨R_f, hRf⟩ := hAss.exists_norm_le_subdifferential_f
  have htuple_bdd : Bornology.IsBounded
      (Set.range (fun s ↦ (y (idx₁ s), z (idx₁ s), y (idx₁ s + 1)))) := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨max R_f (max ℓ R_f), ?_⟩
    rintro _ ⟨s, rfl⟩; obtain ⟨ms, hms⟩ := Nat.exists_eq_add_of_le' (hidx₁_ge s)
    have hy1 : ‖y (idx₁ s)‖ ≤ R_f := by
      rw [hms]
      exact hRf (x ms) (hOrbit.x_mem hAss.S_isClosed hAss.S_convex ms) _ (hOrbit.y_succ_mem ms)
    have hz1 : ‖z (idx₁ s)‖ ≤ ℓ := by rw [hms]; exact norm_z_succ_le hAss hOrbit ms
    have hy2 : ‖y (idx₁ s + 1)‖ ≤ R_f :=
      hRf _ (hOrbit.x_mem hAss.S_isClosed hAss.S_convex (idx₁ s)) _ (hOrbit.y_succ_mem (idx₁ s))
    simp only [Prod.norm_def]
    exact max_le (hy1.trans (le_max_left _ _))
      ((max_le (hz1.trans (le_max_left _ _)) (hy2.trans (le_max_right _ _))).trans
        (le_max_right _ _))
  obtain ⟨⟨y_tilde, q_bar, y_bar⟩, ψ, hψ_mono, hψ_tend⟩ :=
    exists_strictMono_tendsto_of_bounded htuple_bdd
  let idx : ℕ → ℕ := fun s ↦ idx₁ (ψ s)
  have hidx_mono : StrictMono idx := hidx₁_mono.comp hψ_mono
  have hidx_ge : ∀ s, 1 ≤ idx s := fun s ↦ hidx₁_ge (ψ s)
  have hx_idx_tend : Tendsto (fun s ↦ x (idx s)) atTop (𝓝 x_bar) :=
    hx_idx₁_tend.comp hψ_mono.tendsto_atTop
  have hx_idx_succ_tend : Tendsto (fun s ↦ x (idx s + 1)) atTop (𝓝 x_bar) :=
    hx_succ_tend.comp hψ_mono.tendsto_atTop
  have hy_tilde_tend : Tendsto (fun s ↦ y (idx s)) atTop (𝓝 y_tilde) :=
    (continuous_fst.tendsto _).comp hψ_tend
  have hq_tend : Tendsto (fun s ↦ z (idx s)) atTop (𝓝 q_bar) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hψ_tend
  have hy_bar_tend : Tendsto (fun s ↦ y (idx s + 1)) atTop (𝓝 y_bar) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hψ_tend
  have hmseq_mono : StrictMono (fun s ↦ idx s - 1) := fun a b hab ↦ by
    have := hidx_mono hab; have := hidx_ge a; have := hidx_ge b; dsimp only; omega
  have hV_mem : (x_bar, y_tilde, q_bar) ∈ sfspsClusterSet x y z := by
    rw [mem_sfspsClusterSet_iff]
    refine mapClusterPt_of_strictMono_tendsto hmseq_mono
      ((hx_idx_tend.prodMk_nhds (hy_tilde_tend.prodMk_nhds hq_tend)).congr fun s ↦ ?_)
    simp only [Nat.sub_add_cancel (hidx_ge s)]
  have hθ_obj : ((g (A x_bar)).toReal + h x_bar) / (f (K x_bar)).toReal = θ_bar := by
    have hvi := (sfsps_clusterPt_objective_eq hAss hOrbit hθ_tend hV_mem).2
    rwa [Optimization.erealIndicator_of_mem hx_bar, EReal.toReal_zero, add_zero] at hvi
  have hy_bar_mem : y_bar ∈ TauCeti.subdifferential (innerₗ _) f (K x_bar) :=
    mem_subdifferential_of_tendsto hAss.f_proper hAss.f_lsc
      ((K.continuous.tendsto x_bar).comp hx_idx_tend) hy_bar_tend
      (fun s ↦ hOrbit.y_succ_mem (idx s))
  let p_seq : ℕ → EuclideanSpace ℝ (Fin s) := fun s ↦
    VariationalAnalysis.proximalOp g (Real.toNNReal (γ (idx s - 1))) (A (x (idx s)))
  have hq_sub_p : ∀ s, z (idx s) ∈ TauCeti.subdifferential (innerₗ _) g (p_seq s) := fun s ↦ by
    obtain ⟨ms, hms⟩ := Nat.exists_eq_add_of_le' (hidx_ge s)
    have hγms : 0 < Real.toNNReal (γ ms) := Real.toNNReal_pos.2 (hOrbit.schedule.pos ms)
    dsimp only [p_seq]
    rw [hms, Nat.add_sub_cancel,
      hOrbit.z_succ_eq_gradient_moreauYosida hAss.g_proper hAss.g_convex hAss.g_lsc ms,
      VariationalAnalysis.gradient_toReal_moreauYosida hAss.g_proper hAss.g_convex
        hAss.g_lsc hγms (A (x (ms + 1)))]
    exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hAss.g_proper hAss.g_convex
      hAss.g_lsc hγms (A (x (ms + 1)))
  have hp_tend : Tendsto p_seq atTop (𝓝 (A x_bar)) := by
    have hp_diff_zero : Tendsto (fun s ↦ p_seq s - A (x (idx s))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hub : ∀ s, ‖p_seq s - A (x (idx s))‖ ≤ γ (idx s - 1) * ℓ := fun s ↦ by
        have hγs : 0 < γ (idx s - 1) := hOrbit.schedule.pos (idx s - 1)
        have hnb := norm_proximalOp_sub_le hAss.g_proper hAss.g_convex hAss.g_lsc hAss.ell_pos
          hAss.A_image_subset_dom_subdiff hAss.dist_subdiff_le
          (mem_image_of_mem A (hOrbit.x_mem hAss.S_isClosed hAss.S_convex (idx s)))
          (Real.toNNReal_pos.2 hγs)
        rwa [Real.coe_toNNReal (γ (idx s - 1)) hγs.le] at hnb
      have hγ_tend : Tendsto (fun s ↦ γ (idx s - 1) * ℓ) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          (hOrbit.schedule.tendsto_zero.comp hmseq_mono.tendsto_atTop).mul_const ℓ
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hub hγ_tend
    have hAx_idx_tend : Tendsto (fun s ↦ A (x (idx s))) atTop (𝓝 (A x_bar)) :=
      (A.continuous.tendsto x_bar).comp hx_idx_tend
    simpa only [zero_add, sub_add_cancel] using hp_diff_zero.add hAx_idx_tend
  have hq_bar_mem : q_bar ∈ TauCeti.subdifferential (innerₗ _) g (A x_bar) :=
    mem_subdifferential_of_tendsto hAss.g_proper hAss.g_lsc hp_tend hq_tend hq_sub_p
  let ξ_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun s ↦
    -(sfspsDelta A L_h χ γ (idx s) • (x (idx s + 1) - x (idx s))) -
      A.adjoint (z (idx s)) - gradient h (x (idx s)) + θ (idx s) • K.adjoint (y (idx s + 1))
  set ξ_bar : EuclideanSpace ℝ (Fin n) :=
    -A.adjoint q_bar - gradient h x_bar + θ_bar • K.adjoint y_bar
  have hδ_vec_zero : Tendsto
      (fun s ↦ sfspsDelta A L_h χ γ (idx s) • (x (idx s + 1) - x (idx s))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (hstep_idx₁.comp hψ_mono.tendsto_atTop).congr fun s ↦ ?_
    dsimp only [Function.comp_apply, idx]
    rw [norm_smul, Real.norm_of_nonneg (hOrbit.delta_pos (idx₁ (ψ s))).le]
  have hgrad_h_tend : Tendsto (fun s ↦ gradient h (x (idx s))) atTop (𝓝 (gradient h x_bar)) := by
    obtain ⟨U, -, hSU, -, hlip⟩ := hAss.h_smooth_nbhd
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hub : ∀ s, ‖gradient h (x (idx s)) - gradient h x_bar‖ ≤ L_h * ‖x (idx s) - x_bar‖ :=
      fun s ↦ hlip _ (hSU (hOrbit.x_mem hAss.S_isClosed hAss.S_convex (idx s))) x_bar (hSU hx_bar)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hub (by
      simpa only [mul_zero] using
        (tendsto_zero_iff_norm_tendsto_zero.1
          (tendsto_sub_nhds_zero_iff.2 hx_idx_tend)).const_mul L_h)
  have hξ_tend : Tendsto ξ_seq atTop (𝓝 ξ_bar) := by
    have h2 : Tendsto (fun s ↦ A.adjoint (z (idx s))) atTop (𝓝 (A.adjoint q_bar)) :=
      (A.adjoint.continuous.tendsto q_bar).comp hq_tend
    have h3 : Tendsto (fun s ↦ θ (idx s) • K.adjoint (y (idx s + 1))) atTop
        (𝓝 (θ_bar • K.adjoint y_bar)) :=
      (hθ_tend.comp hidx_mono.tendsto_atTop).smul
        ((K.adjoint.continuous.tendsto y_bar).comp hy_bar_tend)
    simpa only [ξ_seq, ξ_bar, neg_zero, zero_sub] using
      (((hδ_vec_zero.neg).sub h2).sub hgrad_h_tend).add h3
  have hξ_bar_mem : ξ_bar ∈ Optimization.normalCone S x_bar :=
    mem_normalCone_of_tendsto hAss.S_isClosed hx_idx_succ_tend hξ_tend
      (fun s ↦ hOrbit.normalCone_optimality hAss.S_isClosed hAss.S_convex (idx s))
  refine isLimitingLiftedStationary_of_sub_eq_zero hx_bar (hAss.f_pos_on_KS x_bar hx_bar)
    hq_bar_mem hy_bar_mem hξ_bar_mem ?_
  rw [hθ_obj]; dsimp only [ξ_bar]; abel

/-- Refined subsequential convergence theorem for S-FSPS under `StandingAssumption` and
`IsSFSPSOrbit`, without imposing $A(\mathcal{S}) \subseteq \mathrm{int}(\mathrm{dom}\, g)$,
establishing Lyapunov descent, iterate boundedness, eventual nonnegativity and convergence of
$\{\theta_k\}$, $\liminf_{k \to +\infty} \delta_k \|x^{k+1} - x^k\| = 0$, objective-quotient
identification on $\Omega$, and limiting lifted stationarity of vanishing-step subsequence cluster
points. -/
theorem sfsps_subsequential_convergence (hAss : StandingAssumption S A K g f h L_h ℓ)
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) :
    (∀ k ≥ 1,
      0 ≤ sfspsXi γ z k ∧ 0 < sfspsTildeC A L_h χ γ k ∧
        TauCeti.fenchelConjugate (innerₗ _) f (y (k + 1)) ≠ ⊤ ∧
        TauCeti.fenchelConjugate (innerₗ _) f (y (k + 1)) ≠ ⊥ ∧
        smoothedPotentialReal A g h (x (k + 1)) (z (k + 1)) (γ k) +
            θ k * ((f (K (x k))).toReal - (⟪K (x (k + 1)), y (k + 1)⟫_ℝ -
              (TauCeti.fenchelConjugate (innerₗ _) f (y (k + 1))).toReal)) ≤
          smoothedPotentialReal A g h (x k) (z k) (γ (k - 1)) -
            sfspsTildeC A L_h χ γ k * ‖x k - x (k + 1)‖ ^ 2 + sfspsXi γ z k) ∧
    Bornology.IsBounded (Set.range (fun k ↦ (x (k + 1), y (k + 1), z (k + 1)))) ∧
    (∃ K₁ : ℕ, 1 ≤ K₁ ∧ ∀ k ≥ K₁, 0 ≤ θ k) ∧
    (∃ θ_bar : ℝ, 0 ≤ θ_bar ∧ Tendsto θ atTop (𝓝 θ_bar) ∧
      ∀ x_bar y_bar z_bar, (x_bar, y_bar, z_bar) ∈ sfspsClusterSet x y z →
        x_bar ∈ S ∧
          ((g (A x_bar)).toReal + h x_bar + (Optimization.erealIndicator S x_bar).toReal) /
              (f (K x_bar)).toReal = θ_bar) ∧
    (IsBoundedUnder (· ≥ ·) atTop (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) ∧
      Filter.liminf (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) atTop = 0 ∧
      ∃ k_seq : ℕ → ℕ, StrictMono k_seq ∧
        Tendsto (fun j ↦ sfspsDelta A L_h χ γ (k_seq j) * ‖x (k_seq j + 1) - x (k_seq j)‖)
          atTop (𝓝 0)) ∧
    (∀ k_seq : ℕ → ℕ, StrictMono k_seq →
      Tendsto (fun j ↦ sfspsDelta A L_h χ γ (k_seq j) * ‖x (k_seq j + 1) - x (k_seq j)‖)
        atTop (𝓝 0) →
      (∃ x_bar, MapClusterPt x_bar atTop (fun j ↦ x (k_seq j))) ∧
        ∀ x_bar, MapClusterPt x_bar atTop (fun j ↦ x (k_seq j)) →
          IsLimitingLiftedStationary S A K g f h x_bar) := by
  obtain ⟨θ_bar, hθ_nn, hθ_tend⟩ := sfsps_theta_converges hAss hOrbit
  exact ⟨fun k hk ↦ sfsps_potential_descent hAss hOrbit hk,
    sfsps_tripleSeq_isBounded hAss hOrbit,
    sfsps_theta_eventually_nonneg hAss hOrbit,
    ⟨θ_bar, hθ_nn, hθ_tend,
      fun x_bar y_bar z_bar hV ↦ sfsps_clusterPt_objective_eq hAss hOrbit hθ_tend hV⟩,
    sfsps_liminf_delta_step_eq_zero hAss hOrbit,
    fun k_seq hk_mono hk_step ↦
      sfsps_subseq_clusterPt_limitingLiftedStationary hAss hOrbit hk_mono hk_step⟩

end OrbitTheorems

end SubsequentialConvergence

end Papers.arxiv_2608_20859

end
