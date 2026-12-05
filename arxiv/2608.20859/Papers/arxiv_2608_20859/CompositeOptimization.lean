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
public import Papers.arxiv_2608_20859.BasicCounterexample
public import Papers.arxiv_2608_20859.Subsequential

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Nonconvex Composite Optimization Specialization and Whole-Sequence Counterexample

This module formalizes the nonconvex composite optimization specialization (Section 5) of
Min Tao, *Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting
Methods*, `arXiv:2608.20859`, under standard Lean axioms.

Specifically, for the composite problem $\min_{x \in \mathcal{S}} g(Ax) + h(x)$, we establish
the subsequential convergence guarantee and exact stationarity of the reduced variable-smoothing
full-splitting iteration without requiring $A \neq 0$ or interiority of $A(\mathcal{S})$ in
$\mathrm{dom}\, g$, and deduce from the basic spiral construction that whole-sequence convergence
still fails (continuum cluster set $\{1\} \times \mathbb{S}^1$ of exact stationary points and
infinite trajectory length) even under square-summable smoothing parameters and nonzero dual
iterates.

## Main declarations

- `Papers.arxiv_2608_20859.IsReducedSFSPSOrbit.z_succ_eq_gradient_moreauYosida`,
  `Papers.arxiv_2608_20859.IsReducedSFSPSOrbit.smoothedPotentialReal_succ_eq`,
  `Papers.arxiv_2608_20859.IsReducedSFSPSOrbit.normalCone_optimality`,
  `Papers.arxiv_2608_20859.IsReducedSFSPSOrbit.dual_subdifferential_optimality`:
  Moreau-gradient dual identity, smoothed potential reduction, normal-cone primal optimality, and
  conjugate-subdifferential dual optimality along reduced S-FSPS orbits.
- `Papers.arxiv_2608_20859.reduced_norm_z_succ_le`,
  `Papers.arxiv_2608_20859.reduced_dual_isBounded`,
  `Papers.arxiv_2608_20859.exists_lower_bound_composite_on_S`:
  uniform dual iterate bound $\|z^{k+1}\| \le \ell$, boundedness of $\{z^k\}_{k \ge 0}$, and
  finite lower bound of $g \circ A + h$ on $\mathcal{S}$.
- `Papers.arxiv_2608_20859.reduced_potential_descent`,
  `Papers.arxiv_2608_20859.reduced_summable_delta_step_sq`,
  `Papers.arxiv_2608_20859.reduced_liminf_delta_step_eq_zero`:
  Lyapunov potential descent, square-step summability `∑_k δ_k ‖x^{k+1} - x^k‖² < ∞`, and
  vanishing lower limit $\liminf_{k \to \infty} \delta_k \|x^{k+1} - x^k\| = 0$.
- `Papers.arxiv_2608_20859.reduced_subseq_clusterPt_stationary`,
  `Papers.arxiv_2608_20859.reduced_sfsps_subsequential_convergence`:
  subsequential primal-dual convergence and exact lifted and primal composite stationarity.
- `Papers.arxiv_2608_20859.composite_counterexample_consequences`,
  `Papers.arxiv_2608_20859.composite_whole_sequence_counterexample`:
  specialization of the spiral counterexample ($f \equiv 1$) to the reduced composite scheme,
  yielding cluster set $\{1\} \times \mathbb{S}^1$ of exact stationary points and infinite-length
  divergent primal trajectory.

## Source correspondence

Anchored to `FGCounter20260827f.tex` (Section 5, L2116–2475):

- `\label{cor:reduced-subsequential}` (`\label{eq:reduced-liminf}`, L2160–2433):
  `IsReducedSFSPSOrbit.z_succ_eq_gradient_moreauYosida`,
  `IsReducedSFSPSOrbit.smoothedPotentialReal_succ_eq`,
  `IsReducedSFSPSOrbit.normalCone_optimality`,
  `IsReducedSFSPSOrbit.dual_subdifferential_optimality`,
  `reduced_norm_z_succ_le`, `reduced_dual_isBounded`,
  `exists_lower_bound_composite_on_S`, `reduced_potential_descent`,
  `reduced_summable_delta_step_sq`, `reduced_liminf_delta_step_eq_zero`,
  `reduced_subseq_clusterPt_stationary`, `reduced_sfsps_subsequential_convergence`.
- `\label{cor:counterexample-consequences}` (L2434–2475):
  `composite_counterexample_consequences`, `composite_whole_sequence_counterexample`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2608_20859

/-! ### Private subsequence and Fenchel–Moreau duality helpers -/

section PrivateHelpers

private theorem innerₗ_flip_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E).flip = innerₗ E := by
  ext u v
  simp [innerₗ_apply_apply]

private theorem mem_subdifferential_fenchelConjugate_innerₗ_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) {u z : H} :
    u ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z ↔
      z ∈ TauCeti.subdifferential (innerₗ H) g u := by
  have hbiconj :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg_prop.ne_bot
  have hflip :
      TauCeti.fenchelConjugate (innerₗ H).flip (TauCeti.fenchelConjugate (innerₗ H) g) u =
        g u := by
    rw [innerₗ_flip_eq]
    exact congrFun hbiconj u
  have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H) (y := z) hflip
  rwa [innerₗ_flip_eq] at hiff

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

end PrivateHelpers

/-! ### Optimality identities, dual boundedness, and objective lower bound -/

section ReducedOrbitOptimality

variable {n s : ℕ}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
  {g : EuclideanSpace ℝ (Fin s) → EReal}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {L_h χ : ℝ} {γ : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)}
  {z : ℕ → EuclideanSpace ℝ (Fin s)}

/-- Strict positivity `0 < δ_k` along any reduced S-FSPS orbit. -/
theorem IsReducedSFSPSOrbit.delta_pos
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z) (k : ℕ) :
    0 < sfspsDelta A L_h χ γ k :=
  sfspsDelta_pos A hOrbit.L_h_pos (zero_lt_one.trans hOrbit.one_lt_chi) (hOrbit.schedule.pos k)

/-- Moreau-gradient representation `z^{m+1} = ∇g_{γ_m}(A x^{m+1})` along any reduced S-FSPS
orbit when `g` is proper, convex, and lower semicontinuous. -/
theorem IsReducedSFSPSOrbit.z_succ_eq_gradient_moreauYosida
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (m : ℕ) :
    z (m + 1) = gradient
      (fun u ↦ (TauCeti.moreauYosida g (Real.toNNReal (γ m)) u).toReal) (A (x (m + 1))) := by
  have hγm : 0 < γ m := hOrbit.schedule.pos m
  have heq := proximalOp_fenchelConjugate_eq_gradient_toReal_moreauYosida
    hg_prop hg_conv hg_lsc (Real.toNNReal_pos.2 hγm) (A (x (m + 1)))
  rw [Real.coe_toNNReal (γ m) hγm.le] at heq
  rw [hOrbit.z_succ_eq m, heq]

/-- Smoothed potential reduction `Ψ(x^{m+1}, z^{m+1}; γ_m) = g_{γ_m}(A x^{m+1}) + h(x^{m+1})`
along any reduced S-FSPS orbit. -/
theorem IsReducedSFSPSOrbit.smoothedPotentialReal_succ_eq
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (m : ℕ) :
    smoothedPotentialReal A g h (x (m + 1)) (z (m + 1)) (γ m) =
      (TauCeti.moreauYosida g (Real.toNNReal (γ m)) (A (x (m + 1)))).toReal + h (x (m + 1)) := by
  have hγm : 0 < γ m := hOrbit.schedule.pos m
  have heq := smoothedPotentialReal_proximalOp_fenchelConjugate A h
    hg_prop hg_conv hg_lsc (Real.toNNReal_pos.2 hγm) (x (m + 1))
  rw [Real.coe_toNNReal (γ m) hγm.le] at heq
  rwa [hOrbit.z_succ_eq m]

/-- Normal-cone optimality inclusion for the projected-gradient primal update:
`-(∇h(x^k) + A^* z^k + δ_k (x^{k+1} - x^k)) ∈ N_S(x^{k+1})`. -/
theorem IsReducedSFSPSOrbit.normalCone_optimality
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (k : ℕ) :
    -(gradient h (x k) + A.adjoint (z k) + sfspsDelta A L_h χ γ k • (x (k + 1) - x k)) ∈
      Optimization.normalCone S (x (k + 1)) := by
  have hSne : S.Nonempty := ⟨x 0, hOrbit.x_zero_mem⟩
  have hδ : 0 < sfspsDelta A L_h χ γ k := hOrbit.delta_pos k
  set w := x k - (1 / sfspsDelta A L_h χ γ k) • (gradient h (x k) + A.adjoint (z k))
  have hx1 : x (k + 1) = Optimization.metricProj S w := hOrbit.x_succ_eq k
  have hmem : w - x (k + 1) ∈ Optimization.normalCone S (x (k + 1)) := by
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hOrbit.x_mem hS_cl hS_conv (k + 1), fun u hu ↦ ?_⟩
    rw [hx1]
    exact Optimization.inner_sub_metricProj_le_zero hSne hS_cl hS_conv w hu
  have hsmul := Optimization.smul_mem_normalCone hδ.le hmem
  have hid : sfspsDelta A L_h χ γ k • (w - x (k + 1)) =
      -(gradient h (x k) + A.adjoint (z k) + sfspsDelta A L_h χ γ k • (x (k + 1) - x k)) := by
    dsimp only [w]
    rw [smul_sub, smul_sub, smul_smul, mul_one_div_cancel hδ.ne', one_smul]
    module
  rwa [hid] at hsmul

private theorem reduced_inner_step_le
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (k : ℕ) :
    ⟪gradient h (x k) + A.adjoint (z k), x (k + 1) - x k⟫_ℝ ≤
      -(sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖ ^ 2) := by
  have hnc := (Optimization.mem_normalCone_iff.1
    (hOrbit.normalCone_optimality hS_cl hS_conv k)).2 (x k) (hOrbit.x_mem hS_cl hS_conv k)
  have hrev : x k - x (k + 1) = -(x (k + 1) - x k) := by abel
  rw [hrev, inner_neg_right, inner_neg_left, neg_neg, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hnc
  linarith

/-- Dual optimality inclusions for `z^{m+1}`: both `z^{m+1} ∈ ∂g(prox_{γ_m g}(A x^{m+1}))` and
the conjugate subdifferential relation `A x^{m+1} - γ_m z^{m+1} ∈ ∂g^*(z^{m+1})`. -/
theorem IsReducedSFSPSOrbit.dual_subdifferential_optimality
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (m : ℕ) :
    z (m + 1) ∈ TauCeti.subdifferential (innerₗ _) g
        (VariationalAnalysis.proximalOp g (Real.toNNReal (γ m)) (A (x (m + 1)))) ∧
      A (x (m + 1)) - γ m • z (m + 1) ∈
        TauCeti.subdifferential (innerₗ _)
          (TauCeti.fenchelConjugate (innerₗ _) g) (z (m + 1)) := by
  have hγm : 0 < γ m := hOrbit.schedule.pos m
  have hγ_nn : 0 < Real.toNNReal (γ m) := Real.toNNReal_pos.2 hγm
  set p := VariationalAnalysis.proximalOp g (Real.toNNReal (γ m)) (A (x (m + 1)))
  have hz_eq : z (m + 1) = (γ m)⁻¹ • (A (x (m + 1)) - p) := by
    rw [hOrbit.z_succ_eq_gradient_moreauYosida hg_prop hg_conv hg_lsc m,
      VariationalAnalysis.gradient_toReal_moreauYosida hg_prop hg_conv hg_lsc
        hγ_nn (A (x (m + 1))),
      Real.coe_toNNReal (γ m) hγm.le]
  have hz_sub : z (m + 1) ∈ TauCeti.subdifferential (innerₗ _) g p := by
    rw [hz_eq, ← Real.coe_toNNReal (γ m) hγm.le]
    exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      hg_prop hg_conv hg_lsc hγ_nn (A (x (m + 1)))
  refine ⟨hz_sub, ?_⟩
  have hp_eq : A (x (m + 1)) - γ m • z (m + 1) = p := by
    rw [hz_eq, smul_inv_smul₀ hγm.ne']
    abel
  rw [hp_eq]
  have hconj :=
    TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ _) hz_sub
  rwa [innerₗ_flip_eq] at hconj

end ReducedOrbitOptimality

section BoundednessAndLowerBound

/-- Uniform dual iterate norm bound `‖z^{k+1}‖ ≤ ℓ` for every `k ≥ 0` along a reduced S-FSPS
orbit when `A(S) ⊆ dom(∂g)` and `dist(0, ∂g(Ax)) ≤ ℓ` on `S`. -/
theorem reduced_norm_z_succ_le {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hA_dom : ∀ u ∈ S, (TauCeti.subdifferential (innerₗ _) g (A u)).Nonempty)
    (hℓ_pos : 0 < ℓ)
    (hdist : ∀ u ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A u)) ≤ ℓ)
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z) (k : ℕ) :
    ‖z (k + 1)‖ ≤ ℓ := by
  rw [hOrbit.z_succ_eq_gradient_moreauYosida hg_prop hg_conv hg_lsc k]
  exact norm_gradient_toReal_moreauYosida_le hg_prop hg_conv hg_lsc hℓ_pos hA_dom hdist
    (mem_image_of_mem A (hOrbit.x_mem hS_comp.isClosed hS_conv (k + 1)))
    (Real.toNNReal_pos.2 (hOrbit.schedule.pos k))

/-- Boundedness of the entire dual sequence `{z^k}_{k ≥ 0}` generated by the reduced S-FSPS
scheme. -/
theorem reduced_dual_isBounded {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hA_dom : ∀ u ∈ S, (TauCeti.subdifferential (innerₗ _) g (A u)).Nonempty)
    (hℓ_pos : 0 < ℓ)
    (hdist : ∀ u ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A u)) ≤ ℓ)
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z) :
    Bornology.IsBounded (Set.range z) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max ‖z 0‖ ℓ, ?_⟩
  rintro _ ⟨k, rfl⟩
  cases k with
  | zero => exact le_max_left _ _
  | succ m =>
      exact (reduced_norm_z_succ_le hS_conv hS_comp hg_prop hg_conv hg_lsc
        hA_dom hℓ_pos hdist hOrbit m).trans (le_max_right _ _)

/-- Finite real lower bound `inf_{x ∈ S} (g(Ax) + h(x)) > -∞` on a nonempty compact set `S` when
`g` is lower semicontinuous, `A(S) ⊆ dom(∂g)`, and `h` is differentiable on an open neighborhood
of `S`. -/
theorem exists_lower_bound_composite_on_S {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h : ℝ}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (h_smooth : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
      (∀ x ∈ U, HasGradientAt h (gradient h x) x) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖gradient h x - gradient h y‖ ≤ L_h * ‖x - y‖))
    (hg_lsc : LowerSemicontinuous g)
    (hA_dom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty) :
    ∃ m_obj : ℝ, ∀ x ∈ S, m_obj ≤ (g (A x)).toReal + h x := by
  obtain ⟨U, -, hSU, hgrad, -⟩ := h_smooth
  have hlsc_on : LowerSemicontinuousOn (fun x ↦ (g (A x)).toReal + h x) S := by
    intro x hx c hc
    change c < (g (A x)).toReal + h x at hc
    set ε : ℝ := ((g (A x)).toReal + h x - c) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨hb_x, ht_x⟩ := ne_bot_and_ne_top_of_nonempty_subdifferential (hA_dom x hx)
    have hg_lt : (((g (A x)).toReal - ε : ℝ) : EReal) < g (A x) :=
      (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq (EReal.coe_toReal ht_x hb_x)
    have hg_ev_nhds : ∀ᶠ y in 𝓝 x, (((g (A x)).toReal - ε : ℝ) : EReal) < g (A y) :=
      (A.continuous.tendsto x).eventually
        ((hg_lsc.isOpen_preimage (((g (A x)).toReal - ε : ℝ) : EReal)).mem_nhds hg_lt)
    have hh_ev_nhds : ∀ᶠ y in 𝓝 x, h x - ε < h y :=
      (hgrad x (hSU hx)).continuousAt.eventually (lt_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds (hg_ev_nhds.and hh_ev_nhds), self_mem_nhdsWithin] with
      y ⟨hg_y, hh_y⟩ hyS
    obtain ⟨hb_y, ht_y⟩ := ne_bot_and_ne_top_of_nonempty_subdifferential (hA_dom y hyS)
    rw [← EReal.coe_toReal ht_y hb_y, EReal.coe_lt_coe_iff] at hg_y
    dsimp only [ε] at hg_y hh_y
    change c < (g (A y)).toReal + h y
    linarith
  obtain ⟨x_min, -, hmin⟩ := hlsc_on.exists_isMinOn hS_ne hS_comp
  exact ⟨(g (A x_min)).toReal + h x_min, fun x hx ↦ hmin hx⟩

end BoundednessAndLowerBound

/-! ### Potential descent, square-step summability, and vanishing `liminf` -/

section DescentAndAsymptotics

/-- Potential descent inequality `Ψ_{k+1} ≤ Ψ_k - c̃_k ‖x^{k+1} - x^k‖² + Ξ^{k+1}` for all `k ≥ 1`
along any reduced S-FSPS orbit. -/
theorem reduced_potential_descent {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (h_smooth : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
      (∀ u ∈ U, HasGradientAt h (gradient h u) u) ∧
      (∀ u ∈ U, ∀ v ∈ U, ‖gradient h u - gradient h v‖ ≤ L_h * ‖u - v‖))
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z) {k : ℕ} (hk : 1 ≤ k) :
    smoothedPotentialReal A g h (x (k + 1)) (z (k + 1)) (γ k) ≤
      smoothedPotentialReal A g h (x k) (z k) (γ (k - 1)) -
        sfspsTildeC A L_h χ γ k * ‖x (k + 1) - x k‖ ^ 2 + sfspsXi γ z k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hS_cl : IsClosed S := hS_comp.isClosed
  have hxk : x (m + 1) ∈ S := hOrbit.x_mem hS_cl hS_conv (m + 1)
  have hxk1 : x (m + 1 + 1) ∈ S := hOrbit.x_mem hS_cl hS_conv (m + 1 + 1)
  have hγm_pos : 0 < γ m := hOrbit.schedule.pos m
  have hγk_pos : 0 < γ (m + 1) := hOrbit.schedule.pos (m + 1)
  have hΨ_prev := hOrbit.smoothedPotentialReal_succ_eq hg_prop hg_conv hg_lsc m
  have hΨ_next := hOrbit.smoothedPotentialReal_succ_eq hg_prop hg_conv hg_lsc (m + 1)
  have hz_prev := hOrbit.z_succ_eq_gradient_moreauYosida hg_prop hg_conv hg_lsc m
  have hz_next := hOrbit.z_succ_eq_gradient_moreauYosida hg_prop hg_conv hg_lsc (m + 1)
  have hm_desc := moreau_comp_linear_descent A hg_prop hg_conv hg_lsc
    (Real.toNNReal_pos.2 hγm_pos) (x (m + 1)) (x (m + 1 + 1))
  rw [← hz_prev, Real.coe_toNNReal (γ m) hγm_pos.le] at hm_desc
  have hh_desc := h_descent_on_S hS_conv h_smooth hxk hxk1
  have hstep := reduced_inner_step_le hOrbit hS_cl hS_conv (m + 1)
  rw [inner_add_left] at hstep
  have hγ_cmp := toReal_moreauYosida_le_add_sq_norm_gradient hg_prop hg_conv hg_lsc
    (Real.toNNReal_pos.2 hγm_pos) (Real.toNNReal_pos.2 hγk_pos) (A (x (m + 1 + 1)))
  rw [← hz_next, Real.coe_toNNReal (γ m) hγm_pos.le,
    Real.coe_toNNReal (γ (m + 1)) hγk_pos.le] at hγ_cmp
  have hdiv_le : ‖A‖ ^ 2 / γ m ≤ ‖A‖ ^ 2 / γ (m + 1) :=
    div_le_div_of_nonneg_left (sq_nonneg ‖A‖) hγk_pos (hOrbit.schedule.antitone (Nat.le_succ m))
  have hquad_le : ((L_h + ‖A‖ ^ 2 / γ m) / 2 - sfspsDelta A L_h χ γ (m + 1)) *
        ‖x (m + 1 + 1) - x (m + 1)‖ ^ 2 ≤
      -(sfspsTildeC A L_h χ γ (m + 1) * ‖x (m + 1 + 1) - x (m + 1)‖ ^ 2) := by
    have hcoeff : (L_h + ‖A‖ ^ 2 / γ m) / 2 - sfspsDelta A L_h χ γ (m + 1) ≤
        -sfspsTildeC A L_h χ γ (m + 1) := by
      rw [sfspsDelta_def, sfspsTildeC_def]
      have : 0 ≤ L_h + ‖A‖ ^ 2 / γ (m + 1) := by have := hOrbit.L_h_pos; positivity
      nlinarith [hOrbit.one_lt_chi]
    linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖x (m + 1 + 1) - x (m + 1)‖)]
  have hxi_eq : ((γ m - γ (m + 1)) / 2) * ‖z (m + 1 + 1)‖ ^ 2 = sfspsXi γ z (m + 1) := by simp
  linarith

private theorem sum_reduced_sfspsXi_le {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hA_dom : ∀ u ∈ S, (TauCeti.subdifferential (innerₗ _) g (A u)).Nonempty)
    (hℓ_pos : 0 < ℓ)
    (hdist : ∀ u ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A u)) ≤ ℓ)
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z) (N : ℕ) :
    ∑ j ∈ Finset.range N, sfspsXi γ z (j + 1) ≤ (ℓ ^ 2 / 2) * γ 0 := by
  have hterm : ∀ j ∈ Finset.range N,
      sfspsXi γ z (j + 1) ≤ (ℓ ^ 2 / 2) * (γ j - γ (j + 1)) := fun j _ ↦ by
    rw [sfspsXi_def, Nat.add_sub_cancel]
    have hγ_le : 0 ≤ γ j - γ (j + 1) := sub_nonneg.2 (hOrbit.schedule.antitone (Nat.le_succ j))
    have hnz := pow_le_pow_left₀ (norm_nonneg _)
      (reduced_norm_z_succ_le hS_conv hS_comp hg_prop hg_conv hg_lsc
        hA_dom hℓ_pos hdist hOrbit (j + 1)) 2
    nlinarith
  calc ∑ j ∈ Finset.range N, sfspsXi γ z (j + 1)
      ≤ ∑ j ∈ Finset.range N, (ℓ ^ 2 / 2) * (γ j - γ (j + 1)) := Finset.sum_le_sum hterm
    _ = (ℓ ^ 2 / 2) * (γ 0 - γ N) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' γ N]
    _ ≤ (ℓ ^ 2 / 2) * γ 0 := by
        have : 0 ≤ ℓ ^ 2 / 2 := by positivity
        nlinarith [(hOrbit.schedule.pos N).le]

/-- Square-step summability `∑_{k=0}^∞ δ_k ‖x^{k+1} - x^k‖² < +∞` along any reduced S-FSPS
orbit. -/
theorem reduced_summable_delta_step_sq {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (h_smooth : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
      (∀ u ∈ U, HasGradientAt h (gradient h u) u) ∧
      (∀ u ∈ U, ∀ v ∈ U, ‖gradient h u - gradient h v‖ ≤ L_h * ‖u - v‖))
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hA_dom : ∀ u ∈ S, (TauCeti.subdifferential (innerₗ _) g (A u)).Nonempty)
    (hℓ_pos : 0 < ℓ)
    (hdist : ∀ u ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A u)) ≤ ℓ)
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z) :
    Summable (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖ ^ 2) := by
  obtain ⟨m_obj, hm_obj⟩ := exists_lower_bound_composite_on_S hS_ne hS_comp h_smooth hg_lsc hA_dom
  let Ψ : ℕ → ℝ := fun m ↦ smoothedPotentialReal A g h (x (m + 1)) (z (m + 1)) (γ m)
  have hΨ_lb : ∀ m, m_obj - γ 0 * ℓ ^ 2 / 2 ≤ Ψ m := fun m ↦ by
    have hxm : x (m + 1) ∈ S := hOrbit.x_mem hS_comp.isClosed hS_conv (m + 1)
    have hγm : 0 < γ m := hOrbit.schedule.pos m
    have hgap := (toReal_sub_toReal_moreauYosida_bounds hg_prop hg_conv hg_lsc hℓ_pos hA_dom hdist
      (mem_image_of_mem A hxm) (Real.toNNReal_pos.2 hγm)).2
    rw [Real.coe_toNNReal (γ m) hγm.le] at hgap
    have hΨ_eq := hOrbit.smoothedPotentialReal_succ_eq hg_prop hg_conv hg_lsc m
    have hγ_le : γ m * ℓ ^ 2 / 2 ≤ γ 0 * ℓ ^ 2 / 2 := by
      have := hOrbit.schedule.le_zero m
      gcongr
    dsimp only [Ψ]
    linarith [hm_obj (x (m + 1)) hxm]
  let term : ℕ → ℝ := fun j ↦ sfspsTildeC A L_h χ γ (j + 1) * ‖x (j + 2) - x (j + 1)‖ ^ 2
  have hχ_pos : 0 < χ - 1 := sub_pos.2 hOrbit.one_lt_chi
  have hterm_nn : ∀ j, 0 ≤ term j := fun j ↦ by
    dsimp only [term]
    rw [sfspsTildeC_def]
    have := hOrbit.L_h_pos
    have := hOrbit.schedule.pos (j + 1)
    positivity
  set B : ℝ := Ψ 0 - (m_obj - γ 0 * ℓ ^ 2 / 2) + (ℓ ^ 2 / 2) * γ 0
  have hterm_sum_le : ∀ N, ∑ j ∈ Finset.range N, term j ≤ B := fun N ↦ by
    have hstep_j : ∀ j ∈ Finset.range N,
        term j ≤ (Ψ j - Ψ (j + 1)) + sfspsXi γ z (j + 1) := fun j _ ↦ by
      have hdesc := reduced_potential_descent hS_conv hS_comp h_smooth hg_prop hg_conv hg_lsc
        hOrbit (Nat.succ_le_succ (Nat.zero_le j))
      dsimp only [term, Ψ]
      simp only [Nat.succ_sub_one] at hdesc
      linarith
    have hsum1 := Finset.sum_le_sum hstep_j
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' Ψ N] at hsum1
    dsimp only [B]
    linarith [hΨ_lb N, sum_reduced_sfspsXi_le hS_conv hS_comp hg_prop hg_conv hg_lsc
      hA_dom hℓ_pos hdist hOrbit N]
  have hscale := (summable_of_sum_range_le hterm_nn hterm_sum_le).mul_left (2 * χ / (χ - 1))
  refine (summable_nat_add_iff 1).1 (hscale.congr fun j ↦ ?_)
  dsimp only [term]
  rw [sfspsTildeC_def, sfspsDelta_def, show j + 1 + 1 = j + 2 by omega]
  field_simp [hχ_pos.ne']

/-- Vanishing lower limit `liminf_{k → ∞} δ_k ‖x^{k+1} - x^k‖ = 0` (together with boundedness
and coboundedness of the filter image) along any reduced S-FSPS orbit. -/
theorem reduced_liminf_delta_step_eq_zero {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (h_smooth : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
      (∀ u ∈ U, HasGradientAt h (gradient h u) u) ∧
      (∀ u ∈ U, ∀ v ∈ U, ‖gradient h u - gradient h v‖ ≤ L_h * ‖u - v‖))
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hA_dom : ∀ u ∈ S, (TauCeti.subdifferential (innerₗ _) g (A u)).Nonempty)
    (hℓ_pos : 0 < ℓ)
    (hdist : ∀ u ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A u)) ≤ ℓ)
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) ∧
      Filter.liminf (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) atTop = 0 := by
  let a : ℕ → ℝ := fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (hOrbit.delta_pos k).le (norm_nonneg _)
  have hsum_sq := reduced_summable_delta_step_sq hS_ne hS_conv hS_comp h_smooth
    hg_prop hg_conv hg_lsc hA_dom hℓ_pos hdist hOrbit
  have hnot_inv := not_summable_one_div_sfspsDelta A hOrbit.L_h_pos hOrbit.one_lt_chi
    hOrbit.schedule
  have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, a k < ε := fun ε hε ↦ by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    simp only [not_lt] at hnot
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
    obtain ⟨k, hk_lt, hk_ge⟩ := ((hfreq c hc_pos).and_eventually hc).exists
    linarith
  refine ⟨⟨0, Filter.eventually_map.2 (Eventually.of_forall ha_nn)⟩,
    ⟨0, fun c hc ↦ hev_le_zero c (Filter.eventually_map.1 hc)⟩, ?_⟩
  rw [Filter.liminf_eq]
  exact IsGreatest.csSup_eq ⟨Eventually.of_forall ha_nn, fun c hc ↦ hev_le_zero c hc⟩

end DescentAndAsymptotics

/-! ### Subsequential convergence and exact composite stationarity -/

section SubsequentialStationarity

/-- Cluster-point stationarity along any vanishing-residual subsequence: if `k_seq` is strictly
increasing and `δ_{k_j} ‖x^{k_j+1} - x^{k_j}‖ → 0`, then `{x^{k_j}}` admits a cluster point and
for every cluster point `x_bar` there exists a further strictly increasing index map `ψ` (`k_seq
(ψ s) ≥ 1`) and dual limit `z_bar` such that `(x^{k_seq (ψ s)}, z^{k_seq (ψ s)}) → (x_bar, z_bar)`
and `(x_bar, z_bar)` is an exact lifted (hence primal) stationary point of the composite
problem. -/
theorem reduced_subseq_clusterPt_stationary {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (h_smooth : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
      (∀ u ∈ U, HasGradientAt h (gradient h u) u) ∧
      (∀ u ∈ U, ∀ v ∈ U, ‖gradient h u - gradient h v‖ ≤ L_h * ‖u - v‖))
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hA_dom : ∀ u ∈ S, (TauCeti.subdifferential (innerₗ _) g (A u)).Nonempty)
    (hℓ_pos : 0 < ℓ)
    (hdist : ∀ u ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A u)) ≤ ℓ)
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z)
    {k_seq : ℕ → ℕ} (hk_mono : StrictMono k_seq)
    (hk_step : Tendsto
      (fun j ↦ sfspsDelta A L_h χ γ (k_seq j) * ‖x (k_seq j + 1) - x (k_seq j)‖) atTop (𝓝 0)) :
    (∃ x_bar, MapClusterPt x_bar atTop (fun j ↦ x (k_seq j))) ∧
      ∀ x_bar, MapClusterPt x_bar atTop (fun j ↦ x (k_seq j)) →
        ∃ (ψ : ℕ → ℕ) (z_bar : EuclideanSpace ℝ (Fin s)),
          StrictMono ψ ∧
          (∀ s, 1 ≤ k_seq (ψ s)) ∧
          Tendsto (fun s ↦ x (k_seq (ψ s))) atTop (𝓝 x_bar) ∧
          Tendsto (fun s ↦ z (k_seq (ψ s))) atTop (𝓝 z_bar) ∧
          IsCompositeLiftedStationary S A g h x_bar z_bar ∧
          IsCompositeStationary S A g h x_bar := by
  have hS_cl : IsClosed S := hS_comp.isClosed
  have hx_bdd : Bornology.IsBounded (Set.range (fun j ↦ x (k_seq j))) :=
    hS_comp.isBounded.subset
      (by rintro _ ⟨j, rfl⟩; exact hOrbit.x_mem hS_cl hS_conv (k_seq j))
  obtain ⟨x₀, ψ₀, hψ₀_mono, hψ₀_tend⟩ := exists_strictMono_tendsto_of_bounded hx_bdd
  refine ⟨⟨x₀, mapClusterPt_of_strictMono_tendsto hψ₀_mono hψ₀_tend⟩, fun x_bar hx_cl ↦ ?_⟩
  obtain ⟨φ₀, hφ₀_mono, hφ₀_tend⟩ := exists_strictMono_tendsto_of_mapClusterPt hx_cl
  let φ : ℕ → ℕ := fun r ↦ φ₀ (r + 1)
  have hφ_mono : StrictMono φ := hφ₀_mono.comp (strictMono_id.add_const 1)
  let idx₁ : ℕ → ℕ := fun r ↦ k_seq (φ r)
  have hidx₁_ge : ∀ r, 1 ≤ idx₁ r := fun r ↦
    le_trans (Nat.succ_le_succ (Nat.zero_le r))
      (le_trans (hφ₀_mono.id_le (r + 1)) (hk_mono.id_le (φ r)))
  have hx_idx₁_tend : Tendsto (fun r ↦ x (idx₁ r)) atTop (𝓝 x_bar) :=
    hφ₀_tend.comp (tendsto_add_atTop_nat 1)
  have hz_all_bdd := reduced_dual_isBounded hS_conv hS_comp hg_prop hg_conv hg_lsc
    hA_dom hℓ_pos hdist hOrbit
  have hz_sub_bdd : Bornology.IsBounded (Set.range (fun r ↦ z (idx₁ r))) :=
    hz_all_bdd.subset (by rintro _ ⟨r, rfl⟩; exact mem_range_self (idx₁ r))
  obtain ⟨z_bar, ψ₁, hψ₁_mono, hz_tend⟩ := exists_strictMono_tendsto_of_bounded hz_sub_bdd
  let ψ : ℕ → ℕ := fun r ↦ φ (ψ₁ r)
  have hψ_mono : StrictMono ψ := hφ_mono.comp hψ₁_mono
  let idx : ℕ → ℕ := fun r ↦ k_seq (ψ r)
  have hidx_mono : StrictMono idx := hk_mono.comp hψ_mono
  have hidx_ge : ∀ r, 1 ≤ idx r := fun r ↦ hidx₁_ge (ψ₁ r)
  have hx_idx_tend : Tendsto (fun r ↦ x (idx r)) atTop (𝓝 x_bar) :=
    hx_idx₁_tend.comp hψ₁_mono.tendsto_atTop
  have hx_bar : x_bar ∈ S := hS_cl.mem_of_tendsto hx_idx_tend
    (Eventually.of_forall fun r ↦ hOrbit.x_mem hS_cl hS_conv (idx r))
  have hstep_idx : Tendsto
      (fun r ↦ sfspsDelta A L_h χ γ (idx r) * ‖x (idx r + 1) - x (idx r)‖) atTop (𝓝 0) :=
    hk_step.comp hψ_mono.tendsto_atTop
  have hχL_pos : 0 < χ * L_h := mul_pos (zero_lt_one.trans hOrbit.one_lt_chi) hOrbit.L_h_pos
  have hdiff_tend : Tendsto (fun r ↦ x (idx r + 1) - x (idx r)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : ∀ r, ‖x (idx r + 1) - x (idx r)‖ ≤
        (1 / (χ * L_h)) * (sfspsDelta A L_h χ γ (idx r) * ‖x (idx r + 1) - x (idx r)‖) :=
      fun r ↦ by
        rw [one_div_mul_eq_div, le_div_iff₀' hχL_pos]
        exact mul_le_mul_of_nonneg_right
          (mul_le_sfspsDelta A (L_h := L_h) (zero_lt_one.trans hOrbit.one_lt_chi)
            (hOrbit.schedule.pos (idx r))) (norm_nonneg _)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hub
      (by simpa only [mul_zero] using hstep_idx.const_mul (1 / (χ * L_h)))
  have hx_succ_tend : Tendsto (fun r ↦ x (idx r + 1)) atTop (𝓝 x_bar) := by
    simpa only [zero_add, sub_add_cancel] using hdiff_tend.add hx_idx_tend
  -- Primal optimality passage to the limit via closedness of `N_S`
  let ξ_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦
    -(gradient h (x (idx r)) + A.adjoint (z (idx r)) +
      sfspsDelta A L_h χ γ (idx r) • (x (idx r + 1) - x (idx r)))
  set ξ_bar : EuclideanSpace ℝ (Fin n) := -(gradient h x_bar + A.adjoint z_bar)
  have hδ_vec_zero : Tendsto
      (fun r ↦ sfspsDelta A L_h χ γ (idx r) • (x (idx r + 1) - x (idx r))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hstep_idx.congr fun r ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hOrbit.delta_pos (idx r)).le]
  have hgrad_h_tend : Tendsto (fun r ↦ gradient h (x (idx r))) atTop (𝓝 (gradient h x_bar)) := by
    obtain ⟨U, -, hSU, -, hlip⟩ := h_smooth
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hub : ∀ r, ‖gradient h (x (idx r)) - gradient h x_bar‖ ≤ L_h * ‖x (idx r) - x_bar‖ :=
      fun r ↦ hlip _ (hSU (hOrbit.x_mem hS_cl hS_conv (idx r))) x_bar (hSU hx_bar)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hub (by
      simpa only [mul_zero] using
        (tendsto_zero_iff_norm_tendsto_zero.1
          (tendsto_sub_nhds_zero_iff.2 hx_idx_tend)).const_mul L_h)
  have hξ_tend : Tendsto ξ_seq atTop (𝓝 ξ_bar) := by
    have hadj_tend : Tendsto (fun r ↦ A.adjoint (z (idx r))) atTop (𝓝 (A.adjoint z_bar)) :=
      (A.adjoint.continuous.tendsto z_bar).comp hz_tend
    simpa only [ξ_seq, ξ_bar, add_zero] using
      ((hgrad_h_tend.add hadj_tend).add hδ_vec_zero).neg
  have hξ_bar_mem : ξ_bar ∈ Optimization.normalCone S x_bar :=
    mem_normalCone_of_tendsto hS_cl hx_succ_tend hξ_tend
      (fun r ↦ hOrbit.normalCone_optimality hS_cl hS_conv (idx r))
  -- Dual optimality passage to the limit via closedness of `∂g^*` and Fenchel–Moreau duality
  have hmseq_mono : StrictMono (fun r ↦ idx r - 1) := fun a b hab ↦ by
    have := hidx_mono hab
    have := hidx_ge a
    have := hidx_ge b
    dsimp only
    omega
  have hγ_sub_tend : Tendsto (fun r ↦ γ (idx r - 1)) atTop (𝓝 0) :=
    hOrbit.schedule.tendsto_zero.comp hmseq_mono.tendsto_atTop
  let u_seq : ℕ → EuclideanSpace ℝ (Fin s) := fun r ↦ A (x (idx r)) - γ (idx r - 1) • z (idx r)
  have hu_sub_gstar : ∀ r, u_seq r ∈ TauCeti.subdifferential (innerₗ _)
      (TauCeti.fenchelConjugate (innerₗ _) g) (z (idx r)) := fun r ↦ by
    obtain ⟨mr, hmr⟩ := Nat.exists_eq_add_of_le' (hidx_ge r)
    dsimp only [u_seq]
    rw [hmr, Nat.add_sub_cancel]
    exact (hOrbit.dual_subdifferential_optimality hg_prop hg_conv hg_lsc mr).2
  have hu_tend : Tendsto u_seq atTop (𝓝 (A x_bar)) := by
    have hAx_tend : Tendsto (fun r ↦ A (x (idx r))) atTop (𝓝 (A x_bar)) :=
      (A.continuous.tendsto x_bar).comp hx_idx_tend
    have hsmul_tend : Tendsto (fun r ↦ γ (idx r - 1) • z (idx r)) atTop (𝓝 0) := by
      simpa only [zero_smul] using hγ_sub_tend.smul hz_tend
    simpa only [u_seq, sub_zero] using hAx_tend.sub hsmul_tend
  have hgstar_reg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hg_prop hg_conv hg_lsc
  have hAx_mem_gstar : A x_bar ∈ TauCeti.subdifferential (innerₗ _)
      (TauCeti.fenchelConjugate (innerₗ _) g) z_bar :=
    mem_subdifferential_of_tendsto hgstar_reg.1 hgstar_reg.2.2 hz_tend hu_tend hu_sub_gstar
  have hz_bar_mem : z_bar ∈ TauCeti.subdifferential (innerₗ _) g (A x_bar) :=
    (mem_subdifferential_fenchelConjugate_innerₗ_iff hg_prop hg_conv hg_lsc).1 hAx_mem_gstar
  have hlifted : IsCompositeLiftedStationary S A g h x_bar z_bar :=
    isCompositeLiftedStationary_iff.2 ⟨hx_bar, hz_bar_mem, ξ_bar, hξ_bar_mem, by
      dsimp only [ξ_bar]
      abel⟩
  exact ⟨ψ, z_bar, hψ_mono, hidx_ge, hx_idx_tend, hz_tend, hlifted, hlifted.toStationary⟩

/-- **Subsequential convergence of the reduced S-FSPS scheme for nonconvex composite
optimization**: if `S` is nonempty, convex, and compact, `h` has an `L_h`-Lipschitz gradient on an
open neighborhood of `S` (`L_h > 0`), `g` is proper, convex, and lower semicontinuous, and
`A(S) ⊆ dom(∂g)` with `dist(0, ∂g(Ax)) ≤ ℓ` on `S` (`ℓ > 0`), then every sequence `{(x^k, z^k)}`
generated by the reduced variable-smoothing full-splitting iteration satisfies
`liminf_{k → ∞} δ_k ‖x^{k+1} - x^k‖ = 0` and admits a strictly increasing subsequence `{k_j}`
(`k_j ≥ 1`) along which `δ_{k_j} ‖x^{k_j+1} - x^{k_j}‖ → 0`, `x^{k_j} → x_bar ∈ S`, and
`z^{k_j} → z_bar` such that `(x_bar, z_bar)` satisfies exact lifted stationarity
(`z_bar ∈ ∂g(A x_bar)` and `0 ∈ ∇h(x_bar) + A^* z_bar + N_S(x_bar)`) and `x_bar` is an exact
stationary point (`0 ∈ ∇h(x_bar) + A^* ∂g(A x_bar) + N_S(x_bar)`). -/
theorem reduced_sfsps_subsequential_convergence {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (h_smooth : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
      (∀ x ∈ U, HasGradientAt h (gradient h x) x) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖gradient h x - gradient h y‖ ≤ L_h * ‖x - y‖))
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hA_dom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty)
    (hℓ_pos : 0 < ℓ)
    (hdist : ∀ x ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A x)) ≤ ℓ)
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) ∧
      Filter.liminf (fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖) atTop = 0 ∧
      ∃ (k_seq : ℕ → ℕ) (x_bar : EuclideanSpace ℝ (Fin n))
        (z_bar : EuclideanSpace ℝ (Fin s)),
        StrictMono k_seq ∧
        (∀ j, 1 ≤ k_seq j) ∧
        x_bar ∈ S ∧
        Tendsto (fun j ↦ sfspsDelta A L_h χ γ (k_seq j) * ‖x (k_seq j + 1) - x (k_seq j)‖)
          atTop (𝓝 0) ∧
        Tendsto (fun j ↦ x (k_seq j)) atTop (𝓝 x_bar) ∧
        Tendsto (fun j ↦ z (k_seq j)) atTop (𝓝 z_bar) ∧
        IsCompositeLiftedStationary S A g h x_bar z_bar ∧
        IsCompositeStationary S A g h x_bar := by
  obtain ⟨hbdd_u, hcobdd_u, hliminf⟩ := reduced_liminf_delta_step_eq_zero hS_ne hS_conv hS_comp
    h_smooth hg_prop hg_conv hg_lsc hA_dom hℓ_pos hdist hOrbit
  let a : ℕ → ℝ := fun k ↦ sfspsDelta A L_h χ γ k * ‖x (k + 1) - x k‖
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (hOrbit.delta_pos k).le (norm_nonneg _)
  have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, a k < ε := fun ε hε ↦ by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    simp only [not_lt] at hnot
    have hle : ε ≤ Filter.liminf a atTop :=
      le_liminf_of_le hcobdd_u (by filter_upwards [hnot] with k hk; exact hk)
    linarith
  obtain ⟨k₀, hk₀_mono, hk₀_lt⟩ := exists_strictMono_lt_of_frequently hfreq
  have hk₀_step : Tendsto (fun j ↦ a (k₀ j)) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ ha_nn (k₀ j)) (fun j ↦ (hk₀_lt j).le) tendsto_inv_nat_add_one
  obtain ⟨⟨x_bar, hx_cl⟩, hcl_stat⟩ := reduced_subseq_clusterPt_stationary hS_conv hS_comp
    h_smooth hg_prop hg_conv hg_lsc hA_dom hℓ_pos hdist hOrbit hk₀_mono hk₀_step
  obtain ⟨ψ, z_bar, hψ_mono, hge1, hx_tend, hz_tend, hlifted, hstat⟩ := hcl_stat x_bar hx_cl
  exact ⟨hbdd_u, hcobdd_u, hliminf, k₀ ∘ ψ, x_bar, z_bar, hk₀_mono.comp hψ_mono, hge1,
    (isCompositeLiftedStationary_iff.1 hlifted).1, hk₀_step.comp hψ_mono.tendsto_atTop,
    hx_tend, hz_tend, hlifted, hstat⟩

end SubsequentialStationarity

/-! ### Counterexample consequences for nonconvex composite optimization -/

section CompositeCounterexampleConsequences

private theorem compositeStationary_iff_lifted_on_basicSet
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} {x_bar : EuclideanSpace ℝ (Fin 3)} :
    IsCompositeStationary basicSet basicOpA l1Norm2 h x_bar ↔
      IsCompositeLiftedStationary basicSet basicOpA l1Norm2 h x_bar (WithLp.toLp 2 ![1, 0]) := by
  refine ⟨fun hstat ↦ ?_, IsCompositeLiftedStationary.toStationary⟩
  obtain ⟨hx_mem, v_g, hvg, ξ, hξ, heq⟩ := isCompositeStationary_iff.1 hstat
  rw [basicOpA_eq_on_basicSet hx_mem] at hvg
  obtain ⟨hvg0, -⟩ := mem_subdifferential_l1Norm2_one_zero_iff.1 hvg
  refine isCompositeLiftedStationary_iff.2 ⟨hx_mem, ?_, ξ, hξ, ?_⟩
  · rw [basicOpA_eq_on_basicSet hx_mem, mem_subdifferential_l1Norm2_one_zero_iff]
    exact ⟨rfl, by simp⟩
  · have hadj : basicOpA.adjoint (WithLp.toLp 2 ![1, 0]) = basicOpA.adjoint v_g := by
      rw [basicOpA_adjoint_apply, basicOpA_adjoint_apply, hvg0]
      simp
    rwa [hadj]

/-- **Consequences of the spiral counterexample for the reduced composite scheme**: applying the
reduced variable-smoothing full-splitting iteration to the concrete composite instance
`(basicSet, basicOpA, l1Norm2, h)` (where `h` has `1`-Lipschitz gradient on an open neighborhood
of `basicSet`) from the basic counterexample with `χ = 2`,
`γ_k = 1 / (k + K₀)` (`∑_k γ_k² < ∞`), `δ_k = 2 * (k + K₀ + 1)`, and initial state
`x^0 = (1, p^0)` and `z^0 = (1, 0)`, there exists a unique reduced orbit `(x, z)` starting at
`(x^0, z^0)`, and every reduced orbit with this initialization satisfies:
1. the cluster set of `{x^k}` equals `{1} × S¹`, and every cluster point `x_bar` satisfies both
   `IsCompositeLiftedStationary basicSet basicOpA l1Norm2 h x_bar (1, 0)` and
   `IsCompositeStationary basicSet basicOpA l1Norm2 h x_bar`;
2. the trajectory has infinite length (`∑_{k=0}^∞ ‖x^{k+1} - x^k‖ = +∞`), `{x^k}` does not
   converge, and `z^k ≠ 0` for all `k`. -/
theorem composite_counterexample_consequences :
    ∃ (η : ℝ) (K₀ : ℕ) (h : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < η ∧ η ≤ 1 / 2 ∧ HasValidK0 η K₀ ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ basicSet ⊆ U ∧
        (∀ u ∈ U, HasGradientAt h (gradient h u) u) ∧
        (∀ u ∈ U, ∀ v ∈ U, ‖gradient h u - gradient h v‖ ≤ 1 * ‖u - v‖)) ∧
      (∀ k, gammaSeq K₀ k = 1 / ((k : ℝ) + K₀)) ∧
      (∀ k, sfspsDelta basicOpA 1 2 (gammaSeq K₀) k = 2 * ((k : ℝ) + K₀ + 1)) ∧
      Summable (fun k ↦ (gammaSeq K₀ k) ^ 2) ∧
      (∃ (x₀ : ℕ → EuclideanSpace ℝ (Fin 3)) (z₀ : ℕ → EuclideanSpace ℝ (Fin 2)),
        IsReducedSFSPSOrbit basicSet basicOpA l1Norm2 h 1 2 (gammaSeq K₀) x₀ z₀ ∧
        x₀ 0 = lift3 1 (spiralPt η K₀ 0) ∧
        z₀ 0 = WithLp.toLp 2 ![1, 0]) ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin 3)) (z : ℕ → EuclideanSpace ℝ (Fin 2)),
        IsReducedSFSPSOrbit basicSet basicOpA l1Norm2 h 1 2 (gammaSeq K₀) x z →
        x 0 = lift3 1 (spiralPt η K₀ 0) →
        z 0 = WithLp.toLp 2 ![1, 0] →
        (∀ k, x k = lift3 1 (spiralPt η K₀ k)) ∧
        (∀ k, z k = WithLp.toLp 2 ![1, 0]) ∧
        (∀ k, z k ≠ 0) ∧
        {x_bar | MapClusterPt x_bar atTop x} = liftedUnitCircle ∧
        (∀ x_bar ∈ {x_bar | MapClusterPt x_bar atTop x},
          IsCompositeLiftedStationary basicSet basicOpA l1Norm2 h x_bar (WithLp.toLp 2 ![1, 0]) ∧
          IsCompositeStationary basicSet basicOpA l1Norm2 h x_bar) ∧
        ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖) atTop atTop ∧
        ¬ ∃ x_lim, Tendsto x atTop (𝓝 x_lim) := by
  obtain ⟨η, K₀, h, x₀, y₀, z₀, θ₀, hη₀, hη₁, hK, hx₀_eq, hz₀_eq, hz₀_ne, hStanding, hOrbit,
    hclust, hnsum, hsum_top, hdiv, hstat_frac, hγ2⟩ := exists_basic_counterexample_instance
  have hRed₀ : IsReducedSFSPSOrbit basicSet basicOpA l1Norm2 h 1 2 (gammaSeq K₀) x₀ z₀ := by
    rw [basicFuncF_eq] at hOrbit
    exact hOrbit.toReduced_of_const_one
  refine ⟨η, K₀, h, hη₀, hη₁, hK, hStanding.h_smooth_nbhd, gammaSeq_def K₀,
    fun k ↦ (sfspsDelta_basicOpA K₀ k).trans (deltaSeq_def K₀ k),
    hγ2, ⟨x₀, z₀, hRed₀, hx₀_eq 0, hz₀_eq 0⟩, fun x z hRed hx0 hz0 ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ :=
    hRed.unique hRed₀ (hx0.trans (hx₀_eq 0).symm) (hz0.trans (hz₀_eq 0).symm)
  refine ⟨hx₀_eq, hz₀_eq, hz₀_ne, hclust, fun x_bar hx_bar ↦ ?_, hnsum, hsum_top, hdiv⟩
  have hfl := hstat_frac x_bar hx_bar
  rw [basicFuncF_eq, isLimitingLiftedStationary_const_one_iff] at hfl
  exact ⟨compositeStationary_iff_lifted_on_basicSet.1 hfl, hfl⟩

/-- **Standalone whole-sequence counterexample for reduced nonconvex composite optimization**:
there exist a nonempty convex compact set `S ⊆ ℝ³`, a rank-one continuous linear operator
`A : ℝ³ →L[ℝ] ℝ²` with `‖A‖ = 1`, a proper convex lower semicontinuous function `g : ℝ² → EReal`
with `A(S) ⊆ dom(∂g)` and `dist(0, ∂g(Ax)) ≤ 1` on `S`, a smooth function `h : ℝ³ → ℝ` with
`1`-Lipschitz gradient, a square-summable S-FSPS smoothing schedule `γ`, and a reduced S-FSPS
orbit `(x, z)` with `L_h = 1` and `χ = 2` such that `z^k ≠ 0` for all `k`, the cluster set of
`{x^k}` equals `{1} × S¹` (every point of which is an exact composite stationary point), and
`∑_{k=0}^∞ ‖x^{k+1} - x^k‖ = +∞` so `{x^k}` fails to converge. -/
theorem composite_whole_sequence_counterexample :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 3)))
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (γ : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (z : ℕ → EuclideanSpace ℝ (Fin 2)),
      S.Nonempty ∧ Convex ℝ S ∧ IsCompact S ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ S ⊆ U ∧
        (∀ u ∈ U, HasGradientAt h (gradient h u) u) ∧
        (∀ u ∈ U, ∀ v ∈ U, ‖gradient h u - gradient h v‖ ≤ 1 * ‖u - v‖)) ∧
      VariationalAnalysis.IsProperPotential g ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | g q.1 ≤ q.2} ∧
      LowerSemicontinuous g ∧
      (∀ u ∈ S, (TauCeti.subdifferential (innerₗ _) g (A u)).Nonempty) ∧
      (∀ u ∈ S,
        Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
          (TauCeti.subdifferential (innerₗ _) g (A u)) ≤ 1) ∧
      Module.finrank ℝ (LinearMap.range A.toLinearMap) = 1 ∧
      ‖A‖ = 1 ∧
      IsReducedSFSPSOrbit S A g h 1 2 γ x z ∧
      (∀ k, z k ≠ 0) ∧
      {x_bar | MapClusterPt x_bar atTop x} = liftedUnitCircle ∧
      (∀ x_bar ∈ {x_bar | MapClusterPt x_bar atTop x},
        IsCompositeStationary S A g h x_bar) ∧
      ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖) atTop atTop ∧
      (¬ ∃ x_lim, Tendsto x atTop (𝓝 x_lim)) ∧
      Summable (fun k ↦ (γ k) ^ 2) := by
  obtain ⟨_, K₀, h, x, y, z, θ, _, _, _, _, _, hz_ne, hStanding, hOrbit, hclust, hnsum,
    hsum_top, hdiv, hstat_frac, hγ2⟩ := exists_basic_counterexample_instance
  have hRed : IsReducedSFSPSOrbit basicSet basicOpA l1Norm2 h 1 2 (gammaSeq K₀) x z := by
    rw [basicFuncF_eq] at hOrbit
    exact hOrbit.toReduced_of_const_one
  refine ⟨basicSet, basicOpA, l1Norm2, h, gammaSeq K₀, x, z,
    hStanding.S_nonempty, hStanding.S_convex, hStanding.S_compact, hStanding.h_smooth_nbhd,
    hStanding.g_proper, hStanding.g_convex, hStanding.g_lsc,
    hStanding.A_image_subset_dom_subdiff, hStanding.dist_subdiff_le,
    finrank_range_basicOpA, norm_basicOpA, hRed, hz_ne, hclust, fun x_bar hx_bar ↦ ?_,
    hnsum, hsum_top, hdiv, hγ2⟩
  have hfl := hstat_frac x_bar hx_bar
  rwa [basicFuncF_eq, isLimitingLiftedStationary_const_one_iff] at hfl

end CompositeCounterexampleConsequences

end Papers.arxiv_2608_20859

end
