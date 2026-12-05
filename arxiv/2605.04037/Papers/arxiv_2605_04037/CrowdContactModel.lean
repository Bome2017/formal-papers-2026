module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Virginie Ehrlacher,
   "Model order reduction for parametrized variational inequalities: application to crowd
   motion", arXiv:2605.04037, https://arxiv.org/abs/2605.04037. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Infsep

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# High-Fidelity Discrete Contact Crowd Motion Model and Uzawa Convergence

This module formalizes Section 2 (`\label{sec:HF}` and `\label{sec:FOM}`) of `arXiv:2605.04037`:

1. **Rigid-disk crowd geometry and configuration feasibility**: two-dimensional agent positions in
   `Plane2 := EuclideanSpace ℝ (Fin 2)`, pairwise agent-agent signed distances
   $D_{ij}(\mathbf{q}) = |q_i - q_j| - 2 r^{\mathrm{a}}$, agent-obstacle distances
   $D_{ik}(\mathbf{q}) = \mathrm{dist}(q_i, \Omega_k)$, unified contact index `ContactIdx` with
   cardinality $N^{\mathrm{cont}} = \frac{N^{\mathrm{a}}(N^{\mathrm{a}}-1)}{2} +
   N^{\mathrm{a}} N^{\mathrm{obst}}$, feasible configuration set $\mathcal{Q}$, and
   continuous-time feasible velocity cone
   $\mathcal{C}_{\mathbf{q}}$.
2. **Time-discretized discrete contact problem (DCP)**: discretized polyhedral velocity set
   $\mathcal{C}_{\mathbf{q}}^h$, contact operator
   $\mathbf{B}_{\mathbf{q}} = -h \mathbf{G}(\mathbf{q})$, explicit Euler position update,
   least-squares velocity projection,
   variational inequality characterization, and Karush-Kuhn-Tucker saddle-point equivalence.
3. **Uzawa / Fixed-Step Projected Gradient Descent convergence**: the iterative Uzawa scheme,
equivalence with dual projected gradient descent, firm
   nonexpansiveness of the positive-part operator $\mathrm{P}_+$, Fejér monotonicity, and full
   primal-dual sequence convergence under $0 < \rho < 2 / \|\mathbf{B}_{\mathbf{q}}\|_2^2$.

## Main declarations

* `Papers.arxiv_2605_04037.ContactIdx`, `Papers.arxiv_2605_04037.card_contactIdx`,
  `Papers.arxiv_2605_04037.CrowdGeometry`, `Papers.arxiv_2605_04037.feasibleConfigSet`,
  `Papers.arxiv_2605_04037.velocityCone`.
* `Papers.arxiv_2605_04037.discrVelocitySet`, `Papers.arxiv_2605_04037.contactMatrix`,
  `Papers.arxiv_2605_04037.IsDCPPrimalSol`, `Papers.arxiv_2605_04037.IsDCPKKTSol`,
  `Papers.arxiv_2605_04037.isDCPPrimalSol_iff_exists_isDCPKKTSol`,
  `Papers.arxiv_2605_04037.existsUnique_isDCPPrimalSol`.
* `Papers.arxiv_2605_04037.posPartVec`, `Papers.arxiv_2605_04037.uzawaDualSeq`,
  `Papers.arxiv_2605_04037.uzawaPrimalSeq`, `Papers.arxiv_2605_04037.matrixSpectralNorm`,
  `Papers.arxiv_2605_04037.uzawa_converges_of_step_lt`.

## Source correspondence

* `paper.tex`, lines 169-301.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2605_04037

/-! ### Rigid-disk crowd geometry, contact distances, and continuous-time cones -/

/-- Two-dimensional Euclidean plane $\mathbb{R}^2$ carrying agent and obstacle positions. -/
abbrev Plane2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Combined index of activeable pairwise agent-agent contacts ($1 \le i < j \le N^{\mathrm{a}}$)
and agent-obstacle contacts ($1 \le i \le N^{\mathrm{a}}$, $1 \le k \le N^{\mathrm{obst}}$). -/
abbrev ContactIdx (nAgents nObst : ℕ) : Type :=
  {p : Fin nAgents × Fin nAgents // p.1 < p.2} ⊕ (Fin nAgents × Fin nObst)

private lemma card_strictUpperPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  have hswap : Fintype.card {p : Fin n × Fin n // p.1 < p.2} =
      Fintype.card {p : Fin n × Fin n // p.2 < p.1} :=
    Fintype.card_congr
      { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
        invFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
        left_inv := fun p ↦ by ext <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
  have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
    refine Eq.trans ?_ (Fintype.card_fin n)
    exact Fintype.card_congr
      { toFun := fun p ↦ p.1.1
        invFun := fun i ↦ ⟨(i, i), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by cases hab; rfl
        right_inv := fun _ ↦ rfl }
  have hpart : Fintype.card (Fin n × Fin n) =
      Fintype.card ({p : Fin n × Fin n // p.1 < p.2} ⊕
        ({p : Fin n × Fin n // p.1 = p.2} ⊕ {p : Fin n × Fin n // p.2 < p.1})) := by
    refine Fintype.card_congr
      { toFun := fun p ↦
          if hlt : p.1 < p.2 then Sum.inl ⟨p, hlt⟩
          else if heq : p.1 = p.2 then Sum.inr (Sum.inl ⟨p, heq⟩)
          else Sum.inr (Sum.inr ⟨p, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)⟩)
        invFun := fun s ↦ match s with
          | Sum.inl p => p.1
          | Sum.inr (Sum.inl p) => p.1
          | Sum.inr (Sum.inr p) => p.1
        left_inv := fun p ↦ by
          by_cases h1 : p.1 < p.2
          · simp [h1]
          · by_cases h2 : p.1 = p.2 <;> simp [h1, h2]
        right_inv := fun s ↦ by
          rcases s with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
          · simp [hp]
          · simp [hp]
          · have hnot : ¬ p.1 < p.2 := not_lt_of_gt hp
            have hne : p.1 ≠ p.2 := ne_of_gt hp
            simp [hnot, hne] }
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_sum, hdiag, ← hswap]
    at hpart
  have hmul : n * (n - 1) = 2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel] at hpart ⊢
      nlinarith
  omega

/-- The total number of potential contact constraints equals
$N^{\mathrm{cont}} = \frac{N^{\mathrm{a}}(N^{\mathrm{a}} - 1)}{2} +
N^{\mathrm{a}} N^{\mathrm{obst}}$. -/
theorem card_contactIdx (nAgents nObst : ℕ) :
    Fintype.card (ContactIdx nAgents nObst) =
      nAgents * (nAgents - 1) / 2 + nAgents * nObst := by
  rw [Fintype.card_sum, card_strictUpperPairs, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- For $N^{\mathrm{a}} = 20$ agents and $N^{\mathrm{obst}} = 2$ obstacles, the exact total number
of potential contact constraints is $N^{\mathrm{cont}} = \frac{20 \cdot 19}{2} + 20 \cdot 2 =
230$. -/
theorem card_contactIdx_twenty_two : Fintype.card (ContactIdx 20 2) = 230 :=
  card_contactIdx 20 2

/-- Geometric data for a rigid-disk crowd motion system with `nAgents` agents of radius
`agentRadius` and `nObst` obstacles in $\mathbb{R}^2$. -/
structure CrowdGeometry (nAgents nObst : ℕ) where
  /-- Common radius $r^{\mathrm{a}}$ of each rigid disk agent. -/
  agentRadius : ℝ
  /-- Subdomains $\Omega_k \subset \mathbb{R}^2$ representing the room obstacles. -/
  obstacle : Fin nObst → Set Plane2

/-- Signed separation distance $D_{ij}(\mathbf{q}) = \|q_i - q_j\| - 2 r^{\mathrm{a}}$ between
two rigid-disk agents centered at $q_i$ and $q_j$. -/
noncomputable def agentPairDist {nAgents : ℕ} (r : ℝ) (q : Fin nAgents → Plane2)
    (i j : Fin nAgents) : ℝ :=
  ‖q i - q j‖ - 2 * r

@[simp]
lemma agentPairDist_apply {nAgents : ℕ} (r : ℝ) (q : Fin nAgents → Plane2)
    (i j : Fin nAgents) :
    agentPairDist r q i j = ‖q i - q j‖ - 2 * r := by rfl

/-- Euclidean distance $D_{ik}(\mathbf{q}) = \mathrm{dist}(q_i, \Omega_k)$ from agent $i$ to
obstacle $\Omega_k$. -/
noncomputable def agentObstacleDist (Ω : Set Plane2) (qi : Plane2) : ℝ :=
  Metric.infDist qi Ω

@[simp]
lemma agentObstacleDist_apply (Ω : Set Plane2) (qi : Plane2) :
    agentObstacleDist Ω qi = Metric.infDist qi Ω := by rfl

/-- Full contact distance vector $\mathbf{D}(\mathbf{q}) \in \mathbb{R}^{N^{\mathrm{cont}}}$
concatenating pairwise agent distances and agent-obstacle distances. -/
noncomputable def contactDistVec {nAgents nObst : ℕ} (geom : CrowdGeometry nAgents nObst)
    (q : Fin nAgents → Plane2) : ContactIdx nAgents nObst → ℝ
  | Sum.inl p => agentPairDist geom.agentRadius q p.1.1 p.1.2
  | Sum.inr ik => agentObstacleDist (geom.obstacle ik.2) (q ik.1)

@[simp]
lemma contactDistVec_inl {nAgents nObst : ℕ} (geom : CrowdGeometry nAgents nObst)
    (q : Fin nAgents → Plane2) (p : {p : Fin nAgents × Fin nAgents // p.1 < p.2}) :
    contactDistVec geom q (Sum.inl p) = agentPairDist geom.agentRadius q p.1.1 p.1.2 := by rfl

@[simp]
lemma contactDistVec_inr {nAgents nObst : ℕ} (geom : CrowdGeometry nAgents nObst)
    (q : Fin nAgents → Plane2) (ik : Fin nAgents × Fin nObst) :
    contactDistVec geom q (Sum.inr ik) = agentObstacleDist (geom.obstacle ik.2) (q ik.1) := by rfl

/-- The set $\mathcal{Q} = \{\mathbf{q} \mid \forall \ell,\; D_\ell(\mathbf{q}) \ge 0\}$ of
collision-free crowd configurations. -/
def feasibleConfigSet {nAgents nObst : ℕ} (geom : CrowdGeometry nAgents nObst) :
    Set (Fin nAgents → Plane2) :=
  {q | ∀ ℓ : ContactIdx nAgents nObst, 0 ≤ contactDistVec geom q ℓ}

@[simp]
lemma mem_feasibleConfigSet_iff {nAgents nObst : ℕ} (geom : CrowdGeometry nAgents nObst)
    (q : Fin nAgents → Plane2) :
    q ∈ feasibleConfigSet geom ↔ ∀ ℓ, 0 ≤ contactDistVec geom q ℓ := by rfl

/-- Non-negativity of $D_{ij}(\mathbf{q})$ for $r^{\mathrm{a}} > 0$ is equivalent to disjointness
of the open agent disks $B(q_i, r^{\mathrm{a}})$ and $B(q_j, r^{\mathrm{a}})$. -/
theorem agentPairDist_nonneg_iff_disjoint_ball {nAgents : ℕ} {r : ℝ} (hr : 0 < r)
    (q : Fin nAgents → Plane2) (i j : Fin nAgents) :
    0 ≤ agentPairDist r q i j ↔ Disjoint (Metric.ball (q i) r) (Metric.ball (q j) r) := by
  simp only [agentPairDist_apply, sub_nonneg]
  constructor
  · intro hdist
    rw [Set.disjoint_left]
    intro x hxi hxj
    rw [Metric.mem_ball, dist_eq_norm] at hxi hxj
    have htri : ‖q i - q j‖ ≤ ‖q i - x‖ + ‖x - q j‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (q i - x) (x - q j)
    rw [norm_sub_rev (q i) x] at htri
    linarith
  · intro hdisj
    by_contra hlt
    push Not at hlt
    by_cases hzero : q i = q j
    · rw [hzero] at hdisj
      have hmem : q j ∈ Metric.ball (q j) r := Metric.mem_ball_self hr
      exact Set.disjoint_left.mp hdisj hmem hmem
    · let m : Plane2 := ((1 / 2 : ℝ) • q i) + ((1 / 2 : ℝ) • q j)
      have hmi : m - q i = (1 / 2 : ℝ) • (q j - q i) := by
        ext k; simp [m]; ring
      have hmj : m - q j = (1 / 2 : ℝ) • (q i - q j) := by
        ext k; simp [m]; ring
      have hni : m ∈ Metric.ball (q i) r := by
        rw [Metric.mem_ball, dist_eq_norm, hmi, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_sub_rev]
        linarith
      have hnj : m ∈ Metric.ball (q j) r := by
        rw [Metric.mem_ball, dist_eq_norm, hmj, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      exact Set.disjoint_left.mp hdisj hni hnj

/-- The feasible configuration set $\mathcal{Q}$ is closed in $(\mathbb{R}^2)^{N^{\mathrm{a}}}$. -/
theorem isClosed_feasibleConfigSet {nAgents nObst : ℕ}
    (geom : CrowdGeometry nAgents nObst) :
    IsClosed (feasibleConfigSet geom) := by
  have heq : feasibleConfigSet geom =
      ⋂ ℓ : ContactIdx nAgents nObst, {q | 0 ≤ contactDistVec geom q ℓ} := by
    ext q; simp [feasibleConfigSet]
  rw [heq]
  refine isClosed_iInter fun ℓ ↦ isClosed_le continuous_const ?_
  rcases ℓ with p | ik
  · exact ((continuous_apply p.1.1).sub (continuous_apply p.1.2)).norm.sub continuous_const
  · exact continuous_infDist_pt (geom.obstacle ik.2) |>.comp (continuous_apply ik.1)

/-- Continuous-time feasible velocity cone
$\mathcal{C}_{\mathbf{q}} = \{\mathbf{v} \in \mathbb{R}^{\mathcal{N}} \mid \forall \ell,\;
D_\ell = 0 \implies (G \mathbf{v})_\ell \ge 0\}$. -/
def velocityCone {ι κ : Type*} [Fintype ι] (d : κ → ℝ) (G : Matrix κ ι ℝ) : Set (ι → ℝ) :=
  {v | ∀ ℓ : κ, d ℓ = 0 → 0 ≤ (G *ᵥ v) ℓ}

@[simp]
lemma mem_velocityCone_iff {ι κ : Type*} [Fintype ι] (d : κ → ℝ) (G : Matrix κ ι ℝ)
    (v : ι → ℝ) :
    v ∈ velocityCone d G ↔ ∀ ℓ : κ, d ℓ = 0 → 0 ≤ (G *ᵥ v) ℓ := by rfl

/-- Zero velocity always belongs to $\mathcal{C}_{\mathbf{q}}$. -/
theorem zero_mem_velocityCone {ι κ : Type*} [Fintype ι] (d : κ → ℝ) (G : Matrix κ ι ℝ) :
    (0 : ι → ℝ) ∈ velocityCone d G := by
  intro ℓ _
  simp

/-- Positive conic scaling stability of $\mathcal{C}_{\mathbf{q}}$. -/
theorem smul_mem_velocityCone {ι κ : Type*} [Fintype ι] {d : κ → ℝ} {G : Matrix κ ι ℝ}
    {c : ℝ} (hc : 0 ≤ c) {v : ι → ℝ} (hv : v ∈ velocityCone d G) :
    c • v ∈ velocityCone d G := by
  intro ℓ hℓ
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc (hv ℓ hℓ)

/-- Convexity of the continuous-time feasible velocity cone $\mathcal{C}_{\mathbf{q}}$. -/
theorem convex_velocityCone {ι κ : Type*} [Fintype ι] (d : κ → ℝ) (G : Matrix κ ι ℝ) :
    Convex ℝ (velocityCone d G) := by
  intro u hu v hv a b ha hb _ ℓ hℓ
  rw [mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hu ℓ hℓ)) (mul_nonneg hb (hv ℓ hℓ))

/-- Closedness of the continuous-time feasible velocity cone $\mathcal{C}_{\mathbf{q}}$. -/
theorem isClosed_velocityCone {ι κ : Type*} [Fintype ι] (d : κ → ℝ) (G : Matrix κ ι ℝ) :
    IsClosed (velocityCone d G) := by
  have heq : velocityCone d G = ⋂ (ℓ : κ) (_ : d ℓ = 0), {v | 0 ≤ (G *ᵥ v) ℓ} := by
    ext v; simp [velocityCone]
  rw [heq]
  refine isClosed_iInter fun ℓ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
  simp only [mulVec, dotProduct]
  fun_prop

/-! ### Time-discretized DCP, variational inequality, and KKT saddle-point system -/

/-- Time-discretized feasible velocity polyhedron
$\mathcal{C}_{\mathbf{q}}^h = \{\mathbf{u} \in \mathbb{R}^{\mathcal{N}} \mid \forall \ell,\;
D_\ell(\mathbf{q}) + h (G(\mathbf{q}) \mathbf{u})_\ell \ge 0\}$. -/
def discrVelocitySet {ι κ : Type*} [Fintype ι] (h : ℝ) (d : κ → ℝ) (G : Matrix κ ι ℝ) :
    Set (ι → ℝ) :=
  {u | ∀ ℓ : κ, 0 ≤ d ℓ + h * (G *ᵥ u) ℓ}

@[simp]
lemma mem_discrVelocitySet_iff {ι κ : Type*} [Fintype ι] (h : ℝ) (d : κ → ℝ)
    (G : Matrix κ ι ℝ) (u : ι → ℝ) :
    u ∈ discrVelocitySet h d G ↔ ∀ ℓ : κ, 0 ≤ d ℓ + h * (G *ᵥ u) ℓ := by rfl

/-- Contact constraint matrix $\mathbf{B}_{\mathbf{q}} := -h \mathbf{G}(\mathbf{q})$. -/
def contactMatrix {ι κ : Type*} (h : ℝ) (G : Matrix κ ι ℝ) : Matrix κ ι ℝ :=
  (-h) • G

@[simp]
lemma contactMatrix_apply {ι κ : Type*} (h : ℝ) (G : Matrix κ ι ℝ) (ℓ : κ) (j : ι) :
    contactMatrix h G ℓ j = -h * G ℓ j := by rfl

/-- Membership in $\mathcal{C}_{\mathbf{q}}^h$ is equivalent to the linear inequality constraint
$\mathbf{B}_{\mathbf{q}} \mathbf{u} \le \mathbf{d}_{\mathbf{q}}$. -/
theorem mem_discrVelocitySet_iff_contactMatrix_le {ι κ : Type*} [Fintype ι]
    (h : ℝ) (d : κ → ℝ) (G : Matrix κ ι ℝ) (u : ι → ℝ) :
    u ∈ discrVelocitySet h d G ↔ ∀ ℓ : κ, (contactMatrix h G *ᵥ u) ℓ ≤ d ℓ := by
  simp only [mem_discrVelocitySet_iff, contactMatrix, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun ℓ ↦ ⟨fun hℓ ↦ by linarith, fun hℓ ↦ by linarith⟩

/-- Explicit Euler position update $\mathbf{q}^\nu = \mathbf{q}^{\nu-1} + h \mathbf{u}^\nu$. -/
def eulerPosUpdate {ι : Type*} (q : ι → ℝ) (h : ℝ) (u : ι → ℝ) : ι → ℝ :=
  q + h • u

@[simp]
lemma eulerPosUpdate_apply {ι : Type*} (q : ι → ℝ) (h : ℝ) (u : ι → ℝ) (j : ι) :
    eulerPosUpdate q h u j = q j + h * u j := by rfl

private lemma convex_halfspaceSet {ι κ : Type*} [Fintype ι] (B : Matrix κ ι ℝ) (d : κ → ℝ) :
    Convex ℝ {u : ι → ℝ | ∀ ℓ : κ, (B *ᵥ u) ℓ ≤ d ℓ} :=
  Optimization.convex_qpFeasibleSet B d

private lemma isClosed_halfspaceSet {ι κ : Type*} [Fintype ι] (B : Matrix κ ι ℝ) (d : κ → ℝ) :
    IsClosed {u : ι → ℝ | ∀ ℓ : κ, (B *ᵥ u) ℓ ≤ d ℓ} :=
  Optimization.isClosed_qpFeasibleSet B d

/-- Euclidean squared norm $\sum_j v_j^2$ on $\mathbb{R}^\iota$. -/
def euclidNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ v

lemma euclidNormSq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v = v ⬝ᵥ v := by rfl

lemma euclidNormSq_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [euclidNormSq, dotProduct, sq]

lemma euclidNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ euclidNormSq v := by
  rw [euclidNormSq_eq_norm_sq]
  exact sq_nonneg _

/-- Primal least-squares projection optimality for the discrete contact problem:
$\mathbf{u} \in \mathcal{C}$ minimizes $\|\mathbf{v} - \boldsymbol{\upsilon}\|_2^2$ over all
$\mathbf{v} \in \{ \mathbf{v} \mid \mathbf{B} \mathbf{v} \le \mathbf{d} \}$. -/
def IsDCPPrimalSol {ι κ : Type*} [Fintype ι] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon u : ι → ℝ) : Prop :=
  (∀ ℓ : κ, (B *ᵥ u) ℓ ≤ d ℓ) ∧
    ∀ v : ι → ℝ, (∀ ℓ : κ, (B *ᵥ v) ℓ ≤ d ℓ) →
      euclidNormSq (u - upsilon) ≤ euclidNormSq (v - upsilon)

lemma isDCPPrimalSol_iff {ι κ : Type*} [Fintype ι] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon u : ι → ℝ) :
    IsDCPPrimalSol B d upsilon u ↔
      (∀ ℓ : κ, (B *ᵥ u) ℓ ≤ d ℓ) ∧
        ∀ v : ι → ℝ, (∀ ℓ : κ, (B *ᵥ v) ℓ ≤ d ℓ) →
          euclidNormSq (u - upsilon) ≤ euclidNormSq (v - upsilon) := by rfl

/-- Componentwise Hadamard product $(\mathbf{v} \odot \mathbf{w})_\ell = v_\ell w_\ell$. -/
def hadamardProd {κ : Type*} (v w : κ → ℝ) : κ → ℝ :=
  fun ℓ ↦ v ℓ * w ℓ

@[simp]
lemma hadamardProd_apply {κ : Type*} (v w : κ → ℝ) (ℓ : κ) :
    hadamardProd v w ℓ = v ℓ * w ℓ := by rfl

/-- Saddle-point Karush-Kuhn-Tucker system for the discrete contact problem:
$\boldsymbol{\lambda} \ge 0$, $\mathbf{u} = \boldsymbol{\upsilon} - \mathbf{B}^T
\boldsymbol{\lambda}$, $\boldsymbol{\lambda} \odot (\mathbf{B} \mathbf{u} - \mathbf{d}) = 0$, and
$\mathbf{B} \mathbf{u} - \mathbf{d} \le 0$. -/
def IsDCPKKTSol {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon u : ι → ℝ) (lam : κ → ℝ) : Prop :=
  (∀ ℓ : κ, 0 ≤ lam ℓ) ∧
    u = upsilon - Bᵀ *ᵥ lam ∧
    hadamardProd lam (B *ᵥ u - d) = 0 ∧
    ∀ ℓ : κ, (B *ᵥ u) ℓ - d ℓ ≤ 0

private lemma posDef_one_real {ι : Type*} [Finite ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  simp only [star_trivial, one_mulVec, dotProduct]
  have hex : ∃ j : ι, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact lt_of_lt_of_le (mul_self_pos.mpr hj₀)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ j₀))

private lemma qpObj_one_eq_half_euclidNormSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (upsilon v : ι → ℝ) :
    Optimization.qpObj (1 : Matrix ι ι ℝ) (-upsilon) v =
      (1 / 2 : ℝ) * (euclidNormSq (v - upsilon) - euclidNormSq upsilon) := by
  have h1 : Optimization.qpObj (1 : Matrix ι ι ℝ) (-upsilon) v =
      ∑ j : ι, (-upsilon j * v j + (1 / 2 : ℝ) * (v j * v j)) := by
    simp only [Optimization.qpObj_def, one_mulVec, dotProduct, Pi.neg_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  have h2 : (1 / 2 : ℝ) * (euclidNormSq (v - upsilon) - euclidNormSq upsilon) =
      ∑ j : ι, (1 / 2 : ℝ) * ((v j - upsilon j) * (v j - upsilon j) - upsilon j * upsilon j) := by
    simp only [euclidNormSq_eq_dotProduct, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isDCPPrimalSol_iff_isQPPrimalOpt {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon u : ι → ℝ) :
    IsDCPPrimalSol B d upsilon u ↔
      Optimization.IsQPPrimalOpt (1 : Matrix ι ι ℝ) (-upsilon) B d u := by
  simp only [IsDCPPrimalSol, Optimization.isQPPrimalOpt_iff, Optimization.isQPFeasible_iff,
    qpObj_one_eq_half_euclidNormSq]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

private lemma isDCPKKTSol_iff_isQPKKT {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon u : ι → ℝ) (lam : κ → ℝ) :
    IsDCPKKTSol B d upsilon u lam ↔
      Optimization.IsQPKKT (1 : Matrix ι ι ℝ) (-upsilon) B d u lam := by
  simp only [IsDCPKKTSol, Optimization.isQPKKT_def, Optimization.isQPFeasible_iff, one_mulVec]
  constructor
  · rintro ⟨hlam, hu, hcomp, hfeas⟩
    refine ⟨fun ℓ ↦ by linarith [hfeas ℓ], hlam, fun ℓ ↦ ?_, ?_⟩
    · simpa [hadamardProd, Pi.sub_apply] using congr_fun hcomp ℓ
    · ext j
      have hj := congr_fun hu j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
      linarith
  · rintro ⟨hfeas, hlam, hcomp, hstat⟩
    refine ⟨hlam, ?_, ?_, fun ℓ ↦ sub_nonpos.mpr (hfeas ℓ)⟩
    · ext j
      have hj := congr_fun hstat j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
      linarith
    · ext ℓ
      simpa [hadamardProd, Pi.sub_apply] using hcomp ℓ

/-- Variational inequality characterization of the DCP primal velocity projection:
$\mathbf{u}$ solves `IsDCPPrimalSol` if and only if $\mathbf{B} \mathbf{u} \le \mathbf{d}$ and
$(\mathbf{u} - \boldsymbol{\upsilon}) \cdot (\mathbf{v} - \mathbf{u}) \ge 0$ for every feasible
$\mathbf{v}$. -/
theorem isDCPPrimalSol_iff_variationalInequality {ι κ : Type*} [Fintype ι]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon u : ι → ℝ) :
    IsDCPPrimalSol B d upsilon u ↔
      (∀ ℓ : κ, (B *ᵥ u) ℓ ≤ d ℓ) ∧
        ∀ v : ι → ℝ, (∀ ℓ : κ, (B *ᵥ v) ℓ ≤ d ℓ) →
          0 ≤ (u - upsilon) ⬝ᵥ (v - u) := by
  refine and_congr_right fun hu ↦ ?_
  constructor
  · intro hmin v hv
    by_contra hlt
    push Not at hlt
    by_cases hvu : euclidNormSq (v - u) = 0
    · have hzero : v - u = 0 := by
        ext j
        have hsum : ∑ i : ι, (v i - u i) ^ 2 = 0 := by
          simpa [euclidNormSq, dotProduct, sq] using hvu
        have hj2 : (v j - u j) ^ 2 ≤ 0 := by
          have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i - u i)) (Finset.mem_univ j)
          linarith
        have hvuj : v j - u j = 0 := by nlinarith [sq_nonneg (v j - u j)]
        simpa using hvuj
      rw [hzero, dotProduct_zero] at hlt
      exact lt_irrefl 0 hlt
    · have hpos : 0 < euclidNormSq (v - u) :=
        lt_of_le_of_ne (euclidNormSq_nonneg (v - u)) (Ne.symm hvu)
      let t : ℝ := min (1 / 2) (-((u - upsilon) ⬝ᵥ (v - u)) / euclidNormSq (v - u))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hlt) hpos)
      have ht_bound : t * euclidNormSq (v - u) ≤ -((u - upsilon) ⬝ᵥ (v - u)) :=
        (le_div_iff₀ hpos).mp (min_le_right _ _)
      let w : ι → ℝ := (1 - t) • u + t • v
      have hw_feas : ∀ ℓ : κ, (B *ᵥ w) ℓ ≤ d ℓ := by
        have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
        exact convex_halfspaceSet B d hu hv (by linarith) ht_pos.le (by ring)
      have hexpand : euclidNormSq (w - upsilon) =
          euclidNormSq (u - upsilon) + 2 * t * ((u - upsilon) ⬝ᵥ (v - u)) +
            t ^ 2 * euclidNormSq (v - u) := by
        simp only [w, euclidNormSq_eq_dotProduct, dotProduct, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hmin_w := hmin w hw_feas
      have hstrict : t * (2 * ((u - upsilon) ⬝ᵥ (v - u)) + t * euclidNormSq (v - u)) < 0 :=
        mul_neg_of_pos_of_neg ht_pos (by linarith)
      nlinarith
  · intro hvi v hv
    have hexpand : euclidNormSq (v - upsilon) =
        euclidNormSq (u - upsilon) + 2 * ((u - upsilon) ⬝ᵥ (v - u)) + euclidNormSq (v - u) := by
      simp only [euclidNormSq_eq_dotProduct, dotProduct, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hvi v hv, euclidNormSq_nonneg (v - u)]

/-- Equivalence between the primal least-squares projection problem and the saddle-point
Karush-Kuhn-Tucker system. -/
theorem isDCPPrimalSol_iff_exists_isDCPKKTSol {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon u : ι → ℝ) :
    IsDCPPrimalSol B d upsilon u ↔ ∃ lam : κ → ℝ, IsDCPKKTSol B d upsilon u lam := by
  classical
  have h1pd : (1 : Matrix ι ι ℝ).PosDef := posDef_one_real (ι := ι)
  rw [isDCPPrimalSol_iff_isQPPrimalOpt]
  simp_rw [isDCPKKTSol_iff_isQPKKT]
  exact Optimization.isQPPrimalOpt_iff_exists_isQPKKT h1pd.posSemidef (-upsilon) B d u

/-- Existence and uniqueness of the primal DCP velocity projection whenever the discretized
feasible velocity polyhedron is nonempty. -/
theorem existsUnique_isDCPPrimalSol {ι κ : Type*} [Fintype ι]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ)
    (hfeas : ∃ u₀ : ι → ℝ, ∀ ℓ : κ, (B *ᵥ u₀) ℓ ≤ d ℓ) :
    ∃! u : ι → ℝ, IsDCPPrimalSol B d upsilon u := by
  classical
  have h1pd : (1 : Matrix ι ι ℝ).PosDef := posDef_one_real (ι := ι)
  simp_rw [isDCPPrimalSol_iff_isQPPrimalOpt]
  exact Optimization.existsUnique_isQPPrimalOpt_of_posDef h1pd (-upsilon) B d hfeas

/-- Existence of a primal-dual saddle-point KKT solution $(\mathbf{u}, \boldsymbol{\lambda})$
whenever the feasible velocity polyhedron is nonempty. -/
theorem exists_isDCPKKTSol {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ)
    (hfeas : ∃ u₀ : ι → ℝ, ∀ ℓ : κ, (B *ᵥ u₀) ℓ ≤ d ℓ) :
    ∃ (u : ι → ℝ) (lam : κ → ℝ), IsDCPKKTSol B d upsilon u lam := by
  obtain ⟨u, hu, _⟩ := existsUnique_isDCPPrimalSol B d upsilon hfeas
  obtain ⟨lam, hlam⟩ := (isDCPPrimalSol_iff_exists_isDCPKKTSol B d upsilon u).mp hu
  exact ⟨u, lam, hlam⟩

/-! ### Uzawa / Projected Gradient Descent iteration and convergence -/

/-- Componentwise positive-part projection $\mathrm{P}_+(\mathbf{w})_\ell = \max(w_\ell, 0)$ onto
the non-negative orthant $\mathbb{R}_+^\kappa$. -/
def posPartVec {κ : Type*} (w : κ → ℝ) : κ → ℝ :=
  fun ℓ ↦ max (w ℓ) 0

@[simp]
lemma posPartVec_apply {κ : Type*} (w : κ → ℝ) (ℓ : κ) :
    posPartVec w ℓ = max (w ℓ) 0 := by rfl

/-- Every output of `posPartVec` has non-negative coordinates. -/
theorem posPartVec_nonneg {κ : Type*} (w : κ → ℝ) (ℓ : κ) : 0 ≤ posPartVec w ℓ :=
  le_max_right (w ℓ) 0

private lemma scalar_posPart_firmlyNonexpansive (x y : ℝ) :
    (max x 0 - max y 0) ^ 2 + ((x - max x 0) - (y - max y 0)) ^ 2 ≤ (x - y) ^ 2 := by
  rcases max_cases x 0 with ⟨hxm, hx⟩ | ⟨hxm, hx⟩ <;>
    rcases max_cases y 0 with ⟨hym, hy⟩ | ⟨hym, hy⟩ <;>
    rw [hxm, hym] <;> nlinarith

/-- One step of the dual Uzawa / projected gradient descent operator:
$T_\rho(\boldsymbol{\lambda}) = \mathrm{P}_+\bigl(\boldsymbol{\lambda} +
\rho (\mathbf{B}(\boldsymbol{\upsilon} - \mathbf{B}^T \boldsymbol{\lambda}) - \mathbf{d})\bigr)$. -/
def uzawaDualStep {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon : ι → ℝ) (rho : ℝ) (lam : κ → ℝ) : κ → ℝ :=
  posPartVec (lam + rho • (B *ᵥ (upsilon - Bᵀ *ᵥ lam) - d))

/-- Dual multiplier sequence $(\boldsymbol{\lambda}_k)_{k \ge 0}$ generated by the Uzawa scheme
with $\boldsymbol{\lambda}_0 = 0$. -/
def uzawaDualSeq {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon : ι → ℝ) (rho : ℝ) : ℕ → κ → ℝ
  | 0 => 0
  | k + 1 => uzawaDualStep B d upsilon rho (uzawaDualSeq B d upsilon rho k)

@[simp]
lemma uzawaDualSeq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon : ι → ℝ) (rho : ℝ) :
    uzawaDualSeq B d upsilon rho 0 = 0 := by rfl

@[simp]
lemma uzawaDualSeq_succ {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon : ι → ℝ) (rho : ℝ) (k : ℕ) :
    uzawaDualSeq B d upsilon rho (k + 1) =
      uzawaDualStep B d upsilon rho (uzawaDualSeq B d upsilon rho k) := by rfl

/-- Primal velocity sequence $\mathbf{u}_{k+1} = \boldsymbol{\upsilon} - \mathbf{B}^T
\boldsymbol{\lambda}_k$ generated alongside `uzawaDualSeq` (indexed from $k = 0$ as
$\mathbf{u}_{k+1}$). -/
def uzawaPrimalSeq {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon : ι → ℝ) (rho : ℝ) (k : ℕ) : ι → ℝ :=
  upsilon - Bᵀ *ᵥ uzawaDualSeq B d upsilon rho k

@[simp]
lemma uzawaPrimalSeq_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℝ) (d : κ → ℝ)
    (upsilon : ι → ℝ) (rho : ℝ) (k : ℕ) :
    uzawaPrimalSeq B d upsilon rho k = upsilon - Bᵀ *ᵥ uzawaDualSeq B d upsilon rho k := by rfl

/-- Reformulation of `uzawaDualStep` as Fixed-Step Projected Gradient Descent on the dual
quadratic functional $\frac{1}{2} \|\mathbf{B}^T \boldsymbol{\lambda}\|_2^2 -
(\mathbf{B}\boldsymbol{\upsilon} - \mathbf{d}) \cdot \boldsymbol{\lambda}$. -/
theorem uzawaDualStep_eq_pgd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ) (rho : ℝ) (lam : κ → ℝ) :
    uzawaDualStep B d upsilon rho lam =
      posPartVec (lam - rho • (B *ᵥ (Bᵀ *ᵥ lam) - (B *ᵥ upsilon - d))) := by
  unfold uzawaDualStep
  congr 1
  ext ℓ
  simp only [mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every iterate $\boldsymbol{\lambda}_k$ of `uzawaDualSeq` lies in $\mathbb{R}_+^\kappa$. -/
theorem uzawaDualSeq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ) (rho : ℝ) (k : ℕ) (ℓ : κ) :
    0 ≤ uzawaDualSeq B d upsilon rho k ℓ := by
  cases k with
  | zero => simp
  | succ _ => exact posPartVec_nonneg _ ℓ

/-- For any step size $\rho > 0$, fixed points of `uzawaDualStep` correspond bijectively to
saddle-point KKT solutions `IsDCPKKTSol`. -/
theorem uzawaDualStep_eq_self_iff_isDCPKKTSol {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ) {rho : ℝ} (hrho : 0 < rho) (lam : κ → ℝ) :
    uzawaDualStep B d upsilon rho lam = lam ↔
      IsDCPKKTSol B d upsilon (upsilon - Bᵀ *ᵥ lam) lam := by
  let r : κ → ℝ := B *ᵥ (upsilon - Bᵀ *ᵥ lam) - d
  have hscalar (w s : ℝ) : max (w + rho * s) 0 = w ↔ 0 ≤ w ∧ w * s = 0 ∧ s ≤ 0 := by
    constructor
    · intro h
      have hw : 0 ≤ w := h ▸ le_max_right _ 0
      rcases max_cases (w + rho * s) 0 with ⟨hm, h1⟩ | ⟨hm, h1⟩
      · have heq : w + rho * s = w := by linarith
        have hs0 : s = 0 := by nlinarith
        exact ⟨hw, by simp [hs0], by linarith⟩
      · have hw0 : w = 0 := by linarith
        have hs : s ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have : 0 < w + rho * s := by nlinarith
          linarith
        exact ⟨hw, by simp [hw0], hs⟩
    · rintro ⟨hw, hws, hs⟩
      by_cases hw0 : w = 0
      · subst hw0
        have hr_le : 0 + rho * s ≤ 0 := by nlinarith
        exact max_eq_right hr_le
      · have hs0 : s = 0 := (mul_eq_zero.mp hws).resolve_left hw0
        simp [hs0, max_eq_left hw]
  constructor
  · intro hfix
    have hℓ (ℓ : κ) : 0 ≤ lam ℓ ∧ lam ℓ * r ℓ = 0 ∧ r ℓ ≤ 0 := by
      apply (hscalar (lam ℓ) (r ℓ)).mp
      simpa [uzawaDualStep, posPartVec, r] using congr_fun hfix ℓ
    refine ⟨fun ℓ ↦ (hℓ ℓ).1, rfl, ?_, fun ℓ ↦ (hℓ ℓ).2.2⟩
    ext ℓ
    exact (hℓ ℓ).2.1
  · rintro ⟨hlam, -, hcomp, hfeas⟩
    ext ℓ
    have hcompℓ : lam ℓ * r ℓ = 0 := by simpa [hadamardProd, r] using congr_fun hcomp ℓ
    simpa [uzawaDualStep, posPartVec, r] using (hscalar (lam ℓ) (r ℓ)).mpr ⟨hlam ℓ, hcompℓ, hfeas ℓ⟩

/-- Linear map on $\ell^2$ spaces induced by matrix-vector multiplication `B *ᵥ ·`. -/
noncomputable def matrixEuclidCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (B *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext ℓ; simp [mulVec_add]
      map_smul' := fun c v ↦ by ext ℓ; simp [mulVec_smul] }

/-- Euclidean spectral (operator) norm $\|\mathbf{B}\|_2$ of a matrix viewed as a continuous
linear map from $\ell^2(\iota)$ to $\ell^2(\kappa)$. -/
noncomputable def matrixSpectralNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) : ℝ :=
  ‖matrixEuclidCLM B‖

/-- Bounding $\|B v\|_2^2 \le \|B\|_2^2 \|v\|_2^2$ via `matrixSpectralNorm`. -/
theorem euclidNormSq_mulVec_le_matrixSpectralNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (v : ι → ℝ) :
    euclidNormSq (B *ᵥ v) ≤ matrixSpectralNorm B ^ 2 * euclidNormSq v := by
  let L := matrixEuclidCLM B
  have hL : ‖L (WithLp.toLp 2 v)‖ ≤ matrixSpectralNorm B * ‖WithLp.toLp 2 v‖ :=
    L.le_opNorm (WithLp.toLp 2 v)
  have hprod_nn : 0 ≤ matrixSpectralNorm B * ‖WithLp.toLp 2 v‖ :=
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) (norm_nonneg _)
  have hsq : ‖L (WithLp.toLp 2 v)‖ ^ 2 ≤ (matrixSpectralNorm B * ‖WithLp.toLp 2 v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (L (WithLp.toLp 2 v))]) hL
  have heq : WithLp.toLp 2 (B *ᵥ v) = L (WithLp.toLp 2 v) := by
    ext ℓ
    simp [L, matrixEuclidCLM]
  rw [euclidNormSq_eq_norm_sq, euclidNormSq_eq_norm_sq, heq]
  linarith [show (matrixSpectralNorm B * ‖WithLp.toLp 2 v‖) ^ 2 =
    matrixSpectralNorm B ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 by ring]

private lemma uzawa_fejer_step {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ) (rho : ℝ)
    (lam lamStar : κ → ℝ) (hfix : uzawaDualStep B d upsilon rho lamStar = lamStar) :
    euclidNormSq (uzawaDualStep B d upsilon rho lam - lamStar) +
        euclidNormSq ((lam - uzawaDualStep B d upsilon rho lam) -
          rho • (B *ᵥ (Bᵀ *ᵥ (lam - lamStar)))) +
        rho * (2 - rho * matrixSpectralNorm B ^ 2) * euclidNormSq (Bᵀ *ᵥ (lam - lamStar)) ≤
      euclidNormSq (lam - lamStar) := by
  let c : κ → ℝ := B *ᵥ upsilon - d
  let x : κ → ℝ := lam - rho • (B *ᵥ (Bᵀ *ᵥ lam) - c)
  let y : κ → ℝ := lamStar - rho • (B *ᵥ (Bᵀ *ᵥ lamStar) - c)
  have hx_proj : posPartVec x = uzawaDualStep B d upsilon rho lam :=
    (uzawaDualStep_eq_pgd B d upsilon rho lam).symm
  have hy_proj : posPartVec y = lamStar := by
    rw [← uzawaDualStep_eq_pgd B d upsilon rho lamStar, hfix]
  have hxy : x - y = (lam - lamStar) - rho • (B *ᵥ (Bᵀ *ᵥ (lam - lamStar))) := by
    ext ℓ
    simp only [x, y, mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrem : (x - posPartVec x) - (y - posPartVec y) =
      (lam - uzawaDualStep B d upsilon rho lam) - rho • (B *ᵥ (Bᵀ *ᵥ (lam - lamStar))) := by
    rw [hx_proj, hy_proj]
    ext ℓ
    simp only [x, y, mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfirm : euclidNormSq (uzawaDualStep B d upsilon rho lam - lamStar) +
      euclidNormSq ((lam - uzawaDualStep B d upsilon rho lam) -
        rho • (B *ᵥ (Bᵀ *ᵥ (lam - lamStar)))) ≤
      euclidNormSq ((lam - lamStar) - rho • (B *ᵥ (Bᵀ *ᵥ (lam - lamStar)))) := by
    have hsum : euclidNormSq (posPartVec x - posPartVec y) +
        euclidNormSq ((x - posPartVec x) - (y - posPartVec y)) ≤ euclidNormSq (x - y) := by
      simp only [euclidNormSq_eq_dotProduct, dotProduct, Pi.sub_apply, posPartVec_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      simpa [sq] using scalar_posPart_firmlyNonexpansive (x ℓ) (y ℓ)
    rwa [hrem, hx_proj, hy_proj, hxy] at hsum
  have hadj : (lam - lamStar) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ (lam - lamStar))) =
      euclidNormSq (Bᵀ *ᵥ (lam - lamStar)) := by
    let w : ι → ℝ := Bᵀ *ᵥ (lam - lamStar)
    have hlhs : (lam - lamStar) ⬝ᵥ (B *ᵥ w) =
        ∑ ℓ : κ, ∑ j : ι, (lam ℓ - lamStar ℓ) * (B ℓ j * w j) := by
      simp only [dotProduct, mulVec, Pi.sub_apply, Finset.mul_sum]
    have hrhs : euclidNormSq w = ∑ j : ι, ∑ ℓ : κ, (B ℓ j * (lam ℓ - lamStar ℓ)) * w j := by
      simp only [euclidNormSq_eq_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw : w j = ∑ ℓ : κ, B ℓ j * (lam ℓ - lamStar ℓ) := by
        simp [w, mulVec, dotProduct, transpose_apply, Pi.sub_apply]
      nth_rw 1 [hw]
      rw [Finset.sum_mul]
    change (lam - lamStar) ⬝ᵥ (B *ᵥ w) = euclidNormSq w
    rw [hlhs, hrhs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hexp : euclidNormSq ((lam - lamStar) - rho • (B *ᵥ (Bᵀ *ᵥ (lam - lamStar)))) =
      euclidNormSq (lam - lamStar) - 2 * rho * euclidNormSq (Bᵀ *ᵥ (lam - lamStar)) +
        rho ^ 2 * euclidNormSq (B *ᵥ (Bᵀ *ᵥ (lam - lamStar))) := by
    have h1 : ((lam - lamStar) - rho • (B *ᵥ (Bᵀ *ᵥ (lam - lamStar)))) ⬝ᵥ
        ((lam - lamStar) - rho • (B *ᵥ (Bᵀ *ᵥ (lam - lamStar)))) =
        (lam - lamStar) ⬝ᵥ (lam - lamStar) -
          2 * rho * ((lam - lamStar) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ (lam - lamStar)))) +
          rho ^ 2 * ((B *ᵥ (Bᵀ *ᵥ (lam - lamStar))) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ (lam - lamStar)))) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [euclidNormSq_eq_dotProduct, h1, hadj, ← euclidNormSq_eq_dotProduct,
      ← euclidNormSq_eq_dotProduct]
  have hop := euclidNormSq_mulVec_le_matrixSpectralNorm_sq B (Bᵀ *ᵥ (lam - lamStar))
  have hrho2 : 0 ≤ rho ^ 2 := sq_nonneg rho
  nlinarith

private lemma continuous_uzawaDualStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ) (rho : ℝ) :
    Continuous (uzawaDualStep B d upsilon rho) := by
  refine continuous_pi fun ℓ ↦ ?_
  simp only [uzawaDualStep, posPartVec_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, mulVec, dotProduct, transpose_apply]
  fun_prop

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto (fun k ↦ f k ^ 2) atTop (nhds 0)) :
    Tendsto f atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (f k ^ 2)) atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hf
  simpa [Real.sqrt_sq_eq_abs] using hsqrt

private lemma uzawa_fejer_seq_tendsto {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ) {rho : ℝ}
    (hrho_pos : 0 < rho) (hrho_lt : rho * matrixSpectralNorm B ^ 2 < 2)
    (z : κ → ℝ) (hz : uzawaDualStep B d upsilon rho z = z) :
    let seq := uzawaDualSeq B d upsilon rho
    Antitone (fun k ↦ euclidNormSq (seq k - z)) ∧
    Tendsto (fun k ↦ euclidNormSq (Bᵀ *ᵥ (seq k - z))) atTop (nhds 0) ∧
    Tendsto (fun k ↦ euclidNormSq ((seq k - seq (k + 1)) - rho • (B *ᵥ (Bᵀ *ᵥ (seq k - z)))))
      atTop (nhds 0) := by
  intro seq
  have hseq_succ (k : ℕ) : uzawaDualStep B d upsilon rho (seq k) = seq (k + 1) := rfl
  let cPos : ℝ := rho * (2 - rho * matrixSpectralNorm B ^ 2)
  have hc_pos : 0 < cPos := mul_pos hrho_pos (by linarith)
  have hstep (k : ℕ) :
      euclidNormSq (seq (k + 1) - z) +
        euclidNormSq ((seq k - seq (k + 1)) - rho • (B *ᵥ (Bᵀ *ᵥ (seq k - z)))) +
        cPos * euclidNormSq (Bᵀ *ᵥ (seq k - z)) ≤
      euclidNormSq (seq k - z) := by
    simpa [cPos, hseq_succ k] using uzawa_fejer_step B d upsilon rho (seq k) z hz
  have hnn_BT (k : ℕ) : 0 ≤ euclidNormSq (Bᵀ *ᵥ (seq k - z)) :=
    euclidNormSq_nonneg _
  have hnn_rem (k : ℕ) :
      0 ≤ euclidNormSq ((seq k - seq (k + 1)) - rho • (B *ᵥ (Bᵀ *ᵥ (seq k - z)))) :=
    euclidNormSq_nonneg _
  have hanti : Antitone (fun k ↦ euclidNormSq (seq k - z)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hprod : 0 ≤ cPos * euclidNormSq (Bᵀ *ᵥ (seq k - z)) :=
      mul_nonneg hc_pos.le (hnn_BT k)
    linarith [hstep k, hnn_rem k]
  have hbdd : BddBelow (Set.range fun k ↦ euclidNormSq (seq k - z)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact euclidNormSq_nonneg _
  have hconv : Tendsto (fun k ↦ euclidNormSq (seq k - z)) atTop
      (nhds (⨅ k, euclidNormSq (seq k - z))) := tendsto_atTop_ciInf hanti hbdd
  have hdiff_zero : Tendsto
      (fun k ↦ euclidNormSq (seq k - z) - euclidNormSq (seq (k + 1) - z))
      atTop (nhds 0) := by
    simpa [sub_self] using hconv.sub (hconv.comp (tendsto_add_atTop_nat 1))
  have hBT_zero : Tendsto (fun k ↦ euclidNormSq (Bᵀ *ᵥ (seq k - z))) atTop (nhds 0) := by
    have hlim : Tendsto
        (fun k ↦ (euclidNormSq (seq k - z) - euclidNormSq (seq (k + 1) - z)) / cPos)
        atTop (nhds 0) := by
      simpa using hdiff_zero.div_const cPos
    refine squeeze_zero hnn_BT (fun k ↦ ?_) hlim
    rw [le_div_iff₀ hc_pos]
    have hk := hstep k
    have hrk := hnn_rem k
    linarith
  have hrem_zero : Tendsto
      (fun k ↦ euclidNormSq ((seq k - seq (k + 1)) - rho • (B *ᵥ (Bᵀ *ᵥ (seq k - z)))))
      atTop (nhds 0) := by
    refine squeeze_zero hnn_rem (fun k ↦ ?_) hdiff_zero
    have hprod : 0 ≤ cPos * euclidNormSq (Bᵀ *ᵥ (seq k - z)) :=
      mul_nonneg hc_pos.le (hnn_BT k)
    linarith [hstep k]
  exact ⟨hanti, hBT_zero, hrem_zero⟩

/-- Convergence of the Uzawa / Projected Gradient Descent iteration: whenever the discretized
velocity polyhedron is nonempty and $0 < \rho$ satisfies $\rho \|\mathbf{B}\|_2^2 < 2$, the primal
sequence $(\mathbf{u}_{k+1})_{k \ge 0}$ converges to the unique primal DCP projection
$\mathbf{u}^\star$ and the dual sequence $(\boldsymbol{\lambda}_k)_{k \ge 0}$ converges to a
non-negative Lagrange multiplier $\boldsymbol{\lambda}^\star$ such that
$(\mathbf{u}^\star, \boldsymbol{\lambda}^\star)$ solves `IsDCPKKTSol`. -/
theorem uzawa_converges_of_step_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ) {rho : ℝ}
    (hrho_pos : 0 < rho) (hrho_lt : rho * matrixSpectralNorm B ^ 2 < 2)
    (hfeas : ∃ u₀ : ι → ℝ, ∀ ℓ : κ, (B *ᵥ u₀) ℓ ≤ d ℓ) :
    ∃ (uStar : ι → ℝ) (lamStar : κ → ℝ),
      IsDCPPrimalSol B d upsilon uStar ∧
      IsDCPKKTSol B d upsilon uStar lamStar ∧
      Tendsto (uzawaPrimalSeq B d upsilon rho) atTop (nhds uStar) ∧
      Tendsto (uzawaDualSeq B d upsilon rho) atTop (nhds lamStar) := by
  obtain ⟨u₀Star, lam₀, hkkt₀⟩ := exists_isDCPKKTSol B d upsilon hfeas
  have hu₀_eq : u₀Star = upsilon - Bᵀ *ᵥ lam₀ := hkkt₀.2.1
  have hfix₀ : uzawaDualStep B d upsilon rho lam₀ = lam₀ :=
    (uzawaDualStep_eq_self_iff_isDCPKKTSol B d upsilon hrho_pos lam₀).mpr (hu₀_eq ▸ hkkt₀)
  let seq := uzawaDualSeq B d upsilon rho
  obtain ⟨hanti₀, hBT₀, hrem₀⟩ := uzawa_fejer_seq_tendsto B d upsilon hrho_pos hrho_lt lam₀ hfix₀
  have hstep_diff_sq : Tendsto (fun k ↦ euclidNormSq (seq k - seq (k + 1))) atTop (nhds 0) := by
    have hB_BT : Tendsto (fun k ↦ euclidNormSq (rho • (B *ᵥ (Bᵀ *ᵥ (seq k - lam₀)))))
        atTop (nhds 0) := by
      have hlim_bt : Tendsto
          (fun k ↦ (rho ^ 2 * matrixSpectralNorm B ^ 2) * euclidNormSq (Bᵀ *ᵥ (seq k - lam₀)))
          atTop (nhds 0) := by
        simpa using hBT₀.const_mul (rho ^ 2 * matrixSpectralNorm B ^ 2)
      refine squeeze_zero (fun _ ↦ euclidNormSq_nonneg _) (fun k ↦ ?_) hlim_bt
      have hsmul : euclidNormSq (rho • (B *ᵥ (Bᵀ *ᵥ (seq k - lam₀)))) =
          rho ^ 2 * euclidNormSq (B *ᵥ (Bᵀ *ᵥ (seq k - lam₀))) := by
        simp only [euclidNormSq_eq_dotProduct, dotProduct, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      rw [hsmul, mul_assoc]
      have hop := euclidNormSq_mulVec_le_matrixSpectralNorm_sq B (Bᵀ *ᵥ (seq k - lam₀))
      exact mul_le_mul_of_nonneg_left hop (sq_nonneg rho)
    have hlim_sum : Tendsto
        (fun k ↦ 2 * (euclidNormSq ((seq k - seq (k + 1)) - rho • (B *ᵥ (Bᵀ *ᵥ (seq k - lam₀)))) +
          euclidNormSq (rho • (B *ᵥ (Bᵀ *ᵥ (seq k - lam₀))))))
        atTop (nhds 0) := by
      have h0 := (hrem₀.add hB_BT).const_mul 2
      rwa [add_zero, mul_zero] at h0
    refine squeeze_zero (fun _ ↦ euclidNormSq_nonneg _) (fun k ↦ ?_) hlim_sum
    have hsum_le : ∀ u v : κ → ℝ, euclidNormSq (u + v) ≤ 2 * (euclidNormSq u + euclidNormSq v) := by
      intro u v
      have hlhs : euclidNormSq (u + v) = ∑ ℓ : κ, (u ℓ + v ℓ) ^ 2 := by
        simp [euclidNormSq_eq_dotProduct, dotProduct, sq]
      have hrhs : 2 * (euclidNormSq u + euclidNormSq v) =
          ∑ ℓ : κ, 2 * (u ℓ ^ 2 + v ℓ ^ 2) := by
        simp only [euclidNormSq_eq_dotProduct, dotProduct, ← sq, ← Finset.sum_add_distrib,
          Finset.mul_sum]
      rw [hlhs, hrhs]
      exact Finset.sum_le_sum fun ℓ _ ↦ by nlinarith [sq_nonneg (u ℓ - v ℓ)]
    have heq : seq k - seq (k + 1) =
        ((seq k - seq (k + 1)) - rho • (B *ᵥ (Bᵀ *ᵥ (seq k - lam₀)))) +
          rho • (B *ᵥ (Bᵀ *ᵥ (seq k - lam₀))) := by
      ext ℓ; simp
    conv_lhs => rw [heq]
    exact hsum_le _ _
  have hstep_diff : Tendsto (fun k ↦ seq (k + 1) - seq k) atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro ℓ
    refine tendsto_zero_of_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      hstep_diff_sq)
    have hle := Finset.single_le_sum
      (fun m _ ↦ sq_nonneg (seq k m - seq (k + 1) m)) (Finset.mem_univ ℓ)
    have hsum : euclidNormSq (seq k - seq (k + 1)) = ∑ m : κ, (seq k m - seq (k + 1) m) ^ 2 := by
      simp [euclidNormSq_eq_dotProduct, dotProduct, sq]
    rw [hsum, Pi.sub_apply]
    linarith [show (seq (k + 1) ℓ - seq k ℓ) ^ 2 = (seq k ℓ - seq (k + 1) ℓ) ^ 2 by ring]
  let R : ℝ := Real.sqrt (euclidNormSq (seq 0 - lam₀))
  have hmem_ball : ∀ k : ℕ, WithLp.toLp 2 (seq k) ∈
      Metric.closedBall (WithLp.toLp 2 lam₀) R := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle : euclidNormSq (seq k - lam₀) ≤ euclidNormSq (seq 0 - lam₀) := hanti₀ (Nat.zero_le k)
    have hnorm : ‖WithLp.toLp 2 (seq k) - WithLp.toLp 2 lam₀‖ ^ 2 =
        euclidNormSq (seq k - lam₀) := (euclidNormSq_eq_norm_sq (seq k - lam₀)).symm
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm]
    exact Real.sqrt_le_sqrt hle
  obtain ⟨yStarLp, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (WithLp.toLp 2 lam₀) R).tendsto_subseq hmem_ball
  let lamStar : κ → ℝ := yStarLp.ofLp
  have hsub_tendsto : Tendsto (fun n ↦ seq (φ n)) atTop (nhds lamStar) := by
    rw [tendsto_pi_nhds]
    intro ℓ
    have hcont : Continuous fun x : EuclideanSpace ℝ κ ↦ x.ofLp ℓ :=
      (continuous_apply ℓ).comp (PiLp.continuous_ofLp 2 fun _ : κ ↦ ℝ)
    exact (hcont.tendsto yStarLp).comp hφ_tendsto
  have hsub_succ : Tendsto (fun n ↦ seq (φ n + 1)) atTop (nhds lamStar) := by
    have hdiff_sub : Tendsto (fun n ↦ seq (φ n + 1) - seq (φ n)) atTop (nhds 0) :=
      hstep_diff.comp hφ_mono.tendsto_atTop
    simpa using hsub_tendsto.add hdiff_sub
  have hsub_step : Tendsto (fun n ↦ uzawaDualStep B d upsilon rho (seq (φ n)))
      atTop (nhds (uzawaDualStep B d upsilon rho lamStar)) :=
    (continuous_uzawaDualStep B d upsilon rho).tendsto lamStar |>.comp hsub_tendsto
  have hfix_star : uzawaDualStep B d upsilon rho lamStar = lamStar :=
    tendsto_nhds_unique hsub_step hsub_succ
  obtain ⟨hanti_star, _, _⟩ :=
    uzawa_fejer_seq_tendsto B d upsilon hrho_pos hrho_lt lamStar hfix_star
  have hsub_norm_zero : Tendsto (fun n ↦ euclidNormSq (seq (φ n) - lamStar)) atTop (nhds 0) := by
    have hcont : Continuous fun x : κ → ℝ ↦ euclidNormSq (x - lamStar) := by
      have heq : (fun x : κ → ℝ ↦ euclidNormSq (x - lamStar)) =
          fun x : κ → ℝ ↦ ∑ ℓ : κ, (x ℓ - lamStar ℓ) ^ 2 := by
        ext x; simp [euclidNormSq_eq_dotProduct, dotProduct, sq]
      rw [heq]
      fun_prop
    have h0 : euclidNormSq (lamStar - lamStar) = 0 := by
      simp [euclidNormSq_eq_dotProduct]
    rw [← h0]
    exact (hcont.tendsto lamStar).comp hsub_tendsto
  have hfull_norm_zero : Tendsto (fun k ↦ euclidNormSq (seq k - lamStar)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hsub_norm_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsub_norm_zero ε hε
    refine ⟨φ N, fun k hk ↦ ?_⟩
    have hnn := euclidNormSq_nonneg (seq k - lamStar)
    have hnnN := euclidNormSq_nonneg (seq (φ N) - lamStar)
    have hle : euclidNormSq (seq k - lamStar) ≤ euclidNormSq (seq (φ N) - lamStar) :=
      hanti_star hk
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnnN] at hN0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact lt_of_le_of_lt hle hN0
  have hdual_tendsto : Tendsto seq atTop (nhds lamStar) := by
    rw [tendsto_pi_nhds]
    intro ℓ
    rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_of_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      hfull_norm_zero)
    have hle := Finset.single_le_sum
      (fun m _ ↦ sq_nonneg (seq k m - lamStar m)) (Finset.mem_univ ℓ)
    have hsum : euclidNormSq (seq k - lamStar) = ∑ m : κ, (seq k m - lamStar m) ^ 2 := by
      simp [euclidNormSq_eq_dotProduct, dotProduct, sq]
    rwa [hsum]
  let uStar : ι → ℝ := upsilon - Bᵀ *ᵥ lamStar
  have hkkt_star : IsDCPKKTSol B d upsilon uStar lamStar :=
    (uzawaDualStep_eq_self_iff_isDCPKKTSol B d upsilon hrho_pos lamStar).mp hfix_star
  have hprimal_star : IsDCPPrimalSol B d upsilon uStar :=
    (isDCPPrimalSol_iff_exists_isDCPKKTSol B d upsilon uStar).mpr ⟨lamStar, hkkt_star⟩
  have hprimal_tendsto : Tendsto (uzawaPrimalSeq B d upsilon rho) atTop (nhds uStar) := by
    rw [tendsto_pi_nhds]
    intro j
    have hcont : Continuous fun lam : κ → ℝ ↦ upsilon j - (Bᵀ *ᵥ lam) j := by
      simp only [mulVec, dotProduct, transpose_apply]
      fun_prop
    exact (hcont.tendsto lamStar).comp hdual_tendsto
  exact ⟨uStar, lamStar, hprimal_star, hkkt_star, hprimal_tendsto, hdual_tendsto⟩

/-- Concrete non-degenerate two-variable active-contact witness for `IsDCPPrimalSol` and
`IsDCPKKTSol`: projecting spontaneous velocity $(2, -1)$ onto $\{u \in \mathbb{R}^2 \mid u_0 \le
1\}$ yields primal velocity $(1, -1)$ and active contact force $\lambda_0 = 1 > 0$. -/
theorem exists_active_dcp_witness_fin2 :
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let upsilon : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else -1
    let uStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else -1
    let lamStar : Fin 1 → ℝ := fun _ ↦ 1
    IsDCPPrimalSol B d upsilon uStar ∧ IsDCPKKTSol B d upsilon uStar lamStar ∧ 0 < lamStar 0 := by
  intro B d upsilon uStar lamStar
  have hkkt : IsDCPKKTSol B d upsilon uStar lamStar := by
    refine ⟨fun _ ↦ by norm_num [lamStar], ?_, ?_, fun ℓ ↦ ?_⟩
    · ext j
      fin_cases j
      · simp [B, upsilon, uStar, lamStar, mulVec, dotProduct]
        norm_num
      · simp [B, upsilon, uStar, lamStar, mulVec, dotProduct]
    · ext ℓ
      fin_cases ℓ
      simp [hadamardProd, B, d, uStar, lamStar, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases ℓ
      simp [B, d, uStar, mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨(isDCPPrimalSol_iff_exists_isDCPKKTSol B d upsilon uStar).mpr ⟨lamStar, hkkt⟩,
    hkkt, by norm_num [lamStar]⟩

end Papers.arxiv_2605_04037
