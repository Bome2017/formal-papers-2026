module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Ali Nikseresht,
   Jehum Cho, Yashar Ghiassi-Farrokhfal, "Dynamic Congestion Pricing in Distribution Networks
   via a Convex-Analytic Bilevel Reformulation", arXiv:2607.03359,
   https://arxiv.org/abs/2607.03359v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.FenchelYoung
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convex-Analytic Bilevel Pricing Model and Exact Fenchel--Young Reformulation

Formalization of Sections II and III.A--C of Baghbadorani, Nikseresht, Cho, and
Ghiassi-Farrokhfal (`arXiv:2607.03359v1`), *"Dynamic Congestion Pricing in Distribution Networks
via a Convex-Analytic Bilevel Reformulation"*:

1. **Dynamic price space and admissible box set** (`eq:delta_definition`, `eq:price_set`):
   `HubResponseSpace`, `hubPriceProj`, `priceBoxSet`, polyhedrality, closedness, convexity, and
   nonemptiness.
2. **Follower quadratic-polyhedral model & extended objective** (`eq:follower_qp`,
   `eq:phi_i_definition`, `eq:follower_phi_i`, `subsec:quadratic_prototype`): `followerQPObj`,
   `phiExtended`, bridge to `VariationalAnalysis.qpExtendedObj`, $\Gamma_0$ regularity,
   affine-hull uniqueness, and Tikhonov regularization.
3. **Standing assumptions and exact Fenchel--Young reformulation** (`subsec:standing_assumptions`,
   `thm:fy_exact`, `eq:fy_equal_i`, `eq:single_level_fy_exact`): `IsConvexPriceResponse`,
   `IsWellPosedFollower`, `IsLeaderConvex`, `IsConjugateRegular`, `StandingAssumptions`, the
   three-way Fenchel--Young optimality equivalence `tfae_follower_optimality`, and the exact
   equivalence between the bilevel pricing program and the single-level zero-gap formulation.
4. **Conjugate QP dual, KKT equivalence, and nonconvexity** (`eq:conjugate_qp_dual`,
   `eq:kkt_system`, `subsec:quadratic_prototype`): attained convex conjugate dual representation,
   equivalence to mixed-constraint KKT complementarity systems, non-unique linear-program follower
   witness (`Q = 0`), and explicit proof that the exact single-level Fenchel--Young feasible set
   can be nonconvex even with strongly convex followers and jointly convex leader objectives.

## Main declarations

- `Papers.arxiv_2607_03359.HubResponseSpace`, `Papers.arxiv_2607_03359.hubPriceProj`,
  `Papers.arxiv_2607_03359.priceBoxSet`,
  `Papers.arxiv_2607_03359.isConvexPolyhedron_priceBoxSet`.
- `Papers.arxiv_2607_03359.followerQPObj`, `Papers.arxiv_2607_03359.phiExtended`,
  `Papers.arxiv_2607_03359.inGamma0_phiExtended`.
- `Papers.arxiv_2607_03359.StandingAssumptions`,
  `Papers.arxiv_2607_03359.tfae_follower_optimality`,
  `Papers.arxiv_2607_03359.isBilevelFeasible_iff_isSingleLevelFYFeasible`,
  `Papers.arxiv_2607_03359.isBilevelOpt_iff_isSingleLevelFYOpt`,
  `Papers.arxiv_2607_03359.isBilevelOpt_unique_iff_isSingleLevelFYOpt`.
- `Papers.arxiv_2607_03359.tikhonov_unique_follower_opt`,
  `Papers.arxiv_2607_03359.conjugate_qp_dual_eq_attained`,
  `Papers.arxiv_2607_03359.fenchelYoungGap_eq_zero_iff_exists_kkt`,
  `Papers.arxiv_2607_03359.exists_jointlyConvex_leader_nonconvex_fy_feasible_set`.

## Source correspondence

Compiled source `arXiv_v1.tex` (`arXiv:2607.03359v1`):

- `sec:preliminaries`, `subsec:convex_preliminaries`, `subsec:fy_gap`
  (`eq:fy_ineq`--`eq:fy_gap_price`):
  reuses `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, and
  `VariationalAnalysis.fenchelYoungGap`.
- `subsec:generic_bilevel_model`, `subsec:quadratic_prototype` (`eq:generic_bilevel`--
  `eq:quadratic_prototype_clean`, Remark L571-573): `followerQPObj`, `phiExtended`,
  `tikhonov_unique_follower_opt`, `exists_lp_nonunique_follower_witness`.
- `sec:model`, `subsec:standing_assumptions` (`eq:delta_definition`--`eq:bilevel_pricing`,
  `ass:convex_price_response`--`ass:conjugate_regular`): `hubPriceProj`, `priceBoxSet`,
  `StandingAssumptions`, `wellPosedFollower_of_posDef`.
- `sec:fy_reformulation`, `thm:fy_exact` (`eq:fy_equal_i`--`eq:kkt_system`, Remark L761-763):
  `tfae_follower_optimality`, `isBilevelFeasible_iff_isSingleLevelFYFeasible`,
  `isBilevelOpt_iff_isSingleLevelFYOpt`, `conjugate_qp_dual_eq_attained`,
  `fenchelYoungGap_eq_zero_iff_exists_kkt`,
  `exists_jointlyConvex_leader_nonconvex_fy_feasible_set`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03359

open Matrix Set
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsProperPotential extendedIndicatorCost fenchelYoungGap
  qpAffineFeasibleSet qpExtendedObj IsQPAffineFeasible IsQPAffineKKT qpConjugateDualObj)
open scoped BigOperators ComplexOrder InnerProductSpace

/-! ### 1. Aggregate Response Carrier and Dynamic Congestion-Price Box (`eq:delta_definition`,
`eq:price_set`) -/

section PriceAndCarrier

/-- Aggregate follower response space $\prod_{i \in \mathcal{H}} \mathbb{R}^{n_i}$ equipped with
the $\ell^2$ product Hilbert structure. -/
abbrev HubResponseSpace (Hubs : Type*) (Idx : Hubs → Type*) :=
  PiLp 2 (fun i : Hubs ↦ EuclideanSpace ℝ (Idx i))

/-- Continuous coordinate extraction of hub $i$'s local response $x_i \in \mathbb{R}^{n_i}$ from
the aggregate response vector $x \in \prod_i \mathbb{R}^{n_i}$. -/
noncomputable def hubResponseProj {Hubs : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (i : Hubs) :
    HubResponseSpace Hubs Idx →L[ℝ] EuclideanSpace ℝ (Idx i) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        calc ‖x i‖ ^ 2 ≤ ∑ j : Hubs, ‖x j‖ ^ 2 :=
              Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          _ = ‖x‖ ^ 2 := by
              rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq)

@[simp]
theorem hubResponseProj_apply {Hubs : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (i : Hubs) (x : HubResponseSpace Hubs Idx) :
    hubResponseProj i x = x i := rfl

/-- Continuous linear extraction of hub $i$'s price adder vector $\delta_i = (\delta_{it})_{t \in
\mathcal{T}}$ from the stacked dynamic congestion-price vector $\delta$ (`eq:delta_definition`). -/
noncomputable def hubPriceProj {Hubs Time : Type*} [Fintype Hubs] [Fintype Time] (i : Hubs) :
    EuclideanSpace ℝ (Hubs × Time) →L[ℝ] EuclideanSpace ℝ Time :=
  LinearMap.mkContinuous
    { toFun := fun δ ↦ WithLp.toLp 2 fun t ↦ δ (i, t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun δ ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun t : Time ↦ δ (i, t))‖ ^ 2 ≤ ‖δ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun i' ↦ ∑ t : Time, ‖δ (i', t)‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq)

@[simp]
theorem hubPriceProj_apply {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    (i : Hubs) (δ : EuclideanSpace ℝ (Hubs × Time)) (t : Time) :
    (hubPriceProj i δ) t = δ (i, t) := rfl

/-- The admissible dynamic-price box set $\mathcal{D} = \{\delta : \underline{\delta}_i \le
\delta_{it} \le \bar{\delta}_i,\ \forall i, t\}$ (`eq:price_set`). -/
def priceBoxSet {Hubs Time : Type*} (δMin δMax : Hubs → ℝ) :
    Set (EuclideanSpace ℝ (Hubs × Time)) :=
  {δ | ∀ i t, δMin i ≤ δ (i, t) ∧ δ (i, t) ≤ δMax i}

/-- Definitional unfolding of `priceBoxSet`. -/
theorem priceBoxSet_def {Hubs Time : Type*} (δMin δMax : Hubs → ℝ) :
    priceBoxSet (Time := Time) δMin δMax =
      {δ | ∀ i t, δMin i ≤ δ (i, t) ∧ δ (i, t) ≤ δMax i} := rfl

/-- Membership characterization for `priceBoxSet`. -/
@[simp]
theorem mem_priceBoxSet_iff {Hubs Time : Type*} {δMin δMax : Hubs → ℝ}
    {δ : EuclideanSpace ℝ (Hubs × Time)} :
    δ ∈ priceBoxSet (Time := Time) δMin δMax ↔
      ∀ i t, δMin i ≤ δ (i, t) ∧ δ (i, t) ≤ δMax i := Iff.rfl

private def priceBoxMatrix {Hubs Time : Type*} [DecidableEq Hubs] [DecidableEq Time] :
    Matrix ((Hubs × Time) ⊕ (Hubs × Time)) (Hubs × Time) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl p => if p = c then 1 else 0
    | Sum.inr p => if p = c then -1 else 0

private def priceBoxRhs {Hubs Time : Type*} (δMin δMax : Hubs → ℝ) :
    ((Hubs × Time) ⊕ (Hubs × Time)) → ℝ :=
  Sum.elim (fun p ↦ δMax p.1) (fun p ↦ -δMin p.1)

private lemma priceBoxSet_eq_qpAffineFeasibleSet {Hubs Time : Type*} [Fintype Hubs]
    [DecidableEq Hubs] [Fintype Time] [DecidableEq Time] (δMin δMax : Hubs → ℝ) :
    priceBoxSet (Time := Time) δMin δMax =
      qpAffineFeasibleSet (priceBoxMatrix (Hubs := Hubs) (Time := Time))
        (priceBoxRhs δMin δMax) (0 : Matrix Empty (Hubs × Time) ℝ) 0 := by
  ext δ
  simp only [mem_priceBoxSet_iff, VariationalAnalysis.mem_qpAffineFeasibleSet_iff,
    VariationalAnalysis.isQPAffineFeasible_iff, Sum.forall, priceBoxMatrix, priceBoxRhs,
    mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have heq0 : (0 : Matrix Empty (Hubs × Time) ℝ) *ᵥ δ.ofLp = 0 := by
    ext e; exact Empty.elim e
  constructor
  · intro h
    refine ⟨⟨fun ⟨i, t⟩ ↦ ?_, fun ⟨i, t⟩ ↦ ?_⟩, heq0⟩
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (h i t).2
    · simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, neg_le_neg_iff]
      exact (h i t).1
  · rintro ⟨⟨hmax, hmin⟩, _⟩ i t
    have h1 := hmax (i, t)
    have h2 := hmin (i, t)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, neg_le_neg_iff] at h2
    exact ⟨h2, h1⟩

/-- The admissible price set `priceBoxSet` is a convex polyhedron. -/
theorem isConvexPolyhedron_priceBoxSet {Hubs Time : Type*} [Finite Hubs] [Finite Time]
    (δMin δMax : Hubs → ℝ) :
    TauCeti.IsConvexPolyhedron (priceBoxSet (Time := Time) δMin δMax) := by
  classical
  have : Fintype Hubs := Fintype.ofFinite Hubs
  have : Fintype Time := Fintype.ofFinite Time
  rw [priceBoxSet_eq_qpAffineFeasibleSet]
  exact VariationalAnalysis.isConvexPolyhedron_qpAffineFeasibleSet _ _ _ _

/-- The admissible price set `priceBoxSet` is closed. -/
theorem isClosed_priceBoxSet {Hubs Time : Type*} (δMin δMax : Hubs → ℝ) :
    IsClosed (priceBoxSet (Time := Time) δMin δMax) := by
  have heq : priceBoxSet (Time := Time) δMin δMax =
      ⋂ p : Hubs × Time,
        ({δ : EuclideanSpace ℝ (Hubs × Time) | δMin p.1 ≤ δ p} ∩
          {δ : EuclideanSpace ℝ (Hubs × Time) | δ p ≤ δMax p.1}) := by
    ext δ
    simp [Prod.forall]
  rw [heq]
  refine isClosed_iInter fun p ↦ ?_
  have hc : Continuous (fun δ : EuclideanSpace ℝ (Hubs × Time) ↦ δ p) :=
    PiLp.continuous_apply 2 (fun _ : Hubs × Time ↦ ℝ) p
  exact (isClosed_Ici.preimage hc).inter (isClosed_Iic.preimage hc)

/-- The admissible price set `priceBoxSet` is convex. -/
theorem convex_priceBoxSet {Hubs Time : Type*} (δMin δMax : Hubs → ℝ) :
    Convex ℝ (priceBoxSet (Time := Time) δMin δMax) := by
  have heq : priceBoxSet (Time := Time) δMin δMax =
      ⋂ p : Hubs × Time,
        ({δ : EuclideanSpace ℝ (Hubs × Time) | δMin p.1 ≤ δ p} ∩
          {δ : EuclideanSpace ℝ (Hubs × Time) | δ p ≤ δMax p.1}) := by
    ext δ
    simp [Prod.forall]
  rw [heq]
  refine convex_iInter fun p ↦ ?_
  let L : EuclideanSpace ℝ (Hubs × Time) →ₗ[ℝ] ℝ :=
    (LinearMap.proj p).comp (WithLp.linearEquiv 2 ℝ (Hubs × Time → ℝ)).toLinearMap
  exact ((convex_Ici (δMin p.1)).linear_preimage L).inter
    ((convex_Iic (δMax p.1)).linear_preimage L)

/-- `priceBoxSet` is nonempty whenever $\underline{\delta}_i \le \bar{\delta}_i$ for every hub
$i$. -/
theorem nonempty_priceBoxSet_of_le {Hubs Time : Type*} {δMin δMax : Hubs → ℝ}
    (hle : ∀ i, δMin i ≤ δMax i) :
    (priceBoxSet (Time := Time) δMin δMax).Nonempty :=
  ⟨WithLp.toLp 2 fun p ↦ δMin p.1, fun i _ ↦ ⟨le_rfl, hle i⟩⟩

end PriceAndCarrier

/-! ### 2. Follower Quadratic Model & Extended Indicator Objective (`eq:follower_qp`,
`eq:phi_i_definition`, `eq:follower_phi_i`) -/

section FollowerModel

variable {ι : Type*} [Fintype ι]

/-- Price-dependent convex quadratic objective of a single follower (`eq:follower_qp`):
$\frac{1}{2} z^\top Q z + q^\top z + \lambda^\top z$. -/
noncomputable def followerQPObj (Q : Matrix ι ι ℝ) (q lam z : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)) + q ⬝ᵥ z + lam ⬝ᵥ z

/-- Definitional unfolding of `followerQPObj`. -/
theorem followerQPObj_def (Q : Matrix ι ι ℝ) (q lam z : ι → ℝ) :
    followerQPObj Q q lam z = (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)) + q ⬝ᵥ z + lam ⬝ᵥ z := rfl

@[grind =]
theorem followerQPObj_apply (Q : Matrix ι ι ℝ) (q lam z : ι → ℝ) :
    followerQPObj Q q lam z = (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)) + q ⬝ᵥ z + lam ⬝ᵥ z := rfl

/-- Identification of `followerQPObj Q q lam` with `Optimization.qpObj Q (q + lam)`. -/
theorem followerQPObj_eq_qpObj (Q : Matrix ι ι ℝ) (q lam z : ι → ℝ) :
    followerQPObj Q q lam z = Optimization.qpObj Q (q + lam) z := by
  rw [followerQPObj_def, Optimization.qpObj_def, add_dotProduct]
  ring

private lemma euclidean_inner_eq_dot (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Inner-product splitting of `followerQPObj`:
$\mathrm{qpObj}(Q, q, z) + \langle z, \lambda \rangle$. -/
theorem followerQPObj_eq_qpObj_add_inner (Q : Matrix ι ι ℝ) (q lam z : ι → ℝ) :
    followerQPObj Q q lam z =
      Optimization.qpObj Q q z + ⟪WithLp.toLp 2 z, WithLp.toLp 2 lam⟫_ℝ := by
  rw [followerQPObj_def, Optimization.qpObj_def, euclidean_inner_eq_dot, dotProduct_comm lam z]
  ring

/-- Extended-real follower objective absorbing local feasibility constraints (`eq:phi_i_definition`,
`eq:generic_phi_definition`):
$\phi(z) = \frac{1}{2} z^\top Q z + q^\top z + I_{\mathcal{X}}(z)$. -/
noncomputable def phiExtended (Q : Matrix ι ι ℝ) (q : ι → ℝ) (X : Set (EuclideanSpace ℝ ι)) :
    EuclideanSpace ℝ ι → EReal :=
  extendedIndicatorCost (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q z.ofLp) X

/-- Definitional unfolding of `phiExtended`. -/
theorem phiExtended_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (X : Set (EuclideanSpace ℝ ι)) :
    phiExtended Q q X =
      extendedIndicatorCost (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q z.ofLp) X := rfl

@[simp, grind =]
theorem phiExtended_of_mem {Q : Matrix ι ι ℝ} {q : ι → ℝ} {X : Set (EuclideanSpace ℝ ι)}
    {z : EuclideanSpace ℝ ι} (hz : z ∈ X) :
    phiExtended Q q X z = (Optimization.qpObj Q q z.ofLp : EReal) :=
  VariationalAnalysis.extendedIndicatorCost_of_mem hz

@[simp, grind =]
theorem phiExtended_of_notMem {Q : Matrix ι ι ℝ} {q : ι → ℝ} {X : Set (EuclideanSpace ℝ ι)}
    {z : EuclideanSpace ℝ ι} (hz : z ∉ X) :
    phiExtended Q q X z = ⊤ :=
  VariationalAnalysis.extendedIndicatorCost_of_notMem hz

@[simp, grind .]
theorem phiExtended_ne_bot (Q : Matrix ι ι ℝ) (q : ι → ℝ) (X : Set (EuclideanSpace ℝ ι))
    (z : EuclideanSpace ℝ ι) : phiExtended Q q X z ≠ ⊥ :=
  VariationalAnalysis.extendedIndicatorCost_ne_bot _ _ z

@[simp, grind =]
theorem phiExtended_ne_top_iff {Q : Matrix ι ι ℝ} {q : ι → ℝ} {X : Set (EuclideanSpace ℝ ι)}
    {z : EuclideanSpace ℝ ι} : phiExtended Q q X z ≠ ⊤ ↔ z ∈ X :=
  VariationalAnalysis.extendedIndicatorCost_ne_top_iff

/-- For polyhedral `X = qpAffineFeasibleSet A b E d`, `phiExtended` agrees definitionally with
`VariationalAnalysis.qpExtendedObj`. -/
theorem phiExtended_qpAffineFeasibleSet_eq {κ₁ κ₂ : Type*} (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ) :
    phiExtended Q q (qpAffineFeasibleSet A b E d) = qpExtendedObj Q q A b E d := rfl

/-- When `X` is nonempty, closed, and convex and `Q` is positive semidefinite, `phiExtended Q q X`
belongs to $\Gamma_0(\mathbb{R}^\iota)$. -/
theorem inGamma0_phiExtended {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (q : ι → ℝ)
    {X : Set (EuclideanSpace ℝ ι)} (hX_ne : X.Nonempty) (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) :
    InGamma0 (phiExtended Q q X) := by
  have hconv : ConvexOn ℝ X (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q z.ofLp) := by
    refine ⟨hX_conv, fun x _ y _ a c ha hc hac ↦ ?_⟩
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using
      (Optimization.convexOn_qpObj_of_posSemidef hQ q).2 (Set.mem_univ x.ofLp)
        (Set.mem_univ y.ofLp) ha hc hac
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q q z.ofLp) X :=
    ((Optimization.continuous_qpObj Q q).comp (EuclideanSpace.equiv ι ℝ).continuous).continuousOn
  rw [phiExtended_def]
  exact VariationalAnalysis.inGamma0_extendedIndicatorCost hX_ne hX_cl hconv hcont

end FollowerModel

/-! ### 3. Standing Assumptions and Exact Fenchel--Young Reformulation
(`subsec:standing_assumptions`, `thm:fy_exact`) -/

section StandingAssumptionsAndExactness

/-- **Assumption (i) (Convex price-response structure)** (`ass:convex_price_response`): for each
hub $i \in \mathcal{H}$, $\mathcal{X}_i$ is nonempty, closed, and convex, and $Q_i \in
\mathbb{S}_+^{n_i}$. (Affine price entry is carried by `lam : (i : Hubs) → Delta →ᴬ[ℝ]
EuclideanSpace ℝ (Idx i)`, and $\phi_i \in \Gamma_0$ is derived via `inGamma0_phiExtended`.) -/
def IsConvexPriceResponse {Hubs : Type*} {Idx : Hubs → Type*}
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))) : Prop :=
  ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) ∧ (Q i).PosSemidef

theorem isConvexPriceResponse_def {Hubs : Type*} {Idx : Hubs → Type*}
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))) :
    IsConvexPriceResponse Q X =
      (∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) ∧ (Q i).PosSemidef) := rfl

@[simp, grind =]
theorem isConvexPriceResponse_iff {Hubs : Type*} {Idx : Hubs → Type*}
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} :
    IsConvexPriceResponse Q X ↔
      ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) ∧ (Q i).PosSemidef := Iff.rfl

theorem IsConvexPriceResponse.inGamma0 {Hubs : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} (q : (i : Hubs) → Idx i → ℝ)
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h : IsConvexPriceResponse Q X) (i : Hubs) :
    InGamma0 (phiExtended (Q i) (q i) (X i)) :=
  inGamma0_phiExtended (h i).2.2.2 (q i) (h i).1 (h i).2.1 (h i).2.2.1

/-- **Assumption (ii) (Well-posed follower response)** (`ass:wellposed`): for every admissible
price $\delta \in \mathcal{D}$ and every hub $i$, the follower QP `eq:follower_qp` has at least
one optimal solution. -/
def IsWellPosedFollower {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta) : Prop :=
  ∀ δ ∈ D, ∀ i, ∃ x_i ∈ X i,
    IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
      followerQPObj (Q i) (q i) (lam i δ).ofLp z.ofLp) (X i) x_i

theorem isWellPosedFollower_def {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta) :
    IsWellPosedFollower Q q X lam D =
      (∀ δ ∈ D, ∀ i, ∃ x_i ∈ X i,
        IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
          followerQPObj (Q i) (q i) (lam i δ).ofLp z.ofLp) (X i) x_i) := rfl

@[simp, grind =]
theorem isWellPosedFollower_iff {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta} :
    IsWellPosedFollower Q q X lam D ↔
      ∀ δ ∈ D, ∀ i, ∃ x_i ∈ X i,
        IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
          followerQPObj (Q i) (q i) (lam i δ).ofLp z.ofLp) (X i) x_i := Iff.rfl

/-- **Automatic well-posedness for positive definite polyhedral followers**: if each `Q i` is
positive definite and each `X i = qpAffineFeasibleSet (A i) (b i) (E i) (d i)` is nonempty,
then `IsWellPosedFollower` holds without extra hypotheses. -/
theorem wellPosedFollower_of_posDef {Hubs Delta : Type*} {Idx : Hubs → Type*}
    {κ₁ κ₂ : Hubs → Type*} [∀ i, Fintype (Idx i)] [∀ i, Finite (κ₁ i)]
    [∀ i, Finite (κ₂ i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    (hQ : ∀ i, (Q i).PosDef) (q : (i : Hubs) → Idx i → ℝ)
    (A : (i : Hubs) → Matrix (κ₁ i) (Idx i) ℝ) (b : (i : Hubs) → κ₁ i → ℝ)
    (E : (i : Hubs) → Matrix (κ₂ i) (Idx i) ℝ) (d : (i : Hubs) → κ₂ i → ℝ)
    (hne : ∀ i, (qpAffineFeasibleSet (A i) (b i) (E i) (d i)).Nonempty)
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta) :
    IsWellPosedFollower Q q (fun i ↦ qpAffineFeasibleSet (A i) (b i) (E i) (d i)) lam D := by
  intro δ _ i
  have : Fintype (κ₁ i) := Fintype.ofFinite (κ₁ i)
  have : Fintype (κ₂ i) := Fintype.ofFinite (κ₂ i)
  obtain ⟨z₀, hz₀⟩ := hne i
  have hfeas : ∃ p₀ : Idx i → ℝ,
      Optimization.IsQPFeasible (VariationalAnalysis.qpAffineInequalityMatrix (A i) (E i))
        (VariationalAnalysis.qpAffineInequalityRhs (b i) (d i)) p₀ :=
    ⟨z₀.ofLp, (VariationalAnalysis.isQPAffineFeasible_iff_isQPFeasible _ _ _ _ _).1 hz₀⟩
  obtain ⟨xStar, hxStar⟩ :=
    Optimization.exists_isQPPrimalOpt_of_posDef (hQ i) (q i + (lam i δ).ofLp)
      (VariationalAnalysis.qpAffineInequalityMatrix (A i) (E i))
      (VariationalAnalysis.qpAffineInequalityRhs (b i) (d i)) hfeas
  rw [Optimization.isQPPrimalOpt_iff] at hxStar
  refine ⟨WithLp.toLp 2 xStar,
    (VariationalAnalysis.isQPAffineFeasible_iff_isQPFeasible _ _ _ _ _).2 hxStar.1,
    fun w hw ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, followerQPObj_eq_qpObj]
  exact hxStar.2 w.ofLp ((VariationalAnalysis.isQPAffineFeasible_iff_isQPFeasible _ _ _ _ _).1 hw)

/-- **Assumption (iii) (Convex leader feasible set and objective)** (`ass:leader_convex`):
$\mathcal{D}$ is nonempty, closed, and convex, and the leader objective $F$ is globally convex
in the explicit joint decision variables $(x, \delta)$. -/
def IsLeaderConvex {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [NormedAddCommGroup Delta] [InnerProductSpace ℝ Delta]
    (D : Set Delta) (F : HubResponseSpace Hubs Idx → Delta → ℝ) : Prop :=
  D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
    ConvexOn ℝ Set.univ (fun p : WithLp 2 (HubResponseSpace Hubs Idx × Delta) ↦ F p.fst p.snd)

theorem isLeaderConvex_def {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [NormedAddCommGroup Delta] [InnerProductSpace ℝ Delta]
    (D : Set Delta) (F : HubResponseSpace Hubs Idx → Delta → ℝ) :
    IsLeaderConvex D F =
      (D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
        ConvexOn ℝ Set.univ
          (fun p : WithLp 2 (HubResponseSpace Hubs Idx × Delta) ↦ F p.fst p.snd)) := rfl

@[simp, grind =]
theorem isLeaderConvex_iff {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [NormedAddCommGroup Delta] [InnerProductSpace ℝ Delta]
    {D : Set Delta} {F : HubResponseSpace Hubs Idx → Delta → ℝ} :
    IsLeaderConvex D F ↔
      D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
        ConvexOn ℝ Set.univ
          (fun p : WithLp 2 (HubResponseSpace Hubs Idx × Delta) ↦ F p.fst p.snd) := Iff.rfl

/-- **Assumption (iv) (Conjugate regularity)** (`ass:conjugate_regular`): for each hub $i$ and
admissible price $\delta \in \mathcal{D}$, the convex conjugate $\phi_i^*(-\lambda_i(\delta))$ is
finite (not $+\infty$; it is never $-\infty$ since $\phi_i$ is proper). -/
def IsConjugateRegular {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta) : Prop :=
  ∀ δ ∈ D, ∀ i, fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
    (phiExtended (Q i) (q i) (X i)) (-lam i δ) ≠ ⊤

theorem isConjugateRegular_def {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta) :
    IsConjugateRegular Q q X lam D =
      (∀ δ ∈ D, ∀ i, fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
        (phiExtended (Q i) (q i) (X i)) (-lam i δ) ≠ ⊤) := rfl

@[simp, grind =]
theorem isConjugateRegular_iff {Hubs Delta : Type*} {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta} :
    IsConjugateRegular Q q X lam D ↔
      ∀ δ ∈ D, ∀ i, fenchelConjugate (innerₗ (EuclideanSpace ℝ (Idx i)))
        (phiExtended (Q i) (q i) (X i)) (-lam i δ) ≠ ⊤ := Iff.rfl

/-- Combined standing assumptions (i)--(iv) (`subsec:standing_assumptions`). -/
def StandingAssumptions {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta] [InnerProductSpace ℝ Delta]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) : Prop :=
  IsConvexPriceResponse Q X ∧ IsWellPosedFollower Q q X lam D ∧
    IsLeaderConvex D F ∧ IsConjugateRegular Q q X lam D

theorem standingAssumptions_def {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta] [InnerProductSpace ℝ Delta]
    (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ) (q : (i : Hubs) → Idx i → ℝ)
    (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) :
    StandingAssumptions Q q X lam D F =
      (IsConvexPriceResponse Q X ∧ IsWellPosedFollower Q q X lam D ∧
        IsLeaderConvex D F ∧ IsConjugateRegular Q q X lam D) := rfl

@[simp, grind =]
theorem standingAssumptions_iff {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] [NormedAddCommGroup Delta] [InnerProductSpace ℝ Delta]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    {F : HubResponseSpace Hubs Idx → Delta → ℝ} :
    StandingAssumptions Q q X lam D F ↔
      IsConvexPriceResponse Q X ∧ IsWellPosedFollower Q q X lam D ∧
        IsLeaderConvex D F ∧ IsConjugateRegular Q q X lam D := Iff.rfl

/-- **Three-way Fenchel--Young optimality equivalence (`thm:fy_exact`, `eq:fy_equal_i`)**:
under Assumption (i), for any hub $i$, candidate schedule $x_i$, and price coefficient
$\lambda_i$, the following three statements are equivalent:
1. $x_i \in \mathcal{X}_i$ and $x_i$ globally minimizes the follower QP over $\mathcal{X}_i$;
2. $-\lambda_i \in \partial \phi_i(x_i)$;
3. $D_{\phi_i}(x_i, -\lambda_i) = 0$. -/
theorem tfae_follower_optimality {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (q : ι → ℝ) {X : Set (EuclideanSpace ℝ ι)} (hX_ne : X.Nonempty) (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) (x : EuclideanSpace ℝ ι) (lam : EuclideanSpace ℝ ι) :
    List.TFAE
      [x ∈ X ∧ IsMinOn (fun z : EuclideanSpace ℝ ι ↦ followerQPObj Q q lam.ofLp z.ofLp) X x,
       -lam ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) (phiExtended Q q X) x,
       fenchelYoungGap (innerₗ (EuclideanSpace ℝ ι)) (phiExtended Q q X) x (-lam) = 0] := by
  have hprop : IsProperPotential (phiExtended Q q X) :=
    (inGamma0_phiExtended hQ q hX_ne hX_cl hX_conv).isProperPotential
  have hbridge : (x ∈ X ∧
      IsMinOn (fun z : EuclideanSpace ℝ ι ↦ followerQPObj Q q lam.ofLp z.ofLp) X x) ↔
      IsMinOn (fun z ↦ phiExtended Q q X z +
        ((innerₗ (EuclideanSpace ℝ ι) z lam : ℝ) : EReal)) Set.univ x := by
    have heq : (fun z : EuclideanSpace ℝ ι ↦ followerQPObj Q q lam.ofLp z.ofLp) =
        fun z : EuclideanSpace ℝ ι ↦
          Optimization.qpObj Q q z.ofLp + innerₗ (EuclideanSpace ℝ ι) z lam := by
      ext z
      rw [followerQPObj_eq_qpObj_add_inner, innerₗ_apply_apply]
    rw [heq, phiExtended_def]
    exact (VariationalAnalysis.isMinOn_extendedIndicatorCost_add_pairing_iff
      (innerₗ (EuclideanSpace ℝ ι)) (fun z ↦ Optimization.qpObj Q q z.ofLp) hX_ne x lam).symm
  have htfae := VariationalAnalysis.tfae_isMinOn_add_pairing (innerₗ (EuclideanSpace ℝ ι))
    hprop x lam
  refine List.tfae_of_forall (b := -lam ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι))
    (phiExtended Q q X) x) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hbridge.trans (htfae.out 1 2)
  · exact Iff.rfl
  · exact (htfae.out 3 2)

/-- Explicit scalar equation form (`eq:fy_equal_i`) of `fenchelYoungGap ... x (-lam) = 0` for
feasible $x \in \mathcal{X}$:
$\phi(x) + \phi^*(-\lambda) + \lambda^\top x = 0$. -/
theorem fenchelYoungGap_neg_eq_zero_iff_sum_eq_zero {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (q : ι → ℝ) (X : Set (EuclideanSpace ℝ ι))
    (x lam : EuclideanSpace ℝ ι) :
    fenchelYoungGap (innerₗ (EuclideanSpace ℝ ι)) (phiExtended Q q X) x (-lam) = 0 ↔
      phiExtended Q q X x +
          fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (phiExtended Q q X) (-lam) +
          ((lam.ofLp ⬝ᵥ x.ofLp : ℝ) : EReal) = 0 := by
  rw [VariationalAnalysis.fenchelYoungGap_eq_zero_iff_add_fenchelConjugate_eq,
    innerₗ_apply_apply, euclidean_inner_eq_dot, WithLp.ofLp_neg, dotProduct_neg,
    EReal.coe_neg, dotProduct_comm x.ofLp lam.ofLp]
  generalize phiExtended Q q X x +
      fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (phiExtended Q q X) (-lam) = S
  cases S <;> simp [← EReal.coe_neg, ← EReal.coe_add, eq_neg_iff_add_eq_zero]

/-- Well-posedness automatically implies conjugate regularity `IsConjugateRegular` (`ass:wellposed`
$\implies$ `ass:conjugate_regular`). -/
theorem isConjugateRegular_of_wellPosed {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    (h1 : IsConvexPriceResponse Q X) (h2 : IsWellPosedFollower Q q X lam D) :
    IsConjugateRegular Q q X lam D := by
  intro δ hδ i
  obtain ⟨x_i, hx_i, hmin⟩ := h2 δ hδ i
  have hiff :
      (x_i ∈ X i ∧ IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
          followerQPObj (Q i) (q i) (lam i δ).ofLp z.ofLp) (X i) x_i) ↔
        -lam i δ ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Idx i)))
          (phiExtended (Q i) (q i) (X i)) x_i :=
    (tfae_follower_optimality (h1 i).2.2.2 (q i) (h1 i).1 (h1 i).2.1 (h1 i).2.2.1 x_i
      (lam i δ)).out 1 2
  exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Idx i))) (hiff.1 ⟨hx_i, hmin⟩)

/-- Bilevel feasibility of $(x, \delta)$ for `eq:bilevel_pricing`: $\delta \in \mathcal{D}$ and
each $x_i$ solves hub $i$'s follower QP at price coefficient $\lambda_i(\delta)$. -/
def IsBilevelFeasible {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) : Prop :=
  δ ∈ D ∧ ∀ i, x i ∈ X i ∧
    IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
      followerQPObj (Q i) (q i) (lam i δ).ofLp z.ofLp) (X i) (x i)

theorem isBilevelFeasible_def {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    IsBilevelFeasible Q q X lam D x δ =
      (δ ∈ D ∧ ∀ i, x i ∈ X i ∧
        IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
          followerQPObj (Q i) (q i) (lam i δ).ofLp z.ofLp) (X i) (x i)) := rfl

@[simp, grind =]
theorem isBilevelFeasible_iff {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    {x : HubResponseSpace Hubs Idx} {δ : Delta} :
    IsBilevelFeasible Q q X lam D x δ ↔
      δ ∈ D ∧ ∀ i, x i ∈ X i ∧
        IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
          followerQPObj (Q i) (q i) (lam i δ).ofLp z.ofLp) (X i) (x i) := Iff.rfl

/-- Single-level Fenchel--Young feasibility of $(x, \delta)$ for `eq:single_level_fy_exact`:
$\delta \in \mathcal{D}$ and $D_{\phi_i}(x_i, -\lambda_i(\delta)) = 0$ for all $i$. -/
def IsSingleLevelFYFeasible {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) : Prop :=
  δ ∈ D ∧ ∀ i,
    fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ) = 0

theorem isSingleLevelFYFeasible_def {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    IsSingleLevelFYFeasible Q q X lam D x δ =
      (δ ∈ D ∧ ∀ i,
        fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
          (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ) = 0) := rfl

@[simp, grind =]
theorem isSingleLevelFYFeasible_iff {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    {x : HubResponseSpace Hubs Idx} {δ : Delta} :
    IsSingleLevelFYFeasible Q q X lam D x δ ↔
      δ ∈ D ∧ ∀ i,
        fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
          (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ) = 0 := Iff.rfl

/-- **Exact feasible-set equivalence (`thm:fy_exact`)**: under Assumption (i), $(x, \delta)$ is
bilevel feasible for `eq:bilevel_pricing` if and only if $(x, \delta)$ is feasible for the
single-level zero-gap formulation `eq:single_level_fy_exact`. -/
theorem isBilevelFeasible_iff_isSingleLevelFYFeasible {Hubs Delta : Type*}
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (q : (i : Hubs) → Idx i → ℝ) (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (D : Set Delta) (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    IsBilevelFeasible Q q X lam D x δ ↔ IsSingleLevelFYFeasible Q q X lam D x δ :=
  and_congr_right fun _ ↦ forall_congr' fun i ↦
    (tfae_follower_optimality (h1 i).2.2.2 (q i) (h1 i).1 (h1 i).2.1 (h1 i).2.2.1
      (x i) (lam i δ)).out 1 3

/-- Global optimality of $(x^*, \delta^*)$ in the optimistic bilevel program `eq:bilevel_pricing`.
-/
def IsBilevelOpt {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ)
    (xStar : HubResponseSpace Hubs Idx) (δStar : Delta) : Prop :=
  IsBilevelFeasible Q q X lam D xStar δStar ∧
    ∀ x δ, IsBilevelFeasible Q q X lam D x δ → F xStar δStar ≤ F x δ

/-- Global optimality of $(x^*, \delta^*)$ in the single-level Fenchel--Young reformulation
`eq:single_level_fy_exact`. -/
def IsSingleLevelFYOpt {Hubs Delta : Type*} {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ)
    (xStar : HubResponseSpace Hubs Idx) (δStar : Delta) : Prop :=
  IsSingleLevelFYFeasible Q q X lam D xStar δStar ∧
    ∀ x δ, IsSingleLevelFYFeasible Q q X lam D x δ → F xStar δStar ≤ F x δ

/-- **Exact bilevel-to-single-level equivalence (`thm:fy_exact`, `eq:bilevel_pricing` $\iff$
`eq:single_level_fy_exact`)**: under Assumption (i), $(x^*, \delta^*)$ is optimal for the
bilevel pricing problem `eq:bilevel_pricing` if and only if it is optimal for the single-level
zero-gap problem `eq:single_level_fy_exact`. -/
theorem isBilevelOpt_iff_isSingleLevelFYOpt {Hubs Delta : Type*}
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (q : (i : Hubs) → Idx i → ℝ) (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (D : Set Delta) (F : HubResponseSpace Hubs Idx → Delta → ℝ)
    (xStar : HubResponseSpace Hubs Idx) (δStar : Delta) :
    IsBilevelOpt Q q X lam D F xStar δStar ↔ IsSingleLevelFYOpt Q q X lam D F xStar δStar := by
  have hiff := isBilevelFeasible_iff_isSingleLevelFYFeasible h1 q lam D
  exact and_congr (hiff xStar δStar)
    (forall₂_congr fun x δ ↦ imp_congr_left (hiff x δ))

/-- **Unique selected-response equivalence**: when each `Q i` is symmetric and strictly positive
definite along `(affineSpan ℝ (X i)).direction` and `resp` gives an optimal follower best
response on $\mathcal{D}$, that response is unique and $\delta^*$ minimizes
$F(\mathrm{resp}(\delta), \delta)$ over $\mathcal{D}$ if and only if
$(\mathrm{resp}(\delta^*), \delta^*)$ solves `eq:single_level_fy_exact`. -/
theorem isBilevelOpt_unique_iff_isSingleLevelFYOpt {Hubs Delta : Type*}
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (hSymm : ∀ i, (Q i).IsSymm)
    (hDir : ∀ i, ∀ v ∈ (affineSpan ℝ (X i)).direction,
      v ≠ 0 → 0 < v.ofLp ⬝ᵥ ((Q i) *ᵥ v.ofLp))
    (q : (i : Hubs) → Idx i → ℝ) (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (D : Set Delta) (F : HubResponseSpace Hubs Idx → Delta → ℝ)
    (resp : Delta → HubResponseSpace Hubs Idx)
    (hresp : ∀ δ ∈ D, IsBilevelFeasible Q q X lam D (resp δ) δ)
    {δStar : Delta} (hδ : δStar ∈ D) :
    IsMinOn (fun δ ↦ F (resp δ) δ) D δStar ↔
      IsSingleLevelFYOpt Q q X lam D F (resp δStar) δStar := by
  rw [← isBilevelOpt_iff_isSingleLevelFYOpt h1 q lam D F]
  have huniq : ∀ {x : HubResponseSpace Hubs Idx} {δ : Delta},
      IsBilevelFeasible Q q X lam D x δ → x = resp δ := by
    intro x δ ⟨hδD, hx⟩
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    have hx_i := hx i
    have hr_i := (hresp δ hδD).2 i
    have heq_min : ∀ z : EuclideanSpace ℝ (Idx i),
        followerQPObj (Q i) (q i) (lam i δ).ofLp z.ofLp =
          Optimization.qpObj (Q i) (q i + (lam i δ).ofLp) z.ofLp :=
      fun z ↦ followerQPObj_eq_qpObj _ _ _ z.ofLp
    have hx_opt : IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
        Optimization.qpObj (Q i) (q i + (lam i δ).ofLp) z.ofLp) (X i) (x i) := by
      simpa only [heq_min] using hx_i.2
    have hr_opt : IsMinOn (fun z : EuclideanSpace ℝ (Idx i) ↦
        Optimization.qpObj (Q i) (q i + (lam i δ).ofLp) z.ofLp) (X i) ((resp δ) i) := by
      simpa only [heq_min] using hr_i.2
    exact VariationalAnalysis.eq_of_isMinOn_qpObj_of_posDef_direction (h1 i).2.2.1 (hSymm i)
      (hDir i) hx_i.1 hr_i.1 hx_opt hr_opt
  constructor
  · intro hmin
    refine ⟨hresp δStar hδ, fun x δ hxfeas ↦ ?_⟩
    rw [huniq hxfeas]
    exact hmin hxfeas.1
  · rintro ⟨_, hopt⟩ δ hδD
    exact hopt (resp δ) δ (hresp δ hδD)

/-- **Tikhonov regularization (`subsec:quadratic_prototype`, `ass:wellposed`)**: adding
$\frac{\varepsilon}{2}\|z\|_2^2$ ($\varepsilon > 0$) to a positive semidefinite polyhedral QP
yields a positive definite Hessian `Q + ε • 1` and a unique optimal follower response for every
price coefficient $\lambda$. -/
theorem tikhonov_unique_follower_opt {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ₁] [Finite κ₂] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {ε : ℝ} (hε : 0 < ε)
    (q : ι → ℝ) (A : Matrix κ₁ ι ℝ) (b : κ₁ → ℝ) (E : Matrix κ₂ ι ℝ) (d : κ₂ → ℝ)
    (hne : (qpAffineFeasibleSet A b E d).Nonempty) (lam : EuclideanSpace ℝ ι) :
    (Q + ε • (1 : Matrix ι ι ℝ)).PosDef ∧
      ∃! xStar : EuclideanSpace ℝ ι, xStar ∈ qpAffineFeasibleSet A b E d ∧
        IsMinOn (fun z : EuclideanSpace ℝ ι ↦
          followerQPObj (Q + ε • 1) q lam.ofLp z.ofLp) (qpAffineFeasibleSet A b E d) xStar := by
  have : Fintype κ₁ := Fintype.ofFinite κ₁
  have : Fintype κ₂ := Fintype.ofFinite κ₂
  have hQε : (Q + ε • (1 : Matrix ι ι ℝ)).PosDef :=
    VariationalAnalysis.posDef_add_smul_one_of_posSemidef hQ hε
  refine ⟨hQε, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hne
  have hfeas : ∃ p₀ : ι → ℝ,
      Optimization.IsQPFeasible (VariationalAnalysis.qpAffineInequalityMatrix A E)
        (VariationalAnalysis.qpAffineInequalityRhs b d) p₀ :=
    ⟨z₀.ofLp, (VariationalAnalysis.isQPAffineFeasible_iff_isQPFeasible _ _ _ _ _).1 hz₀⟩
  obtain ⟨x₀, hx₀⟩ :=
    Optimization.existsUnique_isQPPrimalOpt_of_posDef hQε (q + lam.ofLp)
      (VariationalAnalysis.qpAffineInequalityMatrix A E)
      (VariationalAnalysis.qpAffineInequalityRhs b d) hfeas
  refine ⟨WithLp.toLp 2 x₀, ?_, fun y hy ↦ ?_⟩
  · have hopt : Optimization.IsQPPrimalOpt (Q + ε • 1) (q + lam.ofLp)
        (VariationalAnalysis.qpAffineInequalityMatrix A E)
        (VariationalAnalysis.qpAffineInequalityRhs b d) x₀ := hx₀.1
    rw [Optimization.isQPPrimalOpt_iff] at hopt
    refine ⟨(VariationalAnalysis.isQPAffineFeasible_iff_isQPFeasible _ _ _ _ _).2 hopt.1,
      fun w hw ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, followerQPObj_eq_qpObj]
    exact hopt.2 w.ofLp ((VariationalAnalysis.isQPAffineFeasible_iff_isQPFeasible _ _ _ _ _).1 hw)
  · have hy_opt : Optimization.IsQPPrimalOpt (Q + ε • 1) (q + lam.ofLp)
        (VariationalAnalysis.qpAffineInequalityMatrix A E)
        (VariationalAnalysis.qpAffineInequalityRhs b d) y.ofLp := by
      rw [Optimization.isQPPrimalOpt_iff]
      refine ⟨(VariationalAnalysis.isQPAffineFeasible_iff_isQPFeasible _ _ _ _ _).1 hy.1,
        fun w hw ↦ ?_⟩
      have hle := hy.2 ((VariationalAnalysis.isQPAffineFeasible_iff_isQPFeasible _ _ _ _ _).2 hw)
      simp only [Set.mem_ofPred_eq, followerQPObj_eq_qpObj] at hle
      exact hle
    exact WithLp.ofLp_injective 2 (hx₀.2 y.ofLp hy_opt)

end StandingAssumptionsAndExactness

/-! ### 4. Conjugate Dual, KKT Equivalence, LP Case, and Nonconvexity (`eq:conjugate_qp_dual`,
`eq:kkt_system`) -/

section DualKKTAndWitnesses

/-- **Conjugate evaluation for quadratic-polyhedral followers (`eq:conjugate_qp_dual`)**:
when $Q \in \mathbb{S}_{++}^n$ and $\mathcal{X} = \{z : A z \le b,\ E z = d\}$ is nonempty,
$\phi^*(y)$ is attained by a convex dual minimizer $(\mu^*, \nu^*)$ with $\mu^* \ge 0$, and the
dual objective is jointly convex in $(y, \mu, \nu)$. -/
theorem conjugate_qp_dual_eq_attained {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [Fintype κ₂] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ}
    (hne : (qpAffineFeasibleSet A b E d).Nonempty) (y : EuclideanSpace ℝ ι) :
    (∃ (μStar : κ₁ → ℝ) (νStar : κ₂ → ℝ),
      (∀ i, 0 ≤ μStar i) ∧
      fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (phiExtended Q q (qpAffineFeasibleSet A b E d)) y =
        (qpConjugateDualObj Q q A b E d y.ofLp μStar νStar : EReal) ∧
      IsMinOn (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
          qpConjugateDualObj Q q A b E d y.ofLp p.1 p.2)
        ({μ | ∀ i, 0 ≤ μ i} ×ˢ Set.univ) (μStar, νStar)) ∧
      ConvexOn ℝ Set.univ (fun p : (ι → ℝ) × (κ₁ → ℝ) × (κ₂ → ℝ) ↦
        qpConjugateDualObj Q q A b E d p.1 p.2.1 p.2.2) :=
  ⟨VariationalAnalysis.fenchelConjugate_qpExtendedObj_eq_attained hQ q hne y,
    VariationalAnalysis.convexOn_qpConjugateDualObj hQ.posSemidef q A b E d⟩

/-- **Fenchel--Young gap equivalence to the conventional KKT system (`eq:kkt_system`)**:
for a polyhedral follower $\mathcal{X} = \{z : A z \le b,\ E z = d\}$ with $Q \succeq 0$,
$D_\phi(x, -\lambda) = 0$ holds if and only if there exist multipliers $\mu \ge 0$ and $\nu$
satisfying primal feasibility `eq:kkt_primal`, stationarity $Q x + q + \lambda + A^\top \mu +
E^\top \nu = 0$ `eq:kkt_stationarity`, and complementarity $\mu_i((Ax)_i - b_i) = 0$
`eq:kkt_complementarity`. -/
theorem fenchelYoungGap_eq_zero_iff_exists_kkt {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (q : ι → ℝ)
    {A : Matrix κ₁ ι ℝ} {b : κ₁ → ℝ} {E : Matrix κ₂ ι ℝ} {d : κ₂ → ℝ}
    (hne : (qpAffineFeasibleSet A b E d).Nonempty) (x lam : EuclideanSpace ℝ ι) :
    fenchelYoungGap (innerₗ (EuclideanSpace ℝ ι))
        (phiExtended Q q (qpAffineFeasibleSet A b E d)) x (-lam) = 0 ↔
      ∃ (μ : κ₁ → ℝ) (ν : κ₂ → ℝ),
        IsQPAffineFeasible A b E d x.ofLp ∧
        Q *ᵥ x.ofLp + (q + lam.ofLp) + Aᵀ *ᵥ μ + Eᵀ *ᵥ ν = 0 ∧
        (∀ i, 0 ≤ μ i) ∧
        (∀ i, μ i * ((A *ᵥ x.ofLp) i - b i) = 0) := by
  have hX_cl := VariationalAnalysis.isClosed_qpAffineFeasibleSet A b E d
  have hX_conv := VariationalAnalysis.convex_qpAffineFeasibleSet A b E d
  have htfae :
      (x ∈ qpAffineFeasibleSet A b E d ∧
        IsMinOn (fun z : EuclideanSpace ℝ ι ↦ followerQPObj Q q lam.ofLp z.ofLp)
          (qpAffineFeasibleSet A b E d) x) ↔
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ ι))
        (phiExtended Q q (qpAffineFeasibleSet A b E d)) x (-lam) = 0 :=
    (tfae_follower_optimality hQ q hne hX_cl hX_conv x lam).out 1 3
  rw [← htfae]
  have hopt_iff :
      (x ∈ qpAffineFeasibleSet A b E d ∧
        IsMinOn (fun z : EuclideanSpace ℝ ι ↦ followerQPObj Q q lam.ofLp z.ofLp)
          (qpAffineFeasibleSet A b E d) x) ↔
      (x ∈ qpAffineFeasibleSet A b E d ∧
        IsMinOn (fun z : EuclideanSpace ℝ ι ↦ Optimization.qpObj Q (q + lam.ofLp) z.ofLp)
          (qpAffineFeasibleSet A b E d) x) := by
    simp only [followerQPObj_eq_qpObj]
  rw [hopt_iff, VariationalAnalysis.isMinOn_qpObj_qpAffineFeasibleSet_iff_exists_isQPAffineKKT
    hQ (q + lam.ofLp) A b E d x]
  constructor <;> rintro ⟨μ, ν, h⟩
  · exact ⟨μ, ν, h.feasible, h.stationarity, h.ineq_nonneg, h.comp_slack⟩
  · exact ⟨μ, ν, h.1, h.2.2.1, h.2.2.2, h.2.1⟩

/-- **Linear-program follower (`Q = 0`, `subsec:quadratic_prototype`, `ass:wellposed`)**:
when $Q = 0$ and $\lambda = 0$, the exact Fenchel--Young reformulation remains valid while optimal
follower responses need not be unique. -/
theorem exists_lp_nonunique_follower_witness :
    ∃ (q : Fin 1 → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ)
      (E : Matrix Empty (Fin 1) ℝ) (d : Empty → ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 1)),
      x₁ ≠ x₂ ∧
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (phiExtended (0 : Matrix (Fin 1) (Fin 1) ℝ) q (qpAffineFeasibleSet A b E d)) x₁ 0 = 0 ∧
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (phiExtended (0 : Matrix (Fin 1) (Fin 1) ℝ) q (qpAffineFeasibleSet A b E d)) x₂ 0 = 0 := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let E : Matrix Empty (Fin 1) ℝ := 0
  let d : Empty → ℝ := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hx₁ : x₁ ∈ qpAffineFeasibleSet A b E d := by
    refine ⟨fun i ↦ ?_, funext fun e ↦ Empty.elim e⟩
    fin_cases i <;> simp [A, b, x₁, mulVec, dotProduct]
  have hx₂ : x₂ ∈ qpAffineFeasibleSet A b E d := by
    refine ⟨fun i ↦ ?_, funext fun e ↦ Empty.elim e⟩
    fin_cases i <;> simp [A, b, x₂, mulVec, dotProduct]
  have hQ0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosSemidef.zero
  have hX_cl := VariationalAnalysis.isClosed_qpAffineFeasibleSet A b E d
  have hX_conv := VariationalAnalysis.convex_qpAffineFeasibleSet A b E d
  have htfae₁ :
      (x₁ ∈ qpAffineFeasibleSet A b E d ∧
        IsMinOn (fun z : EuclideanSpace ℝ (Fin 1) ↦
          followerQPObj (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : EuclideanSpace ℝ (Fin 1)).ofLp z.ofLp)
          (qpAffineFeasibleSet A b E d) x₁) ↔
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (phiExtended (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (qpAffineFeasibleSet A b E d)) x₁ (-0) = 0 :=
    (tfae_follower_optimality hQ0 (0 : Fin 1 → ℝ) ⟨x₁, hx₁⟩ hX_cl hX_conv x₁ 0).out 1 3
  have htfae₂ :
      (x₂ ∈ qpAffineFeasibleSet A b E d ∧
        IsMinOn (fun z : EuclideanSpace ℝ (Fin 1) ↦
          followerQPObj (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : EuclideanSpace ℝ (Fin 1)).ofLp z.ofLp)
          (qpAffineFeasibleSet A b E d) x₂) ↔
      fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (phiExtended (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (qpAffineFeasibleSet A b E d)) x₂ (-0) = 0 :=
    (tfae_follower_optimality hQ0 (0 : Fin 1 → ℝ) ⟨x₁, hx₁⟩ hX_cl hX_conv x₂ 0).out 1 3
  have hmin₁ : IsMinOn (fun z : EuclideanSpace ℝ (Fin 1) ↦
      followerQPObj (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : Fin 1 → ℝ) z.ofLp)
      (qpAffineFeasibleSet A b E d) x₁ := fun _ _ ↦ by
    simp [followerQPObj_def]
  have hmin₂ : IsMinOn (fun z : EuclideanSpace ℝ (Fin 1) ↦
      followerQPObj (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : Fin 1 → ℝ) z.ofLp)
      (qpAffineFeasibleSet A b E d) x₂ := fun _ _ ↦ by
    simp [followerQPObj_def]
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    simp [x₁, x₂] at h0
  refine ⟨0, A, b, E, d, x₁, x₂, hne, ?_, ?_⟩
  · simpa using htfae₁.1 ⟨hx₁, by simpa using hmin₁⟩
  · simpa using htfae₂.1 ⟨hx₂, by simpa using hmin₂⟩

/-- **Exactness and nonconvexity witness (Remarks `L571-573` & `L761-763`)**: even when the
follower Hessian is positive definite (`Q = 1`), the feasible sets `X` and `D` are nonempty convex
polyhedra, `lam` is linear, and the leader objective `F(x, δ) = ‖x‖^2 + ‖δ‖^2` is jointly convex
and satisfies all standing assumptions, the single-level Fenchel--Young feasible set
`{(x, δ) : IsSingleLevelFYFeasible ... x δ}` is **not** convex. -/
theorem exists_jointlyConvex_leader_nonconvex_fy_feasible_set :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (q : Fin 1 → ℝ)
      (X : Set (EuclideanSpace ℝ (Fin 1)))
      (D : Set (EuclideanSpace ℝ (Fin 1)))
      (lam : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 1))
      (F : HubResponseSpace Unit (fun _ ↦ Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x₁ x₂ : HubResponseSpace Unit (fun _ ↦ Fin 1))
      (δ₁ δ₂ : EuclideanSpace ℝ (Fin 1)),
      Q.PosDef ∧
      StandingAssumptions (fun _ : Unit ↦ Q) (fun _ ↦ q) (fun _ ↦ X) (fun _ ↦ lam) D F ∧
      IsSingleLevelFYFeasible (fun _ : Unit ↦ Q) (fun _ ↦ q) (fun _ ↦ X) (fun _ ↦ lam) D x₁ δ₁ ∧
      IsSingleLevelFYFeasible (fun _ : Unit ↦ Q) (fun _ ↦ q) (fun _ ↦ X) (fun _ ↦ lam) D x₂ δ₂ ∧
      ¬ IsSingleLevelFYFeasible (fun _ : Unit ↦ Q) (fun _ ↦ q) (fun _ ↦ X) (fun _ ↦ lam) D
        ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ((1 / 2 : ℝ) • δ₁ + (1 / 2 : ℝ) • δ₂) := by
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let E : Matrix Empty (Fin 1) ℝ := 0
  let d : Empty → ℝ := 0
  let X : Set (EuclideanSpace ℝ (Fin 1)) := qpAffineFeasibleSet A b E d
  let D : Set (EuclideanSpace ℝ (Fin 1)) :=
    qpAffineFeasibleSet A (fun _ ↦ 2) E d
  let lam : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let F : HubResponseSpace Unit (fun _ ↦ Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x δ ↦ ‖x‖ ^ 2 + ‖δ‖ ^ 2
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hX_mem : ∀ r : ℝ, -1 ≤ r → r ≤ 1 → WithLp.toLp 2 (fun _ : Fin 1 ↦ r) ∈ X := by
    intro r hr1 hr2
    refine ⟨fun i ↦ ?_, funext fun e ↦ Empty.elim e⟩
    fin_cases i <;> simp [A, b, mulVec, dotProduct] <;> linarith
  have hD_mem : ∀ r : ℝ, -2 ≤ r → r ≤ 2 → WithLp.toLp 2 (fun _ : Fin 1 ↦ r) ∈ D := by
    intro r hr1 hr2
    refine ⟨fun i ↦ ?_, funext fun e ↦ Empty.elim e⟩
    fin_cases i <;> simp [A, mulVec, dotProduct] <;> linarith
  have hX_le : ∀ z ∈ X, -1 ≤ z 0 ∧ z 0 ≤ 1 := fun z hz ↦ by
    have h0 := hz.1 0
    have h1 := hz.1 1
    simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, Fin.isValue, ↓reduceIte,
      one_mul] at h0
    simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, Fin.isValue] at h1
    change (-1 : ℝ) * z 0 ≤ 1 at h1
    exact ⟨by linarith, h0⟩
  let x₁ : HubResponseSpace Unit (fun _ ↦ Fin 1) :=
    WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let x₂ : HubResponseSpace Unit (fun _ ↦ Fin 1) := 0
  let δ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-2 : ℝ)
  let δ₂ : EuclideanSpace ℝ (Fin 1) := 0
  have hx₁_mem : x₁ () ∈ X := hX_mem 1 (by norm_num) (by norm_num)
  have hx₂_mem : x₂ () ∈ X := hX_mem 0 (by norm_num) (by norm_num)
  have hδ₁_mem : δ₁ ∈ D := hD_mem (-2) (by norm_num) (by norm_num)
  have hδ₂_mem : δ₂ ∈ D := hD_mem 0 (by norm_num) (by norm_num)
  have h1 : IsConvexPriceResponse (fun _ : Unit ↦ Q) (fun _ ↦ X) := fun _ ↦
    ⟨⟨x₂ (), hx₂_mem⟩, VariationalAnalysis.isClosed_qpAffineFeasibleSet _ _ _ _,
      VariationalAnalysis.convex_qpAffineFeasibleSet _ _ _ _, hQ.posSemidef⟩
  have h2 : IsWellPosedFollower (fun _ : Unit ↦ Q) (fun _ ↦ 0) (fun _ ↦ X) (fun _ ↦ lam) D :=
    wellPosedFollower_of_posDef (fun _ ↦ hQ) _ _ _ _ _ (fun _ ↦ ⟨x₂ (), hx₂_mem⟩) _ D
  have h3 : IsLeaderConvex D F := by
    refine ⟨⟨δ₂, hδ₂_mem⟩, VariationalAnalysis.isClosed_qpAffineFeasibleSet _ _ _ _,
      VariationalAnalysis.convex_qpAffineFeasibleSet _ _ _ _, ?_⟩
    have hn1 : ConvexOn ℝ Set.univ
        (fun p : WithLp 2 (HubResponseSpace Unit (fun _ ↦ Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
          ‖p.fst‖ ^ 2) :=
      ((convexOn_univ_norm (E := HubResponseSpace Unit (fun _ ↦ Fin 1))).pow
        (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap (WithLp.fstL 2 ℝ _ _).toLinearMap
    have hn2 : ConvexOn ℝ Set.univ
        (fun p : WithLp 2 (HubResponseSpace Unit (fun _ ↦ Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
          ‖p.snd‖ ^ 2) :=
      ((convexOn_univ_norm (E := EuclideanSpace ℝ (Fin 1))).pow
        (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap (WithLp.sndL 2 ℝ _ _).toLinearMap
    convert hn1.add hn2 using 1
  have h4 : IsConjugateRegular (fun _ : Unit ↦ Q) (fun _ ↦ 0) (fun _ ↦ X) (fun _ ↦ lam) D :=
    isConjugateRegular_of_wellPosed h1 h2
  have hfeas₁ : IsSingleLevelFYFeasible (fun _ : Unit ↦ Q) (fun _ ↦ 0) (fun _ ↦ X)
      (fun _ ↦ lam) D x₁ δ₁ := by
    rw [← isBilevelFeasible_iff_isSingleLevelFYFeasible h1]
    refine ⟨hδ₁_mem, fun _ ↦ ⟨hx₁_mem, fun z hz ↦ ?_⟩⟩
    obtain ⟨hz_lo, hz_hi⟩ := hX_le z hz
    simp only [Set.mem_ofPred_eq, followerQPObj_def, Q, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, lam, ContinuousAffineMap.coe_id, id_eq,
      δ₁, x₁, WithLp.ofLp_toLp]
    nlinarith [sq_nonneg (z 0 - 1)]
  have hfeas₂ : IsSingleLevelFYFeasible (fun _ : Unit ↦ Q) (fun _ ↦ 0) (fun _ ↦ X)
      (fun _ ↦ lam) D x₂ δ₂ := by
    rw [← isBilevelFeasible_iff_isSingleLevelFYFeasible h1]
    refine ⟨hδ₂_mem, fun _ ↦ ⟨hx₂_mem, fun z hz ↦ ?_⟩⟩
    simp only [Set.mem_ofPred_eq, followerQPObj_def, Q, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, lam, ContinuousAffineMap.coe_id, id_eq,
      δ₂, x₂, WithLp.ofLp_zero]
    nlinarith [sq_nonneg (z 0)]
  refine ⟨Q, 0, X, D, lam, F, x₁, x₂, δ₁, δ₂, hQ, ⟨h1, h2, h3, h4⟩, hfeas₁, hfeas₂, ?_⟩
  intro hmid
  rw [← isBilevelFeasible_iff_isSingleLevelFYFeasible h1] at hmid
  have hmin := (hmid.2 ()).2 hx₁_mem
  simp only [Set.mem_ofPred_eq, followerQPObj_def, Q, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, lam, ContinuousAffineMap.coe_id, id_eq,
    PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, x₁, x₂, δ₁, δ₂, WithLp.ofLp_zero] at hmin
  norm_num at hmin

end DualKKTAndWitnesses

end Papers.arxiv_2607_03359
