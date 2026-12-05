module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08405.InnerRadius
public import Papers.arxiv_2607_08405.RadialPathCapacity
public import Papers.arxiv_2607_08405.RegularTreeCapacity

import Papers.arxiv_2607_08405.RadialPathSharpness

/-!
# Capacitary Lower Bounds and Sharpness for Weighted Dirichlet Eigenvalues

Applications of the capacitary and geometric Lyapunov-type inequalities to the first weighted
Dirichlet variational eigenvalue $\lambda_{1,p}(\Omega, w)$ on connected locally finite weighted
graphs, including intrinsic capacitary lower bounds, inner-radius bounds under `(G1)`–`(G3)`,
radial-path bounds across supercritical, critical, and subcritical regimes, uniform lower bounds on
regular trees, transfer of domain-dependent sharpness, and concrete intended-domain joint
satisfiability checks (`arXiv:2607.08405`), proved under standard Lean axioms.

## Main declarations

- **Dirichlet-solution bridge and intrinsic capacitary eigenvalue bounds**:
  `exists_isDirichletSol_weightedEigenvalue`, `weightedEigenvalue_ge_inv_capRadius`,
  `weightedEigenvalue_ge_inv_capRadiusS`, `cor_weighted_eigen_cap`.
- **Geometric weighted eigenvalue lower bounds**:
  `cor_eigen_inner_radius`, `cor_eigen_radial_path_supercrit`, `cor_eigen_radial_path_crit`,
  `cor_eigen_radial_path_subcrit`, `cor_eigen_radial_path`, `cor_eigen_tree`,
  `cor_eigen_tree_regularTree`.
- **Sharpness transfer to weighted eigenvalues**:
  `weightedEigenvalue_le_one_of_isDirichletSol`, `eigen_inner_radius_sharp`,
  `eigen_radial_path_sharp`, `eigen_tree_sharp`.
- **Intended-domain joint non-vacuity witnesses**:
  `nonvacuous_inner_radius_intLattice`, `nonvacuous_radial_path_subcrit`,
  `nonvacuous_regular_tree`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`), Section 4:
- Variational eigenfunction Euler–Lagrange reduction to `\eqref{PP}` (`paper.tex:1375-1401`):
  `exists_isDirichletSol_weightedEigenvalue`.
- `\label{cor-weighted-eigen-cap}`: `weightedEigenvalue_ge_inv_capRadius`,
  `weightedEigenvalue_ge_inv_capRadiusS`, `cor_weighted_eigen_cap`.
- `\label{cor-eigen-inner-radius}`: `cor_eigen_inner_radius`.
- `\label{cor-eigen-radial-path}`: `cor_eigen_radial_path_supercrit`,
  `cor_eigen_radial_path_crit`, `cor_eigen_radial_path_subcrit`, `cor_eigen_radial_path`.
- `\label{cor-eigen-tree}`: `cor_eigen_tree`, `cor_eigen_tree_regularTree`.
- Sharpness transfer remark (`paper.tex:1498-1505`):
  `weightedEigenvalue_le_one_of_isDirichletSol`, `eigen_inner_radius_sharp`,
  `eigen_radial_path_sharp`, `eigen_tree_sharp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

/-! ### Intrinsic Capacitary Lower Bounds for the First Weighted Eigenvalue -/

section CapacitaryEigenvalueBounds

variable {V : Type*}

/-- Every nonempty finite domain `Ω` and nontrivial nonnegative weight `w` on `Ω` admits a
nontrivial function `u₁` solving the discrete $p$-Laplacian Dirichlet problem with potential
`x ↦ weightedEigenvalue ω μ p Ω w * w x`. -/
theorem exists_isDirichletSol_weightedEigenvalue [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p : ℝ} (hp : 1 < p) {Ω : Finset V} (hΩ : Ω.Nonempty)
    {w : V → ℝ} (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ Ω, w x ≠ 0) :
    ∃ u₁ : V → ℝ,
      IsDirichletSol G ω μ p Ω (fun x ↦ weightedEigenvalue ω μ p Ω w * w x) u₁ ∧
      u₁ ≠ 0 := by
  obtain ⟨u₁, hu₁, hu₁_ne, _, _, hpde⟩ :=
    weightedEigenvalue_attained hG hω hμ hp hΩ hw_nn hw_ne
  exact ⟨u₁, (isDirichletSol_iff G ω μ p Ω _ u₁).mpr ⟨hu₁, hpde⟩, hu₁_ne⟩

private lemma lpNorm_posPart_const_mul {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {Ω : Finset V}
    {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c) {w : V → ℝ} (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) :
    lpNorm μ Ω q (fun x ↦ posPart (c * w x)) = c * lpNorm μ Ω q w := by
  rw [lpNorm_congr (u₂ := c • w) fun x hx ↦ by
      simp [posPart_eq_self (mul_nonneg hc (hw_nn x hx))],
    lpNorm_smul hq (fun x _ ↦ (hμ x).le) c w, abs_of_nonneg hc]

/-- Capacitary $\ell^1$ lower bound for the first weighted Dirichlet eigenvalue:
`1 / (ℛ_p(Ω) ‖w‖_{ℓ^1(Ω, μ)}) ≤ λ_{1,p}(Ω, w)`. -/
theorem weightedEigenvalue_ge_inv_capRadius [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p : ℝ} (hp : 1 < p) {Ω : Finset V} (hΩ : Ω.Nonempty)
    {w : V → ℝ} (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ Ω, w x ≠ 0) :
    1 / (capRadius ω p Ω * lpNorm μ Ω 1 w) ≤ weightedEigenvalue ω μ p Ω w := by
  obtain ⟨u₁, hsol, hu₁_ne⟩ :=
    exists_isDirichletSol_weightedEigenvalue hG hω hμ hp hΩ hw_nn hw_ne
  have hlyap := lyapunov_capRadius hG hω hμ hp hΩ hsol hu₁_ne
  rw [lpNorm_posPart_const_mul hμ zero_lt_one
    (weightedEigenvalue_nonneg hω.nonneg μ p Ω w) hw_nn] at hlyap
  have hR_pos : 0 < capRadius ω p Ω := capRadius_pos hG hω hp hΩ
  have hw_pos : 0 < lpNorm μ Ω 1 w :=
    lpNorm_pos_of_ne_zero zero_lt_one (fun x _ ↦ hμ x) hw_ne
  rw [div_le_iff₀ (mul_pos hR_pos hw_pos)]
  have h1 : 1 ≤ capRadius ω p Ω * (weightedEigenvalue ω μ p Ω w * lpNorm μ Ω 1 w) :=
    (inv_le_iff_one_le_mul₀' hR_pos).mp hlyap
  linarith

/-- Capacitary $\ell^s$ lower bound (`1 < s`) for the first weighted Dirichlet eigenvalue:
`1 / (ℛ_{p,s}(Ω) ‖w‖_{ℓ^s(Ω, μ)}) ≤ λ_{1,p}(Ω, w)`. -/
theorem weightedEigenvalue_ge_inv_capRadiusS [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p s : ℝ} (hp : 1 < p) (hs : 1 < s) {Ω : Finset V} (hΩ : Ω.Nonempty)
    {w : V → ℝ} (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ Ω, w x ≠ 0) :
    1 / (capRadiusS ω μ p s Ω * lpNorm μ Ω s w) ≤ weightedEigenvalue ω μ p Ω w := by
  obtain ⟨u₁, hsol, hu₁_ne⟩ :=
    exists_isDirichletSol_weightedEigenvalue hG hω hμ hp hΩ hw_nn hw_ne
  have hlyap := lyapunov_capRadiusS hG hω hμ hp hs hsol hu₁_ne
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [lpNorm_posPart_const_mul hμ hs0
    (weightedEigenvalue_nonneg hω.nonneg μ p Ω w) hw_nn] at hlyap
  have hR_pos : 0 < capRadiusS ω μ p s Ω := capRadiusS_pos hG hω hμ hp hs hΩ
  have hw_pos : 0 < lpNorm μ Ω s w :=
    lpNorm_pos_of_ne_zero hs0 (fun x _ ↦ hμ x) hw_ne
  rw [div_le_iff₀ (mul_pos hR_pos hw_pos)]
  have h1 : 1 ≤ capRadiusS ω μ p s Ω * (weightedEigenvalue ω μ p Ω w * lpNorm μ Ω s w) :=
    (inv_le_iff_one_le_mul₀' hR_pos).mp hlyap
  linarith

/-- Intrinsic capacitary lower bounds for the first weighted Dirichlet eigenvalue in terms of
`capRadius` ($\ell^1$) and `capRadiusS` ($\ell^s$, `1 < s`). -/
theorem cor_weighted_eigen_cap [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p : ℝ} (hp : 1 < p) {Ω : Finset V} (hΩ : Ω.Nonempty)
    {w : V → ℝ} (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ Ω, w x ≠ 0) :
    1 / (capRadius ω p Ω * lpNorm μ Ω 1 w) ≤ weightedEigenvalue ω μ p Ω w ∧
      ∀ s : ℝ, 1 < s →
        1 / (capRadiusS ω μ p s Ω * lpNorm μ Ω s w) ≤ weightedEigenvalue ω μ p Ω w :=
  ⟨weightedEigenvalue_ge_inv_capRadius hG hω hμ hp hΩ hw_nn hw_ne,
    fun _ hs ↦ weightedEigenvalue_ge_inv_capRadiusS hG hω hμ hp hs hΩ hw_nn hw_ne⟩

end CapacitaryEigenvalueBounds

/-! ### Geometric Lower Bounds for Weighted Eigenvalues -/

section GeometricEigenvalueBounds

private lemma div_mul_le_of_mul_rpow_neg_le {c A e W lam : ℝ} (hA : 0 < A) (hW : 0 < W)
    (hle : c * A ^ (-e) ≤ lam * W) : c / (A ^ e * W) ≤ lam := by
  have hAe : 0 < A ^ e := Real.rpow_pos_of_pos hA e
  rw [div_le_iff₀ (mul_pos hAe hW)]
  have hm := mul_le_mul_of_nonneg_right hle hAe.le
  rw [mul_assoc, ← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero, mul_one] at hm
  linarith

/-- Under bounded geometry `(G1)`, two-sided polynomial volume growth `(G2)` of exponent `D`, and
relative isoperimetry `(G3)`, in the supercritical regime `p > D` there exists a constant `c > 0`
independent of `Ω` and `w` such that
`c / (r_Ω ^ (p - D) ‖w‖_{ℓ^1(Ω, μ)}) ≤ λ_{1,p}(Ω, w)` for every nonempty finite domain `Ω` and
nontrivial nonnegative weight `w` on `Ω`. -/
theorem cor_eigen_inner_radius {V : Type*} [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} {C₀ D C₁ C₂ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG2 : HasPolyVolumeGrowth G μ D C₁)
    (hG3 : HasRelIsoperimetry G ω μ C₂) (hpD : D < p) :
    ∃ c > 0, ∀ Ω : Finset V, Ω.Nonempty → ∀ w : V → ℝ,
      (∀ x ∈ Ω, 0 ≤ w x) → (∃ x ∈ Ω, w x ≠ 0) →
        c / ((innerRadius G Ω : ℝ) ^ (p - D) * lpNorm μ Ω 1 w) ≤
          weightedEigenvalue ω μ p Ω w := by
  have hμ : ∀ x, 0 < μ x := hG1.measure_pos
  have hp : 1 < p := hG2.one_lt_dim.trans hpD
  obtain ⟨c, hc_pos, hlyap⟩ := th_inner_radius_lyap hG hω hG1 hG2 hG3 hpD
  refine ⟨c, hc_pos, fun Ω hΩ w hw_nn hw_ne ↦ ?_⟩
  obtain ⟨u₁, hsol, hu₁_ne⟩ :=
    exists_isDirichletSol_weightedEigenvalue hG hω hμ hp hΩ hw_nn hw_ne
  have hb := hlyap Ω hΩ _ u₁ hsol hu₁_ne
  rw [lpNorm_posPart_const_mul hμ zero_lt_one
    (weightedEigenvalue_nonneg hω.nonneg μ p Ω w) hw_nn] at hb
  have hr_pos : 0 < (innerRadius G Ω : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (one_le_innerRadius hG hΩ)
  have hw_pos : 0 < lpNorm μ Ω 1 w :=
    lpNorm_pos_of_ne_zero zero_lt_one (fun x _ ↦ hμ x) hw_ne
  exact div_mul_le_of_mul_rpow_neg_le hr_pos hw_pos hb

/-- Supercritical weighted eigenvalue lower bound (`p > D > 1`) on the radial path graph for finite
domains `Ω ⊆ ℕ` with `τ_Ω ≥ 2`: `c / (τ_Ω ^ (p - D) ‖w‖_{ℓ^1(Ω, μ)}) ≤ λ_{1,p}(Ω, w)`. -/
theorem cor_eigen_radial_path_supercrit {D : ℝ} (hD : 1 < D) {p : ℝ} (hp : D < p) :
    ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω → ∀ w : ℕ → ℝ,
      (∀ x ∈ Ω, 0 ≤ w x) → (∃ x ∈ Ω, w x ≠ 0) →
        c / ((radialOuterRadius Ω : ℝ) ^ (p - D) * lpNorm (radialMeasure D) Ω 1 w) ≤
          weightedEigenvalue (radialWeight D) (radialMeasure D) p Ω w := by
  have hp1 : 1 < p := hD.trans hp
  obtain ⟨c, hc_pos, hlyap⟩ := thm_radial_path_lyap_supercrit hD hp
  refine ⟨c, hc_pos, fun Ω hΩ hT w hw_nn hw_ne ↦ ?_⟩
  obtain ⟨u₁, hsol, hu₁_ne⟩ := exists_isDirichletSol_weightedEigenvalue
    SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) (radialMeasure_pos D) hp1 hΩ
    hw_nn hw_ne
  have hb := hlyap Ω hΩ hT _ u₁ hsol hu₁_ne
  rw [lpNorm_posPart_const_mul (radialMeasure_pos D) zero_lt_one
    (weightedEigenvalue_nonneg (isEdgeWeight_radialWeight D).nonneg _ p Ω w) hw_nn] at hb
  have hT_pos : 0 < (radialOuterRadius Ω : ℝ) := by
    exact_mod_cast (by omega : 0 < radialOuterRadius Ω)
  have hw_pos : 0 < lpNorm (radialMeasure D) Ω 1 w :=
    lpNorm_pos_of_ne_zero zero_lt_one (fun x _ ↦ radialMeasure_pos D x) hw_ne
  exact div_mul_le_of_mul_rpow_neg_le hT_pos hw_pos hb

/-- Critical weighted eigenvalue lower bound (`p = D > 1`) on the radial path graph for finite
domains `Ω ⊆ ℕ` with `τ_Ω ≥ 2`: `c / ((log τ_Ω) ^ (D - 1) ‖w‖_{ℓ^1(Ω, μ)}) ≤ λ_{1,D}(Ω, w)`. -/
theorem cor_eigen_radial_path_crit {D : ℝ} (hD : 1 < D) :
    ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω → ∀ w : ℕ → ℝ,
      (∀ x ∈ Ω, 0 ≤ w x) → (∃ x ∈ Ω, w x ≠ 0) →
        c / ((Real.log (radialOuterRadius Ω : ℝ)) ^ (D - 1) * lpNorm (radialMeasure D) Ω 1 w) ≤
          weightedEigenvalue (radialWeight D) (radialMeasure D) D Ω w := by
  obtain ⟨c, hc_pos, hlyap⟩ := thm_radial_path_lyap_crit hD
  refine ⟨c, hc_pos, fun Ω hΩ hT w hw_nn hw_ne ↦ ?_⟩
  obtain ⟨u₁, hsol, hu₁_ne⟩ := exists_isDirichletSol_weightedEigenvalue
    SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) (radialMeasure_pos D) hD hΩ
    hw_nn hw_ne
  have hb := hlyap Ω hΩ hT _ u₁ hsol hu₁_ne
  rw [lpNorm_posPart_const_mul (radialMeasure_pos D) zero_lt_one
    (weightedEigenvalue_nonneg (isEdgeWeight_radialWeight D).nonneg _ D Ω w) hw_nn,
    show 1 - D = -(D - 1) by ring] at hb
  have hT_real : (2 : ℝ) ≤ (radialOuterRadius Ω : ℝ) := by exact_mod_cast hT
  have hlog_pos : 0 < Real.log (radialOuterRadius Ω : ℝ) := Real.log_pos (by linarith)
  have hw_pos : 0 < lpNorm (radialMeasure D) Ω 1 w :=
    lpNorm_pos_of_ne_zero zero_lt_one (fun x _ ↦ radialMeasure_pos D x) hw_ne
  exact div_mul_le_of_mul_rpow_neg_le hlog_pos hw_pos hb

/-- Subcritical weighted eigenvalue lower bound (`1 < p < D`, `s > D / p`) on the radial path graph
for finite domains `Ω ⊆ ℕ` with `τ_Ω ≥ 2`:
`c / (τ_Ω ^ (p - D / s) ‖w‖_{ℓ^s(Ω, μ)}) ≤ λ_{1,p}(Ω, w)`. -/
theorem cor_eigen_radial_path_subcrit {D : ℝ} (hD : 1 < D) {p s : ℝ} (hp : 1 < p) (hpD : p < D)
    (hs : D / p < s) :
    ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω → ∀ w : ℕ → ℝ,
      (∀ x ∈ Ω, 0 ≤ w x) → (∃ x ∈ Ω, w x ≠ 0) →
        c / ((radialOuterRadius Ω : ℝ) ^ (p - D / s) * lpNorm (radialMeasure D) Ω s w) ≤
          weightedEigenvalue (radialWeight D) (radialMeasure D) p Ω w := by
  have hs0 : 0 < s := zero_lt_one.trans (lt_trans ((one_lt_div (zero_lt_one.trans hp)).mpr hpD) hs)
  obtain ⟨c, hc_pos, hlyap⟩ := thm_radial_path_lyap_subcrit hD hp hpD hs
  refine ⟨c, hc_pos, fun Ω hΩ hT w hw_nn hw_ne ↦ ?_⟩
  obtain ⟨u₁, hsol, hu₁_ne⟩ := exists_isDirichletSol_weightedEigenvalue
    SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) (radialMeasure_pos D) hp hΩ
    hw_nn hw_ne
  have hb := hlyap Ω hΩ hT _ u₁ hsol hu₁_ne
  rw [lpNorm_posPart_const_mul (radialMeasure_pos D) hs0
    (weightedEigenvalue_nonneg (isEdgeWeight_radialWeight D).nonneg _ p Ω w) hw_nn] at hb
  have hT_pos : 0 < (radialOuterRadius Ω : ℝ) := by
    exact_mod_cast (by omega : 0 < radialOuterRadius Ω)
  have hw_pos : 0 < lpNorm (radialMeasure D) Ω s w :=
    lpNorm_pos_of_ne_zero hs0 (fun x _ ↦ radialMeasure_pos D x) hw_ne
  exact div_mul_le_of_mul_rpow_neg_le hT_pos hw_pos hb

/-- Combined weighted eigenvalue lower bounds on the radial path graph across the supercritical
(`p > D`), critical (`p = D`), and subcritical (`1 < p < D`, `s > D / p`) regimes for `τ_Ω ≥ 2`. -/
theorem cor_eigen_radial_path {D : ℝ} (hD : 1 < D) :
    (∀ {p : ℝ}, D < p → ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      ∀ w : ℕ → ℝ, (∀ x ∈ Ω, 0 ≤ w x) → (∃ x ∈ Ω, w x ≠ 0) →
        c / ((radialOuterRadius Ω : ℝ) ^ (p - D) * lpNorm (radialMeasure D) Ω 1 w) ≤
          weightedEigenvalue (radialWeight D) (radialMeasure D) p Ω w) ∧
    (∃ c > 0, ∀ {p : ℝ}, p = D → ∀ Ω : Finset ℕ, Ω.Nonempty → 2 ≤ radialOuterRadius Ω →
      ∀ w : ℕ → ℝ, (∀ x ∈ Ω, 0 ≤ w x) → (∃ x ∈ Ω, w x ≠ 0) →
        c / ((Real.log (radialOuterRadius Ω : ℝ)) ^ (p - 1) * lpNorm (radialMeasure D) Ω 1 w) ≤
          weightedEigenvalue (radialWeight D) (radialMeasure D) p Ω w) ∧
    (∀ {p s : ℝ}, 1 < p → p < D → D / p < s → ∃ c > 0, ∀ Ω : Finset ℕ, Ω.Nonempty →
      2 ≤ radialOuterRadius Ω → ∀ w : ℕ → ℝ, (∀ x ∈ Ω, 0 ≤ w x) → (∃ x ∈ Ω, w x ≠ 0) →
        c / ((radialOuterRadius Ω : ℝ) ^ (p - D / s) * lpNorm (radialMeasure D) Ω s w) ≤
          weightedEigenvalue (radialWeight D) (radialMeasure D) p Ω w) :=
  ⟨fun hp ↦ cor_eigen_radial_path_supercrit hD hp,
    let ⟨c, hc_pos, hc⟩ := cor_eigen_radial_path_crit hD
    ⟨c, hc_pos, by rintro _ rfl; exact hc⟩,
    fun hp hpD hs ↦ cor_eigen_radial_path_subcrit hD hp hpD hs⟩

/-- Uniform weighted eigenvalue lower bound on any locally finite $q$-regular tree (`q ≥ 3`,
`p > 1`) with counting measure and unit edge weights:
`c_{p,q} / ‖w‖_{ℓ^1(Ω)} ≤ λ_{1,p}(Ω, w)` for every nonempty finite domain `Ω` and nontrivial
nonnegative weight `w` on `Ω`. -/
theorem cor_eigen_tree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) {p : ℝ} (hp : 1 < p)
    {Ω : Finset V} (hΩ : Ω.Nonempty) {w : V → ℝ}
    (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ Ω, w x ≠ 0) :
    treeCapConst p q / lpNorm (fun _ ↦ 1) Ω 1 w ≤
      weightedEigenvalue (treeWeight G) (fun _ ↦ 1) p Ω w := by
  have hinf : Infinite V := infinite_of_isRegularOfDegree_tree hG hq hreg
  obtain ⟨u₁, hsol, hu₁_ne⟩ := exists_isDirichletSol_weightedEigenvalue hG.connected
    (isEdgeWeight_treeWeight G) (fun _ ↦ zero_lt_one) hp hΩ hw_nn hw_ne
  have hlyap := thm_tree_lyap hG hq hreg hp hΩ hsol hu₁_ne
  rw [lpNorm_posPart_const_mul (fun _ ↦ zero_lt_one) zero_lt_one
    (weightedEigenvalue_nonneg (isEdgeWeight_treeWeight G).nonneg _ p Ω w) hw_nn] at hlyap
  have hw_pos : 0 < lpNorm (fun _ ↦ 1) Ω 1 w :=
    lpNorm_pos_of_ne_zero zero_lt_one (fun _ _ ↦ zero_lt_one) hw_ne
  exact (div_le_iff₀ hw_pos).mpr hlyap

/-- Concrete uniform weighted eigenvalue lower bound on the canonical $q$-regular tree
`regularTreeGraph q` (`q ≥ 3`, `p > 1`). -/
theorem cor_eigen_tree_regularTree {q : ℕ} (hq : 3 ≤ q) {p : ℝ} (hp : 1 < p)
    {Ω : Finset (RegularTreeVertex q)} (hΩ : Ω.Nonempty)
    {w : RegularTreeVertex q → ℝ} (hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ Ω, w x ≠ 0) :
    treeCapConst p q / lpNorm (fun _ ↦ 1) Ω 1 w ≤
      weightedEigenvalue (treeWeight (regularTreeGraph q)) (fun _ ↦ 1) p Ω w :=
  cor_eigen_tree (isTree_regularTreeGraph q) hq (isRegularOfDegree_regularTreeGraph hq)
    hp hΩ hw_nn hw_ne

end GeometricEigenvalueBounds

/-! ### Sharpness Transfer to Weighted Eigenvalue Estimates -/

section SharpnessTransfer

/-- Any nontrivial solution `u` of the discrete $p$-Laplacian Dirichlet problem with potential `w`
on a finite domain `Ω` forces `w` to be nontrivial on `Ω` and satisfies
`weightedEigenvalue ω μ p Ω w ≤ 1`. -/
theorem weightedEigenvalue_le_one_of_isDirichletSol {V : Type*} [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p : ℝ} (hp : 1 < p) {Ω : Finset V} {w u : V → ℝ}
    (hsol : IsDirichletSol G ω μ p Ω w u) (hu_ne : u ≠ 0) :
    (∃ x ∈ Ω, w x ≠ 0) ∧ weightedEigenvalue ω μ p Ω w ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu : u ∈ dirichletSpace V Ω := (isDirichletSol_iff G ω μ p Ω w u).mp hsol |>.1
  have hE_pos : 0 < pEnergy ω p u :=
    lt_of_le_of_ne (pEnergy_nonneg hω.nonneg p u)
      (Ne.symm ((pEnergy_eq_zero_iff hG hω hp0 hu).not.mpr hu_ne))
  have hsum_eq : pEnergy ω p u = ∑ x ∈ Ω, μ x * w x * |u x| ^ p :=
    pEnergy_eq_sum_of_isDirichletSol hω hμ hp hsol
  have hden_pos : 0 < ∑ x ∈ Ω, μ x * w x * |u x| ^ p := hsum_eq ▸ hE_pos
  refine ⟨?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    have hsum0 : ∑ x ∈ Ω, μ x * w x * |u x| ^ p = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hzero x hx, mul_zero, zero_mul]
    linarith
  · exact (weightedEigenvalue_le_div hω.nonneg hu hden_pos).trans_eq
      (by rw [← hsum_eq, div_self hE_pos.ne'])

private lemma weightedEigenvalue_lt_div_of_sol {V : Type*} [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p s B : ℝ} (hp : 1 < p) (hs : 0 < s) {Ω : Finset V} {w u : V → ℝ}
    (hsol : IsDirichletSol G ω μ p Ω w u) (hu_ne : u ≠ 0) (hn : lpNorm μ Ω s w < B) :
    (∃ x ∈ Ω, w x ≠ 0) ∧ weightedEigenvalue ω μ p Ω w < B / lpNorm μ Ω s w := by
  obtain ⟨hw_ne, hle1⟩ := weightedEigenvalue_le_one_of_isDirichletSol hG hω hμ hp hsol hu_ne
  have hw_pos : 0 < lpNorm μ Ω s w := lpNorm_pos_of_ne_zero hs (fun x _ ↦ hμ x) hw_ne
  exact ⟨hw_ne, hle1.trans_lt ((one_lt_div hw_pos).mpr hn)⟩

/-- Domain-dependent weighted sharpness of the inner-radius exponent `p - D` on the $D$-dimensional
integer lattice (`D ≥ 2`, `p > D`): for every `β < p - D` and `C_* > 0`, for all sufficiently large
integer radii `R`, there exists a nontrivial nonnegative weight `w_R` on `B(0, R)` with
`λ_{1,p}(B(0, R), w_R) < C_* / (r_{B(0, R)} ^ β ‖w_R‖_{ℓ^1(B(0, R), μ)})`. -/
theorem eigen_inner_radius_sharp (D : ℕ) (hD : 2 ≤ D) {p β C_star : ℝ} (hpD : (D : ℝ) < p)
    (hβ : β < p - D) (hC_star : 0 < C_star) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      ∃ w_R : (Fin D → ℤ) → ℝ,
        (∀ x, 0 ≤ w_R x) ∧
        (∃ x ∈ graphBall (SimpleGraph.intLatticeGraph D) 0 (R : ℝ), w_R x ≠ 0) ∧
        weightedEigenvalue (intLatticeWeight D) (intLatticeMeasure D) p
            (graphBall (SimpleGraph.intLatticeGraph D) 0 (R : ℝ)) w_R <
          C_star / ((innerRadius (SimpleGraph.intLatticeGraph D)
              (graphBall (SimpleGraph.intLatticeGraph D) 0 (R : ℝ)) : ℝ) ^ β *
            lpNorm (intLatticeMeasure D)
              (graphBall (SimpleGraph.intLatticeGraph D) 0 (R : ℝ)) 1 w_R) := by
  have hInf : Infinite (Fin D → ℤ) := infinite_intLattice D (by omega)
  have hD_real : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hp : 1 < p := by linarith
  obtain ⟨R₀, hR₀, hsharp⟩ := prop_sharp_p_gt_dim D hD hpD hβ hC_star
  refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
  obtain ⟨w_R, u_R, hw_nn, hsol, hu_ne, hnorm⟩ := hsharp R hR
  obtain ⟨hw_ne, hlt⟩ := weightedEigenvalue_lt_div_of_sol
    (SimpleGraph.connected_intLatticeGraph D) (isEdgeWeight_intLatticeWeight D)
    (fun x ↦ by simp) hp zero_lt_one hsol hu_ne hnorm
  exact ⟨w_R, hw_nn, hw_ne, hlt.trans_eq (div_div _ _ _)⟩

/-- Domain-dependent weighted sharpness of all three radial eigenvalue scales on the radial path
graph (`D > 1`) along metric balls `B(0, R)` (`R : ℕ`). -/
theorem eigen_radial_path_sharp {D : ℝ} (hD : 1 < D) :
    (∀ {p β C_star : ℝ}, D < p → β < p - D → 0 < C_star →
      ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
        ∃ w_R : ℕ → ℝ,
          (∀ n, 0 ≤ w_R n) ∧
          (∃ n ∈ graphBall SimpleGraph.natRayGraph 0 (R : ℝ), w_R n ≠ 0) ∧
          weightedEigenvalue (radialWeight D) (radialMeasure D) p
              (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R <
            C_star / ((radialOuterRadius (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) : ℝ) ^ β *
              lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) 1 w_R)) ∧
    (∀ {p β C_star : ℝ}, p = D → β < p - 1 → 0 < C_star →
      ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
        ∃ w_R : ℕ → ℝ,
          (∀ n, 0 ≤ w_R n) ∧
          (∃ n ∈ graphBall SimpleGraph.natRayGraph 0 (R : ℝ), w_R n ≠ 0) ∧
          weightedEigenvalue (radialWeight D) (radialMeasure D) p
              (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R <
            C_star / ((Real.log
                (radialOuterRadius (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) : ℝ)) ^ β *
              lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) 1 w_R)) ∧
    (∀ {p s β C_star : ℝ}, 1 < p → p < D → D / p < s → β < p - D / s → 0 < C_star →
      ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
        ∃ w_R : ℕ → ℝ,
          (∀ n, 0 ≤ w_R n) ∧
          (∃ n ∈ graphBall SimpleGraph.natRayGraph 0 (R : ℝ), w_R n ≠ 0) ∧
          weightedEigenvalue (radialWeight D) (radialMeasure D) p
              (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) w_R <
            C_star / ((radialOuterRadius (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) : ℝ) ^ β *
              lpNorm (radialMeasure D) (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) s w_R)) := by
  have hτ : ∀ R : ℕ, radialOuterRadius (graphBall SimpleGraph.natRayGraph 0 (R : ℝ)) = R :=
    fun R ↦ by rw [natRayGraph_ball_zero_eq (R : ℝ) (Nat.cast_nonneg R), Nat.floor_natCast,
      radialOuterRadius_range]
  obtain ⟨hs1, hs2, hs3⟩ := prop_radial_path_sharp hD
  refine ⟨fun {p β C_star} hp hβ hCs ↦ ?_, ?_, fun {p s β C_star} hp hpD hs hβ hCs ↦ ?_⟩
  · obtain ⟨R₀, hR₀, hsharp⟩ := hs1 hp hβ hCs
    refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
    obtain ⟨w_R, u_R, hw_nn, hsol, hu_ne, hnorm⟩ := hsharp R hR
    have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le (by norm_num) (hR₀.le.trans hR)
    rw [Real.rpow_neg hR_pos.le, ← div_eq_mul_inv] at hnorm
    obtain ⟨hw_ne, hlt⟩ := weightedEigenvalue_lt_div_of_sol
      SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) (radialMeasure_pos D)
      (hD.trans hp) zero_lt_one hsol hu_ne hnorm
    exact ⟨w_R, hw_nn, hw_ne, by rw [hτ R]; exact hlt.trans_eq (div_div _ _ _)⟩
  · intro p β C_star hpD hβ hCs
    rw [hpD] at hβ ⊢
    obtain ⟨R₀, hR₀, hsharp⟩ := hs2 rfl hβ hCs
    refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
    obtain ⟨w_R, u_R, hw_nn, hsol, hu_ne, hnorm⟩ := hsharp R hR
    have hR_gt1 : (1 : ℝ) < R := lt_of_lt_of_le (by norm_num) (hR₀.le.trans hR)
    rw [Real.rpow_neg (Real.log_pos hR_gt1).le, ← div_eq_mul_inv] at hnorm
    obtain ⟨hw_ne, hlt⟩ := weightedEigenvalue_lt_div_of_sol
      SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) (radialMeasure_pos D)
      hD zero_lt_one hsol hu_ne hnorm
    exact ⟨w_R, hw_nn, hw_ne, by rw [hτ R]; exact hlt.trans_eq (div_div _ _ _)⟩
  · obtain ⟨R₀, hR₀, hsharp⟩ := hs3 hp hpD hs hβ hCs
    have hs0 : 0 < s :=
      zero_lt_one.trans (lt_trans ((one_lt_div (zero_lt_one.trans hp)).mpr hpD) hs)
    refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
    obtain ⟨w_R, u_R, hw_nn, hsol, hu_ne, hnorm⟩ := hsharp R hR
    have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le (by norm_num) (hR₀.le.trans hR)
    rw [Real.rpow_neg hR_pos.le, ← div_eq_mul_inv] at hnorm
    obtain ⟨hw_ne, hlt⟩ := weightedEigenvalue_lt_div_of_sol
      SimpleGraph.natRayGraph_connected (isEdgeWeight_radialWeight D) (radialMeasure_pos D)
      hp hs0 hsol hu_ne hnorm
    exact ⟨w_R, hw_nn, hw_ne, by rw [hτ R]; exact hlt.trans_eq (div_div _ _ _)⟩

/-- Domain-dependent weighted sharpness of the uniform constant `treeCapConst p q` on any locally
finite $q$-regular tree (`q ≥ 3`, `p > 1`): for every `C_* > c_{p,q}` and sufficiently large balls
`B(o, R)`, there exists a nontrivial nonnegative weight `w_R` on `B(o, R)` with
`λ_{1,p}(B(o, R), w_R) < C_* / ‖w_R‖_{ℓ^1(B(o, R))}`. -/
theorem eigen_tree_sharp {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) (o : V) {p C_star : ℝ} (hp : 1 < p)
    (hC : treeCapConst p q < C_star) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ R : ℕ, R₀ ≤ (R : ℝ) →
      ∃ w_R : V → ℝ,
        (∀ x, 0 ≤ w_R x) ∧
        (∃ x ∈ graphBall G o (R : ℝ), w_R x ≠ 0) ∧
        weightedEigenvalue (treeWeight G) (fun _ ↦ 1) p (graphBall G o (R : ℝ)) w_R <
          C_star / lpNorm (fun _ ↦ 1) (graphBall G o (R : ℝ)) 1 w_R := by
  have hinf : Infinite V := infinite_of_isRegularOfDegree_tree hG hq hreg
  obtain ⟨R₀, hR₀, hsharp⟩ := prop_tree_sharp hG hq hreg o hp hC
  refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
  obtain ⟨w_R, u_R, hw_nn, hsol, hu_ne, hnorm⟩ := hsharp R hR
  obtain ⟨hw_ne, hlt⟩ := weightedEigenvalue_lt_div_of_sol hG.connected
    (isEdgeWeight_treeWeight G) (fun _ ↦ zero_lt_one) hp zero_lt_one hsol hu_ne hnorm
  exact ⟨w_R, hw_nn, hw_ne, hlt⟩

end SharpnessTransfer

/-! ### Joint Satisfiability Witnesses on Concrete Intended-Domain Graphs -/

section JointNonVacuity

/-- Joint non-vacuity witness on the 2-dimensional integer lattice $\mathbb{Z}^2$ (`p = 3 > 2`,
`Ω = B(0, 2)`, unit weight `w = 1`): all geometric hypotheses `(G1)`–`(G3)` and Dirichlet
eigenproblem hypotheses hold simultaneously, producing a nontrivial Dirichlet solution and a
strictly positive inner-radius eigenvalue lower bound. -/
theorem nonvacuous_inner_radius_intLattice :
    let G := SimpleGraph.intLatticeGraph 2
    let ω := intLatticeWeight 2
    let μ := intLatticeMeasure 2
    let Ω := graphBall G 0 2
    HasBoundedGeometry G ω μ 4 ∧
      HasPolyVolumeGrowth G μ 2 16 ∧
      HasRelIsoperimetry G ω μ 4800 ∧
      innerRadius G Ω = 3 ∧
      (∃ u : (Fin 2 → ℤ) → ℝ,
        IsDirichletSol G ω μ 3 Ω (fun x ↦ weightedEigenvalue ω μ 3 Ω 1 * (1 : (Fin 2 → ℤ) → ℝ) x)
          u ∧ u ≠ 0) ∧
      ∃ c > 0,
        c / ((innerRadius G Ω : ℝ) ^ ((3 : ℝ) - 2) * lpNorm μ Ω 1 1) ≤
          weightedEigenvalue ω μ 3 Ω 1 := by
  have hInf : Infinite (Fin 2 → ℤ) := infinite_intLattice 2 (by omega)
  have hG1 : HasBoundedGeometry (SimpleGraph.intLatticeGraph 2) (intLatticeWeight 2)
      (intLatticeMeasure 2) 4 := by
    convert hasBoundedGeometry_intLattice 2 le_rfl using 1; norm_num
  have hG2 : HasPolyVolumeGrowth (SimpleGraph.intLatticeGraph 2) (intLatticeMeasure 2) 2 16 := by
    convert hasPolyVolumeGrowth_intLattice 2 le_rfl using 1; norm_num
  have hG3 : HasRelIsoperimetry (SimpleGraph.intLatticeGraph 2) (intLatticeWeight 2)
      (intLatticeMeasure 2) 4800 := by
    convert hasRelIsoperimetry_intLattice 2 le_rfl using 1; norm_num
  have hr : innerRadius (SimpleGraph.intLatticeGraph 2)
      (graphBall (SimpleGraph.intLatticeGraph 2) 0 2) = 3 := by
    simpa only [Nat.cast_ofNat] using innerRadius_graphBall_intLatticeGraph_eq 2 (by omega) 0 2
  have h0_mem : (0 : Fin 2 → ℤ) ∈ graphBall (SimpleGraph.intLatticeGraph 2) 0 2 :=
    self_mem_graphBall _ 0 (by norm_num)
  have hsol := exists_isDirichletSol_weightedEigenvalue (μ := intLatticeMeasure 2)
    (SimpleGraph.connected_intLatticeGraph 2) (isEdgeWeight_intLatticeWeight 2)
    (fun x ↦ by simp) (by norm_num : (1 : ℝ) < 3)
    ⟨0, h0_mem⟩ (w := 1) (fun _ _ ↦ zero_le_one) ⟨0, h0_mem, one_ne_zero⟩
  obtain ⟨c, hc_pos, heig⟩ := cor_eigen_inner_radius (SimpleGraph.connected_intLatticeGraph 2)
    (isEdgeWeight_intLatticeWeight 2) hG1 hG2 hG3 (by norm_num : (2 : ℝ) < 3)
  exact ⟨hG1, hG2, hG3, hr, hsol,
    c, hc_pos, heig _ ⟨0, h0_mem⟩ 1 (fun _ _ ↦ zero_le_one) ⟨0, h0_mem, one_ne_zero⟩⟩

/-- Joint non-vacuity witness on the subcritical radial path graph (`D = 3`, `p = 2`, `s = 2`,
`Ω = B(0, 2)` with `τ_Ω = 2`): produces a nontrivial Dirichlet eigenfunction and instantiates the
subcritical radial weighted eigenvalue bound. -/
theorem nonvacuous_radial_path_subcrit :
    let Ω := graphBall SimpleGraph.natRayGraph 0 2
    radialOuterRadius Ω = 2 ∧
      (∃ u : ℕ → ℝ,
        IsDirichletSol SimpleGraph.natRayGraph (radialWeight 3) (radialMeasure 3) 2 Ω
          (fun x ↦ weightedEigenvalue (radialWeight 3) (radialMeasure 3) 2 Ω 1 * (1 : ℕ → ℝ) x) u ∧
        u ≠ 0) ∧
      ∃ c > 0,
        c / ((radialOuterRadius Ω : ℝ) ^ ((2 : ℝ) - 3 / 2) * lpNorm (radialMeasure 3) Ω 2 1) ≤
          weightedEigenvalue (radialWeight 3) (radialMeasure 3) 2 Ω 1 := by
  have hτ : radialOuterRadius (graphBall SimpleGraph.natRayGraph 0 2) = 2 := by
    rw [natRayGraph_ball_zero_eq 2 (by norm_num),
      show Nat.floor (2 : ℝ) = 2 by norm_num, radialOuterRadius_range]
  have h0_mem : (0 : ℕ) ∈ graphBall SimpleGraph.natRayGraph 0 2 :=
    self_mem_graphBall _ 0 (by norm_num)
  have hsol := exists_isDirichletSol_weightedEigenvalue SimpleGraph.natRayGraph_connected
    (isEdgeWeight_radialWeight 3) (radialMeasure_pos 3) (by norm_num : (1 : ℝ) < 2)
    ⟨0, h0_mem⟩ (w := 1) (fun _ _ ↦ zero_le_one) ⟨0, h0_mem, one_ne_zero⟩
  obtain ⟨c, hc_pos, heig⟩ := cor_eigen_radial_path_subcrit (by norm_num : (1 : ℝ) < 3)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) (by norm_num : (3 : ℝ) / 2 < 2)
  exact ⟨hτ, hsol, c, hc_pos, heig _ ⟨0, h0_mem⟩ (by omega) 1
    (fun _ _ ↦ zero_le_one) ⟨0, h0_mem, one_ne_zero⟩⟩

/-- Joint non-vacuity witness on the canonical $3$-regular tree `regularTreeGraph 3` (`q = 3`,
`p = 2`, `Ω = B(o, 1)`, unit weight `w = 1`): all tree hypotheses hold simultaneously and yield the
explicit positive lower bound `c_{2,3} / ‖1‖_{ℓ^1(B(o, 1))} ≤ λ_{1,2}(B(o, 1), 1)`. -/
theorem nonvacuous_regular_tree (o : RegularTreeVertex 3) :
    let G := regularTreeGraph 3
    let Ω := graphBall G o 1
    G.IsTree ∧
      G.IsRegularOfDegree 3 ∧
      0 < treeCapConst 2 3 ∧
      (∃ u : RegularTreeVertex 3 → ℝ,
        IsDirichletSol G (treeWeight G) (fun _ ↦ 1) 2 Ω
          (fun x ↦ weightedEigenvalue (treeWeight G) (fun _ ↦ 1) 2 Ω 1 *
            (1 : RegularTreeVertex 3 → ℝ) x) u ∧
        u ≠ 0) ∧
      treeCapConst 2 3 / lpNorm (fun _ ↦ 1) Ω 1 1 ≤
        weightedEigenvalue (treeWeight G) (fun _ ↦ 1) 2 Ω 1 := by
  have hInf : Infinite (RegularTreeVertex 3) := infinite_regularTreeVertex (by omega)
  have h0_mem : o ∈ graphBall (regularTreeGraph 3) o 1 :=
    self_mem_graphBall _ o (by norm_num)
  have hsol := exists_isDirichletSol_weightedEigenvalue (isTree_regularTreeGraph 3).connected
    (isEdgeWeight_treeWeight (regularTreeGraph 3)) (fun _ ↦ zero_lt_one)
    (by norm_num : (1 : ℝ) < 2) ⟨o, h0_mem⟩ (w := 1)
    (fun _ _ ↦ zero_le_one) ⟨o, h0_mem, one_ne_zero⟩
  exact ⟨isTree_regularTreeGraph 3, isRegularOfDegree_regularTreeGraph (by omega),
    treeCapConst_pos (by omega) (by norm_num), hsol,
    cor_eigen_tree_regularTree (by omega) (by norm_num) ⟨o, h0_mem⟩
      (fun _ _ ↦ zero_le_one) ⟨o, h0_mem, one_ne_zero⟩⟩

end JointNonVacuity

end Papers.arxiv_2607_08405
