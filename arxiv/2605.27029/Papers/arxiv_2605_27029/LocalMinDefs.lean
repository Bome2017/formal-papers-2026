module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rafael López,
"Generalization of Newton's minimal resistance problem to Riemannian surfaces",
arXiv:2605.27029 (v1), https://arxiv.org/abs/2605.27029.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_27029.GlobalMinimizers

/-!
# Local Minimizer Definitions, Momentum, Hamiltonian, and Conformal Pullbacks

Core definitions and conformal-coordinate pullback lemmas used across Proposition 3.9 and
Section 5 of Rafael López, *Generalization of Newton's minimal
resistance problem to Riemannian surfaces*, `arXiv:2605.27029v1`, proved under standard Lean axioms.

## Main declarations

- **Momentum, Hamiltonian, and second derivative**:
  `Papers.arxiv_2605_27029.GeodesicSurface.graphMomentum`,
  `Papers.arxiv_2605_27029.GeodesicSurface.graphMomentum_eq`,
  `Papers.arxiv_2605_27029.GeodesicSurface.graphHamiltonian`,
  `Papers.arxiv_2605_27029.GeodesicSurface.graphHamiltonian_eq`,
  `Papers.arxiv_2605_27029.GeodesicSurface.secondDeriv_graphLagrangian_snd`,
  `Papers.arxiv_2605_27029.GeodesicSurface.secondDeriv_graphLagrangian_snd_pos_iff`,
  `Papers.arxiv_2605_27029.GeodesicSurface.secondDeriv_graphLagrangian_snd_nonneg_iff`.
- **Local-minimum predicates**:
  `Papers.arxiv_2605_27029.GeodesicSurface.IsWeakLocalMinOn`,
  `Papers.arxiv_2605_27029.GeodesicSurface.IsStrictWeakLocalMinOn`,
  `Papers.arxiv_2605_27029.GeodesicSurface.IsStrictPiecewiseWeakLocalMinOn`,
  `Papers.arxiv_2605_27029.GeodesicSurface.IsBrokenWeakLocalMinOn`,
  `Papers.arxiv_2605_27029.GeodesicSurface.IsStrongLocalMinOn`.
- **Conformal pullback and integrability helpers**:
  `Papers.arxiv_2605_27029.GeodesicSurface.exists_compact_potential_nbhd`,
  `Papers.arxiv_2605_27029.GeodesicSurface.exists_pullback_nbhd_of_potential`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_invRadialPotential_comp`,
  `Papers.arxiv_2605_27029.GeodesicSurface.exists_potential_weakLocalMin`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2605_27029

namespace GeodesicSurface

/-! ### Momentum, Hamiltonian, second derivative, and local-minimum predicates -/

section MomentumAndLocalMin

variable (S : GeodesicSurface)

/-- Conjugate momentum $p_u = \frac{\partial \mathcal{L}}{\partial u'}(u, p)$ of the graph
resistance Lagrangian. -/
def graphMomentum (u p : ℝ) : ℝ := deriv (fun q ↦ S.graphLagrangian u q) p
theorem graphMomentum_def :
    S.graphMomentum = fun u p ↦ deriv (fun q ↦ S.graphLagrangian u q) p := by rfl
@[simp, grind =] theorem graphMomentum_apply (u p : ℝ) :
    S.graphMomentum u p = deriv (fun q ↦ S.graphLagrangian u q) p := by rfl

/-- Explicit closed form $\frac{\partial \mathcal{L}}{\partial u'}(u, p) =
\frac{-2 f(u)^2 p}{(f(u)^2 + p^2)^2}$ on `S.radialDomain`. -/
theorem graphMomentum_eq {u : ℝ} (hu : u ∈ S.radialDomain) (p : ℝ) :
    S.graphMomentum u p = -2 * (S.warping u) ^ 2 * p / ((S.warping u) ^ 2 + p ^ 2) ^ 2 := by
  rw [graphMomentum_apply]
  have hden_pos : 0 < p ^ 2 + (S.warping u) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg p) (S.warping_sq_pos hu)
  have hd_den : HasDerivAt (fun q : ℝ ↦ q ^ 2 + (S.warping u) ^ 2) (2 * p) p :=
    (((hasDerivAt_pow 2 p).add_const ((S.warping u) ^ 2))).congr_deriv (by push_cast; ring)
  have hd :=
    ((hasDerivAt_const p ((S.warping u) ^ 2)).div hd_den hden_pos.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ S.graphLagrangian_apply u q)
  rw [hd.deriv]; ring

/-- Graph Hamiltonian $H(u, p) = \mathcal{L}(u, p) - p \frac{\partial \mathcal{L}}{\partial u'}(u,
p)$. -/
def graphHamiltonian (u p : ℝ) : ℝ := S.graphLagrangian u p - p * S.graphMomentum u p
theorem graphHamiltonian_def :
    S.graphHamiltonian = fun u p ↦ S.graphLagrangian u p - p * S.graphMomentum u p := by rfl
@[simp, grind =] theorem graphHamiltonian_apply (u p : ℝ) :
    S.graphHamiltonian u p = S.graphLagrangian u p - p * S.graphMomentum u p := by rfl

/-- Explicit closed form $H(u, p) = \frac{f(u)^2 (f(u)^2 + 3 p^2)}{(f(u)^2 + p^2)^2}$ on
`S.radialDomain`. -/
theorem graphHamiltonian_eq {u : ℝ} (hu : u ∈ S.radialDomain) (p : ℝ) :
    S.graphHamiltonian u p =
      (S.warping u) ^ 2 * ((S.warping u) ^ 2 + 3 * p ^ 2) / ((S.warping u) ^ 2 + p ^ 2) ^ 2 := by
  rw [graphHamiltonian_apply, S.graphLagrangian_apply, S.graphMomentum_eq hu]
  have hden : (S.warping u) ^ 2 + p ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (S.warping_sq_pos hu) (sq_nonneg p)).ne'
  rw [add_comm (p ^ 2)]; field_simp [hden]; ring

/-- Explicit second partial derivative
$\frac{\partial^2 \mathcal{L}}{\partial u'^2}(u, p) =
\frac{2 f(u)^2 (3 p^2 - f(u)^2)}{(f(u)^2 + p^2)^3}$ on `S.radialDomain`. -/
theorem secondDeriv_graphLagrangian_snd {u : ℝ} (hu : u ∈ S.radialDomain) (p : ℝ) :
    deriv (fun q ↦ deriv (fun r ↦ S.graphLagrangian u r) q) p =
      2 * (S.warping u) ^ 2 * (3 * p ^ 2 - (S.warping u) ^ 2) /
        ((S.warping u) ^ 2 + p ^ 2) ^ 3 := by
  have heq : (fun q ↦ deriv (fun r ↦ S.graphLagrangian u r) q) =
      fun q ↦ -2 * (S.warping u) ^ 2 * q / ((S.warping u) ^ 2 + q ^ 2) ^ 2 :=
    funext fun q ↦ S.graphMomentum_eq hu q
  rw [heq]
  have hden_pos : 0 < (S.warping u) ^ 2 + p ^ 2 :=
    add_pos_of_pos_of_nonneg (S.warping_sq_pos hu) (sq_nonneg p)
  have hd_num : HasDerivAt (fun q : ℝ ↦ -2 * (S.warping u) ^ 2 * q) (-2 * (S.warping u) ^ 2) p :=
    ((hasDerivAt_id p).const_mul (-2 * (S.warping u) ^ 2)).congr_deriv (by ring)
  have hd_in : HasDerivAt (fun q : ℝ ↦ (S.warping u) ^ 2 + q ^ 2) (2 * p) p :=
    ((hasDerivAt_pow 2 p).const_add ((S.warping u) ^ 2)).congr_deriv (by push_cast; ring)
  have hd_den : HasDerivAt (fun q : ℝ ↦ ((S.warping u) ^ 2 + q ^ 2) ^ 2)
      (4 * p * ((S.warping u) ^ 2 + p ^ 2)) p :=
    (hd_in.pow 2).congr_deriv (by push_cast; ring)
  have hd_q := hd_num.div hd_den (pow_ne_zero 2 hden_pos.ne')
  change deriv ((fun q : ℝ ↦ -2 * (S.warping u) ^ 2 * q) /
    (fun q : ℝ ↦ ((S.warping u) ^ 2 + q ^ 2) ^ 2)) p = _
  rw [hd_q.deriv]; field_simp [hden_pos.ne']; ring

/-- Strict positivity equivalence $0 < \frac{\partial^2 \mathcal{L}}{\partial u'^2}(u, p) \iff
f(u)^2 < 3 p^2$. -/
theorem secondDeriv_graphLagrangian_snd_pos_iff {u : ℝ} (hu : u ∈ S.radialDomain) (p : ℝ) :
    0 < deriv (fun q ↦ deriv (fun r ↦ S.graphLagrangian u r) q) p ↔
      (S.warping u) ^ 2 < 3 * p ^ 2 := by
  rw [S.secondDeriv_graphLagrangian_snd hu]
  have hden : 0 < ((S.warping u) ^ 2 + p ^ 2) ^ 3 :=
    pow_pos (add_pos_of_pos_of_nonneg (S.warping_sq_pos hu) (sq_nonneg p)) 3
  have hf2 : 0 < 2 * (S.warping u) ^ 2 := by linarith [S.warping_sq_pos hu]
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hf2, sub_pos]

/-- Nonnegativity equivalence $0 \le \frac{\partial^2 \mathcal{L}}{\partial u'^2}(u, p) \iff
f(u)^2 \le 3 p^2$. -/
theorem secondDeriv_graphLagrangian_snd_nonneg_iff {u : ℝ} (hu : u ∈ S.radialDomain) (p : ℝ) :
    0 ≤ deriv (fun q ↦ deriv (fun r ↦ S.graphLagrangian u r) q) p ↔
      (S.warping u) ^ 2 ≤ 3 * p ^ 2 := by
  rw [S.secondDeriv_graphLagrangian_snd hu]
  have hden : 0 < ((S.warping u) ^ 2 + p ^ 2) ^ 3 :=
    pow_pos (add_pos_of_pos_of_nonneg (S.warping_sq_pos hu) (sq_nonneg p)) 3
  have hf2 : 0 < 2 * (S.warping u) ^ 2 := by linarith [S.warping_sq_pos hu]
  refine ⟨fun h ↦ ?_, fun hle ↦ div_nonneg (mul_nonneg hf2.le (sub_nonneg.mpr hle)) hden.le⟩
  have h1 : 0 ≤ 2 * (S.warping u) ^ 2 * (3 * p ^ 2 - (S.warping u) ^ 2) := by
    have := mul_nonneg h hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at this
  linarith [(mul_nonneg_iff_of_pos_left hf2).mp h1]

/-- Weak local minimizer of `S.resistance` on `[v₀, v₁]` among fixed-endpoint `C¹` profiles. -/
def IsWeakLocalMinOn (u : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  ∃ δ > 0, ∀ w : ℝ → ℝ, ContDiffOn ℝ 1 w (Icc v₀ v₁) →
    (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
    (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
    (∀ v ∈ Icc v₀ v₁, |derivWithin w (Icc v₀ v₁) v - derivWithin u (Icc v₀ v₁) v| < δ) →
    S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁
theorem isWeakLocalMinOn_def (u : ℝ → ℝ) (v₀ v₁ : ℝ) : S.IsWeakLocalMinOn u v₀ v₁ =
    (∃ δ > 0, ∀ w : ℝ → ℝ, ContDiffOn ℝ 1 w (Icc v₀ v₁) →
      (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
      (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
      (∀ v ∈ Icc v₀ v₁, |derivWithin w (Icc v₀ v₁) v - derivWithin u (Icc v₀ v₁) v| < δ) →
      S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁) := by rfl
@[simp, grind =] theorem isWeakLocalMinOn_iff {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsWeakLocalMinOn u v₀ v₁ ↔
      ∃ δ > 0, ∀ w : ℝ → ℝ, ContDiffOn ℝ 1 w (Icc v₀ v₁) →
        (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
        (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
        (∀ v ∈ Icc v₀ v₁, |derivWithin w (Icc v₀ v₁) v - derivWithin u (Icc v₀ v₁) v| < δ) →
        S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁ := by exact Iff.rfl

/-- Strict weak local minimizer of `S.resistance` on `[v₀, v₁]` among fixed-endpoint `C¹`
profiles. -/
def IsStrictWeakLocalMinOn (u : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  ∃ δ > 0, ∀ w : ℝ → ℝ, ContDiffOn ℝ 1 w (Icc v₀ v₁) →
    (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
    (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
    (∀ v ∈ Icc v₀ v₁, |derivWithin w (Icc v₀ v₁) v - derivWithin u (Icc v₀ v₁) v| < δ) →
    ¬ EqOn w u (Icc v₀ v₁) → S.resistance u v₀ v₁ < S.resistance w v₀ v₁
theorem isStrictWeakLocalMinOn_def (u : ℝ → ℝ) (v₀ v₁ : ℝ) : S.IsStrictWeakLocalMinOn u v₀ v₁ =
    (∃ δ > 0, ∀ w : ℝ → ℝ, ContDiffOn ℝ 1 w (Icc v₀ v₁) →
      (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
      (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
      (∀ v ∈ Icc v₀ v₁, |derivWithin w (Icc v₀ v₁) v - derivWithin u (Icc v₀ v₁) v| < δ) →
      ¬ EqOn w u (Icc v₀ v₁) → S.resistance u v₀ v₁ < S.resistance w v₀ v₁) := by rfl
@[simp, grind =] theorem isStrictWeakLocalMinOn_iff {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsStrictWeakLocalMinOn u v₀ v₁ ↔
      ∃ δ > 0, ∀ w : ℝ → ℝ, ContDiffOn ℝ 1 w (Icc v₀ v₁) →
        (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
        (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
        (∀ v ∈ Icc v₀ v₁, |derivWithin w (Icc v₀ v₁) v - derivWithin u (Icc v₀ v₁) v| < δ) →
        ¬ EqOn w u (Icc v₀ v₁) → S.resistance u v₀ v₁ < S.resistance w v₀ v₁ := by exact Iff.rfl

/-- Strict weak local minimizer implies weak local minimizer when `v₀ ≤ v₁`. -/
theorem IsStrictWeakLocalMinOn.isWeakLocalMinOn {u : ℝ → ℝ} {v₀ v₁ : ℝ} (hv : v₀ ≤ v₁)
    (h : S.IsStrictWeakLocalMinOn u v₀ v₁) : S.IsWeakLocalMinOn u v₀ v₁ := by
  obtain ⟨δ, hδ, hmin⟩ := S.isStrictWeakLocalMinOn_iff.mp h
  refine S.isWeakLocalMinOn_iff.mpr ⟨δ, hδ, fun w hw hdom h0 h1 hC0 hC1 ↦ ?_⟩
  by_cases heq : EqOn w u (Icc v₀ v₁)
  · rw [S.resistance_congr heq hv]
  · exact (hmin w hw hdom h0 h1 hC0 hC1 heq).le

/-- Strict weak local minimizer of `S.resistance` on `[v₀, v₁]` among fixed-endpoint
piecewise-`C¹` profiles. -/
def IsStrictPiecewiseWeakLocalMinOn (u : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  ∃ δ > 0, ∀ w : ℝ → ℝ, TauCeti.IsPiecewiseC1On w v₀ v₁ →
    (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
    (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
    (∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ w v → DifferentiableAt ℝ u v →
      |deriv w v - deriv u v| < δ) →
    ¬ EqOn w u (Icc v₀ v₁) → S.resistance u v₀ v₁ < S.resistance w v₀ v₁
theorem isStrictPiecewiseWeakLocalMinOn_def (u : ℝ → ℝ) (v₀ v₁ : ℝ) :
    S.IsStrictPiecewiseWeakLocalMinOn u v₀ v₁ =
      (∃ δ > 0, ∀ w : ℝ → ℝ, TauCeti.IsPiecewiseC1On w v₀ v₁ →
        (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
        (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
        (∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ w v → DifferentiableAt ℝ u v →
          |deriv w v - deriv u v| < δ) →
        ¬ EqOn w u (Icc v₀ v₁) → S.resistance u v₀ v₁ < S.resistance w v₀ v₁) := by rfl
@[simp, grind =] theorem isStrictPiecewiseWeakLocalMinOn_iff {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsStrictPiecewiseWeakLocalMinOn u v₀ v₁ ↔
      ∃ δ > 0, ∀ w : ℝ → ℝ, TauCeti.IsPiecewiseC1On w v₀ v₁ →
        (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
        (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
        (∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ w v → DifferentiableAt ℝ u v →
          |deriv w v - deriv u v| < δ) →
        ¬ EqOn w u (Icc v₀ v₁) → S.resistance u v₀ v₁ < S.resistance w v₀ v₁ := by exact Iff.rfl

/-- Strict piecewise weak local minimizer implies `C¹` strict weak local minimizer when
`v₀ < v₁`. -/
theorem IsStrictPiecewiseWeakLocalMinOn.isStrictWeakLocalMinOn {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hv : v₀ < v₁) (h : S.IsStrictPiecewiseWeakLocalMinOn u v₀ v₁) :
    S.IsStrictWeakLocalMinOn u v₀ v₁ := by
  obtain ⟨δ, hδ, hmin⟩ := S.isStrictPiecewiseWeakLocalMinOn_iff.mp h
  refine S.isStrictWeakLocalMinOn_iff.mpr ⟨δ, hδ, fun w hw hdom h0 h1 hC0 hC1 hne ↦ ?_⟩
  refine hmin w (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le]))
    hdom h0 h1 hC0 (fun v hv_o _ _ ↦ ?_) hne
  have hnb := Icc_mem_nhds hv_o.1 hv_o.2
  rw [← derivWithin_of_mem_nhds hnb, ← derivWithin_of_mem_nhds hnb]
  exact hC1 v (Ioo_subset_Icc_self hv_o)

/-- Parametric piecewise-`C¹` weak local minimizer for broken extremals, allowing both vertical
variations `α ≈ u` and horizontal corner-shifting reparametrizations `β ≈ id` in the `C¹` norm. -/
def IsBrokenWeakLocalMinOn (u : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  ∃ δ > 0, ∀ (α β : ℝ → ℝ), TauCeti.IsPiecewiseC1On α v₀ v₁ → TauCeti.IsPiecewiseC1On β v₀ v₁ →
    (∀ t ∈ Icc v₀ v₁, α t ∈ S.radialDomain) →
    α v₀ = u v₀ → α v₁ = u v₁ → β v₀ = v₀ → β v₁ = v₁ →
    (∀ t ∈ Icc v₀ v₁, |α t - u t| < δ) →
    (∀ t ∈ Ioo v₀ v₁, DifferentiableAt ℝ α t → DifferentiableAt ℝ u t →
      |deriv α t - deriv u t| < δ) →
    (∀ t ∈ Icc v₀ v₁, |β t - t| < δ) →
    (∀ t ∈ Ioo v₀ v₁, DifferentiableAt ℝ β t → |deriv β t - 1| < δ) →
    S.resistance u v₀ v₁ ≤ S.resistanceParametric (fun t ↦ (α t, β t)) v₀ v₁
theorem isBrokenWeakLocalMinOn_def (u : ℝ → ℝ) (v₀ v₁ : ℝ) : S.IsBrokenWeakLocalMinOn u v₀ v₁ =
    (∃ δ > 0, ∀ (α β : ℝ → ℝ), TauCeti.IsPiecewiseC1On α v₀ v₁ → TauCeti.IsPiecewiseC1On β v₀ v₁ →
      (∀ t ∈ Icc v₀ v₁, α t ∈ S.radialDomain) →
      α v₀ = u v₀ → α v₁ = u v₁ → β v₀ = v₀ → β v₁ = v₁ →
      (∀ t ∈ Icc v₀ v₁, |α t - u t| < δ) →
      (∀ t ∈ Ioo v₀ v₁, DifferentiableAt ℝ α t → DifferentiableAt ℝ u t →
        |deriv α t - deriv u t| < δ) →
      (∀ t ∈ Icc v₀ v₁, |β t - t| < δ) →
      (∀ t ∈ Ioo v₀ v₁, DifferentiableAt ℝ β t → |deriv β t - 1| < δ) →
      S.resistance u v₀ v₁ ≤ S.resistanceParametric (fun t ↦ (α t, β t)) v₀ v₁) := by rfl
@[simp, grind =] theorem isBrokenWeakLocalMinOn_iff {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsBrokenWeakLocalMinOn u v₀ v₁ ↔
      ∃ δ > 0, ∀ (α β : ℝ → ℝ), TauCeti.IsPiecewiseC1On α v₀ v₁ → TauCeti.IsPiecewiseC1On β v₀ v₁ →
        (∀ t ∈ Icc v₀ v₁, α t ∈ S.radialDomain) →
        α v₀ = u v₀ → α v₁ = u v₁ → β v₀ = v₀ → β v₁ = v₁ →
        (∀ t ∈ Icc v₀ v₁, |α t - u t| < δ) →
        (∀ t ∈ Ioo v₀ v₁, DifferentiableAt ℝ α t → DifferentiableAt ℝ u t →
          |deriv α t - deriv u t| < δ) →
        (∀ t ∈ Icc v₀ v₁, |β t - t| < δ) →
        (∀ t ∈ Ioo v₀ v₁, DifferentiableAt ℝ β t → |deriv β t - 1| < δ) →
        S.resistance u v₀ v₁ ≤ S.resistanceParametric (fun t ↦ (α t, β t)) v₀ v₁ := by
  exact Iff.rfl

/-- Strong local minimizer of `S.resistance` on `[v₀, v₁]` in the monotone admissible class
$\mathcal{C}_{0,1}^m$ (uniform `C⁰`-neighborhood). -/
def IsStrongLocalMinOn (u : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  ∃ δ > 0, ∀ w ∈ S.AdmissibleMonotone (u v₀) (u v₁) v₀ v₁,
    (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) → S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁
theorem isStrongLocalMinOn_def (u : ℝ → ℝ) (v₀ v₁ : ℝ) : S.IsStrongLocalMinOn u v₀ v₁ =
    (∃ δ > 0, ∀ w ∈ S.AdmissibleMonotone (u v₀) (u v₁) v₀ v₁,
      (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) → S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁) := by rfl
@[simp, grind =] theorem isStrongLocalMinOn_iff {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsStrongLocalMinOn u v₀ v₁ ↔
      ∃ δ > 0, ∀ w ∈ S.AdmissibleMonotone (u v₀) (u v₁) v₀ v₁,
        (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) → S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁ := by
  exact Iff.rfl

/-! ### Conformal-coordinate pullback and integrability helpers -/

/-- Compact buffered interval enclosing `y [v₀, v₁]` inside the open image
`S.radialPotential u₀ '' S.radialDomain`. -/
theorem exists_compact_potential_nbhd {y : ℝ → ℝ} {u₀ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hv : v₀ ≤ v₁) (hy_cont : ContinuousOn y (Icc v₀ v₁))
    (hy_mem : ∀ v ∈ Icc v₀ v₁, y v ∈ S.radialPotential u₀ '' S.radialDomain) :
    ∃ r > 0, ∃ m M : ℝ, (∀ v ∈ Icc v₀ v₁, y v ∈ Icc m M) ∧
      Icc (m - r) (M + r) ⊆ S.radialPotential u₀ '' S.radialDomain := by
  have hne : (Icc v₀ v₁).Nonempty := ⟨v₀, left_mem_Icc.mpr hv⟩
  obtain ⟨vm, hvm, hm⟩ := isCompact_Icc.exists_isMinOn hne hy_cont
  obtain ⟨vM, hvM, hM⟩ := isCompact_Icc.exists_isMaxOn hne hy_cont
  have hU := S.isOpen_image_radialPotential hu₀
  obtain ⟨rm, hrm, hbm⟩ := Metric.isOpen_iff.mp hU (y vm) (hy_mem vm hvm)
  obtain ⟨rM, hrM, hbM⟩ := Metric.isOpen_iff.mp hU (y vM) (hy_mem vM hvM)
  let r : ℝ := min rm rM / 2; have hr : 0 < r := half_pos (lt_min hrm hrM)
  have hr_rm : r ≤ rm / 2 := div_le_div_of_nonneg_right (min_le_left rm rM) zero_le_two
  have hr_rM : r ≤ rM / 2 := div_le_div_of_nonneg_right (min_le_right rm rM) zero_le_two
  have hm_in : y vm - r ∈ S.radialPotential u₀ '' S.radialDomain := hbm <| by
    rw [Metric.mem_ball, Real.dist_eq, show y vm - r - y vm = -r by ring, abs_neg, abs_of_pos hr]
    linarith
  have hM_in : y vM + r ∈ S.radialPotential u₀ '' S.radialDomain := hbM <| by
    rw [Metric.mem_ball, Real.dist_eq, show y vM + r - y vM = r by ring, abs_of_pos hr]
    linarith
  have hconv : Convex ℝ (S.radialPotential u₀ '' S.radialDomain) :=
    ((S.convex_radialDomain.isPreconnected.image _
      (S.contDiffOn_radialPotential hu₀).continuousOn).ordConnected).convex
  have hmM : y vm ≤ y vM := hm hvM
  refine ⟨r, hr, y vm, y vM, fun v hv_m ↦ ⟨hm hv_m, hM hv_m⟩, ?_⟩
  rw [← segment_eq_Icc (by linarith)]; exact hconv.segment_subset hm_in hM_in

/-- Uniform `C⁰`/`C¹` pullback neighborhood from `y = S.radialPotential u₀ ∘ u` back to
`w = S.invRadialPotential u₀ ∘ z`. -/
theorem exists_pullback_nbhd_of_potential {u : ℝ → ℝ} {v₀ v₁ δ By : ℝ}
    (hv : v₀ < v₁) (hu_cont : ContinuousOn u (Icc v₀ v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) (hδ : 0 < δ) (hBy : 0 < By) :
    let u₀ := u v₀; let y := S.radialPotential u₀ ∘ u
    ∃ η > 0, ∀ z : ℝ → ℝ, (∀ v ∈ Icc v₀ v₁, |z v - y v| < η) →
      let w := S.invRadialPotential u₀ ∘ z
      (∀ v ∈ Icc v₀ v₁, z v ∈ S.radialPotential u₀ '' S.radialDomain) ∧
      (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) ∧
      (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) ∧
      (∀ v ∈ Icc v₀ v₁, ∀ dz dy : ℝ, |dz - dy| < η → |dy| ≤ By →
        |S.warping (w v) * dz - S.warping (u v) * dy| < δ) := by
  dsimp only; let u₀ := u v₀; have hu₀ : u₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv.le⟩
  let y := S.radialPotential u₀ ∘ u
  have hy_c : ContinuousOn y (Icc v₀ v₁) :=
    (S.contDiffOn_radialPotential hu₀).continuousOn.comp hu_cont hdom
  obtain ⟨r, hr, m, M, hy_Icc, hK_sub⟩ := S.exists_compact_potential_nbhd hu₀ hv.le hy_c
    (fun v hv_m ↦ ⟨u v, hdom v hv_m, rfl⟩)
  let K : Set ℝ := Icc (m - r) (M + r)
  have hinv_c : ContinuousOn (S.invRadialPotential u₀) K :=
    (S.contDiffOn_invRadialPotential hu₀).continuousOn.mono hK_sub
  have hf_c : ContinuousOn (fun s ↦ S.warping (S.invRadialPotential u₀ s)) K :=
    S.contDiffOn_warping.continuousOn.comp hinv_c fun _ hs ↦
      S.invRadialPotential_mem_radialDomain (hK_sub hs)
  have hK_ne : K.Nonempty := ⟨y v₀, by
    have h0 := hy_Icc v₀ ⟨le_rfl, hv.le⟩; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩⟩
  obtain ⟨sM, hsM, hf_max⟩ := isCompact_Icc.exists_isMaxOn hK_ne hf_c
  let Bf : ℝ := S.warping (S.invRadialPotential u₀ sM) + 1
  have hBf : 0 < Bf := by
    linarith [S.warping_pos _ (S.invRadialPotential_mem_radialDomain (hK_sub hsM))]
  obtain ⟨η₁, hη₁, huc1⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hinv_c) δ hδ
  obtain ⟨η₂, hη₂, huc2⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_c) (δ / (2 * By)) (by positivity)
  let η : ℝ := min (min r (δ / (2 * Bf))) (min η₁ η₂)
  refine ⟨η, lt_min (lt_min hr (by positivity)) (lt_min hη₁ hη₂), fun z hC0 ↦ ?_⟩
  have hz_K : ∀ v ∈ Icc v₀ v₁, z v ∈ K := fun v hv_m ↦ by
    have h0 := hy_Icc v hv_m
    have hd := abs_lt.mp ((hC0 v hv_m).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨by linarith [h0.1, hd.1], by linarith [h0.2, hd.2]⟩
  have hy_K : ∀ v ∈ Icc v₀ v₁, y v ∈ K := fun v hv_m ↦ by
    have h0 := hy_Icc v hv_m; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  refine ⟨fun v hv_m ↦ hK_sub (hz_K v hv_m),
    fun v hv_m ↦ S.invRadialPotential_mem_radialDomain (hK_sub (hz_K v hv_m)),
    fun v hv_m ↦ by
      rw [(S.invRadialPotential_radialPotential hu₀ (hdom v hv_m)).symm, ← Real.dist_eq]
      exact huc1 (z v) (hz_K v hv_m) (y v) (hy_K v hv_m)
        ((hC0 v hv_m).trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    fun v hv_m dz dy hdz hdy ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [show S.warping (S.invRadialPotential u₀ (z v)) * dz - S.warping (u v) * dy =
      S.warping (S.invRadialPotential u₀ (z v)) * (dz - dy) +
        (S.warping (S.invRadialPotential u₀ (z v)) - S.warping (u v)) * dy by ring]
  have h1 : |S.warping (S.invRadialPotential u₀ (z v)) * (dz - dy)| < δ / 2 := by
    rw [abs_mul, abs_of_pos (S.warping_pos _ (S.invRadialPotential_mem_radialDomain
      (hK_sub (hz_K v hv_m))))]
    have hf_le : S.warping (S.invRadialPotential u₀ (z v)) ≤ Bf := by
      have hm_le : S.warping (S.invRadialPotential u₀ (z v)) ≤
          S.warping (S.invRadialPotential u₀ sM) := hf_max (hz_K v hv_m)
      linarith
    have hdz' : |dz - dy| < δ / (2 * Bf) :=
      hdz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc S.warping (S.invRadialPotential u₀ (z v)) * |dz - dy| ≤ Bf * |dz - dy| :=
          mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
      _ < Bf * (δ / (2 * Bf)) := mul_lt_mul_of_pos_left hdz' hBf
      _ = δ / 2 := by field_simp [hBf.ne']
  have h2 : |(S.warping (S.invRadialPotential u₀ (z v)) - S.warping (u v)) * dy| < δ / 2 := by
    rw [abs_mul]
    have hfw : |S.warping (S.invRadialPotential u₀ (z v)) - S.warping (u v)| < δ / (2 * By) := by
      rw [show u v = S.invRadialPotential u₀ (y v) from
        (S.invRadialPotential_radialPotential hu₀ (hdom v hv_m)).symm, ← Real.dist_eq]
      exact huc2 (z v) (hz_K v hv_m) (y v) (hy_K v hv_m)
        ((hC0 v hv_m).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    calc |S.warping (S.invRadialPotential u₀ (z v)) - S.warping (u v)| * |dy|
        ≤ |S.warping (S.invRadialPotential u₀ (z v)) - S.warping (u v)| * By :=
          mul_le_mul_of_nonneg_left hdy (abs_nonneg _)
      _ < (δ / (2 * By)) * By := mul_lt_mul_of_pos_right hfw hBy
      _ = δ / 2 := by field_simp [hBy.ne']
  linarith [abs_add_le (S.warping (S.invRadialPotential u₀ (z v)) * (dz - dy))
    ((S.warping (S.invRadialPotential u₀ (z v)) - S.warping (u v)) * dy)]

/-- Resistance formula along the inverse radial potential pullback `S.invRadialPotential u₀ ∘ z`. -/
theorem resistance_invRadialPotential_comp {u₀ v₀ v₁ : ℝ} {z : ℝ → ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hv : v₀ ≤ v₁) (hz : TauCeti.IsPiecewiseC1On z v₀ v₁)
    (hz_U : ∀ v ∈ Icc v₀ v₁, z v ∈ S.radialPotential u₀ '' S.radialDomain) :
    S.resistance (S.invRadialPotential u₀ ∘ z) v₀ v₁ =
      ∫ v in v₀..v₁, potentialIntegrand (deriv z v) := by
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hw_pw : TauCeti.IsPiecewiseC1On (S.invRadialPotential u₀ ∘ z) v₀ v₁ :=
    ((S.contDiffOn_invRadialPotential hu₀).of_le h1le).comp_isPiecewiseC1On
      hz (by rw [uIcc_of_le hv]; exact hz_U)
  rw [S.resistance_eq_potential_integral hv hw_pw hu₀
    (fun v hv_m ↦ S.invRadialPotential_mem_radialDomain (hz_U v hv_m))]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hv, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  refine Filter.mem_of_superset
    (compl_mem_ae_iff.mpr ((Set.finite_singleton v₁).measure_zero volume)) fun v hne hm ↦ ?_
  have heq : S.radialPotential u₀ ∘ (S.invRadialPotential u₀ ∘ z) =ᶠ[𝓝 v] z := by
    filter_upwards [Icc_mem_nhds hm.1 (lt_of_le_of_ne hm.2 hne)] with t ht
    exact S.radialPotential_invRadialPotential (hz_U t ht)
  rw [heq.deriv_eq, potentialIntegrand_apply]

/-- Transfers `S.IsWeakLocalMinOn u v₀ v₁` to a `C¹` local minimum of
`∫ potentialIntegrand (deriv z)` around `y = S.radialPotential (u v₀) ∘ u`. -/
theorem exists_potential_weakLocalMin {u : ℝ → ℝ} {v₀ v₁ : ℝ} (hv : v₀ < v₁)
    (hu : ContDiffOn ℝ 1 u (Icc v₀ v₁)) (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hmin : S.IsWeakLocalMinOn u v₀ v₁) :
    let y := S.radialPotential (u v₀) ∘ u
    ∃ η > 0, ∀ z : ℝ → ℝ, ContDiffOn ℝ 1 z (Icc v₀ v₁) →
      z v₀ = y v₀ → z v₁ = y v₁ →
      (∀ v ∈ Icc v₀ v₁, |z v - y v| < η) →
      (∀ v ∈ Icc v₀ v₁, |derivWithin z (Icc v₀ v₁) v - derivWithin y (Icc v₀ v₁) v| < η) →
      ∫ v in v₀..v₁, potentialIntegrand (deriv y v) ≤
        ∫ v in v₀..v₁, potentialIntegrand (deriv z v) := by
  dsimp only; obtain ⟨δ, hδ, hmin⟩ := S.isWeakLocalMinOn_iff.mp hmin
  let u₀ := u v₀; have hu₀ : u₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv.le⟩
  let y := S.radialPotential u₀ ∘ u; have hs_u := uniqueDiffOn_Icc hv
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hy_cd : ContDiffOn ℝ 1 y (Icc v₀ v₁) :=
    ((S.contDiffOn_radialPotential hu₀).of_le h1le).comp hu hdom
  have hy'_eq : ∀ v ∈ Icc v₀ v₁,
      derivWithin y (Icc v₀ v₁) v = derivWithin u (Icc v₀ v₁) v / S.warping (u v) := fun v hm ↦ by
    simpa only [div_eq_inv_mul] using
      ((S.hasDerivAt_radialPotential hu₀ (hdom v hm)).comp_hasDerivWithinAt v
        (hu.differentiableOn one_ne_zero v hm).hasDerivWithinAt).derivWithin (hs_u v hm)
  obtain ⟨vM, _, hy'_max⟩ := isCompact_Icc.exists_isMaxOn ⟨v₀, left_mem_Icc.mpr hv.le⟩
    (hy_cd.continuousOn_derivWithin hs_u le_rfl).abs
  let By : ℝ := |derivWithin y (Icc v₀ v₁) vM| + 1
  obtain ⟨η, hη, hpull⟩ := S.exists_pullback_nbhd_of_potential hv hu.continuousOn hdom hδ
    (by positivity : 0 < By)
  refine ⟨η, hη, fun z hz_cd hz0 hz1 hz_C0 hz_C1 ↦ ?_⟩
  obtain ⟨hz_U, hw_dom, hw_C0, hw_dC1⟩ := hpull z hz_C0
  have hw_cd : ContDiffOn ℝ 1 (S.invRadialPotential u₀ ∘ z) (Icc v₀ v₁) :=
    ((S.contDiffOn_invRadialPotential hu₀).of_le h1le).comp hz_cd hz_U
  have hw_C1 : ∀ v ∈ Icc v₀ v₁,
      |derivWithin (S.invRadialPotential u₀ ∘ z) (Icc v₀ v₁) v -
        derivWithin u (Icc v₀ v₁) v| < δ := fun v hm ↦ by
    have hdw := ((S.hasDerivAt_invRadialPotential hu₀ (hz_U v hm)).comp_hasDerivWithinAt v
      (hz_cd.differentiableOn one_ne_zero v hm).hasDerivWithinAt).derivWithin (hs_u v hm)
    have hdu : derivWithin u (Icc v₀ v₁) v = S.warping (u v) * derivWithin y (Icc v₀ v₁) v := by
      rw [hy'_eq v hm, mul_div_cancel₀ _ (S.warping_ne_zero (hdom v hm))]
    have hy'_le : |derivWithin y (Icc v₀ v₁) v| ≤ By := by
      have hm_le : |derivWithin y (Icc v₀ v₁) v| ≤ |derivWithin y (Icc v₀ v₁) vM| := hy'_max hm
      linarith
    rw [hdw, hdu]
    exact hw_dC1 v hm _ _ (hz_C1 v hm) hy'_le
  have hu_res : S.resistance u v₀ v₁ = ∫ v in v₀..v₁, potentialIntegrand (deriv y v) := by
    simpa only [potentialIntegrand_apply] using S.resistance_eq_potential_integral hv.le
      (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le])) hu₀ hdom
  have hw_res := S.resistance_invRadialPotential_comp hu₀ hv.le
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le])) hz_U
  have hw0 : (S.invRadialPotential u₀ ∘ z) v₀ = u v₀ := by
    simpa only [Function.comp_apply, hz0, y] using S.invRadialPotential_radialPotential hu₀ hu₀
  have hw1 : (S.invRadialPotential u₀ ∘ z) v₁ = u v₁ := by
    simpa only [Function.comp_apply, hz1, y] using
      S.invRadialPotential_radialPotential hu₀ (hdom v₁ ⟨hv.le, le_rfl⟩)
  exact hu_res ▸ hw_res ▸ hmin _ hw_cd hw_dom hw0 hw1 hw_C0 hw_C1

/-- Interval integrability of `potentialIntegrand (deriv z v)` for a `C¹` profile on `[v₀, v₁]`. -/
theorem intervalIntegrable_potentialIntegrand_deriv_of_contDiffOn {z : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hv : v₀ < v₁) (hz : ContDiffOn ℝ 1 z (Icc v₀ v₁)) :
    IntervalIntegrable (fun v ↦ potentialIntegrand (deriv z v)) volume v₀ v₁ := by
  have hc : ContinuousOn (fun v ↦ potentialIntegrand (derivWithin z (Icc v₀ v₁) v))
      (uIcc v₀ v₁) := by
    rw [uIcc_of_le hv.le]
    exact continuous_potentialIntegrand.comp_continuousOn
      (hz.continuousOn_derivWithin (uniqueDiffOn_Icc hv) le_rfl)
  refine hc.intervalIntegrable.congr_ae ?_
  rw [uIoc_of_le hv.le, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  refine Filter.mem_of_superset
    (compl_mem_ae_iff.mpr ((Set.finite_singleton v₁).measure_zero volume)) fun v hne hm ↦ ?_
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hm.1 (lt_of_le_of_ne hm.2 hne))]

/-- Interval integrability of `potentialIntegrand (deriv f v)` for a piecewise-`C¹` profile on
`[v₀, v₁]`. -/
theorem intervalIntegrable_potentialIntegrand_pw {f : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hf : TauCeti.IsPiecewiseC1On f v₀ v₁) :
    IntervalIntegrable (fun v ↦ potentialIntegrand (deriv f v)) volume v₀ v₁ := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (continuous_potentialIntegrand.comp_aestronglyMeasurable
      hf.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [potentialIntegrand_apply, Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg (deriv f v)]) (by positivity)

end MomentumAndLocalMin

end GeodesicSurface

end Papers.arxiv_2605_27029
