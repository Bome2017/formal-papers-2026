module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shijun Liao, "Spatial symmetry invariance
   of three-dimensional Navier-Stokes turbulence", arXiv:2610.33115 (v1),
   https://arxiv.org/abs/2610.33115, DOI: https://doi.org/10.1017/jfm.2026.12128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Papers.arxiv_2610_33115.KolmogorovApplications
public import Papers.arxiv_2610_33115.RecursiveSymmetry

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetry Continuation (Lemma C) and Spatial Symmetry Invariance Theorem (SSIT)

Formalizes Lemma C (Symmetry Continuation) and the Spatial Symmetry Invariance Theorem (SSIT) from
Section 2 of Liao (`arXiv:2610.33115v1`), together with pressure symmetry invariance, the 3D
Kolmogorov flow specialization from Subsection 3.2, and a non-vacuity joint witness on the
unsteady forced 3D Taylor-Green flow under standard Lean axioms:

1. **Temporal Taylor series representation**: defines `HasTemporalTaylorSeriesOn u t₀ r` via
   `HasFPowerSeriesOnBall` on `FormalMultilinearSeries.ofScalars ℝ` for
   `fun m ↦ velTaylorCoeff m u x t₀ j`, and proves
   `hasTemporalTaylorSeriesOn_of_hasFPowerSeriesOnBall` showing that any convergent power series
   expansion of $\mathbf{u}(\mathbf{x}, t)$ on a ball around $t_0$ uniquely recovers the
   normalized temporal Taylor coefficients $\mathbf{u}^{(m)}(\mathbf{x}, t_0)$.
2. **Lemma C (`Symmetry Continuation`)**: proves `lemmaC_symmetry_continuation` and
   `lemmaC_symmetry_continuation_Ico` by combining Lemma B (`velTaylorCoeff_invariant_all`) with
   uniqueness of convergent power series (`HasSum.unique`) on $|t - t_0| < \rho$.
3. **Spatial Symmetry Invariance Theorem (`SSIT`)**: proves `spatialSymmetryInvarianceTheorem`
   (and `spatialSymmetryInvarianceTheorem_pos` for $t > 0$) on $[0, +\infty)$ via the connectedness
   of $[0, +\infty)$ (`isPreconnected_Ici` and `IsClopen.eq_univ`), where closedness follows from
   temporal continuity and openness follows from Lemma C.
4. **Corollaries and joint non-vacuity witness**: proves pressure symmetry persistence
   `spatialSymmetryInvarianceTheorem_pressure`, the 3D Kolmogorov flow invariance theorem
   `kolmogorov3D_spatialSymmetryInvariance`, and `forcedTaylorGreen_ssit_witness` verifying all
   hypotheses of `spatialSymmetryInvarianceTheorem` jointly on the unsteady Taylor-Green solution.

## Main declarations

- `HasTemporalTaylorSeriesOn`, `hasTemporalTaylorSeriesOn_of_hasFPowerSeriesOnBall`.
- `lemmaC_symmetry_continuation`, `lemmaC_symmetry_continuation_Ico`: Lemma C.
- `spatialSymmetryInvarianceTheorem`, `spatialSymmetryInvarianceTheorem_pos`: SSIT.
- `spatialSymmetryInvarianceTheorem_pressure`: pressure symmetry persistence on $[0, +\infty)$.
- `kolmogorov3D_spatialSymmetryInvariance`: SSIT applied to 3D Kolmogorov flow (`symS3`).
- `forcedTaylorGreen_hasTemporalTaylorSeriesOn`, `forcedTaylorGreen_ssit_witness`: non-vacuity
  witness for SSIT.

## Source correspondence

- `3D-SSIT.tex`, Section 2 (`Lemma:C`, lines 256–264; `SSIT`,
  lines 267–289), Subsection 3.2 (3D Kolmogorov flow, lines 352–375), and Subsection 3.3.3
  (pressure symmetry persistence, line 504).

## Formalization Notes

None in this module. (Note: the statement display of Lemma C in `3D-SSIT.tex` line 257 writes
$t \in [t_0, \rho)$ while the proof on line 264 writes the shifted interval
$t \in [t_0, t_0 + \rho_0)$; `lemmaC_symmetry_continuation_Ico` formalizes the mathematically
accurate shifted interval $t \in [t_0, t_0 + \rho)$.)
-/

public section

namespace Papers.arxiv_2610_33115

open scoped ENNReal

/-! ### 1. Convergent Temporal Taylor Series Representation -/

/-- The velocity field $\mathbf{u}(\mathbf{x}, t)$ admits a convergent temporal Taylor series
$\sum_{m=0}^{\infty} \mathbf{u}^{(m)}(\mathbf{x}, t_0)(t - t_0)^m$ on the ball of radius
$r > 0$ centered at $t_0$ for every spatial point $\mathbf{x} \in \mathbb{R}^3$ and component
$j \in \{0, 1, 2\}$. -/
def HasTemporalTaylorSeriesOn (u : TimeVectorField3) (t₀ : ℝ) (r : ℝ≥0∞) : Prop :=
  0 < r ∧ ∀ (x : Vec3) (j : Fin 3),
    HasFPowerSeriesOnBall (fun t ↦ u x t j)
      (FormalMultilinearSeries.ofScalars ℝ (fun m ↦ velTaylorCoeff m u x t₀ j)) t₀ r

theorem hasTemporalTaylorSeriesOn_def (u : TimeVectorField3) (t₀ : ℝ) (r : ℝ≥0∞) :
    HasTemporalTaylorSeriesOn u t₀ r =
      (0 < r ∧ ∀ (x : Vec3) (j : Fin 3),
        HasFPowerSeriesOnBall (fun t ↦ u x t j)
          (FormalMultilinearSeries.ofScalars ℝ (fun m ↦ velTaylorCoeff m u x t₀ j)) t₀ r) := by
  rfl

private theorem formalMultilinearSeries_eq_ofScalars_of_hasFPowerSeriesOnBall
    {g : ℝ → ℝ} {P : FormalMultilinearSeries ℝ ℝ ℝ} {t₀ : ℝ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall g P t₀ r) :
    P = FormalMultilinearSeries.ofScalars ℝ
      (fun m ↦ ((m.factorial : ℝ)⁻¹) * iteratedDeriv m g t₀) := by
  ext m
  have h1 : iteratedDeriv m g t₀ =
      iteratedFDeriv ℝ m g t₀ (fun _ : Fin m ↦ (1 : ℝ)) :=
    iteratedDeriv_eq_iteratedFDeriv
  have h2 : iteratedFDeriv ℝ m g t₀ (fun _ : Fin m ↦ (1 : ℝ)) =
      ∑ _σ : Equiv.Perm (Fin m), P m (fun _ : Fin m ↦ (1 : ℝ)) :=
    hp.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin m ↦ (1 : ℝ))
  have h3 : (∑ _σ : Equiv.Perm (Fin m), P m (fun _ : Fin m ↦ (1 : ℝ))) =
      (m.factorial : ℝ) * P m (fun _ : Fin m ↦ (1 : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcoeff : ((m.factorial : ℝ)⁻¹) * iteratedDeriv m g t₀ =
      P m (fun _ : Fin m ↦ (1 : ℝ)) := by
    rw [h1, h2, h3, inv_mul_cancel_left₀ hm]
  simp [smul_eq_mul, hcoeff]

/-- Any convergent power series expansion of $\mathbf{u}(\mathbf{x}, t)$ on a ball of radius
$r > 0$ around $t_0$ necessarily has the normalized temporal Taylor coefficients
$\mathbf{u}^{(m)}(\mathbf{x}, t_0)$ and therefore satisfies `HasTemporalTaylorSeriesOn`. -/
theorem hasTemporalTaylorSeriesOn_of_hasFPowerSeriesOnBall {u : TimeVectorField3} {t₀ : ℝ}
    {r : ℝ≥0∞} (hr : 0 < r)
    (hp : ∀ (x : Vec3) (j : Fin 3),
      ∃ P : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (fun t ↦ u x t j) P t₀ r) :
    HasTemporalTaylorSeriesOn u t₀ r := by
  refine ⟨hr, fun x j ↦ ?_⟩
  rcases hp x j with ⟨P, hP⟩
  have hPe : P = FormalMultilinearSeries.ofScalars ℝ (fun m ↦ velTaylorCoeff m u x t₀ j) := by
    rw [formalMultilinearSeries_eq_ofScalars_of_hasFPowerSeriesOnBall hP]
    simp only [velTaylorCoeff_apply]
  rwa [hPe] at hP

/-! ### 2. Lemma C (Symmetry Continuation) -/

/-- **Lemma C (Symmetry Continuation, `3D-SSIT.tex` lines 257–264)**: if $(\mathbf{u}, p)$ is a
smooth $L$-periodic solution of the 3D incompressible Navier-Stokes equations on $t \ge 0$ with
$\tau$-invariant steady forcing $\mathbf{f}$, $\mathbf{u}(\cdot, t_0)$ is $\tau$-invariant at
$t_0 \ge 0$, and $\mathbf{u}$ has a convergent temporal Taylor series at $t_0$ on the ball of
radius $r > 0$, then $\mathbf{u}(\cdot, t)$ remains $\tau$-invariant for all $t$ in the ball
$\mathrm{edist}(t, t_0) < r$. -/
theorem lemmaC_symmetry_continuation {L Re : ℝ} {f : VectorField3} {u : TimeVectorField3}
    {p : TimeScalarField3} (hns : IsIncompressibleNS3D L Re f u p) (τ : AxisIsometry3)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu₀ : IsVectorInvariant τ (fun x ↦ u x t₀))
    (hf : IsVectorInvariant τ f) {r : ℝ≥0∞} (htaylor : HasTemporalTaylorSeriesOn u t₀ r)
    {t : ℝ} (ht : t ∈ Metric.eball t₀ r) :
    IsVectorInvariant τ (fun x ↦ u x t) := by
  refine (isVectorInvariant_iff_forward τ (fun x ↦ u x t)).mpr fun x j ↦ ?_
  have hsum_x : HasSum (fun m : ℕ ↦ velTaylorCoeff m u x t₀ j * (t - t₀) ^ m) (u x t j) := by
    have hs := (htaylor.2 x j).hasSum_sub ht
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs
  have hsum_tx : HasSum
      (fun m : ℕ ↦ velTaylorCoeff m u (τ.apply x) t₀ j * (t - t₀) ^ m)
      (u (τ.apply x) t j) := by
    have hs := (htaylor.2 (τ.apply x) j).hasSum_sub ht
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs
  have hsum_scaled : HasSum
      (fun m : ℕ ↦ velTaylorCoeff m u (τ.apply x) t₀ j * (t - t₀) ^ m)
      ((τ.sign j : ℝ) * u x t j) := by
    refine (hsum_x.mul_left (τ.sign j : ℝ)).congr_fun fun m ↦ ?_
    have hm_inv := (isVectorInvariant_iff_forward τ (fun y ↦ velTaylorCoeff m u y t₀)).mp
      (velTaylorCoeff_invariant_all hns τ ht₀ hu₀ hf m) x j
    rw [hm_inv]
    ring
  exact hsum_tx.unique hsum_scaled

/-- Half-open interval specialization of **Lemma C** (`3D-SSIT.tex` line 264): for a real
convergence radius $\rho > 0$, spatial $\tau$-invariance at $t_0 \ge 0$ persists across
$t \in [t_0, t_0 + \rho)$. -/
theorem lemmaC_symmetry_continuation_Ico {L Re : ℝ} {f : VectorField3} {u : TimeVectorField3}
    {p : TimeScalarField3} (hns : IsIncompressibleNS3D L Re f u p) (τ : AxisIsometry3)
    {t₀ ρ : ℝ} (ht₀ : 0 ≤ t₀) (hρ : 0 < ρ)
    (hu₀ : IsVectorInvariant τ (fun x ↦ u x t₀)) (hf : IsVectorInvariant τ f)
    (htaylor : HasTemporalTaylorSeriesOn u t₀ (ENNReal.ofReal ρ))
    {t : ℝ} (ht : t ∈ Set.Ico t₀ (t₀ + ρ)) :
    IsVectorInvariant τ (fun x ↦ u x t) := by
  refine lemmaC_symmetry_continuation hns τ ht₀ hu₀ hf htaylor ?_
  rw [Metric.mem_eball, eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.1), ENNReal.ofReal_lt_ofReal_iff hρ]
  linarith [ht.2]

/-! ### 3. Spatial Symmetry Invariance Theorem (SSIT) -/

/-- **Spatial Symmetry Invariance Theorem (SSIT, `3D-SSIT.tex` lines 268–288)**: an exact
smooth $L$-periodic solution $(\mathbf{u}, p)$ of the 3D incompressible continuity and
Navier-Stokes equations with $\tau$-invariant initial velocity $\mathbf{u}(\cdot, 0)$ and
$\tau$-invariant steady external force $\mathbf{f}$, admitting a positive-radius temporal Taylor
series for all $t \ge 0$, maintains the spatial symmetry
$\mathbf{u}'(\mathbf{x}', t) = \mathbf{u}(\mathbf{x}, t)$ for all $t \in [0, +\infty)$. -/
theorem spatialSymmetryInvarianceTheorem {L Re : ℝ} {f : VectorField3} {u : TimeVectorField3}
    {p : TimeScalarField3} (hns : IsIncompressibleNS3D L Re f u p) (τ : AxisIsometry3)
    (hu₀ : IsVectorInvariant τ (fun x ↦ u x 0)) (hf : IsVectorInvariant τ f)
    (htaylor : ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      HasTemporalTaylorSeriesOn u t₀ (ENNReal.ofReal ρ)) :
    ∀ t : ℝ, 0 ≤ t → IsVectorInvariant τ (fun x ↦ u x t) := by
  let S : Set (Set.Ici (0 : ℝ)) :=
    {s | IsVectorInvariant τ (fun x ↦ u x (s : ℝ))}
  have hS_ne : S.Nonempty := ⟨⟨0, le_rfl⟩, hu₀⟩
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ (x : Vec3) (j : Fin 3),
        {s : Set.Ici (0 : ℝ) |
          u (τ.apply x) (s : ℝ) j = (τ.sign j : ℝ) * u x (s : ℝ) j} := by
      ext s
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, isVectorInvariant_iff_forward]
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun j ↦ ?_
    have hu_cont : Continuous (fun z : Vec3 × ℝ ↦ u z.1 z.2) := hns.u_smooth.continuous
    have hc1 : Continuous (fun s : Set.Ici (0 : ℝ) ↦ u (τ.apply x) (s : ℝ) j) :=
      (continuous_apply j).comp (hu_cont.comp (continuous_const.prodMk continuous_subtype_val))
    have hc2 : Continuous (fun s : Set.Ici (0 : ℝ) ↦ (τ.sign j : ℝ) * u x (s : ℝ) j) :=
      continuous_const.mul
        ((continuous_apply j).comp (hu_cont.comp (continuous_const.prodMk continuous_subtype_val)))
    exact isClosed_eq hc1 hc2
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    rcases htaylor (s₀ : ℝ) s₀.2 with ⟨ρ, hρ, hts⟩
    have hball : Metric.eball (s₀ : ℝ) (ENNReal.ofReal ρ) ∈ nhds (s₀ : ℝ) :=
      Metric.eball_mem_nhds (s₀ : ℝ) (ENNReal.ofReal_pos.mpr hρ)
    have hpre : Subtype.val ⁻¹' Metric.eball (s₀ : ℝ) (ENNReal.ofReal ρ) ∈ nhds s₀ :=
      continuous_subtype_val.continuousAt hball
    refine Filter.mem_of_superset hpre fun s hs ↦ ?_
    exact lemmaC_symmetry_continuation hns τ s₀.2 hs₀ hf hts hs
  have : PreconnectedSpace (Set.Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht
  have hmem : (⟨t, ht⟩ : Set.Ici (0 : ℝ)) ∈ S := by
    rw [hS_univ]
    trivial
  exact hmem

/-- Strict-positivity formulation of **SSIT** (`3D-SSIT.tex` line 269): under the hypotheses of
`spatialSymmetryInvarianceTheorem`, $\mathbf{u}(\cdot, t)$ is $\tau$-invariant for all
$t > 0$. -/
theorem spatialSymmetryInvarianceTheorem_pos {L Re : ℝ} {f : VectorField3}
    {u : TimeVectorField3} {p : TimeScalarField3} (hns : IsIncompressibleNS3D L Re f u p)
    (τ : AxisIsometry3) (hu₀ : IsVectorInvariant τ (fun x ↦ u x 0))
    (hf : IsVectorInvariant τ f)
    (htaylor : ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      HasTemporalTaylorSeriesOn u t₀ (ENNReal.ofReal ρ)) :
    ∀ t : ℝ, 0 < t → IsVectorInvariant τ (fun x ↦ u x t) :=
  fun t ht ↦ spatialSymmetryInvarianceTheorem hns τ hu₀ hf htaylor t ht.le

/-- **Pressure Spatial Symmetry Invariance (`3D-SSIT.tex` line 504)**: under the hypotheses of
`spatialSymmetryInvarianceTheorem`, the pressure field $p(\cdot, t)$ also maintains the spatial
symmetry $p'(\mathbf{x}', t) = p(\mathbf{x}, t)$ for all $t \in [0, +\infty)$. -/
theorem spatialSymmetryInvarianceTheorem_pressure {L Re : ℝ} {f : VectorField3}
    {u : TimeVectorField3} {p : TimeScalarField3} (hns : IsIncompressibleNS3D L Re f u p)
    (τ : AxisIsometry3) (hu₀ : IsVectorInvariant τ (fun x ↦ u x 0))
    (hf : IsVectorInvariant τ f)
    (htaylor : ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      HasTemporalTaylorSeriesOn u t₀ (ENNReal.ofReal ρ)) :
    ∀ t : ℝ, 0 ≤ t → IsScalarInvariant τ (fun x ↦ p x t) :=
  fun t ht ↦ lemmaB_press_zero hns τ ht
    (spatialSymmetryInvarianceTheorem hns τ hu₀ hf htaylor t ht) hf

/-! ### 4. Application to 3D Kolmogorov Flow and Unsteady Taylor-Green Witness -/

/-- **3D Kolmogorov flow symmetry invariance (`3D-SSIT.tex`, Subsection 3.2, lines 354–375)**:
any exact smooth $1$-periodic solution $(\mathbf{u}, p)$ of the 3D incompressible Navier-Stokes
equations driven by $\mathbf{f}(\mathbf{x}) = (\sin(8\pi z), 0, 0)$ with symmetric initial
velocity `kolmogorov3DInit` and positive-radius temporal Taylor series on $t \ge 0$ maintains
the spatial rotation symmetry $s_3 : \mathbf{x} \mapsto (1-x, 1-y, 1-z)$ in both velocity and
pressure for all $t \in [0, +\infty)$. -/
theorem kolmogorov3D_spatialSymmetryInvariance {Re : ℝ} {u : TimeVectorField3}
    {p : TimeScalarField3} (hns : IsIncompressibleNS3D 1 Re kolmogorov3DForce u p)
    (hu₀ : (fun x ↦ u x 0) = kolmogorov3DInit)
    (htaylor : ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      HasTemporalTaylorSeriesOn u t₀ (ENNReal.ofReal ρ)) :
    ∀ t : ℝ, 0 ≤ t →
      IsVectorInvariant symS3 (fun x ↦ u x t) ∧ IsScalarInvariant symS3 (fun x ↦ p x t) := by
  have hu₀_inv : IsVectorInvariant symS3 (fun x ↦ u x 0) := by
    rw [hu₀]
    exact kolmogorov3DInit_invariant
  intro t ht
  exact ⟨spatialSymmetryInvarianceTheorem hns symS3 hu₀_inv kolmogorov3DForce_invariant
      htaylor t ht,
    spatialSymmetryInvarianceTheorem_pressure hns symS3 hu₀_inv kolmogorov3DForce_invariant
      htaylor t ht⟩

private theorem norm_ofScalars_le (c : ℕ → ℝ) (n : ℕ) :
    ‖(FormalMultilinearSeries.ofScalars (𝕜 := ℝ) ℝ c) n‖ ≤ ‖c n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
  have happ : ((FormalMultilinearSeries.ofScalars (𝕜 := ℝ) ℝ c) n) v =
      c n • ∏ i : Fin n, v i := by
    simp [FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.prod_ofFn]
  rw [happ, smul_eq_mul, norm_mul]
  have hprod : ‖∏ i : Fin n, v i‖ ≤ ∏ i : Fin n, ‖v i‖ := by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    rfl
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- The forced unsteady 3D Taylor-Green velocity `forcedTaylorGreenVel Re` admits a convergent
temporal Taylor series of radius $1$ around every time $t_0 \in \mathbb{R}$. -/
theorem forcedTaylorGreen_hasTemporalTaylorSeriesOn (Re t₀ : ℝ) :
    HasTemporalTaylorSeriesOn (forcedTaylorGreenVel Re) t₀ (ENNReal.ofReal 1) := by
  refine hasTemporalTaylorSeriesOn_of_hasFPowerSeriesOnBall (ENNReal.ofReal_pos.mpr zero_lt_one)
    fun x j ↦ ?_
  let a : ℝ := -2 / Re
  let b : ℝ := Real.exp (-2 * t₀ / Re) * taylorGreenBase x j
  let c : ℕ → ℝ
    | 0 => taylorGreenBase x j + b
    | m + 1 => b * (a ^ (m + 1) / ((m + 1).factorial : ℝ))
  let P : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  refine ⟨P, ?_⟩
  refine
    { r_le := ?_
      r_pos := ENNReal.ofReal_pos.mpr zero_lt_one
      hasSum := ?_ }
  · have hsum_exp : Summable (fun n : ℕ ↦ ‖a‖ ^ n / (n.factorial : ℝ)) := by
      have hs := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ‖a‖).summable
      simpa [NormedSpace.expSeries_apply_eq, NormedSpace.expSeries, div_eq_inv_mul] using hs
    have hsum_shift :
        Summable (fun n : ℕ ↦ ‖b‖ * (‖a‖ ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
      ((summable_nat_add_iff 1).mpr hsum_exp).mul_left ‖b‖
    have hsum_c : Summable (fun n : ℕ ↦ ‖P n‖ * ((1 : NNReal) : ℝ) ^ n) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_shift
      have hle := norm_ofScalars_le c (n + 1)
      have hc_norm : ‖c (n + 1)‖ = ‖b‖ * (‖a‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        simp [c, norm_mul, norm_div, norm_pow]
      simp only [NNReal.coe_one, one_pow, mul_one]
      exact hle.trans_eq hc_norm
    have hle := P.le_radius_of_summable hsum_c
    simpa using hle
  · intro y _
    have hsum_exp : HasSum (fun n : ℕ ↦ (a * y) ^ n / (n.factorial : ℝ)) (Real.exp (a * y)) := by
      have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (a * y)
      rw [← Real.exp_eq_exp_ℝ] at hs
      simpa [NormedSpace.expSeries_apply_eq, NormedSpace.expSeries, div_eq_inv_mul,
        smul_eq_mul] using hs
    have hsum_shift :
        HasSum (fun n : ℕ ↦ (a * y) ^ (n + 1) / ((n + 1).factorial : ℝ))
          (Real.exp (a * y) - 1) := by
      have h0 : (Real.exp (a * y) - 1) +
          ∑ i ∈ Finset.range 1, (a * y) ^ i / (i.factorial : ℝ) = Real.exp (a * y) := by
        simp
      have hsum_exp' :
          HasSum (fun n : ℕ ↦ (a * y) ^ n / (n.factorial : ℝ))
            ((Real.exp (a * y) - 1) + ∑ i ∈ Finset.range 1, (a * y) ^ i / (i.factorial : ℝ)) := by
        rwa [h0]
      exact (hasSum_nat_add_iff 1).mpr hsum_exp'
    have hsum_tail :
        HasSum (fun n : ℕ ↦ c (n + 1) * y ^ (n + 1)) (b * (Real.exp (a * y) - 1)) := by
      refine (hsum_shift.mul_left b).congr_fun fun n ↦ ?_
      simp only [c, mul_pow]
      ring
    have htarget :
        b * (Real.exp (a * y) - 1) + ∑ i ∈ Finset.range 1, (P i fun _ ↦ y) =
          forcedTaylorGreenVel Re x (t₀ + y) j := by
      have hexp_split : Real.exp (-2 * (t₀ + y) / Re) =
          Real.exp (-2 * t₀ / Re) * Real.exp (a * y) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [a]
        ring
      have hp0 : ∑ i ∈ Finset.range 1, (P i fun _ ↦ y) = taylorGreenBase x j + b := by
        simp [P, c]
      rw [hp0, forcedTaylorGreenVel_apply, hexp_split]
      dsimp only [b]
      ring
    rw [← htarget]
    refine (hasSum_nat_add_iff 1).mp ?_
    refine hsum_tail.congr_fun fun n ↦ ?_
    simp [P, smul_eq_mul, mul_comm]

/-- **Joint non-vacuity witness for SSIT**: for every nonzero Reynolds number $Re \ne 0$, the
forced unsteady 3D Taylor-Green solution `(forcedTaylorGreenVel Re, forcedTaylorGreenPress Re)`
satisfies all hypotheses of `spatialSymmetryInvarianceTheorem` simultaneously under both
coordinate reflection $\mathbf{x} \mapsto -\mathbf{x}$ and half-period translation
$\mathbf{x} \mapsto \mathbf{x} + (\pi, \pi, \pi)$, and consequently preserves both spatial
symmetries in velocity and pressure for all $t \ge 0$. -/
theorem forcedTaylorGreen_ssit_witness {Re : ℝ} (hRe : Re ≠ 0) :
    IsIncompressibleNS3D (2 * Real.pi) Re (forcedTaylorGreenForce Re)
      (forcedTaylorGreenVel Re) (forcedTaylorGreenPress Re) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      HasTemporalTaylorSeriesOn (forcedTaylorGreenVel Re) t₀ (ENNReal.ofReal ρ)) ∧
    (∀ t : ℝ, 0 ≤ t →
      IsVectorInvariant (AxisIsometry3.reflection ![0, 0, 0])
        (fun x ↦ forcedTaylorGreenVel Re x t) ∧
      IsVectorInvariant (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi])
        (fun x ↦ forcedTaylorGreenVel Re x t) ∧
      IsScalarInvariant (AxisIsometry3.reflection ![0, 0, 0])
        (fun x ↦ forcedTaylorGreenPress Re x t) ∧
      IsScalarInvariant (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi])
        (fun x ↦ forcedTaylorGreenPress Re x t)) := by
  have hns := forcedTaylorGreen_isIncompressibleNS3D hRe
  have htaylor : ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ ρ : ℝ, 0 < ρ ∧
      HasTemporalTaylorSeriesOn (forcedTaylorGreenVel Re) t₀ (ENNReal.ofReal ρ) :=
    fun t₀ _ ↦ ⟨1, zero_lt_one, forcedTaylorGreen_hasTemporalTaylorSeriesOn Re t₀⟩
  have hforce := forcedTaylorGreenForce_invariant Re
  refine ⟨hns, htaylor, fun t ht ↦ ?_⟩
  exact ⟨spatialSymmetryInvarianceTheorem hns (AxisIsometry3.reflection ![0, 0, 0])
      (forcedTaylorGreenVel_reflection_invariant Re 0) hforce.1 htaylor t ht,
    spatialSymmetryInvarianceTheorem hns (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi])
      (forcedTaylorGreenVel_halfPeriod_invariant Re 0) hforce.2 htaylor t ht,
    spatialSymmetryInvarianceTheorem_pressure hns (AxisIsometry3.reflection ![0, 0, 0])
      (forcedTaylorGreenVel_reflection_invariant Re 0) hforce.1 htaylor t ht,
    spatialSymmetryInvarianceTheorem_pressure hns
      (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi])
      (forcedTaylorGreenVel_halfPeriod_invariant Re 0) hforce.2 htaylor t ht⟩

end Papers.arxiv_2610_33115
