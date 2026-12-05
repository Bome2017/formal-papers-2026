module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30487.MortensenAction

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Evolutive Hamilton–Jacobi PDE, Viscosity Comparison, and Mortensen Estimate ODE

Formalization of the Hamilton–Jacobi and Mortensen maximum-likelihood ODE machinery in Section
III (lines 560–740) of Umesh Vaidya, *"Discovering the Kalman-Bucy-Koopman Filter"*
(`arXiv:2606.30487v1`):

* Time-dependent Hamilton–Jacobi Hamiltonians `hjHamiltonian` (`HJequation`, Eq. (23), and
  `HJequationPhi`, Eqs. (33)–(34));
* Classical and Crandall–Lions viscosity subsolutions/supersolutions/solutions on
  $\mathbb{R}^n \times (0, T]$, classical-to-viscosity bridges, and proved Crandall–Lions
  comparison theorems both under spatial asymptotic domination (`IsAsymptoticallyDominatedOn`) and
  under coercive Koopman-coordinate barrier growth (`IsSubBarrierGrowth`, `IsKoopmanComparableOn`),
  the latter accommodating bounded differences such as constant-bias output residuals whenever
  $\|\Phi(x)\| \to \infty$;
* Smooth $C^2$ derivation of the corrected Mortensen maximum-likelihood ODE (Eq. (29), with
  transposed output Jacobian $(J_h)^\top$) plus concrete
  `Fin 2` counterexample `erratum_eq29_missing_transpose` disproving the un-transposed expression.

## Main declarations

* `hjHamiltonian`, `hjHamiltonian_def`: evolutive HJ Hamiltonian in state or Koopman coordinates.
* `IsClassicalHJSubsol`, `IsClassicalHJSupersol`, `IsClassicalHJSol`,
  `IsViscosityHJSubsol`, `IsViscosityHJSupersol`, `IsViscosityHJSol`: classical and Crandall–Lions
  viscosity solution notions, plus `IsClassicalHJSubsol.isViscosityHJSubsol` and
  `IsClassicalHJSupersol.isViscosityHJSupersol`.
* `IsAsymptoticallyDominatedOn`, `IsSubBarrierGrowth`, `IsKoopmanComparableOn`,
  `comparison_viscositySubsol_classicalSupersol`,
  `comparison_classicalSubsol_viscositySupersol`,
  `comparison_viscositySubsol_classicalSupersol_of_koopmanGrowth`,
  `comparison_classicalSubsol_viscositySupersol_of_koopmanGrowth`: Crandall–Lions comparison
  principles on $\mathbb{R}^n \times [0, T]$.
* `hasDerivAt_mortensenEstimate_of_classicalHJ`, `erratum_eq29_missing_transpose`: Mortensen
  maximum-likelihood ODE (Eq. (29)) and transpose erratum
  counterexample.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section III
(lines 560–740): Eqs. (22)–(29), Assumption 1, and
Eqs. (32)–(35).

## Formalization Notes

* Lines 675 & 887 (Eq. (29) `\label{diffeqn_maximalestimate}` and KBK filter box): omits the
  transpose on $\partial h / \partial x$ (disproved in `erratum_eq29_missing_transpose`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section HJPDEAndViscosity

/-- Evolutive Hamilton–Jacobi Hamiltonian for nonlinear Mortensen/KBK filtering:
`H(x, p, t) = ⟪p, f x⟫ + (1/2) ⟪p, M(x) p⟫ - (1/2) ⟪y t - h x, Q⁻¹ (y t - h x)⟫`. -/
noncomputable def hjHamiltonian {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m))
    (x p : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ⟪p, f x⟫_ℝ + (1 / 2 : ℝ) * ⟪p, matCLM (M x) p⟫_ℝ -
    (1 / 2 : ℝ) * ⟪y t - h x, matCLM Q⁻¹ (y t - h x)⟫_ℝ

theorem hjHamiltonian_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m))
    (x p : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    hjHamiltonian f h M Q y x p t =
      ⟪p, f x⟫_ℝ + (1 / 2 : ℝ) * ⟪p, matCLM (M x) p⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y t - h x, matCLM Q⁻¹ (y t - h x)⟫_ℝ := rfl

/-- Classical HJ subsolution `∂_t V + H(x, ∇_x V, t) ≤ 0` on `ℝⁿ × [0, T]`. -/
def IsClassicalHJSubsol {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (T : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ V q.1 q.2) (univ ×ˢ Icc 0 T) ∧
  ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Ioc 0 T,
    ∃ (vt : ℝ) (gx : EuclideanSpace ℝ (Fin n)),
      HasDerivWithinAt (V x) vt (Icc 0 T) t ∧
      HasGradientAt (fun y ↦ V y t) gx x ∧
      vt + H x gx t ≤ 0

/-- Classical HJ supersolution `0 ≤ ∂_t V + H(x, ∇_x V, t)` on `ℝⁿ × [0, T]`. -/
def IsClassicalHJSupersol {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (T : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ V q.1 q.2) (univ ×ˢ Icc 0 T) ∧
  ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Ioc 0 T,
    ∃ (vt : ℝ) (gx : EuclideanSpace ℝ (Fin n)),
      HasDerivWithinAt (V x) vt (Icc 0 T) t ∧
      HasGradientAt (fun y ↦ V y t) gx x ∧
      0 ≤ vt + H x gx t

/-- Classical HJ solution `∂_t V + H(x, ∇_x V, t) = 0` on `ℝⁿ × [0, T]`. -/
def IsClassicalHJSol {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (T : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ V q.1 q.2) (univ ×ˢ Icc 0 T) ∧
  ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Ioc 0 T,
    ∃ (vt : ℝ) (gx : EuclideanSpace ℝ (Fin n)),
      HasDerivWithinAt (V x) vt (Icc 0 T) t ∧
      HasGradientAt (fun y ↦ V y t) gx x ∧
      vt + H x gx t = 0

theorem IsClassicalHJSol.subsol {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hV : IsClassicalHJSol H T V) : IsClassicalHJSubsol H T V :=
  ⟨hV.1, fun x t ht ↦ by
    obtain ⟨vt, gx, hdt, hdx, heq⟩ := hV.2 x t ht
    exact ⟨vt, gx, hdt, hdx, heq.le⟩⟩

theorem IsClassicalHJSol.supersol {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hV : IsClassicalHJSol H T V) : IsClassicalHJSupersol H T V :=
  ⟨hV.1, fun x t ht ↦ by
    obtain ⟨vt, gx, hdt, hdx, heq⟩ := hV.2 x t ht
    exact ⟨vt, gx, hdt, hdx, heq.ge⟩⟩

/-- Crandall–Lions viscosity subsolution on `ℝⁿ × (0, T]`. -/
def IsViscosityHJSubsol {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u q.1 q.2) (univ ×ˢ Icc 0 T) ∧
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ}, t₀ ∈ Ioc 0 T →
    ∀ (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (gx : EuclideanSpace ℝ (Fin n)) (gt : ℝ),
      HasGradientAt (fun y ↦ φ (y, t₀)) gx x₀ →
      HasDerivWithinAt (fun τ ↦ φ (x₀, τ)) gt (Icc 0 T) t₀ →
      IsLocalMaxOn (fun q ↦ u q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (x₀, t₀) →
      gt + H x₀ gx t₀ ≤ 0

/-- Crandall–Lions viscosity supersolution on `ℝⁿ × (0, T]`. -/
def IsViscosityHJSupersol {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (T : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ v q.1 q.2) (univ ×ˢ Icc 0 T) ∧
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ}, t₀ ∈ Ioc 0 T →
    ∀ (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (gx : EuclideanSpace ℝ (Fin n)) (gt : ℝ),
      HasGradientAt (fun y ↦ φ (y, t₀)) gx x₀ →
      HasDerivWithinAt (fun τ ↦ φ (x₀, τ)) gt (Icc 0 T) t₀ →
      IsLocalMinOn (fun q ↦ v q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (x₀, t₀) →
      0 ≤ gt + H x₀ gx t₀

/-- Crandall–Lions viscosity solution on `ℝⁿ × (0, T]`. -/
def IsViscosityHJSol {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (T : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  IsViscosityHJSubsol H T V ∧ IsViscosityHJSupersol H T V

private lemma isLocalMax_slice_x {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    (hmax : IsLocalMaxOn (fun q ↦ u q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (x₀, t₀)) :
    IsLocalMax (fun y ↦ u y t₀ - φ (y, t₀)) x₀ := by
  simp only [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
  have htend : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t₀)) (𝓝 x₀) (𝓝 (x₀, t₀)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [htend.eventually hmax] with y hy
  exact hy ⟨mem_univ y, ht₀⟩

private lemma isLocalMin_slice_x {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    (hmin : IsLocalMinOn (fun q ↦ v q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (x₀, t₀)) :
    IsLocalMin (fun y ↦ v y t₀ - φ (y, t₀)) x₀ := by
  simp only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  have htend : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t₀)) (𝓝 x₀) (𝓝 (x₀, t₀)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [htend.eventually hmin] with y hy
  exact hy ⟨mem_univ y, ht₀⟩

private lemma isLocalMaxOn_slice_t {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hmax : IsLocalMaxOn (fun q ↦ u q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (x₀, t₀)) :
    IsLocalMaxOn (fun τ ↦ u x₀ τ - φ (x₀, τ)) (Icc 0 T) t₀ := by
  simp only [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
  have htend : Tendsto (fun τ : ℝ ↦ (x₀, τ)) (𝓝 t₀) (𝓝 (x₀, t₀)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [htend.eventually hmax] with τ hτ hτI
  exact hτ ⟨mem_univ x₀, hτI⟩

private lemma isLocalMinOn_slice_t {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hmin : IsLocalMinOn (fun q ↦ v q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (x₀, t₀)) :
    IsLocalMinOn (fun τ ↦ v x₀ τ - φ (x₀, τ)) (Icc 0 T) t₀ := by
  simp only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  have htend : Tendsto (fun τ : ℝ ↦ (x₀, τ)) (𝓝 t₀) (𝓝 (x₀, t₀)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [htend.eventually hmin] with τ hτ hτI
  exact hτ ⟨mem_univ x₀, hτI⟩

private lemma leftDeriv_le_of_isLocalMaxOn_Ioc {T t₀ g' φ' : ℝ} {g φ : ℝ → ℝ}
    (ht₀ : t₀ ∈ Ioc 0 T)
    (hg : HasDerivWithinAt g g' (Icc 0 T) t₀) (hφ : HasDerivWithinAt φ φ' (Icc 0 T) t₀)
    (hmax : IsLocalMaxOn (fun τ ↦ g τ - φ τ) (Icc 0 T) t₀) :
    φ' ≤ g' := by
  have hd : HasDerivWithinAt (fun τ ↦ g τ - φ τ) (g' - φ') (Icc 0 T) t₀ := hg.fun_sub hφ
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hmem : Ioo 0 t₀ ∈ 𝓝[<] t₀ := Ioo_mem_nhdsLT ht₀.1
  have hle : 𝓝[<] t₀ ≤ 𝓝[Icc 0 T \ {t₀}] t₀ :=
    le_inf nhdsWithin_le_nhds <| le_principal_iff.mpr <|
      mem_of_superset hmem fun τ hτ ↦ ⟨⟨hτ.1.le, hτ.2.le.trans ht₀.2⟩, ne_of_lt hτ.2⟩
  have hsl : Tendsto (slope (fun τ ↦ g τ - φ τ) t₀) (𝓝[<] t₀) (𝓝 (g' - φ')) :=
    hd.mono_left hle
  have hmax_ev : ∀ᶠ τ in 𝓝[<] t₀, (0 : ℝ) ≤ slope (fun τ ↦ g τ - φ τ) t₀ τ := by
    simp only [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
    have ht_lt : ∀ᶠ τ in 𝓝[<] t₀, τ ∈ Icc 0 T ∧ τ < t₀ := by
      filter_upwards [hmem] with τ hτ
      exact ⟨⟨hτ.1.le, hτ.2.le.trans ht₀.2⟩, hτ.2⟩
    have hnh : 𝓝[<] t₀ ≤ 𝓝 t₀ := nhdsWithin_le_nhds
    filter_upwards [hnh hmax, ht_lt] with τ hτ ⟨hτI, hlt⟩
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hτ hτI)) (sub_nonpos.mpr hlt.le)
  have h0 : (0 : ℝ) ≤ g' - φ' := ge_of_tendsto hsl hmax_ev
  linarith

private lemma le_leftDeriv_of_isLocalMinOn_Ioc {T t₀ g' φ' : ℝ} {g φ : ℝ → ℝ}
    (ht₀ : t₀ ∈ Ioc 0 T)
    (hg : HasDerivWithinAt g g' (Icc 0 T) t₀) (hφ : HasDerivWithinAt φ φ' (Icc 0 T) t₀)
    (hmin : IsLocalMinOn (fun τ ↦ g τ - φ τ) (Icc 0 T) t₀) :
    g' ≤ φ' := by
  have hmax : IsLocalMaxOn (fun τ ↦ (-g τ) - (-φ τ)) (Icc 0 T) t₀ := by
    convert hmin.neg using 1
    ext τ
    ring
  have hle := leftDeriv_le_of_isLocalMaxOn_Ioc ht₀ hg.fun_neg hφ.fun_neg hmax
  linarith

/-- Every classical HJ subsolution is a Crandall–Lions viscosity subsolution on `ℝⁿ × (0, T]`. -/
theorem IsClassicalHJSubsol.isViscosityHJSubsol {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalHJSubsol H T u) : IsViscosityHJSubsol H T u := by
  refine ⟨hu.1, fun x₀ t₀ ht₀ φ gx gt hgx hgt hmax ↦ ?_⟩
  obtain ⟨ut, ux, hudt, hudx, hpde⟩ := hu.2 x₀ t₀ ht₀
  have hgrad_eq : ux = gx := by
    have hloc := isLocalMax_slice_x (Ioc_subset_Icc_self ht₀) hmax
    have hfd : fderiv ℝ (fun y ↦ u y t₀ - φ (y, t₀)) x₀ = 0 := hloc.fderiv_eq_zero
    have hsub : HasFDerivAt (fun y ↦ u y t₀ - φ (y, t₀))
        (InnerProductSpace.toDual ℝ _ (ux - gx)) x₀ := by
      simpa only [map_sub] using hudx.hasFDerivAt.fun_sub hgx.hasFDerivAt
    have h0 : ux - gx = 0 := (InnerProductSpace.toDual ℝ _).injective <| by
      rw [map_zero, ← hsub.fderiv, hfd]
    exact sub_eq_zero.mp h0
  have hdt_le : gt ≤ ut :=
    leftDeriv_le_of_isLocalMaxOn_Ioc ht₀ hudt hgt (isLocalMaxOn_slice_t hmax)
  linarith [hgrad_eq ▸ hpde]

/-- Every classical HJ supersolution is a Crandall–Lions viscosity supersolution on
`ℝⁿ × (0, T]`. -/
theorem IsClassicalHJSupersol.isViscosityHJSupersol {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : IsClassicalHJSupersol H T v) : IsViscosityHJSupersol H T v := by
  refine ⟨hv.1, fun x₀ t₀ ht₀ φ gx gt hgx hgt hmin ↦ ?_⟩
  obtain ⟨vt, vx, hvdt, hvdx, hpde⟩ := hv.2 x₀ t₀ ht₀
  have hgrad_eq : vx = gx := by
    have hloc := isLocalMin_slice_x (Ioc_subset_Icc_self ht₀) hmin
    have hfd : fderiv ℝ (fun y ↦ v y t₀ - φ (y, t₀)) x₀ = 0 := hloc.fderiv_eq_zero
    have hsub : HasFDerivAt (fun y ↦ v y t₀ - φ (y, t₀))
        (InnerProductSpace.toDual ℝ _ (vx - gx)) x₀ := by
      simpa only [map_sub] using hvdx.hasFDerivAt.fun_sub hgx.hasFDerivAt
    have h0 : vx - gx = 0 := (InnerProductSpace.toDual ℝ _).injective <| by
      rw [map_zero, ← hsub.fderiv, hfd]
    exact sub_eq_zero.mp h0
  have hdt_ge : vt ≤ gt :=
    le_leftDeriv_of_isLocalMinOn_Ioc ht₀ hvdt hgt (isLocalMinOn_slice_t hmin)
  linarith [hgrad_eq ▸ hpde]

/-- Spatial asymptotic domination predicate:
`limsup_{‖x‖ → ∞} sup_{t ∈ [0, T]} (u x t - v x t) ≤ 0`. -/
def IsAsymptoticallyDominatedOn {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ η > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → ∀ t ∈ Icc 0 T, u x t - v x t ≤ η

private lemma exists_interior_ball_max_of_asymp {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ}
    (hw_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ w q.1 q.2) (univ ×ˢ Icc 0 T))
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hpos : 0 < w x₀ t₀)
    (hasymp : ∀ η > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ →
      ∀ t ∈ Icc 0 T, w x t ≤ η) :
    ∃ (xm : EuclideanSpace ℝ (Fin n)) (tm : ℝ), tm ∈ Icc 0 T ∧ 0 < w xm tm ∧
      IsLocalMaxOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ w q.1 q.2)
        (univ ×ˢ Icc 0 T) (xm, tm) := by
  let θ : ℝ := w x₀ t₀ / 2
  have hθ : 0 < θ := half_pos hpos
  obtain ⟨R₀, _, hR₀⟩ := hasymp θ hθ
  let R : ℝ := max R₀ (‖x₀‖ + 1)
  have hx₀_mem : (x₀, t₀) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc 0 T := by
    refine ⟨?_, ht₀⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_of_le_right (by linarith)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc 0 T) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).prod isCompact_Icc
  have hcont_sub : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ w q.1 q.2)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc 0 T) :=
    hw_cont.mono (Set.prod_mono (subset_univ _) Subset.rfl)
  obtain ⟨⟨xm, tm⟩, hmem, hmax_ball⟩ := hcomp.exists_isMaxOn ⟨(x₀, t₀), hx₀_mem⟩ hcont_sub
  have hval_ge : w x₀ t₀ ≤ w xm tm := hmax_ball hx₀_mem
  have hxm_lt : ‖xm‖ < R := by
    by_contra hge
    push Not at hge
    have hle := hR₀ xm ((le_max_left R₀ (‖x₀‖ + 1)).trans hge) tm hmem.2
    dsimp only [θ] at hle
    linarith [hval_ge]
  have hball_mem : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∈ 𝓝 xm :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hxm_lt)
  refine ⟨xm, tm, hmem.2, lt_of_lt_of_le hpos hval_ge, ?_⟩
  simp only [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (xm, tm)).eventually hball_mem] with
    q hq hq_set
  exact hmax_ball ⟨Metric.ball_subset_closedBall hq, hq_set.2⟩

private lemma pos_of_mem_Icc_of_lt_of_zero_le {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h0 : ∀ z, u z 0 ≤ v z 0) (ht : t ∈ Icc 0 T) (hgt : v x t < u x t) : 0 < t := by
  by_contra hle
  have hteq : t = 0 := le_antisymm (not_lt.mp hle) ht.1
  rw [hteq] at hgt
  exact hgt.not_ge (h0 x)

private lemma exists_perturbed_interior_max {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ}
    (hu_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u q.1 q.2) (univ ×ˢ Icc 0 T))
    (hv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ v q.1 q.2) (univ ×ˢ Icc 0 T))
    (h0 : ∀ x, u x 0 ≤ v x 0) (hasymp : IsAsymptoticallyDominatedOn u v T)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ Icc 0 T) (hgt : v x t < u x t) :
    ∃ (ε : ℝ) (xm : EuclideanSpace ℝ (Fin n)) (tm : ℝ), 0 < ε ∧ tm ∈ Ioc 0 T ∧
      IsLocalMaxOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u q.1 q.2 - v q.1 q.2 - ε * q.2)
        (univ ×ˢ Icc 0 T) (xm, tm) := by
  let diff : ℝ := u x t - v x t
  have hdiff_pos : 0 < diff := sub_pos.mpr hgt
  have ht_pos : 0 < t := pos_of_mem_Icc_of_lt_of_zero_le h0 ht hgt
  let ε : ℝ := diff / (2 * T)
  have hT_pos : 0 < T := lt_of_lt_of_le ht_pos ht.2
  have hε_pos : 0 < ε := by positivity
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y τ ↦ u y τ - v y τ - ε * τ
  have hw_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ w q.1 q.2)
      (univ ×ˢ Icc 0 T) :=
    (hu_cont.sub hv_cont).sub (continuous_const.mul continuous_snd).continuousOn
  have hw_pos : 0 < w x t := by
    have hεt : ε * t ≤ diff / 2 := by
      dsimp only [ε]
      calc (diff / (2 * T)) * t ≤ (diff / (2 * T)) * T := by gcongr; exact ht.2
        _ = diff / 2 := by field_simp
    dsimp only [w]
    linarith
  have hw_asymp : ∀ η > 0, ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin n), R ≤ ‖y‖ →
      ∀ τ ∈ Icc 0 T, w y τ ≤ η := fun η hη ↦ by
    obtain ⟨R, hR, hy⟩ := hasymp η hη
    refine ⟨R, hR, fun y hyR τ hτ ↦ ?_⟩
    dsimp only [w]
    have hnn : 0 ≤ ε * τ := mul_nonneg hε_pos.le hτ.1
    linarith [hy y hyR τ hτ]
  obtain ⟨xm, tm, htm_Icc, hwm_pos, hmax⟩ :=
    exists_interior_ball_max_of_asymp hw_cont ht hw_pos hw_asymp
  have htm_pos : 0 < tm := by
    by_contra hle
    have htm0 : tm = 0 := le_antisymm (not_lt.mp hle) htm_Icc.1
    rw [htm0] at hwm_pos
    dsimp only [w] at hwm_pos
    linarith [h0 xm]
  exact ⟨ε, xm, tm, hε_pos, ⟨htm_pos, htm_Icc.2⟩, hmax⟩

/-- **Crandall–Lions comparison theorem (viscosity subsolution vs. classical supersolution)**:
if `u` is a viscosity subsolution and `v` is a classical supersolution on `ℝⁿ × [0, T]` with
`u(·, 0) ≤ v(·, 0)` and `IsAsymptoticallyDominatedOn u v T`, then `u ≤ v` on `ℝⁿ × [0, T]`. -/
theorem comparison_viscositySubsol_classicalSupersol {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsViscosityHJSubsol H T u) (hv : IsClassicalHJSupersol H T v)
    (h0 : ∀ x, u x 0 ≤ v x 0) (hasymp : IsAsymptoticallyDominatedOn u v T) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc 0 T, u x t ≤ v x t := by
  intro x t ht
  by_contra hgt
  push Not at hgt
  obtain ⟨ε, xm, tm, _, htm_Ioc, hmax⟩ :=
    exists_perturbed_interior_max hu.1 hv.1 h0 hasymp ht hgt
  obtain ⟨vt, vx, hvdt, hvdx, hpde⟩ := hv.2 xm tm htm_Ioc
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ v q.1 q.2 + ε * q.2
  have hφ_x : HasGradientAt (fun y ↦ φ (y, tm)) vx xm := by
    have h1 : HasFDerivAt (fun y ↦ φ (y, tm)) (InnerProductSpace.toDual ℝ _ vx) xm := by
      simpa only [add_zero] using hvdx.hasFDerivAt.fun_add (hasFDerivAt_const (ε * tm) xm)
    exact hasGradientAt_iff_hasFDerivAt.mpr h1
  have hφ_t : HasDerivWithinAt (fun τ ↦ φ (xm, τ)) (vt + ε) (Icc 0 T) tm := by
    convert hvdt.fun_add ((hasDerivWithinAt_id tm (Icc 0 T)).const_mul ε) using 1 <;> simp [φ]
  have hmax_φ : IsLocalMaxOn (fun q ↦ u q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (xm, tm) := by
    convert hmax using 1
    ext q
    dsimp only [φ]
    ring
  have hsub := hu.2 xm htm_Ioc φ vx (vt + ε) hφ_x hφ_t hmax_φ
  linarith

/-- **Crandall–Lions comparison theorem (classical subsolution vs. viscosity supersolution)**:
if `u` is a classical subsolution and `v` is a viscosity supersolution on `ℝⁿ × [0, T]` with
`u(·, 0) ≤ v(·, 0)` and `IsAsymptoticallyDominatedOn u v T`, then `u ≤ v` on `ℝⁿ × [0, T]`. -/
theorem comparison_classicalSubsol_viscositySupersol {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalHJSubsol H T u) (hv : IsViscosityHJSupersol H T v)
    (h0 : ∀ x, u x 0 ≤ v x 0) (hasymp : IsAsymptoticallyDominatedOn u v T) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc 0 T, u x t ≤ v x t := by
  intro x t ht
  by_contra hgt
  push Not at hgt
  obtain ⟨ε, xm, tm, _, htm_Ioc, hmax⟩ :=
    exists_perturbed_interior_max hu.1 hv.1 h0 hasymp ht hgt
  obtain ⟨ut, ux, hudt, hudx, hpde⟩ := hu.2 xm tm htm_Ioc
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ u q.1 q.2 - ε * q.2
  have hφ_x : HasGradientAt (fun y ↦ φ (y, tm)) ux xm := by
    have h1 : HasFDerivAt (fun y ↦ φ (y, tm)) (InnerProductSpace.toDual ℝ _ ux) xm := by
      simpa only [sub_zero] using hudx.hasFDerivAt.fun_sub (hasFDerivAt_const (ε * tm) xm)
    exact hasGradientAt_iff_hasFDerivAt.mpr h1
  have hφ_t : HasDerivWithinAt (fun τ ↦ φ (xm, τ)) (ut - ε) (Icc 0 T) tm := by
    convert hudt.fun_sub ((hasDerivWithinAt_id tm (Icc 0 T)).const_mul ε) using 1 <;> simp [φ]
  have hmin_φ : IsLocalMinOn (fun q ↦ v q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (xm, tm) := by
    convert hmax.neg using 1
    ext q
    dsimp only [φ]
    ring
  have hsup := hv.2 xm htm_Ioc φ ux (ut - ε) hφ_x hφ_t hmin_φ
  linarith

/-- Spatial growth dominance relative to a nonnegative barrier `ψ : ℝⁿ → ℝ`:
for every `ε > 0`, `u(x, t) - v(x, t) - ε * ψ(x) ≤ 0` outside a sufficiently large ball,
allowing bounded or growing differences `u - v = o(ψ)` without requiring `u - v → 0` at `∞`. -/
def IsSubBarrierGrowth {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ ε > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → ∀ t ∈ Icc 0 T,
    u x t - v x t ≤ ε * ψ x

/-- Any uniformly bounded difference `u(x, t) - v(x, t) ≤ C` satisfies `IsSubBarrierGrowth ψ u v T`
for every coercive barrier `ψ` (`ψ(x) → +∞` as `‖x‖ → ∞`). -/
theorem isSubBarrierGrowth_of_bddAbove_coercive {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T C : ℝ}
    (hbd : ∀ x, ∀ t ∈ Icc 0 T, u x t - v x t ≤ C)
    (hcoerc : ∀ M : ℝ, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → M ≤ ψ x) :
    IsSubBarrierGrowth ψ u v T := fun ε hε ↦ by
  obtain ⟨R, hR, hM⟩ := hcoerc (C / ε)
  refine ⟨R, hR, fun x hx t ht ↦ ?_⟩
  have h1 : C ≤ ε * ψ x := (div_le_iff₀ hε).mp (hM x hx) |>.trans_eq (mul_comm _ _)
  exact (hbd x t ht).trans h1

/-- Any `IsAsymptoticallyDominatedOn u v T` implies `IsSubBarrierGrowth ψ u v T` whenever `ψ ≥ 1`
everywhere. -/
theorem isSubBarrierGrowth_of_isAsymptoticallyDominatedOn {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ}
    (hψ1 : ∀ x, 1 ≤ ψ x) (hdom : IsAsymptoticallyDominatedOn u v T) :
    IsSubBarrierGrowth ψ u v T := fun ε hε ↦ by
  obtain ⟨R, hR, hx⟩ := hdom ε hε
  refine ⟨R, hR, fun x hxR t ht ↦ (hx x hxR t ht).trans ?_⟩
  nlinarith [hψ1 x]

private lemma exists_barrier_perturbed_interior_max {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {T K : ℝ}
    (hu_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ u q.1 q.2) (univ ×ˢ Icc 0 T))
    (hv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ v q.1 q.2) (univ ×ˢ Icc 0 T))
    (h0 : ∀ x, u x 0 ≤ v x 0)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ x, 0 < ψ x)
    (hK_nn : 0 ≤ K) (hgrowth : IsSubBarrierGrowth ψ u v T)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ Icc 0 T) (hgt : v x t < u x t) :
    ∃ (ε δ : ℝ) (xm : EuclideanSpace ℝ (Fin n)) (tm : ℝ),
      0 < ε ∧ 0 < δ ∧ tm ∈ Ioc 0 T ∧ ε * Real.exp (K * tm) ≤ 1 ∧
      HasDerivWithinAt (fun τ ↦ ε * Real.exp (K * τ) * ψ xm)
        (K * (ε * Real.exp (K * tm)) * ψ xm) (Icc 0 T) tm ∧
      IsLocalMaxOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          u q.1 q.2 - v q.1 q.2 - ε * Real.exp (K * q.2) * ψ q.1 - δ * q.2)
        (univ ×ˢ Icc 0 T) (xm, tm) := by
  have ht_pos : 0 < t := pos_of_mem_Icc_of_lt_of_zero_le h0 ht hgt
  have hT_pos : 0 < T := lt_of_lt_of_le ht_pos ht.2
  set diff : ℝ := u x t - v x t
  have hdiff_pos : 0 < diff := sub_pos.mpr hgt
  have hψx_pos : 0 < ψ x := hψ_pos x
  have hexpT_pos : 0 < Real.exp (K * T) := Real.exp_pos _
  set ε : ℝ := min (Real.exp (K * T))⁻¹ (diff / (4 * Real.exp (K * T) * ψ x))
  have hε_pos : 0 < ε := lt_min (inv_pos.mpr hexpT_pos) (by positivity)
  have hε_bd : ε * Real.exp (K * t) * ψ x ≤ diff / 4 := by
    have hexp_le : Real.exp (K * t) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)
    have hε_le2 : ε ≤ diff / (4 * Real.exp (K * T) * ψ x) := min_le_right _ _
    calc ε * Real.exp (K * t) * ψ x
        ≤ ε * Real.exp (K * T) * ψ x := by gcongr
      _ ≤ (diff / (4 * Real.exp (K * T) * ψ x)) * Real.exp (K * T) * ψ x := by gcongr
      _ = diff / 4 := by field_simp [hexpT_pos.ne', hψx_pos.ne']
  set δ : ℝ := diff / (4 * T)
  have hδ_pos : 0 < δ := by positivity
  have hδt_bd : δ * t ≤ diff / 4 := by
    calc δ * t ≤ δ * T := by gcongr; exact ht.2
      _ = diff / 4 := by dsimp only [δ]; field_simp [hT_pos.ne']
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y τ ↦ u y τ - v y τ - ε * Real.exp (K * τ) * ψ y - δ * τ
  have hw_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ w q.1 q.2)
      (univ ×ˢ Icc 0 T) := by
    have hbar_cont : Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ε * Real.exp (K * q.2) * ψ q.1 :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd))).mul (hψ_cont.comp continuous_fst)
    exact ((hu_cont.sub hv_cont).sub hbar_cont.continuousOn).sub
      (continuous_const.mul continuous_snd).continuousOn
  have hw_pos : 0 < w x t := by dsimp only [w]; linarith
  have hw_asymp : ∀ η > 0, ∃ R > 0, ∀ y : EuclideanSpace ℝ (Fin n), R ≤ ‖y‖ →
      ∀ τ ∈ Icc 0 T, w y τ ≤ η := fun η hη ↦ by
    obtain ⟨R, hR, hbd⟩ := hgrowth ε hε_pos
    refine ⟨R, hR, fun y hyR τ hτ ↦ ?_⟩
    have hexp_ge : 1 ≤ Real.exp (K * τ) := Real.one_le_exp (mul_nonneg hK_nn hτ.1)
    have hψy_nn : 0 ≤ ψ y := (hψ_pos y).le
    have hbar_ge : ε * ψ y ≤ ε * Real.exp (K * τ) * ψ y := by
      have h1 : ε * ψ y = (ε * 1) * ψ y := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hε_pos.le) hψy_nn
    have hδτ_nn : 0 ≤ δ * τ := mul_nonneg hδ_pos.le hτ.1
    dsimp only [w]
    linarith [hbd y hyR τ hτ]
  obtain ⟨xm, tm, htm_Icc, hwm_pos, hmax⟩ :=
    exists_interior_ball_max_of_asymp hw_cont ht hw_pos hw_asymp
  have htm_pos : 0 < tm := by
    by_contra hle
    have htm0 : tm = 0 := le_antisymm (not_lt.mp hle) htm_Icc.1
    rw [htm0] at hwm_pos
    dsimp only [w] at hwm_pos
    have hbar0 : 0 ≤ ε * Real.exp (K * 0) * ψ xm := by
      rw [mul_zero, Real.exp_zero, mul_one]; exact mul_nonneg hε_pos.le (hψ_pos xm).le
    linarith [h0 xm]
  have ha_le1 : ε * Real.exp (K * tm) ≤ 1 := by
    have hexp_le : Real.exp (K * tm) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htm_Icc.2 hK_nn)
    calc ε * Real.exp (K * tm) ≤ (Real.exp (K * T))⁻¹ * Real.exp (K * T) :=
            mul_le_mul (min_le_left _ _) hexp_le (Real.exp_pos _).le (inv_pos.mpr hexpT_pos).le
      _ = 1 := inv_mul_cancel₀ hexpT_pos.ne'
  have hexp_d : HasDerivAt (fun τ ↦ Real.exp (K * τ)) (Real.exp (K * tm) * K) tm := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_exp (K * tm)).comp tm ((hasDerivAt_id tm).const_mul K)
  have hbar_d : HasDerivWithinAt (fun τ ↦ ε * Real.exp (K * τ) * ψ xm)
      (K * (ε * Real.exp (K * tm)) * ψ xm) (Icc 0 T) tm :=
    (((hexp_d.const_mul ε).mul_const (ψ xm)).hasDerivWithinAt (s := Icc 0 T)).congr_deriv (by ring)
  exact ⟨ε, δ, xm, tm, hε_pos, hδ_pos, ⟨htm_pos, htm_Icc.2⟩, ha_le1, hbar_d, hmax⟩

/-- **Crandall–Lions comparison theorem via coercive barrier (viscosity subsolution vs. classical
supersolution)**: if `ψ > 0` is a smooth barrier with `IsSubBarrierGrowth ψ u v T` and for every
`a ∈ (0, 1]` the penalized perturbation `v + a ψ` satisfies
`H(x, gx, t) ≤ H(x, gx + a gψ, t) + K * a * ψ(x)` at every `(x, t)` where `gx = ∇_x v(x, t)`,
then `u ≤ v` on `ℝⁿ × [0, T]`. -/
theorem comparison_viscositySubsol_classicalSupersol_of_barrier {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T K : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : IsViscosityHJSubsol H T u) (hv : IsClassicalHJSupersol H T v)
    (h0 : ∀ x, u x 0 ≤ v x 0)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ x, 0 < ψ x)
    (hψ_grad : ∀ x, HasGradientAt ψ (gψ x) x)
    (hK_nn : 0 ≤ K)
    (hgrowth : IsSubBarrierGrowth ψ u v T)
    (hbarrier : ∀ (a : ℝ), 0 < a → a ≤ 1 → ∀ x, ∀ t ∈ Ioc 0 T, ∀ gx,
      HasGradientAt (fun z ↦ v z t) gx x →
      H x gx t ≤ H x (gx + a • gψ x) t + K * a * ψ x) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc 0 T, u x t ≤ v x t := by
  intro x t ht
  by_contra hgt
  push Not at hgt
  obtain ⟨ε, δ, xm, tm, hε_pos, hδ_pos, htm_Ioc, ha_le1, hbar_d, hmax⟩ :=
    exists_barrier_perturbed_interior_max hu.1 hv.1 h0 hψ_cont hψ_pos hK_nn hgrowth ht hgt
  obtain ⟨vt, vx, hvdt, hvdx, hpde⟩ := hv.2 xm tm htm_Ioc
  let a : ℝ := ε * Real.exp (K * tm)
  have ha_pos : 0 < a := mul_pos hε_pos (Real.exp_pos _)
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun q ↦ v q.1 q.2 + ε * Real.exp (K * q.2) * ψ q.1 + δ * q.2
  have hφ_x : HasGradientAt (fun y ↦ φ (y, tm)) (vx + a • gψ xm) xm := by
    have h1 := hvdx.hasFDerivAt.fun_add ((hψ_grad xm).hasFDerivAt.const_smul a)
    have h2 := h1.fun_add (hasFDerivAt_const (δ * tm) xm)
    refine hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_)
    simp only [map_add, map_smul, add_zero]
  have hφ_t : HasDerivWithinAt (fun τ ↦ φ (xm, τ)) (vt + K * a * ψ xm + δ) (Icc 0 T) tm := by
    have hδ_d : HasDerivWithinAt (fun τ ↦ δ * τ) δ (Icc 0 T) tm := by
      simpa using ((hasDerivWithinAt_id tm (Icc 0 T)).const_mul δ)
    exact (hvdt.fun_add hbar_d).fun_add hδ_d
  have hmax_φ : IsLocalMaxOn (fun q ↦ u q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (xm, tm) := by
    convert hmax using 1; ext q; dsimp only [φ]; ring
  have hsub := hu.2 xm htm_Ioc φ (vx + a • gψ xm) (vt + K * a * ψ xm + δ) hφ_x hφ_t hmax_φ
  have hbm := hbarrier a ha_pos ha_le1 xm tm htm_Ioc vx hvdx
  linarith

/-- **Crandall–Lions comparison theorem via coercive barrier (classical subsolution vs. viscosity
supersolution)**: symmetric counterpart of `comparison_viscositySubsol_classicalSupersol_of_barrier`
using `u - ε e^{K t} ψ - δ t` as the smooth test function touching `v` from below. -/
theorem comparison_classicalSubsol_viscositySupersol_of_barrier {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T K : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : IsClassicalHJSubsol H T u) (hv : IsViscosityHJSupersol H T v)
    (h0 : ∀ x, u x 0 ≤ v x 0)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ x, 0 < ψ x)
    (hψ_grad : ∀ x, HasGradientAt ψ (gψ x) x)
    (hK_nn : 0 ≤ K)
    (hgrowth : IsSubBarrierGrowth ψ u v T)
    (hbarrier : ∀ (a : ℝ), 0 < a → a ≤ 1 → ∀ x, ∀ t ∈ Ioc 0 T, ∀ gx,
      HasGradientAt (fun z ↦ u z t) gx x →
      H x (gx - a • gψ x) t ≤ H x gx t + K * a * ψ x) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc 0 T, u x t ≤ v x t := by
  intro x t ht
  by_contra hgt
  push Not at hgt
  obtain ⟨ε, δ, xm, tm, hε_pos, hδ_pos, htm_Ioc, ha_le1, hbar_d, hmax⟩ :=
    exists_barrier_perturbed_interior_max hu.1 hv.1 h0 hψ_cont hψ_pos hK_nn hgrowth ht hgt
  obtain ⟨ut, ux, hudt, hudx, hpde⟩ := hu.2 xm tm htm_Ioc
  let a : ℝ := ε * Real.exp (K * tm)
  have ha_pos : 0 < a := mul_pos hε_pos (Real.exp_pos _)
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun q ↦ u q.1 q.2 - ε * Real.exp (K * q.2) * ψ q.1 - δ * q.2
  have hφ_x : HasGradientAt (fun y ↦ φ (y, tm)) (ux - a • gψ xm) xm := by
    have h1 := hudx.hasFDerivAt.fun_sub ((hψ_grad xm).hasFDerivAt.const_smul a)
    have h2 := h1.fun_sub (hasFDerivAt_const (δ * tm) xm)
    refine hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_)
    simp only [map_sub, map_smul, sub_zero]
  have hφ_t : HasDerivWithinAt (fun τ ↦ φ (xm, τ)) (ut - K * a * ψ xm - δ) (Icc 0 T) tm := by
    have hδ_d : HasDerivWithinAt (fun τ ↦ δ * τ) δ (Icc 0 T) tm := by
      simpa using ((hasDerivWithinAt_id tm (Icc 0 T)).const_mul δ)
    exact (hudt.fun_sub hbar_d).fun_sub hδ_d
  have hmin_φ : IsLocalMinOn (fun q ↦ v q.1 q.2 - φ q) (univ ×ˢ Icc 0 T) (xm, tm) := by
    convert hmax.neg using 1; ext q; dsimp only [φ]; ring
  have hsup := hv.2 xm htm_Ioc φ (ux - a • gψ xm) (ut - K * a * ψ xm - δ) hφ_x hφ_t hmin_φ
  have hbm := hbarrier a ha_pos ha_le1 xm tm htm_Ioc ux hudx
  linarith

/-- Standard comparison growth class on `ℝⁿ × [0, T]` in Koopman coordinates `Φ`:
either `u - v` is asymptotically dominated (covering bounded `Φ`) or grows sub-quadratically
in `Φ`, i.e., `IsSubBarrierGrowth (fun x ↦ 1 + ‖Φ x‖ ^ 2) u v T` (which holds automatically for
any uniformly bounded difference `u(x, t) - v(x, t) ≤ C` whenever `‖Φ(x)‖ → ∞`, including
constant-bias output residuals). -/
def IsKoopmanComparableOn {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : ℝ) : Prop :=
  IsAsymptoticallyDominatedOn u v T ∨ IsSubBarrierGrowth (fun x ↦ 1 + ‖Φ x‖ ^ 2) u v T

/-- Definitional unfolding of `IsKoopmanComparableOn`. -/
theorem isKoopmanComparableOn_def {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : ℝ) :
    IsKoopmanComparableOn Φ u v T =
      (IsAsymptoticallyDominatedOn u v T ∨
        IsSubBarrierGrowth (fun x ↦ 1 + ‖Φ x‖ ^ 2) u v T) := rfl

@[simp, grind =]
theorem isKoopmanComparableOn_iff {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ} :
    IsKoopmanComparableOn Φ u v T ↔
      IsAsymptoticallyDominatedOn u v T ∨
        IsSubBarrierGrowth (fun x ↦ 1 + ‖Φ x‖ ^ 2) u v T := Iff.rfl

/-- Monotonicity of `IsKoopmanComparableOn` under pointwise smaller differences `u' - v' ≤ u - v`
on `ℝⁿ × [0, T]`. -/
theorem IsKoopmanComparableOn.mono {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u v u' v' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ}
    (h : IsKoopmanComparableOn Φ u v T)
    (hle : ∀ x, ∀ t ∈ Icc 0 T, u' x t - v' x t ≤ u x t - v x t) :
    IsKoopmanComparableOn Φ u' v' T := by
  rcases h with hasymp | hgrowth
  · refine Or.inl fun η hη ↦ ?_
    obtain ⟨R, hR, hbd⟩ := hasymp η hη
    exact ⟨R, hR, fun x hx t ht ↦ (hle x t ht).trans (hbd x hx t ht)⟩
  · refine Or.inr fun ε hε ↦ ?_
    obtain ⟨R, hR, hbd⟩ := hgrowth ε hε
    exact ⟨R, hR, fun x hx t ht ↦ (hle x t ht).trans (hbd x hx t ht)⟩

/-- Any uniformly bounded difference `u(x, t) - v(x, t) ≤ C` satisfies `IsKoopmanComparableOn`
whenever `Φ` is proper (`‖Φ x‖ → ∞` as `‖x‖ → ∞`). -/
theorem isKoopmanComparableOn_of_bddAbove_proper {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T C : ℝ}
    (hbd : ∀ x, ∀ t ∈ Icc 0 T, u x t - v x t ≤ C)
    (hproper : ∀ M : ℝ, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → M ≤ ‖Φ x‖) :
    IsKoopmanComparableOn Φ u v T :=
  Or.inr <| isSubBarrierGrowth_of_bddAbove_coercive hbd fun M ↦ by
    obtain ⟨R, hR, hM⟩ := hproper (Real.sqrt (max M 0))
    refine ⟨R, hR, fun x hx ↦ ?_⟩
    have hsq : max M 0 ≤ ‖Φ x‖ ^ 2 := by
      have h1 := hM x hx
      calc max M 0 = (Real.sqrt (max M 0)) ^ 2 := (Real.sq_sqrt (le_max_right M 0)).symm
        _ ≤ ‖Φ x‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (max M 0)]) h1
    linarith [le_max_left M 0]

private lemma hasGradientAt_one_add_norm_sq_comp {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin n)} (hΦ : DifferentiableAt ℝ Φ x) :
    HasGradientAt (fun z ↦ 1 + ‖Φ z‖ ^ 2)
      (matCLM (jacobianMatrix Φ x)ᵀ ((2 : ℝ) • Φ x)) x := by
  have hsq : HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) + ‖w‖ ^ 2)
      ((2 : ℝ) • Φ x) (Φ x) := by
    have hquad : (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) =
        fun w ↦ (1 / 2 : ℝ) * ⟪w, matCLM ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) w⟫_ℝ := by
      ext w
      rw [matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hg := hasGradientAt_half_quadratic (Matrix.isSymm_one.smul (2 : ℝ)) (Φ x)
    rw [← hquad, matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply] at hg
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [zero_add] using (hasFDerivAt_const (1 : ℝ) (Φ x)).fun_add hg.hasFDerivAt
  have hcomp := hasGradientAt_comp_fderiv hsq hΦ.hasFDerivAt
  simpa only [← matCLM_jacobianMatrix Φ x, matCLM_adjoint] using hcomp

private lemma inner_matCLM_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪v, matCLM A v⟫_ℝ := by
  rw [inner_matCLM_right]
  exact hA.dotProduct_mulVec_nonneg v.ofLp

private lemma koopman_barrier_margin {n d p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {Lam : Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T cR cP cS : ℝ}
    (hM_symm : ∀ x, (M x).IsSymm)
    (hM_psd : ∀ x, (M x).PosSemidef)
    (heig : ∀ x, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = matCLM Lam (Φ x))
    (hcR : 0 ≤ cR) (hcP : 0 ≤ cP) (hcS : 0 ≤ cS)
    (hM_pull : ∀ x (w : EuclideanSpace ℝ (Fin d)),
      ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
        matCLM (M x) (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ ≤ cR * ‖w‖ ^ 2)
    (hgrad_lin : ∀ x, ∀ t ∈ Ioc 0 T, ∀ gx,
      HasGradientAt (fun z ↦ v z t) gx x →
      ∃ w : EuclideanSpace ℝ (Fin d),
        gx = matCLM (jacobianMatrix Φ x)ᵀ w ∧ ‖w‖ ≤ cP * ‖Φ x‖ + cS) :
    ∃ K ≥ 0, ∀ (a : ℝ), 0 < a → a ≤ 1 → ∀ x, ∀ t ∈ Ioc 0 T, ∀ gx,
      HasGradientAt (fun z ↦ v z t) gx x →
      hjHamiltonian f h M Q y x gx t ≤
        hjHamiltonian f h M Q y x
          (gx + a • matCLM (jacobianMatrix Φ x)ᵀ ((2 : ℝ) • Φ x)) t +
        K * a * (1 + ‖Φ x‖ ^ 2) ∧
      hjHamiltonian f h M Q y x
        (gx - a • matCLM (jacobianMatrix Φ x)ᵀ ((2 : ℝ) • Φ x)) t ≤
        hjHamiltonian f h M Q y x gx t + K * a * (1 + ‖Φ x‖ ^ 2) := by
  let K : ℝ := 2 * ‖matCLM Lam‖ + cR * (2 * cP + cS + 2)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K, hK_nn, fun a ha_pos ha_le1 x t ht gx hgx ↦ ?_⟩
  obtain ⟨w, rfl, hw_bd⟩ := hgrad_lin x t ht gx hgx
  set q : EuclideanSpace ℝ (Fin n) := matCLM (jacobianMatrix Φ x)ᵀ ((2 : ℝ) • Φ x)
  have hM_adj : (matCLM (M x)).adjoint = matCLM (M x) := by rw [matCLM_adjoint, (hM_symm x).eq]
  have hsym_cross : ∀ u₁ u₂, ⟪u₁, matCLM (M x) u₂⟫_ℝ = ⟪u₂, matCLM (M x) u₁⟫_ℝ := fun u₁ u₂ ↦ by
    rw [← hM_adj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, hM_adj]
  have hq_quad_nn : 0 ≤ ⟪q, matCLM (M x) q⟫_ℝ := inner_matCLM_nonneg_of_posSemidef (hM_psd x) q
  have hq_q : ⟪q, matCLM (M x) q⟫_ℝ ≤ 4 * cR * ‖Φ x‖ ^ 2 := by
    have h1 := hM_pull x ((2 : ℝ) • Φ x)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith [h1]
  have hdrift_q : |⟪q, f x⟫_ℝ| ≤ 2 * ‖matCLM Lam‖ * ‖Φ x‖ ^ 2 := by
    have heq : ⟪q, f x⟫_ℝ = 2 * ⟪Φ x, matCLM Lam (Φ x)⟫_ℝ := by
      dsimp only [q]
      rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_jacobianMatrix,
        (heig x).2, real_inner_smul_left]
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |⟪Φ x, matCLM Lam (Φ x)⟫_ℝ|
        ≤ 2 * (‖Φ x‖ * ‖matCLM Lam (Φ x)‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * (‖Φ x‖ * (‖matCLM Lam‖ * ‖Φ x‖)) := by gcongr; exact (matCLM Lam).le_opNorm _
      _ = 2 * ‖matCLM Lam‖ * ‖Φ x‖ ^ 2 := by ring
  have hcross_bd : |⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ| ≤
      cR * (2 * cP + cS) * (1 + ‖Φ x‖ ^ 2) := by
    have hcs : |⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ| ^ 2 ≤
        ⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ *
          ⟪q, matCLM (M x) q⟫_ℝ := by
      by_cases hqq : ⟪q, matCLM (M x) q⟫_ℝ = 0
      · have hzero : ⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ = 0 := by
          by_contra hne
          let u₀ := matCLM (jacobianMatrix Φ x)ᵀ w
          let bval := ⟪u₀, matCLM (M x) q⟫_ℝ
          let aval := ⟪u₀, matCLM (M x) u₀⟫_ℝ
          have hbne : bval ≠ 0 := hne
          have hnn : ∀ s : ℝ, 0 ≤ aval + 2 * s * bval := fun s ↦ by
            have h1 : 0 ≤ ⟪u₀ + s • q, matCLM (M x) (u₀ + s • q)⟫_ℝ :=
              inner_matCLM_nonneg_of_posSemidef (hM_psd x) (u₀ + s • q)
            have h2 : ⟪u₀ + s • q, matCLM (M x) (u₀ + s • q)⟫_ℝ =
                aval + 2 * s * bval + s ^ 2 * ⟪q, matCLM (M x) q⟫_ℝ := by
              simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
                real_inner_smul_right, hsym_cross q u₀]
              dsimp only [aval, bval]; ring
            rw [h2, hqq, mul_zero, add_zero] at h1
            exact h1
          have h1 := hnn (-(aval + 1) / (2 * bval))
          have h2 : 2 * (-(aval + 1) / (2 * bval)) * bval = -(aval + 1) := by
            field_simp [hbne]
          linarith
        rw [hzero, abs_zero, zero_pow two_ne_zero, hqq, mul_zero]
      · have hqq_pos : 0 < ⟪q, matCLM (M x) q⟫_ℝ := lt_of_le_of_ne hq_quad_nn (Ne.symm hqq)
        let u₀ := matCLM (jacobianMatrix Φ x)ᵀ w
        let s₀ := -⟪u₀, matCLM (M x) q⟫_ℝ / ⟪q, matCLM (M x) q⟫_ℝ
        have h1 : 0 ≤ ⟪u₀ + s₀ • q, matCLM (M x) (u₀ + s₀ • q)⟫_ℝ :=
          inner_matCLM_nonneg_of_posSemidef (hM_psd x) (u₀ + s₀ • q)
        have h2 : ⟪u₀ + s₀ • q, matCLM (M x) (u₀ + s₀ • q)⟫_ℝ =
            ⟪u₀, matCLM (M x) u₀⟫_ℝ + 2 * s₀ * ⟪u₀, matCLM (M x) q⟫_ℝ +
              s₀ ^ 2 * ⟪q, matCLM (M x) q⟫_ℝ := by
          simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, hsym_cross q u₀]; ring
        rw [h2] at h1
        have h3 : (⟪u₀, matCLM (M x) u₀⟫_ℝ + 2 * s₀ * ⟪u₀, matCLM (M x) q⟫_ℝ +
            s₀ ^ 2 * ⟪q, matCLM (M x) q⟫_ℝ) * ⟪q, matCLM (M x) q⟫_ℝ =
            ⟪u₀, matCLM (M x) u₀⟫_ℝ * ⟪q, matCLM (M x) q⟫_ℝ -
              ⟪u₀, matCLM (M x) q⟫_ℝ ^ 2 := by
          dsimp only [s₀]; field_simp [hqq_pos.ne']; ring
        have h4 : 0 ≤ ⟪u₀, matCLM (M x) u₀⟫_ℝ * ⟪q, matCLM (M x) q⟫_ℝ -
            ⟪u₀, matCLM (M x) q⟫_ℝ ^ 2 := by
          rw [← h3]; exact mul_nonneg h1 hqq_pos.le
        rw [sq_abs]; linarith
    have hw_q := hM_pull x w
    have hprod : ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
          matCLM (M x) (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ * ⟪q, matCLM (M x) q⟫_ℝ ≤
        (cR * (2 * ‖w‖ * ‖Φ x‖)) ^ 2 := by
      have hnn1 : 0 ≤ ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
          matCLM (M x) (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ :=
        inner_matCLM_nonneg_of_posSemidef (hM_psd x) (matCLM (jacobianMatrix Φ x)ᵀ w)
      calc _ ≤ (cR * ‖w‖ ^ 2) * (4 * cR * ‖Φ x‖ ^ 2) :=
              mul_le_mul hw_q hq_q hq_quad_nn (by positivity)
        _ = (cR * (2 * ‖w‖ * ‖Φ x‖)) ^ 2 := by ring
    have hle1 : |⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ| ≤ cR * (2 * ‖w‖ * ‖Φ x‖) :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hcs.trans hprod)
    have h2n : 2 * ‖Φ x‖ ≤ 1 + ‖Φ x‖ ^ 2 := by nlinarith [sq_nonneg (‖Φ x‖ - 1)]
    have hwn : 2 * ‖w‖ * ‖Φ x‖ ≤ (2 * cP + cS) * (1 + ‖Φ x‖ ^ 2) := by
      calc 2 * ‖w‖ * ‖Φ x‖
          ≤ 2 * (cP * ‖Φ x‖ + cS) * ‖Φ x‖ := by gcongr
        _ = 2 * cP * ‖Φ x‖ ^ 2 + cS * (2 * ‖Φ x‖) := by ring
        _ ≤ 2 * cP * (1 + ‖Φ x‖ ^ 2) + cS * (1 + ‖Φ x‖ ^ 2) := by
              nlinarith [h2n, sq_nonneg ‖Φ x‖]
        _ = (2 * cP + cS) * (1 + ‖Φ x‖ ^ 2) := by ring
    exact hle1.trans (by
      calc cR * (2 * ‖w‖ * ‖Φ x‖) ≤ cR * ((2 * cP + cS) * (1 + ‖Φ x‖ ^ 2)) := by gcongr
        _ = cR * (2 * cP + cS) * (1 + ‖Φ x‖ ^ 2) := by ring)
  have hquad_margin : (1 / 2 : ℝ) * a * ⟪q, matCLM (M x) q⟫_ℝ ≤ 2 * cR * (1 + ‖Φ x‖ ^ 2) := by
    have h1 : (1 / 2 : ℝ) * a * ⟪q, matCLM (M x) q⟫_ℝ ≤ (1 / 2 : ℝ) * 1 * (4 * cR * ‖Φ x‖ ^ 2) := by
      have h2 : a * ⟪q, matCLM (M x) q⟫_ℝ ≤ 1 * (4 * cR * ‖Φ x‖ ^ 2) :=
        mul_le_mul ha_le1 hq_q hq_quad_nn zero_le_one
      linarith
    nlinarith [h1, hcR]
  have hmargin : |⟪q, f x⟫_ℝ| + |⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ| +
      (1 / 2 : ℝ) * a * ⟪q, matCLM (M x) q⟫_ℝ ≤ K * (1 + ‖Φ x‖ ^ 2) := by
    have h1 : 2 * ‖matCLM Lam‖ * ‖Φ x‖ ^ 2 ≤ 2 * ‖matCLM Lam‖ * (1 + ‖Φ x‖ ^ 2) := by
      nlinarith [norm_nonneg (matCLM Lam)]
    dsimp only [K]
    linarith [h1, hdrift_q, hcross_bd, hquad_margin]
  have h1_eq : hjHamiltonian f h M Q y x (matCLM (jacobianMatrix Φ x)ᵀ w + a • q) t -
      hjHamiltonian f h M Q y x (matCLM (jacobianMatrix Φ x)ᵀ w) t =
      a * ⟪q, f x⟫_ℝ + a * ⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ +
        (1 / 2 : ℝ) * a ^ 2 * ⟪q, matCLM (M x) q⟫_ℝ := by
    rw [hjHamiltonian_def, hjHamiltonian_def]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym_cross q (matCLM (jacobianMatrix Φ x)ᵀ w)]
    ring
  have h2_eq : hjHamiltonian f h M Q y x (matCLM (jacobianMatrix Φ x)ᵀ w - a • q) t -
      hjHamiltonian f h M Q y x (matCLM (jacobianMatrix Φ x)ᵀ w) t =
      -a * ⟪q, f x⟫_ℝ - a * ⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ +
        (1 / 2 : ℝ) * a ^ 2 * ⟪q, matCLM (M x) q⟫_ℝ := by
    rw [hjHamiltonian_def, hjHamiltonian_def]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hsym_cross q (matCLM (jacobianMatrix Φ x)ᵀ w)]
    ring
  have hq_nn2 : 0 ≤ (1 / 2 : ℝ) * a * ⟪q, matCLM (M x) q⟫_ℝ := by positivity
  have hlow1 : -|⟪q, f x⟫_ℝ| ≤ ⟪q, f x⟫_ℝ := neg_abs_le _
  have hlow2 : -|⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ| ≤
      ⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ := neg_abs_le _
  have hup1 : ⟪q, f x⟫_ℝ ≤ |⟪q, f x⟫_ℝ| := le_abs_self _
  have hup2 : ⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ ≤
      |⟪matCLM (jacobianMatrix Φ x)ᵀ w, matCLM (M x) q⟫_ℝ| := le_abs_self _
  constructor
  · nlinarith [h1_eq, hmargin, ha_pos, hq_nn2, hlow1, hlow2]
  · nlinarith [h2_eq, hmargin, ha_pos, hlow1, hlow2, hup1, hup2]

/-- **Koopman-coordinate Crandall–Lions comparison theorem (viscosity subsolution vs. classical
supersolution)**: if `Φ : ℝⁿ → ℝᵈ` satisfies `J_Φ f = Λ Φ`, the pulled-back metric satisfies
`⟪J_Φᵀ w, M(x) J_Φᵀ w⟫ ≤ c_R ‖w‖²`, and `∇_x v(x, t) = J_Φ(x)ᵀ w(x, t)` with linear growth
`‖w(x, t)‖ ≤ c_P ‖Φ(x)‖ + c_S`, then `u ≤ v` on `ℝⁿ × [0, T]` for every `IsKoopmanComparableOn`
viscosity subsolution `u` with `u(·, 0) ≤ v(·, 0)`. -/
theorem comparison_viscositySubsol_classicalSupersol_of_koopmanGrowth {n d p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {Lam : Matrix (Fin d) (Fin d) ℝ}
    {T cR cP cS : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsViscosityHJSubsol (hjHamiltonian f h M Q y) T u)
    (hv : IsClassicalHJSupersol (hjHamiltonian f h M Q y) T v)
    (h0 : ∀ x, u x 0 ≤ v x 0)
    (hM_symm : ∀ x, (M x).IsSymm)
    (hM_psd : ∀ x, (M x).PosSemidef)
    (heig : ∀ x, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = matCLM Lam (Φ x))
    (hΦ_cont : Continuous Φ)
    (hcR : 0 ≤ cR) (hcP : 0 ≤ cP) (hcS : 0 ≤ cS)
    (hM_pull : ∀ x (w : EuclideanSpace ℝ (Fin d)),
      ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
        matCLM (M x) (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ ≤ cR * ‖w‖ ^ 2)
    (hgrad_lin : ∀ x, ∀ t ∈ Ioc 0 T, ∀ gx,
      HasGradientAt (fun z ↦ v z t) gx x →
      ∃ w : EuclideanSpace ℝ (Fin d),
        gx = matCLM (jacobianMatrix Φ x)ᵀ w ∧ ‖w‖ ≤ cP * ‖Φ x‖ + cS)
    (hcomp : IsKoopmanComparableOn Φ u v T) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc 0 T, u x t ≤ v x t := by
  rcases hcomp with hasymp | hgrowth
  · exact comparison_viscositySubsol_classicalSupersol hu hv h0 hasymp
  · obtain ⟨K, hK_nn, hbar⟩ :=
      koopman_barrier_margin hM_symm hM_psd heig hcR hcP hcS hM_pull hgrad_lin
    exact comparison_viscositySubsol_classicalSupersol_of_barrier hu hv h0
      (continuous_const.add (hΦ_cont.norm.pow 2))
      (fun x ↦ add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
      (fun x ↦ hasGradientAt_one_add_norm_sq_comp (heig x).1)
      hK_nn hgrowth fun a ha0 ha1 x t ht gx hgx ↦ (hbar a ha0 ha1 x t ht gx hgx).1

/-- **Koopman-coordinate Crandall–Lions comparison theorem (classical subsolution vs. viscosity
supersolution)**: symmetric counterpart of
`comparison_viscositySubsol_classicalSupersol_of_koopmanGrowth`. -/
theorem comparison_classicalSubsol_viscositySupersol_of_koopmanGrowth {n d p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {Lam : Matrix (Fin d) (Fin d) ℝ}
    {T cR cP cS : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalHJSubsol (hjHamiltonian f h M Q y) T u)
    (hv : IsViscosityHJSupersol (hjHamiltonian f h M Q y) T v)
    (h0 : ∀ x, u x 0 ≤ v x 0)
    (hM_symm : ∀ x, (M x).IsSymm)
    (hM_psd : ∀ x, (M x).PosSemidef)
    (heig : ∀ x, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = matCLM Lam (Φ x))
    (hΦ_cont : Continuous Φ)
    (hcR : 0 ≤ cR) (hcP : 0 ≤ cP) (hcS : 0 ≤ cS)
    (hM_pull : ∀ x (w : EuclideanSpace ℝ (Fin d)),
      ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
        matCLM (M x) (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ ≤ cR * ‖w‖ ^ 2)
    (hgrad_lin : ∀ x, ∀ t ∈ Ioc 0 T, ∀ gx,
      HasGradientAt (fun z ↦ u z t) gx x →
      ∃ w : EuclideanSpace ℝ (Fin d),
        gx = matCLM (jacobianMatrix Φ x)ᵀ w ∧ ‖w‖ ≤ cP * ‖Φ x‖ + cS)
    (hcomp : IsKoopmanComparableOn Φ u v T) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc 0 T, u x t ≤ v x t := by
  rcases hcomp with hasymp | hgrowth
  · exact comparison_classicalSubsol_viscositySupersol hu hv h0 hasymp
  · obtain ⟨K, hK_nn, hbar⟩ :=
      koopman_barrier_margin hM_symm hM_psd heig hcR hcP hcS hM_pull hgrad_lin
    exact comparison_classicalSubsol_viscositySupersol_of_barrier hu hv h0
      (continuous_const.add (hΦ_cont.norm.pow 2))
      (fun x ↦ add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
      (fun x ↦ hasGradientAt_one_add_norm_sq_comp (heig x).1)
      hK_nn hgrowth fun a ha0 ha1 x t ht gx hgx ↦ (hbar a ha0 ha1 x t ht gx hgx).2

end HJPDEAndViscosity

section MortensenEstimateODE

/-- **Mortensen maximum-likelihood estimate ODE (Eq. (29),
corrected with `(J_h)ᵀ`)**: if `V` is `C²` around `(xHat t, t)`, satisfies the HJ PDE identically
in a neighborhood, `∇_x V(xHat τ, τ) = 0` along `xHat` near `t`, and the spatial Hessian `HMat` of
`V` is invertible at `xHat t`, then
`xHat'(t) = f(xHat t) + HMat⁻¹ (J_h(xHat t))ᵀ Q⁻¹ (y t - h(xHat t))`. -/
theorem hasDerivAt_mortensenEstimate_of_classicalHJ {n m : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ_symm : Q.IsSymm) (hQ_unit : IsUnit Q)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {xHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {dxHat : EuclideanSpace ℝ (Fin n)}
    (hxHat_deriv : HasDerivAt xHat dxHat t)
    (hV_smooth : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ V q.1 q.2) (xHat t, t))
    (hf_diff : DifferentiableAt ℝ f (xHat t))
    (hh_diff : DifferentiableAt ℝ h (xHat t))
    (hM_cont : ContinuousAt M (xHat t))
    (hHJ_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 (xHat t, t),
      fderiv ℝ (V q.1) q.2 1 +
        hjHamiltonian f h M Q y q.1 (∇ (fun z ↦ V z q.2) q.1) q.2 = 0)
    (hcrit_nhds : ∀ᶠ τ in 𝓝 t, ∇ (fun z ↦ V z τ) (xHat τ) = 0)
    {HMat : Matrix (Fin n) (Fin n) ℝ}
    (hHMat_eq : ∀ v w : EuclideanSpace ℝ (Fin n),
      ⟪matCLM HMat v, w⟫_ℝ =
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fderiv ℝ (fun z ↦ V z.1 z.2) q (w, 0)) (xHat t, t) (v, 0))
    (hHMat_unit : IsUnit HMat) :
    dxHat = f (xHat t) +
      matCLM HMat⁻¹ (matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t)))) := by
  let V' : (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ := fun q ↦ V q.1 q.2
  have hQinv_symm : Q⁻¹.IsSymm := by
    have _ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hQ_symm.eq]
  have hsymm2 : IsSymmSndFDerivAt ℝ V' (xHat t, t) := hV_smooth.isSymmSndFDerivAt (by simp)
  suffices hinner : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪matCLM HMat dxHat, w⟫_ℝ =
        ⟪matCLM HMat (f (xHat t)) +
          matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t))), w⟫_ℝ by
    have hHMat_eq' : matCLM HMat dxHat = matCLM HMat (f (xHat t)) +
        matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t))) :=
      ext_inner_right ℝ hinner
    calc dxHat = matCLM HMat⁻¹ (matCLM HMat dxHat) := (matCLM_inv_apply_self hHMat_unit dxHat).symm
      _ = matCLM HMat⁻¹ (matCLM HMat (f (xHat t)) +
            matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t)))) :=
          congrArg (matCLM HMat⁻¹) hHMat_eq'
      _ = f (xHat t) +
            matCLM HMat⁻¹
              (matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t)))) := by
          rw [map_add, matCLM_inv_apply_self hHMat_unit]
  intro w
  let inlCLM := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let inrCLM := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hV_ev2 : ∀ᶠ q in 𝓝 (xHat t, t), ContDiffAt ℝ 2 V' q :=
    hV_smooth.eventually (by decide)
  have hV_ev_diff : ∀ᶠ q in 𝓝 (xHat t, t), DifferentiableAt ℝ V' q :=
    hV_ev2.mono fun _ hq ↦ hq.differentiableAt (by decide)
  have hV'_diff1 : DifferentiableAt ℝ (fderiv ℝ V') (xHat t, t) :=
    (hV_smooth.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hV'_apply_diff : ∀ u : EuclideanSpace ℝ (Fin n) × ℝ,
      HasFDerivAt (fun q ↦ fderiv ℝ V' q u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ V') (xHat t, t)))
        (xHat t, t) := fun u ↦
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (xHat t, t) hV'_diff1.hasFDerivAt
  -- Step 1: Differentiate `τ ↦ ⟪∇_x V(xHat τ, τ), w⟫ = 0` at `τ = t`.
  have h_tau_zero : ∀ᶠ τ in 𝓝 t, fderiv ℝ V' (xHat τ, τ) (w, 0) = 0 := by
    have hcont : ContinuousAt (fun τ ↦ (xHat τ, τ)) t :=
      hxHat_deriv.continuousAt.prodMk continuousAt_id
    filter_upwards [hcrit_nhds, hcont.eventually hV_ev_diff] with τ hcrit hdiff
    have hpairz : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, τ)) inlCLM (xHat τ) := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) (xHat τ)).prodMk (hasFDerivAt_const τ (xHat τ))
      have hclm : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0 = inlCLM :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      exact hclm ▸ h1
    have hinl : HasFDerivAt (fun u ↦ V u τ) ((fderiv ℝ V' (xHat τ, τ)).comp inlCLM) (xHat τ) := by
      change HasFDerivAt (fun u ↦ V' (u, τ)) _ _
      exact hdiff.hasFDerivAt.comp (xHat τ) hpairz
    have heq : fderiv ℝ V' (xHat τ, τ) (w, 0) = fderiv ℝ (fun u ↦ V u τ) (xHat τ) w := by
      rw [hinl.fderiv]; rfl
    have hg : ⟪∇ (fun u ↦ V u τ) (xHat τ), w⟫_ℝ = fderiv ℝ (fun u ↦ V u τ) (xHat τ) w := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [heq, ← hg, hcrit, inner_zero_left]
  have h_dt_eq0 : fderiv ℝ (fun q ↦ fderiv ℝ V' q (w, 0)) (xHat t, t) (dxHat, 1) = 0 := by
    have hD := hV'_apply_diff (w, 0)
    have hpair : HasDerivAt (fun τ ↦ (xHat τ, τ)) (dxHat, 1) t :=
      hxHat_deriv.prodMk (hasDerivAt_id t)
    have hcomp : HasFDerivAt (fun τ ↦ fderiv ℝ V' (xHat τ, τ) (w, 0))
        (((ContinuousLinearMap.apply ℝ ℝ (w, 0)).comp
          (fderiv ℝ (fderiv ℝ V') (xHat t, t))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (dxHat, 1))) t :=
      hD.comp (f := fun τ ↦ (xHat τ, τ)) t hpair.hasFDerivAt
    have hconst : HasFDerivAt (fun τ ↦ fderiv ℝ V' (xHat τ, τ) (w, 0)) 0 t :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) t).congr_of_eventuallyEq h_tau_zero
    have h1 := DFunLike.congr_fun (hcomp.unique hconst) (1 : ℝ)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, zero_apply, hD.fderiv] using h1
  have h_dt_split : fderiv ℝ (fun q ↦ fderiv ℝ V' q (w, 0)) (xHat t, t) (dxHat, 1) =
      ⟪matCLM HMat dxHat, w⟫_ℝ +
        fderiv ℝ (fun q ↦ fderiv ℝ V' q (0, 1)) (xHat t, t) (w, 0) := by
    have hsplit : (dxHat, (1 : ℝ)) = (dxHat, 0) + (0, 1) := by ext <;> simp
    have hlin : fderiv ℝ (fun q ↦ fderiv ℝ V' q (w, 0)) (xHat t, t) (dxHat, 1) =
        fderiv ℝ (fun q ↦ fderiv ℝ V' q (w, 0)) (xHat t, t) (dxHat, 0) +
          fderiv ℝ (fun q ↦ fderiv ℝ V' q (w, 0)) (xHat t, t) (0, 1) := by
      rw [hsplit, map_add]
    have hsym : fderiv ℝ (fun q ↦ fderiv ℝ V' q (w, 0)) (xHat t, t) (0, 1) =
        fderiv ℝ (fun q ↦ fderiv ℝ V' q (0, 1)) (xHat t, t) (w, 0) := by
      rw [(hV'_apply_diff (w, 0)).fderiv, (hV'_apply_diff (0, 1)).fderiv]
      exact hsymm2.eq (0, 1) (w, 0)
    rw [hlin, hHMat_eq dxHat w, hsym]
  -- Step 2: Differentiate the spatial HJ PDE `z ↦ ∂_t V(z, t) + H(z, p(z), t) = 0` at `xHat t`.
  let dualInv : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      map_add' := map_add _
      map_smul' := fun c v ↦ by simp
      cont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous }
  let preInl : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip inlCLM
  let gradSlice := dualInv.comp preInl
  let p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ gradSlice (fderiv ℝ V' (z, t))
  have hz_pair : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, t)) inlCLM (xHat t) := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) (xHat t)).prodMk (hasFDerivAt_const t (xHat t))
    have hclm : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0 = inlCLM :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    exact hclm ▸ h1
  have hp_fderiv : HasFDerivAt p
      (gradSlice.comp ((fderiv ℝ (fderiv ℝ V') (xHat t, t)).comp inlCLM)) (xHat t) :=
    gradSlice.hasFDerivAt.comp (xHat t) (hV'_diff1.hasFDerivAt.comp (xHat t) hz_pair)
  have hp_eq_nhds : ∀ᶠ z in 𝓝 (xHat t), p z = ∇ (fun u ↦ V u t) z := by
    have hcontz : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, t)) (xHat t) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcontz.eventually hV_ev_diff] with z hdiff
    have hpairz : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (u, t)) inlCLM z := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const t z)
      have hclm : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0 = inlCLM :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      exact hclm ▸ h1
    have hinl : HasFDerivAt (fun u ↦ V u t) ((fderiv ℝ V' (z, t)).comp inlCLM) z := by
      change HasFDerivAt (fun u ↦ V' (u, t)) _ _
      exact hdiff.hasFDerivAt.comp z hpairz
    rw [gradient, hinl.fderiv]
    rfl
  have hp_zero : p (xHat t) = 0 := by
    rw [hp_eq_nhds.self_of_nhds, hcrit_nhds.self_of_nhds]
  have hp_inner_f : HasFDerivAt (fun z ↦ ⟪p z, f z⟫_ℝ)
      (InnerProductSpace.toDual ℝ _ (matCLM HMat (f (xHat t)))) (xHat t) := by
    refine (hp_fderiv.inner ℝ hf_diff.hasFDerivAt).congr_fderiv ?_
    ext v
    change ⟪p (xHat t), fderiv ℝ f (xHat t) v⟫_ℝ +
        ⟪gradSlice ((fderiv ℝ (fderiv ℝ V') (xHat t, t)).comp inlCLM v), f (xHat t)⟫_ℝ =
      ⟪matCLM HMat (f (xHat t)), v⟫_ℝ
    rw [hp_zero, inner_zero_left, zero_add]
    have hslice : ⟪gradSlice ((fderiv ℝ (fderiv ℝ V') (xHat t, t)).comp inlCLM v),
        f (xHat t)⟫_ℝ = fderiv ℝ (fderiv ℝ V') (xHat t, t) (v, 0) (f (xHat t), 0) := by
      dsimp only [gradSlice, dualInv, preInl]
      exact InnerProductSpace.toDual_symm_apply
    have heval : fderiv ℝ (fderiv ℝ V') (xHat t, t) (f (xHat t), 0) (v, 0) =
        fderiv ℝ (fun q ↦ fderiv ℝ V' q (v, 0)) (xHat t, t) (f (xHat t), 0) := by
      have hfd := DFunLike.congr_fun (hV'_apply_diff (v, 0)).fderiv (f (xHat t), 0)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hfd.symm
    rw [hslice, hsymm2.eq (v, 0) (f (xHat t), 0), heval, ← hHMat_eq (f (xHat t)) v]
  have hp_quad_fderiv : HasFDerivAt
      (fun z ↦ (1 / 2 : ℝ) * ⟪p z, matCLM (M z) (p z)⟫_ℝ)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (xHat t) := by
    rw [hasFDerivAt_iff_isLittleO]
    have hMp0 : ContinuousAt (fun z ↦ matCLM (M z) (p z)) (xHat t) :=
      (continuous_matCLM.continuousAt.comp hM_cont).clm_apply hp_fderiv.continuousAt
    have hp_O : p =O[𝓝 (xHat t)] fun z ↦ z - xHat t := by
      simpa [hp_zero] using hp_fderiv.differentiableAt.isBigO_sub
    have hMp_o : (fun z ↦ matCLM (M z) (p z)) =o[𝓝 (xHat t)] fun _ ↦ (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa [hp_zero] using hMp0.tendsto)
    have hmul_o : (fun z ↦ ‖p z‖ * ‖matCLM (M z) (p z)‖) =o[𝓝 (xHat t)] fun z ↦ z - xHat t := by
      simpa using hp_O.norm_norm.mul_isLittleO hMp_o.norm_left
    have hle : (fun z ↦ (1 / 2 : ℝ) * ⟪p z, matCLM (M z) (p z)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪p (xHat t), matCLM (M (xHat t)) (p (xHat t))⟫_ℝ -
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (z - xHat t))
        =O[𝓝 (xHat t)] fun z ↦ ‖p z‖ * ‖matCLM (M z) (p z)‖ := by
      refine Asymptotics.isBigO_of_le' (𝓝 (xHat t)) (c := (1 / 2 : ℝ)) fun z ↦ ?_
      simp only [hp_zero, inner_zero_left, mul_zero, sub_zero, zero_apply,
        Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    exact hle.trans_isLittleO hmul_o
  have hh_quad_fderiv : HasFDerivAt
      (fun z ↦ (1 / 2 : ℝ) * ⟪y t - h z, matCLM Q⁻¹ (y t - h z)⟫_ℝ)
      (InnerProductSpace.toDual ℝ _
        (-(matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t))))))
      (xHat t) := by
    have hcomp := hasGradientAt_comp_fderiv
      (hasGradientAt_half_sub_quadratic hQinv_symm (y t) (h (xHat t))) hh_diff.hasFDerivAt
    simpa only [← matCLM_jacobianMatrix h (xHat t), matCLM_adjoint, map_neg] using
      hcomp.hasFDerivAt
  have hVt_fderiv : HasFDerivAt (fun z ↦ fderiv ℝ V' (z, t) (0, 1))
      ((fderiv ℝ (fun q ↦ fderiv ℝ V' q (0, 1)) (xHat t, t)).comp inlCLM) (xHat t) := by
    have hD := hV'_apply_diff (0, 1)
    have h1 := hD.comp (xHat t) hz_pair
    rw [hD.fderiv]
    exact h1
  have hsum := ((hVt_fderiv.fun_add hp_inner_f).fun_add hp_quad_fderiv).fun_sub hh_quad_fderiv
  have hHJ_x : ∀ᶠ z in 𝓝 (xHat t),
      fderiv ℝ V' (z, t) (0, 1) + ⟪p z, f z⟫_ℝ +
        (1 / 2 : ℝ) * ⟪p z, matCLM (M z) (p z)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y t - h z, matCLM Q⁻¹ (y t - h z)⟫_ℝ = 0 := by
    have hcontz : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, t)) (xHat t) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcontz.eventually hHJ_nhds, hcontz.eventually hV_ev_diff, hp_eq_nhds] with
      z hHJ hdiff hpz
    have hpairt : HasFDerivAt (fun τ ↦ (z, τ)) inrCLM t := by
      have h1 := (hasFDerivAt_const (𝕜 := ℝ) z t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
      have hclm : (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
          (ContinuousLinearMap.id ℝ ℝ) = inrCLM :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      exact hclm ▸ h1
    have hinr : HasFDerivAt (V z) ((fderiv ℝ V' (z, t)).comp inrCLM) t := by
      change HasFDerivAt (fun τ ↦ V' (z, τ)) _ _
      exact hdiff.hasFDerivAt.comp t hpairt
    have hvt : fderiv ℝ (V z) t 1 = fderiv ℝ V' (z, t) (0, 1) := by
      rw [hinr.fderiv]; rfl
    rw [← hvt, hpz]
    rw [hjHamiltonian_def] at hHJ
    linarith
  have h0_fderiv : fderiv ℝ (fun z ↦ fderiv ℝ V' (z, t) (0, 1) + ⟪p z, f z⟫_ℝ +
      (1 / 2 : ℝ) * ⟪p z, matCLM (M z) (p z)⟫_ℝ -
      (1 / 2 : ℝ) * ⟪y t - h z, matCLM Q⁻¹ (y t - h z)⟫_ℝ) (xHat t) = 0 :=
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (xHat t)).congr_of_eventuallyEq hHJ_x).fderiv
  have hw_eval := DFunLike.congr_fun (hsum.fderiv.symm.trans h0_fderiv) w
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    InnerProductSpace.toDual_apply_apply, map_neg, add_zero, sub_neg_eq_add] at hw_eval
  have hdt_rel : fderiv ℝ (fun q ↦ fderiv ℝ V' q (0, 1)) (xHat t, t) (inlCLM w) =
      -⟪matCLM HMat dxHat, w⟫_ℝ := by
    have h1 : fderiv ℝ (fun q ↦ fderiv ℝ V' q (0, 1)) (xHat t, t) (inlCLM w) =
        fderiv ℝ (fun q ↦ fderiv ℝ V' q (0, 1)) (xHat t, t) (w, 0) := rfl
    linarith [h_dt_eq0, h_dt_split]
  rw [hdt_rel] at hw_eval
  have hrhs : ⟪matCLM HMat (f (xHat t)) +
      matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t))), w⟫_ℝ =
      ⟪matCLM HMat (f (xHat t)), w⟫_ℝ +
      ⟪matCLM (jacobianMatrix h (xHat t))ᵀ (matCLM Q⁻¹ (y t - h (xHat t))), w⟫_ℝ :=
    inner_add_left _ _ _
  linarith

/-- **Erratum 2 disproof (Eq. (29), line 675, and KBK box,
line 887)**: Eqs. (29) and (887) print `Π⁻¹ (∂h/∂x) Q⁻¹ (y - h)` without transposing `∂h/∂x`.
Even for square `n = p = 2` with `h(x₁, x₂) = (x₂, 0)`, `Π = I₂`, `Q = I₂`, `y = (1, 0)`, and
`xHat = 0`, the true transposed correction `(J_h)ᵀ Q⁻¹ (y - h)` is `(0, 1)` whereas the
un-transposed `J_h Q⁻¹ (y - h)` is `(0, 0)`. -/
theorem erratum_eq29_missing_transpose :
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x.ofLp 1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let HMat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xHat : EuclideanSpace ℝ (Fin 2) := 0
    let trueCorr := matCLM HMat⁻¹ (matCLM (jacobianMatrix h xHat)ᵀ (matCLM Q⁻¹ (y - h xHat)))
    let paperCorr := matCLM HMat⁻¹ (matCLM (jacobianMatrix h xHat) (matCLM Q⁻¹ (y - h xHat)))
    trueCorr.ofLp 1 = 1 ∧ paperCorr.ofLp 1 = 0 ∧ trueCorr ≠ paperCorr := by
  intro h Q HMat y xHat trueCorr paperCorr
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    matCLM !![0, 1; 0, 0]
  have hh_eq : h = L := by
    ext x i
    fin_cases i <;> simp [h, L, matCLM_ofLp, Matrix.mulVec, dotProduct]
  have hIinv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := inv_one
  have htrue : trueCorr.ofLp 1 = 1 := by
    dsimp only [trueCorr, HMat, Q]
    rw [hIinv, hh_eq]
    dsimp only [L]
    simp [matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y, xHat]
  have hpaper : paperCorr.ofLp 1 = 0 := by
    dsimp only [paperCorr, HMat, Q]
    rw [hIinv, hh_eq]
    dsimp only [L]
    simp [matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y, xHat]
  refine ⟨htrue, hpaper, fun heq ↦ ?_⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  rw [htrue, hpaper] at h1
  norm_num at h1

end MortensenEstimateODE

end Papers.arxiv_2606_30487
