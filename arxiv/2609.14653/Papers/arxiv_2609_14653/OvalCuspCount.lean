module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "Singularities of the
   Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane",
   arXiv:2609.14653, https://arxiv.org/abs/2609.14653. Original paper copyright (c) 2026
   Michał Zwierzyński, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import PaperLib.Analysis.Calculus.BorelLemma
public import PaperLib.Geometry.Convex.OvalAntipodal
public import Papers.arxiv_2609_14653.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Singularity Count for Smooth Strictly Convex Ovals

Global comparison between singular-parameter counts and vanishing-order sums of the Wigner caustic
and the centre symmetry set for smooth strictly convex ovals parametrized by tangent angle,
together with the Blaschke–Süss lower bound of three singularities and sharpness on the three-fold
strictly convex oval.

## Main declarations
- `IsSmoothStrictlyConvexOval`, `ovalLogRatio`, `ovalWignerSignedSpeed`, `ovalCSSSignedSpeed`:
  smooth strictly convex oval predicate, antipodal logarithmic curvature ratio, and signed speeds
  of the Wigner caustic and centre symmetry set.
- `oval_radiusDiff_eq_exp_ovalLogRatio`, `deriv_ovalLogRatio_eq_neg_wronskian`: identities
  relating the logarithmic curvature ratio and its derivative to the curvature difference and
  Wronskian.
- `antiperiodicZeroOrder`, `ovalWignerZeroSet`, `ovalCSSZeroSet`, `ovalWignerTotalOrder`,
  `ovalCSSTotalOrder`: well-defined quotient zero sets and vanishing-order multiplicities on
  `AddCircle Real.pi`.
- `oval_cusp_count`: global cardinality inequalities, total-order inequality, odd parity
  congruences, and singular-parameter / signed-speed vanishing-order correspondences.
- `oval_cusp_lower_bound`: global lower bound `3 ≤ #Z_W ≤ #Z_CSS` via the Blaschke–Süss theorem.
- `isSmoothStrictlyConvexOval_trefoil`, `trefoil_oval_cusp_sharpness`: concrete intended-domain
  witness verifying joint satisfiability and exact sharpness `3 = #Z_W ≤ #Z_CSS`.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`):
  `\label{eq:oval-radius}`, and
  `\label{cor:oval-lower-bound}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology Set
open scoped ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Smooth Strictly Convex Ovals and Logarithmic Curvature Ratio -/

/-- A smooth $2\pi$-periodic plane curve $\gamma \colon \mathbb{R} \to \mathbb{R}^2$ parametrized
by its tangent angle with smooth positive radius of curvature $\rho > 0$ satisfying
$\gamma'(u) = \rho(u)\,e(u)$ everywhere. -/
def IsSmoothStrictlyConvexOval (γ : ℝ → ℝ²) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ ρ ∧ Function.Periodic γ (2 * Real.pi) ∧
    (∀ u, deriv γ u = ρ u • unitTangent u) ∧ (∀ u, 0 < ρ u)

/-- Unfolding equivalence for `IsSmoothStrictlyConvexOval`. -/
@[simp]
theorem isSmoothStrictlyConvexOval_iff {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} :
    IsSmoothStrictlyConvexOval γ ρ ↔
      ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ ρ ∧ Function.Periodic γ (2 * Real.pi) ∧
        (∀ u, deriv γ u = ρ u • unitTangent u) ∧ (∀ u, 0 < ρ u) := by rfl

/-- Pointwise `HasDerivAt` form of the tangent-angle ODE for a smooth strictly convex oval. -/
theorem IsSmoothStrictlyConvexOval.hasDerivAt {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (h : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    HasDerivAt γ (ρ u • unitTangent u) u := by
  rw [isSmoothStrictlyConvexOval_iff] at h
  rw [← h.2.2.2.1 u]
  exact (h.1.differentiable (by simp) u).hasDerivAt

/-- Automatic $2\pi$-periodicity of the curvature radius of a smooth strictly convex oval. -/
theorem IsSmoothStrictlyConvexOval.periodic_radius {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (h : IsSmoothStrictlyConvexOval γ ρ) :
    Function.Periodic ρ (2 * Real.pi) :=
  ConvexGeometry.oval_radius_periodic h.2.2.1 fun u ↦ by
    rw [← unitTangent_def u]; exact h.hasDerivAt u

/-- Strict positivity of the antipodal chord-tangent determinant on a smooth strictly convex
oval. -/
theorem IsSmoothStrictlyConvexOval.chord_det_pos {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (h : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    0 < det2 (chordVec γ (fun s ↦ γ (s + Real.pi)) u) (unitTangent u) := by
  have hd : ∀ s, HasDerivAt γ (ρ s • WithLp.toLp 2 ![Real.cos s, Real.sin s]) s := fun s ↦ by
    rw [← unitTangent_def s]; exact h.hasDerivAt s
  rw [chordVec_apply, det2_apply, unitTangent_apply_zero, unitTangent_apply_one]
  exact ConvexGeometry.oval_chord_det_pos hd h.2.1.continuous h.2.2.2.2 u

/-- Every antipodal chord of a smooth strictly convex oval is transverse to the common tangent. -/
theorem IsSmoothStrictlyConvexOval.isTransverseChordAt {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (h : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    IsTransverseChordAt γ (fun s ↦ γ (s + Real.pi)) 0 u := by
  rw [isTransverseChordAt_iff, add_zero]
  exact ne_of_gt (h.chord_det_pos u)

/-- Every antipodal chord vector of a smooth strictly convex oval is nonzero. -/
theorem IsSmoothStrictlyConvexOval.chordVec_ne_zero {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (h : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    chordVec γ (fun s ↦ γ (s + Real.pi)) u ≠ 0 := by
  have hd : ∀ s, HasDerivAt γ (ρ s • WithLp.toLp 2 ![Real.cos s, Real.sin s]) s := fun s ↦ by
    rw [← unitTangent_def s]; exact h.hasDerivAt s
  rw [chordVec_apply]
  exact ConvexGeometry.oval_chord_ne_zero hd h.2.1.continuous h.2.2.2.2 u

/-- Positivity of the antipodal curvature sum $\rho(u) + \rho(u + \pi)$ on an oval. -/
theorem IsSmoothStrictlyConvexOval.radiusSum_pos {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (h : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    0 < radiusSum ρ (fun s ↦ ρ (s + Real.pi)) u := by
  rw [radiusSum_apply]
  exact add_pos (h.2.2.2.2 u) (h.2.2.2.2 (u + Real.pi))

/-- Antipodal logarithmic curvature ratio $F(u) = \log(\rho(u) / \rho(u + \pi))$. -/
noncomputable def ovalLogRatio (ρ : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.log (ρ u / ρ (u + Real.pi))

/-- Unapplied definition of `ovalLogRatio`. -/
theorem ovalLogRatio_def (ρ : ℝ → ℝ) :
    ovalLogRatio ρ = fun u ↦ Real.log (ρ u / ρ (u + Real.pi)) := by rfl

/-- Evaluation of `ovalLogRatio`. -/
@[simp]
theorem ovalLogRatio_apply (ρ : ℝ → ℝ) (u : ℝ) :
    ovalLogRatio ρ u = Real.log (ρ u / ρ (u + Real.pi)) := by rfl

/-- For positive $\rho$, `ovalLogRatio ρ u` vanishes iff $\rho(u) = \rho(u + \pi)$. -/
theorem ovalLogRatio_eq_zero_iff {ρ : ℝ → ℝ} (hρ_pos : ∀ u, 0 < ρ u) (u : ℝ) :
    ovalLogRatio ρ u = 0 ↔ ρ u = ρ (u + Real.pi) := by
  rw [ovalLogRatio_apply]
  have hu := hρ_pos u
  have hup := hρ_pos (u + Real.pi)
  constructor
  · intro hlog
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log (div_pos hu hup), Real.exp_zero, div_eq_one_iff_eq (ne_of_gt hup)] at hexp
    exact hexp
  · intro heq
    rw [heq, div_self (ne_of_gt hup), Real.log_one]

/-- $\pi$-anti-periodicity of `ovalLogRatio ρ` for any positive $2\pi$-periodic $\rho$. -/
theorem ovalLogRatio_antiperiodic {ρ : ℝ → ℝ} (hρ_per : Function.Periodic ρ (2 * Real.pi))
    (hρ_pos : ∀ u, 0 < ρ u) :
    Function.Antiperiodic (ovalLogRatio ρ) Real.pi := by
  intro u
  rw [ovalLogRatio_apply, ovalLogRatio_apply]
  have h2 : ρ (u + Real.pi + Real.pi) = ρ u := by
    rw [add_assoc, ← two_mul]; exact hρ_per u
  rw [h2, Real.log_div (ne_of_gt (hρ_pos (u + Real.pi))) (ne_of_gt (hρ_pos u)),
    Real.log_div (ne_of_gt (hρ_pos u)) (ne_of_gt (hρ_pos (u + Real.pi)))]
  ring

/-- Smoothness of `ovalLogRatio ρ` when $\rho$ is smooth and everywhere positive. -/
theorem contDiff_ovalLogRatio {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ u, 0 < ρ u) :
    ContDiff ℝ ∞ (ovalLogRatio ρ) := by
  have heq : ovalLogRatio ρ = fun u ↦ Real.log (ρ u) - Real.log (ρ (u + Real.pi)) := by
    funext u
    rw [ovalLogRatio_apply, Real.log_div (ne_of_gt (hρ_pos u)) (ne_of_gt (hρ_pos (u + Real.pi)))]
  rw [heq]
  have hlog1 : ContDiff ℝ ∞ (fun u ↦ Real.log (ρ u)) :=
    contDiff_iff_contDiffAt.mpr fun u ↦
      (Real.contDiffAt_log.mpr (ne_of_gt (hρ_pos u))).comp u hρ.contDiffAt
  have hρ_shift : ContDiff ℝ ∞ (fun u ↦ ρ (u + Real.pi)) :=
    hρ.comp (contDiff_id.add contDiff_const)
  have hlog2 : ContDiff ℝ ∞ (Real.log ∘ fun u ↦ ρ (u + Real.pi)) :=
    contDiff_iff_contDiffAt.mpr fun u ↦
      (Real.contDiffAt_log.mpr (ne_of_gt (hρ_pos (u + Real.pi)))).comp u hρ_shift.contDiffAt
  exact hlog1.sub hlog2

private lemma deriv_antiperiodic {g : ℝ → ℝ} {p : ℝ} (hg : Differentiable ℝ g)
    (hg_anti : Function.Antiperiodic g p) :
    Function.Antiperiodic (deriv g) p := by
  intro u
  have hfun : (fun s ↦ g (s + p)) = fun s ↦ -g s := funext hg_anti
  have hd1 : HasDerivAt (fun s ↦ g (s + p)) (deriv g (u + p)) u :=
    (hg (u + p)).hasDerivAt.comp_add_const u p
  rw [hfun] at hd1
  exact hd1.unique (hg u).hasDerivAt.neg

/-- $\pi$-anti-periodicity of the derivative `deriv (ovalLogRatio ρ)`. -/
theorem deriv_ovalLogRatio_antiperiodic {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_per : Function.Periodic ρ (2 * Real.pi)) (hρ_pos : ∀ u, 0 < ρ u) :
    Function.Antiperiodic (deriv (ovalLogRatio ρ)) Real.pi :=
  deriv_antiperiodic ((contDiff_ovalLogRatio hρ hρ_pos).differentiable (by simp))
    (ovalLogRatio_antiperiodic hρ_per hρ_pos)

/-- Representation of the antipodal curvature difference in terms of `ovalLogRatio`:
$\Delta_\rho(u) = \rho(u + \pi)\,(\exp(F(u)) - 1)$. -/
theorem oval_radiusDiff_eq_exp_ovalLogRatio {ρ : ℝ → ℝ} (hρ_pos : ∀ u, 0 < ρ u) (u : ℝ) :
    radiusDiff ρ (fun s ↦ ρ (s + Real.pi)) u =
      ρ (u + Real.pi) * (Real.exp (ovalLogRatio ρ u) - 1) := by
  rw [radiusDiff_apply, ovalLogRatio_apply,
    Real.exp_log (div_pos (hρ_pos u) (hρ_pos (u + Real.pi)))]
  have hne : ρ (u + Real.pi) ≠ 0 := ne_of_gt (hρ_pos (u + Real.pi))
  field_simp [hne]

/-- Representation of `deriv (ovalLogRatio ρ)` in terms of the antipodal Wronskian:
$F'(u) = -\mathcal{J}_\rho(u) / (\rho(u)\,\rho(u + \pi))$. -/
theorem deriv_ovalLogRatio_eq_neg_wronskian {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ)
    (hρ_pos : ∀ u, 0 < ρ u) (u : ℝ) :
    deriv (ovalLogRatio ρ) u =
      -radiusWronskian ρ (fun s ↦ ρ (s + Real.pi)) u / (ρ u * ρ (u + Real.pi)) := by
  have heq : ovalLogRatio ρ = fun s ↦ Real.log (ρ s) - Real.log (ρ (s + Real.pi)) := by
    funext s
    rw [ovalLogRatio_apply, Real.log_div (ne_of_gt (hρ_pos s)) (ne_of_gt (hρ_pos (s + Real.pi)))]
  have hd_shift : HasDerivAt (fun s ↦ ρ (s + Real.pi)) (deriv ρ (u + Real.pi)) u :=
    (hρ (u + Real.pi)).hasDerivAt.comp_add_const u Real.pi
  have hd1 : HasDerivAt (fun s ↦ Real.log (ρ s)) ((ρ u)⁻¹ * deriv ρ u) u := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log (ne_of_gt (hρ_pos u))).comp u (hρ u).hasDerivAt
  have hd2 : HasDerivAt (fun s ↦ Real.log (ρ (s + Real.pi)))
      ((ρ (u + Real.pi))⁻¹ * deriv ρ (u + Real.pi)) u := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log (ne_of_gt (hρ_pos (u + Real.pi)))).comp u hd_shift
  have hdF : deriv (ovalLogRatio ρ) u =
      (ρ u)⁻¹ * deriv ρ u - (ρ (u + Real.pi))⁻¹ * deriv ρ (u + Real.pi) := by
    rw [heq]; exact (hd1.sub hd2).deriv
  rw [hdF, radiusWronskian_apply, hd_shift.deriv]
  have hne1 : ρ u ≠ 0 := ne_of_gt (hρ_pos u)
  have hne2 : ρ (u + Real.pi) ≠ 0 := ne_of_gt (hρ_pos (u + Real.pi))
  field_simp [hne1, hne2]
  ring

/-! ### 2. Quotient Zero Sets and Vanishing Orders on `AddCircle Real.pi` -/

private lemma antiperiodic_zsmul_eq_or_neg {g : ℝ → ℝ}
    (hg_anti : Function.Antiperiodic g Real.pi) (k : ℤ) :
    (∀ u, g (u + k • Real.pi) = g u) ∨ (∀ u, g (u + k • Real.pi) = -g u) := by
  induction k using Int.induction_on with
  | zero => exact Or.inl fun u ↦ by simp
  | succ n ih =>
    rcases ih with h | h
    · refine Or.inr fun u ↦ ?_
      rw [show u + ((n : ℤ) + 1) • Real.pi = (u + (n : ℤ) • Real.pi) + Real.pi by
        simp [add_smul, add_assoc], hg_anti, h]
    · refine Or.inl fun u ↦ ?_
      rw [show u + ((n : ℤ) + 1) • Real.pi = (u + (n : ℤ) • Real.pi) + Real.pi by
        simp [add_smul, add_assoc], hg_anti, h, neg_neg]
  | pred n ih =>
    rcases ih with h | h
    · refine Or.inr fun u ↦ ?_
      have hstep : u + (-(n : ℤ)) • Real.pi = (u + (-(n : ℤ) - 1) • Real.pi) + Real.pi := by
        simp [sub_smul, add_assoc]
      have hneg := hg_anti (u + (-(n : ℤ) - 1) • Real.pi)
      rw [← hstep, h] at hneg; linarith
    · refine Or.inl fun u ↦ ?_
      have hstep : u + (-(n : ℤ)) • Real.pi = (u + (-(n : ℤ) - 1) • Real.pi) + Real.pi := by
        simp [sub_smul, add_assoc]
      have hneg := hg_anti (u + (-(n : ℤ) - 1) • Real.pi)
      rw [← hstep, h] at hneg; linarith

/-- Well-definedness of vanishing order on `AddCircle Real.pi` for any smooth $\pi$-anti-periodic
function $g \colon \mathbb{R} \to \mathbb{R}$. -/
theorem hasVanishingOrderAt_antiperiodic_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg_anti : Function.Antiperiodic g Real.pi) {u₁ u₂ : ℝ}
    (hu : (u₁ : AddCircle Real.pi) = (u₂ : AddCircle Real.pi)) (m : ℕ) :
    ContDiff.HasVanishingOrderAt g u₁ m ↔ ContDiff.HasVanishingOrderAt g u₂ m := by
  rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hu) with ⟨k, hk⟩
  have hu₂ : u₂ = u₁ + k • Real.pi := by linarith
  subst hu₂
  let ψ : ℝ → ℝ := fun s ↦ s + k • Real.pi
  have hψ : ContDiffAt ℝ ∞ ψ u₁ := contDiffAt_id.add contDiffAt_const
  have hdψ : HasDerivAt ψ 1 u₁ := by simpa [ψ] using (hasDerivAt_id u₁).add_const (k • Real.pi)
  have hψ' : deriv ψ u₁ ≠ 0 := by rw [hdψ.deriv]; exact one_ne_zero
  rw [(ContDiff.HasVanishingOrderAt.comp_diffeo (m := m) hg.contDiffAt hψ hψ').symm]
  rcases antiperiodic_zsmul_eq_or_neg hg_anti k with hpos | hneg
  · have heq : g ∘ ψ = g := funext hpos
    rw [heq]
  · have heq : g ∘ ψ = fun s ↦ -g s := funext hneg
    rw [heq]
    exact ⟨fun h ↦ h.neg,
      fun h ↦ h.neg.congr_eventuallyEq (Filter.Eventually.of_forall fun t ↦ neg_neg (g t))⟩

/-- Vanishing order at a class $q \in \mathbb{R} / \pi\mathbb{Z}$ of a function
$g \colon \mathbb{R} \to \mathbb{R}$, equal to $0$ when no representative has finite vanishing
order. -/
noncomputable def antiperiodicZeroOrder (g : ℝ → ℝ) (q : AddCircle Real.pi) : ℕ :=
  @dite ℕ (∃ m : ℕ, ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ContDiff.HasVanishingOrderAt g u m)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Evaluation of `antiperiodicZeroOrder` from `ContDiff.HasVanishingOrderAt` at any
representative $u \in \mathbb{R}$. -/
theorem antiperiodicZeroOrder_eq_of_hasVanishingOrderAt {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg_anti : Function.Antiperiodic g Real.pi) {u : ℝ} {m : ℕ}
    (hm : ContDiff.HasVanishingOrderAt g u m) :
    antiperiodicZeroOrder g (u : AddCircle Real.pi) = m := by
  unfold antiperiodicZeroOrder
  split_ifs with h
  · rcases h.choose_spec with ⟨v, hv, hvm⟩
    exact ((hasVanishingOrderAt_antiperiodic_iff hg hg_anti hv _).mp hvm).unique hm
  · exact absurd ⟨m, u, rfl, hm⟩ h

/-- Quotient zero set $\mathcal{Z}_{E_{1/2}} = \{[u] \in \mathbb{R} / \pi\mathbb{Z} : F(u) = 0\}$
of `ovalLogRatio ρ`. -/
def ovalWignerZeroSet (ρ : ℝ → ℝ) : Set (AddCircle Real.pi) :=
  {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ovalLogRatio ρ u = 0}

/-- Membership characterization for `ovalWignerZeroSet`. -/
@[simp]
theorem mem_ovalWignerZeroSet_iff {ρ : ℝ → ℝ} {q : AddCircle Real.pi} :
    q ∈ ovalWignerZeroSet ρ ↔
      ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ovalLogRatio ρ u = 0 := by rfl

/-- Quotient zero set $\mathcal{Z}_{\mathrm{CSS}}$ of `deriv (ovalLogRatio ρ)` in
$\mathbb{R} / \pi\mathbb{Z}$. -/
def ovalCSSZeroSet (ρ : ℝ → ℝ) : Set (AddCircle Real.pi) :=
  {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ deriv (ovalLogRatio ρ) u = 0}

/-- Membership characterization for `ovalCSSZeroSet`. -/
@[simp]
theorem mem_ovalCSSZeroSet_iff {ρ : ℝ → ℝ} {q : AddCircle Real.pi} :
    q ∈ ovalCSSZeroSet ρ ↔
      ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ deriv (ovalLogRatio ρ) u = 0 := by rfl

/-- Total vanishing multiplicity $\mathcal{O}_{E_{1/2}}$ of `ovalLogRatio ρ` on
`ovalWignerZeroSet ρ`. -/
noncomputable def ovalWignerTotalOrder (ρ : ℝ → ℝ) : ℕ :=
  ∑ᶠ q ∈ ovalWignerZeroSet ρ, antiperiodicZeroOrder (ovalLogRatio ρ) q

/-- Unfolding identity for `ovalWignerTotalOrder`. -/
theorem ovalWignerTotalOrder_def (ρ : ℝ → ℝ) :
    ovalWignerTotalOrder ρ =
      ∑ᶠ q ∈ ovalWignerZeroSet ρ, antiperiodicZeroOrder (ovalLogRatio ρ) q := by rfl

/-- `Finset.sum` expression for `ovalWignerTotalOrder` when `ovalWignerZeroSet ρ` is finite. -/
theorem ovalWignerTotalOrder_eq_sum {ρ : ℝ → ℝ} (hFin : (ovalWignerZeroSet ρ).Finite) :
    ovalWignerTotalOrder ρ =
      ∑ q ∈ hFin.toFinset, antiperiodicZeroOrder (ovalLogRatio ρ) q := by
  rw [ovalWignerTotalOrder_def]
  have hs : ovalWignerZeroSet ρ = (hFin.toFinset : Set (AddCircle Real.pi)) :=
    hFin.coe_toFinset.symm
  conv_lhs => rw [hs]
  exact finsum_mem_coe_finset (antiperiodicZeroOrder (ovalLogRatio ρ)) hFin.toFinset

/-- Total vanishing multiplicity $\mathcal{O}_{\mathrm{CSS}}$ of `deriv (ovalLogRatio ρ)` on
`ovalCSSZeroSet ρ`. -/
noncomputable def ovalCSSTotalOrder (ρ : ℝ → ℝ) : ℕ :=
  ∑ᶠ q ∈ ovalCSSZeroSet ρ, antiperiodicZeroOrder (deriv (ovalLogRatio ρ)) q

/-- Unfolding identity for `ovalCSSTotalOrder`. -/
theorem ovalCSSTotalOrder_def (ρ : ℝ → ℝ) :
    ovalCSSTotalOrder ρ =
      ∑ᶠ q ∈ ovalCSSZeroSet ρ, antiperiodicZeroOrder (deriv (ovalLogRatio ρ)) q := by rfl

/-- `Finset.sum` expression for `ovalCSSTotalOrder` when `ovalCSSZeroSet ρ` is finite. -/
theorem ovalCSSTotalOrder_eq_sum {ρ : ℝ → ℝ} (hFin : (ovalCSSZeroSet ρ).Finite) :
    ovalCSSTotalOrder ρ =
      ∑ q ∈ hFin.toFinset, antiperiodicZeroOrder (deriv (ovalLogRatio ρ)) q := by
  rw [ovalCSSTotalOrder_def]
  have hs : ovalCSSZeroSet ρ = (hFin.toFinset : Set (AddCircle Real.pi)) :=
    hFin.coe_toFinset.symm
  conv_lhs => rw [hs]
  exact finsum_mem_coe_finset (antiperiodicZeroOrder (deriv (ovalLogRatio ρ))) hFin.toFinset

/-! ### 3. Finiteness, Rolle Interlacing, and Anti-Periodic Parity -/

private lemma mem_antiperiodicZeroSet_coe_iff {g : ℝ → ℝ}
    (hg_anti : Function.Antiperiodic g Real.pi) (u : ℝ) :
    (u : AddCircle Real.pi) ∈
      {q : AddCircle Real.pi | ∃ v : ℝ, (v : AddCircle Real.pi) = q ∧ g v = 0} ↔ g u = 0 := by
  constructor
  · rintro ⟨v, hv, hgv⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hv) with ⟨k, hk⟩
    have hu : u = v + k • Real.pi := by linarith
    subst hu
    rcases antiperiodic_zsmul_eq_or_neg hg_anti k with hpos | hneg
    · rw [hpos, hgv]
    · rw [hneg, hgv, neg_zero]
  · exact fun hu ↦ ⟨u, rfl, hu⟩

/-- Representative membership characterization for `ovalWignerZeroSet`. -/
theorem coe_mem_ovalWignerZeroSet_iff {ρ : ℝ → ℝ} (hρ_per : Function.Periodic ρ (2 * Real.pi))
    (hρ_pos : ∀ u, 0 < ρ u) (u : ℝ) :
    (u : AddCircle Real.pi) ∈ ovalWignerZeroSet ρ ↔ ovalLogRatio ρ u = 0 :=
  mem_antiperiodicZeroSet_coe_iff (ovalLogRatio_antiperiodic hρ_per hρ_pos) u

/-- Representative membership characterization for `ovalCSSZeroSet`. -/
theorem coe_mem_ovalCSSZeroSet_iff {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_per : Function.Periodic ρ (2 * Real.pi)) (hρ_pos : ∀ u, 0 < ρ u) (u : ℝ) :
    (u : AddCircle Real.pi) ∈ ovalCSSZeroSet ρ ↔ deriv (ovalLogRatio ρ) u = 0 :=
  mem_antiperiodicZeroSet_coe_iff (deriv_ovalLogRatio_antiperiodic hρ hρ_per hρ_pos) u

private lemma coe_addCircle_ne_of_Ioo {a b : ℝ} (hab : a < b) (hba : b < a + Real.pi) :
    (a : AddCircle Real.pi) ≠ (b : AddCircle Real.pi) := by
  intro heq
  rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp heq) with ⟨k, hk⟩
  have hpi := Real.pi_pos
  have hk_eq : (k : ℝ) * Real.pi = b - a := by linarith [hk, zsmul_eq_mul Real.pi k]
  have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk_ge : (1 : ℤ) ≤ k := Int.cast_pos.mp hk0
  have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  linarith

private lemma coe_addCircle_injOn_Ico (c : ℝ) :
    Set.InjOn (fun x : ℝ ↦ (x : AddCircle Real.pi)) (Ico c (c + Real.pi)) := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd hxy (coe_addCircle_ne_of_Ioo hlt (by linarith [hx.1, hy.2]))
  · rfl
  · exact absurd hxy.symm (coe_addCircle_ne_of_Ioo hgt (by linarith [hy.1, hx.2]))

private lemma exists_rep_mem_Ico (c : ℝ) (q : AddCircle Real.pi) :
    ∃ x ∈ Ico c (c + Real.pi), (x : AddCircle Real.pi) = q := by
  rcases Quotient.exists_rep q with ⟨v, rfl⟩
  let k : ℤ := ⌊(v - c) / Real.pi⌋
  refine ⟨v - k • Real.pi, ?_, ?_⟩
  · have hpi := Real.pi_pos
    have hle := (le_div_iff₀ hpi).mp (Int.floor_le ((v - c) / Real.pi))
    have hlt := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((v - c) / Real.pi))
    simp only [mem_Ico, zsmul_eq_mul]
    constructor <;> linarith
  · symm
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
    simp [zsmul_eq_mul]; ring

private lemma image_Ico_zeroSet_eq {g : ℝ → ℝ} (hg_anti : Function.Antiperiodic g Real.pi)
    (c : ℝ) :
    (fun x : ℝ ↦ (x : AddCircle Real.pi)) '' {x ∈ Ico c (c + Real.pi) | g x = 0} =
      {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0} := by
  ext q
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨x, ⟨_, hgx⟩, hxq⟩ ↦ ⟨x, hxq, hgx⟩, fun hq ↦ ?_⟩
  rcases exists_rep_mem_Ico c q with ⟨x, hx, rfl⟩
  exact ⟨x, ⟨hx, (mem_antiperiodicZeroSet_coe_iff hg_anti x).mp hq⟩, rfl⟩

private lemma finite_zeros_on_Icc_of_hasVanishingOrderAt {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hord : ∀ u, g u = 0 → ∃ m, ContDiff.HasVanishingOrderAt g u m) (a b : ℝ) :
    {x ∈ Icc a b | g x = 0}.Finite := by
  have hiso : ∀ u ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ u ∈ U ∧
      ∀ x ∈ U, g x = 0 → x = u := by
    intro u _
    by_cases hgu : g u = 0
    · rcases hord u hgu with ⟨m, hm⟩
      have hm_ne : m ≠ 0 := fun hm0 ↦ by
        subst hm0; exact hm.iteratedDeriv_ne_zero (by simpa using hgu)
      rcases ContDiff.exists_contDiffAt_eq_pow_mul hg.contDiffAt
        (fun k hk ↦ hm.iteratedDeriv_eq_zero hk) with ⟨h, hh_cd, hfg, hh0, _⟩
      have hh_ne : h u ≠ 0 := by
        rw [hh0, smul_eq_mul]
        exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
          hm.iteratedDeriv_ne_zero
      have hnhds : ∀ᶠ x in 𝓝 u, g x = (x - u) ^ m * h x ∧ h x ≠ 0 :=
        (hfg.mono fun x hx ↦ by simpa using hx).and
          (hh_cd.continuousAt.eventually_ne hh_ne)
      rcases mem_nhds_iff.mp hnhds with ⟨U, hU_spec, hU_open, huU⟩
      refine ⟨U, hU_open, huU, fun x hx hgx ↦ ?_⟩
      rcases hU_spec hx with ⟨hx_eq, hhx_ne⟩
      rw [hx_eq] at hgx
      have hsub : x - u = 0 :=
        (pow_eq_zero_iff hm_ne).mp ((mul_eq_zero.mp hgx).resolve_right hhx_ne)
      linarith
    · exact ⟨{x : ℝ | g x ≠ 0}, isOpen_ne_fun hg.continuous continuous_const, hgu,
        fun _ hx hgx ↦ absurd hgx hx⟩
  choose U hU_open huU hU_uniq using hiso
  rcases isCompact_Icc.elim_finite_subcover (fun u : Icc a b ↦ U u.1 u.2)
    (fun u ↦ hU_open u.1 u.2) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, huU x hx⟩) with ⟨t, ht⟩
  refine Set.Finite.subset
    (t.finite_toSet.biUnion (t := fun u : Icc a b ↦ {x ∈ U u.1 u.2 | g x = 0}) fun u _ ↦ ?_)
    fun x ⟨hx_ab, hgx⟩ ↦ ?_
  · exact Set.Subsingleton.finite fun x ⟨hxU, hgx⟩ y ⟨hyU, hgy⟩ ↦
      (hU_uniq u.1 u.2 x hxU hgx).trans (hU_uniq u.1 u.2 y hyU hgy).symm
  · rcases mem_iUnion₂.mp (ht hx_ab) with ⟨u, hut, hxU⟩
    exact mem_iUnion₂.mpr ⟨u, hut, hxU, hgx⟩

private lemma finite_antiperiodicZeroSet_of_hasVanishingOrderAt {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg_anti : Function.Antiperiodic g Real.pi)
    (hord : ∀ u, g u = 0 → ∃ m, ContDiff.HasVanishingOrderAt g u m) :
    {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}.Finite := by
  rw [← image_Ico_zeroSet_eq hg_anti 0]
  refine Set.Finite.image _
    ((finite_zeros_on_Icc_of_hasVanishingOrderAt hg hord 0 Real.pi).subset ?_)
  intro x ⟨hx, hgx⟩
  rw [zero_add] at hx
  exact ⟨Ico_subset_Icc_self hx, hgx⟩

/-- If every zero of `ovalLogRatio ρ` has finite vanishing order on a smooth strictly convex oval,
then `ovalWignerZeroSet ρ` is automatically finite. -/
theorem ovalWignerZeroSet_finite {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ)
    (hOrdW : ∀ u, ovalLogRatio ρ u = 0 →
      ∃ m, ContDiff.HasVanishingOrderAt (ovalLogRatio ρ) u m) :
    (ovalWignerZeroSet ρ).Finite :=
  finite_antiperiodicZeroSet_of_hasVanishingOrderAt
    (contDiff_ovalLogRatio hOval.2.1 hOval.2.2.2.2)
    (ovalLogRatio_antiperiodic hOval.periodic_radius hOval.2.2.2.2) hOrdW

/-- If every zero of `deriv (ovalLogRatio ρ)` has finite vanishing order on a smooth strictly
convex oval, then `ovalCSSZeroSet ρ` is automatically finite. -/
theorem ovalCSSZeroSet_finite {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ)
    (hOrdC : ∀ u, deriv (ovalLogRatio ρ) u = 0 →
      ∃ m, ContDiff.HasVanishingOrderAt (deriv (ovalLogRatio ρ)) u m) :
    (ovalCSSZeroSet ρ).Finite :=
  finite_antiperiodicZeroSet_of_hasVanishingOrderAt
    (contDiff_ovalLogRatio hOval.2.1 hOval.2.2.2.2).deriv'
    (deriv_ovalLogRatio_antiperiodic hOval.2.1 hOval.periodic_radius hOval.2.2.2.2) hOrdC

private lemma ncard_and_sum_antiperiodic_Ico {g : ℝ → ℝ}
    (hg_anti : Function.Antiperiodic g Real.pi) (c : ℝ)
    (hFin : {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}.Finite) :
    ∃ hFinR : {x ∈ Ico c (c + Real.pi) | g x = 0}.Finite,
      hFinR.toFinset.card =
        {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}.ncard ∧
      (∑ x ∈ hFinR.toFinset, antiperiodicZeroOrder g (x : AddCircle Real.pi)) =
        ∑ᶠ q ∈ {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0},
          antiperiodicZeroOrder g q := by
  classical
  set Z : Set (AddCircle Real.pi) :=
    {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}
  set R : Set ℝ := {x ∈ Ico c (c + Real.pi) | g x = 0}
  have hinj : Set.InjOn (fun x : ℝ ↦ (x : AddCircle Real.pi)) R :=
    (coe_addCircle_injOn_Ico c).mono fun x hx ↦ hx.1
  have himg : (fun x : ℝ ↦ (x : AddCircle Real.pi)) '' R = Z :=
    image_Ico_zeroSet_eq hg_anti c
  have hFinR : R.Finite := Set.Finite.of_finite_image (himg.symm ▸ hFin) hinj
  have hfinset_img :
      hFinR.toFinset.image (fun x : ℝ ↦ (x : AddCircle Real.pi)) = hFin.toFinset := by
    ext q
    simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    change (q ∈ (fun x : ℝ ↦ (x : AddCircle Real.pi)) '' R) ↔ q ∈ Z
    rw [himg]
  have hinj_fin : Set.InjOn (fun x : ℝ ↦ (x : AddCircle Real.pi)) (hFinR.toFinset : Set ℝ) := by
    rw [hFinR.coe_toFinset]; exact hinj
  refine ⟨hFinR, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card Z hFin, ← hfinset_img, Finset.card_image_of_injOn hinj_fin]
  · have hZ_eq : Z = (hFin.toFinset : Set (AddCircle Real.pi)) := hFin.coe_toFinset.symm
    have hrhs : (∑ᶠ q ∈ Z, antiperiodicZeroOrder g q) =
        ∑ q ∈ hFin.toFinset, antiperiodicZeroOrder g q := by
      conv_lhs => rw [hZ_eq]
      exact finsum_mem_coe_finset (antiperiodicZeroOrder g) hFin.toFinset
    rw [hrhs, ← hfinset_img, Finset.sum_image hinj_fin]

private lemma pos_of_hasVanishingOrderAt_of_eq_zero {g : ℝ → ℝ} {u : ℝ} {m : ℕ}
    (h0 : g u = 0) (hm : ContDiff.HasVanishingOrderAt g u m) : 1 ≤ m := by
  by_contra hlt
  have hm0 : m = 0 := by omega
  subst hm0
  exact hm.iteratedDeriv_ne_zero (by simpa using h0)

private lemma exists_zero_of_antiperiodic {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_anti : Function.Antiperiodic g Real.pi) : ∃ u : ℝ, g u = 0 := by
  by_cases h0 : g 0 = 0
  · exact ⟨0, h0⟩
  · have hpi : g Real.pi = -g 0 := by simpa using hg_anti 0
    have hmem : (0 : ℝ) ∈ uIcc (g 0) (g Real.pi) := by
      rw [hpi]
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · rw [uIcc_of_le (by linarith)]; exact ⟨le_of_lt hneg, by linarith⟩
      · rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith, le_of_lt hpos⟩
    rcases intermediate_value_uIcc hg_cont.continuousOn hmem with ⟨u, _, hgu⟩
    exact ⟨u, hgu⟩

private lemma exists_sign_on_Ioo {g : ℝ → ℝ} (hg_cont : Continuous g) {c d : ℝ} (hcd : c < d)
    (hne : ∀ u ∈ Ioo c d, g u ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u ∈ Ioo c d, 0 < s * g u := by
  let m : ℝ := (c + d) / 2
  have hm : m ∈ Ioo c d := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  rcases lt_or_gt_of_ne (hne m hm) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun u hu ↦ ?_⟩
    by_contra hle
    have hgu : 0 < g u := lt_of_le_of_ne (by linarith) (hne u hu).symm
    have h0 : (0 : ℝ) ∈ uIcc (g m) (g u) := by
      rw [uIcc_of_le (le_of_lt (hneg.trans hgu))]; exact ⟨le_of_lt hneg, le_of_lt hgu⟩
    rcases intermediate_value_uIcc hg_cont.continuousOn h0 with ⟨y, hy, hgy⟩
    exact hne y (ordConnected_Ioo.uIcc_subset hm hu hy) hgy
  · refine ⟨1, Or.inl rfl, fun u hu ↦ ?_⟩
    by_contra hle
    have hgu : g u < 0 := lt_of_le_of_ne (by linarith) (hne u hu)
    have h0 : (0 : ℝ) ∈ uIcc (g u) (g m) := by
      rw [uIcc_of_le (le_of_lt (hgu.trans hpos))]; exact ⟨le_of_lt hgu, le_of_lt hpos⟩
    rcases intermediate_value_uIcc hg_cont.continuousOn h0 with ⟨y, hy, hgy⟩
    exact hne y (ordConnected_Ioo.uIcc_subset hu hm hy) hgy

private lemma sign_flip_across_vanishingOrder {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {x₀ c d : ℝ}
    {m : ℕ} (hcx : c < x₀) (hxd : x₀ < d) (hm : ContDiff.HasVanishingOrderAt g x₀ m)
    {sL sR : ℝ} (hsL_val : sL = 1 ∨ sL = -1) (hsR_val : sR = 1 ∨ sR = -1)
    (hsL : ∀ x ∈ Ioo c x₀, 0 < sL * g x) (hsR : ∀ x ∈ Ioo x₀ d, 0 < sR * g x) :
    sR = (-1 : ℝ) ^ m * sL := by
  rcases ContDiff.exists_contDiffAt_eq_pow_mul hg.contDiffAt
    (fun k hk ↦ hm.iteratedDeriv_eq_zero hk) with ⟨h, hh_cd, hfg, hh0, _⟩
  have hh_ne : h x₀ ≠ 0 := by
    rw [hh0, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
      hm.iteratedDeriv_ne_zero
  have hh_pos_ev : ∀ᶠ x in 𝓝 x₀, g x = (x - x₀) ^ m * h x ∧ 0 < h x * h x₀ :=
    (hfg.mono fun x hx ↦ by simpa using hx).and
      ((hh_cd.continuousAt.mul continuousAt_const).eventually
        (lt_mem_nhds (mul_self_pos.mpr hh_ne)))
  rcases Metric.mem_nhds_iff.mp hh_pos_ev with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) (min ((x₀ - c) / 2) ((d - x₀) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (by linarith) (by linarith))
  have hδ_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_c : δ ≤ (x₀ - c) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_d : δ ≤ (d - x₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hL_ball : x₀ - δ ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x₀ - δ - x₀ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact hδ_ε
  have hR_ball : x₀ + δ ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x₀ + δ - x₀ = δ by ring, abs_of_pos hδ_pos]
    exact hδ_ε
  rcases hball hL_ball with ⟨hgL, hhL⟩
  rcases hball hR_ball with ⟨hgR, hhR⟩
  have hhLR_pos : 0 < h (x₀ - δ) * h (x₀ + δ) := by
    have hmul := mul_pos hhL hhR
    have hsq : 0 < (h x₀) ^ 2 := sq_pos_of_ne_zero hh_ne
    nlinarith
  have hprod_pos : 0 < (sL * g (x₀ - δ)) * (sR * g (x₀ + δ)) :=
    mul_pos (hsL _ ⟨by dsimp only [δ] at hδ_c ⊢; linarith, by linarith⟩)
      (hsR _ ⟨by linarith, by dsimp only [δ] at hδ_d ⊢; linarith⟩)
  rw [hgL, hgR, show x₀ - δ - x₀ = (-1 : ℝ) * δ by ring,
    show x₀ + δ - x₀ = δ by ring, mul_pow] at hprod_pos
  have hfactor : (sL * ((-1 : ℝ) ^ m * δ ^ m * h (x₀ - δ))) * (sR * (δ ^ m * h (x₀ + δ))) =
      (sL * sR * (-1 : ℝ) ^ m) * ((δ ^ m) ^ 2 * (h (x₀ - δ) * h (x₀ + δ))) := by ring
  rw [hfactor] at hprod_pos
  have hpos_right : 0 < (δ ^ m) ^ 2 * (h (x₀ - δ) * h (x₀ + δ)) :=
    mul_pos (pow_pos (pow_pos hδ_pos m) 2) hhLR_pos
  have hsign_pos : 0 < sL * sR * (-1 : ℝ) ^ m := by nlinarith
  have hpm : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := neg_one_pow_eq_or ℝ m
  rcases hsL_val with rfl | rfl <;> rcases hsR_val with rfl | rfl <;>
    rcases hpm with h1 | h1 <;> rw [h1] at hsign_pos ⊢ <;> linarith

private lemma odd_sum_order_of_antiperiodic {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg_anti : Function.Antiperiodic g Real.pi)
    (hord : ∀ u, g u = 0 → ∃ m, ContDiff.HasVanishingOrderAt g u m) :
    (∑ᶠ q ∈ {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0},
      antiperiodicZeroOrder g q) % 2 = 1 := by
  classical
  have hFin := finite_antiperiodicZeroSet_of_hasVanishingOrderAt hg hg_anti hord
  rcases exists_zero_of_antiperiodic hg.continuous hg_anti with ⟨u₀, hu₀⟩
  rcases ncard_and_sum_antiperiodic_Ico hg_anti u₀ hFin with ⟨hFinR, _, hsum⟩
  rw [← hsum]
  let SW := hFinR.toFinset
  let k := SW.card
  have hu₀_mem : u₀ ∈ SW :=
    hFinR.mem_toFinset.mpr ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, hu₀⟩
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨u₀, hu₀_mem⟩
  let z : Fin k ↪o ℝ := SW.orderEmbOfFin rfl
  have hz_mem : ∀ i : Fin k, z i ∈ Ico u₀ (u₀ + Real.pi) ∧ g (z i) = 0 :=
    fun i ↦ hFinR.mem_toFinset.mp (SW.orderEmbOfFin_mem rfl i)
  have hz0 : z ⟨0, hk_pos⟩ = u₀ := by
    apply le_antisymm _ (hz_mem ⟨0, hk_pos⟩).1.1
    rw [Finset.orderEmbOfFin_zero (s := SW) rfl hk_pos]
    exact Finset.min'_le SW u₀ hu₀_mem
  let zNext : Fin k → ℝ := fun i ↦
    if h : i.1 + 1 < k then z ⟨i.1 + 1, h⟩ else u₀ + Real.pi
  have hz_lt_next : ∀ i : Fin k, z i < zNext i := by
    intro i; dsimp only [zNext]; split_ifs with h
    · exact z.strictMono (Nat.lt_succ_self i.1)
    · exact (hz_mem i).1.2
  have hzNext_le : ∀ i : Fin k, zNext i ≤ u₀ + Real.pi := by
    intro i; dsimp only [zNext]; split_ifs with h
    · exact le_of_lt (hz_mem ⟨i.1 + 1, h⟩).1.2
    · exact le_rfl
  have hzNext_le_z : ∀ {i j : Fin k}, i.1 < j.1 → zNext i ≤ z j := by
    intro i j hij
    have hlt : i.1 + 1 < k := lt_of_le_of_lt hij j.2
    have heq : zNext i = z ⟨i.1 + 1, hlt⟩ := by dsimp only [zNext]; split_ifs; rfl
    rw [heq]
    exact z.monotone (show (⟨i.1 + 1, hlt⟩ : Fin k) ≤ j from hij)
  have hno_zero : ∀ i : Fin k, ∀ x ∈ Ioo (z i) (zNext i), g x ≠ 0 := by
    intro i x hx hgx
    have hx_SW : x ∈ SW := hFinR.mem_toFinset.mpr
      ⟨⟨le_of_lt (lt_of_le_of_lt (hz_mem i).1.1 hx.1), lt_of_lt_of_le hx.2 (hzNext_le i)⟩, hgx⟩
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin SW rfl] at hx_SW
    rcases hx_SW with ⟨j, rfl⟩
    rcases le_or_gt j i with hji | hij
    · exact absurd (lt_of_le_of_lt (z.monotone hji) hx.1) (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le hx.2 (hzNext_le_z hij)) (lt_irrefl _)
  choose s hs_val hs_pos using fun i : Fin k ↦
    exists_sign_on_Ioo hg.continuous (hz_lt_next i) (hno_zero i)
  let m : Fin k → ℕ := fun i ↦ antiperiodicZeroOrder g (z i : AddCircle Real.pi)
  have hm_ord : ∀ i : Fin k, ContDiff.HasVanishingOrderAt g (z i) (m i) := by
    intro i
    rcases hord (z i) (hz_mem i).2 with ⟨mi, hmi⟩
    dsimp only [m]
    rwa [antiperiodicZeroOrder_eq_of_hasVanishingOrderAt hg hg_anti hmi]
  let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩
  have hs0_flip : s ⟨0, hk_pos⟩ = (-1 : ℝ) ^ (m ⟨0, hk_pos⟩) * (-s kLast) := by
    have hkLast_next : zNext kLast = u₀ + Real.pi := by
      have hnot : ¬ (kLast.1 + 1 < k) := by
        rw [show kLast.1 = k - 1 from rfl, Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos)]
        exact lt_irrefl k
      dsimp only [zNext]
      split_ifs
      rfl
    have hL : ∀ x ∈ Ioo (z kLast - Real.pi) (z ⟨0, hk_pos⟩), 0 < (-s kLast) * g x := by
      intro x hx
      rw [hz0] at hx
      have hxp : x + Real.pi ∈ Ioo (z kLast) (zNext kLast) := by
        rw [hkLast_next]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hp := hs_pos kLast (x + Real.pi) hxp
      rw [hg_anti x] at hp; linarith
    have hc_lt : z kLast - Real.pi < z ⟨0, hk_pos⟩ := by
      rw [hz0]; linarith [(hz_mem kLast).1.2]
    have hneg_val : -s kLast = 1 ∨ -s kLast = -1 := by
      rcases hs_val kLast with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    exact sign_flip_across_vanishingOrder hg hc_lt (hz_lt_next ⟨0, hk_pos⟩)
      (hm_ord ⟨0, hk_pos⟩) hneg_val (hs_val _) hL (hs_pos _)
  have hstep : ∀ (j : ℕ) (hj1 : j + 1 < k),
      s ⟨j + 1, hj1⟩ = (-1 : ℝ) ^ (m ⟨j + 1, hj1⟩) * s ⟨j, Nat.lt_of_succ_lt hj1⟩ := by
    intro j hj1
    have hnext_eq : zNext ⟨j, Nat.lt_of_succ_lt hj1⟩ = z ⟨j + 1, hj1⟩ := by
      dsimp only [zNext]; split_ifs; rfl
    have hL : ∀ x ∈ Ioo (z ⟨j, Nat.lt_of_succ_lt hj1⟩) (z ⟨j + 1, hj1⟩),
        0 < s ⟨j, Nat.lt_of_succ_lt hj1⟩ * g x := by
      rw [← hnext_eq]; exact hs_pos ⟨j, Nat.lt_of_succ_lt hj1⟩
    exact sign_flip_across_vanishingOrder hg
      (hnext_eq ▸ hz_lt_next ⟨j, Nat.lt_of_succ_lt hj1⟩)
      (hz_lt_next ⟨j + 1, hj1⟩) (hm_ord ⟨j + 1, hj1⟩) (hs_val _) (hs_val _) hL (hs_pos _)
  have htelescope : ∀ (j : ℕ) (hj : j < k),
      s ⟨j, hj⟩ = -((-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j), m i)) *
        s kLast := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ 0) = {⟨0, hj⟩} := by
        ext i; simp [Fin.ext_iff]
      have hidx : (⟨0, hj⟩ : Fin k) = ⟨0, hk_pos⟩ := rfl
      rw [hfilt, Finset.sum_singleton, hidx, hs0_flip]; ring
    | succ j ih =>
      intro hj
      rw [hstep j hj, ih (Nat.lt_of_succ_lt hj)]
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j + 1) =
          insert (⟨j + 1, hj⟩ : Fin k) (Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨j + 1, hj⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, pow_add]; ring
  have htot := htelescope (k - 1) (Nat.sub_lt hk_pos zero_lt_one)
  have hfilt_all : Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ k - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  change s kLast = _ at htot
  rw [hfilt_all] at htot
  have hs_ne : s kLast ≠ 0 := by rcases hs_val kLast with h | h <;> linarith
  have hpow_neg : (-1 : ℝ) ^ (∑ i : Fin k, m i) = -1 := by
    have : ((-1 : ℝ) ^ (∑ i : Fin k, m i) + 1) * s kLast = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hs_ne |> fun h ↦ by linarith
  have hSW_sum :
      (∑ x ∈ SW, antiperiodicZeroOrder g (x : AddCircle Real.pi)) = ∑ i : Fin k, m i := by
    rw [← Finset.image_orderEmbOfFin_univ SW rfl,
      Finset.sum_image (fun _ _ _ _ h ↦ z.injective h)]
  rw [hSW_sum]
  by_contra hmod
  have hdiv : ∑ i : Fin k, m i = 2 * ((∑ i : Fin k, m i) / 2) := by omega
  rw [hdiv, pow_mul] at hpow_neg
  norm_num at hpow_neg

private lemma antiperiodic_rolle_and_order_le {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF_anti : Function.Antiperiodic F Real.pi)
    (hOrdF : ∀ u, F u = 0 → ∃ m, ContDiff.HasVanishingOrderAt F u m)
    (hOrdF' : ∀ u, deriv F u = 0 → ∃ m, ContDiff.HasVanishingOrderAt (deriv F) u m) :
    {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ F u = 0}.ncard ≤
      {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ deriv F u = 0}.ncard ∧
    (∑ᶠ q ∈ {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ F u = 0},
      antiperiodicZeroOrder F q) ≤
    (∑ᶠ q ∈ {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ deriv F u = 0},
      antiperiodicZeroOrder (deriv F) q) := by
  classical
  have hF' : ContDiff ℝ ∞ (deriv F) := hF.deriv'
  have hF'_anti : Function.Antiperiodic (deriv F) Real.pi :=
    deriv_antiperiodic (hF.differentiable (by simp)) hF_anti
  have hFinW := finite_antiperiodicZeroSet_of_hasVanishingOrderAt hF hF_anti hOrdF
  have hFinC := finite_antiperiodicZeroSet_of_hasVanishingOrderAt hF' hF'_anti hOrdF'
  rcases exists_zero_of_antiperiodic hF.continuous hF_anti with ⟨u₀, hu₀⟩
  rcases ncard_and_sum_antiperiodic_Ico hF_anti u₀ hFinW with ⟨hFinRW, hcardW, hsumW⟩
  rcases ncard_and_sum_antiperiodic_Ico hF'_anti u₀ hFinC with ⟨hFinRC, hcardC, hsumC⟩
  let SW := hFinRW.toFinset
  let SC := hFinRC.toFinset
  let k := SW.card
  let z : Fin k ↪o ℝ := SW.orderEmbOfFin rfl
  have hz_mem : ∀ i : Fin k, z i ∈ Ico u₀ (u₀ + Real.pi) ∧ F (z i) = 0 :=
    fun i ↦ hFinRW.mem_toFinset.mp (SW.orderEmbOfFin_mem rfl i)
  let zNext : Fin k → ℝ := fun i ↦
    if h : i.1 + 1 < k then z ⟨i.1 + 1, h⟩ else u₀ + Real.pi
  have hz_lt_next : ∀ i : Fin k, z i < zNext i := by
    intro i; dsimp only [zNext]; split_ifs with h
    · exact z.strictMono (Nat.lt_succ_self i.1)
    · exact (hz_mem i).1.2
  have hzNext_le : ∀ i : Fin k, zNext i ≤ u₀ + Real.pi := by
    intro i; dsimp only [zNext]; split_ifs with h
    · exact le_of_lt (hz_mem ⟨i.1 + 1, h⟩).1.2
    · exact le_rfl
  have hzNext_zero : ∀ i : Fin k, F (zNext i) = 0 := by
    intro i; dsimp only [zNext]; split_ifs with h
    · exact (hz_mem ⟨i.1 + 1, h⟩).2
    · rw [hF_anti u₀, hu₀, neg_zero]
  choose v hv_mem hv_zero using fun i : Fin k ↦
    exists_deriv_eq_zero (hz_lt_next i) hF.continuous.continuousOn
      ((hz_mem i).2.trans (hzNext_zero i).symm)
  have hv_in_SC : ∀ i : Fin k, v i ∈ SC := fun i ↦
    hFinRC.mem_toFinset.mpr ⟨⟨le_trans (hz_mem i).1.1 (le_of_lt (hv_mem i).1),
      lt_of_lt_of_le (hv_mem i).2 (hzNext_le i)⟩, hv_zero i⟩
  have hzNext_le_z : ∀ {i j : Fin k}, i.1 < j.1 → zNext i ≤ z j := by
    intro i j hij
    have hlt : i.1 + 1 < k := lt_of_le_of_lt hij j.2
    have heq : zNext i = z ⟨i.1 + 1, hlt⟩ := by dsimp only [zNext]; split_ifs; rfl
    rw [heq]
    exact z.monotone (show (⟨i.1 + 1, hlt⟩ : Fin k) ≤ j from hij)
  have hv_strictMono : StrictMono v := fun i j hij ↦
    lt_trans (lt_of_lt_of_le (hv_mem i).2 (hzNext_le_z hij)) (hv_mem j).1
  have hz_ne_v : ∀ i j : Fin k, z j ≠ v i := by
    intro i j; rcases le_or_gt j i with hji | hij
    · exact ne_of_lt (lt_of_le_of_lt (z.monotone hji) (hv_mem i).1)
    · exact ne_of_gt (lt_of_lt_of_le (hv_mem i).2 (hzNext_le_z hij))
  have hB_sub : Finset.univ.image v ⊆ SC := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hv_in_SC i
  have hcard_ineq : k ≤ SC.card := by
    calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ = (Finset.univ.image v).card :=
          (Finset.card_image_of_injective _ hv_strictMono.injective).symm
      _ ≤ SC.card := Finset.card_le_card hB_sub
  refine ⟨by rw [← hcardW, ← hcardC]; exact hcard_ineq, ?_⟩
  rw [← hsumW, ← hsumC]
  let m : Fin k → ℕ := fun i ↦ antiperiodicZeroOrder F (z i : AddCircle Real.pi)
  have hm_spec : ∀ i : Fin k, ContDiff.HasVanishingOrderAt F (z i) (m i) ∧ 1 ≤ m i := by
    intro i
    rcases hOrdF (z i) (hz_mem i).2 with ⟨mi, hmi⟩
    have heq := antiperiodicZeroOrder_eq_of_hasVanishingOrderAt hF hF_anti hmi
    exact ⟨by dsimp only [m]; rwa [heq],
      by dsimp only [m]; rw [heq]; exact pos_of_hasVanishingOrderAt_of_eq_zero (hz_mem i).2 hmi⟩
  have hv_ord_ge_one : ∀ i : Fin k,
      1 ≤ antiperiodicZeroOrder (deriv F) (v i : AddCircle Real.pi) := by
    intro i
    rcases hOrdF' (v i) (hv_zero i) with ⟨mv, hmv⟩
    rw [antiperiodicZeroOrder_eq_of_hasVanishingOrderAt hF' hF'_anti hmv]
    exact pos_of_hasVanishingOrderAt_of_eq_zero (hv_zero i) hmv
  let J : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 2 ≤ m i)
  let A : Finset ℝ := J.image z
  let B : Finset ℝ := Finset.univ.image v
  have hA_sub : A ⊆ SC := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hiJ, rfl⟩
    have h2 : 2 ≤ m i := (Finset.mem_filter.mp hiJ).2
    have hm_succ : ContDiff.HasVanishingOrderAt F (z i) ((m i - 1) + 1) := by
      convert (hm_spec i).1 using 1; omega
    have hd_zero : deriv F (z i) = 0 := by
      simpa using hm_succ.deriv.iteratedDeriv_eq_zero (by omega : 0 < m i - 1)
    exact hFinRC.mem_toFinset.mpr ⟨(hz_mem i).1, hd_zero⟩
  have hA_ord : ∀ i ∈ J,
      antiperiodicZeroOrder (deriv F) (z i : AddCircle Real.pi) = m i - 1 := by
    intro i hiJ
    have h2 : 2 ≤ m i := (Finset.mem_filter.mp hiJ).2
    have hm_succ : ContDiff.HasVanishingOrderAt F (z i) ((m i - 1) + 1) := by
      convert (hm_spec i).1 using 1; omega
    exact antiperiodicZeroOrder_eq_of_hasVanishingOrderAt hF' hF'_anti hm_succ.deriv
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨i, _, hvi⟩
    exact hz_ne_v i j hvi.symm
  have hsumW_eq : (∑ x ∈ SW, antiperiodicZeroOrder F (x : AddCircle Real.pi)) =
      ∑ i : Fin k, m i := by
    rw [← Finset.image_orderEmbOfFin_univ SW rfl,
      Finset.sum_image (fun _ _ _ _ hij ↦ z.injective hij)]
  have hsumA_eq : (∑ x ∈ A, antiperiodicZeroOrder (deriv F) (x : AddCircle Real.pi)) =
      ∑ i : Fin k, (m i - 1) := by
    rw [Finset.sum_image (fun _ _ _ _ hij ↦ z.injective hij), Finset.sum_congr rfl hA_ord]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not ↦ ?_
    have hlt2 : ¬ 2 ≤ m i := fun h2 ↦ hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
    have h1 := (hm_spec i).2
    omega
  have hsumB_ge : k ≤ ∑ x ∈ B, antiperiodicZeroOrder (deriv F) (x : AddCircle Real.pi) := by
    rw [Finset.sum_image (fun _ _ _ _ hij ↦ hv_strictMono.injective hij)]
    calc k = ∑ _i : Fin k, 1 := by simp [k]
      _ ≤ ∑ i : Fin k, antiperiodicZeroOrder (deriv F) (v i : AddCircle Real.pi) :=
          Finset.sum_le_sum fun i _ ↦ hv_ord_ge_one i
  calc ∑ x ∈ SW, antiperiodicZeroOrder F (x : AddCircle Real.pi)
      = ∑ i : Fin k, m i := hsumW_eq
    _ = ∑ i : Fin k, ((m i - 1) + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by have := (hm_spec i).2; omega
    _ = (∑ i : Fin k, (m i - 1)) + k := by rw [Finset.sum_add_distrib]; simp [k]
    _ ≤ (∑ x ∈ A, antiperiodicZeroOrder (deriv F) (x : AddCircle Real.pi)) +
          (∑ x ∈ B, antiperiodicZeroOrder (deriv F) (x : AddCircle Real.pi)) := by
        rw [hsumA_eq]; exact Nat.add_le_add_left hsumB_ge _
    _ = ∑ x ∈ A ∪ B, antiperiodicZeroOrder (deriv F) (x : AddCircle Real.pi) :=
        (Finset.sum_union hdisj).symm
    _ ≤ ∑ x ∈ SC, antiperiodicZeroOrder (deriv F) (x : AddCircle Real.pi) :=
        Finset.sum_le_sum_of_subset (Finset.union_subset hA_sub hB_sub)

/-! ### 4. Signed Speeds and Vanishing-Order Correspondence -/

/-- Signed speed $\frac{1}{2}\,\Delta_\rho(u) = \frac{1}{2}(\rho(u) - \rho(u + \pi))$ of the
antipodal Wigner caustic branch of an oval. -/
noncomputable def ovalWignerSignedSpeed (ρ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * radiusDiff ρ (fun s ↦ ρ (s + Real.pi)) u

/-- Unapplied definition of `ovalWignerSignedSpeed`. -/
theorem ovalWignerSignedSpeed_def (ρ : ℝ → ℝ) :
    ovalWignerSignedSpeed ρ =
      fun u ↦ ((1 : ℝ) / 2) * radiusDiff ρ (fun s ↦ ρ (s + Real.pi)) u := by rfl

/-- Evaluation of `ovalWignerSignedSpeed`. -/
@[simp]
theorem ovalWignerSignedSpeed_apply (ρ : ℝ → ℝ) (u : ℝ) :
    ovalWignerSignedSpeed ρ u =
      ((1 : ℝ) / 2) * radiusDiff ρ (fun s ↦ ρ (s + Real.pi)) u := by rfl

/-- Signed speed $\sigma(u) = \mathcal{J}_\rho(u)\,\|\Delta_\gamma(u)\|^3 /
(\Sigma_\rho(u)^3\,\det(\Delta_\gamma(u), e(u)))$ of the antipodal centre symmetry set branch in
its chord-angle parameter. -/
noncomputable def ovalCSSSignedSpeed (γ : ℝ → ℝ²) (ρ : ℝ → ℝ) (u : ℝ) : ℝ :=
  radiusWronskian ρ (fun s ↦ ρ (s + Real.pi)) u *
    ‖chordVec γ (fun s ↦ γ (s + Real.pi)) u‖ ^ 3 /
    ((radiusSum ρ (fun s ↦ ρ (s + Real.pi)) u) ^ 3 *
      det2 (chordVec γ (fun s ↦ γ (s + Real.pi)) u) (unitTangent u))

/-- Unapplied definition of `ovalCSSSignedSpeed`. -/
theorem ovalCSSSignedSpeed_def (γ : ℝ → ℝ²) (ρ : ℝ → ℝ) :
    ovalCSSSignedSpeed γ ρ = fun u ↦
      radiusWronskian ρ (fun s ↦ ρ (s + Real.pi)) u *
        ‖chordVec γ (fun s ↦ γ (s + Real.pi)) u‖ ^ 3 /
        ((radiusSum ρ (fun s ↦ ρ (s + Real.pi)) u) ^ 3 *
          det2 (chordVec γ (fun s ↦ γ (s + Real.pi)) u) (unitTangent u)) := by rfl

/-- Evaluation of `ovalCSSSignedSpeed`. -/
@[simp]
theorem ovalCSSSignedSpeed_apply (γ : ℝ → ℝ²) (ρ : ℝ → ℝ) (u : ℝ) :
    ovalCSSSignedSpeed γ ρ u =
      radiusWronskian ρ (fun s ↦ ρ (s + Real.pi)) u *
        ‖chordVec γ (fun s ↦ γ (s + Real.pi)) u‖ ^ 3 /
        ((radiusSum ρ (fun s ↦ ρ (s + Real.pi)) u) ^ 3 *
          det2 (chordVec γ (fun s ↦ γ (s + Real.pi)) u) (unitTangent u)) := by rfl

/-- Derivative formula for the antipodal Wigner caustic branch of a smooth strictly convex
oval. -/
theorem deriv_oval_wignerCaustic {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    deriv (wignerCaustic γ (fun s ↦ γ (s + Real.pi))) u =
      ovalWignerSignedSpeed ρ u • unitTangent u := by
  have hd_p : HasDerivAt γ (ρ u • unitTangent u) u := hOval.hasDerivAt u
  have hd_m : HasDerivAt (fun s ↦ γ (s + Real.pi)) (-ρ (u + Real.pi) • unitTangent u) u := by
    simpa [unitTangent_add_pi, smul_neg, neg_smul] using
      (hOval.hasDerivAt (u + Real.pi)).comp_add_const u Real.pi
  have hd_w : HasDerivAt (wignerCaustic γ (fun s ↦ γ (s + Real.pi)))
      (((1 : ℝ) / 2) • (ρ u • unitTangent u + (-ρ (u + Real.pi) • unitTangent u))) u := by
    rw [wignerCaustic_def]
    exact (hd_p.fun_add hd_m).const_smul ((1 : ℝ) / 2)
  rw [hd_w.deriv, ovalWignerSignedSpeed_apply, radiusDiff_apply, ← add_smul, smul_smul,
    sub_eq_add_neg]

/-- Singular parameters of the antipodal Wigner caustic branch of a smooth strictly convex oval
coincide with `ovalWignerZeroSet ρ`. -/
theorem deriv_oval_wignerCaustic_eq_zero_iff {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    deriv (wignerCaustic γ (fun s ↦ γ (s + Real.pi))) u = 0 ↔
      (u : AddCircle Real.pi) ∈ ovalWignerZeroSet ρ := by
  rw [deriv_oval_wignerCaustic hOval u, smul_eq_zero_iff_left (unitTangent_ne_zero u),
    ovalWignerSignedSpeed_apply, radiusDiff_apply,
    coe_mem_ovalWignerZeroSet_iff hOval.periodic_radius hOval.2.2.2.2 u,
    ovalLogRatio_eq_zero_iff hOval.2.2.2.2 u]
  constructor <;> intro h <;> linarith

/-- Vanishing-order equivalence between `ovalLogRatio ρ` and `ovalWignerSignedSpeed ρ` at every
angle $u \in \mathbb{R}$. -/
theorem hasVanishingOrderAt_ovalLogRatio_iff_wignerSignedSpeed {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) (m : ℕ) :
    ContDiff.HasVanishingOrderAt (ovalLogRatio ρ) u m ↔
      ContDiff.HasVanishingOrderAt (ovalWignerSignedSpeed ρ) u m := by
  have hF_cd : ContDiff ℝ ∞ (ovalLogRatio ρ) := contDiff_ovalLogRatio hOval.2.1 hOval.2.2.2.2
  have hexp_van : ∀ k < 1, iteratedDeriv k (fun x : ℝ ↦ Real.exp x - 1) 0 = 0 := by
    intro k hk; have hk0 : k = 0 := by omega
    subst hk0; simp
  rcases ContDiff.exists_contDiff_eq_pow_mul (Real.contDiff_exp.sub contDiff_const) hexp_van with
    ⟨φ, hφ_cd, hφ_eq, hφ0⟩
  have hφ0_val : φ 0 = 1 := by
    rw [hφ0, iteratedDeriv_one, ((Real.hasDerivAt_exp 0).sub_const 1).deriv]; simp
  let g : ℝ → ℝ := fun s ↦ ((1 : ℝ) / 2) * ρ (s + Real.pi) * φ (ovalLogRatio ρ s)
  have hg_cd : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (hOval.2.1.comp (contDiff_id.add contDiff_const))).mul
      (hφ_cd.comp hF_cd)
  have hspeed_eq : ovalWignerSignedSpeed ρ = fun s ↦ g s • ovalLogRatio ρ s := by
    funext s
    rw [ovalWignerSignedSpeed_apply, oval_radiusDiff_eq_exp_ovalLogRatio hOval.2.2.2.2 s,
      hφ_eq (ovalLogRatio ρ s)]
    simp only [g, pow_one, smul_eq_mul]; ring
  by_cases hFu : ovalLogRatio ρ u = 0
  · have hgu_ne : g u ≠ 0 := by
      simp only [g, hFu, hφ0_val, mul_one]
      linarith [hOval.2.2.2.2 (u + Real.pi)]
    rw [hspeed_eq]
    exact (ContDiff.HasVanishingOrderAt.smul_left hg_cd.contDiffAt hF_cd.contDiffAt hgu_ne).symm
  · have hexp_ne : Real.exp (ovalLogRatio ρ u) - 1 ≠ 0 := by
      intro h0
      have hlog := congrArg Real.log (show Real.exp (ovalLogRatio ρ u) = 1 by linarith)
      rw [Real.log_exp, Real.log_one] at hlog
      exact hFu hlog
    rcases eq_or_ne m 0 with rfl | hm_pos
    · rw [ContDiff.hasVanishingOrderAt_iff, ContDiff.hasVanishingOrderAt_iff]
      constructor
      · intro _
        refine ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), ?_⟩
        rw [iteratedDeriv_zero, ovalWignerSignedSpeed_apply,
          oval_radiusDiff_eq_exp_ovalLogRatio hOval.2.2.2.2 u]
        exact mul_ne_zero (by norm_num)
          (mul_ne_zero (ne_of_gt (hOval.2.2.2.2 (u + Real.pi))) hexp_ne)
      · intro _
        exact ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), by simpa using hFu⟩
    · have h0lt : 0 < m := Nat.pos_of_ne_zero hm_pos
      refine ⟨fun h ↦ absurd (by simpa using h.iteratedDeriv_eq_zero h0lt) hFu, fun h ↦ ?_⟩
      have hsp0 : ovalWignerSignedSpeed ρ u = 0 := by simpa using h.iteratedDeriv_eq_zero h0lt
      rw [ovalWignerSignedSpeed_apply, oval_radiusDiff_eq_exp_ovalLogRatio hOval.2.2.2.2 u]
        at hsp0
      have hpos := hOval.2.2.2.2 (u + Real.pi)
      exact absurd (by nlinarith : Real.exp (ovalLogRatio ρ u) - 1 = 0) hexp_ne

/-- Derivative formula for the antipodal centre symmetry set branch of a smooth strictly convex
oval: $S'(u) = (\mathcal{J}_\rho(u) / \Sigma_\rho(u)^2)\,\Delta_\gamma(u)$. -/
theorem deriv_oval_cssCurve {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    deriv (cssCurve γ (fun s ↦ γ (s + Real.pi)) ρ (fun s ↦ ρ (s + Real.pi))) u =
      (radiusWronskian ρ (fun s ↦ ρ (s + Real.pi)) u /
        (radiusSum ρ (fun s ↦ ρ (s + Real.pi)) u) ^ 2) •
        chordVec γ (fun s ↦ γ (s + Real.pi)) u := by
  let γm : ℝ → ℝ² := fun s ↦ γ (s + Real.pi)
  let ρm : ℝ → ℝ := fun s ↦ ρ (s + Real.pi)
  have hd_γp : HasDerivAt γ (ρ u • unitTangent u) u := hOval.hasDerivAt u
  have hd_γm : HasDerivAt γm ((-ρm u) • unitTangent u) u := by
    simpa [γm, ρm, unitTangent_add_pi, smul_neg, neg_smul] using
      (hOval.hasDerivAt (u + Real.pi)).comp_add_const u Real.pi
  have hd_chord : HasDerivAt (chordVec γ γm) (radiusSum ρ ρm u • unitTangent u) u := by
    rw [chordVec_def, radiusSum_apply]
    convert hd_γp.fun_sub hd_γm using 1
    ext i; simp [PiLp.smul_apply, smul_eq_mul]; ring
  have hd_ρp : HasDerivAt ρ (deriv ρ u) u := (hOval.2.1.differentiable (by simp) u).hasDerivAt
  have hd_ρm : HasDerivAt ρm (deriv ρm u) u :=
    ((hOval.2.1.comp (contDiff_id.add contDiff_const)).differentiable (by simp) u).hasDerivAt
  have hsum_ne : radiusSum ρ ρm u ≠ 0 := ne_of_gt (hOval.radiusSum_pos u)
  have hd_quot : HasDerivAt (fun s ↦ ρm s / radiusSum ρ ρm s)
      (radiusWronskian ρ ρm u / (radiusSum ρ ρm u) ^ 2) u := by
    have hsum_ne' : ρ u + ρm u ≠ 0 := by simpa [radiusSum_apply] using hsum_ne
    rw [radiusSum_def]
    convert hd_ρm.fun_div (hd_ρp.fun_add hd_ρm) hsum_ne' using 1
    rw [radiusWronskian_apply]
    ring
  have hd_css : HasDerivAt (cssCurve γ γm ρ ρm)
      ((-ρm u) • unitTangent u +
        ((ρm u / radiusSum ρ ρm u) • (radiusSum ρ ρm u • unitTangent u) +
          (radiusWronskian ρ ρm u / (radiusSum ρ ρm u) ^ 2) • chordVec γ γm u)) u := by
    rw [cssCurve_def]
    exact hd_γm.fun_add (hd_quot.fun_smul hd_chord)
  change deriv (cssCurve γ γm ρ ρm) u =
    (radiusWronskian ρ ρm u / (radiusSum ρ ρm u) ^ 2) • chordVec γ γm u
  rw [hd_css.deriv, smul_smul, div_mul_cancel₀ _ hsum_ne, neg_smul]
  abel

/-- Singular parameters of the antipodal centre symmetry set branch of a smooth strictly convex
oval coincide with `ovalCSSZeroSet ρ`. -/
theorem deriv_oval_cssCurve_eq_zero_iff {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) :
    deriv (cssCurve γ (fun s ↦ γ (s + Real.pi)) ρ (fun s ↦ ρ (s + Real.pi))) u = 0 ↔
      (u : AddCircle Real.pi) ∈ ovalCSSZeroSet ρ := by
  rw [deriv_oval_cssCurve hOval u, smul_eq_zero_iff_left (hOval.chordVec_ne_zero u),
    coe_mem_ovalCSSZeroSet_iff hOval.2.1 hOval.periodic_radius hOval.2.2.2.2 u,
    deriv_ovalLogRatio_eq_neg_wronskian (hOval.2.1.differentiable (by simp)) hOval.2.2.2.2 u]
  have hsum_ne : (radiusSum ρ (fun s ↦ ρ (s + Real.pi)) u) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (hOval.radiusSum_pos u))
  have hprod_ne : ρ u * ρ (u + Real.pi) ≠ 0 :=
    mul_ne_zero (ne_of_gt (hOval.2.2.2.2 u)) (ne_of_gt (hOval.2.2.2.2 (u + Real.pi)))
  rw [div_eq_zero_iff, div_eq_zero_iff]
  constructor
  · intro h
    have h0 := h.resolve_right hsum_ne
    exact Or.inl (by linarith)
  · intro h
    have h0 := h.resolve_right hprod_ne
    exact Or.inl (by linarith)

/-- Vanishing-order equivalence between `deriv (ovalLogRatio ρ)`, the antipodal Wronskian, and
`ovalCSSSignedSpeed γ ρ` at every angle $u \in \mathbb{R}$. -/
theorem hasVanishingOrderAt_deriv_ovalLogRatio_iff_cssSignedSpeed {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ) (u : ℝ) (m : ℕ) :
    (ContDiff.HasVanishingOrderAt (deriv (ovalLogRatio ρ)) u m ↔
      ContDiff.HasVanishingOrderAt (radiusWronskian ρ (fun s ↦ ρ (s + Real.pi))) u m) ∧
    (ContDiff.HasVanishingOrderAt (deriv (ovalLogRatio ρ)) u m ↔
      ContDiff.HasVanishingOrderAt (ovalCSSSignedSpeed γ ρ) u m) := by
  let γm : ℝ → ℝ² := fun s ↦ γ (s + Real.pi)
  let ρm : ℝ → ℝ := fun s ↦ ρ (s + Real.pi)
  have hF'_cd : ContDiff ℝ ∞ (deriv (ovalLogRatio ρ)) :=
    (contDiff_ovalLogRatio hOval.2.1 hOval.2.2.2.2).deriv'
  have hρm_cd : ContDiff ℝ ∞ ρm := hOval.2.1.comp (contDiff_id.add contDiff_const)
  have hJ_eq : radiusWronskian ρ ρm =
      fun s ↦ (-(ρ s * ρm s)) • deriv (ovalLogRatio ρ) s := by
    funext s
    have hne : ρ s * ρ (s + Real.pi) ≠ 0 :=
      mul_ne_zero (ne_of_gt (hOval.2.2.2.2 s)) (ne_of_gt (hOval.2.2.2.2 (s + Real.pi)))
    have h := deriv_ovalLogRatio_eq_neg_wronskian
      (hOval.2.1.differentiable (by simp)) hOval.2.2.2.2 s
    rw [eq_div_iff hne] at h
    dsimp only [ρm]
    rw [smul_eq_mul]
    linarith
  have hw1_cd : ContDiffAt ℝ ∞ (fun s ↦ -(ρ s * ρm s)) u :=
    (hOval.2.1.mul hρm_cd).neg.contDiffAt
  have hw1_ne : -(ρ u * ρm u) ≠ 0 :=
    neg_ne_zero.mpr
      (mul_ne_zero (ne_of_gt (hOval.2.2.2.2 u)) (ne_of_gt (hOval.2.2.2.2 (u + Real.pi))))
  have hiff_J : ContDiff.HasVanishingOrderAt (deriv (ovalLogRatio ρ)) u m ↔
      ContDiff.HasVanishingOrderAt (radiusWronskian ρ ρm) u m := by
    rw [hJ_eq]
    exact (ContDiff.HasVanishingOrderAt.smul_left hw1_cd hF'_cd.contDiffAt hw1_ne).symm
  have hchord_cd : ContDiff ℝ ∞ (chordVec γ γm) := by
    rw [chordVec_def]
    exact hOval.1.sub (hOval.1.comp (contDiff_id.add contDiff_const))
  have hnorm_cd : ContDiffAt ℝ ∞ (fun s ↦ ‖chordVec γ γm s‖ ^ 3) u :=
    (ContDiffAt.norm ℝ hchord_cd.contDiffAt (hOval.chordVec_ne_zero u)).pow 3
  have hdet_cd : ContDiff ℝ ∞ (fun s ↦ det2 (chordVec γ γm s) (unitTangent s)) := by
    have hc0 : ContDiff ℝ ∞ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ chordVec γ γm) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hchord_cd
    have hc1 : ContDiff ℝ ∞ ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ chordVec γ γm) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hchord_cd
    have heq : (fun s ↦ det2 (chordVec γ γm s) (unitTangent s)) =
        fun s ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ chordVec γ γm) s * Real.sin s -
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ chordVec γ γm) s * Real.cos s := by
      funext s; rw [det2_apply, unitTangent_apply_zero, unitTangent_apply_one]; rfl
    rw [heq]
    exact (hc0.mul Real.contDiff_sin).sub (hc1.mul Real.contDiff_cos)
  have hsum_cd : ContDiff ℝ ∞ (fun s ↦ (radiusSum ρ ρm s) ^ 3) := by
    rw [radiusSum_def]; exact (hOval.2.1.add hρm_cd).pow 3
  have hden_ne : (radiusSum ρ ρm u) ^ 3 * det2 (chordVec γ γm u) (unitTangent u) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (ne_of_gt (hOval.radiusSum_pos u)))
      (ne_of_gt (hOval.chord_det_pos u))
  let w2 : ℝ → ℝ := fun s ↦ ‖chordVec γ γm s‖ ^ 3 /
    ((radiusSum ρ ρm s) ^ 3 * det2 (chordVec γ γm s) (unitTangent s))
  have hw2_cd : ContDiffAt ℝ ∞ w2 u :=
    hnorm_cd.div (hsum_cd.mul hdet_cd).contDiffAt hden_ne
  have hw2_ne : w2 u ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr (hOval.chordVec_ne_zero u))) hden_ne
  have hJ_cd : ContDiff ℝ ∞ (radiusWronskian ρ ρm) := by
    rw [hJ_eq]; exact (hOval.2.1.mul hρm_cd).neg.smul hF'_cd
  have hcss_eq : ovalCSSSignedSpeed γ ρ = fun s ↦ w2 s • radiusWronskian ρ ρm s := by
    funext s; simp only [ovalCSSSignedSpeed_apply, w2, γm, ρm, smul_eq_mul]; ring
  have hiff_css : ContDiff.HasVanishingOrderAt (radiusWronskian ρ ρm) u m ↔
      ContDiff.HasVanishingOrderAt (ovalCSSSignedSpeed γ ρ) u m := by
    rw [hcss_eq]
    exact (ContDiff.HasVanishingOrderAt.smul_left hw2_cd hJ_cd.contDiffAt hw2_ne).symm
  exact ⟨hiff_J, hiff_J.trans hiff_css⟩

/-! ### 5. Main Oval Singularity Count Theorem and Blaschke–Süss Lower Bound -/

/-- **Global singularity count and parity theorem for smooth strictly convex ovals**: for any
smooth strictly convex oval $(\gamma, \rho)$ whose logarithmic curvature ratio $F$ and derivative
$F'$ have finite vanishing order at every zero:
1. Both quotient zero sets $\mathcal{Z}_{E_{1/2}}$ and $\mathcal{Z}_{\mathrm{CSS}}$ in
   $\mathbb{R} / \pi\mathbb{Z}$ are finite;
2. $\#\mathcal{Z}_{E_{1/2}} \le \#\mathcal{Z}_{\mathrm{CSS}}$;
3. $\mathcal{O}_{E_{1/2}} \le \mathcal{O}_{\mathrm{CSS}}$;
4. $\mathcal{O}_{E_{1/2}} \equiv \mathcal{O}_{\mathrm{CSS}} \equiv 1 \pmod{2}$;
5. $\mathcal{Z}_{E_{1/2}}$ and $\mathcal{Z}_{\mathrm{CSS}}$ are precisely the singular-parameter
   sets of the antipodal Wigner caustic and centre symmetry set, and the vanishing orders of $F$
   and $F'$ equal the vanishing orders of their respective signed speeds. -/
theorem oval_cusp_count {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ)
    (hOrdW : ∀ u, ovalLogRatio ρ u = 0 →
      ∃ m, ContDiff.HasVanishingOrderAt (ovalLogRatio ρ) u m)
    (hOrdC : ∀ u, deriv (ovalLogRatio ρ) u = 0 →
      ∃ m, ContDiff.HasVanishingOrderAt (deriv (ovalLogRatio ρ)) u m) :
    (ovalWignerZeroSet ρ).Finite ∧
    (ovalCSSZeroSet ρ).Finite ∧
    (ovalWignerZeroSet ρ).ncard ≤ (ovalCSSZeroSet ρ).ncard ∧
    ovalWignerTotalOrder ρ ≤ ovalCSSTotalOrder ρ ∧
    ovalWignerTotalOrder ρ % 2 = 1 ∧
    ovalCSSTotalOrder ρ % 2 = 1 ∧
    (∀ u : ℝ, (u : AddCircle Real.pi) ∈ ovalWignerZeroSet ρ ↔
      deriv (wignerCaustic γ (fun s ↦ γ (s + Real.pi))) u = 0) ∧
    (∀ u : ℝ, (u : AddCircle Real.pi) ∈ ovalCSSZeroSet ρ ↔
      deriv (cssCurve γ (fun s ↦ γ (s + Real.pi)) ρ (fun s ↦ ρ (s + Real.pi))) u = 0) ∧
    (∀ u m, ContDiff.HasVanishingOrderAt (ovalLogRatio ρ) u m ↔
      ContDiff.HasVanishingOrderAt (ovalWignerSignedSpeed ρ) u m) ∧
    (∀ u m, ContDiff.HasVanishingOrderAt (deriv (ovalLogRatio ρ)) u m ↔
      ContDiff.HasVanishingOrderAt (ovalCSSSignedSpeed γ ρ) u m) := by
  have hF_cd : ContDiff ℝ ∞ (ovalLogRatio ρ) := contDiff_ovalLogRatio hOval.2.1 hOval.2.2.2.2
  have hF_anti : Function.Antiperiodic (ovalLogRatio ρ) Real.pi :=
    ovalLogRatio_antiperiodic hOval.periodic_radius hOval.2.2.2.2
  have hF'_cd : ContDiff ℝ ∞ (deriv (ovalLogRatio ρ)) := hF_cd.deriv'
  have hF'_anti : Function.Antiperiodic (deriv (ovalLogRatio ρ)) Real.pi :=
    deriv_ovalLogRatio_antiperiodic hOval.2.1 hOval.periodic_radius hOval.2.2.2.2
  rcases antiperiodic_rolle_and_order_le hF_cd hF_anti hOrdW hOrdC with ⟨hcard, hord_le⟩
  exact ⟨ovalWignerZeroSet_finite hOval hOrdW, ovalCSSZeroSet_finite hOval hOrdC,
    hcard, hord_le,
    odd_sum_order_of_antiperiodic hF_cd hF_anti hOrdW,
    odd_sum_order_of_antiperiodic hF'_cd hF'_anti hOrdC,
    fun u ↦ (deriv_oval_wignerCaustic_eq_zero_iff hOval u).symm,
    fun u ↦ (deriv_oval_cssCurve_eq_zero_iff hOval u).symm,
    hasVanishingOrderAt_ovalLogRatio_iff_wignerSignedSpeed hOval,
    fun u m ↦ (hasVanishingOrderAt_deriv_ovalLogRatio_iff_cssSignedSpeed hOval u m).2⟩

/-- **Blaschke–Süss lower bound for oval caustic singularities**: under the hypotheses of
`oval_cusp_count`, both the Wigner caustic and the centre symmetry set have at least three
distinct singular antipodal classes in $\mathbb{R} / \pi\mathbb{Z}$:
$3 \le \#\mathcal{Z}_{E_{1/2}} \le \#\mathcal{Z}_{\mathrm{CSS}}$. -/
theorem oval_cusp_lower_bound {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ)
    (hOrdW : ∀ u, ovalLogRatio ρ u = 0 →
      ∃ m, ContDiff.HasVanishingOrderAt (ovalLogRatio ρ) u m)
    (hOrdC : ∀ u, deriv (ovalLogRatio ρ) u = 0 →
      ∃ m, ContDiff.HasVanishingOrderAt (deriv (ovalLogRatio ρ)) u m) :
    3 ≤ (ovalWignerZeroSet ρ).ncard ∧
      (ovalWignerZeroSet ρ).ncard ≤ (ovalCSSZeroSet ρ).ncard := by
  have hcount := oval_cusp_count hOval hOrdW hOrdC
  have hset : ovalWignerZeroSet ρ =
      {q : AddCircle Real.pi |
        ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u = ρ (u + Real.pi)} := by
    ext q
    simp only [mem_ovalWignerZeroSet_iff, mem_ofPred_eq, ovalLogRatio_eq_zero_iff hOval.2.2.2.2]
  have hd : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u := fun u ↦ by
    rw [← unitTangent_def u]; exact hOval.hasDerivAt u
  have hFin_antipodal :
      {q : AddCircle Real.pi |
        ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u = ρ (u + Real.pi)}.Finite := by
    rw [← hset]; exact hcount.1
  refine ⟨?_, hcount.2.2.1⟩
  rw [hset]
  exact ConvexGeometry.three_antipodal_pairs_of_oval hOval.2.2.1 hd hOval.2.1.continuous
    hFin_antipodal

/-! ### 6. Intended-Domain Witness and Exact Sharpness on the 3-Fold Oval -/

/-- `ConvexGeometry.trefoilOvalCurve` with curvature radius `ConvexGeometry.trefoilOvalRadius`
($\rho(u) = 2 + \cos(3u)$) is a smooth strictly convex oval. -/
theorem isSmoothStrictlyConvexOval_trefoil :
    IsSmoothStrictlyConvexOval
      ConvexGeometry.trefoilOvalCurve ConvexGeometry.trefoilOvalRadius := by
  rw [isSmoothStrictlyConvexOval_iff]
  refine ⟨?_, ?_, ConvexGeometry.trefoilOvalCurve_periodic, ?_,
    ConvexGeometry.trefoilOvalRadius_pos⟩
  · let e₀ : ℝ² := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e₁ : ℝ² := WithLp.toLp 2 ![(0 : ℝ), 1]
    have heq : ConvexGeometry.trefoilOvalCurve = fun u ↦
        (2 * Real.sin u + Real.sin (4 * u) / 8 + Real.sin (2 * u) / 4) • e₀ +
        (-(2 * Real.cos u) - Real.cos (4 * u) / 8 + Real.cos (2 * u) / 4) • e₁ := by
      funext u; ext i; fin_cases i <;> simp [e₀, e₁]
    rw [heq]
    have hc0 : ContDiff ℝ ∞
        (fun u ↦ 2 * Real.sin u + Real.sin (4 * u) / 8 + Real.sin (2 * u) / 4) :=
      ((contDiff_const.mul Real.contDiff_sin).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 8)).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 4)
    have hc1 : ContDiff ℝ ∞
        (fun u ↦ -(2 * Real.cos u) - Real.cos (4 * u) / 8 + Real.cos (2 * u) / 4) :=
      (((contDiff_const.mul Real.contDiff_cos).neg).sub
        ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 8)).add
        ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 4)
    exact (hc0.smul contDiff_const).add (hc1.smul contDiff_const)
  · have heq : ConvexGeometry.trefoilOvalRadius = fun u ↦ 2 + Real.cos (3 * u) :=
      funext ConvexGeometry.trefoilOvalRadius_def
    rw [heq]
    exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · intro u
    rw [unitTangent_def u]
    exact (ConvexGeometry.hasDerivAt_trefoilOvalCurve u).deriv

private lemma deriv_trefoilOvalRadius (u : ℝ) :
    deriv ConvexGeometry.trefoilOvalRadius u = -3 * Real.sin (3 * u) := by
  have heq : ConvexGeometry.trefoilOvalRadius = fun s ↦ 2 + Real.cos (3 * s) :=
    funext ConvexGeometry.trefoilOvalRadius_def
  rw [heq]
  have hc : HasDerivAt (fun s ↦ Real.cos (3 * s)) (-Real.sin (3 * u) * 3) u := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos (3 * u)).comp u ((hasDerivAt_id u).const_mul 3)
  have hd : HasDerivAt (fun s ↦ 2 + Real.cos (3 * s)) (-3 * Real.sin (3 * u)) u := by
    convert hc.const_add 2 using 1; ring
  exact hd.deriv

private lemma deriv_ovalLogRatio_trefoil (u : ℝ) :
    deriv (ovalLogRatio ConvexGeometry.trefoilOvalRadius) u =
      (-12 / (4 - Real.cos (3 * u) ^ 2)) * Real.sin (3 * u) := by
  have hOval := isSmoothStrictlyConvexOval_trefoil
  rw [deriv_ovalLogRatio_eq_neg_wronskian (hOval.2.1.differentiable (by simp)) hOval.2.2.2.2 u,
    radiusWronskian_apply]
  have hd_shift : deriv (fun s ↦ ConvexGeometry.trefoilOvalRadius (s + Real.pi)) u =
      deriv ConvexGeometry.trefoilOvalRadius (u + Real.pi) :=
    ((hOval.2.1.differentiable (by simp) (u + Real.pi)).hasDerivAt.comp_add_const u Real.pi).deriv
  rw [hd_shift, deriv_trefoilOvalRadius u, deriv_trefoilOvalRadius (u + Real.pi),
    ConvexGeometry.trefoilOvalRadius_def u, ConvexGeometry.trefoilOvalRadius_def (u + Real.pi),
    show 3 * (u + Real.pi) = (3 * u + Real.pi) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_pi, Real.sin_add_two_pi, Real.sin_add_pi]
  have h1 : 2 + Real.cos (3 * u) ≠ 0 := by linarith [Real.neg_one_le_cos (3 * u)]
  have h2 : 2 + -Real.cos (3 * u) ≠ 0 := by linarith [Real.cos_le_one (3 * u)]
  have h3 : 4 - Real.cos (3 * u) ^ 2 ≠ 0 := by
    nlinarith [Real.neg_one_le_cos (3 * u), Real.cos_le_one (3 * u)]
  field_simp [h1, h2, h3]; ring

/-- Non-vacuity and sharpness check on `ConvexGeometry.trefoilOvalCurve`: all hypotheses of
`oval_cusp_count` and `oval_cusp_lower_bound` hold jointly, every Wigner and CSS singularity is
simple, and `#Z_{E_{1/2}} = 3` attains the Blaschke–Süss lower bound. -/
theorem trefoil_oval_cusp_sharpness :
    IsSmoothStrictlyConvexOval ConvexGeometry.trefoilOvalCurve ConvexGeometry.trefoilOvalRadius ∧
    (ovalWignerZeroSet ConvexGeometry.trefoilOvalRadius).ncard = 3 ∧
    3 ≤ (ovalCSSZeroSet ConvexGeometry.trefoilOvalRadius).ncard ∧
    ovalWignerTotalOrder ConvexGeometry.trefoilOvalRadius % 2 = 1 ∧
    ovalCSSTotalOrder ConvexGeometry.trefoilOvalRadius % 2 = 1 := by
  have hOval := isSmoothStrictlyConvexOval_trefoil
  have hOrdW : ∀ u, ovalLogRatio ConvexGeometry.trefoilOvalRadius u = 0 →
      ∃ m, ContDiff.HasVanishingOrderAt (ovalLogRatio ConvexGeometry.trefoilOvalRadius) u m := by
    intro u hu
    refine ⟨1, (ContDiff.hasVanishingOrderAt_iff _ _ _).mpr ⟨fun k hk ↦ ?_, ?_⟩⟩
    · have hk0 : k = 0 := by omega
      subst hk0; simpa using hu
    · rw [iteratedDeriv_one, deriv_ovalLogRatio_trefoil u]
      have hρ_eq := (ovalLogRatio_eq_zero_iff hOval.2.2.2.2 u).mp hu
      rw [ConvexGeometry.trefoilOvalRadius_def, ConvexGeometry.trefoilOvalRadius_def,
        show 3 * (u + Real.pi) = (3 * u + Real.pi) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_pi] at hρ_eq
      have hcos : Real.cos (3 * u) = 0 := by linarith
      have hsin_ne : Real.sin (3 * u) ≠ 0 := fun hs0 ↦ by
        have hcs := Real.cos_sq_add_sin_sq (3 * u); rw [hcos, hs0] at hcs; norm_num at hcs
      rw [hcos]; exact mul_ne_zero (by norm_num) hsin_ne
  have hOrdC : ∀ u, deriv (ovalLogRatio ConvexGeometry.trefoilOvalRadius) u = 0 →
      ∃ m, ContDiff.HasVanishingOrderAt
        (deriv (ovalLogRatio ConvexGeometry.trefoilOvalRadius)) u m := by
    intro u hu
    refine ⟨1, ?_⟩
    have hfac : deriv (ovalLogRatio ConvexGeometry.trefoilOvalRadius) =
        fun s ↦ ((-12 / (4 - Real.cos (3 * s) ^ 2)) : ℝ) • Real.sin (3 * s) := by
      funext s; rw [deriv_ovalLogRatio_trefoil s, smul_eq_mul]
    have hden_ne : ∀ s, 4 - Real.cos (3 * s) ^ 2 ≠ 0 := fun s ↦ by
      nlinarith [Real.neg_one_le_cos (3 * s), Real.cos_le_one (3 * s)]
    have hw_cd : ContDiffAt ℝ ∞ (fun s ↦ -12 / (4 - Real.cos (3 * s) ^ 2)) u :=
      contDiffAt_const.div
        (contDiff_const.sub
          ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).pow 2)).contDiffAt
        (hden_ne u)
    have hw_ne : -12 / (4 - Real.cos (3 * u) ^ 2) ≠ 0 := div_ne_zero (by norm_num) (hden_ne u)
    have hsin_cd : ContDiffAt ℝ ∞ (fun s ↦ Real.sin (3 * s)) u :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt
    rw [deriv_ovalLogRatio_trefoil u] at hu
    have hsin0 : Real.sin (3 * u) = 0 := (mul_eq_zero.mp hu).resolve_left hw_ne
    have hcos_ne : Real.cos (3 * u) ≠ 0 := fun hc0 ↦ by
      have hcs := Real.cos_sq_add_sin_sq (3 * u); rw [hc0, hsin0] at hcs; norm_num at hcs
    have hsin_ord : ContDiff.HasVanishingOrderAt (fun s ↦ Real.sin (3 * s)) u 1 := by
      rw [ContDiff.hasVanishingOrderAt_iff]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · have hk0 : k = 0 := by omega
        subst hk0; simpa using hsin0
      · rw [iteratedDeriv_one]
        have hd : HasDerivAt (fun s ↦ Real.sin (3 * s)) (Real.cos (3 * u) * 3) u := by
          simpa [Function.comp_def, mul_one] using
            (Real.hasDerivAt_sin (3 * u)).comp u ((hasDerivAt_id u).const_mul 3)
        rw [hd.deriv]; exact mul_ne_zero hcos_ne (by norm_num)
    rw [hfac]
    exact (ContDiff.HasVanishingOrderAt.smul_left hw_cd hsin_cd hw_ne).mpr hsin_ord
  have hcount := oval_cusp_count hOval hOrdW hOrdC
  have hset : ovalWignerZeroSet ConvexGeometry.trefoilOvalRadius =
      {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧
        ConvexGeometry.trefoilOvalRadius u =
          ConvexGeometry.trefoilOvalRadius (u + Real.pi)} := by
    ext q
    simp only [mem_ovalWignerZeroSet_iff, mem_ofPred_eq, ovalLogRatio_eq_zero_iff hOval.2.2.2.2]
  have hncardW : (ovalWignerZeroSet ConvexGeometry.trefoilOvalRadius).ncard = 3 := by
    rw [hset]; exact ConvexGeometry.trefoilOvalRadius_antipodal_ncard_eq_three
  refine ⟨hOval, hncardW, ?_, hcount.2.2.2.2.1, hcount.2.2.2.2.2.1⟩
  linarith [hcount.2.2.1, hncardW]

end Papers.arxiv_2609_14653
