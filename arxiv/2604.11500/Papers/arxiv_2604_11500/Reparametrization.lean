module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio,
   "Reparametrizing the relativistic Kepler equation: a bridge to Levi-Civita-type models",
   arXiv:2604.11500, https://arxiv.org/abs/2604.11500. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11500.Basic
public import Papers.arxiv_2604_11500.IntegralReparam

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time Reparametrization Between Special-Relativistic and Modified Newtonian Dynamics

This module establishes the bidirectional time-reparametrization equivalence between solutions of
the conservative special-relativistic equation of motion at relativistic energy `h` and solutions
of the modified Newtonian equation of motion in `modifiedPotential m c V h` at modified energy `h`,
proved under standard Lean axioms.

## Main declarations

* `reparametrize_relativistic_to_modified_explicit`: constructs the integral time change `zeta`
  and its inverse `chi` transforming a relativistic solution on `[0, T]` with energy `h` into a
  modified Newtonian solution on `[0, S]` with modified energy `h`.
* `reparametrize_relativistic_to_modified`: existential form of the relativistic-to-modified
  time reparametrization.
* `reparametrize_modified_to_relativistic`: converse reparametrization sending a modified Newtonian
  solution in `omegaSublevel V Ω h` with modified energy `h` to a relativistic solution with
  energy `h`.
* `reparametrize_equivalence`: combined bidirectional equivalence on `omegaSublevel V Ω h`.
* `reparametrize_modified_sigma_to_repulsive_relativistic`: reparametrization of modified Newtonian
  solutions in `sigmaSublevel m c V Ω h` to repulsive special-relativistic solutions with potential
  `-V` and relativistic energy `-(h + 2 * m * c ^ 2)`.

## Source correspondence

Formalizes Theorem `teo-dareladuepunti` and the secondary-region correspondence in Remark
`rem-duezone` (with potential `-V` and relativistic energy `-(h + 2 * m * c ^ 2)`) of Section
`sec-2` of `arXiv:2604.11500`.
-/

@[expose] public section

namespace Papers.arxiv_2604_11500

private lemma relativisticVelocity_eq {n : ℕ} (m c : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    relativisticVelocity m c p = (c / √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2)) • p :=
  rfl

private lemma modifiedPotential_eq {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    modifiedPotential m c V h x = V x + (V x + h) ^ 2 / (2 * m * c ^ 2) :=
  rfl

private lemma hasDerivWithinAt_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {φ : ℝ → ℝ} {f' : E} {φ' : ℝ} {I J : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' I (φ s)) (hφ : HasDerivAt φ φ' s)
    (hMaps : Set.MapsTo φ J I) :
    HasDerivWithinAt (f ∘ φ) (φ' • f') J s :=
  hf.scomp s hφ.hasDerivWithinAt hMaps

private lemma hasDerivWithinAt_smul_comp_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℝ) {w : ℝ → E} {φ : ℝ → ℝ} {w' : E} {φ' : ℝ} {I J : Set ℝ} {s : ℝ}
    (hw : HasDerivWithinAt w w' I (φ s)) (hφ : HasDerivAt φ φ' s)
    (hMaps : Set.MapsTo φ J I) :
    HasDerivWithinAt (fun τ ↦ a • w (φ τ)) (a • (φ' • w')) J s := by
  have h := (hasDerivWithinAt_comp_real hw hφ hMaps).hasFDerivWithinAt.const_smul a
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine h.congr_fderiv ?_
  ext
  simp [smul_smul, mul_comm]

private lemma gradient_neg_of_differentiableAt {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : DifferentiableAt ℝ V x) :
    gradient (-V) x = -gradient V x := by
  have hg : HasGradientAt (-V) (-gradient V x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact hV.hasGradientAt.hasFDerivAt.neg
  exact hg.gradient

/-- Explicit integral time reparametrization of a conservative special-relativistic solution on
`[0, T]` with relativistic energy `h` to a modified Newtonian solution on `[0, S]` with modified
energy `h`, exposing the forward integral map `zeta` and its inverse `chi`. -/
theorem reparametrize_relativistic_to_modified_explicit {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c) (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) (hT : 0 < T)
    (hxSub : ∀ t ∈ Set.Icc 0 T, x t ∈ omegaSublevel V Ω h)
    (hxSol : IsRelativisticSolutionOn m c Ω V (Set.Icc 0 T) x)
    (hxEnergy : HasRelativisticEnergyOn m c V h (Set.Icc 0 T) x) :
    ∃ (S : ℝ) (zeta chi : ℝ → ℝ),
      0 < S ∧
      IsTimeChange T S chi ∧
      Set.MapsTo zeta (Set.Icc 0 T) (Set.Icc 0 S) ∧
      Set.LeftInvOn chi zeta (Set.Icc 0 T) ∧
      Set.RightInvOn chi zeta (Set.Icc 0 S) ∧
      (∀ t ∈ Set.Icc 0 T,
        zeta t = m * c ^ 2 * ∫ ξ in 0..t, (V (x ξ) + h + m * c ^ 2)⁻¹) ∧
      IsModifiedNewtonSolutionOn m c Ω V h (Set.Icc 0 S) (x ∘ chi) ∧
      HasModifiedEnergyOn m c V h h (Set.Icc 0 S) (x ∘ chi) := by
  rw [isRelativisticSolutionOn_iff] at hxSol
  rw [hasRelativisticEnergyOn_iff] at hxEnergy
  rcases hxSol with ⟨hxΩ, hxDiff, hvNorm, hpDiff, hpEq⟩
  let I : Set ℝ := Set.Icc 0 T
  let v : ℝ → EuclideanSpace ℝ (Fin n) := derivWithin x I
  let p : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ relativisticMomentum m c (v t)
  let g : ℝ → ℝ := fun t ↦ m * c ^ 2 * (V (x t) + h + m * c ^ 2)⁻¹
  have hxCont : ContinuousOn x I := fun t ht ↦ (hxDiff t ht).continuousWithinAt
  have hDenPos : ∀ t ∈ I, 0 < V (x t) + h + m * c ^ 2 := by
    intro t ht
    have hSub : 0 ≤ V (x t) + h := (mem_omegaSublevel.mp (hxSub t ht)).2
    have hmc2 : 0 < m * c ^ 2 := by positivity
    linarith
  have hgCont : ContinuousOn g I := by
    refine continuousOn_const.mul ?_
    refine ((hV.continuousOn.comp hxCont hxΩ).add continuousOn_const |>.add
      continuousOn_const).inv₀ fun t ht ↦ (hDenPos t ht).ne'
  have hgPos : ∀ t ∈ I, 0 < g t := by
    intro t ht
    exact mul_pos (by positivity) (inv_pos.mpr (hDenPos t ht))
  obtain ⟨S, zeta, chi, hSPos, hTimeChange, hMapsZeta, hLeftInv, hRightInv,
    hZetaInt, _, hChiDeriv, _⟩ := isTimeChange_of_integral_reparametrization hT hgCont hgPos
  let J : Set ℝ := Set.Icc 0 S
  have hMapsChi : Set.MapsTo chi J I := hTimeChange.2.2.2.1
  have hSqrtMomentum : ∀ t ∈ I,
      √(m ^ 2 * c ^ 2 + ‖p t‖ ^ 2) = (V (x t) + h + m * c ^ 2) / c := by
    intro t ht
    have hE := hxEnergy t ht
    rw [relativisticEnergy_eq_momentum V (x t) hm hc (hvNorm t ht)] at hE
    have hc0 : c ≠ 0 := hc.ne'
    have hmul : c * √(m ^ 2 * c ^ 2 + ‖p t‖ ^ 2) = V (x t) + h + m * c ^ 2 := by linarith
    calc
      √(m ^ 2 * c ^ 2 + ‖p t‖ ^ 2)
        = (c * √(m ^ 2 * c ^ 2 + ‖p t‖ ^ 2)) / c := by field_simp
      _ = (V (x t) + h + m * c ^ 2) / c := by rw [hmul]
  have hvEq : ∀ t ∈ I,
      v t = (c ^ 2 / (V (x t) + h + m * c ^ 2)) • p t := by
    intro t ht
    have hden0 : V (x t) + h + m * c ^ 2 ≠ 0 := (hDenPos t ht).ne'
    have hc0 : c ≠ 0 := hc.ne'
    calc
      v t = relativisticVelocity m c (p t) :=
        (relativisticVelocity_relativisticMomentum hm hc (hvNorm t ht)).symm
      _ = (c / √(m ^ 2 * c ^ 2 + ‖p t‖ ^ 2)) • p t := relativisticVelocity_eq m c (p t)
      _ = (c / ((V (x t) + h + m * c ^ 2) / c)) • p t := by rw [hSqrtMomentum t ht]
      _ = (c ^ 2 / (V (x t) + h + m * c ^ 2)) • p t := by
        congr 1
        field_simp
  have hgInv : ∀ t ∈ I, (g t)⁻¹ = (V (x t) + h + m * c ^ 2) / (m * c ^ 2) := by
    intro t ht
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hden0 : V (x t) + h + m * c ^ 2 ≠ 0 := (hDenPos t ht).ne'
    dsimp [g]
    field_simp
  have hzFirst : ∀ s ∈ J,
      HasDerivWithinAt (x ∘ chi) (m⁻¹ • p (chi s)) J s := by
    intro s hs
    have ht : chi s ∈ I := hMapsChi hs
    have hcomp := hasDerivWithinAt_comp_real (hxDiff (chi s) ht).hasDerivWithinAt
      (hChiDeriv s hs) hMapsChi
    have hsmul : (g (chi s))⁻¹ • v (chi s) = m⁻¹ • p (chi s) := by
      rw [hgInv (chi s) ht, hvEq (chi s) ht, smul_smul]
      congr 1
      have hm0 : m ≠ 0 := hm.ne'
      have hc0 : c ≠ 0 := hc.ne'
      have hden0 : V (x (chi s)) + h + m * c ^ 2 ≠ 0 := (hDenPos (chi s) ht).ne'
      field_simp
    rwa [hsmul] at hcomp
  have hzDeriv : ∀ s ∈ J, derivWithin (x ∘ chi) J s = m⁻¹ • p (chi s) :=
    fun s hs ↦ (hzFirst s hs).derivWithin (uniqueDiffOn_Icc hSPos s hs)
  have hzSecond : ∀ s ∈ J,
      HasDerivWithinAt (derivWithin (x ∘ chi) J)
        (m⁻¹ • ((g (chi s))⁻¹ • gradient V (x (chi s)))) J s := by
    intro s hs
    have ht : chi s ∈ I := hMapsChi hs
    have hp_at : HasDerivWithinAt p (gradient V (x (chi s))) I (chi s) := by
      have hd := (hpDiff (chi s) ht).hasDerivWithinAt
      rwa [hpEq (chi s) ht] at hd
    have haux := hasDerivWithinAt_smul_comp_real m⁻¹ hp_at (hChiDeriv s hs) hMapsChi
    exact haux.congr (fun τ hτ ↦ hzDeriv τ hτ) (hzDeriv s hs)
  refine ⟨S, zeta, chi, hSPos, hTimeChange, hMapsZeta, hLeftInv, hRightInv, ?_, ?_, ?_⟩
  · intro t ht
    rw [hZetaInt t ht]
    exact intervalIntegral.integral_const_mul (m * c ^ 2)
      (fun ξ ↦ (V (x ξ) + h + m * c ^ 2)⁻¹)
  · rw [isModifiedNewtonSolutionOn_iff]
    refine ⟨fun s hs ↦ hxΩ (chi s) (hMapsChi hs),
      fun s hs ↦ (hzFirst s hs).differentiableWithinAt,
      fun s hs ↦ (hzSecond s hs).differentiableWithinAt, fun s hs ↦ ?_⟩
    have ht : chi s ∈ I := hMapsChi hs
    have hV_diff : DifferentiableAt ℝ V (x (chi s)) :=
      (hV.contDiffAt (hΩ.mem_nhds (hxΩ (chi s) ht))).differentiableAt one_ne_zero
    have hxc : (x ∘ chi) s = x (chi s) := rfl
    rw [hxc, (hzSecond s hs).derivWithin (uniqueDiffOn_Icc hSPos s hs), hgInv (chi s) ht,
      smul_smul, smul_smul, gradient_modifiedPotential m c h hV_diff]
    congr 1
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring
  · rw [hasModifiedEnergyOn_iff]
    intro s hs
    have ht : chi s ∈ I := hMapsChi hs
    have hxc : (x ∘ chi) s = x (chi s) := rfl
    rw [hxc, hzDeriv s hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hsq :
        m ^ 2 * c ^ 2 + ‖p (chi s)‖ ^ 2 = ((V (x (chi s)) + h + m * c ^ 2) / c) ^ 2 := by
      have hs_eq := hSqrtMomentum (chi s) ht
      calc
        m ^ 2 * c ^ 2 + ‖p (chi s)‖ ^ 2
          = (√(m ^ 2 * c ^ 2 + ‖p (chi s)‖ ^ 2)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ = ((V (x (chi s)) + h + m * c ^ 2) / c) ^ 2 := by rw [hs_eq]
    have hp_norm_sq :
        ‖p (chi s)‖ ^ 2 = ((V (x (chi s)) + h + m * c ^ 2) / c) ^ 2 - m ^ 2 * c ^ 2 := by
      linarith
    rw [mul_pow, hp_norm_sq, modifiedPotential_eq]
    field_simp
    ring

/-- Existence of an integral time reparametrization transforming a conservative special-relativistic
solution on `[0, T]` with relativistic energy `h` into a modified Newtonian solution on `[0, S]`
with modified energy `h`. -/
theorem reparametrize_relativistic_to_modified {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c) (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) (hT : 0 < T)
    (hxSub : ∀ t ∈ Set.Icc 0 T, x t ∈ omegaSublevel V Ω h)
    (hxSol : IsRelativisticSolutionOn m c Ω V (Set.Icc 0 T) x)
    (hxEnergy : HasRelativisticEnergyOn m c V h (Set.Icc 0 T) x) :
    ∃ (S : ℝ) (chi : ℝ → ℝ),
      0 < S ∧
      IsTimeChange T S chi ∧
      IsModifiedNewtonSolutionOn m c Ω V h (Set.Icc 0 S) (x ∘ chi) ∧
      HasModifiedEnergyOn m c V h h (Set.Icc 0 S) (x ∘ chi) := by
  obtain ⟨S, _, chi, hSPos, hTimeChange, _, _, _, _, hzSol, hzEnergy⟩ :=
    reparametrize_relativistic_to_modified_explicit hm hc hΩ hV hT hxSub hxSol hxEnergy
  exact ⟨S, chi, hSPos, hTimeChange, hzSol, hzEnergy⟩

/-- Converse time reparametrization: every modified Newtonian solution `z` on `[0, S]` confined to
`omegaSublevel V Ω h` with modified energy `h` can be reparametrized onto `[0, T]` as a
special-relativistic solution `z ∘ eta` with relativistic energy `h`. -/
theorem reparametrize_modified_to_relativistic {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h S : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c) (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) (hS : 0 < S)
    (hzSub : ∀ s ∈ Set.Icc 0 S, z s ∈ omegaSublevel V Ω h)
    (hzSol : IsModifiedNewtonSolutionOn m c Ω V h (Set.Icc 0 S) z)
    (hzEnergy : HasModifiedEnergyOn m c V h h (Set.Icc 0 S) z) :
    ∃ (T : ℝ) (eta : ℝ → ℝ),
      0 < T ∧
      IsTimeChange S T eta ∧
      IsRelativisticSolutionOn m c Ω V (Set.Icc 0 T) (z ∘ eta) ∧
      HasRelativisticEnergyOn m c V h (Set.Icc 0 T) (z ∘ eta) := by
  rw [isModifiedNewtonSolutionOn_iff] at hzSol
  rw [hasModifiedEnergyOn_iff] at hzEnergy
  rcases hzSol with ⟨hzΩ, hzDiff, hz'Diff, hzEq⟩
  let J : Set ℝ := Set.Icc 0 S
  let w : ℝ → EuclideanSpace ℝ (Fin n) := derivWithin z J
  let f : ℝ → ℝ := fun s ↦ (V (z s) + h + m * c ^ 2) / (m * c ^ 2)
  have hzCont : ContinuousOn z J := fun s hs ↦ (hzDiff s hs).continuousWithinAt
  have hDenPos : ∀ s ∈ J, 0 < V (z s) + h + m * c ^ 2 := by
    intro s hs
    have hSub : 0 ≤ V (z s) + h := (mem_omegaSublevel.mp (hzSub s hs)).2
    have hmc2 : 0 < m * c ^ 2 := by positivity
    linarith
  have hfCont : ContinuousOn f J :=
    ((hV.continuousOn.comp hzCont hzΩ).add continuousOn_const |>.add
      continuousOn_const).div_const _
  have hfPos : ∀ s ∈ J, 0 < f s := by
    intro s hs
    exact div_pos (hDenPos s hs) (by positivity)
  obtain ⟨T, _, eta, hTPos, hTimeChange, _, _, _, _, _, hEtaDeriv, _⟩ :=
    isTimeChange_of_integral_reparametrization hS hfCont hfPos
  let I : Set ℝ := Set.Icc 0 T
  have hMapsEta : Set.MapsTo eta I J := hTimeChange.2.2.2.1
  let q : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ m • w s
  have hSqrtQ : ∀ s ∈ J,
      √(m ^ 2 * c ^ 2 + ‖q s‖ ^ 2) = (V (z s) + h + m * c ^ 2) / c := by
    intro s hs
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hE := hzEnergy s hs
    have hkin : (1 / 2 : ℝ) * m * ‖w s‖ ^ 2 = modifiedPotential m c V h (z s) + h := by linarith
    have hnorm_sq : ‖q s‖ ^ 2 = 2 * m * (modifiedPotential m c V h (z s) + h) := by
      calc
        ‖q s‖ ^ 2 = (m * ‖w s‖) ^ 2 := by
          dsimp [q]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
        _ = 2 * m * ((1 / 2 : ℝ) * m * ‖w s‖ ^ 2) := by ring
        _ = 2 * m * (modifiedPotential m c V h (z s) + h) := by rw [hkin]
    rw [hnorm_sq, modifiedPotential_add_eq]
    have hrad :
        m ^ 2 * c ^ 2 + 2 * m * ((V (z s) + h) * (1 + (V (z s) + h) / (2 * m * c ^ 2))) =
          ((V (z s) + h + m * c ^ 2) / c) ^ 2 := by
      field_simp
      ring
    rw [hrad]
    exact Real.sqrt_sq (div_nonneg (hDenPos s hs).le hc.le)
  have hxFirst : ∀ t ∈ I,
      HasDerivWithinAt (z ∘ eta) ((f (eta t))⁻¹ • w (eta t)) I t :=
    fun t ht ↦ hasDerivWithinAt_comp_real (hzDiff (eta t) (hMapsEta ht)).hasDerivWithinAt
      (hEtaDeriv t ht) hMapsEta
  have hxDeriv : ∀ t ∈ I,
      derivWithin (z ∘ eta) I t = (f (eta t))⁻¹ • w (eta t) :=
    fun t ht ↦ (hxFirst t ht).derivWithin (uniqueDiffOn_Icc hTPos t ht)
  have hxVel : ∀ t ∈ I,
      derivWithin (z ∘ eta) I t = relativisticVelocity m c (q (eta t)) := by
    intro t ht
    have hs : eta t ∈ J := hMapsEta ht
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hden0 : V (z (eta t)) + h + m * c ^ 2 ≠ 0 := (hDenPos (eta t) hs).ne'
    rw [hxDeriv t ht, relativisticVelocity_eq, hSqrtQ (eta t) hs]
    dsimp [f, q]
    rw [smul_smul]
    congr 1
    field_simp
  have hxNorm : ∀ t ∈ I, ‖derivWithin (z ∘ eta) I t‖ < c := by
    intro t ht
    rw [hxVel t ht]
    exact norm_relativisticVelocity_lt hm hc (q (eta t))
  have hxMom : ∀ t ∈ I,
      relativisticMomentum m c (derivWithin (z ∘ eta) I t) = m • w (eta t) := by
    intro t ht
    rw [hxVel t ht]
    exact relativisticMomentum_relativisticVelocity hm hc (q (eta t))
  have hxMomDeriv : ∀ t ∈ I,
      HasDerivWithinAt (fun τ ↦ relativisticMomentum m c (derivWithin (z ∘ eta) I τ))
        (m • ((f (eta t))⁻¹ • derivWithin w J (eta t))) I t := by
    intro t ht
    have hs : eta t ∈ J := hMapsEta ht
    have haux := hasDerivWithinAt_smul_comp_real m (hz'Diff (eta t) hs).hasDerivWithinAt
      (hEtaDeriv t ht) hMapsEta
    exact haux.congr (fun τ hτ ↦ hxMom τ hτ) (hxMom t ht)
  refine ⟨T, eta, hTPos, hTimeChange, ?_, ?_⟩
  · rw [isRelativisticSolutionOn_iff]
    refine ⟨fun t ht ↦ hzΩ (eta t) (hMapsEta ht),
      fun t ht ↦ (hxFirst t ht).differentiableWithinAt,
      hxNorm,
      fun t ht ↦ (hxMomDeriv t ht).differentiableWithinAt,
      fun t ht ↦ ?_⟩
    have hs : eta t ∈ J := hMapsEta ht
    have hV_diff : DifferentiableAt ℝ V (z (eta t)) :=
      (hV.contDiffAt (hΩ.mem_nhds (hzΩ (eta t) hs))).differentiableAt one_ne_zero
    have hze : (z ∘ eta) t = z (eta t) := rfl
    rw [hze, (hxMomDeriv t ht).derivWithin (uniqueDiffOn_Icc hTPos t ht), smul_comm,
      hzEq (eta t) hs, gradient_modifiedPotential m c h hV_diff, smul_smul]
    have hf0 : f (eta t) ≠ 0 := (hfPos (eta t) hs).ne'
    have hf_eq : 1 + (V (z (eta t)) + h) / (m * c ^ 2) = f (eta t) := by
      have hm0 : m ≠ 0 := hm.ne'
      have hc0 : c ≠ 0 := hc.ne'
      dsimp [f]
      field_simp
      ring
    rw [hf_eq, inv_mul_cancel₀ hf0, one_smul]
  · rw [hasRelativisticEnergyOn_iff]
    intro t ht
    have hs : eta t ∈ J := hMapsEta ht
    rw [relativisticEnergy_eq_momentum V ((z ∘ eta) t) hm hc (hxNorm t ht), hxMom t ht]
    change c * √(m ^ 2 * c ^ 2 + ‖q (eta t)‖ ^ 2) - m * c ^ 2 - V (z (eta t)) = h
    rw [hSqrtQ (eta t) hs]
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring

/-- Bidirectional equivalence between solutions of the special-relativistic equation of motion in
`omegaSublevel V Ω h` with relativistic energy `h` and solutions of the modified Newtonian equation
in `omegaSublevel V Ω h` with modified energy `h`. -/
theorem reparametrize_equivalence {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ 1 V Ω) :
    (∀ {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}, 0 < T →
      (∀ t ∈ Set.Icc 0 T, x t ∈ omegaSublevel V Ω h) →
      IsRelativisticSolutionOn m c Ω V (Set.Icc 0 T) x →
      HasRelativisticEnergyOn m c V h (Set.Icc 0 T) x →
      ∃ (S : ℝ) (chi : ℝ → ℝ),
        0 < S ∧ IsTimeChange T S chi ∧
        IsModifiedNewtonSolutionOn m c Ω V h (Set.Icc 0 S) (x ∘ chi) ∧
        HasModifiedEnergyOn m c V h h (Set.Icc 0 S) (x ∘ chi)) ∧
    (∀ {S : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin n)}, 0 < S →
      (∀ s ∈ Set.Icc 0 S, z s ∈ omegaSublevel V Ω h) →
      IsModifiedNewtonSolutionOn m c Ω V h (Set.Icc 0 S) z →
      HasModifiedEnergyOn m c V h h (Set.Icc 0 S) z →
      ∃ (T : ℝ) (eta : ℝ → ℝ),
        0 < T ∧ IsTimeChange S T eta ∧
        IsRelativisticSolutionOn m c Ω V (Set.Icc 0 T) (z ∘ eta) ∧
        HasRelativisticEnergyOn m c V h (Set.Icc 0 T) (z ∘ eta)) :=
  ⟨fun hT hxSub hxSol hxEnergy ↦
      reparametrize_relativistic_to_modified hm hc hΩ hV hT hxSub hxSol hxEnergy,
   fun hS hzSub hzSol hzEnergy ↦
      reparametrize_modified_to_relativistic hm hc hΩ hV hS hzSub hzSol hzEnergy⟩

/-- Reparametrization of modified Newtonian solutions confined to the secondary sublevel
`sigmaSublevel m c V Ω h` with modified energy `h`: after time reparametrization, `z ∘ eta` solves
the repulsive special-relativistic equation with potential `-V` and relativistic energy
`-(h + 2 * m * c ^ 2)`. -/
theorem reparametrize_modified_sigma_to_repulsive_relativistic {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h S : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c) (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) (hS : 0 < S)
    (hzSub : ∀ s ∈ Set.Icc 0 S, z s ∈ sigmaSublevel m c V Ω h)
    (hzSol : IsModifiedNewtonSolutionOn m c Ω V h (Set.Icc 0 S) z)
    (hzEnergy : HasModifiedEnergyOn m c V h h (Set.Icc 0 S) z) :
    ∃ (T : ℝ) (eta : ℝ → ℝ),
      0 < T ∧
      IsTimeChange S T eta ∧
      IsRelativisticSolutionOn m c Ω (-V) (Set.Icc 0 T) (z ∘ eta) ∧
      HasRelativisticEnergyOn m c (-V) (-(h + 2 * m * c ^ 2)) (Set.Icc 0 T) (z ∘ eta) := by
  let V' : EuclideanSpace ℝ (Fin n) → ℝ := -V
  let h' : ℝ := -(h + 2 * m * c ^ 2)
  have hV' : ContDiffOn ℝ 1 V' Ω := hV.neg
  have hzSub' : ∀ s ∈ Set.Icc 0 S, z s ∈ omegaSublevel V' Ω h' := by
    intro s hs
    obtain ⟨hzΩ, hSigma⟩ := mem_sigmaSublevel.mp (hzSub s hs)
    refine mem_omegaSublevel.mpr ⟨hzΩ, ?_⟩
    dsimp [V', h']
    linarith
  have hzSol' : IsModifiedNewtonSolutionOn m c Ω V' h' (Set.Icc 0 S) z := by
    rw [isModifiedNewtonSolutionOn_iff] at hzSol ⊢
    rcases hzSol with ⟨hzΩ, hzDiff, hz'Diff, hzEq⟩
    refine ⟨hzΩ, hzDiff, hz'Diff, fun s hs ↦ ?_⟩
    have hV_diff : DifferentiableAt ℝ V (z s) :=
      (hV.contDiffAt (hΩ.mem_nhds (hzΩ s hs))).differentiableAt one_ne_zero
    rw [hzEq s hs, gradient_modifiedPotential m c h hV_diff,
      gradient_modifiedPotential m c h' hV_diff.neg]
    dsimp [V', h']
    rw [gradient_neg_of_differentiableAt hV_diff, smul_neg, ← neg_smul]
    congr 1
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hzEnergy' : HasModifiedEnergyOn m c V' h' h' (Set.Icc 0 S) z := by
    rw [hasModifiedEnergyOn_iff] at hzEnergy ⊢
    intro s hs
    have hE := hzEnergy s hs
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hpot :
        modifiedPotential m c V' h' (z s) =
          modifiedPotential m c V h (z s) + (2 * h + 2 * m * c ^ 2) := by
      rw [modifiedPotential_eq, modifiedPotential_eq]
      dsimp [V', h']
      field_simp
      ring
    rw [hpot]
    linarith
  exact reparametrize_modified_to_relativistic hm hc hΩ hV' hS hzSub' hzSol' hzEnergy'

end Papers.arxiv_2604_11500
