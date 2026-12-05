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
public import Papers.arxiv_2604_11500.Reparametrization
public import Papers.arxiv_2604_11500.Kepler

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Explicit Orbit Witnesses and Counterexamples for Relativistic Kepler Reparametrization

This module provides concrete orbit witnesses and counterexamples complementing the
time-reparametrization theory of Boscaggin and Dambrosio (`arXiv:2604.11500`), proved in Lean with
standard axioms.

## Main declarations

* `witnessKeplerOrbit`, `witnessCentralOrbit`, `kepler_circular_orbit_witness`: explicit planar
  circular orbit witness demonstrating the correspondence between a bound special-relativistic
  Kepler solution, its linear time reparametrization, and a central power-law solution with
  exponent `4`.
* `counterexampleLatitudeCurve`, `counterexample_energy_conservation_not_implies_ode`: explicit
  constant-speed circular curve on a non-equatorial latitude in `ℝ³ \ {0}` that conserves
  modified Newtonian energy while failing the modified Newtonian equation of motion.
* `counterexampleSigmaCurve`, `counterexample_remark_sigma_branch`: explicit modified Newtonian
  trajectory confined to `sigmaSublevel` with modified energy `h = -3` that admits no time
  reparametrization to a solution of the direct special-relativistic equation with potential `V`
  and relativistic energy `h + 2 * m * c ^ 2`.

## Source correspondence

Complements the main time-reparametrization theorem, the Kepler specialization, and the
secondary-region discussion in Section `sec-2` of `arXiv:2604.11500`.
-/

@[expose] public section

open Set

open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_11500

/-! ### Local Unfolding and Euclidean Curve Helpers -/

private lemma relativisticMomentum_def {n : ℕ} (m c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    relativisticMomentum m c v = (m / √(1 - ‖v‖ ^ 2 / c ^ 2)) • v :=
  rfl

private lemma relativisticEnergy_def {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    relativisticEnergy m c V x v =
      m * c ^ 2 * (1 / √(1 - ‖v‖ ^ 2 / c ^ 2) - 1) - V x :=
  rfl

private lemma modifiedPotential_def {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    modifiedPotential m c V h x = V x + (V x + h) ^ 2 / (2 * m * c ^ 2) :=
  rfl

private lemma keplerPotential_def (alpha : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    keplerPotential alpha x = alpha / ‖x‖ :=
  rfl

private lemma isTimeChange_def (T S : ℝ) (chi : ℝ → ℝ) :
    IsTimeChange T S chi ↔
      0 < T ∧ 0 < S ∧ StrictMonoOn chi (Set.Icc 0 S) ∧
        Set.MapsTo chi (Set.Icc 0 S) (Set.Icc 0 T) ∧
        Set.SurjOn chi (Set.Icc 0 S) (Set.Icc 0 T) ∧
        chi 0 = 0 ∧ chi S = T ∧
        ∀ s ∈ Set.Icc 0 S,
          DifferentiableWithinAt ℝ chi (Set.Icc 0 S) s ∧ 0 < derivWithin chi (Set.Icc 0 S) s :=
  Iff.rfl

private lemma norm_sq_piLp_fin3 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

private lemma norm_piLp_fin3_of_sq_eq {a b c r : ℝ} (hr : 0 ≤ r)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = r ^ 2) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = r := by
  have hsq : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_piLp_fin3, h]
  nlinarith [norm_nonneg (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))]

private lemma piLp_fin3_ne_zero_of_norm_one {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)

private lemma hasDerivAt_mul_cos (a b t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ a * Real.cos (b * τ)) (-(a * b) * Real.sin (b * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ b * τ) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  exact (((Real.hasDerivAt_cos (b * t)).comp t hlin).const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_mul_sin (a b t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ a * Real.sin (b * τ)) (a * b * Real.cos (b * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ b * τ) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  exact (((Real.hasDerivAt_sin (b * t)).comp t hlin).const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul (b t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cos (b * τ)) (-b * Real.sin (b * t)) t := by
  simpa using hasDerivAt_mul_cos 1 b t

private lemma hasDerivAt_sin_mul (b t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.sin (b * τ)) (b * Real.cos (b * t)) t := by
  simpa using hasDerivAt_mul_sin 1 b t

private lemma hasDerivAt_piLp_fin3 {f₁ f₂ f₃ : ℝ → ℝ} {f₁' f₂' f₃' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) (h₃ : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun τ ↦ (!₂[f₁ τ, f₂ τ, f₃ τ] : EuclideanSpace ℝ (Fin 3)))
      !₂[f₁', f₂', f₃'] t := by
  have hd :
      HasDerivAt
        (fun τ ↦ f₁ τ • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
          f₂ τ • !₂[0, 1, 0] + f₃ τ • !₂[0, 0, 1])
        (f₁' • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
          f₂' • !₂[0, 1, 0] + f₃' • !₂[0, 0, 1]) t :=
    ((h₁.smul_const _).add (h₂.smul_const _)).add (h₃.smul_const _)
  have hfun :
      (fun τ ↦ f₁ τ • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        f₂ τ • !₂[0, 1, 0] + f₃ τ • !₂[0, 0, 1]) =
        (fun τ ↦ (!₂[f₁ τ, f₂ τ, f₃ τ] : EuclideanSpace ℝ (Fin 3))) := by
    ext τ i
    fin_cases i <;> simp
  have hval :
      f₁' • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        f₂' • !₂[0, 1, 0] + f₃' • !₂[0, 0, 1] = !₂[f₁', f₂', f₃'] := by
    ext i
    fin_cases i <;> simp
  rwa [hfun, hval] at hd

private lemma derivWithin_Icc_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f f' : ℝ → E} (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) :
    (∀ t ∈ Set.Icc a b, DifferentiableWithinAt ℝ f (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Icc a b, derivWithin f (Set.Icc a b) t = f' t) :=
  ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt,
   fun t ht ↦ (hf t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)⟩

private lemma secondDerivWithin_Icc_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivAt f' (f'' t) t) :
    (∀ t ∈ Set.Icc a b, DifferentiableWithinAt ℝ (derivWithin f (Set.Icc a b)) (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Icc a b, derivWithin (derivWithin f (Set.Icc a b)) (Set.Icc a b) t = f'' t) := by
  have h1 := (derivWithin_Icc_of_hasDerivAt hab hf).2
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (derivWithin f (Set.Icc a b)) (f'' t) (Set.Icc a b) t :=
    fun t ht ↦ (hf' t ht).hasDerivWithinAt.congr (fun τ hτ ↦ h1 τ hτ) (h1 t ht)
  exact ⟨fun t ht ↦ (hd t ht).differentiableWithinAt,
    fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩

private lemma hasGradientAt_coord0 (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) !₂[1, 0, 0] x := by
  have hinner :
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), y⟫) =
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) := by
    ext y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp
  rw [← hinner, hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).hasFDerivAt

/-! ### Circular Relativistic Kepler Orbit Witness -/

/-- Planar circular orbit witness of unit radius and angular frequency `3 / 5` for the
special-relativistic Kepler problem. -/
noncomputable def witnessKeplerOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos ((3 / 5 : ℝ) * t), Real.sin ((3 / 5 : ℝ) * t), 0]

/-- Reparametrized planar circular orbit witness of unit radius and angular frequency `3 / 4` for
the modified Newtonian central power-law problem. -/
noncomputable def witnessCentralOrbit (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos ((3 / 4 : ℝ) * s), Real.sin ((3 / 4 : ℝ) * s), 0]

private lemma norm_witnessKeplerOrbit (t : ℝ) : ‖witnessKeplerOrbit t‖ = 1 := by
  refine norm_piLp_fin3_of_sq_eq zero_le_one ?_
  have hcs := Real.cos_sq_add_sin_sq ((3 / 5 : ℝ) * t)
  linarith

private lemma norm_witnessCentralOrbit (s : ℝ) : ‖witnessCentralOrbit s‖ = 1 := by
  refine norm_piLp_fin3_of_sq_eq zero_le_one ?_
  have hcs := Real.cos_sq_add_sin_sq ((3 / 4 : ℝ) * s)
  linarith

private lemma hasDerivAt_witnessKeplerOrbit (t : ℝ) :
    HasDerivAt witnessKeplerOrbit
      !₂[-(3 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * t),
         (3 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * t), 0] t :=
  hasDerivAt_piLp_fin3 (hasDerivAt_cos_mul (3 / 5) t)
    (hasDerivAt_sin_mul (3 / 5) t) (hasDerivAt_const t 0)

private lemma hasDerivAt_witnessCentralOrbit (s : ℝ) :
    HasDerivAt witnessCentralOrbit
      !₂[-(3 / 4 : ℝ) * Real.sin ((3 / 4 : ℝ) * s),
         (3 / 4 : ℝ) * Real.cos ((3 / 4 : ℝ) * s), 0] s :=
  hasDerivAt_piLp_fin3 (hasDerivAt_cos_mul (3 / 4) s)
    (hasDerivAt_sin_mul (3 / 4) s) (hasDerivAt_const s 0)

/-- Joint witness theorem on `[0, 5]` and `[0, 4]` for `G = 9 / 20`, `M = 1`, `m = 1`, `c = 1`,
and `h = -1 / 5` showing that `witnessKeplerOrbit` is a bound special-relativistic Kepler solution
whose linear time reparametrization `witnessCentralOrbit` solves the corresponding `ℓ = 4` central
power-law equation with modified energy `-1 / 5`. -/
theorem kepler_circular_orbit_witness :
    (∀ t ∈ Set.Icc (0 : ℝ) 5,
      witnessKeplerOrbit t ∈ omegaSublevel (keplerPotential (9 / 20)) puncturedSpace3 (-1 / 5)) ∧
    IsRelativisticKeplerSolutionOn 1 1 (9 / 20) (Set.Icc 0 5) witnessKeplerOrbit ∧
    HasRelativisticEnergyOn 1 1 (keplerPotential (9 / 20)) (-1 / 5) (Set.Icc 0 5)
      witnessKeplerOrbit ∧
    IsTimeChange 5 4 (fun s ↦ (5 / 4 : ℝ) * s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 4,
      (witnessKeplerOrbit ∘ fun s ↦ (5 / 4 : ℝ) * s) s = witnessCentralOrbit s) ∧
    IsCentralPowerSolutionOn 1 (9 / 25) (81 / 400) 4 (Set.Icc 0 4) witnessCentralOrbit ∧
    HasModifiedEnergyOn 1 1 (keplerPotential (9 / 20)) (-1 / 5) (-1 / 5) (Set.Icc 0 4)
      witnessCentralOrbit := by
  have hT5 : (0 : ℝ) < 5 := by norm_num
  have hS4 : (0 : ℝ) < 4 := by norm_num
  obtain ⟨hxDiff, hxDeriv⟩ :=
    derivWithin_Icc_of_hasDerivAt hT5 fun t _ ↦ hasDerivAt_witnessKeplerOrbit t
  have hxVelNorm : ∀ t ∈ Set.Icc (0 : ℝ) 5,
      ‖derivWithin witnessKeplerOrbit (Set.Icc 0 5) t‖ = 3 / 5 := by
    intro t ht
    rw [hxDeriv t ht]
    refine norm_piLp_fin3_of_sq_eq (by norm_num) ?_
    have hcs := Real.cos_sq_add_sin_sq ((3 / 5 : ℝ) * t)
    calc
      (-(3 / 5 : ℝ) * Real.sin ((3 / 5 : ℝ) * t)) ^ 2 +
          ((3 / 5 : ℝ) * Real.cos ((3 / 5 : ℝ) * t)) ^ 2 + 0 ^ 2
        = (9 / 25 : ℝ) * (Real.cos ((3 / 5 : ℝ) * t) ^ 2 + Real.sin ((3 / 5 : ℝ) * t) ^ 2) := by
          ring
      _ = (3 / 5 : ℝ) ^ 2 := by rw [hcs]; norm_num
  let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    !₂[-(3 / 4 : ℝ) * Real.sin ((3 / 5 : ℝ) * t),
       (3 / 4 : ℝ) * Real.cos ((3 / 5 : ℝ) * t), 0]
  have hpEq : ∀ t ∈ Set.Icc (0 : ℝ) 5,
      relativisticMomentum 1 1 (derivWithin witnessKeplerOrbit (Set.Icc 0 5) t) = p t := by
    intro t ht
    rw [relativisticMomentum_def, hxVelNorm t ht, hxDeriv t ht]
    have hgamma : (1 : ℝ) / √(1 - (3 / 5 : ℝ) ^ 2 / 1 ^ 2) = 5 / 4 := by
      have hsq : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 / 1 ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hgamma]
    ext i
    fin_cases i <;> simp [p] <;> ring
  have hpHasDeriv : ∀ t : ℝ,
      HasDerivAt p
        !₂[-(9 / 20 : ℝ) * Real.cos ((3 / 5 : ℝ) * t),
           -(9 / 20 : ℝ) * Real.sin ((3 / 5 : ℝ) * t), 0] t := by
    intro t
    have h0 : HasDerivAt (fun τ ↦ -(3 / 4 : ℝ) * Real.sin ((3 / 5 : ℝ) * τ))
        (-(9 / 20 : ℝ) * Real.cos ((3 / 5 : ℝ) * t)) t := by
      simpa [show (-(3 / 4 : ℝ)) * (3 / 5) = -(9 / 20) by norm_num] using
        hasDerivAt_mul_sin (-(3 / 4 : ℝ)) (3 / 5) t
    have h1 : HasDerivAt (fun τ ↦ (3 / 4 : ℝ) * Real.cos ((3 / 5 : ℝ) * τ))
        (-(9 / 20 : ℝ) * Real.sin ((3 / 5 : ℝ) * t)) t := by
      simpa [show -((3 / 4 : ℝ) * (3 / 5)) = -(9 / 20) by norm_num] using
        hasDerivAt_mul_cos (3 / 4 : ℝ) (3 / 5) t
    exact hasDerivAt_piLp_fin3 h0 h1 (hasDerivAt_const t 0)
  have hpWithin : ∀ t ∈ Set.Icc (0 : ℝ) 5,
      HasDerivWithinAt (fun τ ↦ relativisticMomentum 1 1 (derivWithin witnessKeplerOrbit
        (Set.Icc 0 5) τ))
        !₂[-(9 / 20 : ℝ) * Real.cos ((3 / 5 : ℝ) * t),
           -(9 / 20 : ℝ) * Real.sin ((3 / 5 : ℝ) * t), 0] (Set.Icc 0 5) t :=
    fun t ht ↦ (hpHasDeriv t).hasDerivWithinAt.congr (fun τ hτ ↦ hpEq τ hτ) (hpEq t ht)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    rw [mem_omegaSublevel, mem_puncturedSpace3, keplerPotential_def, norm_witnessKeplerOrbit]
    exact ⟨piLp_fin3_ne_zero_of_norm_one (norm_witnessKeplerOrbit t), by norm_num⟩
  · rw [isRelativisticKeplerSolutionOn_iff]
    refine ⟨fun t _ ↦ piLp_fin3_ne_zero_of_norm_one (norm_witnessKeplerOrbit t),
      hxDiff, fun t ht ↦ by rw [hxVelNorm t ht]; norm_num,
      fun t ht ↦ (hpWithin t ht).differentiableWithinAt, fun t ht ↦ ?_⟩
    rw [(hpWithin t ht).derivWithin (uniqueDiffOn_Icc hT5 t ht), norm_witnessKeplerOrbit]
    ext i
    fin_cases i <;> simp [witnessKeplerOrbit]
  · rw [hasRelativisticEnergyOn_iff]
    intro t ht
    rw [relativisticEnergy_def, keplerPotential_def, hxVelNorm t ht, norm_witnessKeplerOrbit]
    have hsq : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 / 1 ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [isTimeChange_def]
    refine ⟨hT5, hS4, (strictMono_mul_left_of_pos (by norm_num)).strictMonoOn _,
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      fun t ht ↦ ⟨(4 / 5 : ℝ) * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩,
      by norm_num, by norm_num, fun s hs ↦ ?_⟩
    have hd : HasDerivAt (fun τ : ℝ ↦ (5 / 4 : ℝ) * τ) (5 / 4) s := by
      simpa using (hasDerivAt_id s).const_mul (5 / 4 : ℝ)
    refine ⟨hd.differentiableAt.differentiableWithinAt, ?_⟩
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hS4 s hs)]
    norm_num
  · intro s _
    simp only [Function.comp_apply, witnessKeplerOrbit, witnessCentralOrbit,
      show (3 / 5 : ℝ) * ((5 / 4 : ℝ) * s) = (3 / 4 : ℝ) * s by ring]
  · obtain ⟨hzDiff, _⟩ :=
      derivWithin_Icc_of_hasDerivAt hS4 fun s _ ↦ hasDerivAt_witnessCentralOrbit s
    have hz'HasDeriv : ∀ s : ℝ,
        HasDerivAt
          (fun τ ↦ (!₂[-(3 / 4 : ℝ) * Real.sin ((3 / 4 : ℝ) * τ),
                       (3 / 4 : ℝ) * Real.cos ((3 / 4 : ℝ) * τ), 0] :
            EuclideanSpace ℝ (Fin 3)))
          !₂[-(9 / 16 : ℝ) * Real.cos ((3 / 4 : ℝ) * s),
             -(9 / 16 : ℝ) * Real.sin ((3 / 4 : ℝ) * s), 0] s := by
      intro s
      have h0 : HasDerivAt (fun τ ↦ -(3 / 4 : ℝ) * Real.sin ((3 / 4 : ℝ) * τ))
          (-(9 / 16 : ℝ) * Real.cos ((3 / 4 : ℝ) * s)) s := by
        simpa [show (-(3 / 4 : ℝ)) * (3 / 4) = -(9 / 16) by norm_num] using
          hasDerivAt_mul_sin (-(3 / 4 : ℝ)) (3 / 4) s
      have h1 : HasDerivAt (fun τ ↦ (3 / 4 : ℝ) * Real.cos ((3 / 4 : ℝ) * τ))
          (-(9 / 16 : ℝ) * Real.sin ((3 / 4 : ℝ) * s)) s := by
        simpa [show -((3 / 4 : ℝ) * (3 / 4)) = -(9 / 16) by norm_num] using
          hasDerivAt_mul_cos (3 / 4 : ℝ) (3 / 4) s
      exact hasDerivAt_piLp_fin3 h0 h1 (hasDerivAt_const s 0)
    obtain ⟨hz'Diff, hz''Deriv⟩ := secondDerivWithin_Icc_of_hasDerivAt hS4
      (fun s _ ↦ hasDerivAt_witnessCentralOrbit s) (fun s _ ↦ hz'HasDeriv s)
    rw [isCentralPowerSolutionOn_iff]
    refine ⟨fun s _ ↦ piLp_fin3_ne_zero_of_norm_one (norm_witnessCentralOrbit s),
      hzDiff, hz'Diff, fun s hs ↦ ?_⟩
    rw [hz''Deriv s hs, norm_witnessCentralOrbit]
    ext i
    fin_cases i <;> simp [witnessCentralOrbit] <;> ring
  · obtain ⟨_, hzDeriv⟩ :=
      derivWithin_Icc_of_hasDerivAt hS4 fun s _ ↦ hasDerivAt_witnessCentralOrbit s
    rw [hasModifiedEnergyOn_iff]
    intro s hs
    have hvSq : ‖derivWithin witnessCentralOrbit (Set.Icc 0 4) s‖ ^ 2 = 9 / 16 := by
      rw [hzDeriv s hs, norm_sq_piLp_fin3]
      have hcs := Real.cos_sq_add_sin_sq ((3 / 4 : ℝ) * s)
      calc
        (-(3 / 4 : ℝ) * Real.sin ((3 / 4 : ℝ) * s)) ^ 2 +
            ((3 / 4 : ℝ) * Real.cos ((3 / 4 : ℝ) * s)) ^ 2 + 0 ^ 2
          = (9 / 16 : ℝ) * (Real.cos ((3 / 4 : ℝ) * s) ^ 2 + Real.sin ((3 / 4 : ℝ) * s) ^ 2) := by
            ring
        _ = 9 / 16 := by rw [hcs]; norm_num
    rw [hvSq, modifiedPotential_def, keplerPotential_def, norm_witnessCentralOrbit]
    norm_num

/-! ### Non-Equatorial Circular Counterexample (Energy Conservation Without ODE) -/

/-- Constant-speed circular curve at constant latitude `z = 3 / 5` on the unit sphere in
`ℝ³ \ {0}`. -/
noncomputable def counterexampleLatitudeCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(4 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * s),
     (4 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * s), 3 / 5]

private lemma norm_counterexampleLatitudeCurve (s : ℝ) :
    ‖counterexampleLatitudeCurve s‖ = 1 := by
  refine norm_piLp_fin3_of_sq_eq zero_le_one ?_
  have hcs := Real.cos_sq_add_sin_sq ((5 / 3 : ℝ) * s)
  calc
    ((4 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * s)) ^ 2 +
        ((4 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)) ^ 2 + (3 / 5 : ℝ) ^ 2
      = (16 / 25 : ℝ) * (Real.cos ((5 / 3 : ℝ) * s) ^ 2 + Real.sin ((5 / 3 : ℝ) * s) ^ 2) +
          9 / 25 := by
        ring
    _ = 1 ^ 2 := by rw [hcs]; norm_num

private lemma hasDerivAt_counterexampleLatitudeCurve (s : ℝ) :
    HasDerivAt counterexampleLatitudeCurve
      !₂[-(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * s),
         (4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * s), 0] s := by
  have h0 : HasDerivAt (fun τ ↦ (4 / 5 : ℝ) * Real.cos ((5 / 3 : ℝ) * τ))
      (-(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)) s := by
    simpa [show -((4 / 5 : ℝ) * (5 / 3)) = -(4 / 3) by norm_num] using
      hasDerivAt_mul_cos (4 / 5 : ℝ) (5 / 3) s
  have h1 : HasDerivAt (fun τ ↦ (4 / 5 : ℝ) * Real.sin ((5 / 3 : ℝ) * τ))
      ((4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * s)) s := by
    simpa [show (4 / 5 : ℝ) * (5 / 3) = 4 / 3 by norm_num] using
      hasDerivAt_mul_sin (4 / 5 : ℝ) (5 / 3) s
  exact hasDerivAt_piLp_fin3 h0 h1 (hasDerivAt_const s (3 / 5))

/-- On `puncturedSpace3` with `V = keplerPotential 1`, `m = 1`, `c = 1`, and `h = -1 / 3`, the
curve `counterexampleLatitudeCurve` remains in `omegaSublevel` and conserves modified Newtonian
energy `-1 / 3` on `[0, 1]`, yet fails the modified Newtonian equation of motion due to its
nonvanishing vertical potential gradient at `s = 1 / 2`. -/
theorem counterexample_energy_conservation_not_implies_ode :
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      counterexampleLatitudeCurve s ∈ omegaSublevel (keplerPotential 1) puncturedSpace3 (-1 / 3)) ∧
    HasModifiedEnergyOn 1 1 (keplerPotential 1) (-1 / 3) (-1 / 3) (Set.Icc 0 1)
      counterexampleLatitudeCurve ∧
    ¬ IsModifiedNewtonSolutionOn 1 1 puncturedSpace3 (keplerPotential 1) (-1 / 3) (Set.Icc 0 1)
      counterexampleLatitudeCurve := by
  have hS1 : (0 : ℝ) < 1 := by norm_num
  obtain ⟨_, hzDeriv⟩ :=
    derivWithin_Icc_of_hasDerivAt hS1 fun s _ ↦ hasDerivAt_counterexampleLatitudeCurve s
  refine ⟨?_, ?_, ?_⟩
  · intro s _
    rw [mem_omegaSublevel, mem_puncturedSpace3, keplerPotential_def,
      norm_counterexampleLatitudeCurve]
    exact ⟨piLp_fin3_ne_zero_of_norm_one (norm_counterexampleLatitudeCurve s), by norm_num⟩
  · rw [hasModifiedEnergyOn_iff]
    intro s hs
    have hvSq : ‖derivWithin counterexampleLatitudeCurve (Set.Icc 0 1) s‖ ^ 2 = 16 / 9 := by
      rw [hzDeriv s hs, norm_sq_piLp_fin3]
      have hcs := Real.cos_sq_add_sin_sq ((5 / 3 : ℝ) * s)
      calc
        (-(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)) ^ 2 +
            ((4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * s)) ^ 2 + 0 ^ 2
          = (16 / 9 : ℝ) * (Real.cos ((5 / 3 : ℝ) * s) ^ 2 + Real.sin ((5 / 3 : ℝ) * s) ^ 2) := by
            ring
        _ = 16 / 9 := by rw [hcs]; norm_num
    rw [hvSq, modifiedPotential_def, keplerPotential_def, norm_counterexampleLatitudeCurve]
    norm_num
  · intro hSol
    rw [isModifiedNewtonSolutionOn_iff] at hSol
    rcases hSol with ⟨_, _, _, hzEq⟩
    have hsMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hz'HasDeriv : ∀ s : ℝ,
        HasDerivAt
          (fun τ ↦ (!₂[-(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * τ),
                       (4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * τ), 0] :
            EuclideanSpace ℝ (Fin 3)))
          !₂[-(20 / 9 : ℝ) * Real.cos ((5 / 3 : ℝ) * s),
             -(20 / 9 : ℝ) * Real.sin ((5 / 3 : ℝ) * s), 0] s := by
      intro s
      have h0 : HasDerivAt (fun τ ↦ -(4 / 3 : ℝ) * Real.sin ((5 / 3 : ℝ) * τ))
          (-(20 / 9 : ℝ) * Real.cos ((5 / 3 : ℝ) * s)) s := by
        simpa [show (-(4 / 3 : ℝ)) * (5 / 3) = -(20 / 9) by norm_num] using
          hasDerivAt_mul_sin (-(4 / 3 : ℝ)) (5 / 3) s
      have h1 : HasDerivAt (fun τ ↦ (4 / 3 : ℝ) * Real.cos ((5 / 3 : ℝ) * τ))
          (-(20 / 9 : ℝ) * Real.sin ((5 / 3 : ℝ) * s)) s := by
        simpa [show -((4 / 3 : ℝ) * (5 / 3)) = -(20 / 9) by norm_num] using
          hasDerivAt_mul_cos (4 / 3 : ℝ) (5 / 3) s
      exact hasDerivAt_piLp_fin3 h0 h1 (hasDerivAt_const s 0)
    obtain ⟨_, hz''Deriv⟩ := secondDerivWithin_Icc_of_hasDerivAt hS1
      (fun s _ ↦ hasDerivAt_counterexampleLatitudeCurve s) (fun s _ ↦ hz'HasDeriv s)
    have hOde := hzEq (1 / 2) hsMem
    have hKeplerEq : keplerPotential (1 : ℝ) = keplerPotential (1 * 1 * 1) := by
      congr 1
      norm_num
    have hGrad :
        gradient (modifiedPotential 1 1 (keplerPotential 1) (-1 / 3))
          (counterexampleLatitudeCurve (1 / 2)) =
          -((1 * 1 * 1 * (1 + (-1 / 3 : ℝ) / (1 * 1 ^ 2))) /
              ‖counterexampleLatitudeCurve (1 / 2)‖ ^ 3) •
            counterexampleLatitudeCurve (1 / 2) -
            ((1 ^ 2 * 1 ^ 2 * 1 / 1 ^ 2) / ‖counterexampleLatitudeCurve (1 / 2)‖ ^ 4) •
            counterexampleLatitudeCurve (1 / 2) := by
      rw [hKeplerEq]
      exact gradient_modifiedPotential_keplerPotential 1 1 1 1 (-1 / 3) one_ne_zero one_ne_zero
        (piLp_fin3_ne_zero_of_norm_one (norm_counterexampleLatitudeCurve (1 / 2)))
    rw [hz''Deriv (1 / 2) hsMem, hGrad, norm_counterexampleLatitudeCurve] at hOde
    have hCoord2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hOde
    simp [counterexampleLatitudeCurve] at hCoord2
    norm_num at hCoord2

/-! ### Secondary-Branch Counterexample in `sigmaSublevel` -/

/-- Hyperbolic trajectory `s ↦ (2 - cosh s, 0, 0)` confined to `sigmaSublevel` for linear
potential `V(x) = x 0`, `m = 1`, `c = 1`, and `h = -3`. -/
noncomputable def counterexampleSigmaCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 - Real.cosh s, 0, 0]

private lemma hasDerivAt_counterexampleSigmaCurve (s : ℝ) :
    HasDerivAt counterexampleSigmaCurve !₂[-Real.sinh s, 0, 0] s := by
  have h0 : HasDerivAt (fun τ : ℝ ↦ 2 - Real.cosh τ) (-Real.sinh s) s :=
    ((Real.hasDerivAt_cosh s).neg.const_add (2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [sub_eq_add_neg])
  exact hasDerivAt_piLp_fin3 h0 (hasDerivAt_const s 0) (hasDerivAt_const s 0)

/-- For `V(x) = x 0`, `m = 1`, `c = 1`, and `h = -3` on `ℝ³`, `counterexampleSigmaCurve` is a
smooth-potential modified Newtonian solution on `[0, 1]` confined to `sigmaSublevel` with
modified energy `-3`, yet no time reparametrization on any `[0, T]` (`0 < T`) yields a solution of
the direct special-relativistic equation with potential `V` and relativistic energy
`h + 2 * m * c ^ 2 = -1`. -/
theorem counterexample_remark_sigma_branch :
    ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) Set.univ ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      counterexampleSigmaCurve s ∈ sigmaSublevel 1 1 (fun x ↦ x 0) Set.univ (-3)) ∧
    IsModifiedNewtonSolutionOn 1 1 Set.univ (fun x ↦ x 0) (-3) (Set.Icc 0 1)
      counterexampleSigmaCurve ∧
    HasModifiedEnergyOn 1 1 (fun x ↦ x 0) (-3) (-3) (Set.Icc 0 1)
      counterexampleSigmaCurve ∧
    ∀ {T : ℝ} {eta : ℝ → ℝ}, 0 < T → Set.MapsTo eta (Set.Icc 0 T) (Set.Icc 0 1) →
      ¬ (IsRelativisticSolutionOn 1 1 Set.univ (fun x ↦ x 0) (Set.Icc 0 T)
          (counterexampleSigmaCurve ∘ eta) ∧
        HasRelativisticEnergyOn 1 1 (fun x ↦ x 0) (-3 + 2 * 1 * 1 ^ 2) (Set.Icc 0 T)
          (counterexampleSigmaCurve ∘ eta)) := by
  have hS1 : (0 : ℝ) < 1 := by norm_num
  have hVCont : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) Set.univ := by
    have hinner :
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), y⟫) =
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) := by
      ext y
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp
    rw [← hinner]
    exact (innerSL ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).contDiff.contDiffOn
  refine ⟨hVCont, ?_, ?_, ?_, ?_⟩
  · intro s _
    rw [mem_sigmaSublevel]
    refine ⟨mem_univ _, ?_⟩
    simp only [counterexampleSigmaCurve, Matrix.cons_val_zero]
    linarith [Real.one_le_cosh s]
  · have hz'HasDeriv : ∀ s : ℝ,
        HasDerivAt (fun τ : ℝ ↦ (!₂[-Real.sinh τ, 0, 0] : EuclideanSpace ℝ (Fin 3)))
          !₂[-Real.cosh s, 0, 0] s := by
      intro s
      exact hasDerivAt_piLp_fin3 (Real.hasDerivAt_sinh s).neg
        (hasDerivAt_const s 0) (hasDerivAt_const s 0)
    obtain ⟨hzDiff, _⟩ :=
      derivWithin_Icc_of_hasDerivAt hS1 fun s _ ↦ hasDerivAt_counterexampleSigmaCurve s
    obtain ⟨hz'Diff, hz''Deriv⟩ := secondDerivWithin_Icc_of_hasDerivAt hS1
      (fun s _ ↦ hasDerivAt_counterexampleSigmaCurve s) (fun s _ ↦ hz'HasDeriv s)
    rw [isModifiedNewtonSolutionOn_iff]
    refine ⟨fun _ _ ↦ mem_univ _, hzDiff, hz'Diff, fun s hs ↦ ?_⟩
    rw [hz''Deriv s hs, (hasGradientAt_modifiedPotential 1 1 (-3)
      (hasGradientAt_coord0 (counterexampleSigmaCurve s))).gradient]
    ext i
    fin_cases i <;> simp [counterexampleSigmaCurve]
    ring
  · obtain ⟨_, hzDeriv⟩ :=
      derivWithin_Icc_of_hasDerivAt hS1 fun s _ ↦ hasDerivAt_counterexampleSigmaCurve s
    rw [hasModifiedEnergyOn_iff]
    intro s hs
    rw [hzDeriv s hs, norm_sq_piLp_fin3, modifiedPotential_def]
    simp only [counterexampleSigmaCurve, Matrix.cons_val_zero]
    have hId :
        (1 / 2 : ℝ) * 1 * ((-Real.sinh s) ^ 2 + 0 ^ 2 + 0 ^ 2) -
            (2 - Real.cosh s + (2 - Real.cosh s + -3) ^ 2 / (2 * 1 * 1 ^ 2)) =
          -(1 / 2 : ℝ) * (Real.cosh s ^ 2 - Real.sinh s ^ 2) - 5 / 2 := by
      ring
    rw [hId, Real.cosh_sq_sub_sinh_sq]
    norm_num
  · intro T eta hT _ ⟨hSol, hEn⟩
    let I : Set ℝ := Set.Icc 0 T
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
    have hxSub : ∀ t ∈ I, (counterexampleSigmaCurve ∘ eta) t ∈
        omegaSublevel V Set.univ (-3 + 2 * 1 * 1 ^ 2) :=
      mem_omegaSublevel_of_hasRelativisticEnergyOn one_pos one_pos
        hSol.1 hSol.2.2.1 hEn
    have hCoshEq : ∀ t ∈ I, Real.cosh (eta t) = 1 := by
      intro t ht
      have hSub := (mem_omegaSublevel.mp (hxSub t ht)).2
      simp only [V, Function.comp_apply, counterexampleSigmaCurve, Matrix.cons_val_zero] at hSub
      linarith [Real.one_le_cosh (eta t)]
    have hxConst : ∀ t ∈ I, (counterexampleSigmaCurve ∘ eta) t = !₂[1, 0, 0] := by
      intro t ht
      simp only [Function.comp_apply, counterexampleSigmaCurve, hCoshEq t ht]
      ext i
      fin_cases i <;> simp
      norm_num
    have hxDerivZero : ∀ t ∈ I, derivWithin (counterexampleSigmaCurve ∘ eta) I t = 0 := by
      intro t ht
      have hd : HasDerivWithinAt (counterexampleSigmaCurve ∘ eta) 0 I t :=
        (hasDerivAt_const t (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).hasDerivWithinAt.congr
          (fun τ hτ ↦ hxConst τ hτ) (hxConst t ht)
      exact hd.derivWithin (uniqueDiffOn_Icc hT t ht)
    have hpZero : ∀ τ ∈ I,
        relativisticMomentum 1 1 (derivWithin (counterexampleSigmaCurve ∘ eta) I τ) = 0 := by
      intro τ hτ
      rw [hxDerivZero τ hτ, relativisticMomentum_def]
      simp
    have h0Mem : (0 : ℝ) ∈ I := left_mem_Icc.mpr hT.le
    have hpDerivZero :
        derivWithin
          (fun τ ↦ relativisticMomentum 1 1 (derivWithin (counterexampleSigmaCurve ∘ eta) I τ))
          I 0 = 0 := by
      have hd :
          HasDerivWithinAt
            (fun τ ↦ relativisticMomentum 1 1 (derivWithin (counterexampleSigmaCurve ∘ eta) I τ))
            0 I 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).hasDerivWithinAt.congr
          (fun τ hτ ↦ hpZero τ hτ) (hpZero 0 h0Mem)
      exact hd.derivWithin (uniqueDiffOn_Icc hT 0 h0Mem)
    have hOde0 := hSol.2.2.2.2 0 h0Mem
    rw [hpDerivZero, (hasGradientAt_coord0 ((counterexampleSigmaCurve ∘ eta) 0)).gradient] at hOde0
    have hCoord0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hOde0
    simp at hCoord0

end Papers.arxiv_2604_11500
