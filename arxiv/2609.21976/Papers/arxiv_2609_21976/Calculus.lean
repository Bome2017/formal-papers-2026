module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21976.Trajectories
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential Geometry, Multiplicative Stability, and Weighted Curvature

This module formalizes the geometric, regularity, curvature, and multiplicative-stability
properties of the MORM potential $\Psi$ and normalized response under standard Lean axioms:

- **Convexity, $C^1$ regularity, and total derivative mass**:
  `Papers.arxiv_2609_21976.convexOn_potential`,
  `Papers.arxiv_2609_21976.hasFDerivAt_potential`,
  `Papers.arxiv_2609_21976.contDiff_one_potential`,
  `Papers.arxiv_2609_21976.sum_gradPotential_le`, and
  `Papers.arxiv_2609_21976.sum_gradPotential_le_three`.
- **Multiplicative stability and local Lipschitz continuity**:
  `Papers.arxiv_2609_21976.abs_log_gradPotential_div_le`,
  `Papers.arxiv_2609_21976.gradPotential_add_smul_le_four_thirds`,
  `Papers.arxiv_2609_21976.locallyLipschitz_gradPotential`,
  `Papers.arxiv_2609_21976.abs_log_mormResponse_div_le`,
  `Papers.arxiv_2609_21976.abs_log_openLoopStrategy_div_le`, and
  `Papers.arxiv_2609_21976.openLoopStrategy_ratio_mem_Icc`.
- **Weighted Hessian curvature and directional second derivatives**:
  `Papers.arxiv_2609_21976.lineRightSecondDeriv_nonneg_le`,
  `Papers.arxiv_2609_21976.hessian_potential_nonneg_le` (wherever the Fréchet Hessian exists),
  `Papers.arxiv_2609_21976.differentiableAt_fderiv_potential_of_forall_ne_zero`, and
  `Papers.arxiv_2609_21976.ae_secondDeriv_potential_line_nonneg_le` (almost everywhere along every
  line segment).

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 4.1: Lemma `\label{lem:calculus}` and Lemma
  `\label{lem:multiplicative}`.
- Appendix B.1–B.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset Real MeasureTheory
open scoped NNReal

/-! ### Convexity, Fréchet Differentiability, and Total Derivative Mass -/

section ConvexityAndMass

/-- Convexity of `potential c` on $\mathbb{R}^A$ for $c \ge 2$. -/
theorem convexOn_potential {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A] :
    ConvexOn ℝ Set.univ (potential c (A := A)) := by
  have hc1 : 1 ≤ c - 1 := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  have hc_pos : 0 < c := by linarith
  refine ⟨convex_univ, fun U _ V _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, potential_def, potential_def, potential_def]
  let fU : A → ℝ := fun a ↦ t₁ * scalarPotential (U a / c)
  let fV : A → ℝ := fun a ↦ t₂ * scalarPotential (V a / c)
  have hfU_nn : ∀ a ∈ Finset.univ, 0 ≤ fU a :=
    fun a _ ↦ mul_nonneg ht₁ (scalarPotential_pos (U a / c)).le
  have hfV_nn : ∀ a ∈ Finset.univ, 0 ≤ fV a :=
    fun a _ ↦ mul_nonneg ht₂ (scalarPotential_pos (V a / c)).le
  have hcoord : ∀ a : A,
      scalarPotential ((t₁ • U + t₂ • V) a / c) ^ (c - 1) ≤ (fU a + fV a) ^ (c - 1) := by
    intro a
    have hlin : (t₁ • U + t₂ • V) a / c = t₁ * (U a / c) + t₂ * (V a / c) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hconv : scalarPotential ((t₁ • U + t₂ • V) a / c) ≤ fU a + fV a := by
      rw [hlin]
      simpa only [smul_eq_mul, fU, fV] using
        convexOn_scalarPotential.2 (Set.mem_univ (U a / c)) (Set.mem_univ (V a / c))
          ht₁ ht₂ ht12
    exact Real.rpow_le_rpow (scalarPotential_pos _).le hconv hc1_pos.le
  have hmink :
      (∑ a, (fU a + fV a) ^ (c - 1)) ^ (1 / (c - 1)) ≤
        (∑ a, fU a ^ (c - 1)) ^ (1 / (c - 1)) + (∑ a, fV a ^ (c - 1)) ^ (1 / (c - 1)) :=
    Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fU) (g := fV) hc1 hfU_nn hfV_nn
  have hfac (t : ℝ) (ht : 0 ≤ t) (W : A → ℝ) :
      (∑ a, (t * scalarPotential (W a / c)) ^ (c - 1)) ^ (1 / (c - 1)) =
        t * (∑ a, scalarPotential (W a / c) ^ (c - 1)) ^ (1 / (c - 1)) := by
    have hsum_nn : 0 ≤ ∑ a, scalarPotential (W a / c) ^ (c - 1) :=
      Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (scalarPotential_pos _).le _
    simp_rw [Real.mul_rpow ht (scalarPotential_pos _).le, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg ht _) hsum_nn, one_div,
      Real.rpow_rpow_inv ht hc1_pos.ne', ← one_div]
  have hrpow :
      (∑ a, scalarPotential ((t₁ • U + t₂ • V) a / c) ^ (c - 1)) ^ (1 / (c - 1)) ≤
        t₁ * (∑ a, scalarPotential (U a / c) ^ (c - 1)) ^ (1 / (c - 1)) +
          t₂ * (∑ a, scalarPotential (V a / c) ^ (c - 1)) ^ (1 / (c - 1)) := by
    calc
      (∑ a, scalarPotential ((t₁ • U + t₂ • V) a / c) ^ (c - 1)) ^ (1 / (c - 1))
        ≤ (∑ a, (fU a + fV a) ^ (c - 1)) ^ (1 / (c - 1)) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (scalarPotential_pos _).le _)
            (Finset.sum_le_sum fun a _ ↦ hcoord a) (one_div_nonneg.mpr hc1_pos.le)
      _ ≤ (∑ a, fU a ^ (c - 1)) ^ (1 / (c - 1)) + (∑ a, fV a ^ (c - 1)) ^ (1 / (c - 1)) :=
          hmink
      _ = t₁ * (∑ a, scalarPotential (U a / c) ^ (c - 1)) ^ (1 / (c - 1)) +
            t₂ * (∑ a, scalarPotential (V a / c) ^ (c - 1)) ^ (1 / (c - 1)) := by
          rw [hfac t₁ ht₁ U, hfac t₂ ht₂ V]
  calc
    c * (∑ a, scalarPotential ((t₁ • U + t₂ • V) a / c) ^ (c - 1)) ^ (1 / (c - 1))
      ≤ c * (t₁ * (∑ a, scalarPotential (U a / c) ^ (c - 1)) ^ (1 / (c - 1)) +
          t₂ * (∑ a, scalarPotential (V a / c) ^ (c - 1)) ^ (1 / (c - 1))) :=
        mul_le_mul_of_nonneg_left hrpow hc_pos.le
    _ = t₁ * (c * (∑ a, scalarPotential (U a / c) ^ (c - 1)) ^ (1 / (c - 1))) +
          t₂ * (c * (∑ a, scalarPotential (V a / c) ^ (c - 1)) ^ (1 / (c - 1))) := by ring

/-- Continuous linear functional representing the Fréchet derivative of `potential c` at `U`. -/
noncomputable def gradPotentialLinear (c : ℝ) {A : Type*} [Fintype A] (U : A → ℝ) :
    (A → ℝ) →L[ℝ] ℝ :=
  ∑ a, gradPotential c U a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a

/-- Definitional equation for `gradPotentialLinear`. -/
theorem gradPotentialLinear_def (c : ℝ) {A : Type*} [Fintype A] (U : A → ℝ) :
    gradPotentialLinear c U =
      ∑ a, gradPotential c U a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a := by
  rfl

@[simp]
theorem gradPotentialLinear_apply (c : ℝ) {A : Type*} [Fintype A] (U v : A → ℝ) :
    gradPotentialLinear c U v = ∑ a, gradPotential c U a * v a := by
  simp [gradPotentialLinear]

/-- Fréchet differentiability of `potential c` on $\mathbb{R}^A$ for $c > 1$ and nonempty $A$. -/
theorem hasFDerivAt_potential {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) :
    HasFDerivAt (potential c) (gradPotentialLinear c U) U := by
  have hc_pos : 0 < c := by linarith
  have hc1_ne : c - 1 ≠ 0 := sub_ne_zero.mpr hc.ne'
  let S : (A → ℝ) → ℝ := fun V ↦ ∑ a, scalarPotential (V a / c) ^ (c - 1)
  have hS_pos : 0 < S U :=
    Finset.sum_pos (fun a _ ↦ Real.rpow_pos_of_pos (scalarPotential_pos _) _) Finset.univ_nonempty
  have hcoord : ∀ a : A,
      HasFDerivAt (fun V : A → ℝ ↦ scalarPotential (V a / c) ^ (c - 1))
        (((c - 1) * scalarPotential (U a / c) ^ (c - 2) *
            scalarPotentialDeriv (U a / c) * c⁻¹) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) U := by
    intro a
    have hp : HasFDerivAt (fun V : A → ℝ ↦ V a / c)
        (c⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) U := by
      simpa [div_eq_mul_inv, smul_smul] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a).hasFDerivAt.mul_const c⁻¹)
    have hf := (hasDerivAt_scalarPotential (U a / c)).comp_hasFDerivAt U hp
    have hr := (Real.hasDerivAt_rpow_const (x := scalarPotential (U a / c)) (p := c - 1)
      (Or.inl (scalarPotential_pos _).ne')).comp_hasFDerivAt U hf
    have hderiv_eq :
        (((c - 1) * scalarPotential (U a / c) ^ (c - 1 - 1)) •
          scalarPotentialDeriv (U a / c) • c⁻¹ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) =
        (((c - 1) * scalarPotential (U a / c) ^ (c - 2) *
            scalarPotentialDeriv (U a / c) * c⁻¹) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) := by
      rw [smul_smul, smul_smul, show c - 1 - 1 = c - 2 by ring]
    simpa only [Function.comp_def, hderiv_eq] using hr
  have hS : HasFDerivAt S
      (∑ a, ((c - 1) * scalarPotential (U a / c) ^ (c - 2) *
          scalarPotentialDeriv (U a / c) * c⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) U :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hcoord a
  have hpow := (Real.hasDerivAt_rpow_const (x := S U) (p := 1 / (c - 1))
    (Or.inl hS_pos.ne')).comp_hasFDerivAt U hS
  have hpot_eq : (potential c : (A → ℝ) → ℝ) =
      fun y ↦ c * ((fun x ↦ x ^ (1 / (c - 1))) ∘ S) y :=
    funext fun y ↦ potential_def c y
  rw [hpot_eq]
  have hpot := hpow.const_mul c
  convert hpot using 1
  ext v
  simp only [gradPotentialLinear_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [gradPotential_def, ← scalarPotential_rpow_mul_deriv hc_pos (U a), potential_def,
    mul_div_cancel_left₀ _ hc_pos.ne']
  have hpow_eq : S U ^ (1 / (c - 1) - 1) = (S U ^ (1 / (c - 1))) ^ (2 - c) := by
    rw [← Real.rpow_mul hS_pos.le]
    congr 1
    field_simp [hc1_ne]
    ring
  rw [show S U = ∑ b, scalarPotential (U b / c) ^ (c - 1) from rfl, hpow_eq]
  field_simp [hc_pos.ne', hc1_ne]
  ring

/-- Explicit Fréchet derivative formula `fderiv ℝ (potential c) U = gradPotentialLinear c U`. -/
theorem fderiv_potential {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) :
    fderiv ℝ (potential c) U = gradPotentialLinear c U :=
  (hasFDerivAt_potential hc U).fderiv

/-- Directional derivative of `potential c` along a line $t \mapsto U + t v$. -/
theorem hasDerivAt_potential_line {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A] [Nonempty A]
    (U v : A → ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ potential c (U + t • v))
      (∑ a, gradPotential c (U + θ • v) a * v a) θ := by
  have hline : HasDerivAt (fun t : ℝ ↦ U + t • v) v θ := by
    simpa using ((hasDerivAt_id θ).smul_const v).const_add U
  simpa only [Function.comp_def, gradPotentialLinear_apply] using
    (hasFDerivAt_potential hc (U + θ • v)).comp_hasDerivAt θ hline

/-- Coordinate partial derivative of `potential c`. -/
theorem hasDerivAt_potential_coord {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A]
    [DecidableEq A] (U : A → ℝ) (a : A) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ potential c (Function.update U a t))
      (gradPotential c (Function.update U a z) a) z := by
  have hne : Nonempty A := ⟨a⟩
  have hupd : (fun t : ℝ ↦ potential c (Function.update U a t)) =
      fun t : ℝ ↦ potential c (Function.update U a 0 + t • Pi.single a (1 : ℝ)) := by
    ext t
    congr 1
    funext b
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [hupd]
  have hline := hasDerivAt_potential_line hc (Function.update U a 0) (Pi.single a (1 : ℝ)) z
  have hvec : Function.update U a 0 + z • Pi.single a (1 : ℝ) = Function.update U a z := by
    ext b
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [hvec] at hline
  convert hline using 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Total derivative mass bound $\sum_a \partial_a \Psi(\vec{U}) \le |\mathcal{A}|^{1/(c-1)}$
for $c \ge 2$ and nonempty $\mathcal{A}$. -/
theorem sum_gradPotential_le {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) :
    ∑ a, gradPotential c U a ≤ (Fintype.card A : ℝ) ^ (1 / (c - 1)) := by
  have hc_pos : 0 < c := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  have hpsi_pos : 0 < potential c U / c := div_pos (potential_pos (by linarith) U) hc_pos
  rcases eq_or_lt_of_le hc with rfl | hc2
  · simp only [gradPotential_def, sub_self, Real.rpow_zero, one_mul,
      ← scalarPotential_rpow_mul_deriv hc_pos]
    calc
      ∑ a : A, scalarPotentialDeriv (U a / 2) ≤ ∑ _a : A, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ scalarPotentialDeriv_le_one _
      _ = Fintype.card A := by simp
      _ = (Fintype.card A : ℝ) ^ (1 / (2 - 1 : ℝ)) := by
        rw [show (1 / (2 - 1 : ℝ)) = 1 by norm_num, Real.rpow_one]
  · have hc2_pos : 0 < c - 2 := sub_pos.mpr hc2
    let p : ℝ := (c - 1) / (c - 2)
    let q : ℝ := c - 1
    have hp : 1 < p := by
      rw [one_lt_div hc2_pos]
      linarith
    have hpq : Real.HolderConjugate p q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp, ?_⟩
      dsimp [p, q]
      field_simp [hc1_pos.ne', hc2_pos.ne']
      ring
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun a ↦ scalarPotential (U a / c) ^ (c - 2)) (fun _ ↦ (1 : ℝ)) hpq
    have hsum_w :
        ∑ a, weightFn c (U a) ≤
          (potential c U / c) ^ (c - 2) * (Fintype.card A : ℝ) ^ (1 / (c - 1)) := by
      calc
        ∑ a, weightFn c (U a)
          = ∑ a, scalarPotential (U a / c) ^ (c - 2) * scalarPotentialDeriv (U a / c) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              exact (scalarPotential_rpow_mul_deriv hc_pos (U a)).symm
        _ ≤ ∑ a, scalarPotential (U a / c) ^ (c - 2) * 1 := by
              refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
                (scalarPotentialDeriv_le_one _) (Real.rpow_nonneg (scalarPotential_pos _).le _)
        _ ≤ (∑ a, |(scalarPotential (U a / c) ^ (c - 2))| ^ p) ^ (1 / p) *
              (∑ _a : A, |(1 : ℝ)| ^ q) ^ (1 / q) := hholder
        _ = (potential c U / c) ^ (c - 2) * (Fintype.card A : ℝ) ^ (1 / (c - 1)) := by
              congr 1
              · have hexp1 : ∀ a : A,
                    |scalarPotential (U a / c) ^ (c - 2)| ^ p =
                      scalarPotential (U a / c) ^ (c - 1) := by
                  intro a
                  rw [abs_of_nonneg (Real.rpow_nonneg (scalarPotential_pos _).le _),
                    ← Real.rpow_mul (scalarPotential_pos _).le]
                  congr 1
                  dsimp [p]
                  field_simp [hc2_pos.ne']
                simp_rw [hexp1]
                rw [potential_def, mul_div_cancel_left₀ _ hc_pos.ne']
                have hsum_nn : 0 ≤ ∑ a, scalarPotential (U a / c) ^ (c - 1) :=
                  Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (scalarPotential_pos _).le _
                rw [← Real.rpow_mul hsum_nn]
                congr 1
                dsimp [p]
                field_simp [hc1_pos.ne', hc2_pos.ne']
              · simp [q]
    calc
      ∑ a, gradPotential c U a
        = (potential c U / c) ^ (2 - c) * ∑ a, weightFn c (U a) := by
            simp_rw [gradPotential_def, ← Finset.mul_sum]
      _ ≤ (potential c U / c) ^ (2 - c) *
            ((potential c U / c) ^ (c - 2) * (Fintype.card A : ℝ) ^ (1 / (c - 1))) :=
          mul_le_mul_of_nonneg_left hsum_w (Real.rpow_nonneg hpsi_pos.le _)
      _ = (Fintype.card A : ℝ) ^ (1 / (c - 1)) := by
          rw [← mul_assoc, ← Real.rpow_add hpsi_pos, show 2 - c + (c - 2) = 0 by ring,
            Real.rpow_zero, one_mul]

/-- Total derivative mass bound $\sum_a \partial_a \Psi(\vec{U}) \le 3$ for $c = 2 + \log d$
and $1 \le |\mathcal{A}| \le d$. -/
theorem sum_gradPotential_le_three {d : ℕ} (hd : 2 ≤ d) {A : Type*} [Fintype A] [Nonempty A]
    (hcard : Fintype.card A ≤ d) (U : A → ℝ) :
    ∑ a, gradPotential (mormScale d) U a ≤ 3 :=
  (sum_gradPotential_le (two_lt_mormScale hd).le U).trans
    (card_rpow_inv_mormScale_lt_three hd Fintype.card_pos hcard).le

end ConvexityAndMass

/-! ### Multiplicative Stability, Local Lipschitz Gradient, and $C^1$ Regularity -/

section MultiplicativeStability

/-- Multiplicative stability of potential value:
$|\log(\Psi(\vec{U}) / \Psi(\vec{V}))| \le \| \vec{U} - \vec{V} \|_\infty / c$. -/
theorem abs_log_potential_div_le {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A] [Nonempty A]
    (U V : A → ℝ) :
    |Real.log (potential c U / potential c V)| ≤ ‖U - V‖ / c := by
  have hc_pos : 0 < c := by linarith
  have hc1_pos : 0 < c - 1 := sub_pos.mpr hc
  have hpot_ratio : ∀ X Y : A → ℝ,
      potential c X / potential c Y ≤ Real.exp (‖X - Y‖ / c) := by
    intro X Y
    have hsum :
        ∑ b, scalarPotential (X b / c) ^ (c - 1) ≤
          Real.exp (‖X - Y‖ / c) ^ (c - 1) * ∑ b, scalarPotential (Y b / c) ^ (c - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [← Real.mul_rpow (Real.exp_pos _).le (scalarPotential_pos _).le]
      refine Real.rpow_le_rpow (scalarPotential_pos _).le ?_ hc1_pos.le
      have h1 := (abs_le.mp (abs_log_scalarPotential_div_le (X b / c) (Y b / c))).2
      have h2 : |X b / c - Y b / c| ≤ ‖X - Y‖ / c := by
        rw [← sub_div, abs_div, abs_of_pos hc_pos]
        exact div_le_div_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (X - Y) b) hc_pos.le
      exact (div_le_iff₀ (scalarPotential_pos _)).mp
        (by rw [← Real.exp_log (div_pos (scalarPotential_pos _) (scalarPotential_pos _))]
            exact Real.exp_le_exp.mpr (h1.trans h2))
    have hsumY_nn : 0 ≤ ∑ b, scalarPotential (Y b / c) ^ (c - 1) :=
      Finset.sum_nonneg fun b _ ↦ Real.rpow_nonneg (scalarPotential_pos _).le _
    have hrpow :
        (∑ b, scalarPotential (X b / c) ^ (c - 1)) ^ (1 / (c - 1)) ≤
          Real.exp (‖X - Y‖ / c) *
            (∑ b, scalarPotential (Y b / c) ^ (c - 1)) ^ (1 / (c - 1)) := by
      calc
        (∑ b, scalarPotential (X b / c) ^ (c - 1)) ^ (1 / (c - 1))
          ≤ (Real.exp (‖X - Y‖ / c) ^ (c - 1) *
              ∑ b, scalarPotential (Y b / c) ^ (c - 1)) ^ (1 / (c - 1)) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun b _ ↦ Real.rpow_nonneg (scalarPotential_pos _).le _)
              hsum (one_div_nonneg.mpr hc1_pos.le)
        _ = Real.exp (‖X - Y‖ / c) *
              (∑ b, scalarPotential (Y b / c) ^ (c - 1)) ^ (1 / (c - 1)) := by
            rw [Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le _) hsumY_nn]
            simp only [one_div]
            rw [Real.rpow_rpow_inv (Real.exp_pos _).le hc1_pos.ne']
    rw [potential_def, potential_def, mul_div_mul_left _ _ hc_pos.ne']
    exact (div_le_iff₀ (Real.rpow_pos_of_pos
      (Finset.sum_pos (fun b _ ↦ Real.rpow_pos_of_pos (scalarPotential_pos _) _)
        Finset.univ_nonempty) _)).mpr hrpow
  have hposU := potential_pos hc U
  have hposV := potential_pos hc V
  rw [abs_le]
  refine ⟨?_, (Real.log_le_iff_le_exp (div_pos hposU hposV)).mpr (hpot_ratio U V)⟩
  rw [neg_le, ← Real.log_inv (potential c U / potential c V), inv_div]
  exact (Real.log_le_iff_le_exp (div_pos hposV hposU)).mpr
    (by simpa [norm_sub_rev] using hpot_ratio V U)

/-- Multiplicative stability of gradient weights:
$|\log(\partial_a \Psi(\vec{U} + \eta \vec{u}) / \partial_a \Psi(\vec{U}))|
\le 2 \eta \| \vec{u} \|_\infty$. -/
theorem abs_log_gradPotential_div_le {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A] [Nonempty A]
    (U u : A → ℝ) {η : ℝ} (hη : 0 ≤ η) (a : A) :
    |Real.log (gradPotential c (U + η • u) a / gradPotential c U a)| ≤ 2 * η * ‖u‖ := by
  have hc1 : 1 < c := by linarith
  have hc_pos : 0 < c := by linarith
  have hpot_pos1 := potential_pos hc1 (U + η • u)
  have hpot_pos2 := potential_pos hc1 U
  have hw_pos1 := weightFn_pos hc_pos ((U + η • u) a)
  have hw_pos2 := weightFn_pos hc_pos (U a)
  have hdecomp :
      gradPotential c (U + η • u) a / gradPotential c U a =
        ((potential c (U + η • u) / potential c U) ^ (2 - c)) *
          (weightFn c ((U + η • u) a) / weightFn c (U a)) := by
    rw [gradPotential_def, gradPotential_def]
    have hdiv_pow : (potential c (U + η • u) / c) ^ (2 - c) / (potential c U / c) ^ (2 - c) =
        (potential c (U + η • u) / potential c U) ^ (2 - c) := by
      rw [← Real.div_rpow (div_nonneg hpot_pos1.le hc_pos.le) (div_nonneg hpot_pos2.le hc_pos.le),
        div_div_div_cancel_right₀ hc_pos.ne']
    calc
      (potential c (U + η • u) / c) ^ (2 - c) * weightFn c ((U + η • u) a) /
          ((potential c U / c) ^ (2 - c) * weightFn c (U a))
        = ((potential c (U + η • u) / c) ^ (2 - c) / (potential c U / c) ^ (2 - c)) *
            (weightFn c ((U + η • u) a) / weightFn c (U a)) := by ring
      _ = (potential c (U + η • u) / potential c U) ^ (2 - c) *
            (weightFn c ((U + η • u) a) / weightFn c (U a)) := by rw [hdiv_pow]
  rw [hdecomp, Real.log_mul (Real.rpow_pos_of_pos (div_pos hpot_pos1 hpot_pos2) _).ne'
    (div_pos hw_pos1 hw_pos2).ne', Real.log_rpow (div_pos hpot_pos1 hpot_pos2)]
  have hnorm_smul : ‖(U + η • u) - U‖ = η * ‖u‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη]
  have h1 := abs_log_potential_div_le hc1 (U + η • u) U
  rw [hnorm_smul] at h1
  have h2 := abs_log_weightFn_div_le hc ((U + η • u) a) (U a)
  have hdiff_a : |(U + η • u) a - U a| ≤ η * ‖u‖ := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u a) hη
  have h2' : |Real.log (weightFn c ((U + η • u) a) / weightFn c (U a))| ≤ η * ‖u‖ :=
    h2.trans hdiff_a
  have h2c : |2 - c| = c - 2 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  calc
    |(2 - c) * Real.log (potential c (U + η • u) / potential c U) +
        Real.log (weightFn c ((U + η • u) a) / weightFn c (U a))|
      ≤ |(2 - c) * Real.log (potential c (U + η • u) / potential c U)| +
          |Real.log (weightFn c ((U + η • u) a) / weightFn c (U a))| := abs_add_le _ _
    _ = (c - 2) * |Real.log (potential c (U + η • u) / potential c U)| +
          |Real.log (weightFn c ((U + η • u) a) / weightFn c (U a))| := by
        rw [abs_mul, h2c]
    _ ≤ (c - 2) * (η * ‖u‖ / c) + η * ‖u‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) h2'
    _ ≤ 1 * (η * ‖u‖) + η * ‖u‖ := by
        rw [show (c - 2) * (η * ‖u‖ / c) = ((c - 2) / c) * (η * ‖u‖) by ring]
        gcongr
        rw [div_le_one hc_pos]
        linarith
    _ = 2 * η * ‖u‖ := by ring

/-- Pointwise comparison $\partial_a \Psi(\vec{U} + \theta \eta \vec{u}) \le
\frac{4}{3} \partial_a \Psi(\vec{U})$ along the update segment $\theta \in [0, 1]$ when
$\|\vec{u}\|_\infty \le 1$ and $0 \le \eta \le 1/8$. -/
theorem gradPotential_add_smul_le_four_thirds {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A]
    [Nonempty A] (U : A → ℝ) {u : A → ℝ} (hu : ‖u‖ ≤ 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη8 : η ≤ 1 / 8) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a : A) :
    gradPotential c (U + (θ * η) • u) a ≤ (4 / 3 : ℝ) * gradPotential c U a := by
  have hc1 : 1 < c := by linarith
  have h1 : gradPotential c (U + (θ * η) • u) a ≤
      Real.exp (2 * (θ * η) * ‖u‖) * gradPotential c U a := by
    have hlog := (abs_le.mp (abs_log_gradPotential_div_le hc U u (mul_nonneg hθ0 hη0) a)).2
    have hpos1 := gradPotential_pos hc1 (U + (θ * η) • u) a
    have hpos2 := gradPotential_pos hc1 U a
    exact (div_le_iff₀ hpos2).mp
      (by rw [← Real.exp_log (div_pos hpos1 hpos2)]; exact Real.exp_le_exp.mpr hlog)
  have hexp_bound : Real.exp (2 * (θ * η) * ‖u‖) ≤ 4 / 3 := by
    have h2 : 2 * (θ * η) * ‖u‖ ≤ 1 / 4 := by
      have hθη : θ * η ≤ 1 * (1 / 8) := mul_le_mul hθ1 hη8 hη0 zero_le_one
      calc
        2 * (θ * η) * ‖u‖ ≤ 2 * (1 / 8) * 1 := by
          gcongr
          linarith
        _ = 1 / 4 := by norm_num
    have hexp_quarter : Real.exp (1 / 4) < 4 / 3 := by
      have hneg := Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)
      rw [Real.exp_neg] at hneg
      have h34 : (3 / 4 : ℝ) < (Real.exp (1 / 4))⁻¹ := by linarith
      calc
        Real.exp (1 / 4) = ((Real.exp (1 / 4))⁻¹)⁻¹ := (inv_inv _).symm
        _ < (3 / 4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h34
        _ = 4 / 3 := by norm_num
    exact (Real.exp_le_exp.mpr h2).trans hexp_quarter.le
  exact h1.trans (mul_le_mul_of_nonneg_right hexp_bound (gradPotential_pos hc1 U a).le)

/-- Local Lipschitz continuity of `gradPotential c` on $\mathbb{R}^A$ for $c \ge 2$. -/
theorem locallyLipschitz_gradPotential {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A] :
    LocallyLipschitz (gradPotential c (A := A)) := by
  have hc1 : 1 < c := by linarith
  by_cases hne : Nonempty A
  · intro U₀
    let M : ℝ := (Fintype.card A : ℝ) ^ (1 / (c - 1))
    let K : ℝ≥0 := ⟨2 * M * Real.exp 4, by positivity⟩
    refine ⟨K, Metric.ball U₀ 1, Metric.ball_mem_nhds U₀ zero_lt_one,
      LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [Real.norm_eq_abs]
    have hUV : ‖U - V‖ ≤ 2 := by
      calc
        ‖U - V‖ = ‖(U - U₀) + (U₀ - V)‖ := by congr 1; abel
        _ ≤ ‖U - U₀‖ + ‖U₀ - V‖ := norm_add_le (U - U₀) (U₀ - V)
        _ ≤ 1 + 1 := add_le_add (Metric.mem_ball.mp hU).le (Metric.mem_ball'.mp hV).le
        _ = 2 := by norm_num
    have hlog := abs_log_gradPotential_div_le hc V (U - V) zero_le_one a
    simp only [one_smul, add_sub_cancel] at hlog
    let t : ℝ := Real.log (gradPotential c U a / gradPotential c V a)
    have ht : |t| ≤ 2 * ‖U - V‖ := by simpa [t] using hlog
    have hposU := gradPotential_pos hc1 U a
    have hposV := gradPotential_pos hc1 V a
    have hdiff_eq : gradPotential c U a - gradPotential c V a =
        gradPotential c V a * (Real.exp t - 1) := by
      rw [Real.exp_log (div_pos hposU hposV)]
      field_simp [hposV.ne']
    have hexp_sub : |Real.exp t - 1| ≤ Real.exp |t| * |t| := by
      have hd : ∀ s ∈ Set.Icc (-|t|) |t|,
          HasDerivWithinAt (fun x : ℝ ↦ Real.exp x - 1) (Real.exp s) (Set.Icc (-|t|) |t|) s :=
        fun s _ ↦ ((Real.hasDerivAt_exp s).sub_const 1).hasDerivWithinAt
      have hn : ∀ s ∈ Set.Icc (-|t|) |t|, ‖Real.exp s‖ ≤ Real.exp |t| := by
        intro s hs
        rw [Real.norm_of_nonneg (Real.exp_pos s).le]
        exact Real.exp_le_exp.mpr hs.2
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-|t|) |t| :=
        ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
      have ht_mem : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x : ℝ ↦ Real.exp x - 1) hd hn (convex_Icc (-|t|) |t|) h0_mem ht_mem
      simpa [Real.norm_eq_abs] using hmvt
    have hV_le : gradPotential c V a ≤ M := by
      calc
        gradPotential c V a ≤ ∑ b, gradPotential c V b :=
          Finset.single_le_sum (fun b _ ↦ (gradPotential_pos hc1 V b).le)
            (Finset.mem_univ a)
        _ ≤ M := sum_gradPotential_le hc V
    calc
      |gradPotential c U a - gradPotential c V a|
        = gradPotential c V a * |Real.exp t - 1| := by rw [hdiff_eq, abs_mul, abs_of_pos hposV]
      _ ≤ M * (Real.exp |t| * |t|) := by gcongr
      _ ≤ M * (Real.exp 4 * (2 * ‖U - V‖)) := by
          gcongr
          linarith
      _ = (K : ℝ) * ‖U - V‖ := by
          change M * (Real.exp 4 * (2 * ‖U - V‖)) = (2 * M * Real.exp 4) * ‖U - V‖
          ring
  · intro U₀
    refine ⟨0, Set.univ, Filter.univ_mem, LipschitzOnWith.of_dist_le_mul fun U _ V _ ↦ ?_⟩
    have hsub : U = V := funext fun a ↦ (hne ⟨a⟩).elim
    simp [hsub]

/-- Continuous differentiability ($C^1$) of `potential c` on $\mathbb{R}^A$ for $c \ge 2$ and
nonempty $A$. -/
theorem contDiff_one_potential {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A] [Nonempty A] :
    ContDiff ℝ 1 (potential c (A := A)) := by
  have hc1 : 1 < c := by linarith
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun U ↦ (hasFDerivAt_potential hc1 U).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (potential c (A := A)) = gradPotentialLinear c :=
    funext fun U ↦ fderiv_potential hc1 U
  rw [hfderiv, funext (gradPotentialLinear_def c)]
  have hcont_gp : Continuous (gradPotential c (A := A)) :=
    (locallyLipschitz_gradPotential hc).continuous
  classical
  refine Finset.univ.induction_on (by simpa using continuous_const) fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact (((continuous_apply a).comp hcont_gp).smul continuous_const).add ih

/-- Multiplicative stability of `mormResponse` across consecutive rounds:
$|\log(\vec{x}'[a] / \vec{x}[a])| \le 2\eta \|\vec{u}\|_\infty + \frac{8\eta}{1 - 4\eta}
\|\vec{u} - \vec{u}_{\mathrm{prev}}\|_\infty$. -/
theorem abs_log_mormResponse_div_le {c η : ℝ} (hc : 2 ≤ c) (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    {A : Type*} [Fintype A] [Nonempty A] (U : A → ℝ) {uPrev u : A → ℝ}
    (huPrev : ‖uPrev‖ ≤ 1) (hu : ‖u‖ ≤ 1) (a : A) :
    |Real.log ((mormResponse c η (U + u) u).weights a /
        (mormResponse c η U uPrev).weights a)| ≤
      2 * η * ‖u‖ + (8 * η / (1 - 4 * η)) * ‖u - uPrev‖ := by
  have hc_pos : 0 < c := by linarith
  have hη8 : η ≤ 1 / 8 := by linarith
  have h14η : 0 < 1 - 4 * η := by linarith
  let q : A → ℝ := fun b ↦ weightFn c (η * U b) * (1 + 4 * η * uPrev b)
  let q' : A → ℝ := fun b ↦ weightFn c (η * (U + u) b) * (1 + 4 * η * u b)
  have hcorr_low : ∀ s : ℝ, |s| ≤ 1 → 1 - 4 * η ≤ 1 + 4 * η * s := by
    intro s hs
    have h1 := (abs_le.mp hs).1
    nlinarith
  have hcoord_le : ∀ x : A → ℝ, ‖x‖ ≤ 1 → ∀ b : A, |x b| ≤ 1 :=
    fun x hx b ↦ by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x b).trans hx
  have hq_pos : ∀ b : A, 0 < q b :=
    fun b ↦ mul_pos (weightFn_pos hc_pos _)
      (lt_of_lt_of_le h14η (hcorr_low _ (hcoord_le uPrev huPrev b)))
  have hq'_pos : ∀ b : A, 0 < q' b :=
    fun b ↦ mul_pos (weightFn_pos hc_pos _) (lt_of_lt_of_le h14η (hcorr_low _ (hcoord_le u hu b)))
  let B : ℝ := η * ‖u‖ + (4 * η / (1 - 4 * η)) * ‖u - uPrev‖
  have hq_ratio : ∀ b : A, |Real.log (q' b / q b)| ≤ B := by
    intro b
    have h1 : |Real.log (weightFn c (η * (U + u) b) / weightFn c (η * U b))| ≤ η * ‖u‖ := by
      calc
        |Real.log (weightFn c (η * (U + u) b) / weightFn c (η * U b))|
          ≤ |η * (U + u) b - η * U b| := abs_log_weightFn_div_le hc _ _
        _ = η * |u b| := by
            rw [Pi.add_apply, mul_add, add_sub_cancel_left, abs_mul, abs_of_pos hη0]
        _ ≤ η * ‖u‖ := mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u b) hη0.le
    have h2 : |Real.log ((1 + 4 * η * u b) / (1 + 4 * η * uPrev b))| ≤
        (4 * η / (1 - 4 * η)) * ‖u - uPrev‖ := by
      let g : ℝ → ℝ := fun s ↦ Real.log (1 + 4 * η * s)
      have hd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt g (4 * η / (1 + 4 * η * s))
          (Set.Icc (-1 : ℝ) 1) s := by
        intro s hs
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 4 * η * t) (4 * η) s := by
          simpa using ((hasDerivAt_id s).const_mul (4 * η)).const_add 1
        have hpos : 0 < 1 + 4 * η * s := lt_of_lt_of_le h14η (hcorr_low s (abs_le.mpr hs))
        simpa [g, mul_comm] using (hlin.log hpos.ne').hasDerivWithinAt
      have hn : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          ‖4 * η / (1 + 4 * η * s)‖ ≤ 4 * η / (1 - 4 * η) := by
        intro s hs
        have hlow : 1 - 4 * η ≤ 1 + 4 * η * s := hcorr_low s (abs_le.mpr hs)
        have hpos : 0 < 1 + 4 * η * s := lt_of_lt_of_le h14η hlow
        rw [Real.norm_of_nonneg (div_nonneg (by positivity) hpos.le)]
        exact div_le_div_of_nonneg_left (by positivity) h14η hlow
      have hu_mem : u b ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hcoord_le u hu b)
      have huPrev_mem : uPrev b ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hcoord_le uPrev huPrev b)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) hd hn (convex_Icc (-1) 1) huPrev_mem hu_mem
      have hpos_u : 0 < 1 + 4 * η * u b := lt_of_lt_of_le h14η (hcorr_low _ (hcoord_le u hu b))
      have hpos_uP : 0 < 1 + 4 * η * uPrev b :=
        lt_of_lt_of_le h14η (hcorr_low _ (hcoord_le uPrev huPrev b))
      rw [Real.log_div hpos_u.ne' hpos_uP.ne']
      calc
        |Real.log (1 + 4 * η * u b) - Real.log (1 + 4 * η * uPrev b)|
          ≤ (4 * η / (1 - 4 * η)) * |u b - uPrev b| := by simpa [g, Real.norm_eq_abs] using hmvt
        _ ≤ (4 * η / (1 - 4 * η)) * ‖u - uPrev‖ := mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - uPrev) b) (by positivity)
    have hq_mul : q' b / q b =
        (weightFn c (η * (U + u) b) / weightFn c (η * U b)) *
          ((1 + 4 * η * u b) / (1 + 4 * η * uPrev b)) := by
      dsimp [q, q']
      rw [mul_div_mul_comm]
    rw [hq_mul, Real.log_mul (div_pos (weightFn_pos hc_pos _) (weightFn_pos hc_pos _)).ne'
      (div_pos (lt_of_lt_of_le h14η (hcorr_low _ (hcoord_le u hu b)))
        (lt_of_lt_of_le h14η (hcorr_low _ (hcoord_le uPrev huPrev b)))).ne']
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hQ_pos : 0 < ∑ b, q b := Finset.sum_pos (fun b _ ↦ hq_pos b) Finset.univ_nonempty
  have hQ'_pos : 0 < ∑ b, q' b := Finset.sum_pos (fun b _ ↦ hq'_pos b) Finset.univ_nonempty
  have hQ_ratio : |Real.log ((∑ b, q' b) / (∑ b, q b))| ≤ B := by
    have hupper : (∑ b, q' b) / (∑ b, q b) ≤ Real.exp B := by
      rw [div_le_iff₀ hQ_pos, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hb : q' b ≤ Real.exp B * q b := by
        rw [← div_le_iff₀ (hq_pos b), ← Real.exp_log (div_pos (hq'_pos b) (hq_pos b))]
        exact Real.exp_le_exp.mpr (abs_le.mp (hq_ratio b)).2
      exact hb
    have hlower : Real.exp (-B) ≤ (∑ b, q' b) / (∑ b, q b) := by
      rw [le_div_iff₀ hQ_pos, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hb : Real.exp (-B) * q b ≤ q' b := by
        rw [← le_div_iff₀ (hq_pos b), ← Real.exp_log (div_pos (hq'_pos b) (hq_pos b))]
        exact Real.exp_le_exp.mpr (abs_le.mp (hq_ratio b)).1
      exact hb
    exact abs_le.mpr ⟨(Real.le_log_iff_exp_le (div_pos hQ'_pos hQ_pos)).mpr hlower,
      (Real.log_le_iff_le_exp (div_pos hQ'_pos hQ_pos)).mpr hupper⟩
  have hx_eq : (mormResponse c η (U + u) u).weights a / (mormResponse c η U uPrev).weights a =
      (q' a / q a) / ((∑ b, q' b) / (∑ b, q b)) := by
    rw [weights_mormResponse_eq hc_pos hη0.le hη8 hu a,
      weights_mormResponse_eq hc_pos hη0.le hη8 huPrev a]
    dsimp [q, q']
    field_simp [hQ_pos.ne', hQ'_pos.ne', (hq_pos a).ne']
  rw [hx_eq, Real.log_div (div_pos (hq'_pos a) (hq_pos a)).ne' (div_pos hQ'_pos hQ_pos).ne']
  calc
    |Real.log (q' a / q a) - Real.log ((∑ b, q' b) / (∑ b, q b))|
      = |Real.log (q' a / q a) + -Real.log ((∑ b, q' b) / (∑ b, q b))| := by rw [sub_eq_add_neg]
    _ ≤ |Real.log (q' a / q a)| + |-Real.log ((∑ b, q' b) / (∑ b, q b))| := abs_add_le _ _
    _ = |Real.log (q' a / q a)| + |Real.log ((∑ b, q' b) / (∑ b, q b))| := by rw [abs_neg]
    _ ≤ B + B := add_le_add (hq_ratio a) hQ_ratio
    _ = 2 * η * ‖u‖ + (8 * η / (1 - 4 * η)) * ‖u - uPrev‖ := by dsimp [B]; ring

/-- When $0 < \eta \le 1/32$, consecutive strategy weights satisfy
$\vec{x}'[a] / \vec{x}[a] \in [1/2, 2]$. -/
theorem mormResponse_ratio_mem_Icc {c η : ℝ} (hc : 2 ≤ c) (hη0 : 0 < η) (hη32 : η ≤ 1 / 32)
    {A : Type*} [Fintype A] [Nonempty A] (U : A → ℝ) {uPrev u : A → ℝ}
    (huPrev : ‖uPrev‖ ≤ 1) (hu : ‖u‖ ≤ 1) (a : A) :
    (mormResponse c η (U + u) u).weights a / (mormResponse c η U uPrev).weights a ∈
      Set.Icc (1 / 2 : ℝ) 2 := by
  have hη16 : η ≤ 1 / 16 := by linarith
  have hη8 : η ≤ 1 / 8 := by linarith
  have hc_pos : 0 < c := by linarith
  have hlog := abs_log_mormResponse_div_le hc hη0 hη16 U huPrev hu a
  have hdiff : ‖u - uPrev‖ ≤ 2 :=
    (norm_sub_le u uPrev).trans (by linarith)
  have h14η : 7 / 8 ≤ 1 - 4 * η := by linarith
  have hB_le : 2 * η * ‖u‖ + (8 * η / (1 - 4 * η)) * ‖u - uPrev‖ ≤ Real.log 2 := by
    have h1 : 2 * η * ‖u‖ ≤ 2 * (1 / 32) * 1 := by gcongr
    have h2 : (8 * η / (1 - 4 * η)) * ‖u - uPrev‖ ≤ (8 * (1 / 32) / (7 / 8)) * 2 := by
      gcongr
    have h71 : (71 / 112 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    linarith
  have habs : |Real.log ((mormResponse c η (U + u) u).weights a /
      (mormResponse c η U uPrev).weights a)| ≤ Real.log 2 := hlog.trans hB_le
  have hx_pos := weights_mormResponse_pos hc_pos (U := U + u) hη0.le hη8 hu a
  have hxP_pos := weights_mormResponse_pos hc_pos (U := U) hη0.le hη8 huPrev a
  have hdiv_pos : 0 < (mormResponse c η (U + u) u).weights a /
      (mormResponse c η U uPrev).weights a := div_pos hx_pos hxP_pos
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  refine ⟨?_, ?_⟩
  · rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num]
    exact (Real.le_log_iff_exp_le hdiv_pos).mp hlo
  · rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log zero_lt_two]]
    exact (Real.log_le_iff_le_exp hdiv_pos).mp hhi

/-- Trajectory-level multiplicative stability of consecutive strategies $\vec{x}^{(t+1)}[a] /
\vec{x}^{(t)}[a]$ under fixed-rate MORM ($0 < \eta \le 1/16$) against any sequence of utility
vectors in $[0, 1]^A$. -/
theorem abs_log_openLoopStrategy_div_le {c η : ℝ} (hc : 2 ≤ c) (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    {A : Type*} [Fintype A] [Nonempty A] {ν : ℕ → A → ℝ}
    (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t) (a : A) :
    |Real.log ((openLoopStrategy c η ν (t + 1)).weights a /
        (openLoopStrategy c η ν t).weights a)| ≤
      2 * η * ‖openLoopCenteredUtil c η ν t‖ +
        (8 * η / (1 - 4 * η)) * ‖openLoopCenteredUtil c η ν t -
          openLoopCenteredUtil c η ν (t - 1)‖ := by
  rw [openLoopStrategy_def c η ν (t + 1), openLoopStrategy_def c η ν t,
    Nat.add_sub_cancel, openLoopCumUtil_succ c η ν ht]
  exact abs_log_mormResponse_div_le hc hη0 hη16 _
    (norm_openLoopCenteredUtil_le_one c η hν (t - 1))
    (norm_openLoopCenteredUtil_le_one c η hν t) a

/-- Trajectory-level ratio bound $\vec{x}^{(t+1)}[a] / \vec{x}^{(t)}[a] \in [1 / 2, 2]$ under
fixed-rate MORM with $0 < \eta \le 1 / 32$. -/
theorem openLoopStrategy_ratio_mem_Icc {c η : ℝ} (hc : 2 ≤ c) (hη0 : 0 < η) (hη32 : η ≤ 1 / 32)
    {A : Type*} [Fintype A] [Nonempty A] {ν : ℕ → A → ℝ}
    (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t) (a : A) :
    (openLoopStrategy c η ν (t + 1)).weights a / (openLoopStrategy c η ν t).weights a ∈
      Set.Icc (1 / 2 : ℝ) 2 := by
  rw [openLoopStrategy_def c η ν (t + 1), openLoopStrategy_def c η ν t,
    Nat.add_sub_cancel, openLoopCumUtil_succ c η ν ht]
  exact mormResponse_ratio_mem_Icc hc hη0 hη32 _
    (norm_openLoopCenteredUtil_le_one c η hν (t - 1))
    (norm_openLoopCenteredUtil_le_one c η hν t) a

end MultiplicativeStability

/-! ### Weighted Hessian Curvature and Directional Second-Derivative Bounds -/

section WeightedCurvature

/-- One-sided logarithmic derivative of $a_c(z)$ along velocity $d$, taking the left branch when
$z < 0$ or ($z = 0$ and $d < 0$) and the right branch otherwise. -/
noncomputable def dirWeightLogDeriv (c z d : ℝ) : ℝ :=
  if z < 0 ∨ (z = 0 ∧ d < 0) then (1 - z / c)⁻¹ else (c - 2) / (c + z)

/-- Definitional equation for `dirWeightLogDeriv`. -/
theorem dirWeightLogDeriv_def (c z d : ℝ) :
    dirWeightLogDeriv c z d =
      if z < 0 ∨ (z = 0 ∧ d < 0) then (1 - z / c)⁻¹ else (c - 2) / (c + z) := by
  rfl

/-- Agreement `dirWeightLogDeriv c z d = weightLogDeriv c z` at every nonzero coordinate
$z \ne 0$. -/
theorem dirWeightLogDeriv_eq_weightLogDeriv_of_ne_zero (c : ℝ) {z : ℝ} (hz : z ≠ 0) (d : ℝ) :
    dirWeightLogDeriv c z d = weightLogDeriv c z := by
  rw [dirWeightLogDeriv_def]
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Or.inl hlt)).elim, weightLogDeriv_of_nonpos hlt.le]
  · rw [ite_eq_right_iff.mpr fun h ↦ by rcases h with h | ⟨h0, _⟩ <;> linarith,
      weightLogDeriv_of_pos hgt]

/-- Uniform bounds $0 \le \mathrm{dirWeightLogDeriv}\,c\,z\,d \le 1$ when $c \ge 2$. -/
theorem dirWeightLogDeriv_nonneg_le_one {c : ℝ} (hc : 2 ≤ c) (z d : ℝ) :
    0 ≤ dirWeightLogDeriv c z d ∧ dirWeightLogDeriv c z d ≤ 1 := by
  have hc_pos : 0 < c := by linarith
  rw [dirWeightLogDeriv_def]
  split_ifs with h
  · have hz : z ≤ 0 := by rcases h with h | ⟨rfl, _⟩ <;> linarith
    have h1 : 1 ≤ 1 - z / c := by
      have hzc : z / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hc_pos.le
      linarith
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ h1⟩
  · push Not at h
    have hz : 0 ≤ z := h.1
    have hcz : 0 < c + z := by linarith
    refine ⟨div_nonneg (by linarith) hcz.le, ?_⟩
    rw [div_le_one hcz]
    linarith

/-- Right derivative of $t \mapsto a_c(z + t d)$ at $t = 0$ within $(0, \infty)$. -/
theorem hasDerivWithinAt_weightFn_line {c : ℝ} (hc : 0 < c) (z d : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ weightFn c (z + t * d))
      (weightFn c z * dirWeightLogDeriv c z d * d) (Set.Ioi 0) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ z + t * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add z
  by_cases hcond : z < 0 ∨ (z = 0 ∧ d < 0)
  · have hdir : dirWeightLogDeriv c z d = (1 - z / c)⁻¹ :=
      ite_eq_left_iff.mpr fun h ↦ (h hcond).elim
    rw [hdir]
    have hz0 : z ≤ 0 := by rcases hcond with h | ⟨rfl, _⟩ <;> linarith
    rcases hcond with hz | ⟨rfl, hd⟩
    · have hderiv0 := (hasDerivWithinAt_weightFn_Iic hc hz0).hasDerivAt (Iic_mem_nhds hz)
      simpa only [Function.comp_def, mul_assoc] using
        (hderiv0.comp_of_eq 0 hlin (by simp)).hasDerivWithinAt
    · have hmaps : Set.MapsTo (fun t : ℝ ↦ 0 + t * d) (Set.Ioi 0) (Set.Iic 0) :=
        fun t ht ↦ by simp only [zero_add, Set.mem_Iic]; exact (mul_neg_of_pos_of_neg ht hd).le
      have hcomp := (hasDerivWithinAt_weightFn_Iic hc le_rfl).comp_of_eq 0
        hlin.hasDerivWithinAt hmaps (by simp)
      simpa only [Function.comp_def, mul_assoc] using hcomp
  · have hdir : dirWeightLogDeriv c z d = (c - 2) / (c + z) :=
      ite_eq_right_iff.mpr fun h ↦ (hcond h).elim
    rw [hdir]
    push Not at hcond
    have hz0 : 0 ≤ z := hcond.1
    rcases hz0.lt_or_eq with hz | rfl
    · have hderiv0 := (hasDerivWithinAt_weightFn_Ici hc hz0).hasDerivAt (Ici_mem_nhds hz)
      simpa only [Function.comp_def, mul_assoc] using
        (hderiv0.comp_of_eq 0 hlin (by simp)).hasDerivWithinAt
    · have hd0 : 0 ≤ d := hcond.2 rfl
      have hmaps : Set.MapsTo (fun t : ℝ ↦ 0 + t * d) (Set.Ioi 0) (Set.Ici 0) :=
        fun t ht ↦ by simp only [zero_add, Set.mem_Ici]; exact mul_nonneg ht.le hd0
      have hcomp := (hasDerivWithinAt_weightFn_Ici hc le_rfl).comp_of_eq 0
        hlin.hasDerivWithinAt hmaps (by simp)
      simpa only [Function.comp_def, mul_assoc] using hcomp

/-- Directional right second derivative of `potential c` along $t \mapsto U + t v$ at $t = 0$. -/
noncomputable def lineRightSecondDeriv (c : ℝ) {A : Type*} [Fintype A] (U v : A → ℝ) : ℝ :=
  ∑ a, gradPotential c U a * dirWeightLogDeriv c (U a) (v a) * v a ^ 2 -
    ((c - 2) / potential c U) * (∑ a, gradPotential c U a * v a) ^ 2

/-- Definitional equation for `lineRightSecondDeriv`. -/
theorem lineRightSecondDeriv_def (c : ℝ) {A : Type*} [Fintype A] (U v : A → ℝ) :
    lineRightSecondDeriv c U v =
      ∑ a, gradPotential c U a * dirWeightLogDeriv c (U a) (v a) * v a ^ 2 -
        ((c - 2) / potential c U) * (∑ a, gradPotential c U a * v a) ^ 2 := by
  rfl

/-- Pointwise weighted curvature bounds
$0 \le \mathrm{lineRightSecondDeriv}\,c\,U\,v \le \sum_a \partial_a \Psi(U) v_a^2$ for all
$c \ge 2$, nonempty $A$, and $U, v \in \mathbb{R}^A$. -/
theorem lineRightSecondDeriv_nonneg_le {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A] [Nonempty A]
    (U v : A → ℝ) :
    0 ≤ lineRightSecondDeriv c U v ∧
      lineRightSecondDeriv c U v ≤ ∑ a, gradPotential c U a * v a ^ 2 := by
  have hc1 : 1 < c := by linarith
  have hc_pos : 0 < c := by linarith
  have hpot_pos : 0 < potential c U := potential_pos hc1 U
  have hupper : lineRightSecondDeriv c U v ≤ ∑ a, gradPotential c U a * v a ^ 2 := by
    rw [lineRightSecondDeriv_def]
    have hdiag :
        ∑ a, gradPotential c U a * dirWeightLogDeriv c (U a) (v a) * v a ^ 2 ≤
          ∑ a, gradPotential c U a * v a ^ 2 := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hle := (dirWeightLogDeriv_nonneg_le_one hc (U a) (v a)).2
      have hnn : 0 ≤ gradPotential c U a * v a ^ 2 :=
        mul_nonneg (gradPotential_pos hc1 U a).le (sq_nonneg _)
      calc
        gradPotential c U a * dirWeightLogDeriv c (U a) (v a) * v a ^ 2
          = dirWeightLogDeriv c (U a) (v a) * (gradPotential c U a * v a ^ 2) := by ring
        _ ≤ 1 * (gradPotential c U a * v a ^ 2) := mul_le_mul_of_nonneg_right hle hnn
        _ = gradPotential c U a * v a ^ 2 := one_mul _
    have hrank1 : 0 ≤ ((c - 2) / potential c U) * (∑ a, gradPotential c U a * v a) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) hpot_pos.le) (sq_nonneg _)
    linarith
  refine ⟨?_, hupper⟩
  rw [lineRightSecondDeriv_def]
  rcases eq_or_lt_of_le hc with rfl | hc2
  · simp only [sub_self, zero_div, zero_mul, sub_zero]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg
      (mul_nonneg (gradPotential_pos hc1 U a).le (dirWeightLogDeriv_nonneg_le_one hc _ _).1)
      (sq_nonneg _)
  · have hc2_pos : 0 < c - 2 := sub_pos.mpr hc2
    let p : A → ℝ := fun a ↦
      Real.sqrt (c / (c - 2) * (potential c U / c) ^ (2 - c) *
        scalarPotential (U a / c) ^ (c - 1))
    let q : A → ℝ := fun a ↦
      Real.sqrt (gradPotential c U a * dirWeightLogDeriv c (U a) (v a)) * |v a|
    have hp_sq : ∀ a : A, p a ^ 2 =
        c / (c - 2) * (potential c U / c) ^ (2 - c) * scalarPotential (U a / c) ^ (c - 1) :=
      fun a ↦ Real.sq_sqrt (by positivity [scalarPotential_pos (U a / c)])
    have hq_sq : ∀ a : A, q a ^ 2 =
        gradPotential c U a * dirWeightLogDeriv c (U a) (v a) * v a ^ 2 := by
      intro a
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (gradPotential_pos hc1 U a).le
        (dirWeightLogDeriv_nonneg_le_one hc _ _).1), sq_abs]
    have hpq_abs : ∀ a : A, |gradPotential c U a * v a| ≤ p a * q a := by
      intro a
      have hdom : gradPotential c U a ≤
          c / (c - 2) * (potential c U / c) ^ (2 - c) * scalarPotential (U a / c) ^ (c - 1) *
            dirWeightLogDeriv c (U a) (v a) := by
        rw [gradPotential_def, dirWeightLogDeriv_def]
        split_ifs with hcond
        · have hz0 : U a / c ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by rcases hcond with h | ⟨h0, _⟩ <;> linarith) hc_pos.le
          have h1z : 0 < 1 - U a / c := by linarith
          rw [weightFn_of_nonpos (by rcases hcond with h | ⟨h0, _⟩ <;> linarith),
            scalarPotential_of_nonpos hz0]
          have hpow_eq : ((1 - U a / c)⁻¹) ^ (c - 1) * (1 - U a / c)⁻¹ = (1 - U a / c) ^ (-c) := by
            rw [Real.inv_rpow h1z.le, ← Real.rpow_neg h1z.le, ← Real.rpow_neg_one,
              ← Real.rpow_add h1z]
            congr 1
            ring
          calc
            (potential c U / c) ^ (2 - c) * (1 - U a / c) ^ (-c)
              = 1 * ((potential c U / c) ^ (2 - c) *
                  (((1 - U a / c)⁻¹) ^ (c - 1) * (1 - U a / c)⁻¹)) := by rw [hpow_eq, one_mul]
            _ ≤ (c / (c - 2)) * ((potential c U / c) ^ (2 - c) *
                  (((1 - U a / c)⁻¹) ^ (c - 1) * (1 - U a / c)⁻¹)) := by
                gcongr; rw [le_div_iff₀ hc2_pos]; linarith
            _ = c / (c - 2) * (potential c U / c) ^ (2 - c) *
                  ((1 - U a / c)⁻¹) ^ (c - 1) * (1 - U a / c)⁻¹ := by ring
        · push Not at hcond
          have hz0 : 0 ≤ U a := hcond.1
          have hcz : 0 < c + U a := by linarith
          have h1z : 0 < 1 + U a / c := by positivity
          rw [weightFn_of_nonneg hz0, scalarPotential_of_nonneg (div_nonneg hz0 hc_pos.le)]
          have hsimp : c / (c - 2) * (potential c U / c) ^ (2 - c) *
              (1 + U a / c) ^ (c - 1) * ((c - 2) / (c + U a)) =
              (potential c U / c) ^ (2 - c) * (1 + U a / c) ^ (c - 2) := by
            rw [show c - 1 = (c - 2) + 1 by ring, Real.rpow_add h1z, Real.rpow_one]
            field_simp [hc_pos.ne', hc2_pos.ne', hcz.ne']
          rw [hsimp]
      have hsq : |gradPotential c U a * v a| ^ 2 ≤ (p a * q a) ^ 2 := by
        rw [sq_abs, mul_pow (p a) (q a), hp_sq a, hq_sq a]
        calc
          (gradPotential c U a * v a) ^ 2
            = gradPotential c U a * (gradPotential c U a * v a ^ 2) := by ring
          _ ≤ (c / (c - 2) * (potential c U / c) ^ (2 - c) * scalarPotential (U a / c) ^ (c - 1) *
                dirWeightLogDeriv c (U a) (v a)) * (gradPotential c U a * v a ^ 2) :=
              mul_le_mul_of_nonneg_right hdom
                (mul_nonneg (gradPotential_pos hc1 U a).le (sq_nonneg _))
          _ = (c / (c - 2) * (potential c U / c) ^ (2 - c) * scalarPotential (U a / c) ^ (c - 1)) *
                (gradPotential c U a * dirWeightLogDeriv c (U a) (v a) * v a ^ 2) := by ring
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))).2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
    simp_rw [hp_sq, hq_sq] at hcs
    have hp_sum :
        ∑ a, c / (c - 2) * (potential c U / c) ^ (2 - c) * scalarPotential (U a / c) ^ (c - 1) =
          potential c U / (c - 2) := by
      rw [← Finset.mul_sum]
      have hpsi_c_pos : 0 < potential c U / c := div_pos hpot_pos hc_pos
      have hsum_nn : 0 ≤ ∑ a, scalarPotential (U a / c) ^ (c - 1) :=
        Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (scalarPotential_pos _).le _
      have hsum_eq : ∑ a, scalarPotential (U a / c) ^ (c - 1) = (potential c U / c) ^ (c - 1) := by
        rw [potential_def, mul_div_cancel_left₀ _ hc_pos.ne']
        simp only [one_div]
        exact (Real.rpow_inv_rpow hsum_nn (sub_pos.mpr hc1).ne').symm
      rw [hsum_eq, mul_assoc, ← Real.rpow_add hpsi_c_pos, show 2 - c + (c - 1) = 1 by ring,
        Real.rpow_one]
      field_simp [hc_pos.ne', hc2_pos.ne']
    rw [hp_sum] at hcs
    have hsq_sum : (∑ a, gradPotential c U a * v a) ^ 2 ≤ (∑ a, p a * q a) ^ 2 := by
      have habs_le : |∑ a, gradPotential c U a * v a| ≤ ∑ a, p a * q a :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ hpq_abs a)
      exact sq_le_sq.mpr (habs_le.trans (le_abs_self _))
    have hmul : ((c - 2) / potential c U) * (∑ a, gradPotential c U a * v a) ^ 2 ≤
        ∑ a, gradPotential c U a * dirWeightLogDeriv c (U a) (v a) * v a ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hsq_sum.trans hcs)
        (div_nonneg hc2_pos.le hpot_pos.le)
      have hcancel : ((c - 2) / potential c U) * (potential c U / (c - 2)) = 1 := by
        field_simp [hpot_pos.ne', hc2_pos.ne']
      rwa [← mul_assoc, hcancel, one_mul] at h1
    linarith

/-- Right derivative along $t \mapsto U + t v$ of the directional first derivative
$\theta \mapsto \sum_a \partial_a \Psi(U + \theta v) v_a$. -/
theorem hasDerivWithinAt_potential_line_deriv {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A]
    [Nonempty A] (U v : A → ℝ) (θ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ ∑ a, gradPotential c (U + t • v) a * v a)
      (lineRightSecondDeriv c (U + θ • v) v) (Set.Ioi θ) θ := by
  have hc_pos : 0 < c := by linarith
  let φ : ℝ → ℝ := fun t ↦ potential c (U + t • v)
  let φ' : ℝ → ℝ := fun t ↦ ∑ a, gradPotential c (U + t • v) a * v a
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ hasDerivAt_potential_line hc U v t
  have hpot_pos : 0 < φ θ := potential_pos hc (U + θ • v)
  have hq : HasDerivWithinAt (fun t : ℝ ↦ (φ t / c) ^ (2 - c))
      ((2 - c) * (φ θ / c) ^ (1 - c) * (φ' θ / c)) (Set.Ioi θ) θ := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ φ t / c) (φ' θ / c) θ := (hφ θ).div_const c
    have hr := (Real.hasDerivAt_rpow_const (x := φ θ / c) (p := 2 - c)
      (Or.inl (div_pos hpot_pos hc_pos).ne')).comp θ hdiv
    rw [show 2 - c - 1 = 1 - c by ring] at hr
    exact hr.hasDerivWithinAt
  have hterm : ∀ a : A,
      HasDerivWithinAt (fun t : ℝ ↦ gradPotential c (U + t • v) a * v a)
        (gradPotential c (U + θ • v) a * dirWeightLogDeriv c ((U + θ • v) a) (v a) * v a ^ 2 -
          ((c - 2) / φ θ) * (gradPotential c (U + θ • v) a * v a) * φ' θ) (Set.Ioi θ) θ := by
    intro a
    have hw0 := hasDerivWithinAt_weightFn_line hc_pos ((U + θ • v) a) (v a)
    have hsub : HasDerivWithinAt (fun t : ℝ ↦ t - θ) 1 (Set.Ioi θ) θ :=
      ((hasDerivAt_id θ).sub_const θ).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun t : ℝ ↦ t - θ) (Set.Ioi θ) (Set.Ioi 0) :=
      fun t ht ↦ sub_pos.mpr ht.out
    have hw : HasDerivWithinAt (fun t : ℝ ↦ weightFn c ((U + t • v) a))
        (weightFn c ((U + θ • v) a) * dirWeightLogDeriv c ((U + θ • v) a) (v a) * v a)
        (Set.Ioi θ) θ := by
      have hcomp := hw0.comp_of_eq θ hsub hmaps (by simp)
      rw [mul_one] at hcomp
      refine hcomp.congr (fun t _ ↦ ?_) (by simp)
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf
    have hmul := (hq.mul hw).mul_const (v a)
    convert hmul using 1
    · ext t
      simp [gradPotential_def, φ]
    · simp only [φ, gradPotential_def]
      have hpow_id : (potential c (U + θ • v) / c) ^ (1 - c) =
          (potential c (U + θ • v) / c) ^ (2 - c) * (c / potential c (U + θ • v)) := by
        have hpos_ratio : 0 < potential c (U + θ • v) / c := div_pos hpot_pos hc_pos
        rw [show (1 - c : ℝ) = (2 - c) + (-1) by ring, Real.rpow_add hpos_ratio,
          Real.rpow_neg_one, inv_div]
      rw [hpow_id]
      field_simp [hc_pos.ne', hpot_pos.ne']
      ring
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm a
  have hsum_eq :
      (∑ a, (gradPotential c (U + θ • v) a * dirWeightLogDeriv c ((U + θ • v) a) (v a) * v a ^ 2 -
        ((c - 2) / φ θ) * (gradPotential c (U + θ • v) a * v a) * φ' θ)) =
      lineRightSecondDeriv c (U + θ • v) v := by
    rw [lineRightSecondDeriv_def, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [φ', φ]
    ring
  exact hsum_eq ▸ hsum

/-- Weighted Loewner-order Hessian bounds $0 \le \vec{v}^\top \nabla^2 \Psi(\vec{U}) \vec{v} \le
\sum_a \partial_a \Psi(\vec{U}) \vec{v}[a]^2$ at every input $\vec{U}$ where the Fréchet Hessian
exists. -/
theorem hessian_potential_nonneg_le {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A] [Nonempty A]
    {U : A → ℝ} {H : (A → ℝ) →L[ℝ] (A → ℝ) →L[ℝ] ℝ}
    (hH : HasFDerivAt (fderiv ℝ (potential c)) H U) (v : A → ℝ) :
    0 ≤ H v v ∧ H v v ≤ ∑ a, gradPotential c U a * v a ^ 2 := by
  have hc1 : 1 < c := by linarith
  have hfderiv : fderiv ℝ (potential c) = gradPotentialLinear c :=
    funext fun (V : A → ℝ) ↦ fderiv_potential hc1 V
  rw [hfderiv] at hH
  have hline : HasDerivAt (fun t : ℝ ↦ U + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add U
  have hH0 : HasFDerivAt (gradPotentialLinear c) H (U + (0 : ℝ) • v) := by
    simpa using hH
  have h1 : HasDerivAt (fun t : ℝ ↦ gradPotentialLinear c (U + t • v)) (H v) 0 := by
    simpa only [Function.comp_def] using hH0.comp_hasDerivAt 0 hline
  have heval : HasDerivAt (fun t : ℝ ↦ (gradPotentialLinear c (U + t • v)) v) (H v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
  have hleft :
      HasDerivWithinAt (fun t : ℝ ↦ ∑ a, gradPotential c (U + t • v) a * v a) (H v v)
        (Set.Ioi 0) 0 := by
    simpa only [gradPotentialLinear_apply] using heval.hasDerivWithinAt
  have hright :
      HasDerivWithinAt (fun t : ℝ ↦ ∑ a, gradPotential c (U + t • v) a * v a)
        (lineRightSecondDeriv c U v) (Set.Ioi 0) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivWithinAt_potential_line_deriv hc1 U v 0
  have heq : H v v = lineRightSecondDeriv c U v := by
    simpa using congr_arg (fun L ↦ L 1) ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hleft hright)
  rw [heq]
  exact lineRightSecondDeriv_nonneg_le hc U v

/-- Existence of the Fréchet Hessian of `potential c` at every point $\vec{U}$ with no zero
coordinates ($\forall a, \vec{U}[a] \ne 0$). -/
theorem differentiableAt_fderiv_potential_of_forall_ne_zero {c : ℝ} (hc : 1 < c)
    {A : Type*} [Fintype A] [Nonempty A] {U : A → ℝ} (hU : ∀ a, U a ≠ 0) :
    DifferentiableAt ℝ (fderiv ℝ (potential c)) U := by
  have hc_pos : 0 < c := by linarith
  have hfderiv : fderiv ℝ (potential c (A := A)) = gradPotentialLinear c :=
    funext fun V ↦ fderiv_potential hc V
  rw [hfderiv]
  have hpot_pos : 0 < potential c U / c := div_pos (potential_pos hc U) hc_pos
  have hfactor : DifferentiableAt ℝ (fun V : A → ℝ ↦ (potential c V / c) ^ (2 - c)) U := by
    have hdiv : DifferentiableAt ℝ (fun V : A → ℝ ↦ potential c V / c) U := by
      simpa [div_eq_mul_inv] using (hasFDerivAt_potential hc U).differentiableAt.mul_const c⁻¹
    exact ((Real.hasDerivAt_rpow_const (x := potential c U / c) (p := 2 - c)
      (Or.inl hpot_pos.ne')).differentiableAt).comp U hdiv
  have hgp : ∀ a : A, DifferentiableAt ℝ (fun V : A → ℝ ↦ gradPotential c V a) U := by
    intro a
    have hw : DifferentiableAt ℝ (fun V : A → ℝ ↦ weightFn c (V a)) U :=
      (hasDerivAt_weightFn_of_ne_zero hc_pos (hU a)).differentiableAt.comp U
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a).differentiableAt
    simpa only [gradPotential_def] using hfactor.fun_mul hw
  rw [funext (gradPotentialLinear_def c)]
  exact DifferentiableAt.fun_sum (u := Finset.univ) fun a _ ↦
    (hgp a).smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a)

/-- Helper: two-sided directional second derivative along $t \mapsto U + t v$ at every $s \in
\mathbb{R}$ where no moving coordinate crosses zero. -/
private lemma hasDerivAt_potential_line_deriv_of_no_crossing {c : ℝ} (hc : 1 < c)
    {A : Type*} [Fintype A] [Nonempty A] (U v : A → ℝ) {s : ℝ}
    (hs : ∀ a : A, v a ≠ 0 → U a + s * v a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun r : ℝ ↦ potential c (U + r • v)) t)
      (lineRightSecondDeriv c (U + s • v) v) s := by
  have hc_pos : 0 < c := by linarith
  let φ : ℝ → ℝ := fun t ↦ potential c (U + t • v)
  let φ' : ℝ → ℝ := fun t ↦ ∑ a, gradPotential c (U + t • v) a * v a
  have hφ_eq : deriv φ = φ' := funext fun t ↦ (hasDerivAt_potential_line hc U v t).deriv
  rw [show (fun t : ℝ ↦ deriv (fun r : ℝ ↦ potential c (U + r • v)) t) = φ' from hφ_eq]
  have hpot_pos : 0 < φ s := potential_pos hc (U + s • v)
  have hq : HasDerivAt (fun t : ℝ ↦ (φ t / c) ^ (2 - c))
      ((2 - c) * (φ s / c) ^ (1 - c) * (φ' s / c)) s := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ φ t / c) (φ' s / c) s :=
      (hasDerivAt_potential_line hc U v s).div_const c
    have hr := (Real.hasDerivAt_rpow_const (x := φ s / c) (p := 2 - c)
      (Or.inl (div_pos hpot_pos hc_pos).ne')).comp s hdiv
    rwa [show 2 - c - 1 = 1 - c by ring] at hr
  have hterm : ∀ a : A,
      HasDerivAt (fun t : ℝ ↦ gradPotential c (U + t • v) a * v a)
        (gradPotential c (U + s • v) a * dirWeightLogDeriv c ((U + s • v) a) (v a) * v a ^ 2 -
          ((c - 2) / φ s) * (gradPotential c (U + s • v) a * v a) * φ' s) s := by
    intro a
    by_cases hva : v a = 0
    · have hzero_fn : (fun t : ℝ ↦ gradPotential c (U + t • v) a * v a) = fun _ ↦ 0 := by
        ext t; simp [hva]
      have hzero_val :
          gradPotential c (U + s • v) a * dirWeightLogDeriv c ((U + s • v) a) (v a) * v a ^ 2 -
            ((c - 2) / φ s) * (gradPotential c (U + s • v) a * v a) * φ' s = 0 := by
        simp [hva]
      rw [hzero_fn, hzero_val]
      exact hasDerivAt_const s 0
    · have hnz : (U + s • v) a ≠ 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs a hva
      have hlin : HasDerivAt (fun t : ℝ ↦ (U + t • v) a) (v a) s := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          ((hasDerivAt_id s).mul_const (v a)).const_add (U a)
      have hw : HasDerivAt (fun t : ℝ ↦ weightFn c ((U + t • v) a))
          (weightFn c ((U + s • v) a) * dirWeightLogDeriv c ((U + s • v) a) (v a) * v a) s := by
        rw [dirWeightLogDeriv_eq_weightLogDeriv_of_ne_zero c hnz (v a)]
        simpa only [Function.comp_def, mul_assoc] using
          (hasDerivAt_weightFn_of_ne_zero hc_pos hnz).comp s hlin
      have hmul := (hq.mul hw).mul_const (v a)
      convert hmul using 1
      · ext t; simp [gradPotential_def, φ]
      · simp only [φ, gradPotential_def]
        have hpow_id : (potential c (U + s • v) / c) ^ (1 - c) =
            (potential c (U + s • v) / c) ^ (2 - c) * (c / potential c (U + s • v)) := by
          have hpos_ratio : 0 < potential c (U + s • v) / c := div_pos hpot_pos hc_pos
          rw [show (1 - c : ℝ) = (2 - c) + (-1) by ring, Real.rpow_add hpos_ratio,
            Real.rpow_neg_one, inv_div]
        rw [hpow_id]
        field_simp [hc_pos.ne', hpot_pos.ne']
        ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm a
  have hsum_eq :
      (∑ a, (gradPotential c (U + s • v) a * dirWeightLogDeriv c ((U + s • v) a) (v a) * v a ^ 2 -
        ((c - 2) / φ s) * (gradPotential c (U + s • v) a * v a) * φ' s)) =
      lineRightSecondDeriv c (U + s • v) v := by
    rw [lineRightSecondDeriv_def, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [φ', φ]
    ring
  exact hsum_eq ▸ hsum

/-- Almost-everywhere directional second-derivative bounds along every line $s \mapsto
\Psi(\vec{U} + s \vec{v})$: for Lebesgue-almost every $s \in \mathbb{R}$,
$0 \le \frac{d^2}{ds^2} \Psi(\vec{U} + s \vec{v}) \le \sum_a \partial_a \Psi(\vec{U} + s \vec{v})
\vec{v}[a]^2$. -/
theorem ae_secondDeriv_potential_line_nonneg_le {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A]
    [Nonempty A] (U v : A → ℝ) :
    ∀ᵐ s : ℝ ∂volume,
      0 ≤ deriv (deriv (fun r : ℝ ↦ potential c (U + r • v))) s ∧
        deriv (deriv (fun r : ℝ ↦ potential c (U + r • v))) s ≤
          ∑ a, gradPotential c (U + s • v) a * v a ^ 2 := by
  classical
  have hc1 : 1 < c := by linarith
  let bad : Set ℝ := ⋃ a : A, if v a = 0 then (∅ : Set ℝ) else {-U a / v a}
  have hbad_fin : bad.Finite := by
    refine Set.finite_iUnion fun a ↦ ?_
    split_ifs
    · exact Set.finite_empty
    · exact Set.finite_singleton _
  have hbad_null : volume bad = 0 := hbad_fin.measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) hbad_null
  by_contra hnot_bad
  apply hs
  have hno_cross : ∀ a : A, v a ≠ 0 → U a + s * v a ≠ 0 := by
    intro a hva hzero
    apply hnot_bad
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (hva h).elim, Set.mem_singleton_iff]
    have h1 : s * v a = -U a := by linarith
    exact (eq_div_iff hva).mpr h1
  have hd := hasDerivAt_potential_line_deriv_of_no_crossing hc1 U v hno_cross
  rw [hd.deriv]
  exact lineRightSecondDeriv_nonneg_le hc (U + s • v) v

end WeightedCurvature

end Papers.arxiv_2609_21976
