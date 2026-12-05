module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Pointwise
   Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes",
   arXiv:2609.19023 (v1), https://arxiv.org/abs/2609.19023. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19023.ContinuousDependence
public import Papers.arxiv_2609_19023.Defs
public import Papers.arxiv_2609_19023.ExactFlow
public import Papers.arxiv_2609_19023.HomogeneousODE
public import Papers.arxiv_2609_19023.MaximumPrinciples
public import Papers.arxiv_2609_19023.NonmonotoneSchemes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Persistence of Nonmonotonicity for Two-Step Schemes under Spatial Perturbations

Formalization of Section 4.5.1 and Section 4.5.2 (`sec:nonhomogeneous-persistence`,
Equations (4.48)–(4.55) and Propositions 4.1–4.2) of Pansheng Li and Dongling Wang, *Pointwise
Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes*
(`arXiv:2609.19023`, `V8.tex`), proved under standard Lean axioms.

## Main declarations

* `csmodcn_nonhomogeneous_persistence`: Proposition 4.1 showing persistence of
  $u^3_\delta < u^2_\delta$ for the second-order convex splitting scheme (`CS-modCN`, Equations
  (4.48)–(4.50)) starting from the exact Allen--Cahn flow $u^1_\delta = u_\delta(\cdot, \tau)$.
* `stab_cnab_nonhomogeneous_persistence`, `explicit_periodic_perturbation_admissible`: Proposition
  4.2 showing persistence of $u^2_\delta < u^1_\delta$ for `stab-CN/AB` together with the explicit
  periodic perturbation $u^0_\delta(x) = \frac{1}{2} + \delta\cos x$ (Equations (4.51)–(4.55)).
-/

namespace Papers.arxiv_2609_19023

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Second-Order Convex Splitting Persistence (Proposition 4.1) -/

private noncomputable def dFcCoeff1 (v a v₀ _a₀ : ℝ) : ℝ :=
  (v ^ 2 + v * v₀ + v₀ ^ 2 + a ^ 2 + (v + v₀) * a) / 4

private noncomputable def dFcCoeff2 (_v a v₀ a₀ : ℝ) : ℝ :=
  (a ^ 2 + a * a₀ + a₀ ^ 2 + v₀ ^ 2 + v₀ * (a + a₀)) / 4

private theorem dFcCoeff1_nonneg (v a v₀ a₀ : ℝ) : 0 ≤ dFcCoeff1 v a v₀ a₀ := by
  have hid : 8 * dFcCoeff1 v a v₀ a₀ = (v + v₀ + a) ^ 2 + v ^ 2 + v₀ ^ 2 + a ^ 2 := by
    dsimp [dFcCoeff1]; ring
  have hpos : 0 ≤ (v + v₀ + a) ^ 2 + v ^ 2 + v₀ ^ 2 + a ^ 2 := by positivity
  linarith

private theorem discreteConvexDeriv_sub_eq_linear (v a v₀ a₀ : ℝ) :
    discreteConvexDeriv v a - discreteConvexDeriv v₀ a₀ =
      dFcCoeff1 v a v₀ a₀ * (v - v₀) + dFcCoeff2 v a v₀ a₀ * (a - a₀) := by
  simp only [discreteConvexDeriv_apply, dFcCoeff1, dFcCoeff2]; ring

private theorem csmodcn_step_apriori_bound {d : ℕ} {ε τ M_a M_b : ℝ}
    {B : DomainSetting d} (hε : 0 < ε) (hτ : 0 < τ)
    {u_prev u_curr u_next : EuclidSpace d → ℝ}
    (hcurr_compat : IsBoundaryCompatible B u_curr)
    (hstep : IsCSmodCNStep ε τ B u_prev u_curr u_next)
    (hcurr_bd : ∀ x ∈ B.closedDomain, |u_curr x| ≤ M_a)
    (hprev_bd : ∀ x ∈ B.closedDomain, |u_prev x| ≤ M_b)
    (hlapc_bd : ∀ x ∈ B.closedDomain, |laplacianE u_curr x| ≤ 1) :
    ∀ x ∈ B.closedDomain,
      |u_next x| ≤ (τ / 2) * ((2 / τ + 3 / ε ^ 2) * M_a + (1 / ε ^ 2) * M_b +
        (1 / (2 * ε ^ 2)) * M_a ^ 3 + 1) := by
  obtain ⟨hstep_compat, hstep_eq⟩ := hstep
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hcd_curr : ContDiff ℝ 2 u_curr := hcurr_compat.contDiff
  have hcd_next : ContDiff ℝ 2 u_next := hstep_compat.contDiff
  have hlap_avg : ∀ x : EuclidSpace d,
      laplacianE (fun y ↦ (u_next y + u_curr y) / 2) x =
        (1 / 2 : ℝ) * (laplacianE u_next x + laplacianE u_curr x) := by
    intro x
    have heq : (fun y : EuclidSpace d ↦ (u_next y + u_curr y) / 2) =
        (1 / 2 : ℝ) • (u_next + u_curr) := by ext y; simp [smul_eq_mul, div_eq_inv_mul]
    rw [heq, laplacianE_smul, laplacianE_add]
    · exact hcd_next.contDiffAt
    · exact hcd_curr.contDiffAt
    · exact (hcd_next.add hcd_curr).contDiffAt
  let M_rhs0 : ℝ := (2 / τ + 3 / ε ^ 2) * M_a + (1 / ε ^ 2) * M_b +
    (1 / (2 * ε ^ 2)) * M_a ^ 3 + 1
  have hsup := elliptic_var_sup_norm_le hstep_compat (lam := 2 / τ) (by positivity)
    (q := fun x ↦ 2 * ((u_next x) ^ 2 + u_next x * u_curr x + (u_curr x) ^ 2) / (4 * ε ^ 2))
    (M := M_rhs0)
    (fun x _ ↦ by
      have hsq : 0 ≤ (u_next x + u_curr x / 2) ^ 2 + (3 / 4 : ℝ) * (u_curr x) ^ 2 := by
        positivity
      have : 0 ≤ (u_next x) ^ 2 + u_next x * u_curr x + (u_curr x) ^ 2 := by linarith
      positivity)
    (fun x hx ↦ by
      have hpde := hstep_eq x hx; rw [hlap_avg x] at hpde
      have hid : (2 / τ +
          2 * ((u_next x) ^ 2 + u_next x * u_curr x + (u_curr x) ^ 2) / (4 * ε ^ 2)) *
          u_next x - laplacianE u_next x =
          (2 / τ + 3 / ε ^ 2) * u_curr x - (1 / ε ^ 2) * u_prev x -
            (1 / (2 * ε ^ 2)) * (u_curr x) ^ 3 + laplacianE u_curr x := by
        have hm := congrArg (2 * ·) hpde; simp only [discreteConvexDeriv_apply] at hm
        have hτ_ne : τ ≠ 0 := hτ.ne'; have hε_ne : ε ^ 2 ≠ 0 := hε2.ne'
        field_simp [hτ_ne, hε_ne] at hm ⊢; linarith
      rw [hid]
      have hc := hcurr_bd x hx; have hp := hprev_bd x hx; have hl := hlapc_bd x hx
      have hcube : |(u_curr x) ^ 3| ≤ M_a ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc 3
      have htri := abs_add_le ((2 / τ + 3 / ε ^ 2) * u_curr x - (1 / ε ^ 2) * u_prev x -
        (1 / (2 * ε ^ 2)) * (u_curr x) ^ 3) (laplacianE u_curr x)
      have htri2 := abs_sub ((2 / τ + 3 / ε ^ 2) * u_curr x - (1 / ε ^ 2) * u_prev x)
        ((1 / (2 * ε ^ 2)) * (u_curr x) ^ 3)
      have htri3 := abs_sub ((2 / τ + 3 / ε ^ 2) * u_curr x) ((1 / ε ^ 2) * u_prev x)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / τ + 3 / ε ^ 2)] at htri3
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ε ^ 2)] at htri3
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * ε ^ 2))] at htri2
      have hm1 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 / τ + 3 / ε ^ 2)
      have hm2 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / ε ^ 2)
      have hm3 := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 1 / (2 * ε ^ 2))
      dsimp only [M_rhs0]; linarith)
  intro x hx; have h1 := hsup x hx
  rw [show M_rhs0 / (2 / τ) = (τ / 2) * M_rhs0 by field_simp [hτ.ne']] at h1
  exact h1

private theorem csmodcn_step_perturbation_close {d : ℕ} {ε τ abar bbar vbar : ℝ}
    {B : DomainSetting d} (hε : 0 < ε) (hτ : 0 < τ)
    (hvbar : csmodcnHomRel ε τ abar bbar vbar) :
    ∃ C_u > 0, ∃ C_lap > 0, ∀ {u_prev u_curr u_next : EuclidSpace d → ℝ},
      IsBoundaryCompatible B u_curr →
      IsCSmodCNStep ε τ B u_prev u_curr u_next →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (∀ x ∈ B.closedDomain, |u_prev x - bbar| ≤ r) →
        (∀ x ∈ B.closedDomain, |u_curr x - abar| ≤ r) →
        (∀ x ∈ B.closedDomain, |laplacianE u_curr x| ≤ r) →
        (∀ x ∈ B.closedDomain, |u_next x - vbar| ≤ C_u * r) ∧
        (∀ x ∈ B.closedDomain, |laplacianE u_next x| ≤ C_lap * r) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let M_a : ℝ := |abar| + 1
  let M_b : ℝ := |bbar| + 1
  let M_rhs0 : ℝ := (2 / τ + 3 / ε ^ 2) * M_a + (1 / ε ^ 2) * M_b +
    (1 / (2 * ε ^ 2)) * M_a ^ 3 + 1
  let M_next : ℝ := (τ / 2) * M_rhs0 + |vbar| + 1
  let C_2 : ℝ := (M_a ^ 2 + M_a * |abar| + |abar| ^ 2 + |vbar| ^ 2 + |vbar| * (M_a + |abar|)) / 4
  let C_u : ℝ := (τ / 2) * ((2 / τ + (3 + 2 * C_2) / ε ^ 2) + (1 / ε ^ 2) + 1) + 1
  let C_1 : ℝ := (M_next ^ 2 + M_next * |vbar| + |vbar| ^ 2 + M_a ^ 2 + (M_next + |vbar|) * M_a) / 4
  let C_lap : ℝ := (2 / τ) * C_u + (2 / τ) + 1 +
    (2 / ε ^ 2) * ((3 / 2) + (1 / 2) + C_1 * C_u + C_2) + 1
  refine ⟨C_u, by positivity, C_lap, by positivity,
    fun {u_prev u_curr u_next} hcurr_compat hstep r _ hr1 hprev hcurr hlapc ↦ ?_⟩
  have hcurr_bd : ∀ x ∈ B.closedDomain, |u_curr x| ≤ M_a := fun x hx ↦ by
    have := abs_le.mp ((hcurr x hx).trans hr1); have := abs_le.mp (le_rfl : |abar| ≤ |abar|)
    dsimp only [M_a]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hprev_bd : ∀ x ∈ B.closedDomain, |u_prev x| ≤ M_b := fun x hx ↦ by
    have := abs_le.mp ((hprev x hx).trans hr1); have := abs_le.mp (le_rfl : |bbar| ≤ |bbar|)
    dsimp only [M_b]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnext_bd : ∀ x ∈ B.closedDomain, |u_next x| ≤ M_next := fun x hx ↦ by
    have h1 := csmodcn_step_apriori_bound hε hτ hcurr_compat hstep hcurr_bd hprev_bd
      (fun y hy ↦ (hlapc y hy).trans hr1) x hx
    dsimp only [M_next, M_rhs0]; linarith [abs_nonneg vbar]
  obtain ⟨hstep_compat, hstep_eq⟩ := hstep
  have hcd_curr : ContDiff ℝ 2 u_curr := hcurr_compat.contDiff
  have hcd_next : ContDiff ℝ 2 u_next := hstep_compat.contDiff
  have hlap_avg : ∀ x : EuclidSpace d,
      laplacianE (fun y ↦ (u_next y + u_curr y) / 2) x =
        (1 / 2 : ℝ) * (laplacianE u_next x + laplacianE u_curr x) := by
    intro x
    have heq : (fun y : EuclidSpace d ↦ (u_next y + u_curr y) / 2) =
        (1 / 2 : ℝ) • (u_next + u_curr) := by ext y; simp [smul_eq_mul, div_eq_inv_mul]
    rw [heq, laplacianE_smul, laplacianE_add]
    · exact hcd_next.contDiffAt
    · exact hcd_curr.contDiffAt
    · exact (hcd_next.add hcd_curr).contDiffAt
  have hC2_bd : ∀ x ∈ B.closedDomain, |dFcCoeff2 (u_next x) (u_curr x) vbar abar| ≤ C_2 := by
    intro x hx; have hc := hcurr_bd x hx
    dsimp only [dFcCoeff2, C_2]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have ha1 : |(u_curr x) ^ 2| ≤ M_a ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have ha2 : |u_curr x * abar| ≤ M_a * |abar| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    have ha3 : |vbar * (u_curr x + abar)| ≤ |vbar| * (M_a + |abar|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith))
        (abs_nonneg _)
    have htri := abs_add_le ((u_curr x) ^ 2 + u_curr x * abar + abar ^ 2 + vbar ^ 2)
      (vbar * (u_curr x + abar))
    have htri2 := abs_add_le ((u_curr x) ^ 2 + u_curr x * abar + abar ^ 2) (vbar ^ 2)
    have htri3 := abs_add_le ((u_curr x) ^ 2 + u_curr x * abar) (abar ^ 2)
    have htri4 := abs_add_le ((u_curr x) ^ 2) (u_curr x * abar)
    rw [abs_pow] at htri2 htri3; linarith
  let e_next : EuclidSpace d → ℝ := fun x ↦ u_next x - vbar
  have he_lap : ∀ x : EuclidSpace d, laplacianE e_next x = laplacianE u_next x := fun x ↦ by
    have heq : e_next = u_next - fun _ ↦ vbar := rfl
    rw [heq, laplacianE_sub hcd_next.contDiffAt contDiff_const.contDiffAt,
      laplacianE_const, sub_zero]
  have he_sup := elliptic_var_sup_norm_le
    (isBoundaryCompatible_sub hstep_compat (isBoundaryCompatible_const B vbar))
    (lam := 2 / τ) (by positivity)
    (q := fun x ↦ 2 * dFcCoeff1 (u_next x) (u_curr x) vbar abar / ε ^ 2)
    (M := ((2 / τ + (3 + 2 * C_2) / ε ^ 2) + (1 / ε ^ 2) + 1) * r)
    (fun x _ ↦ div_nonneg (mul_nonneg zero_le_two (dFcCoeff1_nonneg _ _ _ _)) (sq_nonneg ε))
    (fun x hx ↦ by
      have hpde := hstep_eq x hx; rw [hlap_avg x] at hpde
      have hdiff := discreteConvexDeriv_sub_eq_linear (u_next x) (u_curr x) vbar abar
      have hrel : discreteConvexDeriv vbar abar + (ε ^ 2 / τ) * (vbar - abar) =
          (3 / 2 : ℝ) * abar - (1 / 2 : ℝ) * bbar := hvbar
      have hid : (2 / τ + 2 * dFcCoeff1 (u_next x) (u_curr x) vbar abar / ε ^ 2) * e_next x -
          laplacianE e_next x =
          (2 / τ + (3 - 2 * dFcCoeff2 (u_next x) (u_curr x) vbar abar) / ε ^ 2) *
            (u_curr x - abar) -
            (1 / ε ^ 2) * (u_prev x - bbar) + laplacianE u_curr x := by
        rw [he_lap x]; dsimp only [e_next]
        have hm := congrArg (2 * ·) hpde
        have hdiff' := congrArg (2 * τ * ·) hdiff
        have hτ_ne : τ ≠ 0 := hτ.ne'; have hε_ne : ε ^ 2 ≠ 0 := hε2.ne'
        field_simp [hτ_ne, hε_ne] at hm hrel ⊢; linarith
      change |(2 / τ + 2 * dFcCoeff1 (u_next x) (u_curr x) vbar abar / ε ^ 2) * e_next x -
        laplacianE e_next x| ≤ _
      rw [hid]
      have hc2 := abs_le.mp (hC2_bd x hx)
      have hcoef_bd : |2 / τ + (3 - 2 * dFcCoeff2 (u_next x) (u_curr x) vbar abar) / ε ^ 2| ≤
          2 / τ + (3 + 2 * C_2) / ε ^ 2 := by
        rw [abs_le]; constructor
        · have hdiv := div_le_div_of_nonneg_right (by linarith :
            -(3 + 2 * C_2) ≤ 3 - 2 * dFcCoeff2 (u_next x) (u_curr x) vbar abar) hε2.le
          rw [neg_div] at hdiv
          linarith [show 0 ≤ 2 / τ by positivity]
        · have := div_le_div_of_nonneg_right (by linarith :
            3 - 2 * dFcCoeff2 (u_next x) (u_curr x) vbar abar ≤ 3 + 2 * C_2) hε2.le
          linarith
      have htri := abs_add_le
        ((2 / τ + (3 - 2 * dFcCoeff2 (u_next x) (u_curr x) vbar abar) / ε ^ 2) * (u_curr x - abar) -
          (1 / ε ^ 2) * (u_prev x - bbar)) (laplacianE u_curr x)
      have htri2 := abs_sub
        ((2 / τ + (3 - 2 * dFcCoeff2 (u_next x) (u_curr x) vbar abar) / ε ^ 2) * (u_curr x - abar))
        ((1 / ε ^ 2) * (u_prev x - bbar))
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / ε ^ 2)] at htri2
      have hm1 := mul_le_mul hcoef_bd (hcurr x hx) (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left (hprev x hx) (by positivity : 0 ≤ 1 / ε ^ 2)
      linarith [hlapc x hx])
  have hu_close : ∀ x ∈ B.closedDomain, |u_next x - vbar| ≤ C_u * r := fun x hx ↦ by
    have h1 := he_sup x hx
    rw [div_div_eq_mul_div, mul_comm _ τ, ← mul_div_assoc] at h1
    change |u_next x - vbar| ≤ _ at h1
    calc |u_next x - vbar|
        ≤ _ := h1
      _ = ((τ / 2) * ((2 / τ + (3 + 2 * C_2) / ε ^ 2) + (1 / ε ^ 2) + 1)) * r := by
        dsimp only [C_2]; ring
      _ ≤ C_u * r := by dsimp only [C_u]; nlinarith
  refine ⟨hu_close, fun x hx ↦ ?_⟩
  have hpde := hstep_eq x hx; rw [hlap_avg x] at hpde
  have hdiff := discreteConvexDeriv_sub_eq_linear (u_next x) (u_curr x) vbar abar
  have hrel : discreteConvexDeriv vbar abar + (ε ^ 2 / τ) * (vbar - abar) =
      (3 / 2 : ℝ) * abar - (1 / 2 : ℝ) * bbar := hvbar
  have hid : laplacianE u_next x =
      (2 / τ) * (u_next x - vbar) - (2 / τ) * (u_curr x - abar) - laplacianE u_curr x -
        (2 / ε ^ 2) * ((3 / 2 : ℝ) * (u_curr x - abar) - (1 / 2 : ℝ) * (u_prev x - bbar) -
          (dFcCoeff1 (u_next x) (u_curr x) vbar abar * (u_next x - vbar) +
            dFcCoeff2 (u_next x) (u_curr x) vbar abar * (u_curr x - abar))) := by
    have hm := congrArg (2 * ·) hpde
    have hdiff' := congrArg (2 * τ * ·) hdiff
    have hτ_ne : τ ≠ 0 := hτ.ne'; have hε_ne : ε ^ 2 ≠ 0 := hε2.ne'
    field_simp [hτ_ne, hε_ne] at hm hrel ⊢; linarith
  have hC1_bd : |dFcCoeff1 (u_next x) (u_curr x) vbar abar| ≤ C_1 := by
    have hn := hnext_bd x hx; have hc := hcurr_bd x hx
    dsimp only [dFcCoeff1, C_1]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have ha1 : |(u_next x) ^ 2| ≤ M_next ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
    have ha2 : |u_next x * vbar| ≤ M_next * |vbar| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
    have ha3 : |(u_curr x) ^ 2| ≤ M_a ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have ha4 : |(u_next x + vbar) * u_curr x| ≤ (M_next + |vbar|) * M_a := by
      rw [abs_mul]; exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hc
        (abs_nonneg _) (by positivity)
    have htri := abs_add_le ((u_next x) ^ 2 + u_next x * vbar + vbar ^ 2 + (u_curr x) ^ 2)
      ((u_next x + vbar) * u_curr x)
    have htri2 := abs_add_le ((u_next x) ^ 2 + u_next x * vbar + vbar ^ 2) ((u_curr x) ^ 2)
    have htri3 := abs_add_le ((u_next x) ^ 2 + u_next x * vbar) (vbar ^ 2)
    have htri4 := abs_add_le ((u_next x) ^ 2) (u_next x * vbar)
    rw [abs_pow] at htri3; linarith
  rw [hid]
  have hinner : |(3 / 2 : ℝ) * (u_curr x - abar) - (1 / 2 : ℝ) * (u_prev x - bbar) -
      (dFcCoeff1 (u_next x) (u_curr x) vbar abar * (u_next x - vbar) +
        dFcCoeff2 (u_next x) (u_curr x) vbar abar * (u_curr x - abar))| ≤
      ((3 / 2) + (1 / 2) + C_1 * C_u + C_2) * r := by
    have htri := abs_sub ((3 / 2 : ℝ) * (u_curr x - abar) - (1 / 2 : ℝ) * (u_prev x - bbar))
      (dFcCoeff1 (u_next x) (u_curr x) vbar abar * (u_next x - vbar) +
        dFcCoeff2 (u_next x) (u_curr x) vbar abar * (u_curr x - abar))
    have htri2 := abs_sub ((3 / 2 : ℝ) * (u_curr x - abar)) ((1 / 2 : ℝ) * (u_prev x - bbar))
    have htri3 := abs_add_le (dFcCoeff1 (u_next x) (u_curr x) vbar abar * (u_next x - vbar))
      (dFcCoeff2 (u_next x) (u_curr x) vbar abar * (u_curr x - abar))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at htri2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri2
    rw [abs_mul, abs_mul] at htri3
    have hm1 := mul_le_mul_of_nonneg_left (hcurr x hx) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hm2 := mul_le_mul_of_nonneg_left (hprev x hx) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hm3 := mul_le_mul hC1_bd (hu_close x hx) (abs_nonneg _) (by positivity)
    have hm4 := mul_le_mul (hC2_bd x hx) (hcurr x hx) (abs_nonneg _) (by positivity)
    nlinarith
  have htri := abs_sub
    ((2 / τ) * (u_next x - vbar) - (2 / τ) * (u_curr x - abar) - laplacianE u_curr x)
    ((2 / ε ^ 2) * ((3 / 2 : ℝ) * (u_curr x - abar) - (1 / 2 : ℝ) * (u_prev x - bbar) -
      (dFcCoeff1 (u_next x) (u_curr x) vbar abar * (u_next x - vbar) +
        dFcCoeff2 (u_next x) (u_curr x) vbar abar * (u_curr x - abar))))
  have htri2 := abs_sub ((2 / τ) * (u_next x - vbar) - (2 / τ) * (u_curr x - abar))
    (laplacianE u_curr x)
  have htri3 := abs_sub ((2 / τ) * (u_next x - vbar)) ((2 / τ) * (u_curr x - abar))
  simp only [abs_mul, abs_of_pos (by positivity : 0 < 2 / τ)] at htri3
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / ε ^ 2)] at htri
  have hm1 := mul_le_mul_of_nonneg_left (hu_close x hx) (by positivity : 0 ≤ 2 / τ)
  have hm2 := mul_le_mul_of_nonneg_left (hcurr x hx) (by positivity : 0 ≤ 2 / τ)
  have hm3 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 / ε ^ 2)
  have hl := hlapc x hx
  dsimp only [C_lap]; nlinarith

public section

/-- **Proposition 4.1 (`prop:CSmodCN-nonhomogeneous-persistence`, Equations (4.48)–(4.50))**:
Given $\varepsilon > 0$, $\tau > 0$, $\overline{u}_0 \in (0, 1)$, a boundary-compatible
perturbation $\psi$ with $\Delta\psi \not\equiv 0$ on $\overline{\Omega}$, and a strict
homogeneous decrement $\overline{u}_3 < \overline{u}_2$, if $u^1_\delta = u_\delta(\cdot, \tau)$
is generated by the exact Allen--Cahn flow from $u^0_\delta = \overline{u}_0 + \delta\psi$ and
$(u^2_\delta, u^3_\delta)$ satisfy the `CS-modCN` updates from $u^0_\delta$ and $u^1_\delta$, then
$u^2_\delta \to \overline{u}_2$ and $u^3_\delta \to \overline{u}_3$ uniformly on
$\overline{\Omega}$, and for all sufficiently small $\delta \ne 0$,
$u^0_\delta \in \mathcal{A}_\varepsilon^+$, $\Delta u^0_\delta \not\equiv 0$,
$u^0_\delta(x) \le u^1_\delta(x)$ for every $x \in \overline{\Omega}$, and
$u^3_\delta(x) < u^2_\delta(x)$ for every $x \in \overline{\Omega}$. -/
theorem csmodcn_nonhomogeneous_persistence {d : ℕ} {ε τ ubar₀ δ_data : ℝ}
    {B : DomainSetting d} {ψ : EuclidSpace d → ℝ}
    {u_sol : ℝ → ℝ → EuclidSpace d → ℝ}
    {u2_δ u3_δ : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ_compat : IsBoundaryCompatible B ψ)
    (hψ_lap : ∃ x₀ ∈ B.closedDomain, laplacianE ψ x₀ ≠ 0)
    (hubar_dec : csmodcnHomNext ε τ
        (csmodcnHomNext ε τ (exactHomogeneousSol ε ubar₀ τ) ubar₀)
        (exactHomogeneousSol ε ubar₀ τ) <
      csmodcnHomNext ε τ (exactHomogeneousSol ε ubar₀ τ) ubar₀)
    (hδ_data : 0 < δ_data)
    (hu_sol : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsExactAllenCahnSol ε B (perturbedInitial ubar₀ ψ δ) (u_sol δ) τ)
    (hstep2 : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsCSmodCNStep ε τ B (perturbedInitial ubar₀ ψ δ) (u_sol δ τ) (u2_δ δ))
    (hstep3 : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsCSmodCNStep ε τ B (u_sol δ τ) (u2_δ δ) (u3_δ δ)) :
    TendstoUniformlyOn u2_δ
      (fun _ ↦ csmodcnHomNext ε τ (exactHomogeneousSol ε ubar₀ τ) ubar₀)
      (𝓝[≠] 0) B.closedDomain ∧
    TendstoUniformlyOn u3_δ
      (fun _ ↦ csmodcnHomNext ε τ
        (csmodcnHomNext ε τ (exactHomogeneousSol ε ubar₀ τ) ubar₀)
        (exactHomogeneousSol ε ubar₀ τ))
      (𝓝[≠] 0) B.closedDomain ∧
    ∃ δ₀ > 0, ∀ δ, 0 < |δ| → |δ| < δ₀ →
      AdmissiblePos ε B (perturbedInitial ubar₀ ψ δ) ∧
      (∃ x₀ ∈ B.closedDomain, laplacianE (perturbedInitial ubar₀ ψ δ) x₀ ≠ 0) ∧
      (∀ x ∈ B.closedDomain, perturbedInitial ubar₀ ψ δ x ≤ u_sol δ τ x) ∧
      ∀ x ∈ B.closedDomain, u3_δ δ x < u2_δ δ x := by
  set ubar₁ := exactHomogeneousSol ε ubar₀ τ
  set ubar₂ := csmodcnHomNext ε τ ubar₁ ubar₀
  set ubar₃ := csmodcnHomNext ε τ ubar₂ ubar₁
  let u1_δ : ℝ → EuclidSpace d → ℝ := fun δ ↦ u_sol δ τ
  have hu1_compat : ∀ δ, 0 < |δ| → |δ| < δ_data → IsBoundaryCompatible B (u1_δ δ) :=
    fun δ hδp hδl ↦ (hu_sol δ hδp hδl).compat τ (Set.right_mem_Icc.mpr hτ.le)
  obtain ⟨hu0_unif, _, _, _, _⟩ :=
    common_perturbation_admissible hε hubar₀ hψ_compat hψ_lap
  obtain ⟨hu1_unif, hu1_lap_unif, δ_adm, hδ_adm, hadm_all⟩ :=
    exact_allenCahn_continuous_dependence hε hτ hubar₀ hψ_compat hψ_lap hδ_data hu_sol
  obtain ⟨C_u2, hCu2, C_lap2, _, hest2⟩ :=
    csmodcn_step_perturbation_close (B := B) hε hτ (csmodcnHomRel_csmodcnHomNext hε hτ ubar₁ ubar₀)
  obtain ⟨C_u3, hCu3, _, _, hest3⟩ :=
    csmodcn_step_perturbation_close (B := B) hε hτ (csmodcnHomRel_csmodcnHomNext hε hτ ubar₂ ubar₁)
  have hu2_unif : TendstoUniformlyOn u2_δ (fun _ ↦ ubar₂) (𝓝[≠] 0) B.closedDomain := by
    refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    let r : ℝ := min 1 (η / (2 * C_u2))
    have hr : 0 < r := lt_min zero_lt_one (div_pos hη (by positivity))
    obtain ⟨δ₁, hδ₁, h0⟩ := eventually_punctured_of_tendstoUniformlyOn_const
      (fun u hu ↦ (hu0_unif u hu).filter_mono nhdsWithin_le_nhds) hr
    obtain ⟨δ₂, hδ₂, h1⟩ := eventually_punctured_of_tendstoUniformlyOn_const hu1_unif hr
    obtain ⟨δ₃, hδ₃, hl1⟩ := eventually_punctured_of_tendstoUniformlyOn_const hu1_lap_unif hr
    refine ⟨min δ_data (min δ₁ (min δ₂ δ₃)),
      lt_min hδ_data (lt_min hδ₁ (lt_min hδ₂ hδ₃)), fun δ hδp hδl x hx ↦ ?_⟩
    have hb2 := (hest2 (hu1_compat δ hδp (hδl.trans_le (min_le_left _ _)))
      (hstep2 δ hδp (hδl.trans_le (min_le_left _ _))) r hr.le (min_le_left _ _)
      (fun y hy ↦ (h0 δ hδp (hδl.trans_le ((min_le_right _ _).trans (min_le_left _ _))) y hy).le)
      (fun y hy ↦ (h1 δ hδp
        (hδl.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        y hy).le)
      (fun y hy ↦ by simpa using (hl1 δ hδp
        (hδl.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        y hy).le)).1 x hx
    have hCr : C_u2 * r ≤ η / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C_u2)).mp (min_le_right 1 (η / (2 * C_u2)))
      dsimp [r]; nlinarith
    linarith
  have hu3_unif : TendstoUniformlyOn u3_δ (fun _ ↦ ubar₃) (𝓝[≠] 0) B.closedDomain := by
    refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    let K : ℝ := max 1 (max C_u2 C_lap2)
    have hK : 1 ≤ K := le_max_left _ _
    let r : ℝ := min (1 / K) (η / (2 * C_u3 * K))
    have hr : 0 < r := lt_min (one_div_pos.mpr (by positivity)) (div_pos hη (by positivity))
    obtain ⟨δ₁, hδ₁, h0⟩ := eventually_punctured_of_tendstoUniformlyOn_const
      (fun u hu ↦ (hu0_unif u hu).filter_mono nhdsWithin_le_nhds) hr
    obtain ⟨δ₂, hδ₂, h1⟩ := eventually_punctured_of_tendstoUniformlyOn_const hu1_unif hr
    obtain ⟨δ₃, hδ₃, hl1⟩ := eventually_punctured_of_tendstoUniformlyOn_const hu1_lap_unif hr
    refine ⟨min δ_data (min δ₁ (min δ₂ δ₃)),
      lt_min hδ_data (lt_min hδ₁ (lt_min hδ₂ hδ₃)), fun δ hδp hδl x hx ↦ ?_⟩
    have hKr1 : K * r ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < K)).mp (min_le_left (1 / K) (η / (2 * C_u3 * K)))
      dsimp [r]; nlinarith
    have hr1 : r ≤ 1 := by nlinarith
    have hst2 := hstep2 δ hδp (hδl.trans_le (min_le_left _ _))
    obtain ⟨hu2_b, hlap2_b⟩ := hest2 (hu1_compat δ hδp (hδl.trans_le (min_le_left _ _)))
      hst2 r hr.le hr1
      (fun y hy ↦ (h0 δ hδp (hδl.trans_le ((min_le_right _ _).trans (min_le_left _ _))) y hy).le)
      (fun y hy ↦ (h1 δ hδp
        (hδl.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        y hy).le)
      (fun y hy ↦ by simpa using (hl1 δ hδp
        (hδl.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        y hy).le)
    have hst2_compat : IsBoundaryCompatible B (u2_δ δ) := hst2.1
    have hb3 := (hest3 hst2_compat
      (hstep3 δ hδp (hδl.trans_le (min_le_left _ _))) (K * r) (by positivity) hKr1
      (fun y hy ↦ (h1 δ hδp
        (hδl.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        y hy).le.trans (le_mul_of_one_le_left hr.le hK))
      (fun y hy ↦ (hu2_b y hy).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C_u2 C_lap2).trans (le_max_right _ _)) hr.le))
      (fun y hy ↦ (hlap2_b y hy).trans
        (mul_le_mul_of_nonneg_right ((le_max_right C_u2 C_lap2).trans (le_max_right _ _))
          hr.le))).1 x hx
    have hCr : C_u3 * (K * r) ≤ η / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C_u3 * K)).mp
        (min_le_right (1 / K) (η / (2 * C_u3 * K)))
      dsimp [r]; nlinarith
    linarith
  obtain ⟨δ_lt, hδ_lt, hlt_all⟩ :=
    persist_strict_lt_of_tendstoUniformlyOn hu3_unif hu2_unif hubar_dec
  refine ⟨hu2_unif, hu3_unif, min δ_adm δ_lt, lt_min hδ_adm hδ_lt, fun δ hδp hδl ↦ ?_⟩
  obtain ⟨hadm, hlap, hmono⟩ := hadm_all δ hδp (hδl.trans_le (min_le_left _ _))
  exact ⟨hadm, hlap, hmono, hlt_all δ hδp (hδl.trans_le (min_le_right _ _))⟩

/-! ### 2. Stabilized CN/AB Persistence & Explicit Periodic Perturbation (Proposition 4.2) -/

/-- **Proposition 4.2 (`prop:stab-CNAB-nonhomogeneous-persistence`, Equations (4.51)–(4.53))**:
For any $\varepsilon > 0$, $S \ge 0$, $\overline{u}_0 \in (0, 1)$, and
$\tau > \tau_{*,\mathrm{stab}}(\overline{u}_0, \varepsilon)$, if
$u^1_\delta = u_\delta(\cdot, \tau)$ is generated by the exact Allen--Cahn flow from
$u^0_\delta = \overline{u}_0 + \delta\psi$ and $u^2_\delta$ satisfies the `stab-CN/AB` step from
$u^0_\delta$ and $u^1_\delta$, then
$u^2_\delta \to \overline{u}_2$ uniformly on $\overline{\Omega}$,
$u^0_\delta(x) \le u^1_\delta(x)$, and $u^2_\delta(x) < u^1_\delta(x)$ for all
$x \in \overline{\Omega}$ and all sufficiently small $\delta \ne 0$. -/
theorem stab_cnab_nonhomogeneous_persistence {d : ℕ} {ε τ S ubar₀ δ_data : ℝ}
    {B : DomainSetting d} {ψ : EuclidSpace d → ℝ}
    {u_sol : ℝ → ℝ → EuclidSpace d → ℝ}
    {u2_δ : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hS : 0 ≤ S) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hτ : tauStarStab ubar₀ ε < τ)
    (hψ_compat : IsBoundaryCompatible B ψ)
    (hψ_lap : ∃ x₀ ∈ B.closedDomain, laplacianE ψ x₀ ≠ 0)
    (hδ_data : 0 < δ_data)
    (hu_sol : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsExactAllenCahnSol ε B (perturbedInitial ubar₀ ψ δ) (u_sol δ) τ)
    (hstep2 : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsStabCNABStep ε τ S B (perturbedInitial ubar₀ ψ δ) (u_sol δ τ) (u2_δ δ)) :
    TendstoUniformlyOn u2_δ
      (fun _ ↦ stabCNABHomNext ε τ S (exactHomogeneousSol ε ubar₀ τ) ubar₀)
      (𝓝[≠] 0) B.closedDomain ∧
    ∃ δ₀ > 0, ∀ δ, 0 < |δ| → |δ| < δ₀ →
      AdmissiblePos ε B (perturbedInitial ubar₀ ψ δ) ∧
      (∃ x₀ ∈ B.closedDomain, laplacianE (perturbedInitial ubar₀ ψ δ) x₀ ≠ 0) ∧
      (∀ x ∈ B.closedDomain, perturbedInitial ubar₀ ψ δ x ≤ u_sol δ τ x) ∧
      ∀ x ∈ B.closedDomain, u2_δ δ x < u_sol δ τ x := by
  obtain ⟨_, hτpos, _, ubar_dec, _⟩ := stab_cnab_large_step_nonmonotone hε hS B hubar₀ hτ
  set ubar₁ := exactHomogeneousSol ε ubar₀ τ
  set ubar₂ := stabCNABHomNext ε τ S ubar₁ ubar₀
  let u1_δ : ℝ → EuclidSpace d → ℝ := fun δ ↦ u_sol δ τ
  have hu1_compat : ∀ δ, 0 < |δ| → |δ| < δ_data → IsBoundaryCompatible B (u1_δ δ) :=
    fun δ hδp hδl ↦ (hu_sol δ hδp hδl).compat τ (Set.right_mem_Icc.mpr hτpos.le)
  obtain ⟨hu0_unif, _, _, _, _⟩ :=
    common_perturbation_admissible hε hubar₀ hψ_compat hψ_lap
  obtain ⟨hu1_unif, hu1_lap_unif, δ_adm, hδ_adm, hadm_all⟩ :=
    exact_allenCahn_continuous_dependence hε hτpos hubar₀ hψ_compat hψ_lap hδ_data hu_sol
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let lam : ℝ := 2 * (1 / τ + S * τ / ε ^ 2)
  have hlam : 0 < lam := by positivity
  let L₁ : ℝ := 3 * (|ubar₁| + 1) ^ 2 + 1
  let L₀ : ℝ := 3 * (|ubar₀| + 1) ^ 2 + 1
  let C_stab : ℝ := (lam + 1 + (2 / ε ^ 2) * ((3 / 2) * L₁ + (1 / 2) * L₀)) / lam + 1
  have hu2_unif : TendstoUniformlyOn u2_δ (fun _ ↦ ubar₂) (𝓝[≠] 0) B.closedDomain := by
    refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    let r : ℝ := min 1 (η / (2 * C_stab))
    have hr : 0 < r := lt_min zero_lt_one (div_pos hη (by positivity))
    obtain ⟨δ₁, hδ₁, h0⟩ := eventually_punctured_of_tendstoUniformlyOn_const
      (fun u hu ↦ (hu0_unif u hu).filter_mono nhdsWithin_le_nhds) hr
    obtain ⟨δ₂, hδ₂, h1⟩ := eventually_punctured_of_tendstoUniformlyOn_const hu1_unif hr
    obtain ⟨δ₃, hδ₃, hl1⟩ := eventually_punctured_of_tendstoUniformlyOn_const hu1_lap_unif hr
    refine ⟨min δ_data (min δ₁ (min δ₂ δ₃)),
      lt_min hδ_data (lt_min hδ₁ (lt_min hδ₂ hδ₃)), fun δ hδp hδl x hx ↦ ?_⟩
    have hδ_dt : |δ| < δ_data := hδl.trans_le (min_le_left _ _)
    have hδ_1 : |δ| < δ₁ := hδl.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_2 : |δ| < δ₂ :=
      hδl.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hδ_3 : |δ| < δ₃ :=
      hδl.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hst := hstep2 δ hδp hδ_dt
    obtain ⟨hst_compat, hst_eq⟩ := hst
    have hcd1 : ContDiff ℝ 2 (u1_δ δ) := (hu1_compat δ hδp hδ_dt).contDiff
    have hcd2 : ContDiff ℝ 2 (u2_δ δ) := hst_compat.contDiff
    let e₂ : EuclidSpace d → ℝ := fun y ↦ u2_δ δ y - ubar₂
    have he₂_sup := elliptic_sup_norm_le
      (isBoundaryCompatible_sub hst_compat (isBoundaryCompatible_const B ubar₂)) hlam
      (M := (lam + 1 + (2 / ε ^ 2) * ((3 / 2) * L₁ + (1 / 2) * L₀)) * r)
      (fun y hy ↦ by
        have hpde := hst_eq y hy
        have hlap_avg : laplacianE (fun z ↦ (u2_δ δ z + u1_δ δ z) / 2) y =
            (1 / 2 : ℝ) * (laplacianE (u2_δ δ) y + laplacianE (u1_δ δ) y) := by
          have heq : (fun z : EuclidSpace d ↦ (u2_δ δ z + u1_δ δ z) / 2) =
              (1 / 2 : ℝ) • (u2_δ δ + u1_δ δ) := by ext z; simp [smul_eq_mul, div_eq_inv_mul]
          rw [heq]
          exact (laplacianE_smul (1 / 2 : ℝ) (hcd2.add hcd1).contDiffAt).trans
            (congrArg ((1 / 2 : ℝ) * ·) (laplacianE_add hcd2.contDiffAt hcd1.contDiffAt))
        rw [hlap_avg] at hpde
        have hlap_e2 : laplacianE e₂ y = laplacianE (u2_δ δ) y := by
          have heq : e₂ = u2_δ δ - fun _ ↦ ubar₂ := rfl
          rw [heq, laplacianE_sub hcd2.contDiffAt contDiff_const.contDiffAt,
            laplacianE_const, sub_zero]
        have hid : lam * e₂ y - laplacianE e₂ y =
            lam * (u1_δ δ y - ubar₁) + laplacianE (u1_δ δ) y -
              (2 / ε ^ 2) *
                ((3 / 2 : ℝ) * (allenCahnReaction (u1_δ δ y) - allenCahnReaction ubar₁) -
                  (1 / 2 : ℝ) * (allenCahnReaction (perturbedInitial ubar₀ ψ δ y) -
                    allenCahnReaction ubar₀)) := by
          rw [hlap_e2]; dsimp only [e₂, lam, ubar₂]; rw [stabCNABHomNext_apply]
          have hm := congrArg (2 * ·) hpde
          have hτ_ne : τ ≠ 0 := hτpos.ne'; have hε_ne : ε ^ 2 ≠ 0 := hε2.ne'
          have hden_ne : ε ^ 2 + S * τ ^ 2 ≠ 0 := by positivity
          field_simp [hτ_ne, hε_ne, hden_ne] at hm ⊢; linarith
        change |lam * e₂ y - laplacianE e₂ y| ≤ _
        rw [hid]
        have hr1 : r ≤ 1 := min_le_left _ _
        have hb1 : |u1_δ δ y| ≤ |ubar₁| + 1 := by
          have := abs_le.mp ((h1 δ hδp hδ_2 y hy).le.trans hr1)
          have := abs_le.mp (le_rfl : |ubar₁| ≤ |ubar₁|)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hb0 : |perturbedInitial ubar₀ ψ δ y| ≤ |ubar₀| + 1 := by
          have := abs_le.mp ((h0 δ hδp hδ_1 y hy).le.trans hr1)
          have := abs_le.mp (le_rfl : |ubar₀| ≤ |ubar₀|)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hf1 := allenCahnReaction_sub_le hb1 (by linarith : |ubar₁| ≤ |ubar₁| + 1)
        have hf0 := allenCahnReaction_sub_le hb0 (by linarith : |ubar₀| ≤ |ubar₀| + 1)
        have hl := (hl1 δ hδp hδ_3 y hy).le; rw [sub_zero] at hl
        have htri := abs_sub (lam * (u1_δ δ y - ubar₁) + laplacianE (u1_δ δ) y)
          ((2 / ε ^ 2) * ((3 / 2 : ℝ) * (allenCahnReaction (u1_δ δ y) - allenCahnReaction ubar₁) -
            (1 / 2 : ℝ) * (allenCahnReaction (perturbedInitial ubar₀ ψ δ y) -
              allenCahnReaction ubar₀)))
        have htri2 := abs_add_le (lam * (u1_δ δ y - ubar₁)) (laplacianE (u1_δ δ) y)
        have htri3 := abs_sub
          ((3 / 2 : ℝ) * (allenCahnReaction (u1_δ δ y) - allenCahnReaction ubar₁))
          ((1 / 2 : ℝ) *
            (allenCahnReaction (perturbedInitial ubar₀ ψ δ y) - allenCahnReaction ubar₀))
        rw [abs_mul, abs_of_pos hlam] at htri2
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / ε ^ 2)] at htri
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at htri3
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri3
        have hm1 := mul_le_mul_of_nonneg_left (h1 δ hδp hδ_2 y hy).le hlam.le
        have hm2 := mul_le_mul_of_nonneg_left (hf1.trans
          (mul_le_mul_of_nonneg_left (h1 δ hδp hδ_2 y hy).le (by positivity)))
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have hm3 := mul_le_mul_of_nonneg_left (hf0.trans
          (mul_le_mul_of_nonneg_left (h0 δ hδp hδ_1 y hy).le (by positivity)))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h2ε : 0 ≤ 2 / ε ^ 2 := by positivity
        dsimp only [L₁, L₀]; nlinarith)
    have h1 := he₂_sup x hx
    have hCr : C_stab * r ≤ η / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C_stab)).mp
        (min_le_right 1 (η / (2 * C_stab)))
      dsimp only [r]; nlinarith
    have hdiv_le : (lam + 1 + (2 / ε ^ 2) * ((3 / 2) * L₁ + (1 / 2) * L₀)) * r / lam ≤
        C_stab * r := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hr.le
    change |u2_δ δ x - ubar₂| ≤ _ at h1; linarith
  obtain ⟨δ_lt, hδ_lt, hlt_all⟩ :=
    persist_strict_lt_of_tendstoUniformlyOn hu2_unif hu1_unif ubar_dec
  refine ⟨hu2_unif, min δ_adm δ_lt, lt_min hδ_adm hδ_lt, fun δ hδp hδl ↦ ?_⟩
  obtain ⟨hadm, hlap, hmono⟩ := hadm_all δ hδp (hδl.trans_le (min_le_left _ _))
  exact ⟨hadm, hlap, hmono, hlt_all δ hδp (hδl.trans_le (min_le_right _ _))⟩

/-- **Equations (4.54)–(4.55) (`explicit_periodic_perturbation_admissible`)**: On
$\Omega = (0, 2\pi)$ with periodic boundary conditions, $\varepsilon = \frac{1}{2}$,
$\overline{u}_0 = \frac{1}{2}$, and $\psi(x) = \cos x$, the perturbation
$u^0_\delta(x) = \frac{1}{2} + \delta\cos x$ satisfies
$\mathcal{R}_{1/2}(u^0_\delta)(x) = \frac{3}{2} - 6\delta^2\cos^2 x - 4\delta^3\cos^3 x \ge
\frac{17}{16} > 0$ for every $0 < \delta \le \frac{1}{4}$, hence
$u^0_\delta \in \mathcal{A}_{1/2}^+$ with $\Delta u^0_\delta(0) = -\delta \ne 0$. -/
theorem explicit_periodic_perturbation_admissible (P : PeriodicCell 1)
    (hP : P.period 0 = 2 * Real.pi)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    let ψ : EuclidSpace 1 → ℝ := fun x ↦ Real.cos (x.ofLp 0)
    (∀ x : EuclidSpace 1,
      allenCahnResidual (1 / 2) (perturbedInitial (1 / 2) ψ δ) x =
        3 / 2 - 6 * δ ^ 2 * (Real.cos (x.ofLp 0)) ^ 2 -
          4 * δ ^ 3 * (Real.cos (x.ofLp 0)) ^ 3) ∧
    (∀ x : EuclidSpace 1,
      17 / 16 ≤ allenCahnResidual (1 / 2) (perturbedInitial (1 / 2) ψ δ) x) ∧
    AdmissiblePos (1 / 2) (.periodic P) (perturbedInitial (1 / 2) ψ δ) ∧
    laplacianE (perturbedInitial (1 / 2) ψ δ) 0 = -δ ∧
    laplacianE (perturbedInitial (1 / 2) ψ δ) 0 ≠ 0 := by
  dsimp only
  let ψ : EuclidSpace 1 → ℝ := fun x ↦ Real.cos (x.ofLp 0)
  have hcos_cd : ContDiff ℝ 2 ψ :=
    Real.contDiff_cos.comp
      (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).contDiff)
  have hcos_per : P.IsPeriodic ψ := by
    intro i x; fin_cases i
    change ψ (x + P.period 0 • EuclideanSpace.single 0 (1 : ℝ)) = ψ x
    rw [hP]
    have hshift :
        ((x + (2 * Real.pi) • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0) =
          x.ofLp 0 + 2 * Real.pi := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]; simp
    dsimp only [ψ]
    rw [hshift, Real.cos_add_two_pi]
  have hlap_ψ : ∀ x : EuclidSpace 1, laplacianE ψ x = -Real.cos (x.ofLp 0) := by
    intro x
    change laplacianE (fun y : EuclidSpace 1 ↦ Real.cos (y.ofLp 0)) x = _
    rw [laplacianE_of_real_fn Real.cos x]
    have hd1 : deriv Real.cos = fun t ↦ -Real.sin t := by
      ext t; exact (Real.hasDerivAt_cos t).deriv
    rw [hd1]; exact (Real.hasDerivAt_sin (x.ofLp 0)).neg.deriv
  have hres_eq : ∀ x : EuclidSpace 1,
      allenCahnResidual (1 / 2) (perturbedInitial (1 / 2) ψ δ) x =
        3 / 2 - 6 * δ ^ 2 * (Real.cos (x.ofLp 0)) ^ 2 -
          4 * δ ^ 3 * (Real.cos (x.ofLp 0)) ^ 3 := fun x ↦ by
    rw [allenCahnResidual_apply,
      laplacianE_perturbedInitial (B := .periodic P) (1 / 2) ⟨hcos_cd, hcos_per⟩ δ x,
      hlap_ψ x, perturbedInitial_apply]; dsimp only [ψ]; ring
  have hres_ge : ∀ x : EuclidSpace 1,
      17 / 16 ≤ allenCahnResidual (1 / 2) (perturbedInitial (1 / 2) ψ δ) x := fun x ↦ by
    rw [hres_eq x]; have hcos := abs_le.mp (Real.abs_cos_le_one (x.ofLp 0))
    set c := Real.cos (x.ofLp 0)
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have hc3 : c ^ 3 ≤ 1 := by nlinarith
    have hd2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
    have hd3 : δ ^ 3 ≤ 1 / 64 := by nlinarith
    have hp2 : δ ^ 2 * c ^ 2 ≤ 1 / 16 := by
      have := mul_le_mul hd2 hc2 (sq_nonneg c) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      linarith
    have hp3 : δ ^ 3 * c ^ 3 ≤ 1 / 64 := by
      have := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ δ ^ 3)
      linarith
    linarith
  have hadm : AdmissiblePos (1 / 2) (.periodic P) (perturbedInitial (1 / 2) ψ δ) := by
    have hψ_compat : IsBoundaryCompatible (.periodic P) ψ := ⟨hcos_cd, hcos_per⟩
    refine ⟨perturbedInitial_isBoundaryCompatible (1 / 2) hψ_compat δ, fun x _ ↦ ?_,
      fun x _ ↦ by linarith [hres_ge x]⟩
    have hc := abs_le.mp (Real.abs_cos_le_one (x.ofLp 0))
    have hp1 : -δ ≤ δ * Real.cos (x.ofLp 0) := by nlinarith
    have hp2 : δ * Real.cos (x.ofLp 0) ≤ δ := by nlinarith
    rw [perturbedInitial_apply]; dsimp only [ψ]
    exact ⟨by linarith, by linarith⟩
  have hlap0 : laplacianE (perturbedInitial (1 / 2) ψ δ) 0 = -δ := by
    have hψ_compat : IsBoundaryCompatible (.periodic P) ψ := ⟨hcos_cd, hcos_per⟩
    rw [laplacianE_perturbedInitial (B := .periodic P) (1 / 2) hψ_compat δ 0,
      hlap_ψ 0]; simp
  exact ⟨hres_eq, hres_ge, hadm, hlap0, by rw [hlap0]; linarith⟩

end

end Papers.arxiv_2609_19023
