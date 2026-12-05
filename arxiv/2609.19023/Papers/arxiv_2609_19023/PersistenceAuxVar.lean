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
public import Papers.arxiv_2609_19023.HomogeneousODE
public import Papers.arxiv_2609_19023.MaximumPrinciples
public import Papers.arxiv_2609_19023.NonmonotoneSchemes

/-!
# Persistence of Nonmonotonicity for Auxiliary-Variable Schemes under Spatial Perturbations

Formalization of Section 4.5.3 and Section 4.5.4 (`sec:nonhomogeneous-persistence`,
Equations (4.56)–(4.61) and Propositions 4.3–4.4) of Pansheng Li and Dongling Wang, *Pointwise
Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes*
(`arXiv:2609.19023`, `V8.tex`), proved under standard Lean axioms.

## Main declarations

* `ieq_nonhomogeneous_persistence`: Proposition 4.3 showing persistence of $u^2_\delta < u^1_\delta$
  for the first-order IEQ scheme (Equations (4.56)–(4.58)).
* `sav_nonhomogeneous_persistence`: Proposition 4.4 showing persistence of $u^2_\delta < u^1_\delta$
  for the first-order SAV scheme (Equations (4.59)–(4.61)).
-/

namespace Papers.arxiv_2609_19023

open Filter Topology MeasureTheory
open scoped InnerProductSpace

/-! ### Private integral and potential Lipschitz helpers -/

private theorem integrableOn_openDomain_of_continuousOn {d : ℕ} {B : DomainSetting d}
    {f : EuclidSpace d → ℝ} (hf : ContinuousOn f B.closedDomain) :
    IntegrableOn f B.openDomain volume :=
  (hf.integrableOn_compact (isCompact_closedDomain B)).mono_set
    (openDomain_subset_closedDomain B)

private theorem abs_setIntegral_openDomain_le {d : ℕ} {B : DomainSetting d}
    {f : EuclidSpace d → ℝ} {M : ℝ}
    (hb : ∀ x ∈ B.closedDomain, |f x| ≤ M) :
    |∫ x in B.openDomain, f x| ≤ volume.real B.openDomain * M := by
  have hfin : volume B.openDomain < ⊤ :=
    (measure_mono (openDomain_subset_closedDomain B)).trans_lt
      (isCompact_closedDomain B).measure_lt_top
  have h1 : ‖∫ x in B.openDomain, f x‖ ≤ M * volume.real B.openDomain :=
    norm_setIntegral_le_of_norm_le_const hfin
      (fun x hx ↦ hb x (openDomain_subset_closedDomain B hx))
  rw [Real.norm_eq_abs, mul_comm] at h1
  exact h1

private theorem doubleWellPotential_sub_bound {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |doubleWellPotential a - doubleWellPotential b| ≤ 2 * (M ^ 3 + M) * |a - b| := by
  have hid : doubleWellPotential a - doubleWellPotential b =
      (1 / 4 : ℝ) * (a - b) * (a + b) * (a ^ 2 + b ^ 2 - 2) := by
    simp [doubleWellPotential_apply]; ring
  rw [hid, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have h1 : |a ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h2 : |b ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hsum : |a + b| ≤ 2 * M := by linarith [abs_add_le a b]
  have hquad : |a ^ 2 + b ^ 2 - 2| ≤ 2 * M ^ 2 + 2 := by
    linarith [abs_sub (a ^ 2 + b ^ 2) 2, abs_add_le (a ^ 2) (b ^ 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc (1 / 4 : ℝ) * |a - b| * |a + b| * |a ^ 2 + b ^ 2 - 2|
      ≤ (1 / 4 : ℝ) * |a - b| * (2 * M) * (2 * M ^ 2 + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hquad
          (abs_nonneg _) (by positivity)
    _ = (M ^ 3 + M) * |a - b| := by ring
    _ ≤ 2 * (M ^ 3 + M) * |a - b| := by
        nlinarith [pow_nonneg hM 3, abs_nonneg (a - b)]

/-! ### 1. IEQ Persistence (Proposition 4.3) -/

private theorem sqrt_le_ieqQ {C_IEQ u : ℝ} : Real.sqrt C_IEQ ≤ ieqQ C_IEQ u := by
  rw [ieqQ_apply]; exact Real.sqrt_le_sqrt (by linarith [doubleWellPotential_nonneg u])

private theorem ieqQ_sub_bound {C_IEQ u ubar M : ℝ} (hC : 0 < C_IEQ)
    (hu : |u| ≤ M) (hubar : |ubar| ≤ M) :
    |ieqQ C_IEQ u - ieqQ C_IEQ ubar| ≤ ((M ^ 3 + M) / Real.sqrt C_IEQ) * |u - ubar| := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  have hQu : Real.sqrt C_IEQ ≤ ieqQ C_IEQ u := sqrt_le_ieqQ
  have hQubar : Real.sqrt C_IEQ ≤ ieqQ C_IEQ ubar := sqrt_le_ieqQ
  have hsum_pos : 0 < ieqQ C_IEQ u + ieqQ C_IEQ ubar := by linarith [Real.sqrt_pos.mpr hC]
  have hquot : ieqQ C_IEQ u - ieqQ C_IEQ ubar =
      (doubleWellPotential u - doubleWellPotential ubar) / (ieqQ C_IEQ u + ieqQ C_IEQ ubar) := by
    have hsq : (ieqQ C_IEQ u) ^ 2 - (ieqQ C_IEQ ubar) ^ 2 =
        doubleWellPotential u - doubleWellPotential ubar := by
      rw [ieqQ_sq hC u, ieqQ_sq hC ubar]; ring
    rw [← hsq]; field_simp [hsum_pos.ne']; ring
  rw [hquot, abs_div, abs_of_pos hsum_pos]
  have hnum_nonneg : 0 ≤ 2 * (M ^ 3 + M) * |u - ubar| := by positivity
  calc |doubleWellPotential u - doubleWellPotential ubar| / (ieqQ C_IEQ u + ieqQ C_IEQ ubar)
      ≤ (2 * (M ^ 3 + M) * |u - ubar|) / (2 * Real.sqrt C_IEQ) :=
        div_le_div₀ hnum_nonneg (doubleWellPotential_sub_bound hu hubar)
          (by positivity) (by linarith)
    _ = ((M ^ 3 + M) / Real.sqrt C_IEQ) * |u - ubar| := by
        field_simp [(Real.sqrt_pos.mpr hC).ne']

private theorem ieqH_bounds_and_lip {C_IEQ s ubar M : ℝ} (hC : 0 < C_IEQ)
    (hs : |s| ≤ M) (hubar : |ubar| ≤ M) :
    |ieqH C_IEQ s| ≤ (M ^ 3 + M) / Real.sqrt C_IEQ + 1 ∧
    |ieqH C_IEQ s - ieqH C_IEQ ubar| ≤
      ((3 * M ^ 2 + 1) / Real.sqrt C_IEQ + (M ^ 3 + M) ^ 2 / (Real.sqrt C_IEQ) ^ 3 + 1) *
        |s - ubar| := by
  have hsC : 0 < Real.sqrt C_IEQ := Real.sqrt_pos.mpr hC
  have hM : 0 ≤ M := (abs_nonneg s).trans hs
  have hQs : Real.sqrt C_IEQ ≤ ieqQ C_IEQ s := sqrt_le_ieqQ
  have hQubar : Real.sqrt C_IEQ ≤ ieqQ C_IEQ ubar := sqrt_le_ieqQ
  have hfs : |allenCahnReaction s| ≤ M ^ 3 + M := by
    rw [allenCahnReaction_apply]
    have : |s ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs 3
    linarith [abs_sub (s ^ 3) s]
  have hfubar : |allenCahnReaction ubar| ≤ M ^ 3 + M := by
    rw [allenCahnReaction_apply]
    have : |ubar ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hubar 3
    linarith [abs_sub (ubar ^ 3) ubar]
  refine ⟨?_, ?_⟩
  · rw [ieqH_apply, abs_div, abs_of_pos (ieqQ_pos hC s)]
    have := div_le_div₀ (by positivity) hfs hsC hQs
    linarith
  · have hid : ieqH C_IEQ s - ieqH C_IEQ ubar =
        (allenCahnReaction s - allenCahnReaction ubar) / ieqQ C_IEQ s +
          allenCahnReaction ubar * (ieqQ C_IEQ ubar - ieqQ C_IEQ s) /
            (ieqQ C_IEQ s * ieqQ C_IEQ ubar) := by
      rw [ieqH_apply, ieqH_apply, div_sub_div _ _ (ieqQ_pos hC s).ne' (ieqQ_pos hC ubar).ne']
      calc (allenCahnReaction s * ieqQ C_IEQ ubar - ieqQ C_IEQ s * allenCahnReaction ubar) /
            (ieqQ C_IEQ s * ieqQ C_IEQ ubar)
          = ((allenCahnReaction s - allenCahnReaction ubar) * ieqQ C_IEQ ubar +
              allenCahnReaction ubar * (ieqQ C_IEQ ubar - ieqQ C_IEQ s)) /
            (ieqQ C_IEQ s * ieqQ C_IEQ ubar) := by congr 1; ring
        _ = ((allenCahnReaction s - allenCahnReaction ubar) * ieqQ C_IEQ ubar) /
              (ieqQ C_IEQ s * ieqQ C_IEQ ubar) +
            allenCahnReaction ubar * (ieqQ C_IEQ ubar - ieqQ C_IEQ s) /
              (ieqQ C_IEQ s * ieqQ C_IEQ ubar) := add_div _ _ _
        _ = (allenCahnReaction s - allenCahnReaction ubar) / ieqQ C_IEQ s +
            allenCahnReaction ubar * (ieqQ C_IEQ ubar - ieqQ C_IEQ s) /
              (ieqQ C_IEQ s * ieqQ C_IEQ ubar) := by
            rw [mul_div_mul_right _ _ (ieqQ_pos hC ubar).ne']
    rw [hid]
    have hf := allenCahnReaction_sub_le hs hubar
    have hQ := ieqQ_sub_bound hC hs hubar
    have h1 : |(allenCahnReaction s - allenCahnReaction ubar) / ieqQ C_IEQ s| ≤
        ((3 * M ^ 2 + 1) / Real.sqrt C_IEQ) * |s - ubar| := by
      rw [abs_div, abs_of_pos (ieqQ_pos hC s)]
      calc _ ≤ ((3 * M ^ 2 + 1) * |s - ubar|) / Real.sqrt C_IEQ :=
            div_le_div₀ (by positivity) hf hsC hQs
        _ = ((3 * M ^ 2 + 1) / Real.sqrt C_IEQ) * |s - ubar| := by ring
    have h2 : |allenCahnReaction ubar * (ieqQ C_IEQ ubar - ieqQ C_IEQ s) /
        (ieqQ C_IEQ s * ieqQ C_IEQ ubar)| ≤
        ((M ^ 3 + M) ^ 2 / (Real.sqrt C_IEQ) ^ 3) * |s - ubar| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos (ieqQ_pos hC s) (ieqQ_pos hC ubar)), abs_sub_comm]
      have hden : (Real.sqrt C_IEQ) ^ 2 ≤ ieqQ C_IEQ s * ieqQ C_IEQ ubar := by nlinarith
      calc _ ≤ ((M ^ 3 + M) * (((M ^ 3 + M) / Real.sqrt C_IEQ) * |s - ubar|)) /
            (Real.sqrt C_IEQ) ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul hfubar hQ (abs_nonneg _) (by positivity))
              (by positivity) hden
        _ = ((M ^ 3 + M) ^ 2 / (Real.sqrt C_IEQ) ^ 3) * |s - ubar| := by
            field_simp [hsC.ne']
    have := abs_add_le ((allenCahnReaction s - allenCahnReaction ubar) / ieqQ C_IEQ s)
      (allenCahnReaction ubar * (ieqQ C_IEQ ubar - ieqQ C_IEQ s) /
        (ieqQ C_IEQ s * ieqQ C_IEQ ubar))
    nlinarith [abs_nonneg (s - ubar)]

private theorem ieq_step_u_close {d : ℕ} {ε τ C_IEQ ubar qbar : ℝ}
    {B : DomainSetting d} (hε : 0 < ε) (hτ : 0 < τ) (hC : 0 < C_IEQ) :
    let vbar := (ieqHomNext ε τ C_IEQ ubar qbar).1
    ∃ C_u > 0, ∀ {u_curr q_curr u_next q_next : EuclidSpace d → ℝ},
      IsIEQStep ε τ C_IEQ B u_curr q_curr u_next q_next →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (∀ x ∈ B.closedDomain, |u_curr x - ubar| ≤ r) →
        (∀ x ∈ B.closedDomain, |q_curr x - qbar| ≤ r) →
        ∀ x ∈ B.closedDomain, |u_next x - vbar| ≤ C_u * r := by
  dsimp only
  set vbar := (ieqHomNext ε τ C_IEQ ubar qbar).1
  set rbar := (ieqHomNext ε τ C_IEQ ubar qbar).2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hsC : 0 < Real.sqrt C_IEQ := Real.sqrt_pos.mpr hC
  have hhom :
      (∀ x ∈ B.closedDomain,
        (vbar - ubar) / τ = laplacianE (fun _ : EuclidSpace d ↦ vbar) x -
          (1 / ε ^ 2) * rbar * ieqH C_IEQ ubar) ∧
      (∀ x ∈ B.closedDomain,
        (rbar - qbar) / τ = (1 / 2 : ℝ) * ieqH C_IEQ ubar * ((vbar - ubar) / τ)) :=
    (isIEQStep_const hε hτ hC B ubar qbar).2
  let M : ℝ := |ubar| + 1
  let L_H : ℝ := (3 * M ^ 2 + 1) / Real.sqrt C_IEQ +
    (M ^ 3 + M) ^ 2 / (Real.sqrt C_IEQ) ^ 3 + 1
  let M_H : ℝ := (M ^ 3 + M) / Real.sqrt C_IEQ + 1
  let K_rhs : ℝ := (1 / τ + M_H ^ 2 / (2 * ε ^ 2)) +
    (L_H * (2 * M_H) / (2 * ε ^ 2)) * |ubar - vbar| +
    (1 / ε ^ 2) * (M_H + L_H * |qbar|) + 1
  let C_u : ℝ := τ * K_rhs + 1
  refine ⟨C_u, by positivity, fun {u_curr q_curr u_next q_next} hstep r _ hr1 hu hq x hx ↦ ?_⟩
  have hcd_next : ContDiff ℝ 2 u_next := hstep.1.contDiff
  have hH_prop : ∀ s, |s| ≤ M →
      |ieqH C_IEQ s| ≤ M_H ∧ |ieqH C_IEQ s - ieqH C_IEQ ubar| ≤ L_H * |s - ubar| :=
    fun s hs ↦ ieqH_bounds_and_lip hC hs (by dsimp [M]; linarith [abs_nonneg ubar])
  let e_u : EuclidSpace d → ℝ := fun x ↦ u_next x - vbar
  have he_sup := elliptic_var_sup_norm_le
    (isBoundaryCompatible_sub hstep.1 (isBoundaryCompatible_const B vbar))
    (lam := 1 / τ) (one_div_pos.mpr hτ)
    (q := fun x ↦ (ieqH C_IEQ (u_curr x)) ^ 2 / (2 * ε ^ 2)) (M := K_rhs * r)
    (fun _ _ ↦ by positivity)
    (fun y hy ↦ by
      have hu_bd : |u_curr y| ≤ M := by
        have := abs_le.mp ((hu y hy).trans hr1); have := abs_le.mp (le_rfl : |ubar| ≤ |ubar|)
        dsimp [M]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨hH_bd, hH_lip⟩ := hH_prop (u_curr y) hu_bd
      have hH_diff : |ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar| ≤ L_H * r :=
        hH_lip.trans (mul_le_mul_of_nonneg_left (hu y hy) (by positivity))
      have hp1 := hstep.2.1 y hy; have hp2 := hstep.2.2 y hy
      have hh1 := hhom.1 y hy; have hh2 := hhom.2 y hy; rw [laplacianE_const] at hh1
      have hlap_e : laplacianE e_u y = laplacianE u_next y := by
        have heq : e_u = u_next - fun _ ↦ vbar := rfl
        rw [heq, laplacianE_sub hcd_next.contDiffAt contDiff_const.contDiffAt,
          laplacianE_const, sub_zero]
      have hid : (1 / τ + (ieqH C_IEQ (u_curr y)) ^ 2 / (2 * ε ^ 2)) * e_u y -
          laplacianE e_u y =
          (1 / τ + (ieqH C_IEQ (u_curr y)) ^ 2 / (2 * ε ^ 2)) * (u_curr y - ubar) +
            ((ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) *
              (ieqH C_IEQ (u_curr y) + ieqH C_IEQ ubar) / (2 * ε ^ 2)) * (ubar - vbar) -
            (1 / ε ^ 2) * (ieqH C_IEQ (u_curr y) * (q_curr y - qbar) +
              (ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) * qbar) := by
        rw [hlap_e]; dsimp only [e_u]
        have hτ_ne : τ ≠ 0 := hτ.ne'; have hε_ne : ε ^ 2 ≠ 0 := hε2.ne'
        have hq_next : q_next y =
            q_curr y + (1 / 2 : ℝ) * ieqH C_IEQ (u_curr y) * (u_next y - u_curr y) := by
          field_simp [hτ_ne] at hp2; linarith
        have hrbar : rbar =
            qbar + (1 / 2 : ℝ) * ieqH C_IEQ ubar * (vbar - ubar) := by
          field_simp [hτ_ne] at hh2; linarith
        rw [hq_next] at hp1; rw [hrbar] at hh1
        field_simp [hτ_ne, hε_ne] at hp1 hh1 ⊢; linarith
      change |(1 / τ + (ieqH C_IEQ (u_curr y)) ^ 2 / (2 * ε ^ 2)) * e_u y -
        laplacianE e_u y| ≤ _
      rw [hid]
      have ha1 : |(1 / τ + (ieqH C_IEQ (u_curr y)) ^ 2 / (2 * ε ^ 2)) * (u_curr y - ubar)| ≤
          (1 / τ + M_H ^ 2 / (2 * ε ^ 2)) * r := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hsq : (ieqH C_IEQ (u_curr y)) ^ 2 ≤ M_H ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hH_bd 2
        exact mul_le_mul (by gcongr) (hu y hy) (abs_nonneg _) (by positivity)
      have ha2 : |((ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) *
          (ieqH C_IEQ (u_curr y) + ieqH C_IEQ ubar) / (2 * ε ^ 2)) * (ubar - vbar)| ≤
          (L_H * (2 * M_H) / (2 * ε ^ 2)) * |ubar - vbar| * r := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * ε ^ 2)]
        have hubar_bd : |ubar| ≤ M := by dsimp [M]; linarith [abs_nonneg ubar]
        have hsum : |ieqH C_IEQ (u_curr y) + ieqH C_IEQ ubar| ≤ 2 * M_H := by
          linarith [abs_add_le (ieqH C_IEQ (u_curr y)) (ieqH C_IEQ ubar),
            (hH_prop ubar hubar_bd).1]
        have hnum := mul_le_mul hH_diff hsum (abs_nonneg _) (by positivity)
        have hdiv : |ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar| *
            |ieqH C_IEQ (u_curr y) + ieqH C_IEQ ubar| / (2 * ε ^ 2) ≤
            (L_H * (2 * M_H) / (2 * ε ^ 2)) * r := by
          calc _ ≤ (L_H * r) * (2 * M_H) / (2 * ε ^ 2) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = _ := by ring
        calc _ ≤ (L_H * (2 * M_H) / (2 * ε ^ 2)) * r * |ubar - vbar| :=
              mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
          _ = _ := by ring
      have ha3 : |(1 / ε ^ 2) * (ieqH C_IEQ (u_curr y) * (q_curr y - qbar) +
          (ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) * qbar)| ≤
          (1 / ε ^ 2) * (M_H + L_H * |qbar|) * r := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ε ^ 2)]
        have hin : |ieqH C_IEQ (u_curr y) * (q_curr y - qbar) +
            (ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) * qbar| ≤ (M_H + L_H * |qbar|) * r := by
          have := abs_add_le (ieqH C_IEQ (u_curr y) * (q_curr y - qbar))
            ((ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) * qbar)
          rw [abs_mul, abs_mul] at this
          have hm1 := mul_le_mul hH_bd (hq y hy) (abs_nonneg _) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_right hH_diff (abs_nonneg qbar)
          linarith
        calc _ ≤ (1 / ε ^ 2) * ((M_H + L_H * |qbar|) * r) :=
              mul_le_mul_of_nonneg_left hin (by positivity)
          _ = _ := by ring
      have htri := abs_sub
        ((1 / τ + (ieqH C_IEQ (u_curr y)) ^ 2 / (2 * ε ^ 2)) * (u_curr y - ubar) +
          ((ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) *
            (ieqH C_IEQ (u_curr y) + ieqH C_IEQ ubar) / (2 * ε ^ 2)) * (ubar - vbar))
        ((1 / ε ^ 2) * (ieqH C_IEQ (u_curr y) * (q_curr y - qbar) +
          (ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) * qbar))
      have htri2 := abs_add_le
        ((1 / τ + (ieqH C_IEQ (u_curr y)) ^ 2 / (2 * ε ^ 2)) * (u_curr y - ubar))
        (((ieqH C_IEQ (u_curr y) - ieqH C_IEQ ubar) *
          (ieqH C_IEQ (u_curr y) + ieqH C_IEQ ubar) / (2 * ε ^ 2)) * (ubar - vbar))
      dsimp [K_rhs]; nlinarith)
  have h1 := he_sup x hx
  rw [div_div_eq_mul_div, div_one, mul_comm _ τ] at h1
  change |u_next x - vbar| ≤ _ at h1
  dsimp [C_u]; nlinarith

private theorem ieq_step_perturbation_close {d : ℕ} {ε τ C_IEQ ubar qbar : ℝ}
    {B : DomainSetting d} (hε : 0 < ε) (hτ : 0 < τ) (hC : 0 < C_IEQ) :
    let vbar := (ieqHomNext ε τ C_IEQ ubar qbar).1
    let rbar := (ieqHomNext ε τ C_IEQ ubar qbar).2
    ∃ C_u > 0, ∃ C_q > 0, ∀ {u_curr q_curr u_next q_next : EuclidSpace d → ℝ},
      IsIEQStep ε τ C_IEQ B u_curr q_curr u_next q_next →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (∀ x ∈ B.closedDomain, |u_curr x - ubar| ≤ r) →
        (∀ x ∈ B.closedDomain, |q_curr x - qbar| ≤ r) →
        (∀ x ∈ B.closedDomain, |u_next x - vbar| ≤ C_u * r) ∧
        (∀ x ∈ B.closedDomain, |q_next x - rbar| ≤ C_q * r) := by
  dsimp only
  obtain ⟨C_u, hCu, hu_close_all⟩ :=
    ieq_step_u_close (B := B) (ubar := ubar) (qbar := qbar) hε hτ hC
  set vbar := (ieqHomNext ε τ C_IEQ ubar qbar).1
  set rbar := (ieqHomNext ε τ C_IEQ ubar qbar).2
  have hsC : 0 < Real.sqrt C_IEQ := Real.sqrt_pos.mpr hC
  have hhom :
      (∀ x ∈ B.closedDomain,
        (vbar - ubar) / τ = laplacianE (fun _ : EuclidSpace d ↦ vbar) x -
          (1 / ε ^ 2) * rbar * ieqH C_IEQ ubar) ∧
      (∀ x ∈ B.closedDomain,
        (rbar - qbar) / τ = (1 / 2 : ℝ) * ieqH C_IEQ ubar * ((vbar - ubar) / τ)) :=
    (isIEQStep_const hε hτ hC B ubar qbar).2
  let M : ℝ := |ubar| + 1
  let L_H : ℝ := (3 * M ^ 2 + 1) / Real.sqrt C_IEQ +
    (M ^ 3 + M) ^ 2 / (Real.sqrt C_IEQ) ^ 3 + 1
  let M_H : ℝ := (M ^ 3 + M) / Real.sqrt C_IEQ + 1
  let C_q : ℝ := 1 + (1 / 2) * M_H * (C_u + 1) + (1 / 2) * L_H * |vbar - ubar| + 1
  refine ⟨C_u, hCu, C_q, by positivity,
    fun {u_curr q_curr u_next q_next} hstep r hr0 hr1 hu hq ↦ ?_⟩
  have hu_close := hu_close_all hstep r hr0 hr1 hu hq
  refine ⟨hu_close, fun x hx ↦ ?_⟩
  have hu_bd : |u_curr x| ≤ M := by
    have := abs_le.mp ((hu x hx).trans hr1); have := abs_le.mp (le_rfl : |ubar| ≤ |ubar|)
    dsimp [M]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hH_bd, hH_lip⟩ :=
    ieqH_bounds_and_lip hC hu_bd (by dsimp [M]; linarith [abs_nonneg ubar])
  have hH_diff : |ieqH C_IEQ (u_curr x) - ieqH C_IEQ ubar| ≤ L_H * r :=
    hH_lip.trans (mul_le_mul_of_nonneg_left (hu x hx) (by positivity))
  have hp2 := hstep.2.2 x hx; have hh2 := hhom.2 x hx
  have hid : q_next x - rbar = (q_curr x - qbar) +
      (1 / 2 : ℝ) * ieqH C_IEQ (u_curr x) * ((u_next x - vbar) - (u_curr x - ubar)) +
      (1 / 2 : ℝ) * (ieqH C_IEQ (u_curr x) - ieqH C_IEQ ubar) * (vbar - ubar) := by
    have hτ_ne : τ ≠ 0 := hτ.ne'
    have hq_next : q_next x =
        q_curr x + (1 / 2 : ℝ) * ieqH C_IEQ (u_curr x) * (u_next x - u_curr x) := by
      field_simp [hτ_ne] at hp2; linarith
    have hrbar : rbar =
        qbar + (1 / 2 : ℝ) * ieqH C_IEQ ubar * (vbar - ubar) := by
      field_simp [hτ_ne] at hh2; linarith
    rw [hq_next, hrbar]; ring
  rw [hid]
  have hd : |(u_next x - vbar) - (u_curr x - ubar)| ≤ (C_u + 1) * r := by
    linarith [abs_sub (u_next x - vbar) (u_curr x - ubar), hu_close x hx, hu x hx]
  have ha1 : |(1 / 2 : ℝ) * ieqH C_IEQ (u_curr x) * ((u_next x - vbar) - (u_curr x - ubar))| ≤
      (1 / 2) * M_H * (C_u + 1) * r := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hH_bd (by positivity)) hd
      (abs_nonneg _) (by positivity)
    nlinarith [show (1 / 2 : ℝ) * M_H * ((C_u + 1) * r) = (1 / 2) * M_H * (C_u + 1) * r by ring]
  have ha2 : |(1 / 2 : ℝ) * (ieqH C_IEQ (u_curr x) - ieqH C_IEQ ubar) * (vbar - ubar)| ≤
      (1 / 2) * L_H * |vbar - ubar| * r := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_diff (by positivity))
      (abs_nonneg (vbar - ubar))
    have hring : (1 / 2 : ℝ) * (L_H * r) * |vbar - ubar| =
        (1 / 2) * L_H * |vbar - ubar| * r := by ring
    nlinarith
  have htri := abs_add_le ((q_curr x - qbar) +
    (1 / 2 : ℝ) * ieqH C_IEQ (u_curr x) * ((u_next x - vbar) - (u_curr x - ubar)))
    ((1 / 2 : ℝ) * (ieqH C_IEQ (u_curr x) - ieqH C_IEQ ubar) * (vbar - ubar))
  have htri2 := abs_add_le (q_curr x - qbar)
    ((1 / 2 : ℝ) * ieqH C_IEQ (u_curr x) * ((u_next x - vbar) - (u_curr x - ubar)))
  have := hq x hx; dsimp [C_q]; nlinarith

public section

/-- **Proposition 4.3 (`prop:IEQ-nonhomogeneous-persistence`, Equations (4.56)–(4.58))**:
For any $\varepsilon > 0$, $C_{\mathrm{IEQ}} > 0$, $\overline{u}_0 \in (0, 1)$, and
$\tau > \tau_{*,\mathrm{IEQ}}(\overline{u}_0, \varepsilon, C_{\mathrm{IEQ}})$, if
$(u^1_\delta, q^1_\delta)$ and $(u^2_\delta, q^2_\delta)$ are generated by two IEQ steps from
$u^0_\delta = \overline{u}_0 + \delta\psi$ and $q^0_\delta = Q(u^0_\delta)$, then
$u^1_\delta \to \overline{u}_1$ and $u^2_\delta \to \overline{u}_2$ uniformly on
$\overline{\Omega}$ as $\delta \to 0$, and $u^2_\delta(x) < u^1_\delta(x)$ for all
$x \in \overline{\Omega}$ and all sufficiently small $\delta \ne 0$. -/
theorem ieq_nonhomogeneous_persistence {d : ℕ} {ε τ C_IEQ ubar₀ δ_data : ℝ}
    {B : DomainSetting d} {ψ : EuclidSpace d → ℝ}
    {u1_δ q1_δ u2_δ q2_δ : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hC : 0 < C_IEQ) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hτ : tauStarIEQ ubar₀ ε C_IEQ < τ)
    (hψ_compat : IsBoundaryCompatible B ψ)
    (hψ_lap : ∃ x₀ ∈ B.closedDomain, laplacianE ψ x₀ ≠ 0)
    (hδ_data : 0 < δ_data)
    (hstep1 : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsIEQStep ε τ C_IEQ B (perturbedInitial ubar₀ ψ δ)
        (fun x ↦ ieqQ C_IEQ (perturbedInitial ubar₀ ψ δ x)) (u1_δ δ) (q1_δ δ))
    (hstep2 : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsIEQStep ε τ C_IEQ B (u1_δ δ) (q1_δ δ) (u2_δ δ) (q2_δ δ)) :
    let qbar₀ := ieqQ C_IEQ ubar₀
    let ubar₁ := (ieqHomNext ε τ C_IEQ ubar₀ qbar₀).1
    let qbar₁ := (ieqHomNext ε τ C_IEQ ubar₀ qbar₀).2
    let ubar₂ := (ieqHomNext ε τ C_IEQ ubar₁ qbar₁).1
    TendstoUniformlyOn u1_δ (fun _ ↦ ubar₁) (𝓝[≠] 0) B.closedDomain ∧
    TendstoUniformlyOn u2_δ (fun _ ↦ ubar₂) (𝓝[≠] 0) B.closedDomain ∧
    ∃ δ₀ > 0, ∀ δ, 0 < |δ| → |δ| < δ₀ →
      AdmissiblePos ε B (perturbedInitial ubar₀ ψ δ) ∧
      (∃ x₀ ∈ B.closedDomain, laplacianE (perturbedInitial ubar₀ ψ δ) x₀ ≠ 0) ∧
      ∀ x ∈ B.closedDomain, u2_δ δ x < u1_δ δ x := by
  dsimp only
  obtain ⟨_, hτpos, _, _, _, _, hubar_dec, _⟩ := ieq_large_step_nonmonotone hε hC B hubar₀ hτ
  set qbar₀ := ieqQ C_IEQ ubar₀
  set ubar₁ := (ieqHomNext ε τ C_IEQ ubar₀ qbar₀).1
  set qbar₁ := (ieqHomNext ε τ C_IEQ ubar₀ qbar₀).2
  set ubar₂ := (ieqHomNext ε τ C_IEQ ubar₁ qbar₁).1
  obtain ⟨hu0_unif, _, δ_adm, hδ_adm, hadm_all⟩ :=
    common_perturbation_admissible hε hubar₀ hψ_compat hψ_lap
  obtain ⟨C_u1, hCu1, C_q1, _, hest1⟩ :=
    ieq_step_perturbation_close (B := B) (ubar := ubar₀) (qbar := qbar₀) hε hτpos hC
  obtain ⟨C_u2, hCu2, _, _, hest2⟩ :=
    ieq_step_perturbation_close (B := B) (ubar := ubar₁) (qbar := qbar₁) hε hτpos hC
  let M₀ : ℝ := |ubar₀| + 1
  let L_Q : ℝ := (M₀ ^ 3 + M₀) / Real.sqrt C_IEQ + 1
  have hLQ : 0 < L_Q := by positivity
  have hLQ1 : 1 ≤ L_Q := by
    change 1 ≤ (M₀ ^ 3 + M₀) / Real.sqrt C_IEQ + 1
    linarith [show 0 ≤ (M₀ ^ 3 + M₀) / Real.sqrt C_IEQ by positivity]
  have hq0_close : ∀ δ x, |perturbedInitial ubar₀ ψ δ x - ubar₀| ≤ 1 →
      |ieqQ C_IEQ (perturbedInitial ubar₀ ψ δ x) - qbar₀| ≤
        L_Q * |perturbedInitial ubar₀ ψ δ x - ubar₀| := by
    intro δ x hx1
    have hb : |perturbedInitial ubar₀ ψ δ x| ≤ M₀ := by
      have := abs_le.mp hx1; have := abs_le.mp (le_rfl : |ubar₀| ≤ |ubar₀|)
      change |perturbedInitial ubar₀ ψ δ x| ≤ |ubar₀| + 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hq := ieqQ_sub_bound hC hb (by dsimp [M₀]; linarith [abs_nonneg ubar₀])
    change |ieqQ C_IEQ (perturbedInitial ubar₀ ψ δ x) - ieqQ C_IEQ ubar₀| ≤
      ((M₀ ^ 3 + M₀) / Real.sqrt C_IEQ + 1) * |perturbedInitial ubar₀ ψ δ x - ubar₀|
    nlinarith [abs_nonneg (perturbedInitial ubar₀ ψ δ x - ubar₀)]
  have hu1_unif : TendstoUniformlyOn u1_δ (fun _ ↦ ubar₁) (𝓝[≠] 0) B.closedDomain := by
    refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    let r : ℝ := min (1 / L_Q) (η / (2 * C_u1 * L_Q))
    have hr : 0 < r := lt_min (one_div_pos.mpr hLQ) (div_pos hη (by positivity))
    obtain ⟨δ₁, hδ₁, h0⟩ := eventually_punctured_of_tendstoUniformlyOn_const
      ((fun u hu ↦ (hu0_unif u hu).filter_mono nhdsWithin_le_nhds)) hr
    refine ⟨min δ_data δ₁, lt_min hδ_data hδ₁, fun δ hδp hδl x hx ↦ ?_⟩
    have hLr1 : L_Q * r ≤ 1 := by
      have := (le_div_iff₀ hLQ).mp (min_le_left (1 / L_Q) (η / (2 * C_u1 * L_Q)))
      dsimp [r]; nlinarith
    have hb1 := (hest1 (hstep1 δ hδp (hδl.trans_le (min_le_left _ _)))
      (L_Q * r) (by positivity) hLr1
      (fun y hy ↦ (h0 δ hδp (hδl.trans_le (min_le_right _ _)) y hy).le.trans
        (le_mul_of_one_le_left hr.le hLQ1))
      (fun y hy ↦ by
        have hyr := (h0 δ hδp (hδl.trans_le (min_le_right _ _)) y hy).le
        have hy1 : |perturbedInitial ubar₀ ψ δ y - ubar₀| ≤ 1 :=
          hyr.trans ((le_mul_of_one_le_left hr.le hLQ1).trans hLr1)
        exact (hq0_close δ y hy1).trans (mul_le_mul_of_nonneg_left hyr hLQ.le))).1 x hx
    have hCr : C_u1 * (L_Q * r) ≤ η / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C_u1 * L_Q)).mp
        (min_le_right (1 / L_Q) (η / (2 * C_u1 * L_Q)))
      dsimp [r]; nlinarith
    linarith
  have hu2_unif : TendstoUniformlyOn u2_δ (fun _ ↦ ubar₂) (𝓝[≠] 0) B.closedDomain := by
    refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    let K : ℝ := L_Q * max 1 (max C_u1 C_q1)
    have hm1 : 1 ≤ max 1 (max C_u1 C_q1) := le_max_left _ _
    have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hLQ1 hm1
    let r : ℝ := min (1 / K) (η / (2 * C_u2 * K))
    have hr : 0 < r := lt_min (one_div_pos.mpr (by positivity)) (div_pos hη (by positivity))
    obtain ⟨δ₁, hδ₁, h0⟩ := eventually_punctured_of_tendstoUniformlyOn_const
      ((fun u hu ↦ (hu0_unif u hu).filter_mono nhdsWithin_le_nhds)) hr
    refine ⟨min δ_data δ₁, lt_min hδ_data hδ₁, fun δ hδp hδl x hx ↦ ?_⟩
    have hKr1 : K * r ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < K)).mp (min_le_left (1 / K) (η / (2 * C_u2 * K)))
      dsimp [r]; nlinarith
    have hLr1 : L_Q * r ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hLQ.le hm1) hr.le).trans hKr1
    obtain ⟨hu1_b, hq1_b⟩ := hest1 (hstep1 δ hδp (hδl.trans_le (min_le_left _ _)))
      (L_Q * r) (by positivity) hLr1
      (fun y hy ↦ (h0 δ hδp (hδl.trans_le (min_le_right _ _)) y hy).le.trans
        (le_mul_of_one_le_left hr.le hLQ1))
      (fun y hy ↦ by
        have hyr := (h0 δ hδp (hδl.trans_le (min_le_right _ _)) y hy).le
        have hr_le_1 : r ≤ 1 := (le_mul_of_one_le_left hr.le hLQ1).trans hLr1
        have hy1 : |perturbedInitial ubar₀ ψ δ y - ubar₀| ≤ 1 := hyr.trans hr_le_1
        exact (hq0_close δ y hy1).trans (mul_le_mul_of_nonneg_left hyr hLQ.le))
    have hb2 := (hest2 (hstep2 δ hδp (hδl.trans_le (min_le_left _ _)))
      (K * r) (by positivity) hKr1
      (fun y hy ↦ (hu1_b y hy).trans (by
        have h1 : C_u1 ≤ max 1 (max C_u1 C_q1) := (le_max_left _ _).trans (le_max_right _ _)
        calc C_u1 * (L_Q * r) ≤ (max 1 (max C_u1 C_q1)) * (L_Q * r) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = K * r := by
              change (max 1 (max C_u1 C_q1)) * (L_Q * r) = (L_Q * max 1 (max C_u1 C_q1)) * r
              ring))
      (fun y hy ↦ (hq1_b y hy).trans (by
        have h1 : C_q1 ≤ max 1 (max C_u1 C_q1) := (le_max_right _ _).trans (le_max_right _ _)
        calc C_q1 * (L_Q * r) ≤ (max 1 (max C_u1 C_q1)) * (L_Q * r) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = K * r := by
              change (max 1 (max C_u1 C_q1)) * (L_Q * r) = (L_Q * max 1 (max C_u1 C_q1)) * r
              ring))).1 x hx
    have hCr : C_u2 * (K * r) ≤ η / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C_u2 * K)).mp
        (min_le_right (1 / K) (η / (2 * C_u2 * K)))
      dsimp [r]; nlinarith
    linarith
  obtain ⟨δ_lt, hδ_lt, hlt_all⟩ :=
    persist_strict_lt_of_tendstoUniformlyOn hu2_unif hu1_unif hubar_dec
  refine ⟨hu1_unif, hu2_unif, min δ_adm δ_lt, lt_min hδ_adm hδ_lt, fun δ hδp hδl ↦ ?_⟩
  obtain ⟨hadm, hlap⟩ := hadm_all δ hδp (hδl.trans_le (min_le_left _ _))
  exact ⟨hadm, hlap, hlt_all δ hδp (hδl.trans_le (min_le_right _ _))⟩

end

/-! ### 2. SAV Persistence (Proposition 4.4) -/

private theorem savSField_sub_bound {d : ℕ} {ε C_0 ubar : ℝ} {B : DomainSetting d}
    (hε : 0 < ε) (hC : 0 < C_0) :
    let volΩ := volume.real B.openDomain
    ∃ L_S > 0, ∀ {u : EuclidSpace d → ℝ},
      ContinuousOn u B.closedDomain →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (∀ x ∈ B.closedDomain, |u x - ubar| ≤ r) →
        |savSField ε C_0 B u - savS ε C_0 volΩ ubar| ≤ L_S * r := by
  dsimp only; set volΩ := volume.real B.openDomain
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hsC : 0 < Real.sqrt C_0 := Real.sqrt_pos.mpr hC
  let M : ℝ := |ubar| + 1
  let L_S : ℝ := volΩ * (1 / ε ^ 2) * (2 * (M ^ 3 + M)) / (2 * Real.sqrt C_0) + 1
  refine ⟨L_S, by positivity, fun {u} hu_cont r _ hr1 hu ↦ ?_⟩
  have hS_ge : Real.sqrt C_0 ≤ savSField ε C_0 B u := by
    rw [savSField_apply]; refine Real.sqrt_le_sqrt ?_
    have := integral_nonneg (μ := volume.restrict B.openDomain) fun x ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg ε)) (doubleWellPotential_nonneg (u x))
    linarith
  have hSbar_ge : Real.sqrt C_0 ≤ savS ε C_0 volΩ ubar := by
    rw [← savSField_const, savSField_apply]; refine Real.sqrt_le_sqrt ?_
    have := integral_nonneg (μ := volume.restrict B.openDomain) fun _ : EuclidSpace d ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg ε)) (doubleWellPotential_nonneg ubar)
    linarith
  have hsum_pos : 0 < savSField ε C_0 B u + savS ε C_0 volΩ ubar := by linarith
  have hsq1 : (savSField ε C_0 B u) ^ 2 =
      (∫ x in B.openDomain, (1 / ε ^ 2) * doubleWellPotential (u x)) + C_0 := by
    rw [savSField_apply]; refine Real.sq_sqrt ?_
    have := integral_nonneg (μ := volume.restrict B.openDomain) fun x ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg ε)) (doubleWellPotential_nonneg (u x))
    linarith
  have hsq2 : (savS ε C_0 volΩ ubar) ^ 2 =
      (∫ x in B.openDomain, (1 / ε ^ 2) * doubleWellPotential ubar) + C_0 := by
    rw [← savSField_const, savSField_apply]; refine Real.sq_sqrt ?_
    have := integral_nonneg (μ := volume.restrict B.openDomain) fun _ : EuclidSpace d ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg ε)) (doubleWellPotential_nonneg ubar)
    linarith
  have hdw_cont : ContinuousOn (fun x ↦ doubleWellPotential (u x)) B.closedDomain := by
    have heq : (fun x ↦ doubleWellPotential (u x)) =
        fun x ↦ (1 / 4 : ℝ) * (u x ^ 2 - 1) ^ 2 :=
      funext fun x ↦ doubleWellPotential_apply (u x)
    rw [heq]
    exact continuousOn_const.mul (((hu_cont.pow 2).sub continuousOn_const).pow 2)
  have hint1 : IntegrableOn (fun x ↦ (1 / ε ^ 2) * doubleWellPotential (u x))
      B.openDomain volume :=
    integrableOn_openDomain_of_continuousOn (continuousOn_const.mul hdw_cont)
  have hint2 : IntegrableOn (fun _ : EuclidSpace d ↦ (1 / ε ^ 2) * doubleWellPotential ubar)
      B.openDomain volume :=
    integrableOn_openDomain_of_continuousOn continuousOn_const
  have hsub_int : (savSField ε C_0 B u) ^ 2 - (savS ε C_0 volΩ ubar) ^ 2 =
      ∫ x in B.openDomain,
        (1 / ε ^ 2) * (doubleWellPotential (u x) - doubleWellPotential ubar) := by
    rw [hsq1, hsq2, add_sub_add_right_eq_sub, ← integral_sub hint1 hint2]
    congr 1; ext x; ring
  have hquot : savSField ε C_0 B u - savS ε C_0 volΩ ubar =
      (∫ x in B.openDomain, (1 / ε ^ 2) * (doubleWellPotential (u x) - doubleWellPotential ubar)) /
        (savSField ε C_0 B u + savS ε C_0 volΩ ubar) := by
    rw [← hsub_int]; field_simp [hsum_pos.ne']; ring
  rw [hquot, abs_div, abs_of_pos hsum_pos]
  have hint_bd := abs_setIntegral_openDomain_le (B := B)
    (f := fun x ↦ (1 / ε ^ 2) * (doubleWellPotential (u x) - doubleWellPotential ubar))
    (M := (1 / ε ^ 2) * (2 * (M ^ 3 + M)) * r) fun x hx ↦ by
      have hub : |u x| ≤ M := by
        have := abs_le.mp ((hu x hx).trans hr1); have := abs_le.mp (le_rfl : |ubar| ≤ |ubar|)
        dsimp [M]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ε ^ 2)]
      have hd := doubleWellPotential_sub_bound hub (by dsimp [M]; linarith [abs_nonneg ubar])
      have h1ε : 0 ≤ 1 / ε ^ 2 := one_div_nonneg.mpr (sq_nonneg ε)
      calc (1 / ε ^ 2) * |doubleWellPotential (u x) - doubleWellPotential ubar|
          ≤ (1 / ε ^ 2) * (2 * (M ^ 3 + M) * |u x - ubar|) := mul_le_mul_of_nonneg_left hd h1ε
        _ = ((1 / ε ^ 2) * (2 * (M ^ 3 + M))) * |u x - ubar| := by ring
        _ ≤ ((1 / ε ^ 2) * (2 * (M ^ 3 + M))) * r :=
            mul_le_mul_of_nonneg_left (hu x hx) (by positivity)
  calc |∫ x in B.openDomain, (1 / ε ^ 2) * (doubleWellPotential (u x) - doubleWellPotential ubar)| /
        (savSField ε C_0 B u + savS ε C_0 volΩ ubar)
      ≤ (volΩ * ((1 / ε ^ 2) * (2 * (M ^ 3 + M)) * r)) / (2 * Real.sqrt C_0) :=
        div_le_div₀ (by positivity) hint_bd (by positivity) (by linarith)
    _ ≤ L_S * r := by
        have heq : (volΩ * ((1 / ε ^ 2) * (2 * (M ^ 3 + M)) * r)) / (2 * Real.sqrt C_0) =
            (volΩ * (1 / ε ^ 2) * (2 * (M ^ 3 + M)) / (2 * Real.sqrt C_0)) * r := by ring
        rw [heq]
        change (volΩ * (1 / ε ^ 2) * (2 * (M ^ 3 + M)) / (2 * Real.sqrt C_0)) * r ≤
          (volΩ * (1 / ε ^ 2) * (2 * (M ^ 3 + M)) / (2 * Real.sqrt C_0) + 1) * r
        nlinarith [show 0 ≤ r by assumption]

private theorem sav_b_bounds {d : ℕ} {ε C_0 ubar : ℝ} {B : DomainSetting d}
    (hε : 0 < ε) (hC : 0 < C_0) :
    let volΩ := volume.real B.openDomain
    let Sbar := savS ε C_0 volΩ ubar
    let bbar := (1 / (ε ^ 2 * Sbar)) * allenCahnReaction ubar
    ∃ M_b > 0, ∃ L_b > 0, ∀ {u_curr : EuclidSpace d → ℝ},
      ContinuousOn u_curr B.closedDomain →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (∀ x ∈ B.closedDomain, |u_curr x - ubar| ≤ r) →
        ∀ x ∈ B.closedDomain,
          |(1 / (ε ^ 2 * savSField ε C_0 B u_curr)) * allenCahnReaction (u_curr x)| ≤ M_b ∧
          |(1 / (ε ^ 2 * savSField ε C_0 B u_curr)) * allenCahnReaction (u_curr x) - bbar| ≤
            L_b * r := by
  dsimp only; set volΩ := volume.real B.openDomain
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hsC : 0 < Real.sqrt C_0 := Real.sqrt_pos.mpr hC
  have hvol_pos : 0 < volΩ := volume_real_openDomain_pos B
  obtain ⟨L_S, hLS, hS_lip⟩ := savSField_sub_bound (ubar := ubar) (B := B) hε hC
  let M : ℝ := |ubar| + 1
  let Sbar : ℝ := savS ε C_0 volΩ ubar
  have hSbar_ge : Real.sqrt C_0 ≤ Sbar := by
    dsimp [Sbar]; rw [savS_apply]; refine Real.sqrt_le_sqrt ?_
    have := mul_nonneg (mul_nonneg hvol_pos.le (by positivity : (0 : ℝ) ≤ 1 / ε ^ 2))
      (doubleWellPotential_nonneg ubar)
    linarith
  let bbar : ℝ := (1 / (ε ^ 2 * Sbar)) * allenCahnReaction ubar
  let M_b : ℝ := (M ^ 3 + M) / (ε ^ 2 * Real.sqrt C_0) + 1
  let L_b : ℝ := (3 * M ^ 2 + 1) / (ε ^ 2 * Real.sqrt C_0) +
    (M ^ 3 + M) * L_S / (ε ^ 2 * C_0) + 1
  refine ⟨M_b, by positivity, L_b, by positivity, fun {u_curr} hcont r hr0 hr1 hu x hx ↦ ?_⟩
  let S : ℝ := savSField ε C_0 B u_curr
  have hS_ge : Real.sqrt C_0 ≤ S := by
    dsimp [S]; rw [savSField_apply]; refine Real.sqrt_le_sqrt ?_
    have := integral_nonneg (μ := volume.restrict B.openDomain) fun y ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg ε)) (doubleWellPotential_nonneg (u_curr y))
    linarith
  have hS_pos : 0 < S := lt_of_lt_of_le hsC hS_ge
  have hSbar_pos : 0 < Sbar := lt_of_lt_of_le hsC hSbar_ge
  have hS_diff : |S - Sbar| ≤ L_S * r := hS_lip hcont r hr0 hr1 hu
  have hub : |u_curr x| ≤ M := by
    have := abs_le.mp ((hu x hx).trans hr1); have := abs_le.mp (le_rfl : |ubar| ≤ |ubar|)
    dsimp [M]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hubar_bd : |ubar| ≤ M := by dsimp [M]; linarith [abs_nonneg ubar]
  have hf : |allenCahnReaction (u_curr x)| ≤ M ^ 3 + M := by
    rw [allenCahnReaction_apply]
    have : |(u_curr x) ^ 3| ≤ M ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hub 3
    linarith [abs_sub ((u_curr x) ^ 3) (u_curr x)]
  have hfubar : |allenCahnReaction ubar| ≤ M ^ 3 + M := by
    rw [allenCahnReaction_apply]
    have : |ubar ^ 3| ≤ M ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hubar_bd 3
    linarith [abs_sub (ubar ^ 3) ubar]
  refine ⟨?_, ?_⟩
  · change |(1 / (ε ^ 2 * S)) * allenCahnReaction (u_curr x)| ≤ M_b
    dsimp [M_b]; rw [one_div, inv_mul_eq_div, abs_div, abs_of_pos (mul_pos hε2 hS_pos)]
    have hdiv := div_le_div₀ (by positivity) hf
      (mul_pos hε2 hsC) (mul_le_mul_of_nonneg_left hS_ge hε2.le)
    rw [allenCahnReaction_apply] at hdiv; linarith
  · change |(1 / (ε ^ 2 * S)) * allenCahnReaction (u_curr x) - bbar| ≤ L_b * r
    have hid : (1 / (ε ^ 2 * S)) * allenCahnReaction (u_curr x) - bbar =
        (allenCahnReaction (u_curr x) - allenCahnReaction ubar) / (ε ^ 2 * S) +
        allenCahnReaction ubar * (Sbar - S) / (ε ^ 2 * S * Sbar) := by
      dsimp [bbar]; field_simp [hε2.ne', hS_pos.ne', hSbar_pos.ne']; ring
    rw [hid]
    have hflip := allenCahnReaction_sub_le hub hubar_bd
    have h1 : |(allenCahnReaction (u_curr x) - allenCahnReaction ubar) / (ε ^ 2 * S)| ≤
        ((3 * M ^ 2 + 1) / (ε ^ 2 * Real.sqrt C_0)) * r := by
      rw [abs_div, abs_of_pos (mul_pos hε2 hS_pos)]
      calc _ ≤ ((3 * M ^ 2 + 1) * r) / (ε ^ 2 * Real.sqrt C_0) :=
            div_le_div₀ (by positivity) (hflip.trans (mul_le_mul_of_nonneg_left (hu x hx)
              (by positivity))) (mul_pos hε2 hsC) (mul_le_mul_of_nonneg_left hS_ge hε2.le)
        _ = _ := by ring
    have h2 : |allenCahnReaction ubar * (Sbar - S) / (ε ^ 2 * S * Sbar)| ≤
        ((M ^ 3 + M) * L_S / (ε ^ 2 * C_0)) * r := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos (mul_pos hε2 hS_pos) hSbar_pos), abs_sub_comm]
      have hden : ε ^ 2 * C_0 ≤ ε ^ 2 * S * Sbar := by
        have : C_0 ≤ S * Sbar := by
          have : (Real.sqrt C_0) ^ 2 ≤ S * Sbar := by nlinarith
          rwa [Real.sq_sqrt hC.le] at this
        nlinarith
      calc _ ≤ ((M ^ 3 + M) * (L_S * r)) / (ε ^ 2 * C_0) :=
            div_le_div₀ (by positivity) (mul_le_mul hfubar hS_diff (abs_nonneg _) (by positivity))
              (by positivity) hden
        _ = _ := by ring
    have htri := abs_add_le ((allenCahnReaction (u_curr x) - allenCahnReaction ubar) / (ε ^ 2 * S))
      (allenCahnReaction ubar * (Sbar - S) / (ε ^ 2 * S * Sbar))
    simp only [allenCahnReaction_apply] at htri h1 h2
    dsimp [L_b]; nlinarith

private theorem sav_step_r_close {d : ℕ} {ε τ C_0 ubar rbar : ℝ}
    {B : DomainSetting d} (hε : 0 < ε) (hτ : 0 < τ) (hC : 0 < C_0) :
    let volΩ := volume.real B.openDomain
    let vbar := (savHomNext ε τ C_0 volΩ ubar rbar).1
    let sbar := (savHomNext ε τ C_0 volΩ ubar rbar).2
    let bbar := (1 / (ε ^ 2 * savS ε C_0 volΩ ubar)) * allenCahnReaction ubar
    ∃ r_max > 0, r_max ≤ 1 ∧ ∃ C_r > 0, ∃ K_z0 > 0, ∃ K_z1 > 0,
      ∀ {u_curr u_next : EuclidSpace d → ℝ} {r_curr r_next : ℝ},
        IsBoundaryCompatible B u_curr →
        IsSAVStep ε τ C_0 B u_curr r_curr u_next r_next →
        ∀ r : ℝ, 0 ≤ r → r ≤ r_max →
          (∀ x ∈ B.closedDomain, |u_curr x - ubar| ≤ r) →
          |r_curr - rbar| ≤ r →
          |r_next - sbar| ≤ C_r * r ∧
          ∀ x ∈ B.closedDomain,
            |(u_next x - vbar) + τ * (r_next - sbar) * bbar| ≤
              τ * (K_z0 + K_z1 * |r_next - sbar|) * r := by
  dsimp only; set volΩ := volume.real B.openDomain
  set vbar := (savHomNext ε τ C_0 volΩ ubar rbar).1
  set sbar := (savHomNext ε τ C_0 volΩ ubar rbar).2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hsC : 0 < Real.sqrt C_0 := Real.sqrt_pos.mpr hC
  have hvol_pos : 0 < volΩ := volume_real_openDomain_pos B
  have hhom := (isSAVStep_const hε hτ hC B ubar rbar).2
  simp only [savThetaField_apply, savSField_const] at hhom
  obtain ⟨M_b, hMb, L_b, hLb, hb_all⟩ := sav_b_bounds (ubar := ubar) (B := B) hε hC
  let Sbar : ℝ := savS ε C_0 volΩ ubar
  have hSbar_ge : Real.sqrt C_0 ≤ Sbar := by
    dsimp [Sbar]; rw [savS_apply]; refine Real.sqrt_le_sqrt ?_
    have := mul_nonneg (mul_nonneg hvol_pos.le (by positivity : (0 : ℝ) ≤ 1 / ε ^ 2))
      (doubleWellPotential_nonneg ubar)
    linarith
  let bbar : ℝ := (1 / (ε ^ 2 * Sbar)) * allenCahnReaction ubar
  let K_z0 : ℝ := 1 / τ + |sbar| * L_b + 1
  let K_z1 : ℝ := L_b + 1
  let A_0 : ℝ := 1 + (1 / 2) * volΩ * (M_b * (τ * K_z0) + M_b + L_b * |vbar - ubar|) + 1
  let A_1 : ℝ := (1 / 2) * volΩ * (M_b * (τ * K_z1) + τ * |bbar| * L_b) + 1
  let r_max : ℝ := min 1 (1 / (2 * A_1))
  let C_r : ℝ := 2 * A_0
  refine ⟨r_max, lt_min zero_lt_one (one_div_pos.mpr (by positivity)), min_le_left _ _,
    C_r, by positivity, K_z0, by positivity, K_z1, by positivity,
    fun {u_curr u_next r_curr r_next} hcurr_compat hstep r hr0 hrmax hu hr ↦ ?_⟩
  have hr1 : r ≤ 1 := hrmax.trans (min_le_left _ _)
  have hcd_curr : ContDiff ℝ 2 u_curr := hcurr_compat.contDiff
  have hcd_next : ContDiff ℝ 2 u_next := hstep.1.contDiff
  let S : ℝ := savSField ε C_0 B u_curr
  have hS_ge : Real.sqrt C_0 ≤ S := by
    dsimp [S]; rw [savSField_apply]; refine Real.sqrt_le_sqrt ?_
    have := integral_nonneg (μ := volume.restrict B.openDomain) fun x ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg ε)) (doubleWellPotential_nonneg (u_curr x))
    linarith
  have hS_pos : 0 < S := lt_of_lt_of_le hsC hS_ge
  have hSbar_pos : 0 < Sbar := lt_of_lt_of_le hsC hSbar_ge
  let b_n : EuclidSpace d → ℝ := fun x ↦ (1 / (ε ^ 2 * S)) * allenCahnReaction (u_curr x)
  have hb_bd : ∀ x ∈ B.closedDomain, |b_n x| ≤ M_b := fun x hx ↦
    (hb_all hcd_curr.continuous.continuousOn r hr0 hr1 hu x hx).1
  have hb_diff : ∀ x ∈ B.closedDomain, |b_n x - bbar| ≤ L_b * r := fun x hx ↦
    (hb_all hcd_curr.continuous.continuousOn r hr0 hr1 hu x hx).2
  let δ_r : ℝ := r_next - sbar
  let z : EuclidSpace d → ℝ := fun x ↦ (u_next x - vbar) + τ * δ_r * bbar
  have heq_fn : u_next + (fun _ : EuclidSpace d ↦ -vbar + τ * δ_r * bbar) = z := by
    ext y; simp [z]; ring
  have hz_sup := elliptic_sup_norm_le
    (isBoundaryCompatible_add hstep.1 (isBoundaryCompatible_const B (-vbar + τ * δ_r * bbar)))
    (lam := 1 / τ) (one_div_pos.mpr hτ) (M := (K_z0 + K_z1 * |δ_r|) * r)
    (fun x hx ↦ by
      have hp1 := hstep.2.1 x hx; have hh1 := hhom.1 x hx; rw [laplacianE_const] at hh1
      rw [savThetaField_apply] at hp1
      have hlap_z : laplacianE z x = laplacianE u_next x := by
        rw [← heq_fn, laplacianE_add hcd_next.contDiffAt contDiff_const.contDiffAt,
          laplacianE_const, add_zero]
      have hid : (1 / τ) * z x - laplacianE z x =
          (1 / τ) * (u_curr x - ubar) - sbar * (b_n x - bbar) - δ_r * (b_n x - bbar) := by
        rw [hlap_z]
        have hr_next : r_next = sbar + δ_r := by dsimp [δ_r]; ring
        rw [hr_next] at hp1
        dsimp only [z, δ_r, b_n, bbar, S, Sbar, vbar, sbar, volΩ] at hp1 hh1 ⊢
        simp only [allenCahnReaction_apply] at hp1 hh1 ⊢
        have hτ_ne : τ ≠ 0 := hτ.ne'; have hε_ne : ε ^ 2 ≠ 0 := hε2.ne'
        have hS_ne : (savSField ε C_0 B u_curr) ≠ 0 := hS_pos.ne'
        have hSbar_ne : (savS ε C_0 (volume.real B.openDomain) ubar) ≠ 0 := hSbar_pos.ne'
        field_simp [hτ_ne, hε_ne, hS_ne, hSbar_ne] at hp1 hh1 ⊢
        have hp1' := congrArg (savS ε C_0 (volume.real B.openDomain) ubar * ·) hp1
        have hh1' := congrArg (savSField ε C_0 B u_curr * ·) hh1
        ring_nf at hp1' hh1' ⊢
        linarith
      rw [heq_fn, hid]
      have htri := abs_sub
        ((1 / τ) * (u_curr x - ubar) - sbar * (b_n x - bbar)) (δ_r * (b_n x - bbar))
      have htri2 := abs_sub ((1 / τ) * (u_curr x - ubar)) (sbar * (b_n x - bbar))
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / τ)] at htri2
      rw [abs_mul] at htri2 htri
      have hm1 := mul_le_mul_of_nonneg_left (hu x hx) (by positivity : 0 ≤ 1 / τ)
      have hm2 := mul_le_mul_of_nonneg_left (hb_diff x hx) (abs_nonneg sbar)
      have hm3 := mul_le_mul_of_nonneg_left (hb_diff x hx) (abs_nonneg δ_r)
      dsimp [K_z0, K_z1]; nlinarith [abs_nonneg δ_r])
  have hz_bd : ∀ x ∈ B.closedDomain, |z x| ≤ τ * (K_z0 + K_z1 * |δ_r|) * r := fun x hx ↦ by
    have h1 := hz_sup x hx
    rw [heq_fn, div_div_eq_mul_div, div_one, mul_comm _ τ] at h1
    linarith
  have hb_cont : Continuous b_n :=
    continuous_const.mul ((hcd_curr.continuous.pow 3).sub hcd_curr.continuous)
  have hz_cont : Continuous z := (hcd_next.continuous.sub continuous_const).add continuous_const
  let g_int : EuclidSpace d → ℝ := fun x ↦
    b_n x * z x - τ * δ_r * bbar * (b_n x - bbar) -
      b_n x * (u_curr x - ubar) + (b_n x - bbar) * (vbar - ubar)
  have hg_cont : Continuous g_int :=
    ((hb_cont.mul hz_cont).sub (continuous_const.mul (hb_cont.sub continuous_const))).sub
      (hb_cont.mul (hcd_curr.continuous.sub continuous_const)) |>.add
      ((hb_cont.sub continuous_const).mul continuous_const)
  have hcoup : (1 + (1 / 2 : ℝ) * τ * volΩ * bbar ^ 2) * δ_r =
      (r_curr - rbar) + (1 / 2 : ℝ) * ∫ x in B.openDomain, g_int x := by
    have hp2 := hstep.2.2; have hh2 := hhom.2
    simp only [setIntegral_const, smul_eq_mul] at hh2
    have hlin1 : (∫ x in B.openDomain,
        ((1 / ε ^ 2) * allenCahnReaction (u_curr x)) * ((u_next x - u_curr x) / τ)) =
        (S / τ) * ∫ x in B.openDomain, b_n x * (u_next x - u_curr x) := by
      have heq : (fun x ↦ ((1 / ε ^ 2) * allenCahnReaction (u_curr x)) *
          ((u_next x - u_curr x) / τ)) =
          fun x ↦ (S / τ) * (b_n x * (u_next x - u_curr x)) := by
        ext x; dsimp [b_n]; field_simp [hS_pos.ne', hτ.ne']
      rw [heq, integral_const_mul]
    have hsub_int : ∫ x in B.openDomain,
        (b_n x * (u_next x - u_curr x) - (bbar * (vbar - ubar) - τ * δ_r * bbar ^ 2)) =
        (∫ x in B.openDomain, b_n x * (u_next x - u_curr x)) -
          volΩ * (bbar * (vbar - ubar) - τ * δ_r * bbar ^ 2) := by
      have hsub' := integral_sub (μ := volume.restrict B.openDomain)
        (f := fun x ↦ b_n x * (u_next x - u_curr x))
        (g := fun _ ↦ bbar * (vbar - ubar) - τ * δ_r * bbar ^ 2)
        (integrableOn_openDomain_of_continuousOn
          (hb_cont.mul (hcd_next.continuous.sub hcd_curr.continuous)).continuousOn)
        (integrableOn_openDomain_of_continuousOn continuousOn_const)
      simp only [setIntegral_const, smul_eq_mul] at hsub'
      exact hsub'
    have hpt :
        (fun x ↦ b_n x * (u_next x - u_curr x) - (bbar * (vbar - ubar) - τ * δ_r * bbar ^ 2)) =
        g_int := by ext x; dsimp [g_int, z]; ring
    rw [hpt] at hsub_int; rw [hlin1] at hp2
    set Ig : ℝ := ∫ x in B.openDomain, g_int x
    set Iu : ℝ := ∫ x in B.openDomain, b_n x * (u_next x - u_curr x)
    have hτ_ne : τ ≠ 0 := hτ.ne'; have hε_ne : ε ^ 2 ≠ 0 := hε2.ne'
    have hS_ne : savSField ε C_0 B u_curr ≠ 0 := hS_pos.ne'
    have hSbar_ne : savS ε C_0 (volume.real B.openDomain) ubar ≠ 0 := hSbar_pos.ne'
    have hp2_eq : r_next - r_curr = (1 / 2 : ℝ) * Iu := by
      have h1 : (r_next - r_curr) / τ = (1 / 2 : ℝ) * Iu / τ := by
        rw [hp2]; dsimp only [S]; field_simp [hτ_ne, hS_ne]
      exact (div_left_inj₀ hτ_ne).mp h1
    have hh2_eq : sbar - rbar = (1 / 2 : ℝ) * volΩ * bbar * (vbar - ubar) := by
      have h1 : (sbar - rbar) / τ = ((1 / 2 : ℝ) * volΩ * bbar * (vbar - ubar)) / τ := by
        rw [hh2]; dsimp only [bbar, Sbar, vbar, sbar, volΩ]; field_simp [hτ_ne, hε_ne, hSbar_ne]
      exact (div_left_inj₀ hτ_ne).mp h1
    have hIu_eq : Iu = Ig + volΩ * (bbar * (vbar - ubar) - τ * δ_r * bbar ^ 2) := by
      linarith
    dsimp only [δ_r] at hIu_eq ⊢
    linarith
  have hint_g := abs_setIntegral_openDomain_le (B := B) (f := g_int)
    (M := ((M_b * (τ * K_z0) + M_b + L_b * |vbar - ubar|) +
      (M_b * (τ * K_z1) + τ * |bbar| * L_b) * |δ_r|) * r) fun x hx ↦ by
    dsimp [g_int]
    have ha1 : |b_n x * z x| ≤ M_b * (τ * (K_z0 + K_z1 * |δ_r|) * r) := by
      rw [abs_mul]; exact mul_le_mul (hb_bd x hx) (hz_bd x hx) (abs_nonneg _) (by positivity)
    have ha2 : |τ * δ_r * bbar * (b_n x - bbar)| ≤ τ * |δ_r| * |bbar| * (L_b * r) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left (hb_diff x hx) (by positivity)
    have ha3 : |b_n x * (u_curr x - ubar)| ≤ M_b * r := by
      rw [abs_mul]; exact mul_le_mul (hb_bd x hx) (hu x hx) (abs_nonneg _) (by positivity)
    have ha4 : |(b_n x - bbar) * (vbar - ubar)| ≤ (L_b * r) * |vbar - ubar| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb_diff x hx) (abs_nonneg _)
    have := abs_add_le (b_n x * z x - τ * δ_r * bbar * (b_n x - bbar) - b_n x * (u_curr x - ubar))
      ((b_n x - bbar) * (vbar - ubar))
    have := abs_sub (b_n x * z x - τ * δ_r * bbar * (b_n x - bbar)) (b_n x * (u_curr x - ubar))
    have := abs_sub (b_n x * z x) (τ * δ_r * bbar * (b_n x - bbar))
    nlinarith
  have hδr_le : |δ_r| ≤ A_0 * r + A_1 * r * |δ_r| := by
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * τ * volΩ * bbar ^ 2 := by positivity
    have hden_ge : 1 ≤ 1 + (1 / 2 : ℝ) * τ * volΩ * bbar ^ 2 := le_add_of_nonneg_right hnonneg
    have hden_pos : 0 < 1 + (1 / 2 : ℝ) * τ * volΩ * bbar ^ 2 := lt_of_lt_of_le zero_lt_one hden_ge
    have h1 : |δ_r| ≤ |(1 + (1 / 2 : ℝ) * τ * volΩ * bbar ^ 2) * δ_r| := by
      rw [abs_mul, abs_of_pos hden_pos]
      exact le_mul_of_one_le_left (abs_nonneg δ_r) hden_ge
    rw [hcoup] at h1
    have h2 := abs_add_le (r_curr - rbar) ((1 / 2 : ℝ) * ∫ x in B.openDomain, g_int x)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
    have h3 : (1 / 2 : ℝ) * |∫ x in B.openDomain, g_int x| ≤
        (1 / 2 : ℝ) * (volΩ * (((M_b * (τ * K_z0) + M_b + L_b * |vbar - ubar|) +
          (M_b * (τ * K_z1) + τ * |bbar| * L_b) * |δ_r|) * r)) :=
      mul_le_mul_of_nonneg_left hint_g (by norm_num)
    have h4a : (1 / 2 : ℝ) * (volΩ * (((M_b * (τ * K_z0) + M_b + L_b * |vbar - ubar|) +
          (M_b * (τ * K_z1) + τ * |bbar| * L_b) * |δ_r|) * r)) =
        ((1 / 2 : ℝ) * volΩ * (M_b * (τ * K_z0) + M_b + L_b * |vbar - ubar|)) * r +
          ((1 / 2 : ℝ) * volΩ * (M_b * (τ * K_z1) + τ * |bbar| * L_b)) * (r * |δ_r|) := by ring
    have h4b : ((1 / 2 : ℝ) * volΩ * (M_b * (τ * K_z1) + τ * |bbar| * L_b)) * (r * |δ_r|) ≤
        A_1 * (r * |δ_r|) :=
      mul_le_mul_of_nonneg_right (by dsimp only [A_1]; linarith) (mul_nonneg hr0 (abs_nonneg δ_r))
    have h4c : A_1 * (r * |δ_r|) = A_1 * r * |δ_r| := by ring
    have h4d : |r_curr - rbar| +
        ((1 / 2 : ℝ) * volΩ * (M_b * (τ * K_z0) + M_b + L_b * |vbar - ubar|)) * r ≤ A_0 * r := by
      have : (1 + (1 / 2 : ℝ) * volΩ * (M_b * (τ * K_z0) + M_b + L_b * |vbar - ubar|)) * r ≤
          A_0 * r :=
        mul_le_mul_of_nonneg_right (by dsimp only [A_0]; linarith) hr0
      linarith
    exact h1.trans (h2.trans (by linarith))
  have hA1r : A_1 * r ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * A_1)).mp
      (hrmax.trans (min_le_right 1 (1 / (2 * A_1))))
    linarith
  have hr_close : |r_next - sbar| ≤ C_r * r := by
    have hA1r_dr : A_1 * r * |δ_r| ≤ (1 / 2) * |δ_r| :=
      mul_le_mul_of_nonneg_right hA1r (abs_nonneg δ_r)
    change |δ_r| ≤ C_r * r; dsimp only [C_r]; linarith
  exact ⟨hr_close, hz_bd⟩

private theorem sav_step_perturbation_close {d : ℕ} {ε τ C_0 ubar rbar : ℝ}
    {B : DomainSetting d} (hε : 0 < ε) (hτ : 0 < τ) (hC : 0 < C_0) :
    let volΩ := volume.real B.openDomain
    let vbar := (savHomNext ε τ C_0 volΩ ubar rbar).1
    let sbar := (savHomNext ε τ C_0 volΩ ubar rbar).2
    ∃ r_max > 0, ∃ C_u > 0, ∃ C_r > 0, ∀ {u_curr u_next : EuclidSpace d → ℝ} {r_curr r_next : ℝ},
      IsBoundaryCompatible B u_curr →
      IsSAVStep ε τ C_0 B u_curr r_curr u_next r_next →
      ∀ r : ℝ, 0 ≤ r → r ≤ r_max →
        (∀ x ∈ B.closedDomain, |u_curr x - ubar| ≤ r) →
        |r_curr - rbar| ≤ r →
        (∀ x ∈ B.closedDomain, |u_next x - vbar| ≤ C_u * r) ∧
        |r_next - sbar| ≤ C_r * r := by
  dsimp only
  obtain ⟨r_max, hrmax_pos, hrmax_le_1, C_r, hCr_pos, K_z0, _, K_z1, hKz1_pos, hr_all⟩ :=
    sav_step_r_close (B := B) (ubar := ubar) (rbar := rbar) hε hτ hC
  set volΩ := volume.real B.openDomain
  set vbar := (savHomNext ε τ C_0 volΩ ubar rbar).1
  set sbar := (savHomNext ε τ C_0 volΩ ubar rbar).2
  let Sbar : ℝ := savS ε C_0 volΩ ubar
  let bbar : ℝ := (1 / (ε ^ 2 * Sbar)) * allenCahnReaction ubar
  let C_u : ℝ := τ * (K_z0 + K_z1 * C_r) + τ * |bbar| * C_r + 1
  refine ⟨r_max, hrmax_pos, C_u, by positivity, C_r, hCr_pos,
    fun {u_curr u_next r_curr r_next} hcurr_compat hstep r hr0 hrmax hu hr ↦ ?_⟩
  obtain ⟨hr_close, hz_bd⟩ := hr_all hcurr_compat hstep r hr0 hrmax hu hr
  have hr1 : r ≤ 1 := hrmax.trans hrmax_le_1
  refine ⟨fun x hx ↦ ?_, hr_close⟩
  set δ_r : ℝ := r_next - sbar
  set z : ℝ := (u_next x - vbar) + τ * δ_r * bbar
  have hu_eq : u_next x - vbar = z - τ * δ_r * bbar := by dsimp only [z]; ring
  have htri : |z - τ * δ_r * bbar| ≤ |z| + τ * |δ_r| * |bbar| := by
    calc |z - τ * δ_r * bbar|
        ≤ |z| + |τ * δ_r * bbar| := abs_sub _ _
      _ = |z| + τ * |δ_r| * |bbar| := by rw [abs_mul, abs_mul, abs_of_pos hτ]
  have hδr_le_Cr : |δ_r| ≤ C_r := hr_close.trans (mul_le_of_le_one_right hCr_pos.le hr1)
  have hzb' : |z| ≤ τ * (K_z0 + K_z1 * C_r) * r := by
    refine (hz_bd x hx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hr0
    refine mul_le_mul_of_nonneg_left ?_ hτ.le
    exact add_le_add_right (mul_le_mul_of_nonneg_left hδr_le_Cr hKz1_pos.le) _
  have hmul_b : τ * |δ_r| * |bbar| ≤ (τ * |bbar| * C_r) * r := by
    calc τ * |δ_r| * |bbar|
        ≤ τ * (C_r * r) * |bbar| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_close hτ.le) (abs_nonneg bbar)
      _ = (τ * |bbar| * C_r) * r := by ring
  have hCu_eq : (τ * (K_z0 + K_z1 * C_r) + τ * |bbar| * C_r) * r ≤ C_u * r :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_u]; linarith) hr0
  calc |u_next x - vbar|
      = |z - τ * δ_r * bbar| := by rw [hu_eq]
    _ ≤ |z| + τ * |δ_r| * |bbar| := htri
    _ ≤ τ * (K_z0 + K_z1 * C_r) * r + (τ * |bbar| * C_r) * r := add_le_add hzb' hmul_b
    _ = (τ * (K_z0 + K_z1 * C_r) + τ * |bbar| * C_r) * r := by ring
    _ ≤ C_u * r := hCu_eq

public section

/-- **Proposition 4.4 (`prop:SAV-nonhomogeneous-persistence`, Equations (4.59)–(4.61))**:
For any $\varepsilon > 0$, $C_0 > 0$, $\overline{u}_0 \in (0, 1)$, and
$\tau > \tau_{*,\mathrm{SAV}}(\overline{u}_0, \varepsilon, C_0, |\Omega|)$, if
$(u^1_\delta, r^1_\delta)$ and $(u^2_\delta, r^2_\delta)$ are generated by two SAV steps from
$u^0_\delta = \overline{u}_0 + \delta\psi$ and $r^0_\delta = S(u^0_\delta)$, then
$u^1_\delta \to \overline{u}_1$ and $u^2_\delta \to \overline{u}_2$ uniformly on
$\overline{\Omega}$ as $\delta \to 0$, and $u^2_\delta(x) < u^1_\delta(x)$ for all
$x \in \overline{\Omega}$ and all sufficiently small $\delta \ne 0$. -/
theorem sav_nonhomogeneous_persistence {d : ℕ} {ε τ C_0 ubar₀ δ_data : ℝ}
    {B : DomainSetting d} {ψ : EuclidSpace d → ℝ}
    {u1_δ u2_δ : ℝ → EuclidSpace d → ℝ} {r1_δ r2_δ : ℝ → ℝ}
    (hε : 0 < ε) (hC : 0 < C_0) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hτ : tauStarSAV ubar₀ ε C_0 (volume.real B.openDomain) < τ)
    (hψ_compat : IsBoundaryCompatible B ψ)
    (hψ_lap : ∃ x₀ ∈ B.closedDomain, laplacianE ψ x₀ ≠ 0)
    (hδ_data : 0 < δ_data)
    (hstep1 : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsSAVStep ε τ C_0 B (perturbedInitial ubar₀ ψ δ)
        (savSField ε C_0 B (perturbedInitial ubar₀ ψ δ)) (u1_δ δ) (r1_δ δ))
    (hstep2 : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsSAVStep ε τ C_0 B (u1_δ δ) (r1_δ δ) (u2_δ δ) (r2_δ δ)) :
    let volΩ := volume.real B.openDomain
    let rbar₀ := savS ε C_0 volΩ ubar₀
    let ubar₁ := (savHomNext ε τ C_0 volΩ ubar₀ rbar₀).1
    let rbar₁ := (savHomNext ε τ C_0 volΩ ubar₀ rbar₀).2
    let ubar₂ := (savHomNext ε τ C_0 volΩ ubar₁ rbar₁).1
    TendstoUniformlyOn u1_δ (fun _ ↦ ubar₁) (𝓝[≠] 0) B.closedDomain ∧
    TendstoUniformlyOn u2_δ (fun _ ↦ ubar₂) (𝓝[≠] 0) B.closedDomain ∧
    ∃ δ₀ > 0, ∀ δ, 0 < |δ| → |δ| < δ₀ →
      AdmissiblePos ε B (perturbedInitial ubar₀ ψ δ) ∧
      (∃ x₀ ∈ B.closedDomain, laplacianE (perturbedInitial ubar₀ ψ δ) x₀ ≠ 0) ∧
      ∀ x ∈ B.closedDomain, u2_δ δ x < u1_δ δ x := by
  dsimp only; set volΩ := volume.real B.openDomain
  obtain ⟨_, hτpos, _, _, _, _, hubar_dec, _⟩ := sav_large_step_nonmonotone hε hC B hubar₀ hτ
  set rbar₀ := savS ε C_0 volΩ ubar₀
  set ubar₁ := (savHomNext ε τ C_0 volΩ ubar₀ rbar₀).1
  set rbar₁ := (savHomNext ε τ C_0 volΩ ubar₀ rbar₀).2
  set ubar₂ := (savHomNext ε τ C_0 volΩ ubar₁ rbar₁).1
  obtain ⟨hu0_unif, _, δ_adm, hδ_adm, hadm_all⟩ :=
    common_perturbation_admissible hε hubar₀ hψ_compat hψ_lap
  obtain ⟨L_S, hLS, hS_lip⟩ := savSField_sub_bound (ubar := ubar₀) (B := B) hε hC
  obtain ⟨rmax1, hrmax1, C_u1, hCu1, C_r1, _, hest1⟩ :=
    sav_step_perturbation_close (B := B) (ubar := ubar₀) (rbar := rbar₀) hε hτpos hC
  obtain ⟨rmax2, hrmax2, C_u2, hCu2, _, _, hest2⟩ :=
    sav_step_perturbation_close (B := B) (ubar := ubar₁) (rbar := rbar₁) hε hτpos hC
  have hcd_u0 (δ : ℝ) : ContinuousOn (perturbedInitial ubar₀ ψ δ) B.closedDomain :=
    (perturbedInitial_isBoundaryCompatible ubar₀ hψ_compat δ).contDiff.continuous.continuousOn
  let M_S : ℝ := max 1 L_S
  have hMS1 : 1 ≤ M_S := le_max_left 1 L_S
  have hLS_le : L_S ≤ M_S := le_max_right 1 L_S
  have hMS_pos : 0 < M_S := by positivity
  let r1_bd : ℝ := min 1 rmax1
  have hr1_pos : 0 < r1_bd := lt_min zero_lt_one hrmax1
  have hu1_unif : TendstoUniformlyOn u1_δ (fun _ ↦ ubar₁) (𝓝[≠] 0) B.closedDomain := by
    refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    let r : ℝ := min (r1_bd / M_S) (η / (2 * C_u1 * M_S))
    have hr : 0 < r := lt_min (div_pos hr1_pos hMS_pos) (div_pos hη (by positivity))
    obtain ⟨δ₁, hδ₁, h0⟩ := eventually_punctured_of_tendstoUniformlyOn_const
      ((fun u hu ↦ (hu0_unif u hu).filter_mono nhdsWithin_le_nhds)) hr
    refine ⟨min δ_data δ₁, lt_min hδ_data hδ₁, fun δ hδp hδl x hx ↦ ?_⟩
    have hMr : M_S * r ≤ r1_bd := by
      have := (le_div_iff₀ hMS_pos).mp (min_le_left (r1_bd / M_S) (η / (2 * C_u1 * M_S)))
      dsimp [r]; nlinarith
    have hMr_max : M_S * r ≤ rmax1 := hMr.trans (min_le_right 1 rmax1)
    have hMr_1 : M_S * r ≤ 1 := hMr.trans (min_le_left 1 rmax1)
    have hr_le_1 : r ≤ 1 := (le_mul_of_one_le_left hr.le hMS1).trans hMr_1
    have hS0 : |savSField ε C_0 B (perturbedInitial ubar₀ ψ δ) - rbar₀| ≤ M_S * r :=
      (hS_lip (hcd_u0 δ) r hr.le hr_le_1
        (fun y hy ↦ (h0 δ hδp (hδl.trans_le (min_le_right _ _)) y hy).le)).trans
        (mul_le_mul_of_nonneg_right hLS_le hr.le)
    have hb1 := (hest1 (perturbedInitial_isBoundaryCompatible ubar₀ hψ_compat δ)
      (hstep1 δ hδp (hδl.trans_le (min_le_left _ _))) (M_S * r) (by positivity) hMr_max
      (fun y hy ↦ (h0 δ hδp (hδl.trans_le (min_le_right _ _)) y hy).le.trans
        (le_mul_of_one_le_left hr.le hMS1)) hS0).1 x hx
    have hCr : C_u1 * (M_S * r) ≤ η / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C_u1 * M_S)).mp
        (min_le_right (r1_bd / M_S) (η / (2 * C_u1 * M_S)))
      dsimp [r]; nlinarith
    linarith
  have hu2_unif : TendstoUniformlyOn u2_δ (fun _ ↦ ubar₂) (𝓝[≠] 0) B.closedDomain := by
    refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    let K : ℝ := M_S * max 1 (max C_u1 C_r1)
    have hK : 1 ≤ K := by
      have h2 : 1 ≤ max 1 (max C_u1 C_r1) := le_max_left _ _
      nlinarith
    let r : ℝ := min (min (r1_bd / M_S) (rmax2 / K)) (η / (2 * C_u2 * K))
    have hr : 0 < r := lt_min (lt_min (div_pos hr1_pos hMS_pos) (div_pos hrmax2 (by positivity)))
      (div_pos hη (by positivity))
    obtain ⟨δ₁, hδ₁, h0⟩ := eventually_punctured_of_tendstoUniformlyOn_const
      ((fun u hu ↦ (hu0_unif u hu).filter_mono nhdsWithin_le_nhds)) hr
    refine ⟨min δ_data δ₁, lt_min hδ_data hδ₁, fun δ hδp hδl x hx ↦ ?_⟩
    have hMr : M_S * r ≤ r1_bd := by
      have h1 := (le_div_iff₀ hMS_pos).mp
        ((min_le_left (min (r1_bd / M_S) (rmax2 / K)) (η / (2 * C_u2 * K))).trans
          (min_le_left (r1_bd / M_S) (rmax2 / K)))
      rwa [mul_comm] at h1
    have hMr_max : M_S * r ≤ rmax1 := hMr.trans (min_le_right 1 rmax1)
    have hMr_1 : M_S * r ≤ 1 := hMr.trans (min_le_left 1 rmax1)
    have hr_le_1 : r ≤ 1 := (le_mul_of_one_le_left hr.le hMS1).trans hMr_1
    have hKr_max : K * r ≤ rmax2 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < K)).mp
        ((min_le_left (min (r1_bd / M_S) (rmax2 / K)) (η / (2 * C_u2 * K))).trans
          (min_le_right (r1_bd / M_S) (rmax2 / K)))
      rwa [mul_comm] at h1
    have hS0 : |savSField ε C_0 B (perturbedInitial ubar₀ ψ δ) - rbar₀| ≤ M_S * r :=
      (hS_lip (hcd_u0 δ) r hr.le hr_le_1
        (fun y hy ↦ (h0 δ hδp (hδl.trans_le (min_le_right _ _)) y hy).le)).trans
        (mul_le_mul_of_nonneg_right hLS_le hr.le)
    obtain ⟨hu1_b, hr1_b⟩ := hest1 (perturbedInitial_isBoundaryCompatible ubar₀ hψ_compat δ)
      (hstep1 δ hδp (hδl.trans_le (min_le_left _ _))) (M_S * r) (by positivity) hMr_max
      (fun y hy ↦ (h0 δ hδp (hδl.trans_le (min_le_right _ _)) y hy).le.trans
        (le_mul_of_one_le_left hr.le hMS1)) hS0
    have hb2 := (hest2 (hstep1 δ hδp (hδl.trans_le (min_le_left _ _))).1
      (hstep2 δ hδp (hδl.trans_le (min_le_left _ _))) (K * r) (by positivity) hKr_max
      (fun y hy ↦ (hu1_b y hy).trans (by
        have h1 : C_u1 ≤ max 1 (max C_u1 C_r1) :=
          (le_max_left C_u1 C_r1).trans (le_max_right 1 _)
        have h2 : C_u1 * M_S ≤ K := by dsimp [K]; nlinarith
        nlinarith))
      (hr1_b.trans (by
        have h1 : C_r1 ≤ max 1 (max C_u1 C_r1) :=
          (le_max_right C_u1 C_r1).trans (le_max_right 1 _)
        have h2 : C_r1 * M_S ≤ K := by dsimp [K]; nlinarith
        nlinarith))).1 x hx
    have hCr : C_u2 * (K * r) ≤ η / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C_u2 * K)).mp
        (min_le_right (min (r1_bd / M_S) (rmax2 / K)) (η / (2 * C_u2 * K)))
      dsimp [r]; nlinarith
    linarith
  obtain ⟨δ_lt, hδ_lt, hlt_all⟩ :=
    persist_strict_lt_of_tendstoUniformlyOn hu2_unif hu1_unif hubar_dec
  refine ⟨hu1_unif, hu2_unif, min δ_adm δ_lt, lt_min hδ_adm hδ_lt, fun δ hδp hδl ↦ ?_⟩
  obtain ⟨hadm, hlap⟩ := hadm_all δ hδp (hδl.trans_le (min_le_left _ _))
  exact ⟨hadm, hlap, hlt_all δ hδp (hδl.trans_le (min_le_right _ _))⟩

end

end Papers.arxiv_2609_19023
