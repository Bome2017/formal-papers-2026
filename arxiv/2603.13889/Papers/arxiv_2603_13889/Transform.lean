module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kaczorowski, Alberto Perelli, "A note
   on the invariants of the $L$-functions", arXiv:2603.13889v1, https://arxiv.org/abs/2603.13889v1,
   DOI: https://doi.org/10.7169/facm/240908-15-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13889.CommonFactors

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Constructive Transformation of Functional-Equation-Equivalent Gamma Factors

Formalizes the Kaczorowski–Perelli (2000) transformation theorem used in Section 1 and Section 3 of
J. Kaczorowski and A. Perelli, *A note on the invariants of the $L$-functions*
(`arXiv:2603.13889v1`):

1. **General admissible Gamma factors (`formulaReachable_of_functionalEquationEquiv`)**: if two
   admissible `GammaFactor`s $g_1, g_2$ satisfy `FunctionalEquationEquiv g₁ g₂`
   ($g_1(s) = c\,g_2(s)$ with $c \ne 0$ and $\omega_2 = \omega_1 \overline{c} / c$), then
   $1 \cdot g_1$ can be transformed by a finite sequence of Legendre–Gauss multiplication moves and
   Euler factorial moves (`FormulaReachable`) into a constant-extended Gamma factor
   $\kappa \cdot g_2$ with $\kappa \ne 0$.
2. **Reduced and commensurable ($h_F = 1$) Gamma factors
   (`multSymmReachable_of_isReduced_functionalEquationEquiv`,
   `multSymmReachable_of_commensurable_functionalEquationEquiv`)**: when $g_1, g_2$ are both reduced
   ($0 \le \mathrm{Re}(\mu_j) < 1$) or have mutually commensurable scales
   ($\lambda_i / \lambda_j \in \mathbb{Q}$), $1 \cdot g_1$ transforms into $1 \cdot g_2$ using
   *only* the Legendre–Gauss multiplication formula and its inverse (`MultSymmReachable`), without
   any application of the factorial formula (proving both remarks in Section 1 of
   `arXiv:2603.13889v1`).

## Main declarations

- `multSymmReachable_of_isReduced_functionalEquationEquiv`,
  `multSymmReachable_of_commensurable_functionalEquationEquiv`: pure-multiplication transformations
  between functional-equation-equivalent reduced or commensurable ($h_F = 1$) Gamma factors.
- `formulaReachable_of_functionalEquationEquiv`: constructive reachability from
  `RationalGammaFactor.ofGammaFactor g₁` to
  `{ leadCoeff := κ, zeros := 0, poles := 0, gamma := g₂ }` ($\kappa \ne 0$) for any
  functional-equation-equivalent admissible Gamma factors.
- `basicInvariants_eq_of_functionalEquationEquiv`: equality of `BasicInvariants` for
  functional-equation-equivalent admissible Gamma factors.

## Source correspondence

- `note-invar.tex` (`arXiv:2603.13889v1`):
  - Section 1 ($h_F = 1$ and reduced cases avoiding the factorial formula, citing
    Kaczorowski–Perelli 2000, Theorem 1): `multSymmReachable_of_isReduced_functionalEquationEquiv`,
    `multSymmReachable_of_commensurable_functionalEquationEquiv`.
  - Section 1 & Section 3 (transforming $\gamma(s)$ to a constant multiple of $\gamma'(s)$ via
    multiplication and factorial formulae): `formulaReachable_of_functionalEquationEquiv`,
    `basicInvariants_eq_of_functionalEquationEquiv`.

## Formalization Notes

None.
-/

public section

open Complex Filter Polynomial Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2603_13889

open SelbergClass

/-! ### 1. Asymptotic Conductor Matching and Polynomial / Root-Number Alignment -/

private lemma prod_sub_bounds (Z : Multiset ℂ) {σ : ℝ}
    (hσ : ∀ α ∈ Z, ‖α‖ + 1 ≤ σ) :
    1 ≤ ‖((Z.map fun α ↦ (σ : ℂ) - α).prod)‖ ∧
      ‖((Z.map fun α ↦ (σ : ℂ) - α).prod)‖ ≤ (2 * σ) ^ Z.card := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons α Z ih =>
    have hα : ‖α‖ + 1 ≤ σ := hσ α (Multiset.mem_cons_self _ _)
    have hσ_nonneg : 0 ≤ σ := le_trans (by positivity) hα
    obtain ⟨hlo, hhi⟩ := ih fun β hβ ↦ hσ β (Multiset.mem_cons_of_mem hβ)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    have h1 : 1 ≤ ‖(σ : ℂ) - α‖ := by
      calc (1 : ℝ) ≤ σ - ‖α‖ := by linarith
        _ = ‖(σ : ℂ)‖ - ‖α‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ_nonneg]
        _ ≤ ‖(σ : ℂ) - α‖ := norm_sub_norm_le _ _
    have h2 : ‖(σ : ℂ) - α‖ ≤ 2 * σ := by
      calc ‖(σ : ℂ) - α‖ ≤ ‖(σ : ℂ)‖ + ‖α‖ := norm_sub_le _ _
        _ = σ + ‖α‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ_nonneg]
        _ ≤ 2 * σ := by linarith
    refine ⟨?_, ?_⟩
    · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ ‖(σ : ℂ) - α‖ * ‖(Z.map fun β ↦ (σ : ℂ) - β).prod‖ :=
          mul_le_mul h1 hlo zero_le_one (le_trans zero_le_one h1)
    · exact mul_le_mul h2 hhi (norm_nonneg _) (by positivity)

private lemma conductor_eq_of_rpow_poly_eq {Q₁ Q₂ : ℝ} (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂)
    {k : ℂ} (hk : k ≠ 0) {u₁ u₂ : RationalGammaFactor}
    (hu₁ : u₁.leadCoeff ≠ 0) (hu₂ : u₂.leadCoeff ≠ 0)
    (heq : ∀ s : ℂ, 0 < s.re →
      (Q₁ : ℂ) ^ (-s) * polyFactor u₂ s = k * ((Q₂ : ℂ) ^ (-s) * polyFactor u₁ s)) :
    Q₁ = Q₂ := by
  have hnot_gt : ∀ {A B : ℝ} {m : ℂ} {pA pB : RationalGammaFactor},
      0 < A → 0 < B → m ≠ 0 → pA.leadCoeff ≠ 0 → pB.leadCoeff ≠ 0 →
      (∀ σ : ℝ, 0 < σ → (B / A) ^ σ * ‖polyFactor pB (σ : ℂ)‖ =
        ‖m‖ * ‖polyFactor pA (σ : ℂ)‖) →
      ¬ A < B := by
    intro A B m pA pB hA hB hm hpA hpB hnorm hlt
    let r : ℝ := B / A
    have hr1 : 1 < r := (one_lt_div hA).mpr hlt
    let d : ℕ := pA.zeros.card
    have hlim : Tendsto (fun σ : ℝ ↦ (2 * σ) ^ d / r ^ σ) atTop (𝓝 0) := by
      have hlog : 0 < Real.log r := Real.log_pos hr1
      have h_exp := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) (Real.log r) hlog
      have h_scale := h_exp.const_mul ((2 : ℝ) ^ d)
      rw [mul_zero] at h_scale
      refine h_scale.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      rw [mul_pow, div_eq_mul_inv, ← Real.rpow_natCast σ d, ← Real.rpow_neg (by positivity),
        Real.rpow_def_of_pos hσ, Real.rpow_def_of_pos (by positivity)]
      ring_nf
    let M0 : ℝ :=
      max (pA.zeros.map fun α ↦ ‖α‖).sum (pB.zeros.map fun α ↦ ‖α‖).sum + 1
    have hbound_eventually : ∀ᶠ σ : ℝ in atTop,
        ‖pB.leadCoeff‖ ≤ ‖m‖ * ‖pA.leadCoeff‖ * ((2 * σ) ^ d / r ^ σ) := by
      filter_upwards [eventually_gt_atTop (max M0 1)] with σ hσ
      have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hσ.le)
      have hσM : M0 ≤ σ := le_trans (le_max_left _ _) hσ.le
      have hZA : ∀ α ∈ pA.zeros, ‖α‖ + 1 ≤ σ := fun α hα ↦ by
        have hle : ‖α‖ ≤ (pA.zeros.map fun β ↦ ‖β‖).sum :=
          Multiset.single_le_sum
            (fun x hx ↦ by obtain ⟨γ, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg γ)
            ‖α‖ (Multiset.mem_map.mpr ⟨α, hα, rfl⟩)
        have hle2 : (pA.zeros.map fun β ↦ ‖β‖).sum ≤
            max (pA.zeros.map fun β ↦ ‖β‖).sum (pB.zeros.map fun β ↦ ‖β‖).sum :=
          le_max_left _ _
        dsimp only [M0] at hσM; linarith
      have hZB : ∀ β ∈ pB.zeros, ‖β‖ + 1 ≤ σ := fun β hβ ↦ by
        have hle : ‖β‖ ≤ (pB.zeros.map fun α ↦ ‖α‖).sum :=
          Multiset.single_le_sum
            (fun x hx ↦ by obtain ⟨γ, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg γ)
            ‖β‖ (Multiset.mem_map.mpr ⟨β, hβ, rfl⟩)
        have hle2 : (pB.zeros.map fun α ↦ ‖α‖).sum ≤
            max (pA.zeros.map fun α ↦ ‖α‖).sum (pB.zeros.map fun α ↦ ‖α‖).sum :=
          le_max_right _ _
        dsimp only [M0] at hσM; linarith
      obtain ⟨_, hA_hi⟩ := prod_sub_bounds pA.zeros hZA
      obtain ⟨hB_lo, _⟩ := prod_sub_bounds pB.zeros hZB
      have hr_pos : 0 < r ^ σ := Real.rpow_pos_of_pos (by positivity) σ
      have h1 : r ^ σ * ‖pB.leadCoeff‖ ≤ r ^ σ * ‖polyFactor pB (σ : ℂ)‖ := by
        rw [polyFactor_def, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
        calc ‖pB.leadCoeff‖ = ‖pB.leadCoeff‖ * 1 := (mul_one _).symm
          _ ≤ ‖pB.leadCoeff‖ * ‖(pB.zeros.map fun α ↦ (σ : ℂ) - α).prod‖ :=
            mul_le_mul_of_nonneg_left hB_lo (norm_nonneg _)
      have h2 : ‖m‖ * ‖polyFactor pA (σ : ℂ)‖ ≤ ‖m‖ * ‖pA.leadCoeff‖ * (2 * σ) ^ d := by
        rw [polyFactor_def, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hA_hi (norm_nonneg _)) (norm_nonneg _)
      rw [hnorm σ hσ_pos] at h1
      have h3 : r ^ σ * ‖pB.leadCoeff‖ ≤ ‖m‖ * ‖pA.leadCoeff‖ * (2 * σ) ^ d := h1.trans h2
      rw [mul_div_assoc', le_div_iff₀ hr_pos, mul_comm]
      linarith
    have hlim_rhs : Tendsto (fun σ : ℝ ↦ ‖m‖ * ‖pA.leadCoeff‖ * ((2 * σ) ^ d / r ^ σ))
        atTop (𝓝 0) := by
      simpa using hlim.const_mul (‖m‖ * ‖pA.leadCoeff‖)
    have hle0 : ‖pB.leadCoeff‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hbound_eventually
    exact norm_ne_zero_iff.mpr hpB (le_antisymm hle0 (norm_nonneg _))
  have hnorm_rel : ∀ (A B : ℝ) (m : ℂ) (pA pB : RationalGammaFactor),
      0 < A → 0 < B →
      (∀ σ : ℝ, 0 < σ → (A : ℂ) ^ (-(σ : ℂ)) * polyFactor pB (σ : ℂ) =
        m * ((B : ℂ) ^ (-(σ : ℂ)) * polyFactor pA (σ : ℂ))) →
      ∀ σ : ℝ, 0 < σ → (B / A) ^ σ * ‖polyFactor pB (σ : ℂ)‖ = ‖m‖ * ‖polyFactor pA (σ : ℂ)‖ := by
    intro A B m pA pB hA hB heqAB σ hσ
    have h1 := congr_arg norm (heqAB σ hσ)
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hA (-(σ : ℂ)),
      Complex.norm_cpow_eq_rpow_re_of_pos hB (-(σ : ℂ)), Complex.neg_re, Complex.ofReal_re] at h1
    have h2 := congr_arg (fun x : ℝ ↦ B ^ σ * x) h1
    rw [Real.div_rpow hB.le hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le]
    calc B ^ σ * A ^ (-σ) * ‖polyFactor pB (σ : ℂ)‖
        = B ^ σ * (A ^ (-σ) * ‖polyFactor pB (σ : ℂ)‖) := by ring
      _ = B ^ σ * (‖m‖ * (B ^ (-σ) * ‖polyFactor pA (σ : ℂ)‖)) := h2
      _ = ‖m‖ * ((B ^ σ * B ^ (-σ)) * ‖polyFactor pA (σ : ℂ)‖) := by ring
      _ = ‖m‖ * ‖polyFactor pA (σ : ℂ)‖ := by
        rw [← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero, one_mul]
  have h12 : ¬ Q₁ < Q₂ :=
    hnot_gt hQ₁ hQ₂ hk hu₁ hu₂
      (hnorm_rel Q₁ Q₂ k u₁ u₂ hQ₁ hQ₂ fun σ hσ ↦ heq (σ : ℂ) (by simpa using hσ))
  have h21 : ¬ Q₂ < Q₁ :=
    hnot_gt hQ₂ hQ₁ (inv_ne_zero hk) hu₂ hu₁
      (hnorm_rel Q₂ Q₁ k⁻¹ u₂ u₁ hQ₂ hQ₁ fun σ hσ ↦ by
        have h := heq (σ : ℂ) (by simpa using hσ)
        have h' := congr_arg (fun z : ℂ ↦ k⁻¹ * z) h
        rw [inv_mul_cancel_left₀ hk] at h'
        linear_combination h'.symm)
  exact le_antisymm (not_lt.mp h21) (not_lt.mp h12)

private lemma poleCount_eq_outside_zeros_of_inv_eval {g₁ g₂ : GammaFactor}
    (heq : FunctionalEquationEquiv g₁ g₂) {rg₁ rg₂ : RationalGammaFactor}
    (hadm_rg₁ : rg₁.IsAdmissible) (hadm_rg₂ : rg₂.IsAdmissible)
    (hinv_rg₁ : ∀ z : ℂ, (rg₁.gamma.eval z)⁻¹ = polyFactor rg₁ z * (g₁.eval z)⁻¹)
    (hinv_rg₂ : ∀ z : ℂ, (rg₂.gamma.eval z)⁻¹ = polyFactor rg₂ z * (g₂.eval z)⁻¹)
    {z : ℂ} (hz : z ∉ rg₁.zeros.toFinset ∪ rg₂.zeros.toFinset) :
    poleCount rg₁.gamma z = poleCount rg₂.gamma z := by
  classical
  rw [functionalEquationEquiv_def] at heq
  obtain ⟨c, hc, heval, _⟩ := heq
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset, Multiset.mem_toFinset] at hz
  have hpf1_z : polyFactor rg₁ z ≠ 0 := polyFactor_ne_zero hadm_rg₁.leadCoeff_ne_zero hz.1
  have hpf2_z : polyFactor rg₂ z ≠ 0 := polyFactor_ne_zero hadm_rg₂.leadCoeff_ne_zero hz.2
  let φ : ℂ → ℂ := fun s ↦ polyFactor rg₁ s * c⁻¹ * (polyFactor rg₂ s)⁻¹
  have hφ_cont : ContinuousAt φ z :=
    (((continuous_polyFactor rg₁).continuousAt.mul continuousAt_const).mul
      ((continuous_polyFactor rg₂).continuousAt.inv₀ hpf2_z))
  have hφ_ne : φ z ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpf1_z (inv_ne_zero hc)) (inv_ne_zero hpf2_z)
  refine poleCount_eq_of_eventually_ratio_ne_zero
    hadm_rg₁.gamma_isAdmissible hadm_rg₂.gamma_isAdmissible hφ_cont hφ_ne ?_
  have hev_ne : ∀ᶠ s in 𝓝[≠] z, polyFactor rg₂ s ≠ 0 :=
    ((continuous_polyFactor rg₂).continuousAt.eventually_ne hpf2_z).filter_mono
      (nhdsWithin_le_nhds (s := {z}ᶜ))
  filter_upwards [hev_ne] with s hs2
  rw [hinv_rg₁ s, hinv_rg₂ s, heval s, mul_inv]
  dsimp [φ]
  field_simp [hc, hs2]

private lemma descendants_match_of_common_factors {g₁ g₂ : GammaFactor}
    (hg₂ : g₂.IsAdmissible) (heq : FunctionalEquationEquiv g₁ g₂)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    {rg₁ rg₂ u₁ u₂ : RationalGammaFactor}
    (hlead₁ : rg₁.leadCoeff = (κ₁ : ℂ)) (hlead₂ : rg₂.leadCoeff = (κ₂ : ℂ))
    (hadm_rg₁ : rg₁.IsAdmissible) (hadm_rg₂ : rg₂.IsAdmissible)
    (hp_rg₁ : rg₁.poles = 0) (hp_rg₂ : rg₂.poles = 0)
    (hω_rg₁ : rg₁.gamma.omega = g₁.omega) (hω_rg₂ : rg₂.gamma.omega = g₂.omega)
    (hinv_rg₁ : ∀ z : ℂ, (rg₁.gamma.eval z)⁻¹ = polyFactor rg₁ z * (g₁.eval z)⁻¹)
    (hinv_rg₂ : ∀ z : ℂ, (rg₂.gamma.eval z)⁻¹ = polyFactor rg₂ z * (g₂.eval z)⁻¹)
    (hm₁ : MultReachable rg₁ u₁) (hm₂ : MultReachable rg₂ u₂)
    (hadm_u₁ : u₁.IsAdmissible) (hadm_u₂ : u₂.IsAdmissible)
    (hfac_eq : u₁.gamma.factors = u₂.gamma.factors) :
    u₁.leadCoeff = (κ₁ : ℂ) ∧ u₂.leadCoeff = (κ₂ : ℂ) ∧
    u₁.zeros = u₂.zeros ∧ u₁.poles = 0 ∧ u₂.poles = 0 ∧
    u₁.gamma = u₂.gamma := by
  rw [functionalEquationEquiv_def] at heq
  obtain ⟨c, hc, heval, hω⟩ := heq
  obtain ⟨hl_u₁, hz_u₁, hp_u₁, M₁, hM₁, hm_eval₁, hm_ω₁⟩ :=
    hm₁.exists_const_inv_eval hadm_rg₁
  obtain ⟨hl_u₂, hz_u₂, hp_u₂, M₂, hM₂, hm_eval₂, hm_ω₂⟩ :=
    hm₂.exists_const_inv_eval hadm_rg₂
  have hpf_u₁ : ∀ s, polyFactor u₁ s = polyFactor rg₁ s := fun s ↦ by
    rw [polyFactor_def, polyFactor_def, hl_u₁, hz_u₁]
  have hpf_u₂ : ∀ s, polyFactor u₂ s = polyFactor rg₂ s := fun s ↦ by
    rw [polyFactor_def, polyFactor_def, hl_u₂, hz_u₂]
  set k : ℂ := M₁ / (M₂ * c)
  have hk : k ≠ 0 := div_ne_zero hM₁ (mul_ne_zero hM₂ hc)
  have hrel_re_pos : ∀ s : ℂ, 0 < s.re →
      (u₁.gamma.conductor : ℂ) ^ (-s) * polyFactor u₂ s =
        k * ((u₂.gamma.conductor : ℂ) ^ (-s) * polyFactor u₁ s) := by
    intro s hs
    have hprod_ne :
        (u₁.gamma.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod ≠ 0 := by
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp h0
      have hre : 0 < ((p.1 : ℂ) * s + p.2).re := by
        simpa using add_pos_of_pos_of_nonneg
          (mul_pos (hadm_u₁.gamma_isAdmissible.scale_pos hp) hs)
          (hadm_u₁.gamma_isAdmissible.shift_re_nonneg hp)
      exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hre) hp0
    have hg2_ne : (g₂.eval s)⁻¹ ≠ 0 := inv_ne_zero (hg₂.eval_ne_zero_of_re_pos hs)
    have h1 : (u₁.gamma.conductor : ℂ) ^ (-s) *
        (u₁.gamma.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod =
        M₁ * (polyFactor u₁ s * (c⁻¹ * (g₂.eval s)⁻¹)) := by
      rw [← GammaFactor.inv_eval_eq_prod, hm_eval₁ s, hinv_rg₁ s, ← hpf_u₁ s, heval s, mul_inv]
    have h2 : (u₂.gamma.conductor : ℂ) ^ (-s) *
        (u₁.gamma.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod =
        M₂ * (polyFactor u₂ s * (g₂.eval s)⁻¹) := by
      rw [hfac_eq, ← GammaFactor.inv_eval_eq_prod, hm_eval₂ s, hinv_rg₂ s, ← hpf_u₂ s]
    have hkM : k * M₂ = M₁ * c⁻¹ := by dsimp [k]; field_simp [hM₂, hc]
    have hcomb :
        ((u₁.gamma.conductor : ℂ) ^ (-s) * polyFactor u₂ s) *
            (M₂ * (u₁.gamma.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod *
              (g₂.eval s)⁻¹) =
          (k * ((u₂.gamma.conductor : ℂ) ^ (-s) * polyFactor u₁ s)) *
            (M₂ * (u₁.gamma.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod *
              (g₂.eval s)⁻¹) := by
      calc _ = ((u₁.gamma.conductor : ℂ) ^ (-s) *
              (u₁.gamma.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod) *
              (M₂ * (polyFactor u₂ s * (g₂.eval s)⁻¹)) := by ring
        _ = (M₁ * (polyFactor u₁ s * (c⁻¹ * (g₂.eval s)⁻¹))) *
              ((u₂.gamma.conductor : ℂ) ^ (-s) *
                (u₁.gamma.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod) := by
              rw [h1, h2]
        _ = ((M₁ * c⁻¹) * ((u₂.gamma.conductor : ℂ) ^ (-s) * polyFactor u₁ s)) *
              ((u₁.gamma.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod *
                (g₂.eval s)⁻¹) := by ring
        _ = _ := by rw [← hkM]; ring
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hM₂ hprod_ne) hg2_ne) hcomb
  have hQ_eq : u₁.gamma.conductor = u₂.gamma.conductor :=
    conductor_eq_of_rpow_poly_eq hadm_u₁.gamma_isAdmissible.conductor_pos
      hadm_u₂.gamma_isAdmissible.conductor_pos hk
      hadm_u₁.leadCoeff_ne_zero hadm_u₂.leadCoeff_ne_zero hrel_re_pos
  have hpoly_eq : u₂.numPoly = Polynomial.C k * u₁.numPoly := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    have hinj : Function.Injective fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ)) :=
      fun a b h ↦ Nat.succ_injective (Nat.cast_injective h)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, eval_numPoly]
    have hs : 0 < (((n + 1 : ℕ) : ℂ)).re := by
      simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re]
      positivity
    have hrel := hrel_re_pos ((n + 1 : ℕ) : ℂ) hs
    rw [hQ_eq] at hrel
    have hQ_ne : (u₂.gamma.conductor : ℂ) ^ (-((n + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr hadm_u₂.gamma_isAdmissible.conductor_pos.ne')]
      exact Complex.exp_ne_zero _
    exact mul_left_cancel₀ hQ_ne (by linear_combination hrel)
  have hzeros_eq : u₁.zeros = u₂.zeros := by
    have hrt := congrArg Polynomial.roots hpoly_eq
    rw [RationalGammaFactor.roots_numPoly hadm_u₂.leadCoeff_ne_zero,
      Polynomial.roots_C_mul _ hk,
      RationalGammaFactor.roots_numPoly hadm_u₁.leadCoeff_ne_zero] at hrt
    exact hrt.symm
  have homega_eq : u₁.gamma.omega = u₂.gamma.omega := by
    have hlc := congrArg Polynomial.leadingCoeff hpoly_eq
    rw [RationalGammaFactor.leadingCoeff_numPoly, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, RationalGammaFactor.leadingCoeff_numPoly,
      hl_u₁, hlead₁, hl_u₂, hlead₂] at hlc
    dsimp [k] at hlc
    have hlc' : (κ₂ : ℂ) * (M₂ * c) = M₁ * (κ₁ : ℂ) := by
      field_simp [hM₂, hc] at hlc
      linear_combination hlc
    have hlc_conj : (κ₂ : ℂ) * (starRingEnd ℂ M₂ * starRingEnd ℂ c) =
        starRingEnd ℂ M₁ * (κ₁ : ℂ) := by
      have hc1 := congrArg (starRingEnd ℂ) hlc'
      simpa [map_mul, Complex.conj_ofReal] using hc1
    have hκ₁_ne : (κ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₁.ne'
    have hκ₂_ne : (κ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₂.ne'
    have hcross : starRingEnd ℂ M₁ * (M₂ * c) =
        M₁ * (starRingEnd ℂ M₂ * starRingEnd ℂ c) := by
      refine mul_left_cancel₀ (mul_ne_zero hκ₁_ne hκ₂_ne) ?_
      calc ((κ₁ : ℂ) * (κ₂ : ℂ)) * (starRingEnd ℂ M₁ * (M₂ * c))
          = (starRingEnd ℂ M₁ * (κ₁ : ℂ)) * ((κ₂ : ℂ) * (M₂ * c)) := by ring
        _ = ((κ₂ : ℂ) * (starRingEnd ℂ M₂ * starRingEnd ℂ c)) * (M₁ * (κ₁ : ℂ)) := by
              rw [← hlc_conj, hlc']
        _ = ((κ₁ : ℂ) * (κ₂ : ℂ)) * (M₁ * (starRingEnd ℂ M₂ * starRingEnd ℂ c)) := by ring
    rw [hm_ω₁, hω_rg₁, hm_ω₂, hω_rg₂, hω]
    field_simp [hM₁, hM₂, hc]
    linear_combination g₁.omega * hcross
  exact ⟨hl_u₁.trans hlead₁, hl_u₂.trans hlead₂,
    hzeros_eq, hp_u₁.trans hp_rg₁, hp_u₂.trans hp_rg₂,
    GammaFactor.ext homega_eq hQ_eq hfac_eq⟩

private lemma reduced_descendants_match {g₁ g₂ : GammaFactor}
    (hg₂ : g₂.IsAdmissible) (heq : FunctionalEquationEquiv g₁ g₂)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    {rg₁ rg₂ : RationalGammaFactor}
    (hlead₁ : rg₁.leadCoeff = (κ₁ : ℂ)) (hlead₂ : rg₂.leadCoeff = (κ₂ : ℂ))
    (hadm_rg₁ : rg₁.IsAdmissible) (hred_rg₁ : rg₁.gamma.IsReduced)
    (hadm_rg₂ : rg₂.IsAdmissible) (hred_rg₂ : rg₂.gamma.IsReduced)
    (hp_rg₁ : rg₁.poles = 0) (hp_rg₂ : rg₂.poles = 0)
    (hω_rg₁ : rg₁.gamma.omega = g₁.omega) (hω_rg₂ : rg₂.gamma.omega = g₂.omega)
    (hinv_rg₁ : ∀ z : ℂ, (rg₁.gamma.eval z)⁻¹ = polyFactor rg₁ z * (g₁.eval z)⁻¹)
    (hinv_rg₂ : ∀ z : ℂ, (rg₂.gamma.eval z)⁻¹ = polyFactor rg₂ z * (g₂.eval z)⁻¹) :
    ∃ u₁ u₂ : RationalGammaFactor,
      MultReachable rg₁ u₁ ∧ MultReachable rg₂ u₂ ∧
      u₁.leadCoeff = (κ₁ : ℂ) ∧ u₂.leadCoeff = (κ₂ : ℂ) ∧
      u₁.zeros = u₂.zeros ∧ u₁.poles = 0 ∧ u₂.poles = 0 ∧
      u₁.gamma = u₂.gamma := by
  classical
  let Z : Finset ℂ := rg₁.zeros.toFinset ∪ rg₂.zeros.toFinset
  obtain ⟨u₁, u₂, hm₁, hm₂, hadm_u₁, hadm_u₂, hfac_eq⟩ :=
    exists_common_factors_of_poleCount_eq Z hadm_rg₁ hred_rg₁ hadm_rg₂ hred_rg₂
      fun _ hz ↦ poleCount_eq_outside_zeros_of_inv_eval heq hadm_rg₁ hadm_rg₂ hinv_rg₁ hinv_rg₂ hz
  have hmatch := descendants_match_of_common_factors hg₂ heq hκ₁ hκ₂ hlead₁ hlead₂
    hadm_rg₁ hadm_rg₂ hp_rg₁ hp_rg₂ hω_rg₁ hω_rg₂ hinv_rg₁ hinv_rg₂ hm₁ hm₂ hadm_u₁ hadm_u₂
    hfac_eq
  exact ⟨u₁, u₂, hm₁, hm₂, hmatch⟩

/-! ### 2. Pure-Multiplication Theorems and General Reachability -/

/-- **Reduced-Case Transformation (`arXiv:2603.13889v1`, Section 1, citing Kaczorowski–Perelli
2000, Theorem 1).** When $g_1$ and $g_2$ are *reduced* ($0 \le \mathrm{Re}(\mu_j) < 1$) and
functional-equation equivalent, `1 · g₁` transforms to `1 · g₂` using *only* the Legendre–Gauss
multiplication formula and its inverse (`MultSymmReachable`), with $R(s) \equiv 1$ throughout. -/
theorem multSymmReachable_of_isReduced_functionalEquationEquiv {g₁ g₂ : GammaFactor}
    (hred₁ : g₁.IsReduced) (hred₂ : g₂.IsReduced)
    (heq : FunctionalEquationEquiv g₁ g₂) :
    MultSymmReachable (RationalGammaFactor.ofGammaFactor g₁)
      (RationalGammaFactor.ofGammaFactor g₂) := by
  obtain ⟨u₁, u₂, hm₁, hm₂, hl₁, hl₂, hz, hp₁, hp₂, hgam⟩ :=
    reduced_descendants_match hred₂.isAdmissible heq zero_lt_one zero_lt_one
      (by simp) (by simp)
      ((RationalGammaFactor.isAdmissible_ofGammaFactor_iff g₁).mpr hred₁.isAdmissible)
      (by simpa using hred₁)
      ((RationalGammaFactor.isAdmissible_ofGammaFactor_iff g₂).mpr hred₂.isAdmissible)
      (by simpa using hred₂)
      (by simp) (by simp) (by simp) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hu_eq : u₁ = u₂ :=
    RationalGammaFactor.ext (hl₁.trans hl₂.symm) hz (hp₁.trans hp₂.symm) hgam
  exact hm₁.multSymmReachable.trans (hu_eq ▸ hm₂.multSymmReachable.symm)

/-- **Commensurable ($h_F = 1$) Transformation (`arXiv:2603.13889v1`, Section 1, citing
Kaczorowski–Perelli 2000, Theorem 1).** When all scales $\lambda_j$ of $g_1$ are mutually
commensurable ($\lambda_i / \lambda_j \in \mathbb{Q}$) and $g_1, g_2$ are functional-equation
equivalent admissible Gamma factors, `1 · g₁` transforms to `1 · g₂` using *only* the
Legendre–Gauss multiplication formula and its inverse (`MultSymmReachable`), without any
application of the factorial formula (even when shifts have $\mathrm{Re}(\mu_j) \ge 1$). -/
theorem multSymmReachable_of_commensurable_functionalEquationEquiv {g₁ g₂ : GammaFactor}
    (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (hcomm : ∀ p ∈ g₁.factors, ∀ q ∈ g₁.factors,
      ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * p.1 = (a : ℝ) * q.1)
    (heq : FunctionalEquationEquiv g₁ g₂) :
    MultSymmReachable (RationalGammaFactor.ofGammaFactor g₁)
      (RationalGammaFactor.ofGammaFactor g₂) := by
  let rg₁ := RationalGammaFactor.ofGammaFactor g₁
  let rg₂ := RationalGammaFactor.ofGammaFactor g₂
  have hadm₁ : rg₁.IsAdmissible := (RationalGammaFactor.isAdmissible_ofGammaFactor_iff g₁).mpr hg₁
  have hadm₂ : rg₂.IsAdmissible := (RationalGammaFactor.isAdmissible_ofGammaFactor_iff g₂).mpr hg₂
  have hpc : ∀ z : ℂ, poleCount rg₁.gamma z = poleCount rg₂.gamma z := fun z ↦
    poleCount_eq_outside_zeros_of_inv_eval heq hadm₁ hadm₂
      (fun _ ↦ by simp [rg₁]) (fun _ ↦ by simp [rg₂]) (by simp [rg₁, rg₂])
  obtain ⟨u₁, u₂, hm₁, hm₂, hadm_u₁, hadm_u₂, hfac_eq⟩ :=
    exists_common_factors_of_commensurable hadm₁ hadm₂ (by simpa [rg₁] using hcomm) hpc
  obtain ⟨hl₁, hl₂, hz, hp₁, hp₂, hgam⟩ := descendants_match_of_common_factors hg₂ heq
    zero_lt_one zero_lt_one (by simp [rg₁]) (by simp [rg₂]) hadm₁ hadm₂
    (by simp [rg₁]) (by simp [rg₂]) (by simp [rg₁]) (by simp [rg₂])
    (fun _ ↦ by simp [rg₁]) (fun _ ↦ by simp [rg₂]) hm₁ hm₂ hadm_u₁ hadm_u₂ hfac_eq
  have hu_eq : u₁ = u₂ :=
    RationalGammaFactor.ext (hl₁.trans hl₂.symm) hz (hp₁.trans hp₂.symm) hgam
  exact hm₁.multSymmReachable.trans (hu_eq ▸ hm₂.multSymmReachable.symm)

/-- **Kaczorowski–Perelli (2000), Theorem 1 (general form used in `arXiv:2603.13889v1`,
Sections 1 & 3).** If $g_1, g_2$ are admissible `GammaFactor`s satisfying
`FunctionalEquationEquiv g₁ g₂`, then `1 · g₁` is reachable from a constant-extended Gamma factor
`κ · g₂` ($\kappa \ne 0$) via a finite sequence of multiplication and factorial steps
(`FormulaReachable`). -/
theorem formulaReachable_of_functionalEquationEquiv {g₁ g₂ : GammaFactor}
    (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (heq : FunctionalEquationEquiv g₁ g₂) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      FormulaReachable (RationalGammaFactor.ofGammaFactor g₁)
        { leadCoeff := κ, zeros := 0, poles := 0, gamma := g₂ } := by
  obtain ⟨κ₁, rg₁, hκ₁, hlead₁, hadm_rg₁, hred_rg₁, hp_rg₁, hω_rg₁, _, hreach_rg₁, hinv_rg₁⟩ :=
    exists_reduced_of_gammaFactor hg₁
  obtain ⟨κ₂, rg₂, hκ₂, hlead₂, hadm_rg₂, hred_rg₂, hp_rg₂, hω_rg₂, _, hreach_rg₂, hinv_rg₂⟩ :=
    exists_reduced_of_gammaFactor hg₂
  obtain ⟨u₁, u₂, hm₁, hm₂, hl₁, hl₂, hz, hp₁, hp₂, hgam⟩ :=
    reduced_descendants_match hg₂ heq hκ₁ hκ₂ hlead₁ hlead₂
      hadm_rg₁ hred_rg₁ hadm_rg₂ hred_rg₂ hp_rg₁ hp_rg₂ hω_rg₁ hω_rg₂ hinv_rg₁ hinv_rg₂
  let κ : ℂ := ((κ₁ / κ₂ : ℝ) : ℂ)
  have hκ_ne : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hκ₁ hκ₂).ne'
  have hu_eq : scaleLead κ u₂ = u₁ := by
    refine RationalGammaFactor.ext ?_ (by simp [hz]) (by simp [hp₁, hp₂]) (by simp [hgam])
    rw [scaleLead_leadCoeff, hl₁, hl₂]
    dsimp [κ]
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hκ₂.ne']
  have hscale_start :
      scaleLead κ (RationalGammaFactor.ofGammaFactor g₂) =
        { leadCoeff := κ, zeros := 0, poles := 0, gamma := g₂ } := by
    ext <;> simp
  have hreach_tot₁ : FormulaReachable (RationalGammaFactor.ofGammaFactor g₁) u₁ :=
    hreach_rg₁.trans hm₁.formulaReachable
  have hreach_tot₂ : FormulaReachable (RationalGammaFactor.ofGammaFactor g₂) u₂ :=
    hreach_rg₂.trans hm₂.formulaReachable
  have hreach_back := formulaReachable_scaleLead κ hreach_tot₂
  rw [hscale_start, hu_eq] at hreach_back
  exact ⟨κ, hκ_ne, hreach_tot₁.trans hreach_back.symm⟩

/-- Functional-equation-equivalent admissible Gamma factors have identical `BasicInvariants`
$(\omega^*, q, (H_n)_{n \in \mathbb{N}})$. -/
theorem basicInvariants_eq_of_functionalEquationEquiv {g₁ g₂ : GammaFactor}
    (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (heq : FunctionalEquationEquiv g₁ g₂) :
    basicInvariantsOfGammaFactor g₁ = basicInvariantsOfGammaFactor g₂ := by
  obtain ⟨κ, _, hreach⟩ := formulaReachable_of_functionalEquationEquiv hg₁ hg₂ heq
  have hid := basicInvariants_eq_of_formulaReachable hreach
  have hc1 : (RationalGammaFactor.ofGammaFactor g₁).IsConstant := by simp
  have hc2 : ({ leadCoeff := κ, zeros := 0, poles := 0, gamma := g₂ } :
      RationalGammaFactor).IsConstant := by
    rw [RationalGammaFactor.isConstant_def]
  rw [RationalGammaFactor.basicInvariants_eq_of_isConstant hc1,
    RationalGammaFactor.basicInvariants_eq_of_isConstant hc2] at hid
  simpa using hid

end Papers.arxiv_2603_13889
