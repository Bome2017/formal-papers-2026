module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1 (2026),
https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Mathlib.Probability.Distributions.Beta

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gamma, Beta, and Hardy-weight constants

Formalization of the Gamma, Beta, and integral constants appearing in the one-dimensional
critical fractional Hardy inequalities of Bogdan, Dyda, and Szczukiewicz
(`arXiv:2608.24389`, `cHi-3-arXiv.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2608.24389»`:

* `fracLapConst` — the normalizing constant $\mathcal{A}_\alpha$ of the one-dimensional fractional
  Laplacian, with `fracLapConst_def`, `fracLapConst_eq`, `fracLapConst_pos`, `fracLapConst_one`,
  `measurable_fracLapConst`, and `continuousOn_fracLapConst`.
* `kappaDelta` — the classical fractional Hardy constant $\kappa_\delta$, with `kappaDelta_def`,
  `kappaDelta_symm`, `kappaDelta_half_eq`, `kappaDelta_half_pos`, `kappaDelta_one_zero`, and
  `measurable_kappaDelta`.
* `gammaConst` — the half-line boundary integral constant $\gamma(\alpha, \rho)$, with
  `gammaConst_def`, `integrableOn_gammaConst`, `neg_gammaConst_eq_integral`, and
  `measurable_gammaConst`.
* `neg_gammaConst_eq_bogdanDyda`, `continuousOn_gammaConst`, and `neg_gammaConst_eq` — the
  Bogdan–Dyda `(2.2)` identity, continuity of $\gamma(\alpha, \rho)$ on
  $\{(\alpha, \rho) \mid 0 < \alpha < 2,\, -1 < \rho < \alpha\}$ via dominated convergence, and the
  Beta-sine evaluation of $-\gamma(\alpha, \rho)$ across the full parameter domain.
* `gammaConst_symm`, `gammaConst_half_alpha`, `gammaConst_one`,
  `neg_gammaConst_le_neg_gammaConst_mid`, `neg_gammaConst_mid_eq`, `neg_gammaConst_eq_beta_quot`,
  and `neg_gammaConst_eq_gamma_quot` — symmetry, special values, maximality at
  $\rho = (\alpha - 1) / 2$, and alternative Beta/Gamma quotient representations.
* `integrableOn_Ioi_one_add_rpow_neg`, `integral_Ioi_one_add_rpow_neg`,
  `integrableOn_Ioi_rpow_mul_one_add_rpow_neg`, `integral_Ioi_rpow_mul_one_add_rpow_neg`, and
  `fracLapConst_mul_neg_gammaConst_add_eq_kappaDelta` — half-line Beta integrals and the algebraic
  bridge identifying the fractional Laplacian weight constant with $\kappa_{-\beta}$.

## Source correspondence

* `\mathcal{A}_\alpha` (`cHi-3-arXiv.tex`, lines 142–143) ↔ `fracLapConst`.
* `\eqref{e.dkb}` and `\eqref{e.mkb}` (`cHi-3-arXiv.tex`, lines 163–191) ↔ `kappaDelta`,
  `kappaDelta_half_eq`.
* `\eqref{equation: gamma def}` (`cHi-3-arXiv.tex`, lines 1398–1400) ↔ `gammaConst`.
* `\eqref{equation: rownosc dla gammy}` (`cHi-3-arXiv.tex`, lines 1425–1428) ↔
  `neg_gammaConst_eq_bogdanDyda`.
* Lemma `\label{lemma: gamma laplasjan}` / `\eqref{equation: gamma laplasjan}`
  (`cHi-3-arXiv.tex`, lines 1405–1465) ↔ `neg_gammaConst_eq` and `continuousOn_gammaConst`.
* Corollary and Beta/Gamma identities (`cHi-3-arXiv.tex`, lines 1467–1486) ↔ `gammaConst_symm`,
  `gammaConst_half_alpha`, `gammaConst_one`, `neg_gammaConst_le_neg_gammaConst_mid`,
  `neg_gammaConst_mid_eq`, `neg_gammaConst_eq_beta_quot`, `neg_gammaConst_eq_gamma_quot`.
-/

@[expose] public section

namespace Papers.arxiv_2608_24389

open Filter MeasureTheory Set Topology

/-! ### The fractional Laplacian constant `fracLapConst` -/

/-- Normalizing constant $\mathcal{A}_\alpha$ of the one-dimensional fractional Laplacian. -/
noncomputable def fracLapConst (α : ℝ) : ℝ :=
  2 ^ α * Real.Gamma ((1 + α) / 2) * Real.pi ^ (-(1 / 2 : ℝ)) / |Real.Gamma (-α / 2)|

/-- Definitional unfolding of `fracLapConst`. -/
theorem fracLapConst_def (α : ℝ) :
    fracLapConst α =
      2 ^ α * Real.Gamma ((1 + α) / 2) * Real.pi ^ (-(1 / 2 : ℝ)) / |Real.Gamma (-α / 2)| :=
  rfl

/-- For `0 < α < 2`, `fracLapConst α` equals `Γ(α + 1) * sin (π * α / 2) / π`. -/
theorem fracLapConst_eq {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    fracLapConst α = Real.Gamma (α + 1) * Real.sin (Real.pi * α / 2) / Real.pi := by
  have hhalf₀ : 0 < α / 2 := by linarith
  have h1sub : 0 < 1 - α / 2 := by linarith
  have hΓhalf : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos hhalf₀
  have hΓ1sub : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos h1sub
  have hΓneg : Real.Gamma (-α / 2) = -(2 / α) * Real.Gamma (1 - α / 2) := by
    have hrec := Real.Gamma_add_one (s := -α / 2) (by linarith)
    rw [show -α / 2 + 1 = 1 - α / 2 by ring] at hrec
    have hne : (-α / 2 : ℝ) ≠ 0 := by linarith
    calc
      Real.Gamma (-α / 2) = (-α / 2) * Real.Gamma (-α / 2) / (-α / 2) :=
        (mul_div_cancel_left₀ _ hne).symm
      _ = Real.Gamma (1 - α / 2) / (-α / 2) := by rw [hrec]
      _ = -(2 / α) * Real.Gamma (1 - α / 2) := by ring
  have habs : |Real.Gamma (-α / 2)| = 2 / α * Real.Gamma (1 - α / 2) := by
    rw [hΓneg, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos hΓ1sub]
  have hdup := Real.Gamma_mul_Gamma_add_half (α / 2)
  rw [show α / 2 + 1 / 2 = (1 + α) / 2 by ring, show 2 * (α / 2) = α by ring,
    show 1 - α = -(α - 1) by ring] at hdup
  have hrefl := Real.Gamma_mul_Gamma_one_sub (α / 2)
  rw [show Real.pi * (α / 2) = Real.pi * α / 2 by ring] at hrefl
  have hsin : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ^ (-(1 / 2 : ℝ)) = (Real.sqrt Real.pi)⁻¹ := by
    rw [show (-(1 / 2 : ℝ)) = -(2⁻¹ : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le,
      Real.sqrt_eq_rpow, one_div]
  have hpow : (2 : ℝ) ^ α * (2 : ℝ) ^ (-(α - 1)) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show α + -(α - 1) = 1 by ring, Real.rpow_one]
  rw [fracLapConst_def, habs, hpi, Real.Gamma_add_one hα₀.ne']
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  calc
    2 ^ α * Real.Gamma ((1 + α) / 2) * (Real.sqrt Real.pi)⁻¹ / (2 / α * Real.Gamma (1 - α / 2))
        = (2 ^ α * (Real.Gamma (α / 2) * Real.Gamma ((1 + α) / 2)) * (Real.sqrt Real.pi)⁻¹) /
            (2 / α * (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2))) := by
          field_simp [hΓhalf.ne']
    _ = (2 ^ α * (Real.Gamma α * 2 ^ (-(α - 1)) * Real.sqrt Real.pi) * (Real.sqrt Real.pi)⁻¹) /
            (2 / α * (Real.pi / Real.sin (Real.pi * α / 2))) := by
          rw [hdup, hrefl]
    _ = (2 * Real.Gamma α) / (2 / α * (Real.pi / Real.sin (Real.pi * α / 2))) := by
          have hmul : 2 ^ α * (Real.Gamma α * 2 ^ (-(α - 1)) * Real.sqrt Real.pi) *
              (Real.sqrt Real.pi)⁻¹ = 2 * Real.Gamma α := by
            calc
              2 ^ α * (Real.Gamma α * 2 ^ (-(α - 1)) * Real.sqrt Real.pi) *
                  (Real.sqrt Real.pi)⁻¹
                  = (2 ^ α * 2 ^ (-(α - 1))) * Real.Gamma α *
                      (Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹) := by ring
              _ = 2 * Real.Gamma α * 1 := by rw [hpow, mul_inv_cancel₀ hsqrt]
              _ = 2 * Real.Gamma α := mul_one _
          rw [hmul]
    _ = α * Real.Gamma α * Real.sin (Real.pi * α / 2) / Real.pi := by
          field_simp [hα₀.ne', hsin.ne', Real.pi_pos.ne']

/-- For `0 < α < 2`, `fracLapConst α` is strictly positive. -/
theorem fracLapConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) : 0 < fracLapConst α := by
  rw [fracLapConst_eq hα₀ hα₂]
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  exact div_pos (mul_pos hΓ hsin) Real.pi_pos

/-- At `α = 1`, `fracLapConst 1 = 1 / π`. -/
theorem fracLapConst_one : fracLapConst 1 = 1 / Real.pi := by
  rw [fracLapConst_eq zero_lt_one one_lt_two]
  norm_num [Real.Gamma_two]

/-- `fracLapConst` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_fracLapConst : Measurable fracLapConst := by
  have h : fracLapConst = fun α : ℝ ↦
      2 ^ α * Real.Gamma ((1 + α) / 2) * Real.pi ^ (-(1 / 2 : ℝ)) / |Real.Gamma (-α / 2)| :=
    funext fracLapConst_def
  rw [h]
  fun_prop

/-- `fracLapConst` is continuous on `(0, 2)`. -/
theorem continuousOn_fracLapConst : ContinuousOn fracLapConst (Ioo 0 2) := by
  have hcont : ContinuousOn
      (fun α : ℝ ↦ Real.Gamma (α + 1) * Real.sin (Real.pi * α / 2) / Real.pi) (Ioo 0 2) := by
    refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ Real.pi_pos.ne'
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop) fun α hα ↦ ?_
    exact mem_Ioi.2 (by linarith [hα.1])
  exact hcont.congr fun α hα ↦ fracLapConst_eq hα.1 hα.2

/-! ### The Hardy constant `kappaDelta` -/

/-- The classical fractional Hardy weight constant $\kappa_\delta$ (with parameter $\alpha$). -/
noncomputable def kappaDelta (α δ : ℝ) : ℝ :=
  2 ^ α * Real.Gamma ((δ + α) / 2) * Real.Gamma ((1 - δ) / 2) /
    (Real.Gamma (δ / 2) * Real.Gamma ((1 - δ - α) / 2))

/-- Definitional unfolding of `kappaDelta`. -/
theorem kappaDelta_def (α δ : ℝ) :
    kappaDelta α δ =
      2 ^ α * Real.Gamma ((δ + α) / 2) * Real.Gamma ((1 - δ) / 2) /
        (Real.Gamma (δ / 2) * Real.Gamma ((1 - δ - α) / 2)) :=
  rfl

/-- Symmetry of `kappaDelta` about `δ = (1 - α) / 2`. -/
theorem kappaDelta_symm (α δ : ℝ) : kappaDelta α (1 - α - δ) = kappaDelta α δ := by
  simp only [kappaDelta_def]
  have h1 : (1 - α - δ + α) / 2 = (1 - δ) / 2 := by ring
  have h2 : (1 - (1 - α - δ)) / 2 = (δ + α) / 2 := by ring
  have h3 : (1 - α - δ) / 2 = (1 - δ - α) / 2 := by ring
  have h4 : (1 - (1 - α - δ) - α) / 2 = δ / 2 := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Value of `kappaDelta` at the midpoint `δ = (1 - α) / 2`. -/
theorem kappaDelta_half_eq (α : ℝ) :
    kappaDelta α ((1 - α) / 2) =
      2 ^ α * Real.Gamma ((1 + α) / 4) ^ 2 / Real.Gamma ((1 - α) / 4) ^ 2 := by
  simp only [kappaDelta_def]
  have h1 : ((1 - α) / 2 + α) / 2 = (1 + α) / 4 := by ring
  have h2 : (1 - (1 - α) / 2) / 2 = (1 + α) / 4 := by ring
  have h3 : (1 - α) / 2 / 2 = (1 - α) / 4 := by ring
  have h4 : (1 - (1 - α) / 2 - α) / 2 = (1 - α) / 4 := by ring
  rw [h1, h2, h3, h4, sq, sq]
  ring

/-- For `0 < α < 2` with `α ≠ 1`, `kappaDelta α ((1 - α) / 2)` is strictly positive. -/
theorem kappaDelta_half_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1) :
    0 < kappaDelta α ((1 - α) / 2) := by
  rw [kappaDelta_half_eq]
  have hnum : 0 < Real.Gamma ((1 + α) / 4) := Real.Gamma_pos_of_pos (by linarith)
  have hne : Real.Gamma ((1 - α) / 4) ≠ 0 := by
    refine Real.Gamma_ne_zero fun m hm ↦ ?_
    have hm1 : (m : ℝ) < 1 := by linarith
    have hm_lt : m < 1 := by exact_mod_cast hm1
    obtain rfl : m = 0 := Nat.lt_one_iff.1 hm_lt
    apply hα₁
    linarith
  exact div_pos (mul_pos (Real.rpow_pos_of_pos two_pos α) (sq_pos_of_pos hnum))
    (sq_pos_iff.2 hne)

/-- At `α = 1` and `δ = 0`, `kappaDelta 1 0 = 0`. -/
theorem kappaDelta_one_zero : kappaDelta 1 0 = 0 := by
  simp [kappaDelta_def, Real.Gamma_zero]

/-- `kappaDelta` is jointly Borel measurable in `(α, δ)`. -/
@[fun_prop]
theorem measurable_kappaDelta : Measurable (Function.uncurry kappaDelta) := by
  have h : Function.uncurry kappaDelta = fun p : ℝ × ℝ ↦
      2 ^ p.1 * Real.Gamma ((p.2 + p.1) / 2) * Real.Gamma ((1 - p.2) / 2) /
        (Real.Gamma (p.2 / 2) * Real.Gamma ((1 - p.2 - p.1) / 2)) := by
    funext p
    exact kappaDelta_def p.1 p.2
  rw [h]
  fun_prop

/-! ### The integral constant `gammaConst` -/

/-- The boundary integral constant
$\gamma(\alpha, \rho) := \int_0^1 (t^\rho - 1)(1 - t^{\alpha - 1 - \rho})(1 - t)^{-\alpha - 1}\,dt$.
-/
noncomputable def gammaConst (α ρ : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, (t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ)) / (1 - t) ^ (α + 1)

/-- Definitional unfolding of `gammaConst`. -/
theorem gammaConst_def (α ρ : ℝ) :
    gammaConst α ρ =
      ∫ t in Ioo (0 : ℝ) 1, (t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ)) / (1 - t) ^ (α + 1) :=
  rfl

private noncomputable def gammaIntegrand (α ρ t : ℝ) : ℝ :=
  (t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ)) / (1 - t) ^ (α + 1)

private noncomputable def rectMajorant (α₁ α₂ ρ₁ ρ₂ t : ℝ) : ℝ :=
  if t < 1 / 2 then
    2 ^ (α₂ + 1) * (1 + t ^ ρ₁ + t ^ (α₁ - ρ₂ - 1) + t ^ (α₁ - 1))
  else
    4 * (1 - t) ^ (1 - α₂)

private lemma abs_one_sub_rpow_le_two_mul {r t : ℝ} (hr₁ : -1 ≤ r) (hr₂ : r ≤ 2)
    (ht₁ : 1 / 2 ≤ t) (ht₂ : t < 1) : |1 - t ^ r| ≤ 2 * (1 - t) := by
  have ht0 : 0 < t := by linarith
  have h1t : 0 < 1 - t := by linarith
  rcases le_or_gt 0 r with hr | hr
  · have htr₁ : t ^ r ≤ 1 := Real.rpow_le_one ht0.le ht₂.le hr
    have htr₂ : t ^ (2 : ℝ) ≤ t ^ r := Real.rpow_le_rpow_of_exponent_ge ht0 ht₂.le hr₂
    rw [abs_of_nonneg (sub_nonneg.2 htr₁)]
    rw [Real.rpow_two] at htr₂
    have hsq : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    nlinarith
  · have htr₁ : 1 ≤ t ^ r := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht₂.le hr.le
    have htr₂ : t ^ r ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht₂.le hr₁
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htr₁)]
    rw [Real.rpow_neg_one] at htr₂
    have hinv : t⁻¹ - 1 = (1 - t) / t := by field_simp [ht0.ne']
    have hdiv : (1 - t) / t ≤ (1 - t) / (1 / 2) :=
      div_le_div_of_nonneg_left h1t.le (by norm_num) ht₁
    linarith

private lemma integrableOn_rpow_half {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioo 0 (1 / 2)) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
    (intervalIntegral.intervalIntegrable_rpow' hr)

private lemma integrableOn_rectMajorant {α₁ α₂ ρ₁ ρ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : α₂ < 2)
    (hρ₁ : -1 < ρ₁) (hρα : ρ₂ < α₁) :
    IntegrableOn (rectMajorant α₁ α₂ ρ₁ ρ₂) (Ioo 0 1) := by
  have hsplit : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 := by
    ext t
    simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · rintro ⟨h0, h1⟩
      rcases lt_or_ge t (1 / 2) with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 (1 / 2)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hsum : IntegrableOn
        (fun t : ℝ ↦ 2 ^ (α₂ + 1) * (1 + t ^ ρ₁ + t ^ (α₁ - ρ₂ - 1) + t ^ (α₁ - 1)))
        (Ioo 0 (1 / 2)) :=
      (((h1.add (integrableOn_rpow_half hρ₁)).add
        (integrableOn_rpow_half (by linarith))).add
          (integrableOn_rpow_half (by linarith))).const_mul _
    refine hsum.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [rectMajorant]
    rw [ite_eq_left_iff.2 fun h ↦ absurd ht.2 h]
  · have hbeta : IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ (2 - α₂ - 1))
        (Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨one_pos, by linarith⟩
    have hpow' : IntegrableOn (fun t : ℝ ↦ 4 * (t ^ ((1 : ℝ) - 1) * (1 - t) ^ (2 - α₂ - 1)))
        (Ico (1 / 2) 1) :=
      (hbeta.mono_set (Ico_subset_Ioo_left (by norm_num : (0 : ℝ) < 1 / 2))).const_mul 4
    have hpow : IntegrableOn (fun t : ℝ ↦ 4 * (1 - t) ^ (1 - α₂)) (Ico (1 / 2) 1) := by
      refine hpow'.congr_fun (fun t _ ↦ ?_) measurableSet_Ico
      dsimp only
      rw [sub_self, Real.rpow_zero, one_mul, show 2 - α₂ - 1 = 1 - α₂ by ring]
    refine hpow.congr_fun (fun t ht ↦ ?_) measurableSet_Ico
    dsimp only [rectMajorant]
    rw [ite_eq_right_iff.2 fun h ↦ absurd ht.1 (not_le_of_gt h)]

private lemma norm_gammaIntegrand_le_rectMajorant {α₁ α₂ ρ₁ ρ₂ α ρ t : ℝ}
    (hα₁ : α₁ ≤ α) (hα₂ : α ≤ α₂) (hα₀ : 0 < α) (hαlt : α < 2)
    (hρ₁ : ρ₁ ≤ ρ) (hρ₂ : ρ ≤ ρ₂) (hρgt : -1 < ρ) (hρα : ρ < α)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖gammaIntegrand α ρ t‖ ≤ rectMajorant α₁ α₂ ρ₁ ρ₂ t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  rw [Real.norm_eq_abs, gammaIntegrand, abs_div, abs_of_pos (Real.rpow_pos_of_pos h1t _)]
  rcases lt_or_ge t (1 / 2) with hhalf | hhalf
  · dsimp only [rectMajorant]
    rw [ite_eq_left_iff.2 fun h ↦ absurd hhalf h]
    have hden : (1 / 2 : ℝ) ^ (α + 1) ≤ (1 - t) ^ (α + 1) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
    have hden' : ((1 - t) ^ (α + 1))⁻¹ ≤ 2 ^ (α₂ + 1) := by
      calc
        ((1 - t) ^ (α + 1))⁻¹ ≤ ((1 / 2 : ℝ) ^ (α + 1))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hden
        _ = 2 ^ (α + 1) := by rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
        _ ≤ 2 ^ (α₂ + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hnum : |(t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ))| ≤
        1 + t ^ ρ + t ^ (α - 1 - ρ) + t ^ (α - 1) := by
      have hexp : (t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ)) =
          t ^ ρ - t ^ (α - 1) - 1 + t ^ (α - 1 - ρ) := by
        have hadd : t ^ ρ * t ^ (α - 1 - ρ) = t ^ (α - 1) := by
          rw [← Real.rpow_add ht0]
          congr 1
          ring
        linear_combination -hadd
      rw [hexp]
      have ha1 := abs_add_le (t ^ ρ - t ^ (α - 1) - 1) (t ^ (α - 1 - ρ))
      have ha2 := abs_sub (t ^ ρ - t ^ (α - 1)) 1
      have ha3 := abs_sub (t ^ ρ) (t ^ (α - 1))
      rw [abs_of_nonneg (Real.rpow_pos_of_pos ht0 _).le] at ha1
      rw [abs_one] at ha2
      rw [abs_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
        abs_of_nonneg (Real.rpow_pos_of_pos ht0 _).le] at ha3
      linarith
    have hpow1 : t ^ ρ ≤ t ^ ρ₁ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hρ₁
    have hpow2 : t ^ (α - 1 - ρ) ≤ t ^ (α₁ - ρ₂ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith)
    have hpow3 : t ^ (α - 1) ≤ t ^ (α₁ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith)
    have hnum' : |(t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ))| ≤
        1 + t ^ ρ₁ + t ^ (α₁ - ρ₂ - 1) + t ^ (α₁ - 1) := by linarith
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul hden' hnum' (abs_nonneg _) (by positivity)
  · dsimp only [rectMajorant]
    rw [ite_eq_right_iff.2 fun h ↦ absurd hhalf (not_le_of_gt h)]
    have hb1 : |t ^ ρ - 1| ≤ 2 * (1 - t) := by
      rw [abs_sub_comm]
      exact abs_one_sub_rpow_le_two_mul hρgt.le (by linarith) hhalf ht1
    have hb2 : |1 - t ^ (α - 1 - ρ)| ≤ 2 * (1 - t) :=
      abs_one_sub_rpow_le_two_mul (by linarith) (by linarith) hhalf ht1
    have hnum : |(t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ))| ≤ 4 * (1 - t) ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (t ^ ρ - 1), abs_nonneg (1 - t ^ (α - 1 - ρ))]
    have hquot : 4 * (1 - t) ^ 2 / (1 - t) ^ (α + 1) = 4 * (1 - t) ^ (1 - α) := by
      have h2 : (1 - t) ^ 2 = (1 - t) ^ (2 : ℝ) := (Real.rpow_two (1 - t)).symm
      rw [h2, mul_div_assoc, ← Real.rpow_sub h1t]
      congr 2
      ring
    have hle : 4 * (1 - t) ^ (1 - α) ≤ 4 * (1 - t) ^ (1 - α₂) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h1t (by linarith) (by linarith))
        (by norm_num)
    calc
      |(t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ))| / (1 - t) ^ (α + 1)
          ≤ 4 * (1 - t) ^ 2 / (1 - t) ^ (α + 1) :=
        div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos h1t _).le
      _ = 4 * (1 - t) ^ (1 - α) := hquot
      _ ≤ 4 * (1 - t) ^ (1 - α₂) := hle

private lemma aestronglyMeasurable_gammaIntegrand (α ρ : ℝ) :
    AEStronglyMeasurable (gammaIntegrand α ρ) (volume.restrict (Ioo 0 1)) := by
  have hm : Measurable (gammaIntegrand α ρ) := by
    unfold gammaIntegrand
    fun_prop
  exact hm.aestronglyMeasurable

/-- For `0 < α < 2` and `-1 < ρ < α`, the defining integrand of `gammaConst α ρ` is integrable on
`(0, 1)`. -/
theorem integrableOn_gammaConst {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hρ₁ : -1 < ρ)
    (hρα : ρ < α) :
    IntegrableOn (fun t : ℝ ↦ (t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ)) / (1 - t) ^ (α + 1))
      (Ioo (0 : ℝ) 1) := by
  refine (integrableOn_rectMajorant hα₀ hα₂ hρ₁ hρα).mono'
    (aestronglyMeasurable_gammaIntegrand α ρ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_gammaIntegrand_le_rectMajorant le_rfl le_rfl hα₀ hα₂ le_rfl le_rfl hρ₁ hρα ht

/-- Negated form of `gammaConst`, written with `(1 - t) ^ (-α - 1)` in the numerator. -/
theorem neg_gammaConst_eq_integral (α ρ : ℝ) :
    -gammaConst α ρ =
      ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (1 - t) ^ (-α - 1) := by
  rw [gammaConst_def, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1t : 0 < 1 - t := sub_pos.2 ht.2
  rw [← neg_div, show -((t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ))) =
    (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) by ring, div_eq_mul_inv,
    ← Real.rpow_neg h1t.le, show -(α + 1) = -α - 1 by ring]

/-- `gammaConst` is jointly Borel measurable in `(α, ρ)`. -/
@[fun_prop]
theorem measurable_gammaConst : Measurable (Function.uncurry gammaConst) := by
  have hm : Measurable (fun x : (ℝ × ℝ) × ℝ ↦ gammaIntegrand x.1.1 x.1.2 x.2) := by
    unfold gammaIntegrand
    fun_prop
  have hs : StronglyMeasurable (fun p : ℝ × ℝ ↦ gammaConst p.1 p.2) :=
    hm.stronglyMeasurable.integral_prod_right
  exact hs.measurable

/-! ### Lemma `lemma: gamma laplasjan`: Bogdan–Dyda `(2.2)`, continuity, and Beta-sine identity -/

private noncomputable def phiBD (c t : ℝ) : ℝ := t ^ c - 1 - c * (t - 1)

private noncomputable def primR (α c t : ℝ) : ℝ :=
  phiBD c t * (1 - t) ^ (-α) / α +
    c * (t ^ c - 1) * (1 - t) ^ (1 - α) / (α * (1 - α)) -
    (c + 1 - α) / (α * (1 - α)) * t ^ c * (1 - t) ^ (2 - α)

private lemma hasDerivAt_one_sub_rpow {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (p : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) ^ p) (p * (1 - t) ^ (p - 1) * (-1)) t :=
  (Real.hasDerivAt_rpow_const (Or.inl (sub_pos.2 ht.2).ne')).comp t ((hasDerivAt_id t).const_sub 1)

private lemma hasDerivAt_primR {α c t : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (primR α c)
      (phiBD c t / (1 - t) ^ (α + 1) +
        (α - 1 - c) * (α - c - 2) / (α * (1 - α)) * (t ^ c * (1 - t) ^ (1 - α))) t := by
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.2 ht.2
  have h1α : 1 - α ≠ 0 := sub_ne_zero.2 hα₁.symm
  have hpowt : HasDerivAt (fun s : ℝ ↦ s ^ c) (c * t ^ (c - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hphi : HasDerivAt (phiBD c) (c * t ^ (c - 1) - c) t := by
    convert (hpowt.sub_const 1).sub (((hasDerivAt_id t).sub_const 1).const_mul c) using 1
    · ext x; simp [phiBD]
    · ring
  have hterm1 : HasDerivAt (fun s : ℝ ↦ phiBD c s * (1 - s) ^ (-α) / α)
      (((c * t ^ (c - 1) - c) * (1 - t) ^ (-α) +
        phiBD c t * ((-α) * (1 - t) ^ (-α - 1) * (-1))) / α) t :=
    (hphi.mul (hasDerivAt_one_sub_rpow ht (-α))).div_const α
  have hterm2 : HasDerivAt (fun s : ℝ ↦ c * (s ^ c - 1) * (1 - s) ^ (1 - α) / (α * (1 - α)))
      (((c * (c * t ^ (c - 1))) * (1 - t) ^ (1 - α) +
        c * (t ^ c - 1) * ((1 - α) * (1 - t) ^ (1 - α - 1) * (-1))) / (α * (1 - α))) t :=
    (((hpowt.sub_const 1).const_mul c).mul (hasDerivAt_one_sub_rpow ht (1 - α))).div_const _
  have hterm3 : HasDerivAt
      (fun s : ℝ ↦ (c + 1 - α) / (α * (1 - α)) * s ^ c * (1 - s) ^ (2 - α))
      (((c + 1 - α) / (α * (1 - α)) * (c * t ^ (c - 1))) * (1 - t) ^ (2 - α) +
        (c + 1 - α) / (α * (1 - α)) * t ^ c * ((2 - α) * (1 - t) ^ (2 - α - 1) * (-1))) t :=
    (hpowt.const_mul ((c + 1 - α) / (α * (1 - α)))).mul (hasDerivAt_one_sub_rpow ht (2 - α))
  refine ((hterm1.add hterm2).sub hterm3).congr_deriv ?_
  have htpow : t ^ c = t * t ^ (c - 1) := by
    rw [Real.rpow_sub_one ht0.ne' c]
    field_simp [ht0.ne']
  have hq0 : (1 - t) ^ (-α - 1) = ((1 - t) ^ (α + 1))⁻¹ := by
    rw [← Real.rpow_neg h1t.le]
    congr 1
    ring
  have hq1 : (1 - t) ^ (-α) = (1 - t) * (1 - t) ^ (-α - 1) := by
    rw [Real.rpow_sub_one h1t.ne' (-α)]
    field_simp [h1t.ne']
  have hq2 : (1 - t) ^ (1 - α) = (1 - t) ^ 2 * (1 - t) ^ (-α - 1) := by
    rw [← Real.rpow_two (1 - t), ← Real.rpow_add h1t]
    congr 1
    ring
  have hq3 : (1 - t) ^ (2 - α) = (1 - t) ^ 3 * (1 - t) ^ (-α - 1) := by
    rw [← Real.rpow_natCast (1 - t) 3, ← Real.rpow_add h1t]
    congr 1
    push_cast
    ring
  rw [show (1 - α - 1 : ℝ) = -α by ring, show (2 - α - 1 : ℝ) = 1 - α by ring,
    div_eq_mul_inv (phiBD c t), ← hq0, hq1, hq2, hq3, htpow]
  field_simp [hα₀, h1α]
  ring

private lemma tendsto_primR_zero {α c : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hc : -1 < c) :
    Tendsto (primR α c) (𝓝[>] 0) (𝓝 (-1 / α - c / (1 - α))) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.2 hα₁.symm
  let g : ℝ → ℝ := fun t ↦
    ((-1 - c * (t - 1)) * (1 - t) ^ (-α) / α - c * (1 - t) ^ (1 - α) / (α * (1 - α))) +
      t ^ (c + 1) * (1 - t) ^ (-α) * ((c + 2 - 2 * α) - (c + 1 - α) * t) / (α * (1 - α))
  have heq : primR α c =ᶠ[𝓝[>] 0] g := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have htc1 : t ^ (c + 1) = t * t ^ c := by
      rw [Real.rpow_add_one ht0.ne' c]
      ring
    have hq1 : (1 - t) ^ (1 - α) = (1 - t) * (1 - t) ^ (-α) := by
      rw [show (1 - α : ℝ) = -α + 1 by ring, Real.rpow_add_one h1t.ne', mul_comm]
    have hq2 : (1 - t) ^ (2 - α) = (1 - t) ^ 2 * (1 - t) ^ (-α) := by
      rw [← Real.rpow_two (1 - t), ← Real.rpow_add h1t]
      congr 1
    simp only [g, primR, phiBD, htc1]
    rw [hq1, hq2]
    field_simp [hα₀, h1α]
    ring
  have hsub : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 := by fun_prop
  have hrpow1 : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ (-α)) 0 :=
    (Real.continuousAt_rpow_const (1 - (0 : ℝ)) (-α) (Or.inl (by norm_num))).comp hsub
  have hrpow2 : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ (1 - α)) 0 :=
    (Real.continuousAt_rpow_const (1 - (0 : ℝ)) (1 - α) (Or.inl (by norm_num))).comp hsub
  have hcont1 : ContinuousAt (fun t : ℝ ↦
      (-1 - c * (t - 1)) * (1 - t) ^ (-α) / α - c * (1 - t) ^ (1 - α) / (α * (1 - α))) 0 :=
    (((by fun_prop : ContinuousAt (fun t : ℝ ↦ -1 - c * (t - 1)) 0).mul hrpow1).div_const α).sub
      ((continuousAt_const.mul hrpow2).div_const _)
  have hcont2 : ContinuousAt (fun t : ℝ ↦
      t ^ (c + 1) * (1 - t) ^ (-α) * ((c + 2 - 2 * α) - (c + 1 - α) * t) /
        (α * (1 - α))) 0 := by
    refine ContinuousAt.div_const (ContinuousAt.mul ?_ (by fun_prop)) _
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ c + 1)).continuousAt.mul hrpow1
  have hlim : Tendsto g (𝓝 0) (𝓝 (-1 / α - c / (1 - α))) := by
    have hsum := hcont1.tendsto.add hcont2.tendsto
    have hval1 : (-1 - c * ((0 : ℝ) - 1)) * (1 - 0) ^ (-α) / α -
        c * (1 - 0) ^ (1 - α) / (α * (1 - α)) = -1 / α - c / (1 - α) := by
      simp only [sub_zero, Real.one_rpow, mul_one]
      field_simp [hα₀, h1α]
      ring
    have hval2 : (0 : ℝ) ^ (c + 1) * (1 - 0) ^ (-α) * ((c + 2 - 2 * α) - (c + 1 - α) * 0) /
        (α * (1 - α)) = 0 := by
      rw [Real.zero_rpow (by linarith)]
      simp
    rw [hval1, hval2, add_zero] at hsum
    exact hsum
  exact (hlim.mono_left nhdsWithin_le_nhds).congr' heq.symm

private lemma abs_rpow_sub_one_le_on_Ico {c t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t < 1) :
    |t ^ c - 1| ≤ |c| * max 1 ((1 / 2 : ℝ) ^ (c - 1)) * (1 - t) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ c) (Icc t 1) := fun s hs ↦
    (Real.continuousAt_rpow_const s c (Or.inl (by linarith [hs.1]))).continuousWithinAt
  have hderiv : ∀ s ∈ Ioo t 1, HasDerivAt (fun u : ℝ ↦ u ^ c) (c * s ^ (c - 1)) s :=
    fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1]))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ c) _ ht₂ hcont hderiv
  have hξpos : 0 < ξ := by linarith [hξ.1]
  have hbound : ξ ^ (c - 1) ≤ max 1 ((1 / 2 : ℝ) ^ (c - 1)) := by
    rcases le_or_gt (c - 1) 0 with hc | hc
    · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hξ.1]) hc)
        (le_max_right _ _)
    · exact le_trans (Real.rpow_le_one hξpos.le hξ.2.le hc.le) (le_max_left _ _)
  have h1t : 0 < 1 - t := sub_pos.2 ht₂
  have heq : 1 - t ^ c = (c * ξ ^ (c - 1)) * (1 - t) := by
    rw [Real.one_rpow] at hslope
    rw [eq_div_iff h1t.ne'] at hslope
    linarith
  rw [abs_sub_comm, heq, abs_mul, abs_mul, abs_of_pos h1t,
    abs_of_pos (Real.rpow_pos_of_pos hξpos _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (abs_nonneg c)) h1t.le

private lemma abs_phiBD_le_on_Ico {c t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t < 1) :
    |phiBD c t| ≤
      |c| * (|c - 1| * max 1 ((1 / 2 : ℝ) ^ (c - 2))) * (1 - t) ^ 2 := by
  have hcont : ContinuousOn (phiBD c) (Icc t 1) := by
    intro s hs
    have hpow : ContinuousAt (fun u : ℝ ↦ u ^ c) s :=
      Real.continuousAt_rpow_const s c (Or.inl (by linarith [hs.1]))
    exact ((hpow.sub continuousAt_const).sub
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt
  have hderiv : ∀ s ∈ Ioo t 1, HasDerivAt (phiBD c) (c * (s ^ (c - 1) - 1)) s := by
    intro s hs
    have hp := Real.hasDerivAt_rpow_const (p := c) (Or.inl (by linarith [hs.1] : s ≠ 0))
    refine (((hp.sub_const 1).sub
      (((hasDerivAt_id s).sub_const 1).const_mul c)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (phiBD c) _ ht₂ hcont hderiv
  have h1t : 0 < 1 - t := sub_pos.2 ht₂
  have hphi1 : phiBD c 1 = 0 := by simp [phiBD]
  rw [hphi1, zero_sub, eq_div_iff h1t.ne'] at hslope
  have hξ_bound := abs_rpow_sub_one_le_on_Ico (c := c - 1) (t := ξ) (by linarith [hξ.1]) hξ.2
  have hξ_le : 1 - ξ ≤ 1 - t := by linarith [hξ.1]
  have hphi_eq : |phiBD c t| = |c| * |ξ ^ (c - 1) - 1| * (1 - t) := by
    rw [← abs_neg (phiBD c t), ← hslope, abs_mul, abs_mul, abs_of_pos h1t]
  rw [hphi_eq, show c - 1 - 1 = c - 2 by ring] at *
  have h1 : |c| * |ξ ^ (c - 1) - 1| * (1 - t) ≤
      |c| * (|c - 1| * max 1 ((1 / 2 : ℝ) ^ (c - 2)) * (1 - ξ)) * (1 - t) := by gcongr
  calc
    |c| * |ξ ^ (c - 1) - 1| * (1 - t)
        ≤ |c| * (|c - 1| * max 1 ((1 / 2 : ℝ) ^ (c - 2)) * (1 - ξ)) * (1 - t) := h1
    _ ≤ |c| * (|c - 1| * max 1 ((1 / 2 : ℝ) ^ (c - 2)) * (1 - t)) * (1 - t) := by gcongr
    _ = |c| * (|c - 1| * max 1 ((1 / 2 : ℝ) ^ (c - 2))) * (1 - t) ^ 2 := by ring

private lemma tendsto_primR_one {α c : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    Tendsto (primR α c) (𝓝[<] 1) (𝓝 0) := by
  let C₁ : ℝ := |c| * (|c - 1| * max 1 ((1 / 2 : ℝ) ^ (c - 2))) / α
  let C₂ : ℝ := |c| * (|c| * max 1 ((1 / 2 : ℝ) ^ (c - 1))) / |α * (1 - α)|
  have hpow0 : Tendsto (fun t : ℝ ↦ (1 - t) ^ (2 - α)) (𝓝[<] 1) (𝓝 0) := by
    have hsub : ContinuousAt (fun t : ℝ ↦ 1 - t) 1 := by fun_prop
    have htend :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 - α)).continuousAt.comp hsub).tendsto
    dsimp only [Function.comp_def] at htend
    rw [sub_self, Real.zero_rpow (by linarith)] at htend
    exact htend.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun t : ℝ ↦ phiBD c t * (1 - t) ^ (-α) / α) (𝓝[<] 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hpow0.const_mul C₁)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1t _),
      abs_of_pos hα₀]
    have hb := abs_phiBD_le_on_Ico (c := c) ht.1 ht.2
    have hprod : (1 - t) ^ 2 * (1 - t) ^ (-α) = (1 - t) ^ (2 - α) := by
      rw [← Real.rpow_two (1 - t), ← Real.rpow_add h1t]
      congr 1
    calc
      |phiBD c t| * (1 - t) ^ (-α) / α
          ≤ (|c| * (|c - 1| * max 1 ((1 / 2 : ℝ) ^ (c - 2))) * (1 - t) ^ 2) *
              (1 - t) ^ (-α) / α := by gcongr
      _ = C₁ * (1 - t) ^ (2 - α) := by simp only [C₁]; rw [← hprod]; ring
  have ht2 : Tendsto (fun t : ℝ ↦ c * (t ^ c - 1) * (1 - t) ^ (1 - α) / (α * (1 - α)))
      (𝓝[<] 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hpow0.const_mul C₂)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1t _)]
    have hb := abs_rpow_sub_one_le_on_Ico (c := c) ht.1 ht.2
    have hprod : (1 - t) * (1 - t) ^ (1 - α) = (1 - t) ^ (2 - α) := by
      rw [show (1 - t) * (1 - t) ^ (1 - α) = (1 - t) ^ (1 : ℝ) * (1 - t) ^ (1 - α) by
        rw [Real.rpow_one], ← Real.rpow_add h1t]
      congr 1
      ring
    calc
      |c| * |t ^ c - 1| * (1 - t) ^ (1 - α) / |α * (1 - α)|
          ≤ |c| * (|c| * max 1 ((1 / 2 : ℝ) ^ (c - 1)) * (1 - t)) * (1 - t) ^ (1 - α) /
              |α * (1 - α)| := by gcongr
      _ = C₂ * (1 - t) ^ (2 - α) := by simp only [C₂]; rw [← hprod]; ring
  have ht3 : Tendsto (fun t : ℝ ↦ (c + 1 - α) / (α * (1 - α)) * t ^ c * (1 - t) ^ (2 - α))
      (𝓝[<] 1) (𝓝 0) := by
    have htpow : Tendsto (fun t : ℝ ↦ t ^ c) (𝓝[<] 1) (𝓝 1) := by
      have h := (Real.continuousAt_rpow_const 1 c (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using (tendsto_const_nhds.mul htpow).mul hpow0
  have hlim := (ht1.add ht2).sub ht3
  have hprim : primR α c = fun t ↦
      phiBD c t * (1 - t) ^ (-α) / α +
        c * (t ^ c - 1) * (1 - t) ^ (1 - α) / (α * (1 - α)) -
        (c + 1 - α) / (α * (1 - α)) * t ^ c * (1 - t) ^ (2 - α) := rfl
  rw [hprim]
  simpa only [add_zero, sub_zero] using hlim

private lemma integral_Ioo_zero_one_of_hasDerivAt_of_tendsto {F f : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f t) t) (hf : IntegrableOn f (Ioo (0 : ℝ) 1))
    {L₀ L₁ : ℝ} (h0 : Tendsto F (𝓝[>] 0) (𝓝 L₀)) (h1 : Tendsto F (𝓝[<] 1) (𝓝 L₁)) :
    ∫ t in Ioo (0 : ℝ) 1, f t = L₁ - L₀ := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have ha0 : ∀ n, 0 < a n := fun n ↦ by positivity
  have hab : ∀ n, a n < b n := fun n ↦ by
    have : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : 1 / ((n : ℝ) + 3) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    simp only [a, b]
    linarith
  have hb1 : ∀ n, b n < 1 := fun n ↦ by simp only [b]; linarith [ha0 n]
  have ha_tendsto : Tendsto a atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ha0⟩
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hb_tendsto : Tendsto b atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hb1⟩
    have h0' : Tendsto a atTop (𝓝 0) := (tendsto_nhdsWithin_iff.1 ha_tendsto).1
    simpa [b, a] using tendsto_const_nhds.sub h0'
  have hF_lim : Tendsto (fun n : ℕ ↦ F (b n) - F (a n)) atTop (𝓝 (L₁ - L₀)) :=
    (h1.comp hb_tendsto).sub (h0.comp ha_tendsto)
  have hint_eq : ∀ n : ℕ, ∫ t in Ioc (a n) (b n), f t = F (b n) - F (a n) := fun n ↦ by
    have hsub : Icc (a n) (b n) ⊆ Ioo 0 1 := fun t ht ↦
      ⟨(ha0 n).trans_le ht.1, ht.2.trans_lt (hb1 n)⟩
    have hfi : IntervalIntegrable f volume (a n) (b n) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n).le).2
        (hf.mono_set (Ioc_subset_Icc_self.trans hsub))
    rw [← intervalIntegral.integral_of_le (hab n).le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t (hsub (by
      rwa [uIcc_of_le (hab n).le] at ht))) hfi
  have hseq_lim : Tendsto (fun n : ℕ ↦ ∫ t in Ioc (a n) (b n), f t) atTop
      (𝓝 (∫ t in Ioo (0 : ℝ) 1, f t)) := by
    have hrewrite : (fun n : ℕ ↦ ∫ t in Ioc (a n) (b n), f t) =
        fun n : ℕ ↦ ∫ t, (Ioc (a n) (b n)).indicator f t := by
      funext n
      rw [integral_indicator measurableSet_Ioc]
    rw [hrewrite, ← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖(Ioo (0 : ℝ) 1).indicator f t‖)
      (fun n ↦ ?_) (hf.integrable_indicator measurableSet_Ioo).norm
      (fun n ↦ Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun t ↦ ?_)
    · have hsub : Ioc (a n) (b n) ⊆ Ioo 0 1 := fun t ht ↦
        ⟨(ha0 n).trans ht.1, ht.2.trans_lt (hb1 n)⟩
      exact ((hf.mono_set hsub).integrable_indicator measurableSet_Ioc).aestronglyMeasurable
    · by_cases ht : t ∈ Ioc (a n) (b n)
      · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨(ha0 n).trans ht.1, ht.2.trans_lt (hb1 n)⟩
        rw [indicator_of_mem ht, indicator_of_mem ht', Real.norm_eq_abs]
      · rw [indicator_of_notMem ht, norm_zero]
        exact norm_nonneg _
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem ht]
        have hsmall : ∀ᶠ n : ℕ in atTop, a n < min t (1 - t) :=
          ((tendsto_nhdsWithin_iff.1 ha_tendsto).1).eventually
            (gt_mem_nhds (lt_min ht.1 (sub_pos.2 ht.2)))
        refine tendsto_const_nhds.congr' (hsmall.mono fun n hn ↦ ?_)
        have hmem : t ∈ Ioc (a n) (b n) := by
          refine ⟨hn.trans_le (min_le_left _ _), ?_⟩
          have h2 : a n < 1 - t := hn.trans_le (min_le_right _ _)
          simp only [b]
          linarith
        exact (indicator_of_mem hmem f).symm
      · have hnot : ∀ n, t ∉ Ioc (a n) (b n) := fun n hn ↦
          ht ⟨(ha0 n).trans hn.1, hn.2.trans_lt (hb1 n)⟩
        simp [indicator_of_notMem ht, hnot]
  simp only [hint_eq] at hseq_lim
  exact tendsto_nhds_unique hseq_lim hF_lim

/-- For `0 < α < 2` with `α ≠ 1` and `-1 < ρ < α`, `-gammaConst α ρ` decomposes as a linear
combination of Beta values `beta (ρ + 1) (2 - α)` and `beta (α - ρ) (2 - α)` minus `1 / α`. -/
theorem neg_gammaConst_eq_bogdanDyda {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    -gammaConst α ρ =
      (α - 1 - ρ) * (α - ρ - 2) / (α * (1 - α)) * ProbabilityTheory.beta (ρ + 1) (2 - α) +
        ρ * (ρ - 1) / (α * (1 - α)) * ProbabilityTheory.beta (α - ρ) (2 - α) - 1 / α := by
  let S : ℝ → ℝ := fun t ↦ primR α ρ t + primR α (α - 1 - ρ) t - primR α (α - 1) t
  let c₁ : ℝ := (α - 1 - ρ) * (α - ρ - 2) / (α * (1 - α))
  let c₂ : ℝ := ρ * (ρ - 1) / (α * (1 - α))
  let S' : ℝ → ℝ := fun t ↦
    gammaIntegrand α ρ t + c₁ * (t ^ ρ * (1 - t) ^ (1 - α)) +
      c₂ * (t ^ (α - 1 - ρ) * (1 - t) ^ (1 - α))
  have hSderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt S (S' t) t := by
    intro t ht
    have hd1 := hasDerivAt_primR (c := ρ) hα₀.ne' hα₁ ht
    have hd2 := hasDerivAt_primR (c := α - 1 - ρ) hα₀.ne' hα₁ ht
    have hd3 := hasDerivAt_primR (c := α - 1) hα₀.ne' hα₁ ht
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    have hadd : t ^ ρ * t ^ (α - 1 - ρ) = t ^ (α - 1) := by
      rw [← Real.rpow_add ht.1]
      congr 1
      ring
    have hphi_sum : phiBD ρ t + phiBD (α - 1 - ρ) t - phiBD (α - 1) t =
        (t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ)) := by
      simp only [phiBD]
      rw [show (t ^ ρ - 1) * (1 - t ^ (α - 1 - ρ)) =
        t ^ ρ - t ^ ρ * t ^ (α - 1 - ρ) - 1 + t ^ (α - 1 - ρ) by ring, hadd]
      ring
    have hc2_eq : (α - 1 - (α - 1 - ρ)) * (α - (α - 1 - ρ) - 2) / (α * (1 - α)) = c₂ := by
      simp only [c₂]
      ring
    have hzero : α - 1 - (α - 1) = 0 := sub_self _
    simp only [S', gammaIntegrand, c₁, hc2_eq, hzero, zero_mul, zero_div]
    rw [← hphi_sum]
    ring
  have hint_g : IntegrableOn (gammaIntegrand α ρ) (Ioo 0 1) :=
    integrableOn_gammaConst hα₀ hα₂ hρ₁ hρα
  have hint_b1 : IntegrableOn (fun t : ℝ ↦ t ^ ρ * (1 - t) ^ (1 - α)) (Ioo 0 1) := by
    have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := ρ + 1) (b := 2 - α)).2
      ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_right, show 2 - α - 1 = 1 - α by ring] at h
    exact h
  have hint_b2 : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1 - ρ) * (1 - t) ^ (1 - α)) (Ioo 0 1) := by
    have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α - ρ) (b := 2 - α)).2
      ⟨by linarith, by linarith⟩
    rw [show α - ρ - 1 = α - 1 - ρ by ring, show 2 - α - 1 = 1 - α by ring] at h
    exact h
  have hint_S' : IntegrableOn S' (Ioo 0 1) :=
    (hint_g.add (hint_b1.const_mul c₁)).add (hint_b2.const_mul c₂)
  have hS0 : Tendsto S (𝓝[>] 0) (𝓝 (-1 / α)) := by
    have hl1 := tendsto_primR_zero (c := ρ) hα₀.ne' hα₁ hρ₁
    have hl2 := tendsto_primR_zero (c := α - 1 - ρ) hα₀.ne' hα₁ (by linarith)
    have hl3 := tendsto_primR_zero (c := α - 1) hα₀.ne' hα₁ (by linarith)
    have hsum := (hl1.add hl2).sub hl3
    have hlim_eq : (-1 / α - ρ / (1 - α)) + (-1 / α - (α - 1 - ρ) / (1 - α)) -
        (-1 / α - (α - 1) / (1 - α)) = -1 / α := by
      have h1α : 1 - α ≠ 0 := sub_ne_zero.2 hα₁.symm
      field_simp [hα₀.ne', h1α]
      ring
    rwa [hlim_eq] at hsum
  have hS1 : Tendsto S (𝓝[<] 1) (𝓝 0) := by
    have hl1 := tendsto_primR_one (c := ρ) hα₀ hα₂
    have hl2 := tendsto_primR_one (c := α - 1 - ρ) hα₀ hα₂
    have hl3 := tendsto_primR_one (c := α - 1) hα₀ hα₂
    simpa only [add_zero, sub_zero] using (hl1.add hl2).sub hl3
  have hftc := integral_Ioo_zero_one_of_hasDerivAt_of_tendsto hSderiv hint_S' hS0 hS1
  have hval_b1 : ∫ t in Ioo (0 : ℝ) 1, t ^ ρ * (1 - t) ^ (1 - α) =
      ProbabilityTheory.beta (ρ + 1) (2 - α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := ρ + 1) (b := 2 - α)
      (by linarith) (by linarith)
    rw [add_sub_cancel_right, show 2 - α - 1 = 1 - α by ring] at h
    exact h
  have hval_b2 : ∫ t in Ioo (0 : ℝ) 1, t ^ (α - 1 - ρ) * (1 - t) ^ (1 - α) =
      ProbabilityTheory.beta (α - ρ) (2 - α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := α - ρ) (b := 2 - α)
      (by linarith) (by linarith)
    rw [show α - ρ - 1 = α - 1 - ρ by ring, show 2 - α - 1 = 1 - α by ring] at h
    exact h
  have hsplit_int : ∫ t in Ioo (0 : ℝ) 1, S' t =
      gammaConst α ρ + c₁ * ProbabilityTheory.beta (ρ + 1) (2 - α) +
        c₂ * ProbabilityTheory.beta (α - ρ) (2 - α) := by
    have hint1 : IntegrableOn
        (fun t ↦ gammaIntegrand α ρ t + c₁ * (t ^ ρ * (1 - t) ^ (1 - α))) (Ioo 0 1) :=
      hint_g.add (hint_b1.const_mul c₁)
    calc
      ∫ t in Ioo (0 : ℝ) 1, S' t
          = (∫ t in Ioo (0 : ℝ) 1, gammaIntegrand α ρ t + c₁ * (t ^ ρ * (1 - t) ^ (1 - α))) +
              ∫ t in Ioo (0 : ℝ) 1, c₂ * (t ^ (α - 1 - ρ) * (1 - t) ^ (1 - α)) :=
        integral_add hint1 (hint_b2.const_mul c₂)
      _ = (∫ t in Ioo (0 : ℝ) 1, gammaIntegrand α ρ t) +
            (∫ t in Ioo (0 : ℝ) 1, c₁ * (t ^ ρ * (1 - t) ^ (1 - α))) +
            ∫ t in Ioo (0 : ℝ) 1, c₂ * (t ^ (α - 1 - ρ) * (1 - t) ^ (1 - α)) := by
          rw [integral_add hint_g (hint_b1.const_mul c₁)]
      _ = gammaConst α ρ + c₁ * ProbabilityTheory.beta (ρ + 1) (2 - α) +
            c₂ * ProbabilityTheory.beta (α - ρ) (2 - α) := by
          rw [integral_const_mul, integral_const_mul, hval_b1, hval_b2]
          rfl
  rw [hsplit_int, neg_div, sub_neg_eq_add, zero_add] at hftc
  dsimp only [c₁, c₂] at hftc
  linarith

private lemma sin_pi_mul_ne_zero_of_Ioo {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 2)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) : Real.sin (Real.pi * x) ≠ 0 := by
  refine Real.sin_ne_zero_iff.2 fun k hk ↦ ?_
  have hk_eq : (k : ℝ) = x := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  have hlo : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
  have hhi : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · norm_num at hk_eq; exact hx0 hk_eq.symm
  · norm_num at hk_eq; exact hx1 hk_eq.symm

private lemma gamma_ne_zero_of_gt_neg_two {x : ℝ} (hx₁ : -2 < x)
    (hx0 : x ≠ 0) (hx1 : x ≠ -1) : Real.Gamma x ≠ 0 := by
  refine Real.Gamma_ne_zero fun m hm ↦ ?_
  have hhi : (m : ℝ) < 2 := by linarith
  have hm_lt : m < 2 := by exact_mod_cast hhi
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · exact hx0 (by simpa using hm)
  · exact hx1 (by simpa using hm)

private lemma neg_gammaConst_eq_on_dense {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hα₁ : α ≠ 1)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hρα1 : ρ ≠ α - 1)
    (hρα2 : ρ ≠ α - 2) :
    -gammaConst α ρ =
      Real.sin (Real.pi * (α / 2 - ρ)) / Real.sin (Real.pi * α / 2) *
          ProbabilityTheory.beta (ρ + 1) (α - ρ) - 1 / α := by
  have hbd := neg_gammaConst_eq_bogdanDyda hα₀ hα₂ hα₁ hρ₁ hρα
  have h1α : 1 - α ≠ 0 := sub_ne_zero.2 hα₁.symm
  have hsin_α : Real.sin (Real.pi * α) ≠ 0 :=
    sin_pi_mul_ne_zero_of_Ioo (by linarith) hα₂ hα₀.ne' hα₁
  have hsin_half : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hcos_half : Real.cos (Real.pi * α / 2) ≠ 0 := by
    intro hcos
    have h2 : Real.sin (Real.pi * α) = 0 := by
      rw [show Real.pi * α = 2 * (Real.pi * α / 2) by ring, Real.sin_two_mul, hcos]
      ring
    exact hsin_α h2
  have hsin_αρ : Real.sin (Real.pi * (α - ρ)) ≠ 0 := by
    refine Real.sin_ne_zero_iff.2 fun k hk ↦ ?_
    have hk_eq : (k : ℝ) = α - ρ := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
    have hlo : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have hhi : k < (3 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 3)
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · norm_num at hk_eq; exact hρα1 (by linarith)
    · norm_num at hk_eq; exact hρα2 (by linarith)
  have hsin_ρ : Real.sin (Real.pi * ρ) ≠ 0 :=
    sin_pi_mul_ne_zero_of_Ioo hρ₁ (by linarith) hρ0 hρ1
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
  have hΓαρ : Real.Gamma (α - ρ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓρ : Real.Gamma ρ ≠ 0 := gamma_ne_zero_of_gt_neg_two (by linarith) hρ0 (by linarith)
  have hΓ2α : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 - α : ℝ) = (1 - α) + 1 by ring]
    exact Real.Gamma_add_one h1α
  have hΓα1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα₀.ne'
  have hΓ3 : Real.Gamma (3 + ρ - α) =
      (α - ρ - 2) * (α - 1 - ρ) * Real.Gamma (1 - (α - ρ)) := by
    have h1 : 1 + ρ - α ≠ 0 := fun h ↦ hρα1 (by linarith)
    have h2 : 2 + ρ - α ≠ 0 := fun h ↦ hρα2 (by linarith)
    rw [show 3 + ρ - α = (2 + ρ - α) + 1 by ring, Real.Gamma_add_one h2,
      show 2 + ρ - α = (1 + ρ - α) + 1 by ring, Real.Gamma_add_one h1,
      show 1 + ρ - α = 1 - (α - ρ) by ring]
    ring
  have hΓ2ρ : Real.Gamma (2 - ρ) = (1 - ρ) * Real.Gamma (1 - ρ) := by
    rw [show (2 - ρ : ℝ) = (1 - ρ) + 1 by ring]
    exact Real.Gamma_add_one (sub_ne_zero.2 hρ1.symm)
  have hΓρ1 : Real.Gamma (ρ + 1) = ρ * Real.Gamma ρ := Real.Gamma_add_one hρ0
  have hrefl_α : Real.Gamma (1 - α) = Real.pi / (Real.sin (Real.pi * α) * Real.Gamma α) := by
    calc
      Real.Gamma (1 - α) = Real.Gamma α * Real.Gamma (1 - α) / Real.Gamma α :=
        (mul_div_cancel_left₀ _ hΓα).symm
      _ = Real.pi / (Real.sin (Real.pi * α) * Real.Gamma α) := by
        rw [Real.Gamma_mul_Gamma_one_sub α, div_div, mul_comm (Real.sin (Real.pi * α))]
  have hrefl_αρ : Real.Gamma (1 - (α - ρ)) =
      Real.pi / (Real.sin (Real.pi * (α - ρ)) * Real.Gamma (α - ρ)) := by
    calc
      Real.Gamma (1 - (α - ρ)) =
          Real.Gamma (α - ρ) * Real.Gamma (1 - (α - ρ)) / Real.Gamma (α - ρ) :=
        (mul_div_cancel_left₀ _ hΓαρ).symm
      _ = Real.pi / (Real.sin (Real.pi * (α - ρ)) * Real.Gamma (α - ρ)) := by
        rw [Real.Gamma_mul_Gamma_one_sub (α - ρ), div_div, mul_comm (Real.sin (Real.pi * (α - ρ)))]
  have hrefl_ρ : Real.Gamma (1 - ρ) = Real.pi / (Real.sin (Real.pi * ρ) * Real.Gamma ρ) := by
    calc
      Real.Gamma (1 - ρ) = Real.Gamma ρ * Real.Gamma (1 - ρ) / Real.Gamma ρ :=
        (mul_div_cancel_left₀ _ hΓρ).symm
      _ = Real.pi / (Real.sin (Real.pi * ρ) * Real.Gamma ρ) := by
        rw [Real.Gamma_mul_Gamma_one_sub ρ, div_div, mul_comm (Real.sin (Real.pi * ρ))]
  have hterm1 : (α - 1 - ρ) * (α - ρ - 2) / (α * (1 - α)) *
      ProbabilityTheory.beta (ρ + 1) (2 - α) =
      Real.sin (Real.pi * (α - ρ)) / Real.sin (Real.pi * α) *
        ProbabilityTheory.beta (ρ + 1) (α - ρ) := by
    have hαρ1_ne : α - 1 - ρ ≠ 0 := fun h ↦ hρα1 (by linarith)
    have hαρ2_ne : α - ρ - 2 ≠ 0 := fun h ↦ hρα2 (by linarith)
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta,
      show ρ + 1 + (2 - α) = 3 + ρ - α by ring, show ρ + 1 + (α - ρ) = α + 1 by ring,
      hΓ2α, hΓ3, hΓα1, hrefl_α, hrefl_αρ]
    field_simp [hα₀.ne', h1α, hsin_α, hsin_αρ, hΓα, hΓαρ, hαρ1_ne, hαρ2_ne, Real.pi_pos.ne']
  have hterm2 : ρ * (ρ - 1) / (α * (1 - α)) * ProbabilityTheory.beta (α - ρ) (2 - α) =
      -(Real.sin (Real.pi * ρ) / Real.sin (Real.pi * α)) *
        ProbabilityTheory.beta (ρ + 1) (α - ρ) := by
    have h1ρ_ne : 1 - ρ ≠ 0 := sub_ne_zero.2 hρ1.symm
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta,
      show α - ρ + (2 - α) = 2 - ρ by ring, show ρ + 1 + (α - ρ) = α + 1 by ring,
      hΓ2α, hΓ2ρ, hΓα1, hΓρ1, hrefl_α, hrefl_ρ]
    field_simp [hα₀.ne', h1α, hsin_α, hsin_ρ, hΓα, hΓρ, h1ρ_ne, Real.pi_pos.ne']
    ring
  have htrig : (Real.sin (Real.pi * (α - ρ)) - Real.sin (Real.pi * ρ)) / Real.sin (Real.pi * α) =
      Real.sin (Real.pi * (α / 2 - ρ)) / Real.sin (Real.pi * α / 2) := by
    rw [Real.sin_sub_sin, show (Real.pi * (α - ρ) - Real.pi * ρ) / 2 = Real.pi * (α / 2 - ρ) by
      ring, show (Real.pi * (α - ρ) + Real.pi * ρ) / 2 = Real.pi * α / 2 by ring]
    conv_lhs => rhs; rw [show Real.pi * α = 2 * (Real.pi * α / 2) by ring, Real.sin_two_mul]
    field_simp [hsin_half, hcos_half]
  rw [hbd, hterm1, hterm2]
  linear_combination (ProbabilityTheory.beta (ρ + 1) (α - ρ)) * htrig

private lemma rect_margin {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : p.1 < 2) (h3 : -1 < p.2)
    (h4 : p.2 < p.1) :
    ∃ r > 0, r ≤ p.1 / 3 ∧ r ≤ (2 - p.1) / 3 ∧ r ≤ (p.2 + 1) / 3 ∧ r ≤ (p.1 - p.2) / 3 := by
  let ε : ℝ := (1 / 3) * min p.1 (min (2 - p.1) (min (p.2 + 1) (p.1 - p.2)))
  have hε : 0 < ε := by
    have hm : 0 < min p.1 (min (2 - p.1) (min (p.2 + 1) (p.1 - p.2))) :=
      lt_min h1 (lt_min (sub_pos.2 h2) (lt_min (by linarith) (sub_pos.2 h4)))
    positivity
  refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
  · have h := min_le_left p.1 (min (2 - p.1) (min (p.2 + 1) (p.1 - p.2)))
    dsimp [ε]; linarith
  · have h := (min_le_right p.1 (min (2 - p.1) (min (p.2 + 1) (p.1 - p.2)))).trans
      (min_le_left _ _)
    dsimp [ε]; linarith
  · have h := (min_le_right p.1 (min (2 - p.1) (min (p.2 + 1) (p.1 - p.2)))).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    dsimp [ε]; linarith
  · have h := (min_le_right p.1 (min (2 - p.1) (min (p.2 + 1) (p.1 - p.2)))).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [ε]; linarith

/-- Continuity of `(α, ρ) ↦ gammaConst α ρ` on `{ (α, ρ) | 0 < α < 2 ∧ -1 < ρ < α }` via
dominated convergence on compact subrectangles. -/
theorem continuousOn_gammaConst :
    ContinuousOn (fun p : ℝ × ℝ ↦ gammaConst p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 2 ∧ -1 < p.2 ∧ p.2 < p.1} := by
  intro p₀ hp₀
  rw [Set.mem_ofPred_eq] at hp₀
  rcases hp₀ with ⟨hα₀, hα₂, hρ₁, hρα⟩
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ := rect_margin hα₀ hα₂ hρ₁ hρα
  let α₁ := p₀.1 - ε
  let α₂ := p₀.1 + ε
  let ρ₁ := p₀.2 - ε
  let ρ₂ := p₀.2 + ε
  have hα₁_pos : 0 < α₁ := by simp only [α₁]; linarith
  have hα₂_lt : α₂ < 2 := by simp only [α₂]; linarith
  have hρ₁_gt : -1 < ρ₁ := by simp only [ρ₁]; linarith
  have hρ₂_lt : ρ₂ < α₁ := by simp only [ρ₂, α₁]; linarith
  let R : Set (ℝ × ℝ) := Icc α₁ α₂ ×ˢ Icc ρ₁ ρ₂
  let U : Set (ℝ × ℝ) := Ioo α₁ α₂ ×ˢ Ioo ρ₁ ρ₂
  have hR_cont : ContinuousOn (fun p : ℝ × ℝ ↦ gammaConst p.1 p.2) R := by
    refine continuousOn_of_dominated (bound := rectMajorant α₁ α₂ ρ₁ ρ₂)
      (fun p _ ↦ aestronglyMeasurable_gammaIntegrand p.1 p.2) (fun p hp ↦ ?_)
      (integrableOn_rectMajorant hα₁_pos hα₂_lt hρ₁_gt hρ₂_lt) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact norm_gammaIntegrand_le_rectMajorant hp.1.1 hp.1.2 (by linarith [hp.1.1])
        (by linarith [hp.1.2]) hp.2.1 hp.2.2 (by linarith [hp.2.1]) (by linarith [hp.1.1, hp.2.2])
        ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t : 0 < 1 - t := sub_pos.2 ht.2
      have hc : Continuous (fun p : ℝ × ℝ ↦ gammaIntegrand p.1 p.2 t) := by
        unfold gammaIntegrand
        refine (((Real.continuous_const_rpow ht.1.ne').comp continuous_snd).sub
          continuous_const).mul (continuous_const.sub ((Real.continuous_const_rpow ht.1.ne').comp
            ((continuous_fst.sub continuous_const).sub continuous_snd))) |>.div
          ((Real.continuous_const_rpow h1t.ne').comp (continuous_fst.add continuous_const))
          fun p ↦ (Real.rpow_pos_of_pos h1t _).ne'
      exact hc.continuousOn
  have hp₀U : p₀ ∈ U := ⟨⟨by simp [α₁]; linarith, by simp [α₂]; linarith⟩,
    ⟨by simp [ρ₁]; linarith, by simp [ρ₂]; linarith⟩⟩
  exact (hR_cont.continuousAt (mem_nhds_iff.2 ⟨U, prod_mono Ioo_subset_Icc_self
    Ioo_subset_Icc_self, isOpen_Ioo.prod isOpen_Ioo, hp₀U⟩)).continuousWithinAt

/-- For all `0 < α < 2` and `-1 < ρ < α`,
`-gammaConst α ρ = sin (π * (α / 2 - ρ)) / sin (π * α / 2) * beta (ρ + 1) (α - ρ) - 1 / α`. -/
theorem neg_gammaConst_eq {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    -gammaConst α ρ =
      Real.sin (Real.pi * (α / 2 - ρ)) / Real.sin (Real.pi * α / 2) *
          ProbabilityTheory.beta (ρ + 1) (α - ρ) - 1 / α := by
  let X : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 2 ∧ -1 < p.2 ∧ p.2 < p.1}
  let X₀ : Set (ℝ × ℝ) :=
    {p ∈ X | p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ p.1 - 1 ∧ p.2 ≠ p.1 - 2}
  let lhs : ℝ × ℝ → ℝ := fun p ↦ -gammaConst p.1 p.2
  let rhs : ℝ × ℝ → ℝ := fun p ↦
    Real.sin (Real.pi * (p.1 / 2 - p.2)) / Real.sin (Real.pi * p.1 / 2) *
        ProbabilityTheory.beta (p.2 + 1) (p.1 - p.2) - 1 / p.1
  have heq_dense : EqOn lhs rhs X₀ := fun p ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ ↦
    neg_gammaConst_eq_on_dense h1 h2 h5 h3 h4 h6 h7 h8 h9
  have hcont_lhs : ContinuousOn lhs X := continuousOn_gammaConst.neg
  have hcont_rhs : ContinuousOn rhs X := by
    have hΓ := Real.differentiableOn_Gamma_Ioi.continuousOn
    have hsin : ContinuousOn
        (fun p : ℝ × ℝ ↦ Real.sin (Real.pi * (p.1 / 2 - p.2)) / Real.sin (Real.pi * p.1 / 2))
        X := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
      rw [Set.mem_ofPred_eq] at hp
      rcases hp with ⟨hp1, hp2, -, -⟩
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hbeta : ContinuousOn (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta (p.2 + 1) (p.1 - p.2)) X := by
      have hrewrite : (fun p : ℝ × ℝ ↦ ProbabilityTheory.beta (p.2 + 1) (p.1 - p.2)) =
          fun p : ℝ × ℝ ↦ Real.Gamma (p.2 + 1) * Real.Gamma (p.1 - p.2) / Real.Gamma (p.1 + 1) := by
        funext p
        rw [ProbabilityTheory.beta, show p.2 + 1 + (p.1 - p.2) = p.1 + 1 by ring]
      rw [hrewrite]
      refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) ?_ fun p hp ↦ ?_
      · exact hΓ.comp (by fun_prop) fun p hp ↦ mem_Ioi.2 (by linarith [hp.2.2.1])
      · exact hΓ.comp (by fun_prop) fun p hp ↦ mem_Ioi.2 (by linarith [hp.2.2.2])
      · exact hΓ.comp (by fun_prop) fun p hp ↦ mem_Ioi.2 (by linarith [hp.1])
      · exact (Real.Gamma_pos_of_pos (by linarith [hp.1])).ne'
    have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / p.1) X :=
      continuousOn_const.div continuousOn_fst fun _ hp ↦ hp.1.ne'
    exact (hsin.mul hbeta).sub hinv
  have hsub : X₀ ⊆ X := fun _ hp ↦ hp.1
  have hclos : X ⊆ closure X₀ := by
    intro p hp
    rw [Set.mem_ofPred_eq] at hp
    rcases hp with ⟨h1, h2, h3, h4⟩
    obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ := rect_margin h1 h2 h3 h4
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let r : ℝ := min (δ / 2) ε
    have hr : 0 < r := lt_min (by linarith) hε
    have hrδ : r ≤ δ / 2 := min_le_left _ _
    have hre : r ≤ ε := min_le_right _ _
    obtain ⟨α', hα'Ioo, hα'mem⟩ :=
      (Ioo_infinite (by linarith : p.1 - r < p.1 + r)).exists_notMem_finset ({1} : Finset ℝ)
    obtain ⟨ρ', hρ'Ioo, hρ'mem⟩ :=
      (Ioo_infinite (by linarith : p.2 - r < p.2 + r)).exists_notMem_finset
        ({0, 1, α' - 1, α' - 2} : Finset ℝ)
    refine ⟨(α', ρ'), ?_, ?_⟩
    · simp only [X₀, X, Set.mem_ofPred_eq]
      refine ⟨⟨by linarith [hα'Ioo.1, hre, hε1], by linarith [hα'Ioo.2, hre, hε2],
          by linarith [hρ'Ioo.1, hre, hε3], by linarith [hα'Ioo.1, hρ'Ioo.2, hre, hε4]⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hα'mem
      · intro h0; exact hρ'mem (by simp [h0])
      · intro h1'; exact hρ'mem (by simp [h1'])
      · intro h1'; exact hρ'mem (by simp [h1'])
      · intro h2'; exact hρ'mem (by simp [h2'])
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_lt_iff, abs_sub_lt_iff]
      dsimp only
      refine ⟨⟨by linarith [hα'Ioo.1, hrδ, hδ], by linarith [hα'Ioo.2, hrδ, hδ]⟩,
        ⟨by linarith [hρ'Ioo.1, hrδ, hδ], by linarith [hρ'Ioo.2, hrδ, hδ]⟩⟩
  exact heq_dense.of_subset_closure hcont_lhs hcont_rhs hsub hclos (x := (α, ρ))
    ⟨hα₀, hα₂, hρ₁, hρα⟩

/-! ### Corollaries and alternative Beta/Gamma representations -/

/-- Symmetry of `gammaConst`: `γ(α, ρ) = γ(α, α - 1 - ρ)`. -/
theorem gammaConst_symm (α ρ : ℝ) : gammaConst α ρ = gammaConst α (α - 1 - ρ) := by
  simp only [gammaConst_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [show α - 1 - (α - 1 - ρ) = ρ by ring]
  ring

/-- Value of `gammaConst` at `ρ = α / 2`: `γ(α, α / 2) = 1 / α` for `0 < α < 2`. -/
theorem gammaConst_half_alpha {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    gammaConst α (α / 2) = 1 / α := by
  have h := neg_gammaConst_eq hα₀ hα₂ (by linarith : -1 < α / 2) (by linarith : α / 2 < α)
  rw [sub_self, mul_zero, Real.sin_zero, zero_div, zero_mul, zero_sub] at h
  linarith

/-- Explicit cotangent formula for `gammaConst 1 ρ`: for `-1 < ρ < 1` with `ρ ≠ 0`,
`gammaConst 1 ρ = 1 - π * ρ * cot (π * ρ)`. -/
theorem gammaConst_one {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hρ₀ : ρ ≠ 0) :
    gammaConst 1 ρ = 1 - Real.pi * ρ * Real.cot (Real.pi * ρ) := by
  have h := neg_gammaConst_eq zero_lt_one one_lt_two hρ₁ hρ₂
  have hB : ProbabilityTheory.beta (ρ + 1) (1 - ρ) = Real.pi * ρ / Real.sin (Real.pi * ρ) := by
    rw [ProbabilityTheory.beta, show ρ + 1 + (1 - ρ) = 2 by ring, Real.Gamma_two, div_one,
      Real.Gamma_add_one hρ₀, mul_assoc, Real.Gamma_mul_Gamma_one_sub ρ]
    ring
  have hsin_top : Real.sin (Real.pi * (1 / 2 - ρ)) = Real.cos (Real.pi * ρ) := by
    rw [show Real.pi * (1 / 2 - ρ) = Real.pi / 2 - Real.pi * ρ by ring, Real.sin_pi_div_two_sub]
  have hcot : Real.cos (Real.pi * ρ) * (Real.pi * ρ / Real.sin (Real.pi * ρ)) =
      Real.pi * ρ * Real.cot (Real.pi * ρ) := by
    rw [Real.cot_eq_cos_div_sin]
    ring
  rw [hsin_top, mul_one, div_one, Real.sin_pi_div_two, div_one, hB, hcot] at h
  linarith

/-- For every `0 < α < 2` and `-1 < ρ < α`, `-gammaConst α ρ` achieves its maximum at
`ρ = (α - 1) / 2`. -/
theorem neg_gammaConst_le_neg_gammaConst_mid {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    -gammaConst α ρ ≤ -gammaConst α ((α - 1) / 2) := by
  rw [neg_gammaConst_eq_integral, neg_gammaConst_eq_integral]
  have hint (r : ℝ) (hr₁ : -1 < r) (hrα : r < α) :
      IntegrableOn (fun t : ℝ ↦ (1 - t ^ r) * (1 - t ^ (α - 1 - r)) * (1 - t) ^ (-α - 1))
        (Ioo (0 : ℝ) 1) := by
    refine (integrableOn_gammaConst hα₀ hα₂ hr₁ hrα).neg.congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioo
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    rw [Pi.neg_apply, ← neg_div, show -((t ^ r - 1) * (1 - t ^ (α - 1 - r))) =
      (1 - t ^ r) * (1 - t ^ (α - 1 - r)) by ring, div_eq_mul_inv,
      ← Real.rpow_neg h1t.le, show -(α + 1) = -α - 1 by ring]
  refine setIntegral_mono_on (hint ρ hρ₁ hρα)
    (hint ((α - 1) / 2) (by linarith) (by linarith)) measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have h1t : 0 ≤ (1 - t) ^ (-α - 1) := (Real.rpow_pos_of_pos (sub_pos.2 ht.2) _).le
  refine mul_le_mul_of_nonneg_right ?_ h1t
  let a : ℝ := t ^ (ρ / 2)
  let b : ℝ := t ^ ((α - 1 - ρ) / 2)
  have ha2 : a ^ 2 = t ^ ρ := by
    dsimp [a]; rw [← Real.rpow_mul_natCast ht0.le]; norm_num
  have hb2 : b ^ 2 = t ^ (α - 1 - ρ) := by
    dsimp [b]; rw [← Real.rpow_mul_natCast ht0.le]; norm_num
  have hab : a * b = t ^ ((α - 1) / 2) := by
    dsimp [a, b]; rw [← Real.rpow_add ht0]; congr 1; ring
  rw [show α - 1 - (α - 1) / 2 = (α - 1) / 2 by ring, ← ha2, ← hb2, ← hab]
  nlinarith [sq_nonneg (a - b)]

/-- Value of `-gammaConst` at the maximizer `ρ = (α - 1) / 2`. -/
theorem neg_gammaConst_mid_eq {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    -gammaConst α ((α - 1) / 2) =
      ProbabilityTheory.beta ((α + 1) / 2) ((α + 1) / 2) / Real.sin (Real.pi * α / 2) - 1 / α := by
  have h := neg_gammaConst_eq hα₀ hα₂ (by linarith : -1 < (α - 1) / 2)
    (by linarith : (α - 1) / 2 < α)
  rw [show α / 2 - (α - 1) / 2 = 1 / 2 by ring, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, one_div, show (α - 1) / 2 + 1 = (α + 1) / 2 by ring,
    show α - (α - 1) / 2 = (α + 1) / 2 by ring] at h
  simpa [div_eq_mul_inv, mul_comm] using h

/-- Beta-quotient representation of `-gammaConst α ρ`. -/
theorem neg_gammaConst_eq_beta_quot {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    -gammaConst α ρ =
      ProbabilityTheory.beta (α / 2) (1 - α / 2) * ProbabilityTheory.beta (ρ + 1) (α - ρ) /
          ProbabilityTheory.beta (α / 2 - ρ) (1 - α / 2 + ρ) - 1 / α := by
  rw [neg_gammaConst_eq hα₀ hα₂ hρ₁ hρα]
  have hB1 : ProbabilityTheory.beta (α / 2) (1 - α / 2) = Real.pi / Real.sin (Real.pi * α / 2) := by
    rw [ProbabilityTheory.beta, show α / 2 + (1 - α / 2) = 1 by ring, Real.Gamma_one, div_one,
      Real.Gamma_mul_Gamma_one_sub (α / 2), show Real.pi * (α / 2) = Real.pi * α / 2 by ring]
  have hB2 : ProbabilityTheory.beta (α / 2 - ρ) (1 - α / 2 + ρ) =
      Real.pi / Real.sin (Real.pi * (α / 2 - ρ)) := by
    rw [ProbabilityTheory.beta, show α / 2 - ρ + (1 - α / 2 + ρ) = 1 by ring, Real.Gamma_one,
      div_one, show 1 - α / 2 + ρ = 1 - (α / 2 - ρ) by ring, Real.Gamma_mul_Gamma_one_sub]
  rw [hB1, hB2]
  have hsin_half : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  by_cases hsin : Real.sin (Real.pi * (α / 2 - ρ)) = 0
  · simp [hsin]
  · congr 1
    field_simp [hsin_half, hsin, Real.pi_pos.ne']

/-- Gamma-quotient representation of `-gammaConst α ρ`. -/
theorem neg_gammaConst_eq_gamma_quot {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    -gammaConst α ρ =
      Real.Gamma (α / 2) * Real.Gamma (1 - α / 2) * Real.Gamma (ρ + 1) * Real.Gamma (α - ρ) /
          (Real.Gamma (1 - α / 2 + ρ) * Real.Gamma (α + 1) * Real.Gamma (α / 2 - ρ)) -
        1 / α := by
  rw [neg_gammaConst_eq_beta_quot hα₀ hα₂ hρ₁ hρα]
  simp only [ProbabilityTheory.beta]
  rw [show α / 2 + (1 - α / 2) = 1 by ring, show ρ + 1 + (α - ρ) = α + 1 by ring,
    show α / 2 - ρ + (1 - α / 2 + ρ) = 1 by ring, Real.Gamma_one, div_one, div_one,
    mul_div_assoc', div_div]
  congr 1
  ring

/-! ### Half-line Beta integrals and fractional-Laplacian/Hardy bridge -/

/-- For `0 < α`, `(1 + t) ^ (-α - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_one_add_rpow_neg {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-α - 1)) (Ioi (0 : ℝ)) := by
  have h := TauCeti.integrableOn_rpow_mul_one_add_rpow one_pos hα
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul, show -(1 + α) = -α - 1 by ring]

/-- For `0 < α`, `∫ t in Ioi 0, (1 + t) ^ (-α - 1) = 1 / α`. -/
theorem integral_Ioi_one_add_rpow_neg {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), (1 + t) ^ (-α - 1) = 1 / α := by
  have h := TauCeti.integral_rpow_mul_one_add_rpow one_pos hα
  rw [ProbabilityTheory.beta_one_left hα] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul, show -(1 + α) = -α - 1 by ring]

/-- For `-1 < ρ < α`, `t ^ ρ * (1 + t) ^ (-α - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_rpow_mul_one_add_rpow_neg {α ρ : ℝ} (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ ρ * (1 + t) ^ (-α - 1)) (Ioi (0 : ℝ)) := by
  have h := TauCeti.integrableOn_rpow_mul_one_add_rpow (a := ρ + 1) (b := α - ρ)
    (by linarith) (by linarith)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [add_sub_cancel_right, show -(ρ + 1 + (α - ρ)) = -α - 1 by ring]

/-- For `-1 < ρ < α`,
`∫ t in Ioi 0, t ^ ρ * (1 + t) ^ (-α - 1) = ProbabilityTheory.beta (ρ + 1) (α - ρ)`. -/
theorem integral_Ioi_rpow_mul_one_add_rpow_neg {α ρ : ℝ} (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    ∫ t in Ioi (0 : ℝ), t ^ ρ * (1 + t) ^ (-α - 1) = ProbabilityTheory.beta (ρ + 1) (α - ρ) := by
  have h := TauCeti.integral_rpow_mul_one_add_rpow (a := ρ + 1) (b := α - ρ)
    (by linarith) (by linarith)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [add_sub_cancel_right, show -(ρ + 1 + (α - ρ)) = -α - 1 by ring]

/-- Algebraic bridge identifying the fractional Laplacian weight constant with `kappaDelta α (-β)`:
for `0 < α < 2` and `-1 < β < α`,
`fracLapConst α * (-gammaConst α β + (1 / α - beta (β + 1) (α - β))) = kappaDelta α (-β)`. -/
theorem fracLapConst_mul_neg_gammaConst_add_eq_kappaDelta {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hβ₁ : -1 < β) (hβα : β < α) :
    fracLapConst α * (-gammaConst α β + (1 / α - ProbabilityTheory.beta (β + 1) (α - β))) =
      kappaDelta α (-β) := by
  rw [fracLapConst_eq hα₀ hα₂, neg_gammaConst_eq hα₀ hα₂ hβ₁ hβα]
  have hsin_α : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hΓα1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have htrig : Real.sin (Real.pi * (α / 2 - β)) - Real.sin (Real.pi * α / 2) =
      -2 * Real.sin (Real.pi * β / 2) * Real.cos (Real.pi * (α - β) / 2) := by
    rw [Real.sin_sub_sin, show (Real.pi * (α / 2 - β) - Real.pi * α / 2) / 2 = -(Real.pi * β / 2)
      by ring, Real.sin_neg, show (Real.pi * (α / 2 - β) + Real.pi * α / 2) / 2 =
      Real.pi * (α - β) / 2 by ring]
    ring
  have hlhs : Real.Gamma (α + 1) * Real.sin (Real.pi * α / 2) / Real.pi *
      (Real.sin (Real.pi * (α / 2 - β)) / Real.sin (Real.pi * α / 2) *
          ProbabilityTheory.beta (β + 1) (α - β) - 1 / α +
        (1 / α - ProbabilityTheory.beta (β + 1) (α - β))) =
      -2 * Real.Gamma (β + 1) * Real.Gamma (α - β) *
        Real.sin (Real.pi * β / 2) * Real.cos (Real.pi * (α - β) / 2) / Real.pi := by
    rw [ProbabilityTheory.beta, show β + 1 + (α - β) = α + 1 by ring]
    set S := Real.sin (Real.pi * α / 2)
    set G := Real.Gamma (α + 1)
    set D := Real.sin (Real.pi * (α / 2 - β))
    set B := Real.Gamma (β + 1) * Real.Gamma (α - β)
    have hstep : D / S * (B / G) - 1 / α + (1 / α - B / G) = (D - S) / S * (B / G) := by
      field_simp [hsin_α]
      ring
    rw [hstep, htrig]
    field_simp [hsin_α, hΓα1, Real.pi_pos.ne']
    ring
  rw [hlhs]
  by_cases hβ0 : β = 0
  · subst hβ0
    simp [kappaDelta_def, Real.Gamma_zero]
  by_cases hαβ1 : α - β = 1
  · have hcos : Real.cos (Real.pi * (α - β) / 2) = 0 := by
      rw [hαβ1, mul_one, Real.cos_pi_div_two]
    rw [kappaDelta_def, hcos, show (1 - -β - α) / 2 = 0 by linarith, Real.Gamma_zero]
    simp
  have hsin_β : Real.sin (Real.pi * β / 2) ≠ 0 := by
    rw [show Real.pi * β / 2 = Real.pi * (β / 2) by ring]
    exact sin_pi_mul_ne_zero_of_Ioo (x := β / 2) (by linarith) (by linarith)
      (div_ne_zero hβ0 two_ne_zero) (by linarith)
  have hcos_αβ : Real.cos (Real.pi * (α - β) / 2) ≠ 0 := by
    rw [← Real.sin_pi_div_two_sub,
      show Real.pi / 2 - Real.pi * (α - β) / 2 = Real.pi * ((1 - (α - β)) / 2) by ring]
    exact sin_pi_mul_ne_zero_of_Ioo (x := (1 - (α - β)) / 2) (by linarith) (by linarith)
      (fun h ↦ hαβ1 (by linarith)) (by linarith)
  have hΓhalf2 : Real.Gamma (1 + β / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓnegβ : Real.Gamma (-β / 2) ≠ 0 :=
    gamma_ne_zero_of_gt_neg_two (x := -β / 2) (by linarith)
      (fun h ↦ hβ0 (by linarith)) (by linarith)
  have hΓmid : Real.Gamma ((α - β + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓend : Real.Gamma ((1 + β - α) / 2) ≠ 0 :=
    gamma_ne_zero_of_gt_neg_two (x := (1 + β - α) / 2) (by linarith)
      (fun h ↦ hαβ1 (by linarith)) (by linarith)
  have hdup1 := Real.Gamma_mul_Gamma_add_half ((1 + β) / 2)
  rw [show (1 + β) / 2 + 1 / 2 = 1 + β / 2 by ring, show 2 * ((1 + β) / 2) = β + 1 by ring,
    show 1 - (β + 1) = -β by ring] at hdup1
  have hrefl1 := Real.Gamma_mul_Gamma_one_sub (-β / 2)
  rw [show 1 - (-β / 2) = 1 + β / 2 by ring, show Real.pi * (-β / 2) = -(Real.pi * β / 2) by
    ring, Real.sin_neg, div_neg] at hrefl1
  have hdup2 := Real.Gamma_mul_Gamma_add_half ((α - β) / 2)
  rw [show (α - β) / 2 + 1 / 2 = (α - β + 1) / 2 by ring,
    show 2 * ((α - β) / 2) = α - β by ring] at hdup2
  have hrefl2 := Real.Gamma_mul_Gamma_one_sub ((α - β + 1) / 2)
  rw [show 1 - (α - β + 1) / 2 = (1 + β - α) / 2 by ring,
    show Real.pi * ((α - β + 1) / 2) = Real.pi * (α - β) / 2 + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two] at hrefl2
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpow2 : (2 : ℝ) ^ α * 2 ^ (-β) * 2 ^ (1 - (α - β)) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show α + -β + (1 - (α - β)) = 1 by ring,
      Real.rpow_one]
  have hsqrt2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h2a : (2 : ℝ) ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2b : (2 : ℝ) ^ (1 - (α - β)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hΓβ1 : Real.Gamma (β + 1) =
      Real.Gamma ((1 + β) / 2) * Real.Gamma (1 + β / 2) / (2 ^ (-β) * Real.sqrt Real.pi) :=
    (eq_div_iff (mul_ne_zero h2a hsqrt)).2 (by linarith [hdup1])
  have hΓαβ : Real.Gamma (α - β) =
      Real.Gamma ((α - β) / 2) * Real.Gamma ((α - β + 1) / 2) /
        (2 ^ (1 - (α - β)) * Real.sqrt Real.pi) :=
    (eq_div_iff (mul_ne_zero h2b hsqrt)).2 (by linarith [hdup2])
  have hsin1 : Real.sin (Real.pi * β / 2) =
      -(Real.pi / (Real.Gamma (-β / 2) * Real.Gamma (1 + β / 2))) := by
    calc
      Real.sin (Real.pi * β / 2) = -(Real.pi / -(Real.pi / Real.sin (Real.pi * β / 2))) := by
        field_simp [hsin_β, Real.pi_pos.ne']
      _ = -(Real.pi / (Real.Gamma (-β / 2) * Real.Gamma (1 + β / 2))) := by rw [hrefl1]
  have hcos2 : Real.cos (Real.pi * (α - β) / 2) =
      Real.pi / (Real.Gamma ((α - β + 1) / 2) * Real.Gamma ((1 + β - α) / 2)) := by
    calc
      Real.cos (Real.pi * (α - β) / 2) =
          Real.pi / (Real.pi / Real.cos (Real.pi * (α - β) / 2)) := by
        field_simp [hcos_αβ, Real.pi_pos.ne']
      _ = Real.pi / (Real.Gamma ((α - β + 1) / 2) * Real.Gamma ((1 + β - α) / 2)) := by rw [hrefl2]
  rw [kappaDelta_def, show (-β + α) / 2 = (α - β) / 2 by ring,
    show (1 - -β) / 2 = (1 + β) / 2 by ring, show (1 - -β - α) / 2 = (1 + β - α) / 2 by ring,
    hΓβ1, hΓαβ, hsin1, hcos2]
  set GA := Real.Gamma ((1 + β) / 2)
  set GB := Real.Gamma (1 + β / 2)
  set GC := Real.Gamma (-β / 2)
  set GD := Real.Gamma ((α - β) / 2)
  set GE := Real.Gamma ((α - β + 1) / 2)
  set GF := Real.Gamma ((1 + β - α) / 2)
  set P₂ := (2 : ℝ) ^ (-β)
  set Q₂ := (2 : ℝ) ^ (1 - (α - β))
  set Sπ := Real.sqrt Real.pi
  calc
    -2 * (GA * GB / (P₂ * Sπ)) * (GD * GE / (Q₂ * Sπ)) *
          (-(Real.pi / (GC * GB))) * (Real.pi / (GE * GF)) / Real.pi
        = (2 / (P₂ * Q₂)) * (GD * GA / (GC * GF)) * (Real.pi / (Sπ * Sπ)) := by
          field_simp [hΓhalf2, hΓnegβ, hΓmid, hΓend, h2a, h2b, hsqrt, Real.pi_pos.ne']
    _ = ((2 : ℝ) ^ α * P₂ * Q₂ / (P₂ * Q₂)) * (GD * GA / (GC * GF)) * 1 := by
          rw [show Sπ * Sπ = Real.pi from hsqrt2, div_self Real.pi_pos.ne', hpow2]
    _ = (2 : ℝ) ^ α * GD * GA / (GC * GF) := by
          field_simp [h2a, h2b]

end Papers.arxiv_2608_24389
