module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Waves within a network of slowly time-modulated
   interfaces: time-dependent effective properties, reciprocity and high-order dispersion",
   arXiv:2603.27641 (v1), https://arxiv.org/abs/2603.27641. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27641.CellProblems

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Sqrt

/-!
# High-Order Homogenization, Variational Identities, Reciprocity, and Limit Case

Formalizes Appendix E variational identities (`\label{IRiii}`–`\label{IRvii}`), Sections 4.a–4.b
first- and second-order effective models (`\label{WaveAdim1}`, `\label{WaveAdim2}`, `\label{FU0}`),
Remark 2 (`\label{FU0_perf_contact}`), Proposition 1 reciprocity (`\label{PropRecipro}`), and the
Section 4.c limit case $\alpha = \beta = 1, m_\ell = 0$ (`\label{Simpl_F}`,
`\label{WaveTotal2_simpl}`, `\label{eq:dim_order2}`, `\label{eq:dim_order2Num}`).

## Main declarations
`variational_IRiii`..`variational_IRvii_repaired`, `willisCouplingDeriv`, `firstOrderForcing`,
`first_order_effective_eq_general`, `first_order_effective_eq_homogeneous`,
`second_order_effective_eq`, `perfect_contact_secondOrderForcing`, `perfect_contact_coeffA_eq`,
`perfect_contact_coeffB_eq`, `perfect_contact_const_alpha`, `perfect_contact_const_beta`,
`reflectX`, `second_order_reciprocity`, `limit_case_effectiveAlpha0`, `limit_case_P3_eq_zero`,
`limit_case_P4_eq_zero`, `limit_case_cellMean_deriv_P6`..`limit_case_cellMean_deriv_P8`,
`deriv_limitParamB2`, `limit_case_secondOrderForcing`, `limit_case_waveTotal2_simpl`,
`dim_order2_iff_waveTotal2_simpl`, `dim_order2_iff_dim_order2Num`, `dim_order2_reciprocity`.

## Source correspondence & errata
`main-unformat.tex` (`arXiv:2603.27641v1`): Sections 4.a–4.c,
Section 5.a, and Appendix E. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2603_27641

open scoped Topology
open Filter MeasureTheory Set

public section

variable {N : ℕ} {P : InterfacePartition N}

/-! ### Private calculus and cell-BVP helpers -/

private theorem pc_flux0 {β g : ℝ → ℝ} {c jU jS : Fin N → ℝ} {p : ℝ → ℝ}
    (hp : SolvesCellBVP P β (fun _ ↦ 0) g c jU jS p) : PiecewiseCont P (fun y ↦ β y * deriv p y) :=
  by simpa only [zero_add] using hp.flux_reg.toPiecewiseCont

private theorem pc_mul_sq {α f : ℝ → ℝ} (hα : PiecewiseCont P α) (hf : PiecewiseCont P f) :
    PiecewiseCont P (fun y ↦ α y * f y ^ 2) := by simpa only [sq] using hα.mul (hf.mul hf)

private theorem cellMean_const_sub_mul {α p : ℝ → ℝ} {c : ℝ}
    (hα : PiecewiseCont P α) (hp : PiecewiseCont P p) (hm : cellMean p = 0) :
    cellMean (fun y ↦ (c - α y) * p y) = -cellMean (fun y ↦ α y * p y) := by
  rw [show (fun y ↦ (c - α y) * p y) = fun y ↦ c * p y - α y * p y from funext fun _ ↦ by ring,
    cellMean_sub (hp.const_mul c) (hα.mul hp), cellMean_const_mul, hm, mul_zero, zero_sub]

private theorem bvp_zero_eq_zero {β : ℝ → ℝ} {c : Fin N → ℝ} {p : ℝ → ℝ}
    (hp : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c (fun _ ↦ 0) (fun _ ↦ 0) p)
    (hβ : PiecewiseCont P β) {m₀ : ℝ} (hm₀ : 0 < m₀) (hβ_b : ∀ y, m₀ ≤ β y) (hc : ∀ ℓ, 0 ≤ c ℓ) :
    (∀ ℓ, ∀ y ∈ P.subinterval ℓ, p y = 0) ∧ (∀ ℓ, ∀ y ∈ P.subinterval ℓ, deriv p y = 0) ∧
    (∀ ℓ, jump p (P.pos ℓ) = 0 ∧ ifaceMean p (P.pos ℓ) = 0) := by
  have hfl : (fun y ↦ β y * (0 + deriv (fun _ : ℝ ↦ (0 : ℝ)) y)) = fun _ ↦ 0 := by funext; simp
  have hsub := hp.unique_on_subintervals
    ⟨piecewiseC1_const P 0, by rw [hfl]; exact piecewiseC1_const P 0, fun _ _ _ ↦ by rw [hfl]; simp,
      fun _ ↦ by rw [hfl]; simp, fun _ ↦ by rw [hfl]; simp, cellMean_const 0⟩ hβ hm₀ hβ_b hc
  refine ⟨hsub, fun ℓ y hy ↦ by rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
      ((P.isOpen_subinterval ℓ).mem_nhds hy) (hsub ℓ)), deriv_const], fun ℓ ↦ ?_⟩
  have h := jump_congr_subintervals hp.reg.toPiecewiseCont (piecewiseCont_const P 0) hsub ℓ
  rw [h.1, h.2, jump_const, ifaceMean_const]; exact ⟨rfl, rfl⟩

private theorem green_zero_source {β s₁ s₂ g₂ : ℝ → ℝ} {c jU₁ jS₂ : Fin N → ℝ} {p q : ℝ → ℝ}
    (hp : SolvesCellBVP P β s₁ (fun _ ↦ 0) c jU₁ (fun _ ↦ 0) p)
    (hq : SolvesCellBVP P β s₂ g₂ c (fun _ ↦ 0) jS₂ q) (hg₂ : PiecewiseCont P g₂) :
    -cellMean (fun y ↦ g₂ y * p y) = cellMean (fun y ↦ β y * (s₁ y * deriv q y - s₂ y * deriv p y))
      - ∑ ℓ : Fin N, (jS₂ ℓ * ifaceMean p (P.pos ℓ) +
          ifaceMean (fun z ↦ β z * (s₂ z + deriv q z)) (P.pos ℓ) * jU₁ ℓ) := by
  have hg := hp.green_identity hq (piecewiseCont_const P 0) hg₂
  simp only [zero_mul, mul_zero, zero_sub, sub_self, add_zero] at hg
  rw [cellMean_neg, ← sub_neg_eq_add, ← Finset.sum_neg_distrib] at hg
  rw [hg]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem deriv_scale_apply (g : ℝ → ℝ) (a x : ℝ) :
    deriv (fun ξ ↦ g (a * ξ)) x = a * deriv g (a * x) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hd : DifferentiableAt ℝ g (a * x)
    · simpa [Function.comp_def, mul_comm] using
        (hd.hasDerivAt.comp x ((hasDerivAt_id x).const_mul a)).deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun ξ ↦ g (a * ξ)) x := fun h ↦ by
        have hc := (show DifferentiableAt ℝ (fun ξ ↦ g (a * ξ)) (a⁻¹ * (a * x)) by
          rwa [inv_mul_cancel_left₀ ha]).comp (a * x) (differentiableAt_id.const_mul a⁻¹)
        rw [show ((fun ξ ↦ g (a * ξ)) ∘ fun ξ ↦ a⁻¹ * ξ) = g from
          funext fun ξ ↦ by simp [mul_inv_cancel_left₀ ha]] at hc; exact hd hc
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

private theorem partial_scale (u : ℝ → ℝ → ℝ) (c a b x t : ℝ) :
    let U := fun X T ↦ c * u (a * X) (b * T)
    partialXX U x t = c * a ^ 2 * partialXX u (a * x) (b * t) ∧
    partialTT U x t = c * b ^ 2 * partialTT u (a * x) (b * t) ∧
    partialXXT U x t = c * a ^ 2 * b * partialXXT u (a * x) (b * t) := by
  intro U
  have hX : ∀ ξ τ, partialX U ξ τ = c * a * partialX u (a * ξ) (b * τ) := fun ξ τ ↦ by
    rw [partialX_apply, partialX_apply, deriv_const_mul_field,
      deriv_scale_apply (fun z ↦ u z (b * τ)) a ξ]; ring
  have hT : ∀ ξ τ, partialT U ξ τ = c * b * partialT u (a * ξ) (b * τ) := fun ξ τ ↦ by
    rw [partialT_apply, partialT_apply, deriv_const_mul_field,
      deriv_scale_apply (fun s ↦ u (a * ξ) s) b τ]; ring
  have hXX : ∀ ξ τ, partialXX U ξ τ = c * a ^ 2 * partialXX u (a * ξ) (b * τ) := fun ξ τ ↦ by
    rw [partialXX_apply, partialX_apply, show (fun z ↦ partialX U z τ) =
      fun z ↦ (c * a) * partialX u (a * z) (b * τ) from funext (hX · τ), deriv_const_mul_field,
      deriv_scale_apply (fun z ↦ partialX u z (b * τ)) a ξ, ← partialX_apply, ← partialXX_apply]
    ring
  refine ⟨hXX x t, ?_, ?_⟩
  · rw [partialTT_apply, partialT_apply, show (fun τ ↦ partialT U x τ) =
      fun τ ↦ (c * b) * partialT u (a * x) (b * τ) from funext (hT x), deriv_const_mul_field,
      deriv_scale_apply (fun s ↦ partialT u (a * x) s) b t, ← partialT_apply, ← partialTT_apply]
    ring
  · rw [partialXXT_apply, partialT_apply, show (fun τ ↦ partialXX U x τ) =
      fun τ ↦ (c * a ^ 2) * partialXX u (a * x) (b * τ) from funext (hXX x), deriv_const_mul_field,
      deriv_scale_apply (fun s ↦ partialXX u (a * x) s) b t, ← partialT_apply, ← partialXXT_apply]
    ring

/-! ### Appendix E: Variational identities (`\label{IRiii}`–`\label{IRvii}`) -/

/-- **Eq. `\label{IRiii}`**: $\langle \beta \partial_y P_3 - \alpha P_1 \rangle
  - \sum_\ell m_\ell \llangle P_1 \rrangle_\ell = 0$. -/
theorem variational_IRiii {α β : ℝ → ℝ} {c m : Fin N → ℝ} {p₁ p₃ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P β c p₁) (hp₃ : SolvesCellP3 P α β c m p₃) (hα : PiecewiseCont P α) :
    cellMean (fun y ↦ β y * deriv p₃ y - α y * p₁ y) - ∑ ℓ, m ℓ * ifaceMean p₁ (P.pos ℓ) = 0 := by
  rw [solvesCellP1_iff] at hp₁; rw [solvesCellP3_iff] at hp₃
  have hg := green_zero_source hp₁ hp₃ ((piecewiseCont_const P (cellMean α + ∑ ℓ, m ℓ)).sub hα)
  rw [cellMean_const_sub_mul hα hp₁.reg.toPiecewiseCont hp₁.mean_zero, neg_neg] at hg
  simp only [mul_zero, zero_mul, add_zero, one_mul, sub_zero] at hg
  rw [cellMean_sub (pc_flux0 hp₃) (hα.mul hp₁.reg.toPiecewiseCont)]; linarith

/-- **Eq. `\label{IRiv}`**: $\langle \beta \partial_y P_4 \rangle
  - \sum_\ell m_\ell' \llangle P_1 \rrangle_\ell = 0$. -/
theorem variational_IRiv {β : ℝ → ℝ} {c m' : Fin N → ℝ} {p₁ p₄ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P β c p₁) (hp₄ : SolvesCellP4 P β c m' p₄) :
    cellMean (fun y ↦ β y * deriv p₄ y) - ∑ ℓ : Fin N, m' ℓ * ifaceMean p₁ (P.pos ℓ) = 0 := by
  rw [solvesCellP1_iff] at hp₁; rw [solvesCellP4_iff] at hp₄
  have hg := green_zero_source hp₁ hp₄ (piecewiseCont_const P (∑ ℓ : Fin N, m' ℓ))
  simp only [cellMean_const_mul, hp₁.mean_zero, mul_zero, zero_mul, neg_zero, one_mul, sub_zero,
    add_zero] at hg; linarith

private theorem variational_zero_source_P3 {α β : ℝ → ℝ} {c m jU : Fin N → ℝ} {q p₃ : ℝ → ℝ}
    (hq : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c jU (fun _ ↦ 0) q)
    (hp₃ : SolvesCellP3 P α β c m p₃) (hα : PiecewiseCont P α) :
    cellMean (fun y ↦ -(α y * q y)) - ∑ ℓ : Fin N, m ℓ * ifaceMean q (P.pos ℓ) =
      ∑ ℓ : Fin N, jU ℓ * ifaceMean (fun y ↦ β y * deriv p₃ y) (P.pos ℓ) := by
  rw [solvesCellP3_iff] at hp₃
  have hg := green_zero_source hq hp₃ ((piecewiseCont_const P (cellMean α + ∑ ℓ, m ℓ)).sub hα)
  rw [cellMean_const_sub_mul hα hq.reg.toPiecewiseCont hq.mean_zero, neg_neg] at hg
  simp only [zero_mul, sub_self, mul_zero, cellMean_const, zero_sub, zero_add,
    Finset.sum_add_distrib] at hg
  rw [show ∑ ℓ : Fin N, ifaceMean (fun z ↦ β z * deriv p₃ z) (P.pos ℓ) * jU ℓ =
      ∑ ℓ : Fin N, jU ℓ * ifaceMean (fun z ↦ β z * deriv p₃ z) (P.pos ℓ) from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _] at hg; rw [cellMean_neg]; linarith

/-- **Repaired eq. `\label{IRv}`**: $\langle -\alpha \partial_t P_1 \rangle
  - \sum_\ell m_\ell \llangle \partial_t P_1 \rrangle_\ell
  = \beta_0 \sum_\ell c_\ell' \llangle \beta \partial_y P_3 \rrangle_\ell$. -/
theorem variational_IRv_repaired {α β : ℝ → ℝ} {c c' m : Fin N → ℝ} {β₀ : ℝ} {dtP₁ p₃ : ℝ → ℝ}
    (hdt : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c (fun ℓ ↦ c' ℓ * β₀) (fun _ ↦ 0) dtP₁)
    (hp₃ : SolvesCellP3 P α β c m p₃) (hα : PiecewiseCont P α) :
    cellMean (fun y ↦ -(α y * dtP₁ y)) - ∑ ℓ : Fin N, m ℓ * ifaceMean dtP₁ (P.pos ℓ) =
      β₀ * ∑ ℓ : Fin N, c' ℓ * ifaceMean (fun y ↦ β y * deriv p₃ y) (P.pos ℓ) := by
  rw [variational_zero_source_P3 hdt hp₃ hα, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Repaired eq. `\label{IRvi}`**: $\langle -\alpha \partial_{tt}^2 P_1 \rangle
  - \sum_\ell m_\ell \llangle \partial_{tt}^2 P_1 \rrangle_\ell
  = \sum_\ell (c_\ell'' \beta_0 + 2 c_\ell' \beta_0') \llangle \beta \partial_y P_3 \rrangle_\ell$.
-/
theorem variational_IRvi_repaired {α β : ℝ → ℝ} {c c' c'' m : Fin N → ℝ} {β₀ β₀' : ℝ}
    {dttP₁ p₃ : ℝ → ℝ} (hdtt : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c
      (fun ℓ ↦ c'' ℓ * β₀ + 2 * c' ℓ * β₀') (fun _ ↦ 0) dttP₁)
    (hp₃ : SolvesCellP3 P α β c m p₃) (hα : PiecewiseCont P α) :
    cellMean (fun y ↦ -(α y * dttP₁ y)) - ∑ ℓ : Fin N, m ℓ * ifaceMean dttP₁ (P.pos ℓ) =
      ∑ ℓ : Fin N, (c'' ℓ * β₀ + 2 * c' ℓ * β₀') * ifaceMean (fun y ↦ β y * deriv p₃ y) (P.pos ℓ) :=
  variational_zero_source_P3 hdtt hp₃ hα

/-- **Repaired eq. `\label{IRvii}`**: $-\sum_\ell m_\ell' \llangle \partial_t P_1 \rrangle_\ell
  = \beta_0 \sum_\ell c_\ell' \llangle \beta \partial_y P_4 \rrangle_\ell$. -/
theorem variational_IRvii_repaired {β : ℝ → ℝ} {c c' m' : Fin N → ℝ} {β₀ : ℝ} {dtP₁ p₄ : ℝ → ℝ}
    (hdt : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c (fun ℓ ↦ c' ℓ * β₀) (fun _ ↦ 0) dtP₁)
    (hp₄ : SolvesCellP4 P β c m' p₄) :
    -∑ ℓ : Fin N, m' ℓ * ifaceMean dtP₁ (P.pos ℓ) =
      β₀ * ∑ ℓ : Fin N, c' ℓ * ifaceMean (fun y ↦ β y * deriv p₄ y) (P.pos ℓ) := by
  rw [solvesCellP4_iff] at hp₄
  have hg := green_zero_source hdt hp₄ (piecewiseCont_const P (∑ ℓ : Fin N, m' ℓ))
  simp only [cellMean_const_mul, hdt.mean_zero, mul_zero, neg_zero, zero_mul, sub_self,
    cellMean_const, zero_sub, zero_add, Finset.sum_add_distrib] at hg
  rw [Finset.mul_sum, show ∑ ℓ : Fin N, β₀ * (c' ℓ * ifaceMean (fun y ↦ β y * deriv p₄ y) (P.pos ℓ))
    = ∑ ℓ : Fin N, ifaceMean (fun z ↦ β z * deriv p₄ z) (P.pos ℓ) * (c' ℓ * β₀) from
    Finset.sum_congr rfl fun _ _ ↦ by ring]; linarith

/-- Static-compliance vanishing ($c_\ell' = c_\ell'' = 0$) for `\label{IRv}`–`\label{IRvii}`. -/
theorem variational_IRv_vi_vii_of_static_compliance {α β : ℝ → ℝ} {c c' c'' m m' : Fin N → ℝ}
    {β₀ β₀' : ℝ} {dtP₁ dttP₁ p₃ p₄ : ℝ → ℝ}
    (hdt : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c (fun ℓ ↦ c' ℓ * β₀) (fun _ ↦ 0) dtP₁)
    (hdtt : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c
      (fun ℓ ↦ c'' ℓ * β₀ + 2 * c' ℓ * β₀') (fun _ ↦ 0) dttP₁)
    (hp₃ : SolvesCellP3 P α β c m p₃) (hp₄ : SolvesCellP4 P β c m' p₄)
    (hα : PiecewiseCont P α) (hc' : ∀ ℓ, c' ℓ = 0) (hc'' : ∀ ℓ, c'' ℓ = 0) :
    (cellMean (fun y ↦ -(α y * dtP₁ y)) - ∑ ℓ, m ℓ * ifaceMean dtP₁ (P.pos ℓ) = 0) ∧
    (cellMean (fun y ↦ -(α y * dttP₁ y)) - ∑ ℓ, m ℓ * ifaceMean dttP₁ (P.pos ℓ) = 0) ∧
    (-∑ ℓ, m' ℓ * ifaceMean dtP₁ (P.pos ℓ) = 0) :=
  ⟨by rw [variational_IRv_repaired hdt hp₃ hα]; simp [hc'],
   by rw [variational_IRvi_repaired hdtt hp₃ hα]; simp [hc', hc''],
   by rw [variational_IRvii_repaired hdt hp₄]; simp [hc']⟩

/-- Constant-density, zero-inertia vanishing ($\alpha \equiv \alpha_c$, $m_\ell = m_\ell' = 0$). -/
theorem variational_IRv_vi_vii_of_const_alpha_zero_inertia {α_c : ℝ} {m m' : Fin N → ℝ}
    {dtP₁ dttP₁ : ℝ → ℝ} (hm : ∀ ℓ, m ℓ = 0) (hm' : ∀ ℓ, m' ℓ = 0)
    (hdt_mean : cellMean dtP₁ = 0) (hdtt_mean : cellMean dttP₁ = 0) :
    (cellMean (fun y ↦ -(α_c * dtP₁ y)) - ∑ ℓ, m ℓ * ifaceMean dtP₁ (P.pos ℓ) = 0) ∧
    (cellMean (fun y ↦ -(α_c * dttP₁ y)) - ∑ ℓ, m ℓ * ifaceMean dttP₁ (P.pos ℓ) = 0) ∧
    (-∑ ℓ, m' ℓ * ifaceMean dtP₁ (P.pos ℓ) = 0) :=
  ⟨by simp [hm, cellMean_neg, cellMean_const_mul, hdt_mean],
   by simp [hm, cellMean_neg, cellMean_const_mul, hdtt_mean], by simp [hm']⟩

/-! ### Section 4.a: First-order effective model (`\label{WaveAdim1}`) -/

/-- Time-derivative counterpart $W'(t)$ of the first-order Willis coupling coefficient. -/
noncomputable def willisCouplingDeriv (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -cellMean (fun y ↦ α y * partialTT P₁ y t) - ∑ ℓ : Fin N,
    (deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ) +
      m ℓ t * ifaceMean (fun y ↦ partialTT P₁ y t) (P.pos ℓ))

theorem willisCouplingDeriv_def (P : InterfacePartition N) (α : ℝ → ℝ) (m : Fin N → ℝ → ℝ)
    (P₁ : ℝ → ℝ → ℝ) (t : ℝ) : willisCouplingDeriv P α m P₁ t =
      -cellMean (fun y ↦ α y * partialTT P₁ y t) - ∑ ℓ : Fin N,
        (deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ) +
          m ℓ t * ifaceMean (fun y ↦ partialTT P₁ y t) (P.pos ℓ)) := by rfl

/-- Expanded right-hand side of the averaged $\mathcal{O}(\eta^1)$ equation (lines 520–525). -/
noncomputable def firstOrderForcing (P : InterfacePartition N) (α β : ℝ → ℝ) (m : Fin N → ℝ → ℝ)
    (P₁ P₂ P₃ P₄ u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  cellMean (fun y ↦ β y * (P₁ y t + partialX P₂ y t)) * partialX (partialXX u) x t +
  (cellMean (fun y ↦ -(α y * partialTT P₁ y t)) - ∑ ℓ : Fin N,
    (deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ) +
      m ℓ t * ifaceMean (fun y ↦ partialTT P₁ y t) (P.pos ℓ))) * partialX u x t +
  (cellMean (fun y ↦ -2 * α y * partialT P₁ y t) + cellMean (fun y ↦ β y * partialX P₄ y t) -
    ∑ ℓ : Fin N, (deriv (m ℓ) t * ifaceMean (P₁ · t) (P.pos ℓ) +
      2 * m ℓ t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ))) * partialXT u x t +
  (cellMean (fun y ↦ -(α y * P₁ y t)) + cellMean (fun y ↦ β y * partialX P₃ y t) -
    ∑ ℓ : Fin N, m ℓ t * ifaceMean (P₁ · t) (P.pos ℓ)) * partialX (partialTT u) x t

theorem firstOrderForcing_def (P : InterfacePartition N) (α β : ℝ → ℝ) (m : Fin N → ℝ → ℝ)
    (P₁ P₂ P₃ P₄ u : ℝ → ℝ → ℝ) (x t : ℝ) : firstOrderForcing P α β m P₁ P₂ P₃ P₄ u x t =
      cellMean (fun y ↦ β y * (P₁ y t + partialX P₂ y t)) * partialX (partialXX u) x t +
      (cellMean (fun y ↦ -(α y * partialTT P₁ y t)) - ∑ ℓ : Fin N,
        (deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ) +
          m ℓ t * ifaceMean (fun y ↦ partialTT P₁ y t) (P.pos ℓ))) * partialX u x t +
      (cellMean (fun y ↦ -2 * α y * partialT P₁ y t) + cellMean (fun y ↦ β y * partialX P₄ y t) -
        ∑ ℓ : Fin N, (deriv (m ℓ) t * ifaceMean (P₁ · t) (P.pos ℓ) +
          2 * m ℓ t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ))) * partialXT u x t +
      (cellMean (fun y ↦ -(α y * P₁ y t)) + cellMean (fun y ↦ β y * partialX P₃ y t) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (P₁ · t) (P.pos ℓ)) * partialX (partialTT u) x t := by rfl

/-- For constant bulk density and zero interface inertia, $W(t) = 0$ and $W'(t) = 0$. -/
theorem willisCoupling_eq_zero_of_const_alpha_zero_inertia {α_c : ℝ} {P₁ : ℝ → ℝ → ℝ} {t : ℝ}
    (hdt_mean : cellMean (fun y ↦ partialT P₁ y t) = 0)
    (hdtt_mean : cellMean (fun y ↦ partialTT P₁ y t) = 0) :
    willisCoupling P (fun _ ↦ α_c) (fun _ _ ↦ 0) P₁ t = 0 ∧
      willisCouplingDeriv P (fun _ ↦ α_c) (fun _ _ ↦ 0) P₁ t = 0 := by
  rw [willisCoupling_def, willisCouplingDeriv_def, cellMean_const_mul, cellMean_const_mul,
    hdt_mean, hdtt_mean]; simp

/-- In the static-compliance regime ($c_\ell' = c_\ell'' = 0$), $W(t) = 0$ and $W'(t) = 0$. -/
theorem willisCoupling_eq_zero_of_static_compliance {α β : ℝ → ℝ} {c c' c'' : Fin N → ℝ}
    {m : Fin N → ℝ → ℝ} {β₀ β₀' t : ℝ} {P₁ : ℝ → ℝ → ℝ} {p₃ p₄ : ℝ → ℝ}
    (hdt : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c (fun ℓ ↦ c' ℓ * β₀) (fun _ ↦ 0)
      (fun y ↦ partialT P₁ y t))
    (hdtt : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c
      (fun ℓ ↦ c'' ℓ * β₀ + 2 * c' ℓ * β₀') (fun _ ↦ 0) (fun y ↦ partialTT P₁ y t))
    (hp₃ : SolvesCellP3 P α β c (m · t) p₃) (hp₄ : SolvesCellP4 P β c (fun ℓ ↦ deriv (m ℓ) t) p₄)
    (hα : PiecewiseCont P α) (hc' : ∀ ℓ, c' ℓ = 0) (hc'' : ∀ ℓ, c'' ℓ = 0) :
    willisCoupling P α m P₁ t = 0 ∧ willisCouplingDeriv P α m P₁ t = 0 := by
  rcases variational_IRv_vi_vii_of_static_compliance hdt hdtt hp₃ hp₄ hα hc' hc'' with ⟨h5, h6, h7⟩
  rw [cellMean_neg] at h5 h6
  rw [willisCoupling_def, willisCouplingDeriv_def, Finset.sum_add_distrib]; exact ⟨h5, by linarith⟩

private theorem firstOrderForcing_eq_willis {α β : ℝ → ℝ} {c m : Fin N → ℝ → ℝ}
    {P₁ P₂ P₃ P₄ u : ℝ → ℝ → ℝ} {x t : ℝ} (hp₁ : SolvesCellP1 P β (c · t) (P₁ · t))
    (hp₂ : SolvesCellP2 P β (c · t) (P₁ · t) (P₂ · t))
    (hp₃ : SolvesCellP3 P α β (c · t) (m · t) (P₃ · t))
    (hp₄ : SolvesCellP4 P β (c · t) (fun ℓ ↦ deriv (m ℓ) t) (P₄ · t))
    (hα : PiecewiseCont P α) (hβ : PiecewiseCont P β)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hβ_b : ∀ y, m₀ ≤ β y) (hc : ∀ ℓ, 0 ≤ c ℓ t) :
    firstOrderForcing P α β m P₁ P₂ P₃ P₄ u x t =
      2 * willisCoupling P α m P₁ t * partialXT u x t +
        willisCouplingDeriv P α m P₁ t * partialX u x t := by
  have hp₁_b := (solvesCellP1_iff _ _ _ _).mp hp₁
  have h2 : cellMean (fun y ↦ β y * (P₁ y t + partialX P₂ y t)) = 0 := by
    simpa only [partialX_apply] using
      (hp₂.add_deriv_eq_zero hβ hp₁_b.reg.toPiecewiseCont hp₁_b.mean_zero hm₀ hβ_b hc).2.2
  have h3 := variational_IRiii hp₁ hp₃ hα
  rw [cellMean_sub (pc_flux0 ((solvesCellP3_iff _ _ _ _ _ _).mp hp₃))
    (hα.mul hp₁_b.reg.toPiecewiseCont)] at h3
  have h4 := variational_IRiv hp₁ hp₄
  rw [firstOrderForcing_def, h2, cellMean_neg, cellMean_neg, ← willisCouplingDeriv_def,
    willisCoupling_def, Finset.sum_add_distrib, show cellMean (fun y ↦ -2 * α y * partialT P₁ y t) =
      (-2 : ℝ) * cellMean (fun y ↦ α y * partialT P₁ y t) by
      simpa only [mul_assoc] using cellMean_const_mul (-2) (fun y ↦ α y * partialT P₁ y t),
    show ∑ ℓ : Fin N, (2 * m ℓ t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ)) =
      2 * ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp only [partialX_apply]
  rw [show -cellMean (fun y ↦ α y * P₁ y t) + cellMean (fun y ↦ β y * deriv (P₃ · t) y) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (P₁ · t) (P.pos ℓ) = 0 by linarith,
      show cellMean (fun y ↦ β y * deriv (P₄ · t) y) =
        ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (P₁ · t) (P.pos ℓ) by linarith]; ring

/-- **General first-order effective equation (Section 4.a, lines 520–525)**:
$\partial_t(\alpha_0 \partial_t \overline{u}_1) - \beta_0 \partial_{xx}^2 \overline{u}_1
  = 2 W(t) \partial_{xt}^2 \overline{u}_0 + W'(t) \partial_x \overline{u}_0$. -/
theorem first_order_effective_eq_general {α β : ℝ → ℝ} {c m : Fin N → ℝ → ℝ}
    {P₁ P₂ P₃ P₄ u0 u1 : ℝ → ℝ → ℝ} {x t : ℝ} (hp₁ : SolvesCellP1 P β (c · t) (P₁ · t))
    (hp₂ : SolvesCellP2 P β (c · t) (P₁ · t) (P₂ · t))
    (hp₃ : SolvesCellP3 P α β (c · t) (m · t) (P₃ · t))
    (hp₄ : SolvesCellP4 P β (c · t) (fun ℓ ↦ deriv (m ℓ) t) (P₄ · t))
    (hα : PiecewiseCont P α) (hβ : PiecewiseCont P β) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hβ_b : ∀ y, m₀ ≤ β y) (hc : ∀ ℓ, 0 ≤ c ℓ t)
    (havg : deriv (fun τ ↦ effectiveAlpha0 α m τ * partialT u1 x τ) t -
        effectiveBeta0 β c t * partialXX u1 x t = firstOrderForcing P α β m P₁ P₂ P₃ P₄ u0 x t) :
    deriv (fun τ ↦ effectiveAlpha0 α m τ * partialT u1 x τ) t -
      effectiveBeta0 β c t * partialXX u1 x t = 2 * willisCoupling P α m P₁ t * partialXT u0 x t +
        willisCouplingDeriv P α m P₁ t * partialX u0 x t := by
  rw [havg, firstOrderForcing_eq_willis hp₁ hp₂ hp₃ hp₄ hα hβ hm₀ hβ_b hc]

/-- **Eq. `\label{WaveAdim1}`**: Whenever $W(t) = W'(t) = 0$,
$\partial_t(\alpha_0 \partial_t \overline{u}_1) - \beta_0 \partial_{xx}^2 \overline{u}_1 = 0$. -/
theorem first_order_effective_eq_homogeneous {α β : ℝ → ℝ} {c m : Fin N → ℝ → ℝ}
    {P₁ u0 u1 : ℝ → ℝ → ℝ} {x t : ℝ}
    (hgen : deriv (fun τ ↦ effectiveAlpha0 α m τ * partialT u1 x τ) t -
      effectiveBeta0 β c t * partialXX u1 x t = 2 * willisCoupling P α m P₁ t * partialXT u0 x t +
        willisCouplingDeriv P α m P₁ t * partialX u0 x t)
    (hW : willisCoupling P α m P₁ t = 0) (hW' : willisCouplingDeriv P α m P₁ t = 0) :
    deriv (fun τ ↦ effectiveAlpha0 α m τ * partialT u1 x τ) t -
        effectiveBeta0 β c t * partialXX u1 x t = 0 := by rw [hgen, hW, hW']; ring

/-! ### Section 4.b: Second-order effective model, Remark 2, and Proposition 1 -/

/-- **Eqs. `\label{WaveAdim2}` and `\label{FU0}`**: Applying `\label{Beta0Def}`, `\label{P1dP2}`,
`\label{P2dP5}`, `\label{IRiii}`, `\label{IRiv}`, and $W = W' = 0$ yields
$\partial_t(\alpha_0 \partial_t \overline{u}_2) - \beta_0 \partial_{xx}^2 \overline{u}_2
  = \mathcal{F}(\overline{u}_0)$. -/
theorem second_order_effective_eq {α β : ℝ → ℝ} {c m : Fin N → ℝ → ℝ}
    {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ u0 u1 u2 : ℝ → ℝ → ℝ} {x t : ℝ}
    (hp₁ : SolvesCellP1 P β (c · t) (P₁ · t)) (hp₂ : SolvesCellP2 P β (c · t) (P₁ · t) (P₂ · t))
    (hp₃ : SolvesCellP3 P α β (c · t) (m · t) (P₃ · t))
    (hp₄ : SolvesCellP4 P β (c · t) (fun ℓ ↦ deriv (m ℓ) t) (P₄ · t))
    (hp₅ : SolvesCellP5 P β (c · t) (P₂ · t) (P₅ · t))
    (hα : PiecewiseCont P α) (hβ : PiecewiseCont P β) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hβ_b : ∀ y, m₀ ≤ β y) (hc : ∀ ℓ, 0 ≤ c ℓ t)
    (hW : willisCoupling P α m P₁ t = 0) (hW' : willisCouplingDeriv P α m P₁ t = 0)
    (havg : deriv (fun τ ↦ effectiveAlpha0 α m τ * partialT u2 x τ) t -
        cellMean (fun y ↦ β y * (1 + partialX P₁ y t)) * partialXX u2 x t =
      firstOrderForcing P α β m P₁ P₂ P₃ P₄ u1 x t +
        cellMean (fun y ↦ β y * (P₂ y t + partialX P₅ y t)) * partialXX (partialXX u0) x t +
        secondOrderForcing (coeffA P α β m P₂ P₃ P₆) (coeffB P α m P₃) (coeffC P α β m P₂ P₄ P₇)
          (coeffD P α m P₃ P₄) (coeffE P α β m P₂ P₈) (coeffF P α m P₃ P₄)
          (coeffG P α m P₄) u0 x t) :
    deriv (fun τ ↦ effectiveAlpha0 α m τ * partialT u2 x τ) t -
      effectiveBeta0 β c t * partialXX u2 x t =
      secondOrderForcing (coeffA P α β m P₂ P₃ P₆) (coeffB P α m P₃) (coeffC P α β m P₂ P₄ P₇)
        (coeffD P α m P₃ P₄) (coeffE P α β m P₂ P₈) (coeffF P α m P₃ P₄)
        (coeffG P α m P₄) u0 x t := by
  have hβ₀ : cellMean (fun y ↦ β y * (1 + partialX P₁ y t)) = effectiveBeta0 β c t := by
    rw [effectiveBeta0_def]
    simpa only [partialX_apply] using (hp₁.characterization hβ hm₀ hβ_b hc).2.2.2.2
  have hp₂_b := (solvesCellP2_iff _ _ _ _ _).mp hp₂
  have h5 : cellMean (fun y ↦ β y * (P₂ y t + partialX P₅ y t)) = 0 := by
    simpa only [partialX_apply] using
      (hp₅.add_deriv_eq_zero hβ hp₂_b.reg.toPiecewiseCont hp₂_b.mean_zero hm₀ hβ_b hc).2.2
  rw [← hβ₀, havg, firstOrderForcing_eq_willis hp₁ hp₂ hp₃ hp₄ hα hβ hm₀ hβ_b hc, hW, hW', h5]; ring

/-- **Remark 2 (`\label{FU0_perf_contact}`, line 613)**: For time-independent perfect contact,
$\mathfrak{C} = \mathfrak{D} = \mathfrak{E} = \mathfrak{F} = \mathfrak{G} = 0$ and
$\mathcal{F}(u) = \mathfrak{A}\partial_{xxtt}^4 u + \mathfrak{B}\partial_{tttt}^4 u$. -/
theorem perfect_contact_secondOrderForcing {α β : ℝ → ℝ} {P₂ P₃ P₆ u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hdtP₂ : ∀ y, partialT P₂ y t = 0) (hdttP₂ : ∀ y, partialTT P₂ y t = 0)
    (hdtP₃ : ∀ y, partialT P₃ y t = 0) (hdttP₃ : ∀ y, partialTT P₃ y t = 0) :
    let m0 : Fin N → ℝ → ℝ := fun _ _ ↦ 0; let z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    coeffC P α β m0 P₂ z z t = 0 ∧ coeffD P α m0 P₃ z t = 0 ∧ coeffE P α β m0 P₂ z t = 0 ∧
    coeffF P α m0 P₃ z t = 0 ∧ coeffG P α m0 z t = 0 ∧
    secondOrderForcing (coeffA P α β m0 P₂ P₃ P₆) (coeffB P α m0 P₃) (coeffC P α β m0 P₂ z z)
      (coeffD P α m0 P₃ z) (coeffE P α β m0 P₂ z) (coeffF P α m0 P₃ z) (coeffG P α m0 z) u x t =
      cellMean (fun y ↦ β y * (P₃ y t + partialX P₆ y t) - α y * P₂ y t) * partialXXTT u x t -
        cellMean (fun y ↦ α y * P₃ y t) * partialTTTT u x t := by
  intro m0 z
  have hC : coeffC P α β m0 P₂ z z t = 0 := by
    rw [coeffC_def]; simp only [z, m0, hdtP₂, partialX_apply, deriv_const]; simp
  have hD : coeffD P α m0 P₃ z t = 0 := by rw [coeffD_def]; simp only [z, m0, hdtP₃]; simp
  have hE : coeffE P α β m0 P₂ z t = 0 := by
    rw [coeffE_def]; simp only [z, m0, hdttP₂, partialX_apply, deriv_const]; simp
  have hF : coeffF P α m0 P₃ z t = 0 := by
    rw [coeffF_def]; simp only [z, m0, hdttP₃, partialT_apply, deriv_const]; simp
  have hG : coeffG P α m0 z t = 0 := by rw [coeffG_def]; simp [z, m0]
  refine ⟨hC, hD, hE, hF, hG, ?_⟩; rw [secondOrderForcing_def, hC, hD, hE, hF, hG, coeffA_def,
    coeffB_def]; simp only [m0, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, cellMean_neg]
  ring

private theorem perfect_contact_ibp_P3 {α β p₃ q : ℝ → ℝ}
    (hp₃ : SolvesCellP3 P α β (fun _ ↦ 0) (fun _ ↦ 0) p₃) (hα : PiecewiseCont P α)
    (hq : PiecewiseC1 P q) (hq_mean : cellMean q = 0) (hq_jump : ∀ ℓ, jump q (P.pos ℓ) = 0) :
    cellMean (fun y ↦ α y * q y) = -cellMean (fun y ↦ β y * deriv p₃ y * deriv q y) := by
  rw [solvesCellP3_iff] at hp₃; have hibp := cellMean_deriv_mul_expanded hp₃.flux_reg hq
  rw [Finset.sum_eq_zero (fun ℓ _ ↦ by rw [hp₃.jump_flux ℓ, hq_jump ℓ]; ring), sub_zero,
      cellMean_congr_subintervals (hp₃.flux_reg.deriv_piecewiseCont.mul hq.toPiecewiseCont)
        ((hα.mul hq.toPiecewiseCont).sub (hq.toPiecewiseCont.const_mul (cellMean α)))
        (fun ℓ y hy ↦ by
          have hode := hp₃.ode ℓ y hy; simp only [Finset.sum_const_zero, add_zero] at hode
          rw [show deriv (fun z ↦ β z * (0 + deriv p₃ z)) y = α y - cellMean α by linarith]; ring),
      cellMean_sub (hα.mul hq.toPiecewiseCont) (hq.toPiecewiseCont.const_mul (cellMean α)),
      cellMean_const_mul, hq_mean, mul_zero, sub_zero] at hibp
  simpa only [zero_add] using hibp

/-- **Remark 2 ($\mathfrak{A}$, line 618)**: Under perfect contact ($c_\ell = m_\ell = 0$),
$\langle \beta (P_3 + \partial_y P_6) - \alpha P_2 \rangle
  = \langle \alpha P_1^2 - 2 \alpha P_2 \rangle$. -/
theorem perfect_contact_coeffA_eq {α β p₁ p₂ p₃ p₆ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P β (fun _ ↦ 0) p₁) (hp₂ : SolvesCellP2 P β (fun _ ↦ 0) p₁ p₂)
    (hp₃ : SolvesCellP3 P α β (fun _ ↦ 0) (fun _ ↦ 0) p₃)
    (hp₆ : SolvesCellP6 P α β (fun _ ↦ 0) (fun _ ↦ 0) p₁ p₃ p₆) (hα : PiecewiseCont P α)
    (hβ : PiecewiseCont P β) {m₀ : ℝ} (hm₀ : 0 < m₀) (hβ_b : ∀ y, m₀ ≤ β y) :
    cellMean (fun y ↦ β y * (p₃ y + deriv p₆ y) - α y * p₂ y) =
      cellMean (fun y ↦ α y * p₁ y ^ 2 - 2 * α y * p₂ y) := by
  have hc1 := hp₁.characterization hβ hm₀ hβ_b (fun _ ↦ le_rfl)
  set β₀ : ℝ := (cellMean (fun y ↦ (β y)⁻¹) + ∑ _ : Fin N, (0 : ℝ))⁻¹
  have hp₁_b := (solvesCellP1_iff _ _ _ _).mp hp₁; have hp₂_b := (solvesCellP2_iff _ _ _ _ _).mp hp₂
  have hp₃_b := (solvesCellP3_iff _ _ _ _ _ _).mp hp₃
  have hp₆_b := (solvesCellP6_iff _ _ _ _ _ _ _ _).mp hp₆
  have hp₂_p := hp₂.add_deriv_eq_zero hβ hp₁_b.reg.toPiecewiseCont hp₁_b.mean_zero
    hm₀ hβ_b (fun _ ↦ le_rfl)
  have hfl3 := pc_flux0 hp₃_b; have hsq := pc_mul_sq hα hp₁_b.reg.toPiecewiseCont
  have hg := green_zero_source hp₁_b hp₆_b (hfl3.sub (hα.mul hp₁_b.reg.toPiecewiseCont))
  simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero, sub_zero] at hg
  have hL : -cellMean (fun y ↦ (β y * deriv p₃ y - α y * p₁ y) * p₁ y) =
      cellMean (fun y ↦ α y * p₁ y ^ 2) - cellMean (fun y ↦ β y * deriv p₃ y * p₁ y) := by
    rw [show (fun y ↦ (β y * deriv p₃ y - α y * p₁ y) * p₁ y) =
      fun y ↦ β y * deriv p₃ y * p₁ y - α y * p₁ y ^ 2 from funext fun _ ↦ by ring,
      cellMean_sub (hfl3.mul hp₁_b.reg.toPiecewiseCont) hsq]; ring
  have hR : cellMean (fun y ↦ β y * (1 * deriv p₆ y - p₃ y * deriv p₁ y)) =
      cellMean (fun y ↦ β y * (p₃ y + deriv p₆ y)) := by
    rw [show (fun y ↦ β y * (1 * deriv p₆ y - p₃ y * deriv p₁ y)) =
      fun y ↦ β y * (p₃ y + deriv p₆ y) - β y * (1 + deriv p₁ y) * p₃ y from funext fun _ ↦ by ring,
      cellMean_sub hp₆_b.flux_reg.toPiecewiseCont
        (hp₁_b.flux_reg.toPiecewiseCont.mul hp₃_b.reg.toPiecewiseCont),
      cellMean_congr_subintervals (hp₁_b.flux_reg.toPiecewiseCont.mul hp₃_b.reg.toPiecewiseCont)
        (hp₃_b.reg.toPiecewiseCont.const_mul β₀) (fun ℓ y hy ↦ by rw [hc1.2.1 ℓ y hy]),
      cellMean_const_mul, hp₃_b.mean_zero, mul_zero, sub_zero]
  have hibp := perfect_contact_ibp_P3 hp₃ hα hp₂_b.reg hp₂_b.mean_zero hp₂_p.2.1
  have hd2 : cellMean (fun y ↦ β y * deriv p₃ y * deriv p₂ y) =
      -cellMean (fun y ↦ β y * deriv p₃ y * p₁ y) := by
    rw [← cellMean_neg]; exact cellMean_congr_subintervals (hfl3.mul hp₂_b.reg.deriv_piecewiseCont)
      (hfl3.mul hp₁_b.reg.toPiecewiseCont).neg
      fun ℓ y hy ↦ by rw [show deriv p₂ y = -p₁ y by linarith [hp₂_p.1 ℓ y hy]]; ring
  have h2p : PiecewiseCont P (fun y ↦ 2 * α y * p₂ y) := by
    simpa only [mul_assoc] using (hα.mul hp₂_b.reg.toPiecewiseCont).const_mul 2
  rw [cellMean_sub hp₆_b.flux_reg.toPiecewiseCont (hα.mul hp₂_b.reg.toPiecewiseCont),
    cellMean_sub hsq h2p, show cellMean (fun y ↦ 2 * α y * p₂ y) =
      2 * cellMean (fun y ↦ α y * p₂ y) by
      simpa only [mul_assoc] using cellMean_const_mul 2 (fun y ↦ α y * p₂ y)]; linarith

/-- **Repaired Remark 2 ($\mathfrak{B}$, line 618)**: Under perfect contact ($c_\ell = m_\ell = 0$),
$-\langle \alpha P_3 \rangle = \langle \beta (\partial_y P_3)^2 \rangle$. -/
theorem perfect_contact_coeffB_eq {α β p₃ : ℝ → ℝ}
    (hp₃ : SolvesCellP3 P α β (fun _ ↦ 0) (fun _ ↦ 0) p₃) (hα : PiecewiseCont P α) :
    cellMean (fun y ↦ -(α y * p₃ y)) = cellMean (fun y ↦ β y * (deriv p₃ y) ^ 2) := by
  have hp₃_b := (solvesCellP3_iff _ _ _ _ _ _).mp hp₃
  have hibp := perfect_contact_ibp_P3 hp₃ hα hp₃_b.reg hp₃_b.mean_zero
    fun ℓ ↦ by simpa only [zero_mul, add_zero] using hp₃_b.jump_val ℓ
  rw [show (fun y ↦ β y * deriv p₃ y * deriv p₃ y) = fun y ↦ β y * (deriv p₃ y) ^ 2 from
    funext fun _ ↦ by ring] at hibp; rw [cellMean_neg]; linarith

/-- **Remark 2 constant-$\alpha$ corollary (line 620)**: For $\alpha \equiv \alpha_c$, $P_3 = 0$ on
subintervals, $\mathfrak{B} = 0$, and $\mathfrak{A} = \alpha_c \langle P_1^2 \rangle$. -/
theorem perfect_contact_const_alpha {α_c : ℝ} {β p₁ p₂ p₃ p₆ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P β (fun _ ↦ 0) p₁) (hp₂ : SolvesCellP2 P β (fun _ ↦ 0) p₁ p₂)
    (hp₃ : SolvesCellP3 P (fun _ ↦ α_c) β (fun _ ↦ 0) (fun _ ↦ 0) p₃)
    (hp₆ : SolvesCellP6 P (fun _ ↦ α_c) β (fun _ ↦ 0) (fun _ ↦ 0) p₁ p₃ p₆)
    (hβ : PiecewiseCont P β) {m₀ : ℝ} (hm₀ : 0 < m₀) (hβ_b : ∀ y, m₀ ≤ β y) :
    (∀ ℓ, ∀ y ∈ P.subinterval ℓ, p₃ y = 0) ∧ cellMean (fun y ↦ -(α_c * p₃ y)) = 0 ∧
    cellMean (fun y ↦ β y * (p₃ y + deriv p₆ y) - α_c * p₂ y) = α_c * cellMean (fun y ↦ p₁ y ^ 2) :=
  by
  have hp₃_z : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) p₃ :=
    by simpa only [cellMean_const, Finset.sum_const_zero, add_zero, sub_self] using
      (solvesCellP3_iff _ _ _ _ _ _).mp hp₃
  have hA := perfect_contact_coeffA_eq hp₁ hp₂ hp₃ hp₆ (piecewiseCont_const P α_c) hβ hm₀ hβ_b
  have hp₁_b := (solvesCellP1_iff _ _ _ _).mp hp₁; have hp₂_b := (solvesCellP2_iff _ _ _ _ _).mp hp₂
  rw [cellMean_sub (pc_mul_sq (piecewiseCont_const P α_c) hp₁_b.reg.toPiecewiseCont)
    (hp₂_b.reg.toPiecewiseCont.const_mul _), cellMean_const_mul, cellMean_const_mul,
    hp₂_b.mean_zero, mul_zero, sub_zero] at hA
  exact ⟨(bvp_zero_eq_zero hp₃_z hβ hm₀ hβ_b (fun _ ↦ le_rfl)).1,
    by rw [cellMean_neg, cellMean_const_mul, hp₃_z.mean_zero, mul_zero, neg_zero], hA⟩

/-- **Repaired Remark 2 constant-$\beta$ corollary (line 620)**: For $\beta \equiv \beta_c > 0$,
$P_1 = P_2 = 0$ on subintervals, $\mathfrak{A} = 0$, and
$\mathfrak{B} = \beta_c \langle (\partial_y P_3)^2 \rangle$. -/
theorem perfect_contact_const_beta {β_c : ℝ} {α p₁ p₂ p₃ p₆ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P (fun _ ↦ β_c) (fun _ ↦ 0) p₁)
    (hp₂ : SolvesCellP2 P (fun _ ↦ β_c) (fun _ ↦ 0) p₁ p₂)
    (hp₃ : SolvesCellP3 P α (fun _ ↦ β_c) (fun _ ↦ 0) (fun _ ↦ 0) p₃)
    (hp₆ : SolvesCellP6 P α (fun _ ↦ β_c) (fun _ ↦ 0) (fun _ ↦ 0) p₁ p₃ p₆)
    (hα : PiecewiseCont P α) (hβ_c : 0 < β_c) :
    (∀ ℓ, ∀ y ∈ P.subinterval ℓ, p₁ y = 0) ∧ (∀ ℓ, ∀ y ∈ P.subinterval ℓ, p₂ y = 0) ∧
    cellMean (fun y ↦ β_c * (p₃ y + deriv p₆ y) - α y * p₂ y) = 0 ∧
    cellMean (fun y ↦ -(α y * p₃ y)) = β_c * cellMean (fun y ↦ (deriv p₃ y) ^ 2) := by
  have hβ_pc := piecewiseCont_const P β_c
  have hfl : (fun y ↦ β_c * (1 + deriv (fun _ : ℝ ↦ (0 : ℝ)) y)) = fun _ ↦ β_c := by funext; simp
  have hp₁_b := (solvesCellP1_iff _ _ _ _).mp hp₁; have hp₂_b := (solvesCellP2_iff _ _ _ _ _).mp hp₂
  have hp₁_sub := hp₁_b.unique_on_subintervals
    ⟨piecewiseC1_const P 0, by rw [hfl]; exact piecewiseC1_const P β_c,
      fun _ _ _ ↦ by rw [hfl]; simp, fun _ ↦ by rw [hfl]; simp, fun _ ↦ by rw [hfl]; simp,
      cellMean_const 0⟩ hβ_pc hβ_c (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hp₂_p := hp₂.add_deriv_eq_zero hβ_pc hp₁_b.reg.toPiecewiseCont hp₁_b.mean_zero
    hβ_c (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  rcases hp₂_b.reg.eq_const_of_deriv_zero_jump_zero
    (fun ℓ y hy ↦ by linarith [hp₂_p.1 ℓ y hy, hp₁_sub ℓ y hy]) hp₂_p.2.1 with ⟨C, hC_sub, _, _, _⟩
  have hC0 : C = 0 := by linarith [hp₂_b.mean_zero]
  subst hC0
  have hA := perfect_contact_coeffA_eq hp₁ hp₂ hp₃ hp₆ hα hβ_pc hβ_c (fun _ ↦ le_rfl)
  rw [cellMean_congr_subintervals ((pc_mul_sq hα hp₁_b.reg.toPiecewiseCont).sub
      (by simpa only [mul_assoc] using (hα.mul hp₂_b.reg.toPiecewiseCont).const_mul 2))
      (piecewiseCont_const P 0) (fun ℓ y hy ↦ by rw [hp₁_sub ℓ y hy, hC_sub ℓ y hy]; ring),
      cellMean_const] at hA
  exact ⟨hp₁_sub, hC_sub, hA, by rw [← cellMean_const_mul]; exact perfect_contact_coeffB_eq hp₃ hα⟩

/-- Spatial reflection $\tilde{u}(x, t) = u(-x, t)$ of a space-time field. -/
def reflectX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := u (-x) t

@[simp] theorem reflectX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) : reflectX u x t = u (-x) t := by rfl

private theorem partial_reflectX (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX (reflectX u) x t = partialXX u (-x) t ∧
    partialXXT (reflectX u) x t = partialXXT u (-x) t := by
  have h := partial_scale u 1 (-1) 1 x t
  rw [show (fun X T ↦ (1 : ℝ) * u ((-1 : ℝ) * X) ((1 : ℝ) * T)) = reflectX u from
    funext₂ fun X T ↦ by simp [reflectX_apply]] at h
  exact ⟨by simpa using h.1, by simpa using h.2.2⟩

/-- **Proposition 1 (`\label{PropRecipro}`, Reciprocity)**: Because `\label{WaveTotal2}` and
`\label{FU0}` contain only even-order spatial derivatives, $\tilde{u}(x, t) = u(-x, t)$ solves
the same second-order effective equation with reflected forcing $\tilde{f}(x, t) = f(-x, t)$. -/
theorem second_order_reciprocity {α₀ β₀ A B C D E F G : ℝ → ℝ} {η : ℝ} {u f : ℝ → ℝ → ℝ}
    (hsol : ∀ x t, deriv (fun τ ↦ α₀ τ * partialT u x τ) t - β₀ t * partialXX u x t =
      f x t + η ^ 2 * secondOrderForcing A B C D E F G u x t) (x t : ℝ) :
    deriv (fun τ ↦ α₀ τ * partialT (reflectX u) x τ) t - β₀ t * partialXX (reflectX u) x t =
      reflectX f x t + η ^ 2 * secondOrderForcing A B C D E F G (reflectX u) x t := by
  have hXXTT : partialXXTT (reflectX u) x t = partialXXTT u (-x) t := by
    simp only [partialXXTT_apply, partialTT_apply, partialT_apply]
    rw [show (fun τ ↦ partialXX (reflectX u) x τ) = fun τ ↦ partialXX u (-x) τ from
      funext fun τ ↦ (partial_reflectX u x τ).1]
  have hF : secondOrderForcing A B C D E F G (reflectX u) x t =
      secondOrderForcing A B C D E F G u (-x) t := by
    rw [secondOrderForcing_def, secondOrderForcing_def, hXXTT, (partial_reflectX u x t).2,
      (partial_reflectX u x t).1]
    simp only [partialTTTT_apply, partialTTT_apply, partialTT_apply, partialT_apply, reflectX_apply]
  rw [(partial_reflectX u x t).1, reflectX_apply, hF]
  simpa only [partialT_apply, reflectX_apply] using hsol (-x) t

/-! ### Section 4.c.1: Limit case $\alpha = \beta = 1$, $m_\ell = 0$, and dimensional rescaling -/

/-- In the limit case $\alpha \equiv 1$ and $m_\ell \equiv 0$, $\alpha_0(t) = 1$. -/
theorem limit_case_effectiveAlpha0 (t : ℝ) :
    effectiveAlpha0 (fun _ ↦ 1) (fun _ : Fin N ↦ fun _ ↦ 0) t = 1 := by
  rw [effectiveAlpha0_def, cellMean_const, Finset.sum_const_zero, add_zero]

/-- In the limit case $\alpha = \beta = 1$ and $m_\ell = 0$, $P_3 = 0$ on subintervals. -/
theorem limit_case_P3_eq_zero {c : Fin N → ℝ} {p₃ : ℝ → ℝ}
    (hp₃ : SolvesCellP3 P (fun _ ↦ 1) (fun _ ↦ 1) c (fun _ ↦ 0) p₃) (hc : ∀ ℓ, 0 ≤ c ℓ) :
    (∀ ℓ, ∀ y ∈ P.subinterval ℓ, p₃ y = 0) ∧ (∀ ℓ, ∀ y ∈ P.subinterval ℓ, deriv p₃ y = 0) ∧
    (∀ ℓ, jump p₃ (P.pos ℓ) = 0 ∧ ifaceMean p₃ (P.pos ℓ) = 0) :=
  bvp_zero_eq_zero (by simpa only [cellMean_const, Finset.sum_const_zero, add_zero, sub_self] using
    (solvesCellP3_iff _ _ _ _ _ _).mp hp₃) (piecewiseCont_const P 1) one_pos (fun _ ↦ le_rfl) hc

/-- In the limit case $\beta = 1$ and $m_\ell' = 0$, $P_4 = 0$ on subintervals. -/
theorem limit_case_P4_eq_zero {c : Fin N → ℝ} {p₄ : ℝ → ℝ}
    (hp₄ : SolvesCellP4 P (fun _ ↦ 1) c (fun _ ↦ 0) p₄) (hc : ∀ ℓ, 0 ≤ c ℓ) :
    (∀ ℓ, ∀ y ∈ P.subinterval ℓ, p₄ y = 0) ∧ (∀ ℓ, ∀ y ∈ P.subinterval ℓ, deriv p₄ y = 0) ∧
    (∀ ℓ, jump p₄ (P.pos ℓ) = 0 ∧ ifaceMean p₄ (P.pos ℓ) = 0) :=
  bvp_zero_eq_zero (by simpa only [Finset.sum_const_zero] using
    (solvesCellP4_iff _ _ _ _ _).mp hp₄) (piecewiseCont_const P 1) one_pos (fun _ ↦ le_rfl) hc

private theorem limit_case_green_P1 {c : Fin N → ℝ} {g p₁ q : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P (fun _ ↦ 1) c p₁)
    (hq : SolvesCellBVP P (fun _ ↦ 1) (fun _ ↦ 0) g c (fun _ ↦ 0) (fun _ ↦ 0) q)
    (hg : PiecewiseCont P g) : cellMean (deriv q) = -cellMean (fun y ↦ g y * p₁ y) := by
  have hg' := green_zero_source ((solvesCellP1_iff _ _ _ _).mp hp₁) hq hg
  simp only [zero_mul, mul_zero, one_mul, sub_zero, add_zero, Finset.sum_const_zero] at hg'
  exact hg'.symm

/-- **Section 4.c.1 (line 653)**: $\langle \partial_y P_6 \rangle = \langle P_1^2 \rangle$. -/
theorem limit_case_cellMean_deriv_P6 {c : Fin N → ℝ} {p₁ p₆ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P (fun _ ↦ 1) c p₁)
    (hp₆ : SolvesCellP6 P (fun _ ↦ 1) (fun _ ↦ 1) c (fun _ ↦ 0) p₁ (fun _ ↦ 0) p₆) :
    cellMean (deriv p₆) = cellMean (fun y ↦ p₁ y ^ 2) := by
  have hq := (solvesCellP6_iff _ _ _ _ _ _ _ _).mp hp₆; simp only [zero_mul] at hq
  rw [limit_case_green_P1 hp₁ hq (by simpa only [deriv_const, mul_zero, zero_sub, one_mul] using
    ((solvesCellP1_iff _ _ _ _).mp hp₁).reg.toPiecewiseCont.neg), ← cellMean_neg]
  congr 1; funext; simp [sq]

/-- **Eq. (line 657)**: $\langle \partial_y P_7 \rangle = 2 \langle P_1 \partial_t P_1 \rangle$. -/
theorem limit_case_cellMean_deriv_P7 {c : Fin N → ℝ} {p₁ dtP₁ p₇ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P (fun _ ↦ 1) c p₁) (hdt : PiecewiseCont P dtP₁)
    (hp₇ : SolvesCellP7 P (fun _ ↦ 1) (fun _ ↦ 1) c (fun _ ↦ 0) (fun _ ↦ 0) p₁ dtP₁ (fun _ ↦ 0) p₇)
    : cellMean (deriv p₇) = 2 * cellMean (fun y ↦ p₁ y * dtP₁ y) := by
  have hq := (solvesCellP7_iff _ _ _ _ _ _ _ _ _ _).mp hp₇
  simp only [zero_mul, mul_zero, add_zero] at hq
  rw [limit_case_green_P1 hp₁ hq (by
      simpa only [deriv_const, mul_zero, zero_sub, mul_one, neg_mul] using hdt.const_mul (-2)),
    ← cellMean_neg, ← cellMean_const_mul]; congr 1; funext; simp only [deriv_const]; ring

/-- **Eq. (line 662)**: $\langle \partial_y P_8 \rangle = \langle P_1 \partial_{tt}^2 P_1 \rangle$.
-/
theorem limit_case_cellMean_deriv_P8 {c : Fin N → ℝ} {p₁ dtP₁ dttP₁ p₈ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P (fun _ ↦ 1) c p₁) (hdtt : PiecewiseCont P dttP₁)
    (hp₈ : SolvesCellP8 P (fun _ ↦ 1) (fun _ ↦ 1) c (fun _ ↦ 0) (fun _ ↦ 0) dtP₁ dttP₁ p₈) :
    cellMean (deriv p₈) = cellMean (fun y ↦ p₁ y * dttP₁ y) := by
  have hq := (solvesCellP8_iff _ _ _ _ _ _ _ _ _).mp hp₈; simp only [zero_mul, add_zero] at hq
  rw [limit_case_green_P1 hp₁ hq (by simpa only [one_mul] using hdtt.neg), ← cellMean_neg]
  congr 1; funext; ring

/-- **Section 4.c.1 (line 657, second equality)**: Under dominated $C^1$-in-$t$ regularity of $P_1$,
$\partial_t \mathfrak{b}_2(t) = 2 \langle P_1 \partial_t P_1 \rangle$. -/
theorem deriv_limitParamB2 {P₁ : ℝ → ℝ → ℝ} {t : ℝ} {s : Set ℝ} {B : ℝ}
    (hs : s ∈ 𝓝 t) (hP₁_pc : ∀ τ ∈ s, PiecewiseCont P (P₁ · τ))
    (hdtP₁ : PiecewiseCont P (fun y ↦ partialT P₁ y t))
    (hdiff : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ∈ s, DifferentiableAt ℝ (P₁ y) τ)
    (hbound : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ∈ s, |2 * P₁ y τ * partialT P₁ y τ| ≤ B) :
    deriv (limitParamB2 P₁) t = 2 * cellMean (fun y ↦ P₁ y t * partialT P₁ y t) := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hsq : ∀ τ ∈ s, IntervalIntegrable (fun y ↦ P₁ y τ ^ 2) volume 0 1 := fun τ hτ ↦ by
    simpa only [sq] using ((hP₁_pc τ hτ).mul (hP₁_pc τ hτ)).intervalIntegrable
  have hF'_m : AEStronglyMeasurable (fun y ↦ 2 * P₁ y t * partialT P₁ y t)
      (volume.restrict (Set.uIoc 0 1)) := by
    have hi := (((hP₁_pc t ht).mul hdtP₁).const_mul 2).intervalIntegrable
    simpa only [mul_assoc] using (intervalIntegrable_iff.mp hi).aestronglyMeasurable
  have hhd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ y ↦ P₁ y τ ^ 2) (F' := fun τ y ↦ 2 * P₁ y τ * partialT P₁ y τ) (bound := fun _ ↦ B)
    hs (Filter.Eventually.mono hs fun τ hτ ↦ (intervalIntegrable_iff.mp (hsq τ hτ)).1) (hsq t ht)
    hF'_m (ae_of_all _ fun y hy τ hτ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hy; simpa only [Real.norm_eq_abs] using hbound y hy τ hτ)
    intervalIntegrable_const (ae_of_all _ fun y hy τ hτ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hy; have hd := (hdiff y hy τ hτ).hasDerivAt
      rw [show (fun x ↦ P₁ y x ^ 2) = P₁ y * P₁ y from funext fun _ ↦ sq _]
      exact (hd.mul hd).congr_deriv (by rw [partialT_apply]; ring))).2
  rw [show limitParamB2 P₁ = fun τ ↦ ∫ y in (0 : ℝ)..1, P₁ y τ ^ 2 from
      funext fun τ ↦ by rw [limitParamB2_def, cellMean_def],
    hhd.deriv, cellMean_def, ← intervalIntegral.integral_const_mul]; congr 1; funext; ring

/-- **Section 4.c.1 (`\label{Simpl_F}`, lines 649–672)**: In the limit case $\alpha = \beta = 1$,
$m_\ell = 0$, $P_3 = P_4 = 0$, $\mathcal{F}(u) = \mathfrak{b}_2(t)\,\partial_{xxtt}^4 u
  + \mathfrak{b}_2'(t)\,\partial_{xxt}^3 u + \mathfrak{b}_1(t)\,\partial_{xx}^2 u$. -/
theorem limit_case_secondOrderForcing {c : Fin N → ℝ} {P₁ P₂ P₆ P₇ P₈ u : ℝ → ℝ → ℝ} {x t : ℝ}
    {s : Set ℝ} {B : ℝ} (hp₁ : SolvesCellP1 P (fun _ ↦ 1) c (P₁ · t))
    (hp₂ : SolvesCellP2 P (fun _ ↦ 1) c (P₁ · t) (P₂ · t))
    (hp₆ : SolvesCellP6 P (fun _ ↦ 1) (fun _ ↦ 1) c (fun _ ↦ 0) (P₁ · t) (fun _ ↦ 0) (P₆ · t))
    (hp₇ : SolvesCellP7 P (fun _ ↦ 1) (fun _ ↦ 1) c (fun _ ↦ 0) (fun _ ↦ 0)
      (P₁ · t) (partialT P₁ · t) (fun _ ↦ 0) (P₇ · t))
    (hp₈ : SolvesCellP8 P (fun _ ↦ 1) (fun _ ↦ 1) c (fun _ ↦ 0) (fun _ ↦ 0)
      (partialT P₁ · t) (partialTT P₁ · t) (P₈ · t))
    (hs : s ∈ 𝓝 t) (hP₁_pc : ∀ τ ∈ s, PiecewiseCont P (P₁ · τ))
    (hdtP₁ : PiecewiseCont P (partialT P₁ · t)) (hdttP₁ : PiecewiseCont P (partialTT P₁ · t))
    (hdtP₂ : PiecewiseCont P (partialT P₂ · t)) (hdttP₂ : PiecewiseCont P (partialTT P₂ · t))
    (hdtP₂_m : cellMean (partialT P₂ · t) = 0) (hdttP₂_m : cellMean (partialTT P₂ · t) = 0)
    (hdiff : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ∈ s, DifferentiableAt ℝ (P₁ y) τ)
    (hbound : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ∈ s, |2 * P₁ y τ * partialT P₁ y τ| ≤ B) :
    let o := fun _ : ℝ ↦ (1 : ℝ); let m0 := fun _ : Fin N ↦ fun _ : ℝ ↦ (0 : ℝ)
    let z := fun _ _ : ℝ ↦ (0 : ℝ)
    secondOrderForcing (coeffA P o o m0 P₂ z P₆) (coeffB P o m0 z) (coeffC P o o m0 P₂ z P₇)
      (coeffD P o m0 z z) (coeffE P o o m0 P₂ P₈) (coeffF P o m0 z z) (coeffG P o m0 z) u x t =
      limitParamB2 P₁ t * partialXXTT u x t + deriv (limitParamB2 P₁) t * partialXXT u x t +
        limitParamB1 P₁ t * partialXX u x t := by
  intro o m0 z; have hp₂_b := (solvesCellP2_iff _ _ _ _ _).mp hp₂
  rw [secondOrderForcing_def, coeffA_def, coeffB_def, coeffC_def, coeffD_def, coeffE_def,
    coeffF_def, coeffG_def, deriv_limitParamB2 hs hP₁_pc hdtP₁ hdiff hbound,
    limitParamB2_def, limitParamB1_def]
  simp only [o, m0, z, zero_add, one_mul, zero_mul, mul_one, partialX_apply, deriv_const, neg_zero,
    add_zero, cellMean_const, Finset.sum_const_zero, sub_zero]
  rw [cellMean_sub ((solvesCellP6_iff _ _ _ _ _ _ _ _).mp hp₆).reg.deriv_piecewiseCont
      hp₂_b.reg.toPiecewiseCont, hp₂_b.mean_zero, sub_zero, limit_case_cellMean_deriv_P6 hp₁ hp₆,
    cellMean_sub ((solvesCellP7_iff _ _ _ _ _ _ _ _ _ _).mp hp₇).reg.deriv_piecewiseCont
      (hdtP₂.const_mul 2), cellMean_const_mul, hdtP₂_m, mul_zero, sub_zero,
    limit_case_cellMean_deriv_P7 hp₁ hdtP₁ hp₇,
    cellMean_add hdttP₂.neg ((solvesCellP8_iff _ _ _ _ _ _ _ _ _).mp hp₈).reg.deriv_piecewiseCont,
    cellMean_neg, hdttP₂_m, neg_zero, zero_add, limit_case_cellMean_deriv_P8 hp₁ hdttP₁ hp₈]
  simp only [partialTT_apply, partialT_apply, deriv_const, mul_zero, zero_mul, neg_zero, add_zero,
    sub_zero, cellMean_const]

/-- **Eq. `\label{WaveTotal2_simpl}` (line 666)**: Conservative flux form in the limit case. -/
theorem limit_case_waveTotal2_simpl {β₀ b₁ b₂ : ℝ → ℝ} {η : ℝ} {u f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hb₂ : DifferentiableAt ℝ b₂ t) (hu : DifferentiableAt ℝ (partialXXT u x) t) :
    (partialTT u x t - β₀ t * partialXX u x t = f x t + η ^ 2 *
        (b₂ t * partialXXTT u x t + deriv b₂ t * partialXXT u x t + b₁ t * partialXX u x t)) ↔
    (partialTT u x t - (β₀ t + η ^ 2 * b₁ t) * partialXX u x t -
        η ^ 2 * deriv (fun τ ↦ b₂ τ * partialXXT u x τ) t = f x t) := by
  rw [show deriv (fun τ ↦ b₂ τ * partialXXT u x τ) t =
      deriv b₂ t * partialXXT u x t + b₂ t * partialXXTT u x t by
    rw [deriv_fun_mul hb₂ hu]; simp [partialXXTT_apply, partialTT_apply, partialXXT_def,
      partialT_def]]
  constructor <;> intro h <;> linarith

/-- **Dimensional rescaling (`\label{WaveTotal2_simpl}` $\leftrightarrow$ `\label{eq:dim_order2}`,
line 683)**: Under $x = k^\star X$, $t = k^\star c^\star T$, $c^\star = \sqrt{E/\rho}$,
$\eta = k^\star h$, $U = (k^\star)^{-1} u$, $F = k^\star E f$, $E_0 = E \beta_0$,
$\mathcal{B}_1 = (k^\star c^\star)^2 \mathfrak{b}_1$, $\mathcal{B}_2 = \mathfrak{b}_2$. -/
theorem dim_order2_iff_waveTotal2_simpl {ρ E h kStar : ℝ} (hρ : 0 < ρ) (hE : 0 < E) (hk : 0 < kStar)
    {β₀ b₁ b₂ : ℝ → ℝ} {u f : ℝ → ℝ → ℝ} (X T : ℝ) :
    let cStar := Real.sqrt (E / ρ); let η := kStar * h
    let x := kStar * X; let t := kStar * cStar * T
    let U := fun X' T' ↦ kStar⁻¹ * u (kStar * X') (kStar * cStar * T')
    let F := fun X' T' ↦ kStar * E * f (kStar * X') (kStar * cStar * T')
    let E₀ := fun T' ↦ E * β₀ (kStar * cStar * T'); let B₂ := fun T' ↦ b₂ (kStar * cStar * T')
    let B₁ := fun T' ↦ (kStar * cStar) ^ 2 * b₁ (kStar * cStar * T')
    (ρ * partialTT U X T - (E₀ T + h ^ 2 * ρ * B₁ T) * partialXX U X T -
        h ^ 2 * ρ * deriv (fun τ ↦ B₂ τ * partialXXT U X τ) T = F X T) ↔
    (partialTT u x t - (β₀ t + η ^ 2 * b₁ t) * partialXX u x t -
        η ^ 2 * deriv (fun τ ↦ b₂ τ * partialXXT u x τ) t = f x t) := by
  intro cStar η x t U F E₀ B₂ B₁; have hk_ne : kStar ≠ 0 := ne_of_gt hk
  have hc_sq : ρ * cStar ^ 2 = E := by
    rw [Real.sq_sqrt (div_nonneg hE.le hρ.le)]; field_simp [ne_of_gt hρ]
  have hs := fun τ ↦ partial_scale u kStar⁻¹ kStar (kStar * cStar) X τ
  have hscale : ρ * partialTT U X T - (E₀ T + h ^ 2 * ρ * B₁ T) * partialXX U X T -
      h ^ 2 * ρ * deriv (fun τ ↦ B₂ τ * partialXXT U X τ) T - F X T =
      (kStar * E) * (partialTT u x t - (β₀ t + η ^ 2 * b₁ t) * partialXX u x t -
        η ^ 2 * deriv (fun τ ↦ b₂ τ * partialXXT u x τ) t - f x t) := by
    rw [show partialTT U X T = kStar * cStar ^ 2 * partialTT u x t by
          rw [(hs T).2.1]; field_simp [hk_ne]; rfl,
        show partialXX U X T = kStar * partialXX u x t by rw [(hs T).1]; field_simp [hk_ne]; rfl,
        show deriv (fun τ ↦ B₂ τ * partialXXT U X τ) T =
          kStar ^ 3 * cStar ^ 2 * deriv (fun s ↦ b₂ s * partialXXT u x s) t by
          rw [show (fun τ ↦ B₂ τ * partialXXT U X τ) = fun τ ↦ (kStar ^ 2 * cStar) *
              ((fun s ↦ b₂ s * partialXXT u x s) (kStar * cStar * τ)) from funext fun τ ↦ by
                rw [(hs τ).2.2]; dsimp only [B₂]; field_simp [hk_ne]; rfl,
            deriv_const_mul_field,
            deriv_scale_apply (fun s ↦ b₂ s * partialXXT u x s) (kStar * cStar) T]; ring]
    dsimp only [F, E₀, B₁, η]
    calc _ = kStar * (ρ * cStar ^ 2) * partialTT u x t -
          (kStar * E * β₀ t + kStar * (kStar * h) ^ 2 * (ρ * cStar ^ 2) * b₁ t) * partialXX u x t -
          kStar * (kStar * h) ^ 2 * (ρ * cStar ^ 2) * deriv (fun s ↦ b₂ s * partialXXT u x s) t -
          kStar * E * f x t := by ring
      _ = _ := by rw [hc_sq]; ring
  constructor <;> intro hEq
  · rw [sub_eq_zero.mpr hEq] at hscale
    linarith [(mul_eq_zero.mp hscale.symm).resolve_left (ne_of_gt (mul_pos hk hE))]
  · rw [sub_eq_zero.mpr hEq, mul_zero] at hscale; linarith

/-- **Equivalence of `\label{eq:dim_order2}` (line 683) and `\label{eq:dim_order2Num}` (line 753)**:
Dividing by $\rho > 0$ and expanding $\partial_T(\mathcal{B}_2 \partial_{XXT}^3 U)$. -/
theorem dim_order2_iff_dim_order2Num {ρ h : ℝ} (hρ : 0 < ρ) {E₀ B₁ B₂ : ℝ → ℝ}
    {U F : ℝ → ℝ → ℝ} {X T : ℝ} (hB₂ : DifferentiableAt ℝ B₂ T)
    (hU : DifferentiableAt ℝ (partialXXT U X) T) :
    (ρ * partialTT U X T - (E₀ T + h ^ 2 * ρ * B₁ T) * partialXX U X T -
        h ^ 2 * ρ * deriv (fun τ ↦ B₂ τ * partialXXT U X τ) T = F X T) ↔
    (partialTT U X T - (E₀ T / ρ + h ^ 2 * B₁ T) * partialXX U X T -
        h ^ 2 * B₂ T * partialXXTT U X T - h ^ 2 * deriv B₂ T * partialXXT U X T = F X T / ρ) := by
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  rw [show deriv (fun τ ↦ B₂ τ * partialXXT U X τ) T =
      deriv B₂ T * partialXXT U X T + B₂ T * partialXXTT U X T by
    rw [deriv_fun_mul hB₂ hU]; simp [partialXXTT_apply, partialTT_apply, partialXXT_def,
      partialT_def]]
  constructor <;> intro hEq
  · field_simp [hρ_ne]; linarith
  · have h1 := congrArg (ρ * ·) hEq; field_simp [hρ_ne] at h1; linarith

/-- **Spatial-inversion reciprocity for `\label{eq:dim_order2}` (line 683)**:
If $U$ solves `\label{eq:dim_order2}` with forcing $F$, then $\tilde{U}(X, T) = U(-X, T)$ solves
the same PDE with reflected forcing $\tilde{F}(X, T) = F(-X, T)$. -/
theorem dim_order2_reciprocity {ρ h : ℝ} {E₀ B₁ B₂ : ℝ → ℝ} {U F : ℝ → ℝ → ℝ}
    (hsol : ∀ X T, ρ * partialTT U X T - (E₀ T + h ^ 2 * ρ * B₁ T) * partialXX U X T -
      h ^ 2 * ρ * deriv (fun τ ↦ B₂ τ * partialXXT U X τ) T = F X T) (X T : ℝ) :
    ρ * partialTT (reflectX U) X T - (E₀ T + h ^ 2 * ρ * B₁ T) * partialXX (reflectX U) X T -
      h ^ 2 * ρ * deriv (fun τ ↦ B₂ τ * partialXXT (reflectX U) X τ) T = reflectX F X T := by
  rw [(partial_reflectX U X T).1, reflectX_apply,
    show (fun τ ↦ B₂ τ * partialXXT (reflectX U) X τ) = fun τ ↦ B₂ τ * partialXXT U (-X) τ by
      funext τ; rw [(partial_reflectX U X τ).2]]
  simpa only [partialTT_apply, partialT_apply, reflectX_apply] using hsol (-X) T

end

end Papers.arxiv_2603_27641
