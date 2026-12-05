module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.Constants
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# The Variational Problem for Directional Lamplighter Growth

Solves the two-dimensional entropy maximization problem over the admissible parameter polytope
`Δ_β = {(ℓ, μ) : β ≤ ℓ, 0 ≤ μ ≤ ℓ, μ + 2ℓ - β ≤ 1}`, proves
continuity and compactness, reduces the budget face to the one-dimensional quotient
`ψ_r(u) = h_r(u) / (2 + u)`, establishes uniqueness of the maximizer `(ℓ_β, μ_β)` (`optPoint r β`),
and supplies the positive spectral gap `deltaEps r β ε > 0` outside any `ε`-ball around
`optPoint r β`.

## Main declarations

* `Papers.arxiv_2607_21658.variationalPolytope_nonempty`,
  `Papers.arxiv_2607_21658.isCompact_variationalPolytope`,
  `Papers.arxiv_2607_21658.continuousOn_variationalFunctional`.
* `Papers.arxiv_2607_21658.optPoint_mem_variationalPolytope`,
  `Papers.arxiv_2607_21658.variationalFunctional_optPoint`.
* `Papers.arxiv_2607_21658.psi`, `Papers.arxiv_2607_21658.psiDerivNum`,
  `Papers.arxiv_2607_21658.psiDerivNum_eq_zero_iff`,
  `Papers.arxiv_2607_21658.psi_strictMonoOn`, `Papers.arxiv_2607_21658.psi_strictAntiOn`.
* `Papers.arxiv_2607_21658.variationalMax_eq_spectrum`,
  `Papers.arxiv_2607_21658.variationalFunctional_lt_spectrum_of_ne`.
* `Papers.arxiv_2607_21658.deltaEps`, `Papers.arxiv_2607_21658.deltaEps_pos`,
  `Papers.arxiv_2607_21658.exists_variational_gap`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:variational}`,
`\eqref{eq:partials}`, `\eqref{eq:critical}`, `\eqref{eq:cubic}`, lines 215–276) and the gap
definition `δ_ε(β)` in Section 5 (`\label{thm:rigidity}`, lines 404–405) of `arXiv:2607.21658v1`.

## Formalization Notes

None for the results in this module; all statements hold under standard Lean axioms for every
`r > 0`.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2607_21658

/-! ### 1. Polytope Compactness and Continuity of the Entropy Functional -/

/-- For `β ∈ [0, 1]`, the admissible polytope `Δ_β` is nonempty, witnessed by `((1 + β) / 2, 0)`. -/
theorem variationalPolytope_nonempty {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    (variationalPolytope β).Nonempty := by
  refine ⟨((1 + β) / 2, 0), ?_⟩
  rw [mem_variationalPolytope_iff]
  refine ⟨by linarith [hβ.2], le_rfl, by linarith [hβ.1], by linarith⟩

/-- Every point of `variationalPolytope β` lies in `[0, 1] × [0, 1]`. -/
theorem variationalPolytope_subset_Icc_prod_Icc (β : ℝ) :
    variationalPolytope β ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro p hp
  rw [mem_variationalPolytope_iff] at hp
  have hp1_nonneg : 0 ≤ p.1 := hp.2.1.trans hp.2.2.1
  have hp1_le_one : p.1 ≤ 1 := by linarith
  have hp2_le_one : p.2 ≤ 1 := hp.2.2.1.trans hp1_le_one
  exact ⟨⟨hp1_nonneg, hp1_le_one⟩, ⟨hp.2.1, hp2_le_one⟩⟩

/-- `variationalPolytope β` is closed in `ℝ × ℝ`. -/
theorem isClosed_variationalPolytope (β : ℝ) : IsClosed (variationalPolytope β) := by
  have h1 : IsClosed {p : ℝ × ℝ | β ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
  have h4 : IsClosed {p : ℝ × ℝ | p.2 + 2 * p.1 - β ≤ 1} :=
    isClosed_le ((continuous_snd.add (continuous_const.mul continuous_fst)).sub continuous_const)
      continuous_const
  rw [variationalPolytope_def]
  simpa [Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))

/-- `variationalPolytope β` is compact for every `β : ℝ`. -/
theorem isCompact_variationalPolytope (β : ℝ) : IsCompact (variationalPolytope β) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_variationalPolytope β)
    (variationalPolytope_subset_Icc_prod_Icc β)

/-- Homogeneous `Real.negMulLog` representation of `variationalFunctional r (ℓ, μ)` whenever
`ℓ = 0 → μ = 0`. -/
theorem variationalFunctional_eq_negMulLog {r : ℝ} {p : ℝ × ℝ} (hp : p.1 = 0 → p.2 = 0) :
    variationalFunctional r p =
      Real.negMulLog p.2 + Real.negMulLog (p.1 - p.2) - Real.negMulLog p.1 +
        p.2 * Real.log r := by
  by_cases h0 : p.1 = 0
  · have h2 : p.2 = 0 := hp h0
    simp [variationalFunctional_def, h0, h2]
  · rw [variationalFunctional_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0, lampEntropy_def,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hmul1 : p.1 * (p.2 / p.1) = p.2 := mul_div_cancel₀ _ h0
    have hmul2 : p.1 * (1 - p.2 / p.1) = p.1 - p.2 := by field_simp [h0]
    have hm1 := Real.negMulLog_mul p.1 (p.2 / p.1)
    rw [hmul1] at hm1
    have hm2 := Real.negMulLog_mul p.1 (1 - p.2 / p.1)
    rw [hmul2] at hm2
    have hlog : p.1 * ((p.2 / p.1) * Real.log r) = p.2 * Real.log r := by field_simp [h0]
    linarith [mul_add p.1 (Real.negMulLog (p.2 / p.1) + Real.negMulLog (1 - p.2 / p.1))
      ((p.2 / p.1) * Real.log r), mul_add p.1 (Real.negMulLog (p.2 / p.1))
      (Real.negMulLog (1 - p.2 / p.1))]

/-- `variationalFunctional r` is continuous on the wedge `{p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}`. -/
theorem continuousOn_variationalFunctional (r : ℝ) :
    ContinuousOn (variationalFunctional r) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
  have hcont : Continuous fun p : ℝ × ℝ ↦
      Real.negMulLog p.2 + Real.negMulLog (p.1 - p.2) - Real.negMulLog p.1 +
        p.2 * Real.log r := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ Real.negMulLog p.2 :=
      Real.continuous_negMulLog.comp continuous_snd
    have h2 : Continuous fun p : ℝ × ℝ ↦ Real.negMulLog (p.1 - p.2) :=
      Real.continuous_negMulLog.comp (continuous_fst.sub continuous_snd)
    have h3 : Continuous fun p : ℝ × ℝ ↦ Real.negMulLog p.1 :=
      Real.continuous_negMulLog.comp continuous_fst
    exact ((h1.add h2).sub h3).add (continuous_snd.mul continuous_const)
  refine hcont.continuousOn.congr ?_
  intro p hp
  exact variationalFunctional_eq_negMulLog fun h0 ↦ by linarith [hp.1, hp.2]

/-- For fixed `μ > 0`, the marginal functional `ℓ ↦ variationalFunctional r (ℓ, μ)` is strictly
increasing on `[μ, ∞)` (`\eqref{eq:partials}`). -/
theorem variationalFunctional_strictMono_fst {r μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun ℓ ↦ variationalFunctional r (ℓ, μ)) (Ici μ) := by
  let f : ℝ → ℝ := fun ℓ ↦
    Real.negMulLog μ + Real.negMulLog (ℓ - μ) - Real.negMulLog ℓ + μ * Real.log r
  have hcont : Continuous f := by
    have h1 : Continuous fun ℓ : ℝ ↦ Real.negMulLog (ℓ - μ) :=
      Real.continuous_negMulLog.comp (continuous_id.sub continuous_const)
    exact ((continuous_const.add h1).sub Real.continuous_negMulLog).add continuous_const
  have hf_mono : StrictMonoOn f (Ici μ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici μ) hcont.continuousOn ?_
    intro ℓ hℓ
    rw [interior_Ici] at hℓ
    have hℓ_pos : 0 < ℓ := hμ.trans hℓ
    have hsub_pos : 0 < ℓ - μ := sub_pos.mpr hℓ
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.negMulLog (x - μ))
        (-Real.log (ℓ - μ) - 1) ℓ := by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - μ) 1 ℓ := (hasDerivAt_id ℓ).sub_const μ
      have hcomp := (Real.hasDerivAt_negMulLog hsub_pos.ne').comp ℓ hsub
      rw [mul_one] at hcomp
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        simp [sub_eq_add_neg])
    have hd2 : HasDerivAt Real.negMulLog (-Real.log ℓ - 1) ℓ :=
      Real.hasDerivAt_negMulLog hℓ_pos.ne'
    have hderiv : HasDerivAt f (Real.log ℓ - Real.log (ℓ - μ)) ℓ := by
      have htot := (((hasDerivAt_const ℓ (Real.negMulLog μ)).add hd1).sub hd2).add
        (hasDerivAt_const ℓ (μ * Real.log r))
      convert htot using 1
      ring
    rw [hderiv.deriv]
    exact sub_pos.mpr (Real.log_lt_log hsub_pos (by linarith : ℓ - μ < ℓ))
  refine fun x hx y hy hxy ↦ ?_
  have heq_x : variationalFunctional r (x, μ) = f x :=
    variationalFunctional_eq_negMulLog fun hx0 ↦ by
      exfalso; have : μ ≤ x := hx; linarith
  have heq_y : variationalFunctional r (y, μ) = f y :=
    variationalFunctional_eq_negMulLog fun hy0 ↦ by
      exfalso; have : μ ≤ y := hy; linarith
  change variationalFunctional r (x, μ) < variationalFunctional r (y, μ)
  rw [heq_x, heq_y]
  exact hf_mono hx hy hxy

/-! ### 2. Feasibility and Value of the Candidate Maximizer `optPoint` -/

/-- For `r > 0` and `β ∈ [0, 1]`, the candidate maximizer `optPoint r β` belongs to `Δ_β`. -/
theorem optPoint_mem_variationalPolytope {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (0 : ℝ) 1) :
    optPoint r β ∈ variationalPolytope β := by
  by_cases hle : β ≤ betaStar r
  · rw [optPoint_of_le_betaStar hle, mem_variationalPolytope_iff]
    have hu0 : 0 < uCrit r := uCrit_pos hr
    have hu1 : uCrit r < 1 := uCrit_lt_one hr
    have h2u : 0 < 2 + uCrit r := by linarith
    have h1u : 0 < 1 + uCrit r := by linarith
    have hle' : β * (1 + uCrit r) ≤ 1 := by
      rw [betaStar_def] at hle
      exact (le_div_iff₀ h1u).mp hle
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ h2u]
      linarith
    · exact div_nonneg (mul_nonneg (by linarith [hβ.1]) hu0.le) h2u.le
    · refine div_le_div_of_nonneg_right ?_ h2u.le
      nlinarith [hβ.1]
    · dsimp only
      have heq : (1 + β) * uCrit r / (2 + uCrit r) + 2 * ((1 + β) / (2 + uCrit r)) - β = 1 := by
        have h2u' : 2 + uCrit r ≠ 0 := h2u.ne'
        field_simp [h2u']
        ring
      linarith
  · rw [optPoint_of_betaStar_le hr (not_le.mp hle).le, mem_variationalPolytope_iff]
    have hb_half : 1 / 2 < β := (half_lt_betaStar hr).trans (not_le.mp hle)
    refine ⟨le_rfl, sub_nonneg.mpr hβ.2, by linarith, by linarith⟩

/-- At `optPoint r β`, `variationalFunctional r (optPoint r β) = spectrum r β`. -/
theorem variationalFunctional_optPoint {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (0 : ℝ) 1) :
    variationalFunctional r (optPoint r β) = spectrum r β := by
  by_cases hle : β ≤ betaStar r
  · rw [optPoint_of_le_betaStar hle]
    have h2u : 0 < 2 + uCrit r := by linarith [uCrit_pos hr]
    have hℓ : (1 + β) / (2 + uCrit r) ≠ 0 :=
      (div_pos (by linarith [hβ.1]) h2u).ne'
    have hdiv : ((1 + β) * uCrit r / (2 + uCrit r)) / ((1 + β) / (2 + uCrit r)) = uCrit r := by
      have hb1 : 1 + β ≠ 0 := by linarith [hβ.1]
      field_simp [hb1, h2u.ne']
    rw [variationalFunctional_of_ne_zero hℓ, hdiv, lampEntropy_uCrit hr]
    have hval : (1 + β) / (2 + uCrit r) * ((2 + uCrit r) * Real.log (rho r)) =
        (1 + β) * Real.log (rho r) := by
      field_simp [h2u.ne']
    rw [hval, spectrum_of_abs_le (by rwa [abs_of_nonneg hβ.1])]
    rw [abs_of_nonneg hβ.1]
  · have hlt : betaStar r < β := not_le.mp hle
    have hβ_pos : 0 < β := (betaStar_pos hr).trans hlt
    rw [optPoint_of_betaStar_le hr hlt.le, variationalFunctional_of_ne_zero hβ_pos.ne']
    rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hβ_pos]; exact hlt.le),
      abs_of_pos hβ_pos]

/-! ### 3. One-Dimensional Reduction `ψ(u) = h_r(u) / (2 + u)` -/

/-- The reduced one-dimensional objective `ψ_r(u) = h_r(u) / (2 + u)`. -/
noncomputable def psi (r u : ℝ) : ℝ :=
  lampEntropy r u / (2 + u)

/-- Definitional unfolding of `psi`. -/
theorem psi_def (r u : ℝ) : psi r u = lampEntropy r u / (2 + u) := by rfl

/-- `psi r 0 = 0`. -/
@[simp]
theorem psi_zero (r : ℝ) : psi r 0 = 0 := by
  simp [psi_def]

/-- `psi r (uCrit r) = log (rho r)` for `r > 0`. -/
theorem psi_uCrit {r : ℝ} (hr : 0 < r) : psi r (uCrit r) = Real.log (rho r) := by
  have h2u : 2 + uCrit r ≠ 0 := by linarith [uCrit_pos hr]
  rw [psi_def, lampEntropy_uCrit hr]
  field_simp [h2u]

/-- `psi r` is continuous on `[0, 1]`. -/
theorem continuousOn_psi (r : ℝ) : ContinuousOn (psi r) (Icc 0 1) := by
  refine (continuous_lampEntropy r).continuousOn.div
    (continuous_const.add continuous_id).continuousOn ?_
  intro u hu
  linarith [hu.1]

/-- The numerator `g_r(u) = (2 + u) h_r'(u) - h_r(u)` of `ψ_r'(u)`. -/
noncomputable def psiDerivNum (r u : ℝ) : ℝ :=
  (2 + u) * deriv (lampEntropy r) u - lampEntropy r u

/-- Definitional unfolding of `psiDerivNum`. -/
theorem psiDerivNum_def (r u : ℝ) :
    psiDerivNum r u = (2 + u) * deriv (lampEntropy r) u - lampEntropy r u := by rfl

/-- Derivative of `psi r` on `(0, 1)`: `HasDerivAt (psi r) (psiDerivNum r u / (2 + u)^2) u`. -/
theorem hasDerivAt_psi {r u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (psi r) (psiDerivNum r u / (2 + u) ^ 2) u := by
  have heq : psi r = fun x ↦ lampEntropy r x / (2 + x) := funext (psi_def r)
  rw [heq, psiDerivNum_def]
  have hd_h : HasDerivAt (lampEntropy r) (deriv (lampEntropy r) u) u :=
    (hasDerivAt_lampEntropy hu0.ne' hu1.ne).differentiableAt.hasDerivAt
  have hd_den : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 u := (hasDerivAt_id u).const_add (2 : ℝ)
  have h2u : 2 + u ≠ 0 := by linarith
  convert hd_h.div hd_den h2u using 1
  ring

/-- Derivative of `psiDerivNum r` on `(0, 1)`: `g_r'(u) = -(2 + u) / (u (1 - u)) < 0`. -/
theorem hasDerivAt_psiDerivNum {r u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (psiDerivNum r) (-(2 + u) / (u * (1 - u))) u := by
  have heq : psiDerivNum r = fun x ↦ (2 + x) * deriv (lampEntropy r) x - lampEntropy r x :=
    funext (psiDerivNum_def r)
  rw [heq]
  have hd1 : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 u := (hasDerivAt_id u).const_add (2 : ℝ)
  have hd2 : HasDerivAt (deriv (lampEntropy r)) (-1 / (u * (1 - u))) u :=
    hasDerivAt_deriv_lampEntropy hu0 hu1
  have hd3 : HasDerivAt (lampEntropy r) (deriv (lampEntropy r) u) u :=
    (hasDerivAt_lampEntropy hu0.ne' hu1.ne).differentiableAt.hasDerivAt
  convert (hd1.mul hd2).sub hd3 using 1
  ring

/-- `psiDerivNum r` is strictly decreasing on `(0, 1)`. -/
theorem psiDerivNum_strictAntiOn (r : ℝ) : StrictAntiOn (psiDerivNum r) (Ioo 0 1) := by
  have hcont : ContinuousOn (psiDerivNum r) (Ioo 0 1) :=
    fun u hu ↦ (hasDerivAt_psiDerivNum hu.1 hu.2).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont ?_
  intro u hu
  rw [interior_Ioo] at hu
  rw [(hasDerivAt_psiDerivNum hu.1 hu.2).deriv]
  have hden : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  exact div_neg_of_neg_of_pos (by linarith [hu.1]) hden

/-- `uCrit r` is a zero of `psiDerivNum r` for `r > 0` (`\eqref{eq:critical}`). -/
@[simp]
theorem psiDerivNum_uCrit {r : ℝ} (hr : 0 < r) : psiDerivNum r (uCrit r) = 0 := by
  have hder : deriv (lampEntropy r) (uCrit r) = Real.log (rho r) := by
    rw [(hasDerivAt_lampEntropy_log_div hr (uCrit_pos hr) (uCrit_lt_one hr)).deriv, uCrit_ratio hr]
  rw [psiDerivNum_def, hder, lampEntropy_uCrit hr, sub_self]

/-- `uCrit r` is the unique zero of `psiDerivNum r` on `(0, 1)`. -/
theorem psiDerivNum_eq_zero_iff {r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioo (0 : ℝ) 1) :
    psiDerivNum r u = 0 ↔ u = uCrit r := by
  constructor
  · intro hz
    have huc : uCrit r ∈ Ioo (0 : ℝ) 1 := ⟨uCrit_pos hr, uCrit_lt_one hr⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := psiDerivNum_strictAntiOn r hu huc hlt
      linarith [psiDerivNum_uCrit hr]
    · have := psiDerivNum_strictAntiOn r huc hu hgt
      linarith [psiDerivNum_uCrit hr]
  · rintro rfl
    exact psiDerivNum_uCrit hr

/-- `psi r` is strictly increasing on `[0, uCrit r]` for `r > 0`. -/
theorem psi_strictMonoOn {r : ℝ} (hr : 0 < r) : StrictMonoOn (psi r) (Icc 0 (uCrit r)) := by
  have hsub : Icc 0 (uCrit r) ⊆ Icc 0 1 := Icc_subset_Icc_right (uCrit_lt_one hr).le
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((continuousOn_psi r).mono hsub) ?_
  intro u hu
  rw [interior_Icc] at hu
  have hu1 : u < 1 := hu.2.trans (uCrit_lt_one hr)
  rw [(hasDerivAt_psi hu.1 hu1).deriv]
  have huc : uCrit r ∈ Ioo (0 : ℝ) 1 := ⟨uCrit_pos hr, uCrit_lt_one hr⟩
  have hnum : 0 < psiDerivNum r u := by
    have := psiDerivNum_strictAntiOn r ⟨hu.1, hu1⟩ huc hu.2
    linarith [psiDerivNum_uCrit hr]
  have h2u : 0 < 2 + u := by linarith [hu.1]
  exact div_pos hnum (pow_pos h2u 2)

/-- `psi r` is strictly decreasing on `[uCrit r, 1]` for `r > 0`. -/
theorem psi_strictAntiOn {r : ℝ} (hr : 0 < r) : StrictAntiOn (psi r) (Icc (uCrit r) 1) := by
  have hsub : Icc (uCrit r) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (uCrit_pos hr).le
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((continuousOn_psi r).mono hsub) ?_
  intro u hu
  rw [interior_Icc] at hu
  have hu0 : 0 < u := (uCrit_pos hr).trans hu.1
  rw [(hasDerivAt_psi hu0 hu.2).deriv]
  have huc : uCrit r ∈ Ioo (0 : ℝ) 1 := ⟨uCrit_pos hr, uCrit_lt_one hr⟩
  have hnum : psiDerivNum r u < 0 := by
    have := psiDerivNum_strictAntiOn r huc ⟨hu0, hu.2⟩ hu.1
    linarith [psiDerivNum_uCrit hr]
  have h2u : 0 < 2 + u := by linarith [hu0]
  exact div_neg_of_neg_of_pos hnum (pow_pos h2u 2)

/-- `0 < psi r (uCrit r)` for `r > 0`. -/
theorem psi_uCrit_pos {r : ℝ} (hr : 0 < r) : 0 < psi r (uCrit r) := by
  rw [psi_uCrit hr]
  exact log_rho_pos hr

/-- For `r > 0` and `β ∈ [0, 1)`, `spectrum r β > 0`. -/
theorem spectrum_pos_of_mem_Ico {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ico (0 : ℝ) 1) :
    0 < spectrum r β := by
  by_cases hle : β ≤ betaStar r
  · rw [spectrum_of_abs_le (by rwa [abs_of_nonneg hβ.1]), abs_of_nonneg hβ.1]
    exact mul_pos (by linarith [hβ.1]) (log_rho_pos hr)
  · have hlt : betaStar r < β := not_le.mp hle
    have hβ_pos : 0 < β := (betaStar_pos hr).trans hlt
    rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hβ_pos]; exact hlt.le),
      abs_of_pos hβ_pos]
    let u : ℝ := (1 - β) / β
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hβ.2) hβ_pos
    have hu_lt : u < uCrit r := by
      rw [← one_sub_betaStar_div_betaStar hr]
      have : (1 - β) / β < (1 - betaStar r) / betaStar r := by
        rw [div_lt_div_iff₀ hβ_pos (betaStar_pos hr)]
        linarith
      exact this
    have hpsi_pos : 0 < psi r u := by
      have h0 := psi_strictMonoOn hr ⟨le_rfl, (uCrit_pos hr).le⟩ ⟨hu_pos.le, hu_lt.le⟩ hu_pos
      simpa using h0
    have h2u : 0 < 2 + u := by linarith
    have hlamp : 0 < lampEntropy r u := by
      have := mul_pos hpsi_pos h2u
      rwa [psi_def, div_mul_cancel₀ _ h2u.ne'] at this
    exact mul_pos hβ_pos hlamp

/-! ### 4. Variational Solution and Unique Maximizer -/

private theorem psi_le_psi_uCrit {r u : ℝ} (hr : 0 < r) (hu : u ∈ Icc (0 : ℝ) 1) :
    psi r u ≤ psi r (uCrit r) := by
  rcases le_total u (uCrit r) with hle | hge
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (psi_strictMonoOn hr ⟨hu.1, hle⟩ ⟨(uCrit_pos hr).le, le_rfl⟩ hlt).le
  · rcases eq_or_lt_of_le hge with rfl | hlt
    · exact le_rfl
    · exact (psi_strictAntiOn hr ⟨le_rfl, (uCrit_lt_one hr).le⟩ ⟨hge, hu.2⟩ hlt).le

private theorem psi_lt_psi_uCrit_of_ne {r u : ℝ} (hr : 0 < r) (hu : u ∈ Icc (0 : ℝ) 1)
    (hne : u ≠ uCrit r) : psi r u < psi r (uCrit r) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact psi_strictMonoOn hr ⟨hu.1, hlt.le⟩ ⟨(uCrit_pos hr).le, le_rfl⟩ hlt
  · exact psi_strictAntiOn hr ⟨le_rfl, (uCrit_lt_one hr).le⟩ ⟨hgt.le, hu.2⟩ hgt

/-- Every admissible point `(ℓ, μ) ∈ Δ_β` satisfies `variationalFunctional r (ℓ, μ) ≤ spectrum r β`.
-/
theorem variationalFunctional_le_spectrum {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ variationalPolytope β) :
    variationalFunctional r p ≤ spectrum r β := by
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ_lt
  · rw [mem_variationalPolytope_iff] at hp
    have hp1 : p.1 = 1 := by linarith
    have hp2 : p.2 = 0 := by linarith
    have hpeq : p = (1, 0) := Prod.ext hp1 hp2
    rw [hpeq, variationalFunctional_of_ne_zero one_ne_zero, zero_div, lampEntropy_zero,
      mul_zero, spectrum_one hr]
  · have hspec_pos : 0 < spectrum r β := spectrum_pos_of_mem_Ico hr ⟨hβ.1, hβ_lt⟩
    rw [mem_variationalPolytope_iff] at hp
    rcases eq_or_lt_of_le hp.2.1 with hμ0 | hμ_pos
    · have hval : variationalFunctional r p = 0 := by
        by_cases hℓ0 : p.1 = 0
        · rw [variationalFunctional_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ0 h]
        · rw [variationalFunctional_def, ite_eq_right_iff.mpr fun h ↦ absurd h hℓ0, ← hμ0,
            zero_div, lampEntropy_zero, mul_zero]
      linarith
    · let ℓ' : ℝ := (1 + β - p.2) / 2
      have hℓ'_eq_def : ℓ' = (1 + β - p.2) / 2 := rfl
      have hℓ_le : p.1 ≤ ℓ' := by linarith
      have hℓ'_pos : 0 < ℓ' := hμ_pos.trans_le (hp.2.2.1.trans hℓ_le)
      have hmono : variationalFunctional r p ≤ variationalFunctional r (ℓ', p.2) := by
        rcases eq_or_lt_of_le hℓ_le with heq | hlt
        · rw [show p = (ℓ', p.2) from Prod.ext heq rfl]
        · exact (variationalFunctional_strictMono_fst (r := r) hμ_pos hp.2.2.1
            (hp.2.2.1.trans hℓ_le) hlt).le
      let u' : ℝ := p.2 / ℓ'
      have hu'_pos : 0 < u' := div_pos hμ_pos hℓ'_pos
      have hu'_le_one : u' ≤ 1 := (div_le_one hℓ'_pos).mpr (hp.2.2.1.trans hℓ_le)
      have h2u : 2 + u' ≠ 0 := by linarith
      have hℓ'_eq : ℓ' = (1 + β) / (2 + u') := by
        refine eq_div_of_mul_eq h2u ?_
        have hu'_mul : u' * ℓ' = p.2 := div_mul_cancel₀ _ hℓ'_pos.ne'
        linarith
      have hval' : variationalFunctional r (ℓ', p.2) = (1 + β) * psi r u' := by
        rw [variationalFunctional_of_ne_zero hℓ'_pos.ne', show p.2 / ℓ' = u' from rfl]
        calc
          ℓ' * lampEntropy r u' = ((1 + β) / (2 + u')) * lampEntropy r u' := by rw [hℓ'_eq]
          _ = (1 + β) * psi r u' := by rw [psi_def]; ring
      have hβ_nonneg : 0 ≤ 1 + β := by linarith [hβ.1]
      by_cases hle : β ≤ betaStar r
      · have hpsi_le : psi r u' ≤ psi r (uCrit r) := psi_le_psi_uCrit hr ⟨hu'_pos.le, hu'_le_one⟩
        have hspec_eq : spectrum r β = (1 + β) * psi r (uCrit r) := by
          rw [spectrum_of_abs_le (by rwa [abs_of_nonneg hβ.1]), abs_of_nonneg hβ.1, psi_uCrit hr]
        linarith [mul_le_mul_of_nonneg_left hpsi_le hβ_nonneg]
      · have hlt : betaStar r < β := not_le.mp hle
        have hβ_pos : 0 < β := (betaStar_pos hr).trans hlt
        have hβ_le_ℓ' : β ≤ ℓ' := hp.1.trans hℓ_le
        have hu'_le_max : u' ≤ (1 - β) / β := by
          rw [hℓ'_eq, le_div_iff₀ (by linarith)] at hβ_le_ℓ'
          rw [le_div_iff₀ hβ_pos]
          linarith
        have hmax_lt : (1 - β) / β < uCrit r := by
          rw [← one_sub_betaStar_div_betaStar hr, div_lt_div_iff₀ hβ_pos (betaStar_pos hr)]
          linarith
        have hu'_le_uc : u' ≤ uCrit r := hu'_le_max.trans hmax_lt.le
        have hmax_nonneg : 0 ≤ (1 - β) / β := div_nonneg (sub_nonneg.mpr hβ.2) hβ_pos.le
        have hpsi_le : psi r u' ≤ psi r ((1 - β) / β) := by
          rcases eq_or_lt_of_le hu'_le_max with heq | hult
          · rw [heq]
          · exact (psi_strictMonoOn hr ⟨hu'_pos.le, hu'_le_uc⟩
              ⟨hmax_nonneg, hmax_lt.le⟩ hult).le
        have hspec_eq : spectrum r β = (1 + β) * psi r ((1 - β) / β) := by
          rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hβ_pos]; exact hlt.le),
            abs_of_pos hβ_pos, psi_def]
          have h2 : 2 + (1 - β) / β = (1 + β) / β := by field_simp [hβ_pos.ne']; ring
          rw [h2]
          have hb1 : 1 + β ≠ 0 := by linarith [hβ.1]
          field_simp [hβ_pos.ne', hb1]
        linarith [mul_le_mul_of_nonneg_left hpsi_le hβ_nonneg]

/-- The variational supremum `variationalMax r β` equals `spectrum r β`. -/
theorem variationalMax_eq_spectrum {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (0 : ℝ) 1) :
    variationalMax r β = spectrum r β := by
  rw [variationalMax_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · rcases variationalPolytope_nonempty hβ with ⟨p, hp⟩
      exact ⟨variationalFunctional r p, p, hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact variationalFunctional_le_spectrum hr hβ hp
  · have hbdd : BddAbove (variationalFunctional r '' variationalPolytope β) :=
      ⟨spectrum r β, by rintro _ ⟨p, hp, rfl⟩; exact variationalFunctional_le_spectrum hr hβ hp⟩
    rw [← variationalFunctional_optPoint hr hβ]
    exact le_csSup hbdd ⟨optPoint r β, optPoint_mem_variationalPolytope hr hβ, rfl⟩

/-- Uniqueness of the maximizer: every point `p ∈ Δ_β` distinct from `optPoint r β` satisfies
`variationalFunctional r p < spectrum r β`. -/
theorem variationalFunctional_lt_spectrum_of_ne {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ variationalPolytope β) (hne : p ≠ optPoint r β) :
    variationalFunctional r p < spectrum r β := by
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ_lt
  · exfalso
    rw [mem_variationalPolytope_iff] at hp
    have hopt : optPoint r 1 = (1, 0) := by
      rw [optPoint_of_betaStar_le hr (betaStar_lt_one hr).le]
      norm_num
    have hp1 : p.1 = 1 := by linarith
    have hp2 : p.2 = 0 := by linarith
    exact hne (by rw [hopt]; exact Prod.ext hp1 hp2)
  · have hspec_pos : 0 < spectrum r β := spectrum_pos_of_mem_Ico hr ⟨hβ.1, hβ_lt⟩
    rw [mem_variationalPolytope_iff] at hp
    rcases eq_or_lt_of_le hp.2.1 with hμ0 | hμ_pos
    · have hval : variationalFunctional r p = 0 := by
        by_cases hℓ0 : p.1 = 0
        · rw [variationalFunctional_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ0 h]
        · rw [variationalFunctional_def, ite_eq_right_iff.mpr fun h ↦ absurd h hℓ0, ← hμ0,
            zero_div, lampEntropy_zero, mul_zero]
      linarith
    · let ℓ' : ℝ := (1 + β - p.2) / 2
      have hℓ'_eq_def : ℓ' = (1 + β - p.2) / 2 := rfl
      have hℓ_le : p.1 ≤ ℓ' := by linarith
      have hℓ'_pos : 0 < ℓ' := hμ_pos.trans_le (hp.2.2.1.trans hℓ_le)
      have hp_bud_mem : (ℓ', p.2) ∈ variationalPolytope β := by
        rw [mem_variationalPolytope_iff]
        exact ⟨hp.1.trans hℓ_le, hp.2.1, hp.2.2.1.trans hℓ_le, by linarith⟩
      rcases lt_or_eq_of_le hℓ_le with hℓ_lt | hℓ_eq
      · have hstrict : variationalFunctional r p < variationalFunctional r (ℓ', p.2) :=
          variationalFunctional_strictMono_fst (r := r) hμ_pos hp.2.2.1
            (hp.2.2.1.trans hℓ_le) hℓ_lt
        exact hstrict.trans_le (variationalFunctional_le_spectrum hr hβ hp_bud_mem)
      · have hp_eq : p = (ℓ', p.2) := Prod.ext hℓ_eq rfl
        let u' : ℝ := p.2 / ℓ'
        have hu'_pos : 0 < u' := div_pos hμ_pos hℓ'_pos
        have hu'_le_one : u' ≤ 1 := (div_le_one hℓ'_pos).mpr (hp.2.2.1.trans hℓ_le)
        have h2u : 2 + u' ≠ 0 := by linarith
        have hℓ'_eq : ℓ' = (1 + β) / (2 + u') := by
          refine eq_div_of_mul_eq h2u ?_
          have hu'_mul : u' * ℓ' = p.2 := div_mul_cancel₀ _ hℓ'_pos.ne'
          linarith
        have hval' : variationalFunctional r (ℓ', p.2) = (1 + β) * psi r u' := by
          rw [variationalFunctional_of_ne_zero hℓ'_pos.ne', show p.2 / ℓ' = u' from rfl]
          calc
            ℓ' * lampEntropy r u' = ((1 + β) / (2 + u')) * lampEntropy r u' := by rw [hℓ'_eq]
            _ = (1 + β) * psi r u' := by rw [psi_def]; ring
        have hβ1_pos : 0 < 1 + β := by linarith [hβ.1]
        by_cases hle : β ≤ betaStar r
        · have hu'_ne : u' ≠ uCrit r := by
            intro hu_eq
            apply hne
            rw [hp_eq, optPoint_of_le_betaStar hle]
            have hℓ_opt : ℓ' = (1 + β) / (2 + uCrit r) := by rw [hℓ'_eq, hu_eq]
            have hμ_opt : p.2 = (1 + β) * uCrit r / (2 + uCrit r) := by
              have : p.2 = u' * ℓ' := (div_mul_cancel₀ p.2 hℓ'_pos.ne').symm
              rw [this, hu_eq, hℓ_opt]
              ring
            exact Prod.ext hℓ_opt hμ_opt
          have hpsi_lt : psi r u' < psi r (uCrit r) :=
            psi_lt_psi_uCrit_of_ne hr ⟨hu'_pos.le, hu'_le_one⟩ hu'_ne
          have hspec_eq : spectrum r β = (1 + β) * psi r (uCrit r) := by
            rw [spectrum_of_abs_le (by rwa [abs_of_nonneg hβ.1]), abs_of_nonneg hβ.1, psi_uCrit hr]
          rw [hp_eq, hval', hspec_eq]
          exact mul_lt_mul_of_pos_left hpsi_lt hβ1_pos
        · have hlt : betaStar r < β := not_le.mp hle
          have hβ_pos : 0 < β := (betaStar_pos hr).trans hlt
          have hβ_le_ℓ' : β ≤ ℓ' := hp.1.trans hℓ_le
          have hu'_le_max : u' ≤ (1 - β) / β := by
            rw [hℓ'_eq, le_div_iff₀ (by linarith)] at hβ_le_ℓ'
            rw [le_div_iff₀ hβ_pos]
            linarith
          have hu'_ne : u' ≠ (1 - β) / β := by
            intro hu_eq
            apply hne
            rw [hp_eq, optPoint_of_betaStar_le hr hlt.le]
            have hℓ_opt : ℓ' = β := by
              rw [hℓ'_eq, hu_eq]
              field_simp [hβ_pos.ne']
              ring
            have hμ_opt : p.2 = 1 - β := by
              have : p.2 = u' * ℓ' := (div_mul_cancel₀ p.2 hℓ'_pos.ne').symm
              rw [this, hu_eq, hℓ_opt]
              field_simp [hβ_pos.ne']
            exact Prod.ext hℓ_opt hμ_opt
          have hu'_lt_max : u' < (1 - β) / β := lt_of_le_of_ne hu'_le_max hu'_ne
          have hmax_lt : (1 - β) / β < uCrit r := by
            rw [← one_sub_betaStar_div_betaStar hr, div_lt_div_iff₀ hβ_pos (betaStar_pos hr)]
            linarith
          have hmax_nonneg : 0 ≤ (1 - β) / β := div_nonneg (sub_nonneg.mpr hβ.2) hβ_pos.le
          have hpsi_lt : psi r u' < psi r ((1 - β) / β) :=
            psi_strictMonoOn hr ⟨hu'_pos.le, hu'_lt_max.le.trans hmax_lt.le⟩
              ⟨hmax_nonneg, hmax_lt.le⟩ hu'_lt_max
          have hspec_eq : spectrum r β = (1 + β) * psi r ((1 - β) / β) := by
            rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hβ_pos]; exact hlt.le),
              abs_of_pos hβ_pos, psi_def]
            have h2 : 2 + (1 - β) / β = (1 + β) / β := by field_simp [hβ_pos.ne']; ring
            rw [h2]
            field_simp [hβ_pos.ne', hβ1_pos.ne']
          rw [hp_eq, hval', hspec_eq]
          exact mul_lt_mul_of_pos_left hpsi_lt hβ1_pos

/-! ### 5. Spectral Gap Outside `ε`-Balls Around `optPoint r β` -/

/-- The variational gap
`δ_ε(β) = I_r(β) - sup_{(ℓ, μ) ∈ Δ_β \ B(optPoint, ε)} ℓ h_r(μ / ℓ)`
used in subballistic rigidity. -/
noncomputable def deltaEps (r β ε : ℝ) : ℝ :=
  spectrum r β -
    sSup (variationalFunctional r '' (variationalPolytope β \ Metric.ball (optPoint r β) ε))

/-- Definitional unfolding of `deltaEps`. -/
theorem deltaEps_def (r β ε : ℝ) :
    deltaEps r β ε =
      spectrum r β -
        sSup (variationalFunctional r '' (variationalPolytope β \ Metric.ball (optPoint r β) ε)) :=
  by rfl

/-- Positivity of `deltaEps r β ε` whenever `r > 0`, `β ∈ [0, 1]`, `ε > 0`, and
`Δ_β \ B(optPoint r β, ε)` is nonempty. -/
theorem deltaEps_pos {r β ε : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (0 : ℝ) 1) (hε : 0 < ε)
    (hne : (variationalPolytope β \ Metric.ball (optPoint r β) ε).Nonempty) :
    0 < deltaEps r β ε := by
  let K : Set (ℝ × ℝ) := variationalPolytope β \ Metric.ball (optPoint r β) ε
  have hK_cpt : IsCompact K := (isCompact_variationalPolytope β).diff Metric.isOpen_ball
  have hK_sub : K ⊆ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} := fun p hp ↦ by
    have hp' := hp.1
    rw [mem_variationalPolytope_iff] at hp'
    exact ⟨hp'.2.1, hp'.2.2.1⟩
  have hcont : ContinuousOn (variationalFunctional r) K :=
    (continuousOn_variationalFunctional r).mono hK_sub
  obtain ⟨p, hpK, hp_max⟩ := hK_cpt.exists_isMaxOn hne hcont
  have hbdd : BddAbove (variationalFunctional r '' K) :=
    ⟨variationalFunctional r p, by rintro _ ⟨q, hq, rfl⟩; exact hp_max hq⟩
  have hsup_eq : sSup (variationalFunctional r '' K) = variationalFunctional r p := by
    refine le_antisymm ?_ (le_csSup hbdd ⟨p, hpK, rfl⟩)
    exact csSup_le ⟨variationalFunctional r p, p, hpK, rfl⟩
      (by rintro _ ⟨q, hq, rfl⟩; exact hp_max hq)
  have hp_ne : p ≠ optPoint r β := by
    intro heq
    apply hpK.2
    rw [heq]
    exact Metric.mem_ball_self hε
  have hlt : variationalFunctional r p < spectrum r β :=
    variationalFunctional_lt_spectrum_of_ne hr hβ hpK.1 hp_ne
  rw [deltaEps_def]
  change 0 < spectrum r β - sSup (variationalFunctional r '' K)
  rw [hsup_eq]
  linarith

/-- Uniform variational gap outside `Metric.ball (optPoint r β) ε`, without requiring
nonemptiness of the complement. -/
theorem exists_variational_gap {r β ε : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ variationalPolytope β, ε ≤ dist p (optPoint r β) →
      variationalFunctional r p ≤ spectrum r β - δ := by
  let K : Set (ℝ × ℝ) := variationalPolytope β \ Metric.ball (optPoint r β) ε
  by_cases hne : K.Nonempty
  · refine ⟨deltaEps r β ε, deltaEps_pos hr hβ hε hne, fun p hp hdist ↦ ?_⟩
    have hpK : p ∈ K := ⟨hp, by simpa [Metric.mem_ball] using hdist⟩
    have hbdd : BddAbove (variationalFunctional r '' K) :=
      ⟨spectrum r β, by
        rintro _ ⟨q, hq, rfl⟩
        exact variationalFunctional_le_spectrum hr hβ hq.1⟩
    have hle : variationalFunctional r p ≤ sSup (variationalFunctional r '' K) :=
      le_csSup hbdd ⟨p, hpK, rfl⟩
    rw [deltaEps_def]
    linarith
  · refine ⟨1, zero_lt_one, fun p hp hdist ↦ ?_⟩
    exfalso
    exact hne ⟨p, hp, by simpa [Metric.mem_ball] using hdist⟩

end Papers.arxiv_2607_21658
