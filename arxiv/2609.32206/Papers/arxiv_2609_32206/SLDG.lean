module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2609_32206.DGSpaces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Semi-Lagrangian Discontinuous Galerkin Method for Problems A and B

Formalizes the Gauss–Legendre transverse slicing, integer/fractional characteristic shift
decomposition, 2D ↔ 1D dimensional projection tensors, 1D shift-then-$L^2$-project semi-Lagrangian
DG updates, and exact mass/mean conservation for Problem $\mathcal{A}$ (spatial free-streaming)
and Problem $\mathcal{B}$ (velocity acceleration) in Gambo and Rossmanith (`arXiv:2609.32206v1`).

## Main declarations

* **Gauss–Legendre reference quadrature on `[-1, 1]`**:
  `gaussLegendreRefNodes`, `gaussLegendreRefWeights`, `gaussLegendreRefNodes_mem_Ioo`,
  `gaussLegendreRefWeights_pos`, `sum_gaussLegendreRefWeights`,
  `integral_eq_sum_gaussLegendreRefWeights`, `gaussLegendreRefNodes_deg3_sq`,
  `gaussLegendreRefWeights_deg3_eq`.
* **Characteristic shift decomposition and periodic/extrapolation cell indexing**:
  `shiftInt`, `shiftFrac`, `shiftFrac_nonneg`, `shiftFrac_lt_one`, `shift_decomp_eq`,
  `periodicWrap`.
* **2D ↔ 1D dimensional projection and 1D shift-project operators for Problems $\mathcal{A}$
  and $\mathcal{B}$**:
  `proj2Dto1DX`, `proj1Dto2DX`, `sldgCoeff1DX`, `sldgLineProjX`, `sldgUpdateX`,
  `proj2Dto1DV`, `proj1Dto2DV`, `sldgCoeff1DV`, `sldgLineProjV`, `sldgLineProjVPeriodic`,
  `sldgUpdateV`, `sldgUpdateVPeriodic`.
* **Quadrature-exact mean reconstruction and discrete conservation**:
  `sldgLineProjX_zero_eq_mean_integral`, `sldgUpdateX_zero_eq`, `sldgUpdateV_zero_eq`,
  `sldgUpdateX_totalMass_conserved`, `sldgUpdateVPeriodic_totalMass_conserved`,
  `exists_sldg_shift_examples_witness`, `exists_sldg_cubic_mass_conservation_witness`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), Section 3.3:
  - Transverse Gauss–Legendre slicing `\eqref{eqn:sldg_slice_v}`,
    `\eqref{eqn:sldg_slice_x}` and explicit 4-point (`M_deg = 3`) nodes/weights:
    `gaussLegendreRefNodes`, `gaussLegendreRefWeights`, `gaussLegendreRefNodes_deg3_sq`,
    `gaussLegendreRefWeights_deg3_eq`, `integral_eq_sum_gaussLegendreRefWeights`.
  - Characteristic shift decomposition `\eqref{eq:sldg_x_shift}`, `\eqref{eq:sldg_v_shift}`
    and numerical shift examples (`7.215`, `-7.215`):
    `shiftInt`, `shiftFrac`, `shift_decomp_eq`, `exists_sldg_shift_examples_witness`.
  - Problem $\mathcal{A}$ dimensional splitting & projection `\eqref{eqn:projected-ic-x}`–
    `\eqref{eq:sldg_x_update}`, `\eqref{eqn:ave_line_integral_x_version_1}`,
    `\eqref{eqn:ave_update_x}`: `proj2Dto1DX`, `proj1Dto2DX`, `sldgCoeff1DX`, `sldgLineProjX`,
    `sldgUpdateX`, `sldgLineProjX_zero_eq_mean_integral`, `sldgUpdateX_zero_eq`,
    `sldgUpdateX_totalMass_conserved`.
  - Problem $\mathcal{B}$ dimensional splitting & projection `\eqref{eqn:projected-ic-v}`–
    `\eqref{eq:sldg_v_update}`: `proj2Dto1DV`, `proj1Dto2DV`, `sldgCoeff1DV`, `sldgLineProjV`,
    `sldgLineProjVPeriodic`, `sldgUpdateV`, `sldgUpdateVPeriodic`, `sldgUpdateV_zero_eq`,
    `sldgUpdateVPeriodic_totalMass_conserved`, `exists_sldg_cubic_mass_conservation_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped BigOperators

namespace Papers.arxiv_2609_32206

/-! ### 1. Gauss–Legendre Quadrature Nodes and Weights on `[-1, 1]` -/

section GaussLegendreRef

/-- Symmetric Gauss–Legendre quadrature nodes `η_k = 2 * ξ_k^{[0,1]} - 1` on `[-1, 1]` for
`Mdeg + 1` points (`k : Fin (Mdeg + 1)`), obtained by affine pushforward of
`Quadrature.gaussLegendreUnitNodes Mdeg`. -/
noncomputable def gaussLegendreRefNodes (Mdeg : ℕ) (k : Fin (Mdeg + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes Mdeg k - 1

/-- Definitional equation for `gaussLegendreRefNodes`. -/
@[simp, grind =]
theorem gaussLegendreRefNodes_def (Mdeg : ℕ) (k : Fin (Mdeg + 1)) :
    gaussLegendreRefNodes Mdeg k = 2 * Quadrature.gaussLegendreUnitNodes Mdeg k - 1 := rfl

/-- Gauss–Legendre quadrature weights `ω_k = 2 * w_k^{[0,1]}` on `[-1, 1]` summing to `2`. -/
noncomputable def gaussLegendreRefWeights (Mdeg : ℕ) (k : Fin (Mdeg + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule Mdeg).weights k

/-- Definitional equation for `gaussLegendreRefWeights`. -/
@[simp, grind =]
theorem gaussLegendreRefWeights_def (Mdeg : ℕ) (k : Fin (Mdeg + 1)) :
    gaussLegendreRefWeights Mdeg k = 2 * (Quadrature.gaussLegendreUnitRule Mdeg).weights k := rfl

/-- Every Gauss–Legendre node on `[-1, 1]` lies strictly in `(-1, 1)`. -/
theorem gaussLegendreRefNodes_mem_Ioo (Mdeg : ℕ) (k : Fin (Mdeg + 1)) :
    gaussLegendreRefNodes Mdeg k ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h := Quadrature.gaussLegendreUnitNodes_mem_Ioo Mdeg k
  simp only [Set.mem_Ioo] at h
  rw [Set.mem_Ioo, gaussLegendreRefNodes_def]
  exact ⟨by linarith, by linarith⟩

/-- Every Gauss–Legendre node on `[-1, 1]` lies in `[-1, 1]`. -/
theorem gaussLegendreRefNodes_mem_Icc (Mdeg : ℕ) (k : Fin (Mdeg + 1)) :
    gaussLegendreRefNodes Mdeg k ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendreRefNodes_mem_Ioo Mdeg k)

/-- Gauss–Legendre nodes on `[-1, 1]` are strictly increasing. -/
theorem strictMono_gaussLegendreRefNodes (Mdeg : ℕ) :
    StrictMono (gaussLegendreRefNodes Mdeg) := fun i j hij ↦ by
  have h := Quadrature.strictMono_gaussLegendreUnitNodes Mdeg hij
  simp only [gaussLegendreRefNodes_def]
  linarith

/-- Every Gauss–Legendre weight on `[-1, 1]` is strictly positive. -/
theorem gaussLegendreRefWeights_pos (Mdeg : ℕ) (k : Fin (Mdeg + 1)) :
    0 < gaussLegendreRefWeights Mdeg k :=
  mul_pos zero_lt_two (Quadrature.isPositive_gaussLegendreUnitRule Mdeg k)

/-- Gauss–Legendre weights on `[-1, 1]` sum to `2`. -/
theorem sum_gaussLegendreRefWeights (Mdeg : ℕ) :
    ∑ k : Fin (Mdeg + 1), gaussLegendreRefWeights Mdeg k = 2 := by
  simp only [gaussLegendreRefWeights_def, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule Mdeg).sum_weights, mul_one]

/-- Gauss–Legendre nodes on `[-1, 1]` are roots of `Polynomial.legendre (Mdeg + 1)`. -/
theorem aeval_legendre_gaussLegendreRefNodes (Mdeg : ℕ) (k : Fin (Mdeg + 1)) :
    Polynomial.aeval (gaussLegendreRefNodes Mdeg k) (Polynomial.legendre (Mdeg + 1)) = 0 := by
  have hr := Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes Mdeg k
  rw [Quadrature.shiftedLegendreReal_def, Polynomial.eval_map] at hr
  have hrel : (Polynomial.legendre (Mdeg + 1)).comp (2 * Polynomial.X - 1 : ℚ[X]) =
      C ((-1 : ℚ) ^ (Mdeg + 1)) * ((Polynomial.shiftedLegendre (Mdeg + 1)).map
        (Int.castRingHom ℚ)) := by
    rw [PaperLib.Polynomial.shiftedLegendre_map_eq_legendre_comp]
    have hneg : (1 - 2 * Polynomial.X : ℚ[X]) = (-Polynomial.X).comp (2 * Polynomial.X - 1) := by
      simp only [neg_comp, X_comp]
      ring
    rw [hneg, ← Polynomial.comp_assoc, PaperLib.Polynomial.legendre_comp_neg,
      Polynomial.C_mul_comp]
    have hpow : (C ((-1 : ℚ) ^ (Mdeg + 1))) ^ 2 = 1 := by
      rw [← C_pow, ← pow_mul, mul_comm, pow_mul]; simp
    calc (Polynomial.legendre (Mdeg + 1)).comp (2 * Polynomial.X - 1 : ℚ[X])
        = (C ((-1 : ℚ) ^ (Mdeg + 1))) ^ 2 *
            ((Polynomial.legendre (Mdeg + 1)).comp (2 * Polynomial.X - 1 : ℚ[X])) := by
          rw [hpow, one_mul]
      _ = C ((-1 : ℚ) ^ (Mdeg + 1)) * (C ((-1 : ℚ) ^ (Mdeg + 1)) *
            ((Polynomial.legendre (Mdeg + 1)).comp (2 * Polynomial.X - 1 : ℚ[X]))) := by ring
  have h_eval := congrArg (Polynomial.aeval (Quadrature.gaussLegendreUnitNodes Mdeg k)) hrel
  rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C] at h_eval
  have hr' : Polynomial.aeval (Quadrature.gaussLegendreUnitNodes Mdeg k)
      ((Polynomial.shiftedLegendre (Mdeg + 1)).map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hhom : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext fun n ↦ by simp
    simpa [hhom] using hr
  rw [hr', mul_zero] at h_eval
  have hnode : Polynomial.aeval (Quadrature.gaussLegendreUnitNodes Mdeg k)
      (2 * Polynomial.X - 1 : ℚ[X]) = gaussLegendreRefNodes Mdeg k := by
    simp [gaussLegendreRefNodes_def, map_ofNat]
  simpa [hnode] using h_eval

/-- **Polynomial exactness on `[-1, 1]`**: the `(Mdeg + 1)`-point Gauss–Legendre rule on
`[-1, 1]` integrates every univariate polynomial `p : ℝ[X]` of degree at most `2 * Mdeg + 1`
exactly. -/
theorem integral_eq_sum_gaussLegendreRefWeights (Mdeg : ℕ) (p : ℝ[X])
    (hp : p.natDegree ≤ 2 * Mdeg + 1) :
    ∫ ξ in (-1 : ℝ)..1, p.eval ξ =
      ∑ k : Fin (Mdeg + 1),
        gaussLegendreRefWeights Mdeg k * p.eval (gaussLegendreRefNodes Mdeg k) := by
  let q : ℝ[X] := p.comp (Polynomial.C 2 * Polynomial.X - Polynomial.C 1)
  have hq_deg : q.natDegree ≤ 2 * Mdeg + 1 := by
    have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C 1).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    exact (Polynomial.natDegree_comp_le).trans (by nlinarith)
  have hcomp : ∀ t : ℝ, q.eval t = p.eval (2 * t - 1) := by
    intro t
    simp [q, Polynomial.eval_comp]
  have hsub : ∫ ξ in (-1 : ℝ)..1, p.eval ξ = 2 * ∫ t in (0 : ℝ)..1, q.eval t := by
    have hch := intervalIntegral.integral_comp_mul_sub
      (fun ξ ↦ p.eval ξ) (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (d := 1) (by norm_num)
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hch
    have h01 : ∫ t in (0 : ℝ)..1, p.eval (2 * t - 1) =
        ∫ t in (0 : ℝ)..1, q.eval t :=
      intervalIntegral.integral_congr fun t _ ↦ (hcomp t).symm
    rw [h01] at hch
    linarith
  have hex := Quadrature.isExactOfDegree_gaussLegendreUnitRule Mdeg q hq_deg
  rw [Quadrature.UnitRule.eval_apply] at hex
  simp only [smul_eq_mul, Quadrature.gaussLegendreUnitRule_nodes] at hex
  rw [hsub, ← hex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gaussLegendreRefWeights_def, hcomp, gaussLegendreRefNodes_def]
  ring

/-- Convenience corollary for `(1/2) ∫_{-1}^1`: exact for polynomials of degree `≤ 2 * Mdeg + 1`. -/
theorem half_integral_eq_sum_gaussLegendreRefWeights (Mdeg : ℕ) (p : ℝ[X])
    (hp : p.natDegree ≤ 2 * Mdeg + 1) :
    (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, p.eval ξ =
      ∑ k : Fin (Mdeg + 1),
        (gaussLegendreRefWeights Mdeg k / 2) * p.eval (gaussLegendreRefNodes Mdeg k) := by
  rw [integral_eq_sum_gaussLegendreRefWeights Mdeg p hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma legendre_four_eval (x : ℝ) :
    Polynomial.aeval x (Polynomial.legendre 4) =
      (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8 := by
  have hrec := congrArg (Polynomial.aeval x) (PaperLib.Polynomial.legendre_add_two 2)
  have hl2 : Polynomial.aeval x (Polynomial.legendre 2) = (3 * x ^ 2 - 1) / 2 := by
    rw [PaperLib.Polynomial.legendre_two]
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
    ring
  have hl3 : Polynomial.aeval x (Polynomial.legendre 3) = (5 * x ^ 3 - 3 * x) / 2 := by
    rw [PaperLib.Polynomial.legendre_three]
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_div, Rat.cast_ofNat]
    ring
  simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_ratCast, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one] at hrec
  rw [hrec, hl3, hl2]
  ring

/-- **Explicit squared values of the 4-point (`Mdeg = 3`) Gauss–Legendre nodes** on `[-1, 1]`:
`η_0^2 = η_3^2 = 3/7 + (2/7) √(6/5)` and `η_1^2 = η_2^2 = 3/7 - (2/7) √(6/5)`. -/
theorem gaussLegendreRefNodes_deg3_sq :
    let η := gaussLegendreRefNodes 3
    η 0 < 0 ∧ η 1 < 0 ∧ 0 < η 2 ∧ 0 < η 3 ∧
      η 3 = -η 0 ∧ η 2 = -η 1 ∧
      η 0 ^ 2 = 3 / 7 + (2 / 7) * Real.sqrt (6 / 5) ∧
      η 1 ^ 2 = 3 / 7 - (2 / 7) * Real.sqrt (6 / 5) := by
  intro η
  let rPlus : ℝ := Real.sqrt (3 / 7 + (2 / 7) * Real.sqrt (6 / 5))
  let rMinus : ℝ := Real.sqrt (3 / 7 - (2 / 7) * Real.sqrt (6 / 5))
  have h65_lt : Real.sqrt (6 / 5) < 3 / 2 := by
    have h : (6 / 5 : ℝ) < (3 / 2) ^ 2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  have hrMinus_sq_pos : 0 < 3 / 7 - (2 / 7) * Real.sqrt (6 / 5) := by linarith
  have hrPlus_sq_pos : 0 < 3 / 7 + (2 / 7) * Real.sqrt (6 / 5) := by positivity
  have hrMinus_pos : 0 < rMinus := Real.sqrt_pos.mpr hrMinus_sq_pos
  have hrPlus_pos : 0 < rPlus := Real.sqrt_pos.mpr hrPlus_sq_pos
  have hrMinus_lt_rPlus : rMinus < rPlus := by
    refine Real.sqrt_lt_sqrt hrMinus_sq_pos.le ?_
    have hsq : 0 < Real.sqrt (6 / 5) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have h65_sq : Real.sqrt (6 / 5) ^ 2 = 6 / 5 := Real.sq_sqrt (by norm_num)
  have hrPlus_sq : rPlus ^ 2 = 3 / 7 + (2 / 7) * Real.sqrt (6 / 5) := Real.sq_sqrt hrPlus_sq_pos.le
  have hrMinus_sq : rMinus ^ 2 = 3 / 7 - (2 / 7) * Real.sqrt (6 / 5) :=
    Real.sq_sqrt hrMinus_sq_pos.le
  have hl_root : ∀ x : ℝ, (x = -rPlus ∨ x = -rMinus ∨ x = rMinus ∨ x = rPlus) →
      Polynomial.aeval x (Polynomial.legendre 4) = 0 := by
    intro x hx
    rw [legendre_four_eval]
    have hxsq : x ^ 2 = rPlus ^ 2 ∨ x ^ 2 = rMinus ^ 2 := by
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)
      · exact Or.inr (by ring)
      · exact Or.inl (by ring)
    rcases hxsq with h | h
    · rw [h, hrPlus_sq]
      nlinarith [h65_sq]
    · rw [h, hrMinus_sq]
      nlinarith [h65_sq]
  let ξcan : Fin 4 → ℝ := ![(-rPlus + 1) / 2, (-rMinus + 1) / 2, (rMinus + 1) / 2, (rPlus + 1) / 2]
  have hξ_mono : StrictMono ξcan := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ξcan] at hij ⊢
    all_goals linarith
  have hξ_root : ∀ j : Fin 4, (Quadrature.shiftedLegendreReal 4).eval (ξcan j) = 0 := by
    intro j
    have h2 : 1 - 2 * ξcan j =
        (![rPlus, rMinus, -rMinus, -rPlus] : Fin 4 → ℝ) j := by
      fin_cases j <;> simp [ξcan] <;> ring
    have hleg : Polynomial.aeval (1 - 2 * ξcan j) (Polynomial.legendre 4) = 0 := by
      rw [h2]
      apply hl_root
      fin_cases j <;> simp
    rw [Quadrature.shiftedLegendreReal_def, Polynomial.eval_map]
    change Polynomial.aeval (ξcan j) (Polynomial.shiftedLegendre 4) = 0
    rw [PaperLib.Polynomial.aeval_shiftedLegendre_eq_legendre]
    exact hleg
  have hunit_eq : ξcan = Quadrature.gaussLegendreUnitNodes 3 :=
    Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hξ_mono hξ_root
  have hη_eq : η = ![-rPlus, -rMinus, rMinus, rPlus] := by
    ext j
    have hj := congrFun hunit_eq j
    simp only [η, gaussLegendreRefNodes_def, ← hj]
    fin_cases j <;> simp [ξcan] <;> ring
  have hη0 : η 0 = -rPlus := by rw [hη_eq]; rfl
  have hη1 : η 1 = -rMinus := by rw [hη_eq]; rfl
  have hη2 : η 2 = rMinus := by rw [hη_eq]; rfl
  have hη3 : η 3 = rPlus := by rw [hη_eq]; rfl
  refine ⟨by linarith [hη0, hrPlus_pos], by linarith [hη1, hrMinus_pos],
    by linarith [hη2, hrMinus_pos], by linarith [hη3, hrPlus_pos],
    by linarith [hη0, hη3], by linarith [hη1, hη2], ?_, ?_⟩
  · rw [hη0, neg_sq]; exact hrPlus_sq
  · rw [hη1, neg_sq]; exact hrMinus_sq

/-- **Explicit 4-point (`Mdeg = 3`) Gauss–Legendre weights** on `[-1, 1]`:
`ω_0 = ω_3 = (18 - √30) / 36` and `ω_1 = ω_2 = (18 + √30) / 36`. -/
theorem gaussLegendreRefWeights_deg3_eq :
    let ω := gaussLegendreRefWeights 3
    ω 0 = (18 - Real.sqrt 30) / 36 ∧
      ω 1 = (18 + Real.sqrt 30) / 36 ∧
      ω 2 = (18 + Real.sqrt 30) / 36 ∧
      ω 3 = (18 - Real.sqrt 30) / 36 := by
  intro ω
  obtain ⟨_, _, _, _, h30, h21, hsq0, hsq1⟩ := gaussLegendreRefNodes_deg3_sq
  set η := gaussLegendreRefNodes 3
  have hex : ∀ d : ℕ, d ≤ 7 →
      ∑ k : Fin 4, ω k * (η k) ^ d = ∫ ξ in (-1 : ℝ)..1, (Polynomial.X ^ d).eval ξ := by
    intro d hd
    have h := integral_eq_sum_gaussLegendreRefWeights 3 (Polynomial.X ^ d)
      (by simp; omega)
    simpa [ω, η] using h.symm
  have h0 : ω 0 + ω 1 + ω 2 + ω 3 = 2 := by
    have h := hex 0 (by decide)
    simp only [pow_zero, mul_one, Polynomial.eval_one, intervalIntegral.integral_const,
      smul_eq_mul, Fin.sum_univ_four] at h
    linarith
  have h1 : ω 0 * η 0 + ω 1 * η 1 + ω 2 * η 2 + ω 3 * η 3 = 0 := by
    have h := hex 1 (by decide)
    simp only [pow_one, Polynomial.eval_X, Fin.sum_univ_four] at h
    have hint : ∫ ξ in (-1 : ℝ)..1, ξ = 0 := by
      rw [show (fun ξ : ℝ ↦ ξ) = fun ξ ↦ ξ ^ 1 by ext; simp, integral_pow]; norm_num
    linarith
  have h2 : ω 0 * (η 0) ^ 2 + ω 1 * (η 1) ^ 2 + ω 2 * (η 2) ^ 2 + ω 3 * (η 3) ^ 2 = 2 / 3 := by
    have h := hex 2 (by decide)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Fin.sum_univ_four] at h
    have hint : ∫ ξ in (-1 : ℝ)..1, ξ ^ 2 = 2 / 3 := by
      rw [integral_pow]; norm_num
    linarith
  have h3 : ω 0 * (η 0) ^ 3 + ω 1 * (η 1) ^ 3 + ω 2 * (η 2) ^ 3 + ω 3 * (η 3) ^ 3 = 0 := by
    have h := hex 3 (by decide)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Fin.sum_univ_four] at h
    have hint : ∫ ξ in (-1 : ℝ)..1, ξ ^ 3 = 0 := by
      rw [integral_pow]; norm_num
    linarith
  have hsq2 : (η 2) ^ 2 = (η 1) ^ 2 := by rw [h21]; ring
  have hsq3 : (η 3) ^ 2 = (η 0) ^ 2 := by rw [h30]; ring
  have hcu2 : (η 2) ^ 3 = -(η 1) ^ 3 := by rw [h21]; ring
  have hcu3 : (η 3) ^ 3 = -(η 0) ^ 3 := by rw [h30]; ring
  have h_odda : (ω 0 - ω 3) * η 0 + (ω 1 - ω 2) * η 1 = 0 := by
    rw [h30, h21] at h1; linarith
  have h_oddb : (ω 0 - ω 3) * (η 0) ^ 3 + (ω 1 - ω 2) * (η 1) ^ 3 = 0 := by
    rw [hcu3, hcu2] at h3; linarith
  have hdiff_sq : (η 0) ^ 2 - (η 1) ^ 2 ≠ 0 := by
    rw [hsq0, hsq1]
    have hpos : 0 < Real.sqrt (6 / 5) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hη0_ne : η 0 ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num)] at hsq0
    have hpos : 0 < Real.sqrt (6 / 5) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hη1_ne : η 1 ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num)] at hsq1
    have h65 : Real.sqrt (6 / 5) < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hω03 : ω 0 = ω 3 := by
    have h1' : (ω 0 - ω 3) * η 0 * (η 1) ^ 2 + (ω 1 - ω 2) * η 1 * (η 1) ^ 2 = 0 := by
      calc (ω 0 - ω 3) * η 0 * (η 1) ^ 2 + (ω 1 - ω 2) * η 1 * (η 1) ^ 2
          = ((ω 0 - ω 3) * η 0 + (ω 1 - ω 2) * η 1) * (η 1) ^ 2 := by ring
        _ = 0 * (η 1) ^ 2 := by rw [h_odda]
        _ = 0 := zero_mul _
    have h2' : (ω 0 - ω 3) * η 0 * ((η 0) ^ 2 - (η 1) ^ 2) = 0 := by
      calc (ω 0 - ω 3) * η 0 * ((η 0) ^ 2 - (η 1) ^ 2)
          = ((ω 0 - ω 3) * (η 0) ^ 3 + (ω 1 - ω 2) * (η 1) ^ 3) -
              ((ω 0 - ω 3) * η 0 * (η 1) ^ 2 + (ω 1 - ω 2) * η 1 * (η 1) ^ 2) := by ring
        _ = 0 - 0 := by rw [h_oddb, h1']
        _ = 0 := sub_zero 0
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' hη0_ne
    · exact absurd h hdiff_sq
  have hω12 : ω 1 = ω 2 := by
    rw [hω03, sub_self, zero_mul, zero_add] at h_odda
    rcases mul_eq_zero.mp h_odda with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hη1_ne
  have hsum_pair : ω 0 + ω 1 = 1 := by linarith
  have hmom_pair : ω 0 * (η 0) ^ 2 + ω 1 * (η 1) ^ 2 = 1 / 3 := by
    rw [hsq3, hsq2, ← hω03, ← hω12] at h2; linarith
  have h30_eq : 2 * Real.sqrt (6 / 5) = (2 / 5) * Real.sqrt 30 := by
    have h : (6 / 5 : ℝ) = 30 / 5 ^ 2 := by norm_num
    rw [h, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hω0_val : ω 0 = (18 - Real.sqrt 30) / 36 := by
    have hsub : ω 0 * ((η 0) ^ 2 - (η 1) ^ 2) = 1 / 3 - (η 1) ^ 2 := by
      have hω1 : ω 1 = 1 - ω 0 := by linarith
      rw [hω1] at hmom_pair
      linarith
    rw [hsq0, hsq1] at hsub
    have hdiff_v : (3 / 7 + 2 / 7 * Real.sqrt (6 / 5)) - (3 / 7 - 2 / 7 * Real.sqrt (6 / 5)) =
        (4 / 35) * Real.sqrt 30 := by
      have : (4 / 7 : ℝ) * Real.sqrt (6 / 5) = (4 / 35) * Real.sqrt 30 := by linarith
      linarith
    have hrhs_v : 1 / 3 - (3 / 7 - 2 / 7 * Real.sqrt (6 / 5)) =
        (-2 / 21) + (2 / 35) * Real.sqrt 30 := by linarith
    rw [hdiff_v, hrhs_v] at hsub
    have h30_sq : Real.sqrt 30 * Real.sqrt 30 = 30 := Real.mul_self_sqrt (by norm_num)
    have hmul : ω 0 * (4 / 35 * Real.sqrt 30) * Real.sqrt 30 =
        ((-2 / 21) + 2 / 35 * Real.sqrt 30) * Real.sqrt 30 := congrArg (· * Real.sqrt 30) hsub
    calc ω 0 = (ω 0 * (4 / 35 * Real.sqrt 30) * Real.sqrt 30) * (35 / (4 * 30)) := by
          have h30_assoc : ω 0 * (4 / 35 * Real.sqrt 30) * Real.sqrt 30 =
              ω 0 * (4 / 35) * (Real.sqrt 30 * Real.sqrt 30) := by ring
          rw [h30_assoc, h30_sq]; ring
      _ = (((-2 / 21) + 2 / 35 * Real.sqrt 30) * Real.sqrt 30) * (35 / (4 * 30)) := by rw [hmul]
      _ = (-2 / 21 * Real.sqrt 30 + 2 / 35 * (Real.sqrt 30 * Real.sqrt 30)) * (35 / (4 * 30)) := by
          ring
      _ = (-2 / 21 * Real.sqrt 30 + 2 / 35 * 30) * (35 / (4 * 30)) := by rw [h30_sq]
      _ = (18 - Real.sqrt 30) / 36 := by ring
  have hω1_val : ω 1 = (18 + Real.sqrt 30) / 36 := by linarith
  exact ⟨hω0_val, hω1_val, hω12.symm.trans hω1_val, hω03.symm.trans hω0_val⟩

end GaussLegendreRef

/-! ### 2. Characteristic Shift Decomposition and Periodic Boundary Wrap -/

section ShiftDecomposition

/-- Integer shift `I = ⌊c * dt / h⌋` (`ℤ`). -/
noncomputable def shiftInt (c dt h : ℝ) : ℤ := ⌊c * dt / h⌋

/-- Definitional equation for `shiftInt`. -/
theorem shiftInt_def (c dt h : ℝ) : shiftInt c dt h = ⌊c * dt / h⌋ := rfl

/-- Fractional shift `μ = c * dt / h - ⌊c * dt / h⌋` (`ℝ`). -/
noncomputable def shiftFrac (c dt h : ℝ) : ℝ := c * dt / h - (shiftInt c dt h : ℝ)

/-- Definitional equation for `shiftFrac`. -/
theorem shiftFrac_def (c dt h : ℝ) :
    shiftFrac c dt h = c * dt / h - (shiftInt c dt h : ℝ) := rfl

/-- Nonnegativity `0 ≤ shiftFrac c dt h`. -/
theorem shiftFrac_nonneg (c dt h : ℝ) : 0 ≤ shiftFrac c dt h := by
  rw [shiftFrac_def, shiftInt_def, sub_nonneg]
  exact Int.floor_le _

/-- Strict upper bound `shiftFrac c dt h < 1`. -/
theorem shiftFrac_lt_one (c dt h : ℝ) : shiftFrac c dt h < 1 := by
  rw [shiftFrac_def, shiftInt_def]
  linarith [Int.lt_floor_add_one (c * dt / h)]

/-- Exact shift decomposition identity `(shiftInt c dt h : ℝ) + shiftFrac c dt h = c * dt / h`.
-/
theorem shift_decomp_eq (c dt h : ℝ) :
    (shiftInt c dt h : ℝ) + shiftFrac c dt h = c * dt / h := by
  rw [shiftFrac_def]; ring

/-- Periodic wrap of an integer cell index `idx : ℤ` onto `Fin N` (`0 < N`). -/
def periodicWrap (N : ℕ) (hN : 0 < N) (idx : ℤ) : Fin N :=
  ⟨Int.toNat (idx % (N : ℤ)), by
    have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    have hlt := Int.emod_lt_of_pos idx hpos
    have hnn := Int.emod_nonneg idx hpos.ne'
    omega⟩

/-- Definitional equation for `periodicWrap`. -/
theorem periodicWrap_def (N : ℕ) (hN : 0 < N) (idx : ℤ) :
    (periodicWrap N hN idx).1 = Int.toNat (idx % (N : ℤ)) := rfl

/-- `periodicWrap N hN` is invariant under shifting the index by integer multiples of `N`. -/
theorem periodicWrap_add_mul (N : ℕ) (hN : 0 < N) (idx k : ℤ) :
    periodicWrap N hN (idx + k * N) = periodicWrap N hN idx := by
  ext
  simp [periodicWrap_def]

/-- `periodicWrap N hN` is a bijection on each residue window `i ↦ i - s` (`i : Fin N`). -/
theorem periodicWrap_sub_bijective (N : ℕ) (hN : 0 < N) (s : ℤ) :
    Function.Bijective (fun i : Fin N ↦ periodicWrap N hN ((i : ℤ) - s)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, rfl⟩
  have hv := congrArg Fin.val hij
  simp only [periodicWrap_def] at hv
  have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have h1 : (0 : ℤ) ≤ ((i : ℤ) - s) % (N : ℤ) := Int.emod_nonneg _ hpos.ne'
  have h2 : (0 : ℤ) ≤ ((j : ℤ) - s) % (N : ℤ) := Int.emod_nonneg _ hpos.ne'
  have hmod : ((i : ℤ) - s) % (N : ℤ) = ((j : ℤ) - s) % (N : ℤ) := by omega
  have hdvd : (N : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := by
    have hsub : ((i : ℤ) - s) - ((j : ℤ) - s) = (i : ℤ) - (j : ℤ) := by ring
    rw [← hsub]
    exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  have hi : (i : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr i.2
  have hj : (j : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr j.2
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by nlinarith
  have hij_int : (i : ℤ) = (j : ℤ) := by rw [hq0, mul_zero] at hq; omega
  exact Fin.ext (by omega)

end ShiftDecomposition

/-! ### 3. Dimensional Splitting Tensors and 1D Shift-Project Updates (Problems A and B) -/

section SLDGOperators

/-- 2D → 1D projection tensor for Problem $\mathcal{A}$ (`x`-streaming at `η = η_k`):
`A^{2D→1D}_{(m, k, p)} = (1 / 2) ∫_{-1}^1 φ_m^{1D}(ξ) φ_p(ξ, η_k) dξ`. -/
noncomputable def proj2Dto1DX {Mdeg : ℕ} (m k : Fin (Mdeg + 1)) (p : MultiIdx2D Mdeg) : ℝ :=
  (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
    phi1D m.1 ξ * phi2D p.1 ξ (gaussLegendreRefNodes Mdeg k)

/-- Definitional equation for `proj2Dto1DX`. -/
theorem proj2Dto1DX_def {Mdeg : ℕ} (m k : Fin (Mdeg + 1)) (p : MultiIdx2D Mdeg) :
    proj2Dto1DX m k p = (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      phi1D m.1 ξ * phi2D p.1 ξ (gaussLegendreRefNodes Mdeg k) := rfl

/-- Exact closed form `proj2Dto1DX m k p = (if m.1 = p.1.1 then 1 else 0) * phi1D p.1.2 η_k`. -/
theorem proj2Dto1DX_eq {Mdeg : ℕ} (m k : Fin (Mdeg + 1)) (p : MultiIdx2D Mdeg) :
    proj2Dto1DX m k p =
      (if m.1 = p.1.1 then 1 else 0) * phi1D p.1.2 (gaussLegendreRefNodes Mdeg k) := by
  rw [proj2Dto1DX_def]
  have hfun : (fun ξ : ℝ ↦ phi1D m.1 ξ * phi2D p.1 ξ (gaussLegendreRefNodes Mdeg k)) =
      fun ξ ↦ phi1D p.1.2 (gaussLegendreRefNodes Mdeg k) * (phi1D m.1 ξ * phi1D p.1.1 ξ) := by
    ext ξ; simp only [phi2D_def]; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  calc (1 / 2 : ℝ) * (phi1D p.1.2 (gaussLegendreRefNodes Mdeg k) *
        ∫ ξ in (-1 : ℝ)..1, phi1D m.1 ξ * phi1D p.1.1 ξ)
      = ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, phi1D m.1 ξ * phi1D p.1.1 ξ) *
          phi1D p.1.2 (gaussLegendreRefNodes Mdeg k) := by ring
    _ = (if m.1 = p.1.1 then 1 else 0) * phi1D p.1.2 (gaussLegendreRefNodes Mdeg k) := by
        rw [phi1D_orthonormal]

/-- 1D → 2D reconstruction tensor for Problem $\mathcal{A}$:
`A^{1D→2D}_{(p, m, k)} = (ω_k / 4) ∫_{-1}^1 φ_m^{1D}(ξ) φ_p(ξ, η_k) dξ`. -/
noncomputable def proj1Dto2DX {Mdeg : ℕ} (p : MultiIdx2D Mdeg) (m k : Fin (Mdeg + 1)) : ℝ :=
  (gaussLegendreRefWeights Mdeg k / 4) * ∫ ξ in (-1 : ℝ)..1,
    phi1D m.1 ξ * phi2D p.1 ξ (gaussLegendreRefNodes Mdeg k)

/-- Definitional equation for `proj1Dto2DX`. -/
theorem proj1Dto2DX_def {Mdeg : ℕ} (p : MultiIdx2D Mdeg) (m k : Fin (Mdeg + 1)) :
    proj1Dto2DX p m k = (gaussLegendreRefWeights Mdeg k / 4) * ∫ ξ in (-1 : ℝ)..1,
      phi1D m.1 ξ * phi2D p.1 ξ (gaussLegendreRefNodes Mdeg k) := rfl

/-- Exact closed form `proj1Dto2DX p m k = (ω_k / 2) * proj2Dto1DX m k p`. -/
theorem proj1Dto2DX_eq {Mdeg : ℕ} (p : MultiIdx2D Mdeg) (m k : Fin (Mdeg + 1)) :
    proj1Dto2DX p m k = (gaussLegendreRefWeights Mdeg k / 2) * proj2Dto1DX m k p := by
  rw [proj1Dto2DX_def, proj2Dto1DX_def]; ring

/-- 1D projected initial coefficients along `η = η_k` for Problem $\mathcal{A}$:
`Q^{1D}_{(i, j, s, m, k)} = ∑ p, A^{2D→1D}_{(m, k, p)} Q_{(i, j, s, p)}`. -/
noncomputable def sldgCoeff1DX {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (m k : Fin (Mdeg + 1)) : ℝ :=
  ∑ p : MultiIdx2D Mdeg, proj2Dto1DX m k p * Q p

/-- Definitional equation for `sldgCoeff1DX`. -/
theorem sldgCoeff1DX_def {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (m k : Fin (Mdeg + 1)) :
    sldgCoeff1DX Q m k = ∑ p : MultiIdx2D Mdeg, proj2Dto1DX m k p * Q p := rfl

/-- Fin-indexed 1D shifted-integral projection for Problem $\mathcal{A}$ on a fixed `(j, s)`
velocity slice with integer/fractional shifts `Ishift k`, `μ k` at quadrature index
`k : Fin (Mdeg + 1)`. -/
noncomputable def sldgLineProjX {Nx : ℕ} (hNx : 0 < Nx) {Mdeg : ℕ}
    (Q : Fin Nx → MultiIdx2D Mdeg → ℝ) (Ishift : Fin (Mdeg + 1) → ℤ)
    (μ : Fin (Mdeg + 1) → ℝ) (i : Fin Nx) (m k : Fin (Mdeg + 1)) : ℝ :=
  let iL := periodicWrap Nx hNx ((i : ℤ) - 1 - Ishift k)
  let iR := periodicWrap Nx hNx ((i : ℤ) - Ishift k)
  ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1), sldgCoeff1DX (Q iL) ℓ k *
      ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ k), phi1D ℓ.1 (ξ + 2 - 2 * μ k) * phi1D m.1 ξ) +
    ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1), sldgCoeff1DX (Q iR) ℓ k *
      ∫ ξ in (-1 + 2 * μ k)..1, phi1D ℓ.1 (ξ - 2 * μ k) * phi1D m.1 ξ)

/-- Definitional equation for `sldgLineProjX`. -/
theorem sldgLineProjX_def {Nx : ℕ} (hNx : 0 < Nx) {Mdeg : ℕ}
    (Q : Fin Nx → MultiIdx2D Mdeg → ℝ) (Ishift : Fin (Mdeg + 1) → ℤ)
    (μ : Fin (Mdeg + 1) → ℝ) (i : Fin Nx) (m k : Fin (Mdeg + 1)) :
    sldgLineProjX hNx Q Ishift μ i m k =
      ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
          sldgCoeff1DX (Q (periodicWrap Nx hNx ((i : ℤ) - 1 - Ishift k))) ℓ k *
          ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ k), phi1D ℓ.1 (ξ + 2 - 2 * μ k) * phi1D m.1 ξ) +
        ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
          sldgCoeff1DX (Q (periodicWrap Nx hNx ((i : ℤ) - Ishift k))) ℓ k *
          ∫ ξ in (-1 + 2 * μ k)..1, phi1D ℓ.1 (ξ - 2 * μ k) * phi1D m.1 ξ) := rfl

/-- Full Problem $\mathcal{A}$ SLDG spatial update for cell `(i, j)` of species `s`:
`Q^{n+1}_{(i, j, s, p)} = ∑_m ∑_k A^{1D→2D}_{(p, m, k)} Q^{1D,new}_{(i, j, s, m, k)}`. -/
noncomputable def sldgUpdateX {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) (p : MultiIdx2D Mdeg) : ℝ :=
  let vQuad : Fin (Mdeg + 1) → ℝ :=
    fun k ↦ M.vCenter s j + gaussLegendreRefNodes Mdeg k * (M.dv s / 2)
  let Ishift : Fin (Mdeg + 1) → ℤ := fun k ↦ shiftInt (vQuad k) dt M.dx
  let μ : Fin (Mdeg + 1) → ℝ := fun k ↦ shiftFrac (vQuad k) dt M.dx
  ∑ m : Fin (Mdeg + 1), ∑ k : Fin (Mdeg + 1),
    proj1Dto2DX p m k * sldgLineProjX M.hNx (fun i' ↦ Q i' j) Ishift μ i m k

/-- Definitional equation for `sldgUpdateX`. -/
theorem sldgUpdateX_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) (p : MultiIdx2D Mdeg) :
    sldgUpdateX M s Q dt i j p =
      ∑ m : Fin (Mdeg + 1), ∑ k : Fin (Mdeg + 1),
        proj1Dto2DX p m k *
          sldgLineProjX M.hNx (fun i' ↦ Q i' j)
            (fun k' ↦ shiftInt
              (M.vCenter s j + gaussLegendreRefNodes Mdeg k' * (M.dv s / 2)) dt M.dx)
            (fun k' ↦ shiftFrac
              (M.vCenter s j + gaussLegendreRefNodes Mdeg k' * (M.dv s / 2)) dt M.dx)
            i m k := rfl

/-- 2D → 1D projection tensor for Problem $\mathcal{B}$ (`v`-acceleration at `ξ = ξ_k`):
`B^{2D→1D}_{(m, k, p)} = (1 / 2) ∫_{-1}^1 φ_m^{1D}(η) φ_p(ξ_k, η) dη`. -/
noncomputable def proj2Dto1DV {Mdeg : ℕ} (m k : Fin (Mdeg + 1)) (p : MultiIdx2D Mdeg) : ℝ :=
  (1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1,
    phi1D m.1 η * phi2D p.1 (gaussLegendreRefNodes Mdeg k) η

/-- Definitional equation for `proj2Dto1DV`. -/
theorem proj2Dto1DV_def {Mdeg : ℕ} (m k : Fin (Mdeg + 1)) (p : MultiIdx2D Mdeg) :
    proj2Dto1DV m k p = (1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1,
      phi1D m.1 η * phi2D p.1 (gaussLegendreRefNodes Mdeg k) η := rfl

/-- Exact closed form `proj2Dto1DV m k p = (if m.1 = p.1.2 then 1 else 0) * phi1D p.1.1 ξ_k`. -/
theorem proj2Dto1DV_eq {Mdeg : ℕ} (m k : Fin (Mdeg + 1)) (p : MultiIdx2D Mdeg) :
    proj2Dto1DV m k p =
      (if m.1 = p.1.2 then 1 else 0) * phi1D p.1.1 (gaussLegendreRefNodes Mdeg k) := by
  rw [proj2Dto1DV_def]
  have hfun : (fun η : ℝ ↦ phi1D m.1 η * phi2D p.1 (gaussLegendreRefNodes Mdeg k) η) =
      fun η ↦ phi1D p.1.1 (gaussLegendreRefNodes Mdeg k) * (phi1D m.1 η * phi1D p.1.2 η) := by
    ext η; simp only [phi2D_def]; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  calc (1 / 2 : ℝ) * (phi1D p.1.1 (gaussLegendreRefNodes Mdeg k) *
        ∫ η in (-1 : ℝ)..1, phi1D m.1 η * phi1D p.1.2 η)
      = ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, phi1D m.1 η * phi1D p.1.2 η) *
          phi1D p.1.1 (gaussLegendreRefNodes Mdeg k) := by ring
    _ = (if m.1 = p.1.2 then 1 else 0) * phi1D p.1.1 (gaussLegendreRefNodes Mdeg k) := by
        rw [phi1D_orthonormal]

/-- 1D → 2D reconstruction tensor for Problem $\mathcal{B}$:
`B^{1D→2D}_{(p, m, k)} = (ω_k / 4) ∫_{-1}^1 φ_m^{1D}(η) φ_p(ξ_k, η) dη`. -/
noncomputable def proj1Dto2DV {Mdeg : ℕ} (p : MultiIdx2D Mdeg) (m k : Fin (Mdeg + 1)) : ℝ :=
  (gaussLegendreRefWeights Mdeg k / 4) * ∫ η in (-1 : ℝ)..1,
    phi1D m.1 η * phi2D p.1 (gaussLegendreRefNodes Mdeg k) η

/-- Definitional equation for `proj1Dto2DV`. -/
theorem proj1Dto2DV_def {Mdeg : ℕ} (p : MultiIdx2D Mdeg) (m k : Fin (Mdeg + 1)) :
    proj1Dto2DV p m k = (gaussLegendreRefWeights Mdeg k / 4) * ∫ η in (-1 : ℝ)..1,
      phi1D m.1 η * phi2D p.1 (gaussLegendreRefNodes Mdeg k) η := rfl

/-- Exact closed form `proj1Dto2DV p m k = (ω_k / 2) * proj2Dto1DV m k p`. -/
theorem proj1Dto2DV_eq {Mdeg : ℕ} (p : MultiIdx2D Mdeg) (m k : Fin (Mdeg + 1)) :
    proj1Dto2DV p m k = (gaussLegendreRefWeights Mdeg k / 2) * proj2Dto1DV m k p := by
  rw [proj1Dto2DV_def, proj2Dto1DV_def]; ring

/-- 1D projected initial coefficients along `ξ = ξ_k` for Problem $\mathcal{B}$:
`Q^{1D}_{(i, j, s, m, k)} = ∑ p, B^{2D→1D}_{(m, k, p)} Q_{(i, j, s, p)}`. -/
noncomputable def sldgCoeff1DV {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (m k : Fin (Mdeg + 1)) : ℝ :=
  ∑ p : MultiIdx2D Mdeg, proj2Dto1DV m k p * Q p

/-- Definitional equation for `sldgCoeff1DV`. -/
theorem sldgCoeff1DV_def {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (m k : Fin (Mdeg + 1)) :
    sldgCoeff1DV Q m k = ∑ p : MultiIdx2D Mdeg, proj2Dto1DV m k p * Q p := rfl

/-- Fin-indexed 1D shifted-integral projection for Problem $\mathcal{B}$ along `ξ = ξ_k` using
zero-extrapolation boundary conditions in velocity (cells shifted out of `0..Nv-1` vanish, which
is exact whenever the truncated distribution vanishes near `v_min, v_max`). -/
noncomputable def sldgLineProjV {Nv : ℕ} {Mdeg : ℕ}
    (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (Jshift : Fin (Mdeg + 1) → ℤ) (ν : Fin (Mdeg + 1) → ℝ)
    (j : Fin Nv) (m k : Fin (Mdeg + 1)) : ℝ :=
  let lookup : ℤ → Fin (Mdeg + 1) → ℝ := fun idx ℓ ↦
    if h : 0 ≤ idx ∧ idx < (Nv : ℤ) then
      sldgCoeff1DV (Q ⟨idx.toNat, by omega⟩) ℓ k
    else 0
  ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1), lookup ((j : ℤ) - 1 - Jshift k) ℓ *
      ∫ η in (-1 : ℝ)..(-1 + 2 * ν k), phi1D ℓ.1 (η + 2 - 2 * ν k) * phi1D m.1 η) +
    ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1), lookup ((j : ℤ) - Jshift k) ℓ *
      ∫ η in (-1 + 2 * ν k)..1, phi1D ℓ.1 (η - 2 * ν k) * phi1D m.1 η)

/-- Periodic-wrapped 1D shifted-integral projection for Problem $\mathcal{B}$ along `ξ = ξ_k`
(or exact interior update when support stays away from velocity boundaries). -/
noncomputable def sldgLineProjVPeriodic {Nv : ℕ} (hNv : 0 < Nv) {Mdeg : ℕ}
    (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (Jshift : Fin (Mdeg + 1) → ℤ) (ν : Fin (Mdeg + 1) → ℝ)
    (j : Fin Nv) (m k : Fin (Mdeg + 1)) : ℝ :=
  let jL := periodicWrap Nv hNv ((j : ℤ) - 1 - Jshift k)
  let jR := periodicWrap Nv hNv ((j : ℤ) - Jshift k)
  ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1), sldgCoeff1DV (Q jL) ℓ k *
      ∫ η in (-1 : ℝ)..(-1 + 2 * ν k), phi1D ℓ.1 (η + 2 - 2 * ν k) * phi1D m.1 η) +
    ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1), sldgCoeff1DV (Q jR) ℓ k *
      ∫ η in (-1 + 2 * ν k)..1, phi1D ℓ.1 (η - 2 * ν k) * phi1D m.1 η)

/-- Full Problem $\mathcal{B}$ SLDG velocity update for cell `(i, j)` of species `s` given
time-averaged electric field DG modes `Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ` and charge-to-mass
ratio `qm : ℝ`:
`Q^{n+1}_{(i, j, s, p)} = ∑_m ∑_k B^{1D→2D}_{(p, m, k)} Q^{1D,new}_{(i, j, s, m, k)}`. -/
noncomputable def sldgUpdateV {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) (p : MultiIdx2D Mdeg) : ℝ :=
  let accel : Fin (Mdeg + 1) → ℝ :=
    fun k ↦ qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)
  let Jshift : Fin (Mdeg + 1) → ℤ := fun k ↦ shiftInt (accel k) dt (M.dv s)
  let ν : Fin (Mdeg + 1) → ℝ := fun k ↦ shiftFrac (accel k) dt (M.dv s)
  ∑ m : Fin (Mdeg + 1), ∑ k : Fin (Mdeg + 1),
    proj1Dto2DV p m k * sldgLineProjV (Q i) Jshift ν j m k

/-- Definitional equation for `sldgUpdateV`. -/
theorem sldgUpdateV_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) (p : MultiIdx2D Mdeg) :
    sldgUpdateV M s Q Estar qm dt i j p =
      ∑ m : Fin (Mdeg + 1), ∑ k : Fin (Mdeg + 1),
        proj1Dto2DV p m k *
          sldgLineProjV (Q i)
            (fun k' ↦ shiftInt
              (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')) dt (M.dv s))
            (fun k' ↦ shiftFrac
              (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')) dt (M.dv s))
            j m k := rfl

/-- Periodic-velocity variant of the full Problem $\mathcal{B}$ SLDG update. -/
noncomputable def sldgUpdateVPeriodic {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) (p : MultiIdx2D Mdeg) : ℝ :=
  let accel : Fin (Mdeg + 1) → ℝ :=
    fun k ↦ qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)
  let Jshift : Fin (Mdeg + 1) → ℤ := fun k ↦ shiftInt (accel k) dt (M.dv s)
  let ν : Fin (Mdeg + 1) → ℝ := fun k ↦ shiftFrac (accel k) dt (M.dv s)
  ∑ m : Fin (Mdeg + 1), ∑ k : Fin (Mdeg + 1),
    proj1Dto2DV p m k * sldgLineProjVPeriodic M.hNv (Q i) Jshift ν j m k

/-- Definitional equation for `sldgUpdateVPeriodic`. -/
theorem sldgUpdateVPeriodic_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) (p : MultiIdx2D Mdeg) :
    sldgUpdateVPeriodic M s Q Estar qm dt i j p =
      ∑ m : Fin (Mdeg + 1), ∑ k : Fin (Mdeg + 1),
        proj1Dto2DV p m k *
          sldgLineProjVPeriodic M.hNv (Q i)
            (fun k' ↦ shiftInt
              (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')) dt (M.dv s))
            (fun k' ↦ shiftFrac
              (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')) dt (M.dv s))
            j m k := rfl

end SLDGOperators

/-! ### 4. Quadrature-Exact Line Reconstruction, Mean Identities, and Mass Conservation -/

section LineReconstructionAndConservation

/-- Evaluating the 1D slice projection `sldgCoeff1DX Q · k` in `φ^{1D}` equals the 2D polynomial
`dgCellEval Q ξ (η_k)`. -/
theorem sum_sldgCoeff1DX_mul_phi1D_eq {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ)
    (k : Fin (Mdeg + 1)) (ξ : ℝ) :
    ∑ ℓ : Fin (Mdeg + 1), sldgCoeff1DX Q ℓ k * phi1D ℓ.1 ξ =
      dgCellEval Q ξ (gaussLegendreRefNodes Mdeg k) := by
  simp only [sldgCoeff1DX_def, proj2Dto1DX_eq, Finset.sum_mul]
  rw [Finset.sum_comm, dgCellEval_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp1 : p.1.1 < Mdeg + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) p.2)
  have hsingle : (∑ ℓ : Fin (Mdeg + 1),
      (if ℓ.1 = p.1.1 then (1 : ℝ) else 0) * phi1D p.1.2 (gaussLegendreRefNodes Mdeg k) *
        Q p * phi1D ℓ.1 ξ) =
      Q p * (phi1D p.1.1 ξ * phi1D p.1.2 (gaussLegendreRefNodes Mdeg k)) := by
    rw [Finset.sum_eq_single ⟨p.1.1, hp1⟩]
    · simp; ring
    · intro ℓ _ hne
      have hne' : ℓ.1 ≠ p.1.1 := fun h ↦ hne (Fin.ext h)
      simp [hne']
    · intro hn
      exact absurd (Finset.mem_univ (⟨p.1.1, hp1⟩ : Fin (Mdeg + 1))) hn
  simpa only [phi2D_def] using hsingle

/-- Dual identity for velocity slicing: evaluating the 1D slice projection `sldgCoeff1DV Q · k`
in `φ^{1D}` equals `dgCellEval Q (ξ_k) η`. -/
theorem sum_sldgCoeff1DV_mul_phi1D_eq {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ)
    (k : Fin (Mdeg + 1)) (η : ℝ) :
    ∑ ℓ : Fin (Mdeg + 1), sldgCoeff1DV Q ℓ k * phi1D ℓ.1 η =
      dgCellEval Q (gaussLegendreRefNodes Mdeg k) η := by
  simp only [sldgCoeff1DV_def, proj2Dto1DV_eq, Finset.sum_mul]
  rw [Finset.sum_comm, dgCellEval_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp2 : p.1.2 < Mdeg + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) p.2)
  have hsingle : (∑ ℓ : Fin (Mdeg + 1),
      (if ℓ.1 = p.1.2 then (1 : ℝ) else 0) * phi1D p.1.1 (gaussLegendreRefNodes Mdeg k) *
        Q p * phi1D ℓ.1 η) =
      Q p * (phi1D p.1.1 (gaussLegendreRefNodes Mdeg k) * phi1D p.1.2 η) := by
    rw [Finset.sum_eq_single ⟨p.1.2, hp2⟩]
    · simp; ring
    · intro ℓ _ hne
      have hne' : ℓ.1 ≠ p.1.2 := fun h ↦ hne (Fin.ext h)
      simp [hne']
    · intro hn
      exact absurd (Finset.mem_univ (⟨p.1.2, hp2⟩ : Fin (Mdeg + 1))) hn
  simpa only [phi2D_def] using hsingle

private lemma continuous_sum_univ {α ι : Type*} [Fintype ι] [TopologicalSpace α]
    {f : ι → α → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuous_dgCellEval_xi {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (η : ℝ) :
    Continuous (fun ξ : ℝ ↦ dgCellEval Q ξ η) := by
  simp_rw [dgCellEval_def]
  exact continuous_sum_univ fun p ↦
    continuous_const.mul ((continuous_phi2D p.1).comp (continuous_id.prodMk continuous_const))

private lemma continuous_dgCellEval_eta {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (ξ : ℝ) :
    Continuous (fun η : ℝ ↦ dgCellEval Q ξ η) := by
  simp_rw [dgCellEval_def]
  exact continuous_sum_univ fun p ↦
    continuous_const.mul ((continuous_phi2D p.1).comp (continuous_const.prodMk continuous_id))

private lemma sum_phi1D_shifted_integral_eq {Mdeg : ℕ} (c : Fin (Mdeg + 1) → ℝ)
    (f : ℝ → ℝ) (hfun : ∀ u : ℝ, ∑ ℓ : Fin (Mdeg + 1), c ℓ * phi1D ℓ.1 u = f u)
    (a b shift : ℝ) :
    ∑ ℓ : Fin (Mdeg + 1), c ℓ * ∫ ξ in a..b, phi1D ℓ.1 (ξ + shift) =
      ∫ ξ in a..b, f (ξ + shift) := by
  have hsum := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
    (a := a) (b := b) (s := Finset.univ)
    (f := fun ℓ : Fin (Mdeg + 1) ↦ fun ξ : ℝ ↦ c ℓ * phi1D ℓ.1 (ξ + shift))
    fun ℓ _ ↦ (continuous_const.mul ((continuous_phi1D ℓ.1).comp
      (continuous_id.add continuous_const))).intervalIntegrable a b
  have hcongr : ∫ ξ in a..b, ∑ ℓ : Fin (Mdeg + 1), c ℓ * phi1D ℓ.1 (ξ + shift) =
      ∫ ξ in a..b, f (ξ + shift) :=
    intervalIntegral.integral_congr fun ξ _ ↦ hfun (ξ + shift)
  rw [← hcongr, hsum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ (intervalIntegral.integral_const_mul _ _).symm

private lemma two_piece_lineProj_zero_eq {Mdeg : ℕ} (c₀ c₁ : Fin (Mdeg + 1) → ℝ)
    (f₀ f₁ : ℝ → ℝ)
    (hc₀ : ∀ u : ℝ, ∑ ℓ : Fin (Mdeg + 1), c₀ ℓ * phi1D ℓ.1 u = f₀ u)
    (hc₁ : ∀ u : ℝ, ∑ ℓ : Fin (Mdeg + 1), c₁ ℓ * phi1D ℓ.1 u = f₁ u) (μ : ℝ) :
    ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
        c₀ ℓ * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), phi1D ℓ.1 (ξ + 2 - 2 * μ)) +
      ((1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
        c₁ ℓ * ∫ ξ in (-1 + 2 * μ)..1, phi1D ℓ.1 (ξ - 2 * μ)) =
      ((μ / 2) * ∫ α in (-1 : ℝ)..1, f₀ (1 + μ * (α - 1))) +
        (((1 - μ) / 2) * ∫ α in (-1 : ℝ)..1, f₁ (-μ + α * (1 - μ))) := by
  have hL_sum : (1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
      c₀ ℓ * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), phi1D ℓ.1 (ξ + 2 - 2 * μ) =
      (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), f₀ (ξ + 2 - 2 * μ) := by
    congr 1
    have h := sum_phi1D_shifted_integral_eq c₀ f₀ hc₀ (-1) (-1 + 2 * μ) (2 - 2 * μ)
    have harg : ∀ ξ : ℝ, ξ + (2 - 2 * μ) = ξ + 2 - 2 * μ := fun ξ ↦ by ring
    simp_rw [harg] at h
    exact h
  have hR_sum : (1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
      c₁ ℓ * ∫ ξ in (-1 + 2 * μ)..1, phi1D ℓ.1 (ξ - 2 * μ) =
      (1 / 2 : ℝ) * ∫ ξ in (-1 + 2 * μ)..1, f₁ (ξ - 2 * μ) := by
    congr 1
    have h := sum_phi1D_shifted_integral_eq c₁ f₁ hc₁ (-1 + 2 * μ) 1 (-2 * μ)
    have harg : ∀ ξ : ℝ, ξ + (-2 * μ) = ξ - 2 * μ := fun ξ ↦ by ring
    simp_rw [harg] at h
    exact h
  have hchL : ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), f₀ (ξ + 2 - 2 * μ) =
      μ * ∫ α in (-1 : ℝ)..1, f₀ (1 + μ * (α - 1)) := by
    by_cases hμ : μ = 0
    · simp [hμ]
    · have hch := intervalIntegral.integral_comp_mul_add
        (fun ξ ↦ f₀ (ξ + 2 - 2 * μ)) (a := (-1 : ℝ)) (b := 1) hμ (-1 + μ)
      have harg1 : μ * (-1) + (-1 + μ) = -1 := by ring
      have harg2 : μ * 1 + (-1 + μ) = -1 + 2 * μ := by ring
      have hargf : ∀ α : ℝ, (μ * α + (-1 + μ)) + 2 - 2 * μ = 1 + μ * (α - 1) := fun α ↦ by ring
      simp_rw [harg1, harg2, hargf, smul_eq_mul] at hch
      have hmul := congrArg (μ * ·) hch
      rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul] at hmul
      exact hmul.symm
  have hchR : ∫ ξ in (-1 + 2 * μ)..1, f₁ (ξ - 2 * μ) =
      (1 - μ) * ∫ α in (-1 : ℝ)..1, f₁ (-μ + α * (1 - μ)) := by
    by_cases hμ : 1 - μ = 0
    · have hμ1 : μ = 1 := by linarith
      rw [hμ1]
      norm_num
    · have hch := intervalIntegral.integral_comp_mul_add
        (fun ξ ↦ f₁ (ξ - 2 * μ)) (a := (-1 : ℝ)) (b := 1) hμ μ
      have harg1 : (1 - μ) * (-1) + μ = -1 + 2 * μ := by ring
      have harg2 : (1 - μ) * 1 + μ = 1 := by ring
      have hargf : ∀ α : ℝ, ((1 - μ) * α + μ) - 2 * μ = -μ + α * (1 - μ) := fun α ↦ by ring
      simp_rw [harg1, harg2, hargf, smul_eq_mul] at hch
      have hmul := congrArg ((1 - μ) * ·) hch
      rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul] at hmul
      exact hmul.symm
  have hL : (1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
        c₀ ℓ * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), phi1D ℓ.1 (ξ + 2 - 2 * μ) =
      (μ / 2) * ∫ α in (-1 : ℝ)..1, f₀ (1 + μ * (α - 1)) := by
    calc (1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
          c₀ ℓ * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), phi1D ℓ.1 (ξ + 2 - 2 * μ)
        = (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), f₀ (ξ + 2 - 2 * μ) := hL_sum
      _ = (1 / 2 : ℝ) * (μ * ∫ α in (-1 : ℝ)..1, f₀ (1 + μ * (α - 1))) := by rw [hchL]
      _ = (μ / 2) * ∫ α in (-1 : ℝ)..1, f₀ (1 + μ * (α - 1)) := by ring
  have hR : (1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
        c₁ ℓ * ∫ ξ in (-1 + 2 * μ)..1, phi1D ℓ.1 (ξ - 2 * μ) =
      ((1 - μ) / 2) * ∫ α in (-1 : ℝ)..1, f₁ (-μ + α * (1 - μ)) := by
    calc (1 / 2 : ℝ) * ∑ ℓ : Fin (Mdeg + 1),
          c₁ ℓ * ∫ ξ in (-1 + 2 * μ)..1, phi1D ℓ.1 (ξ - 2 * μ)
        = (1 / 2 : ℝ) * ∫ ξ in (-1 + 2 * μ)..1, f₁ (ξ - 2 * μ) := hR_sum
      _ = (1 / 2 : ℝ) * ((1 - μ) * ∫ α in (-1 : ℝ)..1, f₁ (-μ + α * (1 - μ))) := by rw [hchR]
      _ = ((1 - μ) / 2) * ∫ α in (-1 : ℝ)..1, f₁ (-μ + α * (1 - μ)) := by ring
  exact congrArg₂ (· + ·) hL hR

private lemma periodic_two_piece_sum_eq (N : ℕ) (hN : 0 < N) (g : Fin N → ℝ → ℝ)
    (hcont : ∀ i : Fin N, Continuous (g i)) (shift : ℤ) (μ : ℝ) :
    ∑ i : Fin N,
        (((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ),
            g (periodicWrap N hN ((i : ℤ) - 1 - shift)) (ξ + 2 - 2 * μ)) +
          ((1 / 2 : ℝ) * ∫ ξ in (-1 + 2 * μ)..1,
            g (periodicWrap N hN ((i : ℤ) - shift)) (ξ - 2 * μ))) =
      ∑ i : Fin N, (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, g i u := by
  have hsplit : ∑ i : Fin N,
        (((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ),
            g (periodicWrap N hN ((i : ℤ) - 1 - shift)) (ξ + 2 - 2 * μ)) +
          ((1 / 2 : ℝ) * ∫ ξ in (-1 + 2 * μ)..1,
            g (periodicWrap N hN ((i : ℤ) - shift)) (ξ - 2 * μ))) =
      (∑ i : Fin N, (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ),
            g (periodicWrap N hN ((i : ℤ) - 1 - shift)) (ξ + 2 - 2 * μ)) +
        (∑ i : Fin N, (1 / 2 : ℝ) * ∫ ξ in (-1 + 2 * μ)..1,
            g (periodicWrap N hN ((i : ℤ) - shift)) (ξ - 2 * μ)) := by
    rw [Finset.sum_add_distrib]
  rw [hsplit]
  have hbijL := periodicWrap_sub_bijective N hN (1 + shift)
  have hbijR := periodicWrap_sub_bijective N hN shift
  have hsumL : (∑ i : Fin N, (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ),
        g (periodicWrap N hN ((i : ℤ) - 1 - shift)) (ξ + 2 - 2 * μ)) =
      ∑ i : Fin N, (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), g i (ξ + 2 - 2 * μ) := by
    have harg : ∀ i : Fin N, (i : ℤ) - 1 - shift = (i : ℤ) - (1 + shift) := fun i ↦ by ring
    simp_rw [harg]
    exact Fintype.sum_bijective _ hbijL _ _ fun _ ↦ rfl
  have hsumR : (∑ i : Fin N, (1 / 2 : ℝ) * ∫ ξ in (-1 + 2 * μ)..1,
        g (periodicWrap N hN ((i : ℤ) - shift)) (ξ - 2 * μ)) =
      ∑ i : Fin N, (1 / 2 : ℝ) * ∫ ξ in (-1 + 2 * μ)..1, g i (ξ - 2 * μ) :=
    Fintype.sum_bijective _ hbijR _ _ fun _ ↦ rfl
  rw [hsumL, hsumR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift1 : ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ), g i (ξ + 2 - 2 * μ) =
      ∫ u in (1 - 2 * μ)..1, g i u := by
    have h := intervalIntegral.integral_comp_add_right (g i) (2 - 2 * μ)
      (a := (-1 : ℝ)) (b := -1 + 2 * μ)
    have ha : -1 + (2 - 2 * μ) = 1 - 2 * μ := by ring
    have hb : -1 + 2 * μ + (2 - 2 * μ) = 1 := by ring
    rw [ha, hb] at h
    simpa [add_sub_assoc] using h
  have hshift2 : ∫ ξ in (-1 + 2 * μ)..1, g i (ξ - 2 * μ) =
      ∫ u in (-1 : ℝ)..(1 - 2 * μ), g i u := by
    have h := intervalIntegral.integral_comp_sub_right (g i) (2 * μ) (a := -1 + 2 * μ) (b := 1)
    have ha : -1 + 2 * μ - 2 * μ = -1 := by ring
    rw [ha] at h
    exact h
  rw [hshift1, hshift2, ← mul_add, add_comm (∫ u in (1 - 2 * μ)..1, g i u)]
  rw [intervalIntegral.integral_add_adjacent_intervals
    ((hcont i).intervalIntegrable _ _) ((hcont i).intervalIntegrable _ _)]

/-- For `m = 0` (the 1D cell mean mode along `η = η_k`), `sldgLineProjX` reduces to the two-piece
affine-rescaled integral of `dgCellEval`. -/
theorem sldgLineProjX_zero_eq_mean_integral {Nx : ℕ} (hNx : 0 < Nx) {Mdeg : ℕ}
    (Q : Fin Nx → MultiIdx2D Mdeg → ℝ) (Ishift : Fin (Mdeg + 1) → ℤ) (μ : Fin (Mdeg + 1) → ℝ)
    (i : Fin Nx) (k : Fin (Mdeg + 1)) :
    let iL := periodicWrap Nx hNx ((i : ℤ) - 1 - Ishift k)
    let iR := periodicWrap Nx hNx ((i : ℤ) - Ishift k)
    let ηk := gaussLegendreRefNodes Mdeg k
    sldgLineProjX hNx Q Ishift μ i 0 k =
      ((μ k / 2) * ∫ α in (-1 : ℝ)..1, dgCellEval (Q iL) (1 + μ k * (α - 1)) ηk) +
        (((1 - μ k) / 2) *
          ∫ α in (-1 : ℝ)..1, dgCellEval (Q iR) (-μ k + α * (1 - μ k)) ηk) := by
  intro iL iR ηk
  rw [sldgLineProjX_def]
  simp only [Fin.val_zero, phi1D_zero, mul_one]
  exact two_piece_lineProj_zero_eq
    (fun ℓ ↦ sldgCoeff1DX (Q iL) ℓ k) (fun ℓ ↦ sldgCoeff1DX (Q iR) ℓ k)
    (fun u ↦ dgCellEval (Q iL) u ηk) (fun u ↦ dgCellEval (Q iR) u ηk)
    (sum_sldgCoeff1DX_mul_phi1D_eq (Q iL) k) (sum_sldgCoeff1DX_mul_phi1D_eq (Q iR) k) (μ k)

/-- Dual mean-integral reduction for `sldgLineProjVPeriodic` (`m = 0`). -/
theorem sldgLineProjVPeriodic_zero_eq_mean_integral {Nv : ℕ} (hNv : 0 < Nv) {Mdeg : ℕ}
    (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (Jshift : Fin (Mdeg + 1) → ℤ)
    (ν : Fin (Mdeg + 1) → ℝ) (j : Fin Nv) (k : Fin (Mdeg + 1)) :
    let jL := periodicWrap Nv hNv ((j : ℤ) - 1 - Jshift k)
    let jR := periodicWrap Nv hNv ((j : ℤ) - Jshift k)
    let ξk := gaussLegendreRefNodes Mdeg k
    sldgLineProjVPeriodic hNv Q Jshift ν j 0 k =
      ((ν k / 2) * ∫ α in (-1 : ℝ)..1, dgCellEval (Q jL) ξk (1 + ν k * (α - 1))) +
        (((1 - ν k) / 2) *
          ∫ α in (-1 : ℝ)..1, dgCellEval (Q jR) ξk (-ν k + α * (1 - ν k))) := by
  intro jL jR ξk
  rw [sldgLineProjVPeriodic]
  simp only [Fin.val_zero, phi1D_zero, mul_one]
  exact two_piece_lineProj_zero_eq
    (fun ℓ ↦ sldgCoeff1DV (Q jL) ℓ k) (fun ℓ ↦ sldgCoeff1DV (Q jR) ℓ k)
    (fun u ↦ dgCellEval (Q jL) ξk u) (fun u ↦ dgCellEval (Q jR) ξk u)
    (sum_sldgCoeff1DV_mul_phi1D_eq (Q jL) k) (sum_sldgCoeff1DV_mul_phi1D_eq (Q jR) k) (ν k)

private def zeroIdx2D (Mdeg : ℕ) : MultiIdx2D Mdeg := ⟨(0, 0), Nat.zero_le Mdeg⟩

/-- Cell-mean reconstruction for Problem $\mathcal{A}$:
`sldgUpdateX M s Q dt i j ⟨(0, 0), _⟩ = ∑ k, (ω_k / 2) * Q^{1D,new}_{(i, j, s, 0, k)}`. -/
theorem sldgUpdateX_zero_eq {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) :
    let vQuad : Fin (Mdeg + 1) → ℝ :=
      fun k ↦ M.vCenter s j + gaussLegendreRefNodes Mdeg k * (M.dv s / 2)
    let Ishift : Fin (Mdeg + 1) → ℤ := fun k ↦ shiftInt (vQuad k) dt M.dx
    let μ : Fin (Mdeg + 1) → ℝ := fun k ↦ shiftFrac (vQuad k) dt M.dx
    sldgUpdateX M s Q dt i j (⟨(0, 0), Nat.zero_le Mdeg⟩ : MultiIdx2D Mdeg) =
      ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
        sldgLineProjX M.hNx (fun i' ↦ Q i' j) Ishift μ i 0 k := by
  intro vQuad Ishift μ
  change sldgUpdateX M s Q dt i j (zeroIdx2D Mdeg) = _
  rw [sldgUpdateX_def]
  rw [Finset.sum_eq_single (0 : Fin (Mdeg + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [proj1Dto2DX_eq, proj2Dto1DX_eq]
    simp only [Fin.val_zero, zeroIdx2D, ↓reduceIte, phi1D_zero, mul_one]
    dsimp only [vQuad, Ishift, μ]
  · intro m _ hm0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hm_ne : m.1 ≠ 0 := fun h ↦ hm0 (Fin.ext h)
    rw [proj1Dto2DX_eq, proj2Dto1DX_eq]
    simp only [zeroIdx2D, hm_ne, ↓reduceIte, zero_mul, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin (Mdeg + 1))) h0

/-- Cell-mean reconstruction for Problem $\mathcal{B}$:
`sldgUpdateV M s Q Estar qm dt i j ⟨(0, 0), _⟩ = ∑ k, (ω_k / 2) * Q^{1D,new}_{(i, j, s, 0, k)}`. -/
theorem sldgUpdateV_zero_eq {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) :
    let accel : Fin (Mdeg + 1) → ℝ :=
      fun k ↦ qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)
    let Jshift : Fin (Mdeg + 1) → ℤ := fun k ↦ shiftInt (accel k) dt (M.dv s)
    let ν : Fin (Mdeg + 1) → ℝ := fun k ↦ shiftFrac (accel k) dt (M.dv s)
    sldgUpdateV M s Q Estar qm dt i j (⟨(0, 0), Nat.zero_le Mdeg⟩ : MultiIdx2D Mdeg) =
      ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
        sldgLineProjV (Q i) Jshift ν j 0 k := by
  intro accel Jshift ν
  change sldgUpdateV M s Q Estar qm dt i j (zeroIdx2D Mdeg) = _
  rw [sldgUpdateV_def]
  rw [Finset.sum_eq_single (0 : Fin (Mdeg + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [proj1Dto2DV_eq, proj2Dto1DV_eq]
    simp only [Fin.val_zero, zeroIdx2D, ↓reduceIte, phi1D_zero, mul_one]
    dsimp only [accel, Jshift, ν]
  · intro m _ hm0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hm_ne : m.1 ≠ 0 := fun h ↦ hm0 (Fin.ext h)
    rw [proj1Dto2DV_eq, proj2Dto1DV_eq]
    simp only [zeroIdx2D, hm_ne, ↓reduceIte, zero_mul, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin (Mdeg + 1))) h0

/-- Cell-mean reconstruction for periodic Problem $\mathcal{B}$:
`sldgUpdateVPeriodic M s Q Estar qm dt i j ⟨(0, 0), _⟩` equals the weighted sum of 1D means. -/
theorem sldgUpdateVPeriodic_zero_eq {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) :
    let accel : Fin (Mdeg + 1) → ℝ :=
      fun k ↦ qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)
    let Jshift : Fin (Mdeg + 1) → ℤ := fun k ↦ shiftInt (accel k) dt (M.dv s)
    let ν : Fin (Mdeg + 1) → ℝ := fun k ↦ shiftFrac (accel k) dt (M.dv s)
    sldgUpdateVPeriodic M s Q Estar qm dt i j (⟨(0, 0), Nat.zero_le Mdeg⟩ : MultiIdx2D Mdeg) =
      ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
        sldgLineProjVPeriodic M.hNv (Q i) Jshift ν j 0 k := by
  intro accel Jshift ν
  change sldgUpdateVPeriodic M s Q Estar qm dt i j (zeroIdx2D Mdeg) = _
  rw [sldgUpdateVPeriodic_def]
  rw [Finset.sum_eq_single (0 : Fin (Mdeg + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [proj1Dto2DV_eq, proj2Dto1DV_eq]
    simp only [Fin.val_zero, zeroIdx2D, ↓reduceIte, phi1D_zero, mul_one]
    dsimp only [accel, Jshift, ν]
  · intro m _ hm0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hm_ne : m.1 ≠ 0 := fun h ↦ hm0 (Fin.ext h)
    rw [proj1Dto2DV_eq, proj2Dto1DV_eq]
    simp only [zeroIdx2D, hm_ne, ↓reduceIte, zero_mul, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin (Mdeg + 1))) h0

private lemma sum_sldgCoeff1D_weighted_phi1D_eq {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) :
    ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
        ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgCellEval Q ξ (gaussLegendreRefNodes Mdeg k)) =
      Q (zeroIdx2D Mdeg) := by
  have hinner : ∀ η : ℝ,
      (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgCellEval Q ξ η =
        ∑ p : MultiIdx2D Mdeg, Q p * (if p.1.1 = 0 then 1 else 0) * phi1D p.1.2 η :=
    fun η ↦ integral_eta_phi1D_zero (Mdeg := Mdeg) Q η
  have hpoly_deg : ∀ p : MultiIdx2D Mdeg, (phi1DPoly p.1.2).natDegree ≤ 2 * Mdeg + 1 := fun p ↦ by
    rw [natDegree_phi1DPoly]
    have hp := p.2
    omega
  have hrew : (∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
      ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgCellEval Q ξ (gaussLegendreRefNodes Mdeg k))) =
      ∑ p : MultiIdx2D Mdeg, ∑ k : Fin (Mdeg + 1),
        (gaussLegendreRefWeights Mdeg k / 2) *
          (Q p * (if p.1.1 = 0 then 1 else 0) * phi1D p.1.2 (gaussLegendreRefNodes Mdeg k)) := by
    calc (∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
          ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgCellEval Q ξ (gaussLegendreRefNodes Mdeg k)))
        = ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
            ∑ p : MultiIdx2D Mdeg, Q p * (if p.1.1 = 0 then 1 else 0) *
              phi1D p.1.2 (gaussLegendreRefNodes Mdeg k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hinner]
      _ = ∑ k : Fin (Mdeg + 1), ∑ p : MultiIdx2D Mdeg,
            (gaussLegendreRefWeights Mdeg k / 2) *
              (Q p * (if p.1.1 = 0 then 1 else 0) *
                phi1D p.1.2 (gaussLegendreRefNodes Mdeg k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = _ := Finset.sum_comm
  rw [hrew, Finset.sum_eq_single (zeroIdx2D Mdeg)]
  · simp only [zeroIdx2D, phi1D_zero, ↓reduceIte, mul_one]
    have hsum := sum_gaussLegendreRefWeights Mdeg
    calc ∑ k : Fin (Mdeg + 1), gaussLegendreRefWeights Mdeg k / 2 * Q (zeroIdx2D Mdeg)
        = ((∑ k : Fin (Mdeg + 1), gaussLegendreRefWeights Mdeg k) / 2) * Q (zeroIdx2D Mdeg) := by
          rw [← Finset.sum_mul, Finset.sum_div]
      _ = (2 / 2) * Q (zeroIdx2D Mdeg) := by rw [hsum]
      _ = Q (zeroIdx2D Mdeg) := by norm_num
  · intro p _ hp0
    by_cases hp1 : p.1.1 = 0
    · have hp2_ne : p.1.2 ≠ 0 := by
        intro h
        apply hp0
        exact MultiIdx2D.ext (Prod.ext hp1 h)
      simp only [hp1, ↓reduceIte, mul_one]
      have hint : ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
          (Q p * phi1D p.1.2 (gaussLegendreRefNodes Mdeg k)) =
          Q p * ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
            (phi1DPoly p.1.2).eval (gaussLegendreRefNodes Mdeg k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [eval_phi1DPoly]; ring
      rw [hint, ← half_integral_eq_sum_gaussLegendreRefWeights Mdeg _ (hpoly_deg p)]
      have h0 : (1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, (phi1DPoly p.1.2).eval η = 0 := by
        have hor := phi1D_orthonormal p.1.2 0
        simp only [eval_phi1DPoly]
        simpa [phi1D_zero, mul_one, hp2_ne] using hor
      rw [h0, mul_zero]
    · simp [hp1]
  · intro hn
    exact absurd (Finset.mem_univ (zeroIdx2D Mdeg)) hn
where
  integral_eta_phi1D_zero {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (η : ℝ) :
      (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgCellEval Q ξ η =
        ∑ p : MultiIdx2D Mdeg, Q p * (if p.1.1 = 0 then 1 else 0) * phi1D p.1.2 η := by
    have hfun : (fun ξ : ℝ ↦ dgCellEval Q ξ η) =
        fun ξ ↦ ∑ p : MultiIdx2D Mdeg, (Q p * phi1D p.1.2 η) * (phi1D p.1.1 ξ * phi1D 0 ξ) := by
      ext ξ; simp only [dgCellEval_def, phi2D_def, phi1D_zero, mul_one]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hsum := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (a := (-1 : ℝ)) (b := 1) (s := Finset.univ)
      (f := fun p : MultiIdx2D Mdeg ↦ fun ξ : ℝ ↦
        (Q p * phi1D p.1.2 η) * (phi1D p.1.1 ξ * phi1D 0 ξ))
      fun p _ ↦ (continuous_const.mul ((continuous_phi1D p.1.1).mul
        (continuous_phi1D 0))).intervalIntegrable (-1) 1
    have hcongr : ∫ ξ in (-1 : ℝ)..1, dgCellEval Q ξ η =
        ∫ ξ in (-1 : ℝ)..1, ∑ p : MultiIdx2D Mdeg,
          (Q p * phi1D p.1.2 η) * (phi1D p.1.1 ξ * phi1D 0 ξ) :=
      intervalIntegral.integral_congr fun ξ _ ↦ congrFun hfun ξ
    rw [hcongr, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    calc (1 / 2 : ℝ) * (Q p * phi1D p.1.2 η * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ * phi1D 0 ξ)
        = Q p * ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ * phi1D 0 ξ) *
            phi1D p.1.2 η := by ring
      _ = Q p * (if p.1.1 = 0 then 1 else 0) * phi1D p.1.2 η := by rw [phi1D_orthonormal]

private lemma sldgLineProjX_zero_sum_eq {Nx : ℕ} (hNx : 0 < Nx) {Mdeg : ℕ}
    (Q : Fin Nx → MultiIdx2D Mdeg → ℝ) (Ishift : Fin (Mdeg + 1) → ℤ) (μ : Fin (Mdeg + 1) → ℝ)
    (k : Fin (Mdeg + 1)) :
    ∑ i : Fin Nx, sldgLineProjX hNx Q Ishift μ i 0 k =
      ∑ i : Fin Nx,
        (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgCellEval (Q i) ξ (gaussLegendreRefNodes Mdeg k) := by
  have hcell : ∀ i : Fin Nx,
      sldgLineProjX hNx Q Ishift μ i 0 k =
        ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..(-1 + 2 * μ k),
          dgCellEval (Q (periodicWrap Nx hNx ((i : ℤ) - 1 - Ishift k)))
            (ξ + 2 - 2 * μ k) (gaussLegendreRefNodes Mdeg k)) +
          ((1 / 2 : ℝ) * ∫ ξ in (-1 + 2 * μ k)..1,
            dgCellEval (Q (periodicWrap Nx hNx ((i : ℤ) - Ishift k)))
              (ξ - 2 * μ k) (gaussLegendreRefNodes Mdeg k)) := by
    intro i
    rw [sldgLineProjX_def]
    simp only [Fin.val_zero, phi1D_zero, mul_one]
    have hL := sum_phi1D_shifted_integral_eq
      (fun ℓ ↦ sldgCoeff1DX (Q (periodicWrap Nx hNx ((i : ℤ) - 1 - Ishift k))) ℓ k)
      (fun u ↦ dgCellEval (Q (periodicWrap Nx hNx ((i : ℤ) - 1 - Ishift k))) u
        (gaussLegendreRefNodes Mdeg k))
      (sum_sldgCoeff1DX_mul_phi1D_eq _ k) (-1) (-1 + 2 * μ k) (2 - 2 * μ k)
    have hR := sum_phi1D_shifted_integral_eq
      (fun ℓ ↦ sldgCoeff1DX (Q (periodicWrap Nx hNx ((i : ℤ) - Ishift k))) ℓ k)
      (fun u ↦ dgCellEval (Q (periodicWrap Nx hNx ((i : ℤ) - Ishift k))) u
        (gaussLegendreRefNodes Mdeg k))
      (sum_sldgCoeff1DX_mul_phi1D_eq _ k) (-1 + 2 * μ k) 1 (-2 * μ k)
    have hargL : ∀ ξ : ℝ, ξ + (2 - 2 * μ k) = ξ + 2 - 2 * μ k := fun ξ ↦ by ring
    have hargR : ∀ ξ : ℝ, ξ + (-2 * μ k) = ξ - 2 * μ k := fun ξ ↦ by ring
    simp_rw [hargL] at hL
    simp_rw [hargR] at hR
    exact congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) hL) (congrArg ((1 / 2 : ℝ) * ·) hR)
  rw [Finset.sum_congr rfl fun i _ ↦ hcell i]
  exact periodic_two_piece_sum_eq Nx hNx
    (fun i u ↦ dgCellEval (Q i) u (gaussLegendreRefNodes Mdeg k))
    (fun i ↦ continuous_dgCellEval_xi (Q i) (gaussLegendreRefNodes Mdeg k)) (Ishift k) (μ k)

/-- **Exact discrete mass conservation for Problem $\mathcal{A}$**: summing the cell average
over all `(i, j)` after `sldgUpdateX` equals the initial total mass `∑ i, ∑ j, Q i j ⟨(0, 0), _⟩`.
-/
theorem sldgUpdateX_totalMass_conserved {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt : ℝ) :
    ∑ i : Fin M.Nx, ∑ j : Fin M.Nv, sldgUpdateX M s Q dt i j ⟨(0, 0), Nat.zero_le Mdeg⟩ =
      ∑ i : Fin M.Nx, ∑ j : Fin M.Nv, Q i j ⟨(0, 0), Nat.zero_le Mdeg⟩ := by
  change ∑ i : Fin M.Nx, ∑ j : Fin M.Nv, sldgUpdateX M s Q dt i j (zeroIdx2D Mdeg) =
    ∑ i : Fin M.Nx, ∑ j : Fin M.Nv, Q i j (zeroIdx2D Mdeg)
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hup : (∑ i : Fin M.Nx, sldgUpdateX M s Q dt i j (zeroIdx2D Mdeg)) =
      ∑ i : Fin M.Nx, ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
        sldgLineProjX M.hNx (fun i' ↦ Q i' j)
          (fun k' ↦ shiftInt
            (M.vCenter s j + gaussLegendreRefNodes Mdeg k' * (M.dv s / 2)) dt M.dx)
          (fun k' ↦ shiftFrac
            (M.vCenter s j + gaussLegendreRefNodes Mdeg k' * (M.dv s / 2)) dt M.dx) i 0 k :=
    Finset.sum_congr rfl fun i _ ↦ sldgUpdateX_zero_eq M s Q dt i j
  rw [hup, Finset.sum_comm]
  have hinner : (∑ k : Fin (Mdeg + 1), ∑ i : Fin M.Nx, (gaussLegendreRefWeights Mdeg k / 2) *
        sldgLineProjX M.hNx (fun i' ↦ Q i' j)
          (fun k' ↦ shiftInt
            (M.vCenter s j + gaussLegendreRefNodes Mdeg k' * (M.dv s / 2)) dt M.dx)
          (fun k' ↦ shiftFrac
            (M.vCenter s j + gaussLegendreRefNodes Mdeg k' * (M.dv s / 2)) dt M.dx) i 0 k) =
      ∑ k : Fin (Mdeg + 1), ∑ i : Fin M.Nx, (gaussLegendreRefWeights Mdeg k / 2) *
        ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
          dgCellEval (Q i j) ξ (gaussLegendreRefNodes Mdeg k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, sldgLineProjX_zero_sum_eq, Finset.mul_sum]
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_sldgCoeff1D_weighted_phi1D_eq (Q i j)

private lemma sum_sldgCoeff1DV_weighted_phi1D_eq {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) :
    ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
        ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, dgCellEval Q (gaussLegendreRefNodes Mdeg k) η) =
      Q (zeroIdx2D Mdeg) := by
  have hinner : ∀ ξ : ℝ,
      (1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, dgCellEval Q ξ η =
        ∑ p : MultiIdx2D Mdeg, Q p * (if p.1.2 = 0 then 1 else 0) * phi1D p.1.1 ξ :=
    fun ξ ↦ integral_xi_phi1D_zero (Mdeg := Mdeg) Q ξ
  have hpoly_deg : ∀ p : MultiIdx2D Mdeg, (phi1DPoly p.1.1).natDegree ≤ 2 * Mdeg + 1 := fun p ↦ by
    rw [natDegree_phi1DPoly]
    have hp := p.2
    omega
  have hrew : (∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
      ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, dgCellEval Q (gaussLegendreRefNodes Mdeg k) η)) =
      ∑ p : MultiIdx2D Mdeg, ∑ k : Fin (Mdeg + 1),
        (gaussLegendreRefWeights Mdeg k / 2) *
          (Q p * (if p.1.2 = 0 then 1 else 0) * phi1D p.1.1 (gaussLegendreRefNodes Mdeg k)) := by
    calc (∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
          ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, dgCellEval Q (gaussLegendreRefNodes Mdeg k) η))
        = ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
            ∑ p : MultiIdx2D Mdeg, Q p * (if p.1.2 = 0 then 1 else 0) *
              phi1D p.1.1 (gaussLegendreRefNodes Mdeg k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hinner]
      _ = ∑ k : Fin (Mdeg + 1), ∑ p : MultiIdx2D Mdeg,
            (gaussLegendreRefWeights Mdeg k / 2) *
              (Q p * (if p.1.2 = 0 then 1 else 0) *
                phi1D p.1.1 (gaussLegendreRefNodes Mdeg k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = _ := Finset.sum_comm
  rw [hrew, Finset.sum_eq_single (zeroIdx2D Mdeg)]
  · simp only [zeroIdx2D, phi1D_zero, ↓reduceIte, mul_one]
    have hsum := sum_gaussLegendreRefWeights Mdeg
    calc ∑ k : Fin (Mdeg + 1), gaussLegendreRefWeights Mdeg k / 2 * Q (zeroIdx2D Mdeg)
        = ((∑ k : Fin (Mdeg + 1), gaussLegendreRefWeights Mdeg k) / 2) * Q (zeroIdx2D Mdeg) := by
          rw [← Finset.sum_mul, Finset.sum_div]
      _ = (2 / 2) * Q (zeroIdx2D Mdeg) := by rw [hsum]
      _ = Q (zeroIdx2D Mdeg) := by norm_num
  · intro p _ hp0
    by_cases hp2 : p.1.2 = 0
    · have hp1_ne : p.1.1 ≠ 0 := by
        intro h
        apply hp0
        exact MultiIdx2D.ext (Prod.ext h hp2)
      simp only [hp2, ↓reduceIte, mul_one]
      have hint : ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
          (Q p * phi1D p.1.1 (gaussLegendreRefNodes Mdeg k)) =
          Q p * ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
            (phi1DPoly p.1.1).eval (gaussLegendreRefNodes Mdeg k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [eval_phi1DPoly]; ring
      rw [hint, ← half_integral_eq_sum_gaussLegendreRefWeights Mdeg _ (hpoly_deg p)]
      have h0 : (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (phi1DPoly p.1.1).eval ξ = 0 := by
        have hor := phi1D_orthonormal p.1.1 0
        simpa [phi1D_zero, mul_one, hp1_ne] using hor
      rw [h0, mul_zero]
    · simp [hp2]
  · intro hn
    exact absurd (Finset.mem_univ (zeroIdx2D Mdeg)) hn
where
  integral_xi_phi1D_zero {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (ξ : ℝ) :
      (1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, dgCellEval Q ξ η =
        ∑ p : MultiIdx2D Mdeg, Q p * (if p.1.2 = 0 then 1 else 0) * phi1D p.1.1 ξ := by
    have hfun : (fun η : ℝ ↦ dgCellEval Q ξ η) =
        fun η ↦ ∑ p : MultiIdx2D Mdeg, (Q p * phi1D p.1.1 ξ) * (phi1D p.1.2 η * phi1D 0 η) := by
      ext η; simp only [dgCellEval_def, phi2D_def, phi1D_zero, mul_one]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hsum := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (a := (-1 : ℝ)) (b := 1) (s := Finset.univ)
      (f := fun p : MultiIdx2D Mdeg ↦ fun η : ℝ ↦
        (Q p * phi1D p.1.1 ξ) * (phi1D p.1.2 η * phi1D 0 η))
      fun p _ ↦ (continuous_const.mul ((continuous_phi1D p.1.2).mul
        (continuous_phi1D 0))).intervalIntegrable (-1) 1
    have hcongr : ∫ η in (-1 : ℝ)..1, dgCellEval Q ξ η =
        ∫ η in (-1 : ℝ)..1, ∑ p : MultiIdx2D Mdeg,
          (Q p * phi1D p.1.1 ξ) * (phi1D p.1.2 η * phi1D 0 η) :=
      intervalIntegral.integral_congr fun η _ ↦ congrFun hfun η
    rw [hcongr, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    calc (1 / 2 : ℝ) * (Q p * phi1D p.1.1 ξ * ∫ η in (-1 : ℝ)..1, phi1D p.1.2 η * phi1D 0 η)
        = Q p * ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, phi1D p.1.2 η * phi1D 0 η) *
            phi1D p.1.1 ξ := by ring
      _ = Q p * (if p.1.2 = 0 then 1 else 0) * phi1D p.1.1 ξ := by rw [phi1D_orthonormal]

private lemma sldgLineProjVPeriodic_zero_sum_eq {Nv : ℕ} (hNv : 0 < Nv) {Mdeg : ℕ}
    (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (Jshift : Fin (Mdeg + 1) → ℤ)
    (ν : Fin (Mdeg + 1) → ℝ) (k : Fin (Mdeg + 1)) :
    ∑ j : Fin Nv, sldgLineProjVPeriodic hNv Q Jshift ν j 0 k =
      ∑ j : Fin Nv,
        (1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, dgCellEval (Q j) (gaussLegendreRefNodes Mdeg k) η := by
  have hcell : ∀ j : Fin Nv,
      sldgLineProjVPeriodic hNv Q Jshift ν j 0 k =
        ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..(-1 + 2 * ν k),
          dgCellEval (Q (periodicWrap Nv hNv ((j : ℤ) - 1 - Jshift k)))
            (gaussLegendreRefNodes Mdeg k) (η + 2 - 2 * ν k)) +
          ((1 / 2 : ℝ) * ∫ η in (-1 + 2 * ν k)..1,
            dgCellEval (Q (periodicWrap Nv hNv ((j : ℤ) - Jshift k)))
              (gaussLegendreRefNodes Mdeg k) (η - 2 * ν k)) := by
    intro j
    rw [sldgLineProjVPeriodic]
    simp only [Fin.val_zero, phi1D_zero, mul_one]
    have hL := sum_phi1D_shifted_integral_eq
      (fun ℓ ↦ sldgCoeff1DV (Q (periodicWrap Nv hNv ((j : ℤ) - 1 - Jshift k))) ℓ k)
      (fun u ↦ dgCellEval (Q (periodicWrap Nv hNv ((j : ℤ) - 1 - Jshift k)))
        (gaussLegendreRefNodes Mdeg k) u)
      (sum_sldgCoeff1DV_mul_phi1D_eq _ k) (-1) (-1 + 2 * ν k) (2 - 2 * ν k)
    have hR := sum_phi1D_shifted_integral_eq
      (fun ℓ ↦ sldgCoeff1DV (Q (periodicWrap Nv hNv ((j : ℤ) - Jshift k))) ℓ k)
      (fun u ↦ dgCellEval (Q (periodicWrap Nv hNv ((j : ℤ) - Jshift k)))
        (gaussLegendreRefNodes Mdeg k) u)
      (sum_sldgCoeff1DV_mul_phi1D_eq _ k) (-1 + 2 * ν k) 1 (-2 * ν k)
    have hargL : ∀ η : ℝ, η + (2 - 2 * ν k) = η + 2 - 2 * ν k := fun η ↦ by ring
    have hargR : ∀ η : ℝ, η + (-2 * ν k) = η - 2 * ν k := fun η ↦ by ring
    simp_rw [hargL] at hL
    simp_rw [hargR] at hR
    exact congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) hL) (congrArg ((1 / 2 : ℝ) * ·) hR)
  rw [Finset.sum_congr rfl fun j _ ↦ hcell j]
  exact periodic_two_piece_sum_eq Nv hNv
    (fun j u ↦ dgCellEval (Q j) (gaussLegendreRefNodes Mdeg k) u)
    (fun j ↦ continuous_dgCellEval_eta (Q j) (gaussLegendreRefNodes Mdeg k)) (Jshift k) (ν k)

/-- **Exact discrete mass conservation for periodic Problem $\mathcal{B}$**: summing the cell
average over all `(i, j)` after `sldgUpdateVPeriodic` equals the initial total mass
`∑ i, ∑ j, Q i j ⟨(0, 0), _⟩`. -/
theorem sldgUpdateVPeriodic_totalMass_conserved {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    {Mdeg : ℕ} (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ) :
    ∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
        sldgUpdateVPeriodic M s Q Estar qm dt i j ⟨(0, 0), Nat.zero_le Mdeg⟩ =
      ∑ i : Fin M.Nx, ∑ j : Fin M.Nv, Q i j ⟨(0, 0), Nat.zero_le Mdeg⟩ := by
  change ∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
      sldgUpdateVPeriodic M s Q Estar qm dt i j (zeroIdx2D Mdeg) =
    ∑ i : Fin M.Nx, ∑ j : Fin M.Nv, Q i j (zeroIdx2D Mdeg)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hup : (∑ j : Fin M.Nv, sldgUpdateVPeriodic M s Q Estar qm dt i j (zeroIdx2D Mdeg)) =
      ∑ j : Fin M.Nv, ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) *
        sldgLineProjVPeriodic M.hNv (Q i)
          (fun k' ↦ shiftInt
            (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')) dt (M.dv s))
          (fun k' ↦ shiftFrac
            (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')) dt (M.dv s)) j 0 k :=
    Finset.sum_congr rfl fun j _ ↦ sldgUpdateVPeriodic_zero_eq M s Q Estar qm dt i j
  rw [hup, Finset.sum_comm]
  have hinner : (∑ k : Fin (Mdeg + 1), ∑ j : Fin M.Nv, (gaussLegendreRefWeights Mdeg k / 2) *
        sldgLineProjVPeriodic M.hNv (Q i)
          (fun k' ↦ shiftInt
            (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')) dt (M.dv s))
          (fun k' ↦ shiftFrac
            (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')) dt (M.dv s)) j 0 k) =
      ∑ k : Fin (Mdeg + 1), ∑ j : Fin M.Nv, (gaussLegendreRefWeights Mdeg k / 2) *
        ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1,
          dgCellEval (Q i j) (gaussLegendreRefNodes Mdeg k) η) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, sldgLineProjVPeriodic_zero_sum_eq, Finset.mul_sum]
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sum_sldgCoeff1DV_weighted_phi1D_eq (Q i j)

end LineReconstructionAndConservation

/-! ### 5. Non-Degenerate Shift Decomposition & Mass Conservation Witnesses -/

section Witnesses

/-- Non-degenerate shift decomposition witness: for `c * dt / h = 7.215`, `shiftInt = 7` and
`shiftFrac = 0.215`; for `c * dt / h = -7.215`, `shiftInt = -8` and `shiftFrac = 0.785`. -/
theorem exists_sldg_shift_examples_witness :
    (shiftInt 7.215 1 1 = 7 ∧ shiftFrac 7.215 1 1 = 0.215) ∧
      (shiftInt (-7.215) 1 1 = -8 ∧ shiftFrac (-7.215) 1 1 = 0.785) := by
  have h1 : shiftInt 7.215 1 1 = 7 := by
    rw [shiftInt_def, mul_one, div_one]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : shiftInt (-7.215) 1 1 = -8 := by
    rw [shiftInt_def, mul_one, div_one]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
  · rw [shiftFrac_def, h1]; norm_num
  · rw [shiftFrac_def, h2]; norm_num

/-- **Non-degenerate cubic SLDG conservation witness**: on `twoSpeciesWitnessMesh` (`dx = 2`,
`dv = 6`, `Nv = 2`, `Nx = 2`), running `sldgUpdateX` at `dt = 0.5` preserves the nonzero total cell
mass `12` (`3` per cell across `2 × 2` cells) even with active cubic spatial and velocity modes. -/
theorem exists_sldg_cubic_mass_conservation_witness :
    let M := twoSpeciesWitnessMesh
    let Q : Fin M.Nx → Fin M.Nv → MultiIdx2D 3 → ℝ :=
      fun _ _ p ↦
        if p = basisIdx3Equiv 0 then 3
        else if p = basisIdx3Equiv 1 then 1
        else if p = basisIdx3Equiv 2 then -0.5
        else 0
    (∑ i : Fin M.Nx, ∑ j : Fin M.Nv, Q i j ⟨(0, 0), Nat.zero_le 3⟩) = 12 ∧
      (∑ i : Fin M.Nx, ∑ j : Fin M.Nv, sldgUpdateX M 0 Q 0.5 i j ⟨(0, 0), Nat.zero_le 3⟩) = 12 := by
  intro M Q
  have hcon := sldgUpdateX_totalMass_conserved M 0 Q 0.5
  have hinit : (∑ i : Fin M.Nx, ∑ j : Fin M.Nv, Q i j ⟨(0, 0), Nat.zero_le 3⟩) = 12 := by
    have hNx : M.Nx = 2 := rfl
    have hNv : M.Nv = 2 := rfl
    have h0 : (⟨(0, 0), Nat.zero_le 3⟩ : MultiIdx2D 3) = basisIdx3Equiv 0 := rfl
    simp_rw [h0]
    simp only [Q, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [hNx, hNv]
  exact ⟨hinit, hcon.trans hinit⟩

end Witnesses

end Papers.arxiv_2609_32206

end
