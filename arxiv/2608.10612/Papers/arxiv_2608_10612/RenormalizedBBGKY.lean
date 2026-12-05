module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.LiouvilleBalance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Renormalized Particle Distributions and the Finite-N Mass BBGKY Hierarchy

Formalization of Section 2.1 (`(2.1)`–`(2.2)`) of *Morrey's Derivation of Hydrodynamics from
Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».pMarginal`, `Papers.«arxiv-2608.10612».isSymmetricParticles_pMarginal`,
  `Papers.«arxiv-2608.10612».bbgky_p_hierarchy`, `Papers.«arxiv-2608.10612».bbgkyPPrintedRHS`,
  `Papers.«arxiv-2608.10612».errata_2_2_counterexample`: renormalized mass distribution `(2.1)`,
  repaired hierarchy `(2.2)`, and counterexample to the undifferentiated printed RHS.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - `(2.1)`–`(2.2)` (lines 441–469): `pMarginal`, `bbgky_p_hierarchy`, `bbgkyPPrintedRHS`,
    `errata_2_2_counterexample`.

## Formalization notes

* Equation `(2.2)` (line 465) omits `∂_{u_j^α}` on `p_{N, l+1}` (`errata_2_2_counterexample`).
  See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3MB : SigmaFinite (volume : Measure Space3) := inferInstance

local instance instSigmaFiniteConfig3MB (N : ℕ) :
    SigmaFinite (volume : Measure (Config3 N)) := inferInstance

/-! ### 1. Renormalized Mass Distribution `(2.1)` and Hierarchy `(2.2)` -/

/-- Renormalized `l`-particle mass distribution
`p_{Nl} = (m_N^l * N! / (N - l)!) * π_{Nl}` `(2.1)`. -/
def pMarginal {N l : ℕ} (hlN : l ≤ N) (mN : ℝ) (pi_t : Phase3 N → ℝ) (p : Phase3 l) : ℝ :=
  (mN ^ l * (Nat.factorial N : ℝ) / (Nat.factorial (N - l) : ℝ)) * piMarginal hlN pi_t p

theorem pMarginal_def {N l : ℕ} (hlN : l ≤ N) (mN : ℝ) (pi_t : Phase3 N → ℝ) (p : Phase3 l) :
    pMarginal hlN mN pi_t p =
      (mN ^ l * (Nat.factorial N : ℝ) / (Nat.factorial (N - l) : ℝ)) * piMarginal hlN pi_t p := by
  unfold pMarginal; rfl

/-- Particle-exchange symmetry passes from `pi_t` to `pMarginal hlN mN pi_t`. -/
theorem isSymmetricParticles_pMarginal {N l : ℕ} (hlN : l ≤ N) (mN : ℝ) {pi_t : Phase3 N → ℝ}
    (hsym : IsSymmetricParticles pi_t) :
    IsSymmetricParticles (pMarginal hlN mN pi_t) := fun σ p ↦ by
  simp only [pMarginal_def, isSymmetricParticles_piMarginal hlN hsym σ p]

private lemma fderiv_const_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) :
    fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦
        hf (by simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

private lemma deriv_const_mul_real (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun τ ↦ c * f τ) t = c * deriv f t := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f t
    · exact (hf.hasDerivAt.const_mul c).deriv
    · have hcf : ¬ DifferentiableAt ℝ (fun τ ↦ c * f τ) t := fun h ↦
        hf (by simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.const_mul c⁻¹)
      rw [deriv_zero_of_not_differentiableAt hcf, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma liouvilleOp_const_mul {l : ℕ} (K ε c : ℝ) (Φ' : ℝ → ℝ) (g : Phase3 l → ℝ)
    (p : Phase3 l) :
    liouvilleOp K ε Φ' (fun q ↦ c * g q) p = c * liouvilleOp K ε Φ' g p := by
  simp only [liouvilleOp_def, fderiv_const_mul_real, smul_apply, smul_eq_mul,
    ← Finset.mul_sum, mul_add]

/-- BBGKY hierarchy `(2.2)` for the renormalized mass distribution `pMarginal` under Morrey's
scaling `m_N = D * ε ^ 3` (`D ≠ 0`, `ε ≠ 0`), repairing `(2.2)`'s omitted `∂_{u_j^α}`. -/
theorem bbgky_p_hierarchy {N l : ℕ} (hl : l < N) {I : Set ℝ} {D K ε mN : ℝ} {Φ' : ℝ → ℝ}
    (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : ε ≠ 0)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t))
    (p : Phase3 l)
    (hInt_pi : Integrable
      (fun rest : Phase3 (N - l) ↦ pi t (joinPhase (le_of_lt hl) p rest)) volume)
    (hMeas_d : AEStronglyMeasurable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 l ↦ pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest)) (t, p))
      volume)
    {bound : Phase3 (N - l) → ℝ} (hb_int : Integrable bound volume)
    (hb : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, p) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 l ↦ pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤
        bound rest)
    (hInt_tail_x : ∀ m : Fin (N - l), Integrable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun r' ↦ pi t (joinPhase (le_of_lt hl) p (r', rest.2))) rest.1
        (Pi.single m (rest.2 m))) volume)
    (hInt_tail_u : ∀ m : Fin (N - l), Integrable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun w ↦ pi t (joinPhase (le_of_lt hl) p (rest.1, w))) rest.2
        (Pi.single m (pairForce K ε Φ' (joinPhase (le_of_lt hl) p rest).1
          ⟨l + m.1, by omega⟩))) volume)
    (hInt_cross : ∀ (j : Fin l) (α : Fin 3), Integrable (fun rest : Phase3 (N - l) ↦
      (K / ε) * (Φ' (‖p.1 j - rest.1 ⟨0, by omega⟩‖ / ε) / ‖p.1 j - rest.1 ⟨0, by omega⟩‖) *
        (rest.1 ⟨0, by omega⟩ α - p.1 j α) *
        fderiv ℝ (fun v ↦ pi t (joinPhase (le_of_lt hl) (p.1, v) rest)) p.2
          (Pi.single j (EuclideanSpace.single α (1 : ℝ)))) volume) :
    deriv (fun τ ↦ pMarginal (le_of_lt hl) mN (pi τ) p) t +
        liouvilleOp K ε Φ' (pMarginal (le_of_lt hl) mN (pi t)) p =
      -(K / (D * ε ^ 4)) * ∫ yw : Space3 × Space3,
        ∑ j : Fin l, ∑ α : Fin 3,
          Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
            fderiv ℝ (fun v ↦ pMarginal hl mN (pi t) (appendParticle (p.1, v) yw)) p.2
              (Pi.single j (EuclideanSpace.single α (1 : ℝ))) := by
  have hpi_eq := bbgky_pi_hierarchy hl hpi hr hI hsym p hInt_pi hMeas_d hb_int hb
    hInt_tail_x hInt_tail_u hInt_cross
  let C_l : ℝ := mN ^ l * (Nat.factorial N : ℝ) / (Nat.factorial (N - l) : ℝ)
  let C_succ : ℝ := mN ^ (l + 1) * (Nat.factorial N : ℝ) / (Nat.factorial (N - (l + 1)) : ℝ)
  have hfac_sub : N - l = (N - (l + 1)) + 1 := by omega
  have hfac_ne : (Nat.factorial (N - (l + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub_ne : ((N - l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC_rel : C_succ = mN * ((N - l : ℕ) : ℝ) * C_l := by
    dsimp [C_l, C_succ]
    rw [hfac_sub, Nat.factorial_succ, Nat.cast_mul, ← hfac_sub, pow_succ]
    field_simp [hfac_ne, hsub_ne]
  simp only [pMarginal_def]
  change deriv (fun τ ↦ C_l * piMarginal (le_of_lt hl) (pi τ) p) t +
      liouvilleOp K ε Φ' (fun q ↦ C_l * piMarginal (le_of_lt hl) (pi t) q) p =
    -(K / (D * ε ^ 4)) * ∫ yw : Space3 × Space3, ∑ j : Fin l, ∑ α : Fin 3,
      Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
        fderiv ℝ (fun v ↦ C_succ * piMarginal hl (pi t) (appendParticle (p.1, v) yw)) p.2
          (Pi.single j (EuclideanSpace.single α (1 : ℝ)))
  rw [deriv_const_mul_real, liouvilleOp_const_mul, ← mul_add, hpi_eq]
  simp_rw [fderiv_const_mul_real, smul_apply, smul_eq_mul]
  have hpull : ∀ yw : Space3 × Space3,
      (∑ j : Fin l, ∑ α : Fin 3,
        Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
          (C_succ * fderiv ℝ (fun v ↦ piMarginal hl (pi t) (appendParticle (p.1, v) yw)) p.2
            (Pi.single j (EuclideanSpace.single α (1 : ℝ))))) =
      C_succ * ∑ j : Fin l, ∑ α : Fin 3,
        Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
          fderiv ℝ (fun v ↦ piMarginal hl (pi t) (appendParticle (p.1, v) yw)) p.2
            (Pi.single j (EuclideanSpace.single α (1 : ℝ))) := fun yw ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hpull, integral_const_mul, hC_rel, hmN]
  have hDε4 : D * ε ^ 4 ≠ 0 := mul_ne_zero hD (pow_ne_zero 4 hε)
  field_simp [hε, hD, hDε4]

/-! ### 1b. Counterexample to the Printed Undifferentiated RHS of `(2.2)` -/

private def boltzmannW (z : Space3) : ℝ :=
  if z = 0 then 0 else Real.exp (- ((‖z‖ ^ 4)⁻¹))

private lemma boltzmannW_neg (z : Space3) : boltzmannW (-z) = boltzmannW z := by
  simp [boltzmannW, neg_eq_zero, norm_neg]

private lemma boltzmannW_nonneg (z : Space3) : 0 ≤ boltzmannW z := by
  by_cases hz : z = 0 <;> simp [boltzmannW, hz, Real.exp_nonneg]

private lemma boltzmannW_le_one (z : Space3) : boltzmannW z ≤ 1 := by
  by_cases hz : z = 0
  · simp [boltzmannW, hz]
  · simp only [boltzmannW, hz, ↓reduceIte, Real.exp_le_one_iff, Left.neg_nonpos_iff]; positivity

private lemma boltzmannW_le_four_norm_pow_eight (z : Space3) :
    boltzmannW z ≤ 4 * ‖z‖ ^ 8 := by
  by_cases hz : z = 0
  · simp [boltzmannW, hz]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp only [boltzmannW, hz, ↓reduceIte]
    let u : ℝ := (‖z‖ ^ 4)⁻¹ / 2
    have h1 : u ≤ Real.exp u := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
    have h2 : (4 * ‖z‖ ^ 8)⁻¹ ≤ Real.exp ((‖z‖ ^ 4)⁻¹) :=
      calc (4 * ‖z‖ ^ 8)⁻¹ = u * u := by dsimp [u]; field_simp [hn.ne']; ring
        _ ≤ Real.exp u * Real.exp u := mul_le_mul h1 h1 (by positivity) (Real.exp_nonneg u)
        _ = Real.exp ((‖z‖ ^ 4)⁻¹) := by rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _) (by positivity)).mpr h2

private def boltzmannWDeriv (z : Space3) : Space3 →L[ℝ] ℝ :=
  if z = 0 then 0 else (4 * (‖z‖ ^ 6)⁻¹ * boltzmannW z) • innerSL ℝ z

private lemma hasFDerivAt_boltzmannW (z : Space3) :
    HasFDerivAt boltzmannW (boltzmannWDeriv z) z := by
  by_cases hz : z = 0
  · subst hz; simp only [boltzmannWDeriv, ↓reduceIte]; rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hc : Continuous (fun h : Space3 ↦ (4 : ℝ) * ‖h‖ ^ 7) := by fun_prop
    have hlim : Tendsto (fun h : Space3 ↦ (4 : ℝ) * ‖h‖ ^ 7) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with h hh
    simp only [zero_add, show boltzmannW 0 = 0 by simp [boltzmannW], sub_zero, zero_apply,
      Real.norm_eq_abs, abs_of_nonneg (boltzmannW_nonneg h)]
    calc boltzmannW h ≤ 4 * ‖h‖ ^ 8 := boltzmannW_le_four_norm_pow_eight h
      _ = ((4 : ℝ) * ‖h‖ ^ 7) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h4_ne : (‖z‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hn.ne')
    have hd_sq : HasFDerivAt (fun y : Space3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.congr_fderiv (by ext w; simp [two_smul])
    have hd_pow4 : HasFDerivAt (fun y : Space3 ↦ (‖y‖ ^ 2) ^ 2)
        ((4 * ‖z‖ ^ 2) • innerSL ℝ z) z := by
      have h0 := (hasDerivAt_pow 2 (‖z‖ ^ 2)).comp_hasFDerivAt z hd_sq
      exact h0.congr_fderiv (by
        ext w; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
    have hd_inv : HasFDerivAt (fun y : Space3 ↦ -(((‖y‖ ^ 2) ^ 2)⁻¹))
        ((4 * (‖z‖ ^ 6)⁻¹) • innerSL ℝ z) z := by
      have h0 := ((hasDerivAt_inv h4_ne).comp_hasFDerivAt z hd_pow4).neg
      exact h0.congr_fderiv (by
        ext w; simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
        field_simp [hn.ne'])
    have hd_exp := (Real.hasDerivAt_exp (-(((‖z‖ ^ 2) ^ 2)⁻¹))).comp_hasFDerivAt z hd_inv
    have hev : (fun y : Space3 ↦ Real.exp (-(((‖y‖ ^ 2) ^ 2)⁻¹))) =ᶠ[𝓝 z] boltzmannW := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      simp only [boltzmannW, hy, ↓reduceIte]; congr 2; ring
    refine (hd_exp.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
    ext w; simp only [boltzmannWDeriv, hz, ↓reduceIte, boltzmannW, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [show (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 by ring]; ring

private lemma continuous_boltzmannW : Continuous boltzmannW :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_boltzmannW z).continuousAt

private lemma integrable_exp_neg_mul_norm_sq_space3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Space3 ↦ Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have hdom : Integrable (fun x : Space3 ↦ Real.exp a * Real.exp (-(2 * a * ‖x‖))) volume :=
    (TauCeti.integrable_exp_neg_mul_norm volume (by positivity : 0 < 2 * a)).const_mul (Real.exp a)
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - 1)])

private lemma integral_pos_of_cont_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {f : E → ℝ}
    (hcont : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hint : Integrable f volume)
    {x₀ : E} (hpos : 0 < f x₀) : 0 < ∫ x, f x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (f x₀ / 2) (half_pos hpos)
  have hle_on : ∀ x ∈ ball x₀ δ, f x₀ / 2 ≤ f x := fun x hx ↦ by
    linarith [abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hball hx)]
  have hball_pos : 0 < (volume : Measure E) (ball x₀ δ) := Metric.measure_ball_pos volume x₀ hδ
  have hball_lt_top : (volume : Measure E) (ball x₀ δ) < ⊤ := measure_ball_lt_top
  have hset_pos : 0 < ∫ x in ball x₀ δ, f x :=
    calc 0 < (volume.real (ball x₀ δ)) * (f x₀ / 2) :=
          mul_pos (ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne) (half_pos hpos)
      _ = ∫ _ in ball x₀ δ, (f x₀ / 2) := (setIntegral_const _).symm
      _ ≤ ∫ x in ball x₀ δ, f x := setIntegral_mono_on (integrableOn_const hball_lt_top.ne)
          hint.integrableOn measurableSet_ball hle_on
  exact hset_pos.trans_le (setIntegral_le_integral hint (Eventually.of_forall hnn))

/-- Printed `(2.2)` RHS without the velocity derivative `∂_{u_j^α}` (summed over `α : Fin 3`). -/
def bbgkyPPrintedRHS {N l : ℕ} (hl : l < N) (D K ε mN : ℝ) (Φ' : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (p : Phase3 l) : ℝ :=
  -(K / (D * ε ^ 4)) * ∫ yw : Space3 × Space3,
    ∑ j : Fin l, ∑ α : Fin 3,
      Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
        pMarginal hl mN pi_t (appendParticle p yw)

theorem bbgkyPPrintedRHS_def {N l : ℕ} (hl : l < N) (D K ε mN : ℝ) (Φ' : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (p : Phase3 l) :
    bbgkyPPrintedRHS hl D K ε mN Φ' pi_t p =
      -(K / (D * ε ^ 4)) * ∫ yw : Space3 × Space3,
        ∑ j : Fin l, ∑ α : Fin 3,
          Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
            pMarginal hl mN pi_t (appendParticle p yw) := by
  unfold bbgkyPPrintedRHS; rfl

private def errata22Pi (t : ℝ) (p : Phase3 2) : ℝ :=
  Real.exp (- ‖p.1 0 + p.1 1 - t • (p.2 0 + p.2 1)‖ ^ 2 -
    (1 / 2 : ℝ) * (‖p.2 0‖ ^ 2 + ‖p.2 1‖ ^ 2)) * boltzmannW (p.1 0 - p.1 1)

private lemma isSymmetricParticles_errata22Pi (t : ℝ) : IsSymmetricParticles (errata22Pi t) := by
  intro σ p; dsimp [errata22Pi, Function.comp_def]
  by_cases h0 : σ 0 = 0
  · have h1 : σ 1 = 1 := Fin.ext (by
      have : (σ 1).1 ≠ 0 := fun h ↦
        absurd (σ.injective ((Fin.ext h).trans h0.symm)) (by decide)
      have := (σ 1).2; omega)
    rw [h0, h1]
  · have h0' : σ 0 = 1 := Fin.ext (by
      have : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have := (σ 0).2; omega)
    have h1 : σ 1 = 0 := Fin.ext (by
      have : (σ 1).1 ≠ 1 := fun h ↦
        absurd (σ.injective ((Fin.ext h).trans h0'.symm)) (by decide)
      have := (σ 1).2; omega)
    rw [h0', h1, add_comm (p.1 1) (p.1 0), add_comm (p.2 1) (p.2 0),
      add_comm (‖p.2 1‖ ^ 2) (‖p.2 0‖ ^ 2), ← neg_sub (p.1 0) (p.1 1), boltzmannW_neg]

private lemma pairForce_fin_two_zero (Φ' : ℝ → ℝ) (x : Config3 2) :
    pairForce 1 1 Φ' x 0 = -(Φ' ‖x 0 - x 1‖ / ‖x 0 - x 1‖) • (x 0 - x 1) := by
  rw [pairForce_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by ext j; fin_cases j <;>
    simp, Finset.sum_singleton, div_one, div_one, neg_one_smul, ← neg_smul]

private lemma pairForce_fin_two_one (Φ' : ℝ → ℝ) (x : Config3 2) :
    pairForce 1 1 Φ' x 1 = -pairForce 1 1 Φ' x 0 := by
  rw [pairForce_fin_two_zero, pairForce_def, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by
    ext j; fin_cases j <;> simp, Finset.sum_singleton, div_one, div_one, neg_one_smul,
    norm_sub_rev (x 1) (x 0), ← neg_sub (x 0) (x 1), smul_neg, neg_neg, neg_smul, neg_neg]

private lemma isLiouvilleEquationSolution_errata22Pi :
    IsLiouvilleEquationSolution univ 1 1 (fun r ↦ -4 * r ^ (-5 : ℝ)) errata22Pi := by
  let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
  let L_c0 : Phase3 2 →L[ℝ] Space3 :=
    (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) 0).comp (fst ℝ (Config3 2) (Config3 2))
  let L_c1 : Phase3 2 →L[ℝ] Space3 :=
    (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) 1).comp (fst ℝ (Config3 2) (Config3 2))
  let L_v0 : Phase3 2 →L[ℝ] Space3 :=
    (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) 0).comp (snd ℝ (Config3 2) (Config3 2))
  let L_v1 : Phase3 2 →L[ℝ] Space3 :=
    (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) 1).comp (snd ℝ (Config3 2) (Config3 2))
  have hQ_diff : Differentiable ℝ (fun tp : ℝ × Phase3 2 ↦
      Real.exp (- ‖L_c0 tp.2 + L_c1 tp.2 - tp.1 • (L_v0 tp.2 + L_v1 tp.2)‖ ^ 2 -
        (1 / 2 : ℝ) * (‖L_v0 tp.2‖ ^ 2 + ‖L_v1 tp.2‖ ^ 2))) := by
    have hA : Differentiable ℝ (fun tp : ℝ × Phase3 2 ↦
        L_c0 tp.2 + L_c1 tp.2 - tp.1 • (L_v0 tp.2 + L_v1 tp.2)) :=
      ((L_c0.comp (snd ℝ ℝ (Phase3 2))).differentiable.add
        (L_c1.comp (snd ℝ ℝ (Phase3 2))).differentiable).sub
        (differentiable_fst.smul ((L_v0.comp (snd ℝ ℝ (Phase3 2))).differentiable.add
          (L_v1.comp (snd ℝ ℝ (Phase3 2))).differentiable))
    exact (((hA.norm_sq ℝ).neg).sub
      ((((L_v0.comp (snd ℝ ℝ (Phase3 2))).differentiable.norm_sq ℝ).add
        ((L_v1.comp (snd ℝ ℝ (Phase3 2))).differentiable.norm_sq ℝ)).const_mul (1 / 2 : ℝ))).exp
  have hW_diff : Differentiable ℝ (fun tp : ℝ × Phase3 2 ↦ boltzmannW (L_c0 tp.2 - L_c1 tp.2)) :=
    fun tp ↦ ((hasFDerivAt_boltzmannW _).comp tp
      ((L_c0.comp (snd ℝ ℝ (Phase3 2)) - L_c1.comp (snd ℝ ℝ (Phase3 2))).hasFDerivAt))
      |>.differentiableAt
  refine (isLiouvilleEquationSolution_iff univ 1 1 Φ' errata22Pi).mpr
    ⟨fun t _ p ↦ (hQ_diff (t, p)).mul (hW_diff (t, p)), fun t _ p ↦ ?_⟩
  let A : Space3 := p.1 0 + p.1 1 - t • (p.2 0 + p.2 1)
  let G : ℝ := Real.exp (- ‖A‖ ^ 2 - (1 / 2 : ℝ) * (‖p.2 0‖ ^ 2 + ‖p.2 1‖ ^ 2))
  let z : Space3 := p.1 0 - p.1 1
  have hdt : HasDerivAt (fun τ ↦ errata22Pi τ p)
      ((2 * ⟪A, p.2 0 + p.2 1⟫_ℝ * G) * boltzmannW z) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ p.1 0 + p.1 1 - τ • (p.2 0 + p.2 1))
        (-(p.2 0 + p.2 1)) t :=
      (((hasDerivAt_const t (p.1 0 + p.1 1)).sub
        ((hasDerivAt_id t).smul_const (p.2 0 + p.2 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun τ : ℝ ↦ - ‖p.1 0 + p.1 1 - τ • (p.2 0 + p.2 1)‖ ^ 2 -
        (1 / 2 : ℝ) * (‖p.2 0‖ ^ 2 + ‖p.2 1‖ ^ 2)) (2 * ⟪A, p.2 0 + p.2 1⟫_ℝ) t :=
      (h1.norm_sq.neg.sub_const _).congr_deriv (by dsimp [A]; rw [inner_neg_right]; ring)
    exact ((h2.exp.mul_const (boltzmannW z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [G, z]; ring)
  let P0 : Config3 2 →L[ℝ] Space3 := proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) 0
  let P1 : Config3 2 →L[ℝ] Space3 := proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) 1
  have hdx : HasFDerivAt (fun q : Config3 2 ↦ errata22Pi t (q, p.2))
      ((((-2 * G) • (innerSL ℝ A).comp (P0 + P1)).smulRight (boltzmannW z)) +
        G • (boltzmannWDeriv z).comp (P0 - P1)) p.1 := by
    have hG0 : HasFDerivAt (fun q : Config3 2 ↦ Real.exp (- ‖q 0 + q 1 - t • (p.2 0 + p.2 1)‖ ^ 2 -
        (1 / 2 : ℝ) * (‖p.2 0‖ ^ 2 + ‖p.2 1‖ ^ 2)))
        ((-2 * G) • (innerSL ℝ A).comp (P0 + P1)) p.1 := by
      have hsq := ((hasStrictFDerivAt_norm_sq A).hasFDerivAt.comp p.1
        ((P0 + P1).hasFDerivAt.sub_const _)).neg.sub_const
        ((1 / 2 : ℝ) * (‖p.2 0‖ ^ 2 + ‖p.2 1‖ ^ 2))
      refine ((Real.hasDerivAt_exp _).comp_hasFDerivAt p.1 hsq
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext w
      have hGe : Real.exp ((fun x : Config3 2 ↦ (-(fun y : Space3 ↦ ‖y‖ ^ 2) ∘
          fun y : Config3 2 ↦ (P0 + P1) y - t • (p.2 0 + p.2 1)) x -
          (1 / 2 : ℝ) * (‖p.2 0‖ ^ 2 + ‖p.2 1‖ ^ 2)) p.1) = G := rfl
      rw [hGe]
      simp only [comp_apply, neg_apply, smul_apply, innerSL_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      dsimp only [P0, P1, A]
      simp only [add_apply, proj_apply]
      ring
    refine ((hG0.mul ((hasFDerivAt_boltzmannW z).comp p.1 (P0 - P1).hasFDerivAt))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext w; dsimp only [Function.comp_def]
    simp only [P0, P1, comp_apply, sub_apply, add_apply, proj_apply, smul_apply,
      smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    change _ + boltzmannW z * _ = _; ring
  have hdv : HasFDerivAt (fun v : Config3 2 ↦ errata22Pi t (p.1, v))
      ((G * boltzmannW z) • ((2 * t) • (innerSL ℝ A).comp (P0 + P1) -
        ((innerSL ℝ (p.2 0)).comp P0 + (innerSL ℝ (p.2 1)).comp P1))) p.2 := by
    have hAv : HasFDerivAt (fun v : Config3 2 ↦ p.1 0 + p.1 1 - t • (v 0 + v 1))
        ((-t) • (P0 + P1)) p.2 :=
      (((hasFDerivAt_const (p.1 0 + p.1 1) p.2).sub ((P0 + P1).hasFDerivAt.const_smul t))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
        (by ext w α; simp; ring)
    have hQv := ((hasStrictFDerivAt_norm_sq A).hasFDerivAt.comp p.2 hAv).neg.sub
      ((((hasStrictFDerivAt_norm_sq (p.2 0)).hasFDerivAt.comp p.2 P0.hasFDerivAt).add
        ((hasStrictFDerivAt_norm_sq (p.2 1)).hasFDerivAt.comp p.2 P1.hasFDerivAt)).const_mul
        (1 / 2 : ℝ))
    refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt p.2 hQv).mul_const (boltzmannW z)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext w
    have hGe : Real.exp
        (((-(fun x ↦ ‖x‖ ^ 2) ∘ fun v : Config3 2 ↦ p.1 0 + p.1 1 - t • (v 0 + v 1)) -
          fun y : Config3 2 ↦
            1 / 2 * (((fun x ↦ ‖x‖ ^ 2) ∘ ⇑P0 + (fun x ↦ ‖x‖ ^ 2) ∘ ⇑P1) y)) p.2) =
        G := rfl
    simp only [comp_apply, neg_apply, smul_apply, add_apply, sub_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, real_inner_smul_right]
    rw [hGe]; dsimp only [P0, P1]; simp only [proj_apply]; ring
  rw [hdt.deriv, liouvilleOp_def, hdx.fderiv, hdv.fderiv, Fin.sum_univ_two, Fin.sum_univ_two,
    ← map_add, ← map_add]
  have hp2 : (Pi.single (0 : Fin 2) (p.2 0) : Config3 2) + Pi.single (1 : Fin 2) (p.2 1) = p.2 := by
    ext j α; fin_cases j <;> simp
  let F0 : Space3 := pairForce 1 1 Φ' p.1 0
  have hF_sum : (Pi.single (0 : Fin 2) (pairForce 1 1 Φ' p.1 0) : Config3 2) +
      Pi.single (1 : Fin 2) (pairForce 1 1 Φ' p.1 1) = fun j ↦ if j = 0 then F0 else -F0 := by
    ext j α; fin_cases j <;> simp [F0, pairForce_fin_two_one]
  rw [hp2, hF_sum]
  have hW_cancel : boltzmannWDeriv z (p.2 0 - p.2 1) =
      boltzmannW z * (⟪p.2 0, F0⟫_ℝ - ⟪p.2 1, F0⟫_ℝ) := by
    by_cases hz : z = 0
    · simp [boltzmannW, boltzmannWDeriv, hz]
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hF0_eq : F0 = (4 * (‖z‖ ^ 6)⁻¹) • z := by
        dsimp [F0, Φ', z]; rw [pairForce_fin_two_zero]
        have hr5 : ‖p.1 0 - p.1 1‖ ^ (-5 : ℝ) = (‖p.1 0 - p.1 1‖ ^ 5)⁻¹ := by
          rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le, Real.rpow_natCast]
        change -((-4 * ‖z‖ ^ (-5 : ℝ)) / ‖z‖) • z = (4 * (‖z‖ ^ 6)⁻¹) • z
        dsimp [z] at hr5 ⊢; rw [hr5]; congr 1; field_simp [hn.ne']
      simp only [boltzmannWDeriv, hz, ↓reduceIte, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [← inner_sub_left, hF0_eq, real_inner_smul_right, real_inner_comm z]; ring
  have hF_1 : (fun j : Fin 2 ↦ if j = 0 then F0 else -F0) 1 = -F0 := rfl
  simp only [P0, P1, add_apply, sub_apply, smulRight_apply, smul_apply, comp_apply, proj_apply,
    innerSL_apply_apply, ↓reduceIte, hF_1, add_neg_cancel, inner_zero_right, inner_neg_right,
    smul_eq_mul, hW_cancel]; ring

private lemma continuous_norm_inv_six_mul_boltzmannW :
    Continuous (fun z : Space3 ↦ 4 * (‖z‖ ^ 6)⁻¹ * boltzmannW z) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · subst hz; rw [Metric.continuousAt_iff]; intro ε hε
    have hc : Continuous (fun h : Space3 ↦ (16 : ℝ) * ‖h‖ ^ 2) := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp (by simpa using hc.tendsto 0) ε hε
    refine ⟨δ, hδ, fun h hh ↦ ?_⟩
    rw [show boltzmannW 0 = 0 by simp [boltzmannW], mul_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (boltzmannW_nonneg h))]
    by_cases hh0 : h = 0
    · simp [boltzmannW, hh0, hε]
    · have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hle : 4 * (‖h‖ ^ 6)⁻¹ * boltzmannW h ≤ 16 * ‖h‖ ^ 2 :=
        calc 4 * (‖h‖ ^ 6)⁻¹ * boltzmannW h
            ≤ 4 * (‖h‖ ^ 6)⁻¹ * (4 * ‖h‖ ^ 8) :=
              mul_le_mul_of_nonneg_left (boltzmannW_le_four_norm_pow_eight h) (by positivity)
          _ = 16 * ‖h‖ ^ 2 := by field_simp [hn.ne']; ring
      exact hle.trans_lt ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hball hh))
  · have hev : (fun y : Space3 ↦ 4 * (‖y‖ ^ 6)⁻¹ * Real.exp (-((‖y‖ ^ 4)⁻¹))) =ᶠ[𝓝 z]
        fun y ↦ 4 * (‖y‖ ^ 6)⁻¹ * boltzmannW y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
      simp only [mem_compl_iff, mem_singleton_iff] at hy; simp [boltzmannW, hy]
    have hn4 : ‖z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_pos_iff.mpr hz).ne'
    have hn6 : ‖z‖ ^ 6 ≠ 0 := pow_ne_zero 6 (norm_pos_iff.mpr hz).ne'
    have hc0 : ContinuousAt (fun y : Space3 ↦ 4 * (‖y‖ ^ 6)⁻¹ * Real.exp (-((‖y‖ ^ 4)⁻¹))) z :=
      (continuousAt_const.mul ((continuous_norm.pow 6).continuousAt.inv₀ hn6)).mul
        (Real.continuous_exp.continuousAt.comp
          (((continuous_norm.pow 4).continuousAt.inv₀ hn4).neg))
    exact hc0.congr hev

private lemma errata22_liouville_zero (Φ' : ℝ → ℝ) (x0 : Space3) :
    liouvilleOp 1 1 Φ' (pMarginal (by norm_num : 1 ≤ 2) 1 (errata22Pi 0))
      (fun _ ↦ x0, 0) = 0 := by
  let p0 : Phase3 1 := (fun _ ↦ x0, 0)
  rw [liouvilleOp_def, Fin.sum_univ_one, Fin.sum_univ_one]
  have hp02 : (Pi.single (0 : Fin 1) (p0.2 0) : Config3 1) = 0 := by simp [p0]
  have hpf0 : pairForce 1 1 Φ' p0.1 0 = 0 := by
    rw [pairForce_def, Finset.eq_empty_of_forall_notMem fun j hj ↦
      (Finset.mem_erase.mp hj).1 (Subsingleton.elim j 0), Finset.sum_empty, smul_zero]
  rw [hp02, hpf0, show (Pi.single (0 : Fin 1) (0 : Space3) : Config3 1) = 0 by simp,
    map_zero, map_zero, add_zero]

private def errata22FInt (x0 : Space3) (τ : ℝ) (yw : Space3 × Space3) : ℝ :=
  Real.exp (- ‖x0 + yw.1 - τ • yw.2‖ ^ 2 - (1 / 2 : ℝ) * ‖yw.2‖ ^ 2) * boltzmannW (x0 - yw.1)

private def errata22FDeriv (x0 : Space3) (τ : ℝ) (yw : Space3 × Space3) : ℝ :=
  2 * ⟪x0 + yw.1 - τ • yw.2, yw.2⟫_ℝ * errata22FInt x0 τ yw

private def errata22Dom (x0 : Space3) (yw : Space3 × Space3) : ℝ :=
  (8 * Real.exp ((7 / 16 : ℝ) * ‖x0‖ ^ 2) * Real.exp (-(7 / 32 : ℝ) * ‖yw.1‖ ^ 2)) *
    Real.exp (-(5 / 32 : ℝ) * ‖yw.2‖ ^ 2)

private lemma sq_le_two_sq_add_two_sq {a b c : ℝ} (hc : 0 ≤ c) (h : c ≤ a + b) :
    c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have hsq : c ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hc h 2
  nlinarith [sq_nonneg (a - b)]

private lemma errata22FDeriv_bound (x0 : Space3) (yw : Space3 × Space3) {τ : ℝ}
    (hτ : τ ∈ ball (0 : ℝ) (1 / 2)) :
    ‖errata22FDeriv x0 τ yw‖ ≤ errata22Dom x0 yw := by
  have hτ_abs : |τ| ≤ 1 / 2 := by simpa [Real.dist_eq] using (mem_ball.mp hτ).le
  have hτ_sq : τ ^ 2 ≤ 1 / 4 :=
    calc τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg τ) hτ_abs 2
      _ = 1 / 4 := by norm_num
  let A : Space3 := x0 + yw.1 - τ • yw.2
  have hcs : |2 * ⟪A, yw.2⟫_ℝ| ≤ ‖A‖ ^ 2 + ‖yw.2‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_real_inner_le_norm A yw.2, sq_nonneg (‖A‖ - ‖yw.2‖)]
  have hexp8 : ‖A‖ ^ 2 + ‖yw.2‖ ^ 2 ≤ 8 * Real.exp ((1 / 8 : ℝ) * (‖A‖ ^ 2 + ‖yw.2‖ ^ 2)) := by
    linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * (‖A‖ ^ 2 + ‖yw.2‖ ^ 2))]
  have hA_low : (1 / 2 : ℝ) * ‖x0 + yw.1‖ ^ 2 - (1 / 4 : ℝ) * ‖yw.2‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have htri : ‖x0 + yw.1‖ ≤ ‖A‖ + ‖τ • yw.2‖ := by
      simpa [A] using norm_le_norm_sub_add (x0 + yw.1) (τ • yw.2)
    have hsq := sq_le_two_sq_add_two_sq (norm_nonneg _) htri
    have hsm : ‖τ • yw.2‖ ^ 2 = τ ^ 2 * ‖yw.2‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith [hsm, mul_le_mul_of_nonneg_right hτ_sq (sq_nonneg ‖yw.2‖)]
  have hy_low : (1 / 2 : ℝ) * ‖yw.1‖ ^ 2 - ‖x0‖ ^ 2 ≤ ‖x0 + yw.1‖ ^ 2 := by
    have htri : ‖yw.1‖ ≤ ‖x0 + yw.1‖ + ‖x0‖ := by
      simpa [add_comm] using norm_le_add_norm_add yw.1 x0
    linarith [sq_le_two_sq_add_two_sq (norm_nonneg _) htri]
  rw [Real.norm_eq_abs]; dsimp [errata22FDeriv, errata22FInt, errata22Dom]
  rw [abs_mul, abs_mul (Real.exp _), abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (boltzmannW_nonneg _), ← mul_assoc]
  change |2 * ⟪A, yw.2⟫_ℝ| * Real.exp (- ‖A‖ ^ 2 - (1 / 2 : ℝ) * ‖yw.2‖ ^ 2) *
      boltzmannW (x0 - yw.1) ≤ _
  calc |2 * ⟪A, yw.2⟫_ℝ| * Real.exp (- ‖A‖ ^ 2 - (1 / 2 : ℝ) * ‖yw.2‖ ^ 2) *
          boltzmannW (x0 - yw.1)
      ≤ (8 * Real.exp ((1 / 8 : ℝ) * (‖A‖ ^ 2 + ‖yw.2‖ ^ 2))) *
          Real.exp (- ‖A‖ ^ 2 - (1 / 2 : ℝ) * ‖yw.2‖ ^ 2) * 1 :=
        mul_le_mul (mul_le_mul (hcs.trans hexp8) le_rfl (Real.exp_nonneg _) (by positivity))
          (boltzmannW_le_one _) (boltzmannW_nonneg _) (by positivity)
    _ = 8 * Real.exp (-(7 / 8 : ℝ) * ‖A‖ ^ 2 - (3 / 8 : ℝ) * ‖yw.2‖ ^ 2) := by
        rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (8 * Real.exp ((7 / 16 : ℝ) * ‖x0‖ ^ 2) * Real.exp (-(7 / 32 : ℝ) * ‖yw.1‖ ^ 2)) *
          Real.exp (-(5 / 32 : ℝ) * ‖yw.2‖ ^ 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private lemma errata22_piMarginal_eq (x0 : Space3) (τ : ℝ) :
    piMarginal (by norm_num : 1 ≤ 2) (errata22Pi τ) (fun _ ↦ x0, 0) =
      ∫ yw, errata22FInt x0 τ yw := by
  have h12 : 1 ≤ 2 := by norm_num
  let e1 : Phase3 1 ≃ᵐ Space3 × Space3 :=
    (MeasurableEquiv.funUnique (Fin 1) Space3).prodCongr (MeasurableEquiv.funUnique (Fin 1) Space3)
  have hmp_e1 : MeasurePreserving e1 volume volume := ⟨e1.measurable, by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact ((volume_preserving_funUnique (Fin 1) Space3).prod
      (volume_preserving_funUnique (Fin 1) Space3)).map_eq⟩
  rw [piMarginal_def, ← hmp_e1.symm.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun yw ↦ ?_)
  have hj0 : (joinPhase h12 (fun _ ↦ x0, 0) (e1.symm yw)).1 0 = x0 := by
    simp [joinPhase_def]
  have hj1 : (joinPhase h12 (fun _ ↦ x0, 0) (e1.symm yw)).1 1 = yw.1 := by
    rw [joinPhase_def]; dsimp only; split_ifs with h
    · exact absurd h (by decide)
    · rfl
  have hv0 : (joinPhase h12 (fun _ ↦ x0, 0) (e1.symm yw)).2 0 = 0 := by
    simp [joinPhase_def]
  have hv1 : (joinPhase h12 (fun _ ↦ x0, 0) (e1.symm yw)).2 1 = yw.2 := by
    rw [joinPhase_def]; dsimp only; split_ifs with h
    · exact absurd h (by decide)
    · rfl
  dsimp only [errata22Pi, errata22FInt]
  rw [hj0, hj1, hv0, hv1]
  simp

private lemma errata22FInt_continuous (x0 : Space3) (τ : ℝ) : Continuous (errata22FInt x0 τ) := by
  change Continuous (fun yw : Space3 × Space3 ↦
    Real.exp (- ‖x0 + yw.1 - τ • yw.2‖ ^ 2 - (1 / 2 : ℝ) * ‖yw.2‖ ^ 2) *
      boltzmannW (x0 - yw.1))
  have h1 : Continuous (fun yw : Space3 × Space3 ↦
      Real.exp (- ‖x0 + yw.1 - τ • yw.2‖ ^ 2 - (1 / 2 : ℝ) * ‖yw.2‖ ^ 2)) := by fun_prop
  exact h1.mul (continuous_boltzmannW.comp (continuous_const.sub continuous_fst))

private lemma errata22Dom_integrable (x0 : Space3) : Integrable (errata22Dom x0) volume := by
  rw [Measure.volume_eq_prod]
  exact Integrable.mul_prod ((integrable_exp_neg_mul_norm_sq_space3 (by norm_num)).const_mul _)
    (integrable_exp_neg_mul_norm_sq_space3 (by norm_num))

private lemma errata22FInt_zero_integrable (x0 : Space3) :
    Integrable (errata22FInt x0 0) volume := by
  have hg0 : Integrable (fun yw : Space3 × Space3 ↦
      (Real.exp (‖x0‖ ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖yw.1‖ ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * ‖yw.2‖ ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact Integrable.mul_prod ((integrable_exp_neg_mul_norm_sq_space3 (by norm_num)).const_mul _)
      (integrable_exp_neg_mul_norm_sq_space3 (by norm_num))
  refine hg0.mono' (errata22FInt_continuous x0 0).aestronglyMeasurable
    (Eventually.of_forall fun yw ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp [errata22FInt]
  rw [zero_smul, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (boltzmannW_nonneg _))]
  calc Real.exp (- ‖x0 + yw.1‖ ^ 2 - (1 / 2 : ℝ) * ‖yw.2‖ ^ 2) * boltzmannW (x0 - yw.1)
      ≤ Real.exp (- ‖x0 + yw.1‖ ^ 2 - (1 / 2 : ℝ) * ‖yw.2‖ ^ 2) :=
        mul_le_of_le_one_right (Real.exp_nonneg _) (boltzmannW_le_one _)
    _ ≤ (Real.exp (‖x0‖ ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖yw.1‖ ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * ‖yw.2‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have htri : ‖yw.1‖ ≤ ‖x0 + yw.1‖ + ‖x0‖ := by
          simpa [add_comm] using norm_le_add_norm_add yw.1 x0
        linarith [sq_le_two_sq_add_two_sq (norm_nonneg _) htri]

private lemma errata22FDeriv_zero_meas (x0 : Space3) :
    AEStronglyMeasurable (errata22FDeriv x0 0) volume := by
  have hc : Continuous (errata22FDeriv x0 0) := by
    change Continuous (fun yw : Space3 × Space3 ↦
      2 * ⟪x0 + yw.1 - (0 : ℝ) • yw.2, yw.2⟫_ℝ * errata22FInt x0 0 yw)
    have h1 : Continuous (fun yw : Space3 × Space3 ↦
        2 * ⟪x0 + yw.1 - (0 : ℝ) • yw.2, yw.2⟫_ℝ) := by fun_prop
    exact h1.mul (errata22FInt_continuous x0 0)
  exact hc.aestronglyMeasurable

private lemma errata22FDeriv_zero_integral (x0 : Space3) :
    ∫ yw : Space3 × Space3, errata22FDeriv x0 0 yw = 0 := by
  have h1 : Integrable (errata22FDeriv x0 0) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using
      (errata22Dom_integrable x0).mono' (errata22FDeriv_zero_meas x0)
        (Eventually.of_forall fun yw ↦ errata22FDeriv_bound x0 yw (mem_ball_self (by norm_num)))
  rw [Measure.volume_eq_prod, integral_prod _ h1]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hodd : ∀ w : Space3, errata22FDeriv x0 0 (y, -w) = - errata22FDeriv x0 0 (y, w) :=
    fun w ↦ by
      simp only [errata22FDeriv, errata22FInt, zero_smul, sub_zero, inner_neg_right, norm_neg]
      ring
  have h2 : ∫ w : Space3, errata22FDeriv x0 0 (y, w) =
      - ∫ w : Space3, errata22FDeriv x0 0 (y, w) := by
    conv_lhs => rw [← integral_neg_eq_self (fun w ↦ errata22FDeriv x0 0 (y, w)) volume]
    simp_rw [hodd, integral_neg]
  linarith

private lemma errata22_pMarginal_deriv0 (x0 : Space3) :
    HasDerivAt (fun τ ↦ pMarginal (by norm_num : 1 ≤ 2) 1 (errata22Pi τ) (fun _ ↦ x0, 0)) 0 0 := by
  have hpi_deriv0 : HasDerivAt
      (fun τ ↦ piMarginal (by norm_num : 1 ≤ 2) (errata22Pi τ) (fun _ ↦ x0, 0))
      (∫ yw : Space3 × Space3, errata22FDeriv x0 0 yw) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 (by norm_num))
      (Eventually.of_forall fun τ ↦ (errata22FInt_continuous x0 τ).aestronglyMeasurable)
      (errata22FInt_zero_integrable x0) (errata22FDeriv_zero_meas x0)
      (Eventually.of_forall fun yw τ hτ ↦ errata22FDeriv_bound x0 yw hτ)
      (errata22Dom_integrable x0) (Eventually.of_forall fun yw τ _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ x0 + yw.1 - s • yw.2) (-yw.2) τ :=
          (((hasDerivAt_const τ (x0 + yw.1)).sub ((hasDerivAt_id τ).smul_const yw.2))
            |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
        exact (((h1.norm_sq.neg.sub_const _).congr_deriv (by rw [inner_neg_right])).exp
          |>.mul_const (boltzmannW (x0 - yw.1))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by dsimp [errata22FDeriv, errata22FInt]; ring))).2
      |>.congr_of_eventuallyEq (Eventually.of_forall (errata22_piMarginal_eq x0))
  rw [errata22FDeriv_zero_integral x0] at hpi_deriv0
  simp_rw [pMarginal_def]
  exact (hpi_deriv0.const_mul
    ((1 : ℝ) ^ 1 * (Nat.factorial 2 : ℝ) / (Nat.factorial (2 - 1) : ℝ))).congr_deriv
    (by ring)

private def errata22X0 : Space3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))

private def errata22GZ (z : Space3) : ℝ :=
  4 * (‖z‖ ^ 6)⁻¹ * boltzmannW z * ⟪errata22X0, z⟫_ℝ * Real.exp (- ‖(2 : ℝ) • errata22X0 + z‖ ^ 2)

private lemma errata22GZ_continuous : Continuous errata22GZ :=
  (continuous_norm_inv_six_mul_boltzmannW.mul (continuous_const.inner continuous_id)).mul
    (Real.continuous_exp.comp (((continuous_const.add continuous_id).norm.pow 2).neg))

private lemma errata22GZ_integrable : Integrable errata22GZ volume := by
  have hdom_z : Integrable (fun z : Space3 ↦
      (16 * ‖errata22X0‖ * Real.exp (8 * ‖errata22X0‖ ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq_space3 (by norm_num)).const_mul _
  refine hdom_z.mono' errata22GZ_continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp [errata22GZ]
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (boltzmannW_nonneg z)),
    abs_of_pos (Real.exp_pos _)]
  have hbw_le : 4 * (‖z‖ ^ 6)⁻¹ * boltzmannW z * |⟪errata22X0, z⟫_ℝ| ≤ 16 * ‖errata22X0‖ := by
    by_cases hz : z = 0
    · subst hz; simp [boltzmannW]
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h5 : 4 * (‖z‖ ^ 5)⁻¹ * boltzmannW z ≤ 16 := by
        by_cases h1 : ‖z‖ ≤ 1
        · calc 4 * (‖z‖ ^ 5)⁻¹ * boltzmannW z
              ≤ 4 * (‖z‖ ^ 5)⁻¹ * (4 * ‖z‖ ^ 8) :=
                mul_le_mul_of_nonneg_left (boltzmannW_le_four_norm_pow_eight z) (by positivity)
            _ = 16 * ‖z‖ ^ 3 := by field_simp [hn.ne']; ring
            _ ≤ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hn.le h1) (by norm_num)
            _ = 16 := mul_one 16
        · push Not at h1
          calc 4 * (‖z‖ ^ 5)⁻¹ * boltzmannW z ≤ 4 * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (inv_le_one_of_one_le₀ (one_le_pow₀ h1.le)) (by norm_num))
                  (boltzmannW_le_one z) (boltzmannW_nonneg z) (by norm_num)
            _ ≤ 16 := by norm_num
      calc 4 * (‖z‖ ^ 6)⁻¹ * boltzmannW z * |⟪errata22X0, z⟫_ℝ|
          ≤ 4 * (‖z‖ ^ 6)⁻¹ * boltzmannW z * (‖errata22X0‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm errata22X0 z)
              (mul_nonneg (by positivity) (boltzmannW_nonneg z))
        _ = ‖errata22X0‖ * (4 * (‖z‖ ^ 5)⁻¹ * boltzmannW z) := by field_simp [hn.ne']
        _ ≤ 16 * ‖errata22X0‖ := by nlinarith [norm_nonneg errata22X0]
  have hexp_z : Real.exp (- ‖(2 : ℝ) • errata22X0 + z‖ ^ 2) ≤
      Real.exp (8 * ‖errata22X0‖ ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have htri : ‖z‖ ≤ ‖(2 : ℝ) • errata22X0 + z‖ + ‖(2 : ℝ) • errata22X0‖ := by
      simpa [add_comm] using norm_le_add_norm_add z ((2 : ℝ) • errata22X0)
    have hsq := sq_le_two_sq_add_two_sq (norm_nonneg _) htri
    have h2x0 : ‖(2 : ℝ) • errata22X0‖ ^ 2 = 4 * ‖errata22X0‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    linarith [sq_nonneg ‖errata22X0‖, h2x0]
  calc 4 * (‖z‖ ^ 6)⁻¹ * boltzmannW z * |⟪errata22X0, z⟫_ℝ| *
          Real.exp (- ‖(2 : ℝ) • errata22X0 + z‖ ^ 2)
      ≤ (16 * ‖errata22X0‖) *
          (Real.exp (8 * ‖errata22X0‖ ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) :=
        mul_le_mul hbw_le hexp_z (Real.exp_nonneg _) (by positivity)
    _ = (16 * ‖errata22X0‖ * Real.exp (8 * ‖errata22X0‖ ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by ring

private lemma errata22_printedRHS_neg :
    bbgkyPPrintedRHS (by norm_num : 1 < 2) 1 1 1 1 (fun r ↦ -4 * r ^ (-5 : ℝ))
      (errata22Pi 0) (fun _ ↦ errata22X0, 0) < 0 := by
  have hl12 : 1 < 2 := by norm_num
  let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
  let p0 : Phase3 1 := (fun _ ↦ errata22X0, 0)
  have hp2_val (q : Phase3 2) : pMarginal hl12 1 (errata22Pi 0) q = 2 * errata22Pi 0 q := by
    rw [pMarginal_def, piMarginal_def]
    have hjoin (rest : Phase3 (2 - 2)) : joinPhase hl12 q rest = q := by
      ext j α <;> simp [joinPhase_def, show (j : ℕ) ≤ 1 by omega]
    simp_rw [hjoin]; rw [integral_const]
    have hreal1 : (volume : Measure (Phase3 (2 - 2))).real univ = 1 := by
      rw [Measure.real_def, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
        show (volume : Measure (Config3 (2 - 2))) univ = 1 by
          rw [volume_pi, Measure.pi_univ]; simp,
        mul_one, ENNReal.toReal_one]
    rw [hreal1, smul_eq_mul, one_mul]; norm_num [Nat.factorial]
  rw [bbgkyPPrintedRHS_def, show -(1 / (1 * (1 : ℝ) ^ 4)) = -1 by norm_num]
  simp_rw [Fin.sum_univ_one]
  have hterm_yw (yw : Space3 × Space3) :
      (∑ α : Fin 3, Φ' (‖p0.1 0 - yw.1‖ / 1) * ((yw.1 α - p0.1 0 α) / ‖yw.1 - p0.1 0‖) *
        pMarginal hl12 1 (errata22Pi 0) (appendParticle p0 yw)) =
      (-2 * errata22GZ (yw.1 - errata22X0)) * Real.exp (-(1 / 2 : ℝ) * ‖yw.2‖ ^ 2) := by
    rw [hp2_val]
    have herr : errata22Pi 0 (appendParticle p0 yw) =
        Real.exp (- ‖(2 : ℝ) • errata22X0 + (yw.1 - errata22X0)‖ ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * ‖yw.2‖ ^ 2) * boltzmannW (yw.1 - errata22X0) := by
      dsimp [errata22Pi]
      rw [show (appendParticle p0 yw).1 0 = errata22X0 by simp [appendParticle_def, p0],
        show (appendParticle p0 yw).1 1 = yw.1 by simp [appendParticle_def],
        show (appendParticle p0 yw).2 0 = 0 by simp [appendParticle_def, p0],
        show (appendParticle p0 yw).2 1 = yw.2 by simp [appendParticle_def],
        zero_smul, sub_zero, norm_zero, sq (0 : ℝ), mul_zero, zero_add,
        sub_eq_add_neg (- ‖errata22X0 + yw.1‖ ^ 2), Real.exp_add, neg_mul,
        show errata22X0 - yw.1 = -(yw.1 - errata22X0) by abel, boltzmannW_neg,
        show errata22X0 + yw.1 = (2 : ℝ) • errata22X0 + (yw.1 - errata22X0) by ext α; simp; ring]
    rw [herr, show p0.1 0 = errata22X0 from rfl, div_one, norm_sub_rev errata22X0 yw.1]
    let z : Space3 := yw.1 - errata22X0
    change (∑ α : Fin 3, Φ' ‖z‖ * (z α / ‖z‖) *
        (2 * (Real.exp (- ‖(2 : ℝ) • errata22X0 + z‖ ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * ‖yw.2‖ ^ 2) * boltzmannW z))) =
      (-2 * errata22GZ z) * Real.exp (-(1 / 2 : ℝ) * ‖yw.2‖ ^ 2)
    by_cases hz : z = 0
    · simp [z, hz, errata22GZ, boltzmannW]
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hphi' : Φ' ‖z‖ / ‖z‖ = -4 * (‖z‖ ^ 6)⁻¹ := by
        dsimp [Φ']
        rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le, Real.rpow_natCast]
        field_simp [hn.ne']
      have hsum_z : ∑ α : Fin 3, z α = ⟪errata22X0, z⟫_ℝ := by
        simp [errata22X0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hterm_eq : ∀ α : Fin 3,
          Φ' ‖z‖ * (z α / ‖z‖) * (2 * (Real.exp (- ‖(2 : ℝ) • errata22X0 + z‖ ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * ‖yw.2‖ ^ 2) * boltzmannW z)) =
          z α * (2 * (Φ' ‖z‖ / ‖z‖) * boltzmannW z *
            Real.exp (- ‖(2 : ℝ) • errata22X0 + z‖ ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * ‖yw.2‖ ^ 2)) := fun α ↦ by ring
      simp_rw [hterm_eq, ← Finset.sum_mul, hsum_z, hphi']
      dsimp [errata22GZ]; ring
  rw [integral_congr_ae (Eventually.of_forall hterm_yw)]
  have hw_int : Integrable (fun w : Space3 ↦ Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq_space3 (by norm_num)
  rw [Measure.volume_eq_prod,
    integral_prod_mul (f := fun y : Space3 ↦ -2 * errata22GZ (y - errata22X0))
      (g := fun w : Space3 ↦ Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2)),
    integral_const_mul, integral_sub_right_eq_self errata22GZ errata22X0]
  have hw_pos : 0 < ∫ w : Space3, Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) :=
    integral_pos_of_cont_nonneg (by fun_prop) (fun _ ↦ Real.exp_nonneg _) hw_int
      (x₀ := 0) (by simp)
  let hSym (z : Space3) : ℝ := -(errata22GZ z + errata22GZ (-z))
  have hhSym_eq (z : Space3) : hSym z =
      4 * (‖z‖ ^ 6)⁻¹ * boltzmannW z * (⟪errata22X0, z⟫_ℝ *
        (Real.exp (- ‖(2 : ℝ) • errata22X0 - z‖ ^ 2) -
          Real.exp (- ‖(2 : ℝ) • errata22X0 + z‖ ^ 2))) := by
    dsimp [hSym, errata22GZ]; rw [norm_neg, boltzmannW_neg, inner_neg_right,
      show (2 : ℝ) • errata22X0 + -z = (2 : ℝ) • errata22X0 - z by abel]; ring
  have hnorm_diff (z : Space3) :
      ‖(2 : ℝ) • errata22X0 + z‖ ^ 2 - ‖(2 : ℝ) • errata22X0 - z‖ ^ 2 = 8 * ⟪errata22X0, z⟫_ℝ := by
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left]; ring
  have hhSym_nn (z : Space3) : 0 ≤ hSym z := by
    rw [hhSym_eq]; refine mul_nonneg (mul_nonneg (by positivity) (boltzmannW_nonneg z)) ?_
    have hd := hnorm_diff z
    by_cases hs : 0 ≤ ⟪errata22X0, z⟫_ℝ
    · exact mul_nonneg hs (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    · push Not at hs
      exact mul_nonneg_of_nonpos_of_nonpos hs.le
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hx0_sq : ‖errata22X0‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [errata22X0]
  have hhSym_pos_x0 : 0 < hSym errata22X0 := by
    rw [hhSym_eq]
    have hx0_ne : errata22X0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx0_sq; norm_num at hx0_sq
    have hn : 0 < ‖errata22X0‖ := norm_pos_iff.mpr hx0_ne
    have hbw_pos : 0 < boltzmannW errata22X0 := by simp [boltzmannW, hx0_ne, Real.exp_pos]
    have hin_pos : 0 < ⟪errata22X0, errata22X0⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, hx0_sq]; norm_num
    have hd := hnorm_diff errata22X0
    have hexp_pos :
        0 < Real.exp (- ‖(2 : ℝ) • errata22X0 - errata22X0‖ ^ 2) -
          Real.exp (- ‖(2 : ℝ) • errata22X0 + errata22X0‖ ^ 2) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    positivity
  have hhSym_int_pos : 0 < ∫ z : Space3, hSym z :=
    integral_pos_of_cont_nonneg ((errata22GZ_continuous.add
      (errata22GZ_continuous.comp continuous_neg)).neg) hhSym_nn
      ((errata22GZ_integrable.add errata22GZ_integrable.comp_neg).neg) hhSym_pos_x0
  have hsum_int : ∫ z : Space3, hSym z = -2 * ∫ z : Space3, errata22GZ z := by
    dsimp [hSym]
    rw [integral_neg, integral_add errata22GZ_integrable errata22GZ_integrable.comp_neg,
      integral_neg_eq_self errata22GZ volume]; ring
  nlinarith

/-- Genuine 2-particle counterexample (`N = 2`, `l = 1`, `D = 1`, `K = 1`, `ε = 1`, `m_N = 1`,
`Φ(r) = r ^ (-4)`) showing that `(2.2)`'s printed RHS without `∂_{u_j^α}` is strictly negative at
`t = 0`, `p_0 = ((1, 1, 1), 0)`, whereas the LHS of `(2.2)` vanishes. -/
theorem errata_2_2_counterexample :
    let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
    let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
    let x0 : Space3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    let p0 : Phase3 1 := (fun _ ↦ x0, 0)
    HasMorreyPairPotential Φ Φ' (7 / 2) 4 ∧
      (∃ pi : ℝ → Phase3 2 → ℝ,
        IsLiouvilleEquationSolution univ 1 1 Φ' pi ∧
        (∀ t, IsSymmetricParticles (pi t)) ∧
        DifferentiableAt ℝ (fun τ ↦ pMarginal (by norm_num : 1 ≤ 2) 1 (pi τ) p0) 0 ∧
        deriv (fun τ ↦ pMarginal (by norm_num : 1 ≤ 2) 1 (pi τ) p0) 0 +
          liouvilleOp 1 1 Φ' (pMarginal (by norm_num : 1 ≤ 2) 1 (pi 0)) p0 = 0 ∧
        bbgkyPPrintedRHS (by norm_num : 1 < 2) 1 1 1 1 Φ' (pi 0) p0 < 0 ∧
        deriv (fun τ ↦ pMarginal (by norm_num : 1 ≤ 2) 1 (pi τ) p0) 0 +
          liouvilleOp 1 1 Φ' (pMarginal (by norm_num : 1 ≤ 2) 1 (pi 0)) p0 ≠
            bbgkyPPrintedRHS (by norm_num : 1 < 2) 1 1 1 1 Φ' (pi 0) p0) := by
  let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
  let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
  let x0 : Space3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
  let p0 : Phase3 1 := (fun _ ↦ x0, 0)
  have hMorrey : HasMorreyPairPotential Φ Φ' (7 / 2) 4 := by
    dsimp [Φ, Φ']; convert hasMorreyPairPotential_rpow_neg (by norm_num : (3 : ℝ) < 4) using 2 <;>
      norm_num
  have hp_hasDeriv0 :
      HasDerivAt (fun τ ↦ pMarginal (by norm_num : 1 ≤ 2) 1 (errata22Pi τ) p0) 0 0 :=
    errata22_pMarginal_deriv0 x0
  have hlhs_zero : deriv (fun τ ↦ pMarginal (by norm_num : 1 ≤ 2) 1 (errata22Pi τ) p0) 0 +
      liouvilleOp 1 1 Φ' (pMarginal (by norm_num : 1 ≤ 2) 1 (errata22Pi 0)) p0 = 0 := by
    rw [hp_hasDeriv0.deriv, errata22_liouville_zero Φ' x0, add_zero]
  have hrhs_neg : bbgkyPPrintedRHS (by norm_num : 1 < 2) 1 1 1 1 Φ' (errata22Pi 0) p0 < 0 :=
    errata22_printedRHS_neg
  exact ⟨hMorrey, errata22Pi, isLiouvilleEquationSolution_errata22Pi,
    isSymmetricParticles_errata22Pi, hp_hasDeriv0.differentiableAt, hlhs_zero, hrhs_neg,
    by linarith⟩

end

end Papers.arxiv_2608_10612
