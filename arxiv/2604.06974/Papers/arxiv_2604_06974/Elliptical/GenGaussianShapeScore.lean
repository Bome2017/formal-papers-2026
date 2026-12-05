module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2604_06974.Elliptical.NuisanceSchur
public import Papers.arxiv_2604_06974.Elliptical.Result3iAndii

import PaperLib.Probability.Distributions.GammaScoreMoments
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Generalized Gaussian Unknown-Shape Score, Gamma Transfer, and Digamma Identity

Formalizes the exact generalized Gaussian shape score $s_3(q) = \partial_s \ln g_{n,s}(q)$,
Gamma-measure transfer `integral_radialPDF_genGaussian_eq_gammaMeasure`, integrability and
positivity of the shape Fisher information `genGaussianShapeFIM_pos`, the exact digamma formula
`genGaussianCrossW_eq_digamma`, and vanishing of the cross-coefficient at the Gaussian point
`genGaussianCrossW_one` / `genGaussianShapeA3_one` (`arXiv:2604.06974v2`, `paper4.tex:555–566`).
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06974

open MeasureTheory Real Set Filter
open scoped Topology Matrix Kronecker MatrixOrder ENNReal InnerProductSpace

/-! ### 2. Exact Generalized Gaussian Unknown-`s` Score, Differentiation, and Gamma Transfer -/

section GenGaussianUnknownS

/-- Logarithmic derivative $\frac{\partial}{\partial s} \ln c_{n,s}$ for the generalized Gaussian
scale parameter $c_{n,s}$. -/
def genGaussianDLogC (n : ℕ) (s : ℝ) : ℝ :=
  Real.log (genGaussianC n s) / s +
    ((n : ℝ) * Real.digamma ((n : ℝ) / (2 * s)) -
      ((n : ℝ) + 2) * Real.digamma (((n : ℝ) + 2) / (2 * s))) / (2 * s)

/-- Logarithmic derivative $\frac{\partial}{\partial s} \ln b_{n,s}$ for the generalized Gaussian
normalizing constant $b_{n,s}$. -/
def genGaussianDLogB (n : ℕ) (s : ℝ) : ℝ :=
  1 / s - ((n : ℝ) / (2 * s ^ 2)) * Real.log (genGaussianC n s) +
    ((n : ℝ) / (2 * s)) * genGaussianDLogC n s +
    ((n : ℝ) / (2 * s ^ 2)) * Real.digamma ((n : ℝ) / (2 * s))

/-- Exact shape-parameter score $\frac{\partial}{\partial s} \ln g_{n,s}(q)$ of the generalized
Gaussian density generator. -/
def genGaussianShapeScore (n : ℕ) (s q : ℝ) : ℝ :=
  genGaussianDLogB n s - genGaussianC n s * q ^ s * (genGaussianDLogC n s + Real.log q)

/-- Definitional expansion of `genGaussianShapeScore`. -/
theorem genGaussianShapeScore_def (n : ℕ) (s q : ℝ) :
    genGaussianShapeScore n s q =
      genGaussianDLogB n s - genGaussianC n s * q ^ s * (genGaussianDLogC n s + Real.log q) := by
  rfl

private lemma hasDerivAt_log_Gamma_div_two_mul {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    HasDerivAt (fun s' : ℝ ↦ Real.log (Real.Gamma (c / (2 * s'))))
      (Real.digamma (c / (2 * s)) * (-c / (2 * s ^ 2))) s := by
  have harg_pos : 0 < c / (2 * s) := by positivity
  have hΓ : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (c / (2 * s))) (c / (2 * s)) :=
    Real.hasDerivAt_log_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdiv : HasDerivAt (fun s' : ℝ ↦ c / (2 * s')) (-c / (2 * s ^ 2)) s := by
    have h1 := (hasDerivAt_inv hs.ne').const_mul (c / 2)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ ?_)).congr_deriv ?_
    · dsimp; ring
    · field_simp [hs.ne']
  exact hΓ.comp s hdiv

private lemma hasDerivAt_log_genGaussianC {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s' : ℝ ↦ Real.log (genGaussianC n s')) (genGaussianDLogC n s) s := by
  let u : ℝ → ℝ := fun s' ↦
    Real.Gamma (((n : ℝ) + 2) / (2 * s')) / ((n : ℝ) * Real.Gamma ((n : ℝ) / (2 * s')))
  have hu_pos : ∀ s' ∈ Set.Ioi (0 : ℝ), 0 < u s' := fun s' (hs' : 0 < s') ↦ by
    dsimp [u]
    have h1 : 0 < Real.Gamma (((n : ℝ) + 2) / (2 * s')) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma ((n : ℝ) / (2 * s')) := Real.Gamma_pos_of_pos (by positivity)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hlog_u_val : Real.log (u s) = Real.log (genGaussianC n s) / s := by
    rw [genGaussianC_def, Real.log_rpow (hu_pos s hs)]
    field_simp [hs.ne']
  have hd_b := hasDerivAt_log_Gamma_div_two_mul (by positivity : (0 : ℝ) < (n : ℝ) + 2) hs
  have hd_a := hasDerivAt_log_Gamma_div_two_mul (Nat.cast_pos.mpr hn) hs
  have hlog_u_deriv :
      HasDerivAt (fun s' : ℝ ↦ Real.log (u s'))
        (((n : ℝ) * Real.digamma ((n : ℝ) / (2 * s)) -
          ((n : ℝ) + 2) * Real.digamma (((n : ℝ) + 2) / (2 * s))) / (2 * s ^ 2)) s := by
    have hsub := ((hd_b.sub_const (Real.log (n : ℝ))).sub hd_a)
    refine (hsub.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioi.mem_nhds hs] with s' (hs' : 0 < s')
      have hΓb : 0 < Real.Gamma (((n : ℝ) + 2) / (2 * s')) := Real.Gamma_pos_of_pos (by positivity)
      have hΓa : 0 < Real.Gamma ((n : ℝ) / (2 * s')) := Real.Gamma_pos_of_pos (by positivity)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [u, Pi.sub_apply]
      rw [Real.log_div hΓb.ne' (mul_pos hnR hΓa).ne', Real.log_mul hnR.ne' hΓa.ne']
      ring
    · ring
  have hmul := (hasDerivAt_id' s).mul hlog_u_deriv
  refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with s' (hs' : 0 < s')
    dsimp only [Pi.mul_apply, id_eq]
    rw [genGaussianC_def, Real.log_rpow (hu_pos s' hs')]
  · rw [one_mul, hlog_u_val]
    dsimp only [genGaussianDLogC]
    field_simp [hs.ne']

private lemma hasDerivAt_genGaussianC {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (genGaussianC n) (genGaussianC n s * genGaussianDLogC n s) s := by
  have hexp := (hasDerivAt_log_genGaussianC hn hs).exp
  refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with s' (hs' : 0 < s')
    exact (Real.exp_log (genGaussianC_pos hn hs')).symm
  · rw [Real.exp_log (genGaussianC_pos hn hs), mul_comm]

private lemma hasDerivAt_log_genGaussianB {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s' : ℝ ↦ Real.log (genGaussianB n s')) (genGaussianDLogB n s) s := by
  have hlogs : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs.ne'
  have hinv : HasDerivAt (fun s' : ℝ ↦ (n : ℝ) / (2 * s')) (-(n : ℝ) / (2 * s ^ 2)) s := by
    have h1 := (hasDerivAt_inv hs.ne').const_mul ((n : ℝ) / 2)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ ?_)).congr_deriv ?_
    · dsimp; ring
    · field_simp [hs.ne']
  have hprod := hinv.mul (hasDerivAt_log_genGaussianC hn hs)
  have hlogΓ := hasDerivAt_log_Gamma_div_two_mul (Nat.cast_pos.mpr hn) hs
  have hall := ((hlogs.add_const (Real.log (ellipticalDelta n))).add hprod).sub hlogΓ
  refine (hall.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with s' (hs' : 0 < s')
    have hδ := ellipticalDelta_pos hn
    have hc := genGaussianC_pos hn hs'
    have hΓ := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / (2 * s'))
    have hpow : 0 < (genGaussianC n s') ^ ((n : ℝ) / (2 * s')) := Real.rpow_pos_of_pos hc _
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    rw [genGaussianB_def, Real.log_div (by positivity) hΓ.ne',
      Real.log_mul (by positivity) hpow.ne', Real.log_mul hs'.ne' hδ.ne', Real.log_rpow hc]
  · dsimp only [genGaussianDLogB]
    field_simp [hs.ne']
    ring

/-- **Exact shape derivative of `Real.log (genGaussianGenerator n s q)`** for $n > 0, s > 0, q > 0$.
-/
theorem hasDerivAt_log_genGaussianGenerator_shape {n : ℕ} (hn : 0 < n) {s q : ℝ} (hs : 0 < s)
    (hq : 0 < q) :
    HasDerivAt (fun s' : ℝ ↦ Real.log (genGaussianGenerator n s' q))
      (genGaussianShapeScore n s q) s := by
  have hqpow : HasDerivAt (fun s' : ℝ ↦ q ^ s') (q ^ s * Real.log q) s := by
    have hexp := ((hasDerivAt_id' s).mul_const (Real.log q)).exp
    refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ ?_)).congr_deriv ?_
    · dsimp; rw [Real.rpow_def_of_pos hq, mul_comm]
    · rw [Real.rpow_def_of_pos hq, mul_comm s (Real.log q), one_mul]
  have hprod := (hasDerivAt_genGaussianC hn hs).mul hqpow
  have hsub := (hasDerivAt_log_genGaussianB hn hs).sub hprod
  refine (hsub.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with s' (hs' : 0 < s')
    dsimp only [Pi.sub_apply, Pi.mul_apply]
    rw [genGaussianGenerator_def, Real.log_mul (genGaussianB_pos hn hs').ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  · rw [genGaussianShapeScore_def]; ring

private lemma radialPDF_genGaussian_factor {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (f : ℝ → ℝ) {q : ℝ} (hq : 0 < q) :
    f q * radialPDF n (genGaussianGenerator n s) q =
      (s * q ^ (s - 1)) •
        (((genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
          (q ^ s) ^ ((n : ℝ) / (2 * s) - 1) * Real.exp (-(genGaussianC n s * q ^ s))) *
          f ((q ^ s) ^ s⁻¹)) := by
  have hδ := ellipticalDelta_ne_zero hn
  have hqs : (q ^ s) ^ s⁻¹ = q := by
    rw [← Real.rpow_mul hq.le, mul_inv_cancel₀ hs.ne', Real.rpow_one]
  have hrpow : s * q ^ (s - 1) * (q ^ s) ^ ((n : ℝ) / (2 * s) - 1) =
      s * q ^ ((n : ℝ) / 2 - 1) := by
    rw [← Real.rpow_mul hq.le, mul_assoc, ← Real.rpow_add hq]
    congr 2
    field_simp [hs.ne']
    ring
  rw [radialPDF_of_pos hq, genGaussianGenerator_def, genGaussianB_def, hqs, smul_eq_mul]
  calc
    f q * ((ellipticalDelta n)⁻¹ * q ^ ((n : ℝ) / 2 - 1) *
        (s * ellipticalDelta n * (genGaussianC n s) ^ ((n : ℝ) / (2 * s)) /
          Real.Gamma ((n : ℝ) / (2 * s)) * Real.exp (-genGaussianC n s * q ^ s)))
      = ((ellipticalDelta n)⁻¹ * ellipticalDelta n) *
          ((s * q ^ ((n : ℝ) / 2 - 1)) *
            ((genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
              Real.exp (-(genGaussianC n s * q ^ s)) * f q)) := by ring
    _ = (s * q ^ (s - 1)) *
          ((genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
            (q ^ s) ^ ((n : ℝ) / (2 * s) - 1) * Real.exp (-(genGaussianC n s * q ^ s)) *
            f q) := by
        rw [inv_mul_cancel₀ hδ, one_mul, ← hrpow]
        ring

private lemma radialPDF_genGaussian_gammaKernel {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    (genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
        t ^ ((n : ℝ) / (2 * s) - 1) * Real.exp (-(genGaussianC n s * t)) * f (t ^ s⁻¹) =
      genGaussianC n s *
        (((1 : ℝ) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
          (genGaussianC n s * t) ^ ((n : ℝ) / (2 * s) - 1) *
          Real.exp (-(1 * (genGaussianC n s * t)))) •
            f ((genGaussianC n s * t / genGaussianC n s) ^ s⁻¹)) := by
  have hc := genGaussianC_pos hn hs
  have hcpow : genGaussianC n s * (genGaussianC n s * t) ^ ((n : ℝ) / (2 * s) - 1) =
      (genGaussianC n s) ^ ((n : ℝ) / (2 * s)) * t ^ ((n : ℝ) / (2 * s) - 1) := by
    have ha_pos : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
    rw [Real.mul_rpow hc.le ht.le, ← mul_assoc, ← Real.rpow_one_add' hc.le]
    · congr 2; ring
    · linarith
  rw [mul_div_cancel_left₀ _ hc.ne', Real.one_rpow, one_mul, smul_eq_mul]
  calc
    (genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
        t ^ ((n : ℝ) / (2 * s) - 1) * Real.exp (-(genGaussianC n s * t)) * f (t ^ s⁻¹)
      = ((genGaussianC n s) ^ ((n : ℝ) / (2 * s)) * t ^ ((n : ℝ) / (2 * s) - 1)) /
          Real.Gamma ((n : ℝ) / (2 * s)) * Real.exp (-(genGaussianC n s * t)) * f (t ^ s⁻¹) := by
        ring
    _ = genGaussianC n s *
          (1 / Real.Gamma ((n : ℝ) / (2 * s)) *
            (genGaussianC n s * t) ^ ((n : ℝ) / (2 * s) - 1) *
            Real.exp (-(genGaussianC n s * t)) * f (t ^ s⁻¹)) := by
        rw [← hcpow]; ring

/-- **Gamma-measure integrability transfer** for `radialPDF n (genGaussianGenerator n s)` via the
substitution $u = c_{n,s} q^s$. -/
theorem integrableOn_radialPDF_genGaussian_iff {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (f : ℝ → ℝ) :
    IntegrableOn (fun q ↦ f q * radialPDF n (genGaussianGenerator n s) q) (Set.Ioi (0 : ℝ)) ↔
      Integrable (fun u ↦ f ((u / genGaussianC n s) ^ s⁻¹))
        (ProbabilityTheory.gammaMeasure ((n : ℝ) / (2 * s)) 1) := by
  have ha : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  have hc := genGaussianC_pos hn hs
  let H : ℝ → ℝ := fun t ↦
    (genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
      t ^ ((n : ℝ) / (2 * s) - 1) * Real.exp (-(genGaussianC n s * t)) * f (t ^ s⁻¹)
  let G : ℝ → ℝ := fun u ↦
    ((1 : ℝ) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
      u ^ ((n : ℝ) / (2 * s) - 1) * Real.exp (-(1 * u))) •
        f ((u / genGaussianC n s) ^ s⁻¹)
  have heq1 : IntegrableOn (fun q ↦ f q * radialPDF n (genGaussianGenerator n s) q) (Ioi 0) ↔
      IntegrableOn (fun q ↦ (|s| * q ^ (s - 1)) • H (q ^ s)) (Ioi 0) :=
    integrableOn_congr_fun (fun q hq ↦ by
      rw [abs_of_pos hs]
      exact radialPDF_genGaussian_factor hn hs f hq) measurableSet_Ioi
  have heq2 : IntegrableOn H (Ioi 0) ↔
      IntegrableOn (fun t ↦ genGaussianC n s * G (genGaussianC n s * t)) (Ioi 0) :=
    integrableOn_congr_fun (fun t ht ↦ radialPDF_genGaussian_gammaKernel hn hs f ht)
      measurableSet_Ioi
  have heq3 : IntegrableOn (fun t ↦ genGaussianC n s * G (genGaussianC n s * t)) (Ioi 0) ↔
      IntegrableOn (fun t ↦ G (genGaussianC n s * t)) (Ioi 0) :=
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _
  rw [heq1, integrableOn_Ioi_comp_rpow_iff H hs.ne', heq2, heq3,
    integrableOn_Ioi_comp_mul_left_iff G 0 hc, mul_zero,
    TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha one_pos]

/-- **Gamma-measure integral transfer** for `radialPDF n (genGaussianGenerator n s)` via
$u = c_{n,s} q^s$. -/
theorem integral_radialPDF_genGaussian_eq_gammaMeasure {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (f : ℝ → ℝ) :
    ∫ q in Set.Ioi (0 : ℝ), f q * radialPDF n (genGaussianGenerator n s) q =
      ∫ u, f ((u / genGaussianC n s) ^ s⁻¹)
        ∂(ProbabilityTheory.gammaMeasure ((n : ℝ) / (2 * s)) 1) := by
  have ha : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  have hc := genGaussianC_pos hn hs
  let H : ℝ → ℝ := fun t ↦
    (genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
      t ^ ((n : ℝ) / (2 * s) - 1) * Real.exp (-(genGaussianC n s * t)) * f (t ^ s⁻¹)
  let G : ℝ → ℝ := fun u ↦
    ((1 : ℝ) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) *
      u ^ ((n : ℝ) / (2 * s) - 1) * Real.exp (-(1 * u))) •
        f ((u / genGaussianC n s) ^ s⁻¹)
  calc
    ∫ q in Ioi (0 : ℝ), f q * radialPDF n (genGaussianGenerator n s) q
      = ∫ q in Ioi (0 : ℝ), (s * q ^ (s - 1)) • H (q ^ s) :=
        setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ radialPDF_genGaussian_factor hn hs f hq
    _ = ∫ t in Ioi (0 : ℝ), H t := integral_comp_rpow_Ioi_of_pos (g := H) hs
    _ = ∫ t in Ioi (0 : ℝ), genGaussianC n s * G (genGaussianC n s * t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
          radialPDF_genGaussian_gammaKernel hn hs f ht
    _ = genGaussianC n s * ∫ t in Ioi (0 : ℝ), G (genGaussianC n s * t) := integral_const_mul _ _
    _ = genGaussianC n s * ((genGaussianC n s)⁻¹ * ∫ u in Ioi (0 : ℝ), G u) := by
        rw [integral_comp_mul_left_Ioi G 0 hc, mul_zero, smul_eq_mul]
    _ = ∫ u in Ioi (0 : ℝ), G u := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ = ∫ u, f ((u / genGaussianC n s) ^ s⁻¹)
          ∂(ProbabilityTheory.gammaMeasure ((n : ℝ) / (2 * s)) 1) :=
        (TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha one_pos _).symm

end GenGaussianUnknownS

/-! ### 3. Generalized Gaussian Shape FIM, Cross Coefficient, and Strict Negativity -/

section GenGaussianCrossAndShapeFIM

/-- Scalar cross-coefficient $w_n(s)$ between covariance and shape scores for
`genGaussianGenerator`. -/
def genGaussianCrossW (n : ℕ) (s : ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ *
    ∫ q in Set.Ioi (0 : ℝ),
      (q * ellipticalPhi (genGaussianGenerator n s) q - (n : ℝ)) *
        genGaussianShapeScore n s q * radialPDF n (genGaussianGenerator n s) q

/-- Definitional expansion of `genGaussianCrossW`. -/
theorem genGaussianCrossW_def (n : ℕ) (s : ℝ) :
    genGaussianCrossW n s =
      (2 * (n : ℝ))⁻¹ *
        ∫ q in Set.Ioi (0 : ℝ),
          (q * ellipticalPhi (genGaussianGenerator n s) q - (n : ℝ)) *
            genGaussianShapeScore n s q * radialPDF n (genGaussianGenerator n s) q := by
  rfl

/-- `genGaussianCrossW n s` coincides with `ellipticalCrossW` on
`s3 q () = genGaussianShapeScore n s q`. -/
theorem genGaussianCrossW_eq_ellipticalCrossW (n : ℕ) (s : ℝ) :
    genGaussianCrossW n s =
      ellipticalCrossW n (genGaussianGenerator n s)
        (fun q (_ : Fin 1) ↦ genGaussianShapeScore n s q)
        0 := by
  rw [genGaussianCrossW_def, ellipticalCrossW_def]

/-- Shape Fisher information $I_{33}(s) = \mathrm{E}[s_s(\mathcal{Q})^2]$ for the generalized
Gaussian generator. -/
def genGaussianShapeFIM (n : ℕ) (s : ℝ) : ℝ :=
  ∫ q in Set.Ioi (0 : ℝ),
    (genGaussianShapeScore n s q) ^ 2 * radialPDF n (genGaussianGenerator n s) q

/-- Definitional expansion of `genGaussianShapeFIM`. -/
theorem genGaussianShapeFIM_def (n : ℕ) (s : ℝ) :
    genGaussianShapeFIM n s =
      ∫ q in Set.Ioi (0 : ℝ),
        (genGaussianShapeScore n s q) ^ 2 * radialPDF n (genGaussianGenerator n s) q := by
  rfl

/-- Nuisance-parameter coefficient $a_{3,n}(s) = -w_n(s)^2 / I_{33}(s)$ for unknown shape $s$. -/
def genGaussianShapeA3 (n : ℕ) (s : ℝ) : ℝ :=
  -(genGaussianCrossW n s) ^ 2 / genGaussianShapeFIM n s

/-- Definitional expansion of `genGaussianShapeA3`. -/
theorem genGaussianShapeA3_def (n : ℕ) (s : ℝ) :
    genGaussianShapeA3 n s = -(genGaussianCrossW n s) ^ 2 / genGaussianShapeFIM n s := by
  rfl

/-- Link between `genGaussianShapeA3` and `ellipticalA3` for `1 × 1` `I₃₃`. -/
theorem genGaussianShapeA3_eq_ellipticalA3 (n : ℕ) (s : ℝ) :
    genGaussianShapeA3 n s =
      ellipticalA3 (fun _ : Fin 1 ↦ genGaussianCrossW n s)
        (Matrix.of fun (_ _ : Fin 1) ↦ genGaussianShapeFIM n s) := by
  let I₃₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ genGaussianShapeFIM n s
  have hinv : I₃₃⁻¹ = Matrix.of fun _ _ ↦ (genGaussianShapeFIM n s)⁻¹ := by
    by_cases h0 : genGaussianShapeFIM n s = 0
    · simp only [I₃₃, h0, inv_zero]
      change (0 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 0
      simp
    · exact Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i; fin_cases j
        simp [I₃₃, Matrix.mul_apply, mul_inv_cancel₀ h0])
  rw [genGaussianShapeA3_def, ellipticalA3_def, hinv]
  simp only [sq, div_eq_mul_inv, neg_mul, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Matrix.mulVec, Matrix.of_apply, Finset.sum_const, Finset.card_singleton, one_smul,
    neg_inj]
  ring

/-- Change-of-variables expression for `genGaussianShapeScore` in the Gamma coordinate
$u = c_{n,s} q^s$. -/
theorem genGaussianShapeScore_in_u (n : ℕ) {s : ℝ} (hs : 0 < s) {u : ℝ} (hu : 0 < u)
    (hn : 0 < n) :
    let c := genGaussianC n s
    let a := (n : ℝ) / (2 * s)
    let M := (((n : ℝ) + 2) / 2) *
      (Real.digamma ((n : ℝ) / (2 * s)) - Real.digamma (((n : ℝ) + 2) / (2 * s)))
    genGaussianShapeScore n s ((u / c) ^ s⁻¹) =
      s⁻¹ * (1 - u * (Real.log u - Real.digamma a) - (u - a) * M) := by
  intro c a M
  have hc := genGaussianC_pos hn hs
  have hq_pos : 0 < u / c := div_pos hu hc
  have hqs : ((u / c) ^ s⁻¹) ^ s = u / c := by
    rw [← Real.rpow_mul hq_pos.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have hlog_q : Real.log ((u / c) ^ s⁻¹) = s⁻¹ * (Real.log u - Real.log c) := by
    rw [Real.log_rpow hq_pos, Real.log_div hu.ne' hc.ne']
  have hcqs : c * ((u / c) ^ s⁻¹) ^ s = u := by
    rw [hqs, mul_div_cancel₀ _ hc.ne']
  have hdC : genGaussianDLogC n s =
      s⁻¹ * (Real.log c + M - Real.digamma a) := by
    dsimp only [genGaussianDLogC, c, a, M]
    field_simp [hs.ne']
    ring
  have hdB : genGaussianDLogB n s = s⁻¹ * (1 + a * M) := by
    dsimp only [genGaussianDLogB]
    rw [hdC]
    dsimp only [c, a, M]
    field_simp [hs.ne']
    ring
  rw [genGaussianShapeScore_def]
  change genGaussianDLogB n s - c * ((u / c) ^ s⁻¹) ^ s * (genGaussianDLogC n s +
    Real.log ((u / c) ^ s⁻¹)) = _
  rw [hcqs, hdB, hdC, hlog_q]
  ring

/-- Change-of-variables expression for $q\varphi(q) - n$ in the Gamma coordinate
$u = c_{n,s} q^s$. -/
theorem mul_ellipticalPhi_sub_in_u {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) {u : ℝ}
    (hu : 0 < u) :
    let c := genGaussianC n s
    let a := (n : ℝ) / (2 * s)
    ((u / c) ^ s⁻¹ * ellipticalPhi (genGaussianGenerator n s) ((u / c) ^ s⁻¹) - (n : ℝ)) =
      2 * s * (u - a) := by
  intro c a
  have hc := genGaussianC_pos hn hs
  have hq_pos : 0 < (u / c) ^ s⁻¹ := Real.rpow_pos_of_pos (div_pos hu hc) _
  rw [mul_ellipticalPhi_genGaussianGenerator hn hs hq_pos, ← Real.rpow_mul (div_pos hu hc).le,
    inv_mul_cancel₀ hs.ne', Real.rpow_one]
  dsimp only [c, a]
  field_simp [hc.ne', hs.ne']

private lemma integrable_poly_log_gamma {a : ℝ} (ha : 0 < a) (k m : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ k * Real.log u ^ m) (ProbabilityTheory.gammaMeasure a 1) :=
  PaperLib.ProbabilityTheory.integrable_pow_mul_log_pow_gammaMeasure ha one_pos k m

/-- Integrability of `(genGaussianShapeScore n s q) ^ 2 * radialPDF n (genGaussianGenerator n s) q`
on $(0, \infty)$ for all $n > 0$ and $s > 0$, ensuring finiteness of the shape Fisher information
$I_{33}(s)$. -/
theorem integrableOn_genGaussianShapeScore_sq {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun q ↦ (genGaussianShapeScore n s q) ^ 2 * radialPDF n (genGaussianGenerator n s) q)
      (Set.Ioi (0 : ℝ)) := by
  have ha : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  let a := (n : ℝ) / (2 * s)
  let M := (((n : ℝ) + 2) / 2) *
    (Real.digamma ((n : ℝ) / (2 * s)) - Real.digamma (((n : ℝ) + 2) / (2 * s)))
  let A : ℝ := s⁻¹ * (1 + a * M)
  let B : ℝ := s⁻¹ * (M - Real.digamma a)
  let D : ℝ := s⁻¹
  rw [integrableOn_radialPDF_genGaussian_iff hn hs]
  have hpoly : Integrable (fun u : ℝ ↦ (A - B * u - D * (u * Real.log u)) ^ 2)
      (ProbabilityTheory.gammaMeasure a 1) := by
    have h00 := (integrable_poly_log_gamma ha 0 0).const_mul (A ^ 2)
    have h10 := (integrable_poly_log_gamma ha 1 0).const_mul (2 * A * B)
    have h20 := (integrable_poly_log_gamma ha 2 0).const_mul (B ^ 2)
    have h11 := (integrable_poly_log_gamma ha 1 1).const_mul (2 * A * D)
    have h21 := (integrable_poly_log_gamma ha 2 1).const_mul (2 * B * D)
    have h22 := (integrable_poly_log_gamma ha 2 2).const_mul (D ^ 2)
    refine (((((h00.sub h10).add h20).sub h11).add h21).add h22).congr ?_
    filter_upwards with u
    simp only [Pi.add_apply, Pi.sub_apply, pow_zero, pow_one, mul_one]
    ring
  refine hpoly.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a 1] with u hu
  rw [genGaussianShapeScore_in_u n hs hu hn]
  dsimp only [A, B, D, a, M]
  ring

/-- Integrability of `genGaussianShapeScore n s q * radialPDF n (genGaussianGenerator n s) q` on
$(0, \infty)$ for all $n > 0$ and $s > 0$. -/
theorem integrableOn_genGaussianShapeScore {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun q ↦ genGaussianShapeScore n s q * radialPDF n (genGaussianGenerator n s) q)
      (Set.Ioi (0 : ℝ)) := by
  have ha : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  let a := (n : ℝ) / (2 * s)
  let M := (((n : ℝ) + 2) / 2) *
    (Real.digamma ((n : ℝ) / (2 * s)) - Real.digamma (((n : ℝ) + 2) / (2 * s)))
  let A : ℝ := s⁻¹ * (1 + a * M)
  let B : ℝ := s⁻¹ * (M - Real.digamma a)
  let D : ℝ := s⁻¹
  rw [integrableOn_radialPDF_genGaussian_iff hn hs]
  have hpoly : Integrable (fun u : ℝ ↦ A - B * u - D * (u * Real.log u))
      (ProbabilityTheory.gammaMeasure a 1) := by
    have h00 := (integrable_poly_log_gamma ha 0 0).const_mul A
    have h10 := (integrable_poly_log_gamma ha 1 0).const_mul B
    have h11 := (integrable_poly_log_gamma ha 1 1).const_mul D
    refine ((h00.sub h10).sub h11).congr ?_
    filter_upwards with u
    simp only [Pi.sub_apply, pow_zero, pow_one, mul_one]
  refine hpoly.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a 1] with u hu
  rw [genGaussianShapeScore_in_u n hs hu hn]
  dsimp only [A, B, D, a, M]
  ring

/-- Integrability of `q * ellipticalPhi (genGaussianGenerator n s) q * genGaussianShapeScore n s q`
against `radialPDF n (genGaussianGenerator n s) q` on $(0, \infty)$ for all $n > 0$ and $s > 0$. -/
theorem integrableOn_mul_phi_genGaussianShapeScore {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun q ↦ (q * ellipticalPhi (genGaussianGenerator n s) q) * genGaussianShapeScore n s q *
        radialPDF n (genGaussianGenerator n s) q) (Set.Ioi (0 : ℝ)) := by
  have ha : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  let a := (n : ℝ) / (2 * s)
  let M := (((n : ℝ) + 2) / 2) *
    (Real.digamma ((n : ℝ) / (2 * s)) - Real.digamma (((n : ℝ) + 2) / (2 * s)))
  let A : ℝ := 2 * (1 + a * M)
  let B : ℝ := 2 * (M - Real.digamma a)
  rw [integrableOn_radialPDF_genGaussian_iff hn hs]
  have hpoly : Integrable (fun u : ℝ ↦ A * u - B * u ^ 2 - 2 * (u ^ 2 * Real.log u))
      (ProbabilityTheory.gammaMeasure a 1) := by
    have h10 := (integrable_poly_log_gamma ha 1 0).const_mul A
    have h20 := (integrable_poly_log_gamma ha 2 0).const_mul B
    have h21 := (integrable_poly_log_gamma ha 2 1).const_mul (2 : ℝ)
    refine ((h10.sub h20).sub h21).congr ?_
    filter_upwards with u
    simp only [Pi.sub_apply, pow_zero, pow_one, mul_one]
  refine hpoly.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a 1] with u hu
  have hc := genGaussianC_pos hn hs
  have hq_pos : 0 < (u / genGaussianC n s) ^ s⁻¹ := Real.rpow_pos_of_pos (div_pos hu hc) _
  rw [mul_ellipticalPhi_genGaussianGenerator hn hs hq_pos,
    ← Real.rpow_mul (div_pos hu hc).le, inv_mul_cancel₀ hs.ne', Real.rpow_one,
    mul_assoc (2 * s), mul_div_cancel₀ _ hc.ne', genGaussianShapeScore_in_u n hs hu hn]
  dsimp only [A, B, a, M]
  field_simp [hs.ne']
  ring

/-- Linear independence of $1$, $u$, and $u \ln u$ on $(0, \infty)$. -/
theorem linear_indep_one_u_u_log_u {α β γ : ℝ} (hγ : γ ≠ 0) :
    ¬ ∀ u > 0, α + β * u + γ * (u * Real.log u) = 0 := by
  intro h
  have h1 := h 1 zero_lt_one
  have h2 := h 2 zero_lt_two
  have h4 := h 4 (by norm_num)
  rw [Real.log_one, mul_zero, mul_zero, add_zero, mul_one] at h1
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at h4
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hzero : 2 * γ * Real.log 2 = 0 := by linarith
  exact hlog2.ne' (by
    have := mul_eq_zero.mp hzero
    rcases this with h2γ | hlog
    · exact absurd (by linarith : γ = 0) hγ
    · exact hlog)

/-- A function continuous on $(0, \infty)$ that vanishes a.e. on $(0, \infty)$ vanishes pointwise
on $(0, \infty)$. -/
theorem eq_zero_of_continuousOn_Ioi_of_ae_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi (0 : ℝ)))
    (hae : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0) {q : ℝ} (hq : 0 < q) : f q = 0 := by
  by_contra hne
  have hcont : ContinuousAt f q := hf.continuousAt (isOpen_Ioi.mem_nhds hq)
  have hnhds : Set.Ioi (0 : ℝ) ∩ {x | f x ≠ 0} ∈ 𝓝 q :=
    Filter.inter_mem (isOpen_Ioi.mem_nhds hq) (hcont.eventually_ne hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hpos : 0 < volume (Metric.ball q δ) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ)
  have hzero : volume (Metric.ball q δ) = 0 := by
    have hsub_ioi : Metric.ball q δ ⊆ Set.Ioi (0 : ℝ) :=
      hball.trans Set.inter_subset_left
    have hsub_ne : Metric.ball q δ ⊆ {x | f x ≠ 0} :=
      hball.trans Set.inter_subset_right
    have hae' : (volume.restrict (Set.Ioi (0 : ℝ))) {x | f x ≠ 0} = 0 := ae_iff.mp hae
    have hle : volume (Metric.ball q δ) ≤ (volume.restrict (Set.Ioi (0 : ℝ))) {x | f x ≠ 0} := by
      rw [← Set.inter_eq_left.mpr hsub_ioi, ← Measure.restrict_apply measurableSet_ball]
      exact measure_mono hsub_ne
    rw [← le_zero_iff]
    exact hle.trans hae'.le
  exact hpos.ne' hzero

/-- Strict positivity of the generalized Gaussian shape Fisher information
$I_{33}(s) > 0$ for all $n > 0$ and $s > 0$. -/
theorem genGaussianShapeFIM_pos {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    0 < genGaussianShapeFIM n s := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun q ↦ (genGaussianShapeScore n s q) ^ 2 * radialPDF n (genGaussianGenerator n s) q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
    exact mul_nonneg (sq_nonneg _)
      (radialPDF_nonneg hn (fun t _ ↦ (genGaussianGenerator_pos hn hs t).le) q)
  have hint := integrableOn_genGaussianShapeScore_sq hn hs
  have h0_le : 0 ≤ genGaussianShapeFIM n s :=
    setIntegral_nonneg measurableSet_Ioi fun q hq ↦
      mul_nonneg (sq_nonneg _) (radialPDF_pos hn hq (genGaussianGenerator_pos hn hs q)).le
  rcases eq_or_lt_of_le h0_le with heq | hlt
  · exfalso
    have hae : (fun q ↦ (genGaussianShapeScore n s q) ^ 2 *
        radialPDF n (genGaussianGenerator n s) q) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq.symm
    have hscore_ae : genGaussianShapeScore n s =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with q hq hq0
      have hrad := radialPDF_pos hn hq (genGaussianGenerator_pos hn hs q)
      have hsq : (genGaussianShapeScore n s q) ^ 2 = 0 :=
        (mul_eq_zero.mp hq0).resolve_right hrad.ne'
      exact sq_eq_zero_iff.mp hsq
    have hcont : ContinuousOn (genGaussianShapeScore n s) (Set.Ioi (0 : ℝ)) := by
      refine continuousOn_const.sub ((continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ hq ↦ Or.inl (ne_of_gt hq))).mul
          (continuousOn_const.add (continuousOn_log.mono fun _ hq ↦ ne_of_gt hq)))
    have hscore_all : ∀ q > 0, genGaussianShapeScore n s q = 0 :=
      fun q hq ↦ eq_zero_of_continuousOn_Ioi_of_ae_zero hcont hscore_ae hq
    let a := (n : ℝ) / (2 * s)
    let M := (((n : ℝ) + 2) / 2) *
      (Real.digamma ((n : ℝ) / (2 * s)) - Real.digamma (((n : ℝ) + 2) / (2 * s)))
    have hlin : ∀ u > 0,
        (s⁻¹ * (1 + a * M)) + (s⁻¹ * (Real.digamma a - M)) * u +
          (-s⁻¹) * (u * Real.log u) = 0 := by
      intro u hu
      have hc := genGaussianC_pos hn hs
      have hq_pos : 0 < (u / genGaussianC n s) ^ s⁻¹ := Real.rpow_pos_of_pos (div_pos hu hc) _
      have h0 := hscore_all _ hq_pos
      rw [genGaussianShapeScore_in_u n hs hu hn] at h0
      linear_combination h0
    exact linear_indep_one_u_u_log_u (neg_ne_zero.mpr (inv_ne_zero hs.ne')) hlin
  · exact hlt

/-- **Exact digamma closed form for `genGaussianCrossW`** (`n > 0`, `s > 0`):
$w_n(s) = -\frac{n(n+2)(\psi(n/(2s)) - \psi((n+2)/(2s))) + 2n + 4s}{4 n s}$. -/
theorem genGaussianCrossW_eq_digamma {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    genGaussianCrossW n s =
      -((n : ℝ) * ((n : ℝ) + 2) *
          (Real.digamma ((n : ℝ) / (2 * s)) - Real.digamma (((n : ℝ) + 2) / (2 * s))) +
        2 * (n : ℝ) + 4 * s) / (4 * (n : ℝ) * s) := by
  have ha : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((n : ℝ) / (2 * s)) 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha one_pos
  let a : ℝ := (n : ℝ) / (2 * s)
  let M : ℝ := (((n : ℝ) + 2) / 2) *
    (Real.digamma ((n : ℝ) / (2 * s)) - Real.digamma (((n : ℝ) + 2) / (2 * s)))
  let μ := ProbabilityTheory.gammaMeasure a 1
  rw [genGaussianCrossW_def, integral_radialPDF_genGaussian_eq_gammaMeasure hn hs]
  have h1 : Integrable (fun u : ℝ ↦ 2 * u) μ :=
    ((integrable_poly_log_gamma ha 1 0).congr
      (Eventually.of_forall fun u ↦ by simp)).const_mul 2
  have h0 : Integrable (fun _ : ℝ ↦ (2 * a : ℝ)) μ := integrable_const _
  have h21 : Integrable (fun u : ℝ ↦ 2 * (u ^ 2 * Real.log u)) μ :=
    ((integrable_poly_log_gamma ha 2 1).congr
      (Eventually.of_forall fun u ↦ by simp)).const_mul 2
  have h20 : Integrable (fun u : ℝ ↦ (2 * Real.digamma a) * u ^ 2) μ :=
    ((integrable_poly_log_gamma ha 2 0).congr
      (Eventually.of_forall fun u ↦ by simp)).const_mul _
  have h11 : Integrable (fun u : ℝ ↦ (2 * a) * (u * Real.log u)) μ :=
    ((integrable_poly_log_gamma ha 1 1).congr
      (Eventually.of_forall fun u ↦ by simp)).const_mul _
  have h10 : Integrable (fun u : ℝ ↦ (2 * a * Real.digamma a) * u) μ :=
    ((integrable_poly_log_gamma ha 1 0).congr
      (Eventually.of_forall fun u ↦ by simp)).const_mul _
  have hsq : Integrable (fun u : ℝ ↦ (2 * M) * (u - a) ^ 2) μ := by
    have hmem : MemLp (fun u : ℝ ↦ u - a) 2 μ :=
      (TauCeti.Probability.memLp_id_gammaMeasure ha one_pos).sub (memLp_const a)
    exact hmem.integrable_sq.const_mul (2 * M)
  have hpt : (fun u : ℝ ↦
      (2 * u - 2 * a) -
        ((2 * (u ^ 2 * Real.log u) - (2 * Real.digamma a) * u ^ 2) -
          ((2 * a) * (u * Real.log u) - (2 * a * Real.digamma a) * u)) -
        (2 * M) * (u - a) ^ 2) =ᵐ[μ]
      (fun u : ℝ ↦
        ((u / genGaussianC n s) ^ s⁻¹ *
            ellipticalPhi (genGaussianGenerator n s) ((u / genGaussianC n s) ^ s⁻¹) - (n : ℝ)) *
          genGaussianShapeScore n s ((u / genGaussianC n s) ^ s⁻¹)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a 1] with u hu
    rw [mul_ellipticalPhi_sub_in_u hn hs hu, genGaussianShapeScore_in_u n hs hu hn]
    dsimp only [a, M]
    field_simp [hs.ne']
  rw [← integral_congr_ae hpt]
  have hi_u : Integrable (fun u : ℝ ↦ 2 * u - 2 * a) μ := h1.sub h0
  have hi_top : Integrable (fun u : ℝ ↦
      2 * (u ^ 2 * Real.log u) - (2 * Real.digamma a) * u ^ 2) μ := h21.sub h20
  have hi_bot : Integrable (fun u : ℝ ↦
      (2 * a) * (u * Real.log u) - (2 * a * Real.digamma a) * u) μ := h11.sub h10
  have hi_mid : Integrable (fun u : ℝ ↦
      (2 * (u ^ 2 * Real.log u) - (2 * Real.digamma a) * u ^ 2) -
        ((2 * a) * (u * Real.log u) - (2 * a * Real.digamma a) * u)) μ :=
    (hi_top.sub hi_bot).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply])
  have hi_u_mid : Integrable (fun u : ℝ ↦
      (2 * u - 2 * a) -
        ((2 * (u ^ 2 * Real.log u) - (2 * Real.digamma a) * u ^ 2) -
          ((2 * a) * (u * Real.log u) - (2 * a * Real.digamma a) * u))) μ :=
    (hi_u.sub hi_mid).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply])
  rw [integral_sub hi_u_mid hsq, integral_sub hi_u hi_mid, integral_sub h1 h0,
    integral_sub hi_top hi_bot, integral_sub h21 h20, integral_sub h11 h10]
  have he_u : ∫ u : ℝ, 2 * u ∂μ = 2 * a := by
    rw [integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure ha one_pos, div_one]
  have he_c : ∫ _ : ℝ, (2 * a : ℝ) ∂μ = 2 * a := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have he_21 : ∫ u : ℝ, 2 * (u ^ 2 * Real.log u) ∂μ =
      2 * (a * (a + 1) * Real.digamma (a + 2)) := by
    rw [integral_const_mul]
    have ha' : 0 < a := ha
    have hlog2 := PaperLib.ProbabilityTheory.integral_pow_mul_log_gammaMeasure ha' one_pos 2
    simp only [Nat.cast_ofNat, one_pow, mul_one] at hlog2
    rw [hlog2, Real.log_one, sub_zero, show a + 2 = (a + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one ha'.ne']
    have hΓa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
    field_simp [hΓa]
  have he_20 : ∫ u : ℝ, (2 * Real.digamma a) * u ^ 2 ∂μ =
      (2 * Real.digamma a) * (a * (a + 1)) := by
    rw [integral_const_mul, TauCeti.Probability.integral_sq_gammaMeasure ha one_pos, one_pow,
      div_one]
  have he_11 : ∫ u : ℝ, (2 * a) * (u * Real.log u) ∂μ =
      (2 * a) * (a * Real.digamma (a + 1)) := by
    rw [integral_const_mul,
      PaperLib.ProbabilityTheory.integral_id_mul_log_gammaMeasure ha one_pos,
      div_one, Real.log_one, sub_zero]
  have he_10 : ∫ u : ℝ, (2 * a * Real.digamma a) * u ∂μ =
      (2 * a * Real.digamma a) * a := by
    rw [integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure ha one_pos, div_one]
  have he_sq : ∫ u : ℝ, (2 * M) * (u - a) ^ 2 ∂μ = 2 * M * a := by
    rw [integral_const_mul]
    have hmean : (∫ u : ℝ, u ∂μ) = a := by
      rw [TauCeti.Probability.integral_id_gammaMeasure ha one_pos, div_one]
    have hvar : ProbabilityTheory.variance id μ = a := by
      rw [TauCeti.Probability.variance_id_gammaMeasure ha one_pos, one_pow, div_one]
    have hveq : (∫ u : ℝ, (u - a) ^ 2 ∂μ) = a := by
      calc
        (∫ u : ℝ, (u - a) ^ 2 ∂μ)
          = ∫ u : ℝ, (u - ∫ x : ℝ, x ∂μ) ^ 2 ∂μ := by rw [hmean]
        _ = ProbabilityTheory.variance id μ :=
            (ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable).symm
        _ = a := hvar
    rw [hveq, mul_assoc]
  have hdig1 : Real.digamma (a + 1) = Real.digamma a + 1 / a :=
    Real.digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdig2 : Real.digamma (a + 2) = Real.digamma a + 1 / a + 1 / (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by ring,
      Real.digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m], hdig1]
  rw [he_u, he_c, he_21, he_20, he_11, he_10, he_sq, hdig2, hdig1]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp only [a, M]
  field_simp [hs.ne', hnR, show (n : ℝ) / (2 * s) + 1 ≠ 0 by positivity]
  ring

/-- At the Gaussian parameter $s = 1$, $w_n(1) = 0$ for all $n > 0$. -/
@[simp, grind =]
theorem genGaussianCrossW_one {n : ℕ} (hn : 0 < n) : genGaussianCrossW n 1 = 0 := by
  rw [genGaussianCrossW_eq_digamma hn one_pos]
  have harg : (0 : ℝ) < (n : ℝ) / (2 * 1) := by positivity
  have hdig : Real.digamma (((n : ℝ) + 2) / (2 * 1)) =
      Real.digamma ((n : ℝ) / (2 * 1)) + 1 / ((n : ℝ) / (2 * 1)) := by
    rw [show ((n : ℝ) + 2) / (2 * 1) = (n : ℝ) / (2 * 1) + 1 by ring]
    exact Real.digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, harg]
  rw [hdig]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hnR]
  ring

/-- At $s = 1$, the nuisance coefficient $a_{3,n}(1) = 0$ for all $n > 0$. -/
@[simp, grind =]
theorem genGaussianShapeA3_one {n : ℕ} (hn : 0 < n) : genGaussianShapeA3 n 1 = 0 := by
  rw [genGaussianShapeA3_def, genGaussianCrossW_one hn, sq, mul_zero, neg_zero, zero_div]

end GenGaussianCrossAndShapeFIM

end Papers.arxiv_2604_06974
