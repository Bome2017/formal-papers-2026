module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2605_11944.VariationalEnergy

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Block Coordinate Descent and Weighted Conditional Flow Matching

This module formalizes in Lean with standard axioms the block coordinate descent convergence and
weighted Conditional Flow Matching (CFM) / conditional covariance update theory from
`arXiv:2605.11944`:
1. Monotone energy decrease and geometric `(1 - α)^k` uniform convergence modulo constant gauge of
   block coordinate descent (`bcdIterA`, `bcdIterB`) on `weakTiltingEnergy`.
2. Weighted CFM least-squares optimality `\eqref{eq:weighted_cfm_lsq}` (`weightedBridgeField`,
   `unweightedBridgeField`, `bridgeDen`, `bridgeNum`), pointwise and integrated Pythagorean MSE
   decomposition, `L²` conditional expectation optimality (`condExp_minimizes_l2_sq`), and
   equivalence to unweighted CFM under Gibbs tilting `w`-density reweighting.
3. Continuous covariance ODE `\eqref{eq:beta_cov_update}`
   (`hasDerivAt_unweightedBridgeField_tilted_eq_condCovBridge`) for exponentially tilted couplings
   `π_t = exp(Φ_t) • π₀`.
4. Normalized discrete covariance update `\eqref{eq:cov_update_app}`
   (`weightedBridgeField_eq_add_inv_smul_condCov`) and exact characterization of when the
   unnormalized formula holds without the `(condExpBridge π p_s w z)⁻¹` factor
   (`weightedBridgeField_eq_add_condCov_iff`).

## Main declarations

- `Papers.«arxiv-2605.11944».bcdIterA`, `Papers.«arxiv-2605.11944».bcdIterB`,
  `Papers.«arxiv-2605.11944».weakTiltingEnergy_bcd_monotone`,
  `Papers.«arxiv-2605.11944».bcdIter_converges_mod_gauge`.
- `Papers.«arxiv-2605.11944».bridgeDen`, `Papers.«arxiv-2605.11944».bridgeNum`,
  `Papers.«arxiv-2605.11944».weightedBridgeField`,
  `Papers.«arxiv-2605.11944».unweightedBridgeField`,
  `Papers.«arxiv-2605.11944».condExpBridge`, `Papers.«arxiv-2605.11944».condCovBridge`.
- `Papers.«arxiv-2605.11944».condExp_minimizes_l2_sq`,
  `Papers.«arxiv-2605.11944».weightedBridgeField_minimizes_pointwise_mse`,
  `Papers.«arxiv-2605.11944».weightedBridgeField_minimizes_integrated_mse`,
  `Papers.«arxiv-2605.11944».weightedBridgeField_eq_unweightedBridgeField_withDensity`.
- `Papers.«arxiv-2605.11944».hasDerivAt_unweightedBridgeField_tilted_eq_condCovBridge`,
  `Papers.«arxiv-2605.11944».weightedBridgeField_eq_add_inv_smul_condCov`,
  `Papers.«arxiv-2605.11944».weightedBridgeField_eq_add_condCov_iff`.

## Source correspondence

- `main.tex`: Section 4.3 (`\label{subsec:sampling_along_tilting}`,
  `\eqref{eq:weighted_cfm_lsq}`), Appendix D (`\label{prop:energy_wellposed}` BCD convergence),
  Appendix E (`\label{app:tilted_vector_fields_derivation}`, `\eqref{eq:beta_cov_update}`).
- `appendix.tex`: Appendix Q.2 (`\eqref{eq:cov_update_app}`).

## Formalization notes

- `appendix.tex`, Appendix Q.2, equation `\eqref{eq:cov_update_app}`:
  the first-order optimality condition for the weighted CFM objective gives
  `β^{k+1}_s(z) = β^k_s(z) + (𝔼[w_k | I_s = z])⁻¹ Cov[w_k, İ_s | I_s = z]`. Without dividing by
  `𝔼[w_k | I_s = z]`, the unnormalized formula `β^k_s(z) + Cov[w_k, İ_s | I_s = z]` fails whenever
  `Cov[w_k, İ_s | I_s = z] ≠ 0` and `𝔼[w_k | I_s = z] ≠ 1` (see
  `Papers/arxiv-2605.11944/README.md`).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

private lemma fstOnW {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) :
    ContinuousOn (fun z : Euclid d × Euclid d ↦ f z.1) (Ω.carrier ×ˢ Ω.carrier) :=
  hf.comp continuousOn_fst fun _ hz ↦ hz.1
private lemma sndOnW {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) :
    ContinuousOn (fun z : Euclid d × Euclid d ↦ f z.2) (Ω.carrier ×ˢ Ω.carrier) :=
  hf.comp continuousOn_snd fun _ hz ↦ hz.2
private lemma intOnProdW {d : ℕ} (Ω : CompactStateSpace d) {F : Euclid d × Euclid d → ℝ}
    (hF : ContinuousOn F (Ω.carrier ×ˢ Ω.carrier)) :
    IntegrableOn F (Ω.carrier ×ˢ Ω.carrier) volume :=
  hF.integrableOn_compact (Ω.isCompact.prod Ω.isCompact)

/-! ### 1. Block coordinate descent monotonicity and convergence modulo gauge -/

section BlockCoordinateDescent

variable {d : ℕ} {Ω : CompactStateSpace d} (C : PositiveCouplingOn Ω)

/-- Block coordinate descent `a`-iterate starting from `b₀` with `(ζ, η)`: `a^k = ζ - T b^k`. -/
def bcdIterA (ζ η b₀ : Euclid d → ℝ) : ℕ → Euclid d → ℝ
  | 0 => fun x ↦ ζ x - tiltingOpT C b₀ x
  | k + 1 => fun x ↦
      ζ x - tiltingOpT C (fun y ↦ η y - tiltingOpS C (bcdIterA ζ η b₀ k) y) x

/-- Block coordinate descent `b`-iterate starting from `b₀` with `(ζ, η)`:
`b^0 = b₀`, `b^{k+1} = η - S a^k`. -/
def bcdIterB (ζ η b₀ : Euclid d → ℝ) : ℕ → Euclid d → ℝ
  | 0 => b₀
  | k + 1 => fun y ↦ η y - tiltingOpS C (bcdIterA C ζ η b₀ k) y

/-- Unfolding identity `bcdIterA C ζ η b₀ k = ζ - T (bcdIterB C ζ η b₀ k)`. -/
theorem bcdIterA_eq_sub_tiltingOpT (ζ η b₀ : Euclid d → ℝ) (k : ℕ) :
    bcdIterA C ζ η b₀ k = fun x ↦ ζ x - tiltingOpT C (bcdIterB C ζ η b₀ k) x := by
  cases k <;> rfl

/-- Unfolding identity `bcdIterB C ζ η b₀ (k + 1) = η - S (bcdIterA C ζ η b₀ k)`. -/
theorem bcdIterB_succ_eq (ζ η b₀ : Euclid d → ℝ) (k : ℕ) :
    bcdIterB C ζ η b₀ (k + 1) = fun y ↦ η y - tiltingOpS C (bcdIterA C ζ η b₀ k) y := rfl

/-- Continuity of `bcdIterA` and `bcdIterB` on `Ω.carrier` for every iteration `k`. -/
theorem continuousOn_bcdIter {ζ η b₀ : Euclid d → ℝ}
    (hζ : ContinuousOn ζ Ω.carrier) (hη : ContinuousOn η Ω.carrier)
    (hb₀ : ContinuousOn b₀ Ω.carrier) :
    ∀ k : ℕ, ContinuousOn (bcdIterA C ζ η b₀ k) Ω.carrier ∧
      ContinuousOn (bcdIterB C ζ η b₀ k) Ω.carrier := by
  intro k; induction k with
  | zero => exact ⟨hζ.sub (continuousOn_tiltingOpT C hb₀), hb₀⟩
  | succ k ih =>
    have hb1 := hη.sub (continuousOn_tiltingOpS C ih.1)
    exact ⟨hζ.sub (continuousOn_tiltingOpT C hb1), hb1⟩

private lemma weakTiltingEnergy_sub_altLossA_eq {ζ η a₁ a₂ b : Euclid d → ℝ}
    (ha₁ : ContinuousOn a₁ Ω.carrier) (ha₂ : ContinuousOn a₂ Ω.carrier)
    (hb : ContinuousOn b Ω.carrier) (hζ : ContinuousOn ζ Ω.carrier) :
    weakTiltingEnergy C ζ η a₁ b - weakTiltingEnergy C ζ η a₂ b =
      altLossA C b ζ a₁ - altLossA C b ζ a₂ := by
  have ha₁_b : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a₁ z.1 + b z.2) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdW Ω ((((fstOnW Ω ha₁).add (sndOnW Ω hb)).pow 2).mul C.π_cont)
  have ha₂_b : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a₂ z.1 + b z.2) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdW Ω ((((fstOnW Ω ha₂).add (sndOnW Ω hb)).pow 2).mul C.π_cont)
  have hL₁ : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a₁ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdW Ω (((((fstOnW Ω ha₁).add (sndOnW Ω hb)).sub (fstOnW Ω hζ)).pow 2).mul C.π_cont)
  have hL₂ : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a₂ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdW Ω (((((fstOnW Ω ha₂).add (sndOnW Ω hb)).sub (fstOnW Ω hζ)).pow 2).mul C.π_cont)
  have hprod1 : (∫ z in Ω.carrier ×ˢ Ω.carrier, (a₁ z.1 + b z.2) ^ 2 * C.π z) -
      ∫ z in Ω.carrier ×ˢ Ω.carrier, (a₂ z.1 + b z.2) ^ 2 * C.π z =
      (∫ z in Ω.carrier ×ˢ Ω.carrier, (a₁ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) -
        (∫ z in Ω.carrier ×ˢ Ω.carrier, (a₂ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) +
        2 * ∫ z in Ω.carrier ×ˢ Ω.carrier, (a₁ z.1 - a₂ z.1) * ζ z.1 * (1 : ℝ) * C.π z := by
    have hs1 : (∫ z in Ω.carrier ×ˢ Ω.carrier, (a₁ z.1 + b z.2) ^ 2 * C.π z) -
        ∫ z in Ω.carrier ×ˢ Ω.carrier, (a₂ z.1 + b z.2) ^ 2 * C.π z =
        ∫ z in Ω.carrier ×ˢ Ω.carrier,
          ((a₁ z.1 + b z.2) ^ 2 * C.π z - (a₂ z.1 + b z.2) ^ 2 * C.π z) :=
      (integral_sub ha₁_b ha₂_b).symm
    have hs2 : (∫ z in Ω.carrier ×ˢ Ω.carrier, (a₁ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) -
        ∫ z in Ω.carrier ×ˢ Ω.carrier, (a₂ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z =
        ∫ z in Ω.carrier ×ˢ Ω.carrier,
          ((a₁ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z - (a₂ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) :=
      (integral_sub hL₁ hL₂).symm
    have h2 : IntegrableOn (fun z : Euclid d × Euclid d ↦
        2 * ((a₁ z.1 - a₂ z.1) * ζ z.1 * (1 : ℝ) * C.π z)) (Ω.carrier ×ˢ Ω.carrier) volume :=
      intOnProdW Ω (continuousOn_const.mul
        ((((fstOnW Ω (ha₁.sub ha₂)).mul (fstOnW Ω hζ)).mul continuousOn_const).mul C.π_cont))
    have hadd := integral_add (hL₁.sub hL₂) h2
    rw [hs1, hs2, ← integral_const_mul]
    rw [show (∫ z in Ω.carrier ×ˢ Ω.carrier, (a₁ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z -
        (a₂ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) +
      ∫ z in Ω.carrier ×ˢ Ω.carrier, 2 * ((a₁ z.1 - a₂ z.1) * ζ z.1 * 1 * C.π z) =
      ∫ z in Ω.carrier ×ˢ Ω.carrier,
        ((a₁ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z - (a₂ z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) +
          2 * ((a₁ z.1 - a₂ z.1) * ζ z.1 * 1 * C.π z) from hadd.symm]
    exact setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by ring
  have hlin_a : (∫ x in Ω.carrier, a₁ x * ζ x * C.μ x) -
      ∫ x in Ω.carrier, a₂ x * ζ x * C.μ x =
      ∫ z in Ω.carrier ×ˢ Ω.carrier, (a₁ z.1 - a₂ z.1) * ζ z.1 * (1 : ℝ) * C.π z := by
    have hd := (integral_tiltingOp_duality_continuousOn C ((ha₁.sub ha₂).mul hζ)
      (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ (1 : ℝ)) Ω.carrier)).1
    have hsub : (∫ x in Ω.carrier, a₁ x * ζ x * C.μ x) -
        ∫ x in Ω.carrier, a₂ x * ζ x * C.μ x =
        ∫ x in Ω.carrier, ((a₁ - a₂) * ζ) x * tiltingOpT C (fun _ ↦ 1) x * C.μ x := by
      have ha1 : IntegrableOn (fun x ↦ a₁ x * ζ x * C.μ x) Ω.carrier volume :=
        ((ha₁.mul hζ).mul C.μ_cont).integrableOn_compact Ω.isCompact
      have ha2 : IntegrableOn (fun x ↦ a₂ x * ζ x * C.μ x) Ω.carrier volume :=
        ((ha₂.mul hζ).mul C.μ_cont).integrableOn_compact Ω.isCompact
      have hdiff := integral_sub ha1 ha2
      change (∫ x in Ω.carrier, (a₁ x * ζ x * C.μ x - a₂ x * ζ x * C.μ x)) =
          (∫ x in Ω.carrier, a₁ x * ζ x * C.μ x) -
          (∫ x in Ω.carrier, a₂ x * ζ x * C.μ x) at hdiff
      rw [← hdiff]
      exact setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
        rw [tiltingOpT_const C 1 hx, mul_one]; simp only [Pi.mul_apply, Pi.sub_apply]; ring
    rw [hsub, hd]
    exact setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply]
  rw [weakTiltingEnergy_def, weakTiltingEnergy_def, altLossA_def, altLossA_def]; linarith

private lemma weakTiltingEnergy_sub_altLossB_eq {ζ η a b₁ b₂ : Euclid d → ℝ}
    (ha : ContinuousOn a Ω.carrier) (hb₁ : ContinuousOn b₁ Ω.carrier)
    (hb₂ : ContinuousOn b₂ Ω.carrier) (hη : ContinuousOn η Ω.carrier) :
    weakTiltingEnergy C ζ η a b₁ - weakTiltingEnergy C ζ η a b₂ =
      altLossB C a η b₁ - altLossB C a η b₂ := by
  have hb₁_a : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a z.1 + b₁ z.2) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdW Ω ((((fstOnW Ω ha).add (sndOnW Ω hb₁)).pow 2).mul C.π_cont)
  have hb₂_a : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a z.1 + b₂ z.2) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdW Ω ((((fstOnW Ω ha).add (sndOnW Ω hb₂)).pow 2).mul C.π_cont)
  have hL₁ : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a z.1 + b₁ z.2 - η z.2) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdW Ω (((((fstOnW Ω ha).add (sndOnW Ω hb₁)).sub (sndOnW Ω hη)).pow 2).mul C.π_cont)
  have hL₂ : IntegrableOn (fun z : Euclid d × Euclid d ↦ (a z.1 + b₂ z.2 - η z.2) ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume :=
    intOnProdW Ω (((((fstOnW Ω ha).add (sndOnW Ω hb₂)).sub (sndOnW Ω hη)).pow 2).mul C.π_cont)
  have hprod1 : (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₁ z.2) ^ 2 * C.π z) -
      ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₂ z.2) ^ 2 * C.π z =
      (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₁ z.2 - η z.2) ^ 2 * C.π z) -
        (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₂ z.2 - η z.2) ^ 2 * C.π z) +
        2 * ∫ z in Ω.carrier ×ˢ Ω.carrier, (1 : ℝ) * ((b₁ z.2 - b₂ z.2) * η z.2) * C.π z := by
    have hs1 : (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₁ z.2) ^ 2 * C.π z) -
        ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₂ z.2) ^ 2 * C.π z =
        ∫ z in Ω.carrier ×ˢ Ω.carrier,
          ((a z.1 + b₁ z.2) ^ 2 * C.π z - (a z.1 + b₂ z.2) ^ 2 * C.π z) :=
      (integral_sub hb₁_a hb₂_a).symm
    have hs2 : (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₁ z.2 - η z.2) ^ 2 * C.π z) -
        ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₂ z.2 - η z.2) ^ 2 * C.π z =
        ∫ z in Ω.carrier ×ˢ Ω.carrier,
          ((a z.1 + b₁ z.2 - η z.2) ^ 2 * C.π z - (a z.1 + b₂ z.2 - η z.2) ^ 2 * C.π z) :=
      (integral_sub hL₁ hL₂).symm
    have h2 : IntegrableOn (fun z : Euclid d × Euclid d ↦
        2 * ((1 : ℝ) * ((b₁ z.2 - b₂ z.2) * η z.2) * C.π z)) (Ω.carrier ×ˢ Ω.carrier) volume :=
      intOnProdW Ω (continuousOn_const.mul
        ((continuousOn_const.mul ((sndOnW Ω (hb₁.sub hb₂)).mul (sndOnW Ω hη))).mul C.π_cont))
    have hadd := integral_add (hL₁.sub hL₂) h2
    rw [hs1, hs2, ← integral_const_mul]
    rw [show (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b₁ z.2 - η z.2) ^ 2 * C.π z -
        (a z.1 + b₂ z.2 - η z.2) ^ 2 * C.π z) +
      ∫ z in Ω.carrier ×ˢ Ω.carrier, 2 * (1 * ((b₁ z.2 - b₂ z.2) * η z.2) * C.π z) =
      ∫ z in Ω.carrier ×ˢ Ω.carrier,
        ((a z.1 + b₁ z.2 - η z.2) ^ 2 * C.π z - (a z.1 + b₂ z.2 - η z.2) ^ 2 * C.π z) +
          2 * (1 * ((b₁ z.2 - b₂ z.2) * η z.2) * C.π z) from hadd.symm]
    exact setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by ring
  have hlin_b : (∫ y in Ω.carrier, b₁ y * η y * C.ν y) -
      ∫ y in Ω.carrier, b₂ y * η y * C.ν y =
      ∫ z in Ω.carrier ×ˢ Ω.carrier, (1 : ℝ) * ((b₁ z.2 - b₂ z.2) * η z.2) * C.π z := by
    have hd := (integral_tiltingOp_duality_continuousOn C
      (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ (1 : ℝ)) Ω.carrier)
      ((hb₁.sub hb₂).mul hη)).2
    have hsub : (∫ y in Ω.carrier, b₁ y * η y * C.ν y) -
        ∫ y in Ω.carrier, b₂ y * η y * C.ν y =
        ∫ y in Ω.carrier, tiltingOpS C (fun _ ↦ 1) y * ((b₁ - b₂) * η) y * C.ν y := by
      have hb1' : IntegrableOn (fun y ↦ b₁ y * η y * C.ν y) Ω.carrier volume :=
        ((hb₁.mul hη).mul C.ν_cont).integrableOn_compact Ω.isCompact
      have hb2' : IntegrableOn (fun y ↦ b₂ y * η y * C.ν y) Ω.carrier volume :=
        ((hb₂.mul hη).mul C.ν_cont).integrableOn_compact Ω.isCompact
      have hdiff := integral_sub hb1' hb2'
      change (∫ y in Ω.carrier, (b₁ y * η y * C.ν y - b₂ y * η y * C.ν y)) =
          (∫ y in Ω.carrier, b₁ y * η y * C.ν y) -
          (∫ y in Ω.carrier, b₂ y * η y * C.ν y) at hdiff
      rw [← hdiff]
      exact setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by
        rw [tiltingOpS_const C 1 hy, one_mul]; simp only [Pi.mul_apply, Pi.sub_apply]; ring
    rw [hsub, ← hd]
    exact setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply]
  rw [weakTiltingEnergy_def, weakTiltingEnergy_def, altLossB_def, altLossB_def]; linarith

/-- **Monotone decrease of `weakTiltingEnergy` along block coordinate descent**: both half-steps
(`b^k ↦ b^{k+1}` and `a^k ↦ a^{k+1}`) decrease `weakTiltingEnergy` monotonically with exact
marginal `L²` step-size identities. -/
theorem weakTiltingEnergy_bcd_monotone {ζ η b₀ : Euclid d → ℝ}
    (hζ : ContinuousOn ζ Ω.carrier) (hη : ContinuousOn η Ω.carrier)
    (hb₀ : ContinuousOn b₀ Ω.carrier) (k : ℕ) :
    weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ (k + 1)) (bcdIterB C ζ η b₀ (k + 1)) +
        (∫ y in Ω.carrier, (bcdIterB C ζ η b₀ k y - bcdIterB C ζ η b₀ (k + 1) y) ^ 2 * C.ν y) +
        (∫ x in Ω.carrier,
          (bcdIterA C ζ η b₀ k x - bcdIterA C ζ η b₀ (k + 1) x) ^ 2 * C.μ x) =
      weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ k) ∧
    weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ (k + 1)) (bcdIterB C ζ η b₀ (k + 1)) ≤
      weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ (k + 1)) ∧
    weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ (k + 1)) ≤
      weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ k) := by
  have hk := continuousOn_bcdIter C hζ hη hb₀ k
  have hk1 := continuousOn_bcdIter C hζ hη hb₀ (k + 1)
  have hB_eq := altLossB_eq_opt_add_sq C hk.1 hk.2 hη
  have hB_fn : (fun y ↦ η y - tiltingOpS C (bcdIterA C ζ η b₀ k) y) =
      bcdIterB C ζ η b₀ (k + 1) := rfl
  rw [hB_fn] at hB_eq
  have hA_eq := altLossA_eq_opt_add_sq C hk.1 hk1.2 hζ
  have hA_fn : (fun x ↦ ζ x - tiltingOpT C (bcdIterB C ζ η b₀ (k + 1)) x) =
      bcdIterA C ζ η b₀ (k + 1) := (bcdIterA_eq_sub_tiltingOpT C ζ η b₀ (k + 1)).symm
  rw [hA_fn] at hA_eq
  have hstep1 : weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ k) -
      weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ (k + 1)) =
      ∫ y in Ω.carrier, (bcdIterB C ζ η b₀ k y - bcdIterB C ζ η b₀ (k + 1) y) ^ 2 * C.ν y := by
    rw [weakTiltingEnergy_sub_altLossB_eq C hk.1 hk.2 hk1.2 hη, hB_eq]
    have hdiff_zero :
        (altLossB C (bcdIterA C ζ η b₀ k) η (bcdIterB C ζ η b₀ (k + 1)) +
          ∫ y in Ω.carrier,
            (bcdIterB C ζ η b₀ k y - bcdIterB C ζ η b₀ (k + 1) y) ^ 2 * C.ν y) -
          altLossB C (bcdIterA C ζ η b₀ k) η (bcdIterB C ζ η b₀ (k + 1)) =
        ∫ y in Ω.carrier, (bcdIterB C ζ η b₀ k y - bcdIterB C ζ η b₀ (k + 1) y) ^ 2 * C.ν y := by
      ring
    exact hdiff_zero
  have hstep2 : weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ (k + 1)) -
      weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ (k + 1)) (bcdIterB C ζ η b₀ (k + 1)) =
      ∫ x in Ω.carrier, (bcdIterA C ζ η b₀ k x - bcdIterA C ζ η b₀ (k + 1) x) ^ 2 * C.μ x := by
    rw [weakTiltingEnergy_sub_altLossA_eq C hk.1 hk1.1 hk1.2 hζ, hA_eq]
    have hdiff_zero :
        (altLossA C (bcdIterB C ζ η b₀ (k + 1)) ζ (bcdIterA C ζ η b₀ (k + 1)) +
          ∫ x in Ω.carrier,
            (bcdIterA C ζ η b₀ k x - bcdIterA C ζ η b₀ (k + 1) x) ^ 2 * C.μ x) -
          altLossA C (bcdIterB C ζ η b₀ (k + 1)) ζ (bcdIterA C ζ η b₀ (k + 1)) =
        ∫ x in Ω.carrier, (bcdIterA C ζ η b₀ k x - bcdIterA C ζ η b₀ (k + 1) x) ^ 2 * C.μ x := by
      ring
    exact hdiff_zero
  have hnn1 : 0 ≤ ∫ y in Ω.carrier,
      (bcdIterB C ζ η b₀ k y - bcdIterB C ζ η b₀ (k + 1) y) ^ 2 * C.ν y :=
    setIntegral_nonneg (μ := volume) Ω.measurableSet fun y hy ↦
      mul_nonneg (sq_nonneg _) (C.ν_pos y hy).le
  have hnn2 : 0 ≤ ∫ x in Ω.carrier,
      (bcdIterA C ζ η b₀ k x - bcdIterA C ζ η b₀ (k + 1) x) ^ 2 * C.μ x :=
    setIntegral_nonneg (μ := volume) Ω.measurableSet fun x hx ↦
      mul_nonneg (sq_nonneg _) (C.μ_pos x hx).le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Geometric convergence of block coordinate descent modulo gauge**: under marginal rate
compatibility `∫ ζ μ = ∫ η ν`, the BCD sequence `(bcdIterA C ζ η b₀ k, bcdIterB C ζ η b₀ k)`
converges uniformly on `Ω.carrier` at geometric rate `(1 - α)^k` (with Doeblin minorization
constant `α ∈ (0, 1]`) to the gauge-shifted canonical minimizer
`(canonicalRateA C ζ η + c₀, canonicalRateB C ζ η - c₀)` with `c₀ = -(∫ b₀ ν)`, and its
`weakTiltingEnergy` converges to the global minimum. -/
theorem bcdIter_converges_mod_gauge {ζ η b₀ : Euclid d → ℝ}
    (hζ : ContinuousOn ζ Ω.carrier) (hη : ContinuousOn η Ω.carrier)
    (hb₀ : ContinuousOn b₀ Ω.carrier)
    (hcompat : ∫ x in Ω.carrier, ζ x * C.μ x = ∫ y in Ω.carrier, η y * C.ν y) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1, ∃ c₀ : ℝ,
      (∀ k : ℕ,
        supNormOn Ω.carrier
            (fun y ↦ bcdIterB C ζ η b₀ k y - (canonicalRateB C ζ η y - c₀)) ≤
          (1 - α) ^ k *
            supNormOn Ω.carrier (fun y ↦ b₀ y - (canonicalRateB C ζ η y - c₀)) ∧
        supNormOn Ω.carrier
            (fun x ↦ bcdIterA C ζ η b₀ k x - (canonicalRateA C ζ η x + c₀)) ≤
          (1 - α) ^ k *
            supNormOn Ω.carrier (fun y ↦ b₀ y - (canonicalRateB C ζ η y - c₀))) ∧
      Tendsto (fun k ↦ weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ k))
        atTop (𝓝 (weakTiltingEnergy C ζ η (canonicalRateA C ζ η) (canonicalRateB C ζ η))) := by
  obtain ⟨α, hα, -, hdoeb⟩ := exists_doeblin_const C
  obtain ⟨hb_cent, hnormA0, hnormB0⟩ := canonicalRate_solves_normal_eq C hζ hη hcompat
  set c₀ : ℝ := -(∫ y in Ω.carrier, b₀ y * C.ν y)
  have hb_star_cent : ∫ y in Ω.carrier, (canonicalRateB C ζ η y - c₀) * C.ν y =
      ∫ y in Ω.carrier, b₀ y * C.ν y := by
    have hi : IntegrableOn (fun y ↦ canonicalRateB C ζ η y * C.ν y) Ω.carrier volume :=
      ((continuous_canonicalRateB C ζ η).continuousOn.mul C.ν_cont).integrableOn_compact
        Ω.isCompact
    have hsub := integral_sub hi (C.integrable_ν.const_mul c₀)
    change (∫ y in Ω.carrier, (canonicalRateB C ζ η y * C.ν y - c₀ * C.ν y)) =
        (∫ y in Ω.carrier, canonicalRateB C ζ η y * C.ν y) -
        (∫ y in Ω.carrier, c₀ * C.ν y) at hsub
    rw [show (fun y ↦ (canonicalRateB C ζ η y - c₀) * C.ν y) =
      fun y ↦ canonicalRateB C ζ η y * C.ν y - c₀ * C.ν y by ext y; ring,
      hsub, hb_cent, integral_const_mul, C.ν_mass_one, mul_one]
    dsimp only [c₀]; ring
  set δB : ℕ → Euclid d → ℝ := fun k y ↦ bcdIterB C ζ η b₀ k y - (canonicalRateB C ζ η y - c₀)
  set δA : ℕ → Euclid d → ℝ := fun k x ↦ bcdIterA C ζ η b₀ k x - (canonicalRateA C ζ η x + c₀)
  have hδA_eq : ∀ k x, x ∈ Ω.carrier → δA k x = -tiltingOpT C (δB k) x := by
    intro k x hx
    have hk := continuousOn_bcdIter C hζ hη hb₀ k
    have hb_star_cont := ((continuous_canonicalRateB C ζ η).continuousOn.sub
      continuousOn_const : ContinuousOn (fun y ↦ canonicalRateB C ζ η y - c₀) Ω.carrier)
    have ht_diff : tiltingOpT C (δB k) x =
        tiltingOpT C (bcdIterB C ζ η b₀ k) x - (tiltingOpT C (canonicalRateB C ζ η) x - c₀) := by
      have hi1 : IntegrableOn (fun y ↦ bcdIterB C ζ η b₀ k y * condYGivenX C x y)
          Ω.carrier volume :=
        (hk.2.mul (continuousOn_condYGivenX_snd C hx)).integrableOn_compact Ω.isCompact
      have hi2 : IntegrableOn (fun y ↦ (canonicalRateB C ζ η y - c₀) * condYGivenX C x y)
          Ω.carrier volume :=
        (hb_star_cont.mul (continuousOn_condYGivenX_snd C hx)).integrableOn_compact Ω.isCompact
      have hi3 : IntegrableOn (fun y ↦ canonicalRateB C ζ η y * condYGivenX C x y)
          Ω.carrier volume :=
        ((continuous_canonicalRateB C ζ η).continuousOn.mul
          (continuousOn_condYGivenX_snd C hx)).integrableOn_compact Ω.isCompact
      have hi4 : IntegrableOn (fun y ↦ c₀ * condYGivenX C x y) Ω.carrier volume :=
        ((continuousOn_condYGivenX_snd C hx).integrableOn_compact Ω.isCompact).const_mul c₀
      have hsub1 := integral_sub hi1 hi2
      have hsub2 := integral_sub hi3 hi4
      rw [tiltingOpT_def, show (fun y ↦ δB k y * condYGivenX C x y) =
        fun y ↦ bcdIterB C ζ η b₀ k y * condYGivenX C x y -
          (canonicalRateB C ζ η y - c₀) * condYGivenX C x y by ext y; dsimp [δB]; ring,
        hsub1, show (fun y ↦ (canonicalRateB C ζ η y - c₀) * condYGivenX C x y) =
        fun y ↦ canonicalRateB C ζ η y * condYGivenX C x y - c₀ * condYGivenX C x y by ext y; ring,
        hsub2, integral_const_mul, integral_condYGivenX_eq_one C hx, mul_one]; rfl
    dsimp only [δA]; rw [bcdIterA_eq_sub_tiltingOpT, ht_diff]; linarith [hnormA0 x hx]
  have hδB_succ : ∀ k y, y ∈ Ω.carrier → δB (k + 1) y = -tiltingOpS C (δA k) y := by
    intro k y hy
    have hk := continuousOn_bcdIter C hζ hη hb₀ k
    have ha_star_cont := ((continuous_canonicalRateA C hζ).continuousOn.add
      continuousOn_const : ContinuousOn (fun x ↦ canonicalRateA C ζ η x + c₀) Ω.carrier)
    have hs_diff : tiltingOpS C (δA k) y =
        tiltingOpS C (bcdIterA C ζ η b₀ k) y - (tiltingOpS C (canonicalRateA C ζ η) y + c₀) := by
      have hi1 : IntegrableOn (fun x ↦ bcdIterA C ζ η b₀ k x * condXGivenY C x y)
          Ω.carrier volume :=
        (hk.1.mul (continuousOn_condYGivenX_snd C.symm hy)).integrableOn_compact Ω.isCompact
      have hi2 : IntegrableOn (fun x ↦ (canonicalRateA C ζ η x + c₀) * condXGivenY C x y)
          Ω.carrier volume :=
        (ha_star_cont.mul (continuousOn_condYGivenX_snd C.symm hy)).integrableOn_compact Ω.isCompact
      have hi3 : IntegrableOn (fun x ↦ canonicalRateA C ζ η x * condXGivenY C x y)
          Ω.carrier volume :=
        ((continuous_canonicalRateA C hζ).continuousOn.mul
          (continuousOn_condYGivenX_snd C.symm hy)).integrableOn_compact Ω.isCompact
      have hi4 : IntegrableOn (fun x ↦ c₀ * condXGivenY C x y) Ω.carrier volume :=
        ((continuousOn_condYGivenX_snd C.symm hy).integrableOn_compact Ω.isCompact).const_mul c₀
      have hsub1 := integral_sub hi1 hi2
      have hadd2 := integral_add hi3 hi4
      rw [tiltingOpS_def, show (fun x ↦ δA k x * condXGivenY C x y) =
        fun x ↦ bcdIterA C ζ η b₀ k x * condXGivenY C x y -
          (canonicalRateA C ζ η x + c₀) * condXGivenY C x y by ext x; dsimp [δA]; ring,
        hsub1, show (fun x ↦ (canonicalRateA C ζ η x + c₀) * condXGivenY C x y) =
        fun x ↦ canonicalRateA C ζ η x * condXGivenY C x y + c₀ * condXGivenY C x y by ext x; ring,
        hadd2, integral_const_mul, integral_condXGivenY_eq_one C hy, mul_one]; rfl
    dsimp only [δB]; rw [bcdIterB_succ_eq, hs_diff]; linarith [hnormB0 y hy]
  have hδB_cent : ∀ k : ℕ, ∫ y in Ω.carrier, δB k y * C.ν y = 0 := by
    intro k
    induction k with
    | zero =>
      have hi1 : IntegrableOn (fun y ↦ b₀ y * C.ν y) Ω.carrier volume :=
        (hb₀.mul C.ν_cont).integrableOn_compact Ω.isCompact
      have hi2 : IntegrableOn (fun y ↦ (canonicalRateB C ζ η y - c₀) * C.ν y)
          Ω.carrier volume :=
        (((continuous_canonicalRateB C ζ η).continuousOn.sub continuousOn_const).mul
          C.ν_cont).integrableOn_compact Ω.isCompact
      have hsub := integral_sub hi1 hi2
      rw [show (fun y ↦ δB 0 y * C.ν y) =
        fun y ↦ b₀ y * C.ν y - (canonicalRateB C ζ η y - c₀) * C.ν y by
          ext y; dsimp only [δB, bcdIterB]; ring,
        hsub, hb_star_cent, sub_self]
    | succ k ih =>
      have hk := continuousOn_bcdIter C hζ hη hb₀ k
      have hδA_cont : ContinuousOn (δA k) Ω.carrier :=
        hk.1.sub ((continuous_canonicalRateA C hζ).continuousOn.add continuousOn_const)
      obtain ⟨MA, hMA⟩ := Ω.isCompact.exists_bound_of_continuousOn hδA_cont
      have hS_int := integral_tiltingOpS_mul_ν C (hδA_cont.aestronglyMeasurable Ω.measurableSet)
        (fun x hx ↦ by rw [← Real.norm_eq_abs]; exact hMA x hx)
      have hδA_int : ∫ x in Ω.carrier, δA k x * C.μ x = 0 := by
        have hδB_cont : ContinuousOn (δB k) Ω.carrier :=
          hk.2.sub ((continuous_canonicalRateB C ζ η).continuousOn.sub continuousOn_const)
        obtain ⟨MB, hMB⟩ := Ω.isCompact.exists_bound_of_continuousOn hδB_cont
        have hT_int := integral_tiltingOpT_mul_μ C (hδB_cont.aestronglyMeasurable Ω.measurableSet)
          (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMB y hy)
        rw [setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by rw [hδA_eq k x hx, neg_mul],
          integral_neg, hT_int, ih, neg_zero]
      rw [setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by rw [hδB_succ k y hy, neg_mul],
        integral_neg, hS_int, hδA_int, neg_zero]
  have hnorm_bounds : ∀ k : ℕ,
      supNormOn Ω.carrier (δB k) ≤ (1 - α) ^ k * supNormOn Ω.carrier (δB 0) ∧
      supNormOn Ω.carrier (δA k) ≤ (1 - α) ^ k * supNormOn Ω.carrier (δB 0) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      refine ⟨le_rfl, ?_⟩
      have hδB_cont : ContinuousOn (δB 0) Ω.carrier :=
        hb₀.sub ((continuous_canonicalRateB C ζ η).continuousOn.sub continuousOn_const)
      obtain ⟨MB, hMB⟩ := Ω.isCompact.exists_bound_of_continuousOn hδB_cont
      have hT_le := (hdoeb (δB 0) MB (hδB_cont.aestronglyMeasurable Ω.measurableSet)
        (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMB y hy) (hδB_cent 0)).1
      have hA_le_T : supNormOn Ω.carrier (δA 0) ≤ supNormOn Ω.carrier (tiltingOpT C (δB 0)) :=
        supNormOn_le_of_forall_le (supNormOn_nonneg Ω.carrier _) fun x hx ↦ by
          rw [hδA_eq 0 x hx, norm_neg]
          exact norm_le_supNormOn_of_continuousOn Ω.isCompact
            (continuousOn_tiltingOpT C hδB_cont) hx
      exact hA_le_T.trans (hT_le.trans (mul_le_of_le_one_left
        (supNormOn_nonneg Ω.carrier _) (by linarith [hα.1])))
    | succ k ih =>
      have hk := continuousOn_bcdIter C hζ hη hb₀ k
      have hδB_cont : ContinuousOn (δB k) Ω.carrier :=
        hk.2.sub ((continuous_canonicalRateB C ζ η).continuousOn.sub continuousOn_const)
      obtain ⟨MB, hMB⟩ := Ω.isCompact.exists_bound_of_continuousOn hδB_cont
      have hST_le := (hdoeb (δB k) MB (hδB_cont.aestronglyMeasurable Ω.measurableSet)
        (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMB y hy) (hδB_cent k)).2
      have hB1_le_ST : supNormOn Ω.carrier (δB (k + 1)) ≤
          supNormOn Ω.carrier (tiltingOpS C (tiltingOpT C (δB k))) :=
        supNormOn_le_of_forall_le (supNormOn_nonneg Ω.carrier _) fun y hy ↦ by
          have hST_cont : ContinuousOn (tiltingOpS C (tiltingOpT C (δB k))) Ω.carrier :=
            continuousOn_tiltingOpS C (continuousOn_tiltingOpT C hδB_cont)
          have hS_eq : tiltingOpS C (δA k) y = -tiltingOpS C (tiltingOpT C (δB k)) y := by
            rw [tiltingOpS_def, tiltingOpS_def,
              setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by rw [hδA_eq k x hx, neg_mul],
              integral_neg]
          rw [hδB_succ k y hy, hS_eq, neg_neg]
          exact norm_le_supNormOn_of_continuousOn Ω.isCompact hST_cont hy
      have hB1_bound : supNormOn Ω.carrier (δB (k + 1)) ≤
          (1 - α) ^ (k + 1) * supNormOn Ω.carrier (δB 0) :=
        calc supNormOn Ω.carrier (δB (k + 1))
            ≤ (1 - α) * supNormOn Ω.carrier (δB k) := hB1_le_ST.trans hST_le
          _ ≤ (1 - α) * ((1 - α) ^ k * supNormOn Ω.carrier (δB 0)) :=
              mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr hα.2)
          _ = (1 - α) ^ (k + 1) * supNormOn Ω.carrier (δB 0) := by ring
      have hk1 := continuousOn_bcdIter C hζ hη hb₀ (k + 1)
      have hδB1_cont : ContinuousOn (δB (k + 1)) Ω.carrier :=
        hk1.2.sub ((continuous_canonicalRateB C ζ η).continuousOn.sub continuousOn_const)
      obtain ⟨MB1, hMB1⟩ := Ω.isCompact.exists_bound_of_continuousOn hδB1_cont
      have hT1_le := (hdoeb (δB (k + 1)) MB1 (hδB1_cont.aestronglyMeasurable Ω.measurableSet)
        (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMB1 y hy) (hδB_cent (k + 1))).1
      have hA1_le_T1 : supNormOn Ω.carrier (δA (k + 1)) ≤
          supNormOn Ω.carrier (tiltingOpT C (δB (k + 1))) :=
        supNormOn_le_of_forall_le (supNormOn_nonneg Ω.carrier _) fun x hx ↦ by
          rw [hδA_eq (k + 1) x hx, norm_neg]
          exact norm_le_supNormOn_of_continuousOn Ω.isCompact
            (continuousOn_tiltingOpT C hδB1_cont) hx
      have hA1_bound : supNormOn Ω.carrier (δA (k + 1)) ≤
          (1 - α) ^ (k + 1) * supNormOn Ω.carrier (δB 0) :=
        calc supNormOn Ω.carrier (δA (k + 1))
            ≤ (1 - α) * supNormOn Ω.carrier (δB (k + 1)) := hA1_le_T1.trans hT1_le
          _ ≤ 1 * supNormOn Ω.carrier (δB (k + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith [hα.1]) (supNormOn_nonneg Ω.carrier _)
          _ = supNormOn Ω.carrier (δB (k + 1)) := one_mul _
          _ ≤ (1 - α) ^ (k + 1) * supNormOn Ω.carrier (δB 0) := hB1_bound
      exact ⟨hB1_bound, hA1_bound⟩
  refine ⟨α, hα, c₀, hnorm_bounds, ?_⟩
  have hcan_a : ContinuousOn (canonicalRateA C ζ η) Ω.carrier :=
    (continuous_canonicalRateA C hζ).continuousOn
  have hcan_b : ContinuousOn (canonicalRateB C ζ η) Ω.carrier :=
    (continuous_canonicalRateB C ζ η).continuousOn
  have hcan_gauge : weakTiltingEnergy C ζ η (canonicalRateA C ζ η + fun _ ↦ c₀)
      (canonicalRateB C ζ η - fun _ ↦ c₀) =
      weakTiltingEnergy C ζ η (canonicalRateA C ζ η) (canonicalRateB C ζ η) := by
    have h1 := weakTiltingEnergy_sub_eq_sq C hcan_a hcan_b
      (hcan_a.add (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ c₀) Ω.carrier))
      (hcan_b.sub (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ c₀) Ω.carrier))
      hζ hη hnormA0 hnormB0
    have hzero : ∫ z in Ω.carrier ×ˢ Ω.carrier,
        (((canonicalRateA C ζ η + fun _ : Euclid d ↦ c₀) z.1 - canonicalRateA C ζ η z.1) +
          ((canonicalRateB C ζ η - fun _ : Euclid d ↦ c₀) z.2 - canonicalRateB C ζ η z.2)) ^ 2 *
          C.π z = 0 := by
      simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left, sub_sub_cancel_left,
        add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        integral_zero]
    rw [hzero] at h1; linarith
  have hdiff_bound : ∀ k : ℕ,
      |weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ k) -
        weakTiltingEnergy C ζ η (canonicalRateA C ζ η) (canonicalRateB C ζ η)| ≤
        4 * ((1 - α) ^ k * supNormOn Ω.carrier (δB 0)) ^ 2 := by
    intro k
    have hk := continuousOn_bcdIter C hζ hη hb₀ k
    have hsol_g := (weakTiltingEnergy_minimal_iff_gauge C hζ hη hcompat
      (hcan_a.add (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ c₀) Ω.carrier))
      (hcan_b.sub (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ c₀) Ω.carrier))).2.mpr
      ⟨c₀, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    have hsq := weakTiltingEnergy_sub_eq_sq C
      (hcan_a.add (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ c₀) Ω.carrier))
      (hcan_b.sub (continuousOn_const : ContinuousOn (fun _ : Euclid d ↦ c₀) Ω.carrier))
      hk.1 hk.2 hζ hη hsol_g.1 hsol_g.2
    rw [hcan_gauge] at hsq
    have hnn : 0 ≤ weakTiltingEnergy C ζ η (bcdIterA C ζ η b₀ k) (bcdIterB C ζ η b₀ k) -
        weakTiltingEnergy C ζ η (canonicalRateA C ζ η) (canonicalRateB C ζ η) := by
      rw [hsq]
      exact setIntegral_nonneg (μ := volume) (Ω.measurableSet.prod Ω.measurableSet) fun z hz ↦
        mul_nonneg (sq_nonneg _) (C.π_pos z.1 hz.1 z.2 hz.2).le
    rw [abs_of_nonneg hnn, hsq]
    have hδA_cont : ContinuousOn (δA k) Ω.carrier := hk.1.sub (hcan_a.add continuousOn_const)
    have hδB_cont : ContinuousOn (δB k) Ω.carrier := hk.2.sub (hcan_b.sub continuousOn_const)
    set R := (1 - α) ^ k * supNormOn Ω.carrier (δB 0)
    have hle_pt : ∀ z ∈ Ω.carrier ×ˢ Ω.carrier,
        ((bcdIterA C ζ η b₀ k z.1 - (canonicalRateA C ζ η z.1 + c₀)) +
          (bcdIterB C ζ η b₀ k z.2 - (canonicalRateB C ζ η z.2 - c₀))) ^ 2 * C.π z ≤
        (4 * R ^ 2) * C.π z := fun z hz ↦ by
      have ha_z : |δA k z.1| ≤ R := by
        have h1 := norm_le_supNormOn_of_continuousOn Ω.isCompact hδA_cont hz.1
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (hnorm_bounds k).2
      have hb_z : |δB k z.2| ≤ R := by
        have h1 := norm_le_supNormOn_of_continuousOn Ω.isCompact hδB_cont hz.2
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (hnorm_bounds k).1
      have hab_z : |δA k z.1 + δB k z.2| ≤ 2 * R :=
        (abs_add_le _ _).trans ((add_le_add ha_z hb_z).trans_eq (by ring))
      have hsq_z : (δA k z.1 + δB k z.2) ^ 2 ≤ 4 * R ^ 2 := by
        calc (δA k z.1 + δB k z.2) ^ 2 = |δA k z.1 + δB k z.2| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab_z 2
          _ = 4 * R ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right hsq_z (C.π_pos z.1 hz.1 z.2 hz.2).le
    have hint_lhs : IntegrableOn (fun z : Euclid d × Euclid d ↦
        (δA k z.1 + δB k z.2) ^ 2 * C.π z) (Ω.carrier ×ˢ Ω.carrier) volume :=
      intOnProdW Ω ((((fstOnW Ω hδA_cont).add (sndOnW Ω hδB_cont)).pow 2).mul C.π_cont)
    have hint_rhs : IntegrableOn (fun z : Euclid d × Euclid d ↦ (4 * R ^ 2) * C.π z)
        (Ω.carrier ×ˢ Ω.carrier) volume :=
      intOnProdW Ω (continuousOn_const.mul C.π_cont)
    have hmono := setIntegral_mono_on hint_lhs hint_rhs (Ω.measurableSet.prod Ω.measurableSet)
      hle_pt
    have h_rhs_eq : ∫ z in Ω.carrier ×ˢ Ω.carrier, (4 * R ^ 2) * C.π z = 4 * R ^ 2 := by
      rw [integral_const_mul, C.π_mass_one, mul_one]
    exact hmono.trans_eq h_rhs_eq
  have hpow : Tendsto (fun k : ℕ ↦ 4 * ((1 - α) ^ k * supNormOn Ω.carrier (δB 0)) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 - α) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hα.2) (by linarith [hα.1])
    simpa using (tendsto_const_nhds.mul ((h1.mul tendsto_const_nhds).pow 2))
  have hlim : Tendsto (fun k : ℕ ↦
      weakTiltingEnergy C ζ η (canonicalRateA C ζ η) (canonicalRateB C ζ η) +
        4 * ((1 - α) ^ k * supNormOn Ω.carrier (δB 0)) ^ 2) atTop
      (𝓝 (weakTiltingEnergy C ζ η (canonicalRateA C ζ η) (canonicalRateB C ζ η))) := by
    simpa using Tendsto.const_add
      (weakTiltingEnergy C ζ η (canonicalRateA C ζ η) (canonicalRateB C ζ η)) hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ by
      have hk := continuousOn_bcdIter C hζ hη hb₀ k
      have hcan_min := (weakTiltingEnergy_minimal_iff_gauge C hζ hη hcompat
        hcan_a hcan_b).1.mpr ⟨hnormA0, hnormB0⟩
      exact hcan_min _ _ hk.1 hk.2)
    (fun k ↦ by linarith [(abs_le.mp (hdiff_bound k)).2])

end BlockCoordinateDescent

/-! ### 2. Weighted Conditional Flow Matching (Algorithm A) and conditional expectation -/

section WeightedCFM

variable {d : ℕ}

/-- **Conditional expectation uniquely minimizes `L²` regression error**: for any sub-`σ`-algebra
`m ≤ m₀` and square-integrable `Y : Ω₀ → E` (into a real Hilbert space `E`), `P[Y | m]` minimizes
`∫ ‖Y - β‖² dP` among all `m`-measurable square-integrable predictors `β`, with exact orthogonal
Pythagorean excess `∫ ‖β - P[Y | m]‖² dP`. -/
theorem condExp_minimizes_l2_sq {Ω₀ E : Type*} {m m₀ : MeasurableSpace Ω₀}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) (P : Measure Ω₀) [IsFiniteMeasure P]
    {Y β : Ω₀ → E} (hY : MemLp Y 2 P) (hβ_meas : AEStronglyMeasurable[m] β P)
    (hβ : MemLp β 2 P) :
    ∫ ω, ‖Y ω - β ω‖ ^ 2 ∂P =
      (∫ ω, ‖Y ω - (P[Y | m]) ω‖ ^ 2 ∂P) + (∫ ω, ‖(P[Y | m]) ω - β ω‖ ^ 2 ∂P) ∧
    ∫ ω, ‖Y ω - (P[Y | m]) ω‖ ^ 2 ∂P ≤ ∫ ω, ‖Y ω - β ω‖ ^ 2 ∂P := by
  have : Fact (m ≤ m₀) := ⟨hm⟩
  set U := lpMeas E ℝ m 2 P
  let yLp : Lp E 2 P := hY.toLp Y
  have hb_mem : hβ.toLp β ∈ U :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hβ_meas.congr (hβ.coeFn_toLp.mono fun ω hω ↦ hω.symm))
  let bLp : U := ⟨hβ.toLp β, hb_mem⟩
  let pLp : U := condExpL2 E ℝ hm yLp
  have hp_coe : (pLp : Ω₀ → E) =ᵐ[P] P[Y | m] := hY.condExpL2_ae_eq_condExp hm
  have hy_coe : (yLp : Ω₀ → E) =ᵐ[P] Y := hY.coeFn_toLp
  have hb_coe : ((bLp : Lp E 2 P) : Ω₀ → E) =ᵐ[P] β := hβ.coeFn_toLp
  have horth : ⟪yLp - (pLp : Lp E 2 P), (pLp : Lp E 2 P) - (bLp : Lp E 2 P)⟫_ℝ = 0 := by
    have hmem : (pLp : Lp E 2 P) - (bLp : Lp E 2 P) ∈ U := U.sub_mem pLp.2 bLp.2
    have hproj : (pLp : Lp E 2 P) = U.starProjection yLp := rfl
    rw [hproj]
    exact U.starProjection_inner_eq_zero yLp _ hmem
  have hpyth : ‖yLp - (bLp : Lp E 2 P)‖ ^ 2 =
      ‖yLp - (pLp : Lp E 2 P)‖ ^ 2 + ‖(pLp : Lp E 2 P) - (bLp : Lp E 2 P)‖ ^ 2 := by
    have hsub : yLp - (bLp : Lp E 2 P) =
        (yLp - (pLp : Lp E 2 P)) + ((pLp : Lp E 2 P) - (bLp : Lp E 2 P)) := by abel
    rw [hsub, norm_add_sq_real, horth, mul_zero, add_zero]
  have hnorm_eq (f g : Lp E 2 P) :
      ‖f - g‖ ^ 2 = ∫ ω, ‖(f : Ω₀ → E) ω - (g : Ω₀ → E) ω‖ ^ 2 ∂P := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
    simp only [L2.inner_def, RCLike.re_to_real]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with ω hω
    rw [hω, Pi.sub_apply, real_inner_self_eq_norm_sq]
  have h1 : ∫ ω, ‖Y ω - β ω‖ ^ 2 ∂P = ‖yLp - (bLp : Lp E 2 P)‖ ^ 2 := by
    rw [hnorm_eq]; refine integral_congr_ae ?_
    filter_upwards [hy_coe, hb_coe] with ω h1 h2; rw [h1, h2]
  have h2 : ∫ ω, ‖Y ω - (P[Y | m]) ω‖ ^ 2 ∂P = ‖yLp - (pLp : Lp E 2 P)‖ ^ 2 := by
    rw [hnorm_eq]; refine integral_congr_ae ?_
    filter_upwards [hy_coe, hp_coe] with ω h1 h2; rw [h1, h2]
  have h3 : ∫ ω, ‖(P[Y | m]) ω - β ω‖ ^ 2 ∂P = ‖(pLp : Lp E 2 P) - (bLp : Lp E 2 P)‖ ^ 2 := by
    rw [hnorm_eq]; refine integral_congr_ae ?_
    filter_upwards [hp_coe, hb_coe] with ω h1 h2; rw [h1, h2]
  have hid : ∫ ω, ‖Y ω - β ω‖ ^ 2 ∂P =
      (∫ ω, ‖Y ω - (P[Y | m]) ω‖ ^ 2 ∂P) + ∫ ω, ‖(P[Y | m]) ω - β ω‖ ^ 2 ∂P := by
    rw [h1, h2, h3, hpyth]
  exact ⟨hid, by linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖(P[Y | m]) ω - β ω‖]⟩

/-- Bridge marginal density normalization `∫ xy, w(xy) * p_s(z | xy) dπ(xy)`. -/
def bridgeDen (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) : ℝ :=
  ∫ xy, w xy * p_s z xy ∂π

/-- Unfolding identity for `bridgeDen`. -/
theorem bridgeDen_def (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) :
    bridgeDen π w p_s z = ∫ xy, w xy * p_s z xy ∂π := rfl

/-- Weighted bridge velocity numerator `∫ xy, (w(xy) * p_s(z | xy)) • v_s(z | xy) dπ(xy)`. -/
def bridgeNum (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) : Euclid d :=
  ∫ xy, (w xy * p_s z xy) • v_s z xy ∂π

/-- Unfolding identity for `bridgeNum`. -/
theorem bridgeNum_def (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) :
    bridgeNum π w v_s p_s z = ∫ xy, (w xy * p_s z xy) • v_s z xy ∂π := rfl

/-- Weighted conditional flow-matching field `(bridgeDen π w p_s z)⁻¹ • bridgeNum π w v_s p_s z`.
-/
def weightedBridgeField (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) : Euclid d :=
  (bridgeDen π w p_s z)⁻¹ • bridgeNum π w v_s p_s z

/-- Unfolding identity for `weightedBridgeField`. -/
theorem weightedBridgeField_def (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) :
    weightedBridgeField π w v_s p_s z =
      (bridgeDen π w p_s z)⁻¹ • bridgeNum π w v_s p_s z := rfl

/-- Unweighted conditional flow-matching field `weightedBridgeField π 1 v_s p_s z`. -/
def unweightedBridgeField (π : Measure (Euclid d × Euclid d))
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) : Euclid d :=
  weightedBridgeField π (fun _ ↦ 1) v_s p_s z

/-- Unfolding identity for `unweightedBridgeField`. -/
theorem unweightedBridgeField_def (π : Measure (Euclid d × Euclid d))
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) :
    unweightedBridgeField π v_s p_s z = weightedBridgeField π (fun _ ↦ 1) v_s p_s z := rfl

/-- Conditional expectation `𝔼_π[f(X, Y) | I_s = z]` with respect to the bridge kernel `p_s`. -/
def condExpBridge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Measure (Euclid d × Euclid d)) (p_s : Euclid d → Euclid d × Euclid d → ℝ)
    (f : Euclid d × Euclid d → E) (z : Euclid d) : E :=
  (bridgeDen π (fun _ ↦ 1) p_s z)⁻¹ • ∫ xy, p_s z xy • f xy ∂π

/-- Unfolding identity for `condExpBridge`. -/
theorem condExpBridge_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Measure (Euclid d × Euclid d)) (p_s : Euclid d → Euclid d × Euclid d → ℝ)
    (f : Euclid d × Euclid d → E) (z : Euclid d) :
    condExpBridge π p_s f z = (bridgeDen π (fun _ ↦ 1) p_s z)⁻¹ • ∫ xy, p_s z xy • f xy ∂π :=
  rfl

/-- Bridge conditional expectation of the vector velocity `v_s z` equals `unweightedBridgeField`. -/
theorem condExpBridge_eq_unweightedBridgeField (π : Measure (Euclid d × Euclid d))
    (p_s : Euclid d → Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d) (z : Euclid d) :
    condExpBridge π p_s (v_s z) z = unweightedBridgeField π v_s p_s z := by
  rw [condExpBridge_def, unweightedBridgeField_def, weightedBridgeField_def, bridgeNum_def]
  simp only [one_mul]

/-- Bridge conditional expectation of a scalar function `f` equals the `bridgeDen` ratio. -/
theorem condExpBridge_real_eq_div (π : Measure (Euclid d × Euclid d))
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (f : Euclid d × Euclid d → ℝ) (z : Euclid d) :
    condExpBridge π p_s f z = bridgeDen π f p_s z / bridgeDen π (fun _ ↦ 1) p_s z := by
  rw [condExpBridge_def, bridgeDen_def, smul_eq_mul, inv_mul_eq_div]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun xy ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Conditional covariance `Cov_π(f(X, Y), g(X, Y) | I_s = z)` between scalar weight/rate `f` and
vector velocity `g` under the bridge kernel `p_s`. -/
def condCovBridge (π : Measure (Euclid d × Euclid d))
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (f : Euclid d × Euclid d → ℝ)
    (g : Euclid d × Euclid d → Euclid d) (z : Euclid d) : Euclid d :=
  condExpBridge π p_s (fun xy ↦ f xy • g xy) z - condExpBridge π p_s f z • condExpBridge π p_s g z

/-- Unfolding identity for `condCovBridge`. -/
theorem condCovBridge_def (π : Measure (Euclid d × Euclid d))
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (f : Euclid d × Euclid d → ℝ)
    (g : Euclid d × Euclid d → Euclid d) (z : Euclid d) :
    condCovBridge π p_s f g z =
      condExpBridge π p_s (fun xy ↦ f xy • g xy) z -
        condExpBridge π p_s f z • condExpBridge π p_s g z := rfl

/-- Centered covariance identity
`Cov_π(f, g | I_s = z) = 𝔼_π[(f - 𝔼[f | I_s = z]) • (g - 𝔼[g | I_s = z]) | I_s = z]`. -/
theorem condCovBridge_eq_centered (π : Measure (Euclid d × Euclid d))
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (f : Euclid d × Euclid d → ℝ)
    (g : Euclid d × Euclid d → Euclid d) {z : Euclid d}
    (hden : bridgeDen π (fun _ ↦ 1) p_s z ≠ 0)
    (hp : Integrable (fun xy ↦ p_s z xy) π)
    (hfp : Integrable (fun xy ↦ p_s z xy * f xy) π)
    (hgp : Integrable (fun xy ↦ p_s z xy • g xy) π)
    (hfgp : Integrable (fun xy ↦ p_s z xy • (f xy • g xy)) π) :
    condCovBridge π p_s f g z =
      condExpBridge π p_s
        (fun xy ↦ (f xy - condExpBridge π p_s f z) • (g xy - condExpBridge π p_s g z)) z := by
  set D := bridgeDen π (fun _ ↦ 1) p_s z
  set mf := condExpBridge π p_s f z
  set mg := condExpBridge π p_s g z
  have h1 : Integrable (fun xy ↦ p_s z xy • (f xy • g xy)) π := hfgp
  have h2 : Integrable (fun xy ↦ mf • (p_s z xy • g xy)) π := hgp.smul mf
  have h3 : Integrable (fun xy ↦ (p_s z xy * f xy) • mg) π := hfp.smul_const mg
  have h4 : Integrable (fun xy ↦ (p_s z xy * mf) • mg) π := (hp.mul_const mf).smul_const mg
  have hsub1 := h1.sub h2
  have hsub2 := h3.sub h4
  have hexp : (fun xy ↦ p_s z xy • ((f xy - mf) • (g xy - mg))) =
      fun xy ↦ (p_s z xy • (f xy • g xy) - mf • (p_s z xy • g xy)) -
        ((p_s z xy * f xy) • mg - (p_s z xy * mf) • mg) := by
    ext xy i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hD_eq : ∫ xy, p_s z xy ∂π = D := by
    dsimp only [D]; rw [bridgeDen_def]
    exact integral_congr_ae (Eventually.of_forall fun xy ↦ by dsimp only; rw [one_mul])
  have hf_int : ∫ xy, p_s z xy * f xy ∂π = D * mf := by
    have hm : bridgeDen π f p_s z = ∫ xy, p_s z xy * f xy ∂π := by
      rw [bridgeDen_def]; exact integral_congr_ae (Eventually.of_forall fun xy ↦ mul_comm _ _)
    rw [← hm]; dsimp only [mf]; rw [condExpBridge_real_eq_div]
    change bridgeDen π f p_s z = D * (bridgeDen π f p_s z / D)
    field_simp [hden]
  have hg_int : ∫ xy, p_s z xy • g xy ∂π = D • mg := by
    dsimp only [mg]; rw [condExpBridge_def, smul_inv_smul₀ hden]
  have hi_eq : ∫ xy, ((p_s z xy • (f xy • g xy) - mf • (p_s z xy • g xy)) -
      ((p_s z xy * f xy) • mg - (p_s z xy * mf) • mg)) ∂π =
      ((∫ xy, p_s z xy • (f xy • g xy) ∂π) - mf • ∫ xy, p_s z xy • g xy ∂π) -
        ((∫ xy, p_s z xy * f xy ∂π) • mg - (∫ xy, p_s z xy * mf ∂π) • mg) := by
    have hs1 : ∫ xy, (p_s z xy • (f xy • g xy) - mf • (p_s z xy • g xy)) ∂π =
        (∫ xy, p_s z xy • (f xy • g xy) ∂π) - mf • ∫ xy, p_s z xy • g xy ∂π := by
      have hsub := integral_sub h1 h2
      change ∫ xy, (p_s z xy • (f xy • g xy) - mf • (p_s z xy • g xy)) ∂π =
          (∫ xy, p_s z xy • (f xy • g xy) ∂π) - ∫ xy, mf • (p_s z xy • g xy) ∂π at hsub
      rw [hsub, integral_smul]
    have hs2 : ∫ xy, ((p_s z xy * f xy) • mg - (p_s z xy * mf) • mg) ∂π =
        (∫ xy, p_s z xy * f xy ∂π) • mg - (∫ xy, p_s z xy * mf ∂π) • mg := by
      have hsub := integral_sub h3 h4
      change ∫ xy, ((p_s z xy * f xy) • mg - (p_s z xy * mf) • mg) ∂π =
          (∫ xy, (p_s z xy * f xy) • mg ∂π) - ∫ xy, (p_s z xy * mf) • mg ∂π at hsub
      rw [hsub, integral_smul_const, integral_smul_const]
    have hs12 := integral_sub hsub1 hsub2
    change ∫ xy, ((p_s z xy • (f xy • g xy) - mf • (p_s z xy • g xy)) -
        ((p_s z xy * f xy) • mg - (p_s z xy * mf) • mg)) ∂π =
        (∫ xy, (p_s z xy • (f xy • g xy) - mf • (p_s z xy • g xy)) ∂π) -
        (∫ xy, ((p_s z xy * f xy) • mg - (p_s z xy * mf) • mg) ∂π) at hs12
    rw [hs12, hs1, hs2]
  rw [condExpBridge_def, hexp, hi_eq, integral_mul_const, hD_eq, hf_int, hg_int, condCovBridge_def]
  have hcross : ((∫ xy, p_s z xy • (f xy • g xy) ∂π) - mf • (D • mg)) -
      ((D * mf) • mg - (D * mf) • mg) =
      (∫ xy, p_s z xy • (f xy • g xy) ∂π) - (D * mf) • mg := by
    rw [sub_self, sub_zero, smul_smul, mul_comm]
  rw [hcross, smul_sub, smul_smul]
  have hinv_D : (bridgeDen π (fun _ ↦ 1) p_s z)⁻¹ * (D * mf) = mf := by
    change D⁻¹ * (D * mf) = mf
    rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
  rw [hinv_D]; rfl

/-- **Pointwise Pythagorean MSE decomposition for weighted conditional flow matching**: for any
predictor vector `βz : Euclid d` at state `z`, the `w`-weighted bridge MSE decomposes orthogonally
into the minimum attained at `weightedBridgeField π w v_s p_s z` plus
`bridgeDen π w p_s z * ‖βz - weightedBridgeField π w v_s p_s z‖ ^ 2`. -/
theorem weightedBridgeField_minimizes_pointwise_mse
    (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d)
    (hden : bridgeDen π w p_s z ≠ 0)
    (hwp : Integrable (fun xy ↦ w xy * p_s z xy) π)
    (hnum : Integrable (fun xy ↦ (w xy * p_s z xy) • v_s z xy) π)
    (hsq : Integrable (fun xy ↦ (w xy * p_s z xy) * ‖v_s z xy‖ ^ 2) π)
    (βz : Euclid d) :
    ∫ xy, (w xy * p_s z xy) * ‖v_s z xy - βz‖ ^ 2 ∂π =
      (∫ xy, (w xy * p_s z xy) * ‖v_s z xy - weightedBridgeField π w v_s p_s z‖ ^ 2 ∂π) +
        bridgeDen π w p_s z * ‖βz - weightedBridgeField π w v_s p_s z‖ ^ 2 := by
  set D := bridgeDen π w p_s z
  set βstar := weightedBridgeField π w v_s p_s z
  have hinter : Integrable (fun xy ↦ (w xy * p_s z xy) • (v_s z xy - βstar)) π := by
    have hex : (fun xy ↦ (w xy * p_s z xy) • (v_s z xy - βstar)) =
        fun xy ↦ (w xy * p_s z xy) • v_s z xy - (w xy * p_s z xy) • βstar :=
      funext fun xy ↦ smul_sub (w xy * p_s z xy) (v_s z xy) βstar
    rw [hex]; exact hnum.sub (hwp.smul_const βstar)
  have h1 : Integrable (fun xy ↦ (w xy * p_s z xy) * ‖v_s z xy - βstar‖ ^ 2) π := by
    have hex : (fun xy ↦ (w xy * p_s z xy) * ‖v_s z xy - βstar‖ ^ 2) =
        fun xy ↦ ((w xy * p_s z xy) * ‖v_s z xy‖ ^ 2 -
          2 * ⟪(w xy * p_s z xy) • v_s z xy, βstar⟫_ℝ) +
          (w xy * p_s z xy) * ‖βstar‖ ^ 2 := by
      ext xy
      rw [norm_sub_sq_real (v_s z xy) βstar, real_inner_smul_left]; ring
    rw [hex]
    have h_in : Integrable (fun xy ↦ ⟪(w xy * p_s z xy) • v_s z xy, βstar⟫_ℝ) π := by
      have h_clm := (innerSL ℝ βstar).integrable_comp hnum
      exact h_clm.congr (ae_of_all π fun xy ↦ by
        dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_comm])
    exact (hsq.sub (h_in.const_mul 2)).add (hwp.mul_const _)
  have h2 : Integrable (fun xy ↦ (w xy * p_s z xy) * ‖βstar - βz‖ ^ 2) π :=
    hwp.mul_const _
  have h3 : Integrable (fun xy ↦ 2 * ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ)
      π := by
    have hint_in : Integrable (fun xy ↦ ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ)
        π :=
      ((innerSL ℝ (βstar - βz)).integrable_comp hinter).congr
        (ae_of_all π fun xy ↦ by
          dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_comm])
    exact hint_in.const_mul 2
  have hsplit : (fun xy ↦ (w xy * p_s z xy) * ‖v_s z xy - βz‖ ^ 2) =
      fun xy ↦ ((w xy * p_s z xy) * ‖v_s z xy - βstar‖ ^ 2 +
        (w xy * p_s z xy) * ‖βstar - βz‖ ^ 2) +
        2 * ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ := by
    ext xy
    have hsub : v_s z xy - βz = (v_s z xy - βstar) + (βstar - βz) := by abel
    rw [hsub, norm_add_sq_real (v_s z xy - βstar) (βstar - βz), real_inner_smul_left]; ring
  have hcross : ∫ xy, 2 * ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ ∂π = 0 := by
    have hlin : ∫ xy, ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ ∂π =
        ⟪∫ xy, (w xy * p_s z xy) • (v_s z xy - βstar) ∂π, βstar - βz⟫_ℝ := by
      have hcomm := (innerSL ℝ (βstar - βz)).integral_comp_comm hinter
      simp_rw [innerSL_apply_apply] at hcomm
      simpa only [real_inner_comm] using hcomm
    have hzero_int : ∫ xy, (w xy * p_s z xy) • (v_s z xy - βstar) ∂π = 0 := by
      have hex : (fun xy ↦ (w xy * p_s z xy) • (v_s z xy - βstar)) =
          fun xy ↦ (w xy * p_s z xy) • v_s z xy - (w xy * p_s z xy) • βstar :=
        funext fun xy ↦ smul_sub (w xy * p_s z xy) (v_s z xy) βstar
      rw [hex, integral_sub hnum (hwp.smul_const βstar), integral_smul_const]
      change bridgeNum π w v_s p_s z - D • βstar = 0
      dsimp only [βstar]; rw [weightedBridgeField_def, smul_inv_smul₀ hden, sub_self]
    rw [integral_const_mul, hlin, hzero_int, inner_zero_left, mul_zero]
  have hadd12 : ∫ xy, (((w xy * p_s z xy) * ‖v_s z xy - βstar‖ ^ 2 +
      (w xy * p_s z xy) * ‖βstar - βz‖ ^ 2) +
      2 * ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ) ∂π =
      ((∫ xy, (w xy * p_s z xy) * ‖v_s z xy - βstar‖ ^ 2 ∂π) +
        ∫ xy, (w xy * p_s z xy) * ‖βstar - βz‖ ^ 2 ∂π) +
        ∫ xy, 2 * ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ ∂π := by
    calc ∫ xy, (((w xy * p_s z xy) * ‖v_s z xy - βstar‖ ^ 2 +
          (w xy * p_s z xy) * ‖βstar - βz‖ ^ 2) +
          2 * ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ) ∂π
      _ = (∫ xy, ((w xy * p_s z xy) * ‖v_s z xy - βstar‖ ^ 2 +
            (w xy * p_s z xy) * ‖βstar - βz‖ ^ 2) ∂π) +
          ∫ xy, 2 * ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ ∂π :=
            integral_add (h1.add h2) h3
      _ = ((∫ xy, (w xy * p_s z xy) * ‖v_s z xy - βstar‖ ^ 2 ∂π) +
            ∫ xy, (w xy * p_s z xy) * ‖βstar - βz‖ ^ 2 ∂π) +
          ∫ xy, 2 * ⟪(w xy * p_s z xy) • (v_s z xy - βstar), βstar - βz⟫_ℝ ∂π := by
            rw [integral_add h1 h2]
  rw [hsplit, hadd12, hcross, add_zero, integral_mul_const, norm_sub_rev βstar βz]; rfl

/-- **Integrated MSE Pythagorean optimality for weighted conditional flow matching**: for any
measurable predictor `β : Euclid d → Euclid d`, integrating over `z` with Lebesgue measure yields
`∫ z ∫ xy, w(xy) p_s(z | xy) ‖v_s(z | xy) - β(z)‖² dπ dz = min + ∫ z, D(z) ‖β(z) - β*(z)‖² dz`,
so `weightedBridgeField π w v_s p_s` minimizes the integrated weighted CFM loss. -/
theorem weightedBridgeField_minimizes_integrated_mse
    (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (β : Euclid d → Euclid d)
    (hden : ∀ z, bridgeDen π w p_s z ≠ 0)
    (hden_nn : ∀ z, 0 ≤ bridgeDen π w p_s z)
    (hwp : ∀ z, Integrable (fun xy ↦ w xy * p_s z xy) π)
    (hnum : ∀ z, Integrable (fun xy ↦ (w xy * p_s z xy) • v_s z xy) π)
    (hsq : ∀ z, Integrable (fun xy ↦ (w xy * p_s z xy) * ‖v_s z xy‖ ^ 2) π)
    (hloss_opt : Integrable (fun z ↦ ∫ xy, (w xy * p_s z xy) *
      ‖v_s z xy - weightedBridgeField π w v_s p_s z‖ ^ 2 ∂π) volume)
    (hexcess : Integrable (fun z ↦ bridgeDen π w p_s z *
      ‖β z - weightedBridgeField π w v_s p_s z‖ ^ 2) volume) :
    ∫ z, (∫ xy, (w xy * p_s z xy) * ‖v_s z xy - β z‖ ^ 2 ∂π) =
      (∫ z, (∫ xy, (w xy * p_s z xy) * ‖v_s z xy - weightedBridgeField π w v_s p_s z‖ ^ 2 ∂π)) +
        (∫ z, bridgeDen π w p_s z * ‖β z - weightedBridgeField π w v_s p_s z‖ ^ 2) ∧
    ∫ z, (∫ xy, (w xy * p_s z xy) * ‖v_s z xy - weightedBridgeField π w v_s p_s z‖ ^ 2 ∂π) ≤
      ∫ z, (∫ xy, (w xy * p_s z xy) * ‖v_s z xy - β z‖ ^ 2 ∂π) := by
  have hpt : (fun z ↦ ∫ xy, (w xy * p_s z xy) * ‖v_s z xy - β z‖ ^ 2 ∂π) =
      fun z ↦ (∫ xy, (w xy * p_s z xy) * ‖v_s z xy - weightedBridgeField π w v_s p_s z‖ ^ 2 ∂π) +
        bridgeDen π w p_s z * ‖β z - weightedBridgeField π w v_s p_s z‖ ^ 2 :=
    funext fun z ↦ weightedBridgeField_minimizes_pointwise_mse π w v_s p_s z (hden z) (hwp z)
      (hnum z) (hsq z) (β z)
  have hid : ∫ z, (∫ xy, (w xy * p_s z xy) * ‖v_s z xy - β z‖ ^ 2 ∂π) =
      (∫ z, (∫ xy, (w xy * p_s z xy) * ‖v_s z xy - weightedBridgeField π w v_s p_s z‖ ^ 2 ∂π)) +
        ∫ z, bridgeDen π w p_s z * ‖β z - weightedBridgeField π w v_s p_s z‖ ^ 2 := by
    rw [hpt, integral_add hloss_opt hexcess]
  have hnn : 0 ≤ ∫ z, bridgeDen π w p_s z * ‖β z - weightedBridgeField π w v_s p_s z‖ ^ 2 :=
    integral_nonneg fun z ↦ mul_nonneg (hden_nn z) (sq_nonneg _)
  exact ⟨hid, by linarith⟩

/-- **Tilting-to-weighted CFM equivalence**: for any nonnegative measurable weight `w` (e.g.
Gibbs weights `w(x, y) = exp(δ (a(x) + b(y)))` or normalized `(Z⁻¹ w)`), the weighted CFM
minimizer `weightedBridgeField π w v_s p_s z` equals the unweighted CFM minimizer
`unweightedBridgeField (π.withDensity (fun xy ↦ ENNReal.ofReal (w xy))) v_s p_s z`. -/
theorem weightedBridgeField_eq_unweightedBridgeField_withDensity
    (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d)
    (hw_meas : Measurable w) (hw_nn : ∀ xy, 0 ≤ w xy) :
    weightedBridgeField π w v_s p_s z =
      unweightedBridgeField (π.withDensity fun xy ↦ ENNReal.ofReal (w xy)) v_s p_s z := by
  have hf_meas : Measurable fun xy ↦ ENNReal.ofReal (w xy) := ENNReal.measurable_ofReal.comp hw_meas
  have hf_top : ∀ᵐ xy ∂π, ENNReal.ofReal (w xy) < (∞ : ℝ≥0∞) :=
    ae_of_all π fun _ ↦ ENNReal.ofReal_lt_top
  have hden_eq : bridgeDen (π.withDensity fun xy ↦ ENNReal.ofReal (w xy)) (fun _ ↦ 1) p_s z =
      bridgeDen π w p_s z := by
    rw [bridgeDen_def, bridgeDen_def, integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
    refine integral_congr_ae (ae_of_all π fun xy ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hw_nn xy), smul_eq_mul, one_mul]
  have hnum_eq : bridgeNum (π.withDensity fun xy ↦ ENNReal.ofReal (w xy)) (fun _ ↦ 1) v_s p_s z =
      bridgeNum π w v_s p_s z := by
    rw [bridgeNum_def, bridgeNum_def, integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
    refine integral_congr_ae (ae_of_all π fun xy ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hw_nn xy), one_mul, smul_smul]
  rw [unweightedBridgeField_def, weightedBridgeField_def, weightedBridgeField_def,
    hden_eq, hnum_eq]

/-- Scale invariance of `weightedBridgeField` under multiplying weights by `c ≠ 0` (reflecting the
cancellation of the global Gibbs partition function `Z`). -/
theorem weightedBridgeField_const_mul
    (π : Measure (Euclid d × Euclid d)) (c : ℝ) (hc : c ≠ 0) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) :
    weightedBridgeField π (fun xy ↦ c * w xy) v_s p_s z =
      weightedBridgeField π w v_s p_s z := by
  have hden_eq : bridgeDen π (fun xy ↦ c * w xy) p_s z = c * bridgeDen π w p_s z := by
    rw [bridgeDen_def, bridgeDen_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun xy ↦ by ring)
  have hnum_eq : bridgeNum π (fun xy ↦ c * w xy) v_s p_s z = c • bridgeNum π w v_s p_s z := by
    rw [bridgeNum_def, bridgeNum_def, ← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun xy ↦ by
      dsimp only; rw [mul_assoc, mul_smul])
  rw [weightedBridgeField_def, weightedBridgeField_def, hden_eq, hnum_eq, mul_inv, smul_smul]
  congr 1; field_simp [hc]

end WeightedCFM

/-! ### 3. Continuous covariance ODE and normalized discrete update -/

section CovarianceUpdates

variable {d : ℕ}

/-- **Continuous covariance ODE along exponential tilting**: along a `C¹` exponential tilting
family `π_t = exp(Φ_t) • π₀` with `∂_t Φ(t₀) = Φ'(t₀)`, the time derivative of the unweighted
CFM vector field `t ↦ unweightedBridgeField (π_t) v_s p_s z` at `t₀` equals the conditional
covariance `condCovBridge (π_{t₀}) p_s (Φ' t₀) (v_s z) z`. -/
theorem hasDerivAt_unweightedBridgeField_tilted_eq_condCovBridge
    (π₀ : Measure (Euclid d × Euclid d))
    (Φ Φ' : ℝ → Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ)
    (z : Euclid d) {t₀ r : ℝ} (hr : 0 < r)
    (hΦ_meas : ∀ t ∈ Metric.ball t₀ r, Measurable (Φ t))
    (hΦ'_meas : AEStronglyMeasurable (fun xy ↦ Φ' t₀ xy * Real.exp (Φ t₀ xy) * p_s z xy) π₀)
    (hΦ'_v_meas :
      AEStronglyMeasurable (fun xy ↦ (Φ' t₀ xy * Real.exp (Φ t₀ xy) * p_s z xy) • v_s z xy) π₀)
    (hΦ_diff : ∀ᵐ xy ∂π₀, ∀ t ∈ Metric.ball t₀ r, HasDerivAt (fun s ↦ Φ s xy) (Φ' t xy) t)
    (hp_meas : ∀ t ∈ Metric.ball t₀ r,
      AEStronglyMeasurable (fun xy ↦ Real.exp (Φ t xy) * p_s z xy) π₀)
    (hpv_meas : ∀ t ∈ Metric.ball t₀ r,
      AEStronglyMeasurable (fun xy ↦ (Real.exp (Φ t xy) * p_s z xy) • v_s z xy) π₀)
    (hp_int₀ : Integrable (fun xy ↦ Real.exp (Φ t₀ xy) * p_s z xy) π₀)
    (hpv_int₀ : Integrable (fun xy ↦ (Real.exp (Φ t₀ xy) * p_s z xy) • v_s z xy) π₀)
    (bound : Euclid d × Euclid d → ℝ) (hbound_int : Integrable bound π₀)
    (hbound_den : ∀ᵐ xy ∂π₀, ∀ t ∈ Metric.ball t₀ r,
      ‖Φ' t xy * Real.exp (Φ t xy) * p_s z xy‖ ≤ bound xy)
    (hbound_num : ∀ᵐ xy ∂π₀, ∀ t ∈ Metric.ball t₀ r,
      ‖(Φ' t xy * Real.exp (Φ t xy) * p_s z xy) • v_s z xy‖ ≤ bound xy)
    (hden_pos : bridgeDen (π₀.withDensity fun xy ↦ ENNReal.ofReal (Real.exp (Φ t₀ xy)))
      (fun _ ↦ 1) p_s z ≠ 0) :
    let π := fun t : ℝ ↦ π₀.withDensity fun xy ↦ ENNReal.ofReal (Real.exp (Φ t xy))
    HasDerivAt (fun t ↦ unweightedBridgeField (π t) v_s p_s z)
      (condCovBridge (π t₀) p_s (Φ' t₀) (v_s z) z) t₀ := by
  intro π
  have hden_eq (t : ℝ) (ht : t ∈ Metric.ball t₀ r) :
      bridgeDen (π t) (fun _ ↦ 1) p_s z = ∫ xy, Real.exp (Φ t xy) * p_s z xy ∂π₀ := by
    have hf_m : Measurable (fun xy ↦ ENNReal.ofReal (Real.exp (Φ t xy))) :=
      ENNReal.measurable_ofReal.comp ((hΦ_meas t ht).exp)
    have hf_top : ∀ᵐ xy ∂π₀, ENNReal.ofReal (Real.exp (Φ t xy)) < (∞ : ℝ≥0∞) :=
      ae_of_all π₀ fun _ ↦ ENNReal.ofReal_lt_top
    rw [bridgeDen_def, integral_withDensity_eq_integral_toReal_smul hf_m hf_top]
    refine integral_congr_ae (ae_of_all π₀ fun xy ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, one_mul]
  have hnum_eq (t : ℝ) (ht : t ∈ Metric.ball t₀ r) :
      bridgeNum (π t) (fun _ ↦ 1) v_s p_s z =
        ∫ xy, (Real.exp (Φ t xy) * p_s z xy) • v_s z xy ∂π₀ := by
    have hf_m : Measurable (fun xy ↦ ENNReal.ofReal (Real.exp (Φ t xy))) :=
      ENNReal.measurable_ofReal.comp ((hΦ_meas t ht).exp)
    have hf_top : ∀ᵐ xy ∂π₀, ENNReal.ofReal (Real.exp (Φ t xy)) < (∞ : ℝ≥0∞) :=
      ae_of_all π₀ fun _ ↦ ENNReal.ofReal_lt_top
    rw [bridgeNum_def, integral_withDensity_eq_integral_toReal_smul hf_m hf_top]
    refine integral_congr_ae (ae_of_all π₀ fun xy ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, one_mul, smul_smul]
  have hD_deriv : HasDerivAt (fun t ↦ bridgeDen (π t) (fun _ ↦ 1) p_s z)
      (∫ xy, Φ' t₀ xy * Real.exp (Φ t₀ xy) * p_s z xy ∂π₀) t₀ := by
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π₀) (x₀ := t₀)
      (s := Metric.ball t₀ r)
      (F := fun t xy ↦ Real.exp (Φ t xy) * p_s z xy)
      (F' := fun t xy ↦ Φ' t xy * Real.exp (Φ t xy) * p_s z xy)
      (bound := bound) (Metric.ball_mem_nhds t₀ hr)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr) hp_meas)
      hp_int₀ hΦ'_meas hbound_den hbound_int
      (hΦ_diff.mono fun xy hxy t ht ↦ by
        have h := ((hxy t ht).exp).mul_const (p_s z xy)
        refine h.congr_deriv ?_; ring)).2
    exact hpar.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr) hden_eq)
  have hN_deriv : HasDerivAt (fun t ↦ bridgeNum (π t) (fun _ ↦ 1) v_s p_s z)
      (∫ xy, (Φ' t₀ xy * Real.exp (Φ t₀ xy) * p_s z xy) • v_s z xy ∂π₀) t₀ := by
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π₀) (x₀ := t₀)
      (s := Metric.ball t₀ r)
      (F := fun t xy ↦ (Real.exp (Φ t xy) * p_s z xy) • v_s z xy)
      (F' := fun t xy ↦ (Φ' t xy * Real.exp (Φ t xy) * p_s z xy) • v_s z xy)
      (bound := bound) (Metric.ball_mem_nhds t₀ hr)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr) hpv_meas)
      hpv_int₀ hΦ'_v_meas hbound_num hbound_int
      (hΦ_diff.mono fun xy hxy t ht ↦ by
        have h := (((hxy t ht).exp).mul_const (p_s z xy)).smul_const (v_s z xy)
        refine h.congr_deriv ?_
        congr 1; ring)).2
    exact hpar.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr) hnum_eq)
  have hquot := (hD_deriv.inv hden_pos).smul hN_deriv
  set D := bridgeDen (π t₀) (fun _ ↦ 1) p_s z
  set N := bridgeNum (π t₀) (fun _ ↦ 1) v_s p_s z
  set D' := ∫ xy, Φ' t₀ xy * Real.exp (Φ t₀ xy) * p_s z xy ∂π₀
  set N' := ∫ xy, (Φ' t₀ xy * Real.exp (Φ t₀ xy) * p_s z xy) • v_s z xy ∂π₀
  have hf_m₀ : Measurable (fun xy ↦ ENNReal.ofReal (Real.exp (Φ t₀ xy))) :=
    ENNReal.measurable_ofReal.comp ((hΦ_meas t₀ (Metric.mem_ball_self hr)).exp)
  have hf_top₀ : ∀ᵐ xy ∂π₀, ENNReal.ofReal (Real.exp (Φ t₀ xy)) < (∞ : ℝ≥0∞) :=
    ae_of_all π₀ fun _ ↦ ENNReal.ofReal_lt_top
  have hD'_eq : ∫ xy, p_s z xy • Φ' t₀ xy ∂(π t₀) = D' := by
    rw [integral_withDensity_eq_integral_toReal_smul hf_m₀ hf_top₀]
    refine integral_congr_ae (ae_of_all π₀ fun xy ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, smul_eq_mul]; ring
  have hN'_eq : ∫ xy, p_s z xy • (Φ' t₀ xy • v_s z xy) ∂(π t₀) = N' := by
    rw [integral_withDensity_eq_integral_toReal_smul hf_m₀ hf_top₀]
    refine integral_congr_ae (ae_of_all π₀ fun xy ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_smul, smul_smul]
    congr 1; ring
  have hcov_eq : condCovBridge (π t₀) p_s (Φ' t₀) (v_s z) z =
      (-(D' / D ^ 2)) • N + D⁻¹ • N' := by
    rw [condCovBridge_def, condExpBridge_def, condExpBridge_def, condExpBridge_def,
      hD'_eq, hN'_eq]
    have hN_eq : (∫ xy, p_s z xy • v_s z xy ∂(π t₀)) = N := by
      dsimp only [N]; rw [bridgeNum_def]; simp only [one_mul]
    have hD_def : bridgeDen (π t₀) (fun _ ↦ 1) p_s z = D := rfl
    rw [hD_def, hN_eq, smul_eq_mul, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]
    congr 1
    · congr 1; field_simp [hden_pos]
  rw [hcov_eq]
  have hquot' : HasDerivAt (fun t ↦ (bridgeDen (π t) (fun _ ↦ 1) p_s z)⁻¹ •
      bridgeNum (π t) (fun _ ↦ 1) v_s p_s z)
      ((-(D' / D ^ 2)) • N + D⁻¹ • N') t₀ := by
    refine hquot.congr_deriv ?_
    have hD_eval : (fun t ↦ bridgeDen (π t) (fun _ ↦ 1) p_s z)⁻¹ t₀ = D⁻¹ := rfl
    rw [hD_eval, add_comm, neg_div]
  exact hquot'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    change unweightedBridgeField (π t) v_s p_s z =
      (bridgeDen (π t) (fun _ ↦ 1) p_s z)⁻¹ • bridgeNum (π t) (fun _ ↦ 1) v_s p_s z
    rw [unweightedBridgeField_def, weightedBridgeField_def])

/-- **Normalized discrete covariance update**: for any coupling `π`, weight `w`, velocity `v_s`,
and bridge kernel `p_s`, if the weighted and unweighted denominators are nonzero, then
`weightedBridgeField π w v_s p_s z` equals
`unweightedBridgeField π v_s p_s z + (condExpBridge π p_s w z)⁻¹ • condCovBridge π p_s w (v_s z) z`.
-/
theorem weightedBridgeField_eq_add_inv_smul_condCov
    (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d)
    (hden_w : bridgeDen π w p_s z ≠ 0)
    (hden_1 : bridgeDen π (fun _ ↦ 1) p_s z ≠ 0) :
    weightedBridgeField π w v_s p_s z =
      unweightedBridgeField π v_s p_s z +
        (condExpBridge π p_s w z)⁻¹ • condCovBridge π p_s w (v_s z) z := by
  set D1 := bridgeDen π (fun _ ↦ 1) p_s z
  set Dw := bridgeDen π w p_s z
  have hEw : condExpBridge π p_s w z = Dw / D1 := by
    rw [condExpBridge_real_eq_div]
  have hE1 : condExpBridge π p_s (fun xy ↦ w xy • v_s z xy) z =
      D1⁻¹ • bridgeNum π w v_s p_s z := by
    rw [condExpBridge_def]
    congr 1; rw [bridgeNum_def]
    exact integral_congr_ae (Eventually.of_forall fun xy ↦ by
      dsimp only; rw [smul_smul, mul_comm])
  have hCov : condCovBridge π p_s w (v_s z) z =
      D1⁻¹ • bridgeNum π w v_s p_s z -
        (Dw / D1) • unweightedBridgeField π v_s p_s z := by
    rw [condCovBridge_def, hE1, hEw, condExpBridge_eq_unweightedBridgeField]
  rw [hCov, smul_sub, smul_smul, hEw, inv_div, smul_smul]
  have hcoef1 : (D1 / Dw) * D1⁻¹ = Dw⁻¹ := by field_simp [hden_1, hden_w]
  have hcoef2 : (D1 / Dw) * (Dw / D1) = 1 := by field_simp [hden_1, hden_w]
  rw [hcoef1, hcoef2, one_smul, ← weightedBridgeField_def, add_sub_cancel]

/-- **Exact characterization of the normalization factor in the discrete covariance update**:
the unnormalized covariance update
`weightedBridgeField π w v_s p_s z = unweightedBridgeField π v_s p_s z + condCovBridge π p_s w ...`
holds if and only if either `condCovBridge π p_s w (v_s z) z = 0` or
`condExpBridge π p_s w z = 1`. -/
theorem weightedBridgeField_eq_add_condCov_iff
    (π : Measure (Euclid d × Euclid d)) (w : Euclid d × Euclid d → ℝ)
    (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d)
    (hden_w : bridgeDen π w p_s z ≠ 0)
    (hden_1 : bridgeDen π (fun _ ↦ 1) p_s z ≠ 0) :
    weightedBridgeField π w v_s p_s z =
        unweightedBridgeField π v_s p_s z + condCovBridge π p_s w (v_s z) z ↔
      condCovBridge π p_s w (v_s z) z = 0 ∨ condExpBridge π p_s w z = 1 := by
  have hnorm := weightedBridgeField_eq_add_inv_smul_condCov π w v_s p_s z hden_w hden_1
  rw [hnorm, add_left_cancel_iff]
  have hEw : condExpBridge π p_s w z ≠ 0 := by
    rw [condExpBridge_real_eq_div]
    exact div_ne_zero hden_w hden_1
  constructor
  · intro h
    by_cases hcov : condCovBridge π p_s w (v_s z) z = 0
    · exact Or.inl hcov
    · refine Or.inr ?_
      have hdiff : ((condExpBridge π p_s w z)⁻¹ - 1) • condCovBridge π p_s w (v_s z) z = 0 := by
        rw [sub_smul, one_smul, h, sub_self]
      have hsc := (smul_eq_zero.mp hdiff).resolve_right hcov
      have hinv : (condExpBridge π p_s w z)⁻¹ = 1 := sub_eq_zero.mp hsc
      exact inv_eq_one.mp hinv
  · rintro (hcov | h1)
    · rw [hcov, smul_zero]
    · rw [h1, inv_one, one_smul]

end CovarianceUpdates

end Papers.arxiv_2605_11944
