module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.BisectionSearch
public import Papers.arxiv_2602_24225.PDSKKT

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Branch Root-Finding Algorithm for PDS Optimization

Formalizes the reparametrized functions $\beta_{i,\ell}(s)$, $t_i(s)$, $F_\ell(s)$,
$Q_{i,\ell}(s)$, $M_\ell(s)$, the upper endpoint $s_{\ell,\max}$, their derivatives and
monotonicity properties, and Algorithm 1 (`\label{mixed_branch_roots}`, `pdsComputeRootsForIndex`)
for the mixed-branch KKT equation $H_\ell^+(\lambda) = 1$ from Section III-B and Section VI of
Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading Channel"*
(`arXiv:2602.24225v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.pdsWeightCoeff`, `pdsMixedBeta`, `pdsMixedT`, `pdsMixedF`,
  `pdsMixedQ`, `pdsMixedM`, `pdsSLMax`, `pdsMixedLamOfS`: reparametrized mixed-branch functions
  and interval-endpoint correspondence.
* `Papers.arxiv_2602_24225.hasDerivAt_pdsMixedT`, `hasDerivAt_pdsMixedF`,
  `hasDerivAt_pdsMixedQ`, `pdsMixedQ_deriv_pos`, `strictMonoOn_pdsMixedM`,
  `pdsMixedM_two_neg`, `continuousOn_pdsMixedF`, `continuousOn_pdsMixedM`: differential calculus,
  positivity of $Q_{i,\ell}'(s)$ for $s > 2$, strict monotonicity of $M_\ell$, and continuity.
* `Papers.arxiv_2602_24225.pdsComputeRootsForIndex`,
  `card_pdsComputeRootsForIndex_le_two`, `mem_pdsComputeRootsForIndex_iff`: constructive
  algorithm via `bisectionSearch`, cardinality bound $\le 2$, and exact root characterization.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section III-B (lines 1036--1091): definitions and Algorithm 1 (`\label{mixed_branch_roots}`,
    `ComputeRootsForIndex`).
  - Section VI (lines 2008--2099): reparametrization $H_\ell^+(\lambda) = F_\ell(s)$, derivative
    formulas, Lemma 9 (`lines 2044--2046`, $Q_{i,\ell}'(s) > 0$ for $s > 2$), strict
    monotonicity of $M_\ell$, and correctness of Algorithm 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter Real Set
open scoped BigOperators Topology

/-! ### 1. Definitions and interval correspondence -/

section MixedBranchDefs

/-- Exponential weight coefficient $a_i = (2^R)^i$ (indexed from $0$ in `Fin K`). -/
def pdsWeightCoeff {K : ℕ} (R : ℝ) (i : Fin K) : ℝ :=
  ((2 : ℝ) ^ R) ^ (i : ℕ)

theorem pdsWeightCoeff_def {K : ℕ} (R : ℝ) (i : Fin K) :
    pdsWeightCoeff R i = ((2 : ℝ) ^ R) ^ (i : ℕ) := by rfl

theorem pdsWeightCoeff_pos {K : ℕ} (R : ℝ) (i : Fin K) : 0 < pdsWeightCoeff R i := by
  rw [pdsWeightCoeff_def]
  exact pow_pos (Real.rpow_pos_of_pos two_pos R) _

theorem pdsWeightCoeff_le {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {i j : Fin K} (hij : i ≤ j) :
    pdsWeightCoeff R i ≤ pdsWeightCoeff R j := by
  rw [pdsWeightCoeff_def, pdsWeightCoeff_def]
  exact pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hR) (Fin.le_def.mp hij)

/-- Mixed-branch Lambert-$W$ argument
$\beta_{i,\ell}(s) = -\frac{1}{2}\sqrt{s^2 e^{-s} \frac{d_\ell a_i}{d_i a_\ell}}$. -/
def pdsMixedBeta {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i ℓ : Fin K) (s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    Real.sqrt (s ^ 2 * Real.exp (-s) * (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ)))

theorem pdsMixedBeta_def {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i ℓ : Fin K) (s : ℝ) :
    pdsMixedBeta R d i ℓ s =
      -(1 / 2 : ℝ) * Real.sqrt
        (s ^ 2 * Real.exp (-s) * (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ))) := by
  rfl

/-- Principal-branch coordinate $t_i(s) = -2 W_0(\beta_{i,\ell}(s))$ for $i < \ell$. -/
def pdsMixedT {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i ℓ : Fin K) (s : ℝ) : ℝ :=
  -2 * Real.lambertW (pdsMixedBeta R d i ℓ s)

theorem pdsMixedT_def {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i ℓ : Fin K) (s : ℝ) :
    pdsMixedT R d i ℓ s = -2 * Real.lambertW (pdsMixedBeta R d i ℓ s) := by rfl

/-- Reparametrized constraint function
$F_\ell(s) = \theta \left(\sum_{i < \ell} \frac{a_i}{t_i(s)} + \frac{a_\ell}{s}\right)$. -/
def pdsMixedF {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (s : ℝ) : ℝ :=
  θ * ((∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i / pdsMixedT R d i ℓ s) +
    pdsWeightCoeff R ℓ / s)

theorem pdsMixedF_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (s : ℝ) :
    pdsMixedF R θ d ℓ s =
      θ * ((∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i / pdsMixedT R d i ℓ s) +
        pdsWeightCoeff R ℓ / s) := by rfl

/-- Auxiliary ratio $Q_{i,\ell}(s) = \frac{s(2 - s)}{t_i(s)(t_i(s) - 2)}$ for $i < \ell$. -/
def pdsMixedQ {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i ℓ : Fin K) (s : ℝ) : ℝ :=
  s * (2 - s) / (pdsMixedT R d i ℓ s * (pdsMixedT R d i ℓ s - 2))

theorem pdsMixedQ_def {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i ℓ : Fin K) (s : ℝ) :
    pdsMixedQ R d i ℓ s =
      s * (2 - s) / (pdsMixedT R d i ℓ s * (pdsMixedT R d i ℓ s - 2)) := by rfl

/-- Derivative numerator $M_\ell(s) = \sum_{i < \ell} a_i Q_{i,\ell}(s) - a_\ell$. -/
def pdsMixedM {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (s : ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i * pdsMixedQ R d i ℓ s) -
    pdsWeightCoeff R ℓ

theorem pdsMixedM_def {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (s : ℝ) :
    pdsMixedM R d ℓ s =
      (∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i * pdsMixedQ R d i ℓ s) -
        pdsWeightCoeff R ℓ := by rfl

/-- Upper endpoint
$s_{\ell,\max} = -2 W_{-1}\!\left(-\frac{1}{2}\sqrt{\frac{d_1 \theta^2 e^{-\theta} a_\ell}
{d_\ell}}\right)$. -/
def pdsSLMax {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : ℝ :=
  -2 * Real.lambertWNeg
    (-(1 / 2 : ℝ) * Real.sqrt
      (d ⟨0, Nat.zero_lt_of_lt ℓ.isLt⟩ * θ ^ 2 * Real.exp (-θ) * pdsWeightCoeff R ℓ / d ℓ))

theorem pdsSLMax_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    pdsSLMax R θ d ℓ =
      -2 * Real.lambertWNeg
        (-(1 / 2 : ℝ) * Real.sqrt
          (d ⟨0, Nat.zero_lt_of_lt ℓ.isLt⟩ * θ ^ 2 * Real.exp (-θ) * pdsWeightCoeff R ℓ /
            d ℓ)) := by rfl

/-- Reparameterization map $\lambda(s) = \frac{s^2 e^{-s} d_\ell}{\theta a_\ell}$. -/
def pdsMixedLamOfS {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (s : ℝ) : ℝ :=
  s ^ 2 * Real.exp (-s) * d ℓ / (θ * pdsWeightCoeff R ℓ)

theorem pdsMixedLamOfS_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (s : ℝ) :
    pdsMixedLamOfS R θ d ℓ s = s ^ 2 * Real.exp (-s) * d ℓ / (θ * pdsWeightCoeff R ℓ) := by rfl

private lemma ratio_pos_of_lt {K : ℕ} {R : ℝ} {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (i ℓ : Fin K) : 0 < d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ) :=
  div_pos (mul_pos (hd.pos ℓ) (pdsWeightCoeff_pos R i))
    (mul_pos (hd.pos i) (pdsWeightCoeff_pos R ℓ))

private lemma ratio_lt_one_of_lt {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i < ℓ) :
    d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ) < 1 := by
  rw [div_lt_one (mul_pos (hd.pos i) (pdsWeightCoeff_pos R ℓ))]
  have hdl : d ℓ < d i := hd.strictAnti hi
  have hal : pdsWeightCoeff R i ≤ pdsWeightCoeff R ℓ := pdsWeightCoeff_le hR hi.le
  calc d ℓ * pdsWeightCoeff R i
      ≤ d ℓ * pdsWeightCoeff R ℓ := mul_le_mul_of_nonneg_left hal (hd.pos ℓ).le
    _ < d i * pdsWeightCoeff R ℓ := mul_lt_mul_of_pos_right hdl (pdsWeightCoeff_pos R ℓ)

theorem pdsMixedT_eq_psiLowerRoot {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i ℓ : Fin K) (s : ℝ) :
    pdsMixedT R d i ℓ s =
      psiLowerRoot (psi s * (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ))) := by
  rw [pdsMixedT_def, pdsMixedBeta_def, psiLowerRoot_def, psi_def]
  congr 2
  ring

theorem pdsMixedLamOfS_eq_psi_mul {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (s : ℝ) :
    pdsMixedLamOfS R θ d ℓ s = psi s * d ℓ / (θ * pdsWeightCoeff R ℓ) := by
  rw [pdsMixedLamOfS_def, psi_def]

theorem pdsC_pdsMixedLamOfS {K : ℕ} {R θ : ℝ} (hθ : θ ≠ 0) {d : Fin K → ℝ} (ℓ : Fin K)
    (hdℓ : d ℓ ≠ 0) (s : ℝ) : pdsC R θ d ℓ (pdsMixedLamOfS R θ d ℓ s) = psi s := by
  have haℓ : pdsWeightCoeff R ℓ ≠ 0 := (pdsWeightCoeff_pos R ℓ).ne'
  rw [pdsC_def, pdsMixedLamOfS_eq_psi_mul, ← pdsWeightCoeff_def]
  field_simp [hθ, hdℓ, haℓ]

theorem pdsMixedT_eq_psiLowerRoot_pdsC {K : ℕ} {R θ : ℝ} (hθ : θ ≠ 0) {d : Fin K → ℝ}
    (i ℓ : Fin K) (s : ℝ) :
    pdsMixedT R d i ℓ s = psiLowerRoot (pdsC R θ d i (pdsMixedLamOfS R θ d ℓ s)) := by
  have haℓ : pdsWeightCoeff R ℓ ≠ 0 := (pdsWeightCoeff_pos R ℓ).ne'
  rw [pdsMixedT_eq_psiLowerRoot, pdsC_def, pdsMixedLamOfS_eq_psi_mul, ← pdsWeightCoeff_def]
  congr 1
  have hθa : psi s * d ℓ / (θ * pdsWeightCoeff R ℓ) * θ = psi s * d ℓ / pdsWeightCoeff R ℓ := by
    field_simp [hθ, haℓ]
  rw [hθa, div_mul_eq_mul_div, div_div, mul_comm (pdsWeightCoeff R ℓ) (d i)]
  ring

theorem pdsSLMax_eq_psiUpperRoot {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    pdsSLMax R θ d ℓ = psiUpperRoot (pdsC R θ d ℓ (pdsLambdaMin θ d)) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  rw [pdsSLMax_def, psiUpperRoot_def, pdsC_def, pdsLambdaMin_of_pos hK, ← pdsWeightCoeff_def]
  congr 2
  have harg : d ⟨0, hK⟩ * θ ^ 2 * Real.exp (-θ) * pdsWeightCoeff R ℓ / d ℓ =
      d ⟨0, hK⟩ * θ * Real.exp (-θ) * θ * pdsWeightCoeff R ℓ / d ℓ := by ring
  rw [harg]
  ring

theorem two_le_pdsSLMax {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) (hθ2 : θ < 2)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d) : 2 ≤ pdsSLMax R θ d ℓ := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have hmin_max : pdsLambdaMin θ d ≤ pdsLambdaMax R θ d ℓ :=
    (le_pdsMaxActiveLayers_iff_of_lt_two hR hθ hθ2 hd ℓ).mp hℓ_le
  have hc := pdsC_mem_Icc hK hR hθ hd le_rfl ⟨le_rfl, hmin_max⟩
  have hc0 : 0 < pdsC R θ d ℓ (pdsLambdaMin θ d) :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1
  rw [pdsSLMax_eq_psiUpperRoot]
  exact two_le_psiUpperRoot hc0 hc.2

theorem psiUpperRoot_psi_of_two_le {s : ℝ} (hs : 2 ≤ s) : psiUpperRoot (psi s) = s := by
  rw [psiUpperRoot_def, psi_def]
  have hs0 : 0 ≤ s := by linarith
  have hsq : s ^ 2 * Real.exp (-s) = (s * Real.exp (-s / 2)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hsq, Real.sqrt_sq (mul_nonneg hs0 (Real.exp_pos _).le),
    show -(s * Real.exp (-s / 2)) / 2 = (-s / 2) * Real.exp (-s / 2) by ring,
    Real.lambertWNeg_mul_exp_self (by linarith)]
  ring

theorem pdsMixedBeta_neg_of_pos {K : ℕ} {R : ℝ} {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (i ℓ : Fin K) {s : ℝ} (hs : 0 < s) : pdsMixedBeta R d i ℓ s < 0 := by
  rw [pdsMixedBeta_def]
  have hpos : 0 < s ^ 2 * Real.exp (-s) *
      (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ)) :=
    mul_pos (mul_pos (sq_pos_of_pos hs) (Real.exp_pos _)) (ratio_pos_of_lt hd i ℓ)
  have hsqrt : 0 < Real.sqrt (s ^ 2 * Real.exp (-s) *
      (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ))) := Real.sqrt_pos.mpr hpos
  linarith

theorem neg_exp_neg_one_lt_pdsMixedBeta {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i < ℓ) {s : ℝ} (hs : 0 ≤ s) :
    -Real.exp (-1) < pdsMixedBeta R d i ℓ s := by
  rw [pdsMixedBeta_def]
  have hψ : s ^ 2 * Real.exp (-s) ≤ 4 * Real.exp (-2) := by
    simpa [psi_def] using psi_le_four_mul_exp_neg_two hs
  have hrat_lt : d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ) < 1 :=
    ratio_lt_one_of_lt hR hd hi
  have hprod_lt : s ^ 2 * Real.exp (-s) *
      (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ)) < 4 * Real.exp (-2) := by
    rcases eq_or_lt_of_le hs with rfl | hs0
    · norm_num; positivity
    · have hψ_pos : 0 < s ^ 2 * Real.exp (-s) := mul_pos (sq_pos_of_pos hs0) (Real.exp_pos _)
      calc s ^ 2 * Real.exp (-s) *
            (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ))
          < s ^ 2 * Real.exp (-s) * 1 := mul_lt_mul_of_pos_left hrat_lt hψ_pos
        _ = s ^ 2 * Real.exp (-s) := mul_one _
        _ ≤ 4 * Real.exp (-2) := hψ
  have h4 : Real.sqrt (4 * Real.exp (-2)) = 2 * Real.exp (-1) := by
    rw [show 4 * Real.exp (-2) = (2 * Real.exp (-1)) ^ 2 by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hlt_sqrt : Real.sqrt (s ^ 2 * Real.exp (-s) *
      (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ))) < 2 * Real.exp (-1) :=
    h4 ▸ Real.sqrt_lt_sqrt (mul_nonneg (mul_nonneg (sq_nonneg s) (Real.exp_pos _).le)
      (ratio_pos_of_lt hd i ℓ).le) hprod_lt
  linarith

theorem pdsMixedT_pos {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    {i ℓ : Fin K} (hi : i < ℓ) {s : ℝ} (hs : 0 < s) : 0 < pdsMixedT R d i ℓ s := by
  have harg_ge : -Real.exp (-1) ≤ pdsMixedBeta R d i ℓ s :=
    (neg_exp_neg_one_lt_pdsMixedBeta hR hd hi hs.le).le
  have harg_neg : pdsMixedBeta R d i ℓ s < 0 := pdsMixedBeta_neg_of_pos hd i ℓ hs
  have hW_neg : Real.lambertW (pdsMixedBeta R d i ℓ s) < 0 := by
    by_contra hnn
    push Not at hnn
    linarith [(Real.lambertW_nonneg_iff harg_ge).mp hnn]
  rw [pdsMixedT_def]
  linarith

theorem pdsMixedT_lt_two {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    {i ℓ : Fin K} (hi : i < ℓ) {s : ℝ} (hs : 0 ≤ s) : pdsMixedT R d i ℓ s < 2 := by
  rw [pdsMixedT_def]
  linarith [Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_pdsMixedBeta hR hd hi hs)]

theorem psi_pdsMixedT {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    {i ℓ : Fin K} (hi : i < ℓ) {s : ℝ} (hs : 0 ≤ s) :
    psi (pdsMixedT R d i ℓ s) =
      psi s * (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ)) := by
  rw [pdsMixedT_eq_psiLowerRoot]
  have hc0 : 0 ≤ psi s * (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ)) :=
    mul_nonneg (psi_nonneg s) (ratio_pos_of_lt hd i ℓ).le
  have hc2 : psi s * (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ)) ≤
      4 * Real.exp (-2) := by
    have h1 := psi_le_four_mul_exp_neg_two hs
    have h2 := (ratio_lt_one_of_lt hR hd hi).le
    calc psi s * (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ))
        ≤ psi s * 1 := mul_le_mul_of_nonneg_left h2 (psi_nonneg s)
      _ = psi s := mul_one _
      _ ≤ 4 * Real.exp (-2) := h1
  exact psi_psiLowerRoot hc0 hc2

theorem psi_pdsMixedT_lt_psi {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    {i ℓ : Fin K} (hi : i < ℓ) {s : ℝ} (hs : 0 < s) :
    psi (pdsMixedT R d i ℓ s) < psi s := by
  rw [psi_pdsMixedT hR hd hi hs.le]
  exact mul_lt_of_lt_one_right (psi_pos hs.ne') (ratio_lt_one_of_lt hR hd hi)

theorem pdsMixedT_psiUpperRoot_eq_psiLowerRoot {K : ℕ} {R θ : ℝ} (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (i ℓ : Fin K) {lam : ℝ}
    (hc0 : 0 < pdsC R θ d ℓ lam) (hc1 : pdsC R θ d ℓ lam ≤ 4 * Real.exp (-2)) :
    pdsMixedT R d i ℓ (psiUpperRoot (pdsC R θ d ℓ lam)) =
      psiLowerRoot (pdsC R θ d i lam) := by
  rw [pdsMixedT_eq_psiLowerRoot, psi_psiUpperRoot hc0 hc1, pdsC_def, pdsC_def,
    ← pdsWeightCoeff_def, ← pdsWeightCoeff_def]
  congr 1
  have hdl : d ℓ ≠ 0 := (hd.pos ℓ).ne'
  have haℓ : pdsWeightCoeff R ℓ ≠ 0 := (pdsWeightCoeff_pos R ℓ).ne'
  field_simp [hdl, haℓ]

theorem pdsMixedF_eq_branchSum_of_two_le {K : ℕ} {R θ : ℝ} (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (ℓ : Fin K) {s : ℝ} (hs : 2 ≤ s) :
    let lam := pdsMixedLamOfS R θ d ℓ s
    pdsMixedF R θ d ℓ s =
      θ * ((∑ i ∈ Finset.univ.filter (· < ℓ),
          pdsWeightCoeff R i / psiLowerRoot (pdsC R θ d i lam)) +
        pdsWeightCoeff R ℓ / psiUpperRoot (pdsC R θ d ℓ lam)) := by
  intro lam
  rw [pdsMixedF_def]
  congr 1
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pdsMixedT_eq_psiLowerRoot_pdsC hθ.ne' i ℓ s]
  · rw [pdsC_pdsMixedLamOfS hθ.ne' ℓ (hd.pos ℓ).ne' s, psiUpperRoot_psi_of_two_le hs]

theorem mem_Icc_pdsLambda_and_eq_iff_mem_Icc_pdsSLMax {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R)
    (hθ : 0 < θ) (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d) (lam s : ℝ) :
    (lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) ∧
      s = psiUpperRoot (pdsC R θ d ℓ lam)) ↔
    (s ∈ Icc 2 (pdsSLMax R θ d ℓ) ∧ lam = pdsMixedLamOfS R θ d ℓ s) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have hmin_max : pdsLambdaMin θ d ≤ pdsLambdaMax R θ d ℓ :=
    (le_pdsMaxActiveLayers_iff_of_lt_two hR hθ hθ2 hd ℓ).mp hℓ_le
  have hcMin := pdsC_mem_Icc hK hR hθ hd le_rfl ⟨le_rfl, hmin_max⟩
  have hcMin0 : 0 < pdsC R θ d ℓ (pdsLambdaMin θ d) :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hcMin.1
  constructor
  · rintro ⟨hlam, rfl⟩
    have hc := pdsC_mem_Icc hK hR hθ hd le_rfl hlam
    have hc0 : 0 < pdsC R θ d ℓ lam :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1
    refine ⟨⟨two_le_psiUpperRoot hc0 hc.2, ?_⟩, ?_⟩
    · rw [pdsSLMax_eq_psiUpperRoot]
      exact strictAntiOn_psiUpperRoot.antitoneOn
        ⟨hcMin0, hcMin.2⟩ ⟨hc0, hc.2⟩ ((pdsC_strictMono_lam hθ hd ℓ).monotone hlam.1)
    · have hpsi := psi_psiUpperRoot hc0 hc.2
      rw [pdsMixedLamOfS_eq_psi_mul, hpsi, pdsC_def, ← pdsWeightCoeff_def]
      field_simp [hθ.ne', (hd.pos ℓ).ne', (pdsWeightCoeff_pos R ℓ).ne']
  · rintro ⟨hs, rfl⟩
    have hpsi_lam : psi s = pdsC R θ d ℓ (pdsMixedLamOfS R θ d ℓ s) :=
      (pdsC_pdsMixedLamOfS hθ.ne' ℓ (hd.pos ℓ).ne' s).symm
    have hs_max : pdsSLMax R θ d ℓ ∈ Ici (2 : ℝ) := two_le_pdsSLMax hR hθ hθ2 hd hℓ_le
    have hlo_psi : pdsC R θ d ℓ (pdsLambdaMin θ d) ≤ psi s := by
      have h1 := strictAntiOn_psi_Ici.antitoneOn hs.1 hs_max hs.2
      rwa [pdsSLMax_eq_psiUpperRoot, psi_psiUpperRoot hcMin0 hcMin.2] at h1
    have hhi_psi : psi s ≤ pdsC R θ d ℓ (pdsLambdaMax R θ d ℓ) := by
      rw [pdsC_pdsLambdaMax hθ hd ℓ, ← psi_two]
      exact strictAntiOn_psi_Ici.antitoneOn le_rfl hs.1 hs.1
    have hmono := pdsC_strictMono_lam (R := R) hθ hd ℓ
    rw [hpsi_lam] at hlo_psi hhi_psi
    refine ⟨⟨hmono.le_iff_le.mp hlo_psi, hmono.le_iff_le.mp hhi_psi⟩, ?_⟩
    rw [← hpsi_lam, psiUpperRoot_psi_of_two_le hs.1]

theorem pdsMixedM_two {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    pdsMixedM R d ℓ 2 = -pdsWeightCoeff R ℓ := by
  rw [pdsMixedM_def]
  have hsum : ∑ i ∈ Finset.univ.filter (· < ℓ),
      pdsWeightCoeff R i * pdsMixedQ R d i ℓ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [pdsMixedQ_def]
    simp
  rw [hsum, zero_sub]

theorem pdsMixedM_two_neg {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    pdsMixedM R d ℓ 2 < 0 := by
  rw [pdsMixedM_two]
  exact neg_lt_zero.mpr (pdsWeightCoeff_pos R ℓ)

end MixedBranchDefs

/-! ### 2. Continuity, derivatives, and monotonicity -/

section MixedBranchCalculus

private lemma continuousOn_sum_finset {ι X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] {t : Set X} (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_pdsMixedBeta {K : ℕ} {R : ℝ} {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (i ℓ : Fin K) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (pdsMixedBeta R d i ℓ) (pdsMixedBeta R d i ℓ s * ((2 - s) / (2 * s))) s := by
  set k : ℝ := d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ)
  have hk : 0 < k := ratio_pos_of_lt hd i ℓ
  have hsqrt_k : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.exp (-y / 2))
      (1 * Real.exp (-s / 2) + s * (-(1 / 2) * Real.exp (-s / 2))) s := by
    refine (hasDerivAt_id s).mul ?_
    exact (((hasDerivAt_id s).neg.div_const 2).exp).congr_deriv (by
      simp only [Pi.neg_apply, id_eq]; ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * Real.sqrt k * (y * Real.exp (-y / 2)))
      (-(1 / 2 : ℝ) * Real.sqrt k *
        (1 * Real.exp (-s / 2) + s * (-(1 / 2) * Real.exp (-s / 2)))) s :=
    h1.const_mul _
  have hev : (fun y : ℝ ↦ -(1 / 2 : ℝ) * Real.sqrt k * (y * Real.exp (-y / 2))) =ᶠ[𝓝 s]
      pdsMixedBeta R d i ℓ := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [pdsMixedBeta_def]
    have hsq : y ^ 2 * Real.exp (-y) * k = (y * Real.exp (-y / 2) * Real.sqrt k) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk.le, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (-y / 2) = -y by push_cast; ring]
    rw [hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg hy0.le (Real.exp_pos _).le) hsqrt_k.le)]
    ring
  refine (h2.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hs_eq : pdsMixedBeta R d i ℓ s =
      -(1 / 2 : ℝ) * Real.sqrt k * (s * Real.exp (-s / 2)) := by
    rw [pdsMixedBeta_def]
    have hsq : s ^ 2 * Real.exp (-s) * k = (s * Real.exp (-s / 2) * Real.sqrt k) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk.le, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (-s / 2) = -s by push_cast; ring]
    rw [hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) hsqrt_k.le)]
    ring
  rw [hs_eq]
  field_simp [hs.ne']
  ring

theorem hasDerivAt_pdsMixedT {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i < ℓ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (pdsMixedT R d i ℓ)
      (pdsMixedT R d i ℓ s * (2 - s) / (s * (2 - pdsMixedT R d i ℓ s))) s := by
  have hβ_gt : -Real.exp (-1) < pdsMixedBeta R d i ℓ s :=
    neg_exp_neg_one_lt_pdsMixedBeta hR hd hi hs.le
  have hβ_ne : pdsMixedBeta R d i ℓ s ≠ 0 := (pdsMixedBeta_neg_of_pos hd i ℓ hs).ne
  have hW := Real.hasDerivAt_lambertW_of_ne_zero hβ_gt hβ_ne
  have hcomp := hW.comp s (hasDerivAt_pdsMixedBeta hd i ℓ hs)
  have hmul := hcomp.const_mul (-2 : ℝ)
  have hfun : (fun x : ℝ ↦ -2 * (Real.lambertW ∘ pdsMixedBeta R d i ℓ) x) =
      pdsMixedT R d i ℓ :=
    funext fun x ↦ (pdsMixedT_def R d i ℓ x).symm
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have hWt : Real.lambertW (pdsMixedBeta R d i ℓ s) = -pdsMixedT R d i ℓ s / 2 := by
    rw [pdsMixedT_def]; ring
  have h1Wt : 1 + -pdsMixedT R d i ℓ s / 2 = (2 - pdsMixedT R d i ℓ s) / 2 := by ring
  have ht2 : 2 - pdsMixedT R d i ℓ s ≠ 0 := by linarith [pdsMixedT_lt_two hR hd hi hs.le]
  rw [hWt, h1Wt]
  field_simp [hβ_ne, hs.ne', ht2]

theorem hasDerivAt_pdsMixedQ {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i < ℓ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (pdsMixedQ R d i ℓ)
      (2 * (s - pdsMixedT R d i ℓ s) *
        (s + pdsMixedT R d i ℓ s - s * pdsMixedT R d i ℓ s) /
        (pdsMixedT R d i ℓ s * (2 - pdsMixedT R d i ℓ s) ^ 3)) s := by
  have ht0 : 0 < pdsMixedT R d i ℓ s := pdsMixedT_pos hR hd hi hs
  have ht2 : pdsMixedT R d i ℓ s < 2 := pdsMixedT_lt_two hR hd hi hs.le
  have hsub2 : HasDerivAt (fun y : ℝ ↦ 2 - y) (-1) s :=
    ((hasDerivAt_const s 2).sub (hasDerivAt_id s)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hnum : HasDerivAt (fun y : ℝ ↦ y * (2 - y)) (1 * (2 - s) + s * (-1)) s :=
    (hasDerivAt_id s).mul hsub2
  have ht_der := hasDerivAt_pdsMixedT hR hd hi hs
  have hden2 : HasDerivAt (fun y : ℝ ↦ pdsMixedT R d i ℓ y - 2)
      (pdsMixedT R d i ℓ s * (2 - s) / (s * (2 - pdsMixedT R d i ℓ s))) s :=
    (ht_der.sub (hasDerivAt_const s 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hden : HasDerivAt (fun y : ℝ ↦ pdsMixedT R d i ℓ y * (pdsMixedT R d i ℓ y - 2))
      ((pdsMixedT R d i ℓ s * (2 - s) / (s * (2 - pdsMixedT R d i ℓ s))) *
        (pdsMixedT R d i ℓ s - 2) +
        pdsMixedT R d i ℓ s *
          (pdsMixedT R d i ℓ s * (2 - s) / (s * (2 - pdsMixedT R d i ℓ s)))) s :=
    ht_der.mul hden2
  have hden_ne : pdsMixedT R d i ℓ s * (pdsMixedT R d i ℓ s - 2) ≠ 0 :=
    mul_ne_zero ht0.ne' (by linarith)
  have hdiv := hnum.div hden hden_ne
  have hfun : ((fun y : ℝ ↦ y * (2 - y)) /
      (fun y : ℝ ↦ pdsMixedT R d i ℓ y * (pdsMixedT R d i ℓ y - 2))) = pdsMixedQ R d i ℓ :=
    funext fun y ↦ (pdsMixedQ_def R d i ℓ y).symm
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  have h2t : 2 - pdsMixedT R d i ℓ s ≠ 0 := by linarith
  have ht2_ne : pdsMixedT R d i ℓ s - 2 ≠ 0 := by linarith
  field_simp [hs.ne', ht0.ne', h2t, ht2_ne, hden_ne]
  ring

theorem hasDerivAt_pdsMixedF {K : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (ℓ : Fin K) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (pdsMixedF R θ d ℓ) ((θ / s ^ 2) * pdsMixedM R d ℓ s) s := by
  have hterm : ∀ i ∈ Finset.univ.filter (· < ℓ),
      HasDerivAt (fun y : ℝ ↦ pdsWeightCoeff R i / pdsMixedT R d i ℓ y)
        (pdsWeightCoeff R i * pdsMixedQ R d i ℓ s / s ^ 2) s := by
    intro i hi
    have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
    have ht0 : 0 < pdsMixedT R d i ℓ s := pdsMixedT_pos hR hd hi_lt hs
    have ht2 : pdsMixedT R d i ℓ s < 2 := pdsMixedT_lt_two hR hd hi_lt hs.le
    have hinv := (hasDerivAt_pdsMixedT hR hd hi_lt hs).inv ht0.ne'
    have hconst := hinv.const_mul (pdsWeightCoeff R i)
    have hfun : (fun y : ℝ ↦ pdsWeightCoeff R i * (pdsMixedT R d i ℓ)⁻¹ y) =
        fun y : ℝ ↦ pdsWeightCoeff R i / pdsMixedT R d i ℓ y :=
      funext fun y ↦ (div_eq_mul_inv _ _).symm
    rw [hfun] at hconst
    refine hconst.congr_deriv ?_
    rw [pdsMixedQ_def]
    have h2t : 2 - pdsMixedT R d i ℓ s ≠ 0 := by linarith
    have ht2_ne : pdsMixedT R d i ℓ s - 2 ≠ 0 := by linarith
    field_simp [hs.ne', ht0.ne', h2t, ht2_ne]
    ring
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ i ∈ Finset.univ.filter (· < ℓ),
        pdsWeightCoeff R i / pdsMixedT R d i ℓ y)
      (∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i * pdsMixedQ R d i ℓ s / s ^ 2) s :=
    HasDerivAt.fun_sum hterm
  have hlast : HasDerivAt (fun y : ℝ ↦ pdsWeightCoeff R ℓ / y) (-pdsWeightCoeff R ℓ / s ^ 2) s :=
    (((hasDerivAt_inv hs.ne').const_mul (pdsWeightCoeff R ℓ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).congr_deriv (by ring)
  have htot : HasDerivAt (pdsMixedF R θ d ℓ)
      (θ * ((∑ i ∈ Finset.univ.filter (· < ℓ),
        pdsWeightCoeff R i * pdsMixedQ R d i ℓ s / s ^ 2) + -pdsWeightCoeff R ℓ / s ^ 2)) s :=
    ((hsum.add hlast).const_mul θ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp [Pi.add_apply]; rw [pdsMixedF_def])
  refine htot.congr_deriv ?_
  rw [pdsMixedM_def, ← Finset.sum_div]
  ring

private lemma psi_div_s_sub_one_gt_psi {s : ℝ} (hs : 2 < s) : psi s < psi (s / (s - 1)) := by
  set u : ℝ := s - 1
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  let f : ℝ → ℝ := fun t ↦ t - t⁻¹ - 2 * Real.log t
  have hf_cont : ContinuousOn f (Ici 1) := by
    refine (continuousOn_id.sub (continuousOn_id.inv₀
      fun t ht ↦ (zero_lt_one.trans_le ht).ne')).sub ?_
    exact continuousOn_const.mul
      (Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans_le ht).ne')
  have hf_mono : StrictMonoOn f (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hf_cont fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hder : HasDerivAt f (1 - -(t ^ 2)⁻¹ - 2 * t⁻¹) t :=
      ((hasDerivAt_id t).sub (hasDerivAt_inv ht0.ne')).sub
        ((Real.hasDerivAt_log ht0.ne').const_mul 2)
    rw [hder.deriv]
    have heq : 1 - -(t ^ 2)⁻¹ - 2 * t⁻¹ = (t - 1) ^ 2 / t ^ 2 := by
      field_simp [ht0.ne']; ring
    rw [heq]
    exact div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos ht0)
  have hf_pos : 0 < f u := by
    have hf1 : f 1 = 0 := by simp [f]
    rw [← hf1]
    exact hf_mono self_mem_Ici hu1.le hu1
  have hexp_pos : 1 < Real.exp (f u) := Real.one_lt_exp_iff.mpr hf_pos
  have hexp_eq : Real.exp (f u) = psi (s / (s - 1)) / psi s := by
    have hs_eq : s = u + 1 := by dsimp [u]; ring
    have hτ : s / (s - 1) = (u + 1) / u := by rw [← hs_eq]
    rw [hτ, psi_def, psi_def, hs_eq]
    have hlog : Real.exp (2 * Real.log u) = u ^ 2 := by
      rw [show 2 * Real.log u = Real.log (u ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (sq_pos_of_pos hu0)]
    have hsub : Real.exp (f u) = Real.exp (u - u⁻¹) / Real.exp (2 * Real.log u) := by
      dsimp [f]; rw [Real.exp_sub]
    rw [hsub, hlog]
    have hexp_div : Real.exp (-((u + 1) / u)) / Real.exp (-(u + 1)) = Real.exp (u - u⁻¹) := by
      rw [← Real.exp_sub]
      congr 1
      field_simp [hu0.ne']
      ring
    calc Real.exp (u - u⁻¹) / u ^ 2
        = (1 / u ^ 2) * (Real.exp (-((u + 1) / u)) / Real.exp (-(u + 1))) := by
          rw [hexp_div]; ring
      _ = ((u + 1) / u) ^ 2 * Real.exp (-((u + 1) / u)) /
            ((u + 1) ^ 2 * Real.exp (-(u + 1))) := by
          have hu1_ne : u + 1 ≠ 0 := by linarith
          field_simp [hu0.ne', hu1_ne, Real.exp_ne_zero]
  rw [hexp_eq, one_lt_div (psi_pos (by linarith))] at hexp_pos
  exact hexp_pos

/-- **Lemma 9** (`main.tex:2044--2046`): for $s > 2$ and $i < \ell$, $Q_{i,\ell}'(s) > 0$. -/
theorem pdsMixedQ_deriv_pos {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i < ℓ) {s : ℝ} (hs : 2 < s) :
    0 < deriv (pdsMixedQ R d i ℓ) s := by
  have hs0 : 0 < s := by linarith
  rw [(hasDerivAt_pdsMixedQ hR hd hi hs0).deriv]
  set t := pdsMixedT R d i ℓ s
  have ht0 : 0 < t := pdsMixedT_pos hR hd hi hs0
  have ht2 : t < 2 := pdsMixedT_lt_two hR hd hi hs0.le
  set τ : ℝ := s / (s - 1)
  have hτ1 : 1 < τ := (one_lt_div (by linarith)).mpr (by linarith)
  have hτ2 : τ < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hψ_lt : psi t < psi τ :=
    (psi_pdsMixedT_lt_psi hR hd hi hs0).trans (psi_div_s_sub_one_gt_psi hs)
  have ht_lt_τ : t < τ := by
    by_contra hle
    push Not at hle
    have := strictMonoOn_psi_Icc.monotoneOn ⟨by linarith, hτ2.le⟩ ⟨ht0.le, ht2.le⟩ hle
    linarith
  have hlin : s + t - s * t > 0 := by
    have h := (lt_div_iff₀ (by linarith : 0 < s - 1)).mp ht_lt_τ
    linarith
  exact div_pos (mul_pos (mul_pos two_pos (by linarith)) hlin)
    (mul_pos ht0 (pow_pos (by linarith) 3))

theorem continuousOn_pdsMixedT_Ici_two {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i < ℓ) :
    ContinuousOn (pdsMixedT R d i ℓ) (Ici (2 : ℝ)) := by
  rw [show pdsMixedT R d i ℓ = fun s ↦ -2 * Real.lambertW (pdsMixedBeta R d i ℓ s) from
    funext (pdsMixedT_def R d i ℓ)]
  refine continuousOn_const.mul (Real.continuousOn_lambertW.comp ?_ ?_)
  · rw [show pdsMixedBeta R d i ℓ = fun s ↦ -(1 / 2 : ℝ) * Real.sqrt
        (s ^ 2 * Real.exp (-s) * (d ℓ * pdsWeightCoeff R i / (d i * pdsWeightCoeff R ℓ))) from
      funext (pdsMixedBeta_def R d i ℓ)]
    fun_prop
  · intro s hs
    exact (neg_exp_neg_one_lt_pdsMixedBeta hR hd hi (by linarith [mem_Ici.mp hs])).le

theorem continuousOn_pdsMixedM_Ici_two {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (pdsMixedM R d ℓ) (Ici (2 : ℝ)) := by
  rw [show pdsMixedM R d ℓ = fun s ↦
      (∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i * pdsMixedQ R d i ℓ s) -
        pdsWeightCoeff R ℓ from funext (pdsMixedM_def R d ℓ)]
  refine (continuousOn_sum_finset _ fun i hi ↦ continuousOn_const.mul ?_).sub continuousOn_const
  have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
  rw [show pdsMixedQ R d i ℓ = fun s ↦
      s * (2 - s) / (pdsMixedT R d i ℓ s * (pdsMixedT R d i ℓ s - 2)) from
    funext (pdsMixedQ_def R d i ℓ)]
  have hT := continuousOn_pdsMixedT_Ici_two hR hd hi_lt
  refine ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div₀
    (hT.mul (hT.sub continuousOn_const)) fun s hs ↦ ?_)
  have hs0 : 0 < s := by linarith [mem_Ici.mp hs]
  have ht0 := pdsMixedT_pos hR hd hi_lt hs0
  have ht2 := pdsMixedT_lt_two hR hd hi_lt hs0.le
  exact mul_ne_zero ht0.ne' (by linarith)

theorem continuousOn_pdsMixedF_Ici_two {K : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (pdsMixedF R θ d ℓ) (Ici (2 : ℝ)) := by
  rw [show pdsMixedF R θ d ℓ = fun s ↦
      θ * ((∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i / pdsMixedT R d i ℓ s) +
        pdsWeightCoeff R ℓ / s) from funext (pdsMixedF_def R θ d ℓ)]
  refine continuousOn_const.mul ((continuousOn_sum_finset _ fun i hi ↦ ?_).add ?_)
  · have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
    refine continuousOn_const.div₀ (continuousOn_pdsMixedT_Ici_two hR hd hi_lt) fun s hs ↦ ?_
    exact (pdsMixedT_pos hR hd hi_lt (by linarith [mem_Ici.mp hs])).ne'
  · exact continuousOn_const.div₀ continuousOn_id fun s hs ↦ by linarith [mem_Ici.mp hs]

theorem continuousOn_pdsMixedM {K : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (pdsMixedM R d ℓ) (Icc (2 : ℝ) (pdsSLMax R θ d ℓ)) :=
  (continuousOn_pdsMixedM_Ici_two hR hd ℓ).mono fun _ hx ↦ hx.1

theorem continuousOn_pdsMixedF {K : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (pdsMixedF R θ d ℓ) (Icc (2 : ℝ) (pdsSLMax R θ d ℓ)) :=
  (continuousOn_pdsMixedF_Ici_two hR θ hd ℓ).mono fun _ hx ↦ hx.1

theorem strictMonoOn_pdsMixedM {K : ℕ} {R : ℝ} (hR : 0 ≤ R) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1) :
    StrictMonoOn (pdsMixedM R d ℓ) (Ici (2 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) (continuousOn_pdsMixedM_Ici_two hR hd ℓ) ?_
  intro s hs
  rw [interior_Ici] at hs
  have hs0 : 0 < s := by linarith [mem_Ioi.mp hs]
  have hsum : HasDerivAt (pdsMixedM R d ℓ)
      (∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i * deriv (pdsMixedQ R d i ℓ) s) s := by
    have hd_terms : ∀ i ∈ Finset.univ.filter (· < ℓ),
        HasDerivAt (fun y : ℝ ↦ pdsWeightCoeff R i * pdsMixedQ R d i ℓ y)
          (pdsWeightCoeff R i * deriv (pdsMixedQ R d i ℓ) s) s := fun i hi ↦ by
      have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
      have hq := hasDerivAt_pdsMixedQ hR hd hi_lt hs0
      have hqd : HasDerivAt (pdsMixedQ R d i ℓ) (deriv (pdsMixedQ R d i ℓ) s) s := by
        rw [hq.deriv]
        exact hq
      exact hqd.const_mul (pdsWeightCoeff R i)
    have ht : HasDerivAt (pdsMixedM R d ℓ)
        (∑ i ∈ Finset.univ.filter (· < ℓ), pdsWeightCoeff R i * deriv (pdsMixedQ R d i ℓ) s) s :=
      (((HasDerivAt.fun_sum hd_terms).sub
        (hasDerivAt_const s (pdsWeightCoeff R ℓ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [pdsMixedM_def])).congr_deriv (by ring)
    exact ht
  rw [hsum.deriv]
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have h0_mem : ⟨0, hK⟩ ∈ Finset.univ.filter (· < ℓ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hℓ⟩
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨⟨0, hK⟩, h0_mem⟩
  exact mul_pos (pdsWeightCoeff_pos R i)
    (pdsMixedQ_deriv_pos hR hd (Finset.mem_filter.mp hi).2 (mem_Ioi.mp hs))

end MixedBranchCalculus

/-! ### 3. Algorithm 1, bisection preconditions, and correctness -/

section MixedBranchAlgorithm

/-- Constructive implementation of Algorithm 1 (`\label{mixed_branch_roots}`,
`ComputeRootsForIndex`, `main.tex:1051--1091`). -/
def pdsComputeRootsForIndex {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Finset ℝ :=
  let sMax := pdsSLMax R θ d ℓ
  let F := pdsMixedF R θ d ℓ
  let M := pdsMixedM R d ℓ
  let toLam := pdsMixedLamOfS R θ d ℓ
  if M sMax ≤ 0 then
    if 1 ≤ F 2 ∧ F sMax ≤ 1 then
      {toLam (bisectionSearch (fun s ↦ F s - 1) 2 sMax)}
    else ∅
  else
    let s0 := bisectionSearch M 2 sMax
    if 1 < F s0 then ∅
    else if 1 ≤ F 2 ∧ F sMax < 1 then
      {toLam (bisectionSearch (fun s ↦ F s - 1) 2 s0)}
    else if F 2 < 1 ∧ 1 ≤ F sMax then
      {toLam (bisectionSearch (fun s ↦ F s - 1) s0 sMax)}
    else if 1 ≤ F 2 ∧ 1 ≤ F sMax then
      {toLam (bisectionSearch (fun s ↦ F s - 1) 2 s0),
       toLam (bisectionSearch (fun s ↦ F s - 1) s0 sMax)}
    else ∅

theorem pdsComputeRootsForIndex_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    pdsComputeRootsForIndex R θ d ℓ =
      let sMax := pdsSLMax R θ d ℓ
      let F := pdsMixedF R θ d ℓ
      let M := pdsMixedM R d ℓ
      let toLam := pdsMixedLamOfS R θ d ℓ
      if M sMax ≤ 0 then
        if 1 ≤ F 2 ∧ F sMax ≤ 1 then
          {toLam (bisectionSearch (fun s ↦ F s - 1) 2 sMax)}
        else ∅
      else
        let s0 := bisectionSearch M 2 sMax
        if 1 < F s0 then ∅
        else if 1 ≤ F 2 ∧ F sMax < 1 then
          {toLam (bisectionSearch (fun s ↦ F s - 1) 2 s0)}
        else if F 2 < 1 ∧ 1 ≤ F sMax then
          {toLam (bisectionSearch (fun s ↦ F s - 1) s0 sMax)}
        else if 1 ≤ F 2 ∧ 1 ≤ F sMax then
          {toLam (bisectionSearch (fun s ↦ F s - 1) 2 s0),
           toLam (bisectionSearch (fun s ↦ F s - 1) s0 sMax)}
        else ∅ := by rfl

theorem card_pdsComputeRootsForIndex_le_two {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    (pdsComputeRootsForIndex R θ d ℓ).card ≤ 2 := by
  rw [pdsComputeRootsForIndex_def]
  dsimp only
  split_ifs <;> first | simp | exact le_trans (Finset.card_insert_le _ _) (by simp)

private lemma strictAntiOn_pdsMixedF_of_M_nonpos {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    {b : ℝ} (hM : pdsMixedM R d ℓ b ≤ 0) :
    StrictAntiOn (fun s ↦ pdsMixedF R θ d ℓ s - 1) (Icc (2 : ℝ) b) := by
  have hsub : Icc (2 : ℝ) b ⊆ Ici (2 : ℝ) := fun _ hx ↦ hx.1
  refine strictAntiOn_of_deriv_neg (convex_Icc 2 b)
    (((continuousOn_pdsMixedF_Ici_two hR θ hd ℓ).mono hsub).sub continuousOn_const) ?_
  intro s hs
  rw [interior_Icc] at hs
  have hs0 : 0 < s := by linarith [hs.1]
  have hF : HasDerivAt (fun y ↦ pdsMixedF R θ d ℓ y - 1)
      ((θ / s ^ 2) * pdsMixedM R d ℓ s) s :=
    (((hasDerivAt_pdsMixedF hR θ hd ℓ hs0).sub (hasDerivAt_const s 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  rw [hF.deriv]
  have hM_lt : pdsMixedM R d ℓ s < pdsMixedM R d ℓ b :=
    strictMonoOn_pdsMixedM hR hd hℓ hs.1.le (hs.1.trans hs.2).le hs.2
  exact mul_neg_of_pos_of_neg (div_pos hθ (sq_pos_of_pos hs0)) (lt_of_lt_of_le hM_lt hM)

private lemma strictMonoOn_pdsMixedF_of_M_nonneg {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    {a b : ℝ} (ha : 2 ≤ a) (hM : 0 ≤ pdsMixedM R d ℓ a) :
    StrictMonoOn (fun s ↦ pdsMixedF R θ d ℓ s - 1) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici (2 : ℝ) := fun _ hx ↦ ha.trans hx.1
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (((continuousOn_pdsMixedF_Ici_two hR θ hd ℓ).mono hsub).sub continuousOn_const) ?_
  intro s hs
  rw [interior_Icc] at hs
  have hs0 : 0 < s := by linarith [ha, hs.1]
  have hF : HasDerivAt (fun y ↦ pdsMixedF R θ d ℓ y - 1)
      ((θ / s ^ 2) * pdsMixedM R d ℓ s) s :=
    (((hasDerivAt_pdsMixedF hR θ hd ℓ hs0).sub (hasDerivAt_const s 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  rw [hF.deriv]
  have hM_gt : pdsMixedM R d ℓ a < pdsMixedM R d ℓ s :=
    strictMonoOn_pdsMixedM hR hd hℓ ha (ha.trans hs.1.le) hs.1
  exact mul_pos (div_pos hθ (sq_pos_of_pos hs0)) (lt_of_le_of_lt hM hM_gt)

/-- Bisection precondition in the first branch ($M_\ell(s_{\ell,\max}) \le 0$). -/
theorem existsUnique_pdsMixedF_eq_one_of_M_nonpos {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d)
    (hM : pdsMixedM R d ℓ (pdsSLMax R θ d ℓ) ≤ 0)
    (hF2 : 1 ≤ pdsMixedF R θ d ℓ 2) (hFmax : pdsMixedF R θ d ℓ (pdsSLMax R θ d ℓ) ≤ 1) :
    ∃! s ∈ Icc (2 : ℝ) (pdsSLMax R θ d ℓ), pdsMixedF R θ d ℓ s - 1 = 0 := by
  have hsMax : 2 ≤ pdsSLMax R θ d ℓ := two_le_pdsSLMax hR hθ hθ2 hd hℓ_le
  exact (bisectionSearch_spec_of_strictAntiOn hsMax
    ((continuousOn_pdsMixedF hR θ hd ℓ).sub continuousOn_const)
    (strictAntiOn_pdsMixedF_of_M_nonpos hR hθ hd hℓ hM)
    (sub_nonneg.mpr hF2) (sub_nonpos.mpr hFmax)).1

/-- Bisection precondition for the unique root $s_0 \in (2, s_{\ell,\max})$ of $M_\ell(s) = 0$
when $M_\ell(s_{\ell,\max}) > 0$. -/
theorem existsUnique_pdsMixedM_eq_zero_of_M_pos {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d)
    (hM : 0 < pdsMixedM R d ℓ (pdsSLMax R θ d ℓ)) :
    ∃! s ∈ Icc (2 : ℝ) (pdsSLMax R θ d ℓ), pdsMixedM R d ℓ s = 0 := by
  have hsMax : 2 ≤ pdsSLMax R θ d ℓ := two_le_pdsSLMax hR hθ hθ2 hd hℓ_le
  exact (bisectionSearch_spec_of_strictMonoOn hsMax (continuousOn_pdsMixedM hR θ hd ℓ)
    ((strictMonoOn_pdsMixedM hR hd hℓ).mono fun _ hx ↦ hx.1)
    (pdsMixedM_two_neg R d ℓ).le hM.le).1

private lemma bisectionSearch_M_Ioo {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) (hθ2 : θ < 2)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d)
    (hM : 0 < pdsMixedM R d ℓ (pdsSLMax R θ d ℓ)) :
    let s0 := bisectionSearch (pdsMixedM R d ℓ) 2 (pdsSLMax R θ d ℓ)
    2 < s0 ∧ s0 < pdsSLMax R θ d ℓ ∧ pdsMixedM R d ℓ s0 = 0 := by
  intro s0
  have hsMax : 2 ≤ pdsSLMax R θ d ℓ := two_le_pdsSLMax hR hθ hθ2 hd hℓ_le
  obtain ⟨_, hs0_mem, hs0_eq, _⟩ := bisectionSearch_spec_of_strictMonoOn hsMax
    (continuousOn_pdsMixedM hR θ hd ℓ)
    ((strictMonoOn_pdsMixedM hR hd hℓ).mono fun _ hx ↦ hx.1)
    (pdsMixedM_two_neg R d ℓ).le hM.le
  have hne2 : s0 ≠ 2 := fun h ↦ by
    have := pdsMixedM_two_neg R d ℓ
    rw [← h, hs0_eq] at this
    exact lt_irrefl 0 this
  have hneMax : s0 ≠ pdsSLMax R θ d ℓ := fun h ↦ by
    rw [← h, hs0_eq] at hM
    exact lt_irrefl 0 hM
  exact ⟨lt_of_le_of_ne hs0_mem.1 hne2.symm, lt_of_le_of_ne hs0_mem.2 hneMax, hs0_eq⟩

/-- Bisection precondition on $[2, s_0]$ in the second branch ($M_\ell(s_{\ell,\max}) > 0$). -/
theorem existsUnique_pdsMixedF_eq_one_left {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d)
    (hM : 0 < pdsMixedM R d ℓ (pdsSLMax R θ d ℓ))
    (hs0 : pdsMixedF R θ d ℓ (bisectionSearch (pdsMixedM R d ℓ) 2 (pdsSLMax R θ d ℓ)) ≤ 1)
    (hF2 : 1 ≤ pdsMixedF R θ d ℓ 2) :
    ∃! s ∈ Icc (2 : ℝ) (bisectionSearch (pdsMixedM R d ℓ) 2 (pdsSLMax R θ d ℓ)),
      pdsMixedF R θ d ℓ s - 1 = 0 := by
  obtain ⟨h2_lt, hs0_lt, hM0⟩ := bisectionSearch_M_Ioo hR hθ hθ2 hd hℓ hℓ_le hM
  have hsub : Icc (2 : ℝ) (bisectionSearch (pdsMixedM R d ℓ) 2 (pdsSLMax R θ d ℓ)) ⊆
      Icc (2 : ℝ) (pdsSLMax R θ d ℓ) := fun _ hx ↦ ⟨hx.1, hx.2.trans hs0_lt.le⟩
  exact (bisectionSearch_spec_of_strictAntiOn h2_lt.le
    (((continuousOn_pdsMixedF hR θ hd ℓ).mono hsub).sub continuousOn_const)
    (strictAntiOn_pdsMixedF_of_M_nonpos hR hθ hd hℓ hM0.le)
    (sub_nonneg.mpr hF2) (sub_nonpos.mpr hs0)).1

/-- Bisection precondition on $[s_0, s_{\ell,\max}]$ in the second branch
($M_\ell(s_{\ell,\max}) > 0$). -/
theorem existsUnique_pdsMixedF_eq_one_right {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d)
    (hM : 0 < pdsMixedM R d ℓ (pdsSLMax R θ d ℓ))
    (hs0 : pdsMixedF R θ d ℓ (bisectionSearch (pdsMixedM R d ℓ) 2 (pdsSLMax R θ d ℓ)) ≤ 1)
    (hFmax : 1 ≤ pdsMixedF R θ d ℓ (pdsSLMax R θ d ℓ)) :
    ∃! s ∈ Icc (bisectionSearch (pdsMixedM R d ℓ) 2 (pdsSLMax R θ d ℓ)) (pdsSLMax R θ d ℓ),
      pdsMixedF R θ d ℓ s - 1 = 0 := by
  obtain ⟨h2_lt, hs0_lt, hM0⟩ := bisectionSearch_M_Ioo hR hθ hθ2 hd hℓ hℓ_le hM
  have hsub : Icc (bisectionSearch (pdsMixedM R d ℓ) 2 (pdsSLMax R θ d ℓ)) (pdsSLMax R θ d ℓ) ⊆
      Icc (2 : ℝ) (pdsSLMax R θ d ℓ) := fun _ hx ↦ ⟨h2_lt.le.trans hx.1, hx.2⟩
  exact (bisectionSearch_spec_of_strictMonoOn hs0_lt.le
    (((continuousOn_pdsMixedF hR θ hd ℓ).mono hsub).sub continuousOn_const)
    (strictMonoOn_pdsMixedF_of_M_nonneg hR hθ hd hℓ h2_lt.le hM0.ge)
    (sub_nonpos.mpr hs0) (sub_nonneg.mpr hFmax)).1

private lemma mem_pdsComputeRootsForIndex_iff_s {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d) (lam : ℝ) :
    lam ∈ pdsComputeRootsForIndex R θ d ℓ ↔
      ∃ s ∈ Icc (2 : ℝ) (pdsSLMax R θ d ℓ),
        pdsMixedF R θ d ℓ s = 1 ∧ lam = pdsMixedLamOfS R θ d ℓ s := by
  classical
  have hsMax : 2 ≤ pdsSLMax R θ d ℓ := two_le_pdsSLMax hR hθ hθ2 hd hℓ_le
  set sMax := pdsSLMax R θ d ℓ
  set F := pdsMixedF R θ d ℓ
  set M := pdsMixedM R d ℓ
  set toLam := pdsMixedLamOfS R θ d ℓ
  rw [pdsComputeRootsForIndex_def]
  change (lam ∈ if M sMax ≤ 0 then
      if 1 ≤ F 2 ∧ F sMax ≤ 1 then {toLam (bisectionSearch (fun s ↦ F s - 1) 2 sMax)}
      else ∅
    else
      let s0 := bisectionSearch M 2 sMax
      if 1 < F s0 then ∅
      else if 1 ≤ F 2 ∧ F sMax < 1 then {toLam (bisectionSearch (fun s ↦ F s - 1) 2 s0)}
      else if F 2 < 1 ∧ 1 ≤ F sMax then {toLam (bisectionSearch (fun s ↦ F s - 1) s0 sMax)}
      else if 1 ≤ F 2 ∧ 1 ≤ F sMax then
        {toLam (bisectionSearch (fun s ↦ F s - 1) 2 s0),
         toLam (bisectionSearch (fun s ↦ F s - 1) s0 sMax)}
      else ∅) ↔ _
  by_cases hM : M sMax ≤ 0
  · simp only [hM, ↓reduceIte]
    have hanti : StrictAntiOn (fun s ↦ F s - 1) (Icc 2 sMax) :=
      strictAntiOn_pdsMixedF_of_M_nonpos hR hθ hd hℓ hM
    by_cases hbr : 1 ≤ F 2 ∧ F sMax ≤ 1
    · simp only [hbr.1, hbr.2, and_self, ↓reduceIte, Finset.mem_singleton]
      have huniq := existsUnique_pdsMixedF_eq_one_of_M_nonpos hR hθ hθ2 hd hℓ hℓ_le hM hbr.1 hbr.2
      obtain ⟨hs_mem, hs_eq, _⟩ := bisectionSearch_spec huniq
      set sRoot := bisectionSearch (fun s ↦ F s - 1) 2 sMax
      constructor
      · intro hlam
        exact ⟨sRoot, hs_mem, sub_eq_zero.mp hs_eq, hlam⟩
      · rintro ⟨s, hs, hFs, rfl⟩
        have hs_eq_root : s = sRoot :=
          (bisectionSearch_eq_of_mem_Icc_eq_zero huniq hs (sub_eq_zero.mpr hFs)).symm
        rw [hs_eq_root]
    · simp only [hbr, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨s, hs, hFs, _⟩
      have hF_le : F s ≤ F 2 := by
        have h := hanti.antitoneOn ⟨le_rfl, hsMax⟩ hs hs.1
        linarith
      have hF_ge : F sMax ≤ F s := by
        have h := hanti.antitoneOn hs ⟨hsMax, le_rfl⟩ hs.2
        linarith
      exact hbr ⟨hFs ▸ hF_le, hFs ▸ hF_ge⟩
  · simp only [hM, ↓reduceIte]
    have hMpos : 0 < M sMax := lt_of_not_ge hM
    obtain ⟨h2_lt, hs0_lt, hM0⟩ := bisectionSearch_M_Ioo hR hθ hθ2 hd hℓ hℓ_le hMpos
    set s0 := bisectionSearch M 2 sMax
    have hanti_L : StrictAntiOn (fun s ↦ F s - 1) (Icc 2 s0) :=
      strictAntiOn_pdsMixedF_of_M_nonpos hR hθ hd hℓ hM0.le
    have hmono_R : StrictMonoOn (fun s ↦ F s - 1) (Icc s0 sMax) :=
      strictMonoOn_pdsMixedF_of_M_nonneg hR hθ hd hℓ h2_lt.le hM0.ge
    have hmin_s0 : ∀ s ∈ Icc 2 sMax, F s0 ≤ F s := fun s hs ↦ by
      rcases le_total s s0 with hs_le | hs_ge
      · have h := hanti_L.antitoneOn ⟨hs.1, hs_le⟩ ⟨h2_lt.le, le_rfl⟩ hs_le
        linarith
      · have h := hmono_R.monotoneOn ⟨le_rfl, hs0_lt.le⟩ ⟨hs_ge, hs.2⟩ hs_ge
        linarith
    by_cases hgt : 1 < F s0
    · simp only [hgt, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨s, hs, hFs, _⟩
      linarith [hmin_s0 s hs]
    · simp only [hgt, ↓reduceIte]
      have hs0_le : F s0 ≤ 1 := not_lt.mp hgt
      by_cases h1 : 1 ≤ F 2 ∧ F sMax < 1
      · simp only [h1.1, h1.2, and_self, ↓reduceIte, Finset.mem_singleton]
        have huniqL := existsUnique_pdsMixedF_eq_one_left hR hθ hθ2 hd hℓ hℓ_le hMpos hs0_le h1.1
        obtain ⟨hs1_mem, hs1_eq, _⟩ := bisectionSearch_spec huniqL
        set s1 := bisectionSearch (fun s ↦ F s - 1) 2 s0
        constructor
        · intro hlam
          exact ⟨s1, ⟨hs1_mem.1, hs1_mem.2.trans hs0_lt.le⟩, sub_eq_zero.mp hs1_eq, hlam⟩
        · rintro ⟨s, hs, hFs, rfl⟩
          have hs_le_s0 : s ≤ s0 := by
            by_contra hnot
            push Not at hnot
            have h := hmono_R.monotoneOn ⟨hnot.le, hs.2⟩ ⟨hs0_lt.le, le_rfl⟩ hs.2
            linarith [h1.2]
          have hs_eq : s = s1 := (bisectionSearch_eq_of_mem_Icc_eq_zero huniqL ⟨hs.1, hs_le_s0⟩
            (sub_eq_zero.mpr hFs)).symm
          rw [hs_eq]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : F 2 < 1 ∧ 1 ≤ F sMax
        · simp only [h2.1, h2.2, and_self, ↓reduceIte, Finset.mem_singleton]
          have huniqR := existsUnique_pdsMixedF_eq_one_right
            hR hθ hθ2 hd hℓ hℓ_le hMpos hs0_le h2.2
          obtain ⟨hs2_mem, hs2_eq, _⟩ := bisectionSearch_spec huniqR
          set s2 := bisectionSearch (fun s ↦ F s - 1) s0 sMax
          constructor
          · intro hlam
            exact ⟨s2, ⟨h2_lt.le.trans hs2_mem.1, hs2_mem.2⟩, sub_eq_zero.mp hs2_eq, hlam⟩
          · rintro ⟨s, hs, hFs, rfl⟩
            have hs0_le_s : s0 ≤ s := by
              by_contra hnot
              push Not at hnot
              have h := hanti_L.antitoneOn ⟨le_rfl, h2_lt.le⟩ ⟨hs.1, hnot.le⟩ hs.1
              linarith [h2.1]
            have hs_eq : s = s2 := (bisectionSearch_eq_of_mem_Icc_eq_zero huniqR ⟨hs0_le_s, hs.2⟩
              (sub_eq_zero.mpr hFs)).symm
            rw [hs_eq]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : 1 ≤ F 2 ∧ 1 ≤ F sMax
          · simp only [h3.1, h3.2, and_self, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            have huniqL := existsUnique_pdsMixedF_eq_one_left
              hR hθ hθ2 hd hℓ hℓ_le hMpos hs0_le h3.1
            have huniqR := existsUnique_pdsMixedF_eq_one_right
              hR hθ hθ2 hd hℓ hℓ_le hMpos hs0_le h3.2
            obtain ⟨hs1_mem, hs1_eq, _⟩ := bisectionSearch_spec huniqL
            obtain ⟨hs2_mem, hs2_eq, _⟩ := bisectionSearch_spec huniqR
            set s1 := bisectionSearch (fun s ↦ F s - 1) 2 s0
            set s2 := bisectionSearch (fun s ↦ F s - 1) s0 sMax
            constructor
            · rintro (hlam | hlam)
              · exact ⟨s1, ⟨hs1_mem.1, hs1_mem.2.trans hs0_lt.le⟩, sub_eq_zero.mp hs1_eq, hlam⟩
              · exact ⟨s2, ⟨h2_lt.le.trans hs2_mem.1, hs2_mem.2⟩, sub_eq_zero.mp hs2_eq, hlam⟩
            · rintro ⟨s, hs, hFs, rfl⟩
              rcases le_total s s0 with hs_le | hs_ge
              · left
                have hs_eq : s = s1 := (bisectionSearch_eq_of_mem_Icc_eq_zero huniqL ⟨hs.1, hs_le⟩
                  (sub_eq_zero.mpr hFs)).symm
                rw [hs_eq]
              · right
                have hs_eq : s = s2 := (bisectionSearch_eq_of_mem_Icc_eq_zero huniqR ⟨hs_ge, hs.2⟩
                  (sub_eq_zero.mpr hFs)).symm
                rw [hs_eq]
          · simp only [h3, ↓reduceIte, Finset.notMem_empty, false_iff]
            have hF2_lt : F 2 < 1 := by
              by_contra hge
              push Not at hge
              rcases lt_or_ge (F sMax) 1 with hlt | hgeMax
              · exact h1 ⟨hge, hlt⟩
              · exact h3 ⟨hge, hgeMax⟩
            have hFmax_lt : F sMax < 1 := by
              by_contra hge
              push Not at hge
              exact h2 ⟨hF2_lt, hge⟩
            rintro ⟨s, hs, hFs, _⟩
            rcases le_total s s0 with hs_le | hs_ge
            · have h := hanti_L.antitoneOn ⟨le_rfl, h2_lt.le⟩ ⟨hs.1, hs_le⟩ hs.1
              linarith
            · have h := hmono_R.monotoneOn ⟨hs_ge, hs.2⟩ ⟨hs0_lt.le, le_rfl⟩ hs.2
              linarith

/-- Exact correctness of Algorithm 1 (`\label{mixed_branch_roots}`, `ComputeRootsForIndex`,
`main.tex:1051--1091`): `pdsComputeRootsForIndex R θ d ℓ` returns precisely the multiplier roots
$\lambda \in [\lambda_{\min}, \lambda_{\max}(\ell)]$ of the mixed-branch constraint
$H_\ell^+(\lambda) = 1$. -/
theorem mem_pdsComputeRootsForIndex_iff {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d) (lam : ℝ) :
    lam ∈ pdsComputeRootsForIndex R θ d ℓ ↔
      lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) ∧
        θ * ((∑ i ∈ Finset.univ.filter (· < ℓ),
            pdsWeightCoeff R i / psiLowerRoot (pdsC R θ d i lam)) +
          pdsWeightCoeff R ℓ / psiUpperRoot (pdsC R θ d ℓ lam)) = 1 := by
  rw [mem_pdsComputeRootsForIndex_iff_s hR.le hθ hθ2 hd hℓ hℓ_le lam]
  constructor
  · rintro ⟨s, hs, hFs, rfl⟩
    have heq :=
      (mem_Icc_pdsLambda_and_eq_iff_mem_Icc_pdsSLMax hR.le hθ hθ2 hd hℓ_le _ s).mpr ⟨hs, rfl⟩
    refine ⟨heq.1, ?_⟩
    have hF := pdsMixedF_eq_branchSum_of_two_le (R := R) hθ hd ℓ hs.1
    dsimp only at hF
    rw [← hF, hFs]
  · rintro ⟨hlam, hsum⟩
    set s := psiUpperRoot (pdsC R θ d ℓ lam)
    have heq :=
      (mem_Icc_pdsLambda_and_eq_iff_mem_Icc_pdsSLMax hR.le hθ hθ2 hd hℓ_le lam s).mp ⟨hlam, rfl⟩
    refine ⟨s, heq.1, ?_, heq.2⟩
    have hF := pdsMixedF_eq_branchSum_of_two_le (R := R) hθ hd ℓ heq.1.1
    dsimp only at hF
    rw [← heq.2] at hF
    exact hF.trans hsum

end MixedBranchAlgorithm

end Papers.arxiv_2602_24225

end
