module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22670.ConvergenceRate
public import Papers.arxiv_2602_22670.Chebyshev
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# RPP-CA Communication Complexity and Intended-Domain Nonconvex Witnesses

Chebyshev-accelerated RPP iteration (`RppCaIter`, `RppCaAlg1`), exact equivalence with RPP over
the normalized Chebyshev consensus matrix, repaired `O(M̄ √κ_P / ε)` communication complexity
(`repaired_proposition1`, `repaired_proposition1_bounded_noise`), and explicit non-vacuity
witnesses on nonconvex multi-agent instances (`theorem1_intended_domain_witness`,
`proposition1_intended_domain_witness`) for *Robust Distributed Nonconvex Optimization Enabling
Communication Acceleration and Privacy Protection* (`arXiv:2602.22670v1`), formalized under standard
Lean axioms.

## Main declarations

* **RPP-CA algorithm & equivalence**: `RppCaIter`, `RppCaAlg1`, `rppCaIter_iff_rppIter`,
  `rppCaAlg1_iff_rppAlg1`.
* **Repaired Proposition 1**: `repairedCaD2Min`, `repairedCaC`, `repairedCommConst`,
  `repairedCaD2Min_pos`, `repairedCaC_pos`, `repairedCommConst_pos`,
  `wNorm_le_chebPaperBound_mul_wNorm_chebNormMatrix`, `repaired_proposition1`,
  `repaired_proposition1_bounded_noise`.
* **Intended-domain nonconvex witnesses**: `exists_rppAlg1_zeroNoise`, `exists_rppCaAlg1_zeroNoise`,
  `theorem1_intended_domain_witness`, `proposition1_intended_domain_witness`.

## Source correspondence

Corresponds to `root.tex`, Section 3.3 and Section 4:
* RPP-CA execution, Lemma 5 integration, and Proposition 1 communication complexity: `RppCaIter`,
  `RppCaAlg1`, `rppCaAlg1_iff_rppAlg1`, `repaired_proposition1`,
  `repaired_proposition1_bounded_noise`.
* Non-vacuity on genuine smooth nonconvex multi-agent optimization instances:
  `theorem1_intended_domain_witness`, `proposition1_intended_domain_witness`.

## Formalization Notes

* Proposition 1 holds under the Lemma 5 precondition `1 < κ_P`, using the normalized Chebyshev
  consensus matrix `chebNormMatrix` with effective parameters
  `(β_CA * λ_1(P_τ), ρ_CA * λ_1(P_τ))`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### 1. RPP-CA Algorithm and Repaired Proposition 1 -/

section RepairedProposition1

/-- Chebyshev-accelerated RPP iteration (RPP-CA) using `caccOutput`. -/
structure RppCaIter {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin N) (Fin N) ℝ) (τ : ℕ) (cCheb α β ρ η : ℝ)
    (x dvar dhat e r : ℕ → AgentVec N d) : Prop where
  primal : ∀ k,
    let yk := x k + dvar k + e k
    let z := stackedGrad g (x k) + ρ • caccOutput P cCheb τ yk + r k
    x (k + 1) = x k - α • z + β • caccOutput P cCheb τ z
  dualHat : ∀ k, dhat (k + 1) = dhat k + x (k + 1)
  dual : ∀ k, dvar (k + 1) = dhat (k + 1) + η • (dhat (k + 1) - dhat k)

/-- Zero-initialized RPP-CA algorithm with privacy noise. -/
structure RppCaAlg1 {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin N) (Fin N) ℝ) (τ : ℕ) (cCheb α β ρ η σe σr : ℝ)
    (x dvar dhat e r : ℕ → AgentVec N d) : Prop where
  iter : RppCaIter g P τ cCheb α β ρ η x dvar dhat e r
  noise : PrivacyNoiseCond σe σr x e r
  x_zero : x 0 = 0
  d_zero : dvar 0 = 0
  dhat_zero : dhat 0 = 0
  e_zero : e 0 = 0
  r_zero : r 0 = 0

/-- Equivalence between `RppCaIter` and `RppIter` over `chebNormMatrix hP τ cCheb`. -/
theorem rppCaIter_iff_rppIter {N d : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (τ : ℕ) (cCheb : ℝ)
    (hlam : 0 < Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ cCheb))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β ρ η : ℝ) (x dvar dhat e r : ℕ → AgentVec N d) :
    RppCaIter g P τ cCheb α β ρ η x dvar dhat e r ↔
      RppIter g (chebNormMatrix hP τ cCheb)
        (matG α (β * Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ cCheb))
          (chebNormMatrix hP τ cCheb))
        (ρ * Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ cCheb))
        η x dvar dhat e r :=
  ⟨fun h ↦ ⟨fun k ↦ (rppCaStep_iff_rppStep hP τ cCheb hlam g α β ρ
      (x k) (dvar k) (e k) (r k) (x (k + 1))).mp (h.primal k), h.dualHat, h.dual⟩,
   fun h ↦ ⟨fun k ↦ (rppCaStep_iff_rppStep hP τ cCheb hlam g α β ρ
      (x k) (dvar k) (e k) (r k) (x (k + 1))).mpr (h.primal k), h.dualHat, h.dual⟩⟩

/-- Equivalence between `RppCaAlg1` and `RppAlg1` over `chebNormMatrix hP τ cCheb`. -/
theorem rppCaAlg1_iff_rppAlg1 {N d : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (τ : ℕ) (cCheb : ℝ)
    (hlam : 0 < Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ cCheb))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β ρ η σe σr : ℝ) (x dvar dhat e r : ℕ → AgentVec N d) :
    RppCaAlg1 g P τ cCheb α β ρ η σe σr x dvar dhat e r ↔
      RppAlg1 g (chebNormMatrix hP τ cCheb)
        (matG α (β * Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ cCheb))
          (chebNormMatrix hP τ cCheb))
        (ρ * Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ cCheb))
        η σe σr x dvar dhat e r :=
  ⟨fun h ↦ ⟨(rppCaIter_iff_rppIter hP τ cCheb hlam g α β ρ η x dvar dhat e r).mp h.iter,
      h.noise, h.x_zero, h.d_zero, h.dhat_zero, h.e_zero, h.r_zero⟩,
   fun h ↦ ⟨(rppCaIter_iff_rppIter hP τ cCheb hlam g α β ρ η x dvar dhat e r).mpr h.iter,
      h.noise, h.x_zero, h.d_zero, h.dhat_zero, h.e_zero, h.r_zero⟩⟩

/-- Universal minimum `d_2` lower bound for Chebyshev-normalized matrices. -/
noncomputable def repairedCaD2Min : ℝ := (15 * chebPaperBound)⁻¹

/-- Universal `c` parameter for Chebyshev-normalized RPP-CA convergence bounds. -/
noncomputable def repairedCaC : ℝ := 20 / (3 * repairedCaD2Min ^ 2)

/-- Universal communication-complexity prefactor independent of problem, graph, noise, and `ε`. -/
noncomputable def repairedCommConst : ℝ :=
  9 * ((repairedCaC / 12 + 1) / 2) *
      ((2 * (1 + 2 * repairedCaC)) / (repairedCaC * repairedCaD2Min / 8) +
        Real.sqrt (5 * repairedCaC / (240 * (repairedCaC * repairedCaD2Min / 8)))) +
    27

private lemma chebPaperBound_pos : 0 < chebPaperBound := by
  rw [chebPaperBound_def]
  have hexp : Real.exp (-(1 / 2)) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
  exact sq_pos_of_pos (div_pos (by positivity) (sub_pos.mpr hexp))

theorem repairedCaD2Min_pos : 0 < repairedCaD2Min := by
  have := chebPaperBound_pos; rw [repairedCaD2Min]; positivity

theorem repairedCaC_pos : 0 < repairedCaC := by
  have := repairedCaD2Min_pos; rw [repairedCaC]; positivity

theorem repairedCommConst_pos : 0 < repairedCommConst := by
  have := repairedCaD2Min_pos; have := repairedCaC_pos; rw [repairedCommConst]; positivity

/-- Consensus quadratic form comparison `‖u‖_P^2 ≤ chebPaperBound * ‖u‖_L^2` for `λ_1(P) = 1`. -/
theorem wNorm_le_chebPaperBound_mul_wNorm_chebNormMatrix {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    (hκ : 1 < chebEigRatio hP.isHermitian hN) (u : AgentVec N d) :
    wNorm P u ≤ chebPaperBound * wNorm (chebNormMatrix hP.isHermitian
      (chebDeg (chebEigRatio hP.isHermitian hN))
      (chebParamC (chebEigRatio hP.isHermitian hN))) u := by
  set τ := chebDeg (chebEigRatio hP.isHermitian hN)
  set cCheb := chebParamC (chebEigRatio hP.isHermitian hN)
  set L := chebNormMatrix hP.isHermitian τ cCheb
  obtain ⟨_, _, hLcons, hLmax, hratio⟩ := repaired_lemma5_max_norm hN hP hκ hPmax
  let uPerp : AgentVec N d := u - replicateVec ((N : ℝ)⁻¹ • ∑ i : Fin N, u i)
  have huPerp_mem : uPerp ∈ consensusOrth N d := by
    rw [mem_consensusOrth_iff]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [uPerp, PiLp.sub_apply, replicateVec_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ hNne, one_smul, sub_self]
  have hw_eq : ∀ {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsConsensusMatrix A),
      wNorm A u = wNorm A uPerp := fun {A} hA ↦ by
    have hrep := (hA.kronIdMap_eq_zero_iff _).mpr
      (replicateVec_mem_consensusSubspace ((N : ℝ)⁻¹ • ∑ i : Fin N, u i))
    have h0 : ⟪replicateVec ((N : ℝ)⁻¹ • ∑ i : Fin N, u i), Matrix.kronIdMap A u⟫_ℝ = 0 := by
      rw [inner_kronIdMap_comm hA.isHermitian, hrep, inner_zero_left]
    simp only [wNorm_def, uPerp, map_sub, hrep, sub_zero, inner_sub_left, h0]
  have hP_up : wNorm P uPerp ≤ ‖uPerp‖ ^ 2 := by
    have h1 := wNorm_le_largestEigenvalue_mul_norm_sq hP.isHermitian uPerp
    rwa [hPmax, one_mul] at h1
  have hL_lam := Matrix.secondSmallestEigenvalue_pos hLcons.posSemidef hLcons.mulVec_one
    (fun v hv i j ↦ (hLcons.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have hL_ratio : chebPaperBound⁻¹ ≤
      Matrix.secondSmallestEigenvalue hLcons.isHermitian (by simpa using hN) := by
    rw [chebEigRatio_def, hLmax, one_div] at hratio; exact inv_le_of_inv_le₀ hL_lam hratio
  have hL_low : chebPaperBound⁻¹ * ‖uPerp‖ ^ 2 ≤ wNorm L uPerp :=
    (mul_le_mul_of_nonneg_right hL_ratio (sq_nonneg _)).trans
      (secondSmallestEigenvalue_mul_norm_sq_le_wNorm_of_mem_consensusOrth hLcons hN huPerp_mem)
  have hmul := mul_le_mul_of_nonneg_left hL_low chebPaperBound_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ chebPaperBound_pos.ne', one_mul] at hmul
  rw [hw_eq hP, hw_eq hLcons]; exact hP_up.trans hmul

private lemma repairedCa_C2_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : IsConsensusMatrix L) (hLmax : Matrix.largestEigenvalue hL.isHermitian = 1)
    {Mbar η σe σr : ℝ} (hMbar : 0 < Mbar) (hσr : 0 ≤ σr) (hη : |η| < 1 / 2)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) *
      Matrix.secondSmallestEigenvalue hL.isHermitian (by simpa using hN) /
      (216 * (2 + max η 0)))
    (hc_ge : 20 / (3 * coeffD2 hL.isHermitian hN η ^ 2) ≤ repairedCaC)
    (hd2_ge : repairedCaD2Min ≤ coeffD2 hL.isHermitian hN η) :
    let d2L := coeffD2 hL.isHermitian hN η
    let ρEff := repairedRhoMin Mbar d2L η σe σr repairedCaC
    let α := (repairedTheta d2L repairedCaC * ρEff)⁻¹
    repairedC2 α η repairedCaC ≤ repairedCommConst * (Mbar + σr + 1) := by
  intro d2L ρEff α
  have hcC := repairedCaC_pos; have hdMin := repairedCaD2Min_pos
  have hc960 := (repaired_c_ge hN hL hLmax hc_ge).1
  have hd2_le := coeffD2_le_one_div_twelve hL.isHermitian hLmax hN η
  have hθ_gt := repairedTheta_gt_forty hN hL hLmax hc_ge
  have hθ_le : repairedTheta d2L repairedCaC ≤ (repairedCaC / 12 + 1) / 2 := by
    rw [repairedTheta_def]; nlinarith
  have hmar_ge : repairedCaC * repairedCaD2Min / 8 ≤ repairedMargin d2L η σe repairedCaC :=
    (by nlinarith : repairedCaC * repairedCaD2Min / 8 ≤ repairedCaC * d2L / 8).trans
      (repairedMargin_ge hN hL hLmax hη hσe hc_ge)
  set marMin := repairedCaC * repairedCaD2Min / 8
  have hmarMin_pos : 0 < marMin := by positivity
  have hmar_pos : 0 < repairedMargin d2L η σe repairedCaC := hmarMin_pos.trans_le hmar_ge
  have hρ_le_fac : ρEff ≤ ((2 * (1 + 2 * repairedCaC)) / marMin +
      Real.sqrt (5 * repairedCaC / (240 * marMin))) * (Mbar + σr) := by
    have hnum1 : (1 + 2 * repairedCaC) * (Mbar + 2 * σr) ≤
        2 * (1 + 2 * repairedCaC) * (Mbar + σr) := by nlinarith
    have hterm1 : ((1 + 2 * repairedCaC) * (Mbar + 2 * σr)) / repairedMargin d2L η σe repairedCaC ≤
        ((2 * (1 + 2 * repairedCaC)) / marMin) * (Mbar + σr) :=
      (div_le_div₀ (by positivity) hnum1 hmarMin_pos hmar_ge).trans_eq (by ring)
    have hden : 240 * marMin ≤
        6 * repairedTheta d2L repairedCaC * repairedMargin d2L η σe repairedCaC :=
      (by nlinarith : 240 * marMin ≤ 6 * repairedTheta d2L repairedCaC * marMin).trans
        (mul_le_mul_of_nonneg_left hmar_ge (by linarith))
    have hnum2 : 5 * repairedCaC * (Mbar ^ 2 + σr ^ 2) ≤ 5 * repairedCaC * (Mbar + σr) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have harg : (5 * repairedCaC * (Mbar ^ 2 + σr ^ 2) /
          (6 * repairedTheta d2L repairedCaC)) / repairedMargin d2L η σe repairedCaC ≤
        (5 * repairedCaC / (240 * marMin)) * (Mbar + σr) ^ 2 := by
      rw [div_div]
      exact (div_le_div₀ (by positivity) hnum2 (by positivity) hden).trans_eq (by ring)
    have hterm2 := (Real.sqrt_le_sqrt harg).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)])
    dsimp only [ρEff]; rw [repairedRhoMin_def]; linarith
  have hρEff_pos := repairedRhoMin_pos hN hL hLmax hMbar hσr hη hσe hc_ge
  have h9α : 9 / α ≤ 9 * ((repairedCaC / 12 + 1) / 2) *
      ((2 * (1 + 2 * repairedCaC)) / marMin + Real.sqrt (5 * repairedCaC / (240 * marMin))) *
      (Mbar + σr) := by
    have hα_inv : 9 / α = 9 * repairedTheta d2L repairedCaC * ρEff := by
      dsimp only [α]; rw [div_inv_eq_mul]; ring
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hθ_le (by norm_num : (0 : ℝ) ≤ 9)) hρEff_pos.le
    have h2 := mul_le_mul_of_nonneg_left hρ_le_fac
      (by positivity : 0 ≤ 9 * ((repairedCaC / 12 + 1) / 2))
    linarith
  have htail_le : 8 + (36 + 72 / repairedCaC) / (2 + max η 0) ≤ 27 := by
    have h2m : 2 ≤ 2 + max η 0 := by linarith [le_max_right η 0]
    have h72 : 72 / repairedCaC ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hdiv := div_le_div₀ (by norm_num) (by linarith : 36 + 72 / repairedCaC ≤ 37)
      (by norm_num) h2m
    linarith
  have hK_nn : 0 ≤ 9 * ((repairedCaC / 12 + 1) / 2) *
      ((2 * (1 + 2 * repairedCaC)) / marMin + Real.sqrt (5 * repairedCaC / (240 * marMin))) := by
    positivity
  rw [repairedC2_def, repairedCommConst]; dsimp only [marMin] at h9α hK_nn
  nlinarith [show Mbar + σr ≤ Mbar + σr + 1 by linarith, show 1 ≤ Mbar + σr + 1 by linarith]

/-- Universal communication-complexity guarantee for Chebyshev-accelerated RPP-CA. -/
def RppCaCommComplexityBound {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (η σe σr Ccomm : ℝ) : Prop :=
  let κP := chebEigRatio hP hN
  let τ := chebDeg κP
  let cCheb := chebParamC κP
  let L := chebNormMatrix hP τ cCheb
  let lamQ := Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ cCheb)
  ∃ α > 0, ∃ βCA > 0, ∃ ρCA > 0,
    ∀ {x dvar dhat e r : ℕ → AgentVec N d},
      RppCaAlg1 g P τ cCheb α βCA ρCA η σe σr x dvar dhat e r →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ T : ℕ, 1 ≤ T ∧
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T,
          ((N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 + (ρCA * lamQ) * wNorm L (x k)) ≤ ε ∧
        2 * (τ : ℝ) * (T : ℝ) ≤ 4 * Real.sqrt κP * (Ccomm / ε + 1)

theorem rppCaCommComplexityBound_def {N d : ℕ} [NeZero N] (hN : 2 ≤ N)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (η σe σr Ccomm : ℝ) :
    RppCaCommComplexityBound hN g hP η σe σr Ccomm =
      (let κP := chebEigRatio hP hN
       let τ := chebDeg κP
       let cCheb := chebParamC κP
       let L := chebNormMatrix hP τ cCheb
       let lamQ := Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ cCheb)
       ∃ α > 0, ∃ βCA > 0, ∃ ρCA > 0,
         ∀ {x dvar dhat e r : ℕ → AgentVec N d},
           RppCaAlg1 g P τ cCheb α βCA ρCA η σe σr x dvar dhat e r →
           ∀ {ε : ℝ}, 0 < ε →
           ∃ T : ℕ, 1 ≤ T ∧
             (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T,
               ((N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 +
                 (ρCA * lamQ) * wNorm L (x k)) ≤ ε ∧
             2 * (τ : ℝ) * (T : ℝ) ≤ 4 * Real.sqrt κP * (Ccomm / ε + 1)) := rfl

/-- **Repaired Proposition 1**: Chebyshev-accelerated RPP-CA achieves an `ε`-stationary residual
within `O(√κ_P * ((f(0) - f^*) + ‖∇f̃(0)‖^2 / M̄) * (M̄ + σ_r + 1) / ε)` communication rounds
with universal constant `repairedCommConst`. -/
theorem repaired_proposition1 {N d : ℕ} [NeZero N] (hN : 2 ≤ N) {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsLocalSmooth M f g] [IsLowerBoundedObj f]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    (hκ : 1 < chebEigRatio hP.isHermitian hN)
    {η σe σr : ℝ} (hη : |η| < 1 / 2) (hσr0 : 0 ≤ σr)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) * chebPaperBound⁻¹ / (216 * (2 + max η 0))) :
    RppCaCommComplexityBound hN g hP.isHermitian η σe σr
      (repairedCommConst *
        (stackedObj f 0 - optVal f +
          5 / (2 * maxSmoothConst M) * ‖stackedGrad g 0‖ ^ 2) *
        (maxSmoothConst M + σr + 1)) := by
  rw [rppCaCommComplexityBound_def]
  intro κP τ cCheb L lamQ
  have hMbar := maxSmoothConst_pos (@IsLocalSmooth.pos N d M f g _)
  obtain ⟨_, hlamQ_pos, hLcons, hLmax, hratio⟩ := repaired_lemma5_max_norm hN hP hκ hPmax
  have hL_lam := Matrix.secondSmallestEigenvalue_pos hLcons.posSemidef hLcons.mulVec_one
    (fun v hv i j ↦ (hLcons.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have hBinv_le : chebPaperBound⁻¹ ≤
      Matrix.secondSmallestEigenvalue hLcons.isHermitian (by simpa using hN) := by
    have hrat' := hratio; rw [chebEigRatio_def, hLmax, one_div] at hrat'
    exact inv_le_of_inv_le₀ hL_lam hrat'
  have hσe_L : σe ^ 2 ≤ (1 - 2 * |η|) *
      Matrix.secondSmallestEigenvalue hLcons.isHermitian (by simpa using hN) /
      (216 * (2 + max η 0)) :=
    hσe.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBinv_le (by linarith)) (by positivity))
  have hd2_ge : repairedCaD2Min ≤ coeffD2 hLcons.isHermitian hN η := by
    have h2m_le : 2 + max η 0 ≤ 5 / 2 :=
      by linarith [max_le_iff.mpr ⟨(abs_lt.mp hη).2.le, (by norm_num : (0 : ℝ) ≤ 1 / 2)⟩]
    rw [repairedCaD2Min, coeffD2_def,
      show (15 * chebPaperBound)⁻¹ = chebPaperBound⁻¹ / (6 * (5 / 2)) by ring]
    exact div_le_div₀ hL_lam.le hBinv_le (by positivity)
      (mul_le_mul_of_nonneg_left h2m_le (by norm_num))
  have hc_ge : 20 / (3 * coeffD2 hLcons.isHermitian hN η ^ 2) ≤ repairedCaC := by
    have := repairedCaD2Min_pos; rw [repairedCaC]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ repairedCaD2Min_pos.le hd2_ge 2) (by norm_num))
  let d2L := coeffD2 hLcons.isHermitian hN η
  let ρEff := repairedRhoMin (maxSmoothConst M) d2L η σe σr repairedCaC
  let α := (repairedTheta d2L repairedCaC * ρEff)⁻¹
  let βEff := α / 2; let βCA := βEff / lamQ; let ρCA := ρEff / lamQ
  obtain ⟨hρEff_pos, hα_pos, hβEff_pos, _⟩ :=
    repaired_step_params_pos hN hLcons hLmax hMbar hσr0 hη hσe_L hc_ge le_rfl rfl rfl
  refine ⟨α, hα_pos, βCA, div_pos hβEff_pos hlamQ_pos, ρCA, div_pos hρEff_pos hlamQ_pos,
    fun {x dvar dhat e r} hCaAlg {ε} hε ↦ ?_⟩
  have hβ_eq : βCA * Matrix.largestEigenvalue
      (isHermitian_chebPrecondMatrix hP.isHermitian τ cCheb) = βEff :=
    div_mul_cancel₀ βEff hlamQ_pos.ne'
  have hρ_eq : ρCA * Matrix.largestEigenvalue
      (isHermitian_chebPrecondMatrix hP.isHermitian τ cCheb) = ρEff :=
    div_mul_cancel₀ ρEff hlamQ_pos.ne'
  have hAlg : RppAlg1 g L (matG α βEff L) ρEff η σe σr x dvar dhat e r := by
    have h1 := (rppCaAlg1_iff_rppAlg1 hP.isHermitian τ cCheb hlamQ_pos g α βCA ρCA η σe σr
      x dvar dhat e r).mp hCaAlg
    change RppAlg1 g L (matG α (βCA * Matrix.largestEigenvalue
        (isHermitian_chebPrecondMatrix hP.isHermitian τ cCheb)) L)
      (ρCA * Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian τ cCheb))
      η σe σr x dvar dhat e r at h1
    rwa [hβ_eq, hρ_eq] at h1
  have hC2_le := repairedCa_C2_le hN hLcons hLmax hMbar hσr0 hη hσe_L hc_ge hd2_ge
  have hB_pos := repaired_posDef_matB hN hLcons hLmax hMbar hσr0 hη hσe_L hc_ge le_rfl rfl rfl
  have hG_pos := repaired_posDef_matG hN hLcons hLmax hMbar hσr0 hη hσe_L hc_ge le_rfl rfl rfl
  have hκ_L := repaired_condKappa_le hN hLcons hLmax hMbar hσr0 hη hσe_L hc_ge le_rfl rfl rfl hB_pos
  have hBr_L := repaired_brange_posSemidef hN hLcons hLmax hMbar hσr0 hη hσe_L hc_ge le_rfl rfl rfl
  have hC1_nn := repairedC1_nonneg (f := f) hN hLcons hLmax.le hG_pos hB_pos hρEff_pos hη
    repairedCaC_pos hκ_L hBr_L hAlg
  have hC1_le := repairedC1_le_init (f := f) hLcons hG_pos hB_pos hρEff_pos hη repairedCaC_pos
    hBr_L hAlg
  set initBnd := stackedObj f 0 - optVal f + 5 / (2 * maxSmoothConst M) * ‖stackedGrad g 0‖ ^ 2
  have hinit_nn : 0 ≤ initBnd := hC1_nn.trans hC1_le
  set Bbound := repairedCommConst * initBnd * (maxSmoothConst M + σr + 1) / ε
  have hBbound_nn : 0 ≤ Bbound := div_nonneg
    (mul_nonneg (mul_nonneg repairedCommConst_pos.le hinit_nn) (by linarith)) hε.le
  set T := Nat.floor Bbound + 1
  have hT_ge : 1 ≤ T := Nat.le_add_left 1 _
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_lt_T : Bbound < (T : ℝ) := by dsimp only [T]; push_cast; exact Nat.lt_floor_add_one Bbound
  have hT_le_B1 : (T : ℝ) ≤ Bbound + 1 := by
    dsimp only [T]; push_cast; linarith [Nat.floor_le hBbound_nn]
  have hthm1 := repaired_theorem1 (f := f) hN hLcons hLmax hη hσe_L hc_ge le_rfl rfl rfl hAlg hT_ge
  have hrate : (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T,
      ((N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 + (ρCA * lamQ) * wNorm L (x k)) ≤ ε := by
    have hC2_nn : 0 ≤ repairedC2 α η repairedCaC := by
      rw [repairedC2_def]; have : 0 < 2 + max η 0 := by linarith [le_max_right η 0]
      have := repairedCaC_pos; positivity
    have h1 := div_le_div_of_nonneg_right (mul_le_mul hC1_le hC2_le hC2_nn hinit_nn) hT_pos.le
    have h2 : initBnd * (repairedCommConst * (maxSmoothConst M + σr + 1)) / (T : ℝ) ≤ ε := by
      rw [div_le_iff₀ hT_pos]
      have hmul := mul_lt_mul_of_pos_right hB_lt_T hε
      have hBε : Bbound * ε = initBnd * (repairedCommConst * (maxSmoothConst M + σr + 1)) := by
        dsimp only [Bbound]; field_simp [hε.ne']
      linarith
    change (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T,
        ((N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 + (ρCA * lamQ) * wNorm L (x k)) ≤ ε
    rw [hρ_eq]; exact hthm1.trans (h1.trans h2)
  have hdeg_le : (τ : ℝ) ≤ 2 * Real.sqrt κP := by
    have hsqrt_gt1 : 1 < Real.sqrt κP := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt κP)
    change (chebDeg κP : ℝ) ≤ 2 * Real.sqrt κP; rw [chebDeg_def]; linarith
  have hcomm : 2 * (τ : ℝ) * (T : ℝ) ≤ 4 * Real.sqrt κP * (Bbound + 1) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_le zero_le_two) hT_pos.le
    have h2 := mul_le_mul_of_nonneg_left hT_le_B1 (by positivity : 0 ≤ 4 * Real.sqrt κP)
    linarith
  exact ⟨T, hT_ge, hrate, hcomm⟩

private lemma bounded_noise_comm_bound {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    [IsLowerBoundedObj f] {Mbar σr R κP ε τ T : ℝ}
    (hMbar : 0 < Mbar) (hσr_bdd : σr ≤ R * Mbar) (hMbar1 : 1 ≤ Mbar)
    (hε : 0 < ε) (hε_le : ε ≤ Mbar)
    (hcomm : 2 * τ * T ≤
      4 * Real.sqrt κP *
        (repairedCommConst *
          (stackedObj f 0 - optVal f + 5 / (2 * Mbar) * ‖stackedGrad g 0‖ ^ 2) *
          (Mbar + σr + 1) / ε + 1)) :
    2 * τ * T ≤
      4 * (repairedCommConst * (R + 2) *
        (stackedObj f 0 - optVal f + 5 / (2 * Mbar) * ‖stackedGrad g 0‖ ^ 2) + 1) *
        (Mbar * Real.sqrt κP / ε) := by
  set I0 := stackedObj f 0 - optVal f + 5 / (2 * Mbar) * ‖stackedGrad g 0‖ ^ 2
  have hI0_nn : 0 ≤ I0 := by
    have hopt := optVal_le f (0 : EuclideanSpace ℝ (Fin d))
    have hst := stackedObj_replicateVec f (0 : EuclideanSpace ℝ (Fin d))
    rw [show (replicateVec (0 : EuclideanSpace ℝ (Fin d)) : AgentVec N d) = 0 by
      ext i j; rfl] at hst
    have h5_nn : 0 ≤ 5 / (2 * Mbar) * ‖stackedGrad g 0‖ ^ 2 := by positivity
    linarith
  have hMsr : Mbar + σr + 1 ≤ (R + 2) * Mbar := by linarith
  have h1_le : 1 ≤ Mbar / ε := (one_le_div hε).mpr hε_le
  have h1 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hMsr (mul_nonneg repairedCommConst_pos.le hI0_nn)) hε.le
  have h2 : repairedCommConst * I0 * ((R + 2) * Mbar) / ε =
      (repairedCommConst * (R + 2) * I0) * (Mbar / ε) := by ring
  have hterm : repairedCommConst * I0 * (Mbar + σr + 1) / ε + 1 ≤
      (repairedCommConst * (R + 2) * I0 + 1) * (Mbar / ε) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ 4 * Real.sqrt κP)
  linarith [show 4 * Real.sqrt κP * ((repairedCommConst * (R + 2) * I0 + 1) * (Mbar / ε)) =
    4 * (repairedCommConst * (R + 2) * I0 + 1) * (Mbar * Real.sqrt κP / ε) by ring]

/-- Explicit `O(M̄ √κ_P / ε)` communication-complexity corollary under bounded gradient-noise ratio
`σ_r ≤ R * M̄`, `1 ≤ M̄`, and tolerance `0 < ε ≤ M̄`. -/
theorem repaired_proposition1_bounded_noise {N d : ℕ} [NeZero N] (hN : 2 ≤ N) {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsLocalSmooth M f g] [IsLowerBoundedObj f]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
    (hPmax : Matrix.largestEigenvalue hP.isHermitian = 1)
    (hκ : 1 < chebEigRatio hP.isHermitian hN)
    {η σe σr R : ℝ} (hη : |η| < 1 / 2) (hσr0 : 0 ≤ σr)
    (hσe : σe ^ 2 ≤ (1 - 2 * |η|) * chebPaperBound⁻¹ / (216 * (2 + max η 0)))
    (hσr_bdd : σr ≤ R * maxSmoothConst M) (hMbar1 : 1 ≤ maxSmoothConst M) :
    let κP := chebEigRatio hP.isHermitian hN
    let τ := chebDeg κP
    let cCheb := chebParamC κP
    let L := chebNormMatrix hP.isHermitian τ cCheb
    let lamQ := Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian τ cCheb)
    ∃ α > 0, ∃ βCA > 0, ∃ ρCA > 0,
      ∀ {x dvar dhat e r : ℕ → AgentVec N d},
        RppCaAlg1 g P τ cCheb α βCA ρCA η σe σr x dvar dhat e r →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ maxSmoothConst M →
        ∃ T : ℕ, 1 ≤ T ∧
          (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T,
            ((N : ℝ)⁻¹ * ‖∑ i : Fin N, g i (x k i)‖ ^ 2 + (ρCA * lamQ) * wNorm L (x k)) ≤ ε ∧
          2 * (τ : ℝ) * (T : ℝ) ≤
            4 * (repairedCommConst * (R + 2) *
              (stackedObj f 0 - optVal f +
                5 / (2 * maxSmoothConst M) * ‖stackedGrad g 0‖ ^ 2) + 1) *
              (maxSmoothConst M * Real.sqrt κP / ε) := by
  have hprop := repaired_proposition1 (M := M) (f := f) (g := g) hN hP hPmax hκ hη hσr0 hσe
  rw [rppCaCommComplexityBound_def] at hprop
  obtain ⟨α, hα, βCA, hβ, ρCA, hρ, hmain⟩ := hprop
  refine ⟨α, hα, βCA, hβ, ρCA, hρ, fun {x dvar dhat e r} hAlg {ε} hε hε_le ↦ ?_⟩
  obtain ⟨T, hT, hrate, hcomm⟩ := hmain hAlg hε
  have hMbar := maxSmoothConst_pos (@IsLocalSmooth.pos N d M f g _)
  exact ⟨T, hT, hrate, bounded_noise_comm_bound f g hMbar hσr_bdd hMbar1 hε hε_le hcomm⟩

end RepairedProposition1

/-! ### 2. Canonical Trajectory Construction and Intended-Domain Nonconvex Witnesses -/

section IntendedDomainWitnesses

private lemma privacyNoiseCond_zero {N d : ℕ} {σe σr : ℝ} (hσe : 0 ≤ σe) (hσr : 0 ≤ σr)
    (x : ℕ → AgentVec N d) : PrivacyNoiseCond σe σr x (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨hσe, hσr,
    fun _ _ _ ↦ by dsimp only; rw [PiLp.zero_apply, norm_zero, zero_pow (by norm_num)]; positivity,
    fun _ _ _ ↦ by
      dsimp only; rw [PiLp.zero_apply, sub_self, norm_zero, zero_pow (by norm_num)]; positivity,
    fun _ _ _ ↦ by dsimp only; rw [PiLp.zero_apply, norm_zero, zero_pow (by norm_num)]; positivity,
    fun _ _ _ ↦ by
      dsimp only; rw [PiLp.zero_apply, sub_self, norm_zero, zero_pow (by norm_num)]; positivity⟩

/-- Canonical zero-noise RPP trajectory starting from zero initialization for arbitrary
`(g, P, Gmat, ρ, η, σ_e, σ_r)` with `0 ≤ σ_e, σ_r`. -/
theorem exists_rppAlg1_zeroNoise {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Gmat : Matrix (Fin N) (Fin N) ℝ) {ρ η σe σr : ℝ} (hσe : 0 ≤ σe) (hσr : 0 ≤ σr) :
    ∃ x dvar dhat e r : ℕ → AgentVec N d,
      RppAlg1 g P Gmat ρ η σe σr x dvar dhat e r := by
  let step : ℕ → AgentVec N d × AgentVec N d × AgentVec N d := Nat.rec (0, 0, 0) fun _ st ↦
    let xNext := st.1 - Matrix.kronIdMap Gmat
      (stackedGrad g st.1 + ρ • Matrix.kronIdMap P (st.1 + st.2.1))
    let dhNext := st.2.2 + xNext
    (xNext, dhNext + η • (dhNext - st.2.2), dhNext)
  let x : ℕ → AgentVec N d := fun k ↦ (step k).1
  refine ⟨x, fun k ↦ (step k).2.1, fun k ↦ (step k).2.2, fun _ ↦ 0, fun _ ↦ 0,
    ⟨⟨fun k ↦ by change (step (k + 1)).1 = _; simp [step, x], fun _ ↦ rfl, fun _ ↦ rfl⟩,
      privacyNoiseCond_zero hσe hσr x, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Canonical zero-noise RPP-CA trajectory starting from zero initialization for arbitrary
`(g, P, τ, c_Cheb, α, β, ρ, η, σ_e, σ_r)` with `0 ≤ σ_e, σ_r`. -/
theorem exists_rppCaAlg1_zeroNoise {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin N) (Fin N) ℝ) (τ : ℕ) (cCheb α β ρ η σe σr : ℝ)
    (hσe : 0 ≤ σe) (hσr : 0 ≤ σr) :
    ∃ x dvar dhat e r : ℕ → AgentVec N d,
      RppCaAlg1 g P τ cCheb α β ρ η σe σr x dvar dhat e r := by
  let step : ℕ → AgentVec N d × AgentVec N d × AgentVec N d := Nat.rec (0, 0, 0) fun _ st ↦
    let z := stackedGrad g st.1 + ρ • caccOutput P cCheb τ (st.1 + st.2.1)
    let xNext := st.1 - α • z + β • caccOutput P cCheb τ z
    let dhNext := st.2.2 + xNext
    (xNext, dhNext + η • (dhNext - st.2.2), dhNext)
  let x : ℕ → AgentVec N d := fun k ↦ (step k).1
  refine ⟨x, fun k ↦ (step k).2.1, fun k ↦ (step k).2.2, fun _ ↦ 0, fun _ ↦ 0,
    ⟨⟨fun k ↦ by change (step (k + 1)).1 = _; simp [step, x], fun _ ↦ rfl, fun _ ↦ rfl⟩,
      privacyNoiseCond_zero hσe hσr x, rfl, rfl, rfl, rfl, rfl⟩⟩

private lemma isConsensusMatrix_smul_pos {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : IsConsensusMatrix Q) {a : ℝ} (ha : 0 < a) : IsConsensusMatrix (a • Q) where
  posSemidef := hQ.posSemidef.smul ha.le
  mulVec_eq_zero_iff x := by
    rw [Matrix.smul_mulVec, smul_eq_zero, or_iff_right ha.ne', hQ.mulVec_eq_zero_iff]

private lemma norm_euclidean_single_one {d : ℕ} [NeZero d] :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  change ‖(PiLp.single 2 (0 : Fin d) (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1
  rw [PiLp.norm_single, norm_one]

private lemma largestEigenvalue_eq_one_of_quad {N : ℕ} [NeZero N]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian)
    (hup : ∀ u : Fin N → ℝ, u ⬝ᵥ u = 1 → u ⬝ᵥ (P *ᵥ u) ≤ 1)
    (v : Fin N → ℝ) (hv0 : 0 < v ⬝ᵥ v) (hvP : v ⬝ᵥ v ≤ v ⬝ᵥ (P *ᵥ v)) :
    Matrix.largestEigenvalue hP = 1 := by
  rw [largestEigenvalue_eq_maxEigenvalue]
  have h1 : hP.maxEigenvalue ≤ 1 := by
    obtain ⟨i0, hi0⟩ := hP.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u : Fin N → ℝ := ⇑(hP.eigenvectorBasis i0)
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h : ‖hP.eigenvectorBasis i0‖ ^ 2 = 1 := by
        rw [hP.eigenvectorBasis.orthonormal.1 i0, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h; simpa [u, dotProduct, sq] using h
    have hu_eig : u ⬝ᵥ (P *ᵥ u) = hP.maxEigenvalue := by
      rw [hP.mulVec_eigenvectorBasis i0, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, hi0]
    exact hu_eig ▸ hup u hu_norm
  have h2 : 1 ≤ hP.maxEigenvalue := by nlinarith [hP.dotProduct_le_maxEigenvalue_mul v]
  exact le_antisymm h1 h2

private lemma hasFDerivAt_half_norm_sq_sub {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z - v‖ ^ 2)
      (innerSL ℝ (x - v)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ‖x + h - v‖ ^ 2 - (1 / 2 : ℝ) * ‖x - v‖ ^ 2 - innerSL ℝ (x - v) h) =
      fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h; rw [show x + h - v = (x - v) + h by abel, norm_add_sq_real, innerSL_apply_apply]; ring
  rw [heq]; refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
    (mul_pos (by norm_num : (0 : ℝ) < 2) hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hle : ‖(1 / 2 : ℝ) * ‖h‖ ^ 2‖ ≤ (1 / 2 : ℝ) * ‖h‖ * ‖h‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring_nf; rfl
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))

private lemma hasLipschitzGrad_quad_sub {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 1
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x - v‖ ^ 2) (fun x ↦ x - v) :=
  ⟨by norm_num, fun x ↦ hasFDerivAt_half_norm_sq_sub v x,
    fun x y ↦ by rw [show (x - v) - (y - v) = x - y by abel, one_mul]⟩

private lemma hasLipschitzGrad_quad_cos {d : ℕ} [NeZero d] :
    TauCeti.HasLipschitzGrad 7
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 6 * Real.cos (x 0))
      (fun x ↦ x - (6 * Real.sin (x 0)) • EuclideanSpace.single 0 (1 : ℝ)) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (innerSL ℝ x) x := by simpa only [sub_zero] using hasFDerivAt_half_norm_sq_sub 0 x
    let L0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) 0
    have hcos : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ 6 * Real.cos (z 0))
        ((6 : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (x 0))).comp L0)) x :=
      ((Real.hasDerivAt_cos (x 0)).hasFDerivAt.comp x L0.hasFDerivAt).const_mul 6
    refine (hq.add hcos).congr_fderiv ?_; ext h
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul, L0,
      PiLp.proj_apply, inner_sub_left, inner_smul_left, conj_trivial,
      EuclideanSpace.inner_single_left]; ring
  · have hsub : (x - (6 * Real.sin (x 0)) • EuclideanSpace.single 0 (1 : ℝ)) -
        (y - (6 * Real.sin (y 0)) • EuclideanSpace.single 0 (1 : ℝ)) =
        (x - y) - (6 * (Real.sin (x 0) - Real.sin (y 0))) •
          EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by rw [mul_sub, sub_smul]; abel
    have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := Real.abs_sin_sub_sin_le _ _
    have hcomp : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    rw [hsub]
    calc _ ≤ ‖x - y‖ + ‖(6 * (Real.sin (x 0) - Real.sin (y 0))) •
            EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ := norm_sub_le _ _
      _ = ‖x - y‖ + 6 * |Real.sin (x 0) - Real.sin (y 0)| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
            norm_euclidean_single_one, mul_one]
      _ ≤ 7 * ‖x - y‖ := by linarith

private lemma not_convexOn_quad_cos_add {d : ℕ} [NeZero d] (c0 : ℝ) (hc0 : c0 ≤ 3 / 2)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ w : EuclideanSpace ℝ (Fin d), φ (-w) + φ w = 2 * φ 0 + 2 * c0 * ‖w‖ ^ 2 - ‖w‖ ^ 2) :
    ¬ ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + 6 * Real.cos (x 0) + φ x) := by
  intro hconv
  let w : EuclideanSpace ℝ (Fin d) := (Real.pi / 2) • EuclideanSpace.single 0 (1 : ℝ)
  have hineq := hconv.2 (Set.mem_univ (-w)) (Set.mem_univ w)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hw_mid : (1 / 2 : ℝ) • (-w) + (1 / 2 : ℝ) • w = 0 := by module
  have hw0 : w 0 = Real.pi / 2 := by simp [w]
  have hmw0 : (-w) 0 = -(Real.pi / 2) := by simp [w]
  have hw_norm : ‖w‖ = Real.pi / 2 := by
    rw [norm_smul, norm_euclidean_single_one, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  have hpi : (Real.pi / 2) ^ 2 < 4 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [hw_mid] at hineq
  simp only [smul_eq_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, PiLp.zero_apply, Real.cos_zero, mul_one, zero_add, norm_neg, hw_norm, hw0, hmw0,
    Real.cos_neg, Real.cos_pi_div_two] at hineq
  have hφw := hφ w; rw [hw_norm] at hφw
  have hc_prod : c0 * (Real.pi / 2) ^ 2 < 6 := by
    nlinarith [show 0 < (Real.pi / 2) ^ 2 by positivity]
  linarith

private lemma chebPaperBound_le_sixteen : chebPaperBound ≤ 16 := by
  rw [chebPaperBound_def]; have he_lo := Real.exp_one_gt_d9; have he_hi := Real.exp_one_lt_d9
  set a := Real.exp (1 / 2); have ha_pos : 0 < a := Real.exp_pos (1 / 2)
  have ha_sq : a * a = Real.exp 1 := by dsimp only [a]; rw [← Real.exp_add]; norm_num
  have ha_lo : 1.6 < a := by nlinarith
  have ha_hi : a < 1.7 := by nlinarith
  have ha_inv : Real.exp (-(1 / 2)) = a⁻¹ := Real.exp_neg (1 / 2)
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
  have ha_inv_lt : a⁻¹ < 0.625 := by rw [inv_lt_iff_one_lt_mul₀ ha_pos]; linarith
  have hdiv : (a + a⁻¹) / (a - a⁻¹) ≤ 4 := by
    have := div_le_div₀ (by norm_num) (by linarith : a + a⁻¹ ≤ 2.4) (by norm_num)
      (by linarith : 0.9 ≤ a - a⁻¹)
    linarith
  have hnn : 0 ≤ (a + a⁻¹) / (a - a⁻¹) := div_nonneg (by linarith) (by linarith)
  rw [ha_inv]; nlinarith [sq_le_sq' (by linarith : -4 ≤ (a + a⁻¹) / (a - a⁻¹)) hdiv]

private lemma path3_lap_props [dRel : DecidableRel (SimpleGraph.pathGraph 3).Adj] :
    let G := SimpleGraph.pathGraph 3
    let P : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • G.lapMatrix ℝ
    ∃ hP : IsConsensusMatrix P,
      IsNeighborSparse G P ∧ Matrix.largestEigenvalue hP.isHermitian = 1 ∧
      chebEigRatio hP.isHermitian (by decide) = 3 := by
  intro G P
  have hP : IsConsensusMatrix P := isConsensusMatrix_smul_pos
    (isConsensusMatrix_lapMatrix G (SimpleGraph.connected_pathGraph_add_one 2))
    (a := 1 / 3) (by norm_num)
  have hsp : IsNeighborSparse G P := fun i j hij hnot ↦ by
    simp [P, Matrix.smul_apply, isNeighborSparse_lapMatrix G i j hij hnot]
  have hdeg : ∀ i : Fin 3, (G.degree i : ℝ) = ![1, 2, 1] i := fun i ↦ by
    rw [G.degree_eq_sum_if_adj (R := ℝ), Fin.sum_univ_three]
    fin_cases i <;> simp [G, SimpleGraph.pathGraph_adj]; norm_num
  have hP_eq : P = ![![1 / 3, -1 / 3, 0], ![-1 / 3, 2 / 3, -1 / 3], ![0, -1 / 3, 1 / 3]] := by
    ext i j
    simp only [P, SimpleGraph.lapMatrix, Matrix.smul_apply, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [G, hdeg 0, hdeg 1, hdeg 2, SimpleGraph.pathGraph_adj]
    all_goals norm_num
  have hP_quad : ∀ v : Fin 3 → ℝ,
      v ⬝ᵥ (P *ᵥ v) = ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2) / 3 := fun v ↦ by
    rw [hP_eq]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  have hP_trace : P.trace = 4 / 3 := by
    rw [hP_eq]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; norm_num
  have hPmax : Matrix.largestEigenvalue hP.isHermitian = 1 :=
    largestEigenvalue_eq_one_of_quad hP.isHermitian
      (fun u hu ↦ by
        have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three, sq] using hu
        linarith [hP_quad u, (by positivity : 0 ≤ (2 * u 0 + u 1) ^ 2 + (u 1 + 2 * u 2) ^ 2)])
      ![1, -2, 1] (by simp [dotProduct, Fin.sum_univ_three]; norm_num)
      (by rw [hP_quad]; simp [dotProduct, Fin.sum_univ_three]; norm_num)
  have hlam3_zero : hP.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
    have hge := hP.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hP.posSemidef
    have hle : hP.isHermitian.minEigenvalue ≤ 0 := by
      let r : Fin 3 → ℝ := Matrix.consensusUnitVec (Fin 3)
      have hr : r ⬝ᵥ r = 1 := Matrix.consensusUnitVec_dotProduct_self
      have hPr : P *ᵥ r = 0 := by
        simpa [r, Matrix.consensusUnitVec_def, Matrix.mulVec_smul] using
          congrArg ((Real.sqrt (Fintype.card (Fin 3)))⁻¹ • ·) hP.mulVec_one
      have h1 := hP.isHermitian.minEigenvalue_mul_dotProduct_le r
      rwa [hr, hPr, dotProduct_zero, mul_one] at h1
    rw [← hP.isHermitian.minEigenvalue_eq_eigenvalues₀_last]; exact le_antisymm hle hge
  have hlam2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) = 1 / 3 := by
    have htr' : P.trace = ∑ i : Fin 3, hP.isHermitian.eigenvalues i := by
      simpa using hP.isHermitian.trace_eq_sum_eigenvalues
    have hsum_e : ∑ i : Fin 3, hP.isHermitian.eigenvalues i =
        ∑ j : Fin (Fintype.card (Fin 3)), hP.isHermitian.eigenvalues₀ j :=
      Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
        hP.isHermitian.eigenvalues₀
    have htr : P.trace =
        hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
          hP.isHermitian.eigenvalues₀ ⟨1, by decide⟩ +
          hP.isHermitian.eigenvalues₀ ⟨2, by decide⟩ := by
      rw [htr', hsum_e, ← Equiv.sum_comp (finCongr (Fintype.card_fin 3).symm), Fin.sum_univ_three]
      rfl
    have h0 : hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := hPmax
    have h2 : hP.isHermitian.eigenvalues₀ ⟨2, by decide⟩ = 0 := hlam3_zero
    have h1 : Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) =
        hP.isHermitian.eigenvalues₀ ⟨1, by decide⟩ := rfl
    linarith
  exact ⟨hP, hsp, hPmax, by rw [chebEigRatio_def, hPmax, hlam2]; norm_num⟩

/-- **Intended-domain nonconvex multi-agent witness for Theorem 1 (`N = 2, d = 2`)**:
over `K_2` with `P = (1/2) L_{K_2}`, `f_0(x) = (1/2)‖x‖^2 + 6 cos(x_0)`,
`f_1(x) = (1/2)‖x - v_1‖^2`, `η = 1/4`, `σ_r = 1/2`, and `σ_e = 1/40`, both `f_0` and
`globalObj f` are genuinely nonconvex, smooth, and lower bounded, and there exist feasible repaired
parameters `(α, β, ρ, c)` and an RPP trajectory satisfying `repaired_theorem1` for every `T ≥ 1`.
-/
theorem theorem1_intended_domain_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • G.lapMatrix ℝ
    let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 2]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 6 * Real.cos (x 0),
        fun x ↦ (1 / 2 : ℝ) * ‖x - v1‖ ^ 2]
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![fun x ↦ x - (6 * Real.sin (x 0)) • EuclideanSpace.single 0 (1 : ℝ),
        fun x ↦ x - v1]
    let M : Fin 2 → ℝ := ![7, 1]
    let η : ℝ := 1 / 4
    let σr : ℝ := 1 / 2
    let σe : ℝ := 1 / 40
    ∃ hP : IsConsensusMatrix P,
      IsNeighborSparse G P ∧ Matrix.largestEigenvalue hP.isHermitian = 1 ∧
      IsLocalSmooth M f g ∧ IsLowerBoundedObj f ∧
      ¬ ConvexOn ℝ Set.univ (f 0) ∧ ¬ ConvexOn ℝ Set.univ (globalObj f) ∧
      ∃ c α β ρ : ℝ, 0 < c ∧ 0 < α ∧ 0 < β ∧ 0 < ρ ∧
        ∃ x dvar dhat e r : ℕ → AgentVec 2 2,
          RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r ∧
          (∀ k, ∃ y z : AgentVec 2 2,
            (∀ i, y i = x k i + dvar k i + e k i) ∧
            (∀ i, z i = g i (x k i) +
              ρ • ∑ j ∈ insert i (G.neighborFinset i), P i j • y j + r k i) ∧
            (∀ i, x (k + 1) i = x k i - α • z i +
              β • ∑ j ∈ insert i (G.neighborFinset i), P i j • z j)) ∧
          (∀ T : ℕ, 1 ≤ T →
            (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T,
                ((2 : ℝ)⁻¹ * ‖∑ i : Fin 2, g i (x k i)‖ ^ 2 + ρ * wNorm P (x k)) ≤
              repairedC1 f g (maxSmoothConst M) (x 1) * repairedC2 α η c / (T : ℝ)) := by
  intro G P v1 f g M η σr σe
  have hP := isConsensusMatrix_smul_pos (isConsensusMatrix_lapMatrix G SimpleGraph.connected_top)
    (a := 1 / 2) (by norm_num)
  have hsp : IsNeighborSparse G P := fun i j hij hnot ↦ by
    simp [P, Matrix.smul_apply, isNeighborSparse_lapMatrix G i j hij hnot]
  have hP_eq : P = Matrix.consensusProjMatrix (Fin 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.consensusProjMatrix_apply] <;> norm_num
  have hP_quad : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (P *ᵥ v) = (v 0 - v 1) ^ 2 / 2 := fun v ↦ by
    rw [hP_eq]; simp [dotProduct, Matrix.consensusProjMatrix_mulVec_apply, Fin.sum_univ_two]; ring
  have hPmax : Matrix.largestEigenvalue hP.isHermitian = 1 :=
    largestEigenvalue_eq_one_of_quad hP.isHermitian
      (fun u hu ↦ by
        have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hu
        linarith [hP_quad u, sq_nonneg (u 0 + u 1)])
      ![1, -1] (by simp [dotProduct, Fin.sum_univ_two])
      (by rw [hP_quad]; simp [dotProduct, Fin.sum_univ_two]; norm_num)
  have hSmooth : IsLocalSmooth M f g :=
    ⟨fun i ↦ by fin_cases i <;> dsimp only [M] <;> norm_num, fun i ↦ by
      fin_cases i
      · exact hasLipschitzGrad_quad_cos
      · exact hasLipschitzGrad_quad_sub v1⟩
  have hLow : IsLowerBoundedObj f := ⟨⟨-6, by
    rintro y ⟨x, rfl⟩
    have hsum : globalObj f x = f 0 x + f 1 x := by simp [globalObj_def, Fin.sum_univ_two]
    have h0 : -6 ≤ f 0 x := by
      simp only [f, Matrix.cons_val_zero]
      linarith [Real.neg_one_le_cos (x 0), (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2)]
    have h1 : 0 ≤ f 1 x := by change 0 ≤ (1 / 2 : ℝ) * ‖x - v1‖ ^ 2; positivity
    linarith⟩⟩
  have hnot_f0 : ¬ ConvexOn ℝ Set.univ (f 0) := by
    rw [show f 0 = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 6 * Real.cos (x 0) + 0 by ext x; simp [f]]
    exact not_convexOn_quad_cos_add (1 / 2) (by norm_num) _ (fun w ↦ by simp)
  have hnot_glob : ¬ ConvexOn ℝ Set.univ (globalObj f) := by
    rw [show globalObj f = fun x ↦
        (1 / 2 : ℝ) * ‖x‖ ^ 2 + 6 * Real.cos (x 0) + (1 / 2 : ℝ) * ‖x - v1‖ ^ 2 by
      ext x; simp [globalObj_def, Fin.sum_univ_two, f]]
    exact not_convexOn_quad_cos_add 1 (by norm_num) (fun x ↦ (1 / 2 : ℝ) * ‖x - v1‖ ^ 2) fun w ↦ by
      have h1 := norm_sub_sq_real w v1; have h3 := norm_add_sq_real w v1
      have h2 : ‖-w - v1‖ ^ 2 = ‖w + v1‖ ^ 2 := by rw [show -w - v1 = -(w + v1) by abel, norm_neg]
      simp only [zero_sub, norm_neg]; linarith
  have hη : |η| < 1 / 2 := by dsimp only [η]; norm_num
  have hlam2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) = 1 := hPmax
  have hσe : σe ^ 2 ≤ (1 - 2 * |η|) *
      Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) / (216 * (2 + max η 0)) := by
    rw [hlam2]; dsimp only [σe, η]; norm_num
  have hMbar := maxSmoothConst_pos (@IsLocalSmooth.pos 2 2 M f g hSmooth)
  obtain ⟨c, α, β, ρ, hc_pos, hc_ge, hρ_pos, hρ_ge, hα_pos, hβ_pos, hα_eq, hβ_eq, _, _, _, _, _⟩ :=
    exists_repaired_params (by decide : 2 ≤ 2) hP hPmax hMbar (by norm_num : (0 : ℝ) ≤ σr) hη hσe
  obtain ⟨x, dvar, dhat, e, r, hAlg⟩ := exists_rppAlg1_zeroNoise g P (matG α β P)
    (ρ := ρ) (η := η) (σe := σe) (σr := σr) (by norm_num) (by norm_num)
  exact ⟨hP, hsp, hPmax, hSmooth, hLow, hnot_f0, hnot_glob,
    c, α, β, ρ, hc_pos, hα_pos, hβ_pos, hρ_pos, x, dvar, dhat, e, r, hAlg,
    fun k ↦ hAlg.iter.distributed_form G hsp k,
    fun T hT ↦
      repaired_theorem1 (by decide : 2 ≤ 2) hP hPmax hη hσe hc_ge hρ_ge hα_eq hβ_eq hAlg hT⟩

/-- **Intended-domain nonconvex multi-agent witness for Proposition 1 (`N = 3, d = 2`)**:
over the connected path graph `P_3` with `P = (1/3) L_{P_3}`, `λ_1(P) = 1`, `λ_2(P) = 1/3`,
`κ_P = 3 > 1`, nonconvex objectives `f` (with both `f_0` and `globalObj f` nonconvex), `η = 1/4`,
`σ_r = 1/2`, and `σ_e = 1/200`, `repaired_proposition1` yields explicit `(α, β_CA, ρ_CA)` and a
canonical RPP-CA trajectory satisfying the `O(√κ_P / ε)` communication complexity bound. -/
theorem proposition1_intended_domain_witness :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let dRel : DecidableRel G.Adj := fun u v ↦
      decidable_of_iff (u.val + 1 = v.val ∨ v.val + 1 = u.val) SimpleGraph.pathGraph_adj.symm
    let P : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 / 3 : ℝ) • (@SimpleGraph.lapMatrix (Fin 3) ℝ _ G dRel _ _)
    let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 2]
    let v2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), -1]
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 6 * Real.cos (x 0),
        fun x ↦ (1 / 2 : ℝ) * ‖x - v1‖ ^ 2,
        fun x ↦ (1 / 2 : ℝ) * ‖x - v2‖ ^ 2]
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![fun x ↦ x - (6 * Real.sin (x 0)) • EuclideanSpace.single 0 (1 : ℝ),
        fun x ↦ x - v1, fun x ↦ x - v2]
    let M : Fin 3 → ℝ := ![7, 1, 1]
    let η : ℝ := 1 / 4
    let σr : ℝ := 1 / 2
    let σe : ℝ := 1 / 200
    ∃ hP : IsConsensusMatrix P,
      IsNeighborSparse G P ∧ Matrix.largestEigenvalue hP.isHermitian = 1 ∧
      chebEigRatio hP.isHermitian (by decide) = 3 ∧
      IsLocalSmooth M f g ∧ IsLowerBoundedObj f ∧
      ¬ ConvexOn ℝ Set.univ (f 0) ∧ ¬ ConvexOn ℝ Set.univ (globalObj f) ∧
      let κP := chebEigRatio hP.isHermitian (by decide)
      let τ := chebDeg κP
      let cCheb := chebParamC κP
      let L := chebNormMatrix hP.isHermitian τ cCheb
      let lamQ := Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian τ cCheb)
      ∃ α > 0, ∃ βCA > 0, ∃ ρCA > 0,
        ∃ x dvar dhat e r : ℕ → AgentVec 3 2,
          RppCaAlg1 g P τ cCheb α βCA ρCA η σe σr x dvar dhat e r ∧
          (∀ {ε : ℝ}, 0 < ε →
            ∃ T : ℕ, 1 ≤ T ∧
              (T : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 T,
                ((3 : ℝ)⁻¹ * ‖∑ i : Fin 3, g i (x k i)‖ ^ 2 + (ρCA * lamQ) * wNorm L (x k)) ≤ ε ∧
              2 * (τ : ℝ) * (T : ℝ) ≤
                4 * Real.sqrt κP *
                  (repairedCommConst *
                    (stackedObj f 0 - optVal f +
                      5 / (2 * maxSmoothConst M) * ‖stackedGrad g 0‖ ^ 2) *
                    (maxSmoothConst M + σr + 1) / ε + 1)) := by
  intro G dRel P v1 v2 f g M η σr σe
  obtain ⟨hP, hsp, hPmax, hκ_eq⟩ := @path3_lap_props dRel
  have hκ : 1 < chebEigRatio hP.isHermitian (by decide) := by rw [hκ_eq]; norm_num
  have hSmooth : IsLocalSmooth M f g :=
    ⟨fun i ↦ by fin_cases i <;> dsimp only [M] <;> norm_num, fun i ↦ by
      fin_cases i
      · exact hasLipschitzGrad_quad_cos
      · exact hasLipschitzGrad_quad_sub v1
      · exact hasLipschitzGrad_quad_sub v2⟩
  have hLow : IsLowerBoundedObj f := ⟨⟨-6, by
    rintro y ⟨x, rfl⟩
    have hsum : globalObj f x = f 0 x + f 1 x + f 2 x := by
      simp [globalObj_def, Fin.sum_univ_three, add_assoc]
    have h0 : -6 ≤ f 0 x := by
      simp only [f, Matrix.cons_val_zero]
      linarith [Real.neg_one_le_cos (x 0), (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2)]
    have h1 : 0 ≤ f 1 x := by change 0 ≤ (1 / 2 : ℝ) * ‖x - v1‖ ^ 2; positivity
    have h2 : 0 ≤ f 2 x := by change 0 ≤ (1 / 2 : ℝ) * ‖x - v2‖ ^ 2; positivity
    linarith⟩⟩
  have hnot_f0 : ¬ ConvexOn ℝ Set.univ (f 0) := by
    rw [show f 0 = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 6 * Real.cos (x 0) + 0 by ext x; simp [f]]
    exact not_convexOn_quad_cos_add (1 / 2) (by norm_num) _ (fun w ↦ by simp)
  have hnot_glob : ¬ ConvexOn ℝ Set.univ (globalObj f) := by
    rw [show globalObj f = fun x ↦
        (1 / 2 : ℝ) * ‖x‖ ^ 2 + 6 * Real.cos (x 0) +
          ((1 / 2 : ℝ) * ‖x - v1‖ ^ 2 + (1 / 2 : ℝ) * ‖x - v2‖ ^ 2) by
      ext x; simp [globalObj_def, Fin.sum_univ_three, f, add_assoc]]
    exact not_convexOn_quad_cos_add (3 / 2) le_rfl
      (fun x ↦ (1 / 2 : ℝ) * ‖x - v1‖ ^ 2 + (1 / 2 : ℝ) * ‖x - v2‖ ^ 2) fun w ↦ by
      have h1a := norm_sub_sq_real w v1; have h1c := norm_add_sq_real w v1
      have h1b : ‖-w - v1‖ ^ 2 = ‖w + v1‖ ^ 2 := by rw [show -w - v1 = -(w + v1) by abel, norm_neg]
      have h2a := norm_sub_sq_real w v2; have h2c := norm_add_sq_real w v2
      have h2b : ‖-w - v2‖ ^ 2 = ‖w + v2‖ ^ 2 := by rw [show -w - v2 = -(w + v2) by abel, norm_neg]
      rw [h1b, h2b]; simp only [zero_sub, norm_neg]; linarith [h1a, h1c, h2a, h2c]
  have hη : |η| < 1 / 2 := by dsimp only [η]; norm_num
  have hσe : σe ^ 2 ≤ (1 - 2 * |η|) * chebPaperBound⁻¹ / (216 * (2 + max η 0)) := by
    have hBinv : (1 / 16 : ℝ) ≤ chebPaperBound⁻¹ := by
      simpa [one_div] using inv_anti₀ chebPaperBound_pos chebPaperBound_le_sixteen
    have hlow : (1 - 2 * |η|) * (1 / 16 : ℝ) / (216 * (2 + max η 0)) ≤
        (1 - 2 * |η|) * chebPaperBound⁻¹ / (216 * (2 + max η 0)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBinv (by dsimp only [η]; norm_num))
        (by positivity)
    exact (by dsimp only [σe, η]; norm_num : σe ^ 2 ≤ _).trans hlow
  have hprop := repaired_proposition1 (M := M) (f := f) (g := g) (σe := σe) (σr := σr)
    (by decide : 2 ≤ 3) hP hPmax hκ hη (by norm_num) hσe
  rw [rppCaCommComplexityBound_def] at hprop
  obtain ⟨α, hα, βCA, hβ, ρCA, hρ, hmain⟩ := hprop
  obtain ⟨x, dvar, dhat, e, r, hCaAlg⟩ := exists_rppCaAlg1_zeroNoise g P
    (chebDeg (chebEigRatio hP.isHermitian (by decide)))
    (chebParamC (chebEigRatio hP.isHermitian (by decide)))
    α βCA ρCA η σe σr (by norm_num) (by norm_num)
  exact ⟨hP, hsp, hPmax, hκ_eq, hSmooth, hLow, hnot_f0, hnot_glob,
    α, hα, βCA, hβ, ρCA, hρ, x, dvar, dhat, e, r, hCaAlg, fun hε ↦ hmain hCaAlg hε⟩

end IntendedDomainWitnesses

end Papers.arxiv_2602_22670
