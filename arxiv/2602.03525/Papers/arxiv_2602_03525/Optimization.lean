module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Limasset, "ZOR filters: fast and
   smaller than fuse filters", arXiv:2602.03525, https://arxiv.org/abs/2602.03525. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2602_03525.Auxiliary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ZOR Filters: Memory-Optimal Auxiliary Fingerprint Size and Space Overhead Bounds

Formalization of Section 2.5, Section 2.7 (hard lower bound on space overhead), and Appendix A of
Antoine Limasset's *ZOR filters: fast and smaller than fuse filters* (`arXiv:2602.03525`,
`main.tex` lines 232–264, 303, 437–512).

## Main definitions

- `bitsPerKey`: total fingerprint bits per original key `B(α, F, G) = F + α * G`
  (`main.tex:237, 444`).
- `epsTot`: exact combined false-positive probability
  `1 - (1 - 2^(-F)) * (1 - 2^(-G))` (`main.tex:241, 452`).
- `epsApprox`: additive approximation `2^(-F) + 2^(-G)` (`main.tex:242, 457`).
- `overheadRatio`: multiplicative space overhead relative to the information-theoretic bound
  `ρ(α, F, G) = B(α, F, G) / (-log₂(epsTot F G))` (`main.tex:246`).
- `phiObjective`: reduced natural-log objective `φ(a) = -ln a - α * ln(ε - a)` (`main.tex:477`).
- `optimalMainBits`, `optimalAuxBits`: optimal split `F★ = -log₂(ε / (1 + α))` and
  `G★ = -log₂(α * ε / (1 + α))` (`main.tex:250–252, 492–509`).

## Main results

- `bitsPerKey_eq_phiObjective_div_log_two`: change-of-variables equivalence between `B(F, G)` and
  `φ(a) / ln 2` (`main.tex:464–477`).
- `hasDerivAt_phiObjective`, `deriv_phiObjective_eq_zero_iff`: exact derivative
  `φ'(a) = -1/a + α/(ε - a)` and unique interior stationary point `a = ε / (1 + α)`
  (`main.tex:479–493`).
- `phiObjective_strict_global_min`: `a★ = ε / (1 + α)` is the unique global minimizer of `φ` on
  `(0, ε)` (strengthening Appendix A's interior stationary-point analysis).
- `optimal_auxiliary_fingerprint_size`: complete constrained optimization theorem for
  `B(α, F, G)` subject to `2^(-F) + 2^(-G) = ε`, establishing the balance condition
  `2^(-G★) = α * 2^(-F★)`, the offset `G★ = F★ + log₂(1/α)`, positivity for `ε ∈ (0, 1)`, and
  strict global optimality (`main.tex:248–254, 459–512`).
- `ceil_logb_two_inv_one_percent`: verifies `⌈log₂(1 / 0.01)⌉ = 7` (`main.tex:262`).
- `overheadRatio_gt_one_add_alpha`, `overheadRatio_with_factor_gt`: hard lower bound proving that
  for all `α > 0`, `F > 0`, `G > 0` (and auxiliary factor `c ≥ 1`), the multiplicative overhead
  strictly exceeds `1 + c * α ≥ 1 + α` (`main.tex:303`).
-/

public section

namespace Papers.arxiv_2602_03525

section ModelDefinitions

/-- Total fingerprint bits per original key `B(α, F, G) = F + α * G` when `m = n`
(`main.tex:237, 444`). -/
def bitsPerKey (α F G : ℝ) : ℝ :=
  F + α * G

/-- Exact two-stage combined false-positive probability under the uniform fingerprint model
(`main.tex:241, 452`): `ε_tot(F, G) = 1 - (1 - 2^(-F)) * (1 - 2^(-G))`. -/
noncomputable def epsTot (F G : ℝ) : ℝ :=
  combinedFPR ((2 : ℝ) ^ (-F)) ((2 : ℝ) ^ (-G))

/-- Union-bound approximation `ε_approx(F, G) = 2^(-F) + 2^(-G)` (`main.tex:242, 457`). -/
noncomputable def epsApprox (F G : ℝ) : ℝ :=
  (2 : ℝ) ^ (-F) + (2 : ℝ) ^ (-G)

/-- Multiplicative overhead relative to the information-theoretic lower bound
`ρ(α, F, G) = B(α, F, G) / (-log₂(ε_tot(F, G)))` (`main.tex:246`). -/
noncomputable def overheadRatio (α F G : ℝ) : ℝ :=
  bitsPerKey α F G / (-Real.logb 2 (epsTot F G))

/-- Natural-logarithm objective `φ(a) = -ln a - α * ln(ε - a)` on `a ∈ (0, ε)`
(`main.tex:477`). -/
noncomputable def phiObjective (α ε a : ℝ) : ℝ :=
  -Real.log a - α * Real.log (ε - a)

/-- Optimal main-filter fingerprint size `F★ = -log₂(ε / (1 + α))` (`main.tex:465, 492`). -/
noncomputable def optimalMainBits (α ε : ℝ) : ℝ :=
  -Real.logb 2 (ε / (1 + α))

/-- Optimal auxiliary-filter fingerprint size `G★ = -log₂(α * ε / (1 + α))`
(`main.tex:465, 497`). -/
noncomputable def optimalAuxBits (α ε : ℝ) : ℝ :=
  -Real.logb 2 (α * ε / (1 + α))

theorem epsTot_eq_add_sub_mul (F G : ℝ) :
    epsTot F G = (2 : ℝ) ^ (-F) + (2 : ℝ) ^ (-G) - (2 : ℝ) ^ (-F) * (2 : ℝ) ^ (-G) :=
  combinedFPR_eq _ _

theorem epsTot_lt_epsApprox (F G : ℝ) :
    epsTot F G < epsApprox F G := by
  rw [epsTot_eq_add_sub_mul, epsApprox]
  have hpos : 0 < (2 : ℝ) ^ (-F) * (2 : ℝ) ^ (-G) := by positivity
  linarith

end ModelDefinitions

section AppendixADerivation

/-- Change-of-variables identity (`main.tex:464–477`): under `2^(-F) + 2^(-G) = ε`,
`B(α, F, G) = φ(2^(-F)) / ln 2`. -/
theorem bitsPerKey_eq_phiObjective_div_log_two {α ε F G : ℝ}
    (hconstr : epsApprox F G = ε) :
    bitsPerKey α F G = phiObjective α ε ((2 : ℝ) ^ (-F)) / Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hb : ε - (2 : ℝ) ^ (-F) = (2 : ℝ) ^ (-G) := by
    rw [← hconstr, epsApprox]
    ring
  have hlogF : Real.log ((2 : ℝ) ^ (-F)) = -F * Real.log 2 :=
    Real.log_rpow (by norm_num : (0 : ℝ) < 2) (-F)
  have hlogG : Real.log ((2 : ℝ) ^ (-G)) = -G * Real.log 2 :=
    Real.log_rpow (by norm_num : (0 : ℝ) < 2) (-G)
  rw [bitsPerKey, phiObjective, hb, hlogF, hlogG]
  field_simp
  ring

/-- Derivative of `φ(a) = -ln a - α * ln(ε - a)` (`main.tex:480–482`):
`φ'(a) = -1 / a + α / (ε - a)` for every `a ∈ (0, ε)`. -/
theorem hasDerivAt_phiObjective (α : ℝ) {ε a : ℝ} (ha : 0 < a) (hεa : a < ε) :
    HasDerivAt (phiObjective α ε) (-(1 / a) + α / (ε - a)) a := by
  have h1 : HasDerivAt (fun x ↦ -Real.log x) (-(a⁻¹)) a :=
    (Real.hasDerivAt_log (ne_of_gt ha)).neg
  have hsub : HasDerivAt (fun x ↦ ε - x) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub ε
  have h2 : HasDerivAt (fun x ↦ Real.log (ε - x)) ((ε - a)⁻¹ * (-1)) a :=
    HasDerivAt.comp a (Real.hasDerivAt_log (sub_ne_zero.mpr (ne_of_gt hεa))) hsub
  have h3 : HasDerivAt (fun x ↦ α * Real.log (ε - x)) (α * ((ε - a)⁻¹ * (-1))) a :=
    h2.const_mul α
  have h4 := h1.sub h3
  have heq : -(a⁻¹) - α * ((ε - a)⁻¹ * (-1)) = -(1 / a) + α / (ε - a) := by
    field_simp
    ring
  rw [heq] at h4
  exact h4

/-- Interior first-order optimality condition (`main.tex:484–492`): for `α > 0` and `a ∈ (0, ε)`,
`φ'(a) = 0 ↔ a = ε / (1 + α)`. -/
theorem deriv_phiObjective_eq_zero_iff {α ε a : ℝ} (hα : 0 < α) (ha : 0 < a) (hεa : a < ε) :
    deriv (phiObjective α ε) a = 0 ↔ a = ε / (1 + α) := by
  rw [(hasDerivAt_phiObjective α ha hεa).deriv]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hsub0 : ε - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hεa)
  have h1α0 : 1 + α ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := ne_of_gt (lt_trans ha hεa)
  have hα0 : α ≠ 0 := ne_of_gt hα
  constructor
  · intro h
    have hmul : -(ε - a) + α * a = 0 := by
      have h' : (-(1 / a) + α / (ε - a)) * (a * (ε - a)) = 0 := by rw [h, zero_mul]
      have h'' : (-(1 / a) + α / (ε - a)) * (a * (ε - a)) = -(ε - a) + α * a := by
        field_simp
      linarith
    have hlin : (1 + α) * a = ε := by linarith
    exact (eq_div_iff h1α0).mpr (by linarith)
  · intro h
    have hsub : ε - ε / (1 + α) = α * ε / (1 + α) := by
      field_simp
      ring
    rw [h, hsub]
    field_simp
    ring

/-- Strict global minimality of `a★ = ε / (1 + α)` for `φ` on `(0, ε)` (strengthening Appendix A's
first-order condition via `ln x ≤ x - 1`). -/
theorem phiObjective_strict_global_min {α ε a : ℝ} (hα : 0 < α) (ha : 0 < a) (hεa : a < ε) :
    phiObjective α ε (ε / (1 + α)) ≤ phiObjective α ε a ∧
      (phiObjective α ε (ε / (1 + α)) = phiObjective α ε a ↔ a = ε / (1 + α)) := by
  have hε : 0 < ε := lt_trans ha hεa
  have h1α : 0 < 1 + α := by linarith
  set aStar : ℝ := ε / (1 + α)
  have haStar : 0 < aStar := div_pos hε h1α
  have hbStar_eq : ε - aStar = α * ε / (1 + α) := by
    simp only [aStar]
    field_simp
    ring
  have hbStar : 0 < ε - aStar := by
    rw [hbStar_eq]
    positivity
  have hba : 0 < ε - a := sub_pos.mpr hεa
  set u : ℝ := a / aStar
  set v : ℝ := (ε - a) / (ε - aStar)
  have hu : 0 < u := div_pos ha haStar
  have hv : 0 < v := div_pos hba hbStar
  have hcomb : u + α * v = 1 + α := by
    simp only [u, v, hbStar_eq, aStar]
    field_simp
    ring
  have hdiff : phiObjective α ε a - phiObjective α ε aStar =
      -(Real.log u + α * Real.log v) := by
    simp only [phiObjective, u, v]
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt haStar),
      Real.log_div (ne_of_gt hba) (ne_of_gt hbStar)]
    ring
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  have hlv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv
  have hsum_le : Real.log u + α * Real.log v ≤ 0 := by
    have hmul : α * Real.log v ≤ α * (v - 1) := mul_le_mul_of_nonneg_left hlv (le_of_lt hα)
    linarith
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hu1 : u ≠ 1 := by
      intro hu1
      exact hne ((div_eq_one_iff_eq (ne_of_gt haStar)).mp hu1)
    have hlu_lt : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu hu1
    have hmul : α * Real.log v ≤ α * (v - 1) := mul_le_mul_of_nonneg_left hlv (le_of_lt hα)
    linarith
  · intro heq
    rw [heq]

private theorem two_rpow_neg_logb_two {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (-(-Real.logb 2 x)) = x := by
  rw [neg_neg]
  exact Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx

/-- **Main Theorem (Section 2.5 & Appendix A, `main.tex:248–254, 459–512`)**:
For any abandoned fraction `α > 0` and target false-positive rate `ε ∈ (0, 1)`, the unique global
minimizer `(F★, G★) = (optimalMainBits α ε, optimalAuxBits α ε)` of total fingerprint space
`B(α, F, G) = F + α * G` subject to `2^(-F) + 2^(-G) = ε` satisfies:
1. Feasibility: `epsApprox F★ G★ = ε`.
2. Positive bit widths: `0 < F★` and `0 < G★`.
3. Balance condition: `2^(-G★) = α * 2^(-F★)`.
4. Optimal auxiliary offset: `G★ = F★ + log₂(1 / α)`.
5. Strict global optimality: every `(F, G)` with `epsApprox F G = ε` has
   `bitsPerKey α F★ G★ ≤ bitsPerKey α F G`, with equality iff `F = F★ ∧ G = G★`. -/
theorem optimal_auxiliary_fingerprint_size {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let FStar := optimalMainBits α ε
    let GStar := optimalAuxBits α ε
    epsApprox FStar GStar = ε ∧
      0 < FStar ∧ 0 < GStar ∧
      (2 : ℝ) ^ (-GStar) = α * (2 : ℝ) ^ (-FStar) ∧
      GStar = FStar + Real.logb 2 (1 / α) ∧
      ∀ F G : ℝ, epsApprox F G = ε →
        bitsPerKey α FStar GStar ≤ bitsPerKey α F G ∧
          (bitsPerKey α FStar GStar = bitsPerKey α F G ↔ F = FStar ∧ G = GStar) := by
  dsimp only
  set FStar := optimalMainBits α ε
  set GStar := optimalAuxBits α ε
  have h1α : 0 < 1 + α := by linarith
  have haStar_pos : 0 < ε / (1 + α) := div_pos hε0 h1α
  have hbStar_pos : 0 < α * ε / (1 + α) := by positivity
  have h2FStar : (2 : ℝ) ^ (-FStar) = ε / (1 + α) := two_rpow_neg_logb_two haStar_pos
  have h2GStar : (2 : ℝ) ^ (-GStar) = α * ε / (1 + α) := two_rpow_neg_logb_two hbStar_pos
  have hfeas : epsApprox FStar GStar = ε := by
    rw [epsApprox, h2FStar, h2GStar]
    field_simp
  have hFStar_pos : 0 < FStar := by
    have hlt1 : ε / (1 + α) < 1 := (div_lt_one h1α).mpr (by linarith)
    have hneg : Real.logb 2 (ε / (1 + α)) < 0 :=
      Real.logb_neg (by norm_num : (1 : ℝ) < 2) haStar_pos hlt1
    linarith [show FStar = -Real.logb 2 (ε / (1 + α)) from rfl]
  have hGStar_pos : 0 < GStar := by
    have hlt1 : α * ε / (1 + α) < 1 := (div_lt_one h1α).mpr (by nlinarith)
    have hneg : Real.logb 2 (α * ε / (1 + α)) < 0 :=
      Real.logb_neg (by norm_num : (1 : ℝ) < 2) hbStar_pos hlt1
    linarith [show GStar = -Real.logb 2 (α * ε / (1 + α)) from rfl]
  have hbal : (2 : ℝ) ^ (-GStar) = α * (2 : ℝ) ^ (-FStar) := by
    rw [h2FStar, h2GStar]
    ring
  have hoff : GStar = FStar + Real.logb 2 (1 / α) := by
    have hmul_eq : α * ε / (1 + α) = α * (ε / (1 + α)) := by ring
    change -Real.logb 2 (α * ε / (1 + α)) = -Real.logb 2 (ε / (1 + α)) + Real.logb 2 (1 / α)
    rw [hmul_eq, Real.logb_mul (ne_of_gt hα) (ne_of_gt haStar_pos),
      one_div, Real.logb_inv]
    ring
  refine ⟨hfeas, hFStar_pos, hGStar_pos, hbal, hoff, ?_⟩
  intro F G hconstr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha_pos : 0 < (2 : ℝ) ^ (-F) := by positivity
  have hb_pos : 0 < (2 : ℝ) ^ (-G) := by positivity
  have ha_lt : (2 : ℝ) ^ (-F) < ε := by
    rw [← hconstr, epsApprox]
    linarith
  have hBStar : bitsPerKey α FStar GStar = phiObjective α ε (ε / (1 + α)) / Real.log 2 := by
    rw [bitsPerKey_eq_phiObjective_div_log_two hfeas, h2FStar]
  have hB : bitsPerKey α F G = phiObjective α ε ((2 : ℝ) ^ (-F)) / Real.log 2 :=
    bitsPerKey_eq_phiObjective_div_log_two hconstr
  obtain ⟨hmin, hiff⟩ := phiObjective_strict_global_min hα ha_pos ha_lt
  refine ⟨?_, ?_⟩
  · rw [hBStar, hB]
    exact div_le_div_of_nonneg_right hmin (le_of_lt hlog2_pos)
  · rw [hBStar, hB, div_left_inj₀ (ne_of_gt hlog2_pos), hiff]
    constructor
    · intro hFeq
      have hF_eq : F = FStar := by
        have h1 : (2 : ℝ) ^ (-F) = (2 : ℝ) ^ (-FStar) := hFeq.trans h2FStar.symm
        have hinj : -F = -FStar :=
          Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) |>.mp h1
        linarith
      have hG_eq : G = GStar := by
        have h1 : (2 : ℝ) ^ (-G) = (2 : ℝ) ^ (-GStar) := by
          have h1' : (2 : ℝ) ^ (-F) + (2 : ℝ) ^ (-G) =
              (2 : ℝ) ^ (-FStar) + (2 : ℝ) ^ (-GStar) := by
            rw [← epsApprox, ← epsApprox, hconstr, hfeas]
          rw [hF_eq] at h1'
          linarith
        have hinj : -G = -GStar :=
          Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) |>.mp h1
        linarith
      exact ⟨hF_eq, hG_eq⟩
    · rintro ⟨rfl, _⟩
      exact h2FStar

/-- Worked numerical example from Section 2.5 (`main.tex:262`): for `α = 1% = 1/100`,
`⌈log₂(1 / α)⌉ = 7`, justifying the rule of thumb `G★ ≈ F + 7`. -/
theorem ceil_logb_two_inv_one_percent :
    ⌈Real.logb 2 (1 / (1 / 100 : ℝ))⌉ = 7 := by
  have h100 : (1 : ℝ) / (1 / 100 : ℝ) = 100 := by norm_num
  rw [h100, Int.ceil_eq_iff]
  have hlo : (6 : ℝ) < Real.logb 2 100 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 100)]
    norm_num
  have hhi : Real.logb 2 100 ≤ (7 : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 100)]
    norm_num
  norm_num
  exact ⟨hlo, hhi⟩

end AppendixADerivation

section HardOverheadLowerBound

/-- **Hard lower bound on multiplicative space overhead (Section 2.7, `main.tex:303`)**:
Even if the auxiliary filter reaches the information-theoretic limit (`c = 1`, storing `G` bits
per abandoned key for false-positive rate `2^(-G)`), for EVERY `α > 0`, `F > 0`, `G > 0` and
auxiliary space factor `c ≥ 1`, the multiplicative overhead strictly exceeds `1 + c * α`:
`(F + c * α * G) / (-log₂(ε_tot(F, G))) > 1 + c * α`. -/
theorem overheadRatio_with_factor_gt {α c F G : ℝ}
    (hα : 0 < α) (hc : 1 ≤ c) (hF : 0 < F) (hG : 0 < G) :
    1 + c * α < (F + c * α * G) / (-Real.logb 2 (epsTot F G)) := by
  have h2F_pos : 0 < (2 : ℝ) ^ (-F) := by positivity
  have h2G_pos : 0 < (2 : ℝ) ^ (-G) := by positivity
  have h2F_lt1 : (2 : ℝ) ^ (-F) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have h2G_lt1 : (2 : ℝ) ^ (-G) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have heps_gt_F : (2 : ℝ) ^ (-F) < epsTot F G := by
    rw [epsTot_eq_add_sub_mul]
    nlinarith
  have heps_gt_G : (2 : ℝ) ^ (-G) < epsTot F G := by
    rw [epsTot_eq_add_sub_mul]
    nlinarith
  have heps_pos : 0 < epsTot F G := lt_trans h2F_pos heps_gt_F
  have heps_lt1 : epsTot F G < 1 := by
    rw [epsTot_eq_add_sub_mul]
    nlinarith
  have hdenom_pos : 0 < -Real.logb 2 (epsTot F G) := by
    have hneg : Real.logb 2 (epsTot F G) < 0 :=
      Real.logb_neg (by norm_num : (1 : ℝ) < 2) heps_pos heps_lt1
    linarith
  have hlogF : Real.logb 2 ((2 : ℝ) ^ (-F)) = -F :=
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  have hlogG : Real.logb 2 ((2 : ℝ) ^ (-G)) = -G :=
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  have hdenom_lt_F : -Real.logb 2 (epsTot F G) < F := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h2F_pos heps_gt_F
    rw [hlogF] at hlt
    linarith
  have hdenom_lt_G : -Real.logb 2 (epsTot F G) < G := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h2G_pos heps_gt_G
    rw [hlogG] at hlt
    linarith
  have hcα : 0 < c * α := by positivity
  rw [lt_div_iff₀ hdenom_pos]
  nlinarith

/-- Specialization to the information-theoretic auxiliary limit (`c = 1`, `main.tex:303`):
`1 + α < overheadRatio α F G`, i.e., relative overhead `ρ(α, F, G) - 1 > α` unconditionally for
all `α > 0`, `F > 0`, `G > 0`. -/
theorem overheadRatio_gt_one_add_alpha {α F G : ℝ} (hα : 0 < α) (hF : 0 < F) (hG : 0 < G) :
    1 + α < overheadRatio α F G := by
  have h := overheadRatio_with_factor_gt hα (le_refl (1 : ℝ)) hF hG
  simpa [overheadRatio, bitsPerKey] using h

end HardOverheadLowerBound

end Papers.arxiv_2602_03525
