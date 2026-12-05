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
public import Papers.arxiv_2602_24225.ORAAlgorithms

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# ORA Mixed-Branch Reparameterization, Real-Analytic Extension, and Algorithm 4 (v2)

Formalization of the v2 updates to the Orthogonal Resource Allocation (ORA) optimization theory from
Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading Channel"*
(`arXiv:2602.24225v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2602_24225.oraLayerGainSecondDeriv_pos_of_lt_oraPeakV`: strict convexity
  $t''(v) > 0$ for $0 < v < v_{\mathrm{int}}^*$.
* `Papers.arxiv_2602_24225.oraLocalPlusRoot_eq_bisectionSearch`: identification of the Algorithm 5
  root $\lambda^+(\ell)$ with `bisectionSearch`.
* `Papers.arxiv_2602_24225.oraAuxUDeriv`, `oraMixedTLow`, `oraMixedF`, `oraMixedFDeriv`,
  `oraMixedLambdaSet`: mixed-branch reparameterization $F_\ell(t)$, $F_\ell'(t)$,
  $t_{\ell,\mathrm{low}}$, and filtered root set $\Lambda_\ell^{\mathrm{ORA}}$.
* `Papers.arxiv_2602_24225.exists_analyticOnNhd_oraMixedF`, `finite_oraMixedLambdaSet`:
  real-analytic extension of $F_\ell$ to an open interval containing $[t_{\ell,\mathrm{low}},
  v_{\mathrm{int}}^*]$ and finiteness of $\Lambda_\ell^{\mathrm{ORA}}$.
* `Papers.arxiv_2602_24225.mem_oraMixedLambdaSet_of_isLocalMaxOn`: second-order necessary
  condition $F_\ell'(t) \ge 0$ for mixed-branch local maximizers.
* `Papers.arxiv_2602_24225.oraGlobalCandSetV2`, `finite_oraGlobalCandSetV2`,
  `oraGlobalLayerBestV2`, `oraGlobalAlgOutputV2`,
  `isFirstOrderOptORASplit_oraGlobalAlgOutputV2`: v2 Algorithm 4 with `bisectionSearch` and
  finite filtered mixed-root set $\Lambda_\ell^{\mathrm{ORA}}$.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section IV.B (`\label{ORAmixedroots}`, lines 1471--1488) and Algorithm 4 (lines 1490--1560).
  - Algorithm 5 (`\label{algorithmlocalmaxORA}`, line 1587).
  - Section VII (`\label{combined_proofORA}`, lines 2257--2260, 2348--2438).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter Real Set
open scoped BigOperators Topology

/-! ### 1. Second-derivative positivity, Algorithm 5 bisection root, and `oraAuxUDeriv` -/

section BasicCalculusAndRoots

/-- Strict positivity $t''(v) > 0$ on $(0, v_{\mathrm{int}}^*)$ (`main.tex:2258`). -/
theorem oraLayerGainSecondDeriv_pos_of_lt_oraPeakV {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hv : 0 < v) (hlt : v < oraPeakV R θ) : 0 < oraLayerGainSecondDeriv R θ v := by
  have hgain : 0 < oraLayerGain R θ v := by rw [oraLayerGain_of_pos hv]; positivity
  have hden : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [oraLayerGainSecondDeriv_of_pos hv]
  exact mul_pos
    (mul_pos (div_pos (mul_pos (mul_pos hθ hR) hlog) hden)
      (div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hgain) (pow_pos hv 4)))
    (oraDerivSign_pos_of_lt_oraPeakV hR hθ hv hlt)

/-- Identification of the Algorithm 5 root $\lambda^+(\ell)$ with `bisectionSearch`
(`main.tex:1587`). -/
theorem oraLocalPlusRoot_eq_bisectionSearch {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ ∈ oraLocalIndexSet R θ d) :
    oraLocalPlusRoot R θ d ℓ =
      bisectionSearch (fun lam ↦ oraSumPlus R θ d ℓ lam - 1)
        (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  obtain ⟨hℓ_le, hupp, hlow⟩ := (mem_oraLocalIndexSet_iff R θ d ℓ).mp hℓ
  have hab : oraLambdaLow R θ d ≤ oraLambdaUpp R θ d ℓ :=
    (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr hℓ_le
  have hcont : ContinuousOn (fun lam ↦ oraSumPlus R θ d ℓ lam - 1)
      (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :=
    (continuousOn_oraSumPlus hK hR hθ hd ℓ).sub continuousOn_const
  have hanti : StrictAntiOn (fun lam ↦ oraSumPlus R θ d ℓ lam - 1)
      (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :=
    fun _ ha _ hb hlt ↦ sub_lt_sub_right (strictAntiOn_oraSumPlus hK hR hθ hd ℓ ha hb hlt) 1
  obtain ⟨huniq, _⟩ := bisectionSearch_spec_of_strictAntiOn hab hcont hanti
    (sub_nonneg.mpr hlow) (sub_nonpos.mpr hupp)
  have hex := exists_oraSumPlus_eq_one_of_mem_oraLocalIndexSet hR hθ hd hℓ
  have hchoose : oraLocalPlusRoot R θ d ℓ = hex.choose :=
    dite_eq_left_of_eq_true (eq_true hex)
  have hspec : oraLocalPlusRoot R θ d ℓ ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) ∧
      oraSumPlus R θ d ℓ (oraLocalPlusRoot R θ d ℓ) = 1 := by
    rw [hchoose]; exact hex.choose_spec
  exact (bisectionSearch_eq_of_mem_Icc_eq_zero huniq hspec.1 (sub_eq_zero.mpr hspec.2)).symm

/-- First derivative $\mathscr{U}'(v) = (\mathscr{U}(v) / v^2) N(v)$ on $(0, \infty)$ ($0$ on
$(-\infty, 0]$). -/
def oraAuxUDeriv (R θ v : ℝ) : ℝ :=
  if 0 < v then (oraAuxU R θ v / v ^ 2) * oraDerivSign R θ v else 0

theorem oraAuxUDeriv_def (R θ v : ℝ) :
    oraAuxUDeriv R θ v =
      if 0 < v then (oraAuxU R θ v / v ^ 2) * oraDerivSign R θ v else 0 := by rfl

@[simp, grind =]
theorem oraAuxUDeriv_of_nonpos {R θ v : ℝ} (hv : v ≤ 0) : oraAuxUDeriv R θ v = 0 := by
  rw [oraAuxUDeriv_def]; split_ifs <;> [linarith; rfl]

theorem oraAuxUDeriv_of_pos {R θ v : ℝ} (hv : 0 < v) :
    oraAuxUDeriv R θ v = (oraAuxU R θ v / v ^ 2) * oraDerivSign R θ v := by
  rw [oraAuxUDeriv_def]; split_ifs; rfl

/-- Exact proportionality $t''(v) = \frac{\theta R \ln 2}{2^R - 1} \mathscr{U}'(v)$
(`main.tex:2415`). -/
theorem oraLayerGainSecondDeriv_eq_mul_oraAuxUDeriv (R θ v : ℝ) :
    oraLayerGainSecondDeriv R θ v =
      (θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)) * oraAuxUDeriv R θ v := by
  rcases le_or_gt v 0 with hv | hv
  · simp [oraLayerGainSecondDeriv_of_nonpos hv, oraAuxUDeriv_of_nonpos hv]
  · rw [oraLayerGainSecondDeriv_of_pos hv, oraAuxUDeriv_of_pos hv,
      oraAuxU_eq_mul_oraLayerGain hv]
    simp only [div_eq_mul_inv]; ring

theorem hasDerivAt_oraAuxU {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (v : ℝ) :
    HasDerivAt (oraAuxU R θ) (oraAuxUDeriv R θ v) v := by
  set c : ℝ := θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)
  have hc : c ≠ 0 :=
    (div_pos (mul_pos (mul_pos hθ hR) (Real.log_pos (by norm_num)))
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR))).ne'
  have h1 := (hasDerivAt_oraLayerGainDeriv hR hθ v).const_mul c⁻¹
  have hfun : (fun y ↦ c⁻¹ * oraLayerGainDeriv R θ y) = oraAuxU R θ := by
    ext y; rw [oraLayerGainDeriv_eq_mul_oraAuxU, inv_mul_cancel_left₀ hc]
  have hval : c⁻¹ * oraLayerGainSecondDeriv R θ v = oraAuxUDeriv R θ v := by
    rw [oraLayerGainSecondDeriv_eq_mul_oraAuxUDeriv, inv_mul_cancel_left₀ hc]
  rwa [hfun, hval] at h1

theorem oraAuxUDeriv_neg_of_oraPeakV_lt {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) (hlt : oraPeakV R θ < v) : oraAuxUDeriv R θ v < 0 := by
  have hv : 0 < v := lt_trans (oraPeakV_pos R θ) hlt
  rw [oraAuxUDeriv_of_pos hv]
  exact mul_neg_of_pos_of_neg (div_pos (oraAuxU_pos hv) (sq_pos_of_pos hv))
    (oraDerivSign_neg_of_oraPeakV_lt hR hθ hθc hlt)

end BasicCalculusAndRoots

/-! ### 2. Mixed-branch definitions and reparameterization -/

section MixedReparameterization

/-- Lower endpoint $t_{\ell,\mathrm{low}} = V_{R,\theta}^-(2^R e^{-\theta} d_1 / d_\ell)$
(`main.tex:1481`). -/
def oraMixedTLow {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : ℝ :=
  oraLowerBranch R θ
    ((2 : ℝ) ^ R * Real.exp (-θ) * d ⟨0, Nat.zero_lt_of_lt ℓ.isLt⟩ / d ℓ)

theorem oraMixedTLow_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    oraMixedTLow R θ d ℓ =
      oraLowerBranch R θ
        ((2 : ℝ) ^ R * Real.exp (-θ) * d ⟨0, Nat.zero_lt_of_lt ℓ.isLt⟩ / d ℓ) := by rfl

/-- Reparameterized mixed-branch sum $F_\ell(t)$ (`main.tex:1476`). -/
def oraMixedF {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (t : ℝ) : ℝ :=
  t + ∑ i ∈ Finset.univ.filter (· < ℓ), oraUpperBranch R θ (oraAuxU R θ t * (d ℓ / d i))

theorem oraMixedF_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (t : ℝ) :
    oraMixedF R θ d ℓ t =
      t + ∑ i ∈ Finset.univ.filter (· < ℓ),
        oraUpperBranch R θ (oraAuxU R θ t * (d ℓ / d i)) := by rfl

/-- Derivative formula $F_\ell'(t)$ (`main.tex:1477`). -/
def oraMixedFDeriv {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (t : ℝ) : ℝ :=
  1 + d ℓ * oraAuxUDeriv R θ t *
    ∑ i ∈ Finset.univ.filter (· < ℓ),
      1 / (d i * oraAuxUDeriv R θ (oraUpperBranch R θ (oraAuxU R θ t * (d ℓ / d i))))

theorem oraMixedFDeriv_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (t : ℝ) :
    oraMixedFDeriv R θ d ℓ t =
      1 + d ℓ * oraAuxUDeriv R θ t *
        ∑ i ∈ Finset.univ.filter (· < ℓ),
          1 / (d i * oraAuxUDeriv R θ (oraUpperBranch R θ (oraAuxU R θ t * (d ℓ / d i)))) := by
  rfl

/-- Filtered mixed-branch multiplier set $\Lambda_\ell^{\mathrm{ORA}}$ (`main.tex:1485`). -/
def oraMixedLambdaSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Set ℝ :=
  {lam | ∃ t ∈ Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ),
    oraMixedF R θ d ℓ t = 1 ∧
    0 ≤ oraMixedFDeriv R θ d ℓ t ∧
    lam = oraAuxU R θ t * d ℓ * θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)}

theorem oraMixedLambdaSet_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    oraMixedLambdaSet R θ d ℓ =
      {lam | ∃ t ∈ Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ),
        oraMixedF R θ d ℓ t = 1 ∧
        0 ≤ oraMixedFDeriv R θ d ℓ t ∧
        lam = oraAuxU R θ t * d ℓ * θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)} := by rfl

@[simp]
theorem mem_oraMixedLambdaSet_iff {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    lam ∈ oraMixedLambdaSet R θ d ℓ ↔
      ∃ t ∈ Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ),
        oraMixedF R θ d ℓ t = 1 ∧
        0 ≤ oraMixedFDeriv R θ d ℓ t ∧
        lam = oraAuxU R θ t * d ℓ * θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1) := by
  rw [oraMixedLambdaSet_def]; rfl

private lemma oraC_oraLambdaLow {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    oraC R θ d ℓ (oraLambdaLow R θ d) =
      (2 : ℝ) ^ R * Real.exp (-θ) * d ⟨0, Nat.zero_lt_of_lt ℓ.isLt⟩ / d ℓ := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [oraC_def, oraLambdaLow_of_pos hK]
  field_simp [hden, hlog, hR.ne', hθ.ne', (hd.pos ℓ).ne']

private lemma oraC_mul_ratio {K : ℕ} {R θ : ℝ} {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (i ℓ : Fin K) (lam : ℝ) :
    oraC R θ d ℓ lam * (d ℓ / d i) = oraC R θ d i lam := by
  rw [oraC_def, oraC_def]
  field_simp [(hd.pos ℓ).ne', (hd.pos i).ne']

private lemma oraC_eq_oraAuxU_iff {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) (lam t : ℝ) :
    oraC R θ d ℓ lam = oraAuxU R θ t ↔
      lam = oraAuxU R θ t * d ℓ * θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1) := by
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdℓ : d ℓ ≠ 0 := (hd.pos ℓ).ne'
  rw [oraC_def]
  constructor
  · intro h
    calc lam = (lam * ((2 : ℝ) ^ R - 1)) / (θ * d ℓ * R * Real.log 2) *
          (d ℓ * θ * R * Real.log 2) / ((2 : ℝ) ^ R - 1) := by
            field_simp [hden, hlog, hR.ne', hθ.ne', hdℓ]
      _ = oraAuxU R θ t * d ℓ * θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1) := by
          rw [h]; ring
  · intro h; rw [h]; field_simp [hden, hlog, hR.ne', hθ.ne', hdℓ]

theorem oraMixedTLow_pos {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d) : 0 < oraMixedTLow R θ d ℓ := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have hlam : oraLambdaLow R θ d ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) :=
    ⟨le_rfl, (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr hℓ⟩
  have hC := oraC_mem_Icc hK hR hθ hd le_rfl hlam
  rw [oraMixedTLow_def, ← oraC_oraLambdaLow hR hθ hd ℓ]
  exact oraLowerBranch_pos_of_pos hR hθ (lt_of_lt_of_le (by positivity) hC.1) hC.2

theorem oraMixedTLow_le_oraPeakV {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    oraMixedTLow R θ d ℓ ≤ oraPeakV R θ := by
  rw [oraMixedTLow_def]
  set C : ℝ := (2 : ℝ) ^ R * Real.exp (-θ) * d ⟨0, Nat.zero_lt_of_lt ℓ.isLt⟩ / d ℓ
  by_cases h : 0 < R ∧ 0 < θ ∧ C ∈ Icc 0 (oraMaxU R θ)
  · have heq : oraLowerBranch R θ C = (exists_oraLowerBranch h.1 h.2.1 h.2.2).choose :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [heq]
    exact (exists_oraLowerBranch h.1 h.2.1 h.2.2).choose_spec.1.2
  · have heq : oraLowerBranch R θ C = 0 := dite_eq_right_iff.mpr fun h' ↦ absurd h' h
    rw [heq]
    exact (oraPeakV_pos R θ).le

private lemma oraAuxU_oraMixedTLow {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d) :
    oraAuxU R θ (oraMixedTLow R θ d ℓ) =
      (2 : ℝ) ^ R * Real.exp (-θ) * d ⟨0, Nat.zero_lt_of_lt ℓ.isLt⟩ / d ℓ := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have hlam : oraLambdaLow R θ d ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) :=
    ⟨le_rfl, (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr hℓ⟩
  have hC := oraC_mem_Icc hK hR hθ hd le_rfl hlam
  rw [oraC_oraLambdaLow hR hθ hd ℓ] at hC
  rw [oraMixedTLow_def]
  exact oraAuxU_oraLowerBranch hR hθ hC

/-- Reparameterization identity
$S_\ell^-(\lambda) = F_\ell(V_{R,\theta}^-(\mathscr{C}_\ell(\lambda)))$ (`main.tex:2357--2360`). -/
theorem oraSumMinus_eq_oraMixedF {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) {lam : ℝ}
    (hlam : lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :
    oraSumMinus R θ d ℓ lam =
      oraMixedF R θ d ℓ (oraLowerBranch R θ (oraC R θ d ℓ lam)) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have hC := oraC_mem_Icc hK hR hθ hd le_rfl hlam
  rw [oraSumMinus_def, oraMixedF_def, oraAuxU_oraLowerBranch hR hθ hC]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [oraC_mul_ratio hd i ℓ lam]

/-- Exact equivalence between $\lambda \in [\lambda_{\mathrm{low}}, \lambda_{\mathrm{upp}}(\ell)]$
with $t = V_{R,\theta}^-(\mathscr{C}_\ell(\lambda))$ and
$t \in [t_{\ell,\mathrm{low}}, v_{\mathrm{int}}^*]$ with
$\lambda = \mathscr{U}(t) d_\ell \theta R \ln 2 / (2^R - 1)$ (`main.tex:2350--2352`). -/
theorem oraMixedTLow_mem_Icc_iff_oraLambda {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d) (t lam : ℝ) :
    (lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) ∧
        t = oraLowerBranch R θ (oraC R θ d ℓ lam)) ↔
      (t ∈ Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ) ∧
        lam = oraAuxU R θ t * d ℓ * θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have hlow_upp : oraLambdaLow R θ d ≤ oraLambdaUpp R θ d ℓ :=
    (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr hℓ
  constructor
  · rintro ⟨hlam, rfl⟩
    have hC := oraC_mem_Icc hK hR hθ hd le_rfl hlam
    have hC_low := oraC_mem_Icc hK hR hθ hd le_rfl ⟨le_rfl, hlow_upp⟩
    have hlow_le : oraMixedTLow R θ d ℓ ≤ oraLowerBranch R θ (oraC R θ d ℓ lam) := by
      rw [oraMixedTLow_def, ← oraC_oraLambdaLow hR hθ hd ℓ]
      exact (strictMonoOn_oraLowerBranch hR hθ).monotoneOn hC_low hC
        ((oraC_strictMono_lam hR hθ hd ℓ).monotone hlam.1)
    refine ⟨⟨hlow_le, (oraLowerBranch_mem_Icc hR hθ hC).2⟩, ?_⟩
    exact (oraC_eq_oraAuxU_iff hR hθ hd ℓ lam _).mp (oraAuxU_oraLowerBranch hR hθ hC).symm
  · rintro ⟨ht, hlam_eq⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (oraMixedTLow_pos hR hθ hd hℓ) ht.1
    have hU_mono := (strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ).monotoneOn
    have hC_eq : oraC R θ d ℓ lam = oraAuxU R θ t :=
      (oraC_eq_oraAuxU_iff hR hθ hd ℓ lam t).mpr hlam_eq
    have hC_low : oraC R θ d ℓ (oraLambdaLow R θ d) ≤ oraC R θ d ℓ lam := by
      rw [hC_eq, oraC_oraLambdaLow hR hθ hd ℓ, ← oraAuxU_oraMixedTLow hR hθ hd hℓ]
      exact hU_mono ⟨(oraMixedTLow_pos hR hθ hd hℓ).le, oraMixedTLow_le_oraPeakV R θ d ℓ⟩
        ⟨ht_pos.le, ht.2⟩ ht.1
    have hC_upp : oraC R θ d ℓ lam ≤ oraC R θ d ℓ (oraLambdaUpp R θ d ℓ) := by
      rw [hC_eq, oraC_oraLambdaUpp hR hθ hd ℓ, oraMaxU_eq_oraAuxU_oraPeakV hR hθ]
      exact hU_mono ⟨ht_pos.le, ht.2⟩ ⟨(oraPeakV_pos R θ).le, le_rfl⟩ ht.2
    have hsm := oraC_strictMono_lam hR hθ hd ℓ
    refine ⟨⟨hsm.le_iff_le.mp hC_low, hsm.le_iff_le.mp hC_upp⟩, ?_⟩
    rw [hC_eq]
    exact (oraLowerBranch_oraAuxU hR hθ ⟨ht_pos.le, ht.2⟩).symm

/-- Strict lower bound $F_\ell(t_{\ell,\mathrm{low}}) > 1$ for $2 \le \ell \le \ell_{\mathrm{ORA}}$
(`main.tex:2384`). -/
theorem one_lt_oraMixedF_tLow {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ0 : 0 < ℓ.1)
    (hℓ : ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d) :
    1 < oraMixedF R θ d ℓ (oraMixedTLow R θ d ℓ) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  have ht_pos : 0 < oraMixedTLow R θ d ℓ := oraMixedTLow_pos hR hθ hd hℓ
  have h0_mem : (⟨0, hK⟩ : Fin K) ∈ Finset.univ.filter (· < ℓ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hℓ0⟩
  have hterm0 :
      oraUpperBranch R θ (oraAuxU R θ (oraMixedTLow R θ d ℓ) * (d ℓ / d ⟨0, hK⟩)) = 1 := by
    rw [oraAuxU_oraMixedTLow hR hθ hd hℓ]
    have heq :
        ((2 : ℝ) ^ R * Real.exp (-θ) * d ⟨0, hK⟩ / d ℓ) * (d ℓ / d ⟨0, hK⟩) =
          (2 : ℝ) ^ R * Real.exp (-θ) := by
      field_simp [(hd.pos ℓ).ne', (hd.pos ⟨0, hK⟩).ne']
    rw [heq, oraUpperBranch_two_rpow_mul_exp_neg hR hθ]
  have hnonneg : ∀ i ∈ Finset.univ.filter (· < ℓ),
      0 ≤ oraUpperBranch R θ (oraAuxU R θ (oraMixedTLow R θ d ℓ) * (d ℓ / d i)) := fun i hi ↦ by
    have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
    have hCi : oraAuxU R θ (oraMixedTLow R θ d ℓ) * (d ℓ / d i) ∈
        Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ) := by
      rw [oraAuxU_oraMixedTLow hR hθ hd hℓ, ← oraC_oraLambdaLow hR hθ hd ℓ,
        oraC_mul_ratio hd i ℓ (oraLambdaLow R θ d)]
      exact oraC_mem_Icc hK hR hθ hd hi_lt.le
        ⟨le_rfl, (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr hℓ⟩
    exact le_trans (oraPeakV_pos R θ).le (oraUpperBranch_mem_Icc hR hθ hCi).1
  have hsum_ge : 1 ≤ ∑ i ∈ Finset.univ.filter (· < ℓ),
      oraUpperBranch R θ (oraAuxU R θ (oraMixedTLow R θ d ℓ) * (d ℓ / d i)) :=
    hterm0 ▸ Finset.single_le_sum hnonneg h0_mem
  rw [oraMixedF_def]; linarith

end MixedReparameterization

/-! ### 3. Real-analytic extension of $F_\ell$ and finiteness of $\Lambda_\ell^{\mathrm{ORA}}$ -/

section AnalyticExtensionAndFiniteness

private def oraAuxUSmooth (R θ v : ℝ) : ℝ :=
  (Real.exp (Real.log 2 * (R * v⁻¹)) / v ^ 2) *
    Real.exp (-((Real.exp (Real.log 2 * (R * v⁻¹)) - 1) / ((2 : ℝ) ^ R - 1)) * θ)

private lemma oraAuxUSmooth_eq_oraAuxU {R θ v : ℝ} (hv : 0 < v) :
    oraAuxUSmooth R θ v = oraAuxU R θ v := by
  rw [oraAuxUSmooth, oraAuxU_of_pos hv, ← Real.rpow_def_of_pos two_pos, ← div_eq_mul_inv]

private lemma analyticAt_oraAuxUSmooth {R θ v : ℝ} (hv : v ≠ 0) :
    AnalyticAt ℝ (oraAuxUSmooth R θ) v := by
  have hexp : AnalyticAt ℝ (fun y : ℝ ↦ Real.exp (Real.log 2 * (R * y⁻¹))) v :=
    (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.inv hv))).rexp'
  have hnum : AnalyticAt ℝ (fun y : ℝ ↦ Real.exp (Real.log 2 * (R * y⁻¹)) / y ^ 2) v :=
    hexp.div (analyticAt_id.pow 2) (pow_ne_zero 2 hv)
  have hden : AnalyticAt ℝ (fun y : ℝ ↦
      Real.exp (-((Real.exp (Real.log 2 * (R * y⁻¹)) - 1) / ((2 : ℝ) ^ R - 1)) * θ)) v :=
    (((hexp.sub analyticAt_const).div_const.neg).mul analyticAt_const).rexp'
  exact hnum.mul hden

private lemma hasDerivAt_oraAuxUSmooth {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hv : 0 < v) :
    HasDerivAt (oraAuxUSmooth R θ) (oraAuxUDeriv R θ v) v :=
  (hasDerivAt_oraAuxU hR hθ v).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hv) fun _ hy ↦ oraAuxUSmooth_eq_oraAuxU hy)

private lemma strictAntiOn_oraAuxUSmooth_Ici {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) :
    StrictAntiOn (oraAuxUSmooth R θ) (Ici (oraPeakV R θ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (oraPeakV R θ)) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · exact (analyticAt_oraAuxUSmooth
      (lt_of_lt_of_le (oraPeakV_pos R θ) hv).ne').continuousAt.continuousWithinAt
  · rw [interior_Ici] at hv
    have hv_pos : 0 < v := lt_trans (oraPeakV_pos R θ) hv
    rw [(hasDerivAt_oraAuxUSmooth hR hθ hv_pos).deriv]
    exact oraAuxUDeriv_neg_of_oraPeakV_lt hR hθ hθc hv

private lemma tendsto_oraAuxUSmooth_atTop (R θ : ℝ) :
    Tendsto (oraAuxUSmooth R θ) atTop (𝓝 0) := by
  have hinv : Tendsto (fun v : ℝ ↦ Real.log 2 * (R * v⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul R).const_mul (Real.log 2)
  have hexp1 : Tendsto (fun v : ℝ ↦ Real.exp (Real.log 2 * (R * v⁻¹))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hinv
  have hsq : Tendsto (fun v : ℝ ↦ (v ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hfirst : Tendsto (fun v : ℝ ↦ Real.exp (Real.log 2 * (R * v⁻¹)) / v ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hexp1.mul hsq
  have hexp_arg : Tendsto (fun v : ℝ ↦
      -((Real.exp (Real.log 2 * (R * v⁻¹)) - 1) / ((2 : ℝ) ^ R - 1)) * θ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun v : ℝ ↦
        (Real.exp (Real.log 2 * (R * v⁻¹)) - 1) / ((2 : ℝ) ^ R - 1)) atTop (𝓝 0) := by
      simpa using (hexp1.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const ((2 : ℝ) ^ R - 1)
    simpa using hsub.neg.mul (tendsto_const_nhds (x := θ))
  have hsecond : Tendsto (fun v : ℝ ↦
      Real.exp (-((Real.exp (Real.log 2 * (R * v⁻¹)) - 1) / ((2 : ℝ) ^ R - 1)) * θ))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hexp_arg
  have heq : oraAuxUSmooth R θ = fun v : ℝ ↦
      (Real.exp (Real.log 2 * (R * v⁻¹)) / v ^ 2) *
        Real.exp (-((Real.exp (Real.log 2 * (R * v⁻¹)) - 1) / ((2 : ℝ) ^ R - 1)) * θ) := rfl
  rw [heq]
  simpa only [mul_one] using hfirst.mul hsecond

private lemma exists_oraUpperExt {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Ioo 0 (oraMaxU R θ)) :
    ∃ v : ℝ, oraPeakV R θ < v ∧ oraAuxUSmooth R θ v = C := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_oraAuxUSmooth_atTop R θ).eventually (Iio_mem_nhds hC.1))
  set M := max M₀ (oraPeakV R θ + 1)
  have hpeak_lt_M : oraPeakV R θ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hM_lt : oraAuxUSmooth R θ M < C := hM₀ M (le_max_left _ _)
  have hpeak_eq : oraAuxUSmooth R θ (oraPeakV R θ) = oraMaxU R θ := by
    rw [oraAuxUSmooth_eq_oraAuxU (oraPeakV_pos R θ), oraMaxU_eq_oraAuxU_oraPeakV hR hθ]
  have hcont : ContinuousOn (oraAuxUSmooth R θ) (Icc (oraPeakV R θ) M) := fun v hv ↦
    (analyticAt_oraAuxUSmooth
      (lt_of_lt_of_le (oraPeakV_pos R θ) hv.1).ne').continuousAt.continuousWithinAt
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' hpeak_lt_M.le hcont
    ⟨hM_lt.le, hpeak_eq ▸ hC.2.le⟩
  refine ⟨v, lt_of_le_of_ne hv_mem.1 fun heq ↦ ?_, hv_eq⟩
  rw [← heq, hpeak_eq] at hv_eq; linarith [hC.2]

private def oraUpperExt (R θ C : ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < θ ∧ C ∈ Ioo 0 (oraMaxU R θ) then
    (exists_oraUpperExt h.1 h.2.1 h.2.2).choose
  else 1

private lemma oraUpperExt_spec {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Ioo 0 (oraMaxU R θ)) :
    oraPeakV R θ < oraUpperExt R θ C ∧ oraAuxUSmooth R θ (oraUpperExt R θ C) = C := by
  rw [oraUpperExt, dite_eq_left_of_eq_true (eq_true ⟨hR, hθ, hC⟩)]
  exact (exists_oraUpperExt hR hθ hC).choose_spec

private lemma oraUpperExt_eq_oraUpperBranch {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) (hC : C ∈ Ico ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) :
    oraUpperExt R θ C = oraUpperBranch R θ C := by
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) hC.1
  obtain ⟨hv_gt, hv_eq⟩ := oraUpperExt_spec hR hθ ⟨hC_pos, hC.2⟩
  set v := oraUpperExt R θ C
  have hv_le1 : v ≤ 1 := by
    by_contra hlt; push Not at hlt
    have hsm := strictAntiOn_oraAuxUSmooth_Ici hR hθ hθc
      (le_trans (oraPeakV_le_one R θ) le_rfl) hv_gt.le hlt
    rw [oraAuxUSmooth_eq_oraAuxU zero_lt_one, oraAuxU_one hR θ, hv_eq] at hsm
    linarith [hC.1]
  rw [← hv_eq, oraAuxUSmooth_eq_oraAuxU (lt_trans (oraPeakV_pos R θ) hv_gt)]
  exact (oraUpperBranch_oraAuxU hR hθ ⟨hv_gt.le, hv_le1⟩).symm

private lemma analyticAt_oraUpperExt {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) (hC : C ∈ Ioo 0 (oraMaxU R θ)) :
    AnalyticAt ℝ (oraUpperExt R θ) C := by
  obtain ⟨hv_gt, hv_eq⟩ := oraUpperExt_spec hR hθ hC
  set v := oraUpperExt R θ C
  have hv_pos : 0 < v := lt_trans (oraPeakV_pos R θ) hv_gt
  have hf : AnalyticAt ℝ (oraAuxUSmooth R θ) v := analyticAt_oraAuxUSmooth hv_pos.ne'
  have hf' : deriv (oraAuxUSmooth R θ) v ≠ 0 := by
    rw [(hasDerivAt_oraAuxUSmooth hR hθ hv_pos).deriv]
    exact (oraAuxUDeriv_neg_of_oraPeakV_lt hR hθ hθc hv_gt).ne
  have hloc := hf.analyticAt_localInverse hf'
  have hsd := hf.hasStrictDerivAt
  have heq : oraUpperExt R θ =ᶠ[𝓝 C] hsd.localInverse _ _ _ hf' := by
    have h1 : ∀ᶠ y in 𝓝 C, oraAuxUSmooth R θ (hsd.localInverse _ _ _ hf' y) = y := by
      simpa [hv_eq] using hsd.eventually_right_inverse (f' := deriv (oraAuxUSmooth R θ) v) hf'
    have h2 : ∀ᶠ y in 𝓝 C, oraPeakV R θ < hsd.localInverse _ _ _ hf' y := by
      have ht : Tendsto (hsd.localInverse _ _ _ hf') (𝓝 C) (𝓝 v) := by
        have ht0 := hloc.continuousAt.tendsto
        rw [(hsd.eventually_left_inverse hf').self_of_nhds, hv_eq] at ht0
        exact ht0
      exact ht.eventually (Ioi_mem_nhds hv_gt)
    have h3 : ∀ᶠ y in 𝓝 C, y ∈ Ioo 0 (oraMaxU R θ) := isOpen_Ioo.mem_nhds hC
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    obtain ⟨hy_ext_gt, hy_ext_eq⟩ := oraUpperExt_spec hR hθ hy3
    exact (strictAntiOn_oraAuxUSmooth_Ici hR hθ hθc).injOn
      hy_ext_gt.le hy2.le (hy_ext_eq.trans hy1.symm)
  rw [hv_eq] at hloc
  exact hloc.congr heq.symm

private lemma exists_Ioo_subset_of_isOpen {c d : ℝ} {U : Set ℝ} (hcd : c ≤ d)
    (hU : IsOpen U) (hsub : Icc c d ⊆ U) : ∃ a b : ℝ, Icc c d ⊆ Ioo a b ∧ Ioo a b ⊆ U := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hU c (hsub ⟨le_rfl, hcd⟩)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hU d (hsub ⟨hcd, le_rfl⟩)
  refine ⟨c - δ₁, d + δ₂, fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx ↦ ?_⟩
  rcases le_or_gt x c with hxc | hcx
  · exact hδ₁ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [hx.1])
  · rcases le_or_gt x d with hxd | hdx
    · exact hsub ⟨hcx.le, hxd⟩
    · exact hδ₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [hx.2])

private lemma analyticAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) t) :
    AnalyticAt ℝ (fun y : ℝ ↦ ∑ i ∈ s, f i y) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | @insert a s ha ih =>
    have heq : (fun y : ℝ ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Real-analytic extension of $F_\ell$ to an open interval $(a, b) \supseteq
[t_{\ell,\mathrm{low}}, v_{\mathrm{int}}^*]$ (`main.tex:1487`, `2381`). -/
theorem exists_analyticOnNhd_oraMixedF {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d) :
    ∃ a b : ℝ, ∃ Fext : ℝ → ℝ,
      Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ) ⊆ Ioo a b ∧
      AnalyticOnNhd ℝ Fext (Ioo a b) ∧
      EqOn Fext (oraMixedF R θ d ℓ) (Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ)) := by
  by_cases h0 : ℓ.1 = 0
  · refine ⟨oraMixedTLow R θ d ℓ - 1, oraPeakV R θ + 1, id,
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun t _ ↦ analyticAt_id, fun t _ ↦ ?_⟩
    have hfilt : Finset.univ.filter (· < ℓ) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def]; omega
    simp [oraMixedF_def, hfilt]
  · have hθc : θ < oraCriticalTheta R := by
      by_contra hge; push Not at hge
      have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
      rw [oraMaxActiveLayers_eq_one_of_ge hK hR hθ hge hd] at hℓ
      omega
    have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
    let U : Set ℝ := Ioi 0 ∩ ⋂ i ∈ Finset.univ.filter (· < ℓ),
      {t : ℝ | oraAuxU R θ t * (d ℓ / d i) ∈ Ioo 0 (oraMaxU R θ)}
    have hU_open : IsOpen U :=
      isOpen_Ioi.inter (isOpen_biInter_finset fun _ _ ↦
        isOpen_Ioo.preimage ((continuous_oraAuxU hR hθ).mul continuous_const))
    have htLow_pos := oraMixedTLow_pos hR hθ hd hℓ
    have hsub_U : Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ) ⊆ U := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le htLow_pos ht.1
      refine ⟨ht_pos, mem_iInter₂.mpr fun i hi ↦ ?_⟩
      have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
      have hrat_lt : d ℓ / d i < 1 := (div_lt_one (hd.pos i)).mpr (hd.strictAnti hi_lt)
      have hU_le : oraAuxU R θ t ≤ oraMaxU R θ :=
        oraAuxU_le_oraMaxU hR hθ ⟨ht_pos.le, ht.2.trans (oraPeakV_le_one R θ)⟩
      have hU_pos : 0 < oraAuxU R θ t := oraAuxU_pos ht_pos
      exact ⟨mul_pos hU_pos (div_pos (hd.pos ℓ) (hd.pos i)),
        by nlinarith [oraMaxU_pos hR hθ]⟩
    obtain ⟨a, b, hab_sub, hab_U⟩ := exists_Ioo_subset_of_isOpen
      (oraMixedTLow_le_oraPeakV R θ d ℓ) hU_open hsub_U
    let Fext : ℝ → ℝ := fun t ↦ t + ∑ i ∈ Finset.univ.filter (· < ℓ),
      oraUpperExt R θ (oraAuxUSmooth R θ t * (d ℓ / d i))
    refine ⟨a, b, Fext, hab_sub, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have htU := hab_U ht
      have ht_pos : 0 < t := htU.1
      have hterms := mem_iInter₂.mp htU.2
      have hsum_ana : AnalyticAt ℝ (fun y : ℝ ↦ ∑ i ∈ Finset.univ.filter (· < ℓ),
          oraUpperExt R θ (oraAuxUSmooth R θ y * (d ℓ / d i))) t := by
        refine analyticAt_sum_finset (Finset.univ.filter (· < ℓ)) fun i hi ↦ ?_
        have hi_mem : oraAuxUSmooth R θ t * (d ℓ / d i) ∈ Ioo 0 (oraMaxU R θ) := by
          rw [oraAuxUSmooth_eq_oraAuxU ht_pos]; exact hterms i hi
        have harg : AnalyticAt ℝ (fun y : ℝ ↦ oraAuxUSmooth R θ y * (d ℓ / d i)) t :=
          (analyticAt_oraAuxUSmooth (R := R) (θ := θ) ht_pos.ne').mul analyticAt_const
        exact (analyticAt_oraUpperExt hR hθ hθc hi_mem).comp_of_eq harg rfl
      exact analyticAt_id.add hsum_ana
    · have ht_pos : 0 < t := lt_of_lt_of_le htLow_pos ht.1
      rw [oraMixedF_def]; dsimp only [Fext]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
      have hU_mono := (strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ).monotoneOn
      have hlow_le : (2 : ℝ) ^ R * Real.exp (-θ) ≤ oraAuxU R θ t * (d ℓ / d i) := by
        have hlow_t : oraAuxU R θ (oraMixedTLow R θ d ℓ) ≤ oraAuxU R θ t :=
          hU_mono ⟨htLow_pos.le, oraMixedTLow_le_oraPeakV R θ d ℓ⟩ ⟨ht_pos.le, ht.2⟩ ht.1
        have h1 : (2 : ℝ) ^ R * Real.exp (-θ) * (d ⟨0, hK⟩ / d i) ≤
            oraAuxU R θ t * (d ℓ / d i) := by
          calc (2 : ℝ) ^ R * Real.exp (-θ) * (d ⟨0, hK⟩ / d i)
              = oraAuxU R θ (oraMixedTLow R θ d ℓ) * (d ℓ / d i) := by
                rw [oraAuxU_oraMixedTLow hR hθ hd hℓ]
                field_simp [(hd.pos ℓ).ne', (hd.pos i).ne']
            _ ≤ oraAuxU R θ t * (d ℓ / d i) :=
                mul_le_mul_of_nonneg_right hlow_t (div_pos (hd.pos ℓ) (hd.pos i)).le
        have h0i : 1 ≤ d ⟨0, hK⟩ / d i :=
          (one_le_div (hd.pos i)).mpr (hd.strictAnti.antitone (Fin.le_def.mpr (Nat.zero_le i.1)))
        have hexp : 0 < (2 : ℝ) ^ R * Real.exp (-θ) := by positivity
        nlinarith
      have hupp_lt : oraAuxU R θ t * (d ℓ / d i) < oraMaxU R θ := by
        have hU_le : oraAuxU R θ t ≤ oraMaxU R θ :=
          oraAuxU_le_oraMaxU hR hθ ⟨ht_pos.le, ht.2.trans (oraPeakV_le_one R θ)⟩
        have hrat_lt : d ℓ / d i < 1 := (div_lt_one (hd.pos i)).mpr (hd.strictAnti hi_lt)
        nlinarith [oraAuxU_pos (R := R) (θ := θ) ht_pos]
      rw [oraAuxUSmooth_eq_oraAuxU ht_pos,
        oraUpperExt_eq_oraUpperBranch hR hθ hθc ⟨hlow_le, hupp_lt⟩]

private lemma oraUpperBranch_nonneg (R θ C : ℝ) : 0 ≤ oraUpperBranch R θ C := by
  by_cases h : 0 < R ∧ 0 < θ ∧ C ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)
  · have heq : oraUpperBranch R θ C = (exists_oraUpperBranch h.1 h.2.1 h.2.2).choose :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [heq]
    exact le_trans (oraPeakV_pos R θ).le (exists_oraUpperBranch h.1 h.2.1 h.2.2).choose_spec.1.1
  · have heq : oraUpperBranch R θ C = 1 := dite_eq_right_iff.mpr fun h' ↦ absurd h' h
    rw [heq]
    exact zero_le_one

private lemma oraUpperBranch_eq_one_of_lt {R θ C : ℝ} (hC : C < (2 : ℝ) ^ R * Real.exp (-θ)) :
    oraUpperBranch R θ C = 1 :=
  dite_eq_right_iff.mpr fun h ↦ absurd hC (not_lt.mpr h.2.2.1)

/-- Finiteness of the filtered mixed-branch multiplier set $\Lambda_\ell^{\mathrm{ORA}}$
(`main.tex:1487`, `2386`). -/
theorem finite_oraMixedLambdaSet {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    (oraMixedLambdaSet R θ d ℓ).Finite := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  by_cases h0 : ℓ.1 = 0
  · have hfilt : Finset.univ.filter (· < ℓ) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def]; omega
    refine (Set.finite_singleton
      (oraAuxU R θ 1 * d ℓ * θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1))).subset ?_
    rintro lam hlam
    obtain ⟨t, _, htF, _, rfl⟩ := (mem_oraMixedLambdaSet_iff R θ d ℓ lam).mp hlam
    rw [oraMixedF_def, hfilt, Finset.sum_empty, add_zero] at htF
    simp [htF]
  · have hℓ0 : 0 < ℓ.1 := Nat.pos_of_ne_zero h0
    by_cases hℓ : ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d
    · set S : Set ℝ := {t ∈ Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ) | oraMixedF R θ d ℓ t = 1}
      have hS_fin : S.Finite := by
        by_contra hinf
        have hinf' : S.Infinite := hinf
        obtain ⟨z₀, hz₀_mem, hz₀_acc⟩ :=
          hinf'.exists_accPt_of_subset_isCompact isCompact_Icc fun _ h ↦ h.1
        obtain ⟨a, b, Fext, hab_sub, hF_ana, hF_eq⟩ :=
          exists_analyticOnNhd_oraMixedF hR hθ hd hℓ
        have hg_ana : AnalyticOnNhd ℝ (fun t ↦ Fext t - 1) (Ioo a b) :=
          fun t ht ↦ (hF_ana t ht).sub analyticAt_const
        have hfreq : ∃ᶠ t in 𝓝[≠] z₀, Fext t - 1 = 0 := by
          have h1 : ∃ᶠ t in 𝓝[≠] z₀, t ∈ S := accPt_iff_frequently_nhdsNE.mp hz₀_acc
          exact h1.mono fun t ht ↦ by rw [hF_eq ht.1, ht.2, sub_self]
        have hzero : EqOn (fun t ↦ Fext t - 1) 0 (Ioo a b) :=
          hg_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo
            (hab_sub hz₀_mem) hfreq
        have hmem_tLow : oraMixedTLow R θ d ℓ ∈ Icc (oraMixedTLow R θ d ℓ) (oraPeakV R θ) :=
          ⟨le_rfl, oraMixedTLow_le_oraPeakV R θ d ℓ⟩
        have htLow_zero := hzero (hab_sub hmem_tLow)
        change Fext (oraMixedTLow R θ d ℓ) - 1 = 0 at htLow_zero
        rw [hF_eq hmem_tLow, sub_eq_zero] at htLow_zero
        linarith [one_lt_oraMixedF_tLow hR hθ hd hℓ0 hℓ]
      refine (hS_fin.image
        (fun t ↦ oraAuxU R θ t * d ℓ * θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1))).subset ?_
      rintro lam hlam
      obtain ⟨t, ht, htF, _, rfl⟩ := (mem_oraMixedLambdaSet_iff R θ d ℓ lam).mp hlam
      exact ⟨t, ⟨ht, htF⟩, rfl⟩
    · refine (Set.finite_singleton (0 : ℝ)).subset ?_
      rintro lam hlam
      obtain ⟨t, ht, htF, _, rfl⟩ := (mem_oraMixedLambdaSet_iff R θ d ℓ lam).mp hlam
      have hnot_le : d ℓ < ((2 : ℝ) ^ R * Real.exp (-θ) / oraMaxU R θ) * d ⟨0, hK⟩ := by
        by_contra hge; push Not at hge
        exact hℓ ((le_oraMaxActiveLayers_iff hd ℓ).mpr hge)
      have ht_nonpos : t ≤ 0 := by
        by_contra ht_pos; push Not at ht_pos
        have hU_le : oraAuxU R θ t ≤ oraMaxU R θ :=
          oraAuxU_le_oraMaxU hR hθ ⟨ht_pos.le, ht.2.trans (oraPeakV_le_one R θ)⟩
        have hm := oraMaxU_pos hR hθ
        have harg_lt : oraAuxU R θ t * (d ℓ / d ⟨0, hK⟩) < (2 : ℝ) ^ R * Real.exp (-θ) := by
          calc oraAuxU R θ t * (d ℓ / d ⟨0, hK⟩)
              ≤ oraMaxU R θ * (d ℓ / d ⟨0, hK⟩) :=
                mul_le_mul_of_nonneg_right hU_le (div_pos (hd.pos ℓ) (hd.pos ⟨0, hK⟩)).le
            _ < oraMaxU R θ * (((2 : ℝ) ^ R * Real.exp (-θ) / oraMaxU R θ) *
                d ⟨0, hK⟩ / d ⟨0, hK⟩) := by
                refine mul_lt_mul_of_pos_left ?_ hm
                exact div_lt_div_of_pos_right hnot_le (hd.pos ⟨0, hK⟩)
            _ = (2 : ℝ) ^ R * Real.exp (-θ) := by
                field_simp [hm.ne', (hd.pos ⟨0, hK⟩).ne']
        have hterm0 :
            oraUpperBranch R θ (oraAuxU R θ t * (d ℓ / d ⟨0, hK⟩)) = 1 :=
          oraUpperBranch_eq_one_of_lt harg_lt
        have h0_mem : (⟨0, hK⟩ : Fin K) ∈ Finset.univ.filter (· < ℓ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hℓ0⟩
        have hsum_ge : 1 ≤ ∑ i ∈ Finset.univ.filter (· < ℓ),
            oraUpperBranch R θ (oraAuxU R θ t * (d ℓ / d i)) :=
          hterm0 ▸ Finset.single_le_sum
            (fun i _ ↦ oraUpperBranch_nonneg R θ (oraAuxU R θ t * (d ℓ / d i))) h0_mem
        rw [oraMixedF_def] at htF; linarith
      simp [oraAuxU_of_nonpos ht_nonpos]

end AnalyticExtensionAndFiniteness

/-! ### 4. Second-order necessary condition and v2 Algorithm 4 (`main.tex:1490--1560`) -/

section SecondOrderAndAlgorithm3V2

private lemma oraCandMinus_lt {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) {i ℓ : Fin K} (lam : ℝ)
    (hi : i < ℓ) : oraCandMinus R θ d ℓ lam i = oraUpperBranch R θ (oraC R θ d i lam) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma oraCandMinus_self {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    oraCandMinus R θ d ℓ lam ℓ = oraLowerBranch R θ (oraC R θ d ℓ lam) :=
  (ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl ℓ)).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)

private lemma oraCandMinus_gt {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) {i ℓ : Fin K} (lam : ℝ)
    (hi : ¬ i ≤ ℓ) : oraCandMinus R θ d ℓ lam i = 0 :=
  (ite_eq_right_iff.mpr fun h ↦ absurd h.le hi).trans
    (ite_eq_right_iff.mpr fun h ↦ absurd h.le hi)

private lemma oraCandPlus_le {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) {i ℓ : Fin K} (lam : ℝ)
    (hi : i ≤ ℓ) : oraCandPlus R θ d ℓ lam i = oraUpperBranch R θ (oraC R θ d i lam) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma oraCandPlus_gt {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) {i ℓ : Fin K} (lam : ℝ)
    (hi : ¬ i ≤ ℓ) : oraCandPlus R θ d ℓ lam i = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

private lemma secondDeriv_nonpos_of_isLocalMax {φ φ' : ℝ → ℝ} {φ'' : ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : HasDerivAt φ' φ'' 0) (hφ'0 : φ' 0 = 0)
    (hmax : ∀ᶠ ε in 𝓝 (0 : ℝ), φ ε ≤ φ 0) : φ'' ≤ 0 := by
  by_contra hlt; push Not at hlt
  have hslope : Tendsto (slope φ' 0) (𝓝[>] 0) (𝓝 φ'') :=
    (hasDerivAt_iff_tendsto_slope.mp hφ').mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  have hpos_deriv : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ' t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with t hst ht
    rw [slope_def_field, sub_zero, hφ'0, sub_zero, div_pos_iff_of_pos_right ht] at hst
    exact hst
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpos_deriv)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hmax
  set δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hδ_le : φ δ ≤ φ 0 := hδ₂ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _))
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hδ_pos
    (fun z _ ↦ (hφ z).continuousAt.continuousWithinAt) fun z _ ↦ hφ z
  have hc_pos : 0 < φ' c := hδ₁ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    have hδ_lt : δ < δ₁ :=
      lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
    exact hc.2.trans hδ_lt) hc.1
  rw [sub_zero] at hslope_eq
  have hdiff_pos : 0 < φ δ - φ 0 := by
    rw [hslope_eq] at hc_pos
    exact (div_pos_iff_of_pos_right hδ_pos).mp hc_pos
  linarith

/-- Second-order necessary condition (`main.tex:2403--2438`): any mixed-branch KKT candidate
$\vec{v}^-(\lambda)$ that is a local maximizer of $T$ on $\Delta^{K-1}$ satisfies
$F_\ell'(t) \ge 0$ at $t = V_{R,\theta}^-(\mathscr{C}_\ell(\lambda))$, hence
$\lambda \in \Lambda_\ell^{\mathrm{ORA}}$. -/
theorem mem_oraMixedLambdaSet_of_isLocalMaxOn {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ0 : 0 < ℓ.1) (hℓ : ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d) {lam : ℝ}
    (hlam : lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ))
    (hsum : oraSumMinus R θ d ℓ lam = 1)
    (hloc : ∀ᶠ w in 𝓝 (oraCandMinus R θ d ℓ lam), w ∈ probSimplex K →
      oraAsympObj R θ d w ≤ oraAsympObj R θ d (oraCandMinus R θ d ℓ lam)) :
    0 ≤ oraMixedFDeriv R θ d ℓ (oraLowerBranch R θ (oraC R θ d ℓ lam)) ∧
      lam ∈ oraMixedLambdaSet R θ d ℓ := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  set v : Fin K → ℝ := oraCandMinus R θ d ℓ lam
  set t : ℝ := oraLowerBranch R θ (oraC R θ d ℓ lam)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (oraLambdaLow_pos hK hR hθ hd) hlam.1
  have hCi : ∀ i : Fin K, i ≤ ℓ →
      oraC R θ d i lam ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ) :=
    fun i hi ↦ oraC_mem_Icc hK hR hθ hd hi hlam
  have ht_pos : 0 < t := oraLowerBranch_pos_of_pos hR hθ
    (lt_of_lt_of_le (by positivity) (hCi ℓ le_rfl).1) (hCi ℓ le_rfl).2
  have hv_lt : ∀ i : Fin K, i < ℓ → oraPeakV R θ < v i := fun i hi ↦ by
    have hCi_lt : oraC R θ d i lam < oraMaxU R θ :=
      lt_of_lt_of_le (oraC_strictMono_index hR hθ hlam_pos hd hi) (hCi ℓ le_rfl).2
    have hsm := strictAntiOn_oraUpperBranch hR hθ (hCi i hi.le)
      ⟨two_rpow_mul_exp_neg_le_oraMaxU hR hθ, le_rfl⟩ hCi_lt
    rw [oraUpperBranch_oraMaxU hR hθ] at hsm
    rwa [show v i = oraUpperBranch R θ (oraC R θ d i lam) from oraCandMinus_lt R θ d lam hi]
  have hv_pos : ∀ i : Fin K, i ≤ ℓ → 0 < v i := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rwa [show v i = t from oraCandMinus_self R θ d i lam]
    · exact lt_trans (oraPeakV_pos R θ) (hv_lt i hlt)
  have hv_zero : ∀ i : Fin K, ¬ i ≤ ℓ → v i = 0 := fun i hi ↦
    oraCandMinus_gt R θ d lam hi
  have hv_auxU : ∀ i : Fin K, i ≤ ℓ → oraAuxU R θ (v i) = oraC R θ d i lam := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [show v i = t from oraCandMinus_self R θ d i lam]
      exact oraAuxU_oraLowerBranch hR hθ (hCi i le_rfl)
    · rw [show v i = oraUpperBranch R θ (oraC R θ d i lam) from oraCandMinus_lt R θ d lam hlt]
      exact oraAuxU_oraUpperBranch hR hθ (hCi i hi)
  have hv_deriv : ∀ i : Fin K, i ≤ ℓ → oraLayerGainDeriv R θ (v i) * d i = lam := fun i hi ↦ by
    rw [oraLayerGainDeriv_eq_mul_oraAuxU, hv_auxU i hi, oraC_def]
    have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hden, hlog, hR.ne', hθ.ne', (hd.pos i).ne']
  have hv_upper : ∀ i : Fin K, i < ℓ →
      v i = oraUpperBranch R θ (oraAuxU R θ t * (d ℓ / d i)) := fun i hi ↦ by
    have hv_eq : v i = oraUpperBranch R θ (oraC R θ d i lam) := oraCandMinus_lt R θ d lam hi
    rw [hv_eq, ← oraC_mul_ratio hd i ℓ lam, oraAuxU_oraLowerBranch hR hθ (hCi ℓ le_rfl)]
  have hv_sum : ∑ i : Fin K, v i = 1 := (sum_oraCandMinus R θ d ℓ lam).trans hsum
  let b : Fin K → ℝ := fun i ↦ -oraAuxUDeriv R θ (v i) * d i
  have hb_pos : ∀ i : Fin K, i < ℓ → 0 < b i := fun i hi ↦
    mul_pos (neg_pos.mpr (oraAuxUDeriv_neg_of_oraPeakV_lt hR hθ hθc (hv_lt i hi))) (hd.pos i)
  let S : ℝ := ∑ i ∈ Finset.univ.filter (· < ℓ), (1 / b i)
  have h0_mem : (⟨0, hK⟩ : Fin K) ∈ Finset.univ.filter (· < ℓ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hℓ0⟩
  have hS_pos : 0 < S := Finset.sum_pos
    (fun i hi ↦ one_div_pos.mpr (hb_pos i (Finset.mem_filter.mp hi).2)) ⟨⟨0, hK⟩, h0_mem⟩
  let w : Fin K → ℝ := fun i ↦ if i < ℓ then 1 / b i else if i = ℓ then -S else 0
  have hw_supp : ∀ i : Fin K, ¬ i ≤ ℓ → w i = 0 := fun i hi ↦ by
    have h1 : ¬ i < ℓ := fun h ↦ hi h.le
    have h2 : i ≠ ℓ := fun h ↦ hi h.le
    simp [w, h1, h2]
  have hw_sum : ∑ i : Fin K, w i = 0 := by
    have hmem : ℓ ∉ Finset.univ.filter (· < ℓ) := by simp
    have hset : insert ℓ (Finset.univ.filter (· < ℓ)) = Finset.univ.filter (· ≤ ℓ) := by
      ext i; simp [le_iff_eq_or_lt, eq_comm]
    calc ∑ i : Fin K, w i
        = ∑ i ∈ Finset.univ.filter (· ≤ ℓ), w i := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ≤ ℓ
          · simp [hi]
          · simp [hi, hw_supp i hi]
      _ = ∑ i ∈ insert ℓ (Finset.univ.filter (· < ℓ)), w i := by rw [hset]
      _ = w ℓ + ∑ i ∈ Finset.univ.filter (· < ℓ), w i := Finset.sum_insert hmem
      _ = -S + S := by
          congr 1
          · simp [w]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [w, (Finset.mem_filter.mp hi).2]
      _ = 0 := neg_add_cancel S
  let φ : ℝ → ℝ := fun ε ↦ oraAsympObj R θ d (fun i ↦ v i + ε * w i)
  let φ' : ℝ → ℝ := fun ε ↦ ∑ i : Fin K, oraLayerGainDeriv R θ (v i + ε * w i) * w i * d i
  let φ'' : ℝ := ∑ i : Fin K, oraLayerGainSecondDeriv R θ (v i) * w i ^ 2 * d i
  have hφ : ∀ ε : ℝ, HasDerivAt φ (φ' ε) ε := fun ε ↦ by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun x : ℝ ↦ oraLayerGain R θ (v i + x * w i) * d i)
          (oraLayerGainDeriv R θ (v i + ε * w i) * w i * d i) ε := fun i _ ↦ by
      have hin : HasDerivAt (fun x : ℝ ↦ v i + x * w i) (w i) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (w i)).const_add (v i)
      exact ((hasDerivAt_oraLayerGain hR hθ (v i + ε * w i)).comp ε hin).mul_const (d i)
    simpa [φ, φ', oraAsympObj_def] using HasDerivAt.fun_sum hterm
  have hφ' : HasDerivAt φ' φ'' 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun x : ℝ ↦ oraLayerGainDeriv R θ (v i + x * w i) * w i * d i)
          (oraLayerGainSecondDeriv R θ (v i) * w i ^ 2 * d i) 0 := fun i _ ↦ by
      have hin : HasDerivAt (fun x : ℝ ↦ v i + x * w i) (w i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (v i)
      have hc := (hasDerivAt_oraLayerGainDeriv hR hθ (v i + 0 * w i)).comp (0 : ℝ) hin
      rw [zero_mul, add_zero] at hc
      have hm := (hc.mul_const (w i)).mul_const (d i)
      refine hm.congr_deriv ?_; ring
    simpa [φ', φ''] using HasDerivAt.fun_sum hterm
  have hφ'0 : φ' 0 = 0 := by
    simp only [φ', zero_mul, add_zero]
    calc ∑ i : Fin K, oraLayerGainDeriv R θ (v i) * w i * d i
        = ∑ i : Fin K, lam * w i := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i ≤ ℓ
          · rw [← hv_deriv i hi]; ring
          · rw [hw_supp i hi]; ring
      _ = lam * ∑ i : Fin K, w i := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hw_sum, mul_zero]
  have hmax : ∀ᶠ ε in 𝓝 (0 : ℝ), φ ε ≤ φ 0 := by
    have hcont_coord : ∀ i : Fin K, Continuous (fun ε : ℝ ↦ v i + ε * w i) :=
      fun i ↦ continuous_const.add (continuous_id.mul continuous_const)
    have htend_coord : ∀ i : Fin K, Tendsto (fun ε : ℝ ↦ v i + ε * w i) (𝓝 (0 : ℝ)) (𝓝 (v i)) :=
      fun i ↦ by simpa only [zero_mul, add_zero] using (hcont_coord i).tendsto (0 : ℝ)
    have hcont_pert : Tendsto (fun ε : ℝ ↦ fun i : Fin K ↦ v i + ε * w i) (𝓝 0) (𝓝 v) :=
      tendsto_pi_nhds.mpr htend_coord
    have hnn_pert : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin K, 0 ≤ v i + ε * w i :=
      Filter.eventually_all.mpr fun i ↦ by
        by_cases hi : i ≤ ℓ
        · exact ((htend_coord i).eventually (Ioi_mem_nhds (hv_pos i hi))).mono fun _ h ↦ h.le
        · exact Eventually.of_forall fun ε ↦ by rw [hv_zero i hi, hw_supp i hi, mul_zero, add_zero]
    filter_upwards [hcont_pert.eventually hloc, hnn_pert] with ε hle hnn
    have hmem_simp : (fun i : Fin K ↦ v i + ε * w i) ∈ probSimplex K :=
      mem_probSimplex_iff.mpr ⟨hnn, by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_zero, add_zero, hv_sum]⟩
    simpa [φ] using hle hmem_simp
  have hφ''_le : φ'' ≤ 0 := secondDeriv_nonpos_of_isLocalMax hφ hφ' hφ'0 hmax
  set c : ℝ := θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos hθ hR) (Real.log_pos (by norm_num)))
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR))
  have hsum_le : ∑ i ∈ Finset.univ.filter (· ≤ ℓ), oraAuxUDeriv R θ (v i) * w i ^ 2 * d i ≤ 0 := by
    have h1 : c * ∑ i : Fin K, oraAuxUDeriv R θ (v i) * w i ^ 2 * d i ≤ 0 := by
      calc c * ∑ i : Fin K, oraAuxUDeriv R θ (v i) * w i ^ 2 * d i
          = ∑ i : Fin K, c * (oraAuxUDeriv R θ (v i) * w i ^ 2 * d i) := Finset.mul_sum _ _ _
        _ = φ'' := Finset.sum_congr rfl fun i _ ↦ by
            rw [oraLayerGainSecondDeriv_eq_mul_oraAuxUDeriv]; ring
        _ ≤ 0 := hφ''_le
    have h3 : ∑ i : Fin K, oraAuxUDeriv R θ (v i) * w i ^ 2 * d i =
        ∑ i ∈ Finset.univ.filter (· ≤ ℓ), oraAuxUDeriv R θ (v i) * w i ^ 2 * d i := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ≤ ℓ
      · simp [hi]
      · simp [hi, hw_supp i hi]
    exact h3 ▸ nonpos_of_mul_nonpos_right h1 hc_pos
  have hmem_ℓ : ℓ ∉ Finset.univ.filter (· < ℓ) := by simp
  have hset_le : insert ℓ (Finset.univ.filter (· < ℓ)) = Finset.univ.filter (· ≤ ℓ) := by
    ext i; simp [le_iff_eq_or_lt, eq_comm]
  have hsplit : d ℓ * oraAuxUDeriv R θ t * S ^ 2 - S ≤ 0 := by
    rw [← hset_le, Finset.sum_insert hmem_ℓ] at hsum_le
    have hℓ_term : oraAuxUDeriv R θ (v ℓ) * w ℓ ^ 2 * d ℓ =
        d ℓ * oraAuxUDeriv R θ t * S ^ 2 := by
      have hvℓ : v ℓ = t := oraCandMinus_self R θ d ℓ lam
      have hwℓ : w ℓ = -S := by simp [w]
      rw [hvℓ, hwℓ]; ring
    have hlt_sum : ∑ i ∈ Finset.univ.filter (· < ℓ), oraAuxUDeriv R θ (v i) * w i ^ 2 * d i =
        -S := by
      change _ = - ∑ i ∈ Finset.univ.filter (· < ℓ), (1 / b i)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
      have hbne : b i ≠ 0 := (hb_pos i hi_lt).ne'
      have hwi : w i = 1 / b i := by simp [w, hi_lt]
      rw [hwi]; dsimp only [b] at hbne ⊢; field_simp [hbne]
    linarith
  have hF'_nonneg : 0 ≤ oraMixedFDeriv R θ d ℓ t := by
    have h1 : d ℓ * oraAuxUDeriv R θ t * S ≤ 1 := by
      have hsub : (d ℓ * oraAuxUDeriv R θ t * S - 1) * S ≤ 0 := by linarith
      have hle : d ℓ * oraAuxUDeriv R θ t * S - 1 ≤ 0 := nonpos_of_mul_nonpos_left hsub hS_pos
      linarith
    have hS_eq : -S = ∑ i ∈ Finset.univ.filter (· < ℓ),
        1 / (d i * oraAuxUDeriv R θ (oraUpperBranch R θ (oraAuxU R θ t * (d ℓ / d i)))) := by
      change - (∑ i ∈ Finset.univ.filter (· < ℓ), (1 / b i)) = _
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < ℓ := (Finset.mem_filter.mp hi).2
      rw [← hv_upper i hi_lt]
      have hbne : -oraAuxUDeriv R θ (v i) * d i ≠ 0 := (hb_pos i hi_lt).ne'
      change -(1 / (-oraAuxUDeriv R θ (v i) * d i)) = 1 / (d i * oraAuxUDeriv R θ (v i))
      field_simp [hbne]
    rw [oraMixedFDeriv_def, ← hS_eq]; linarith
  refine ⟨hF'_nonneg, ?_⟩
  obtain ⟨ht_mem, hlam_eq⟩ := (oraMixedTLow_mem_Icc_iff_oraLambda hR hθ hd hℓ t lam).mp ⟨hlam, rfl⟩
  have htF : oraMixedF R θ d ℓ t = 1 := by rw [← oraSumMinus_eq_oraMixedF hR hθ hd ℓ hlam, hsum]
  exact (mem_oraMixedLambdaSet_iff R θ d ℓ lam).mpr ⟨t, ht_mem, htF, hF'_nonneg, hlam_eq⟩

/-- Candidate set $\mathcal{C}_\ell$ in v2 Algorithm 4 (`main.tex:1516--1543`): uses
`bisectionSearch` for the upper branch and `oraMixedLambdaSet` ($\Lambda_\ell^{\mathrm{ORA}}$)
for the mixed branch. -/
def oraGlobalCandSetV2 {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Set (Fin K → ℝ) :=
  if ℓ.1 = 0 then {Pi.single ℓ 1}
  else
    (if oraSumPlus R θ d ℓ (oraLambdaUpp R θ d ℓ) ≤ 1 ∧
        1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) then
      {oraCandPlus R θ d ℓ
        (bisectionSearch (fun lam ↦ oraSumPlus R θ d ℓ lam - 1)
          (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ))}
    else ∅) ∪
    (if 1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) then
      oraCandMinus R θ d ℓ '' oraMixedLambdaSet R θ d ℓ
    else ∅)

theorem oraGlobalCandSetV2_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    oraGlobalCandSetV2 R θ d ℓ =
      if ℓ.1 = 0 then {Pi.single ℓ 1}
      else
        (if oraSumPlus R θ d ℓ (oraLambdaUpp R θ d ℓ) ≤ 1 ∧
            1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) then
          {oraCandPlus R θ d ℓ
            (bisectionSearch (fun lam ↦ oraSumPlus R θ d ℓ lam - 1)
              (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ))}
        else ∅) ∪
        (if 1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) then
          oraCandMinus R θ d ℓ '' oraMixedLambdaSet R θ d ℓ
        else ∅) := by rfl

/-- Finiteness of each per-$\ell$ candidate set $\mathcal{C}_\ell$ in v2 Algorithm 4. -/
theorem finite_oraGlobalCandSetV2 {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    (oraGlobalCandSetV2 R θ d ℓ).Finite := by
  rw [oraGlobalCandSetV2_def]
  by_cases h0 : ℓ.1 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; exact Set.finite_singleton _
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    refine Set.Finite.union ?_ ?_
    · by_cases h1 : oraSumPlus R θ d ℓ (oraLambdaUpp R θ d ℓ) ≤ 1 ∧
          1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]; exact Set.finite_singleton _
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]; exact Set.finite_empty
    · by_cases h2 : 1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact (finite_oraMixedLambdaSet hR hθ hd ℓ).image _
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]; exact Set.finite_empty

/-- Feasibility of every candidate in `oraGlobalCandSetV2` ($\mathcal{C}_\ell \subseteq
\Delta^{K-1}$) for $1 \le \ell \le \ell_{\mathrm{ORA}}$. -/
theorem oraGlobalCandSetV2_subset_probSimplex {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d) :
    oraGlobalCandSetV2 R θ d ℓ ⊆ probSimplex K := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  intro v hv; rw [oraGlobalCandSetV2_def] at hv
  by_cases h0 : ℓ.1 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, mem_singleton_iff] at hv
    rw [hv, mem_probSimplex_iff]
    exact ⟨fun i ↦ by by_cases h : i = ℓ <;> simp [h], by simp⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0] at hv
    rcases hv with hv_up | hv_mix
    · by_cases hcond : oraSumPlus R θ d ℓ (oraLambdaUpp R θ d ℓ) ≤ 1 ∧
          1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, mem_singleton_iff] at hv_up
        rw [hv_up]
        have hab : oraLambdaLow R θ d ≤ oraLambdaUpp R θ d ℓ :=
          (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr hℓ
        have hcont : ContinuousOn (fun lam ↦ oraSumPlus R θ d ℓ lam - 1)
            (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :=
          (continuousOn_oraSumPlus hK hR hθ hd ℓ).sub continuousOn_const
        have hanti : StrictAntiOn (fun lam ↦ oraSumPlus R θ d ℓ lam - 1)
            (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :=
          fun _ ha _ hb hlt ↦ sub_lt_sub_right (strictAntiOn_oraSumPlus hK hR hθ hd ℓ ha hb hlt) 1
        obtain ⟨_, hlam, hroot, _⟩ := bisectionSearch_spec_of_strictAntiOn hab hcont hanti
          (sub_nonneg.mpr hcond.2) (sub_nonpos.mpr hcond.1)
        refine mem_probSimplex_iff.mpr ⟨fun i ↦ ?_,
          (sum_oraCandPlus R θ d ℓ _).trans (sub_eq_zero.mp hroot)⟩
        by_cases hi : i ≤ ℓ
        · rw [oraCandPlus_le R θ d _ hi]
          exact le_trans (oraPeakV_pos R θ).le
            (oraUpperBranch_mem_Icc hR hθ (oraC_mem_Icc hK hR hθ hd hi hlam)).1
        · rw [oraCandPlus_gt R θ d _ hi]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at hv_up; simp at hv_up
    · by_cases hguard : 1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hguard h] at hv_mix
        rcases hv_mix with ⟨lam, hlam_mix, rfl⟩
        obtain ⟨t, ht, htF, _, hlam_eq⟩ := (mem_oraMixedLambdaSet_iff R θ d ℓ lam).mp hlam_mix
        obtain ⟨hlam, ht_eq⟩ :=
          (oraMixedTLow_mem_Icc_iff_oraLambda hR hθ hd hℓ t lam).mpr ⟨ht, hlam_eq⟩
        have hsum1 : oraSumMinus R θ d ℓ lam = 1 := by
          rw [oraSumMinus_eq_oraMixedF hR hθ hd ℓ hlam, ← ht_eq, htF]
        refine mem_probSimplex_iff.mpr ⟨fun i ↦ ?_, (sum_oraCandMinus R θ d ℓ lam).trans hsum1⟩
        rcases lt_trichotomy i ℓ with hlt | rfl | hgt
        · rw [oraCandMinus_lt R θ d lam hlt]
          exact le_trans (oraPeakV_pos R θ).le
            (oraUpperBranch_mem_Icc hR hθ (oraC_mem_Icc hK hR hθ hd hlt.le hlam)).1
        · rw [oraCandMinus_self R θ d i lam]
          exact (oraLowerBranch_mem_Icc hR hθ (oraC_mem_Icc hK hR hθ hd le_rfl hlam)).1
        · rw [oraCandMinus_gt R θ d lam (not_le_of_gt hgt)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hguard] at hv_mix; simp at hv_mix

/-- Every global maximizer of $T$ on $\Delta^{K-1}$ belongs to `oraGlobalCandSetV2` at its
active cutoff $\ell$ with $\ell + 1 \le \ell_{\mathrm{ORA}}$. -/
theorem IsFirstOrderOptORASplit.mem_oraGlobalCandSetV2 {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d v : Fin K → ℝ} (hd : IsImportanceVec d)
    (hv : IsFirstOrderOptORASplit R θ d v) :
    (oraActiveCutoff hK v).1 + 1 ≤ oraMaxActiveLayers R θ d ∧
      v ∈ oraGlobalCandSetV2 R θ d (oraActiveCutoff hK v) := by
  set ℓ := oraActiveCutoff hK v
  obtain ⟨hℓ_le, hv_cand⟩ := hv.mem_oraGlobalCandSet hK hR hθ hd
  refine ⟨hℓ_le, ?_⟩
  rw [oraGlobalCandSet_def] at hv_cand
  rw [oraGlobalCandSetV2_def]
  by_cases h0 : ℓ.1 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hv_cand ⊢
    exact hv_cand
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0] at hv_cand ⊢
    have hℓ0 : 0 < ℓ.1 := Nat.pos_of_ne_zero h0
    rcases hv_cand with ⟨lam, ⟨hlam, hsum⟩, hv_eq⟩ | ⟨lam, ⟨hlam, hguard, hsum⟩, hv_eq⟩
    · left
      have hanti := (strictAntiOn_oraSumPlus hK hR hθ hd ℓ).antitoneOn
      have hlow : 1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) :=
        hsum ▸ hanti ⟨le_rfl, hlam.1.trans hlam.2⟩ hlam hlam.1
      have hupp : oraSumPlus R θ d ℓ (oraLambdaUpp R θ d ℓ) ≤ 1 :=
        hsum ▸ hanti hlam ⟨hlam.1.trans hlam.2, le_rfl⟩ hlam.2
      have hab : oraLambdaLow R θ d ≤ oraLambdaUpp R θ d ℓ :=
        (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr hℓ_le
      have hcont : ContinuousOn (fun l ↦ oraSumPlus R θ d ℓ l - 1)
          (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :=
        (continuousOn_oraSumPlus hK hR hθ hd ℓ).sub continuousOn_const
      have hanti' : StrictAntiOn (fun l ↦ oraSumPlus R θ d ℓ l - 1)
          (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :=
        fun _ ha _ hb hlt ↦ sub_lt_sub_right (strictAntiOn_oraSumPlus hK hR hθ hd ℓ ha hb hlt) 1
      obtain ⟨huniq, _⟩ := bisectionSearch_spec_of_strictAntiOn hab hcont hanti'
        (sub_nonneg.mpr hlow) (sub_nonpos.mpr hupp)
      have hbs : bisectionSearch (fun l ↦ oraSumPlus R θ d ℓ l - 1)
          (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) = lam :=
        bisectionSearch_eq_of_mem_Icc_eq_zero huniq hlam (sub_eq_zero.mpr hsum)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hupp, hlow⟩ h, mem_singleton_iff, hbs, hv_eq]
    · right
      have hθc : θ < oraCriticalTheta R := by
        by_contra hge; push Not at hge
        rw [oraMaxActiveLayers_eq_one_of_ge hK hR hθ hge hd] at hℓ_le
        omega
      have hloc : ∀ᶠ w in 𝓝 (oraCandMinus R θ d ℓ lam), w ∈ probSimplex K →
          oraAsympObj R θ d w ≤ oraAsympObj R θ d (oraCandMinus R θ d ℓ lam) :=
        Eventually.of_forall fun _ hw ↦ by rw [hv_eq]; exact hv.isMaxOn hw
      have hmix := (mem_oraMixedLambdaSet_of_isLocalMaxOn hR hθ hθc hd hℓ0 hℓ_le hlam hsum hloc).2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hguard h]
      exact ⟨lam, hmix, hv_eq⟩

/-- Per-$\ell$ best candidate $\vec{v}^{(\ell)}$ in v2 Algorithm 4 ($0$ when
$\mathcal{C}_\ell = \emptyset$). -/
def oraGlobalLayerBestV2 {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Fin K → ℝ :=
  @dite _ (∃ v ∈ oraGlobalCandSetV2 R θ d ℓ,
      IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSetV2 R θ d ℓ) v)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem oraGlobalLayerBestV2_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    oraGlobalLayerBestV2 R θ d ℓ =
      @dite _ (∃ v ∈ oraGlobalCandSetV2 R θ d ℓ,
          IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSetV2 R θ d ℓ) v)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Output of v2 Algorithm 4 (`main.tex:1490--1560`). -/
def oraGlobalAlgOutputV2 {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Fin K → ℝ :=
  if hK : 0 < K then
    if oraCriticalTheta R ≤ θ then Pi.single ⟨0, hK⟩ 1
    else
      let S := Finset.univ.filter fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d
      if hS : S.Nonempty then
        oraGlobalLayerBestV2 R θ d
          (S.exists_max_image (fun ℓ ↦ oraAsympObj R θ d (oraGlobalLayerBestV2 R θ d ℓ)) hS).choose
      else Pi.single ⟨0, hK⟩ 1
  else 0

theorem oraGlobalAlgOutputV2_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    oraGlobalAlgOutputV2 R θ d =
      if hK : 0 < K then
        if oraCriticalTheta R ≤ θ then Pi.single ⟨0, hK⟩ 1
        else
          let S := Finset.univ.filter fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d
          if hS : S.Nonempty then
            oraGlobalLayerBestV2 R θ d
              (S.exists_max_image
                (fun ℓ ↦ oraAsympObj R θ d (oraGlobalLayerBestV2 R θ d ℓ)) hS).choose
          else Pi.single ⟨0, hK⟩ 1
      else 0 := by rfl

private lemma oraAsympObj_zero_v2 {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    oraAsympObj R θ d 0 = 0 := by simp [oraAsympObj_def, oraLayerGain_of_nonpos]

private lemma oraAsympObj_single_pos_v2 {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    0 < oraAsympObj R θ d (Pi.single ⟨0, hK⟩ 1) := by
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  rw [oraAsympObj_def, Finset.sum_eq_single (⟨0, hK⟩ : Fin K)
    (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj, oraLayerGain_of_nonpos])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, oraLayerGain_of_pos zero_lt_one, div_one, div_self hden]
  exact mul_pos (Real.exp_pos _) (hd.pos ⟨0, hK⟩)

/-- v2 Algorithm 4 (`oraGlobalAlgOutputV2`) always computes a globally optimal first-order ORA
resource split (`main.tex:1404--1406`, `1490--1560`). -/
theorem isFirstOrderOptORASplit_oraGlobalAlgOutputV2 {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    IsFirstOrderOptORASplit R θ d (oraGlobalAlgOutputV2 R θ d) := by
  obtain ⟨vStar, hvStar⟩ := exists_isFirstOrderOptORASplit hK hR hθ d
  rw [oraGlobalAlgOutputV2_def, dite_eq_left_of_eq_true (eq_true hK)]
  split_ifs with hθc
  · obtain ⟨_, _, hv_eq⟩ := hvStar.eq_single_of_oraCriticalTheta_le hK hR hθ hθc hd
    exact hv_eq ▸ hvStar
  · let S := Finset.univ.filter fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d
    have h0S : ⟨0, hK⟩ ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (oraMaxActiveLayers_pos hK hR hθ hd).1⟩
    have hS : S.Nonempty := ⟨⟨0, hK⟩, h0S⟩
    rw [dite_eq_left_of_eq_true (eq_true hS)]
    set ℓMax :=
      (S.exists_max_image (fun ℓ ↦ oraAsympObj R θ d (oraGlobalLayerBestV2 R θ d ℓ)) hS).choose
    have hℓMax_spec :=
      (S.exists_max_image (fun ℓ ↦ oraAsympObj R θ d (oraGlobalLayerBestV2 R θ d ℓ)) hS).choose_spec
    have hBest0 : oraGlobalLayerBestV2 R θ d ⟨0, hK⟩ = Pi.single ⟨0, hK⟩ 1 := by
      have hex0 : ∃ v ∈ oraGlobalCandSetV2 R θ d ⟨0, hK⟩,
          IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSetV2 R θ d ⟨0, hK⟩) v := by
        refine ⟨Pi.single ⟨0, hK⟩ 1, by simp [oraGlobalCandSetV2_def], fun y hy ↦ ?_⟩
        have hy_eq : y = Pi.single ⟨0, hK⟩ 1 := by simpa [oraGlobalCandSetV2_def] using hy
        change oraAsympObj R θ d y ≤ oraAsympObj R θ d (Pi.single ⟨0, hK⟩ 1)
        rw [hy_eq]
      rw [oraGlobalLayerBestV2_def, dite_eq_left_of_eq_true (eq_true hex0)]
      simpa [oraGlobalCandSetV2_def] using hex0.choose_spec.1
    have hpos_max : 0 < oraAsympObj R θ d (oraGlobalLayerBestV2 R θ d ℓMax) :=
      lt_of_lt_of_le (hBest0 ▸ oraAsympObj_single_pos_v2 hK hR hd) (hℓMax_spec.2 ⟨0, hK⟩ h0S)
    have hex_ℓMax : ∃ v ∈ oraGlobalCandSetV2 R θ d ℓMax,
        IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSetV2 R θ d ℓMax) v := by
      by_contra hnot
      have hz : oraGlobalLayerBestV2 R θ d ℓMax = 0 := by
        classical
        rw [oraGlobalLayerBestV2_def, dite_eq_right_iff]; exact fun h ↦ absurd h hnot
      rw [hz, oraAsympObj_zero_v2] at hpos_max; exact lt_irrefl 0 hpos_max
    have hℓMax_le : ℓMax.1 + 1 ≤ oraMaxActiveLayers R θ d :=
      (Finset.mem_filter.mp hℓMax_spec.1).2
    have hmem_prob : oraGlobalLayerBestV2 R θ d ℓMax ∈ probSimplex K := by
      rw [oraGlobalLayerBestV2_def, dite_eq_left_of_eq_true (eq_true hex_ℓMax)]
      exact oraGlobalCandSetV2_subset_probSimplex hR hθ hd hℓMax_le hex_ℓMax.choose_spec.1
    obtain ⟨hℓStar_le, hvStar_cand⟩ := hvStar.mem_oraGlobalCandSetV2 hK hR hθ hd
    set ℓStar := oraActiveCutoff hK vStar
    have hex_ℓStar : ∃ v ∈ oraGlobalCandSetV2 R θ d ℓStar,
        IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSetV2 R θ d ℓStar) v :=
      (finite_oraGlobalCandSetV2 hR hθ hd ℓStar).isCompact.exists_isMaxOn ⟨vStar, hvStar_cand⟩
        (continuous_oraAsympObj hR hθ d).continuousOn
    have hvStar_le : oraAsympObj R θ d vStar ≤
        oraAsympObj R θ d (oraGlobalLayerBestV2 R θ d ℓStar) := by
      rw [oraGlobalLayerBestV2_def, dite_eq_left_of_eq_true (eq_true hex_ℓStar)]
      exact hex_ℓStar.choose_spec.2 hvStar_cand
    have hℓStar_S : ℓStar ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓStar_le⟩
    have hge : oraAsympObj R θ d vStar ≤ oraAsympObj R θ d (oraGlobalLayerBestV2 R θ d ℓMax) :=
      hvStar_le.trans (hℓMax_spec.2 ℓStar hℓStar_S)
    exact ⟨hmem_prob, fun w hw ↦ (hvStar.isMaxOn hw).trans hge⟩

end SecondOrderAndAlgorithm3V2

end Papers.arxiv_2602_24225

end
