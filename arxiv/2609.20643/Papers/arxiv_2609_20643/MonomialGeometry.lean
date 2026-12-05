module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.MonomialCurve
public import Papers.arxiv_2609_20643.TerminalScale

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Monomial Intrinsic Scales and Canonical Partition

This module formalizes Section 4.2 (`40_monomial_RGM-EN.tex`) of `arXiv:2609.20643` for the
monomial curve $\Gamma_k = \{(t, t^k) : t \in [0, 1]\}$ ($k \ge 3$ real):

- Turning measure comparability, local doubling, intrinsic terminal scale and cutoff equivalences,
  and equivalence between the general and monomial adapted energies.
- Canonical $\Xi$-partition, cap length and normal-image diameter bounds
  (`lem:cap-gauss-diameter`), and non-neighbor angular separation.

All proofs use standard Lean axioms.

## Main declarations

- `monomialCurve_turningMeasure_ball_asymp`, `monomialCurve_isLocallyDoubling`,
  `monomialCurve_terminalScale_asymp`, `monomialCurve_terminalCutoff_asymp`,
  `generalEnergy_monomialCurve_asymp_monomialEnergy`.
- `monomialXi`, `monomialXiInv`, `one_lt_monomialXi_one`, `monomialCapCount`,
  `monomialCapLeft`, `monomialCapRight`, `monomialCap`, `monomialXi_cap_diff_bounds`,
  `cap_gauss_diameter_monomial`, `monomialNbCount`, `monomialCap_angular_separation`.

## Source correspondence

- `40_monomial_RGM-EN.tex`.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-- Turning measure of an intrinsic ball `B_{Γ_k}(γ_k(t), r)` on the full half-length range
`0 < r ≤ L_k / 2` is comparable to `r * (t + r) ^ (k - 2)`. -/
private lemma monomialCurve_turningMeasure_ball_half {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → r ≤ (monomialCurve k hk).length / 2 →
        c₁ * r * (t + r) ^ (k - 2) ≤
            ((monomialCurve k hk).turningMeasure
              ((monomialCurve k hk).intrinsicBall (monomialGamma k t) r)).toReal ∧
          ((monomialCurve k hk).turningMeasure
            ((monomialCurve k hk).intrinsicBall (monomialGamma k t) r)).toReal ≤
            c₂ * r * (t + r) ^ (k - 2) := by
  set Γ := monomialCurve k hk
  set M := Real.sqrt (1 + k ^ 2)
  have hM : 1 ≤ M := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + k ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hMpos : 0 < M := by linarith
  have hkpos : 0 < k := by linarith
  have hk1pos : 0 < k - 1 := by linarith
  refine ⟨k / (1 + k ^ 2) / (M * (2 * M) ^ (k - 2)),
    k * (k - 1) * (2 : ℝ) ^ (k - 1), by positivity, by positivity, ?_⟩
  intro t ht r hrpos hrle
  set L := monomialArcLen k 1
  set s := monomialArcLen k t
  have hs : s ∈ Set.Icc 0 L := by rw [← monomialArcLen_image_Icc hk]; exact ⟨t, ht, rfl⟩
  have hL_eq : Γ.length = L := monomialCurve_length hk
  have hball_eq : Γ.turningMeasure (Γ.intrinsicBall (monomialGamma k t) r) =
      ENNReal.ofReal (Γ.angle (min L (s + r)) - Γ.angle (max 0 (s - r))) := by
    rw [← monomialCurve_pos_arcLen hk ht, Γ.turningMeasure_intrinsicBall_pos (hL_eq.symm ▸ hs) r]
    set a := max 0 (s - r)
    set b := min L (s + r)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hab : a ≤ b := le_min (max_le (by linarith [hs.1, hs.2]) (by linarith [hs.2]))
      (max_le (by linarith [hs.1]) (by linarith))
    have hbL : b ≤ Γ.length := hL_eq.symm ▸ min_le_left _ _
    have hsub1 : Set.Ioo a b ⊆ Γ.paramBall s r := by
      intro u hu
      rw [ConvexPlanarCurve.paramBall_def]
      refine ⟨⟨ha0.trans hu.1.le, hu.2.le.trans hbL⟩, ?_⟩
      rw [ConvexPlanarCurve.paramDist_def]
      simp only [Γ, monomialCurve_isClosed, Bool.false_eq_true, ↓reduceIte]
      rw [abs_lt]
      constructor <;> linarith [hu.1, hu.2, le_max_right (0 : ℝ) (s - r), min_le_right L (s + r)]
    have hsub2 : Γ.paramBall s r ⊆ Set.Icc a b := by
      intro u hu
      rw [ConvexPlanarCurve.paramBall_def] at hu
      have hdist : |s - u| < r := by
        simpa [ConvexPlanarCurve.paramDist_def, Γ] using hu.2
      rw [abs_lt] at hdist
      exact ⟨max_le hu.1.1 (by linarith), le_min (hL_eq ▸ hu.1.2) (by linarith)⟩
    apply le_antisymm
    · exact (measure_mono hsub2).trans_eq (Γ.paramTurningMeasure_Icc ha0 hab hbL)
    · exact (Γ.paramTurningMeasure_Ioo ha0 hab hbL).symm.trans_le (measure_mono hsub1)
  set a := max 0 (s - r)
  set b := min L (s + r)
  have ha_mem : a ∈ Set.Icc 0 L := ⟨le_max_left _ _, max_le (hs.1.trans hs.2) (by linarith [hs.2])⟩
  have hb_mem : b ∈ Set.Icc 0 L := ⟨le_min (hs.1.trans hs.2) (by linarith [hs.1]), min_le_left _ _⟩
  have hba_bounds : r ≤ b - a ∧ b - a ≤ 2 * r := by
    constructor
    · rcases le_or_gt (s + r) L with h1 | h1
      · have hb_eq : b = s + r := min_eq_right h1
        have ha_le : a ≤ s := max_le hs.1 (by linarith)
        linarith
      · have hb_eq : b = L := min_eq_left h1.le
        have ha_eq : a = s - r := max_eq_right (by linarith [hrle, hL_eq])
        linarith [hs.2]
    · linarith [le_max_right (0 : ℝ) (s - r), min_le_right L (s + r)]
  set ta := monomialParamOfArcLen k a
  set tb := monomialParamOfArcLen k b
  have hta : ta ∈ Set.Icc 0 1 := monomialParamOfArcLen_mem_Icc hk ha_mem
  have htb : tb ∈ Set.Icc 0 1 := monomialParamOfArcLen_mem_Icc hk hb_mem
  have hta_le_t : ta ≤ t := by
    have := (strictMonoOn_monomialParamOfArcLen hk).monotoneOn ha_mem hs (max_le hs.1 (by linarith))
    rwa [monomialParamOfArcLen_arcLen hk ht] at this
  have ht_le_tb : t ≤ tb := by
    have := (strictMonoOn_monomialParamOfArcLen hk).monotoneOn hs hb_mem (le_min hs.2 (by linarith))
    rwa [monomialParamOfArcLen_arcLen hk ht] at this
  have htatb : ta ≤ tb := hta_le_t.trans ht_le_tb
  have hstep := monomialArcLen_sub_bounds hk hta htb htatb
  rw [monomialArcLen_paramOfArcLen hk ha_mem, monomialArcLen_paramOfArcLen hk hb_mem] at hstep
  have hdt_lo : r / M ≤ tb - ta := by
    rw [div_le_iff₀ hMpos]; linarith [hba_bounds.1, hstep.2]
  have hdt_hi : tb - ta ≤ 2 * r := by linarith [hba_bounds.2, hstep.1]
  have htb_lo : (t + r) / (2 * M) ≤ tb := by
    have h1 : t ≤ tb := ht_le_tb
    have h2 : r / M ≤ tb := by linarith [hta.1]
    have h3 : (t + r) / M ≤ t + r / M := by
      rw [add_div]; gcongr; exact div_le_self ht.1 hM
    have h4 : t + r / M ≤ 2 * tb := by linarith
    have h5 : (t + r) / (2 * M) = ((t + r) / M) / 2 := by ring
    linarith
  have htb_hi : tb ≤ 2 * (t + r) := by linarith [hta.1, hta_le_t]
  have harc := abs_arctan_sub_bounds hkpos.le
    ⟨mul_nonneg hkpos.le (Real.rpow_nonneg hta.1 _),
      by nlinarith [Real.rpow_le_one hta.1 hta.2 (by linarith : (0 : ℝ) ≤ k - 1)]⟩
    ⟨mul_nonneg hkpos.le (Real.rpow_nonneg htb.1 _),
      by nlinarith [Real.rpow_le_one htb.1 htb.2 (by linarith : (0 : ℝ) ≤ k - 1)]⟩
  have hpow_le : ta ^ (k - 1) ≤ tb ^ (k - 1) :=
    Real.rpow_le_rpow hta.1 htatb (by linarith)
  have hang_nn : 0 ≤ Γ.angle b - Γ.angle a :=
    sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn
      (Γ.Icc_subset_paramDomain (hL_eq.symm ▸ ha_mem))
      (Γ.Icc_subset_paramDomain (hL_eq.symm ▸ hb_mem)) (by linarith [hba_bounds.1]))
  have harc_eq : Γ.angle b - Γ.angle a =
      |Real.arctan (k * ta ^ (k - 1)) - Real.arctan (k * tb ^ (k - 1))| := by
    have hdef : Γ.angle b - Γ.angle a =
        Real.arctan (k * tb ^ (k - 1)) - Real.arctan (k * ta ^ (k - 1)) := by
      simp [Γ, ta, tb]
    rw [abs_sub_comm, abs_of_nonneg (hdef ▸ hang_nn), hdef]
  have hdiff_eq : |k * ta ^ (k - 1) - k * tb ^ (k - 1)| = k * (tb ^ (k - 1) - ta ^ (k - 1)) := by
    rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg hkpos.le (sub_nonneg.mpr hpow_le))]
  rw [hball_eq, ENNReal.toReal_ofReal hang_nn, harc_eq]
  have hpow_b := rpow_sub_rpow_bounds (p := k - 1) (by linarith) hta.1 htatb
  have hpow_b1 : (tb - ta) * tb ^ (k - 2) ≤ tb ^ (k - 1) - ta ^ (k - 1) := by
    simpa [show k - 1 - 1 = k - 2 by ring] using hpow_b.1
  have hpow_b2 : tb ^ (k - 1) - ta ^ (k - 1) ≤ (k - 1) * (tb - ta) * tb ^ (k - 2) := by
    simpa [show k - 1 - 1 = k - 2 by ring] using hpow_b.2
  constructor
  · have htr_nn : 0 ≤ t + r := by linarith [ht.1]
    have htb_pow : (t + r) ^ (k - 2) / (2 * M) ^ (k - 2) ≤ tb ^ (k - 2) := by
      rw [← Real.div_rpow htr_nn (by positivity : (0 : ℝ) ≤ 2 * M)]
      exact Real.rpow_le_rpow (by positivity) htb_lo (by linarith)
    calc k / (1 + k ^ 2) / (M * (2 * M) ^ (k - 2)) * r * (t + r) ^ (k - 2)
        = (k / (1 + k ^ 2)) * ((r / M) * ((t + r) ^ (k - 2) / (2 * M) ^ (k - 2))) := by
            field_simp
      _ ≤ (k / (1 + k ^ 2)) * ((tb - ta) * tb ^ (k - 2)) := by
            gcongr
      _ ≤ (k / (1 + k ^ 2)) * (tb ^ (k - 1) - ta ^ (k - 1)) := by gcongr
      _ = |k * ta ^ (k - 1) - k * tb ^ (k - 1)| / (1 + k ^ 2) := by rw [hdiff_eq]; ring
      _ ≤ |Real.arctan (k * ta ^ (k - 1)) - Real.arctan (k * tb ^ (k - 1))| := harc.1
  · have htb_pow : tb ^ (k - 2) ≤ (2 : ℝ) ^ (k - 2) * (t + r) ^ (k - 2) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith [ht.1])]
      exact Real.rpow_le_rpow htb.1 htb_hi (by linarith)
    have htb_nn : 0 ≤ tb ^ (k - 2) := Real.rpow_nonneg htb.1 _
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (k - 2) = (2 : ℝ) ^ (k - 1) := by
      rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    calc |Real.arctan (k * ta ^ (k - 1)) - Real.arctan (k * tb ^ (k - 1))|
        ≤ |k * ta ^ (k - 1) - k * tb ^ (k - 1)| := harc.2
      _ = k * (tb ^ (k - 1) - ta ^ (k - 1)) := hdiff_eq
      _ ≤ k * ((k - 1) * (tb - ta) * tb ^ (k - 2)) := by gcongr
      _ ≤ k * ((k - 1) * (2 * r) * ((2 : ℝ) ^ (k - 2) * (t + r) ^ (k - 2))) := by gcongr
      _ = k * (k - 1) * (2 * (2 : ℝ) ^ (k - 2)) * r * (t + r) ^ (k - 2) := by ring
      _ = k * (k - 1) * (2 : ℝ) ^ (k - 1) * r * (t + r) ^ (k - 2) := by rw [h2pow]

/-- Turning measure of intrinsic balls on $\Gamma_k$: $\mu_\kappa(B_{\Gamma_k}(\gamma_k(t), r))
\asymp_k r (t + r)^{k - 2}$ on the structural range $0 < r \le 4 r_*(\Gamma_k)$. -/
theorem monomialCurve_turningMeasure_ball_asymp {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ,
        0 < r → r ≤ 4 * (monomialCurve k hk).structuralRadius →
        ENNReal.ofReal (c₁ * r * (t + r) ^ (k - 2)) ≤
            (monomialCurve k hk).turningMeasure
              ((monomialCurve k hk).intrinsicBall (monomialGamma k t) r) ∧
          (monomialCurve k hk).turningMeasure
            ((monomialCurve k hk).intrinsicBall (monomialGamma k t) r) ≤
            ENNReal.ofReal (c₂ * r * (t + r) ^ (k - 2)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := monomialCurve_turningMeasure_ball_half hk
  refine ⟨c₁, c₂, hc₁, hc₂, fun t ht r hrpos hrle ↦ ?_⟩
  have hhalf : r ≤ (monomialCurve k hk).length / 2 := by
    linarith [(monomialCurve k hk).eight_mul_structuralRadius_le]
  have hb := h t ht r hrpos hhalf
  have hfin := (monomialCurve k hk).turningMeasure_ne_top
    ((monomialCurve k hk).intrinsicBall (monomialGamma k t) r)
  constructor
  · rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hb.1
  · rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hb.2

/-- Local doubling of the turning measure of $\Gamma_k$ with constant depending only on $k$. -/
theorem monomialCurve_isLocallyDoubling {k : ℝ} (hk : 3 ≤ k) :
    ∃ D : ℝ, 1 ≤ D ∧ (monomialCurve k hk).IsLocallyDoubling D := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := monomialCurve_turningMeasure_ball_asymp hk
  set D := max 1 (c₂ * (2 : ℝ) ^ (k - 1) / c₁)
  refine ⟨D, le_max_left _ _, ?_⟩
  rw [ConvexPlanarCurve.isLocallyDoubling_iff]
  refine ⟨le_max_left _ _, fun ξ hξ r hrpos h2r ↦ ?_⟩
  rw [monomialCurve_carrier_eq hk] at hξ
  obtain ⟨t, ht, rfl⟩ := hξ
  have h1 := (h t ht r hrpos (by linarith)).1
  have h2 := (h t ht (2 * r) (by linarith) h2r).2
  have hpow : (t + 2 * r) ^ (k - 2) ≤ (2 : ℝ) ^ (k - 2) * (t + r) ^ (k - 2) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith [ht.1])]
    exact Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.1]) (by linarith)
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (k - 2) = (2 : ℝ) ^ (k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hDge : c₂ * (2 : ℝ) ^ (k - 1) / c₁ ≤ D := le_max_right _ _
  have hineq : c₂ * (2 * r) * (t + 2 * r) ^ (k - 2) ≤ D * (c₁ * r * (t + r) ^ (k - 2)) := by
    have htr : 0 ≤ r * (t + r) ^ (k - 2) :=
      mul_nonneg hrpos.le (Real.rpow_nonneg (by linarith [ht.1]) _)
    calc c₂ * (2 * r) * (t + 2 * r) ^ (k - 2)
        ≤ c₂ * (2 * r) * ((2 : ℝ) ^ (k - 2) * (t + r) ^ (k - 2)) := by gcongr
      _ = c₂ * (2 * (2 : ℝ) ^ (k - 2)) * (r * (t + r) ^ (k - 2)) := by ring
      _ = (c₂ * (2 : ℝ) ^ (k - 1) / c₁) * (c₁ * r * (t + r) ^ (k - 2)) := by
          rw [h2pow]; field_simp
      _ ≤ D * (c₁ * r * (t + r) ^ (k - 2)) := by
          rw [mul_assoc c₁ r]
          exact mul_le_mul_of_nonneg_right hDge (mul_nonneg hc₁.le htr)
  calc (monomialCurve k hk).turningMeasure
          ((monomialCurve k hk).intrinsicBall (monomialGamma k t) (2 * r))
      ≤ ENNReal.ofReal (c₂ * (2 * r) * (t + 2 * r) ^ (k - 2)) := h2
    _ ≤ ENNReal.ofReal (D * (c₁ * r * (t + r) ^ (k - 2))) := ENNReal.ofReal_le_ofReal hineq
    _ = ENNReal.ofReal D * ENNReal.ofReal (c₁ * r * (t + r) ^ (k - 2)) :=
        ENNReal.ofReal_mul (by linarith [le_max_left 1 (c₂ * (2 : ℝ) ^ (k - 1) / c₁)])
    _ ≤ ENNReal.ofReal D * (monomialCurve k hk).turningMeasure
          ((monomialCurve k hk).intrinsicBall (monomialGamma k t) r) := by gcongr

/-- Equation `eq:monomial-intrinsic-scales` (first part): the intrinsic terminal scale of
$\Gamma_k$ satisfies $r_R(\gamma_k(t)) \asymp_k \ell_R(t)$ uniformly for $R \ge 1$ and
$t \in [0, 1]$. -/
theorem monomialCurve_terminalScale_asymp {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ R : ℝ, 1 ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        c₁ * monomialEll k R t ≤ (monomialCurve k hk).terminalScale R (monomialGamma k t) ∧
          (monomialCurve k hk).terminalScale R (monomialGamma k t) ≤ c₂ * monomialEll k R t := by
  set Γ := monomialCurve k hk
  obtain ⟨b₁, b₂, hb₁, hb₂, hball⟩ := monomialCurve_turningMeasure_ball_half hk
  set rstar := Γ.structuralRadius
  have hrstar_pos : 0 < rstar := Γ.structuralRadius_pos
  have hrstar_half : rstar ≤ Γ.length / 2 := by linarith [Γ.eight_mul_structuralRadius_le]
  have hmin_pos : 0 < Γ.minTerminalProd := by
    rw [ConvexPlanarCurve.minTerminalProd_def]
    have hne : ((fun ξ ↦ Γ.terminalProd ξ rstar) '' Γ.carrier).Nonempty := by
      refine ⟨Γ.terminalProd (monomialGamma k 0) rstar, monomialGamma k 0, ?_, rfl⟩
      rw [monomialCurve_carrier_eq hk]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hlow : ∀ y ∈ (fun ξ ↦ Γ.terminalProd ξ rstar) '' Γ.carrier,
        b₁ * rstar ^ k ≤ y := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [monomialCurve_carrier_eq hk] at hξ
      obtain ⟨t, ht, rfl⟩ := hξ
      dsimp only
      rw [ConvexPlanarCurve.terminalProd_def]
      have hb := (hball t ht rstar hrstar_pos hrstar_half).1
      have hpow : rstar ^ (k - 2) ≤ (t + rstar) ^ (k - 2) :=
        Real.rpow_le_rpow hrstar_pos.le (by linarith [ht.1]) (by linarith)
      have hcomb : rstar * (rstar * rstar ^ (k - 2)) = rstar ^ k := by
        rw [← Real.rpow_one_add' hrstar_pos.le (by linarith : (1 : ℝ) + (k - 2) ≠ 0),
          ← Real.rpow_one_add' hrstar_pos.le (by linarith : (1 : ℝ) + (1 + (k - 2)) ≠ 0)]
        congr 1; ring
      calc b₁ * rstar ^ k = b₁ * (rstar * (rstar * rstar ^ (k - 2))) := by rw [hcomb]
        _ = rstar * (b₁ * rstar * rstar ^ (k - 2)) := by ring
        _ ≤ rstar * (b₁ * rstar * (t + rstar) ^ (k - 2)) := by gcongr
        _ ≤ rstar * (Γ.turningMeasure (Γ.intrinsicBall (monomialGamma k t) rstar)).toReal := by
            gcongr
    exact lt_of_lt_of_le (by positivity) (le_csInf hne hlow)
  set Rstar := Γ.terminalThreshold
  have hRstar_ge1 : 1 ≤ Rstar := Γ.one_le_terminalThreshold
  have hRstar_pos : 0 < Rstar := by linarith
  set c_lo := min (min 1 rstar) (Real.sqrt ((b₂ * (2 : ℝ) ^ (k - 2) * Rstar)⁻¹))
  set c_hi := max 1 (Real.sqrt (2 / (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2))))
  have hc_lo_pos : 0 < c_lo := by
    refine lt_min (lt_min zero_lt_one hrstar_pos) (Real.sqrt_pos.mpr ?_)
    positivity
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c_lo, c_hi, hc_lo_pos, hc_hi_pos, fun R hR t ht ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set Reff := max R Rstar
  have hReff_ge : R ≤ Reff := le_max_left _ _
  have hReff_le : Reff ≤ Rstar * R := max_le (by nlinarith) (by nlinarith)
  have hReff_pos : 0 < Reff := by linarith
  set a := R ^ (-(1 / k))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hRpos _
  have hta_pos : 0 < t + a := by linarith [ht.1]
  have ha_le1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by
    have : (0 : ℝ) < 1 / k := by positivity
    linarith)
  set ℓ := monomialEll k R t
  have hℓ_pos : 0 < ℓ := monomialEll_pos (k := k) hRpos ht.1
  have hRhalf_eq : R ^ (-(1 / 2 : ℝ)) = a ^ (k / 2) := by
    dsimp only [a]; rw [← Real.rpow_mul hRpos.le]; congr 1; field_simp
  have hℓ_sq : ℓ ^ 2 * (t + a) ^ (k - 2) = R⁻¹ := by
    rw [show ℓ = R ^ (-(1 / 2 : ℝ)) * (t + a) ^ (-(k - 2) / 2) from monomialEll_def k R t,
      mul_pow, ← Real.rpow_natCast (R ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hRpos.le,
      ← Real.rpow_natCast ((t + a) ^ (-(k - 2) / 2)) 2, ← Real.rpow_mul hta_pos.le]
    have h1 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    have h2 : -(k - 2) / 2 * (2 : ℕ) = -(k - 2) := by push_cast; ring
    rw [h1, h2, Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hta_pos,
      neg_add_cancel, Real.rpow_zero, mul_one]
  have hℓ_ratio : ℓ = (t + a) * (a / (t + a)) ^ (k / 2) := by
    rw [show ℓ = R ^ (-(1 / 2 : ℝ)) * (t + a) ^ (-(k - 2) / 2) from monomialEll_def k R t,
      hRhalf_eq, Real.div_rpow ha_pos.le hta_pos.le,
      show a ^ (k / 2) / (t + a) ^ (k / 2) = a ^ (k / 2) * ((t + a) ^ (k / 2))⁻¹ from
        div_eq_mul_inv _ _,
      ← Real.rpow_neg hta_pos.le]
    calc a ^ (k / 2) * (t + a) ^ (-(k - 2) / 2)
        = a ^ (k / 2) * ((t + a) * (t + a) ^ (-(k / 2))) := by
            congr 1
            rw [← Real.rpow_one_add' hta_pos.le (by linarith : (1 : ℝ) + -(k / 2) ≠ 0)]
            congr 1; ring
      _ = (t + a) * (a ^ (k / 2) * (t + a) ^ (-(k / 2))) := by ring
  have hℓ_le_ta : ℓ ≤ t + a := by
    have hratio : a / (t + a) ≤ 1 := (div_le_one hta_pos).mpr (by linarith [ht.1])
    have hrpow : (a / (t + a)) ^ (k / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) hratio (by linarith)
    rw [hℓ_ratio]; nlinarith
  have hℓ_le1 : ℓ ≤ 1 := by
    rw [show ℓ = R ^ (-(1 / 2 : ℝ)) * (t + a) ^ (-(k - 2) / 2) from monomialEll_def k R t]
    have h1 : (t + a) ^ (-(k - 2) / 2) ≤ a ^ (-(k - 2) / 2) :=
      Real.rpow_le_rpow_of_nonpos ha_pos (by linarith [ht.1]) (by linarith)
    have hprod : R ^ (-(1 / 2 : ℝ)) * a ^ (-(k - 2) / 2) = a := by
      rw [hRhalf_eq, ← Real.rpow_add ha_pos, show k / 2 + -(k - 2) / 2 = 1 by ring, Real.rpow_one]
    calc R ^ (-(1 / 2 : ℝ)) * (t + a) ^ (-(k - 2) / 2)
        ≤ R ^ (-(1 / 2 : ℝ)) * a ^ (-(k - 2) / 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hRpos.le _)
      _ = a := hprod
      _ ≤ 1 := ha_le1
  have htℓ_lo : (2 : ℝ) ^ (-(k / 2)) * (t + a) ≤ t + ℓ := by
    rcases le_or_gt a t with hat | hta
    · have h2k : (2 : ℝ) ^ (-(k / 2)) ≤ 1 / 2 := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      nlinarith [ht.1]
    · have hratio : 1 / 2 ≤ a / (t + a) := by rw [div_le_div_iff₀ (by norm_num) hta_pos]; linarith
      have hpow : (2 : ℝ) ^ (-(k / 2)) ≤ (a / (t + a)) ^ (k / 2) := by
        have h2 : (2 : ℝ) ^ (-(k / 2)) = (1 / 2 : ℝ) ^ (k / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        rw [h2]; exact Real.rpow_le_rpow (by norm_num) hratio (by linarith)
      have : (2 : ℝ) ^ (-(k / 2)) * (t + a) ≤ ℓ := by rw [hℓ_ratio]; nlinarith
      linarith [ht.1]
  set S := {r ∈ Set.Icc 0 rstar | Γ.terminalProd (monomialGamma k t) r ≤ Reff⁻¹}
  have hS_bdd : BddAbove S := ⟨rstar, fun _ hr ↦ hr.1.2⟩
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hrstar_pos.le⟩, ?_⟩
    rw [ConvexPlanarCurve.terminalProd_def, zero_mul]
    exact inv_nonneg.mpr hReff_pos.le
  have hmono_tp : MonotoneOn (Γ.terminalProd (monomialGamma k t)) (Set.Ici 0) := by
    intro r₁ _ r₂ hr₂ hle
    rw [ConvexPlanarCurve.terminalProd_def, ConvexPlanarCurve.terminalProd_def]
    exact mul_le_mul hle
      (ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) (measure_mono (Γ.intrinsicBall_mono hle)))
      ENNReal.toReal_nonneg hr₂
  rw [ConvexPlanarCurve.terminalScale_def]
  change c_lo * ℓ ≤ sSup S ∧ sSup S ≤ c_hi * ℓ
  constructor
  · apply le_csSup hS_bdd
    have hrlo_pos : 0 < c_lo * ℓ := mul_pos hc_lo_pos hℓ_pos
    have hc_lo_le1 : c_lo ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hc_lo_ler : c_lo ≤ rstar := (min_le_left _ _).trans (min_le_right _ _)
    have hrlo_le : c_lo * ℓ ≤ rstar := by nlinarith
    refine ⟨⟨hrlo_pos.le, hrlo_le⟩, ?_⟩
    rw [ConvexPlanarCurve.terminalProd_def]
    have hb := (hball t ht (c_lo * ℓ) hrlo_pos (hrlo_le.trans hrstar_half)).2
    have hc_lo_sq : c_lo ^ 2 ≤ (b₂ * (2 : ℝ) ^ (k - 2) * Rstar)⁻¹ := by
      have h1 : c_lo ≤ Real.sqrt ((b₂ * (2 : ℝ) ^ (k - 2) * Rstar)⁻¹) := min_le_right _ _
      calc c_lo ^ 2 ≤ (Real.sqrt ((b₂ * (2 : ℝ) ^ (k - 2) * Rstar)⁻¹)) ^ 2 := by nlinarith
        _ = (b₂ * (2 : ℝ) ^ (k - 2) * Rstar)⁻¹ := Real.sq_sqrt (by positivity)
    have hpow : (t + c_lo * ℓ) ^ (k - 2) ≤ (2 : ℝ) ^ (k - 2) * (t + a) ^ (k - 2) := by
      rw [← Real.mul_rpow (by norm_num) hta_pos.le]
      exact Real.rpow_le_rpow (by linarith [ht.1]) (by nlinarith [ht.1]) (by linarith)
    calc (c_lo * ℓ) * (Γ.turningMeasure (Γ.intrinsicBall (monomialGamma k t) (c_lo * ℓ))).toReal
        ≤ (c_lo * ℓ) * (b₂ * (c_lo * ℓ) * (t + c_lo * ℓ) ^ (k - 2)) := by gcongr
      _ ≤ (c_lo * ℓ) * (b₂ * (c_lo * ℓ) * ((2 : ℝ) ^ (k - 2) * (t + a) ^ (k - 2))) := by gcongr
      _ = (b₂ * (2 : ℝ) ^ (k - 2) * c_lo ^ 2) * (ℓ ^ 2 * (t + a) ^ (k - 2)) := by ring
      _ = (b₂ * (2 : ℝ) ^ (k - 2) * c_lo ^ 2) * R⁻¹ := by rw [hℓ_sq]
      _ ≤ (b₂ * (2 : ℝ) ^ (k - 2) * (b₂ * (2 : ℝ) ^ (k - 2) * Rstar)⁻¹) * R⁻¹ := by gcongr
      _ = (Rstar * R)⁻¹ := by field_simp
      _ ≤ Reff⁻¹ := inv_anti₀ hReff_pos hReff_le
  · rcases le_or_gt (c_hi * ℓ) rstar with hle | hgt
    · apply csSup_le ⟨0, h0_mem⟩
      intro u hu
      by_contra hlt
      push Not at hlt
      have hrhi_pos : 0 < c_hi * ℓ := mul_pos hc_hi_pos hℓ_pos
      have h1 := hmono_tp hrhi_pos.le hu.1.1 hlt.le
      have h2 : Γ.terminalProd (monomialGamma k t) u ≤ R⁻¹ :=
        hu.2.trans (inv_anti₀ hRpos hReff_ge)
      have hb := (hball t ht (c_hi * ℓ) hrhi_pos (hle.trans hrstar_half)).1
      have hc_hi_ge1 : 1 ≤ c_hi := le_max_left _ _
      have hc_hi_sq : 2 / (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2)) ≤ c_hi ^ 2 := by
        have hsq : Real.sqrt (2 / (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2))) ≤ c_hi :=
          le_max_right _ _
        calc 2 / (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2))
            = (Real.sqrt (2 / (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2)))) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ c_hi ^ 2 := by
              nlinarith [Real.sqrt_nonneg (2 / (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2)))]
      have hpow : ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2) * (t + a) ^ (k - 2) ≤
          (t + c_hi * ℓ) ^ (k - 2) := by
        rw [← Real.mul_rpow (by positivity) hta_pos.le]
        have hbase_le : (2 : ℝ) ^ (-(k / 2)) * (t + a) ≤ t + c_hi * ℓ :=
          htℓ_lo.trans (add_le_add_right (le_mul_of_one_le_left hℓ_pos.le hc_hi_ge1) t)
        exact Real.rpow_le_rpow (by positivity) hbase_le (by linarith)
      have hℓ_sq_nn : 0 ≤ ℓ ^ 2 * (t + a) ^ (k - 2) := by rw [hℓ_sq]; positivity
      have hgtR : 2 * R⁻¹ ≤ Γ.terminalProd (monomialGamma k t) (c_hi * ℓ) := by
        rw [ConvexPlanarCurve.terminalProd_def]
        calc 2 * R⁻¹ = (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2) *
              (2 / (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2)))) * (ℓ ^ 2 * (t + a) ^ (k - 2)) := by
              rw [hℓ_sq]; field_simp
          _ ≤ (b₁ * ((2 : ℝ) ^ (-(k / 2))) ^ (k - 2) * c_hi ^ 2) * (ℓ ^ 2 * (t + a) ^ (k - 2)) := by
              gcongr
          _ = (c_hi * ℓ) * (b₁ * (c_hi * ℓ) * (((2 : ℝ) ^ (-(k / 2))) ^ (k - 2) *
                (t + a) ^ (k - 2))) := by ring
          _ ≤ (c_hi * ℓ) * (b₁ * (c_hi * ℓ) * (t + c_hi * ℓ) ^ (k - 2)) := by gcongr
          _ ≤ (c_hi * ℓ) * (Γ.turningMeasure
                (Γ.intrinsicBall (monomialGamma k t) (c_hi * ℓ))).toReal := by gcongr
      have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hRpos
      linarith
    · exact (csSup_le ⟨0, h0_mem⟩ fun _ hu ↦ hu.1.2).trans hgt.le

/-- Equation `eq:monomial-intrinsic-scales` (second part): the intrinsic angular cutoff of
$\Gamma_k$ satisfies $\rho_R(\gamma_k(t)) \asymp_k \tau_R(t)$ uniformly for $R \ge 1$ and
$t \in [0, 1]$. -/
theorem monomialCurve_terminalCutoff_asymp {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ R : ℝ, 1 ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        c₁ * monomialTau k R t ≤ (monomialCurve k hk).terminalCutoff R (monomialGamma k t) ∧
          (monomialCurve k hk).terminalCutoff R (monomialGamma k t) ≤ c₂ * monomialTau k R t := by
  obtain ⟨b₁, b₂, hb₁, hb₂, h⟩ := monomialCurve_terminalScale_asymp hk
  refine ⟨b₂⁻¹, b₁⁻¹, inv_pos.mpr hb₂, inv_pos.mpr hb₁, fun R hR t ht ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  have hℓ := monomialEll_pos (k := k) hRpos ht.1
  have hτ : monomialTau k R t = R⁻¹ / monomialEll k R t := by
    rw [eq_div_iff hℓ.ne', mul_comm, monomialEll_mul_monomialTau hRpos ht.1]
  have hs := h R hR t ht
  have hs_pos : 0 < (monomialCurve k hk).terminalScale R (monomialGamma k t) :=
    lt_of_lt_of_le (mul_pos hb₁ hℓ) hs.1
  rw [ConvexPlanarCurve.terminalCutoff_def, hτ]
  constructor
  · rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, ← mul_inv b₂]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hs_pos hs.2) (inv_nonneg.mpr hRpos.le)
  · rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, ← mul_inv b₁]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hb₁ hℓ) hs.1) (inv_nonneg.mpr hRpos.le)

/-- Equivalence of the general normal-direction energy $\mathcal{E}_R^{\Gamma_k}$ and the adapted
monomial energy $\mathcal{E}_{R, k}$ uniformly for $R \ge 1$ and $f : \mathbb{R} \to \mathbb{C}$.
-/
theorem generalEnergy_monomialCurve_asymp_monomialEnergy {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ R : ℝ, 1 ≤ R → ∀ f : ℝ → ℂ,
        ENNReal.ofReal c₁ * monomialEnergy k R f ≤
            (monomialCurve k hk).generalEnergy R (liftMonomialFn f) ∧
          (monomialCurve k hk).generalEnergy R (liftMonomialFn f) ≤
            ENNReal.ofReal c₂ * monomialEnergy k R f := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hcut⟩ := monomialCurve_terminalCutoff_asymp hk
  set α := (2 : ℝ) ^ (-(k - 2) / 2)
  have hα : 0 < α := by positivity
  set M_lo := min 1 b₁
  set M_hi := max 1 (b₂ / α)
  have hMlo : 0 < M_lo := lt_min zero_lt_one hb₁
  have hMhi : 0 < M_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M_hi⁻¹, M_lo⁻¹, inv_pos.mpr hMhi, inv_pos.mpr hMlo, fun R hR f ↦ ?_⟩
  have hcl := (isClosedEmbedding_monomialGamma hk).measurableEmbedding
  have hsupp : ∀ᵐ t ∂monomialSigma k, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change monomialSigma k (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [monomialSigma_def, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  rw [ConvexPlanarCurve.generalEnergy_def, monomialCurve_surfaceMeasure_eq hk,
    hcl.lintegral_map, monomialEnergy_def]
  simp_rw [hcl.lintegral_map, liftMonomialFn_monomialGamma]
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal M_hi⁻¹ * ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
          (‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2))) ≤
        ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
          (‖(monomialCurve k hk).gaussMap (monomialGamma k u) -
              (monomialCurve k hk).gaussMap (monomialGamma k v)‖ +
            max ((monomialCurve k hk).terminalCutoff R (monomialGamma k u))
              ((monomialCurve k hk).terminalCutoff R (monomialGamma k v)))) ∧
      ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
          (‖(monomialCurve k hk).gaussMap (monomialGamma k u) -
              (monomialCurve k hk).gaussMap (monomialGamma k v)‖ +
            max ((monomialCurve k hk).terminalCutoff R (monomialGamma k u))
              ((monomialCurve k hk).terminalCutoff R (monomialGamma k v)))) ≤
        ENNReal.ofReal M_lo⁻¹ * ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
          (‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2))) := by
    intro u hu v hv
    rw [monomialCurve_gaussMap_gamma hk hu, monomialCurve_gaussMap_gamma hk hv]
    have hcu := hcut R hR u hu
    have hcv := hcut R hR v hv
    have hmid := monomialTau_midpoint_asymp hk hR hu hv
    have hτpos : 0 < monomialTau k R ((u + v) / 2) :=
      monomialTau_pos (by linarith) (by linarith [hu.1, hv.1])
    set dN := ‖monomialNormal k u - monomialNormal k v‖
    have hdN : 0 ≤ dN := norm_nonneg _
    set D₁ := dN + monomialTau k R ((u + v) / 2)
    set D₂ := dN + max ((monomialCurve k hk).terminalCutoff R (monomialGamma k u))
      ((monomialCurve k hk).terminalCutoff R (monomialGamma k v))
    have hD₁ : 0 < D₁ := by linarith
    have hmax_lo : b₁ * monomialTau k R ((u + v) / 2) ≤
        max ((monomialCurve k hk).terminalCutoff R (monomialGamma k u))
          ((monomialCurve k hk).terminalCutoff R (monomialGamma k v)) := by
      have : b₁ * max (monomialTau k R u) (monomialTau k R v) ≤
          max ((monomialCurve k hk).terminalCutoff R (monomialGamma k u))
            ((monomialCurve k hk).terminalCutoff R (monomialGamma k v)) := by
        rw [mul_max_of_nonneg _ _ hb₁.le]
        exact max_le_max hcu.1 hcv.1
      nlinarith [hmid.2]
    have hmax_hi : max ((monomialCurve k hk).terminalCutoff R (monomialGamma k u))
          ((monomialCurve k hk).terminalCutoff R (monomialGamma k v)) ≤
        (b₂ / α) * monomialTau k R ((u + v) / 2) := by
      have h1 : max ((monomialCurve k hk).terminalCutoff R (monomialGamma k u))
            ((monomialCurve k hk).terminalCutoff R (monomialGamma k v)) ≤
          b₂ * max (monomialTau k R u) (monomialTau k R v) := by
        rw [mul_max_of_nonneg _ _ hb₂.le]
        exact max_le_max hcu.2 hcv.2
      have h2 : max (monomialTau k R u) (monomialTau k R v) ≤
          α⁻¹ * monomialTau k R ((u + v) / 2) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hα, mul_comm]; exact hmid.1
      have : b₂ * (α⁻¹ * monomialTau k R ((u + v) / 2)) =
          (b₂ / α) * monomialTau k R ((u + v) / 2) := by
        ring
      nlinarith
    have hD₂_lo : M_lo * D₁ ≤ D₂ := by
      have h1 : M_lo * dN ≤ dN := mul_le_of_le_one_left hdN (min_le_left _ _)
      have h2 : M_lo * monomialTau k R ((u + v) / 2) ≤ b₁ * monomialTau k R ((u + v) / 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hτpos.le
      dsimp only [D₁, D₂]; linarith
    have hD₂_hi : D₂ ≤ M_hi * D₁ := by
      have h1 : dN ≤ M_hi * dN := le_mul_of_one_le_left hdN (le_max_left _ _)
      have h2 : (b₂ / α) * monomialTau k R ((u + v) / 2) ≤ M_hi * monomialTau k R ((u + v) / 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hτpos.le
      dsimp only [D₁, D₂]; linarith
    have hD₂ : 0 < D₂ := lt_of_lt_of_le (mul_pos hMlo hD₁) hD₂_lo
    have hnum : 0 ≤ ‖f u‖ ^ 2 * ‖f v‖ ^ 2 := by positivity
    constructor
    · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hMhi.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [show M_hi⁻¹ * (‖f u‖ ^ 2 * ‖f v‖ ^ 2 / D₁) = ‖f u‖ ^ 2 * ‖f v‖ ^ 2 / (M_hi * D₁) by
        field_simp]
      exact div_le_div_of_nonneg_left hnum hD₂ hD₂_hi
    · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hMlo.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [show M_lo⁻¹ * (‖f u‖ ^ 2 * ‖f v‖ ^ 2 / D₁) = ‖f u‖ ^ 2 * ‖f v‖ ^ 2 / (M_lo * D₁) by
        field_simp]
      exact div_le_div_of_nonneg_left hnum (mul_pos hMlo hD₁) hD₂_lo
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hsupp] with u hu
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hsupp] with v hv
    exact (hpt u hu v hv).1
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hsupp] with u hu
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hsupp] with v hv
    exact (hpt u hu v hv).2

/-! ### 4. Canonical $\Xi$-Partition and Cap Geometry -/

/-- Adapted coordinate $\Xi(t) = \frac{2}{k}((1 + t R^{1/k})^{k/2} - 1)$ discretizing the
tangential scale $\ell_R$. -/
noncomputable def monomialXi (k R t : ℝ) : ℝ :=
  (2 / k) * ((1 + t * R ^ (1 / k)) ^ (k / 2) - 1)

/-- Definitional unfolding of `monomialXi`. -/
lemma monomialXi_def (k R t : ℝ) :
    monomialXi k R t = (2 / k) * ((1 + t * R ^ (1 / k)) ^ (k / 2) - 1) := by rfl

/-- Explicit inverse $\Xi^{-1}(\xi) = ((1 + \frac{k}{2} \xi)^{2/k} - 1) R^{-1/k}$. -/
noncomputable def monomialXiInv (k R ξ : ℝ) : ℝ :=
  ((1 + (k / 2) * ξ) ^ (2 / k) - 1) * R ^ (-(1 / k))

/-- Definitional unfolding of `monomialXiInv`. -/
lemma monomialXiInv_def (k R ξ : ℝ) :
    monomialXiInv k R ξ = ((1 + (k / 2) * ξ) ^ (2 / k) - 1) * R ^ (-(1 / k)) := by rfl

@[simp]
lemma monomialXi_zero (k R : ℝ) : monomialXi k R 0 = 0 := by
  simp [monomialXi_def]

@[simp]
lemma monomialXiInv_zero (k R : ℝ) : monomialXiInv k R 0 = 0 := by
  simp [monomialXiInv_def]

lemma monomialXiInv_monomialXi {k R t : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (ht : 0 ≤ t) :
    monomialXiInv k R (monomialXi k R t) = t := by
  rw [monomialXiInv_def, monomialXi_def]
  have hk0 : k ≠ 0 := by linarith
  have hbase : 0 ≤ 1 + t * R ^ (1 / k) := by positivity
  have h1 : 1 + (k / 2) * ((2 / k) * ((1 + t * R ^ (1 / k)) ^ (k / 2) - 1)) =
      (1 + t * R ^ (1 / k)) ^ (k / 2) := by field_simp; ring
  rw [h1, ← Real.rpow_mul hbase, show (k / 2) * (2 / k) = 1 by field_simp, Real.rpow_one,
    add_sub_cancel_left, mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, mul_one]

lemma monomialXi_monomialXiInv {k R ξ : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (hξ : 0 ≤ ξ) :
    monomialXi k R (monomialXiInv k R ξ) = ξ := by
  rw [monomialXi_def, monomialXiInv_def]
  have hk0 : k ≠ 0 := by linarith
  have hbase : 0 ≤ 1 + (k / 2) * ξ := by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k / 2) hξ]
  rw [mul_assoc, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, mul_one,
    add_sub_cancel, ← Real.rpow_mul hbase, show (2 / k) * (k / 2) = 1 by field_simp,
    Real.rpow_one, add_sub_cancel_left]
  field_simp

lemma strictMonoOn_monomialXi {k R : ℝ} (hk : 3 ≤ k) (hR : 0 < R) :
    StrictMonoOn (monomialXi k R) (Set.Ici 0) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ u := hu
  rw [monomialXi_def, monomialXi_def]
  have hRp : 0 < R ^ (1 / k) := Real.rpow_pos_of_pos hR _
  have h1 : 1 + u * R ^ (1 / k) < 1 + v * R ^ (1 / k) := by nlinarith
  have h2 := Real.rpow_lt_rpow (by positivity) h1 (by linarith : (0 : ℝ) < k / 2)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right h2 1) (by positivity)

lemma strictMonoOn_monomialXiInv {k R : ℝ} (hk : 3 ≤ k) (hR : 0 < R) :
    StrictMonoOn (monomialXiInv k R) (Set.Ici 0) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have hξ₁0 : 0 ≤ ξ₁ := hξ₁
  have hkpos : 0 < k := by linarith
  rw [monomialXiInv_def, monomialXiInv_def]
  have h1 : 1 + (k / 2) * ξ₁ < 1 + (k / 2) * ξ₂ := by nlinarith
  have h2 := Real.rpow_lt_rpow (by positivity : 0 ≤ 1 + (k / 2) * ξ₁) h1 (by positivity : 0 < 2 / k)
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right h2 1) (Real.rpow_pos_of_pos hR _)

/-- For real $k \ge 3$ and $R \ge 1$, the endpoint value satisfies $\Xi(1) > 1$. -/
theorem one_lt_monomialXi_one {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) :
    1 < monomialXi k R 1 := by
  rw [monomialXi_def, one_mul]
  have hRpow : 1 ≤ R ^ (1 / k) := Real.one_le_rpow hR (by positivity)
  have hbase : (2 : ℝ) ^ (k / 2) ≤ (1 + R ^ (1 / k)) ^ (k / 2) :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
  have h2gt : 1 + k / 2 < (2 : ℝ) ^ (k / 2) := by
    have hsq : (5 / 2 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by
      have h8 : (5 / 2 : ℝ) ^ 2 < ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
    have hy : 1 ≤ k / 3 := by linarith
    have hbern : 1 + (k / 3) * (3 / 2) ≤ (1 + 3 / 2 : ℝ) ^ (k / 3) := by
      let g : ℝ → ℝ := fun x ↦ (1 + x) ^ (k / 3) - (1 + (k / 3) * x)
      have hmono : MonotoneOn g (Set.Icc 0 (3 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact (((continuous_const.add continuous_id).rpow_const fun x ↦
            Or.inr (by linarith)).sub
            (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          have hx1 : 0 < 1 + x := by linarith [hx.1]
          have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (k / 3))
              ((k / 3) * (1 + x) ^ (k / 3 - 1)) x := by
            have hc := (Real.hasDerivAt_rpow_const (p := k / 3) (Or.inl hx1.ne')).comp x
              (by simpa using (hasDerivAt_id x).const_add 1)
            simpa [Function.comp_def] using hc
          have h2 : HasDerivAt (fun t : ℝ ↦ 1 + (k / 3) * t) (k / 3) x := by
            simpa using ((hasDerivAt_id x).const_mul (k / 3)).const_add 1
          exact (h1.sub h2).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx1 : 0 < 1 + x := by linarith [hx.1]
          have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (k / 3))
              ((k / 3) * (1 + x) ^ (k / 3 - 1)) x := by
            have hc := (Real.hasDerivAt_rpow_const (p := k / 3) (Or.inl hx1.ne')).comp x
              (by simpa using (hasDerivAt_id x).const_add 1)
            simpa [Function.comp_def] using hc
          have h2 : HasDerivAt (fun t : ℝ ↦ 1 + (k / 3) * t) (k / 3) x := by
            simpa using ((hasDerivAt_id x).const_mul (k / 3)).const_add 1
          have hd : HasDerivAt g ((k / 3) * (1 + x) ^ (k / 3 - 1) - k / 3) x := h1.sub h2
          rw [hd.deriv]
          have hge1 : 1 ≤ (1 + x) ^ (k / 3 - 1) :=
            Real.one_le_rpow (by linarith [hx.1]) (by linarith)
          nlinarith
      have h0 : g 0 ≤ g (3 / 2) := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
      simp only [g, add_zero, Real.one_rpow, mul_zero, sub_self] at h0
      linarith
    have hlt := Real.rpow_lt_rpow (by norm_num) hsq (by linarith : (0 : ℝ) < k / 3)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (3 / 2 : ℝ) * (k / 3) = k / 2 by ring] at hlt
    have h52 : (1 + 3 / 2 : ℝ) = 5 / 2 := by norm_num
    rw [h52] at hbern
    linarith
  have hkpos : 0 < k := by linarith
  calc (1 : ℝ) = (2 / k) * ((1 + k / 2) - 1) := by field_simp; ring
    _ < (2 / k) * ((1 + R ^ (1 / k)) ^ (k / 2) - 1) := by
        exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Number of canonical caps $n = \lfloor \Xi(1) \rfloor \ge 1$. -/
noncomputable def monomialCapCount (k R : ℝ) : ℕ :=
  Nat.floor (monomialXi k R 1)

/-- Definitional unfolding of `monomialCapCount`. -/
lemma monomialCapCount_def (k R : ℝ) :
    monomialCapCount k R = Nat.floor (monomialXi k R 1) := by rfl

lemma one_le_monomialCapCount {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) :
    1 ≤ monomialCapCount k R := by
  rw [monomialCapCount_def]
  exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (one_lt_monomialXi_one hk hR).le).ne'

/-- Left endpoint $a_j = \Xi^{-1}(j)$ of the $j$-th canonical cap. -/
noncomputable def monomialCapLeft (k R : ℝ) (j : ℕ) : ℝ :=
  monomialXiInv k R (j : ℝ)

/-- Definitional unfolding of `monomialCapLeft`. -/
lemma monomialCapLeft_def (k R : ℝ) (j : ℕ) :
    monomialCapLeft k R j = monomialXiInv k R (j : ℝ) := by rfl

/-- Right endpoint $b_j$ of the $j$-th canonical cap ($t_{j + 1}$ for $j + 1 < n$, else $1$). -/
noncomputable def monomialCapRight (k R : ℝ) (j : ℕ) : ℝ :=
  if j + 1 < monomialCapCount k R then monomialXiInv k R ((j + 1 : ℕ) : ℝ) else 1

/-- Definitional unfolding of `monomialCapRight`. -/
lemma monomialCapRight_def (k R : ℝ) (j : ℕ) :
    monomialCapRight k R j =
      if j + 1 < monomialCapCount k R then monomialXiInv k R ((j + 1 : ℕ) : ℝ) else 1 := by rfl

/-- The $j$-th canonical cap $\theta_j = [a_j, b_j] \subseteq [0, 1]$. -/
noncomputable def monomialCap (k R : ℝ) (j : ℕ) : Set ℝ :=
  Set.Icc (monomialCapLeft k R j) (monomialCapRight k R j)

/-- Definitional unfolding of `monomialCap`. -/
lemma monomialCap_def (k R : ℝ) (j : ℕ) :
    monomialCap k R j = Set.Icc (monomialCapLeft k R j) (monomialCapRight k R j) := by rfl

lemma monomialCapLeft_nonneg {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) (j : ℕ) :
    0 ≤ monomialCapLeft k R j := by
  rw [monomialCapLeft_def, ← monomialXiInv_zero k R]
  exact (strictMonoOn_monomialXiInv hk (by linarith)).monotoneOn le_rfl (Nat.cast_nonneg j)
    (Nat.cast_nonneg j)

lemma monomialCapLeft_lt_right {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) {j : ℕ}
    (hj : j < monomialCapCount k R) :
    monomialCapLeft k R j < monomialCapRight k R j := by
  have hRpos : 0 < R := by linarith
  rw [monomialCapLeft_def, monomialCapRight_def]
  split_ifs with hlt
  · exact strictMonoOn_monomialXiInv hk hRpos (Nat.cast_nonneg j) (Nat.cast_nonneg (j + 1))
      (by exact_mod_cast Nat.lt_succ_self j)
  · have hxi1 : (j : ℝ) < monomialXi k R 1 := by
      have h1 : (j : ℝ) + 1 ≤ (monomialCapCount k R : ℝ) := by exact_mod_cast hj
      have h2 : (monomialCapCount k R : ℝ) ≤ monomialXi k R 1 :=
        Nat.floor_le (by linarith [one_lt_monomialXi_one hk hR])
      linarith
    have hinv := strictMonoOn_monomialXiInv hk hRpos (Nat.cast_nonneg j)
      (Set.mem_Ici.mpr (by linarith [one_lt_monomialXi_one hk hR])) hxi1
    rwa [monomialXiInv_monomialXi hk hRpos zero_le_one] at hinv

lemma monomialCapRight_le_one {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) {j : ℕ}
    (_hj : j < monomialCapCount k R) :
    monomialCapRight k R j ≤ 1 := by
  have hRpos : 0 < R := by linarith
  rw [monomialCapRight_def]
  split_ifs with hlt
  · have hxi1 : ((j + 1 : ℕ) : ℝ) ≤ monomialXi k R 1 := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ (monomialCapCount k R : ℝ) := by exact_mod_cast hlt.le
      exact h1.trans (Nat.floor_le (by linarith [one_lt_monomialXi_one hk hR]))
    have hinv := (strictMonoOn_monomialXiInv hk hRpos).monotoneOn (Nat.cast_nonneg (j + 1))
      (Set.mem_Ici.mpr (by linarith [one_lt_monomialXi_one hk hR])) hxi1
    rwa [monomialXiInv_monomialXi hk hRpos zero_le_one] at hinv
  · exact le_rfl

lemma monomialCap_subset_Icc {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) {j : ℕ}
    (hj : j < monomialCapCount k R) :
    monomialCap k R j ⊆ Set.Icc 0 1 := fun _ ht ↦
  ⟨(monomialCapLeft_nonneg hk hR j).trans ht.1, ht.2.trans (monomialCapRight_le_one hk hR hj)⟩

/-- Equation `eq:Xi-cap-length`: every canonical cap $\theta_j = [a_j, b_j]$ satisfies
$1 \le \Xi(b_j) - \Xi(a_j) \le 2$. -/
theorem monomialXi_cap_diff_bounds {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) {j : ℕ}
    (hj : j < monomialCapCount k R) :
    1 ≤ monomialXi k R (monomialCapRight k R j) - monomialXi k R (monomialCapLeft k R j) ∧
      monomialXi k R (monomialCapRight k R j) - monomialXi k R (monomialCapLeft k R j) ≤ 2 := by
  have hRpos : 0 < R := by linarith
  rw [monomialCapLeft_def, monomialXi_monomialXiInv hk hRpos (Nat.cast_nonneg j),
    monomialCapRight_def]
  split_ifs with hlt
  · rw [monomialXi_monomialXiInv hk hRpos (Nat.cast_nonneg (j + 1))]
    push_cast; constructor <;> linarith
  · have heq : j + 1 = monomialCapCount k R := by omega
    have hfl1 : (monomialCapCount k R : ℝ) ≤ monomialXi k R 1 :=
      Nat.floor_le (by linarith [one_lt_monomialXi_one hk hR])
    have hfl2 : monomialXi k R 1 < (monomialCapCount k R : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hj_eq : (monomialCapCount k R : ℝ) = (j : ℝ) + 1 := by exact_mod_cast heq.symm
    constructor <;> linarith

/-- Explicit formulas for `monomialEll` and `monomialTau` in the $\Xi$ coordinate. -/
private lemma monomialEll_tau_of_xi {k R t : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (ht : 0 ≤ t) :
    monomialEll k R t =
        R ^ (-(1 / k)) * (1 + (k / 2) * monomialXi k R t) ^ (-(k - 2) / k) ∧
      monomialTau k R t =
        R ^ (-((k - 1) / k)) * (1 + (k / 2) * monomialXi k R t) ^ ((k - 2) / k) := by
  have hk0 : k ≠ 0 := by linarith
  have hxi : 1 + (k / 2) * monomialXi k R t = (1 + t * R ^ (1 / k)) ^ (k / 2) := by
    rw [monomialXi_def]; field_simp; ring
  have hbase : 0 < 1 + t * R ^ (1 / k) := by positivity
  have hta : t + R ^ (-(1 / k)) = R ^ (-(1 / k)) * (1 + t * R ^ (1 / k)) := by
    rw [mul_add, mul_one, mul_left_comm, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero,
      mul_one, add_comm]
  have hta_pos : 0 < t + R ^ (-(1 / k)) := add_pos_of_nonneg_of_pos ht (Real.rpow_pos_of_pos hR _)
  constructor
  · rw [monomialEll_def, hta, Real.mul_rpow (Real.rpow_nonneg hR.le _) hbase.le,
      ← mul_assoc, ← Real.rpow_mul hR.le, ← Real.rpow_add hR, hxi, ← Real.rpow_mul hbase.le]
    congr 2
    · field_simp; ring
    · field_simp
  · rw [monomialTau_def, hta, Real.mul_rpow (Real.rpow_nonneg hR.le _) hbase.le,
      ← mul_assoc, ← Real.rpow_mul hR.le, ← Real.rpow_add hR, hxi, ← Real.rpow_mul hbase.le]
    congr 2
    · field_simp; ring
    · field_simp

/-- Derivative of $\Xi^{-1}$ equals $\ell_R \circ \Xi^{-1}$. -/
private lemma hasDerivAt_monomialXiInv {k R ξ : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (hξ : 0 ≤ ξ) :
    HasDerivAt (monomialXiInv k R) (monomialEll k R (monomialXiInv k R ξ)) ξ := by
  have hfun : monomialXiInv k R = fun x ↦ ((1 + (k / 2) * x) ^ (2 / k) - 1) * R ^ (-(1 / k)) :=
    funext (monomialXiInv_def k R)
  have hbase : 0 < 1 + (k / 2) * ξ := by nlinarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (k / 2) * x) (k / 2) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul (k / 2)).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + (k / 2) * x) ^ (2 / k))
      ((2 / k) * (1 + (k / 2) * ξ) ^ (2 / k - 1) * (k / 2)) ξ := by
    have hc := (Real.hasDerivAt_rpow_const (p := 2 / k) (Or.inl hbase.ne')).comp ξ h1
    simpa [Function.comp_def] using hc
  have h3 := (h2.sub_const 1).mul_const (R ^ (-(1 / k)))
  have hinv_nn : 0 ≤ monomialXiInv k R ξ := by
    rw [← monomialXiInv_zero k R]
    exact (strictMonoOn_monomialXiInv hk hR).monotoneOn le_rfl hξ hξ
  have hell := (monomialEll_tau_of_xi hk hR hinv_nn).1
  rw [monomialXi_monomialXiInv hk hR hξ] at hell
  rw [hell, hfun]
  convert h3 using 1
  have hk0 : k ≠ 0 := by linarith
  have hexp : 2 / k - 1 = -(k - 2) / k := by field_simp; ring
  rw [hexp]; field_simp

/-- Lemma `lem:cap-gauss-diameter` (Cap size and angular diameter): for real $k \ge 3$, every
canonical cap $\theta_j = [a_j, b_j]$ and every representative $t_0 \in \theta_j$ satisfy
$|\theta_j| \asymp_k \ell_R(t_0)$ and $\mathrm{diam}\,\mathcal{N}_k(\theta_j) \asymp_k \tau_R(t_0)$;
moreover consecutive caps have comparable lengths and angular diameters. -/
theorem cap_gauss_diameter_monomial {k : ℝ} (hk : 3 ≤ k) :
    ∃ c₁ c₂ c₃ c₄ C_adj : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 1 ≤ C_adj ∧
      (∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, j < monomialCapCount k R →
        ∀ t₀ ∈ monomialCap k R j,
          (c₁ * monomialEll k R t₀ ≤ monomialCapRight k R j - monomialCapLeft k R j ∧
            monomialCapRight k R j - monomialCapLeft k R j ≤ c₂ * monomialEll k R t₀) ∧
          (c₃ * monomialTau k R t₀ ≤ Metric.diam (monomialNormal k '' monomialCap k R j) ∧
            Metric.diam (monomialNormal k '' monomialCap k R j) ≤ c₄ * monomialTau k R t₀)) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, j + 1 < monomialCapCount k R →
        (C_adj⁻¹ * (monomialCapRight k R (j + 1) - monomialCapLeft k R (j + 1)) ≤
            monomialCapRight k R j - monomialCapLeft k R j ∧
          monomialCapRight k R j - monomialCapLeft k R j ≤
            C_adj * (monomialCapRight k R (j + 1) - monomialCapLeft k R (j + 1))) ∧
        (C_adj⁻¹ * Metric.diam (monomialNormal k '' monomialCap k R (j + 1)) ≤
            Metric.diam (monomialNormal k '' monomialCap k R j) ∧
          Metric.diam (monomialNormal k '' monomialCap k R j) ≤
            C_adj * Metric.diam (monomialNormal k '' monomialCap k R (j + 1)))) := by
  have hkpos : 0 < k := by linarith
  have hk1pos : 0 < k - 1 := by linarith
  set F := (1 + k) ^ ((k - 2) / k)
  have hF_ge1 : 1 ≤ F := Real.one_le_rpow (by linarith) (div_nonneg (by linarith) hkpos.le)
  have hF_pos : 0 < F := by linarith
  set c₁ := F⁻¹
  set c₂ := 2 * F
  set cN := (2 * k) / (Real.pi * (1 + k ^ 2))
  set β := 1 - (1 + k / 2) ^ (-(2 / k))
  have hβ_pos : 0 < β := by
    have hlt : (1 + k / 2) ^ (-(2 / k)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by
        have : (0 : ℝ) < 2 / k := by positivity
        linarith)
    linarith
  set G := (1 + k) ^ (2 / k)
  have hG_ge1 : 1 ≤ G := Real.one_le_rpow (by linarith) (by positivity)
  set c₃ := cN * c₁ * (β / G) ^ (k - 2)
  set c₄ := k * (k - 1) * c₂ * G ^ (k - 2)
  set C_adj := max 1 (max (c₂ / c₁) (c₄ / c₃))
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc₃ : 0 < c₃ := by positivity
  have hc₄ : 0 < c₄ := by positivity
  have hmain : ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, j < monomialCapCount k R →
      ∀ t₀ ∈ monomialCap k R j,
        (c₁ * monomialEll k R t₀ ≤ monomialCapRight k R j - monomialCapLeft k R j ∧
          monomialCapRight k R j - monomialCapLeft k R j ≤ c₂ * monomialEll k R t₀) ∧
        (c₃ * monomialTau k R t₀ ≤ Metric.diam (monomialNormal k '' monomialCap k R j) ∧
          Metric.diam (monomialNormal k '' monomialCap k R j) ≤ c₄ * monomialTau k R t₀) := by
    intro R hR j hj t₀ ht₀
    have hRpos : 0 < R := by linarith
    set a := monomialCapLeft k R j
    set b := monomialCapRight k R j
    have ha0 : 0 ≤ a := monomialCapLeft_nonneg hk hR j
    have hab : a < b := monomialCapLeft_lt_right hk hR hj
    have hb1 : b ≤ 1 := monomialCapRight_le_one hk hR hj
    have ht₀_mem : t₀ ∈ Set.Icc 0 1 := monomialCap_subset_Icc hk hR hj ht₀
    have hxi_diff := monomialXi_cap_diff_bounds hk hR hj
    set ξa := monomialXi k R a
    set ξb := monomialXi k R b
    set ξ₀ := monomialXi k R t₀
    have hξa0 : 0 ≤ ξa := by
      rw [← monomialXi_zero k R]
      exact (strictMonoOn_monomialXi hk hRpos).monotoneOn le_rfl ha0 ha0
    have hξ_ord : ξa ≤ ξ₀ ∧ ξ₀ ≤ ξb :=
      ⟨(strictMonoOn_monomialXi hk hRpos).monotoneOn ha0 ht₀_mem.1 ht₀.1,
        (strictMonoOn_monomialXi hk hRpos).monotoneOn ht₀_mem.1 (ha0.trans hab.le) ht₀.2⟩
    have hξ_lt : ξa < ξb := by linarith [hxi_diff.1]
    have hratio : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |monomialXi k R u - monomialXi k R v| ≤ 2 →
        (1 + (k / 2) * monomialXi k R u) ≤ (1 + k) * (1 + (k / 2) * monomialXi k R v) := by
      intro u v hu hv hdv
      have hxv : 0 ≤ monomialXi k R v := by
        rw [← monomialXi_zero k R]; exact (strictMonoOn_monomialXi hk hRpos).monotoneOn le_rfl hv hv
      have h1 : monomialXi k R u ≤ monomialXi k R v + 2 := by linarith [(abs_le.mp hdv).2]
      have hmul : 0 ≤ k * ((k / 2) * monomialXi k R v) :=
        mul_nonneg hkpos.le (mul_nonneg (by linarith) hxv)
      have h2 : (k / 2) * monomialXi k R u ≤ (k / 2) * monomialXi k R v + k := by
        have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ k / 2)
        linarith
      linarith
    have hlen : c₁ * monomialEll k R t₀ ≤ b - a ∧ b - a ≤ c₂ * monomialEll k R t₀ := by
      have hcont : ContinuousOn (monomialXiInv k R) (Set.Icc ξa ξb) := fun ξ hξ ↦
        (hasDerivAt_monomialXiInv hk hRpos (hξa0.trans hξ.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ ξ ∈ Set.Ioo ξa ξb,
          HasDerivAt (monomialXiInv k R) (monomialEll k R (monomialXiInv k R ξ)) ξ := fun ξ hξ ↦
        hasDerivAt_monomialXiInv hk hRpos (hξa0.trans hξ.1.le)
      obtain ⟨ξc, hξc, hmv⟩ := exists_hasDerivAt_eq_slope (monomialXiInv k R)
        (fun ξ ↦ monomialEll k R (monomialXiInv k R ξ)) hξ_lt hcont hdiff
      set tc := monomialXiInv k R ξc
      have htc0 : 0 ≤ tc := by
        rw [← monomialXiInv_zero k R]
        exact (strictMonoOn_monomialXiInv hk hRpos).monotoneOn le_rfl (hξa0.trans hξc.1.le)
          (hξa0.trans hξc.1.le)
      have hba_eq : b - a = (ξb - ξa) * monomialEll k R tc := by
        have hne : ξb - ξa ≠ 0 := by linarith
        rw [monomialXiInv_monomialXi hk hRpos (ha0.trans hab.le),
          monomialXiInv_monomialXi hk hRpos ha0, eq_div_iff hne] at hmv
        linarith
      have hξc_eq : monomialXi k R tc = ξc :=
        monomialXi_monomialXiInv hk hRpos (hξa0.trans hξc.1.le)
      have hd1 : |monomialXi k R tc - monomialXi k R t₀| ≤ 2 := by
        rw [hξc_eq, abs_le]; constructor <;> linarith [hξc.1, hξc.2, hξ_ord.1, hξ_ord.2, hxi_diff.2]
      have hd2 : |monomialXi k R t₀ - monomialXi k R tc| ≤ 2 := by rwa [abs_sub_comm]
      have hℓ_tc := (monomialEll_tau_of_xi hk hRpos htc0).1
      have hℓ_t₀ := (monomialEll_tau_of_xi hk hRpos ht₀_mem.1).1
      have hbase_c : 0 < 1 + (k / 2) * monomialXi k R tc := by rw [hξc_eq]; nlinarith [hξc.1]
      have hbase_0 : 0 < 1 + (k / 2) * monomialXi k R t₀ := by nlinarith [hξ_ord.1]
      have hcmp1 : F⁻¹ * monomialEll k R t₀ ≤ monomialEll k R tc := by
        rw [hℓ_tc, hℓ_t₀]
        have hle := hratio tc t₀ htc0 ht₀_mem.1 hd1
        have hpow : ((1 + k) * (1 + (k / 2) * monomialXi k R t₀)) ^ (-(k - 2) / k) ≤
            (1 + (k / 2) * monomialXi k R tc) ^ (-(k - 2) / k) :=
          Real.rpow_le_rpow_of_nonpos hbase_c hle
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hkpos.le)
        rw [Real.mul_rpow (by linarith) hbase_0.le] at hpow
        have hFinv : (1 + k) ^ (-(k - 2) / k) = F⁻¹ := by
          rw [show -(k - 2) / k = -((k - 2) / k) by ring, Real.rpow_neg (by linarith)]
        rw [hFinv] at hpow
        have hRnn : 0 ≤ R ^ (-(1 / k)) := Real.rpow_nonneg hRpos.le _
        calc F⁻¹ * (R ^ (-(1 / k)) * (1 + (k / 2) * monomialXi k R t₀) ^ (-(k - 2) / k))
            = R ^ (-(1 / k)) * (F⁻¹ * (1 + (k / 2) * monomialXi k R t₀) ^ (-(k - 2) / k)) := by ring
          _ ≤ R ^ (-(1 / k)) * (1 + (k / 2) * monomialXi k R tc) ^ (-(k - 2) / k) :=
              mul_le_mul_of_nonneg_left hpow hRnn
      have hcmp2 : monomialEll k R tc ≤ F * monomialEll k R t₀ := by
        rw [hℓ_tc, hℓ_t₀]
        have hle := hratio t₀ tc ht₀_mem.1 htc0 hd2
        have hpow : ((1 + k) * (1 + (k / 2) * monomialXi k R tc)) ^ (-(k - 2) / k) ≤
            (1 + (k / 2) * monomialXi k R t₀) ^ (-(k - 2) / k) :=
          Real.rpow_le_rpow_of_nonpos hbase_0 hle
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hkpos.le)
        rw [Real.mul_rpow (by linarith) hbase_c.le] at hpow
        have hFinv : (1 + k) ^ (-(k - 2) / k) = F⁻¹ := by
          rw [show -(k - 2) / k = -((k - 2) / k) by ring, Real.rpow_neg (by linarith)]
        rw [hFinv] at hpow
        have hpow' : (1 + (k / 2) * monomialXi k R tc) ^ (-(k - 2) / k) ≤
            F * (1 + (k / 2) * monomialXi k R t₀) ^ (-(k - 2) / k) := by
          have := mul_le_mul_of_nonneg_left hpow hF_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hF_pos.ne', one_mul] at this
        have hRnn : 0 ≤ R ^ (-(1 / k)) := Real.rpow_nonneg hRpos.le _
        calc R ^ (-(1 / k)) * (1 + (k / 2) * monomialXi k R tc) ^ (-(k - 2) / k)
            ≤ R ^ (-(1 / k)) * (F * (1 + (k / 2) * monomialXi k R t₀) ^ (-(k - 2) / k)) :=
              mul_le_mul_of_nonneg_left hpow' hRnn
          _ = F * (R ^ (-(1 / k)) * (1 + (k / 2) * monomialXi k R t₀) ^ (-(k - 2) / k)) := by ring
      have hℓ_nn : 0 ≤ monomialEll k R tc := (monomialEll_pos (k := k) hRpos htc0).le
      rw [hba_eq]
      exact ⟨by nlinarith [hxi_diff.1], by nlinarith [hxi_diff.2]⟩
    refine ⟨hlen, ?_⟩
    have hdiam_lo : cN * (b ^ (k - 1) - a ^ (k - 1)) ≤
        Metric.diam (monomialNormal k '' monomialCap k R j) := by
      have hbdd : Bornology.IsBounded (monomialNormal k '' monomialCap k R j) := by
        refine Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mpr
          ⟨1, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right,
          monomialNormal_eq_normalVec (monomialCap_subset_Icc hk hR hj hu).1, norm_normalVec]
      have hdist := Metric.dist_le_diam_of_mem hbdd
        (⟨b, ⟨hab.le, le_rfl⟩, rfl⟩ : monomialNormal k b ∈ monomialNormal k '' monomialCap k R j)
        (⟨a, ⟨le_rfl, hab.le⟩, rfl⟩ : monomialNormal k a ∈ monomialNormal k '' monomialCap k R j)
      have hnp := (normal_param_monomial hk ⟨ha0.trans hab.le, hb1⟩ ⟨ha0, hab.le.trans hb1⟩).1
      rw [dist_eq_norm] at hdist
      have hpow_nn : 0 ≤ b ^ (k - 1) - a ^ (k - 1) :=
        sub_nonneg.mpr (Real.rpow_le_rpow ha0 hab.le (by linarith))
      rw [abs_of_nonneg hpow_nn] at hnp
      exact hnp.trans hdist
    have hdiam_hi : Metric.diam (monomialNormal k '' monomialCap k R j) ≤
        k * (b ^ (k - 1) - a ^ (k - 1)) := by
      apply Metric.diam_le_of_forall_dist_le (mul_nonneg hkpos.le
        (sub_nonneg.mpr (Real.rpow_le_rpow ha0 hab.le (by linarith))))
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [dist_eq_norm]
      have hnp := (normal_param_monomial hk (monomialCap_subset_Icc hk hR hj hu)
        (monomialCap_subset_Icc hk hR hj hv)).2
      have hpow_le : |u ^ (k - 1) - v ^ (k - 1)| ≤ b ^ (k - 1) - a ^ (k - 1) := by
        have ha_u : a ^ (k - 1) ≤ u ^ (k - 1) := Real.rpow_le_rpow ha0 hu.1 (by linarith)
        have hu_b : u ^ (k - 1) ≤ b ^ (k - 1) :=
          Real.rpow_le_rpow (ha0.trans hu.1) hu.2 (by linarith)
        have ha_v : a ^ (k - 1) ≤ v ^ (k - 1) := Real.rpow_le_rpow ha0 hv.1 (by linarith)
        have hv_b : v ^ (k - 1) ≤ b ^ (k - 1) :=
          Real.rpow_le_rpow (ha0.trans hv.1) hv.2 (by linarith)
        rw [abs_le]; constructor <;> linarith
      exact hnp.trans (mul_le_mul_of_nonneg_left hpow_le hkpos.le)
    set tflat := R ^ (-(1 / k))
    have htflat_pos : 0 < tflat := Real.rpow_pos_of_pos hRpos _
    have hb_ta : β * (b + tflat) ≤ b ∧ b ≤ b + tflat := by
      refine ⟨?_, by linarith⟩
      have hξb_ge1 : 1 ≤ ξb := by linarith [hxi_diff.1, hξa0]
      have h1 : 1 + k / 2 ≤ 1 + (k / 2) * ξb := by nlinarith
      have hinv : (1 + (k / 2) * ξb) ^ (-(2 / k)) ≤ (1 + k / 2) ^ (-(2 / k)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by
          have : (0 : ℝ) < 2 / k := by positivity
          linarith)
      have hbt : b + tflat = tflat * (1 + (k / 2) * ξb) ^ (2 / k) := by
        have hxi_b : 1 + (k / 2) * ξb = (1 + b * R ^ (1 / k)) ^ (k / 2) := by
          dsimp only [ξb]; rw [monomialXi_def]; field_simp; ring
        have hbase_b : 0 ≤ 1 + b * R ^ (1 / k) :=
          add_nonneg zero_le_one (mul_nonneg (ha0.trans hab.le) (Real.rpow_nonneg hRpos.le _))
        rw [hxi_b, ← Real.rpow_mul hbase_b, show (k / 2) * (2 / k) = 1 by field_simp,
          Real.rpow_one, mul_add, mul_one, mul_left_comm]
        dsimp only [tflat]
        rw [← Real.rpow_add hRpos, neg_add_cancel, Real.rpow_zero, mul_one, add_comm]
      have htb_eq : tflat = (b + tflat) * (1 + (k / 2) * ξb) ^ (-(2 / k)) := by
        rw [hbt, mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 + (k / 2) * ξb),
          add_neg_cancel, Real.rpow_zero, mul_one]
      have hbb : 0 ≤ b + tflat := by linarith
      calc β * (b + tflat) = (b + tflat) - (b + tflat) * (1 + k / 2) ^ (-(2 / k)) := by
            dsimp only [β]; ring
        _ ≤ (b + tflat) - (b + tflat) * (1 + (k / 2) * ξb) ^ (-(2 / k)) := by gcongr
        _ = b := by rw [← htb_eq]; ring
    have hbt_cmp : G⁻¹ * (t₀ + tflat) ≤ b + tflat ∧ b + tflat ≤ G * (t₀ + tflat) := by
      have hbt_eq : ∀ u : ℝ, 0 ≤ u →
          u + tflat = tflat * (1 + (k / 2) * monomialXi k R u) ^ (2 / k) := by
        intro u hu
        have hxu : 1 + (k / 2) * monomialXi k R u = (1 + u * R ^ (1 / k)) ^ (k / 2) := by
          rw [monomialXi_def]; field_simp; ring
        have hbu : 0 ≤ 1 + u * R ^ (1 / k) :=
          add_nonneg zero_le_one (mul_nonneg hu (Real.rpow_nonneg hRpos.le _))
        rw [hxu, ← Real.rpow_mul hbu,
          show (k / 2) * (2 / k) = 1 by field_simp, Real.rpow_one, mul_add, mul_one, mul_left_comm]
        dsimp only [tflat]
        rw [← Real.rpow_add hRpos, neg_add_cancel, Real.rpow_zero, mul_one, add_comm]
      rw [hbt_eq b (ha0.trans hab.le), hbt_eq t₀ ht₀_mem.1]
      have hxb_ge : 1 + (k / 2) * monomialXi k R t₀ ≤ 1 + (k / 2) * monomialXi k R b := by
        linarith [mul_le_mul_of_nonneg_left hξ_ord.2 (show (0 : ℝ) ≤ k / 2 by linarith)]
      have hxb_le : 1 + (k / 2) * monomialXi k R b ≤ (1 + k) * (1 + (k / 2) * monomialXi k R t₀) :=
        hratio b t₀ (ha0.trans hab.le) ht₀_mem.1 (by
          rw [abs_le]; constructor <;> linarith [hξ_ord.1, hξ_ord.2, hxi_diff.2])
      have hG_pos : 0 < G := by positivity
      have hbase_t0 : 0 ≤ 1 + (k / 2) * monomialXi k R t₀ :=
        add_nonneg zero_le_one (mul_nonneg (by linarith) (hξa0.trans hξ_ord.1))
      constructor
      · have h1 : (1 + (k / 2) * monomialXi k R t₀) ^ (2 / k) ≤
            (1 + (k / 2) * monomialXi k R b) ^ (2 / k) :=
          Real.rpow_le_rpow hbase_t0 hxb_ge (by positivity)
        have hGinv : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hG_ge1
        calc G⁻¹ * (tflat * (1 + (k / 2) * monomialXi k R t₀) ^ (2 / k))
            ≤ 1 * (tflat * (1 + (k / 2) * monomialXi k R t₀) ^ (2 / k)) := by gcongr
          _ ≤ tflat * (1 + (k / 2) * monomialXi k R b) ^ (2 / k) := by rw [one_mul]; gcongr
      · have h1 : (1 + (k / 2) * monomialXi k R b) ^ (2 / k) ≤
            G * (1 + (k / 2) * monomialXi k R t₀) ^ (2 / k) := by
          rw [show G = (1 + k) ^ (2 / k) from rfl,
            ← Real.mul_rpow (by linarith) hbase_t0]
          exact Real.rpow_le_rpow (hbase_t0.trans hxb_ge) hxb_le (by positivity)
        calc tflat * (1 + (k / 2) * monomialXi k R b) ^ (2 / k)
            ≤ tflat * (G * (1 + (k / 2) * monomialXi k R t₀) ^ (2 / k)) := by gcongr
          _ = G * (tflat * (1 + (k / 2) * monomialXi k R t₀) ^ (2 / k)) := by ring
    have hpow_b := rpow_sub_rpow_bounds (p := k - 1) (by linarith) ha0 hab.le
    have hpow_b1 : (b - a) * b ^ (k - 2) ≤ b ^ (k - 1) - a ^ (k - 1) := by
      simpa [show k - 1 - 1 = k - 2 by ring] using hpow_b.1
    have hpow_b2 : b ^ (k - 1) - a ^ (k - 1) ≤ (k - 1) * (b - a) * b ^ (k - 2) := by
      simpa [show k - 1 - 1 = k - 2 by ring] using hpow_b.2
    have hℓ_tau : monomialEll k R t₀ * (t₀ + tflat) ^ (k - 2) = monomialTau k R t₀ := by
      rw [monomialEll_def, monomialTau_def, mul_assoc,
        ← Real.rpow_add (add_pos_of_nonneg_of_pos ht₀_mem.1 htflat_pos)]
      congr 2; ring
    have hG_pos : 0 < G := by positivity
    have hℓ0_pos : 0 < monomialEll k R t₀ := monomialEll_pos hRpos ht₀_mem.1
    have hta0_pos : 0 < t₀ + tflat := add_pos_of_nonneg_of_pos ht₀_mem.1 htflat_pos
    constructor
    · have hb_lo : (β / G) * (t₀ + tflat) ≤ b := by
        calc (β / G) * (t₀ + tflat) = β * (G⁻¹ * (t₀ + tflat)) := by ring
          _ ≤ β * (b + tflat) := by gcongr; exact hbt_cmp.1
          _ ≤ b := hb_ta.1
      have hbp : (β / G) ^ (k - 2) * (t₀ + tflat) ^ (k - 2) ≤ b ^ (k - 2) := by
        rw [← Real.mul_rpow (by positivity) hta0_pos.le]
        exact Real.rpow_le_rpow (by positivity) hb_lo (by linarith)
      calc c₃ * monomialTau k R t₀
          = cN * ((c₁ * monomialEll k R t₀) * ((β / G) ^ (k - 2) * (t₀ + tflat) ^ (k - 2))) := by
              rw [← hℓ_tau]; dsimp only [c₃]; ring
        _ ≤ cN * ((b - a) * b ^ (k - 2)) := by gcongr; exact hlen.1
        _ ≤ cN * (b ^ (k - 1) - a ^ (k - 1)) := by gcongr
        _ ≤ Metric.diam (monomialNormal k '' monomialCap k R j) := hdiam_lo
    · have hb_hi : b ≤ G * (t₀ + tflat) := hb_ta.2.trans hbt_cmp.2
      have hbp : b ^ (k - 2) ≤ G ^ (k - 2) * (t₀ + tflat) ^ (k - 2) := by
        rw [← Real.mul_rpow hG_pos.le hta0_pos.le]
        exact Real.rpow_le_rpow (ha0.trans hab.le) hb_hi (by linarith)
      have hbnn : 0 ≤ b ^ (k - 2) := Real.rpow_nonneg (ha0.trans hab.le) _
      calc Metric.diam (monomialNormal k '' monomialCap k R j)
          ≤ k * (b ^ (k - 1) - a ^ (k - 1)) := hdiam_hi
        _ ≤ k * ((k - 1) * (b - a) * b ^ (k - 2)) := by gcongr
        _ ≤ k * ((k - 1) * (c₂ * monomialEll k R t₀) * (G ^ (k - 2) * (t₀ + tflat) ^ (k - 2))) := by
            gcongr; exact hlen.2
        _ = c₄ * (monomialEll k R t₀ * (t₀ + tflat) ^ (k - 2)) := by dsimp only [c₄]; ring
        _ = c₄ * monomialTau k R t₀ := by rw [hℓ_tau]
  refine ⟨c₁, c₂, c₃, c₄, C_adj, hc₁, hc₂, hc₃, hc₄, le_max_left _ _, hmain, ?_⟩
  intro R hR j hj1
  have hj : j < monomialCapCount k R := Nat.lt_of_succ_lt hj1
  have hshared : monomialCapRight k R j = monomialCapLeft k R (j + 1) := by
    rw [monomialCapRight_def, monomialCapLeft_def]; simp only [hj1, ↓reduceIte]
  set t₀ := monomialCapRight k R j
  have ht₀_j : t₀ ∈ monomialCap k R j := ⟨(monomialCapLeft_lt_right hk hR hj).le, le_rfl⟩
  have ht₀_j1 : t₀ ∈ monomialCap k R (j + 1) :=
    ⟨hshared.ge, hshared.le.trans (monomialCapLeft_lt_right hk hR hj1).le⟩
  have hm1 := hmain R hR j hj t₀ ht₀_j
  have hm2 := hmain R hR (j + 1) hj1 t₀ ht₀_j1
  have hC1 : c₂ / c₁ ≤ C_adj := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : c₄ / c₃ ≤ C_adj := (le_max_right _ _).trans (le_max_right _ _)
  have hCpos : 0 < C_adj := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRpos : 0 < R := by linarith
  have hℓpos : 0 < monomialEll k R t₀ :=
    monomialEll_pos (k := k) hRpos (monomialCap_subset_Icc hk hR hj ht₀_j).1
  have hτpos : 0 < monomialTau k R t₀ :=
    monomialTau_pos (k := k) hRpos (monomialCap_subset_Icc hk hR hj ht₀_j).1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc C_adj⁻¹ * (monomialCapRight k R (j + 1) - monomialCapLeft k R (j + 1))
        ≤ C_adj⁻¹ * (c₂ * monomialEll k R t₀) :=
          mul_le_mul_of_nonneg_left hm2.1.2 (inv_nonneg.mpr hCpos.le)
      _ ≤ (c₂ / c₁)⁻¹ * (c₂ * monomialEll k R t₀) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (div_pos hc₂ hc₁) hC1)
            (mul_nonneg hc₂.le hℓpos.le)
      _ = c₁ * monomialEll k R t₀ := by
          rw [inv_div, ← mul_assoc, div_mul_cancel₀ _ hc₂.ne']
      _ ≤ monomialCapRight k R j - monomialCapLeft k R j := hm1.1.1
  · calc monomialCapRight k R j - monomialCapLeft k R j
        ≤ c₂ * monomialEll k R t₀ := hm1.1.2
      _ = (c₂ / c₁) * (c₁ * monomialEll k R t₀) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc₁.ne']
      _ ≤ C_adj * (monomialCapRight k R (j + 1) - monomialCapLeft k R (j + 1)) :=
          mul_le_mul hC1 hm2.1.1 (mul_nonneg hc₁.le hℓpos.le) hCpos.le
  · calc C_adj⁻¹ * Metric.diam (monomialNormal k '' monomialCap k R (j + 1))
        ≤ C_adj⁻¹ * (c₄ * monomialTau k R t₀) :=
          mul_le_mul_of_nonneg_left hm2.2.2 (inv_nonneg.mpr hCpos.le)
      _ ≤ (c₄ / c₃)⁻¹ * (c₄ * monomialTau k R t₀) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (div_pos hc₄ hc₃) hC2)
            (mul_nonneg hc₄.le hτpos.le)
      _ = c₃ * monomialTau k R t₀ := by
          rw [inv_div, ← mul_assoc, div_mul_cancel₀ _ hc₄.ne']
      _ ≤ Metric.diam (monomialNormal k '' monomialCap k R j) := hm1.2.1
  · calc Metric.diam (monomialNormal k '' monomialCap k R j)
        ≤ c₄ * monomialTau k R t₀ := hm1.2.2
      _ = (c₄ / c₃) * (c₃ * monomialTau k R t₀) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc₃.ne']
      _ ≤ C_adj * Metric.diam (monomialNormal k '' monomialCap k R (j + 1)) :=
          mul_le_mul hC2 hm2.2.1 (mul_nonneg hc₃.le hτpos.le) hCpos.le

/-- Neighborhood separation index $n_{\mathrm{nb}}(k) \ge 3$ for the canonical $\Xi$-partition. -/
def monomialNbCount (_k : ℝ) : ℕ := 3

/-- Definitional unfolding of `monomialNbCount`. -/
lemma monomialNbCount_def (k : ℝ) : monomialNbCount k = 3 := by rfl

lemma three_le_monomialNbCount (k : ℝ) : 3 ≤ monomialNbCount k := by
  rw [monomialNbCount_def]

/-- Angular separation of non-neighboring canonical caps: whenever $|i - j| > n_{\mathrm{nb}}$,
points $u \in \theta_i$ and $v \in \theta_j$ satisfy
$|\mathcal{N}_k(u) - \mathcal{N}_k(v)| \ge c_{\mathrm{sep}}(\tau_i + \tau_j)$. -/
theorem monomialCap_angular_separation {k : ℝ} (hk : 3 ≤ k) :
    ∃ c_sep : ℝ, 0 < c_sep ∧
      ∀ R : ℝ, 1 ≤ R → ∀ i j : ℕ,
        i < monomialCapCount k R → j < monomialCapCount k R →
        monomialNbCount k < Int.natAbs ((i : ℤ) - j) →
        ∀ u ∈ monomialCap k R i, ∀ v ∈ monomialCap k R j,
          c_sep * (Metric.diam (monomialNormal k '' monomialCap k R i) +
              Metric.diam (monomialNormal k '' monomialCap k R j)) ≤
            dist (monomialNormal k u) (monomialNormal k v) := by
  obtain ⟨c₁, c₂, c₃, c₄, C_adj, _, _, hc₃, hc₄, hC1, hcap, hadj⟩ := cap_gauss_diameter_monomial hk
  set cN := (2 * k) / (Real.pi * (1 + k ^ 2))
  have hcN : 0 < cN := by positivity
  have hkpos : 0 < k := by linarith
  have hCpos : 0 < C_adj := by linarith
  set c_sep := cN / (k * C_adj * (1 + c₄ / c₃))
  refine ⟨c_sep, by positivity, fun R hR i j hi hj hfar u hu v hv ↦ ?_⟩
  have hordered : ∀ a b : ℕ, a < monomialCapCount k R → b < monomialCapCount k R →
      a + 2 ≤ b → ∀ x ∈ monomialCap k R a, ∀ y ∈ monomialCap k R b,
        c_sep * (Metric.diam (monomialNormal k '' monomialCap k R a) +
            Metric.diam (monomialNormal k '' monomialCap k R b)) ≤
          dist (monomialNormal k x) (monomialNormal k y) := by
    intro a b ha hb hab x hx y hy
    have hRpos : 0 < R := by linarith
    set m := b - 1
    have hm_succ : m + 1 = b := by omega
    have hm_lt : m + 1 < monomialCapCount k R := hm_succ ▸ hb
    have ha_le_m : a + 1 ≤ m := by omega
    have hx_le : x ≤ monomialCapLeft k R m := by
      have hx1 : x ≤ monomialCapRight k R a := hx.2
      have hxa : monomialCapRight k R a = monomialCapLeft k R (a + 1) := by
        have ha1 : a + 1 < monomialCapCount k R := by omega
        rw [monomialCapRight_def, monomialCapLeft_def]; simp only [ha1, ↓reduceIte]
      have hmono : monomialCapLeft k R (a + 1) ≤ monomialCapLeft k R m :=
        (strictMonoOn_monomialXiInv hk hRpos).monotoneOn (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (by exact_mod_cast ha_le_m)
      linarith
    have hmb_eq : monomialCapRight k R m = monomialCapLeft k R b := by
      rw [monomialCapRight_def, monomialCapLeft_def]; simp only [hm_succ, hb, ↓reduceIte]
    have hmb_le_y : monomialCapRight k R m ≤ y := hmb_eq.le.trans hy.1
    have hxm : 0 ≤ x := (monomialCap_subset_Icc hk hR ha hx).1
    have ham0 : 0 ≤ monomialCapLeft k R m := monomialCapLeft_nonneg hk hR m
    have hbm_lt : monomialCapLeft k R m < monomialCapRight k R m :=
      monomialCapLeft_lt_right hk hR (by omega)
    have hpow_mono : monomialCapRight k R m ^ (k - 1) - monomialCapLeft k R m ^ (k - 1) ≤
        y ^ (k - 1) - x ^ (k - 1) := by
      have h1 : x ^ (k - 1) ≤ monomialCapLeft k R m ^ (k - 1) :=
        Real.rpow_le_rpow hxm hx_le (by linarith)
      have h2 : monomialCapRight k R m ^ (k - 1) ≤ y ^ (k - 1) :=
        Real.rpow_le_rpow (ham0.trans hbm_lt.le) hmb_le_y (by linarith)
      linarith
    have hdiam_m : Metric.diam (monomialNormal k '' monomialCap k R m) ≤
        k * (monomialCapRight k R m ^ (k - 1) - monomialCapLeft k R m ^ (k - 1)) := by
      apply Metric.diam_le_of_forall_dist_le (mul_nonneg hkpos.le
        (sub_nonneg.mpr (Real.rpow_le_rpow ham0 hbm_lt.le (by linarith))))
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [dist_eq_norm]
      have hnp := (normal_param_monomial hk (monomialCap_subset_Icc hk hR (by omega) hp)
        (monomialCap_subset_Icc hk hR (by omega) hq)).2
      have hle : |p ^ (k - 1) - q ^ (k - 1)| ≤
          monomialCapRight k R m ^ (k - 1) - monomialCapLeft k R m ^ (k - 1) := by
        have hp1 := Real.rpow_le_rpow ham0 hp.1 (by linarith : 0 ≤ k - 1)
        have hp2 := Real.rpow_le_rpow (ham0.trans hp.1) hp.2 (by linarith : 0 ≤ k - 1)
        have hq1 := Real.rpow_le_rpow ham0 hq.1 (by linarith : 0 ≤ k - 1)
        have hq2 := Real.rpow_le_rpow (ham0.trans hq.1) hq.2 (by linarith : 0 ≤ k - 1)
        rw [abs_le]; constructor <;> linarith
      exact hnp.trans (mul_le_mul_of_nonneg_left hle hkpos.le)
    have hτa_le : Metric.diam (monomialNormal k '' monomialCap k R a) ≤
        (c₄ / c₃) * Metric.diam (monomialNormal k '' monomialCap k R b) := by
      have h1 := (hcap R hR a ha x hx).2.2
      have h2 := (hcap R hR b hb y hy).2.1
      have hxy : x ≤ y := hx_le.trans (hbm_lt.le.trans hmb_le_y)
      have htm : monomialTau k R x ≤ monomialTau k R y :=
        monomialTau_mono (by linarith) hRpos hxm hxy
      calc Metric.diam (monomialNormal k '' monomialCap k R a)
          ≤ c₄ * monomialTau k R x := h1
        _ ≤ c₄ * monomialTau k R y := by gcongr
        _ = (c₄ / c₃) * (c₃ * monomialTau k R y) := by field_simp
        _ ≤ (c₄ / c₃) * Metric.diam (monomialNormal k '' monomialCap k R b) := by gcongr
    have hτb_m : Metric.diam (monomialNormal k '' monomialCap k R b) ≤
        C_adj * Metric.diam (monomialNormal k '' monomialCap k R m) := by
      have h := (hadj R hR m hm_lt).2.1
      rw [hm_succ] at h
      have hmul := mul_le_mul_of_nonneg_left h hCpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul] at hmul
    have hnp := (normal_param_monomial hk (monomialCap_subset_Icc hk hR ha hx)
      (monomialCap_subset_Icc hk hR hb hy)).1
    rw [dist_eq_norm]
    have hxy_pow : 0 ≤ y ^ (k - 1) - x ^ (k - 1) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hxm (hx_le.trans (hbm_lt.le.trans hmb_le_y)) (by linarith))
    rw [abs_sub_comm, abs_of_nonneg hxy_pow] at hnp
    have hsum : Metric.diam (monomialNormal k '' monomialCap k R a) +
          Metric.diam (monomialNormal k '' monomialCap k R b) ≤
        (1 + c₄ / c₃) * Metric.diam (monomialNormal k '' monomialCap k R b) := by linarith
    have hprod_le : Metric.diam (monomialNormal k '' monomialCap k R a) +
          Metric.diam (monomialNormal k '' monomialCap k R b) ≤
        k * C_adj * (1 + c₄ / c₃) * (y ^ (k - 1) - x ^ (k - 1)) := by
      calc Metric.diam (monomialNormal k '' monomialCap k R a) +
              Metric.diam (monomialNormal k '' monomialCap k R b)
          ≤ (1 + c₄ / c₃) * Metric.diam (monomialNormal k '' monomialCap k R b) := hsum
        _ ≤ (1 + c₄ / c₃) * (C_adj * Metric.diam (monomialNormal k '' monomialCap k R m)) := by
            gcongr
        _ ≤ (1 + c₄ / c₃) * (C_adj * (k *
              (monomialCapRight k R m ^ (k - 1) - monomialCapLeft k R m ^ (k - 1)))) := by gcongr
        _ ≤ (1 + c₄ / c₃) * (C_adj * (k * (y ^ (k - 1) - x ^ (k - 1)))) := by gcongr
        _ = k * C_adj * (1 + c₄ / c₃) * (y ^ (k - 1) - x ^ (k - 1)) := by ring
    calc c_sep * (Metric.diam (monomialNormal k '' monomialCap k R a) +
            Metric.diam (monomialNormal k '' monomialCap k R b))
        ≤ c_sep * (k * C_adj * (1 + c₄ / c₃) * (y ^ (k - 1) - x ^ (k - 1))) := by gcongr
      _ = cN * (y ^ (k - 1) - x ^ (k - 1)) := by dsimp only [c_sep]; field_simp
      _ ≤ ‖monomialNormal k x - monomialNormal k y‖ := hnp
  rw [monomialNbCount_def] at hfar
  rcases le_total i j with hij | hji
  · exact hordered i j hi hj (by omega) u hu v hv
  · rw [add_comm, dist_comm]
    exact hordered j i hj hi (by omega) v hv u hu


end Papers.arxiv_2609_20643
