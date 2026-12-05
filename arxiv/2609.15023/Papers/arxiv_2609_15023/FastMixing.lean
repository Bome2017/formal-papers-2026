module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi,
"From torpid to rapid mixing: group averaging for a weakly interacting Ising star",
arXiv:2609.15023v1, https://arxiv.org/abs/2609.15023v1.
Original paper copyright (c) 2026 Michael C. H. Choi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2609.15023/README.md.
-/

public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.StatisticalMechanics.DobrushinPoincare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2609_15023.Defs

/-!
# Fast Mixing of the Projected and Group-Averaged Ising Star Dynamics

Lower bounds on the spectral gaps of the projected heat-bath scan, the projected Metropolis
chain, and the multiplicatively and additively group-averaged Metropolis kernels for the weakly
interacting Ising star (`arXiv:2609.15023v1`).

## Main declarations

- **Projected heat-bath kernel**: `isingStarHeatBathSite`, `isingStarHeatBathScan`,
  `siteCondDist_isingStarProjDist`, `siteCondDist_isingStarProjDist_true`,
  `siteCondDist_isingStarProjDist_not`, `isingStarHeatBathScan_flip`,
  `isingStarHeatBathScan_eq_zero_of_ne`.
- **Dobrushin matrix bound and heat-bath spectral gap**: `hasDerivAt_half_one_add_tanh_mul`,
  `abs_half_one_add_tanh_mul_sub_le`, `two_mul_le_cosh_sq`,
  `dobrushinMatrix_isingStarProjDist_le`, `sum_dobrushinMatrix_isingStarProjDist_le`,
  `perronRoot_dobrushinMatrix_isingStarProjDist_le`, `spectralGap_isingStarHeatBathScan_ge`,
  `one_div_two_mul_le_spectralGap_isingStarHeatBathScan`.
- **Projected Metropolis spectral gap**: `isingStarHeatBathScan_le_isingStarProjChain`,
  `spectralGap_isingStarProjChain_ge`, `one_div_four_mul_le_spectralGap_isingStarProjChain`.
- **Group-averaged kernel spectral gaps**: `isStochasticMatrix_isingStarMultAvg`,
  `isStochasticMatrix_isingStarAddAvg`, `isReversibleMeasure_spinOrbitGibbs`,
  `isReversibleMeasure_isingStarMultAvg`, `isReversibleMeasure_isingStarAddAvg`,
  `isStationaryMeasure_isingStarMultAvg`, `isStationaryMeasure_isingStarAddAvg`,
  `isingStarMetropolis_div_four_le_isingStarMultAvg`,
  `isingStarMetropolis_div_two_le_isingStarAddAvg`, `isIrreducible_isingStarMultAvg`,
  `isIrreducible_isingStarAddAvg`, `isAperiodic_isingStarMultAvg`,
  `isAperiodic_isingStarAddAvg`, `isPrimitive_isingStarMultAvg`, `isPrimitive_isingStarAddAvg`,
  `l2Inner_isingStarMultAvg_mulVec_nonneg`, `l2Inner_isingStarAddAvg_mulVec_nonneg`,
  `absSpectralGap_isingStarMultAvg`, `absSpectralGap_isingStarAddAvg`,
  `card_fiber_isingStarRelSpin`, `isingStarMultAvg_flipConfig_right_eq_half_self`,
  `half_le_spectralGap_restrictChain_isingStarMultAvg`, `isingStarAddAvg_flipConfig_right`,
  `spectralGap_restrictChain_isingStarAddAvg`, `projChain_isingStarMultAvg`,
  `projChain_isingStarAddAvg`, `spectralGap_projChain_isingStarAddAvg`,
  `quarter_mul_spectralGap_isingStarProjChain_le_isingStarMultAvg`,
  `eighth_mul_spectralGap_isingStarProjChain_le_isingStarAddAvg`.

## Source correspondence

`torpid-to-rapid_v7.tex`:
- Section 2.3 (`\label{subsec:fast}`, `\eqref{eq:field}`–`\eqref{eq:Qoff}`, `\eqref{eq:cij}`–
  `\eqref{eq:alpha}`, Lemma `\label{lem:Qgap}`, lines 369–450): `isingStarHeatBathSite`,
  `isingStarHeatBathScan`, `siteCondDist_isingStarProjDist`,
  `siteCondDist_isingStarProjDist_true`, `siteCondDist_isingStarProjDist_not`,
  `isingStarHeatBathScan_flip`, `isingStarHeatBathScan_eq_zero_of_ne`,
  `hasDerivAt_half_one_add_tanh_mul`, `abs_half_one_add_tanh_mul_sub_le`, `two_mul_le_cosh_sq`,
  `dobrushinMatrix_isingStarProjDist_le`, `sum_dobrushinMatrix_isingStarProjDist_le`,
  `perronRoot_dobrushinMatrix_isingStarProjDist_le`, `spectralGap_isingStarHeatBathScan_ge`,
  `one_div_two_mul_le_spectralGap_isingStarHeatBathScan`.
- Proposition `\label{prop:projectgap}` (`\eqref{eq:comparison}`, lines 452–474):
  `isingStarHeatBathScan_le_isingStarProjChain`, `spectralGap_isingStarProjChain_ge`,
  `one_div_four_mul_le_spectralGap_isingStarProjChain`.
- Section 2.4 (`\label{subsec:averaging}`, Lemma `\label{lem:averaging}`,
  `\eqref{eq:restrictiongaps}`, `\eqref{eq:averagedprojections}`, lines 476–544):
  `isStochasticMatrix_isingStarMultAvg`, `isStochasticMatrix_isingStarAddAvg`,
  `isReversibleMeasure_isingStarMultAvg`, `isReversibleMeasure_isingStarAddAvg`,
  `isIrreducible_isingStarMultAvg`, `isIrreducible_isingStarAddAvg`,
  `isPrimitive_isingStarMultAvg`, `isPrimitive_isingStarAddAvg`,
  `l2Inner_isingStarMultAvg_mulVec_nonneg`, `l2Inner_isingStarAddAvg_mulVec_nonneg`,
  `absSpectralGap_isingStarMultAvg`, `absSpectralGap_isingStarAddAvg`,
  `card_fiber_isingStarRelSpin`, `half_le_spectralGap_restrictChain_isingStarMultAvg`,
  `spectralGap_restrictChain_isingStarAddAvg`, `projChain_isingStarMultAvg`,
  `projChain_isingStarAddAvg`, `spectralGap_projChain_isingStarAddAvg`,
  `quarter_mul_spectralGap_isingStarProjChain_le_isingStarMultAvg`,
  `eighth_mul_spectralGap_isingStarProjChain_le_isingStarAddAvg`.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2609_15023

private lemma nontrivial_boolFun_of_pos {m : ℕ} (hm : 0 < m) : Nontrivial (Fin m → Bool) :=
  ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by
    have h0 := congrFun h ⟨0, hm⟩
    simp at h0⟩⟩

/-! ### 1. Random-scan heat-bath kernel on the projected space -/

section ProjectedHeatBath

variable {d : ℕ}

/-- Single-site heat-bath transition matrix $B_i$ on `Fin (d - 1) → Bool` resampling leaf spin $i$
from its conditional distribution under `isingStarProjDist β K`. -/
noncomputable def isingStarHeatBathSite (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (i : Fin (d - 1)) : Matrix (Fin (d - 1) → Bool) (Fin (d - 1) → Bool) ℝ :=
  heatBathSite (isingStarProjDist β K) i

theorem isingStarHeatBathSite_def (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (i : Fin (d - 1)) :
    isingStarHeatBathSite β K i = heatBathSite (isingStarProjDist β K) i := rfl

@[simp, grind =]
theorem isingStarHeatBathSite_apply (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (i : Fin (d - 1)) (z w : Fin (d - 1) → Bool) :
    isingStarHeatBathSite β K i z w = heatBathSite (isingStarProjDist β K) i z w := rfl

/-- Random-scan heat-bath transition matrix $Q_\beta$ on `Fin (d - 1) → Bool` under
`isingStarProjDist β K`. -/
noncomputable def isingStarHeatBathScan (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    Matrix (Fin (d - 1) → Bool) (Fin (d - 1) → Bool) ℝ :=
  heatBathScan (isingStarProjDist β K)

theorem isingStarHeatBathScan_def (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    isingStarHeatBathScan β K = heatBathScan (isingStarProjDist β K) := rfl

@[simp, grind =]
theorem isingStarHeatBathScan_apply (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (z w : Fin (d - 1) → Bool) :
    isingStarHeatBathScan β K z w = heatBathScan (isingStarProjDist β K) z w := rfl

/-- Single-site conditional probability formula under `isingStarProjDist β K` for symmetric `K`:
$\overline{\pi_\beta}(Z_i = s(b) \mid Z_{-i} = z_{-i}) =
\exp(\beta s(b) h_i(z_{-i})) / (2 \cosh(\beta h_i(z_{-i})))$. -/
theorem siteCondDist_isingStarProjDist {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    (hK_symm : K.IsSymm) (β : ℝ) (z : Fin (d - 1) → Bool) (i : Fin (d - 1)) (b : Bool) :
    siteCondDist (isingStarProjDist β K) i z b =
      Real.exp (β * isingSpin b * isingStarLocalField K z i) /
        (2 * Real.cosh (β * isingStarLocalField K z i)) := by
  have hd0 : 0 < d := by have := i.isLt; omega
  let zT : Fin (d - 1) → Bool := Function.update z i true
  let zF : Fin (d - 1) → Bool := Function.update z i false
  have hzF : zF = isingFlipSite zT i := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [zF, zT]
    · simp [zF, zT, hj]
  have hfield : isingStarLocalField K zT i = isingStarLocalField K z i := by
    rw [isingStarLocalField_def, isingStarLocalField_def]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only [zT]
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hinc := isingStarRelSum_add_relInteraction_isingFlipSite_sub hK_symm zT i
  rw [← hzF, show zT i = true from Function.update_self i true z, isingSpin_true, mul_one,
    hfield] at hinc
  set ET : ℝ := isingStarRelSum zT + isingStarRelInteraction K zT
  set EF : ℝ := isingStarRelSum zF + isingStarRelInteraction K zF
  set h : ℝ := isingStarLocalField K z i
  set c : ℝ := 2 * Real.exp (β * (ET - h)) / isingStarPartition β K
  have hc_ne : c ≠ 0 := by
    have hZ : isingStarPartition β K ≠ 0 := (isingStarPartition_pos β K).ne'
    exact div_ne_zero (mul_ne_zero two_ne_zero (Real.exp_pos _).ne') hZ
  have hμT : isingStarProjDist β K zT = c * Real.exp (β * h) := by
    rw [isingStarProjDist_apply hd0]
    dsimp only [c]
    rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
    congr 2; congr 1
    dsimp only [ET]; ring
  have hμF : isingStarProjDist β K zF = c * Real.exp (-(β * h)) := by
    rw [isingStarProjDist_apply hd0]
    dsimp only [c]
    rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
    congr 2; congr 1
    dsimp only [EF, ET] at hinc ⊢; linear_combination β * hinc
  have hmass : siteCondMass (isingStarProjDist β K) i z =
      c * (2 * Real.cosh (β * h)) := by
    rw [siteCondMass_def, Fintype.sum_bool]
    change isingStarProjDist β K zT + isingStarProjDist β K zF = _
    rw [hμT, hμF, ← mul_add, Real.cosh_eq]
    ring
  rw [siteCondDist_def, hmass]
  cases b
  · change isingStarProjDist β K zF / (c * (2 * Real.cosh (β * h))) = _
    rw [hμF, mul_div_mul_left _ _ hc_ne, isingSpin_false]
    congr 1; congr 1; ring
  · change isingStarProjDist β K zT / (c * (2 * Real.cosh (β * h))) = _
    rw [hμT, mul_div_mul_left _ _ hc_ne, isingSpin_true, mul_one]

/-- Positive-spin conditional probability $p_i(z_{-i}) = (1 + \tanh(\beta h_i(z_{-i}))) / 2$ for
symmetric `K`. -/
theorem siteCondDist_isingStarProjDist_true {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    (hK_symm : K.IsSymm) (β : ℝ) (z : Fin (d - 1) → Bool) (i : Fin (d - 1)) :
    siteCondDist (isingStarProjDist β K) i z true =
      (1 + Real.tanh (β * isingStarLocalField K z i)) / 2 := by
  rw [siteCondDist_isingStarProjDist hK_symm, isingSpin_true, mul_one,
    Real.tanh_eq_sinh_div_cosh]
  set u : ℝ := β * isingStarLocalField K z i
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [← Real.cosh_add_sinh u]
  field_simp [hcosh]

/-- Spin-flip conditional probability
$\overline{\pi_\beta}(Z_i = -z_i \mid Z_{-i} = z_{-i}) = (1 + \exp(2 \beta z_i h_i(z_{-i})))^{-1}$
for symmetric `K`. -/
theorem siteCondDist_isingStarProjDist_not {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    (hK_symm : K.IsSymm) (β : ℝ) (z : Fin (d - 1) → Bool) (i : Fin (d - 1)) :
    siteCondDist (isingStarProjDist β K) i z (!z i) =
      1 / (1 + Real.exp (2 * β * isingSpin (z i) * isingStarLocalField K z i)) := by
  rw [siteCondDist_isingStarProjDist hK_symm, isingSpin_not, Real.cosh_eq]
  set x : ℝ := β * isingSpin (z i) * isingStarLocalField K z i
  have hcosh_eq : 2 * ((Real.exp (β * isingStarLocalField K z i) +
      Real.exp (-(β * isingStarLocalField K z i))) / 2) = Real.exp x + Real.exp (-x) := by
    have hsum : Real.exp (β * isingStarLocalField K z i) +
        Real.exp (-(β * isingStarLocalField K z i)) = Real.exp x + Real.exp (-x) := by
      cases hz : z i
      · simp [x, hz, add_comm]
      · simp [x, hz]
    linarith
  rw [hcosh_eq,
    show β * -isingSpin (z i) * isingStarLocalField K z i = -x by dsimp only [x]; ring,
    show 2 * β * isingSpin (z i) * isingStarLocalField K z i = 2 * x by dsimp only [x]; ring]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, show (2 : ℝ) * x = x + x by ring, Real.exp_add]
  field_simp [hexp_pos.ne']
  ring

/-- Off-diagonal single-flip transition entry of `isingStarHeatBathScan β K` for symmetric `K`:
$Q_\beta(z, z^{(i)}) = ((d - 1)(1 + \exp(2 \beta z_i h_i(z_{-i}))))^{-1}$. -/
theorem isingStarHeatBathScan_flip {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    (hK_symm : K.IsSymm) (β : ℝ) (z : Fin (d - 1) → Bool) (i : Fin (d - 1)) :
    isingStarHeatBathScan β K z (isingFlipSite z i) =
      1 / (((d - 1 : ℕ) : ℝ) *
        (1 + Real.exp (2 * β * isingSpin (z i) * isingStarLocalField K z i))) := by
  have hne : (!z i) ≠ z i := by cases z i <;> decide
  rw [isingStarHeatBathScan_apply, isingFlipSite_def,
    heatBathScan_apply_update_of_ne (isingStarProjDist β K) z i hne,
    Fintype.card_fin, siteCondDist_isingStarProjDist_not hK_symm, inv_eq_one_div,
    one_div_mul_one_div]

/-- Off-diagonal entries of `isingStarHeatBathScan β K` vanish outside single-coordinate flips. -/
theorem isingStarHeatBathScan_eq_zero_of_ne (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    {z w : Fin (d - 1) → Bool} (hwz : w ≠ z) (hflip : ∀ i : Fin (d - 1), w ≠ isingFlipSite z i) :
    isingStarHeatBathScan β K z w = 0 := by
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hwz
  obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp (hflip i₁)
  have h12 : i₁ ≠ i₂ := by
    rintro rfl
    rw [isingFlipSite_same] at hi₂
    cases h1 : w i₁ <;> cases h2 : z i₁ <;> simp_all
  have hw2 : w i₂ ≠ z i₂ := by simpa [isingFlipSite_ne z h12.symm] using hi₂
  rw [isingStarHeatBathScan_apply]
  exact heatBathScan_apply_eq_zero_of_ne_of_ne (isingStarProjDist β K) h12 hi₁ hw2

end ProjectedHeatBath

/-! ### 2. Dobrushin matrix bound and spectral gap of `isingStarHeatBathScan` -/

section DobrushinAndQGap

/-- Derivative of $u \mapsto (1 + \tanh(\beta u)) / 2$: equals $(\beta / 2) / \cosh(\beta u)^2$. -/
theorem hasDerivAt_half_one_add_tanh_mul (β u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.tanh (β * t)) / 2)
      ((β / 2) / Real.cosh (β * u) ^ 2) u := by
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sinh (β * t)) (Real.cosh (β * u) * β) u :=
    (Real.hasDerivAt_sinh (β * u)).comp u (by simpa using (hasDerivAt_id' u).const_mul β)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cosh (β * t)) (Real.sinh (β * u) * β) u :=
    (Real.hasDerivAt_cosh (β * u)).comp u (by simpa using (hasDerivAt_id' u).const_mul β)
  have htanh : HasDerivAt (fun t : ℝ ↦ Real.tanh (β * t)) (β / Real.cosh (β * u) ^ 2) u := by
    have hdiv := hsin.div hcos (Real.cosh_pos (β * u)).ne'
    change HasDerivAt (fun t : ℝ ↦ Real.sinh (β * t) / Real.cosh (β * t)) _ u at hdiv
    have hfun : (fun t : ℝ ↦ Real.sinh (β * t) / Real.cosh (β * t)) =
        fun t : ℝ ↦ Real.tanh (β * t) := funext fun t ↦ (Real.tanh_eq_sinh_div_cosh (β * t)).symm
    rw [hfun] at hdiv
    convert hdiv using 1
    have hsq := Real.cosh_sq_sub_sinh_sq (β * u)
    rw [show Real.cosh (β * u) * β * Real.cosh (β * u) -
        Real.sinh (β * u) * (Real.sinh (β * u) * β) =
      β * (Real.cosh (β * u) ^ 2 - Real.sinh (β * u) ^ 2) by ring, hsq, mul_one]
  convert ((htanh.const_add (1 : ℝ)).div_const (2 : ℝ)) using 1
  ring

/-- Mean-value Lipschitz bound for $u \mapsto (1 + \tanh(\beta u)) / 2$ on $[a, \infty)$
with $a \ge 0$ and $\beta \ge 0$. -/
theorem abs_half_one_add_tanh_mul_sub_le {a β u v : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hu : a ≤ u) (hv : a ≤ v) :
    |(1 + Real.tanh (β * u)) / 2 - (1 + Real.tanh (β * v)) / 2| ≤
      (β / 2) * |u - v| / Real.cosh (β * a) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ (1 + Real.tanh (β * t)) / 2
  have hlt : ∀ {x y : ℝ}, a ≤ x → x < y → |f x - f y| ≤ (β / 2) * |x - y| / Real.cosh (β * a) ^ 2 :=
    fun {x y} hax hxy ↦ by
      have hdiff : ∀ t, HasDerivAt f ((β / 2) / Real.cosh (β * t) ^ 2) t :=
        fun t ↦ hasDerivAt_half_one_add_tanh_mul β t
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hxy
        (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hdiff t)
      have hac : β * a ≤ β * c := mul_le_mul_of_nonneg_left (hax.trans hc.1.le) hβ
      have hcosh : Real.cosh (β * a) ≤ Real.cosh (β * c) := Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg hβ ha), abs_of_nonneg (mul_nonneg hβ (ha.trans (hax.trans
          hc.1.le)))]; exact hac)
      have hcosh_sq : Real.cosh (β * a) ^ 2 ≤ Real.cosh (β * c) ^ 2 :=
        pow_le_pow_left₀ (Real.cosh_pos _).le hcosh 2
      have hfy : f x - f y = -(((β / 2) / Real.cosh (β * c) ^ 2) * (y - x)) := by
        rw [hslope]
        have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
        field_simp [hne]; ring
      rw [hfy, abs_neg, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm x y,
        abs_of_pos (sub_pos.mpr hxy), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (Real.cosh_pos _) 2) hcosh_sq
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt hu huv
  · simp
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact hlt hv hvu

/-- Elementary hyperbolic bound $2 u \le \cosh(u)^2$ for all $u \ge 0$. -/
theorem two_mul_le_cosh_sq {u : ℝ} (hu : 0 ≤ u) : 2 * u ≤ Real.cosh u ^ 2 := by
  have hsinh : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu
  have hsq : u ^ 2 ≤ Real.sinh u ^ 2 := pow_le_pow_left₀ hu hsinh 2
  rw [Real.cosh_sq']
  nlinarith [sq_nonneg (u - 1)]

/-- Entrywise Dobrushin interdependence bound for `isingStarProjDist β K`: for distinct
$i \ne j$, $C_{i, j}^{(\beta)} \le \beta |K_{i, j}| / \cosh^2(\beta(1 - \kappa(K)))$. -/
theorem dobrushinMatrix_isingStarProjDist_le {d : ℕ} {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    (hK_symm : K.IsSymm) {β : ℝ} (hβ : 0 ≤ β) (hκ : isingStarKappa K ≤ 1 / 2)
    {i j : Fin (d - 1)} (hij : i ≠ j) :
    dobrushinMatrix (isingStarProjDist β K) i j ≤
      β * |K i j| / Real.cosh (β * (1 - isingStarKappa K)) ^ 2 := by
  have hd0 : 0 < d := by have := i.isLt; omega
  rw [dobrushinMatrix_bool_eq_sup'_abs_flip (isingStarProjDist_pos hd0 β K) hij]
  refine Finset.sup'_le _ _ fun z _ ↦ ?_
  rw [siteCondDist_isingStarProjDist_true hK_symm, siteCondDist_isingStarProjDist_true hK_symm]
  have hdiff : isingStarLocalField K z i - isingStarLocalField K (Function.update z j (!z j)) i =
      2 * K i j * isingSpin (z j) := by
    rw [isingStarLocalField_def, isingStarLocalField_def, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib,
      show (∑ k ∈ Finset.univ.erase i,
          (K i k * isingSpin (z k) - K i k * isingSpin (Function.update z j (!z j) k))) =
        ∑ k ∈ Finset.univ.erase i,
          (K i k * isingSpin (z k) - K i k * isingSpin (Function.update z j (!z j) k)) from rfl]
    rw [Finset.sum_eq_single j]
    · rw [Function.update_self, isingSpin_not]; ring
    · intro k _ hkj
      rw [Function.update_of_ne hkj, sub_self]
    · intro hj
      exact absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hj
  have habs : |isingStarLocalField K z i - isingStarLocalField K (Function.update z j (!z j)) i| =
      2 * |K i j| := by
    rw [hdiff, abs_mul, abs_mul, abs_of_pos two_pos, abs_isingSpin, mul_one]
  have hmv := abs_half_one_add_tanh_mul_sub_le (a := 1 - isingStarKappa K) (by linarith) hβ
    (one_sub_isingStarKappa_le_isingStarLocalField K z i)
    (one_sub_isingStarKappa_le_isingStarLocalField K (Function.update z j (!z j)) i)
  rw [habs] at hmv
  exact hmv.trans_eq (by ring)

/-- Uniform row-sum bound for `dobrushinMatrix (isingStarProjDist β K)`: every row sum is at most
$\kappa(K) / (2(1 - \kappa(K)))$ for symmetric `K`, $\beta \ge 0$, and $\kappa(K) \le 1 / 2$. -/
theorem sum_dobrushinMatrix_isingStarProjDist_le {d : ℕ}
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) {β : ℝ} (hβ : 0 ≤ β)
    (hκ : isingStarKappa K ≤ 1 / 2) (i : Fin (d - 1)) :
    (∑ j : Fin (d - 1), dobrushinMatrix (isingStarProjDist β K) i j) ≤
      isingStarKappa K / (2 * (1 - isingStarKappa K)) := by
  have hrow : (∑ j : Fin (d - 1), dobrushinMatrix (isingStarProjDist β K) i j) ≤
      (β / Real.cosh (β * (1 - isingStarKappa K)) ^ 2) * isingStarKappa K := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dobrushinMatrix_diag, zero_add]
    calc ∑ j ∈ Finset.univ.erase i, dobrushinMatrix (isingStarProjDist β K) i j
        ≤ ∑ j ∈ Finset.univ.erase i,
            β * |K i j| / Real.cosh (β * (1 - isingStarKappa K)) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦
            dobrushinMatrix_isingStarProjDist_le hK_symm hβ hκ (Finset.mem_erase.mp hj).1.symm
      _ = (β / Real.cosh (β * (1 - isingStarKappa K)) ^ 2) *
            ∑ j ∈ Finset.univ.erase i, |K i j| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (β / Real.cosh (β * (1 - isingStarKappa K)) ^ 2) * isingStarKappa K :=
          mul_le_mul_of_nonneg_left (sum_erase_abs_le_isingStarKappa K i) (by positivity)
  have hκ_pos : 0 < 1 - isingStarKappa K := by linarith
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · simp only [zero_div, zero_mul] at hrow
    exact hrow.trans (div_nonneg (isingStarKappa_nonneg K) (by positivity))
  · have hcosh := two_mul_le_cosh_sq (mul_nonneg hβ_pos.le hκ_pos.le)
    have hdiv : β / Real.cosh (β * (1 - isingStarKappa K)) ^ 2 ≤
        1 / (2 * (1 - isingStarKappa K)) := by
      calc β / Real.cosh (β * (1 - isingStarKappa K)) ^ 2
          ≤ β / (2 * (β * (1 - isingStarKappa K))) :=
            div_le_div_of_nonneg_left hβ_pos.le (by positivity) hcosh
        _ = 1 / (2 * (1 - isingStarKappa K)) := by field_simp [hβ_pos.ne']
    exact hrow.trans
      ((mul_le_mul_of_nonneg_right hdiv (isingStarKappa_nonneg K)).trans_eq (by ring))

/-- Perron-root bound $\rho(C_\beta) \le \kappa(K) / (2(1 - \kappa(K)))$ for
`dobrushinMatrix (isingStarProjDist β K)` (`2 ≤ d`, symmetric `K`, $\beta \ge 0$,
$\kappa(K) \le 1 / 2$). -/
theorem perronRoot_dobrushinMatrix_isingStarProjDist_le {d : ℕ} (hd : 2 ≤ d)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) {β : ℝ} (hβ : 0 ≤ β)
    (hκ : isingStarKappa K ≤ 1 / 2) :
    Matrix.perronRoot (dobrushinMatrix (isingStarProjDist β K)) ≤
      isingStarKappa K / (2 * (1 - isingStarKappa K)) := by
  have : Nonempty (Fin (d - 1)) := Fin.pos_iff_nonempty.mp (by omega)
  exact perronRoot_le_of_row_sum_le (dobrushinMatrix_nonneg _)
    (sum_dobrushinMatrix_isingStarProjDist_le hK_symm hβ hκ)

/-- Spectral gap lower bound for the projected heat-bath scan (`3 ≤ d`, symmetric `K`,
$\kappa(K) \le 1 / 2$, $\beta \ge 0$): $(1 - \kappa(K)) / (d - 1) \le \mathrm{gap}(Q_\beta)$. -/
theorem spectralGap_isingStarHeatBathScan_ge {d : ℕ} (hd : 3 ≤ d)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {β : ℝ} (hβ : 0 ≤ β) :
    (1 - isingStarKappa K) / ((d - 1 : ℕ) : ℝ) ≤ (isingStarHeatBathScan β K).spectralGap := by
  have hd0 : 0 < d := by omega
  have hd1 : 0 < d - 1 := by omega
  have : Nonempty (Fin (d - 1)) := Fin.pos_iff_nonempty.mp hd1
  have : Nontrivial (Fin (d - 1) → Bool) := nontrivial_boolFun_of_pos hd1
  have hwu := one_sub_perronRoot_div_card_le_one_sub_secondEigenvalue_heatBathScan
    (isProbDist_isingStarProjDist β K) (isingStarProjDist_pos hd0 β K)
  have hperron : Matrix.perronRoot (dobrushinMatrix (isingStarProjDist β K)) ≤ isingStarKappa K :=
    (perronRoot_dobrushinMatrix_isingStarProjDist_le (by omega) hK_symm hβ hκ).trans
      (div_le_self (isingStarKappa_nonneg K) (by linarith))
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd1
  rw [Fintype.card_fin] at hwu
  rw [Matrix.spectralGap_def, isingStarHeatBathScan_def]
  exact (div_le_div_of_nonneg_right (by linarith) hd1_pos.le).trans hwu

/-- Uniform spectral gap lower bound $1 / (2(d - 1)) \le \mathrm{gap}(Q_\beta)$ (`3 ≤ d`,
symmetric `K`, $\kappa(K) \le 1 / 2$, $\beta \ge 0$). -/
theorem one_div_two_mul_le_spectralGap_isingStarHeatBathScan {d : ℕ} (hd : 3 ≤ d)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {β : ℝ} (hβ : 0 ≤ β) :
    1 / (2 * ((d - 1 : ℕ) : ℝ)) ≤ (isingStarHeatBathScan β K).spectralGap := by
  have hd1 : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact (show 1 / (2 * ((d - 1 : ℕ) : ℝ)) ≤ (1 - isingStarKappa K) / ((d - 1 : ℕ) : ℝ) by
    rw [show 1 / (2 * ((d - 1 : ℕ) : ℝ)) = (1 / 2 : ℝ) / ((d - 1 : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hd1).trans
    (spectralGap_isingStarHeatBathScan_ge hd hK_symm hκ hβ)

end DobrushinAndQGap

/-! ### 3. Spectral gap lower bound for the projected Metropolis chain -/

section ProjectedChainGap

/-- Off-diagonal transition comparison $\frac{d - 1}{2d} Q_\beta(z, w) \le \overline{P_\beta}(z, w)$
for $z \ne w$ (`3 ≤ d`, symmetric `K`). -/
theorem isingStarHeatBathScan_le_isingStarProjChain {d : ℕ} (hd : 3 ≤ d)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) (β : ℝ)
    {z w : Fin (d - 1) → Bool} (hzw : z ≠ w) :
    (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) * isingStarHeatBathScan β K z w ≤
      isingStarProjChain β K z w := by
  have hd0 : 0 < d := by omega
  have hd1 : 0 < d - 1 := by omega
  by_cases hflip : ∃ i : Fin (d - 1), w = isingFlipSite z i
  · obtain ⟨i, rfl⟩ := hflip
    rw [isingStarHeatBathScan_flip hK_symm, isingStarProjChain_flip hd hK_symm]
    set x : ℝ := 2 * β * isingSpin (z i) * isingStarLocalField K z i
    have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
    have hsimp : (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) *
          (1 / (((d - 1 : ℕ) : ℝ) * (1 + Real.exp x))) =
        (1 / (2 * (d : ℝ))) * (1 / (1 + Real.exp x)) := by
      field_simp [hd1_ne]
    have hmin : 1 / (1 + Real.exp x) ≤ min 1 (Real.exp (-x)) := by
      refine le_min ?_ ?_
      · exact div_le_one_of_le₀ (by linarith [Real.exp_pos x]) (by positivity)
      · rw [Real.exp_neg, ← one_div]
        exact div_le_div_of_nonneg_left zero_le_one (Real.exp_pos x) (by linarith)
    rw [hsimp, show -2 * β * isingSpin (z i) * isingStarLocalField K z i = -x by
      dsimp only [x]; ring]
    exact mul_le_mul_of_nonneg_left hmin (by positivity)
  · push Not at hflip
    rw [isingStarHeatBathScan_eq_zero_of_ne β K hzw.symm hflip, mul_zero]
    exact (isStochasticMatrix_isingStarProjChain hd0 β K).nonneg z w

/-- Spectral gap lower bound for the projected Metropolis chain (`3 ≤ d`, symmetric `K`,
$\kappa(K) \le 1 / 2$, $\beta \ge 0$):
$(1 - \kappa(K)) / (2d) \le \mathrm{gap}(\overline{P_\beta})$. -/
theorem spectralGap_isingStarProjChain_ge {d : ℕ} (hd : 3 ≤ d)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {β : ℝ} (hβ : 0 ≤ β) :
    (1 - isingStarKappa K) / (2 * (d : ℝ)) ≤ (isingStarProjChain β K).spectralGap := by
  have hd0 : 0 < d := by omega
  have hd1 : 0 < d - 1 := by omega
  have : Nonempty (Fin (d - 1)) := Fin.pos_iff_nonempty.mp hd1
  have : Nontrivial (Fin (d - 1) → Bool) := nontrivial_boolFun_of_pos hd1
  have hQstoch : IsStochasticMatrix (isingStarHeatBathScan β K) := by
    rw [isingStarHeatBathScan_def]
    exact isStochasticMatrix_heatBathScan (isingStarProjDist_pos hd0 β K)
  have hQrev : IsReversibleMeasure (isingStarHeatBathScan β K) (isingStarProjDist β K) := by
    rw [isingStarHeatBathScan_def]
    exact isReversibleMeasure_heatBathScan (isingStarProjDist β K)
  have hcomp := Matrix.mul_spectralGap_le_of_offDiag_le
    (c := ((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) (by positivity)
    (isStochasticMatrix_isingStarProjChain hd0 β K)
    (isReversibleMeasure_isingStarProjChain hd0 β K)
    hQstoch hQrev (isProbDist_isingStarProjDist β K) (isingStarProjDist_pos hd0 β K)
    fun z w hzw ↦ isingStarHeatBathScan_le_isingStarProjChain hd hK_symm β hzw
  have hQgap := spectralGap_isingStarHeatBathScan_ge hd hK_symm hκ hβ
  have hmul := (mul_le_mul_of_nonneg_left hQgap (by positivity :
    0 ≤ ((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ)))).trans hcomp
  have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
  rwa [show (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) * ((1 - isingStarKappa K) / ((d - 1 : ℕ) : ℝ)) =
    (1 - isingStarKappa K) / (2 * (d : ℝ)) by field_simp [hd1_ne]] at hmul

/-- Uniform spectral gap lower bound $1 / (4d) \le \mathrm{gap}(\overline{P_\beta})$ (`3 ≤ d`,
symmetric `K`, $\kappa(K) \le 1 / 2$, $\beta \ge 0$). -/
theorem one_div_four_mul_le_spectralGap_isingStarProjChain {d : ℕ} (hd : 3 ≤ d)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {β : ℝ} (hβ : 0 ≤ β) :
    1 / (4 * (d : ℝ)) ≤ (isingStarProjChain β K).spectralGap := by
  exact (show 1 / (4 * (d : ℝ)) ≤ (1 - isingStarKappa K) / (2 * (d : ℝ)) by
    rw [show 1 / (4 * (d : ℝ)) = (1 / 2 : ℝ) / (2 * (d : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
    (spectralGap_isingStarProjChain_ge hd hK_symm hκ hβ)

end ProjectedChainGap

/-! ### 4. Spectral gaps of the group-averaged Metropolis kernels -/

section AveragedKernels

section BasicProperties

variable {d : ℕ}

/-- For `0 < d`, `isingStarMultAvg β K` is row-stochastic. -/
theorem isStochasticMatrix_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : IsStochasticMatrix (isingStarMultAvg β K) := by
  rw [isingStarMultAvg_def]
  exact ((isStochasticMatrix_spinOrbitGibbs d).mul
    (isStochasticMatrix_isingStarMetropolis hd β K)).mul (isStochasticMatrix_spinOrbitGibbs d)

/-- For `0 < d`, `isingStarAddAvg β K` is row-stochastic. -/
theorem isStochasticMatrix_isingStarAddAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : IsStochasticMatrix (isingStarAddAvg β K) := by
  have hP := isStochasticMatrix_isingStarMetropolis hd β K
  have hG := isStochasticMatrix_spinOrbitGibbs d
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [isingStarAddAvg_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (add_nonneg (hP.nonneg x y) (hG.nonneg x y))
  · simp only [isingStarAddAvg_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hP.row_sum x, hG.row_sum x]
    norm_num

/-- `spinOrbitGibbs d` satisfies detailed balance with respect to `isingStarGibbs β K`. -/
theorem isReversibleMeasure_spinOrbitGibbs (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    IsReversibleMeasure (spinOrbitGibbs d) (isingStarGibbs β K) := fun x y ↦ by
  simp only [spinOrbitGibbs_apply]
  by_cases hyx : x = y
  · subst hyx; rfl
  · have hiff : (y = flipConfig x) ↔ (x = flipConfig y) :=
      ⟨fun h ↦ by rw [h, flipConfig_flipConfig], fun h ↦ by rw [h, flipConfig_flipConfig]⟩
    by_cases hyf : y = flipConfig x
    · subst hyf
      simp only [flipConfig_flipConfig, isingStarGibbs_flipConfig, ↓reduceIte, eq_comm]
    · have hxf : x ≠ flipConfig y := fun h ↦ hyf (hiff.mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hyx),
        ite_eq_right_iff.mpr fun h ↦ absurd h hyf,
        ite_eq_right_iff.mpr fun h ↦ absurd h hxf]
      ring

/-- `isingStarMultAvg β K` is reversible with respect to `isingStarGibbs β K`. -/
theorem isReversibleMeasure_isingStarMultAvg (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    IsReversibleMeasure (isingStarMultAvg β K) (isingStarGibbs β K) := by
  have hπ := isingStarGibbs_pos β K
  rw [isReversibleMeasure_iff_weightedAdjoint_eq hπ, isingStarMultAvg_def,
    weightedAdjoint_mul (fun x ↦ (hπ x).ne'), weightedAdjoint_mul (fun x ↦ (hπ x).ne'),
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ _).mp (isReversibleMeasure_spinOrbitGibbs β K),
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ _).mp
      (isReversibleMeasure_isingStarMetropolis β K), Matrix.mul_assoc]

/-- `isingStarAddAvg β K` is reversible with respect to `isingStarGibbs β K`. -/
theorem isReversibleMeasure_isingStarAddAvg (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    IsReversibleMeasure (isingStarAddAvg β K) (isingStarGibbs β K) := fun x y ↦ by
  simp only [isingStarAddAvg_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have h1 := isReversibleMeasure_isingStarMetropolis β K x y
  have h2 := isReversibleMeasure_spinOrbitGibbs β K x y
  linarith

/-- For `0 < d`, `isingStarGibbs β K` is stationary for `isingStarMultAvg β K`. -/
theorem isStationaryMeasure_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    IsStationaryMeasure (isingStarMultAvg β K) (isingStarGibbs β K) :=
  (isReversibleMeasure_isingStarMultAvg β K).isStationaryMeasure
    (isStochasticMatrix_isingStarMultAvg hd β K)

/-- For `0 < d`, `isingStarGibbs β K` is stationary for `isingStarAddAvg β K`. -/
theorem isStationaryMeasure_isingStarAddAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    IsStationaryMeasure (isingStarAddAvg β K) (isingStarGibbs β K) :=
  (isReversibleMeasure_isingStarAddAvg β K).isStationaryMeasure
    (isStochasticMatrix_isingStarAddAvg hd β K)

end BasicProperties

section MinorizationAndSpectrum

variable {d : ℕ}

/-- Entrywise minorization $\frac{1}{4} P_\beta(x, y) \le (G P_\beta G)(x, y)$ (`0 < d`). -/
theorem isingStarMetropolis_div_four_le_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (x y : Fin d → Bool) :
    (1 / 4 : ℝ) * isingStarMetropolis β K x y ≤ isingStarMultAvg β K x y := by
  have hP := (isStochasticMatrix_isingStarMetropolis hd β K).nonneg
  have hG := (isStochasticMatrix_spinOrbitGibbs d).nonneg
  rw [isingStarMultAvg_def, Matrix.mul_apply]
  have hterm : ((spinOrbitGibbs d * isingStarMetropolis β K) x y) * spinOrbitGibbs d y y ≤
      ∑ z : Fin d → Bool, (spinOrbitGibbs d * isingStarMetropolis β K) x z * spinOrbitGibbs d z y :=
    Finset.single_le_sum (fun z _ ↦ mul_nonneg (by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hG x w) (hP w z)) (hG z y))
      (Finset.mem_univ y)
  have hterm2 : spinOrbitGibbs d x x * isingStarMetropolis β K x y ≤
      (spinOrbitGibbs d * isingStarMetropolis β K) x y := by
    rw [Matrix.mul_apply]
    exact Finset.single_le_sum (fun w _ ↦ mul_nonneg (hG x w) (hP w y)) (Finset.mem_univ x)
  have hle := (mul_le_mul_of_nonneg_right hterm2 (hG y y)).trans hterm
  rw [spinOrbitGibbs_self hd x, spinOrbitGibbs_self hd y] at hle
  linarith

/-- Entrywise minorization $\frac{1}{2} P_\beta(x, y) \le \frac{1}{2}(P_\beta + G)(x, y)$. -/
theorem isingStarMetropolis_div_two_le_isingStarAddAvg (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (x y : Fin d → Bool) :
    (1 / 2 : ℝ) * isingStarMetropolis β K x y ≤ isingStarAddAvg β K x y := by
  rw [isingStarAddAvg_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  linarith [(isStochasticMatrix_spinOrbitGibbs d).nonneg x y]

private lemma pow_smul_le_pow_of_le {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {c : ℝ} (hc : 0 ≤ c) (hP : ∀ x y, 0 ≤ P x y)
    (hle : ∀ x y, c * P x y ≤ Q x y) :
    ∀ k : ℕ, ∀ x y : S, c ^ k * (P ^ k) x y ≤ (Q ^ k) x y
  | 0, x, y => by simp [Matrix.one_apply]
  | k + 1, x, y => by
    have hQ : ∀ a b, 0 ≤ Q a b := fun a b ↦ (mul_nonneg hc (hP a b)).trans (hle a b)
    rw [pow_succ c k, pow_succ P k, pow_succ Q k, Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have h1 := pow_smul_le_pow_of_le hc hP hle k x z
    have h2 := hle z y
    calc (c ^ k * c) * ((P ^ k) x z * P z y)
        = (c ^ k * (P ^ k) x z) * (c * P z y) := by ring
      _ ≤ (Q ^ k) x z * Q z y := mul_le_mul h1 h2 (mul_nonneg hc (hP z y))
          (Matrix.pow_apply_nonneg hQ k x z)

private lemma isIrreducible_of_smul_le {S : Type*} [Finite S]
    {P Q : Matrix S S ℝ} {c : ℝ} (hc : 0 < c) (hIrr : P.IsIrreducible)
    (hle : ∀ x y, c * P x y ≤ Q x y) : Q.IsIrreducible := by
  let _ : Fintype S := Fintype.ofFinite S
  classical
  have hQ : ∀ x y, 0 ≤ Q x y := fun x y ↦ (mul_nonneg hc.le (hIrr.nonneg x y)).trans (hle x y)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hQ]
  intro x y
  obtain ⟨k, hk0, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr x y
  exact ⟨k, hk0, (mul_pos (pow_pos hc k) hk).trans_le
    (pow_smul_le_pow_of_le hc.le hIrr.nonneg hle k x y)⟩

private lemma isAperiodic_of_smul_le {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {c : ℝ} (hc : 0 < c) (hP : ∀ x y, 0 ≤ P x y) (hAp : P.IsAperiodic)
    (hle : ∀ x y, c * P x y ≤ Q x y) : Q.IsAperiodic := by
  rw [Matrix.isAperiodic_iff]
  intro x
  obtain ⟨N, hN⟩ := (Matrix.isAperiodic_iff P).mp hAp x
  exact ⟨N, fun k hk ↦ (mul_pos (pow_pos hc k) (hN k hk)).trans_le
    (pow_smul_le_pow_of_le hc.le hP hle k x x)⟩

private lemma isPrimitive_of_smul_le {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {c : ℝ} (hc : 0 < c) (hPrim : P.IsPrimitive)
    (hle : ∀ x y, c * P x y ≤ Q x y) : Q.IsPrimitive := by
  have hQ : ∀ x y, 0 ≤ Q x y := fun x y ↦ (mul_nonneg hc.le (hPrim.nonneg x y)).trans (hle x y)
  obtain ⟨k, hk0, hk⟩ := hPrim.exists_pos_pow
  exact ⟨hQ, k, hk0, fun x y ↦ (mul_pos (pow_pos hc k) (hk x y)).trans_le
    (pow_smul_le_pow_of_le hc.le hPrim.nonneg hle k x y)⟩

/-- For `0 < d`, `isingStarMultAvg β K` is irreducible. -/
theorem isIrreducible_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : (isingStarMultAvg β K).IsIrreducible :=
  isIrreducible_of_smul_le (c := 1 / 4) (by norm_num)
    (isIrreducible_isingStarMetropolis hd β K)
    (isingStarMetropolis_div_four_le_isingStarMultAvg hd β K)

/-- For `0 < d`, `isingStarAddAvg β K` is irreducible. -/
theorem isIrreducible_isingStarAddAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : (isingStarAddAvg β K).IsIrreducible :=
  isIrreducible_of_smul_le (c := 1 / 2) (by norm_num)
    (isIrreducible_isingStarMetropolis hd β K)
    (isingStarMetropolis_div_two_le_isingStarAddAvg β K)

/-- For `0 < d`, `isingStarMultAvg β K` is aperiodic. -/
theorem isAperiodic_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : (isingStarMultAvg β K).IsAperiodic :=
  isAperiodic_of_smul_le (c := 1 / 4) (by norm_num)
    (isStochasticMatrix_isingStarMetropolis hd β K).nonneg
    (isAperiodic_isingStarMetropolis hd β K)
    (isingStarMetropolis_div_four_le_isingStarMultAvg hd β K)

/-- For `0 < d`, `isingStarAddAvg β K` is aperiodic. -/
theorem isAperiodic_isingStarAddAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : (isingStarAddAvg β K).IsAperiodic :=
  isAperiodic_of_smul_le (c := 1 / 2) (by norm_num)
    (isStochasticMatrix_isingStarMetropolis hd β K).nonneg
    (isAperiodic_isingStarMetropolis hd β K)
    (isingStarMetropolis_div_two_le_isingStarAddAvg β K)

/-- For `0 < d`, `isingStarMultAvg β K` is primitive. -/
theorem isPrimitive_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : (isingStarMultAvg β K).IsPrimitive :=
  isPrimitive_of_smul_le (c := 1 / 4) (by norm_num)
    (isPrimitive_isingStarMetropolis hd β K)
    (isingStarMetropolis_div_four_le_isingStarMultAvg hd β K)

/-- For `0 < d`, `isingStarAddAvg β K` is primitive. -/
theorem isPrimitive_isingStarAddAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : (isingStarAddAvg β K).IsPrimitive :=
  isPrimitive_of_smul_le (c := 1 / 2) (by norm_num)
    (isPrimitive_isingStarMetropolis hd β K)
    (isingStarMetropolis_div_two_le_isingStarAddAvg β K)

/-- Positive semidefiniteness of `isingStarMultAvg β K` in $\ell^2(\pi_\beta)$ for `0 < d`. -/
theorem l2Inner_isingStarMultAvg_mulVec_nonneg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (f : (Fin d → Bool) → ℝ) :
    0 ≤ l2Inner (isingStarGibbs β K) f (isingStarMultAvg β K *ᵥ f) := by
  rw [isingStarMultAvg_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← l2Inner_mulVec_eq (isReversibleMeasure_spinOrbitGibbs β K)]
  exact Matrix.l2Inner_mulVec_nonneg_of_half_le_diag
    (isStochasticMatrix_isingStarMetropolis hd β K)
    (isStationaryMeasure_isingStarMetropolis hd β K)
    (isingStarGibbs_nonneg β K) (half_le_isingStarMetropolis_self hd β K) _

/-- Positive semidefiniteness of `isingStarAddAvg β K` in $\ell^2(\pi_\beta)$ for `0 < d`. -/
theorem l2Inner_isingStarAddAvg_mulVec_nonneg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (f : (Fin d → Bool) → ℝ) :
    0 ≤ l2Inner (isingStarGibbs β K) f (isingStarAddAvg β K *ᵥ f) := by
  have hP := Matrix.l2Inner_mulVec_nonneg_of_half_le_diag
    (isStochasticMatrix_isingStarMetropolis hd β K)
    (isStationaryMeasure_isingStarMetropolis hd β K)
    (isingStarGibbs_nonneg β K) (half_le_isingStarMetropolis_self hd β K) f
  have hG : 0 ≤ l2Inner (isingStarGibbs β K) f (spinOrbitGibbs d *ᵥ f) := by
    calc 0 ≤ l2Inner (isingStarGibbs β K) (spinOrbitGibbs d *ᵥ f) (spinOrbitGibbs d *ᵥ f) :=
          l2Inner_self_nonneg (isingStarGibbs_nonneg β K) _
      _ = l2Inner (isingStarGibbs β K) f
            (spinOrbitGibbs d *ᵥ (spinOrbitGibbs d *ᵥ f)) :=
          l2Inner_mulVec_eq (isReversibleMeasure_spinOrbitGibbs β K) f _
      _ = l2Inner (isingStarGibbs β K) f (spinOrbitGibbs d *ᵥ f) := by
          rw [Matrix.mulVec_mulVec, spinOrbitGibbs_mul_self]
  rw [isingStarAddAvg_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    show l2Inner (isingStarGibbs β K) f
        ((1 / 2 : ℝ) • (isingStarMetropolis β K *ᵥ f + spinOrbitGibbs d *ᵥ f)) =
      (1 / 2 : ℝ) * (l2Inner (isingStarGibbs β K) f (isingStarMetropolis β K *ᵥ f) +
        l2Inner (isingStarGibbs β K) f (spinOrbitGibbs d *ᵥ f)) by
      rw [l2Inner_comm, l2Inner_smul_left, l2Inner_add_left,
        l2Inner_comm _ _ f, l2Inner_comm _ _ f]]
  exact mul_nonneg (by norm_num) (add_nonneg hP hG)

/-- Agreement of `absSpectralGap` and `spectralGap` for `isingStarMultAvg β K` (`0 < d`). -/
theorem absSpectralGap_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (isingStarMultAvg β K).absSpectralGap = (isingStarMultAvg β K).spectralGap :=
  Matrix.absSpectralGap_eq_spectralGap_of_l2Inner_nonneg
    (isStochasticMatrix_isingStarMultAvg hd β K)
    (isReversibleMeasure_isingStarMultAvg β K)
    (isProbDist_isingStarGibbs β K) (isingStarGibbs_pos β K)
    (l2Inner_isingStarMultAvg_mulVec_nonneg hd β K)

/-- Agreement of `absSpectralGap` and `spectralGap` for `isingStarAddAvg β K` (`0 < d`). -/
theorem absSpectralGap_isingStarAddAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (isingStarAddAvg β K).absSpectralGap = (isingStarAddAvg β K).spectralGap :=
  Matrix.absSpectralGap_eq_spectralGap_of_l2Inner_nonneg
    (isStochasticMatrix_isingStarAddAvg hd β K)
    (isReversibleMeasure_isingStarAddAvg β K)
    (isProbDist_isingStarGibbs β K) (isingStarGibbs_pos β K)
    (l2Inner_isingStarAddAvg_mulVec_nonneg hd β K)

end MinorizationAndSpectrum

section RestrictionAndProjectionGaps

variable {d : ℕ}

private lemma flipConfig_ne_self_of_pos_fast (hd : 0 < d) (x : Fin d → Bool) :
    flipConfig x ≠ x := fun h ↦ by
  have h0 := congrFun h ⟨0, hd⟩
  rw [flipConfig_apply] at h0
  cases hx : x ⟨0, hd⟩ <;> simp [hx] at h0

/-- Each spin-reversal orbit $\{x \in \{-1, +1\}^d \mid \mathrm{rel}(x) = z\}$ has cardinality $2$
whenever $0 < d$. -/
theorem card_fiber_isingStarRelSpin (hd : 0 < d) (z : Fin (d - 1) → Bool) :
    Fintype.card {x : Fin d → Bool // isingStarRelSpin x = z} = 2 := by
  let x₀ : Fin d → Bool := (isingStarCentreRelEquiv hd).symm (true, z)
  have hx₀ : isingStarRelSpin x₀ = z := isingStarRelSpin_isingStarCentreRelEquiv_symm hd true z
  have hx₁ : isingStarRelSpin (flipConfig x₀) = z := (isingStarRelSpin_flipConfig x₀).trans hx₀
  let y₀ : {x : Fin d → Bool // isingStarRelSpin x = z} := ⟨x₀, hx₀⟩
  let y₁ : {x : Fin d → Bool // isingStarRelSpin x = z} := ⟨flipConfig x₀, hx₁⟩
  have hne : y₀ ≠ y₁ := fun h ↦
    (flipConfig_ne_self_of_pos_fast hd x₀) (congrArg Subtype.val h).symm
  have huniv : (Finset.univ : Finset {x : Fin d → Bool // isingStarRelSpin x = z}) = {y₀, y₁} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hrel : isingStarRelSpin x₀ = isingStarRelSpin y.1 := hx₀.trans y.2.symm
    rcases (isingStarRelSpin_eq_iff hd x₀ y.1).mp hrel with hy | hy
    · exact Or.inl (Subtype.ext hy)
    · exact Or.inr (Subtype.ext hy)
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-- Exact within-orbit reversal transition of `isingStarMultAvg β K` (`3 ≤ d`):
$(G P_\beta G)(x, -x) = \frac{1}{2} P_\beta(x, x)$. -/
theorem isingStarMultAvg_flipConfig_right_eq_half_self (hd : 3 ≤ d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (x : Fin d → Bool) :
    isingStarMultAvg β K x (flipConfig x) = (1 / 2 : ℝ) * isingStarMetropolis β K x x := by
  have hd0 : 0 < d := by omega
  rw [isingStarMultAvg_eq_gibbsAvg hd0 β K, gibbsAvg_apply, isingStarRelSpin_flipConfig,
    isingStarGibbs_flipConfig, blockMass_isingStarGibbs_isingStarRelSpin_apply hd0,
    ← isingStarProjChain_def, isingStarProjChain_isingStarRelSpin hd0,
    isingStarMetropolis_flipConfig_right_eq_zero hd, add_zero]
  have hπ : isingStarGibbs β K x ≠ 0 := (isingStarGibbs_pos β K x).ne'
  field_simp [hπ]

/-- Exact within-orbit reversal transition of `isingStarAddAvg β K` (`3 ≤ d`):
$\frac{1}{2}(P_\beta + G)(x, -x) = \frac{1}{4}$. -/
theorem isingStarAddAvg_flipConfig_right (hd : 3 ≤ d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (x : Fin d → Bool) :
    isingStarAddAvg β K x (flipConfig x) = 1 / 4 := by
  rw [isingStarAddAvg_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    isingStarMetropolis_flipConfig_right_eq_zero hd, spinOrbitGibbs_flipConfig (by omega),
    zero_add]
  norm_num

/-- Restriction spectral gap lower bound $\frac{1}{2} \le \gamma((G P_\beta G)_{O_z})$ (`0 < d`).
-/
theorem half_le_spectralGap_restrictChain_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (z : Fin (d - 1) → Bool) :
    (1 / 2 : ℝ) ≤ (restrictChain isingStarRelSpin (isingStarMultAvg β K) z).spectralGap := by
  let x₀ : Fin d → Bool := (isingStarCentreRelEquiv hd).symm (true, z)
  have hx₀ : isingStarRelSpin x₀ = z := isingStarRelSpin_isingStarCentreRelEquiv_symm hd true z
  have hx₁ : isingStarRelSpin (flipConfig x₀) = z := (isingStarRelSpin_flipConfig x₀).trans hx₀
  let y₀ : {x : Fin d → Bool // isingStarRelSpin x = z} := ⟨x₀, hx₀⟩
  let y₁ : {x : Fin d → Bool // isingStarRelSpin x = z} := ⟨flipConfig x₀, hx₁⟩
  have hne : y₀ ≠ y₁ := fun h ↦
    (flipConfig_ne_self_of_pos_fast hd x₀) (congrArg Subtype.val h).symm
  rw [Matrix.spectralGap_two_state
      (isStochasticMatrix_restrictChain (isStochasticMatrix_isingStarMultAvg hd β K) _ z)
      (card_fiber_isingStarRelSpin hd z) hne,
    restrictChain_apply_of_ne _ _ _ hne, restrictChain_apply_of_ne _ _ _ hne.symm]
  have hquarter (x : Fin d → Bool) :
      (1 / 4 : ℝ) ≤ isingStarMultAvg β K x (flipConfig x) := by
    rw [isingStarMultAvg_eq_gibbsAvg hd β K, gibbsAvg_apply, isingStarRelSpin_flipConfig,
      isingStarGibbs_flipConfig, blockMass_isingStarGibbs_isingStarRelSpin_apply hd,
      ← isingStarProjChain_def]
    have hπ : isingStarGibbs β K x ≠ 0 := (isingStarGibbs_pos β K x).ne'
    have hdiv : isingStarGibbs β K x / (2 * isingStarGibbs β K x) = 1 / 2 := by
      field_simp [hπ]
    rw [hdiv]
    linarith [half_le_isingStarProjChain_self hd β K (isingStarRelSpin x)]
  have h1 := hquarter x₀
  have h2 := hquarter (flipConfig x₀)
  rw [flipConfig_flipConfig] at h2
  dsimp only [y₀, y₁]
  linarith

/-- Exact restriction spectral gap $\gamma((\frac{1}{2}(P_\beta + G))_{O_z}) = \frac{1}{2}$
(`3 ≤ d`). -/
theorem spectralGap_restrictChain_isingStarAddAvg (hd : 3 ≤ d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (z : Fin (d - 1) → Bool) :
    (restrictChain isingStarRelSpin (isingStarAddAvg β K) z).spectralGap = 1 / 2 := by
  have hd0 : 0 < d := by omega
  let x₀ : Fin d → Bool := (isingStarCentreRelEquiv hd0).symm (true, z)
  have hx₀ : isingStarRelSpin x₀ = z := isingStarRelSpin_isingStarCentreRelEquiv_symm hd0 true z
  have hx₁ : isingStarRelSpin (flipConfig x₀) = z := (isingStarRelSpin_flipConfig x₀).trans hx₀
  let y₀ : {x : Fin d → Bool // isingStarRelSpin x = z} := ⟨x₀, hx₀⟩
  let y₁ : {x : Fin d → Bool // isingStarRelSpin x = z} := ⟨flipConfig x₀, hx₁⟩
  have hne : y₀ ≠ y₁ := fun h ↦
    (flipConfig_ne_self_of_pos_fast hd0 x₀) (congrArg Subtype.val h).symm
  rw [Matrix.spectralGap_two_state
      (isStochasticMatrix_restrictChain (isStochasticMatrix_isingStarAddAvg hd0 β K) _ z)
      (card_fiber_isingStarRelSpin hd0 z) hne,
    restrictChain_apply_of_ne _ _ _ hne, restrictChain_apply_of_ne _ _ _ hne.symm]
  have h1 : isingStarAddAvg β K y₀.1 y₁.1 = 1 / 4 := isingStarAddAvg_flipConfig_right hd β K x₀
  have h2 : isingStarAddAvg β K y₁.1 y₀.1 = 1 / 4 := by
    simpa [y₀, y₁, flipConfig_flipConfig] using
      isingStarAddAvg_flipConfig_right hd β K (flipConfig x₀)
  linarith

/-- Projection chain identity $\overline{G P_\beta G} = \overline{P_\beta}$ (`0 < d`). -/
theorem projChain_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    projChain (isingStarGibbs β K) isingStarRelSpin (isingStarMultAvg β K) =
      isingStarProjChain β K := by
  rw [isingStarMultAvg_eq_gibbsAvg hd β K,
    projChain_gibbsAvg (isingStarGibbs_pos β K) (surjective_isingStarRelSpin hd),
    isingStarProjChain_def]

/-- Projection chain identity $\overline{\frac{1}{2}(P_\beta + G)} = \frac{1}{2}(\overline{P_\beta}
+ I)$ (`0 < d`). -/
theorem projChain_isingStarAddAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    projChain (isingStarGibbs β K) isingStarRelSpin (isingStarAddAvg β K) =
      (1 / 2 : ℝ) • (isingStarProjChain β K + 1) := by
  rw [isingStarAddAvg_def, ← gibbsKernel_isingStarGibbs_isingStarRelSpin hd β K,
    projChain_half_add_gibbsKernel (isingStarGibbs_pos β K) (surjective_isingStarRelSpin hd),
    isingStarProjChain_def]

/-- Projected spectral gap halving $\gamma(\overline{\frac{1}{2}(P_\beta + G)}) =
\frac{1}{2} \gamma(\overline{P_\beta})$ (`2 ≤ d`). -/
theorem spectralGap_projChain_isingStarAddAvg (hd : 2 ≤ d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (projChain (isingStarGibbs β K) isingStarRelSpin (isingStarAddAvg β K)).spectralGap =
      (1 / 2 : ℝ) * (isingStarProjChain β K).spectralGap := by
  have hd0 : 0 < d := by omega
  have : Nontrivial (Fin (d - 1) → Bool) := nontrivial_boolFun_of_pos (by omega)
  rw [projChain_isingStarAddAvg hd0]
  exact Matrix.spectralGap_half_smul_add_one
    (isStochasticMatrix_isingStarProjChain hd0 β K)
    (isReversibleMeasure_isingStarProjChain hd0 β K)
    (isProbDist_isingStarProjDist β K) (isingStarProjDist_pos hd0 β K)

/-- Disjoint decomposition lower bound $\frac{1}{4}\gamma(\overline{P_\beta}) \le
\gamma(G P_\beta G)$ (`0 < d`). -/
theorem quarter_mul_spectralGap_isingStarProjChain_le_isingStarMultAvg (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (1 / 4 : ℝ) * (isingStarProjChain β K).spectralGap ≤ (isingStarMultAvg β K).spectralGap := by
  have : Nontrivial (Fin d → Bool) := nontrivial_boolFun_of_pos hd
  have hdec := half_mul_spectralGap_projChain_mul_inf_restrictChain_le
    (isStochasticMatrix_isingStarMultAvg hd β K) (isReversibleMeasure_isingStarMultAvg β K)
    (isProbDist_isingStarGibbs β K) (isingStarGibbs_pos β K) (surjective_isingStarRelSpin hd)
  rw [projChain_isingStarMultAvg hd] at hdec
  have hinf : (1 / 2 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun z ↦ (restrictChain isingStarRelSpin (isingStarMultAvg β K) z).spectralGap) :=
    Finset.le_inf' _ _ fun z _ ↦ half_le_spectralGap_restrictChain_isingStarMultAvg hd β K z
  have hgap_nn : 0 ≤ (isingStarProjChain β K).spectralGap :=
    Matrix.spectralGap_nonneg (isStochasticMatrix_isingStarProjChain hd β K)
  have hmul : (1 / 4 : ℝ) * (isingStarProjChain β K).spectralGap ≤
      (1 / 2 : ℝ) * (isingStarProjChain β K).spectralGap *
        Finset.univ.inf' Finset.univ_nonempty
          (fun z ↦ (restrictChain isingStarRelSpin (isingStarMultAvg β K) z).spectralGap) := by
    calc (1 / 4 : ℝ) * (isingStarProjChain β K).spectralGap
        = (1 / 2 : ℝ) * (isingStarProjChain β K).spectralGap * (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinf (mul_nonneg (by norm_num) hgap_nn)
  exact hmul.trans hdec

/-- Disjoint decomposition lower bound $\frac{1}{8}\gamma(\overline{P_\beta}) \le
\gamma(\frac{1}{2}(P_\beta + G))$ (`3 ≤ d`). -/
theorem eighth_mul_spectralGap_isingStarProjChain_le_isingStarAddAvg (hd : 3 ≤ d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (1 / 8 : ℝ) * (isingStarProjChain β K).spectralGap ≤ (isingStarAddAvg β K).spectralGap := by
  have hd0 : 0 < d := by omega
  have : Nontrivial (Fin d → Bool) := nontrivial_boolFun_of_pos hd0
  have hdec := half_mul_spectralGap_projChain_mul_inf_restrictChain_le
    (isStochasticMatrix_isingStarAddAvg hd0 β K) (isReversibleMeasure_isingStarAddAvg β K)
    (isProbDist_isingStarGibbs β K) (isingStarGibbs_pos β K) (surjective_isingStarRelSpin hd0)
  rw [spectralGap_projChain_isingStarAddAvg (by omega)] at hdec
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun z ↦ (restrictChain isingStarRelSpin (isingStarAddAvg β K) z).spectralGap) = 1 / 2 := by
    simp_rw [spectralGap_restrictChain_isingStarAddAvg hd]
    exact Finset.inf'_const _ _
  rw [hinf] at hdec
  linarith

end RestrictionAndProjectionGaps

end AveragedKernels

end Papers.arxiv_2609_15023
