module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.SobolevForward

import PaperLib.Analysis.Sobolev.ContinuousBoundary
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.Wkp.ApproximateIdentity
import TauCeti.Analysis.Sobolev.Wkp.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Full Equivalence of `InH1k0 (m + 1)` and `TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)`

This module completes the equivalence between `InH1k0` and `TauCeti.Wkp0 volume unitIntervalOpen 2`
by proving the backward embedding (`exists_wkp0_of_inH1k0`): every `u` with `InH1k0 (m + 1) u`
extends by zero to `W^{m+1,2}(ℝ)` and restricts, after inward affine scaling and smooth
mollification, to an element `U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)` matching `u` and
`u^{(m+1)}` almost everywhere on `(0, 1)`. It also proves `inH1k0_iff_exists_wkp0` and the exact
`L^2` derivative norm identity `norm_iteratedGradient_wkp0_eq`.

## Main declarations

* `Papers.arxiv_2605_25637.exists_wkp0_of_inH1k0`: embedding any `u` with `InH1k0 (m + 1) u`
  into `TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)`.
* `Papers.arxiv_2605_25637.inH1k0_iff_exists_wkp0`: full equivalence between `InH1k0 (m + 1) u`
  and `TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)`.
* `Papers.arxiv_2605_25637.norm_iteratedGradient_wkp0_eq`: exact identity
  `‖Wkp.iteratedGradient m U‖^2 = ∫ x in 0..1, (u^{(m+1)}(x))^2`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1 (`\eqref{eq:bc}`, line 122) and Section 2 (line 253), completing the full
    equivalence between `InH1k0` and `TauCeti.Wkp0 volume unitIntervalOpen 2` and matching the
    `L^2` derivative energy `∫_0^1 (u^{(k)}(x))^2 dx`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Pointwise Topology

local instance instIsFiniteMeasureUnitIntervalOpenEquiv :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  change IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1))
  exact ⟨by simp⟩

private lemma zero_le_one_e : (0 : ℝ) ≤ 1 := zero_le_one

private lemma ext_inH1k0_memLp {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) {j : ℕ} (hj : j ≤ k) :
    MemLp (fun x => if x ∈ Icc (0 : ℝ) 1 then iteratedDerivWithin j u (Icc (0 : ℝ) 1) x else 0)
      2 volume := by
  have hbase : MemLp (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hu.memLp_iteratedDeriv hj
  have hg_Icc : MemLp (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hind :
      (fun x => if x ∈ Icc (0 : ℝ) 1 then iteratedDerivWithin j u (Icc (0 : ℝ) 1) x else 0) =
      (Icc (0 : ℝ) 1).indicator (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) := by
    ext x
    simp [Set.indicator]
  rw [hind]
  exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hg_Icc

private lemma hasWeakLineDerivOn_ext_inH1k0 {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) {j : ℕ}
    (hj : j < k) :
    TauCeti.HasWeakLineDerivOn volume ⊤
      (fun x => if x ∈ Icc (0 : ℝ) 1 then iteratedDerivWithin j u (Icc (0 : ℝ) 1) x else 0)
      (fun x => if x ∈ Icc (0 : ℝ) 1 then iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) x else 0)
      1 := by
  let f : ℝ → ℝ := fun x =>
    if x ∈ Icc (0 : ℝ) 1 then iteratedDerivWithin j u (Icc (0 : ℝ) 1) x else 0
  let f' : ℝ → ℝ := fun x =>
    if x ∈ Icc (0 : ℝ) 1 then iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) x else 0
  have hf_lp : MemLp f 2 volume := ext_inH1k0_memLp hu hj.le
  have hf'_lp : MemLp f' 2 volume := ext_inH1k0_memLp hu (Nat.succ_le_of_lt hj)
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, (hf_lp.locallyIntegrable one_le_two).locallyIntegrableOn _,
      (hf'_lp.locallyIntegrable one_le_two).locallyIntegrableOn _, fun φ => ?_⟩
  have h1 :
      ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • f x =
        ∫ x in (0 : ℝ)..1, deriv (φ : ℝ → ℝ) x * iteratedDerivWithin j u (Icc (0 : ℝ) 1) x := by
    have hL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • f x =
        ∫ x in Icc (0 : ℝ) 1, deriv (φ : ℝ → ℝ) x *
          iteratedDerivWithin j u (Icc (0 : ℝ) 1) x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
        dsimp only [f]
        rw [TauCeti.lineDeriv_one, smul_eq_mul]
        split_ifs
        rfl
      · intro x hx
        dsimp only [f]
        split_ifs
        exact smul_zero _
    rw [hL, intervalIntegral.integral_of_le zero_le_one_e, ← integral_Icc_eq_integral_Ioc]
  have h2 :
      -∫ x, (φ : ℝ → ℝ) x • f' x =
        -∫ x in (0 : ℝ)..1, (φ : ℝ → ℝ) x * iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) x := by
    congr 1
    have hR : ∫ x, (φ : ℝ → ℝ) x • f' x =
        ∫ x in Icc (0 : ℝ) 1, (φ : ℝ → ℝ) x *
          iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
        dsimp only [f']
        rw [smul_eq_mul]
        split_ifs
        rfl
      · intro x hx
        dsimp only [f']
        split_ifs
        exact smul_zero _
    rw [hR, intervalIntegral.integral_of_le zero_le_one_e, ← integral_Icc_eq_integral_Ioc]
  have hφ_cd : ContDiffOn ℝ 1 (φ : ℝ → ℝ) (uIcc (0 : ℝ) 1) :=
    (φ.contDiff.of_le (by simp)).contDiffOn
  have h_ac_φ : AbsolutelyContinuousOnInterval (φ : ℝ → ℝ) 0 1 :=
    hφ_cd.absolutelyContinuousOnInterval
  have h_ac_u : AbsolutelyContinuousOnInterval (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) 0 1 :=
    hu.absolutelyContinuousOnInterval_iteratedDeriv hj
  have hd_φ : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x :=
    Filter.Eventually.of_forall fun x _ =>
      ((φ.contDiff.differentiable (by simp)) x).hasDerivAt
  have hd_u := hu.ae_hasDerivAt_iteratedDeriv hj
  have hibp := h_ac_φ.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt h_ac_u hd_φ hd_u
  have hbc0 : iteratedDerivWithin j u (Icc (0 : ℝ) 1) 0 = 0 := hu.left_zero hj
  have hbc1 : iteratedDerivWithin j u (Icc (0 : ℝ) 1) 1 = 0 := hu.right_zero j hj
  rw [hbc0, hbc1, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  rw [h1, h2]
  linarith

private lemma ext_inH1k0_top_wkp {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    ∃ U_top : TauCeti.Wkp volume ⊤ 2 k,
      (TauCeti.Wkp.value k U_top : ℝ → ℝ) =ᵐ[volume]
        fun x => if x ∈ Icc (0 : ℝ) 1 then u x else 0 := by
  let ext_j : ℕ → ℝ → ℝ := fun j x =>
    if x ∈ Icc (0 : ℝ) 1 then iteratedDerivWithin j u (Icc (0 : ℝ) 1) x else 0
  have hex_tail : ∀ d ≤ k, ∃ W : TauCeti.Wkp volume ⊤ 2 d,
      (TauCeti.Wkp.value d W : ℝ → ℝ) =ᵐ[volume] ext_j (k - d) := by
    intro d hd
    induction d with
    | zero =>
      rw [Nat.sub_zero]
      have hmem : MemLp (ext_j k) 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using ext_inH1k0_memLp hu le_rfl
      refine ⟨hmem.toLp (ext_j k), ?_⟩
      rw [TauCeti.Wkp.value_zero]
      simpa only [Opens.coe_top, Measure.restrict_univ] using hmem.coeFn_toLp
    | succ r ih =>
      obtain ⟨W_prev, hW_prev⟩ := ih (Nat.le_of_succ_le hd)
      have hmem_top : MemLp (ext_j (k - (r + 1))) 2
          (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          ext_inH1k0_memLp hu (Nat.sub_le k (r + 1))
      have hweak_one := hasWeakLineDerivOn_ext_inH1k0 hu (j := k - (r + 1)) (by omega)
      have h_idx : k - (r + 1) + 1 = k - r := by omega
      have hweak_top : ∀ v : ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (ext_j (k - (r + 1)))
          (TauCeti.Wkp.value r (v • W_prev)) v := fun v => by
        have hv : v = v • (1 : ℝ) := by simp
        conv_rhs => rw [hv]
        refine (hweak_one.smul_direction v).congr_ae_deriv ?_
        have hsm := TauCeti.Wkp.value_smul (mu := volume) (Omega := (⊤ : Opens ℝ))
          (p := 2) r v W_prev
        have hW_prev_top : (TauCeti.Wkp.value r W_prev : ℝ → ℝ)
            =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] ext_j (k - r) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using hW_prev
        filter_upwards [hW_prev_top, Lp.coeFn_smul v (TauCeti.Wkp.value r W_prev)] with x hx hs
        rw [hsm, hs, Pi.smul_apply]
        simp only [Pi.smul_def, smul_eq_mul, h_idx]
        rw [hx]
      obtain ⟨W, hW⟩ := TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn r hmem_top
        (fun v => v • W_prev) hweak_top
      refine ⟨W, ?_⟩
      simpa only [Opens.coe_top, Measure.restrict_univ] using hW
  obtain ⟨U_top, hU_top⟩ := hex_tail k le_rfl
  refine ⟨U_top, ?_⟩
  simpa only [ext_j, Nat.sub_self, iteratedDerivWithin_zero] using hU_top

private lemma iteratedDerivWithin_succ_ae_eq_of_eqOn {m : ℕ} {u' u : ℝ → ℝ}
    (hu'_eqOn : EqOn u' u (Icc (0 : ℝ) 1)) :
    iteratedDerivWithin (m + 1) u' (Icc (0 : ℝ) 1)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
    iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) := by
  have h_m_eqOn := iteratedDerivWithin_congr (n := m) hu'_eqOn
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards with x hxoo
  have h_nhds : iteratedDerivWithin m u' (Icc (0 : ℝ) 1) =ᶠ[𝓝 x]
      iteratedDerivWithin m u (Icc (0 : ℝ) 1) :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hxoo.1 hxoo.2) h_m_eqOn
  rw [show m + 1 = m.succ from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_succ]
  exact h_nhds.derivWithin_eq_of_nhds

/-- Every `u` satisfying `InH1k0 (m + 1) u` arises from an element
`U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)` whose value and highest weak derivative agree
a.e. on `(0, 1)` with `u` and `u^{(m + 1)}`. -/
theorem exists_wkp0_of_inH1k0 {m : ℕ} {u : ℝ → ℝ} (hu : InH1k0 (m + 1) u) :
    ∃ U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1),
      (TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u ∧
      (fun x => evalIteratedGradient m
        (TauCeti.Wkp.iteratedGradient m
          (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) x))
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) := by
  obtain ⟨U_top, hU_top_ae⟩ := ext_inH1k0_top_wkp hu
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp only [eps]; positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n => ?_
    dsimp only [Function.comp_apply, eps]
    push_cast
    ring_nf
  let B : ℕ → ℝ ≃L[ℝ] ℝ := fun n =>
    ContinuousLinearEquiv.smulLeft (Units.mk0 (1 + eps n : ℝ) (by linarith [heps_pos n]))
  let b : ℕ → ℝ := fun n => -(eps n / 2)
  have hB_lim : Tendsto (fun n => (B n : ℝ →L[ℝ] ℝ)) atTop
      (𝓝 (ContinuousLinearMap.id ℝ ℝ)) := by
    have hcoeff : Tendsto (fun n => (1 + eps n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add heps_lim
    have hclm : Tendsto (fun n => (1 + eps n : ℝ) • ContinuousLinearMap.id ℝ ℝ) atTop
        (𝓝 ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) :=
      hcoeff.smul tendsto_const_nhds
    have hBeq : (fun n => (B n : ℝ →L[ℝ] ℝ)) =
        fun n => (1 + eps n : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      funext n
      refine ContinuousLinearMap.ext fun x => ?_
      simp [B, smul_eq_mul]
    rw [hBeq]
    simpa only [one_smul] using hclm
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (heps_lim.div_const 2).neg
  let V : ℕ → TauCeti.Wkp volume ⊤ 2 (m + 1) := fun n =>
    TauCeti.affinePullbackWkp volume 2 h2_ne_top (m + 1) (B n) (b n) U_top
  have hV_lim : Tendsto V atTop (𝓝 U_top) :=
    TauCeti.tendsto_affinePullbackWkp h2_ne_top (m + 1) hB_lim hb_lim U_top
  let alpha : ℕ → ℝ := fun n => eps n / (2 * (1 + eps n))
  let K : ℕ → Set ℝ := fun n => Icc (alpha n) (1 - alpha n)
  have hK_cpt : ∀ n, IsCompact (K n) := fun _ => isCompact_Icc
  have halpha_pos : ∀ n, 0 < alpha n := fun n => by
    dsimp only [alpha]
    have h1 := heps_pos n
    positivity
  have halpha_lt_half : ∀ n, alpha n < 1 / 2 := fun n => by
    dsimp only [alpha]
    have h1 := heps_pos n
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hV_supp : ∀ n, ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ) : Set ℝ)), x ∉ K n →
      TauCeti.Wkp.value (m + 1) (V n) x = 0 := fun n => by
    have hval := TauCeti.value_affinePullbackWkp_ae (mu := volume) (p := 2)
      h2_ne_top (m + 1) (B n) (b n) U_top
    have hcov := TauCeti.Wkp.isChangeOfVariables_affine (E := ℝ) (m + 1) (B n) (b n)
    have htop_comp := hcov.ae_comp
      (ae_restrict_of_ae (s := ((⊤ : Opens ℝ) : Set ℝ)) hU_top_ae)
    filter_upwards [hval, htop_comp] with x hx1 hx2 hxK
    rw [hx1, hx2]
    have hx_not : B n x + b n ∉ Icc (0 : ℝ) 1 := by
      intro ⟨h0, h1⟩
      have hBn : B n x = (1 + eps n) * x := by simp [B, smul_eq_mul]
      have hbn : b n = -(eps n / 2) := rfl
      have h1e : 0 < 1 + eps n := by linarith [heps_pos n]
      have hlo : alpha n ≤ x := by
        dsimp only [alpha]
        rw [div_le_iff₀ (by positivity)]
        rw [hBn, hbn] at h0
        linarith
      have hhi : x ≤ 1 - alpha n := by
        dsimp only [alpha]
        rw [le_sub_iff_add_le]
        rw [hBn, hbn] at h1
        have hcancel : (1 + eps n) * (eps n / (2 * (1 + eps n))) = eps n / 2 := by
          field_simp [h1e.ne']
        have hmul : (1 + eps n) * (x + eps n / (2 * (1 + eps n))) ≤ (1 + eps n) * 1 := by
          linarith [h1, hcancel]
        exact le_of_mul_le_mul_left hmul h1e
      exact hxK ⟨hlo, hhi⟩
    simp [hx_not]
  let bump : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    { rIn := alpha n / 4
      rOut := alpha n / 2
      rIn_pos := by linarith [halpha_pos n]
      rIn_lt_rOut := by linarith [halpha_pos n] }
  have h_rOut_lim : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := by
    have halpha_lim : Tendsto alpha atTop (𝓝 0) := by
      have hden : Tendsto (fun n => 2 * (1 + eps n)) atTop (𝓝 (2 * (1 + 0))) :=
        (tendsto_const_nhds.add heps_lim).const_mul 2
      have hdiv := heps_lim.div hden (by norm_num)
      norm_num at hdiv
      exact hdiv
    simpa [bump] using halpha_lim.div_const 2
  let M : ℕ → TauCeti.Wkp volume ⊤ 2 (m + 1) := fun n =>
    TauCeti.Wkp.normedBumpL h2_ne_top (bump n) (m + 1) (V n)
  have hM_lim : Tendsto M atTop (𝓝 U_top) := by
    have hM_sub : Tendsto (fun n => M n - U_top) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_tri : ∀ n, ‖(M n - U_top) - 0‖ ≤
          ‖V n - U_top‖ + ‖TauCeti.Wkp.normedBumpL (mu := volume) (p := 2)
            h2_ne_top (bump n) (m + 1) U_top - U_top‖ := fun n => by
        rw [sub_zero]
        have hdecomp : M n - U_top =
            TauCeti.Wkp.normedBumpL h2_ne_top (bump n) (m + 1) (V n - U_top) +
              (TauCeti.Wkp.normedBumpL h2_ne_top (bump n) (m + 1) U_top - U_top) := by
          rw [map_sub]
          abel
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        gcongr
        have hop := TauCeti.Wkp.norm_normedBumpL_le_one (mu := volume) (p := 2)
          h2_ne_top (bump n) (m + 1)
        simpa only [one_mul] using
          ((TauCeti.Wkp.normedBumpL h2_ne_top (bump n) (m + 1)).le_of_opNorm_le
            hop (V n - U_top))
      have h1 : Tendsto (fun n => ‖V n - U_top‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hV_lim
      have h2 : Tendsto (fun n =>
          ‖TauCeti.Wkp.normedBumpL (mu := volume) (p := 2)
            h2_ne_top (bump n) (m + 1) U_top - U_top‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp
          (TauCeti.Wkp.tendsto_normedBumpL h2_ne_top h_rOut_lim (m + 1) U_top)
      refine squeeze_zero (fun _ => norm_nonneg _) h_tri (by simpa using h1.add h2)
    simpa [sub_add_cancel] using hM_sub.add_const U_top
  have hM_test : ∀ n, ∃ φ : 𝓓(unitIntervalOpen, ℝ),
      TauCeti.Wkp.restrictL (le_top : unitIntervalOpen ≤ ⊤) (m + 1) (M n) =
        (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen)
          (p := 2) (m + 1) φ : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) := fun n => by
    obtain ⟨ψ, hψ⟩ := TauCeti.Wkp.normedBumpL_mem_range_of_value_ae_eq_zero h2_ne_top
      (bump n) m (V n) (hK_cpt n) (hV_supp n)
    have hψ_ae : (ψ : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
        (TauCeti.Wkp.value (m + 1) (M n) : ℝ → ℝ) := by
      have h1 := TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens ℝ)) 2 ψ
      have h2 : TauCeti.Wkp.value (m + 1) (M n) = TauCeti.testFunctionLp (mu := volume) 2 ψ := by
        dsimp only [M]
        rw [← hψ, TauCeti.Wkp.value_ofTestFunctionₗ]
      rw [h2]
      exact EventuallyEq.symm h1
    let nu : Measure ℝ := volume.restrict ((⊤ : Opens ℝ) : Set ℝ)
    let valInd : ℝ → ℝ := (K n).indicator (TauCeti.Wkp.value (m + 1) (V n) : ℝ → ℝ)
    have hvalInd_mem : MemLp valInd 2 nu :=
      (Lp.memLp _).indicator (hK_cpt n).measurableSet.nullMeasurableSet
    have hvalInd_eq : hvalInd_mem.toLp valInd = TauCeti.Wkp.value (m + 1) (V n) := by
      apply Lp.ext
      filter_upwards [hvalInd_mem.coeFn_toLp, hV_supp n] with x hx h0
      rw [hx]
      by_cases hxK : x ∈ K n
      · exact indicator_of_mem hxK _
      · simp only [valInd, indicator_of_notMem hxK, h0 hxK]
    let conv : ℝ → ℝ :=
      MeasureTheory.convolution ((bump n).normed nu) valInd (ContinuousLinearMap.lsmul ℝ ℝ) nu
    have hM_conv : (TauCeti.Wkp.value (m + 1) (M n) : ℝ → ℝ) =ᵐ[nu] conv := by
      have hmv := TauCeti.Wkp.value_normedBumpL (mu := volume) (p := 2)
        h2_ne_top (bump n) (m + 1) (V n)
      change TauCeti.Wkp.value (m + 1) (M n) = TauCeti.normedBumpLp h2_ne_top (bump n) nu
        (TauCeti.Wkp.value (m + 1) (V n)) at hmv
      rw [hmv, ← hvalInd_eq]
      exact TauCeti.normedBumpLp_ae_eq_convolution (mu := nu) h2_ne_top (bump n) hvalInd_mem
    have hψ_conv_ae : (ψ : ℝ → ℝ) =ᵐ[volume.restrict univ] conv := by
      simpa only [nu, Opens.coe_top] using hψ_ae.trans hM_conv
    have hconv_cont : Continuous conv :=
      (bump n).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (bump n).continuous_normed (hvalInd_mem.locallyIntegrable one_le_two)
    have hψ_eqOn_conv : EqOn (ψ : ℝ → ℝ) conv univ :=
      Measure.eqOn_open_of_ae_eq hψ_conv_ae isOpen_univ ψ.contDiff.continuous.continuousOn
        hconv_cont.continuousOn
    have hts_conv :
        tsupport conv ⊆ Metric.closedBall (0 : ℝ) (bump n).rOut + tsupport valInd := by
      simpa [conv] using ContDiffBump.tsupport_normed_convolution_subset (μ := nu) (g := valInd)
        (bump n)
    have hts_valInd : tsupport valInd ⊆ K n := by
      refine closure_minimal (fun x hx => ?_) (hK_cpt n).isClosed
      by_contra hxK
      exact hx (Set.indicator_of_notMem hxK _)
    have hts_sum : Metric.closedBall (0 : ℝ) (bump n).rOut + K n ⊆ Ioo (0 : ℝ) 1 := by
      rintro z ⟨r, hr, y, hy, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hr
      have hrOut : (bump n).rOut = alpha n / 2 := rfl
      have hpa := halpha_pos n
      have hph := halpha_lt_half n
      rw [hrOut] at hr
      exact ⟨by linarith [hy.1, hr.1], by linarith [hy.2, hr.2]⟩
    have hψ_supp_oo : tsupport (ψ : ℝ → ℝ) ⊆ Ioo (0 : ℝ) 1 := by
      have hψ_eq : (ψ : ℝ → ℝ) = conv := funext fun x => hψ_eqOn_conv (mem_univ x)
      rw [hψ_eq]
      exact hts_conv.trans ((Set.add_subset_add Subset.rfl hts_valInd).trans hts_sum)
    let φ : 𝓓(unitIntervalOpen, ℝ) :=
      ⟨(ψ : ℝ → ℝ), ψ.contDiff, ψ.hasCompactSupport, hψ_supp_oo⟩
    refine ⟨φ, TauCeti.Wkp.ext (m + 1) (Lp.ext ?_)⟩
    rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ]
    filter_upwards [TauCeti.Wkp.value_restrictL_ae (le_top : unitIntervalOpen ≤ ⊤) (m + 1) (M n),
      TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := unitIntervalOpen) 2 φ,
      ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) hψ_ae.symm] with x h1 h2 h3
    rw [h1, h3, h2]
    rfl
  let U_res : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1) :=
    TauCeti.Wkp.restrictL (le_top : unitIntervalOpen ≤ ⊤) (m + 1) U_top
  have hU_mem : U_res ∈ TauCeti.wkp0Submodule volume unitIntervalOpen 2 (m + 1) := by
    have h_res_lim : Tendsto (fun n =>
        TauCeti.Wkp.restrictL (le_top : unitIntervalOpen ≤ ⊤) (m + 1) (M n)) atTop (𝓝 U_res) :=
      (TauCeti.Wkp.restrictL (mu := volume) (p := 2) (le_top : unitIntervalOpen ≤ ⊤)
        (m + 1)).continuous.tendsto U_top |>.comp hM_lim
    refine (TauCeti.wkp0Submodule volume unitIntervalOpen 2 (m + 1)).isClosed.mem_of_tendsto
      h_res_lim (Filter.Eventually.of_forall fun n => ?_)
    obtain ⟨φ, hφ⟩ := hM_test n
    rw [hφ]
    exact (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2)
      (m + 1) φ).2
  let U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1) := ⟨U_res, hU_mem⟩
  have hU_val :
      (TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u := by
    have h_res := TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2)
      (le_top : unitIntervalOpen ≤ ⊤) (m + 1) U_top
    have h_top_oo : (TauCeti.Wkp.value (m + 1) U_top : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u := by
      have h1 := ae_restrict_of_ae (s := Ioo (0 : ℝ) 1) hU_top_ae
      filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxoo
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxoo
      rw [hx]
      split_ifs
      rfl
    exact h_res.trans h_top_oo
  obtain ⟨u', hu'_inH1, hu'_val, hu'_top⟩ := inH1k0_of_wkp0 U
  have hu'_eqOn : EqOn u' u (Icc (0 : ℝ) 1) := by
    have hae_oo : u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u := hu'_val.symm.trans hU_val
    have heq_oo : EqOn u' u (Ioo (0 : ℝ) 1) :=
      Measure.eqOn_open_of_ae_eq hae_oo isOpen_Ioo
        ((hu'_inH1.continuousOn_iteratedDeriv (Nat.succ_pos m)).mono Ioo_subset_Icc_self)
        ((hu.continuousOn_iteratedDeriv (Nat.succ_pos m)).mono Ioo_subset_Icc_self)
    exact heq_oo.of_subset_closure (hu'_inH1.continuousOn_iteratedDeriv (Nat.succ_pos m))
      (hu.continuousOn_iteratedDeriv (Nat.succ_pos m)) Ioo_subset_Icc_self
      (closure_Ioo (zero_lt_one' ℝ).ne).ge
  have hu'_top_eq := iteratedDerivWithin_succ_ae_eq_of_eqOn (m := m) hu'_eqOn
  refine ⟨U, hU_val, hu'_top.symm.trans hu'_top_eq⟩

/-- Full equivalence characterizing `InH1k0 (m + 1) u` via
`TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)`: `u` lies in `InH1k0 (m + 1)` if and only if
`u` is continuous on `[0, 1]` and agrees a.e. on `(0, 1)` with some
`U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)`. -/
theorem inH1k0_iff_exists_wkp0 {m : ℕ} {u : ℝ → ℝ} :
    InH1k0 (m + 1) u ↔
      ContinuousOn u (Icc (0 : ℝ) 1) ∧
        ∃ U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1),
          (TauCeti.Wkp.value (m + 1)
            (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
              =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u := by
  constructor
  · intro hu
    obtain ⟨U, hU_val, _⟩ := exists_wkp0_of_inH1k0 hu
    exact ⟨hu.continuousOn_iteratedDeriv (Nat.succ_pos m), U, hU_val⟩
  · rintro ⟨hu_cont, U, hU_val⟩
    obtain ⟨u', hu'_inH1, hu'_val, _⟩ := inH1k0_of_wkp0 U
    have hu'_eqOn : EqOn u' u (Icc (0 : ℝ) 1) := by
      have hae_oo : u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u := hu'_val.symm.trans hU_val
      have heq_oo : EqOn u' u (Ioo (0 : ℝ) 1) :=
        Measure.eqOn_open_of_ae_eq hae_oo isOpen_Ioo
          ((hu'_inH1.continuousOn_iteratedDeriv (Nat.succ_pos m)).mono Ioo_subset_Icc_self)
          (hu_cont.mono Ioo_subset_Icc_self)
      exact heq_oo.of_subset_closure (hu'_inH1.continuousOn_iteratedDeriv (Nat.succ_pos m))
        hu_cont Ioo_subset_Icc_self (closure_Ioo (zero_lt_one' ℝ).ne).ge
    refine ⟨Nat.succ_pos m, ?_, ?_, ?_⟩
    · exact hu'_inH1.memLp_top.ae_eq (iteratedDerivWithin_succ_ae_eq_of_eqOn (m := m) hu'_eqOn)
    · intro j hj x hx
      rw [← iteratedDerivWithin_congr hu'_eqOn hx, hu'_inH1.integral_iteratedDeriv j hj x hx]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hjk | hjk
      · change j + 1 = m + 1 at hjk
        rw [hjk]
        have h_m_eqOn := iteratedDerivWithin_congr (n := m) hu'_eqOn
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with t _ ht1 hmem
        rw [uIoc_of_le hx.1] at hmem
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans hx.2) ht1⟩
        have h_nhds : iteratedDerivWithin m u' (Icc (0 : ℝ) 1) =ᶠ[𝓝 t]
            iteratedDerivWithin m u (Icc (0 : ℝ) 1) :=
          Filter.eventuallyEq_of_mem (Icc_mem_nhds ht_oo.1 ht_oo.2) h_m_eqOn
        rw [show m + 1 = m.succ from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_succ]
        exact h_nhds.derivWithin_eq_of_nhds
      · refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hx.1] at ht
        exact iteratedDerivWithin_congr hu'_eqOn ⟨ht.1, ht.2.trans hx.2⟩
    · intro j hj
      rw [← iteratedDerivWithin_congr hu'_eqOn (right_mem_Icc.mpr zero_le_one_e)]
      exact hu'_inH1.right_zero j hj

/-- Norm identity identifying the squared `L^2(0, 1)` norm of `u^{(m + 1)}` with the squared
`L^2` norm of `Wkp.iteratedGradient m U` whenever `U : Wkp0 volume unitIntervalOpen 2 (m + 1)`
represents `u ∈ InH1k0 (m + 1)`. -/
theorem norm_iteratedGradient_wkp0_eq {m : ℕ} {u : ℝ → ℝ} (hu : InH1k0 (m + 1) u)
    {U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)}
    (hU : (TauCeti.Wkp.value (m + 1)
      (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u) :
    ‖TauCeti.Wkp.iteratedGradient m
        (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x) ^ 2 := by
  obtain ⟨u', hu'_inH1, hu'_val, hu'_top⟩ := inH1k0_of_wkp0 U
  have hu'_eqOn : EqOn u' u (Icc (0 : ℝ) 1) := by
    have hae_oo : u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u := hu'_val.symm.trans hU
    have heq_oo : EqOn u' u (Ioo (0 : ℝ) 1) :=
      Measure.eqOn_open_of_ae_eq hae_oo isOpen_Ioo
        ((hu'_inH1.continuousOn_iteratedDeriv (Nat.succ_pos m)).mono Ioo_subset_Icc_self)
        ((hu.continuousOn_iteratedDeriv (Nat.succ_pos m)).mono Ioo_subset_Icc_self)
    exact heq_oo.of_subset_closure (hu'_inH1.continuousOn_iteratedDeriv (Nat.succ_pos m))
      (hu.continuousOn_iteratedDeriv (Nat.succ_pos m)) Ioo_subset_Icc_self
      (closure_Ioo (zero_lt_one' ℝ).ne).ge
  have h_top_eq := iteratedDerivWithin_succ_ae_eq_of_eqOn (m := m) hu'_eqOn
  have hae_norm :
      (fun x => ‖TauCeti.Wkp.iteratedGradient m
          (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) x‖ ^ 2)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => (iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x) ^ 2 := by
    filter_upwards [hu'_top, h_top_eq] with x hx1 hx2
    rw [← (evalIteratedGradient m).norm_map, ← hx1, hx2, Real.norm_eq_abs, sq_abs]
  rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le zero_le_one_e,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hae_norm

end Papers.arxiv_2605_25637
