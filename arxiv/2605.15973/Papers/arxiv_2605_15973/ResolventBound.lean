module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Normed.KreinRutman.ResolventPositivity
public import Papers.arxiv_2605_15973.Semigroup

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Resolvent Spectral-Radius Positivity and Strict Positivity of Cone Eigenfunctions

Positivity of the Gelfand spectral radius of `(I - A)⁻¹` via explicit piecewise-linear comparison
test functions (`\eqref{deflu}`), classical `C¹` zone-primitive representation of real
eigenfunctions, and strict positivity of `(c, q)` alongside `-R < μ` for every nonzero nonnegative
eigenfunction of `tmbOperatorReal v R P` (`arXiv:2605.15973`, Section 4.1–4.2).

## Main declarations

* `εp_def`, `Mp_def`: definitional unfoldings of `εp` and `Mp`.
* `resolvent_smul_sub_tmbOperatorReal`: left-inverse identity `((s I - A)⁻¹)(s u - A u) = u`.
* `gelfandRadius_resolvent_one_pos`: `0 < gelfandRadius (LinearPMap.resolvent A 1)`.
* `eigenpair_classical_primitives`: global `C¹` zone primitives extending continuous zone
  representatives of any eigenfunction of `tmbOperatorReal`.
* `cone_eigenfunction_strict_pos`: every nonzero nonnegative eigenfunction of `tmbOperatorReal`
  has eigenvalue `μ > -R` and strictly positive zone continuous representatives on all four zones.

## Source correspondence

* Section 4.1 (`\label{sec:resolvent}`, `\eqref{deflu}`, `\eqref{Mp}`): `εp_def`, `Mp_def`,
  `gelfandRadius_resolvent_one_pos`.
* Section 4.2 (`\label{sec:eigenvalues}`): `eigenpair_classical_primitives`,
  `cone_eigenfunction_strict_pos`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-- Definitional unfolding of `εp v R P Qp`. -/
theorem εp_def (v : Fin 4 → ℝ) (R P Qp : ℝ) :
    εp v R P Qp = Qp / ((R + 1) * Qp - R * P * vMin v) := rfl

/-- Definitional unfolding of `Mp v R P Qp`. -/
theorem Mp_def (v : Fin 4 → ℝ) (R P Qp : ℝ) :
    Mp v R P Qp = R - R * P * vMin v / Qp := rfl

/-! ### 1. Resolvent Left-Inverse and Nonvanishing Spectral Radius of `(I - A)⁻¹` -/

/-- Left-inverse identity `((s I - A)⁻¹) (s u - A u) = u` on `(tmbOperatorReal v R P).domain` for
every `s > 0` in the dissipative port regime. -/
theorem resolvent_smul_sub_tmbOperatorReal {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {s : ℝ} (hs : 0 < s) (u : (tmbOperatorReal v R P).domain) :
    LinearPMap.resolvent (tmbOperatorReal v R P) s
      (s • (u : TMBRealSpace) - tmbOperatorReal v R P u) = (u : TMBRealSpace) := by
  have hmem := mem_resolventSet_tmbOperatorReal (P := P) hv_pos hR hv hs
  set φ := s • (u : TMBRealSpace) - tmbOperatorReal v R P u
  let w : (tmbOperatorReal v R P).domain :=
    ⟨LinearPMap.resolvent (tmbOperatorReal v R P) s φ, LinearPMap.resolvent_mem_domain hmem φ⟩
  have hw_eq : s • (w : TMBRealSpace) - tmbOperatorReal v R P w = φ :=
    LinearPMap.smul_sub_apply_resolvent hmem φ
  let d : (tmbOperatorReal v R P).domain := w - u
  have hd_zero : s • (d : TMBRealSpace) - tmbOperatorReal v R P d = 0 := by
    change s • ((w : TMBRealSpace) - (u : TMBRealSpace)) - tmbOperatorReal v R P (w - u) = 0
    rw [smul_sub, LinearPMap.map_sub]
    have h := sub_eq_zero.mpr hw_eq
    dsimp only [φ] at h
    exact (by abel_nf at h ⊢; exact h)
  have hinner : ⟪s • (d : TMBRealSpace) - tmbOperatorReal v R P d, (d : TMBRealSpace)⟫_ℝ = 0 := by
    rw [hd_zero, inner_zero_left]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  have hdiss := inner_tmbOperatorReal_self_nonpos (P := P) hv_pos hR hv d
  have hsq : ‖(d : TMBRealSpace)‖ ^ 2 ≤ 0 := by nlinarith
  have hn0 : (d : TMBRealSpace) = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg (d : TMBRealSpace)])
  exact sub_eq_zero.mp hn0

private noncomputable def testEndpointsC (v : Fin 4 → ℝ) : Fin 4 → ℝ × ℝ
  | 0 => (v 3, (v 2 + v 3) / 2)
  | 1 => ((v 2 + v 3) / 2, v 2)
  | 2 => (v 1, (v 0 + v 1) / 2)
  | 3 => ((v 0 + v 1) / 2, v 0)

private lemma gradient_intervalLiftL_ae (i : Fin 4) (z : ℝ × ℝ) :
    (TauCeti.W1p.gradient
      (TauCeti.W1p.intervalLiftL (zoneLeft i) (zoneRight i) z : ZoneH1Real i) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun _ ↦ z.2 - z.1 := by
  have hab := zoneLeft_lt_zoneRight i
  let w : ZoneH1Real i := TauCeti.W1p.intervalLiftL (zoneLeft i) (zoneRight i) z
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab w] with x hx hxi
  have hd1 := hx (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioo_subset_Ioc_self hxi)
  have hloc : (fun t ↦ TauCeti.W1p.intervalRepresentativeL hab w
      (Set.projIcc (zoneLeft i) (zoneRight i) hab.le t)) =ᶠ[𝓝 x]
      fun t ↦ z.1 + (z.2 - z.1) * (t - zoneLeft i) := by
    filter_upwards [Ioo_mem_nhds hxi.1 hxi.2] with t ht
    rw [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self ht),
      TauCeti.W1p.intervalRepresentativeL_intervalLiftL, zoneRight_sub_zoneLeft i, div_one]
  have hd2 : HasDerivAt (fun t ↦ z.1 + (z.2 - z.1) * (t - zoneLeft i)) (z.2 - z.1) x := by
    simpa [zero_add, mul_one] using
      (((hasDerivAt_id x).sub_const (zoneLeft i)).const_mul (z.2 - z.1)).const_add z.1
  exact hd1.unique (hd2.congr_of_eventuallyEq hloc)

private lemma value_intervalLiftL_ae (i : Fin 4) (z : ℝ × ℝ) :
    (TauCeti.W1p.value
      (TauCeti.W1p.intervalLiftL (zoneLeft i) (zoneRight i) z : ZoneH1Real i) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ z.1 + (z.2 - z.1) * (x - zoneLeft i) := by
  have hab := zoneLeft_lt_zoneRight i
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
      (TauCeti.W1p.intervalLiftL (zoneLeft i) (zoneRight i) z : ZoneH1Real i),
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [hx, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hmem),
    TauCeti.W1p.intervalRepresentativeL_intervalLiftL, zoneRight_sub_zoneLeft i, div_one]

private lemma resolvent_one_test_pointwise_bounds {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P)
    {i : Fin 4} {c_val : ℝ} (hc_min : vMin v ≤ c_val) (hc_max : c_val ≤ vMax v)
    {slope : ℝ} (hslope0 : 0 ≤ slope) (hslope_max : slope ≤ (vMax v - vMin v) / 2) :
    let Qc := (vMax v * ((vMax v - vMin v) / 2) + (1 + R * P ^ 2) * vMax v + 1) / (R * P)
    0 < Qc ∧
      0 < c_val ∧
      c_val - (-v i * slope - R * P ^ 2 * c_val + R * P * Qc) ≤ -1 ∧
      0 < Qc - (R * P * c_val - R * Qc) ∧
      Qc - (R * P * c_val - R * Qc) ≤ (1 + R) * Qc := by
  intro Qc
  have hRP : 0 < R * P := mul_pos hR hP
  have hvMin_pos : 0 < vMin v := vMin_pos hv_pos
  have hvMax_pos : 0 < vMax v := vMax_pos hv_pos
  have hdiff : 0 ≤ vMax v - vMin v := sub_nonneg.mpr (vMin_le_vMax v)
  have hQc_pos : 0 < Qc := by dsimp only [Qc]; positivity
  have hRPQc : R * P * Qc =
      vMax v * ((vMax v - vMin v) / 2) + (1 + R * P ^ 2) * vMax v + 1 := by
    dsimp only [Qc]; field_simp [hR.ne', hP.ne']
  have hc_pos : 0 < c_val := lt_of_lt_of_le hvMin_pos hc_min
  have hv_slope : v i * slope ≤ vMax v * ((vMax v - vMin v) / 2) :=
    mul_le_mul (le_vMax v i) hslope_max hslope0 hvMax_pos.le
  have hc_term : (1 + R * P ^ 2) * c_val ≤ (1 + R * P ^ 2) * vMax v :=
    mul_le_mul_of_nonneg_left hc_max (by positivity)
  have hRPc_lt : R * P * c_val < (1 + R) * Qc := by
    have h1 : R * P * c_val ≤ R * P * vMax v := mul_le_mul_of_nonneg_left hc_max hRP.le
    have hRP2_pos : 0 < (1 + R) * (vMax v * ((vMax v - vMin v) / 2) + 1) := by positivity
    have hpos2 : 0 < vMax v * (1 + R + R * P ^ 2) := by positivity
    have hid : (1 + R) * (R * P * Qc) - (R * P) * (R * P * vMax v) =
        (1 + R) * (vMax v * ((vMax v - vMin v) / 2) + 1) +
        vMax v * (1 + R + R * P ^ 2) := by
      rw [hRPQc]; ring
    have hmul_lt : (R * P) * (R * P * vMax v) < (R * P) * ((1 + R) * Qc) := by linarith
    exact h1.trans_lt (lt_of_mul_lt_mul_left hmul_lt hRP.le)
  have hRPc_pos : 0 < R * P * c_val := mul_pos hRP hc_pos
  exact ⟨hQc_pos, hc_pos, by linarith, by linarith, by linarith⟩

/-- Strictly positive lower bound on the Gelfand spectral radius of
`LinearPMap.resolvent (tmbOperatorReal v R P) 1` in the dissipative port regime. -/
theorem gelfandRadius_resolvent_one_pos {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v) :
    0 < gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) 1) := by
  set Qc : ℝ :=
    (vMax v * ((vMax v - vMin v) / 2) + (1 + R * P ^ 2) * vMax v + 1) / (R * P)
  let zC := testEndpointsC v
  let zQ : Fin 4 → ℝ × ℝ := fun _ ↦ (Qc, Qc)
  let wc : ∀ i : Fin 4, ZoneH1Real i := fun i ↦
    TauCeti.W1p.intervalLiftL (zoneLeft i) (zoneRight i) (zC i)
  let wq : ∀ i : Fin 4, ZoneH1Real i := fun i ↦
    TauCeti.W1p.intervalLiftL (zoneLeft i) (zoneRight i) (zQ i)
  let u0 : TMBRealSpace := WithLp.toLp 2
    (glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wc i)),
     glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wq i)))
  have hu0_dom : u0 ∈ tmbDomainReal v := by
    refine ⟨glueZoneLp_mem_piecewiseH1SubmoduleReal wc,
      glueZoneLp_mem_piecewiseH1SubmoduleReal wq, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩
    · dsimp only [u0, wc, WithLp.toLp_fst]
      rw [traceRightReal_intervalLiftL, traceLeftReal_intervalLiftL]; rfl
    · dsimp only [u0, wc, WithLp.toLp_fst]
      rw [traceRightReal_intervalLiftL, traceLeftReal_intervalLiftL]; rfl
    · dsimp only [u0, wc, WithLp.toLp_fst]
      rw [traceLeftReal_intervalLiftL, traceRightReal_intervalLiftL]
      dsimp only [zC, testEndpointsC]; ring
    · dsimp only [u0, wc, WithLp.toLp_fst]
      rw [traceLeftReal_intervalLiftL, traceRightReal_intervalLiftL]
      dsimp only [zC, testEndpointsC]; ring
    · dsimp only [u0, wq, WithLp.toLp_snd]
      rw [traceRightReal_intervalLiftL, traceLeftReal_intervalLiftL]
  let uD : (tmbOperatorReal v R P).domain := ⟨u0, hu0_dom⟩
  have hzC_bounds : ∀ i : Fin 4,
      vMin v ≤ (zC i).1 ∧ (zC i).1 ≤ vMax v ∧
      vMin v ≤ (zC i).2 ∧ (zC i).2 ≤ vMax v ∧
      0 ≤ (zC i).2 - (zC i).1 ∧ (zC i).2 - (zC i).1 ≤ (vMax v - vMin v) / 2 := fun i ↦ by
    have h0min := vMin_le v 0; have h0max := le_vMax v 0
    have h1min := vMin_le v 1; have h1max := le_vMax v 1
    have h2min := vMin_le v 2; have h2max := le_vMax v 2
    have h3min := vMin_le v 3; have h3max := le_vMax v 3
    obtain ⟨hv10, hv12, hv32, hv30⟩ := hv
    fin_cases i <;> dsimp only [zC, testEndpointsC] <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let φ : TMBRealSpace := (1 : ℝ) • u0 - tmbOperatorReal v R P uD
  have hTφ : LinearPMap.resolvent (tmbOperatorReal v R P) 1 φ = u0 :=
    resolvent_smul_sub_tmbOperatorReal hv_pos hR hv zero_lt_one uD
  have hφ_zones : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      x ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
        0 < u0.fst x ∧ u0.snd x = Qc ∧ φ.fst x ≤ -1 ∧
          0 < φ.snd x ∧ φ.snd x ≤ (1 + R) * Qc := fun i ↦ by
    have hpc : zonePieceReal (cPieceReal uD) i = wc i := zonePieceReal_glueZoneLp wc i
    have hpq : zonePieceReal (qPieceReal uD) i = wq i := zonePieceReal_glueZoneLp wq i
    have hae_zone : ∀ᵐ x ∂volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)),
        0 < u0.fst x ∧ u0.snd x = Qc ∧ φ.fst x ≤ -1 ∧
          0 < φ.snd x ∧ φ.snd x ≤ (1 + R) * Qc := by
      filter_upwards [glueZoneLp_ae_zone ℝ (fun j ↦ TauCeti.W1p.value (wc j)) i,
        glueZoneLp_ae_zone ℝ (fun j ↦ TauCeti.W1p.value (wq j)) i,
        value_intervalLiftL_ae i (zC i), value_intervalLiftL_ae i (zQ i),
        gradient_intervalLiftL_ae i (zC i), gradient_intervalLiftL_ae i (zQ i),
        tmbOperatorReal_apply_fst_ae_zone v R P uD i,
        tmbOperatorReal_apply_snd_ae_zone v R P uD i,
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (Lp.coeFn_sub ((1 : ℝ) • u0.fst) (tmbOperatorReal v R P uD).fst),
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (Lp.coeFn_sub ((1 : ℝ) • u0.snd) (tmbOperatorReal v R P uD).snd),
        ae_restrict_mem measurableSet_Ioo]
        with x huc huq hvc hvq hgc hgq hAf hAs hsf hss hxi
      rw [hpc] at hAf; rw [hpq] at hAs
      have ht0 : 0 ≤ x - zoneLeft i := sub_nonneg.mpr hxi.1.le
      have ht1 : x - zoneLeft i ≤ 1 := by
        have := zoneRight_sub_zoneLeft i; linarith [hxi.2]
      obtain ⟨hb1, _, _, hb4, hslope0, hslope_max⟩ := hzC_bounds i
      have huf_eq : u0.fst x = (zC i).1 + ((zC i).2 - (zC i).1) * (x - zoneLeft i) :=
        huc.trans hvc
      have hus_eq : u0.snd x = Qc :=
        huq.trans (hvq.trans (by dsimp only [zQ]; ring))
      have huf_min : vMin v ≤ u0.fst x := by
        rw [huf_eq]
        have : 0 ≤ ((zC i).2 - (zC i).1) * (x - zoneLeft i) := mul_nonneg hslope0 ht0
        linarith
      have huf_max : u0.fst x ≤ vMax v := by
        rw [huf_eq]
        have : ((zC i).2 - (zC i).1) * (x - zoneLeft i) ≤ ((zC i).2 - (zC i).1) * 1 :=
          mul_le_mul_of_nonneg_left ht1 hslope0
        linarith
      have huD_fst : (uD : TMBRealSpace).fst x = u0.fst x := rfl
      have huD_snd : (uD : TMBRealSpace).snd x = u0.snd x := rfl
      have hφf_eq : φ.fst x = u0.fst x -
          (-v i * ((zC i).2 - (zC i).1) - R * P ^ 2 * u0.fst x + R * P * Qc) := by
        have hs1 : ((1 : ℝ) • u0.fst) x = u0.fst x := by rw [one_smul]
        change ((1 : ℝ) • u0.fst - (tmbOperatorReal v R P uD).fst) x = _
        rw [hsf, Pi.sub_apply, hs1, hAf, hgc, huD_fst, huD_snd, hus_eq]
      have hφs_eq : φ.snd x = Qc - (R * P * u0.fst x - R * Qc) := by
        have hs1 : ((1 : ℝ) • u0.snd) x = u0.snd x := by rw [one_smul]
        change ((1 : ℝ) • u0.snd - (tmbOperatorReal v R P uD).snd) x = _
        rw [hss, Pi.sub_apply, hs1, hAs, hgq, huD_fst, huD_snd, hus_eq]
        dsimp only [zQ]; ring
      obtain ⟨_, hc_pos, hbd1, hbd2, hbd3⟩ :=
        resolvent_one_test_pointwise_bounds hv_pos hR hP (i := i) huf_min huf_max hslope0 hslope_max
      exact ⟨hc_pos, hus_eq, hφf_eq ▸ hbd1, hφs_eq ▸ hbd2, hφs_eq ▸ hbd3⟩
    exact ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hae_zone)
  have hφ_ae : ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      0 < u0.fst x ∧ u0.snd x = Qc ∧ φ.fst x ≤ -1 ∧
        0 < φ.snd x ∧ φ.snd x ≤ (1 + R) * Qc := by
    filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hφ_zones] with x ⟨i, hi⟩ hx
    exact hx i hi
  let y : TMBRealSpace := -φ
  have hy_not : y ∉ tmbNonnegCone := by
    intro hy
    have : (ae (volume.restrict (Set.Ioo (-2 : ℝ) 2))).NeBot := ae_restrict_neBot.mpr (by simp)
    obtain ⟨x, ⟨_, _, _, hφs_pos, _⟩, hy_snd, hneg⟩ :=
      (hφ_ae.and (hy.2.and (Lp.coeFn_neg φ.snd))).exists
    change 0 ≤ (-φ.snd) x at hy_snd
    rw [hneg, Pi.neg_apply] at hy_snd
    linarith
  set ε : ℝ := 1 / (2 * (1 + R))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hQc_pos : 0 < Qc :=
    (resolvent_one_test_pointwise_bounds hv_pos hR hP (i := 0) le_rfl (vMin_le_vMax v)
      le_rfl (div_nonneg (sub_nonneg.mpr (vMin_le_vMax v)) zero_le_two)).1
  have hsub_mem : ε • y - LinearPMap.resolvent (tmbOperatorReal v R P) 1 y ∈ tmbNonnegCone := by
    have hTy : LinearPMap.resolvent (tmbOperatorReal v R P) 1 y = -u0 := by
      dsimp only [y]; rw [map_neg, hTφ]
    have hrew : ε • y - LinearPMap.resolvent (tmbOperatorReal v R P) 1 y = u0 - ε • φ := by
      rw [hTy]; dsimp only [y]; module
    rw [hrew, mem_tmbNonnegCone_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hφ_ae, Lp.coeFn_sub u0.fst (ε • φ.fst), Lp.coeFn_smul ε φ.fst]
        with x ⟨hu_pos, _, hφ_neg, _, _⟩ hsub hsm
      change 0 ≤ (u0.fst - ε • φ.fst) x
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
      have : ε * φ.fst x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le (by linarith)
      linarith
    · filter_upwards [hφ_ae, Lp.coeFn_sub u0.snd (ε • φ.snd), Lp.coeFn_smul ε φ.snd]
        with x ⟨_, huq_eq, _, _, hφs_le⟩ hsub hsm
      change 0 ≤ (u0.snd - ε • φ.snd) x
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, huq_eq]
      have h1 : ε * φ.snd x ≤ Qc / 2 := by
        calc ε * φ.snd x ≤ ε * ((1 + R) * Qc) := mul_le_mul_of_nonneg_left hφs_le hε_pos.le
          _ = Qc / 2 := by dsimp only [ε]; field_simp [(by positivity : 1 + R ≠ 0)]
      linarith
  have hle : ε ≤ gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) 1) :=
    ContinuousLinearMap.le_gelfandRadius_of_sub_apply_mem_cone_not_mem
      isTotalCone_tmbNonnegCone.isProperConvexCone
      (mapsTo_resolvent_tmbNonnegCone hv_pos hR hP hv zero_lt_one) hy_not hsub_mem
  exact hε_pos.trans_le hle

/-! ### 2. Strict Zonewise Positivity and `-R < μ` for Nonnegative Eigenfunctions -/

private lemma intervalRepresentativeL_nonneg_of_ae_nonneg (i : Fin 4) (w : ZoneH1Real i)
    (hae : ∀ᵐ x ∂volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)),
      0 ≤ TauCeti.W1p.value w x) (y : Set.Icc (zoneLeft i) (zoneRight i)) :
    0 ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i) w y := by
  have hab := zoneLeft_lt_zoneRight i
  set F := TauCeti.W1p.intervalRepresentativeL hab w
  by_contra hneg
  push Not at hneg
  have hopen : IsOpen {z : Set.Icc (zoneLeft i) (zoneRight i) | F z < 0} :=
    isOpen_lt F.continuous continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen y hneg
  set a := max (zoneLeft i) (y.1 - δ / 2)
  set b := min (zoneRight i) (y.1 + δ / 2)
  have hab' : a < b := by
    refine max_lt (lt_min hab ?_) (lt_min ?_ ?_)
    · linarith [y.2.1]
    · linarith [y.2.2]
    · linarith
  have hsub : Set.Ioo a b ⊆ Set.Ioo (zoneLeft i) (zoneRight i) := fun x hx ↦
    ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hne : (ae (volume.restrict (Set.Ioo a b))).NeBot :=
    ae_restrict_neBot.mpr (by simp [hab'])
  have hae_sub : ∀ᵐ x ∂volume.restrict (Set.Ioo a b),
      0 ≤ F (Set.projIcc (zoneLeft i) (zoneRight i) hab.le x) ∧ x ∈ Set.Ioo a b := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
      ae_restrict_of_ae_restrict_of_subset hsub
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab w),
      ae_restrict_mem measurableSet_Ioo] with x h0 heq hx
    exact ⟨heq ▸ h0, hx⟩
  obtain ⟨x, hF_nonneg, hx_ab⟩ := hae_sub.exists
  have hx_Icc : x ∈ Set.Icc (zoneLeft i) (zoneRight i) := Set.Ioo_subset_Icc_self (hsub hx_ab)
  rw [Set.projIcc_of_mem hab.le hx_Icc] at hF_nonneg
  have hdist : dist (⟨x, hx_Icc⟩ : Set.Icc (zoneLeft i) (zoneRight i)) y < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right (zoneLeft i) (y.1 - δ / 2)).trans_lt hx_ab.1],
      by linarith [hx_ab.2.trans_le (min_le_right (zoneRight i) (y.1 + δ / 2))]⟩
  have hF_lt : F ⟨x, hx_Icc⟩ < 0 := hball hdist
  linarith

/-- Global `C¹` zone primitives extending the continuous zone representatives of any real
eigenfunction `tmbOperatorReal v R P u = μ • u`. -/
theorem eigenpair_classical_primitives {v : Fin 4 → ℝ} (hv_pos : ∀ i, 0 < v i)
    {R P μ : ℝ} (u : (tmbOperatorReal v R P).domain)
    (heig : tmbOperatorReal v R P u = μ • (u : TMBRealSpace)) :
    let uR : tmbDomainReal v := u
    let C := fun i ↦ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal (cPieceReal uR) i)
    let Q := fun i ↦ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal (qPieceReal uR) i)
    ∃ (c_ext q_ext : Fin 4 → ℝ → ℝ),
      (∀ i x (hx : x ∈ Set.Icc (zoneLeft i) (zoneRight i)), c_ext i x = C i ⟨x, hx⟩) ∧
      (∀ i x (hx : x ∈ Set.Icc (zoneLeft i) (zoneRight i)), q_ext i x = Q i ⟨x, hx⟩) ∧
      (∀ i x, HasDerivAt (c_ext i)
        (-(μ + R * P ^ 2) / v i *
            C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
          (R * P / v i) *
            Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)) x) ∧
      (∀ i x, HasDerivAt (q_ext i)
        (-R * P *
            C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
          (μ + R) *
            Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)) x) := by
  intro uR C Q
  let fc : Fin 4 → ℝ → ℝ := fun i x ↦
    -(μ + R * P ^ 2) / v i *
        C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
      (R * P / v i) *
        Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)
  let fq : Fin 4 → ℝ → ℝ := fun i x ↦
    -R * P *
        C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
      (μ + R) *
        Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)
  have hfc_cont : ∀ i, Continuous (fc i) := fun i ↦
    (continuous_const.mul ((C i).continuous.comp continuous_projIcc)).add
      (continuous_const.mul ((Q i).continuous.comp continuous_projIcc))
  have hfq_cont : ∀ i, Continuous (fq i) := fun i ↦
    (continuous_const.mul ((C i).continuous.comp continuous_projIcc)).add
      (continuous_const.mul ((Q i).continuous.comp continuous_projIcc))
  let c_ext : Fin 4 → ℝ → ℝ := fun i x ↦
    C i ⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ +
      ∫ s in zoneLeft i..x, fc i s
  let q_ext : Fin 4 → ℝ → ℝ := fun i x ↦
    Q i ⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ +
      ∫ s in zoneLeft i..x, fq i s
  refine ⟨c_ext, q_ext, fun i x hx ↦ ?_, fun i x hx ↦ ?_, fun i x ↦ ?_, fun i x ↦ ?_⟩
  · have hab := zoneLeft_lt_zoneRight i
    have hgrad_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
        TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) s = fc i s := by
      have heig_fst : ((tmbOperatorReal v R P u).fst : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
          ((μ • (u : TMBRealSpace).fst : Lp ℝ 2 _) : ℝ → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (congrArg (fun z : TMBRealSpace ↦ (z.fst : ℝ → ℝ)) heig).eventuallyEq
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [heig_fst, tmbOperatorReal_apply_fst_ae_zone v R P u i,
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (Lp.coeFn_smul μ (u : TMBRealSpace).fst),
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
          (zonePieceReal (cPieceReal uR) i)).symm.trans (zonePieceReal_ae (cPieceReal uR) i),
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
          (zonePieceReal (qPieceReal uR) i)).symm.trans (zonePieceReal_ae (qPieceReal uR) i)]
        with s peig pop psm pc pq
      have hcs : (u : TMBRealSpace).fst s = C i (Set.projIcc (zoneLeft i) (zoneRight i) hab.le s) :=
        by rw [← cPieceReal_coe uR]; exact pc.symm
      have hqs : (u : TMBRealSpace).snd s = Q i (Set.projIcc (zoneLeft i) (zoneRight i) hab.le s) :=
        by rw [← qPieceReal_coe uR]; exact pq.symm
      have hc_u : cPieceReal u = cPieceReal uR := rfl
      rw [pop, hc_u, psm, Pi.smul_apply, smul_eq_mul, hcs, hqs] at peig
      dsimp only [fc]
      have hvi : v i ≠ 0 := (hv_pos i).ne'
      field_simp [hvi]
      linear_combination -peig
    have hint_eq : ∫ s in zoneLeft i..x, fc i s =
        ∫ s in zoneLeft i..x, TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hgrad_ae, volume.ae_ne x] with s hs hne hmem
      rw [Set.uIoc_of_le hx.1] at hmem
      exact (hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hne).trans_le hx.2⟩).symm
    dsimp only [c_ext]
    rw [hint_eq, TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab
      (zonePieceReal (cPieceReal uR) i) ⟨zoneLeft i, Set.left_mem_Icc.mpr hab.le⟩ ⟨x, hx⟩,
      add_sub_cancel]
  · have hab := zoneLeft_lt_zoneRight i
    have hgrad_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
        TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i) s = fq i s := by
      have heig_snd : ((tmbOperatorReal v R P u).snd : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
          ((μ • (u : TMBRealSpace).snd : Lp ℝ 2 _) : ℝ → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (congrArg (fun z : TMBRealSpace ↦ (z.snd : ℝ → ℝ)) heig).eventuallyEq
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [heig_snd, tmbOperatorReal_apply_snd_ae_zone v R P u i,
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (Lp.coeFn_smul μ (u : TMBRealSpace).snd),
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
          (zonePieceReal (cPieceReal uR) i)).symm.trans (zonePieceReal_ae (cPieceReal uR) i),
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
          (zonePieceReal (qPieceReal uR) i)).symm.trans (zonePieceReal_ae (qPieceReal uR) i)]
        with s peig pop psm pc pq
      have hcs : (u : TMBRealSpace).fst s = C i (Set.projIcc (zoneLeft i) (zoneRight i) hab.le s) :=
        by rw [← cPieceReal_coe uR]; exact pc.symm
      have hqs : (u : TMBRealSpace).snd s = Q i (Set.projIcc (zoneLeft i) (zoneRight i) hab.le s) :=
        by rw [← qPieceReal_coe uR]; exact pq.symm
      have hq_u : qPieceReal u = qPieceReal uR := rfl
      rw [pop, hq_u, psm, Pi.smul_apply, smul_eq_mul, hcs, hqs] at peig
      dsimp only [fq]
      linear_combination peig
    have hint_eq : ∫ s in zoneLeft i..x, fq i s =
        ∫ s in zoneLeft i..x, TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hgrad_ae, volume.ae_ne x] with s hs hne hmem
      rw [Set.uIoc_of_le hx.1] at hmem
      exact (hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hne).trans_le hx.2⟩).symm
    dsimp only [q_ext]
    rw [hint_eq, TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab
      (zonePieceReal (qPieceReal uR) i) ⟨zoneLeft i, Set.left_mem_Icc.mpr hab.le⟩ ⟨x, hx⟩,
      add_sub_cancel]
  · exact (intervalIntegral.integral_hasDerivAt_right
      ((hfc_cont i).intervalIntegrable (zoneLeft i) x)
      ((hfc_cont i).stronglyMeasurableAtFilter volume (𝓝 x))
      (hfc_cont i).continuousAt).const_add _
  · exact (intervalIntegral.integral_hasDerivAt_right
      ((hfq_cont i).intervalIntegrable (zoneLeft i) x)
      ((hfq_cont i).stronglyMeasurableAtFilter volume (𝓝 x))
      (hfq_cont i).continuousAt).const_add _

/-- Every nonzero eigenfunction `u` of `tmbOperatorReal v R P` in `tmbNonnegCone` has eigenvalue
`μ > -R` and strictly positive continuous zone representatives `C_i > 0`, `Q_i > 0` across all
four closed zones `[zoneLeft i, zoneRight i]`. -/
theorem cone_eigenfunction_strict_pos {v : Fin 4 → ℝ} {R P μ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P)
    {u : (tmbOperatorReal v R P).domain}
    (hu_cone : (u : TMBRealSpace) ∈ tmbNonnegCone)
    (hu_ne : (u : TMBRealSpace) ≠ 0)
    (heig : tmbOperatorReal v R P u = μ • (u : TMBRealSpace)) :
    let uR : tmbDomainReal v := u
    let C := fun i ↦ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal (cPieceReal uR) i)
    let Q := fun i ↦ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal (qPieceReal uR) i);
    -R < μ ∧
    (∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)), 0 < C i y ∧ 0 < Q i y) ∧
    (∃ m > 0, ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
      m ≤ C i y ∧ m ≤ Q i y) := by
  intro uR C Q
  have hRP : 0 < R * P := mul_pos hR hP
  have hC_nn : ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)), 0 ≤ C i y := fun i y ↦ by
    refine intervalRepresentativeL_nonneg_of_ae_nonneg i _ ?_ y
    filter_upwards [zonePieceReal_ae (cPieceReal uR) i,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) hu_cone.1] with x hx h0
    rw [hx, cPieceReal_coe]; exact h0
  have hQ_nn : ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)), 0 ≤ Q i y := fun i y ↦ by
    refine intervalRepresentativeL_nonneg_of_ae_nonneg i _ ?_ y
    filter_upwards [zonePieceReal_ae (qPieceReal uR) i,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) hu_cone.2] with x hx h0
    rw [hx, qPieceReal_coe]; exact h0
  obtain ⟨c_ext, q_ext, hc_eq, hq_eq, hc_der, hq_der⟩ :=
    eigenpair_classical_primitives hv_pos u heig
  let g : Fin 4 → ℝ → ℝ := fun i x ↦ Real.exp (-(μ + R) * x) * q_ext i x
  let dg : Fin 4 → ℝ → ℝ := fun i x ↦
    Real.exp (-(μ + R) * x) *
      ((-R * P * C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
          (μ + R) * Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)) -
        (μ + R) * q_ext i x)
  have hg_der : ∀ i x, HasDerivAt (g i) (dg i x) x := fun i x ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-(μ + R) * t))
        (Real.exp (-(μ + R) * x) * (-(μ + R))) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-(μ + R))).exp
    exact (h1.mul (hq_der i x)).congr_deriv (by dsimp only [dg]; ring)
  have hq_cont : ∀ i, Continuous (q_ext i) :=
    fun i ↦ continuous_iff_continuousAt.mpr fun t ↦ (hq_der i t).continuousAt
  have hdg_cont : ∀ i, Continuous (dg i) := fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.mul ((C i).continuous.comp continuous_projIcc)).add
        (continuous_const.mul ((Q i).continuous.comp continuous_projIcc))).sub
        (continuous_const.mul (hq_cont i)))
  have hg_anti : ∀ (i : Fin 4) {a b : ℝ},
      a ∈ Set.Icc (zoneLeft i) (zoneRight i) → b ∈ Set.Icc (zoneLeft i) (zoneRight i) →
      a ≤ b → g i b ≤ g i a := fun i {a b} ha hb hab_le ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hg_der i x) ((hdg_cont i).intervalIntegrable a b)
    have hnonpos : ∫ x in a..b, dg i x ≤ 0 := by
      refine (intervalIntegral.integral_mono_on hab_le ((hdg_cont i).intervalIntegrable a b)
        intervalIntegrable_const fun x hx ↦ ?_).trans_eq intervalIntegral.integral_zero
      have hxIcc : x ∈ Set.Icc (zoneLeft i) (zoneRight i) := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
      dsimp only [dg]
      rw [hq_eq i x hxIcc, Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le hxIcc]
      have hterm : (-R * P * C i ⟨x, hxIcc⟩ + (μ + R) * Q i ⟨x, hxIcc⟩) -
          (μ + R) * Q i ⟨x, hxIcc⟩ = -(R * P * C i ⟨x, hxIcc⟩) := by ring
      rw [hterm]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (neg_nonpos.mpr (mul_nonneg hRP.le (hC_nn i ⟨x, hxIcc⟩)))
    linarith
  have hQ_zero_prop : ∀ (i : Fin 4),
      Q i ⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ = 0 →
      (∀ y : Set.Icc (zoneLeft i) (zoneRight i), Q i y = 0) ∧
      Q (i + 1) ⟨zoneLeft (i + 1), Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i + 1)).le⟩ = 0 :=
    fun i hQL ↦ by
      have hall : ∀ y : Set.Icc (zoneLeft i) (zoneRight i), Q i y = 0 := fun y ↦ by
        have hle := hg_anti i (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le) y.2 y.2.1
        dsimp only [g] at hle
        rw [hq_eq i _ (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le), hQL, mul_zero,
          hq_eq i y.1 y.2] at hle
        exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hQ_nn i y)
      refine ⟨hall, ?_⟩
      have hR_eq : Q i ⟨zoneRight i, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ =
          qTraceRightReal v uR i := by
        rw [qTraceRightReal_def, traceRightReal_def, TauCeti.W1p.intervalTraceL_apply]
      have hL_eq : Q (i + 1)
          ⟨zoneLeft (i + 1), Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i + 1)).le⟩ =
          qTraceLeftReal v uR (i + 1) := by
        rw [qTraceLeftReal_def, traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
      rw [hL_eq, ← qTraceRightReal_eq_succ v uR i, ← hR_eq]
      exact hall _
  have hQ_pos : ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)), 0 < Q i y := by
    intro i₀ y₀
    rcases lt_or_eq_of_le (hQ_nn i₀ y₀) with hpos | hzero
    · exact hpos
    · exfalso
      have hQR : Q i₀ ⟨zoneRight i₀, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i₀).le⟩ = 0 := by
        have hle := hg_anti i₀ y₀.2 (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i₀).le) y₀.2.2
        dsimp only [g] at hle
        rw [hq_eq i₀ y₀.1 y₀.2, ← hzero, mul_zero,
          hq_eq i₀ _ (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i₀).le)] at hle
        exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hQ_nn i₀ _)
      have hQL1 : Q (i₀ + 1)
          ⟨zoneLeft (i₀ + 1), Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i₀ + 1)).le⟩ = 0 := by
        have hR_eq : Q i₀ ⟨zoneRight i₀, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i₀).le⟩ =
            qTraceRightReal v uR i₀ := by
          rw [qTraceRightReal_def, traceRightReal_def, TauCeti.W1p.intervalTraceL_apply]
        have hL_eq : Q (i₀ + 1)
            ⟨zoneLeft (i₀ + 1), Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i₀ + 1)).le⟩ =
            qTraceLeftReal v uR (i₀ + 1) := by
          rw [qTraceLeftReal_def, traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
        rw [hL_eq, ← qTraceRightReal_eq_succ v uR i₀, ← hR_eq, hQR]
      obtain ⟨hQ1, hQL2⟩ := hQ_zero_prop (i₀ + 1) hQL1
      obtain ⟨hQ2, hQL3⟩ := hQ_zero_prop (i₀ + 1 + 1) hQL2
      obtain ⟨hQ3, hQL4⟩ := hQ_zero_prop (i₀ + 1 + 1 + 1) hQL3
      obtain ⟨hQ4, _⟩ := hQ_zero_prop (i₀ + 1 + 1 + 1 + 1) hQL4
      have hQ_all : ∀ (j : Fin 4) (z : Set.Icc (zoneLeft j) (zoneRight j)), Q j z = 0 := by
        intro j z
        have hj : j = i₀ + 1 ∨ j = i₀ + 1 + 1 ∨ j = i₀ + 1 + 1 + 1 ∨ j = i₀ + 1 + 1 + 1 + 1 := by
          fin_cases i₀ <;> fin_cases j <;> decide
        rcases hj with rfl | rfl | rfl | rfl
        · exact hQ1 z
        · exact hQ2 z
        · exact hQ3 z
        · exact hQ4 z
      have hC_oo : ∀ (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Ioo (zoneLeft j) (zoneRight j)),
          C j ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0 := fun j {x} hx ↦ by
        have hloc : q_ext j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
          rw [hq_eq j s (Set.Ioo_subset_Icc_self hs), hQ_all j _]
        have hd0 : HasDerivAt (q_ext j) 0 x :=
          (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hloc
        have hval := (hq_der j x).unique hd0
        rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight j).le (Set.Ioo_subset_Icc_self hx),
          hQ_all j _, mul_zero, add_zero] at hval
        nlinarith
      apply hu_ne
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply Lp.ext
        have hzs : ∀ j : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            x ∈ Set.Ioo (zoneLeft j) (zoneRight j) →
              (u : TMBRealSpace).fst x =
                ((0 : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) : ℝ → ℝ) x := fun j ↦ by
          have hae := ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zoneLeft_lt_zoneRight j)
            (zonePieceReal (cPieceReal uR) j)).symm.trans (zonePieceReal_ae (cPieceReal uR) j))
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
          refine ae_restrict_of_ae ?_
          filter_upwards [hae, (ae_restrict_iff' measurableSet_Ioo).mp
            (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))] with x hx hz hxj
          have hx' := hx hxj
          rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight j).le (Set.Ioo_subset_Icc_self hxj),
            cPieceReal_coe, hC_oo j hxj] at hx'
          rw [← hx', hz (Ioo_zone_subset_Ioo j hxj), Pi.zero_apply]
        filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzs] with x ⟨j, hj⟩ hx
        exact hx j hj
      · apply Lp.ext
        have hzs : ∀ j : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            x ∈ Set.Ioo (zoneLeft j) (zoneRight j) →
              (u : TMBRealSpace).snd x =
                ((0 : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) : ℝ → ℝ) x := fun j ↦ by
          have hae := ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zoneLeft_lt_zoneRight j)
            (zonePieceReal (qPieceReal uR) j)).symm.trans (zonePieceReal_ae (qPieceReal uR) j))
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
          refine ae_restrict_of_ae ?_
          filter_upwards [hae, (ae_restrict_iff' measurableSet_Ioo).mp
            (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))] with x hx hz hxj
          have hx' := hx hxj
          rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight j).le (Set.Ioo_subset_Icc_self hxj),
            qPieceReal_coe, hQ_all j _] at hx'
          rw [← hx', hz (Ioo_zone_subset_Ioo j hxj), Pi.zero_apply]
        filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzs] with x ⟨j, hj⟩ hx
        exact hx j hj
  let h : Fin 4 → ℝ → ℝ := fun i x ↦ Real.exp (((μ + R * P ^ 2) / v i) * x) * c_ext i x
  let dh : Fin 4 → ℝ → ℝ := fun i x ↦
    Real.exp (((μ + R * P ^ 2) / v i) * x) *
      ((-(μ + R * P ^ 2) / v i *
            C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
          (R * P / v i) *
            Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)) +
        ((μ + R * P ^ 2) / v i) * c_ext i x)
  have hh_der : ∀ i x, HasDerivAt (h i) (dh i x) x := fun i x ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (((μ + R * P ^ 2) / v i) * t))
        (Real.exp (((μ + R * P ^ 2) / v i) * x) * ((μ + R * P ^ 2) / v i)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul ((μ + R * P ^ 2) / v i)).exp
    exact (h1.mul (hc_der i x)).congr_deriv (by dsimp only [dh]; ring)
  have hc_cont : ∀ i, Continuous (c_ext i) :=
    fun i ↦ continuous_iff_continuousAt.mpr fun t ↦ (hc_der i t).continuousAt
  have hdh_cont : ∀ i, Continuous (dh i) := fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.mul ((C i).continuous.comp continuous_projIcc)).add
        (continuous_const.mul ((Q i).continuous.comp continuous_projIcc))).add
        (continuous_const.mul (hc_cont i)))
  have hQ_min_zone : ∀ i : Fin 4, ∃ qm > 0,
      ∀ y : Set.Icc (zoneLeft i) (zoneRight i), qm ≤ Q i y := fun i ↦ by
    have : Nonempty (Set.Icc (zoneLeft i) (zoneRight i)) :=
      ⟨⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩⟩
    obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (Q i).continuous.continuousOn
    exact ⟨Q i y, hQ_pos i y, fun z ↦ hy (Set.mem_univ z)⟩
  have hh_diff_lb : ∀ (i : Fin 4) {a b : ℝ},
      a ∈ Set.Icc (zoneLeft i) (zoneRight i) → b ∈ Set.Icc (zoneLeft i) (zoneRight i) →
      a ≤ b → ∃ κ > 0, (b - a) * κ ≤ h i b - h i a := fun i {a b} ha hb hab_le ↦ by
    obtain ⟨qm, hqm_pos, hqm⟩ := hQ_min_zone i
    let e_min := min (Real.exp (((μ + R * P ^ 2) / v i) * zoneLeft i))
      (Real.exp (((μ + R * P ^ 2) / v i) * zoneRight i))
    have he_pos : 0 < e_min := lt_min (Real.exp_pos _) (Real.exp_pos _)
    let κ := e_min * ((R * P / v i) * qm)
    have hκ_pos : 0 < κ := mul_pos he_pos (mul_pos (div_pos hRP (hv_pos i)) hqm_pos)
    refine ⟨κ, hκ_pos, ?_⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hh_der i x) ((hdh_cont i).intervalIntegrable a b)
    have hge : ∫ _x in a..b, κ ≤ ∫ x in a..b, dh i x := by
      refine intervalIntegral.integral_mono_on hab_le intervalIntegrable_const
        ((hdh_cont i).intervalIntegrable a b) fun x hx ↦ ?_
      have hxIcc : x ∈ Set.Icc (zoneLeft i) (zoneRight i) := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
      dsimp only [dh]
      rw [hc_eq i x hxIcc, Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le hxIcc]
      have hsimp : (-(μ + R * P ^ 2) / v i * C i ⟨x, hxIcc⟩ + (R * P / v i) * Q i ⟨x, hxIcc⟩) +
          ((μ + R * P ^ 2) / v i) * C i ⟨x, hxIcc⟩ = (R * P / v i) * Q i ⟨x, hxIcc⟩ := by ring
      rw [hsimp]
      have hexp_ge : e_min ≤ Real.exp (((μ + R * P ^ 2) / v i) * x) := by
        rcases le_or_gt 0 ((μ + R * P ^ 2) / v i) with hα | hα
        · exact (min_le_left _ _).trans (Real.exp_le_exp.mpr (by nlinarith [hxIcc.1]))
        · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (by nlinarith [hxIcc.2]))
      exact mul_le_mul hexp_ge (mul_le_mul_of_nonneg_left (hqm ⟨x, hxIcc⟩)
        (div_pos hRP (hv_pos i)).le)
        (mul_nonneg (div_pos hRP (hv_pos i)).le hqm_pos.le) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    linarith
  have hCR_pos : ∀ i : Fin 4,
      0 < C i ⟨zoneRight i, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ := fun i ↦ by
    obtain ⟨κ, hκ_pos, hlb⟩ := hh_diff_lb i
      (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)
      (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le) (zoneLeft_lt_zoneRight i).le
    rw [zoneRight_sub_zoneLeft i, one_mul] at hlb
    have hhL : 0 ≤ h i (zoneLeft i) := by
      dsimp only [h]
      rw [hc_eq i _ (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)]
      exact mul_nonneg (Real.exp_pos _).le (hC_nn i _)
    have hhR : 0 < h i (zoneRight i) := by linarith
    dsimp only [h] at hhR
    rw [hc_eq i _ (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)] at hhR
    exact pos_of_mul_pos_right hhR (Real.exp_pos _).le
  have htrL_eq : ∀ k : Fin 4,
      C k ⟨zoneLeft k, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight k).le⟩ =
        cTraceLeftReal v uR k := fun k ↦ by
    rw [cTraceLeftReal_def, traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
  have htrR_eq : ∀ k : Fin 4,
      C k ⟨zoneRight k, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight k).le⟩ =
        cTraceRightReal v uR k := fun k ↦ by
    rw [cTraceRightReal_def, traceRightReal_def, TauCeti.W1p.intervalTraceL_apply]
  have hCL_pos : ∀ i : Fin 4,
      0 < C i ⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ := fun i ↦ by
    rw [htrL_eq i]
    fin_cases i <;> dsimp only
    · have hbal := v_zero_mul_cTraceLeftReal_zero v uR
      have hpos3 : 0 < v 3 * cTraceRightReal v uR 3 :=
        mul_pos (hv_pos 3) (htrR_eq 3 ▸ hCR_pos 3)
      exact pos_of_mul_pos_right (hbal.symm ▸ hpos3) (hv_pos 0).le
    · change 0 < cTraceLeftReal v uR 1
      rw [← cTraceRightReal_zero_eq v uR, ← htrR_eq 0]; exact hCR_pos 0
    · have hbal := v_two_mul_cTraceLeftReal_two v uR
      have hpos1 : 0 < v 1 * cTraceRightReal v uR 1 :=
        mul_pos (hv_pos 1) (htrR_eq 1 ▸ hCR_pos 1)
      exact pos_of_mul_pos_right (hbal.symm ▸ hpos1) (hv_pos 2).le
    · change 0 < cTraceLeftReal v uR 3
      rw [← cTraceRightReal_two_eq v uR, ← htrR_eq 2]; exact hCR_pos 2
  have hC_pos : ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)), 0 < C i y := fun i y ↦ by
    obtain ⟨κ, hκ_pos, hlb⟩ := hh_diff_lb i
      (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le) y.2 y.2.1
    have hnonneg : 0 ≤ (y.1 - zoneLeft i) * κ :=
      mul_nonneg (sub_nonneg.mpr y.2.1) hκ_pos.le
    have hhL : 0 < h i (zoneLeft i) := by
      dsimp only [h]
      rw [hc_eq i _ (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)]
      exact mul_pos (Real.exp_pos _) (hCL_pos i)
    have hhy : 0 < h i y.1 := by linarith
    dsimp only [h] at hhy
    rw [hc_eq i y.1 y.2] at hhy
    exact pos_of_mul_pos_right hhy (Real.exp_pos _).le
  have hC_min_zone : ∀ i : Fin 4, ∃ cm > 0,
      ∀ y : Set.Icc (zoneLeft i) (zoneRight i), cm ≤ C i y := fun i ↦ by
    have : Nonempty (Set.Icc (zoneLeft i) (zoneRight i)) :=
      ⟨⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩⟩
    obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (C i).continuous.continuousOn
    exact ⟨C i y, hC_pos i y, fun z ↦ hy (Set.mem_univ z)⟩
  choose cm hcm_pos hcm using hC_min_zone
  choose qm hqm_pos hqm using hQ_min_zone
  let vals : Fin 4 × Bool → ℝ := fun ⟨i, b⟩ ↦ if b then cm i else qm i
  let m := Finset.univ.inf' Finset.univ_nonempty vals
  have hm_pos : 0 < m := by
    obtain ⟨⟨i, b⟩, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty vals
    dsimp only [m]
    rw [hi]
    cases b
    · exact hqm_pos i
    · exact hcm_pos i
  have hm_le : ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
      m ≤ C i y ∧ m ≤ Q i y := fun i y ↦
    ⟨(Finset.inf'_le vals (Finset.mem_univ (i, true))).trans (hcm i y),
     (Finset.inf'_le vals (Finset.mem_univ (i, false))).trans (hqm i y)⟩
  have hsum_q_sub : ∑ i : Fin 4, (q_ext i (zoneRight i) - q_ext i (zoneLeft i)) = 0 := by
    have hmatch : ∀ i : Fin 4, q_ext i (zoneRight i) = q_ext (i + 1) (zoneLeft (i + 1)) :=
      fun i ↦ by
        rw [hq_eq i _ (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le),
          hq_eq (i + 1) _ (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i + 1)).le)]
        have hR1 : Q i ⟨zoneRight i, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ =
            qTraceRightReal v uR i := by
          rw [qTraceRightReal_def, traceRightReal_def, TauCeti.W1p.intervalTraceL_apply]
        have hL1 : Q (i + 1)
            ⟨zoneLeft (i + 1), Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i + 1)).le⟩ =
            qTraceLeftReal v uR (i + 1) := by
          rw [qTraceLeftReal_def, traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
        rw [hR1, hL1, qTraceRightReal_eq_succ v uR i]
    have h0 : q_ext 0 (zoneRight 0) = q_ext 1 (zoneLeft 1) := hmatch 0
    have h1 : q_ext 1 (zoneRight 1) = q_ext 2 (zoneLeft 2) := hmatch 1
    have h2 : q_ext 2 (zoneRight 2) = q_ext 3 (zoneLeft 3) := hmatch 2
    have h3 : q_ext 3 (zoneRight 3) = q_ext 0 (zoneLeft 0) := hmatch 3
    rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
  have hzone_q_int : ∀ i : Fin 4, q_ext i (zoneRight i) - q_ext i (zoneLeft i) =
      -R * P * (∫ x in zoneLeft i..zoneRight i, c_ext i x) +
        (μ + R) * (∫ x in zoneLeft i..zoneRight i, q_ext i x) := fun i ↦ by
    have hfq_cont : Continuous (fun x ↦
        -R * P * C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
          (μ + R) *
            Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)) :=
      (continuous_const.mul ((C i).continuous.comp continuous_projIcc)).add
        (continuous_const.mul ((Q i).continuous.comp continuous_projIcc))
    have hq_der' : ∀ x : ℝ, HasDerivAt (q_ext i)
        (-R * P * C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
          (μ + R) *
            Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)) x :=
      hq_der i
    have h1 := (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hq_der' x) (hfq_cont.intervalIntegrable (zoneLeft i) (zoneRight i))).symm
    have h2 : (∫ x in zoneLeft i..zoneRight i,
        -R * P * C i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x) +
          (μ + R) *
            Q i (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le x)) =
        ∫ x in zoneLeft i..zoneRight i, (-R * P * c_ext i x + (μ + R) * q_ext i x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (zoneLeft_lt_zoneRight i).le] at hx
      rw [hc_eq i x hx, hq_eq i x hx, Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le hx]
    rw [h1, h2, intervalIntegral.integral_add
      (((hc_cont i).const_mul _).intervalIntegrable _ _)
      (((hq_cont i).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum_eq : (μ + R) * ∑ i : Fin 4, (∫ x in zoneLeft i..zoneRight i, q_ext i x) =
      R * P * ∑ i : Fin 4, (∫ x in zoneLeft i..zoneRight i, c_ext i x) := by
    have h0 := hsum_q_sub
    simp only [hzone_q_int, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
    linarith
  have hint_c_pos : 0 < ∑ i : Fin 4, (∫ x in zoneLeft i..zoneRight i, c_ext i x) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hge : ∫ _x in zoneLeft i..zoneRight i, m ≤
        ∫ x in zoneLeft i..zoneRight i, c_ext i x := by
      refine intervalIntegral.integral_mono_on (zoneLeft_lt_zoneRight i).le
        intervalIntegrable_const ((hc_cont i).intervalIntegrable _ _) fun x hx ↦ ?_
      rw [hc_eq i x hx]; exact (hm_le i ⟨x, hx⟩).1
    rw [intervalIntegral.integral_const, zoneRight_sub_zoneLeft i, one_smul] at hge
    exact hm_pos.trans_le hge
  have hint_q_pos : 0 < ∑ i : Fin 4, (∫ x in zoneLeft i..zoneRight i, q_ext i x) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hge : ∫ _x in zoneLeft i..zoneRight i, m ≤
        ∫ x in zoneLeft i..zoneRight i, q_ext i x := by
      refine intervalIntegral.integral_mono_on (zoneLeft_lt_zoneRight i).le
        intervalIntegrable_const ((hq_cont i).intervalIntegrable _ _) fun x hx ↦ ?_
      rw [hq_eq i x hx]; exact (hm_le i ⟨x, hx⟩).2
    rw [intervalIntegral.integral_const, zoneRight_sub_zoneLeft i, one_smul] at hge
    exact hm_pos.trans_le hge
  have hμR_pos : 0 < μ + R := by
    have hprod_pos : 0 < (μ + R) * ∑ i : Fin 4, (∫ x in zoneLeft i..zoneRight i, q_ext i x) := by
      rw [hsum_eq]; exact mul_pos hRP hint_c_pos
    exact pos_of_mul_pos_left hprod_pos hint_q_pos.le
  exact ⟨by linarith, fun i y ↦ ⟨hC_pos i y, hQ_pos i y⟩, ⟨m, hm_pos, hm_le⟩⟩

end Papers.arxiv_2605_15973
