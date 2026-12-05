module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2610_11902.AssocFunTheory
public import Papers.arxiv_2610_11902.ConvexNorm
public import Papers.arxiv_2610_11902.WeightEssential
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Associated Weight Sequences and Legendre–Fenchel Bridges for `arXiv:2610.11902` (Sec. 2.4–2.5)

Develops the weight-to-sequence bridges from Sections 2.4–2.5 of Gerhard Schindl, *The
differentiation and integration operator on weighted spaces of analytic functions in the weight
sequence setting* (`arXiv:2610.11902`): normalization transfer (`\eqref{assocsequnormrelation}`),
compact-support characterization of bounded roots (Sec. 2.5 `(d)`), diverging critical points
starting at `0` (`\eqref{solidequ65}`, Sec. 2.5 `(f)`), the Legendre–Fenchel two-sided bridge
(`\eqref{omegavequiv}`, Sec. 2.5 `(ii)`), right-derivative theory for log-convex entire weights,
and the 4-way and 6-way Gevrey-1 characterizations.

## Main declarations

* `assocWeightSeq_equiv_of_weightEquiv`, `assocWeightSeq_normalizeEntireWeight`,
  `assocWeightSeq_normalizeLogConvexEntireWeight`
* `assocWeightSeq_zero_eq_iSup_Ioi_of_continuousOn`,
  `sup_assocWeightSeq_root_bddAbove_iff_eventually_zero`, `exists_critical_points_zero_eq`
* `assocFun_assocWeightSeq_le`, `le_seqWeight_assocWeightSeq`,
  `omegaOfWeight_le_assocFun_assocWeightSeq_add_log`,
  `omegaOfWeight_le_two_mul_assocFun_add_const`, `seqWeight_assocWeightSeq_sq_le`
* `entireWeight_rightDeriv_spec`, `rightDeriv_bounds_iff_exp_bounds`,
  `assocWeightSeq_equiv_gevreyOne_noConvex_tfae`, `assocWeightSeq_equiv_gevreyOne_tfae`

## Source correspondence

* `\eqref{assocsequnormrelation}`, Sec. 2.5 `(c)`, `(d)`, `(f)` (`\eqref{solidequ65}`)
* `\eqref{omegavequiv}`, `\label{MuG1equivlemma}` (`\eqref{MuG1equivlemmaequ}`,
  `\eqref{MuG1equivlemmaequ1}`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Metric Set Topology

/-! ### Section 1: Normalization Transfer (`\eqref{assocsequnormrelation}`) -/

private lemma seqPreceq_of_forall_le_const_mul {M N : ℕ → ℝ} (hM : ∀ p, 0 < M p)
    (hN : ∀ p, 0 < N p) {C : ℝ} (hC : 1 ≤ C) (hle : ∀ p, M p ≤ C * N p) : SeqPreceq M N := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine (seqPreceq_iff M N).mpr ⟨C, hCpos, fun p hp ↦ ?_⟩
  have hdiv : M p / N p ≤ C ^ p := (div_le_iff₀ (hN p)).mpr
    ((hle p).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by omega)) (hN p).le))
  exact (Real.rpow_le_rpow (div_nonneg (hM p).le (hN p).le) hdiv (by positivity)).trans_eq
    (rpow_inv_nat_pow hCpos.le hp)

/-- Equivalent entire weights have uniformly comparable associated weight sequences and satisfy
`SeqEquiv (assocWeightSeq v₁) (assocWeightSeq v₂)` (`\eqref{assocsequnormrelation}`). -/
theorem assocWeightSeq_equiv_of_weightEquiv {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) (h : WeightEquiv v₁ v₂) :
    (∃ C ≥ (1 : ℝ), ∀ p : ℕ,
        C⁻¹ * assocWeightSeq v₁ p ≤ assocWeightSeq v₂ p ∧
          assocWeightSeq v₂ p ≤ C * assocWeightSeq v₁ p) ∧
      SeqEquiv (assocWeightSeq v₁) (assocWeightSeq v₂) := by
  obtain ⟨C, hC, hbd⟩ :=
    (weightEquiv_iff_two_sided (fun _ ht ↦ hv₁.nonneg ht) (fun _ ht ↦ hv₂.nonneg ht)).mp h
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have h12 : ∀ p, assocWeightSeq v₁ p ≤ C * assocWeightSeq v₂ p := fun p ↦
    assocWeightSeq_mono_of_weightPreceq hv₂ hCpos.le
      (fun t ht ↦ (inv_mul_le_iff₀ hCpos).mp (hbd t ht).1) p
  have h21 : ∀ p, assocWeightSeq v₂ p ≤ C * assocWeightSeq v₁ p := fun p ↦
    assocWeightSeq_mono_of_weightPreceq hv₁ hCpos.le (fun t ht ↦ (hbd t ht).2) p
  exact ⟨⟨C, hC, fun p ↦ ⟨(inv_mul_le_iff₀ hCpos).mpr (h12 p), h21 p⟩⟩, (seqEquiv_iff _ _).mpr
    ⟨seqPreceq_of_forall_le_const_mul (assocWeightSeq_pos hv₁) (assocWeightSeq_pos hv₂) hC h12,
     seqPreceq_of_forall_le_const_mul (assocWeightSeq_pos hv₂) (assocWeightSeq_pos hv₁) hC h21⟩⟩

/-- Normalization transfer `\eqref{assocsequnormrelation}` for `normalizeEntireWeight`. -/
theorem assocWeightSeq_normalizeEntireWeight {v : ℝ → ℝ} (hv : IsEntireWeight v) :
    (∃ C ≥ (1 : ℝ), ∀ p : ℕ,
        C⁻¹ * assocWeightSeq v p ≤ assocWeightSeq (normalizeEntireWeight v hv) p ∧
          assocWeightSeq (normalizeEntireWeight v hv) p ≤ C * assocWeightSeq v p) ∧
      SeqEquiv (assocWeightSeq v) (assocWeightSeq (normalizeEntireWeight v hv)) :=
  assocWeightSeq_equiv_of_weightEquiv hv (normalizeEntireWeight_spec v hv).1.isEntireWeight
    (weightEquiv_normalizeEntireWeight v hv)

/-- Normalization transfer `\eqref{assocsequnormrelation}` for `normalizeLogConvexEntireWeight`. -/
theorem assocWeightSeq_normalizeLogConvexEntireWeight {v : ℝ → ℝ}
    (hv : IsLogConvexEntireWeight v) :
    (∃ C ≥ (1 : ℝ), ∀ p : ℕ,
        C⁻¹ * assocWeightSeq v p ≤ assocWeightSeq (normalizeLogConvexEntireWeight v hv) p ∧
          assocWeightSeq (normalizeLogConvexEntireWeight v hv) p ≤ C * assocWeightSeq v p) ∧
      SeqEquiv (assocWeightSeq v) (assocWeightSeq (normalizeLogConvexEntireWeight v hv)) :=
  assocWeightSeq_equiv_of_weightEquiv hv.isEntireWeight
    (normalizeLogConvexEntireWeight_spec v hv).2.1.isEntireWeight
    (normalizeLogConvexEntireWeight_spec v hv).2.2.2

/-! ### Section 2: General Associated Sequences and Critical Points (Sec. 2.5 `(c)–(f)`) -/

/-- Sec. 2.5 `(c)`: for continuous non-increasing `u` on `[0, ∞)`,
`M^u_0 = sup_{t > 0} u t = u 0`. -/
theorem assocWeightSeq_zero_eq_iSup_Ioi_of_continuousOn {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Ici 0)) (hanti : AntitoneOn u (Set.Ici 0)) :
    assocWeightSeq u 0 = (⨆ t : Set.Ioi (0 : ℝ), u t) ∧
      (⨆ t : Set.Ioi (0 : ℝ), u t) = u 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
  have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) ↦ u t) :=
    ⟨u 0, by rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hanti h0 ht.le ht.le⟩
  have hIoi : (⨆ t : Set.Ioi (0 : ℝ), u t) = u 0 := le_antisymm
    (ciSup_le fun ⟨t, ht⟩ ↦ hanti h0 ht.le ht.le)
    (le_of_tendsto ((hcont 0 h0).mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi 0) ↦ hx.le))
      (by filter_upwards [self_mem_nhdsWithin] with s hs using le_ciSup hbdd ⟨s, hs⟩))
  have hIci : assocWeightSeq u 0 = u 0 := le_antisymm
    (assocWeightSeq_le u 0 fun t ht ↦ by simpa using hanti h0 ht ht)
    (by rw [assocWeightSeq_def]
        exact le_trans (by simp)
          (le_ciSup ⟨u 0, by rintro _ ⟨⟨t, ht⟩, rfl⟩; simpa using hanti h0 ht ht⟩ ⟨0, h0⟩))
  exact ⟨hIci.trans hIoi.symm, hIoi⟩

/-- Sec. 2.5 `(d)`: for nonnegative non-increasing `u` with `u 0 > 0` and bounded `t ^ p * u t`,
the root sequence `(M^u_p / M^u_0)^{1/p}` is bounded above iff `u` vanishes for large `t`. -/
theorem sup_assocWeightSeq_root_bddAbove_iff_eventually_zero {u : ℝ → ℝ}
    (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ u t) (hanti : AntitoneOn u (Set.Ici 0)) (hu0 : 0 < u 0)
    (hbdd : ∀ p : ℕ, BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ p * u t)) :
    (∃ R ≥ (0 : ℝ), ∀ t > R, u t = 0) ↔
      BddAbove (Set.range fun p : Set.Ioi (0 : ℕ) ↦
        (assocWeightSeq u p.1 / assocWeightSeq u 0) ^ ((p.1 : ℝ)⁻¹)) := by
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
  have hM0 : assocWeightSeq u 0 = u 0 := le_antisymm
    (assocWeightSeq_le u 0 fun t ht ↦ by simpa using hanti h0 ht ht)
    (by rw [assocWeightSeq_def]; simpa using le_ciSup (hbdd 0) ⟨0, h0⟩)
  have hM_nn : ∀ p ≥ 1, 0 ≤ assocWeightSeq u p := fun p hp ↦ by
    rw [assocWeightSeq_def]; simpa [zero_pow (by omega : p ≠ 0)] using le_ciSup (hbdd p) ⟨0, h0⟩
  constructor
  · rintro ⟨R, hR, hzero⟩; refine ⟨R, ?_⟩; rintro _ ⟨⟨p, hp : 0 < p⟩, rfl⟩
    have hMp : assocWeightSeq u p ≤ R ^ p * u 0 := assocWeightSeq_le u p fun t ht ↦ by
      rcases le_or_gt t R with htr | htr
      · exact mul_le_mul (pow_le_pow_left₀ ht htr p) (hanti h0 ht ht) (hnn t ht) (pow_nonneg hR p)
      · rw [hzero t htr, mul_zero]; exact mul_nonneg (pow_nonneg hR p) hu0.le
    have hdiv : assocWeightSeq u p / assocWeightSeq u 0 ≤ R ^ p :=
      (div_le_iff₀ (hM0 ▸ hu0)).mpr (hM0 ▸ hMp)
    exact (Real.rpow_le_rpow (div_nonneg (hM_nn p hp) (hM0 ▸ hu0.le)) hdiv
      (by positivity)).trans_eq (rpow_inv_nat_pow hR hp)
  · rintro ⟨B, hB⟩; refine ⟨max B 0, le_max_right B 0, fun t ht ↦ ?_⟩
    set R := max B 0; have hR : 0 ≤ R := le_max_right B 0; have ht_pos : 0 < t := hR.trans_lt ht
    have hpow : ∀ p ≥ 1, u t ≤ (R / t) ^ p * u 0 := fun p hp ↦ by
      have hMp : assocWeightSeq u p ≤ R ^ p * u 0 := by
        have hp_le := pow_le_pow_left₀
          (Real.rpow_nonneg (div_nonneg (hM_nn p hp) (hM0 ▸ hu0.le)) _)
          ((hB ⟨⟨p, hp⟩, rfl⟩).trans (le_max_left B 0)) p
        rwa [rpow_nat_inv_pow (div_nonneg (hM_nn p hp) (hM0 ▸ hu0.le)) hp,
          hM0, div_le_iff₀ hu0] at hp_le
      have htp_le : t ^ p * u t ≤ assocWeightSeq u p := by
        rw [assocWeightSeq_def]; exact le_ciSup (hbdd p) ⟨t, ht_pos.le⟩
      have htp : t ^ p * u t ≤ R ^ p * u 0 := htp_le.trans hMp
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht_pos p)]; linarith
    refine le_antisymm (ge_of_tendsto ?_ (eventually_atTop.mpr ⟨1, hpow⟩)) (hnn t ht_pos.le)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR ht_pos.le)
      ((div_lt_one ht_pos).mpr ht)).mul_const (u 0)

/-- Sec. 2.5 `(f)` (`\eqref{solidequ65}`): every entire weight admits a sequence of maximizers
with `t 0 = 0`, critical-point interleaving, and `t p → +∞`. -/
theorem exists_critical_points_zero_eq {v : ℝ → ℝ} (hv : IsEntireWeight v) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧
      (∀ p : ℕ, 0 ≤ t p ∧ assocWeightSeq v p = (t p) ^ p * v (t p)) ∧
      (∀ p : ℕ, t p ≤ quotSeq (assocWeightSeq v) (p + 1) ∧
        quotSeq (assocWeightSeq v) (p + 1) ≤ t (p + 1)) ∧
      Tendsto t atTop atTop := by
  let t : ℕ → ℝ := fun p ↦ match p with
    | 0 => 0
    | n + 1 => Classical.choose (exists_assocWeightSeq_eq hv (n + 1))
  have ht_spec : ∀ p : ℕ, 0 ≤ t p ∧ assocWeightSeq v p = (t p) ^ p * v (t p) := fun p ↦ by
    cases p with
    | zero => exact ⟨le_rfl, by simp [t, assocWeightSeq_zero hv]⟩
    | succ n => exact Classical.choose_spec (exists_assocWeightSeq_eq hv (n + 1))
  let M : ℕ → ℝ := fun p ↦ assocWeightSeq v p / v 0
  have hv0 : 0 < v 0 := hv.pos le_rfl
  have hM_lc : IsLogConvexSeq M := (isLogConvexSeq_iff M).mpr
    ⟨fun p ↦ div_pos (assocWeightSeq_pos hv p) hv0, fun p hp ↦ by
      simp only [M, div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right (assocWeightSeq_sq_le hv hp) (sq_nonneg (v 0))⟩
  have hM_root : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
    have hinv : Tendsto (fun p : ℕ ↦ (v 0)⁻¹ ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (inv_pos.mpr hv0).ne').tendsto.comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine ((assocWeightSeq_tendsto_root hv).atTop_mul_pos zero_lt_one hinv).congr fun p ↦ ?_
    simp only [M, div_eq_mul_inv]
    exact (Real.mul_rpow (assocWeightSeq_pos hv p).le (inv_pos.mpr hv0).le).symm
  have hq_top : Tendsto (quotSeq (assocWeightSeq v)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩) hM_root
    have hle := hM_lc.root_le_quotSeq (by simp [M, assocWeightSeq_zero hv, hv0.ne']) hp
    cases p with | zero => omega | succ n =>
      simpa only [quotSeq_succ, M, div_div_div_cancel_right₀ hv0.ne'] using hle
  refine ⟨t, rfl, ht_spec, fun p ↦ critical_point_interleaving_quotSeq hv ht_spec p,
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun p hp ↦ by
      cases p with | zero => omega | succ n =>
        exact (critical_point_interleaving_quotSeq hv ht_spec n).2⟩) hq_top⟩

/-! ### Section 3: Legendre–Fenchel Two-Sided Bridge (`\eqref{omegavequiv}`, Sec. 2.5 `(ii)`) -/

private lemma convexOn_supporting_line {f : ℝ → ℝ} (hfc : ConvexOn ℝ Set.univ f) (x z : ℝ) :
    f x + derivWithin f (Set.Ioi x) x * (z - x) ≤ f z := by
  rcases lt_trichotomy z x with hzx | rfl | hxz
  · have hslope : slope f z x ≤ derivWithin f (Set.Ioi x) x :=
      (hfc.slope_le_leftDeriv_of_mem_interior (mem_univ z) (by simp) hzx).trans
        (hfc.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hzx)] at hslope; linarith
  · simp
  · have hslope : derivWithin f (Set.Ioi x) x ≤ slope f x z :=
      hfc.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ z) hxz
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxz)] at hslope; linarith

/-- Lower bound $\omega_{M^v}(t) \le \omega^v(t)$ for any entire weight with $v(0)=1$. -/
theorem assocFun_assocWeightSeq_le {v : ℝ → ℝ} (hv : IsEntireWeight v) (hv0 : v 0 = 1)
    {t : ℝ} (ht : 0 ≤ t) : assocFun (assocWeightSeq v) t ≤ omegaOfWeight v t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [omegaOfWeight_apply, hv0]
  · rw [assocFun_of_pos _ htpos]; refine ciSup_le fun p ↦ ?_
    rw [assocWeightSeq_zero hv, hv0, one_mul, omegaOfWeight_apply, ← Real.log_inv (v t)]
    refine Real.log_le_log (div_pos (pow_pos htpos p) (assocWeightSeq_pos hv p)) ?_
    rw [← one_div, div_le_div_iff₀ (assocWeightSeq_pos hv p) (hv.pos ht), one_mul]
    exact le_assocWeightSeq hv p ht

/-- Upper bound $v(t) \le v_{M^v}(t)$ for any entire weight with $v(0)=1$ (Sec. 2.5 `(ii)`). -/
theorem le_seqWeight_assocWeightSeq {v : ℝ → ℝ} (hv : IsEntireWeight v) (hv0 : v 0 = 1)
    {t : ℝ} (ht : 0 ≤ t) : v t ≤ seqWeight (assocWeightSeq v) t := by
  rw [seqWeight_apply, ← Real.exp_log (hv.pos ht)]
  have hle := assocFun_assocWeightSeq_le hv hv0 ht; rw [omegaOfWeight_apply] at hle
  exact Real.exp_le_exp.mpr (by linarith)

/-- Legendre–Fenchel upper bound $\omega^v(t) \le \omega_{M^v}(t) + \log t$ for `t ≥ 1`. -/
theorem omegaOfWeight_le_assocFun_assocWeightSeq_add_log {v : ℝ → ℝ}
    (hvNorm : IsNormalizedEntireWeight v) (hvLC : IsLogConvexEntireWeight v)
    {t : ℝ} (ht : 1 ≤ t) :
    omegaOfWeight v t ≤ assocFun (assocWeightSeq v) t + Real.log t := by
  have hv0 : v 0 = 1 := hvNorm.eq_one ⟨le_rfl, zero_le_one⟩
  have hW := (isLogConvexWeightSeq_assocWeightSeq hvNorm.isEntireWeight hv0).isWeightSeq
  rcases eq_or_lt_of_le ht with rfl | ht1
  · simp [omegaOfWeight_apply, hvNorm.eq_one ⟨zero_le_one, le_rfl⟩, hW.assocFun_nonneg 1]
  · set φ := phiOfWeight v; set x := Real.log t; set s := derivWithin φ (Set.Ioi x) x
    have hx_pos : 0 < x := Real.log_pos ht1
    have hphi0 : φ 0 = 0 := by simp [φ, phiOfWeight_apply, hvNorm.eq_one ⟨zero_le_one, le_rfl⟩]
    have hphi_nn : 0 ≤ φ x := hphi0 ▸ monotone_phiOfWeight hvNorm.isEntireWeight hx_pos.le
    have hsup0 := convexOn_supporting_line hvLC.convexOn_phi x 0
    have hs_nn : 0 ≤ s := by nlinarith
    set p : ℕ := Nat.floor s
    have hp_le : (p : ℝ) ≤ s := Nat.floor_le hs_nn
    have hs_lt : s < (p : ℝ) + 1 := Nat.lt_floor_add_one s
    have hexp_nn : 0 ≤ (p : ℝ) * x - φ x + x := by nlinarith
    have hMp_le : assocWeightSeq v p ≤ Real.exp ((p : ℝ) * x - φ x + x) := by
      refine assocWeightSeq_le v p fun r hr ↦ ?_
      rcases le_or_gt r 1 with hr1 | hr1
      · rw [hvNorm.eq_one ⟨hr, hr1⟩, mul_one]
        exact (pow_le_one₀ hr hr1).trans (Real.one_le_exp hexp_nn)
      · set z := Real.log r; have hz_pos : 0 < z := Real.log_pos hr1
        have hsupz := convexOn_supporting_line hvLC.convexOn_phi x z
        have hrem : ((p : ℝ) - s) * (z - x) ≤ x := by
          rcases le_or_gt x z with hxz | hzx
          · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hx_pos.le
          · have : (s - (p : ℝ)) * (x - z) ≤ 1 * x :=
              mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
            linarith
        have hpow_eq : r ^ p * v r = Real.exp ((p : ℝ) * z - φ z) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul]
          simp [φ, phiOfWeight_apply, z, Real.exp_log (zero_lt_one.trans hr1),
            Real.exp_log (hvNorm.isEntireWeight.pos hr)]
        rw [hpow_eq, Real.exp_le_exp]; linarith
    have hlogMp := (Real.log_le_log (assocWeightSeq_pos hvNorm.isEntireWeight p) hMp_le).trans_eq
      (Real.log_exp _)
    have hle_a := hW.le_assocFun (zero_lt_one.trans ht1) p
    rw [assocWeightSeq_zero hvNorm.isEntireWeight, hv0, one_mul,
      Real.log_div (pow_pos (zero_lt_one.trans ht1) p).ne'
        (assocWeightSeq_pos hvNorm.isEntireWeight p).ne', Real.log_pow] at hle_a
    have homega_eq : omegaOfWeight v t = φ x := by
      simp [φ, phiOfWeight_apply, x, Real.exp_log (zero_lt_one.trans ht1)]
    linarith

/-- Global linear bound $\omega^v(t) \le 2\omega_{M^v}(t) + \log M^v_1$ for all $t \ge 0$. -/
theorem omegaOfWeight_le_two_mul_assocFun_add_const {v : ℝ → ℝ}
    (hvNorm : IsNormalizedEntireWeight v) (hvLC : IsLogConvexEntireWeight v)
    {t : ℝ} (ht : 0 ≤ t) :
    omegaOfWeight v t ≤ 2 * assocFun (assocWeightSeq v) t + Real.log (assocWeightSeq v 1) := by
  have hLC := isLCWeightSeq_assocWeightSeq hvNorm; have hM1_nn := Real.log_nonneg hLC.one_le_one
  rcases lt_or_ge t 1 with ht1 | ht1
  · simp [omegaOfWeight_apply, hvNorm.eq_one ⟨ht, ht1.le⟩]
    linarith [hLC.isWeightSeq.assocFun_nonneg t]
  · have hpos : 0 < t := zero_lt_one.trans_le ht1
    have h1 := hLC.isWeightSeq.le_assocFun hpos 1
    rw [hLC.isLogConvexWeightSeq.zero_eq, one_mul, pow_one,
      Real.log_div hpos.ne' (hLC.isWeightSeq.ne_zero 1)] at h1
    linarith [omegaOfWeight_le_assocFun_assocWeightSeq_add_log hvNorm hvLC ht1]

/-- `\eqref{omegavequiv}` (Sec. 2.5 `(ii)`): $\exists A \ge 1,\ \forall t \ge 0,\
A^{-1} (v_{M^v}(t))^2 \le v(t) \le v_{M^v}(t)$ for normalized log-convex entire weights. -/
theorem seqWeight_assocWeightSeq_sq_le {v : ℝ → ℝ} (hvNorm : IsNormalizedEntireWeight v)
    (hvLC : IsLogConvexEntireWeight v) :
    ∃ A ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      A⁻¹ * (seqWeight (assocWeightSeq v) t) ^ 2 ≤ v t ∧ v t ≤ seqWeight (assocWeightSeq v) t := by
  have hLC := isLCWeightSeq_assocWeightSeq hvNorm; have hA1 := hLC.one_le_one
  refine ⟨assocWeightSeq v 1, hA1, fun t ht ↦ ⟨?_,
    le_seqWeight_assocWeightSeq hvNorm.isEntireWeight (hvNorm.eq_one ⟨le_rfl, zero_le_one⟩) ht⟩⟩
  have hlog := omegaOfWeight_le_two_mul_assocFun_add_const hvNorm hvLC ht
  rw [omegaOfWeight_apply] at hlog
  have hexp := Real.exp_le_exp.mpr (by linarith :
    -Real.log (assocWeightSeq v 1) + -(2 * assocFun (assocWeightSeq v) t) ≤ Real.log (v t))
  rw [Real.exp_add, Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hA1),
    Real.exp_log (hvNorm.isEntireWeight.pos ht),
    show -(2 * assocFun (assocWeightSeq v) t) = ((2 : ℕ) : ℝ) * (-assocFun (assocWeightSeq v) t)
      by norm_num, Real.exp_nat_mul] at hexp
  simpa [seqWeight_apply] using hexp

/-! ### Section 4: Right-Derivative Theory and `\label{MuG1equivlemma}` -/

private lemma hasDerivWithinAt_omegaOfWeight {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    {r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt (omegaOfWeight v)
      (derivWithin (phiOfWeight v) (Set.Ioi (Real.log r)) (Real.log r) / r) (Set.Ioi r) r := by
  have hphi := hv.convexOn_phi.hasDerivWithinAt_rightDeriv_of_mem_interior (x := Real.log r)
    (by simp)
  have hcomp : HasDerivWithinAt (fun t : ℝ ↦ phiOfWeight v (Real.log t))
      (derivWithin (phiOfWeight v) (Set.Ioi (Real.log r)) (Real.log r) / r) (Set.Ioi r) r := by
    rw [div_eq_mul_inv]
    exact hphi.comp r (Real.hasDerivAt_log hr.ne').hasDerivWithinAt
      fun _ (ht : r < _) ↦ Real.log_lt_log hr ht
  refine hcomp.congr (fun t (ht : r < t) ↦ ?_) ?_
  · simp [phiOfWeight_apply, omegaOfWeight_apply, Real.exp_log (hr.trans ht)]
  · simp [phiOfWeight_apply, omegaOfWeight_apply, Real.exp_log hr]

/-- Right-derivative specification for a log-convex entire weight `v`: at every `r > 0`, the right
slope `s = (φ_v)'_+(log r) ≥ 0` satisfies `ρ^s v(ρ) ≤ r^s v(r)` for all `ρ > 0`, `(v⁻¹)'_+(r) =
(s / r) (v r)⁻¹`, and `v(r) (v⁻¹)'_+(r) = s / r`. -/
theorem entireWeight_rightDeriv_spec {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v) {r : ℝ}
    (hr : 0 < r) :
    0 ≤ derivWithin (phiOfWeight v) (Set.Ioi (Real.log r)) (Real.log r) ∧
      (∀ ρ > (0 : ℝ),
        ρ ^ derivWithin (phiOfWeight v) (Set.Ioi (Real.log r)) (Real.log r) * v ρ ≤
          r ^ derivWithin (phiOfWeight v) (Set.Ioi (Real.log r)) (Real.log r) * v r) ∧
      HasDerivWithinAt (fun t ↦ (v t)⁻¹)
        (derivWithin (phiOfWeight v) (Set.Ioi (Real.log r)) (Real.log r) / r * (v r)⁻¹)
        (Set.Ioi r) r ∧
      v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r =
        derivWithin (phiOfWeight v) (Set.Ioi (Real.log r)) (Real.log r) / r := by
  set φ := phiOfWeight v; set x := Real.log r; set s := derivWithin φ (Set.Ioi x) x
  have hs_nn : 0 ≤ s := by
    have h1 := convexOn_supporting_line hv.convexOn_phi x (x - 1)
    linarith [monotone_phiOfWeight hv.isEntireWeight (by linarith : x - 1 ≤ x)]
  have hmax : ∀ ρ > (0 : ℝ), ρ ^ s * v ρ ≤ r ^ s * v r := fun ρ hρ ↦ by
    have hsup := convexOn_supporting_line hv.convexOn_phi x (Real.log ρ)
    have hpow : ∀ {u : ℝ}, 0 < u →
        u ^ s * v u = Real.exp (s * Real.log u - φ (Real.log u)) := fun {u} hu ↦ by
      rw [Real.rpow_def_of_pos hu, sub_eq_add_neg, Real.exp_add]
      simp [φ, phiOfWeight_apply, Real.exp_log hu, Real.exp_log (hv.isEntireWeight.pos hu.le),
        mul_comm s]
    rw [hpow hρ, hpow hr, Real.exp_le_exp]; linarith
  have hderiv_inv : HasDerivWithinAt (fun t ↦ (v t)⁻¹) (s / r * (v r)⁻¹) (Set.Ioi r) r := by
    have hexp := (hasDerivWithinAt_omegaOfWeight hv hr).exp
    have hval : (v r)⁻¹ = Real.exp (omegaOfWeight v r) := by
      simp [omegaOfWeight_apply, Real.exp_neg, Real.exp_log (hv.isEntireWeight.pos hr.le)]
    rw [← hval, mul_comm] at hexp
    refine hexp.congr (fun t ht ↦ ?_) hval
    simp [omegaOfWeight_apply, Real.exp_neg, Real.exp_log (hv.isEntireWeight.pos (hr.trans ht).le)]
  exact ⟨hs_nn, hmax, hderiv_inv, by
    rw [hderiv_inv.derivWithin (uniqueDiffWithinAt_Ioi r), mul_left_comm,
      mul_inv_cancel₀ (hv.isEntireWeight.ne_zero hr.le), mul_one]⟩

private lemma rightDeriv_bounds_to_exp_bounds {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    (h : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ R > (0 : ℝ), ∀ r ≥ R,
      c ≤ v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r ∧
        v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r ≤ C) :
    ∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      C₁⁻¹ * Real.exp (-C * t) ≤ v t ∧ v t ≤ C₁ * Real.exp (-t / C) := by
  obtain ⟨c, C₀, hc, hcC₀, R, hR, hbd⟩ := h; set ω := omegaOfWeight v
  have hω_cont : ContinuousOn ω (Set.Ici R) := fun x hx ↦
    ((Real.continuousAt_log (hv.isEntireWeight.ne_zero (hR.le.trans hx))).comp_continuousWithinAt
      (hv.isEntireWeight.continuousOn.mono (Set.Ici_subset_Ici.mpr hR.le) x hx)).neg
  have hω_deriv : ∀ t ≥ R,
      HasDerivWithinAt ω (v t * derivWithin (fun y ↦ (v y)⁻¹) (Set.Ioi t) t) (Set.Ici t) t :=
    fun t ht ↦ by
      have htpos := hR.trans_le ht
      rw [(entireWeight_rightDeriv_spec hv htpos).2.2.2]
      exact hasDerivWithinAt_Ioi_iff_Ici.mp (hasDerivWithinAt_omegaOfWeight hv htpos)
  have hω_bounds : ∀ t ≥ R, ω R + c * (t - R) ≤ ω t ∧ ω t ≤ ω R + C₀ * (t - R) := fun t ht ↦ by
    have hsub : Set.Icc R t ⊆ Set.Ici R := fun _ hx ↦ hx.1
    have hl : ∀ m x : ℝ, HasDerivWithinAt (fun y ↦ ω R + m * (y - R)) m (Set.Ici x) x :=
      fun m x ↦ by simpa using
        ((((hasDerivAt_id x).sub_const R).const_mul m).const_add (ω R)).hasDerivWithinAt
    have hlC : ∀ m : ℝ, ContinuousOn (fun y ↦ ω R + m * (y - R)) (Set.Icc R t) := fun m ↦
      (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn
    exact ⟨image_le_of_deriv_right_le_deriv_boundary (hlC c) (fun x _ ↦ hl c x) (by simp)
        (hω_cont.mono hsub) (fun x hx ↦ hω_deriv x hx.1) (fun x hx ↦ (hbd x hx.1).1)
        (right_mem_Icc.mpr ht),
      image_le_of_deriv_right_le_deriv_boundary (hω_cont.mono hsub) (fun x hx ↦ hω_deriv x hx.1)
        (by simp) (hlC C₀) (fun x _ ↦ hl C₀ x) (fun x hx ↦ (hbd x hx.1).2)
        (right_mem_Icc.mpr ht)⟩
  set C : ℝ := max (max C₀ c⁻¹) 1
  have hC : 1 ≤ C := le_max_right _ _; have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hC₀_le : C₀ ≤ C := (le_max_left C₀ c⁻¹).trans (le_max_left _ 1)
  have hcinv : C⁻¹ ≤ c := (inv_le_comm₀ hc hCpos).mp ((le_max_right C₀ c⁻¹).trans (le_max_left _ 1))
  set C₁ : ℝ := max (max (Real.exp (ω R)) (Real.exp (c * R - ω R)))
    (max (max (v R)⁻¹ (v 0 * Real.exp (R / C))) 1)
  have hC₁ : 1 ≤ C₁ := (le_max_right _ 1).trans (le_max_right _ _)
  have hC₁pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  refine ⟨C, hC, C₁, hC₁, fun t ht ↦ ?_⟩
  rcases le_or_gt R t with htR | htR
  · obtain ⟨hlo, hup⟩ := hω_bounds t htR
    have hexp_inv : C₁⁻¹ ≤ Real.exp (-ω R) := Real.exp_neg (ω R) ▸
      (inv_le_inv₀ hC₁pos (Real.exp_pos _)).mpr ((le_max_left _ _).trans (le_max_left _ _))
    have hc_t : -c * t ≤ -t / C := by
      rw [neg_div, show -c * t = -(c * t) by ring, neg_le_neg_iff]
      exact (div_eq_inv_mul t C).trans_le (mul_le_mul_of_nonneg_right hcinv ht)
    refine ⟨?_, ?_⟩
    · calc C₁⁻¹ * Real.exp (-C * t) ≤ Real.exp (-ω R) * Real.exp (-C₀ * t) :=
            mul_le_mul hexp_inv (Real.exp_le_exp.mpr (by nlinarith))
              (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-(ω R + C₀ * t)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-ω t) := Real.exp_le_exp.mpr (by
            nlinarith [mul_nonneg (hc.le.trans hcC₀) hR.le])
        _ = v t := by simp [ω, omegaOfWeight_apply, Real.exp_log (hv.isEntireWeight.pos ht)]
    · calc v t = Real.exp (-ω t) := by
            simp [ω, omegaOfWeight_apply, Real.exp_log (hv.isEntireWeight.pos ht)]
        _ ≤ Real.exp (c * R - ω R) * Real.exp (-c * t) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ C₁ * Real.exp (-t / C) := mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
            (Real.exp_le_exp.mpr hc_t) (Real.exp_pos _).le hC₁pos.le
  · refine ⟨?_, ?_⟩
    · have hvR : C₁⁻¹ ≤ v R := (inv_le_comm₀ (hv.isEntireWeight.pos hR.le) hC₁pos).mp
        ((le_max_left _ _).trans ((le_max_left _ 1).trans (le_max_right _ _)))
      exact (mul_le_mul hvR (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_pos _).le
        (hv.isEntireWeight.nonneg hR.le)).trans
        (by rw [mul_one]; exact hv.isEntireWeight.antitoneOn ht hR.le htR.le)
    · have hC₁v0 : v 0 * Real.exp (R / C) ≤ C₁ :=
        (le_max_right _ _).trans ((le_max_left _ 1).trans (le_max_right _ _))
      calc v t ≤ v 0 := hv.isEntireWeight.le_zero ht
        _ = (v 0 * Real.exp (R / C)) * Real.exp (-R / C) := by
            rw [mul_assoc, neg_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ C₁ * Real.exp (-t / C) := mul_le_mul hC₁v0
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hCpos.le))
            (Real.exp_pos _).le hC₁pos.le

private lemma exp_bounds_to_rightDeriv_bounds {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    (h : ∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      C₁⁻¹ * Real.exp (-C * t) ≤ v t ∧ v t ≤ C₁ * Real.exp (-t / C)) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ R > (0 : ℝ), ∀ r ≥ R,
      c ≤ v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r ∧
        v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r ≤ C := by
  obtain ⟨C, hC, C₁, hC₁, hexp⟩ := h
  have hCpos : 0 < C := zero_lt_one.trans_le hC; have hC₁pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hφ_bd : ∀ t > (0 : ℝ), t / C - Real.log C₁ ≤ phiOfWeight v (Real.log t) ∧
      phiOfWeight v (Real.log t) ≤ C * t + Real.log C₁ := fun t ht ↦ by
    have ⟨h1, h2⟩ := hexp t ht.le; rw [phiOfWeight_apply, Real.exp_log ht]
    have hl1 := Real.log_le_log (mul_pos (inv_pos.mpr hC₁pos) (Real.exp_pos _)) h1
    have hl2 := Real.log_le_log (hv.isEntireWeight.pos ht.le) h2
    rw [Real.log_mul (inv_pos.mpr hC₁pos).ne' (Real.exp_ne_zero _),
      Real.log_inv, Real.log_exp] at hl1
    rw [Real.log_mul hC₁pos.ne' (Real.exp_ne_zero _), Real.log_exp, neg_div] at hl2
    exact ⟨by linarith, by linarith⟩
  set K : ℝ := 2 * C ^ 2; have hK_gt : 1 < K := by nlinarith
  have hlogK_pos := Real.log_pos hK_gt; have hlog2_pos := Real.log_pos one_lt_two
  set c : ℝ := (4 * C * Real.log K)⁻¹
  refine ⟨c, max ((2 * C + 1) / Real.log 2) c, inv_pos.mpr (by positivity), le_max_right _ _,
    max 1 (8 * C * Real.log C₁ + 1), by positivity, fun r hr ↦ ?_⟩
  have hrpos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hrlog : 8 * C * Real.log C₁ ≤ r := by linarith [(le_max_right 1 _).trans hr]
  set s := derivWithin (phiOfWeight v) (Set.Ioi (Real.log r)) (Real.log r)
  have hsup_up : phiOfWeight v (Real.log r) + s * Real.log 2 ≤
      phiOfWeight v (Real.log (2 * r)) := by
    have h1 := convexOn_supporting_line hv.convexOn_phi (Real.log r) (Real.log (2 * r))
    rwa [show Real.log (2 * r) - Real.log r = Real.log 2 by
      rw [Real.log_mul two_ne_zero hrpos.ne']; ring] at h1
  have hs_up : s * Real.log 2 ≤ (2 * C + 1) * r := by
    have h2r := (hφ_bd (2 * r) (by positivity)).2; have hr_lo := (hφ_bd r hrpos).1
    have hrC : 0 ≤ r / C := div_nonneg hrpos.le hCpos.le
    have hC₁_le : 2 * Real.log C₁ ≤ r := by have h0 := Real.log_nonneg hC₁; nlinarith
    linarith
  have hsup_lo : phiOfWeight v (Real.log r) - s * Real.log K ≤
      phiOfWeight v (Real.log (r / K)) := by
    have h1 := convexOn_supporting_line hv.convexOn_phi (Real.log r) (Real.log (r / K))
    rw [show Real.log (r / K) - Real.log r = -Real.log K by
      rw [Real.log_div hrpos.ne' (zero_lt_one.trans hK_gt).ne']; ring] at h1
    linarith
  have hs_lo : r / (4 * C) ≤ s * Real.log K := by
    have hrK_up := (hφ_bd (r / K) (div_pos hrpos (zero_lt_one.trans hK_gt))).2
    have hr_lo := (hφ_bd r hrpos).1
    have hCK : C * (r / K) = r / (2 * C) := by dsimp [K]; field_simp [hCpos.ne']
    have hdiv : r / C - r / (2 * C) = r / (4 * C) + r / (4 * C) := by
      field_simp [hCpos.ne']; norm_num
    have h2log : 2 * Real.log C₁ ≤ r / (4 * C) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  rw [(entireWeight_rightDeriv_spec hv hrpos).2.2.2]
  refine ⟨?_, ((div_le_iff₀ hrpos).mpr ?_).trans (le_max_left _ _)⟩
  · rw [le_div_iff₀ hrpos, show c * r = r / (4 * C) / Real.log K by
      simp [c, div_eq_mul_inv]; ring, div_le_iff₀ hlogK_pos]
    exact hs_lo
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; exact hs_up

/-- Right-derivative bounds `0 < liminf v (v⁻¹)'_+ ≤ limsup v (v⁻¹)'_+ < ∞` are equivalent to
exponential two-sided bounds for any log-convex entire weight `v`. -/
theorem rightDeriv_bounds_iff_exp_bounds {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v) :
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ R > (0 : ℝ), ∀ r ≥ R,
        c ≤ v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r ∧
          v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r ≤ C) ↔
      (∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        C₁⁻¹ * Real.exp (-C * t) ≤ v t ∧ v t ≤ C₁ * Real.exp (-t / C)) :=
  ⟨rightDeriv_bounds_to_exp_bounds hv, exp_bounds_to_rightDeriv_bounds hv⟩

/-- `\label{MuG1equivlemma}` without convexity: 4-way Gevrey-1 characterization for
`assocWeightSeq u` and critical-point representatives `t` of an entire weight `u` with `u 0 = 1`. -/
theorem assocWeightSeq_equiv_gevreyOne_noConvex_tfae {u : ℝ → ℝ} (hu : IsEntireWeight u)
    (hu0 : u 0 = 1) {t : ℕ → ℝ}
    (ht : ∀ p : ℕ, 0 ≤ t p ∧ assocWeightSeq u p = (t p) ^ p * u (t p)) :
    [ SeqEquiv (assocWeightSeq u) (gevreySeq 1),
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1,
        c ≤ quotSeq (assocWeightSeq u) p / (p : ℝ) ∧
          quotSeq (assocWeightSeq u) p / (p : ℝ) ≤ C,
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1,
        c ≤ t p / (p : ℝ) ∧ t p / (p : ℝ) ≤ C,
      ∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ),
        C₁⁻¹ * Real.exp (-C * s) ≤ seqWeight (assocWeightSeq u) s ∧
          seqWeight (assocWeightSeq u) s ≤ C₁ * Real.exp (-s / C) ].TFAE := by
  have hM : IsLogConvexWeightSeq (assocWeightSeq u) := isLogConvexWeightSeq_assocWeightSeq hu hu0
  have hbase := seqEquiv_gevreyOne_tfae hM
  have hinter := critical_point_interleaving_quotSeq hu ht
  have h23 : (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1,
      c ≤ quotSeq (assocWeightSeq u) p / (p : ℝ) ∧
        quotSeq (assocWeightSeq u) p / (p : ℝ) ≤ C) ↔
      (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1, c ≤ t p / (p : ℝ) ∧ t p / (p : ℝ) ≤ C) := by
    constructor
    · rintro ⟨c, C, hc, _, hbd⟩; refine ⟨c, 2 * C, hc, by linarith, fun p hp ↦ ?_⟩
      have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hlo : quotSeq (assocWeightSeq u) p ≤ t p := by
        simpa [Nat.sub_add_cancel hp] using (hinter (p - 1)).2
      refine ⟨(hbd p hp).1.trans (div_le_div_of_nonneg_right hlo hppos.le), ?_⟩
      have ht_le : t p ≤ C * ((p + 1 : ℕ) : ℝ) :=
        (hinter p).1.trans ((div_le_iff₀ (by positivity)).mp (hbd (p + 1) (by omega)).2)
      have h2p : ((p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by norm_cast; omega
      rw [div_le_iff₀ hppos]; nlinarith
    · rintro ⟨c, C, hc, _, hbd⟩; set c' := min (c / 2) (quotSeq (assocWeightSeq u) 1)
      refine ⟨c', max C c', lt_min (half_pos hc) (hM.quotSeq_pos 1), le_max_right _ _,
        fun p hp ↦ ?_⟩
      have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hup : quotSeq (assocWeightSeq u) p ≤ t p := by
        simpa [Nat.sub_add_cancel hp] using (hinter (p - 1)).2
      refine ⟨?_, ((div_le_div_of_nonneg_right hup hppos.le).trans (hbd p hp).2).trans
        (le_max_left _ _)⟩
      rcases eq_or_lt_of_le hp with rfl | hp2
      · simp [c']
      · have hp1 : 1 ≤ p - 1 := by omega
        have hlo : t (p - 1) ≤ quotSeq (assocWeightSeq u) p := by
          simpa [Nat.sub_add_cancel hp] using (hinter (p - 1)).1
        have htm : c * ((p - 1 : ℕ) : ℝ) ≤ t (p - 1) :=
          (le_div_iff₀ (Nat.cast_pos.mpr hp1)).mp (hbd (p - 1) hp1).1
        have hp_le : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by norm_cast; omega
        have hc_half : c / 2 ≤ c * ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hppos, div_mul_eq_mul_div, div_le_iff₀ zero_lt_two]; nlinarith
        exact (min_le_left _ _).trans
          (hc_half.trans (div_le_div_of_nonneg_right (htm.trans hlo) hppos.le))
  tfae_have 1 ↔ 2 := hbase.out 1 2; tfae_have 1 ↔ 4 := hbase.out 1 5
  tfae_have 2 ↔ 3 := h23; tfae_finish

/-- `\label{MuG1equivlemma}`: 6-way Gevrey-1 characterization for a normalized log-convex entire
weight `u`, its associated weight sequence `assocWeightSeq u`, critical points `t`, exponential
bounds, and logarithmic right-derivative bounds. -/
theorem assocWeightSeq_equiv_gevreyOne_tfae {u : ℝ → ℝ} (huNorm : IsNormalizedEntireWeight u)
    (huLC : IsLogConvexEntireWeight u) {t : ℕ → ℝ}
    (ht : ∀ p : ℕ, 0 ≤ t p ∧ assocWeightSeq u p = (t p) ^ p * u (t p)) :
    [ SeqEquiv (assocWeightSeq u) (gevreySeq 1),
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1,
        c ≤ quotSeq (assocWeightSeq u) p / (p : ℝ) ∧
          quotSeq (assocWeightSeq u) p / (p : ℝ) ≤ C,
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ p ≥ 1,
        c ≤ t p / (p : ℝ) ∧ t p / (p : ℝ) ≤ C,
      ∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ),
        C₁⁻¹ * Real.exp (-C * s) ≤ seqWeight (assocWeightSeq u) s ∧
          seqWeight (assocWeightSeq u) s ≤ C₁ * Real.exp (-s / C),
      ∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ),
        C₁⁻¹ * Real.exp (-C * s) ≤ u s ∧ u s ≤ C₁ * Real.exp (-s / C),
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ R > (0 : ℝ), ∀ r ≥ R,
        c ≤ u r * derivWithin (fun s ↦ (u s)⁻¹) (Set.Ioi r) r ∧
          u r * derivWithin (fun s ↦ (u s)⁻¹) (Set.Ioi r) r ≤ C ].TFAE := by
  have hnc := assocWeightSeq_equiv_gevreyOne_noConvex_tfae huNorm.isEntireWeight
    (huNorm.eq_one ⟨le_rfl, zero_le_one⟩) ht
  have h45 : (∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ),
      C₁⁻¹ * Real.exp (-C * s) ≤ seqWeight (assocWeightSeq u) s ∧
        seqWeight (assocWeightSeq u) s ≤ C₁ * Real.exp (-s / C)) ↔
      (∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ),
        C₁⁻¹ * Real.exp (-C * s) ≤ u s ∧ u s ≤ C₁ * Real.exp (-s / C)) := by
    obtain ⟨A, hA, heq⟩ := seqWeight_assocWeightSeq_sq_le huNorm huLC
    have hApos : 0 < A := zero_lt_one.trans_le hA
    constructor
    · rintro ⟨C, hC, C₁, hC₁, hbd⟩; have hCpos : 0 < C := zero_lt_one.trans_le hC
      refine ⟨2 * C, by linarith, A * C₁ ^ 2,
        one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hC₁), fun s hs ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := heq s hs; obtain ⟨hu_lo, hu_hi⟩ := hbd s hs
      refine ⟨?_, ?_⟩
      · have hsq := pow_le_pow_left₀ (by positivity) hu_lo 2
        rw [mul_pow, inv_pow, ← Real.exp_nat_mul] at hsq
        refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hApos.le)).trans hlo)
        rw [mul_inv, mul_assoc, show ((2 : ℕ) : ℝ) * (-C * s) = -(2 * C) * s by push_cast; ring]
      · have hexp_le : Real.exp (-s / C) ≤ Real.exp (-s / (2 * C)) := Real.exp_le_exp.mpr
          (by rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left hs hCpos (by linarith))
        exact hhi.trans (hu_hi.trans (mul_le_mul (by nlinarith) hexp_le
          (Real.exp_pos _).le (by positivity)))
    · rintro ⟨C, hC, C₁, hC₁, hbd⟩; have hC₁pos : 0 < C₁ := zero_lt_one.trans_le hC₁
      refine ⟨2 * C, by linarith, max C₁ (Real.sqrt (A * C₁)), le_max_of_le_left hC₁,
        fun s hs ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := heq s hs; obtain ⟨hu_lo, hu_hi⟩ := hbd s hs
      refine ⟨?_, ?_⟩
      · have hinv_le : (max C₁ (Real.sqrt (A * C₁)))⁻¹ ≤ C₁⁻¹ :=
          (inv_le_inv₀ (lt_of_lt_of_le hC₁pos (le_max_left _ _)) hC₁pos).mpr (le_max_left _ _)
        exact (mul_le_mul hinv_le (Real.exp_le_exp.mpr (by nlinarith))
          (Real.exp_pos _).le (by positivity)).trans (hu_lo.trans hhi)
      · have hsq : (seqWeight (assocWeightSeq u) s) ^ 2 ≤ A * C₁ * Real.exp (-s / C) :=
          ((inv_mul_le_iff₀ hApos).mp hlo).trans
            (by linarith [mul_le_mul_of_nonneg_left hu_hi hApos.le])
        have hsqrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (seqWeight_pos _ _).le, Real.sqrt_mul (by positivity),
          show Real.exp (-s / C) = (Real.exp (-s / (2 * C))) ^ 2 by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf,
          Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
        exact hsqrt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  tfae_have 1 ↔ 2 := hnc.out 1 2; tfae_have 1 ↔ 3 := hnc.out 1 3
  tfae_have 1 ↔ 4 := hnc.out 1 4; tfae_have 4 ↔ 5 := h45
  tfae_have 5 ↔ 6 := (rightDeriv_bounds_iff_exp_bounds huLC).symm; tfae_finish

end Papers.arxiv_2610_11902
