module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06013.Defs
public import Papers.arxiv_2609_06013.Weights
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Positive-Limit and Piecewise-Affine Dyadic Admissible Weights

This module constructs and analyzes two contrasting classes of admissible weights satisfying
`IsAdmissibleWeight`:

1. **Positive-right-limit weights**: the shifted arctangent weight
   $\omega_{\mathrm{arctan}}(t) = 2 + \arctan(t)$, the rational weight
   $\omega_{\mathrm{rat}}(t) = 3 - (1 + t)^{-1}$, and the constant-tail truncated exponential
   weight $\omega_{\mathrm{exp}}(t) = \min(2 - e^{-t}, 2 - e^{-1/2})$. Each admits a strictly
   positive right limit at $0^+$, and therefore induces a weighted $L^{9/2}$ integrability
   condition equivalent to unweighted $L^{9/2}$ integrability.
2. **Piecewise-affine dyadic weight**: the non-logarithmic weight $\omega_{\mathrm{dyadic}}(t)$
   interpolating linearly between $\frac{1}{n + 2}$ and $\frac{1}{n + 1}$ across each dyadic
   interval $(2^{-(n+1)}, 2^{-n}]$ indexed by $N(t) = \lfloor \log_2(1/t) \rfloor$, extended by
   $1$ for $t \ge 1$, which satisfies `IsAdmissibleWeight` and vanishes as $t \to 0^+$.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.omegaArctan`, `Papers.arxiv_2609_06013.tendsto_omegaArctan_zero`,
  `Papers.arxiv_2609_06013.isAdmissibleWeight_omegaArctan`,
  `Papers.arxiv_2609_06013.weighted_l92_integrable_iff_omegaArctan`.
* `Papers.arxiv_2609_06013.omegaRat`, `Papers.arxiv_2609_06013.tendsto_omegaRat_zero`,
  `Papers.arxiv_2609_06013.isAdmissibleWeight_omegaRat`,
  `Papers.arxiv_2609_06013.weighted_l92_integrable_iff_omegaRat`.
* `Papers.arxiv_2609_06013.omegaTruncExp`,
  `Papers.arxiv_2609_06013.tendsto_omegaTruncExp_zero`,
  `Papers.arxiv_2609_06013.isAdmissibleWeight_omegaTruncExp`,
  `Papers.arxiv_2609_06013.weighted_l92_integrable_iff_omegaTruncExp`.
* `Papers.arxiv_2609_06013.dyadicIndex`, `Papers.arxiv_2609_06013.dyadicIndex_unique_mem_Ioc`,
  `Papers.arxiv_2609_06013.le_dyadicIndex_iff`, `Papers.arxiv_2609_06013.dyadicSeg`,
  `Papers.arxiv_2609_06013.omegaDyadic`, `Papers.arxiv_2609_06013.omegaDyadic_bounds`,
  `Papers.arxiv_2609_06013.isAdmissibleWeight_omegaDyadic`,
  `Papers.arxiv_2609_06013.tendsto_omegaDyadic_zero`.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 1, `Remark \ref{rmk33}` (lines 385–432) & Subsection 4.3 (`\ref{subsec.4.3}`,
    Examples 3 & 4, lines 994–1030): `omegaArctan`, `tendsto_omegaArctan_zero`,
    `isAdmissibleWeight_omegaArctan`, `weighted_l92_integrable_iff_omegaArctan`, `omegaRat`,
    `tendsto_omegaRat_zero`, `isAdmissibleWeight_omegaRat`,
    `weighted_l92_integrable_iff_omegaRat`.
  * Section 1, `Remark \ref{rmk33}` (lines 411–432) & Subsection 4.4 (`\ref{subsec.4new}`,
    Example 5, line 1060): `omegaTruncExp`, `tendsto_omegaTruncExp_zero`,
    `isAdmissibleWeight_omegaTruncExp`, `weighted_l92_integrable_iff_omegaTruncExp`.
  * Section 1, `Remark \ref{rmk22}` (lines 348–382) & Subsection 4.5 (`\ref{subsec.4.4}`,
    Example 6, eqs. `\eqref{eq:dyadic-interval}`–`\eqref{eq:H3-b}` and final remark,
    lines 1063–1144): `dyadicIndex`, `dyadicIndex_unique_mem_Ioc`, `le_dyadicIndex_iff`,
    `dyadicSeg`, `omegaDyadic`, `omegaDyadic_of_one_le`, `omegaDyadic_of_mem_Ioc`,
    `omegaDyadic_at_dyadicPoint`, `omegaDyadic_bounds`, `isAdmissibleWeight_omegaDyadic`,
    `tendsto_omegaDyadic_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open Filter MeasureTheory Set Topology

/-! ### Shifted Arctangent and Rational Positive-Limit Weights -/

/-- Shifted arctangent weight $\omega_{\mathrm{arctan}}(t) := 2 + \arctan(t)$. -/
def omegaArctan (t : ℝ) : ℝ := 2 + Real.arctan t

/-- Function-level formula for `omegaArctan`. -/
theorem omegaArctan_def : omegaArctan = fun t ↦ 2 + Real.arctan t := by rfl

/-- Pointwise evaluation formula for `omegaArctan`. -/
@[simp]
theorem omegaArctan_apply (t : ℝ) : omegaArctan t = 2 + Real.arctan t := by rfl

/-- Positive right limit $\lim_{t \to 0^+} \omega_{\mathrm{arctan}}(t) = 2$. -/
theorem tendsto_omegaArctan_zero : Tendsto omegaArctan (𝓝[>] 0) (𝓝 2) := by
  have h : Tendsto (fun t : ℝ ↦ 2 + Real.arctan t) (𝓝 0) (𝓝 (2 + Real.arctan 0)) :=
    tendsto_const_nhds.add Real.continuous_arctan.continuousAt
  rw [Real.arctan_zero, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The shifted arctangent weight $\omega_{\mathrm{arctan}}$ satisfies `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_omegaArctan : IsAdmissibleWeight omegaArctan := by
  have hcont : ContinuousOn omegaArctan (Set.Ioi 0) :=
    (continuous_const.add Real.continuous_arctan).continuousOn
  have hpos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < omegaArctan t := fun t ht ↦ by
    have harctan : 0 < Real.arctan t := Real.arctan_pos.mpr ht
    rw [omegaArctan_apply]; linarith
  have hmono : MonotoneOn omegaArctan (Set.Ioi 0) := fun _ _ _ _ hab ↦
    add_le_add_right (Real.arctan_mono hab) 2
  have hbdd : ∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → omegaArctan t ≤ Cω :=
    ⟨2 + Real.pi / 2, by positivity, fun t _ ↦ add_le_add_right (Real.arctan_lt_pi_div_two t).le 2⟩
  exact ⟨hcont, hpos, hmono, hbdd, h3_of_tendsto_nhdsGT_pos two_pos tendsto_omegaArctan_zero⟩

/-- Equivalence between $\omega_{\mathrm{arctan}}$-weighted and unweighted $L^{9/2}$ integrability
for any a.e.-strongly-measurable field $v$. -/
theorem weighted_l92_integrable_iff_omegaArctan {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {v : E → F} (hv : AEStronglyMeasurable v μ) :
    Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaArctan ‖v x‖) μ ↔
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) μ :=
  weighted_l92_integrable_iff_of_tendsto_pos isAdmissibleWeight_omegaArctan two_pos
    tendsto_omegaArctan_zero hv

/-- Bounded rational weight $\omega_{\mathrm{rat}}(t) := 3 - (1 + t)^{-1}$. -/
def omegaRat (t : ℝ) : ℝ := 3 - (1 + t)⁻¹

/-- Function-level formula for `omegaRat`. -/
theorem omegaRat_def : omegaRat = fun t ↦ 3 - (1 + t)⁻¹ := by rfl

/-- Pointwise evaluation formula for `omegaRat`. -/
@[simp]
theorem omegaRat_apply (t : ℝ) : omegaRat t = 3 - (1 + t)⁻¹ := by rfl

/-- Positive right limit $\lim_{t \to 0^+} \omega_{\mathrm{rat}}(t) = 2$. -/
theorem tendsto_omegaRat_zero : Tendsto omegaRat (𝓝[>] 0) (𝓝 2) := by
  have hcont : ContinuousAt omegaRat 0 :=
    continuousAt_const.sub ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num))
  have h : Tendsto omegaRat (𝓝[>] 0) (𝓝 (omegaRat 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : omegaRat 0 = 2 := by rw [omegaRat_apply]; norm_num
  rwa [h0] at h

/-- The rational weight $\omega_{\mathrm{rat}}$ satisfies `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_omegaRat : IsAdmissibleWeight omegaRat := by
  have hcont : ContinuousOn omegaRat (Set.Ioi 0) := fun t (ht : 0 < t) ↦
    (continuousAt_const.sub ((continuousAt_const.add continuousAt_id).inv₀
      (by linarith : (1 + t : ℝ) ≠ 0))).continuousWithinAt
  have hpos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < omegaRat t := fun t ht ↦ by
    have hinv : (1 + t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [omegaRat_apply]; linarith
  have hmono : MonotoneOn omegaRat (Set.Ioi 0) := fun a (ha : 0 < a) b (_hb : 0 < b) hab ↦ by
    have hinv : (1 + b)⁻¹ ≤ (1 + a)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    rw [omegaRat_apply, omegaRat_apply]; linarith
  have hbdd : ∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → omegaRat t ≤ Cω := by
    refine ⟨3, by norm_num, fun t ht ↦ ?_⟩
    have hinv : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
    rw [omegaRat_apply]; linarith
  exact ⟨hcont, hpos, hmono, hbdd, h3_of_tendsto_nhdsGT_pos two_pos tendsto_omegaRat_zero⟩

/-- Equivalence between $\omega_{\mathrm{rat}}$-weighted and unweighted $L^{9/2}$ integrability
for any a.e.-strongly-measurable field $v$. -/
theorem weighted_l92_integrable_iff_omegaRat {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {v : E → F} (hv : AEStronglyMeasurable v μ) :
    Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaRat ‖v x‖) μ ↔
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) μ :=
  weighted_l92_integrable_iff_of_tendsto_pos isAdmissibleWeight_omegaRat two_pos
    tendsto_omegaRat_zero hv

/-! ### Constant-Tail Truncated Exponential Weight -/

/-- Constant-tail truncated exponential weight equal to $2 - e^{-t}$ for $t \le 1 / 2$ and
$2 - e^{-1/2}$ for $t > 1 / 2$. -/
def omegaTruncExp (t : ℝ) : ℝ := truncatedWeight (fun s ↦ 2 - Real.exp (-s)) (1 / 2) t

/-- Function-level formula for `omegaTruncExp`. -/
theorem omegaTruncExp_def :
    omegaTruncExp = truncatedWeight (fun s ↦ 2 - Real.exp (-s)) (1 / 2) := by rfl

/-- Pointwise formula for `omegaTruncExp` in terms of `truncatedWeight`. -/
theorem omegaTruncExp_apply (t : ℝ) :
    omegaTruncExp t = truncatedWeight (fun s ↦ 2 - Real.exp (-s)) (1 / 2) t := by rfl

/-- Evaluation of `omegaTruncExp` on $(-\infty, 1 / 2]$. -/
theorem omegaTruncExp_of_le {t : ℝ} (ht : t ≤ 1 / 2) : omegaTruncExp t = 2 - Real.exp (-t) := by
  rw [omegaTruncExp_apply, truncatedWeight_of_le ht]

/-- Evaluation of `omegaTruncExp` on $(1 / 2, +\infty)$. -/
theorem omegaTruncExp_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    omegaTruncExp t = 2 - Real.exp (-(1 / 2)) := by
  rw [omegaTruncExp_apply, truncatedWeight_of_gt ht]

/-- Positive right limit $\lim_{t \to 0^+} \omega_{\mathrm{exp}}(t) = 1$. -/
theorem tendsto_omegaTruncExp_zero : Tendsto omegaTruncExp (𝓝[>] 0) (𝓝 1) := by
  have heq : omegaTruncExp =ᶠ[𝓝[>] 0] fun s : ℝ ↦ 2 - Real.exp (-s) := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t ht _
    exact omegaTruncExp_of_le ht.le
  have hcont : ContinuousAt (fun s : ℝ ↦ 2 - Real.exp (-s)) 0 :=
    continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt
  have h0 : (2 : ℝ) - Real.exp (-0) = 1 := by norm_num
  have hlim : Tendsto (fun s : ℝ ↦ 2 - Real.exp (-s)) (𝓝[>] 0) (𝓝 1) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at ht
  exact hlim.congr' heq.symm

/-- The truncated exponential weight $\omega_{\mathrm{exp}}$ satisfies `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_omegaTruncExp : IsAdmissibleWeight omegaTruncExp := by
  rw [omegaTruncExp_def]
  refine isAdmissibleWeight_truncatedWeight (η := fun s ↦ 2 - Real.exp (-s)) (L := 1)
    (δ := 1 / 2) one_pos (fun t ht ↦ ?_) ?_ ⟨by norm_num, by norm_num⟩ ?_ ?_
  · have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · have hcont : ContinuousAt (fun s : ℝ ↦ 2 - Real.exp (-s)) 0 :=
      continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt
    have h0 : (2 : ℝ) - Real.exp (-0) = 1 := by norm_num
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at ht
  · exact fun _ _ _ _ hab ↦ sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hab)) 2
  · exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn

/-- Equivalence between $\omega_{\mathrm{exp}}$-weighted and unweighted $L^{9/2}$ integrability
for any a.e.-strongly-measurable field $v$. -/
theorem weighted_l92_integrable_iff_omegaTruncExp {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {v : E → F} (hv : AEStronglyMeasurable v μ) :
    Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaTruncExp ‖v x‖) μ ↔
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) μ :=
  weighted_l92_integrable_iff_of_tendsto_pos isAdmissibleWeight_omegaTruncExp one_pos
    tendsto_omegaTruncExp_zero hv

/-! ### Piecewise-Affine Dyadic Weight -/

/-- Dyadic interval index $N(t) := \lfloor -\log_2 t \rfloor = \lfloor \log_2(1 / t) \rfloor$
locating the unique half-open dyadic interval $(2^{-(n+1)}, 2^{-n}]$ containing $t \in (0, 1]$. -/
def dyadicIndex (t : ℝ) : ℕ := Int.toNat ⌊-(Real.log t / Real.log 2)⌋

/-- Function-level formula for `dyadicIndex`. -/
theorem dyadicIndex_def : dyadicIndex = fun t ↦ Int.toNat ⌊-(Real.log t / Real.log 2)⌋ := by rfl

/-- Pointwise evaluation formula for `dyadicIndex`. -/
theorem dyadicIndex_apply (t : ℝ) : dyadicIndex t = Int.toNat ⌊-(Real.log t / Real.log 2)⌋ := by
  rfl

private lemma dyadicIndex_spec {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ (-(dyadicIndex t : ℤ) - 1) < t ∧ t ≤ (2 : ℝ) ^ (-(dyadicIndex t : ℤ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfloor_nn : 0 ≤ ⌊-(Real.log t / Real.log 2)⌋ :=
    Int.floor_nonneg.mpr (neg_nonneg.mpr
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht0.le ht1) hlog2.le))
  have hcast : ((dyadicIndex t : ℕ) : ℤ) = ⌊-(Real.log t / Real.log 2)⌋ := by
    simpa [dyadicIndex] using Int.toNat_of_nonneg hfloor_nn
  have hfl : ((dyadicIndex t : ℕ) : ℝ) ≤ -(Real.log t / Real.log 2) := by
    have h1 := Int.floor_le (-(Real.log t / Real.log 2)); rw [← hcast] at h1; exact_mod_cast h1
  have hlt : -(Real.log t / Real.log 2) < ((dyadicIndex t : ℕ) : ℝ) + 1 := by
    have h1 := Int.lt_floor_add_one (-(Real.log t / Real.log 2))
    rw [← hcast] at h1; exact_mod_cast h1
  have h_upper : Real.log t ≤ -(dyadicIndex t : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp (by linarith)
  have h_lower : (-(dyadicIndex t : ℝ) - 1) * Real.log 2 < Real.log t := by
    have h2 := (lt_div_iff₀ hlog2).mp (by linarith : -((dyadicIndex t : ℝ) + 1) <
      Real.log t / Real.log 2)
    linarith
  have hexp_l : (2 : ℝ) ^ (-(dyadicIndex t : ℤ) - 1) =
      Real.exp ((-(dyadicIndex t : ℝ) - 1) * Real.log 2) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-(dyadicIndex t : ℤ) - 1), Real.rpow_def_of_pos two_pos]
    push_cast; ring_nf
  have hexp_r : (2 : ℝ) ^ (-(dyadicIndex t : ℤ)) =
      Real.exp (-(dyadicIndex t : ℝ) * Real.log 2) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-(dyadicIndex t : ℤ)), Real.rpow_def_of_pos two_pos]
    push_cast; ring_nf
  refine ⟨?_, ?_⟩
  · rw [hexp_l]
    exact (Real.exp_lt_exp.mpr h_lower).trans_eq (Real.exp_log ht0)
  · rw [hexp_r]
    exact (Real.exp_log ht0).symm.trans_le (Real.exp_le_exp.mpr h_upper)

private lemma dyadicIndex_eq_of_mem_Ioc {t : ℝ} {n : ℕ}
    (hlo : (2 : ℝ) ^ (-(n : ℤ) - 1) < t) (hhi : t ≤ (2 : ℝ) ^ (-(n : ℤ))) :
    dyadicIndex t = n := by
  have ht0 : 0 < t := lt_trans (by positivity) hlo
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_log_lo : (-(n : ℝ) - 1) * Real.log 2 < Real.log t := by
    have h := Real.log_lt_log (by positivity) hlo
    rwa [← Real.rpow_intCast (2 : ℝ) (-(n : ℤ) - 1), Real.log_rpow two_pos,
      Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at h
  have h_log_hi : Real.log t ≤ -(n : ℝ) * Real.log 2 := by
    have h := Real.log_le_log ht0 hhi
    rwa [← Real.rpow_intCast (2 : ℝ) (-(n : ℤ)), Real.log_rpow two_pos,
      Int.cast_neg, Int.cast_natCast] at h
  have h1 : (n : ℝ) ≤ -(Real.log t / Real.log 2) := by rw [le_neg, div_le_iff₀ hlog2]; linarith
  have h2 : -(Real.log t / Real.log 2) < (n : ℝ) + 1 := by rw [neg_lt, lt_div_iff₀ hlog2]; linarith
  have hfl : ⌊-(Real.log t / Real.log 2)⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  simp [dyadicIndex, hfl]

/-- For every $t \in (0, 1]$, `dyadicIndex t` is the unique nonnegative integer $n$ such that
$t \in (2^{-(n+1)}, 2^{-n}]$. -/
theorem dyadicIndex_unique_mem_Ioc {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {n : ℕ} :
    ((2 : ℝ) ^ (-(n : ℤ) - 1) < t ∧ t ≤ (2 : ℝ) ^ (-(n : ℤ))) ↔ n = dyadicIndex t :=
  ⟨fun ⟨hlo, hhi⟩ ↦ (dyadicIndex_eq_of_mem_Ioc hlo hhi).symm,
    fun h ↦ h ▸ dyadicIndex_spec ht0 ht1⟩

/-- Maximum characterization of `dyadicIndex t` for $t \in (0, 1]$: for every $n \in \mathbb{N}$,
$n \le N(t)$ holds if and only if $t \le 2^{-n}$. -/
theorem le_dyadicIndex_iff {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {n : ℕ} :
    n ≤ dyadicIndex t ↔ t ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have hspec := dyadicIndex_spec ht0 ht1
  refine ⟨fun _ ↦ hspec.2.trans (zpow_le_zpow_right₀ one_le_two (by omega)), fun hhi ↦ ?_⟩
  have hexp := (zpow_lt_zpow_iff_right₀ one_lt_two).mp (hspec.1.trans_le hhi)
  omega

/-- Affine interpolation segment on the $n$-th dyadic interval $(2^{-(n+1)}, 2^{-n}]$, connecting
$\frac{1}{n + 2}$ at $2^{-(n+1)}$ to $\frac{1}{n + 1}$ at $2^{-n}$. -/
def dyadicSeg (n : ℕ) (t : ℝ) : ℝ :=
  1 / ((n : ℝ) + 2) + (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) *
    ((t - (2 : ℝ) ^ (-(n : ℤ) - 1)) / ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n : ℤ) - 1)))

/-- Function-level formula for `dyadicSeg`. -/
theorem dyadicSeg_def (n : ℕ) :
    dyadicSeg n = fun t ↦
      1 / ((n : ℝ) + 2) + (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) *
        ((t - (2 : ℝ) ^ (-(n : ℤ) - 1)) /
          ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n : ℤ) - 1))) := by rfl

/-- Pointwise evaluation formula for `dyadicSeg`. -/
theorem dyadicSeg_apply (n : ℕ) (t : ℝ) :
    dyadicSeg n t =
      1 / ((n : ℝ) + 2) + (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) *
        ((t - (2 : ℝ) ^ (-(n : ℤ) - 1)) /
          ((2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n : ℤ) - 1))) := by rfl

private lemma dyadicSeg_at_right (n : ℕ) :
    dyadicSeg n ((2 : ℝ) ^ (-(n : ℤ))) = 1 / ((n : ℝ) + 1) := by
  have hden : (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n : ℤ) - 1) ≠ 0 :=
    (sub_pos.mpr (zpow_lt_zpow_right₀ one_lt_two (by omega))).ne'
  rw [dyadicSeg_apply, div_self hden, mul_one]; ring

private lemma dyadicSeg_at_left (n : ℕ) :
    dyadicSeg n ((2 : ℝ) ^ (-(n : ℤ) - 1)) = 1 / ((n : ℝ) + 2) := by simp [dyadicSeg_apply]

private lemma dyadicSeg_mono (n : ℕ) : Monotone (dyadicSeg n) := by
  intro a b hab
  have hden : 0 < (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n : ℤ) - 1) :=
    sub_pos.mpr (zpow_lt_zpow_right₀ one_lt_two (by omega))
  have hcoeff : 0 < 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  rw [dyadicSeg_apply, dyadicSeg_apply]; gcongr

private lemma dyadicSeg_bounds {n : ℕ} {t : ℝ} (hlo : (2 : ℝ) ^ (-(n : ℤ) - 1) ≤ t)
    (hhi : t ≤ (2 : ℝ) ^ (-(n : ℤ))) :
    1 / ((n : ℝ) + 2) ≤ dyadicSeg n t ∧ dyadicSeg n t ≤ 1 / ((n : ℝ) + 1) :=
  ⟨(dyadicSeg_at_left n).symm.trans_le (dyadicSeg_mono n hlo),
    (dyadicSeg_mono n hhi).trans_eq (dyadicSeg_at_right n)⟩

/-- Piecewise-affine dyadic weight equal to $1$ for $t \ge 1$ and given on $(2^{-(n+1)}, 2^{-n}]$
($n = N(t)$) by the affine interpolant `dyadicSeg (dyadicIndex t) t`. -/
def omegaDyadic (t : ℝ) : ℝ := if 1 ≤ t then 1 else dyadicSeg (dyadicIndex t) t

/-- Function-level formula for `omegaDyadic`. -/
theorem omegaDyadic_def :
    omegaDyadic = fun t ↦ if 1 ≤ t then 1 else dyadicSeg (dyadicIndex t) t := by rfl

/-- Pointwise evaluation formula for `omegaDyadic`. -/
theorem omegaDyadic_apply (t : ℝ) :
    omegaDyadic t = if 1 ≤ t then 1 else dyadicSeg (dyadicIndex t) t := by rfl

/-- Evaluation of `omegaDyadic` on $[1, +\infty)$. -/
@[simp]
theorem omegaDyadic_of_one_le {t : ℝ} (ht : 1 ≤ t) : omegaDyadic t = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd ht hn

/-- Evaluation of `omegaDyadic` on $(2^{-(n+1)}, 2^{-n}]$ for $t < 1$. -/
theorem omegaDyadic_of_mem_Ioc {t : ℝ} {n : ℕ}
    (hlo : (2 : ℝ) ^ (-(n : ℤ) - 1) < t) (hhi : t ≤ (2 : ℝ) ^ (-(n : ℤ))) (ht1 : t < 1) :
    omegaDyadic t = dyadicSeg n t := by
  rw [omegaDyadic_apply, ite_eq_right_iff.mpr fun h1 ↦ absurd ht1 (not_lt.mpr h1),
    dyadicIndex_eq_of_mem_Ioc hlo hhi]

/-- Exact nodal value $\omega_{\mathrm{dyadic}}(2^{-n}) = \frac{1}{n + 1}$ at every dyadic point
$2^{-n}$ ($n \in \mathbb{N}$). -/
theorem omegaDyadic_at_dyadicPoint (n : ℕ) :
    omegaDyadic ((2 : ℝ) ^ (-(n : ℤ))) = 1 / ((n : ℝ) + 1) := by
  cases n with
  | zero => simp
  | succ n =>
      have hlt : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < 1 := zpow_lt_one_of_neg₀ one_lt_two (by omega)
      have hlo : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ) - 1) < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
        zpow_lt_zpow_right₀ one_lt_two (by omega)
      rw [omegaDyadic_of_mem_Ioc hlo le_rfl hlt, dyadicSeg_at_right]

private lemma omegaDyadic_eqOn_Icc (n : ℕ) :
    Set.EqOn omegaDyadic (dyadicSeg n)
      (Set.Icc ((2 : ℝ) ^ (-(n : ℤ) - 1)) ((2 : ℝ) ^ (-(n : ℤ)))) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlo
  · have hpow : (2 : ℝ) ^ (-((n : ℤ)) - 1) = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by congr 1; omega
    rw [dyadicSeg_at_left, hpow, omegaDyadic_at_dyadicPoint]; push_cast; ring
  · rcases eq_or_lt_of_le ht.2 with hhi | hlt
    · rw [hhi, dyadicSeg_at_right, omegaDyadic_at_dyadicPoint]
    · exact omegaDyadic_of_mem_Ioc hlo ht.2
        (hlt.trans_le (zpow_le_one_of_nonpos₀ one_le_two (by omega)))

private lemma continuous_dyadicSeg (n : ℕ) : Continuous (dyadicSeg n) := by
  rw [dyadicSeg_def]; fun_prop

/-- Two-sided dyadic enclosure $\frac{1}{N(t) + 2} \le \omega_{\mathrm{dyadic}}(t) \le
\frac{1}{N(t) + 1}$ for every $t \in (0, 1]$. -/
theorem omegaDyadic_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 / ((dyadicIndex t : ℝ) + 2) ≤ omegaDyadic t ∧
      omegaDyadic t ≤ 1 / ((dyadicIndex t : ℝ) + 1) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have hidx : dyadicIndex 1 = 0 := by simp [dyadicIndex_apply]
    rw [hidx, omegaDyadic_of_one_le le_rfl]; norm_num
  · have hspec := dyadicIndex_spec ht0 ht1
    rw [omegaDyadic_apply, ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)]
    exact dyadicSeg_bounds hspec.1.le hspec.2

/-- The piecewise-affine dyadic weight $\omega_{\mathrm{dyadic}}$ satisfies `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_omegaDyadic : IsAdmissibleWeight omegaDyadic := by
  have hcont : ContinuousOn omegaDyadic (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · have hspec := dyadicIndex_spec ht hlt1.le
      rcases hn : dyadicIndex t with _ | m
      · rcases eq_or_lt_of_le hspec.2 with h_eq | h_lt
        · rw [hn] at h_eq; simp only [Nat.cast_zero, neg_zero, zpow_zero] at h_eq; linarith
        · have hev : omegaDyadic =ᶠ[𝓝 t] dyadicSeg 0 := by
            rw [hn] at hspec h_lt
            filter_upwards [isOpen_Ioo.mem_nhds ⟨by simpa using hspec.1,
              by simpa using h_lt⟩] with s hs
            exact omegaDyadic_eqOn_Icc 0 ⟨by simpa using hs.1.le, by simpa using hs.2.le⟩
          exact ((continuous_dyadicSeg 0).continuousAt.congr hev.symm).continuousWithinAt
      · rw [hn] at hspec
        rcases eq_or_lt_of_le hspec.2 with h_eq | h_lt
        · have h_eq' : t = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := h_eq
          have hlo' : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 1) < t := hspec.1
          have hleft : Tendsto omegaDyadic (𝓝[≤] t) (𝓝 (omegaDyadic t)) := by
            have heq : Set.EqOn omegaDyadic (dyadicSeg (m + 1))
                (Set.Icc ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 1)) t) :=
              fun s hs ↦ omegaDyadic_eqOn_Icc (m + 1) ⟨hs.1, hs.2.trans_eq h_eq'⟩
            have hc : ContinuousWithinAt omegaDyadic
                (Set.Icc ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 1)) t) t :=
              ((continuous_dyadicSeg (m + 1)).continuousWithinAt).congr heq (heq ⟨hlo'.le, le_rfl⟩)
            have hnhds : 𝓝[Set.Icc ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 1)) t] t = 𝓝[≤] t := by
              refine le_antisymm (nhdsWithin_mono t Set.Icc_subset_Iic_self) ?_
              rw [nhdsWithin_le_iff]
              exact mem_nhdsWithin.mpr ⟨Set.Ioi ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) - 1)),
                isOpen_Ioi, hlo', fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2⟩⟩
            rwa [ContinuousWithinAt, hnhds] at hc
          have hright : Tendsto omegaDyadic (𝓝[>] t) (𝓝 (omegaDyadic t)) := by
            have h_lt_r : t < (2 : ℝ) ^ (-(m : ℤ)) :=
              h_eq' ▸ zpow_lt_zpow_right₀ one_lt_two (by omega)
            have heq : Set.EqOn omegaDyadic (dyadicSeg m)
                (Set.Icc t ((2 : ℝ) ^ (-(m : ℤ)))) := by
              intro s hs
              have hpow : (2 : ℝ) ^ (-(m : ℤ) - 1) = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
                congr 1; omega
              exact omegaDyadic_eqOn_Icc m (by rwa [hpow, ← h_eq'])
            have hc : ContinuousWithinAt omegaDyadic (Set.Icc t ((2 : ℝ) ^ (-(m : ℤ)))) t :=
              ((continuous_dyadicSeg m).continuousWithinAt).congr heq (heq ⟨le_rfl, h_lt_r.le⟩)
            refine hc.mono_left (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
              ⟨Set.Iio ((2 : ℝ) ^ (-(m : ℤ))), isOpen_Iio, h_lt_r,
                fun s ⟨hs2, hs1⟩ ↦ ⟨hs1.le, hs2.le⟩⟩))
          have hsup := hleft.sup hright
          rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ] at hsup
          exact ContinuousAt.continuousWithinAt hsup
        · have hev : omegaDyadic =ᶠ[𝓝 t] dyadicSeg (m + 1) := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hspec.1, h_lt⟩] with s hs
            exact omegaDyadic_eqOn_Icc (m + 1) (Set.Ioo_subset_Icc_self hs)
          exact ((continuous_dyadicSeg (m + 1)).continuousAt.congr hev.symm).continuousWithinAt
    · have hleft : Tendsto omegaDyadic (𝓝[≤] 1) (𝓝 (omegaDyadic 1)) := by
        have heq : Set.EqOn omegaDyadic (dyadicSeg 0) (Set.Icc (2⁻¹ : ℝ) 1) :=
          fun s hs ↦ omegaDyadic_eqOn_Icc 0 (by simpa using hs)
        have hc : ContinuousWithinAt omegaDyadic (Set.Icc (2⁻¹ : ℝ) 1) 1 :=
          ((continuous_dyadicSeg 0).continuousWithinAt).congr heq (heq ⟨by norm_num, le_rfl⟩)
        have hnhds : 𝓝[Set.Icc (2⁻¹ : ℝ) 1] 1 = 𝓝[≤] 1 := by
          refine le_antisymm (nhdsWithin_mono 1 Set.Icc_subset_Iic_self) ?_
          rw [nhdsWithin_le_iff]
          exact mem_nhdsWithin.mpr ⟨Set.Ioi (2⁻¹ : ℝ), isOpen_Ioi, by norm_num,
            fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2⟩⟩
        rwa [ContinuousWithinAt, hnhds] at hc
      have hright : Tendsto omegaDyadic (𝓝[>] 1) (𝓝 (omegaDyadic 1)) := by
        rw [omegaDyadic_of_one_le le_rfl]
        exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
          fun _ (hs : 1 < _) ↦ (omegaDyadic_of_one_le hs.le).symm)
      have hsup := hleft.sup hright
      rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ] at hsup
      exact ContinuousAt.continuousWithinAt hsup
    · have hev : omegaDyadic =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with s (hs : 1 < s)
        exact omegaDyadic_of_one_le hs.le
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hpos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < omegaDyadic t := fun t ht ↦ by
    by_cases ht1 : 1 ≤ t
    · rw [omegaDyadic_of_one_le ht1]; exact one_pos
    · exact (by positivity : (0 : ℝ) < 1 / ((dyadicIndex t : ℝ) + 2)).trans_le
        (omegaDyadic_bounds ht (not_le.mp ht1).le).1
  have hmono_Ioc : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b ≤ 1 → omegaDyadic a ≤ omegaDyadic b := by
    intro a b ha hab hb1
    rcases eq_or_lt_of_le hb1 with rfl | hb_lt
    · have h1 : (1 : ℝ) / ((dyadicIndex a : ℝ) + 1) ≤ 1 := by
        simpa only [div_one] using one_div_le_one_div_of_le one_pos
          (by linarith : (1 : ℝ) ≤ (dyadicIndex a : ℝ) + 1)
      exact ((omegaDyadic_bounds ha hab).2.trans h1).trans_eq (omegaDyadic_of_one_le le_rfl).symm
    · have ha_lt : a < 1 := hab.trans_lt hb_lt
      have hspec_a := dyadicIndex_spec ha ha_lt.le
      have hspec_b := dyadicIndex_spec (ha.trans_le hab) hb_lt.le
      let na := dyadicIndex a
      let nb := dyadicIndex b
      have hnb_le_na : nb ≤ na := by
        by_contra hlt
        have hp1 : (2 : ℝ) ^ (-(nb : ℤ)) ≤ (2 : ℝ) ^ (-(na : ℤ) - 1) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        linarith [hspec_a.1, hspec_b.2]
      rcases eq_or_lt_of_le hnb_le_na with heqn | hlt_n
      · have heqn' : dyadicIndex b = dyadicIndex a := heqn
        rw [omegaDyadic_of_mem_Ioc hspec_a.1 hspec_a.2 ha_lt,
          omegaDyadic_of_mem_Ioc hspec_b.1 hspec_b.2 hb_lt, heqn']
        exact dyadicSeg_mono (dyadicIndex a) hab
      · have hle_a : omegaDyadic a ≤ 1 / ((na : ℝ) + 1) := (omegaDyadic_bounds ha ha_lt.le).2
        have hle_b : 1 / ((nb : ℝ) + 2) ≤ omegaDyadic b :=
          (omegaDyadic_bounds (ha.trans_le hab) hb_lt.le).1
        have hgap : (nb : ℝ) + 2 ≤ (na : ℝ) + 1 := by exact_mod_cast (by omega : nb + 2 ≤ na + 1)
        exact hle_a.trans ((one_div_le_one_div_of_le (by positivity) hgap).trans hle_b)
  have hmono : MonotoneOn omegaDyadic (Set.Ioi 0) := by
    intro a (ha : 0 < a) b (_hb : 0 < b) hab
    by_cases ha1 : 1 ≤ a
    · rw [omegaDyadic_of_one_le ha1, omegaDyadic_of_one_le (ha1.trans hab)]
    · by_cases hb1 : 1 ≤ b
      · rw [omegaDyadic_of_one_le hb1]
        exact (hmono_Ioc ha (not_le.mp ha1).le le_rfl).trans_eq (omegaDyadic_of_one_le le_rfl)
      · exact hmono_Ioc ha hab (not_le.mp hb1).le
  have hbdd : ∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → omegaDyadic t ≤ Cω := by
    refine ⟨1, one_pos, fun t ht ↦ ?_⟩
    by_cases ht1 : 1 ≤ t
    · rw [omegaDyadic_of_one_le ht1]
    · exact (hmono_Ioc ht (not_le.mp ht1).le le_rfl).trans_eq (omegaDyadic_of_one_le le_rfl)
  have hg : ∃ C t₀ : ℝ, 0 < C ∧ t₀ ∈ Set.Ioo 0 1 ∧
      ∀ ⦃t : ℝ⦄, 0 < t → t < t₀ → (omegaDyadic t)⁻¹ ≤ C * Real.log (1 / t) := by
    refine ⟨3 / Real.log 2, 1 / 2, div_pos (by norm_num) (Real.log_pos one_lt_two),
      ⟨by norm_num, by norm_num⟩, fun t ht0 ht_half ↦ ?_⟩
    have ht1 : t ≤ 1 := ht_half.le.trans (by norm_num)
    have hspec := dyadicIndex_spec ht0 ht1
    let n := dyadicIndex t
    have hn_ge1 : 1 ≤ n := by
      by_contra hn0
      have hlo : (2 : ℝ) ^ (-(n : ℤ) - 1) < t := hspec.1
      rw [show n = 0 by omega] at hlo; norm_num at hlo; linarith
    have hinv_le : (omegaDyadic t)⁻¹ ≤ (n : ℝ) + 2 := by
      simpa using inv_anti₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))
        (omegaDyadic_bounds ht0 ht1).1
    have h3n : (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_ge1
      linarith
    have hlog_ge : (n : ℝ) * Real.log 2 ≤ Real.log (1 / t) := by
      have hpow_ge : (2 : ℝ) ^ (n : ℕ) ≤ 1 / t := by
        simpa [one_div, zpow_neg, zpow_natCast] using one_div_le_one_div_of_le ht0 hspec.2
      exact (Real.log_pow 2 n).symm.trans_le (Real.log_le_log (by positivity) hpow_ge)
    calc (omegaDyadic t)⁻¹
        ≤ (n : ℝ) + 2 := hinv_le
      _ ≤ 3 * (n : ℝ) := h3n
      _ = (3 / Real.log 2) * ((n : ℝ) * Real.log 2) := by
          field_simp [(Real.log_pos one_lt_two).ne']
      _ ≤ (3 / Real.log 2) * Real.log (1 / t) := by gcongr
  exact ⟨hcont, hpos, hmono, hbdd, hg⟩

/-- The piecewise-affine dyadic weight $\omega_{\mathrm{dyadic}}(t)$ converges to $0$ as
$t \to 0^+$. -/
theorem tendsto_omegaDyadic_zero : Tendsto omegaDyadic (𝓝[>] 0) (𝓝 0) := by
  have hn_tend : Tendsto (fun t : ℝ ↦ (dyadicIndex t : ℝ)) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt b
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)))] with t htn ht0
    have ht1 : t ≤ 1 := htn.le.trans (zpow_le_one_of_nonpos₀ one_le_two (by omega))
    exact hn.le.trans (by exact_mod_cast (le_dyadicIndex_iff ht0 ht1).mpr htn.le)
  have h_upper : Tendsto (fun t : ℝ ↦ 1 / ((dyadicIndex t : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hn_tend.atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (eventually_nhdsWithin_of_forall fun _ ht0 ↦ isAdmissibleWeight_omegaDyadic.nonneg ht0) ?_
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Iio_mem_nhds one_pos] with t (ht1 : t < 1) (ht0 : 0 < t)
  exact (omegaDyadic_bounds ht0 ht1.le).2

end Papers.arxiv_2609_06013
