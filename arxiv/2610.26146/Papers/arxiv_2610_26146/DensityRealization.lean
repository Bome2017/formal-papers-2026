module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yi Lu, "Prescribed Beurling densities
   in spectral eigen-subspaces", arXiv:2610.26146, https://arxiv.org/abs/2610.26146. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.26146/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2610_26146.BeurlingDensity
public import Papers.arxiv_2610_26146.DigitTruncClosure
public import Papers.arxiv_2610_26146.FiniteStageCalibration
public import Papers.arxiv_2610_26146.WordCounting

import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Basic

/-!
# Prescribed-Density Digit Word Sequences and Lacunary Stability

Logarithmic Beurling dimension criterion, calibrated multi-stage digit word sequences realizing
arbitrary Beurling dimension $0 < s < r_0$ and upper $s$-Beurling density $\zeta \in [0, +\infty]$,
and invariance of upper Beurling densities and Beurling dimension under $b$-lacunary unions under
standard Lean axioms:

1. **Logarithmic Beurling dimension criterion**: `beurlingDim_eq_of_le_mul_log` and
   `beurlingDim_eq_of_le_mul_log_frequently` establishing $\dim_{\mathrm{Be}} \Lambda = s$ from
   $M_\Lambda(h) / h^s \le C \log h$ and $\limsup_{h \to \infty} (\log h) M_\Lambda(h) / h^s > 0$.
2. **Calibrated stage sequences and prescribed-density word construction**: target and error
   schedules `prescribedTarget` and `prescribedError`, stage-limit word sequences
   `wordSeqFromStages`, stage-calibration interface `IsCalibratedStageSeq` (reusable both for the
   standalone density construction and for interleaved spectral-density stages), and
   `exists_wordSpectrum_prescribed_density` proving full realization of $\dim_{\mathrm{Be}} = s$
   and $D_s^+ = \zeta$ for $0 < s < r_0$ and $\zeta \in [0, +\infty]$.
3. **Lacunary union invariance**: `upperBeurlingDensity_union_eq_of_isLacunary` and
   `beurlingDim_union_eq_of_isLacunary`.

## Main declarations

* `Papers.«arxiv-2610.26146».beurlingDim_eq_of_le_mul_log`,
  `Papers.«arxiv-2610.26146».beurlingDim_eq_of_le_mul_log_frequently`,
* `Papers.«arxiv-2610.26146».prescribedTarget`, `Papers.«arxiv-2610.26146».prescribedError`,
  `Papers.«arxiv-2610.26146».wordSeqFromStages`, `Papers.«arxiv-2610.26146».IsCalibratedStageSeq`,
* `Papers.«arxiv-2610.26146».IsCalibratedStageSeq.mem_wordSeqFromStages_zeroPad_iff`,
  `Papers.«arxiv-2610.26146».IsCalibratedStageSeq.mem_wordSeqFromStages_unrestrictedTail_iff`,
  `Papers.«arxiv-2610.26146».IsCalibratedStageSeq.stage_sSup_bounds`,
  `Papers.«arxiv-2610.26146».IsCalibratedStageSeq.upperBeurlingDensity_eq`,
  `Papers.«arxiv-2610.26146».IsCalibratedStageSeq.beurlingDim_eq`,
* `Papers.«arxiv-2610.26146».exists_wordSpectrum_prescribed_density`,
* `Papers.«arxiv-2610.26146».upperBeurlingDensity_union_eq_of_isLacunary`,
  `Papers.«arxiv-2610.26146».beurlingDim_union_eq_of_isLacunary`.

## Source correspondence

* `Beurling-density-260921.tex` (`arXiv:2610.26146`):
  * Section 4.2, Lemma 4.6 (`\label{thm4.6}`, lines 1470–1505):
    `beurlingDim_eq_of_le_mul_log`, `beurlingDim_eq_of_le_mul_log_frequently`.
  * Section 4.2, Theorem 4.7 (`\label{thm4.7}`, `\eqref{(4.3)}`, `\eqref{(4.4)}`, lines 1507–1725):
    `prescribedTarget`, `prescribedError`, `wordSeqFromStages`, `IsCalibratedStageSeq`,
    `exists_wordSpectrum_prescribed_density`.
  * Section 4.2, Proof of Theorem 1.1, Step 4 (lines 1796–1814):
    `upperBeurlingDensity_union_eq_of_isLacunary`, `beurlingDim_union_eq_of_isLacunary`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_26146

open scoped ENNReal Filter NNReal

/-! ### 1. Logarithmic Beurling Dimension Criterion -/

/-- If `M_Λ(h) ≤ C * log h * h^s` eventually and `M_Λ(h) ≥ (c / log h) * h^s` frequently for some
`c > 0`, then `dim_Be Λ = s`. -/
theorem beurlingDim_eq_of_le_mul_log_frequently {Λ : Set ℝ} {s : ℝ} (hs0 : 0 < s)
    (h_ub : ∃ C : ℝ, ∀ᶠ h : ℝ in Filter.atTop,
      maxBallCount Λ h ≤ ENNReal.ofReal (C * Real.log h * h ^ s))
    (h_lb : ∃ c : ℝ, 0 < c ∧ ∃ᶠ h : ℝ in Filter.atTop,
      ENNReal.ofReal (c / Real.log h * h ^ s) ≤ maxBallCount Λ h) :
    beurlingDim Λ = ENNReal.ofReal s := by
  obtain ⟨C, hC⟩ := h_ub
  obtain ⟨c, hc_pos, hc⟩ := h_lb
  have h_upper_zero : ∀ u : ℝ, s < u → upperBeurlingDensity u Λ = 0 := by
    intro u hu
    rw [upperBeurlingDensity_def]
    refine le_antisymm ?_ bot_le
    have htend : Filter.Tendsto (fun h : ℝ ↦ maxBallCount Λ h / ENNReal.ofReal (h ^ u))
        Filter.atTop (nhds 0) := by
      have h_log_tend : Filter.Tendsto (fun h : ℝ ↦ max C 0 * Real.log h / h ^ (u - s))
          Filter.atTop (nhds 0) := by
        have h0 := (isLittleO_log_rpow_atTop (sub_pos.mpr hu)).tendsto_div_nhds_zero
        simpa [mul_div_assoc] using h0.const_mul (max C 0)
      refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
      rcases eq_or_ne ε ⊤ with rfl | hε_top
      · filter_upwards with _; simp
      have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      have h_ev := h_log_tend.eventually (gt_mem_nhds hε_real)
      filter_upwards [hC, h_ev, Filter.eventually_gt_atTop (1 : ℝ)] with h h_ub_h h_lt_eps hh1
      have hlog_nonneg : 0 ≤ Real.log h := Real.log_nonneg hh1.le
      have hpow_pos : 0 < h ^ u := Real.rpow_pos_of_pos (zero_lt_one.trans hh1) u
      have hpows_pos : 0 < h ^ s := Real.rpow_pos_of_pos (zero_lt_one.trans hh1) s
      have h_div : maxBallCount Λ h / ENNReal.ofReal (h ^ u) ≤
          ENNReal.ofReal (max C 0 * Real.log h / h ^ (u - s)) := by
        have h_le_max : C * Real.log h * h ^ s ≤ max C 0 * Real.log h * h ^ s := by
          gcongr
          exact le_max_left C 0
        have h1 : maxBallCount Λ h ≤ ENNReal.ofReal (max C 0 * Real.log h * h ^ s) :=
          h_ub_h.trans (ENNReal.ofReal_le_ofReal h_le_max)
        calc
          maxBallCount Λ h / ENNReal.ofReal (h ^ u)
            ≤ ENNReal.ofReal (max C 0 * Real.log h * h ^ s) / ENNReal.ofReal (h ^ u) := by
                gcongr
          _ = ENNReal.ofReal ((max C 0 * Real.log h * h ^ s) / h ^ u) := by
                rw [ENNReal.ofReal_div_of_pos hpow_pos]
          _ = ENNReal.ofReal (max C 0 * Real.log h / h ^ (u - s)) := by
                congr 1
                rw [Real.rpow_sub (zero_lt_one.trans hh1)]
                field_simp [hpows_pos.ne']
      refine h_div.trans ?_
      rw [← ENNReal.ofReal_toReal hε_top]
      exact ENNReal.ofReal_le_ofReal h_lt_eps.le
    exact htend.limsup_eq.le
  have h_lower_top : ∀ u : ℝ, 0 < u → u < s → upperBeurlingDensity u Λ = ⊤ := by
    intro u _hu0 hus
    rw [upperBeurlingDensity_def]
    refine eq_top_iff.mpr ?_
    refine le_of_forall_lt fun M hM_lt ↦ ?_
    rcases eq_or_ne M ⊤ with rfl | hM_top
    · exact absurd hM_lt (lt_irrefl ⊤)
    let M₀ : ℝ := max 1 (M.toReal + 1)
    have hM₀_gt : M < ENNReal.ofReal M₀ := by
      have h1 : M.toReal < M₀ := by linarith [le_max_right 1 (M.toReal + 1)]
      rw [← ENNReal.ofReal_toReal hM_top]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr h1
    have h_tend_inf : Filter.Tendsto (fun h : ℝ ↦ c * h ^ (s - u) / Real.log h)
        Filter.atTop Filter.atTop := by
      have h_inv : Filter.Tendsto (fun h : ℝ ↦ Real.log h / h ^ (s - u))
          Filter.atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (sub_pos.mpr hus)).tendsto_div_nhds_zero
      have h_pos_ev : ∀ᶠ h : ℝ in Filter.atTop, 0 < Real.log h / h ^ (s - u) := by
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with h hh1
        exact div_pos (Real.log_pos hh1) (Real.rpow_pos_of_pos (zero_lt_one.trans hh1) _)
      have h_inv_top : Filter.Tendsto (fun h : ℝ ↦ (Real.log h / h ^ (s - u))⁻¹)
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.inv_tendsto_nhdsGT_zero
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_inv h_pos_ev)
      have h_eq : (fun h : ℝ ↦ c * h ^ (s - u) / Real.log h) =
          fun h : ℝ ↦ c * (Real.log h / h ^ (s - u))⁻¹ := by
        ext h
        field_simp
      rw [h_eq]
      exact Filter.Tendsto.const_mul_atTop hc_pos h_inv_top
    have h_ev_M : ∀ᶠ h : ℝ in Filter.atTop, M₀ ≤ c * h ^ (s - u) / Real.log h :=
      h_tend_inf.eventually_ge_atTop M₀
    have h_freq : ∃ᶠ h : ℝ in Filter.atTop,
        ENNReal.ofReal M₀ ≤ maxBallCount Λ h / ENNReal.ofReal (h ^ u) := by
      refine hc.mp ?_
      filter_upwards [h_ev_M, Filter.eventually_gt_atTop (1 : ℝ)] with h hM₀_le hh1 h_lb_h
      have hh0 : 0 < h := zero_lt_one.trans hh1
      have hpow_u : 0 < h ^ u := Real.rpow_pos_of_pos hh0 u
      have hlog : 0 < Real.log h := Real.log_pos hh1
      have h_div_eq : c / Real.log h * h ^ s / h ^ u = c * h ^ (s - u) / Real.log h := by
        rw [Real.rpow_sub hh0]
        field_simp [hpow_u.ne', hlog.ne']
      calc
        ENNReal.ofReal M₀
          ≤ ENNReal.ofReal (c * h ^ (s - u) / Real.log h) := ENNReal.ofReal_le_ofReal hM₀_le
        _ = ENNReal.ofReal (c / Real.log h * h ^ s / h ^ u) := by rw [h_div_eq]
        _ = ENNReal.ofReal (c / Real.log h * h ^ s) / ENNReal.ofReal (h ^ u) := by
            rw [ENNReal.ofReal_div_of_pos hpow_u]
        _ ≤ maxBallCount Λ h / ENNReal.ofReal (h ^ u) := by gcongr
    exact hM₀_gt.trans_le (Filter.le_limsup_of_frequently_le h_freq)
  exact beurlingDim_eq_ofReal_of_cut hs0.le h_upper_zero fun u hu0 hus ↦ by
    rw [h_lower_top u hu0 hus]
    exact ENNReal.zero_lt_top

/-- Logarithmic Beurling dimension criterion: if `M_Λ(h) / h^s ≤ C log h` for all sufficiently
large `h` and `limsup_{h → ∞} (log h) (M_Λ(h) / h^s) > 0`, then `dim_Be Λ = s`. -/
theorem beurlingDim_eq_of_le_mul_log {Λ : Set ℝ} {s C : ℝ} (hs0 : 0 < s)
    (h_ub : ∀ᶠ h : ℝ in Filter.atTop,
      maxBallCount Λ h / ENNReal.ofReal (h ^ s) ≤ ENNReal.ofReal (C * Real.log h))
    (h_lb : 0 < Filter.limsup
      (fun h : ℝ ↦ ENNReal.ofReal (Real.log h) * (maxBallCount Λ h / ENNReal.ofReal (h ^ s)))
      Filter.atTop) :
    beurlingDim Λ = ENNReal.ofReal s := by
  refine beurlingDim_eq_of_le_mul_log_frequently hs0 ⟨max C 0, ?_⟩ ?_
  · filter_upwards [h_ub, Filter.eventually_gt_atTop (1 : ℝ)] with h h_le hh1
    have hh0 : 0 < h := zero_lt_one.trans hh1
    have hpows : 0 < h ^ s := Real.rpow_pos_of_pos hh0 s
    have hpows_enn : ENNReal.ofReal (h ^ s) ≠ 0 := (ENNReal.ofReal_pos.mpr hpows).ne'
    have hlog_nn : 0 ≤ Real.log h := (Real.log_pos hh1).le
    have h1 : maxBallCount Λ h ≤
        ENNReal.ofReal (max C 0 * Real.log h) * ENNReal.ofReal (h ^ s) := by
      have h_max : ENNReal.ofReal (C * Real.log h) ≤ ENNReal.ofReal (max C 0 * Real.log h) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_nn)
      exact (ENNReal.div_le_iff_le_mul (Or.inl hpows_enn) (Or.inl ENNReal.ofReal_ne_top)).mp
        (h_le.trans h_max)
    rwa [← ENNReal.ofReal_mul (mul_nonneg (le_max_right C 0) hlog_nn)] at h1
  · set L := Filter.limsup
      (fun h : ℝ ↦ ENNReal.ofReal (Real.log h) * (maxBallCount Λ h / ENNReal.ofReal (h ^ s)))
      Filter.atTop
    have hex_c : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < L := by
      rcases eq_or_ne L ⊤ with htop | hfin
      · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hpos_r : 0 < L.toReal := ENNReal.toReal_pos h_lb.ne' hfin
        refine ⟨L.toReal / 2, half_pos hpos_r, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos_r).mpr (half_lt_self hpos_r)
    obtain ⟨c, hc_pos, hc_lt⟩ := hex_c
    refine ⟨c, hc_pos, ?_⟩
    have h_freq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt
    refine h_freq.mp ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with h hh1 h_gt
    have hh0 : 0 < h := zero_lt_one.trans hh1
    have hlog_pos : 0 < Real.log h := Real.log_pos hh1
    have hpows_pos : 0 < h ^ s := Real.rpow_pos_of_pos hh0 s
    have hlog_ne0 : ENNReal.ofReal (Real.log h) ≠ 0 := (ENNReal.ofReal_pos.mpr hlog_pos).ne'
    have hpows_ne0 : ENNReal.ofReal (h ^ s) ≠ 0 := (ENNReal.ofReal_pos.mpr hpows_pos).ne'
    have h1 : ENNReal.ofReal (c / Real.log h) ≤ maxBallCount Λ h / ENNReal.ofReal (h ^ s) := by
      rw [ENNReal.ofReal_div_of_pos hlog_pos]
      exact (ENNReal.div_le_iff_le_mul (Or.inl hlog_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rw [mul_comm]; exact h_gt.le)
    have h2 : ENNReal.ofReal (c / Real.log h) * ENNReal.ofReal (h ^ s) ≤ maxBallCount Λ h :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpows_ne0) (Or.inl ENNReal.ofReal_ne_top)).mp h1
    rwa [← ENNReal.ofReal_mul (div_pos hc_pos hlog_pos).le] at h2

/-! ### 2. Prescribed Target Schedules and Stage-Limit Digit Word Sequences -/

/-- Stagewise target density `τ_k` (`k ≥ 1`) for prescribed upper density `ζ ∈ [0, +∞]`:
`ζ` for `0 < ζ < ∞`, `1 / log_m(k + 1)` for `ζ = 0`, and `log_m(k + 1)` for `ζ = ∞`. -/
def prescribedTarget (m : ℕ) (ζ : ℝ≥0∞) (k : ℕ) : ℝ :=
  if ζ = ⊤ then Real.logb (m : ℝ) ((k : ℝ) + 1)
  else if ζ = 0 then (Real.logb (m : ℝ) ((k : ℝ) + 1))⁻¹
  else ζ.toReal

lemma prescribedTarget_def (m : ℕ) (ζ : ℝ≥0∞) (k : ℕ) :
    prescribedTarget m ζ k =
      if ζ = ⊤ then Real.logb (m : ℝ) ((k : ℝ) + 1)
      else if ζ = 0 then (Real.logb (m : ℝ) ((k : ℝ) + 1))⁻¹
      else ζ.toReal := rfl

/-- Stagewise calibration tolerance `e_k = min(1, τ_k) / (k + 1)^2`. -/
def prescribedError (m : ℕ) (ζ : ℝ≥0∞) (k : ℕ) : ℝ :=
  min 1 (prescribedTarget m ζ k) / ((k : ℝ) + 1) ^ 2

lemma prescribedError_def (m : ℕ) (ζ : ℝ≥0∞) (k : ℕ) :
    prescribedError m ζ k = min 1 (prescribedTarget m ζ k) / ((k : ℝ) + 1) ^ 2 := rfl

theorem prescribedTarget_pos {m : ℕ} (hm2 : 2 ≤ m) (ζ : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) :
    0 < prescribedTarget m ζ k := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlog : 0 < Real.logb (m : ℝ) ((k : ℝ) + 1) := Real.logb_pos hm1 hk1
  rw [prescribedTarget_def]
  split_ifs with htop hzero
  · exact hlog
  · exact inv_pos.mpr hlog
  · exact ENNReal.toReal_pos hzero htop

theorem prescribedError_pos {m : ℕ} (hm2 : 2 ≤ m) (ζ : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) :
    0 < prescribedError m ζ k := by
  rw [prescribedError_def]
  exact div_pos (lt_min one_pos (prescribedTarget_pos hm2 ζ hk)) (by positivity)

/-- Increasing digit word sequence `J_n = {w ∈ Ω^n : ∃ k, n ≤ γ_k ∧ T_n(w) ∈ F_k}` generated by
nested digit-truncation closed finite numerical sets `F_k ⊆ Γ_{γ_k}`. -/
def wordSeqFromStages (q : ℕ) {m : ℕ} (l : Fin m → ℕ) (γ_seq : ℕ → ℕ) (F_seq : ℕ → Finset ℕ)
    (n : ℕ) : Set (DigitWord m n) :=
  {w | ∃ k : ℕ, n ≤ γ_seq k ∧ wordEval q l w ∈ F_seq k}

lemma wordSeqFromStages_def (q : ℕ) {m : ℕ} (l : Fin m → ℕ) (γ_seq : ℕ → ℕ)
    (F_seq : ℕ → Finset ℕ) (n : ℕ) :
    wordSeqFromStages q l γ_seq F_seq n =
      {w | ∃ k : ℕ, n ≤ γ_seq k ∧ wordEval q l w ∈ F_seq k} := rfl

@[simp, grind =] lemma mem_wordSeqFromStages_iff {q m : ℕ} {l : Fin m → ℕ}
    {γ_seq : ℕ → ℕ} {F_seq : ℕ → Finset ℕ} {n : ℕ} {w : DigitWord m n} :
    w ∈ wordSeqFromStages q l γ_seq F_seq n ↔
      ∃ k : ℕ, n ≤ γ_seq k ∧ wordEval q l w ∈ F_seq k := Iff.rfl

/-- Predicate recording that `(γ_seq, α_seq, β_seq, S_seq, F_seq)` is a sequence of finite-stage
calibrated sets with target schedule `prescribedTarget m ζ` and tolerances `prescribedError m ζ`.
Both the standalone density theorem and the interleaved spectral-density construction satisfy this
interface directly via `eventually_finite_stage_calibration`. -/
def IsCalibratedStageSeq (q m : ℕ) (l : Fin m → ℕ) (s : ℝ) (ζ : ℝ≥0∞)
    (γ_seq α_seq β_seq : ℕ → ℕ) (S_seq F_seq : ℕ → Finset ℕ) : Prop :=
  2 ≤ γ_seq 0 ∧ 0 ∈ F_seq 0 ∧ IsDigitTruncClosed q l (γ_seq 0) (F_seq 0) ∧
  ∀ k : ℕ,
    γ_seq k + 3 < α_seq k ∧ α_seq k < β_seq k ∧ β_seq k < γ_seq (k + 1) ∧
    S_seq k ⊆ fullDigitFinset q l (β_seq k) ∧
    F_seq (k + 1) =
      (S_seq k ×ˢ fullDigitFinset q l (γ_seq (k + 1) - β_seq k)).image
        (fun p ↦ p.1 + q ^ β_seq k * p.2) ∧
    F_seq k ⊆ F_seq (k + 1) ∧
    IsDigitTruncClosed q l (γ_seq (k + 1)) (F_seq (k + 1)) ∧
    (∀ x ∈ F_seq (k + 1), x % q ^ α_seq k ∈ F_seq k) ∧
    ((F_seq (k + 1)).card : ℝ) ≤
      prescribedTarget m ζ (k + 1) * (q : ℝ) ^ (s * (γ_seq (k + 1) : ℝ)) ∧
    prescribedTarget m ζ (k + 1) - prescribedError m ζ (k + 1) ≤
      sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (F_seq (k + 1) : Set ℕ)) h /
        h ^ s) '' Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) ∧
    (∀ h ∈ Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1)),
      maxBallCountReal (((↑) : ℕ → ℝ) '' (F_seq (k + 1) : Set ℕ)) h / h ^ s ≤
        max (((F_seq k).card : ℝ) / ((q : ℝ) ^ γ_seq k) ^ s) (prescribedTarget m ζ (k + 1)) +
          prescribedError m ζ (k + 1))

lemma isCalibratedStageSeq_def (q m : ℕ) (l : Fin m → ℕ) (s : ℝ) (ζ : ℝ≥0∞)
    (γ_seq α_seq β_seq : ℕ → ℕ) (S_seq F_seq : ℕ → Finset ℕ) :
    IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq =
      (2 ≤ γ_seq 0 ∧ 0 ∈ F_seq 0 ∧ IsDigitTruncClosed q l (γ_seq 0) (F_seq 0) ∧
      ∀ k : ℕ,
        γ_seq k + 3 < α_seq k ∧ α_seq k < β_seq k ∧ β_seq k < γ_seq (k + 1) ∧
        S_seq k ⊆ fullDigitFinset q l (β_seq k) ∧
        F_seq (k + 1) =
          (S_seq k ×ˢ fullDigitFinset q l (γ_seq (k + 1) - β_seq k)).image
            (fun p ↦ p.1 + q ^ β_seq k * p.2) ∧
        F_seq k ⊆ F_seq (k + 1) ∧
        IsDigitTruncClosed q l (γ_seq (k + 1)) (F_seq (k + 1)) ∧
        (∀ x ∈ F_seq (k + 1), x % q ^ α_seq k ∈ F_seq k) ∧
        ((F_seq (k + 1)).card : ℝ) ≤
          prescribedTarget m ζ (k + 1) * (q : ℝ) ^ (s * (γ_seq (k + 1) : ℝ)) ∧
        prescribedTarget m ζ (k + 1) - prescribedError m ζ (k + 1) ≤
          sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (F_seq (k + 1) : Set ℕ)) h /
            h ^ s) '' Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) ∧
        (∀ h ∈ Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1)),
          maxBallCountReal (((↑) : ℕ → ℝ) '' (F_seq (k + 1) : Set ℕ)) h / h ^ s ≤
            max (((F_seq k).card : ℝ) / ((q : ℝ) ^ γ_seq k) ^ s) (prescribedTarget m ζ (k + 1)) +
              prescribedError m ζ (k + 1))) := rfl

namespace IsCalibratedStageSeq

section Structural

variable {q m : ℕ} {l : Fin m → ℕ} {s : ℝ} {ζ : ℝ≥0∞}
  {γ_seq α_seq β_seq : ℕ → ℕ} {S_seq F_seq : ℕ → Finset ℕ}

theorem strictMono_γ
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) :
    StrictMono γ_seq :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hk := hCal.2.2.2 k
    omega

theorem le_γ (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) (n : ℕ) :
    n ≤ γ_seq n :=
  hCal.strictMono_γ.id_le n

theorem isDigitTruncClosed_stage
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) (k : ℕ) :
    IsDigitTruncClosed q l (γ_seq k) (F_seq k) := by
  cases k with
  | zero => exact hCal.2.2.1
  | succ k => exact (hCal.2.2.2 k).2.2.2.2.2.2.1

theorem zero_mem_stage
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) (k : ℕ) :
    0 ∈ F_seq k := by
  induction k with
  | zero => exact hCal.2.1
  | succ k ih => exact (hCal.2.2.2 k).2.2.2.2.2.1 ih

theorem mono_stage (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : F_seq k₁ ⊆ F_seq k₂ :=
  Nat.le_induction (fun _ hx ↦ hx) (fun j _ ih _ hx ↦ (hCal.2.2.2 j).2.2.2.2.2.1 (ih hx)) k₂ hk

theorem mod_pow_mem_of_le (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∀ x ∈ F_seq k₂, x % q ^ γ_seq k₁ ∈ F_seq k₁ := by
  have hq2 := hl.two_le_q
  induction k₂, hk using Nat.le_induction with
  | base =>
    intro x hx
    obtain ⟨w, hw⟩ :=
      (mem_fullDigitFinset_iff q l (γ_seq k₁) x).mp ((hCal.isDigitTruncClosed_stage k₁).1 hx)
    have hlt_x : x < q ^ γ_seq k₁ := hw ▸ wordEval_lt_pow hq2 hl.2.2.2.2 w
    rwa [Nat.mod_eq_of_lt hlt_x]
  | succ k' hk' ih =>
    intro x hx
    have hp := hCal.2.2.2 k'
    have hx' : x % q ^ α_seq k' ∈ F_seq k' := hp.2.2.2.2.2.2.2.1 x hx
    have hγ_le_α : γ_seq k₁ ≤ α_seq k' :=
      (hCal.strictMono_γ.monotone hk').trans (by have := hp.1; omega)
    rw [← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow q hγ_le_α)]
    exact ih _ hx'

theorem mem_wordSeqFromStages_iff_of_le (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq)
    {n k : ℕ} (hn : n ≤ γ_seq k) (w : DigitWord m n) :
    w ∈ wordSeqFromStages q l γ_seq F_seq n ↔ wordEval q l w ∈ F_seq k := by
  have hq2 := hl.two_le_q
  constructor
  · rintro ⟨k', _, hw'⟩
    rcases le_total k k' with hle | hge
    · have h_mod := hCal.mod_pow_mem_of_le hl hle (wordEval q l w) hw'
      have hlt : wordEval q l w < q ^ γ_seq k :=
        (wordEval_lt_pow hq2 hl.2.2.2.2 w).trans_le (Nat.pow_le_pow_right (by omega) hn)
      rwa [Nat.mod_eq_of_lt hlt] at h_mod
    · exact hCal.mono_stage hge hw'
  · exact fun hw ↦ ⟨k, hn, hw⟩

theorem isIncreasingWordSeq (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) :
    let _ := hl.neZero_m
    IsIncreasingWordSeq m (wordSeqFromStages q l γ_seq F_seq) := by
  let _ := hl.neZero_m
  have hl0 := hl.l_zero
  refine ⟨?_, fun n ↦ ?_, fun n w hw ↦ ?_, fun n w hw ↦ ?_⟩
  · ext w
    simp only [Set.mem_singleton_iff]
    have heq : w = emptyWord m := Subsingleton.elim w (emptyWord m)
    refine ⟨fun _ ↦ heq, fun _ ↦ (hCal.mem_wordSeqFromStages_iff_of_le hl (hCal.le_γ 0) w).mpr ?_⟩
    rw [heq, wordEval_empty]
    exact hCal.zero_mem_stage 0
  · refine (hCal.mem_wordSeqFromStages_iff_of_le hl (hCal.le_γ n) _).mpr ?_
    rw [wordEval_zeroWord q m n l hl0]
    exact hCal.zero_mem_stage n
  · obtain ⟨k, hk, hw'⟩ := hw
    have hk1 : n + 1 ≤ γ_seq (k + 1) := by
      have := (hCal.2.2.2 k).1; have := (hCal.2.2.2 k).2.1; have := (hCal.2.2.2 k).2.2.1; omega
    refine (hCal.mem_wordSeqFromStages_iff_of_le hl hk1 _).mpr ?_
    rw [wordEval_padZeroWord q l hl0 1 w]
    exact (hCal.2.2.2 k).2.2.2.2.2.1 hw'
  · intro h_not
    apply hw
    obtain ⟨k, hk1, h_app⟩ := h_not
    have hk : n ≤ γ_seq k := by omega
    refine (hCal.mem_wordSeqFromStages_iff_of_le hl hk _).mpr ?_
    rwa [wordEval_padZeroWord q l hl0 1 w] at h_app

theorem isPrefixClosedWordSeq (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) :
    IsPrefixClosedWordSeq m (wordSeqFromStages q l γ_seq F_seq) := by
  have hq2 := hl.two_le_q
  intro n w ⟨k, hk1, hw'⟩
  have hk : n ≤ γ_seq k := by omega
  refine (hCal.mem_wordSeqFromStages_iff_of_le hl hk _).mpr ?_
  have h_mod := ((isDigitTruncClosed_iff_mod_pow hl (F_seq k)).mp
    (hCal.isDigitTruncClosed_stage k)).2 (wordEval q l w) hw' n hk
  rwa [wordEval_mod_pow (Nat.le_succ n) hq2 hl.2.2.2.2 w] at h_mod

/-- Zero-block extension identity `J_n = J_{γ_k} 0^{n - γ_k}` for every intermediate length
`γ_k ≤ n ≤ α_k` (covering both `n = α_k` and interleaved spectral stages `n = m_k`). -/
theorem mem_wordSeqFromStages_zeroPad_iff (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq)
    {k n : ℕ} (h1 : γ_seq k ≤ n) (h2 : n ≤ α_seq k) (w : DigitWord m n) :
    let _ := hl.neZero_m
    w ∈ wordSeqFromStages q l γ_seq F_seq n ↔
      prefixWord h1 w ∈ wordSeqFromStages q l γ_seq F_seq (γ_seq k) ∧
        suffixWord h1 w = zeroWord m (n - γ_seq k) := by
  let _ := hl.neZero_m
  have hl0 := hl.l_zero
  have hq2 := hl.two_le_q
  have hp := hCal.2.2.2 k
  have hn_le : n ≤ γ_seq (k + 1) := by have := hp.2.1; have := hp.2.2.1; omega
  rw [hCal.mem_wordSeqFromStages_iff_of_le hl hn_le w,
    hCal.mem_wordSeqFromStages_iff_of_le hl le_rfl (prefixWord h1 w)]
  have hlt_α : wordEval q l w < q ^ α_seq k :=
    (wordEval_lt_pow hq2 hl.2.2.2.2 w).trans_le (Nat.pow_le_pow_right (by omega) h2)
  constructor
  · intro hwF
    have hwFk : wordEval q l w ∈ F_seq k := by
      have hm := hp.2.2.2.2.2.2.2.1 (wordEval q l w) hwF
      rwa [Nat.mod_eq_of_lt hlt_α] at hm
    obtain ⟨u, hu⟩ :=
      (mem_fullDigitFinset_iff q l (γ_seq k) _).mp ((hCal.isDigitTruncClosed_stage k).1 hwFk)
    have hlt_γ : wordEval q l w < q ^ γ_seq k := hu ▸ wordEval_lt_pow hq2 hl.2.2.2.2 u
    have hdiv : wordEval q l (suffixWord h1 w) = 0 := by
      rw [← wordEval_div_pow h1 hq2 hl.2.2.2.2 w, Nat.div_eq_of_lt hlt_γ]
    have hsuf : suffixWord h1 w = zeroWord m (n - γ_seq k) :=
      wordEval_injective hq2 hl.2.2.1 hl.2.2.2.2
        (hdiv.trans (wordEval_zeroWord q m (n - γ_seq k) l hl0).symm)
    have hmod : wordEval q l (prefixWord h1 w) = wordEval q l w := by
      rw [← wordEval_mod_pow h1 hq2 hl.2.2.2.2 w, Nat.mod_eq_of_lt hlt_γ]
    exact ⟨hmod ▸ hwFk, hsuf⟩
  · rintro ⟨hpre, hsuf⟩
    have hsplit : wordEval q l w = wordEval q l (prefixWord h1 w) := by
      rw [wordEval_split q h1 l w, hsuf,
        wordEval_zeroWord q m (n - γ_seq k) l hl0, mul_zero, add_zero]
    rw [hsplit]
    exact hp.2.2.2.2.2.1 hpre

/-- Unrestricted-tail identity `J_{γ_{k+1}} = J_{β_k} Ω^{γ_{k+1} - β_k}`. -/
theorem mem_wordSeqFromStages_unrestrictedTail_iff (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) (k : ℕ)
    (w : DigitWord m (γ_seq (k + 1))) :
    w ∈ wordSeqFromStages q l γ_seq F_seq (γ_seq (k + 1)) ↔
      prefixWord (hCal.2.2.2 k).2.2.1.le w ∈ wordSeqFromStages q l γ_seq F_seq (β_seq k) := by
  let _ := hl.neZero_m
  have hq2 := hl.two_le_q
  have hp := hCal.2.2.2 k
  have hβγ : β_seq k ≤ γ_seq (k + 1) := hp.2.2.1.le
  rw [hCal.mem_wordSeqFromStages_iff_of_le hl le_rfl w,
    hCal.mem_wordSeqFromStages_iff_of_le hl hβγ (prefixWord hβγ w), hp.2.2.2.2.1]
  have h0_mem : 0 ∈ fullDigitFinset q l (γ_seq (k + 1) - β_seq k) :=
    zero_mem_fullDigitFinset q l hl.l_zero _
  have hpre_lt : wordEval q l (prefixWord hβγ w) < q ^ β_seq k :=
    wordEval_lt_pow hq2 hl.2.2.2.2 _
  constructor
  · intro hw
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hw
    have ha_lt : a < q ^ β_seq k := by
      obtain ⟨u, rfl⟩ := (mem_fullDigitFinset_iff q l (β_seq k) a).mp
        (hp.2.2.2.1 (Finset.mem_product.mp hab).1)
      exact wordEval_lt_pow hq2 hl.2.2.2.2 u
    have hm := congrArg (· % q ^ β_seq k) heq
    dsimp only at hm
    rw [add_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt,
      wordEval_mod_pow hβγ hq2 hl.2.2.2.2 w] at hm
    exact Finset.mem_image.mpr ⟨(a, 0), Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hab).1, h0_mem⟩, by simp [hm]⟩
  · intro hpre
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hpre
    have ha_lt : a < q ^ β_seq k := by
      obtain ⟨u, rfl⟩ := (mem_fullDigitFinset_iff q l (β_seq k) a).mp
        (hp.2.2.2.1 (Finset.mem_product.mp hab).1)
      exact wordEval_lt_pow hq2 hl.2.2.2.2 u
    have hm := congrArg (· % q ^ β_seq k) heq
    dsimp only at hm
    rw [add_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt,
      Nat.mod_eq_of_lt hpre_lt] at hm
    have hsuf_mem : wordEval q l (suffixWord hβγ w) ∈
        fullDigitFinset q l (γ_seq (k + 1) - β_seq k) :=
      (mem_fullDigitFinset_iff q l _ _).mpr ⟨suffixWord hβγ w, rfl⟩
    refine Finset.mem_image.mpr ⟨(a, wordEval q l (suffixWord hβγ w)),
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab).1, hsuf_mem⟩, ?_⟩
    dsimp only
    rw [hm, ← wordEval_split q hβγ l w]

theorem wordSpectrum_eq_iUnion
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) :
    wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq) =
      ⋃ k : ℕ, ((↑) : ℕ → ℝ) '' (F_seq k : Set ℕ) := by
  ext x
  simp only [wordSpectrum_def, wordSpectrumNat_def, mem_wordSeqFromStages_iff,
    Set.mem_image, Set.mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨n, w, ⟨k, _, hwF⟩, rfl⟩, rfl⟩
    exact ⟨k, wordEval q l w, hwF, rfl⟩
  · rintro ⟨k, y, hyF, rfl⟩
    obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l (γ_seq k) y).mp
      ((hCal.isDigitTruncClosed_stage k).1 hyF)
    exact ⟨wordEval q l w, ⟨γ_seq k, w, ⟨k, le_rfl, hyF⟩, rfl⟩, rfl⟩

/-- Localization of interval counts across stages: for `0 < h ≤ q^{γ_k}`, later stages do not
alter the maximal interval count (`M_{Λ(J)}(h) = M_{F_k}(h)`). -/
theorem maxBallCount_eq (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq)
    (k : ℕ) {h : ℝ} (_hh : 0 < h) (hh_le : h ≤ (q : ℝ) ^ γ_seq k) :
    maxBallCount (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h =
      maxBallCount (((↑) : ℕ → ℝ) '' (F_seq k : Set ℕ)) h := by
  classical
  let _ := hl.neZero_m
  have hq2 := hl.two_le_q
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  let Jseq := wordSeqFromStages q l γ_seq F_seq
  have h_sub_F : ((↑) : ℕ → ℝ) '' (F_seq k : Set ℕ) ⊆ wordSpectrum q l Jseq := by
    rw [hCal.wordSpectrum_eq_iUnion]
    exact Set.subset_iUnion (fun i ↦ ((↑) : ℕ → ℝ) '' (F_seq i : Set ℕ)) k
  refine le_antisymm ?_ (maxBallCount_mono h_sub_F h)
  refine iSup_le fun x ↦ ?_
  change ((wordSpectrum q l Jseq ∩ openIntervalBall x h).encard : ℝ≥0∞) ≤ _
  rcases Set.eq_empty_or_nonempty (wordSpectrum q l Jseq ∩ openIntervalBall x h) with
    hempty | hne
  · rw [hempty]; simp
  obtain ⟨y0r, hy0⟩ := hne
  have hy0_un : y0r ∈ ⋃ i : ℕ, ((↑) : ℕ → ℝ) '' (F_seq i : Set ℕ) :=
    hCal.wordSpectrum_eq_iUnion ▸ hy0.1
  obtain ⟨K0, y0, hy0', rfl⟩ := Set.mem_iUnion.mp hy0_un
  let K_base := max k K0
  have hy0_base : y0 ∈ F_seq K_base := hCal.mono_stage (le_max_right k K0) hy0'
  have h_zero_gap : ∀ j : ℕ, ∀ y ∈ F_seq (j + 1), y % q ^ α_seq j < q ^ γ_seq j := by
    intro j y hy
    have hy_F := (hCal.2.2.2 j).2.2.2.2.2.2.2.1 y hy
    obtain ⟨w, hw⟩ := (mem_fullDigitFinset_iff q l (γ_seq j) _).mp
      ((hCal.isDigitTruncClosed_stage j).1 hy_F)
    exact hw ▸ wordEval_lt_pow hq2 hl.2.2.2.2 w
  have h_div_eq_all : ∀ K' : ℕ, k ≤ K' → ∀ a b : ℕ, a ∈ F_seq K' → b ∈ F_seq K' →
      |(a : ℝ) - (b : ℝ)| < 2 * h → a / q ^ γ_seq k = b / q ^ γ_seq k := by
    intro K' hkK'
    induction K', hkK' using Nat.le_induction with
    | base =>
      intro a b ha hb _
      obtain ⟨wa, hwa⟩ := (mem_fullDigitFinset_iff q l (γ_seq k) _).mp
        ((hCal.isDigitTruncClosed_stage k).1 ha)
      obtain ⟨wb, hwb⟩ := (mem_fullDigitFinset_iff q l (γ_seq k) _).mp
        ((hCal.isDigitTruncClosed_stage k).1 hb)
      rw [Nat.div_eq_of_lt (hwa ▸ wordEval_lt_pow hq2 hl.2.2.2.2 wa),
        Nat.div_eq_of_lt (hwb ▸ wordEval_lt_pow hq2 hl.2.2.2.2 wb)]
    | succ j hj ih =>
      intro a b ha hb hdist
      have hpj := hCal.2.2.2 j
      have h_div_j : a / q ^ γ_seq j = b / q ^ γ_seq j := by
        by_contra hne_div
        have h_ne_α : a / q ^ α_seq j ≠ b / q ^ α_seq j := by
          intro heq_α
          apply hne_div
          have h1 := h_zero_gap j a ha
          have h2 := h_zero_gap j b hb
          obtain ⟨t, ht⟩ : q ^ γ_seq j ∣ q ^ α_seq j :=
            Nat.pow_dvd_pow q (by have := hpj.1; omega)
          have hqγ_pos : 0 < q ^ γ_seq j := pow_pos (by omega) _
          have h_calc : ∀ z : ℕ, z % q ^ α_seq j < q ^ γ_seq j →
              z / q ^ γ_seq j = t * (z / q ^ α_seq j) := by
            intro z hz
            have hz_eq : z = z % q ^ α_seq j + (q ^ γ_seq j * t) * (z / q ^ α_seq j) := by
              rw [← ht]; have := Nat.div_add_mod z (q ^ α_seq j); omega
            conv_lhs => rw [hz_eq, mul_assoc, add_comm, Nat.mul_add_div hqγ_pos,
              Nat.div_eq_of_lt hz, add_zero]
          rw [h_calc a h1, h_calc b h2, heq_α]
        obtain ⟨wu, hwu⟩ := (mem_fullDigitFinset_iff q l (γ_seq (j + 1)) _).mp
          ((hCal.isDigitTruncClosed_stage (j + 1)).1 ha)
        obtain ⟨wv, hwv⟩ := (mem_fullDigitFinset_iff q l (γ_seq (j + 1)) _).mp
          ((hCal.isDigitTruncClosed_stage (j + 1)).1 hb)
        have hα_le : α_seq j ≤ γ_seq (j + 1) := (hpj.2.1.trans hpj.2.2.1).le
        have hne_s : suffixWord hα_le wu ≠ suffixWord hα_le wv := by
          intro hs
          apply h_ne_α
          rw [← hwu, ← hwv, wordEval_div_pow hα_le hq2 hl.2.2.2.2 wu,
            wordEval_div_pow hα_le hq2 hl.2.2.2.2 wv, hs]
        have hex_diff : ∃ i : Fin (γ_seq (j + 1)), wu i ≠ wv i ∧ α_seq j ≤ i.1 := by
          by_contra hall
          push Not at hall
          apply hne_s
          ext i
          by_contra hne_i
          have hlt := hall ⟨α_seq j + i.1, by omega⟩
          have hne_at : wu ⟨α_seq j + i.1, by omega⟩ ≠ wv ⟨α_seq j + i.1, by omega⟩ :=
            fun h_eq ↦ hne_i (congrArg Fin.val h_eq)
          exact absurd (by simp : α_seq j ≤ (⟨α_seq j + i.1, by omega⟩ : Fin _).1)
            (hlt hne_at).not_ge
        let Sdiff : Finset (Fin (γ_seq (j + 1))) := Finset.univ.filter (fun i ↦ wu i ≠ wv i)
        obtain ⟨i0, hi0_ne, hi0_ge⟩ := hex_diff
        obtain ⟨p, hpS, hpmax⟩ := Sdiff.exists_max_image id
          ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_ne⟩⟩
        have hp_ge : α_seq j ≤ p.1 :=
          hi0_ge.trans (hpmax i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_ne⟩))
        have hpne : wu p ≠ wv p := (Finset.mem_filter.mp hpS).2
        have hagree : ∀ i : Fin (γ_seq (j + 1)), p < i → wu i = wv i := fun i hi ↦ by
          by_contra hne_i
          exact (hpmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩)).not_gt hi
        have hsep : (q : ℝ) ^ p.1 + (q : ℝ) - 2 ≤
            ((q - 1 : ℕ) : ℝ) * |(wordEval q l wu : ℝ) - (wordEval q l wv : ℝ)| := by
          have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
          have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
          have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ p.1 := one_le_pow₀ (by linarith)
          rcases lt_or_gt_of_ne hpne with hlt | hgt
          · have hb' := wordEval_sub_ge_of_lt_aux hq2 hl.2.2.1 hl.2.2.2.2 hlt
              (fun i hi ↦ (hagree i hi).symm)
            have hdiff_nn : 0 ≤ (wordEval q l wv : ℝ) - (wordEval q l wu : ℝ) := by
              by_contra! hneg
              linarith [mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le]
            rwa [abs_sub_comm, abs_of_nonneg hdiff_nn]
          · have hb' := wordEval_sub_ge_of_lt_aux hq2 hl.2.2.1 hl.2.2.2.2 hgt hagree
            have hdiff_nn : 0 ≤ (wordEval q l wu : ℝ) - (wordEval q l wv : ℝ) := by
              by_contra! hneg
              linarith [mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le]
            rwa [abs_of_nonneg hdiff_nn]
        have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
        have h_pow_le : (q : ℝ) ^ α_seq j ≤ (q : ℝ) ^ p.1 := pow_le_pow_right₀ hq1.le hp_ge
        have h_dist_lt : |(wordEval q l wu : ℝ) - (wordEval q l wv : ℝ)| < 2 * h := by
          rwa [hwu, hwv]
        have h_2h_le : 2 * h ≤ 2 * (q : ℝ) ^ γ_seq j := by
          have := pow_le_pow_right₀ hq1.le (hCal.strictMono_γ.monotone hj)
          linarith
        have h_q_sep : 2 * ((q : ℝ) - 1) * (q : ℝ) ^ γ_seq j < (q : ℝ) ^ α_seq j := by
          have h_pow3 : (q : ℝ) ^ (3 + γ_seq j) ≤ (q : ℝ) ^ α_seq j :=
            pow_le_pow_right₀ hq1.le (by have := hpj.1; omega)
          rw [pow_add] at h_pow3
          have h_q_3 : 2 * ((q : ℝ) - 1) < (q : ℝ) ^ 3 := by
            have hsq : 0 ≤ ((q : ℝ) - 2) * ((q : ℝ) ^ 2 + 2 * (q : ℝ) + 2) :=
              mul_nonneg (by linarith) (by positivity)
            linarith
          exact (mul_lt_mul_of_pos_right h_q_3 (pow_pos (by linarith) _)).trans_le h_pow3
        rw [hq_cast] at hsep
        have h_rhs_lt : ((q : ℝ) - 1) * |(wordEval q l wu : ℝ) - (wordEval q l wv : ℝ)| <
            2 * ((q : ℝ) - 1) * (q : ℝ) ^ γ_seq j := by
          have := mul_lt_mul_of_pos_left (h_dist_lt.trans_le h_2h_le)
            (by linarith : 0 < (q : ℝ) - 1)
          linarith
        linarith
      have ha_rem : a % q ^ γ_seq j ∈ F_seq j :=
        hCal.mod_pow_mem_of_le hl (Nat.le_succ j) a ha
      have hb_rem : b % q ^ γ_seq j ∈ F_seq j :=
        hCal.mod_pow_mem_of_le hl (Nat.le_succ j) b hb
      have h_rem_dist : |((a % q ^ γ_seq j : ℕ) : ℝ) - ((b % q ^ γ_seq j : ℕ) : ℝ)| < 2 * h := by
        have ha_eq := Nat.div_add_mod a (q ^ γ_seq j)
        have hb_eq := Nat.div_add_mod b (q ^ γ_seq j)
        have h_sub_nat : (a : ℝ) - (b : ℝ) =
            ((a % q ^ γ_seq j : ℕ) : ℝ) - ((b % q ^ γ_seq j : ℕ) : ℝ) := by
          have h1 : (a : ℝ) = (q ^ γ_seq j : ℝ) * (a / q ^ γ_seq j : ℕ) +
              ((a % q ^ γ_seq j : ℕ) : ℝ) := by exact_mod_cast ha_eq.symm
          have h2 : (b : ℝ) = (q ^ γ_seq j : ℝ) * (b / q ^ γ_seq j : ℕ) +
              ((b % q ^ γ_seq j : ℕ) : ℝ) := by exact_mod_cast hb_eq.symm
          rw [h1, h2, h_div_j]
          ring
        rwa [← h_sub_nat]
      have ih_rem := ih (a % q ^ γ_seq j) (b % q ^ γ_seq j) ha_rem hb_rem h_rem_dist
      obtain ⟨t, ht⟩ : q ^ γ_seq k ∣ q ^ γ_seq j :=
        Nat.pow_dvd_pow q (hCal.strictMono_γ.monotone hj)
      have hqγk_pos : 0 < q ^ γ_seq k := pow_pos (by omega) _
      have h_step : ∀ z : ℕ,
          z / q ^ γ_seq k = t * (z / q ^ γ_seq j) + z % q ^ γ_seq j / q ^ γ_seq k := by
        intro z
        have hz_eq : z = (q ^ γ_seq k * t) * (z / q ^ γ_seq j) + z % q ^ γ_seq j := by
          rw [← ht, Nat.div_add_mod]
        conv_lhs => rw [hz_eq, mul_assoc, Nat.mul_add_div hqγk_pos]
      rw [h_step a, h_step b, h_div_j, ih_rem]
  have h_same_div : ∀ r ∈ wordSpectrum q l Jseq ∩ openIntervalBall x h,
      ∃ y ∈ F_seq k, (r : ℝ) = ((y + y0 / q ^ γ_seq k * q ^ γ_seq k : ℕ) : ℝ) := by
    intro r hr
    have hr_un : r ∈ ⋃ i : ℕ, ((↑) : ℕ → ℝ) '' (F_seq i : Set ℕ) :=
      hCal.wordSpectrum_eq_iUnion ▸ hr.1
    obtain ⟨K1, y1, hy', rfl⟩ := Set.mem_iUnion.mp hr_un
    let K := max K_base K1
    have hkK : k ≤ K := (le_max_left k K0).trans (le_max_left _ _)
    have hy_K : y1 ∈ F_seq K := hCal.mono_stage (le_max_right _ _) hy'
    have hy0_K : y0 ∈ F_seq K := hCal.mono_stage (le_max_left _ _) hy0_base
    have h_div_eq : y1 / q ^ γ_seq k = y0 / q ^ γ_seq k := by
      refine h_div_eq_all K hkK _ _ hy_K hy0_K ?_
      have h1 := mem_openIntervalBall_iff.mp hr.2
      have h2 := mem_openIntervalBall_iff.mp hy0.2
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine ⟨y1 % q ^ γ_seq k, hCal.mod_pow_mem_of_le hl hkK _ hy_K, ?_⟩
    have h_dm := Nat.div_add_mod y1 (q ^ γ_seq k)
    rw [h_div_eq] at h_dm
    have h_nat : y1 = y1 % q ^ γ_seq k + y0 / q ^ γ_seq k * q ^ γ_seq k := by linarith
    exact_mod_cast h_nat
  let v : ℝ := ((y0 / q ^ γ_seq k * q ^ γ_seq k : ℕ) : ℝ)
  let f_shift : ℝ → ℝ := fun r ↦ r - v
  have hinj : Set.InjOn f_shift (wordSpectrum q l Jseq ∩ openIntervalBall x h) :=
    fun _ _ _ _ hab ↦ sub_left_inj.mp hab
  have himg_sub : f_shift '' (wordSpectrum q l Jseq ∩ openIntervalBall x h) ⊆
      (((↑) : ℕ → ℝ) '' (F_seq k : Set ℕ)) ∩ openIntervalBall (x - v) h := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨y, hyF, hy_eq⟩ := h_same_div r hr
    have h_sub_val : f_shift r = (y : ℝ) := by
      dsimp [f_shift, v]; rw [hy_eq]; push_cast; ring
    rw [h_sub_val]
    refine ⟨⟨y, hyF, rfl⟩, ?_⟩
    have hxball := mem_openIntervalBall_iff.mp hr.2
    rw [mem_openIntervalBall_iff, ← h_sub_val]
    dsimp [f_shift]
    exact ⟨by linarith, by linarith⟩
  have hcard_le : (wordSpectrum q l Jseq ∩ openIntervalBall x h).encard ≤
      ((((↑) : ℕ → ℝ) '' (F_seq k : Set ℕ)) ∩ openIntervalBall (x - v) h).encard :=
    hinj.encard_image.symm.trans_le (Set.encard_mono himg_sub)
  exact (ENat.toENNReal_mono hcard_le).trans
    (encard_inter_openIntervalBall_le_maxBallCount _ (x - v) h)

end Structural

section Asymptotics

variable {q m : ℕ} {l : Fin m → ℕ} {s : ℝ} {ζ : ℝ≥0∞}
  {γ_seq α_seq β_seq : ℕ → ℕ} {S_seq F_seq : ℕ → Finset ℕ}

theorem stage_sSup_bounds (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq)
    {k : ℕ} (hk : 1 ≤ k) :
    prescribedTarget m ζ (k + 1) - prescribedError m ζ (k + 1) ≤
      sSup ((fun h : ℝ ↦
        maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h / h ^ s) ''
          Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) ∧
    (∀ h ∈ Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1)),
      maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h / h ^ s ≤
        max (prescribedTarget m ζ k) (prescribedTarget m ζ (k + 1)) +
          prescribedError m ζ (k + 1)) := by
  have hq_pos : (0 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 0 < q)
  have hp := hCal.2.2.2 k
  have h_eq_fn : ∀ h ∈ Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1)),
      maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h / h ^ s =
        maxBallCountReal (((↑) : ℕ → ℝ) '' (F_seq (k + 1) : Set ℕ)) h / h ^ s := by
    intro h hh
    have hh_pos : 0 < h := lt_of_lt_of_le (pow_pos hq_pos _) hh.1
    rw [maxBallCountReal_def, maxBallCountReal_def, hCal.maxBallCount_eq hl (k + 1) hh_pos hh.2]
  have h_fk : ((F_seq k).card : ℝ) / ((q : ℝ) ^ γ_seq k) ^ s ≤ prescribedTarget m ζ k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hpk := (hCal.2.2.2 k').2.2.2.2.2.2.2.2.1
    have h_pow_eq : ((q : ℝ) ^ γ_seq (k' + 1)) ^ s = (q : ℝ) ^ (s * (γ_seq (k' + 1) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, mul_comm (γ_seq (k' + 1) : ℝ) s]
    rwa [h_pow_eq, div_le_iff₀ (Real.rpow_pos_of_pos hq_pos _)]
  constructor
  · have h_img_eq : ((fun h : ℝ ↦
        maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h / h ^ s) ''
          Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) =
        ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (F_seq (k + 1) : Set ℕ)) h / h ^ s) ''
          Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) := by
      ext y
      simp only [Set.mem_image]
      exact ⟨fun ⟨h, hh, hy⟩ ↦ ⟨h, hh, (h_eq_fn h hh).symm.trans hy⟩,
        fun ⟨h, hh, hy⟩ ↦ ⟨h, hh, (h_eq_fn h hh).trans hy⟩⟩
    rw [h_img_eq]
    exact hp.2.2.2.2.2.2.2.2.2.1
  · intro h hh
    rw [h_eq_fn h hh]
    refine (hp.2.2.2.2.2.2.2.2.2.2 h hh).trans ?_
    gcongr

private lemma maxBallCount_lt_top (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq)
    {h : ℝ} (hh : 0 < h) :
    maxBallCount (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h < ⊤ := by
  have hq1 : (1 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 1 < q)
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_ge_atTop h).exists
  have hk : h ≤ (q : ℝ) ^ γ_seq n := hn.trans (pow_le_pow_right₀ hq1.le (hCal.le_γ n))
  rw [hCal.maxBallCount_eq hl n hh hk]
  have hfin : (((↑) : ℕ → ℝ) '' (F_seq n : Set ℕ)).Finite :=
    Set.Finite.image _ (Finset.finite_toSet _)
  exact (maxBallCount_le_coe_ncard hfin h).trans_lt (ENNReal.natCast_lt_top _)

private lemma stage_cover (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq)
    (K1 : ℕ) {h : ℝ} (hh : (q : ℝ) ^ γ_seq K1 ≤ h) :
    ∃ k : ℕ, K1 ≤ k ∧ h ∈ Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1)) := by
  classical
  have hq1 : (1 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 1 < q)
  rcases eq_or_lt_of_le hh with rfl | h_lt
  · exact ⟨K1, le_rfl, le_rfl,
      pow_le_pow_right₀ hq1.le (hCal.strictMono_γ.monotone (Nat.le_succ K1))⟩
  have hex : ∃ n : ℕ, h ≤ (q : ℝ) ^ γ_seq n := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_ge_atTop h).exists
    exact ⟨n, hn.trans (pow_le_pow_right₀ hq1.le (hCal.le_γ n))⟩
  let n0 := Nat.find hex
  have hn0_gt : K1 < n0 := by
    by_contra! hle
    have h1 : (q : ℝ) ^ γ_seq n0 ≤ (q : ℝ) ^ γ_seq K1 :=
      pow_le_pow_right₀ hq1.le (hCal.strictMono_γ.monotone hle)
    exact absurd (Nat.find_spec hex) (not_le.mpr (h1.trans_lt h_lt))
  refine ⟨n0 - 1, by omega, ?_, ?_⟩
  · by_contra! hlt
    exact Nat.find_min hex (by omega : n0 - 1 < n0) hlt.le
  · have := Nat.find_spec hex
    rwa [show n0 - 1 + 1 = n0 by omega]

private lemma exists_radius_in_stage (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) (k : ℕ) :
    ∃ h_k ∈ Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1)),
      prescribedTarget m ζ (k + 1) - 2 * prescribedError m ζ (k + 1) <
        maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h_k / h_k ^ s := by
  have hm2 := hl.1
  have hq_pos : (0 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 1 < q)
  have h_le_Icc : (q : ℝ) ^ γ_seq k ≤ (q : ℝ) ^ γ_seq (k + 1) :=
    pow_le_pow_right₀ hq1.le (hCal.strictMono_γ.monotone (Nat.le_succ k))
  have h_nonempty := (Set.nonempty_Icc.mpr h_le_Icc).image
    (fun h : ℝ ↦ maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h / h ^ s)
  have h_img_eq : ((fun h : ℝ ↦
      maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h / h ^ s) ''
        Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) =
      ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (F_seq (k + 1) : Set ℕ)) h / h ^ s) ''
        Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) := by
    ext y
    simp only [Set.mem_image]
    constructor <;> rintro ⟨h, hh, rfl⟩
    · have hh_pos : 0 < h := lt_of_lt_of_le (pow_pos hq_pos _) hh.1
      exact ⟨h, hh, by rw [maxBallCountReal_def, maxBallCountReal_def,
        hCal.maxBallCount_eq hl (k + 1) hh_pos hh.2]⟩
    · have hh_pos : 0 < h := lt_of_lt_of_le (pow_pos hq_pos _) hh.1
      exact ⟨h, hh, by rw [maxBallCountReal_def, maxBallCountReal_def,
        hCal.maxBallCount_eq hl (k + 1) hh_pos hh.2]⟩
  have h_lb : prescribedTarget m ζ (k + 1) - prescribedError m ζ (k + 1) ≤
      sSup ((fun h : ℝ ↦
        maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h / h ^ s) ''
          Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) := by
    rw [h_img_eq]
    exact (hCal.2.2.2 k).2.2.2.2.2.2.2.2.2.1
  have h_lt : prescribedTarget m ζ (k + 1) - 2 * prescribedError m ζ (k + 1) <
      sSup ((fun h : ℝ ↦
        maxBallCountReal (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) h / h ^ s) ''
          Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) := by
    linarith [prescribedError_pos hm2 ζ (Nat.succ_pos k)]
  obtain ⟨_, ⟨h_k, hh_k, rfl⟩, hy⟩ := exists_lt_of_lt_csSup h_nonempty h_lt
  exact ⟨h_k, hh_k, hy⟩

/-- Every calibrated stage sequence realizes the prescribed upper `s`-Beurling density `ζ`. -/
theorem upperBeurlingDensity_eq (hl : IsNormalizedDigitMap q m l)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) :
    upperBeurlingDensity s (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) = ζ := by
  have hm2 := hl.1
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hq_pos : (0 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 1 < q)
  let Λ := wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)
  have ht_H : Filter.Tendsto (fun k : ℕ ↦ (q : ℝ) ^ γ_seq k) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq1).comp hCal.strictMono_γ.tendsto_atTop
  have ht_e : Filter.Tendsto (fun k : ℕ ↦ prescribedError m ζ (k + 1)) Filter.atTop (nhds 0) := by
    have h_sq : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (by
          have ht1 := Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
          exact ht1.atTop_mul_atTop₀ ht1 |>.congr fun k ↦ by dsimp; ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sq
      (fun k ↦ (prescribedError_pos hm2 ζ (Nat.succ_pos k)).le) fun k ↦ ?_
    rw [prescribedError_def]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  rcases eq_or_ne ζ ⊤ with rfl | hζ_top
  · rw [upperBeurlingDensity_def, eq_top_iff]
    refine le_of_forall_lt fun M hM ↦ ?_
    rcases eq_or_ne M ⊤ with rfl | hM_top
    · exact absurd hM (lt_irrefl ⊤)
    let M₀ : ℝ := max 1 (M.toReal + 1)
    have hM₀_gt : M < ENNReal.ofReal M₀ := by
      rw [← ENNReal.ofReal_toReal hM_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [le_max_right 1 (M.toReal + 1)])
    have ht_tau : Filter.Tendsto
        (fun k : ℕ ↦ prescribedTarget m ⊤ (k + 1) - 2 * prescribedError m ⊤ (k + 1))
        Filter.atTop Filter.atTop := by
      have h_log_top : Filter.Tendsto (fun k : ℕ ↦ Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1))
          Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.logb (m : ℝ) x) Filter.atTop Filter.atTop := by
          have heq : (fun x : ℝ ↦ Real.logb (m : ℝ) x) =
              fun x : ℝ ↦ (Real.log (m : ℝ))⁻¹ * Real.log x := by
            ext x; rw [Real.logb]; ring
          rw [heq]
          exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr (Real.log_pos hm1))
            Real.tendsto_log_atTop
        exact h1.comp (Filter.tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
      have h_e_le : ∀ k : ℕ, prescribedError m ⊤ (k + 1) ≤ 1 := fun k ↦ by
        rw [prescribedError_def]
        have h1 : min 1 (prescribedTarget m ⊤ (k + 1)) ≤ 1 := min_le_left _ _
        have h2 : 1 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
          nlinarith
        exact (div_le_one (by positivity)).mpr (h1.trans h2)
      refine Filter.tendsto_atTop_mono (fun k ↦ ?_)
        (Filter.tendsto_atTop_add_const_right _ (-2 : ℝ) h_log_top)
      have hτ : prescribedTarget m ⊤ (k + 1) = Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1) := rfl
      linarith [h_e_le k]
    have h_freq : ∃ᶠ h : ℝ in Filter.atTop,
        ENNReal.ofReal M₀ ≤ maxBallCount Λ h / ENNReal.ofReal (h ^ s) := by
      rw [Filter.frequently_atTop]
      intro B
      obtain ⟨k, hk_M, hk_B⟩ :=
        ((ht_tau.eventually_ge_atTop M₀).and (ht_H.eventually_ge_atTop (max B 1))).exists
      obtain ⟨h_k, hh_k, hh_lb⟩ := hCal.exists_radius_in_stage hl k
      have h_ge_B : B ≤ h_k := (le_max_left B 1).trans (hk_B.trans hh_k.1)
      have h_pos : 0 < h_k := zero_lt_one.trans_le ((le_max_right B 1).trans (hk_B.trans hh_k.1))
      have hM_fin := (hCal.maxBallCount_lt_top hl h_pos).ne
      have h_mul : M₀ * h_k ^ s ≤ maxBallCountReal Λ h_k :=
        (le_div_iff₀ (Real.rpow_pos_of_pos h_pos s)).mp (hk_M.trans hh_lb.le)
      have h_enn : ENNReal.ofReal M₀ * ENNReal.ofReal (h_k ^ s) ≤ maxBallCount Λ h_k := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact (ENNReal.ofReal_le_ofReal h_mul).trans_eq
          (by rw [maxBallCountReal_def, ENNReal.ofReal_toReal hM_fin])
      exact ⟨h_k, h_ge_B, (ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h_pos s)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr h_enn⟩
    exact hM₀_gt.trans_le (Filter.le_limsup_of_frequently_le h_freq)
  · rcases eq_or_ne ζ 0 with rfl | hζ_zero
    · rw [upperBeurlingDensity_def, ← le_zero_iff]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have ht_tau0 : Filter.Tendsto (prescribedTarget m 0) Filter.atTop (nhds 0) := by
        have h_log_top : Filter.Tendsto (fun k : ℕ ↦ Real.logb (m : ℝ) ((k : ℝ) + 1))
            Filter.atTop Filter.atTop := by
          have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.logb (m : ℝ) x) Filter.atTop Filter.atTop := by
            have heq : (fun x : ℝ ↦ Real.logb (m : ℝ) x) =
                fun x : ℝ ↦ (Real.log (m : ℝ))⁻¹ * Real.log x := by
              ext x; rw [Real.logb]; ring
            rw [heq]
            exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr (Real.log_pos hm1))
              Real.tendsto_log_atTop
          exact h1.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        exact (tendsto_inv_atTop_zero.comp h_log_top).congr fun k ↦ by
          simp [prescribedTarget]
      have ht_zero : Filter.Tendsto (fun k : ℕ ↦
          max (prescribedTarget m 0 k) (prescribedTarget m 0 (k + 1)) +
            prescribedError m 0 (k + 1)) Filter.atTop (nhds 0) := by
        simpa using (ht_tau0.max (ht_tau0.comp (Filter.tendsto_add_atTop_nat 1))).add ht_e
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht_zero.eventually (gt_mem_nhds hε_pos))
      let K1 : ℕ := max K 1
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Filter.eventually_ge_atTop ((q : ℝ) ^ γ_seq K1)] with h hh
      obtain ⟨k, hkK1, hk_Icc⟩ := hCal.stage_cover hl K1 hh
      have h_le_eps : maxBallCountReal Λ h / h ^ s ≤ (ε : ℝ) :=
        ((hCal.stage_sSup_bounds hl ((le_max_right K 1).trans hkK1)).2 h hk_Icc).trans
          (hK k ((le_max_left K 1).trans hkK1)).le
      have h_pos : 0 < h := lt_of_lt_of_le (pow_pos hq_pos _) hh
      have h_M_fin := (hCal.maxBallCount_lt_top hl h_pos).ne
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal h_M_fin,
        ← maxBallCountReal_def, ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h_pos s)]
      exact ENNReal.ofReal_le_ofReal h_le_eps
    · have h_tau_const : ∀ k, prescribedTarget m ζ k = ζ.toReal := fun k ↦ by
        simp [prescribedTarget, hζ_top, hζ_zero]
      refine le_antisymm ?_ ?_
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht_e.eventually (gt_mem_nhds hε_pos))
        let K1 : ℕ := max K 1
        rw [upperBeurlingDensity_def]
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [Filter.eventually_ge_atTop ((q : ℝ) ^ γ_seq K1)] with h hh
        obtain ⟨k, hkK1, hk_Icc⟩ := hCal.stage_cover hl K1 hh
        have h_val_le := (hCal.stage_sSup_bounds hl ((le_max_right K 1).trans hkK1)).2 h hk_Icc
        rw [h_tau_const k, h_tau_const (k + 1), max_self] at h_val_le
        have h_le_sum : maxBallCountReal Λ h / h ^ s ≤ ζ.toReal + (ε : ℝ) := by
          refine h_val_le.trans ?_
          have := (hK k ((le_max_left K 1).trans hkK1)).le
          linarith
        have h_pos : 0 < h := lt_of_lt_of_le (pow_pos hq_pos _) hh
        have h_M_fin := (hCal.maxBallCount_lt_top hl h_pos).ne
        rw [← ENNReal.ofReal_toReal hζ_top, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε_pos.le,
          ← ENNReal.ofReal_toReal h_M_fin, ← maxBallCountReal_def,
          ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h_pos s)]
        exact ENNReal.ofReal_le_ofReal h_le_sum
      · rw [upperBeurlingDensity_def]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
        have h_freq : ∃ᶠ h : ℝ in Filter.atTop,
            ENNReal.ofReal (ζ.toReal - (ε : ℝ)) ≤ maxBallCount Λ h / ENNReal.ofReal (h ^ s) := by
          rw [Filter.frequently_atTop]
          intro B
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
            (ht_e.eventually (gt_mem_nhds (half_pos hε_pos)))
          obtain ⟨K2, hK2⟩ := (ht_H.eventually_ge_atTop (max B 1)).exists
          let k := max K K2
          obtain ⟨h_k, hh_k, hh_lb⟩ := hCal.exists_radius_in_stage hl k
          have h_ge : max B 1 ≤ h_k :=
            hK2.trans ((pow_le_pow_right₀ hq1.le
              (hCal.strictMono_γ.monotone (le_max_right K K2))).trans hh_k.1)
          have h_pos : 0 < h_k := zero_lt_one.trans_le ((le_max_right B 1).trans h_ge)
          have hM_fin := (hCal.maxBallCount_lt_top hl h_pos).ne
          have h_r_le : ζ.toReal - (ε : ℝ) ≤ maxBallCountReal Λ h_k / h_k ^ s := by
            rw [h_tau_const (k + 1)] at hh_lb
            have := hK k (le_max_left K K2)
            linarith
          refine ⟨h_k, (le_max_left B 1).trans h_ge, ?_⟩
          rw [← ENNReal.ofReal_toReal hM_fin, ← maxBallCountReal_def,
            ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h_pos s)]
          exact ENNReal.ofReal_le_ofReal h_r_le
        have h_le_ls := Filter.le_limsup_of_frequently_le h_freq
        rw [← ENNReal.ofReal_toReal hζ_top, ← ENNReal.ofReal_coe_nnreal]
        calc
          ENNReal.ofReal ζ.toReal
            ≤ ENNReal.ofReal (ζ.toReal - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) := by
                by_cases h_cmp : (ε : ℝ) ≤ ζ.toReal
                · rw [← ENNReal.ofReal_add (sub_nonneg.mpr h_cmp) hε_pos.le]
                  exact ENNReal.ofReal_le_ofReal (by linarith)
                · push Not at h_cmp
                  exact (ENNReal.ofReal_le_ofReal h_cmp.le).trans le_add_self
          _ ≤ Filter.limsup (fun h ↦ maxBallCount Λ h / ENNReal.ofReal (h ^ s)) Filter.atTop +
                ENNReal.ofReal (ε : ℝ) := by gcongr

/-- Every calibrated stage sequence realizes Beurling dimension `s` (for `0 < s`). -/
theorem beurlingDim_eq (hl : IsNormalizedDigitMap q m l) {s : ℝ} (hs0 : 0 < s)
    (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq) :
    beurlingDim (wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)) = ENNReal.ofReal s := by
  have hm1 : (1 : ℝ) < m := by have := hl.1; exact_mod_cast (by omega : 1 < m)
  have hq_pos : (0 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by have := hl.two_le_q; exact_mod_cast (by omega : 1 < q)
  let Λ := wordSpectrum q l (wordSeqFromStages q l γ_seq F_seq)
  have h_dens_eq := hCal.upperBeurlingDensity_eq hl
  have h_logm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have h_logq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have h_ub_log : ∀ Ctau : ℝ, 0 < Ctau →
      (∀ᶠ k : ℕ in Filter.atTop,
        prescribedTarget m ζ k ≤ Ctau * (k : ℝ) ∧
          prescribedTarget m ζ (k + 1) ≤ Ctau * ((k : ℝ) + 1)) →
      ∀ᶠ h : ℝ in Filter.atTop,
        maxBallCount Λ h ≤
          ENNReal.ofReal ((2 * Ctau / Real.log (q : ℝ) + 1) * Real.log h * h ^ s) := by
    intro Ctau hCtau h_ev_tau
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h_ev_tau
    let K1 : ℕ := max K 2
    filter_upwards [Filter.eventually_ge_atTop (max ((q : ℝ) ^ γ_seq K1) (Real.exp 1))] with h hh
    have hh_q : (q : ℝ) ^ γ_seq K1 ≤ h := (le_max_left _ _).trans hh
    have hh_e : Real.exp 1 ≤ h := (le_max_right _ _).trans hh
    have h_log_ge1 : 1 ≤ Real.log h := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hh_e
    have h_pos : 0 < h := lt_of_lt_of_le (Real.exp_pos 1) hh_e
    obtain ⟨k, hkK1, hk_Icc⟩ := hCal.stage_cover hl K1 hh_q
    have hkK : K ≤ k := (le_max_left K 2).trans hkK1
    have hk1 : 1 ≤ k := by omega
    have h_val_le := (hCal.stage_sSup_bounds hl hk1).2 h hk_Icc
    have hk_le_γ : (k : ℝ) ≤ (γ_seq k : ℝ) := by exact_mod_cast hCal.le_γ k
    have hγ_le_log : (γ_seq k : ℝ) * Real.log (q : ℝ) ≤ Real.log h := by
      rw [← Real.log_rpow hq_pos, Real.rpow_natCast]
      exact Real.log_le_log (pow_pos hq_pos _) hk_Icc.1
    have hk_le_log : (k : ℝ) ≤ Real.log h / Real.log (q : ℝ) :=
      (le_div_iff₀ h_logq_pos).mpr (by nlinarith [hk_le_γ, hγ_le_log])
    have hk1_le_2k : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have h_e_le1 : prescribedError m ζ (k + 1) ≤ 1 := by
      rw [prescribedError_def]
      have h1 : min 1 (prescribedTarget m ζ (k + 1)) ≤ 1 := min_le_left _ _
      have h2 : 1 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        nlinarith
      exact (div_le_one (by positivity)).mpr (h1.trans h2)
    have h_tau_ub : max (prescribedTarget m ζ k) (prescribedTarget m ζ (k + 1)) +
        prescribedError m ζ (k + 1) ≤ (2 * Ctau / Real.log (q : ℝ) + 1) * Real.log h := by
      have hKk := hK k hkK
      have h_m : max (prescribedTarget m ζ k) (prescribedTarget m ζ (k + 1)) ≤
          Ctau * ((k : ℝ) + 1) :=
        max_le (hKk.1.trans (mul_le_mul_of_nonneg_left (by linarith) hCtau.le)) hKk.2
      calc
        max (prescribedTarget m ζ k) (prescribedTarget m ζ (k + 1)) + prescribedError m ζ (k + 1)
          ≤ Ctau * ((k : ℝ) + 1) + 1 := add_le_add h_m h_e_le1
        _ ≤ Ctau * (2 * (k : ℝ)) + 1 := by
            linarith [mul_le_mul_of_nonneg_left hk1_le_2k hCtau.le]
        _ ≤ Ctau * (2 * (Real.log h / Real.log (q : ℝ))) + Real.log h := by
            have := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hk_le_log zero_le_two) hCtau.le
            linarith
        _ = (2 * Ctau / Real.log (q : ℝ) + 1) * Real.log h := by ring
    have h_M_fin := (hCal.maxBallCount_lt_top hl h_pos).ne
    have h_mul : maxBallCountReal Λ h ≤
        (2 * Ctau / Real.log (q : ℝ) + 1) * Real.log h * h ^ s :=
      (div_le_iff₀ (Real.rpow_pos_of_pos h_pos s)).mp (h_val_le.trans h_tau_ub)
    rw [← ENNReal.ofReal_toReal h_M_fin, ← maxBallCountReal_def]
    exact ENNReal.ofReal_le_ofReal h_mul
  have ht_H : Filter.Tendsto (fun k : ℕ ↦ (q : ℝ) ^ γ_seq k) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq1).comp hCal.strictMono_γ.tendsto_atTop
  rcases eq_or_ne ζ ⊤ with rfl | hζ_top
  · refine beurlingDim_eq_of_le_mul_log_frequently hs0
      ⟨2 * (2 * (Real.log (m : ℝ))⁻¹) / Real.log (q : ℝ) + 1, ?_⟩ ⟨1, one_pos, ?_⟩
    · refine h_ub_log (2 * (Real.log (m : ℝ))⁻¹) (by positivity) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have h_log_le : ∀ x : ℝ, 1 ≤ x → Real.logb (m : ℝ) x ≤ (Real.log (m : ℝ))⁻¹ * x := by
        intro x hx
        rw [Real.logb, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
          (inv_pos.mpr h_logm_pos).le
      simp only [prescribedTarget, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 := h_log_le ((k : ℝ) + 1) (by linarith)
      have h2 := h_log_le (((k + 1 : ℕ) : ℝ) + 1) (by push_cast; linarith)
      constructor
      · refine h1.trans ?_
        calc
          (Real.log (m : ℝ))⁻¹ * ((k : ℝ) + 1)
            ≤ (Real.log (m : ℝ))⁻¹ * (2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr h_logm_pos).le
          _ = 2 * (Real.log (m : ℝ))⁻¹ * (k : ℝ) := by ring
      · refine h2.trans ?_
        calc
          (Real.log (m : ℝ))⁻¹ * (((k + 1 : ℕ) : ℝ) + 1)
            ≤ (Real.log (m : ℝ))⁻¹ * (2 * ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (by push_cast; linarith) (inv_pos.mpr h_logm_pos).le
          _ = 2 * (Real.log (m : ℝ))⁻¹ * ((k : ℝ) + 1) := by ring
    · rw [Filter.frequently_atTop]
      intro B
      have ht_tau_lb : Filter.Tendsto
          (fun k : ℕ ↦ prescribedTarget m ⊤ (k + 1) - 2 * prescribedError m ⊤ (k + 1))
          Filter.atTop Filter.atTop := by
        have h_log_top : Filter.Tendsto (fun k : ℕ ↦ Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1))
            Filter.atTop Filter.atTop := by
          have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.logb (m : ℝ) x) Filter.atTop Filter.atTop := by
            have heq : (fun x : ℝ ↦ Real.logb (m : ℝ) x) =
                fun x : ℝ ↦ (Real.log (m : ℝ))⁻¹ * Real.log x := by
              ext x; rw [Real.logb]; ring
            rw [heq]
            exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr h_logm_pos) Real.tendsto_log_atTop
          exact h1.comp (Filter.tendsto_atTop_add_const_right _ 1
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
        have h_e_le : ∀ k : ℕ, prescribedError m ⊤ (k + 1) ≤ 1 := fun k ↦ by
          rw [prescribedError_def]
          have h1 : min 1 (prescribedTarget m ⊤ (k + 1)) ≤ 1 := min_le_left _ _
          have h2 : 1 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
            nlinarith
          exact (div_le_one (by positivity)).mpr (h1.trans h2)
        refine Filter.tendsto_atTop_mono (fun k ↦ ?_)
          (Filter.tendsto_atTop_add_const_right _ (-2 : ℝ) h_log_top)
        have hτ : prescribedTarget m ⊤ (k + 1) = Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1) := rfl
        linarith [h_e_le k]
      obtain ⟨k, hk_H, hk_tau⟩ :=
        ((ht_H.eventually_ge_atTop (max B (Real.exp 1))).and
          (ht_tau_lb.eventually_ge_atTop 1)).exists
      obtain ⟨h_k, hh_k, hh_lb⟩ := hCal.exists_radius_in_stage hl k
      have h_ge_B : B ≤ h_k := (le_max_left B _).trans (hk_H.trans hh_k.1)
      have h_ge_e : Real.exp 1 ≤ h_k := (le_max_right B _).trans (hk_H.trans hh_k.1)
      have h_log_ge1 : 1 ≤ Real.log h_k := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h_ge_e
      have h_pos : 0 < h_k := lt_of_lt_of_le (Real.exp_pos 1) h_ge_e
      have hM_fin := (hCal.maxBallCount_lt_top hl h_pos).ne
      have h_div_ge : 1 / Real.log h_k ≤ maxBallCountReal Λ h_k / h_k ^ s :=
        (div_le_one_of_le₀ h_log_ge1 (by positivity)).trans (hk_tau.trans hh_lb.le)
      have h_mul : 1 / Real.log h_k * h_k ^ s ≤ maxBallCountReal Λ h_k :=
        (le_div_iff₀ (Real.rpow_pos_of_pos h_pos s)).mp h_div_ge
      refine ⟨h_k, h_ge_B, ?_⟩
      rw [← ENNReal.ofReal_toReal hM_fin, ← maxBallCountReal_def]
      exact ENNReal.ofReal_le_ofReal h_mul
  · rcases eq_or_ne ζ 0 with rfl | hζ_zero
    · let c0_low : ℝ := Real.log (m : ℝ) * Real.log (q : ℝ) / 4
      refine beurlingDim_eq_of_le_mul_log_frequently hs0
        ⟨2 * 1 / Real.log (q : ℝ) + 1, ?_⟩ ⟨c0_low, by positivity, ?_⟩
      · refine h_ub_log 1 one_pos ?_
        have h_log_top : Filter.Tendsto (fun k : ℕ ↦ Real.logb (m : ℝ) ((k : ℝ) + 1))
            Filter.atTop Filter.atTop := by
          have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.logb (m : ℝ) x) Filter.atTop Filter.atTop := by
            have heq : (fun x : ℝ ↦ Real.logb (m : ℝ) x) =
                fun x : ℝ ↦ (Real.log (m : ℝ))⁻¹ * Real.log x := by
              ext x; rw [Real.logb]; ring
            rw [heq]
            exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr h_logm_pos) Real.tendsto_log_atTop
          exact h1.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        filter_upwards [h_log_top.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1] with
          k hk_log hk1
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hτ1 : prescribedTarget m 0 k = (Real.logb (m : ℝ) ((k : ℝ) + 1))⁻¹ := by
          simp [prescribedTarget, ENNReal.zero_ne_top]
        have hτ2 : prescribedTarget m 0 (k + 1) =
            (Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1))⁻¹ := by
          simp [prescribedTarget, ENNReal.zero_ne_top]
        have h_le_1 : prescribedTarget m 0 k ≤ 1 := hτ1 ▸ inv_le_one_of_one_le₀ hk_log
        have h_le_2 : prescribedTarget m 0 (k + 1) ≤ 1 := by
          rw [hτ2]
          exact inv_le_one_of_one_le₀ (hk_log.trans
            ((Real.logb_le_logb hm1 (by linarith) (by push_cast; linarith)).mpr
              (by push_cast; linarith)))
        exact ⟨h_le_1.trans (by linarith), h_le_2.trans (by linarith)⟩
      · rw [Filter.frequently_atTop]
        intro B
        obtain ⟨k, hk_ge1, hk_H⟩ :=
          ((Filter.eventually_ge_atTop 1).and
            (ht_H.eventually_ge_atTop (max B (Real.exp 1)))).exists
        obtain ⟨h_k, hh_k, hh_lb⟩ := hCal.exists_radius_in_stage hl k
        have h_ge_B : B ≤ h_k := (le_max_left B _).trans (hk_H.trans hh_k.1)
        have h_ge_e : Real.exp 1 ≤ h_k := (le_max_right B _).trans (hk_H.trans hh_k.1)
        have h_pos : 0 < h_k := lt_of_lt_of_le (Real.exp_pos 1) h_ge_e
        have hM_fin := (hCal.maxBallCount_lt_top hl h_pos).ne
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        have hτ_eq : prescribedTarget m 0 (k + 1) =
            (Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1))⁻¹ := by
          simp [prescribedTarget, ENNReal.zero_ne_top]
        have h_half_tau : prescribedTarget m 0 (k + 1) / 2 ≤
            prescribedTarget m 0 (k + 1) - 2 * prescribedError m 0 (k + 1) := by
          have h_min_le : min 1 (prescribedTarget m 0 (k + 1)) ≤ prescribedTarget m 0 (k + 1) :=
            min_le_right _ _
          have h_sq_ge : (4 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
            nlinarith
          have hτ_nn : 0 ≤ prescribedTarget m 0 (k + 1) :=
            (prescribedTarget_pos hl.1 0 (Nat.succ_pos k)).le
          have he_le : 2 * prescribedError m 0 (k + 1) ≤ prescribedTarget m 0 (k + 1) / 2 := by
            rw [prescribedError_def]
            calc
              2 * (min 1 (prescribedTarget m 0 (k + 1)) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2)
                ≤ 2 * (prescribedTarget m 0 (k + 1) / 4) := by gcongr
              _ = prescribedTarget m 0 (k + 1) / 2 := by ring
          linarith
        have h_logm_ub : Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1) ≤
            2 * (k : ℝ) / Real.log (m : ℝ) := by
          have h_x_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
          have h_log_le : Real.log (((k + 1 : ℕ) : ℝ) + 1) ≤ (k : ℝ) + 1 :=
            (Real.log_le_sub_one_of_pos h_x_pos).trans (by push_cast; linarith)
          rw [Real.logb]
          exact div_le_div_of_nonneg_right (h_log_le.trans (by linarith)) h_logm_pos.le
        have hk_le_log : (k : ℝ) ≤ Real.log h_k / Real.log (q : ℝ) := by
          have h1 : (k : ℝ) ≤ (γ_seq k : ℝ) := by exact_mod_cast hCal.le_γ k
          have h2 : (γ_seq k : ℝ) * Real.log (q : ℝ) ≤ Real.log h_k := by
            rw [← Real.log_rpow hq_pos, Real.rpow_natCast]
            exact Real.log_le_log (pow_pos hq_pos _) hh_k.1
          exact (le_div_iff₀ h_logq_pos).mpr (by nlinarith)
        have h_logm_hk : Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1) ≤
            (2 / (Real.log (m : ℝ) * Real.log (q : ℝ))) * Real.log h_k := by
          calc
            Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1)
              ≤ 2 * (k : ℝ) / Real.log (m : ℝ) := h_logm_ub
            _ ≤ 2 * (Real.log h_k / Real.log (q : ℝ)) / Real.log (m : ℝ) := by gcongr
            _ = (2 / (Real.log (m : ℝ) * Real.log (q : ℝ))) * Real.log h_k := by ring
        have h_c0_le : c0_low / Real.log h_k ≤ prescribedTarget m 0 (k + 1) / 2 := by
          have h_inv_le : (2 / (Real.log (m : ℝ) * Real.log (q : ℝ)) * Real.log h_k)⁻¹ ≤
              (Real.logb (m : ℝ) (((k + 1 : ℕ) : ℝ) + 1))⁻¹ :=
            inv_anti₀ (Real.logb_pos hm1 (by push_cast; linarith)) h_logm_hk
          have h_eq_c0 : (2 / (Real.log (m : ℝ) * Real.log (q : ℝ)) * Real.log h_k)⁻¹ / 2 =
              c0_low / Real.log h_k := by
            dsimp [c0_low]
            field_simp [h_logm_pos.ne', h_logq_pos.ne']
            ring
          rw [hτ_eq, ← h_eq_c0]
          exact div_le_div_of_nonneg_right h_inv_le zero_le_two
        have h_mul : c0_low / Real.log h_k * h_k ^ s ≤ maxBallCountReal Λ h_k :=
          (le_div_iff₀ (Real.rpow_pos_of_pos h_pos s)).mp
            (h_c0_le.trans (h_half_tau.trans hh_lb.le))
        refine ⟨h_k, h_ge_B, ?_⟩
        rw [← ENNReal.ofReal_toReal hM_fin, ← maxBallCountReal_def]
        exact ENNReal.ofReal_le_ofReal h_mul
    · refine beurlingDim_eq_ofReal_of_cut hs0.le ?_ ?_
      · intro u hu
        exact upperBeurlingDensity_eq_zero_of_lt_ne_top hu (h_dens_eq ▸ hζ_top)
      · intro u _ hus
        rw [upperBeurlingDensity_eq_top_of_lt_pos hus (h_dens_eq ▸ pos_iff_ne_zero.mpr hζ_zero)]
        exact ENNReal.zero_lt_top

end Asymptotics

end IsCalibratedStageSeq

/-! ### 3. Prescribed-Density Digit Word Realization and Lacunary Perturbation Invariance -/

/-- For every `0 < s < r_0`, `ζ ∈ [0, +∞]`, and arbitrary stagewise lower-bound rule `α_bound`
depending on `(k, γ_{k-1})`, there exists a prefix-closed increasing word sequence `Jseq` generated
by calibrated stages `(γ_k, α_k, β_k, S_k, F_k)` realizing `dim_Be Λ(J) = s`, `D_s^+(Λ(J)) = ζ`,
`γ_{k-1} / γ_k → 0`, `β_k ≥ c γ_k`, `β_k - α_k ≍ log_m β_k`, zero-block extension up to `α_k`,
unrestricted tail above `β_k`, and the stagewise supremum sandwich on `[q^{γ_{k-1}}, q^{γ_k}]`. -/
theorem exists_wordSpectrum_prescribed_density {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {s : ℝ} (hs0 : 0 < s) (hs_lt : s < similarityDim q m)
    (ζ : ℝ≥0∞) (α_bound : ℕ → ℕ → ℕ := fun _ _ ↦ 0) :
    ∃ (γ_seq α_seq β_seq : ℕ → ℕ) (S_seq F_seq : ℕ → Finset ℕ)
      (hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq),
      let Jseq := wordSeqFromStages q l γ_seq F_seq
      (let _ := hl.neZero_m; IsIncreasingWordSeq m Jseq) ∧
      IsPrefixClosedWordSeq m Jseq ∧
      beurlingDim (wordSpectrum q l Jseq) = ENNReal.ofReal s ∧
      upperBeurlingDensity s (wordSpectrum q l Jseq) = ζ ∧
      Filter.Tendsto (fun k : ℕ ↦ (γ_seq k : ℝ) / (γ_seq (k + 1) : ℝ))
        Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, α_bound k (γ_seq k) < α_seq k) ∧
      (∀ k : ℕ,
        ((similarityDim q m - s) / (2 * similarityDim q m)) * (γ_seq (k + 1) : ℝ) ≤
          (β_seq k : ℝ) ∧
        Real.logb (m : ℝ) (β_seq k : ℝ) / 2 ≤ (β_seq k - α_seq k : ℝ) ∧
        (β_seq k - α_seq k : ℝ) ≤ 2 * Real.logb (m : ℝ) (β_seq k : ℝ)) ∧
      (∀ k : ℕ, ∀ w : DigitWord m (α_seq k),
        let _ := hl.neZero_m
        w ∈ Jseq (α_seq k) ↔
          prefixWord (by have := (hCal.2.2.2 k).1; omega) w ∈ Jseq (γ_seq k) ∧
            suffixWord (by have := (hCal.2.2.2 k).1; omega) w =
              zeroWord m (α_seq k - γ_seq k)) ∧
      (∀ k : ℕ, ∀ w : DigitWord m (γ_seq (k + 1)),
        w ∈ Jseq (γ_seq (k + 1)) ↔
          prefixWord (hCal.2.2.2 k).2.2.1.le w ∈ Jseq (β_seq k)) ∧
      (∀ k : ℕ, 1 ≤ k →
        prescribedTarget m ζ (k + 1) - prescribedError m ζ (k + 1) ≤
          sSup ((fun h : ℝ ↦ maxBallCountReal (wordSpectrum q l Jseq) h / h ^ s) ''
            Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1))) ∧
        (∀ h ∈ Set.Icc ((q : ℝ) ^ γ_seq k) ((q : ℝ) ^ γ_seq (k + 1)),
          maxBallCountReal (wordSpectrum q l Jseq) h / h ^ s ≤
            max (prescribedTarget m ζ k) (prescribedTarget m ζ (k + 1)) +
              prescribedError m ζ (k + 1))) := by
  classical
  let _ := hl.neZero_m
  have hm2 := hl.1
  let StageState := Σ' (γ : ℕ) (F : Finset ℕ),
    2 ≤ γ ∧ IsDigitTruncClosed q l γ F ∧ 0 ∈ F
  let boundFn : ℕ → ℕ → ℕ := fun k g ↦ max (α_bound k g) ((k + 2) * g)
  have hex_tuple : ∀ (k : ℕ) (st : StageState),
      ∃ p : ℕ × ℕ × ℕ × Finset ℕ × Finset ℕ,
        st.1 + 3 < p.2.1 ∧ boundFn k st.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.1 ∧
        p.2.2.2.1 ⊆ fullDigitFinset q l p.2.2.1 ∧
        p.2.2.2.2 = (p.2.2.2.1 ×ˢ fullDigitFinset q l (p.1 - p.2.2.1)).image
          (fun x ↦ x.1 + q ^ p.2.2.1 * x.2) ∧
        st.2.1 ⊆ p.2.2.2.2 ∧
        IsDigitTruncClosed q l p.1 p.2.2.2.2 ∧
        (∀ x ∈ p.2.2.2.2, x % q ^ p.2.1 ∈ st.2.1) ∧
        (p.2.2.2.2.card : ℝ) ≤ prescribedTarget m ζ (k + 1) * (q : ℝ) ^ (s * (p.1 : ℝ)) ∧
        prescribedTarget m ζ (k + 1) - prescribedError m ζ (k + 1) ≤
          sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (p.2.2.2.2 : Set ℕ)) h /
            h ^ s) '' Set.Icc ((q : ℝ) ^ st.1) ((q : ℝ) ^ p.1)) ∧
        (∀ h ∈ Set.Icc ((q : ℝ) ^ st.1) ((q : ℝ) ^ p.1),
          maxBallCountReal (((↑) : ℕ → ℝ) '' (p.2.2.2.2 : Set ℕ)) h / h ^ s ≤
            max ((st.2.1.card : ℝ) / ((q : ℝ) ^ st.1) ^ s) (prescribedTarget m ζ (k + 1)) +
              prescribedError m ζ (k + 1)) ∧
        ((similarityDim q m - s) / (2 * similarityDim q m)) * (p.1 : ℝ) ≤ (p.2.2.1 : ℝ) ∧
        Real.logb (m : ℝ) (p.2.2.1 : ℝ) / 2 ≤ (p.2.2.1 - p.2.1 : ℝ) ∧
        (p.2.2.1 - p.2.1 : ℝ) ≤ 2 * Real.logb (m : ℝ) (p.2.2.1 : ℝ) := by
    intro k st
    obtain ⟨γ, α, β, _, S, F, h1, h2, h3, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, _, _⟩ :=
      exists_finite_stage_calibration hl hs0 hs_lt st.2.2.1 st.2.2.2.1 st.2.2.2.2
        (prescribedTarget_pos hm2 ζ (Nat.succ_pos k))
        (prescribedError_pos hm2 ζ (Nat.succ_pos k)) (boundFn k st.1)
    exact ⟨(γ, α, β, S, F), h1, h2, h3, h4, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  have hF0_closed : IsDigitTruncClosed q l 2 ({0} : Finset ℕ) := by
    rw [isDigitTruncClosed_iff_mod_pow hl]
    refine ⟨Finset.singleton_subset_iff.mpr (zero_mem_fullDigitFinset q l hl.l_zero 2), ?_⟩
    intro x hx _ _
    rcases Finset.mem_singleton.mp hx with rfl
    simp
  let st0 : StageState := ⟨2, {0}, le_rfl, hF0_closed, Finset.mem_singleton_self 0⟩
  let stepFn : ℕ → StageState → StageState := fun k st ↦
    let p := Classical.choose (hex_tuple k st)
    have hp := Classical.choose_spec (hex_tuple k st)
    ⟨p.1, p.2.2.2.2, by dsimp [p]; have := hp.1; have := hp.2.2.1; have := hp.2.2.2.1; omega,
      hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.1 st.2.2.2.2⟩
  let states : ℕ → StageState := Nat.rec st0 stepFn
  let pick : ℕ → ℕ × ℕ × ℕ × Finset ℕ × Finset ℕ :=
    fun k ↦ Classical.choose (hex_tuple k (states k))
  have hpick : ∀ k : ℕ, _ := fun k ↦ Classical.choose_spec (hex_tuple k (states k))
  let γ_seq : ℕ → ℕ := fun k ↦ (states k).1
  let α_seq : ℕ → ℕ := fun k ↦ (pick k).2.1
  let β_seq : ℕ → ℕ := fun k ↦ (pick k).2.2.1
  let S_seq : ℕ → Finset ℕ := fun k ↦ (pick k).2.2.2.1
  let F_seq : ℕ → Finset ℕ := fun k ↦ (states k).2.1
  have hCal : IsCalibratedStageSeq q m l s ζ γ_seq α_seq β_seq S_seq F_seq := by
    refine ⟨le_rfl, Finset.mem_singleton_self 0, hF0_closed, fun k ↦ ?_⟩
    have hp := hpick k
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have h_ratio : Filter.Tendsto (fun k : ℕ ↦ (γ_seq k : ℝ) / (γ_seq (k + 1) : ℝ))
      Filter.atTop (nhds 0) := by
    have ht_inv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_inv
      (fun k ↦ by positivity) fun k ↦ ?_
    have hp := hpick k
    have hmul_lt : (k + 2) * γ_seq k < γ_seq (k + 1) :=
      ((le_max_right _ _).trans_lt hp.2.1).trans (hp.2.2.1.trans hp.2.2.2.1)
    have hmul_r : ((k : ℝ) + 2) * (γ_seq k : ℝ) ≤ (γ_seq (k + 1) : ℝ) := by
      exact_mod_cast hmul_lt.le
    have hγ1_pos : (0 : ℝ) < (γ_seq (k + 1) : ℝ) := by
      exact_mod_cast (show 0 < γ_seq (k + 1) by omega)
    rw [div_le_div_iff₀ hγ1_pos (by positivity)]
    linarith
  refine ⟨γ_seq, α_seq, β_seq, S_seq, F_seq, hCal, hCal.isIncreasingWordSeq hl,
    hCal.isPrefixClosedWordSeq hl, hCal.beurlingDim_eq hl hs0, hCal.upperBeurlingDensity_eq hl,
    h_ratio, fun k ↦ (le_max_left _ _).trans_lt (hpick k).2.1,
    fun k ↦ (hpick k).2.2.2.2.2.2.2.2.2.2.2.2,
    fun k w ↦ hCal.mem_wordSeqFromStages_zeroPad_iff hl _ le_rfl w,
    fun k w ↦ hCal.mem_wordSeqFromStages_unrestrictedTail_iff hl k w,
    fun k hk ↦ hCal.stage_sSup_bounds hl hk⟩

/-- Adding a `b`-lacunary set `E` (`b > 1`) preserves the upper `u`-Beurling density for every
`u > 0`. -/
theorem upperBeurlingDensity_union_eq_of_isLacunary {b : ℝ} (hb : 1 < b) {Λ E : Set ℝ}
    (hE : IsLacunary b E) {u : ℝ} (hu : 0 < u) :
    upperBeurlingDensity u (Λ ∪ E) = upperBeurlingDensity u Λ :=
  upperBeurlingDensity_union_eq_of_eq_zero (upperBeurlingDensity_eq_zero_of_isLacunary hb hE hu)

/-- Adding a `b`-lacunary set `E` (`b > 1`) preserves the Beurling dimension. -/
theorem beurlingDim_union_eq_of_isLacunary {b : ℝ} (hb : 1 < b) {Λ E : Set ℝ}
    (hE : IsLacunary b E) :
    beurlingDim (Λ ∪ E) = beurlingDim Λ :=
  beurlingDim_union_eq_of_forall_eq_zero fun _ hu ↦
    upperBeurlingDensity_eq_zero_of_isLacunary hb hE hu

end Papers.arxiv_2610_26146
