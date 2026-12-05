module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Sandeep Damera, John S. Baras,
   "Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control", arXiv:2607.12742,
   https://arxiv.org/abs/2607.12742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2607_12742.PassivePhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Precision Regimes, Bounded Re-Key Window, and Securability Floor

Formalizes Section 6.2 (`apte:subsec:window`) — Proposition 2 (`apte:prop:window`) and
Corollary 1 (`apte:cor:floor`) — together with the three-way design tension
(`apte:subsec:tension`) and the per-topology numerical instantiations of Section 6.6
(`apte:subsec:exp_map`) of Damera and Baras,
*Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control* (`arXiv:2607.12742`).

## Main definitions

- `precisionThreshold`: exact FHE precision $\Delta$ at which the OpenFHE re-key horizon
  $H_{\mathrm{rk}}(\sigma_{\max}, \Delta, s, e)$ equals a target horizon $H$.
- `securabilityFloor`: minimum FHE precision $\Delta_{\min}$ below which $H_{\mathrm{rk}} < 1$
  (`apte:cor:floor`).
- `PrecisionRegime`, `classifyPrecisionRegime`: three-regime partition into insecure, interior
  re-key window, and static-sufficiency regimes.

## Main results

- `openfheRekeyHorizon_strictMono_delta`: strict monotonicity of $H_{\mathrm{rk}}$ in $\Delta > 0$.
- `proposition_precision_window`: Proposition 2 (`apte:prop:window`), proving robust existence
  and exact edges of the bounded non-degenerate precision window.
- `proposition_precision_window_active_interior`: interior active-game window accounting for
  stealthy acceleration $a_s$.
- `precisionThreshold_anti_sigmaMax`: fragile topologies (smaller $\sigma_{\max}$) shift the
  entire precision window upward.
- `corollary_securability_floor`: Corollary 1 (`apte:cor:floor`), proving single-cycle failure of
  both static flooding and re-keying below $\Delta_{\min}$.
- `securabilityFloor_ring_bounds`, `securabilityFloor_torus_bounds`,
  `securabilityFloor_complete_bounds`, `operatingPoint_rekeyHorizons`,
  `referencePrecision_static_suffices`: exact verification of the paper's numerical regime map.
-/

public section

namespace Papers.arxiv_2607_12742

section Thresholds

/-- Precision threshold $\Delta(H) = (e / \sigma_{\max}) \sqrt{12 \cdot 2^s H}$ at which the
OpenFHE re-key horizon (`apte:eq:hrk`) equals `H` (`apte:prop:window`, `main.tex:409`). -/
noncomputable def precisionThreshold (σmax s e H : ℝ) : ℝ :=
  (e / σmax) * Real.sqrt (12 * (2 : ℝ) ^ s * H)

/-- Minimum securable FHE precision $\Delta_{\min} = (e / \sigma_{\max}) \sqrt{12 \cdot 2^s}$
below which $H_{\mathrm{rk}} < 1$ (`apte:cor:floor`, `main.tex:418`). -/
noncomputable def securabilityFloor (σmax s e : ℝ) : ℝ :=
  precisionThreshold σmax s e 1

/-- The three FHE precision regimes induced by `apte:eq:hrk` (`apte:subsec:window`,
`main.tex:396–405`). -/
inductive PrecisionRegime where
  /-- Below control feasibility ($H_{\mathrm{rk}} < T_{\min}$): no feasible defense. -/
  | insecure
  /-- Bounded re-key window ($T_{\min} \le H_{\mathrm{rk}} < T_{\mathrm{miss}}$): interior
  re-keying cadence is operative. -/
  | rekeyWindow
  /-- Static sufficiency ($T_{\mathrm{miss}} \le H_{\mathrm{rk}}$): passive baseline suffices. -/
  | staticSuffices
  deriving DecidableEq

/-- Classify an FHE precision $\Delta$ into one of the three regimes relative to the minimum
disruption-free re-key interval `Tmin` and mission length `Tmiss`. -/
noncomputable def classifyPrecisionRegime (σmax Δ s e Tmin Tmiss : ℝ) : PrecisionRegime :=
  if openfheRekeyHorizon σmax Δ s e < Tmin then .insecure
  else if openfheRekeyHorizon σmax Δ s e < Tmiss then .rekeyWindow
  else .staticSuffices

/-- Nonnegativity of `precisionThreshold` for positive $\sigma_{\max}, e$. -/
theorem precisionThreshold_nonneg {σmax s e H : ℝ} (hσ : 0 < σmax) (he : 0 < e) :
    0 ≤ precisionThreshold σmax s e H := by
  unfold precisionThreshold
  positivity

/-- Positivity of `precisionThreshold` for positive parameters. -/
theorem precisionThreshold_pos {σmax s e H : ℝ}
    (hσ : 0 < σmax) (he : 0 < e) (hH : 0 < H) :
    0 < precisionThreshold σmax s e H := by
  unfold precisionThreshold
  have hpow : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hrad : 0 < 12 * (2 : ℝ) ^ s * H := by positivity
  exact mul_pos (div_pos he hσ) (Real.sqrt_pos.mpr hrad)

/-- Squaring identity for `precisionThreshold`. -/
theorem precisionThreshold_sq {σmax s e H : ℝ} (hH : 0 ≤ H) :
    (precisionThreshold σmax s e H) ^ 2 = (e / σmax) ^ 2 * (12 * (2 : ℝ) ^ s * H) := by
  unfold precisionThreshold
  have hpow : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- Evaluating `openfheRekeyHorizon` at `precisionThreshold σmax s e H` recovers `H`. -/
theorem openfheRekeyHorizon_precisionThreshold {σmax s e H : ℝ}
    (hσ : 0 < σmax) (he : 0 < e) (hH : 0 ≤ H) :
    openfheRekeyHorizon σmax (precisionThreshold σmax s e H) s e = H := by
  rw [openfheRekeyHorizon_eq_iff_mul_eq he, mul_pow, precisionThreshold_sq hH, div_pow]
  field_simp [hσ.ne']

/-- Strict monotonicity of `openfheRekeyHorizon` in precision $\Delta > 0$
(proof of Proposition 2, `main.tex:413`). -/
theorem openfheRekeyHorizon_strictMono_delta {σmax s e : ℝ}
    (hσ : 0 < σmax) (he : 0 < e) :
    StrictMonoOn (fun Δ ↦ openfheRekeyHorizon σmax Δ s e) (Set.Ioi 0) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hlt
  dsimp only
  rw [openfheRekeyHorizon_lt_iff_mul_lt he, openfheRekeyHorizon_mul_denom _ _ _ he]
  have h1 : 0 < σmax * Δ₁ := mul_pos hσ hΔ₁
  have h2 : σmax * Δ₁ < σmax * Δ₂ := mul_lt_mul_of_pos_left hlt hσ
  nlinarith

/-- Threshold characterization: $H_{\mathrm{rk}}(\Delta) < H \iff \Delta < \Delta(H)$. -/
theorem openfheRekeyHorizon_lt_iff_lt_precisionThreshold {σmax Δ e H : ℝ} (s : ℝ)
    (hσ : 0 < σmax) (hΔ : 0 < Δ) (he : 0 < e) (hH : 0 ≤ H) :
    openfheRekeyHorizon σmax Δ s e < H ↔ Δ < precisionThreshold σmax s e H := by
  have hthresh_nonneg := precisionThreshold_nonneg (s := s) (H := H) hσ he
  have hsq_iff : Δ < precisionThreshold σmax s e H ↔
      Δ ^ 2 < (precisionThreshold σmax s e H) ^ 2 := by
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith [sq_nonneg (Δ - precisionThreshold σmax s e H)]
  rw [hsq_iff, precisionThreshold_sq hH, openfheRekeyHorizon_lt_iff_mul_lt he, mul_pow, div_pow]
  have hσ2 : 0 < σmax ^ 2 := sq_pos_of_pos hσ
  constructor
  · intro h
    have h1 : σmax ^ 2 * Δ ^ 2 < e ^ 2 * (12 * (2 : ℝ) ^ s * H) := by linarith
    have h2 := div_lt_div_of_pos_right h1 hσ2
    have hL : σmax ^ 2 * Δ ^ 2 / σmax ^ 2 = Δ ^ 2 := by field_simp [hσ.ne']
    have hR : e ^ 2 * (12 * (2 : ℝ) ^ s * H) / σmax ^ 2 =
        e ^ 2 / σmax ^ 2 * (12 * (2 : ℝ) ^ s * H) := by ring
    linarith
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hσ2
    have hR : σmax ^ 2 * (e ^ 2 / σmax ^ 2 * (12 * (2 : ℝ) ^ s * H)) =
        H * (12 * (2 : ℝ) ^ s * e ^ 2) := by
      field_simp [hσ.ne']
    linarith

/-- Threshold characterization: $H \le H_{\mathrm{rk}}(\Delta) \iff \Delta(H) \le \Delta$. -/
theorem le_openfheRekeyHorizon_iff_precisionThreshold_le {σmax Δ e H : ℝ} (s : ℝ)
    (hσ : 0 < σmax) (hΔ : 0 < Δ) (he : 0 < e) (hH : 0 ≤ H) :
    H ≤ openfheRekeyHorizon σmax Δ s e ↔ precisionThreshold σmax s e H ≤ Δ := by
  rw [← not_lt, ← not_lt]
  exact not_congr (openfheRekeyHorizon_lt_iff_lt_precisionThreshold s hσ hΔ he hH)

/-- Threshold characterization: $H < H_{\mathrm{rk}}(\Delta) \iff \Delta(H) < \Delta$. -/
theorem lt_openfheRekeyHorizon_iff_precisionThreshold_lt {σmax Δ e H : ℝ} (s : ℝ)
    (hσ : 0 < σmax) (hΔ : 0 < Δ) (he : 0 < e) (hH : 0 < H) :
    H < openfheRekeyHorizon σmax Δ s e ↔ precisionThreshold σmax s e H < Δ := by
  have hmono := openfheRekeyHorizon_strictMono_delta (s := s) hσ he
  have hth_pos := precisionThreshold_pos (s := s) hσ he hH
  have hval := openfheRekeyHorizon_precisionThreshold (s := s) hσ he hH.le
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hle' := hmono.monotoneOn hΔ hth_pos hle
    rw [hval] at hle'
    linarith
  · intro h
    have hlt := hmono hth_pos hΔ h
    dsimp only at hlt
    rwa [hval] at hlt

end Thresholds

section PrecisionWindowProp

/-- **Proposition 2 (Precision window)** (`apte:prop:window`, `main.tex:407–414`):
Under the OpenFHE flooding law (`apte:eq:hrk`) with control-tolerable flooding $\sigma_{\max} > 0$,
decryption error $e > 0$, minimum disruption-free re-key interval $T_{\min} > 0$, and mission
length $T_{\mathrm{miss}} > T_{\min}$:
1. The bounded window $[\Delta_{\mathrm{lo}}, \Delta_{\mathrm{hi}})$ is robustly nonempty
   ($0 < \Delta_{\mathrm{lo}} < \Delta_{\mathrm{hi}}$).
2. Below $\Delta_{\mathrm{lo}}$, $H_{\mathrm{rk}} < T_{\min}$ (infeasible / degenerate).
3. Inside $[\Delta_{\mathrm{lo}}, \Delta_{\mathrm{hi}})$, $T_{\min} \le H_{\mathrm{rk}} <
   T_{\mathrm{miss}}$ (re-keying window with interior cadence).
4. Above $\Delta_{\mathrm{hi}}$, $T_{\mathrm{miss}} \le H_{\mathrm{rk}}$ and the passive
   baseline of Proposition 1 (`apte:prop:passive`) already secures the key with no re-keying. -/
theorem proposition_precision_window {σmax s e Tmin Tmiss : ℝ}
    (hσ : 0 < σmax) (he : 0 < e) (hTmin : 0 < Tmin) (hT : Tmin < Tmiss) :
    (0 < precisionThreshold σmax s e Tmin ∧
      precisionThreshold σmax s e Tmin < precisionThreshold σmax s e Tmiss) ∧
    (∀ Δ : ℝ, 0 < Δ →
      (openfheRekeyHorizon σmax Δ s e < Tmin ↔ Δ < precisionThreshold σmax s e Tmin) ∧
      ((Tmin ≤ openfheRekeyHorizon σmax Δ s e ∧ openfheRekeyHorizon σmax Δ s e < Tmiss) ↔
        (precisionThreshold σmax s e Tmin ≤ Δ ∧ Δ < precisionThreshold σmax s e Tmiss)) ∧
      (Tmiss ≤ openfheRekeyHorizon σmax Δ s e ↔ precisionThreshold σmax s e Tmiss ≤ Δ) ∧
      (passiveAdmissibleSafe (fun σ ↦ openfheRekeyHorizon σ Δ s e) Tmiss σmax ↔
        precisionThreshold σmax s e Tmiss ≤ Δ)) := by
  have hTmiss : 0 < Tmiss := hTmin.trans hT
  have hpow : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hlo_pos : 0 < precisionThreshold σmax s e Tmin :=
    precisionThreshold_pos hσ he hTmin
  have hlo_lt_hi : precisionThreshold σmax s e Tmin < precisionThreshold σmax s e Tmiss := by
    unfold precisionThreshold
    refine mul_lt_mul_of_pos_left ?_ (div_pos he hσ)
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  refine ⟨⟨hlo_pos, hlo_lt_hi⟩, fun Δ hΔ ↦ ?_⟩
  have h1 := openfheRekeyHorizon_lt_iff_lt_precisionThreshold s hσ hΔ he hTmin.le
  have h2 := le_openfheRekeyHorizon_iff_precisionThreshold_le s hσ hΔ he hTmin.le
  have h3 := openfheRekeyHorizon_lt_iff_lt_precisionThreshold s hσ hΔ he hTmiss.le
  have h4 := le_openfheRekeyHorizon_iff_precisionThreshold_le s hσ hΔ he hTmiss.le
  have hmono := (openfheRekeyHorizon_strictMono_sigma (s := s) hΔ he).monotoneOn
  have h5 := passive_feasibility_iff_at_max (Qbar := Tmiss) hmono hσ.le
  exact ⟨h1, and_congr h2 h3, h4, h5.trans h4⟩

/-- Active-game interior cadence window (`apte:prop:window` combined with `apte:eq:tstar`,
`main.tex:409, 439`): with stealthy acceleration $a_s \ge 1$ and $a_s T_{\min} < T_{\mathrm{miss}}$,
there exists an interior cadence $T \in [T_{\min}, T_{\mathrm{miss}})$ denying stealthy
compromise ($a_s T < H_{\mathrm{rk}}$) while static flooding fails ($H_{\mathrm{rk}} <
T_{\mathrm{miss}}$) iff $\Delta$ lies strictly between the active lower edge
$\Delta(a_s T_{\min})$ and the static-sufficiency ceiling $\Delta(T_{\mathrm{miss}})$. -/
theorem proposition_precision_window_active_interior {σmax Δ s e Tmin Tmiss a_s : ℝ}
    (hσ : 0 < σmax) (hΔ : 0 < Δ) (he : 0 < e) (hTmin : 0 < Tmin) (has : 1 ≤ a_s)
    (hT : a_s * Tmin < Tmiss) :
    ((∃ T : ℝ, Tmin ≤ T ∧ T < Tmiss ∧ a_s * T < openfheRekeyHorizon σmax Δ s e) ∧
      openfheRekeyHorizon σmax Δ s e < Tmiss) ↔
    (precisionThreshold σmax s e (a_s * Tmin) < Δ ∧
      Δ < precisionThreshold σmax s e Tmiss) := by
  have has_pos : 0 < a_s := by linarith
  have haT_pos : 0 < a_s * Tmin := mul_pos has_pos hTmin
  have hTmiss_pos : 0 < Tmiss := haT_pos.trans hT
  have hlo := lt_openfheRekeyHorizon_iff_precisionThreshold_lt s hσ hΔ he haT_pos
  have hhi := openfheRekeyHorizon_lt_iff_lt_precisionThreshold s hσ hΔ he hTmiss_pos.le
  constructor
  · rintro ⟨⟨T, hTge, _, hsafe⟩, hfail⟩
    have hlt : a_s * Tmin < openfheRekeyHorizon σmax Δ s e :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hTge has_pos.le) hsafe
    exact ⟨hlo.mp hlt, hhi.mp hfail⟩
  · rintro ⟨h1, h2⟩
    have hlt := hlo.mpr h1
    have hfail := hhi.mpr h2
    refine ⟨⟨Tmin, le_rfl, ?_, hlt⟩, hfail⟩
    nlinarith

/-- The relative width $\Delta_{\mathrm{hi}} / \Delta_{\mathrm{lo}} = \sqrt{T_{\mathrm{miss}} /
T_{\min}}$ depends only on the mission-to-minimum-interval ratio, independent of
$\sigma_{\max}, s, e$ (robustness of the window, `apte:prop:window`, `main.tex:409`). -/
theorem precisionThreshold_ratio {σmax s e Tmin Tmiss : ℝ}
    (hσ : 0 < σmax) (he : 0 < e) (hTmin : 0 < Tmin) (hTmiss : 0 ≤ Tmiss) :
    precisionThreshold σmax s e Tmiss / precisionThreshold σmax s e Tmin =
      Real.sqrt (Tmiss / Tmin) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hc : 0 < 12 * (2 : ℝ) ^ s := by positivity
  have hfac : e / σmax ≠ 0 := (div_pos he hσ).ne'
  unfold precisionThreshold
  rw [mul_div_mul_left _ _ hfac, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [hc.ne', hTmin.ne']

/-- Window edge sensitivity in topology tolerance (`apte:subsec:exp_map`, `main.tex:513`):
a smaller control-tolerable flooding $\sigma_{\max}$ shifts the precision threshold strictly
upward. -/
theorem precisionThreshold_anti_sigmaMax {σ₁ σ₂ s e H : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (he : 0 < e) (hH : 0 < H) :
    precisionThreshold σ₂ s e H < precisionThreshold σ₁ s e H := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hsqrt : 0 < Real.sqrt (12 * (2 : ℝ) ^ s * H) := Real.sqrt_pos.mpr (by positivity)
  unfold precisionThreshold
  refine mul_lt_mul_of_pos_right ?_ hsqrt
  exact div_lt_div_of_pos_left he hσ₁ hσ

/-- Window edge sensitivity in decryption error magnitude $e$: larger error shifts thresholds
strictly upward. -/
theorem precisionThreshold_strictMono_e {σmax s e₁ e₂ H : ℝ}
    (hσ : 0 < σmax) (he : e₁ < e₂) (hH : 0 < H) :
    precisionThreshold σmax s e₁ H < precisionThreshold σmax s e₂ H := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hsqrt : 0 < Real.sqrt (12 * (2 : ℝ) ^ s * H) := Real.sqrt_pos.mpr (by positivity)
  unfold precisionThreshold
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right he hσ) hsqrt

/-- Window edge sensitivity in security target $s$: higher statistical security shifts thresholds
strictly upward. -/
theorem precisionThreshold_strictMono_s {σmax s₁ s₂ e H : ℝ}
    (hσ : 0 < σmax) (he : 0 < e) (hs : s₁ < s₂) (hH : 0 < H) :
    precisionThreshold σmax s₁ e H < precisionThreshold σmax s₂ e H := by
  have hpow₁ : (0 : ℝ) < (2 : ℝ) ^ s₁ := Real.rpow_pos_of_pos (by norm_num) s₁
  have hpow_lt : (2 : ℝ) ^ s₁ < (2 : ℝ) ^ s₂ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
  unfold precisionThreshold
  refine mul_lt_mul_of_pos_left ?_ (div_pos he hσ)
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

end PrecisionWindowProp

section SecurabilityFloorCor

/-- **Corollary 1 (Securability floor)** (`apte:cor:floor`, `main.tex:416–419`):
For $\sigma_{\max} > 0$, $e > 0$, and $\Delta > 0$:
1. $H_{\mathrm{rk}} < 1 \iff (\sigma_{\max} \Delta)^2 < 12 \cdot 2^s e^2 \iff
   \Delta < \Delta_{\min}$.
2. Below $\Delta_{\min}$, neither any admissible static flooding $\sigma \in [0, \sigma_{\max}]$
   nor any re-key cadence $T \ge 1$ (under any leakage rate $\lambda \ge 1$) keeps the key secret
   for even a single cycle. -/
theorem corollary_securability_floor {σmax Δ s e : ℝ}
    (hσ : 0 < σmax) (hΔ : 0 < Δ) (he : 0 < e) :
    (openfheRekeyHorizon σmax Δ s e < 1 ↔ (σmax * Δ) ^ 2 < 12 * (2 : ℝ) ^ s * e ^ 2) ∧
    (openfheRekeyHorizon σmax Δ s e < 1 ↔ Δ < securabilityFloor σmax s e) ∧
    (Δ < securabilityFloor σmax s e →
      ¬ passiveAdmissibleSafe (fun σ ↦ openfheRekeyHorizon σ Δ s e) 1 σmax ∧
      ∀ T : ℝ, 1 ≤ T → ∀ lam : ℝ, 1 ≤ lam → openfheRekeyHorizon σmax Δ s e < lam * T) := by
  have h1 : openfheRekeyHorizon σmax Δ s e < 1 ↔ (σmax * Δ) ^ 2 < 12 * (2 : ℝ) ^ s * e ^ 2 := by
    simpa [one_mul] using (openfheRekeyHorizon_lt_iff_mul_lt (σmax := σmax) (Δ := Δ) (s := s)
      (H := 1) he)
  have h2 : openfheRekeyHorizon σmax Δ s e < 1 ↔ Δ < securabilityFloor σmax s e :=
    openfheRekeyHorizon_lt_iff_lt_precisionThreshold s hσ hΔ he (by norm_num)
  refine ⟨h1, h2, fun hlt ↦ ?_⟩
  have hHlt : openfheRekeyHorizon σmax Δ s e < 1 := h2.mpr hlt
  have hmono := (openfheRekeyHorizon_strictMono_sigma (s := s) hΔ he).monotoneOn
  refine ⟨remark_passive_failure_of_large_budget hmono hσ.le hHlt, ?_⟩
  intro T hT lam hlam
  have hprod : (1 : ℝ) ≤ lam * T := by nlinarith
  exact lt_of_lt_of_le hHlt hprod

end SecurabilityFloorCor

section NumericalInstantiations

/-- Helper: exact simplification of `(2 : ℝ) ^ (a : ℝ)` powers used in Section 6.6. -/
private theorem rpow_two_sq (a : ℝ) : ((2 : ℝ) ^ a) ^ 2 = (2 : ℝ) ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- Helper: exact evaluation of `openfheRekeyHorizon` at $\Delta = 2^{37}$, $s = 30$,
$e = 2^{14}$ (`apte:subsec:flipit`, `apte:subsec:exp_map`, `main.tex:442, 513`). -/
theorem openfheRekeyHorizon_operatingPoint (σmax : ℝ) :
    openfheRekeyHorizon σmax ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) =
      σmax ^ 2 * (16384 / 3) := by
  have h14_pos : (0 : ℝ) < (2 : ℝ) ^ (14 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [openfheRekeyHorizon_eq_iff_mul_eq h14_pos, mul_pow, rpow_two_sq, rpow_two_sq]
  have h58 : (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (2 * (14 : ℝ)) = (2 : ℝ) ^ (58 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have h74 : (2 : ℝ) ^ (2 * (37 : ℝ)) = (65536 : ℝ) * (2 : ℝ) ^ (58 : ℝ) := by
    rw [show (2 : ℝ) * 37 = 16 + 58 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (16 : ℝ) = (65536 : ℝ) by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
  calc
    σmax ^ 2 * (2 : ℝ) ^ (2 * (37 : ℝ))
      = σmax ^ 2 * ((65536 : ℝ) * (2 : ℝ) ^ (58 : ℝ)) := by rw [h74]
    _ = σmax ^ 2 * (16384 / 3) * (12 * ((2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (2 * (14 : ℝ)))) := by
        rw [h58]; ring
    _ = σmax ^ 2 * (16384 / 3) * (12 * (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (2 * (14 : ℝ))) := by ring

/-- Exact recovery horizons $H_{\mathrm{rk}}$ at the operating point $\Delta = 2^{37}$,
$s = 30$, $e = 2^{14}$ (`apte:subsec:flipit`, `apte:subsec:exp_map`, `main.tex:442, 513`):
torus $491.52 \approx 492$, ring $1966.08 \approx 1966$, and complete $3072$ (exact). -/
theorem operatingPoint_rekeyHorizons :
    openfheRekeyHorizon (3 / 10) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) = 49152 / 100 ∧
    openfheRekeyHorizon (3 / 5) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) = 49152 / 25 ∧
    openfheRekeyHorizon (3 / 4) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) = 3072 := by
  simp only [openfheRekeyHorizon_operatingPoint]
  norm_num

/-- Helper: exact squaring formula for `securabilityFloor` at $s = 30$, $e = 2^{14}$. -/
private theorem securabilityFloor_sq_paper (σmax : ℝ) :
    (securabilityFloor σmax 30 ((2 : ℝ) ^ (14 : ℝ))) ^ 2 =
      (12 / σmax ^ 2) * (2 : ℝ) ^ (58 : ℝ) := by
  unfold securabilityFloor
  rw [precisionThreshold_sq (by norm_num), div_pow, rpow_two_sq]
  have hsum : (2 : ℝ) ^ (2 * (14 : ℝ)) * (2 : ℝ) ^ (30 : ℝ) = (2 : ℝ) ^ (58 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  calc
    (2 : ℝ) ^ (2 * (14 : ℝ)) / σmax ^ 2 * (12 * (2 : ℝ) ^ (30 : ℝ) * 1)
      = (12 / σmax ^ 2) * ((2 : ℝ) ^ (2 * (14 : ℝ)) * (2 : ℝ) ^ (30 : ℝ)) := by ring
    _ = (12 / σmax ^ 2) * (2 : ℝ) ^ (58 : ℝ) := by rw [hsum]

/-- Helper: bracket `securabilityFloor σmax 30 (2^14)` strictly between `2^a` and `2^b` from
pure rational inequalities on `12 / σmax^2`. -/
private theorem securabilityFloor_paper_bounds_of_sq {σmax : ℝ} (hσ : 0 < σmax)
    {a b : ℕ} (ha : 29 ≤ a) (hb : 29 ≤ b)
    (hlo : (2 : ℝ) ^ (2 * a - 58) < 12 / σmax ^ 2)
    (hhi : 12 / σmax ^ 2 < (2 : ℝ) ^ (2 * b - 58)) :
    (2 : ℝ) ^ (a : ℝ) < securabilityFloor σmax 30 ((2 : ℝ) ^ (14 : ℝ)) ∧
    securabilityFloor σmax 30 ((2 : ℝ) ^ (14 : ℝ)) < (2 : ℝ) ^ (b : ℝ) := by
  have hpos : 0 < securabilityFloor σmax 30 ((2 : ℝ) ^ (14 : ℝ)) :=
    precisionThreshold_pos hσ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  have hsq := securabilityFloor_sq_paper σmax
  have h58_pos : (0 : ℝ) < (2 : ℝ) ^ (58 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_sq : ∀ k : ℕ, 29 ≤ k →
      ((2 : ℝ) ^ (k : ℝ)) ^ 2 = (2 : ℝ) ^ (2 * k - 58) * (2 : ℝ) ^ (58 : ℝ) := by
    intro k hk
    rw [rpow_two_sq, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hnat : (2 * k - 58 : ℕ) + 58 = 2 * k := by omega
    have hcast : ((2 * k - 58 : ℕ) : ℝ) + 58 = 2 * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have ha_sq := hpow_sq a ha
  have hb_sq := hpow_sq b hb
  have ha_pos : (0 : ℝ) < (2 : ℝ) ^ (a : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hb_pos : (0 : ℝ) < (2 : ℝ) ^ (b : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq_lo : ((2 : ℝ) ^ (a : ℝ)) ^ 2 < (securabilityFloor σmax 30 ((2 : ℝ) ^ (14 : ℝ))) ^ 2 := by
    rw [ha_sq, hsq]
    exact mul_lt_mul_of_pos_right hlo h58_pos
  have hsq_hi : (securabilityFloor σmax 30 ((2 : ℝ) ^ (14 : ℝ))) ^ 2 < ((2 : ℝ) ^ (b : ℝ)) ^ 2 := by
    rw [hb_sq, hsq]
    exact mul_lt_mul_of_pos_right hhi h58_pos
  constructor <;> nlinarith

/-- Corollary 1 (`apte:cor:floor`, `main.tex:418`): for the ring ($\sigma_{\max} = 0.6$),
$s = 30$, $e = 2^{14}$, the securability floor satisfies $2^{31} < \Delta_{\min} < 2^{32}$. -/
theorem securabilityFloor_ring_bounds :
    (2 : ℝ) ^ (31 : ℝ) < securabilityFloor (3 / 5) 30 ((2 : ℝ) ^ (14 : ℝ)) ∧
    securabilityFloor (3 / 5) 30 ((2 : ℝ) ^ (14 : ℝ)) < (2 : ℝ) ^ (32 : ℝ) :=
  securabilityFloor_paper_bounds_of_sq (by norm_num) (a := 31) (b := 32)
    (by omega) (by omega) (by norm_num) (by norm_num)

/-- Corollary 1 (`apte:cor:floor`, `main.tex:418`): for the torus ($\sigma_{\max} = 0.3$),
$s = 30$, $e = 2^{14}$, the securability floor satisfies $2^{32} < \Delta_{\min} < 2^{33}$. -/
theorem securabilityFloor_torus_bounds :
    (2 : ℝ) ^ (32 : ℝ) < securabilityFloor (3 / 10) 30 ((2 : ℝ) ^ (14 : ℝ)) ∧
    securabilityFloor (3 / 10) 30 ((2 : ℝ) ^ (14 : ℝ)) < (2 : ℝ) ^ (33 : ℝ) :=
  securabilityFloor_paper_bounds_of_sq (by norm_num) (a := 32) (b := 33)
    (by omega) (by omega) (by norm_num) (by norm_num)

/-- Corollary 1 (`apte:cor:floor`, `main.tex:418`): for the complete graph
($\sigma_{\max} = 0.75$), $s = 30$, $e = 2^{14}$, the securability floor satisfies
$2^{31} < \Delta_{\min} < 2^{32}$. -/
theorem securabilityFloor_complete_bounds :
    (2 : ℝ) ^ (31 : ℝ) < securabilityFloor (3 / 4) 30 ((2 : ℝ) ^ (14 : ℝ)) ∧
    securabilityFloor (3 / 4) 30 ((2 : ℝ) ^ (14 : ℝ)) < (2 : ℝ) ^ (32 : ℝ) :=
  securabilityFloor_paper_bounds_of_sq (by norm_num) (a := 31) (b := 32)
    (by omega) (by omega) (by norm_num) (by norm_num)

/-- Cross-topology ordering of securability floors (`apte:cor:floor`, `apte:subsec:exp_map`,
`main.tex:418, 513`): $\Delta_{\min}(\text{complete}) < \Delta_{\min}(\text{ring}) <
\Delta_{\min}(\text{torus})$ and $\Delta_{\min}(\text{torus}) = 2 \Delta_{\min}(\text{ring})$. -/
theorem securabilityFloor_topology_order (s : ℝ) {e : ℝ} (he : 0 < e) :
    securabilityFloor (3 / 4) s e < securabilityFloor (3 / 5) s e ∧
    securabilityFloor (3 / 5) s e < securabilityFloor (3 / 10) s e ∧
    securabilityFloor (3 / 10) s e = 2 * securabilityFloor (3 / 5) s e := by
  refine ⟨precisionThreshold_anti_sigmaMax (by norm_num) (by norm_num) he (by norm_num),
    precisionThreshold_anti_sigmaMax (by norm_num) (by norm_num) he (by norm_num), ?_⟩
  unfold securabilityFloor precisionThreshold
  ring

/-- Reference parameter set ($\Delta = 2^{59}$, `apte:subsec:exp_map`, `main.tex:513`) lies deep
in the static-sufficiency regime ($H_{\mathrm{rk}} \ge 10^4$) for every topology with
$\sigma_{\max} \ge 0.3$. -/
theorem referencePrecision_static_suffices {σmax : ℝ} (hσ : 3 / 10 ≤ σmax) :
    10000 ≤ openfheRekeyHorizon σmax ((2 : ℝ) ^ (59 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) := by
  have hσ_pos : 0 < σmax := by linarith
  have h59_pos : (0 : ℝ) < (2 : ℝ) ^ (59 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h14_pos : (0 : ℝ) < (2 : ℝ) ^ (14 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hmono := (openfheRekeyHorizon_strictMono_sigma (s := 30) h59_pos h14_pos).monotoneOn
  have hle : openfheRekeyHorizon (3 / 10) ((2 : ℝ) ^ (59 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) ≤
      openfheRekeyHorizon σmax ((2 : ℝ) ^ (59 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) :=
    hmono (by norm_num) hσ_pos.le hσ
  have htor : (10000 : ℝ) ≤
      openfheRekeyHorizon (3 / 10) ((2 : ℝ) ^ (59 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) := by
    have h60 : (2 : ℝ) ^ (60 : ℝ) = ((2 : ℝ) ^ (60 : ℕ)) := by
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hval : openfheRekeyHorizon (3 / 10) ((2 : ℝ) ^ (59 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) =
        (3 / 10 : ℝ) ^ 2 / 12 * (2 : ℝ) ^ (60 : ℝ) := by
      rw [openfheRekeyHorizon_eq_iff_mul_eq h14_pos, mul_pow, rpow_two_sq, rpow_two_sq]
      have h58 : (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (2 * (14 : ℝ)) = (2 : ℝ) ^ (58 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
      have h118 : (2 : ℝ) ^ (2 * (59 : ℝ)) = (2 : ℝ) ^ (60 : ℝ) * (2 : ℝ) ^ (58 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
      calc
        (3 / 10 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (59 : ℝ))
          = (3 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ (60 : ℝ) * (2 : ℝ) ^ (58 : ℝ)) := by rw [h118]
        _ = (3 / 10 : ℝ) ^ 2 / 12 * (2 : ℝ) ^ (60 : ℝ) *
            (12 * ((2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (2 * (14 : ℝ)))) := by rw [h58]; ring
        _ = (3 / 10 : ℝ) ^ 2 / 12 * (2 : ℝ) ^ (60 : ℝ) *
            (12 * (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (2 * (14 : ℝ))) := by ring
    rw [hval, h60]
    norm_num
  exact htor.trans hle

/-- Joint non-vacuity witness for Proposition 2 (`apte:prop:window`) and Corollary 1
(`apte:cor:floor`): at the operating point $\Delta = 2^{37}$, all three topologies sit strictly
inside the re-keying window for $T_{\min} = 100$ and $T_{\mathrm{miss}} = 10000$. -/
theorem precision_window_nonvacuity :
    classifyPrecisionRegime (3 / 10) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) 100 10000 =
      .rekeyWindow ∧
    classifyPrecisionRegime (3 / 5) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) 100 10000 =
      .rekeyWindow ∧
    classifyPrecisionRegime (3 / 4) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) 100 10000 =
      .rekeyWindow := by
  obtain ⟨htor, hring, hcomp⟩ := operatingPoint_rekeyHorizons
  refine ⟨?_, ?_, ?_⟩
  · unfold classifyPrecisionRegime; rw [htor]; norm_num
  · unfold classifyPrecisionRegime; rw [hring]; norm_num
  · unfold classifyPrecisionRegime; rw [hcomp]; norm_num

end NumericalInstantiations

end Papers.arxiv_2607_12742
