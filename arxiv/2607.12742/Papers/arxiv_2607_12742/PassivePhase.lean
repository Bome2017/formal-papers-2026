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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 1: The Passive Baseline and OpenFHE Noise-Flooding Law

Formalizes Section 5 (`apte:sec:phase1`) — including Proposition 1 (`apte:prop:passive`) and
Remark 1 (`apte:rem:passive_calibration`) — together with the OpenFHE noise-flooding law and
re-key horizon identity (`apte:eq:hrk`, `apte:eq:flood`) of Damera and Baras,
*Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control* (`arXiv:2607.12742`).

## Main definitions

- `passiveSafeSet`: set of nonnegative flooding levels $\sigma \ge 0$ achieving
  $Q_{\mathrm{break}}(\sigma) \ge \overline{Q}$.
- `passiveAdmissibleSafe`: existence of an admissible flooding $\sigma \in [0, \sigma_{\max}]$
  securing the key against observation budget $\overline{Q}$.
- `openfheRekeyHorizon`: deployed OpenFHE re-key horizon
  $H_{\mathrm{rk}}(\sigma_{\max}, \Delta, s, e) = (\sigma_{\max} \Delta)^2 / (12 \cdot 2^s e^2)$
  (`apte:eq:hrk`).
- `openfheFloodingLevel`: deployed OpenFHE flooding curve
  $\sigma_{\mathrm{flood}}(\tau) = \sqrt{12 \tau} \cdot 2^{s/2} (e / \Delta)$ (`apte:eq:flood`).

## Main results

- `passive_adversary_bestResponse`: spending the full observation budget $\overline{Q}$ is
  always a best response for a passive adversary with budget-monotone success.
- `passive_feasibility_iff_at_max`: pure-monotonicity feasibility criterion
  `passiveAdmissibleSafe Qbreak Qbar σmax ↔ Qbar ≤ Qbreak σmax`.
- `proposition_passive_baseline`: Proposition 1 (`apte:prop:passive`), proving existence and
  uniqueness of the Stackelberg-optimal flooding $\sigma^\star$ and its admissibility equivalence
  $\sigma^\star \le \sigma_{\max}$.
- `remark_passive_failure_of_large_budget`: Remark 1 (`apte:rem:passive_calibration`), showing
  static infeasibility whenever $Q_{\mathrm{break}}(\sigma_{\max}) < \overline{Q}$.
- `openfheFloodingLevel_le_iff_le_rekeyHorizon`, `passive_baseline_openfhe`: exact inversion
  between `apte:eq:flood` and `apte:eq:hrk` and closed-form instantiation of Proposition 1.
-/

public section

namespace Papers.arxiv_2607_12742

section PassiveBaseline

/-- Set of nonnegative flooding commitments $\sigma \ge 0$ that secure the key against a passive
adversary budget $\overline{Q}$, i.e. $Q_{\mathrm{break}}(\sigma) \ge \overline{Q}$
(`apte:prop:passive`, `main.tex:350`). -/
def passiveSafeSet (Qbreak : ℝ → ℝ) (Qbar : ℝ) : Set ℝ :=
  {σ : ℝ | 0 ≤ σ ∧ Qbar ≤ Qbreak σ}

/-- The passive baseline keeps the key secret within the control-tolerable flooding budget
$\sigma_{\max}$ iff there exists $\sigma \in [0, \sigma_{\max}]$ with
$Q_{\mathrm{break}}(\sigma) \ge \overline{Q}$ (`apte:prop:passive`, `main.tex:350`). -/
def passiveAdmissibleSafe (Qbreak : ℝ → ℝ) (Qbar σmax : ℝ) : Prop :=
  ∃ σ ∈ Set.Icc 0 σmax, Qbar ≤ Qbreak σ

/-- Stackelberg-optimal passive flooding commitment
$\sigma^\star = \inf\{\sigma \ge 0 \mid Q_{\mathrm{break}}(\sigma) \ge \overline{Q}\}$
(`apte:prop:passive`, `main.tex:350`). -/
noncomputable def optimalPassiveFlooding (Qbreak : ℝ → ℝ) (Qbar : ℝ) : ℝ :=
  sInf (passiveSafeSet Qbreak Qbar)

/-- Proof step of Proposition 1 (`apte:prop:passive`, `main.tex:354`): when the passive
adversary's success/payoff `uA σ` is monotonically increasing in its observation budget
$Q \in [0, \overline{Q}]$, spending the full budget $\overline{Q}$ is a best response to every
committed flooding level $\sigma$. -/
theorem passive_adversary_bestResponse {uA : ℝ → ℝ → ℝ} {Qbar : ℝ}
    (hQ : 0 ≤ Qbar) (σ : ℝ) (hmono : MonotoneOn (uA σ) (Set.Icc 0 Qbar)) :
    ∀ Q ∈ Set.Icc 0 Qbar, uA σ Q ≤ uA σ Qbar := by
  intro Q hQmem
  exact hmono hQmem ⟨hQ, le_rfl⟩ hQmem.2

/-- Pure-monotonicity feasibility criterion: for any monotonically increasing
$Q_{\mathrm{break}}$ on $[0, \infty)$ and $\sigma_{\max} \ge 0$, an admissible static flooding
exists iff $Q_{\mathrm{break}}(\sigma_{\max}) \ge \overline{Q}$. -/
theorem passive_feasibility_iff_at_max {Qbreak : ℝ → ℝ} {Qbar σmax : ℝ}
    (hmono : MonotoneOn Qbreak (Set.Ici 0)) (hσ : 0 ≤ σmax) :
    passiveAdmissibleSafe Qbreak Qbar σmax ↔ Qbar ≤ Qbreak σmax := by
  constructor
  · rintro ⟨σ, ⟨hσ0, hσle⟩, hQ⟩
    exact hQ.trans (hmono hσ0 hσ hσle)
  · intro hQ
    exact ⟨σmax, ⟨hσ, le_rfl⟩, hQ⟩

/-- Stackelberg characterization whenever `passiveSafeSet Qbreak Qbar` has a least element
`σstar`: `σstar` is unique, uniquely minimizes every strictly increasing control cost over
key-secrecy-preserving floodings, and the passive baseline is admissible iff
`σstar ≤ σmax` (`apte:prop:passive`, `main.tex:348–355`). -/
theorem passive_stackelberg_of_isLeast {Qbreak : ℝ → ℝ} {Qbar σstar : ℝ}
    (hleast : IsLeast (passiveSafeSet Qbreak Qbar) σstar) :
    (∀ σ', IsLeast (passiveSafeSet Qbreak Qbar) σ' → σ' = σstar) ∧
    (∀ cost : ℝ → ℝ, StrictMonoOn cost (Set.Ici 0) →
      (∀ σ ∈ passiveSafeSet Qbreak Qbar, cost σstar ≤ cost σ) ∧
      (∀ σ ∈ passiveSafeSet Qbreak Qbar, cost σ ≤ cost σstar → σ = σstar)) ∧
    (∀ σmax : ℝ, passiveAdmissibleSafe Qbreak Qbar σmax ↔ σstar ≤ σmax) := by
  refine ⟨fun σ' hσ' ↦ hσ'.unique hleast, ?_, ?_⟩
  · intro cost hcost
    refine ⟨?_, ?_⟩
    · intro σ hσ
      exact hcost.monotoneOn hleast.1.1 hσ.1 (hleast.2 hσ)
    · intro σ hσ hle
      by_contra hne
      have hlt : σstar < σ := lt_of_le_of_ne (hleast.2 hσ) (Ne.symm hne)
      have hclt : cost σstar < cost σ := hcost hleast.1.1 hσ.1 hlt
      linarith
  · intro σmax
    constructor
    · rintro ⟨σ, ⟨hσ0, hσle⟩, hQ⟩
      exact (hleast.2 ⟨hσ0, hQ⟩).trans hσle
    · intro hle
      exact ⟨σstar, ⟨hleast.1.1, hle⟩, hleast.1.2⟩

/-- **Proposition 1 (Passive baseline)** (`apte:prop:passive`, `main.tex:348–355`):
Let $Q_{\mathrm{break}}(\sigma)$ be monotonically increasing and continuous on $[0, \infty)$,
and attain at least $\overline{Q}$. Then $\sigma^\star = \inf\{\sigma \ge 0 \mid
Q_{\mathrm{break}}(\sigma) \ge \overline{Q}\}$ is the unique smallest flooding achieving
$Q_{\mathrm{break}}(\sigma) \ge \overline{Q}$, uniquely minimizes every strictly increasing
control cost among key-preserving commitments, and the passive baseline keeps the key secret
within $\sigma_{\max} \ge 0$ if and only if $\sigma^\star \le \sigma_{\max}$ (equivalently
$Q_{\mathrm{break}}(\sigma_{\max}) \ge \overline{Q}$). -/
theorem proposition_passive_baseline {Qbreak : ℝ → ℝ} {Qbar σmax : ℝ}
    (hmono : MonotoneOn Qbreak (Set.Ici 0))
    (hcont : ContinuousOn Qbreak (Set.Ici 0))
    (hne : (passiveSafeSet Qbreak Qbar).Nonempty)
    (hσmax : 0 ≤ σmax) :
    IsLeast (passiveSafeSet Qbreak Qbar) (optimalPassiveFlooding Qbreak Qbar) ∧
    (∀ cost : ℝ → ℝ, StrictMonoOn cost (Set.Ici 0) →
      (∀ σ ∈ passiveSafeSet Qbreak Qbar,
        cost (optimalPassiveFlooding Qbreak Qbar) ≤ cost σ) ∧
      (∀ σ ∈ passiveSafeSet Qbreak Qbar,
        cost σ ≤ cost (optimalPassiveFlooding Qbreak Qbar) →
          σ = optimalPassiveFlooding Qbreak Qbar)) ∧
    (passiveAdmissibleSafe Qbreak Qbar σmax ↔ optimalPassiveFlooding Qbreak Qbar ≤ σmax) ∧
    (passiveAdmissibleSafe Qbreak Qbar σmax ↔ Qbar ≤ Qbreak σmax) := by
  have hclosed : IsClosed (passiveSafeSet Qbreak Qbar) := by
    have heq : passiveSafeSet Qbreak Qbar = Set.Ici (0 : ℝ) ∩ Qbreak ⁻¹' Set.Ici Qbar := rfl
    rw [heq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hbdd : BddBelow (passiveSafeSet Qbreak Qbar) := ⟨0, fun _ hσ ↦ hσ.1⟩
  have hmem : optimalPassiveFlooding Qbreak Qbar ∈ passiveSafeSet Qbreak Qbar :=
    hclosed.csInf_mem hne hbdd
  have hleast : IsLeast (passiveSafeSet Qbreak Qbar) (optimalPassiveFlooding Qbreak Qbar) :=
    ⟨hmem, fun _ hσ ↦ csInf_le hbdd hσ⟩
  obtain ⟨_, hopt, hfeas⟩ := passive_stackelberg_of_isLeast hleast
  exact ⟨hleast, hopt, hfeas σmax, passive_feasibility_iff_at_max hmono hσmax⟩

/-- **Remark 1** (`apte:rem:passive_calibration`, `main.tex:357–360`): when the passive adversary's
horizon budget $\overline{Q}$ exceeds $Q_{\mathrm{break}}(\sigma_{\max})$, no admissible static
flooding commitment $\sigma \in [0, \sigma_{\max}]$ keeps the key secret. -/
theorem remark_passive_failure_of_large_budget {Qbreak : ℝ → ℝ} {Qbar σmax : ℝ}
    (hmono : MonotoneOn Qbreak (Set.Ici 0)) (hσmax : 0 ≤ σmax)
    (hfail : Qbreak σmax < Qbar) :
    ¬ passiveAdmissibleSafe Qbreak Qbar σmax := by
  rw [passive_feasibility_iff_at_max hmono hσmax]
  linarith

end PassiveBaseline

section OpenFHELaw

/-- OpenFHE re-key horizon (in cycles) at control-tolerable flooding $\sigma_{\max}$, scale
$\Delta$, security parameter $s$, and ciphertext decryption error magnitude $e$:
$H_{\mathrm{rk}} = Q_{\mathrm{break}}(\sigma_{\max}) =
(\sigma_{\max} \Delta)^2 / (12 \cdot 2^s e^2)$ (`apte:eq:hrk`, `main.tex:384`). -/
noncomputable def openfheRekeyHorizon (σmax Δ s e : ℝ) : ℝ :=
  (σmax * Δ) ^ 2 / (12 * (2 : ℝ) ^ s * e ^ 2)

/-- OpenFHE message-domain noise flooding required for $s$-bit statistical security against
$\tau$ decryption observations:
$\sigma_{\mathrm{flood}}(\tau) = \sqrt{12 \tau} \cdot 2^{s/2} \cdot (e / \Delta)$
(`apte:eq:flood`, `main.tex:389`). -/
noncomputable def openfheFloodingLevel (τ Δ s e : ℝ) : ℝ :=
  Real.sqrt (12 * τ) * (2 : ℝ) ^ (s / 2) * (e / Δ)

/-- The denominator $12 \cdot 2^s e^2$ of `openfheRekeyHorizon` is strictly positive for
$e > 0$. -/
theorem openfhe_denom_pos (s : ℝ) {e : ℝ} (he : 0 < e) :
    0 < 12 * (2 : ℝ) ^ s * e ^ 2 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  positivity

/-- Clearing the positive denominator $12 \cdot 2^s e^2$ of `openfheRekeyHorizon`. -/
theorem openfheRekeyHorizon_mul_denom (σmax Δ s : ℝ) {e : ℝ} (he : 0 < e) :
    openfheRekeyHorizon σmax Δ s e * (12 * (2 : ℝ) ^ s * e ^ 2) = (σmax * Δ) ^ 2 := by
  unfold openfheRekeyHorizon
  exact div_mul_cancel₀ _ (openfhe_denom_pos s he).ne'

/-- Inequality characterization of `openfheRekeyHorizon` after clearing its positive denominator. -/
theorem openfheRekeyHorizon_lt_iff_mul_lt {σmax Δ s e H : ℝ} (he : 0 < e) :
    openfheRekeyHorizon σmax Δ s e < H ↔ (σmax * Δ) ^ 2 < H * (12 * (2 : ℝ) ^ s * e ^ 2) := by
  unfold openfheRekeyHorizon
  exact div_lt_iff₀ (openfhe_denom_pos s he)

/-- Equality characterization of `openfheRekeyHorizon` after clearing its positive denominator. -/
theorem openfheRekeyHorizon_eq_iff_mul_eq {σmax Δ s e H : ℝ} (he : 0 < e) :
    openfheRekeyHorizon σmax Δ s e = H ↔ (σmax * Δ) ^ 2 = H * (12 * (2 : ℝ) ^ s * e ^ 2) := by
  unfold openfheRekeyHorizon
  exact div_eq_iff (openfhe_denom_pos s he).ne'

/-- Nonnegativity of `openfheRekeyHorizon`. -/
theorem openfheRekeyHorizon_nonneg (σmax Δ s e : ℝ) :
    0 ≤ openfheRekeyHorizon σmax Δ s e := by
  unfold openfheRekeyHorizon
  have hpow : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  positivity

/-- Positivity of `openfheRekeyHorizon` for positive parameters. -/
theorem openfheRekeyHorizon_pos {σmax Δ s e : ℝ}
    (hσ : 0 < σmax) (hΔ : 0 < Δ) (he : 0 < e) :
    0 < openfheRekeyHorizon σmax Δ s e := by
  unfold openfheRekeyHorizon
  have hden := openfhe_denom_pos s he
  positivity

/-- Nonnegativity of `openfheFloodingLevel` for nonnegative $\tau, e$ and positive $\Delta$. -/
theorem openfheFloodingLevel_nonneg {τ Δ s e : ℝ} (hΔ : 0 < Δ) (he : 0 ≤ e) :
    0 ≤ openfheFloodingLevel τ Δ s e := by
  unfold openfheFloodingLevel
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (s / 2) := Real.rpow_pos_of_pos (by norm_num) (s / 2)
  positivity

/-- Squaring identity for `openfheFloodingLevel`. -/
theorem openfheFloodingLevel_sq {τ Δ s e : ℝ} (hτ : 0 ≤ τ) :
    (openfheFloodingLevel τ Δ s e) ^ 2 = 12 * τ * (2 : ℝ) ^ s * (e / Δ) ^ 2 := by
  unfold openfheFloodingLevel
  have h2 : ((2 : ℝ) ^ (s / 2)) ^ 2 = (2 : ℝ) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    (Real.sqrt (12 * τ) * (2 : ℝ) ^ (s / 2) * (e / Δ)) ^ 2
      = Real.sqrt (12 * τ) ^ 2 * ((2 : ℝ) ^ (s / 2)) ^ 2 * (e / Δ) ^ 2 := by ring
    _ = 12 * τ * (2 : ℝ) ^ s * (e / Δ) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), h2]

/-- Exact equivalence between the deployed OpenFHE flooding curve (`apte:eq:flood`, `main.tex:389`)
and the re-key horizon (`apte:eq:hrk`, `main.tex:384`):
$\sigma_{\mathrm{flood}}(\tau) \le \sigma_{\max} \iff \tau \le H_{\mathrm{rk}}(\sigma_{\max})$. -/
theorem openfheFloodingLevel_le_iff_le_rekeyHorizon {σmax τ Δ s e : ℝ}
    (hσ : 0 ≤ σmax) (hτ : 0 ≤ τ) (hΔ : 0 < Δ) (he : 0 < e) :
    openfheFloodingLevel τ Δ s e ≤ σmax ↔ τ ≤ openfheRekeyHorizon σmax Δ s e := by
  have hfl_nonneg : 0 ≤ openfheFloodingLevel τ Δ s e :=
    openfheFloodingLevel_nonneg hΔ he.le
  have hsq_iff : openfheFloodingLevel τ Δ s e ≤ σmax ↔
      (openfheFloodingLevel τ Δ s e) ^ 2 ≤ σmax ^ 2 := by
    constructor
    · intro h
      exact pow_le_pow_left₀ hfl_nonneg h 2
    · intro h
      nlinarith [sq_nonneg (openfheFloodingLevel τ Δ s e - σmax)]
  rw [hsq_iff, openfheFloodingLevel_sq hτ, openfheRekeyHorizon]
  have hden : 0 < 12 * (2 : ℝ) ^ s * e ^ 2 := openfhe_denom_pos s he
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  rw [le_div_iff₀ hden, div_pow]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h hΔ2.le
    have h1 : 12 * τ * (2 : ℝ) ^ s * (e ^ 2 / Δ ^ 2) * Δ ^ 2 =
        τ * (12 * (2 : ℝ) ^ s * e ^ 2) := by
      field_simp [hΔ.ne']
    have h2 : σmax ^ 2 * Δ ^ 2 = (σmax * Δ) ^ 2 := by ring
    linarith
  · intro h
    have hdiv := div_le_div_of_nonneg_right h hΔ2.le
    have h1 : τ * (12 * (2 : ℝ) ^ s * e ^ 2) / Δ ^ 2 =
        12 * τ * (2 : ℝ) ^ s * (e ^ 2 / Δ ^ 2) := by
      field_simp [hΔ.ne']
    have h2 : (σmax * Δ) ^ 2 / Δ ^ 2 = σmax ^ 2 := by
      field_simp [hΔ.ne']
    linarith

/-- Left inverse: $H_{\mathrm{rk}}(\sigma_{\mathrm{flood}}(\tau)) = \tau$ (`apte:eq:hrk`,
`apte:eq:flood`). -/
theorem openfheRekeyHorizon_openfheFloodingLevel {τ Δ s e : ℝ}
    (hτ : 0 ≤ τ) (hΔ : 0 < Δ) (he : 0 < e) :
    openfheRekeyHorizon (openfheFloodingLevel τ Δ s e) Δ s e = τ := by
  have hden : (12 * (2 : ℝ) ^ s * e ^ 2) ≠ 0 := (openfhe_denom_pos s he).ne'
  unfold openfheRekeyHorizon
  rw [mul_pow, openfheFloodingLevel_sq hτ, div_pow]
  field_simp [hΔ.ne', hden]

/-- Right inverse: $\sigma_{\mathrm{flood}}(H_{\mathrm{rk}}(\sigma_{\max})) = \sigma_{\max}$
(`apte:eq:hrk`, `apte:eq:flood`). -/
theorem openfheFloodingLevel_openfheRekeyHorizon {σmax Δ s e : ℝ}
    (hσ : 0 ≤ σmax) (hΔ : 0 < Δ) (he : 0 < e) :
    openfheFloodingLevel (openfheRekeyHorizon σmax Δ s e) Δ s e = σmax := by
  have h1 : openfheFloodingLevel (openfheRekeyHorizon σmax Δ s e) Δ s e ≤ σmax :=
    (openfheFloodingLevel_le_iff_le_rekeyHorizon hσ
      (openfheRekeyHorizon_nonneg σmax Δ s e) hΔ he).mpr le_rfl
  have h2 : σmax ≤ openfheFloodingLevel (openfheRekeyHorizon σmax Δ s e) Δ s e := by
    have hfl_nonneg := openfheFloodingLevel_nonneg (τ := openfheRekeyHorizon σmax Δ s e)
      (s := s) hΔ he.le
    have hsq : (openfheFloodingLevel (openfheRekeyHorizon σmax Δ s e) Δ s e) ^ 2 = σmax ^ 2 := by
      rw [openfheFloodingLevel_sq (openfheRekeyHorizon_nonneg σmax Δ s e), openfheRekeyHorizon]
      have hden : (12 * (2 : ℝ) ^ s * e ^ 2) ≠ 0 := (openfhe_denom_pos s he).ne'
      rw [mul_pow, div_pow]
      field_simp [hΔ.ne', hden]
    nlinarith
  exact le_antisymm h1 h2

/-- `openfheRekeyHorizon` is strictly increasing in $\sigma \ge 0$ for $\Delta, e > 0$. -/
theorem openfheRekeyHorizon_strictMono_sigma {Δ s e : ℝ} (hΔ : 0 < Δ) (he : 0 < e) :
    StrictMonoOn (fun σ ↦ openfheRekeyHorizon σ Δ s e) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  unfold openfheRekeyHorizon
  have hden := openfhe_denom_pos s he
  refine div_lt_div_of_pos_right ?_ hden
  have h1 : 0 ≤ σ₁ * Δ := mul_nonneg hσ₁ hΔ.le
  have h2 : σ₁ * Δ < σ₂ * Δ := mul_lt_mul_of_pos_right hlt hΔ
  nlinarith

/-- `openfheRekeyHorizon` is continuous in $\sigma$. -/
theorem openfheRekeyHorizon_continuous_sigma (Δ s e : ℝ) :
    Continuous (fun σ ↦ openfheRekeyHorizon σ Δ s e) := by
  unfold openfheRekeyHorizon
  fun_prop

/-- Closed-form instantiation of Proposition 1 (`apte:prop:passive`, `main.tex:348–355`) for the
OpenFHE noise-flooding law (`apte:eq:hrk`, `apte:eq:flood`): for $\Delta, e > 0$ and
$\overline{Q}, \sigma_{\max} \ge 0$, the unique Stackelberg-optimal flooding is
$\sigma^\star = \sigma_{\mathrm{flood}}(\overline{Q})$, and the passive baseline succeeds iff
$\sigma_{\mathrm{flood}}(\overline{Q}) \le \sigma_{\max}$ iff
$\overline{Q} \le H_{\mathrm{rk}}(\sigma_{\max}, \Delta, s, e)$. -/
theorem passive_baseline_openfhe {Qbar σmax Δ s e : ℝ}
    (hQ : 0 ≤ Qbar) (hσmax : 0 ≤ σmax) (hΔ : 0 < Δ) (he : 0 < e) :
    IsLeast (passiveSafeSet (fun σ ↦ openfheRekeyHorizon σ Δ s e) Qbar)
      (openfheFloodingLevel Qbar Δ s e) ∧
    (passiveAdmissibleSafe (fun σ ↦ openfheRekeyHorizon σ Δ s e) Qbar σmax ↔
      openfheFloodingLevel Qbar Δ s e ≤ σmax) ∧
    (passiveAdmissibleSafe (fun σ ↦ openfheRekeyHorizon σ Δ s e) Qbar σmax ↔
      Qbar ≤ openfheRekeyHorizon σmax Δ s e) := by
  have hleast : IsLeast (passiveSafeSet (fun σ ↦ openfheRekeyHorizon σ Δ s e) Qbar)
      (openfheFloodingLevel Qbar Δ s e) := by
    refine ⟨⟨openfheFloodingLevel_nonneg hΔ he.le, ?_⟩, ?_⟩
    · dsimp only
      rw [openfheRekeyHorizon_openfheFloodingLevel hQ hΔ he]
    · intro σ ⟨hσ0, hσQ⟩
      exact (openfheFloodingLevel_le_iff_le_rekeyHorizon hσ0 hQ hΔ he).mpr hσQ
  have hfeas := (passive_stackelberg_of_isLeast hleast).2.2 σmax
  have hmono : MonotoneOn (fun σ ↦ openfheRekeyHorizon σ Δ s e) (Set.Ici 0) :=
    (openfheRekeyHorizon_strictMono_sigma hΔ he).monotoneOn
  exact ⟨hleast, hfeas, passive_feasibility_iff_at_max hmono hσmax⟩

/-- Concrete non-vacuity witness for Proposition 1 (`apte:prop:passive`) on the ring operating
point ($\sigma_{\max} = 0.6$, $\Delta = 2^{37}$, $s = 30$, $e = 2^{14}$): a budget of
$\overline{Q} = 1000$ cycles is passively securable, while $\overline{Q} = 2000$ cycles is not. -/
theorem passive_baseline_nonvacuity :
    passiveAdmissibleSafe
      (fun σ ↦ openfheRekeyHorizon σ ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)))
      1000 (3 / 5) ∧
    ¬ passiveAdmissibleSafe
      (fun σ ↦ openfheRekeyHorizon σ ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)))
      2000 (3 / 5) := by
  have hΔ : (0 : ℝ) < (2 : ℝ) ^ (37 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have he : (0 : ℝ) < (2 : ℝ) ^ (14 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hH : openfheRekeyHorizon (3 / 5) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) =
      49152 / 25 := by
    unfold openfheRekeyHorizon
    have h37 : ((2 : ℝ) ^ (37 : ℝ)) ^ 2 = (2 : ℝ) ^ (74 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h14 : ((2 : ℝ) ^ (14 : ℝ)) ^ 2 = (2 : ℝ) ^ (28 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hsum : (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (28 : ℝ) = (2 : ℝ) ^ (58 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hdiv : (2 : ℝ) ^ (74 : ℝ) / (2 : ℝ) ^ (58 : ℝ) = (2 : ℝ) ^ (16 : ℝ) := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
    have h16 : (2 : ℝ) ^ (16 : ℝ) = (65536 : ℝ) := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [mul_pow, h37, h14]
    calc
      (3 / 5 : ℝ) ^ 2 * (2 : ℝ) ^ (74 : ℝ) / (12 * (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (28 : ℝ))
        = (3 / 5 : ℝ) ^ 2 / 12 * ((2 : ℝ) ^ (74 : ℝ) /
            ((2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (28 : ℝ))) := by ring
      _ = (3 / 5 : ℝ) ^ 2 / 12 * (65536 : ℝ) := by rw [hsum, hdiv, h16]
      _ = 49152 / 25 := by norm_num
  have hmono := (openfheRekeyHorizon_strictMono_sigma (s := 30) hΔ he).monotoneOn
  rw [passive_feasibility_iff_at_max hmono (by norm_num),
    passive_feasibility_iff_at_max hmono (by norm_num), hH]
  norm_num

end OpenFHELaw

end Papers.arxiv_2607_12742
