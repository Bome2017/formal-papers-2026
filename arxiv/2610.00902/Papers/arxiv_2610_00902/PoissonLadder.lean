module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00902.Defs
public import Papers.arxiv_2610_00902.OptimalStopping
public import Papers.arxiv_2610_00902.ForwardSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite Poisson Ladder, Thresholds, Anticipation, and No-Foresight (`arXiv:2610.00902`)

Formalization of the finite-rung (`\bar n \in \mathbb{N}`) Poisson ladder extension from
`§9.1–9.2` (`sec:ladder`, `sec:anticipation`), `§11` (`sec:noforesight`, Eq. (11.1)),
and Appendix B.2 (`app:ladder`) of `huggingface-mfg-v4.tex` under
standard Lean axioms (the infinite-rung `\bar n = \infty` truncation limit lives in
`Papers.arxiv_2610_00902.InfiniteLadder`):

* **Ladder functionals and finite ladder (`def:ladder`)**: searching mass `ladderSearchingMass`,
  jump intensity integral `ladderJumpInt`, gain kernel `ladderBeta`, and finite ladder values
  `finiteLadderX`, `finiteLadderW`, `finiteLadderG` defined by downward recursion from `nBar`.
* **Rung independence (`lem:A`) and triangular representation (`lem:rep-lad`)**: ODE
  characterization, uniqueness (`eq_finiteLadderX_of_ode`), non-attacker rung invariance
  (`lem_A_finite`), and integral gain representations (`lem_rep_lad_finite_top`,
  `lem_rep_lad_finite_step`, `lem_rep_lad_finite`).
* **Threshold results**: collective guarantee (`prop_guarantee_finite`), no-attack onset
  characterization and bistable wedge (`prop_onset_gain_iff`, `prop_onset_finite`,
  `prop_onset_gap`), and strict negativity at `\pi = 0` (`thm_pi0lad_finite`).
* **Anticipation reversal (`sec:anticipation`) and no-foresight (Eq. (11.1))**:
  closed-form top-rung gain (`finiteLadderG_top_zero_a`), budget-horizon sign reversal
  (`anticipation_budget_reversal`), two-hazard discrete continuation (`cnContinuation`,
  `cnObstacleValue`), and exact `\pi`-affinity (`finiteLadderG_affine_pi`).
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory Set Filter
open scoped intervalIntegral Topology

/-! ### 1. Ladder Functionals and Finite Ladder (`def:ladder`) -/

section LadderDefinitions

/-- Searching mass on the Poisson ladder: `S_t = \Att_t + \theta (M_t - \Att_t)` (`def:ladder`). -/
def ladderSearchingMass (Att M : ℝ → ℝ) (θ t : ℝ) : ℝ := Att t + θ * (M t - Att t)

theorem ladderSearchingMass_def (Att M : ℝ → ℝ) (θ : ℝ) :
    ladderSearchingMass Att M θ = fun t ↦ Att t + θ * (M t - Att t) := by rfl

theorem ladderSearchingMass_apply (Att M : ℝ → ℝ) (θ t : ℝ) :
    ladderSearchingMass Att M θ t = Att t + θ * (M t - Att t) := by rfl

@[simp, grind =] theorem ladderSearchingMass_zero_theta (Att M : ℝ → ℝ) (t : ℝ) :
    ladderSearchingMass Att M 0 t = Att t := by simp [ladderSearchingMass_apply]

@[simp, grind =] theorem ladderSearchingMass_one_theta (Att M : ℝ → ℝ) (t : ℝ) :
    ladderSearchingMass Att M 1 t = M t := by simp [ladderSearchingMass_apply]

theorem ladderSearchingMass_nonneg {Att M : ℝ → ℝ} {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hAtt : 0 ≤ Att t) (hM : 0 ≤ M t) : 0 ≤ ladderSearchingMass Att M θ t := by
  rw [show ladderSearchingMass Att M θ t = (1 - θ) * Att t + θ * M t by
    rw [ladderSearchingMass_apply]; ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hAtt) (mul_nonneg hθ0 hM)

theorem continuousOn_ladderSearchingMass {Att M : ℝ → ℝ} {θ : ℝ} {s : Set ℝ}
    (hAtt : ContinuousOn Att s) (hM : ContinuousOn M s) :
    ContinuousOn (ladderSearchingMass Att M θ) s :=
  (hAtt.add (continuousOn_const.mul (hM.sub hAtt))).congr fun _ _ ↦ ladderSearchingMass_apply ..

/-- Cumulative discovery jump intensity over `[t, s]`, `\int_t^s c S_u\,du`. -/
noncomputable def ladderJumpInt (Att M : ℝ → ℝ) (c θ t s : ℝ) : ℝ :=
  ∫ u in t..s, c * ladderSearchingMass Att M θ u

theorem ladderJumpInt_def (Att M : ℝ → ℝ) (c θ : ℝ) :
    ladderJumpInt Att M c θ = fun t s ↦ ∫ u in t..s, c * ladderSearchingMass Att M θ u := by rfl

theorem ladderJumpInt_apply (Att M : ℝ → ℝ) (c θ t s : ℝ) :
    ladderJumpInt Att M c θ t s = ∫ u in t..s, c * ladderSearchingMass Att M θ u := by rfl

@[simp, grind =] theorem ladderJumpInt_self (Att M : ℝ → ℝ) (c θ t : ℝ) :
    ladderJumpInt Att M c θ t t = 0 := by rw [ladderJumpInt_apply, intervalIntegral.integral_same]

@[simp, grind =] theorem ladderJumpInt_zero_rate (Att M : ℝ → ℝ) (θ t s : ℝ) :
    ladderJumpInt Att M 0 θ t s = 0 := by simp [ladderJumpInt_apply]

@[simp, grind =] theorem ladderJumpInt_zero_fun (M : ℝ → ℝ) (c t s : ℝ) :
    ladderJumpInt (fun _ ↦ 0) M c 0 t s = 0 := by simp [ladderJumpInt_apply]

theorem ladderJumpInt_nonneg {Att M : ℝ → ℝ} {c θ t s : ℝ} (hc : 0 ≤ c)
    (hS : ∀ u ∈ uIcc t s, 0 ≤ ladderSearchingMass Att M θ u) (hts : t ≤ s) :
    0 ≤ ladderJumpInt Att M c θ t s := by
  rw [ladderJumpInt_apply]
  exact intervalIntegral.integral_nonneg hts fun u hu ↦ mul_nonneg hc (hS u (uIcc_of_le hts ▸ hu))

/-- Rung source term `\beta_n(s, \tau)` in Eq. (9.3) (`lem:rep-lad`). -/
noncomputable def ladderBeta (Att M : ℝ → ℝ) (π ψ_n η a ε h s τ : ℝ) : ℝ :=
  (ψ_n + η) * π * h * Real.exp (-phiInterval Att a s τ) + ε * a * socialValue π h M s - η * h

theorem ladderBeta_def (Att M : ℝ → ℝ) (π ψ_n η a ε h : ℝ) :
    ladderBeta Att M π ψ_n η a ε h = fun s τ ↦
      (ψ_n + η) * π * h * Real.exp (-phiInterval Att a s τ) +
        ε * a * socialValue π h M s - η * h := by rfl

theorem ladderBeta_apply (Att M : ℝ → ℝ) (π ψ_n η a ε h s τ : ℝ) :
    ladderBeta Att M π ψ_n η a ε h s τ =
      (ψ_n + η) * π * h * Real.exp (-phiInterval Att a s τ) +
        ε * a * socialValue π h M s - η * h := by rfl

@[simp, grind =] theorem ladderBeta_zero_pi (Att M : ℝ → ℝ) (ψ_n η a ε h s τ : ℝ) :
    ladderBeta Att M 0 ψ_n η a ε h s τ = -(η * h) := by simp [ladderBeta_apply, socialValue_apply]

/-- Pointwise bound `\beta_n(s, \tau) \le B_n(s)` (`lem:rep-lad`). -/
theorem ladderBeta_le_bracket {Att M : ℝ → ℝ} {π ψ_n η a ε h s τ : ℝ} (hsτ : s ≤ τ)
    (hψ : 0 ≤ ψ_n + η) (hπ : 0 ≤ π) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hAtt : ∀ u ∈ Icc s τ, 0 ≤ Att u) :
    ladderBeta Att M π ψ_n η a ε h s τ ≤ bracket π ψ_n η a ε h M s := by
  have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (phiInterval_nonneg ha (fun u hu ↦ hAtt u (uIcc_of_le hsτ ▸ hu)) hsτ)))
    (mul_nonneg (mul_nonneg hψ hπ) hh)
  rw [ladderBeta_apply, bracket_eq_socialValue]; linarith

private noncomputable def finiteLadderXDown (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (nBar : ℕ)
    (π η a ε h c θ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, τ => attackerValue Att M π (ψ nBar) η a ε h t τ
  | d + 1, t, τ =>
    let n := nBar - (d + 1)
    (1 - π) * h *
        Real.exp (-((ψ n + η) * (τ - t) + phiInterval Att a t τ + ladderJumpInt Att M c θ t τ)) +
      ∫ s in t..τ,
        Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s + ladderJumpInt Att M c θ t s)) *
          ((ψ n + a * Att s) * h + ε * a * socialValue π h M s +
            c * ladderSearchingMass Att M θ s *
              finiteLadderXDown Att M ψ nBar π η a ε h c θ d s τ)

/-- Finite Poisson ladder attacker value `X_n(t, τ)` for top rung `nBar : ℕ` (`def:ladder`). -/
noncomputable def finiteLadderX (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (nBar : ℕ)
    (π η a ε h c θ : ℝ) (n : ℕ) (t τ : ℝ) : ℝ :=
  finiteLadderXDown Att M ψ nBar π η a ε h c θ (nBar - n) t τ

theorem finiteLadderX_of_le (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) {nBar n : ℕ} (hn : nBar ≤ n)
    (π η a ε h c θ t τ : ℝ) :
    finiteLadderX Att M ψ nBar π η a ε h c θ n t τ =
      attackerValue Att M π (ψ nBar) η a ε h t τ := by
  rw [finiteLadderX, Nat.sub_eq_zero_of_le hn, finiteLadderXDown]

theorem finiteLadderX_step (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) {nBar n : ℕ} (hn : n < nBar)
    (π η a ε h c θ t τ : ℝ) :
    finiteLadderX Att M ψ nBar π η a ε h c θ n t τ = (1 - π) * h *
          Real.exp (-((ψ n + η) * (τ - t) + phiInterval Att a t τ +
            ladderJumpInt Att M c θ t τ)) + ∫ s in t..τ,
          Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s +
            ladderJumpInt Att M c θ t s)) *
            ((ψ n + a * Att s) * h + ε * a * socialValue π h M s +
              c * ladderSearchingMass Att M θ s *
                finiteLadderX Att M ψ nBar π η a ε h c θ (n + 1) s τ) := by
  have hd : nBar - n = (nBar - (n + 1)) + 1 := by omega
  have hidx : nBar - ((nBar - (n + 1)) + 1) = n := by omega
  rw [finiteLadderX, hd, finiteLadderXDown, hidx]; rfl

@[simp, grind =] theorem finiteLadderX_self (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (nBar : ℕ)
    (π η a ε h c θ : ℝ) (n : ℕ) (τ : ℝ) :
    finiteLadderX Att M ψ nBar π η a ε h c θ n τ τ = (1 - π) * h := by
  rcases le_or_gt nBar n with hn | hn
  · rw [finiteLadderX_of_le Att M ψ hn, attackerValue_self]
  · rw [finiteLadderX_step Att M ψ hn, ladderJumpInt_self, phiInterval_self]; simp

/-- Non-attacker value on rung `n` of the finite Poisson ladder (`lem:A`), identically `W_0`. -/
noncomputable def finiteLadderW (Att : ℝ → ℝ) (π a h : ℝ) (_n : ℕ) (t τ : ℝ) : ℝ :=
  nonAttackerValue Att π a h t τ

theorem finiteLadderW_def (Att : ℝ → ℝ) (π a h : ℝ) :
    finiteLadderW Att π a h = fun _ t τ ↦ nonAttackerValue Att π a h t τ := by rfl

theorem finiteLadderW_apply (Att : ℝ → ℝ) (π a h : ℝ) (n : ℕ) (t τ : ℝ) :
    finiteLadderW Att π a h n t τ = nonAttackerValue Att π a h t τ := by rfl

@[simp, grind =] theorem finiteLadderW_self (Att : ℝ → ℝ) (π a h : ℝ) (n : ℕ) (τ : ℝ) :
    finiteLadderW Att π a h n τ τ = (1 - π) * h := by
  rw [finiteLadderW_apply, nonAttackerValue_self]

/-- Finite Poisson ladder attack gain `G_n(t, τ) := X_n(t, τ) - W_0(t, τ)`. -/
noncomputable def finiteLadderG (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (nBar : ℕ)
    (π η a ε h c θ : ℝ) (n : ℕ) (t τ : ℝ) : ℝ :=
  finiteLadderX Att M ψ nBar π η a ε h c θ n t τ - nonAttackerValue Att π a h t τ

theorem finiteLadderG_def (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (nBar : ℕ) (π η a ε h c θ : ℝ) :
    finiteLadderG Att M ψ nBar π η a ε h c θ = fun n t τ ↦
      finiteLadderX Att M ψ nBar π η a ε h c θ n t τ - nonAttackerValue Att π a h t τ := by rfl

theorem finiteLadderG_apply (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (nBar : ℕ)
    (π η a ε h c θ : ℝ) (n : ℕ) (t τ : ℝ) :
    finiteLadderG Att M ψ nBar π η a ε h c θ n t τ =
      finiteLadderX Att M ψ nBar π η a ε h c θ n t τ - nonAttackerValue Att π a h t τ := by rfl

@[simp, grind =] theorem finiteLadderG_self (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (nBar : ℕ)
    (π η a ε h c θ : ℝ) (n : ℕ) (τ : ℝ) :
    finiteLadderG Att M ψ nBar π η a ε h c θ n τ τ = 0 := by
  rw [finiteLadderG_apply, finiteLadderX_self, nonAttackerValue_self, sub_self]

end LadderDefinitions

/-! ### 2. Finite Ladder ODE Engine, `lem:A`, and `lem:rep-lad` -/

section FiniteLadderODEs

private lemma hasDerivAt_Ioo_of_Icc {f : ℝ → ℝ} {f' t₀ τ t : ℝ} (ht : t ∈ Ioo t₀ τ)
    (h : HasDerivWithinAt f f' (Icc t₀ τ) t) : HasDerivAt f f' t :=
  h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma integral_hasDerivWithinAt_Icc {f : ℝ → ℝ} {t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hf : ContinuousOn f (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ ∫ u in t₀..r, f u) (f t) (Icc t₀ τ) t := by
  have : Fact (t ∈ Icc t₀ τ) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.intervalIntegrable_of_Icc (μ := volume) ht₀τ).mono_set
      (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) ht))
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hf : ContinuousOn f (Icc t₀ τ)) : ContinuousOn (fun r ↦ ∫ u in t₀..r, f u) (Icc t₀ τ) := by
  simpa [uIcc_of_le ht₀τ] using
    intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc (μ := volume) ht₀τ) left_mem_uIcc

private lemma integral_nonpos_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x ≤ 0) : ∫ x in a..b, f x ≤ 0 := by
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hab fun x hx ↦ neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at hnn; linarith

private lemma integral_neg_of_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hneg : ∀ x ∈ Icc a b, f x < 0) : ∫ x in a..b, f x < 0 := by
  have hpos := intervalIntegral.integral_pos hab hf.neg
    (fun x hx ↦ neg_nonneg.mpr (hneg x ⟨hx.1.le, hx.2⟩).le)
    ⟨a, left_mem_Icc.mpr hab.le, neg_pos.mpr (hneg a (left_mem_Icc.mpr hab.le))⟩
  change 0 < ∫ x in a..b, -f x at hpos; rw [intervalIntegral.integral_neg] at hpos; linarith

private lemma continuousOn_scaled_socialValue {M : ℝ → ℝ} {π a ε h : ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) : ContinuousOn (fun r ↦ ε * a * socialValue π h M r) s :=
  ((continuousOn_const (c := ε * a * (π * h))).mul hM).congr fun _ _ ↦ by
    simp only [socialValue_apply, Pi.mul_apply]; ring

theorem continuousOn_phiInterval_right {Att : ℝ → ℝ} {a t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) :
    ContinuousOn (fun s ↦ phiInterval Att a t s) (Icc t τ) :=
  (continuousOn_primitive_Icc htτ (continuousOn_const.mul hAtt)).congr fun _ _ ↦
    phiInterval_apply ..

theorem continuousOn_ladderJumpInt_right {Att M : ℝ → ℝ} {c θ t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    ContinuousOn (fun s ↦ ladderJumpInt Att M c θ t s) (Icc t τ) :=
  (continuousOn_primitive_Icc htτ
    (continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM))).congr
    fun _ _ ↦ ladderJumpInt_apply ..

theorem continuousOn_ladderLam {Att M : ℝ → ℝ} {k a c θ : ℝ} {s : Set ℝ}
    (hAtt : ContinuousOn Att s) (hM : ContinuousOn M s) :
    ContinuousOn (fun u ↦ k + a * Att u + c * ladderSearchingMass Att M θ u) s :=
  (continuousOn_const.add (continuousOn_const.mul hAtt)).add
    (continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM))

theorem continuousOn_ladderKernel_Icc {Att M : ℝ → ℝ} {ψ_n η a c θ t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    ContinuousOn (fun s ↦ Real.exp (-((ψ_n + η) * (s - t) + phiInterval Att a t s +
      ladderJumpInt Att M c θ t s))) (Icc t τ) :=
  Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul
    (continuousOn_id.sub continuousOn_const)).add (continuousOn_phiInterval_right htτ hAtt)).add
      (continuousOn_ladderJumpInt_right htτ hAtt hM)).neg

theorem continuousOn_ladderBase {Att M : ℝ → ℝ} {r_n π a ε h : ℝ} {s : Set ℝ}
    (hAtt : ContinuousOn Att s) (hM : ContinuousOn M s) :
    ContinuousOn (fun u ↦ (r_n + a * Att u) * h + ε * a * socialValue π h M u) s :=
  ((continuousOn_const.add (continuousOn_const.mul hAtt)).mul continuousOn_const).add
    (continuousOn_scaled_socialValue hM)

/-- Continuity of `ladderBeta` in `s ∈ [t, τ]` along continuous `Att` and `M`. -/
theorem continuousOn_ladderBeta {Att M : ℝ → ℝ} {π ψ_n η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    ContinuousOn (fun s ↦ ladderBeta Att M π ψ_n η a ε h s τ) (Icc t τ) := by
  have hexp : ContinuousOn (fun s ↦ Real.exp (-phiInterval Att a s τ)) (Icc t τ) := by
    refine (Real.continuous_exp.comp_continuousOn ((continuousOn_phiInterval_right (a := a) htτ
      hAtt).sub (continuousOn_const (c := phiInterval Att a t τ)))).congr fun s hs ↦ ?_
    have hint := hAtt.intervalIntegrable_of_Icc (μ := volume) htτ
    have hadd := phiInterval_add Att a
      (hint.mono_set (uIcc_of_le htτ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr htτ) hs))
      (hint.mono_set (uIcc_of_le htτ ▸ Set.uIcc_subset_Icc hs (right_mem_Icc.mpr htτ)))
    simp only [Function.comp_apply, Pi.sub_apply]; congr 1; linarith
  exact (((continuousOn_const.mul hexp).add (continuousOn_scaled_socialValue hM)).sub
    continuousOn_const).congr fun _ _ ↦ ladderBeta_apply ..

private lemma eq_zero_of_backward_linear_ode {D c : ℝ → ℝ} {t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hD_cont : ContinuousOn D (Icc t₀ τ)) (hc_cont : ContinuousOn c (Icc t₀ τ))
    (hD_term : D τ = 0) (hD_deriv : ∀ t ∈ Ioo t₀ τ, HasDerivAt D (c t * D t) t) :
    EqOn D (fun _ ↦ 0) (Icc t₀ τ) := by
  let F : ℝ → ℝ := fun r ↦ Real.exp (-(∫ u in t₀..r, c u)) * D r
  have hF_cont : ContinuousOn F (Icc t₀ τ) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_primitive_Icc ht₀τ hc_cont).neg).mul
      hD_cont
  have hF_has : ∀ t ∈ interior (Icc t₀ τ), HasDerivAt F 0 t := fun t ht ↦ by
    rw [interior_Icc] at ht
    exact ((hasDerivAt_Ioo_of_Icc ht (integral_hasDerivWithinAt_Icc ht₀τ hc_cont
      (Ioo_subset_Icc_self ht))).neg.exp.mul (hD_deriv t ht)).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₀ τ) hF_cont
    (fun t ht ↦ (hF_has t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hF_has t ht).deriv])
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ τ) hF_cont
    (fun t ht ↦ (hF_has t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hF_has t ht).deriv])
  intro t ht
  have h0 : F t = 0 := by
    simpa [F, hD_term] using le_antisymm (hmono ht (right_mem_Icc.mpr ht₀τ) ht.2)
      (hanti ht (right_mem_Icc.mpr ht₀τ) ht.2)
  exact (mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _)

/-- Backward linear ODE variation-of-constants functional on `[t, τ]`. -/
noncomputable def backwardLinear (lam f : ℝ → ℝ) (vτ t τ : ℝ) : ℝ :=
  vτ * Real.exp (-(∫ u in t..τ, lam u)) + ∫ s in t..τ, Real.exp (-(∫ u in t..s, lam u)) * f s

theorem backwardLinear_apply (lam f : ℝ → ℝ) (vτ t τ : ℝ) :
    backwardLinear lam f vτ t τ =
      vτ * Real.exp (-(∫ u in t..τ, lam u)) +
        ∫ s in t..τ, Real.exp (-(∫ u in t..s, lam u)) * f s := by rfl

theorem backwardLinear_ladder_eq {Att M g : ℝ → ℝ} {k a c θ vτ t₀ τ r : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (hr : r ∈ Icc t₀ τ) :
    backwardLinear (fun u ↦ k + a * Att u + c * ladderSearchingMass Att M θ u) g vτ r τ =
      vτ * Real.exp (-(k * (τ - r) + phiInterval Att a r τ + ladderJumpInt Att M c θ r τ)) +
        ∫ s in r..τ, Real.exp (-(k * (s - r) + phiInterval Att a r s +
          ladderJumpInt Att M c θ r s)) * g s := by
  have hint : ∀ s ∈ Icc t₀ τ, ∫ u in r..s, (k + a * Att u + c * ladderSearchingMass Att M θ u) =
      k * (s - r) + phiInterval Att a r s + ladderJumpInt Att M c θ r s := fun s hs ↦ by
    have hsub := uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc hr hs
    have h2 : IntervalIntegrable (fun u ↦ a * Att u) volume r s :=
      ((continuousOn_const.mul hAtt).intervalIntegrable_of_Icc ht₀τ).mono_set hsub
    have h3 : IntervalIntegrable (fun u ↦ c * ladderSearchingMass Att M θ u) volume r s :=
      ((continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM)).intervalIntegrable_of_Icc
        ht₀τ).mono_set hsub
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add h2) h3,
      intervalIntegral.integral_add intervalIntegrable_const h2, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm, phiInterval_apply, ladderJumpInt_apply]
  rw [backwardLinear_apply, hint τ (right_mem_Icc.mpr ht₀τ)]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [hint s ((uIcc_subset_Icc hr (right_mem_Icc.mpr ht₀τ)) hs)]

theorem hasDerivWithinAt_backwardLinear {lam f : ℝ → ℝ} {vτ t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hlam : ContinuousOn lam (Icc t₀ τ)) (hf : ContinuousOn f (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ backwardLinear lam f vτ r τ)
      (lam t * backwardLinear lam f vτ t τ - f t) (Icc t₀ τ) t := by
  let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, lam u
  let q : ℝ → ℝ := fun s ↦ Real.exp (-g s) * f s
  have heq : EqOn (fun r ↦ backwardLinear lam f vτ r τ)
      (fun r ↦ Real.exp (g r) * (vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..r, q s)))
      (Icc t₀ τ) := fun r hr ↦ by
    have hlam_int := hlam.intervalIntegrable_of_Icc (μ := volume) ht₀τ
    have hexp_sub : ∀ s ∈ Icc t₀ τ,
        Real.exp (-(∫ u in r..s, lam u)) = Real.exp (g r) * Real.exp (-g s) := fun s hs ↦ by
      have hsub := (intervalIntegral.integral_interval_sub_left
        (hlam_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hs))
        (hlam_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr))).symm
      rw [hsub, ← Real.exp_add]; congr 1; ring
    have hint : (∫ s in r..τ, Real.exp (-(∫ u in r..s, lam u)) * f s) =
        Real.exp (g r) * ∫ s in r..τ, q s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [hexp_sub s ((uIcc_subset_Icc hr (right_mem_Icc.mpr ht₀τ)) hs)]; simp only [q]; ring
    have hq_int : IntervalIntegrable q volume t₀ τ := ((Real.continuous_exp.comp_continuousOn
      (continuousOn_primitive_Icc ht₀τ hlam).neg).mul hf).intervalIntegrable_of_Icc ht₀τ
    dsimp only
    rw [backwardLinear_apply, hexp_sub τ (right_mem_Icc.mpr ht₀τ), ← mul_assoc, mul_comm vτ,
      mul_assoc, hint, ← mul_add, (intervalIntegral.integral_interval_sub_left hq_int
        (hq_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr))).symm]
  have hd_inner := ((integral_hasDerivWithinAt_Icc ht₀τ ((Real.continuous_exp.comp_continuousOn
    (continuousOn_primitive_Icc ht₀τ hlam).neg).mul hf) ht).const_sub
    (∫ s in t₀..τ, q s)).const_add (vτ * Real.exp (-g τ))
  refine (((integral_hasDerivWithinAt_Icc ht₀τ hlam ht).exp.mul
    hd_inner).congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht).congr_deriv ?_
  have heqt := heq ht; dsimp only at heqt; rw [heqt]; dsimp only [q]
  have hexp1 : Real.exp (g t) * Real.exp (-g t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp (g t) * lam t *
          (vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s)) +
          Real.exp (g t) * -(Real.exp (-g t) * f t)
      = lam t * (Real.exp (g t) *
          (vτ * Real.exp (-g τ) + ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s))) -
          (Real.exp (g t) * Real.exp (-g t)) * f t := by ring
    _ = _ := by rw [hexp1, one_mul]

theorem eq_backwardLinear_of_ode {lam f V : ℝ → ℝ} {vτ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hlam : ContinuousOn lam (Icc t₀ τ)) (hf : ContinuousOn f (Icc t₀ τ))
    (hV_cont : ContinuousOn V (Icc t₀ τ)) (hV_term : V τ = vτ)
    (hV_ode : ∀ t ∈ Ioo t₀ τ, HasDerivAt V (lam t * V t - f t) t) :
    EqOn V (fun r ↦ backwardLinear lam f vτ r τ) (Icc t₀ τ) := fun t ht ↦ sub_eq_zero.mp <|
  eq_zero_of_backward_linear_ode (D := fun r ↦ V r - backwardLinear lam f vτ r τ) ht₀τ
    (hV_cont.sub fun _ hr ↦ (hasDerivWithinAt_backwardLinear ht₀τ hlam hf hr).continuousWithinAt)
    hlam (by rw [hV_term, backwardLinear_apply, intervalIntegral.integral_same]; simp)
    (fun r hr ↦ ((hV_ode r hr).sub (hasDerivAt_Ioo_of_Icc hr
      (hasDerivWithinAt_backwardLinear (vτ := vτ) ht₀τ hlam hf
        (Ioo_subset_Icc_self hr)))).congr_deriv (by ring)) ht

/-- `finiteLadderW` solves Eq. (9.1) for every rung `n : ℕ`. -/
theorem hasDerivWithinAt_finiteLadderW {Att M : ℝ → ℝ} {π a h c θ t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) (n : ℕ) :
    HasDerivWithinAt (fun r ↦ finiteLadderW Att π a h n r τ)
      (-(a * Att t) * (h - finiteLadderW Att π a h n t τ) - c * ladderSearchingMass Att M θ t *
          (finiteLadderW Att π a h (n + 1) t τ - finiteLadderW Att π a h n t τ))
      (Icc t₀ τ) t := by
  refine (hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h) ht₀τ hAtt ht).congr_deriv ?_
  simp only [finiteLadderW_apply, sub_self, mul_zero, sub_zero]

/-- **Lemma `lem:A` (finite ladder)**: `W_n ≡ W_0` is the unique continuous solution of
Eq. (9.1) on `[t₀, τ]` with terminal condition `W_n(\tau) = (1 - \pi) h`. -/
theorem lem_A_finite {Att M : ℝ → ℝ} {W : ℕ → ℝ → ℝ} {nBar : ℕ} {π a h c θ t₀ τ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hW_cont : ∀ n ≤ nBar, ContinuousOn (W n) (Icc t₀ τ))
    (hW_term : ∀ n ≤ nBar, W n τ = (1 - π) * h)
    (hW_top : ∀ t ∈ Ioo t₀ τ, HasDerivAt (W nBar) (-(a * Att t) * (h - W nBar t)) t)
    (hW_ode : ∀ n < nBar, ∀ t ∈ Ioo t₀ τ, HasDerivAt (W n)
        (-(a * Att t) * (h - W n t) -
          c * ladderSearchingMass Att M θ t * (W (n + 1) t - W n t)) t) :
    ∀ n ≤ nBar, EqOn (W n) (fun t ↦ nonAttackerValue Att π a h t τ) (Icc t₀ τ) := by
  have hd_ind : ∀ d n : ℕ, n + d = nBar →
      EqOn (W n) (fun t ↦ nonAttackerValue Att π a h t τ) (Icc t₀ τ) := by
    intro d; induction d with
    | zero =>
      intro n hn; obtain rfl : n = nBar := by omega
      exact eq_nonAttackerValue_of_ode ht₀τ hAtt (hW_cont n le_rfl) (hW_term n le_rfl) hW_top
    | succ d ih =>
      intro n hn; have h_lt : n < nBar := (by omega); have hnext := ih (n + 1) (by omega)
      exact fun t ht ↦ sub_eq_zero.mp <| eq_zero_of_backward_linear_ode
        (D := fun r ↦ W n r - nonAttackerValue Att π a h r τ) ht₀τ
        ((hW_cont n h_lt.le).sub (continuousOn_nonAttackerValue ht₀τ hAtt))
        (continuousOn_ladderLam (k := 0) (a := a) (c := c) (θ := θ) hAtt hM)
        (by rw [hW_term n h_lt.le, nonAttackerValue_self, sub_self])
        (fun r hr ↦ by
          refine ((hW_ode n h_lt r hr).sub (hasDerivAt_Ioo_of_Icc hr
            (hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h) ht₀τ hAtt
              (Ioo_subset_Icc_self hr)))).congr_deriv ?_
          rw [hnext (Ioo_subset_Icc_self hr)]; ring) ht
  exact fun n hn ↦ hd_ind (nBar - n) n (by omega)

private lemma finiteLadderXDown_continuous_and_deriv {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar : ℕ}
    {π η a ε h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) :
    ∀ d : ℕ, ContinuousOn (fun r ↦ finiteLadderXDown Att M ψ nBar π η a ε h c θ d r τ)
      (Icc t₀ τ) ∧ (∀ t ∈ Icc t₀ τ,
        HasDerivWithinAt (fun r ↦ finiteLadderXDown Att M ψ nBar π η a ε h c θ d r τ)
          (if d = 0 then
            (ψ nBar + a * Att t + η) * finiteLadderXDown Att M ψ nBar π η a ε h c θ 0 t τ -
              (ψ nBar + a * Att t) * h - ε * a * socialValue π h M t
          else let n := nBar - d
            (ψ n + a * Att t + η) * finiteLadderXDown Att M ψ nBar π η a ε h c θ d t τ -
              (ψ n + a * Att t) * h - ε * a * socialValue π h M t -
              c * ladderSearchingMass Att M θ t *
                (finiteLadderXDown Att M ψ nBar π η a ε h c θ (d - 1) t τ -
                  finiteLadderXDown Att M ψ nBar π η a ε h c θ d t τ)) (Icc t₀ τ) t) := by
  intro d; induction d with
  | zero =>
    refine ⟨continuousOn_attackerValue ht₀τ (hAtt.intervalIntegrable_of_Icc ht₀τ)
      (hM.intervalIntegrable_of_Icc ht₀τ), fun t ht ↦ ?_⟩
    simpa only [↓reduceIte, finiteLadderXDown] using
      hasDerivWithinAt_attackerValue (π := π) (ψ := ψ nBar) (η := η) (a := a) (ε := ε) (h := h)
        ht₀τ hAtt hM ht
  | succ d ih =>
    let n : ℕ := nBar - (d + 1)
    let lam : ℝ → ℝ := fun u ↦ (ψ n + η) + a * Att u + c * ladderSearchingMass Att M θ u
    let src : ℝ → ℝ := fun s ↦ (ψ n + a * Att s) * h + ε * a * socialValue π h M s +
      c * ladderSearchingMass Att M θ s * finiteLadderXDown Att M ψ nBar π η a ε h c θ d s τ
    have hlam_cont : ContinuousOn lam (Icc t₀ τ) := continuousOn_ladderLam hAtt hM
    have hsrc_cont : ContinuousOn src (Icc t₀ τ) := (continuousOn_ladderBase hAtt hM).add
      ((continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM)).mul ih.1)
    have heq : EqOn (fun r ↦ finiteLadderXDown Att M ψ nBar π η a ε h c θ (d + 1) r τ)
        (fun r ↦ backwardLinear lam src ((1 - π) * h) r τ) (Icc t₀ τ) := fun r hr ↦ by
      dsimp only [lam, src]; rw [backwardLinear_ladder_eq ht₀τ hAtt hM hr, finiteLadderXDown]
    have hderiv : ∀ t ∈ Icc t₀ τ,
        HasDerivWithinAt (fun r ↦ finiteLadderXDown Att M ψ nBar π η a ε h c θ (d + 1) r τ)
          ((ψ n + a * Att t + η) * finiteLadderXDown Att M ψ nBar π η a ε h c θ (d + 1) t τ -
            (ψ n + a * Att t) * h - ε * a * socialValue π h M t -
            c * ladderSearchingMass Att M θ t *
              (finiteLadderXDown Att M ψ nBar π η a ε h c θ d t τ -
                finiteLadderXDown Att M ψ nBar π η a ε h c θ (d + 1) t τ))
          (Icc t₀ τ) t := fun t ht ↦ by
      refine ((hasDerivWithinAt_backwardLinear (vτ := (1 - π) * h) ht₀τ hlam_cont hsrc_cont
        ht).congr_of_eventuallyEq_of_mem
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht).congr_deriv ?_
      have hval := heq ht; dsimp only at hval; rw [hval]; simp only [lam, src]; ring
    refine ⟨fun t ht ↦ (hderiv t ht).continuousWithinAt, fun t ht ↦ ?_⟩
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] using hderiv t ht

/-- Continuity of `finiteLadderX` on `[t₀, τ]` along continuous `Att` and `M`. -/
theorem continuousOn_finiteLadderX {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar : ℕ}
    {π η a ε h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (n : ℕ) :
    ContinuousOn (fun t ↦ finiteLadderX Att M ψ nBar π η a ε h c θ n t τ) (Icc t₀ τ) :=
  (finiteLadderXDown_continuous_and_deriv (ψ := ψ) (nBar := nBar) (π := π) (η := η) (a := a)
    (ε := ε) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM (nBar - n)).1

/-- Continuity of `finiteLadderG` on `[t₀, τ]` along continuous `Att` and `M`. -/
theorem continuousOn_finiteLadderG {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar : ℕ}
    {π η a ε h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (n : ℕ) :
    ContinuousOn (fun t ↦ finiteLadderG Att M ψ nBar π η a ε h c θ n t τ) (Icc t₀ τ) :=
  ((continuousOn_finiteLadderX ht₀τ hAtt hM n).sub
    (continuousOn_nonAttackerValue ht₀τ hAtt)).congr fun _ _ ↦ finiteLadderG_apply ..

/-- On or above the top rung `nBar`, `finiteLadderX` solves the no-jump ODE Eq. (3.5) within
`[t₀, τ]`. -/
theorem hasDerivWithinAt_finiteLadderX_top {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar n : ℕ}
    (hn : nBar ≤ n) {π η a ε h c θ t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ finiteLadderX Att M ψ nBar π η a ε h c θ n r τ)
      ((ψ nBar + a * Att t + η) * finiteLadderX Att M ψ nBar π η a ε h c θ n t τ -
        (ψ nBar + a * Att t) * h - ε * a * socialValue π h M t) (Icc t₀ τ) t := by
  have heq : EqOn (fun r ↦ finiteLadderX Att M ψ nBar π η a ε h c θ n r τ)
      (fun r ↦ attackerValue Att M π (ψ nBar) η a ε h r τ) (Icc t₀ τ) := fun r _ ↦
    finiteLadderX_of_le Att M ψ hn π η a ε h c θ r τ
  refine ((hasDerivWithinAt_attackerValue (π := π) (ψ := ψ nBar) (η := η) (a := a) (ε := ε)
    (h := h) ht₀τ hAtt hM ht).congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht).congr_deriv ?_
  rw [finiteLadderX_of_le Att M ψ hn]

/-- Below the top rung (`n < nBar`), `finiteLadderX` solves Eq. (9.2) within `[t₀, τ]`. -/
theorem hasDerivWithinAt_finiteLadderX {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar n : ℕ}
    (hn : n < nBar) {π η a ε h c θ t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ finiteLadderX Att M ψ nBar π η a ε h c θ n r τ)
      ((ψ n + a * Att t + η) * finiteLadderX Att M ψ nBar π η a ε h c θ n t τ -
        (ψ n + a * Att t) * h - ε * a * socialValue π h M t -
        c * ladderSearchingMass Att M θ t *
          (finiteLadderX Att M ψ nBar π η a ε h c θ (n + 1) t τ -
            finiteLadderX Att M ψ nBar π η a ε h c θ n t τ)) (Icc t₀ τ) t := by
  have hd_pos : nBar - n ≠ 0 := (by omega); have hsub1 : nBar - (nBar - n) = n := (by omega)
  have hsub2 : nBar - n - 1 = nBar - (n + 1) := (by omega)
  have hd := (finiteLadderXDown_continuous_and_deriv (ψ := ψ) (nBar := nBar) (π := π) (η := η)
    (a := a) (ε := ε) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM (nBar - n)).2 t ht
  simp only [hd_pos, ↓reduceIte, hsub1, hsub2] at hd; exact hd

/-- Uniqueness for the finite ladder ODE Eq. (9.2) from the top rung `nBar` down. -/
theorem eq_finiteLadderX_of_ode {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {X : ℕ → ℝ → ℝ} {nBar : ℕ}
    {π η a ε h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hX_cont : ∀ n ≤ nBar, ContinuousOn (X n) (Icc t₀ τ))
    (hX_term : ∀ n ≤ nBar, X n τ = (1 - π) * h)
    (hX_top : ∀ t ∈ Ioo t₀ τ, HasDerivAt (X nBar)
        ((ψ nBar + a * Att t + η) * X nBar t - (ψ nBar + a * Att t) * h -
          ε * a * socialValue π h M t) t)
    (hX_ode : ∀ n < nBar, ∀ t ∈ Ioo t₀ τ, HasDerivAt (X n)
        ((ψ n + a * Att t + η) * X n t - (ψ n + a * Att t) * h - ε * a * socialValue π h M t -
          c * ladderSearchingMass Att M θ t * (X (n + 1) t - X n t)) t) :
    ∀ n ≤ nBar, EqOn (X n) (fun t ↦ finiteLadderX Att M ψ nBar π η a ε h c θ n t τ)
      (Icc t₀ τ) := by
  have hd_ind : ∀ d n : ℕ, n + d = nBar →
      EqOn (X n) (fun t ↦ finiteLadderX Att M ψ nBar π η a ε h c θ n t τ) (Icc t₀ τ) := by
    intro d; induction d with
    | zero =>
      intro n hn; obtain rfl : n = nBar := by omega
      have heq := eq_attackerValue_of_ode (Att := Att) (M := M) (X := X n) (π := π) (ψ := ψ n)
        (η := η) (a := a) (ε := ε) (h := h) ht₀τ hAtt hM (hX_cont n le_rfl) (hX_term n le_rfl)
        hX_top
      exact fun t ht ↦ by dsimp only; rw [heq ht, finiteLadderX_of_le Att M ψ le_rfl]
    | succ d ih =>
      intro n hn; have h_lt : n < nBar := (by omega); have hnext := ih (n + 1) (by omega)
      exact fun t ht ↦ sub_eq_zero.mp <| eq_zero_of_backward_linear_ode
        (c := fun u ↦ (ψ n + η) + a * Att u + c * ladderSearchingMass Att M θ u)
        (D := fun r ↦ X n r - finiteLadderX Att M ψ nBar π η a ε h c θ n r τ) ht₀τ
        ((hX_cont n h_lt.le).sub (continuousOn_finiteLadderX ht₀τ hAtt hM n))
        (continuousOn_ladderLam hAtt hM) (by rw [hX_term n h_lt.le, finiteLadderX_self, sub_self])
        (fun r hr ↦ by
          refine ((hX_ode n h_lt r hr).sub (hasDerivAt_Ioo_of_Icc hr
            (hasDerivWithinAt_finiteLadderX (Att := Att) (M := M) (ψ := ψ) h_lt (π := π) (η := η)
              (a := a) (ε := ε) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM
              (Ioo_subset_Icc_self hr)))).congr_deriv ?_
          rw [hnext (Ioo_subset_Icc_self hr)]; ring) ht
  exact fun n hn ↦ hd_ind (nBar - n) n (by omega)

theorem gain_step_eq_integral {Att M G Gnext : ℝ → ℝ} {ψ_n π η a ε h c θ t τ : ℝ}
    (htτ : t ≤ τ) (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ))
    (hG_cont : ContinuousOn G (Icc t τ)) (hGnext_cont : ContinuousOn Gnext (Icc t τ))
    (hG_term : G τ = 0)
    (hG_ode : ∀ r ∈ Ioo t τ, HasDerivAt G
        (((ψ_n + η) + a * Att r + c * ladderSearchingMass Att M θ r) * G r -
          (ladderBeta Att M π ψ_n η a ε h r τ + c * ladderSearchingMass Att M θ r * Gnext r)) r) :
    G t = ∫ s in t..τ, Real.exp (-((ψ_n + η) * (s - t) + phiInterval Att a t s +
        ladderJumpInt Att M c θ t s)) * (ladderBeta Att M π ψ_n η a ε h s τ +
          c * ladderSearchingMass Att M θ s * Gnext s) := by
  let src : ℝ → ℝ := fun s ↦
    ladderBeta Att M π ψ_n η a ε h s τ + c * ladderSearchingMass Att M θ s * Gnext s
  have hsrc : ContinuousOn src (Icc t τ) := (continuousOn_ladderBeta htτ hAtt hM).add
    ((continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM)).mul hGnext_cont)
  have hval := eq_backwardLinear_of_ode (vτ := 0) htτ (continuousOn_ladderLam hAtt hM) hsrc
    hG_cont hG_term hG_ode (left_mem_Icc.mpr htτ)
  dsimp only at hval
  rw [hval, backwardLinear_ladder_eq htτ hAtt hM (left_mem_Icc.mpr htτ), zero_mul, zero_add]

/-- On or above the top rung `nBar`, triangular gain representation (`lem:rep-lad`,
Eq. (9.3)). -/
theorem lem_rep_lad_finite_top {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar n : ℕ} (hn : nBar ≤ n)
    {π η a ε h c θ t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    finiteLadderG Att M ψ nBar π η a ε h c θ n t τ = ∫ s in t..τ,
        Real.exp (-((ψ nBar + η) * (s - t) + phiInterval Att a t s)) *
          ladderBeta Att M π (ψ nBar) η a ε h s τ := by
  have h0 := gain_step_eq_integral (Att := Att) (M := M)
    (G := fun r ↦ finiteLadderG Att M ψ nBar π η a ε h c θ n r τ) (Gnext := fun _ ↦ 0)
    (ψ_n := ψ nBar) (π := π) (η := η) (a := a) (ε := ε) (h := h) (c := 0) (θ := θ)
    htτ hAtt hM (continuousOn_finiteLadderG htτ hAtt hM n) continuousOn_const
    (finiteLadderG_self ..) fun r hr ↦ by
      refine ((hasDerivAt_Ioo_of_Icc hr (hasDerivWithinAt_finiteLadderX_top (ψ := ψ) hn
        (π := π) (η := η) (a := a) (ε := ε) (h := h) (c := c) (θ := θ) htτ hAtt hM
        (Ioo_subset_Icc_self hr))).sub (hasDerivAt_Ioo_of_Icc hr
        (hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h) htτ hAtt
          (Ioo_subset_Icc_self hr)))).congr_deriv ?_
      simp only [finiteLadderG_apply, ladderBeta_apply, nonAttackerValue_apply]; ring
  simpa only [ladderJumpInt_zero_rate, add_zero, zero_mul] using h0

/-- Below the top rung (`n < nBar`), triangular gain representation (`lem:rep-lad`,
Eq. (9.3)). -/
theorem lem_rep_lad_finite_step {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar n : ℕ} (hn : n < nBar)
    {π η a ε h c θ t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    finiteLadderG Att M ψ nBar π η a ε h c θ n t τ = ∫ s in t..τ,
        Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s +
          ladderJumpInt Att M c θ t s)) * (ladderBeta Att M π (ψ n) η a ε h s τ +
            c * ladderSearchingMass Att M θ s *
              finiteLadderG Att M ψ nBar π η a ε h c θ (n + 1) s τ) :=
  gain_step_eq_integral htτ hAtt hM (continuousOn_finiteLadderG htτ hAtt hM n)
    (continuousOn_finiteLadderG htτ hAtt hM (n + 1)) (finiteLadderG_self ..) fun r hr ↦ by
      refine ((hasDerivAt_Ioo_of_Icc hr (hasDerivWithinAt_finiteLadderX hn htτ hAtt hM
        (Ioo_subset_Icc_self hr))).sub (hasDerivAt_Ioo_of_Icc hr
        (hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h) htτ hAtt
          (Ioo_subset_Icc_self hr)))).congr_deriv ?_
      simp only [finiteLadderG_apply, ladderBeta_apply, nonAttackerValue_apply]; ring

/-- Combined triangular representation (`lem:rep-lad`, Eq. (9.3)) for the finite ladder. -/
theorem lem_rep_lad_finite {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar : ℕ}
    {π η a ε h c θ t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    (finiteLadderG Att M ψ nBar π η a ε h c θ nBar t τ = ∫ s in t..τ,
        Real.exp (-((ψ nBar + η) * (s - t) + phiInterval Att a t s)) *
          ladderBeta Att M π (ψ nBar) η a ε h s τ) ∧
      (∀ n < nBar, finiteLadderG Att M ψ nBar π η a ε h c θ n t τ = ∫ s in t..τ,
          Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s +
            ladderJumpInt Att M c θ t s)) * (ladderBeta Att M π (ψ n) η a ε h s τ +
              c * ladderSearchingMass Att M θ s *
                finiteLadderG Att M ψ nBar π η a ε h c θ (n + 1) s τ)) :=
  ⟨lem_rep_lad_finite_top le_rfl htτ hAtt hM, fun _ hn ↦ lem_rep_lad_finite_step hn htτ hAtt hM⟩

end FiniteLadderODEs

/-! ### 3. Finite Ladder Thresholds (`prop:guarantee`, `prop:onset`, `thm:pi0lad`) -/

section FiniteLadderThresholds

private lemma bracket_nonpos_of_le_piStarStar {M : ℝ → ℝ} {π ψ ψMax η a ε h Mbar s : ℝ}
    (hψ : 0 ≤ ψ) (hψMax : ψ ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h)
    (hMs0 : 0 ≤ M s) (hMs : M s ≤ Mbar) (hden : 0 < ψMax + η + ε * a * Mbar)
    (hπ_le : π ≤ piStarStar ψMax η a ε Mbar) : bracket π ψ η a ε h M s ≤ 0 := by
  have h1 : ψ + η + ε * a * M s ≤ ψMax + η + ε * a * Mbar := by nlinarith [mul_nonneg hε ha]
  have h2 := mul_le_mul hπ_le h1 (by positivity)
    (piStarStar_nonneg hη (hψ.trans hψMax) (mul_nonneg (mul_nonneg hε ha) (hMs0.trans hMs)))
  rw [piStarStar_apply, div_mul_cancel₀ _ hden.ne'] at h2
  rw [show bracket π ψ η a ε h M s = h * (π * (ψ + η + ε * a * M s) - η) by
    rw [bracket_apply]; ring]; nlinarith

theorem bracket_neg_of_lt_piStarStar {M : ℝ → ℝ} {π ψ ψMax η a ε h Mbar s : ℝ}
    (hψMax : ψ ≤ ψMax) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h) (hπ : 0 ≤ π)
    (hMs : M s ≤ Mbar) (hden : 0 < ψMax + η + ε * a * Mbar)
    (hπ_lt : π < piStarStar ψMax η a ε Mbar) : bracket π ψ η a ε h M s < 0 := by
  have h1 : ψ + η + ε * a * M s ≤ ψMax + η + ε * a * Mbar := by nlinarith [mul_nonneg hε ha]
  have h2 := mul_le_mul_of_nonneg_left h1 hπ; have h3 := mul_lt_mul_of_pos_right hπ_lt hden
  rw [piStarStar_apply, div_mul_cancel₀ _ hden.ne'] at h3
  rw [show bracket π ψ η a ε h M s = h * (π * (ψ + η + ε * a * M s) - η) by
    rw [bracket_apply]; ring]; nlinarith

private lemma integral_ladder_step_nonpos {Att M Gnext : ℝ → ℝ} {ψ_n π η a ε h c θ t τ : ℝ}
    (htτ : t ≤ τ) (hbeta : ∀ s ∈ Icc t τ, ladderBeta Att M π ψ_n η a ε h s τ ≤ 0)
    (hcS : ∀ s ∈ Icc t τ, 0 ≤ c * ladderSearchingMass Att M θ s)
    (hGnext : ∀ s ∈ Icc t τ, Gnext s ≤ 0) :
    ∫ s in t..τ, Real.exp (-((ψ_n + η) * (s - t) + phiInterval Att a t s +
      ladderJumpInt Att M c θ t s)) *
      (ladderBeta Att M π ψ_n η a ε h s τ + c * ladderSearchingMass Att M θ s * Gnext s) ≤ 0 :=
  integral_nonpos_of_le htτ fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (by nlinarith [hbeta s hs, hcS s hs, hGnext s hs])

theorem integral_ladder_step_neg {Att M Gnext : ℝ → ℝ} {ψ_n π η a ε h c θ t τ : ℝ}
    (htτ : t < τ) (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ))
    (hGnext_cont : ContinuousOn Gnext (Icc t τ))
    (hbeta : ∀ s ∈ Icc t τ, ladderBeta Att M π ψ_n η a ε h s τ < 0)
    (hcS : ∀ s ∈ Icc t τ, 0 ≤ c * ladderSearchingMass Att M θ s)
    (hGnext : ∀ s ∈ Icc t τ, Gnext s ≤ 0) :
    ∫ s in t..τ, Real.exp (-((ψ_n + η) * (s - t) + phiInterval Att a t s +
      ladderJumpInt Att M c θ t s)) *
      (ladderBeta Att M π ψ_n η a ε h s τ + c * ladderSearchingMass Att M θ s * Gnext s) < 0 :=
  integral_neg_of_lt htτ ((continuousOn_ladderKernel_Icc htτ.le hAtt hM).mul
    ((continuousOn_ladderBeta htτ.le hAtt hM).add
      ((continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM)).mul hGnext_cont)))
    fun s hs ↦ mul_neg_of_pos_of_neg (Real.exp_pos _)
      (by nlinarith [hbeta s hs, hcS s hs, hGnext s hs])

private lemma finiteLadderG_of_le_top (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) {nBar n : ℕ} (hn : nBar ≤ n)
    (π η a ε h c θ t τ : ℝ) :
    finiteLadderG Att M ψ nBar π η a ε h c θ n t τ =
      finiteLadderG Att M ψ nBar π η a ε h c θ nBar t τ := by
  rw [finiteLadderG_apply, finiteLadderX_of_le Att M ψ hn,
    ← finiteLadderX_of_le Att M ψ le_rfl (π := π) (η := η) (a := a) (ε := ε) (h := h)
      (c := c) (θ := θ) (t := t) (τ := τ), ← finiteLadderG_apply]

/-- **Proposition `prop:guarantee` (finite ladder)**: if `\pi \le \pi^{**}(\psi_{\max})`, then
`G_n(t, \tau) \le 0` for every rung `n` and every `t \in [t_0, \tau]`, strictly for `t < \tau`
when `\pi < \pi^{**}(\psi_{\max})`. -/
theorem prop_guarantee_finite {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar : ℕ}
    {ψMax π η a ε h c θ Mbar t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ_nn : ∀ m, 0 ≤ ψ m) (hψ_le : ∀ m, ψ m ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hc : 0 ≤ c) (hh : 0 < h) (hπ : 0 ≤ π) (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u)
    (hM_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ M u) (hM_le : ∀ u ∈ Icc t₀ τ, M u ≤ Mbar)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hden : 0 < ψMax + η + ε * a * Mbar) (hπ_le : π ≤ piStarStar ψMax η a ε Mbar) :
    (∀ n, ∀ t ∈ Icc t₀ τ, finiteLadderG Att M ψ nBar π η a ε h c θ n t τ ≤ 0) ∧
      (π < piStarStar ψMax η a ε Mbar →
        ∀ n, ∀ t ∈ Ico t₀ τ, finiteLadderG Att M ψ nBar π η a ε h c θ n t τ < 0) := by
  have hbeta_le : ∀ m, ∀ t ∈ Icc t₀ τ, ∀ s ∈ Icc t τ,
      ladderBeta Att M π (ψ m) η a ε h s τ ≤ 0 := fun m t ht s hs ↦
    (ladderBeta_le_bracket hs.2 (by linarith [hψ_nn m]) hπ hh.le ha
      (fun u hu ↦ hAtt_nn u ⟨ht.1.trans (hs.1.trans hu.1), hu.2⟩)).trans
      (bracket_nonpos_of_le_piStarStar (hψ_nn m) (hψ_le m) hη ha hε hh
        (hM_nn s ⟨ht.1.trans hs.1, hs.2⟩) (hM_le s ⟨ht.1.trans hs.1, hs.2⟩) hden hπ_le)
  have hbeta_lt : π < piStarStar ψMax η a ε Mbar → ∀ m, ∀ t ∈ Icc t₀ τ, ∀ s ∈ Icc t τ,
      ladderBeta Att M π (ψ m) η a ε h s τ < 0 := fun hlt m t ht s hs ↦
    lt_of_le_of_lt (ladderBeta_le_bracket hs.2 (by linarith [hψ_nn m]) hπ hh.le ha
      (fun u hu ↦ hAtt_nn u ⟨ht.1.trans (hs.1.trans hu.1), hu.2⟩))
      (bracket_neg_of_lt_piStarStar (hψ_le m) ha hε hh hπ
        (hM_le s ⟨ht.1.trans hs.1, hs.2⟩) hden hlt)
  have hd_ind : ∀ d n : ℕ, n + d = nBar →
      (∀ t ∈ Icc t₀ τ, finiteLadderG Att M ψ nBar π η a ε h c θ n t τ ≤ 0) ∧
      (π < piStarStar ψMax η a ε Mbar →
        ∀ t ∈ Ico t₀ τ, finiteLadderG Att M ψ nBar π η a ε h c θ n t τ < 0) := by
    intro d; induction d with
    | zero =>
      intro n hn; obtain rfl : n = nBar := by omega
      refine ⟨fun t ht ↦ ?_, fun hlt t ht ↦ ?_⟩
      · rw [lem_rep_lad_finite_top le_rfl ht.2 (hAtt.mono (Icc_subset_Icc_left ht.1))
          (hM.mono (Icc_subset_Icc_left ht.1))]
        simpa only [ladderJumpInt_zero_rate, add_zero, zero_mul] using
          integral_ladder_step_nonpos (c := 0) (θ := θ) (Gnext := fun _ ↦ 0) ht.2 (hbeta_le n t ht)
            (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      · rw [lem_rep_lad_finite_top le_rfl ht.2.le (hAtt.mono (Icc_subset_Icc_left ht.1))
          (hM.mono (Icc_subset_Icc_left ht.1))]
        simpa only [ladderJumpInt_zero_rate, add_zero, zero_mul] using
          integral_ladder_step_neg (c := 0) (θ := θ) (Gnext := fun _ ↦ 0) ht.2
            (hAtt.mono (Icc_subset_Icc_left ht.1)) (hM.mono (Icc_subset_Icc_left ht.1))
            continuousOn_const (hbeta_lt hlt n t ⟨ht.1, ht.2.le⟩)
            (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    | succ d ih =>
      intro n hn; have h_lt : n < nBar := (by omega); have hnext := ih (n + 1) (by omega)
      refine ⟨fun t ht ↦ ?_, fun hlt t ht ↦ ?_⟩
      · rw [lem_rep_lad_finite_step h_lt ht.2 (hAtt.mono (Icc_subset_Icc_left ht.1))
          (hM.mono (Icc_subset_Icc_left ht.1))]
        exact integral_ladder_step_nonpos ht.2 (hbeta_le n t ht)
          (fun s hs ↦ mul_nonneg hc (hS_nn s ⟨ht.1.trans hs.1, hs.2⟩))
          (fun s hs ↦ hnext.1 s ⟨ht.1.trans hs.1, hs.2⟩)
      · rw [lem_rep_lad_finite_step h_lt ht.2.le (hAtt.mono (Icc_subset_Icc_left ht.1))
          (hM.mono (Icc_subset_Icc_left ht.1))]
        exact integral_ladder_step_neg ht.2 (hAtt.mono (Icc_subset_Icc_left ht.1))
          (hM.mono (Icc_subset_Icc_left ht.1))
          ((continuousOn_finiteLadderG ht₀τ hAtt hM (n + 1)).mono (Icc_subset_Icc_left ht.1))
          (hbeta_lt hlt n t ⟨ht.1, ht.2.le⟩)
          (fun s hs ↦ mul_nonneg hc (hS_nn s ⟨ht.1.trans hs.1, hs.2⟩))
          (fun s hs ↦ hnext.1 s ⟨ht.1.trans hs.1, hs.2⟩)
  have htop := hd_ind 0 nBar (Nat.add_zero nBar)
  refine ⟨fun n t ht ↦ ?_, fun hlt n t ht ↦ ?_⟩
  · rcases le_or_gt nBar n with hn | hn
    · rw [finiteLadderG_of_le_top Att M ψ hn]; exact htop.1 t ht
    · exact (hd_ind (nBar - n) n (by omega)).1 t ht
  · rcases le_or_gt nBar n with hn | hn
    · rw [finiteLadderG_of_le_top Att M ψ hn]; exact htop.2 hlt t ht
    · exact (hd_ind (nBar - n) n (by omega)).2 hlt t ht

/-- At `\theta = 0` and `\Att \equiv 0`, the finite ladder gain from rung `n_0 \le \bar n`
reduces identically to the single-rung gain `attackGain` at `\psi_{n_0}`. -/
theorem finiteLadderG_zero_att_eq_attackGain (M : ℝ → ℝ) (ψ : ℕ → ℝ) {nBar n₀ : ℕ}
    (hn₀ : n₀ ≤ nBar) (π η a ε h c t τ : ℝ) :
    finiteLadderG (fun _ ↦ 0) M ψ nBar π η a ε h c 0 n₀ t τ =
      attackGain (fun _ ↦ 0) M π (ψ n₀) η a ε h t τ := by
  have hd_ind : ∀ d n : ℕ, n + d = nBar →
      finiteLadderX (fun _ ↦ 0) M ψ nBar π η a ε h c 0 n t τ =
        attackerValue (fun _ ↦ 0) M π (ψ n) η a ε h t τ := by
    intro d; induction d with
    | zero =>
      intro n hn; obtain rfl : nBar = n := by omega
      exact finiteLadderX_of_le (fun _ ↦ 0) M ψ le_rfl π η a ε h c 0 t τ
    | succ d _ =>
      intro n hn; have hlt : n < nBar := by omega
      rw [finiteLadderX_step _ M ψ hlt, attackerValue_apply]
      simp only [ladderJumpInt_zero_fun, add_zero, ladderSearchingMass_zero_theta,
        mul_zero, zero_mul]
  rw [finiteLadderG_apply, hd_ind (nBar - n₀) n₀ (by omega), attackGain_apply]

/-- **Onset threshold equivalence (`prop:onset`)**: along the no-attack reference board stock
`(0, M^{\mathrm{ref}})`, `\mu`-a.e. cohort abstains from attacking at rate `\psi_0` if and only if
`\pi \le \pi^{**}(\psi_0)`. -/
theorem prop_onset_gain_iff {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {ψ₀ π η a ε h : ℝ} (hMbar : 0 < sSup (Set.range (refBoardMass μ)))
    (hψ₀ : 0 ≤ ψ₀) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h) (hπ : 0 ≤ π)
    (hden : 0 < ψ₀ + η + ε * a * sSup (Set.range (refBoardMass μ))) :
    (∀ᵐ p ∂μ, ¬ ∃ s ∈ Ico p.1 p.2,
      0 < attackGain (fun _ ↦ 0) (refBoardMass μ) π ψ₀ η a ε h s p.2) ↔
      π ≤ piStarStar ψ₀ η a ε (sSup (Set.range (refBoardMass μ))) := by
  set Mbar : ℝ := sSup (Set.range (refBoardMass μ))
  constructor
  · intro hae; by_contra hgt; push Not at hgt
    have hη_lt : η < π * (ψ₀ + η + ε * a * Mbar) := by
      have h1 := mul_lt_mul_of_pos_right hgt hden
      rw [piStarStar_apply, div_mul_cancel₀ _ hden.ne'] at h1; exact h1
    let gap : ℝ := π * (ψ₀ + η + ε * a * Mbar) - η
    have hgap : 0 < gap := sub_pos.mpr hη_lt
    let δ : ℝ := min (Mbar / 2) (gap / (2 * (π * ε * a + 1)))
    have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hgap (by positivity))
    have hδ_gap : π * ε * a * δ < gap / 2 := by
      have h1 : δ ≤ gap / (2 * (π * ε * a + 1)) := min_le_right _ _
      have heq : π * ε * a * (gap / (2 * (π * ε * a + 1))) =
          ((π * ε * a) / (π * ε * a + 1)) * (gap / 2) := by field_simp
      have h2 : π * ε * a * δ ≤ ((π * ε * a) / (π * ε * a + 1)) * (gap / 2) := by
        nlinarith [mul_nonneg hπ (mul_nonneg hε ha), heq]
      have h3 : (π * ε * a) / (π * ε * a + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    obtain ⟨t₁, t₂, _, hIco, hpos⟩ :=
      exists_pos_exiting_cohort_near_peak hμ hδ0 ((min_le_left _ _).trans_lt (by linarith))
    have hex : ∃ p ∈ ({p : ℝ × ℝ | p.1 ≤ t₁ ∧ t₁ < p.2 ∧ p.2 ≤ t₂}), ¬ ∃ s ∈ Ico p.1 p.2,
        0 < attackGain (fun _ ↦ 0) (refBoardMass μ) π ψ₀ η a ε h s p.2 := by
      by_contra hall; push Not at hall
      exact ne_of_gt hpos (measure_mono_null (fun p hp ↦ not_not.mpr (hall p hp)) (ae_iff.mp hae))
    obtain ⟨p, hp, hno⟩ := hex; apply hno; refine ⟨t₁, ⟨hp.1, hp.2.1⟩, ?_⟩
    rw [attackGain_eq_integral_bracket_of_zero_att hp.2.1.le (fun _ _ ↦ rfl)
      (intervalIntegrable_refBoardMass hμ t₁ p.2), intervalIntegral.integral_of_le hp.2.1.le]
    let f : ℝ → ℝ := fun u ↦
      Real.exp (-((ψ₀ + η) * (u - t₁))) * bracket π ψ₀ η a ε h (refBoardMass μ) u
    have hf_int : IntegrableOn f (Ioc t₁ p.2) volume := by
      have heq : (fun u ↦ bracket π ψ₀ η a ε h (refBoardMass μ) u) =
          fun u ↦ (π * h * ψ₀ - (1 - π) * η * h) + (π * h * (ε * a)) * refBoardMass μ u := by
        ext u; rw [bracket_apply]; ring
      have hint : IntervalIntegrable (fun u ↦ bracket π ψ₀ η a ε h (refBoardMass μ) u)
          volume t₁ p.2 := by
        rw [heq]
        exact intervalIntegrable_const.add ((intervalIntegrable_refBoardMass hμ t₁ p.2).const_mul _)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.2.1.le).mp
        (hint.continuousOn_mul (by fun_prop))
    have hf_pos : ∀ u ∈ Ico t₁ t₂, 0 < f u := fun u hu ↦ by
      have hmul := mul_le_mul_of_nonneg_left (hIco u hu).le (show 0 ≤ π * ε * a by positivity)
      have hpos_br : 0 < π * (ψ₀ + η + ε * a * refBoardMass μ u) - η := by
        have hdiff : π * (ψ₀ + η + ε * a * refBoardMass μ u) - η =
            gap + (π * ε * a * refBoardMass μ u - π * ε * a * (Mbar - δ)) - π * ε * a * δ := by
          dsimp only [gap]; ring
        linarith [hdiff, hmul, hδ_gap]
      dsimp only [f]; rw [show bracket π ψ₀ η a ε h (refBoardMass μ) u =
        h * (π * (ψ₀ + η + ε * a * refBoardMass μ u) - η) by rw [bracket_apply]; ring]
      exact mul_pos (Real.exp_pos _) (mul_pos hh hpos_br)
    have hae_pos : ∀ᵐ u ∂(volume.restrict (Ioc t₁ p.2)), 0 < f u := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [show ∀ᵐ u ∂volume, u ≠ p.2 by rw [ae_iff]; simp] with u hne_u hu
      exact hf_pos u ⟨hu.1.le, (lt_of_le_of_ne hu.2 hne_u).trans_le hp.2.2⟩
    rw [setIntegral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hf_int]
    exact lt_of_lt_of_le
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2.1))
      (measure_mono fun u (hu : u ∈ Ioo t₁ p.2) ↦
        ⟨(hf_pos u ⟨hu.1.le, hu.2.trans_le hp.2.2⟩).ne', hu.1, hu.2.le⟩)
  · intro hπ_le; refine Filter.Eventually.of_forall fun p ⟨s, hs, hG⟩ ↦ ?_
    rw [attackGain_eq_integral_bracket_of_zero_att hs.2.le (fun _ _ ↦ rfl)
      (intervalIntegrable_refBoardMass hμ s p.2)] at hG
    have hle : ∫ u in s..p.2,
        Real.exp (-((ψ₀ + η) * (u - s))) * bracket π ψ₀ η a ε h (refBoardMass μ) u ≤ 0 :=
      integral_nonpos_of_le hs.2.le fun u _ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (bracket_nonpos_of_le_piStarStar hψ₀ le_rfl hη ha hε hh
          (refBoardMass_nonneg μ u) (le_csSup (bddAbove_range_refBoardMass μ) ⟨u, rfl⟩) hden hπ_le)
    linarith

/-- **Proposition `prop:onset` (finite ladder)**: at `\theta = 0` and `M = M^{\mathrm{ref}}`, the
no-attack profile `\sigma \equiv \top` is consistent with the finite ladder from rung
`n_0 \le \bar n` (for any realized removal rate `\eta_r`) if and only if
`\pi \le \pi^{**}(\psi_{n_0})`. -/
theorem prop_onset_finite {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {ψ : ℕ → ℝ} {nBar n₀ : ℕ} (hn₀ : n₀ ≤ nBar)
    {π η a ε h c ηr : ℝ} (hMbar : 0 < sSup (Set.range (refBoardMass μ)))
    (hψ₀ : 0 ≤ ψ n₀) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h) (hπ : 0 ≤ π)
    (hden : 0 < ψ n₀ + η + ε * a * sSup (Set.range (refBoardMass μ))) :
    IsRuleConsistent (fun Att M s τ ↦ ∃ r ∈ Ico s τ,
        0 < finiteLadderG Att M ψ nBar π η a ε h c 0 n₀ r τ)
        μ ηr (fun _ ↦ ⊤) ↔ π ≤ piStarStar (ψ n₀) η a ε (sSup (Set.range (refBoardMass μ))) := by
  rw [isRuleConsistent_neverAttack_iff]; simp only [finiteLadderG_zero_att_eq_attackGain _ _ hn₀]
  exact prop_onset_gain_iff hμ hMbar hψ₀ hη ha hε hh hπ hden

/-- **Bistable gap (`prop:onset`)**: whenever `\psi_0 < \psi_{\max}` and `\eta > 0`, the guarantee
threshold `\pi^{**}(\psi_{\max})` lies strictly below the onset threshold `\pi^{**}(\psi_0)`. -/
theorem prop_onset_gap {ψ₀ ψMax η a ε Mbar : ℝ} (hη : 0 < η) (hψ₀ : 0 ≤ ψ₀)
    (hlt : ψ₀ < ψMax) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hMbar : 0 ≤ Mbar) :
    piStarStar ψMax η a ε Mbar < piStarStar ψ₀ η a ε Mbar := by
  have hpos : 0 < ψ₀ + η + ε * a * Mbar := by nlinarith [mul_nonneg (mul_nonneg hε ha) hMbar]
  rw [piStarStar_apply, piStarStar_apply]; exact div_lt_div_of_pos_left hη hpos (by linarith)

/-- **Theorem `thm:pi0lad` (finite ladder)**: at `\pi = 0` with `\eta > 0` and `h > 0`,
`G_n(t, \tau) < 0` for every rung `n` and every `t \in [t_0, \tau)`, for any continuous paths
`(\Att, M)` with nonnegative searching mass `c S_u \ge 0`. -/
theorem thm_pi0lad_finite {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar : ℕ}
    {η a ε h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hη : 0 < η) (hc : 0 ≤ c) (hh : 0 < h)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ico t₀ τ) :
    finiteLadderG Att M ψ nBar 0 η a ε h c θ n t τ < 0 := by
  have hbeta : ∀ m s, ladderBeta Att M 0 (ψ m) η a ε h s τ < 0 := fun m s ↦ by
    rw [ladderBeta_zero_pi]; nlinarith
  have hd_ind : ∀ d m : ℕ, m + d = nBar →
      (∀ r ∈ Icc t₀ τ, finiteLadderG Att M ψ nBar 0 η a ε h c θ m r τ ≤ 0) ∧
      (∀ r ∈ Ico t₀ τ, finiteLadderG Att M ψ nBar 0 η a ε h c θ m r τ < 0) := by
    intro d; induction d with
    | zero =>
      intro m hm; obtain rfl : nBar = m := by omega
      have hlt : ∀ r ∈ Ico t₀ τ, finiteLadderG Att M ψ nBar 0 η a ε h c θ nBar r τ < 0 :=
        fun r hr ↦ by
          rw [lem_rep_lad_finite_top le_rfl hr.2.le (hAtt.mono (Icc_subset_Icc_left hr.1))
            (hM.mono (Icc_subset_Icc_left hr.1))]
          simpa only [ladderJumpInt_zero_rate, add_zero, zero_mul] using
            integral_ladder_step_neg (c := 0) (θ := θ) (Gnext := fun _ ↦ 0) hr.2
              (hAtt.mono (Icc_subset_Icc_left hr.1)) (hM.mono (Icc_subset_Icc_left hr.1))
              continuousOn_const (fun s _ ↦ hbeta nBar s) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      refine ⟨fun r hr ↦ ?_, hlt⟩
      rcases eq_or_lt_of_le hr.2 with rfl | hlt_r
      · simp
      · exact (hlt r ⟨hr.1, hlt_r⟩).le
    | succ d ih =>
      intro m hm; have h_lt : m < nBar := (by omega); have hnext := ih (m + 1) (by omega)
      have hlt : ∀ r ∈ Ico t₀ τ, finiteLadderG Att M ψ nBar 0 η a ε h c θ m r τ < 0 :=
        fun r hr ↦ by
          rw [lem_rep_lad_finite_step h_lt hr.2.le (hAtt.mono (Icc_subset_Icc_left hr.1))
            (hM.mono (Icc_subset_Icc_left hr.1))]
          exact integral_ladder_step_neg hr.2 (hAtt.mono (Icc_subset_Icc_left hr.1))
            (hM.mono (Icc_subset_Icc_left hr.1))
            ((continuousOn_finiteLadderG ht₀τ hAtt hM (m + 1)).mono (Icc_subset_Icc_left hr.1))
            (fun s _ ↦ hbeta m s) (fun s hs ↦ mul_nonneg hc (hS_nn s ⟨hr.1.trans hs.1, hs.2⟩))
            (fun s hs ↦ hnext.1 s ⟨hr.1.trans hs.1, hs.2⟩)
      refine ⟨fun r hr ↦ ?_, hlt⟩
      rcases eq_or_lt_of_le hr.2 with rfl | hlt_r
      · simp
      · exact (hlt r ⟨hr.1, hlt_r⟩).le
  rcases le_or_gt nBar n with hn | hn
  · rw [finiteLadderG_of_le_top Att M ψ hn]; exact (hd_ind 0 nBar (Nat.add_zero nBar)).2 t ht
  · exact (hd_ind (nBar - n) n (by omega)).2 t ht

end FiniteLadderThresholds

/-! ### 4. Anticipation Reversal (`sec:anticipation`) and No-Foresight (Eq. (11.1)) -/

section AnticipationAndNoForesight

private lemma integral_exp_decay_const (k t τ : ℝ) (hk : k ≠ 0) (htτ : t ≤ τ) :
    ∫ s in t..τ, Real.exp (-(k * (s - t))) = (1 - Real.exp (-(k * (τ - t)))) / k := by
  have hF_deriv : ∀ s ∈ Ioo t τ,
      HasDerivAt (fun s ↦ -(Real.exp (-(k * (s - t))) / k)) (Real.exp (-(k * (s - t)))) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun x ↦ -(k * (x - t))) (-k) s :=
        (((hasDerivAt_id' s).sub_const t).const_mul k).neg.congr_deriv (by ring)
      refine ((hlin.exp).div_const k).neg.congr_deriv ?_; field_simp [hk]
  have hcont : ContinuousOn (fun s ↦ Real.exp (-(k * (s - t)))) (Icc t τ) := by fun_prop
  have hF_cont : ContinuousOn (fun s ↦ -(Real.exp (-(k * (s - t))) / k)) (Icc t τ) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htτ hF_cont hF_deriv
    (hcont.intervalIntegrable_of_Icc htτ)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]; ring

private lemma exp_neg_le_div {x A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : A / B ≤ x) :
    Real.exp (-x) ≤ B / A := by
  have h1 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by have := div_pos hA hB; linarith) (by linarith [Real.add_one_le_exp x])
  have h2 : (1 + x)⁻¹ ≤ (A / B)⁻¹ := inv_anti₀ (div_pos hA hB) (by linarith)
  rw [inv_div] at h2; exact h1.trans h2

/-- Closed-form top-rung gain at `a = 0` (`sec:anticipation`):
`G_{\bar n}(t, \tau) = h (\pi - \eta / k_{\bar n}) (1 - e^{-k_{\bar n} (\tau - t)})`. -/
theorem finiteLadderG_top_zero_a {Att M : ℝ → ℝ} (hAtt : Continuous Att) (hM : Continuous M)
    (ψ : ℕ → ℝ) (nBar : ℕ) {π η ε h c θ t τ : ℝ} (htτ : t ≤ τ) (hk : ψ nBar + η ≠ 0) :
    finiteLadderG Att M ψ nBar π η 0 ε h c θ nBar t τ =
      h * (π - η / (ψ nBar + η)) * (1 - Real.exp (-((ψ nBar + η) * (τ - t)))) := by
  rw [lem_rep_lad_finite_top le_rfl htτ hAtt.continuousOn hM.continuousOn]
  have hcongr : (∫ s in t..τ, Real.exp (-((ψ nBar + η) * (s - t) + phiInterval Att 0 t s)) *
        ladderBeta Att M π (ψ nBar) η 0 ε h s τ) =
      ((ψ nBar + η) * π * h - η * h) * ∫ s in t..τ, Real.exp (-((ψ nBar + η) * (s - t))) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [phiInterval_zero_rate, ladderBeta_apply, phiInterval_zero_rate]
    simp only [add_zero, neg_zero, Real.exp_zero, mul_one]; ring
  rw [hcongr, integral_exp_decay_const (ψ nBar + η) t τ hk htτ]; field_simp [hk]

private lemma anticipation_long_horizon_pos {b₀ b₁ c S k₁ lam R L τ t : ℝ}
    (hc : 0 < c) (hS : 0 < S) (hb₀ : b₀ < 0) (hb₁ : 0 < b₁) (hk₁ : 0 < k₁) (hlam : 0 < lam)
    (hBtot : 0 < b₀ + c * S * b₁) (hR : R = (2 * c * S * b₁) / (k₁ * (b₀ + c * S * b₁)))
    (hL : L = R + (8 * (-b₀) * R) / (b₀ + c * S * b₁) + 1 / lam) (htL : L ≤ τ - t) :
    0 < ∫ s in t..τ, Real.exp (-(lam * (s - t))) *
      (b₀ + c * S * b₁ * (1 - Real.exp (-(k₁ * (τ - s))))) := by
  set Btot : ℝ := b₀ + c * S * b₁; have hnegb0 : 0 < -b₀ := neg_pos.mpr hb₀
  have hR_pos : 0 < R := by rw [hR]; exact div_pos (by positivity) (mul_pos hk₁ hBtot)
  have hterm1 : 0 ≤ (8 * (-b₀) * R) / Btot := by positivity
  have hterm2 : 0 < 1 / lam := one_div_pos.mpr hlam
  have ht_mid : t ≤ τ - R := by linarith
  have hmid_τ : τ - R ≤ τ := by linarith
  let g : ℝ → ℝ := fun s ↦
    Real.exp (-(lam * (s - t))) * (b₀ + c * S * b₁ * (1 - Real.exp (-(k₁ * (τ - s)))))
  have hg_cont : ContinuousOn g (Icc t τ) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hg_cont.mono (Icc_subset_Icc_right hmid_τ)).intervalIntegrable_of_Icc ht_mid)
    ((hg_cont.mono (Icc_subset_Icc_left ht_mid)).intervalIntegrable_of_Icc hmid_τ)]
  have hleft : (Btot / 2) * ((1 - Real.exp (-(lam * ((τ - R) - t)))) / lam) ≤
      ∫ s in t..(τ - R), g s := by
    rw [← integral_exp_decay_const lam t (τ - R) hlam.ne' ht_mid,
      ← intervalIntegral.integral_const_mul]
    have hlc : ContinuousOn (fun s ↦ (Btot / 2) * Real.exp (-(lam * (s - t)))) (Icc t (τ - R)) := by
      fun_prop
    refine intervalIntegral.integral_mono_on ht_mid (hlc.intervalIntegrable_of_Icc ht_mid)
      ((hg_cont.mono (Icc_subset_Icc_right hmid_τ)).intervalIntegrable_of_Icc ht_mid) fun s hs ↦ ?_
    have hkR : (2 * c * S * b₁) / Btot ≤ k₁ * (τ - s) := by
      have h3 : k₁ * R = (2 * c * S * b₁) / Btot := by rw [hR]; field_simp [hk₁.ne']
      nlinarith [hs.2]
    have hexp_le := exp_neg_le_div (by positivity : 0 < 2 * c * S * b₁) hBtot hkR
    have hmul : c * S * b₁ * Real.exp (-(k₁ * (τ - s))) ≤ Btot / 2 := by
      have heq : c * S * b₁ * (Btot / (2 * c * S * b₁)) = Btot / 2 := by
        field_simp [hc.ne', hS.ne', hb₁.ne']
      nlinarith [mul_pos (mul_pos hc hS) hb₁]
    dsimp only [g, Btot] at *; nlinarith [Real.exp_pos (-(lam * (s - t)))]
  have hexp_mid_le : Real.exp (-(lam * ((τ - R) - t))) ≤ Btot / (8 * lam * (-b₀) * R) := by
    refine exp_neg_le_div (by positivity) hBtot ?_
    have hmul := mul_lt_mul_of_pos_left (show (8 * (-b₀) * R) / Btot < (τ - R) - t by linarith) hlam
    linarith [show lam * ((8 * (-b₀) * R) / Btot) = (8 * lam * (-b₀) * R) / Btot by ring]
  have hright : b₀ * R * Real.exp (-(lam * ((τ - R) - t))) ≤ ∫ s in (τ - R)..τ, g s := by
    rw [← show ∫ _ in (τ - R)..τ, b₀ * Real.exp (-(lam * ((τ - R) - t))) =
        b₀ * R * Real.exp (-(lam * ((τ - R) - t))) by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on hmid_τ intervalIntegrable_const
      ((hg_cont.mono (Icc_subset_Icc_left ht_mid)).intervalIntegrable_of_Icc hmid_τ) fun s hs ↦ ?_
    have hexp1 : Real.exp (-(lam * (s - t))) ≤ Real.exp (-(lam * ((τ - R) - t))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hlam.le))
    have hexp2 : Real.exp (-(k₁ * (τ - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk₁.le (by linarith [hs.2])))
    have h1 := mul_le_mul_of_nonpos_left hexp1 hb₀.le
    have h2 : 0 ≤ c * S * b₁ * (1 - Real.exp (-(k₁ * (τ - s)))) := by
      nlinarith [mul_pos (mul_pos hc hS) hb₁]
    dsimp only [g]; nlinarith [Real.exp_pos (-(lam * (s - t)))]
  have hlam_mid : 1 / 2 ≤ 1 - Real.exp (-(lam * ((τ - R) - t))) := by
    have h1 : 1 ≤ lam * ((τ - R) - t) := by
      have hmul := mul_le_mul_of_nonneg_left (show 1 / lam ≤ (τ - R) - t by linarith) hlam.le
      rwa [mul_one_div_cancel hlam.ne'] at hmul
    have h2 : Real.exp (-(lam * ((τ - R) - t))) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ zero_lt_two
        (by linarith [Real.add_one_le_exp (lam * ((τ - R) - t))])).trans (by norm_num)
    linarith
  have hleft_num : Btot / (4 * lam) ≤
      (Btot / 2) * ((1 - Real.exp (-(lam * ((τ - R) - t)))) / lam) := by
    nlinarith [div_le_div_of_nonneg_right hlam_mid hlam.le,
      show (Btot / 2) * ((1 / 2) / lam) = Btot / (4 * lam) by ring]
  have hright_num : (-b₀) * R * Real.exp (-(lam * ((τ - R) - t))) ≤ Btot / (8 * lam) := by
    have heq : (-b₀) * R * (Btot / (8 * lam * (-b₀) * R)) = Btot / (8 * lam) := by
      field_simp [hb₀.ne, hnegb0.ne', hR_pos.ne', hlam.ne']
    nlinarith [mul_pos hnegb0 hR_pos]
  have hpos8 : 0 < Btot / (8 * lam) := div_pos hBtot (by positivity)
  linarith [show Btot / (4 * lam) = 2 * (Btot / (8 * lam)) by ring,
    show b₀ * R * Real.exp (-(lam * ((τ - R) - t))) =
      -((-b₀) * R * Real.exp (-(lam * ((τ - R) - t)))) by ring]

/-- **Anticipation budget-horizon sign reversal (`sec:anticipation`)**:
at `a = 0` with constant searching mass `S > 0`, discovery rate `c > 0`, and
`\pi^*(\psi_{\bar n}) < \pi < \pi^*(\psi_{\bar n - 1})`, attacking on rung `\bar n - 1` is
strictly unprofitable for short budgets `\tau - t < \delta`, yet strictly profitable for long
budgets `\tau - t \ge L` whenever `h (k_{\bar n - 1} \pi - \eta) + c S h (\pi - \eta / k_{\bar
  n}) > 0`. -/
theorem anticipation_budget_reversal {Att M : ℝ → ℝ} (hAtt : Continuous Att) (hM : Continuous M)
    (ψ : ℕ → ℝ) {nBar : ℕ} (hnBar : 1 ≤ nBar)
    {π η ε h c θ S τ : ℝ} (hS_eq : ∀ s, ladderSearchingMass Att M θ s = S)
    (hS : 0 < S) (hc : 0 < c) (hh : 0 < h) (hη : 0 < η) (hψ0 : 0 ≤ ψ (nBar - 1))
    (hψ_lt : ψ (nBar - 1) < ψ nBar)
    (hπ_gt : piStar (ψ nBar) η < π) (hπ_lt : π < piStar (ψ (nBar - 1)) η) :
    (∃ δ > 0, ∀ t ∈ Ioo (τ - δ) τ,
        finiteLadderG Att M ψ nBar π η 0 ε h c θ (nBar - 1) t τ < 0) ∧
      (0 < h * ((ψ (nBar - 1) + η) * π - η) + c * S * h * (π - η / (ψ nBar + η)) →
        ∃ L > 0, ∀ t, L ≤ τ - t → 0 < finiteLadderG Att M ψ nBar π η 0 ε h c θ (nBar - 1) t τ) := by
  let k₀ : ℝ := ψ (nBar - 1) + η; let k₁ : ℝ := ψ nBar + η; let lam : ℝ := k₀ + c * S
  let b₀ : ℝ := h * (k₀ * π - η); let b₁ : ℝ := h * (π - η / k₁)
  have hk₀ : 0 < k₀ := by dsimp only [k₀]; linarith
  have hk₁ : 0 < k₁ := by dsimp only [k₁]; linarith
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hb₀ : b₀ < 0 := by
    rw [piStar_apply, lt_div_iff₀ hk₀] at hπ_lt; dsimp only [b₀, k₀]; nlinarith
  have hb₁ : 0 < b₁ := by
    rw [piStar_apply, div_lt_iff₀ hk₁] at hπ_gt
    dsimp only [b₁]; exact mul_pos hh (sub_pos.mpr ((div_lt_iff₀ hk₁).mpr (by linarith)))
  have hrep : ∀ t ≤ τ, finiteLadderG Att M ψ nBar π η 0 ε h c θ (nBar - 1) t τ =
      ∫ s in t..τ, Real.exp (-(lam * (s - t))) *
        (b₀ + c * S * b₁ * (1 - Real.exp (-(k₁ * (τ - s))))) := fun t htτ ↦ by
    rw [lem_rep_lad_finite_step (by omega : nBar - 1 < nBar) htτ hAtt.continuousOn hM.continuousOn]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [show nBar - 1 + 1 = nBar by omega,
      finiteLadderG_top_zero_a hAtt hM ψ nBar (uIcc_of_le htτ ▸ hs).2 hk₁.ne',
      phiInterval_zero_rate, ladderBeta_apply, phiInterval_zero_rate, ladderJumpInt_apply]
    simp only [hS_eq, intervalIntegral.integral_const, smul_eq_mul, add_zero, neg_zero,
      Real.exp_zero, mul_one, mul_zero, zero_mul]
    congr 1
    · congr 1; dsimp only [lam, k₀]; ring
    · dsimp only [b₀, b₁, k₀, k₁]; ring
  constructor
  · let δ : ℝ := (-b₀) / (2 * (c * S * b₁ * k₁ + 1))
    refine ⟨δ, div_pos (neg_pos.mpr hb₀) (by positivity), fun t ht ↦ ?_⟩
    rw [hrep t ht.2.le]
    have hcont : ContinuousOn (fun s ↦ Real.exp (-(lam * (s - t))) *
        (b₀ + c * S * b₁ * (1 - Real.exp (-(k₁ * (τ - s)))))) (Icc t τ) := by fun_prop
    refine integral_neg_of_lt ht.2 hcont fun s hs ↦ mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    have h1 : 1 - Real.exp (-(k₁ * (τ - s))) ≤ k₁ * (τ - s) := by
      linarith [Real.add_one_le_exp (-(k₁ * (τ - s)))]
    have h4 : c * S * b₁ * k₁ * δ < (-b₀) / 2 := by
      have hpos1 : 0 < c * S * b₁ * k₁ + 1 := by positivity
      have heq : c * S * b₁ * k₁ * δ =
          ((c * S * b₁ * k₁) / (c * S * b₁ * k₁ + 1)) * ((-b₀) / 2) := by
        dsimp only [δ]; field_simp [hpos1.ne']
      nlinarith [(div_lt_one hpos1).mpr (by linarith : c * S * b₁ * k₁ < c * S * b₁ * k₁ + 1),
        neg_pos.mpr hb₀]
    nlinarith [mul_pos (mul_pos hc hS) hb₁,
      mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.1] : τ - s ≤ δ) hk₁.le]
  · intro hB_pos; have hBtot : 0 < b₀ + c * S * b₁ := by dsimp only [b₀, b₁, k₀, k₁]; linarith
    let R : ℝ := (2 * c * S * b₁) / (k₁ * (b₀ + c * S * b₁))
    have hR : 0 < R := div_pos (by positivity) (mul_pos hk₁ hBtot)
    let L : ℝ := R + (8 * (-b₀) * R) / (b₀ + c * S * b₁) + 1 / lam
    have hL : 0 < L := by
      have : 0 ≤ (8 * (-b₀) * R) / (b₀ + c * S * b₁) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hb₀.le)) hR.le) hBtot.le
      have : 0 < 1 / lam := one_div_pos.mpr hlam; linarith
    refine ⟨L, hL, fun t htL ↦ ?_⟩; rw [hrep t (by linarith)]
    exact anticipation_long_horizon_pos hc hS hb₀ hb₁ hk₁ hlam hBtot rfl rfl htL

/-- Two-hazard discrete continuation value (Eq. (11.1)):
`C_{n,i} = h - (h - V_{n,i+1}) e^{-(\Delta\Phi_i + \Delta\Lambda_i)} -
(h - V_{n+1,i+1}) e^{-\Delta\Phi_i} (1 - e^{-\Delta\Lambda_i})`. -/
noncomputable def cnContinuation (h V_n V_n1 dPhi dLam : ℝ) : ℝ :=
  h - (h - V_n) * Real.exp (-(dPhi + dLam)) -
    (h - V_n1) * Real.exp (-dPhi) * (1 - Real.exp (-dLam))

theorem cnContinuation_def : cnContinuation = fun h V_n V_n1 dPhi dLam ↦
    h - (h - V_n) * Real.exp (-(dPhi + dLam)) -
      (h - V_n1) * Real.exp (-dPhi) * (1 - Real.exp (-dLam)) := by rfl

theorem cnContinuation_apply (h V_n V_n1 dPhi dLam : ℝ) :
    cnContinuation h V_n V_n1 dPhi dLam = h - (h - V_n) * Real.exp (-(dPhi + dLam)) -
      (h - V_n1) * Real.exp (-dPhi) * (1 - Real.exp (-dLam)) := by rfl

/-- Discrete no-foresight obstacle step `V_{n,i} = \max(X_{n,i}, C_{n,i})`
(Eq. (11.1)). -/
noncomputable def cnObstacleValue (h X_n V_n V_n1 dPhi dLam : ℝ) : ℝ :=
  max X_n (cnContinuation h V_n V_n1 dPhi dLam)

theorem cnObstacleValue_def : cnObstacleValue = fun h X_n V_n V_n1 dPhi dLam ↦
    max X_n (cnContinuation h V_n V_n1 dPhi dLam) := by rfl

theorem cnObstacleValue_apply (h X_n V_n V_n1 dPhi dLam : ℝ) :
    cnObstacleValue h X_n V_n V_n1 dPhi dLam = max X_n (cnContinuation h V_n V_n1 dPhi dLam) := by
  rfl

@[simp, grind =] theorem cnContinuation_zero_dLam (h V_n V_n1 dPhi : ℝ) :
    cnContinuation h V_n V_n1 dPhi 0 = h - (h - V_n) * Real.exp (-dPhi) := by
  simp [cnContinuation_apply]

/-- At the cap rung where `V_{n+1} = V_n`, the discovery jump hazard drops out of
`cnContinuation` (Eq. (11.1)). -/
@[simp, grind =] theorem cnContinuation_eq_of_eq (h V dPhi dLam : ℝ) :
    cnContinuation h V V dPhi dLam = h - (h - V) * Real.exp (-dPhi) := by
  have hexp : Real.exp (-(dPhi + dLam)) = Real.exp (-dPhi) * Real.exp (-dLam) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [cnContinuation_apply, hexp]; ring

private lemma ladderBeta_affine_pi (Att M : ℝ → ℝ) (π ψ_n η a ε h s τ : ℝ) :
    ladderBeta Att M π ψ_n η a ε h s τ = ladderBeta Att M 0 ψ_n η a ε h s τ +
      π * (ladderBeta Att M 1 ψ_n η a ε h s τ - ladderBeta Att M 0 ψ_n η a ε h s τ) := by
  simp only [ladderBeta_apply, socialValue_apply]; ring

private lemma integral_affine_pi {f : ℝ → ℝ → ℝ} {π r τ : ℝ}
    (hint : ∀ p : ℝ, IntervalIntegrable (f p) volume r τ)
    (hpt : ∀ s ∈ uIcc r τ, f π s = f 0 s + π * (f 1 s - f 0 s)) :
    (∫ s in r..τ, f π s) =
      (∫ s in r..τ, f 0 s) + π * ((∫ s in r..τ, f 1 s) - ∫ s in r..τ, f 0 s) := by
  rw [← intervalIntegral.integral_sub (hint 1) (hint 0), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint 0) ((hint 1).sub (hint 0) |>.const_mul π)]
  exact intervalIntegral.integral_congr hpt

/-- **Exact `\pi`-affinity of the finite ladder gain (Eq. (11.1))**:
`G_n(\pi) = G_n(0) + \pi (G_n(1) - G_n(0))`. -/
theorem finiteLadderG_affine_pi {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar : ℕ}
    {π η a ε h c θ t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    finiteLadderG Att M ψ nBar π η a ε h c θ n t τ =
      finiteLadderG Att M ψ nBar 0 η a ε h c θ n t τ +
        π * (finiteLadderG Att M ψ nBar 1 η a ε h c θ n t τ -
          finiteLadderG Att M ψ nBar 0 η a ε h c θ n t τ) := by
  have hd_ind : ∀ d m : ℕ, m + d = nBar → ∀ r ∈ Icc t₀ τ,
      finiteLadderG Att M ψ nBar π η a ε h c θ m r τ =
        finiteLadderG Att M ψ nBar 0 η a ε h c θ m r τ +
          π * (finiteLadderG Att M ψ nBar 1 η a ε h c θ m r τ -
            finiteLadderG Att M ψ nBar 0 η a ε h c θ m r τ) := by
    intro d; induction d with
    | zero =>
      intro m hm r hr; obtain rfl : m = nBar := by omega
      have hAtt_r := hAtt.mono (Icc_subset_Icc_left hr.1)
      have hM_r := hM.mono (Icc_subset_Icc_left hr.1)
      rw [lem_rep_lad_finite_top le_rfl hr.2 hAtt_r hM_r,
        lem_rep_lad_finite_top le_rfl hr.2 hAtt_r hM_r,
        lem_rep_lad_finite_top le_rfl hr.2 hAtt_r hM_r]
      refine integral_affine_pi
        (f := fun p s ↦ Real.exp (-((ψ m + η) * (s - r) + phiInterval Att a r s)) *
          ladderBeta Att M p (ψ m) η a ε h s τ)
        (fun p ↦ ((Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
            (continuousOn_phiInterval_right hr.2 hAtt_r)).neg).mul
          (continuousOn_ladderBeta hr.2 hAtt_r hM_r)).intervalIntegrable_of_Icc hr.2) fun s _ ↦ ?_
      rw [ladderBeta_affine_pi Att M π]; ring
    | succ d ih =>
      intro m hm r hr; have hlt : m < nBar := (by omega)
      have hAtt_r := hAtt.mono (Icc_subset_Icc_left hr.1)
      have hM_r := hM.mono (Icc_subset_Icc_left hr.1)
      rw [lem_rep_lad_finite_step hlt hr.2 hAtt_r hM_r,
        lem_rep_lad_finite_step hlt hr.2 hAtt_r hM_r,
        lem_rep_lad_finite_step hlt hr.2 hAtt_r hM_r]
      refine integral_affine_pi
        (f := fun p s ↦ Real.exp (-((ψ m + η) * (s - r) + phiInterval Att a r s +
            ladderJumpInt Att M c θ r s)) * (ladderBeta Att M p (ψ m) η a ε h s τ +
              c * ladderSearchingMass Att M θ s *
                finiteLadderG Att M ψ nBar p η a ε h c θ (m + 1) s τ))
        (fun p ↦ ((continuousOn_ladderKernel_Icc (ψ_n := ψ m)
          (η := η) (a := a) (c := c) (θ := θ) hr.2 hAtt_r hM_r).mul
          ((continuousOn_ladderBeta hr.2 hAtt_r hM_r).add
            ((continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt_r hM_r)).mul
              ((continuousOn_finiteLadderG (ψ := ψ) (nBar := nBar) (π := p) (η := η) (a := a)
                (ε := ε) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM (m + 1)).mono
                (Icc_subset_Icc_left hr.1))))).intervalIntegrable_of_Icc hr.2) fun s hs ↦ ?_
      have hs' : s ∈ Icc t₀ τ := ⟨hr.1.trans (uIcc_of_le hr.2 ▸ hs).1, (uIcc_of_le hr.2 ▸ hs).2⟩
      rw [ladderBeta_affine_pi Att M π, ih (m + 1) (by omega) s hs']; ring
  rcases le_or_gt nBar n with hn | hn
  · rw [finiteLadderG_of_le_top Att M ψ hn, finiteLadderG_of_le_top Att M ψ hn,
      finiteLadderG_of_le_top Att M ψ hn]
    exact hd_ind 0 nBar (Nat.add_zero nBar) t ht
  · exact hd_ind (nBar - n) n (by omega) t ht

end AnticipationAndNoForesight

end Papers.arxiv_2610_00902
