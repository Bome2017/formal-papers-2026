module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2609_24056.FiniteDuality
public import Papers.arxiv_2609_24056.UniformShift
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Hitting Times, Gamma Dominance, Simplex Jump Equation, and Remaining-Time Martingale

This module defines the finite-box hitting times `T_n` of the autonomous next-arrival process on
`UnifSample ↥Λ`, proves their measurability, monotonicity, finite-state capping invariance, and
stochastic dominance by `Gamma(n, 1)`, derives the first-ring simplex equation `eq:jumps_simplex`
for the expected jump increments `δ_x(f)`, and constructs the remaining-time martingale `M_t` with
respect to the clock filtration:

* `NonemptySupport`, `CapState`, `capStateEquiv`, `toCapState`: nonempty-support profiles and the
  finite capped state space `{⊥, 0, …, n}^V`.
* `hittingTimeENN`, `hittingTimeNN`, `hittingTime`, `meanHittingTime`, `jumpDelta`: hitting times
  `T_n`, expected hitting times `μ_n(f)`, and jump decrements `δ_x(f)`, with measurability,
  monotonicity, and `capProfile` invariance.
* `measure_hittingTimeENN_gt_le_gamma`, `ae_hittingTimeENN_lt_top`, `integrable_hittingTime`,
  `meanHittingTime_le`, `integrable_exp_mul_hittingTime`, `measureReal_hittingTime_gt_le_gamma`:
  stochastic dominance `T_n ≤_st Γ_n ~ Gamma(n, 1)` and exponential integrability.
* `meanHittingTime_eq_firstRing`, `sum_jumpDelta_eq_one`, `jumpDelta_mem_Icc`: first-ring
  decomposition and `eq:jumps_simplex`.
* `clockFiltration`, `stoppedTimeNN`, `stoppedHittingTime`, `condRemainingTime`,
  `remainingTimeMartingale`, `condRemainingTime_ae_eq_condExp`,
  `martingale_remainingTimeMartingale`: clock filtration, conditional expectation formula, and
  martingale property of `M_t`.

## Main declarations

* `Papers.«arxiv-2609.24056».NonemptySupport`, `Papers.«arxiv-2609.24056».CapState`,
  `Papers.«arxiv-2609.24056».toCapState`
* `Papers.«arxiv-2609.24056».hittingTimeENN`, `Papers.«arxiv-2609.24056».hittingTime`,
  `Papers.«arxiv-2609.24056».meanHittingTime`, `Papers.«arxiv-2609.24056».jumpDelta`
* `Papers.«arxiv-2609.24056».measure_hittingTimeENN_gt_le_gamma`,
  `Papers.«arxiv-2609.24056».integrable_hittingTime`,
  `Papers.«arxiv-2609.24056».meanHittingTime_le`,
  `Papers.«arxiv-2609.24056».integrable_exp_mul_hittingTime`,
  `Papers.«arxiv-2609.24056».measureReal_hittingTime_gt_le_gamma`
* `Papers.«arxiv-2609.24056».sum_jumpDelta_eq_one`,
  `Papers.«arxiv-2609.24056».jumpDelta_mem_Icc`
* `Papers.«arxiv-2609.24056».clockFiltration`, `Papers.«arxiv-2609.24056».condRemainingTime`,
  `Papers.«arxiv-2609.24056».remainingTimeMartingale`,
  `Papers.«arxiv-2609.24056».condRemainingTime_ae_eq_condExp`,
  `Papers.«arxiv-2609.24056».martingale_remainingTimeMartingale`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- Hitting times `T_n`, `μ_n(f)`, `μ_n(f) ≤ n`, `δ_x(f) ≥ 0`, and `eq:jumps_simplex` (L247–264)
- Clock filtration `F_t` and remaining-time martingale `M_t` (L265–276)
- Gamma dominance `T_n ≤ Γ_n ~ Gamma(n, 1)` used in `lemma:mean_spacings` (L380).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_24056

/-! ### Nonempty support and finite capped state space -/

section CappedStateSpace

/-- Predicate asserting that a profile `f : V → WithBot ℕ` has at least one nonnegative site. -/
def NonemptySupport {V : Type*} (f : V → WithBot ℕ) : Prop :=
  ∃ x : V, (0 : WithBot ℕ) ≤ f x

@[simp]
theorem nonemptySupport_iff {V : Type*} (f : V → WithBot ℕ) :
    NonemptySupport f ↔ ∃ x : V, (0 : WithBot ℕ) ≤ f x := Iff.rfl

/-- A `seedProfile x₀` has nonempty support. -/
theorem nonemptySupport_seedProfile {V : Type*} [DecidableEq V] (x₀ : V) :
    NonemptySupport (seedProfile (α := ℕ) x₀) :=
  ⟨x₀, by simp⟩

/-- A `flatBoxProfile S` over a nonempty finset `S` has nonempty support. -/
theorem nonemptySupport_flatBoxProfile {V : Type*} [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) : NonemptySupport (flatBoxProfile (α := ℕ) S) :=
  let ⟨x, hx⟩ := hS
  ⟨x, by simp [hx]⟩

/-- `NonemptySupport` is upward closed in the pointwise order. -/
theorem nonemptySupport_mono {V : Type*} {f g : V → WithBot ℕ} (hfg : f ≤ g)
    (hf : NonemptySupport f) : NonemptySupport g :=
  let ⟨x, hx⟩ := hf
  ⟨x, hx.trans (hfg x)⟩

/-- `naUpdate` preserves `NonemptySupport`. -/
theorem nonemptySupport_naUpdate {V : Type*} [DecidableEq V] (adj : V → Finset V) (x₀ : V)
    {f : V → WithBot ℕ} (hf : NonemptySupport f) :
    NonemptySupport (naUpdate adj x₀ f) :=
  nonemptySupport_mono (le_naUpdate (Nat.zero_le 1) adj x₀ f) hf

/-- `applyUpdates` preserves `NonemptySupport`. -/
theorem nonemptySupport_applyUpdates {V : Type*} [DecidableEq V] (adj : V → Finset V)
    (xs : List V) {f : V → WithBot ℕ} (hf : NonemptySupport f) :
    NonemptySupport (applyUpdates adj xs f) :=
  nonemptySupport_mono (le_applyUpdates (Nat.zero_le 1) adj xs f) hf

/-- `capProfile n` preserves `NonemptySupport`. -/
theorem nonemptySupport_capProfile {V : Type*} (n : ℕ) (f : V → WithBot ℕ) :
    NonemptySupport (capProfile n f) ↔ NonemptySupport f := by
  constructor
  · rintro ⟨x, hx⟩
    rw [capProfile_apply] at hx
    exact ⟨x, hx.trans (min_le_left _ _)⟩
  · rintro ⟨x, hx⟩
    have hn : (0 : WithBot ℕ) ≤ (n : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.zero_le n)
    refine ⟨x, ?_⟩
    rw [capProfile_apply]
    exact le_min hx hn

/-- Finite state space of height profiles on `V` bounded pointwise by `n`. -/
@[expose] def CapState (V : Type*) (n : ℕ) : Type _ :=
  {f : V → WithBot ℕ // ∀ x, f x ≤ (n : WithBot ℕ)}

private def capValToOption (n : ℕ) :
    {a : WithBot ℕ // a ≤ (n : WithBot ℕ)} → Option (Fin (n + 1))
  | ⟨⊥, _⟩ => none
  | ⟨(k : ℕ), hk⟩ => some ⟨k, Nat.lt_succ_of_le (WithBot.coe_le_coe.mp hk)⟩

private def optionToCapVal (n : ℕ) :
    Option (Fin (n + 1)) → {a : WithBot ℕ // a ≤ (n : WithBot ℕ)}
  | none => ⟨⊥, bot_le⟩
  | some i => ⟨(i.1 : WithBot ℕ), WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.2)⟩

private theorem capVal_left_inv (n : ℕ) (a : {x : WithBot ℕ // x ≤ (n : WithBot ℕ)}) :
    optionToCapVal n (capValToOption n a) = a := by
  rcases a with ⟨x, hx⟩
  cases x with
  | bot => rfl
  | coe k => rfl

private theorem capVal_right_inv (n : ℕ) (o : Option (Fin (n + 1))) :
    capValToOption n (optionToCapVal n o) = o := by
  cases o with
  | none => rfl
  | some i => rcases i with ⟨k, hk⟩; rfl

/-- Equivalence between `CapState V n` and `V → Option (Fin (n + 1))`. -/
def capStateEquiv (V : Type*) (n : ℕ) : CapState V n ≃ (V → Option (Fin (n + 1))) where
  toFun c x := capValToOption n ⟨c.1 x, c.2 x⟩
  invFun g := ⟨fun x ↦ (optionToCapVal n (g x)).1, fun x ↦ (optionToCapVal n (g x)).2⟩
  left_inv c := Subtype.ext (funext fun x ↦
    congrArg Subtype.val (capVal_left_inv n ⟨c.1 x, c.2 x⟩))
  right_inv g := funext fun x ↦ capVal_right_inv n (g x)

noncomputable instance instFintypeCapState (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) :
    Fintype (CapState V n) :=
  Fintype.ofEquiv (V → Option (Fin (n + 1))) (capStateEquiv V n).symm

instance instDecidableEqCapState (V : Type*) [Fintype V] (n : ℕ) :
    DecidableEq (CapState V n) := fun a b ↦
  decidable_of_iff (∀ x : V, a.1 x = b.1 x)
    ⟨fun h ↦ Subtype.ext (funext h), fun h x ↦ congrArg (fun c : CapState V n ↦ c.1 x) h⟩

instance instNonemptyCapState (V : Type*) (n : ℕ) : Nonempty (CapState V n) :=
  ⟨⟨fun _ ↦ ⊥, fun _ ↦ bot_le⟩⟩

/-- Project a profile `f : V → WithBot ℕ` to `CapState V n` via `capProfile n`. -/
def toCapState {V : Type*} (n : ℕ) (f : V → WithBot ℕ) : CapState V n :=
  ⟨capProfile n f, fun x ↦ by rw [capProfile_apply]; exact min_le_right _ _⟩

/-- Definitional expansion of `toCapState`. -/
theorem toCapState_def {V : Type*} (n : ℕ) (f : V → WithBot ℕ) :
    toCapState n f =
      ⟨capProfile n f, fun x ↦ (capProfile_apply n f x).le.trans (min_le_right _ _)⟩ := by
  rfl

@[simp]
theorem toCapState_coe {V : Type*} (n : ℕ) (f : V → WithBot ℕ) :
    (toCapState n f).1 = capProfile n f := by rfl

@[simp]
theorem toCapState_eq_self {V : Type*} {n : ℕ} (c : CapState V n) :
    toCapState n c.1 = c := by
  refine Subtype.ext (funext fun x ↦ ?_)
  simp [min_eq_left (c.2 x)]

private def capVal {V : Type*} {n : ℕ} (c : CapState V n) : V → WithBot ℕ := c.1

end CappedStateSpace

/-! ### Hitting times, expected hitting times, and jump decrements -/

section HittingTimesDefs

/-- First hitting time `T_n(f)` (in `ℝ≥0∞`) for `naUnifState Λ f · u` to reach height `n`. -/
noncomputable def hittingTimeENN {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ r : ℝ≥0,
    (r : ℝ≥0∞) = t ∧ (n : WithBot ℕ) ≤ Finset.univ.sup (naUnifState Λ f r u)}

/-- Definitional expansion of `hittingTimeENN`. -/
theorem hittingTimeENN_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) :
    hittingTimeENN Λ n f u = sInf {t : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = t ∧
      (n : WithBot ℕ) ≤ Finset.univ.sup (naUnifState Λ f r u)} := by rfl

/-- `ℝ≥0`-valued hitting time `(hittingTimeENN Λ n f u).toNNReal`. -/
noncomputable def hittingTimeNN {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) : ℝ≥0 :=
  (hittingTimeENN Λ n f u).toNNReal

/-- Definitional expansion of `hittingTimeNN`. -/
theorem hittingTimeNN_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) :
    hittingTimeNN Λ n f u = (hittingTimeENN Λ n f u).toNNReal := by rfl

/-- Real-valued hitting time `(hittingTimeENN Λ n f u).toReal`. -/
noncomputable def hittingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) : ℝ :=
  (hittingTimeENN Λ n f u).toReal

/-- Definitional expansion of `hittingTime`. -/
theorem hittingTime_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) :
    hittingTime Λ n f u = (hittingTimeENN Λ n f u).toReal := by rfl

/-- Expected hitting time `μ_n(f) = 𝔼[T_n(f)]` under `unifClockMeasure ↥Λ`. -/
noncomputable def meanHittingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : ℝ :=
  ∫ u, hittingTime Λ n f u ∂(unifClockMeasure ↥Λ)

/-- Definitional expansion of `meanHittingTime`. -/
theorem meanHittingTime_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) :
    meanHittingTime Λ n f = ∫ u, hittingTime Λ n f u ∂(unifClockMeasure ↥Λ) := by rfl

/-- Expected hitting-time decrement `δ_x(f) = μ_n(f) - μ_n(U_x f)` upon a ring at `x`. -/
noncomputable def jumpDelta {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (x : ↥Λ) : ℝ :=
  meanHittingTime Λ n f - meanHittingTime Λ n (naUpdate (subBoxAdj Λ) x f)

/-- Definitional expansion of `jumpDelta`. -/
theorem jumpDelta_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (x : ↥Λ) :
    jumpDelta Λ n f x =
      meanHittingTime Λ n f - meanHittingTime Λ n (naUpdate (subBoxAdj Λ) x f) := by rfl

private theorem le_univ_sup_capProfile_iff {V : Type*} [Fintype V] (n : ℕ) (g : V → WithBot ℕ) :
    (n : WithBot ℕ) ≤ Finset.univ.sup (capProfile n g) ↔ (n : WithBot ℕ) ≤ Finset.univ.sup g := by
  by_cases hV : (Finset.univ : Finset V).Nonempty
  · exact le_sup_capProfile_iff n hV g
  · simp [Finset.not_nonempty_iff_eq_empty.mp hV]

/-- Capping the initial profile at `n` leaves `hittingTimeENN Λ n` unchanged. -/
theorem hittingTimeENN_capProfile {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) :
    hittingTimeENN Λ n (capProfile n f) u = hittingTimeENN Λ n f u := by
  rw [hittingTimeENN_def, hittingTimeENN_def]
  congr 1; ext t
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  rw [naUnifState_def, naUnifState_def, ← le_univ_sup_capProfile_iff n,
    ← capProfile_applyUpdates n (subBoxAdj Λ) (unifMarkList r u) f,
    le_univ_sup_capProfile_iff n]

/-- Capping the initial profile at `n` leaves `hittingTimeNN Λ n` unchanged. -/
theorem hittingTimeNN_capProfile {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) :
    hittingTimeNN Λ n (capProfile n f) u = hittingTimeNN Λ n f u := by
  rw [hittingTimeNN_def, hittingTimeNN_def, hittingTimeENN_capProfile]

/-- Capping the initial profile at `n` leaves `hittingTime Λ n` unchanged. -/
theorem hittingTime_capProfile {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) :
    hittingTime Λ n (capProfile n f) u = hittingTime Λ n f u := by
  rw [hittingTime_def, hittingTime_def, hittingTimeENN_capProfile]

/-- Capping the initial profile at `n` leaves `meanHittingTime Λ n` unchanged. -/
theorem meanHittingTime_capProfile {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : meanHittingTime Λ n (capProfile n f) = meanHittingTime Λ n f := by
  simp_rw [meanHittingTime_def, hittingTime_capProfile]

/-- If `f` already reaches height `n`, then `hittingTimeENN Λ n f u = 0`. -/
theorem hittingTimeENN_eq_zero_of_le_sup {d : ℕ} (Λ : Finset (Fin d → ℤ)) {n : ℕ}
    {f : ↥Λ → WithBot ℕ} (hf : (n : WithBot ℕ) ≤ Finset.univ.sup f) (u : UnifSample ↥Λ) :
    hittingTimeENN Λ n f u = 0 := by
  rw [← nonpos_iff_eq_zero, hittingTimeENN_def]
  refine sInf_le ⟨0, rfl, hf.trans (Finset.sup_mono_fun fun x _ ↦ ?_)⟩
  rw [naUnifState_def]
  exact le_applyUpdates (Nat.zero_le 1) (subBoxAdj Λ) (unifMarkList 0 u) f x

/-- At level `0`, any profile with `NonemptySupport f` has `hittingTimeENN Λ 0 f u = 0`. -/
theorem hittingTimeENN_zero_of_nonemptySupport {d : ℕ} (Λ : Finset (Fin d → ℤ))
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (u : UnifSample ↥Λ) :
    hittingTimeENN Λ 0 f u = 0 :=
  let ⟨x, hx⟩ := hf
  hittingTimeENN_eq_zero_of_le_sup Λ (hx.trans (Finset.le_sup (Finset.mem_univ x))) u

/-- At level `0`, any profile with `NonemptySupport f` has `hittingTime Λ 0 f u = 0`. -/
theorem hittingTime_zero_of_nonemptySupport {d : ℕ} (Λ : Finset (Fin d → ℤ))
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (u : UnifSample ↥Λ) :
    hittingTime Λ 0 f u = 0 := by
  rw [hittingTime_def, hittingTimeENN_zero_of_nonemptySupport Λ hf u, ENNReal.toReal_zero]

private noncomputable def unifPrefixMarks {V : Type*} (m : ℕ) (u : UnifSample V) : List V :=
  List.ofFn fun i : Fin m ↦ (u i.1).2

private theorem unifPrefixMarks_prefix_of_le {V : Type*} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (u : UnifSample V) : unifPrefixMarks m₁ u <+: unifPrefixMarks m₂ u := by
  refine ⟨List.ofFn fun i : Fin (m₂ - m₁) ↦ (u (m₁ + i.1)).2, List.ext_getElem ?_ ?_⟩
  · simp only [unifPrefixMarks, List.length_append, List.length_ofFn]; omega
  · intro i hi1 hi2
    by_cases hi : i < m₁
    · have hi' : i < (unifPrefixMarks m₁ u).length := by simpa [unifPrefixMarks] using hi
      rw [List.getElem_append_left hi']
      simp [unifPrefixMarks]
    · have hi' : (unifPrefixMarks m₁ u).length ≤ i := by
        simpa [unifPrefixMarks] using not_lt.mp hi
      rw [List.getElem_append_right hi']
      simp only [unifPrefixMarks, List.length_ofFn, List.getElem_ofFn]
      congr 2; omega

private theorem naUnifState_eq_prefix {d : ℕ} (Λ : Finset (Fin d → ℤ)) (f : ↥Λ → WithBot ℕ)
    (r : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifState Λ f r u = applyUpdates (subBoxAdj Λ) (unifPrefixMarks (unifCount r u) u) f := by
  rw [naUnifState_def, unifMarkList_def]; rfl

/-- Characterization of `hittingTimeENN Λ n f u ≤ (t : ℝ≥0∞)` for every `t : ℝ≥0`. -/
theorem hittingTimeENN_le_iff {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (u : UnifSample ↥Λ) (t : ℝ≥0) :
    hittingTimeENN Λ n f u ≤ (t : ℝ≥0∞) ↔
      (n : WithBot ℕ) ≤ Finset.univ.sup (naUnifState Λ f t u) := by
  classical
  constructor
  · intro hle
    by_cases ht : Tendsto (fun m ↦ arrival unifWaitNN m u) atTop atTop
    · have hne : {a : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = a ∧
          (n : WithBot ℕ) ≤ Finset.univ.sup (naUnifState Λ f r u)}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hittingTimeENN_def, hemp, sInf_empty] at hle
        exact absurd hle (not_le_of_gt ENNReal.coe_lt_top)
      obtain ⟨_, r₁, rfl, hr₁⟩ := hne
      rw [naUnifState_eq_prefix] at hr₁
      have hex : ∃ m : ℕ, (n : WithBot ℕ) ≤
          Finset.univ.sup (applyUpdates (subBoxAdj Λ) (unifPrefixMarks m u) f) :=
        ⟨unifCount r₁ u, hr₁⟩
      let m₀ := Nat.find hex
      have hm₀ := Nat.find_spec hex
      have hmin : (arrival unifWaitNN m₀ u : ℝ≥0∞) ≤ hittingTimeENN Λ n f u := by
        rw [hittingTimeENN_def]
        refine le_sInf ?_
        rintro _ ⟨r, rfl, hr⟩
        rw [naUnifState_eq_prefix] at hr
        have hm_le : m₀ ≤ unifCount r u := Nat.find_min' hex hr
        rw [unifCount_def] at hm_le
        exact ENNReal.coe_le_coe.mpr ((le_renewalCountNat_iff ht).mp hm_le)
      have hm₀_le : m₀ ≤ unifCount t u := by
        rw [unifCount_def]
        exact (le_renewalCountNat_iff ht).mpr (ENNReal.coe_le_coe.mp (hmin.trans hle))
      obtain ⟨ys, hys⟩ := unifPrefixMarks_prefix_of_le hm₀_le u
      have hpre_le := applyUpdates_prefix_le (Nat.zero_le 1) (subBoxAdj Λ)
        (unifPrefixMarks m₀ u) ys f
      rw [hys, ← naUnifState_eq_prefix] at hpre_le
      exact hm₀.trans (Finset.sup_mono_fun fun x _ ↦ hpre_le x)
    · have hzero : ∀ r : ℝ≥0, naUnifState Λ f r u = f := fun r ↦ by
        rw [naUnifState_def, unifMarkList_def, unifCount_def,
          renewalCountNat_eq_zero_of_not_tendsto unifWaitNN ht r, List.ofFn_zero,
          applyUpdates_nil]
      by_cases hf : (n : WithBot ℕ) ≤ Finset.univ.sup f
      · rwa [hzero t]
      · have hemp : {a : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = a ∧
            (n : WithBot ℕ) ≤ Finset.univ.sup (naUnifState Λ f r u)} = ∅ := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro r _
          rwa [hzero r]
        rw [hittingTimeENN_def, hemp, sInf_empty] at hle
        exact absurd hle (not_le_of_gt ENNReal.coe_lt_top)
  · intro hsup
    rw [hittingTimeENN_def]
    exact sInf_le ⟨t, rfl, hsup⟩

/-- The all-`⊥` profile never reaches any height `n : ℕ`. -/
theorem hittingTimeENN_bot {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) (u : UnifSample ↥Λ) :
    hittingTimeENN Λ n (fun _ ↦ ⊥) u = ⊤ := by
  rw [hittingTimeENN_def]
  have hemp : {t : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = t ∧
      (n : WithBot ℕ) ≤ Finset.univ.sup (naUnifState Λ (fun _ ↦ ⊥) r u)} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro r _
    have hbot : naUnifState Λ (fun _ ↦ ⊥) r u = ⊥ := by
      rw [naUnifState_def]; exact applyUpdates_bot (subBoxAdj Λ) _
    rw [hbot]; simp
  rw [hemp, sInf_empty]

/-- Measurability of `hittingTimeENN Λ n f`. -/
theorem measurable_hittingTimeENN {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : Measurable (hittingTimeENN Λ n f) := by
  refine measurable_of_Iic fun a ↦ ?_
  cases a with
  | top =>
    have huniv : hittingTimeENN Λ n f ⁻¹' Set.Iic ⊤ = Set.univ := by ext u; simp
    rw [huniv]; exact MeasurableSet.univ
  | coe t =>
    have heq : hittingTimeENN Λ n f ⁻¹' Set.Iic (t : ℝ≥0∞) =
        {u : UnifSample ↥Λ | naUnifState Λ f t u ∈
          {g : ↥Λ → WithBot ℕ | (n : WithBot ℕ) ≤ Finset.univ.sup g}} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hittingTimeENN_le_iff]
    rw [heq]
    exact measurableSet_naUnifState Λ f t _

/-- Measurability of `hittingTimeNN Λ n f`. -/
theorem measurable_hittingTimeNN {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : Measurable (hittingTimeNN Λ n f) :=
  ENNReal.measurable_toNNReal.comp (measurable_hittingTimeENN Λ n f)

/-- Measurability of `hittingTime Λ n f`. -/
theorem measurable_hittingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : Measurable (hittingTime Λ n f) :=
  ENNReal.measurable_toReal.comp (measurable_hittingTimeENN Λ n f)

/-- Monotonicity: larger initial profiles have smaller or equal `hittingTimeENN`. -/
theorem hittingTimeENN_anti {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    {f g : ↥Λ → WithBot ℕ} (hfg : f ≤ g) (u : UnifSample ↥Λ) :
    hittingTimeENN Λ n g u ≤ hittingTimeENN Λ n f u := by
  rw [hittingTimeENN_def, hittingTimeENN_def]
  refine sInf_le_sInf fun t ⟨r, hr, hsup⟩ ↦ ⟨r, hr, hsup.trans ?_⟩
  exact Finset.sup_mono_fun fun x _ ↦ naUnifState_mono Λ hfg r u x

/-- Monotonicity of `hittingTime` when `hittingTimeENN Λ n f u ≠ ⊤`. -/
theorem hittingTime_anti {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    {f g : ↥Λ → WithBot ℕ} (hfg : f ≤ g) {u : UnifSample ↥Λ}
    (hfin : hittingTimeENN Λ n f u ≠ ⊤) : hittingTime Λ n g u ≤ hittingTime Λ n f u :=
  ENNReal.toReal_mono hfin (hittingTimeENN_anti Λ n hfg u)

end HittingTimesDefs

/-! ### Gamma dominance `T_n ≤_st Gamma(n, 1)`, integrability, and `μ_n(f) ≤ n` -/

section GammaDominance

private theorem measurePreserving_integral_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {φ : α → β} {μ : Measure α} {ν : Measure β}
    (hmp : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ a, g (φ a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq, integral_map_of_stronglyMeasurable hmp.measurable hg.stronglyMeasurable]

private theorem add_count_le_applyUpdates {V : Type*} [DecidableEq V] [BEq V] [LawfulBEq V]
    (adj : V → Finset V) (x₀ : V) (xs : List V) (f : V → WithBot ℕ) :
    f x₀ + ((xs.count x₀ : ℕ) : WithBot ℕ) ≤ applyUpdates adj xs f x₀ := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [applyUpdates_cons]
    by_cases hxx : x = x₀
    · subst hxx
      rw [List.count_cons_self, Nat.cast_succ, add_comm (xs.count x : WithBot ℕ) 1, ← add_assoc]
      have ih' := ih (naUpdate adj x f)
      rwa [naUpdate_self] at ih'
    · have hcnt : (x :: xs).count x₀ = xs.count x₀ := by simp [hxx]
      rw [hcnt]
      have hle : f x₀ ≤ naUpdate adj x f x₀ := le_naUpdate (Nat.zero_le 1) adj x f x₀
      exact (add_le_add_left hle _).trans (ih (naUpdate adj x f))

private theorem count_map_snd_eq_length_filter {α β : Type*} [BEq β] [LawfulBEq β]
    (l : List (α × β)) (b : β) :
    (l.map Prod.snd).count b = (l.filter (fun q ↦ q.2 == b)).length := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    by_cases hq : q.2 = b
    · subst hq; simp [ih]
    · simp [hq, ih]

private theorem coe_arrival_streamNNReal_succ (m : ℕ) (w : ℕ → ℝ) :
    (arrival streamNNReal (m + 1) w : ℝ) = streamArrival 1 m w := by
  rw [arrival_streamNNReal_eq_streamPartialSum, streamArrival_def, ite_eq_left one_pos, div_one]

private theorem le_count_boxMarkList {V : Type*} [Fintype V] [DecidableEq V] [BEq V] [LawfulBEq V]
    {t : ℝ≥0} {ω : SiteClockSample V} (hω : GoodSiteClocks V ω) (x₀ : V) :
    renewalCountNat streamNNReal t (ω x₀) ≤ (boxMarkList t ω).count x₀ := by
  have hgood := (goodSiteClocks_iff ω).mp hω
  let rings := boxClockRings t ω
  let k := renewalCountNat streamNNReal t (ω x₀)
  let filt := rings.filter (fun q ↦ q.2 == x₀)
  have hnodup_rings : rings.Nodup :=
    (List.pairwise_map.mp (validRingTimes_boxClockRings t hω).2).imp
      fun {a b} (h : a.1 < b.1) (heq : a = b) ↦ lt_irrefl _ (heq ▸ h)
  have hnodup_filt : filt.Nodup := hnodup_rings.filter _
  let g : ℕ → ℝ × V := fun m ↦ (streamArrival 1 m (ω x₀), x₀)
  have hstrict : StrictMono fun m ↦ streamArrival 1 m (ω x₀) := by
    have hsm := strictMono_arrival_succ (T := streamNNReal) (ω := ω x₀) fun m ↦
      Real.toNNReal_pos.mpr (hgood.1 x₀ (m + 1))
    intro a b hab
    dsimp only
    rw [← coe_arrival_streamNNReal_succ, ← coe_arrival_streamNNReal_succ]
    exact_mod_cast hsm hab
  have hinj : Function.Injective g := fun a b hab ↦ hstrict.injective (congrArg Prod.fst hab)
  have himg : (Finset.range k).image g ⊆ filt.toFinset := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    have harr_le : arrival streamNNReal (m + 1) (ω x₀) ≤ t :=
      (le_renewalCountNat_iff (hgood.2.1 x₀)).mp (Nat.succ_le_of_lt hm)
    have h0 : (0 : ℝ≥0) < arrival streamNNReal (m + 1) (ω x₀) := by
      have hpos0 : 0 < streamNNReal 0 (ω x₀) := Real.toNNReal_pos.mpr (hgood.1 x₀ 0)
      have hle0 := monotone_arrival streamNNReal (ω x₀) (Nat.succ_le_succ (Nat.zero_le m))
      change arrival streamNNReal (0 + 1) (ω x₀) ≤ _ at hle0
      rw [arrival_succ, arrival_zero, zero_add] at hle0
      exact hpos0.trans_le hle0
    have hpos_m : 0 < streamArrival 1 m (ω x₀) := by
      rw [← coe_arrival_streamNNReal_succ]; exact_mod_cast h0
    have hle_m : streamArrival 1 m (ω x₀) ≤ (t : ℝ) := by
      rw [← coe_arrival_streamNNReal_succ]; exact_mod_cast harr_le
    have hmem_rings : (streamArrival 1 m (ω x₀), x₀) ∈ rings :=
      (mem_boxClockRings_iff t hω _ _).mpr ⟨⟨hpos_m, hle_m⟩, m, rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hmem_rings, by simp [g]⟩
  have hcard : k ≤ filt.length := by
    calc k = (Finset.range k).card := (Finset.card_range k).symm
      _ = ((Finset.range k).image g).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ filt.toFinset.card := Finset.card_le_card himg
      _ = filt.length := List.toFinset_card_of_nodup hnodup_filt
  rw [boxMarkList_def, count_map_snd_eq_length_filter]
  exact hcard

private theorem hittingTimeENN_latToUnif_le_arrival {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] {f : ↥Λ → WithBot ℕ} {x₀ : ↥Λ} (hx₀ : (0 : WithBot ℕ) ≤ f x₀)
    {ω : SiteClockSample ↥Λ} (hω : GoodSiteClocks ↥Λ ω) (n : ℕ) :
    hittingTimeENN Λ n f (latToUnif ω) ≤ (arrival streamNNReal n (ω x₀) : ℝ≥0∞) := by
  have hgood := (goodSiteClocks_iff ω).mp hω
  let t : ℝ≥0 := arrival streamNNReal n (ω x₀)
  rw [hittingTimeENN_le_iff]
  have hn_cnt : n ≤ renewalCountNat streamNNReal t (ω x₀) :=
    (le_renewalCountNat_iff (hgood.2.1 x₀)).mpr le_rfl
  have hn_mark : n ≤ (unifMarkList t (latToUnif ω)).count x₀ := by
    rw [unifMarkList_latToUnif_eq t hω]
    exact hn_cnt.trans (le_count_boxMarkList hω x₀)
  have hle_val : (n : WithBot ℕ) ≤ naUnifState Λ f t (latToUnif ω) x₀ := by
    rw [naUnifState_def]
    calc (n : WithBot ℕ)
        ≤ ((unifMarkList t (latToUnif ω)).count x₀ : WithBot ℕ) :=
          WithBot.coe_le_coe.mpr hn_mark
      _ = (0 : WithBot ℕ) + ((unifMarkList t (latToUnif ω)).count x₀ : WithBot ℕ) :=
          (zero_add _).symm
      _ ≤ f x₀ + ((unifMarkList t (latToUnif ω)).count x₀ : WithBot ℕ) :=
          add_le_add_left hx₀ _
      _ ≤ applyUpdates (subBoxAdj Λ) (unifMarkList t (latToUnif ω)) f x₀ :=
          add_count_le_applyUpdates (subBoxAdj Λ) x₀ _ f
  exact hle_val.trans (Finset.le_sup (Finset.mem_univ x₀))

private theorem hasLaw_arrival_siteClockMeasure {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (x₀ : ↥Λ) {n : ℕ} (hn : n ≠ 0) :
    HasLaw (fun ω : SiteClockSample ↥Λ ↦ (arrival streamNNReal n (ω x₀) : ℝ))
      (gammaMeasure (n : ℝ) 1) (siteClockMeasure ↥Λ) := by
  have hstream := hasLaw_arrival_gammaMeasure (P := poissonStreamMeasure) (r := (1 : ℝ≥0))
    iIndepFun_streamNNReal hasLaw_streamNNReal_expMeasure hn
  have heval_meas : Measurable fun ω : SiteClockSample ↥Λ ↦ ω x₀ := measurable_pi_apply x₀
  have hmap_eval : (siteClockMeasure ↥Λ).map (fun ω : SiteClockSample ↥Λ ↦ ω x₀) =
      poissonStreamMeasure := by
    rw [siteClockMeasure_def, Measure.infinitePi_map_eval]
  have harr_meas : Measurable fun w : ℕ → ℝ ↦ (arrival streamNNReal n w : ℝ) :=
    (measurable_arrival measurable_streamNNReal n).coe_nnreal_real
  refine ⟨(harr_meas.comp heval_meas).aemeasurable, ?_⟩
  change (siteClockMeasure ↥Λ).map ((fun w : ℕ → ℝ ↦ (arrival streamNNReal n w : ℝ)) ∘
    fun ω : SiteClockSample ↥Λ ↦ ω x₀) = gammaMeasure (n : ℝ) 1
  rw [← Measure.map_map harr_meas heval_meas, hmap_eval]
  simpa using hstream.map_eq

private theorem integrable_arrival_siteClockMeasure {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (x₀ : ↥Λ) {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun ω : SiteClockSample ↥Λ ↦ (arrival streamNNReal n (ω x₀) : ℝ))
      (siteClockMeasure ↥Λ) := by
  have hlaw := hasLaw_arrival_siteClockMeasure Λ x₀ hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hid_int : Integrable (fun x : ℝ ↦ x) (gammaMeasure (n : ℝ) 1) := by
    simpa using integrable_pow_gammaMeasure hn_pos one_pos 1
  exact hlaw.integrable hid_int

/-- Stochastic dominance in `ℝ≥0∞`: `P(T_n(f) > t) ≤ P(Γ_n > t)` for `n ≥ 1` and
`NonemptySupport f`. -/
theorem measure_hittingTimeENN_gt_le_gamma {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {n : ℕ} (hn : 1 ≤ n) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (t : ℝ≥0) :
    unifClockMeasure ↥Λ {u | (t : ℝ≥0∞) < hittingTimeENN Λ n f u} ≤
      gammaMeasure (n : ℝ) 1 (Set.Ioi (t : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hf
  have hmeas_set : MeasurableSet {u : UnifSample ↥Λ | (t : ℝ≥0∞) < hittingTimeENN Λ n f u} :=
    (measurable_hittingTimeENN Λ n f) measurableSet_Ioi
  have hmp := measurePreserving_latToUnif ↥Λ
  have hlaw := hasLaw_arrival_siteClockMeasure Λ x₀ (Nat.pos_iff_ne_zero.mp hn)
  have hsub : latToUnif ⁻¹' {u : UnifSample ↥Λ | (t : ℝ≥0∞) < hittingTimeENN Λ n f u} ∩
      {ω : SiteClockSample ↥Λ | GoodSiteClocks ↥Λ ω} ⊆
      {ω : SiteClockSample ↥Λ | (t : ℝ) < (arrival streamNNReal n (ω x₀) : ℝ)} := by
    intro ω ⟨hgt, hω⟩
    exact_mod_cast ENNReal.coe_lt_coe.mp
      (hgt.trans_le (hittingTimeENN_latToUnif_le_arrival Λ hx₀ hω n))
  have hae_eq : (latToUnif ⁻¹' {u : UnifSample ↥Λ | (t : ℝ≥0∞) < hittingTimeENN Λ n f u} :
      Set (SiteClockSample ↥Λ)) =ᵐ[siteClockMeasure ↥Λ]
      ↑(latToUnif ⁻¹' {u : UnifSample ↥Λ | (t : ℝ≥0∞) < hittingTimeENN Λ n f u} ∩
        {ω : SiteClockSample ↥Λ | GoodSiteClocks ↥Λ ω}) := by
    filter_upwards [ae_goodSiteClocks] with ω hω
    simp [hω]
  have hm_arr : Measurable fun ω : SiteClockSample ↥Λ ↦ (arrival streamNNReal n (ω x₀) : ℝ) :=
    ((measurable_arrival measurable_streamNNReal n).coe_nnreal_real).comp (measurable_pi_apply x₀)
  calc unifClockMeasure ↥Λ {u | (t : ℝ≥0∞) < hittingTimeENN Λ n f u}
      = siteClockMeasure ↥Λ
          (latToUnif ⁻¹' {u : UnifSample ↥Λ | (t : ℝ≥0∞) < hittingTimeENN Λ n f u}) :=
        (hmp.measure_preimage hmeas_set.nullMeasurableSet).symm
    _ = siteClockMeasure ↥Λ
          (latToUnif ⁻¹' {u : UnifSample ↥Λ | (t : ℝ≥0∞) < hittingTimeENN Λ n f u} ∩
            {ω : SiteClockSample ↥Λ | GoodSiteClocks ↥Λ ω}) :=
        measure_congr hae_eq
    _ ≤ siteClockMeasure ↥Λ
          {ω : SiteClockSample ↥Λ | (t : ℝ) < (arrival streamNNReal n (ω x₀) : ℝ)} :=
        measure_mono hsub
    _ = gammaMeasure (n : ℝ) 1 (Set.Ioi (t : ℝ)) := by
        rw [← hlaw.map_eq, Measure.map_apply hm_arr measurableSet_Ioi]
        rfl

/-- Almost surely under `unifClockMeasure ↥Λ`, `hittingTimeENN Λ n f u < ⊤` when
`NonemptySupport f`. -/
theorem ae_hittingTimeENN_lt_top {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) :
    ∀ᵐ u ∂(unifClockMeasure ↥Λ), hittingTimeENN Λ n f u < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf
  have hmp := measurePreserving_latToUnif ↥Λ
  have hmeas_set : MeasurableSet {u : UnifSample ↥Λ | hittingTimeENN Λ n f u < ⊤} :=
    (measurable_hittingTimeENN Λ n f) measurableSet_Iio
  have hae_site : ∀ᵐ ω ∂(siteClockMeasure ↥Λ), hittingTimeENN Λ n f (latToUnif ω) < ⊤ := by
    filter_upwards [ae_goodSiteClocks] with ω hω
    exact (hittingTimeENN_latToUnif_le_arrival Λ hx₀ hω n).trans_lt ENNReal.coe_lt_top
  rw [ae_iff] at hae_site ⊢
  have hpre : {u : UnifSample ↥Λ | ¬ hittingTimeENN Λ n f u < ⊤} =
      ({u : UnifSample ↥Λ | hittingTimeENN Λ n f u < ⊤})ᶜ := rfl
  rw [hpre, ← hmp.measure_preimage hmeas_set.compl.nullMeasurableSet]
  exact hae_site

/-- Almost surely under `unifClockMeasure ↥Λ`, `hittingTime Λ n f u = (hittingTimeNN Λ n f u : ℝ)`
when `NonemptySupport f`. -/
theorem ae_hittingTime_eq_hittingTimeNN {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) :
    ∀ᵐ u ∂(unifClockMeasure ↥Λ), hittingTime Λ n f u = (hittingTimeNN Λ n f u : ℝ) := by
  filter_upwards [ae_hittingTimeENN_lt_top Λ n hf] with u _
  rw [hittingTime_def, hittingTimeNN_def]; rfl

private theorem hittingTime_eq_zero_of_not_nonemptySupport {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : ¬ NonemptySupport f) (u : UnifSample ↥Λ) :
    hittingTime Λ n f u = 0 := by
  have hbot : f = fun _ ↦ ⊥ := by
    ext x
    by_contra hne
    exact hf ⟨x, (bot_lt_iff_zero_le (f x)).mp (bot_lt_iff_ne_bot.mpr hne)⟩
  rw [hbot, hittingTime_def, hittingTimeENN_bot, ENNReal.toReal_top]

/-- `hittingTime Λ n f` is integrable with respect to `unifClockMeasure ↥Λ` for all `f` and
`n`. -/
theorem integrable_hittingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : Integrable (hittingTime Λ n f) (unifClockMeasure ↥Λ) := by
  by_cases hf : NonemptySupport f
  · cases n with
    | zero =>
      have h0 : hittingTime Λ 0 f = 0 := funext (hittingTime_zero_of_nonemptySupport Λ hf)
      rw [h0]
      exact integrable_zero _ _ _
    | succ n =>
      obtain ⟨x₀, hx₀⟩ := hf
      have harr_int := integrable_arrival_siteClockMeasure Λ x₀ (Nat.add_one_ne_zero n)
      have hcomp_int : Integrable (hittingTime Λ (n + 1) f ∘ latToUnif)
          (siteClockMeasure ↥Λ) := by
        refine harr_int.mono' ((measurable_hittingTime Λ (n + 1) f).comp
          measurable_latToUnif).aestronglyMeasurable ?_
        filter_upwards [ae_goodSiteClocks] with ω hω
        have hle := hittingTimeENN_latToUnif_le_arrival Λ hx₀ hω (n + 1)
        have hnonneg : 0 ≤ hittingTime Λ (n + 1) f (latToUnif ω) := ENNReal.toReal_nonneg
        have hreal : hittingTime Λ (n + 1) f (latToUnif ω) ≤
            (arrival streamNNReal (n + 1) (ω x₀) : ℝ) := by
          rw [hittingTime_def]
          exact ENNReal.toReal_mono ENNReal.coe_ne_top hle
        rw [Function.comp_apply, Real.norm_of_nonneg hnonneg]
        exact hreal
      exact ((measurePreserving_latToUnif ↥Λ).integrable_comp
        (measurable_hittingTime Λ (n + 1) f).aestronglyMeasurable).mp hcomp_int
  · have h0 : hittingTime Λ n f = 0 := funext (hittingTime_eq_zero_of_not_nonemptySupport Λ n hf)
    rw [h0]
    exact integrable_zero _ _ _

/-- `meanHittingTime Λ n f` is always nonnegative. -/
theorem meanHittingTime_nonneg {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) : 0 ≤ meanHittingTime Λ n f :=
  integral_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- At level `0`, `meanHittingTime Λ 0 f = 0` whenever `NonemptySupport f`. -/
theorem meanHittingTime_zero_of_nonemptySupport {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) : meanHittingTime Λ 0 f = 0 := by
  simp_rw [meanHittingTime_def, hittingTime_zero_of_nonemptySupport Λ hf]
  exact integral_zero _ _

/-- If `f` already reaches height `n`, then `meanHittingTime Λ n f = 0`. -/
theorem meanHittingTime_eq_zero_of_le_sup {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] {n : ℕ}
    {f : ↥Λ → WithBot ℕ} (hf : (n : WithBot ℕ) ≤ Finset.univ.sup f) :
    meanHittingTime Λ n f = 0 := by
  simp_rw [meanHittingTime_def, hittingTime_def, hittingTimeENN_eq_zero_of_le_sup Λ hf,
    ENNReal.toReal_zero]
  exact integral_zero _ _

/-- Expected hitting time bound `μ_n(f) ≤ n` whenever `NonemptySupport f`. -/
theorem meanHittingTime_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) : meanHittingTime Λ n f ≤ (n : ℝ) := by
  cases n with
  | zero =>
    rw [meanHittingTime_zero_of_nonemptySupport Λ hf]
    simp
  | succ n =>
    obtain ⟨x₀, hx₀⟩ := hf
    have hlaw := hasLaw_arrival_siteClockMeasure Λ x₀ (Nat.add_one_ne_zero n)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have harr_int := integrable_arrival_siteClockMeasure Λ x₀ (Nat.add_one_ne_zero n)
    have hcomp_int : Integrable (hittingTime Λ (n + 1) f ∘ latToUnif)
        (siteClockMeasure ↥Λ) :=
      ((measurePreserving_latToUnif ↥Λ).integrable_comp
        (measurable_hittingTime Λ (n + 1) f).aestronglyMeasurable).mpr
        (integrable_hittingTime Λ (n + 1) f)
    have hae_le : (hittingTime Λ (n + 1) f ∘ latToUnif) ≤ᵐ[siteClockMeasure ↥Λ]
        fun ω : SiteClockSample ↥Λ ↦ (arrival streamNNReal (n + 1) (ω x₀) : ℝ) := by
      filter_upwards [ae_goodSiteClocks] with ω hω
      rw [Function.comp_apply, hittingTime_def]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top
        (hittingTimeENN_latToUnif_le_arrival Λ hx₀ hω _)
    calc meanHittingTime Λ (n + 1) f
        = ∫ ω, hittingTime Λ (n + 1) f (latToUnif ω) ∂(siteClockMeasure ↥Λ) :=
          (measurePreserving_integral_comp (measurePreserving_latToUnif ↥Λ)
            (measurable_hittingTime Λ (n + 1) f)).symm
      _ ≤ ∫ ω, (arrival streamNNReal (n + 1) (ω x₀) : ℝ) ∂(siteClockMeasure ↥Λ) :=
          integral_mono_ae hcomp_int harr_int hae_le
      _ = ∫ x : ℝ, x ∂gammaMeasure ((n + 1 : ℕ) : ℝ) 1 := hlaw.integral_eq
      _ = ((n + 1 : ℕ) : ℝ) := by rw [integral_id_gammaMeasure hn_pos one_pos, div_one]

/-- Expected hitting time `μ_n(f)` is antitone in `f` on nonempty-support profiles. -/
theorem meanHittingTime_anti {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {f g : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (hfg : f ≤ g) :
    meanHittingTime Λ n g ≤ meanHittingTime Λ n f := by
  refine integral_mono_ae (integrable_hittingTime Λ n g) (integrable_hittingTime Λ n f) ?_
  filter_upwards [ae_hittingTimeENN_lt_top Λ n hf] with u hu
  exact hittingTime_anti Λ n hfg hu.ne

/-- Every jump decrement `δ_x(f)` is nonnegative when `NonemptySupport f`. -/
theorem jumpDelta_nonneg {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (x : ↥Λ) : 0 ≤ jumpDelta Λ n f x := by
  rw [jumpDelta_def, sub_nonneg]
  exact meanHittingTime_anti Λ n hf (le_naUpdate (Nat.zero_le 1) (subBoxAdj Λ) x f)

/-- Exponential integrability `𝔼[exp(λ T_n(f))] < ∞` for all `λ < 1` when `NonemptySupport f`. -/
theorem integrable_exp_mul_hittingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) {lam : ℝ} (hlam : lam < 1) :
    Integrable (fun u ↦ Real.exp (lam * hittingTime Λ n f u)) (unifClockMeasure ↥Λ) := by
  have hm_meas : Measurable fun u ↦ Real.exp (lam * hittingTime Λ n f u) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_hittingTime Λ n f))
  by_cases hnonpos : lam ≤ 0
  · refine Integrable.of_bound hm_meas.aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hnonpos ENNReal.toReal_nonneg)
  · have hpos : 0 < lam := lt_of_not_ge hnonpos
    cases n with
    | zero =>
      have h1 : (fun u ↦ Real.exp (lam * hittingTime Λ 0 f u)) = fun _ ↦ 1 := by
        ext u; simp [hittingTime_zero_of_nonemptySupport Λ hf u]
      rw [h1]
      exact integrable_const 1
    | succ n =>
      obtain ⟨x₀, hx₀⟩ := hf
      have hlaw := hasLaw_arrival_siteClockMeasure Λ x₀ (Nat.add_one_ne_zero n)
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hexp_gamma : Integrable (fun x : ℝ ↦ Real.exp (lam * x))
          (gammaMeasure ((n + 1 : ℕ) : ℝ) 1) :=
        integrable_exp_mul_id_gammaMeasure hn_pos one_pos hlam
      have hexp_site : Integrable (fun ω : SiteClockSample ↥Λ ↦
          Real.exp (lam * (arrival streamNNReal (n + 1) (ω x₀) : ℝ))) (siteClockMeasure ↥Λ) :=
        hlaw.integrable_comp hexp_gamma
      have hcomp_int : Integrable
          ((fun u ↦ Real.exp (lam * hittingTime Λ (n + 1) f u)) ∘ latToUnif)
          (siteClockMeasure ↥Λ) := by
        refine hexp_site.mono' (hm_meas.comp measurable_latToUnif).aestronglyMeasurable ?_
        filter_upwards [ae_goodSiteClocks] with ω hω
        rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hpos.le)
        rw [hittingTime_def]
        exact ENNReal.toReal_mono ENNReal.coe_ne_top
          (hittingTimeENN_latToUnif_le_arrival Λ hx₀ hω (n + 1))
      exact ((measurePreserving_latToUnif ↥Λ).integrable_comp
        hm_meas.aestronglyMeasurable).mp hcomp_int

/-- Real-valued tail comparison `P(T_n(f) > t) ≤ P(Γ_n > t)` for `t ≥ 0` and `n ≥ 1`. -/
theorem measureReal_hittingTime_gt_le_gamma {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {n : ℕ} (hn : 1 ≤ n) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) {t : ℝ} (ht : 0 ≤ t) :
    (unifClockMeasure ↥Λ).real {u | t < hittingTime Λ n f u} ≤
      (gammaMeasure (n : ℝ) 1).real (Set.Ioi t) := by
  let tnn := Real.toNNReal t
  have htnn : (tnn : ℝ) = t := Real.coe_toNNReal t ht
  have hsub : {u : UnifSample ↥Λ | t < hittingTime Λ n f u} ⊆
      {u : UnifSample ↥Λ | (tnn : ℝ≥0∞) < hittingTimeENN Λ n f u} := by
    intro u hu
    rw [Set.mem_ofPred_eq, hittingTime_def] at hu
    rw [Set.mem_ofPred_eq]
    by_cases htop : hittingTimeENN Λ n f u = ⊤
    · rw [htop]; exact ENNReal.coe_lt_top
    · rw [← ENNReal.ofReal_coe_nnreal, htnn, ENNReal.ofReal_lt_iff_lt_toReal ht htop]
      exact hu
  have henn : unifClockMeasure ↥Λ {u | t < hittingTime Λ n f u} ≤
      gammaMeasure (n : ℝ) 1 (Set.Ioi t) :=
    (measure_mono hsub).trans (by
      simpa [htnn] using measure_hittingTimeENN_gt_le_gamma Λ hn hf tnn)
  have _ : IsProbabilityMeasure (gammaMeasure (n : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast hn) one_pos
  rw [Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) henn

end GammaDominance

/-! ### First-ring decomposition and `eq:jumps_simplex` -/

section FirstRingEquation

private theorem arrival_shiftUnif {V : Type*} (k : ℕ) (u : UnifSample V) :
    arrival unifWaitNN k (shiftUnif 1 u) = arrival (fun i ↦ unifWaitNN (1 + i)) k u := by
  induction k with
  | zero => simp [arrival_zero]
  | succ k ih =>
    rw [arrival_succ, arrival_succ, ih, unifWaitNN_apply, unifWaitNN_apply, shiftUnif_apply]

private theorem tendsto_arrival_shiftUnif {V : Type*} {u : UnifSample V}
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) :
    Tendsto (fun k ↦ arrival unifWaitNN k (shiftUnif 1 u)) atTop atTop := by
  rw [tendsto_atTop_atTop] at ht ⊢
  intro b
  obtain ⟨N, hN⟩ := ht (unifWaitNN 0 u + b)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := hN (1 + k) (by omega)
  rw [arrival_add unifWaitNN 1 k u, arrival_succ, arrival_zero, zero_add,
    ← arrival_shiftUnif k u] at h1
  exact le_of_add_le_add_left h1

private theorem unifCount_lt_firstWait_eq_zero {V : Type*} {u : UnifSample V}
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) {t : ℝ≥0}
    (hlt : t < unifWaitNN 0 u) : unifCount t u = 0 := by
  rw [unifCount_def, renewalCountNat_eq_iff ht, arrival_zero, arrival_succ, arrival_zero,
    zero_add]
  exact ⟨bot_le, hlt⟩

private theorem unifCount_firstWait_add {V : Type*} {u : UnifSample V}
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) (s : ℝ≥0) :
    unifCount (unifWaitNN 0 u + s) u = unifCount s (shiftUnif 1 u) + 1 := by
  have ht' := tendsto_arrival_shiftUnif ht
  rw [unifCount_def, unifCount_def, renewalCountNat_eq_iff ht]
  have harr_add : ∀ k : ℕ, arrival unifWaitNN (k + 1) u =
      unifWaitNN 0 u + arrival unifWaitNN k (shiftUnif 1 u) := fun k ↦ by
    rw [Nat.add_comm k 1, arrival_add unifWaitNN 1 k u, arrival_succ, arrival_zero, zero_add,
      arrival_shiftUnif]
  rw [harr_add, harr_add]
  exact ⟨add_le_add_right (arrival_renewalCountNat_le ht' s) _,
    add_lt_add_right (lt_arrival_renewalCountNat_succ ht' s) _⟩

private theorem unifMarkList_firstWait_add {V : Type*} {u : UnifSample V}
    (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) (s : ℝ≥0) :
    unifMarkList (unifWaitNN 0 u + s) u = (u 0).2 :: unifMarkList s (shiftUnif 1 u) := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · simp only [length_unifMarkList, List.length_cons, unifCount_firstWait_add ht s]
  · cases i with
    | zero => simp [unifMarkList_def]
    | succ j =>
      have hj : j < (unifMarkList s (shiftUnif 1 u)).length := by
        simp only [List.length_cons] at hi2; omega
      rw [getElem_unifMarkList _ _ _ hi1, List.getElem_cons_succ,
        getElem_unifMarkList _ _ _ hj, shiftUnif_apply, Nat.add_comm 1 j]

private theorem hittingTimeENN_eq_add_of_le_iff {a b c : ℝ≥0∞} (hc : c ≠ ⊤) (hle : c ≤ a)
    (hiff : ∀ s : ℝ≥0, a ≤ c + (s : ℝ≥0∞) ↔ b ≤ (s : ℝ≥0∞)) : a = c + b := by
  have hc_eq : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc
  have hbound : ∀ ha_ne : a ≠ ⊤, b ≤ ((a.toNNReal - c.toNNReal : ℝ≥0) : ℝ≥0∞) := fun ha_ne ↦ by
    let a' := a.toNNReal
    have ha' : (a' : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha_ne
    have hca : c.toNNReal ≤ a' := by
      rw [← ENNReal.coe_le_coe, ha', hc_eq]; exact hle
    have hsum : a ≤ c + ((a' - c.toNNReal : ℝ≥0) : ℝ≥0∞) := le_of_eq <| by
      calc a = (a' : ℝ≥0∞) := ha'.symm
        _ = ((c.toNNReal + (a' - c.toNNReal) : ℝ≥0) : ℝ≥0∞) := by rw [add_tsub_cancel_of_le hca]
        _ = c + ((a' - c.toNNReal : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_add, hc_eq]
    exact (hiff (a' - c.toNNReal)).mp hsum
  cases b with
  | top =>
    by_contra hne
    rw [add_top] at hne
    exact not_le_of_gt ENNReal.coe_lt_top (hbound hne)
  | coe r =>
    apply le_antisymm
    · exact (hiff r).mpr le_rfl
    · have ha_ne : a ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hc, ENNReal.coe_ne_top⟩)
          ((hiff r).mpr le_rfl)
      have ha' : (a.toNNReal : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha_ne
      have hca : c.toNNReal ≤ a.toNNReal := by
        rw [← ENNReal.coe_le_coe, ha', hc_eq]; exact hle
      have hbr := ENNReal.coe_le_coe.mp (hbound ha_ne)
      rw [← ha', ← hc_eq, ← ENNReal.coe_add, ENNReal.coe_le_coe]
      exact (add_le_add_right hbr c.toNNReal).trans (le_of_eq (add_tsub_cancel_of_le hca))

/-- Pathwise first-ring identity for `hittingTimeENN` when `Finset.univ.sup f < n` and arrival
times diverge. -/
theorem hittingTimeENN_eq_first_add_shift {d : ℕ} (Λ : Finset (Fin d → ℤ)) {n : ℕ}
    {f : ↥Λ → WithBot ℕ} (hsup : Finset.univ.sup f < (n : WithBot ℕ))
    {u : UnifSample ↥Λ} (ht : Tendsto (fun k ↦ arrival unifWaitNN k u) atTop atTop) :
    hittingTimeENN Λ n f u = (unifWaitNN 0 u : ℝ≥0∞) +
      hittingTimeENN Λ n (naUpdate (subBoxAdj Λ) (u 0).2 f) (shiftUnif 1 u) := by
  have hle_w0 : (unifWaitNN 0 u : ℝ≥0∞) ≤ hittingTimeENN Λ n f u := by
    by_contra hlt
    push Not at hlt
    let t := (hittingTimeENN Λ n f u).toNNReal
    have ht_lt_top : hittingTimeENN Λ n f u < ⊤ := hlt.trans ENNReal.coe_lt_top
    have ht_eq : (t : ℝ≥0∞) = hittingTimeENN Λ n f u := ENNReal.coe_toNNReal ht_lt_top.ne
    have ht_lt : t < unifWaitNN 0 u := by rw [← ENNReal.coe_lt_coe, ht_eq]; exact hlt
    have hhit := (hittingTimeENN_le_iff Λ n f u t).mp ht_eq.ge
    rw [naUnifState_def, unifMarkList_def, unifCount_lt_firstWait_eq_zero ht ht_lt] at hhit
    simp only [List.ofFn_zero, applyUpdates_nil] at hhit
    exact (lt_of_le_of_lt hhit hsup).false
  refine hittingTimeENN_eq_add_of_le_iff ENNReal.coe_ne_top hle_w0 fun s ↦ ?_
  rw [← ENNReal.coe_add, hittingTimeENN_le_iff, hittingTimeENN_le_iff]
  rw [naUnifState_def, unifMarkList_firstWait_add ht s, applyUpdates_cons, ← naUnifState_def]

/-- Almost-sure first-ring equation for `hittingTime` when `Finset.univ.sup f < n`. -/
theorem ae_hittingTime_eq_first_add_shift {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    (hsup : Finset.univ.sup f < (n : WithBot ℕ)) :
    ∀ᵐ u ∂(unifClockMeasure ↥Λ), hittingTime Λ n f u =
      (u 0).1 + hittingTime Λ n (naUpdate (subBoxAdj Λ) (u 0).2 f) (shiftUnif 1 u) := by
  filter_upwards [ae_pos_unifClockMeasure ↥Λ, ae_tendsto_unifArrival ↥Λ,
    ae_hittingTimeENN_lt_top Λ n hf] with u hpos ht htop
  have hfst := hittingTimeENN_eq_first_add_shift Λ hsup ht
  have hright_ne : hittingTimeENN Λ n (naUpdate (subBoxAdj Λ) (u 0).2 f) (shiftUnif 1 u) ≠ ⊤ := by
    intro hinf
    rw [hinf, add_top] at hfst
    exact htop.ne hfst
  rw [hittingTime_def, hittingTime_def, hfst,
    ENNReal.toReal_add ENNReal.coe_ne_top hright_ne, ENNReal.coe_toReal,
    unifWaitNN_apply, Real.coe_toNNReal _ (hpos 0).le]

private theorem measureReal_firstMark_eq {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (x : V) :
    (unifClockMeasure V).real {u : UnifSample V | (u 0).2 = x} = (Fintype.card V : ℝ)⁻¹ := by
  let _ := isProbabilityMeasure_unifStepMeasure V (r := (Fintype.card V : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos)
  let _ : IsProbabilityMeasure (expMeasure (Fintype.card V : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr Fintype.card_pos)
  have hmap : (unifClockMeasure V).map (fun u : UnifSample V ↦ u 0) =
      unifStepMeasure V (Fintype.card V : ℝ) := by
    rw [unifClockMeasure_def, Measure.infinitePi_map_eval]
  have hpre : {u : UnifSample V | (u 0).2 = x} =
      (fun u : UnifSample V ↦ u 0) ⁻¹' ((Set.univ : Set ℝ) ×ˢ {x}) := by
    ext u; simp
  have hmeas_univ : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({x} : Set V)) :=
    MeasurableSet.univ.prod (measurableSet_singleton x)
  have h0 : Measurable (fun u : UnifSample V ↦ u 0) := measurable_pi_apply 0
  rw [Measure.real_def, hpre, ← Measure.map_apply h0 hmeas_univ, hmap,
    unifStepMeasure_def, Measure.prod_prod, measure_univ, one_mul,
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- First-ring recursion for `meanHittingTime` when `NonemptySupport f` and
`Finset.univ.sup f < n`. -/
theorem meanHittingTime_eq_firstRing {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    (hsup : Finset.univ.sup f < (n : WithBot ℕ)) :
    meanHittingTime Λ n f = (Fintype.card ↥Λ : ℝ)⁻¹ +
      (Fintype.card ↥Λ : ℝ)⁻¹ * ∑ x : ↥Λ, meanHittingTime Λ n (naUpdate (subBoxAdj Λ) x f) := by
  let μ := unifClockMeasure ↥Λ
  let X (x : ↥Λ) (u : UnifSample ↥Λ) : ℝ := if (u 0).2 = x then 1 else 0
  let Y (x : ↥Λ) (u : UnifSample ↥Λ) : ℝ :=
    hittingTime Λ n (naUpdate (subBoxAdj Λ) x f) (shiftUnif 1 u)
  have hindep := indepFun_prefix_shiftUnif ↥Λ 1
  have hmp := measurePreserving_shiftUnif ↥Λ 1
  have hpos_card : (0 : ℝ) < (Fintype.card ↥Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlaw := hasLaw_unifWait_expMeasure ↥Λ 0
  have hid_int : Integrable (fun x : ℝ ↦ x) (expMeasure (Fintype.card ↥Λ : ℝ)) := by
    simpa [pow_one] using integrable_pow_expMeasure hpos_card 1
  have hwait_int : Integrable (fun u : UnifSample ↥Λ ↦ (u 0).1) μ := hlaw.integrable hid_int
  have hwait_mean : ∫ u : UnifSample ↥Λ, (u 0).1 ∂μ = (Fintype.card ↥Λ : ℝ)⁻¹ := by
    rw [hlaw.integral_eq, integral_id_expMeasure hpos_card]
  have hX_meas : ∀ x : ↥Λ, Measurable (X x) := fun x ↦
    Measurable.ite ((measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton x))
      measurable_const measurable_const
  have hY_int : ∀ x : ↥Λ, Integrable (Y x) μ := fun x ↦
    (hmp.integrable_comp (measurable_hittingTime Λ n _).aestronglyMeasurable).mpr
      (integrable_hittingTime Λ n _)
  have hXY_indep : ∀ x : ↥Λ, IndepFun (X x) (Y x) μ := fun x ↦ by
    have hφ : Measurable (fun v : Fin 1 → ℝ × ↥Λ ↦ if (v 0).2 = x then (1 : ℝ) else 0) :=
      Measurable.ite ((measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton x))
        measurable_const measurable_const
    exact hindep.comp hφ (measurable_hittingTime Λ n _)
  have hXY_int : ∀ x : ↥Λ, Integrable (fun u ↦ X x u * Y x u) μ := fun x ↦
    (hXY_indep x).integrable_mul
      (Integrable.of_bound (hX_meas x).aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ by
        dsimp only [X]; split_ifs <;> norm_num))
      (hY_int x)
  have hXY_eq : ∀ x : ↥Λ, ∫ u, X x u * Y x u ∂μ =
      (Fintype.card ↥Λ : ℝ)⁻¹ * meanHittingTime Λ n (naUpdate (subBoxAdj Λ) x f) := fun x ↦ by
    rw [(hXY_indep x).integral_fun_mul_eq_mul_integral
      (hX_meas x).aestronglyMeasurable (hY_int x).aestronglyMeasurable]
    have hs : MeasurableSet {u : UnifSample ↥Λ | (u 0).2 = x} :=
      (measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton x)
    have hind_eq : X x = {u : UnifSample ↥Λ | (u 0).2 = x}.indicator 1 := by
      ext u; simp [X, Set.indicator]
    have hEx : ∫ u, X x u ∂μ = (Fintype.card ↥Λ : ℝ)⁻¹ := by
      rw [hind_eq, integral_indicator_one hs, measureReal_firstMark_eq x]
    have hEy : ∫ u, Y x u ∂μ = meanHittingTime Λ n (naUpdate (subBoxAdj Λ) x f) := by
      rw [measurePreserving_integral_comp hmp (measurable_hittingTime Λ n _), meanHittingTime_def]
    rw [hEx, hEy]
  have hsum_eq : ∀ u : UnifSample ↥Λ,
      hittingTime Λ n (naUpdate (subBoxAdj Λ) (u 0).2 f) (shiftUnif 1 u) =
        ∑ x : ↥Λ, X x u * Y x u := fun u ↦ by
    classical
    simp [X, Y]
  have hae := ae_hittingTime_eq_first_add_shift Λ hf hsup
  rw [meanHittingTime_def, integral_congr_ae (hae.mono fun u hu ↦ by rw [hu, hsum_eq u]),
    integral_add hwait_int (integrable_finsetSum Finset.univ fun x _ ↦ hXY_int x),
    integral_finsetSum Finset.univ fun x _ ↦ hXY_int x, hwait_mean]
  simp_rw [hXY_eq, ← Finset.mul_sum]

/-- **Simplex sum (`eq:jumps_simplex`, sum part)**: `∑ x, δ_x(f) = 1` when `NonemptySupport f`
and `Finset.univ.sup f < n`. -/
theorem sum_jumpDelta_eq_one {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    (hsup : Finset.univ.sup f < (n : WithBot ℕ)) :
    ∑ x : ↥Λ, jumpDelta Λ n f x = 1 := by
  have hrec := meanHittingTime_eq_firstRing Λ hf hsup
  have hcard : (Fintype.card ↥Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [jumpDelta_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hmul : (Fintype.card ↥Λ : ℝ) * meanHittingTime Λ n f =
      1 + ∑ x : ↥Λ, meanHittingTime Λ n (naUpdate (subBoxAdj Λ) x f) := by
    calc (Fintype.card ↥Λ : ℝ) * meanHittingTime Λ n f
        = (Fintype.card ↥Λ : ℝ) * ((Fintype.card ↥Λ : ℝ)⁻¹ +
            (Fintype.card ↥Λ : ℝ)⁻¹ *
              ∑ x : ↥Λ, meanHittingTime Λ n (naUpdate (subBoxAdj Λ) x f)) := by rw [hrec]
      _ = 1 + ∑ x : ↥Λ, meanHittingTime Λ n (naUpdate (subBoxAdj Λ) x f) := by field_simp
  linarith

/-- **Simplex bounds (`eq:jumps_simplex`, range part)**: `0 ≤ δ_x(f) ∧ δ_x(f) ≤ 1` when
`NonemptySupport f` and `Finset.univ.sup f < n`. -/
theorem jumpDelta_mem_Icc {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    {n : ℕ} {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    (hsup : Finset.univ.sup f < (n : WithBot ℕ)) (x : ↥Λ) :
    0 ≤ jumpDelta Λ n f x ∧ jumpDelta Λ n f x ≤ 1 := by
  refine ⟨jumpDelta_nonneg Λ n hf x, ?_⟩
  rw [← sum_jumpDelta_eq_one Λ hf hsup]
  exact Finset.single_le_sum (fun y _ ↦ jumpDelta_nonneg Λ n hf y) (Finset.mem_univ x)

end FirstRingEquation

/-! ### Clock filtration and remaining-time martingale `M_t` -/

section RemainingTimeMartingale

/-- Projective consistency of past truncation: for `s ≤ t`,
`unifTruncateAtTime s ∘ unifTruncateAtTime t = unifTruncateAtTime s`. -/
theorem unifTruncateAtTime_comp_of_le {V : Type*} [Nonempty V] {s t : ℝ≥0} (hst : s ≤ t) :
    unifTruncateAtTime (V := V) s ∘ unifTruncateAtTime t = unifTruncateAtTime s := by
  funext u k
  dsimp only [Function.comp_apply]
  rw [unifTruncateAtTime_apply, unifTruncateAtTime_apply, unifCount_unifTruncateAtTime_of_le hst]
  by_cases hks : k < unifCount s u
  · have hmono : unifCount s u ≤ unifCount t u := by
      rw [unifCount_def, unifCount_def]
      exact monotone_renewalCountNat unifWaitNN u hst
    have hkt : k < unifCount t u := hks.trans_le hmono
    simp [hks, hkt]
  · simp [hks]

/-- Clock filtration `F_t` generated by the truncated marked Poisson process up to time `t`. -/
noncomputable def clockFiltration (V : Type*) [Nonempty V] [MeasurableSpace V] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (UnifSample V)) where
  seq t := MeasurableSpace.comap (unifTruncateAtTime t) inferInstance
  mono' s t hst := by
    intro A ⟨B, hB, hAB⟩
    refine ⟨unifTruncateAtTime s ⁻¹' B, (measurable_unifTruncateAtTime s) hB, ?_⟩
    rw [← hAB, ← Set.preimage_comp, unifTruncateAtTime_comp_of_le hst]
  le' t := (measurable_unifTruncateAtTime t).comap_le

@[simp]
theorem clockFiltration_apply (V : Type*) [Nonempty V] [MeasurableSpace V] (t : ℝ≥0) :
    clockFiltration V t = MeasurableSpace.comap (unifTruncateAtTime t) inferInstance := by rfl

/-- Stopped hitting time `t ∧ T_n(f)` in `ℝ≥0`. -/
noncomputable def stoppedTimeNN {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) : ℝ≥0 :=
  (min (t : ℝ≥0∞) (hittingTimeENN Λ n f u)).toNNReal

/-- Definitional expansion of `stoppedTimeNN`. -/
theorem stoppedTimeNN_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    stoppedTimeNN Λ n f t u = (min (t : ℝ≥0∞) (hittingTimeENN Λ n f u)).toNNReal := by rfl

/-- Upper bound `stoppedTimeNN Λ n f t u ≤ t`. -/
theorem stoppedTimeNN_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    stoppedTimeNN Λ n f t u ≤ t := by
  rw [stoppedTimeNN_def, ← ENNReal.toNNReal_coe t]
  exact ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_left _ _)

/-- Measurability of `stoppedTimeNN Λ n f t`. -/
theorem measurable_stoppedTimeNN {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) : Measurable (stoppedTimeNN Λ n f t) :=
  ENNReal.measurable_toNNReal.comp (measurable_const.min (measurable_hittingTimeENN Λ n f))

/-- Real-valued stopped hitting time `(t ∧ T_n(f)) : ℝ`. -/
noncomputable def stoppedHittingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) : ℝ :=
  (stoppedTimeNN Λ n f t u : ℝ)

/-- Definitional expansion of `stoppedHittingTime`. -/
theorem stoppedHittingTime_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    stoppedHittingTime Λ n f t u = (stoppedTimeNN Λ n f t u : ℝ) := by rfl

/-- Measurability of `stoppedHittingTime Λ n f t`. -/
theorem measurable_stoppedHittingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) : Measurable (stoppedHittingTime Λ n f t) :=
  (measurable_stoppedTimeNN Λ n f t).coe_nnreal_real

/-- Markovian remaining-time representation `t ∧ T_n + μ_n(η_{t ∧ T_n})` for `𝔼[T_n | F_t]`. -/
noncomputable def condRemainingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) : ℝ :=
  stoppedHittingTime Λ n f t u + meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u)

/-- Definitional expansion of `condRemainingTime`. -/
theorem condRemainingTime_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    condRemainingTime Λ n f t u =
      stoppedHittingTime Λ n f t u +
        meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) := by rfl

/-- Remaining-time martingale `M_t = t ∧ T_n + μ_n(η_{t ∧ T_n}) - μ_n(f)`. -/
noncomputable def remainingTimeMartingale {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) : ℝ :=
  condRemainingTime Λ n f t u - meanHittingTime Λ n f

/-- Definitional expansion of `remainingTimeMartingale`. -/
theorem remainingTimeMartingale_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    remainingTimeMartingale Λ n f t u =
      condRemainingTime Λ n f t u - meanHittingTime Λ n f := by rfl

/-- Pathwise invariance of `stoppedTimeNN` under past truncation `unifTruncateAtTime t`. -/
theorem stoppedTimeNN_unifTruncateAtTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    stoppedTimeNN Λ n f t (unifTruncateAtTime t u) = stoppedTimeNN Λ n f t u := by
  have hiff : ∀ s : ℝ≥0, s ≤ t →
      (hittingTimeENN Λ n f (unifTruncateAtTime t u) ≤ (s : ℝ≥0∞) ↔
        hittingTimeENN Λ n f u ≤ (s : ℝ≥0∞)) := fun s hst ↦ by
    rw [hittingTimeENN_le_iff, hittingTimeENN_le_iff, naUnifState_def, naUnifState_def,
      unifMarkList_unifTruncateAtTime_of_le hst]
  have hle : ∀ u₁ u₂ : UnifSample ↥Λ,
      (∀ s : ℝ≥0, s ≤ t → (hittingTimeENN Λ n f u₁ ≤ (s : ℝ≥0∞) ↔
        hittingTimeENN Λ n f u₂ ≤ (s : ℝ≥0∞))) →
      min (t : ℝ≥0∞) (hittingTimeENN Λ n f u₁) ≤ min (t : ℝ≥0∞) (hittingTimeENN Λ n f u₂) := by
    intro u₁ u₂ h
    by_cases htb : (t : ℝ≥0∞) ≤ hittingTimeENN Λ n f u₂
    · rw [min_eq_left htb]; exact min_le_left _ _
    · push Not at htb
      let s := (hittingTimeENN Λ n f u₂).toNNReal
      have hs_lt_top : hittingTimeENN Λ n f u₂ < ⊤ := htb.trans ENNReal.coe_lt_top
      have hs_eq : (s : ℝ≥0∞) = hittingTimeENN Λ n f u₂ := ENNReal.coe_toNNReal hs_lt_top.ne
      have hst : s ≤ t := by rw [← ENNReal.coe_le_coe, hs_eq]; exact htb.le
      have ha_le : hittingTimeENN Λ n f u₁ ≤ hittingTimeENN Λ n f u₂ := by
        rw [← hs_eq]; exact (h s hst).mpr hs_eq.ge
      exact (min_le_right _ _).trans (ha_le.trans_eq (min_eq_right htb.le).symm)
  have hmin : min (t : ℝ≥0∞) (hittingTimeENN Λ n f (unifTruncateAtTime t u)) =
      min (t : ℝ≥0∞) (hittingTimeENN Λ n f u) :=
    le_antisymm (hle _ _ hiff) (hle _ _ fun s hst ↦ (hiff s hst).symm)
  rw [stoppedTimeNN_def, stoppedTimeNN_def, hmin]

/-- Pathwise invariance of the stopped state `naUnifState Λ f (stoppedTimeNN Λ n f t u) u` under
`unifTruncateAtTime t`. -/
theorem naUnifState_stoppedTimeNN_unifTruncateAtTime {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (n : ℕ) (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    naUnifState Λ f (stoppedTimeNN Λ n f t (unifTruncateAtTime t u)) (unifTruncateAtTime t u) =
      naUnifState Λ f (stoppedTimeNN Λ n f t u) u := by
  rw [stoppedTimeNN_unifTruncateAtTime, naUnifState_def, naUnifState_def,
    unifMarkList_unifTruncateAtTime_of_le (stoppedTimeNN_le Λ n f t u)]

/-- Pathwise invariance of `condRemainingTime` under `unifTruncateAtTime t`. -/
theorem condRemainingTime_unifTruncateAtTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    condRemainingTime Λ n f t (unifTruncateAtTime t u) = condRemainingTime Λ n f t u := by
  rw [condRemainingTime_def, condRemainingTime_def, stoppedHittingTime_def,
    stoppedHittingTime_def, naUnifState_stoppedTimeNN_unifTruncateAtTime,
    stoppedTimeNN_unifTruncateAtTime]

private theorem measurableSet_stoppedCapState {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) (c : CapState ↥Λ n) :
    MeasurableSet {u : UnifSample ↥Λ |
      toCapState n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) = c} := by
  have hm_pair : Measurable fun u : UnifSample ↥Λ ↦ (stoppedTimeNN Λ n f t u, u) :=
    (measurable_stoppedTimeNN Λ n f t).prodMk measurable_id
  have hm_set : MeasurableSet {p : ℝ≥0 × UnifSample ↥Λ | unifMarkList p.1 p.2 ∈
      {xs : List ↥Λ | toCapState n (applyUpdates (subBoxAdj Λ) xs f) = c}} :=
    measurableSet_prod_unifMarkList _
  have heq : {u : UnifSample ↥Λ |
        toCapState n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) = c} =
      (fun u : UnifSample ↥Λ ↦ (stoppedTimeNN Λ n f t u, u)) ⁻¹'
        {p : ℝ≥0 × UnifSample ↥Λ | unifMarkList p.1 p.2 ∈
          {xs : List ↥Λ | toCapState n (applyUpdates (subBoxAdj Λ) xs f) = c}} := by
    ext u; simp [naUnifState_def]
  rw [heq]
  exact hm_pair hm_set

private theorem measurable_condRemainingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) : Measurable (condRemainingTime Λ n f t) := by
  classical
  have hsum : (fun u : UnifSample ↥Λ ↦
      meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u)) =
      fun u ↦ ∑ c : CapState ↥Λ n,
        if c = toCapState n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) then
          meanHittingTime Λ n (capVal c)
        else 0 := by
    funext u
    rw [Finset.sum_ite_eq' Finset.univ
      (toCapState n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u))
      fun c ↦ meanHittingTime Λ n (capVal c)]
    simp only [Finset.mem_univ, ↓reduceIte, capVal, toCapState_coe, meanHittingTime_capProfile]
  have hmean_meas : Measurable fun u : UnifSample ↥Λ ↦
      meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) := by
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun c _ ↦
      Measurable.ite
        (by simpa only [eq_comm] using measurableSet_stoppedCapState Λ n f t c)
        measurable_const measurable_const
  exact (measurable_stoppedHittingTime Λ n f t).add hmean_meas

/-- `condRemainingTime Λ n f t` is strongly measurable with respect to `clockFiltration ↥Λ t`. -/
theorem stronglyMeasurable_condRemainingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) :
    StronglyMeasurable[clockFiltration ↥Λ t] (condRemainingTime Λ n f t) := by
  have hm : Measurable[clockFiltration ↥Λ t] (condRemainingTime Λ n f t) := by
    intro s hs
    have hpre : condRemainingTime Λ n f t ⁻¹' s =
        unifTruncateAtTime t ⁻¹' (condRemainingTime Λ n f t ⁻¹' s) := by
      ext u; simp [condRemainingTime_unifTruncateAtTime]
    rw [hpre, clockFiltration_apply]
    exact ⟨condRemainingTime Λ n f t ⁻¹' s, measurable_condRemainingTime Λ n f t hs, rfl⟩
  exact hm.stronglyMeasurable

/-- `remainingTimeMartingale Λ n f` is strongly adapted to `clockFiltration ↥Λ`. -/
theorem stronglyAdapted_remainingTimeMartingale {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) (f : ↥Λ → WithBot ℕ) :
    StronglyAdapted (clockFiltration ↥Λ) (remainingTimeMartingale Λ n f) := fun t ↦
  (stronglyMeasurable_condRemainingTime Λ n f t).sub stronglyMeasurable_const

private theorem ae_hittingTime_eq_stopped_add_shift {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (t : ℝ≥0) :
    ∀ᵐ u ∂(unifClockMeasure ↥Λ), hittingTime Λ n f u = stoppedHittingTime Λ n f t u +
      hittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) (unifShiftAtTime t u) := by
  filter_upwards [ae_tendsto_unifArrival ↥Λ, ae_hittingTimeENN_lt_top Λ n hf] with u ht htop
  by_cases hle : hittingTimeENN Λ n f u ≤ (t : ℝ≥0∞)
  · have hmin : min (t : ℝ≥0∞) (hittingTimeENN Λ n f u) = hittingTimeENN Λ n f u :=
      min_eq_right hle
    have hnn_eq : (stoppedTimeNN Λ n f t u : ℝ≥0∞) = hittingTimeENN Λ n f u := by
      rw [stoppedTimeNN_def, hmin, ENNReal.coe_toNNReal htop.ne]
    have hhit_stopped : hittingTime Λ n f u = stoppedHittingTime Λ n f t u := by
      rw [hittingTime_def, stoppedHittingTime_def, ← ENNReal.coe_toReal, hnn_eq]
    have hsup : (n : WithBot ℕ) ≤
        Finset.univ.sup (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) :=
      (hittingTimeENN_le_iff Λ n f u (stoppedTimeNN Λ n f t u)).mp hnn_eq.ge
    rw [hhit_stopped, hittingTime_def, hittingTimeENN_eq_zero_of_le_sup Λ hsup,
      ENNReal.toReal_zero, add_zero]
  · push Not at hle
    have hmin : min (t : ℝ≥0∞) (hittingTimeENN Λ n f u) = (t : ℝ≥0∞) := min_eq_left hle.le
    have hnn_eq : stoppedTimeNN Λ n f t u = t := by
      rw [stoppedTimeNN_def, hmin, ENNReal.toNNReal_coe]
    have hhit_stopped : stoppedHittingTime Λ n f t u = (t : ℝ) := by
      rw [stoppedHittingTime_def, hnn_eq]
    have hadd_enn : hittingTimeENN Λ n f u = (t : ℝ≥0∞) +
        hittingTimeENN Λ n (naUnifState Λ f t u) (unifShiftAtTime t u) := by
      refine hittingTimeENN_eq_add_of_le_iff ENNReal.coe_ne_top hle.le fun s ↦ ?_
      rw [← ENNReal.coe_add, hittingTimeENN_le_iff, hittingTimeENN_le_iff,
        naUnifState_def, unifMarkList_add_eq ht, applyUpdates_append, ← naUnifState_def,
        ← naUnifState_def]
    have hright_ne : hittingTimeENN Λ n (naUnifState Λ f t u) (unifShiftAtTime t u) ≠ ⊤ := by
      intro hinf
      rw [hinf, add_top] at hadd_enn
      exact htop.ne hadd_enn
    rw [hhit_stopped, hnn_eq, hittingTime_def, hittingTime_def, hadd_enn,
      ENNReal.toReal_add ENNReal.coe_ne_top hright_ne, ENNReal.coe_toReal]

private theorem integrable_condRemainingTime {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (t : ℝ≥0) :
    Integrable (condRemainingTime Λ n f t) (unifClockMeasure ↥Λ) := by
  have hsm := (stronglyMeasurable_condRemainingTime Λ n f t).mono ((clockFiltration ↥Λ).le t)
  refine Integrable.of_bound hsm.aestronglyMeasurable ((t : ℝ) + (n : ℝ)) ?_
  filter_upwards with u
  have hstop_nonneg : 0 ≤ stoppedHittingTime Λ n f t u := NNReal.coe_nonneg _
  have hstop_le : stoppedHittingTime Λ n f t u ≤ (t : ℝ) := by
    exact_mod_cast stoppedTimeNN_le Λ n f t u
  have hsup : NonemptySupport (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) := by
    rw [naUnifState_def]
    exact nonemptySupport_applyUpdates (subBoxAdj Λ) _ hf
  have hmean_nonneg : 0 ≤ meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) :=
    meanHittingTime_nonneg Λ n _
  have hmean_le :
      meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) ≤ (n : ℝ) :=
    meanHittingTime_le Λ n hsup
  rw [condRemainingTime_def, Real.norm_of_nonneg (add_nonneg hstop_nonneg hmean_nonneg)]
  exact add_le_add hstop_le hmean_le

/-- Exact Markovian formula for `𝔼[T_n(f) | F_t]`:
`condRemainingTime Λ n f t =ᵐ[unifClockMeasure ↥Λ]
  (unifClockMeasure ↥Λ)[hittingTime Λ n f | clockFiltration ↥Λ t]`. -/
theorem condRemainingTime_ae_eq_condExp {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (t : ℝ≥0) :
    condRemainingTime Λ n f t =ᵐ[unifClockMeasure ↥Λ]
      (unifClockMeasure ↥Λ)[hittingTime Λ n f | clockFiltration ↥Λ t] := by
  classical
  let μ := unifClockMeasure ↥Λ
  let ℱ := clockFiltration ↥Λ
  have hint_T : Integrable (hittingTime Λ n f) μ := integrable_hittingTime Λ n f
  have hint_C : Integrable (condRemainingTime Λ n f t) μ :=
    integrable_condRemainingTime Λ n hf t
  have hsm_C : AEStronglyMeasurable[ℱ t] (condRemainingTime Λ n f t) μ :=
    (stronglyMeasurable_condRemainingTime Λ n f t).aestronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hint_T
    (fun s _ _ ↦ hint_C.integrableOn) (fun A hA _ ↦ ?_) hsm_C
  let C : UnifSample ↥Λ → CapState ↥Λ n :=
    fun u ↦ toCapState n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u)
  have hC_meas : ∀ c : CapState ↥Λ n, MeasurableSet[ℱ t] {u | C u = c} := fun c ↦ by
    have hpre : {u : UnifSample ↥Λ | C u = c} =
        unifTruncateAtTime t ⁻¹' {u : UnifSample ↥Λ | C u = c} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, C,
        naUnifState_stoppedTimeNN_unifTruncateAtTime]
    rw [hpre, clockFiltration_apply]
    exact ⟨{u : UnifSample ↥Λ | C u = c}, measurableSet_stoppedCapState Λ n f t c, rfl⟩
  have hind : Indep (ℱ t)
      (MeasurableSpace.comap (unifShiftAtTime (V := ↥Λ) t) inferInstance) μ :=
    (IndepFun_iff_Indep _ _ _).mp (indepFun_unifTruncate_shift ↥Λ t)
  have hmp_shift := measurePreserving_unifShiftAtTime ↥Λ t
  have hshift_int : ∀ c : CapState ↥Λ n,
      Integrable (fun u ↦ hittingTime Λ n (capVal c) (unifShiftAtTime t u)) μ := fun c ↦
    (hmp_shift.integrable_comp
      (measurable_hittingTime Λ n (capVal c)).aestronglyMeasurable).mpr
      (integrable_hittingTime Λ n (capVal c))
  have hsum_shift : ∀ u : UnifSample ↥Λ,
      hittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) (unifShiftAtTime t u) =
        ∑ c : CapState ↥Λ n, {u' : UnifSample ↥Λ | C u' = c}.indicator
          (fun u' ↦ hittingTime Λ n (capVal c) (unifShiftAtTime t u')) u := fun u ↦ by
    rw [Finset.sum_eq_single (C u)]
    · simp [C, capVal, hittingTime_capProfile]
    · intro c _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum_mean : ∀ u : UnifSample ↥Λ,
      meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) =
        ∑ c : CapState ↥Λ n, {u' : UnifSample ↥Λ | C u' = c}.indicator
          (fun _ ↦ meanHittingTime Λ n (capVal c)) u := fun u ↦ by
    rw [Finset.sum_eq_single (C u)]
    · simp [C, capVal, meanHittingTime_capProfile]
    · intro c _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hpiece : ∀ c : CapState ↥Λ n,
      ∫ u in A, {u' : UnifSample ↥Λ | C u' = c}.indicator
          (fun u' ↦ hittingTime Λ n (capVal c) (unifShiftAtTime t u')) u ∂μ =
        ∫ u in A, {u' : UnifSample ↥Λ | C u' = c}.indicator
          (fun _ ↦ meanHittingTime Λ n (capVal c)) u ∂μ := fun c ↦ by
    have hAc : MeasurableSet[ℱ t] (A ∩ {u | C u = c}) := hA.inter (hC_meas c)
    have hC_amb : MeasurableSet {u : UnifSample ↥Λ | C u = c} := ℱ.le t _ (hC_meas c)
    rw [setIntegral_indicator hC_amb, setIntegral_indicator hC_amb]
    rw [hind.setIntegral_eq_mul (ℱ.le t) (measurable_unifShiftAtTime t).aemeasurable hAc
      (measurable_hittingTime Λ n (capVal c)).stronglyMeasurable.aestronglyMeasurable]
    rw [measurePreserving_integral_comp hmp_shift (measurable_hittingTime Λ n (capVal c)),
      ← meanHittingTime_def, setIntegral_const, smul_eq_mul]
  have hint_stop : IntegrableOn (stoppedHittingTime Λ n f t) A μ :=
    (integrable_of_le_of_le (measurable_stoppedHittingTime Λ n f t).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
      (Eventually.of_forall fun u ↦ by exact_mod_cast stoppedTimeNN_le Λ n f t u)
      (integrable_const (0 : ℝ)) (integrable_const (t : ℝ))).integrableOn
  have hint_ind_shift : ∀ c : CapState ↥Λ n,
      IntegrableOn ({u' : UnifSample ↥Λ | C u' = c}.indicator
        fun u' ↦ hittingTime Λ n (capVal c) (unifShiftAtTime t u')) A μ := fun c ↦
    ((hshift_int c).indicator (ℱ.le t _ (hC_meas c))).integrableOn
  have hint_ind_mean : ∀ c : CapState ↥Λ n,
      IntegrableOn ({u' : UnifSample ↥Λ | C u' = c}.indicator
        fun _ ↦ meanHittingTime Λ n (capVal c)) A μ := fun c ↦
    ((integrable_const _).indicator (ℱ.le t _ (hC_meas c))).integrableOn
  have hint_sum_shift : IntegrableOn
      (fun u ↦
        hittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) (unifShiftAtTime t u))
      A μ := by
    simp_rw [hsum_shift]
    exact integrable_finsetSum Finset.univ fun c _ ↦ hint_ind_shift c
  have hint_sum_mean : IntegrableOn
      (fun u ↦ meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u)) A μ := by
    simp_rw [hsum_mean]
    exact integrable_finsetSum Finset.univ fun c _ ↦ hint_ind_mean c
  calc ∫ u in A, condRemainingTime Λ n f t u ∂μ
      = ∫ u in A, stoppedHittingTime Λ n f t u ∂μ +
          ∫ u in A, meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) ∂μ := by
        simpa [condRemainingTime_def] using integral_add hint_stop hint_sum_mean
    _ = ∫ u in A, stoppedHittingTime Λ n f t u ∂μ +
          ∑ c : CapState ↥Λ n, ∫ u in A, {u' : UnifSample ↥Λ | C u' = c}.indicator
            (fun _ ↦ meanHittingTime Λ n (capVal c)) u ∂μ := by
        congr 1; simp_rw [hsum_mean]
        exact integral_finsetSum Finset.univ fun c _ ↦ hint_ind_mean c
    _ = ∫ u in A, stoppedHittingTime Λ n f t u ∂μ +
          ∑ c : CapState ↥Λ n, ∫ u in A, {u' : UnifSample ↥Λ | C u' = c}.indicator
            (fun u' ↦ hittingTime Λ n (capVal c) (unifShiftAtTime t u')) u ∂μ := by
        congr 1; exact Finset.sum_congr rfl fun c _ ↦ (hpiece c).symm
    _ = ∫ u in A, stoppedHittingTime Λ n f t u ∂μ +
          ∫ u in A, hittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u)
            (unifShiftAtTime t u) ∂μ := by
        congr 1; simp_rw [hsum_shift]
        exact (integral_finsetSum Finset.univ fun c _ ↦ hint_ind_shift c).symm
    _ = ∫ u in A, stoppedHittingTime Λ n f t u +
          hittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u)
            (unifShiftAtTime t u) ∂μ := (integral_add hint_stop hint_sum_shift).symm
    _ = ∫ u in A, hittingTime Λ n f u ∂μ := by
        refine setIntegral_congr_ae (ℱ.le t _ hA) ?_
        filter_upwards [ae_hittingTime_eq_stopped_add_shift Λ n hf t] with u hu _
        exact hu.symm

/-- **Remaining-time martingale (`M_t`)**: when `NonemptySupport f`,
`remainingTimeMartingale Λ n f` is a martingale with respect to `clockFiltration ↥Λ` under
`unifClockMeasure ↥Λ`. -/
theorem martingale_remainingTimeMartingale {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) :
    Martingale (remainingTimeMartingale Λ n f) (clockFiltration ↥Λ) (unifClockMeasure ↥Λ) := by
  let μ := unifClockMeasure ↥Λ
  let ℱ := clockFiltration ↥Λ
  have hm := (martingale_condExp (hittingTime Λ n f) ℱ μ).sub
    (martingale_const ℱ μ (meanHittingTime Λ n f))
  refine hm.congr (stronglyAdapted_remainingTimeMartingale Λ n f) fun t ↦ ?_
  filter_upwards [condRemainingTime_ae_eq_condExp Λ n hf t] with u hu
  change μ[hittingTime Λ n f | ℱ t] u - meanHittingTime Λ n f =
    remainingTimeMartingale Λ n f t u
  rw [remainingTimeMartingale_def, hu]

end RemainingTimeMartingale

end Papers.arxiv_2609_24056
