module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_17031.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Renewal-Type Potentials and the Renewal Equation on One-Sided $S$-Gap Shifts

Formalization of Section 3 (`\label{sec:renewal-potentials}`) of Farhod Haydarov, Shirali Kadyrov,
Mirmukhsin Makhmudov, and Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity for renewal-type
potentials on $S$-gap shifts* (`arXiv:2606.17031`):

## Main declarations
- `inducedPotential`, `IsRenewalType`: induced potential $\Phi_\phi$ and renewal-type predicate
  (`\label{def:renewal-type}`).
- `isRenewalType_zero`, `isRenewalType_of_block_sum`, `expGapPotential`,
  `isSGapHolder_expGapPotential`, `sGapHolderSeminorm_expGapPotential_le`,
  `isRenewalType_expGapPotential`, `indicator010`, `not_isRenewalType_indicator010`: examples and
  nonexample (`\label{ex:renewal-type-examples}` (i)–(iv)).
- `psi_tail_bound`, `bernoulli_exp_tail`: linear tail estimate for $\psi(n)$ and exponential
  moment summability of the Bernoulli weights (`\label{lem:psi-tail}`, `\eqref{eq:psi-tail}`,
  `\eqref{eq:p-exp-tail}`).
- `existsUnique_renewal_solution`, `renewal_pressure_gt_zeroSeq`: existence, uniqueness, and
  pressure separation for the renewal equation (`\label{lem:renewal-solution}`,
  `\eqref{eq:renewal-equation}`).
- `renewalWeight`, `renewalPMF`, `renewalBernoulliMeasure`, `meanReturnTime`,
  `equilibriumLiftMeasure`: equilibrium Bernoulli weights, product measure $\nu_\phi$, finite mean
  return time $\bar{\tau}_\phi$, and lifted measure $\mu_\phi = L(\nu_\phi)$ (`\eqref{eq:p-def}`,
  `\eqref{eq:mu-phi-lift}`).

## Source correspondence
Corresponds to `main.tex`, Section `\label{sec:renewal-potentials}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_17031

/-! ### Induced potential and renewal-type predicate (`\label{def:renewal-type}`) -/

/-- The induced potential $\Phi_\phi(y) = \sum_{j=0}^{\tau(y)-1} \phi(\sigma^j \pi(y))$ on $Y_S$
(`\label{def:renewal-type}`). -/
@[expose] def inducedPotential {S : Set ℕ} (ϕ : SGapSpace S → ℝ) (y : RenewalSpace S) : ℝ :=
  returnSum ϕ y

lemma inducedPotential_def {S : Set ℕ} (ϕ : SGapSpace S → ℝ) (y : RenewalSpace S) :
    inducedPotential ϕ y = returnSum ϕ y := rfl

lemma inducedPotential_eq_sum {S : Set ℕ} (ϕ : SGapSpace S → ℝ) (y : RenewalSpace S) :
    inducedPotential ϕ y =
      ∑ j ∈ Finset.range ((y 0 : ℕ) + 1), ϕ ((sGapShift S)^[j] (renewalEncode S y)) := rfl

/-- A potential $\phi : X_S \to \mathbb{R}$ is renewal-type if its induced potential $\Phi_\phi(y)$
depends only on the initial gap $y_0 \in S$ (`\label{def:renewal-type}`). -/
@[expose] def IsRenewalType {S : Set ℕ} (ϕ : SGapSpace S → ℝ) : Prop :=
  ∃ ψ : ↥S → ℝ, ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)

lemma isRenewalType_def {S : Set ℕ} (ϕ : SGapSpace S → ℝ) :
    IsRenewalType ϕ =
      (∃ ψ : ↥S → ℝ, ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) := rfl

lemma isRenewalType_iff {S : Set ℕ} {ϕ : SGapSpace S → ℝ} :
    IsRenewalType ϕ ↔ ∃ ψ : ↥S → ℝ, ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0) :=
  Iff.rfl

/-! ### Examples and nonexamples (`\label{ex:renewal-type-examples}`) -/

/-- The zero potential induces the zero potential on $Y_S$. -/
@[simp]
lemma inducedPotential_zero (S : Set ℕ) (y : RenewalSpace S) :
    inducedPotential (0 : SGapSpace S → ℝ) y = 0 := by
  simp [inducedPotential_eq_sum]

/-- The zero potential $\phi \equiv 0$ is renewal-type with $\psi \equiv 0$
(`\label{ex:renewal-type-examples}` (i)). -/
theorem isRenewalType_zero (S : Set ℕ) : IsRenewalType (0 : SGapSpace S → ℝ) :=
  ⟨0, fun y => inducedPotential_zero S y⟩

/-- If the Birkhoff sum of $\phi$ along every return block $[10^n 1]$ ($n \in S$) depends only on
$n$, then $\phi$ is renewal-type (`\label{ex:renewal-type-examples}` (ii)). -/
theorem isRenewalType_of_block_sum {S : Set ℕ} {ϕ : SGapSpace S → ℝ}
    (h : ∀ n : ↥S, ∃ c : ℝ, ∀ x : SGapSpace S,
      (x : ℕ → Bool) 0 = true →
      (∀ j, 0 < j → j < (n : ℕ) + 1 → (x : ℕ → Bool) j = false) →
      (x : ℕ → Bool) ((n : ℕ) + 1) = true →
      ∑ j ∈ Finset.range ((n : ℕ) + 1), ϕ ((sGapShift S)^[j] x) = c) :
    IsRenewalType ϕ := by
  classical
  refine ⟨fun n => (h n).choose, fun y => ?_⟩
  rw [inducedPotential_eq_sum]
  exact (h (y 0)).choose_spec (renewalEncode S y) (renewalEncodeSeq_zero S y)
    (fun j hj0 hj1 => renewalEncodeSeq_of_lt_first_return hj0 hj1)
    (renewalEncodeSeq_first_return S y)

/-- The first-return cylinder $[10^n 1] = \{x \in X_S : x_0 = 1,\, x_1 = \cdots = x_n = 0,\,
x_{n+1} = 1\}$. -/
@[expose] def returnBlockCylinder (S : Set ℕ) (n : ℕ) : Set (SGapSpace S) :=
  {x | (x : ℕ → Bool) 0 = true ∧
    (∀ j, 0 < j → j < n + 1 → (x : ℕ → Bool) j = false) ∧
    (x : ℕ → Bool) (n + 1) = true}

lemma mem_returnBlockCylinder_iff {S : Set ℕ} {n : ℕ} {x : SGapSpace S} :
    x ∈ returnBlockCylinder S n ↔
      (x : ℕ → Bool) 0 = true ∧
      (∀ j, 0 < j → j < n + 1 → (x : ℕ → Bool) j = false) ∧
      (x : ℕ → Bool) (n + 1) = true := Iff.rfl

private lemma eq_of_mem_returnBlockCylinder {S : Set ℕ} {n k : ℕ} {x : SGapSpace S}
    (hn : x ∈ returnBlockCylinder S n) (hk : x ∈ returnBlockCylinder S k) : n = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hk.2.1 (n + 1) (Nat.succ_pos n) (Nat.succ_lt_succ hlt); rw [hn.2.2] at h; cases h
  · have h := hn.2.1 (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hgt); rw [hk.2.2] at h; cases h

/-- The exponential-gap potential $\phi_\rho(x) = \rho^n$ if $x \in [10^n 1]$ for some $n \in S$,
and $0$ otherwise (`\label{ex:renewal-type-examples}` (iii)). -/
@[expose] def expGapPotential (S : Set ℕ) (ρ : ℝ) (x : SGapSpace S) : ℝ :=
  @dite _ (∃ n : ↥S, x ∈ returnBlockCylinder S (n : ℕ)) (Classical.propDecidable _)
    (fun h => ρ ^ (h.choose : ℕ)) (fun _ => 0)

lemma expGapPotential_of_mem {S : Set ℕ} {ρ : ℝ} {n : ↥S} {x : SGapSpace S}
    (hx : x ∈ returnBlockCylinder S (n : ℕ)) :
    expGapPotential S ρ x = ρ ^ (n : ℕ) := by
  have hex : ∃ k : ↥S, x ∈ returnBlockCylinder S (k : ℕ) := ⟨n, hx⟩
  dsimp [expGapPotential]
  rw [dite_eq_left hex, eq_of_mem_returnBlockCylinder hex.choose_spec hx]

lemma expGapPotential_of_not_mem {S : Set ℕ} {ρ : ℝ} {x : SGapSpace S}
    (hx : ∀ n : ↥S, x ∉ returnBlockCylinder S (n : ℕ)) :
    expGapPotential S ρ x = 0 := by
  dsimp [expGapPotential]
  exact dite_eq_right fun ⟨n, hn⟩ => hx n hn

lemma expGapPotential_of_apply_zero_eq_false {S : Set ℕ} {ρ : ℝ} {x : SGapSpace S}
    (hx : (x : ℕ → Bool) 0 = false) :
    expGapPotential S ρ x = 0 :=
  expGapPotential_of_not_mem fun _ hn => by have h0 := hn.1; rw [hx] at h0; cases h0

/-- The induced potential of $\phi_\rho$ is $\Phi_{\phi_\rho}(y) = \rho^{y_0}$. -/
lemma inducedPotential_expGapPotential (S : Set ℕ) (ρ : ℝ) (y : RenewalSpace S) :
    inducedPotential (expGapPotential S ρ) y = ρ ^ (y 0 : ℕ) := by
  rw [inducedPotential_eq_sum, Finset.sum_eq_single 0]
  · simp only [Function.iterate_zero, id_eq]
    exact expGapPotential_of_mem ⟨renewalEncodeSeq_zero S y,
      fun _ hj0 hj1 => renewalEncodeSeq_of_lt_first_return hj0 hj1,
      renewalEncodeSeq_first_return S y⟩
  · intro j hj hne
    rw [Finset.mem_range] at hj
    refine expGapPotential_of_apply_zero_eq_false ?_
    simp only [sGapShift_iterate_apply, zero_add, coe_renewalEncode]
    exact renewalEncodeSeq_of_lt_first_return (Nat.pos_of_ne_zero hne) hj
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- The exponential-gap potential $\phi_\rho$ is renewal-type with $\psi(n) = \rho^n$
(`\label{ex:renewal-type-examples}` (iii)). -/
theorem isRenewalType_expGapPotential (S : Set ℕ) (ρ : ℝ) :
    IsRenewalType (expGapPotential S ρ) :=
  ⟨fun n => ρ ^ (n : ℕ), inducedPotential_expGapPotential S ρ⟩

private lemma expGapPotential_nonneg {S : Set ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (x : SGapSpace S) :
    0 ≤ expGapPotential S ρ x := by
  by_cases h : ∃ n : ↥S, x ∈ returnBlockCylinder S (n : ℕ)
  · rcases h with ⟨n, hn⟩; rw [expGapPotential_of_mem hn]; exact pow_nonneg hρ0 _
  · push Not at h; rw [expGapPotential_of_not_mem h]

private lemma expGapPotential_le_one {S : Set ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : SGapSpace S) : expGapPotential S ρ x ≤ 1 := by
  by_cases h : ∃ n : ↥S, x ∈ returnBlockCylinder S (n : ℕ)
  · rcases h with ⟨n, hn⟩; rw [expGapPotential_of_mem hn]; exact pow_le_one₀ hρ0 hρ1
  · push Not at h; rw [expGapPotential_of_not_mem h]; exact zero_le_one

private lemma abs_sub_expGapPotential_le {S : Set ℕ} {θ ρ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hρ0 : 0 < ρ) (hρθ : ρ < θ) (x z : SGapSpace S) :
    |expGapPotential S ρ x - expGapPotential S ρ z| ≤
      (2 / ρ) * thetaDist θ (x : ℕ → Bool) (z : ℕ → Bool) := by
  have hρ1 : ρ ≤ 1 := le_of_lt (hρθ.trans hθ.2)
  by_cases hval : expGapPotential S ρ x = expGapPotential S ρ z
  · rw [hval, sub_self, abs_zero]
    exact mul_nonneg (div_nonneg zero_le_two hρ0.le) (thetaDist_nonneg hθ.1.le _ _)
  have hne : (x : ℕ → Bool) ≠ (z : ℕ → Bool) := fun h => hval (by rw [Subtype.ext h])
  rw [thetaDist_eq_of_ne θ hne]
  set m := PiNat.firstDiff (x : ℕ → Bool) (z : ℕ → Bool)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0, pow_zero, mul_one]
    have hdiff : |expGapPotential S ρ x - expGapPotential S ρ z| ≤ 1 :=
      abs_le.mpr
        ⟨by linarith [expGapPotential_nonneg hρ0.le x, expGapPotential_le_one hρ0.le hρ1 z],
         by linarith [expGapPotential_le_one hρ0.le hρ1 x, expGapPotential_nonneg hρ0.le z]⟩
    exact hdiff.trans ((le_div_iff₀ hρ0).mpr (by linarith))
  · have hbound : ∀ u v : SGapSpace S,
        (∀ i < m, (u : ℕ → Bool) i = (v : ℕ → Bool) i) →
        expGapPotential S ρ u ≠ expGapPotential S ρ v →
        expGapPotential S ρ u ≤ ρ ^ (m - 1) := by
      intro u v hagree huv
      by_cases hu : ∃ n : ↥S, u ∈ returnBlockCylinder S (n : ℕ)
      · rcases hu with ⟨n, hn⟩
        rw [expGapPotential_of_mem hn]
        have hge : m - 1 ≤ (n : ℕ) := by
          by_contra hlt; push Not at hlt
          have hlt' : (n : ℕ) + 1 < m := by omega
          have hv : v ∈ returnBlockCylinder S (n : ℕ) :=
            ⟨by rw [← hagree 0 hm_pos, hn.1],
             fun j hj0 hj1 => by rw [← hagree j (lt_trans hj1 hlt'), hn.2.1 j hj0 hj1],
             by rw [← hagree ((n : ℕ) + 1) hlt', hn.2.2]⟩
          exact huv (by rw [expGapPotential_of_mem hn, expGapPotential_of_mem hv])
        exact pow_le_pow_of_le_one hρ0.le hρ1 hge
      · push Not at hu; rw [expGapPotential_of_not_mem hu]; exact pow_nonneg hρ0.le _
    have hx_le := hbound x z (fun _ hi => PiNat.apply_eq_of_lt_firstDiff hi) hval
    have hz_le := hbound z x (fun _ hi => (PiNat.apply_eq_of_lt_firstDiff hi).symm) (Ne.symm hval)
    have hdiff : |expGapPotential S ρ x - expGapPotential S ρ z| ≤ 2 * ρ ^ (m - 1) :=
      abs_le.mpr ⟨by linarith [expGapPotential_nonneg hρ0.le x],
        by linarith [expGapPotential_nonneg hρ0.le z]⟩
    have hpow : ρ ^ (m - 1) = ρ ^ m / ρ := by
      conv_rhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm_pos).symm, pow_succ]
      rw [mul_div_cancel_right₀ _ hρ0.ne']
    calc
      |expGapPotential S ρ x - expGapPotential S ρ z| ≤ 2 * ρ ^ (m - 1) := hdiff
      _ = (2 / ρ) * ρ ^ m := by rw [hpow]; ring
      _ ≤ (2 / ρ) * θ ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρθ.le m)
            (div_nonneg zero_le_two hρ0.le)

/-- For $0 < \rho < \theta < 1$, the exponential-gap potential $\phi_\rho$ belongs to
$C^\theta(X_S)$ (`\label{ex:renewal-type-examples}` (iii)). -/
theorem isSGapHolder_expGapPotential {S : Set ℕ} {θ ρ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hρ0 : 0 < ρ) (hρθ : ρ < θ) :
    IsSGapHolder S θ hθ (expGapPotential S ρ) := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  have hρ1 : ρ ≤ 1 := le_of_lt (hρθ.trans hθ.2)
  refine ⟨zero_lt_one, le_rfl, ⟨1, ?_⟩, ⟨2 / ρ, ?_⟩⟩
  · rintro _ ⟨x, _, rfl⟩
    dsimp only
    rw [abs_of_nonneg (expGapPotential_nonneg hρ0.le x)]
    exact expGapPotential_le_one hρ0.le hρ1 x
  · rintro _ ⟨x, _, z, _, hdist, rfl⟩
    rw [Real.rpow_one, div_le_iff₀ (lt_of_le_of_ne dist_nonneg hdist.symm)]
    exact abs_sub_expGapPotential_le hθ hρ0 hρθ x z

/-- The $\theta$-Hölder seminorm of $\phi_\rho$ satisfies $|\phi_\rho|_\theta \le 2 / \rho$
(`\label{ex:renewal-type-examples}` (iii)). -/
theorem sGapHolderSeminorm_expGapPotential_le {S : Set ℕ} {θ ρ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hρ0 : 0 < ρ) (hρθ : ρ < θ) :
    sGapHolderSeminorm S θ hθ (expGapPotential S ρ) ≤ 2 / ρ := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  refine Real.sSup_le ?_ (div_nonneg zero_le_two hρ0.le)
  rintro _ ⟨x, _, z, _, hdist, rfl⟩
  rw [Real.rpow_one, div_le_iff₀ (lt_of_le_of_ne dist_nonneg hdist.symm)]
  exact abs_sub_expGapPotential_le hθ hρ0 hρθ x z

/-- The indicator function $\mathbf{1}_{[010]}$ on $X_S$
(`\label{ex:renewal-type-examples}` (iv)). -/
@[expose] def indicator010 (S : Set ℕ) (x : SGapSpace S) : ℝ :=
  if (x : ℕ → Bool) 0 = false ∧ (x : ℕ → Bool) 1 = true ∧ (x : ℕ → Bool) 2 = false then 1 else 0

/-- The induced potential of $\mathbf{1}_{[010]}$ equals $\mathbf{1}_{\{y_0 \ge 1,\, y_1 \ge 1\}}$.
-/
lemma inducedPotential_indicator010 (S : Set ℕ) (y : RenewalSpace S) :
    inducedPotential (indicator010 S) y =
      if 1 ≤ (y 0 : ℕ) ∧ 1 ≤ (y 1 : ℕ) then 1 else 0 := by
  rw [inducedPotential_eq_sum, Finset.sum_eq_single (y 0 : ℕ)]
  · simp only [indicator010, sGapShift_iterate_apply, zero_add, coe_renewalEncode]
    have h1 : renewalEncodeSeq S y (1 + (y 0 : ℕ)) = true := by
      simpa [Nat.add_comm] using renewalEncodeSeq_first_return S y
    have h0_iff : renewalEncodeSeq S y (y 0 : ℕ) = false ↔ 1 ≤ (y 0 : ℕ) := by
      rcases Nat.eq_zero_or_pos (y 0 : ℕ) with h0 | hpos
      · rw [h0, renewalEncodeSeq_zero]; simp
      · exact ⟨fun _ => hpos,
          fun _ => renewalEncodeSeq_of_lt_first_return hpos (Nat.lt_succ_self _)⟩
    have h2_eq : renewalEncodeSeq S y (2 + (y 0 : ℕ)) =
        renewalEncodeSeq S (renewalShift S y) 1 := by
      have hsh := congrFun (shift_first_return_renewalEncodeSeq S y) 1
      simp only [SymbolicDynamics.FullShift.shift_apply] at hsh
      rw [show 2 + (y 0 : ℕ) = (y 0 : ℕ) + 1 + 1 by omega, ← hsh]
    have h2_iff : renewalEncodeSeq S y (2 + (y 0 : ℕ)) = false ↔ 1 ≤ (y 1 : ℕ) := by
      rw [h2_eq]
      rcases Nat.eq_zero_or_pos (y 1 : ℕ) with h0 | hpos
      · have hfr := renewalEncodeSeq_first_return S (renewalShift S y)
        change renewalEncodeSeq S (renewalShift S y) ((y 1 : ℕ) + 1) = true at hfr
        rw [h0, zero_add] at hfr
        rw [hfr, h0]; simp
      · have hlt : 1 < (renewalShift S y 0 : ℕ) + 1 := by
          change 1 < (y 1 : ℕ) + 1; omega
        exact ⟨fun _ => hpos, fun _ => renewalEncodeSeq_of_lt_first_return Nat.zero_lt_one hlt⟩
    by_cases hcond : 1 ≤ (y 0 : ℕ) ∧ 1 ≤ (y 1 : ℕ)
    · simp only [hcond, ↓reduceIte, h0_iff.mpr hcond.1, h1, h2_iff.mpr hcond.2, and_self]
    · have hnot : ¬ (renewalEncodeSeq S y (y 0 : ℕ) = false ∧
          renewalEncodeSeq S y (1 + (y 0 : ℕ)) = true ∧
          renewalEncodeSeq S y (2 + (y 0 : ℕ)) = false) :=
        fun ⟨ha, _, hc⟩ => hcond ⟨h0_iff.mp ha, h2_iff.mp hc⟩
      simp only [hcond, hnot, ↓reduceIte]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    have hfalse : renewalEncodeSeq S y (1 + j) = false :=
      renewalEncodeSeq_of_lt_first_return (by omega) (by omega)
    simp [indicator010, sGapShift_iterate_apply, coe_renewalEncode, hfalse]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem

/-- When $0 \in S$ and $S \cap \mathbb{N}_{\ge 1} \ne \emptyset$, the cylinder indicator
$\mathbf{1}_{[010]}$ is not renewal-type (`\label{ex:renewal-type-examples}` (iv)). -/
theorem not_isRenewalType_indicator010 {S : Set ℕ} (h0 : 0 ∈ S)
    (hpos : (S ∩ Set.Ici 1).Nonempty) :
    ¬ IsRenewalType (indicator010 S) := by
  rcases hpos with ⟨n₀, hn₀S, hn₀ge⟩
  rintro ⟨ψ, hψ⟩
  let a : ↥S := ⟨n₀, hn₀S⟩
  let y₁ : RenewalSpace S := fun k => if k = 0 then a else ⟨0, h0⟩
  let y₂ : RenewalSpace S := fun _ => a
  have h1 : inducedPotential (indicator010 S) y₁ = 0 := by
    rw [inducedPotential_indicator010]; simp [y₁]
  have h2 : inducedPotential (indicator010 S) y₂ = 1 := by
    rw [inducedPotential_indicator010]; simp [y₂, a, show 1 ≤ n₀ from hn₀ge]
  have hψ1 : ψ a = 0 := by simpa [y₁, h1] using (hψ y₁).symm
  have hψ2 : ψ a = 1 := by simpa [y₂, h2] using (hψ y₂).symm
  linarith

/-! ### Linear tail estimate and exponential moment summability (`\label{lem:psi-tail}`) -/

private lemma thetaDist_shift_renewalEncode_zeroSeq {S : Set ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (y : RenewalSpace S) {j : ℕ}
    (hj0 : 0 < j) (hj1 : j < (y 0 : ℕ) + 1) :
    thetaDist θ (((sGapShift S)^[j] (renewalEncode S y) : SGapSpace S) : ℕ → Bool)
      (zeroSeq S : ℕ → Bool) ≤ θ ^ ((y 0 : ℕ) + 1 - j) := by
  rw [← mem_cylinder_iff_thetaDist_le hθ, PiNat.mem_cylinder_iff]
  intro i hi
  simp only [sGapShift_iterate_apply, coe_renewalEncode, coe_zeroSeq]
  exact renewalEncodeSeq_of_lt_first_return (by omega) (by omega)

/-- Linear tail estimate for the induced one-symbol potential:
$|\psi(n) - (n + 1)\phi(0^\infty)| \le |\phi|_\theta / (1 - \theta)$ for every $n \in S$
(`\label{lem:psi-tail}`, `\eqref{eq:psi-tail}`). -/
theorem psi_tail_bound {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) (n : ↥S) :
    |ψ n - ((n : ℕ) + 1 : ℝ) * ϕ (zeroSeq S)| ≤ sGapHolderSeminorm S θ hθ ϕ / (1 - θ) := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  let y : RenewalSpace S := fun _ => n
  have hψn : ψ n = ∑ j ∈ Finset.range ((n : ℕ) + 1),
      ϕ ((sGapShift S)^[j] (renewalEncode S y)) := by
    simpa [y, inducedPotential_eq_sum] using (hψ y).symm
  have hsemi_nn : 0 ≤ sGapHolderSeminorm S θ hθ ϕ :=
    Dynamics.metricHolderSeminormOn_nonneg 1 Set.univ ϕ
  have hstep : ∀ j ∈ Finset.range ((n : ℕ) + 1),
      |ϕ ((sGapShift S)^[j] (renewalEncode S y)) - ϕ (zeroSeq S)| ≤
        sGapHolderSeminorm S θ hθ ϕ * (if j = 0 then (1 : ℝ) else θ ^ ((n : ℕ) + 1 - j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hosc := Dynamics.abs_sub_le_metricHolderSeminormOn_mul hϕ
      (mem_univ ((sGapShift S)^[j] (renewalEncode S y))) (mem_univ (zeroSeq S))
    rw [Real.rpow_one] at hosc
    refine hosc.trans (mul_le_mul_of_nonneg_left ?_ hsemi_nn)
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]; exact thetaDist_le_one hθ.1.le hθ.2.le _ _
    · simp only [hj0, ↓reduceIte]
      exact thetaDist_shift_renewalEncode_zeroSeq hθ y (Nat.pos_of_ne_zero hj0) hj
  have hgeom :
      ∑ j ∈ Finset.range ((n : ℕ) + 1),
        (if j = 0 then (1 : ℝ) else θ ^ ((n : ℕ) + 1 - j)) =
      ∑ k ∈ Finset.range ((n : ℕ) + 1), θ ^ k := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [↓reduceIte, pow_zero]
    congr 1
    rw [← Finset.sum_range_reflect (fun k => θ ^ (k + 1)) (n : ℕ)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_add_right]
    congr 1; omega
  have hgeom_le : ∑ k ∈ Finset.range ((n : ℕ) + 1), θ ^ k ≤ (1 - θ)⁻¹ :=
    ((summable_geometric_of_lt_one hθ.1.le hθ.2).sum_le_tsum _ fun _ _ =>
      pow_nonneg hθ.1.le _).trans_eq (tsum_geometric_of_lt_one hθ.1.le hθ.2)
  calc
    |ψ n - ((n : ℕ) + 1 : ℝ) * ϕ (zeroSeq S)|
      = |∑ j ∈ Finset.range ((n : ℕ) + 1),
          (ϕ ((sGapShift S)^[j] (renewalEncode S y)) - ϕ (zeroSeq S))| := by
        rw [hψn, show ((n : ℕ) + 1 : ℝ) * ϕ (zeroSeq S) =
          ∑ _j ∈ Finset.range ((n : ℕ) + 1), ϕ (zeroSeq S) by simp, ← Finset.sum_sub_distrib]
    _ ≤ ∑ j ∈ Finset.range ((n : ℕ) + 1),
          |ϕ ((sGapShift S)^[j] (renewalEncode S y)) - ϕ (zeroSeq S)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range ((n : ℕ) + 1),
          sGapHolderSeminorm S θ hθ ϕ *
            (if j = 0 then (1 : ℝ) else θ ^ ((n : ℕ) + 1 - j)) :=
        Finset.sum_le_sum hstep
    _ = sGapHolderSeminorm S θ hθ ϕ * ∑ k ∈ Finset.range ((n : ℕ) + 1), θ ^ k := by
        rw [← Finset.mul_sum, hgeom]
    _ ≤ sGapHolderSeminorm S θ hθ ϕ * (1 - θ)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom_le hsemi_nn
    _ = sGapHolderSeminorm S θ hθ ϕ / (1 - θ) := by rw [div_eq_mul_inv]

private lemma exp_renewal_upper_bound {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) (t : ℝ) (n : ↥S) :
    Real.exp (ψ n - t * ((n : ℕ) + 1 : ℝ)) ≤
      Real.exp (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) *
        Real.exp (-(t - ϕ (zeroSeq S)) * ((n : ℕ) + 1 : ℝ)) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (psi_tail_bound hϕ hψ n)).2])

private lemma exp_renewal_lower_bound {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) (t : ℝ) (n : ↥S) :
    Real.exp (-(sGapHolderSeminorm S θ hθ ϕ / (1 - θ))) *
        Real.exp (-(t - ϕ (zeroSeq S)) * ((n : ℕ) + 1 : ℝ)) ≤
      Real.exp (ψ n - t * ((n : ℕ) + 1 : ℝ)) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (psi_tail_bound hϕ hψ n)).1])

private lemma summable_exp_neg_mul_succ {S : Set ℕ} {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ↥S => Real.exp (-α * ((n : ℕ) + 1 : ℝ))) := by
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hsub : Summable (fun n : ↥S => (Real.exp (-α)) ^ (n : ℕ)) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).comp_injective Subtype.val_injective
  refine (hsub.mul_left (Real.exp (-α))).congr fun n => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

private lemma summable_exp_renewal {S : Set ℕ} {θ t : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) (ht : ϕ (zeroSeq S) < t) :
    Summable (fun n : ↥S => Real.exp (ψ n - t * ((n : ℕ) + 1 : ℝ))) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun n => exp_renewal_upper_bound hϕ hψ t n)
    ((summable_exp_neg_mul_succ (sub_pos.mpr ht)).mul_left _)

/-- Exponential tail summability and finite first moment for the renewal weights when
$P > \phi(0^\infty)$ (`\label{lem:psi-tail}`, `\eqref{eq:p-exp-tail}`). -/
theorem bernoulli_exp_tail {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : ϕ (zeroSeq S) < P) :
    Summable (fun n : ↥S =>
      Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) *
        Real.exp (((P - ϕ (zeroSeq S)) / 2) * ((n : ℕ) + 1 : ℝ))) ∧
    Summable (fun n : ↥S =>
      ((n : ℕ) + 1 : ℝ) * Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) := by
  set η : ℝ := (P - ϕ (zeroSeq S)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hexp : Summable (fun n : ↥S =>
      Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) * Real.exp (η * ((n : ℕ) + 1 : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (fun n => ?_)
      ((summable_exp_neg_mul_succ hη).mul_left
        (Real.exp (sGapHolderSeminorm S θ hθ ϕ / (1 - θ))))
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith [(abs_le.mp (psi_tail_bound hϕ hψ n)).2,
      show -(η * ((n : ℕ) + 1 : ℝ)) =
        (ϕ (zeroSeq S) - P + η) * ((n : ℕ) + 1 : ℝ) by dsimp [η]; ring]
  refine ⟨hexp, Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (by positivity) (Real.exp_pos _).le) (fun n => ?_) (hexp.mul_left η⁻¹)⟩
  have hle : ((n : ℕ) + 1 : ℝ) ≤ η⁻¹ * Real.exp (η * ((n : ℕ) + 1 : ℝ)) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hη]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  calc
    ((n : ℕ) + 1 : ℝ) * Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))
      ≤ (η⁻¹ * Real.exp (η * ((n : ℕ) + 1 : ℝ))) * Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = η⁻¹ * (Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) * Real.exp (η * ((n : ℕ) + 1 : ℝ))) := by
        ring

/-! ### The renewal equation (`\label{lem:renewal-solution}`) -/

private lemma tsum_exp_renewal_le {S : Set ℕ} {θ t : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) (ht : ϕ (zeroSeq S) < t) :
    ∑' n : ↥S, Real.exp (ψ n - t * ((n : ℕ) + 1 : ℝ)) ≤
      Real.exp (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) / (Real.exp (t - ϕ (zeroSeq S)) - 1) := by
  set α : ℝ := t - ϕ (zeroSeq S)
  have hα : 0 < α := sub_pos.mpr ht
  set B : ℝ := sGapHolderSeminorm S θ hθ ϕ / (1 - θ)
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hgeom : Summable (fun k : ℕ => (Real.exp (-α)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) hlt
  have hsub_le : (∑' n : ↥S, (Real.exp (-α)) ^ (n : ℕ)) ≤ ∑' k : ℕ, (Real.exp (-α)) ^ k := by
    rw [tsum_subtype S (fun k : ℕ => (Real.exp (-α)) ^ k)]
    refine (hgeom.indicator S).tsum_le_tsum (fun k => ?_) hgeom
    exact indicator_apply_le' (fun _ => le_rfl) (fun _ => pow_nonneg (Real.exp_nonneg _) _)
  have htsum_sub :
      (∑' n : ↥S, Real.exp (-α * ((n : ℕ) + 1 : ℝ))) ≤
        Real.exp (-α) * (1 - Real.exp (-α))⁻¹ := by
    have hcongr :
        (fun n : ↥S => Real.exp (-α * ((n : ℕ) + 1 : ℝ))) =
          fun n : ↥S => Real.exp (-α) * (Real.exp (-α)) ^ (n : ℕ) := by
      ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hcongr, tsum_mul_left, ← tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt]
    exact mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le
  have hquot : Real.exp (-α) * (1 - Real.exp (-α))⁻¹ = (Real.exp α - 1)⁻¹ := by
    have hne1 : Real.exp α - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hα).ne'
    have hne2 : 1 - Real.exp (-α) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hmul : Real.exp (-α) * Real.exp α = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hne1, hne2]
    nlinarith
  calc
    ∑' n : ↥S, Real.exp (ψ n - t * ((n : ℕ) + 1 : ℝ))
      ≤ ∑' n : ↥S, Real.exp B * Real.exp (-α * ((n : ℕ) + 1 : ℝ)) :=
        (summable_exp_renewal hϕ hψ ht).tsum_le_tsum
          (fun n => exp_renewal_upper_bound hϕ hψ t n)
          ((summable_exp_neg_mul_succ hα).mul_left _)
    _ = Real.exp B * ∑' n : ↥S, Real.exp (-α * ((n : ℕ) + 1 : ℝ)) := tsum_mul_left
    _ ≤ Real.exp B * (Real.exp (-α) * (1 - Real.exp (-α))⁻¹) :=
        mul_le_mul_of_nonneg_left htsum_sub (Real.exp_pos _).le
    _ = Real.exp B / (Real.exp α - 1) := by rw [hquot, div_eq_mul_inv]

/-- When $S$ is infinite, any solution $P$ of the renewal equation satisfies the pressure separation
condition $P > \phi(0^\infty)$ (`\label{lem:renewal-solution}`). -/
theorem renewal_pressure_gt_zeroSeq {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Infinite)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    ϕ (zeroSeq S) < P := by
  by_contra hle; push Not at hle
  set B : ℝ := sGapHolderSeminorm S θ hθ ϕ / (1 - θ)
  have hinf : Infinite ↥S := hS.to_subtype
  set N : ℕ := Nat.ceil (Real.exp B) + 1
  obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq (↥S) N
  have hlow : ∀ n : ↥S, Real.exp (-B) ≤ Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) := fun n => by
    have h2 : 1 ≤ Real.exp (-(P - ϕ (zeroSeq S)) * ((n : ℕ) + 1 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (by positivity))
    exact ((mul_one _).symm.trans_le
      (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans
      (exp_renewal_lower_bound hϕ hψ P n)
  have hcard_le : (N : ℝ) * Real.exp (-B) ≤ 1 := calc
    (N : ℝ) * Real.exp (-B) = ∑ _n ∈ F, Real.exp (-B) := by simp [hFcard]
    _ ≤ ∑ n ∈ F, Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) := Finset.sum_le_sum fun n _ => hlow n
    _ ≤ ∑' n : ↥S, Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) :=
        hP.summable.sum_le_tsum F fun _ _ => (Real.exp_pos _).le
    _ = 1 := hP.tsum_eq
  have hNgt : Real.exp B < (N : ℝ) := by
    have hNcast : (N : ℝ) = (Nat.ceil (Real.exp B) : ℝ) + 1 := by simp [N]
    linarith [Nat.le_ceil (Real.exp B)]
  have hgt1 : 1 < (N : ℝ) * Real.exp (-B) := calc
    1 = Real.exp B * Real.exp (-B) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ < (N : ℝ) * Real.exp (-B) := mul_lt_mul_of_pos_right hNgt (Real.exp_pos _)
  linarith

private lemma renewal_solution_upper {S : Set ℕ} {θ t : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (ht : ϕ (zeroSeq S) + Real.log (Real.exp (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) + 2) ≤ t) :
    ∑' n : ↥S, Real.exp (ψ n - t * ((n : ℕ) + 1 : ℝ)) ≤ 1 := by
  set B : ℝ := sGapHolderSeminorm S θ hθ ϕ / (1 - θ)
  have hlog_pos : 0 < Real.log (Real.exp B + 2) := Real.log_pos (by linarith [Real.exp_pos B])
  have ht_gt : ϕ (zeroSeq S) < t := by linarith
  have hexp_ge : Real.exp B + 2 ≤ Real.exp (t - ϕ (zeroSeq S)) := by
    rw [← Real.exp_log (by linarith [Real.exp_pos B] : 0 < Real.exp B + 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hden_pos : 0 < Real.exp (t - ϕ (zeroSeq S)) - 1 := by linarith [Real.exp_pos B]
  exact (tsum_exp_renewal_le hϕ hψ ht_gt).trans ((div_le_one hden_pos).mpr (by linarith))

private lemma exists_renewal_solution_finite {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty) (hfin : S.Finite)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) :
    ∃ P : ℝ, HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1 := by
  classical
  let _ : Fintype ↥S := hfin.fintype
  set Z : ℝ → ℝ := fun t => ∑ n : ↥S, Real.exp (ψ n - t * ((n : ℕ) + 1 : ℝ))
  have hZ_cont : Continuous Z := by
    dsimp [Z]; fun_prop
  rcases hS with ⟨n₀, hn₀⟩
  set B : ℝ := sGapHolderSeminorm S θ hθ ϕ / (1 - θ)
  set t₁ : ℝ := ψ ⟨n₀, hn₀⟩ / ((n₀ : ℝ) + 1)
  set t₂ : ℝ := max t₁ (ϕ (zeroSeq S) + Real.log (Real.exp B + 2))
  have hZ1 : 1 ≤ Z t₁ := by
    have hpos : ((n₀ : ℝ) + 1) ≠ 0 := by positivity
    have hterm : Real.exp (ψ ⟨n₀, hn₀⟩ - t₁ * ((n₀ : ℝ) + 1)) = 1 := by
      rw [show ψ ⟨n₀, hn₀⟩ - t₁ * ((n₀ : ℝ) + 1) = 0 by dsimp [t₁]; field_simp [hpos]; ring,
        Real.exp_zero]
    exact hterm.symm.trans_le (Finset.single_le_sum
      (f := fun n : ↥S => Real.exp (ψ n - t₁ * ((n : ℕ) + 1 : ℝ)))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ (⟨n₀, hn₀⟩ : ↥S)))
  have hZ2 : Z t₂ ≤ 1 := by
    rw [show Z t₂ = ∑' n : ↥S, Real.exp (ψ n - t₂ * ((n : ℕ) + 1 : ℝ)) from (tsum_fintype _).symm]
    exact renewal_solution_upper hϕ hψ (le_max_right _ _)
  obtain ⟨P, _, hZP⟩ := intermediate_value_Icc' (le_max_left t₁ _) hZ_cont.continuousOn
    (⟨hZ2, hZ1⟩ : (1 : ℝ) ∈ Set.Icc (Z t₂) (Z t₁))
  exact ⟨P, Eq.mp (congrArg (HasSum _) hZP)
    (hasSum_fintype (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))))⟩

private lemma exists_renewal_solution_infinite {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hSinf : S.Infinite)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) :
    ∃ P : ℝ, HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1 := by
  set B : ℝ := sGapHolderSeminorm S θ hθ ϕ / (1 - θ)
  set c₀ : ℝ := ϕ (zeroSeq S)
  set Z : ℝ → ℝ := fun t => ∑' n : ↥S, Real.exp (ψ n - t * ((n : ℕ) + 1 : ℝ))
  have hinf : Infinite ↥S := hSinf.to_subtype
  set K : ℕ := 2 * (Nat.ceil (Real.exp B) + 1)
  obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq (↥S) K
  have hFne : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; positivity)
  set M : ℕ := F.sup (fun n : ↥S => (n : ℕ) + 1)
  have hM_pos : 0 < M := by
    rcases hFne with ⟨n₀, hn₀⟩
    exact lt_of_lt_of_le (Nat.succ_pos _) (Finset.le_sup (f := fun n : ↥S => (n : ℕ) + 1) hn₀)
  set δ : ℝ := 1 / (2 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  set t₁ : ℝ := c₀ + δ
  set t₂ : ℝ := max t₁ (c₀ + Real.log (Real.exp B + 2))
  have ht1_gt : c₀ < t₁ := by dsimp [t₁]; linarith
  have hZ1 : 1 ≤ Z t₁ := by
    have hterm : ∀ n ∈ F,
        Real.exp (-B) * (1 / 2) ≤ Real.exp (ψ n - t₁ * ((n : ℕ) + 1 : ℝ)) := by
      intro n hn
      have hnM : ((n : ℕ) + 1 : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun k : ↥S => (k : ℕ) + 1) hn
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hδn : δ * ((n : ℕ) + 1 : ℝ) ≤ 1 / 2 := calc
        1 / (2 * (M : ℝ)) * ((n : ℕ) + 1 : ℝ) ≤ 1 / (2 * (M : ℝ)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hnM (by positivity)
        _ = 1 / 2 := by field_simp [hMposR.ne']
      have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-δ * ((n : ℕ) + 1 : ℝ)) := by
        linarith [Real.add_one_le_exp (-δ * ((n : ℕ) + 1 : ℝ))]
      have hlow := exp_renewal_lower_bound hϕ hψ t₁ n
      rw [show t₁ - c₀ = δ by dsimp [t₁]; ring] at hlow
      exact (mul_le_mul_of_nonneg_left hexp_half (Real.exp_pos _).le).trans hlow
    have hKge : 2 * Real.exp B ≤ (K : ℝ) := by
      have hKcast : (K : ℝ) = 2 * ((Nat.ceil (Real.exp B) : ℝ) + 1) := by simp [K]
      linarith [Nat.le_ceil (Real.exp B)]
    calc
      (1 : ℝ) = Real.exp B * Real.exp (-B) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = (2 * Real.exp B) * (Real.exp (-B) * (1 / 2)) := by ring
      _ ≤ (K : ℝ) * (Real.exp (-B) * (1 / 2)) := mul_le_mul_of_nonneg_right hKge (by positivity)
      _ = ∑ _n ∈ F, (Real.exp (-B) * (1 / 2)) := by simp [hFcard]
      _ ≤ ∑ n ∈ F, Real.exp (ψ n - t₁ * ((n : ℕ) + 1 : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ Z t₁ := (summable_exp_renewal hϕ hψ ht1_gt).sum_le_tsum F fun _ _ => (Real.exp_pos _).le
  have hZ2 : Z t₂ ≤ 1 := renewal_solution_upper hϕ hψ (le_max_right _ _)
  have hZ_cont : ContinuousOn Z (Set.Icc t₁ t₂) := by
    refine continuousOn_tsum (u := fun n : ↥S => Real.exp (ψ n - t₁ * ((n : ℕ) + 1 : ℝ)))
      (fun n => by fun_prop) (summable_exp_renewal hϕ hψ ht1_gt) fun n t ht => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hpos : (0 : ℝ) < (n : ℕ) + 1 := by positivity
    exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
  obtain ⟨P, hPmem, hZP⟩ := intermediate_value_Icc' (le_max_left t₁ _) hZ_cont
    (⟨hZ2, hZ1⟩ : (1 : ℝ) ∈ Set.Icc (Z t₂) (Z t₁))
  exact ⟨P, Eq.mp (congrArg (HasSum _) hZP)
    (summable_exp_renewal hϕ hψ (lt_of_lt_of_le ht1_gt hPmem.1)).hasSum⟩

/-- Existence and uniqueness of a real solution $P$ to the renewal equation
$\sum_{n \in S} \exp(\psi(n) - P(n + 1)) = 1$ (`\label{lem:renewal-solution}`,
`\eqref{eq:renewal-equation}`). -/
theorem existsUnique_renewal_solution {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) :
    ∃! P : ℝ, HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1 := by
  have huniq : ∀ P₁ P₂ : ℝ,
      HasSum (fun n : ↥S => Real.exp (ψ n - P₁ * ((n : ℕ) + 1 : ℝ))) 1 →
      HasSum (fun n : ↥S => Real.exp (ψ n - P₂ * ((n : ℕ) + 1 : ℝ))) 1 →
      P₁ = P₂ := by
    intro P₁ P₂ h₁ h₂
    by_contra hne
    rcases hS with ⟨n₀, hn₀⟩
    have hstrict : ∀ {a b : ℝ}, a < b →
        HasSum (fun n : ↥S => Real.exp (ψ n - a * ((n : ℕ) + 1 : ℝ))) 1 →
        HasSum (fun n : ↥S => Real.exp (ψ n - b * ((n : ℕ) + 1 : ℝ))) 1 → False := by
      intro a b hab ha hb
      refine lt_irrefl (1 : ℝ) (hasSum_lt (i := (⟨n₀, hn₀⟩ : ↥S)) ?_ ?_ hb ha)
      · intro n
        have hpos : (0 : ℝ) < (n : ℕ) + 1 := by positivity
        exact Real.exp_le_exp.mpr (by nlinarith)
      · have hpos : (0 : ℝ) < (n₀ : ℝ) + 1 := by positivity
        exact Real.exp_lt_exp.mpr (by nlinarith)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstrict hlt h₁ h₂
    · exact hstrict hgt h₂ h₁
  have hex : ∃ P : ℝ, HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1 := by
    by_cases hfin : S.Finite
    · exact exists_renewal_solution_finite hS hfin hϕ hψ
    · exact exists_renewal_solution_infinite hfin hϕ hψ
  rcases hex with ⟨P, hP⟩
  exact ⟨P, hP, fun P' hP' => huniq P' P hP' hP⟩

/-! ### Equilibrium Bernoulli weights, product measure, and lift (`\eqref{eq:p-def}`,
`\eqref{eq:mu-phi-lift}`) -/

/-- The equilibrium Bernoulli weight $p_n = \exp(\psi(n) - P(n + 1))$ for $n \in S$
(`\eqref{eq:p-def}`). -/
@[expose] def renewalWeight {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ) (n : ↥S) : ℝ :=
  Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))

lemma renewalWeight_def {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ) (n : ↥S) :
    renewalWeight ψ P n = Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) := rfl

lemma renewalWeight_pos {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ) (n : ↥S) :
    0 < renewalWeight ψ P n := Real.exp_pos _

lemma renewalWeight_nonneg {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ) (n : ↥S) :
    0 ≤ renewalWeight ψ P n := (renewalWeight_pos ψ P n).le

/-- The one-symbol equilibrium probability mass function $p = (p_n)_{n \in S}$ on `↥S`
associated with a solution $P$ of the renewal equation (`\eqref{eq:p-def}`). -/
@[expose] def renewalPMF {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) : PMF (↥S) :=
  ⟨fun n => ENNReal.ofReal (renewalWeight ψ P n),
    CompleteLattice.summable.hasSum_iff.mpr <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (renewalWeight_nonneg ψ P) hP.summable]
      dsimp only [renewalWeight]
      rw [hP.tsum_eq, ENNReal.ofReal_one]⟩

lemma renewalPMF_apply {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) (n : ↥S) :
    renewalPMF ψ P hP n = ENNReal.ofReal (renewalWeight ψ P n) := rfl

@[simp]
lemma renewalPMF_toReal {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) (n : ↥S) :
    (renewalPMF ψ P hP n).toReal = renewalWeight ψ P n :=
  ENNReal.toReal_ofReal (renewalWeight_nonneg ψ P n)

lemma renewalPMF_pos {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) (n : ↥S) :
    0 < renewalPMF ψ P hP n :=
  ENNReal.ofReal_pos.mpr (renewalWeight_pos ψ P n)

/-- The induced equilibrium Bernoulli measure $\nu_\phi$ on $Y_S = S^{\mathbb{N}_0}$ with
one-coordinate distribution `renewalPMF ψ P hP`. -/
@[expose] def renewalBernoulliMeasure {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    Measure (RenewalSpace S) :=
  Measure.infinitePi (fun _ : ℕ => (renewalPMF ψ P hP).toMeasure)

lemma renewalBernoulliMeasure_def {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    renewalBernoulliMeasure ψ P hP =
      Measure.infinitePi (fun _ : ℕ => (renewalPMF ψ P hP).toMeasure) := rfl

/-- The equilibrium Bernoulli measure $\nu_\phi$ is a probability measure on $Y_S$. -/
instance isProbabilityMeasure_renewalBernoulliMeasure {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    IsProbabilityMeasure (renewalBernoulliMeasure ψ P hP) := by
  dsimp [renewalBernoulliMeasure]; infer_instance

/-- The one-coordinate marginal of $\nu_\phi$ at any coordinate $k \in \mathbb{N}$ is
`(renewalPMF ψ P hP).toMeasure`. -/
lemma map_eval_renewalBernoulliMeasure {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) (k : ℕ) :
    (renewalBernoulliMeasure ψ P hP).map (fun y : RenewalSpace S => y k) =
      (renewalPMF ψ P hP).toMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ => (renewalPMF ψ P hP).toMeasure) k

/-- The renewal shift $\sigma : Y_S \to Y_S$ preserves the equilibrium Bernoulli measure
$\nu_\phi$. -/
theorem measurePreserving_renewalShift_renewalBernoulliMeasure {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    MeasurePreserving (renewalShift S)
      (renewalBernoulliMeasure ψ P hP) (renewalBernoulliMeasure ψ P hP) :=
  (Measure.ergodic_shift_infinitePi_const (renewalPMF ψ P hP).toMeasure).toMeasurePreserving

/-- The mean return time $\bar{\tau}_\phi = \int \tau\,d\nu_\phi$ under the equilibrium
Bernoulli measure $\nu_\phi$. -/
@[expose] def meanReturnTime {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) : ℝ :=
  ∫ y, (returnTime S y : ℝ) ∂(renewalBernoulliMeasure ψ P hP)

lemma meanReturnTime_def {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    meanReturnTime ψ P hP = ∫ y, (returnTime S y : ℝ) ∂(renewalBernoulliMeasure ψ P hP) := rfl

private lemma integrable_succ_toMeasure_renewalPMF {S : Set ℕ} {ψ : ↥S → ℝ} {P : ℝ}
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsum : Summable (fun n : ↥S => ((n : ℕ) + 1 : ℝ) * renewalWeight ψ P n)) :
    Integrable (fun n : ↥S => ((n : ℕ) + 1 : ℝ)) (renewalPMF ψ P hP).toMeasure := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have heq :
      (∑' n : ↥S, ‖((n : ℕ) + 1 : ℝ)‖ₑ * (renewalPMF ψ P hP).toMeasure {n}) =
        ∑' n : ↥S, ENNReal.ofReal (((n : ℕ) + 1 : ℝ) * renewalWeight ψ P n) := by
    refine tsum_congr fun n => ?_
    rw [PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n), renewalPMF_apply,
      Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (by positivity) (renewalWeight_nonneg ψ P n)) hsum]
  exact ENNReal.ofReal_lt_top

/-- Integrability of the return time $\tau(y) = y_0 + 1$ under $\nu_\phi$ from summability of
$\sum_{n \in S} (n + 1) p_n$. -/
theorem integrable_returnTime_renewalBernoulliMeasure_of_summable {S : Set ℕ} {ψ : ↥S → ℝ} {P : ℝ}
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsum : Summable (fun n : ↥S => ((n : ℕ) + 1 : ℝ) * renewalWeight ψ P n)) :
    Integrable (fun y : RenewalSpace S => (returnTime S y : ℝ))
      (renewalBernoulliMeasure ψ P hP) := by
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : ℕ => (renewalPMF ψ P hP).toMeasure) (0 : ℕ)
  refine (hmp.integrable_comp_of_integrable
    (integrable_succ_toMeasure_renewalPMF hP hsum)).congr (ae_of_all _ fun y => ?_)
  simp [returnTime_def]

/-- Integrability of the return time $\tau$ under $\nu_\phi$ under the pressure separation
condition $P > \phi(0^\infty)$. -/
theorem integrable_returnTime_renewalBernoulliMeasure {S : Set ℕ} {θ P : ℝ}
    {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    Integrable (fun y : RenewalSpace S => (returnTime S y : ℝ))
      (renewalBernoulliMeasure ψ P hP) :=
  integrable_returnTime_renewalBernoulliMeasure_of_summable hP (bernoulli_exp_tail hϕ hψ hsep).2

/-- Explicit series formula $\bar{\tau}_\phi = \sum_{n \in S} (n + 1) p_n$ assuming summability
of the first moment. -/
theorem meanReturnTime_eq_tsum_of_summable {S : Set ℕ} {ψ : ↥S → ℝ} {P : ℝ}
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsum : Summable (fun n : ↥S => ((n : ℕ) + 1 : ℝ) * renewalWeight ψ P n)) :
    meanReturnTime ψ P hP = ∑' n : ↥S, ((n : ℕ) + 1 : ℝ) * renewalWeight ψ P n := by
  have hint := integrable_succ_toMeasure_renewalPMF hP hsum
  have hmeas_g : AEStronglyMeasurable (fun n : ↥S => ((n : ℕ) + 1 : ℝ))
      ((renewalBernoulliMeasure ψ P hP).map (fun y : RenewalSpace S => y 0)) := by
    rw [map_eval_renewalBernoulliMeasure]
    exact hint.aestronglyMeasurable
  calc
    meanReturnTime ψ P hP
      = ∫ y, ((y 0 : ℕ) + 1 : ℝ) ∂(renewalBernoulliMeasure ψ P hP) := by
        simp [meanReturnTime_def, returnTime_def]
    _ = ∫ n : ↥S, ((n : ℕ) + 1 : ℝ)
          ∂((renewalBernoulliMeasure ψ P hP).map (fun y : RenewalSpace S => y 0)) :=
        (integral_map (f := fun n : ↥S => ((n : ℕ) + 1 : ℝ))
          (φ := fun y : RenewalSpace S => y 0) (measurable_pi_apply 0).aemeasurable hmeas_g).symm
    _ = ∫ n : ↥S, ((n : ℕ) + 1 : ℝ) ∂(renewalPMF ψ P hP).toMeasure := by
        rw [map_eval_renewalBernoulliMeasure]
    _ = ∑' n : ↥S, (renewalPMF ψ P hP n).toReal • ((n : ℕ) + 1 : ℝ) :=
        PMF.integral_eq_tsum (renewalPMF ψ P hP) _ hint
    _ = ∑' n : ↥S, ((n : ℕ) + 1 : ℝ) * renewalWeight ψ P n :=
        tsum_congr fun n => by rw [renewalPMF_toReal, smul_eq_mul, mul_comm]

/-- Explicit series formula $\bar{\tau}_\phi = \sum_{n \in S} (n + 1) p_n$ under the pressure
separation condition $P > \phi(0^\infty)$. -/
theorem meanReturnTime_eq_tsum {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    meanReturnTime ψ P hP = ∑' n : ↥S, ((n : ℕ) + 1 : ℝ) * renewalWeight ψ P n :=
  meanReturnTime_eq_tsum_of_summable hP (bernoulli_exp_tail hϕ hψ hsep).2

/-- The mean return time satisfies $1 \le \bar{\tau}_\phi$. -/
theorem one_le_meanReturnTime {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    1 ≤ meanReturnTime ψ P hP :=
  one_le_integral_returnTime (integrable_returnTime_renewalBernoulliMeasure hϕ hψ hP hsep)

/-- The lifted equilibrium measure $\mu_\phi = L(\nu_\phi)$ on $X_S$ (`\eqref{eq:mu-phi-lift}`). -/
@[expose] def equilibriumLiftMeasure {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    Measure (SGapSpace S) :=
  towerLift (renewalBernoulliMeasure ψ P hP)

lemma equilibriumLiftMeasure_def {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    equilibriumLiftMeasure ψ P hP = towerLift (renewalBernoulliMeasure ψ P hP) := rfl

/-- Under $P > \phi(0^\infty)$, the lifted measure $\mu_\phi = L(\nu_\phi)$ is a probability
measure on $X_S$. -/
theorem isProbabilityMeasure_equilibriumLiftMeasure {S : Set ℕ} {θ P : ℝ}
    {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    IsProbabilityMeasure (equilibriumLiftMeasure ψ P hP) :=
  isProbabilityMeasure_towerLift (integrable_returnTime_renewalBernoulliMeasure hϕ hψ hP hsep)

/-- Under $P > \phi(0^\infty)$, the lifted measure $\mu_\phi = L(\nu_\phi)$ is
$\sigma$-invariant on $X_S$. -/
theorem measurePreserving_sGapShift_equilibriumLiftMeasure {S : Set ℕ} {θ P : ℝ}
    {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    MeasurePreserving (sGapShift S)
      (equilibriumLiftMeasure ψ P hP) (equilibriumLiftMeasure ψ P hP) :=
  measurePreserving_sGapShift_towerLift
    (measurePreserving_renewalShift_renewalBernoulliMeasure ψ P hP)
    (integrable_returnTime_renewalBernoulliMeasure hϕ hψ hP hsep)

/-- The lifted equilibrium measure gives zero mass to the all-zeros fixed point $0^\infty$. -/
lemma equilibriumLiftMeasure_zeroSeq_eq_zero {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    equilibriumLiftMeasure ψ P hP {zeroSeq S} = 0 :=
  towerLift_zeroSeq_eq_zero (renewalBernoulliMeasure ψ P hP)

/-- The lifted equilibrium measure assigns mass $\bar{\tau}_\phi^{-1}$ to the cylinder $E = [1]$.
-/
lemma equilibriumLiftMeasure_cylinderOne {S : Set ℕ} (ψ : ↥S → ℝ) (P : ℝ)
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1) :
    equilibriumLiftMeasure ψ P hP (cylinderOne S) =
      (ENNReal.ofReal (meanReturnTime ψ P hP))⁻¹ :=
  towerLift_cylinderOne (renewalBernoulliMeasure ψ P hP)

end Papers.arxiv_2606_17031

end
