module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tushin Mallick, Ashish Kundu, Ramana
   Kompella, "Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions",
   arXiv:2605.21349, https://arxiv.org/abs/2605.21349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Papers.arxiv_2605_21349.Correlation
public import Papers.arxiv_2605_21349.Defs
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anonymity-Preserving Reconstruction and Non-Independence Caveats (Sections 6.1, 6.4, 8)

Connects Proposition 1 to Definition 1 (`\label{def:apr}`,
`AnonymityPreservingReconstruction`) from Tushin Mallick, Ashish Kundu, and Ramana Kompella,
*Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions* (`arXiv:2605.21349`),
proves sharpness when `f = 1`, and formalizes the two operational caveats from Section 8
(`main.tex:1082-1106`): guard reuse and bandwidth-weighted relay sampling.

## Main definitions

* `Papers.arxiv_2605_21349.routedSessionTraffic`: session traffic induced by an endpoint-
  independent circuit sampler `routeDist` and a per-route traffic kernel `trafficOf`.
* `Papers.arxiv_2605_21349.onionSessionTraffic`, `optimalCorrelationAdversary`: canonical
  observation channel revealing the endpoint pair iff all `n` circuits are correlated, and the
  Bayes-optimal linking adversary.
* `Papers.arxiv_2605_21349.pinnedGuardMultiCircuitPMF`, `doublyPinnedMultiCircuitPMF`:
  multi-circuit sampling with single-side and two-side pinned guard reuse (`main.tex:1087-1093`).
* `Papers.arxiv_2605_21349.weightedSurveillanceFraction`, `bandwidthRelayPMF`,
  `bandwidthCircuitPMF`, `bandwidthMultiCircuitPMF`: bandwidth-weighted relay and multi-circuit
  sampling (`main.tex:1094-1099`).

## Main results

* `Papers.arxiv_2605_21349.linkSuccessProb_le_of_blind_outside_event`,
  `onionProtocol_linkSuccessProb_le`, `onionProtocol_anonymityPreservingReconstruction`: whenever
  uncorrelated sessions leak no endpoint identity and `|S| < |R|` (`f < 1`), every randomized
  adversary has linkability probability at most `1/|E| + (1 - 1/|E|) f^(2n)`, establishing
  Definition 1.
* `Papers.arxiv_2605_21349.onionSessionTraffic_optimal_linkSuccessProb`,
  `not_anonymityPreservingReconstruction_of_full_surveillance`: tightness of the bound and
  failure of anonymity-preserving reconstruction when `S = Finset.univ` (`f = 1`) and `|E| ≥ 2`.
* `Papers.arxiv_2605_21349.pinnedGuard_correlation_prob`, `pinnedGuard_gt_independent`,
  `pinnedGuard_given_surveilled_prob`, `doublyPinned_correlation_prob`,
  `doublyPinned_not_negligible`: quantitative guard-reuse analysis (`main.tex:1087-1093`).
* `Papers.arxiv_2605_21349.bandwidthSingleCircuit_correlation_prob`,
  `bandwidthMultiCircuit_correlation_prob`, `bandwidthBias_increases_correlation`:
  bandwidth-weighted relay sampling exceeds uniform `f^(2n)` whenever surveilled relays have
  above-average bandwidth (`main.tex:1094-1099`).
-/

public section

namespace Papers.arxiv_2605_21349

open scoped NNReal ENNReal

/-! ### Linking Bound and Anonymity-Preserving Reconstruction (§6.1 & §6.3) -/

/-- Session traffic induced by sampling routing state `c ← routeDist n` independently of the
communicating endpoint pair `e`, and then emitting adversarial network view `v ← trafficOf n c e`.
-/
noncomputable def routedSessionTraffic
    {C View : ℕ → Type*} {E : Type*}
    (routeDist : ∀ n, PMF (C n))
    (trafficOf : ∀ n, C n → E → PMF (View n))
    (n : ℕ) (e : E) : PMF (View n) :=
  (routeDist n).bind fun c => trafficOf n c e

/-- General linkability upper bound: if `trafficOf n c e` is independent of `e` whenever
`¬ corrEvent n c`, then every randomized adversary `A` succeeds in linking the communicating
endpoint pair with probability at most `1/|E| + (1 - 1/|E|) · Pr[corrEvent]`. -/
theorem linkSuccessProb_le_of_blind_outside_event
    {E : Type*} [Fintype E] [Nonempty E]
    {C View : ℕ → Type*}
    (routeDist : ∀ n, PMF (C n))
    (trafficOf : ∀ n, C n → E → PMF (View n))
    (corrEvent : ∀ n, C n → Prop)
    (hblind : ∀ n c, ¬ corrEvent n c → ∀ e₁ e₂ : E, trafficOf n c e₁ = trafficOf n c e₂)
    (A : ∀ n, View n → PMF E) (n : ℕ) :
    (linkSuccessProb (routedSessionTraffic routeDist trafficOf) A n : ℝ≥0∞) ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card E : ℝ≥0∞)⁻¹) * (routeDist n).toOuterMeasure {c | corrEvent n c} := by
  classical
  have hinv_le : (Fintype.card E : ℝ≥0∞)⁻¹ ≤ 1 := by
    have hpos : (1 : ℝ≥0∞) ≤ (Fintype.card E : ℝ≥0∞) := by
      exact_mod_cast Fintype.card_pos (α := E)
    exact ENNReal.inv_le_one.mpr hpos
  rw [ofNNReal_linkSuccessProb_eq_sum]
  -- Exchange the sums over `e`, `v`, and `c` in `ℝ≥0∞`.
  have hrewrite :
      (Fintype.card E : ℝ≥0∞)⁻¹ *
        ∑ e : E, ∑' v : View n, routedSessionTraffic routeDist trafficOf n e v * A n v e =
      ∑' c : C n, routeDist n c *
        ((Fintype.card E : ℝ≥0∞)⁻¹ *
          ∑ e : E, ∑' v : View n, trafficOf n c e v * A n v e) := by
    have hinner : ∀ e : E,
        ∑' v : View n, routedSessionTraffic routeDist trafficOf n e v * A n v e =
          ∑' c : C n, routeDist n c * ∑' v : View n, trafficOf n c e v * A n v e := by
      intro e
      simp only [routedSessionTraffic, PMF.bind_apply]
      calc
        ∑' v : View n, (∑' c : C n, routeDist n c * trafficOf n c e v) * A n v e
          = ∑' v : View n, ∑' c : C n, routeDist n c * (trafficOf n c e v * A n v e) := by
              refine tsum_congr fun v => ?_
              rw [← ENNReal.tsum_mul_right]
              refine tsum_congr fun c => by ring
        _ = ∑' c : C n, ∑' v : View n, routeDist n c * (trafficOf n c e v * A n v e) :=
              tsum_comm
        _ = ∑' c : C n, routeDist n c * ∑' v : View n, trafficOf n c e v * A n v e := by
              refine tsum_congr fun c => ENNReal.tsum_mul_left
    simp_rw [hinner]
    have hsum_tsum :
        (∑ e : E, ∑' c : C n, routeDist n c * ∑' v : View n, trafficOf n c e v * A n v e) =
          ∑' e : E, ∑' c : C n, routeDist n c * ∑' v : View n, trafficOf n c e v * A n v e :=
      (tsum_eq_sum fun e he => absurd (Finset.mem_univ e) he).symm
    rw [hsum_tsum, tsum_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [tsum_eq_sum fun e he => absurd (Finset.mem_univ e) he, ← Finset.mul_sum]
    ring
  rw [hrewrite]
  -- Bound the conditional success probability pointwise in `c`.
  have hpt : ∀ c : C n,
      (Fintype.card E : ℝ≥0∞)⁻¹ *
        ∑ e : E, ∑' v : View n, trafficOf n c e v * A n v e ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ +
        if corrEvent n c then (1 - (Fintype.card E : ℝ≥0∞)⁻¹) else 0 := by
    intro c
    by_cases hc : corrEvent n c
    · simp only [hc, ↓reduceIte, add_tsub_cancel_of_le hinv_le]
      have hterm : ∀ e : E, ∑' v : View n, trafficOf n c e v * A n v e ≤ 1 := by
        intro e
        calc
          ∑' v : View n, trafficOf n c e v * A n v e
            ≤ ∑' v : View n, trafficOf n c e v * 1 := by
                refine tsum_le_tsum fun v => ?_
                have hle : A n v e ≤ 1 := PMF.coe_le_one (A n v) e
                gcongr
          _ = 1 := by simp [(trafficOf n c e).tsum_coe]
      calc
        (Fintype.card E : ℝ≥0∞)⁻¹ *
            ∑ e : E, ∑' v : View n, trafficOf n c e v * A n v e
          ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ _e : E, (1 : ℝ≥0∞) := by
              gcongr with e
              exact hterm e
        _ = (Fintype.card E : ℝ≥0∞)⁻¹ * (Fintype.card E : ℝ≥0∞) := by simp
        _ = 1 := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _)
    · simp only [hc, ↓reduceIte, add_zero]
      obtain ⟨e₀⟩ := ‹Nonempty E›
      have hsum_eq :
          ∑ e : E, ∑' v : View n, trafficOf n c e v * A n v e = 1 := by
        have hcong : ∀ e : E,
            ∑' v : View n, trafficOf n c e v * A n v e =
              ∑' v : View n, trafficOf n c e₀ v * A n v e := by
          intro e
          rw [hblind n c hc e e₀]
        simp_rw [hcong]
        have hsum_tsum2 :
            (∑ _e : E, ∑' v : View n, trafficOf n c e₀ v * A n v _e) =
              ∑' e : E, ∑' v : View n, trafficOf n c e₀ v * A n v e :=
          (tsum_eq_sum fun e he => absurd (Finset.mem_univ e) he).symm
        rw [hsum_tsum2, tsum_comm]
        calc
          ∑' v : View n, ∑' e : E, trafficOf n c e₀ v * A n v e
            = ∑' v : View n, trafficOf n c e₀ v * ∑ e : E, A n v e := by
                refine tsum_congr fun v => ?_
                rw [tsum_eq_sum fun e he => absurd (Finset.mem_univ e) he, ← Finset.mul_sum]
          _ = ∑' v : View n, trafficOf n c e₀ v * 1 := by
                refine tsum_congr fun v => ?_
                have hA : ∑ e : E, A n v e = 1 :=
                  (tsum_eq_sum (f := fun e : E => A n v e)
                    fun e he => absurd (Finset.mem_univ e) he).symm.trans (A n v).tsum_coe
                rw [hA]
          _ = 1 := by simp [(trafficOf n c e₀).tsum_coe]
      rw [hsum_eq, mul_one]
  calc
    ∑' c : C n, routeDist n c *
        ((Fintype.card E : ℝ≥0∞)⁻¹ *
          ∑ e : E, ∑' v : View n, trafficOf n c e v * A n v e)
      ≤ ∑' c : C n, routeDist n c *
          ((Fintype.card E : ℝ≥0∞)⁻¹ +
            if corrEvent n c then (1 - (Fintype.card E : ℝ≥0∞)⁻¹) else 0) := by
          refine tsum_le_tsum fun c => by gcongr; exact hpt c
    _ = ∑' c : C n, (routeDist n c * (Fintype.card E : ℝ≥0∞)⁻¹ +
          routeDist n c * if corrEvent n c then (1 - (Fintype.card E : ℝ≥0∞)⁻¹) else 0) := by
          refine tsum_congr fun c => mul_add _ _ _
    _ = (∑' c : C n, routeDist n c * (Fintype.card E : ℝ≥0∞)⁻¹) +
          (∑' c : C n,
            routeDist n c * if corrEvent n c then (1 - (Fintype.card E : ℝ≥0∞)⁻¹) else 0) :=
          tsum_add
    _ = (Fintype.card E : ℝ≥0∞)⁻¹ +
          (1 - (Fintype.card E : ℝ≥0∞)⁻¹) *
            (routeDist n).toOuterMeasure {c | corrEvent n c} := by
          rw [ENNReal.tsum_mul_right, (routeDist n).tsum_coe, one_mul]
          congr 1
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun c => ?_
          by_cases hc : corrEvent n c
          · simp [hc, mul_comm]
          · simp [hc]

/-- Linkability advantage bound in `ℝ≥0` whenever uncorrelated routing states hide endpoint
identities. -/
theorem linkAdvantage_le_of_blind_outside_event
    {E : Type*} [Fintype E] [Nonempty E]
    {C View : ℕ → Type*}
    (routeDist : ∀ n, PMF (C n))
    (trafficOf : ∀ n, C n → E → PMF (View n))
    (corrEvent : ∀ n, C n → Prop)
    (hblind : ∀ n c, ¬ corrEvent n c → ∀ e₁ e₂ : E, trafficOf n c e₁ = trafficOf n c e₂)
    (A : ∀ n, View n → PMF E) (n : ℕ) :
    linkAdvantage (routedSessionTraffic routeDist trafficOf) A n ≤
      (1 - (Fintype.card E : ℝ≥0)⁻¹) *
        ((routeDist n).toOuterMeasure {c | corrEvent n c}).toNNReal := by
  rw [linkAdvantage_le_iff, ← ENNReal.coe_le_coe]
  have hcard : (Fintype.card E : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (routeDist n).toOuterMeasure {c | corrEvent n c} ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hle := linkSuccessProb_le_of_blind_outside_event routeDist trafficOf corrEvent hblind A n
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.coe_inv hcard, ENNReal.coe_natCast, ENNReal.coe_toNNReal htop] using hle

/-- **Multi-circuit onion protocol linkability bound** (connecting Proposition 1 to Definition 1,
`main.tex:822-895`): over `n` independent uniformly sampled ephemeral onion circuits, every
randomized adversary `A` links the session to its endpoint pair with probability at most
`1/|E| + (1 - 1/|E|) · f^(2n)`. -/
theorem onionProtocol_linkSuccessProb_le
    {R E : Type*} [Fintype R] [Nonempty R] [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (S : Finset R)
    (trafficOf : ∀ n, (Fin n → OnionCircuit R) → E → PMF (View n))
    (hblind : ∀ n cs, ¬ correlatesAllCircuits S cs →
      ∀ e₁ e₂ : E, trafficOf n cs e₁ = trafficOf n cs e₂)
    (A : ∀ n, View n → PMF E) (n : ℕ) :
    (linkSuccessProb (routedSessionTraffic (multiCircuitPMF R) trafficOf) A n : ℝ) ≤
      (Fintype.card E : ℝ)⁻¹ +
        (1 - (Fintype.card E : ℝ)⁻¹) * (surveillanceFraction S : ℝ) ^ (2 * n) := by
  have hnn := linkAdvantage_le_of_blind_outside_event (multiCircuitPMF R) trafficOf
    (fun _ cs => correlatesAllCircuits S cs) hblind A n
  rw [linkAdvantage_le_iff, multiCircuit_correlation_prob_ennreal, ← ENNReal.coe_pow,
    ENNReal.toNNReal_coe] at hnn
  have hinv_le : (Fintype.card E : ℝ≥0)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ≥0) ≤ (Fintype.card E : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := E)
    exact inv_le_one_of_one_le₀ h1
  have hreal : (linkSuccessProb (routedSessionTraffic (multiCircuitPMF R) trafficOf) A n : ℝ) ≤
      ((Fintype.card E : ℝ≥0)⁻¹ +
        (1 - (Fintype.card E : ℝ≥0)⁻¹) * surveillanceFraction S ^ (2 * n) : ℝ≥0) := by
    exact_mod_cast hnn
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hinv_le, NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_pow] using hreal

/-- Advantage bound for the multi-circuit onion protocol: `linkAdvantage ≤ f^(2n)`. -/
theorem onionProtocol_linkAdvantage_le
    {R E : Type*} [Fintype R] [Nonempty R] [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (S : Finset R)
    (trafficOf : ∀ n, (Fin n → OnionCircuit R) → E → PMF (View n))
    (hblind : ∀ n cs, ¬ correlatesAllCircuits S cs →
      ∀ e₁ e₂ : E, trafficOf n cs e₁ = trafficOf n cs e₂)
    (A : ∀ n, View n → PMF E) (n : ℕ) :
    linkAdvantage (routedSessionTraffic (multiCircuitPMF R) trafficOf) A n ≤
      surveillanceFraction S ^ (2 * n) := by
  have hnn := linkAdvantage_le_of_blind_outside_event (multiCircuitPMF R) trafficOf
    (fun _ cs => correlatesAllCircuits S cs) hblind A n
  rw [multiCircuit_correlation_prob_ennreal, ← ENNReal.coe_pow, ENNReal.toNNReal_coe] at hnn
  have hcoef : (1 - (Fintype.card E : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := tsub_le_self
  calc
    linkAdvantage (routedSessionTraffic (multiCircuitPMF R) trafficOf) A n
      ≤ (1 - (Fintype.card E : ℝ≥0)⁻¹) * surveillanceFraction S ^ (2 * n) := hnn
    _ ≤ 1 * surveillanceFraction S ^ (2 * n) := by gcongr
    _ = surveillanceFraction S ^ (2 * n) := one_mul _

/-- **Main Security Theorem (Definition 1 from Proposition 1, `main.tex:822-895`)**:
under the trust assumption `|S| < |R|` (`f < 1`, `main.tex:542-544`), any multi-circuit onion-routed
key-distribution protocol whose uncorrelated traffic leaks no endpoint identity achieves
`AnonymityPreservingReconstruction` against every randomized adversary `A`. -/
theorem onionProtocol_anonymityPreservingReconstruction
    {R E : Type*} [Fintype R] [Nonempty R] [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    {S : Finset R} (hlt : S.card < Fintype.card R)
    (trafficOf : ∀ n, (Fin n → OnionCircuit R) → E → PMF (View n))
    (hblind : ∀ n cs, ¬ correlatesAllCircuits S cs →
      ∀ e₁ e₂ : E, trafficOf n cs e₁ = trafficOf n cs e₂)
    (A : ∀ n, View n → PMF E) :
    AnonymityPreservingReconstruction
      (routedSessionTraffic (multiCircuitPMF R) trafficOf) A := by
  rw [anonymityPreservingReconstruction_iff]
  exact Cslib.Crypto.negligible_of_le
    (negligible_multiCircuit_bound ((surveillanceFraction_lt_one_iff S).mpr hlt))
    (onionProtocol_linkAdvantage_le S trafficOf hblind A)

/-! ### Canonical Observation Channel, Exact Tightness, and `f = 1` Sharpness -/

/-- Canonical observation kernel: given `n` circuits `cs` and true endpoint pair `e`, the adversary
sees the circuit configuration together with `some e` iff `correlatesAllCircuits S cs`, and `none`
otherwise. -/
noncomputable def onionTrafficOf {R E : Type*} (S : Finset R) (n : ℕ)
    (cs : Fin n → OnionCircuit R) (e : E) : PMF ((Fin n → OnionCircuit R) × Option E) := by
  classical
  exact PMF.pure (cs, if correlatesAllCircuits S cs then some e else none)

/-- Canonical multi-circuit onion session traffic distribution. -/
noncomputable def onionSessionTraffic {R E : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) (n : ℕ) (e : E) : PMF ((Fin n → OnionCircuit R) × Option E) :=
  routedSessionTraffic (multiCircuitPMF R) (onionTrafficOf S) n e

/-- The canonical observation kernel leaks no endpoint identity when not all circuits are
correlated. -/
theorem onionTrafficOf_blind {R E : Type*} (S : Finset R) (n : ℕ)
    (cs : Fin n → OnionCircuit R) (hnc : ¬ correlatesAllCircuits S cs) (e₁ e₂ : E) :
    onionTrafficOf S n cs e₁ = onionTrafficOf S n cs e₂ := by
  classical
  simp [onionTrafficOf, hnc]

/-- Bayes-optimal linking adversary for `onionSessionTraffic`: outputs `e` whenever all `n`
circuits were correlated (`some e`), and guesses uniformly from `E` otherwise (`none`). -/
noncomputable def optimalCorrelationAdversary {R E : Type*} [Fintype E] [Nonempty E]
    (n : ℕ) (v : (Fin n → OnionCircuit R) × Option E) : PMF E :=
  match v.2 with
  | some e => PMF.pure e
  | none => Cslib.Probability.PMF.uniformOfFintype E

/-- Exact tightness: the optimal adversary achieves the upper bound
`1/|E| + (1 - 1/|E|) · f^(2n)` with exact equality. -/
theorem onionSessionTraffic_optimal_linkSuccessProb
    {R E : Type*} [Fintype R] [Nonempty R] [Fintype E] [Nonempty E]
    (S : Finset R) (n : ℕ) :
    linkSuccessProb (onionSessionTraffic S) (optimalCorrelationAdversary (R := R) (E := E)) n =
      (Fintype.card E : ℝ≥0)⁻¹ +
        (1 - (Fintype.card E : ℝ≥0)⁻¹) * surveillanceFraction S ^ (2 * n) := by
  classical
  have hcard : (Fintype.card E : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv_le : (Fintype.card E : ℝ≥0∞)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ≥0∞) ≤ (Fintype.card E : ℝ≥0∞) := by exact_mod_cast Fintype.card_pos (α := E)
    exact ENNReal.inv_le_one.mpr h1
  rw [← ENNReal.coe_inj, ofNNReal_linkSuccessProb_eq_sum]
  have hinner : ∀ e : E,
      ∑' v : (Fin n → OnionCircuit R) × Option E,
        onionSessionTraffic S n e v * optimalCorrelationAdversary n v e =
      (Fintype.card E : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card E : ℝ≥0∞)⁻¹) *
          (multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs} := by
    intro e
    have hbind : ∀ v,
        onionSessionTraffic S n e v * optimalCorrelationAdversary n v e =
          ∑' cs, multiCircuitPMF R n cs *
            (onionTrafficOf S n cs e v * optimalCorrelationAdversary n v e) := by
      intro v
      simp only [onionSessionTraffic, routedSessionTraffic, PMF.bind_apply]
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun cs => by ring
    simp_rw [hbind]
    rw [tsum_comm]
    have hcs : ∀ cs : Fin n → OnionCircuit R,
        (∑' v : (Fin n → OnionCircuit R) × Option E,
          onionTrafficOf S n cs e v * optimalCorrelationAdversary n v e) =
        (Fintype.card E : ℝ≥0∞)⁻¹ +
          if correlatesAllCircuits S cs then (1 - (Fintype.card E : ℝ≥0∞)⁻¹) else 0 := by
      intro cs
      by_cases hc : correlatesAllCircuits S cs
      · have hpure : onionTrafficOf S n cs e = PMF.pure (cs, some e) := by
          simp [onionTrafficOf, hc]
        rw [hpure, tsum_eq_single (cs, some e)]
        · simp [optimalCorrelationAdversary, hc, add_tsub_cancel_of_le hinv_le]
        · intro v hv
          simp [PMF.pure_apply, hv]
      · have hpure : onionTrafficOf S n cs e = PMF.pure (cs, none) := by
          simp [onionTrafficOf, hc]
        rw [hpure, tsum_eq_single (cs, none)]
        · simp [optimalCorrelationAdversary, hc, Cslib.Probability.PMF.uniformOfFintype_apply]
        · intro v hv
          simp [PMF.pure_apply, hv]
    have hpull :
        (∑' cs : Fin n → OnionCircuit R,
          ∑' v : (Fin n → OnionCircuit R) × Option E,
            multiCircuitPMF R n cs *
              (onionTrafficOf S n cs e v * optimalCorrelationAdversary n v e)) =
        ∑' cs : Fin n → OnionCircuit R,
          multiCircuitPMF R n cs *
            ((Fintype.card E : ℝ≥0∞)⁻¹ +
              if correlatesAllCircuits S cs then (1 - (Fintype.card E : ℝ≥0∞)⁻¹) else 0) := by
      refine tsum_congr fun cs => ?_
      rw [ENNReal.tsum_mul_left, hcs cs]
    rw [hpull]
    calc
      ∑' cs, multiCircuitPMF R n cs *
          ((Fintype.card E : ℝ≥0∞)⁻¹ +
            if correlatesAllCircuits S cs then (1 - (Fintype.card E : ℝ≥0∞)⁻¹) else 0)
        = (∑' cs, multiCircuitPMF R n cs * (Fintype.card E : ℝ≥0∞)⁻¹) +
            (∑' cs, multiCircuitPMF R n cs *
              if correlatesAllCircuits S cs then (1 - (Fintype.card E : ℝ≥0∞)⁻¹) else 0) := by
            simp_rw [mul_add]
            exact tsum_add
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ +
            (1 - (Fintype.card E : ℝ≥0∞)⁻¹) *
              (multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs} := by
            rw [ENNReal.tsum_mul_right, (multiCircuitPMF R n).tsum_coe, one_mul]
            congr 1
            rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun cs => ?_
            by_cases hc : correlatesAllCircuits S cs <;> simp [hc, mul_comm]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul, multiCircuit_correlation_prob_ennreal]
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.coe_inv hcard, ENNReal.coe_natCast, ENNReal.coe_pow]

/-- Exact linkability advantage of the optimal adversary on `onionSessionTraffic`. -/
theorem onionSessionTraffic_optimal_linkAdvantage
    {R E : Type*} [Fintype R] [Nonempty R] [Fintype E] [Nonempty E]
    (S : Finset R) (n : ℕ) :
    linkAdvantage (onionSessionTraffic S) (optimalCorrelationAdversary (R := R) (E := E)) n =
      (1 - (Fintype.card E : ℝ≥0)⁻¹) * surveillanceFraction S ^ (2 * n) :=
  linkAdvantage_eq_of_linkSuccessProb_eq _ _ n (onionSessionTraffic_optimal_linkSuccessProb S n)

/-- The canonical multi-circuit onion traffic satisfies `AnonymityPreservingReconstruction` against
every adversary whenever `|S| < |R|`. -/
theorem onionSessionTraffic_anonymityPreservingReconstruction
    {R E : Type*} [Fintype R] [Nonempty R] [Fintype E] [Nonempty E]
    {S : Finset R} (hlt : S.card < Fintype.card R)
    (A : ∀ n, ((Fin n → OnionCircuit R) × Option E) → PMF E) :
    AnonymityPreservingReconstruction (onionSessionTraffic S) A :=
  onionProtocol_anonymityPreservingReconstruction hlt (onionTrafficOf S)
    (onionTrafficOf_blind S) A

/-- **Sharpness / necessity of `f < 1`**: when the adversary surveils every relay
(`S = Finset.univ`, so `f = 1`) and there are at least `2` candidate endpoint pairs,
`AnonymityPreservingReconstruction` fails against the optimal correlation adversary. -/
theorem not_anonymityPreservingReconstruction_of_full_surveillance
    {R E : Type*} [Fintype R] [Nonempty R] [Fintype E] [Nonempty E]
    (hE : 2 ≤ Fintype.card E) :
    ¬ AnonymityPreservingReconstruction (onionSessionTraffic (R := R) (E := E) Finset.univ)
      (optimalCorrelationAdversary (R := R) (E := E)) := by
  rw [anonymityPreservingReconstruction_iff]
  have hadv :
      linkAdvantage (onionSessionTraffic (R := R) (E := E) Finset.univ)
        (optimalCorrelationAdversary (R := R) (E := E)) =
      fun _ => (1 - (Fintype.card E : ℝ≥0)⁻¹) := by
    funext n
    rw [onionSessionTraffic_optimal_linkAdvantage, surveillanceFraction_univ, one_pow, mul_one]
  rw [hadv]
  have hc : (1 - (Fintype.card E : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := by
    have h2 : (2 : ℝ≥0) ≤ (Fintype.card E : ℝ≥0) := by exact_mod_cast hE
    have hlt : (Fintype.card E : ℝ≥0)⁻¹ < 1 := by
      have h1 : (1 : ℝ≥0) < (Fintype.card E : ℝ≥0) := lt_of_lt_of_le one_lt_two h2
      exact inv_lt_one_of_one_lt₀ h1
    exact ne_of_gt (tsub_pos_of_lt hlt)
  exact Cslib.Crypto.not_negligible_const hc

/-! ### Section 8 Caveat 1: Guard Reuse (`main.tex:1087-1093`) -/

/-- Multi-circuit distribution with a single pinned client-side guard reused across all `n`
circuits, while all other hops (including each circuit's service-side guard) are sampled
independently and uniformly (`main.tex:1087-1093`). -/
noncomputable def pinnedGuardMultiCircuitPMF (R : Type*) [Fintype R] [Nonempty R] (n : ℕ) :
    PMF (Fin n → OnionCircuit R) :=
  (Cslib.Probability.PMF.uniformOfFintype R).bind fun g =>
    (multiCircuitPMF R n).map fun cs i =>
      { cs i with clientHalf := { (cs i).clientHalf with guard := g } }

/-- Multi-circuit distribution conditioned on a fixed client-side guard `g` reused across all `n`
circuits (`main.tex:1091-1093`). -/
noncomputable def fixedGuardMultiCircuitPMF {R : Type*} [Fintype R] [Nonempty R] (g : R) (n : ℕ) :
    PMF (Fin n → OnionCircuit R) :=
  (multiCircuitPMF R n).map fun cs i =>
    { cs i with clientHalf := { (cs i).clientHalf with guard := g } }

private theorem singleCircuit_serviceGuard_prob_ennreal {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) :
    (uniformCircuitPMF R).toOuterMeasure {c | c.serviceHalf.guard ∈ S} =
      (surveillanceFraction S : ℝ≥0∞) := by
  classical
  have hpeq : uniformCircuitPMF R = Cslib.Probability.PMF.uniformOfFintype (OnionCircuit R) := by
    ext c
    rw [uniformCircuitPMF_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [hpeq, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  let e : {c : OnionCircuit R // c.serviceHalf.guard ∈ S} ≃ (S × R × R × R × R × R) :=
    { toFun := fun ⟨c, hc⟩ =>
        (⟨c.serviceHalf.guard, hc⟩, c.clientHalf.guard, c.clientHalf.middle,
          c.clientHalf.endpoint, c.serviceHalf.middle, c.serviceHalf.endpoint)
      invFun := fun ⟨sg, cg, cm, ce, sm, se⟩ =>
        ⟨⟨⟨cg, cm, ce⟩, ⟨sg.1, sm, se⟩⟩, sg.2⟩
      left_inv := fun ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, _, _, _, _⟩ => rfl }
  have hcard :
      (Finset.univ.filter fun c : OnionCircuit R => c ∈ {c | c.serviceHalf.guard ∈ S}).card =
        S.card * Fintype.card R ^ 5 := by
    have hsub :
        (Finset.univ.filter fun c : OnionCircuit R => c ∈ {c | c.serviceHalf.guard ∈ S}).card =
          Fintype.card {c : OnionCircuit R // c.serviceHalf.guard ∈ S} := by
      rw [Fintype.card_subtype]
      rfl
    rw [hsub, Fintype.card_congr e]
    simp only [Fintype.card_prod, Fintype.card_coe]
    ring
  have hcardR : (Fintype.card R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardR_top : (Fintype.card R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow5 : (Fintype.card R : ℝ≥0∞) ^ 5 ≠ 0 := pow_ne_zero 5 hcardR
  have hpow5_top : (Fintype.card R : ℝ≥0∞) ^ 5 ≠ ⊤ := ENNReal.pow_ne_top hcardR_top
  rw [hcard, card_onionCircuit, ofNNReal_surveillanceFraction]
  push_cast
  rw [div_eq_mul_inv, show (6 : ℕ) = 1 + 5 by rfl, pow_add, pow_one,
    ENNReal.mul_inv (Or.inl hcardR) (Or.inl hcardR_top)]
  calc
    (S.card : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞) ^ 5 *
        ((Fintype.card R : ℝ≥0∞)⁻¹ * ((Fintype.card R : ℝ≥0∞) ^ 5)⁻¹)
      = (S.card : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ *
          ((Fintype.card R : ℝ≥0∞) ^ 5 * ((Fintype.card R : ℝ≥0∞) ^ 5)⁻¹) := by ring
    _ = (S.card : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hpow5 hpow5_top, mul_one]

/-- Conditioned on a fixed surveilled client-side guard `g ∈ S` reused across all `n` circuits,
the probability of correlating all `n` circuits is `fⁿ` (`main.tex:1091-1093`). -/
theorem pinnedGuard_given_surveilled_prob_ennreal {R : Type*} [Fintype R] [Nonempty R]
    {S : Finset R} {g : R} (hg : g ∈ S) (n : ℕ) :
    (fixedGuardMultiCircuitPMF g n).toOuterMeasure {cs | correlatesAllCircuits S cs} =
      (surveillanceFraction S : ℝ≥0∞) ^ n := by
  rw [fixedGuardMultiCircuitPMF, PMF.toOuterMeasure_map_apply]
  have hpre :
      (fun cs : Fin n → OnionCircuit R => fun i =>
        { cs i with clientHalf := { (cs i).clientHalf with guard := g } }) ⁻¹'
          {cs | correlatesAllCircuits S cs} =
        {cs : Fin n → OnionCircuit R | ∀ i, cs i ∈ {c | c.serviceHalf.guard ∈ S}} := by
    ext cs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, correlatesAllCircuits_iff, correlatesGuards_iff]
    constructor
    · intro h i
      exact (h i).2
    · intro h i
      exact ⟨hg, h i⟩
  rw [hpre, multiCircuitPMF_eq_iid, toOuterMeasure_iid_forall,
    singleCircuit_serviceGuard_prob_ennreal]

/-- Real-valued conditional correlation probability `fⁿ` when the pinned guard is surveilled. -/
theorem pinnedGuard_given_surveilled_prob {R : Type*} [Fintype R] [Nonempty R]
    {S : Finset R} {g : R} (hg : g ∈ S) (n : ℕ) :
    ((fixedGuardMultiCircuitPMF g n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal =
      (surveillanceFraction S : ℝ) ^ n := by
  rw [pinnedGuard_given_surveilled_prob_ennreal hg n, ENNReal.toReal_pow, ENNReal.coe_toReal]

/-- Under a single pinned client-side guard drawn once from `R` and reused across `n ≥ 1` circuits,
the all-circuits correlation probability is `f^(n + 1)` (`main.tex:1087-1093`). -/
theorem pinnedGuard_correlation_prob_ennreal {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) {n : ℕ} (hn : 0 < n) :
    (pinnedGuardMultiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs} =
      (surveillanceFraction S : ℝ≥0∞) ^ (n + 1) := by
  classical
  rw [pinnedGuardMultiCircuitPMF, PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ g : R,
      ((multiCircuitPMF R n).map fun cs i =>
        { cs i with clientHalf := { (cs i).clientHalf with guard := g } }).toOuterMeasure
          {cs | correlatesAllCircuits S cs} =
        if g ∈ S then (surveillanceFraction S : ℝ≥0∞) ^ n else 0 := by
    intro g
    by_cases hg : g ∈ S
    · simp only [hg, ↓reduceIte]
      exact pinnedGuard_given_surveilled_prob_ennreal hg n
    · simp only [hg, ↓reduceIte]
      rw [PMF.toOuterMeasure_map_apply]
      have hpre :
          (fun cs : Fin n → OnionCircuit R => fun i =>
            { cs i with clientHalf := { (cs i).clientHalf with guard := g } }) ⁻¹'
              {cs | correlatesAllCircuits S cs} = ∅ := by
        ext cs
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          correlatesAllCircuits_iff, correlatesGuards_iff]
        intro h
        exact hg (h ⟨0, hn⟩).1
      rw [hpre, MeasureTheory.measure_empty]
  simp_rw [hterm, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [tsum_fintype, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul,
    ofNNReal_surveillanceFraction, div_eq_mul_inv, pow_succ']
  ring

/-- Real-valued pinned-guard correlation probability `f^(n + 1)` for `n ≥ 1`. -/
theorem pinnedGuard_correlation_prob {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) {n : ℕ} (hn : 0 < n) :
    ((pinnedGuardMultiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal =
      (surveillanceFraction S : ℝ) ^ (n + 1) := by
  rw [pinnedGuard_correlation_prob_ennreal S hn, ENNReal.toReal_pow, ENNReal.coe_toReal]

/-- **Section 8 guard-reuse comparison (`main.tex:1090-1093`)**: whenever `0 < |S| < |R|` and
`n ≥ 2`, reusing a pinned client guard makes the all-circuits correlation probability strictly
larger than the independent bound `f^(2n)`. -/
theorem pinnedGuard_gt_independent {R : Type*} [Fintype R] [Nonempty R]
    {S : Finset R} (hpos : S.Nonempty) (hlt : S.card < Fintype.card R)
    {n : ℕ} (hn : 2 ≤ n) :
    ((multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal <
      ((pinnedGuardMultiCircuitPMF R n).toOuterMeasure
        {cs | correlatesAllCircuits S cs}).toReal := by
  rw [multiCircuit_correlation_prob, pinnedGuard_correlation_prob S (by omega)]
  have hf0 : (0 : ℝ) < (surveillanceFraction S : ℝ) := by
    exact_mod_cast (surveillanceFraction_pos_iff S).mpr hpos
  have hf1 : (surveillanceFraction S : ℝ) < 1 := by
    exact_mod_cast (surveillanceFraction_lt_one_iff S).mpr hlt
  exact pow_lt_pow_right_of_lt_one₀ hf0 hf1 (by omega)

/-- Single-side pinned guard reuse still yields negligible decay `f^(n + 1)` (at half the exponent
rate) whenever `|S| < |R|`. -/
theorem pinnedGuard_still_negligible {R : Type*} [Fintype R] [Nonempty R]
    {S : Finset R} (hlt : S.card < Fintype.card R) :
    Cslib.Crypto.Negligible (fun n : ℕ => surveillanceFraction S ^ (n + 1)) :=
  (Cslib.Crypto.negligible_geometric ((surveillanceFraction_lt_one_iff S).mpr hlt)).shift 1

/-- Multi-circuit distribution when BOTH the client-side guard and the service-side guard are
pinned across all `n` circuits. -/
noncomputable def doublyPinnedMultiCircuitPMF (R : Type*) [Fintype R] [Nonempty R] (n : ℕ) :
    PMF (Fin n → OnionCircuit R) :=
  (Cslib.Probability.PMF.uniformOfFintype R).bind fun gc =>
    (Cslib.Probability.PMF.uniformOfFintype R).bind fun gs =>
      (multiCircuitPMF R n).map fun cs i =>
        { clientHalf := { (cs i).clientHalf with guard := gc }
          serviceHalf := { (cs i).serviceHalf with guard := gs } }

/-- When both guards are pinned across `n ≥ 1` circuits, correlation probability stays constant at
`f²` regardless of `n`. -/
theorem doublyPinned_correlation_prob_ennreal {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) {n : ℕ} (hn : 0 < n) :
    (doublyPinnedMultiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs} =
      (surveillanceFraction S : ℝ≥0∞) ^ 2 := by
  classical
  rw [doublyPinnedMultiCircuitPMF, PMF.toOuterMeasure_bind_apply]
  have hinner : ∀ gc gs : R,
      ((multiCircuitPMF R n).map fun cs i =>
        ({ clientHalf := { (cs i).clientHalf with guard := gc }
           serviceHalf := { (cs i).serviceHalf with guard := gs } } :
          OnionCircuit R)).toOuterMeasure {cs | correlatesAllCircuits S cs} =
        if gc ∈ S ∧ gs ∈ S then 1 else 0 := by
    intro gc gs
    rw [PMF.toOuterMeasure_map_apply]
    by_cases h : gc ∈ S ∧ gs ∈ S
    · have huniv :
          (fun cs : Fin n → OnionCircuit R => fun i =>
            ({ clientHalf := { (cs i).clientHalf with guard := gc }
               serviceHalf := { (cs i).serviceHalf with guard := gs } } : OnionCircuit R)) ⁻¹'
            {cs | correlatesAllCircuits S cs} = Set.univ := by
        ext cs
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
          correlatesAllCircuits_iff, correlatesGuards_iff]
        intro _
        exact h
      simp only [huniv, h, PMF.toOuterMeasure_apply, Set.indicator_univ]
      exact (multiCircuitPMF R n).tsum_coe
    · have hempty :
          (fun cs : Fin n → OnionCircuit R => fun i =>
            ({ clientHalf := { (cs i).clientHalf with guard := gc }
               serviceHalf := { (cs i).serviceHalf with guard := gs } } : OnionCircuit R)) ⁻¹'
            {cs | correlatesAllCircuits S cs} = ∅ := by
        ext cs
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          correlatesAllCircuits_iff, correlatesGuards_iff]
        intro hall
        exact h (hall ⟨0, hn⟩)
      simp only [hempty, h, ↓reduceIte, MeasureTheory.measure_empty]
  simp_rw [PMF.toOuterMeasure_bind_apply, hinner, Cslib.Probability.PMF.uniformOfFintype_apply,
    tsum_fintype]
  have hsum : ∀ gc : R,
      (∑ gs : R, (Fintype.card R : ℝ≥0∞)⁻¹ * (if gc ∈ S ∧ gs ∈ S then (1 : ℝ≥0∞) else 0)) =
        if gc ∈ S then (surveillanceFraction S : ℝ≥0∞) else 0 := by
    intro gc
    by_cases hgc : gc ∈ S
    · simp only [hgc, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_mem_eq_inter,
        Finset.univ_inter, nsmul_eq_mul, ofNNReal_surveillanceFraction, div_eq_mul_inv]
    · simp [hgc]
  simp_rw [hsum]
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, ofNNReal_surveillanceFraction,
    div_eq_mul_inv, sq]
  ring

/-- Doubly-pinned guards break negligibility whenever `S` is nonempty. -/
theorem doublyPinned_not_negligible {R : Type*} [Fintype R] [Nonempty R]
    {S : Finset R} (hpos : S.Nonempty) :
    ¬ Cslib.Crypto.Negligible
      (fun n : ℕ =>
        ((doublyPinnedMultiCircuitPMF R (n + 1)).toOuterMeasure
          {cs | correlatesAllCircuits S cs}).toNNReal) := by
  have hfn :
      (fun n : ℕ =>
        ((doublyPinnedMultiCircuitPMF R (n + 1)).toOuterMeasure
          {cs | correlatesAllCircuits S cs}).toNNReal) =
      fun _ => surveillanceFraction S ^ 2 := by
    funext n
    rw [doublyPinned_correlation_prob_ennreal S (Nat.succ_pos n), ← ENNReal.coe_pow,
      ENNReal.toNNReal_coe]
  rw [hfn]
  have hne : surveillanceFraction S ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (ne_of_gt ((surveillanceFraction_pos_iff S).mpr hpos))
  exact Cslib.Crypto.not_negligible_const hne

/-! ### Section 8 Caveat 2: Bandwidth-Weighted Relay Sampling (`main.tex:1094-1099`) -/

/-- Bandwidth-weighted surveilled fraction `f_w = (∑_{r ∈ S} w(r)) / (∑_{r ∈ R} w(r))`
(`main.tex:1094-1099`). -/
noncomputable def weightedSurveillanceFraction {R : Type*} [Fintype R]
    (w : R → ℝ≥0) (S : Finset R) : ℝ≥0 :=
  (∑ r ∈ S, w r) / (∑ r : R, w r)

/-- Bandwidth-weighted relay distribution `Pr[r] = w(r) / ∑_x w(x)` (`main.tex:1094-1099`). -/
noncomputable def bandwidthRelayPMF {R : Type*} [Fintype R]
    (w : R → ℝ≥0) (hw : 0 < ∑ r : R, w r) : PMF R :=
  PMF.ofFintype (fun r => ((w r / ∑ x : R, w x : ℝ≥0) : ℝ≥0∞)) (by
    have hsum : ∑ r : R, (w r / ∑ x : R, w x : ℝ≥0) = 1 := by
      rw [← Finset.sum_div, div_self (ne_of_gt hw)]
    exact_mod_cast hsum)

/-- Single 6-hop circuit drawn with all six relays independently sampled from `bandwidthRelayPMF`.
-/
noncomputable def bandwidthCircuitPMF {R : Type*} [Fintype R]
    (w : R → ℝ≥0) (hw : 0 < ∑ r : R, w r) : PMF (OnionCircuit R) :=
  (bandwidthRelayPMF w hw).bind fun cg =>
    (bandwidthRelayPMF w hw).bind fun cm =>
      (bandwidthRelayPMF w hw).bind fun ce =>
        (bandwidthRelayPMF w hw).bind fun sg =>
          (bandwidthRelayPMF w hw).bind fun sm =>
            (bandwidthRelayPMF w hw).map fun se =>
              ⟨⟨cg, cm, ce⟩, ⟨sg, sm, se⟩⟩

/-- `n` independent ephemeral onion circuits sampled under bandwidth-weighted relay selection. -/
noncomputable def bandwidthMultiCircuitPMF {R : Type*} [Fintype R]
    (w : R → ℝ≥0) (hw : 0 < ∑ r : R, w r) (n : ℕ) : PMF (Fin n → OnionCircuit R) :=
  Cslib.Probability.PMF.iid (bandwidthCircuitPMF w hw) n

private theorem bandwidthRelayPMF_mem_prob {R : Type*} [Fintype R]
    (w : R → ℝ≥0) (hw : 0 < ∑ r : R, w r) (S : Finset R) :
    (bandwidthRelayPMF w hw).toOuterMeasure {r | r ∈ S} =
      (weightedSurveillanceFraction w S : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  have hsum :
      (∑ r : R, Set.indicator {x : R | x ∈ S} (bandwidthRelayPMF w hw) r) =
        ∑ r ∈ S, ((w r / ∑ x : R, w x : ℝ≥0) : ℝ≥0∞) := by
    have hcongr :
        (∑ r : R, Set.indicator {x : R | x ∈ S} (bandwidthRelayPMF w hw) r) =
          ∑ r : R, if r ∈ S then ((w r / ∑ x : R, w x : ℝ≥0) : ℝ≥0∞) else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, bandwidthRelayPMF, PMF.ofFintype_apply]
    rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hnn : ∑ r ∈ S, (w r / ∑ x : R, w x : ℝ≥0) = weightedSurveillanceFraction w S := by
    rw [← Finset.sum_div, weightedSurveillanceFraction]
  rw [hsum]
  exact_mod_cast hnn

/-- Under independent bandwidth-weighted relay selection, a single circuit is correlated with
probability `f_w²` (`main.tex:1094-1099`). -/
theorem bandwidthSingleCircuit_correlation_prob_ennreal {R : Type*} [Fintype R]
    (w : R → ℝ≥0) (hw : 0 < ∑ r : R, w r) (S : Finset R) :
    (bandwidthCircuitPMF w hw).toOuterMeasure {c | correlatesGuards S c} =
      (weightedSurveillanceFraction w S : ℝ≥0∞) ^ 2 := by
  classical
  have hrel := bandwidthRelayPMF_mem_prob w hw S
  have hrel_sum : (∑' r : R, bandwidthRelayPMF w hw r * if r ∈ S then (1 : ℝ≥0∞) else 0) =
      (weightedSurveillanceFraction w S : ℝ≥0∞) := by
    rw [← hrel, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ S <;> simp [hr]
  rw [bandwidthCircuitPMF]
  simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  have hse : ∀ cg cm ce sg sm : R,
      (bandwidthRelayPMF w hw).toOuterMeasure
          ((fun se : R => ({ clientHalf := ⟨cg, cm, ce⟩, serviceHalf := ⟨sg, sm, se⟩ } :
            OnionCircuit R)) ⁻¹' {c | correlatesGuards S c}) =
        if cg ∈ S ∧ sg ∈ S then 1 else 0 := by
    intro cg cm ce sg sm
    by_cases h : cg ∈ S ∧ sg ∈ S
    · have huniv :
          ((fun se : R => ({ clientHalf := ⟨cg, cm, ce⟩, serviceHalf := ⟨sg, sm, se⟩ } :
            OnionCircuit R)) ⁻¹' {c | correlatesGuards S c}) = Set.univ := by
        ext se
        simp [correlatesGuards_iff, h]
      simp only [huniv, h, PMF.toOuterMeasure_apply, Set.indicator_univ]
      exact (bandwidthRelayPMF w hw).tsum_coe
    · have hempty :
          ((fun se : R => ({ clientHalf := ⟨cg, cm, ce⟩, serviceHalf := ⟨sg, sm, se⟩ } :
            OnionCircuit R)) ⁻¹' {c | correlatesGuards S c}) = ∅ := by
        ext se
        simp [correlatesGuards_iff, h]
      simp only [hempty, h, ↓reduceIte, MeasureTheory.measure_empty]
  simp_rw [hse, ENNReal.tsum_mul_right, (bandwidthRelayPMF w hw).tsum_coe, one_mul]
  have hsg : ∀ cg : R,
      (∑' sg : R, bandwidthRelayPMF w hw sg * if cg ∈ S ∧ sg ∈ S then (1 : ℝ≥0∞) else 0) =
        (if cg ∈ S then (1 : ℝ≥0∞) else 0) * (weightedSurveillanceFraction w S : ℝ≥0∞) := by
    intro cg
    by_cases hcg : cg ∈ S
    · simp only [hcg, true_and, ↓reduceIte, one_mul]
      exact hrel_sum
    · simp [hcg]
  simp_rw [hsg]
  calc
    ∑' cg : R, bandwidthRelayPMF w hw cg *
        ((if cg ∈ S then (1 : ℝ≥0∞) else 0) * (weightedSurveillanceFraction w S : ℝ≥0∞))
      = (∑' cg : R, bandwidthRelayPMF w hw cg * if cg ∈ S then (1 : ℝ≥0∞) else 0) *
          (weightedSurveillanceFraction w S : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun cg => by ring
    _ = (weightedSurveillanceFraction w S : ℝ≥0∞) * (weightedSurveillanceFraction w S : ℝ≥0∞) := by
          rw [hrel_sum]
    _ = (weightedSurveillanceFraction w S : ℝ≥0∞) ^ 2 := (sq _).symm

/-- Real-valued single-circuit correlation probability `f_w²` under bandwidth-weighted sampling. -/
theorem bandwidthSingleCircuit_correlation_prob {R : Type*} [Fintype R]
    (w : R → ℝ≥0) (hw : 0 < ∑ r : R, w r) (S : Finset R) :
    ((bandwidthCircuitPMF w hw).toOuterMeasure {c | correlatesGuards S c}).toReal =
      (weightedSurveillanceFraction w S : ℝ) ^ 2 := by
  rw [bandwidthSingleCircuit_correlation_prob_ennreal, ENNReal.toReal_pow, ENNReal.coe_toReal]

/-- Under `n` independent bandwidth-weighted circuits, correlating all `n` circuits has exact
probability `f_w^(2n)` (`main.tex:1094-1099`). -/
theorem bandwidthMultiCircuit_correlation_prob {R : Type*} [Fintype R]
    (w : R → ℝ≥0) (hw : 0 < ∑ r : R, w r) (S : Finset R) (n : ℕ) :
    ((bandwidthMultiCircuitPMF w hw n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal =
      (weightedSurveillanceFraction w S : ℝ) ^ (2 * n) := by
  have hev : {cs : Fin n → OnionCircuit R | correlatesAllCircuits S cs} =
      {cs : Fin n → OnionCircuit R | ∀ i, cs i ∈ {c | correlatesGuards S c}} := by
    ext cs
    exact correlatesAllCircuits_iff S cs
  rw [hev, bandwidthMultiCircuitPMF, toOuterMeasure_iid_forall,
    bandwidthSingleCircuit_correlation_prob_ennreal, ← pow_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal]

/-- **Section 8 bandwidth-weighting caveat (`main.tex:1094-1099`)**: whenever surveilled relays
have strictly greater average bandwidth than the overall consensus average
(`|S| · ∑_{r ∈ R} w(r) < |R| · ∑_{r ∈ S} w(r)`), the bandwidth-weighted correlation probability
is strictly higher than the uniform-sampling bound `f^(2n)` for every `n ≥ 1`. -/
theorem bandwidthBias_increases_correlation {R : Type*} [Fintype R] [Nonempty R]
    (w : R → ℝ≥0) (hw : 0 < ∑ r : R, w r) (S : Finset R)
    (hbias : (S.card : ℝ≥0) * (∑ r : R, w r) < (Fintype.card R : ℝ≥0) * (∑ r ∈ S, w r))
    {n : ℕ} (hn : 0 < n) :
    ((multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal <
      ((bandwidthMultiCircuitPMF w hw n).toOuterMeasure
        {cs | correlatesAllCircuits S cs}).toReal := by
  rw [multiCircuit_correlation_prob, bandwidthMultiCircuit_correlation_prob]
  have hRpos : (0 : ℝ≥0) < (Fintype.card R : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := R)
  have hflt : surveillanceFraction S < weightedSurveillanceFraction w S := by
    rw [weightedSurveillanceFraction, lt_div_iff₀ hw]
    have hmul : surveillanceFraction S * (∑ r : R, w r) * (Fintype.card R : ℝ≥0) <
        (∑ r ∈ S, w r) * (Fintype.card R : ℝ≥0) := by
      calc
        surveillanceFraction S * (∑ r : R, w r) * (Fintype.card R : ℝ≥0)
          = (surveillanceFraction S * (Fintype.card R : ℝ≥0)) * (∑ r : R, w r) := by ring
        _ = (S.card : ℝ≥0) * (∑ r : R, w r) := by rw [surveillanceFraction_mul_card]
        _ < (Fintype.card R : ℝ≥0) * (∑ r ∈ S, w r) := hbias
        _ = (∑ r ∈ S, w r) * (Fintype.card R : ℝ≥0) := mul_comm _ _
    exact lt_of_mul_lt_mul_right hmul zero_le
  have hfltR : (surveillanceFraction S : ℝ) < (weightedSurveillanceFraction w S : ℝ) := by
    exact_mod_cast hflt
  exact pow_lt_pow_left₀ hfltR (surveillanceFraction S).coe_nonneg (by omega)

end Papers.arxiv_2605_21349
