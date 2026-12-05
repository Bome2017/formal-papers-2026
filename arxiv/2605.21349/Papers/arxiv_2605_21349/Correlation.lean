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
public import CslibFrontier.Probability.IID
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_21349.Defs
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Circuit and Multi-Circuit Correlation Bounds (Sections 6.2–6.3)

Formalizes Equation (1), Equation (2),
and Proposition 1 from Tushin Mallick, Ashish Kundu, and Ramana Kompella,
*Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions* (`arXiv:2605.21349`),
together with without-replacement guard sampling, measure-theoretic independence and sequential
conditional bounds, geometric decay, negligibility in `n`, and the concrete `f = 0.05, n = 10`
benchmark (`main.tex:840-906`).

## Main results

* `Papers.arxiv_2605_21349.singleCircuit_correlation_prob`: Equation (1),
  `Pr[corr₁] = f²` under independent uniform relay sampling (`main.tex:851-854`).
* `Papers.arxiv_2605_21349.singleHalf_correlation_prob`, `bothHalves_correlation_prob`,
  `bothHalves_correlation_prob_le`: single 3-hop half correlation (`= f²`) and simultaneous
  two-half correlation (`= f⁴ ≤ f²`, `main.tex:856-862`).
* `Papers.arxiv_2605_21349.distinctGuards_correlation_prob`,
  `distinctGuards_correlation_prob_le`: sampling two distinct guard relays without replacement
  satisfies `a(a - 1) / (P(P - 1)) ≤ f²`.
* `Papers.arxiv_2605_21349.multiCircuit_correlation_prob`,
  `multiCircuit_correlation_prob_eq_pow_single`: Equation (2) and Proposition 1 in the concrete
  Tor `PMF.iid` model, `Pr[corr₁..ₙ] = (Pr[corr₁])ⁿ = f^(2n)`
  (`main.tex:882-895`).
* `Papers.arxiv_2605_21349.multiCircuit_correlation_prob_le_of_piFin`: Proposition 1 for
  independent heterogeneous per-circuit distributions via `Cslib.Probability.PMF.piFin`.
* `Papers.arxiv_2605_21349.measure_iInter_correlation_le`,
  `measure_iInter_le_pow_of_cond_le`: general measure-theoretic Proposition 1 under
  `ProbabilityTheory.iIndepSet` and under sequential conditional bounds (approximate independence).
* `Papers.arxiv_2605_21349.negligible_multiCircuit_bound`,
  `negligible_multiCircuit_correlation`: geometric decay is negligible in `n` whenever `f < 1`
  (`Cslib.Crypto.Negligible`).
* `Papers.arxiv_2605_21349.numerical_example_five_percent_ten_circuits`: for `f = 0.05` and
  `n = 10`, `f^(2n) < 10⁻²⁶` (`main.tex:897-900`).
-/

public section

namespace Papers.arxiv_2605_21349

open scoped NNReal ENNReal

/-! ### Cardinalities and Single-Circuit Correlation (Equation 1, `main.tex:840-862`) -/

/-- A 3-hop circuit half over consensus `R` has cardinality `|R|³`. -/
theorem card_threeHopHalf (R : Type*) [Fintype R] :
    Fintype.card (ThreeHopHalf R) = Fintype.card R ^ 3 := by
  rw [Fintype.card_congr (ThreeHopHalf.equivProd R), Fintype.card_prod, Fintype.card_prod]
  ring

/-- A 6-hop onion-service circuit over consensus `R` has cardinality `|R|⁶`. -/
theorem card_onionCircuit (R : Type*) [Fintype R] :
    Fintype.card (OnionCircuit R) = Fintype.card R ^ 6 := by
  rw [Fintype.card_congr (OnionCircuit.equivProd R), Fintype.card_prod, card_threeHopHalf]
  ring

private theorem card_filter_correlatesHalf {R : Type*} [Fintype R] [DecidableEq R]
    (S : Finset R) :
    (Finset.univ.filter fun h : ThreeHopHalf R => correlatesHalf S h).card =
      S.card ^ 2 * Fintype.card R := by
  let e : {h : ThreeHopHalf R // correlatesHalf S h} ≃ (S × R × S) :=
    { toFun := fun ⟨h, hh⟩ =>
        let h' := (correlatesHalf_iff S h).mp hh
        (⟨h.guard, h'.1⟩, h.middle, ⟨h.endpoint, h'.2⟩)
      invFun := fun ⟨g, m, t⟩ =>
        ⟨⟨g.1, m, t.1⟩, (correlatesHalf_iff S ⟨g.1, m, t.1⟩).mpr ⟨g.2, t.2⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, ⟨_, _⟩⟩ => rfl }
  have hcard :
      (Finset.univ.filter fun h : ThreeHopHalf R => correlatesHalf S h).card =
        Fintype.card {h : ThreeHopHalf R // correlatesHalf S h} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe]
  ring

private theorem card_filter_correlatesGuards {R : Type*} [Fintype R] [DecidableEq R]
    (S : Finset R) :
    (Finset.univ.filter fun c : OnionCircuit R => correlatesGuards S c).card =
      S.card ^ 2 * Fintype.card R ^ 4 := by
  let e : {c : OnionCircuit R // correlatesGuards S c} ≃
      (S × S × R × R × R × R) :=
    { toFun := fun ⟨c, hc⟩ =>
        let h' := (correlatesGuards_iff S c).mp hc
        (⟨c.clientHalf.guard, h'.1⟩, ⟨c.serviceHalf.guard, h'.2⟩,
          c.clientHalf.middle, c.clientHalf.endpoint,
          c.serviceHalf.middle, c.serviceHalf.endpoint)
      invFun := fun ⟨cg, sg, cm, ce, sm, se⟩ =>
        ⟨⟨⟨cg.1, cm, ce⟩, ⟨sg.1, sm, se⟩⟩,
          (correlatesGuards_iff S ⟨⟨cg.1, cm, ce⟩, ⟨sg.1, sm, se⟩⟩).mpr ⟨cg.2, sg.2⟩⟩
      left_inv := fun ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _, _, _, _⟩ => rfl }
  have hcard :
      (Finset.univ.filter fun c : OnionCircuit R => correlatesGuards S c).card =
        Fintype.card {c : OnionCircuit R // correlatesGuards S c} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_coe]
  ring

private theorem card_filter_correlatesBothHalves {R : Type*} [Fintype R] [DecidableEq R]
    (S : Finset R) :
    (Finset.univ.filter fun c : OnionCircuit R => correlatesBothHalves S c).card =
      S.card ^ 4 * Fintype.card R ^ 2 := by
  let e : {c : OnionCircuit R // correlatesBothHalves S c} ≃
      (S × S × S × S × R × R) :=
    { toFun := fun ⟨c, hc⟩ =>
        let h' := (correlatesBothHalves_iff S c).mp hc
        let hc1 := (correlatesHalf_iff S c.clientHalf).mp h'.1
        let hc2 := (correlatesHalf_iff S c.serviceHalf).mp h'.2
        (⟨c.clientHalf.guard, hc1.1⟩, ⟨c.clientHalf.endpoint, hc1.2⟩,
          ⟨c.serviceHalf.guard, hc2.1⟩, ⟨c.serviceHalf.endpoint, hc2.2⟩,
          c.clientHalf.middle, c.serviceHalf.middle)
      invFun := fun ⟨cg, ce, sg, se, cm, sm⟩ =>
        ⟨⟨⟨cg.1, cm, ce.1⟩, ⟨sg.1, sm, se.1⟩⟩,
          (correlatesBothHalves_iff S _).mpr
            ⟨(correlatesHalf_iff S _).mpr ⟨cg.2, ce.2⟩,
              (correlatesHalf_iff S _).mpr ⟨sg.2, se.2⟩⟩⟩
      left_inv := fun ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ => rfl }
  have hcard :
      (Finset.univ.filter fun c : OnionCircuit R => correlatesBothHalves S c).card =
        Fintype.card {c : OnionCircuit R // correlatesBothHalves S c} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_coe]
  ring

private theorem toOuterMeasure_uniform_eq {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF α) (hp : ∀ a, p a = (Fintype.card α : ℝ≥0∞)⁻¹)
    (P : α → Prop) [DecidablePred P] :
    p.toOuterMeasure {a | P a} =
      (Finset.univ.filter P).card * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have hpeq : p = Cslib.Probability.PMF.uniformOfFintype α := by
    ext a
    rw [hp a, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [hpeq, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  rfl

/-- **Equation (1) (`\label{eq:single-circuit}`, `main.tex:851-854`)** in `ℝ≥0∞`:
under independent uniform relay sampling from `R`, the adversary observes both the client-side
and service-side guard relays with exact probability `f²`, where `f = |S| / |R|`. -/
theorem singleCircuit_correlation_prob_ennreal {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) :
    (uniformCircuitPMF R).toOuterMeasure {c | correlatesGuards S c} =
      (surveillanceFraction S : ℝ≥0∞) ^ 2 := by
  classical
  have hcardR : (Fintype.card R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardR_top : (Fintype.card R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow4 : (Fintype.card R : ℝ≥0∞) ^ 4 ≠ 0 := pow_ne_zero 4 hcardR
  have hpow4_top : (Fintype.card R : ℝ≥0∞) ^ 4 ≠ ⊤ := ENNReal.pow_ne_top hcardR_top
  rw [toOuterMeasure_uniform_eq (uniformCircuitPMF R) uniformCircuitPMF_apply,
    card_filter_correlatesGuards, card_onionCircuit, ofNNReal_surveillanceFraction]
  push_cast
  rw [div_eq_mul_inv, mul_pow, show (6 : ℕ) = 2 + 4 by rfl, pow_add,
    ENNReal.mul_inv (Or.inl (pow_ne_zero 2 hcardR)) (Or.inl (ENNReal.pow_ne_top hcardR_top))]
  calc
    (S.card : ℝ≥0∞) ^ 2 * (Fintype.card R : ℝ≥0∞) ^ 4 *
        (((Fintype.card R : ℝ≥0∞) ^ 2)⁻¹ * ((Fintype.card R : ℝ≥0∞) ^ 4)⁻¹)
      = (S.card : ℝ≥0∞) ^ 2 * ((Fintype.card R : ℝ≥0∞) ^ 2)⁻¹ *
          ((Fintype.card R : ℝ≥0∞) ^ 4 * ((Fintype.card R : ℝ≥0∞) ^ 4)⁻¹) := by ring
    _ = (S.card : ℝ≥0∞) ^ 2 * ((Fintype.card R : ℝ≥0∞) ^ 2)⁻¹ * 1 := by
        rw [ENNReal.mul_inv_cancel hpow4 hpow4_top]
    _ = (S.card : ℝ≥0∞) ^ 2 * (Fintype.card R : ℝ≥0∞)⁻¹ ^ 2 := by
        rw [mul_one, ENNReal.inv_pow]

/-- **Equation (1) (`\label{eq:single-circuit}`, `main.tex:851-854`)** in `ℝ`:
under independent uniform relay sampling, `Pr[corr₁] = f²`. -/
theorem singleCircuit_correlation_prob {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) :
    ((uniformCircuitPMF R).toOuterMeasure {c | correlatesGuards S c}).toReal =
      (surveillanceFraction S : ℝ) ^ 2 := by
  rw [singleCircuit_correlation_prob_ennreal, ENNReal.toReal_pow, ENNReal.coe_toReal]

/-- End-to-end correlation of a single 3-hop Tor half (`main.tex:856-858`) has exact probability
`f²` under independent uniform relay sampling. -/
theorem singleHalf_correlation_prob {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) :
    ((uniformHalfPMF R).toOuterMeasure {h | correlatesHalf S h}).toReal =
      (surveillanceFraction S : ℝ) ^ 2 := by
  classical
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [toOuterMeasure_uniform_eq (uniformHalfPMF R) uniformHalfPMF_apply,
    card_filter_correlatesHalf, card_threeHopHalf, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, coe_surveillanceFraction]
  push_cast
  field_simp

/-- Simultaneously correlating both 3-hop halves of an onion-service circuit (`main.tex:858-860`)
has exact probability `f⁴` under independent uniform relay sampling. -/
theorem bothHalves_correlation_prob {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) :
    ((uniformCircuitPMF R).toOuterMeasure {c | correlatesBothHalves S c}).toReal =
      (surveillanceFraction S : ℝ) ^ 4 := by
  classical
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [toOuterMeasure_uniform_eq (uniformCircuitPMF R) uniformCircuitPMF_apply,
    card_filter_correlatesBothHalves, card_onionCircuit, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, coe_surveillanceFraction]
  push_cast
  field_simp

/-- Simultaneous two-half correlation is conservatively bounded above by `f²`
(`main.tex:858-862`). -/
theorem bothHalves_correlation_prob_le {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) :
    ((uniformCircuitPMF R).toOuterMeasure {c | correlatesBothHalves S c}).toReal ≤
      (surveillanceFraction S : ℝ) ^ 2 := by
  rw [bothHalves_correlation_prob]
  have hf0 : (0 : ℝ) ≤ (surveillanceFraction S : ℝ) := (surveillanceFraction S).coe_nonneg
  have hf1 : (surveillanceFraction S : ℝ) ≤ 1 := by
    exact_mod_cast surveillanceFraction_le_one S
  have hsq : (surveillanceFraction S : ℝ) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (surveillanceFraction S : ℝ)]

/-! ### Without-Replacement Distinct-Guard Sampling -/

/-- The finite set of ordered pairs of distinct relays `(g₁, g₂)` with `g₁ ≠ g₂`. -/
def distinctGuardPairs (R : Type*) [Fintype R] [DecidableEq R] : Finset (R × R) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

/-- When `|R| ≥ 2`, there is at least one pair of distinct relays. -/
theorem distinctGuardPairs_nonempty {R : Type*} [Fintype R] [DecidableEq R]
    (hcard : 2 ≤ Fintype.card R) : (distinctGuardPairs R).Nonempty := by
  have hnt : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r₁, r₂, hne⟩ := hnt
  exact ⟨(r₁, r₂), by simp [distinctGuardPairs, hne]⟩

/-- Uniform distribution on ordered pairs of distinct guard relays sampled without replacement. -/
noncomputable def distinctGuardPairPMF (R : Type*) [Fintype R] [DecidableEq R]
    (hcard : 2 ≤ Fintype.card R) : PMF (R × R) :=
  Cslib.Probability.PMF.uniformOfFinset (distinctGuardPairs R) (distinctGuardPairs_nonempty hcard)

private theorem card_offDiag_finset {R : Type*} [DecidableEq R] (A : Finset R) :
    ((A ×ˢ A).filter fun p => p.1 ≠ p.2).card = A.card * (A.card - 1) := by
  have h : (A ×ˢ A).filter (fun p => p.1 ≠ p.2) = A.offDiag := by
    ext ⟨a, b⟩
    simp [Finset.mem_offDiag, and_assoc]
  rw [h, Finset.offDiag_card]
  cases hc : A.card with
  | zero => simp
  | succ m =>
    have hmul : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
    simpa [Nat.succ_sub_one] using hmul

/-- Exact correlation probability when the client-side and service-side guards are sampled uniformly
without replacement (`g₁ ≠ g₂`): `|S|(|S| - 1) / (|R|(|R| - 1))`. -/
theorem distinctGuards_correlation_prob {R : Type*} [Fintype R] [DecidableEq R]
    (hcard : 2 ≤ Fintype.card R) (S : Finset R) :
    ((distinctGuardPairPMF R hcard).toOuterMeasure {p | p.1 ∈ S ∧ p.2 ∈ S}).toReal =
      (S.card * (S.card - 1) : ℝ) / ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1)) := by
  rw [distinctGuardPairPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hnum : ((distinctGuardPairs R).filter (· ∈ {p : R × R | p.1 ∈ S ∧ p.2 ∈ S})) =
      (S ×ˢ S).filter fun p => p.1 ≠ p.2 := by
    ext ⟨a, b⟩
    simp [distinctGuardPairs, and_comm]
  have hden : distinctGuardPairs R = (Finset.univ ×ˢ Finset.univ).filter fun p : R × R =>
      p.1 ≠ p.2 := by
    ext ⟨a, b⟩
    simp [distinctGuardPairs]
  rw [hnum, hden, card_offDiag_finset, card_offDiag_finset, Finset.card_univ]
  have h1 : 1 ≤ Fintype.card R := by omega
  by_cases hS : S.card = 0
  · simp [hS]
  · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS
    simp [Nat.cast_sub h1, Nat.cast_sub hS1]

/-- Without-replacement distinct-guard correlation is always conservatively bounded above by `f²`.
-/
theorem distinctGuards_correlation_prob_le {R : Type*} [Fintype R] [DecidableEq R]
    (hcard : 2 ≤ Fintype.card R) (S : Finset R) :
    ((distinctGuardPairPMF R hcard).toOuterMeasure {p | p.1 ∈ S ∧ p.2 ∈ S}).toReal ≤
      (surveillanceFraction S : ℝ) ^ 2 := by
  rw [distinctGuards_correlation_prob hcard S, coe_surveillanceFraction, div_pow]
  have hP : (2 : ℝ) ≤ (Fintype.card R : ℝ) := by exact_mod_cast hcard
  have hP0 : (0 : ℝ) < Fintype.card R := by linarith
  have hP1 : (0 : ℝ) < (Fintype.card R : ℝ) - 1 := by linarith
  have hS_le : (S.card : ℝ) ≤ (Fintype.card R : ℝ) := by exact_mod_cast S.card_le_univ
  have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (mul_pos hP0 hP1) (pow_pos hP0 2)]
  have hdiff :
      (S.card : ℝ) ^ 2 * ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1)) -
        (S.card : ℝ) * ((S.card : ℝ) - 1) * (Fintype.card R : ℝ) ^ 2 =
      (S.card : ℝ) * (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - (S.card : ℝ)) := by ring
  have hnonneg :
      0 ≤ (S.card : ℝ) * (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - (S.card : ℝ)) := by
    positivity
  linarith

/-- Whenever `0 < |S| < |R|`, without-replacement distinct-guard correlation is strictly smaller
than `f²`. -/
theorem distinctGuards_correlation_prob_lt {R : Type*} [Fintype R] [DecidableEq R]
    (hcard : 2 ≤ Fintype.card R) {S : Finset R} (hpos : 0 < S.card)
    (hlt : S.card < Fintype.card R) :
    ((distinctGuardPairPMF R hcard).toOuterMeasure {p | p.1 ∈ S ∧ p.2 ∈ S}).toReal <
      (surveillanceFraction S : ℝ) ^ 2 := by
  rw [distinctGuards_correlation_prob hcard S, coe_surveillanceFraction, div_pow]
  have hP : (2 : ℝ) ≤ (Fintype.card R : ℝ) := by exact_mod_cast hcard
  have hP0 : (0 : ℝ) < Fintype.card R := by linarith
  have hP1 : (0 : ℝ) < (Fintype.card R : ℝ) - 1 := by linarith
  have hS0 : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
  have hS_lt : (S.card : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast hlt
  rw [div_lt_div_iff₀ (mul_pos hP0 hP1) (pow_pos hP0 2)]
  have hdiff :
      (S.card : ℝ) ^ 2 * ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - 1)) -
        (S.card : ℝ) * ((S.card : ℝ) - 1) * (Fintype.card R : ℝ) ^ 2 =
      (S.card : ℝ) * (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - (S.card : ℝ)) := by ring
  have hgt :
      0 < (S.card : ℝ) * (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) - (S.card : ℝ)) := by
    have hsub : 0 < (Fintype.card R : ℝ) - (S.card : ℝ) := sub_pos.mpr hS_lt
    positivity
  linarith

/-! ### Multi-Circuit Composition & Proposition 1
-/

/-- Factorization of product events under `Cslib.Probability.PMF.piFin`: the probability that
every coordinate `i` of an independent `Fin n`-tuple falls in `E i` equals the product of the
coordinate probabilities. -/
theorem toOuterMeasure_piFin_forall {α : Type*} :
    ∀ {n : ℕ} (p : Fin n → PMF α) (E : Fin n → Set α),
      (Cslib.Probability.PMF.piFin p).toOuterMeasure {v | ∀ i, v i ∈ E i} =
        ∏ i : Fin n, (p i).toOuterMeasure (E i)
  | 0, p, E => by
    have huniv : {v : Fin 0 → α | ∀ i, v i ∈ E i} = Set.univ := by
      ext v
      simp
    rw [huniv, Fin.prod_univ_zero, Cslib.Probability.PMF.piFin, PMF.toOuterMeasure_pure_apply]
    simp
  | n + 1, p, E => by
    classical
    rw [Cslib.Probability.PMF.piFin, Fin.prod_univ_succ, PMF.toOuterMeasure_bind_apply]
    have hstep : ∀ a : α,
        ((Cslib.Probability.PMF.piFin fun j : Fin n => p j.succ).map (Fin.cons a)).toOuterMeasure
            {v | ∀ i, v i ∈ E i} =
          (E 0).indicator (fun _ => ∏ j : Fin n, (p j.succ).toOuterMeasure (E j.succ)) a := by
      intro a
      rw [PMF.toOuterMeasure_map_apply]
      by_cases ha : a ∈ E 0
      · have hpre : (Fin.cons a) ⁻¹' {v : Fin (n + 1) → α | ∀ i, v i ∈ E i} =
            {w : Fin n → α | ∀ j, w j ∈ E j.succ} := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
            Fin.cons_succ]
          exact and_iff_right ha
        rw [hpre, toOuterMeasure_piFin_forall (fun j => p j.succ) (fun j => E j.succ),
          Set.indicator_of_mem ha]
      · have hpre : (Fin.cons a) ⁻¹' {v : Fin (n + 1) → α | ∀ i, v i ∈ E i} = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hw
          exact ha (by simpa using hw 0)
        rw [hpre, MeasureTheory.measure_empty, Set.indicator_of_notMem ha]
    simp_rw [hstep]
    have hind : (fun a => p 0 a *
        (E 0).indicator (fun _ => ∏ j : Fin n, (p j.succ).toOuterMeasure (E j.succ)) a) =
        fun a => ((E 0).indicator (p 0) a) *
          (∏ j : Fin n, (p j.succ).toOuterMeasure (E j.succ)) := by
      funext a
      by_cases ha : a ∈ E 0 <;> simp [ha]
    rw [hind, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]

/-- Factorization of i.i.d. product events under `Cslib.Probability.PMF.iid`. -/
theorem toOuterMeasure_iid_forall {α : Type*} (μ : PMF α) (E : Set α) (n : ℕ) :
    (Cslib.Probability.PMF.iid μ n).toOuterMeasure {v | ∀ i, v i ∈ E} =
      (μ.toOuterMeasure E) ^ n := by
  rw [← Cslib.Probability.PMF.piFin_const μ n, toOuterMeasure_piFin_forall]
  simp

/-- **Equation (2) and Proposition 1 (`\label{prop:decay}`,
`main.tex:882-895`)** in `ℝ≥0∞`: under `n` independent uniformly sampled ephemeral Tor circuits,
the probability that the adversary correlates all `n` circuits is `f^(2n)`. -/
theorem multiCircuit_correlation_prob_ennreal {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) (n : ℕ) :
    (multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs} =
      (surveillanceFraction S : ℝ≥0∞) ^ (2 * n) := by
  have hev : {cs : Fin n → OnionCircuit R | correlatesAllCircuits S cs} =
      {cs : Fin n → OnionCircuit R | ∀ i, cs i ∈ {c | correlatesGuards S c}} := by
    ext cs
    exact correlatesAllCircuits_iff S cs
  rw [hev, multiCircuitPMF_eq_iid, toOuterMeasure_iid_forall,
    singleCircuit_correlation_prob_ennreal, pow_mul]

/-- **Equation (2) and Proposition 1 (`\label{prop:decay}`, `main.tex:882-895`)** in `ℝ`:
under `n` independent uniformly sampled ephemeral Tor circuits, `Pr[corr₁..ₙ] = f^(2n)`. -/
theorem multiCircuit_correlation_prob {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) (n : ℕ) :
    ((multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal =
      (surveillanceFraction S : ℝ) ^ (2 * n) := by
  rw [multiCircuit_correlation_prob_ennreal, ENNReal.toReal_pow, ENNReal.coe_toReal]

/-- Explicit multiplicative composition matching Equation (2) (`main.tex:882-886`):
`Pr[corr₁..ₙ] = (Pr[corr₁])ⁿ`. -/
theorem multiCircuit_correlation_prob_eq_pow_single {R : Type*} [Fintype R] [Nonempty R]
    (S : Finset R) (n : ℕ) :
    ((multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal =
      ((uniformCircuitPMF R).toOuterMeasure {c | correlatesGuards S c}).toReal ^ n := by
  rw [multiCircuit_correlation_prob, singleCircuit_correlation_prob, ← pow_mul]

/-- **Proposition 1 for heterogeneous independent circuits**: if each
circuit `i` is sampled independently from a distribution `circuitDist i` with per-circuit
correlation probability at most `f²`, then correlating all `n` circuits has probability at most
`f^(2n)`. -/
theorem multiCircuit_correlation_prob_le_of_piFin {R : Type*} (S : Finset R) {n : ℕ}
    (circuitDist : Fin n → PMF (OnionCircuit R)) {f : ℝ≥0}
    (hbound : ∀ i : Fin n,
      (circuitDist i).toOuterMeasure {c | correlatesGuards S c} ≤ (f : ℝ≥0∞) ^ 2) :
    ((Cslib.Probability.PMF.piFin circuitDist).toOuterMeasure
        {cs | correlatesAllCircuits S cs}).toReal ≤
      (f : ℝ) ^ (2 * n) := by
  have hev : {cs : Fin n → OnionCircuit R | correlatesAllCircuits S cs} =
      {cs : Fin n → OnionCircuit R | ∀ i, cs i ∈ {c | correlatesGuards S c}} := by
    ext cs
    exact correlatesAllCircuits_iff S cs
  have hle : (Cslib.Probability.PMF.piFin circuitDist).toOuterMeasure
      {cs | correlatesAllCircuits S cs} ≤ (f : ℝ≥0∞) ^ (2 * n) := by
    rw [hev, toOuterMeasure_piFin_forall]
    calc
      ∏ i : Fin n, (circuitDist i).toOuterMeasure {c | correlatesGuards S c}
        ≤ ∏ _i : Fin n, (f : ℝ≥0∞) ^ 2 := Finset.prod_le_prod fun i _ => hbound i
      _ = ((f : ℝ≥0∞) ^ 2) ^ n := by simp
      _ = (f : ℝ≥0∞) ^ (2 * n) := by rw [← pow_mul]
  have hne : ((f : ℝ≥0∞) ^ (2 * n)) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  simpa [ENNReal.toReal_pow] using ENNReal.toReal_mono hne hle

/-- **Proposition 1** on an abstract measure space `(Ω, μ)`: for any
`n` mutually independent correlation events (`ProbabilityTheory.iIndepSet`) each of measure at most
`f²`, their intersection has measure at most `f^(2n)`. -/
theorem measure_iInter_correlation_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {n : ℕ} (corr : Fin n → Set Ω)
    (hind : ProbabilityTheory.iIndepSet corr μ)
    {f : ℝ≥0} (hbound : ∀ i : Fin n, μ (corr i) ≤ (f : ℝ≥0∞) ^ 2) :
    μ (⋂ i : Fin n, corr i) ≤ (f : ℝ≥0∞) ^ (2 * n) := by
  have hmeas : ∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) →
      @MeasurableSet Ω (MeasurableSpace.generateFrom {corr i}) (corr i) := fun i _ =>
    MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (corr i))
  have hprod : μ (⋂ i ∈ (Finset.univ : Finset (Fin n)), corr i) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), μ (corr i) :=
    (ProbabilityTheory.iIndepSet_iff corr μ).mp hind Finset.univ hmeas
  have hinter : (⋂ i : Fin n, corr i) = ⋂ i ∈ (Finset.univ : Finset (Fin n)), corr i := by
    ext ω
    simp
  rw [hinter, hprod]
  calc
    ∏ i : Fin n, μ (corr i) ≤ ∏ _i : Fin n, (f : ℝ≥0∞) ^ 2 :=
      Finset.prod_le_prod fun i _ => hbound i
    _ = ((f : ℝ≥0∞) ^ 2) ^ n := by simp
    _ = (f : ℝ≥0∞) ^ (2 * n) := by rw [← pow_mul]

/-- Real-valued version of `measure_iInter_correlation_le`. -/
theorem measure_iInter_correlation_toReal_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {n : ℕ} (corr : Fin n → Set Ω)
    (hind : ProbabilityTheory.iIndepSet corr μ)
    {f : ℝ≥0} (hbound : ∀ i : Fin n, μ (corr i) ≤ (f : ℝ≥0∞) ^ 2) :
    (μ (⋂ i : Fin n, corr i)).toReal ≤ (f : ℝ) ^ (2 * n) := by
  have hne : ((f : ℝ≥0∞) ^ (2 * n)) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  simpa [ENNReal.toReal_pow] using
    ENNReal.toReal_mono hne (measure_iInter_correlation_le μ corr hind hbound)

/-- **Sequential conditional bound (approximate independence, `main.tex:877-895`)**: without
requiring full independence across circuits, if each circuit's correlation event satisfies the
conditional upper bound `μ(E_k ∩ ⋂_{j < k} E_j) ≤ p · μ(⋂_{j < k} E_j)`, then the joint
intersection satisfies `μ(⋂_{i < n} E_i) ≤ pⁿ`. -/
theorem measure_iInter_le_pow_of_cond_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ {n : ℕ} (corr : Fin n → Set Ω) {p : ℝ≥0∞},
      (∀ k : Fin n,
        μ (corr k ∩ ⋂ j : Fin n, ⋂ (_ : j < k), corr j) ≤
          p * μ (⋂ j : Fin n, ⋂ (_ : j < k), corr j)) →
      μ (⋂ i : Fin n, corr i) ≤ p ^ n
  | 0, corr, p, _ => by
    have huniv : (⋂ i : Fin 0, corr i) = Set.univ := by
      ext ω
      simp
    rw [huniv, pow_zero, MeasureTheory.measure_univ]
  | n + 1, corr, p, hcond => by
    have hsplit : (⋂ i : Fin (n + 1), corr i) =
        corr (Fin.last n) ∩ ⋂ j : Fin (n + 1), ⋂ (_ : j < Fin.last n), corr j := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨h (Fin.last n), fun j _ => h j⟩
      · rintro ⟨hlast, hlt⟩ i
        rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · exact hlast
        · exact hlt i hi
    have hprev : (⋂ j : Fin (n + 1), ⋂ (_ : j < Fin.last n), corr j) =
        ⋂ j : Fin n, corr j.castSucc := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h j
        exact h j.castSucc (Fin.castSucc_lt_last j)
      · intro h j hj
        have hlt : j.val < n := hj
        have hcast : (⟨j.val, hlt⟩ : Fin n).castSucc = j := Fin.ext rfl
        rw [← hcast]
        exact h ⟨j.val, hlt⟩
    have hcond_prev : ∀ k : Fin n,
        μ (corr k.castSucc ∩ ⋂ j : Fin n, ⋂ (_ : j < k), corr j.castSucc) ≤
          p * μ (⋂ j : Fin n, ⋂ (_ : j < k), corr j.castSucc) := by
      intro k
      have hset : (⋂ j : Fin n, ⋂ (_ : j < k), corr j.castSucc) =
          ⋂ j : Fin (n + 1), ⋂ (_ : j < k.castSucc), corr j := by
        ext ω
        simp only [Set.mem_iInter]
        constructor
        · intro h j hj
          have hlt : j.val < n := lt_trans hj k.isLt
          have hcast : (⟨j.val, hlt⟩ : Fin n).castSucc = j := Fin.ext rfl
          rw [← hcast]
          exact h ⟨j.val, hlt⟩ hj
        · intro h j hj
          exact h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
      rw [hset]
      exact hcond k.castSucc
    have hih := measure_iInter_le_pow_of_cond_le μ (fun j : Fin n => corr j.castSucc) hcond_prev
    rw [hsplit]
    calc
      μ (corr (Fin.last n) ∩ ⋂ j : Fin (n + 1), ⋂ (_ : j < Fin.last n), corr j)
        ≤ p * μ (⋂ j : Fin (n + 1), ⋂ (_ : j < Fin.last n), corr j) := hcond (Fin.last n)
      _ = p * μ (⋂ j : Fin n, corr j.castSucc) := by rw [hprev]
      _ ≤ p * p ^ n := by gcongr
      _ = p ^ (n + 1) := by rw [pow_succ']

/-- Sequential conditional version of Proposition 1: if every circuit's
conditional correlation probability given earlier circuits is at most `f²`, then all-circuits
correlation is at most `f^(2n)`. -/
theorem measure_iInter_correlation_le_of_cond {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {n : ℕ} (corr : Fin n → Set Ω) {f : ℝ≥0}
    (hcond : ∀ k : Fin n,
      μ (corr k ∩ ⋂ j : Fin n, ⋂ (_ : j < k), corr j) ≤
        (f : ℝ≥0∞) ^ 2 * μ (⋂ j : Fin n, ⋂ (_ : j < k), corr j)) :
    μ (⋂ i : Fin n, corr i) ≤ (f : ℝ≥0∞) ^ (2 * n) := by
  simpa [pow_mul] using measure_iInter_le_pow_of_cond_le μ corr hcond

/-! ### Geometric Decay, Negligibility, and Concrete Benchmark (`main.tex:888-905`) -/

/-- For `f ≤ 1`, the multi-circuit correlation bound `n ↦ f^(2n)` is antitone (non-increasing) in
`n`. -/
theorem multiCircuit_bound_antitone {f : ℝ≥0} (hf : f ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    f ^ (2 * n) ≤ f ^ (2 * m) :=
  pow_le_pow_of_le_one zero_le hf (Nat.mul_le_mul_left 2 hmn)

/-- For `0 < f < 1`, the multi-circuit correlation bound `n ↦ f^(2n)` is strictly decreasing in
`n` (geometric decay, `main.tex:888-895`). -/
theorem multiCircuit_bound_strictAnti {f : ℝ≥0} (hf0 : 0 < f) (hf1 : f < 1) {m n : ℕ}
    (hmn : m < n) :
    f ^ (2 * n) < f ^ (2 * m) :=
  pow_lt_pow_right_of_lt_one₀ hf0 hf1 (Nat.mul_lt_mul_of_pos_left hmn (by omega))

/-- For `f < 1`, `f^(2n) → 0` as `n → ∞`. -/
theorem tendsto_multiCircuit_bound_zero {f : ℝ≥0} (hf : f < 1) :
    Filter.Tendsto (fun n : ℕ => (f : ℝ) ^ (2 * n)) Filter.atTop (nhds 0) := by
  have hsq : (f : ℝ) ^ 2 < 1 := by
    have h0 : (0 : ℝ) ≤ (f : ℝ) := f.coe_nonneg
    have h1 : (f : ℝ) < 1 := by exact_mod_cast hf
    nlinarith
  have hpow : (fun n : ℕ => (f : ℝ) ^ (2 * n)) = fun n : ℕ => ((f : ℝ) ^ 2) ^ n := by
    funext n
    rw [pow_mul]
  rw [hpow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (f : ℝ)) hsq

/-- For `f < 1` (Trust Assumptions `main.tex:542-544`), the multi-circuit bound `n ↦ f^(2n)` is
negligible in `n` in the sense of `Cslib.Crypto.Negligible`. -/
theorem negligible_multiCircuit_bound {f : ℝ≥0} (hf : f < 1) :
    Cslib.Crypto.Negligible (fun n : ℕ => f ^ (2 * n)) := by
  have hsq : f ^ 2 < 1 := pow_lt_one₀ zero_le hf (by omega)
  have hpow : (fun n : ℕ => f ^ (2 * n)) = fun n : ℕ => (f ^ 2) ^ n := by
    funext n
    rw [pow_mul]
  rw [hpow]
  exact Cslib.Crypto.negligible_geometric hsq

/-- Under `|S| < |R|`, the concrete Tor multi-circuit correlation probability is negligible in `n`.
-/
theorem negligible_multiCircuit_correlation {R : Type*} [Fintype R] [Nonempty R]
    {S : Finset R} (hlt : S.card < Fintype.card R) :
    Cslib.Crypto.Negligible
      (fun n : ℕ =>
        ((multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toNNReal) := by
  have hfn :
      (fun n : ℕ =>
        ((multiCircuitPMF R n).toOuterMeasure {cs | correlatesAllCircuits S cs}).toNNReal) =
      fun n : ℕ => surveillanceFraction S ^ (2 * n) := by
    funext n
    rw [multiCircuit_correlation_prob_ennreal, ← ENNReal.coe_pow, ENNReal.toNNReal_coe]
  rw [hfn]
  exact negligible_multiCircuit_bound ((surveillanceFraction_lt_one_iff S).mpr hlt)

/-- Concrete benchmark calculation from `main.tex:897-900`: for `f = 0.05 = 1/20` and `n = 10`,
`f^(2n) = (1/20)^20 < 10⁻²⁶`. -/
theorem numerical_example_five_percent_ten_circuits :
    (1 / 20 : ℝ) ^ (2 * 10) < (10 : ℝ)⁻¹ ^ 26 := by
  norm_num

end Papers.arxiv_2605_21349
