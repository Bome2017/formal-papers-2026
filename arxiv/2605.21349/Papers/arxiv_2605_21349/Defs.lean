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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Onion-Routed Multi-Circuit Key Establishment

Core mathematical carriers and definitions for Tushin Mallick, Ashish Kundu, and Ramana Kompella,
*Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions* (`arXiv:2605.21349`).

## Main definitions

* `Papers.arxiv_2605_21349.ThreeHopHalf`: a 3-hop Tor circuit half `(guard, middle, endpoint)`
  drawn from the relay consensus (`main.tex:248-268`).
* `Papers.arxiv_2605_21349.OnionCircuit`: a 6-hop Tor onion-service rendezvous circuit pairing
  a client-side 3-hop half with a service-side 3-hop half (`main.tex:265-268, 797-800, 845-850`).
* `Papers.arxiv_2605_21349.surveillanceFraction`: the fraction `f = |S| / |R|` of consensus
  relays surveilled by the adversary (`main.tex:513-520, 844-845`).
* `Papers.arxiv_2605_21349.correlatesHalf`, `correlatesGuards`, `correlatesBothHalves`,
  `correlatesAllCircuits`: single-circuit and multi-circuit end-to-end correlation events
  (`main.tex:845-895`).
* `Papers.arxiv_2605_21349.uniformCircuitPMF`, `multiCircuitPMF`: independent uniform sampling
  of a single 6-hop onion circuit and of `n` ephemeral circuits (`main.tex:845-886`).
* `Papers.arxiv_2605_21349.linkJointDist`, `linkSuccessProb`, `linkAdvantage`,
  `AnonymityPreservingReconstruction`: Definition 1 (`\label{def:apr}`, `main.tex:822-830`),
  formalizing negligible linkability advantage over uniform guessing via `Cslib.Crypto.Negligible`.
* `Papers.arxiv_2605_21349.IndexedFragment`: a part-indexed key fragment `(index, payload)`
  produced by the QKMS (`main.tex:714, 780-792`).
-/

public section

namespace Papers.arxiv_2605_21349

open scoped NNReal ENNReal

/-! ### Tor Relays, Onion-Service Circuits, and Surveillance Events (§4, §6.2) -/

/-- A 3-hop Tor circuit half consisting of a guard relay, a middle relay, and a terminal relay
(the rendezvous point on the client side or the final hop to the rendezvous point on the service
side; `main.tex:248-268`). -/
@[ext]
structure ThreeHopHalf (R : Type*) where
  /-- Entry/guard relay of the 3-hop half. -/
  guard : R
  /-- Middle relay of the 3-hop half. -/
  middle : R
  /-- Terminal relay of the 3-hop half (rendezvous point or exit). -/
  endpoint : R
  deriving DecidableEq

/-- Canonical equivalence between `ThreeHopHalf R` and `R × R × R`. -/
def ThreeHopHalf.equivProd (R : Type*) : ThreeHopHalf R ≃ R × R × R where
  toFun h := (h.guard, h.middle, h.endpoint)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance ThreeHopHalf.instFintype {R : Type*} [Fintype R] : Fintype (ThreeHopHalf R) :=
  Fintype.ofEquiv (R × R × R) (ThreeHopHalf.equivProd R).symm

instance ThreeHopHalf.instNonempty {R : Type*} [Nonempty R] : Nonempty (ThreeHopHalf R) :=
  let ⟨r⟩ := ‹Nonempty R›
  ⟨⟨r, r, r⟩⟩

/-- A 6-hop Tor onion-service rendezvous circuit composed of a client-selected 3-hop half
(including the rendezvous point) and a service-selected 3-hop half (`main.tex:265-268, 797-800,
845-850`). -/
@[ext]
structure OnionCircuit (R : Type*) where
  /-- Client-side 3-hop half ending at the rendezvous point. -/
  clientHalf : ThreeHopHalf R
  /-- Service-side 3-hop half extending to the rendezvous point. -/
  serviceHalf : ThreeHopHalf R
  deriving DecidableEq

/-- Canonical equivalence between `OnionCircuit R` and `ThreeHopHalf R × ThreeHopHalf R`. -/
def OnionCircuit.equivProd (R : Type*) : OnionCircuit R ≃ ThreeHopHalf R × ThreeHopHalf R where
  toFun c := (c.clientHalf, c.serviceHalf)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance OnionCircuit.instFintype {R : Type*} [Fintype R] : Fintype (OnionCircuit R) :=
  Fintype.ofEquiv (ThreeHopHalf R × ThreeHopHalf R) (OnionCircuit.equivProd R).symm

instance OnionCircuit.instNonempty {R : Type*} [Nonempty R] : Nonempty (OnionCircuit R) :=
  let ⟨h⟩ := ThreeHopHalf.instNonempty (R := R)
  ⟨⟨h, h⟩⟩

/-- The fraction `f = |S| / |R|` of consensus relays surveilled or operated by the adversary
(`main.tex:513-520, 844-845`). -/
noncomputable def surveillanceFraction {R : Type*} [Fintype R] (S : Finset R) : ℝ≥0 :=
  (S.card : ℝ≥0) / (Fintype.card R : ℝ≥0)

/-- Coercion of `surveillanceFraction S` to `ℝ`. -/
@[norm_cast]
theorem coe_surveillanceFraction {R : Type*} [Fintype R] (S : Finset R) :
    (surveillanceFraction S : ℝ) = (S.card : ℝ) / (Fintype.card R : ℝ) := by
  simp only [surveillanceFraction, NNReal.coe_div, NNReal.coe_natCast]

/-- Coercion of `surveillanceFraction S` to `ℝ≥0∞`. -/
@[norm_cast]
theorem ofNNReal_surveillanceFraction {R : Type*} [Fintype R] [Nonempty R] (S : Finset R) :
    (surveillanceFraction S : ℝ≥0∞) = (S.card : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) := by
  have hcard : (Fintype.card R : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [surveillanceFraction, ENNReal.coe_div hcard, ENNReal.coe_natCast]

/-- The surveilled fraction is at most `1`. -/
theorem surveillanceFraction_le_one {R : Type*} [Fintype R] (S : Finset R) :
    surveillanceFraction S ≤ 1 := by
  by_cases hR : Fintype.card R = 0
  · simp [surveillanceFraction, hR]
  · have hpos : (0 : ℝ≥0) < (Fintype.card R : ℝ≥0) := by
      exact_mod_cast Nat.pos_of_ne_zero hR
    rw [surveillanceFraction, div_le_one hpos]
    exact_mod_cast S.card_le_univ

/-- Under a nonempty consensus, `surveillanceFraction S < 1` iff `S` is a proper subset of the
consensus (`|S| < |R|`, Trust Assumptions `main.tex:542-544`). -/
theorem surveillanceFraction_lt_one_iff {R : Type*} [Fintype R] [Nonempty R] (S : Finset R) :
    surveillanceFraction S < 1 ↔ S.card < Fintype.card R := by
  have hpos : (0 : ℝ≥0) < (Fintype.card R : ℝ≥0) := by
    exact_mod_cast Fintype.card_pos (α := R)
  rw [surveillanceFraction, div_lt_one hpos]
  exact Nat.cast_lt

/-- Under a nonempty consensus, `0 < surveillanceFraction S` iff `S` is nonempty. -/
theorem surveillanceFraction_pos_iff {R : Type*} [Fintype R] [Nonempty R] (S : Finset R) :
    0 < surveillanceFraction S ↔ S.Nonempty := by
  have hpos : (0 : ℝ≥0) < (Fintype.card R : ℝ≥0) := by
    exact_mod_cast Fintype.card_pos (α := R)
  rw [surveillanceFraction, div_pos_iff_of_pos_right hpos, Nat.cast_pos, Finset.card_pos]

/-- When all consensus relays are surveilled, `surveillanceFraction Finset.univ = 1`. -/
theorem surveillanceFraction_univ {R : Type*} [Fintype R] [Nonempty R] :
    surveillanceFraction (Finset.univ : Finset R) = 1 := by
  have hcard : (Fintype.card R : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [surveillanceFraction, Finset.card_univ, div_self hcard]

/-- Clearing the denominator of `surveillanceFraction`: `f · |R| = |S|`. -/
theorem surveillanceFraction_mul_card {R : Type*} [Fintype R] [Nonempty R] (S : Finset R) :
    surveillanceFraction S * (Fintype.card R : ℝ≥0) = (S.card : ℝ≥0) := by
  have hcard : (Fintype.card R : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [surveillanceFraction, div_mul_cancel₀ _ hcard]

/-- Monotonicity of `surveillanceFraction` under subset inclusion. -/
@[gcongr]
theorem surveillanceFraction_mono {R : Type*} [Fintype R] {S₁ S₂ : Finset R} (h : S₁ ⊆ S₂) :
    surveillanceFraction S₁ ≤ surveillanceFraction S₂ := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card h

/-- End-to-end correlation event on a single 3-hop half: the adversary surveils both the entry
guard and the terminal relay (`main.tex:856-858`). -/
def correlatesHalf {R : Type*} (S : Finset R) (h : ThreeHopHalf R) : Prop :=
  h.guard ∈ S ∧ h.endpoint ∈ S

/-- Characterization of `correlatesHalf`. -/
theorem correlatesHalf_iff {R : Type*} (S : Finset R) (h : ThreeHopHalf R) :
    correlatesHalf S h ↔ h.guard ∈ S ∧ h.endpoint ∈ S := by
  rfl

instance instDecidableCorrelatesHalf {R : Type*} [DecidableEq R] (S : Finset R)
    (h : ThreeHopHalf R) : Decidable (correlatesHalf S h) :=
  inferInstanceAs (Decidable (h.guard ∈ S ∧ h.endpoint ∈ S))

/-- End-to-end correlation event on an onion-service circuit: the adversary surveils both the
client-side guard relay and the service-side guard relay (`\textsf{corr}_1`, `main.tex:847-854`).
-/
def correlatesGuards {R : Type*} (S : Finset R) (c : OnionCircuit R) : Prop :=
  c.clientHalf.guard ∈ S ∧ c.serviceHalf.guard ∈ S

/-- Characterization of `correlatesGuards`. -/
theorem correlatesGuards_iff {R : Type*} (S : Finset R) (c : OnionCircuit R) :
    correlatesGuards S c ↔ c.clientHalf.guard ∈ S ∧ c.serviceHalf.guard ∈ S := by
  rfl

instance instDecidableCorrelatesGuards {R : Type*} [DecidableEq R] (S : Finset R)
    (c : OnionCircuit R) : Decidable (correlatesGuards S c) :=
  inferInstanceAs (Decidable (c.clientHalf.guard ∈ S ∧ c.serviceHalf.guard ∈ S))

/-- Simultaneous end-to-end correlation of both 3-hop halves of an onion-service circuit
(`main.tex:858-860`). -/
def correlatesBothHalves {R : Type*} (S : Finset R) (c : OnionCircuit R) : Prop :=
  correlatesHalf S c.clientHalf ∧ correlatesHalf S c.serviceHalf

/-- Characterization of `correlatesBothHalves`. -/
theorem correlatesBothHalves_iff {R : Type*} (S : Finset R) (c : OnionCircuit R) :
    correlatesBothHalves S c ↔ correlatesHalf S c.clientHalf ∧ correlatesHalf S c.serviceHalf := by
  rfl

instance instDecidableCorrelatesBothHalves {R : Type*} [DecidableEq R] (S : Finset R)
    (c : OnionCircuit R) : Decidable (correlatesBothHalves S c) :=
  inferInstanceAs (Decidable (correlatesHalf S c.clientHalf ∧ correlatesHalf S c.serviceHalf))

/-- Correlating both 3-hop halves implies correlating the client-side and service-side guards. -/
theorem correlatesBothHalves_imp_correlatesGuards {R : Type*} {S : Finset R} {c : OnionCircuit R}
    (h : correlatesBothHalves S c) : correlatesGuards S c := by
  exact ⟨h.1.1, h.2.1⟩

/-- Multi-circuit correlation event: the adversary correlates every one of the `n` ephemeral
circuits carrying a session's fragments (`\textsf{corr}_{1..n}`, `main.tex:879-895`). -/
def correlatesAllCircuits {R : Type*} (S : Finset R) {n : ℕ}
    (cs : Fin n → OnionCircuit R) : Prop :=
  ∀ i : Fin n, correlatesGuards S (cs i)

/-- Characterization of `correlatesAllCircuits`. -/
theorem correlatesAllCircuits_iff {R : Type*} (S : Finset R) {n : ℕ}
    (cs : Fin n → OnionCircuit R) :
    correlatesAllCircuits S cs ↔ ∀ i : Fin n, correlatesGuards S (cs i) := by
  rfl

instance instDecidableCorrelatesAllCircuits {R : Type*} [DecidableEq R] (S : Finset R) {n : ℕ}
    (cs : Fin n → OnionCircuit R) : Decidable (correlatesAllCircuits S cs) :=
  inferInstanceAs (Decidable (∀ i : Fin n, correlatesGuards S (cs i)))

/-- Independent uniform sampling of a 3-hop circuit half from the consensus `R`. -/
noncomputable def uniformHalfPMF (R : Type*) [Fintype R] [Nonempty R] : PMF (ThreeHopHalf R) :=
  Cslib.Probability.PMF.uniformOfFintype (ThreeHopHalf R)

/-- Independent uniform sampling of a 6-hop onion-service circuit from the consensus `R`
(`main.tex:845-854`). -/
noncomputable def uniformCircuitPMF (R : Type*) [Fintype R] [Nonempty R] : PMF (OnionCircuit R) :=
  Cslib.Probability.PMF.uniformOfFintype (OnionCircuit R)

/-- Independent uniform sampling of `n` fresh ephemeral onion-service circuits via
`Cslib.Probability.PMF.iid` (`main.tex:867-886`). -/
noncomputable def multiCircuitPMF (R : Type*) [Fintype R] [Nonempty R] (n : ℕ) :
    PMF (Fin n → OnionCircuit R) :=
  Cslib.Probability.PMF.iid (uniformCircuitPMF R) n

/-- Pointwise mass of `uniformHalfPMF`. -/
theorem uniformHalfPMF_apply {R : Type*} [Fintype R] [Nonempty R] (h : ThreeHopHalf R) :
    uniformHalfPMF R h = (Fintype.card (ThreeHopHalf R) : ℝ≥0∞)⁻¹ := by
  exact Cslib.Probability.PMF.uniformOfFintype_apply h

/-- Pointwise mass of `uniformCircuitPMF`. -/
theorem uniformCircuitPMF_apply {R : Type*} [Fintype R] [Nonempty R] (c : OnionCircuit R) :
    uniformCircuitPMF R c = (Fintype.card (OnionCircuit R) : ℝ≥0∞)⁻¹ := by
  exact Cslib.Probability.PMF.uniformOfFintype_apply c

/-- `multiCircuitPMF R n` is the `n`-fold i.i.d. product of `uniformCircuitPMF R`. -/
theorem multiCircuitPMF_eq_iid (R : Type*) [Fintype R] [Nonempty R] (n : ℕ) :
    multiCircuitPMF R n = Cslib.Probability.PMF.iid (uniformCircuitPMF R) n := by
  rfl

/-- `multiCircuitPMF R n` is the uniform distribution on `Fin n → OnionCircuit R`. -/
theorem multiCircuitPMF_eq_uniformOfFintype (R : Type*) [Fintype R] [Nonempty R] (n : ℕ) :
    multiCircuitPMF R n = Cslib.Probability.PMF.uniformOfFintype (Fin n → OnionCircuit R) := by
  exact Cslib.Probability.PMF.iid_uniformOfFintype (α := OnionCircuit R) n

/-- Pointwise mass of `multiCircuitPMF` factors as the product of per-circuit masses. -/
theorem multiCircuitPMF_apply {R : Type*} [Fintype R] [Nonempty R] {n : ℕ}
    (cs : Fin n → OnionCircuit R) :
    multiCircuitPMF R n cs = ∏ i : Fin n, uniformCircuitPMF R (cs i) := by
  exact Cslib.Probability.PMF.iid_apply (uniformCircuitPMF R) cs

/-! ### Definition 1: Anonymity-Preserving Reconstruction (§6.1) -/

/-- Joint distribution `(e, g)` produced when the communicating endpoint pair `e ∈ E` is drawn
uniformly at random, the protocol produces session traffic `v ← sessionTraffic n e`, and
adversary `A` outputs a guessed endpoint pair `g ← A n v`. -/
noncomputable def linkJointDist
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) (n : ℕ) : PMF (E × E) :=
  (Cslib.Probability.PMF.uniformOfFintype E).bind fun e =>
    (sessionTraffic n e).bind fun v =>
      (A n v).map fun guess => (e, guess)

/-- Probability that adversary `A` links the observed network traffic of an `n`-fragment session
to the true communicating endpoint pair `e ∈ E` (`main.tex:822-830`). -/
noncomputable def linkSuccessProb
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) (n : ℕ) : ℝ≥0 :=
  ((linkJointDist sessionTraffic A n).toOuterMeasure {p | p.2 = p.1}).toNNReal

/-- Coercion of `linkSuccessProb` to `ℝ≥0∞` recovers the exact outer-measure probability. -/
theorem ofNNReal_linkSuccessProb
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) (n : ℕ) :
    (linkSuccessProb sessionTraffic A n : ℝ≥0∞) =
      (linkJointDist sessionTraffic A n).toOuterMeasure {p | p.2 = p.1} := by
  exact ENNReal.coe_toNNReal
    (Cslib.Probability.PMF.toOuterMeasure_ne_top (linkJointDist sessionTraffic A n) {p | p.2 = p.1})

/-- Exact sum-of-expectations formula for `linkSuccessProb` in `ℝ≥0∞`. -/
theorem ofNNReal_linkSuccessProb_eq_sum
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) (n : ℕ) :
    (linkSuccessProb sessionTraffic A n : ℝ≥0∞) =
      (Fintype.card E : ℝ≥0∞)⁻¹ *
        ∑ e : E, ∑' v : View n, sessionTraffic n e v * A n v e := by
  classical
  rw [ofNNReal_linkSuccessProb, PMF.toOuterMeasure_apply_fintype]
  have hdiag :
      (∑ p : E × E, Set.indicator {q : E × E | q.2 = q.1} (linkJointDist sessionTraffic A n) p) =
        ∑ e : E, linkJointDist sessionTraffic A n (e, e) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e]
    · simp
    · intro g _ hne
      simp [hne]
    · intro he
      exact absurd (Finset.mem_univ e) he
  rw [hdiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [linkJointDist, PMF.bind_apply, PMF.map_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [tsum_eq_single e]
  · congr 1
    refine tsum_congr fun v => ?_
    congr 1
    rw [tsum_eq_single e]
    · simp
    · intro g hne
      simp [hne.symm]
  · intro e' hne
    simp [hne.symm]

/-- Linkability success probability is at most `1`. -/
theorem linkSuccessProb_le_one
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) (n : ℕ) :
    linkSuccessProb sessionTraffic A n ≤ 1 := by
  rw [← ENNReal.coe_le_coe, ofNNReal_linkSuccessProb, ENNReal.coe_one]
  exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _

/-- Excess linkability probability over uniform guessing (`1 / |E|`), truncated below at `0` in
`ℝ≥0` (`main.tex:822-830`). -/
noncomputable def linkAdvantage
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) (n : ℕ) : ℝ≥0 :=
  linkSuccessProb sessionTraffic A n - (Fintype.card E : ℝ≥0)⁻¹

/-- `linkAdvantage ≤ ε` holds iff `linkSuccessProb ≤ 1 / |E| + ε`. -/
theorem linkAdvantage_le_iff
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) (n : ℕ) (ε : ℝ≥0) :
    linkAdvantage sessionTraffic A n ≤ ε ↔
      linkSuccessProb sessionTraffic A n ≤ (Fintype.card E : ℝ≥0)⁻¹ + ε := by
  rw [linkAdvantage, tsub_le_iff_left]

/-- If `linkSuccessProb` equals `1/|E| + ε`, then `linkAdvantage` equals `ε`. -/
theorem linkAdvantage_eq_of_linkSuccessProb_eq
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) (n : ℕ) {ε : ℝ≥0}
    (h : linkSuccessProb sessionTraffic A n = (Fintype.card E : ℝ≥0)⁻¹ + ε) :
    linkAdvantage sessionTraffic A n = ε := by
  rw [linkAdvantage, h, add_tsub_cancel_left]

/-- **Definition 1 (Anonymity-Preserving Reconstruction)** (`\label{def:apr}`,
`main.tex:822-830`): a multi-fragment key-distribution protocol provides anonymity-preserving
reconstruction against adversary `A` if `A`'s excess probability over uniform guessing of linking
an `n`-fragment session's traffic to the communicating endpoint pair is negligible in `n`. -/
def AnonymityPreservingReconstruction
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) : Prop :=
  Cslib.Crypto.Negligible (linkAdvantage sessionTraffic A)

/-- Characterization of `AnonymityPreservingReconstruction`. -/
theorem anonymityPreservingReconstruction_iff
    {E : Type*} [Fintype E] [Nonempty E]
    {View : ℕ → Type*}
    (sessionTraffic : ∀ n, E → PMF (View n))
    (A : ∀ n, View n → PMF E) :
    AnonymityPreservingReconstruction sessionTraffic A ↔
      Cslib.Crypto.Negligible (linkAdvantage sessionTraffic A) := by
  rfl

/-- An indexed plaintext fragment produced by the QKMS (`Part i of n: <bits>`, `main.tex:714,
780-792`). -/
@[ext]
structure IndexedFragment (n : ℕ) where
  /-- Zero-based part index identifying the fragment's original position in the key. -/
  index : Fin n
  /-- Bit payload of the fragment. -/
  payload : List Bool
  deriving DecidableEq

end Papers.arxiv_2605_21349
