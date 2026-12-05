module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahzad Ahmad, Stefan Rass, Zahra Seyedi,
   "Plausible Deniability in Fully Homomorphic Computation", arXiv:2605.01985v1,
   https://arxiv.org/abs/2605.01985v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2605_01985.Framework

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Computational Privacy Game and Theorem 1 (`arXiv:2605.01985`, §4.3, §6.1, Appendix A.1)

Formalizes the computational privacy definitions and abstract hybrid analysis of
Ahmad, Rass, and Seyedi, *"Plausible Deniability in Fully Homomorphic Computation"*
(`arXiv:2605.01985`):

- **Definitions 4–5 (`def:privacy-game`, `def:priv-advantage`, `main.tex:330-350`)**:
  `privacyHybridGame`, `privacyGame`, `privacyWinProb`, `privacyAdvantage`, and
  `HasComputationalPrivacy` (via `Cslib.Crypto.Negligible`).
- **Exact `Hyb_0` Win Probability**: `privacyHybridGame_zero_winProb` proves unconditionally
  that in `Hyb_0`, every adversary hits a secret position with exact probability `L * ℓ / n`.
- **Theorem 1 (`thm:privacy`, `main.tex:503-515`, App. A.1 `757-790`) — Repaired Hybrid Bound**:
  `privacy_hybrid_bound` proves `|Adv_priv^A(n, L, ℓ)| ≤ L * ℓ * ε` (restoring the factor `ℓ`
  from Appendix A.1), and `privacy_negligible_of_step_negligible` derives negligibility via
  `Cslib.Crypto.Negligible.polynomiallyBounded_mul`.
- **Perfect Hiding for `π`-Distributed Secrets**: `privacyAdvantage_eq_zero_of_iid_secrets`
  proves `Adv_priv = 0` identically when secret inputs follow the background distribution `π`.
- **Exact Single-Position Localization Analysis (`L = 1, ℓ = 1`)**:
  `singlePos_privacyAdvantage_le` and `singlePos_firstMatchingPos_exact` establish the exact
  Bayes-optimal single-position privacy advantage `(1 - 2^{-(n-1)}) / n` under `Ber(1/2)` noise.
-/

public section

namespace Papers.arxiv_2605_01985

open scoped NNReal ENNReal

/-! ## Definitions 4–5: Computational Privacy Game & Hybrid Sequence (`main.tex:330-350`) -/

/-- Hybrid bit embedding `Hyb_k` (`main.tex:765-766`): the first `k` secret positions under
`finProdFinEquiv.symm : Fin (L * ℓ) ≃ Fin L × Fin ℓ` receive their true secret values, while
the remaining secret and non-secret positions carry background noise `noise`. -/
@[expose] noncomputable def embedBitsHybrid {P : Type*} {L ℓ : ℕ} (k : ℕ)
    (loc : OrderedLocations P L ℓ) (inputs : Fin L → Fin ℓ → Bool) (noise : P → Bool) :
    P → Bool := by
  classical
  exact fun p ↦
    if h : ∃ idx : Fin (L * ℓ), loc (finProdFinEquiv.symm idx) = p then
      if h.choose.1 < k then
        let pair := finProdFinEquiv.symm h.choose
        inputs pair.1 pair.2
      else
        noise p
    else
      noise p

/-- In `Hyb_0`, no secrets are embedded: all `n` positions carry `noise`. -/
@[simp] theorem embedBitsHybrid_zero {P : Type*} {L ℓ : ℕ}
    (loc : OrderedLocations P L ℓ) (inputs : Fin L → Fin ℓ → Bool) (noise : P → Bool) :
    embedBitsHybrid 0 loc inputs noise = noise := by
  classical
  funext p
  unfold embedBitsHybrid
  split_ifs with h hlt
  · exact absurd hlt (Nat.not_lt_zero _)
  · rfl
  · rfl

/-- In `Hyb_{L * ℓ}`, all `L * ℓ` secret positions carry their true secret values. -/
@[simp] theorem embedBitsHybrid_full {P : Type*} {L ℓ : ℕ}
    (loc : OrderedLocations P L ℓ) (inputs : Fin L → Fin ℓ → Bool) (noise : P → Bool) :
    embedBitsHybrid (L * ℓ) loc inputs noise = embedBits loc inputs noise := by
  classical
  funext p
  unfold embedBitsHybrid
  by_cases hp : p ∈ allSecretPos loc
  · obtain ⟨⟨j, i⟩, rfl⟩ := mem_allSecretPos_iff.mp hp
    have hidx : ∃ idx : Fin (L * ℓ), loc (finProdFinEquiv.symm idx) = loc (j, i) :=
      ⟨finProdFinEquiv (j, i), by rw [Equiv.symm_apply_apply]⟩
    simp only [hidx, ↓reduceDIte, Fin.is_lt, ↓reduceIte, embedBits_loc]
    have hpair : finProdFinEquiv.symm hidx.choose = (j, i) := loc.injective hidx.choose_spec
    rw [hpair]
  · have hneg : ¬ ∃ idx : Fin (L * ℓ), loc (finProdFinEquiv.symm idx) = p := by
      rintro ⟨idx, hidx⟩
      exact hp (mem_allSecretPos_iff.mpr ⟨finProdFinEquiv.symm idx, hidx⟩)
    simp only [hneg, ↓reduceDIte, embedBits_of_notMem loc inputs noise hp]

/-- **Hybrid privacy experiment `Hyb_k` (`main.tex:330-342, 765-766`)**:
Samples `loc ← LocGen(P, L, ℓ)` and i.i.d. `π` noise across `W` registers, embeds the first `k`
secret positions via `embedBitsHybrid k`, evaluates `C` uniformly to obtain `M''`, runs `A` on
`(M', M'')`, and outputs `true` iff `p* ∈ ⋃_j L_j`. -/
@[expose] noncomputable def privacyHybridGame {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (covers : Fin W → D)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (C : DCMCircuit M W)
    (A : (Fin W → D) × (Fin W → D) → PMF P) (k : ℕ) : PMF Bool :=
  (locGenPMF P L ℓ hcap).bind fun loc ↦
    (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P ↦ π))).bind
      fun noise ↦
        let m' : Fin W → D := fun w ↦
          writeBitMap M (covers w) (embedBitsHybrid k loc (inputs w) (noise w))
        let m'' : Fin W → D := applyCircuitUniform M C m'
        (A (m', m'')).map fun pStar ↦ decide (pStar ∈ allSecretPos loc)

/-- **Definition 4 (Computational Privacy Game, `def:privacy-game`, `main.tex:330-342`)**:
The real experiment `Hyb_{L * ℓ}`. -/
@[expose] noncomputable def privacyGame {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (covers : Fin W → D)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (C : DCMCircuit M W)
    (A : (Fin W → D) × (Fin W → D) → PMF P) : PMF Bool :=
  privacyHybridGame M π hcap covers inputs C A (L * ℓ)

/-- Win probability `Pr[A wins]` in the computational privacy game. -/
@[expose] noncomputable def privacyWinProb {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (covers : Fin W → D)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (C : DCMCircuit M W)
    (A : (Fin W → D) × (Fin W → D) → PMF P) : ℝ :=
  (privacyGame M π hcap covers inputs C A true).toReal

/-- Explicit nested-bind expansion of `privacyWinProb`. -/
theorem privacyWinProb_eq_bind_toReal {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (covers : Fin W → D)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (C : DCMCircuit M W)
    (A : (Fin W → D) × (Fin W → D) → PMF P) :
    privacyWinProb M π hcap covers inputs C A =
      (((locGenPMF P L ℓ hcap).bind fun loc ↦
          (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
            Cslib.Probability.PMF.pi (fun _ : P ↦ π))).bind fun noise ↦
            let m' : Fin W → D := fun w ↦
              writeBitMap M (covers w) (embedBitsHybrid (L * ℓ) loc (inputs w) (noise w))
            let m'' : Fin W → D := applyCircuitUniform M C m'
            (A (m', m'')).map fun pStar ↦ decide (pStar ∈ allSecretPos loc)) true).toReal := rfl

/-- **Definition 5 (Privacy Advantage, `def:priv-advantage`, `main.tex:344-350`)**:
`Adv_priv^A(n, L, ℓ) = Pr[A wins] - L * ℓ / n`. -/
@[expose] noncomputable def privacyAdvantage {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (covers : Fin W → D)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (C : DCMCircuit M W)
    (A : (Fin W → D) × (Fin W → D) → PMF P) : ℝ :=
  privacyWinProb M π hcap covers inputs C A - (L * ℓ : ℝ) / (Fintype.card P : ℝ)

/-- Privacy advantage equals win probability minus the random-guessing baseline `L * ℓ / |P|`. -/
theorem privacyAdvantage_eq_sub {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (covers : Fin W → D)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (C : DCMCircuit M W)
    (A : (Fin W → D) × (Fin W → D) → PMF P) :
    privacyAdvantage M π hcap covers inputs C A =
      privacyWinProb M π hcap covers inputs C A - (L * ℓ : ℝ) / (Fintype.card P : ℝ) := rfl

/-- **Computational privacy (`main.tex:349`)**: a family of privacy-advantage functions is
negligible in `n`, directly reusing `Cslib.Crypto.Negligible`. -/
def HasComputationalPrivacy (adv : ℕ → ℝ≥0) : Prop :=
  Cslib.Crypto.Negligible adv

/-- Characterization of `HasComputationalPrivacy` via `Cslib.Crypto.Negligible`. -/
theorem hasComputationalPrivacy_iff (adv : ℕ → ℝ≥0) :
    HasComputationalPrivacy adv ↔ Cslib.Crypto.Negligible adv :=
  Iff.rfl

/-! ## Exact `Hyb_0` Win Probability and Theorem 1 (Repaired Hybrid Bound) -/

/-- Helper: mapping `decide (p ∈ allSecretPos loc)` over `locGenPMF` gives `L * ℓ / |P|`. -/
private theorem locGenPMF_decide_mem_toReal {P : Type*} [Fintype P] [DecidableEq P]
    (L ℓ : ℕ) (hcap : L * ℓ ≤ Fintype.card P) (hpos : 0 < Fintype.card P) (p : P) :
    (((locGenPMF P L ℓ hcap).map fun loc ↦ decide (p ∈ allSecretPos loc)) true).toReal =
      (L * ℓ : ℝ) / (Fintype.card P : ℝ) := by
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  rw [← locGenPMF_mem_allSecretPos_prob L ℓ hcap hpos p,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hmap :
      ((locGenPMF P L ℓ hcap).map fun loc ↦ decide (p ∈ allSecretPos loc)) true =
        ∑ loc : OrderedLocations P L ℓ,
          if p ∈ allSecretPos loc then locGenPMF P L ℓ hcap loc else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun loc _ ↦ ?_
    by_cases hp : p ∈ allSecretPos loc <;> simp [hp]
  rw [hmap, ENNReal.toReal_sum (fun loc _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun loc _ ↦ ?_
  by_cases hp : p ∈ allSecretPos loc <;> simp [hp]

/-- **Exact `Hyb_0` Win Probability (`main.tex:765, 780`)**:
In `Hyb_0` (all `n` positions carry i.i.d. `π`-noise independent of `loc`), every adversary `A`
hits a secret position with exact probability `L * ℓ / |P|`. -/
theorem privacyHybridGame_zero_winProb {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (hpos : 0 < Fintype.card P)
    (covers : Fin W → D) (inputs : Fin W → Fin L → Fin ℓ → Bool)
    (C : DCMCircuit M W) (A : (Fin W → D) × (Fin W → D) → PMF P) :
    (privacyHybridGame M π hcap covers inputs C A 0 true).toReal =
      (L * ℓ : ℝ) / (Fintype.card P : ℝ) := by
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  let noiseDist : PMF (Fin W → P → Bool) :=
    Cslib.Probability.PMF.pi (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P ↦ π))
  let outDist : PMF P := noiseDist.bind fun noise ↦
    let m' : Fin W → D := fun w ↦ writeBitMap M (covers w) (noise w)
    let m'' : Fin W → D := applyCircuitUniform M C m'
    A (m', m'')
  have hdecouple :
      privacyHybridGame M π hcap covers inputs C A 0 =
        outDist.bind fun pStar ↦
          (locGenPMF P L ℓ hcap).map fun loc ↦ decide (pStar ∈ allSecretPos loc) := by
    unfold privacyHybridGame
    have hsimp :
        (fun loc : OrderedLocations P L ℓ ↦
          noiseDist.bind fun noise ↦
            let m' : Fin W → D := fun w ↦
              writeBitMap M (covers w) (embedBitsHybrid 0 loc (inputs w) (noise w))
            let m'' : Fin W → D := applyCircuitUniform M C m'
            (A (m', m'')).map fun pStar ↦ decide (pStar ∈ allSecretPos loc)) =
          (fun loc : OrderedLocations P L ℓ ↦
            outDist.map fun pStar ↦ decide (pStar ∈ allSecretPos loc)) := by
      funext loc
      simp only [outDist, embedBitsHybrid_zero, PMF.map_bind]
    change (locGenPMF P L ℓ hcap).bind _ = _
    rw [hsimp]
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    rfl
  rw [hdecouple, Cslib.Probability.PMF.bind_apply_toReal]
  have hterm :
      ∀ pStar : P,
        (outDist pStar).toReal *
            (((locGenPMF P L ℓ hcap).map fun loc ↦ decide (pStar ∈ allSecretPos loc)) true).toReal =
          (outDist pStar).toReal * ((L * ℓ : ℝ) / (Fintype.card P : ℝ)) := by
    intro pStar
    rw [locGenPMF_decide_mem_toReal L ℓ hcap hpos pStar]
  rw [Finset.sum_congr rfl fun pStar _ ↦ hterm pStar, ← Finset.sum_mul,
    Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **Theorem 1 (Repaired Hybrid Bound, `thm:privacy`, `main.tex:503-515`, App. A.1 `757-790`)**:
If each adjacent hybrid step `Hyb_k → Hyb_{k+1}` (`0 ≤ k < L * ℓ`) changes the adversary's
win probability by at most `ε`, then `|Adv_priv^A(n, L, ℓ)| ≤ L * ℓ * ε`, restoring the factor
`ℓ` derived in Appendix A.1 (`main.tex:787`) and dropped in the main text (`main.tex:507`). -/
theorem privacy_hybrid_bound {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (hpos : 0 < Fintype.card P)
    (covers : Fin W → D) (inputs : Fin W → Fin L → Fin ℓ → Bool)
    (C : DCMCircuit M W) (A : (Fin W → D) × (Fin W → D) → PMF P)
    {ε : ℝ}
    (hstep : ∀ k : Fin (L * ℓ),
      |(privacyHybridGame M π hcap covers inputs C A (k.1 + 1) true).toReal -
        (privacyHybridGame M π hcap covers inputs C A k.1 true).toReal| ≤ ε) :
    |privacyAdvantage M π hcap covers inputs C A| ≤ (L * ℓ : ℝ) * ε := by
  unfold privacyAdvantage privacyWinProb privacyGame
  rw [← privacyHybridGame_zero_winProb M π hcap hpos covers inputs C A]
  let f : ℕ → ℝ := fun k ↦ (privacyHybridGame M π hcap covers inputs C A k true).toReal
  have htelesc : f (L * ℓ) - f 0 = ∑ k ∈ Finset.range (L * ℓ), (f (k + 1) - f k) := by
    induction (L * ℓ) with
    | zero => simp only [sub_self, Finset.range_zero, Finset.sum_empty]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  change |f (L * ℓ) - f 0| ≤ (L * ℓ : ℝ) * ε
  rw [htelesc]
  calc
    |∑ k ∈ Finset.range (L * ℓ), (f (k + 1) - f k)|
      ≤ ∑ k ∈ Finset.range (L * ℓ), |f (k + 1) - f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (L * ℓ), ε := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact hstep ⟨k, Finset.mem_range.mp hk⟩
    _ = (L * ℓ : ℝ) * ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]

/-- One-sided form of the repaired Theorem 1 hybrid bound: `Adv_priv ≤ L * ℓ * ε`. -/
theorem privacy_hybrid_bound_le {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (hpos : 0 < Fintype.card P)
    (covers : Fin W → D) (inputs : Fin W → Fin L → Fin ℓ → Bool)
    (C : DCMCircuit M W) (A : (Fin W → D) × (Fin W → D) → PMF P)
    {ε : ℝ}
    (hstep : ∀ k : Fin (L * ℓ),
      |(privacyHybridGame M π hcap covers inputs C A (k.1 + 1) true).toReal -
        (privacyHybridGame M π hcap covers inputs C A k.1 true).toReal| ≤ ε) :
    privacyAdvantage M π hcap covers inputs C A ≤ (L * ℓ : ℝ) * ε :=
  (le_abs_self _).trans (privacy_hybrid_bound M π hcap hpos covers inputs C A hstep)

/-- **Asymptotic Negligibility (Theorem 1 / Appendix A.1, `main.tex:789`)**:
If `L(n) * ℓ(n)` is polynomially bounded and `ε(n)` is negligible, then any privacy advantage
bounded by `L(n) * ℓ(n) * ε(n)` satisfies `HasComputationalPrivacy`. -/
theorem privacy_negligible_of_step_negligible {L ℓ : ℕ → ℕ} {ε adv : ℕ → ℝ≥0}
    (hpoly : Cslib.PolynomiallyBounded (fun n ↦ L n * ℓ n))
    (hε : Cslib.Crypto.Negligible ε)
    (hbound : ∀ n, adv n ≤ ((L n * ℓ n : ℕ) : ℝ≥0) * ε n) :
    HasComputationalPrivacy adv :=
  Cslib.Crypto.negligible_of_le (hε.polynomiallyBounded_mul hpoly) hbound

/-- **Perfect Hiding Under `π`-Distributed Secret Inputs**:
If secret inputs are drawn i.i.d. from `π` (matching background noise), then for every
adversary `A`, the expected win probability equals `L * ℓ / |P|` and the privacy advantage is
identically `0`. -/
theorem privacyAdvantage_eq_zero_of_iid_secrets {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (hpos : 0 < Fintype.card P)
    (covers : Fin W → D) (C : DCMCircuit M W)
    (A : (Fin W → D) × (Fin W → D) → PMF P) :
    let inpDist : PMF (Fin W → Fin L → Fin ℓ → Bool) :=
      Cslib.Probability.PMF.pi (fun _ : Fin W ↦
        Cslib.Probability.PMF.pi (fun _ : Fin L ↦
          Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π)))
    ((inpDist.bind fun inputs ↦ privacyGame M π hcap covers inputs C A) true).toReal -
      (L * ℓ : ℝ) / (Fintype.card P : ℝ) = 0 := by
  intro inpDist
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  -- Embedding i.i.d. `π` inputs into i.i.d. `π` noise at any fixed `loc` yields i.i.d. `π` on `P`.
  have hembed_iid :
      ∀ (loc : OrderedLocations P L ℓ),
        ((Cslib.Probability.PMF.pi (fun _ : Fin L ↦
            Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π))).bind fun x ↦
          (Cslib.Probability.PMF.pi (fun _ : P ↦ π)).map fun noise ↦
            embedBits loc x noise) =
          Cslib.Probability.PMF.pi (fun _ : P ↦ π) := by
    intro loc
    ext bits
    rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply]
    let x₀ : Fin L → Fin ℓ → Bool := fun j i ↦ bits (loc (j, i))
    rw [tsum_eq_single x₀]
    · have hmap :
          ((Cslib.Probability.PMF.pi (fun _ : P ↦ π)).map fun noise ↦
              embedBits loc x₀ noise) bits =
            ∏ p ∈ (Finset.univ : Finset P) \ allSecretPos loc, π (bits p) := by
        rw [PMF.map_apply, tsum_fintype]
        have hcond :
            ∀ noise : P → Bool,
              (bits = embedBits loc x₀ noise) ↔
                ∀ p ∈ (Finset.univ : Finset P) \ allSecretPos loc, noise p = bits p := by
          intro noise
          constructor
          · intro heq p hp
            have hnot : p ∉ allSecretPos loc := (Finset.mem_sdiff.mp hp).2
            have := congrFun heq p
            rw [embedBits_of_notMem loc x₀ noise hnot] at this
            exact this.symm
          · intro hagree
            funext p
            by_cases hp : p ∈ allSecretPos loc
            · obtain ⟨⟨j, i⟩, rfl⟩ := mem_allSecretPos_iff.mp hp
              rw [embedBits_loc]
            · rw [embedBits_of_notMem loc x₀ noise hp]
              exact (hagree p (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩)).symm
        let eqNoise : (P → Bool) ≃ ((allSecretPos loc → Bool) ×
            ({p : P // p ∉ allSecretPos loc} → Bool)) :=
          { toFun := fun f ↦ (fun u ↦ f u.1, fun u ↦ f u.1)
            invFun := fun p q ↦ if hq : q ∈ allSecretPos loc then p.1 ⟨q, hq⟩
              else p.2 ⟨q, hq⟩
            left_inv := fun f ↦ by funext q; dsimp only; split_ifs <;> rfl
            right_inv := fun ⟨a, b⟩ ↦ by
              ext u
              · simp only [u.2, ↓reduceDIte]
              · simp only [u.2, ↓reduceDIte] }
        trans (∑ noise : P → Bool,
            if ∀ p ∈ (Finset.univ : Finset P) \ allSecretPos loc, noise p = bits p then
              (∏ p ∈ allSecretPos loc, π (noise p)) *
              (∏ p ∈ (Finset.univ : Finset P) \ allSecretPos loc, π (bits p)) else 0)
        · refine Finset.sum_congr rfl fun noise _ ↦ ?_
          split_ifs with h1 h2 h2
          · rw [Cslib.Probability.PMF.pi_apply]
            have hpart :
                ∏ p : P, π (noise p) =
                  (∏ p ∈ allSecretPos loc, π (noise p)) *
                  (∏ p ∈ (Finset.univ : Finset P) \ allSecretPos loc, π (noise p)) := by
              rw [← Finset.prod_union disjoint_sdiff_self_right,
                Finset.union_sdiff_of_subset (Finset.subset_univ _)]
            rw [hpart]
            congr 1
            exact Finset.prod_congr rfl fun p hp ↦ by rw [h2 p hp]
          · exact absurd ((hcond noise).mp h1) h2
          · exact absurd ((hcond noise).mpr h2) h1
          · rfl
        rw [← Equiv.sum_comp eqNoise.symm, Fintype.sum_prod_type]
        let b₀ : {p : P // p ∉ allSecretPos loc} → Bool := fun u ↦ bits u.1
        have houter :
            ∀ a : allSecretPos loc → Bool,
              (∑ b : {p : P // p ∉ allSecretPos loc} → Bool,
                if ∀ p ∈ (Finset.univ : Finset P) \ allSecretPos loc,
                    eqNoise.symm (a, b) p = bits p then
                  (∏ p ∈ allSecretPos loc, π (eqNoise.symm (a, b) p)) *
                  (∏ p ∈ (Finset.univ : Finset P) \ allSecretPos loc, π (bits p)) else 0) =
                (∏ u : allSecretPos loc, π (a u)) *
                  (∏ p ∈ (Finset.univ : Finset P) \ allSecretPos loc, π (bits p)) := by
          intro a
          rw [Finset.sum_eq_single b₀]
          · have hok : ∀ p ∈ (Finset.univ : Finset P) \ allSecretPos loc,
                eqNoise.symm (a, b₀) p = bits p := by
              intro p hp
              have hnot : p ∉ allSecretPos loc := (Finset.mem_sdiff.mp hp).2
              simp only [eqNoise, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, b₀]
            rw [ite_eq_left_iff.mpr fun hc ↦ absurd hok hc]
            congr 1
            rw [← Finset.prod_attach (allSecretPos loc)]
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            simp only [eqNoise, Equiv.coe_fn_symm_mk, u.2, ↓reduceDIte]
          · intro b _ hb
            have hnot_all : ¬ ∀ p ∈ (Finset.univ : Finset P) \ allSecretPos loc,
                eqNoise.symm (a, b) p = bits p := by
              intro hall
              apply hb
              funext u
              have hmem : u.1 ∈ (Finset.univ : Finset P) \ allSecretPos loc :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩
              have hu := hall u.1 hmem
              simpa only [eqNoise, Equiv.coe_fn_symm_mk, u.2, ↓reduceDIte] using hu
            simp only [hnot_all, ↓reduceIte]
          · intro hmem; exact absurd (Finset.mem_univ b₀) hmem
        rw [Finset.sum_congr rfl fun a _ ↦ houter a, ← Finset.sum_mul]
        have hsum_one :
            (∑ a : allSecretPos loc → Bool, ∏ u : allSecretPos loc, π (a u)) = 1 := by
          have := (Cslib.Probability.PMF.pi (fun _ : allSecretPos loc ↦ π)).tsum_coe
          rw [tsum_fintype] at this
          simpa only [Cslib.Probability.PMF.pi_apply] using this
        rw [hsum_one, one_mul]
      rw [hmap]
      have hx₀_prob :
          Cslib.Probability.PMF.pi (fun _ : Fin L ↦
              Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π)) x₀ =
            ∏ p ∈ allSecretPos loc, π (bits p) := by
        rw [Cslib.Probability.PMF.pi_apply]
        have hinner :
            (∏ j : Fin L, Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π) (x₀ j)) =
              ∏ x : Fin L × Fin ℓ, π (bits (loc x)) := by
          simp only [Cslib.Probability.PMF.pi_apply, x₀]
          rw [← Fintype.prod_prod_type']
        rw [hinner, prod_allSecretPos]
      rw [hx₀_prob, ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    · intro x hx
      have h0 :
          ((Cslib.Probability.PMF.pi (fun _ : P ↦ π)).map fun noise ↦
              embedBits loc x noise) bits = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun noise ↦ ?_
        have hne : bits ≠ embedBits loc x noise := by
          intro heq
          apply hx
          funext j i
          have := congrFun heq (loc (j, i))
          rw [embedBits_loc] at this
          exact this.symm
        simp only [hne, ↓reduceIte]
      rw [h0, mul_zero]
  have hgame_eq :
      (inpDist.bind fun inputs ↦ privacyGame M π hcap covers inputs C A) =
        privacyHybridGame M π hcap covers (fun _ _ _ ↦ false) C A 0 := by
    unfold privacyGame privacyHybridGame
    rw [PMF.bind_comm]
    congr 1
    funext loc
    have hreg :
        (inpDist.bind fun inputs ↦
          (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
              Cslib.Probability.PMF.pi (fun _ : P ↦ π))).map fun noise w ↦
            embedBits loc (inputs w) (noise w)) =
          Cslib.Probability.PMF.pi (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P ↦ π)) := by
      have hpair :
          (inpDist.bind fun inputs ↦
            (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
                Cslib.Probability.PMF.pi (fun _ : P ↦ π))).map fun noise w ↦
              embedBits loc (inputs w) (noise w)) =
            Cslib.Probability.PMF.pi (fun _ : Fin W ↦
              (Cslib.Probability.PMF.pi (fun _ : Fin L ↦
                Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π))).bind fun x ↦
                  (Cslib.Probability.PMF.pi (fun _ : P ↦ π)).map fun noise ↦
                    embedBits loc x noise) := by
        rw [Cslib.Probability.PMF.pi_bind]
        congr 1
        funext inputs
        exact (Cslib.Probability.PMF.pi_map
          (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P ↦ π))
          (fun w noise ↦ embedBits loc (inputs w) noise)).symm
      rw [hpair]
      congr 1
      funext _
      exact hembed_iid loc
    let post : (Fin W → P → Bool) → PMF Bool := fun bits ↦
      let m' : Fin W → D := fun w ↦ writeBitMap M (covers w) (bits w)
      let m'' : Fin W → D := applyCircuitUniform M C m'
      (A (m', m'')).map fun pStar ↦ decide (pStar ∈ allSecretPos loc)
    have hlhs :
        (inpDist.bind fun inputs ↦
          (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
              Cslib.Probability.PMF.pi (fun _ : P ↦ π))).bind fun noise ↦
            let m' : Fin W → D := fun w ↦
              writeBitMap M (covers w) (embedBitsHybrid (L * ℓ) loc (inputs w) (noise w))
            let m'' : Fin W → D := applyCircuitUniform M C m'
            (A (m', m'')).map fun pStar ↦ decide (pStar ∈ allSecretPos loc)) =
          (inpDist.bind fun inputs ↦
            (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
                Cslib.Probability.PMF.pi (fun _ : P ↦ π))).map fun noise w ↦
              embedBits loc (inputs w) (noise w)).bind post := by
      rw [PMF.bind_bind]
      congr 1
      funext inputs
      rw [PMF.bind_map]
      congr 1
      funext noise
      simp only [post, embedBitsHybrid_full, Function.comp_apply]
    have hrhs :
        ((Cslib.Probability.PMF.pi (fun _ : Fin W ↦
            Cslib.Probability.PMF.pi (fun _ : P ↦ π))).bind fun noise ↦
          let m' : Fin W → D := fun w ↦
            writeBitMap M (covers w) (embedBitsHybrid 0 loc (fun _ _ ↦ false) (noise w))
          let m'' : Fin W → D := applyCircuitUniform M C m'
          (A (m', m'')).map fun pStar ↦ decide (pStar ∈ allSecretPos loc)) =
          (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
            Cslib.Probability.PMF.pi (fun _ : P ↦ π))).bind post := by
      congr 1
      funext noise
      simp only [post, embedBitsHybrid_zero]
    rw [hlhs, hreg, hrhs]
  rw [hgame_eq, privacyHybridGame_zero_winProb M π hcap hpos covers _ C A, sub_self]

/-! ## Exact Single-Position Privacy Analysis (`L = 1, ℓ = 1`, `π = Ber(1/2)`) -/

/-- Deterministic adversary for the single-register (`W = 1`) privacy game that scans the
medium's bits and outputs a position whose bit equals `target` (or a default position if none
matches). -/
@[expose] noncomputable def firstMatchingPosAdversary {D P : Type*} {κ : ℕ}
    [Fintype P] (M : DeniableComputationMedium D P κ) (hpos : 0 < Fintype.card P)
    (target : Bool) : (Fin 1 → D) × (Fin 1 → D) → PMF P := by
  classical
  have _ : Nonempty P := Fintype.card_pos_iff.mp hpos
  exact fun pair ↦
    let m' := pair.1 0
    if h : ∃ p : P, M.read m' p = target then
      PMF.pure h.choose
    else
      PMF.pure (Classical.arbitrary P)

/-- Whenever some position in `pair.1 0` reads `target`, `firstMatchingPosAdversary` outputs a
deterministic point mass at a matching position `p₀`. -/
theorem firstMatchingPosAdversary_eq_pure_of_exists {D P : Type*} {κ : ℕ}
    [Fintype P] (M : DeniableComputationMedium D P κ) (hpos : 0 < Fintype.card P)
    (target : Bool) (pair : (Fin 1 → D) × (Fin 1 → D))
    (hex : ∃ p : P, M.read (pair.1 0) p = target) :
    ∃ p₀ : P, M.read (pair.1 0) p₀ = target ∧
      firstMatchingPosAdversary M hpos target pair = PMF.pure p₀ := by
  classical
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  simp only [firstMatchingPosAdversary, hex, ↓reduceDIte]

/-- Shared exact sum formula for the `L = 1, ℓ = 1, W = 1` privacy game under fair-coin noise
`Ber(1/2)` and deterministic secret bit `s`. -/
private theorem singlePos_privacyWinProb_eq_sum {D P : Type*} {κ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ)
    (hpos : 0 < Fintype.card P)
    (covers : Fin 1 → D) (s : Bool)
    (A : (Fin 1 → D) × (Fin 1 → D) → PMF P) :
    let hcap : 1 * 1 ≤ Fintype.card P := by omega
    let mkView : (P → Bool) → (Fin 1 → D) × (Fin 1 → D) := fun bits ↦
      let m' : Fin 1 → D := fun w ↦ writeBitMap M (covers w) bits
      (m', m')
    privacyWinProb M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
        (fun _ _ _ ↦ s) [] A =
      (1 / (Fintype.card P : ℝ)) * (2 : ℝ)⁻¹ ^ (Fintype.card P - 1) *
        ∑ bits : P → Bool,
          ∑ p : P, if bits p = s then (A (mkView bits) p).toReal else 0 := by
  intro hcap mkView
  classical
  have _ : Nonempty P := Fintype.card_pos_iff.mp hpos
  have _ : Nonempty (OrderedLocations P 1 1) := nonempty_orderedLocations hcap
  let locEquiv : OrderedLocations P 1 1 ≃ P :=
    { toFun := fun loc ↦ loc (0, 0)
      invFun := fun p ↦ ⟨fun _ ↦ p, fun a b _ ↦
        Prod.ext (Subsingleton.elim a.1 b.1) (Subsingleton.elim a.2 b.2)⟩
      left_inv := fun loc ↦ by
        ext ⟨j, i⟩
        have hj : j = 0 := Subsingleton.elim j 0
        have hi : i = 0 := Subsingleton.elim i 0
        subst hj; subst hi; rfl
      right_inv := fun _ ↦ rfl }
  let regEquiv : (Fin 1 → P → Bool) ≃ (P → Bool) :=
    { toFun := fun f ↦ f 0
      invFun := fun g _ ↦ g
      left_inv := fun f ↦ by funext w; rw [Subsingleton.elim w 0]
      right_inv := fun _ ↦ rfl }
  have hstep1 :
      privacyWinProb M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
          (fun _ _ _ ↦ s) [] A =
        ∑ p : P, (1 / (Fintype.card P : ℝ)) *
          ∑ bits : P → Bool,
            (if bits p = s then (2 : ℝ)⁻¹ ^ (Fintype.card P - 1) else 0) *
              (A (mkView bits) p).toReal := by
    unfold privacyWinProb privacyGame privacyHybridGame
    rw [Cslib.Probability.PMF.bind_apply_toReal, ← Equiv.sum_comp locEquiv.symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hloc_prob :
        (locGenPMF P 1 1 hcap (locEquiv.symm p)).toReal = 1 / (Fintype.card P : ℝ) := by
      rw [locGenPMF_apply, Fintype.card_congr locEquiv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        one_div]
    rw [hloc_prob]
    congr 1
    rw [Cslib.Probability.PMF.bind_apply_toReal, ← Equiv.sum_comp regEquiv.symm]
    have hnoise_prob :
        ∀ noise : P → Bool,
          ((Cslib.Probability.PMF.pi fun _ : Fin 1 ↦
              Cslib.Probability.PMF.pi fun _ : P ↦
                Cslib.Probability.PMF.coin halfUnitInterval) (regEquiv.symm noise)).toReal =
            (2 : ℝ)⁻¹ ^ Fintype.card P := by
      intro noise
      simp only [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_one, regEquiv, Equiv.coe_fn_symm_mk]
      simp only [coin_halfUnitInterval, Finset.prod_const, Finset.card_univ]
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div]
    have hstep_val :
        ∀ noise : P → Bool,
          (((A (fun w ↦ writeBitMap M (covers w)
                (embedBitsHybrid (1 * 1) (locEquiv.symm p) (fun _ _ ↦ s)
                  (regEquiv.symm noise w)),
              applyCircuitUniform M [] fun w ↦ writeBitMap M (covers w)
                (embedBitsHybrid (1 * 1) (locEquiv.symm p) (fun _ _ ↦ s)
                  (regEquiv.symm noise w)))).map fun pStar ↦
                decide (pStar ∈ allSecretPos (locEquiv.symm p))) true).toReal =
            (A (mkView (Function.update noise p s)) p).toReal := by
      intro noise
      have hemb : ∀ w : Fin 1,
          embedBitsHybrid (1 * 1) (locEquiv.symm p) (fun _ _ ↦ s) (regEquiv.symm noise w) =
            Function.update noise p s := by
        intro w
        rw [embedBitsHybrid_full]
        funext q
        by_cases hqp : q = p
        · subst hqp
          rw [Function.update_self]
          exact embedBits_loc (locEquiv.symm q) (fun _ _ ↦ s) noise 0 0
        · rw [Function.update_of_ne hqp]
          have hnot : q ∉ allSecretPos (locEquiv.symm p) := by
            rw [mem_allSecretPos_iff]
            rintro ⟨_, hx⟩
            exact hqp hx.symm
          exact embedBits_of_notMem (locEquiv.symm p) (fun _ _ ↦ s) noise hnot
      have hview :
          (fun w ↦ writeBitMap M (covers w)
              (embedBitsHybrid (1 * 1) (locEquiv.symm p) (fun _ _ ↦ s) (regEquiv.symm noise w)),
            applyCircuitUniform M [] fun w ↦ writeBitMap M (covers w)
              (embedBitsHybrid (1 * 1) (locEquiv.symm p) (fun _ _ ↦ s) (regEquiv.symm noise w))) =
            mkView (Function.update noise p s) := by
        simp only [applyCircuitUniform_nil, hemb, mkView]
      rw [hview, PMF.map_apply, tsum_eq_single p]
      · have hmem : p ∈ allSecretPos (locEquiv.symm p) :=
          mem_allSecretPos_iff.mpr ⟨(0, 0), rfl⟩
        simp only [hmem, decide_true, ↓reduceIte]
      · intro q hq
        have hnot : q ∉ allSecretPos (locEquiv.symm p) := by
          rw [mem_allSecretPos_iff]
          rintro ⟨_, hx⟩
          exact hq hx.symm
        simp only [hnot, decide_false, Bool.true_eq_false, ↓reduceIte]
    rw [Finset.sum_congr rfl fun noise _ ↦ by rw [hnoise_prob noise, hstep_val noise]]
    have hfiber :
        ∀ bits : P → Bool,
          (∑ noise : P → Bool with Function.update noise p s = bits,
              (2 : ℝ)⁻¹ ^ Fintype.card P * (A (mkView (Function.update noise p s)) p).toReal) =
            (if bits p = s then (2 : ℝ)⁻¹ ^ (Fintype.card P - 1) else 0) *
              (A (mkView bits) p).toReal := by
      intro bits
      by_cases hb : bits p = s
      · simp only [hb, ↓reduceIte]
        have hpair :
            Finset.univ.filter (fun noise : P → Bool ↦ Function.update noise p s = bits) =
              {Function.update bits p false, Function.update bits p true} := by
          ext noise
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hupd
            cases hnp : noise p
            · left
              funext q
              by_cases hqp : q = p
              · subst hqp; simp only [Function.update_self, hnp]
              · have := congrFun hupd q
                simpa only [Function.update_of_ne hqp] using this
            · right
              funext q
              by_cases hqp : q = p
              · subst hqp; simp only [Function.update_self, hnp]
              · have := congrFun hupd q
                simpa only [Function.update_of_ne hqp] using this
          · rintro (rfl | rfl) <;>
            · funext q
              by_cases hqp : q = p
              · subst hqp; simp only [Function.update_self, hb]
              · simp only [Function.update_of_ne hqp]
        have hne : Function.update bits p false ≠ Function.update bits p true := by
          intro h
          have := congrFun h p
          simp only [Function.update_self] at this
          exact Bool.false_ne_true this
        rw [hpair, Finset.sum_pair hne]
        have h1 : Function.update (Function.update bits p false) p s = bits := by
          funext q; by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self, hb]
          · simp only [Function.update_of_ne hqp]
        have h2 : Function.update (Function.update bits p true) p s = bits := by
          funext q; by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self, hb]
          · simp only [Function.update_of_ne hqp]
        rw [h1, h2, ← add_mul]
        congr 1
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hm, Nat.succ_sub_one, pow_succ]
        ring
      · simp only [hb, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun noise hmem ↦ ?_
        have hupd := (Finset.mem_filter.mp hmem).2
        have hp := congrFun hupd p
        rw [Function.update_self] at hp
        exact absurd hp.symm hb
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun noise ↦ Function.update noise p s)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun bits _ ↦ hfiber bits
  rw [hstep1, ← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun bits _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> ring

/-- Helper: counting non-all-`(!s)` Boolean maps on `P` gives `2^{|P|} - 1`. -/
private theorem sum_ne_const_bool_card {P : Type*} [Fintype P] [DecidableEq P] (s : Bool) :
    (∑ bits : P → Bool, if bits = (fun _ ↦ !s) then (0 : ℝ) else 1) =
      (2 : ℝ) ^ Fintype.card P - 1 := by
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ
    (fun bits : P → Bool ↦ bits = fun _ ↦ !s)]
  have h1 : (∑ bits ∈ Finset.univ.filter (fun bits : P → Bool ↦ bits = fun _ ↦ !s),
      if bits = (fun _ ↦ !s) then (0 : ℝ) else 1) = 0 := by
    refine Finset.sum_eq_zero fun bits hb ↦ ?_
    have heq := (Finset.mem_filter.mp hb).2
    simp only [heq, ↓reduceIte]
  have h2 : (∑ bits ∈ Finset.univ.filter (fun bits : P → Bool ↦ ¬ bits = fun _ ↦ !s),
      if bits = (fun _ ↦ !s) then (0 : ℝ) else 1) =
      ((Finset.univ.filter (fun bits : P → Bool ↦ bits ≠ fun _ ↦ !s)).card : ℝ) := by
    have hcongr :
        (∑ bits ∈ Finset.univ.filter (fun bits : P → Bool ↦ ¬ bits = fun _ ↦ !s),
            if bits = (fun _ ↦ !s) then (0 : ℝ) else 1) =
          ∑ _bits ∈ Finset.univ.filter (fun bits : P → Bool ↦ bits ≠ fun _ ↦ !s), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun bits hb ↦ ?_
      have hne := (Finset.mem_filter.mp hb).2
      simp only [hne, ↓reduceIte]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, add_zero, h2]
  have hfilt :
      Finset.univ.filter (fun bits : P → Bool ↦ bits ≠ fun _ ↦ !s) =
        Finset.univ.erase (fun _ ↦ !s) := by
    ext bits
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool]
  have hge1 : 1 ≤ 2 ^ Fintype.card P := Nat.one_le_pow (Fintype.card P) 2 (by decide)
  rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- **Exact Bayes-Optimal Single-Position Localization Bound (`L = 1, ℓ = 1`)**:
For any DCM `M` with `n = |P| ≥ 1`, fair-coin noise `Ber(1/2)`, deterministic secret bit `s`,
and EVERY (even computationally unbounded, randomized) adversary `A`,
`Pr[A wins] ≤ 2 * (1 - 2^{-n}) / n`. -/
theorem singlePos_privacyWinProb_le {D P : Type*} {κ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ)
    (hpos : 0 < Fintype.card P)
    (covers : Fin 1 → D) (s : Bool)
    (A : (Fin 1 → D) × (Fin 1 → D) → PMF P) :
    let hcap : 1 * 1 ≤ Fintype.card P := by omega
    privacyWinProb M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
        (fun _ _ _ ↦ s) [] A ≤
      (2 * (1 - (2 : ℝ)⁻¹ ^ Fintype.card P)) / (Fintype.card P : ℝ) := by
  intro hcap
  let mkView : (P → Bool) → (Fin 1 → D) × (Fin 1 → D) := fun bits ↦
    let m' : Fin 1 → D := fun w ↦ writeBitMap M (covers w) bits
    (m', m')
  rw [singlePos_privacyWinProb_eq_sum M hpos covers s A]
  have hterm_le :
      ∀ bits : P → Bool,
        (∑ p : P, if bits p = s then (A (mkView bits) p).toReal else 0) ≤
          if bits = (fun _ ↦ !s) then (0 : ℝ) else 1 := by
    intro bits
    by_cases hall : bits = (fun _ ↦ !s)
    · simp only [hall, ↓reduceIte]
      have hzero : ∀ p : P, (if (!s) = s then (A (mkView (fun _ ↦ !s)) p).toReal else 0) = 0 := by
        intro p; cases s <;> simp
      rw [Finset.sum_congr rfl fun p _ ↦ hzero p, Finset.sum_const_zero]
    · simp only [hall, ↓reduceIte]
      calc
        (∑ p : P, if bits p = s then (A (mkView bits) p).toReal else 0)
          ≤ ∑ p : P, (A (mkView bits) p).toReal := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              split_ifs
              · exact le_rfl
              · exact ENNReal.toReal_nonneg
        _ = 1 := Cslib.Probability.PMF.sum_toReal _
  have hsum_le :
      (∑ bits : P → Bool, ∑ p : P, if bits p = s then (A (mkView bits) p).toReal else 0) ≤
        (2 : ℝ) ^ Fintype.card P - 1 := by
    rw [← sum_ne_const_bool_card (P := P) s]
    exact Finset.sum_le_sum fun bits _ ↦ hterm_le bits
  have hnonneg : (0 : ℝ) ≤ (1 / (Fintype.card P : ℝ)) * (2 : ℝ)⁻¹ ^ (Fintype.card P - 1) := by
    positivity
  have hn_ne : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  calc
    (1 / (Fintype.card P : ℝ)) * (2 : ℝ)⁻¹ ^ (Fintype.card P - 1) *
        (∑ bits : P → Bool, ∑ p : P, if bits p = s then (A (mkView bits) p).toReal else 0)
      ≤ (1 / (Fintype.card P : ℝ)) * (2 : ℝ)⁻¹ ^ (Fintype.card P - 1) *
          ((2 : ℝ) ^ Fintype.card P - 1) :=
        mul_le_mul_of_nonneg_left hsum_le hnonneg
    _ = (2 * (1 - (2 : ℝ)⁻¹ ^ Fintype.card P)) / (Fintype.card P : ℝ) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hm, Nat.succ_sub_one, pow_succ, pow_succ]
        have h2m : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm_ne]
        linarith [h2m]

/-- **Exact Bayes-Optimal Single-Position Advantage Upper Bound (`L = 1, ℓ = 1`)**:
`Adv_priv^A(n, 1, 1) ≤ (1 - 2^{-(n-1)}) / n` for every adversary `A`. -/
theorem singlePos_privacyAdvantage_le {D P : Type*} {κ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ)
    (hpos : 0 < Fintype.card P)
    (covers : Fin 1 → D) (s : Bool)
    (A : (Fin 1 → D) × (Fin 1 → D) → PMF P) :
    let hcap : 1 * 1 ≤ Fintype.card P := by omega
    privacyAdvantage M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
        (fun _ _ _ ↦ s) [] A ≤
      (1 - (2 : ℝ)⁻¹ ^ (Fintype.card P - 1)) / (Fintype.card P : ℝ) := by
  intro hcap
  unfold privacyAdvantage
  have hle := singlePos_privacyWinProb_le M hpos covers s A
  have hcalc :
      (2 * (1 - (2 : ℝ)⁻¹ ^ Fintype.card P)) / (Fintype.card P : ℝ) -
        ((1 : ℕ) * (1 : ℕ) : ℝ) / (Fintype.card P : ℝ) =
      (1 - (2 : ℝ)⁻¹ ^ (Fintype.card P - 1)) / (Fintype.card P : ℝ) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [hm, Nat.succ_sub_one, pow_succ]
    field_simp [hn_ne]
    ring
  linarith

/-- **Exact Attainment by `firstMatchingPosAdversary`**:
For any DCM `M` with `n = |P| ≥ 1`, `W = 1`, `L = 1, ℓ = 1`, deterministic secret bit `s`,
and fair-coin noise `Ber(1/2)`, `firstMatchingPosAdversary M hpos s` achieves exact privacy
advantage `(1 - 2^{-(n-1)}) / n`. -/
theorem singlePos_firstMatchingPos_exact {D P : Type*} {κ : ℕ}
    [Fintype P] [DecidableEq P]
    (M : DeniableComputationMedium D P κ)
    (hpos : 0 < Fintype.card P)
    (covers : Fin 1 → D) (s : Bool) :
    let hcap : 1 * 1 ≤ Fintype.card P := by omega
    privacyAdvantage M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
        (fun _ _ _ ↦ s) [] (firstMatchingPosAdversary M hpos s) =
      (1 - (2 : ℝ)⁻¹ ^ (Fintype.card P - 1)) / (Fintype.card P : ℝ) := by
  intro hcap
  classical
  let mkView : (P → Bool) → (Fin 1 → D) × (Fin 1 → D) := fun bits ↦
    let m' : Fin 1 → D := fun w ↦ writeBitMap M (covers w) bits
    (m', m')
  let A := firstMatchingPosAdversary M hpos s
  have hinner_eq :
      ∀ bits : P → Bool,
        (∑ p : P, if bits p = s then (A (mkView bits) p).toReal else 0) =
          if bits = (fun _ ↦ !s) then (0 : ℝ) else 1 := by
    intro bits
    by_cases hall : bits = (fun _ ↦ !s)
    · simp only [hall, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      cases s <;> simp
    · simp only [hall, ↓reduceIte]
      have hex_bits : ∃ p : P, bits p = s := by
        by_contra hnone
        push Not at hnone
        apply hall
        funext p
        cases hb : bits p <;> cases hs : s <;> simp_all
      have hex_read : ∃ p : P, M.read ((mkView bits).1 0) p = s := by
        obtain ⟨p, hp⟩ := hex_bits
        exact ⟨p, by simp only [mkView, read_writeBitMap, hp]⟩
      let p₀ := hex_read.choose
      have hp₀ : bits p₀ = s := by
        have hspec : M.read ((mkView bits).1 0) p₀ = s := hex_read.choose_spec
        rw [show M.read ((mkView bits).1 0) p₀ = bits p₀ from
          read_writeBitMap M (covers 0) bits p₀] at hspec
        exact hspec
      have hA_eq : A (mkView bits) = PMF.pure p₀ := by
        simp only [A, firstMatchingPosAdversary, hex_read, ↓reduceDIte, p₀]
      rw [hA_eq, Finset.sum_eq_single p₀]
      · simp only [hp₀, ↓reduceIte, PMF.pure_apply_self, ENNReal.toReal_one]
      · intro p _ hne
        simp only [PMF.pure_apply, hne, ↓reduceIte, ENNReal.toReal_zero, ite_self]
      · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
  unfold privacyAdvantage
  rw [singlePos_privacyWinProb_eq_sum M hpos covers s A,
    Finset.sum_congr rfl fun bits _ ↦ hinner_eq bits, sum_ne_const_bool_card (P := P) s]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h2m : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  rw [hm, Nat.succ_sub_one, pow_succ]
  field_simp [hm_ne]
  linarith [h2m]

end Papers.arxiv_2605_01985

end
