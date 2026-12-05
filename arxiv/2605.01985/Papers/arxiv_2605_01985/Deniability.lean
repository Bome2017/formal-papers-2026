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
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2605_01985.Privacy

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Plausible Deniability, Coercion Games & Exchangeability (`arXiv:2605.01985`)

Formalizes the plausible deniability definitions and theorems of Ahmad, Rass, and Seyedi,
*"Plausible Deniability in Fully Homomorphic Computation"* (`arXiv:2605.01985`):

- **Definitions 6–7 (`def:coercion-game`, `def:deny-advantage`, `main.tex:357-397`)**:
  `existenceAdvantage` (bridged to `Cslib.Crypto.Game.advantage`), `intentAdvantage`, and
  `HasPlausibleDeniability`.
- **Conditional Uniformity of Unrevealed Positions (App. A.2, `main.tex:820-822`)**:
  `unrevealedLocations_cond_uniform` proves via `Cslib.Probability.PMF.conditionalSnd_uniform_map`
  that conditioned on `t` revealed disjoint `ℓ`-sets, the remaining `L - t` sets are uniformly
  distributed over all valid `(L - t)`-tuples of disjoint `ℓ`-subsets of the residual space of
  size `n - t * ℓ`.
- **Theorem 2 (`thm:existence`, `main.tex:542-552`, App. A.2 `799-831`)**:
  - `existence_hiding_bound`: proves `Adv_exist ≤ (L - t) * ℓ * ε` on the residual medium of
    size `n - t * ℓ`, plus `existence_hiding_zero_of_iid_secrets` (`Adv_exist = 0` when hidden
    bits follow `π`).
  - **Refutation of the image-instantiation negligibility claim (`main.tex:547, 828`)**:
    `existence_majority_exact`, `existence_majority_lower_bound`, and
    `imageExistence_not_negligible` prove that for deterministic hidden bit `true` in `Ber(1/2)`
    noise, the Hamming-weight threshold distinguisher achieves exact advantage
    `Nat.choose (n - 1) ((n - 1) / 2) / 2^n ≥ 1 / (2 * n)`, which is **not** negligible.
- **Theorem 3 (`thm:intent`, `main.tex:559-588`)**:
  - `position_intent_winProb_le` & `position_intent_advantage_zero`: position-only view gives
    zero intent advantage (exact win probability `1 / (L - t)` for guesses in unrevealed indices).
  - `circuitDepthDisparity` and its bounds (`0 ≤ δ ≤ 1`, `= 0` for equal depths, `≤ 1 / m` for
    unit depth spread at max depth `≥ m`, covering `m = 17, 81, 289`).
  - `constant_time_mutualInfo_zero`: `I(T; j*) = 0` via `Cslib.Probability.PMF.mutualInfo`.
  - `intent_hiding_bound`: `Adv_intent ≤ δ_circuit + ε_side`.
- **Definition 8 (`def:plausible-decoy`, `main.tex:603-607`)**: `IsPlausibleDecoy`.
- **Proposition 1 (`prop:exchange`, `main.tex:616-626`, App. A.3 `834-852`)**:
  - `exchangeability_raw_output_counterexample`: refutes literal permutation-invariance of raw
    deterministic outputs (`advantage = 1`, not negligible).
  - `medium_transcript_exchangeable`: exact `0`-advantage exchangeability of the medium
    transcript `(M', M'')` for arbitrary deterministic inputs.
  - `output_vector_exchangeable`: exact `0`-advantage exchangeability of output vectors under
    permutation-invariant (in particular i.i.d.) scenario distributions.
-/

public section

namespace Papers.arxiv_2605_01985

open scoped NNReal ENNReal

/-! ## Definitions 6–7: Existence & Intent Advantages (`main.tex:357-397`) -/

/-- **Equation (5) (`eq:adv-exist`, `main.tex:384-388`)**:
Existence-distinguishing advantage `|Pr[A(Exp₁) = 1] - Pr[A(Exp₀) = 1]|`. -/
@[expose] noncomputable def existenceAdvantage {View : Type*}
    (exp0 exp1 : PMF View) (A : View → PMF Bool) : ℝ :=
  |(exp1.bind A true).toReal - (exp0.bind A true).toReal|

/-- Exact bridge between `existenceAdvantage` and `Cslib.Crypto.Game.advantage`. -/
theorem existenceAdvantage_eq_game_advantage {View : Type*}
    (exp0 exp1 : PMF View) (A : View → PMF Bool) :
    existenceAdvantage exp0 exp1 A =
      (Cslib.Crypto.Game.advantage (exp1.bind A) (exp0.bind A) : ℝ) := by
  unfold existenceAdvantage
  rw [Cslib.Crypto.Game.coe_advantage]
  rfl

/-- **Equation (6) (`eq:adv-intent`, `main.tex:391-394`)**:
Intent-distinguishing advantage `Pr[j' = j*] - 1 / (L - t)` among the `L - t` unrevealed
scenarios. -/
@[expose] noncomputable def intentAdvantage (L t : ℕ) (winProb : ℝ) : ℝ :=
  winProb - 1 / ((L - t : ℕ) : ℝ)

/-- **Plausible deniability (`main.tex:396`)**: both existence and intent advantages are
negligible in `n`. -/
def HasPlausibleDeniability (advExist advIntent : ℕ → ℝ≥0) : Prop :=
  Cslib.Crypto.Negligible advExist ∧ Cslib.Crypto.Negligible advIntent

/-- Characterization of `HasPlausibleDeniability`. -/
theorem hasPlausibleDeniability_iff (advExist advIntent : ℕ → ℝ≥0) :
    HasPlausibleDeniability advExist advIntent ↔
      Cslib.Crypto.Negligible advExist ∧ Cslib.Crypto.Negligible advIntent :=
  Iff.rfl

/-! ## Conditional Uniformity of Unrevealed Positions (App. A.2, `main.tex:820-822`) -/

/-- Extract the first `t` (revealed) scenario position sets from an `L`-scenario location
assignment (`t ≤ L`). -/
@[expose] def revealedPrefix {P : Type*} {L t ℓ : ℕ} (ht : t ≤ L)
    (loc : OrderedLocations P L ℓ) : OrderedLocations P t ℓ :=
  ⟨fun x ↦ loc (Fin.castLE ht x.1, x.2), fun a b h ↦ by
    have hab := loc.injective h
    exact Prod.ext (Fin.castLE_injective ht (Prod.mk.inj hab).1) (Prod.mk.inj hab).2⟩

/-- Residual position space `P \ ⋃_{i=1}^t L_{j_i}` remaining after revealing `rev`. -/
abbrev ResidualPos {P : Type*} {t ℓ : ℕ} (rev : OrderedLocations P t ℓ) :=
  {p : P // p ∉ allSecretPos rev}

/-- Exact cardinality of the residual position space is `n' = |P| - t * ℓ` (`main.tex:810`). -/
theorem residualPos_card {P : Type*} [Fintype P] [DecidableEq P] {t ℓ : ℕ}
    (rev : OrderedLocations P t ℓ) :
    Fintype.card (ResidualPos rev) = Fintype.card P - t * ℓ := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype, Finset.filter_mem_eq_inter,
    Finset.univ_inter, allSecretPos_card]

/-- Extract the `L - t` unrevealed scenario position sets inside
`ResidualPos (revealedPrefix ht loc)`. -/
@[expose] def unrevealedSuffix {P : Type*} {L t ℓ : ℕ} (ht : t ≤ L)
    (loc : OrderedLocations P L ℓ) :
    OrderedLocations (ResidualPos (revealedPrefix ht loc)) (L - t) ℓ :=
  ⟨fun x ↦
      ⟨loc (⟨t + x.1.1, by omega⟩, x.2), by
        intro hmem
        obtain ⟨⟨j, i⟩, hj⟩ := mem_allSecretPos_iff.mp hmem
        have h1 := (Prod.mk.inj (loc.injective hj)).1
        have hval := congrArg Fin.val h1
        simp only [Fin.val_castLE] at hval
        omega⟩,
    fun a b h ↦ by
      have hab := loc.injective (congrArg Subtype.val h)
      have h1 : a.1.1 = b.1.1 := by
        have hv := congrArg Fin.val (Prod.mk.inj hab).1
        dsimp only at hv
        omega
      exact Prod.ext (Fin.ext h1) (Prod.mk.inj hab).2⟩

/-- Transport a residual position across an equality of revealed prefixes. -/
@[expose] def castResidualPos {P : Type*} {t ℓ : ℕ}
    {r₁ r₂ : OrderedLocations P t ℓ} (h : r₁ = r₂) :
    ResidualPos r₁ ↪ ResidualPos r₂ :=
  ⟨fun u ↦ ⟨u.1, h ▸ u.2⟩, fun _ _ heq ↦
    Subtype.ext (congrArg (Subtype.val : ResidualPos r₂ → P) heq)⟩

/-- **Appendix A.2 Conditional Uniformity (`main.tex:820-822`)**:
Given any fixed `t` revealed disjoint position sets `rev : OrderedLocations P t ℓ`, the
conditional distribution of the remaining `L - t` unrevealed position sets (under `LocGen`)
is **uniform** over all valid `(L - t)`-tuples of pairwise disjoint `ℓ`-subsets of the residual
space `ResidualPos rev` (of size `n - t * ℓ`). -/
theorem unrevealedLocations_cond_uniform {P : Type*} [Fintype P] [DecidableEq P]
    {L t ℓ : ℕ} (ht : t ≤ L) (hcap : L * ℓ ≤ Fintype.card P)
    (rev : OrderedLocations P t ℓ) :
    have hcap_res : (L - t) * ℓ ≤ Fintype.card (ResidualPos rev) := by
      rw [residualPos_card]
      have hmul : t * ℓ + (L - t) * ℓ = L * ℓ := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' ht]
      omega
    (Cslib.Probability.PMF.conditionalSnd
      ((locGenPMF P L ℓ hcap).map fun loc ↦ (revealedPrefix ht loc, loc)) rev).map
        (fun loc ↦
          if h : revealedPrefix ht loc = rev then
            (unrevealedSuffix ht loc).trans (castResidualPos h)
          else
            Classical.choice (nonempty_orderedLocations hcap_res)) =
      locGenPMF (ResidualPos rev) (L - t) ℓ hcap_res := by
  intro hcap_res
  have _ : Nonempty (OrderedLocations P L ℓ) := nonempty_orderedLocations hcap
  have _ : Nonempty (OrderedLocations (ResidualPos rev) (L - t) ℓ) :=
    nonempty_orderedLocations hcap_res
  -- Construct an explicit bijection between the fiber `{loc // revealedPrefix ht loc = rev}`
  -- and `OrderedLocations (ResidualPos rev) (L - t) ℓ`.
  let fiberEquiv :
      {loc : OrderedLocations P L ℓ // revealedPrefix ht loc = rev} ≃
        OrderedLocations (ResidualPos rev) (L - t) ℓ :=
    { toFun := fun s ↦ (unrevealedSuffix ht s.1).trans (castResidualPos s.2)
      invFun := fun suf ↦
        ⟨⟨fun x ↦
            if hlt : x.1.1 < t then rev (⟨x.1.1, hlt⟩, x.2)
            else (suf (⟨x.1.1 - t, by omega⟩, x.2)).1,
          fun a b h ↦ by
            dsimp only at h
            by_cases ha : a.1.1 < t <;> by_cases hb : b.1.1 < t
            · simp only [ha, hb, ↓reduceDIte] at h
              have hab := rev.injective h
              have hv : a.1.1 = b.1.1 := congrArg (Fin.val : Fin t → ℕ) (Prod.mk.inj hab).1
              exact Prod.ext (Fin.ext hv) (Prod.mk.inj hab).2
            · simp only [ha, hb, ↓reduceDIte] at h
              exfalso
              have hnot := (suf (⟨b.1.1 - t, by omega⟩, b.2)).2
              exact hnot (Finset.mem_map.mpr ⟨(⟨a.1.1, ha⟩, a.2), Finset.mem_univ _, h⟩)
            · simp only [ha, hb, ↓reduceDIte] at h
              exfalso
              have hnot := (suf (⟨a.1.1 - t, by omega⟩, a.2)).2
              exact hnot (Finset.mem_map.mpr ⟨(⟨b.1.1, hb⟩, b.2), Finset.mem_univ _, h.symm⟩)
            · simp only [ha, hb, ↓reduceDIte] at h
              have hab := suf.injective (Subtype.ext h)
              have hv := congrArg (Fin.val : Fin (L - t) → ℕ) (Prod.mk.inj hab).1
              dsimp only at hv
              exact Prod.ext (Fin.ext (by omega)) (Prod.mk.inj hab).2⟩,
         by
          ext ⟨j, i⟩
          have hj : j.1 < t := j.2
          change (if hlt : (Fin.castLE ht j).1 < t then
            rev (⟨(Fin.castLE ht j).1, hlt⟩, i)
            else (suf (⟨(Fin.castLE ht j).1 - t, by omega⟩, i)).1) = rev (j, i)
          simp only [Fin.val_castLE, hj, ↓reduceDIte]⟩
      left_inv := fun ⟨loc, hloc⟩ ↦ by
        apply Subtype.ext
        ext ⟨j, i⟩
        change (if hlt : j.1 < t then rev (⟨j.1, hlt⟩, i)
          else loc (⟨t + (j.1 - t), by omega⟩, i)) = loc (j, i)
        split_ifs with hlt
        · rw [← hloc]
          change loc (Fin.castLE ht ⟨j.1, hlt⟩, i) = loc (j, i)
          congr 1
        · congr 1
          exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
      right_inv := fun suf ↦ by
        ext ⟨j, i⟩
        change (if hlt : (⟨t + j.1, by omega⟩ : Fin L).1 < t then
          rev (⟨(⟨t + j.1, by omega⟩ : Fin L).1, hlt⟩, i)
          else (suf (⟨(⟨t + j.1, by omega⟩ : Fin L).1 - t, by omega⟩, i)).1) = (suf (j, i)).1
        have hnot : ¬ t + j.1 < t := by omega
        simp only [hnot, ↓reduceDIte]
        congr 2
        exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl }
  have _ : Nonempty {loc : OrderedLocations P L ℓ // revealedPrefix ht loc = rev} :=
    ⟨fiberEquiv.symm (Classical.choice (nonempty_orderedLocations hcap_res))⟩
  rw [conditionalSnd_locGenPMF_map hcap (revealedPrefix ht) rev, PMF.map_comp]
  have hcomp :
      ((fun loc : OrderedLocations P L ℓ ↦
          if h : revealedPrefix ht loc = rev then
            (unrevealedSuffix ht loc).trans (castResidualPos h)
          else
            Classical.choice (nonempty_orderedLocations hcap_res)) ∘ Subtype.val) =
        fiberEquiv := by
    funext s
    simp only [Function.comp_apply, s.2, ↓reduceDIte, fiberEquiv, Equiv.coe_fn_mk]
  rw [hcomp]
  convert uniformOfFintype_map_equiv_locGenPMF hcap_res fiberEquiv

/-! ## Theorem 2: Existence Hiding (`thm:existence`, `main.tex:542-552`, App. A.2) -/

/-- Hybrid residual-medium view distribution `Exp_k` (`0 ≤ k ≤ (L - t) * ℓ`) on a residual
position space `P_res` of size `n' = n - t * ℓ`: embeds the first `k` unrevealed secret bits
at uniformly random disjoint locations and fills all remaining positions with i.i.d. `π`-noise,
then applies circuit `C` uniformly.
- `k = 0` is `Exp_0` (all `n'` residual positions carry i.i.d. `π` noise);
- `k = (L - t) * ℓ` is `Exp_1` (`L - t` unrevealed scenarios embedded in `P_res`). -/
@[expose] noncomputable def residualExistenceExp {D P_res : Type*} {κ W L_rem ℓ : ℕ}
    [Fintype P_res]
    (M : DeniableComputationMedium D P_res κ) (π : PMF Bool)
    (hcap : L_rem * ℓ ≤ Fintype.card P_res) (covers : Fin W → D)
    (inputs : Fin W → Fin L_rem → Fin ℓ → Bool) (C : DCMCircuit M W) (k : ℕ) :
    PMF ((Fin W → D) × (Fin W → D)) :=
  (locGenPMF P_res L_rem ℓ hcap).bind fun loc ↦
    (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P_res ↦ π))).map
      fun noise ↦
        let m' : Fin W → D := fun w ↦
          writeBitMap M (covers w) (embedBitsHybrid k loc (inputs w) (noise w))
        (m', applyCircuitUniform M C m')

/-- **Theorem 2 (Abstract Existence Hiding, `thm:existence`, `main.tex:542-552`, App. A.2)**:
In the multi-round coercion game with `t ≤ L` revelations out of `L` scenarios (leaving
`L_rem = L - t` unrevealed scenarios on the residual space of size `n' = n - t * ℓ`), if each
single-step hybrid replacement has distinguishing advantage at most `ε`, then
`Adv_exist^A(n, L, t) ≤ (L - t) * ℓ * ε`. -/
theorem existence_hiding_bound {D P_res : Type*} {κ W L t ℓ : ℕ}
    [Fintype P_res]
    (M : DeniableComputationMedium D P_res κ) (π : PMF Bool)
    (hcap : (L - t) * ℓ ≤ Fintype.card P_res) (covers : Fin W → D)
    (inputs : Fin W → Fin (L - t) → Fin ℓ → Bool) (C : DCMCircuit M W)
    (A : (Fin W → D) × (Fin W → D) → PMF Bool) {ε : ℝ}
    (hstep : ∀ k : Fin ((L - t) * ℓ),
      existenceAdvantage
        (residualExistenceExp M π hcap covers inputs C k.1)
        (residualExistenceExp M π hcap covers inputs C (k.1 + 1)) A ≤ ε) :
    existenceAdvantage
      (residualExistenceExp M π hcap covers inputs C 0)
      (residualExistenceExp M π hcap covers inputs C ((L - t) * ℓ)) A ≤
      ((L - t : ℕ) : ℝ) * (ℓ : ℝ) * ε := by
  unfold existenceAdvantage
  let f : ℕ → ℝ := fun k ↦
    ((residualExistenceExp M π hcap covers inputs C k).bind A true).toReal
  have htelesc :
      f ((L - t) * ℓ) - f 0 = ∑ k ∈ Finset.range ((L - t) * ℓ), (f (k + 1) - f k) := by
    induction ((L - t) * ℓ) with
    | zero => simp only [sub_self, Finset.range_zero, Finset.sum_empty]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  change |f ((L - t) * ℓ) - f 0| ≤ ((L - t : ℕ) : ℝ) * (ℓ : ℝ) * ε
  rw [htelesc]
  calc
    |∑ k ∈ Finset.range ((L - t) * ℓ), (f (k + 1) - f k)|
      ≤ ∑ k ∈ Finset.range ((L - t) * ℓ), |f (k + 1) - f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range ((L - t) * ℓ), ε := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact hstep ⟨k, Finset.mem_range.mp hk⟩
    _ = ((L - t : ℕ) : ℝ) * (ℓ : ℝ) * ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]

/-- **Perfect Existence Hiding Under `π`-Distributed Unrevealed Secrets**:
If the unrevealed secret inputs are drawn i.i.d. from `π`, then `Exp₁ = Exp₀` identically
and `existenceAdvantage = 0` for every adversary `A`. -/
theorem existence_hiding_zero_of_iid_secrets {D P_res : Type*} {κ W L t ℓ : ℕ}
    [Fintype P_res]
    (M : DeniableComputationMedium D P_res κ) (π : PMF Bool)
    (hcap : (L - t) * ℓ ≤ Fintype.card P_res) (covers : Fin W → D)
    (C : DCMCircuit M W) (A : (Fin W → D) × (Fin W → D) → PMF Bool) :
    let inpDist : PMF (Fin W → Fin (L - t) → Fin ℓ → Bool) :=
      Cslib.Probability.PMF.pi (fun _ : Fin W ↦
        Cslib.Probability.PMF.pi (fun _ : Fin (L - t) ↦
          Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π)))
    let exp0 := residualExistenceExp M π hcap covers (fun _ _ _ ↦ false) C 0
    let exp1 := inpDist.bind fun inputs ↦
      residualExistenceExp M π hcap covers inputs C ((L - t) * ℓ)
    existenceAdvantage exp0 exp1 A = 0 := by
  classical
  intro inpDist exp0 exp1
  have _ : Nonempty (OrderedLocations P_res (L - t) ℓ) := nonempty_orderedLocations hcap
  -- As in `Privacy.lean`, embedding i.i.d. `π` inputs into i.i.d. `π` noise preserves i.i.d. `π`.
  have hembed_iid :
      ∀ loc : OrderedLocations P_res (L - t) ℓ,
        ((Cslib.Probability.PMF.pi (fun _ : Fin (L - t) ↦
            Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π))).bind fun x ↦
          (Cslib.Probability.PMF.pi (fun _ : P_res ↦ π)).map fun noise ↦
            embedBits loc x noise) =
          Cslib.Probability.PMF.pi (fun _ : P_res ↦ π) := by
    intro loc
    ext bits
    rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply]
    let x₀ : Fin (L - t) → Fin ℓ → Bool := fun j i ↦ bits (loc (j, i))
    rw [tsum_eq_single x₀]
    · have hmap :
          ((Cslib.Probability.PMF.pi (fun _ : P_res ↦ π)).map fun noise ↦
              embedBits loc x₀ noise) bits =
            ∏ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc, π (bits p) := by
        rw [PMF.map_apply, tsum_fintype]
        have hcond :
            ∀ noise : P_res → Bool,
              (bits = embedBits loc x₀ noise) ↔
                ∀ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc, noise p = bits p := by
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
        let eqNoise : (P_res → Bool) ≃ ((allSecretPos loc → Bool) ×
            ({p : P_res // p ∉ allSecretPos loc} → Bool)) :=
          { toFun := fun f ↦ (fun u ↦ f u.1, fun u ↦ f u.1)
            invFun := fun p q ↦ if hq : q ∈ allSecretPos loc then p.1 ⟨q, hq⟩
              else p.2 ⟨q, hq⟩
            left_inv := fun f ↦ by funext q; dsimp only; split_ifs <;> rfl
            right_inv := fun ⟨a, b⟩ ↦ by
              ext u
              · simp only [u.2, ↓reduceDIte]
              · simp only [u.2, ↓reduceDIte] }
        trans (∑ noise : P_res → Bool,
            if ∀ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc, noise p = bits p then
              (∏ p ∈ allSecretPos loc, π (noise p)) *
              (∏ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc, π (bits p)) else 0)
        · refine Finset.sum_congr rfl fun noise _ ↦ ?_
          split_ifs with h1 h2 h2
          · rw [Cslib.Probability.PMF.pi_apply]
            have hpart :
                ∏ p : P_res, π (noise p) =
                  (∏ p ∈ allSecretPos loc, π (noise p)) *
                  (∏ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc, π (noise p)) := by
              rw [← Finset.prod_union disjoint_sdiff_self_right,
                Finset.union_sdiff_of_subset (Finset.subset_univ _)]
            rw [hpart]
            congr 1
            exact Finset.prod_congr rfl fun p hp ↦ by rw [h2 p hp]
          · exact absurd ((hcond noise).mp h1) h2
          · exact absurd ((hcond noise).mpr h2) h1
          · rfl
        rw [← Equiv.sum_comp eqNoise.symm, Fintype.sum_prod_type]
        let b₀ : {p : P_res // p ∉ allSecretPos loc} → Bool := fun u ↦ bits u.1
        have houter :
            ∀ a : allSecretPos loc → Bool,
              (∑ b : {p : P_res // p ∉ allSecretPos loc} → Bool,
                if ∀ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc,
                    eqNoise.symm (a, b) p = bits p then
                  (∏ p ∈ allSecretPos loc, π (eqNoise.symm (a, b) p)) *
                  (∏ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc, π (bits p)) else 0) =
                (∏ u : allSecretPos loc, π (a u)) *
                  (∏ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc, π (bits p)) := by
          intro a
          rw [Finset.sum_eq_single b₀]
          · have hok : ∀ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc,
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
            have hnot_all : ¬ ∀ p ∈ (Finset.univ : Finset P_res) \ allSecretPos loc,
                eqNoise.symm (a, b) p = bits p := by
              intro hall
              apply hb
              funext u
              have hmem : u.1 ∈ (Finset.univ : Finset P_res) \ allSecretPos loc :=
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
          Cslib.Probability.PMF.pi (fun _ : Fin (L - t) ↦
              Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π)) x₀ =
            ∏ p ∈ allSecretPos loc, π (bits p) := by
        rw [Cslib.Probability.PMF.pi_apply]
        have hinner :
            (∏ j : Fin (L - t), Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π) (x₀ j)) =
              ∏ x : Fin (L - t) × Fin ℓ, π (bits (loc x)) := by
          simp only [Cslib.Probability.PMF.pi_apply, x₀]
          rw [← Fintype.prod_prod_type']
        rw [hinner, prod_allSecretPos]
      rw [hx₀_prob, ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    · intro x hx
      have h0 :
          ((Cslib.Probability.PMF.pi (fun _ : P_res ↦ π)).map fun noise ↦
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
  have heq : exp1 = exp0 := by
    simp only [exp1, exp0, residualExistenceExp]
    rw [PMF.bind_comm]
    congr 1
    funext loc
    let post : (Fin W → P_res → Bool) → (Fin W → D) × (Fin W → D) := fun bits ↦
      let m' : Fin W → D := fun w ↦ writeBitMap M (covers w) (bits w)
      (m', applyCircuitUniform M C m')
    have hreg :
        (inpDist.bind fun inputs ↦
          (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
              Cslib.Probability.PMF.pi (fun _ : P_res ↦ π))).map fun noise w ↦
            embedBits loc (inputs w) (noise w)) =
          Cslib.Probability.PMF.pi (fun _ : Fin W ↦
            Cslib.Probability.PMF.pi (fun _ : P_res ↦ π)) := by
      have hpair :
          (inpDist.bind fun inputs ↦
            (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
                Cslib.Probability.PMF.pi (fun _ : P_res ↦ π))).map fun noise w ↦
              embedBits loc (inputs w) (noise w)) =
            Cslib.Probability.PMF.pi (fun _ : Fin W ↦
              (Cslib.Probability.PMF.pi (fun _ : Fin (L - t) ↦
                Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ π))).bind fun x ↦
                  (Cslib.Probability.PMF.pi (fun _ : P_res ↦ π)).map fun noise ↦
                    embedBits loc x noise) := by
        rw [Cslib.Probability.PMF.pi_bind]
        congr 1
        funext inputs
        exact (Cslib.Probability.PMF.pi_map
          (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P_res ↦ π))
          (fun w noise ↦ embedBits loc (inputs w) noise)).symm
      rw [hpair]
      congr 1
      funext _
      exact hembed_iid loc
    have hlhs :
        (inpDist.bind fun inputs ↦
          (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
              Cslib.Probability.PMF.pi (fun _ : P_res ↦ π))).map fun noise ↦
            let m' : Fin W → D := fun w ↦
              writeBitMap M (covers w) (embedBitsHybrid ((L - t) * ℓ) loc (inputs w) (noise w))
            (m', applyCircuitUniform M C m')) =
          (inpDist.bind fun inputs ↦
            (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
                Cslib.Probability.PMF.pi (fun _ : P_res ↦ π))).map fun noise w ↦
              embedBits loc (inputs w) (noise w)).map post := by
      rw [PMF.map_bind]
      congr 1
      funext inputs
      rw [PMF.map_comp]
      congr 1
      funext noise
      simp only [post, embedBitsHybrid_full, Function.comp_apply]
    have hrhs :
        ((Cslib.Probability.PMF.pi (fun _ : Fin W ↦
            Cslib.Probability.PMF.pi (fun _ : P_res ↦ π))).map fun noise ↦
          let m' : Fin W → D := fun w ↦
            writeBitMap M (covers w) (embedBitsHybrid 0 loc (fun _ _ ↦ false) (noise w))
          (m', applyCircuitUniform M C m')) =
          (Cslib.Probability.PMF.pi (fun _ : Fin W ↦
            Cslib.Probability.PMF.pi (fun _ : P_res ↦ π))).map post := by
      congr 1
      funext noise
      simp only [post, embedBitsHybrid_zero]
    rw [hlhs, hreg, hrhs]
  unfold existenceAdvantage
  rw [heq, sub_self, abs_zero]

/-! ## Refutation of Theorem 2's Image-Instantiation Negligibility (`main.tex:547, 828`) -/

/-- Hamming-weight threshold distinguisher for the single-register existence game:
outputs `true` iff the Hamming weight of the observed bit-map strictly exceeds `k`. -/
@[expose] noncomputable def hammingThresholdDistinguisher {D P : Type*} {κ : ℕ} [Fintype P]
    (M : DeniableComputationMedium D P κ) (k : ℕ) :
    (Fin 1 → D) × (Fin 1 → D) → PMF Bool :=
  fun pair ↦ PMF.pure (decide (k < hammingWeight (fun p ↦ M.read (pair.1 0) p)))

/-- Helper: counting `m`-bit vectors of exact Hamming weight `k` gives `Nat.choose m k`. -/
private theorem card_hammingWeight_eq (m k : ℕ) :
    (Finset.univ.filter (fun v : Fin m → Bool ↦ hammingWeight v = k)).card =
      Nat.choose m k := by
  let toSet : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun v ↦ Finset.univ.filter (fun i ↦ v i = true)
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun v ↦ by
        funext i
        cases hv : v i <;> simp [hv]
      right_inv := fun s ↦ by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] }
  have hbij :
      Finset.univ.filter (fun v : Fin m → Bool ↦ hammingWeight v = k) =
        (Finset.powersetCard k (Finset.univ : Finset (Fin m))).map toSet.symm.toEmbedding := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_powersetCard, Finset.subset_univ, Equiv.coe_toEmbedding]
    constructor
    · intro hwt
      refine ⟨toSet v, ?_, toSet.symm_apply_apply v⟩
      dsimp only [toSet, Equiv.coe_fn_mk]
      rw [← hammingWeight_eq_card_filter]
      exact hwt
    · rintro ⟨s, hs, rfl⟩
      rw [hammingWeight_eq_card_filter]
      have hts : Finset.univ.filter (fun i : Fin m ↦ toSet.symm s i = true) = s :=
        toSet.apply_symm_apply s
      rw [hts]
      exact hs
  rw [hbij, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Exact Central-Binomial Existence Advantage (`main.tex:547, 828`)**:
For any DCM `M` with `n = |P| ≥ 1`, `W = 1`, `L = 1, t = 0, ℓ = 1`, deterministic hidden bit
`true`, and fair-coin noise `Ber(1/2)`, the Hamming-weight threshold distinguisher with
threshold `k = (n - 1) / 2` achieves the **exact** existence advantage
`Nat.choose (n - 1) ((n - 1) / 2) / 2^n`. -/
theorem existence_majority_exact {D P : Type*} {κ : ℕ}
    [Fintype P]
    (M : DeniableComputationMedium D P κ)
    (hpos : 0 < Fintype.card P) (covers : Fin 1 → D) :
    let hcap : (1 - 0) * 1 ≤ Fintype.card P := by omega
    let k : ℕ := (Fintype.card P - 1) / 2
    existenceAdvantage
      (residualExistenceExp M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
        (fun _ _ _ ↦ true) [] 0)
      (residualExistenceExp M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
        (fun _ _ _ ↦ true) [] ((1 - 0) * 1))
      (hammingThresholdDistinguisher M k) =
      (Nat.choose (Fintype.card P - 1) ((Fintype.card P - 1) / 2) : ℝ) /
        (2 : ℝ) ^ Fintype.card P := by
  intro hcap k
  classical
  let n := Fintype.card P
  let m := n - 1
  have hn : n = m + 1 := by omega
  have _ : Nonempty P := Fintype.card_pos_iff.mp hpos
  have _ : Nonempty (OrderedLocations P (1 - 0) 1) := nonempty_orderedLocations hcap
  let regEquiv : (Fin 1 → P → Bool) ≃ (P → Bool) :=
    { toFun := fun f ↦ f 0
      invFun := fun g _ ↦ g
      left_inv := fun f ↦ by funext w; rw [Subsingleton.elim w 0]
      right_inv := fun _ ↦ rfl }
  have hnoise_prob : ∀ noise : P → Bool,
      ((Cslib.Probability.PMF.pi fun _ : Fin 1 ↦
          Cslib.Probability.PMF.pi fun _ : P ↦
            Cslib.Probability.PMF.coin halfUnitInterval) (regEquiv.symm noise)).toReal =
        (2 : ℝ)⁻¹ ^ n := by
    intro noise
    simp only [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_one, regEquiv, Equiv.coe_fn_symm_mk]
    simp only [coin_halfUnitInterval, Finset.prod_const, Finset.card_univ]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div]
  -- Helper: evaluate `Pr[hammingWeight (Function.update noise p true) > k]` over uniform `noise`.
  have hwt_update : ∀ (p : P),
      (∑ noise : P → Bool,
        if k < hammingWeight (Function.update noise p true) then (2 : ℝ)⁻¹ ^ n else 0) =
      (2 : ℝ)⁻¹ ^ m *
        ((Finset.univ.filter (fun v : Fin m → Bool ↦ k ≤ hammingWeight v)).card : ℝ) := by
    intro p
    -- Split `P → Bool ≃ Bool × (Fin m → Bool)` separating coordinate `p`.
    have hcard_ne : Fintype.card {q : P // q ≠ p} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    let eRest : {q : P // q ≠ p} ≃ Fin m := Fintype.equivFinOfCardEq hcard_ne
    let eSplit : (P → Bool) ≃ (Bool × (Fin m → Bool)) :=
      { toFun := fun f ↦ (f p, fun i ↦ f (eRest.symm i).1)
        invFun := fun bv q ↦ if hq : q = p then bv.1 else bv.2 (eRest ⟨q, hq⟩)
        left_inv := fun f ↦ by
          funext q; dsimp only; split_ifs with hq
          · subst hq; rfl
          · simp only [Equiv.symm_apply_apply]
        right_inv := fun ⟨b, v⟩ ↦ by
          apply Prod.ext
          · simp only [↓reduceDIte]
          · funext i
            have hne : (eRest.symm i).1 ≠ p := (eRest.symm i).2
            simp only [hne, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hwt_split : ∀ (b : Bool) (v : Fin m → Bool),
        hammingWeight (eSplit.symm (b, v)) = b.toNat + hammingWeight v := by
      intro b v
      rw [hammingWeight_eq_sum, hammingWeight_eq_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      congr 1
      · simp only [eSplit, Equiv.coe_fn_symm_mk, ↓reduceDIte]
      · refine Finset.sum_bij (fun q hq ↦ eRest ⟨q, (Finset.mem_erase.mp hq).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun q₁ hq₁ q₂ hq₂ h ↦ congrArg Subtype.val (eRest.injective h))
          (fun i _ ↦ ⟨(eRest.symm i).1, Finset.mem_erase.mpr ⟨(eRest.symm i).2, Finset.mem_univ _⟩,
            by simp only [Subtype.coe_eta, Equiv.apply_symm_apply]⟩)
          fun q hq ↦ ?_
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        simp only [eSplit, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte]
    have hupd_split : ∀ (b : Bool) (v : Fin m → Bool),
        Function.update (eSplit.symm (b, v)) p true = eSplit.symm (true, v) := by
      intro b v
      funext q
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self, eSplit, Equiv.coe_fn_symm_mk, ↓reduceDIte]
      · simp only [Function.update_of_ne hq, eSplit, Equiv.coe_fn_symm_mk, hq, ↓reduceDIte]
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hboth : ∀ b : Bool,
        (∑ v : Fin m → Bool,
          if k < hammingWeight (Function.update (eSplit.symm (b, v)) p true)
          then (2 : ℝ)⁻¹ ^ n else 0) =
        (2 : ℝ)⁻¹ ^ n *
          ((Finset.univ.filter (fun v : Fin m → Bool ↦ k ≤ hammingWeight v)).card : ℝ) := by
      intro b
      have hrew : ∀ v : Fin m → Bool,
          (k < hammingWeight (Function.update (eSplit.symm (b, v)) p true)) ↔
            k ≤ hammingWeight v := by
        intro v
        rw [hupd_split, hwt_split, Bool.toNat_true]
        omega
      trans (∑ v : Fin m → Bool, if k ≤ hammingWeight v then (2 : ℝ)⁻¹ ^ n else 0)
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : k ≤ hammingWeight v
        · have hv' := (hrew v).mpr hv
          simp only [hv, hv', ↓reduceIte]
        · have hv' : ¬ k < hammingWeight (Function.update (eSplit.symm (b, v)) p true) :=
            fun hc ↦ hv ((hrew v).mp hc)
          simp only [hv, hv', ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hboth true, hboth false, ← add_mul]
    congr 1
    rw [hn, pow_succ]
    ring
  -- Similarly compute `Pr[hammingWeight noise > k]` in `Exp_0`.
  have hwt_exp0 :
      (∑ noise : P → Bool, if k < hammingWeight noise then (2 : ℝ)⁻¹ ^ n else 0) =
        (2 : ℝ)⁻¹ ^ n *
          ((Finset.univ.filter (fun v : Fin m → Bool ↦ k ≤ hammingWeight v)).card : ℝ) +
        (2 : ℝ)⁻¹ ^ n *
          ((Finset.univ.filter (fun v : Fin m → Bool ↦ k < hammingWeight v)).card : ℝ) := by
    let p := Classical.arbitrary P
    have hcard_ne : Fintype.card {q : P // q ≠ p} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    let eRest : {q : P // q ≠ p} ≃ Fin m := Fintype.equivFinOfCardEq hcard_ne
    let eSplit : (P → Bool) ≃ (Bool × (Fin m → Bool)) :=
      { toFun := fun f ↦ (f p, fun i ↦ f (eRest.symm i).1)
        invFun := fun bv q ↦ if hq : q = p then bv.1 else bv.2 (eRest ⟨q, hq⟩)
        left_inv := fun f ↦ by
          funext q; dsimp only; split_ifs with hq
          · subst hq; rfl
          · simp only [Equiv.symm_apply_apply]
        right_inv := fun ⟨b, v⟩ ↦ by
          apply Prod.ext
          · simp only [↓reduceDIte]
          · funext i
            have hne : (eRest.symm i).1 ≠ p := (eRest.symm i).2
            simp only [hne, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hwt_split : ∀ (b : Bool) (v : Fin m → Bool),
        hammingWeight (eSplit.symm (b, v)) = b.toNat + hammingWeight v := by
      intro b v
      rw [hammingWeight_eq_sum, hammingWeight_eq_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      congr 1
      · simp only [eSplit, Equiv.coe_fn_symm_mk, ↓reduceDIte]
      · refine Finset.sum_bij (fun q hq ↦ eRest ⟨q, (Finset.mem_erase.mp hq).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun q₁ hq₁ q₂ hq₂ h ↦ congrArg Subtype.val (eRest.injective h))
          (fun i _ ↦ ⟨(eRest.symm i).1, Finset.mem_erase.mpr ⟨(eRest.symm i).2, Finset.mem_univ _⟩,
            by simp only [Subtype.coe_eta, Equiv.apply_symm_apply]⟩)
          fun q hq ↦ ?_
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        simp only [eSplit, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte]
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    · trans (∑ v : Fin m → Bool, if k ≤ hammingWeight v then (2 : ℝ)⁻¹ ^ n else 0)
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hiff : k < hammingWeight (eSplit.symm (true, v)) ↔ k ≤ hammingWeight v := by
          rw [hwt_split, Bool.toNat_true]; omega
        by_cases hv : k ≤ hammingWeight v
        · have hv' := hiff.mpr hv; simp only [hv, hv', ↓reduceIte]
        · have hv' : ¬ k < hammingWeight (eSplit.symm (true, v)) := fun hc ↦ hv (hiff.mp hc)
          simp only [hv, hv', ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · trans (∑ v : Fin m → Bool, if k < hammingWeight v then (2 : ℝ)⁻¹ ^ n else 0)
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hiff : k < hammingWeight (eSplit.symm (false, v)) ↔ k < hammingWeight v := by
          rw [hwt_split, Bool.toNat_false, zero_add]
        by_cases hv : k < hammingWeight v
        · have hv' := hiff.mpr hv; simp only [hv, hv', ↓reduceIte]
        · have hv' : ¬ k < hammingWeight (eSplit.symm (false, v)) := fun hc ↦ hv (hiff.mp hc)
          simp only [hv, hv', ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Evaluate `Pr[A(Exp₁) = true]` and `Pr[A(Exp₀) = true]`.
  have hexp0_val :
      ((residualExistenceExp M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
          (fun _ _ _ ↦ true) [] 0).bind (hammingThresholdDistinguisher M k) true).toReal =
        ∑ noise : P → Bool, if k < hammingWeight noise then (2 : ℝ)⁻¹ ^ n else 0 := by
    unfold residualExistenceExp
    rw [PMF.bind_bind, Cslib.Probability.PMF.bind_apply_toReal]
    have hconst_loc : ∀ loc : OrderedLocations P (1 - 0) 1,
        (((Cslib.Probability.PMF.pi fun _ : Fin 1 ↦ Cslib.Probability.PMF.pi fun _ : P ↦
            Cslib.Probability.PMF.coin halfUnitInterval).map fun noise ↦
              let m' : Fin 1 → D := fun w ↦
                writeBitMap M (covers w) (embedBitsHybrid 0 loc (fun _ _ ↦ true) (noise w))
              (m', applyCircuitUniform M [] m')).bind
            (hammingThresholdDistinguisher M k) true).toReal =
          ∑ noise : P → Bool, if k < hammingWeight noise then (2 : ℝ)⁻¹ ^ n else 0 := by
      intro loc
      rw [PMF.bind_map, Cslib.Probability.PMF.bind_apply_toReal, ← Equiv.sum_comp regEquiv.symm]
      refine Finset.sum_congr rfl fun noise _ ↦ ?_
      rw [hnoise_prob noise]
      simp only [Function.comp_apply, embedBitsHybrid_zero, applyCircuitUniform_nil,
        hammingThresholdDistinguisher, read_writeBitMap, regEquiv, Equiv.coe_fn_symm_mk,
        PMF.pure_apply]
      by_cases hgt : k < hammingWeight noise
      · simp only [hgt, decide_true, ↓reduceIte, ENNReal.toReal_one, mul_one]
      · simp only [hgt, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero]
    rw [Finset.sum_congr rfl fun loc _ ↦ by rw [hconst_loc loc], ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  have hexp1_val :
      ((residualExistenceExp M (Cslib.Probability.PMF.coin halfUnitInterval) hcap covers
          (fun _ _ _ ↦ true) [] ((1 - 0) * 1)).bind
          (hammingThresholdDistinguisher M k) true).toReal =
        (2 : ℝ)⁻¹ ^ m *
          ((Finset.univ.filter (fun v : Fin m → Bool ↦ k ≤ hammingWeight v)).card : ℝ) := by
    unfold residualExistenceExp
    rw [PMF.bind_bind, Cslib.Probability.PMF.bind_apply_toReal]
    have hconst_loc : ∀ loc : OrderedLocations P (1 - 0) 1,
        (((Cslib.Probability.PMF.pi fun _ : Fin 1 ↦ Cslib.Probability.PMF.pi fun _ : P ↦
            Cslib.Probability.PMF.coin halfUnitInterval).map fun noise ↦
              let m' : Fin 1 → D := fun w ↦
                writeBitMap M (covers w)
                  (embedBitsHybrid ((1 - 0) * 1) loc (fun _ _ ↦ true) (noise w))
              (m', applyCircuitUniform M [] m')).bind
            (hammingThresholdDistinguisher M k) true).toReal =
          (2 : ℝ)⁻¹ ^ m *
            ((Finset.univ.filter (fun v : Fin m → Bool ↦ k ≤ hammingWeight v)).card : ℝ) := by
      intro loc
      rw [PMF.bind_map, Cslib.Probability.PMF.bind_apply_toReal, ← Equiv.sum_comp regEquiv.symm]
      let p := loc (0, 0)
      rw [← hwt_update p]
      refine Finset.sum_congr rfl fun noise _ ↦ ?_
      rw [hnoise_prob noise]
      have hemb :
          embedBitsHybrid ((1 - 0) * 1) loc (fun _ _ ↦ true) noise =
            Function.update noise p true := by
        rw [embedBitsHybrid_full]
        funext q
        by_cases hqp : q = p
        · subst hqp
          rw [Function.update_self]
          exact embedBits_loc loc (fun _ _ ↦ true) noise 0 0
        · rw [Function.update_of_ne hqp]
          have hnot : q ∉ allSecretPos loc := by
            rw [mem_allSecretPos_iff]
            rintro ⟨⟨j, i⟩, hx⟩
            have hj : j = 0 := Fin.ext (by have := j.2; omega)
            have hi : i = 0 := Subsingleton.elim i 0
            subst hj; subst hi
            exact hqp hx.symm
          exact embedBits_of_notMem loc (fun _ _ ↦ true) noise hnot
      simp only [Function.comp_apply, applyCircuitUniform_nil, hammingThresholdDistinguisher,
        read_writeBitMap, regEquiv, Equiv.coe_fn_symm_mk, hemb, PMF.pure_apply]
      by_cases hgt : k < hammingWeight (Function.update noise p true)
      · simp only [hgt, decide_true, ↓reduceIte, ENNReal.toReal_one, mul_one]
      · simp only [hgt, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero]
    rw [Finset.sum_congr rfl fun loc _ ↦ by rw [hconst_loc loc], ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  -- Subtract: `(2⁻¹^m - 2⁻¹^n) * card(≥ k) - 2⁻¹^n * card(> k) = choose m k / 2^n`.
  unfold existenceAdvantage
  rw [hexp1_val, hexp0_val, hwt_exp0]
  have hcard_diff :
      ((Finset.univ.filter (fun v : Fin m → Bool ↦ k ≤ hammingWeight v)).card : ℝ) -
        ((Finset.univ.filter (fun v : Fin m → Bool ↦ k < hammingWeight v)).card : ℝ) =
      (Nat.choose m k : ℝ) := by
    have hdisj :
        Disjoint
          (Finset.univ.filter (fun v : Fin m → Bool ↦ hammingWeight v = k))
          (Finset.univ.filter (fun v : Fin m → Bool ↦ k < hammingWeight v)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have heq := (Finset.mem_filter.mp h1).2
      have hlt := (Finset.mem_filter.mp h2).2
      omega
    have hunion :
        Finset.univ.filter (fun v : Fin m → Bool ↦ k ≤ hammingWeight v) =
          Finset.univ.filter (fun v : Fin m → Bool ↦ hammingWeight v = k) ∪
          Finset.univ.filter (fun v : Fin m → Bool ↦ k < hammingWeight v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_hammingWeight_eq, Nat.cast_add]
    ring
  have hpow : (2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ n := by
    rw [hn, pow_succ]; ring
  let cGe : ℝ := ((Finset.univ.filter (fun v : Fin m → Bool ↦ k ≤ hammingWeight v)).card : ℝ)
  let cGt : ℝ := ((Finset.univ.filter (fun v : Fin m → Bool ↦ k < hammingWeight v)).card : ℝ)
  have hsub :
      (2 : ℝ)⁻¹ ^ m * cGe - ((2 : ℝ)⁻¹ ^ n * cGe + (2 : ℝ)⁻¹ ^ n * cGt) =
        (Nat.choose m k : ℝ) / (2 : ℝ) ^ n := by
    have h1 :
        (2 : ℝ)⁻¹ ^ m * cGe - ((2 : ℝ)⁻¹ ^ n * cGe + (2 : ℝ)⁻¹ ^ n * cGt) =
          ((2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ n) * cGe - (2 : ℝ)⁻¹ ^ n * cGt := by ring
    rw [h1, hpow, ← mul_sub, hcard_diff, inv_pow, inv_mul_eq_div]
  change |(2 : ℝ)⁻¹ ^ m * cGe - ((2 : ℝ)⁻¹ ^ n * cGe + (2 : ℝ)⁻¹ ^ n * cGt)| = _
  rw [hsub, abs_of_nonneg (by positivity)]

/-- Lower bound on the central binomial probability:
`Nat.choose (n - 1) ((n - 1) / 2) / 2^n ≥ 1 / (2 * n)` for all `n ≥ 1`. -/
theorem central_choose_div_two_pow_ge {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / (2 * (n : ℝ)) ≤
      (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : 2 ^ (n - 1) ≤ n * Nat.choose (n - 1) ((n - 1) / 2) := by
    have hsucc : n - 1 + 1 = n := by omega
    calc
      2 ^ (n - 1) = ∑ j ∈ Finset.range (n - 1 + 1), Nat.choose (n - 1) j :=
        (Nat.sum_range_choose (n - 1)).symm
      _ ≤ ∑ _j ∈ Finset.range (n - 1 + 1), Nat.choose (n - 1) ((n - 1) / 2) :=
        Finset.sum_le_sum fun j _ ↦ Nat.choose_le_middle j (n - 1)
      _ = n * Nat.choose (n - 1) ((n - 1) / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hsucc]
  have hcast : (2 : ℝ) ^ (n - 1) ≤ (n : ℝ) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := by
    exact_mod_cast hsum
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [hm, Nat.succ_sub_one, pow_succ]
    ring
  rw [hpow]
  linarith

/-- Nonnegative-real sequence of exact existence-distinguishing advantages on `imageDCM h 1`
(`n = 3h` LSB positions) for `L = 1, t = 0, ℓ = 1`, deterministic hidden bit `true`, and
fair-coin noise `Ber(1/2)`. -/
@[expose] noncomputable def imageExistenceAdvSeq (h : ℕ) : ℝ≥0 :=
  if _ : 0 < h then
    let hcap : (1 - 0) * 1 ≤ Fintype.card (ImagePos h 1) := by rw [imagePos_card]; omega
    let k : ℕ := (Fintype.card (ImagePos h 1) - 1) / 2
    Real.toNNReal (existenceAdvantage
      (residualExistenceExp (imageDCM h 1) (Cslib.Probability.PMF.coin halfUnitInterval) hcap
        (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) [] 0)
      (residualExistenceExp (imageDCM h 1) (Cslib.Probability.PMF.coin halfUnitInterval) hcap
        (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) [] ((1 - 0) * 1))
      (hammingThresholdDistinguisher (imageDCM h 1) k))
  else 0

/-- **Refutation of Theorem 2's Image-Instantiation Negligibility (`main.tex:547, 828`)**:
On `imageDCM h 1` (`n = 3h` LSB positions), for `L = 1, t = 0, ℓ = 1`, deterministic hidden bit
`true`, and fair-coin noise `Ber(1/2)`, the Hamming-weight threshold distinguisher achieves
advantage `≥ 1 / (6 * h)`, so `imageExistenceAdvSeq` is **not** negligible. -/
theorem imageExistence_not_negligible :
    ¬ Cslib.Crypto.Negligible imageExistenceAdvSeq := by
  rw [Cslib.Crypto.negligible_iff]
  push Not
  refine ⟨1, ⟨1 / 12, by norm_num⟩,
    by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 12),
    fun m ↦ ⟨max m 1, le_max_left m 1, ?_⟩⟩
  let h := max m 1
  have hh : 0 < h := lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)
  have hcard : Fintype.card (ImagePos h 1) = 3 * h := by rw [imagePos_card]; ring
  have hpos : 0 < Fintype.card (ImagePos h 1) := by omega
  have hcap : (1 - 0) * 1 ≤ Fintype.card (ImagePos h 1) := by omega
  let k : ℕ := (Fintype.card (ImagePos h 1) - 1) / 2
  have hexact := existence_majority_exact (imageDCM h 1) hpos (fun _ _ ↦ 0#8)
  have hge := central_choose_div_two_pow_ge hpos
  rw [← hexact] at hge
  have hadv_ge : (1 : ℝ) / (6 * (h : ℝ)) ≤
      existenceAdvantage
        (residualExistenceExp (imageDCM h 1) (Cslib.Probability.PMF.coin halfUnitInterval) hcap
          (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) [] 0)
        (residualExistenceExp (imageDCM h 1) (Cslib.Probability.PMF.coin halfUnitInterval) hcap
          (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) [] ((1 - 0) * 1))
        (hammingThresholdDistinguisher (imageDCM h 1) k) := by
    have hcast : 2 * (Fintype.card (ImagePos h 1) : ℝ) = 6 * (h : ℝ) := by
      rw [hcard]; push_cast; ring
    rwa [hcast] at hge
  have hreal : (1 / 12 : ℝ) ≤ ((h : ℝ≥0) ^ 1 * imageExistenceAdvSeq h : ℝ) := by
    simp only [imageExistenceAdvSeq, hh, ↓reduceDIte, pow_one, NNReal.coe_natCast]
    have hnonneg : (0 : ℝ) ≤
        existenceAdvantage
          (residualExistenceExp (imageDCM h 1) (Cslib.Probability.PMF.coin halfUnitInterval) hcap
            (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) [] 0)
          (residualExistenceExp (imageDCM h 1) (Cslib.Probability.PMF.coin halfUnitInterval) hcap
            (fun _ _ ↦ 0#8) (fun _ _ _ ↦ true) [] ((1 - 0) * 1))
          (hammingThresholdDistinguisher (imageDCM h 1) k) :=
      le_trans (by positivity) hadv_ge
    rw [Real.coe_toNNReal _ hnonneg]
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hmul : (h : ℝ) * ((1 : ℝ) / (6 * (h : ℝ))) = 1 / 6 := by
      field_simp [ne_of_gt hh_pos]
    have hstep := mul_le_mul_of_nonneg_left hadv_ge (le_of_lt hh_pos)
    linarith
  exact_mod_cast hreal

/-! ## Theorem 3: Intent Hiding (`thm:intent`, `main.tex:559-588`) -/

/-- **Position-Only Intent Analysis (`main.tex:571-575`)**:
Let `R : Finset (Fin L)` be the set of `t < L` revealed decoy indices (`R.card = t`), and let
`j*` be uniformly distributed over the `L - t` unrevealed indices `Finset.univ \ R`,
independent of the revealed location assignment `rev : OrderedLocations P t ℓ`.
Then:
1. Every adversary `A` seeing only `rev` identifies `j*` with probability `≤ 1 / (L - t)`,
   giving `intentAdvantage L t winProb ≤ 0`;
2. Every adversary whose output is supported on unrevealed indices (`Finset.univ \ R`) achieves
   exact probability `1 / (L - t)` and exact intent advantage `0`. -/
theorem position_intent_analysis {P : Type*} [Fintype P]
    {L t ℓ : ℕ} (ht : t < L) (hcap : t * ℓ ≤ Fintype.card P)
    (R : Finset (Fin L)) (hR : R.card = t)
    (A : OrderedLocations P t ℓ → PMF (Fin L)) :
    let U : Finset (Fin L) := Finset.univ \ R
    have hU_card : U.card = L - t := by
      dsimp only [U]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR]
    have hU_nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
    let gamePos : PMF Bool :=
      (Cslib.Probability.PMF.uniformOfFinset U hU_nonempty).bind fun jStar ↦
        (locGenPMF P t ℓ hcap).bind fun rev ↦
          (A rev).map fun j' ↦ decide (j' = jStar)
    (gamePos true).toReal ≤ 1 / ((L - t : ℕ) : ℝ) ∧
    intentAdvantage L t (gamePos true).toReal ≤ 0 ∧
    ((∀ rev j, j ∈ (A rev).support → j ∈ U) →
      (gamePos true).toReal = 1 / ((L - t : ℕ) : ℝ) ∧
      intentAdvantage L t (gamePos true).toReal = 0) := by
  intro U hU_card hU_nonempty gamePos
  have _ : Nonempty (OrderedLocations P t ℓ) := nonempty_orderedLocations hcap
  -- Swap `jStar` and `rev`: `A rev` is independent of `jStar`, so each guess `j' ∈ U` hits with
  -- probability `1 / (L - t)` and each `j' ∉ U` hits with probability `0`.
  have hgame_val :
      (gamePos true).toReal =
        ∑ rev : OrderedLocations P t ℓ,
          (locGenPMF P t ℓ hcap rev).toReal *
            ∑ j' : Fin L, (A rev j').toReal * (if j' ∈ U then 1 / ((L - t : ℕ) : ℝ) else 0) := by
    have hswap :
        gamePos =
          (locGenPMF P t ℓ hcap).bind fun rev ↦
            (A rev).bind fun j' ↦
              (Cslib.Probability.PMF.uniformOfFinset U hU_nonempty).map fun jStar ↦
                decide (j' = jStar) := by
      simp only [gamePos]
      rw [PMF.bind_comm]
      congr 1
      funext rev
      have hmap : ∀ jStar : Fin L,
          ((A rev).map fun j' ↦ decide (j' = jStar)) =
            (A rev).bind (PMF.pure ∘ fun j' ↦ decide (j' = jStar)) := fun _ ↦
        (PMF.bind_pure_comp _ _).symm
      simp only [hmap]
      rw [PMF.bind_comm]
      rfl
    rw [hswap, Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun rev _ ↦ ?_
    congr 1
    rw [Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    congr 1
    have hhit :
        ((Cslib.Probability.PMF.uniformOfFinset U hU_nonempty).map fun jStar ↦
            decide (j' = jStar)) true =
          Cslib.Probability.PMF.uniformOfFinset U hU_nonempty j' := by
      rw [PMF.map_apply, tsum_eq_single j']
      · simp only [decide_true, ↓reduceIte]
      · intro jStar hj
        have hne : j' ≠ jStar := Ne.symm hj
        simp only [hne, decide_false, Bool.true_eq_false, ↓reduceIte]
    rw [hhit, Cslib.Probability.PMF.uniformOfFinset_apply, hU_card]
    by_cases hj : j' ∈ U
    · simp only [hj, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    · simp only [hj, ↓reduceIte, ENNReal.toReal_zero]
  have hle : (gamePos true).toReal ≤ 1 / ((L - t : ℕ) : ℝ) := by
    rw [hgame_val]
    calc
      ∑ rev : OrderedLocations P t ℓ,
          (locGenPMF P t ℓ hcap rev).toReal *
            ∑ j' : Fin L, (A rev j').toReal * (if j' ∈ U then 1 / ((L - t : ℕ) : ℝ) else 0)
        ≤ ∑ rev : OrderedLocations P t ℓ,
            (locGenPMF P t ℓ hcap rev).toReal * (1 / ((L - t : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun rev _ ↦
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              calc
                ∑ j' : Fin L, (A rev j').toReal * (if j' ∈ U then 1 / ((L - t : ℕ) : ℝ) else 0)
                  ≤ ∑ j' : Fin L, (A rev j').toReal * (1 / ((L - t : ℕ) : ℝ)) := by
                        refine Finset.sum_le_sum fun j' _ ↦
                          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                        split_ifs
                        · exact le_rfl
                        · positivity
                _ = 1 / ((L - t : ℕ) : ℝ) := by
                        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ = 1 / ((L - t : ℕ) : ℝ) := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  refine ⟨hle, by unfold intentAdvantage; linarith, fun hsupp ↦ ?_⟩
  have heq : (gamePos true).toReal = 1 / ((L - t : ℕ) : ℝ) := by
    rw [hgame_val]
    have hinner : ∀ rev : OrderedLocations P t ℓ,
        (∑ j' : Fin L, (A rev j').toReal * (if j' ∈ U then 1 / ((L - t : ℕ) : ℝ) else 0)) =
          1 / ((L - t : ℕ) : ℝ) := by
      intro rev
      have hcongr : ∀ j' : Fin L,
          (A rev j').toReal * (if j' ∈ U then 1 / ((L - t : ℕ) : ℝ) else 0) =
            (A rev j').toReal * (1 / ((L - t : ℕ) : ℝ)) := by
        intro j'
        by_cases hj : j' ∈ U
        · simp only [hj, ↓reduceIte]
        · have hzero : A rev j' = 0 := by
            by_contra hne
            exact hj (hsupp rev j' ((PMF.mem_support_iff _ _).mpr hne))
          simp only [hzero, ENNReal.toReal_zero, zero_mul]
      rw [Finset.sum_congr rfl fun j' _ ↦ hcongr j', ← Finset.sum_mul,
        Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [Finset.sum_congr rfl fun rev _ ↦ by rw [hinner rev], ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  exact ⟨heq, by unfold intentAdvantage; linarith⟩

/-- **Circuit Depth Disparity `δ_circuit` (`main.tex:578-581`)**:
`max_{i, j} |d(C_i) - d(C_j)| / max_k d(C_k)` (returning `0` if `L = 0` or all depths are `0`). -/
@[expose] noncomputable def circuitDepthDisparity {L : ℕ} (d : Fin L → ℕ) : ℝ :=
  let maxD : ℕ := Finset.univ.sup d
  let maxSpread : ℕ :=
    (Finset.univ : Finset (Fin L × Fin L)).sup fun ij ↦ Int.natAbs ((d ij.1 : ℤ) - (d ij.2 : ℤ))
  if maxD = 0 then 0 else (maxSpread : ℝ) / (maxD : ℝ)

/-- `0 ≤ circuitDepthDisparity d`. -/
theorem circuitDepthDisparity_nonneg {L : ℕ} (d : Fin L → ℕ) :
    0 ≤ circuitDepthDisparity d := by
  unfold circuitDepthDisparity
  dsimp only
  split_ifs
  · exact le_rfl
  · positivity

/-- `circuitDepthDisparity d ≤ 1`. -/
theorem circuitDepthDisparity_le_one {L : ℕ} (d : Fin L → ℕ) :
    circuitDepthDisparity d ≤ 1 := by
  unfold circuitDepthDisparity
  dsimp only
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < ((Finset.univ.sup d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    have hsup :
        ((Finset.univ : Finset (Fin L × Fin L)).sup fun ij ↦
            Int.natAbs ((d ij.1 : ℤ) - (d ij.2 : ℤ))) ≤ Finset.univ.sup d := by
      refine Finset.sup_le fun ij _ ↦ ?_
      have h1 : d ij.1 ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ ij.1)
      have h2 : d ij.2 ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ ij.2)
      omega
    exact_mod_cast hsup

/-- Matched circuit depths give `δ_circuit = 0`. -/
theorem circuitDepthDisparity_eq_zero_of_const {L : ℕ} (c : ℕ) :
    circuitDepthDisparity (fun _ : Fin L ↦ c) = 0 := by
  unfold circuitDepthDisparity
  dsimp only
  split_ifs with h0
  · rfl
  · have hsp :
        ((Finset.univ : Finset (Fin L × Fin L)).sup fun _ ↦
            Int.natAbs ((c : ℤ) - (c : ℤ))) = 0 :=
      Nat.eq_zero_of_le_zero
        (Finset.sup_le fun _ _ ↦ by simp only [sub_self, Int.natAbs_zero, le_rfl])
    rw [hsp, Nat.cast_zero, zero_div]

/-- **Concrete Parameter Bound (`main.tex:581, 593-596`)**:
When all circuit depths differ by at most `1` and at least one circuit has depth `≥ m > 0`,
`δ_circuit ≤ 1 / m` (specializing to `1 / 17`, `1 / 81`, and `1 / 289`). -/
theorem circuitDepthDisparity_le_inv_of_spread_le_one {L m : ℕ} (hm : 0 < m)
    (d : Fin L → ℕ) (hspread : ∀ i j : Fin L, Int.natAbs ((d i : ℤ) - (d j : ℤ)) ≤ 1)
    (hmax : ∃ k : Fin L, m ≤ d k) :
    circuitDepthDisparity d ≤ 1 / (m : ℝ) := by
  obtain ⟨k, hk⟩ := hmax
  have hsup_ge : m ≤ Finset.univ.sup d := le_trans hk (Finset.le_sup (Finset.mem_univ k))
  have hsup_ne : Finset.univ.sup d ≠ 0 := by omega
  unfold circuitDepthDisparity
  dsimp only
  simp only [hsup_ne, ↓reduceIte]
  have hsp_le :
      ((Finset.univ : Finset (Fin L × Fin L)).sup fun ij ↦
          Int.natAbs ((d ij.1 : ℤ) - (d ij.2 : ℤ))) ≤ 1 :=
    Finset.sup_le fun ij _ ↦ hspread ij.1 ij.2
  have hsp_r :
      (((Finset.univ : Finset (Fin L × Fin L)).sup (fun ij ↦
          Int.natAbs ((d ij.1 : ℤ) - (d ij.2 : ℤ))) : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast hsp_le
  have hsup_r : (m : ℝ) ≤ ((Finset.univ.sup d : ℕ) : ℝ) := by exact_mod_cast hsup_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsup_pos : (0 : ℝ) < ((Finset.univ.sup d : ℕ) : ℝ) := lt_of_lt_of_le hm_pos hsup_r
  rw [div_le_div_iff₀ hsup_pos hm_pos]
  nlinarith

/-- **Side-Channel Analysis (`main.tex:585`)**:
Under constant-time execution where the execution trace `T` is distributed independently of
the secret index `j*` (in particular, a deterministic function of public parameters `(n, m)`),
the mutual information `I(T; j*) = 0`, reusing `Cslib.Probability.PMF.mutualInfo`. -/
theorem constant_time_mutualInfo_zero {Trace Idx : Type*} [Finite Trace] [Finite Idx]
    (traceDist : PMF Trace) (priorIdx : PMF Idx) :
    Cslib.Probability.PMF.mutualInfo
      (traceDist.bind fun t ↦ priorIdx.map fun j ↦ (t, j)) = 0 :=
  Cslib.Probability.PMF.mutualInfo_bind_map_prodMk traceDist priorIdx

/-- Specialization of `constant_time_mutualInfo_zero` to a deterministic trace `t₀ = T(n, m)`. -/
theorem deterministic_trace_mutualInfo_zero {Trace Idx : Type*} [Finite Trace] [Finite Idx]
    (t₀ : Trace) (priorIdx : PMF Idx) :
    Cslib.Probability.PMF.mutualInfo
      ((PMF.pure t₀).bind fun t ↦ priorIdx.map fun j ↦ (t, j)) = 0 :=
  constant_time_mutualInfo_zero (PMF.pure t₀) priorIdx

/-- **Theorem 3 (Intent Hiding, `thm:intent`, `main.tex:559-588`)**:
Decomposing Eve's coercion view across the three attack vectors of Section 6.2:
1. Position-only game `gamePos` (proved to satisfy `(gamePos true).toReal ≤ 1 / (L - t)` in
   `position_intent_analysis`);
2. Position + circuit-structure game `gameCirc` (within `δ_circuit` of `gamePos`);
3. Full game `gameFull` including execution traces (within `ε_side` of `gameCirc`);
yields `Adv_intent^A(n, L, t) ≤ δ_circuit + ε_side`. -/
theorem intent_hiding_bound {L t : ℕ}
    (gamePos gameCirc gameFull : PMF Bool) {δ_circuit ε_side : ℝ}
    (hpos : (gamePos true).toReal ≤ 1 / ((L - t : ℕ) : ℝ))
    (hcirc : |(gameCirc true).toReal - (gamePos true).toReal| ≤ δ_circuit)
    (hside : |(gameFull true).toReal - (gameCirc true).toReal| ≤ ε_side) :
    intentAdvantage L t (gameFull true).toReal ≤ δ_circuit + ε_side := by
  unfold intentAdvantage
  have h1 : (gameCirc true).toReal - (gamePos true).toReal ≤ δ_circuit :=
    (le_abs_self _).trans hcirc
  have h2 : (gameFull true).toReal - (gameCirc true).toReal ≤ ε_side :=
    (le_abs_self _).trans hside
  linarith

/-- **Theorem 3 wired to the Position-Only Coercion Game (`thm:intent`, `main.tex:559-588`)**:
Directly combines `position_intent_analysis` (showing the position-only view over `locGenPMF`
and `uniformOfFinset (Finset.univ \ R)` achieves win probability `≤ 1 / (L - t)`) with the
circuit-structure and side-channel bounds `δ_circuit` and `ε_side`. -/
theorem intent_hiding_of_position_game {P : Type*} [Fintype P]
    {L t ℓ : ℕ} (ht : t < L) (hcap : t * ℓ ≤ Fintype.card P)
    (R : Finset (Fin L)) (hR : R.card = t)
    (A_pos : OrderedLocations P t ℓ → PMF (Fin L))
    (gameCirc gameFull : PMF Bool) {δ_circuit ε_side : ℝ}
    (hU_nonempty : (Finset.univ \ R).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR]; omega))
    (hcirc :
      |(gameCirc true).toReal -
        (((Cslib.Probability.PMF.uniformOfFinset (Finset.univ \ R) hU_nonempty).bind fun jStar ↦
          (locGenPMF P t ℓ hcap).bind fun rev ↦
            (A_pos rev).map fun j' ↦ decide (j' = jStar)) true).toReal| ≤ δ_circuit)
    (hside : |(gameFull true).toReal - (gameCirc true).toReal| ≤ ε_side) :
    intentAdvantage L t (gameFull true).toReal ≤ δ_circuit + ε_side :=
  intent_hiding_bound _ gameCirc gameFull
    (position_intent_analysis ht hcap R hR A_pos).1 hcirc hside

/-! ## Definition 8: `ε`-Plausible Decoy (`def:plausible-decoy`, `main.tex:603-607`) -/

/-- **Definition 8 (`ε`-Plausible Decoy, `def:plausible-decoy`, `main.tex:603-607`)**:
A decoy scenario `(C, x, y)` is `ε`-plausible with respect to a semantic circuit predicate
`circuitConsistent`, an input-distribution predicate `inputConsistent`, a scenario-identification
adversary `eve : Circuit → Inp → Out → PMF Bool` conditioned on context `Γ`, and `L` total
scenarios iff:
(i) `C` is semantically consistent with `Γ`;
(ii) the input distribution `xDist` (supporting `x`) is consistent with `Γ`; and
(iii) `Pr[eve(C, x, y) = true] ≤ 1 / L + ε`. -/
def IsPlausibleDecoy {Circuit Inp Out : Type*}
    (circuitConsistent : Circuit → Prop)
    (inputConsistent : PMF Inp → Prop)
    (eve : Circuit → Inp → Out → PMF Bool)
    (L : ℕ) (ε : ℝ)
    (C : Circuit) (xDist : PMF Inp) (x : Inp) (y : Out) : Prop :=
  circuitConsistent C ∧
  (inputConsistent xDist ∧ x ∈ xDist.support) ∧
  (eve C x y true).toReal ≤ 1 / (L : ℝ) + ε

/-- Characterization of `IsPlausibleDecoy`. -/
theorem isPlausibleDecoy_iff {Circuit Inp Out : Type*}
    (circuitConsistent : Circuit → Prop)
    (inputConsistent : PMF Inp → Prop)
    (eve : Circuit → Inp → Out → PMF Bool)
    (L : ℕ) (ε : ℝ)
    (C : Circuit) (xDist : PMF Inp) (x : Inp) (y : Out) :
    IsPlausibleDecoy circuitConsistent inputConsistent eve L ε C xDist x y ↔
      circuitConsistent C ∧ (inputConsistent xDist ∧ x ∈ xDist.support) ∧
      (eve C x y true).toReal ≤ 1 / (L : ℝ) + ε :=
  Iff.rfl

/-- Unconditional non-vacuity witness for `IsPlausibleDecoy` on a genuine 3-wire Fredkin circuit
(`L = 4` scenarios, random-guessing adversary `eve` with exact probability `1 / 4`). -/
theorem isPlausibleDecoy_nonvacuous :
    let g : FredkinGateSpec 3 := ⟨0, 1, 2, by decide, by decide, by decide⟩
    let C : FredkinCircuit 3 := [g]
    let x : Fin 3 → Bool := ![true, true, false]
    let xDist : PMF (Fin 3 → Bool) := PMF.pure x
    let eve : FredkinCircuit 3 → (Fin 3 → Bool) → (Fin 3 → Bool) → PMF Bool :=
      fun _ _ _ ↦ (Cslib.Probability.PMF.uniformOfFintype (Fin 4)).map fun j ↦ decide (j = 0)
    IsPlausibleDecoy (fun c ↦ c.length = 1) (fun μ ↦ μ = xDist) eve 4 0
      C xDist x (evalFredkinCircuit C x) := by
  intro g C x xDist eve
  rw [isPlausibleDecoy_iff]
  refine ⟨rfl, ⟨rfl, by simp only [xDist, PMF.support_pure, Set.mem_singleton_iff]⟩, ?_⟩
  have heve : (eve C x (evalFredkinCircuit C x) true).toReal = 1 / 4 := by
    simp only [eve]
    rw [PMF.map_apply, tsum_eq_single (0 : Fin 4)]
    · simp only [decide_true, ↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fin, ENNReal.toReal_inv]
      norm_num
    · intro j hj
      simp only [hj, decide_false, Bool.true_eq_false, ↓reduceIte]
  rw [heve]
  norm_num

/-! ## Proposition 1: Computational Exchangeability (`prop:exchange`, `main.tex:616-626`) -/

/-- **Counterexample to Literal Raw-Output Exchangeability
(`prop:exchange`, `main.tex:616-621`)**:
Without assuming that the scenario inputs/outputs are themselves exchangeable (or restricting
the adversary to the medium transcript), distinct deterministic outputs `y = ![false, true]`
and the transposition `perm = Equiv.swap 0 1` are distinguished with constant advantage `1`
(which is not negligible in `n`) by the constant-time projection `A z = z 1`. -/
theorem exchangeability_raw_output_counterexample :
    let y : Fin 2 → Bool := ![false, true]
    let perm : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let A : (Fin 2 → Bool) → PMF Bool := fun z ↦ PMF.pure (z 1)
    |(A y true).toReal - (A (y ∘ perm) true).toReal| = 1 ∧
    ¬ Cslib.Crypto.Negligible (fun _ : ℕ ↦ (1 : ℝ≥0)) := by
  refine ⟨?_, Cslib.Crypto.not_negligible_const one_ne_zero⟩
  have hy1 : (![false, true] : Fin 2 → Bool) 1 = true := rfl
  have hyp1 : ((![false, true] : Fin 2 → Bool) ∘ Equiv.swap 0 1) 1 = false := by
    simp only [Function.comp_apply, Equiv.swap_apply_right, Matrix.cons_val_zero]
  simp only [hy1, hyp1, PMF.pure_apply_self, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero, abs_one]

/-- Embedded and uniformly computed medium transcript `(M', M'')` for deterministic scenario
inputs `inputs : Fin W → Fin L → Fin ℓ → Bool` placed at uniformly random disjoint locations. -/
@[expose] noncomputable def mediumTranscriptPMF {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (covers : Fin W → D)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (C : DCMCircuit M W) :
    PMF ((Fin W → D) × (Fin W → D)) :=
  (locGenPMF P L ℓ hcap).bind fun loc ↦
    (Cslib.Probability.PMF.pi (fun _ : Fin W ↦ Cslib.Probability.PMF.pi (fun _ : P ↦ π))).map
      fun noise ↦
        let m' : Fin W → D := embedMedium M covers loc inputs noise
        (m', applyCircuitUniform M C m')

/-- **Repair 1 of Proposition 1 — Exact Medium-Transcript Exchangeability
(`main.tex:616-626, 849`)**:
For **arbitrary** (even distinct deterministic) scenario inputs `inputs` and **any**
permutation `perm : Equiv.Perm (Fin L)` of scenario indices, permuting the scenario inputs
produces the **exact same** transcript distribution `(M', M'')`. Hence every adversary has
distinguishing advantage identically `0` (trivially `≤ negl(n)`). -/
theorem medium_transcript_exchangeable {D P : Type*} {κ W L ℓ : ℕ}
    [Fintype P]
    (M : DeniableComputationMedium D P κ) (π : PMF Bool)
    (hcap : L * ℓ ≤ Fintype.card P) (covers : Fin W → D)
    (inputs : Fin W → Fin L → Fin ℓ → Bool) (C : DCMCircuit M W)
    (perm : Equiv.Perm (Fin L))
    (A : (Fin W → D) × (Fin W → D) → PMF Bool) :
    let permInputs : Fin W → Fin L → Fin ℓ → Bool := fun w j i ↦ inputs w (perm j) i
    mediumTranscriptPMF M π hcap covers permInputs C =
      mediumTranscriptPMF M π hcap covers inputs C ∧
    |((mediumTranscriptPMF M π hcap covers inputs C).bind A true).toReal -
      ((mediumTranscriptPMF M π hcap covers permInputs C).bind A true).toReal| = 0 := by
  intro permInputs
  -- Pre-composing `loc` with `perm × id` is a bijection on `OrderedLocations P L ℓ`.
  let permLoc : OrderedLocations P L ℓ ≃ OrderedLocations P L ℓ :=
    { toFun := fun loc ↦ (Equiv.prodCongr perm (Equiv.refl (Fin ℓ))).toEmbedding.trans loc
      invFun := fun loc ↦ (Equiv.prodCongr perm.symm (Equiv.refl (Fin ℓ))).toEmbedding.trans loc
      left_inv := fun loc ↦ by
        ext ⟨j, i⟩
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.refl_apply, Equiv.apply_symm_apply]
      right_inv := fun loc ↦ by
        ext ⟨j, i⟩
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.refl_apply, Equiv.symm_apply_apply] }
  have hembed_eq : ∀ (loc : OrderedLocations P L ℓ) (w : Fin W) (noise : P → Bool),
      embedBits (permLoc loc) (permInputs w) noise = embedBits loc (inputs w) noise := by
    intro loc w noise
    classical
    funext p
    by_cases hp : p ∈ allSecretPos loc
    · obtain ⟨⟨j, i⟩, rfl⟩ := mem_allSecretPos_iff.mp hp
      have heq : permLoc loc (perm.symm j, i) = loc (j, i) := by
        simp only [permLoc, Equiv.coe_fn_mk, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          Equiv.apply_symm_apply]
      rw [← heq, embedBits_loc, heq, embedBits_loc]
      simp only [permInputs, Equiv.apply_symm_apply]
    · have hp' : p ∉ allSecretPos (permLoc loc) := by
        rw [mem_allSecretPos_iff]
        rintro ⟨⟨j, i⟩, hx⟩
        exact hp (mem_allSecretPos_iff.mpr ⟨(perm j, i), by
          simpa only [permLoc, Equiv.coe_fn_mk, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply] using
            hx⟩)
      rw [embedBits_of_notMem _ _ _ hp', embedBits_of_notMem _ _ _ hp]
  have hdist :
      mediumTranscriptPMF M π hcap covers permInputs C =
        mediumTranscriptPMF M π hcap covers inputs C := by
    unfold mediumTranscriptPMF
    rw [← locGenPMF_bind_equiv hcap permLoc]
    congr 1
    funext loc
    congr 1
    funext noise
    have hmed : embedMedium M covers (permLoc loc) permInputs noise =
        embedMedium M covers loc inputs noise := by
      funext w
      simp only [embedMedium_apply, hembed_eq loc w (noise w)]
    rw [hmed]
  exact ⟨hdist, by rw [hdist, sub_self, abs_zero]⟩

/-- **Repair 2 of Proposition 1 — Exact Output-Vector Exchangeability (`main.tex:616-622, 849`)**:
Whenever the joint scenario distribution `scenDist : PMF (Fin L → Scenario)` is
permutation-invariant (in particular, any i.i.d. scenario distribution `PMF.pi (fun _ ↦ μ)`),
the induced output vector distribution `outDist := scenDist.map (fun s j ↦ eval (s j))` is
strictly exchangeable: for every permutation `perm : Equiv.Perm (Fin L)` and every adversary
`A`, `|Pr[A(y) = 1] - Pr[A(perm(y)) = 1]| = 0`. -/
theorem output_vector_exchangeable {Scenario Out : Type*} {L : ℕ}
    (scenDist : PMF (Fin L → Scenario)) (eval : Scenario → Out)
    (perm : Equiv.Perm (Fin L))
    (hinv : scenDist.map (fun s ↦ s ∘ perm) = scenDist)
    (A : (Fin L → Out) → PMF Bool) :
    let outDist : PMF (Fin L → Out) := scenDist.map fun s j ↦ eval (s j)
    outDist.map (fun y ↦ y ∘ perm) = outDist ∧
    |(outDist.bind A true).toReal - ((outDist.map fun y ↦ y ∘ perm).bind A true).toReal| = 0 := by
  intro outDist
  have hout : outDist.map (fun y ↦ y ∘ perm) = outDist := by
    simp only [outDist, PMF.map_comp]
    have hcomm :
        ((fun y : Fin L → Out ↦ y ∘ perm) ∘ fun s : Fin L → Scenario ↦ fun j ↦ eval (s j)) =
          ((fun s : Fin L → Scenario ↦ fun j ↦ eval (s j)) ∘ fun s ↦ s ∘ perm) := rfl
    rw [hcomm, ← PMF.map_comp, hinv]
  exact ⟨hout, by rw [hout, sub_self, abs_zero]⟩

/-- Any i.i.d. scenario distribution `Cslib.Probability.PMF.pi (fun _ : Fin L ↦ μ)` is
permutation-invariant, hence satisfies `output_vector_exchangeable`. -/
theorem iid_scenario_perm_invariant {Scenario : Type*} [Finite Scenario] {L : ℕ}
    (μ : PMF Scenario) (perm : Equiv.Perm (Fin L)) :
    (Cslib.Probability.PMF.pi (fun _ : Fin L ↦ μ)).map (fun s ↦ s ∘ perm) =
      Cslib.Probability.PMF.pi (fun _ : Fin L ↦ μ) := by
  classical
  ext s
  rw [PMF.map_apply, tsum_eq_single (s ∘ perm.symm)]
  · have hok : s = (s ∘ perm.symm) ∘ perm := by
      funext j; simp only [Function.comp_apply, Equiv.symm_apply_apply]
    split_ifs
    rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
    exact Equiv.prod_comp perm.symm (fun j ↦ μ (s j))
  · intro f hf
    have hne : s ≠ f ∘ perm := by
      intro h
      apply hf
      funext j
      have := congrFun h (perm.symm j)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this.symm
    simp only [hne, ↓reduceIte]

end Papers.arxiv_2605_01985

end
