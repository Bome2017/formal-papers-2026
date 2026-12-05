module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25914.Main
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B: Counterexample to `lifting.tex` Equations (16), (18), (19) and Sharp Repair

Formalizes our analysis of Appendix B (`lifting.tex`, `arXiv:2603.25914`):

* `counterexampleProtocol` and `disproof_lifting_eq16_eq18_eq19`:
  A unified 2-bit-per-query 2.5-round protocol (`|U| = 0`, `|Φ(U)| = 0`, `|A_q| = 2`) where
  `S | A_{Q_all}` and every block `S_q | S_{<q}, A_{Q_all}` are **exact flat distributions**
  (satisfying all clauses of Skórski's chain-rule partition with `ε = 0, δ = 0, |B| = 1,
  Pr[G_B = 1] = 1`) and `H̃_∞(S | A_{Q_all}) = (m - 1) n`, yet for **every** `q : Fin m`,
  `H̃_∞(S_q | S_{<q}, A_{Q_all}) ≤ log₂ m` and `H̃_∞(S_Q | Z) ≤ log₂ m`. This simultaneously
  refutes Equations (16), (18), and (19) of `lifting.tex` (lines 90, 111–112, 155).
* `innerProduct_isProductDiscrepancyHard`:
  Proves that `innerProductBool` under the uniform distribution satisfies
  `IsProductDiscrepancyHard` with min-entropy loss `loss n = n ^ (9 / 20)`.
* `liftingTheorem_repaired` and `liftingTheorem_max_repaired`:
  Sharp repaired lifting theorem proving the full `Ω((log n / log log n)²)` cell-probe lower bound
  for any family `(f, μS)` satisfying `IsProductDiscrepancyHard` with `loss n = n ^ (9 / 20)`,
  directly via `lemma_min_entropy_s_q`, `lemma_min_entropy_x`, `lemma_correlation`, and Pinsker's
  inequality (bypassing Skórski's Theorem B.2 entirely).
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.CellProbe Cslib.BitString Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators ENNReal

/-! ### Part 1: Unified 2-Bit-per-Query Counterexample Refuting Equations (16), (18), (19) -/

/-- The 2-bit-per-query counterexample protocol (`|U| = 0`, `|Φ(U)| = 0`, `|A_q| = 2`):
Alice draws a uniform secret index `j : Fin m` and, for each query `q : Fin m`, outputs the
`q`-th bit of `j` together with the `q`-th bit of `S_j` (padded with `false` for `q ≥ n`). -/
@[expose] noncomputable def counterexampleProtocol (m n : ℕ) [NeZero m] :
    MultiphaseProtocol25 m n where
  MsgU := PUnit
  MsgPhi := PUnit
  MsgA := Bool × Bool
  RandPhi := PUnit
  RandA := Fin m
  RandB := PUnit
  merlin := fun _ _ => PUnit.unit
  phi := fun _ _ => PUnit.unit
  alice := fun vecS _ j q =>
    (j.1.testBit q.1, if h : q.1 < n then vecS j ⟨q.1, h⟩ else false)
  bob := fun _ _ _ _ _ _ => false
  randPhiDist := PMF.pure PUnit.unit
  randADist := uniformOfFintype (Fin m)
  randBDist := PMF.pure PUnit.unit

/-- Alice's transcript in `counterexampleProtocol` uniquely determines `(j, S_j)` when `n ≤ m`. -/
private lemma counterexample_alice_injective {m n : ℕ} [NeZero m] (hnm : n ≤ m) :
    Function.Injective (fun p : Fin m × BitString n =>
      (counterexampleProtocol m n).alice (fun _ => p.2) PUnit.unit p.1) := by
  intro ⟨j1, s1⟩ ⟨j2, s2⟩ h
  have h1 : ∀ q : Fin m, j1.1.testBit q.1 = j2.1.testBit q.1 := fun q =>
    congrArg Prod.fst (congrFun h q)
  have hj : j1 = j2 := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < m
    · exact h1 ⟨k, hk⟩
    · have hlt1 : j1.1 < 2 ^ k :=
        lt_of_lt_of_le j1.2 ((Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hlt2 : j2.1 < 2 ^ k :=
        lt_of_lt_of_le j2.2 ((Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  subst hj
  have hs : s1 = s2 := by
    funext i
    have hi := congrArg Prod.snd (congrFun h ⟨i.1, lt_of_lt_of_le i.2 hnm⟩)
    simpa [counterexampleProtocol, i.2] using hi
  exact congrArg (j1, ·) hs

/-- **Disproof of `lifting.tex` Equations (16), (18), and (19)** (`arXiv:2603.25914`, Appendix B,
lines 90, 111–112, and 155):
For every `m ≥ n ≥ 4`, the 2-bit-per-query protocol `P := counterexampleProtocol m n` satisfies:
1. `|U| ≤ 0`, `|Φ(U)| ≤ 0`, and `|A_q| ≤ 2`;
2. `H̃_∞(vecS | A_{Q_all}) = (m - 1) * n`, and for every `aAll` in the support of `A_{Q_all}`,
   `vecS | (A_{Q_all} = aAll)` is **exact-flat** with `minEntropy = (m - 1) * n` (satisfying all
   hypotheses of Skórski's chain-rule partition with `ε = 0, δ = 0, |B| = 1, Pr[G_B = 1] = 1`);
3. Yet for **every** `q : Fin m`, `H̃_∞(S_q | A_{Q_all}) ≤ log₂ m`,
   `H̃_∞(S_q | A_{Q_all}, S_{<q}) ≤ log₂ m` (refuting Eq (16) and Eq (18)), and
   `H̃_∞(S_Q | Z) ≤ log₂ m` (refuting Eq (19)). -/
theorem disproof_lifting_eq16_eq18_eq19 {m n : ℕ} [NeZero m] (hnm : n ≤ m) :
    let P := counterexampleProtocol m n
    let μS := uniformOfFintype (BitString n)
    let ν := P.fullJoint μS
    P.HasMsgUBound 0 ∧ P.HasMsgPhiBound 0 ∧ P.HasMsgABound 2 ∧
    avgMinEntropy (ν.map fun o => (P.varAAll o, o.1)) = ((m - 1) * n : ℝ) ∧
    (∀ aAll ∈ (ν.map P.varAAll).support,
      minEntropy (conditionalSnd (ν.map fun o => (P.varAAll o, o.1)) aAll) =
        ((m - 1) * n : ℝ)) ∧
    (∀ q : Fin m,
      avgMinEntropy (ν.map fun o => (P.varAAll o, o.1 q)) ≤ Real.logb 2 (m : ℝ) ∧
      avgMinEntropy (ν.map fun o => ((P.varAAll o, MultiphaseProtocol25.prefixVecS o.1 q),
        o.1 q)) ≤ Real.logb 2 (m : ℝ)) ∧
    avgMinEntropy (ν.map fun o => (P.varZ o, P.varSQ o)) ≤ Real.logb 2 (m : ℝ) := by
  classical
  let P := counterexampleProtocol m n
  let μS := uniformOfFintype (BitString n)
  let ν := P.fullJoint μS
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  have hcard_db : Fintype.card (Fin m → BitString n) = 2 ^ (m * n) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_bs,
      ← pow_mul, mul_comm]
  -- Exact joint mass of `(A_{Q_all}, vecS)` under `ν`:
  let enc : Fin m × BitString n → (Fin m → P.MsgA) := fun p =>
    P.alice (fun _ => p.2) PUnit.unit p.1
  have henc_inj : Function.Injective enc := counterexample_alice_injective hnm
  have halice_eq : ∀ (vecS : Fin m → BitString n) (j : Fin m),
      P.alice vecS PUnit.unit j = enc (j, vecS j) := by
    intro vecS j; funext q; rfl
  have hjoint_vecS : ∀ (aAll : Fin m → P.MsgA) (vecS : Fin m → BitString n),
      (ν.map fun o => (P.varAAll o, o.1)) (aAll, vecS) =
        ∑ j : Fin m, if aAll = enc (j, vecS j) then
          ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹) else 0 := by
    intro aAll vecS
    rw [PMF.map_apply, tsum_fintype]
    dsimp only [ν]
    simp only [Fintype.sum_prod_type]
    simp_rw [fullJoint_apply]
    rw [Finset.sum_eq_single vecS]
    · simp only [Prod.mk.injEq, and_true, P.varAAll_mk]
      have hX := (uniformOfFintype (BitString n)).tsum_coe
      have hQ := (uniformOfFintype (Fin m)).tsum_coe
      rw [tsum_fintype] at hX hQ
      have h1 : ∀ (X : BitString n) (q : Fin m) (j : Fin m),
          (if aAll = P.alice vecS (P.phi (P.merlin vecS X) PUnit.unit) j then
            (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
              ((uniformOfFintype (Fin m)) q *
                (P.randPhiDist PUnit.unit * (P.randADist j * P.randBDist PUnit.unit)))) else 0) =
          (uniformOfFintype (BitString n)) X * ((uniformOfFintype (Fin m)) q *
            (if aAll = enc (j, vecS j) then
              ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹) else 0)) := by
        intro X q j
        have hpa : P.alice vecS (P.phi (P.merlin vecS X) PUnit.unit) j = enc (j, vecS j) :=
          halice_eq vecS j
        rw [hpa]
        have hpi : (pi fun _ : Fin m => μS) vecS = ((2 : ℝ≥0∞) ^ (m * n))⁻¹ := by
          simp only [pi_apply, μS, uniformOfFintype_apply, hcard_bs, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow, ← pow_mul, mul_comm,
            Nat.cast_pow, Nat.cast_ofNat]
        have hj : P.randADist j = (m : ℝ≥0∞)⁻¹ := by
          change (uniformOfFintype (Fin m)) j = (m : ℝ≥0∞)⁻¹
          rw [uniformOfFintype_apply, Fintype.card_fin]
        have hp : P.randPhiDist PUnit.unit = 1 := PMF.pure_apply_self PUnit.unit
        have hb : P.randBDist PUnit.unit = 1 := PMF.pure_apply_self PUnit.unit
        rw [hpi, hj, hp, hb, mul_one, one_mul]
        split_ifs <;> ring
      have hunit : ∀ (g : P.RandPhi → P.RandA → P.RandB → ℝ≥0∞),
          (∑ rPhi : P.RandPhi, ∑ rA : P.RandA, ∑ rB : P.RandB, g rPhi rA rB) =
          ∑ j : Fin m, g PUnit.unit j PUnit.unit := fun g =>
        (Finset.sum_eq_single_of_mem (PUnit.unit : P.RandPhi) (Finset.mem_univ _)
          (fun (x : PUnit) _ hx => absurd (Subsingleton.elim x PUnit.unit) hx)).trans
          (Finset.sum_congr rfl fun (j : Fin m) _ =>
            Finset.sum_eq_single_of_mem (PUnit.unit : P.RandB) (Finset.mem_univ _)
              (fun (x : PUnit) _ hx => absurd (Subsingleton.elim x PUnit.unit) hx))
      have hswap : ∑ X : BitString n, ∑ q : Fin m, ∑ rPhi : P.RandPhi, ∑ rA : P.RandA,
          ∑ rB : P.RandB,
          (if aAll = P.alice vecS (P.phi (P.merlin vecS X) rPhi) rA then
            (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
              ((uniformOfFintype (Fin m)) q *
                (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB)))) else 0) =
          ∑ j : Fin m, if aAll = enc (j, vecS j) then
            ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹) else 0 := by
        simp_rw [hunit, h1, ← Finset.mul_sum, ← Finset.sum_mul, hQ, one_mul, hX, one_mul]
      exact hswap
    · intro vecS' _ hne
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ vecS) h
  -- Shared slice-count and `ENNReal` power-cancellation helpers:
  have hpow_split : (2 : ℝ≥0∞) ^ (m * n) = (2 : ℝ≥0∞) ^ ((m - 1) * n) * (2 : ℝ≥0∞) ^ n := by
    rw [← pow_add, show (m - 1) * n + n = m * n by
      have : (m - 1) * n + 1 * n = (m - 1 + 1) * n := (Nat.add_mul _ _ _).symm
      rw [one_mul, Nat.sub_add_cancel hm_pos] at this; exact this]
  have hcnt_slice : ∀ (j0 : Fin m) (s0 : BitString n),
      (Finset.univ.filter fun vecS : Fin m → BitString n => vecS j0 = s0).card =
        2 ^ ((m - 1) * n) := by
    intro j0 s0
    let e : {vecS : Fin m → BitString n // vecS j0 = s0} ≃
        ({k : Fin m // k ≠ j0} → BitString n) :=
      { toFun := fun v k => v.1 k.1
        invFun := fun f => ⟨fun k => if hk : k = j0 then s0 else f ⟨k, hk⟩, by simp⟩
        left_inv := fun v => by
          apply Subtype.ext; funext k; by_cases hk : k = j0
          · subst hk; simp [v.2]
          · simp [hk]
        right_inv := fun f => by funext k; simp [k.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin, hcard_bs, ← pow_mul, mul_comm]
  have hmass_cancel : ((2 ^ ((m - 1) * n) : ℕ) : ℝ≥0∞) *
      ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹) = (m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    have hpow_ne0 : (2 : ℝ≥0∞) ^ ((m - 1) * n) ≠ 0 := by positivity
    have hpow_top : (2 : ℝ≥0∞) ^ ((m - 1) * n) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    rw [hpow_split, ENNReal.mul_inv (Or.inl hpow_ne0) (Or.inl hpow_top)]
    have hcast : (((2 ^ ((m - 1) * n) : ℕ) : ℝ≥0∞)) = (2 : ℝ≥0∞) ^ ((m - 1) * n) := by norm_cast
    rw [hcast]
    calc (2 : ℝ≥0∞) ^ ((m - 1) * n) *
          ((m : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ ((m - 1) * n))⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹))
        = ((2 : ℝ≥0∞) ^ ((m - 1) * n) * ((2 : ℝ≥0∞) ^ ((m - 1) * n))⁻¹) *
            ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹) := by ring
      _ = (m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hpow_ne0 hpow_top, one_mul]
  -- Exact marginal mass of `A_{Q_all}`:
  have hmarg_aAll : ∀ aAll : Fin m → P.MsgA,
      (ν.map P.varAAll) aAll =
        if ∃ p : Fin m × BitString n, aAll = enc p then
          ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹) else 0 := by
    intro aAll
    have hfst : (ν.map fun o => (P.varAAll o, o.1)).map Prod.fst = ν.map P.varAAll := by
      rw [PMF.map_comp]; rfl
    rw [← hfst, PMF.map_apply, tsum_fintype]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single aAll]
    · simp only [↓reduceIte]
      simp_rw [hjoint_vecS]
      rw [Finset.sum_comm]
      by_cases hex : ∃ p : Fin m × BitString n, aAll = enc p
      · obtain ⟨⟨j0, s0⟩, rfl⟩ := hex
        simp only [show ∃ p : Fin m × BitString n, enc (j0, s0) =
          enc p from ⟨(j0, s0), rfl⟩, ↓reduceIte]
        rw [Finset.sum_eq_single j0]
        · have hfilter : ∑ vecS : Fin m → BitString n,
              (if enc (j0, s0) = enc (j0, vecS j0) then
                ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹) else 0) =
              ∑ _vecS ∈ Finset.univ.filter (fun vecS : Fin m → BitString n => vecS j0 = s0),
                ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun vecS _ => ?_
            by_cases hv : vecS j0 = s0
            · simp [hv]
            · have hne : enc (j0, s0) ≠ enc (j0, vecS j0) := fun heq =>
                hv ((Prod.mk.inj (henc_inj heq)).2).symm
              simp [hv, hne]
          rw [hfilter, Finset.sum_const, hcnt_slice j0 s0, nsmul_eq_mul, hmass_cancel]
        · intro j _ hne
          refine Finset.sum_eq_zero fun vecS _ => ?_
          have : enc (j0, s0) ≠ enc (j, vecS j) := fun heq =>
            hne ((Prod.mk.inj (henc_inj heq)).1).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun vecS _ => ?_
        have : aAll ≠ enc (j, vecS j) := fun heq => hex ⟨(j, vecS j), heq⟩
        simp [this]
    · intro a' _ hne
      exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ aAll) h
  -- Exact conditional min-entropy `H_∞(vecS | A_{Q_all} = aAll) = (m - 1) n` on every supported
  -- `aAll`:
  have hflat : ∀ aAll ∈ (ν.map P.varAAll).support,
      minEntropy (conditionalSnd (ν.map fun o => (P.varAAll o, o.1)) aAll) =
        ((m - 1) * n : ℝ) := by
    intro aAll haAll
    have hfst : (ν.map fun o => (P.varAAll o, o.1)).map Prod.fst = ν.map P.varAAll := by
      rw [PMF.map_comp]; rfl
    have haAll' : aAll ∈ ((ν.map fun o => (P.varAAll o, o.1)).map Prod.fst).support := by
      rwa [hfst]
    have hne0 : (ν.map P.varAAll) aAll ≠ 0 := (PMF.mem_support_iff _ _).mp haAll
    have hex : ∃ p : Fin m × BitString n, aAll = enc p := by
      by_contra h
      have := hmarg_aAll aAll
      simp only [h, ↓reduceIte] at this
      exact hne0 this
    obtain ⟨⟨j0, s0⟩, rfl⟩ := hex
    have hcond_val : ∀ vecS : Fin m → BitString n,
        (conditionalSnd (ν.map fun o => (P.varAAll o, o.1)) (enc (j0, s0)) vecS).toReal =
          if vecS j0 = s0 then (2 : ℝ) ^ (-(((m - 1) * n : ℕ) : ℝ)) else 0 := by
      intro vecS
      rw [conditionalSnd_apply _ _ haAll', hfst, hmarg_aAll, hjoint_vecS]
      simp only [show ∃ p : Fin m × BitString n, enc (j0, s0) = enc p from ⟨(j0, s0), rfl⟩,
        ↓reduceIte]
      rw [Finset.sum_eq_single j0]
      · by_cases hv : vecS j0 = s0
        · simp only [hv, ↓reduceIte]
          have hpow_ne0 : (2 : ℝ≥0∞) ^ ((m - 1) * n) ≠ 0 := by positivity
          have hpow_top : (2 : ℝ≥0∞) ^ ((m - 1) * n) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
          have hden_ne0 : (m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ 0 := by
            refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m))
              (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by simp)))
          have hden_top : (m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
              (ENNReal.inv_ne_top.mpr (by positivity))
          rw [hpow_split, ENNReal.mul_inv (Or.inl hpow_ne0) (Or.inl hpow_top)]
          have hnum : (m : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ ((m - 1) * n))⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹) =
              (((2 : ℝ≥0∞) ^ ((m - 1) * n))⁻¹) * ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹) := by ring
          rw [hnum, ENNReal.mul_div_cancel_right hden_ne0 hden_top, ENNReal.toReal_inv,
            ENNReal.toReal_pow, ENNReal.toReal_ofNat, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
        · have hne : enc (j0, s0) ≠ enc (j0, vecS j0) := fun heq =>
            hv ((Prod.mk.inj (henc_inj heq)).2).symm
          simp only [hv, hne, ↓reduceIte, ENNReal.zero_div, ENNReal.toReal_zero]
      · intro j _ hne
        have : enc (j0, s0) ≠ enc (j, vecS j) := fun heq =>
          hne ((Prod.mk.inj (henc_inj heq)).1).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun vecS => (conditionalSnd (ν.map fun o => (P.varAAll o, o.1))
          (enc (j0, s0)) vecS).toReal) = (2 : ℝ) ^ (-(((m - 1) * n : ℕ) : ℝ)) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun vecS _ => ?_
        rw [hcond_val vecS]
        split_ifs
        · exact le_rfl
        · positivity
      · have hle := Finset.le_sup'
          (fun vecS => (conditionalSnd (ν.map fun o => (P.varAAll o, o.1))
            (enc (j0, s0)) vecS).toReal)
          (Finset.mem_univ (fun _ : Fin m => s0))
        simp only [hcond_val (fun _ => s0), ↓reduceIte] at hle
        exact hle
    have hmin_eq := rpow_neg_minEntropy_eq_sup'
      (conditionalSnd (ν.map fun o => (P.varAAll o, o.1)) (enc (j0, s0)))
    rw [hsup] at hmin_eq
    have hneg := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)).mp hmin_eq
    push_cast at hneg
    rw [Nat.cast_sub hm_pos, Nat.cast_one] at hneg
    linarith
  -- Exact average min-entropy `H̃_∞(vecS | A_{Q_all}) = (m - 1) n`:
  have havg_full : avgMinEntropy (ν.map fun o => (P.varAAll o, o.1)) = ((m - 1) * n : ℝ) := by
    have hfst : (ν.map fun o => (P.varAAll o, o.1)).map Prod.fst = ν.map P.varAAll := by
      rw [PMF.map_comp]; rfl
    rw [avgMinEntropy_eq_sum]
    have hsum : ∑ aAll : Fin m → P.MsgA,
        (((ν.map fun o => (P.varAAll o, o.1)).map Prod.fst) aAll).toReal *
          (2 : ℝ) ^ (-minEntropy (conditionalSnd (ν.map fun o => (P.varAAll o, o.1)) aAll)) =
        (2 : ℝ) ^ (-(((m - 1) * n : ℝ))) := by
      calc _ = ∑ aAll : Fin m → P.MsgA,
              (((ν.map fun o => (P.varAAll o, o.1)).map Prod.fst) aAll).toReal *
                (2 : ℝ) ^ (-(((m - 1) * n : ℝ))) := by
            refine Finset.sum_congr rfl fun aAll _ => ?_
            by_cases ha : aAll ∈ (ν.map P.varAAll).support
            · rw [hflat aAll ha]
            · have h0 : (((ν.map fun o => (P.varAAll o, o.1)).map Prod.fst) aAll) = 0 := by
                rw [hfst]; exact (PMF.apply_eq_zero_iff _ _).mpr ha
              simp [h0]
        _ = (2 : ℝ) ^ (-(((m - 1) * n : ℝ))) := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    rw [hsum, Real.logb_rpow (by norm_num) (by norm_num), neg_neg]
  -- Upper bound `H̃_∞(S_q | A_{Q_all}) ≤ log₂ m` for EVERY `q : Fin m`:
  have hper_q : ∀ q : Fin m,
      avgMinEntropy (ν.map fun o => (P.varAAll o, o.1 q)) ≤ Real.logb 2 (m : ℝ) := by
    intro q
    set Jq := ν.map fun o => (P.varAAll o, o.1 q)
    have hge : ((m : ℝ))⁻¹ ≤ (2 : ℝ) ^ (-avgMinEntropy Jq) := by
      rw [rpow_neg_avgMinEntropy_eq_sum_sup'_joint]
      have hsub : ∑ aAll ∈ Finset.univ.image (fun s : BitString n => enc (q, s)),
          Finset.univ.sup' Finset.univ_nonempty (fun s => (Jq (aAll, s)).toReal) ≤
          ∑ aAll : Fin m → P.MsgA,
            Finset.univ.sup' Finset.univ_nonempty (fun s => (Jq (aAll, s)).toReal) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          (ENNReal.toReal_nonneg).trans
            (Finset.le_sup' (fun s => (Jq (_, s)).toReal) (Finset.mem_univ (fun _ => false)))
      refine le_trans ?_ hsub
      rw [Finset.sum_image (fun s1 _ s2 _ h => (Prod.mk.inj (henc_inj h)).2)]
      have hpt : ∀ s : BitString n,
          ((m : ℝ) * (2 : ℝ) ^ n)⁻¹ ≤
            Finset.univ.sup' Finset.univ_nonempty (fun s' => (Jq (enc (q, s), s')).toReal) := by
        intro s
        refine le_trans ?_ (Finset.le_sup' (fun s' => (Jq (enc (q, s), s')).toReal)
          (Finset.mem_univ s))
        -- Lower-bound `Jq (enc (q, s), s)` by the mass of `rA = q, vecS q = s`:
        have hJq_eq : (Jq (enc (q, s), s)) =
            ∑ vecS : Fin m → BitString n,
              if vecS q = s then (ν.map fun o => (P.varAAll o, o.1)) (enc (q, s), vecS)
              else 0 := by
          have hmap : Jq = (ν.map fun o => (P.varAAll o, o.1)).map fun p => (p.1, p.2 q) := by
            rw [PMF.map_comp]; rfl
          rw [hmap, PMF.map_apply, tsum_fintype]
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (enc (q, s))]
          · refine Finset.sum_congr rfl fun vecS _ => ?_
            simp only [Prod.mk.injEq, true_and, eq_comm]
          · intro a' _ hne
            exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hJq_val : Jq (enc (q, s), s) = (m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
          rw [hJq_eq]
          simp_rw [hjoint_vecS]
          have hfilt : (∑ vecS : Fin m → BitString n,
              if vecS q = s then ∑ j : Fin m,
                if enc (q, s) = enc (j, vecS j) then
                  (m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹ else 0
              else 0) =
              ∑ _vecS ∈ Finset.univ.filter (fun vecS : Fin m → BitString n => vecS q = s),
                ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun vecS _ => ?_
            by_cases hv : vecS q = s
            · simp only [hv, ↓reduceIte]
              rw [Finset.sum_eq_single q]
              · simp [hv]
              · intro j _ hne
                have : enc (q, s) ≠ enc (j, vecS j) := fun heq =>
                  hne ((Prod.mk.inj (henc_inj heq)).1).symm
                simp [this]
              · intro h; exact absurd (Finset.mem_univ q) h
            · simp [hv]
          rw [hfilt, Finset.sum_const, hcnt_slice q s, nsmul_eq_mul, hmass_cancel]
        rw [hJq_val, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, mul_inv]
      calc ((m : ℝ))⁻¹ = (2 : ℝ) ^ n * ((m : ℝ) * (2 : ℝ) ^ n)⁻¹ := by field_simp
        _ = ∑ _s : BitString n, ((m : ℝ) * (2 : ℝ) ^ n)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, hcard_bs, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
        _ ≤ _ := Finset.sum_le_sum fun s _ => hpt s
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hge
    rw [Real.logb_inv, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  -- Conditioning on `S_{<q}` or `Z` can only decrease `avgMinEntropy`:
  have hper_q_pref : ∀ q : Fin m,
      avgMinEntropy (ν.map fun o => ((P.varAAll o, MultiphaseProtocol25.prefixVecS o.1 q),
        o.1 q)) ≤ Real.logb 2 (m : ℝ) := fun q => by
    have h := avgMinEntropy_conditioning_le
      (ν.map fun o => ((P.varAAll o, MultiphaseProtocol25.prefixVecS o.1 q), o.1 q))
    rw [PMF.map_comp] at h
    exact h.trans (hper_q q)
  have hZ : avgMinEntropy (ν.map fun o => (P.varZ o, P.varSQ o)) ≤ Real.logb 2 (m : ℝ) := by
    -- Drop `(Φ(U), S_{<Q}, B_Q)` keeping `(A_{Q_all}, Q)`:
    have hdrop1 : avgMinEntropy (ν.map fun o => (P.varZ o, P.varSQ o)) ≤
        avgMinEntropy (ν.map fun o => ((P.varAAll o, o.2.2.1), P.varSQ o)) := by
      let e : P.VarZType m n → ((Fin m → P.MsgA) × Fin m) ×
          (P.MsgPhi × (Fin m → Option (BitString n)) × Bool) :=
        fun z => ((z.1.2.1, z.1.2.2.2), (z.1.1, z.1.2.2.1, z.2))
      have he : Function.Injective e := by
        intro ⟨⟨p1, a1, pr1, q1⟩, b1⟩ ⟨⟨p2, a2, pr2, q2⟩, b2⟩ h
        simp only [e, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
        rfl
      have hinj := avgMinEntropy_map_fst_of_injective
        (ν.map fun o => (P.varZ o, P.varSQ o)) he
      have hcond := avgMinEntropy_conditioning_le
        ((ν.map fun o => (P.varZ o, P.varSQ o)).map (Prod.map e id))
      rw [hinj, PMF.map_comp, PMF.map_comp] at hcond
      exact hcond
    -- By definition, `2^(-H̃_∞(S_Q | A_{Q_all}, Q)) = (1/m) ∑_q 2^(-H̃_∞(S_q | A_{Q_all})) ≥ 1/m`:
    have hAQ : avgMinEntropy (ν.map fun o => ((P.varAAll o, o.2.2.1), P.varSQ o)) ≤
        Real.logb 2 (m : ℝ) := by
      set JAQ := ν.map fun o => ((P.varAAll o, o.2.2.1), P.varSQ o)
      have hge : ((m : ℝ))⁻¹ ≤ (2 : ℝ) ^ (-avgMinEntropy JAQ) := by
        rw [rpow_neg_avgMinEntropy_eq_sum_sup'_joint, Fintype.sum_prod_type, Finset.sum_comm]
        have hq_lb : ∀ q : Fin m, ((m : ℝ) ^ 2)⁻¹ ≤
            ∑ aAll : Fin m → P.MsgA,
              Finset.univ.sup' Finset.univ_nonempty (fun s => (JAQ ((aAll, q), s)).toReal) := by
          intro q
          have hsub : ∑ aAll ∈ Finset.univ.image (fun s : BitString n => enc (q, s)),
              Finset.univ.sup' Finset.univ_nonempty (fun s => (JAQ ((aAll, q), s)).toReal) ≤
              ∑ aAll : Fin m → P.MsgA,
                Finset.univ.sup' Finset.univ_nonempty (fun s => (JAQ ((aAll, q), s)).toReal) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              (ENNReal.toReal_nonneg).trans
                (Finset.le_sup' (fun s => (JAQ ((_, q), s)).toReal)
                  (Finset.mem_univ (fun _ => false)))
          refine le_trans ?_ hsub
          rw [Finset.sum_image (fun s1 _ s2 _ h => (Prod.mk.inj (henc_inj h)).2)]
          have hpt : ∀ s : BitString n, ((m : ℝ) ^ 2 * (2 : ℝ) ^ n)⁻¹ ≤
              Finset.univ.sup' Finset.univ_nonempty
                (fun s' => (JAQ ((enc (q, s), q), s')).toReal) := by
            intro s
            refine le_trans ?_ (Finset.le_sup' (fun s' => (JAQ ((enc (q, s), q), s')).toReal)
              (Finset.mem_univ s))
            -- `Q` is independent of `(vecS, rA)` with uniform mass `1/m`:
            have hJAQ_eq : JAQ ((enc (q, s), q), s) =
                (m : ℝ≥0∞)⁻¹ * (ν.map fun o => (P.varAAll o, o.1 q)) (enc (q, s), s) := by
              rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
              dsimp only [ν]
              simp only [Fintype.sum_prod_type]
              simp_rw [fullJoint_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun vecS _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun X _ => ?_
              have hQ : (∑ q' : Fin m, (uniformOfFintype (Fin m)) q') = 1 := by
                have := (uniformOfFintype (Fin m)).tsum_coe; rwa [tsum_fintype] at this
              have hterm : ∀ q' : Fin m, ∀ rPhi rA rB,
                  (if ((enc (q, s), q), s) = ((P.varAAll (vecS, X, q', rPhi, rA, rB), q'),
                      vecS q') then
                    (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                      ((uniformOfFintype (Fin m)) q' *
                        (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB)))) else 0) =
                  (if q' = q then (m : ℝ≥0∞)⁻¹ *
                    (if (enc (q, s), s) = (P.varAAll (vecS, X, q', rPhi, rA, rB), vecS q) then
                      (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                        (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))) else 0)
                  else 0) := by
                intro q' rPhi rA rB
                by_cases hqq : q' = q
                · subst hqq
                  simp only [Prod.mk.injEq, and_true, ↓reduceIte, uniformOfFintype_apply,
                    Fintype.card_fin]
                  split_ifs <;> ring
                · simp only [Prod.mk.injEq, hqq, Ne.symm hqq, and_false, false_and, ↓reduceIte]
              trans (∑ q' : Fin m, ∑ rPhi : P.RandPhi, ∑ rA : P.RandA, ∑ rB : P.RandB,
                  if q' = q then (m : ℝ≥0∞)⁻¹ *
                    (if (enc (q, s), s) = (P.varAAll (vecS, X, q', rPhi, rA, rB), vecS q) then
                      (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                        (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))) else 0)
                  else 0)
              · exact Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun rPhi _ =>
                  Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ =>
                    hterm q' rPhi rA rB
              rw [Finset.sum_eq_single q]
              · simp only [↓reduceIte]
                have hrhs : (∑ q' : Fin m, ∑ rPhi : P.RandPhi, ∑ rA : P.RandA, ∑ rB : P.RandB,
                    if (enc (q, s), s) = (P.varAAll (vecS, X, q', rPhi, rA, rB), vecS q) then
                      (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                        ((uniformOfFintype (Fin m)) q' *
                          (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB)))) else 0) =
                    ∑ rPhi : P.RandPhi, ∑ rA : P.RandA, ∑ rB : P.RandB,
                      if (enc (q, s), s) = (P.varAAll (vecS, X, q, rPhi, rA, rB), vecS q) then
                        (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                          (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))) else 0 := by
                  have hfactor : ∀ q' : Fin m, ∀ rPhi rA rB,
                      (if (enc (q, s), s) = (P.varAAll (vecS, X, q', rPhi, rA, rB), vecS q) then
                        (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                          ((uniformOfFintype (Fin m)) q' *
                            (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB)))) else 0) =
                      (uniformOfFintype (Fin m)) q' *
                        (if (enc (q, s), s) = (P.varAAll (vecS, X, q, rPhi, rA, rB), vecS q) then
                          (pi fun _ : Fin m => μS) vecS * ((uniformOfFintype (BitString n)) X *
                            (P.randPhiDist rPhi * (P.randADist rA * P.randBDist rB))) else 0) := by
                    intro q' rPhi rA rB
                    have hvarA : P.varAAll (vecS, X, q', rPhi, rA, rB) =
                        P.varAAll (vecS, X, q, rPhi, rA, rB) := rfl
                    rw [hvarA]
                    split_ifs <;> ring
                  simp_rw [hfactor, ← Finset.mul_sum]
                  rw [← Finset.sum_mul, hQ, one_mul]
                rw [hrhs]
                simp_rw [← Finset.mul_sum]
              · intro q' _ hne
                exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ q) h
            -- Reuse the same `Jq (enc (q, s), s) = m⁻¹ * (2^n)⁻¹` bound:
            have hJq_val : (ν.map fun o => (P.varAAll o, o.1 q)) (enc (q, s), s) =
                (m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
              have hmap : (ν.map fun o => (P.varAAll o, o.1 q)) =
                  (ν.map fun o => (P.varAAll o, o.1)).map fun p => (p.1, p.2 q) := by
                rw [PMF.map_comp]; rfl
              rw [hmap, PMF.map_apply, tsum_fintype]
              simp only [Fintype.sum_prod_type]
              rw [Finset.sum_eq_single (enc (q, s))]
              · have hcnt : (Finset.univ.filter fun vecS : Fin m → BitString n => vecS q = s).card =
                    2 ^ ((m - 1) * n) := by
                  let e : {vecS : Fin m → BitString n // vecS q = s} ≃
                      ({k : Fin m // k ≠ q} → BitString n) :=
                    { toFun := fun v k => v.1 k.1
                      invFun := fun f => ⟨fun k => if hk : k = q then s else f ⟨k, hk⟩, by simp⟩
                      left_inv := fun v => by
                        apply Subtype.ext; funext k; by_cases hk : k = q
                        · subst hk; simp [v.2]
                        · simp [hk]
                      right_inv := fun f => by funext k; simp [k.2] }
                  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi,
                    Finset.prod_const,
                    Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
                    Fintype.card_fin, hcard_bs, ← pow_mul, mul_comm]
                have hfilt : (∑ vecS : Fin m → BitString n,
                    if (enc (q, s), s) = (enc (q, s), vecS q) then
                      (ν.map fun o => (P.varAAll o, o.1)) (enc (q, s), vecS) else 0) =
                    ∑ _vecS ∈ Finset.univ.filter (fun vecS : Fin m → BitString n => vecS q = s),
                      ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun vecS _ => ?_
                  simp_rw [hjoint_vecS]
                  by_cases hv : vecS q = s
                  · simp only [hv, ↓reduceIte]
                    rw [Finset.sum_eq_single q]
                    · simp [hv]
                    · intro j _ hne
                      have : enc (q, s) ≠ enc (j, vecS j) := fun heq =>
                        hne ((Prod.mk.inj (henc_inj heq)).1).symm
                      simp [this]
                    · intro h; exact absurd (Finset.mem_univ q) h
                  · simp [hv, Ne.symm hv]
                trans (∑ _vecS ∈ Finset.univ.filter (fun vecS : Fin m → BitString n => vecS q = s),
                    ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ (m * n))⁻¹))
                · refine (Finset.sum_congr rfl fun _ _ => by congr 1).trans hfilt
                rw [Finset.sum_const, hcnt, nsmul_eq_mul]
                have hpow_split : (2 : ℝ≥0∞) ^ (m * n) =
                    (2 : ℝ≥0∞) ^ ((m - 1) * n) * (2 : ℝ≥0∞) ^ n := by
                  rw [← pow_add, show (m - 1) * n + n = m * n by
                    have : (m - 1) * n + 1 * n = (m - 1 + 1) * n := (Nat.add_mul _ _ _).symm
                    rw [one_mul, Nat.sub_add_cancel hm_pos] at this; exact this]
                have hpow_ne0 : (2 : ℝ≥0∞) ^ ((m - 1) * n) ≠ 0 := by positivity
                have hpow_top : (2 : ℝ≥0∞) ^ ((m - 1) * n) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
                rw [hpow_split, ENNReal.mul_inv (Or.inl hpow_ne0) (Or.inl hpow_top)]
                have hcast : (((2 ^ ((m - 1) * n) : ℕ) : ℝ≥0∞)) = (2 : ℝ≥0∞) ^ ((m - 1) * n) := by
                  norm_cast
                rw [hcast]
                calc (2 : ℝ≥0∞) ^ ((m - 1) * n) *
                      ((m : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ ((m - 1) * n))⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹))
                    = ((2 : ℝ≥0∞) ^ ((m - 1) * n) * ((2 : ℝ≥0∞) ^ ((m - 1) * n))⁻¹) *
                        ((m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹) := by ring
                  _ = (m : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
                      rw [ENNReal.mul_inv_cancel hpow_ne0 hpow_top, one_mul]
              · intro a' _ hne
                exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hJAQ_eq, hJq_val, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
            have : (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹) = ((m : ℝ) ^ 2 * (2 : ℝ) ^ n)⁻¹ := by
              field_simp
            rw [this]
          calc ((m : ℝ) ^ 2)⁻¹ = (2 : ℝ) ^ n * ((m : ℝ) ^ 2 * (2 : ℝ) ^ n)⁻¹ := by field_simp
            _ = ∑ _s : BitString n, ((m : ℝ) ^ 2 * (2 : ℝ) ^ n)⁻¹ := by
                rw [Finset.sum_const, Finset.card_univ, hcard_bs, nsmul_eq_mul, Nat.cast_pow,
                  Nat.cast_ofNat]
            _ ≤ _ := Finset.sum_le_sum fun s _ => hpt s
        calc ((m : ℝ))⁻¹ = (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by field_simp
          _ = ∑ _q : Fin m, ((m : ℝ) ^ 2)⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun q _ => hq_lb q
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hge
      rw [Real.logb_inv, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      linarith
    exact hdrop1.trans hAQ
  refine ⟨?_, ?_, ?_, havg_full, hflat, fun q => ⟨hper_q q, hper_q_pref q⟩, hZ⟩
  · change Real.logb 2 (Fintype.card PUnit) ≤ 0; simp
  · change Real.logb 2 (Fintype.card PUnit) ≤ 0; simp
  · change Real.logb 2 (Fintype.card (Bool × Bool)) ≤ 2
    rw [Fintype.card_prod, Fintype.card_bool]
    rw [show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num

/-! ### Part 2: Inner Product Satisfies `IsProductDiscrepancyHard` -/

private lemma map_snd_bind_pair_local {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.bind fun a => q.map (a, ·)).map Prod.snd = q := by
  rw [PMF.map_bind]
  have h : (fun a : α => (q.map (a, ·)).map Prod.snd) = fun _ => q := by
    funext a; rw [PMF.map_comp]; exact PMF.map_id q
  rw [h, PMF.bind_const]

/-- **Inner Product is Product-Discrepancy Hard** (with min-entropy loss `loss n = n ^ (9 / 20)`):
For `n ≥ 2 ^ 60`, every product distribution `(S, X) | A` with `H̃_∞(X | A) ≥ √n / 3` and
`H̃_∞(S | A) ≥ n - n^(9/20)` has expected signed inner-product bias at most `3 / n`. -/
theorem innerProduct_isProductDiscrepancyHard :
    IsProductDiscrepancyHard (fun _ => innerProductBool)
      (fun n => uniformOfFintype (BitString n))
      (fun n => (n : ℝ) ^ (9 / 20 : ℝ)) 1 3 (2 ^ 60) := by
  intro n hn A _ ν hprod hX hS
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by norm_num) hn
    positivity
  have hminS : minEntropy (uniformOfFintype (BitString n)) = (n : ℝ) := by
    rw [minEntropy_uniformOfFintype, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hminS] at hS
  -- Since `(S, X) | A` is a product distribution, `condMutualInfo ν = 0`:
  have hmi0 : condMutualInfo ν = 0 := by
    have hc := condMutualInfo_eq_sum_mutualInfo ν Prod.fst (fun t => t.2.1) (fun t => t.2.2)
    have hmap : (ν.map fun ω => (ω.1, ω.2.1, ω.2.2)) = ν := PMF.map_id ν
    rw [hmap] at hc
    rw [hc]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a ∈ (ν.map Prod.fst).support
    · have hcond_eq : (conditionalSnd (ν.map fun ω => (ω.1, ω)) a).map
          (fun ω => (ω.2.1, ω.2.2)) = conditionalSnd ν a := by
        have ha' : a ∈ ((ν.map fun ω => (ω.1, ω)).map Prod.fst).support := by
          simpa [PMF.map_comp] using ha
        ext ⟨s, x⟩
        have hite_mul : ∀ (Q : Prop) [Decidable Q] (u v : ℝ≥0∞),
            (if Q then u * v else 0) = (if Q then u else 0) * v := fun Q _ u v => by
          split_ifs <;> simp
        rw [PMF.map_apply, conditionalSnd_apply ν a ha]
        simp_rw [conditionalSnd_apply _ _ ha', map_fst_map_prodMk, div_eq_mul_inv, hite_mul]
        rw [ENNReal.tsum_mul_right]
        congr 1
        rw [tsum_eq_single (a, s, x)]
        · simp only [↓reduceIte, PMF.map_apply]
          rw [tsum_eq_single (a, s, x)]
          · simp
          · intro t ht
            split_ifs with h
            · exact absurd (Prod.mk.inj h).2.symm ht
            · rfl
        · intro t ht
          refine ite_eq_right_iff.mpr fun h => ?_
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun t' => ?_
          split_ifs with h'
          · exact absurd (Prod.ext ((Prod.mk.inj h').2 ▸ (Prod.mk.inj h').1).symm
              (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj h).2.symm)) ht
          · rfl
      rw [hcond_eq, hprod a ha, mutualInfo_eq_klDivBits_prod]
      have hm1 : (((conditionalSnd ν a).map Prod.fst).bind fun s =>
          ((conditionalSnd ν a).map Prod.snd).map (s, ·)).map Prod.fst =
          (conditionalSnd ν a).map Prod.fst := map_fst_bind_pair _ _
      have hm2 : (((conditionalSnd ν a).map Prod.fst).bind fun s =>
          ((conditionalSnd ν a).map Prod.snd).map (s, ·)).map Prod.snd =
          (conditionalSnd ν a).map Prod.snd := map_snd_bind_pair_local _ _
      rw [hm1, hm2, klDivBits_eq_sum_div_log_two]
      set q0 : PMF (BitString n × BitString n) :=
        ((conditionalSnd ν a).map Prod.fst).bind fun s =>
          ((conditionalSnd ν a).map Prod.snd).map (s, ·)
      have hzero : ∑ p : BitString n × BitString n,
          (q0 p).toReal * Real.log ((q0 p).toReal / (q0 p).toReal) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : (q0 p).toReal = 0
        · simp [hp]
        · rw [div_self hp, Real.log_one, mul_zero]
      rw [hzero, zero_div, mul_zero]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]
  set L : ℝ := Real.logb 2 (n : ℝ)
  have h2L : 2 * L + (n : ℝ) ^ (9 / 20 : ℝ) ≤ Real.sqrt (n : ℝ) / 3 := by
    have hn_ge : ((2 : ℝ) ^ (60 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow20 : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_ge (show 0 ≤ (1 / 20 : ℝ) by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have hpow4 : (32768 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_ge (show 0 ≤ (1 / 4 : ℝ) by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have h920 : (n : ℝ) ^ (9 / 20 : ℝ) ≤ Real.sqrt (n : ℝ) / 8 := by
      rw [Real.sqrt_eq_rpow, le_div_iff₀ (by norm_num)]
      calc (n : ℝ) ^ (9 / 20 : ℝ) * 8
          ≤ (n : ℝ) ^ (9 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow20 (by positivity)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hL_le : 2 * L ≤ Real.sqrt (n : ℝ) / 8 := by
      have hlog4 : L ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ (1 / 4 : ℝ) by positivity)
          linarith
        rw [Real.log_rpow hn_pos] at h1
        have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        rw [show L = Real.log (n : ℝ) / Real.log 2 from rfl,
          div_le_iff₀ (Real.log_pos (by norm_num))]
        have hmul := mul_le_mul_of_nonneg_left hln2 (show (0 : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) by
          positivity)
        linarith [h1, hmul]
      have h14 : 16 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (n : ℝ) / 8 := by
        rw [Real.sqrt_eq_rpow, le_div_iff₀ (by norm_num)]
        calc 16 * (n : ℝ) ^ (1 / 4 : ℝ) * 8 = 128 * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      linarith
    have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    linarith
  have hcomb := lemma_combinatorial_impossibility (γ := L) ν (fun _ => false) (by linarith)
    (by rw [hmi0]; positivity)
  have hstrip : ∀ a : A,
      |∑ sx : BitString n × BitString n,
        (conditionalSnd ν a sx).toReal * (innerProductSign sx.1 sx.2 * signVal false)| =
      |∑ sx : BitString n × BitString n,
        (conditionalSnd ν a sx).toReal * innerProductSign sx.1 sx.2| := fun a => by
    simp only [signVal, Bool.false_eq_true, ↓reduceIte, mul_one]
  simp_rw [hstrip] at hcomb
  have h2L_eq : (2 : ℝ) ^ (-L) = (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg hn_pos.le, Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  linarith [hcomb, h2L_eq]

/-! ### Part 3: Sharp Repaired Lifting Theorem (Bypassing Skórski's Theorem B.2) -/

/-- Decoupled conditional-product law of `(Z, (S_Q, X))` from a joint distribution `J`. -/
private noncomputable def decoupleProduct {A α β : Type*}
    (J : PMF (A × α × β)) : PMF (A × α × β) :=
  (J.map Prod.fst).bind fun a =>
    ((conditionalSnd J a).map Prod.fst).bind fun s =>
      ((conditionalSnd J a).map Prod.snd).map fun x => (a, (s, x))

private lemma decoupleProduct_map_fst {A α β : Type*}
    (J : PMF (A × α × β)) : (decoupleProduct J).map Prod.fst = J.map Prod.fst := by
  unfold decoupleProduct
  rw [PMF.map_bind]
  have h : (fun a : A => (((conditionalSnd J a).map Prod.fst).bind fun s =>
      ((conditionalSnd J a).map Prod.snd).map fun x => (a, (s, x))).map Prod.fst) =
      fun a => PMF.pure a := by
    funext a
    rw [PMF.map_bind]
    have h1 : (fun s : α => (((conditionalSnd J a).map Prod.snd).map fun x =>
        (a, (s, x))).map Prod.fst) = fun _ => PMF.pure a := by
      funext s; rw [PMF.map_comp]; exact PMF.map_const _ a
    rw [h1, PMF.bind_const]
  rw [h, PMF.bind_pure]

private lemma decoupleProduct_conditionalSnd {A α β : Type*}
    (J : PMF (A × α × β)) (a : A) (ha : a ∈ (J.map Prod.fst).support) :
    conditionalSnd (decoupleProduct J) a =
      ((conditionalSnd J a).map Prod.fst).bind fun s =>
        ((conditionalSnd J a).map Prod.snd).map (s, ·) := by
  have hrewrite : decoupleProduct J =
      (J.map Prod.fst).bind fun a0 =>
        (((conditionalSnd J a0).map Prod.fst).bind fun s =>
          ((conditionalSnd J a0).map Prod.snd).map (s, ·)).map (a0, ·) := by
    unfold decoupleProduct
    congr 1
    funext a0
    rw [PMF.map_bind]
    congr 1
    funext s
    simp only [PMF.map_comp]
    rfl
  rw [hrewrite]
  exact conditionalSnd_bind_pair _ _ a ha

private lemma pmf_map_fst_snd1_apply {A α β : Type*} [Finite A] [Finite α] [Finite β]
    (Q : PMF (A × α × β)) (a : A) (s : α) :
    (Q.map fun t => (t.1, t.2.1)) (a, s) =
      (Q.map Prod.fst) a * ((conditionalSnd Q a).map Prod.fst) s := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [PMF.map_apply, PMF.map_apply (f := Prod.fst) (p := conditionalSnd Q a),
    tsum_fintype, tsum_fintype, Finset.mul_sum]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [Prod.mk.injEq, true_and]
    refine Finset.sum_congr rfl fun s' _ => ?_
    by_cases hs : s = s'
    · subst hs
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => (marginal_mul_conditionalSnd Q a (s, x)).symm
    · simp [hs]
  · intro a' _ hne
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma pmf_map_fst_snd2_apply {A α β : Type*} [Finite A] [Finite α] [Finite β]
    (Q : PMF (A × α × β)) (a : A) (x : β) :
    (Q.map fun t => (t.1, t.2.2)) (a, x) =
      (Q.map Prod.fst) a * ((conditionalSnd Q a).map Prod.snd) x := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [PMF.map_apply, PMF.map_apply (f := Prod.snd) (p := conditionalSnd Q a),
    tsum_fintype, tsum_fintype, Finset.mul_sum]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [Prod.mk.injEq, true_and]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases hx : x = x'
    · subst hx
      simp only [↓reduceIte]
      exact (marginal_mul_conditionalSnd Q a (s, x)).symm
    · simp [hx]
  · intro a' _ hne
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma decoupleProduct_map_fst_snd1 {A α β : Type*} [Finite A] [Finite α] [Finite β]
    (J : PMF (A × α × β)) :
    (decoupleProduct J).map (fun t => (t.1, t.2.1)) = J.map (fun t => (t.1, t.2.1)) := by
  ext ⟨a, s⟩
  rw [pmf_map_fst_snd1_apply, pmf_map_fst_snd1_apply, decoupleProduct_map_fst]
  by_cases ha : a ∈ (J.map Prod.fst).support
  · rw [decoupleProduct_conditionalSnd J a ha, map_fst_bind_pair]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

private lemma decoupleProduct_map_fst_snd2 {A α β : Type*} [Finite A] [Finite α] [Finite β]
    (J : PMF (A × α × β)) :
    (decoupleProduct J).map (fun t => (t.1, t.2.2)) = J.map (fun t => (t.1, t.2.2)) := by
  ext ⟨a, x⟩
  rw [pmf_map_fst_snd2_apply, pmf_map_fst_snd2_apply, decoupleProduct_map_fst]
  by_cases ha : a ∈ (J.map Prod.fst).support
  · rw [decoupleProduct_conditionalSnd J a ha, map_snd_bind_pair_local]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

/-- **Repaired Non-Asymptotic Lifting Communication Lower Bound**:
For any `(f, μS)` satisfying `IsProductDiscrepancyHard` with min-entropy loss `loss`, any 2.5-round
protocol `P` with message bounds `bU, bPhi, bA`, `B ≥ bPhi/m + bA`, `0 < α < 1/10`, `α < B`,
`2 B / α² + 1 ≤ loss n`, `√n / 3 ≤ n - bPhi - 10 α - 1`, and `bU / ((1 - α)² m) ≤ 2^(-2 γ_corr)`
satisfies `P.advantage (f n) (μS n) ≤ C * n^(-γ) + 2 * 2^(-γ_corr) + 2 * α`. -/
theorem lifting_comm_lb_nonasymptotic {m n : ℕ} [NeZero m]
    {f : ∀ k, BitString k → BitString k → Bool} {μS : ∀ k, PMF (BitString k)}
    {loss : ℕ → ℝ} {γ C : ℝ} {n₀ : ℕ}
    (hHard : IsProductDiscrepancyHard f μS loss γ C n₀) (hn0 : n₀ ≤ n)
    (P : MultiphaseProtocol25 m n)
    {bU bPhi bA B α γ_corr : ℝ}
    (hU : P.HasMsgUBound bU) (hPhi : P.HasMsgPhiBound bPhi) (hA : P.HasMsgABound bA)
    (hB_ge : bPhi / (m : ℝ) + bA ≤ B) (hα0 : 0 < α) (hα1 : α < 1 / 10) (hB : α < B)
    (hloss : 2 * B / α ^ 2 + 1 ≤ loss n)
    (hX_lb : Real.sqrt (n : ℝ) / 3 ≤ (n : ℝ) - bPhi - 10 * α - 1)
    (hcorr : bU / ((1 - α) ^ 2 * (m : ℝ)) ≤ (2 : ℝ) ^ (-2 * γ_corr)) :
    P.advantage (f n) (μS n) ≤ C * (n : ℝ) ^ (-γ) + 2 * (2 : ℝ) ^ (-γ_corr) + 2 * α := by
  classical
  set ν := P.fullJoint (μS n)
  obtain ⟨E1, E2, _, _, hEQ, hprob, _, havgS⟩ :=
    lemma_min_entropy_s_q P (μS n) hPhi hA hB_ge hα0 hα1 hB
  have havgX := lemma_min_entropy_x P (μS n) hPhi hα0 hα1 E1 E2 hEQ hprob
  have hcorr_le := lemma_correlation P (μS n) hU (by linarith) E1 E2 hEQ hprob
  set evQ : Set (P.FullOutcome m n) :=
    {o | E1 (P.varW o) = true ∧ E2 (P.varW o, P.varSQ o) = true}
  set μQ := ν.filter evQ hEQ
  set J : PMF (P.VarZType m n × BitString n × BitString n) :=
    μQ.map fun o => (P.varZ o, (P.varSQ o, P.varX o))
  set Jprod := decoupleProduct J
  -- Apply `hHard` to the decoupled product PMF `Jprod`:
  have hprod_bias : ∑ z : P.VarZType m n, ((Jprod.map Prod.fst) z).toReal *
      |∑ sx : BitString n × BitString n,
        (conditionalSnd Jprod z sx).toReal * signVal (f n sx.1 sx.2)| ≤
      C * (n : ℝ) ^ (-γ) := by
    refine hHard n hn0 (P.VarZType m n) Jprod ?_ ?_ ?_
    · intro z hz
      rw [decoupleProduct_map_fst] at hz
      have h1 := decoupleProduct_conditionalSnd J z hz
      rw [h1, map_fst_bind_pair, map_snd_bind_pair_local]
    · rw [decoupleProduct_map_fst_snd2]
      have hm2 : (J.map fun t => (t.1, t.2.2)) = μQ.map fun o => (P.varZ o, P.varX o) := by
        rw [PMF.map_comp]; rfl
      rw [hm2]
      linarith
    · rw [decoupleProduct_map_fst_snd1]
      have hm1 : (J.map fun t => (t.1, t.2.1)) = μQ.map fun o => (P.varZ o, P.varSQ o) := by
        rw [PMF.map_comp]; rfl
      rw [hm1]
      linarith
  -- Bound the `ℓ₁` decoupling error by `2 * 2^(-γ_corr)` via Pinsker + Cauchy–Schwarz:
  have hl1 : ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal *
      ∑ sx : BitString n × BitString n,
        |(conditionalSnd J z sx).toReal - (conditionalSnd Jprod z sx).toReal| ≤
      2 * (2 : ℝ) ^ (-γ_corr) := by
    have hpt : ∀ z : P.VarZType m n,
        z ∈ (J.map Prod.fst).support →
        ∑ sx : BitString n × BitString n,
          |(conditionalSnd J z sx).toReal - (conditionalSnd Jprod z sx).toReal| ≤
          2 * Real.sqrt (mutualInfo (conditionalSnd J z)) := by
      intro z hz
      rw [decoupleProduct_conditionalSnd J z hz, mutualInfo_eq_klDivBits_prod]
      exact l1_dist_le_two_sqrt_klDivBits (support_subset_bind_map_prodMk _)
    have h1 : ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal *
        ∑ sx : BitString n × BitString n,
          |(conditionalSnd J z sx).toReal - (conditionalSnd Jprod z sx).toReal| ≤
        2 * ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal *
          Real.sqrt (mutualInfo (conditionalSnd J z)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : z ∈ (J.map Prod.fst).support
      · have hmul := mul_le_mul_of_nonneg_left (hpt z hz)
          (ENNReal.toReal_nonneg (a := (J.map Prod.fst) z))
        linarith
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]
    have hjensen : (∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal *
        Real.sqrt (mutualInfo (conditionalSnd J z))) ^ 2 ≤
        ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal * mutualInfo (conditionalSnd J z) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun z : P.VarZType m n => Real.sqrt (((J.map Prod.fst) z).toReal))
        (fun z : P.VarZType m n => Real.sqrt (((J.map Prod.fst) z).toReal) *
          Real.sqrt (mutualInfo (conditionalSnd J z)))
      have hlhs : ∑ z : P.VarZType m n, Real.sqrt (((J.map Prod.fst) z).toReal) *
          (Real.sqrt (((J.map Prod.fst) z).toReal) *
            Real.sqrt (mutualInfo (conditionalSnd J z))) =
          ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal *
            Real.sqrt (mutualInfo (conditionalSnd J z)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      have hrhs1 : ∑ z : P.VarZType m n, Real.sqrt (((J.map Prod.fst) z).toReal) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact sum_toReal _
      have hrhs2 : ∑ z : P.VarZType m n, (Real.sqrt (((J.map Prod.fst) z).toReal) *
          Real.sqrt (mutualInfo (conditionalSnd J z))) ^ 2 =
          ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal * mutualInfo (conditionalSnd J z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (mutualInfo_nonneg _)]
      rw [hlhs, hrhs1, one_mul, hrhs2] at h
      exact h
    have hmi_eq : ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal *
        mutualInfo (conditionalSnd J z) = condMutualInfo J := by
      have hc := condMutualInfo_eq_sum_mutualInfo J Prod.fst (fun t => t.2.1) (fun t => t.2.2)
      have hmap : (J.map fun ω => (ω.1, ω.2.1, ω.2.2)) = J := PMF.map_id J
      rw [hmap] at hc
      rw [hc]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hcond_id : (conditionalSnd (J.map fun ω => (ω.1, ω)) z).map
          (fun ω => (ω.2.1, ω.2.2)) = conditionalSnd J z := by
        by_cases hz : z ∈ (J.map Prod.fst).support
        · have hz' : z ∈ ((J.map fun ω => (ω.1, ω)).map Prod.fst).support := by
            simpa [PMF.map_comp] using hz
          ext ⟨s, x⟩
          have hite_mul : ∀ (Q : Prop) [Decidable Q] (u v : ℝ≥0∞),
              (if Q then u * v else 0) = (if Q then u else 0) * v := fun Q _ u v => by
            split_ifs <;> simp
          rw [PMF.map_apply, conditionalSnd_apply J z hz]
          simp_rw [conditionalSnd_apply _ _ hz', map_fst_map_prodMk, div_eq_mul_inv, hite_mul]
          rw [ENNReal.tsum_mul_right]
          congr 1
          rw [tsum_eq_single (z, s, x)]
          · simp only [↓reduceIte, PMF.map_apply]
            rw [tsum_eq_single (z, s, x)]
            · simp
            · intro t ht; split_ifs with h
              · exact absurd (Prod.mk.inj h).2.symm ht
              · rfl
          · intro t ht; refine ite_eq_right_iff.mpr fun h => ?_
            rw [PMF.map_apply]; refine tsum_eq_zero_iff.mpr fun t' => ?_
            split_ifs with h'
            · exact absurd (Prod.ext ((Prod.mk.inj h').2 ▸ (Prod.mk.inj h').1).symm
                (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj h).2.symm)) ht
            · rfl
        · have hfst : (J.map fun ω => (ω.1, ω)).map Prod.fst = J.map Prod.fst := by
            rw [PMF.map_comp]; rfl
          have h1' : z ∉ ((J.map fun ω => (ω.1, ω)).bind fun pair => PMF.pure pair.1).support := by
            change z ∉ ((J.map fun ω => (ω.1, ω)).map Prod.fst).support; rwa [hfst]
          have h2' : z ∉ (J.bind fun pair => PMF.pure pair.1).support := hz
          simp only [conditionalSnd, h1', h2', ↓reduceDIte, PMF.map_comp]; rfl
      rw [hcond_id]
    have hsqrt_le : ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal *
        Real.sqrt (mutualInfo (conditionalSnd J z)) ≤ (2 : ℝ) ^ (-γ_corr) := by
      have hsq := hjensen.trans (hmi_eq.le.trans (hcorr_le.trans hcorr))
      have hrhs_eq : ((2 : ℝ) ^ (-γ_corr)) ^ 2 = (2 : ℝ) ^ (-2 * γ_corr) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [← hrhs_eq] at hsq
      exact le_of_sq_le_sq hsq (by positivity)
    linarith
  -- Triangle inequality per `z`: `|𝔼_{J|z}[f]| ≤ |𝔼_{Jprod|z}[f]| + ‖J|z - Jprod|z‖₁`:
  have htri : ∑ z : P.VarZType m n, ((J.map Prod.fst) z).toReal *
      |∑ sx : BitString n × BitString n, (conditionalSnd J z sx).toReal * signVal (f n sx.1 sx.2)| ≤
      C * (n : ℝ) ^ (-γ) + 2 * (2 : ℝ) ^ (-γ_corr) := by
    have hpt : ∀ z : P.VarZType m n,
        |∑ sx : BitString n × BitString n,
          (conditionalSnd J z sx).toReal * signVal (f n sx.1 sx.2)| ≤
        |∑ sx : BitString n × BitString n,
          (conditionalSnd Jprod z sx).toReal * signVal (f n sx.1 sx.2)| +
        ∑ sx : BitString n × BitString n,
          |(conditionalSnd J z sx).toReal - (conditionalSnd Jprod z sx).toReal| := by
      intro z
      have hsplit : ∑ sx : BitString n × BitString n,
            (conditionalSnd J z sx).toReal * signVal (f n sx.1 sx.2) =
          (∑ sx : BitString n × BitString n,
            (conditionalSnd Jprod z sx).toReal * signVal (f n sx.1 sx.2)) +
          ∑ sx : BitString n × BitString n,
            ((conditionalSnd J z sx).toReal - (conditionalSnd Jprod z sx).toReal) *
              signVal (f n sx.1 sx.2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun sx _ => by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun sx _ => ?_)
      rw [abs_mul, abs_signVal, mul_one]
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt z) (ENNReal.toReal_nonneg (a := (J.map Prod.fst) z))
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum
    rw [decoupleProduct_map_fst] at hprod_bias
    linarith
  have hadv := claim_advantage P (μS n) (f n)
  have hcond := advantage_le_cond_add_compl ν P.varZ P.varSQ P.varX (f n) evQ hEQ
  have hfst_Z : J.map Prod.fst = μQ.map P.varZ := by rw [PMF.map_comp]; rfl
  rw [hfst_Z] at htri
  have hcompl_le : 1 - (ν.toOuterMeasure evQ).toReal ≤ 2 * α := by
    have : (1 - α) ^ 2 = 1 - 2 * α + α ^ 2 := by ring
    nlinarith
  linarith

/-- Query time must be at least `1` for any sufficiently large product-discrepancy-hard family. -/
private lemma lifting_ttot_pos {m n cells w t_u t_tot : ℕ} [NeZero m]
    {f : ∀ k, BitString k → BitString k → Bool} {μS : ∀ k, PMF (BitString k)}
    {γ C : ℝ} {n₀ : ℕ}
    (hHard : IsProductDiscrepancyHard f μS (fun k => (k : ℝ) ^ (9 / 20 : ℝ)) γ C n₀)
    (ds : MultiphaseDataStructure (m := m) (n := n) (f n) cells w t_u t_tot)
    (hn16 : 16 ≤ n) (hn_n0 : n₀ ≤ n) (hlt1 : C * (n : ℝ) ^ (-γ) < 1) :
    1 ≤ t_tot := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_contra h0
  have ht0 : t_tot = 0 := by omega
  let q0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hconst : ∀ m1 m2 : Mem cells w, (ds.queryTree q0).eval m1 = (ds.queryTree q0).eval m2 := by
    have hdep : (ds.queryTree q0).depth = 0 := Nat.eq_zero_of_le_zero (ht0 ▸ ds.query_depth_le q0)
    cases htr : ds.queryTree q0 with
    | pure _ => intro _ _; rfl
    | liftBind op cont =>
      exfalso
      have hpos : 0 < ProbeTree.depth (PFunctor.FreeM.liftBind op cont) := by
        cases op with
        | read _ => rw [ProbeTree.depth]; exact Nat.succ_pos _
        | write _ _ => rw [ProbeTree.depth]; exact Nat.succ_pos _
      rw [htr] at hdep
      omega
  let b0 : Bool := (ds.queryTree q0).eval (fun _ => ⟨0, by positivity⟩)
  have hf_const : ∀ s x : BitString n, f n s x = b0 := fun s x => by
    have heq := hconst ((ds.toIndexedScheme (fun _ => s)).runSeq (updateOps x)).2
      (fun _ => ⟨0, by positivity⟩)
    rw [ds.correct_toIndexedScheme_updateOps] at heq
    exact heq
  let ν0 : PMF (PUnit × BitString n × BitString n) :=
    (μS n).bind fun s => (uniformOfFintype (BitString n)).map fun x => (PUnit.unit, (s, x))
  have hbias := hHard n hn_n0 PUnit ν0
    (fun a _ => by
      cases a
      have h1 : conditionalSnd ν0 PUnit.unit =
          (μS n).bind fun s => (uniformOfFintype (BitString n)).map (s, ·) := by
        have hfst : ν0.map Prod.fst = PMF.pure PUnit.unit := by
          dsimp [ν0]; rw [PMF.map_bind]
          have : (fun s : BitString n => ((uniformOfFintype (BitString n)).map fun x =>
              (PUnit.unit, (s, x))).map Prod.fst) = fun _ => PMF.pure PUnit.unit := by
            funext s; rw [PMF.map_comp]; exact PMF.map_const _ PUnit.unit
          rw [this, PMF.bind_const]
        ext ⟨s, x⟩
        have hsupp : PUnit.unit ∈ (ν0.map Prod.fst).support := by simp [hfst]
        rw [conditionalSnd_apply _ _ hsupp, hfst, PMF.pure_apply_self, div_one]
        simp only [ν0, PMF.bind_apply, PMF.map_apply, Prod.mk.injEq, true_and]
      rw [h1, map_fst_bind_pair, map_snd_bind_pair_local])
    (by
      have hm2 : (ν0.map fun t => (t.1, t.2.2)) =
          (uniformOfFintype (BitString n)).map (PUnit.unit, ·) := by
        dsimp [ν0]; rw [PMF.map_bind]
        have hfun : (fun s : BitString n => ((uniformOfFintype (BitString n)).map fun x =>
            (PUnit.unit, (s, x))).map fun t => (t.1, t.2.2)) =
            fun _ => (uniformOfFintype (BitString n)).map (PUnit.unit, ·) := by
          funext _; rw [PMF.map_comp]; rfl
        rw [hfun, PMF.bind_const]
      rw [hm2, avgMinEntropy_map_const, minEntropy_uniformOfFintype, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left hn_pos.le]
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
      linarith)
    (by
      have hm1 : (ν0.map fun t => (t.1, t.2.1)) = (μS n).map (PUnit.unit, ·) := by
        dsimp [ν0]; rw [PMF.map_bind]
        have : (fun s : BitString n => ((uniformOfFintype (BitString n)).map fun x =>
            (PUnit.unit, (s, x))).map fun t => (t.1, t.2.1)) =
            fun s => PMF.pure (PUnit.unit, s) := by
          funext s; rw [PMF.map_comp]; exact PMF.map_const _ (PUnit.unit, s)
        rw [this]; rfl
      rw [hm1, avgMinEntropy_map_const]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (9 / 20 : ℝ) := by positivity
      linarith)
  have hbias_one : ∑ a : PUnit, ((ν0.map Prod.fst) a).toReal *
      |∑ sx : BitString n × BitString n,
        (conditionalSnd ν0 a sx).toReal * signVal (f n sx.1 sx.2)| = 1 := by
    simp_rw [hf_const, ← Finset.sum_mul, sum_toReal, one_mul, abs_signVal, mul_one, sum_toReal]
  rw [hbias_one] at hbias
  linarith [hbias, hlt1]

/-- Asymptotic communication lower bound for `liftingTheorem_repaired`. -/
private lemma lifting_comm_lb
    {f : ∀ k, BitString k → BitString k → Bool} {μS : ∀ k, PMF (BitString k)}
    {γ C : ℝ} {n₀ : ℕ} (hγ : 0 < γ) (hC : 0 < C)
    (hHard : IsProductDiscrepancyHard f μS (fun n => (n : ℝ) ^ (9 / 20 : ℝ)) γ C n₀)
    {δ C_w κ : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) :
    let δ' : ℝ := min δ (8 * γ)
    let η : ℝ := min (δ' / 16) (1 / 10)
    ∃ N₁ : ℕ, ∀ {m n : ℕ} [NeZero m] (P : MultiphaseProtocol25 m n),
      N₁ ≤ n → (n : ℝ) ^ (1 + δ') ≤ (m : ℝ) →
      P.HasMsgUBound (10 * C_w * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ (κ + 1)) →
      P.HasMsgPhiBound ((n : ℝ) - Real.sqrt (n : ℝ)) →
      P.HasMsgABound ((C_w + 1) * (Real.logb 2 (n : ℝ)) ^ 3) →
      ¬((9 / 20 : ℝ) * (n : ℝ) ^ (-η) ≤ P.advantage (f n) (μS n)) := by
  intro δ' η
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨N1, hN1⟩ := exists_N0_polylog_le_rpow (8 * (C_w + 2)) (1 / 20) 3 (by norm_num)
  obtain ⟨N2, hN2⟩ := exists_N0_polylog_le_rpow (40 * C_w) (δ' / 2) (κ + 1) (by positivity)
  let N_alg : ℕ := max (Nat.ceil ((11 : ℝ) ^ (5 : ℕ)))
    (max (Nat.ceil ((12 * (C + 2) + 1) ^ (2 / η))) (max n₀ 16))
  refine ⟨max (max N1 N2) N_alg, fun {m n} _ P hn hm' hU hPhi hA hadv_all => ?_⟩
  have hn16 : 16 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_n0 : n₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set L : ℝ := Real.logb 2 (n : ℝ)
  set α : ℝ := (n : ℝ) ^ (-(1 / 5 : ℝ))
  set B : ℝ := (C_w + 2) * L ^ 3
  set γ_corr : ℝ := (δ' / 8) * L
  have hn_11 : (11 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((11 : ℝ) ^ (5 : ℕ)) ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hL4 : (4 : ℝ) ≤ L := by
    have h1 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h2
    norm_num at h2; exact h2
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 / 10 := by
    have h1 : (11 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) hn_11 (show 0 ≤ (1 / 5 : ℝ) by norm_num)
      rw [← Real.rpow_natCast (11 : ℝ), ← Real.rpow_mul (by norm_num)] at hp
      norm_num at hp; exact hp
    rw [show α = ((n : ℝ) ^ (1 / 5 : ℝ))⁻¹ by dsimp [α]; rw [Real.rpow_neg hn_pos.le]]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 11) h1
    linarith
  have hB_ge : ((n : ℝ) - Real.sqrt (n : ℝ)) / (m : ℝ) + (C_w + 1) * L ^ 3 ≤ B := by
    have hm1 : (n : ℝ) ≤ (m : ℝ) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (1 + δ') := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
        _ ≤ (m : ℝ) := hm'
    have h1 : ((n : ℝ) - Real.sqrt (n : ℝ)) / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [Real.sqrt_nonneg (n : ℝ)]
    have hL1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith)
    dsimp [B]; nlinarith
  have hB_gt : α < B := by
    have hL1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith)
    have : (1 : ℝ) ≤ B := by dsimp [B]; nlinarith
    linarith
  have hloss : 2 * B / α ^ 2 + 1 ≤ (n : ℝ) ^ (9 / 20 : ℝ) := by
    have hαsq : (α ^ 2)⁻¹ = (n : ℝ) ^ (2 / 5 : ℝ) := by
      dsimp [α]
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        show -(1 / 5 : ℝ) * (2 : ℕ) = -(2 / 5 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, inv_inv]
    have hN1_b := hN1 n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hN1_b
    change 8 * (C_w + 2) * L ^ 3 ≤ (n : ℝ) ^ (1 / 20 : ℝ) at hN1_b
    have h2B : 2 * B / α ^ 2 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (9 / 20 : ℝ) := by
      rw [div_eq_mul_inv, hαsq]
      calc 2 * B * (n : ℝ) ^ (2 / 5 : ℝ)
          = (1 / 4 : ℝ) * ((8 * (C_w + 2) * L ^ 3) * (n : ℝ) ^ (2 / 5 : ℝ)) := by dsimp [B]; ring
        _ ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN1_b (by positivity))
              (by norm_num)
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (9 / 20 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h920_ge : (2 : ℝ) ≤ (n : ℝ) ^ (9 / 20 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
        have hp := Real.rpow_le_rpow (by positivity) hn_11 (show 0 ≤ (1 / 5 : ℝ) by norm_num)
        rw [← Real.rpow_natCast (11 : ℝ), ← Real.rpow_mul (by norm_num)] at hp
        norm_num at hp; linarith
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
    linarith
  have hX_lb : Real.sqrt (n : ℝ) / 3 ≤ (n : ℝ) - ((n : ℝ) - Real.sqrt (n : ℝ)) - 10 * α - 1 := by
    have hsqrt_ge : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn16
    linarith
  have hcorr : 10 * C_w * (n : ℝ) * L ^ (κ + 1) / ((1 - α) ^ 2 * (m : ℝ)) ≤
      (2 : ℝ) ^ (-2 * γ_corr) := by
    have h1mα : (1 / 2 : ℝ) ≤ (1 - α) ^ 2 := by nlinarith
    have hstep1 : 10 * C_w * (n : ℝ) * L ^ (κ + 1) / ((1 - α) ^ 2 * (m : ℝ)) ≤
        20 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ') := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) ^ (1 + δ') := by positivity
        linarith
      rw [div_le_iff₀ (mul_pos (by nlinarith) hm_pos)]
      have hpow : (n : ℝ) ^ (-δ') * (n : ℝ) ^ (1 + δ') = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, show -δ' + (1 + δ') = 1 by ring, Real.rpow_one]
      have hmul := mul_le_mul h1mα hm' (by positivity) (by nlinarith)
      calc 10 * C_w * (n : ℝ) * L ^ (κ + 1)
          = 20 * C_w * L ^ (κ + 1) * ((n : ℝ) ^ (-δ') * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 + δ'))) := by
            rw [show (n : ℝ) ^ (-δ') * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 + δ')) =
              (1 / 2 : ℝ) * ((n : ℝ) ^ (-δ') * (n : ℝ) ^ (1 + δ')) by ring, hpow]; ring
        _ ≤ 20 * C_w * L ^ (κ + 1) * ((n : ℝ) ^ (-δ') * ((1 - α) ^ 2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (by positivity))
              (by positivity)
        _ = 20 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ') * ((1 - α) ^ 2 * (m : ℝ)) := by ring
    have hstep2 : 20 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ') ≤ (n : ℝ) ^ (-(δ' / 2)) := by
      have hN2_b := hN2 n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      have hmul := mul_le_mul_of_nonneg_right hN2_b (show 0 ≤ (n : ℝ) ^ (-δ') by positivity)
      rw [← Real.rpow_add hn_pos, show δ' / 2 + -δ' = -(δ' / 2) by ring] at hmul
      have hnn : (0 : ℝ) ≤ 20 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ') := by positivity
      change 40 * C_w * L ^ (κ + 1) * (n : ℝ) ^ (-δ') ≤ _ at hmul
      linarith
    have hstep3 : (n : ℝ) ^ (-(δ' / 2)) ≤ (2 : ℝ) ^ (-2 * γ_corr) := by
      rw [show (n : ℝ) = (2 : ℝ) ^ L from
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm, ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      dsimp [γ_corr]; nlinarith
    exact hstep1.trans (hstep2.trans hstep3)
  have hub := lifting_comm_lb_nonasymptotic hHard hn_n0 P hU hPhi hA hB_ge hα0 hα1 hB_gt
    hloss hX_lb hcorr
  have hstrict : C * (n : ℝ) ^ (-γ) + 2 * (2 : ℝ) ^ (-γ_corr) + 2 * α <
      (9 / 20 : ℝ) * (n : ℝ) ^ (-η) := by
    have hn_big : 12 * (C + 2) + 1 ≤ (n : ℝ) ^ (η / 2) := by
      have h1 : Nat.ceil ((12 * (C + 2) + 1) ^ (2 / η)) ≤ n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      have h2 := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have h3 := Real.rpow_le_rpow (by positivity) h2 (show 0 ≤ η / 2 by positivity)
      rw [← Real.rpow_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp,
        Real.rpow_one] at h3
      exact h3
    have hinv : (n : ℝ) ^ (-(η / 2)) ≤ 1 / (12 * (C + 2)) := by
      rw [Real.rpow_neg hn_pos.le, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have hneg_split : (n : ℝ) ^ (-(3 * η / 2)) = (n : ℝ) ^ (-η) * (n : ℝ) ^ (-(η / 2)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hγ_le : (n : ℝ) ^ (-γ) ≤ (n : ℝ) ^ (-(3 * η / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) ?_
      have : η ≤ δ' / 16 := min_le_left _ _
      have : δ' ≤ 8 * γ := min_le_right _ _
      linarith
    have h2γ_le : (2 : ℝ) ^ (-γ_corr) ≤ (n : ℝ) ^ (-(3 * η / 2)) := by
      rw [show (n : ℝ) = (2 : ℝ) ^ L from
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm, ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : η ≤ δ' / 16 := min_le_left _ _
      dsimp [γ_corr]; nlinarith
    have hα_le : α ≤ (n : ℝ) ^ (-(3 * η / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) ?_
      have : η ≤ 1 / 10 := min_le_right _ _
      linarith
    have hsum_le : C * (n : ℝ) ^ (-γ) + 2 * (2 : ℝ) ^ (-γ_corr) + 2 * α ≤
        (C + 4) * (n : ℝ) ^ (-(3 * η / 2)) := by nlinarith
    have hpos_η : (0 : ℝ) < (n : ℝ) ^ (-η) := by positivity
    have hfinal : (C + 4) * ((n : ℝ) ^ (-η) * (n : ℝ) ^ (-(η / 2))) ≤
        (C + 4) * ((n : ℝ) ^ (-η) * (1 / (12 * (C + 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hpos_η.le) (by positivity)
    have hfrac : (C + 4) * (1 / (12 * (C + 2))) < 9 / 20 := by
      have : (C + 4) * (1 / (12 * (C + 2))) = (C + 4) / (12 * (C + 2)) := by ring
      rw [this, div_lt_iff₀ (by positivity)]
      linarith
    have hfinal' : (C + 4) * ((n : ℝ) ^ (-η) * (1 / (12 * (C + 2)))) <
        (9 / 20 : ℝ) * (n : ℝ) ^ (-η) := by
      have : (C + 4) * ((n : ℝ) ^ (-η) * (1 / (12 * (C + 2)))) =
          ((C + 4) * (1 / (12 * (C + 2)))) * (n : ℝ) ^ (-η) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right hfrac hpos_η
    rw [hneg_split] at hsum_le
    linarith
  linarith

/-- **Sharp Repaired Lifting Theorem (`thm:lifting` repaired under `loss n = n^(9/20)`)**:
For any Boolean function family `(f, μS)` satisfying `IsProductDiscrepancyHard` with min-entropy
loss `loss n = n ^ (9 / 20)` and discrepancy exponent `γ > 0`, and any `δ, C_w, κ > 0`, every
dynamic cell-probe data structure solving the Multiphase Problem for `f` with `m ≥ n^(1 + δ)`,
`1 ≤ w ≤ C_w log₂ n`, `cells ≤ 2^w`, and `1 ≤ t_u ≤ (log₂ n)^κ` must satisfy
`t_tot ≥ Ω((log₂ n / log₂ (log₂ n))²)`. -/
theorem liftingTheorem_repaired
    {f : ∀ k, BitString k → BitString k → Bool} {μS : ∀ k, PMF (BitString k)}
    {γ C : ℝ} {n₀ : ℕ} (hγ : 0 < γ) (hC : 0 < C)
    (hHard : IsProductDiscrepancyHard f μS (fun n => (n : ℝ) ^ (9 / 20 : ℝ)) γ C n₀)
    {δ C_w κ : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) (hκ : 0 < κ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {m n cells w t_u t_tot : ℕ} [NeZero m]
      (_ds : MultiphaseDataStructure (m := m) (n := n) (f n) cells w t_u t_tot),
      N₀ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      1 ≤ w → (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) → cells ≤ 2 ^ w →
      1 ≤ t_u → (t_u : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ κ →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤ (t_tot : ℝ) := by
  let δ' : ℝ := min δ (8 * γ)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  let η : ℝ := min (δ' / 16) (1 / 10)
  let c : ℝ := η / (200 * (κ + 2) * (κ + 4))
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hc : 0 < c := by positivity
  obtain ⟨N0, hN0⟩ := corollary_choice_parameters hδ' hCw hκ
  obtain ⟨N1, hN1⟩ := lifting_comm_lb (κ := κ) hγ hC hHard hδ hCw
  let N_alg : ℕ := max (Nat.ceil ((12 * (C + 2) + 1) ^ (2 / η))) (max n₀ 16)
  refine ⟨c, hc, max N0 (max N1 N_alg), fun {m n cells w t_u t_tot} _ ds hn hm hw1 hwU hcells
      htu1 htuU => ?_⟩
  by_contra hlt
  push Not at hlt
  have hn16 : 16 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_n0 : n₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm' : (n : ℝ) ^ (1 + δ') ≤ (m : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      (by linarith [min_le_left δ (8 * γ)])).trans hm
  have hlt1 : C * (n : ℝ) ^ (-γ) < 1 := by
    have hn_alg : (12 * (C + 2) + 1) ^ (2 / η) ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((12 * (C + 2) + 1) ^ (2 / η)) ≤ n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have hpow_ge : 12 * (C + 2) + 1 ≤ (n : ℝ) ^ (η / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_alg (show 0 ≤ η / 2 by positivity)
      rw [← Real.rpow_mul (by positivity),
        show (2 / η) * (η / 2) = 1 by field_simp, Real.rpow_one] at h1
      exact h1
    have hη_le_γ : η / 2 ≤ γ := by
      have : η ≤ δ' / 16 := min_le_left _ _
      have : δ' ≤ 8 * γ := min_le_right _ _
      linarith
    have hle_nγ : (n : ℝ) ^ (η / 2) ≤ (n : ℝ) ^ γ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hη_le_γ
    rw [Real.rpow_neg hn_pos.le, mul_inv_lt_iff₀ (by positivity)]
    linarith
  have httot1 : 1 ≤ t_tot := lifting_ttot_pos hHard ds hn16 hn_n0 hlt1
  obtain ⟨P, hU, hPhi, hA, hAdv⟩ := hN0 ds ((le_max_left _ _).trans hn) hm' hw1 hwU hcells
    htu1 htuU httot1 hlt.le
  have hadv_all : (9 / 20 : ℝ) * (n : ℝ) ^ (-η) ≤ P.advantage (f n) (μS n) := by
    rw [advantage_eq_sum_advantageFixed]
    calc (9 / 20 : ℝ) * (n : ℝ) ^ (-η)
        = ∑ vecS : Fin m → BitString n,
            ((pi fun _ : Fin m => μS n) vecS).toReal * ((9 / 20 : ℝ) * (n : ℝ) ^ (-η)) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun vecS _ =>
          mul_le_mul_of_nonneg_left (hAdv vecS) ENNReal.toReal_nonneg
  exact hN1 P ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) hm' hU hPhi hA hadv_all

/-- **Sharp Repaired Lifting Theorem (max-time form)**:
Unconditional `Ω((log n / log log n)²)` lower bound on `max {t_u, t_tot}` for any family `(f, μS)`
satisfying `IsProductDiscrepancyHard` with min-entropy loss `loss n = n ^ (9 / 20)`. -/
theorem liftingTheorem_max_repaired
    {f : ∀ k, BitString k → BitString k → Bool} {μS : ∀ k, PMF (BitString k)}
    {γ C : ℝ} {n₀ : ℕ} (hγ : 0 < γ) (hC : 0 < C)
    (hHard : IsProductDiscrepancyHard f μS (fun n => (n : ℝ) ^ (9 / 20 : ℝ)) γ C n₀)
    {δ C_w : ℝ} (hδ : 0 < δ) (hCw : 0 < C_w) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {m n cells w t_u t_tot : ℕ} [NeZero m]
      (_ds : MultiphaseDataStructure (m := m) (n := n) (f n) cells w t_u t_tot),
      N₀ ≤ n → (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) →
      1 ≤ w → (w : ℝ) ≤ C_w * Real.logb 2 (n : ℝ) → cells ≤ 2 ^ w → 1 ≤ t_u →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
        (max t_u t_tot : ℝ) := by
  obtain ⟨c, hc, N₀, hmain⟩ := liftingTheorem_repaired hγ hC hHard hδ hCw
    (by norm_num : (0 : ℝ) < 3)
  refine ⟨min c 1, lt_min hc one_pos, max N₀ 16, fun {m n cells w t_u t_tot} _ ds hn hm hw1 hwU
      hcells htu1 => ?_⟩
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hL4 : (4 : ℝ) ≤ L := by
    have h1 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h2
    norm_num at h2; exact h2
  have hlogL2 : (2 : ℝ) ≤ Real.logb 2 L := by
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hL4
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h2
    norm_num at h2; exact h2
  by_cases htu_big : (L : ℝ) ^ (3 : ℝ) ≤ (t_u : ℝ)
  · have hstep : min c 1 * (L / Real.logb 2 L) ^ 2 ≤ L ^ (3 : ℝ) := by
      have h1 : (L / Real.logb 2 L) ^ 2 ≤ L ^ 2 := by
        rw [div_pow]; exact div_le_self (by positivity) (by nlinarith)
      have h2 : L ^ 2 ≤ L ^ (3 : ℝ) := by
        rw [show L ^ 2 = L ^ (2 : ℝ) from (Real.rpow_two L).symm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3 : min c 1 ≤ 1 := min_le_right _ _
      nlinarith
    exact hstep.trans (htu_big.trans (by exact_mod_cast le_max_left t_u t_tot))
  · push Not at htu_big
    have httot := hmain ds ((le_max_left _ _).trans hn) hm hw1 hwU hcells htu1 htu_big.le
    have h1 : min c 1 * (L / Real.logb 2 L) ^ 2 ≤ c * (L / Real.logb 2 L) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact h1.trans (httot.trans (by exact_mod_cast le_max_right t_u t_tot))

end Papers.arxiv_2603_25914
