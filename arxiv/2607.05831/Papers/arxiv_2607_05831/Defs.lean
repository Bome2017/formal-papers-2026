module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramses Fernandez-Valencia, "Withdrawability
   in Fiat-Shamir with aborts constructions", arXiv:2607.05831,
   https://arxiv.org/abs/2607.05831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Defs
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.MLDSA.Basic
public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Withdrawable Fiat–Shamir with Aborts Signatures

Section 2 (Preliminaries: notation, withdrawable signature syntax and security experiments,
designated-verifier signatures, and module-lattice assumptions) and Section 3.1 (Algorithms 9–13,
Assumption 1) of *Withdrawability in Fiat–Shamir with aborts constructions* (`arXiv:2607.05831`),
built on canonical `Cslib` and `CslibFrontier` carriers.

## Main definitions

* `centeredMod`, `posMod`, `ChallengeSet`, `ballCard`: modular reductions and challenge ball `B_τ`.
* `WithdrawableScheme`, `BaseROMSigScheme`, `DVSScheme`, `nonTransGame`: Definitions 1–7, Algs. 1–7.
* `mlweAdvantage`, `hnfMSISAdvantage`, `selfTargetMSISAdvantage`: Definitions 8–10.
* `PublicCoreScheme`, `eufCmaIcGame`, `withdrawGame`: Algs. 9–13, Assumption 1, security games.

## Main results

* `centeredMod_range_even`, `centeredMod_range_odd`, `centeredMod_modEq`, `card_challengeSet_eq`.
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

/-! ### Section 2.1: Modular reductions, norms, and challenge ball `B_τ` -/

/-- Non-negative reduction `r mod⁺ α` into `[0, α)` for positive `α` (Section 2.1, L137). -/
@[expose] def posMod (r : ℤ) (α : ℕ) : ℤ :=
  r % (α : ℤ)

/-- Centered reduction `r mod± α` into `(-α/2, α/2]` (even `α`) or `[-(α-1)/2, (α-1)/2]`
(odd `α`) for positive `α` (Section 2.1, L135). -/
@[expose] def centeredMod (r : ℤ) (α : ℕ) : ℤ :=
  if 2 * (r % (α : ℤ)) ≤ (α : ℤ) then r % (α : ℤ) else r % (α : ℤ) - (α : ℤ)

/-- `posMod r α` is non-negative when `0 < α`. -/
theorem posMod_nonneg (r : ℤ) {α : ℕ} (hα : 0 < α) : 0 ≤ posMod r α :=
  Int.emod_nonneg r (by exact_mod_cast hα.ne')

/-- `posMod r α` is strictly less than `α` when `0 < α`. -/
theorem posMod_lt (r : ℤ) {α : ℕ} (hα : 0 < α) : posMod r α < α :=
  Int.emod_lt_of_pos r (by exact_mod_cast hα)

/-- `posMod r α ≡ r [ZMOD α]`. -/
theorem posMod_modEq (r : ℤ) (α : ℕ) : posMod r α ≡ r [ZMOD (α : ℤ)] :=
  Int.mod_modEq r (α : ℤ)

/-- `centeredMod r α ≡ r [ZMOD α]`. -/
theorem centeredMod_modEq (r : ℤ) (α : ℕ) : centeredMod r α ≡ r [ZMOD (α : ℤ)] := by
  unfold centeredMod
  split_ifs
  · exact Int.mod_modEq r (α : ℤ)
  · have hsub : r % (α : ℤ) - (α : ℤ) ≡ r % (α : ℤ) [ZMOD (α : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    exact hsub.trans (Int.mod_modEq r (α : ℤ))

/-- For even positive `α`, `centeredMod r α` lies in `(-α/2, α/2]` (Section 2.1, L135). -/
theorem centeredMod_range_even (r : ℤ) {α : ℕ} (hα : 0 < α) (heven : Even α) :
    -(α : ℤ) / 2 < centeredMod r α ∧ centeredMod r α ≤ (α : ℤ) / 2 := by
  obtain ⟨k, rfl⟩ := heven
  have hpos : (0 : ℤ) < ((k + k : ℕ) : ℤ) := by exact_mod_cast hα
  have h0 : 0 ≤ r % ((k + k : ℕ) : ℤ) := Int.emod_nonneg r hpos.ne'
  have hlt : r % ((k + k : ℕ) : ℤ) < ((k + k : ℕ) : ℤ) := Int.emod_lt_of_pos r hpos
  unfold centeredMod
  split_ifs with h <;> omega

/-- For odd positive `α`, `centeredMod r α` lies in `[-(α-1)/2, (α-1)/2]` (Section 2.1, L135). -/
theorem centeredMod_range_odd (r : ℤ) {α : ℕ} (hα : 0 < α) (hodd : Odd α) :
    -(((α : ℤ) - 1) / 2) ≤ centeredMod r α ∧ centeredMod r α ≤ ((α : ℤ) - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have hpos : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast hα
  have h0 : 0 ≤ r % ((2 * k + 1 : ℕ) : ℤ) := Int.emod_nonneg r hpos.ne'
  have hlt : r % ((2 * k + 1 : ℕ) : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos r hpos
  unfold centeredMod
  split_ifs with h <;> omega

/-- `centeredMod` agrees with Mathlib's `ZMod.valMinAbs` on `ZMod q` (for `0 < q`). -/
theorem centeredMod_eq_valMinAbs {q : ℕ} [NeZero q] (w : ZMod q) :
    centeredMod (w.val : ℤ) q = w.valMinAbs := by
  have hq : 0 < q := NeZero.pos q
  have hw0 : 0 ≤ (w.val : ℤ) := Int.natCast_nonneg _
  have hwlt : (w.val : ℤ) < q := by exact_mod_cast w.val_lt
  have hmod : (w.val : ℤ) % (q : ℤ) = (w.val : ℤ) := Int.emod_eq_of_lt hw0 hwlt
  have hcast : ((centeredMod (w.val : ℤ) q : ℤ) : ZMod q) = w := by
    have hme := centeredMod_modEq (w.val : ℤ) q
    rw [← ZMod.intCast_eq_intCast_iff] at hme
    simpa using hme
  refine ((ZMod.valMinAbs_spec w (centeredMod (w.val : ℤ) q)).2 ⟨hcast.symm, ?_⟩).symm
  unfold centeredMod
  rw [hmod]
  split_ifs with h <;> simp only [Set.mem_Ioc] <;> omega

/-- Infinity norm `‖w‖_∞ = max_i |w_i mod± q|` of a ring element in `R_q` (Section 2.1, L139). -/
@[expose] def polyInfNorm {n q : ℕ} (w : Fin n → ZMod q) : ℕ :=
  Finset.univ.sup fun i => (w i).valMinAbs.natAbs

/-- Infinity norm `‖w‖_∞ = max_i ‖w_i‖_∞` of a module vector in `R_q^k` (Section 2.1, L139). -/
@[expose] def vecInfNorm {k n q : ℕ} (w : Fin k → Fin n → ZMod q) : ℕ :=
  Finset.univ.sup fun i => polyInfNorm (w i)

/-- Membership `‖w‖_∞ ≤ α` for a polynomial `w ∈ R_q`. -/
theorem polyInfNorm_le_iff {n q : ℕ} (w : Fin n → ZMod q) (α : ℕ) :
    polyInfNorm w ≤ α ↔ ∀ i, |(w i).valMinAbs| ≤ α := by
  simp only [polyInfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    Int.abs_eq_natAbs, Nat.cast_le]

/-- Membership `‖w‖_∞ ≤ α` for a vector `w ∈ R_q^k`. -/
theorem vecInfNorm_le_iff {k n q : ℕ} (w : Fin k → Fin n → ZMod q) (α : ℕ) :
    vecInfNorm w ≤ α ↔ ∀ i j, |(w i j).valMinAbs| ≤ α := by
  simp only [vecInfNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies, polyInfNorm_le_iff]

/-- The bounded coefficient set `S_α^k` in `R_q^k`: all vectors with `‖w‖_∞ ≤ α`. -/
@[expose] def MemShortVec {k n q : ℕ} (α : ℕ) (w : Fin k → Fin n → ZMod q) : Prop :=
  ∀ i j, |(w i j).valMinAbs| ≤ α

/-- `MemShortVec α w` is decidable. -/
instance instDecidableMemShortVec {k n q : ℕ} (α : ℕ) (w : Fin k → Fin n → ZMod q) :
    Decidable (MemShortVec α w) :=
  inferInstanceAs (Decidable (∀ _ _, _))

/-- Cardinality formula `|B_τ| = 2^τ * C(n, τ)` for the challenge set of weight `τ`
(Section 2.1 L141, Section 2.3 L348). -/
@[expose] def ballCard (n τ : ℕ) : ℕ :=
  2 ^ τ * Nat.choose n τ

/-- The challenge set `C = B_τ` for ML-DSA parameters `P`: polynomials in `R_q` with
`τ` coefficients in `{-1, 1}` and all others `0` (`Cslib.Crypto.MLDSA.InBall`). -/
@[ext] structure ChallengeSet (P : MLDSA.Params) : Type where
  /-- Underlying polynomial in `R_q = Fin P.n → ZMod P.q`. -/
  val : Fin P.n → ZMod P.q
  /-- Membership witness `val ∈ B_τ`. -/
  inBall : MLDSA.InBall P.τ val

/-- Decidable equality on `ChallengeSet P`, comparing underlying polynomials. -/
instance instDecidableEqChallengeSet (P : MLDSA.Params) : DecidableEq (ChallengeSet P) :=
  fun a b => decidable_of_iff (a.val = b.val) (ChallengeSet.ext_iff.symm)

/-- Equivalence between `ChallengeSet P` and the subtype `{ c // MLDSA.InBall P.τ c }`. -/
def challengeSetEquivSubtype (P : MLDSA.Params) :
    ChallengeSet P ≃ { c : Fin P.n → ZMod P.q // MLDSA.InBall P.τ c } where
  toFun c := ⟨c.val, c.inBall⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ChallengeSet P` is finite whenever `NeZero P.q`. -/
instance instFintypeChallengeSet (P : MLDSA.Params) [NeZero P.q] : Fintype (ChallengeSet P) :=
  Fintype.ofEquiv { c : Fin P.n → ZMod P.q // MLDSA.InBall P.τ c }
    (challengeSetEquivSubtype P).symm

/-- `ChallengeSet P` is nonempty whenever `P.τ ≤ P.n` and `1 < P.q`. -/
theorem challengeSet_nonempty (P : MLDSA.Params) (hτ : P.τ ≤ P.n) (hq : 1 < P.q) :
    Nonempty (ChallengeSet P) := by
  have : NeZero P.q := ⟨by omega⟩
  have : Fact (1 < P.q) := ⟨hq⟩
  have h1ne : (1 : ZMod P.q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hv
    exact one_ne_zero hv
  have h1abs : |(1 : ZMod P.q).valMinAbs| ≤ 1 := by
    have := ZMod.abs_valMinAbs_intCast_le (q := P.q) (1 : ℤ)
    simpa using this
  let c : Fin P.n → ZMod P.q := fun i => if i.val < P.τ then 1 else 0
  refine ⟨⟨c, ?_, ?_⟩⟩
  · intro i
    dsimp only [c]
    split_ifs
    · exact h1abs
    · simp
  · have hfilt : (Finset.univ.filter fun i : Fin P.n => c i ≠ 0) =
        Finset.univ.filter fun i : Fin P.n => i.val < P.τ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => h1ne⟩
      · exact ⟨fun h => absurd rfl h, fun h => absurd h hi⟩
    rw [hfilt]
    have hbij : (Finset.univ.filter fun i : Fin P.n => i.val < P.τ).card = P.τ := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin P.τ)))
        (fun (i : Fin P.n) (hi : i ∈ Finset.univ.filter fun i : Fin P.n => i.val < P.τ) =>
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin P.τ)) ?_ ?_ ?_).trans (by simp)
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        exact Fin.ext (congrArg (Fin.val : Fin P.τ → ℕ) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hτ⟩, by simp, rfl⟩
    exact hbij

private theorem valMinAbs_le_one_cases {q : ℕ} (hq : 2 < q) {x : ZMod q}
    (hx : |x.valMinAbs| ≤ 1) (hne : x ≠ 0) : x = 1 ∨ x = -1 := by
  have : NeZero q := ⟨by omega⟩
  have hbounds : -1 ≤ x.valMinAbs ∧ x.valMinAbs ≤ 1 := abs_le.mp hx
  have hval : x.valMinAbs = 1 ∨ x.valMinAbs = -1 := by
    have h0 : x.valMinAbs ≠ 0 := by
      intro hz
      apply hne
      rw [← ZMod.coe_valMinAbs x, hz, Int.cast_zero]
    omega
  rcases hval with h1 | hm1
  · left
    rw [← ZMod.coe_valMinAbs x, h1, Int.cast_one]
  · right
    rw [← ZMod.coe_valMinAbs x, hm1, Int.cast_neg, Int.cast_one]

private theorem one_ne_neg_one_zmod {q : ℕ} (hq : 2 < q) : (1 : ZMod q) ≠ (-1 : ZMod q) := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have h2 : (2 : ZMod q) = 0 := by
    calc (2 : ZMod q) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := by ring
  have hval : ((2 : ℕ) : ZMod q).val = 0 := by simpa using congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt hq] at hval
  omega

/-- Exact cardinality of the challenge ball `B_τ`: `|B_τ| = 2^τ * C(n, τ)` for `q > 2`
(Section 2.1 L141, Section 2.3 L348). -/
theorem card_challengeSet_eq (P : MLDSA.Params) [NeZero P.q] (hq : 2 < P.q) :
    Fintype.card (ChallengeSet P) = ballCard P.n P.τ := by
  classical
  have : Fact (1 < P.q) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod P.q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hv
    exact one_ne_zero hv
  have hm1ne0 : (-1 : ZMod P.q) ≠ 0 := by
    intro h
    exact h1ne0 (neg_eq_zero.mp h)
  have h1nem1 : (1 : ZMod P.q) ≠ -1 := one_ne_neg_one_zmod hq
  have h1abs : |(1 : ZMod P.q).valMinAbs| ≤ 1 := by
    simpa using ZMod.abs_valMinAbs_intCast_le (q := P.q) (1 : ℤ)
  have hm1abs : |(-1 : ZMod P.q).valMinAbs| ≤ 1 := by
    simpa using ZMod.abs_valMinAbs_intCast_le (q := P.q) (-1 : ℤ)
  let mkPoly : (s : Finset (Fin P.n)) → (s → Bool) → Fin P.n → ZMod P.q :=
    fun s b i => if hi : i ∈ s then (if b ⟨i, hi⟩ then 1 else -1) else 0
  have hmkPoly_supp : ∀ (s : Finset (Fin P.n)) (b : s → Bool),
      (Finset.univ.filter fun i : Fin P.n => mkPoly s b i ≠ 0) = s := by
    intro s b
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkPoly]
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceDIte, iff_true]
      split_ifs <;> assumption
    · simp [hi]
  let supp : ChallengeSet P → Finset (Fin P.n) := fun c =>
    Finset.univ.filter fun i => c.val i ≠ 0
  have hcard_fiber : ∀ s ∈ Finset.powersetCard P.τ (Finset.univ : Finset (Fin P.n)),
      (Finset.univ.filter fun c : ChallengeSet P => supp c = s).card = 2 ^ P.τ := by
    intro s hs
    have hscard : s.card = P.τ := (Finset.mem_powersetCard.mp hs).2
    refine (Finset.card_bij (t := (Finset.univ : Finset (s → Bool)))
      (fun c _ => fun i : s => decide (c.val i.1 = 1)) ?_ ?_ ?_).trans ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ hfun
      have hs₁ : supp c₁ = s := (Finset.mem_filter.mp hc₁).2
      have hs₂ : supp c₂ = s := (Finset.mem_filter.mp hc₂).2
      ext i
      by_cases hi : i ∈ s
      · have h1 : c₁.val i ≠ 0 := by
          have : i ∈ supp c₁ := hs₁.symm ▸ hi
          exact (Finset.mem_filter.mp this).2
        have h2 : c₂.val i ≠ 0 := by
          have : i ∈ supp c₂ := hs₂.symm ▸ hi
          exact (Finset.mem_filter.mp this).2
        have hdec : decide (c₁.val i = 1) = decide (c₂.val i = 1) := congrFun hfun ⟨i, hi⟩
        rcases valMinAbs_le_one_cases hq (c₁.inBall.1 i) h1 with hc1 | hc1 <;>
        rcases valMinAbs_le_one_cases hq (c₂.inBall.1 i) h2 with hc2 | hc2 <;>
          simp_all [h1nem1.symm]
      · have h1 : c₁.val i = 0 := by
          by_contra hne
          exact hi (hs₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have h2 : c₂.val i = 0 := by
          by_contra hne
          exact hi (hs₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [h1, h2]
    · intro b _
      refine ⟨{ val := mkPoly s b
                inBall := ⟨fun i => by
                  dsimp only [mkPoly]
                  by_cases hi : i ∈ s
                  · simp only [hi, ↓reduceDIte]
                    split_ifs
                    · exact h1abs
                    · exact hm1abs
                  · simp [hi],
                  by rw [hmkPoly_supp s b, hscard]⟩ }, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkPoly_supp s b⟩
      · funext ⟨i, hi⟩
        dsimp only [mkPoly]
        simp only [hi, ↓reduceDIte]
        cases hb : b ⟨i, hi⟩ <;> simp [h1nem1.symm]
    · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hscard]
  have hpart : (Finset.univ.filter fun c : ChallengeSet P =>
      supp c ∈ Finset.powersetCard P.τ (Finset.univ : Finset (Fin P.n))) = Finset.univ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, c.inBall.2⟩
  rw [Fintype.card, ← hpart, ← Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (ChallengeSet P)))
    (t := Finset.powersetCard P.τ (Finset.univ : Finset (Fin P.n))) (g := supp)]
  calc ∑ s ∈ Finset.powersetCard P.τ (Finset.univ : Finset (Fin P.n)),
        (Finset.univ.filter fun c : ChallengeSet P => supp c = s).card
      = ∑ _s ∈ Finset.powersetCard P.τ (Finset.univ : Finset (Fin P.n)), 2 ^ P.τ :=
        Finset.sum_congr rfl hcard_fiber
    _ = (Finset.powersetCard P.τ (Finset.univ : Finset (Fin P.n))).card * 2 ^ P.τ := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ballCard P.n P.τ := by
        rw [mul_comm, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ballCard]

/-! ### Section 2.2: Withdrawable signature syntax and correctness (Definitions 1–2) -/

/-- A withdrawable signature scheme `WS = (Setup, KeyGen, WSign, WSVerify, Confirm, CVerify)`
with random oracle queries `QHM → ZMod M` and `QDS → RDS` (Definition 1, `def:ws`). -/
structure WithdrawableScheme (PP PK SK Msg WSig CSig QHM Digest QDS RDS : Type) : Type where
  /-- Public parameter generation `pp ← Setup(1^κ)`. -/
  setup : PMF PP
  /-- Per-party key generation `(pk, sk) ← KeyGen(pp)`. -/
  keyGen : PP → PMF (PK × SK)
  /-- Withdrawable signing `σ ← WSign(μ, sk_s, π)` with oracle access to `H_M`. -/
  wSign : Msg → SK → PK × PK → OracleComp (fun _ : QHM => Digest) WSig
  /-- Designated withdrawable verification `WSVerify(μ, sk_v, pk_s, σ)`. -/
  wVerify : Msg → SK → PK → WSig → OracleComp (fun _ : QHM => Digest) Bool
  /-- Confirmation `σ̃ ← Confirm(μ, sk_s, π, σ)` using the base signature random oracle `H_DS`. -/
  confirm : Msg → SK → PK × PK → WSig → ProbOracleComp (fun _ : QDS => RDS) CSig
  /-- Public confirmation verification `CVerify(μ, π, σ, σ̃)` querying both `H_M` and `H_DS`. -/
  cVerify : Msg → PK × PK → WSig → CSig →
    OracleComp ((fun _ : QHM => Digest) ⊕ₒ (fun _ : QDS => RDS)) Bool

/-- Correctness failure probability of a withdrawable signature scheme on message `μ`
(Definition 2, `def:correct`): the probability that `WSVerify ≠ 1` or `CVerify ≠ 1` on an
honestly generated pair `(σ, σ̃)`. -/
noncomputable def WithdrawableScheme.correctnessGame
    {PP PK SK Msg WSig CSig QHM Digest QDS RDS : Type}
    [BEq QHM] [BEq QDS]
    (WS : WithdrawableScheme PP PK SK Msg WSig CSig QHM Digest QDS RDS)
    (distHM : PMF Digest) (distHDS : PMF RDS) (μ : Msg) : Game :=
  WS.setup.bind fun pp =>
  (WS.keyGen pp).bind fun (pk_s, sk_s) =>
  (WS.keyGen pp).bind fun (pk_v, sk_v) =>
  let π := (pk_s, pk_v)
  ((OracleComp.interpret (memoize fun _ : QHM => distHM) (WS.wSign μ sk_s π)).run []).bind
    fun (σ, cacheHM) =>
  ((OracleComp.interpret (memoize fun _ : QHM => distHM)
    (WS.wVerify μ sk_v pk_s σ)).run cacheHM).bind fun (bW, cacheHM') =>
  (ProbOracleComp.runWith (memoize fun _ : QDS => distHDS)
    (WS.confirm μ sk_s π σ) []).bind fun (σtilde, cacheDS) =>
  let bothHandler : (q : QHM ⊕ QDS) →
      StateT (List (QHM × Digest) × List (QDS × RDS)) PMF
        (((fun _ : QHM => Digest) ⊕ₒ (fun _ : QDS => RDS)) q)
    | .inl q => fun (cM, cD) =>
        (memoize (fun _ => distHM) q cM).map fun (r, cM') => (r, (cM', cD))
    | .inr q => fun (cM, cD) =>
        (memoize (fun _ => distHDS) q cD).map fun (r, cD') => (r, (cM, cD'))
  ((OracleComp.interpret bothHandler (WS.cVerify μ π σ σtilde)).run (cacheHM', cacheDS)).map
    fun (bC, _) => bW && bC

/-- A withdrawable signature scheme is `δ`-correct if for every message `μ`, honest execution
passes both `WSVerify` and `CVerify` with probability at least `1 - δ` (Definition 2). -/
def WithdrawableScheme.CorrectWithin
    {PP PK SK Msg WSig CSig QHM Digest QDS RDS : Type}
    [BEq QHM] [BEq QDS]
    (WS : WithdrawableScheme PP PK SK Msg WSig CSig QHM Digest QDS RDS)
    (distHM : PMF Digest) (distHDS : PMF RDS) (δ : ℝ≥0) : Prop :=
  ∀ μ, Game.failProbability (WS.correctnessGame distHM distHDS μ) ≤ δ

/-! ### Section 2.3: Base ROM signature scheme, DVS, MLWE, MSIS, SelfTargetMSIS -/

/-- A digital signature scheme `DS = (KeyGen, Sign, Verify)` in the random-oracle model with
oracle `H : QDS → RDS` (Definition 5, `def:ds-euf`), parameterized by public parameters `PP`. -/
structure BaseROMSigScheme (PP SigPK SigSK Msg Sig QDS RDS : Type) : Type where
  /-- Key generation `(pk, sk) ← KeyGen(pp)`. -/
  keyGen : PP → ProbComp (SigPK × SigSK)
  /-- Randomized signing `σ ← Sign(μ, sk)` with access to `H`. -/
  sign : SigSK → Msg → ProbOracleComp (fun _ : QDS => RDS) Sig
  /-- Verification `Verify(μ, pk, σ)` with access to `H`. -/
  verify : SigPK → Msg → Sig → OracleComp (fun _ : QDS => RDS) Bool

/-- Oracle specification for an EUF-CMA adversary against `BaseROMSigScheme`:
`.inl μ` queries `O^Sign_{sk}(μ)`, `.inr q` queries `H(q)`. -/
abbrev BaseEufSpec (Msg Sig QDS RDS : Type) : OracleSpec (Msg ⊕ QDS) :=
  (fun _ : Msg => Sig) ⊕ₒ (fun _ : QDS => RDS)

/-- An EUF-CMA adversary against `BaseROMSigScheme` (Definition 5, `def:ds-euf`). -/
structure BaseEufAdversary (PP SigPK Msg Sig QDS RDS : Type) : Type where
  /-- Given `(pp, pk)`, interacts with `(O^Sign, H)` and outputs `(μ*, σ*)`. -/
  run : PP → SigPK → ProbOracleComp (BaseEufSpec Msg Sig QDS RDS) (Msg × Sig)

/-- Query budget for a `BaseEufAdversary`: at most `qS` signing queries and `qH` hash queries. -/
structure BaseEufAdversary.QueryBounded {PP SigPK Msg Sig QDS RDS : Type}
    (B : BaseEufAdversary PP SigPK Msg Sig QDS RDS) (qS qH : ℕ) : Prop where
  /-- Signing-oracle query budget. -/
  signBound : ∀ pp pk,
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) (B.run pp pk) qS
  /-- Random-oracle query budget. -/
  hashBound : ∀ pp pk,
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (B.run pp pk) qH

/-- Stateful oracle handler for the base signature EUF-CMA experiment:
tracks `(cacheH, queriedMsgs)` and answers `.inl μ` by signing `μ` and logging it, `.inr q`
by lazy random-oracle sampling. -/
noncomputable def baseEufHandler {PP SigPK SigSK Msg Sig QDS RDS : Type} [BEq QDS]
    (DS : BaseROMSigScheme PP SigPK SigSK Msg Sig QDS RDS)
    (distH : PMF RDS) (sk : SigSK) :
    (q : Msg ⊕ QDS) → StateT (List (QDS × RDS) × List Msg) PMF (BaseEufSpec Msg Sig QDS RDS q)
  | .inl μ => fun (cacheH, logged) =>
      (ProbOracleComp.runWith (memoize fun _ : QDS => distH) (DS.sign sk μ) cacheH).map
        fun (σ, cacheH') => (σ, (cacheH', μ :: logged))
  | .inr q => fun (cacheH, logged) =>
      (memoize (fun _ => distH) q cacheH).map fun (r, cacheH') => (r, (cacheH', logged))

/-- Evaluating `baseEufHandler` on a signing query `.inl μ`. -/
@[simp] theorem baseEufHandler_inl {PP SigPK SigSK Msg Sig QDS RDS : Type} [BEq QDS]
    (DS : BaseROMSigScheme PP SigPK SigSK Msg Sig QDS RDS)
    (distH : PMF RDS) (sk : SigSK) (μ : Msg) (cacheH : List (QDS × RDS)) (logged : List Msg) :
    baseEufHandler DS distH sk (.inl μ) (cacheH, logged) =
      (ProbOracleComp.runWith (memoize fun _ : QDS => distH) (DS.sign sk μ) cacheH).map
        fun (σ, cacheH') => (σ, (cacheH', μ :: logged)) := by
  rfl

/-- Evaluating `baseEufHandler` on a random-oracle query `.inr q`. -/
@[simp] theorem baseEufHandler_inr {PP SigPK SigSK Msg Sig QDS RDS : Type} [BEq QDS]
    (DS : BaseROMSigScheme PP SigPK SigSK Msg Sig QDS RDS)
    (distH : PMF RDS) (sk : SigSK) (q : QDS) (cacheH : List (QDS × RDS)) (logged : List Msg) :
    baseEufHandler DS distH sk (.inr q) (cacheH, logged) =
      (memoize (fun _ => distH) q cacheH).map fun (r, cacheH') => (r, (cacheH', logged)) := by
  rfl

/-- The EUF-CMA security experiment `Exp^{EUF-CMA}_{DS, B}` (Definition 5, `def:ds-euf`). -/
noncomputable def baseEufCmaGame {PP SigPK SigSK Msg Sig QDS RDS : Type}
    [BEq QDS] [DecidableEq Msg]
    (setup : PMF PP)
    (DS : BaseROMSigScheme PP SigPK SigSK Msg Sig QDS RDS)
    (distH : PMF RDS)
    (B : BaseEufAdversary PP SigPK Msg Sig QDS RDS) : Game :=
  setup.bind fun pp =>
  (ProbComp.eval (DS.keyGen pp)).bind fun (pk, sk) =>
  (ProbOracleComp.runWith (baseEufHandler DS distH sk) (B.run pp pk) ([], [])).bind
    fun ((μstar, σstar), (cacheH, logged)) =>
    ((OracleComp.interpret (memoize fun _ : QDS => distH)
      (DS.verify pk μstar σstar)).run cacheH).map
      fun (ok, _) => ok && decide (μstar ∉ logged)

/-- Expanding `baseEufCmaGame` into its monadic bind sequence. -/
theorem baseEufCmaGame_eq {PP SigPK SigSK Msg Sig QDS RDS : Type}
    [BEq QDS] [DecidableEq Msg]
    (setup : PMF PP)
    (DS : BaseROMSigScheme PP SigPK SigSK Msg Sig QDS RDS)
    (distH : PMF RDS)
    (B : BaseEufAdversary PP SigPK Msg Sig QDS RDS) :
    baseEufCmaGame setup DS distH B =
      setup.bind fun pp =>
      (ProbComp.eval (DS.keyGen pp)).bind fun (pk, sk) =>
      (ProbOracleComp.runWith (baseEufHandler DS distH sk) (B.run pp pk) ([], [])).bind
        fun ((μstar, σstar), (cacheH, logged)) =>
        ((OracleComp.interpret (memoize fun _ : QDS => distH)
          (DS.verify pk μstar σstar)).run cacheH).map
          fun (ok, _) => ok && decide (μstar ∉ logged) := by
  rfl

/-- The EUF-CMA advantage `Adv^{EUF-CMA}_{DS}(B) = Pr[Exp^{EUF-CMA}_{DS, B} = 1]`
(Definition 5, `def:ds-euf`). -/
noncomputable def baseEufCmaAdv {PP SigPK SigSK Msg Sig QDS RDS : Type}
    [BEq QDS] [DecidableEq Msg]
    (setup : PMF PP)
    (DS : BaseROMSigScheme PP SigPK SigSK Msg Sig QDS RDS)
    (distH : PMF RDS)
    (B : BaseEufAdversary PP SigPK Msg Sig QDS RDS) : ℝ≥0 :=
  Game.succProbability (baseEufCmaGame setup DS distH B)

/-- `baseEufCmaAdv` is the success probability of `baseEufCmaGame`. -/
theorem baseEufCmaAdv_eq {PP SigPK SigSK Msg Sig QDS RDS : Type}
    [BEq QDS] [DecidableEq Msg]
    (setup : PMF PP)
    (DS : BaseROMSigScheme PP SigPK SigSK Msg Sig QDS RDS)
    (distH : PMF RDS)
    (B : BaseEufAdversary PP SigPK Msg Sig QDS RDS) :
    baseEufCmaAdv setup DS distH B = Game.succProbability (baseEufCmaGame setup DS distH B) := by
  rfl

/-- A designated-verifier signature scheme `DVS = (KeyGen, Sign, Simul, Verify)`
(Definition 6, `def:dvs`). -/
structure DVSScheme (PP PK SK Msg Sig : Type) : Type where
  /-- Public parameter generation. -/
  setup : PMF PP
  /-- Key generation `(pk, sk) ← KeyGen(pp)`. -/
  keyGen : PP → PMF (PK × SK)
  /-- Signer signing `σ ← Sign(μ, pk_d, sk_s)`. -/
  sign : Msg → PK → SK → PMF Sig
  /-- Designated-verifier simulation `σ ← Simul(μ, pk_s, sk_d)`. -/
  simul : Msg → PK → SK → PMF Sig
  /-- Verification `Verify(μ, pk_s, sk_d, σ)`. -/
  verify : Msg → PK → SK → Sig → Bool

/-- Two-stage adversary for the DVS non-transferability experiment (Definition 7, Algorithm 7). -/
structure NonTransAdversary (PK Msg Sig St : Type) : Type where
  /-- Stage 1: given `(pk_s, pk_d)` and access to `(O^Sign, O^Simul)`, outputs `(μ*, st)`. -/
  stage1 : PK → PK → ProbOracleComp ((fun _ : Msg => Sig) ⊕ₒ (fun _ : Msg => Sig)) (Msg × St)
  /-- Stage 2: given `(st, σ*_b)` and oracle access, outputs guess bit `b'`. -/
  stage2 : St → Sig → ProbOracleComp ((fun _ : Msg => Sig) ⊕ₒ (fun _ : Msg => Sig)) Bool

/-- The non-transferability experiment `Exp^{Sign}_{NonTrans, DV, A}`
(Definition 7, `def:nontrans`, Algorithm 7 `alg:nontrans`). -/
noncomputable def nonTransGame {PP PK SK Msg Sig St : Type}
    (DVS : DVSScheme PP PK SK Msg Sig)
    (A : NonTransAdversary PK Msg Sig St) : Game :=
  DVS.setup.bind fun pp =>
  (DVS.keyGen pp).bind fun (pk_s, sk_s) =>
  (DVS.keyGen pp).bind fun (pk_d, sk_d) =>
  let oracle : (q : Msg ⊕ Msg) → StateT Unit PMF (((fun _ : Msg => Sig) ⊕ₒ (fun _ : Msg => Sig)) q)
    | .inl μ => fun () => (DVS.sign μ pk_d sk_s).map (·, ())
    | .inr μ => fun () => (DVS.simul μ pk_s sk_d).map (·, ())
  (ProbOracleComp.runWith oracle (A.stage1 pk_s pk_d) ()).bind fun ((μstar, st), _) =>
  (PMF.uniformOfFintype Bool).bind fun b =>
  (if b then DVS.simul μstar pk_s sk_d else DVS.sign μstar pk_d sk_s).bind fun σstar =>
  (ProbOracleComp.runWith oracle (A.stage2 st σstar) ()).map fun (b', _) =>
    decide (b' = b)

/-- Non-transferability advantage `Pr[Exp_{NonTrans} = 1]` (Definition 7, `def:nontrans`). -/
noncomputable def nonTransAdv {PP PK SK Msg Sig St : Type}
    (DVS : DVSScheme PP PK SK Msg Sig)
    (A : NonTransAdversary PK Msg Sig St) : ℝ≥0 :=
  Game.succProbability (nonTransGame DVS A)

/-- Decisional Module Learning With Errors advantage `Adv^{MLWE}_{m, k, D}`
(Definition 8, `def:mlwe`), directly referencing `Cslib.Crypto.ModuleLWE.advantage`. -/
noncomputable abbrev mlweAdvantage {m k n q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin k → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (A : Matrix (Fin m) (Fin k) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ℝ≥0 :=
  ModuleLWE.advantage secretLaw errorLaw A

/-- Hermite Normal Form Module-SIS equation `[I | A] · y = 0` over `R_q`
for `y = (y₁, y₂) ∈ R_q^m × R_q^k` (Definition 9, `def:msis`). -/
@[expose] def HnfMSISSolution {m k n q : ℕ}
    (A : Matrix (Fin m) (Fin k) (Fin n → ZMod q)) (γ : ℕ)
    (y₁ : Fin m → Fin n → ZMod q) (y₂ : Fin k → Fin n → ZMod q) : Prop :=
  (y₁ ≠ 0 ∨ y₂ ≠ 0) ∧
    vecInfNorm y₁ ≤ γ ∧ vecInfNorm y₂ ≤ γ ∧
    y₁ + moduleSISMap A y₂ = 0

/-- Decidability of `HnfMSISSolution`. -/
instance instDecidableHnfMSISSolution {m k n q : ℕ}
    (A : Matrix (Fin m) (Fin k) (Fin n → ZMod q)) (γ : ℕ)
    (y₁ : Fin m → Fin n → ZMod q) (y₂ : Fin k → Fin n → ZMod q) :
    Decidable (HnfMSISSolution A γ y₁ y₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Hermite Normal Form MSIS experiment `Exp^{MSIS}_{m, k, γ}(A)` (Definition 9, `def:msis`). -/
noncomputable def hnfMSISGame {m k n q : ℕ} [NeZero q] (γ : ℕ)
    (adv : Matrix (Fin m) (Fin k) (Fin n → ZMod q) →
      PMF ((Fin m → Fin n → ZMod q) × (Fin k → Fin n → ZMod q))) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (Fin n → ZMod q))).bind fun A =>
    (adv A).map fun (y₁, y₂) => decide (HnfMSISSolution A γ y₁ y₂)

/-- Hermite Normal Form MSIS advantage `Adv^{MSIS}_{m, k, γ}(A)` (Definition 9, `def:msis`). -/
noncomputable def hnfMSISAdvantage {m k n q : ℕ} [NeZero q] (γ : ℕ)
    (adv : Matrix (Fin m) (Fin k) (Fin n → ZMod q) →
      PMF ((Fin m → Fin n → ZMod q) × (Fin k → Fin n → ZMod q))) : ℝ≥0 :=
  Game.succProbability (hnfMSISGame γ adv)

/-- SelfTargetMSIS winning predicate: `‖r‖_∞ ≤ γ₁`, `c ∈ B_h`, and
`H([I | A] · (r, c) ‖ M) = c` (Definition 10, `def:stmsis`). -/
@[expose] def SelfTargetMSISWin {m k n q : ℕ} {Msg : Type}
    (H : (Fin m → Fin n → ZMod q) × Msg → Fin n → ZMod q)
    (A : Matrix (Fin m) (Fin (k + 1)) (Fin n → ZMod q))
    (γ₁ h : ℕ) (r₁ : Fin m → Fin n → ZMod q) (r₂ : Fin k → Fin n → ZMod q)
    (c : Fin n → ZMod q) (msg : Msg) : Prop :=
  vecInfNorm r₁ ≤ γ₁ ∧ vecInfNorm r₂ ≤ γ₁ ∧ MLDSA.InBall h c ∧
    let y₂ : Fin (k + 1) → Fin n → ZMod q := Fin.snoc r₂ c
    H (r₁ + moduleSISMap A y₂, msg) = c

/-- SelfTargetMSIS advantage `Adv^{SelfTargetMSIS}_{H, m, k, γ₁}(A)`
(Definition 10, `def:stmsis`). -/
noncomputable def selfTargetMSISAdvantage {m k n q : ℕ} [NeZero q] {Msg : Type}
    (H : (Fin m → Fin n → ZMod q) × Msg → Fin n → ZMod q) (γ₁ h : ℕ)
    (adv : Matrix (Fin m) (Fin (k + 1)) (Fin n → ZMod q) →
      PMF (((Fin m → Fin n → ZMod q) × (Fin k → Fin n → ZMod q)) × (Fin n → ZMod q) × Msg)) :
    ℝ≥0 :=
  Game.succProbability <|
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (Fin n → ZMod q))).bind fun A =>
      (adv A).map fun ((r₁, r₂), (c, msg)) => by
        classical
        exact decide (SelfTargetMSISWin H A γ₁ h r₁ r₂ c msg)

/-! ### Section 3.1: Abstract Publicly-Verifiable Core & Security Experiments -/

/-- A full user public key `pk = (sigPK, ek)` bundling the signing key component and the
encryption key component (Algorithm 8, `alg:abs-keygen`). -/
@[ext] structure FullPK (SigPK EK : Type) : Type where
  /-- Underlying signing/lattice public key `(A, t)`. -/
  sigPK : SigPK
  /-- PKE encryption key `ek`. -/
  ek : EK

/-- Decidable equality on `FullPK`. -/
instance instDecidableEqFullPK {SigPK EK : Type} [DecidableEq SigPK] [DecidableEq EK] :
    DecidableEq (FullPK SigPK EK) :=
  fun a b => decidable_of_iff (a.sigPK = b.sigPK ∧ a.ek = b.ek) (FullPK.ext_iff.symm)

/-- A full user secret key `sk = (pk, sigSK, dk)` (Algorithm 8, `alg:abs-keygen`). -/
@[ext] structure FullSK (SigPK SigSK EK DK : Type) : Type where
  /-- Embedded public key `pk`. -/
  pk : FullPK SigPK EK
  /-- Underlying signing/lattice secret key `(s₁, s₂)`. -/
  sigSK : SigSK
  /-- PKE decryption key `dk`. -/
  dk : DK

/-- Hash query input `(μ, w_s, w_v, π)` to the OR-proof random oracle `H_M`
(Algorithms 9–10, `alg:abs-wsign`, `alg:abs-wsverify`). -/
@[ext] structure CoreHashQuery (Msg Comm PK : Type) : Type where
  /-- Signed message `μ`. -/
  msg : Msg
  /-- First-party (signer-slot) commitment `w_s`. -/
  comm0 : Comm
  /-- Second-party (verifier-slot) commitment `w_v`. -/
  comm1 : Comm
  /-- Ordered pair of public keys `π = (pk_0, pk_1)`. -/
  keyPair : PK × PK

/-- Decidable equality on `CoreHashQuery`. -/
instance instDecidableEqCoreHashQuery {Msg Comm PK : Type}
    [DecidableEq Msg] [DecidableEq Comm] [DecidableEq PK] :
    DecidableEq (CoreHashQuery Msg Comm PK) :=
  fun a b =>
    decidable_of_iff
      (a.msg = b.msg ∧ a.comm0 = b.comm0 ∧ a.comm1 = b.comm1 ∧ a.keyPair = b.keyPair)
      (CoreHashQuery.ext_iff.symm)

/-- Output of a single fresh-point withdrawable signing or simulation transcript:
the core signature `σ` together with its commitment pair `(w_0, w_1)` and induced challenge
digest `g = H_M(μ, w_0, w_1, π)` (Lemma 1 `lem:zk`). -/
@[ext] structure CoreTranscript (CoreSig Comm Digest : Type) : Type where
  /-- Core withdrawable signature `σ = (c_s, c_v, z_s, z_v)`. -/
  sig : CoreSig
  /-- First-slot commitment `w_0`. -/
  comm0 : Comm
  /-- Second-slot commitment `w_1`. -/
  comm1 : Comm
  /-- Induced `H_M` output `g`. -/
  digest : Digest

/-- Abstract publicly-verifiable withdrawable core (Section 3.1, Algorithms 8–12).
Packages the base signature scheme `DS`, encryption key generation `encKeyGen`, the real
accepted-run signing transition (fresh-point distribution `realFresh` plus arbitrary cache-hit
fallback `realClash`), the witness-free simulator `sim`, public verification `wsVerifyPub`,
and injective confirmation message encoding `encodeConfirmMsg`. -/
structure PublicCoreScheme
    (PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type) : Type where
  /-- Public parameter generation `pp ← Setup(1^κ)`. -/
  setup : PMF PP
  /-- Underlying EUF-CMA digital signature scheme `DS = (KeyGen, Sign, Verify)`. -/
  baseSig : BaseROMSigScheme PP SigPK SigSK BaseMsg BaseSig QDS RDS
  /-- Independent encryption key generation `(ek, dk) ← KGen_e(1^κ)`. -/
  encKeyGen : ProbComp (EK × DK)
  /-- Random oracle `H_M` output sampler (uniform on `ZMod M`). -/
  distHM : ProbComp Digest
  /-- Random oracle `H_DS` output distribution for `DS`. -/
  distHDS : PMF RDS
  /-- Commitment pair `(w_0, w_1)` sampled by an accepted real signing run for party `b`
  (`false` = slot 0 / signer `s`, `true` = slot 1 / verifier `v`). -/
  realCommit : (b : Bool) → FullSK SigPK SigSK EK DK →
    FullPK SigPK EK × FullPK SigPK EK → Msg → PMF (Comm × Comm)
  /-- Conditional distribution of `(σ, g)` given `(w_0, w_1)` when `(μ, w_0, w_1, π)` is fresh
  in `H_M`. Together with `realCommit` this defines the full fresh-point transcript law
  `realFresh`. -/
  realFreshGivenCommit : (b : Bool) → FullSK SigPK SigSK EK DK →
    FullPK SigPK EK × FullPK SigPK EK → Msg → Comm × Comm → PMF (CoreSig × Digest)
  /-- Fallback signing distribution when `(μ, w_0, w_1, π)` already occurs in the `H_M` cache
  with cached value `g₀`. -/
  realClash : (b : Bool) → FullSK SigPK SigSK EK DK →
    FullPK SigPK EK × FullPK SigPK EK → Msg → Comm × Comm → Digest → PMF CoreSig
  /-- Witness-free simulator `Sim(μ, π)` (Lemma 1, `lem:zk`), taking only `(π, μ)` and no
  secret keys, outputting a transcript `(σ, w_0, w_1, g)`. -/
  sim : FullPK SigPK EK × FullPK SigPK EK → Msg → ProbComp (CoreTranscript CoreSig Comm Digest)
  /-- Public withdrawable verification `WSVerify^{pub}(μ, π, σ)` querying `H_M`
  (Algorithm 10, `alg:abs-wsverify`). -/
  wsVerifyPub : Msg → FullPK SigPK EK × FullPK SigPK EK → CoreSig →
    OracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) Bool
  /-- Injective encoding `⟨μ, π, σ⟩` into the message space of `DS`
  (Algorithms 11–12, L486). -/
  encodeConfirmMsg : Msg → FullPK SigPK EK × FullPK SigPK EK → CoreSig → BaseMsg
  /-- Injectivity of `encodeConfirmMsg` in the message coordinate `μ`. -/
  encodeConfirmMsg_injective_msg :
    ∀ {μ₁ μ₂ π₁ π₂ σ₁ σ₂},
      encodeConfirmMsg μ₁ π₁ σ₁ = encodeConfirmMsg μ₂ π₂ σ₂ → μ₁ = μ₂

section PublicCoreAPI

variable {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}

/-- Full user key generation sampler `KeyGen(pp)` (Algorithm 8, `alg:abs-keygen`):
runs `DS.keyGen pp` and `encKeyGen` independently. -/
def PublicCoreScheme.keyGenComp
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (pp : PP) : ProbComp (FullPK SigPK EK × FullSK SigPK SigSK EK DK) := do
  let (spk, ssk) ← S.baseSig.keyGen pp
  let (ek, dk) ← S.encKeyGen
  let pk : FullPK SigPK EK := ⟨spk, ek⟩
  return (pk, ⟨pk, ssk, dk⟩)

/-- Probability distribution of `KeyGen(pp)` (Algorithm 8, `alg:abs-keygen`). -/
noncomputable def PublicCoreScheme.keyGen
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (pp : PP) : PMF (FullPK SigPK EK × FullSK SigPK SigSK EK DK) :=
  ProbComp.eval (S.keyGenComp pp)

/-- `keyGen pp` evaluates `keyGenComp pp` as independent base-key and encryption-key draws. -/
theorem PublicCoreScheme.keyGen_eq_bind
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (pp : PP) :
    S.keyGen pp =
      (ProbComp.eval (S.baseSig.keyGen pp)).bind fun (spk, ssk) =>
      (ProbComp.eval S.encKeyGen).map fun (ek, dk) =>
        (⟨spk, ek⟩, ⟨⟨spk, ek⟩, ssk, dk⟩) := by
  simp [PublicCoreScheme.keyGen, PublicCoreScheme.keyGenComp, ProbComp.eval_bind, PMF.map]

/-- `ProbComp.eval (S.keyGenComp pp)` equals `S.keyGen pp`. -/
@[simp] theorem PublicCoreScheme.eval_keyGenComp
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (pp : PP) : ProbComp.eval (S.keyGenComp pp) = S.keyGen pp := by
  rfl

/-- Probability distribution of `H_M` outputs. -/
noncomputable def PublicCoreScheme.distHMLaw
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest) :
    PMF Digest :=
  ProbComp.eval S.distHM

/-- `ProbComp.eval S.distHM` equals `S.distHMLaw`. -/
@[simp] theorem PublicCoreScheme.eval_distHM
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest) :
    ProbComp.eval S.distHM = S.distHMLaw := by
  rfl

/-- Probability distribution of the witness-free simulator `Sim(μ, π)`. -/
noncomputable def PublicCoreScheme.simLaw
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg) :
    PMF (CoreTranscript CoreSig Comm Digest) :=
  ProbComp.eval (S.sim π μ)

/-- `ProbComp.eval (S.sim π μ)` equals `S.simLaw π μ`. -/
@[simp] theorem PublicCoreScheme.eval_sim
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg) :
    ProbComp.eval (S.sim π μ) = S.simLaw π μ := by
  rfl

/-- Fresh-point real transcript distribution of `WSign^{pub}(μ, sk_b, π)` paired with its
induced `H_M`-entry `(w_0, w_1, g)` (Lemma 1, `lem:zk`). -/
noncomputable def PublicCoreScheme.realFresh
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg) :
    PMF (CoreTranscript CoreSig Comm Digest) :=
  (S.realCommit b sk π μ).bind fun w =>
    (S.realFreshGivenCommit b sk π μ w).map fun (σ, g) => ⟨σ, w.1, w.2, g⟩

/-- Expanding `realFresh` into `realCommit` followed by `realFreshGivenCommit`. -/
theorem PublicCoreScheme.realFresh_eq_bind
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg) :
    S.realFresh b sk π μ =
      (S.realCommit b sk π μ).bind fun w =>
        (S.realFreshGivenCommit b sk π μ w).map fun (σ, g) => ⟨σ, w.1, w.2, g⟩ := by
  rfl

/-- Marginal of `realFresh` on the commitment pair `(w_0, w_1)` equals `realCommit`. -/
theorem PublicCoreScheme.realFresh_map_comm
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg) :
    (S.realFresh b sk π μ).map (fun t => (t.comm0, t.comm1)) = S.realCommit b sk π μ := by
  unfold realFresh
  simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind, Prod.mk.eta,
    PMF.bind_const, PMF.bind_pure]

/-- One stateful call to `WSign^{pub}(μ, sk_b, π)` interacting with the lazy `H_M` cache
(Algorithm 9, `alg:abs-wsign`): samples `(w_0, w_1)`, inserts `((μ, w_0, w_1, π), g)` when
fresh, and falls back to `realClash` when already cached. -/
noncomputable def PublicCoreScheme.wSignLazy
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg)
    (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :
    PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :=
  (S.realCommit b sk π μ).bind fun w =>
    let q : CoreHashQuery Msg Comm (FullPK SigPK EK) := ⟨μ, w.1, w.2, π⟩
    match cache.lookup q with
    | none =>
        (S.realFreshGivenCommit b sk π μ w).map fun (σ, g) => (σ, (q, g) :: cache)
    | some g₀ =>
        (S.realClash b sk π μ w g₀).map fun σ => (σ, cache)

/-- Equation lemma for `wSignLazy`. -/
theorem PublicCoreScheme.wSignLazy_eq
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg)
    (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :
    S.wSignLazy b sk π μ cache =
      (S.realCommit b sk π μ).bind fun w =>
        let q : CoreHashQuery Msg Comm (FullPK SigPK EK) := ⟨μ, w.1, w.2, π⟩
        match cache.lookup q with
        | none =>
            (S.realFreshGivenCommit b sk π μ w).map fun (σ, g) => (σ, (q, g) :: cache)
        | some g₀ =>
            (S.realClash b sk π μ w g₀).map fun σ => (σ, cache) := by
  rfl

/-- One stateful call to `WSign^{pub}` in the fresh-overwrite hybrid: draws a fresh transcript
from `realFresh` and prepends its `H_M`-entry to `cache`. -/
noncomputable def PublicCoreScheme.wSignOverwrite
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg)
    (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :
    PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :=
  (S.realFresh b sk π μ).map fun t =>
    (t.sig, (⟨μ, t.comm0, t.comm1, π⟩, t.digest) :: cache)

/-- Equation lemma for `wSignOverwrite`. -/
theorem PublicCoreScheme.wSignOverwrite_eq
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg)
    (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :
    S.wSignOverwrite b sk π μ cache =
      (S.realFresh b sk π μ).map fun t =>
        (t.sig, (⟨μ, t.comm0, t.comm1, π⟩, t.digest) :: cache) := by
  rfl

/-- One stateful call to the witness-free simulator `Sim(μ, π)` programming `H_M` by
prepending its induced entry to `cache`. -/
noncomputable def PublicCoreScheme.wSignSimOverwrite
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg)
    (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :
    PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :=
  (S.simLaw π μ).map fun t =>
    (t.sig, (⟨μ, t.comm0, t.comm1, π⟩, t.digest) :: cache)

/-- Equation lemma for `wSignSimOverwrite`. -/
theorem PublicCoreScheme.wSignSimOverwrite_eq
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (π : FullPK SigPK EK × FullPK SigPK EK) (μ : Msg)
    (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :
    S.wSignSimOverwrite π μ cache =
      (S.simLaw π μ).map fun t =>
        (t.sig, (⟨μ, t.comm0, t.comm1, π⟩, t.digest) :: cache) := by
  rfl

/-- Confirmation `Confirm^{pub}(μ, sk_s, π, σ) = Sign_{sk_s}(⟨μ, π, σ⟩)`
(Algorithm 11, `alg:abs-confirm`). -/
noncomputable def PublicCoreScheme.confirmPub
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (μ : Msg) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (σ : CoreSig) :
    ProbOracleComp (fun _ : QDS => RDS) BaseSig :=
  S.baseSig.sign sk.sigSK (S.encodeConfirmMsg μ π σ)

/-- Equation lemma for `confirmPub`. -/
@[simp] theorem PublicCoreScheme.confirmPub_eq
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (μ : Msg) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (σ : CoreSig) :
    S.confirmPub μ sk π σ = S.baseSig.sign sk.sigSK (S.encodeConfirmMsg μ π σ) := by
  rfl

/-- Public confirmation verification `CVerify^{pub}(μ, π, σ, σ̃)`
(Algorithm 12, `alg:abs-cverify`): checks both `WSVerify^{pub}(μ, π, σ) = 1` and
`Verify_{pk_s}(⟨μ, π, σ⟩, σ̃) = 1`. -/
noncomputable def PublicCoreScheme.cVerifyPub
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (μ : Msg) (π : FullPK SigPK EK × FullPK SigPK EK) (σ : CoreSig) (σtilde : BaseSig) :
    OracleComp
      ((fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) ⊕ₒ (fun _ : QDS => RDS))
      Bool := do
  let bW ← OracleComp.interpret (fun q => OracleComp.query (Sum.inl q)) (S.wsVerifyPub μ π σ)
  let bD ← OracleComp.interpret (fun q => OracleComp.query (Sum.inr q))
    (S.baseSig.verify π.1.sigPK (S.encodeConfirmMsg μ π σ) σtilde)
  return bW && bD

/-- **Assumption 1 (Commitment min-entropy, `ass:entropy`)**: for every key pair in the
support of `KeyGen(pp)` and every message `μ`, the commitment pair `(w_0, w_1)` produced by
an accepted run of `WSign` has min-entropy at least `α` (pointwise mass `≤ 2^(-α)`). -/
structure PublicCoreScheme.HasCommitmentMinEntropy
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (α : ℕ) : Prop where
  /-- Pointwise commitment mass bound `≤ 2^(-α)` for all honest keys and messages. -/
  bound :
    ∀ pp ∈ S.setup.support,
    ∀ kp₀ ∈ (S.keyGen pp).support,
    ∀ kp₁ ∈ (S.keyGen pp).support,
    ∀ (b : Bool) (μ : Msg) (w : Comm × Comm),
      let sk := if b then kp₁.2 else kp₀.2
      S.realCommit b sk (kp₀.1, kp₁.1) μ w ≤ ((2 : ℝ≥0∞) ^ α)⁻¹

/-- **Witness-free simulatability / naHVZK (Lemma 1, `lem:zk`)**: for every honestly generated
key pair `(kp₀, kp₁)` and every message `μ`, the fresh-point transcript distribution of
`WSign^{pub}(μ, sk_b, π)` is within `CloseTo` distance `ε_zk` of `Sim(μ, π)`. -/
structure PublicCoreScheme.HasWitnessFreeSim
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (ε_zk : ℝ≥0) : Prop where
  /-- Fresh-point statistical distance bound `≤ ε_zk` between real and simulated transcripts. -/
  closeTo :
    ∀ pp ∈ S.setup.support,
    ∀ kp₀ ∈ (S.keyGen pp).support,
    ∀ kp₁ ∈ (S.keyGen pp).support,
    ∀ (b : Bool) (μ : Msg),
      let sk := if b then kp₁.2 else kp₀.2
      CloseTo (S.realFresh b sk (kp₀.1, kp₁.1) μ) (S.simLaw (kp₀.1, kp₁.1) μ) ε_zk

end PublicCoreAPI

/-! ### Section 2.2 / 3.1: Insider-corruption EUF-CMA experiment (Algorithms 1–4) -/

/-- Query type for the three withdrawable-signature oracles in Definition 3
(Algorithms 1–3: `Corrupt`, `WSign`, `Confirm`). -/
inductive EufCoreReq (m : ℕ) (Msg CoreSig : Type) : Type
  | corrupt (i : Fin m)
  | wSign (μ : Msg)
  | confirm (μ : Msg) (σ : CoreSig)

/-- Reply type for `EufCoreReq`. -/
@[expose] def EufCoreReply (SK CoreSig BaseSig : Type) {m : ℕ} {Msg : Type} :
    EufCoreReq m Msg CoreSig → Type
  | .corrupt _ => Option SK
  | .wSign _ => Option CoreSig
  | .confirm _ _ => Option BaseSig

/-- Full oracle specification for the insider-corruption EUF-CMA experiment:
oracles `(O^Corrupt, O^WSign, O^Confirm)` on the left, plus random oracles `(H_M, H_DS)` on
the right. -/
abbrev EufIcSpec (m : ℕ) (SK Msg Comm PK CoreSig BaseSig Digest QDS RDS : Type) :
    OracleSpec (EufCoreReq m Msg CoreSig ⊕ (CoreHashQuery Msg Comm PK ⊕ QDS)) :=
  EufCoreReply SK CoreSig BaseSig ⊕ₒ
    ((fun _ : CoreHashQuery Msg Comm PK => Digest) ⊕ₒ (fun _ : QDS => RDS))

/-- Adversary against insider-corruption EUF-CMA (Definition 3, Algorithm 4 `alg:euf-exp`). -/
structure EufIcAdversary (m : ℕ) (PP PK SK Msg Comm CoreSig BaseSig Digest QDS RDS : Type) : Type
  where
  /-- Runs on `(pp, π*)` with access to `(O^Corrupt, O^WSign, O^Confirm, H_M, H_DS)` and
  outputs a forgery triple `(μ*, σ*, σ̃*)`. -/
  run : PP → PK × PK →
    ProbOracleComp (EufIcSpec m SK Msg Comm PK CoreSig BaseSig Digest QDS RDS)
      (Msg × CoreSig × BaseSig)

/-- Cost indicator counting `O^WSign` queries in `EufIcSpec`. -/
@[expose] def eufWSignCost {m : ℕ} {Msg CoreSig QHM QDS : Type} :
    EufCoreReq m Msg CoreSig ⊕ (QHM ⊕ QDS) → ℕ
  | .inl (.wSign _) => 1
  | _ => 0

/-- Cost indicator counting `O^Confirm` queries in `EufIcSpec`. -/
@[expose] def eufConfirmCost {m : ℕ} {Msg CoreSig QHM QDS : Type} :
    EufCoreReq m Msg CoreSig ⊕ (QHM ⊕ QDS) → ℕ
  | .inl (.confirm _ _) => 1
  | _ => 0

/-- Cost indicator counting direct `H_M` random-oracle queries in `EufIcSpec`. -/
@[expose] def eufHMCost {m : ℕ} {Msg CoreSig QHM QDS : Type} :
    EufCoreReq m Msg CoreSig ⊕ (QHM ⊕ QDS) → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- Cost indicator counting direct `H_DS` random-oracle queries in `EufIcSpec`. -/
@[expose] def eufHDSCost {m : ℕ} {Msg CoreSig QHM QDS : Type} :
    EufCoreReq m Msg CoreSig ⊕ (QHM ⊕ QDS) → ℕ
  | .inr (.inr _) => 1
  | _ => 0

/-- Evaluation of `eufWSignCost` on left-hand core requests. -/
theorem eufWSignCost_inl {m : ℕ} {Msg CoreSig QHM QDS : Type} (r : EufCoreReq m Msg CoreSig) :
    eufWSignCost (QHM := QHM) (QDS := QDS) (.inl r) = match r with | .wSign _ => 1 | _ => 0 := by
  cases r <;> rfl

/-- Evaluation of `eufWSignCost` on right-hand random-oracle queries. -/
theorem eufWSignCost_inr {m : ℕ} {Msg CoreSig QHM QDS : Type} (q : QHM ⊕ QDS) :
    eufWSignCost (m := m) (Msg := Msg) (CoreSig := CoreSig) (.inr q) = 0 := rfl

/-- Evaluation of `eufConfirmCost` on left-hand core requests. -/
theorem eufConfirmCost_inl {m : ℕ} {Msg CoreSig QHM QDS : Type} (r : EufCoreReq m Msg CoreSig) :
    eufConfirmCost (QHM := QHM) (QDS := QDS) (.inl r) =
      match r with | .confirm _ _ => 1 | _ => 0 := by
  cases r <;> rfl

/-- Evaluation of `eufConfirmCost` on right-hand random-oracle queries. -/
theorem eufConfirmCost_inr {m : ℕ} {Msg CoreSig QHM QDS : Type} (q : QHM ⊕ QDS) :
    eufConfirmCost (m := m) (Msg := Msg) (CoreSig := CoreSig) (.inr q) = 0 := rfl

/-- Evaluation of `eufHMCost` on left-hand core requests. -/
theorem eufHMCost_inl {m : ℕ} {Msg CoreSig QHM QDS : Type} (r : EufCoreReq m Msg CoreSig) :
    eufHMCost (QHM := QHM) (QDS := QDS) (.inl r) = 0 := by
  cases r <;> rfl

/-- Evaluation of `eufHMCost` on right-hand random-oracle queries. -/
theorem eufHMCost_inr {m : ℕ} {Msg CoreSig QHM QDS : Type} (q : QHM ⊕ QDS) :
    eufHMCost (m := m) (Msg := Msg) (CoreSig := CoreSig) (.inr q) =
      match q with | .inl _ => 1 | .inr _ => 0 := by
  cases q <;> rfl

/-- Query budget `(qW, qC, qHM)` of an `EufIcAdversary`: at most `qW` withdrawable signing
queries, `qC` confirmation queries, and `qHM` direct `H_M` queries (Theorem 2). -/
structure EufIcAdversary.QueryBounded
    {m : ℕ} {PP PK SK Msg Comm CoreSig BaseSig Digest QDS RDS : Type}
    (A : EufIcAdversary m PP PK SK Msg Comm CoreSig BaseSig Digest QDS RDS)
    (qW qC qHM : ℕ) : Prop where
  /-- Withdrawable signing query budget `qW`. -/
  wSignBound : ∀ pp π,
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) eufWSignCost) (A.run pp π) qW
  /-- Confirmation query budget `qC`. -/
  confirmBound : ∀ pp π,
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) eufConfirmCost) (A.run pp π) qC
  /-- Direct `H_M` random-oracle query budget `qHM`. -/
  hmBound : ∀ pp π,
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) eufHMCost) (A.run pp π) qHM

/-- State maintained during the EUF-CMA-ic experiment: `(cacheHM, cacheDS, CO, W, M)`. -/
@[ext] structure EufIcState (m : ℕ) (Msg Comm PK CoreSig Digest QDS RDS : Type) : Type where
  /-- Lazy/programmed `H_M` cache. -/
  cacheHM : List (CoreHashQuery Msg Comm PK × Digest)
  /-- Lazy `H_DS` cache. -/
  cacheDS : List (QDS × RDS)
  /-- Set `CO` of corrupted user indices (Algorithm 1). -/
  corrupted : List (Fin m)
  /-- Set `W` of withdrawable signatures issued by `O^WSign` (Algorithm 2). -/
  issued : List CoreSig
  /-- Set `M` of messages confirmed via `O^Confirm` (Algorithm 3). -/
  confirmed : List Msg

/-- Initial empty state for the EUF-CMA-ic experiment (Algorithm 4, L223). -/
@[expose] def EufIcState.empty (m : ℕ) (Msg Comm PK CoreSig Digest QDS RDS : Type) :
    EufIcState m Msg Comm PK CoreSig Digest QDS RDS :=
  ⟨[], [], [], [], []⟩

/-- Generic stateful handler for the EUF-CMA-ic experiment, parameterized by the stateful
`wSign` oracle kernel (instantiated with `wSignLazy` in Game `G_0`, `wSignOverwrite` in
Game `G_{0.5}`, and `wSignSimOverwrite` in Game `G_1`). -/
noncomputable def eufIcHandler
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK)
    (s v : Fin m)
    (wSignStep : Msg →
      List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))) :
    (q : EufCoreReq m Msg CoreSig ⊕
      (CoreHashQuery Msg Comm (FullPK SigPK EK) ⊕ QDS)) →
    StateT (EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS) PMF
      (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK) CoreSig BaseSig
        Digest QDS RDS q)
  | .inl (.corrupt i) => fun st =>
      if i ≠ s then
        PMF.pure (some (keys i).2, { st with corrupted := i :: st.corrupted })
      else
        PMF.pure (none, st)
  | .inl (.wSign μ) => fun st =>
      if s ∉ st.corrupted then
        (wSignStep μ st.cacheHM).map fun (σ, cacheHM') =>
          (some σ, { st with cacheHM := cacheHM', issued := σ :: st.issued })
      else
        PMF.pure (none, st)
  | .inl (.confirm μ σ) => fun st =>
      if σ ∈ st.issued then
        let π := ((keys s).1, (keys v).1)
        (ProbOracleComp.runWith (memoize fun _ : QDS => S.distHDS)
          (S.confirmPub μ (keys s).2 π σ) st.cacheDS).map fun (σtilde, cacheDS') =>
          (some σtilde, { st with cacheDS := cacheDS', confirmed := μ :: st.confirmed })
      else
        PMF.pure (none, st)
  | .inr (.inl qM) => fun st =>
      (memoize (fun _ => S.distHMLaw) qM st.cacheHM).map fun (d, cacheHM') =>
        (d, { st with cacheHM := cacheHM' })
  | .inr (.inr qD) => fun st =>
      (memoize (fun _ => S.distHDS) qD st.cacheDS).map fun (r, cacheDS') =>
        (r, { st with cacheDS := cacheDS' })

/-- Equation lemma for `eufIcHandler` on `.inl (.corrupt i)`. -/
@[simp] theorem eufIcHandler_corrupt
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)))
    (i : Fin m) (st) :
    eufIcHandler S keys s v wSignStep (.inl (.corrupt i)) st =
      if i ≠ s then PMF.pure (some (keys i).2, { st with corrupted := i :: st.corrupted })
      else PMF.pure (none, st) := by
  rfl

/-- Equation lemma for `eufIcHandler` on `.inl (.wSign μ)`. -/
@[simp] theorem eufIcHandler_wSign
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)))
    (μ : Msg) (st) :
    eufIcHandler S keys s v wSignStep (.inl (.wSign μ)) st =
      if s ∉ st.corrupted then
        (wSignStep μ st.cacheHM).map fun (σ, cacheHM') =>
          (some σ, { st with cacheHM := cacheHM', issued := σ :: st.issued })
      else PMF.pure (none, st) := by
  rfl

/-- Equation lemma for `eufIcHandler` on `.inl (.confirm μ σ)`. -/
@[simp] theorem eufIcHandler_confirm
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)))
    (μ : Msg) (σ : CoreSig) (st) :
    eufIcHandler S keys s v wSignStep (.inl (.confirm μ σ)) st =
      if σ ∈ st.issued then
        (ProbOracleComp.runWith (memoize fun _ : QDS => S.distHDS)
          (S.confirmPub μ (keys s).2 ((keys s).1, (keys v).1) σ) st.cacheDS).map
          fun (σtilde, cacheDS') =>
            (some σtilde, { st with cacheDS := cacheDS', confirmed := μ :: st.confirmed })
      else PMF.pure (none, st) := by
  rfl

/-- Equation lemma for `eufIcHandler` on `.inr (.inl qM)`. -/
@[simp] theorem eufIcHandler_hashM
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)))
    (qM : CoreHashQuery Msg Comm (FullPK SigPK EK)) (st) :
    eufIcHandler S keys s v wSignStep (.inr (.inl qM)) st =
      (memoize (fun _ => S.distHMLaw) qM st.cacheHM).map fun (d, cacheHM') =>
        (d, { st with cacheHM := cacheHM' }) := by
  rfl

/-- Equation lemma for `eufIcHandler` on `.inr (.inr qD)`. -/
@[simp] theorem eufIcHandler_hashD
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)))
    (qD : QDS) (st) :
    eufIcHandler S keys s v wSignStep (.inr (.inr qD)) st =
      (memoize (fun _ => S.distHDS) qD st.cacheDS).map fun (r, cacheDS') =>
        (r, { st with cacheDS := cacheDS' }) := by
  rfl

/-- Winning check at the end of Algorithm 4 (`alg:euf-exp`, L225–229):
checks `v ∈ CO`, `μ* ∉ M`, `WSVerify^{pub}(μ*, π*, σ*) = 1`, and
`CVerify^{pub}(μ*, π*, σ*, σ̃*) = 1`. -/
noncomputable def eufIcFinish
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (v : Fin m) (π : FullPK SigPK EK × FullPK SigPK EK)
    (out : Msg × CoreSig × BaseSig)
    (st : EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS) : Game :=
  let (μstar, σstar, σtilde) := out
  if v ∈ st.corrupted ∧ μstar ∉ st.confirmed then
    ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
      (S.wsVerifyPub μstar π σstar)).run st.cacheHM).bind fun (bW, _) =>
    ((OracleComp.interpret (memoize fun _ => S.distHDS)
      (S.baseSig.verify π.1.sigPK (S.encodeConfirmMsg μstar π σstar) σtilde)).run st.cacheDS).map
      fun (bD, _) => bW && bD
  else
    PMF.pure false

/-- Equation lemma for `eufIcFinish`. -/
theorem eufIcFinish_eq
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (v : Fin m) (π : FullPK SigPK EK × FullPK SigPK EK)
    (μstar : Msg) (σstar : CoreSig) (σtilde : BaseSig)
    (st : EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS) :
    eufIcFinish S v π (μstar, σstar, σtilde) st =
      if v ∈ st.corrupted ∧ μstar ∉ st.confirmed then
        ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
          (S.wsVerifyPub μstar π σstar)).run st.cacheHM).bind fun (bW, _) =>
        ((OracleComp.interpret (memoize fun _ => S.distHDS)
          (S.baseSig.verify π.1.sigPK (S.encodeConfirmMsg μstar π σstar) σtilde)).run
            st.cacheDS).map fun (bD, _) => bW && bD
      else PMF.pure false := by rfl

/-- Runs the EUF-CMA-ic game for a fixed `pp`, user key vector `keys`, target pair `(s, v)`,
and stateful `wSignStep`. -/
noncomputable def eufIcGameWith
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CoreSig] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m)
    (wSignStep : (Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Msg →
      List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))) : Game :=
  S.setup.bind fun pp =>
  (PMF.iid (S.keyGen pp) m).bind fun keys =>
  let π := ((keys s).1, (keys v).1)
  (ProbOracleComp.runWith (eufIcHandler S keys s v (wSignStep keys)) (A.run pp π)
    (EufIcState.empty m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS)).bind
    fun (out, st) => eufIcFinish S v π out st

/-- Equation lemma for `eufIcGameWith`. -/
theorem eufIcGameWith_eq
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CoreSig] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m)
    (wSignStep : (Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Msg →
      List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))) :
    eufIcGameWith S A s v wSignStep =
      S.setup.bind fun pp =>
      (PMF.iid (S.keyGen pp) m).bind fun keys =>
      let π := ((keys s).1, (keys v).1)
      (ProbOracleComp.runWith (eufIcHandler S keys s v (wSignStep keys)) (A.run pp π)
        (EufIcState.empty m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS)).bind
        fun (out, st) => eufIcFinish S v π out st := by
  rfl

/-- The real insider-corruption EUF-CMA game `Exp^{EUF-CMA-ic}_{WS, A}` for the publicly-verifiable
core (Definition 3, Algorithm 4 `alg:euf-exp`, Theorem 2 `thm:unforge`). -/
noncomputable def eufCmaIcGame
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CoreSig] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m) : Game :=
  eufIcGameWith S A s v fun keys μ cache =>
    S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1) μ cache

/-- `eufCmaIcGame` instantiates `eufIcGameWith` with `wSignLazy`. -/
theorem eufCmaIcGame_eq
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CoreSig] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m) :
    eufCmaIcGame S A s v =
      eufIcGameWith S A s v fun keys μ cache =>
        S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1) μ cache := by
  rfl

/-- The insider-corruption EUF-CMA advantage `Adv^{EUF-CMA-ic}_{WS}(A)` (Theorem 2). -/
noncomputable def eufCmaIcAdv
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CoreSig] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m) : ℝ≥0 :=
  Game.succProbability (eufCmaIcGame S A s v)

/-- `eufCmaIcAdv` is the success probability of `eufCmaIcGame`. -/
theorem eufCmaIcAdv_eq
    {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CoreSig] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m) :
    eufCmaIcAdv S A s v = Game.succProbability (eufCmaIcGame S A s v) := by
  rfl

/-! ### Section 2.2 / 3.1: Withdrawability experiment (Algorithms 5–6, Theorem 3) -/

/-- Oracle specification for the withdrawability experiment (Algorithm 5 `alg:withdraw-oracle`):
`.inl μ` queries `O^WSign_{sk_b, π}(μ)`, `.inr q` queries `H_M(q)`. -/
abbrev WithdrawSpec (Msg Comm PK CoreSig Digest : Type) :
    OracleSpec (Msg ⊕ CoreHashQuery Msg Comm PK) :=
  (fun _ : Msg => CoreSig) ⊕ₒ (fun _ : CoreHashQuery Msg Comm PK => Digest)

/-- Two-stage withdrawability adversary (Definition 4, Algorithm 6 `alg:withdraw-exp`).
Receives optional auxiliary input `Aux` (set to `Unit` for standard honest-key withdrawability
in Theorem 3, or `FullSK` for designated-verifier withdrawability in Proposition 1). -/
structure WithdrawAdversary (PP PK Aux Msg Comm CoreSig Digest St : Type) : Type where
  /-- Stage 1: given `(pp, π, aux)` and `(O^WSign, H_M)`, outputs `(μ*, st)`. -/
  stage1 : PP → PK × PK → Aux → ProbOracleComp (WithdrawSpec Msg Comm PK CoreSig Digest) (Msg × St)
  /-- Stage 2: given `(st, σ_b)` and `(O^WSign, H_M)`, outputs guess bit `b'`. -/
  stage2 : St → CoreSig → ProbOracleComp (WithdrawSpec Msg Comm PK CoreSig Digest) Bool

/-- Query budgets `(qW₁, qW₂, qHM₁, qHM₂)` across Stage 1 and Stage 2 of a
`WithdrawAdversary` (Definition 4, Theorem 3). -/
structure WithdrawAdversary.QueryBounded
    {PP PK Aux Msg Comm CoreSig Digest St : Type}
    (A : WithdrawAdversary PP PK Aux Msg Comm CoreSig Digest St)
    (qW₁ qW₂ qHM₁ qHM₂ : ℕ) : Prop where
  /-- Stage 1 signing-oracle query budget `qW₁`. -/
  stage1WSign : ∀ pp π aux,
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) (A.stage1 pp π aux) qW₁
  /-- Stage 1 random-oracle `H_M` query budget `qHM₁`. -/
  stage1HM : ∀ pp π aux,
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (A.stage1 pp π aux) qHM₁
  /-- Stage 2 signing-oracle query budget `qW₂`. -/
  stage2WSign : ∀ st σ,
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) (A.stage2 st σ) qW₂
  /-- Stage 2 random-oracle `H_M` query budget `qHM₂`. -/
  stage2HM : ∀ st σ,
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (A.stage2 st σ) qHM₂

/-- Stateful oracle handler for the withdrawability experiment: tracks `(cacheHM, queriedMsgs)`
and answers `.inl μ` via `wSignStep` (recording `μ ∈ M`) and `.inr q` via lazy `H_M`. -/
noncomputable def withdrawHandler {Msg Comm PK CoreSig Digest : Type}
    [BEq (CoreHashQuery Msg Comm PK)]
    (distHM : PMF Digest)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm PK × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm PK × Digest))) :
    (q : Msg ⊕ CoreHashQuery Msg Comm PK) →
    StateT (List (CoreHashQuery Msg Comm PK × Digest) × List Msg) PMF
      (WithdrawSpec Msg Comm PK CoreSig Digest q)
  | .inl μ => fun (cacheHM, M) =>
      (wSignStep μ cacheHM).map fun (σ, cacheHM') => (σ, (cacheHM', μ :: M))
  | .inr q => fun (cacheHM, M) =>
      (memoize (fun _ => distHM) q cacheHM).map fun (d, cacheHM') => (d, (cacheHM', M))

/-- Equation lemma for `withdrawHandler` on `.inl μ`. -/
@[simp] theorem withdrawHandler_inl {Msg Comm PK CoreSig Digest : Type}
    [BEq (CoreHashQuery Msg Comm PK)] (distHM : PMF Digest)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm PK × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm PK × Digest))) (μ : Msg) (cacheHM M) :
    withdrawHandler distHM wSignStep (.inl μ) (cacheHM, M) =
      (wSignStep μ cacheHM).map fun (σ, cacheHM') => (σ, (cacheHM', μ :: M)) := by rfl

/-- Equation lemma for `withdrawHandler` on `.inr q`. -/
@[simp] theorem withdrawHandler_inr {Msg Comm PK CoreSig Digest : Type}
    [BEq (CoreHashQuery Msg Comm PK)] (distHM : PMF Digest)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm PK × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm PK × Digest)))
    (q : CoreHashQuery Msg Comm PK) (cacheHM M) :
    withdrawHandler distHM wSignStep (.inr q) (cacheHM, M) =
      (memoize (fun _ => distHM) q cacheHM).map fun (d, cacheHM') => (d, (cacheHM', M)) := by rfl

/-- Conditional withdrawability execution for fixed `(pp, kp₀, kp₁, aux)` and signing kernel
`wSignStep`, returning `(guessBit, μ* ∉ M)`. -/
noncomputable def withdrawRunConditional
    {PP PK Aux Msg Comm CoreSig Digest St : Type}
    [BEq (CoreHashQuery Msg Comm PK)] [DecidableEq Msg]
    (distHM : PMF Digest)
    (A : WithdrawAdversary PP PK Aux Msg Comm CoreSig Digest St)
    (pp : PP) (π : PK × PK) (aux : Aux)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm PK × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm PK × Digest))) : PMF (Bool × Bool) :=
  (ProbOracleComp.runWith (withdrawHandler distHM wSignStep) (A.stage1 pp π aux) ([], [])).bind
    fun ((μstar, st), (cache₁, M₁)) =>
  (wSignStep μstar cache₁).bind fun (σb, cache₂) =>
  (ProbOracleComp.runWith (withdrawHandler distHM wSignStep) (A.stage2 st σb) (cache₂, M₁)).map
    fun (b', (_, M₂)) => (b', decide (μstar ∉ M₂))

/-- Equation lemma for `withdrawRunConditional`. -/
theorem withdrawRunConditional_eq
    {PP PK Aux Msg Comm CoreSig Digest St : Type}
    [BEq (CoreHashQuery Msg Comm PK)] [DecidableEq Msg]
    (distHM : PMF Digest)
    (A : WithdrawAdversary PP PK Aux Msg Comm CoreSig Digest St)
    (pp : PP) (π : PK × PK) (aux : Aux)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm PK × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm PK × Digest))) :
    withdrawRunConditional distHM A pp π aux wSignStep =
      (ProbOracleComp.runWith (withdrawHandler distHM wSignStep) (A.stage1 pp π aux) ([], [])).bind
        fun ((μstar, st), (cache₁, M₁)) =>
      (wSignStep μstar cache₁).bind fun (σb, cache₂) =>
      (ProbOracleComp.runWith (withdrawHandler distHM wSignStep) (A.stage2 st σb) (cache₂, M₁)).map
        fun (b', (_, M₂)) => (b', decide (μstar ∉ M₂)) := by rfl

/-- The withdrawability experiment `Exp^{Withdraw}_{WS, A}` for a `PublicCoreScheme`
with auxiliary input function `auxOf` (`fun _ _ => ()` for standard honest-key withdrawability
in Theorem 3, `fun _ kp₁ => kp₁.2` for designated-verifier withdrawability holding `sk_v`)
(Definition 4, Algorithm 6 `alg:withdraw-exp`, Theorem 3 `thm:withdraw`). -/
noncomputable def withdrawGame
    {PP SigPK SigSK EK DK Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St) : Game :=
  S.setup.bind fun pp =>
  (S.keyGen pp).bind fun kp₀ =>
  (S.keyGen pp).bind fun kp₁ =>
  let π := (kp₀.1, kp₁.1)
  let aux := auxOf kp₀ kp₁
  (PMF.uniformOfFintype Bool).bind fun b =>
    let sk := if b then kp₁.2 else kp₀.2
    (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignLazy b sk π)).map
      fun (b', fresh) => decide (b' = b) && fresh

/-- Equation lemma for `withdrawGame`. -/
theorem withdrawGame_eq
    {PP SigPK SigSK EK DK Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St) :
    withdrawGame S auxOf A =
      S.setup.bind fun pp =>
      (S.keyGen pp).bind fun kp₀ =>
      (S.keyGen pp).bind fun kp₁ =>
      let π := (kp₀.1, kp₁.1)
      let aux := auxOf kp₀ kp₁
      (PMF.uniformOfFintype Bool).bind fun b =>
        let sk := if b then kp₁.2 else kp₀.2
        (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignLazy b sk π)).map
          fun (b', fresh) => decide (b' = b) && fresh := by rfl

/-- Withdrawability advantage `Adv^{Withdraw}_{WS}(A) = Pr[Exp^{Withdraw}_{WS, A} = 1]`
(Definition 4, Theorem 3). -/
noncomputable def withdrawAdv
    {PP SigPK SigSK EK DK Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St) : ℝ≥0 :=
  Game.succProbability (withdrawGame S auxOf A)

/-- `withdrawAdv` is the success probability of `withdrawGame`. -/
theorem withdrawAdv_eq
    {PP SigPK SigSK EK DK Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St) :
    withdrawAdv S auxOf A = Game.succProbability (withdrawGame S auxOf A) := by rfl

end Papers.arxiv_2607_05831
