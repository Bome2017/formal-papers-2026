module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostefa Kara, "Beyond Controlled Noise:
   Achieving Symmetric FHE through Dynamic Position Shifting", arXiv:2605.15774,
   https://arxiv.org/abs/2605.15774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2605_15774.AssumptionsAndHiding
public import Papers.arxiv_2605_15774.Cryptanalysis
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Security Games, Key-Claim Refutations, and IND-CCA2 Insecurity

This module formalizes the security games and resolves all remaining security claims of Section 3
of Mostefa Kara, *"Beyond Controlled Noise: Achieving Symmetric FHE through Dynamic Position
Shifting"* (`arXiv:2605.15774`):

- **Theorem 1 (`\label{thm:indcpa}`, `main.tex:383-394`) — REFUTED**:
  `indCpaGuess` is a deterministic multi-tape Turing-machine polynomial-time
  (`ComputableInPolyTime`) zero-query IND-CPA adversary achieving advantage
  `≥ 1 / 2 - (1 / q + 1 / Δ) / 2` on every valid key pair. On standard `λ`-bit prime families with
  `Δ = 2 ^ (2 * λ)`, both `MMA_p` and `HMP_n` hold unconditionally against all adversaries while
  `indCpaGuess` violates both the concrete advantage bound `3 · Adv^MMA + Adv^HMP` (for all
  `λ ≥ 5`) and asymptotic negligibility.
- **Corollary 1 (*Ciphertext Unlinkability*, `main.tex:478-484`) — REFUTED**:
  `unlinkabilityGuess` is a deterministic `ComputableInPolyTime` distinguisher separating
  `(Enc(m₀), Enc(m₀))` from `(Enc(m₀), Enc(m₁))` with advantage `≥ 1 / 2 - (1 / q + 1 / Δ) / 2`
  for any `m₀ ≠ m₁` in `ℤ_p`.
- **Proposition 1 (*Hardness of Position Key Recovery*, `main.tex:493-499`) — REFUTED**:
  `recoverPositionKeys` is a deterministic `ComputableInPolyTime` algorithm taking only `pk` that
  recovers `(p, k₁ mod p, k₂ mod p, k₃ mod p)` with probability `≥ 1 - (1 / q + 1 / Δ)` without
  solving DLA or factoring.
- **Proposition 3 (*Dual-Binding Security*, `main.tex:509-515`) — REFUTED**:
  `scalingForgery` (probability `1`, distinct even modulo `p` for every odd prime `p`) and
  `singlePairForgery` (probability `≥ 1 - (1 / q + 1 / Δ)`, altering only `(t₁, d₁)` in `ℤ_n²`)
  are both deterministic `ComputableInPolyTime` forgeries preserving exact homomorphic
  multiplication without solving DLA. We also prove `fixed_partner_uniqueness_mod_p` clarifying
  the exact algebraic boundary when a partner regulator is held fixed modulo `p`.
- **Corollary 2 (*The Scheme is NOT IND-CCA Secure*, `main.tex:526-532`) — PROVED**:
  The paper's malleability attack `c** = HAdd(c*, Enc(0))` always satisfies `c** ≠ c*` (since
  `m₁ ∈ ℤ_p^*`) and wins the IND-CCA2 game with probability `1` (advantage `1 / 2`).
-/

public section

namespace Papers.arxiv_2605_15774

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Helper Probability Bounds for Finite Uniform Distributions -/

private theorem succProb_uniformOfFintype_map {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) :
    (Game.succProbability ((PMF.uniformOfFintype α).map f) : ℝ) =
      (((Finset.univ : Finset α).filter (fun a ↦ f a = true)).card : ℝ) /
        (Fintype.card α : ℝ) := by
  change (((PMF.uniformOfFintype α).map f) true).toReal = _
  rw [PMF.uniformOfFintype_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem succProb_uniformOfFintype_map_eq_one {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) (h : ∀ a, f a = true) :
    (Game.succProbability ((PMF.uniformOfFintype α).map f) : ℝ) = 1 := by
  rw [succProb_uniformOfFintype_map]
  have hfilt : (Finset.univ : Finset α).filter (fun a ↦ f a = true) = Finset.univ := by
    ext a; simp [h a]
  rw [hfilt, Finset.card_univ]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_self hpos.ne'

private theorem succProb_bind_ge {α : Type*} [Finite α] (μ : PMF α) (g : α → Game) (c : ℝ)
    (h : ∀ a, c ≤ (Game.succProbability (g a) : ℝ)) :
    c ≤ (Game.succProbability (μ.bind g) : ℝ) := by
  let _ := Fintype.ofFinite α
  change c ≤ ((μ.bind g) true).toReal
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top _ _)]
  have hsum1 : ∑ a : α, (μ a).toReal = 1 := by
    have ht := μ.tsum_coe
    rw [tsum_fintype] at ht
    have hto := congrArg ENNReal.toReal ht
    rw [ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top μ a, ENNReal.toReal_one] at hto
    exact hto
  calc
    c = (∑ a : α, (μ a).toReal) * c := by rw [hsum1, one_mul]
    _ = ∑ a : α, (μ a).toReal * c := Finset.sum_mul _ _ _
    _ ≤ ∑ a : α, (μ a).toReal * ((g a) true).toReal := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = ∑ a : α, (μ a * (g a) true).toReal := by
          apply Finset.sum_congr rfl
          intro a _
          rw [ENNReal.toReal_mul]

private theorem succProb_bind_bool_avg (g : Bool → Game) :
    (Game.succProbability ((PMF.uniformOfFintype Bool).bind g) : ℝ) =
      ((Game.succProbability (g false) : ℝ) + (Game.succProbability (g true) : ℝ)) / 2 := by
  change (((PMF.uniformOfFintype Bool).bind g) true).toReal = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (2 : ℝ)⁻¹ * (Game.succProbability (g true) : ℝ) +
      (2 : ℝ)⁻¹ * (Game.succProbability (g false) : ℝ) = _
  ring

private theorem succProb_ge_of_fail_card_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) {k : ℕ}
    (hfail : ((Finset.univ : Finset α).filter (fun a ↦ f a = false)).card ≤ k) :
    1 - (k : ℝ) / (Fintype.card α : ℝ) ≤
      (Game.succProbability ((PMF.uniformOfFintype α).map f) : ℝ) := by
  rw [succProb_uniformOfFintype_map]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      ((Finset.univ : Finset α).filter (fun a ↦ f a = true)).card +
        ((Finset.univ : Finset α).filter (fun a ↦ f a = false)).card = Fintype.card α := by
    have hneg : (Finset.univ : Finset α).filter (fun a ↦ f a = false) =
        (Finset.univ : Finset α).filter (fun a ↦ ¬ f a = true) := by
      ext a; cases f a <;> simp
    rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hge : (Fintype.card α : ℝ) - (k : ℝ) ≤
      (((Finset.univ : Finset α).filter (fun a ↦ f a = true)).card : ℝ) := by
    have hnat : Fintype.card α ≤
        ((Finset.univ : Finset α).filter (fun a ↦ f a = true)).card + k := by omega
    have hR : (Fintype.card α : ℝ) ≤
        (((Finset.univ : Finset α).filter (fun a ↦ f a = true)).card : ℝ) + (k : ℝ) := by
      exact_mod_cast hnat
    linarith
  calc
    1 - (k : ℝ) / (Fintype.card α : ℝ)
        = ((Fintype.card α : ℝ) - (k : ℝ)) / (Fintype.card α : ℝ) := by
          rw [sub_div, div_self hpos.ne']
    _ ≤ (((Finset.univ : Finset α).filter (fun a ↦ f a = true)).card : ℝ) /
          (Fintype.card α : ℝ) :=
          div_le_div_of_nonneg_right hge hpos.le

private theorem not_negligible_of_eventually_ge_const {ε : ℕ → ℝ≥0} {c : ℝ≥0} (hc : 0 < c)
    (hge : ∀ᶠ n in Filter.atTop, c ≤ ε n) : ¬ Negligible ε := by
  intro hneg
  have hc_neg : Negligible (fun _ : ℕ ↦ c) := negligible_of_eventually_le hneg hge
  exact not_negligible_const hc.ne' hc_neg

/-! ### Core Affine Non-Divisibility Bound over Encryption Noise `r₁` -/

/-- When `findPublicFactor kp.pk = 0`, for any target residue `target : ZMod P.q` and any fixed
`m : ZMod P.p`, `m₁, m₂ ∈ ℤ_p^*`, `r₂, r₃ ∈ Fin P.Δ`, the fraction of `r₁ ∈ Fin P.Δ` for which
`(evalLinearForm kp.pk (enc P kp.sk m ⟨m₁, m₂, r₁, r₂, r₃⟩) : ZMod P.q) = target` is at most
`1 / q + 1 / Δ`. -/
private theorem enc_linearForm_hit_card_le (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P)
    (hpf0 : findPublicFactor (keyGenOfExponents P k e₁ e₂ e₃ s).pk = 0)
    (m : ZMod P.p) (m₁ m₂ : (ZMod P.p)ˣ) (r₂ r₃ : Fin P.Δ) (target : ℕ) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    ((Finset.univ : Finset (Fin P.Δ)).filter (fun r₁ ↦
      (evalLinearForm kp.pk (enc P kp.sk m ⟨m₁, m₂, r₁, r₂, r₃⟩) : ZMod P.q) =
        (target : ZMod P.q))).card ≤ P.Δ / P.q + 1 := by
  intro kp
  have hspec := findPublicFactor_spec P k e₁ e₂ e₃ s
  have hcop_all :
      Nat.Coprime kp.pk.t₁ P.q ∧ Nat.Coprime kp.pk.t₂ P.q ∧ Nat.Coprime kp.pk.t₃ P.q ∧
      Nat.Coprime kp.pk.t₄ P.q ∧ Nat.Coprime kp.pk.t₅ P.q ∧ Nat.Coprime kp.pk.t₆ P.q ∧
      Nat.Coprime kp.pk.d₁ P.q ∧ Nat.Coprime kp.pk.d₂ P.q ∧ Nat.Coprime kp.pk.d₃ P.q := by
    rcases hspec with ⟨hpos, _⟩ | ⟨_, hc⟩
    · change 0 < findPublicFactor kp.pk at hpos
      change findPublicFactor kp.pk = 0 at hpf0
      omega
    · exact hc
  have hn : kp.pk.n = P.n := keyGenOfExponents_pk_n P k e₁ e₂ e₃ s
  have hw1 : Nat.Coprime (linWeight1 kp.pk) P.q :=
    linWeight1_coprime_q P hn hcop_all.1 hcop_all.2.1 hcop_all.2.2.2.2.1 hcop_all.2.2.2.2.2.1
      hcop_all.2.2.2.2.2.2.2.1
  have hcoeff_cop : Nat.Coprime (P.p * linWeight1 kp.pk) P.q :=
    P.coprime_pq.mul_left hw1
  have hmodq : ∀ x : ℕ, ((x % P.n : ℕ) : ZMod P.q) = (x : ZMod P.q) := fun x ↦
    (ZMod.natCast_eq_natCast_iff _ _ P.q).mpr ((Nat.mod_modEq x P.n).of_dvd P.q_dvd_n)
  -- Express the congruence mod `q` as `P.q ∣ constTerm + (P.p * linWeight1 kp.pk) * (P.R₁ + r₁)`.
  let c2 := (((m₂ : ZMod P.p).val) * kp.sk.k₂ + P.sampleRange r₂ * P.p) % P.n
  let c3 := ((m - (m₁ : ZMod P.p) - (m₂ : ZMod P.p)).val * kp.sk.k₃ + P.sampleRange r₃ * P.p) % P.n
  let base : ℕ :=
    ((m₁ : ZMod P.p).val * kp.sk.k₁) * linWeight1 kp.pk +
    c2 * linWeight2 kp.pk + c3 * linWeight3 kp.pk +
    (P.q - target % P.q)
  have hfilt :
      (Finset.univ : Finset (Fin P.Δ)).filter (fun r₁ ↦
        (evalLinearForm kp.pk (enc P kp.sk m ⟨m₁, m₂, r₁, r₂, r₃⟩) : ZMod P.q) =
          (target : ZMod P.q)) =
      (Finset.univ : Finset (Fin P.Δ)).filter (fun r₁ ↦
        P.q ∣ base + (P.p * linWeight1 kp.pk) * (P.R₁ + r₁.val)) := by
    ext r₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [evalLinearForm_mod_q_eq P hn, enc_c₁_eq, enc_c₂_eq, enc_c₃_eq, hmodq]
    rw [← ZMod.natCast_eq_zero_iff]
    have hq_sub : ((P.q - target % P.q : ℕ) : ZMod P.q) = -(target : ZMod P.q) := by
      have hle : target % P.q ≤ P.q := le_of_lt (Nat.mod_lt target P.q_pos)
      rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    have hbase_cast :
        ((base + (P.p * linWeight1 kp.pk) * (P.R₁ + r₁.val) : ℕ) : ZMod P.q) =
          (((m₁ : ZMod P.p).val * kp.sk.k₁ + P.sampleRange r₁ * P.p : ℕ) : ZMod P.q) *
              (linWeight1 kp.pk : ZMod P.q) +
            (c2 : ZMod P.q) * (linWeight2 kp.pk : ZMod P.q) +
            (c3 : ZMod P.q) * (linWeight3 kp.pk : ZMod P.q) -
            (target : ZMod P.q) := by
      simp only [base, P.sampleRange_eq, Nat.cast_add, Nat.cast_mul, hq_sub]
      ring
    rw [hbase_cast, sub_eq_zero]
  rw [hfilt]
  exact card_affine_mod_eq_zero_le P.q P.R₁ P.Δ base (P.p * linWeight1 kp.pk) P.q_pos hcoeff_cop

/-! ### Formal IND-CPA Experiment & Unconditional Refutation of Theorem 1 (`main.tex:370-394`) -/

/-- A non-adaptive or zero-query IND-CPA adversary for `Π` (Definition 1, `main.tex:370-379`),
consisting of challenge message selection `(m₀, m₁)` and a guessing algorithm `guess`. -/
structure IndCpaAdversary (P : Params) where
  /-- Challenge pair `(m₀, m₁) ∈ ℤ_p²`. -/
  choose : PublicKey → ZMod P.p × ZMod P.p
  /-- Guessing decision `b' ∈ Bool` given `(pk, c*)`. -/
  guess : PublicKey → Ciphertext → Bool

/-- IND-CPA experiment conditioned on a fixed key pair `kp` (Definition 1, `main.tex:370-379`),
returning `true` iff the adversary's guess `b'` equals the challenge bit `b`. -/
noncomputable def indCpaKeyGame (P : Params) (kp : KeyPair) (A : IndCpaAdversary P) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b ↦
    let msgs := A.choose kp.pk
    (encPMF P kp.sk (if b then msgs.2 else msgs.1)).map fun c ↦
      decide (A.guess kp.pk c = b)

/-- Full IND-CPA experiment `Exp^{IND-CPA}_{Π, A}` (Definition 1, `main.tex:370-379`). -/
noncomputable def indCpaGame (P : Params) (A : IndCpaAdversary P) : Game :=
  (keyGenPMF P).bind fun kp ↦ indCpaKeyGame P kp A

/-- IND-CPA advantage `Adv^{IND-CPA}_Π(A) := |Pr[b' = b] - 1/2|` (`main.tex:378`). -/
noncomputable def indCpaAdvantage (P : Params) (A : IndCpaAdversary P) : ℝ≥0 :=
  Game.guessingAdvantage (indCpaGame P A)

/-- Our concrete deterministic zero-query IND-CPA adversary choosing `(m₀, m₁) = (0, 1)` and
running `indCpaGuess`. -/
def indCpaAttack (P : Params) : IndCpaAdversary P where
  choose := fun _ ↦ (0, 1)
  guess := indCpaGuess

/-- Pointwise success-probability lower bound: on EVERY valid key pair `kp`, `indCpaAttack` wins
with probability at least `1 - (1 / q + 1 / Δ) / 2`. -/
theorem indCpaAttack_key_succProb_ge (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) / 2 ≤
      (Game.succProbability (indCpaKeyGame P kp (indCpaAttack P)) : ℝ) := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  have _ : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  have _ := P.nonemptyFinΔ
  intro kp
  unfold indCpaKeyGame
  rw [succProb_bind_bool_avg]
  simp only [Bool.false_eq_true, ↓reduceIte, encPMF_eq, PMF.map_comp]
  change 1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) / 2 ≤
    ((Game.succProbability ((PMF.uniformOfFintype (EncRandomness P)).map
        ((fun c ↦ decide (indCpaGuess kp.pk c = false)) ∘ enc P kp.sk 0)) : ℝ) +
      (Game.succProbability ((PMF.uniformOfFintype (EncRandomness P)).map
        ((fun c ↦ decide (indCpaGuess kp.pk c = true)) ∘ enc P kp.sk 1)) : ℝ)) / 2
  have hspec := findPublicFactor_spec P k e₁ e₂ e₃ s
  rcases hspec with ⟨hpf_pos, hpf_eq⟩ | ⟨hpf0, _⟩
  · -- Branch 1: `findPublicFactor kp.pk = P.p`, exact decryption gives probability 1 on both bits.
    change 0 < findPublicFactor kp.pk at hpf_pos
    change findPublicFactor kp.pk = P.p at hpf_eq
    have hb0 :
        (Game.succProbability ((PMF.uniformOfFintype (EncRandomness P)).map
          ((fun c ↦ decide (indCpaGuess kp.pk c = false)) ∘ enc P kp.sk 0)) : ℝ) = 1 := by
      apply succProb_uniformOfFintype_map_eq_one
      intro ρ
      simp only [Function.comp_apply]
      rw [indCpaGuess_of_pos hpf_pos, hpf_eq,
        decryptWithModulus_eq_decNat P k e₁ e₂ e₃ s (enc P kp.sk 0 ρ)]
      have h0 : decNat kp.sk (enc P kp.sk (0 : ZMod P.p) ρ) = 0 := by
        simpa only [Nat.cast_zero] using decNat_enc_of_lt P k e₁ e₂ e₃ s P.p_pos ρ
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt, Nat.le_zero]
      exact h0
    have hb1 :
        (Game.succProbability ((PMF.uniformOfFintype (EncRandomness P)).map
          ((fun c ↦ decide (indCpaGuess kp.pk c = true)) ∘ enc P kp.sk 1)) : ℝ) = 1 := by
      apply succProb_uniformOfFintype_map_eq_one
      intro ρ
      simp only [Function.comp_apply]
      rw [indCpaGuess_of_pos hpf_pos, hpf_eq,
        decryptWithModulus_eq_decNat P k e₁ e₂ e₃ s (enc P kp.sk 1 ρ)]
      have h1 : decNat kp.sk (enc P kp.sk (1 : ZMod P.p) ρ) = 1 := by
        simpa only [Nat.cast_one] using
          decNat_enc_of_lt P k e₁ e₂ e₃ s P.p_prime.one_lt ρ
      simp only [decide_eq_true_eq]
      change 0 < decNat kp.sk (enc P kp.sk (1 : ZMod P.p) ρ)
      omega
    rw [hb0, hb1]
    have hpos : 0 ≤ (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) / 2 := by positivity
    linarith
  · -- Branch 2: `findPublicFactor kp.pk = 0`; `b = false` succeeds with prob 1,
    -- `b = true` succeeds with prob ≥ 1 - (1/q + 1/Δ).
    change findPublicFactor kp.pk = 0 at hpf0
    have hb0 :
        (Game.succProbability ((PMF.uniformOfFintype (EncRandomness P)).map
          ((fun c ↦ decide (indCpaGuess kp.pk c = false)) ∘ enc P kp.sk 0)) : ℝ) = 1 := by
      apply succProb_uniformOfFintype_map_eq_one
      intro ρ
      simp only [Function.comp_apply]
      rw [indCpaGuess_of_zero hpf0]
      have hpdvd : P.p ∣ evalLinearForm kp.pk (enc P kp.sk 0 ρ) :=
        (p_dvd_evalLinearForm_iff P k e₁ e₂ e₃ s _).mpr (dec_enc P k e₁ e₂ e₃ s 0 ρ)
      have hg : P.p ∣ Nat.gcd (evalLinearForm kp.pk (enc P kp.sk 0 ρ)) kp.pk.n :=
        Nat.dvd_gcd hpdvd (by rw [keyGenOfExponents_pk_n]; exact P.p_dvd_n)
      have hne1 : Nat.gcd (evalLinearForm kp.pk (enc P kp.sk 0 ρ)) kp.pk.n ≠ 1 := by
        intro h1
        rw [h1] at hg
        exact P.p_prime.not_dvd_one hg
      simp [hne1]
    -- Split `EncRandomness P` as `(m₁, m₂, r₂, r₃) × r₁` to average over `r₁`.
    let eSplit :
        ((ZMod P.p)ˣ × (ZMod P.p)ˣ × Fin P.Δ × Fin P.Δ) × Fin P.Δ ≃ EncRandomness P :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
        invFun := fun ρ ↦ ((ρ.m₁, ρ.m₂, ρ.r₂, ρ.r₃), ρ.r₁)
        left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ρ ↦ by cases ρ; rfl }
    have hb1 :
        1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) ≤
          (Game.succProbability ((PMF.uniformOfFintype (EncRandomness P)).map
            ((fun c ↦ decide (indCpaGuess kp.pk c = true)) ∘ enc P kp.sk 1)) : ℝ) := by
      let f : EncRandomness P → Bool :=
        fun ρ ↦ decide (indCpaGuess kp.pk (enc P kp.sk 1 ρ) = true)
      have hrew :
          (PMF.uniformOfFintype (EncRandomness P)).map f =
            (PMF.uniformOfFintype ((ZMod P.p)ˣ × (ZMod P.p)ˣ × Fin P.Δ × Fin P.Δ)).bind
              fun base ↦ (PMF.uniformOfFintype (Fin P.Δ)).map fun r₁ ↦ f (eSplit (base, r₁)) := by
        rw [← PMF.uniformOfFintype_map_equiv eSplit, PMF.map_comp]
        exact (PMF.uniformOfFintype_bind_map (fun base r₁ ↦ f (eSplit (base, r₁)))).symm
      change 1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) ≤
        (Game.succProbability ((PMF.uniformOfFintype (EncRandomness P)).map f) : ℝ)
      rw [hrew]
      apply succProb_bind_ge
      rintro ⟨m₁, m₂, r₂, r₃⟩
      have hfail_card :
          ((Finset.univ : Finset (Fin P.Δ)).filter
            (fun r₁ ↦ f (eSplit ((m₁, m₂, r₂, r₃), r₁)) = false)).card ≤ P.Δ / P.q + 1 := by
        have hsub :
            (Finset.univ : Finset (Fin P.Δ)).filter
              (fun r₁ ↦ f (eSplit ((m₁, m₂, r₂, r₃), r₁)) = false) ⊆
            (Finset.univ : Finset (Fin P.Δ)).filter (fun r₁ ↦
              (evalLinearForm kp.pk (enc P kp.sk 1 ⟨m₁, m₂, r₁, r₂, r₃⟩) : ZMod P.q) =
                ((0 : ℕ) : ZMod P.q)) := by
          intro r₁ hr₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, eSplit, Equiv.coe_fn_mk]
            at hr₁ ⊢
          rw [indCpaGuess_of_zero hpf0] at hr₁
          have hne1 : Nat.gcd (evalLinearForm kp.pk (enc P kp.sk 1 ⟨m₁, m₂, r₁, r₂, r₃⟩))
              kp.pk.n ≠ 1 := by
            intro h1
            simp [h1] at hr₁
          have hnotp : ¬ P.p ∣ evalLinearForm kp.pk (enc P kp.sk 1 ⟨m₁, m₂, r₁, r₂, r₃⟩) := by
            intro hd
            have h0 := (p_dvd_evalLinearForm_iff P k e₁ e₂ e₃ s _).mp hd
            rw [dec_enc] at h0
            exact one_ne_zero h0
          have hn : kp.pk.n = P.n := keyGenOfExponents_pk_n P k e₁ e₂ e₃ s
          have hpos_g : 0 < Nat.gcd (evalLinearForm kp.pk (enc P kp.sk 1 ⟨m₁, m₂, r₁, r₂, r₃⟩))
              P.n := Nat.gcd_pos_of_pos_right _ P.n_pos
          rw [hn] at hne1
          have hgt1 : 1 < Nat.gcd (evalLinearForm kp.pk (enc P kp.sk 1 ⟨m₁, m₂, r₁, r₂, r₃⟩))
              P.n := by omega
          have hgq := (gcd_eq_q_of_not_p_dvd P hnotp hgt1).1
          have hqdvd : P.q ∣ evalLinearForm kp.pk (enc P kp.sk 1 ⟨m₁, m₂, r₁, r₂, r₃⟩) := by
            rw [← hgq]; exact Nat.gcd_dvd_left _ _
          simpa only [Nat.cast_zero] using (ZMod.natCast_eq_zero_iff _ _).mpr hqdvd
        exact (Finset.card_le_card hsub).trans
          (enc_linearForm_hit_card_le P k e₁ e₂ e₃ s hpf0 1 m₁ m₂ r₂ r₃ 0)
      have hge := succProb_ge_of_fail_card_le (fun r₁ ↦ f (eSplit ((m₁, m₂, r₂, r₃), r₁)))
        hfail_card
      rw [Fintype.card_fin] at hge
      have hdiv := div_add_one_div_le P.q P.Δ P.q_pos P.Δ_pos
      linarith
    rw [hb0]
    linarith

/-- Concrete IND-CPA advantage lower bound for `indCpaAttack` averaged over `KeyGen`:
`Adv^{IND-CPA}_Π(indCpaAttack) ≥ 1 / 2 - (1 / q + 1 / Δ) / 2`. -/
theorem indCpaAttack_advantage_ge (P : Params) :
    1 / 2 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) / 2 ≤
      (indCpaAdvantage P (indCpaAttack P) : ℝ) := by
  unfold indCpaAdvantage indCpaGame
  rw [Game.coe_guessingAdvantage, keyGenPMF_eq, PMF.bind_map]
  have hsucc :
      1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) / 2 ≤
        (Game.succProbability
          ((PMF.uniformOfFintype (KeyRandomness P)).bind
            ((fun kp ↦ indCpaKeyGame P kp (indCpaAttack P)) ∘ keyGen P)) : ℝ) := by
    apply succProb_bind_ge
    intro r
    simp only [Function.comp_apply]
    rw [keyGen_eq]
    exact indCpaAttack_key_succProb_ge P r.k _ _ _ r.scalarNoise
  have habs := le_abs_self ((Game.succProbability
    ((PMF.uniformOfFintype (KeyRandomness P)).bind
      ((fun kp ↦ indCpaKeyGame P kp (indCpaAttack P)) ∘ keyGen P)) : ℝ) - 1 / 2)
  linarith

/-- For EVERY `PrimeFamily`, `indCpaAttack` has non-negligible IND-CPA advantage (`≥ 1 / 4` for
all `λ ≥ 3`), so `Π` is unconditionally NOT IND-CPA secure. -/
theorem not_indCpa_secure (F : PrimeFamily) :
    ¬ Negligible (fun l ↦ indCpaAdvantage (F.params l) (indCpaAttack (F.params l))) := by
  apply not_negligible_of_eventually_ge_const (c := (1 / 4 : ℝ≥0)) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 3] with l hl
  change (1 / 4 : ℝ) ≤ (indCpaAdvantage (F.params l) (indCpaAttack (F.params l)) : ℝ)
  have hge := indCpaAttack_advantage_ge (F.params l)
  have hq : (4 : ℝ) ≤ ((F.params l).q : ℝ) := by
    have h1 : 2 ^ 2 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 4 ≤ (F.params l).q := le_trans h1 (F.q_ge l (by omega))
    exact_mod_cast h2
  have hΔ : (8 : ℝ) ≤ ((F.params l).Δ : ℝ) := by
    have h1 : 2 ^ 3 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    have h2 : 8 ≤ (F.params l).Δ := le_trans h1 (F.Δ_ge l)
    exact_mod_cast h2
  have hq_inv : 1 / ((F.params l).q : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hq
  have hΔ_inv : 1 / ((F.params l).Δ : ℝ) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) hΔ
  linarith

/-- **Complete Unconditional Refutation of Theorem 1 (`\label{thm:indcpa}`, `main.tex:383-394`)**:
there exists a standard `λ`-bit prime parameter family `F` (with `2^λ < p < 2^(λ+1)`,
`2^(λ+1) < q < 2^(λ+2)`, and `Δ = 2^(2λ) ≥ 2^λ`) on which:
1. Assumption 1 (`MMA_p`) holds unconditionally against all adversaries (advantage `0`);
2. Assumption 2 (`HMP_n`) holds unconditionally against all adversaries (`Negligible`);
3. `indCpaGuess` is uniformly computable in deterministic polynomial time (`ComputableInPolyTime`);
4. `indCpaAttack` achieves non-negligible IND-CPA advantage; and
5. For every `λ ≥ 5` and ALL adversaries `A'` (for `MMA_p`) and `A''` (for `HMP_n`),
   the claimed inequality `Adv^{IND-CPA} ≤ 3 · Adv^MMA(A') + Adv^HMP(A'')` fails strictly. -/
theorem refute_thm_indcpa :
    ∃ F : PrimeFamily,
      (∀ (kᵢ : ∀ l, (ZMod (F.params l).p)ˣ) (A' : ∀ l, (ZMod (F.params l).p)ˣ → PMF Bool),
        Negligible (fun l ↦ mmaAdvantage (F.params l) (kᵢ l) (A' l))) ∧
      (∀ (A'' : ∀ l, ZMod (F.params l).n → PMF Bool),
        Negligible (fun l ↦ hmpAdvantage (F.params l) (A'' l))) ∧
      ComputableInPolyTime (fun p : PublicKey × Ciphertext ↦ indCpaGuess p.1 p.2)
        (encPair encPublicKey encCiphertext) encBool ∧
      ¬ Negligible (fun l ↦ indCpaAdvantage (F.params l) (indCpaAttack (F.params l))) ∧
      (∀ l, 5 ≤ l → ∀ (kᵢ : (ZMod (F.params l).p)ˣ)
        (A' : (ZMod (F.params l).p)ˣ → PMF Bool) (A'' : ZMod (F.params l).n → PMF Bool),
        3 * mmaAdvantage (F.params l) kᵢ A' + hmpAdvantage (F.params l) A'' <
          indCpaAdvantage (F.params l) (indCpaAttack (F.params l))) := by
  obtain ⟨F, hp_std, hq_std, hΔ_std⟩ := PrimeFamily.exists_standard
  refine ⟨F, fun kᵢ A' ↦ mma_holds_unconditionally F kᵢ A', ?_, computableInPolyTime_indCpaGuess,
    not_indCpa_secure F, ?_⟩
  · intro A''
    exact hmp_holds_unconditionally F 4
      (fun l hl ↦ by
        have hlt := (hq_std l hl).2
        have h4 : 2 ^ (l + 2) = 4 * 2 ^ l := by ring
        omega)
      (fun l ↦ le_of_eq (hΔ_std l).symm) A''
  · intro l hl kᵢ A' A''
    change (3 * (mmaAdvantage (F.params l) kᵢ A' : ℝ) + (hmpAdvantage (F.params l) A'' : ℝ)) <
      (indCpaAdvantage (F.params l) (indCpaAttack (F.params l)) : ℝ)
    rw [mmaAdvantage_eq_zero, NNReal.coe_zero, mul_zero, zero_add]
    have hhmp := hmpAdvantage_le (F.params l) A''
    have hind := indCpaAttack_advantage_ge (F.params l)
    have hp_gt : (32 : ℝ) ≤ ((F.params l).p : ℝ) := by
      have h1 : 2 ^ 5 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      have h2 := (hp_std l (by omega)).1
      exact_mod_cast (show 32 ≤ (F.params l).p by omega)
    have hq_gt : (64 : ℝ) ≤ ((F.params l).q : ℝ) := by
      have h1 : 2 ^ 6 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := (hq_std l (by omega)).1
      exact_mod_cast (show 64 ≤ (F.params l).q by omega)
    have hΔ_eq : (F.params l).Δ = 2 ^ (2 * l) := hΔ_std l
    have hΔ_ge : (1024 : ℝ) ≤ ((F.params l).Δ : ℝ) := by
      have h1 : 2 ^ 10 ≤ 2 ^ (2 * l) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (show 1024 ≤ (F.params l).Δ by rw [hΔ_eq]; exact h1)
    have hq_div_Δ : ((F.params l).q : ℝ) / ((F.params l).Δ : ℝ) ≤ 4 / 32 := by
      have hqu : ((F.params l).q : ℝ) ≤ 4 * (2 : ℝ) ^ l := by
        have hlt := (hq_std l (by omega)).2
        have h4 : 2 ^ (l + 2) = 4 * 2 ^ l := by ring
        exact_mod_cast (show (F.params l).q ≤ 4 * 2 ^ l by omega)
      have h2l : (32 : ℝ) ≤ (2 : ℝ) ^ l := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hl)
      have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
      have hΔR : ((F.params l).Δ : ℝ) = (2 : ℝ) ^ l * (2 : ℝ) ^ l := by
        rw [hΔ_eq, two_mul, pow_add]; push_cast; rfl
      rw [hΔR]
      calc
        ((F.params l).q : ℝ) / ((2 : ℝ) ^ l * (2 : ℝ) ^ l)
            ≤ (4 * (2 : ℝ) ^ l) / ((2 : ℝ) ^ l * (2 : ℝ) ^ l) :=
              div_le_div_of_nonneg_right hqu (by positivity)
        _ = 4 / (2 : ℝ) ^ l := by field_simp [h2l_pos.ne']
        _ ≤ 4 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2l
    have hp_inv : 1 / ((F.params l).p : ℝ) ≤ 1 / 32 :=
      one_div_le_one_div_of_le (by norm_num) hp_gt
    have hq_inv : 1 / ((F.params l).q : ℝ) ≤ 1 / 64 :=
      one_div_le_one_div_of_le (by norm_num) hq_gt
    have hΔ_inv : 1 / ((F.params l).Δ : ℝ) ≤ 1 / 1024 :=
      one_div_le_one_div_of_le (by norm_num) hΔ_ge
    linarith

/-! ### Unconditional Refutation of Corollary 1: Ciphertext Unlinkability (`main.tex:478-484`) -/

/-- Ciphertext-unlinkability distinguishing game conditioned on a key pair `kp` for two plaintexts
`m₀, m₁ ∈ ℤ_p`: with `b = true`, the adversary sees two independent encryptions of `m₀`; with
`b = false`, it sees independent encryptions of `m₀` and `m₁`. -/
noncomputable def unlinkabilityKeyGame (P : Params) (kp : KeyPair) (m₀ m₁ : ZMod P.p)
    (D : PublicKey → Ciphertext → Ciphertext → Bool) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b ↦
    (encPMF P kp.sk m₀).bind fun c₁ ↦
      (encPMF P kp.sk (if b then m₀ else m₁)).map fun c₂ ↦
        decide (D kp.pk c₁ c₂ = b)

/-- Full ciphertext-unlinkability game averaged over `KeyGen` (Corollary 1, `main.tex:478-480`). -/
noncomputable def unlinkabilityGame (P : Params) (m₀ m₁ : ZMod P.p)
    (D : PublicKey → Ciphertext → Ciphertext → Bool) : Game :=
  (keyGenPMF P).bind fun kp ↦ unlinkabilityKeyGame P kp m₀ m₁ D

/-- Ciphertext-unlinkability distinguishing advantage `|Pr[b' = b] - 1/2|`. -/
noncomputable def unlinkabilityAdvantage (P : Params) (m₀ m₁ : ZMod P.p)
    (D : PublicKey → Ciphertext → Ciphertext → Bool) : ℝ≥0 :=
  Game.guessingAdvantage (unlinkabilityGame P m₀ m₁ D)

/-- Pointwise success-probability lower bound for `unlinkabilityGuess` on any distinct
plaintexts `m₀ ≠ m₁` in `ℤ_p`. -/
theorem unlinkabilityGuess_key_succProb_ge (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) {m₀ m₁ : ZMod P.p} (hne : m₀ ≠ m₁) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) / 2 ≤
      (Game.succProbability (unlinkabilityKeyGame P kp m₀ m₁ unlinkabilityGuess) : ℝ) := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  have _ : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  have _ := P.nonemptyFinΔ
  intro kp
  unfold unlinkabilityKeyGame
  rw [succProb_bind_bool_avg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hspec := findPublicFactor_spec P k e₁ e₂ e₃ s
  -- For `b = true` (same message `m₀`), `unlinkabilityGuess` returns `true` with probability `1`.
  have hsame :
      (Game.succProbability ((encPMF P kp.sk m₀).bind fun c₁ ↦
        (encPMF P kp.sk m₀).map fun c₂ ↦
          decide (unlinkabilityGuess kp.pk c₁ c₂ = true)) : ℝ) = 1 := by
    have hge1 :
        1 ≤ (Game.succProbability ((encPMF P kp.sk m₀).bind fun c₁ ↦
          (encPMF P kp.sk m₀).map fun c₂ ↦
            decide (unlinkabilityGuess kp.pk c₁ c₂ = true)) : ℝ) := by
      rw [encPMF_eq, PMF.bind_map]
      apply succProb_bind_ge
      intro ρ₁
      simp only [Function.comp_apply]
      rw [PMF.map_comp, succProb_uniformOfFintype_map_eq_one]
      intro ρ₂
      simp only [Function.comp_apply]
      rcases hspec with ⟨hpf_pos, hpf_eq⟩ | ⟨hpf0, _⟩
      · change 0 < findPublicFactor kp.pk at hpf_pos
        change findPublicFactor kp.pk = P.p at hpf_eq
        rw [unlinkabilityGuess_of_pos hpf_pos, hpf_eq,
          decryptWithModulus_eq_decNat P k e₁ e₂ e₃ s (enc P kp.sk m₀ ρ₁),
          decryptWithModulus_eq_decNat P k e₁ e₂ e₃ s (enc P kp.sk m₀ ρ₂)]
        have hd1 : decNat kp.sk (enc P kp.sk m₀ ρ₁) = m₀.val := by
          have := decNat_enc_of_lt P k e₁ e₂ e₃ s (ZMod.val_lt m₀) ρ₁
          rwa [ZMod.natCast_zmod_val] at this
        have hd2 : decNat kp.sk (enc P kp.sk m₀ ρ₂) = m₀.val := by
          have := decNat_enc_of_lt P k e₁ e₂ e₃ s (ZMod.val_lt m₀) ρ₂
          rwa [ZMod.natCast_zmod_val] at this
        simp only [decide_eq_true_eq]
        change decNat kp.sk (enc P kp.sk m₀ ρ₁) = decNat kp.sk (enc P kp.sk m₀ ρ₂)
        rw [hd1, hd2]
      · change findPublicFactor kp.pk = 0 at hpf0
        rw [unlinkabilityGuess_of_zero hpf0]
        have hpdvd : P.p ∣ evalLinearFormDiff kp.pk (enc P kp.sk m₀ ρ₁) (enc P kp.sk m₀ ρ₂) :=
          (p_dvd_evalLinearFormDiff_iff P k e₁ e₂ e₃ s _ _).mpr (by rw [dec_enc, dec_enc])
        have hg : P.p ∣ Nat.gcd
            (evalLinearFormDiff kp.pk (enc P kp.sk m₀ ρ₁) (enc P kp.sk m₀ ρ₂)) kp.pk.n :=
          Nat.dvd_gcd hpdvd (by rw [keyGenOfExponents_pk_n]; exact P.p_dvd_n)
        have hpos_g : 0 < Nat.gcd
            (evalLinearFormDiff kp.pk (enc P kp.sk m₀ ρ₁) (enc P kp.sk m₀ ρ₂)) kp.pk.n :=
          Nat.gcd_pos_of_pos_right _ (by rw [keyGenOfExponents_pk_n]; exact P.n_pos)
        have hgt : 1 < Nat.gcd
            (evalLinearFormDiff kp.pk (enc P kp.sk m₀ ρ₁) (enc P kp.sk m₀ ρ₂)) kp.pk.n := by
          have hle := Nat.le_of_dvd hpos_g hg
          have := P.p_two_le
          omega
        simp [hgt]
    exact le_antisymm (by exact_mod_cast Game.succProbability_le_one _) hge1
  -- For `b = false` (distinct messages `m₀ ≠ m₁`), `unlinkabilityGuess` returns `false` with
  -- probability ≥ 1 - (1/q + 1/Δ).
  have hdiff :
      1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) ≤
        (Game.succProbability ((encPMF P kp.sk m₀).bind fun c₁ ↦
          (encPMF P kp.sk m₁).map fun c₂ ↦
            decide (unlinkabilityGuess kp.pk c₁ c₂ = false)) : ℝ) := by
    rw [encPMF_eq, PMF.bind_map]
    apply succProb_bind_ge
    intro ρ₁
    simp only [Function.comp_apply]
    rcases hspec with ⟨hpf_pos, hpf_eq⟩ | ⟨hpf0, _⟩
    · change 0 < findPublicFactor kp.pk at hpf_pos
      change findPublicFactor kp.pk = P.p at hpf_eq
      rw [encPMF_eq, PMF.map_comp, succProb_uniformOfFintype_map_eq_one]
      · have hpos : 0 ≤ 1 / (P.q : ℝ) + 1 / (P.Δ : ℝ) := by positivity
        linarith
      · intro ρ₂
        simp only [Function.comp_apply]
        rw [unlinkabilityGuess_of_pos hpf_pos, hpf_eq,
          decryptWithModulus_eq_decNat P k e₁ e₂ e₃ s (enc P kp.sk m₀ ρ₁),
          decryptWithModulus_eq_decNat P k e₁ e₂ e₃ s (enc P kp.sk m₁ ρ₂)]
        have hd1 : decNat kp.sk (enc P kp.sk m₀ ρ₁) = m₀.val := by
          have := decNat_enc_of_lt P k e₁ e₂ e₃ s (ZMod.val_lt m₀) ρ₁
          rwa [ZMod.natCast_zmod_val] at this
        have hd2 : decNat kp.sk (enc P kp.sk m₁ ρ₂) = m₁.val := by
          have := decNat_enc_of_lt P k e₁ e₂ e₃ s (ZMod.val_lt m₁) ρ₂
          rwa [ZMod.natCast_zmod_val] at this
        have hval_ne : m₀.val ≠ m₁.val := fun h ↦ hne (ZMod.val_injective P.p h)
        simp only [decide_eq_true_eq, decide_eq_false_iff_not]
        change decNat kp.sk (enc P kp.sk m₀ ρ₁) ≠ decNat kp.sk (enc P kp.sk m₁ ρ₂)
        rw [hd1, hd2]
        exact hval_ne
    · -- Average over `r₁` of `c₂ = enc m₁ ρ₂` while holding `c₁` fixed.
      change findPublicFactor kp.pk = 0 at hpf0
      let c₁ := enc P kp.sk m₀ ρ₁
      let f : EncRandomness P → Bool :=
        fun ρ₂ ↦ decide (unlinkabilityGuess kp.pk c₁ (enc P kp.sk m₁ ρ₂) = false)
      let eSplit :
          ((ZMod P.p)ˣ × (ZMod P.p)ˣ × Fin P.Δ × Fin P.Δ) × Fin P.Δ ≃ EncRandomness P :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
          invFun := fun ρ ↦ ((ρ.m₁, ρ.m₂, ρ.r₂, ρ.r₃), ρ.r₁)
          left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
          right_inv := fun ρ ↦ by cases ρ; rfl }
      have hrew :
          (encPMF P kp.sk m₁).map (fun c₂ ↦ decide (unlinkabilityGuess kp.pk c₁ c₂ = false)) =
            (PMF.uniformOfFintype ((ZMod P.p)ˣ × (ZMod P.p)ˣ × Fin P.Δ × Fin P.Δ)).bind
              fun base ↦ (PMF.uniformOfFintype (Fin P.Δ)).map fun r₁ ↦ f (eSplit (base, r₁)) := by
        rw [encPMF_eq, PMF.map_comp, ← PMF.uniformOfFintype_map_equiv eSplit, PMF.map_comp]
        exact (PMF.uniformOfFintype_bind_map (fun base r₁ ↦ f (eSplit (base, r₁)))).symm
      rw [hrew]
      apply succProb_bind_ge
      rintro ⟨m₁', m₂', r₂', r₃'⟩
      have hfail_card :
          ((Finset.univ : Finset (Fin P.Δ)).filter
            (fun r₁ ↦ f (eSplit ((m₁', m₂', r₂', r₃'), r₁)) = false)).card ≤ P.Δ / P.q + 1 := by
        have hsub :
            (Finset.univ : Finset (Fin P.Δ)).filter
              (fun r₁ ↦ f (eSplit ((m₁', m₂', r₂', r₃'), r₁)) = false) ⊆
            (Finset.univ : Finset (Fin P.Δ)).filter (fun r₁ ↦
              (evalLinearForm kp.pk (enc P kp.sk m₁ ⟨m₁', m₂', r₁, r₂', r₃'⟩) : ZMod P.q) =
                (evalLinearForm kp.pk c₁ : ZMod P.q)) := by
          intro r₁ hr₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, eSplit, Equiv.coe_fn_mk]
            at hr₁ ⊢
          rw [unlinkabilityGuess_of_zero hpf0] at hr₁
          have hgt : 1 < Nat.gcd
              (evalLinearFormDiff kp.pk c₁ (enc P kp.sk m₁ ⟨m₁', m₂', r₁, r₂', r₃'⟩)) kp.pk.n := by
            by_contra hle
            simp [hle] at hr₁
          have hnotp : ¬ P.p ∣
              evalLinearFormDiff kp.pk c₁ (enc P kp.sk m₁ ⟨m₁', m₂', r₁, r₂', r₃'⟩) := by
            intro hd
            have heq := (p_dvd_evalLinearFormDiff_iff P k e₁ e₂ e₃ s _ _).mp hd
            rw [dec_enc, dec_enc] at heq
            exact hne heq
          rw [keyGenOfExponents_pk_n] at hgt
          have hgq := (gcd_eq_q_of_not_p_dvd P hnotp hgt).1
          have hqdvd : P.q ∣
              evalLinearFormDiff kp.pk c₁ (enc P kp.sk m₁ ⟨m₁', m₂', r₁, r₂', r₃'⟩) := by
            rw [← hgq]; exact Nat.gcd_dvd_left _ _
          exact ((evalLinearFormDiff_q_dvd_iff P kp.pk c₁ _).mp hqdvd).symm
        exact (Finset.card_le_card hsub).trans
          (enc_linearForm_hit_card_le P k e₁ e₂ e₃ s hpf0 m₁ m₁' m₂' r₂' r₃'
            (evalLinearForm kp.pk c₁))
      have hge := succProb_ge_of_fail_card_le (fun r₁ ↦ f (eSplit ((m₁', m₂', r₂', r₃'), r₁)))
        hfail_card
      rw [Fintype.card_fin] at hge
      have hdiv := div_add_one_div_le P.q P.Δ P.q_pos P.Δ_pos
      linarith
  rw [hsame]
  linarith

/-- Concrete unlinkability advantage lower bound: for ANY distinct plaintexts `m₀ ≠ m₁` in `ℤ_p`,
`unlinkabilityAdvantage P m₀ m₁ unlinkabilityGuess ≥ 1 / 2 - (1 / q + 1 / Δ) / 2`. -/
theorem unlinkabilityGuess_advantage_ge (P : Params) {m₀ m₁ : ZMod P.p} (hne : m₀ ≠ m₁) :
    1 / 2 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) / 2 ≤
      (unlinkabilityAdvantage P m₀ m₁ unlinkabilityGuess : ℝ) := by
  unfold unlinkabilityAdvantage unlinkabilityGame
  rw [Game.coe_guessingAdvantage, keyGenPMF_eq, PMF.bind_map]
  have hsucc :
      1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) / 2 ≤
        (Game.succProbability
          ((PMF.uniformOfFintype (KeyRandomness P)).bind
            ((fun kp ↦ unlinkabilityKeyGame P kp m₀ m₁ unlinkabilityGuess) ∘ keyGen P)) : ℝ) := by
    apply succProb_bind_ge
    intro r
    simp only [Function.comp_apply]
    rw [keyGen_eq]
    exact unlinkabilityGuess_key_succProb_ge P r.k _ _ _ r.scalarNoise hne
  have habs := le_abs_self ((Game.succProbability
    ((PMF.uniformOfFintype (KeyRandomness P)).bind
      ((fun kp ↦ unlinkabilityKeyGame P kp m₀ m₁ unlinkabilityGuess) ∘ keyGen P)) : ℝ) - 1 / 2)
  linarith

/-- **Unconditional Refutation of Corollary 1 (*Ciphertext Unlinkability*, `main.tex:478-484`)**:
for every `PrimeFamily` `F` and any family of distinct plaintext pairs `m₀ l ≠ m₁ l`, the
deterministic `ComputableInPolyTime` adversary `unlinkabilityGuess` achieves non-negligible
distinguishing advantage. -/
theorem refute_cor_unlinkability (F : PrimeFamily)
    (m₀ m₁ : ∀ l, ZMod (F.params l).p) (hne : ∀ l, m₀ l ≠ m₁ l) :
    ComputableInPolyTime
      (fun p : PublicKey × Ciphertext × Ciphertext ↦ unlinkabilityGuess p.1 p.2.1 p.2.2)
      (encPair encPublicKey (encPair encCiphertext encCiphertext)) encBool ∧
    ¬ Negligible (fun l ↦
      unlinkabilityAdvantage (F.params l) (m₀ l) (m₁ l) unlinkabilityGuess) := by
  refine ⟨computableInPolyTime_unlinkabilityGuess, ?_⟩
  apply not_negligible_of_eventually_ge_const (c := (1 / 4 : ℝ≥0)) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 3] with l hl
  change (1 / 4 : ℝ) ≤ (unlinkabilityAdvantage (F.params l) (m₀ l) (m₁ l) unlinkabilityGuess : ℝ)
  have hge := unlinkabilityGuess_advantage_ge (F.params l) (hne l)
  have hq : (4 : ℝ) ≤ ((F.params l).q : ℝ) := by
    have h1 : 2 ^ 2 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast le_trans h1 (F.q_ge l (by omega))
  have hΔ : (8 : ℝ) ≤ ((F.params l).Δ : ℝ) := by
    have h1 : 2 ^ 3 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    exact_mod_cast le_trans h1 (F.Δ_ge l)
  have hq_inv : 1 / ((F.params l).q : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hq
  have hΔ_inv : 1 / ((F.params l).Δ : ℝ) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) hΔ
  linarith

/-! ### Unconditional Refutation of Proposition 1: Position Key Recovery (`main.tex:493-499`) -/

/-- Modulus-recovery success probability over `keyGenPMF P`:
`Pr[recoverModulus kp.pk = P.p] ≥ 1 - (1 / q + 1 / Δ)`. -/
theorem recoverModulus_prob_ge (P : Params) :
    1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) ≤
      (Game.succProbability
        ((keyGenPMF P).map fun kp ↦ decide (recoverModulus kp.pk = P.p)) : ℝ) := by
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  have _ := P.nonemptyFinΔ
  rw [keyGenPMF_eq, PMF.map_comp]
  -- Split `KeyRandomness P` into (everything except `rt₁`) × `rt₁`.
  let RestType :=
    ((ZMod P.p)ˣ × Fin P.Δ × Fin P.Δ × Fin P.Δ) ×
    ((ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ) ×
    (Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ)
  let eSplit : RestType × Fin P.Δ ≃ KeyRandomness P :=
    { toFun := fun ⟨⟨⟨k, e₁, e₂, e₃⟩, ⟨a₁, a₂, a₃, b₁, b₂, b₃⟩,
          ⟨rk₁, rk₂, rk₃, rt₂, rt₃, rt₄, rt₅, rt₆⟩⟩, rt₁⟩ ↦
        ⟨k, e₁, e₂, e₃, ⟨a₁, a₂, a₃, b₁, b₂, b₃, rk₁, rk₂, rk₃, rt₁, rt₂, rt₃, rt₄, rt₅, rt₆⟩⟩
      invFun := fun r ↦
        (((r.k, r.e₁, r.e₂, r.e₃),
          (r.scalarNoise.a₁, r.scalarNoise.a₂, r.scalarNoise.a₃,
           r.scalarNoise.b₁, r.scalarNoise.b₂, r.scalarNoise.b₃),
          (r.scalarNoise.rk₁, r.scalarNoise.rk₂, r.scalarNoise.rk₃,
           r.scalarNoise.rt₂, r.scalarNoise.rt₃, r.scalarNoise.rt₄,
           r.scalarNoise.rt₅, r.scalarNoise.rt₆)), r.scalarNoise.rt₁)
      left_inv := fun ⟨⟨⟨_, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun r ↦ by cases r with | mk _ _ _ _ s => cases s; rfl }
  let f : KeyRandomness P → Bool := fun r ↦ decide (recoverModulus (keyGen P r).pk = P.p)
  have hrew :
      (PMF.uniformOfFintype (KeyRandomness P)).map f =
        (PMF.uniformOfFintype RestType).bind fun rest ↦
          (PMF.uniformOfFintype (Fin P.Δ)).map fun rt₁ ↦ f (eSplit (rest, rt₁)) := by
    rw [← PMF.uniformOfFintype_map_equiv eSplit, PMF.map_comp]
    exact (PMF.uniformOfFintype_bind_map (fun rest rt₁ ↦ f (eSplit (rest, rt₁)))).symm
  change 1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) ≤
    (Game.succProbability ((PMF.uniformOfFintype (KeyRandomness P)).map f) : ℝ)
  rw [hrew]
  apply succProb_bind_ge
  rintro ⟨⟨k, e₁, e₂, e₃⟩, ⟨a₁, a₂, a₃, b₁, b₂, b₃⟩, ⟨rk₁, rk₂, rk₃, rt₂, rt₃, rt₄, rt₅, rt₆⟩⟩
  let mkR : Fin P.Δ → KeyRandomness P := fun rt₁ ↦
    eSplit (((k, e₁, e₂, e₃), (a₁, a₂, a₃, b₁, b₂, b₃),
      (rk₁, rk₂, rk₃, rt₂, rt₃, rt₄, rt₅, rt₆)), rt₁)
  -- Pick a reference `rt₁₀ = ⟨0, P.Δ_pos⟩` to read the `rt₁`-independent `t₂, t₃, t₄, t₅, t₆`.
  let r0 := mkR ⟨0, P.Δ_pos⟩
  let pk0 := (keyGen P r0).pk
  have hsame_fields : ∀ rt₁ : Fin P.Δ,
      let pk := (keyGen P (mkR rt₁)).pk
      pk.n = P.n ∧ pk.t₂ = pk0.t₂ ∧ pk.t₃ = pk0.t₃ ∧ pk.t₄ = pk0.t₄ ∧
        pk.t₅ = pk0.t₅ ∧ pk.t₆ = pk0.t₆ := by
    intro rt₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keyGen_eq, keyGenOfExponents_pk_n]
    · simp only [pk0, r0, mkR, eSplit, Equiv.coe_fn_mk, keyGen_eq, keyGenOfExponents_t₂_eq]
    · simp only [pk0, r0, mkR, eSplit, Equiv.coe_fn_mk, keyGen_eq, keyGenOfExponents_t₃_eq]
    · simp only [pk0, r0, mkR, eSplit, Equiv.coe_fn_mk, keyGen_eq, keyGenOfExponents_t₄_eq,
        scalarB4_eq]
    · simp only [pk0, r0, mkR, eSplit, Equiv.coe_fn_mk, keyGen_eq, keyGenOfExponents_t₅_eq,
        scalarB5_eq]
    · simp only [pk0, r0, mkR, eSplit, Equiv.coe_fn_mk, keyGen_eq, keyGenOfExponents_t₆_eq,
        scalarB6_eq]
  -- Case split on whether `Nat.Coprime (pk0.t₂ * pk0.t₃) P.q`.
  by_cases hcop23 : Nat.Coprime (pk0.t₂ * pk0.t₃) P.q
  · -- `t₂ * t₃ * p` is coprime to `q`; varying `rt₁` hits `t₁ t₂ t₃ ≡ t₄ t₅ t₆ (mod q)` at most
    -- `Δ / q + 1` times.
    have hcoeff_cop : Nat.Coprime (P.p * (pk0.t₂ * pk0.t₃)) P.q :=
      P.coprime_pq.mul_left hcop23
    have hmodq : ∀ x : ℕ, ((x % P.n : ℕ) : ZMod P.q) = (x : ZMod P.q) := fun x ↦
      (ZMod.natCast_eq_natCast_iff _ _ P.q).mpr ((Nat.mod_modEq x P.n).of_dvd P.q_dvd_n)
    let t1Base : ℕ :=
      ((b₁ * k ^ ((P.sampleRange e₂ : ℤ) - 2 * (P.sampleRange e₁ : ℤ)) : (ZMod P.p)ˣ) :
        ZMod P.p).val
    let rhs : ℕ := (pk0.t₄ * pk0.t₅ % P.n) * pk0.t₆ % P.n
    let base : ℕ := t1Base * (pk0.t₂ * pk0.t₃) + (P.q - rhs % P.q)
    have hfail_card :
        ((Finset.univ : Finset (Fin P.Δ)).filter (fun rt₁ ↦ f (mkR rt₁) = false)).card ≤
          P.Δ / P.q + 1 := by
      have hsub :
          (Finset.univ : Finset (Fin P.Δ)).filter (fun rt₁ ↦ f (mkR rt₁) = false) ⊆
          (Finset.univ : Finset (Fin P.Δ)).filter (fun rt₁ ↦
            P.q ∣ base + (P.p * (pk0.t₂ * pk0.t₃)) * (P.R₁ + rt₁.val)) := by
        intro rt₁ hrt₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hrt₁ ⊢
        have hne : recoverModulus (keyGen P (mkR rt₁)).pk ≠ P.p := by
          intro heq; simp [heq] at hrt₁
        have hnot_ok : ¬ (0 < findPublicFactor (keyGen P (mkR rt₁)).pk ∨
            ¬ P.q ∣ (let pk := (keyGen P (mkR rt₁)).pk
                     let u := (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n
                     let v := (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n
                     if v ≤ u then u - v else v - u)) := by
          intro hok
          rw [keyGen_eq] at hne hok
          exact hne (recoverModulus_eq_p_of_not_q_dvd P _ _ _ _ _ hok)
        push Not at hnot_ok
        have hqdvd := hnot_ok.2
        obtain ⟨hn, ht2, ht3, ht4, ht5, ht6⟩ := hsame_fields rt₁
        rw [← ZMod.natCast_eq_zero_iff] at hqdvd ⊢
        have huv :
            ((((keyGen P (mkR rt₁)).pk.t₁ * pk0.t₂ % P.n) * pk0.t₃ % P.n : ℕ) : ZMod P.q) =
              (rhs : ZMod P.q) := by
          dsimp only at hqdvd
          rw [hn, ht2, ht3, ht4, ht5, ht6] at hqdvd
          split_ifs at hqdvd with hle
          · rw [Nat.cast_sub hle, sub_eq_zero] at hqdvd
            exact hqdvd
          · rw [Nat.cast_sub (le_of_not_ge hle), sub_eq_zero] at hqdvd
            exact hqdvd.symm
        have ht1_eq : (keyGen P (mkR rt₁)).pk.t₁ = (t1Base + P.sampleRange rt₁ * P.p) % P.n := by
          rw [keyGen_eq, keyGenOfExponents_t₁_eq, maskModN_eq]
          rfl
        have hq_sub : ((P.q - rhs % P.q : ℕ) : ZMod P.q) = -(rhs : ZMod P.q) := by
          have hle : rhs % P.q ≤ P.q := le_of_lt (Nat.mod_lt rhs P.q_pos)
          rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
        have hlhs :
            ((base + (P.p * (pk0.t₂ * pk0.t₃)) * (P.R₁ + rt₁.val) : ℕ) : ZMod P.q) =
              ((((keyGen P (mkR rt₁)).pk.t₁ * pk0.t₂ % P.n) * pk0.t₃ % P.n : ℕ) : ZMod P.q) -
                (rhs : ZMod P.q) := by
          rw [ht1_eq]
          simp only [hmodq, base, P.sampleRange_eq, Nat.cast_add, Nat.cast_mul, hq_sub]
          ring
        rw [hlhs, huv, sub_self]
      exact (Finset.card_le_card hsub).trans
        (card_affine_mod_eq_zero_le P.q P.R₁ P.Δ base (P.p * (pk0.t₂ * pk0.t₃)) P.q_pos hcoeff_cop)
    have hge := succProb_ge_of_fail_card_le (fun rt₁ ↦ f (mkR rt₁)) hfail_card
    rw [Fintype.card_fin] at hge
    have hdiv := div_add_one_div_le P.q P.Δ P.q_pos P.Δ_pos
    linarith
  · -- Either `q ∣ t₂` or `q ∣ t₃`, so `findPublicFactor > 0` for EVERY `rt₁` (probability `1`).
    rw [succProb_uniformOfFintype_map_eq_one]
    · have hpos : 0 ≤ 1 / (P.q : ℝ) + 1 / (P.Δ : ℝ) := by positivity
      linarith
    · intro rt₁
      simp only [f]
      obtain ⟨_, ht2, ht3, _, _, _⟩ := hsame_fields rt₁
      have hpf_pos : 0 < findPublicFactor (keyGen P (mkR rt₁)).pk := by
        have hspec := findPublicFactor_spec P (mkR rt₁).k (P.sampleRange (mkR rt₁).e₁ : ℤ)
          (P.sampleRange (mkR rt₁).e₂ : ℤ) (P.sampleRange (mkR rt₁).e₃ : ℤ) (mkR rt₁).scalarNoise
        rw [← keyGen_eq] at hspec
        rcases hspec with ⟨hpos, _⟩ | ⟨_, _, hc2, hc3, _⟩
        · exact hpos
        · rw [ht2] at hc2
          rw [ht3] at hc3
          exact absurd (hc2.mul_left hc3) hcop23
      have hrec : recoverModulus (keyGen P (mkR rt₁)).pk = P.p := by
        rw [keyGen_eq]
        exact recoverModulus_eq_p_of_not_q_dvd P _ _ _ _ _ (Or.inl (by rwa [← keyGen_eq]))
      exact decide_eq_true hrec

/-- **Position-key recovery probability lower bound**: `recoverPositionKeys` recovers the exact
secret tuple `(P.p, k₁ mod p, k₂ mod p, k₃ mod p)` from `pk` alone with probability at least
`1 - (1 / q + 1 / Δ)`. -/
theorem recoverPositionKeys_prob_ge (P : Params) :
    1 - (1 / (P.q : ℝ) + 1 / (P.Δ : ℝ)) ≤
      (Game.succProbability
        ((keyGenPMF P).map fun kp ↦
          decide (recoverPositionKeys kp.pk =
            (P.p, kp.sk.k₁ % P.p, kp.sk.k₂ % P.p, kp.sk.k₃ % P.p))) : ℝ) := by
  have h1 := recoverModulus_prob_ge P
  have hmono :
      (Game.succProbability
        ((keyGenPMF P).map fun kp ↦ decide (recoverModulus kp.pk = P.p)) : ℝ) ≤
      (Game.succProbability
        ((keyGenPMF P).map fun kp ↦
          decide (recoverPositionKeys kp.pk =
            (P.p, kp.sk.k₁ % P.p, kp.sk.k₂ % P.p, kp.sk.k₃ % P.p))) : ℝ) := by
    rw [keyGenPMF_eq, PMF.map_comp, PMF.map_comp, succProb_uniformOfFintype_map,
      succProb_uniformOfFintype_map]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        decide_eq_true_eq] at hr ⊢
      rw [keyGen_eq] at hr ⊢
      exact recoverPositionKeys_eq_of_modulus P _ _ _ _ _ hr
  exact h1.trans hmono

/-- **Unconditional Refutation of Proposition 1 (*Hardness of Position Key Recovery*,
`main.tex:493-499`)**: `recoverPositionKeys` is a deterministic `ComputableInPolyTime` algorithm
taking only the public key `pk` that recovers `(p, k₁ mod p, k₂ mod p, k₃ mod p)` with
overwhelming (non-negligible, `→ 1`) probability on every `PrimeFamily`, without solving DLA or
factoring. -/
theorem refute_prop_key_recovery (F : PrimeFamily) :
    ComputableInPolyTime recoverPositionKeys encPublicKey encNat4 ∧
    (∀ l, 3 ≤ l →
      (5 / 8 : ℝ) ≤
        (Game.succProbability
          ((keyGenPMF (F.params l)).map fun kp ↦
            decide (recoverPositionKeys kp.pk =
              ((F.params l).p, kp.sk.k₁ % (F.params l).p, kp.sk.k₂ % (F.params l).p,
                kp.sk.k₃ % (F.params l).p))) : ℝ)) ∧
    ¬ Negligible (fun l ↦
      Game.succProbability
        ((keyGenPMF (F.params l)).map fun kp ↦
          decide (recoverPositionKeys kp.pk =
            ((F.params l).p, kp.sk.k₁ % (F.params l).p, kp.sk.k₂ % (F.params l).p,
              kp.sk.k₃ % (F.params l).p)))) := by
  have hge58 : ∀ l, 3 ≤ l →
      (5 / 8 : ℝ) ≤
        (Game.succProbability
          ((keyGenPMF (F.params l)).map fun kp ↦
            decide (recoverPositionKeys kp.pk =
              ((F.params l).p, kp.sk.k₁ % (F.params l).p, kp.sk.k₂ % (F.params l).p,
                kp.sk.k₃ % (F.params l).p))) : ℝ) := by
    intro l hl
    have hge := recoverPositionKeys_prob_ge (F.params l)
    have hq : (4 : ℝ) ≤ ((F.params l).q : ℝ) := by
      have h1 : 2 ^ 2 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast le_trans h1 (F.q_ge l (by omega))
    have hΔ : (8 : ℝ) ≤ ((F.params l).Δ : ℝ) := by
      have h1 : 2 ^ 3 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      exact_mod_cast le_trans h1 (F.Δ_ge l)
    have hq_inv : 1 / ((F.params l).q : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hq
    have hΔ_inv : 1 / ((F.params l).Δ : ℝ) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) hΔ
    linarith
  refine ⟨computableInPolyTime_recoverPositionKeys, hge58, ?_⟩
  apply not_negligible_of_eventually_ge_const (c := (5 / 8 : ℝ≥0)) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 3] with l hl
  exact hge58 l hl

/-! ### Unconditional Refutation of Proposition 3: Dual-Binding Security (`main.tex:509-515`) -/

/-- `scalingForgery` preserves `HMul` **bit-for-bit identically modulo `n`** for ALL ciphertexts
`c, c'`, and therefore preserves exact homomorphic multiplication decryption. -/
theorem scalingForgery_preserves_hmul (pk : PublicKey) (hn : 0 < pk.n) (c c' : Ciphertext) :
    hmul (scalingForgery pk) c c' = hmul pk c c' := by
  have _ : NeZero pk.n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hfn, ht1, ht2, ht3, ht4, ht5, ht6, hd1, hd2, hd3⟩ := scalingForgery_fields pk
  have hmod_eq : ∀ a b : ℕ, (a : ZMod pk.n) = (b : ZMod pk.n) → a % pk.n = b % pk.n :=
    fun a b h ↦ (ZMod.natCast_eq_natCast_iff' a b pk.n).mp h
  ext
  · rw [hmul_c₁, hmul_c₁, hfn, ht3, ht6, hd1]
    apply hmod_eq
    simp only [Nat.cast_mul, Nat.cast_add, negMod_cast_zmod_n pk.n _ hn]
    ring
  · rw [hmul_c₂, hmul_c₂, hfn, ht1, ht5, hd2]
    apply hmod_eq
    simp only [Nat.cast_mul, Nat.cast_add, negMod_cast_zmod_n pk.n _ hn]
    ring
  · rw [hmul_c₃, hmul_c₃, hfn, ht2, ht4, hd3]
    apply hmod_eq
    simp only [Nat.cast_mul, Nat.cast_add, negMod_cast_zmod_n pk.n _ hn]
    ring

/-- **Probability-1 Refutation of Proposition 3 (*Dual-Binding Security*, `main.tex:509-515`)**:
for every odd prime `p` (`p ≠ 2`) and EVERY generated key pair `kp`, the deterministic
`ComputableInPolyTime` forgery `scalingForgery kp.pk` produces regulators strictly distinct from
`kp.pk` **even modulo `p`** (every `tᵢ* ≢ tᵢ (mod p)` and `dⱼ* ≢ dⱼ (mod p)`), yet produces exact
homomorphic multiplication decryption for ALL ciphertexts `c, c'` without solving DLA. -/
theorem refute_prop_dual_binding_scaling (P : Params) (hp_odd : P.p ≠ 2) (k : (ZMod P.p)ˣ)
    (e₁ e₂ e₃ : ℤ) (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    let pk' := scalingForgery kp.pk
    ComputableInPolyTime scalingForgery encPublicKey encPublicKey ∧
    ((pk'.t₁ : ZMod P.p) ≠ (kp.pk.t₁ : ZMod P.p) ∧
     (pk'.d₁ : ZMod P.p) ≠ (kp.pk.d₁ : ZMod P.p) ∧
     (pk'.t₂ : ZMod P.p) ≠ (kp.pk.t₂ : ZMod P.p) ∧
     (pk'.d₂ : ZMod P.p) ≠ (kp.pk.d₂ : ZMod P.p) ∧
     (pk'.t₃ : ZMod P.p) ≠ (kp.pk.t₃ : ZMod P.p) ∧
     (pk'.d₃ : ZMod P.p) ≠ (kp.pk.d₃ : ZMod P.p)) ∧
    (∀ c c' : Ciphertext, dec P kp.sk (hmul pk' c c') = dec P kp.sk c * dec P kp.sk c') := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  intro kp pk'
  obtain ⟨ht1, ht2, ht3, _, _, _, hd1, hd2, hd3⟩ := pk_components_not_dvd_p P k e₁ e₂ e₃ s
  obtain ⟨hfn, hft1, hft2, hft3, _, _, _, hfd1, hfd2, hfd3⟩ := scalingForgery_fields kp.pk
  have hn : kp.pk.n = P.n := keyGenOfExponents_pk_n P k e₁ e₂ e₃ s
  have h2ne : (2 : ZMod P.p) ≠ 0 := by
    intro h2
    have hd : P.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P.p).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2'
    · exact P.p_prime.ne_one h1
    · exact hp_odd h2'
  have hneg_ne : ∀ x : ℕ, ¬ P.p ∣ x → ((negMod P.n x : ℕ) : ZMod P.p) ≠ (x : ZMod P.p) := by
    intro x hx heq
    rw [negMod_cast_zmod_p P x] at heq
    have h2x : (2 : ZMod P.p) * (x : ZMod P.p) = 0 := by linear_combination -heq
    have hx0 : (x : ZMod P.p) = 0 := (mul_eq_zero.mp h2x).resolve_left h2ne
    exact hx ((ZMod.natCast_eq_zero_iff x P.p).mp hx0)
  refine ⟨computableInPolyTime_scalingForgery, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hft1, hn]; exact hneg_ne _ ht1
  · rw [hfd1, hn]; exact hneg_ne _ hd1
  · rw [hft2, hn]; exact hneg_ne _ ht2
  · rw [hfd2, hn]; exact hneg_ne _ hd2
  · rw [hft3, hn]; exact hneg_ne _ ht3
  · rw [hfd3, hn]; exact hneg_ne _ hd3
  · intro c c'
    rw [scalingForgery_preserves_hmul kp.pk (hn.symm ▸ P.n_pos) c c']
    exact dec_hmul P k e₁ e₂ e₃ s c c'

/-- **Single-Pair Mod-`n` Refutation of Proposition 3 (`main.tex:509-515`)**: whenever
`recoverModulus kp.pk = P.p` (which holds with probability `≥ 1 - (1 / q + 1 / Δ)` by
`recoverModulus_prob_ge`), `singlePairForgery kp.pk` alters ONLY the single pair `(t₁, d₁)` in
`ℤ_n²` (strictly distinct modulo `n`), leaves all other regulators identical, and preserves exact
homomorphic multiplication decryption for ALL ciphertexts `c, c'`. -/
theorem refute_prop_dual_binding_single_pair (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P)
    (hrec : recoverModulus (keyGenOfExponents P k e₁ e₂ e₃ s).pk = P.p) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    let pk' := singlePairForgery kp.pk
    ComputableInPolyTime singlePairForgery encPublicKey encPublicKey ∧
    pk'.t₁ ≠ kp.pk.t₁ ∧ pk'.d₁ ≠ kp.pk.d₁ ∧
    (pk'.t₂ = kp.pk.t₂ ∧ pk'.t₃ = kp.pk.t₃ ∧ pk'.t₄ = kp.pk.t₄ ∧ pk'.t₅ = kp.pk.t₅ ∧
     pk'.t₆ = kp.pk.t₆ ∧ pk'.d₂ = kp.pk.d₂ ∧ pk'.d₃ = kp.pk.d₃) ∧
    (∀ c c' : Ciphertext, dec P kp.sk (hmul pk' c c') = dec P kp.sk c * dec P kp.sk c') := by
  intro kp pk'
  obtain ⟨hfn, hft1, hft2, hft3, hft4, hft5, hft6, hfd1, hfd2, hfd3⟩ :=
    singlePairForgery_fields kp.pk
  have hn : kp.pk.n = P.n := keyGenOfExponents_pk_n P k e₁ e₂ e₃ s
  have hadd_ne : ∀ x : ℕ, x < P.n → (x + P.p) % P.n ≠ x := by
    intro x hx heq
    have hlt := P.p_lt_n
    have hpos := P.p_pos
    by_cases hsum : x + P.p < P.n
    · rw [Nat.mod_eq_of_lt hsum] at heq; omega
    · have hsub : x + P.p - P.n < P.n := by omega
      have hmod : (x + P.p) % P.n = x + P.p - P.n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      rw [hmod] at heq
      omega
  have ht1_lt : kp.pk.t₁ < P.n := by
    rw [keyGenOfExponents_t₁_eq]
    exact maskModN_lt_n P _ s.rt₁
  have hd1_lt : kp.pk.d₁ < P.n :=
    lt_trans (keyGenOfExponents_d₁_lt_p P k e₁ e₂ e₃ s) P.p_lt_n
  refine ⟨computableInPolyTime_singlePairForgery, ?_, ?_,
    ⟨hft2, hft3, hft4, hft5, hft6, hfd2, hfd3⟩, ?_⟩
  · rw [hft1, hn, hrec]; exact hadd_ne kp.pk.t₁ ht1_lt
  · rw [hfd1, hn, hrec]; exact hadd_ne kp.pk.d₁ hd1_lt
  · intro c c'
    have hmod_same :
        ((hmul pk' c c').c₁ : ZMod P.p) = ((hmul kp.pk c c').c₁ : ZMod P.p) ∧
        ((hmul pk' c c').c₂ : ZMod P.p) = ((hmul kp.pk c c').c₂ : ZMod P.p) ∧
        ((hmul pk' c c').c₃ : ZMod P.p) = ((hmul kp.pk c c').c₃ : ZMod P.p) := by
      have ht1_p : (pk'.t₁ : ZMod P.p) = (kp.pk.t₁ : ZMod P.p) := by
        rw [hft1, hn, hrec, natCast_mod_n_eq_zmod_p, Nat.cast_add, ZMod.natCast_self, add_zero]
      have hd1_p : (pk'.d₁ : ZMod P.p) = (kp.pk.d₁ : ZMod P.p) := by
        rw [hfd1, hn, hrec, natCast_mod_n_eq_zmod_p, Nat.cast_add, ZMod.natCast_self, add_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hmul_c₁, hmul_c₁, hfn, hn, hft3, hft6, natCast_mod_n_eq_zmod_p,
          natCast_mod_n_eq_zmod_p]
        simp only [Nat.cast_mul, Nat.cast_add, hd1_p]
      · rw [hmul_c₂, hmul_c₂, hfn, hn, hft5, hfd2, natCast_mod_n_eq_zmod_p,
          natCast_mod_n_eq_zmod_p]
        simp only [Nat.cast_mul, Nat.cast_add, ht1_p]
      · rw [hmul_c₃, hmul_c₃, hfn, hn, hft2, hft4, hfd3]
    rw [dec_eq_sum P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s),
      hmod_same.1, hmod_same.2.1, hmod_same.2.2,
      ← dec_eq_sum P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s)]
    exact dec_hmul P k e₁ e₂ e₃ s c c'

/-- Algebraic boundary remark for Proposition 3: if only `(t₃, d₁)` are modified while the partner
regulator `t₆` (and all other regulators) are held fixed modulo `p`, then preserving exact `HMul`
decryption on all ciphertexts forces `d₁* ≡ d₁ (mod p)` and `t₃* ≡ t₃ (mod p)` algebraically (not
by DLA). -/
theorem fixed_partner_uniqueness_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (t₃' d₁' : ℕ)
    (hcorr : ∀ c c' : Ciphertext,
      let kp := keyGenOfExponents P k e₁ e₂ e₃ s
      dec P kp.sk (hmul { kp.pk with t₃ := t₃', d₁ := d₁' } c c') =
        dec P kp.sk c * dec P kp.sk c') :
    let pk := (keyGenOfExponents P k e₁ e₂ e₃ s).pk
    (d₁' : ZMod P.p) = (pk.d₁ : ZMod P.p) ∧ (t₃' : ZMod P.p) = (pk.t₃ : ZMod P.p) := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  set kp := keyGenOfExponents P k e₁ e₂ e₃ s
  have hn : kp.pk.n = P.n := keyGenOfExponents_pk_n P k e₁ e₂ e₃ s
  have hp : kp.sk.p = P.p := keyGenOfExponents_sk_p P k e₁ e₂ e₃ s
  obtain ⟨_, _, _, _, _, ht6, _, _, _⟩ := pk_components_not_dvd_p P k e₁ e₂ e₃ s
  have hk1_ne : (kp.sk.k₁Inv : ZMod P.p) ≠ 0 := by
    intro h0
    have h1 := keyGenOfExponents_k₁_mul_k₁Inv P k e₁ e₂ e₃ s
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have ht6_ne : (kp.pk.t₆ : ZMod P.p) ≠ 0 := fun hz ↦
    ht6 ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  -- Test pair 1: `c = (0, 1, 0)` and `c' = (0, 0, 1)` isolates `t₆ * d₁'`.
  have htest1 : (d₁' : ZMod P.p) = (kp.pk.d₁ : ZMod P.p) := by
    let c : Ciphertext := ⟨0, 1, 0⟩
    let c' : Ciphertext := ⟨0, 0, 1⟩
    have h1 := hcorr c c'
    have h2 := dec_hmul P k e₁ e₂ e₃ s c c'
    have heq : dec P kp.sk (hmul { kp.pk with t₃ := t₃', d₁ := d₁' } c c') =
        dec P kp.sk (hmul kp.pk c c') := h1.trans h2.symm
    rw [dec_eq_sum P kp.sk hp, dec_eq_sum P kp.sk hp] at heq
    simp only [hmul_c₁, hmul_c₂, hmul_c₃, c, c', hn, natCast_mod_n_eq_zmod_p, zero_mul, mul_zero,
      one_mul, add_zero, zero_add, Nat.cast_mul, Nat.cast_zero] at heq
    have hprod : ((kp.pk.t₆ : ZMod P.p) * (d₁' : ZMod P.p) -
        (kp.pk.t₆ : ZMod P.p) * (kp.pk.d₁ : ZMod P.p)) * (kp.sk.k₁Inv : ZMod P.p) = 0 := by
      linear_combination heq
    have hdiff := (mul_eq_zero.mp hprod).resolve_right hk1_ne
    have hfac : (kp.pk.t₆ : ZMod P.p) * ((d₁' : ZMod P.p) - (kp.pk.d₁ : ZMod P.p)) = 0 := by
      linear_combination hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ht6_ne)
  -- Test pair 2: `c = (0, 0, 1)` and `c' = (0, 0, 1)` isolates `t₃' * d₁'`.
  have htest2 : (t₃' : ZMod P.p) = (kp.pk.t₃ : ZMod P.p) := by
    let c : Ciphertext := ⟨0, 0, 1⟩
    have h1 := hcorr c c
    have h2 := dec_hmul P k e₁ e₂ e₃ s c c
    have heq : dec P kp.sk (hmul { kp.pk with t₃ := t₃', d₁ := d₁' } c c) =
        dec P kp.sk (hmul kp.pk c c) := h1.trans h2.symm
    rw [dec_eq_sum P kp.sk hp, dec_eq_sum P kp.sk hp] at heq
    simp only [hmul_c₁, hmul_c₂, hmul_c₃, c, hn, natCast_mod_n_eq_zmod_p, zero_mul, mul_zero,
      one_mul, add_zero, Nat.cast_mul, Nat.cast_zero, htest1] at heq
    obtain ⟨_, _, _, _, _, _, hd1, _, _⟩ := pk_components_not_dvd_p P k e₁ e₂ e₃ s
    have hd1_ne : (kp.pk.d₁ : ZMod P.p) ≠ 0 := fun hz ↦
      hd1 ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hprod : ((t₃' : ZMod P.p) - (kp.pk.t₃ : ZMod P.p)) *
        ((kp.pk.d₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p)) = 0 := by
      linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hd1_ne hk1_ne))
  exact ⟨htest1, htest2⟩

/-! ### Proof of Corollary 2: The Scheme is NOT IND-CCA2 Secure (`main.tex:526-532`) -/

/-- IND-CCA2 decryption oracle: returns `none` if queried on the challenge ciphertext `c*`, and
`some (decNat sk c)` for every `c ≠ c*`. -/
def cca2DecOracle (sk : SecretKey) (cStar c : Ciphertext) : Option ℕ :=
  if c = cStar then none else some (decNat sk c)

/-- Adding a fresh encryption of `0` via `HAdd` ALWAYS produces a ciphertext strictly distinct
from `c*` (`main.tex:531`): because `ρ.m₁ ∈ ℤ_p^*` and `p ∤ k₁`, the first component `c₀.c₁` is
nonzero modulo `p` (hence nonzero modulo `n`), so `(c*.c₁ + c₀.c₁) % n ≠ c*.c₁`. -/
theorem hadd_enc_zero_ne (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c : Ciphertext) (ρ : EncRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    hadd P.n c (enc P kp.sk 0 ρ) ≠ c := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  intro kp heq
  have hc1 : (hadd P.n c (enc P kp.sk 0 ρ)).c₁ = c.c₁ := congrArg Ciphertext.c₁ heq
  rw [hadd_c₁] at hc1
  have hcast : (((c.c₁ + (enc P kp.sk 0 ρ).c₁) % P.n : ℕ) : ZMod P.p) = (c.c₁ : ZMod P.p) := by
    rw [hc1]
  rw [natCast_mod_n_eq_zmod_p, Nat.cast_add, enc_c₁_mod_p, keyGenOfExponents_k₁_mod_p] at hcast
  have hzero : (ρ.m₁ : ZMod P.p) * ((s.a₁ * k ^ e₁ : (ZMod P.p)ˣ) : ZMod P.p) = 0 := by
    linear_combination hcast
  exact mul_ne_zero (zmod_unit_ne_zero P ρ.m₁) (zmod_unit_ne_zero P (s.a₁ * k ^ e₁)) hzero

/-- IND-CCA2 experiment for the paper's malleability adversary (`main.tex:530-532`): on challenge
`c* ← Enc(sk, b)` (for `(m₀, m₁) = (0, 1)`), the adversary obtains `c₀ ← Enc(sk, 0)` from the
encryption oracle, computes `c** = HAdd(c*, c₀)`, queries `cca2DecOracle sk c* c**`, and outputs
`decide (0 < m)` on `some m` (or `false` on `none`). -/
noncomputable def indCca2MalleabilityGame (P : Params) : Game :=
  (keyGenPMF P).bind fun kp ↦
    (PMF.uniformOfFintype Bool).bind fun b ↦
      (encPMF P kp.sk (if b then 1 else 0)).bind fun cStar ↦
        (encPMF P kp.sk 0).map fun cZero ↦
          let cStarStar := hadd kp.pk.n cStar cZero
          let guess := match cca2DecOracle kp.sk cStar cStarStar with
            | some m => decide (0 < m)
            | none => false
          decide (guess = b)

/-- **Corollary 2 (*The Scheme is NOT IND-CCA Secure*, `main.tex:526-532`)**: the paper's
malleability adversary `c** = HAdd(c*, Enc(0))` wins the IND-CCA2 game with probability `1`
(advantage `1 / 2`) for every parameter choice `P`, hence achieves non-negligible advantage on
every `PrimeFamily`. -/
theorem cor_not_ind_cca2_prob_one (P : Params) :
    Game.succProbability (indCca2MalleabilityGame P) = 1 ∧
    Game.guessingAdvantage (indCca2MalleabilityGame P) = 1 / 2 := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  have _ : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  have h1 : (Game.succProbability (indCca2MalleabilityGame P) : ℝ) = 1 := by
    apply le_antisymm (by exact_mod_cast Game.succProbability_le_one _)
    unfold indCca2MalleabilityGame
    rw [keyGenPMF_eq, PMF.bind_map]
    apply succProb_bind_ge
    intro r
    simp only [Function.comp_apply]
    rw [keyGen_eq]
    set kp := keyGenOfExponents P r.k (P.sampleRange r.e₁ : ℤ) (P.sampleRange r.e₂ : ℤ)
      (P.sampleRange r.e₃ : ℤ) r.scalarNoise
    apply succProb_bind_ge
    intro b
    rw [encPMF_eq, PMF.bind_map]
    apply succProb_bind_ge
    intro ρStar
    simp only [Function.comp_apply]
    rw [encPMF_eq, PMF.map_comp]
    rw [succProb_uniformOfFintype_map_eq_one]
    intro ρZero
    have hpk_n : kp.pk.n = P.n := keyGenOfExponents_pk_n P r.k _ _ _ r.scalarNoise
    simp only [Function.comp_apply, hpk_n]
    have hne : hadd P.n (enc P kp.sk (if b then 1 else 0) ρStar) (enc P kp.sk 0 ρZero) ≠
        enc P kp.sk (if b then 1 else 0) ρStar :=
      hadd_enc_zero_ne P r.k _ _ _ r.scalarNoise _ ρZero
    unfold cca2DecOracle
    simp only [hne, ↓reduceIte]
    have hdec : dec P kp.sk
        (hadd P.n (enc P kp.sk (if b then 1 else 0) ρStar) (enc P kp.sk 0 ρZero)) =
        (if b then (1 : ℕ) else (0 : ℕ) : ZMod P.p) := by
      rw [dec_hadd P kp.sk (keyGenOfExponents_sk_p P r.k _ _ _ r.scalarNoise), dec_enc, dec_enc,
        add_zero]
      cases b <;> simp
    have hlt1 : decNat kp.sk
        (hadd P.n (enc P kp.sk (if b then 1 else 0) ρStar) (enc P kp.sk 0 ρZero)) < P.p := by
      have hp : kp.sk.p = P.p := keyGenOfExponents_sk_p P r.k _ _ _ r.scalarNoise
      have hlt' : decNat kp.sk
          (hadd P.n (enc P kp.sk (if b then 1 else 0) ρStar) (enc P kp.sk 0 ρZero)) < kp.sk.p :=
        decNat_lt_p kp.sk (by have := P.p_pos; omega) _
      omega
    have hlt2 : (if b then (1 : ℕ) else 0) < P.p := by
      cases b
      · exact P.p_pos
      · exact P.p_prime.one_lt
    have hnat : decNat kp.sk
        (hadd P.n (enc P kp.sk (if b then 1 else 0) ρStar) (enc P kp.sk 0 ρZero)) =
        if b then 1 else 0 := by
      have hcast : (decNat kp.sk
          (hadd P.n (enc P kp.sk (if b then 1 else 0) ρStar) (enc P kp.sk 0 ρZero)) : ZMod P.p) =
          ((if b then 1 else 0 : ℕ) : ZMod P.p) := by
        rw [← dec_eq_cast_decNat, hdec]
        cases b <;> simp
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ P.p).mp hcast
      rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    rw [hnat]
    cases b <;> simp
  have h1_nn : Game.succProbability (indCca2MalleabilityGame P) = 1 := by
    exact_mod_cast h1
  refine ⟨h1_nn, ?_⟩
  apply NNReal.eq
  rw [Game.coe_guessingAdvantage, h1]
  norm_num

/-- Asymptotic Corollary 2: the IND-CCA2 malleability advantage `1 / 2` is not negligible on any
`PrimeFamily`. -/
theorem cor_not_ind_cca2 (F : PrimeFamily) :
    ¬ Negligible (fun l ↦ Game.guessingAdvantage (indCca2MalleabilityGame (F.params l))) := by
  have heq : (fun l ↦ Game.guessingAdvantage (indCca2MalleabilityGame (F.params l))) =
      fun _ ↦ (1 / 2 : ℝ≥0) := by
    funext l
    exact (cor_not_ind_cca2_prob_one (F.params l)).2
  rw [heq]
  exact not_negligible_const (by norm_num)

end Papers.arxiv_2605_15774
