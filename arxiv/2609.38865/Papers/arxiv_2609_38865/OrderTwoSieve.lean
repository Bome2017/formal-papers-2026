module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_38865.BlockParameters
public import Papers.arxiv_2609_38865.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.ModularSumsets
import Papers.arxiv_2609_38865.ResidueAvoidance

/-!
# Order-Two Sieve Pairs, Interior Subintervals, and Tail-Collision Bounds

Supporting modular-arithmetic, interior-subinterval, block-structure, sieve lower bound, and
tail-collision upper bound lemmas for the order-two (`h = 2`, `p = 1`) residual window covering
and essential sumset isolation step of Shi-Qiang Chen's preprint `arXiv:2609.38865`, proved
under standard Lean axioms:

* **Modular residue avoidance and sieve pairs**: small nonzero shifts in `ZMod q`, existence of
  two-element sieve sets `H_i = {c_i, ρ_i}` and shifted sets `B_i = H_i - β_i ⊆ (ZMod q_i) \ {0}`,
  and order-two prime sequence lower bounds and pairwise coprimality.
* **Interior subintervals `K_d` and binary lifts**: defines `subintervalKd` inside
  `blockIntInterval 2 b ρ L d`, establishes uniform scale thresholds `L₀`, shows `n - a ∈ K_H`,
  and constructs prefix-residue-avoiding binary lifts `x + y = n` in `K_C × K_{O_0}`.
* **Block structure of `A₁ \ E_L`**: derives unique modulo-`q_j` isolation of `e_j` in `A₁`,
  block-union containment and `resRq` membership on `A₁ \ E_L`, and block-wise congruence and
  subset characterizations on `B_H`, `B_C`, and `B_{O_0}`.
* **Sieve lower bound and tail-collision bound**: tiles `J₁` by complete `Q`-blocks to bound
  `#(J₁ ∩ G)` from below by `(ζ / 8) * (T / q_j)`, and bounds `#(G \ G_0) + #(G \ G_0)^2` from
  above by `(ζ / 16) * (T / q_j)`.

## Main declarations

* `Papers.arxiv_2609_38865.intCast_add_ne_self_zmod`, `not_modEq_self_of_modEq_add`,
  `exists_sieve_pair_zmod`, `orderTwo_prime_facts`.
* `Papers.arxiv_2609_38865.subintervalKd`, `subintervalKd_def`,
  `subintervalKd_subset_blockIntInterval`, `orderTwo_scale_bounds`,
  `sub_mem_subintervalKd_blockH`, `exists_binary_lift_subintervalKd`.
* `Papers.arxiv_2609_38865.orderTwo_complement_structure`.
* `Papers.arxiv_2609_38865.sieve_window_lower_bound`, `tail_collision_upper_bound`.

## Source correspondence

Corresponds to the supporting constructions and estimates in the proof of
(`Chen20260930.tex`, lines 2847–3795).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset Pointwise

/-! ### 1. Residue Avoidance Sets, Modular Helpers, and Chinese Remainder Lifts -/

/-- Adding a nonzero integer `d` with `|d| < q` changes the residue class modulo `q`. -/
theorem intCast_add_ne_self_zmod {q : ℕ} {a d : ℤ} (hd0 : d ≠ 0) (hdq : d.natAbs < q) :
    ((a + d : ℤ) : ZMod q) ≠ (a : ZMod q) := by
  intro h
  rw [Int.cast_add, add_eq_left, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd0) hdq (Int.ofNat_dvd_left.mp h)

/-- An integer congruent to `a + d` modulo `q` with `0 < |d| < q` is not congruent to `a`
modulo `q`. -/
theorem not_modEq_self_of_modEq_add {q : ℕ} {x a d : ℤ}
    (hx : x ≡ a + d [ZMOD (q : ℤ)]) (hd0 : d ≠ 0) (hdq : d.natAbs < q) :
    ¬ (x ≡ a [ZMOD (q : ℤ)]) := by
  intro hxa
  have hcast : ((a + d : ℤ) : ZMod q) = (a : ZMod q) :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mpr (hx.symm.trans hxa)
  exact intCast_add_ne_self_zmod hd0 hdq hcast

/-- For any modulus `q > 6` and residue `c : ZMod q`, there exist `ρ₀, β₀ : ZMod q` such that
`H = {c, ρ₀}` and `B = {c - β₀, ρ₀ - β₀}` both have cardinality `2`, `0 ∉ B`, and
`β₀ + b ∈ H` for every `b ∈ B`. -/
theorem exists_sieve_pair_zmod {q : ℕ} (hq : 6 < q) (c : ZMod q) :
    ∃ ρ₀ β₀ : ZMod q,
      ρ₀ ≠ 0 ∧ ρ₀ ≠ c ∧ β₀ ≠ 0 ∧ β₀ ≠ c ∧ β₀ ≠ ρ₀ ∧
      let H : Finset (ZMod q) := {c, ρ₀}
      let B : Finset (ZMod q) := {c - β₀, ρ₀ - β₀}
      (0 : ZMod q) ∉ B ∧ #H = 2 ∧ #B = 2 ∧
      ∀ b ∈ B, β₀ + b ∈ H := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hcard_univ : #(Finset.univ : Finset (ZMod q)) = q := by rw [Finset.card_univ, ZMod.card]
  let S₁ : Finset (ZMod q) := {0, c}
  have hS₁_le : #S₁ ≤ 2 := Finset.card_le_two
  have hne₁ : ((Finset.univ : Finset (ZMod q)) \ S₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hle : #(S₁ ∩ Finset.univ) ≤ #S₁ := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨ρ₀, hρ₀_mem⟩ := hne₁
  rw [Finset.mem_sdiff] at hρ₀_mem
  have hρ₀_0 : ρ₀ ≠ 0 := fun h ↦ hρ₀_mem.2 (by simp [S₁, h])
  have hρ₀_c : ρ₀ ≠ c := fun h ↦ hρ₀_mem.2 (by simp [S₁, h])
  let S₂ : Finset (ZMod q) := {0, c, ρ₀}
  have hS₂_le : #S₂ ≤ 3 := Finset.card_le_three
  have hne₂ : ((Finset.univ : Finset (ZMod q)) \ S₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hle : #(S₂ ∩ Finset.univ) ≤ #S₂ := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨β₀, hβ₀_mem⟩ := hne₂
  rw [Finset.mem_sdiff] at hβ₀_mem
  have hβ₀_0 : β₀ ≠ 0 := fun h ↦ hβ₀_mem.2 (by simp [S₂, h])
  have hβ₀_c : β₀ ≠ c := fun h ↦ hβ₀_mem.2 (by simp [S₂, h])
  have hβ₀_ρ : β₀ ≠ ρ₀ := fun h ↦ hβ₀_mem.2 (by simp [S₂, h])
  refine ⟨ρ₀, β₀, hρ₀_0, hρ₀_c, hβ₀_0, hβ₀_c, hβ₀_ρ, ?_⟩
  dsimp only
  have hcρ_ne : c ≠ ρ₀ := hρ₀_c.symm
  have hdiff_ne : c - β₀ ≠ ρ₀ - β₀ := fun h ↦ hcρ_ne (sub_left_inj.mp h)
  refine ⟨?_, Finset.card_pair hcρ_ne, Finset.card_pair hdiff_ne, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h0 | h0)
    · exact hβ₀_c (sub_eq_zero.mp h0.symm).symm
    · exact hβ₀_ρ (sub_eq_zero.mp h0.symm).symm
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · rw [add_sub_cancel]; exact Finset.mem_insert_self c {ρ₀}
    · rw [Finset.mem_singleton.mp hb', add_sub_cancel]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self ρ₀)

private lemma exists_crt_lift_singleton {k : ℕ} (hk1 : 1 ≤ k) {q : ℕ → ℕ}
    (hq2 : ∀ ν ∈ Finset.Icc 1 k, 2 ≤ q ν)
    (hcop : ∀ μ ∈ Finset.Icc 1 k, ∀ ν ∈ Finset.Icc 1 k, μ ≠ ν → Nat.Coprime (q μ) (q ν))
    (res : (ν : ℕ) → ZMod (q ν)) :
    ∃ z : ℤ, 0 ≤ z ∧ z < (primeProd q k : ℤ) ∧
      ∀ ν ∈ Finset.Icc 1 k, (z : ZMod (q ν)) = res ν := by
  classical
  let S : (ν : ℕ) → Fin 1 → Finset (ZMod (q ν)) := fun ν _ ↦ {res ν}
  have hcard : #(crtLiftSet k q (fun ν ↦ S ν 0)) = 1 := by
    rw [lem23_card hk1 (le_refl 1) hq2 hcop S 0]
    exact Finset.prod_eq_one fun ν _ ↦ Finset.card_singleton (res ν)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < #(crtLiftSet k q (fun ν ↦ S ν 0)))
  obtain ⟨hz0, hzq, hzs⟩ := mem_crtLiftSet.mp hz
  rw [← primeProd_def q k] at hzq
  exact ⟨z, hz0, hzq, fun ν hν ↦ Finset.mem_singleton.mp (hzs ν hν)⟩

private lemma modEq_primeProd_iff_forall {k : ℕ} {q : ℕ → ℕ}
    (hcop : ∀ μ ∈ Finset.Icc 1 k, ∀ ν ∈ Finset.Icc 1 k, μ ≠ ν → Nat.Coprime (q μ) (q ν))
    {x y : ℤ} :
    x ≡ y [ZMOD (primeProd q k : ℤ)] ↔
      ∀ ν ∈ Finset.Icc 1 k, x ≡ y [ZMOD (q ν : ℤ)] := by
  constructor
  · intro hxy ν hν
    obtain ⟨hν1, hνk⟩ := Finset.mem_Icc.mp hν
    exact hxy.of_dvd (Int.ofNat_dvd.mpr (dvd_primeProd q hν1 hνk))
  · intro hall
    rw [Int.modEq_iff_dvd, Int.ofNat_dvd_left, primeProd_def]
    have hdvd_each : ∀ ν ∈ Finset.Icc 1 k, q ν ∣ (y - x).natAbs := fun ν hν ↦
      Int.ofNat_dvd_left.mp (Int.modEq_iff_dvd.mp (hall ν hν))
    have hprod_dvd : ∀ s : Finset ℕ,
        (∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → Nat.Coprime (q μ) (q ν)) →
        (∀ ν ∈ s, q ν ∣ (y - x).natAbs) → (∏ ν ∈ s, q ν) ∣ (y - x).natAbs := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert μ s₀ hμ ih =>
        intro hc hd
        rw [Finset.prod_insert hμ]
        have hc_prod : Nat.Coprime (q μ) (∏ ν ∈ s₀, q ν) :=
          Nat.Coprime.prod_right fun ν hν ↦ hc μ (Finset.mem_insert_self μ s₀) ν
            (Finset.mem_insert_of_mem hν) (fun h ↦ hμ (h ▸ hν))
        exact hc_prod.mul_dvd_of_dvd_of_dvd (hd μ (Finset.mem_insert_self μ s₀))
          (ih (fun a ha b hb ↦ hc a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
            (fun ν hν ↦ hd ν (Finset.mem_insert_of_mem hν)))
    exact hprod_dvd (Finset.Icc 1 k) hcop hdvd_each

/-- Basic lower bounds, primality, and pairwise coprimality for an order-two prime growth
sequence under `FixedParamBounds`. -/
theorem orderTwo_prime_facts {b N : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ} {q : ℕ → ℕ}
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar)
    (hq : PrimeGrowthSeq 2 q₀ Cstar N q) :
    8000 < q₀ ∧
      (∀ i ∈ Finset.Icc 1 N, Nat.Prime (q i)) ∧
      (∀ i ∈ Finset.Icc 1 N, 8000 < q i) ∧
      (∀ μ ∈ Finset.Icc 1 N, ∀ ν ∈ Finset.Icc 1 N, μ ≠ ν → Nat.Coprime (q μ) (q ν)) := by
  have hq0_bound := hbounds.ten_mul_sq_shiftBase_lt_q0
  rw [shiftBase_def] at hq0_bound
  have hq0_8000 : (8000 : ℝ) < q₀ := by push_cast at hq0_bound; linarith
  have hq_iff := primeGrowthSeq_iff.mp hq
  refine ⟨hq0_8000, hq_iff.1, fun i hi ↦ ?_, fun μ hμ ν hν hμν ↦ ?_⟩
  · exact_mod_cast hq0_8000.trans (hq_iff.2.2.1 i hi)
  · exact (Nat.coprime_primes (hq_iff.1 μ hμ) (hq_iff.1 ν hν)).mpr (hq_iff.2.1 μ hμ ν hν hμν)

/-! ### 2. Order-Two Scale Threshold, Interior Subintervals `K_d`, and Binary Lift Helper -/

/-- Interior subinterval `K_d = [(α d - 2 ρ / 3) L, (α d + 2 ρ / 3) L] ∩ ℤ` inside the
order-two discrete block interval `B_d(L)`. -/
noncomputable def subintervalKd (b : ℕ) (ρ L : ℝ) (d : ℕ) : Finset ℤ :=
  intInterval ((blockAlpha 2 b * (d : ℝ) - 2 * ρ / 3) * L)
    ((blockAlpha 2 b * (d : ℝ) + 2 * ρ / 3) * L)

/-- Definitional unfolding of `subintervalKd`. -/
theorem subintervalKd_def (b : ℕ) (ρ L : ℝ) (d : ℕ) :
    subintervalKd b ρ L d =
      intInterval ((blockAlpha 2 b * (d : ℝ) - 2 * ρ / 3) * L)
        ((blockAlpha 2 b * (d : ℝ) + 2 * ρ / 3) * L) := by rfl

/-- Uniform scale threshold `L₀ > 0` ensuring `1 ≤ L`, `8 < ρ L`, `1 ≤ ⌊σ L^θ⌋₊`, and
`⌊σ L^θ⌋₊ ≤ σ L` for all `L ≥ L₀`. -/
theorem orderTwo_scale_bounds {b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hθ_lo : 1 / 2 < θ) (hθ_hi : θ ≤ 1)
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar) :
    ∃ L₀ > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ θ⌋₊
      1 ≤ L ∧ 8 < ρ * L ∧ 1 ≤ T ∧ (T : ℝ) ≤ σ * L := by
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hσ_pos : 0 < σ := hfb.2.2.2.2.1
  have hθ_pos : 0 < θ := by linarith
  let L₀ : ℝ := max (max 1 ((1 / σ) ^ (1 / θ))) (8 / ρ + 1)
  have hL₀_pos : 0 < L₀ :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_left _ _))
  refine ⟨L₀, hL₀_pos, fun L hL ↦ ?_⟩
  intro T
  have hL1 : 1 ≤ L := ((le_max_left 1 _).trans (le_max_left _ _)).trans hL
  have hL_pow : (1 / σ) ^ (1 / θ) ≤ L := ((le_max_right 1 _).trans (le_max_left _ _)).trans hL
  have hL_ρ : 8 / ρ + 1 ≤ L := (le_max_right _ _).trans hL
  have hρL : 8 < ρ * L := by
    have hlt : 8 / ρ < L := by linarith
    rwa [div_lt_iff₀ hρ_pos, mul_comm L ρ] at hlt
  have h1_le_σL : 1 ≤ σ * L ^ θ := by
    have hrpow := Real.rpow_le_rpow (by positivity) hL_pow hθ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at hrpow
    have hmul := (div_le_iff₀ hσ_pos).mp hrpow
    linarith
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by exact_mod_cast h1_le_σL)
  have hT_le : (T : ℝ) ≤ σ * L :=
    (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hL1 hθ_hi).trans_eq (Real.rpow_one L)) hσ_pos.le)
  exact ⟨hL1, hρL, hT_ge1, hT_le⟩

/-- The interior subinterval `subintervalKd b ρ L d` is contained in
`blockIntInterval 2 b ρ L d` whenever `0 ≤ ρ` and `0 ≤ L`. -/
theorem subintervalKd_subset_blockIntInterval {b : ℕ} {ρ L : ℝ}
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (d : ℕ) :
    subintervalKd b ρ L d ⊆ blockIntInterval 2 b ρ L d := by
  rw [subintervalKd_def, blockIntInterval_def]
  refine intInterval_subset_intInterval ?_ ?_ <;> nlinarith

/-- Translating any `n ∈ windowK ρ L` by a small nonnegative integer `a ≤ ρ T / 10` lands in
the interior `blockH` subinterval `subintervalKd b ρ L (blockH 2 b)`. -/
theorem sub_mem_subintervalKd_blockH {b : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ}
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar) (hL : 0 < L)
    {T a : ℕ} (hTL : (T : ℝ) ≤ σ * L) (ha : (a : ℝ) ≤ ρ * (T : ℝ) / 10)
    {n : ℤ} (hn : n ∈ windowK ρ L) :
    n - (a : ℤ) ∈ subintervalKd b ρ L (blockH 2 b) := by
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hρ_ub : ρ < blockOmega / (100 * (2 : ℝ) ^ 2 * ((2 - 1 : ℕ) : ℝ)) :=
    (lt_min_iff.mp hfb.2.2.1).2
  rw [blockOmega_def] at hρ_ub
  have hρ_lt1 : ρ < 1 := by norm_num at hρ_ub; linarith
  have hσ_lt : σ < paramEps ρ / (100 * (2 : ℝ)) := hfb.2.2.2.2.2.1
  rw [paramEps_def] at hσ_lt
  have hσ_lt1 : σ < 1 := by linarith
  have ha_le : (a : ℝ) ≤ ρ * L / 10 := by
    have hTL1 : (T : ℝ) ≤ L := hTL.trans (by nlinarith)
    exact ha.trans (by nlinarith)
  have hαH : blockAlpha 2 b * (blockH 2 b : ℝ) = blockOmega := by
    simpa using blockAlpha_mul_blockH (b := b) (by decide : 2 ≤ 2)
  obtain ⟨hn_lo, hn_hi⟩ := mem_windowK.mp hn
  rw [paramEps_def] at hn_lo hn_hi
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  rw [subintervalKd_def, mem_intInterval, hαH, Int.cast_sub, Int.cast_natCast]
  exact ⟨by linarith, by linarith⟩

private lemma card_inter_subintervalKd_ge {b k : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ} {q : ℕ → ℕ}
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar) (hL : 0 < L) (hρL : 8 < ρ * L)
    {T : ℕ} (hTL : (T : ℝ) ≤ σ * L) (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ))
    {n : ℤ} (hn : n ∈ windowK ρ L) :
    3 * primeProd q k + 1 ≤
      #(Finset.Icc ⌈(blockAlpha 2 b * (blockC 2 b : ℝ) - 2 * ρ / 3) * L⌉
          ⌊(blockAlpha 2 b * (blockC 2 b : ℝ) + 2 * ρ / 3) * L⌋ ∩
        (({n} : Finset ℤ) -
          Finset.Icc ⌈(blockAlpha 2 b * (blockO 2 b 0 : ℝ) - 2 * ρ / 3) * L⌉
            ⌊(blockAlpha 2 b * (blockO 2 b 0 : ℝ) + 2 * ρ / 3) * L⌋)) := by
  have hαCO : blockAlpha 2 b * (blockC 2 b : ℝ) + blockAlpha 2 b * (blockO 2 b 0 : ℝ) =
      blockOmega := by
    simpa using blockAlpha_blockC_add_sum_blockO (b := b) (by decide : 2 ≤ 2)
  have hfb := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfb.2.1
  have hσ_pos : 0 < σ := hfb.2.2.2.2.1
  have hη_pos : 0 < η := hfb.2.2.2.2.2.2.2.2.1
  have hη_σ_div : η ≤ ρ / (8 * (2 * (2 : ℝ) + 3) * σ) :=
    (le_min_iff.mp hfb.2.2.2.2.2.2.2.2.2.2.1).2
  have hησ : η * σ ≤ ρ / 56 := by
    have hmul := (le_div_iff₀ (by positivity)).mp hη_σ_div
    linarith
  have hQ_le : (primeProd q k : ℝ) ≤ ρ / 56 * L :=
    (hQT.trans (mul_le_mul_of_nonneg_left hTL hη_pos.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hησ hL.le)
  obtain ⟨hn_lo, hn_hi⟩ := mem_windowK.mp hn
  rw [paramEps_def] at hn_lo hn_hi
  let u₀ : ℤ := ⌈(blockAlpha 2 b * (blockC 2 b : ℝ) - 2 * ρ / 3) * L⌉
  let v₀ : ℤ := ⌊(blockAlpha 2 b * (blockC 2 b : ℝ) + 2 * ρ / 3) * L⌋
  let u₁ : ℤ := ⌈(blockAlpha 2 b * (blockO 2 b 0 : ℝ) - 2 * ρ / 3) * L⌉
  let v₁ : ℤ := ⌊(blockAlpha 2 b * (blockO 2 b 0 : ℝ) + 2 * ρ / 3) * L⌋
  let a_lo : ℤ := max u₀ (n - v₁)
  let a_hi : ℤ := min v₀ (n - u₁)
  have hI_eq : Finset.Icc u₀ v₀ ∩ (({n} : Finset ℤ) - Finset.Icc u₁ v₁) =
      Finset.Icc a_lo a_hi := by
    rw [singleton_sub_Icc]
    ext z; simp only [Finset.mem_inter, Finset.mem_Icc, a_lo, a_hi, max_le_iff, le_min_iff]; tauto
  rw [hI_eq, Int.card_Icc]
  have hu₀ : (u₀ : ℝ) < (blockAlpha 2 b * (blockC 2 b : ℝ) - 2 * ρ / 3) * L + 1 :=
    Int.ceil_lt_add_one _
  have hv₀ : (blockAlpha 2 b * (blockC 2 b : ℝ) + 2 * ρ / 3) * L - 1 < (v₀ : ℝ) :=
    Int.sub_one_lt_floor _
  have hu₁ : (u₁ : ℝ) < (blockAlpha 2 b * (blockO 2 b 0 : ℝ) - 2 * ρ / 3) * L + 1 :=
    Int.ceil_lt_add_one _
  have hv₁ : (blockAlpha 2 b * (blockO 2 b 0 : ℝ) + 2 * ρ / 3) * L - 1 < (v₁ : ℝ) :=
    Int.sub_one_lt_floor _
  have halo_lt : (a_lo : ℝ) <
      (blockAlpha 2 b * (blockC 2 b : ℝ) - 2 * ρ / 3 + ρ / 400) * L + 1 := by
    rw [Int.cast_max, max_lt_iff]
    refine ⟨by nlinarith, ?_⟩
    rw [Int.cast_sub]; nlinarith
  have hahi_gt : (blockAlpha 2 b * (blockC 2 b : ℝ) + 2 * ρ / 3 - ρ / 400) * L - 1 <
      (a_hi : ℝ) := by
    rw [Int.cast_min, lt_min_iff]
    refine ⟨by nlinarith, ?_⟩
    rw [Int.cast_sub]; nlinarith
  have hlt_real : ((3 * primeProd q k + 1 : ℕ) : ℝ) < ((a_hi + 1 - a_lo : ℤ) : ℝ) := by
    push_cast; linarith
  have hlt_int : ((3 * primeProd q k + 1 : ℕ) : ℤ) < a_hi + 1 - a_lo := by
    exact_mod_cast hlt_real
  omega

/-- Lifts any compatible pair of residue profiles `(x_res, y_res)` summing to `n` modulo each
`q ν` (`1 ≤ ν ≤ k`) and avoiding `e ν` to a prefix-residue-avoiding integer sum `x + y = n`
with `x ∈ subintervalKd b ρ L (blockC 2 b)` and `y ∈ subintervalKd b ρ L (blockO 2 b 0)`. -/
theorem exists_binary_lift_subintervalKd {b N k T : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ}
    {e q : ℕ → ℕ} (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hq : PrimeGrowthSeq 2 q₀ Cstar N q)
    (hL : 0 < L) (hρL : 8 < ρ * L) (hTL : (T : ℝ) ≤ σ * L)
    (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ))
    {n : ℤ} (hn : n ∈ windowK ρ L)
    (x_res y_res : (ν : ℕ) → ZMod (q ν))
    (hsum : ∀ ν ∈ Finset.Icc 1 k, x_res ν + y_res ν = (n : ZMod (q ν)))
    (hx_av : ∀ ν ∈ Finset.Icc 1 k, x_res ν ≠ ((e ν : ℤ) : ZMod (q ν)))
    (hy_av : ∀ ν ∈ Finset.Icc 1 k, y_res ν ≠ ((e ν : ℤ) : ZMod (q ν))) :
    ∃ x ∈ subintervalKd b ρ L (blockC 2 b),
      ∃ y ∈ subintervalKd b ρ L (blockO 2 b 0),
        x + y = n ∧
        (∀ ν ∈ Finset.Icc 1 k, (x : ZMod (q ν)) = x_res ν ∧ (y : ZMod (q ν)) = y_res ν) ∧
        AvoidsPrefixResidues N k e q L x ∧ AvoidsPrefixResidues N k e q L y := by
  obtain ⟨_, _, hq8000, hcopN⟩ := orderTwo_prime_facts hbounds hq
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN
  have hq2 : ∀ ν ∈ Finset.Icc 1 k, 2 ≤ q ν := fun ν hν ↦ by have := hq8000 ν (hsub hν); omega
  have hcop : ∀ μ ∈ Finset.Icc 1 k, ∀ ν ∈ Finset.Icc 1 k, μ ≠ ν → Nat.Coprime (q μ) (q ν) :=
    fun μ hμ ν hν ↦ hcopN μ (hsub hμ) ν (hsub hν)
  obtain ⟨ξ, _, _, hξ⟩ := exists_crt_lift_singleton hk1 hq2 hcop x_res
  obtain ⟨υ, _, _, hυ⟩ := exists_crt_lift_singleton hk1 hq2 hcop y_res
  have hξυ : ξ + υ ≡ n [ZMOD (primeProd q k : ℤ)] :=
    (modEq_primeProd_iff_forall hcop).mpr fun ν hν ↦
      (ZMod.intCast_eq_intCast_iff _ _ (q ν)).mp
        (by rw [Int.cast_add, hξ ν hν, hυ ν hν, hsum ν hν])
  have havoid : ∀ ν ∈ Finset.Icc 1 k,
      ¬ (ξ ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]) ∧ ¬ (υ ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]) := fun ν hν ↦
    ⟨fun hm ↦ hx_av ν hν (hξ ν hν ▸ (ZMod.intCast_eq_intCast_iff _ _ (q ν)).mpr hm),
      fun hm ↦ hy_av ν hν (hυ ν hν ▸ (ZMod.intCast_eq_intCast_iff _ _ (q ν)).mpr hm)⟩
  obtain ⟨x, hx_mem, y, hy_mem, hxy_sum, hx_modQ, hy_modQ, hx_apr, hy_apr⟩ :=
    lem28_iii (by decide : 2 ≤ 2) hk1 hkN hq
      (card_inter_subintervalKd_ge hbounds hL hρL hTL hQT hn) hξυ havoid
  rw [← intInterval_def, ← subintervalKd_def] at hx_mem hy_mem
  refine ⟨x, hx_mem, y, hy_mem, hxy_sum, fun ν hν ↦ ?_, hx_apr, hy_apr⟩
  obtain ⟨hν1, hνk⟩ := Finset.mem_Icc.mp hν
  have hdvd : (q ν : ℤ) ∣ (primeProd q k : ℤ) := Int.ofNat_dvd.mpr (dvd_primeProd q hν1 hνk)
  exact ⟨((ZMod.intCast_eq_intCast_iff _ _ (q ν)).mpr (hx_modQ.of_dvd hdvd)).trans (hξ ν hν),
    ((ZMod.intCast_eq_intCast_iff _ _ (q ν)).mpr (hy_modQ.of_dvd hdvd)).trans (hυ ν hν)⟩

/-! ### 3. Block Structure of `A₁ \ E_L` and Essential Binary Representations -/

/-- Structural characterization of the assembled order-two block set `A₁` and its complement
`C_set = A₁ \ E_L`: unique modulo-`q_j` isolation of `e_j` in `A₁`, containment of `C_set` in
`[0, τ L] ∪ ⋃_{d ∈ blockSet} B_d(L)`, `resRq` shift membership on the block part, congruence
modulo `q_j` on `B_H`, and exact block intersections on `B_C` and `B_{O_0}`. -/
theorem orderTwo_complement_structure {b N k j : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ}
    {e q : ℕ → ℕ} {r : ℤ} {A₀ : Finset ℕ}
    {E_L D_o H_o0 V U_0 D_r X_c X_t Y_c Y_t : Finset ℤ}
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar) (hL_pos : 0 < L)
    (hkN : k ≤ N) (hj : j ∈ Finset.Icc 1 k) (hA₀ : ∀ a ∈ A₀, (a : ℝ) ≤ L / R)
    (hA₀_iso : PairwiseResidueIsolated N e q A₀)
    (hr : r ≡ (e j : ℤ) + 2 * (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)])
    (hEL_av : ∀ x ∈ E_L, AvoidsPrefixResidues N k e q L x)
    (hDo_sub : D_o ⊆ intInterval (paramDelta R * L) (ρ * L))
    (hDo_av : ∀ x ∈ D_o, AvoidsPrefixResidues N k e q L x)
    (hHo_sub : H_o0 ⊆ blockIntInterval 2 b ρ L (blockH 2 b))
    (hHo_av : ∀ x ∈ H_o0, AvoidsPrefixResidues N k e q L x)
    (hHo_mod : ∀ x ∈ H_o0, x ≡ r [ZMOD (q j : ℤ)])
    (hV_sub : V ⊆ blockIntInterval 2 b ρ L (blockC 2 b))
    (hV_av : ∀ x ∈ V, AvoidsPrefixResidues N k e q L x)
    (hV_mod : ∀ x ∈ V, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)])
    (hU_sub : U_0 ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0))
    (hU_av : ∀ x ∈ U_0, AvoidsPrefixResidues N k e q L x)
    (hU_mod : ∀ x ∈ U_0, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) [ZMOD (q j : ℤ)])
    (hDr_sub : D_r ⊆ blockIntInterval 2 b ρ L (blockH 2 b))
    (hDr_mod : ∀ x ∈ D_r, x ≡ r [ZMOD (q j : ℤ)])
    (hXc_sub : X_c ⊆ blockIntInterval 2 b ρ L (blockC 2 b))
    (hXc_mod : ∀ x ∈ X_c, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 1 [ZMOD (q j : ℤ)])
    (hXt_sub : X_t ⊆ blockIntInterval 2 b ρ L (blockC 2 b))
    (hXt_mod : ∀ x ∈ X_t, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + 2 [ZMOD (q j : ℤ)])
    (hYc_sub : Y_c ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0))
    (hYc_mod : ∀ x ∈ Y_c, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 1 [ZMOD (q j : ℤ)])
    (hYt_sub : Y_t ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0))
    (hYt_mod : ∀ x ∈ Y_t, x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) - 2 [ZMOD (q j : ℤ)])
    (hDXY_av : ∀ z ∈ D_r ∪ (X_c ∪ X_t) ∪ (Y_c ∪ Y_t), AvoidsPrefixResidues N k e q L z) :
    let A₁ : Finset ℤ :=
      toIntFinset A₀ ∪ E_L ∪ D_o ∪ H_o0 ∪ V ∪ U_0 ∪ D_r ∪ (X_c ∪ X_t) ∪ (Y_c ∪ Y_t)
    let C_set : Finset ℤ := A₁ \ E_L
    ((e j : ℤ) ∈ A₁ ∧ ∀ x ∈ A₁, x ≡ (e j : ℤ) [ZMOD (q j : ℤ)] → x = (e j : ℤ)) ∧
      C_set ⊆ intInterval 0 (paramTau ρ * L) ∪
        (blockSet 2 b).biUnion (blockIntInterval 2 b ρ L) ∧
      (∀ x ∈ C_set ∩ (blockSet 2 b).biUnion (blockIntInterval 2 b ρ L),
        (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resRq 2 (q j)) ∧
      (∀ x ∈ C_set ∩ blockIntInterval 2 b ρ L (blockH 2 b), x ≡ r [ZMOD (q j : ℤ)]) ∧
      C_set ∩ blockIntInterval 2 b ρ L (blockC 2 b) ⊆ V ∪ X_c ∪ X_t ∧
      C_set ∩ blockIntInterval 2 b ρ L (blockO 2 b 0) ⊆ U_0 ∪ Y_c ∪ Y_t := by
  intro A₁ C_set
  have hh2 : 2 ≤ 2 := le_rfl
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh2
  obtain ⟨⟨_, hO_bounds, _⟩, _⟩ := lem31 hh2 hfb.1
  obtain ⟨hdisj_0, hdisj_blk, _⟩ := lem32_int hh2 hfb.1 hfb.2.1 hfb.2.2.1 hL_pos
  have hH_mem : blockH 2 b ∈ blockSet 2 b := mem_blockSet.mpr (Or.inl rfl)
  have hC_mem : blockC 2 b ∈ blockSet 2 b := mem_blockSet.mpr (Or.inr (Or.inl rfl))
  have hO_mem : blockO 2 b 0 ∈ blockSet 2 b :=
    mem_blockSet.mpr (Or.inr (Or.inr ⟨0, by decide, rfl⟩))
  have hO0 := hO_bounds 0 (by decide)
  have hA₀_tau : toIntFinset A₀ ⊆ intInterval 0 (paramTau ρ * L) := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_toIntFinset.mp hx
    have ha_hi : ((a : ℤ) : ℝ) ≤ paramTau ρ * L := by
      rw [Int.cast_natCast]
      exact (hA₀ a ha).trans ((by ring : L / R = (1 / R) * L).trans_le
        (mul_le_mul_of_nonneg_right hder.1.le hL_pos.le))
    exact mem_intInterval.mpr ⟨by positivity, ha_hi⟩
  have hDo_tau : D_o ⊆ intInterval 0 (paramTau ρ * L) :=
    hDo_sub.trans (hbounds.blockIntInterval_subset_delta_one hh2 hL_pos.le hH_mem).2.2
  have hiso := pairwiseResidueIsolated_iff.mp hA₀_iso
  have hjN : j ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN hj
  have hej_A₁ : (e j : ℤ) ∈ A₁ := by
    have h0 : (e j : ℤ) ∈ toIntFinset A₀ :=
      mem_toIntFinset.mpr ⟨e j, hiso.1 ▸ Finset.mem_image_of_mem e hjN, rfl⟩
    simp only [A₁, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0)))))))
  have hA₁_uniq : ∀ x ∈ A₁, x ≡ (e j : ℤ) [ZMOD (q j : ℤ)] → x = (e j : ℤ) := by
    intro x hx hmod
    simp only [A₁, Finset.mem_union] at hx
    rcases hx with ((((((((hx0 | hxE) | hxDo) | hxHo) | hxV) | hxU) | hxDr) | hxX) | hxY)
    · obtain ⟨b₀, hb₀, rfl⟩ := mem_toIntFinset.mp hx0
      exact congrArg Nat.cast (hiso.2.2 j hjN b₀ hb₀ hmod)
    · exact ((avoidsPrefixResidues_iff.mp (hEL_av x hxE)).1 j hj hmod).elim
    · exact ((avoidsPrefixResidues_iff.mp (hDo_av x hxDo)).1 j hj hmod).elim
    · exact ((avoidsPrefixResidues_iff.mp (hHo_av x hxHo)).1 j hj hmod).elim
    · exact ((avoidsPrefixResidues_iff.mp (hV_av x hxV)).1 j hj hmod).elim
    · exact ((avoidsPrefixResidues_iff.mp (hU_av x hxU)).1 j hj hmod).elim
    · have hxmem : x ∈ D_r ∪ (X_c ∪ X_t) ∪ (Y_c ∪ Y_t) :=
        Finset.mem_union_left _ (Finset.mem_union_left _ hxDr)
      exact ((avoidsPrefixResidues_iff.mp (hDXY_av x hxmem)).1 j hj hmod).elim
    · have hxmem : x ∈ D_r ∪ (X_c ∪ X_t) ∪ (Y_c ∪ Y_t) :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union.mpr hxX))
      exact ((avoidsPrefixResidues_iff.mp (hDXY_av x hxmem)).1 j hj hmod).elim
    · have hxmem : x ∈ D_r ∪ (X_c ∪ X_t) ∪ (Y_c ∪ Y_t) :=
        Finset.mem_union_right _ (Finset.mem_union.mpr hxY)
      exact ((avoidsPrefixResidues_iff.mp (hDXY_av x hxmem)).1 j hj hmod).elim
  have hC_cases : ∀ {x : ℤ}, x ∈ C_set →
      x ∈ intInterval 0 (paramTau ρ * L) ∨ x ∈ H_o0 ∪ D_r ∨
        x ∈ V ∪ X_c ∪ X_t ∨ x ∈ U_0 ∪ Y_c ∪ Y_t := by
    intro x hx
    obtain ⟨hxA, hx_not_E⟩ := Finset.mem_sdiff.mp hx
    simp only [A₁, Finset.mem_union] at hxA
    rcases hxA with ((((((((hx0 | hxE) | hxDo) | hxHo) | hxV) | hxU) | hxDr) | hxX) | hxY)
    · exact Or.inl (hA₀_tau hx0)
    · exact (hx_not_E hxE).elim
    · exact Or.inl (hDo_tau hxDo)
    · exact Or.inr (Or.inl (Finset.mem_union_left _ hxHo))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hxV))))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hxU))))
    · exact Or.inr (Or.inl (Finset.mem_union_right _ hxDr))
    · exact Or.inr (Or.inr (Or.inl (by simp only [Finset.mem_union]; tauto)))
    · exact Or.inr (Or.inr (Or.inr (by simp only [Finset.mem_union]; tauto)))
  have hHD_sub : H_o0 ∪ D_r ⊆ blockIntInterval 2 b ρ L (blockH 2 b) :=
    Finset.union_subset hHo_sub hDr_sub
  have hVX_sub : V ∪ X_c ∪ X_t ⊆ blockIntInterval 2 b ρ L (blockC 2 b) :=
    Finset.union_subset (Finset.union_subset hV_sub hXc_sub) hXt_sub
  have hUY_sub : U_0 ∪ Y_c ∪ Y_t ⊆ blockIntInterval 2 b ρ L (blockO 2 b 0) :=
    Finset.union_subset (Finset.union_subset hU_sub hYc_sub) hYt_sub
  have hC_sub : C_set ⊆ intInterval 0 (paramTau ρ * L) ∪
      (blockSet 2 b).biUnion (blockIntInterval 2 b ρ L) := fun x hx ↦ by
    rcases hC_cases hx with hx0 | hxH | hxC | hxO
    · exact Finset.mem_union_left _ hx0
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hH_mem, hHD_sub hxH⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hC_mem, hVX_sub hxC⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hO_mem, hUY_sub hxO⟩)
  have h0_abs : ∀ {d : ℕ} {x : ℤ}, d ∈ blockSet 2 b →
      x ∈ intInterval 0 (paramTau ρ * L) → x ∈ blockIntInterval 2 b ρ L d → False :=
    fun hd hx0 hxd ↦ Finset.disjoint_left.mp (hdisj_0 _ hd) hx0 hxd
  have hblk_abs : ∀ {d₁ d₂ : ℕ} {x : ℤ}, d₁ ∈ blockSet 2 b → d₂ ∈ blockSet 2 b → d₁ ≠ d₂ →
      x ∈ blockIntInterval 2 b ρ L d₁ → x ∈ blockIntInterval 2 b ρ L d₂ → False :=
    fun hd₁ hd₂ hne hx₁ hx₂ ↦ Finset.disjoint_left.mp (hdisj_blk _ hd₁ _ hd₂ hne) hx₁ hx₂
  refine ⟨⟨hej_A₁, hA₁_uniq⟩, hC_sub, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hxC, hx_bi⟩ := Finset.mem_inter.mp hx
    obtain ⟨d, hd_mem, hxd⟩ := Finset.mem_biUnion.mp hx_bi
    have hres_sub := lem33_orderTwo_subset_resRq (q j)
    have hshift_mem : ∀ (u : ℤ), u ∈ Finset.Icc (-2 : ℤ) 2 →
        x ≡ (e j : ℤ) + (shiftBase 2 : ℤ) + u [ZMOD (q j : ℤ)] →
        (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resRq 2 (q j) := fun u hu hxu ↦ by
      have hsub : x - (e j : ℤ) ≡ (shiftBase 2 : ℤ) + u [ZMOD (q j : ℤ)] := by
        simpa only [add_assoc, add_sub_cancel_left] using hxu.sub_right (e j : ℤ)
      rw [(ZMod.intCast_eq_intCast_iff _ _ (q j)).mpr hsub]
      exact hres_sub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))
    have hr_mem : x ≡ r [ZMOD (q j : ℤ)] →
        (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resRq 2 (q j) := fun hxr ↦ by
      have hsub : x - (e j : ℤ) ≡ ((2 * shiftBase 2 : ℕ) : ℤ) [ZMOD (q j : ℤ)] := by
        simpa only [add_sub_cancel_left, Nat.cast_mul, Nat.cast_ofNat] using
          (hxr.trans hr).sub_right (e j : ℤ)
      rw [(ZMod.intCast_eq_intCast_iff _ _ (q j)).mpr hsub, Int.cast_natCast]
      exact hres_sub (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    rcases hC_cases hxC with hx0 | hxH | hxVX | hxUY
    · exact (h0_abs hd_mem hx0 hxd).elim
    · rcases Finset.mem_union.mp hxH with hxHo | hxDr
      · exact hr_mem (hHo_mod x hxHo)
      · exact hr_mem (hDr_mod x hxDr)
    · rcases Finset.mem_union.mp hxVX with hxVX0 | hxXt
      · rcases Finset.mem_union.mp hxVX0 with hxV | hxXc
        · exact hshift_mem 0 (by decide) (by simpa using hV_mod x hxV)
        · exact hshift_mem 1 (by decide) (hXc_mod x hxXc)
      · exact hshift_mem 2 (by decide) (hXt_mod x hxXt)
    · rcases Finset.mem_union.mp hxUY with hxUY0 | hxYt
      · rcases Finset.mem_union.mp hxUY0 with hxU | hxYc
        · exact hshift_mem 0 (by decide) (by simpa using hU_mod x hxU)
        · exact hshift_mem (-1) (by decide) (by simpa [sub_eq_add_neg] using hYc_mod x hxYc)
      · exact hshift_mem (-2) (by decide) (by simpa [sub_eq_add_neg] using hYt_mod x hxYt)
  · obtain ⟨hxC, hxBH⟩ := Finset.mem_inter.mp hx
    rcases hC_cases hxC with hx0 | hxH | hxVX | hxUY
    · exact (h0_abs hH_mem hx0 hxBH).elim
    · rcases Finset.mem_union.mp hxH with hxHo | hxDr
      · exact hHo_mod x hxHo
      · exact hDr_mod x hxDr
    · exact (hblk_abs hC_mem hH_mem (by omega) (hVX_sub hxVX) hxBH).elim
    · exact (hblk_abs hO_mem hH_mem hO0.2.ne (hUY_sub hxUY) hxBH).elim
  · obtain ⟨hxC, hxBC⟩ := Finset.mem_inter.mp hx
    rcases hC_cases hxC with hx0 | hxH | hxVX | hxUY
    · exact (h0_abs hC_mem hx0 hxBC).elim
    · exact (hblk_abs hH_mem hC_mem (by omega) (hHD_sub hxH) hxBC).elim
    · exact hxVX
    · exact (hblk_abs hO_mem hC_mem hO0.1.ne' (hUY_sub hxUY) hxBC).elim
  · obtain ⟨hxC, hxBO⟩ := Finset.mem_inter.mp hx
    rcases hC_cases hxC with hx0 | hxH | hxVX | hxUY
    · exact (h0_abs hO_mem hx0 hxBO).elim
    · exact (hblk_abs hH_mem hO_mem hO0.2.ne' (hHD_sub hxH) hxBO).elim
    · exact (hblk_abs hC_mem hO_mem hO0.1.ne (hVX_sub hxVX) hxBO).elim
    · exact hxUY

/-! ### 4. Sieve Product Lower Bound, `Q`-Block Tiling, and Tail-Collision Bound -/

private lemma prod_one_sub_ge {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ha0 := hx0 a (Finset.mem_insert_self a t)
    have ha1 := hx1 a (Finset.mem_insert_self a t)
    have hprod := ih (fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hx1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ t, x i :=
      Finset.sum_nonneg fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi)
    have hmul := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ 1 - x a)
    have hprod_nn : 0 ≤ x a * ∑ i ∈ t, x i := mul_nonneg ha0 hsum_nn
    linarith

private lemma card_pairwise_modEq_le {u v : ℤ} {M : ℕ} (hM : 0 < M) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc u v) (hmod : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [ZMOD (M : ℤ)]) :
    #S ≤ #(Finset.Icc u v) / M + 1 := by
  let f : ℤ → ℕ := fun x ↦ (x - u).toNat / M
  have hf_mem : ∀ x ∈ S, f x ∈ (Finset.range (#(Finset.Icc u v) / M + 1) : Set ℕ) := by
    intro x hx
    obtain ⟨hux, hxv⟩ := Finset.mem_Icc.mp (hS hx)
    have hcard : #(Finset.Icc u v) = (v + 1 - u).toNat := Int.card_Icc u v
    have hle : (x - u).toNat ≤ #(Finset.Icc u v) := by rw [hcard]; omega
    have hdiv : f x ≤ #(Finset.Icc u v) / M := Nat.div_le_div_right hle
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv))
  have hf_inj : Set.InjOn f (S : Set ℤ) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := Finset.mem_coe.mp hx
    have hyS : y ∈ S := Finset.mem_coe.mp hy
    obtain ⟨hux, _⟩ := Finset.mem_Icc.mp (hS hxS)
    obtain ⟨huy, _⟩ := Finset.mem_Icc.mp (hS hyS)
    let ax : ℕ := (x - u).toNat
    let ay : ℕ := (y - u).toNat
    have hax : (ax : ℤ) = x - u := Int.toNat_of_nonneg (by omega)
    have hay : (ay : ℤ) = y - u := Int.toNat_of_nonneg (by omega)
    have hm_int : (ax : ℤ) ≡ (ay : ℤ) [ZMOD (M : ℤ)] := by
      rw [hax, hay]; exact (hmod x hxS y hyS).sub_right u
    have hrem : ax % M = ay % M := by
      have hm_eq : (ax : ℤ) % (M : ℤ) = (ay : ℤ) % (M : ℤ) := hm_int
      exact_mod_cast hm_eq
    have hdiv : ax / M = ay / M := hxy
    have ha_eq : ax = ay := by
      rw [← Nat.div_add_mod ax M, ← Nat.div_add_mod ay M, hdiv, hrem]
    have hsub_eq : x - u = y - u := by rw [← hax, ← hay, ha_eq]
    linarith
  let _ := hM
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hf_mem hf_inj

/-- Sieve lower bound on the filtered subwindow `J₁`: tiling `Finset.Icc uJ₁ vJ₁` by complete
`Q`-blocks and applying the Euler-sum bound yields at least `(ζ / 8) * (T / q j)` elements
congruent to `t` modulo `q j` while avoiding the two-element sets `H_sieve i` for `i ≠ j`. -/
theorem sieve_window_lower_bound {b N k j T : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ}
    {e q : ℕ → ℕ} {t uJ₁ vJ₁ : ℤ}
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar) (hT1 : 1 ≤ T)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hj : j ∈ Finset.Icc 1 k)
    (hq : PrimeGrowthSeq 2 q₀ Cstar N q) (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ))
    (H_sieve : (i : ℕ) → Finset (ZMod (q i)))
    (hH_card : ∀ i ∈ (Finset.Icc 1 k).erase j, #(H_sieve i) = 2)
    (hJ₁_card : (ζ / 2) * (T : ℝ) ≤ (#(Finset.Icc uJ₁ vJ₁) : ℝ))
    [DecidablePred (fun n : ℤ ↦ n ≡ t [ZMOD (q j : ℤ)] ∧
      ∀ i ∈ (Finset.Icc 1 k).erase j,
        (((n - 2 * (e i : ℤ)) : ℤ) : ZMod (q i)) ∉ H_sieve i)] :
    (ζ / 8) * ((T : ℝ) / (q j : ℝ)) ≤
      (#((Finset.Icc uJ₁ vJ₁).filter (fun n : ℤ ↦ n ≡ t [ZMOD (q j : ℤ)] ∧
        ∀ i ∈ (Finset.Icc 1 k).erase j,
          (((n - 2 * (e i : ℤ)) : ℤ) : ZMod (q i)) ∉ H_sieve i)) : ℝ) := by
  let hatG_pred : ℤ → Prop := fun n ↦
    n ≡ t [ZMOD (q j : ℤ)] ∧
      ∀ i ∈ (Finset.Icc 1 k).erase j,
        (((n - 2 * (e i : ℤ)) : ℤ) : ZMod (q i)) ∉ H_sieve i
  change (ζ / 8) * ((T : ℝ) / (q j : ℝ)) ≤ (#((Finset.Icc uJ₁ vJ₁).filter hatG_pred) : ℝ)
  classical
  let Q : ℕ := primeProd q k
  obtain ⟨_, _, hq8000, hcopN⟩ := orderTwo_prime_facts hbounds hq
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN
  have hq2 : ∀ ν ∈ Finset.Icc 1 k, 2 ≤ q ν := fun ν hν ↦ by have := hq8000 ν (hsub hν); omega
  have hcop : ∀ μ ∈ Finset.Icc 1 k, ∀ ν ∈ Finset.Icc 1 k, μ ≠ ν → Nat.Coprime (q μ) (q ν) :=
    fun μ hμ ν hν ↦ hcopN μ (hsub hμ) ν (hsub hν)
  let S_sieve : (ν : ℕ) → Finset (ZMod (q ν)) := fun ν ↦
    if ν = j then {(t : ZMod (q ν))}
    else if hν : ν ∈ Finset.Icc 1 k then
      have : NeZero (q ν) := ⟨by have := hq2 ν hν; omega⟩
      (Finset.univ : Finset (ZMod (q ν))) \
        (H_sieve ν).image (fun h ↦ 2 * ((e ν : ℤ) : ZMod (q ν)) + h)
    else ∅
  let Ω_G : Finset ℤ := crtLiftSet k q S_sieve
  have hΩ_mem : ∀ z : ℤ, z ∈ Ω_G ↔ 0 ≤ z ∧ z < (Q : ℤ) ∧ hatG_pred z := by
    intro z
    rw [mem_crtLiftSet, ← primeProd_def q k]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hz ↦ ⟨?_, fun i hi ↦ ?_⟩, ?_⟩
    · have hzj := hz j hj
      simp only [S_sieve, ↓reduceIte, Finset.mem_singleton] at hzj
      exact (ZMod.intCast_eq_intCast_iff _ _ (q j)).mp hzj
    · obtain ⟨hij, hik⟩ := Finset.mem_erase.mp hi
      have : NeZero (q i) := ⟨by have := hq2 i hik; omega⟩
      have hzi := hz i hik
      simp only [S_sieve, hij, hik, ↓reduceIte, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_image] at hzi
      intro hmem
      exact hzi ⟨_, hmem, by push_cast; ring⟩
    · rintro ⟨hzt, hzi⟩ ν hν
      by_cases hνj : ν = j
      · subst hνj
        simp only [S_sieve, ↓reduceIte, Finset.mem_singleton]
        exact (ZMod.intCast_eq_intCast_iff _ _ (q ν)).mpr hzt
      · have : NeZero (q ν) := ⟨by have := hq2 ν hν; omega⟩
        simp only [S_sieve, hνj, hν, ↓reduceIte, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_image]
        rintro ⟨h, hhH, hheq⟩
        have hh_eq : h = (((z - 2 * (e ν : ℤ)) : ℤ) : ZMod (q ν)) := by
          push_cast at hheq ⊢; linear_combination hheq
        exact hzi ν (Finset.mem_erase.mpr ⟨hνj, hν⟩) (hh_eq ▸ hhH)
  have hΩ_card : #Ω_G = ∏ i ∈ (Finset.Icc 1 k).erase j, (q i - 2) := by
    let Sfam : (ν : ℕ) → Fin 1 → Finset (ZMod (q ν)) := fun ν _ ↦ S_sieve ν
    have hc := lem23_card hk1 (le_refl 1) hq2 hcop Sfam 0
    change #Ω_G = ∏ ν ∈ Finset.Icc 1 k, #(S_sieve ν) at hc
    rw [hc, ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun ν ↦ #(S_sieve ν)) hj]
    have hj_card : #(S_sieve j) = 1 := by simp [S_sieve]
    rw [hj_card, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨hij, hik⟩ := Finset.mem_erase.mp hi
    have hqi8 := hq8000 i (hsub hik)
    have : NeZero (q i) := ⟨by omega⟩
    let T_i := (H_sieve i).image (fun h ↦ 2 * ((e i : ℤ) : ZMod (q i)) + h)
    have hTi_card : #T_i = 2 := by
      rw [Finset.card_image_of_injective _ (add_right_injective _), hH_card i hi]
    have hSi_eq : S_sieve i = (Finset.univ : Finset (ZMod (q i))) \ T_i := by
      simp only [S_sieve, hij, hik, ↓reduceIte, ↓reduceDIte, T_i]
    rw [hSi_eq, Finset.card_sdiff, Finset.inter_univ, hTi_card, Finset.card_univ, ZMod.card]
  have hqj_pos : (0 : ℝ) < (q j : ℝ) := by have := hq8000 j (hsub hj); positivity
  have hQ_pos_nat : 0 < Q := primeProd_pos fun ν hν ↦ by have := hq2 ν hν; omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos_nat
  have hΩ_real : (Q : ℝ) / (2 * (q j : ℝ)) ≤ (#Ω_G : ℝ) := by
    let s := (Finset.Icc 1 k).erase j
    have hprod_split : (#Ω_G : ℝ) =
        (∏ i ∈ s, (q i : ℝ)) * ∏ i ∈ s, (1 - 2 / (q i : ℝ)) := by
      rw [hΩ_card, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hqi := hq8000 i (hsub (Finset.mem_of_mem_erase hi))
      have hqi_ne : (q i : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub (by omega : 2 ≤ q i), Nat.cast_ofNat]
      field_simp
    have hprod_q : ∏ i ∈ s, (q i : ℝ) = (Q : ℝ) / (q j : ℝ) := by
      have hmul : (q j : ℝ) * ∏ i ∈ s, (q i : ℝ) = (Q : ℝ) := by
        rw [Finset.mul_prod_erase (Finset.Icc 1 k) (fun i ↦ (q i : ℝ)) hj,
          ← Nat.cast_prod, ← primeProd_def q k]
      exact (eq_div_iff hqj_pos.ne').mpr (by linarith)
    have hweier := prod_one_sub_ge s (fun i ↦ 2 / (q i : ℝ))
      (fun i _ ↦ by positivity)
      (fun i hi ↦ by
        have hqi : (8000 : ℝ) < (q i : ℝ) := by
          exact_mod_cast hq8000 i (hsub (Finset.mem_of_mem_erase hi))
        rw [div_le_one (by linarith)]; linarith)
    have hsum_le : ∑ i ∈ s, (2 / (q i : ℝ)) < 1 / 2 := by
      have hs_sub : s ⊆ Finset.Icc 1 N := (Finset.erase_subset j _).trans hsub
      have h1 : ∑ i ∈ s, (2 / (q i : ℝ)) = 2 * ∑ i ∈ s, (1 / (q i : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i ∈ s, (1 / (q i : ℝ)) ≤ ∑ i ∈ Finset.Icc 1 N, (1 / (q i : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
      have heuler := (lem21_euler_bound (by decide : 2 ≤ 2) hq).2
      have hpow10 : (2 : ℝ) ^ (-10 : ℝ) < 1 / 4 := by norm_num
      linarith
    have hhalf_le : 1 / 2 ≤ ∏ i ∈ s, (1 - 2 / (q i : ℝ)) := by linarith
    rw [hprod_split, hprod_q]
    have hmul := mul_le_mul_of_nonneg_left hhalf_le (div_nonneg hQ_pos.le hqj_pos.le)
    linarith [show (Q : ℝ) / (q j : ℝ) * (1 / 2) = (Q : ℝ) / (2 * (q j : ℝ)) by ring]
  let J₁ : Finset ℤ := Finset.Icc uJ₁ vJ₁
  have htile_nat : (#J₁ / Q) * #Ω_G ≤ #(J₁.filter hatG_pred) := by
    have hQZ : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ_pos_nat
    let φ : ℕ × ℤ → ℤ := fun p ↦ uJ₁ + (p.1 : ℤ) * (Q : ℤ) + (p.2 - uJ₁) % (Q : ℤ)
    have hφ_bounds : ∀ m : ℕ, ∀ r : ℤ,
        uJ₁ + (m : ℤ) * (Q : ℤ) ≤ φ (m, r) ∧ φ (m, r) < uJ₁ + ((m + 1 : ℕ) : ℤ) * (Q : ℤ) :=
      fun m r ↦ by
        have hnn := Int.emod_nonneg (r - uJ₁) hQZ.ne'
        have hlt := Int.emod_lt_of_pos (r - uJ₁) hQZ
        refine ⟨by dsimp [φ]; omega, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; dsimp [φ]; omega
    have hφ_mod : ∀ m : ℕ, ∀ r : ℤ, φ (m, r) ≡ r [ZMOD (Q : ℤ)] := fun m r ↦ by
      have h1 : uJ₁ + (r - uJ₁) % (Q : ℤ) ≡ uJ₁ + (r - uJ₁) [ZMOD (Q : ℤ)] :=
        (Int.mod_modEq (r - uJ₁) (Q : ℤ)).add_left uJ₁
      have h2 : (m : ℤ) * (Q : ℤ) ≡ 0 [ZMOD (Q : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (Q : ℤ) (m : ℤ))
      have hsum : φ (m, r) = uJ₁ + (r - uJ₁) % (Q : ℤ) + (m : ℤ) * (Q : ℤ) := by dsimp [φ]; ring
      rw [hsum]; simpa only [add_sub_cancel, add_zero] using h1.add h2
    have hφ_mem : ∀ p ∈ Finset.range (#J₁ / Q) ×ˢ Ω_G,
        φ p ∈ (J₁.filter hatG_pred : Set ℤ) := by
      rintro ⟨m, r⟩ hp
      obtain ⟨hm, hr⟩ := Finset.mem_product.mp hp
      have hm_lt : m < #J₁ / Q := Finset.mem_range.mp hm
      obtain ⟨_, _, hr_hat⟩ := (hΩ_mem r).mp hr
      have hmul_le : (m + 1) * Q ≤ #J₁ :=
        (Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hm_lt)).trans (Nat.div_mul_le_self #J₁ Q)
      have hJ₁_pos : 0 < #J₁ := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos m) hQ_pos_nat) hmul_le
      have huv : uJ₁ ≤ vJ₁ := Finset.nonempty_Icc.mp (Finset.card_pos.mp hJ₁_pos)
      have hJ₁_cardZ : ((#J₁ : ℕ) : ℤ) = vJ₁ + 1 - uJ₁ := by
        dsimp [J₁]; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      have hmulZ : ((m + 1 : ℕ) : ℤ) * (Q : ℤ) ≤ vJ₁ + 1 - uJ₁ := by
        rw [← hJ₁_cardZ]; exact_mod_cast hmul_le
      obtain ⟨hlo, hhi⟩ := hφ_bounds m r
      have hmQ_nn : 0 ≤ (m : ℤ) * (Q : ℤ) := by positivity
      have hin_J₁ : φ (m, r) ∈ J₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hmodQ := hφ_mod m r
      have hhat_φ : hatG_pred (φ (m, r)) := by
        refine ⟨(hmodQ.of_dvd (Int.ofNat_dvd.mpr
          (dvd_primeProd q (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2))).trans hr_hat.1,
          fun i hi ↦ ?_⟩
        obtain ⟨_, hik⟩ := Finset.mem_erase.mp hi
        obtain ⟨hi1, hik'⟩ := Finset.mem_Icc.mp hik
        have hm_i : φ (m, r) - 2 * (e i : ℤ) ≡ r - 2 * (e i : ℤ) [ZMOD (q i : ℤ)] :=
          (hmodQ.of_dvd (Int.ofNat_dvd.mpr (dvd_primeProd q hi1 hik'))).sub_right _
        rw [(ZMod.intCast_eq_intCast_iff _ _ (q i)).mpr hm_i]
        exact hr_hat.2 i hi
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hin_J₁, hhat_φ⟩)
    have hφ_inj : Set.InjOn φ ((Finset.range (#J₁ / Q) ×ˢ Ω_G : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) := by
      rintro ⟨m₁, r₁⟩ hp₁ ⟨m₂, r₂⟩ hp₂ heq
      obtain ⟨_, hr₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨_, hr₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
      obtain ⟨hr₁0, hr₁Q, _⟩ := (hΩ_mem r₁).mp hr₁
      obtain ⟨hr₂0, hr₂Q, _⟩ := (hΩ_mem r₂).mp hr₂
      have hm_eq : m₁ = m₂ := by
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · have hle : ((m₁ + 1 : ℕ) : ℤ) * (Q : ℤ) ≤ (m₂ : ℤ) * (Q : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hQZ.le
          linarith [(hφ_bounds m₁ r₁).2, (hφ_bounds m₂ r₂).1]
        · rfl
        · have hle : ((m₂ + 1 : ℕ) : ℤ) * (Q : ℤ) ≤ (m₁ : ℤ) * (Q : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hQZ.le
          linarith [(hφ_bounds m₂ r₂).2, (hφ_bounds m₁ r₁).1]
      subst hm_eq
      have hr_mod : r₁ ≡ r₂ [ZMOD (Q : ℤ)] :=
        (hφ_mod m₁ r₁).symm.trans (heq ▸ hφ_mod m₁ r₂)
      have hr_eq : r₁ = r₂ := by
        have hmod_eq : r₁ % (Q : ℤ) = r₂ % (Q : ℤ) := hr_mod
        rwa [Int.emod_eq_of_lt hr₁0 hr₁Q, Int.emod_eq_of_lt hr₂0 hr₂Q] at hmod_eq
      exact Prod.ext rfl hr_eq
    simpa only [Finset.card_product, Finset.card_range] using
      Finset.card_le_card_of_injOn φ hφ_mem hφ_inj
  have hfb := fixedParamBounds_iff.mp hbounds
  have hζ_pos : 0 < ζ := hfb.2.2.2.2.2.2.1
  have hη_ζ : η ≤ ζ / 1000 := (le_min_iff.mp (le_min_iff.mp hfb.2.2.2.2.2.2.2.2.2.1).2).2
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hQ_le_ζT : (Q : ℝ) ≤ (ζ / 1000) * (T : ℝ) :=
    hQT.trans (mul_le_mul_of_nonneg_right hη_ζ hT_pos.le)
  have hdiv_ge : (#J₁ : ℝ) / (Q : ℝ) - 1 ≤ ((#J₁ / Q : ℕ) : ℝ) := by
    have hlt_nat : #J₁ < #J₁ / Q * Q + Q := Nat.lt_div_mul_add hQ_pos_nat
    have hcast : (#J₁ : ℝ) ≤ (((#J₁ / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by
      have h1 : (#J₁ : ℝ) ≤ ((#J₁ / Q * Q + Q : ℕ) : ℝ) := by exact_mod_cast hlt_nat.le
      push_cast at h1; linarith
    linarith [(div_le_iff₀ hQ_pos).mpr hcast]
  have hdiv_nn : 0 ≤ (#J₁ : ℝ) / (Q : ℝ) - 1 := by
    have hQ_le_J₁ : (Q : ℝ) ≤ (#J₁ : ℝ) := hQ_le_ζT.trans (by nlinarith)
    linarith [(one_le_div hQ_pos).mpr hQ_le_J₁]
  have hprod_ge : ((#J₁ : ℝ) / (Q : ℝ) - 1) * ((Q : ℝ) / (2 * (q j : ℝ))) ≤
      (#(J₁.filter hatG_pred) : ℝ) :=
    (mul_le_mul hdiv_ge hΩ_real (by positivity) (Nat.cast_nonneg _)).trans
      (by exact_mod_cast htile_nat)
  have hlhs_eq : ((#J₁ : ℝ) / (Q : ℝ) - 1) * ((Q : ℝ) / (2 * (q j : ℝ))) =
      ((#J₁ : ℝ) - (Q : ℝ)) / (2 * (q j : ℝ)) := by
    field_simp [hQ_pos.ne', hqj_pos.ne']
  rw [hlhs_eq] at hprod_ge
  have hnum_ge : (ζ / 4) * (T : ℝ) ≤ (#J₁ : ℝ) - (Q : ℝ) := by linarith
  have hdiv_step : (ζ / 8) * ((T : ℝ) / (q j : ℝ)) ≤
      ((#J₁ : ℝ) - (Q : ℝ)) / (2 * (q j : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hnum_ge (by positivity : 0 ≤ 2 * (q j : ℝ))
    linarith [show (ζ / 4) * (T : ℝ) / (2 * (q j : ℝ)) =
      (ζ / 8) * ((T : ℝ) / (q j : ℝ)) by ring]
  exact hdiv_step.trans hprod_ge

/-- Quadratic tail-collision upper bound: when `G_0` is obtained from `G` by discarding elements
colliding with `e (k + 1)` modulo `q (k + 1)` (if `k < N` and `q (k + 1) ≤ 2 L`), the discard
count `K_t = #(G \ G_0)` satisfies `K_t + K_t ^ 2 ≤ (ζ / 16) * (T / q j)`. -/
theorem tail_collision_upper_bound {b N j T : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ}
    {e q : ℕ → ℕ} {t uJ₀ vJ₀ : ℤ}
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar)
    (hN : 1 ≤ N) (hT1 : 1 ≤ T) (hQ1 : (primeProd q 1 : ℝ) ≤ η * (T : ℝ))
    (hq : PrimeGrowthSeq 2 q₀ Cstar N q)
    (hj : j ∈ Finset.Icc 1 (maxProdIndex N q (η * (T : ℝ))))
    (hJ₀_card : (#(Finset.Icc uJ₀ vJ₀) : ℝ) ≤ ζ * (T : ℝ) + 1)
    {G G_0 : Finset ℤ}
    (hG_sub : G ⊆ (Finset.Icc uJ₀ vJ₀).filter (fun n ↦ n ≡ t [ZMOD (q j : ℤ)]))
    (hG0_mem : ∀ x : ℤ, x ∈ G_0 ↔
      x ∈ G ∧ (maxProdIndex N q (η * (T : ℝ)) < N ∧
        (q (maxProdIndex N q (η * (T : ℝ)) + 1) : ℝ) ≤ 2 * L →
        ¬ (x - (e j : ℤ) ≡
          (e (maxProdIndex N q (η * (T : ℝ)) + 1) : ℤ)
            [ZMOD (q (maxProdIndex N q (η * (T : ℝ)) + 1) : ℤ)]))) :
    ((#(G \ G_0) : ℕ) : ℝ) + ((#(G \ G_0) : ℕ) : ℝ) ^ 2 ≤
      (ζ / 16) * ((T : ℝ) / (q j : ℝ)) := by
  classical
  let k : ℕ := maxProdIndex N q (η * (T : ℝ))
  let K_t : ℕ := #(G \ G_0)
  change (K_t : ℝ) + (K_t : ℝ) ^ 2 ≤ (ζ / 16) * ((T : ℝ) / (q j : ℝ))
  have hfb := fixedParamBounds_iff.mp hbounds
  have hζ_pos : 0 < ζ := hfb.2.2.2.2.2.2.1
  have hζ_half : ζ ≤ 1 / 2 := (le_min_iff.mp hfb.2.2.2.2.2.2.2.1).1
  have hη_pos : 0 < η := hfb.2.2.2.2.2.2.2.2.1
  have hη_1000 : η ≤ ζ / 1000 := (le_min_iff.mp (le_min_iff.mp hfb.2.2.2.2.2.2.2.2.2.1).2).2
  have hCstar_gt : 96 / (ζ * η * q₀ ^ 4) < Cstar :=
    (max_lt_iff.mp hfb.2.2.2.2.2.2.2.2.2.2.2.2.2).2
  obtain ⟨hk1, hkN, hQT, _, hQ_succ⟩ := maxProdIndex_spec hN hQ1
  obtain ⟨hq0_8000, _, hq8000, hcopN⟩ := orderTwo_prime_facts hbounds hq
  have hjN : j ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN hj
  have hqj8 : 8000 < q j := hq8000 j hjN
  have hqj_pos : (0 : ℝ) < (q j : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  by_cases hk_case : k < N ∧ (q (k + 1) : ℝ) ≤ 2 * L
  · have hG0_eq : G_0 = G.filter
        (fun n ↦ ¬ (n - (e j : ℤ) ≡ (e (k + 1) : ℤ) [ZMOD (q (k + 1) : ℤ)])) := by
      ext x; rw [Finset.mem_filter, hG0_mem]
      exact ⟨fun ⟨hxG, himp⟩ ↦ ⟨hxG, himp hk_case⟩, fun ⟨hxG, hnot⟩ ↦ ⟨hxG, fun _ ↦ hnot⟩⟩
    let ℓ : ℕ := q (k + 1)
    have hk1_mem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hk_case.1⟩
    have hℓ8 : 8000 < ℓ := hq8000 (k + 1) hk1_mem
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hcop_jℓ : Nat.Coprime (q j) ℓ :=
      hcopN j hjN (k + 1) hk1_mem (by have := (Finset.mem_Icc.mp hj).2; omega)
    have hKt_nat : K_t ≤ #(Finset.Icc uJ₀ vJ₀) / (q j * ℓ) + 1 := by
      refine card_pairwise_modEq_le (Nat.mul_pos (by omega) (by omega))
        (Finset.sdiff_subset.trans (hG_sub.trans (Finset.filter_subset _ _))) ?_
      intro x hx y hy
      rw [hG0_eq, Finset.mem_sdiff, Finset.mem_filter] at hx hy
      have hx_t : x ≡ t [ZMOD (q j : ℤ)] := (Finset.mem_filter.mp (hG_sub hx.1)).2
      have hy_t : y ≡ t [ZMOD (q j : ℤ)] := (Finset.mem_filter.mp (hG_sub hy.1)).2
      have hx_ℓ : x - (e j : ℤ) ≡ (e (k + 1) : ℤ) [ZMOD (ℓ : ℤ)] :=
        not_not.mp fun hn ↦ hx.2 ⟨hx.1, hn⟩
      have hy_ℓ : y - (e j : ℤ) ≡ (e (k + 1) : ℤ) [ZMOD (ℓ : ℤ)] :=
        not_not.mp fun hn ↦ hy.2 ⟨hy.1, hn⟩
      have hxy_j : x ≡ y [ZMOD (q j : ℤ)] := hx_t.trans hy_t.symm
      have hxy_ℓ : x ≡ y [ZMOD (ℓ : ℤ)] := by
        simpa only [sub_add_cancel] using (hx_ℓ.trans hy_ℓ.symm).add_right (e j : ℤ)
      rw [Int.modEq_iff_dvd, Int.ofNat_dvd_left]
      exact hcop_jℓ.mul_dvd_of_dvd_of_dvd
        (Int.ofNat_dvd_left.mp (Int.modEq_iff_dvd.mp hxy_j))
        (Int.ofNat_dvd_left.mp (Int.modEq_iff_dvd.mp hxy_ℓ))
    let A : ℝ := ζ * (T : ℝ) / ((q j : ℝ) * (ℓ : ℝ))
    have hA_nn : 0 ≤ A := by positivity
    have hKt_le : (K_t : ℝ) ≤ A + 2 := by
      have hc1 : (K_t : ℝ) ≤ ((#(Finset.Icc uJ₀ vJ₀) / (q j * ℓ) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hKt_nat
      have hc2 : ((#(Finset.Icc uJ₀ vJ₀) / (q j * ℓ) : ℕ) : ℝ) ≤
          (#(Finset.Icc uJ₀ vJ₀) : ℝ) / ((q j : ℝ) * (ℓ : ℝ)) := by
        simpa only [Nat.cast_mul] using Nat.cast_div_le (m := #(Finset.Icc uJ₀ vJ₀))
          (n := q j * ℓ) (α := ℝ)
      have h1_le_prod : (1 : ℝ) ≤ (q j : ℝ) * (ℓ : ℝ) := by
        have h1j : (1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast (by omega : 1 ≤ q j)
        have h1ℓ : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
        simpa using mul_le_mul h1j h1ℓ zero_le_one (by positivity)
      have hc3 : (#(Finset.Icc uJ₀ vJ₀) : ℝ) / ((q j : ℝ) * (ℓ : ℝ)) ≤ A + 1 := by
        calc (#(Finset.Icc uJ₀ vJ₀) : ℝ) / ((q j : ℝ) * (ℓ : ℝ))
            ≤ (ζ * (T : ℝ) + 1) / ((q j : ℝ) * (ℓ : ℝ)) :=
              div_le_div_of_nonneg_right hJ₀_card (by positivity)
          _ = A + 1 / ((q j : ℝ) * (ℓ : ℝ)) := by dsimp [A]; rw [add_div]
          _ ≤ A + 1 := add_le_add le_rfl ((div_le_one (by positivity)).mpr h1_le_prod)
      linarith only [hc1, hc2, hc3]
    have hquad_le : (K_t : ℝ) + (K_t : ℝ) ^ 2 ≤ A ^ 2 + 5 * A + 6 := by
      have hKt_nn : (0 : ℝ) ≤ (K_t : ℝ) := Nat.cast_nonneg K_t
      have hsq : (K_t : ℝ) ^ 2 ≤ (A + 2) ^ 2 :=
        pow_le_pow_left₀ hKt_nn hKt_le 2
      linarith only [hKt_le, hsq, show (A + 2) ^ 2 = A ^ 2 + 4 * A + 4 by ring]
    let Tq : ℝ := (T : ℝ) / (q j : ℝ)
    have hTq_pos : 0 < Tq := div_pos hT_pos hqj_pos
    have hterm_5A : 5 * A ≤ (5 / 8000) * ζ * Tq := by
      have hℓ_gt : (8000 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ8
      have hinv : 1 / (ℓ : ℝ) ≤ 1 / 8000 :=
        one_div_le_one_div_of_le (by norm_num) hℓ_gt.le
      have heq : 5 * A = 5 * ζ * Tq * (1 / (ℓ : ℝ)) := by dsimp [A, Tq]; ring
      rw [heq]
      linarith only [mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 5 * ζ * Tq)]
    let Q : ℕ := primeProd q k
    have hQ_pos_nat : 0 < Q := primeProd_pos fun ν hν ↦
      ((primeGrowthSeq_iff.mp hq).1 ν (Finset.Icc_subset_Icc_right hkN hν)).pos
    have hqj_le_Q : (q j : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hQ_pos_nat
        (dvd_primeProd q (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    have hterm_6 : (6 : ℝ) ≤ (6 / 1000) * ζ * Tq := by
      have hqj_le : (q j : ℝ) ≤ (ζ / 1000) * (T : ℝ) :=
        (hqj_le_Q.trans hQT).trans (mul_le_mul_of_nonneg_right hη_1000 hT_pos.le)
      have h1 : 1 ≤ (ζ / 1000) * Tq := by
        have hd := (div_le_div_iff_of_pos_right hqj_pos).mpr hqj_le
        rwa [div_self hqj_pos.ne', mul_div_assoc] at hd
      linarith only [h1]
    have hterm_A2 : A ^ 2 ≤ (1 / 384) * ζ * Tq := by
      have hQℓ_gt : η * (T : ℝ) < (Q : ℝ) * (ℓ : ℝ) := by
        simpa only [Q, ℓ, primeProd_succ, Nat.cast_mul] using hQ_succ hk_case.1
      have hℓ_gt_Q4 : Cstar * (Q : ℝ) ^ 4 < (ℓ : ℝ) :=
        (primeGrowthSeq_iff.mp hq).2.2.2.2 k hk1 hk_case.1
      have hq0_pos : 0 < q₀ := by linarith only [hq0_8000]
      have hCstar_pos : 0 < Cstar := lt_trans (by positivity) hCstar_gt
      have hq0_qj : q₀ ≤ (q j : ℝ) := ((primeGrowthSeq_iff.mp hq).2.2.1 j hjN).le
      have hq0_Q : q₀ ≤ (Q : ℝ) := hq0_qj.trans hqj_le_Q
      have hq0_pow : q₀ ^ 4 ≤ (q j : ℝ) * (Q : ℝ) ^ 3 := by
        rw [show q₀ ^ 4 = q₀ * q₀ ^ 3 by ring]
        exact mul_le_mul hq0_qj (pow_le_pow_left₀ hq0_pos.le hq0_Q 3) (by positivity)
          hqj_pos.le
      have h96_base : 96 ≤ Cstar * ζ * η * q₀ ^ 4 :=
        ((div_lt_iff₀ (by positivity)).mp hCstar_gt).le.trans_eq (by ring)
      have h96_Q3 : 96 ≤ Cstar * ζ * η * ((q j : ℝ) * (Q : ℝ) ^ 3) :=
        h96_base.trans (mul_le_mul_of_nonneg_left hq0_pow (by positivity))
      have h96_Qℓ : 96 * ((Q : ℝ) * (ℓ : ℝ)) ≤ ζ * η * (q j : ℝ) * (ℓ : ℝ) ^ 2 := by
        calc
          96 * ((Q : ℝ) * (ℓ : ℝ))
              ≤ (Cstar * ζ * η * ((q j : ℝ) * (Q : ℝ) ^ 3)) * ((Q : ℝ) * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right h96_Q3 (by positivity)
          _ = (Cstar * (Q : ℝ) ^ 4) * (ζ * η * (q j : ℝ) * (ℓ : ℝ)) := by ring
          _ ≤ (ℓ : ℝ) * (ζ * η * (q j : ℝ) * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hℓ_gt_Q4.le (by positivity)
          _ = ζ * η * (q j : ℝ) * (ℓ : ℝ) ^ 2 := by ring
      have h96_ηT : η * (96 * (T : ℝ)) ≤ η * (ζ * (q j : ℝ) * (ℓ : ℝ) ^ 2) := by
        have hstep : 96 * (η * (T : ℝ)) ≤ ζ * η * (q j : ℝ) * (ℓ : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_left hQℓ_gt.le (by norm_num)).trans h96_Qℓ
        linarith only [hstep]
      have h96_T : 96 * (T : ℝ) ≤ ζ * (q j : ℝ) * (ℓ : ℝ) ^ 2 :=
        le_of_mul_le_mul_left h96_ηT hη_pos
      have hA2_ζ3 : A ^ 2 ≤ (ζ ^ 3 / 96) * Tq := by
        dsimp [A, Tq]
        rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          (ζ * (T : ℝ)) ^ 2 * (96 * (q j : ℝ))
              = (96 * (T : ℝ)) * ((q j : ℝ) * ζ ^ 2 * (T : ℝ)) := by ring
          _ ≤ (ζ * (q j : ℝ) * (ℓ : ℝ) ^ 2) * ((q j : ℝ) * ζ ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right h96_T (by positivity)
          _ = ζ ^ 3 * (T : ℝ) * ((q j : ℝ) * (ℓ : ℝ)) ^ 2 := by ring
      have hζ2_le : ζ ^ 2 ≤ 1 / 4 := by
        calc
          ζ ^ 2 = ζ * ζ := sq ζ
          _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hζ_half hζ_half hζ_pos.le (by norm_num)
          _ = 1 / 4 := by norm_num
      have hζ3_le : (ζ ^ 3 / 96) * Tq ≤ (1 / 384) * ζ * Tq := by
        have hmul := mul_le_mul_of_nonneg_left hζ2_le (by positivity : 0 ≤ ζ * Tq / 96)
        calc
          (ζ ^ 3 / 96) * Tq = (ζ * Tq / 96) * ζ ^ 2 := by ring
          _ ≤ (ζ * Tq / 96) * (1 / 4) := hmul
          _ = (1 / 384) * ζ * Tq := by ring
      exact hA2_ζ3.trans hζ3_le
    have hζTq_pos : 0 < ζ * Tq := mul_pos hζ_pos hTq_pos
    linarith only [hquad_le, hterm_A2, hterm_5A, hterm_6, hζTq_pos]
  · have hG0_eq : G_0 = G := by
      ext x; rw [hG0_mem]
      exact ⟨fun h ↦ h.1, fun hxG ↦ ⟨hxG, fun h ↦ (hk_case h).elim⟩⟩
    have hKt0 : K_t = 0 := by simp [K_t, hG0_eq]
    rw [hKt0, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    positivity

end Papers.arxiv_2609_38865
