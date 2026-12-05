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
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2605_15774.Defs
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness Assumptions (`MMA_p`, `HMP_n`), Exponent Hiding, and Hybrid Transitions

This module formalizes Section 3.2 (Assumptions 1 and 2, `main.tex:323-358`), Proposition 2
(*Exponent Hiding by Regulators*, `main.tex:501-507`), and the valid hybrid transitions
`G₀ → G₁` and `G₂ → G₃` from Section 3.3 (`main.tex:400-438`) of Mostefa Kara,
*"Beyond Controlled Noise: Achieving Symmetric FHE through Dynamic Position Shifting"*
(`arXiv:2605.15774`).

## Main definitions

- `mmaRealPMF`, `mmaIdealPMF`, `mmaAdvantage`: Assumption 1 (`MMA_p`, `main.tex:328-338`).
- `hmpRealPMF`, `hmpIdealPMF`, `hmpAdvantage`: Assumption 2 (`HMP_n`, `main.tex:344-358`).
- `game2PMF`: the independent-fragment ciphertext distribution from hybrid Game `G₂`
  (`main.tex:421-438`).

## Main results

- `card_range_mod_eq_bounds`, `card_affine_mod_eq_zero_le`: modular residue counting over an
  arbitrary integer interval `[R₁, R₁ + Δ)`.
- `mmaRealPMF_eq_mmaIdealPMF`, `mmaAdvantage_eq_zero`, `mma_holds_unconditionally`:
  `MMA_p` holds unconditionally with zero distinguishing advantage against any adversary.
- `dist_hmpRealPMF_hmpIdealPMF_le`, `hmpAdvantage_le`, `hmp_holds_unconditionally`:
  the total-variation distance between `x + r · p mod n` and `Unif(ℤ_n)` is at most
  `1 / p + q / Δ`, so `HMP_n` holds unconditionally against all adversaries when `Δ ≥ 2^(2λ)`
  and `q = O(2^λ)`.
- `single_regulator_perfect_hiding`, `regulators_perfect_exponent_hiding`:
  Proposition 2 holds unconditionally (information-theoretically) when `(a₁,a₂,a₃,b₁,b₂,b₃)` are
  sampled uniformly from `(ℤ_p^*)⁶`.
- `game0_eq_game1`, `game2_eq_game3`: exact invariance of the `G₀ → G₁` and `G₂ → G₃` hybrid
  transitions.
-/

public section

namespace Papers.arxiv_2605_15774

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Affine Modular Counting over Intervals `[R₁, R₁ + Δ)` -/

/-- The number of indices `j ∈ Fin Δ` for which `(R₁ + j : ZMod q) = t` lies in
`{Δ / q, Δ / q + 1}`. -/
theorem card_range_mod_eq_bounds (q R₁ Δ : ℕ) (hq : 0 < q) (t : ZMod q) :
    let s := (Finset.univ : Finset (Fin Δ)).filter (fun j ↦ ((R₁ + j.val : ℕ) : ZMod q) = t)
    Δ / q ≤ s.card ∧ s.card ≤ Δ / q + 1 := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  intro s
  set Q := Δ / q
  set R := Δ % q
  have hdiv : q * Q + R = Δ := Nat.div_add_mod Δ q
  have hR : R < q := Nat.mod_lt Δ hq
  -- Unique residue `u ∈ Fin q` such that `(R₁ + u : ZMod q) = t`.
  let u : ℕ := (t - (R₁ : ZMod q)).val
  have hu_lt : u < q := ZMod.val_lt _
  have hu_eq : ((R₁ + u : ℕ) : ZMod q) = t := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
  -- Characterize membership in `s` as `j.val % q = u`.
  have hmem : ∀ j : Fin Δ, j ∈ s ↔ j.val % q = u := by
    intro j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      have hsub : (j.val : ZMod q) = t - (R₁ : ZMod q) := by
        rw [Nat.cast_add] at hj
        exact eq_sub_of_add_eq' hj
      have hcast : ((j.val % q : ℕ) : ZMod q) = (u : ZMod q) := by
        rw [ZMod.natCast_mod, hsub, ZMod.natCast_zmod_val]
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
      rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hq), Nat.mod_eq_of_lt hu_lt] at hmod
    · intro hj
      rw [Nat.cast_add, ← ZMod.natCast_mod j.val q, hj, ← Nat.cast_add, hu_eq]
  -- Lower bound: `k ↦ k * q + u` embeds `Fin Q` into `s`.
  have hlower : Q ≤ s.card := by
    let f : Fin Q → Fin Δ := fun k ↦
      ⟨k.val * q + u, by
        have hk : k.val + 1 ≤ Q := k.isLt
        nlinarith⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hval : a.val * q + u = b.val * q + u := congrArg Fin.val hab
      have hmul : a.val * q = b.val * q := Nat.add_right_cancel hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq hmul)
    have hsub : Finset.image f Finset.univ ⊆ s := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
      rw [hmem]
      simp only [f, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu_lt]
    calc
      Q = (Finset.univ : Finset (Fin Q)).card := (Fintype.card_fin Q).symm
      _ = (Finset.image f Finset.univ).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ s.card := Finset.card_le_card hsub
  -- Upper bound: `j ↦ j.val / q` embeds `s` into `Fin (Q + 1)`.
  have hupper : s.card ≤ Q + 1 := by
    let g : Fin Δ → ℕ := fun j ↦ j.val / q
    have hg_inj : Set.InjOn g s := by
      intro a ha b hb hab
      have ha' := (hmem a).mp ha
      have hb' := (hmem b).mp hb
      have hqeq : a.val / q = b.val / q := hab
      apply Fin.ext
      have hda := Nat.div_add_mod a.val q
      have hdb := Nat.div_add_mod b.val q
      nlinarith
    have hsub : Finset.image g s ⊆ Finset.range (Q + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      have hjlt : j.val < Δ := j.isLt
      have hdiv_le : j.val / q ≤ Q := Nat.div_le_div_right (le_of_lt hjlt)
      change j.val / q < Q + 1
      omega
    calc
      s.card = (Finset.image g s).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Finset.range (Q + 1)).card := Finset.card_le_card hsub
      _ = Q + 1 := Finset.card_range (Q + 1)
  exact ⟨hlower, hupper⟩

/-- Upper bound `card {j : Fin Δ | (R₁ + j : ZMod q) = t} ≤ Δ / q + 1`. -/
theorem card_range_mod_eq_le (q R₁ Δ : ℕ) (hq : 0 < q) (t : ZMod q) :
    ((Finset.univ : Finset (Fin Δ)).filter
      (fun j ↦ ((R₁ + j.val : ℕ) : ZMod q) = t)).card ≤ Δ / q + 1 :=
  (card_range_mod_eq_bounds q R₁ Δ hq t).2

/-- Affine modular zero count: when `Nat.Coprime b q`, at most `Δ / q + 1` indices `j ∈ Fin Δ`
satisfy `q ∣ a + b * (R₁ + j)`. -/
theorem card_affine_mod_eq_zero_le (q R₁ Δ a b : ℕ) (hq : 0 < q) (hb : Nat.Coprime b q) :
    ((Finset.univ : Finset (Fin Δ)).filter
      (fun j ↦ q ∣ a + b * (R₁ + j.val))).card ≤ Δ / q + 1 := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let bu : (ZMod q)ˣ := ZMod.unitOfCoprime b hb
  have hbu : (bu : ZMod q) = (b : ZMod q) := ZMod.coe_unitOfCoprime b hb
  let t : ZMod q := -(a : ZMod q) * ((bu⁻¹ : (ZMod q)ˣ) : ZMod q)
  have hfilt :
      (Finset.univ : Finset (Fin Δ)).filter (fun j ↦ q ∣ a + b * (R₁ + j.val)) =
        (Finset.univ : Finset (Fin Δ)).filter (fun j ↦ ((R₁ + j.val : ℕ) : ZMod q) = t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_add a (b * (R₁ + j.val)), Nat.cast_mul b (R₁ + j.val), ← hbu]
    constructor
    · intro h
      have h1 : (bu : ZMod q) * ((R₁ + j.val : ℕ) : ZMod q) = -(a : ZMod q) :=
        eq_neg_of_add_eq_zero_right h
      calc
        ((R₁ + j.val : ℕ) : ZMod q)
            = ((bu⁻¹ : (ZMod q)ˣ) : ZMod q) * ((bu : ZMod q) * ((R₁ + j.val : ℕ) : ZMod q)) := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = ((bu⁻¹ : (ZMod q)ˣ) : ZMod q) * (-(a : ZMod q)) := by rw [h1]
        _ = t := by simp only [t, mul_comm]
    · intro h
      rw [h]
      have : (bu : ZMod q) * t = -(a : ZMod q) := by
        simp only [t]
        calc
          (bu : ZMod q) * (-(a : ZMod q) * ((bu⁻¹ : (ZMod q)ˣ) : ZMod q))
              = -(a : ZMod q) * ((bu : ZMod q) * ((bu⁻¹ : (ZMod q)ˣ) : ZMod q)) := by ring
          _ = -(a : ZMod q) * 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = -(a : ZMod q) := mul_one _
      rw [this, add_neg_cancel]
  rw [hfilt]
  exact card_range_mod_eq_le q R₁ Δ hq t

/-- Real-valued bound on the affine zero fraction:
`((Δ / q + 1 : ℕ) : ℝ) / Δ ≤ 1 / q + 1 / Δ`. -/
theorem div_add_one_div_le (q Δ : ℕ) (hq : 0 < q) (hΔ : 0 < Δ) :
    (((Δ / q + 1 : ℕ) : ℝ)) / (Δ : ℝ) ≤ 1 / (q : ℝ) + 1 / (Δ : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hmul : ((Δ / q : ℕ) : ℝ) * (q : ℝ) ≤ (Δ : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self Δ q
  have hdiv : ((Δ / q : ℕ) : ℝ) / (Δ : ℝ) ≤ 1 / (q : ℝ) := by
    rw [div_le_div_iff₀ hΔR hqR, one_mul]
    exact hmul
  rw [Nat.cast_add, Nat.cast_one, add_div]
  linarith

/-! ### Assumption 1: Multiplicative Masking Assumption (`MMA_p`, `main.tex:328-338`) -/

/-- Real distribution of Assumption 1 (`MMA_p`, `main.tex:330`): `u · kᵢ mod p` for uniform
`u ←$ ℤ_p^*`. -/
noncomputable def mmaRealPMF (P : Params) (kᵢ : (ZMod P.p)ˣ) : PMF (ZMod P.p)ˣ := by
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  exact (PMF.uniformOfFintype (ZMod P.p)ˣ).map (fun u ↦ u * kᵢ)

/-- Ideal distribution of Assumption 1 (`MMA_p`, `main.tex:335`): uniform `v ←$ ℤ_p^*`. -/
noncomputable def mmaIdealPMF (P : Params) : PMF (ZMod P.p)ˣ := by
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  exact PMF.uniformOfFintype (ZMod P.p)ˣ

/-- Distinguishing advantage of an arbitrary (possibly randomized, possibly unbounded) adversary
`A` against `MMA_p` (`main.tex:332-336`). -/
noncomputable def mmaAdvantage (P : Params) (kᵢ : (ZMod P.p)ˣ)
    (A : (ZMod P.p)ˣ → PMF Bool) : ℝ≥0 :=
  Game.advantage ((mmaRealPMF P kᵢ).bind A) ((mmaIdealPMF P).bind A)

/-- Multiplication by any fixed `kᵢ ∈ ℤ_p^*` is a bijection on `ℤ_p^*`, so the `MMA_p` real and
ideal distributions are identical (`main.tex:341`). -/
theorem mmaRealPMF_eq_mmaIdealPMF (P : Params) (kᵢ : (ZMod P.p)ˣ) :
    mmaRealPMF P kᵢ = mmaIdealPMF P := by
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  unfold mmaRealPMF mmaIdealPMF
  dsimp only
  have hf : (fun u : (ZMod P.p)ˣ ↦ u * kᵢ) = ⇑(Equiv.mulRight kᵢ) := rfl
  rw [hf]
  exact PMF.uniformOfFintype_map_equiv (Equiv.mulRight kᵢ)

/-- `MMA_p` advantage is identically zero for every adversary `A` (even unbounded). -/
theorem mmaAdvantage_eq_zero (P : Params) (kᵢ : (ZMod P.p)ˣ)
    (A : (ZMod P.p)ˣ → PMF Bool) :
    mmaAdvantage P kᵢ A = 0 := by
  unfold mmaAdvantage
  rw [mmaRealPMF_eq_mmaIdealPMF, Game.advantage_self]

/-- Assumption 1 (`MMA_p`) holds unconditionally for every parameter family and every adversary
family. -/
theorem mma_holds_unconditionally (F : PrimeFamily)
    (kᵢ : ∀ l, (ZMod (F.params l).p)ˣ)
    (A : ∀ l, (ZMod (F.params l).p)ˣ → PMF Bool) :
    Negligible (fun l ↦ mmaAdvantage (F.params l) (kᵢ l) (A l)) := by
  have hzero : (fun l ↦ mmaAdvantage (F.params l) (kᵢ l) (A l)) = fun _ ↦ 0 := by
    funext l
    exact mmaAdvantage_eq_zero (F.params l) (kᵢ l) (A l)
  rw [hzero]
  exact negligible_zero

/-! ### Assumption 2: Hidden Modulus Indistinguishability (`HMP_n`, `main.tex:344-358`) -/

/-- Real distribution of Assumption 2 (`HMP_n`, `main.tex:346-349`):
`c = x + r · p mod n` for uniform `x ←$ ℤ_p^*` and uniform `r ←$ [R₁, R₂)`. -/
noncomputable def hmpRealPMF (P : Params) : PMF (ZMod P.n) := by
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  have _ := P.nonemptyFinΔ
  exact (PMF.uniformOfFintype ((ZMod P.p)ˣ × Fin P.Δ)).map
    (fun xr ↦ (((xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p : ℕ) : ZMod P.n))

/-- Ideal distribution of Assumption 2 (`HMP_n`, `main.tex:355`): uniform `w ←$ ℤ_n`. -/
noncomputable def hmpIdealPMF (P : Params) : PMF (ZMod P.n) := by
  have : NeZero P.n := ⟨Nat.ne_of_gt P.n_pos⟩
  exact PMF.uniformOfFintype (ZMod P.n)

/-- Distinguishing advantage of an arbitrary (possibly unbounded) adversary `A` against `HMP_n`
(`main.tex:352-356`). -/
noncomputable def hmpAdvantage (P : Params) (A : ZMod P.n → PMF Bool) : ℝ≥0 :=
  Game.advantage ((hmpRealPMF P).bind A) ((hmpIdealPMF P).bind A)

/-- For Boolean games, `Game.advantage` equals total variation distance `dist`. -/
theorem coe_game_advantage_eq_dist (g₁ g₂ : Game) :
    (Game.advantage g₁ g₂ : ℝ) = dist g₁ g₂ := by
  rw [Game.coe_advantage, PMF.dist_eq, Fintype.sum_bool]
  have h1 : (g₁ false).toReal = 1 - (g₁ true).toReal := by
    have hsum : (g₁ true).toReal + (g₁ false).toReal = 1 := by
      have ht := g₁.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at ht
      have hne1 : g₁ true ≠ ⊤ := PMF.apply_ne_top g₁ true
      have hne2 : g₁ false ≠ ⊤ := PMF.apply_ne_top g₁ false
      have := congrArg ENNReal.toReal ht
      rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at this
      exact this
    linarith
  have h2 : (g₂ false).toReal = 1 - (g₂ true).toReal := by
    have hsum : (g₂ true).toReal + (g₂ false).toReal = 1 := by
      have ht := g₂.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at ht
      have hne1 : g₂ true ≠ ⊤ := PMF.apply_ne_top g₂ true
      have hne2 : g₂ false ≠ ⊤ := PMF.apply_ne_top g₂ false
      have := congrArg ENNReal.toReal ht
      rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at this
      exact this
    linarith
  rw [h1, h2]
  have hneg : |(1 - (g₁ true).toReal) - (1 - (g₂ true).toReal)| =
      |(g₁ true).toReal - (g₂ true).toReal| := by
    have : (1 - (g₁ true).toReal) - (1 - (g₂ true).toReal) =
        -((g₁ true).toReal - (g₂ true).toReal) := by ring
    rw [this, abs_neg]
  rw [hneg]
  have hs1 : (Game.succProbability g₁ : ℝ) = (g₁ true).toReal := rfl
  have hs2 : (Game.succProbability g₂ : ℝ) = (g₂ true).toReal := rfl
  rw [hs1, hs2]
  ring

/-- Helper: exact real-valued probability mass of `hmpRealPMF P` at `w : ZMod P.n`. -/
private theorem hmpRealPMF_toReal (P : Params) (w : ZMod P.n) :
    let _ : NeZero P.p := ⟨P.p_prime.ne_zero⟩
    let _ : NeZero P.q := ⟨P.q_prime.ne_zero⟩
    let _ : NeZero P.n := ⟨Nat.ne_of_gt P.n_pos⟩
    let wp : ZMod P.p := (w.val : ZMod P.p)
    let wq : ZMod P.q := (w.val : ZMod P.q)
    let pu : (ZMod P.q)ˣ := ZMod.unitOfCoprime P.p P.coprime_pq
    let t : ZMod P.q := (wq - (wp.val : ZMod P.q)) * ((pu⁻¹ : (ZMod P.q)ˣ) : ZMod P.q)
    let cnt : ℕ := ((Finset.univ : Finset (Fin P.Δ)).filter
      (fun j ↦ ((P.R₁ + j.val : ℕ) : ZMod P.q) = t)).card
    ((hmpRealPMF P) w).toReal =
      if wp = 0 then 0 else (cnt : ℝ) / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  have _ := P.nonemptyFinΔ
  intro _ _ _ wp wq pu t cnt
  let f : (ZMod P.p)ˣ × Fin P.Δ → ZMod P.n :=
    fun xr ↦ (((xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p : ℕ) : ZMod P.n)
  have happly : (hmpRealPMF P) w =
      (Nat.card {xr : (ZMod P.p)ˣ × Fin P.Δ // f xr = w} : ℝ≥0∞) /
        (Fintype.card ((ZMod P.p)ˣ × Fin P.Δ) : ℝ≥0∞) := by
    unfold hmpRealPMF
    exact PMF.uniformOfFintype_map_apply f w
  have hcard_units : Fintype.card (ZMod P.p)ˣ = P.p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime P.p_prime]
  have hcard_dom : Fintype.card ((ZMod P.p)ˣ × Fin P.Δ) = (P.p - 1) * P.Δ := by
    rw [Fintype.card_prod, hcard_units, Fintype.card_fin]
  have hpu : (pu : ZMod P.q) = (P.p : ZMod P.q) := ZMod.coe_unitOfCoprime P.p P.coprime_pq
  -- Characterize `f xr = w` via CRT modulo `p` and `q`.
  have hcrt : ∀ xr : (ZMod P.p)ˣ × Fin P.Δ,
      f xr = w ↔ (xr.1 : ZMod P.p) = wp ∧ ((P.R₁ + xr.2.val : ℕ) : ZMod P.q) = t := by
    intro xr
    have hmod_iff : f xr = w ↔
        (xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p ≡ w.val [MOD P.p * P.q] := by
      have hw : (w.val : ZMod P.n) = w := ZMod.natCast_zmod_val w
      have h1 : f xr = w ↔
          (xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p ≡ w.val [MOD P.n] := by
        simpa only [f, hw] using
          (ZMod.natCast_eq_natCast_iff
            ((xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p) w.val P.n)
      exact h1.trans (by
        change ((xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p) % P.n = w.val % P.n ↔
          ((xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p) % (P.p * P.q) = w.val % (P.p * P.q)
        have hn := P.n_eq
        generalize w.val = wv
        rw [hn])
    rw [hmod_iff, ← Nat.modEq_and_modEq_iff_modEq_mul P.coprime_pq]
    have hmodp :
        ((xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p ≡ w.val [MOD P.p]) ↔
          (xr.1 : ZMod P.p) = wp := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
        add_zero, wp]
    rw [hmodp]
    constructor
    · rintro ⟨hp_eq, hq_eq⟩
      refine ⟨hp_eq, ?_⟩
      have hqZ : (((xr.1 : ZMod P.p).val + P.sampleRange xr.2 * P.p : ℕ) : ZMod P.q) = wq :=
        (ZMod.natCast_eq_natCast_iff _ _ P.q).mpr hq_eq
      rw [hp_eq, Nat.cast_add, Nat.cast_mul, P.sampleRange_eq, ← hpu] at hqZ
      have h1 : ((P.R₁ + xr.2.val : ℕ) : ZMod P.q) * (pu : ZMod P.q) = wq - (wp.val : ZMod P.q) :=
        eq_sub_of_add_eq' hqZ
      calc
        ((P.R₁ + xr.2.val : ℕ) : ZMod P.q)
            = (((P.R₁ + xr.2.val : ℕ) : ZMod P.q) * (pu : ZMod P.q)) *
                ((pu⁻¹ : (ZMod P.q)ˣ) : ZMod P.q) := by
              rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = t := by rw [h1]
    · rintro ⟨hp_eq, hq_eq⟩
      refine ⟨hp_eq, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      rw [hp_eq, Nat.cast_add, Nat.cast_mul, P.sampleRange_eq, hq_eq, ← hpu]
      simp only [t]
      calc
        (wp.val : ZMod P.q) +
            (wq - (wp.val : ZMod P.q)) * ((pu⁻¹ : (ZMod P.q)ˣ) : ZMod P.q) * (pu : ZMod P.q)
            = (wp.val : ZMod P.q) + (wq - (wp.val : ZMod P.q)) *
                (((pu⁻¹ : (ZMod P.q)ˣ) : ZMod P.q) * (pu : ZMod P.q)) := by ring
        _ = (wp.val : ZMod P.q) + (wq - (wp.val : ZMod P.q)) * 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = wq := by ring
  rw [happly, hcard_dom, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_mul]
  split_ifs with hwp0
  · have hemp : IsEmpty {xr : (ZMod P.p)ˣ × Fin P.Δ // f xr = w} := by
      refine ⟨fun ⟨xr, hxr⟩ ↦ ?_⟩
      have hp_eq := ((hcrt xr).mp hxr).1
      rw [hwp0] at hp_eq
      exact xr.1.ne_zero hp_eq
    have hcard0 : Nat.card {xr : (ZMod P.p)ˣ × Fin P.Δ // f xr = w} = 0 := by
      exact Nat.card_eq_zero.mpr (Or.inl hemp)
    rw [hcard0, Nat.cast_zero, zero_div]
  · let wpu : (ZMod P.p)ˣ := Units.mk0 wp hwp0
    have hcard_eq : Nat.card {xr : (ZMod P.p)ˣ × Fin P.Δ // f xr = w} = cnt := by
      have heq :
          {xr : (ZMod P.p)ˣ × Fin P.Δ // f xr = w} ≃
            {j : Fin P.Δ // ((P.R₁ + j.val : ℕ) : ZMod P.q) = t} :=
        { toFun := fun ⟨xr, hxr⟩ ↦ ⟨xr.2, ((hcrt xr).mp hxr).2⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨(wpu, j), (hcrt (wpu, j)).mpr ⟨rfl, hj⟩⟩
          left_inv := fun ⟨xr, hxr⟩ ↦ by
            apply Subtype.ext
            apply Prod.ext
            · apply Units.ext
              exact ((hcrt xr).mp hxr).1.symm
            · rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_eq]

/-- Total variation distance bound for Assumption 2 (`HMP_n`, `main.tex:344-358`):
`dist (hmpRealPMF P) (hmpIdealPMF P) ≤ 1 / p + q / Δ`. -/
theorem dist_hmpRealPMF_hmpIdealPMF_le (P : Params) :
    let _ : NeZero P.n := ⟨Nat.ne_of_gt P.n_pos⟩
    dist (hmpRealPMF P) (hmpIdealPMF P) ≤ 1 / (P.p : ℝ) + (P.q : ℝ) / (P.Δ : ℝ) := by
  intro _
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  have _ : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  have _ : NeZero P.q := ⟨P.q_prime.ne_zero⟩
  rw [PMF.dist_eq]
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.p_pos
  have hq_pos : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr P.q_pos
  have hΔ_pos : (0 : ℝ) < (P.Δ : ℝ) := Nat.cast_pos.mpr P.Δ_pos
  have hp1_pos : (0 : ℝ) < ((P.p - 1 : ℕ) : ℝ) := by
    have : 0 < P.p - 1 := by have := P.p_two_le; omega
    exact Nat.cast_pos.mpr this
  have hideal : ∀ w : ZMod P.n,
      ((hmpIdealPMF P) w).toReal = 1 / ((P.p : ℝ) * (P.q : ℝ)) := by
    intro w
    unfold hmpIdealPMF
    rw [PMF.uniformOfFintype_apply, ZMod.card, P.n_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_mul, one_div]
  -- Transfer the sum over `ZMod P.n` to `ZMod P.p × ZMod P.q` via CRT.
  let eCRT : ZMod P.n ≃ ZMod P.p × ZMod P.q :=
    (ZMod.ringEquivCongr P.n_eq).trans (ZMod.chineseRemainder P.coprime_pq) |>.toEquiv
  have heCRT_fst : ∀ w : ZMod P.n, (eCRT w).1 = (w.val : ZMod P.p) := by
    intro w
    calc
      (eCRT w).1 = (eCRT (w.val : ZMod P.n)).1 := by rw [ZMod.natCast_zmod_val]
      _ = (w.val : ZMod P.p) := by
          change ((ZMod.ringEquivCongr P.n_eq).trans (ZMod.chineseRemainder P.coprime_pq)
            (w.val : ZMod P.n)).1 = (w.val : ZMod P.p)
          simp only [map_natCast, Prod.fst_natCast]
  -- Pointwise bound at each `w : ZMod P.n`.
  have hpt : ∀ w : ZMod P.n,
      |((hmpRealPMF P) w).toReal - ((hmpIdealPMF P) w).toReal| ≤
        if (w.val : ZMod P.p) = 0 then
          1 / ((P.p : ℝ) * (P.q : ℝ))
        else
          1 / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) +
            (1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) - 1 / ((P.p : ℝ) * (P.q : ℝ))) := by
    intro w
    rw [hmpRealPMF_toReal P w, hideal w]
    split_ifs with hwp0
    · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    · set wp : ZMod P.p := (w.val : ZMod P.p)
      set wq : ZMod P.q := (w.val : ZMod P.q)
      set pu : (ZMod P.q)ˣ := ZMod.unitOfCoprime P.p P.coprime_pq
      set t : ZMod P.q := (wq - (wp.val : ZMod P.q)) * ((pu⁻¹ : (ZMod P.q)ˣ) : ZMod P.q)
      set cnt : ℕ := ((Finset.univ : Finset (Fin P.Δ)).filter
        (fun j ↦ ((P.R₁ + j.val : ℕ) : ZMod P.q) = t)).card
      have hbounds := card_range_mod_eq_bounds P.q P.R₁ P.Δ P.q_pos t
      -- Show `|(cnt : ℝ) / Δ - 1 / q| ≤ 1 / Δ`.
      have hcnt_abs : |(cnt : ℝ) / (P.Δ : ℝ) - 1 / (P.q : ℝ)| ≤ 1 / (P.Δ : ℝ) := by
        rw [abs_le]
        have hmul_le : ((P.Δ / P.q : ℕ) : ℝ) * (P.q : ℝ) ≤ (P.Δ : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self P.Δ P.q
        have hmul_gt : (P.Δ : ℝ) < ((P.Δ / P.q + 1 : ℕ) : ℝ) * (P.q : ℝ) := by
          have : P.Δ < (P.Δ / P.q + 1) * P.q := by
            have hd := Nat.div_add_mod P.Δ P.q
            have hm := Nat.mod_lt P.Δ P.q_pos
            nlinarith
          exact_mod_cast this
        have hlo : ((P.Δ / P.q : ℕ) : ℝ) ≤ (cnt : ℝ) := by exact_mod_cast hbounds.1
        have hhi : (cnt : ℝ) ≤ ((P.Δ / P.q + 1 : ℕ) : ℝ) := by exact_mod_cast hbounds.2
        constructor
        · have h1 : (1 : ℝ) / (P.q : ℝ) - (cnt : ℝ) / (P.Δ : ℝ) ≤ 1 / (P.Δ : ℝ) := by
            rw [sub_le_iff_le_add]
            have h2 : (P.Δ : ℝ) ≤ ((cnt : ℝ) + 1) * (P.q : ℝ) := by
              have : ((P.Δ / P.q + 1 : ℕ) : ℝ) ≤ (cnt : ℝ) + 1 := by
                rw [Nat.cast_add, Nat.cast_one]; linarith
              nlinarith
            have h3 : (1 : ℝ) / (P.q : ℝ) ≤ ((cnt : ℝ) + 1) / (P.Δ : ℝ) := by
              rw [div_le_div_iff₀ hq_pos hΔ_pos, one_mul]; exact h2
            rw [add_div] at h3
            linarith
          linarith
        · have h2 : (cnt : ℝ) / (P.Δ : ℝ) - 1 / (P.q : ℝ) ≤ 1 / (P.Δ : ℝ) := by
            have h3 : (cnt : ℝ) / (P.Δ : ℝ) ≤ (((P.Δ / P.q + 1 : ℕ) : ℝ)) / (P.Δ : ℝ) :=
              div_le_div_of_nonneg_right hhi hΔ_pos.le
            have h4 := div_add_one_div_le P.q P.Δ P.q_pos P.Δ_pos
            linarith
          exact h2
      have htri :
          |(cnt : ℝ) / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) - 1 / ((P.p : ℝ) * (P.q : ℝ))| ≤
            |(cnt : ℝ) / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) -
              1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ))| +
            |1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) - 1 / ((P.p : ℝ) * (P.q : ℝ))| :=
        abs_sub_le _ _ _
      have hpart1 :
          |(cnt : ℝ) / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) -
            1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ))| ≤
            1 / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) := by
        have hfac :
            (cnt : ℝ) / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) -
              1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) =
              (1 / ((P.p - 1 : ℕ) : ℝ)) * ((cnt : ℝ) / (P.Δ : ℝ) - 1 / (P.q : ℝ)) := by
          field_simp
        rw [hfac, abs_mul, abs_of_pos (by positivity)]
        calc
          1 / ((P.p - 1 : ℕ) : ℝ) * |(cnt : ℝ) / (P.Δ : ℝ) - 1 / (P.q : ℝ)|
              ≤ 1 / ((P.p - 1 : ℕ) : ℝ) * (1 / (P.Δ : ℝ)) :=
                mul_le_mul_of_nonneg_left hcnt_abs (by positivity)
          _ = 1 / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) := by ring
      have hpart2 :
          |1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) - 1 / ((P.p : ℝ) * (P.q : ℝ))| =
            1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) - 1 / ((P.p : ℝ) * (P.q : ℝ)) := by
        apply abs_of_nonneg
        have hle : ((P.p - 1 : ℕ) : ℝ) ≤ (P.p : ℝ) := by
          exact_mod_cast Nat.sub_le P.p 1
        have hmul : ((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ) ≤ (P.p : ℝ) * (P.q : ℝ) :=
          mul_le_mul_of_nonneg_right hle hq_pos.le
        have hdiv : 1 / ((P.p : ℝ) * (P.q : ℝ)) ≤ 1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hmul
        linarith
      linarith
  -- Sum the pointwise bound over `ZMod P.n` via `eCRT`.
  have hsum :
      ∑ w : ZMod P.n, |((hmpRealPMF P) w).toReal - ((hmpIdealPMF P) w).toReal| ≤
        2 / (P.p : ℝ) + (P.q : ℝ) / (P.Δ : ℝ) := by
    calc
      ∑ w : ZMod P.n, |((hmpRealPMF P) w).toReal - ((hmpIdealPMF P) w).toReal|
          ≤ ∑ w : ZMod P.n,
              if (eCRT w).1 = 0 then
                1 / ((P.p : ℝ) * (P.q : ℝ))
              else
                1 / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) +
                  (1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) - 1 / ((P.p : ℝ) * (P.q : ℝ))) := by
            apply Finset.sum_le_sum
            intro w _
            rw [heCRT_fst w]
            exact hpt w
      _ = ∑ xy : ZMod P.p × ZMod P.q,
            if xy.1 = 0 then
              1 / ((P.p : ℝ) * (P.q : ℝ))
            else
              1 / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) +
                (1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) - 1 / ((P.p : ℝ) * (P.q : ℝ))) := by
            exact Fintype.sum_equiv eCRT _ _ (fun _ ↦ rfl)
      _ = ∑ x : ZMod P.p, ∑ _y : ZMod P.q,
            if x = 0 then
              1 / ((P.p : ℝ) * (P.q : ℝ))
            else
              1 / (((P.p - 1 : ℕ) : ℝ) * (P.Δ : ℝ)) +
                (1 / (((P.p - 1 : ℕ) : ℝ) * (P.q : ℝ)) - 1 / ((P.p : ℝ) * (P.q : ℝ))) :=
            Fintype.sum_prod_type _
      _ = 2 / (P.p : ℝ) + (P.q : ℝ) / (P.Δ : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
            have hcard0 : (Finset.univ.filter (fun x : ZMod P.p ↦ x = 0)).card = 1 := by
              rw [Finset.filter_eq']
              simp only [Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
            have hcardNe : (Finset.univ.filter (fun x : ZMod P.p ↦ ¬ x = 0)).card = P.p - 1 := by
              rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod P.p)),
                Finset.card_univ, ZMod.card]
            rw [hcard0, hcardNe]
            simp only [nsmul_eq_mul, Nat.cast_one, one_mul]
            have hp_sub : ((P.p - 1 : ℕ) : ℝ) = (P.p : ℝ) - 1 := by
              rw [Nat.cast_sub (by have := P.p_two_le; omega), Nat.cast_one]
            field_simp [hp_pos.ne', hq_pos.ne', hΔ_pos.ne', hp1_pos.ne']
            rw [hp_sub]
            ring
  have hqΔ : 0 ≤ (P.q : ℝ) / (P.Δ : ℝ) := by positivity
  calc
    (∑ a : ZMod P.n, |((hmpRealPMF P) a).toReal - ((hmpIdealPMF P) a).toReal|) / 2
        ≤ (2 / (P.p : ℝ) + (P.q : ℝ) / (P.Δ : ℝ)) / 2 :=
          div_le_div_of_nonneg_right hsum (by norm_num)
    _ = 1 / (P.p : ℝ) + ((P.q : ℝ) / (P.Δ : ℝ)) / 2 := by ring
    _ ≤ 1 / (P.p : ℝ) + (P.q : ℝ) / (P.Δ : ℝ) := by linarith

/-- Unconditional advantage bound for Assumption 2 (`HMP_n`) against every adversary `A` (bounded
or unbounded): `hmpAdvantage P A ≤ 1 / p + q / Δ`. -/
theorem hmpAdvantage_le (P : Params) (A : ZMod P.n → PMF Bool) :
    (hmpAdvantage P A : ℝ) ≤ 1 / (P.p : ℝ) + (P.q : ℝ) / (P.Δ : ℝ) := by
  have _ : NeZero P.n := ⟨Nat.ne_of_gt P.n_pos⟩
  unfold hmpAdvantage
  rw [coe_game_advantage_eq_dist]
  exact (PMF.dist_bind_le (hmpRealPMF P) (hmpIdealPMF P) A).trans
    (dist_hmpRealPMF_hmpIdealPMF_le P)

/-- Assumption 2 (`HMP_n`) holds unconditionally against every adversary family whenever
`q λ ≤ C * 2 ^ λ` and `Δ λ ≥ 2 ^ (2 * λ)` (which satisfies Section 3.1's `Δ ≥ 2 ^ λ`). -/
theorem hmp_holds_unconditionally (F : PrimeFamily) (C : ℕ)
    (hq_upper : ∀ l, 2 ≤ l → (F.params l).q ≤ C * 2 ^ l)
    (hΔ_quad : ∀ l, 2 ^ (2 * l) ≤ (F.params l).Δ)
    (A : ∀ l, ZMod (F.params l).n → PMF Bool) :
    Negligible (fun l ↦ hmpAdvantage (F.params l) (A l)) := by
  have hgeom : Negligible (fun l ↦ ((1 / 2 : ℝ≥0) ^ l)) :=
    negligible_geometric (by norm_num)
  have hscaled : Negligible (fun l ↦ ((2 + C : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ l)) :=
    hgeom.const_mul ((2 + C : ℕ) : ℝ≥0)
  refine negligible_of_eventually_le hscaled ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with l hl
  change (hmpAdvantage (F.params l) (A l) : ℝ) ≤
    (((2 + C : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ l) : ℝ≥0)
  have hbound := hmpAdvantage_le (F.params l) (A l)
  have hp_ge : (2 : ℝ) ^ (l - 1) ≤ ((F.params l).p : ℝ) := by
    exact_mod_cast F.p_ge l hl
  have hq_le : ((F.params l).q : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ l := by
    exact_mod_cast hq_upper l hl
  have hΔ_ge : (2 : ℝ) ^ (2 * l) ≤ ((F.params l).Δ : ℝ) := by
    exact_mod_cast hΔ_quad l
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := pow_pos (by norm_num) l
  have h2lm1_pos : (0 : ℝ) < (2 : ℝ) ^ (l - 1) := pow_pos (by norm_num) (l - 1)
  have h22l_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * l) := pow_pos (by norm_num) (2 * l)
  have hp_inv : 1 / ((F.params l).p : ℝ) ≤ 2 * ((1 / 2 : ℝ) ^ l) := by
    have h1 : 1 / ((F.params l).p : ℝ) ≤ 1 / (2 : ℝ) ^ (l - 1) :=
      one_div_le_one_div_of_le h2lm1_pos hp_ge
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (l - 1) = 2 * ((1 / 2 : ℝ) ^ l) := by
      have hpow : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
        cases l with
        | zero => omega
        | succ m => rw [Nat.add_sub_cancel, pow_succ, mul_comm]
      rw [one_div_pow, hpow]
      field_simp [h2lm1_pos.ne']
    linarith
  have hqΔ : ((F.params l).q : ℝ) / ((F.params l).Δ : ℝ) ≤ (C : ℝ) * ((1 / 2 : ℝ) ^ l) := by
    calc
      ((F.params l).q : ℝ) / ((F.params l).Δ : ℝ)
          ≤ ((C : ℝ) * (2 : ℝ) ^ l) / ((F.params l).Δ : ℝ) :=
            div_le_div_of_nonneg_right hq_le (Nat.cast_nonneg _)
      _ ≤ ((C : ℝ) * (2 : ℝ) ^ l) / (2 : ℝ) ^ (2 * l) :=
            div_le_div_of_nonneg_left (by positivity) h22l_pos hΔ_ge
      _ = (C : ℝ) * ((1 / 2 : ℝ) ^ l) := by
            rw [one_div_pow, two_mul, pow_add]
            field_simp [h2l_pos.ne']
  have hcoe : ((((2 + C : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ l) : ℝ≥0) : ℝ) =
      (2 + (C : ℝ)) * ((1 / 2 : ℝ) ^ l) := by
    push_cast
    ring
  rw [hcoe]
  linarith

/-! ### Proposition 2: Exponent Hiding by Regulators (`main.tex:501-507`) -/

/-- Single exponent regulator `tᵢ ≡ bᵢ · k^x (mod p)` is uniformly distributed on `ℤ_p^*` for
uniform `bᵢ ←$ ℤ_p^*`, completely independent of the base `k` and exponent `x`. -/
theorem single_regulator_perfect_hiding (P : Params) (k : (ZMod P.p)ˣ) (x : ℤ) :
    let _ := P.fintypeUnitsP
    have _ := P.nonemptyUnitsP
    (PMF.uniformOfFintype (ZMod P.p)ˣ).map (fun b ↦ b * k ^ x) =
      PMF.uniformOfFintype (ZMod P.p)ˣ := by
  intro _ _
  have hf : (fun b : (ZMod P.p)ˣ ↦ b * k ^ x) = ⇑(Equiv.mulRight (k ^ x)) := rfl
  rw [hf]
  exact PMF.uniformOfFintype_map_equiv (Equiv.mulRight (k ^ x))

/-- Explicit reparameterization of `(a₁, a₂, a₃, b₁, b₂, b₃)` transferring key generation from
`(k, e₁, e₂, e₃)` to `(k', e₁', e₂', e₃')` with identical output `KeyPair`. -/
private def reparamScalarNoise (P : Params) (k k' : (ZMod P.p)ˣ)
    (e₁ e₂ e₃ e₁' e₂' e₃' : ℤ) :
    ScalarNoiseRandomness P ≃ ScalarNoiseRandomness P where
  toFun s :=
    { a₁ := s.a₁ * k ^ e₁ * (k' ^ e₁')⁻¹
      a₂ := s.a₂ * k ^ e₂ * (k' ^ e₂')⁻¹
      a₃ := s.a₃ * k ^ e₃ * (k' ^ e₃')⁻¹
      b₁ := s.b₁ * k ^ (e₂ - 2 * e₁) * (k' ^ (e₂' - 2 * e₁'))⁻¹
      b₂ := s.b₂ * k ^ (e₃ - 2 * e₂) * (k' ^ (e₃' - 2 * e₂'))⁻¹
      b₃ := s.b₃ * k ^ (e₁ - 2 * e₃) * (k' ^ (e₁' - 2 * e₃'))⁻¹
      rk₁ := s.rk₁
      rk₂ := s.rk₂
      rk₃ := s.rk₃
      rt₁ := s.rt₁
      rt₂ := s.rt₂
      rt₃ := s.rt₃
      rt₄ := s.rt₄
      rt₅ := s.rt₅
      rt₆ := s.rt₆ }
  invFun s :=
    { a₁ := s.a₁ * k' ^ e₁' * (k ^ e₁)⁻¹
      a₂ := s.a₂ * k' ^ e₂' * (k ^ e₂)⁻¹
      a₃ := s.a₃ * k' ^ e₃' * (k ^ e₃)⁻¹
      b₁ := s.b₁ * k' ^ (e₂' - 2 * e₁') * (k ^ (e₂ - 2 * e₁))⁻¹
      b₂ := s.b₂ * k' ^ (e₃' - 2 * e₂') * (k ^ (e₃ - 2 * e₂))⁻¹
      b₃ := s.b₃ * k' ^ (e₁' - 2 * e₃') * (k ^ (e₁ - 2 * e₃))⁻¹
      rk₁ := s.rk₁
      rk₂ := s.rk₂
      rk₃ := s.rk₃
      rt₁ := s.rt₁
      rt₂ := s.rt₂
      rt₃ := s.rt₃
      rt₄ := s.rt₄
      rt₅ := s.rt₅
      rt₆ := s.rt₆ }
  left_inv s := by
    ext <;> dsimp only <;> group
  right_inv s := by
    ext <;> dsimp only <;> group

private theorem comm_unit_cancel {G : Type*} [CommGroup G] (x y z : G) :
    (x * y * z⁻¹) * z = x * y := by
  rw [mul_assoc, inv_mul_cancel, mul_one]

private theorem comm_cross_reparam {G : Type*} [CommGroup G]
    (a₂ b₂ a₁ k k' : G) (e₁ e₂ e₃ e₁' e₂' e₃' : ℤ) :
    (a₂ * k ^ e₂ * (k' ^ e₂')⁻¹) * (b₂ * k ^ (e₃ - 2 * e₂) * (k' ^ (e₃' - 2 * e₂'))⁻¹) *
      (a₁ * k ^ e₁ * (k' ^ e₁')⁻¹)⁻¹ * k' ^ (e₃' - e₁' - e₂') =
      (a₂ * b₂ * a₁⁻¹) * k ^ (e₃ - e₁ - e₂) := by
  have hk : k ^ e₂ * k ^ (e₃ - 2 * e₂) * (k ^ e₁)⁻¹ = k ^ (e₃ - e₁ - e₂) := by
    rw [← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
  have hk' : (k' ^ e₂')⁻¹ * (k' ^ (e₃' - 2 * e₂'))⁻¹ * k' ^ e₁' * k' ^ (e₃' - e₁' - e₂') = 1 := by
    rw [← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add]
    have : -e₂' + -(e₃' - 2 * e₂') + e₁' + (e₃' - e₁' - e₂') = 0 := by ring
    rw [this, zpow_zero]
  simp only [mul_inv, inv_inv]
  calc
    a₂ * k ^ e₂ * (k' ^ e₂')⁻¹ * (b₂ * k ^ (e₃ - 2 * e₂) * (k' ^ (e₃' - 2 * e₂'))⁻¹) *
        (a₁⁻¹ * (k ^ e₁)⁻¹ * k' ^ e₁') * k' ^ (e₃' - e₁' - e₂')
        = (a₂ * b₂ * a₁⁻¹) * (k ^ e₂ * k ^ (e₃ - 2 * e₂) * (k ^ e₁)⁻¹) *
            ((k' ^ e₂')⁻¹ * (k' ^ (e₃' - 2 * e₂'))⁻¹ * k' ^ e₁' * k' ^ (e₃' - e₁' - e₂')) := by
          ac_rfl
    _ = (a₂ * b₂ * a₁⁻¹) * k ^ (e₃ - e₁ - e₂) := by rw [hk, hk', mul_one]

private theorem comm_coeff_reparam {G : Type*} [CommGroup G]
    (a₁ a₃ b₃ k k' : G) (e₁ e₃ e₁' e₃' : ℤ) :
    (a₁ * k ^ e₁ * (k' ^ e₁')⁻¹) *
      ((a₃ * k ^ e₃ * (k' ^ e₃')⁻¹) ^ 2 *
        (b₃ * k ^ (e₁ - 2 * e₃) * (k' ^ (e₁' - 2 * e₃'))⁻¹))⁻¹ =
      a₁ * (a₃ ^ 2 * b₃)⁻¹ := by
  have hk : k ^ e₁ * ((k ^ e₃) ^ 2)⁻¹ * (k ^ (e₁ - 2 * e₃))⁻¹ = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add]
    have : e₁ + -(e₃ * (2 : ℕ)) + -(e₁ - 2 * e₃) = 0 := by ring
    rw [this, zpow_zero]
  have hk' : (k' ^ e₁')⁻¹ * (k' ^ e₃') ^ 2 * k' ^ (e₁' - 2 * e₃') = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add, ← zpow_add]
    have : -e₁' + e₃' * (2 : ℕ) + (e₁' - 2 * e₃') = 0 := by ring
    rw [this, zpow_zero]
  simp only [mul_inv, mul_pow, inv_pow, inv_inv]
  calc
    a₁ * k ^ e₁ * (k' ^ e₁')⁻¹ *
        (((a₃ ^ 2)⁻¹ * ((k ^ e₃) ^ 2)⁻¹ * (k' ^ e₃') ^ 2) *
          (b₃⁻¹ * (k ^ (e₁ - 2 * e₃))⁻¹ * k' ^ (e₁' - 2 * e₃')))
        = (a₁ * ((a₃ ^ 2)⁻¹ * b₃⁻¹)) *
            (k ^ e₁ * ((k ^ e₃) ^ 2)⁻¹ * (k ^ (e₁ - 2 * e₃))⁻¹) *
            ((k' ^ e₁')⁻¹ * (k' ^ e₃') ^ 2 * k' ^ (e₁' - 2 * e₃')) := by ac_rfl
    _ = a₁ * ((a₃ ^ 2)⁻¹ * b₃⁻¹) := by rw [hk, hk', mul_one, mul_one]

private theorem keyGenOfExponents_reparam (P : Params) (k k' : (ZMod P.p)ˣ)
    (e₁ e₂ e₃ e₁' e₂' e₃' : ℤ) (s : ScalarNoiseRandomness P) :
    keyGenOfExponents P k' e₁' e₂' e₃' (reparamScalarNoise P k k' e₁ e₂ e₃ e₁' e₂' e₃' s) =
      keyGenOfExponents P k e₁ e₂ e₃ s := by
  apply keyGenOfExponents_eq_of_units
  · exact comm_unit_cancel s.a₁ (k ^ e₁) (k' ^ e₁')
  · exact comm_unit_cancel s.a₂ (k ^ e₂) (k' ^ e₂')
  · exact comm_unit_cancel s.a₃ (k ^ e₃) (k' ^ e₃')
  · exact comm_unit_cancel s.b₁ (k ^ (e₂ - 2 * e₁)) (k' ^ (e₂' - 2 * e₁'))
  · exact comm_unit_cancel s.b₂ (k ^ (e₃ - 2 * e₂)) (k' ^ (e₃' - 2 * e₂'))
  · exact comm_unit_cancel s.b₃ (k ^ (e₁ - 2 * e₃)) (k' ^ (e₁' - 2 * e₃'))
  · simp only [reparamScalarNoise, Equiv.coe_fn_mk, scalarB4_eq]
    exact comm_cross_reparam s.a₂ s.b₂ s.a₁ k k' e₁ e₂ e₃ e₁' e₂' e₃'
  · simp only [reparamScalarNoise, Equiv.coe_fn_mk, scalarB5_eq]
    have h := comm_cross_reparam s.a₁ s.b₁ s.a₃ k k' e₃ e₁ e₂ e₃' e₁' e₂'
    have h1 : e₂' - e₁' - e₃' = e₂' - e₃' - e₁' := by ring
    have h2 : e₂ - e₁ - e₃ = e₂ - e₃ - e₁ := by ring
    rwa [h1, h2]
  · simp only [reparamScalarNoise, Equiv.coe_fn_mk, scalarB6_eq]
    exact comm_cross_reparam s.a₃ s.b₃ s.a₂ k k' e₂ e₃ e₁ e₂' e₃' e₁'
  · exact comm_coeff_reparam s.a₁ s.a₃ s.b₃ k k' e₁ e₃ e₁' e₃'
  · exact comm_coeff_reparam s.a₂ s.a₁ s.b₁ k k' e₂ e₁ e₂' e₁'
  · exact comm_coeff_reparam s.a₃ s.a₂ s.b₂ k k' e₃ e₂ e₃' e₂'
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **Proposition 2 (Exponent Hiding by Regulators, `main.tex:501-507`)**, strengthened to
unconditional information-theoretic hiding: when `(a₁, a₂, a₃, b₁, b₂, b₃)` are sampled uniformly
from `(ℤ_p^*)⁶`, the full key-generation output distribution (including all regulators
`t₁, …, t₆`, `d₁, d₂, d₃`, and position keys `k₁, k₂, k₃`) is strictly identical for any two
choices of secret base and exponents `(k, e₁, e₂, e₃)` and `(k', e₁', e₂', e₃')`. -/
theorem regulators_perfect_exponent_hiding (P : Params) (k k' : (ZMod P.p)ˣ)
    (e₁ e₂ e₃ e₁' e₂' e₃' : ℤ) :
    keyGenPMFOfExponents P k e₁ e₂ e₃ = keyGenPMFOfExponents P k' e₁' e₂' e₃' := by
  rw [keyGenPMFOfExponents_eq, keyGenPMFOfExponents_eq]
  have hcomp : keyGenOfExponents P k e₁ e₂ e₃ =
      keyGenOfExponents P k' e₁' e₂' e₃' ∘
        reparamScalarNoise P k k' e₁ e₂ e₃ e₁' e₂' e₃' := by
    funext s
    exact (keyGenOfExponents_reparam P k k' e₁ e₂ e₃ e₁' e₂' e₃' s).symm
  rw [hcomp, ← PMF.map_comp,
    PMF.uniformOfFintype_map_equiv (reparamScalarNoise P k k' e₁ e₂ e₃ e₁' e₂' e₃')]

/-! ### Valid Hybrid Transitions `G₀ → G₁` and `G₂ → G₃` (`main.tex:400-438`) -/

/-- Hybrid transition `G₀ → G₁` (`main.tex:409-417`): re-randomizing the fragments `(u₁, u₂)` and
noises `(r₁', r₂', r₃')` subject to `u₁ + u₂ + u₃ = m` produces the identical ciphertext
distribution (zero distinguishing advantage). -/
theorem game0_eq_game1 (P : Params) (sk : SecretKey) (m : ZMod P.p) :
    let _ := P.fintypeUnitsP
    have _ := P.nonemptyUnitsP
    have _ := P.nonemptyFinΔ
    encPMF P sk m =
      (PMF.uniformOfFintype (((ZMod P.p)ˣ × (ZMod P.p)ˣ) × (Fin P.Δ × Fin P.Δ × Fin P.Δ))).map
        (fun x ↦ enc P sk m ((EncRandomness.equivProd P).symm x)) := by
  intro _ _ _
  rw [encPMF_eq, ← PMF.uniformOfFintype_map_equiv (EncRandomness.equivProd P).symm, PMF.map_comp]
  rfl

/-- Ciphertext distribution in hybrid Game `G₂` (`main.tex:421-423`): independent uniform
`v₁, v₂, v₃ ←$ ℤ_p^*` combined with independent masking noises `r₁, r₂, r₃ ←$ [R₁, R₂)`. -/
noncomputable def game2PMF (P : Params) : PMF Ciphertext := by
  let _ := P.fintypeUnitsP
  have _ := P.nonemptyUnitsP
  have _ := P.nonemptyFinΔ
  exact (PMF.uniformOfFintype
      (((ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ) × (Fin P.Δ × Fin P.Δ × Fin P.Δ))).map
    (fun x ↦
      { c₁ := maskModN P x.1.1 x.2.1
        c₂ := maskModN P x.1.2.1 x.2.2.1
        c₃ := maskModN P x.1.2.2 x.2.2.2 })

/-- Hybrid transition `G₂ → G₃` (`main.tex:434-438`): resampling the masking noises
`(r₁'', r₂'', r₃'') ←$ [R₁, R₂)³` leaves `game2PMF` strictly unchanged (advantage `0`). -/
theorem game2_eq_game3 (P : Params) :
    let _ := P.fintypeUnitsP
    have _ := P.nonemptyUnitsP
    have _ := P.nonemptyFinΔ
    game2PMF P =
      (PMF.uniformOfFintype ((ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ)).bind (fun v ↦
        (PMF.uniformOfFintype (Fin P.Δ × Fin P.Δ × Fin P.Δ)).map (fun r ↦
          Ciphertext.mk (maskModN P v.1 r.1) (maskModN P v.2.1 r.2.1)
            (maskModN P v.2.2 r.2.2))) := by
  intro _ _ _
  unfold game2PMF
  dsimp only
  exact (PMF.uniformOfFintype_bind_map
    (fun (v : (ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ) (r : Fin P.Δ × Fin P.Δ × Fin P.Δ) ↦
      Ciphertext.mk (maskModN P v.1 r.1) (maskModN P v.2.1 r.2.1)
        (maskModN P v.2.2 r.2.2))).symm

end Papers.arxiv_2605_15774
