module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limited-Independence Hash Constructions and Tail Bounds

This module formalizes Remark `rem:s1-randomness` and Section 3.3 of Kumar, Lahiri, and Seshadhri
(`arXiv:2605.23509`), directly reusing `CslibFrontier.Probability.KWiseIndependent` and
`CslibFrontier.Probability.KWiseIndependent.Polynomial` (Vadhan Construction 3.32):

- `Papers.«arxiv-2605.23509».polyHashBits`: explicit `b`-wise independent hash family
  `(Fin (b * m) → Bool) → Fin N → Fin (2 ^ m)` built over `GaloisField 2 m`.
- `Papers.«arxiv-2605.23509».kwiseBer`, `kwiseUnif`, `remark_s1_randomness`: exact `b`-wise
  independent `Ber(2^{-a})` and `Unif(Fin (2 ^ c))` families using `b * m` random bits per phase
  (`rem:s1-randomness`).
- `Papers.«arxiv-2605.23509».fact_kwise_chernoff`: `b`-wise independent Chernoff bound
  (`fact:kwise:chernoff`) directly from `IsKWiseIndependentHash.dens_filter_le_abs_sum_sub_expect`.
- `Papers.arxiv_2605_23509.corollary_kwise_subset_exact`, `corollary_kwise_subset_lower`,
  `corollary_kwise_subset_upper`: sharp repaired forms of `cor:kwise`, plus the
  counterexample `cor_kwise_literal_ge_counterexample`.
- `Papers.«arxiv-2605.23509».claim_prg_sampling` (`main.tex:1070-1076`) and
  `Papers.«arxiv-2605.23509».fact_phase_prob` (`fact:phase-prob`).
-/

namespace Papers.arxiv_2605_23509

open Finset Cslib.Probability
open scoped BigOperators

public section

/-! ### 1. Polynomial `b`-Wise Independent Hash Families over `GF(2^m)` (`rem:s1-randomness`) -/

private theorem exists_polyHashBits (b m N : ℕ) (hm : 1 ≤ m) (hNm : N ≤ 2 ^ m) :
    ∃ f : (Fin (b * m) → Bool) → Fin N → Fin (2 ^ m), IsKWiseIndependentHash b f := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnatCard : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m (by omega)
  have hfin : Finite (GaloisField 2 m) := Nat.finite_of_card_ne_zero (by rw [hnatCard]; positivity)
  obtain ⟨instF⟩ := nonempty_fintype (GaloisField 2 m)
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [Fintype.card_eq_nat_card, hnatCard]
  let eF : GaloisField 2 m ≃ Fin (2 ^ m) :=
    (Fintype.equivFin (GaloisField 2 m)).trans (finCongr hcard)
  let eSeed : (Fin (b * m) → Bool) ≃ (Fin b → GaloisField 2 m) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hcard, ← pow_mul, mul_comm])
  let domEmb : Fin N → GaloisField 2 m := fun x => eF.symm (Fin.castLE hNm x)
  have hdom_inj : Function.Injective domEmb := fun x y h => by
    have := eF.symm.injective h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hbase : IsKWiseIndependentHash b (polynomialHash : (Fin b → GaloisField 2 m) → _ → _) :=
    isKWiseIndependentHash_polynomialHash b
  exact ⟨fun s x => eF (polynomialHash (eSeed s) (domEmb x)),
    ((hbase.comp_seedEquiv eSeed).comp hdom_inj).map_equiv eF⟩

/-- Explicit `b`-wise independent hash family from `Fin N` to `Fin (2 ^ m)` using exactly
`b * m` uniform random bits (`Vadhan12` Construction 3.32 over `GF(2^m)`). -/
noncomputable def polyHashBits (b m N : ℕ) (hm : 1 ≤ m) (hNm : N ≤ 2 ^ m) :
    (Fin (b * m) → Bool) → Fin N → Fin (2 ^ m) :=
  (exists_polyHashBits b m N hm hNm).choose

/-- `polyHashBits b m N hm hNm` is an exact `b`-wise independent hash family
(`rem:s1-randomness`). -/
theorem isKWiseIndependentHash_polyHashBits (b m N : ℕ) (hm : 1 ≤ m) (hNm : N ≤ 2 ^ m) :
    IsKWiseIndependentHash b (polyHashBits b m N hm hNm) :=
  (exists_polyHashBits b m N hm hNm).choose_spec

/-- Exact `b`-wise independent `Ber(2^{-a})` indicator derived from `polyHashBits` (for `a ≤ m`):
outputs `true` iff the hash value is `< 2 ^ (m - a)`. -/
noncomputable def kwiseBer (b m N a : ℕ) (hm : 1 ≤ m) (hNm : N ≤ 2 ^ m) (_ham : a ≤ m)
    (s : Fin (b * m) → Bool) (x : Fin N) : Bool :=
  decide ((polyHashBits b m N hm hNm s x).1 < 2 ^ (m - a))

theorem kwiseBer_apply (b m N a : ℕ) (hm : 1 ≤ m) (hNm : N ≤ 2 ^ m) (ham : a ≤ m)
    (s : Fin (b * m) → Bool) (x : Fin N) :
    kwiseBer b m N a hm hNm ham s x = decide ((polyHashBits b m N hm hNm s x).1 < 2 ^ (m - a)) := by
  rfl

/-- Uniform expectation of the `Ber(2^{-a})` threshold predicate on `Fin (2 ^ m)` is `1 / 2 ^ a`. -/
theorem expect_ber_threshold (m a : ℕ) (ham : a ≤ m) :
    (𝔼 y : Fin (2 ^ m), if y.1 < 2 ^ (m - a) then (1 : ℝ) else 0) = (1 : ℝ) / (2 ^ a : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ y : Fin (2 ^ m), if y.1 < 2 ^ (m - a) then (1 : ℝ) else 0) =
      (2 ^ (m - a) : ℝ) := by
    rw [Finset.sum_boole]
    have hcard : #(univ.filter fun y : Fin (2 ^ m) => y.1 < 2 ^ (m - a)) = 2 ^ (m - a) := by
      have hpow : 2 ^ (m - a) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m a)
      let e : Fin (2 ^ (m - a)) → Fin (2 ^ m) := Fin.castLE hpow
      have he_inj : Function.Injective e := fun x y h =>
        Fin.ext (by simpa [e] using congrArg Fin.val h)
      have heq : (univ.filter fun y : Fin (2 ^ m) => y.1 < 2 ^ (m - a)) =
          (univ : Finset (Fin (2 ^ (m - a)))).image e := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_image, e]
        constructor
        · intro hy; exact ⟨⟨y.1, hy⟩, Fin.ext rfl⟩
        · rintro ⟨x, rfl⟩; exact x.2
      rw [heq, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  rw [hsum, Fintype.card_fin]
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - a) * (2 : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel ham]
  push_cast
  rw [hpow]
  field_simp

/-- Exact `b`-wise independent `Unif(Fin (2 ^ c))` hash family derived from `polyHashBits`
(for `c ≤ m`) by taking the lowest `c` bits (`mod 2 ^ c`). -/
noncomputable def kwiseUnif (b m N c : ℕ) (hm : 1 ≤ m) (hNm : N ≤ 2 ^ m) (_hcm : c ≤ m)
    (s : Fin (b * m) → Bool) (x : Fin N) : Fin (2 ^ c) :=
  ⟨(polyHashBits b m N hm hNm s x).1 % 2 ^ c, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩

/-- Taking residues modulo `2 ^ c` preserves `b`-wise independence on `Fin (2 ^ m)` (`c ≤ m`). -/
theorem isKWiseIndependentHash_kwiseUnif (b m N c : ℕ) (hm : 1 ≤ m) (hNm : N ≤ 2 ^ m)
    (hcm : c ≤ m) :
    IsKWiseIndependentHash b (kwiseUnif b m N c hm hNm hcm) := by
  classical
  have hbase := isKWiseIndependentHash_polyHashBits b m N hm hNm
  -- Prove `dens_filter_restrict_eq` directly by counting `2 ^ (m - c)` lifts per coordinate.
  constructor
  intro T hT y
  let proj : Fin (2 ^ m) → Fin (2 ^ c) :=
    fun z => ⟨z.1 % 2 ^ c, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  let fibers : Finset (T → Fin (2 ^ m)) := univ.filter fun z => ∀ x : T, proj (z x) = y x
  have hpart : (univ.filter fun s => T.restrict (kwiseUnif b m N c hm hNm hcm s) = y) =
      fibers.biUnion fun z =>
        univ.filter fun s => T.restrict (polyHashBits b m N hm hNm s) = z := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, fibers]
    constructor
    · intro hs
      refine ⟨T.restrict (polyHashBits b m N hm hNm s), fun x => ?_, rfl⟩
      exact congrFun hs x
    · rintro ⟨z, hz, rfl⟩
      funext x
      exact hz x
  have hdisj : Set.PairwiseDisjoint (fibers : Set (T → Fin (2 ^ m)))
      (fun z => univ.filter fun s => T.restrict (polyHashBits b m N hm hNm s) = z) := by
    intro z₁ _ z₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne ((mem_filter.mp hs₁).2.symm.trans (mem_filter.mp hs₂).2)
  have hfiber_card : ∀ a : Fin (2 ^ c),
      #(univ.filter fun z : Fin (2 ^ m) => proj z = a) = 2 ^ (m - c) := by
    intro a
    let lift : Fin (2 ^ (m - c)) → Fin (2 ^ m) := fun q =>
      ⟨q.1 * 2 ^ c + a.1, by
        have hq := q.2; have ha := a.2
        have hpow : 2 ^ (m - c) * 2 ^ c = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hcm]
        have hle : (q.1 + 1) * 2 ^ c ≤ 2 ^ (m - c) * 2 ^ c := Nat.mul_le_mul_right _ hq
        nlinarith⟩
    have hlift_inj : Function.Injective lift := by
      intro q₁ q₂ h
      have hval : q₁.1 * 2 ^ c + a.1 = q₂.1 * 2 ^ c + a.1 := congrArg Fin.val h
      have hmul : q₁.1 * 2 ^ c = q₂.1 * 2 ^ c := Nat.add_right_cancel hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hmul)
    have heq : (univ.filter fun z : Fin (2 ^ m) => proj z = a) =
        (univ : Finset (Fin (2 ^ (m - c)))).image lift := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_image, proj, lift]
      constructor
      · intro hz
        have hmod : z.1 % 2 ^ c = a.1 := congrArg Fin.val hz
        have hqlt : z.1 / 2 ^ c < 2 ^ (m - c) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
          have hpow : 2 ^ (m - c) * 2 ^ c = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hcm]
          rw [hpow]; exact z.2
        refine ⟨⟨z.1 / 2 ^ c, hqlt⟩, Fin.ext ?_⟩
        dsimp only
        rw [← hmod, mul_comm]
        exact Nat.div_add_mod z.1 (2 ^ c)
      · rintro ⟨q, rfl⟩
        apply Fin.ext
        dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2]
    rw [heq, Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_fin]
  have hfibers_card : #fibers = (2 ^ (m - c)) ^ #T := by
    have hprod : fibers = Fintype.piFinset fun x : T =>
        univ.filter fun z : Fin (2 ^ m) => proj z = y x := by
      ext z; simp [fibers]
    rw [hprod, Fintype.card_piFinset]
    simp only [hfiber_card, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  -- Compute density via the disjoint union
  rw [Finset.dens_eq_card_div_card]
  have hcard_eq : #(univ.filter fun s => T.restrict (kwiseUnif b m N c hm hNm hcm s) = y) =
      ∑ z ∈ fibers, #(univ.filter fun s => T.restrict (polyHashBits b m N hm hNm s) = z) := by
    rw [hpart, Finset.card_biUnion hdisj]
  rw [hcard_eq]
  have hterm : ∀ z ∈ fibers,
      (#(univ.filter fun s => T.restrict (polyHashBits b m N hm hNm s) = z) : ℚ≥0) /
        (Fintype.card (Fin (b * m) → Bool) : ℚ≥0) =
      ((2 ^ m : ℚ≥0) ^ #T)⁻¹ := by
    intro z _
    have hd := hbase.dens_filter_restrict_eq hT z
    rw [Finset.dens_eq_card_div_card] at hd
    simpa [Fintype.card_fin] using hd
  rw [Nat.cast_sum, Finset.sum_div, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      hfibers_card]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : ((2 : ℚ≥0) ^ m) = (2 : ℚ≥0) ^ (m - c) * (2 : ℚ≥0) ^ c := by
    rw [← pow_add, Nat.sub_add_cancel hcm]
  rw [hpow, mul_pow, mul_inv]
  have hne : ((2 : ℚ≥0) ^ (m - c)) ^ #T ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **Remark `rem:s1-randomness` (`main.tex:954-961`)**: across `hBar` independent phases, the
collections `{H_v^{(h)} ~ Ber(2^{-a})}` and `{T_v^{(h)} ~ Unif(Fin (2^c))}` over `Fin N` are
jointly generated with `b`-wise independence per phase using exactly
`hBar * (b * m_H + b * m_T)` random bits, where `m_H = max (Nat.clog 2 (max N 2)) a` and
`m_T = max (Nat.clog 2 (max N 2)) c`. -/
theorem remark_s1_randomness (hBar b N a c : ℕ) :
    let mH := max (Nat.clog 2 (max N 2)) a
    let mT := max (Nat.clog 2 (max N 2)) c
    ∃ (H : Fin hBar → (Fin (b * mH) → Bool) → Fin N → Bool)
      (T : Fin hBar → (Fin (b * mT) → Bool) → Fin N → Fin (2 ^ c)),
      (∀ h : Fin hBar, ∀ S : Finset (Fin N), #S ≤ b →
        𝔼 s : Fin (b * mH) → Bool, ∏ x ∈ S, (if H h s x then (1 : ℝ) else 0) =
          ((1 : ℝ) / (2 ^ a : ℝ)) ^ #S) ∧
      (∀ h : Fin hBar, IsKWiseIndependentHash b (T h)) := by
  intro mH mT
  have hmH1 : 1 ≤ mH := by
    have : 1 ≤ Nat.clog 2 (max N 2) := Nat.clog_pos (by omega) (le_max_right N 2)
    exact le_trans this (le_max_left (Nat.clog 2 (max N 2)) a)
  have hmT1 : 1 ≤ mT := by
    have : 1 ≤ Nat.clog 2 (max N 2) := Nat.clog_pos (by omega) (le_max_right N 2)
    exact le_trans this (le_max_left (Nat.clog 2 (max N 2)) c)
  have hNmH : N ≤ 2 ^ mH :=
    (le_max_left N 2).trans ((Nat.le_pow_clog (by omega) (max N 2)).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left (Nat.clog 2 (max N 2)) a)))
  have hNmT : N ≤ 2 ^ mT :=
    (le_max_left N 2).trans ((Nat.le_pow_clog (by omega) (max N 2)).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left (Nat.clog 2 (max N 2)) c)))
  have ham : a ≤ mH := le_max_right _ _
  have hcm : c ≤ mT := le_max_right _ _
  refine ⟨fun _ => kwiseBer b mH N a hmH1 hNmH ham,
    fun _ => kwiseUnif b mT N c hmT1 hNmT hcm, ?_, ?_⟩
  · intro _ S hS
    have hhash := isKWiseIndependentHash_polyHashBits b mH N hmH1 hNmH
    have hexp := hhash.expect_prod hS (fun _ (y : Fin (2 ^ mH)) =>
      if y.1 < 2 ^ (mH - a) then (1 : ℝ) else 0)
    have hsimp : (𝔼 s : Fin (b * mH) → Bool, ∏ x ∈ S, (if kwiseBer b mH N a hmH1 hNmH ham s x then
        (1 : ℝ) else 0)) =
        𝔼 s : Fin (b * mH) → Bool, ∏ x ∈ S,
          (if (polyHashBits b mH N hmH1 hNmH s x).1 < 2 ^ (mH - a) then (1 : ℝ) else 0) := by
      congr 1; funext s; congr 1; funext x; simp [kwiseBer]
    rw [hsimp, hexp]
    simp only [expect_ber_threshold mH a ham, Finset.prod_const]
  · intro _
    exact isKWiseIndependentHash_kwiseUnif b mT N c hmT1 hNmT hcm

/-! ### 2. `b`-Wise Independent Chernoff Bound (`fact:kwise:chernoff`) and `cor:kwise` -/

/-- **Fact `fact:kwise:chernoff` (`main.tex:1045-1051`, Vadhan Problem 3.8)**:
for any `2 * m`-wise independent hash family `h : ι → X → Y`, subset `S ⊆ X` (`T = #S`),
Bernoulli indicators `ber : X → Y → Bool` with common expectation `δ`, and `ε > 0`,
`Pr[|∑_{x ∈ S} ber x (h i x) - δ T| ≥ ε T] ≤ ((2 m)² / (4 T ε²))^m`. -/
theorem fact_kwise_chernoff {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    {m : ℕ} {h : ι → X → Y} (hh : IsKWiseIndependentHash (2 * m) h)
    (S : Finset X) (hS : S.Nonempty) (ber : X → Y → Bool) (δ ε : ℝ)
    (hδ : ∀ x ∈ S, (𝔼 y : Y, if ber x y then (1 : ℝ) else 0) = δ) (hε : 0 < ε) :
    (dens (univ.filter fun i : ι =>
      ε * (#S : ℝ) ≤ |((#(S.filter fun x => ber x (h i x)) : ℝ) - δ * (#S : ℝ))|) : ℝ) ≤
      ((((2 * m : ℕ) : ℝ) ^ 2) / (4 * (#S : ℝ) * ε ^ 2)) ^ m := by
  classical
  have hSpos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have ha : 0 < ε * (#S : ℝ) := mul_pos hε hSpos
  let g : X → Y → ℝ := fun x y => if ber x y then 1 else 0
  have hg : ∀ x ∈ S, ∀ y, g x y ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ => by
    dsimp only [g]; split_ifs <;> norm_num
  have htail := hh.dens_filter_le_abs_sum_sub_expect S g hg ha
  have hset : (univ.filter fun i : ι =>
      ε * (#S : ℝ) ≤ |((#(S.filter fun x => ber x (h i x)) : ℝ) - δ * (#S : ℝ))|) =
      (univ.filter fun i : ι =>
        ε * (#S : ℝ) ≤ |∑ x ∈ S, (g x (h i x) - 𝔼 y, g x y)|) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have hsum : ∑ x ∈ S, (g x (h i x) - 𝔼 y, g x y) =
        (#(S.filter fun x => ber x (h i x)) : ℝ) - δ * (#S : ℝ) := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ x ∈ S, g x (h i x) = (#(S.filter fun x => ber x (h i x)) : ℝ) := by
        simp [g]
      have h2 : ∑ x ∈ S, 𝔼 y, g x y = δ * (#S : ℝ) := by
        rw [Finset.sum_congr rfl fun x hx => hδ x hx, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1, h2]
    rw [hsum]
  rw [hset]
  refine htail.trans_eq ?_
  congr 1
  push_cast
  field_simp
  ring

/-- **Corollary `cor:kwise` (`main.tex:1055-1060`), sharp exact-size form**: for a subset `F` of
size `T = #F > 0`, `δ > 0`, and `2 * m`-wise independent `Ber(δ)` selection,
`Pr[| |V_h ∩ F| - δ |F| | ≥ (δ / 2) |F|] ≤ ((2 m)² / (|F| δ²))^m`. -/
theorem corollary_kwise_subset_exact {ι X Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {m : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (F : Finset X) (hF : F.Nonempty)
    (ber : X → Y → Bool) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ x ∈ F, (𝔼 y : Y, if ber x y then (1 : ℝ) else 0) = δ) :
    (dens (univ.filter fun i : ι =>
      (δ / 2) * (#F : ℝ) ≤ |((#(F.filter fun x => ber x (h i x)) : ℝ) - δ * (#F : ℝ))|) : ℝ) ≤
      ((((2 * m : ℕ) : ℝ) ^ 2) / ((#F : ℝ) * δ ^ 2)) ^ m := by
  have h1 := fact_kwise_chernoff hh F hF ber δ (δ / 2) hδ (by linarith)
  refine h1.trans_eq ?_
  congr 1
  have hFpos : (#F : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hF).ne'
  field_simp
  ring

/-- **Corollary `cor:kwise` (`main.tex:1055-1060`), sharp lower-tail form for `|F| ≥ c * n`**:
if `0 < M ≤ #F` and `0 < δ`, then
`Pr[|V_h ∩ F| ≤ (δ / 2) * M] ≤ ((2 m)² / (M * δ²))^m`. -/
theorem corollary_kwise_subset_lower {ι X Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {m : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (F : Finset X) (ber : X → Y → Bool)
    {δ M : ℝ} (hδ_pos : 0 < δ) (hM_pos : 0 < M) (hMF : M ≤ (#F : ℝ))
    (hδ : ∀ x ∈ F, (𝔼 y : Y, if ber x y then (1 : ℝ) else 0) = δ) :
    (dens (univ.filter fun i : ι =>
      (#(F.filter fun x => ber x (h i x)) : ℝ) ≤ (δ / 2) * M) : ℝ) ≤
      ((((2 * m : ℕ) : ℝ) ^ 2) / (M * δ ^ 2)) ^ m := by
  classical
  have hF : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le hM_pos hMF))
  have hsub : (univ.filter fun i : ι =>
      (#(F.filter fun x => ber x (h i x)) : ℝ) ≤ (δ / 2) * M) ⊆
      (univ.filter fun i : ι =>
        (δ / 2) * (#F : ℝ) ≤ |((#(F.filter fun x => ber x (h i x)) : ℝ) - δ * (#F : ℝ))|) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have hle : (#(F.filter fun x => ber x (h i x)) : ℝ) ≤ (δ / 2) * (#F : ℝ) :=
      hi.trans (mul_le_mul_of_nonneg_left hMF (by linarith))
    have habs : δ * (#F : ℝ) - (#(F.filter fun x => ber x (h i x)) : ℝ) ≤
        |((#(F.filter fun x => ber x (h i x)) : ℝ) - δ * (#F : ℝ))| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hdens_mono : (dens (univ.filter fun i : ι =>
      (#(F.filter fun x => ber x (h i x)) : ℝ) ≤ (δ / 2) * M) : ℝ) ≤
      (dens (univ.filter fun i : ι =>
        (δ / 2) * (#F : ℝ) ≤ |((#(F.filter fun x => ber x (h i x)) : ℝ) - δ * (#F : ℝ))|) : ℝ) := by
    exact_mod_cast Finset.dens_mono hsub
  refine hdens_mono.trans ((corollary_kwise_subset_exact hh F hF ber hδ_pos hδ).trans ?_)
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right hMF (sq_nonneg δ)

/-- **Counterexample to the literal `|F| ≥ c n` two-sided bound in `cor:kwise`
(`main.tex:1055-1060`)**: for any `n ≥ 256`, `c = 1 / 4`, `δ = 1 / 2`, `b = 2` (`m = 1`), and
`F = univ` (`|F| = n ≥ c * n`), the `2`-wise independent identity family on `Fin n → Bool`
violates `||V_h ∩ F| - δ c n| ≤ δ c n / 2` with probability at least `1 - 16 / n ≥ 15 / 16`,
strictly exceeding the claimed failure bound `(b² / (c n δ²))^(b/2) = 64 / n ≤ 1 / 4`. -/
theorem cor_kwise_literal_ge_counterexample (n : ℕ) (hn : 256 ≤ n) :
    let h : (Fin n → Bool) → Fin n → Bool := id
    let F : Finset (Fin n) := univ
    let c : ℝ := 1 / 4
    let δ : ℝ := 1 / 2
    let b : ℕ := 2
    IsKWiseIndependentHash b h ∧
    c * (n : ℝ) ≤ (#F : ℝ) ∧
    (∀ x ∈ F, (𝔼 y : Bool, if y then (1 : ℝ) else 0) = δ) ∧
    ((((b : ℝ) ^ 2) / (c * (n : ℝ) * δ ^ 2)) ^ (b / 2)) <
      (dens (univ.filter fun i : Fin n → Bool =>
        δ * c * (n : ℝ) / 2 < |((#(F.filter fun x => h i x) : ℝ) - δ * c * (n : ℝ))|) : ℝ) := by
  classical
  intro h F c δ b
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hh : IsKWiseIndependentHash 2 h := isKWiseIndependentHash_id 2
  have hmean : ∀ x ∈ F, (𝔼 y : Bool, if y then (1 : ℝ) else 0) = δ := by
    intro _ _
    rw [Fintype.expect_eq_sum_div_card]
    simp [δ]
  have hFcard : (#F : ℝ) = (n : ℝ) := by simp [F]
  have hFne : F.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  refine ⟨hh, by rw [hFcard]; dsimp only [c]; linarith, hmean, ?_⟩
  have htail := fact_kwise_chernoff (m := 1) hh F hFne (fun _ y => y) (1 / 2) (1 / 4)
    hmean (by norm_num)
  have htail_val : (dens (univ.filter fun i : Fin n → Bool =>
      (1 / 4 : ℝ) * (#F : ℝ) ≤ |((#(F.filter fun x => h i x) : ℝ) - (1 / 2) * (#F : ℝ))|) : ℝ) ≤
      16 / (n : ℝ) := by
    refine htail.trans_eq ?_
    rw [hFcard]; push_cast; field_simp; ring
  let goodEv := univ.filter fun i : Fin n → Bool =>
    δ * c * (n : ℝ) / 2 < |((#(F.filter fun x => h i x) : ℝ) - δ * c * (n : ℝ))|
  let badEv := univ.filter fun i : Fin n → Bool =>
    (1 / 4 : ℝ) * (#F : ℝ) ≤ |((#(F.filter fun x => h i x) : ℝ) - (1 / 2) * (#F : ℝ))|
  have hcompl : badEvᶜ ⊆ goodEv := by
    intro i hi
    simp only [badEv, goodEv, mem_compl, mem_filter, mem_univ, true_and, not_le] at hi ⊢
    rw [hFcard] at hi
    have hlo : (1 / 4 : ℝ) * (n : ℝ) < (#(F.filter fun x => h i x) : ℝ) := by
      have h1 := (abs_lt.mp hi).1
      linarith
    have h2 : δ * c * (n : ℝ) = (1 / 8 : ℝ) * (n : ℝ) := by dsimp only [δ, c]; ring
    rw [h2]
    have h3 : (1 / 16 : ℝ) * (n : ℝ) < (#(F.filter fun x => h i x) : ℝ) - (1 / 8 : ℝ) * (n : ℝ) :=
      by linarith
    have h4 : (1 / 8 : ℝ) * (n : ℝ) / 2 <
        |((#(F.filter fun x => h i x) : ℝ) - (1 / 8 : ℝ) * (n : ℝ))| :=
      lt_of_lt_of_le (by linarith) (le_abs_self _)
    exact h4
  have hdens_compl : 1 - (dens badEv : ℝ) ≤ (dens goodEv : ℝ) := by
    have h1 : (dens badEvᶜ : ℝ) ≤ (dens goodEv : ℝ) := by exact_mod_cast Finset.dens_mono hcompl
    have h2 : (dens badEv : ℝ) + (dens badEvᶜ : ℝ) = 1 := by
      have hcard : #badEv + #badEvᶜ = Fintype.card (Fin n → Bool) :=
        Finset.card_add_card_compl badEv
      have hpos : (Fintype.card (Fin n → Bool) : ℚ≥0) ≠ 0 := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        positivity
      have hq : dens badEv + dens badEvᶜ = 1 := by
        rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card, ← add_div, ← Nat.cast_add,
            hcard, div_self hpos]
      exact_mod_cast hq
    linarith
  have hlhs : ((((b : ℝ) ^ 2) / (c * (n : ℝ) * δ ^ 2)) ^ (b / 2)) = 64 / (n : ℝ) := by
    dsimp only [b, c, δ]
    have : (2 : ℕ) / 2 = 1 := rfl
    rw [this, pow_one]
    field_simp
    norm_num
  have hgap : 64 / (n : ℝ) + 16 / (n : ℝ) < 1 := by
    rw [← add_div, div_lt_one hn_pos]
    linarith
  change ((((b : ℝ) ^ 2) / (c * (n : ℝ) * δ ^ 2)) ^ (b / 2)) < (dens goodEv : ℝ)
  have hbad_le : (dens badEv : ℝ) ≤ 16 / (n : ℝ) := htail_val
  linarith

/-! ### 3. PRG Sampling and Phase Conditional Probability (`fact:phase-prob`) -/

/-- **Claim (`main.tex:1070-1076`)**: for any `α`-wise independent hash family
`h : ι → X → Fin N` (`N ≥ 1`), every single coordinate is uniform (`Pr[h i x = u] = 1 / N`), and
for any `t ≤ α` distinct indices `x : Fin t ↪ X` and target tuple `u : Fin t → Fin N`,
`Pr[∀ j, h i (x j) = u j] = 1 / N ^ t`. -/
theorem claim_prg_sampling {ι X : Type*} [Fintype ι] {α N : ℕ}
    {h : ι → X → Fin N} (hh : IsKWiseIndependentHash α h) :
    (1 ≤ α → ∀ (x : X) (u : Fin N),
      (dens (univ.filter fun i : ι => h i x = u) : ℝ) = 1 / (N : ℝ)) ∧
    (∀ (t : ℕ), t ≤ α → ∀ (x : Fin t ↪ X) (u : Fin t → Fin N),
      (dens (univ.filter fun i : ι => ∀ j : Fin t, h i (x j) = u j) : ℝ) =
        1 / ((N : ℝ) ^ t)) := by
  classical
  have htuple : ∀ (t : ℕ), t ≤ α → ∀ (x : Fin t ↪ X) (u : Fin t → Fin N),
      (dens (univ.filter fun i : ι => ∀ j : Fin t, h i (x j) = u j) : ℝ) =
        1 / ((N : ℝ) ^ t) := by
    intro t ht x u
    let T : Finset X := univ.image x
    have hTcard : #T = t := by
      rw [Finset.card_image_of_injective _ x.injective, Finset.card_univ, Fintype.card_fin]
    have hTle : #T ≤ α := hTcard ▸ ht
    let y : T → Fin N := fun z => u (mem_image.mp z.2).choose
    have hy : ∀ j : Fin t, y ⟨x j, mem_image.mpr ⟨j, mem_univ j, rfl⟩⟩ = u j := by
      intro j
      dsimp only [y]
      have hspec := (mem_image.mp (mem_image.mpr ⟨j, mem_univ j, rfl⟩ : x j ∈ T)).choose_spec.2
      rw [x.injective hspec]
    have heq : (univ.filter fun i : ι => ∀ j : Fin t, h i (x j) = u j) =
        (univ.filter fun i : ι => T.restrict (h i) = y) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hi
        funext ⟨z, hz⟩
        rcases mem_image.mp hz with ⟨j, _, rfl⟩
        simpa [Finset.restrict, hy j] using hi j
      · intro hi j
        have := congrFun hi ⟨x j, mem_image.mpr ⟨j, mem_univ j, rfl⟩⟩
        simpa [Finset.restrict, hy j] using this
    rw [heq]
    have hd := hh.dens_filter_restrict_eq hTle y
    have hreal := congrArg (fun q : ℚ≥0 => (q : ℝ)) hd
    simpa [hTcard, Fintype.card_fin, one_div] using hreal
  refine ⟨fun h1 x u => ?_, htuple⟩
  let emb : Fin 1 ↪ X := ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩
  have h1u := htuple 1 h1 emb (fun _ => u)
  have heq : (univ.filter fun i : ι => h i x = u) =
      (univ.filter fun i : ι => ∀ j : Fin 1, h i (emb j) = u) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_one]
    rfl
  rw [heq]
  simpa using h1u

/-- **Fact `fact:phase-prob` (`main.tex:1079-1082`)**: when phase indicator families
`H : Fin hBar → ι → Fin N → Bool` are drawn using independent seeds `s : Fin hBar → ι` and each
phase `h` has marginal probability `δ` at vertex `v`, the conditional probability that `v` enters
phase `h` given that `v` did not enter any earlier phase `< h` (`v ∈ V_{≥ h}`) equals `δ`:
`Pr[v ∈ V_h] = δ * Pr[v ∈ V_{≥ h}]`. -/
theorem fact_phase_prob {ι : Type*} [Fintype ι] [Nonempty ι] {hBar N : ℕ}
    (H : Fin hBar → ι → Fin N → Bool) (v : Fin N) (δ : ℝ)
    (hδ : ∀ h : Fin hBar,
      (dens (univ.filter fun s : ι => H h s v = true) : ℝ) = δ)
    (h : Fin hBar) :
    let Vge : Finset (Fin hBar → ι) :=
      univ.filter fun S => ∀ h' : Fin hBar, h' < h → H h' (S h') v = false
    let Veq : Finset (Fin hBar → ι) :=
      univ.filter fun S =>
        (∀ h' : Fin hBar, h' < h → H h' (S h') v = false) ∧ H h (S h) v = true
    (dens Veq : ℝ) = δ * (dens Vge : ℝ) := by
  classical
  intro Vge Veq
  -- Factor `Fin hBar → ι` as `ι × ({h' : Fin hBar // h' ≠ h} → ι)`
  let e : (Fin hBar → ι) ≃ ι × ({h' : Fin hBar // h' ≠ h} → ι) :=
    { toFun := fun S => (S h, fun j => S j.1)
      invFun := fun p j => if hj : j = h then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun S => by
        funext j; dsimp only
        split_ifs with hj
        · subst hj; rfl
        · rfl
      right_inv := fun ⟨a, f⟩ => by
        apply Prod.ext
        · simp
        · funext j; dsimp only; simp [j.2] }
  let A : Finset ι := univ.filter fun s => H h s v = true
  let B : Finset ({h' : Fin hBar // h' ≠ h} → ι) :=
    univ.filter fun f => ∀ (h' : Fin hBar) (hlt : h' < h), H h' (f ⟨h', ne_of_lt hlt⟩) v = false
  have hVeq_card : #Veq = #A * #B := by
    have hbij : Veq.image e = A ×ˢ B := by
      ext ⟨a, f⟩
      simp only [Veq, A, B, mem_image, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨S, ⟨hprev, hcur⟩, heq⟩
        have ha : S h = a := congrArg Prod.fst heq
        have hf : (fun j : {h' : Fin hBar // h' ≠ h} => S j.1) = f := congrArg Prod.snd heq
        refine ⟨ha ▸ hcur, fun h' hlt => ?_⟩
        have h1 : f ⟨h', ne_of_lt hlt⟩ = S h' := (congrFun hf ⟨h', ne_of_lt hlt⟩).symm
        rw [h1]; exact hprev h' hlt
      · rintro ⟨ha, hf⟩
        refine ⟨e.symm (a, f), ⟨?_, ?_⟩, e.apply_symm_apply (a, f)⟩
        · intro h' hlt
          have hne : h' ≠ h := ne_of_lt hlt
          simp only [e, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte]
          exact hf h' hlt
        · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte]
          exact ha
    rw [← Finset.card_product, ← hbij, Finset.card_image_of_injective _ e.injective]
  have hVge_card : #Vge = Fintype.card ι * #B := by
    have hbij : Vge.image e = (univ : Finset ι) ×ˢ B := by
      ext ⟨a, f⟩
      simp only [Vge, B, mem_image, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨S, hprev, heq⟩
        have hf : (fun j : {h' : Fin hBar // h' ≠ h} => S j.1) = f := congrArg Prod.snd heq
        intro h' hlt
        have h1 : f ⟨h', ne_of_lt hlt⟩ = S h' := (congrFun hf ⟨h', ne_of_lt hlt⟩).symm
        rw [h1]; exact hprev h' hlt
      · intro hf
        refine ⟨e.symm (a, f), ?_, e.apply_symm_apply (a, f)⟩
        intro h' hlt
        have hne : h' ≠ h := ne_of_lt hlt
        simp only [e, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte]
        exact hf h' hlt
    rw [← Finset.card_univ, ← Finset.card_product, ← hbij,
        Finset.card_image_of_injective _ e.injective]
  have hδA : (#A : ℝ) / (Fintype.card ι : ℝ) = δ := by
    have h1 := hδ h
    rw [Finset.dens_eq_card_div_card] at h1
    simpa [A] using h1
  rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card]
  push_cast
  rw [hVeq_card, hVge_card]
  push_cast
  have hι : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← hδA]
  field_simp

end

end Papers.arxiv_2605_23509
