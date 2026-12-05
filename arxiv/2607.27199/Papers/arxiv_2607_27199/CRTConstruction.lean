module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haowei Lin, Shanda Li, "Settling the
   Optimal Exponent Relating Sumsets and Difference Sets", arXiv:2607.27199,
   https://arxiv.org/abs/2607.27199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27199.DigitGadget
public import Papers.arxiv_2607_27199.IntegerLifting
public import Papers.arxiv_2607_27199.OuterBasis

/-!
# Chinese Remainder Theorem Construction and Exact Modular Counts

Formalizes the Chinese Remainder Theorem (CRT) product construction and exact modular sumset and
difference-set counts from Sections 2.3 and 2.4 of Haowei Lin and Shanda Li, *Settling the Optimal
Exponent Relating Sumsets and Difference Sets* (`main.tex`,
lines 417–503).

For a positive even integer `K`, set `d = 22 * (K + 2)`, `n = 12 ^ d`, and `q = Q * n`, where
`Q = (2 ^ K + 1) ^ 2` is the outer modulus. Because `K` is positive and even, `2 ^ K + 1` is odd
and congruent to `2` modulo `3`, hence `Nat.Coprime Q n` and the Chinese remainder theorem yields a
ring isomorphism `ZMod q ≃+* ZMod Q × ZMod n`. Pulling back
`ℛ = ({0} × ZMod n) ∪ (B × Y)` to least nonnegative integer representatives `R ⊆ [0, q)` and
doubling via `A_K = R + q * {0, 1}` produces a witness set of size
`2 * (n + (ρ - 1) * 6 ^ d)` whose modular sumset covers `ZMod q` and whose modular difference set
has exact cardinality `ρ * n + (Q - ρ) * t_d`.

## Main declarations

* `Additive.SumDiff.dParam`, `Additive.SumDiff.nParam`, `Additive.SumDiff.qParam`: CRT
  parameters `d = 22 * (K + 2)`, `n = 12 ^ d`, and `q = Q * n`, with unfolding lemmas
  (`dParam_def`, `nParam_def`, `qParam_def`), positivity (`dParam_pos`, `nParam_pos`, `qParam_pos`),
  and `NeZero` instances (`instNeZeroNParam`, `instNeZeroQParam`).
* `Additive.SumDiff.coprime_qOuter_nParam`, `Additive.SumDiff.crtRingEquiv`: coprimality of
  `qOuter K` and `nParam K` for positive even `K`, and the CRT ring isomorphism
  `ZMod (qParam K) ≃+* ZMod (qOuter K) × ZMod (nParam K)`.
* `Additive.SumDiff.rCal`, `Additive.SumDiff.rSet`, `Additive.SumDiff.witnessSet`: the CRT set
  `ℛ` in `ZMod (qOuter K) × ZMod (nParam K)`, its least nonnegative integer representatives `R`,
  and the two-block set `A_K = R + q * {0, 1}`.
* `Additive.SumDiff.witnessSet_def`, `Additive.SumDiff.witnessSet_eq_union`,
  `Additive.SumDiff.rSet_bounds`, `Additive.SumDiff.image_crtRingEquiv_rSet`,
  `Additive.SumDiff.card_rCal`, `Additive.SumDiff.card_rSet`,
  `Additive.SumDiff.card_witnessSet`, `Additive.SumDiff.card_witnessSet_eq`,
  `Additive.SumDiff.two_le_card_witnessSet`: bounds, CRT correspondence, and exact cardinalities
  for `ℛ`, `R`, and `A_K`.
* `Additive.SumDiff.zmod_add_rSet_eq_univ`, `Additive.SumDiff.card_zmod_add_rSet`,
  `Additive.SumDiff.card_zmod_sub_rSet`: exact modular sumset and difference-set counts modulo
  `qParam K`.

## Source correspondence

* `main.tex` (Sections 2.3–2.4, lines 417–503):
  * `\label{eq:parameters2}`: `Additive.SumDiff.dParam`, `Additive.SumDiff.nParam`,
    `Additive.SumDiff.qParam`, `Additive.SumDiff.coprime_qOuter_nParam`,
    `Additive.SumDiff.crtRingEquiv`.
  * `\label{eq:Rcal}`: `Additive.SumDiff.rCal`, `Additive.SumDiff.card_rCal`.
  * `\label{eq:R-explicit}`: `Additive.SumDiff.rSet`, `Additive.SumDiff.rSet_bounds`,
    `Additive.SumDiff.image_crtRingEquiv_rSet`, `Additive.SumDiff.card_rSet`.
  * `\label{eq:A-definition}`: `Additive.SumDiff.witnessSet`,
    `Additive.SumDiff.witnessSet_eq_union`.
  * `\label{eq:A-size}`: `Additive.SumDiff.card_witnessSet`,
    `Additive.SumDiff.card_witnessSet_eq`, `Additive.SumDiff.two_le_card_witnessSet`.
  * `\label{lem:mod-sum}`: `Additive.SumDiff.zmod_add_rSet_eq_univ`,
    `Additive.SumDiff.card_zmod_add_rSet`.
  * `\label{lem:mod-diff}`: `Additive.SumDiff.card_zmod_sub_rSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Additive.SumDiff

/-! ### CRT parameters (`d`, `n`, `q`) -/

/-- The digit-length parameter `d = 22 * (K + 2)` in the CRT construction. -/
def dParam (K : ℕ) : ℕ :=
  22 * (K + 2)

/-- Definitional unfolding of `Additive.SumDiff.dParam`. -/
theorem dParam_def (K : ℕ) : dParam K = 22 * (K + 2) :=
  rfl

attribute [irreducible] dParam

/-- The inner modulus `n = 12 ^ d` for `d = dParam K`. -/
def nParam (K : ℕ) : ℕ :=
  gadgetMod (dParam K)

/-- Definitional unfolding of `Additive.SumDiff.nParam`. -/
theorem nParam_def (K : ℕ) : nParam K = gadgetMod (dParam K) :=
  rfl

/-- The combined CRT modulus `q = Q * n` for `Q = qOuter K` and `n = nParam K`. -/
def qParam (K : ℕ) : ℕ :=
  qOuter K * nParam K

/-- Definitional unfolding of `Additive.SumDiff.qParam`. -/
theorem qParam_def (K : ℕ) : qParam K = qOuter K * nParam K :=
  rfl

/-- The digit-length parameter `dParam K` is strictly positive for every `K : ℕ`. -/
theorem dParam_pos (K : ℕ) : 0 < dParam K := by
  rw [dParam_def]
  omega

/-- The inner modulus `nParam K` is strictly positive for every `K : ℕ`. -/
theorem nParam_pos (K : ℕ) : 0 < nParam K := by
  rw [nParam_def]
  exact gadgetMod_pos (dParam K)

/-- The combined CRT modulus `qParam K` is strictly positive for every `K : ℕ`. -/
theorem qParam_pos (K : ℕ) : 0 < qParam K := by
  rw [qParam_def]
  exact Nat.mul_pos (qOuter_pos K) (nParam_pos K)

/-- `NeZero (nParam K)` instance for modular arithmetic modulo `nParam K`. -/
instance instNeZeroNParam (K : ℕ) : NeZero (nParam K) :=
  ⟨(nParam_pos K).ne'⟩

/-- `NeZero (qParam K)` instance for modular arithmetic modulo `qParam K`. -/
instance instNeZeroQParam (K : ℕ) : NeZero (qParam K) :=
  ⟨(qParam_pos K).ne'⟩

/-! ### Coprimality and CRT ring isomorphism -/

/-- For a positive even integer `K`, `qOuter K` and `nParam K` are coprime. -/
theorem coprime_qOuter_nParam {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    Nat.Coprime (qOuter K) (nParam K) := by
  have hs_odd : Odd (sParam K) := odd_sParam hKpos
  have hs2 : Nat.Coprime (sParam K) 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    rw [Nat.odd_iff] at hs_odd
    omega
  have hs3 : Nat.Coprime (sParam K) 3 := by
    rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
    rcases hKeven with ⟨m, rfl⟩
    rw [sParam_def, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← two_mul,
      pow_mul]
    have hsq : ((2 : ZMod 3) ^ 2) = 1 := by decide
    rw [hsq, one_pow]
    decide
  have hs12 : Nat.Coprime (sParam K) 12 := (hs2.mul_right hs2).mul_right hs3
  rw [qOuter_def, nParam_def, gadgetMod_def]
  exact (hs12.pow_left 2).pow_right (dParam K)

/-- The Chinese remainder theorem ring isomorphism
`ZMod (qParam K) ≃+* ZMod (qOuter K) × ZMod (nParam K)` for positive even `K`. -/
noncomputable def crtRingEquiv {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    ZMod (qParam K) ≃+* ZMod (qOuter K) × ZMod (nParam K) :=
  ZMod.chineseRemainder (coprime_qOuter_nParam hKpos hKeven)

/-- Evaluation of `Additive.SumDiff.crtRingEquiv` on `z : ZMod (qParam K)`. -/
theorem crtRingEquiv_apply {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) (z : ZMod (qParam K)) :
    crtRingEquiv hKpos hKeven z = ((z.val : ZMod (qOuter K)), (z.val : ZMod (nParam K))) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [map_natCast]
  rfl

/-- `crtRingEquiv` sends `(x : ZMod (qParam K))` to the pair of reductions modulo `qOuter K`
and `nParam K`. -/
theorem crtRingEquiv_apply_intCast {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) (x : ℤ) :
    crtRingEquiv hKpos hKeven (x : ZMod (qParam K)) =
      ((x : ZMod (qOuter K)), (x : ZMod (nParam K))) := by
  rw [map_intCast]
  rfl

/-! ### CRT set `ℛ`, representatives `R`, and two-block set `A_K` -/

/-- The CRT target set `ℛ = ({0} × ℤ/nℤ) ∪ (B × Y)` inside `ZMod (qOuter K) × ZMod (nParam K)`. -/
noncomputable def rCal (K : ℕ) : Finset (ZMod (qOuter K) × ZMod (nParam K)) :=
  (({0} : Finset (ZMod (qOuter K))) ×ˢ Finset.univ) ∪
    (outerB K ×ˢ (gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K)))

/-- Definitional unfolding of `Additive.SumDiff.rCal`. -/
theorem rCal_def (K : ℕ) :
    rCal K = (({0} : Finset (ZMod (qOuter K))) ×ˢ Finset.univ) ∪
      (outerB K ×ˢ (gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K))) :=
  rfl

/-- The set `R ⊆ {0, 1, ..., q - 1}` of least nonnegative representatives of the CRT preimage of
`ℛ`. -/
def rSet (K : ℕ) : Finset ℤ :=
  ((Finset.range (qParam K)).image Nat.cast).filter fun x : ℤ ↦
    (x : ZMod (qOuter K)) = 0 ∨
      ((x : ZMod (qOuter K)) ∈ outerB K ∧ (x % (nParam K : ℤ)) ∈ gadgetSet (dParam K))

/-- Definitional unfolding of `Additive.SumDiff.rSet`. -/
theorem rSet_def (K : ℕ) :
    rSet K = ((Finset.range (qParam K)).image Nat.cast).filter fun x : ℤ ↦
      (x : ZMod (qOuter K)) = 0 ∨
        ((x : ZMod (qOuter K)) ∈ outerB K ∧ (x % (nParam K : ℤ)) ∈ gadgetSet (dParam K)) :=
  rfl

/-- The two-block integer witness set `A_K = R + q * {0, 1} = R ∪ (R + q)`. -/
def witnessSet (K : ℕ) : Finset ℤ :=
  doubleBlock (qParam K) (rSet K)

/-- Definitional unfolding of `Additive.SumDiff.witnessSet`. -/
theorem witnessSet_def (K : ℕ) : witnessSet K = doubleBlock (qParam K) (rSet K) :=
  rfl

/-- Union decomposition `A_K = R ∪ (R + q)` of `witnessSet K`. -/
theorem witnessSet_eq_union (K : ℕ) :
    witnessSet K = rSet K ∪ (rSet K).image (· + (qParam K : ℤ)) := by
  rw [witnessSet_def, doubleBlock_eq_union]

/-- Every element of `rSet K` lies in the interval `[0, qParam K)`. -/
theorem rSet_bounds {K : ℕ} {x : ℤ} (hx : x ∈ rSet K) : 0 ≤ x ∧ x < (qParam K : ℤ) := by
  rw [rSet_def] at hx
  obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
  rw [mem_range] at hk
  omega

private lemma injOn_intCast_of_bounds {M : ℕ} {S : Finset ℤ}
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x < (M : ℤ)) :
    Set.InjOn ((↑) : ℤ → ZMod M) (S : Set ℤ) := by
  intro x₁ hx₁ x₂ hx₂ hEq
  rw [mem_coe] at hx₁ hx₂
  have hb₁ := hS x₁ hx₁
  have hb₂ := hS x₂ hx₂
  have hdvd : (M : ℤ) ∣ x₁ - x₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hEq, sub_self]
  have habs : |x₁ - x₂| < (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd habs)

private lemma mod_mem_gadgetSet_iff {j : ℕ} {x : ℤ} :
    x % (gadgetMod j : ℤ) ∈ gadgetSet j ↔
      (x : ZMod (gadgetMod j)) ∈ (gadgetSet j).image ((↑) : ℤ → ZMod (gadgetMod j)) := by
  constructor
  · intro hx
    exact mem_image.mpr ⟨x % (gadgetMod j : ℤ), hx, ZMod.intCast_mod x (gadgetMod j)⟩
  · intro hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx
    have hyb := gadgetSet_bounds hy
    have hdvd : (gadgetMod j : ℤ) ∣ y - x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hyx, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    have hx_eq : x = y + (gadgetMod j : ℤ) * (-k) := by
      rw [mul_neg, ← hk]
      omega
    rw [hx_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hyb.1 hyb.2]
    exact hy

/-- The CRT isomorphism identifies the reduction of `rSet K` modulo `qParam K` with `rCal K`. -/
theorem image_crtRingEquiv_rSet {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    ((rSet K).image ((↑) : ℤ → ZMod (qParam K))).image (crtRingEquiv hKpos hKeven) = rCal K := by
  ext ⟨a, b⟩
  rw [mem_image, rCal_def, mem_union, mem_product, mem_singleton, mem_product]
  constructor
  · rintro ⟨z, hz, hzq⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [crtRingEquiv_apply_intCast, Prod.mk.injEq] at hzq
    rcases hzq with ⟨rfl, rfl⟩
    rw [rSet_def, mem_filter] at hx
    rcases hx.2 with h0 | ⟨hxB, hxm⟩
    · exact Or.inl ⟨h0, mem_univ _⟩
    · exact Or.inr ⟨hxB, mod_mem_gadgetSet_iff.mp hxm⟩
  · rintro (⟨rfl, -⟩ | ⟨haB, hbY⟩)
    · let z : ZMod (qParam K) := (crtRingEquiv hKpos hKeven).symm (0, b)
      have hxz : ((z.val : ℤ) : ZMod (qParam K)) = z := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hz_mem : (z.val : ℤ) ∈ rSet K := by
        rw [rSet_def, mem_filter, mem_image]
        refine ⟨⟨z.val, mem_range.mpr (ZMod.val_lt z), rfl⟩, Or.inl ?_⟩
        have hcrt := (crtRingEquiv hKpos hKeven).apply_symm_apply (0, b)
        change crtRingEquiv hKpos hKeven z = (0, b) at hcrt
        rw [← hxz, crtRingEquiv_apply_intCast, Prod.mk.injEq] at hcrt
        exact hcrt.1
      refine ⟨z, mem_image.mpr ⟨(z.val : ℤ), hz_mem, hxz⟩, ?_⟩
      exact (crtRingEquiv hKpos hKeven).apply_symm_apply (0, b)
    · let z : ZMod (qParam K) := (crtRingEquiv hKpos hKeven).symm (a, b)
      have hxz : ((z.val : ℤ) : ZMod (qParam K)) = z := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hcrt : ((z.val : ℤ) : ZMod (qOuter K)) = a ∧
          ((z.val : ℤ) : ZMod (nParam K)) = b := by
        have h := (crtRingEquiv hKpos hKeven).apply_symm_apply (a, b)
        change crtRingEquiv hKpos hKeven z = (a, b) at h
        rw [← hxz, crtRingEquiv_apply_intCast, Prod.mk.injEq] at h
        exact h
      have hz_mem : (z.val : ℤ) ∈ rSet K := by
        rw [rSet_def, mem_filter, mem_image]
        refine ⟨⟨z.val, mem_range.mpr (ZMod.val_lt z), rfl⟩, Or.inr ⟨?_, ?_⟩⟩
        · rwa [hcrt.1]
        · exact mod_mem_gadgetSet_iff.mpr (hcrt.2.symm ▸ hbY)
      refine ⟨z, mem_image.mpr ⟨(z.val : ℤ), hz_mem, hxz⟩, ?_⟩
      exact (crtRingEquiv hKpos hKeven).apply_symm_apply (a, b)

/-- Exact cardinality of `rCal K`. -/
theorem card_rCal {K : ℕ} (hK : 0 < K) :
    #(rCal K) = nParam K + (rhoParam K - 1) * 6 ^ (dParam K) := by
  have hdisj : Disjoint (({0} : Finset (ZMod (qOuter K))) ×ˢ Finset.univ)
      (outerB K ×ˢ (gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K))) := by
    rw [disjoint_left]
    intro p hp₁ hp₂
    rw [mem_product, mem_singleton] at hp₁
    rw [mem_product] at hp₂
    exact zero_notMem_outerB K (hp₁.1 ▸ hp₂.1)
  have hB : #(outerB K) = rhoParam K - 1 := by
    rw [card_outerB hK, rhoParam_eq hK]
    omega
  rw [rCal_def, card_union_of_disjoint hdisj, card_product, card_singleton, one_mul, card_univ,
    ZMod.card, card_product, hB,
    card_image_of_injOn (injOn_intCast_of_bounds (M := nParam K) fun _ hy ↦ gadgetSet_bounds hy),
    card_gadgetSet]

/-- Exact cardinality of `rSet K` for positive even `K`. -/
theorem card_rSet {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    #(rSet K) = nParam K + (rhoParam K - 1) * 6 ^ (dParam K) := by
  rw [← card_rCal hKpos, ← image_crtRingEquiv_rSet hKpos hKeven,
    card_image_of_injective _ (crtRingEquiv hKpos hKeven).injective,
    card_image_of_injOn (injOn_intCast_of_bounds fun _ hx ↦ rSet_bounds hx)]

/-- Exact cardinality formula `|A_K| = 2 * (n + (ρ - 1) * 6 ^ d)`. -/
theorem card_witnessSet_eq {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    #(witnessSet K) = 2 * (nParam K + (rhoParam K - 1) * 6 ^ (dParam K)) := by
  rw [witnessSet_def, card_doubleBlock (qParam K) (rSet K) fun _ hx ↦ rSet_bounds hx,
    card_rSet hKpos hKeven]

/-- The two-block witness set `witnessSet K` has cardinality `2 * #(rSet K)`. -/
theorem card_witnessSet {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    #(witnessSet K) = 2 * #(rSet K) := by
  rw [card_witnessSet_eq hKpos hKeven, card_rSet hKpos hKeven]

/-- For positive even `K`, `witnessSet K` contains at least two integers. -/
theorem two_le_card_witnessSet {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    2 ≤ #(witnessSet K) := by
  rw [card_witnessSet_eq hKpos hKeven]
  have hn : 1 ≤ nParam K := nParam_pos K
  omega

/-! ### Exact modular sumset and difference-set counts -/

private lemma image_add_eq {G H : Type*} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (f : G → H) (hf : ∀ a b, f (a + b) = f a + f b) (A B : Finset G) :
    (A + B).image f = A.image f + B.image f := by
  ext y
  simp only [mem_image, mem_add]
  constructor
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (hf a b).symm⟩
  · rintro ⟨x, ⟨a, ha, rfl⟩, w, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, hf a b⟩

private lemma image_sub_eq {G H : Type*} [Sub G] [Sub H] [DecidableEq G] [DecidableEq H]
    (f : G → H) (hf : ∀ a b, f (a - b) = f a - f b) (A B : Finset G) :
    (A - B).image f = A.image f - B.image f := by
  ext y
  simp only [mem_image, mem_sub]
  constructor
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (hf a b).symm⟩
  · rintro ⟨x, ⟨a, ha, rfl⟩, w, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, hf a b⟩

private lemma rCal_add_rCal_eq_univ {K : ℕ} (hKpos : 0 < K) :
    rCal K + rCal K = Finset.univ := by
  rw [eq_univ_iff_forall]
  rintro ⟨x, y⟩
  have h00 : ((0 : ZMod (qOuter K)), (0 : ZMod (nParam K))) ∈ rCal K := by
    rw [rCal_def, mem_union, mem_product, mem_singleton]
    exact Or.inl ⟨rfl, mem_univ _⟩
  have h0y : ((0 : ZMod (qOuter K)), y) ∈ rCal K := by
    rw [rCal_def, mem_union, mem_product, mem_singleton]
    exact Or.inl ⟨rfl, mem_univ _⟩
  have hY0 : ((0 : ℤ) : ZMod (nParam K)) ∈
      (gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K)) :=
    mem_image_of_mem _ (zero_mem_gadgetSet (dParam K))
  by_cases hx0 : x = 0
  · subst hx0
    simpa using add_mem_add h00 h0y
  · by_cases hxB : x ∈ outerB K
    · have hx0_mem : (x, (0 : ZMod (nParam K))) ∈ rCal K := by
        rw [rCal_def, mem_union, mem_product, mem_product]
        exact Or.inr ⟨hxB, by simpa using hY0⟩
      simpa using add_mem_add h0y hx0_mem
    · have hxI : x ∉ outerI K := by
        intro hxI
        rw [← insert_zero_outerB K, mem_insert] at hxI
        rcases hxI with rfl | hxB'
        · exact hx0 rfl
        · exact hxB hxB'
      obtain ⟨b₁, hb₁, b₂, hb₂, hbx⟩ := mem_add.mp (mem_outerB_add_and_sub hKpos hxI).1
      have hd_ge : 1 ≤ dParam K := dParam_pos K
      have hy_full : y ∈ ((gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K))) +
          ((gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K))) := by
        rw [← image_add_eq _ (fun a b ↦ Int.cast_add a b)]
        change y ∈ (gadgetSet (dParam K) + gadgetSet (dParam K)).image
          ((↑) : ℤ → ZMod (gadgetMod (dParam K)))
        rw [zmod_add_gadgetSet_eq_univ hd_ge]
        exact mem_univ _
      obtain ⟨y₁, hy₁, y₂, hy₂, hyy⟩ := mem_add.mp hy_full
      have h1 : (b₁, y₁) ∈ rCal K := by
        rw [rCal_def, mem_union, mem_product, mem_product]
        exact Or.inr ⟨hb₁, hy₁⟩
      have h2 : (b₂, y₂) ∈ rCal K := by
        rw [rCal_def, mem_union, mem_product, mem_product]
        exact Or.inr ⟨hb₂, hy₂⟩
      have hsum : (b₁, y₁) + (b₂, y₂) = (x, y) := Prod.ext hbx hyy
      rw [← hsum]
      exact add_mem_add h1 h2

/-- Modulo `qParam K`, `rSet K + rSet K` covers every residue class in `ZMod (qParam K)`. -/
theorem zmod_add_rSet_eq_univ {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    (rSet K + rSet K).image ((↑) : ℤ → ZMod (qParam K)) = Finset.univ := by
  let e := crtRingEquiv hKpos hKeven
  have himg : ((rSet K + rSet K).image ((↑) : ℤ → ZMod (qParam K))).image e = Finset.univ := by
    rw [image_add_eq _ (fun a b ↦ Int.cast_add a b), image_add_eq _ (fun a b ↦ map_add e a b),
      image_crtRingEquiv_rSet hKpos hKeven, rCal_add_rCal_eq_univ hKpos]
  rw [eq_univ_iff_forall]
  intro z
  have hz : e z ∈ ((rSet K + rSet K).image ((↑) : ℤ → ZMod (qParam K))).image e := by
    rw [himg]
    exact mem_univ _
  obtain ⟨w, hw, hew⟩ := mem_image.mp hz
  exact e.injective hew ▸ hw

/-- Modulo `qParam K`, the sumset of `rSet K` has cardinality `qParam K`. -/
theorem card_zmod_add_rSet {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    #((rSet K + rSet K).image ((↑) : ℤ → ZMod (qParam K))) = qParam K := by
  rw [zmod_add_rSet_eq_univ hKpos hKeven, card_univ, ZMod.card]

private lemma rCal_sub_rCal_eq {K : ℕ} (hKpos : 0 < K) :
    rCal K - rCal K =
      (outerI K ×ˢ (Finset.univ : Finset (ZMod (nParam K)))) ∪
        ((Finset.univ \ outerI K) ×ˢ
          ((gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K)) -
            (gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K)))) := by
  let Ym : Finset (ZMod (nParam K)) := (gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K))
  ext ⟨x, y⟩
  rw [mem_union, mem_product, mem_product, mem_sdiff]
  constructor
  · intro hxy
    obtain ⟨⟨a₁, b₁⟩, h₁, ⟨a₂, b₂⟩, h₂, hsub⟩ := mem_sub.mp hxy
    rw [Prod.mk_sub_mk, Prod.mk.injEq] at hsub
    rcases hsub with ⟨rfl, rfl⟩
    by_cases hxI : a₁ - a₂ ∈ outerI K
    · exact Or.inl ⟨hxI, mem_univ _⟩
    · have ha_mem : ∀ p ∈ rCal K, p.1 ∈ outerI K := by
        intro p hp
        rw [rCal_def, mem_union, mem_product, mem_singleton, mem_product] at hp
        rcases hp with ⟨hp1, _⟩ | ⟨hpB, _⟩
        · rw [hp1]
          exact zero_mem_outerI K
        · exact outerB_subset_outerI K hpB
      have ha₁_ne : a₁ ≠ 0 := by
        intro ha₁0
        apply hxI
        rw [ha₁0, zero_sub, neg_mem_outerI_iff]
        exact ha_mem _ h₂
      have ha₂_ne : a₂ ≠ 0 := by
        intro ha₂0
        apply hxI
        rw [ha₂0, sub_zero]
        exact ha_mem _ h₁
      have hb₁ : b₁ ∈ Ym := by
        rw [rCal_def, mem_union, mem_product, mem_singleton, mem_product] at h₁
        rcases h₁ with ⟨ha₁0, _⟩ | ⟨_, hb₁⟩
        · exact absurd ha₁0 ha₁_ne
        · exact hb₁
      have hb₂ : b₂ ∈ Ym := by
        rw [rCal_def, mem_union, mem_product, mem_singleton, mem_product] at h₂
        rcases h₂ with ⟨ha₂0, _⟩ | ⟨_, hb₂⟩
        · exact absurd ha₂0 ha₂_ne
        · exact hb₂
      exact Or.inr ⟨⟨mem_univ _, hxI⟩, sub_mem_sub hb₁ hb₂⟩
  · rintro (⟨hxI, _⟩ | ⟨⟨_, hxI⟩, hyY⟩)
    · rw [← insert_zero_outerB K, mem_insert] at hxI
      rcases hxI with rfl | hxB
      · have h0y : ((0 : ZMod (qOuter K)), y) ∈ rCal K := by
          rw [rCal_def, mem_union, mem_product, mem_singleton]
          exact Or.inl ⟨rfl, mem_univ _⟩
        have h00 : ((0 : ZMod (qOuter K)), (0 : ZMod (nParam K))) ∈ rCal K := by
          rw [rCal_def, mem_union, mem_product, mem_singleton]
          exact Or.inl ⟨rfl, mem_univ _⟩
        simpa using sub_mem_sub h0y h00
      · have hx0 : (x, (0 : ZMod (nParam K))) ∈ rCal K := by
          rw [rCal_def, mem_union, mem_product, mem_product]
          exact Or.inr ⟨hxB, mem_image.mpr ⟨0, zero_mem_gadgetSet (dParam K), Int.cast_zero⟩⟩
        have h0ny : ((0 : ZMod (qOuter K)), -y) ∈ rCal K := by
          rw [rCal_def, mem_union, mem_product, mem_singleton]
          exact Or.inl ⟨rfl, mem_univ _⟩
        simpa using sub_mem_sub hx0 h0ny
    · obtain ⟨b₁, hb₁, b₂, hb₂, hbx⟩ := mem_sub.mp (mem_outerB_add_and_sub hKpos hxI).2
      obtain ⟨y₁, hy₁, y₂, hy₂, hyy⟩ := mem_sub.mp hyY
      have h1 : (b₁, y₁) ∈ rCal K := by
        rw [rCal_def, mem_union, mem_product, mem_product]
        exact Or.inr ⟨hb₁, hy₁⟩
      have h2 : (b₂, y₂) ∈ rCal K := by
        rw [rCal_def, mem_union, mem_product, mem_product]
        exact Or.inr ⟨hb₂, hy₂⟩
      have hdiff : (b₁, y₁) - (b₂, y₂) = (x, y) := Prod.ext hbx hyy
      rw [← hdiff]
      exact sub_mem_sub h1 h2

/-- Exact cardinality of `(rSet K - rSet K) mod qParam K`. -/
theorem card_zmod_sub_rSet {K : ℕ} (hKpos : 0 < K) (hKeven : Even K) :
    #((rSet K - rSet K).image ((↑) : ℤ → ZMod (qParam K))) =
      rhoParam K * nParam K + (qOuter K - rhoParam K) * gadgetDiffCount (dParam K) := by
  let e := crtRingEquiv hKpos hKeven
  have himg : ((rSet K - rSet K).image ((↑) : ℤ → ZMod (qParam K))).image e = rCal K - rCal K := by
    rw [image_sub_eq _ (fun a b ↦ Int.cast_sub a b), image_sub_eq _ (fun a b ↦ map_sub e a b),
      image_crtRingEquiv_rSet hKpos hKeven]
  have hcard : #((rSet K - rSet K).image ((↑) : ℤ → ZMod (qParam K))) = #(rCal K - rCal K) := by
    rw [← himg, card_image_of_injective _ e.injective]
  have hdisj : Disjoint (outerI K ×ˢ (Finset.univ : Finset (ZMod (nParam K))))
      ((Finset.univ \ outerI K) ×ˢ
        ((gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K)) -
          (gadgetSet (dParam K)).image ((↑) : ℤ → ZMod (nParam K)))) := by
    rw [disjoint_left]
    intro p hp₁ hp₂
    rw [mem_product] at hp₁ hp₂
    exact (mem_sdiff.mp hp₂.1).2 hp₁.1
  rw [hcard, rCal_sub_rCal_eq hKpos, card_union_of_disjoint hdisj, card_product, card_product,
    ← rhoParam_def K, card_univ, ZMod.card, card_univ_sdiff_outerI K,
    ← image_sub_eq _ (fun a b ↦ Int.cast_sub a b)]
  rfl

end Additive.SumDiff
