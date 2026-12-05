module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Polynomial Isolation and Halving Primitives

This file establishes the finite-field polynomial and integer-moment primitives underlying the
deterministic rectangular Boolean matrix multiplication witness algorithm (**Theorem 1.2**,
`thm:witness-det`, `main.tex:385-387`):

* a computable Bertrand-range prime finder `findPrime`;
* base-`p` Horner polynomial evaluation `polyEvalMod` and its degree collision bound;
* prime-polynomial isolation (`isoSubset`, `exists_isoSubset_unique`);
* affine almost-pairwise-independent halving (`halvingBit`, `halvingBand`) with exact integer
  first/second moments and Chebyshev concentration (`card_bad_halving_le`); and
* pure-`ℕ` multiplicative drift bounds (`pow_halving_lower`, `pow_halving_upper`).

## Main definitions

* `Papers.arxiv_2606_25612.isPrimeTest`, `Papers.arxiv_2606_25612.findPrime`
* `Papers.arxiv_2606_25612.polyEvalMod`
* `Papers.arxiv_2606_25612.isoSubset`
* `Papers.arxiv_2606_25612.halvingBit`, `Papers.arxiv_2606_25612.halvingBand`

## Main results

* `Papers.arxiv_2606_25612.findPrime_spec`
* `Papers.arxiv_2606_25612.card_polyEvalMod_eq_le`
* `Papers.arxiv_2606_25612.exists_isoSubset_unique`
* `Papers.arxiv_2606_25612.card_bad_halving_le`
* `Papers.arxiv_2606_25612.pow_halving_lower`, `Papers.arxiv_2606_25612.pow_halving_upper`
-/

public section

namespace Papers.arxiv_2606_25612

open scoped BigOperators
open Polynomial

/-! ### Deterministic trial-division primality test and Bertrand prime finder -/

/-- Deterministic trial-division primality test on `ℕ`. -/
@[expose] def isPrimeTest (p : ℕ) : Bool :=
  if p < 2 then false
  else ((List.range p).drop 2).all fun d ↦ decide (p % d ≠ 0)

/-- `isPrimeTest p = true` iff `Nat.Prime p`. -/
theorem isPrimeTest_eq_true_iff (p : ℕ) : isPrimeTest p = true ↔ Nat.Prime p := by
  unfold isPrimeTest
  split_ifs with hlt
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · push Not at hlt
    rw [List.all_eq_true]
    constructor
    · intro hall
      rw [Nat.prime_def_lt]
      refine ⟨hlt, fun d hdl hdvd ↦ ?_⟩
      by_cases hd2 : d < 2
      · have hd01 : d = 0 ∨ d = 1 := by omega
        rcases hd01 with rfl | rfl
        · exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega)
        · rfl
      · push Not at hd2
        have hmem : d ∈ (List.range p).drop 2 := by
          rw [List.mem_iff_getElem]
          refine ⟨d - 2, by simp; omega, ?_⟩
          simp only [List.getElem_drop, List.getElem_range]
          omega
        have hne := of_decide_eq_true (hall d hmem)
        exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hne
    · intro hp d hd
      rw [List.mem_iff_getElem] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      simp only [List.length_drop, List.length_range] at hi
      simp only [List.getElem_drop, List.getElem_range, decide_eq_true_eq]
      intro hmod
      have hdvd : 2 + i ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd (2 + i) hdvd with h1 | h2
      · omega
      · omega

/-- Deterministic prime finder returning the least prime in `(m, 2 * m]` for `m ≥ 1` (and `2`
for `m = 0`). -/
@[expose] def findPrime (m : ℕ) : ℕ :=
  match ((List.range m).map fun i ↦ m + 1 + i).find? isPrimeTest with
  | some p => p
  | none => 2

/-- For every `m ≠ 0`, `findPrime m` is a prime in `(m, 2 * m]`. -/
theorem findPrime_spec {m : ℕ} (hm : m ≠ 0) :
    Nat.Prime (findPrime m) ∧ m < findPrime m ∧ findPrime m ≤ 2 * m := by
  obtain ⟨p₀, hp₀, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
  have hsome : (((List.range m).map fun i ↦ m + 1 + i).find? isPrimeTest).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨p₀, ?_, (isPrimeTest_eq_true_iff p₀).mpr hp₀⟩
    rw [List.mem_map]
    exact ⟨p₀ - (m + 1), List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨p, hpfind⟩ := Option.isSome_iff_exists.mp hsome
  have hfp : findPrime m = p := by simp [findPrime, hpfind]
  rw [hfp]
  have hprime : Nat.Prime p := (isPrimeTest_eq_true_iff p).mp (List.find?_some hpfind)
  have hmem := List.mem_of_find?_eq_some hpfind
  rw [List.mem_map] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  rw [List.mem_range] at hi
  exact ⟨hprime, by omega, by omega⟩

/-! ### Base-`p` polynomial evaluation and root collision bound -/

/-- Horner evaluation modulo `p` of the `r`-digit base-`p` polynomial of `k` at point `α`. -/
@[expose] def polyEvalMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, k, α => (k % p + α * polyEvalMod p r (k / p) α) % p

/-- `polyEvalMod p r k α` is strictly less than `p` whenever `0 < p`. -/
theorem polyEvalMod_lt {p : ℕ} (hp : 0 < p) (r k α : ℕ) : polyEvalMod p r k α < p := by
  cases r with
  | zero => exact hp
  | succ r' => exact Nat.mod_lt _ hp

/-- The `r`-digit base-`p` polynomial of `k` over `ZMod p`. -/
private noncomputable def digitsPoly (p : ℕ) : ℕ → ℕ → Polynomial (ZMod p)
  | 0, _ => 0
  | r + 1, k => C ((k % p : ℕ) : ZMod p) + X * digitsPoly p r (k / p)

private theorem polyEvalMod_cast_eq_eval (p : ℕ) :
    ∀ (r k α : ℕ), ((polyEvalMod p r k α : ℕ) : ZMod p) =
      (digitsPoly p r k).eval (α : ZMod p)
  | 0, _, _ => by simp [polyEvalMod, digitsPoly]
  | r + 1, k, α => by
    simp only [polyEvalMod, digitsPoly, eval_add, eval_C, eval_mul, eval_X]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, polyEvalMod_cast_eq_eval p r (k / p) α]

private theorem digitsPoly_coeff_eq_zero_of_ge (p : ℕ) :
    ∀ (r k d : ℕ), r ≤ d → (digitsPoly p r k).coeff d = 0
  | 0, _, _, _ => by simp [digitsPoly]
  | r + 1, k, 0, h => by omega
  | r + 1, k, d + 1, h => by
    simp only [digitsPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
    exact digitsPoly_coeff_eq_zero_of_ge p r (k / p) d (by omega)

private theorem digitsPoly_injective {p : ℕ} (hp : 0 < p) :
    ∀ (r k₁ k₂ : ℕ), k₁ < p ^ r → k₂ < p ^ r →
      digitsPoly p r k₁ = digitsPoly p r k₂ → k₁ = k₂
  | 0, k₁, k₂, h₁, h₂, _ => by simp at h₁ h₂; omega
  | r + 1, k₁, k₂, h₁, h₂, heq => by
    have hc0 : (digitsPoly p (r + 1) k₁).coeff 0 = (digitsPoly p (r + 1) k₂).coeff 0 :=
      congrArg (fun P ↦ P.coeff 0) heq
    simp only [digitsPoly, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero] at hc0
    have hmod : k₁ % p = k₂ % p := by
      have hv1 := ZMod.val_natCast_of_lt (Nat.mod_lt k₁ hp)
      have hv2 := ZMod.val_natCast_of_lt (Nat.mod_lt k₂ hp)
      rw [← hv1, ← hv2, hc0]
    have hdiv_poly : digitsPoly p r (k₁ / p) = digitsPoly p r (k₂ / p) := by
      ext d
      have hcd : (digitsPoly p (r + 1) k₁).coeff (d + 1) =
          (digitsPoly p (r + 1) k₂).coeff (d + 1) :=
        congrArg (fun P ↦ P.coeff (d + 1)) heq
      simpa only [digitsPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul] using hcd
    have hd1 : k₁ / p < p ^ r := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [pow_succ, Nat.mul_comm] using h₁
    have hd2 : k₂ / p < p ^ r := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [pow_succ, Nat.mul_comm] using h₂
    have hdiv := digitsPoly_injective hp r (k₁ / p) (k₂ / p) hd1 hd2 hdiv_poly
    calc k₁ = p * (k₁ / p) + k₁ % p := (Nat.div_add_mod k₁ p).symm
      _ = p * (k₂ / p) + k₂ % p := by rw [hdiv, hmod]
      _ = k₂ := Nat.div_add_mod k₂ p

/-- Two distinct indices `k₁, k₂ < p ^ r` agree on at most `r` evaluation points `α ∈ Fin p`
when `p` is prime. -/
theorem card_polyEvalMod_eq_le {p : ℕ} (hp : Nat.Prime p) {r k₁ k₂ : ℕ}
    (hne : k₁ ≠ k₂) (h₁ : k₁ < p ^ r) (h₂ : k₂ < p ^ r) :
    ((Finset.univ : Finset (Fin p)).filter fun α ↦
      polyEvalMod p r k₁ α.val = polyEvalMod p r k₂ α.val).card ≤ r := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Polynomial (ZMod p) := digitsPoly p r k₁ - digitsPoly p r k₂
  have hPne : P ≠ 0 := by
    intro h0
    exact hne (digitsPoly_injective hp.pos r k₁ k₂ h₁ h₂ (sub_eq_zero.mp h0))
  have hdeg : P.natDegree ≤ r := by
    by_contra hgt
    push Not at hgt
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hzero : P.coeff P.natDegree = 0 := by
      simp only [P, coeff_sub,
        digitsPoly_coeff_eq_zero_of_ge p r k₁ P.natDegree (le_of_lt hgt),
        digitsPoly_coeff_eq_zero_of_ge p r k₂ P.natDegree (le_of_lt hgt), sub_self]
    exact hlead hzero
  have hsub : ((Finset.univ : Finset (Fin p)).filter fun α ↦
      polyEvalMod p r k₁ α.val = polyEvalMod p r k₂ α.val).image
        (fun α : Fin p ↦ (α.val : ZMod p)) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    rw [Finset.mem_filter] at hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, eval_sub, ← polyEvalMod_cast_eq_eval, hα.2, sub_self]
  have hinj : Function.Injective (fun α : Fin p ↦ (α.val : ZMod p)) := by
    intro α₁ α₂ heq
    dsimp only at heq
    ext
    have h1 := ZMod.val_natCast_of_lt α₁.isLt
    have h2 := ZMod.val_natCast_of_lt α₂.isLt
    rw [← h1, ← h2, heq]
  calc ((Finset.univ : Finset (Fin p)).filter fun α ↦
        polyEvalMod p r k₁ α.val = polyEvalMod p r k₂ α.val).card
      = (((Finset.univ : Finset (Fin p)).filter fun α ↦
          polyEvalMod p r k₁ α.val = polyEvalMod p r k₂ α.val).image
          fun α : Fin p ↦ (α.val : ZMod p)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ r := hdeg

/-! ### Prime-polynomial isolation family -/

/-- Prime-polynomial isolation mask `T_{α, y} = {k | polyEvalMod q r k α = y}`. -/
@[expose] def isoSubset (q r α y k : ℕ) : Bool :=
  decide (polyEvalMod q r k α = y)

/-- Characterization of `isoSubset` as decidable equality on `polyEvalMod`. -/
theorem isoSubset_eq_true_iff (q r α y k : ℕ) :
    isoSubset q r α y k = true ↔ polyEvalMod q r k α = y := by
  simp [isoSubset]

/-- Any witness set `W ⊆ Fin n` of size `1 ≤ |W| ≤ M` is isolated to cardinality `1` by some
`isoSubset q r α y` whenever `q` is prime, `n ≤ q ^ r`, and `M * r < q`. -/
theorem exists_isoSubset_unique {q r n M : ℕ} (hq : Nat.Prime q) (hn : n ≤ q ^ r)
    {W : Finset (Fin n)} (hpos : 1 ≤ W.card) (hle : W.card ≤ M) (hMr : M * r < q) :
    ∃ (α y : Fin q), (W.filter fun k ↦ isoSubset q r α.val y.val k.val = true).card = 1 := by
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  let W' := W.erase k₀
  have hW'_card : W'.card = W.card - 1 := Finset.card_erase_of_mem hk₀
  let bad : Finset (Fin q) :=
    W'.biUnion fun k ↦ (Finset.univ : Finset (Fin q)).filter fun α ↦
      polyEvalMod q r k.val α.val = polyEvalMod q r k₀.val α.val
  have hbad_lt : bad.card < q := by
    calc bad.card
        ≤ ∑ k ∈ W', ((Finset.univ : Finset (Fin q)).filter fun α ↦
            polyEvalMod q r k.val α.val = polyEvalMod q r k₀.val α.val).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ W', r := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkne : k.val ≠ k₀.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
          exact card_polyEvalMod_eq_le hq hkne (lt_of_lt_of_le k.isLt hn)
            (lt_of_lt_of_le k₀.isLt hn)
      _ = W'.card * r := by simp
      _ ≤ M * r := Nat.mul_le_mul_right r (by omega)
      _ < q := hMr
  have hgood_nonempty : ((Finset.univ : Finset (Fin q)) \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin q)) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle' := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle'
    omega
  obtain ⟨α, hα⟩ := hgood_nonempty
  have hα_not_bad : α ∉ bad := (Finset.mem_sdiff.mp hα).2
  let y : Fin q := ⟨polyEvalMod q r k₀.val α.val, polyEvalMod_lt hq.pos r k₀.val α.val⟩
  refine ⟨α, y, ?_⟩
  have hflt : (W.filter fun k ↦ isoSubset q r α.val y.val k.val = true) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_singleton, isoSubset, decide_eq_true_eq]
    constructor
    · rintro ⟨hkW, heq⟩
      by_contra hne
      have hkW' : k ∈ W' := Finset.mem_erase.mpr ⟨hne, hkW⟩
      apply hα_not_bad
      rw [Finset.mem_biUnion]
      exact ⟨k, hkW', Finset.mem_filter.mpr ⟨Finset.mem_univ α, heq⟩⟩
    · rintro rfl
      exact ⟨hk₀, rfl⟩
  rw [hflt, Finset.card_singleton]

/-! ### Pairwise-independent affine halving and integer Chebyshev concentration -/

/-- Deterministic almost-pairwise-independent halving bit: keeps `k` when
`(a * polyEvalMod p r k α + b) % p < p / 2`. -/
@[expose] def halvingBit (p r α a b k : ℕ) : Bool :=
  decide ((a * polyEvalMod p r k α + b) % p < p / 2)

/-- Characterization of `halvingBit` as a strict inequality modulo `p`. -/
theorem halvingBit_eq_true_iff (p r α a b k : ℕ) :
    halvingBit p r α a b k = true ↔ (a * polyEvalMod p r k α + b) % p < p / 2 := by
  simp [halvingBit]

/-- Pure-`ℕ` concentration band `(4 * K - 1) * c ≤ 8 * K * c' ≤ (4 * K + 1) * c`. -/
@[expose] def halvingBand (K c c' : ℕ) : Bool :=
  decide ((4 * K - 1) * c ≤ 8 * K * c' ∧ 8 * K * c' ≤ (4 * K + 1) * c)

/-- Characterization of `halvingBand` as a pair of integer inequalities. -/
theorem halvingBand_eq_true_iff (K c c' : ℕ) :
    halvingBand K c c' = true ↔
      (4 * K - 1) * c ≤ 8 * K * c' ∧ 8 * K * c' ≤ (4 * K + 1) * c := by
  simp [halvingBand]

private theorem card_zmod_val_lt {p : ℕ} [NeZero p] (h : ℕ) (hle : h ≤ p) :
    ((Finset.univ : Finset (ZMod p)).filter fun z ↦ z.val < h).card = h := by
  have hbij : ((Finset.univ : Finset (ZMod p)).filter fun z ↦ z.val < h) =
      (Finset.univ : Finset (Fin h)).image fun i ↦ (i.val : ZMod p) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨⟨z.val, hz⟩, ?_⟩
      simp
    · rintro ⟨i, rfl⟩
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hle)]
      exact i.isLt
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    dsimp only at hij
    ext
    have hi := ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hle)
    have hj := ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hle)
    rw [← hi, ← hj, hij]

private theorem sum_ind_affine_single {p : ℕ} [NeZero p] (h : ℕ) (hle : h ≤ p) (x : ZMod p) :
    ∑ ab : ZMod p × ZMod p, (if (ab.1 * x + ab.2).val < h then (1 : ℤ) else 0) =
      (p : ℤ) * h := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : ZMod p,
      ∑ b : ZMod p, (if (a * x + b).val < h then (1 : ℤ) else 0) = (h : ℤ) := by
    intro a
    let e : ZMod p ≃ ZMod p := Equiv.addLeft (a * x)
    calc ∑ b : ZMod p, (if (a * x + b).val < h then (1 : ℤ) else 0)
        = ∑ z : ZMod p, (if z.val < h then (1 : ℤ) else 0) :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = (((Finset.univ : Finset (ZMod p)).filter fun z ↦ z.val < h).card : ℤ) := by
          simp [Finset.sum_boole]
      _ = (h : ℤ) := by exact_mod_cast card_zmod_val_lt h hle
  simp [hinner]

private theorem sum_ind_affine_pair {p : ℕ} [Fact p.Prime] (h : ℕ) (hle : h ≤ p)
    {x₁ x₂ : ZMod p} (hne : x₁ ≠ x₂) :
    ∑ ab : ZMod p × ZMod p,
      (if (ab.1 * x₁ + ab.2).val < h then (1 : ℤ) else 0) *
      (if (ab.1 * x₂ + ab.2).val < h then (1 : ℤ) else 0) = (h : ℤ) * h := by
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  let f : ZMod p × ZMod p → ZMod p × ZMod p := fun ab ↦ (ab.1 * x₁ + ab.2, ab.1 * x₂ + ab.2)
  let g : ZMod p × ZMod p → ZMod p × ZMod p := fun y ↦
    let a := (y.1 - y.2) * (x₁ - x₂)⁻¹
    (a, y.1 - a * x₁)
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := f
      invFun := g
      left_inv := fun ⟨a, b⟩ ↦ by
        simp only [f, g, Prod.mk.injEq]
        have ha : (a * x₁ + b - (a * x₂ + b)) * (x₁ - x₂)⁻¹ = a := by
          have : a * x₁ + b - (a * x₂ + b) = a * (x₁ - x₂) := by ring
          rw [this, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
        refine ⟨ha, ?_⟩
        rw [ha]; ring
      right_inv := fun ⟨y₁, y₂⟩ ↦ by
        simp only [f, g, Prod.mk.injEq]
        refine ⟨by ring, ?_⟩
        have h1 : (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₂ + (y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₁) =
            y₁ - (y₁ - y₂) * ((x₁ - x₂)⁻¹ * (x₁ - x₂)) := by ring
        rw [h1, inv_mul_cancel₀ hdiff, mul_one]; ring }
  calc ∑ ab : ZMod p × ZMod p,
        (if (ab.1 * x₁ + ab.2).val < h then (1 : ℤ) else 0) *
        (if (ab.1 * x₂ + ab.2).val < h then (1 : ℤ) else 0)
      = ∑ y : ZMod p × ZMod p,
          (if y.1.val < h then (1 : ℤ) else 0) * (if y.2.val < h then (1 : ℤ) else 0) :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = (∑ y₁ : ZMod p, (if y₁.val < h then (1 : ℤ) else 0)) *
        (∑ y₂ : ZMod p, (if y₂.val < h then (1 : ℤ) else 0)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        congr 1; ext y₁; dsimp only; rw [Finset.mul_sum]
    _ = (h : ℤ) * h := by
        have hs : ∑ y : ZMod p, (if y.val < h then (1 : ℤ) else 0) = (h : ℤ) := by
          simp only [Finset.sum_boole]
          exact_mod_cast card_zmod_val_lt h hle
        rw [hs]

private theorem halving_variance_bound {p r n : ℕ} (hp : Nat.Prime p) (hn : n ≤ p ^ r)
    (W : Finset (Fin n)) :
    let h := p / 2
    let X : Fin p × Fin p × Fin p → ℤ := fun idx ↦
      ((W.filter fun k ↦
        halvingBit p r idx.1.val idx.2.1.val idx.2.2.val k.val = true).card : ℤ)
    4 * ∑ idx : Fin p × Fin p × Fin p, ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2 ≤
      (p : ℤ) ^ 4 * ((p : ℤ) * W.card + (r : ℤ) * (W.card : ℤ) ^ 2) := by
  intro h X
  have : Fact p.Prime := ⟨hp⟩
  have hle : h ≤ p := Nat.div_le_self p 2
  have hpos : 0 < p := hp.pos
  have h4h : 4 * (h : ℤ) * ((p : ℤ) - h) ≤ (p : ℤ) ^ 2 := by
    have : (2 * (h : ℤ) - p) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  let eFin : Fin p ≃ ZMod p :=
    { toFun := fun i ↦ (i.val : ZMod p)
      invFun := fun z ↦ ⟨z.val, z.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  let eAll : (Fin p × Fin p × Fin p) ≃ (ZMod p × ZMod p × ZMod p) :=
    Equiv.prodCongr eFin (Equiv.prodCongr eFin eFin)
  let ev : ZMod p → Fin n → ZMod p := fun α k ↦ ((polyEvalMod p r k.val α.val : ℕ) : ZMod p)
  let ind : ZMod p → ZMod p × ZMod p → Fin n → ℤ := fun α ab k ↦
    if (ab.1 * ev α k + ab.2).val < h then 1 else 0
  let Xz : ZMod p → ZMod p × ZMod p → ℤ := fun α ab ↦ ∑ k ∈ W, ind α ab k
  have hX_eq : ∀ idx : Fin p × Fin p × Fin p,
      X idx = Xz (eFin idx.1) (eFin idx.2.1, eFin idx.2.2) := by
    intro ⟨α, a, b⟩
    simp only [X, Xz, ind, ev, eFin, Equiv.coe_fn_mk]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hα : ((α.val : ZMod p)).val = α.val := ZMod.val_natCast_of_lt α.isLt
    have hval : ((a.val : ZMod p) * ((polyEvalMod p r k.val ((α.val : ZMod p)).val : ℕ) : ZMod p) +
        (b.val : ZMod p)).val = (a.val * polyEvalMod p r k.val α.val + b.val) % p := by
      rw [hα, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    rw [hval]
    simp [halvingBit, h]
  have hsum_equiv :
      ∑ idx : Fin p × Fin p × Fin p, ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2 =
      ∑ α : ZMod p, ∑ ab : ZMod p × ZMod p, ((p : ℤ) * Xz α ab - (h : ℤ) * W.card) ^ 2 := by
    calc ∑ idx : Fin p × Fin p × Fin p, ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2
        = ∑ idx : ZMod p × ZMod p × ZMod p, ((p : ℤ) * Xz idx.1 idx.2 - (h : ℤ) * W.card) ^ 2 :=
          Fintype.sum_equiv eAll _ _ (fun idx ↦ by rw [hX_eq idx]; rfl)
      _ = ∑ α : ZMod p, ∑ ab : ZMod p × ZMod p, ((p : ℤ) * Xz α ab - (h : ℤ) * W.card) ^ 2 :=
          Fintype.sum_prod_type _
  rw [hsum_equiv]
  have hfixed : ∀ α : ZMod p,
      ∑ ab : ZMod p × ZMod p, ((p : ℤ) * Xz α ab - (h : ℤ) * W.card) ^ 2 =
        (p : ℤ) ^ 2 * (h : ℤ) * ((p : ℤ) - h) *
          (((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card : ℤ) := by
    intro α
    have h1 : ∑ ab : ZMod p × ZMod p, Xz α ab = (p : ℤ) * h * W.card := by
      simp only [Xz]
      rw [Finset.sum_comm]
      simp only [ind, sum_ind_affine_single h hle]
      simp [mul_comm, mul_left_comm]
    have h2 : ∑ ab : ZMod p × ZMod p, (Xz α ab) ^ 2 =
        (h : ℤ) ^ 2 * (W.card : ℤ) ^ 2 +
        (h : ℤ) * ((p : ℤ) - h) *
          (((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card : ℤ) := by
      have hsq : ∀ ab : ZMod p × ZMod p,
          (Xz α ab) ^ 2 = ∑ kk ∈ W ×ˢ W, ind α ab kk.1 * ind α ab kk.2 := by
        intro ab
        simp only [Xz, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
        exact Finset.sum_comm
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hpair : ∀ kk ∈ W ×ˢ W,
          ∑ ab : ZMod p × ZMod p, ind α ab kk.1 * ind α ab kk.2 =
            (h : ℤ) ^ 2 +
            if ev α kk.1 = ev α kk.2 then (h : ℤ) * ((p : ℤ) - h) else 0 := by
        intro kk _
        by_cases heq : ev α kk.1 = ev α kk.2
        · simp only [heq, ite_true, ind]
          have hind2 : ∀ ab : ZMod p × ZMod p,
              (if (ab.1 * ev α kk.2 + ab.2).val < h then (1 : ℤ) else 0) *
              (if (ab.1 * ev α kk.2 + ab.2).val < h then (1 : ℤ) else 0) =
              if (ab.1 * ev α kk.2 + ab.2).val < h then (1 : ℤ) else 0 := by
            intro ab; split_ifs <;> ring
          simp_rw [hind2]
          rw [sum_ind_affine_single h hle]
          ring
        · simp only [heq, ite_false, add_zero, ind]
          rw [sum_ind_affine_pair h hle heq]; ring
      rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, Finset.sum_ite]
      ring
    have hexpand : ∀ ab : ZMod p × ZMod p,
        ((p : ℤ) * Xz α ab - (h : ℤ) * W.card) ^ 2 =
          (p : ℤ) ^ 2 * (Xz α ab) ^ 2 - 2 * (p : ℤ) * h * W.card * Xz α ab +
            ((h : ℤ) * W.card) ^ 2 := fun _ ↦ by ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  simp_rw [hfixed, ← Finset.mul_sum]
  have hcoll : ∑ α : ZMod p, (((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card : ℤ) ≤
      (p : ℤ) * W.card + (r : ℤ) * (W.card : ℤ) ^ 2 := by
    have hnat : ∑ α : ZMod p, ((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card ≤
        p * W.card + r * W.card ^ 2 := by
      have hLHS : ∑ α : ZMod p, ((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card =
          ∑ kk ∈ W ×ˢ W, ∑ α : ZMod p, if ev α kk.1 = ev α kk.2 then 1 else 0 := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      rw [hLHS]
      have hpair_le : ∀ kk ∈ W ×ˢ W,
          (∑ α : ZMod p, if ev α kk.1 = ev α kk.2 then 1 else 0) ≤
            (if kk.1 = kk.2 then p else 0) + r := by
        intro kk _
        by_cases heq : kk.1 = kk.2
        · simp only [heq, ite_true]
          have : ∑ _α : ZMod p, (1 : ℕ) = p := by simp
          omega
        · simp only [heq, ite_false, zero_add]
          have hcard : (∑ α : ZMod p, if ev α kk.1 = ev α kk.2 then 1 else 0) =
              ((Finset.univ : Finset (Fin p)).filter fun α ↦
                polyEvalMod p r kk.1.val α.val = polyEvalMod p r kk.2.val α.val).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            refine Fintype.sum_equiv eFin.symm _ _ fun α ↦ ?_
            have hα : (eFin.symm α).val = α.val := rfl
            simp only [ev, hα]
            congr 1
            exact propext ⟨fun hcast ↦ by
                have h1 := ZMod.val_natCast_of_lt (polyEvalMod_lt hpos r kk.1.val α.val)
                have h2 := ZMod.val_natCast_of_lt (polyEvalMod_lt hpos r kk.2.val α.val)
                rw [← h1, ← h2, hcast],
              fun heq' ↦ by rw [heq']⟩
          rw [hcard]
          exact card_polyEvalMod_eq_le hp (fun h ↦ heq (Fin.ext h))
            (lt_of_lt_of_le kk.1.isLt hn) (lt_of_lt_of_le kk.2.isLt hn)
      calc ∑ kk ∈ W ×ˢ W, (∑ α : ZMod p, if ev α kk.1 = ev α kk.2 then 1 else 0)
          ≤ ∑ kk ∈ W ×ˢ W, ((if kk.1 = kk.2 then p else 0) + r) :=
            Finset.sum_le_sum hpair_le
        _ = (∑ kk ∈ W ×ˢ W, if kk.1 = kk.2 then p else 0) + ∑ _kk ∈ W ×ˢ W, r :=
            Finset.sum_add_distrib
        _ = p * W.card + r * W.card ^ 2 := by
            have hdiag : (∑ kk ∈ W ×ˢ W, if kk.1 = kk.2 then p else 0) = p * W.card := by
              rw [Finset.sum_product]
              simp only [Finset.sum_ite_eq]
              have : ∑ k₁ ∈ W, (if k₁ ∈ W then p else 0) = ∑ _k₁ ∈ W, p :=
                Finset.sum_congr rfl fun k₁ hk₁ ↦ by simp [hk₁]
              rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
            rw [hdiag]
            simp only [Finset.sum_const, Finset.card_product, smul_eq_mul]
            ring
    exact_mod_cast hnat
  have hnonneg_sum : 0 ≤ ∑ α : ZMod p,
      (((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  calc 4 * ((p : ℤ) ^ 2 * (h : ℤ) * ((p : ℤ) - h) *
        ∑ α : ZMod p, (((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card : ℤ))
      = (p : ℤ) ^ 2 * (4 * (h : ℤ) * ((p : ℤ) - h)) *
        ∑ α : ZMod p, (((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card : ℤ) := by ring
    _ ≤ (p : ℤ) ^ 2 * (p : ℤ) ^ 2 *
        ∑ α : ZMod p, (((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card : ℤ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h4h (sq_nonneg _)) hnonneg_sum
    _ = (p : ℤ) ^ 4 *
        ∑ α : ZMod p, (((W ×ˢ W).filter fun kk ↦ ev α kk.1 = ev α kk.2).card : ℤ) := by ring
    _ ≤ (p : ℤ) ^ 4 * ((p : ℤ) * W.card + (r : ℤ) * (W.card : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcoll (by positivity)

/-- **Chebyshev halving concentration**: for `K ≥ 1`, prime `p > 2048 * K^4`, `n ≤ p ^ K`, and
any witness set `W ⊆ Fin n` with `|W| ≥ 2048 * K^3`, at most a `1 / (4 * K)` fraction of the
`p^3` hash indices `(α, a, b)` fail `halvingBand K |W| |W ∩ S|`. -/
theorem card_bad_halving_le {K p n : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime p)
    (hp_gt : 2048 * K ^ 4 < p) (hn : n ≤ p ^ K) {W : Finset (Fin n)}
    (hW : 2048 * K ^ 3 ≤ W.card) :
    let bad := (Finset.univ : Finset (Fin p × Fin p × Fin p)).filter fun idx ↦
      halvingBand K W.card (W.filter fun k ↦
        halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val = true).card = false
    4 * K * bad.card ≤ p ^ 3 := by
  intro bad
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · have : 2048 ≤ 2048 * K ^ 4 := by
        have : 1 ≤ K ^ 4 := one_le_pow₀ hK
        omega
      omega
    · exact hodd
  let h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  let X : Fin p × Fin p × Fin p → ℤ := fun idx ↦
    ((W.filter fun k ↦
      halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val = true).card : ℤ)
  have hbad_dev : ∀ idx ∈ bad,
      (p : ℤ) ^ 2 * (W.card : ℤ) ^ 2 ≤
        256 * (K : ℤ) ^ 2 * ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2 := by
    intro idx hidx
    have hfalse : halvingBand K W.card (W.filter fun k ↦
        halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val = true).card = false :=
      (Finset.mem_filter.mp hidx).2
    by_contra hlt
    push Not at hlt
    have habs : 16 * (K : ℤ) * |(p : ℤ) * X idx - (h : ℤ) * W.card| ≤ (p : ℤ) * W.card := by
      have hsq_lt : (16 * (K : ℤ) * |(p : ℤ) * X idx - (h : ℤ) * W.card|) ^ 2 <
          ((p : ℤ) * W.card) ^ 2 := by
        calc (16 * (K : ℤ) * |(p : ℤ) * X idx - (h : ℤ) * W.card|) ^ 2
            = 256 * (K : ℤ) ^ 2 * ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs]; ring
          _ < (p : ℤ) ^ 2 * (W.card : ℤ) ^ 2 := hlt
          _ = ((p : ℤ) * W.card) ^ 2 := by ring
      have h1 : 0 ≤ 16 * (K : ℤ) * |(p : ℤ) * X idx - (h : ℤ) * W.card| := by positivity
      have h2 : 0 ≤ (p : ℤ) * W.card := by positivity
      nlinarith
    have h2hZ : (2 : ℤ) * h + 1 = p := by exact_mod_cast h2h
    have hp8K : 8 * (K : ℤ) ≤ (p : ℤ) := by
      have : K ≤ K ^ 4 := by
        calc K = K ^ 1 := (pow_one K).symm
          _ ≤ K ^ 4 := Nat.pow_le_pow_right hK (by omega)
      have : 8 * K ≤ p := by omega
      exact_mod_cast this
    have hbandZ : 4 * (K : ℤ) * |2 * X idx - (W.card : ℤ)| ≤ (W.card : ℤ) := by
      have htri : (p : ℤ) * |2 * X idx - (W.card : ℤ)| ≤
          2 * |(p : ℤ) * X idx - (h : ℤ) * W.card| + (W.card : ℤ) := by
        have hid : (p : ℤ) * (2 * X idx - (W.card : ℤ)) =
            2 * ((p : ℤ) * X idx - (h : ℤ) * W.card) - (W.card : ℤ) := by
          linear_combination (W.card : ℤ) * h2hZ
        have hlhs : (p : ℤ) * |2 * X idx - (W.card : ℤ)| =
            |2 * ((p : ℤ) * X idx - (h : ℤ) * W.card) - (W.card : ℤ)| := by
          calc (p : ℤ) * |2 * X idx - (W.card : ℤ)|
              = |(p : ℤ)| * |2 * X idx - (W.card : ℤ)| := by
                  rw [abs_of_nonneg (a := (p : ℤ)) (Nat.cast_nonneg p)]
            _ = |(p : ℤ) * (2 * X idx - (W.card : ℤ))| := (abs_mul _ _).symm
            _ = |2 * ((p : ℤ) * X idx - (h : ℤ) * W.card) - (W.card : ℤ)| := by rw [hid]
        rw [hlhs]
        have hstep := abs_sub (2 * ((p : ℤ) * X idx - (h : ℤ) * W.card)) (W.card : ℤ)
        have hWabs : |(W.card : ℤ)| = (W.card : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), hWabs] at hstep
        exact hstep
      have hmul : 16 * (K : ℤ) * ((p : ℤ) * |2 * X idx - (W.card : ℤ)|) ≤
          4 * (p : ℤ) * (W.card : ℤ) := by
        have hK0 : (0 : ℤ) ≤ 16 * K := by positivity
        have hW0 : (0 : ℤ) ≤ W.card := Nat.cast_nonneg _
        nlinarith
      have hp0 : (0 : ℤ) < 4 * p := by have := hp.pos; positivity
      nlinarith
    have hband_true : halvingBand K W.card (W.filter fun k ↦
        halvingBit p K idx.1.val idx.2.1.val idx.2.2.val k.val = true).card = true := by
      simp only [halvingBand, decide_eq_true_eq]
      have hlo_hi := abs_le.mp (show |4 * (K : ℤ) * (2 * X idx - (W.card : ℤ))| ≤ (W.card : ℤ) by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * K)]; exact hbandZ)
      have hK4 : 1 ≤ 4 * K := by omega
      constructor <;> zify [hK4] <;> linarith
    rw [hband_true] at hfalse
    exact Bool.false_ne_true hfalse.symm
  have hsum_bad : (bad.card : ℤ) * ((p : ℤ) ^ 2 * (W.card : ℤ) ^ 2) ≤
      256 * (K : ℤ) ^ 2 *
        ∑ idx : Fin p × Fin p × Fin p, ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2 := by
    calc (bad.card : ℤ) * ((p : ℤ) ^ 2 * (W.card : ℤ) ^ 2)
        = ∑ _idx ∈ bad, ((p : ℤ) ^ 2 * (W.card : ℤ) ^ 2) := by simp
      _ ≤ ∑ idx ∈ bad, 256 * (K : ℤ) ^ 2 * ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2 :=
          Finset.sum_le_sum hbad_dev
      _ ≤ ∑ idx : Fin p × Fin p × Fin p,
            256 * (K : ℤ) ^ 2 * ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = 256 * (K : ℤ) ^ 2 *
            ∑ idx : Fin p × Fin p × Fin p, ((p : ℤ) * X idx - (h : ℤ) * W.card) ^ 2 := by
          rw [← Finset.mul_sum]
  have hvar := halving_variance_bound hp hn W
  have hW_pos : (0 : ℤ) < (W.card : ℤ) := by
    have : 1 ≤ K ^ 3 := one_le_pow₀ hK
    have : 0 < W.card := by omega
    exact_mod_cast this
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hWZ : (2048 : ℤ) * (K : ℤ) ^ 3 ≤ (W.card : ℤ) := by exact_mod_cast hW
  have hpZ : (2048 : ℤ) * (K : ℤ) ^ 4 ≤ (p : ℤ) := by exact_mod_cast (le_of_lt hp_gt)
  have hkey : 32 * (K : ℤ) * (bad.card : ℤ) * ((p : ℤ) ^ 2 * (W.card : ℤ) ^ 2) ≤
      2 * (p : ℤ) ^ 3 * ((p : ℤ) ^ 2 * (W.card : ℤ) ^ 2) := by
    have hstep1 : 4 * ((bad.card : ℤ) * ((p : ℤ) ^ 2 * (W.card : ℤ) ^ 2)) ≤
        256 * (K : ℤ) ^ 2 * ((p : ℤ) ^ 4 * ((p : ℤ) * W.card + (K : ℤ) * (W.card : ℤ) ^ 2)) := by
      have hK2 : (0 : ℤ) ≤ 256 * (K : ℤ) ^ 2 := by positivity
      nlinarith
    have hstep2 : 32 * (K : ℤ) * (bad.card : ℤ) * ((p : ℤ) ^ 2 * (W.card : ℤ) ^ 2) ≤
        2048 * (K : ℤ) ^ 3 * (p : ℤ) ^ 5 * (W.card : ℤ) +
        2048 * (K : ℤ) ^ 4 * (p : ℤ) ^ 4 * (W.card : ℤ) ^ 2 := by
      have hK0 : (0 : ℤ) ≤ 8 * K := by positivity
      nlinarith
    have ht1 : 2048 * (K : ℤ) ^ 3 * (p : ℤ) ^ 5 * (W.card : ℤ) ≤
        (p : ℤ) ^ 5 * (W.card : ℤ) ^ 2 := by
      have hpw : (0 : ℤ) ≤ (p : ℤ) ^ 5 * (W.card : ℤ) := by positivity
      nlinarith
    have ht2 : 2048 * (K : ℤ) ^ 4 * (p : ℤ) ^ 4 * (W.card : ℤ) ^ 2 ≤
        (p : ℤ) ^ 5 * (W.card : ℤ) ^ 2 := by
      have hpw : (0 : ℤ) ≤ (p : ℤ) ^ 4 * (W.card : ℤ) ^ 2 := by positivity
      nlinarith
    linarith
  have hden : (0 : ℤ) < (p : ℤ) ^ 2 * (W.card : ℤ) ^ 2 := by positivity
  have hcancel : 32 * (K : ℤ) * (bad.card : ℤ) ≤ 2 * (p : ℤ) ^ 3 :=
    le_of_mul_le_mul_right hkey hden
  have hZ : 4 * (K : ℤ) * (bad.card : ℤ) ≤ (p : ℤ) ^ 3 := by
    have hnn : 0 ≤ (K : ℤ) * (bad.card : ℤ) := by positivity
    linarith
  exact_mod_cast hZ

/-! ### Pure-`ℕ` Bernoulli and drift bounds across `≤ K` halving steps -/

private theorem bernoulli_sub_aux (K : ℕ) (hK : 1 ≤ K) :
    ∀ s ≤ K, (4 * K - s) * (4 * K) ^ s ≤ 4 * K * (4 * K - 1) ^ s
  | 0, _ => by simp
  | s + 1, hs => by
    have ih := bernoulli_sub_aux K hK s (by omega)
    have hstep : (4 * K - (s + 1)) * (4 * K) ≤ (4 * K - s) * (4 * K - 1) := by
      zify [show s + 1 ≤ 4 * K by omega, show s ≤ 4 * K by omega, show 1 ≤ 4 * K by omega]
      nlinarith
    calc (4 * K - (s + 1)) * (4 * K) ^ (s + 1)
        = (4 * K - (s + 1)) * (4 * K) * (4 * K) ^ s := by rw [pow_succ]; ring
      _ ≤ (4 * K - s) * (4 * K - 1) * (4 * K) ^ s := Nat.mul_le_mul_right _ hstep
      _ = (4 * K - 1) * ((4 * K - s) * (4 * K) ^ s) := by ring
      _ ≤ (4 * K - 1) * (4 * K * (4 * K - 1) ^ s) := Nat.mul_le_mul_left _ ih
      _ = 4 * K * (4 * K - 1) ^ (s + 1) := by rw [pow_succ]; ring

/-- Lower drift bound: `(1 - 1 / (4K))^s ≥ 3 / 4` for `s ≤ K`. -/
theorem pow_halving_lower {K s : ℕ} (hK : 1 ≤ K) (hs : s ≤ K) :
    3 * (4 * K) ^ s ≤ 4 * (4 * K - 1) ^ s := by
  have h := bernoulli_sub_aux K hK s hs
  have h3 : 3 * K ≤ 4 * K - s := by omega
  have hmul : 3 * K * (4 * K) ^ s ≤ 4 * K * (4 * K - 1) ^ s :=
    le_trans (Nat.mul_le_mul_right _ h3) h
  have hmul' : K * (3 * (4 * K) ^ s) ≤ K * (4 * (4 * K - 1) ^ s) := by linarith
  exact Nat.le_of_mul_le_mul_left hmul' (by omega)

private theorem bernoulli_add_aux (K : ℕ) (hK : 1 ≤ K) :
    ∀ s ≤ K, (4 * K - s) * (4 * K + 1) ^ s ≤ 4 * K * (4 * K) ^ s
  | 0, _ => by simp
  | s + 1, hs => by
    have ih := bernoulli_add_aux K hK s (by omega)
    have hstep : (4 * K - (s + 1)) * (4 * K + 1) ≤ (4 * K - s) * (4 * K) := by
      zify [show s + 1 ≤ 4 * K by omega, show s ≤ 4 * K by omega]
      nlinarith
    calc (4 * K - (s + 1)) * (4 * K + 1) ^ (s + 1)
        = (4 * K - (s + 1)) * (4 * K + 1) * (4 * K + 1) ^ s := by rw [pow_succ]; ring
      _ ≤ (4 * K - s) * (4 * K) * (4 * K + 1) ^ s := Nat.mul_le_mul_right _ hstep
      _ = 4 * K * ((4 * K - s) * (4 * K + 1) ^ s) := by ring
      _ ≤ 4 * K * (4 * K * (4 * K) ^ s) := Nat.mul_le_mul_left _ ih
      _ = 4 * K * (4 * K) ^ (s + 1) := by rw [pow_succ]; ring

/-- Upper drift bound: `(1 + 1 / (4K))^s ≤ 4 / 3` for `s ≤ K`. -/
theorem pow_halving_upper {K s : ℕ} (hK : 1 ≤ K) (hs : s ≤ K) :
    3 * (4 * K + 1) ^ s ≤ 4 * (4 * K) ^ s := by
  have h := bernoulli_add_aux K hK s hs
  have h3 : 3 * K ≤ 4 * K - s := by omega
  have hmul : 3 * K * (4 * K + 1) ^ s ≤ 4 * K * (4 * K) ^ s :=
    le_trans (Nat.mul_le_mul_right _ h3) h
  have hmul' : K * (3 * (4 * K + 1) ^ s) ≤ K * (4 * (4 * K) ^ s) := by linarith
  exact Nat.le_of_mul_le_mul_left hmul' (by omega)

end Papers.arxiv_2606_25612
