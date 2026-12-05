module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gábor P. Nagy, Douglas S. McNeil, Attila Vajda,
"Carlet's cyclic-additive conjecture for the Kasami monomials", arXiv:2610.07905,
https://arxiv.org/abs/2610.07905. Original paper copyright (c) 2026 Gábor P. Nagy,
Douglas S. McNeil, Attila Vajda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_07905.HalfSize
public import Papers.arxiv_2610_07905.TwistedRootCount

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.Polynomial.Dickson

/-!
# Multiplicative Phase Formula and All-Character Walsh Formula

This module establishes the Dillon--Kashyap multiplicative phase formula for the sign function of
`kasamiDerivSet K k` and derives the all-character Walsh formula from Section 6 of Gábor P. Nagy,
Douglas S. McNeil, and Attila Vajda, *Carlet's cyclic-additive conjecture for the Kasami monomials*
(`arXiv:2610.07905`).

## Main declarations

- Multiplicative phase formula and all-character Walsh formula:
  `kasamiSignTransform_eq_gaussSum_div`,
  `two_mul_walshCoeff_kasamiDerivSet_eq`.

## Source correspondence

`conjecture-proof-v3.tex` (`arXiv:2610.07905`) under standard Lean
axioms:
- Section 6:
  `kasamiSignTransform_eq_gaussSum_div`,
  `two_mul_walshCoeff_kasamiDerivSet_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_07905

open FiniteField

attribute [local instance] ZMod.algebra

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (j : ℕ) (x y : R) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

private lemma char_two_eq_of_add_eq_zero {R : Type*} [Ring R] [CharP R 2] {x y : R}
    (h : x + y = 0) : x = y := by
  rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h

private lemma exists_unit_add_inv_eq {L : Type*} [Field L] [CharP L 2] [IsAlgClosed L] (z : L) :
    ∃ u : Lˣ, (u : L) + ((u⁻¹ : Lˣ) : L) = z := by
  let P : Polynomial L := Polynomial.X ^ 2 + Polynomial.C z * Polynomial.X + 1
  have hdeg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; decide)
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root P
    (by rw [Polynomial.degree_eq_natDegree hP0, hdeg]; decide)
  have hu_eq : u₀ ^ 2 + z * u₀ + 1 = 0 := by simpa [P, Polynomial.IsRoot] using hu₀
  have hu0 : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu_eq
  refine ⟨Units.mk0 u₀ hu0, ?_⟩
  rw [Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hdiv : u₀ + u₀⁻¹ + z = (u₀ ^ 2 + z * u₀ + 1) / u₀ := by field_simp; ring
  exact char_two_eq_of_add_eq_zero (by rw [hdiv, hu_eq, zero_div])

private lemma dickson_one_one_eval_inv_pow {K : Type*} [Field K] [CharP K 2] (k : ℕ) {y : K}
    (hy : y ≠ 0) :
    (Polynomial.dickson 1 (1 : K) (2 ^ k + 1)).eval y⁻¹ =
      (1 + partialFrobSum k y) ^ 2 / y ^ (2 ^ k + 1) := by
  rw [eq_div_iff (pow_ne_zero _ hy)]
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  apply f.injective
  have hpol : f ((Polynomial.dickson 1 (1 : K) (2 ^ k + 1)).eval y⁻¹ * y ^ (2 ^ k + 1)) =
      (Polynomial.dickson 1 (1 : AlgebraicClosure K) (2 ^ k + 1)).eval (f y)⁻¹ *
        (f y) ^ (2 ^ k + 1) := by
    rw [map_mul, map_pow, ← map_inv₀ f y, ← Polynomial.eval_map_apply,
      Polynomial.map_dickson, map_one]
  have hrhs : f ((1 + partialFrobSum k y) ^ 2) = (1 + partialFrobSum k (f y)) ^ 2 := by
    rw [map_pow, map_add, map_one]; congr 2; simp only [partialFrobSum_def, map_sum, map_pow]
  rw [hpol, hrhs]
  have hfy_ne : f y ≠ 0 := (map_ne_zero f).mpr hy
  obtain ⟨u₀, hu₀⟩ := exists_unit_add_inv_eq (f y)⁻¹
  set u : AlgebraicClosure K := (u₀ : AlgebraicClosure K)
  have hu0 : u ≠ 0 := u₀.ne_zero
  have hfy_inv : (f y)⁻¹ = u + u⁻¹ := by
    simpa [u, Units.val_inv_eq_inv_val] using hu₀.symm
  have hinv_u : u + u⁻¹ ≠ 0 := hfy_inv ▸ inv_ne_zero hfy_ne
  have hfyeq : f y = (u + u⁻¹)⁻¹ := by rw [← hfy_inv, inv_inv]
  have hu1 : u + 1 ≠ 0 := fun h0 ↦
    hinv_u (by rw [char_two_eq_of_add_eq_zero h0, inv_one, CharTwo.add_self_eq_zero])
  have huk1 : u ^ (2 ^ k) + 1 ≠ 0 := fun h0 ↦ by
    have hfrob : (f y)⁻¹ ^ (2 ^ k) = u ^ (2 ^ k) + (u⁻¹) ^ (2 ^ k) := by
      rw [hfy_inv, add_pow_two_pow]
    rw [inv_pow u (2 ^ k), char_two_eq_of_add_eq_zero h0, inv_one,
      CharTwo.add_self_eq_zero] at hfrob
    exact hinv_u (hfy_inv ▸ (pow_eq_zero_iff (by positivity)).mp hfrob)
  let w : AlgebraicClosure K := u / (u + 1)
  have hfy_eq_w : f y = w ^ 2 + w := by
    dsimp only [w]
    rw [hfyeq, show u + u⁻¹ = (u + 1) ^ 2 / u by rw [add_pow_char, one_pow]; field_simp, inv_div]
    field_simp
    calc (1 : AlgebraicClosure K) = (u + u) + 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
      _ = u + (u + 1) := by ring
  have hrk : partialFrobSum k (f y) = w ^ (2 ^ k) + w := by
    rw [hfy_eq_w, partialFrobSum_sq_add_arg]
  have hw_add_one : 1 + w = (u + 1)⁻¹ := by
    dsimp only [w]
    rw [inv_eq_one_div, add_div' _ _ _ hu1, one_mul]
    congr 1
    calc u + 1 + u = (u + u) + 1 := by ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hwk_eq : w ^ (2 ^ k) = u ^ (2 ^ k) / (u ^ (2 ^ k) + 1) := by
    dsimp only [w]; rw [div_pow, add_pow_two_pow, one_pow]
  have h1_add_rk : 1 + partialFrobSum k (f y) =
      (u ^ (2 ^ k + 1) + 1) / ((u ^ (2 ^ k) + 1) * (u + 1)) := by
    calc 1 + partialFrobSum k (f y)
        = u ^ (2 ^ k) / (u ^ (2 ^ k) + 1) + (u + 1)⁻¹ := by
            rw [hrk, show 1 + (w ^ (2 ^ k) + w) = w ^ (2 ^ k) + (1 + w) by ring, hwk_eq, hw_add_one]
      _ = (u ^ (2 ^ k) * (u + 1) + (u ^ (2 ^ k) + 1)) / ((u ^ (2 ^ k) + 1) * (u + 1)) := by
            field_simp
      _ = (u ^ (2 ^ k + 1) + 1) / ((u ^ (2 ^ k) + 1) * (u + 1)) := by
            congr 1; rw [pow_succ]
            calc u ^ (2 ^ k) * (u + 1) + (u ^ (2 ^ k) + 1)
                = u ^ (2 ^ k) * u + (u ^ (2 ^ k) + u ^ (2 ^ k)) + 1 := by ring
              _ = u ^ (2 ^ k) * u + 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hD_eval : (Polynomial.dickson 1 (1 : AlgebraicClosure K) (2 ^ k + 1)).eval (f y)⁻¹ =
      u ^ (2 ^ k + 1) + (u⁻¹) ^ (2 ^ k + 1) := by
    rw [hfy_inv]
    exact Polynomial.dickson_one_one_eval_add_inv u u⁻¹ (mul_inv_cancel₀ hu0) (2 ^ k + 1)
  have hD_simp : (Polynomial.dickson 1 (1 : AlgebraicClosure K) (2 ^ k + 1)).eval (f y)⁻¹ *
      (f y) ^ (2 ^ k + 1) =
      (u ^ (2 * (2 ^ k + 1)) + 1) / ((u ^ 2 + 1) ^ (2 ^ k + 1)) := by
    have hv_eq : u + u⁻¹ = (u ^ 2 + 1) / u := by field_simp
    have hu21 : u ^ 2 + 1 ≠ 0 := by
      rw [show u ^ 2 + 1 = (u + 1) ^ 2 by rw [add_pow_char, one_pow]]
      exact pow_ne_zero 2 hu1
    have hfy_pow : (f y) ^ (2 ^ k + 1) = u ^ (2 ^ k + 1) / (u ^ 2 + 1) ^ (2 ^ k + 1) := by
      rw [hfyeq, hv_eq, inv_div, div_pow]
    have hD_frac : u ^ (2 ^ k + 1) + (u⁻¹) ^ (2 ^ k + 1) =
        (u ^ (2 * (2 ^ k + 1)) + 1) / u ^ (2 ^ k + 1) := by
      rw [inv_pow]
      exact eq_div_of_mul_eq (pow_ne_zero _ hu0)
        (by rw [add_mul, inv_mul_cancel₀ (pow_ne_zero _ hu0), ← pow_add, two_mul])
    rw [hD_eval, hD_frac, hfy_pow]
    have hupow : u ^ (2 ^ k + 1) ≠ 0 := pow_ne_zero _ hu0
    field_simp
  have hdenom : (u ^ 2 + 1) ^ (2 ^ k + 1) = ((u ^ (2 ^ k) + 1) * (u + 1)) ^ 2 := by
    calc (u ^ 2 + 1) ^ (2 ^ k + 1)
        = (u ^ 2 + 1) ^ (2 ^ k) * (u ^ 2 + 1) := by rw [pow_succ]
      _ = ((u ^ (2 ^ k)) ^ 2 + 1) * (u + 1) ^ 2 := by
          rw [add_pow_two_pow k, one_pow, ← pow_mul, mul_comm 2 (2 ^ k), pow_mul,
            show u ^ 2 + 1 = (u + 1) ^ 2 by rw [add_pow_char, one_pow]]
      _ = ((u ^ (2 ^ k) + 1) * (u + 1)) ^ 2 := by
          rw [show (u ^ (2 ^ k)) ^ 2 + 1 = (u ^ (2 ^ k) + 1) ^ 2 by rw [add_pow_char, one_pow],
            mul_pow]
  rw [hD_simp, h1_add_rk, div_pow, hdenom, add_pow_char, one_pow, ← pow_mul, mul_comm (2 ^ k + 1) 2]

/-! ### Gauss sums, Fourier shifts, and reduction to Dickson sums -/

private lemma gaussSum_pow_two_pow_traceAddChar {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (j : ℕ) (φ : MulChar K ℂ) :
    gaussSum (φ ^ (2 ^ j)) (traceAddChar 2 K) = gaussSum φ (traceAddChar 2 K) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, gaussSum_pow_char_traceAddChar 2, ih]

private lemma gaussSum_eq_sum_units_local {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (χ : MulChar K ℂ) (ψ : AddChar K ℂ) :
    gaussSum χ ψ = ∑ u : Kˣ, χ (u : K) * ψ (u : K) := by
  rw [gaussSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
    MulChar.map_zero, zero_mul, zero_add]
  exact Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
    (fun u _ ↦ ⟨(u : K), Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩,
      Units.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_units_mulChar_eq_zero_of_ne_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {θ : MulChar K ℂ} (hθ : θ ≠ 1) :
    ∑ u : Kˣ, θ (u : K) = 0 := by
  have hsum : ∑ a : K, θ a = 0 := MulChar.sum_eq_zero_of_ne_one hθ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
    MulChar.map_zero, zero_add] at hsum
  rw [← hsum]
  exact (Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
    (fun u _ ↦ ⟨(u : K), Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩,
      Units.ext rfl⟩) (fun _ _ ↦ rfl)).symm

private lemma fourier_shift_units {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {θ : MulChar K ℂ} (hθ : θ ≠ 1) (ψ : AddChar K ℂ) (z : K) :
    gaussSum θ⁻¹ ψ * θ z = ∑ u : Kˣ, θ⁻¹ (u : K) * ψ ((u : K) * z) := by
  by_cases hz : z = 0
  · rw [hz, MulChar.map_zero, mul_zero]
    simp_rw [mul_zero, AddChar.map_zero_eq_one, mul_one]
    exact (sum_units_mulChar_eq_zero_of_ne_one (inv_ne_one.mpr hθ)).symm
  · let z₀ : Kˣ := Units.mk0 z hz
    rw [gaussSum_eq_sum_units_local, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight z₀⁻¹) _ _ fun v ↦ ?_
    have hval : (((Equiv.mulRight z₀⁻¹ v : Kˣ) : K) * z) = (v : K) :=
      inv_mul_cancel_right₀ hz (v : K)
    have hchar : θ⁻¹ ((Equiv.mulRight z₀⁻¹ v : Kˣ) : K) = θ⁻¹ (v : K) * θ z := by
      change θ⁻¹ ((v : K) * ((z₀⁻¹ : Kˣ) : K)) = _
      rw [map_mul, MulChar.inv_apply_unit θ z₀⁻¹, inv_inv]
      rfl
    rw [hval, hchar]; ring

private lemma units_pow_two_pow_bijective {K : Type*} [Field K] [Finite K] [CharP K 2] (j : ℕ) :
    Function.Bijective (fun u : Kˣ ↦ u ^ (2 ^ j)) := by
  refine Finite.injective_iff_bijective.mp fun u v huv ↦ Units.ext ?_
  have hval : (u : K) ^ (2 ^ j) = (v : K) ^ (2 ^ j) := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val huv
  have h0 : ((u : K) + (v : K)) ^ (2 ^ j) = 0 := by
    rw [add_pow_two_pow, hval, CharTwo.add_self_eq_zero]
  exact char_two_eq_of_add_eq_zero ((pow_eq_zero_iff (by positivity)).mp h0)

private lemma mulChar_pow_two_pow_eq_one_iff {K : Type*} [Field K] [Finite K] [CharP K 2]
    (j : ℕ) (φ : MulChar K ℂ) :
    φ ^ (2 ^ j) = 1 ↔ φ = 1 := by
  refine ⟨fun h ↦ MulChar.ext fun w ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  obtain ⟨u, rfl⟩ := (units_pow_two_pow_bijective (K := K) j).surjective w
  have hu := congrArg (fun ψ : MulChar K ℂ ↦ ψ (u : K)) h
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hu
  rw [MulChar.one_apply_coe, Units.val_pow_eq_pow_val, map_pow, hu]

private lemma addChar_map_sum {R M : Type*} [AddCommMonoid R] [CommMonoid M] (ψ : AddChar R M)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma traceAddChar_pow_mul_partialFrobSum {K : Type*} [Field K] [CharP K 2] {k : ℕ}
    (hk : 1 ≤ k) (v T : K) :
    traceAddChar 2 K (v ^ (2 ^ (k - 1)) * partialFrobSum k T) =
      traceAddChar 2 K (partialFrobSum k v * T) := by
  rw [partialFrobSum_def, partialFrobSum_def, Finset.mul_sum, Finset.sum_mul, addChar_map_sum,
    addChar_map_sum]
  have hterm : ∀ j ∈ Finset.range k,
      traceAddChar 2 K (v ^ (2 ^ (k - 1)) * T ^ (2 ^ j)) =
        traceAddChar 2 K (v ^ (2 ^ (k - 1 - j)) * T) := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hpow : v ^ (2 ^ (k - 1)) * T ^ (2 ^ j) = (v ^ (2 ^ (k - 1 - j)) * T) ^ (2 ^ j) := by
      rw [mul_pow, ← pow_mul, ← pow_add]; congr 3; omega
    rw [hpow, traceAddChar_two_pow_two_pow]
  rw [Finset.prod_congr rfl hterm]
  exact Finset.prod_range_reflect (fun j ↦ traceAddChar 2 K (v ^ (2 ^ j) * T)) k

private lemma kasamiSignTransform_kasamiDerivSet_eq_sum_units {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (χ : MulChar K ℂ) :
    kasamiSignTransform (kasamiDerivSet K k) χ =
      ∑ T : Kˣ, traceAddChar 2 K (T : K) * χ (kasamiParamPk k (T : K)) := by
  have hbij := kasamiParamPk_bijective_of_odd hK hk hcop
  have hne : ∀ T : Kˣ, kasamiParamPk k (T : K) ≠ 0 := fun T h0 ↦
    T.ne_zero (hbij.injective (h0.trans (kasamiParamPk_zero k).symm))
  let pUnit : Kˣ → Kˣ := fun T ↦ Units.mk0 (kasamiParamPk k (T : K)) (hne T)
  have hpBij : Function.Bijective pUnit :=
    Finite.injective_iff_bijective.mp fun T₁ T₂ h ↦
      Units.ext (hbij.injective (congrArg Units.val h))
  rw [kasamiSignTransform_eq_sum]
  refine (Fintype.sum_bijective pUnit hpBij _ _ fun T ↦ ?_).symm
  change traceAddChar 2 K (T : K) * χ (kasamiParamPk k (T : K)) =
    kasamiSign (kasamiDerivSet K k) (kasamiParamPk k (T : K)) * χ (kasamiParamPk k (T : K))
  rw [kasamiSign_kasamiParamPk_of_odd hK hk hcop (T : K)]

private lemma kasamiSignTransform_eq_dickson_sum {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n)
    {χ : MulChar K ℂ} (hχ : χ ≠ 1) (hχe : χ ^ (2 ^ k + 1) ≠ 1) :
    gaussSum (χ ^ (2 ^ k + 1))⁻¹ (traceAddChar 2 K) *
        kasamiSignTransform (kasamiDerivSet K k) χ =
      gaussSum (χ ^ (2 ^ k))⁻¹ (traceAddChar 2 K) *
        ∑ w : Kˣ,
          (χ ^ (2 ^ (k - 1))) ((Polynomial.dickson 1 (1 : K) (2 ^ k + 1)).eval (w : K)) := by
  set ψ := traceAddChar 2 K
  set e := 2 ^ k + 1
  have hk1 : 1 ≤ k := by rcases hk with ⟨_, rfl⟩; omega
  have hχ2k : χ ^ (2 ^ k) ≠ 1 := mt (mulChar_pow_two_pow_eq_one_iff k χ).mp hχ
  rw [kasamiSignTransform_kasamiDerivSet_eq_sum_units hK hk hcop χ, Finset.mul_sum]
  have hterm1 : ∀ T : Kˣ,
      gaussSum (χ ^ e)⁻¹ ψ * (ψ (T : K) * χ (kasamiParamPk k (T : K))) =
        ∑ u : Kˣ, (χ ^ e)⁻¹ (u : K) *
          ((χ ^ (2 ^ k))⁻¹ (T : K) * ψ ((T : K) + (u : K) * partialFrobSum k (T : K))) := by
    intro T
    have hP : χ (kasamiParamPk k (T : K)) =
        (χ ^ e) (partialFrobSum k (T : K)) * (χ ^ (2 ^ k))⁻¹ (T : K) := by
      rw [kasamiParamPk_def, div_eq_mul_inv, map_mul, map_pow, ← inv_pow, map_pow,
        MulChar.pow_apply' χ (by positivity), MulChar.inv_apply_unit, MulChar.pow_apply_coe,
        Units.val_inv_eq_inv_val]
    calc gaussSum (χ ^ e)⁻¹ ψ * (ψ (T : K) * χ (kasamiParamPk k (T : K)))
        = ψ (T : K) * (χ ^ (2 ^ k))⁻¹ (T : K) *
            ∑ u : Kˣ, (χ ^ e)⁻¹ (u : K) * ψ ((u : K) * partialFrobSum k (T : K)) := by
            rw [hP, ← fourier_shift_units hχe ψ (partialFrobSum k (T : K))]; ring
      _ = ∑ u : Kˣ, (χ ^ e)⁻¹ (u : K) *
            ((χ ^ (2 ^ k))⁻¹ (T : K) * ψ ((T : K) + (u : K) * partialFrobSum k (T : K))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [AddChar.map_add_eq_mul]; ring
  rw [Finset.sum_congr rfl fun T _ ↦ hterm1 T, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hbij_u :
      (∑ u : Kˣ, (χ ^ e)⁻¹ (u : K) *
          ∑ T : Kˣ, (χ ^ (2 ^ k))⁻¹ (T : K) *
            ψ ((T : K) + (u : K) * partialFrobSum k (T : K))) =
        ∑ v : Kˣ, (χ ^ e)⁻¹ ((v ^ (2 ^ (k - 1)) : Kˣ) : K) *
          ∑ T : Kˣ, (χ ^ (2 ^ k))⁻¹ (T : K) *
            ψ ((T : K) + ((v ^ (2 ^ (k - 1)) : Kˣ) : K) * partialFrobSum k (T : K)) :=
    (Fintype.sum_bijective _ (units_pow_two_pow_bijective (K := K) (k - 1)) _ _ fun _ ↦ rfl).symm
  rw [hbij_u]
  have hinner : ∀ v : Kˣ,
      (∑ T : Kˣ, (χ ^ (2 ^ k))⁻¹ (T : K) *
          ψ ((T : K) + ((v ^ (2 ^ (k - 1)) : Kˣ) : K) * partialFrobSum k (T : K))) =
        gaussSum (χ ^ (2 ^ k))⁻¹ ψ * (χ ^ (2 ^ k)) (1 + partialFrobSum k (v : K)) := by
    intro v
    have hrew : ∀ T : Kˣ,
        ψ ((T : K) + ((v ^ (2 ^ (k - 1)) : Kˣ) : K) * partialFrobSum k (T : K)) =
          ψ ((T : K) * (1 + partialFrobSum k (v : K))) := fun T ↦ by
      rw [Units.val_pow_eq_pow_val, AddChar.map_add_eq_mul,
        traceAddChar_pow_mul_partialFrobSum hk1 (v : K) (T : K), ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hrew]
    exact (fourier_shift_units hχ2k ψ (1 + partialFrobSum k (v : K))).symm
  simp_rw [hinner]
  rw [show (∑ v : Kˣ, (χ ^ e)⁻¹ ((v ^ (2 ^ (k - 1)) : Kˣ) : K) *
        (gaussSum (χ ^ (2 ^ k))⁻¹ ψ * (χ ^ (2 ^ k)) (1 + partialFrobSum k (v : K)))) =
      gaussSum (χ ^ (2 ^ k))⁻¹ ψ *
        ∑ v : Kˣ, (χ ^ e)⁻¹ ((v ^ (2 ^ (k - 1)) : Kˣ) : K) *
          (χ ^ (2 ^ k)) (1 + partialFrobSum k (v : K)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  congr 1
  set η := χ ^ (2 ^ (k - 1))
  have hv_eq : ∀ v : Kˣ,
      (χ ^ e)⁻¹ ((v ^ (2 ^ (k - 1)) : Kˣ) : K) *
          (χ ^ (2 ^ k)) (1 + partialFrobSum k (v : K)) =
        η ((Polynomial.dickson 1 (1 : K) e).eval (v : K)⁻¹) := by
    intro v
    have h1 : (χ ^ e)⁻¹ ((v ^ (2 ^ (k - 1)) : Kˣ) : K) = η (((v : K) ^ e)⁻¹) := by
      rw [MulChar.inv_apply_unit, MulChar.pow_apply_coe, ← inv_pow, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, ← map_pow, ← pow_mul, mul_comm (2 ^ (k - 1)) e, pow_mul,
        map_pow, ← MulChar.pow_apply' χ (by positivity), inv_pow]
    have h2 : (χ ^ (2 ^ k)) (1 + partialFrobSum k (v : K)) =
        η ((1 + partialFrobSum k (v : K)) ^ 2) := by
      have hk2 : 2 ^ k = 2 ^ (k - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      rw [hk2, pow_mul, MulChar.pow_apply' η two_ne_zero, map_pow]
    rw [h1, h2, ← map_mul, mul_comm, ← div_eq_mul_inv,
      ← dickson_one_one_eval_inv_pow k v.ne_zero]
  simp_rw [hv_eq]
  exact Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun v ↦ by
    rw [Equiv.inv_apply, Units.val_inv_eq_inv_val]

/-! ### Dickson sum invariance on `AlgebraicClosure K` -/

private lemma range_algebraMap_eq_pow_card {K : Type*} [Field K] [Fintype K] :
    Set.range (algebraMap K (AlgebraicClosure K)) =
      {z : AlgebraicClosure K | z ^ Fintype.card K = z} := by
  classical
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  have hQ2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  let P : Polynomial L := Polynomial.X ^ Fintype.card K - Polynomial.X
  have hdeg : P.natDegree = Fintype.card K := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  let I : Finset L := Finset.univ.image f
  have hI_sub : I ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      FiniteField.pow_card, sub_self]
  have hI_card : I.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  have hEq : I = P.roots.toFinset := Finset.eq_of_subset_of_card_le hI_sub
    (hI_card ▸ (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg.le))
  ext z
  rw [show (z ∈ Set.range f) ↔ z ∈ I by simp [I], hEq, Multiset.mem_toFinset,
    Polynomial.mem_roots hP0, Polynomial.IsRoot]
  simp [P, sub_eq_zero]

private lemma finite_ker_powMonoidHom (L : Type*) [Field L] {N : ℕ} (hN : 1 ≤ N) :
    Finite (powMonoidHom N : Lˣ →* Lˣ).ker := by
  let P : Polynomial L := Polynomial.X ^ N - Polynomial.C 1
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  let _ : Finite {z : L | z ∈ P.roots} := Multiset.finite_toSet P.roots
  have hmem : ∀ u : (powMonoidHom N : Lˣ →* Lˣ).ker, (u.1 : L) ∈ P.roots := fun u ↦ by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot]
    have hu : (u.1 : L) ^ N = 1 := by
      rw [← Units.val_pow_eq_pow_val, show u.1 ^ N = 1 from u.2, Units.val_one]
    simp [P, hu]
  let ι : (powMonoidHom N : Lˣ →* Lˣ).ker → {z : L | z ∈ P.roots} := fun u ↦ ⟨(u.1 : L), hmem u⟩
  exact Finite.of_injective ι fun u₁ u₂ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))

private lemma bijective_pow_of_coprime_of_pow_eq_one {G : Type*} [CommGroup G] {m N : ℕ}
    (hcop : Nat.Coprime m N) (hN : ∀ g : G, g ^ N = 1) :
    Function.Bijective (fun g : G ↦ g ^ m) := by
  have hleft : Function.LeftInverse (fun g : G ↦ g ^ m.gcdA N) (fun g : G ↦ g ^ m) := fun g ↦ by
    dsimp only
    rw [← zpow_natCast g m, ← zpow_mul]
    have h1 : g ^ ((N : ℤ) * m.gcdB N) = 1 := by rw [zpow_mul, zpow_natCast, hN g, one_zpow]
    calc g ^ ((m : ℤ) * m.gcdA N)
        = g ^ ((m : ℤ) * m.gcdA N) * g ^ ((N : ℤ) * m.gcdB N) := by rw [h1, mul_one]
      _ = g ^ ((m : ℤ) * m.gcdA N + (N : ℤ) * m.gcdB N) := (zpow_add g _ _).symm
      _ = g ^ ((m.gcd N : ℕ) : ℤ) := by rw [← Nat.gcd_eq_gcd_ab]
      _ = g := by rw [hcop.gcd_eq_one, Nat.cast_one, zpow_one]
  refine ⟨hleft.injective, fun g ↦ ⟨g ^ m.gcdA N, ?_⟩⟩
  dsimp only
  rw [← zpow_natCast _ m, ← zpow_mul, mul_comm (m.gcdA N) (m : ℤ), zpow_mul, zpow_natCast]
  exact hleft g

private lemma sum_comp_surjective_monoidHom {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (π : G →* H) (hπ : Function.Surjective π) (α : H → ℂ) :
    ∑ g : G, α (π g) = ({k : G | π k = 1}.ncard : ℂ) * ∑ h : H, α h := by
  classical
  have hncard : {k : G | π k = 1}.ncard = (Finset.univ.filter fun k : G ↦ π k = 1).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext k; simp
  rw [hncard,
    ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
      (t := (Finset.univ : Finset H)) (g := π) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hcongr : ∑ g ∈ Finset.univ.filter (fun g : G ↦ π g = h), α (π g) =
      ∑ _ ∈ Finset.univ.filter (fun g : G ↦ π g = h), α h :=
    Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 2
  symm
  obtain ⟨g₀, rfl⟩ := hπ h
  refine Finset.card_bij (fun k _ ↦ k * g₀) (fun k hk ↦ ?_)
    (fun _ _ _ _ hmul ↦ mul_right_cancel hmul)
    (fun g hg ↦ ⟨g * g₀⁻¹, ?_, inv_mul_cancel_right g g₀⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [map_mul, hk, one_mul]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [map_mul, map_inv, hg, mul_inv_cancel]

private lemma nine_dvd_two_pow_add_one_imp_three_dvd {t : ℕ} (h9 : 9 ∣ 2 ^ t + 1) : 3 ∣ t := by
  have h64 : (2 ^ 6) ^ (t / 6) ≡ 1 [MOD 9] := by
    simpa using (show 2 ^ 6 ≡ 1 [MOD 9] by decide).pow (t / 6)
  have hpow : 2 ^ t ≡ 2 ^ (t % 6) [MOD 9] := by
    conv_lhs => rw [← Nat.mod_add_div t 6, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (2 ^ (t % 6))).mul h64
  have hmod := hpow.add_right 1
  rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp h9] at hmod
  have hlt : t % 6 < 6 := Nat.mod_lt t (by decide)
  have hr : t % 6 = 3 := by interval_cases (t % 6) <;> norm_num at hmod; rfl
  omega

private lemma exists_annihilator_coprime_m {n k m : ℕ} (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m) :
    ∃ Q' : ℕ, (Q' = 2 ^ n + 1 ∨ 3 * Q' = 2 ^ n + 1) ∧ Nat.Coprime m Q' := by
  have hdvd3 : ∀ d : ℕ, d ∣ m → d ∣ 2 ^ n + 1 → d ∣ 3 := by
    intro d hdm hdn
    have hd2k : d ∣ 2 ^ (2 * k) - 1 := by
      have hm2k : m ∣ 2 ^ k + 1 := ⟨3, by omega⟩
      have hprod : (2 ^ k + 1) * (2 ^ k - 1) = 2 ^ (2 * k) - 1 := by
        zify [Nat.one_le_two_pow (n := k), Nat.one_le_two_pow (n := 2 * k)]
        rw [mul_comm 2 k, pow_mul]; ring
      exact hdm.trans (hm2k.trans ⟨2 ^ k - 1, hprod.symm⟩)
    have hd2n : d ∣ 2 ^ (2 * n) - 1 := by
      have hprod : (2 ^ n + 1) * (2 ^ n - 1) = 2 ^ (2 * n) - 1 := by
        zify [Nat.one_le_two_pow (n := n), Nat.one_le_two_pow (n := 2 * n)]
        rw [mul_comm 2 n, pow_mul]; ring
      exact hdn.trans ⟨2 ^ n - 1, hprod.symm⟩
    have hdgcd : d ∣ Nat.gcd (2 ^ (2 * k) - 1) (2 ^ (2 * n) - 1) := Nat.dvd_gcd hd2k hd2n
    rwa [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hdgcd
  by_cases h3 : 3 ∣ 2 ^ n + 1
  · obtain ⟨Q', hQ'⟩ := h3
    refine ⟨Q', Or.inr hQ'.symm, ?_⟩
    set g := Nat.gcd m Q'
    have hg3 : g ∣ 3 := hdvd3 g (Nat.gcd_dvd_left m Q')
      ((Nat.gcd_dvd_right m Q').trans ⟨3, by omega⟩)
    rcases (Nat.dvd_prime Nat.prime_three).mp hg3 with hg1 | hg3_eq
    · exact hg1
    · exfalso
      have h3m : 3 ∣ m := hg3_eq ▸ Nat.gcd_dvd_left m Q'
      have h3Q : 3 ∣ Q' := hg3_eq ▸ Nat.gcd_dvd_right m Q'
      have h9k : 9 ∣ 2 ^ k + 1 := by rcases h3m with ⟨a, rfl⟩; exact ⟨a, by omega⟩
      have h9n : 9 ∣ 2 ^ n + 1 := by rcases h3Q with ⟨b, rfl⟩; exact ⟨b, by omega⟩
      have h3g : 3 ∣ Nat.gcd k n := Nat.dvd_gcd
        (nine_dvd_two_pow_add_one_imp_three_dvd h9k)
        (nine_dvd_two_pow_add_one_imp_three_dvd h9n)
      rw [hcop.gcd_eq_one] at h3g; omega
  · refine ⟨2 ^ n + 1, Or.inl rfl, ?_⟩
    set g := Nat.gcd m (2 ^ n + 1)
    rcases (Nat.dvd_prime Nat.prime_three).mp
      (hdvd3 g (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) with hg1 | hg3_eq
    · exact hg1
    · exact absurd (hg3_eq ▸ Nat.gcd_dvd_right m (2 ^ n + 1)) h3

private lemma units_sq_eq_one_iff_char_two {L : Type*} [Field L] [CharP L 2] {u : Lˣ} :
    u ^ 2 = 1 ↔ u = 1 := by
  refine ⟨fun h ↦ Units.ext ?_, fun h ↦ by rw [h, one_pow]⟩
  have hval : (u : L) ^ 2 = 1 := by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
  have hsq : ((u : L) + 1) ^ 2 = 0 := by
    rw [add_pow_char, one_pow, hval, CharTwo.add_self_eq_zero]
  exact char_two_eq_of_add_eq_zero ((pow_eq_zero_iff two_ne_zero).mp hsq)

private lemma units_add_inv_eq_zero_iff_char_two {L : Type*} [Field L] [CharP L 2] {u : Lˣ} :
    (u : L) + ((u⁻¹ : Lˣ) : L) = 0 ↔ u = 1 := by
  rw [Units.val_inv_eq_inv_val]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Units.val_one, inv_one, CharTwo.add_self_eq_zero]⟩
  have heq : (u : L) = (u : L)⁻¹ := char_two_eq_of_add_eq_zero h
  have hsq : (u : L) ^ 2 = 1 := by rw [sq, ← mul_inv_cancel₀ u.ne_zero]; nth_rw 2 [heq]
  exact units_sq_eq_one_iff_char_two.mp (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hsq))

private lemma units_add_inv_eq_iff_char_two {L : Type*} [Field L] [CharP L 2] {u₁ u₂ : Lˣ} :
    (u₁ : L) + ((u₁⁻¹ : Lˣ) : L) = (u₂ : L) + ((u₂⁻¹ : Lˣ) : L) ↔ u₁ = u₂ ∨ u₁ = u₂⁻¹ := by
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  have h1ne : (u₁ : L) ≠ 0 := u₁.ne_zero
  have h2ne : (u₂ : L) ≠ 0 := u₂.ne_zero
  have hfac : ((u₁ : L) + (u₁ : L)⁻¹ + ((u₂ : L) + (u₂ : L)⁻¹)) =
      ((u₁ : L) + (u₂ : L)) * ((u₁ : L) * (u₂ : L) + 1) / ((u₁ : L) * (u₂ : L)) := by
    field_simp; ring
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : ((u₁ : L) + (u₂ : L)) * ((u₁ : L) * (u₂ : L) + 1) = 0 := by
      have hd : ((u₁ : L) + (u₂ : L)) * ((u₁ : L) * (u₂ : L) + 1) / ((u₁ : L) * (u₂ : L)) = 0 := by
        rw [← hfac, h, CharTwo.add_self_eq_zero]
      exact (div_eq_zero_iff.mp hd).resolve_right (mul_ne_zero h1ne h2ne)
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (Units.ext (char_two_eq_of_add_eq_zero h1))
    · exact Or.inr (Units.ext (by
        rw [Units.val_inv_eq_inv_val]
        exact eq_inv_of_mul_eq_one_left (char_two_eq_of_add_eq_zero h2)))
  · rintro (rfl | rfl)
    · rfl
    · rw [Units.val_inv_eq_inv_val, inv_inv, add_comm]

private lemma units_add_inv_pow_two_pow_eq_self_iff {L : Type*} [Field L] [CharP L 2] {n : ℕ}
    (u : Lˣ) :
    ((u : L) + ((u⁻¹ : Lˣ) : L)) ^ (2 ^ n) = (u : L) + ((u⁻¹ : Lˣ) : L) ↔
      u ^ (2 ^ n - 1) = 1 ∨ u ^ (2 ^ n + 1) = 1 := by
  set q := 2 ^ n
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  rw [Units.val_inv_eq_inv_val, add_pow_two_pow, inv_pow]
  set y := (u : L) ^ (q - 1)
  have hune : (u : L) ≠ 0 := u.ne_zero
  have hyne : y ≠ 0 := pow_ne_zero _ hune
  have hq_eq : (u : L) ^ q = y * (u : L) := by
    dsimp only [y]; conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_succ]
  have hq1_eq : (u : L) ^ (q + 1) = y * (u : L) ^ 2 := by rw [pow_succ, hq_eq, mul_assoc, ← sq]
  have hfac : ((u : L) ^ q + ((u : L) ^ q)⁻¹ + ((u : L) + (u : L)⁻¹)) =
      (y + 1) * ((u : L) ^ (q + 1) + 1) / (y * (u : L)) := by
    rw [hq_eq, hq1_eq]; field_simp; ring
  constructor
  · intro h
    have hd : (y + 1) * ((u : L) ^ (q + 1) + 1) / (y * (u : L)) = 0 := by
      rw [← hfac, h, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right (mul_ne_zero hyne hune)) with
      h1 | h2
    · exact Or.inl (Units.ext (by
        simpa [y, Units.val_pow_eq_pow_val] using char_two_eq_of_add_eq_zero h1))
    · exact Or.inr (Units.ext (by
        simpa [Units.val_pow_eq_pow_val] using char_two_eq_of_add_eq_zero h2))
  · intro hor
    have hmul : (y + 1) * ((u : L) ^ (q + 1) + 1) = 0 := by
      rcases hor with h1 | h2
      · have hv : y = 1 := by simpa [y, Units.val_pow_eq_pow_val] using congrArg Units.val h1
        rw [hv, CharTwo.add_self_eq_zero, zero_mul]
      · have hv : (u : L) ^ (q + 1) = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h2
        rw [hv, CharTwo.add_self_eq_zero, mul_zero]
    exact char_two_eq_of_add_eq_zero (by rw [hfac, hmul, zero_div])

private lemma sum_units_dickson_eval_eq_three {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] {n k m : ℕ} (hK : Fintype.card K = 2 ^ n) (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1)) (η : MulChar K ℂ) :
    ∑ w : Kˣ, η ((Polynomial.dickson 1 (1 : K) (2 ^ k + 1)).eval (w : K)) =
      ∑ w : Kˣ, η ((Polynomial.dickson 1 (1 : K) 3).eval (w : K)) := by
  classical
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  set q := 2 ^ n
  have hq2 : 2 ≤ q := by rw [← hK]; exact Fintype.one_lt_card
  let Gminus : Subgroup Lˣ := (powMonoidHom (q - 1) : Lˣ →* Lˣ).ker
  let Gplus : Subgroup Lˣ := (powMonoidHom (q + 1) : Lˣ →* Lˣ).ker
  let _ : Finite Gminus := finite_ker_powMonoidHom L (by omega)
  let _ : Finite Gplus := finite_ker_powMonoidHom L (by omega)
  let _ : Fintype Gminus := Fintype.ofFinite Gminus
  let _ : Fintype Gplus := Fintype.ofFinite Gplus
  let M : Finset Lˣ := (Finset.univ : Finset Gminus).map ⟨Subtype.val, Subtype.val_injective⟩
  let P : Finset Lˣ := (Finset.univ : Finset Gplus).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmemM : ∀ u : Lˣ, u ∈ M ↔ u ^ (q - 1) = 1 := fun u ↦ by simp [M, Gminus, powMonoidHom_apply]
  have hmemP : ∀ u : Lˣ, u ∈ P ↔ u ^ (q + 1) = 1 := fun u ↦ by simp [P, Gplus, powMonoidHom_apply]
  have hdisj : Disjoint (M.erase 1) (P.erase 1) := by
    rw [Finset.disjoint_left]
    intro u huM huP
    rcases Finset.mem_erase.mp huM with ⟨hu1, huM'⟩
    have hm1 := (hmemM u).mp huM'
    have hp1 := (hmemP u).mp (Finset.mem_erase.mp huP).2
    have hq_eq : q + 1 = (q - 1) + 2 := by omega
    have hu2 : u ^ 2 = 1 := by
      calc u ^ 2 = u ^ (q - 1) * u ^ 2 := by rw [hm1, one_mul]
        _ = u ^ (q + 1) := by rw [← pow_add, ← hq_eq]
        _ = 1 := hp1
    exact hu1 (units_sq_eq_one_iff_char_two.mp hu2)
  let S : Finset Lˣ := M.erase 1 ∪ P.erase 1
  let τ : Lˣ → L := fun u ↦ (u : L) + ((u⁻¹ : Lˣ) : L)
  have hmemS : ∀ u : Lˣ, u ∈ S ↔ τ u ∈ Set.range f ∧ τ u ≠ 0 := fun u ↦ by
    rw [range_algebraMap_eq_pow_card, hK, Set.mem_ofPred_eq, show q = 2 ^ n from rfl,
      units_add_inv_pow_two_pow_eq_self_iff, ne_eq, units_add_inv_eq_zero_iff_char_two]
    simp only [S, Finset.mem_union, Finset.mem_erase, hmemM, hmemP]; tauto
  let ηL : L → ℂ := fun z ↦ if hz : z ∈ Set.range f then η hz.choose else 0
  have hηL_apply : ∀ x : K, ηL (f x) = η x := fun x ↦ by
    have hx : f x ∈ Set.range f := ⟨x, rfl⟩
    simp only [ηL, hx, ↓reduceDIte]; exact congrArg η (f.injective hx.choose_spec)
  let h : Lˣ → ℂ := fun v ↦ ηL (τ v)
  have hh1 : h 1 = 0 := by
    have hτ1 : τ 1 = f 0 := by
      dsimp only [τ]; rw [Units.val_one, inv_one, Units.val_one, CharTwo.add_self_eq_zero, map_zero]
    dsimp only [h]; rw [hτ1, hηL_apply, MulChar.map_zero]
  have hdouble : ∀ r : ℕ,
      2 * ∑ w : Kˣ, η ((Polynomial.dickson 1 (1 : K) r).eval (w : K)) =
        (∑ u : Gminus, h ((u ^ r : Gminus) : Lˣ)) +
          (∑ u : Gplus, h ((u ^ r : Gplus) : Lˣ)) := by
    intro r
    have hpart : S = Finset.univ.biUnion fun w : Kˣ ↦ S.filter fun u ↦ τ u = f (w : K) := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun hu ↦ ?_, fun ⟨_, hu, _⟩ ↦ hu⟩
      obtain ⟨x, hx⟩ := ((hmemS u).mp hu).1
      exact ⟨Units.mk0 x fun h0 ↦ ((hmemS u).mp hu).2 (by rw [← hx, h0, map_zero]), hu, hx.symm⟩
    have hpdisj : Set.PairwiseDisjoint ((Finset.univ : Finset Kˣ) : Set Kˣ)
        (fun w : Kˣ ↦ S.filter fun u ↦ τ u = f (w : K)) := fun w₁ _ w₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      exact fun u hu₁ hu₂ ↦ hne (Units.ext (f.injective
        ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)))
    have hfib_sum : ∀ w : Kˣ,
        (∑ u ∈ S.filter (fun u ↦ τ u = f (w : K)), h (u ^ r)) =
          2 * η ((Polynomial.dickson 1 (1 : K) r).eval (w : K)) := by
      intro w
      have hfw_ne : f (w : K) ≠ 0 := (map_ne_zero f).mpr w.ne_zero
      obtain ⟨u₁, hτu₁⟩ := exists_unit_add_inv_eq (f (w : K))
      have hτu₁' : τ u₁ = f (w : K) := hτu₁
      have hu₁_S : u₁ ∈ S := (hmemS u₁).mpr ⟨⟨(w : K), hτu₁'.symm⟩, by rw [hτu₁']; exact hfw_ne⟩
      have hτinv : τ u₁⁻¹ = τ u₁ := by dsimp only [τ]; rw [inv_inv, add_comm]
      have hfib_eq : S.filter (fun u ↦ τ u = f (w : K)) = {u₁, u₁⁻¹} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, hτu⟩ ↦ units_add_inv_eq_iff_char_two.mp (hτu.trans hτu₁.symm), ?_⟩
        rintro (rfl | rfl)
        · exact ⟨hu₁_S, hτu₁'⟩
        · exact ⟨(hmemS u₁⁻¹).mpr ⟨⟨(w : K), (hτinv.trans hτu₁').symm⟩,
            by rw [hτinv, hτu₁']; exact hfw_ne⟩, hτinv.trans hτu₁'⟩
      have hu₁_ne_inv : u₁ ≠ u₁⁻¹ := fun heq ↦ by
        have hsq : u₁ ^ 2 = 1 := by rw [sq]; nth_rw 2 [heq]; exact mul_inv_cancel u₁
        exact hfw_ne (hτu₁ ▸ units_add_inv_eq_zero_iff_char_two.mpr
          (units_sq_eq_one_iff_char_two.mp hsq))
      have hval_u : ∀ u : Lˣ, τ u = f (w : K) →
          h (u ^ r) = η ((Polynomial.dickson 1 (1 : K) r).eval (w : K)) := fun u hτu ↦ by
        have hD : τ (u ^ r) = f ((Polynomial.dickson 1 (1 : K) r).eval (w : K)) := by
          dsimp only [τ]
          rw [Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val,
            ← Polynomial.dickson_one_one_eval_add_inv (u : L) ((u⁻¹ : Lˣ) : L)
              (by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ u.ne_zero]) r,
            show (u : L) + ((u⁻¹ : Lˣ) : L) = f (w : K) from hτu,
            ← Polynomial.eval_map_apply, Polynomial.map_dickson, map_one]
        dsimp only [h]; rw [hD, hηL_apply]
      rw [hfib_eq, Finset.sum_pair hu₁_ne_inv, hval_u u₁ hτu₁',
        hval_u u₁⁻¹ (hτinv.trans hτu₁'), two_mul]
    have hS_sum : ∑ u ∈ S, h (u ^ r) =
        2 * ∑ w : Kˣ, η ((Polynomial.dickson 1 (1 : K) r).eval (w : K)) := by
      conv_lhs => rw [hpart, Finset.sum_biUnion hpdisj]
      rw [Finset.sum_congr rfl fun w _ ↦ hfib_sum w, ← Finset.mul_sum]
    rw [← hS_sum, Finset.sum_union hdisj]
    have h1r : h ((1 : Lˣ) ^ r) = 0 := by rw [one_pow, hh1]
    have hM_er : ∑ x ∈ M.erase 1, h (x ^ r) = ∑ x ∈ M, h (x ^ r) := by
      rw [← Finset.add_sum_erase M (fun x ↦ h (x ^ r)) ((hmemM 1).mpr (one_pow _)), h1r, zero_add]
    have hP_er : ∑ x ∈ P.erase 1, h (x ^ r) = ∑ x ∈ P, h (x ^ r) := by
      rw [← Finset.add_sum_erase P (fun x ↦ h (x ^ r)) ((hmemP 1).mpr (one_pow _)), h1r, zero_add]
    rw [hM_er, hP_er]
    dsimp only [M, P]; rw [Finset.sum_map, Finset.sum_map]; rfl
  have hGminus_eq :
      (∑ u : Gminus, h ((u ^ (2 ^ k + 1) : Gminus) : Lˣ)) =
        ∑ u : Gminus, h ((u ^ 3 : Gminus) : Lˣ) := by
    have hbijM : Function.Bijective (fun u : Gminus ↦ u ^ m) :=
      bijective_pow_of_coprime_of_pow_eq_one hcopm fun u ↦
        Subtype.ext (show (u : Lˣ) ^ (q - 1) = 1 from u.2)
    simp_rw [show ∀ u : Gminus, u ^ (2 ^ k + 1) = (u ^ m) ^ 3 from fun u ↦ by
      rw [hm, mul_comm 3 m, pow_mul]]
    exact Fintype.sum_bijective (fun u : Gminus ↦ u ^ m) hbijM _ _ fun _ ↦ rfl
  have hGplus_eq :
      (∑ u : Gplus, h ((u ^ (2 ^ k + 1) : Gplus) : Lˣ)) =
        ∑ u : Gplus, h ((u ^ 3 : Gplus) : Lˣ) := by
    let π := (powMonoidHom 3 : Gplus →* Gplus).rangeRestrict
    let H3 := (powMonoidHom 3 : Gplus →* Gplus).range
    let _ : Fintype H3 := Fintype.ofFinite H3
    obtain ⟨Q', hQ', hcopQ'⟩ := exists_annihilator_coprime_m hcop hm
    have hH3_pow : ∀ w : H3, w ^ Q' = 1 := by
      rintro ⟨_, ⟨u, rfl⟩⟩
      apply Subtype.ext; apply Subtype.ext
      change (((u : Lˣ) ^ 3) ^ Q') = 1
      rw [← pow_mul]
      rcases hQ' with rfl | h3Q'
      · rw [mul_comm 3 (2 ^ n + 1), pow_mul, show (u : Lˣ) ^ (q + 1) = 1 from u.2, one_pow]
      · rw [h3Q', show (u : Lˣ) ^ (q + 1) = 1 from u.2]
    have hbijH3 : Function.Bijective (fun w : H3 ↦ w ^ m) :=
      bijective_pow_of_coprime_of_pow_eq_one hcopQ' hH3_pow
    have hlhs : (∑ u : Gplus, h ((u ^ (2 ^ k + 1) : Gplus) : Lˣ)) =
        ∑ u : Gplus, h ((((π u) ^ m : H3) : Gplus) : Lˣ) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [show (((π u) ^ m : H3) : Gplus) = u ^ (2 ^ k + 1) by
          change (u ^ 3) ^ m = u ^ (2 ^ k + 1); rw [← pow_mul, ← hm]]
    have hrhs : (∑ u : Gplus, h ((u ^ 3 : Gplus) : Lˣ)) =
        ∑ u : Gplus, h (((π u : H3) : Gplus) : Lˣ) := rfl
    rw [hlhs, hrhs,
      sum_comp_surjective_monoidHom π (MonoidHom.rangeRestrict_surjective _)
        (fun w : H3 ↦ h (((w ^ m : H3) : Gplus) : Lˣ)),
      sum_comp_surjective_monoidHom π (MonoidHom.rangeRestrict_surjective _)
        (fun w : H3 ↦ h (((w : H3) : Gplus) : Lˣ))]
    congr 1
    exact Fintype.sum_bijective (fun w : H3 ↦ w ^ m) hbijH3 _ _ fun _ ↦ rfl
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (by rw [hdouble (2 ^ k + 1), hdouble 3, hGminus_eq, hGplus_eq])

private lemma sum_units_dickson_three_eq_jacobiSum {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] (η : MulChar K ℂ) :
    ∑ w : Kˣ, η ((Polynomial.dickson 1 (1 : K) 3).eval (w : K)) = jacobiSum η (η ^ 2) := by
  have hd3 : ∀ x : K, (Polynomial.dickson 1 (1 : K) 3).eval x = x * (1 - x) ^ 2 := fun x ↦ by
    rw [show Polynomial.dickson 1 (1 : K) 3 =
        Polynomial.X * Polynomial.dickson 1 (1 : K) 2 -
          Polynomial.C 1 * Polynomial.dickson 1 (1 : K) 1 from
        Polynomial.dickson_add_two 1 (1 : K) 1,
      Polynomial.dickson_two, Polynomial.dickson_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.cast_one, one_mul]
    have h31 : (3 : K) - 1 = 0 := by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2; linear_combination h2
    have h1x : (1 - x) ^ 2 = 1 + x ^ 2 := by
      rw [sub_eq_add_neg, CharTwo.neg_eq, add_pow_char, one_pow]
    rw [h31, sub_zero, h1x, sub_eq_add_neg, CharTwo.neg_eq]; ring
  have hterm : ∀ w : Kˣ, η ((Polynomial.dickson 1 (1 : K) 3).eval (w : K)) =
      η (w : K) * (η ^ 2) (1 - (w : K)) := fun w ↦ by
    rw [hd3, map_mul, map_pow, MulChar.pow_apply' η two_ne_zero]
  simp_rw [hterm]
  rw [jacobiSum_eq_sum_sdiff, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Kˣ)),
    Units.val_one, sub_self, MulChar.map_zero, mul_zero, zero_add]
  refine Finset.sum_bij (fun w _ ↦ (w : K)) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ Units.ext h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨w.ne_zero, fun h1 ↦ (Finset.mem_erase.mp hw).1 (Units.ext h1)⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    exact ⟨Units.mk0 x hx.1,
      Finset.mem_erase.mpr ⟨fun h1 ↦ hx.2 (congrArg Units.val h1), Finset.mem_univ _⟩, rfl⟩

/-! ### Multiplicative phase formula and all-character Walsh formula -/

/-- Dillon--Kashyap multiplicative phase formula for the sign function of `kasamiDerivSet K k`:
when `Fintype.card K = 2 ^ n`, `Odd k`, `Nat.Coprime k n`, `2 ^ k + 1 = 3 * m`, and
`Nat.Coprime m (2 ^ n - 1)`, for every multiplicative character `χ : MulChar K ℂ`,
`kasamiSignTransform (kasamiDerivSet K k) χ` equals
`gaussSum χ ψ * gaussSum (χ ^ (2 ^ k + 1)) ψ / gaussSum (χ ^ 3) ψ` where
`ψ = FiniteField.traceAddChar 2 K`. -/
theorem kasamiSignTransform_eq_gaussSum_div {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k m : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1)) (χ : MulChar K ℂ) :
    kasamiSignTransform (kasamiDerivSet K k) χ =
      gaussSum χ (FiniteField.traceAddChar 2 K) *
        gaussSum (χ ^ (2 ^ k + 1)) (FiniteField.traceAddChar 2 K) /
        gaussSum (χ ^ 3) (FiniteField.traceAddChar 2 K) := by
  classical
  set ψ := FiniteField.traceAddChar 2 K
  set e := 2 ^ k + 1
  have hψ : ψ.IsPrimitive := isPrimitive_traceAddChar 2 K
  by_cases hχ3 : χ ^ 3 = 1
  · have hχe : χ ^ e = 1 := by rw [show e = 3 * m from hm, pow_mul, hχ3, one_pow]
    rw [hχ3, hχe, mul_div_assoc, div_self (gaussSum_ne_zero_of_isPrimitive 1 hψ), mul_one,
      kasamiSignTransform_kasamiDerivSet_eq_sum_units hK hk hcop χ, gaussSum_eq_sum_units_local]
    have hbijR := partialFrobSum_bijective_of_odd hK hk hcop
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hR_ne : partialFrobSum k (T : K) ≠ 0 := fun h0 ↦
      T.ne_zero (hbijR.injective (h0.trans (partialFrobSum_zero_right k).symm))
    let u : Kˣ := Units.mk0 (partialFrobSum k (T : K) / (T : K)) (div_ne_zero hR_ne T.ne_zero)
    have hP : kasamiParamPk k (T : K) = (T : K) * (u : K) ^ e := by
      dsimp only [u, e]
      rw [kasamiParamPk_def, Units.val_mk0, div_pow, pow_succ, pow_succ]
      have hTne : (T : K) ≠ 0 := T.ne_zero
      field_simp
    have hu1 : χ ((u : K) ^ e) = 1 := by
      rw [map_pow, ← MulChar.pow_apply_coe χ e u, hχe, MulChar.one_apply_coe]
    rw [hP, map_mul, hu1, mul_one, mul_comm]
  · have hχ : χ ≠ 1 := fun h1 ↦ hχ3 (by rw [h1, one_pow])
    have he_pos : 1 ≤ e := Nat.le_add_left 1 (2 ^ k)
    have hχe : χ ^ e ≠ 1 := by
      intro he1
      obtain ⟨D, hD1, hmD⟩ := exists_pos_mod_inv_of_coprime (K := K) (hK ▸ hcopm)
      have hm1 : 1 ≤ m := by omega
      refine hχ3 (MulChar.ext fun u ↦ ?_)
      have hpow : (u : K) ^ (m * D) = (u : K) := by
        simpa using pow_eq_pow_of_modEq_card_sub_one (u : K) (Nat.mul_pos hm1 hD1) (le_refl 1) hmD
      have hu_e : (χ (u : K)) ^ (3 * m) = 1 := by
        rw [← MulChar.pow_apply_coe χ (3 * m) u, ← hm, he1, MulChar.one_apply_coe]
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← hpow, map_pow, ← pow_mul,
        mul_comm (m * D) 3, ← mul_assoc 3 m D, pow_mul, hu_e, one_pow]
    have hχ2k : χ ^ (2 ^ k) ≠ 1 := mt (mulChar_pow_two_pow_eq_one_iff k χ).mp hχ
    have hk1 : 1 ≤ k := by rcases hk with ⟨_, rfl⟩; omega
    set η := χ ^ (2 ^ (k - 1))
    have hη3_eq : η * η ^ 2 = (χ ^ 3) ^ (2 ^ (k - 1)) := by
      dsimp only [η]; rw [← pow_succ', ← pow_mul, ← pow_mul, mul_comm 3 (2 ^ (k - 1))]
    have hη3_ne : η * η ^ 2 ≠ 1 :=
      hη3_eq ▸ mt (mulChar_pow_two_pow_eq_one_iff (k - 1) (χ ^ 3)).mp hχ3
    have hdick := kasamiSignTransform_eq_dickson_sum hK hk hcop hχ hχe
    rw [show 2 ^ k + 1 = e from rfl, sum_units_dickson_eval_eq_three hK hcop hm hcopm η,
      sum_units_dickson_three_eq_jacobiSum η] at hdick
    have hjac := jacobiSum_mul_nontrivial hη3_ne ψ
    have hg3 : gaussSum (η ^ 2) ψ = gaussSum (χ ^ (2 ^ k)) ψ := by
      dsimp only [η]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk1]
    rw [show gaussSum (η * η ^ 2) ψ = gaussSum (χ ^ 3) ψ by
        rw [hη3_eq, gaussSum_pow_two_pow_traceAddChar],
      gaussSum_pow_two_pow_traceAddChar (k - 1) χ] at hjac
    have hprod1 := gaussSum_mul_inv_of_isPrimitive_char_two hχe hψ
    have hprod2 := gaussSum_mul_inv_of_isPrimitive_char_two hχ2k hψ
    rw [eq_div_iff (gaussSum_ne_zero_of_isPrimitive (χ ^ 3) hψ)]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card K : ℂ) ≠ 0)
    calc (Fintype.card K : ℂ) * (kasamiSignTransform (kasamiDerivSet K k) χ * gaussSum (χ ^ 3) ψ)
        = (gaussSum (χ ^ e) ψ * gaussSum (χ ^ e)⁻¹ ψ) *
            (kasamiSignTransform (kasamiDerivSet K k) χ * gaussSum (χ ^ 3) ψ) := by rw [hprod1]
      _ = gaussSum (χ ^ e) ψ * gaussSum (χ ^ 3) ψ *
            (gaussSum (χ ^ e)⁻¹ ψ * kasamiSignTransform (kasamiDerivSet K k) χ) := by ring
      _ = gaussSum (χ ^ e) ψ * gaussSum (χ ^ 3) ψ *
            (gaussSum (χ ^ (2 ^ k))⁻¹ ψ * jacobiSum η (η ^ 2)) := by rw [hdick]
      _ = gaussSum (χ ^ e) ψ * gaussSum (χ ^ (2 ^ k))⁻¹ ψ *
            (gaussSum (χ ^ 3) ψ * jacobiSum η (η ^ 2)) := by ring
      _ = gaussSum (χ ^ e) ψ * gaussSum (χ ^ (2 ^ k))⁻¹ ψ *
            (gaussSum χ ψ * gaussSum (η ^ 2) ψ) := by rw [hjac]
      _ = (gaussSum (χ ^ (2 ^ k)) ψ * gaussSum (χ ^ (2 ^ k))⁻¹ ψ) *
            (gaussSum χ ψ * gaussSum (χ ^ e) ψ) := by rw [hg3]; ring
      _ = (Fintype.card K : ℂ) * (gaussSum χ ψ * gaussSum (χ ^ e) ψ) := by rw [hprod2]

/-- All-character Walsh formula for `kasamiDerivSet K k`: when `Fintype.card K = 2 ^ n`, `Odd k`,
`Nat.Coprime k n`, `2 ^ k + 1 = 3 * m`, and `Nat.Coprime m (2 ^ n - 1)`, for every nonzero `a : K`,
`2 * walshCoeff ψ (kasamiDerivSet K k) a` equals
`(#K / (#K - 1)) * ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (2 ^ k + 1)) ψ / gaussSum (χ ^ 3) ψ) * χ a`
where `ψ = FiniteField.traceAddChar 2 K`. -/
theorem two_mul_walshCoeff_kasamiDerivSet_eq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k m : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1)) {a : K} (ha : a ≠ 0) :
    2 * walshCoeff (FiniteField.traceAddChar 2 K) (kasamiDerivSet K k) a =
      ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ,
          (gaussSum (χ ^ (2 ^ k + 1)) (FiniteField.traceAddChar 2 K) /
            gaussSum (χ ^ 3) (FiniteField.traceAddChar 2 K)) * χ a := by
  classical
  set ψ := FiniteField.traceAddChar 2 K
  set Δ := kasamiDerivSet K k
  set e := 2 ^ k + 1
  have hψ : ψ.IsPrimitive := isPrimitive_traceAddChar 2 K
  have hQ2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set N := Fintype.card K - 1
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNQ : (N : ℂ) + 1 = (Fintype.card K : ℂ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  have hwalsh : 2 * walshCoeff ψ Δ a =
      1 + ∑ x : Kˣ, kasamiSign Δ (x : K) * ψ (a * (x : K)) := by
    have hfin : Δ.Finite := Set.toFinite Δ
    have hfilter : hfin.toFinset = Finset.univ.filter (· ∈ Δ) := by ext x; simp [Δ]
    rw [walshCoeff_def, finsum_mem_eq_finite_toFinset_sum _ hfin, hfilter, Finset.sum_filter,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
    have h0 : (if (0 : K) ∈ Δ then ψ (a * 0) else 0) = 1 := by
      have h0Δ : (0 : K) ∈ Δ := zero_mem_kasamiDerivSet k
      split_ifs; rw [mul_zero, AddChar.map_zero_eq_one]
    have herase : ∑ x ∈ Finset.univ.erase (0 : K), (if x ∈ Δ then ψ (a * x) else 0) =
        ∑ x : Kˣ, (if (x : K) ∈ Δ then ψ (a * (x : K)) else 0) :=
      Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
        (fun u _ ↦ ⟨(u : K), Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩,
          Units.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [h0, herase, mul_add, mul_one, Finset.mul_sum]
    have hsign : ∀ x : Kˣ, 2 * (if (x : K) ∈ Δ then ψ (a * (x : K)) else 0) =
        ψ (a * (x : K)) + kasamiSign Δ (x : K) * ψ (a * (x : K)) := fun x ↦ by
      split_ifs with hx
      · rw [kasamiSign_of_mem hx]; ring
      · rw [kasamiSign_of_notMem hx]; ring
    simp_rw [hsign]
    rw [Finset.sum_add_distrib]
    have hsum_u : ∑ x : Kˣ, ψ (a * (x : K)) = -1 := by
      simpa [ψ, ha] using sum_units_traceAddChar_mul (Fq := K) 2 a
    rw [hsum_u]; ring
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite (MulChar K ℂ)
  rw [finsum_eq_sum_of_fintype]
  have hsum_fourier : (N : ℂ) * ∑ x : Kˣ, kasamiSign Δ (x : K) * ψ (a * (x : K)) =
      ∑ χ : MulChar K ℂ, kasamiSignTransform Δ χ * gaussSum χ⁻¹ ψ * χ a := by
    rw [Finset.mul_sum]
    have hpt : ∀ x : Kˣ, (N : ℂ) * (kasamiSign Δ (x : K) * ψ (a * (x : K))) =
        ∑ χ : MulChar K ℂ, kasamiSign Δ (x : K) * χ (x : K) * gaussSum χ⁻¹ ψ * χ a := fun x ↦ by
      have hinv := finsum_gaussSum_inv_mul_apply ψ (mul_ne_zero ha x.ne_zero)
      rw [finsum_eq_sum_of_fintype] at hinv
      calc (N : ℂ) * (kasamiSign Δ (x : K) * ψ (a * (x : K)))
          = kasamiSign Δ (x : K) * ∑ χ : MulChar K ℂ, gaussSum χ⁻¹ ψ * χ (a * (x : K)) := by
              rw [mul_left_comm, ← hinv]
        _ = ∑ χ : MulChar K ℂ, kasamiSign Δ (x : K) * χ (x : K) * gaussSum χ⁻¹ ψ * χ a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun χ _ ↦ ?_
              rw [map_mul]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [kasamiSignTransform_eq_sum, Finset.sum_mul, Finset.sum_mul]
  apply mul_left_cancel₀ hNne
  rw [show (N : ℂ) * (((Fintype.card K : ℂ) / (N : ℂ)) *
        ∑ χ : MulChar K ℂ, (gaussSum (χ ^ e) ψ / gaussSum (χ ^ 3) ψ) * χ a) =
      (Fintype.card K : ℂ) *
        ∑ χ : MulChar K ℂ, (gaussSum (χ ^ e) ψ / gaussSum (χ ^ 3) ψ) * χ a by
        rw [← mul_assoc, mul_div_cancel₀ _ hNne],
    hwalsh, mul_add, mul_one, hsum_fourier,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : MulChar K ℂ)), ← add_assoc]
  conv_rhs =>
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : MulChar K ℂ))]
  congr 1
  · have hF1 := kasamiSignTransform_eq_gaussSum_div hK hk hcop hm hcopm 1
    have hg1 : gaussSum (1 : MulChar K ℂ) ψ = -1 := gaussSum_one_of_isPrimitive hψ
    rw [show kasamiSignTransform Δ 1 = _ from hF1, one_pow, one_pow, inv_one, hg1,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
    linear_combination hNQ
  · refine Finset.sum_congr rfl fun χ hχ_mem ↦ ?_
    have hχ : χ ≠ 1 := (Finset.mem_erase.mp hχ_mem).1
    rw [show kasamiSignTransform Δ χ = _ from
      kasamiSignTransform_eq_gaussSum_div hK hk hcop hm hcopm χ]
    calc (gaussSum χ ψ * gaussSum (χ ^ e) ψ / gaussSum (χ ^ 3) ψ) * gaussSum χ⁻¹ ψ * χ a
        = (gaussSum χ ψ * gaussSum χ⁻¹ ψ) * ((gaussSum (χ ^ e) ψ / gaussSum (χ ^ 3) ψ) * χ a) := by
            ring
      _ = (Fintype.card K : ℂ) * ((gaussSum (χ ^ e) ψ / gaussSum (χ ^ 3) ψ) * χ a) := by
            rw [gaussSum_mul_inv_of_isPrimitive_char_two hχ hψ]

end Papers.arxiv_2610_07905
