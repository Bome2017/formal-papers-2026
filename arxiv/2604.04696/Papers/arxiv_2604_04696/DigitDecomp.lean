module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyesung Ji, Hyunah Yu, Jongmin Kim, Wonseok
   Choi, G. Edward Suh, Jung Ho Ahn, "GPIR: Enabling Practical Private Information Retrieval
   with GPUs", arXiv:2604.04696, https://arxiv.org/abs/2604.04696, DOI:
   https://doi.org/10.1145/3797905.3807844. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04696.RnsNtt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Centered Residues, Balanced Digit Decomposition, and Gadget MAC for GPIR

Formalizes the centered modular coefficient representation, balanced base-`z` digit
decomposition (`Dcp`), three-step RNS-NTT decomposition pipeline, gadget multiply-and-accumulate
phase and noise bounds, and operation-level vs. stage-level kernel fusion equivalence of
`arXiv:2604.04696` (Section 2.4 `main.tex:316`, Section 2.5 `main.tex:345-361`, and Section
4.1.2 `main.tex:506-510`), reusing `Cslib.Negacyclic`, `Cslib.abs_negacyclicMul_le`, and
`rnsNTTEquiv` under standard Lean axioms.

## Main definitions

- `centeredMod`: canonical centered lift `ZMod Q → ℤ` into `[-(Q/2), Q/2]` (and
  `[-(Q-1)/2, (Q-1)/2]` for odd `Q`, `main.tex:316`).
- `balDigits`: balanced signed base-`z` digit decomposition `ℤ → Fin ℓ → ℤ` (`main.tex:348`).
- `polyDcp`: coefficient-wise balanced digit decomposition on `Cslib.Negacyclic (ZMod Q) N`.
- `rnsNTTDcp`: full three-step RNS-NTT `Dcp` pipeline (Inverse NTT, RNS reconstruction +
  balanced decomposition, Forward NTT; `main.tex:352-356`).
- `gadgetMAC` / `bfvPhase`: gadget multiply-and-accumulate and BFV decryption phase
  (`main.tex:358-360`).
- `stageLevelSubsKernel` / `opLevelSubsPipeline`: fused stage-level vs. unfused operation-level
  substitution/external-product step (`main.tex:506-510`).

## Main results

- `centeredMod_cast` / `abs_centeredMod_le`: exact cast recovery and centered interval bound.
- `balDigits_reconstruct` / `abs_balDigits_le`: exact base-`z` reconstruction and digit bound
  `|d_i| ≤ z / 2` whenever `|c| ≤ z ^ ℓ / 2`.
- `polyDcp_reconstruct` / `abs_polyDcp_coeffs_le`: polynomial reconstruction in `R_Q` and
  uniform coefficient bound `≤ z / 2` whenever `Q ≤ z ^ ℓ`.
- `rnsNTTDcp_reconstruct`: exact NTT-domain reconstruction across all RNS limbs and points.
- `gadgetMAC_phase` / `gadgetMAC_noise_bound`: exact algebraic phase preservation and
  `ℓ * N * (z / 2) * B_e` noise bound via `Cslib.abs_negacyclicMul_le`.
- `stageLevelSubsKernel_eq_opLevel`: exact semantic equivalence of fused stage-level and
  unfused operation-level kernels (`main.tex:506-510`).
- `onionPIRv2_dcp_params`: concrete verification of `z = 2²²`, `ℓ = 5`, `2¹⁰⁸ < z^ℓ`
  (`main.tex:348`).
-/

public section

namespace Papers.arxiv_2604_04696

open Finset

/-! ### Centered Modular Representatives -/

section CenteredMod

/-- Centered lift of `x : ZMod Q` to `ℤ` (`main.tex:316`): maps `x` to the unique representative
in `[-(Q / 2), Q / 2]` (for `Q > 0`; identity for `Q = 0`). -/
def centeredMod (Q : ℕ) (x : ZMod Q) : ℤ :=
  match Q, x with
  | 0, x => x
  | Q + 1, x =>
    let v : ℤ := (x.val : ℤ)
    if 2 * v ≤ ((Q + 1 : ℕ) : ℤ) then v else v - ((Q + 1 : ℕ) : ℤ)

/-- Casting `centeredMod Q x` back into `ZMod Q` recovers `x`. -/
@[simp] theorem centeredMod_cast (Q : ℕ) (x : ZMod Q) :
    ((centeredMod Q x : ℤ) : ZMod Q) = x := by
  cases Q with
  | zero =>
    simp only [centeredMod]
    exact Int.cast_id
  | succ Q =>
    simp only [centeredMod]
    split_ifs
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    · simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
        sub_zero]

/-- Centered residue bound (`main.tex:316`): for `Q > 0`, `|centeredMod Q x| ≤ Q / 2`. -/
theorem abs_centeredMod_le {Q : ℕ} (hQ : 0 < Q) (x : ZMod Q) :
    |centeredMod Q x| ≤ ((Q / 2 : ℕ) : ℤ) := by
  cases Q with
  | zero => omega
  | succ Q =>
    have hlt : x.val < Q + 1 := x.val_lt
    simp only [centeredMod]
    split_ifs with h
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    · rw [abs_of_neg (by omega)]
      omega

/-- Tight centered interval for odd moduli (`main.tex:316`): for odd `Q`,
`centeredMod Q x ∈ [-(Q - 1) / 2, (Q - 1) / 2]`. -/
theorem centeredMod_odd_bounds {Q : ℕ} (hodd : Q % 2 = 1) (x : ZMod Q) :
    -(((Q - 1) / 2 : ℕ) : ℤ) ≤ centeredMod Q x ∧ centeredMod Q x ≤ (((Q - 1) / 2 : ℕ) : ℤ) := by
  have hQ : 0 < Q := by omega
  have habs := abs_centeredMod_le hQ x
  have hhalf : Q / 2 = (Q - 1) / 2 := by omega
  rw [hhalf, abs_le] at habs
  exact habs

end CenteredMod

/-! ### Balanced Signed Base-`z` Digit Decomposition on `ℤ` -/

section BalancedDigits

/-- Single balanced division remainder modulo `z`: `(c + ⌊z/2⌋) mod z - ⌊z/2⌋`. -/
def balStepDigit (z : ℕ) (c : ℤ) : ℤ :=
  (c + ((z / 2 : ℕ) : ℤ)) % (z : ℤ) - ((z / 2 : ℕ) : ℤ)

/-- Single balanced division quotient modulo `z`: `⌊(c + ⌊z/2⌋) / z⌋`. -/
def balStepQuot (z : ℕ) (c : ℤ) : ℤ :=
  (c + ((z / 2 : ℕ) : ℤ)) / (z : ℤ)

/-- Exact Euclidean step identity: `balStepDigit z c + z * balStepQuot z c = c`. -/
theorem balStepDigit_add_mul_quot (z : ℕ) (c : ℤ) :
    balStepDigit z c + (z : ℤ) * balStepQuot z c = c := by
  simp only [balStepDigit, balStepQuot]
  have h := Int.emod_add_mul_ediv (c + ((z / 2 : ℕ) : ℤ)) (z : ℤ)
  linarith

/-- Every balanced remainder satisfies `|balStepDigit z c| ≤ ⌊z / 2⌋` for `z ≥ 1`. -/
theorem abs_balStepDigit_le {z : ℕ} (hz : 1 ≤ z) (c : ℤ) :
    |balStepDigit z c| ≤ ((z / 2 : ℕ) : ℤ) := by
  simp only [balStepDigit]
  have hzpos : (0 : ℤ) < (z : ℤ) := by omega
  have h0 : 0 ≤ (c + ((z / 2 : ℕ) : ℤ)) % (z : ℤ) := Int.emod_nonneg _ (ne_of_gt hzpos)
  have h1 : (c + ((z / 2 : ℕ) : ℤ)) % (z : ℤ) < (z : ℤ) := Int.emod_lt_of_pos _ hzpos
  rw [abs_le]
  omega

/-- Contraction of the balanced quotient: for `z ≥ 2` and `k ≥ 1`, if `|c| ≤ ⌊z^(k+1) / 2⌋`
then `|balStepQuot z c| ≤ ⌊z^k / 2⌋`. -/
theorem abs_balStepQuot_le {z k : ℕ} (hz : 2 ≤ z) (hk : 1 ≤ k) {c : ℤ}
    (hc : |c| ≤ ((z ^ (k + 1) / 2 : ℕ) : ℤ)) :
    |balStepQuot z c| ≤ ((z ^ k / 2 : ℕ) : ℤ) := by
  rw [abs_le] at hc ⊢
  simp only [balStepQuot]
  have hzpos : (0 : ℤ) < (z : ℤ) := by omega
  have hpow : z ^ (k + 1) = z * z ^ k := by rw [pow_succ, mul_comm]
  rw [hpow] at hc
  rcases Nat.even_or_odd z with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    have hzk_even : 2 ∣ z ^ k := by
      have h2z : 2 ∣ z := ⟨m, by omega⟩
      exact dvd_pow h2z (by omega)
    rcases hzk_even with ⟨t, ht⟩
    have h1 : z * z ^ k / 2 = z * t := by
      rw [ht]
      have : z * (2 * t) = 2 * (z * t) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    have h2 : z ^ k / 2 = t := by
      rw [ht, Nat.mul_div_cancel_left _ (by omega)]
    have h3 : z / 2 = m := by omega
    rw [h1] at hc
    rw [h2, h3]
    constructor
    · rw [Int.le_ediv_iff_mul_le hzpos]
      have hmul : -((t : ℤ)) * (z : ℤ) = -((z * t : ℕ) : ℤ) := by push_cast; ring
      linarith
    · have hlt : c + (m : ℤ) < (((t : ℤ) + 1) * (z : ℤ)) := by
        have hmul : ((t : ℤ) + 1) * (z : ℤ) = ((z * t : ℕ) : ℤ) + (z : ℤ) := by push_cast; ring
        have hmz : (m : ℤ) < (z : ℤ) := by omega
        linarith
      have hdiv_lt : (c + (m : ℤ)) / (z : ℤ) < (t : ℤ) + 1 :=
        (Int.ediv_lt_iff_lt_mul hzpos).mpr hlt
      omega
  · have hm1 : 1 ≤ m := by omega
    have hzk_odd : z ^ k % 2 = 1 := by
      have hz_odd : Odd z := ⟨m, hm⟩
      exact Nat.odd_iff.mp (hz_odd.pow)
    set t : ℕ := z ^ k / 2
    have ht : z ^ k = 2 * t + 1 := by omega
    have h1 : z * z ^ k / 2 = z * t + m := by
      rw [ht, hm]
      have : (2 * m + 1) * (2 * t + 1) = 2 * ((2 * m + 1) * t + m) + 1 := by ring
      rw [this]
      omega
    have h2 : z / 2 = m := by omega
    rw [h1] at hc
    rw [h2]
    constructor
    · rw [Int.le_ediv_iff_mul_le hzpos]
      have hmul : -((t : ℤ)) * (z : ℤ) = -((z * t : ℕ) : ℤ) := by push_cast; ring
      have : ((z * t + m : ℕ) : ℤ) = ((z * t : ℕ) : ℤ) + (m : ℤ) := by push_cast; ring
      linarith
    · have hlt : c + (m : ℤ) < (((t : ℤ) + 1) * (z : ℤ)) := by
        have hmul : ((t : ℤ) + 1) * (z : ℤ) = ((z * t : ℕ) : ℤ) + (z : ℤ) := by push_cast; ring
        have hmz : 2 * (m : ℤ) < (z : ℤ) := by omega
        have : ((z * t + m : ℕ) : ℤ) = ((z * t : ℕ) : ℤ) + (m : ℤ) := by push_cast; ring
        linarith
      have hdiv_lt : (c + (m : ℤ)) / (z : ℤ) < (t : ℤ) + 1 :=
        (Int.ediv_lt_iff_lt_mul hzpos).mpr hlt
      omega

/-- Recursive balanced base-`z` digit decomposition into `ℓ` signed digits (`main.tex:348`):
extracts `ℓ - 1` balanced remainders via `balStepDigit` and places the final quotient in the
top digit `ℓ - 1`. -/
def balDigits (z : ℕ) : (ℓ : ℕ) → ℤ → Fin ℓ → ℤ
  | 0, _, i => i.elim0
  | 1, c, _ => c
  | k + 2, c, i =>
    Fin.cases (balStepDigit z c) (balDigits z (k + 1) (balStepQuot z c)) i

/-- Exact base-`z` digit reconstruction for all `ℓ ≥ 1` and all integers `c : ℤ`. -/
theorem balDigits_reconstruct (z : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : ℤ) :
    ∑ d : Fin ℓ, balDigits z ℓ c d * (z : ℤ) ^ (d : ℕ) = c := by
  cases ℓ with
  | zero => omega
  | succ k =>
    clear hℓ
    induction k generalizing c with
    | zero =>
      simp [balDigits]
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [balDigits, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ']
      have hfactor :
          ∑ i : Fin (k + 1), balDigits z (k + 1) (balStepQuot z c) i *
              ((z : ℤ) * (z : ℤ) ^ (i : ℕ)) =
            (z : ℤ) * ∑ i : Fin (k + 1),
              balDigits z (k + 1) (balStepQuot z c) i * (z : ℤ) ^ (i : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfactor, ih (balStepQuot z c), balStepDigit_add_mul_quot]

/-- Uniform balanced digit bound (`main.tex:348`): for `z ≥ 2` and `ℓ ≥ 1`, whenever
`|c| ≤ ⌊z ^ ℓ / 2⌋`, every digit of `balDigits z ℓ c` satisfies `|d_i| ≤ ⌊z / 2⌋` (hence
lies inside `[-(z / 2), z / 2 + 1]`). -/
theorem abs_balDigits_le {z ℓ : ℕ} (hz : 2 ≤ z) (hℓ : 1 ≤ ℓ) {c : ℤ}
    (hc : |c| ≤ ((z ^ ℓ / 2 : ℕ) : ℤ)) (d : Fin ℓ) :
    |balDigits z ℓ c d| ≤ ((z / 2 : ℕ) : ℤ) := by
  cases ℓ with
  | zero => omega
  | succ k =>
    clear hℓ
    induction k generalizing c with
    | zero =>
      simpa only [balDigits, Nat.zero_add, pow_one] using hc
    | succ k ih =>
      refine Fin.cases ?_ ?_ d
      · simpa only [balDigits, Fin.cases_zero] using abs_balStepDigit_le (by omega) c
      · intro i
        simp only [balDigits, Fin.cases_succ]
        exact ih (abs_balStepQuot_le hz (by omega) hc) i

end BalancedDigits

/-! ### Polynomial `Dcp`, RNS-NTT `Dcp`, Gadget MAC, and Kernel Fusion -/

section PolyAndRnsNTTDcp

/-- Coefficient-wise balanced base-`z` digit decomposition `Dcp` of a polynomial
`a : Cslib.Negacyclic (ZMod Q) N` into `ℓ` small-coefficient integer polynomials
(`main.tex:348,354`). -/
def polyDcp (Q z ℓ N : ℕ) (a : Cslib.Negacyclic (ZMod Q) N) (d : Fin ℓ) :
    Cslib.Negacyclic ℤ N :=
  Cslib.Negacyclic.ofCoeffs fun i ↦ balDigits z ℓ (centeredMod Q (a.coeffs i)) d

/-- Coefficient formula for `polyDcp`. -/
@[simp] theorem polyDcp_coeffs (Q z ℓ N : ℕ) (a : Cslib.Negacyclic (ZMod Q) N)
    (d : Fin ℓ) (i : Fin N) :
    (polyDcp Q z ℓ N a d).coeffs i = balDigits z ℓ (centeredMod Q (a.coeffs i)) d := by
  rfl

/-- Exact polynomial reconstruction modulo `Q`:
`∑ d : Fin ℓ, (z ^ d : ZMod Q) • (polyDcp Q z ℓ N a d mod Q) = a`. -/
theorem polyDcp_reconstruct (Q z : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (N : ℕ)
    (a : Cslib.Negacyclic (ZMod Q) N) :
    ∑ d : Fin ℓ, ((z : ZMod Q) ^ (d : ℕ)) •
      negacyclicMap (Int.castRingHom (ZMod Q)) (polyDcp Q z ℓ N a d) = a := by
  ext i
  rw [Cslib.Negacyclic.coeffs_sum, Finset.sum_apply]
  have hterm : ∀ d : Fin ℓ,
      (((z : ZMod Q) ^ (d : ℕ)) •
          negacyclicMap (Int.castRingHom (ZMod Q)) (polyDcp Q z ℓ N a d)).coeffs i =
        ((balDigits z ℓ (centeredMod Q (a.coeffs i)) d * (z : ℤ) ^ (d : ℕ) : ℤ) : ZMod Q) := by
    intro d
    simp only [Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, negacyclicMap_coeffs,
      polyDcp_coeffs, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  simp_rw [hterm, ← Int.cast_sum, balDigits_reconstruct z hℓ, centeredMod_cast]

/-- Uniform coefficient bound for `polyDcp` (`main.tex:348`): whenever `0 < Q ≤ z ^ ℓ` (e.g.
`z ^ ℓ > Q`) and `z ≥ 2`, `ℓ ≥ 1`, every digit polynomial coefficient satisfies
`|coeff| ≤ ⌊z / 2⌋`. -/
theorem abs_polyDcp_coeffs_le {Q z ℓ : ℕ} (hQ : 0 < Q) (hz : 2 ≤ z) (hℓ : 1 ≤ ℓ)
    (hQz : Q ≤ z ^ ℓ) (N : ℕ) (a : Cslib.Negacyclic (ZMod Q) N) (d : Fin ℓ) (i : Fin N) :
    |(polyDcp Q z ℓ N a d).coeffs i| ≤ ((z / 2 : ℕ) : ℤ) := by
  have h1 : |centeredMod Q (a.coeffs i)| ≤ ((Q / 2 : ℕ) : ℤ) :=
    abs_centeredMod_le hQ (a.coeffs i)
  have h2 : ((Q / 2 : ℕ) : ℤ) ≤ ((z ^ ℓ / 2 : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_le_div_right hQz
  exact abs_balDigits_le hz hℓ (h1.trans h2) d

/-- Three-step RNS-NTT digit decomposition (`main.tex:352-356`):
1. Limb-wise Inverse NTT (`negacyclicINTT`),
2. RNS reconstruction (`rnsPolyEquiv.symm`) followed by coefficient-wise balanced base-`z`
   `polyDcp`,
3. Forward RNS-NTT (`rnsNTTEquiv`) of each of the `ℓ` digit polynomials. -/
noncomputable def rnsNTTDcp {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (z ℓ : ℕ) (v : ∀ r : ι, Fin N → ZMod (q r)) (d : Fin ℓ) :
    ∀ r : ι, Fin N → ZMod (q r) :=
  let a := (rnsNTTEquiv q hcop ψ invN hψ hpr hinvN).symm v
  let dPoly := negacyclicMap (Int.castRingHom (ZMod (∏ r, q r)))
    (polyDcp (∏ r, q r) z ℓ N a d)
  rnsNTTEquiv q hcop ψ invN hψ hpr hinvN dPoly

/-- Exact NTT-domain reconstruction after the three-step RNS-NTT `Dcp` pipeline
(`main.tex:352-356`): recombining the `ℓ` decomposed NTT vectors with powers `z ^ d mod q r`
recovers the original NTT vector `v` identically at every limb `r` and point `j`. -/
theorem rnsNTTDcp_reconstruct {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (z : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : ∀ r : ι, Fin N → ZMod (q r)) (r : ι) (j : Fin N) :
    ∑ d : Fin ℓ, ((z : ZMod (q r)) ^ (d : ℕ)) *
      rnsNTTDcp q hcop ψ invN hψ hpr hinvN z ℓ v d r j = v r j := by
  let e := rnsNTTEquiv q hcop ψ invN hψ hpr hinvN
  let a := e.symm v
  have hrec := polyDcp_reconstruct (∏ r, q r) z hℓ N a
  have hmap := congrArg (fun p ↦ e p r j) hrec
  have he_symm : e a r j = v r j := by
    simp only [a, RingEquiv.apply_symm_apply]
  rw [he_symm] at hmap
  rw [← hmap]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsmul :
      ((z : ZMod (∏ r, q r)) ^ (d : ℕ)) •
        negacyclicMap (Int.castRingHom (ZMod (∏ r, q r))) (polyDcp (∏ r, q r) z ℓ N a d) =
      ((z ^ (d : ℕ) : ℕ) : Cslib.Negacyclic (ZMod (∏ r, q r)) N) *
        negacyclicMap (Int.castRingHom (ZMod (∏ r, q r))) (polyDcp (∏ r, q r) z ℓ N a d) := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [hsmul, map_mul, map_natCast]
  simp only [Pi.mul_apply, Nat.cast_pow]
  rfl

/-- BFV ciphertext decryption phase `b - s * a` over a commutative ring `R`. -/
def bfvPhase {R : Type*} [CommRing R] (s : R) (ct : R × R) : R :=
  ct.2 - s * ct.1

/-- Constructor equation for `bfvPhase` on a pair `(a, b)`. -/
@[simp] theorem bfvPhase_mk {R : Type*} [CommRing R] (s a b : R) :
    bfvPhase s (a, b) = b - s * a := by
  rfl

/-- `bfvPhase` is linear over finite sums of right-multiplied ciphertexts. -/
theorem bfvPhase_sum_mul_right {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι)
    (s : R) (c : ι → R × R) (w : ι → R) :
    bfvPhase s (∑ k ∈ S, (c k).1 * w k, ∑ k ∈ S, (c k).2 * w k) =
      ∑ k ∈ S, bfvPhase s (c k) * w k := by
  simp only [bfvPhase_mk, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show bfvPhase s (c k) = (c k).2 - s * (c k).1 by rfl]
  ring

/-- Gadget multiply-and-accumulate (`main.tex:358-360`): forms the linear combination
`∑ d : Fin ℓ, (dcp_d * g_d.1, dcp_d * g_d.2)` between `ℓ` decomposed polynomials and `ℓ` gadget
ciphertexts (`evk` or `rgsw`). -/
def gadgetMAC {R : Type*} [CommRing R] {ℓ : ℕ}
    (digits : Fin ℓ → R) (gadget : Fin ℓ → R × R) : R × R :=
  (∑ d : Fin ℓ, digits d * (gadget d).1, ∑ d : Fin ℓ, digits d * (gadget d).2)

/-- **Gadget MAC / External Product Phase Correctness (`main.tex:358-360`)**: if each gadget
entry `gadget d` has BFV phase `(z ^ d : ZMod Q) • m + err d`, then `gadgetMAC` with
`polyDcp Q z ℓ N a` produces a ciphertext whose BFV phase equals
`a * m + ∑ d, (polyDcp_d mod Q) * err d`. -/
theorem gadgetMAC_phase {Q z ℓ N : ℕ} (hℓ : 1 ≤ ℓ)
    (s m a : Cslib.Negacyclic (ZMod Q) N)
    (gadget : Fin ℓ → Cslib.Negacyclic (ZMod Q) N × Cslib.Negacyclic (ZMod Q) N)
    (err : Fin ℓ → Cslib.Negacyclic (ZMod Q) N)
    (hg : ∀ d : Fin ℓ, bfvPhase s (gadget d) = ((z : ZMod Q) ^ (d : ℕ)) • m + err d) :
    bfvPhase s (gadgetMAC
      (fun d ↦ negacyclicMap (Int.castRingHom (ZMod Q)) (polyDcp Q z ℓ N a d)) gadget) =
    a * m + ∑ d : Fin ℓ,
      negacyclicMap (Int.castRingHom (ZMod Q)) (polyDcp Q z ℓ N a d) * err d := by
  let digits : Fin ℓ → Cslib.Negacyclic (ZMod Q) N :=
    fun d ↦ negacyclicMap (Int.castRingHom (ZMod Q)) (polyDcp Q z ℓ N a d)
  have hphase : bfvPhase s (gadgetMAC digits gadget) =
      ∑ d : Fin ℓ, digits d * bfvPhase s (gadget d) := by
    simp only [bfvPhase, gadgetMAC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hphase]
  simp_rw [hg, mul_add, Finset.sum_add_distrib]
  congr 1
  have hsmul : ∑ d : Fin ℓ, digits d * (((z : ZMod Q) ^ (d : ℕ)) • m) =
      (∑ d : Fin ℓ, ((z : ZMod Q) ^ (d : ℕ)) • digits d) * m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
  rw [hsmul, polyDcp_reconstruct Q z hℓ N a]

/-- **Gadget MAC Noise Bound (`main.tex:348,358-360`)**: using `Cslib.abs_negacyclicMul_le`,
if each integer gadget noise vector `e d : Fin N → ℤ` has entries bounded by `B_e` and
`0 < Q ≤ z ^ ℓ`, then every coefficient of the accumulated noise
`∑ d : Fin ℓ, negacyclicMul (polyDcp Q z ℓ N a d).coeffs (e d)` is bounded by
`ℓ * N * ⌊z / 2⌋ * B_e`. -/
theorem gadgetMAC_noise_bound {Q z ℓ N B_e : ℕ}
    (hQ : 0 < Q) (hz : 2 ≤ z) (hℓ : 1 ≤ ℓ) (hQz : Q ≤ z ^ ℓ)
    (a : Cslib.Negacyclic (ZMod Q) N)
    (e : Fin ℓ → Fin N → ℤ) (he : ∀ d j, |e d j| ≤ B_e) (i : Fin N) :
    |∑ d : Fin ℓ, Cslib.negacyclicMul (polyDcp Q z ℓ N a d).coeffs (e d) i| ≤
      ((ℓ * N * (z / 2) * B_e : ℕ) : ℤ) := by
  have hterm : ∀ d : Fin ℓ,
      |Cslib.negacyclicMul (polyDcp Q z ℓ N a d).coeffs (e d) i| ≤
        ((N * (z / 2) * B_e : ℕ) : ℤ) := fun d ↦ by
    have h := Cslib.abs_negacyclicMul_le
      (ha := fun j ↦ abs_polyDcp_coeffs_le hQ hz hℓ hQz N a d j)
      (hb := he d) i
    simpa only [Nat.cast_mul] using h
  calc
    |∑ d : Fin ℓ, Cslib.negacyclicMul (polyDcp Q z ℓ N a d).coeffs (e d) i|
      ≤ ∑ d : Fin ℓ, |Cslib.negacyclicMul (polyDcp Q z ℓ N a d).coeffs (e d) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Fin ℓ, ((N * (z / 2) * B_e : ℕ) : ℤ) :=
        Finset.sum_le_sum fun d _ ↦ hterm d
    _ = ((ℓ * N * (z / 2) * B_e : ℕ) : ℤ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Unfused operation-level pipeline for a single NTT-domain substitution/external-product step
(`main.tex:496-500,506-510`): runs `rnsNTTDcp` (INTT, RNS+Dcp, forward NTT) and then
point-wise gadget MAC in the NTT domain. -/
noncomputable def opLevelSubsPipeline {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (z ℓ : ℕ)
    (v : ∀ r : ι, Fin N → ZMod (q r))
    (evk : Fin ℓ → (∀ r : ι, Fin N → ZMod (q r)) × (∀ r : ι, Fin N → ZMod (q r))) :
    (∀ r : ι, Fin N → ZMod (q r)) × (∀ r : ι, Fin N → ZMod (q r)) :=
  let digits := rnsNTTDcp q hcop ψ invN hψ hpr hinvN z ℓ v
  gadgetMAC digits evk

/-- Fused stage-level kernel (`main.tex:506-510`): performs INTT, RNS reconstruction, digit
decomposition, forward NTT, and gadget accumulation on-chip per ciphertext in a single fused
map, returning the exact NTT-domain output pair without materializing intermediate DRAM arrays
across kernel boundaries. -/
noncomputable def stageLevelSubsKernel {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (z ℓ : ℕ)
    (v : ∀ r : ι, Fin N → ZMod (q r))
    (evk : Fin ℓ → (∀ r : ι, Fin N → ZMod (q r)) × (∀ r : ι, Fin N → ZMod (q r))) :
    (∀ r : ι, Fin N → ZMod (q r)) × (∀ r : ι, Fin N → ZMod (q r)) :=
  (fun r j ↦ ∑ d : Fin ℓ,
      rnsNTTDcp q hcop ψ invN hψ hpr hinvN z ℓ v d r j * (evk d).1 r j,
   fun r j ↦ ∑ d : Fin ℓ,
      rnsNTTDcp q hcop ψ invN hψ hpr hinvN z ℓ v d r j * (evk d).2 r j)

/-- **Kernel Fusion Semantic Equivalence (`main.tex:506-510`)**: fusing INTT, RNS+Dcp, forward
NTT, and gadget MAC into a single stage-level kernel computes the exact same NTT-domain
ciphertext pair as executing the unfused operation-level kernel pipeline. -/
theorem stageLevelSubsKernel_eq_opLevel {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (z ℓ : ℕ)
    (v : ∀ r : ι, Fin N → ZMod (q r))
    (evk : Fin ℓ → (∀ r : ι, Fin N → ZMod (q r)) × (∀ r : ι, Fin N → ZMod (q r))) :
    stageLevelSubsKernel q hcop ψ invN hψ hpr hinvN z ℓ v evk =
      opLevelSubsPipeline q hcop ψ invN hψ hpr hinvN z ℓ v evk := by
  apply Prod.ext <;> funext r j <;>
    simp only [stageLevelSubsKernel, opLevelSubsPipeline, gadgetMAC, Finset.sum_apply,
      Pi.mul_apply]

/-- Concrete OnionPIRv2 digit-decomposition parameter check (`main.tex:348`): for `z = 2²²`
and `ℓ = 5`, `z ^ ℓ = 2¹¹⁰ > 2¹⁰⁸` (`Q ≃ 2¹⁰⁸`), and each balanced digit has magnitude at
most `2²¹`. -/
theorem onionPIRv2_dcp_params :
    (2 ^ 108 : ℕ) < (2 ^ 22) ^ 5 ∧ (2 ^ 22 : ℕ) / 2 = 2 ^ 21 := by
  norm_num

end PolyAndRnsNTTDcp

end Papers.arxiv_2604_04696
