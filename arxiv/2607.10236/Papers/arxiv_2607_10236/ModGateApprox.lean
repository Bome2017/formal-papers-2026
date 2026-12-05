module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Jayalal Sarma, "On $CC^0$
   Lower Bounds for AND via Torus Polynomials", arXiv:2607.10236,
   https://arxiv.org/abs/2607.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10236.ModulusAmplifier
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-`p` Shift-and-Scale Lifting and Modular Gate Polynomials

This module formalizes the Appendix A shift-and-scale base-`p` lifting operator `baseLiftPoly` and
the single prime-power `MOD_q` gate integer polynomial encodings from Sections 3.2 and 4 of Krishan
and Sarma (`arXiv:2607.10236`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_10236.baseLiftScale`, `Papers.arxiv_2607_10236.baseLiftNormBound`,
  `Papers.arxiv_2607_10236.baseLiftPoly`: master Appendix A shift-and-scale base-`p` lifting
  operator (`main.tex:699-722`).
* `Papers.arxiv_2607_10236.modGateBaseScale`, `Papers.arxiv_2607_10236.modGateBaseIntPoly`:
  canonical symmetric base-`p` integer polynomial for a prime-power `MOD_q` gate.

## Main results

* `Papers.arxiv_2607_10236.eval_baseLiftPoly_spec`: Appendix A base-`p` lifting congruence and
  non-negative error bound.
* `Papers.arxiv_2607_10236.mod_primePow_exists_base_int_poly`: Lemma 4.1.
* `Papers.arxiv_2607_10236.mod_primePow_exists_int_poly_two`: Lemma 3.5.

## References

* Vaibhav Krishan and Jayalal Sarma, *On $CC^0$ Lower Bounds for AND via Torus Polynomials*,
  `arXiv:2607.10236` (2026).
* Abhishek Bhrushundi, Kaave Hosseini, Shachar Lovett, and Sankeerth Rao, *Torus polynomials: an
  algebraic approach to ACC lower bounds*, ITCS 2019.
-/

public section

namespace Papers.arxiv_2607_10236

open Finset
open scoped BigOperators

/-! ### 4. Master shift-and-scale base-`p` lifting operator (`Appendix A`, `main.tex:699-722`) -/

/-- Uniform base-`p` lifting exponent `ℓ = 2 * e + 4 + ⌊log₂(2 * (B₀ + 1) * R_mod + 1)⌋`. -/
@[expose] def baseLiftScale (e B₀ R_mod : ℕ) : ℕ :=
  2 * e + 4 + Nat.log 2 (2 * (B₀ + 1) * R_mod + 1)

/-- `baseLiftScale e B₀ R_mod` is always at least `e`. -/
theorem le_baseLiftScale (e B₀ R_mod : ℕ) : e ≤ baseLiftScale e B₀ R_mod := by
  unfold baseLiftScale
  omega

/-- Upper bound on `baseLiftScale e B₀ R_mod` from a power-of-`2` bound on
`2 * (B₀ + 1) * R_mod + 1`. -/
theorem baseLiftScale_le_of_pow_bound {e B₀ R_mod K : ℕ}
    (h : 2 * (B₀ + 1) * R_mod + 1 ≤ 2 ^ K) :
    baseLiftScale e B₀ R_mod ≤ 2 * e + 4 + K := by
  unfold baseLiftScale
  have hlog : Nat.log 2 (2 * (B₀ + 1) * R_mod + 1) ≤ K :=
    (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) K)
  omega

/-- Upper bound on `polyNorm1 (baseLiftPoly p R_mod e B₀ T₀)` when `polyNorm1 T₀ ≤ B₀`. -/
@[expose] def baseLiftNormBound (p R_mod e B₀ : ℕ) : ℕ :=
  let ℓ := baseLiftScale e B₀ R_mod
  (p ^ e * (p ^ ℓ / R_mod + 1) + p ^ ℓ) * (B₀ + (B₀ + 1) * R_mod)

/-- Power-of-`2` upper bound on `baseLiftNormBound 2 R_mod e B₀ + 1` given `B₀ ≤ 2 ^ K₁` and
`R_mod ≤ 2 ^ K₂`. -/
theorem baseLiftNormBound_two_add_one_le {R_mod e B₀ K₁ K₂ : ℕ}
    (hB₀ : B₀ ≤ 2 ^ K₁) (hR : R_mod ≤ 2 ^ K₂) :
    baseLiftNormBound 2 R_mod e B₀ + 1 ≤
      2 ^ (e + 5 + baseLiftScale e B₀ R_mod + K₁ + K₂) := by
  unfold baseLiftNormBound
  set ℓ := baseLiftScale e B₀ R_mod
  have hf1 : 2 ^ e * (2 ^ ℓ / R_mod + 1) + 2 ^ ℓ ≤ 2 ^ (e + 2 + ℓ) := by
    have hdiv : 2 ^ ℓ / R_mod ≤ 2 ^ ℓ := Nat.div_le_self _ _
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
    have hp : 2 ^ (e + 2 + ℓ) = 4 * 2 ^ e * 2 ^ ℓ := by
      rw [show e + 2 + ℓ = 2 + e + ℓ by omega, pow_add, pow_add]; rfl
    rw [hp]; nlinarith
  have hf2 : B₀ + (B₀ + 1) * R_mod ≤ 2 ^ (2 + K₁ + K₂) := by
    have h1 : 1 ≤ 2 ^ K₁ := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ K₂ := Nat.one_le_pow _ _ (by decide)
    have hm := Nat.mul_le_mul (Nat.add_le_add_right hB₀ 1) hR
    have hp : 2 ^ (2 + K₁ + K₂) = 4 * 2 ^ K₁ * 2 ^ K₂ := by rw [pow_add, pow_add]; rfl
    rw [hp]; nlinarith
  calc (2 ^ e * (2 ^ ℓ / R_mod + 1) + 2 ^ ℓ) * (B₀ + (B₀ + 1) * R_mod) + 1
      ≤ 2 ^ (e + 2 + ℓ) * 2 ^ (2 + K₁ + K₂) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul hf1 hf2) 1
    _ = 2 ^ (e + 4 + ℓ + K₁ + K₂) + 1 := by
        rw [← pow_add]; congr 2; omega
    _ ≤ 2 * 2 ^ (e + 4 + ℓ + K₁ + K₂) := by
        have : 1 ≤ 2 ^ (e + 4 + ℓ + K₁ + K₂) := Nat.one_le_pow _ _ (by decide)
        omega
    _ = 2 ^ (e + 5 + ℓ + K₁ + K₂) := by
        rw [← pow_succ']; congr 1; omega

/-- Master shift-and-scale polynomial `(w * ⌈p ^ ℓ / R_mod⌉ + p ^ ℓ) * (T₀ + (B₀ + 1) * R_mod)`
lifting a `mod R_mod` polynomial `T₀` (`‖T₀‖₁ ≤ B₀`) into `IsIntBaseApprox p ℓ e`
(`main.tex:699-722`). -/
@[expose] noncomputable def baseLiftPoly {σ : Type*} (p R_mod e B₀ : ℕ) (T₀ : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  let ℓ := baseLiftScale e B₀ R_mod
  let C₀ := p ^ ℓ / R_mod + 1
  let w := (-(R_mod : ℤ) % ((p : ℤ) ^ e)).toNat
  MvPolynomial.C ((w * C₀ + p ^ ℓ : ℕ) : ℤ) *
    (T₀ + MvPolynomial.C (((B₀ + 1) * R_mod : ℕ) : ℤ))

open scoped Pointwise in
/-- Any monomial `d` containing at least one variable (`u ∈ d.support`) in the support of
`baseLiftPoly p R_mod e B₀ T₀` already lies in `T₀.support`. -/
theorem mem_support_of_mem_support_baseLiftPoly {σ : Type*} {p R_mod e B₀ : ℕ}
    {T₀ : MvPolynomial σ ℤ} {d : σ →₀ ℕ}
    (hd : d ∈ (baseLiftPoly p R_mod e B₀ T₀).support) {u : σ} (hu : u ∈ d.support) :
    d ∈ T₀.support := by
  classical
  unfold baseLiftPoly at hd
  dsimp only at hd
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_add.1 (MvPolynomial.support_mul _ _ hd)
  have hd₁0 : d₁ = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd₁
    split_ifs at hd₁ with h0
    · exact h0.symm
    · exact absurd rfl hd₁
  subst hd₁0
  rw [zero_add] at hu ⊢
  rcases mem_union.1 (MvPolynomial.support_add hd₂) with hT | hC
  · exact hT
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hC
    split_ifs at hC with h0
    · simp [← h0] at hu
    · exact absurd rfl hC

theorem totalDegree_baseLiftPoly_le {σ : Type*} (p R_mod e B₀ : ℕ) (T₀ : MvPolynomial σ ℤ) :
    (baseLiftPoly p R_mod e B₀ T₀).totalDegree ≤ T₀.totalDegree := by
  unfold baseLiftPoly
  dsimp only
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le le_rfl (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))

theorem rename_baseLiftPoly {σ τ : Type*} (ev : σ ≃ τ) (p R_mod e B₀ : ℕ)
    (T₀ : MvPolynomial σ ℤ) :
    MvPolynomial.rename ev (baseLiftPoly p R_mod e B₀ T₀) =
      baseLiftPoly p R_mod e B₀ (MvPolynomial.rename ev T₀) := by
  unfold baseLiftPoly
  dsimp only
  rw [map_mul, MvPolynomial.rename_C, map_add, MvPolynomial.rename_C]

theorem polyNorm1_baseLiftPoly_le {σ : Type*} (p R_mod e B₀ : ℕ) (hp : 1 ≤ p)
    {T₀ : MvPolynomial σ ℤ} (hT₀ : polyNorm1 T₀ ≤ B₀) :
    polyNorm1 (baseLiftPoly p R_mod e B₀ T₀) ≤ baseLiftNormBound p R_mod e B₀ := by
  unfold baseLiftPoly baseLiftNormBound
  dsimp only
  set ℓ := baseLiftScale e B₀ R_mod
  set C₀ := p ^ ℓ / R_mod + 1
  set w := (-(R_mod : ℤ) % ((p : ℤ) ^ e)).toNat
  have hw_le : w ≤ p ^ e := by
    have hpos : (0 : ℤ) < (p : ℤ) ^ e := by positivity
    exact Int.toNat_le.2 (Int.emod_lt_of_pos _ hpos).le
  refine (polyNorm1_mul_le _ _).trans ?_
  rw [polyNorm1_C, Int.natAbs_natCast]
  refine Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right C₀ hw_le) _) ?_
  exact (polyNorm1_add_le _ _).trans
    (by rw [polyNorm1_C, Int.natAbs_natCast]; exact Nat.add_le_add_right hT₀ _)

theorem eval_baseLiftPoly_spec {σ : Type*} {p R_mod e B₀ : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    (hR : 4 * p ^ (2 * e) ≤ R_mod) {T₀ : MvPolynomial σ ℤ} (hT₀ : polyNorm1 T₀ ≤ B₀)
    (v : σ → Bool) (b : Bool)
    (hmod : MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (v i)) T₀ ≡
      Cslib.BitString.bitVal ℤ b [ZMOD (R_mod : ℤ)]) :
    let ℓ := baseLiftScale e B₀ R_mod
    e ≤ ℓ ∧ ∃ E : ℤ, 0 ≤ E ∧ E ≤ (p : ℤ) ^ (ℓ - e) ∧
      MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (v i))
        (baseLiftPoly p R_mod e B₀ T₀) ≡
        Cslib.BitString.bitVal ℤ b * (p : ℤ) ^ ℓ + E [ZMOD (p : ℤ) ^ (ℓ + e)] := by
  set ℓ := baseLiftScale e B₀ R_mod
  have heℓ : e ≤ ℓ := by unfold ℓ baseLiftScale; omega
  refine ⟨heℓ, ?_⟩
  have hR_pos : 1 ≤ R_mod := by
    have : 1 ≤ p ^ (2 * e) := Nat.one_le_pow _ _ (by omega)
    omega
  set B := B₀ + 1
  set C₀ := p ^ ℓ / R_mod + 1
  have hC₀_mul : p ^ ℓ < C₀ * R_mod := by
    have := Nat.lt_mul_div_succ (p ^ ℓ) hR_pos
    simpa [C₀, mul_comm] using this
  set D₀ := C₀ * R_mod - p ^ ℓ
  have hD₀_le : D₀ ≤ R_mod := by
    have hdiv : (p ^ ℓ / R_mod) * R_mod ≤ p ^ ℓ := Nat.div_mul_le_self (p ^ ℓ) R_mod
    have hexp : C₀ * R_mod = (p ^ ℓ / R_mod) * R_mod + R_mod := by simp [C₀, add_mul]
    omega
  have hCDZ : (C₀ : ℤ) * (R_mod : ℤ) = (p : ℤ) ^ ℓ + (D₀ : ℤ) := by
    have hnat : C₀ * R_mod = p ^ ℓ + D₀ := by omega
    exact_mod_cast hnat
  set w := (-(R_mod : ℤ) % ((p : ℤ) ^ e)).toNat
  have hpe_pos : (0 : ℤ) < (p : ℤ) ^ e := by positivity
  have hw_lt : (w : ℤ) < (p : ℤ) ^ e := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpe_pos.ne')]
    exact Int.emod_lt_of_pos _ hpe_pos
  have hw_dvd : ((p : ℤ) ^ e) ∣ ((w : ℤ) + (R_mod : ℤ)) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpe_pos.ne'), Int.emod_def]
    refine ⟨-(-(R_mod : ℤ) / (p : ℤ) ^ e), ?_⟩
    ring
  set valT₀ := MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (v i)) T₀
  have hval_abs : valT₀.natAbs ≤ B₀ :=
    (natAbs_eval_le_polyNorm1_of_boolVal T₀ fun i => by
      cases v i <;> simp [Cslib.BitString.bitVal]).trans hT₀
  have hval_bounds : -(B₀ : ℤ) ≤ valT₀ ∧ valT₀ ≤ (B₀ : ℤ) :=
    abs_le.1 (by rw [← Int.natCast_natAbs]; exact_mod_cast hval_abs)
  set valT := valT₀ + ((B * R_mod : ℕ) : ℤ)
  set bv : ℤ := Cslib.BitString.bitVal ℤ b
  have hbv_bounds : 0 ≤ bv ∧ bv ≤ 1 := by cases b <;> simp [bv]
  have hdvd_u : (R_mod : ℤ) ∣ (valT - bv) := by
    have h1 : (R_mod : ℤ) ∣ (valT₀ - bv) := by
      simpa only [neg_sub] using (Int.modEq_iff_dvd.1 hmod).neg_right
    have hsplit : valT - bv = (valT₀ - bv) + (B : ℤ) * (R_mod : ℤ) := by
      simp only [valT, Nat.cast_mul]; ring
    rw [hsplit]
    exact dvd_add h1 (dvd_mul_left _ _)
  obtain ⟨u, hu_eq⟩ := hdvd_u
  have hvalT_eq : valT = u * (R_mod : ℤ) + bv := by linarith
  have hu_nonneg : 0 ≤ u := by
    have hR_posZ : (1 : ℤ) ≤ (R_mod : ℤ) := by exact_mod_cast hR_pos
    have hpos_diff : 0 ≤ valT - bv := by
      have : (B₀ : ℤ) + 1 ≤ (B : ℤ) * (R_mod : ℤ) := by
        simp only [B, Nat.cast_add, Nat.cast_one]
        nlinarith
      simp only [valT, Nat.cast_mul]
      linarith [hval_bounds.1, hbv_bounds.2]
    rw [hu_eq] at hpos_diff
    nlinarith
  have huR_le : u * (R_mod : ℤ) ≤ (2 * B * R_mod : ℕ) := by
    have : valT ≤ (2 * B * R_mod : ℕ) := by
      simp only [valT, B, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have : (1 : ℤ) ≤ (R_mod : ℤ) := by exact_mod_cast hR_pos
      nlinarith [hval_bounds.2]
    linarith [hbv_bounds.1]
  set E : ℤ := (w : ℤ) * u * (D₀ : ℤ) + (w : ℤ) * (C₀ : ℤ) * bv
  have hE_nonneg : 0 ≤ E :=
    add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg w) hu_nonneg) (Nat.cast_nonneg D₀))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg w) (Nat.cast_nonneg C₀)) hbv_bounds.1)
  refine ⟨E, hE_nonneg, ?_, ?_⟩
  · -- Bound `E ≤ p ^ (ℓ - e)`
    have hlog_pow : 2 * B * R_mod + 1 < 2 ^ (ℓ - (2 * e + 3)) := by
      have hsub : ℓ - (2 * e + 3) = Nat.log 2 (2 * B * R_mod + 1) + 1 := by
        unfold ℓ baseLiftScale B; omega
      rw [hsub]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hp_tail : 2 * B * R_mod + 1 < p ^ (ℓ - (2 * e + 3)) :=
      hlog_pow.trans_le (Nat.pow_le_pow_left hp _)
    have hp_split : p ^ (ℓ - e) = p ^ e * p ^ 3 * p ^ (ℓ - (2 * e + 3)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      unfold ℓ baseLiftScale
      omega
    have hp3 : 8 ≤ p ^ 3 := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
    have hterm1 : (w : ℤ) * u * (D₀ : ℤ) ≤ (p : ℤ) ^ e * ((2 * B * R_mod : ℕ) : ℤ) := by
      have hd : (D₀ : ℤ) ≤ (R_mod : ℤ) := by exact_mod_cast hD₀_le
      have huD : u * (D₀ : ℤ) ≤ ((2 * B * R_mod : ℕ) : ℤ) :=
        (mul_le_mul_of_nonneg_left hd hu_nonneg).trans huR_le
      calc (w : ℤ) * u * (D₀ : ℤ) = (w : ℤ) * (u * (D₀ : ℤ)) := mul_assoc _ _ _
        _ ≤ (p : ℤ) ^ e * ((2 * B * R_mod : ℕ) : ℤ) :=
          mul_le_mul hw_lt.le huD (by positivity) (by positivity)
    have hdiv_bound : 4 * (p ^ e * (p ^ ℓ / R_mod)) ≤ p ^ (ℓ - e) := by
      have h1 : (4 * p ^ (2 * e)) * (p ^ ℓ / R_mod) ≤ R_mod * (p ^ ℓ / R_mod) :=
        Nat.mul_le_mul_right _ hR
      have h2 : R_mod * (p ^ ℓ / R_mod) ≤ p ^ ℓ := by
        rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have h3 : p ^ ℓ = p ^ e * p ^ (ℓ - e) := by
        rw [← pow_add, Nat.add_sub_of_le heℓ]
      have h4 : 4 * p ^ (2 * e) * (p ^ ℓ / R_mod) =
          p ^ e * (4 * (p ^ e * (p ^ ℓ / R_mod))) := by
        rw [show 2 * e = e + e by omega, pow_add]; ring
      have hle_mul : p ^ e * (4 * (p ^ e * (p ^ ℓ / R_mod))) ≤ p ^ e * p ^ (ℓ - e) := by
        linarith [h1, h2, h3, h4]
      exact Nat.le_of_mul_le_mul_left hle_mul (Nat.pow_pos (by omega))
    have hterm2 : 4 * ((w : ℤ) * (C₀ : ℤ) * bv) ≤ (p : ℤ) ^ (ℓ - e) + 4 * (p : ℤ) ^ e := by
      have hwC : (w : ℤ) * (C₀ : ℤ) * bv ≤ (p : ℤ) ^ e * (C₀ : ℤ) := by
        have h1 : (w : ℤ) * (C₀ : ℤ) * bv ≤ (w : ℤ) * (C₀ : ℤ) * 1 :=
          mul_le_mul_of_nonneg_left hbv_bounds.2 (by positivity)
        rw [mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hw_lt.le (by positivity))
      have hexp : (p : ℤ) ^ e * (C₀ : ℤ) =
          ((p ^ e * (p ^ ℓ / R_mod) : ℕ) : ℤ) + (p : ℤ) ^ e := by
        simp only [C₀, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]; ring
      have hdivZ : 4 * ((p ^ e * (p ^ ℓ / R_mod) : ℕ) : ℤ) ≤ (p : ℤ) ^ (ℓ - e) := by
        exact_mod_cast hdiv_bound
      linarith
    have hple_Z : ((p ^ e * 8 * (2 * B * R_mod + 1) : ℕ) : ℤ) ≤ (p : ℤ) ^ (ℓ - e) := by
      have hnat : p ^ e * 8 * (2 * B * R_mod + 1) ≤ p ^ (ℓ - e) := by
        rw [hp_split]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left (p ^ e) hp3) hp_tail.le
      exact_mod_cast hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      at hple_Z hterm1
    have hple_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ (ℓ - e) := by positivity
    dsimp only [E]
    linarith
  · -- Verify congruence modulo `p ^ (ℓ + e)`
    have heval : MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (v i))
        (baseLiftPoly p R_mod e B₀ T₀) =
        (((w : ℤ) + (R_mod : ℤ)) * u * (p : ℤ) ^ ℓ) +
          (bv * (p : ℤ) ^ ℓ + E) := by
      unfold baseLiftPoly
      dsimp only
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_add, MvPolynomial.eval_C]
      change (((w * C₀ + p ^ ℓ : ℕ) : ℤ) * valT) = _
      rw [hvalT_eq]
      simp only [E, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      linear_combination ((w : ℤ) * u) * hCDZ
    rw [heval, Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := hw_dvd
    refine ⟨-k * u, ?_⟩
    rw [pow_add, hk]
    ring

/-! ### 5. Single prime-power `MOD_q` gates: Lemma 4.1 & Lemma 3.5 -/

/-- Amplification exponent `M = (2 * e + 3) * (⌊log₂ p⌋ + 1)` for a base-`p` `MOD_q` gate. -/
@[expose] def modGateAmpExp (p e : ℕ) : ℕ :=
  (2 * e + 3) * (Nat.log 2 p + 1)

/-- For `2 ≤ e`, `modGateAmpExp p e ≤ 4 * e * (Nat.log 2 p + 1)`. -/
theorem modGateAmpExp_le_four_mul {p e : ℕ} (he : 2 ≤ e) :
    modGateAmpExp p e ≤ 4 * e * (Nat.log 2 p + 1) := by
  unfold modGateAmpExp
  exact Nat.mul_le_mul_right _ (by omega)

/-- Uniform `polyNorm1` bound `B₀` for the unlifted `MOD_q` polynomial on `≤ N` inputs. -/
def modGateNormBound (p q e N : ℕ) : ℕ :=
  let M := modGateAmpExp p e
  M * 2 ^ (1 + M) * (3 * (N + 2) ^ q) * (8 * ((N + 2) ^ q) ^ 2) ^ M

/-- Uniform scale exponent `ℓ = O_p(q * e * log(N + 2))` for `MOD_q` in Lemma 4.1 (`n ≤ N`). -/
def modGateBaseScale (p q e N : ℕ) : ℕ :=
  let M := modGateAmpExp p e
  baseLiftScale e (modGateNormBound p q e N) (q.minFac ^ M)

/-- Canonical symmetric base-`p` integer polynomial approximating `MOD_q` on `n ≤ N` variables at
scale `modGateBaseScale p q e N` and precision `e` (**Lemma 4.1**, `main.tex:528-532`). -/
noncomputable def modGateBaseIntPoly (p q e N n : ℕ) : MvPolynomial (Fin n) ℤ :=
  let M := modGateAmpExp p e
  let z : Unit → MvPolynomial (Fin n) ℤ :=
    fun _ => 1 - finsetPrimePowIndicator q (univ : Finset (Fin n))
  let T₀ := Polynomial.sumCoeffsBelow M (∏ i ∈ ({()} : Finset Unit), catalanFactor M (z i))
  baseLiftPoly p (q.minFac ^ M) e (modGateNormBound p q e N) T₀

theorem isSymmetric_modGateBaseIntPoly (p q e N n : ℕ) :
    (modGateBaseIntPoly p q e N n).IsSymmetric := by
  intro π
  unfold modGateBaseIntPoly
  dsimp only
  rw [rename_baseLiftPoly]
  congr 1
  have hz : ∀ i ∈ ({()} : Finset Unit),
      MvPolynomial.rename π (1 - finsetPrimePowIndicator q (univ : Finset (Fin n))) =
        1 - finsetPrimePowIndicator q (univ : Finset (Fin n)) := by
    intro _ _
    rw [map_sub, map_one, rename_finsetPrimePowIndicator]
    have huniv : (univ : Finset (Fin n)).map π.toEmbedding = univ := by
      ext j; simp
    rw [huniv]
  simpa using rename_sumCoeffsBelow_prod_catalanFactor π (Equiv.refl Unit) ({()} : Finset Unit)
    (modGateAmpExp p e)
    (fun _ => 1 - finsetPrimePowIndicator q (univ : Finset (Fin n)))
    (fun _ => 1 - finsetPrimePowIndicator q (univ : Finset (Fin n))) hz

theorem totalDegree_modGateBaseIntPoly_le {p q e N n : ℕ} (hq : IsPrimePow q) :
    (modGateBaseIntPoly p q e N n).totalDegree ≤ 2 * modGateAmpExp p e * q := by
  unfold modGateBaseIntPoly
  refine (totalDegree_baseLiftPoly_le _ _ _ _ _).trans ?_
  have hz : ∀ _i ∈ ({()} : Finset Unit),
      (1 - finsetPrimePowIndicator q (univ : Finset (Fin n))).totalDegree ≤ q - 1 := by
    intro _ _
    exact (totalDegree_sub_le _ _).trans
      (max_le (by simp) (totalDegree_finsetPrimePowIndicator_le hq _))
  refine (totalDegree_sumCoeffsBelow_prod_catalanFactor_le ({()} : Finset Unit)
    (modGateAmpExp p e) hz).trans ?_
  rw [card_singleton]
  have h1 : 1 + 2 * (modGateAmpExp p e - 1) ≤ 2 * modGateAmpExp p e := by
    have : 1 ≤ modGateAmpExp p e := by unfold modGateAmpExp; nlinarith
    omega
  calc (q - 1) * (1 + 2 * (modGateAmpExp p e - 1))
      ≤ q * (2 * modGateAmpExp p e) := Nat.mul_le_mul (Nat.sub_le q 1) h1
    _ = 2 * modGateAmpExp p e * q := by ring

private theorem log2_add_two_bound (N : ℕ) : N + 2 ≤ 2 ^ (Nat.log 2 (N + 4) + 1) :=
  (by omega : N + 2 < N + 4).le.trans (Nat.lt_pow_succ_log_self (by decide) (N + 4)).le

theorem modGateBaseScale_le {p q e N : ℕ} (hq : IsPrimePow q) (he : 1 ≤ e) :
    modGateBaseScale p q e N ≤
      16 * modGateAmpExp p e * q * (Nat.log 2 (N + 4) + 2) := by
  set M := modGateAmpExp p e
  have hM_pos : 1 ≤ M := by unfold M modGateAmpExp; nlinarith
  have hq_pos : 2 ≤ q := hq.one_lt
  set L := Nat.log 2 (N + 4) + 2
  have hL : 2 ≤ L := by unfold L; omega
  have hN2 : N + 2 ≤ 2 ^ (L - 1) := by
    simpa [L] using log2_add_two_bound N
  have hB : (N + 2) ^ q ≤ 2 ^ (q * (L - 1)) :=
    (Nat.pow_le_pow_left hN2 q).trans_eq (pow_mul 2 (L - 1) q |> fun h => by rw [← h, mul_comm])
  have hB0_le : modGateNormBound p q e N ≤ 2 ^ (6 * M * q * L) := by
    unfold modGateNormBound
    change M * 2 ^ (1 + M) * (3 * (N + 2) ^ q) * (8 * ((N + 2) ^ q) ^ 2) ^ M ≤ _
    have hM2 : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    have h3 : 3 * (N + 2) ^ q ≤ 2 ^ (2 + q * (L - 1)) := by
      calc 3 * (N + 2) ^ q ≤ 4 * 2 ^ (q * (L - 1)) := Nat.mul_le_mul (by decide) hB
        _ = 2 ^ (2 + q * (L - 1)) := by rw [pow_add]; rfl
    have h8 : (8 * ((N + 2) ^ q) ^ 2) ^ M ≤ 2 ^ (M * (3 + 2 * q * (L - 1))) := by
      have h8_in : 8 * ((N + 2) ^ q) ^ 2 ≤ 2 ^ (3 + 2 * q * (L - 1)) := by
        calc 8 * ((N + 2) ^ q) ^ 2 ≤ 8 * (2 ^ (q * (L - 1))) ^ 2 :=
              Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hB 2)
          _ = 2 ^ (3 + 2 * q * (L - 1)) := by
              rw [← pow_mul, show q * (L - 1) * 2 = 2 * q * (L - 1) by ring, pow_add]; rfl
      exact (Nat.pow_le_pow_left h8_in M).trans_eq
        (by rw [← pow_mul, mul_comm])
    calc M * 2 ^ (1 + M) * (3 * (N + 2) ^ q) * (8 * ((N + 2) ^ q) ^ 2) ^ M
        ≤ 2 ^ M * 2 ^ (1 + M) * 2 ^ (2 + q * (L - 1)) * 2 ^ (M * (3 + 2 * q * (L - 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM2 le_rfl) h3) h8
      _ = 2 ^ (M + (1 + M) + (2 + q * (L - 1)) + M * (3 + 2 * q * (L - 1))) := by
          simp only [← pow_add]
      _ ≤ 2 ^ (6 * M * q * L) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          have hqL : 4 ≤ q * L := Nat.mul_le_mul hq_pos hL
          have hsub1 : q * (L - 1) ≤ q * L := Nat.mul_le_mul_left q (Nat.sub_le L 1)
          have hsub2 : M * (3 + 2 * q * (L - 1)) ≤ 3 * M + 2 * M * (q * L) := by
            calc M * (3 + 2 * q * (L - 1)) = 3 * M + 2 * M * (q * (L - 1)) := by ring
              _ ≤ 3 * M + 2 * M * (q * L) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub1) _
          nlinarith
  have hqM : q.minFac ^ M ≤ 2 ^ (M * q) := by
    have h1 : q.minFac ≤ 2 ^ q :=
      (Nat.minFac_le hq.pos).trans Nat.lt_two_pow_self.le
    exact (Nat.pow_le_pow_left h1 M).trans_eq (by rw [← pow_mul, mul_comm])
  have harg : 2 * (modGateNormBound p q e N + 1) * q.minFac ^ M + 1 ≤
      2 ^ (9 * M * q * L) := by
    calc 2 * (modGateNormBound p q e N + 1) * q.minFac ^ M + 1
        ≤ 8 * 2 ^ (6 * M * q * L) * 2 ^ (M * q) := by
          have h1 : 1 ≤ 2 ^ (6 * M * q * L) := Nat.one_le_pow _ _ (by decide)
          have h2 : 1 ≤ 2 ^ (M * q) := Nat.one_le_pow _ _ (by decide)
          have hmul := Nat.mul_le_mul (Nat.add_le_add_right hB0_le 1) hqM
          nlinarith
      _ = 2 ^ (3 + 6 * M * q * L + M * q) := by rw [show 8 = 2 ^ 3 by decide, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (9 * M * q * L) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          have hMqL4 : 4 ≤ M * q * L :=
            calc 4 = 1 * 2 * 2 := by decide
              _ ≤ M * q * L := Nat.mul_le_mul (Nat.mul_le_mul hM_pos hq_pos) hL
          nlinarith
  unfold modGateBaseScale baseLiftScale
  have hlog : Nat.log 2 (2 * (modGateNormBound p q e N + 1) * q.minFac ^ M + 1) ≤
      9 * M * q * L := by
    calc _ ≤ Nat.log 2 (2 ^ (9 * M * q * L)) := Nat.log_mono_right harg
      _ = 9 * M * q * L := Nat.log_pow (by decide) _
  have heM : 2 * e + 4 ≤ 2 * M := by
    have : 2 * e + 3 ≤ M := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hMqL : 4 ≤ q * L := Nat.mul_le_mul hq_pos hL
  change 2 * e + 4 + Nat.log 2 _ ≤ 16 * M * q * L
  nlinarith

/-- **Lemma 4.1 (`\label{lem:alphatorus}`, `main.tex:528-532`)**: for any prime power `q`, base
`p ≥ 2`, precision `e ≥ 1`, and `n ≤ N`, `modGateBaseIntPoly p q e N n` is a symmetric integer
polynomial of degree `O_p(q * e)` encoding `MOD_q` in base `p` at uniform scale
`ℓ = modGateBaseScale p q e N = O_p(q * e * log(N + 4))`. -/
theorem modGateBaseIntPoly_isIntBaseApprox {p q e N n : ℕ} (hq : IsPrimePow q) (hp : 2 ≤ p)
    (he : 1 ≤ e) (hnN : n ≤ N) :
    IsIntBaseApprox p (modGateBaseScale p q e N) e (modGateBaseIntPoly p q e N n)
      (modZeroFun q n) := by
  obtain ⟨hr, _, _⟩ := primePow_minFac_pow hq
  set M := modGateAmpExp p e
  have hM_pos : 1 ≤ M := by unfold M modGateAmpExp; nlinarith
  have hR_bound : 4 * p ^ (2 * e) ≤ q.minFac ^ M := by
    have hp_lt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
    have hp_pow : p ^ (2 * e + 3) ≤ 2 ^ M := by
      have h1 : p ^ (2 * e + 3) ≤ (2 ^ (Nat.log 2 p + 1)) ^ (2 * e + 3) :=
        Nat.pow_le_pow_left hp_lt.le (2 * e + 3)
      exact h1.trans_eq (by rw [← pow_mul]; congr 1; unfold M modGateAmpExp; ring)
    have h4 : 4 * p ^ (2 * e) ≤ p ^ (2 * e + 3) := by
      have hp3 : 4 ≤ p ^ 3 := by
        calc 4 ≤ 2 ^ 3 := by decide
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
      calc 4 * p ^ (2 * e) ≤ p ^ 3 * p ^ (2 * e) := Nat.mul_le_mul_right _ hp3
        _ = p ^ (2 * e + 3) := by rw [← pow_add, add_comm]
    exact h4.trans (hp_pow.trans (Nat.pow_le_pow_left hr.two_le M))
  let z : Unit → MvPolynomial (Fin n) ℤ :=
    fun _ => 1 - finsetPrimePowIndicator q (univ : Finset (Fin n))
  let T₀ := Polynomial.sumCoeffsBelow M (∏ i ∈ ({()} : Finset Unit), catalanFactor M (z i))
  have hT₀_norm : polyNorm1 T₀ ≤ modGateNormBound p q e N := by
    have hcard : #(univ : Finset (Fin n)) ≤ N := by simpa using hnN
    have hz_norm : ∀ i ∈ ({()} : Finset Unit), polyNorm1 (z i) ≤ (N + 2) ^ q :=
      fun _ _ => polyNorm1_one_sub_finsetPrimePowIndicator_le hq hcard
    have hB_pos : 1 ≤ (N + 2) ^ q := Nat.one_le_pow _ _ (by omega)
    exact (polyNorm1_sumCoeffsBelow_prod_catalanFactor_le ({()} : Finset Unit) M 1 ((N + 2) ^ q)
      hB_pos (by simp) hz_norm).trans_eq (by dsimp only [modGateNormBound, M]; rw [pow_one])
  have hfirst := fun a : Cslib.BitString n =>
    eval_baseLiftPoly_spec hp he hR_bound hT₀_norm a (modZeroFun q n a) (by
      change MvPolynomial.eval (boolPoint ℤ a) T₀ ≡ _ [ZMOD _]
      have hcong : MvPolynomial.eval (boolPoint ℤ a)
          (finsetPrimePowIndicator q (univ : Finset (Fin n))) ≡
          Cslib.BitString.bitVal ℤ (modZeroFun q n a) [ZMOD (q.minFac : ℤ)] :=
        eval_finsetPrimePowIndicator_modEq hq (univ : Finset (Fin n)) a
      have hz_mod : ∀ _i ∈ ({()} : Finset Unit),
          MvPolynomial.eval (boolPoint ℤ a) (z ()) ≡
            (if modZeroFun q n a then 0 else 1) [ZMOD (q.minFac : ℤ)] := by
        intro _ _
        simp only [z, map_sub, map_one]
        have hsub := Int.ModEq.sub_left 1 hcong
        cases hmod_b : modZeroFun q n a
        · rw [hmod_b] at hsub
          simpa [Cslib.BitString.bitVal] using hsub
        · rw [hmod_b] at hsub
          simpa [Cslib.BitString.bitVal] using hsub
      let evA : MvPolynomial (Fin n) ℤ →+* ℤ := MvPolynomial.eval (boolPoint ℤ a)
      have hevalT₀ : evA T₀ =
          Polynomial.sumCoeffsBelow M
            (∏ _i ∈ ({()} : Finset Unit), catalanFactor M (evA (z ()))) := by
        simp only [T₀, Polynomial.sumCoeffsBelow, map_sum, prod_singleton,
          coeff_catalanFactor]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs
        · simp only [map_mul, map_pow, map_sub, Polynomial.evalInt]
          congr 1
          rw [Polynomial.hom_eval₂ (catalanDigit s) (Int.castRingHom _) evA (z ()),
            show evA.comp (Int.castRingHom _) = Int.castRingHom _ by ext m; simp]
        · simp
      change evA T₀ ≡ _ [ZMOD _]
      rw [hevalT₀]
      simpa using sumCoeffsBelow_prod_catalanFactor_modEq ({()} : Finset Unit) hM_pos
        (q.minFac : ℤ) (fun _ => evA (z ())) (fun _ => modZeroFun q n a) hz_mod)
  refine ⟨(hfirst fun _ => false).1, fun a => (hfirst a).2⟩

/-- **Lemma 4.1 (`\label{lem:alphatorus}`, `main.tex:528-532`)**: existential form matching the
paper statement for `MOD_q` in base `p ≥ 2`. -/
theorem mod_primePow_exists_base_int_poly {p q e n : ℕ} (hq : IsPrimePow q) (hp : 2 ≤ p)
    (he : 1 ≤ e) :
    ∃ (Q : MvPolynomial (Fin n) ℤ) (ℓ : ℕ),
      Q.IsSymmetric ∧
      Q.totalDegree ≤ 2 * (2 * e + 3) * (Nat.log 2 p + 1) * q ∧
      ℓ ≤ 16 * (2 * e + 3) * (Nat.log 2 p + 1) * q * (Nat.log 2 (n + 4) + 2) ∧
      IsIntBaseApprox p ℓ e Q (modZeroFun q n) :=
  ⟨modGateBaseIntPoly p q e n n, modGateBaseScale p q e n,
    isSymmetric_modGateBaseIntPoly p q e n n,
    (totalDegree_modGateBaseIntPoly_le hq).trans_eq (by dsimp only [modGateAmpExp]; ring),
    (modGateBaseScale_le hq he).trans_eq (by dsimp only [modGateAmpExp]; ring),
    modGateBaseIntPoly_isIntBaseApprox hq hp he le_rfl⟩

/-- **Lemma 3.5 (`\label{lem:modtorus}`, `main.tex:371-375`)**: base-`2` integer polynomial
approximation of a prime-power `MOD_q` gate. -/
theorem mod_primePow_exists_int_poly_two {q e n : ℕ} (hq : IsPrimePow q) (he : 1 ≤ e) :
    ∃ (Q : MvPolynomial (Fin n) ℤ) (ℓ : ℕ),
      Q.IsSymmetric ∧
      Q.totalDegree ≤ 4 * (2 * e + 3) * q ∧
      ℓ ≤ 32 * (2 * e + 3) * q * (Nat.log 2 (n + 4) + 2) ∧
      IsIntBaseApprox 2 ℓ e Q (modZeroFun q n) := by
  obtain ⟨Q, ℓ, hsym, hdeg, hℓ, happ⟩ := mod_primePow_exists_base_int_poly (n := n) hq le_rfl he
  have hlog2 : Nat.log 2 2 + 1 = 2 := by decide
  refine ⟨Q, ℓ, hsym, ?_, ?_, happ⟩
  · rw [hlog2] at hdeg; linarith
  · rw [hlog2] at hℓ; linarith

end Papers.arxiv_2607_10236
