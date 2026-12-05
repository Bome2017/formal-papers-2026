module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Multi-Input Ciphertext Multiplication for Homomorphic Encryption", arXiv:2601.15401,
   https://arxiv.org/abs/2601.15401, DOI: https://doi.org/10.1109/TCSI.2026.3674689. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15401.RnsNtt
public import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Input Ciphertext Multiplication, Extended Relinearization, and Section 4 Reformulation

This module formalizes Sections 2, 3, 4, and 5.1 of
*Multi-Input Ciphertext Multiplication for Homomorphic Encryption* (`arXiv:2601.15401`,
`main.tex:161-326, 486`):

* CKKS ciphertexts `Ciphertext R N`, public-key encryption and decryption cancellation, and
  explicit `ℓ_∞` noise bounds using `Cslib.abs_negacyclicMul_le_sum_abs_mul`.
* 2-input polynomial multiplication (`eq: 2-pm karatsuba`) with the Karatsuba reduction,
  3-input polynomial multiplication (`eq: 3-ct polynomials`), and the general `n`-input
  expansion `prod_decrypt_eq_sum_pmN` (`eq: d_u formula for n-ct mult`).
* Generalized evaluation keys `EvalKeyRns` (`eq: evks of ct mult for s^2`,
  `eq: evks of ct mult for s^3`, `eq: evks of ct mult for s^t`) and their CRT decryption
  equation over `Negacyclic (ZMod (P * Q)) N`.
* Both per-term (`eq: extended relin`) and combined (`eq: product3`) relinearization, with
  exact rational decryption identities and explicit `ℓ_∞` noise bounds showing that evaluation-key
  noises combine additively (`main.tex:486`) while combined relinearization reduces both
  ModDown count and rounding noise.
* Exact algebraic equivalence of the Section 4 improved 3-input relinearization
  (`eq: moddown improved 1`, `eq: moddown improved 2`, `eq: scBconv`) and `rs` + `RS*`
  rescaling pipeline (`main.tex:264-301`) with the prior Section 3 pipeline.

## Main definitions

* `Papers.arxiv_2601_15401.Ciphertext`, `Papers.arxiv_2601_15401.PublicKey`:
  CKKS ciphertext and public-key carriers over `Cslib.Negacyclic R N`.
* `Papers.arxiv_2601_15401.pm2`, `Papers.arxiv_2601_15401.pm3`,
  `Papers.arxiv_2601_15401.pmN`: 2-, 3-, and `n`-input ciphertext polynomial multiplication.
* `Papers.arxiv_2601_15401.EvalKeyRns`, `Papers.arxiv_2601_15401.relinExtended`,
  `Papers.arxiv_2601_15401.relinCombined`: RNS evaluation keys and extended/combined
  relinearization.
* `Papers.arxiv_2601_15401.priorRelinCoeff`, `Papers.arxiv_2601_15401.improvedRelinCoeff`:
  Section 3 vs. Section 4 RNS-NTT relinearization pipelines.

## Main results

* `Papers.arxiv_2601_15401.decrypt_encrypt`: exact CKKS encryption/decryption cancellation.
* `Papers.arxiv_2601_15401.pm2_karatsuba`, `Papers.arxiv_2601_15401.pm3_decrypt`,
  `Papers.arxiv_2601_15401.prod_decrypt_eq_sum_pmN`: polynomial product expansions.
* `Papers.arxiv_2601_15401.EvalKeyRns.crt_decrypt_ofSecret`: CRT decryption equation of `ek_t`.
* `Papers.arxiv_2601_15401.relinCombined_noise_bound`,
  `Papers.arxiv_2601_15401.relinExtended_noise_bound`: additive evaluation-key error bounds.
* `Papers.arxiv_2601_15401.improvedRelinCoeff_eq_priorRelinCoeff`,
  `Papers.arxiv_2601_15401.improvedThreeInput_eq_priorThreeInput`: Section 4 equivalence.
-/

public section

namespace Papers.arxiv_2601_15401

open Cslib Finset

/-! ### CKKS Ciphertexts, Encryption, and Decryption (Section 2) -/

/-- A CKKS ciphertext `(c₀, c₁) ∈ R[X]/(X^N + 1) × R[X]/(X^N + 1)` (`main.tex:144, 159`). -/
@[ext]
structure Ciphertext (R : Type*) (N : ℕ) where
  /-- Constant-term polynomial `c₀`. -/
  c0 : Negacyclic R N
  /-- Secret-key-multiplier polynomial `c₁`. -/
  c1 : Negacyclic R N

namespace Ciphertext

/-- Decrypt a ciphertext `(c₀, c₁)` under secret key `s`: `c₀ + c₁ * s` (`main.tex:173`). -/
def decrypt {R : Type*} [CommRing R] {N : ℕ} (s : Negacyclic R N) (ct : Ciphertext R N) :
    Negacyclic R N :=
  ct.c0 + ct.c1 * s

/-- Decryption of a constructed ciphertext `⟨c₀, c₁⟩` equals `c₀ + c₁ * s`. -/
theorem decrypt_mk {R : Type*} [CommRing R] {N : ℕ} (s c0 c1 : Negacyclic R N) :
    (Ciphertext.mk c0 c1).decrypt s = c0 + c1 * s := by
  rfl

/-- Componentwise sum of two ciphertexts. -/
def add {R : Type*} [Add R] {N : ℕ} (ct1 ct2 : Ciphertext R N) : Ciphertext R N :=
  ⟨ct1.c0 + ct2.c0, ct1.c1 + ct2.c1⟩

/-- Decryption is additive in the ciphertext. -/
theorem decrypt_add {R : Type*} [CommRing R] {N : ℕ} (s : Negacyclic R N)
    (ct1 ct2 : Ciphertext R N) :
    (ct1.add ct2).decrypt s = ct1.decrypt s + ct2.decrypt s := by
  simp only [decrypt, add]
  ring

/-- Map a ring homomorphism coefficientwise across both components of a ciphertext. -/
def map {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S) (ct : Ciphertext R N) :
    Ciphertext S N :=
  ⟨negacyclicMapHom f ct.c0, negacyclicMapHom f ct.c1⟩

/-- Decryption commutes with coefficient ring homomorphisms. -/
theorem decrypt_map {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S)
    (s : Negacyclic R N) (ct : Ciphertext R N) :
    (ct.map f).decrypt (negacyclicMapHom f s) = negacyclicMapHom f (ct.decrypt s) := by
  simp only [decrypt, map, map_add, map_mul]

end Ciphertext

/-- A CKKS public key `(b, a)` (`main.tex:162-165`). -/
@[ext]
structure PublicKey (R : Type*) (N : ℕ) where
  /-- First public-key component `b = -a * s + e`. -/
  b : Negacyclic R N
  /-- Uniformly sampled component `a`. -/
  a : Negacyclic R N

/-- Generate a public key `(b, a) = (-a * s + e, a)` from secret key `s`, mask `a`, and noise
`e` (`main.tex:165`). -/
def PublicKey.ofSecret {R : Type*} [CommRing R] {N : ℕ}
    (s a e : Negacyclic R N) : PublicKey R N :=
  ⟨-a * s + e, a⟩

/-- Encrypt a plaintext polynomial `m` scaled by `Δ` using public key `pk`, random ternary
mask `v`, and error polynomials `e₀, e₁` (`main.tex:171`). -/
def encrypt {R : Type*} [CommRing R] {N : ℕ} (pk : PublicKey R N) (Δ : R)
    (m v e0 e1 : Negacyclic R N) : Ciphertext R N :=
  ⟨Δ • m + v * pk.b + e0, v * pk.a + e1⟩

/-- **CKKS encryption/decryption identity** (`main.tex:165-173`):
`Decrypt(Encrypt(Δm)) = Δm + v * e + e₀ + e₁ * s`. -/
theorem decrypt_encrypt {R : Type*} [CommRing R] {N : ℕ}
    (s a e m v e0 e1 : Negacyclic R N) (Δ : R) :
    (encrypt (PublicKey.ofSecret s a e) Δ m v e0 e1).decrypt s =
      Δ • m + v * e + e0 + e1 * s := by
  simp only [Ciphertext.decrypt, encrypt, PublicKey.ofSecret]
  ring

/-- **CKKS encryption noise bound over `ℤ`** (`main.tex:161-173`):
If `‖v‖₁ ≤ wv`, `‖s‖₁ ≤ h`, and `‖e‖_∞, ‖e₀‖_∞, ‖e₁‖_∞ ≤ Be`, then every coefficient of
`Decrypt(Encrypt(Δm)) - Δm` has absolute value at most `(wv + 1 + h) * Be`. -/
theorem decrypt_encrypt_noise_bound {N wv h Be : ℕ}
    {s a e m v e0 e1 : Negacyclic ℤ N} (Δ : ℤ)
    (hv : ∑ j : Fin N, |v.coeffs j| ≤ wv)
    (hs : ∑ j : Fin N, |s.coeffs j| ≤ h)
    (he : ∀ j, |e.coeffs j| ≤ Be)
    (he0 : ∀ j, |e0.coeffs j| ≤ Be)
    (he1 : ∀ j, |e1.coeffs j| ≤ Be) (i : Fin N) :
    |((encrypt (PublicKey.ofSecret s a e) Δ m v e0 e1).decrypt s - Δ • m).coeffs i| ≤
      ((wv : ℤ) + 1 + h) * Be := by
  rw [decrypt_encrypt]
  have hsub : Δ • m + v * e + e0 + e1 * s - Δ • m = v * e + e0 + s * e1 := by ring
  rw [hsub]
  simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_mul]
  have h1 : |negacyclicMul v.coeffs e.coeffs i| ≤ (wv : ℤ) * Be := by
    calc |negacyclicMul v.coeffs e.coeffs i|
        ≤ (∑ j, |v.coeffs j|) * Be := Cslib.abs_negacyclicMul_le_sum_abs_mul he i
      _ ≤ (wv : ℤ) * Be := mul_le_mul_of_nonneg_right hv (by positivity)
  have h2 : |negacyclicMul s.coeffs e1.coeffs i| ≤ (h : ℤ) * Be := by
    calc |negacyclicMul s.coeffs e1.coeffs i|
        ≤ (∑ j, |s.coeffs j|) * Be := Cslib.abs_negacyclicMul_le_sum_abs_mul he1 i
      _ ≤ (h : ℤ) * Be := mul_le_mul_of_nonneg_right hs (by positivity)
  have htri1 := abs_add_le (negacyclicMul v.coeffs e.coeffs i + e0.coeffs i)
    (negacyclicMul s.coeffs e1.coeffs i)
  have htri2 := abs_add_le (negacyclicMul v.coeffs e.coeffs i) (e0.coeffs i)
  have h0 := he0 i
  linarith

/-! ### 2-Input, 3-Input, and General `n`-Input Polynomial Multiplication -/

/-- 2-input ciphertext polynomial multiplication `(d₀, d₁, d₂)` (`eq: 2-pm karatsuba`,
`main.tex:185-189`). -/
def pm2 {R : Type*} [CommRing R] {N : ℕ} (ct1 ct2 : Ciphertext R N) : Fin 3 → Negacyclic R N
  | 0 => ct1.c0 * ct2.c0
  | 1 => ct1.c0 * ct2.c1 + ct1.c1 * ct2.c0
  | 2 => ct1.c1 * ct2.c1

/-- Decryption expansion for 2-input polynomial multiplication (`eq: 2-pm karatsuba`). -/
theorem pm2_decrypt {R : Type*} [CommRing R] {N : ℕ} (s : Negacyclic R N)
    (ct1 ct2 : Ciphertext R N) :
    ct1.decrypt s * ct2.decrypt s =
      pm2 ct1 ct2 0 + pm2 ct1 ct2 1 * s + pm2 ct1 ct2 2 * s ^ 2 := by
  simp only [Ciphertext.decrypt, pm2]
  ring

/-- Karatsuba identity reducing the 4 polynomial multiplications in `pm2` to 3
(`main.tex:190`). -/
theorem pm2_karatsuba {R : Type*} [CommRing R] {N : ℕ} (ct1 ct2 : Ciphertext R N) :
    pm2 ct1 ct2 1 =
      (ct1.c0 + ct1.c1) * (ct2.c0 + ct2.c1) - pm2 ct1 ct2 0 - pm2 ct1 ct2 2 := by
  simp only [pm2]
  ring

/-- 3-input ciphertext polynomial multiplication `(d₀, d₁, d₂, d₃)` (`eq: 3-ct polynomials`,
`main.tex:239-244`). -/
def pm3 {R : Type*} [CommRing R] {N : ℕ} (ct1 ct2 ct3 : Ciphertext R N) : Fin 4 → Negacyclic R N
  | 0 => ct1.c0 * ct2.c0 * ct3.c0
  | 1 => ct1.c1 * ct2.c0 * ct3.c0 + ct1.c0 * ct2.c1 * ct3.c0 + ct1.c0 * ct2.c0 * ct3.c1
  | 2 => ct1.c1 * ct2.c1 * ct3.c0 + ct1.c1 * ct2.c0 * ct3.c1 + ct1.c0 * ct2.c1 * ct3.c1
  | 3 => ct1.c1 * ct2.c1 * ct3.c1

/-- Degree-2 component `d₂` of 3-input polynomial multiplication. -/
theorem pm3_two {R : Type*} [CommRing R] {N : ℕ} (ct1 ct2 ct3 : Ciphertext R N) :
    pm3 ct1 ct2 ct3 2 =
      ct1.c1 * ct2.c1 * ct3.c0 + ct1.c1 * ct2.c0 * ct3.c1 + ct1.c0 * ct2.c1 * ct3.c1 := by
  rfl

/-- Degree-3 component `d₃` of 3-input polynomial multiplication. -/
theorem pm3_three {R : Type*} [CommRing R] {N : ℕ} (ct1 ct2 ct3 : Ciphertext R N) :
    pm3 ct1 ct2 ct3 3 = ct1.c1 * ct2.c1 * ct3.c1 := by
  rfl

/-- Decryption expansion for 3-input polynomial multiplication (`eq: 3-ct polynomials`,
`main.tex:238-244`). -/
theorem pm3_decrypt {R : Type*} [CommRing R] {N : ℕ} (s : Negacyclic R N)
    (ct1 ct2 ct3 : Ciphertext R N) :
    ct1.decrypt s * ct2.decrypt s * ct3.decrypt s =
      pm3 ct1 ct2 ct3 0 + pm3 ct1 ct2 ct3 1 * s +
        pm3 ct1 ct2 ct3 2 * s ^ 2 + pm3 ct1 ct2 ct3 3 * s ^ 3 := by
  simp only [Ciphertext.decrypt, pm3]
  ring

/-- Karatsuba-based 3-input polynomial multiplication identities (`main.tex:260`):
building `pm3` from `pm2 ct1 ct2` and `ct3` reduces the second stage via Karatsuba. -/
theorem pm3_from_pm2_karatsuba {R : Type*} [CommRing R] {N : ℕ} (ct1 ct2 ct3 : Ciphertext R N) :
    let p := pm2 ct1 ct2
    pm3 ct1 ct2 ct3 0 = p 0 * ct3.c0 ∧
    pm3 ct1 ct2 ct3 1 = (p 0 + p 1) * (ct3.c0 + ct3.c1) - p 0 * ct3.c0 - p 1 * ct3.c1 ∧
    pm3 ct1 ct2 ct3 2 = p 1 * ct3.c1 + p 2 * ct3.c0 ∧
    pm3 ct1 ct2 ct3 3 = p 2 * ct3.c1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pm2, pm3] <;> ring

/-- Hamming weight `∑ u, (l u : ℕ)` of a binary index vector `l : Fin n → Fin 2`, bounded in
`Fin (n + 1)`. -/
private def bitWeight {n : ℕ} (l : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨∑ u : Fin n, (l u : ℕ), by
    have hle : ∑ u : Fin n, (l u : ℕ) ≤ ∑ _u : Fin n, 1 :=
      Finset.sum_le_sum fun u _ ↦ Nat.le_of_lt_succ (l u).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega⟩

/-- General `n`-input ciphertext polynomial multiplication coefficient `d_t`
(`eq: d_u formula for n-ct mult`, `main.tex:311-314`):
`d_t = ∑_{l₁, …, lₙ ∈ {0, 1}, l₁ + … + lₙ = t} ∏_{u=1}^n c_{l_u}^u`. -/
def pmN {R : Type*} [CommRing R] {N n : ℕ} (ct : Fin n → Ciphertext R N) (t : Fin (n + 1)) :
    Negacyclic R N :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin n → Fin 2 ↦ (∑ u : Fin n, (l u : ℕ)) = t.val),
    ∏ u : Fin n, if l u = 0 then (ct u).c0 else (ct u).c1

/-- **General `n`-input ciphertext product expansion** (`eq: d_u formula for n-ct mult`,
`main.tex:311-314`):
`∏_{u=1}^n (c₀^u + c₁^u s) = ∑_{t=0}^n d_t s^t`. -/
theorem prod_decrypt_eq_sum_pmN {R : Type*} [CommRing R] {N n : ℕ}
    (ct : Fin n → Ciphertext R N) (s : Negacyclic R N) :
    ∏ u : Fin n, (ct u).decrypt s = ∑ t : Fin (n + 1), pmN ct t * s ^ (t : ℕ) := by
  have hterm : ∀ u : Fin n, (ct u).decrypt s =
      ∑ b : Fin 2, (if b = 0 then (ct u).c0 else (ct u).c1) * s ^ (b : ℕ) := by
    intro u
    rw [Fin.sum_univ_two]
    simp [Ciphertext.decrypt]
  have hstep1 : ∏ u : Fin n, (ct u).decrypt s =
      ∑ l : Fin n → Fin 2,
        (∏ u : Fin n, if l u = 0 then (ct u).c0 else (ct u).c1) * s ^ (bitWeight l : ℕ) := by
    calc ∏ u : Fin n, (ct u).decrypt s
        = ∏ u : Fin n, ∑ b : Fin 2,
            (if b = 0 then (ct u).c0 else (ct u).c1) * s ^ (b : ℕ) :=
          Finset.prod_congr rfl fun u _ ↦ hterm u
      _ = ∑ l : Fin n → Fin 2,
            ∏ u : Fin n, (if l u = 0 then (ct u).c0 else (ct u).c1) * s ^ ((l u : ℕ)) :=
          Fintype.prod_sum _
      _ = ∑ l : Fin n → Fin 2,
            (∏ u : Fin n, if l u = 0 then (ct u).c0 else (ct u).c1) * s ^ (bitWeight l : ℕ) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          rfl
  rw [hstep1, ← Finset.sum_fiberwise_of_maps_to (g := bitWeight) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold pmN
  rw [Finset.sum_mul]
  refine Finset.sum_congr ?_ fun l hl ↦ ?_
  · ext l
    simp [bitWeight, Fin.ext_iff]
  · have hlt : (bitWeight l : ℕ) = t.val := (Finset.mem_filter.mp hl).2
    rw [hlt]

/-- Specialization of `pmN` at `n = 2` matches `pm2` (`eq: 2-pm karatsuba`). -/
theorem pmN_two_eq_pm2 {R : Type*} [CommRing R] {N : ℕ}
    (ct1 ct2 : Ciphertext R N) (t : Fin 3) :
    pmN ![ct1, ct2] t = pm2 ct1 ct2 t := by
  have hdec : ∀ l : Fin 2 → Fin 2,
      (∏ u : Fin 2, if l u = 0 then (![ct1, ct2] u).c0 else (![ct1, ct2] u).c1) =
        (if l 0 = 0 then ct1.c0 else ct1.c1) * (if l 1 = 0 then ct2.c0 else ct2.c1) := by
    intro l
    rw [Fin.prod_univ_two]
    rfl
  unfold pmN
  fin_cases t
  · have hfilt : (Finset.univ.filter fun l : Fin 2 → Fin 2 ↦ (∑ u : Fin 2, (l u : ℕ)) = 0) =
        {![0, 0]} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_two]
      constructor
      · intro h
        funext u
        fin_cases u <;> (have := (l 0).2; have := (l 1).2; ext; simp; omega)
      · rintro rfl; simp
    rw [hfilt, Finset.sum_singleton, hdec]
    simp [pm2]
  · have hfilt : (Finset.univ.filter fun l : Fin 2 → Fin 2 ↦ (∑ u : Fin 2, (l u : ℕ)) = 1) =
        {![0, 1], ![1, 0]} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.sum_univ_two]
      constructor
      · intro h
        have h0 := (l 0).2
        have h1 := (l 1).2
        by_cases hl0 : (l 0 : ℕ) = 0
        · left; funext u; fin_cases u <;> (ext; simp; omega)
        · right; funext u; fin_cases u <;> (ext; simp; omega)
      · rintro (rfl | rfl) <;> simp
    rw [hfilt, Finset.sum_pair (by decide), hdec, hdec]
    simp [pm2]
  · have hfilt : (Finset.univ.filter fun l : Fin 2 → Fin 2 ↦ (∑ u : Fin 2, (l u : ℕ)) = 2) =
        {![1, 1]} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_two]
      constructor
      · intro h
        have h0 := (l 0).2
        have h1 := (l 1).2
        funext u
        fin_cases u <;> (ext; simp; omega)
      · rintro rfl; simp
    rw [hfilt, Finset.sum_singleton, hdec]
    simp [pm2]

/-- Specialization of `pmN` at `n = 3` matches `pm3` (`eq: 3-ct polynomials`). -/
theorem pmN_three_eq_pm3 {R : Type*} [CommRing R] {N : ℕ}
    (ct1 ct2 ct3 : Ciphertext R N) (t : Fin 4) :
    pmN ![ct1, ct2, ct3] t = pm3 ct1 ct2 ct3 t := by
  have hdec : ∀ l : Fin 3 → Fin 2,
      (∏ u : Fin 3, if l u = 0 then (![ct1, ct2, ct3] u).c0 else (![ct1, ct2, ct3] u).c1) =
        (if l 0 = 0 then ct1.c0 else ct1.c1) * (if l 1 = 0 then ct2.c0 else ct2.c1) *
          (if l 2 = 0 then ct3.c0 else ct3.c1) := by
    intro l
    rw [Fin.prod_univ_three]
    rfl
  unfold pmN
  fin_cases t
  · have hfilt : (Finset.univ.filter fun l : Fin 3 → Fin 2 ↦ (∑ u : Fin 3, (l u : ℕ)) = 0) =
        {![0, 0, 0]} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_three]
      constructor
      · intro h
        have := (l 0).2; have := (l 1).2; have := (l 2).2
        funext u
        fin_cases u <;> (ext; simp; omega)
      · rintro rfl; simp
    rw [hfilt, Finset.sum_singleton, hdec]
    simp [pm3]
  · have hfilt : (Finset.univ.filter fun l : Fin 3 → Fin 2 ↦ (∑ u : Fin 3, (l u : ℕ)) = 1) =
        {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.sum_univ_three]
      constructor
      · intro h
        have h0 := (l 0).2; have h1 := (l 1).2; have h2 := (l 2).2
        by_cases hl0 : (l 0 : ℕ) = 1
        · left; funext u; fin_cases u <;> (ext; simp; omega)
        · by_cases hl1 : (l 1 : ℕ) = 1
          · right; left; funext u; fin_cases u <;> (ext; simp; omega)
          · right; right; funext u; fin_cases u <;> (ext; simp; omega)
      · rintro (rfl | rfl | rfl) <;> simp
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hdec, hdec, hdec]
    simp only [pm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, one_ne_zero, ↓reduceIte]
    ring
  · have hfilt : (Finset.univ.filter fun l : Fin 3 → Fin 2 ↦ (∑ u : Fin 3, (l u : ℕ)) = 2) =
        {![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.sum_univ_three]
      constructor
      · intro h
        have h0 := (l 0).2; have h1 := (l 1).2; have h2 := (l 2).2
        by_cases hl2 : (l 2 : ℕ) = 0
        · left; funext u; fin_cases u <;> (ext; simp; omega)
        · by_cases hl1 : (l 1 : ℕ) = 0
          · right; left; funext u; fin_cases u <;> (ext; simp; omega)
          · right; right; funext u; fin_cases u <;> (ext; simp; omega)
      · rintro (rfl | rfl | rfl) <;> simp
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hdec, hdec, hdec]
    simp only [pm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, one_ne_zero, ↓reduceIte]
    ring
  · have hfilt : (Finset.univ.filter fun l : Fin 3 → Fin 2 ↦ (∑ u : Fin 3, (l u : ℕ)) = 3) =
        {![1, 1, 1]} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_three]
      constructor
      · intro h
        have h0 := (l 0).2; have h1 := (l 1).2; have h2 := (l 2).2
        funext u; fin_cases u <;> (ext; simp; omega)
      · rintro rfl; simp
    rw [hfilt, Finset.sum_singleton, hdec]
    simp [pm3]

/-! ### Generalized RNS Evaluation Keys (`eq: evks of ct mult for s^t`) -/

/-- RNS representation of an evaluation key `ek_t` over modulus `P * Q` with `K + L` channels
(`eq: evks of ct mult for s^2`, `eq: evks of ct mult for s^3`, `eq: evks of ct mult for s^t`,
`main.tex:191-196, 246-251, 316-321`). -/
@[ext]
structure EvalKeyRns {K L : ℕ} (P : RnsModuli K) (Q : RnsModuli L) (N : ℕ) where
  /-- Key-switching channels `0 ≤ i < K` modulo `p_i`. -/
  ekP : ∀ i : Fin K, Ciphertext (ZMod (P.q i)) N
  /-- Ciphertext channels `K + j` (`0 ≤ j < L`) modulo `q_j`. -/
  ekQ : ∀ j : Fin L, Ciphertext (ZMod (Q.q j)) N

namespace EvalKeyRns

/-- Generate the degree-`t` evaluation key `ek_t` in RNS format (`eq: evks of ct mult for s^t`,
`main.tex:316-321`):
* modulo `p_i`: `(-a_i * s_i + e_i, a_i)`
* modulo `q_j`: `(P * s_j^t - a_j * s_j + e_j, a_j)`. -/
noncomputable def ofSecret {K L N : ℕ} (P : RnsModuli K) (Q : RnsModuli L)
    (hPQ : Nat.Coprime P.modulus Q.modulus) (t : ℕ)
    (s a e : Negacyclic (ZMod (P.modulus * Q.modulus)) N) : EvalKeyRns P Q N where
  ekP i :=
    let sI := (rnsPQEquiv P Q hPQ N s).1 i
    let aI := (rnsPQEquiv P Q hPQ N a).1 i
    let eI := (rnsPQEquiv P Q hPQ N e).1 i
    ⟨-aI * sI + eI, aI⟩
  ekQ j :=
    let sJ := (rnsPQEquiv P Q hPQ N s).2 j
    let aJ := (rnsPQEquiv P Q hPQ N a).2 j
    let eJ := (rnsPQEquiv P Q hPQ N e).2 j
    ⟨(P.modulus : ZMod (Q.q j)) • sJ ^ t - aJ * sJ + eJ, aJ⟩

/-- Reconstruct an `EvalKeyRns` into a single ciphertext over `ZMod (P * Q)` via CRT. -/
noncomputable def toCiphertext {K L N : ℕ} {P : RnsModuli K} {Q : RnsModuli L}
    (hPQ : Nat.Coprime P.modulus Q.modulus) (ek : EvalKeyRns P Q N) :
    Ciphertext (ZMod (P.modulus * Q.modulus)) N :=
  ⟨(rnsPQEquiv P Q hPQ N).symm (fun i ↦ (ek.ekP i).c0, fun j ↦ (ek.ekQ j).c0),
   (rnsPQEquiv P Q hPQ N).symm (fun i ↦ (ek.ekP i).c1, fun j ↦ (ek.ekQ j).c1)⟩

/-- **CRT decryption theorem for `ek_t`** (`eq: evks of ct mult for s^t`, `main.tex:316-321`):
The CRT reconstruction of `EvalKeyRns.ofSecret P Q hPQ t s a e` decrypts modulo `P * Q` to
`P • s ^ t + e` (specializing to `P • s ^ 2 + e` for `t = 2` and `P • s ^ 3 + e` for `t = 3`). -/
theorem crt_decrypt_ofSecret {K L N : ℕ} (P : RnsModuli K) (Q : RnsModuli L)
    (hPQ : Nat.Coprime P.modulus Q.modulus) (t : ℕ)
    (s a e : Negacyclic (ZMod (P.modulus * Q.modulus)) N) :
    ((ofSecret P Q hPQ t s a e).toCiphertext hPQ).decrypt s =
      (P.modulus : ZMod (P.modulus * Q.modulus)) • s ^ t + e := by
  apply (rnsPQEquiv P Q hPQ N).injective
  have hsmul1 : ∀ (c : ℕ) (x : Negacyclic (ZMod (P.modulus * Q.modulus)) N) (i : Fin K),
      (rnsPQEquiv P Q hPQ N ((c : ZMod (P.modulus * Q.modulus)) • x)).1 i =
        (c : ZMod (P.q i)) • (rnsPQEquiv P Q hPQ N x).1 i := by
    intro c x i
    ext k
    simp only [rnsPQEquiv_fst, coeffs_negacyclicMapHom, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, map_mul, map_natCast]
  have hsmul2 : ∀ (c : ℕ) (x : Negacyclic (ZMod (P.modulus * Q.modulus)) N) (j : Fin L),
      (rnsPQEquiv P Q hPQ N ((c : ZMod (P.modulus * Q.modulus)) • x)).2 j =
        (c : ZMod (Q.q j)) • (rnsPQEquiv P Q hPQ N x).2 j := by
    intro c x j
    ext k
    simp only [rnsPQEquiv_snd, coeffs_negacyclicMapHom, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, map_mul, map_natCast]
  have hpow1 : ∀ i : Fin K, (rnsPQEquiv P Q hPQ N (s ^ t)).1 i =
      ((rnsPQEquiv P Q hPQ N s).1 i) ^ t := by
    intro i
    rw [rnsPQEquiv_fst, map_pow, rnsPQEquiv_fst]
  have hpow2 : ∀ j : Fin L, (rnsPQEquiv P Q hPQ N (s ^ t)).2 j =
      ((rnsPQEquiv P Q hPQ N s).2 j) ^ t := by
    intro j
    rw [rnsPQEquiv_snd, map_pow, rnsPQEquiv_snd]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [Ciphertext.decrypt, toCiphertext, map_add, map_mul, Prod.fst_add, Prod.fst_mul,
      Pi.add_apply, Pi.mul_apply, RingEquiv.apply_symm_apply, hsmul1, hpow1, ofSecret]
    have hP0 : (P.modulus : ZMod (P.q i)) = 0 :=
      (ZMod.natCast_eq_zero_iff P.modulus (P.q i)).mpr (P.q_dvd_modulus i)
    rw [hP0, zero_smul, zero_add]
    ring
  · simp only [Ciphertext.decrypt, toCiphertext, map_add, map_mul, Prod.snd_add, Prod.snd_mul,
      Pi.add_apply, Pi.mul_apply, RingEquiv.apply_symm_apply, hsmul2, hpow2, ofSecret]
    ring

end EvalKeyRns

/-! ### Standard-Domain Relinearization & Additive Evaluation-Key Noise Bounds -/

/-- Nearest-integer division `⌊x / P⌉` on `ℤ` via `round ((x : ℚ) / P)`. -/
def roundDiv (P : ℕ) (x : ℤ) : ℤ :=
  round ((x : ℚ) / (P : ℚ))

/-- Coefficientwise nearest-integer division of an integer polynomial by `P`
(`eq: relin formula`, `eq: product3`, `eq: extended relin`). -/
def polyRoundDiv {N : ℕ} (P : ℕ) (a : Negacyclic ℤ N) : Negacyclic ℤ N :=
  Negacyclic.ofCoeffs fun k ↦ roundDiv P (a.coeffs k)

/-- Rounding residual `roundDiv P a - (1 / P) • a` in `Negacyclic ℚ N`. -/
def polyRoundResidual {N : ℕ} (P : ℕ) (a : Negacyclic ℤ N) : Negacyclic ℚ N :=
  negacyclicMapHom (Int.castRingHom ℚ) (polyRoundDiv P a) -
    ((P : ℚ)⁻¹ • negacyclicMapHom (Int.castRingHom ℚ) a)

/-- Every coefficient of the rounding residual `polyRoundResidual P a` is bounded by `1 / 2`. -/
theorem abs_polyRoundResidual_le {N : ℕ} (P : ℕ) (a : Negacyclic ℤ N) (i : Fin N) :
    |(polyRoundResidual P a).coeffs i| ≤ (1 : ℚ) / 2 := by
  simp only [polyRoundResidual, polyRoundDiv, roundDiv, Negacyclic.coeffs_sub,
    Negacyclic.coeffs_smul, coeffs_negacyclicMapHom, Int.coe_castRingHom, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [mul_comm, ← div_eq_mul_inv, abs_sub_comm]
  exact abs_sub_round ((a.coeffs i : ℚ) / (P : ℚ))

/-- Single-term relinearization `⌈P⁻¹ d * ek⌋` (`eq: relin formula`, `main.tex:199`). -/
def relinTerm {N : ℕ} (P : ℕ) (d : Negacyclic ℤ N) (ek : Ciphertext ℤ N) : Ciphertext ℤ N :=
  ⟨polyRoundDiv P (d * ek.c0), polyRoundDiv P (d * ek.c1)⟩

/-- Per-term extended `(n + 2)`-input relinearization (`eq: extended relin`, `main.tex:323-325`):
`(d₀, d₁) + ∑_{t=2}^{n+2} ⌈P⁻¹ d_t ek_t⌋`, using `n + 1` evaluation keys `ek_2, …, ek_{n+2}`. -/
def relinExtended {N n : ℕ} (P : ℕ) (ct : Fin (n + 2) → Ciphertext ℤ N)
    (ek : Fin (n + 1) → Ciphertext ℤ N) : Ciphertext ℤ N :=
  ⟨pmN ct ⟨0, by omega⟩ +
      ∑ t : Fin (n + 1), (relinTerm P (pmN ct ⟨t.val + 2, by omega⟩) (ek t)).c0,
   pmN ct ⟨1, by omega⟩ +
      ∑ t : Fin (n + 1), (relinTerm P (pmN ct ⟨t.val + 2, by omega⟩) (ek t)).c1⟩

/-- Combined `(n + 2)`-input relinearization (`eq: product3`, `main.tex:253-262`):
summing `∑_{t=2}^{n+2} d_t ek_t` prior to division by `P`, reducing ModDown/rounding operations
from `2(n + 1)` to `2` (`4` to `2` for 3-input multiplication `n = 1`). -/
def relinCombined {N n : ℕ} (P : ℕ) (ct : Fin (n + 2) → Ciphertext ℤ N)
    (ek : Fin (n + 1) → Ciphertext ℤ N) : Ciphertext ℤ N :=
  ⟨pmN ct ⟨0, by omega⟩ +
      polyRoundDiv P (∑ t : Fin (n + 1), pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0),
   pmN ct ⟨1, by omega⟩ +
      polyRoundDiv P (∑ t : Fin (n + 1), pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1)⟩

/-- Helper: splitting `∑_{t : Fin (n + 3)}` into `t = 0`, `t = 1`, and `t + 2`. -/
private theorem sum_fin_add_two {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 3) → M) :
    ∑ t : Fin (n + 3), f t =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ t : Fin (n + 1), f ⟨t.val + 2, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  congr 1

/-- Helper: `negacyclicMapHom (Int.castRingHom ℚ)` turns `ℤ`-scalar multiplication into
`ℚ`-scalar multiplication. -/
private theorem negacyclicMapHom_int_zsmul {N : ℕ} (c : ℤ) (a : Negacyclic ℤ N) :
    negacyclicMapHom (Int.castRingHom ℚ) (c • a) =
      (c : ℚ) • negacyclicMapHom (Int.castRingHom ℚ) a := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

/-- Helper: `ℓ_∞` bound on a negacyclic product of a `ℚ`-polynomial by an integer polynomial
whose `ℓ₁` norm is bounded by `h`. -/
private theorem abs_negacyclicMul_rat_int_le {N h : ℕ} {B : ℚ} (hB : 0 ≤ B)
    {a : Fin N → ℚ} {s : Fin N → ℤ}
    (ha : ∀ i, |a i| ≤ B) (hs : ∑ j : Fin N, |s j| ≤ h) (i : Fin N) :
    |negacyclicMul a (fun j ↦ (s j : ℚ)) i| ≤ B * (h : ℚ) := by
  rw [negacyclicMul_comm]
  calc |negacyclicMul (fun j ↦ (s j : ℚ)) a i|
      = |∑ j : Fin N, rotMatrix (fun j ↦ (s j : ℚ)) i j * a j| := rfl
    _ ≤ ∑ j : Fin N, |rotMatrix (fun j ↦ (s j : ℚ)) i j * a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, |rotMatrix (fun j ↦ (s j : ℚ)) i j| * B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _)
    _ = (∑ j : Fin N, |rotMatrix (fun j ↦ (s j : ℚ)) i j|) * B := (Finset.sum_mul ..).symm
    _ = (∑ j : Fin N, |(s j : ℚ)|) * B := by
        congr 1
        have hmap : rotMatrix (fun j ↦ (s j : ℚ)) = (rotMatrix s).map (Int.castRingHom ℚ) :=
          (map_rotMatrix (Int.castRingHom ℚ) s).symm
        rw [hmap]
        have hsum := congrArg (Int.cast (R := ℚ)) (Cslib.sum_abs_rotMatrix_apply s i)
        simpa only [Int.cast_sum, Int.cast_abs, Matrix.map_apply, Int.coe_castRingHom] using hsum
    _ ≤ (h : ℚ) * B := by
        have hsQ : ∑ j : Fin N, |(s j : ℚ)| ≤ (h : ℚ) := by
          have := (Int.cast_le (R := ℚ)).mpr hs
          simpa only [Int.cast_sum, Int.cast_abs, Int.cast_natCast] using this
        exact mul_le_mul_of_nonneg_right hsQ hB
    _ = B * (h : ℚ) := mul_comm _ _

/-- **Exact decryption identity for combined relinearization** (`eq: product3`, `main.tex:253-262`):
Over `Negacyclic ℚ N`, decrypting `relinCombined P ct ek` recovers the exact `(n + 2)`-input
product `∏ u, ct_u.decrypt s` plus a multiple of `Q`, plus the additive evaluation-key error
`P⁻¹ ∑ d_{t+2} e_t`, plus a single rounding residual `δ₀ + δ₁ * s`. -/
theorem relinCombined_decrypt_eq {N n P Q : ℕ} (hP : 0 < P)
    (ct : Fin (n + 2) → Ciphertext ℤ N) (ek : Fin (n + 1) → Ciphertext ℤ N)
    (s : Negacyclic ℤ N) (e k : Fin (n + 1) → Negacyclic ℤ N)
    (hek : ∀ t : Fin (n + 1),
      (ek t).decrypt s = (P : ℤ) • s ^ (t.val + 2) + e t + ((P * Q : ℕ) : ℤ) • k t) :
    let toQ := negacyclicMapHom (Int.castRingHom ℚ)
    let sum0 := ∑ t : Fin (n + 1), pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0
    let sum1 := ∑ t : Fin (n + 1), pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1
    toQ ((relinCombined P ct ek).decrypt s) =
      (∏ u : Fin (n + 2), toQ ((ct u).decrypt s)) +
      (Q : ℚ) • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (k t)) +
      (P : ℚ)⁻¹ • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (e t)) +
      (polyRoundResidual P sum0 + polyRoundResidual P sum1 * toQ s) := by
  intro toQ sum0 sum1
  have hP0 : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hres0 : toQ (polyRoundDiv P sum0) = (P : ℚ)⁻¹ • toQ sum0 + polyRoundResidual P sum0 := by
    simp only [polyRoundResidual, toQ]; abel
  have hres1 : toQ (polyRoundDiv P sum1) = (P : ℚ)⁻¹ • toQ sum1 + polyRoundResidual P sum1 := by
    simp only [polyRoundResidual, toQ]; abel
  have hsum : sum0 + sum1 * s =
      ∑ t : Fin (n + 1), pmN ct ⟨t.val + 2, by omega⟩ *
        ((P : ℤ) • s ^ (t.val + 2) + e t + ((P * Q : ℕ) : ℤ) • k t) := by
    simp only [sum0, sum1, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hek t, Ciphertext.decrypt]
    ring
  have hPQcast : ((((P * Q : ℕ) : ℤ) : ℚ)) = (P : ℚ) * (Q : ℚ) := by push_cast; rfl
  have hsumQ : (P : ℚ)⁻¹ • toQ (sum0 + sum1 * s) =
      (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * (toQ s) ^ (t.val + 2)) +
      (Q : ℚ) • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (k t)) +
      (P : ℚ)⁻¹ • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (e t)) := by
    rw [hsum, map_sum, Finset.smul_sum]
    simp only [toQ, map_mul, map_add, negacyclicMapHom_int_zsmul, map_pow, Int.cast_natCast,
      hPQcast, mul_add, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    have h1 : ∀ t : Fin (n + 1),
        (P : ℚ)⁻¹ •
            (negacyclicMapHom (Int.castRingHom ℚ) (pmN ct ⟨t.val + 2, by omega⟩) *
              ((P : ℚ) • (negacyclicMapHom (Int.castRingHom ℚ) s) ^ (t.val + 2))) =
          negacyclicMapHom (Int.castRingHom ℚ) (pmN ct ⟨t.val + 2, by omega⟩) *
            (negacyclicMapHom (Int.castRingHom ℚ) s) ^ (t.val + 2) := by
      intro t
      rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hP0, one_smul]
    have h2 : ∀ t : Fin (n + 1),
        (P : ℚ)⁻¹ •
            (negacyclicMapHom (Int.castRingHom ℚ) (pmN ct ⟨t.val + 2, by omega⟩) *
              (((P : ℚ) * Q) • negacyclicMapHom (Int.castRingHom ℚ) (k t))) =
          (Q : ℚ) •
            (negacyclicMapHom (Int.castRingHom ℚ) (pmN ct ⟨t.val + 2, by omega⟩) *
              negacyclicMapHom (Int.castRingHom ℚ) (k t)) := by
      intro t
      rw [mul_smul_comm, smul_smul, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]
    simp_rw [h1, h2]
    abel
  have hprod : ∏ u : Fin (n + 2), toQ ((ct u).decrypt s) =
      toQ (pmN ct ⟨0, by omega⟩) + toQ (pmN ct ⟨1, by omega⟩) * toQ s +
        ∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * (toQ s) ^ (t.val + 2) := by
    rw [← map_prod, prod_decrypt_eq_sum_pmN, map_sum, sum_fin_add_two]
    simp only [map_mul, map_pow, pow_zero, mul_one, pow_one]
  have hlhs : toQ ((relinCombined P ct ek).decrypt s) =
      toQ (pmN ct ⟨0, by omega⟩) + toQ (pmN ct ⟨1, by omega⟩) * toQ s +
        (P : ℚ)⁻¹ • toQ (sum0 + sum1 * s) +
        (polyRoundResidual P sum0 + polyRoundResidual P sum1 * toQ s) := by
    change toQ ((pmN ct ⟨0, by omega⟩ + polyRoundDiv P sum0) +
      (pmN ct ⟨1, by omega⟩ + polyRoundDiv P sum1) * s) = _
    rw [map_add, map_mul, map_add, map_add, hres0, hres1, add_mul, add_mul, map_add, map_mul,
      smul_add, smul_mul_assoc]
    abel
  rw [hlhs, hsumQ, hprod]
  abel

/-- **Additive evaluation-key noise bound for combined `(n + 2)`-input relinearization**
(`eq: product3`, `main.tex:253-262, 486`):
The relinearization error (modulo `Q`) satisfies
`|err_i| ≤ (n + 1) * N * Bd * Be / P + (1 + h) / 2`, where the `n + 1` evaluation-key noises
add linearly rather than multiplying. -/
theorem relinCombined_noise_bound {N n P Q Bd Be h : ℕ} (hP : 0 < P)
    (ct : Fin (n + 2) → Ciphertext ℤ N) (ek : Fin (n + 1) → Ciphertext ℤ N)
    (s : Negacyclic ℤ N) (e k : Fin (n + 1) → Negacyclic ℤ N)
    (hek : ∀ t : Fin (n + 1),
      (ek t).decrypt s = (P : ℤ) • s ^ (t.val + 2) + e t + ((P * Q : ℕ) : ℤ) • k t)
    (hd : ∀ t : Fin (n + 1), ∀ i : Fin N, |(pmN ct ⟨t.val + 2, by omega⟩).coeffs i| ≤ Bd)
    (he : ∀ t : Fin (n + 1), ∀ i : Fin N, |(e t).coeffs i| ≤ Be)
    (hs : ∑ j : Fin N, |s.coeffs j| ≤ h) (i : Fin N) :
    let toQ := negacyclicMapHom (Int.castRingHom ℚ)
    let err := toQ ((relinCombined P ct ek).decrypt s) -
      (∏ u : Fin (n + 2), toQ ((ct u).decrypt s)) -
      (Q : ℚ) • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (k t))
    |err.coeffs i| ≤ (((n + 1 : ℕ) : ℚ) * N * Bd * Be) / P + (1 + h : ℚ) / 2 := by
  intro toQ err
  have hdec := relinCombined_decrypt_eq hP ct ek s e k hek
  let sum0 := ∑ t : Fin (n + 1), pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0
  let sum1 := ∑ t : Fin (n + 1), pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1
  have herr_eq : err =
      (P : ℚ)⁻¹ • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (e t)) +
      (polyRoundResidual P sum0 + polyRoundResidual P sum1 * toQ s) := by
    simp only [err, hdec, sum0, sum1, toQ]
    abel
  rw [herr_eq]
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_sum,
    Negacyclic.coeffs_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hEkTerm : ∀ t : Fin (n + 1),
      |negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i| ≤
        (N : ℚ) * Bd * Be := by
    intro t
    have hmulZ := Cslib.abs_negacyclicMul_le (hd t) (he t) i
    have hmulQ : |((negacyclicMul (pmN ct ⟨t.val + 2, by omega⟩).coeffs (e t).coeffs i : ℤ) : ℚ)| ≤
        (N : ℚ) * Bd * Be := by
      have := (Int.cast_le (R := ℚ)).mpr hmulZ
      simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast] using this
    have hmap : negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i =
        ((negacyclicMul (pmN ct ⟨t.val + 2, by omega⟩).coeffs (e t).coeffs i : ℤ) : ℚ) := by
      have h1 : (toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (e t)).coeffs i =
          (toQ (pmN ct ⟨t.val + 2, by omega⟩ * e t)).coeffs i := by rw [← map_mul]
      simpa only [Negacyclic.coeffs_mul, toQ, coeffs_negacyclicMapHom, Int.coe_castRingHom] using h1
    rw [hmap]
    exact hmulQ
  let ekVal : ℚ := (P : ℚ)⁻¹ * ∑ t : Fin (n + 1),
      negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i
  let r0Val : ℚ := (polyRoundResidual P sum0).coeffs i
  let r1Val : ℚ := negacyclicMul (polyRoundResidual P sum1).coeffs (toQ s).coeffs i
  have hEkSum : |ekVal| ≤ (((n + 1 : ℕ) : ℚ) * N * Bd * Be) / P := by
    dsimp only [ekVal]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg P)), mul_comm, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg P)
    calc |∑ t : Fin (n + 1),
            negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i|
        ≤ ∑ t : Fin (n + 1),
            |negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin (n + 1), ((N : ℚ) * Bd * Be) := Finset.sum_le_sum fun t _ ↦ hEkTerm t
      _ = ((n + 1 : ℕ) : ℚ) * N * Bd * Be := by simp [mul_assoc]
  have hR0 : |r0Val| ≤ (1 : ℚ) / 2 := abs_polyRoundResidual_le P sum0 i
  have hR1 : |r1Val| ≤ ((1 : ℚ) / 2) * h := by
    dsimp only [r1Val]
    have hcoe : (toQ s).coeffs = fun j ↦ (s.coeffs j : ℚ) := funext fun j ↦ by
      simp [toQ]
    rw [hcoe]
    exact abs_negacyclicMul_rat_int_le (by norm_num) (abs_polyRoundResidual_le P sum1) hs i
  change |ekVal + (r0Val + r1Val)| ≤ _
  have htri1 := abs_add_le ekVal (r0Val + r1Val)
  have htri2 := abs_add_le r0Val r1Val
  linarith

/-- **Exact decryption identity for per-term extended relinearization** (`eq: extended relin`,
`main.tex:323-325`):
`(d₀, d₁) + ∑_{t=2}^{n+2} ⌈P⁻¹ d_t ek_t⌋` decrypts to the exact `(n + 2)`-input product plus a
multiple of `Q`, the additive evaluation-key error `P⁻¹ ∑ d_{t+2} e_t`, and `n + 1` rounding
residuals. -/
theorem relinExtended_decrypt_eq {N n P Q : ℕ} (hP : 0 < P)
    (ct : Fin (n + 2) → Ciphertext ℤ N) (ek : Fin (n + 1) → Ciphertext ℤ N)
    (s : Negacyclic ℤ N) (e k : Fin (n + 1) → Negacyclic ℤ N)
    (hek : ∀ t : Fin (n + 1),
      (ek t).decrypt s = (P : ℤ) • s ^ (t.val + 2) + e t + ((P * Q : ℕ) : ℤ) • k t) :
    let toQ := negacyclicMapHom (Int.castRingHom ℚ)
    toQ ((relinExtended P ct ek).decrypt s) =
      (∏ u : Fin (n + 2), toQ ((ct u).decrypt s)) +
      (Q : ℚ) • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (k t)) +
      (P : ℚ)⁻¹ • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (e t)) +
      ∑ t : Fin (n + 1),
        (polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0) +
          polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1) * toQ s) := by
  intro toQ
  have hP0 : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hterm : ∀ t : Fin (n + 1),
      toQ ((relinTerm P (pmN ct ⟨t.val + 2, by omega⟩) (ek t)).decrypt s) =
        toQ (pmN ct ⟨t.val + 2, by omega⟩) * (toQ s) ^ (t.val + 2) +
        (Q : ℚ) • (toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (k t)) +
        (P : ℚ)⁻¹ • (toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (e t)) +
        (polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0) +
          polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1) * toQ s) := by
    intro t
    let d := pmN ct ⟨t.val + 2, by omega⟩
    have h0 : toQ (polyRoundDiv P (d * (ek t).c0)) =
        (P : ℚ)⁻¹ • toQ (d * (ek t).c0) + polyRoundResidual P (d * (ek t).c0) := by
      simp only [polyRoundResidual, toQ]; abel
    have h1 : toQ (polyRoundDiv P (d * (ek t).c1)) =
        (P : ℚ)⁻¹ • toQ (d * (ek t).c1) + polyRoundResidual P (d * (ek t).c1) := by
      simp only [polyRoundResidual, toQ]; abel
    have hmul : d * (ek t).c0 + d * (ek t).c1 * s =
        d * ((P : ℤ) • s ^ (t.val + 2) + e t + ((P * Q : ℕ) : ℤ) • k t) := by
      rw [← hek t, Ciphertext.decrypt]
      ring
    have hPQcast : ((((P * Q : ℕ) : ℤ) : ℚ)) = (P : ℚ) * (Q : ℚ) := by push_cast; rfl
    have hscale : (P : ℚ)⁻¹ • toQ (d * (ek t).c0 + d * (ek t).c1 * s) =
        toQ d * (toQ s) ^ (t.val + 2) +
        (Q : ℚ) • (toQ d * toQ (k t)) +
        (P : ℚ)⁻¹ • (toQ d * toQ (e t)) := by
      rw [hmul, map_mul, map_add, map_add]
      simp only [toQ, negacyclicMapHom_int_zsmul, map_pow, Int.cast_natCast, hPQcast,
        mul_add, smul_add, mul_smul_comm, smul_smul, inv_mul_cancel₀ hP0, one_smul]
      rw [← mul_assoc, inv_mul_cancel₀ hP0, one_mul]
      abel
    have hdec : toQ ((relinTerm P d (ek t)).decrypt s) =
        (P : ℚ)⁻¹ • toQ (d * (ek t).c0 + d * (ek t).c1 * s) +
        (polyRoundResidual P (d * (ek t).c0) + polyRoundResidual P (d * (ek t).c1) * toQ s) := by
      simp only [relinTerm, Ciphertext.decrypt, map_add, map_mul, h0, h1, add_mul, smul_add,
        smul_mul_assoc]
      abel
    rw [hdec, hscale]
  have hprod : ∏ u : Fin (n + 2), toQ ((ct u).decrypt s) =
      toQ (pmN ct ⟨0, by omega⟩) + toQ (pmN ct ⟨1, by omega⟩) * toQ s +
        ∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * (toQ s) ^ (t.val + 2) := by
    rw [← map_prod, prod_decrypt_eq_sum_pmN, map_sum, sum_fin_add_two]
    simp only [map_mul, map_pow, pow_zero, mul_one, pow_one]
  have hlhs : toQ ((relinExtended P ct ek).decrypt s) =
      toQ (pmN ct ⟨0, by omega⟩) + toQ (pmN ct ⟨1, by omega⟩) * toQ s +
        ∑ t : Fin (n + 1), toQ ((relinTerm P (pmN ct ⟨t.val + 2, by omega⟩) (ek t)).decrypt s) := by
    simp only [relinExtended, Ciphertext.decrypt, map_add, map_mul, map_sum, add_mul,
      Finset.sum_mul, Finset.sum_add_distrib]
    abel
  rw [hlhs, hprod]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.smul_sum]
  abel

/-- **Additive noise bound for per-term extended `(n + 2)`-input relinearization**
(`eq: extended relin`, `main.tex:323-325, 486`):
`|err_i| ≤ (n + 1) * (N * Bd * Be / P + (1 + h) / 2)`. -/
theorem relinExtended_noise_bound {N n P Q Bd Be h : ℕ} (hP : 0 < P)
    (ct : Fin (n + 2) → Ciphertext ℤ N) (ek : Fin (n + 1) → Ciphertext ℤ N)
    (s : Negacyclic ℤ N) (e k : Fin (n + 1) → Negacyclic ℤ N)
    (hek : ∀ t : Fin (n + 1),
      (ek t).decrypt s = (P : ℤ) • s ^ (t.val + 2) + e t + ((P * Q : ℕ) : ℤ) • k t)
    (hd : ∀ t : Fin (n + 1), ∀ i : Fin N, |(pmN ct ⟨t.val + 2, by omega⟩).coeffs i| ≤ Bd)
    (he : ∀ t : Fin (n + 1), ∀ i : Fin N, |(e t).coeffs i| ≤ Be)
    (hs : ∑ j : Fin N, |s.coeffs j| ≤ h) (i : Fin N) :
    let toQ := negacyclicMapHom (Int.castRingHom ℚ)
    let err := toQ ((relinExtended P ct ek).decrypt s) -
      (∏ u : Fin (n + 2), toQ ((ct u).decrypt s)) -
      (Q : ℚ) • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (k t))
    |err.coeffs i| ≤ ((n + 1 : ℕ) : ℚ) * ((N * Bd * Be : ℚ) / P + (1 + h : ℚ) / 2) := by
  intro toQ err
  have hdec := relinExtended_decrypt_eq hP ct ek s e k hek
  have herr_eq : err =
      (P : ℚ)⁻¹ • (∑ t : Fin (n + 1), toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (e t)) +
      ∑ t : Fin (n + 1),
        (polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0) +
          polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1) * toQ s) := by
    simp only [err, hdec, toQ]
    abel
  rw [herr_eq]
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_sum,
    Negacyclic.coeffs_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hEkTerm : ∀ t : Fin (n + 1),
      |negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i| ≤
        (N : ℚ) * Bd * Be := by
    intro t
    have hmulZ := Cslib.abs_negacyclicMul_le (hd t) (he t) i
    have hmulQ : |((negacyclicMul (pmN ct ⟨t.val + 2, by omega⟩).coeffs (e t).coeffs i : ℤ) : ℚ)| ≤
        (N : ℚ) * Bd * Be := by
      have := (Int.cast_le (R := ℚ)).mpr hmulZ
      simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast] using this
    have hmap : negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i =
        ((negacyclicMul (pmN ct ⟨t.val + 2, by omega⟩).coeffs (e t).coeffs i : ℤ) : ℚ) := by
      have h1 : (toQ (pmN ct ⟨t.val + 2, by omega⟩) * toQ (e t)).coeffs i =
          (toQ (pmN ct ⟨t.val + 2, by omega⟩ * e t)).coeffs i := by rw [← map_mul]
      simpa only [Negacyclic.coeffs_mul, toQ, coeffs_negacyclicMapHom, Int.coe_castRingHom] using h1
    rw [hmap]
    exact hmulQ
  let ekVal : ℚ := (P : ℚ)⁻¹ * ∑ t : Fin (n + 1),
      negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i
  let roundVal : ℚ := ∑ t : Fin (n + 1),
      ((polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0)).coeffs i +
        negacyclicMul (polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1)).coeffs
          (toQ s).coeffs i)
  have hEkSum : |ekVal| ≤ ((n + 1 : ℕ) : ℚ) * ((N * Bd * Be : ℚ) / P) := by
    dsimp only [ekVal]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg P)), mul_comm, ← div_eq_mul_inv,
      ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg P)
    calc |∑ t : Fin (n + 1),
            negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i|
        ≤ ∑ t : Fin (n + 1),
            |negacyclicMul (toQ (pmN ct ⟨t.val + 2, by omega⟩)).coeffs (toQ (e t)).coeffs i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin (n + 1), ((N : ℚ) * Bd * Be) := Finset.sum_le_sum fun t _ ↦ hEkTerm t
      _ = ((n + 1 : ℕ) : ℚ) * (N * Bd * Be) := by simp
  have hRoundSum : |roundVal| ≤ ((n + 1 : ℕ) : ℚ) * ((1 + h : ℚ) / 2) := by
    dsimp only [roundVal]
    calc |∑ t : Fin (n + 1),
            ((polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0)).coeffs i +
              negacyclicMul
                (polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1)).coeffs
                (toQ s).coeffs i)|
        ≤ ∑ t : Fin (n + 1),
            |(polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0)).coeffs i +
              negacyclicMul
                (polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1)).coeffs
                (toQ s).coeffs i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin (n + 1), ((1 + h : ℚ) / 2) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          let a0 := (polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0)).coeffs i
          let a1 := negacyclicMul
            (polyRoundResidual P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1)).coeffs
            (toQ s).coeffs i
          have h0 : |a0| ≤ (1 : ℚ) / 2 :=
            abs_polyRoundResidual_le P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c0) i
          have h1 : |a1| ≤ ((1 : ℚ) / 2) * h := by
            dsimp only [a1]
            have hcoe : (toQ s).coeffs = fun j ↦ (s.coeffs j : ℚ) := funext fun j ↦ by
              simp [toQ]
            rw [hcoe]
            exact abs_negacyclicMul_rat_int_le (by norm_num)
              (abs_polyRoundResidual_le P (pmN ct ⟨t.val + 2, by omega⟩ * (ek t).c1)) hs i
          have htri := abs_add_le a0 a1
          change |a0 + a1| ≤ _
          linarith
      _ = ((n + 1 : ℕ) : ℚ) * ((1 + h : ℚ) / 2) := by simp
  change |ekVal + roundVal| ≤ _
  have htri := abs_add_le ekVal roundVal
  have hdist : ((n + 1 : ℕ) : ℚ) * ((N * Bd * Be : ℚ) / P + (1 + h : ℚ) / 2) =
      ((n + 1 : ℕ) : ℚ) * ((N * Bd * Be : ℚ) / P) + ((n + 1 : ℕ) : ℚ) * ((1 + h : ℚ) / 2) := by
    ring
  linarith

/-! ### Section 4: Improved Three-Input Relinearization & Rescaling Equivalence -/

/-- Prior Section 3 relinearization output in the NTT domain (`main.tex:212, 260-268`):
`C_l^{*(j)} = D_l^{(j)} + NTT_{q_j}(ModDown(INTT_P(C̃_l^P), INTT_{q_j}(C̃_l^{K+j})))`. -/
noncomputable def priorRelinNtt {K L N : ℕ} {P : RnsModuli K} {Q : RnsModuli L}
    (sysP : RnsNttSystem P N) (sysQ : RnsNttSystem Q N)
    (D : ∀ j : Fin L, Fin N → ZMod (Q.q j))
    (CtildeP : ∀ i : Fin K, Fin N → ZMod (P.q i))
    (CtildeQ : ∀ j : Fin L, Fin N → ZMod (Q.q j)) (j : Fin L) :
    Fin N → ZMod (Q.q j) :=
  D j + sysQ.ntt j (modDownPoly P (Q.q j) (fun i ↦ (sysP.ntt i).symm (CtildeP i))
    ((sysQ.ntt j).symm (CtildeQ j)))

/-- Prior Section 3 relinearization output in the coefficient domain (`main.tex:268-277`):
`c_l^{*(j)} = INTT_{q_j}(D_l^{(j)}) + P⁻¹ (INTT_{q_j}(C̃_l^{K+j}) - BConv(INTT_P(C̃_l^P)))`. -/
noncomputable def priorRelinCoeff {K L N : ℕ} {P : RnsModuli K} {Q : RnsModuli L}
    (sysP : RnsNttSystem P N) (sysQ : RnsNttSystem Q N)
    (D : ∀ j : Fin L, Fin N → ZMod (Q.q j))
    (CtildeP : ∀ i : Fin K, Fin N → ZMod (P.q i))
    (CtildeQ : ∀ j : Fin L, Fin N → ZMod (Q.q j)) (j : Fin L) :
    Negacyclic (ZMod (Q.q j)) N :=
  (sysQ.ntt j).symm (D j) + modDownPoly P (Q.q j) (fun i ↦ (sysP.ntt i).symm (CtildeP i))
    ((sysQ.ntt j).symm (CtildeQ j))

/-- Proposed Section 4 improved relinearization output in the coefficient domain
(`eq: moddown improved 1`, `eq: moddown improved 2`, `eq: scBconv`, `main.tex:272-291`):
`c_l^{*(j)} = INTT_{q_j}(D_l^{(j)} + P⁻¹ C̃_l^{K+j}) - scBConv(INTT_P(C̃_l^P), p, q_j)`. -/
noncomputable def improvedRelinCoeff {K L N : ℕ} {P : RnsModuli K} {Q : RnsModuli L}
    (sysP : RnsNttSystem P N) (sysQ : RnsNttSystem Q N)
    (D : ∀ j : Fin L, Fin N → ZMod (Q.q j))
    (CtildeP : ∀ i : Fin K, Fin N → ZMod (P.q i))
    (CtildeQ : ∀ j : Fin L, Fin N → ZMod (Q.q j)) (j : Fin L) :
    Negacyclic (ZMod (Q.q j)) N :=
  (sysQ.ntt j).symm (D j + (P.modulus : ZMod (Q.q j))⁻¹ • CtildeQ j) -
    scBconvPoly P (fun i ↦ (sysP.ntt i).symm (CtildeP i)) (Q.q j)

/-- **Section 4 INTT-merging linearity identity** (`eq: moddown improved 1` &
`eq: moddown improved 2`, `main.tex:273-282`):
`INTT_{q_j}(D) + P⁻¹ INTT_{q_j}(C̃) = INTT_{q_j}(D + P⁻¹ C̃)`. -/
theorem intt_add_inv_smul_intt {L N : ℕ} {Q : RnsModuli L} (sysQ : RnsNttSystem Q N)
    (P : ℕ) (j : Fin L) (D Ctilde : Fin N → ZMod (Q.q j)) :
    (sysQ.ntt j).symm D + (P : ZMod (Q.q j))⁻¹ • (sysQ.ntt j).symm Ctilde =
      (sysQ.ntt j).symm (D + (P : ZMod (Q.q j))⁻¹ • Ctilde) := by
  rw [map_add, map_smul]

/-- **Section 4 improved relinearization equivalence** (`main.tex:272-291`):
When `gcd(P, Q) = 1`, the improved coefficient-domain relinearization (which merges `INTT`s via
`eq: moddown improved 2` and absorbs `P⁻¹` into `scBConv` via `eq: scBconv`) produces the exact
same polynomial as the prior relinearization. -/
theorem improvedRelinCoeff_eq_priorRelinCoeff {K L N : ℕ} {P : RnsModuli K} {Q : RnsModuli L}
    (hPQ : Nat.Coprime P.modulus Q.modulus)
    (sysP : RnsNttSystem P N) (sysQ : RnsNttSystem Q N)
    (D : ∀ j : Fin L, Fin N → ZMod (Q.q j))
    (CtildeP : ∀ i : Fin K, Fin N → ZMod (P.q i))
    (CtildeQ : ∀ j : Fin L, Fin N → ZMod (Q.q j)) (j : Fin L) :
    improvedRelinCoeff sysP sysQ D CtildeP CtildeQ j =
      priorRelinCoeff sysP sysQ D CtildeP CtildeQ j := by
  have hcop : Nat.Coprime P.modulus (Q.q j) := hPQ.coprime_dvd_right (Q.q_dvd_modulus j)
  unfold improvedRelinCoeff priorRelinCoeff
  rw [modDownPoly_eq_sub_scBconvPoly P (Q.q j) hcop, ← intt_add_inv_smul_intt, add_sub_assoc]

/-- The NTT of the improved coefficient-domain relinearization equals the prior NTT-domain
relinearization (`main.tex:268-291`). -/
theorem ntt_improvedRelinCoeff_eq_priorRelinNtt {K L N : ℕ} {P : RnsModuli K} {Q : RnsModuli L}
    (hPQ : Nat.Coprime P.modulus Q.modulus)
    (sysP : RnsNttSystem P N) (sysQ : RnsNttSystem Q N)
    (D : ∀ j : Fin L, Fin N → ZMod (Q.q j))
    (CtildeP : ∀ i : Fin K, Fin N → ZMod (P.q i))
    (CtildeQ : ∀ j : Fin L, Fin N → ZMod (Q.q j)) (j : Fin L) :
    sysQ.ntt j (improvedRelinCoeff sysP sysQ D CtildeP CtildeQ j) =
      priorRelinNtt sysP sysQ D CtildeP CtildeQ j := by
  rw [improvedRelinCoeff_eq_priorRelinCoeff hPQ, priorRelinCoeff, priorRelinNtt, map_add,
    AlgEquiv.apply_symm_apply]

/-- **Section 4 full 3-input relinearization + two-level rescaling equivalence**
(`main.tex:268-301`):
Performing Section 4's improved relinearization followed by coefficient-domain `rs` and `RS*`
(`NTT ∘ rs`) yields the exact same NTT-domain output as Section 3's prior relinearization
followed by two concatenated NTT-domain `RS` blocks. -/
theorem improvedThreeInput_eq_priorThreeInput {K L N : ℕ} {P : RnsModuli K}
    {Q : RnsModuli (L + 2)} (hPQ : Nat.Coprime P.modulus Q.modulus)
    (sysP : RnsNttSystem P N) (sysQ : RnsNttSystem Q N)
    (D : ∀ j : Fin (L + 2), Fin N → ZMod (Q.q j))
    (CtildeP : ∀ i : Fin K, Fin N → ZMod (P.q i))
    (CtildeQ : ∀ j : Fin (L + 2), Fin N → ZMod (Q.q j)) (j : Fin L) :
    let Q1 := Q.take (L + 1) (Nat.le_succ (L + 1))
    let sysQ1 := sysQ.take (L + 1) (Nat.le_succ (L + 1))
    let cImp := improvedRelinCoeff sysP sysQ D CtildeP CtildeQ
    let rs1Imp : ∀ i : Fin (L + 1), Negacyclic (ZMod (Q1.q i)) N := singleRescale Q cImp
    let rs2Imp := singleRescale Q1 rs1Imp
    let Cpri := priorRelinNtt sysP sysQ D CtildeP CtildeQ
    let rs1Pri : ∀ i : Fin (L + 1), Fin N → ZMod (Q1.q i) := singleRescaleNtt sysQ Cpri
    let rs2Pri := singleRescaleNtt sysQ1 rs1Pri
    sysQ1.ntt j.castSucc (rs2Imp j) = rs2Pri j := by
  intro Q1 sysQ1 cImp rs1Imp rs2Imp Cpri rs1Pri rs2Pri
  have hC : Cpri = fun i ↦ sysQ.ntt i (cImp i) :=
    funext fun i ↦ (ntt_improvedRelinCoeff_eq_priorRelinNtt hPQ sysP sysQ D CtildeP CtildeQ i).symm
  have h1 : rs1Pri = fun i : Fin (L + 1) ↦ sysQ1.ntt i (rs1Imp i) := by
    funext i
    dsimp only [rs1Pri, rs1Imp]
    rw [hC, singleRescaleNtt_eq_ntt_singleRescale]
    exact (sysQ.take_ntt (L + 1) (Nat.le_succ (L + 1)) i).symm ▸ rfl
  dsimp only [rs2Pri, rs2Imp]
  rw [h1, singleRescaleNtt_eq_ntt_singleRescale]

end Papers.arxiv_2601_15401
