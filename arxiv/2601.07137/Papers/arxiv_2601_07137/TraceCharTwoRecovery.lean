module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, "Recovering polynomials
   over finite fields from noisy character values", arXiv:2601.07137 (v1),
   https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2601_07137.BaseLambdaLinear
public import Papers.arxiv_2601_07137.Characters
public import Papers.arxiv_2601_07137.Pseudopolynomials
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity

/-!
# Section 4 & Section 1: Characteristic-2 Trace Recovery and Dual-BCH Decoding

Formalizes Section 4 (`Algorithm B`, `Algorithm C`, , , and the
uniqueness remark of Section 4.2, lines 983–1509) and the characteristic-`2` Section 1 results
(Theorem 2, the zero-constant-term odd-core recovery corollary, and dual-BCH unique decoding,
lines 160–185) of Swastik Kopparty, *Recovering polynomials over finite fields from noisy character
values* (`arXiv:2601.07137v1`).

## Main declarations

* **Algorithm B & Algorithm C definitions (`Section 4`)**:
  - `Papers.arxiv_2601_07137.algB_M`, `Papers.arxiv_2601_07137.algB_M_def`,
    `Papers.arxiv_2601_07137.eight_dvd_algB_M`
  - `Papers.arxiv_2601_07137.algB_c`, `Papers.arxiv_2601_07137.algB_c_def`,
    `Papers.arxiv_2601_07137.two_mul_algB_c`
  - `Papers.arxiv_2601_07137.algB_h`, `Papers.arxiv_2601_07137.algB_h_def`
  - `Papers.arxiv_2601_07137.algB_u`, `Papers.arxiv_2601_07137.algB_u_def`
  - `Papers.arxiv_2601_07137.IsAlgBSolution`, `Papers.arxiv_2601_07137.isAlgBSolution_iff`
  - `Papers.arxiv_2601_07137.algB`, `Papers.arxiv_2601_07137.algB_def`
  - `Papers.arxiv_2601_07137.algC`, `Papers.arxiv_2601_07137.algC_zero`,
    `Papers.arxiv_2601_07137.algC_one`, `Papers.arxiv_2601_07137.algC_add_two`
* **Correctness & uniqueness (`Section 4` & `Section 1`)**:
  - `Papers.arxiv_2601_07137.algB_eq_monomial`
  - `Papers.arxiv_2601_07137.algC_eq`
  - `Papers.arxiv_2601_07137.eq_of_algB_relation`
  - `Papers.arxiv_2601_07137.algC_oddCore_recovery`
  - `Papers.arxiv_2601_07137.dualBCHCode_unique_decode`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 1 (lines 160–164): `dualBCHCode_unique_decode`.
* Section 1, Theorem 2 & corollary (lines 169–185): `algC_eq`, `algC_oddCore_recovery`.
* Section 4 (lines 996–1070): `algB_M`, `algB_c`, `algB_h`, `algB_u`, `IsAlgBSolution`, `algB`,
  `algC`.
* Section 4.1,  (lines 1086–1099): `algC_eq`.
* Section 4.1,  (lines 1104–1479): `algB_eq_monomial`.
* Section 4.2 (lines 1483–1509): `eq_of_algB_relation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Algorithm B and Algorithm C definitions -/

section AlgorithmDefs

/-- Multiplicity parameter `M = 8 * ceil(2 * d / ε)` for the characteristic-`2` monomial recovery
algorithm. -/
noncomputable def algB_M (d : ℕ) (ε : ℝ) : ℕ :=
  8 * Nat.ceil ((2 * d : ℝ) / ε)

/-- Definitional unfolding of `algB_M`. -/
theorem algB_M_def (d : ℕ) (ε : ℝ) :
    algB_M d ε = 8 * Nat.ceil ((2 * d : ℝ) / ε) := by
  simp only [algB_M]

/-- `8` divides `algB_M d ε`. -/
theorem eight_dvd_algB_M (d : ℕ) (ε : ℝ) : 8 ∣ algB_M d ε := by
  rw [algB_M_def]
  exact dvd_mul_right 8 _

/-- Base-`Λ` degree parameter `c = M / 2` for the error-locator pseudopolynomial. -/
noncomputable def algB_c (d : ℕ) (ε : ℝ) : ℕ :=
  algB_M d ε / 2

/-- Definitional unfolding of `algB_c`. -/
theorem algB_c_def (d : ℕ) (ε : ℝ) : algB_c d ε = algB_M d ε / 2 := by
  simp only [algB_c]

/-- `2 * algB_c d ε = algB_M d ε`. -/
theorem two_mul_algB_c (d : ℕ) (ε : ℝ) : 2 * algB_c d ε = algB_M d ε := by
  rw [algB_c_def]
  have h2 : 2 ∣ algB_M d ε := dvd_trans (by decide : 2 ∣ 8) (eight_dvd_algB_M d ε)
  exact Nat.mul_div_cancel' h2

/-- Pseudodegree bound `h = 2 * e` for the error-locator pseudopolynomial. -/
def algB_h (e : ℕ) : ℕ :=
  2 * e

/-- Definitional unfolding of `algB_h`. -/
theorem algB_h_def (e : ℕ) : algB_h e = 2 * e := by
  simp only [algB_h]

/-- Degree bound `u = 2 * e + d * M` for the auxiliary polynomials `U_l`. -/
noncomputable def algB_u (d e : ℕ) (ε : ℝ) : ℕ :=
  2 * e + d * algB_M d ε

/-- Definitional unfolding of `algB_u`. -/
theorem algB_u_def (d e : ℕ) (ε : ℝ) : algB_u d e ε = 2 * e + d * algB_M d ε := by
  simp only [algB_u]

/-- A solution `(E, Fpoly, U)` at parameter `hstar` to the linear system of the characteristic-`2`
top-monomial recovery algorithm for input `r : F → F`. -/
structure IsAlgBSolution (F : Type*) [Field F] [Fintype F] (d e : ℕ) (ε : ℝ) (r : F → F)
    (hstar : ℕ) (E Fpoly : F[X]) (U : ℕ → F[X]) : Prop where
  /-- Degree condition `deg(Fpoly) = d * (q / 2) + c * q + hstar`. -/
  natDegree_Fpoly :
    Fpoly.natDegree = d * (Fintype.card F / 2) + algB_c d ε * Fintype.card F + hstar
  /-- Base-`Λ` representation `E = ∑_{i ≤ c} E_i * Λ^i` with `deg(E_i) ≤ 2 * e`. -/
  exists_baseLambda : ∃ E_coeff : ℕ → F[X],
    (∀ i ≤ algB_c d ε, (E_coeff i).natDegree ≤ 2 * e) ∧
    E = ∑ i ∈ Finset.range (algB_c d ε + 1), E_coeff i * (X ^ Fintype.card F - X) ^ i
  /-- Degree condition `deg(E) = c * q + hstar`. -/
  natDegree_E : E.natDegree = algB_c d ε * Fintype.card F + hstar
  /-- Degree bound `deg(U_l) ≤ u` for `l < M`. -/
  natDegree_U : ∀ l < algB_M d ε, (U l).natDegree ≤ algB_u d e ε
  /-- Linear derivative equations `Fpoly^{[l]}(α) = r(α) * E^{[l]}(α) + U_l(α)` on `F`. -/
  eval_eq : ∀ α : F, ∀ l < algB_M d ε,
    (hasseDeriv l Fpoly).eval α = r α * (hasseDeriv l E).eval α + (U l).eval α

/-- Characterization of `IsAlgBSolution` in terms of its five defining conditions. -/
theorem isAlgBSolution_iff (F : Type*) [Field F] [Fintype F] (d e : ℕ) (ε : ℝ) (r : F → F)
    (hstar : ℕ) (E Fpoly : F[X]) (U : ℕ → F[X]) :
    IsAlgBSolution F d e ε r hstar E Fpoly U ↔
      Fpoly.natDegree = d * (Fintype.card F / 2) + algB_c d ε * Fintype.card F + hstar ∧
      (∃ E_coeff : ℕ → F[X],
        (∀ i ≤ algB_c d ε, (E_coeff i).natDegree ≤ 2 * e) ∧
        E = ∑ i ∈ Finset.range (algB_c d ε + 1), E_coeff i * (X ^ Fintype.card F - X) ^ i) ∧
      E.natDegree = algB_c d ε * Fintype.card F + hstar ∧
      (∀ l < algB_M d ε, (U l).natDegree ≤ algB_u d e ε) ∧
      (∀ α : F, ∀ l < algB_M d ε,
        (hasseDeriv l Fpoly).eval α = r α * (hasseDeriv l E).eval α + (U l).eval α) :=
  ⟨fun h ↦ ⟨h.natDegree_Fpoly, h.exists_baseLambda, h.natDegree_E, h.natDegree_U, h.eval_eq⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Top-monomial recovery subroutine (Algorithm B) for noisy characteristic-`2` trace evaluations
`r : F → F`: returns `((a / b) ^ 2) * X ^ d` from any valid linear-system solution `(E, Fpoly)`
with leading coefficients `b, a`, or `0` if no solution exists for `hstar ≤ 2 * e`. -/
noncomputable def algB (F : Type*) [Field F] [Fintype F] (d e : ℕ) (ε : ℝ)
    (r : F → F) : F[X] :=
  @dite F[X] (∃ hstar ≤ 2 * e, ∃ E Fpoly U, IsAlgBSolution F d e ε r hstar E Fpoly U)
    (Classical.propDecidable _)
    (fun h ↦
      let E := h.choose_spec.2.choose
      let Fpoly := h.choose_spec.2.choose_spec.choose
      C ((Fpoly.leadingCoeff / E.leadingCoeff) ^ 2) * X ^ d)
    (fun _ ↦ 0)

/-- Definitional characterization of `algB`. -/
theorem algB_def (F : Type*) [Field F] [Fintype F] (d e : ℕ) (ε : ℝ) (r : F → F) :
    algB F d e ε r =
      @dite F[X] (∃ hstar ≤ 2 * e, ∃ E Fpoly U, IsAlgBSolution F d e ε r hstar E Fpoly U)
        (Classical.propDecidable _)
        (fun h ↦
          let E := h.choose_spec.2.choose
          let Fpoly := h.choose_spec.2.choose_spec.choose
          C ((Fpoly.leadingCoeff / E.leadingCoeff) ^ 2) * X ^ d)
        (fun _ ↦ 0) := by
  simp only [algB]

/-- Iterative odd-polynomial recovery algorithm (Algorithm C) from noisy characteristic-`2`
field-trace evaluations `r : F → F`. -/
noncomputable def algC (F : Type*) [Field F] [Fintype F] (b d e : ℕ) (ε : ℝ)
    (r : F → F) : F[X] :=
  match d with
  | 0 => 0
  | 1 => algB F 1 e ε r
  | k + 2 =>
    let mon := algB F (k + 2) e ε r
    mon + algC F b k e ε (fun α ↦ r α - fieldTraceVal F 2 b (mon.eval α))

/-- Base case `d = 0` of `algC`. -/
@[simp]
theorem algC_zero (F : Type*) [Field F] [Fintype F] (b e : ℕ) (ε : ℝ) (r : F → F) :
    algC F b 0 e ε r = 0 := by
  simp only [algC]

/-- Base case `d = 1` of `algC`. -/
@[simp]
theorem algC_one (F : Type*) [Field F] [Fintype F] (b e : ℕ) (ε : ℝ) (r : F → F) :
    algC F b 1 e ε r = algB F 1 e ε r := by
  simp only [algC]

/-- Recursive step `d = k + 2` of `algC`. -/
theorem algC_add_two (F : Type*) [Field F] [Fintype F] (b k e : ℕ) (ε : ℝ) (r : F → F) :
    algC F b (k + 2) e ε r =
      algB F (k + 2) e ε r +
        algC F b k e ε (fun α ↦ r α - fieldTraceVal F 2 b ((algB F (k + 2) e ε r).eval α)) := by
  simp only [algC]

end AlgorithmDefs

/-! ### Parameter bounds for Theorem B -/

section ParameterBounds

private lemma eps_le_one_eighth {q e : ℕ} {ε : ℝ} (hq : 0 < q)
    (he : (e : ℝ) ≤ (1 / 8 - ε) * q) : ε ≤ 1 / 8 := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hprod : 0 ≤ (1 / 8 - ε) * q := (Nat.cast_nonneg e).trans he
  have hsub : 0 ≤ 1 / 8 - ε := nonneg_of_mul_nonneg_left hprod hq'
  linarith

private lemma eight_mul_e_lt_card {q e : ℕ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (he : (e : ℝ) ≤ (1 / 8 - ε) * q) : 8 * e < q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hreal : (8 * e : ℝ) < q := by nlinarith
  exact_mod_cast hreal

private lemma card_ge_16384 {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hd : 1 ≤ d) (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 8 - ε) * q) : 16384 ≤ q := by
  have hε_le := eps_le_one_eighth hq he
  have hsq_ge0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : 128 ≤ Real.sqrt q := by nlinarith
  have hsq : (16384 : ℝ) ≤ q := by
    calc (16384 : ℝ) = 128 ^ 2 := by norm_num
      _ ≤ (Real.sqrt q) ^ 2 := by nlinarith
      _ = q := Real.sq_sqrt (Nat.cast_nonneg q)
  exact_mod_cast hsq

private lemma eight_dvd_card_of_ge {q b : ℕ} (hcard : q = 2 ^ b) (hq : 16384 ≤ q) :
    8 ∣ q ∧ 1 ≤ b := by
  have hb : 14 ≤ b := by
    by_contra hlt
    have hpow : 2 ^ b ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← hcard] at hpow
    omega
  have h8 : 8 ∣ q := by
    rw [hcard, show b = 3 + (b - 3) by omega, pow_add]
    exact dvd_mul_right (2 ^ 3) _
  exact ⟨h8, by omega⟩

private lemma algB_M_bounds {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hd : 1 ≤ d) (he : (e : ℝ) ≤ (1 / 8 - ε) * q) :
    128 ≤ algB_M d ε ∧
      16 * (d : ℝ) ≤ ε * algB_M d ε ∧
      (algB_M d ε : ℝ) < 16 * (d : ℝ) / ε + 8 := by
  have hε_le := eps_le_one_eighth hq he
  have hpos_arg : 0 ≤ (2 * d : ℝ) / ε := by positivity
  have hge16 : (16 : ℝ) ≤ (2 * d : ℝ) / ε := by
    have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [le_div_iff₀ hε]
    nlinarith
  have hceil_le : (2 * d : ℝ) / ε ≤ (Nat.ceil ((2 * d : ℝ) / ε) : ℝ) := Nat.le_ceil _
  have hceil_ge : 16 ≤ Nat.ceil ((2 * d : ℝ) / ε) := by
    by_contra hlt
    have hlt_r : ((Nat.ceil ((2 * d : ℝ) / ε) : ℕ) : ℝ) < 16 := by
      exact_mod_cast (by omega : Nat.ceil ((2 * d : ℝ) / ε) < 16)
    linarith
  have hM_ge : 128 ≤ algB_M d ε := by
    rw [algB_M_def]
    omega
  have h16d : 16 * (d : ℝ) ≤ ε * algB_M d ε := by
    rw [algB_M_def, Nat.cast_mul, Nat.cast_ofNat]
    have hmul : (2 * d : ℝ) ≤ (Nat.ceil ((2 * d : ℝ) / ε) : ℝ) * ε :=
      (div_le_iff₀ hε).mp hceil_le
    nlinarith
  have hceil_lt : (Nat.ceil ((2 * d : ℝ) / ε) : ℝ) < (2 * d : ℝ) / ε + 1 :=
    Nat.ceil_lt_add_one hpos_arg
  have hM_lt : (algB_M d ε : ℝ) < 16 * (d : ℝ) / ε + 8 := by
    rw [algB_M_def, Nat.cast_mul, Nat.cast_ofNat,
      show 16 * (d : ℝ) / ε = 8 * ((2 * d : ℝ) / ε) by ring]
    linarith
  exact ⟨hM_ge, h16d, hM_lt⟩

private lemma algB_M_lt_card {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hd : 1 ≤ d) (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 8 - ε) * q) : algB_M d ε < q := by
  have hq16384 := card_ge_16384 hq hε hd hd_bound he
  obtain ⟨-, -, hM_lt⟩ := algB_M_bounds hq hε hd he
  have hsqrt_ge : 128 ≤ Real.sqrt q := by
    have hq_real : (16384 : ℝ) ≤ q := by exact_mod_cast hq16384
    calc (128 : ℝ) = Real.sqrt (128 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have hM_real : (algB_M d ε : ℝ) < Real.sqrt q + 8 := by
    have : 16 * (d : ℝ) / ε ≤ Real.sqrt q := by rw [div_le_iff₀ hε]; linarith
    linarith
  have hq_real : Real.sqrt q + 8 < q := by nlinarith
  exact_mod_cast hM_real.trans hq_real

private lemma d_mul_algB_M_lt {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hd : 1 ≤ d) (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 8 - ε) * q) :
    (d * algB_M d ε : ℝ) < 17 / 256 * ε * q := by
  have hq16384 := card_ge_16384 hq hε hd hd_bound he
  obtain ⟨-, -, hM_lt⟩ := algB_M_bounds hq hε hd he
  have hsqrt_ge : 128 ≤ Real.sqrt q := by
    have hq_real : (16384 : ℝ) ≤ q := by exact_mod_cast hq16384
    calc (128 : ℝ) = Real.sqrt (128 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_le : Real.sqrt q ≤ (q : ℝ) / 128 := by
    have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
    nlinarith
  have hdsq : (d : ℝ) ^ 2 ≤ (ε / 16) ^ 2 * q := by
    have h1 : (d : ℝ) ^ 2 ≤ (ε / 16 * Real.sqrt q) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)] at h1
    exact h1
  have h16d2 : 16 * (d : ℝ) ^ 2 / ε ≤ ε * q / 16 := by
    rw [div_le_iff₀ hε]
    nlinarith
  have h8d : 8 * (d : ℝ) ≤ ε * q / 256 := by nlinarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmul : (d : ℝ) * algB_M d ε < d * (16 * (d : ℝ) / ε + 8) :=
    mul_lt_mul_of_pos_left hM_lt hd_pos
  have heq : (d : ℝ) * (16 * (d : ℝ) / ε + 8) = 16 * (d : ℝ) ^ 2 / ε + 8 * d := by ring
  linarith

private lemma algB_k_lt {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hd : 1 ≤ d) (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 8 - ε) * q) :
    8 * (e + 4 * d * algB_M d ε) < q ∧
      8 * (e + 4 * d * algB_M d ε + 2 * e + d * algB_M d ε) < 3 * q := by
  have hdm := d_mul_algB_M_lt hq hε hd hd_bound he
  have hk1 : (8 * (e + 4 * d * algB_M d ε) : ℝ) < q := by nlinarith
  have hk2 : (8 * (e + 4 * d * algB_M d ε + 2 * e + d * algB_M d ε) : ℝ) < 3 * q := by nlinarith
  exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩

private lemma algB_step2_deg_lt_roots {q d e S_card : ℕ} {ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hd_odd : Odd d) (he : (e : ℝ) ≤ (1 / 8 - ε) * q) (hSe : S_card ≤ e) :
    (3 * (algB_M d ε / 8) + algB_c d ε + (d + 1) / 2) * q < (q - S_card) * algB_M d ε := by
  have hd1 : 1 ≤ d := hd_odd.pos
  obtain ⟨-, h16d, -⟩ := algB_M_bounds hq hε hd1 he
  have h8M := eight_dvd_algB_M d ε
  have h2c := two_mul_algB_c d ε
  have htc : 8 * (3 * (algB_M d ε / 8) + algB_c d ε) = 7 * algB_M d ε := by
    have hdiv8 : 8 * (algB_M d ε / 8) = algB_M d ε := Nat.mul_div_cancel' h8M
    omega
  have hd_half : (d + 1) / 2 ≤ d := by omega
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have heq : (e : ℝ) ≤ q := by
    have := eps_le_one_eighth hq he
    nlinarith
  have heq_nat : e ≤ q := by exact_mod_cast heq
  set lhs_nat := 3 * (algB_M d ε / 8) + algB_c d ε + (d + 1) / 2
  have htc_r : ((3 * (algB_M d ε / 8) + algB_c d ε : ℕ) : ℝ) = 7 / 8 * (algB_M d ε : ℝ) := by
    have h8 : (8 * (3 * (algB_M d ε / 8) + algB_c d ε : ℕ) : ℝ) = 7 * (algB_M d ε : ℝ) := by
      exact_mod_cast htc
    linarith
  have hlhs_le : (lhs_nat : ℝ) ≤ 7 / 8 * (algB_M d ε : ℝ) + (d : ℝ) := by
    have hdh_r : (((d + 1) / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd_half
    have hadd : (lhs_nat : ℝ) =
        ((3 * (algB_M d ε / 8) + algB_c d ε : ℕ) : ℝ) + (((d + 1) / 2 : ℕ) : ℝ) :=
      Nat.cast_add _ _
    linarith
  have hreal : (lhs_nat : ℝ) * (q : ℝ) < ((q - e : ℕ) : ℝ) * (algB_M d ε : ℝ) := by
    rw [Nat.cast_sub heq_nat]
    have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have h1 : (lhs_nat : ℝ) * (q : ℝ) ≤ (7 / 8 * (algB_M d ε : ℝ) + (d : ℝ)) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hlhs_le (Nat.cast_nonneg q)
    nlinarith
  have hnat1 : lhs_nat * q < (q - e) * algB_M d ε := by exact_mod_cast hreal
  exact hnat1.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hSe q))

private lemma algB_step2_finrank_lt (d e : ℕ) {ε : ℝ} (hd : 0 < d) (hM : 128 ≤ algB_M d ε) :
    algB_M d ε * (3 * e + 5 * d * algB_M d ε + 1) <
      3 * (algB_M d ε / 8) * (e + 4 * d * algB_M d ε + 1) +
        (3 * (algB_M d ε / 8) + algB_c d ε + (d + 1) / 2) *
          (e + 4 * d * algB_M d ε + 2 * e + d * algB_M d ε + 1) := by
  have h8M := eight_dvd_algB_M d ε
  have h2c := two_mul_algB_c d ε
  set m := algB_M d ε / 8
  have hm_ge : 16 ≤ m := by omega
  have hM_eq : algB_M d ε = 8 * m := (Nat.mul_div_cancel' h8M).symm
  have hc_eq : algB_c d ε = 4 * m := by omega
  rw [hM_eq, hc_eq]
  have hdrop : (3 * m + 4 * m) * (e + 4 * d * (8 * m) + 2 * e + d * (8 * m) + 1) ≤
      (3 * m + 4 * m + (d + 1) / 2) * (e + 4 * d * (8 * m) + 2 * e + d * (8 * m) + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hcore : 8 * m * (3 * e + 5 * d * (8 * m) + 1) <
      3 * m * (e + 4 * d * (8 * m) + 1) +
        (3 * m + 4 * m) * (e + 4 * d * (8 * m) + 2 * e + d * (8 * m) + 1) := by
    have hmd : 16 ≤ m * d := by nlinarith
    nlinarith
  omega

end ParameterBounds

/-! ### Steps 1, 2, 3 and Theorem B -/

section TheoremBProof

private lemma fieldTracePoly_comp_zero {F : Type*} [Field F] {b : ℕ} :
    (fieldTracePoly F 2 b).comp (0 : F[X]) = 0 := by
  rw [fieldTracePoly_comp_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ zero_pow (pow_ne_zero i (by decide))

private lemma fieldTracePoly_comp_sub_char_two {F : Type*} [Field F] {b : ℕ}
    (hF : ringChar F = 2) (g₁ g₂ : F[X]) :
    (fieldTracePoly F 2 b).comp (g₁ - g₂) =
      (fieldTracePoly F 2 b).comp g₁ - (fieldTracePoly F 2 b).comp g₂ := by
  have hchar : CharP F 2 := hF ▸ ringChar.charP F
  have hcharP : CharP F[X] 2 := Polynomial.charP
  have hexp : ExpChar F[X] 2 := ExpChar.prime Nat.prime_two
  rw [fieldTracePoly_comp_eq_sum, fieldTracePoly_comp_eq_sum, fieldTracePoly_comp_eq_sum]
  have hsub1 : g₁ - g₂ = g₁ + g₂ := by rw [sub_eq_add_neg, CharTwo.neg_eq]
  have hsub2 : (∑ i ∈ Finset.range b, g₁ ^ (2 ^ i)) - ∑ i ∈ Finset.range b, g₂ ^ (2 ^ i) =
      ∑ i ∈ Finset.range b, (g₁ ^ (2 ^ i) + g₂ ^ (2 ^ i)) := by
    rw [sub_eq_add_neg, CharTwo.neg_eq, ← Finset.sum_add_distrib]
  rw [hsub1, hsub2]
  exact Finset.sum_congr rfl fun i _ ↦ add_pow_expChar_pow g₁ g₂ 2 i

private lemma exists_algBSolution_of_coeff_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {b d e : ℕ} {ε : ℝ} (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b)
    (hε : 0 < ε) (hd_odd : Odd d) (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_deg : g.natDegree ≤ d) (hg_coeff : g.coeff d ≠ 0)
    {r : F → F} (hr : (hammingDist r (fun α ↦ fieldTraceVal F 2 b (g.eval α)) : ℝ) ≤ e) :
    ∃ hstar ≤ 2 * e, ∃ E Fpoly U, IsAlgBSolution F d e ε r hstar E Fpoly U := by
  set q := Fintype.card F
  set M := algB_M d ε
  set c := algB_c d ε
  set Λ : F[X] := X ^ q - X
  have hq_pos : 0 < q := Fintype.card_pos
  have hd1 : 1 ≤ d := hd_odd.pos
  have h8e := eight_mul_e_lt_card hq_pos hε he
  have hq16384 := card_ge_16384 hq_pos hε hd1 hd_bound he
  obtain ⟨h8q, hb1⟩ := eight_dvd_card_of_ge hcard hq16384
  obtain ⟨hM128, -, -⟩ := algB_M_bounds hq_pos hε hd1 he
  have h2c := two_mul_algB_c d ε
  have hc_pos : 1 ≤ c := by omega
  have hM_lt_q : M < q := algB_M_lt_card hq_pos hε hd1 hd_bound he
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ fieldTraceVal F 2 b (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hhq : 2 * e < q := by omega
  have hcount : S.card * M < (c + 1) * (2 * e + 1) := by
    have h1 : S.card * M ≤ e * (2 * c) := by rw [h2c]; exact Nat.mul_le_mul_right M hSe
    have h2 : e * (2 * c) = c * (2 * e) := by ring
    nlinarith
  obtain ⟨E₀_coeff, hE₀_deg, hE₀_ne0, hE₀_van⟩ :=
    exists_sum_mul_pow_vanishing_hasseDeriv hhq hcount
  set E₀ : F[X] := ∑ i ∈ Finset.range (c + 1), E₀_coeff i * Λ ^ i
  set i₀ := E₀.natDegree / q
  set hstar := E₀.natDegree % q
  have hE₀_deg_lt : E₀.natDegree < (c + 1) * q :=
    natDegree_baseLambda_sum_lt (Nat.succ_pos c) hhq hE₀_deg
  have hi₀_le : i₀ ≤ c := by
    by_contra hi₀_gt
    have h1 : (c + 1) * q ≤ i₀ * q := Nat.mul_le_mul_right q (by omega)
    have hdiv : i₀ * q ≤ E₀.natDegree := by rw [mul_comm]; exact Nat.mul_div_le _ _
    omega
  have hpdeg_E₀ : pdeg F E₀ ≤ 2 * e := by
    rw [pdeg_sum_mul_pow_eq_sup (c + 1) E₀_coeff (fun i hi ↦
      (hE₀_deg i (Finset.mem_range.mp hi)).trans_lt hhq)]
    exact Finset.sup_le fun i hi ↦ hE₀_deg i (Finset.mem_range.mp hi)
  have hhstar_le : hstar ≤ 2 * e := (natDegree_mod_card_le_pdeg F E₀).trans hpdeg_E₀
  have hE₀_coeff_tail : ∀ i, i₀ < i → i ≤ c → E₀_coeff i = 0 := by
    intro i hi₀ _
    have hlt_iq : E₀.natDegree < i * q := by
      have hdiv_mod := Nat.div_add_mod E₀.natDegree q
      have hrem := Nat.mod_lt E₀.natDegree hq_pos
      have hmul : (i₀ + 1) * q ≤ i * q := Nat.mul_le_mul_right q hi₀
      dsimp only [i₀] at hmul
      nlinarith
    have hbl := baseLambdaCoeff_eq_zero_of_natDegree_lt F i E₀ hlt_iq
    rw [baseLambdaCoeff_sum_mul_pow_eq (c + 1) E₀_coeff (fun j hj ↦
      (hE₀_deg j (Finset.mem_range.mp hj)).trans_lt hhq)] at hbl
    simpa [show i < c + 1 by omega] using hbl
  set s := c - i₀
  set E : F[X] := E₀ * Λ ^ s
  let E_coeff : ℕ → F[X] := fun j ↦ if s ≤ j ∧ j ≤ c then E₀_coeff (j - s) else 0
  have hE_eq_sum : E = ∑ j ∈ Finset.range (c + 1), E_coeff j * Λ ^ j := by
    have hE₀_trunc : E₀ = ∑ i ∈ Finset.range (i₀ + 1), E₀_coeff i * Λ ^ i := by
      dsimp only [E₀]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : i₀ + 1 ≤ c + 1))]
      intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      rw [hE₀_coeff_tail i (by omega) (by omega), zero_mul]
    have hshift : E = ∑ i ∈ Finset.range (i₀ + 1), E₀_coeff i * Λ ^ (i + s) := by
      dsimp only [E]
      rw [hE₀_trunc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, ← pow_add]
    have hsum_ico : ∑ j ∈ Finset.Ico s (c + 1), E_coeff j * Λ ^ j =
        ∑ i ∈ Finset.range (i₀ + 1), E₀_coeff i * Λ ^ (i + s) := by
      refine Finset.sum_bij (fun j _ ↦ j - s) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ _ ↦ ?_)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · rw [Finset.mem_range] at hi
        exact ⟨i + s, Finset.mem_Ico.mpr ⟨Nat.le_add_left s i, by omega⟩, Nat.add_sub_cancel i s⟩
      · rw [Finset.mem_Ico] at hj
        dsimp only [E_coeff]
        split_ifs
        · rw [Nat.sub_add_cancel hj.1]
        · exfalso; omega
    have hsplit : ∑ j ∈ Finset.range (c + 1), E_coeff j * Λ ^ j =
        ∑ j ∈ Finset.range s, E_coeff j * Λ ^ j +
          ∑ j ∈ Finset.Ico s (c + 1), E_coeff j * Λ ^ j :=
      (Finset.sum_range_add_sum_Ico _ ((Nat.sub_le c i₀).trans (Nat.le_succ c))).symm
    have hzero_head : ∑ j ∈ Finset.range s, E_coeff j * Λ ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hnot : ¬ (s ≤ j ∧ j ≤ c) := fun h ↦ absurd h.1 (not_le_of_gt hj)
        simp [E_coeff, hnot]
    rw [hsplit, hzero_head, zero_add, hsum_ico, hshift]
  have hE_coeff_deg : ∀ j ≤ c, (E_coeff j).natDegree ≤ 2 * e := by
    intro j hj
    dsimp only [E_coeff]
    split_ifs
    · exact hE₀_deg (j - s) ((Nat.sub_le j s).trans_lt (Nat.lt_succ_of_le hj))
    · simp
  have hE_deg : E.natDegree = c * q + hstar := by
    have hΛs_mon : (Λ ^ s).Monic := (monic_X_pow_card_sub_X F).pow s
    rw [natDegree_mul hE₀_ne0 hΛs_mon.ne_zero, natDegree_pow, natDegree_X_pow_card_sub_X]
    have hE₀_mod := (Nat.div_add_mod E₀.natDegree q).symm
    calc E₀.natDegree + s * q
        = (q * i₀ + hstar) + (c - i₀) * q := by rw [← hE₀_mod]
      _ = c * q + hstar := by
        rw [mul_comm q i₀, add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le hi₀_le]
  have hE_van : ∀ α ∈ S, ∀ l < M, (hasseDeriv l E).eval α = 0 := by
    intro α hα l hl
    dsimp only [E]
    rw [hasseDeriv_mul, eval_finsetSum]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [eval_mul, hE₀_van α hα ij.1 (by omega), zero_mul]
  set G : F[X] := (fieldTracePoly F 2 b).comp g
  have hg_eq_d : g.natDegree = d := le_antisymm hg_deg (le_natDegree_of_ne_zero hg_coeff)
  have hG_deg_lc := natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := 2) (by decide)
    hb1 (by omega : 1 ≤ g.natDegree)
  have hpow_half : 2 ^ (b - 1) = q / 2 := by
    have hq_eq : q = 2 * 2 ^ (b - 1) := by rw [hcard, ← pow_succ', Nat.sub_add_cancel hb1]
    omega
  have hG_deg : G.natDegree = d * (q / 2) := by rw [hG_deg_lc.1, hg_eq_d, hpow_half]
  have hE_ne0 : E ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [hE_deg]
    exact Nat.add_pos_left (Nat.mul_pos hc_pos hq_pos) hstar
  have hG_ne0 : G ≠ 0 := by
    intro h0
    have hlc := hG_deg_lc.2
    change G.leadingCoeff = g.leadingCoeff ^ 2 ^ (b - 1) at hlc
    rw [h0, leadingCoeff_zero, eq_comm, pow_eq_zero_iff (pow_ne_zero _ (by decide))] at hlc
    exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree))) hlc
  set Fpoly : F[X] := E * G
  have hF_deg : Fpoly.natDegree = d * (q / 2) + c * q + hstar := by
    rw [natDegree_mul hE_ne0 hG_ne0, hE_deg, hG_deg]; ring
  let V : ℕ → F[X] := fun l ↦
    ∑ l₁ ∈ Finset.range l, extBaseLambdaSubPoly (c + 1) l₁ E_coeff * hasseDeriv (l - l₁) G
  have hchar : CharP F 2 := hF ▸ ringChar.charP F
  have h2prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hV_deg : ∀ l < M, (V l).natDegree ≤ algB_u d e ε := by
    intro l hl
    rw [algB_u_def]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
    rw [Finset.mem_range] at hl₁
    dsimp only [Function.comp_def]
    refine (natDegree_mul_le).trans (add_le_add
      (natDegree_extBaseLambdaSubPoly_le (fun i hi ↦ hE_coeff_deg i (by omega))) ?_)
    exact (natDegree_hasseDeriv_comp_fieldTracePoly_le (F := F) (p := 2) b hg_deg
      (by omega : 1 ≤ l - l₁)).trans (Nat.mul_le_mul_left d (by omega))
  have hV_eval : ∀ α : F, ∀ l < M,
      (hasseDeriv l Fpoly).eval α = r α * (hasseDeriv l E).eval α + (V l).eval α := by
    intro α l hl
    have hev_EG : (hasseDeriv l Fpoly).eval α =
        (hasseDeriv l E).eval α * fieldTraceVal F 2 b (g.eval α) + (V l).eval α := by
      dsimp only [Fpoly]
      rw [eval_hasseDeriv_mul_range, Finset.sum_range_succ, Nat.sub_self, hasseDeriv_zero']
      have hGα : G.eval α = fieldTraceVal F 2 b (g.eval α) := by
        dsimp only [G]; rw [eval_comp, eval_fieldTracePoly]
      rw [hGα, add_comm ((hasseDeriv l E).eval α * _)]
      congr 1
      dsimp only [V]
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
      rw [Finset.mem_range] at hl₁
      rw [eval_mul,
        eval_hasseDeriv_eq_extBaseLambdaSubPoly (hl₁.trans (hl.trans hM_lt_q)) hE_eq_sum]
    by_cases hαS : α ∈ S
    · have hE0 : (hasseDeriv l E).eval α = 0 := hE_van α hαS l hl
      have hV0 : (V l).eval α = 0 := by
        dsimp only [V]
        rw [eval_finsetSum]
        refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
        rw [Finset.mem_range] at hl₁
        rw [eval_mul, ← eval_hasseDeriv_eq_extBaseLambdaSubPoly
          (hl₁.trans (hl.trans hM_lt_q)) hE_eq_sum, hE_van α hαS l₁ (hl₁.trans hl), zero_mul]
      rw [hev_EG, hE0, hV0, zero_mul, mul_zero, add_zero]
    · have hrα : r α = fieldTraceVal F 2 b (g.eval α) := by simpa [S] using hαS
      rw [hev_EG, hrα, mul_comm (fieldTraceVal F 2 b (g.eval α))]
  exact ⟨hstar, hhstar_le, E, Fpoly, V, hF_deg, ⟨E_coeff, hE_coeff_deg, hE_eq_sum⟩, hE_deg,
    hV_deg, hV_eval⟩

private lemma exists_algB_relation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b d e : ℕ} {ε : ℝ} (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b)
    (hε : 0 < ε) (hd_odd : Odd d) (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ fieldTraceVal F 2 b (g.eval α)) : ℝ) ≤ e)
    {hstar : ℕ} (hhstar : hstar ≤ 2 * e) {E Fpoly : F[X]} {U : ℕ → F[X]}
    (hsol : IsAlgBSolution F d e ε r hstar E Fpoly U) :
    ∃ A B : F[X], A ≠ 0 ∧
      pdeg F A ≤ e + 4 * d * algB_M d ε ∧
      pdeg F B ≤ 3 * e + 5 * d * algB_M d ε ∧
      A * (Fpoly - E * (fieldTracePoly F 2 b).comp g) = B := by
  set q := Fintype.card F
  set M := algB_M d ε
  set c := algB_c d ε
  have hq_pos : 0 < q := Fintype.card_pos
  have hd1 : 1 ≤ d := hd_odd.pos
  have h8e := eight_mul_e_lt_card hq_pos hε he
  have hq16384 := card_ge_16384 hq_pos hε hd1 hd_bound he
  obtain ⟨h8q, hb1⟩ := eight_dvd_card_of_ge hcard hq16384
  obtain ⟨hM128, -, -⟩ := algB_M_bounds hq_pos hε hd1 he
  have h8M := eight_dvd_algB_M d ε
  have h2c := two_mul_algB_c d ε
  have hM_lt_q : M < q := algB_M_lt_card hq_pos hε hd1 hd_bound he
  obtain ⟨E_coeff, hE_coeff_deg, hE_sum⟩ := hsol.exists_baseLambda
  set t := 3 * (M / 8)
  set k := e + 4 * d * M
  set tB := t + c + (d + 1) / 2
  set kB := 3 * e + 5 * d * M
  have hkB_def : kB = k + (2 * e + d * M) := by dsimp only [kB, k]; ring
  obtain ⟨hk_lt8, hkB_lt8⟩ := algB_k_lt hq_pos hε hd1 hd_bound he
  have hk_lt_q : k < q := by
    change 8 * (e + 4 * d * algB_M d ε) < q at hk_lt8
    dsimp only [k, M]
    omega
  have hkB_lt_q : kB < q := by
    change 8 * (e + 4 * d * algB_M d ε + 2 * e + d * algB_M d ε) < 3 * q at hkB_lt8
    have hsum : e + 4 * d * algB_M d ε + 2 * e + d * algB_M d ε = kB := by
      dsimp only [kB, M]; ring
    rw [hsum] at hkB_lt8
    omega
  have hchar : CharP F 2 := hF ▸ ringChar.charP F
  have h2prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set G : F[X] := (fieldTracePoly F 2 b).comp g
  let W_poly : ℕ → F[X] := fun l ↦
    U l - ∑ l₁ ∈ Finset.range l, extBaseLambdaSubPoly (c + 1) l₁ E_coeff * hasseDeriv (l - l₁) G
  have hW_deg : ∀ l < M, (W_poly l).natDegree ≤ 2 * e + d * M := by
    intro l hl
    refine (natDegree_sub_le _ _).trans (max_le ((hsol.natDegree_U l hl).trans (by
      rw [algB_u_def])) ?_)
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
    rw [Finset.mem_range] at hl₁
    dsimp only [Function.comp_def]
    refine (natDegree_mul_le).trans (add_le_add
      (natDegree_extBaseLambdaSubPoly_le (fun i hi ↦ hE_coeff_deg i (by omega))) ?_)
    exact (natDegree_hasseDeriv_comp_fieldTracePoly_le (F := F) (p := 2) b hg_deg
      (by omega : 1 ≤ l - l₁)).trans (Nat.mul_le_mul_left d (by omega))
  let T : ((Fin t → Fin (k + 1) → F) × (Fin tB → Fin (kB + 1) → F)) →ₗ[F]
      (Fin M × Fin (kB + 1) → F) :=
    { toFun := fun uw p ↦
        (∑ l₁ ∈ Finset.range ((p.1 : ℕ) + 1),
          extSubCoeffPolyLM F t k l₁ uw.1 * W_poly (p.1 - l₁) -
          extSubCoeffPolyLM F tB kB p.1 uw.2).coeff (p.2 : ℕ)
      map_add' := fun uw₁ uw₂ ↦ by
        ext p
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib,
          coeff_sub, coeff_add, Pi.add_apply]
        ring
      map_smul' := fun a uw ↦ by
        ext p
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_C_mul,
          mul_assoc, ← Finset.mul_sum, ← mul_sub, coeff_C_mul, Pi.smul_apply, smul_eq_mul] }
  have hfin_lt : Module.finrank F (Fin M × Fin (kB + 1) → F) <
      Module.finrank F ((Fin t → Fin (k + 1) → F) × (Fin tB → Fin (kB + 1) → F)) := by
    refine finrank_prod_fin_eq t k tB kB M kB ?_
    have hbase := algB_step2_finrank_lt d e hd1 hM128
    rw [show e + 4 * d * algB_M d ε + 2 * e + d * algB_M d ε + 1 =
      3 * e + 5 * d * algB_M d ε + 1 by ring] at hbase
    dsimp only [t, tB, c, k, kB, M]; exact hbase
  obtain ⟨⟨u, w⟩, huw0, hTuw0⟩ := exists_ne_zero_ker_of_finrank_lt T hfin_lt
  set A := extCoeffPolyLM F t k u
  set B := extCoeffPolyLM F tB kB w
  have hpoly_eq : ∀ l < M, ∑ l₁ ∈ Finset.range (l + 1),
      extSubCoeffPolyLM F t k l₁ u * W_poly (l - l₁) = extSubCoeffPolyLM F tB kB l w := by
    intro l hl
    set D : F[X] := ∑ l₁ ∈ Finset.range (l + 1),
      extSubCoeffPolyLM F t k l₁ u * W_poly (l - l₁) - extSubCoeffPolyLM F tB kB l w
    have hD_deg : D.natDegree ≤ kB := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_extSubCoeffPolyLM_le tB kB l w))
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
      rw [Finset.mem_range] at hl₁
      refine (natDegree_mul_le).trans ?_
      have h1 := natDegree_extSubCoeffPolyLM_le t k l₁ u
      have h2 := hW_deg (l - l₁) (by omega)
      omega
    apply sub_eq_zero.mp
    change D = 0
    ext j
    rw [coeff_zero]
    by_cases hj : j < kB + 1
    · exact congrFun hTuw0 (⟨l, hl⟩, ⟨j, hj⟩)
    · exact coeff_eq_zero_of_natDegree_lt (hD_deg.trans_lt (by omega))
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ fieldTraceVal F 2 b (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hvan : ∀ α ∈ Finset.univ \ S, ∀ l < M,
      (hasseDeriv l (A * (Fpoly - E * G) - B)).eval α = 0 := by
    intro α hα l hl
    have hαS : α ∉ S := (Finset.mem_sdiff.mp hα).2
    have hrα : r α = fieldTraceVal F 2 b (g.eval α) := by simpa [S] using hαS
    have hFEG : ∀ l₂ < M, (hasseDeriv l₂ (Fpoly - E * G)).eval α = (W_poly l₂).eval α := by
      intro l₂ hl₂
      rw [map_sub, eval_sub, hsol.eval_eq α l₂ hl₂]
      have hEG : (hasseDeriv l₂ (E * G)).eval α = (hasseDeriv l₂ E).eval α * G.eval α +
          ∑ l₁ ∈ Finset.range l₂,
            (extBaseLambdaSubPoly (c + 1) l₁ E_coeff).eval α *
              (hasseDeriv (l₂ - l₁) G).eval α := by
        rw [eval_hasseDeriv_mul_range, Finset.sum_range_succ, Nat.sub_self, hasseDeriv_zero',
          add_comm]
        congr 1
        refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
        rw [Finset.mem_range] at hl₁
        rw [eval_hasseDeriv_eq_extBaseLambdaSubPoly (hl₁.trans (hl₂.trans hM_lt_q)) hE_sum]
      have hGα : G.eval α = fieldTraceVal F 2 b (g.eval α) := by
        dsimp only [G]; rw [eval_comp, eval_fieldTracePoly]
      rw [hEG, hrα, hGα]
      dsimp only [W_poly]
      rw [eval_sub, eval_finsetSum]
      simp only [eval_mul]
      ring
    rw [map_sub, eval_sub]
    have hsum : (hasseDeriv l (A * (Fpoly - E * G))).eval α = (hasseDeriv l B).eval α := by
      calc (hasseDeriv l (A * (Fpoly - E * G))).eval α
          = ∑ l₁ ∈ Finset.range (l + 1),
              (hasseDeriv l₁ A).eval α * (hasseDeriv (l - l₁) (Fpoly - E * G)).eval α :=
            eval_hasseDeriv_mul_range l A (Fpoly - E * G) α
        _ = ∑ l₁ ∈ Finset.range (l + 1),
              (extSubCoeffPolyLM F t k l₁ u).eval α * (W_poly (l - l₁)).eval α := by
            refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
            rw [Finset.mem_range] at hl₁
            rw [eval_hasseDeriv_extCoeffPolyLM (by omega) u α, hFEG (l - l₁) (by omega)]
        _ = (∑ l₁ ∈ Finset.range (l + 1),
              extSubCoeffPolyLM F t k l₁ u * W_poly (l - l₁)).eval α := by
            simp only [eval_finsetSum, eval_mul]
        _ = (extSubCoeffPolyLM F tB kB l w).eval α := by rw [hpoly_eq l hl]
        _ = (hasseDeriv l B).eval α := (eval_hasseDeriv_extCoeffPolyLM (hl.trans hM_lt_q) w α).symm
    rw [hsum, sub_self]
  obtain ⟨hA_deg_lt, hpdegA, -, hA_inj⟩ := extCoeffPolyLM_props (by omega : 0 < t) hk_lt_q u
  obtain ⟨hB_deg_lt, hpdegB, -, hB_inj⟩ := extCoeffPolyLM_props (by omega : 0 < tB) hkB_lt_q w
  have hG_deg_le : G.natDegree ≤ d * (q / 2) := by
    by_cases hg0 : g.natDegree = 0
    · have hG0 : G.natDegree = 0 := by
        dsimp only [G]
        rw [eq_C_of_natDegree_eq_zero hg0, comp_C, natDegree_C]
      rw [hG0]
      exact Nat.zero_le _
    · have h1 := natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := 2) (by decide)
        hb1 (Nat.pos_of_ne_zero hg0)
      have hpow_half : 2 ^ (b - 1) = q / 2 := by
        have hq_eq : q = 2 * 2 ^ (b - 1) := by rw [hcard, ← pow_succ', Nat.sub_add_cancel hb1]
        omega
      rw [h1.1, hpow_half]
      exact Nat.mul_le_mul_right _ hg_deg
  have hFEG_deg_le : (Fpoly - E * G).natDegree ≤ c * q + d * (q / 2) + 2 * e := by
    have hF_eq : Fpoly.natDegree = d * (q / 2) + c * q + hstar := hsol.natDegree_Fpoly
    have hE_eq : E.natDegree = c * q + hstar := hsol.natDegree_E
    refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
    refine (natDegree_mul_le).trans ?_
    omega
  have hAFEG_deg_lt : (A * (Fpoly - E * G)).natDegree < tB * q := by
    refine (natDegree_mul_le).trans_lt ?_
    have h2q : 2 ∣ q := dvd_trans (by decide : 2 ∣ 8) h8q
    have hd_split : d * (q / 2) = (d / 2) * q + q / 2 := by
      rcases hd_odd with ⟨kd, hkd⟩
      have hq_eq : q = 2 * (q / 2) := (Nat.mul_div_cancel' h2q).symm
      have hd_div : d / 2 = kd := by omega
      calc d * (q / 2) = (2 * kd + 1) * (q / 2) := by rw [hkd]
        _ = kd * (2 * (q / 2)) + q / 2 := by ring
        _ = (d / 2) * q + q / 2 := by rw [← hq_eq, hd_div]
    have hdtB : d / 2 + 1 = (d + 1) / 2 := by
      rcases hd_odd with ⟨kd, hkd⟩; omega
    have hrem_lt : q / 2 + 2 * e < q := by omega
    have htB_eq : tB = t + c + d / 2 + 1 := by omega
    have hA_lt_tq : A.natDegree < t * q := hA_deg_lt
    rw [htB_eq, Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
    calc A.natDegree + (Fpoly - E * G).natDegree
        < t * q + (c * q + d * (q / 2) + 2 * e) := Nat.add_lt_add_of_lt_of_le hA_lt_tq hFEG_deg_le
      _ = t * q + c * q + (d / 2) * q + (q / 2 + 2 * e) := by rw [hd_split]; ring
      _ < t * q + c * q + d / 2 * q + q := by omega
  have hdiff_deg_lt : (A * (Fpoly - E * G) - B).natDegree < (Finset.univ \ S).card * M := by
    have hdiff_tB : (A * (Fpoly - E * G) - B).natDegree < tB * q :=
      (natDegree_sub_le _ _).trans_lt (max_lt hAFEG_deg_lt hB_deg_lt)
    have hcard_sdiff : (Finset.univ \ S).card = q - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
    rw [hcard_sdiff]
    exact hdiff_tB.trans (algB_step2_deg_lt_roots hq_pos hε hd_odd he hSe)
  have hAB_eq : A * (Fpoly - E * G) = B :=
    sub_eq_zero.mp (eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt hvan hdiff_deg_lt)
  have hA_ne0 : A ≠ 0 := by
    intro hA0
    have hB0 : B = 0 := by rw [← hAB_eq, hA0, zero_mul]
    exact huw0 (Prod.ext (hA_inj hA0) (hB_inj hB0))
  exact ⟨A, B, hA_ne0, hpdegA, hpdegB, hAB_eq⟩

private lemma algB_degree_mod_contradiction {F : Type*} [Field F] [Fintype F]
    {b d e : ℕ} {ε : ℝ} (hcard : Fintype.card F = 2 ^ b) (hε : 0 < ε) (hd_odd : Odd d)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {A B P Fpoly : F[X]} (hA0 : A ≠ 0)
    (hpdegA : pdeg F A ≤ e + 4 * d * algB_M d ε)
    (hpdegB : pdeg F B ≤ 3 * e + 5 * d * algB_M d ε)
    (hAB : A * P = B) (hPF : P.natDegree = Fpoly.natDegree)
    {hstar : ℕ} (hhstar : hstar ≤ 2 * e)
    (hFdeg : Fpoly.natDegree =
      d * (Fintype.card F / 2) + algB_c d ε * Fintype.card F + hstar) :
    False := by
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hd1 : 1 ≤ d := hd_odd.pos
  have h8e := eight_mul_e_lt_card hq_pos hε he
  have hq16384 := card_ge_16384 hq_pos hε hd1 hd_bound he
  obtain ⟨h8q, -⟩ := eight_dvd_card_of_ge hcard hq16384
  obtain ⟨hk1, hk2⟩ := algB_k_lt hq_pos hε hd1 hd_bound he
  have h2q : 2 ∣ q := dvd_trans (by decide : 2 ∣ 8) h8q
  have hF_mod : Fpoly.natDegree % q = q / 2 + hstar := by
    rcases hd_odd with ⟨kd, hkd⟩
    have hq_eq : q = 2 * (q / 2) := (Nat.mul_div_cancel' h2q).symm
    have hF_split : Fpoly.natDegree = (kd + algB_c d ε) * q + (q / 2 + hstar) := by
      rw [hFdeg, hkd]; nlinarith
    have hrem : q / 2 + hstar < q := by omega
    rw [hF_split, mul_comm (kd + algB_c d ε) q, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have hP0 : P ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [hPF, hFdeg]
    have h1 : 0 < d * (q / 2) := Nat.mul_pos hd1 (by omega)
    omega
  have hB_deg : B.natDegree = A.natDegree + Fpoly.natDegree := by
    rw [← hAB, natDegree_mul hA0 hP0, hPF]
  set dm := d * algB_M d ε
  have hA_mod : A.natDegree % q ≤ e + 4 * dm := by
    have := (natDegree_mod_card_le_pdeg F A).trans hpdegA
    dsimp only [dm]; linarith
  have hB_mod : B.natDegree % q ≤ 3 * e + 5 * dm := by
    have := (natDegree_mod_card_le_pdeg F B).trans hpdegB
    dsimp only [dm]; linarith
  have hk1' : 8 * (e + 4 * dm) < q := by dsimp only [dm]; linarith
  have hk2' : 8 * (e + 4 * dm + 2 * e + dm) < 3 * q := by dsimp only [dm]; linarith
  have hq8 : q = 8 * (q / 8) := (Nat.mul_div_cancel' h8q).symm
  have hsum_rem : A.natDegree % q + Fpoly.natDegree % q < q := by omega
  have hB_mod_eq : B.natDegree % q = A.natDegree % q + Fpoly.natDegree % q := by
    have hdivA := Nat.div_add_mod A.natDegree q
    have hdivF := Nat.div_add_mod Fpoly.natDegree q
    have hsplit : B.natDegree = q * (A.natDegree / q + Fpoly.natDegree / q) +
        (A.natDegree % q + Fpoly.natDegree % q) := by
      rw [hB_deg]; nlinarith
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_rem]
  omega

/-- **Top-monomial recovery**: over a finite field `F` of characteristic `2` and cardinality
`2 ^ b`, if `d` is odd with `d ≤ ε / 16 * √q`, `e ≤ (1 / 8 - ε) * q`, and `g` is a polynomial of
degree at most `d` whose trace evaluation is within Hamming distance `e` of `r`, then
`algB F d e ε r = C (g.coeff d) * X ^ d`. -/
theorem algB_eq_monomial {F : Type*} [Field F] [Fintype F] [DecidableEq F] {b d e : ℕ}
    {ε : ℝ} (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b) (hε : 0 < ε) (hd_odd : Odd d)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_deg : g.natDegree ≤ d) {r : F → F}
    (hr : (hammingDist r (fun α ↦ fieldTraceVal F 2 b (g.eval α)) : ℝ) ≤ e) :
    algB F d e ε r = C (g.coeff d) * X ^ d := by
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hd1 : 1 ≤ d := hd_odd.pos
  have hq16384 := card_ge_16384 hq_pos hε hd1 hd_bound he
  obtain ⟨h8q, hb1⟩ := eight_dvd_card_of_ge hcard hq16384
  obtain ⟨hM128, -, -⟩ := algB_M_bounds hq_pos hε hd1 he
  have h2c := two_mul_algB_c d ε
  have hc_pos : 1 ≤ algB_c d ε := by omega
  have h2q : 2 ∣ q := dvd_trans (by decide : 2 ∣ 8) h8q
  have hpow_half : 2 ^ (b - 1) = q / 2 := by
    have hq_eq : q = 2 * 2 ^ (b - 1) := by rw [hcard, ← pow_succ', Nat.sub_add_cancel hb1]
    omega
  set G : F[X] := (fieldTracePoly F 2 b).comp g
  by_cases hcoeff : g.coeff d = 0
  · rw [hcoeff, map_zero, zero_mul, algB_def, dite_eq_right]
    intro hex
    exfalso
    rcases hex with ⟨hstar, hhstar, E, Fpoly, U, hsol⟩
    obtain ⟨A, B, hA0, hpdegA, hpdegB, hAB⟩ :=
      exists_algB_relation hF hcard hε hd_odd hd_bound he hg_deg hr hhstar hsol
    have hG_deg_lt : G.natDegree < d * (q / 2) := by
      by_cases hg0 : g.natDegree = 0
      · have hG0 : G.natDegree = 0 := by
          dsimp only [G]
          rw [eq_C_of_natDegree_eq_zero hg0, comp_C, natDegree_C]
        rw [hG0]
        exact Nat.mul_pos hd1 (by omega)
      · have hg_lt : g.natDegree < d := by
          refine lt_of_le_of_ne hg_deg ?_
          intro heq
          have hlc : g.coeff g.natDegree ≠ 0 :=
            leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg0))
          rw [heq, hcoeff] at hlc
          exact hlc rfl
        have h1 := natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := 2) (by decide)
          hb1 (Nat.pos_of_ne_zero hg0)
        rw [h1.1, hpow_half]
        exact Nat.mul_lt_mul_of_pos_right hg_lt (by omega)
    have hEG_deg_lt : (E * G).natDegree < Fpoly.natDegree := by
      have hmul : (E * G).natDegree ≤ E.natDegree + G.natDegree := natDegree_mul_le
      have hE_eq := hsol.natDegree_E
      have hF_eq := hsol.natDegree_Fpoly
      rw [hF_eq]
      change (E * G).natDegree < d * (q / 2) + algB_c d ε * q + hstar
      change E.natDegree = algB_c d ε * q + hstar at hE_eq
      omega
    have hPF : (Fpoly - E * G).natDegree = Fpoly.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt hEG_deg_lt
    exact algB_degree_mod_contradiction hcard hε hd_odd hd_bound he hA0 hpdegA hpdegB hAB hPF
      hhstar hsol.natDegree_Fpoly
  · have hexists := exists_algBSolution_of_coeff_ne_zero hF hcard hε hd_odd hd_bound he hg_deg
      hcoeff hr
    rw [algB_def, dite_eq_left hexists]
    set hstar := hexists.choose
    set hhstar : hstar ≤ 2 * e := hexists.choose_spec.1
    set E := hexists.choose_spec.2.choose
    set Fpoly := hexists.choose_spec.2.choose_spec.choose
    set U := hexists.choose_spec.2.choose_spec.choose_spec.choose
    have hsol : IsAlgBSolution F d e ε r hstar E Fpoly U :=
      hexists.choose_spec.2.choose_spec.choose_spec.choose_spec
    obtain ⟨A, B, hA0, hpdegA, hpdegB, hAB⟩ :=
      exists_algB_relation hF hcard hε hd_odd hd_bound he hg_deg hr hhstar hsol
    have hg_eq_d : g.natDegree = d := le_antisymm hg_deg (le_natDegree_of_ne_zero hcoeff)
    have hG_deg_lc := natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := 2) (by decide)
      hb1 (by omega : 1 ≤ g.natDegree)
    have hG_deg : G.natDegree = d * (q / 2) := by rw [hG_deg_lc.1, hg_eq_d, hpow_half]
    have hE_ne0 : E ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      rw [hsol.natDegree_E]
      exact Nat.add_pos_left (Nat.mul_pos hc_pos hq_pos) _
    have hG_ne0 : G ≠ 0 := by
      intro h0
      have hlc := hG_deg_lc.2
      change G.leadingCoeff = g.leadingCoeff ^ 2 ^ (b - 1) at hlc
      rw [h0, leadingCoeff_zero, eq_comm, pow_eq_zero_iff (pow_ne_zero _ (by decide))] at hlc
      exact hcoeff (by rwa [← hg_eq_d])
    have hEG_deg : (E * G).natDegree = Fpoly.natDegree := by
      rw [natDegree_mul hE_ne0 hG_ne0, hsol.natDegree_E, hG_deg, hsol.natDegree_Fpoly]; ring
    have hdiff_ne : (Fpoly - E * G).natDegree ≠ Fpoly.natDegree := by
      intro hPF
      exact algB_degree_mod_contradiction hcard hε hd_odd hd_bound he hA0 hpdegA hpdegB hAB hPF
        hhstar hsol.natDegree_Fpoly
    have hdiff_lt : (Fpoly - E * G).natDegree < Fpoly.natDegree :=
      lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le le_rfl hEG_deg.le)) hdiff_ne
    have hcoeff_diff : (Fpoly - E * G).coeff Fpoly.natDegree = 0 :=
      coeff_eq_zero_of_natDegree_lt hdiff_lt
    rw [coeff_sub, sub_eq_zero] at hcoeff_diff
    have hlc_eq : Fpoly.leadingCoeff = E.leadingCoeff * G.leadingCoeff := by
      change Fpoly.coeff Fpoly.natDegree = E.leadingCoeff * G.leadingCoeff
      rw [hcoeff_diff, ← hEG_deg]
      exact leadingCoeff_mul E G
    have hElc : E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hE_ne0
    have hdiv_lc : Fpoly.leadingCoeff / E.leadingCoeff = G.leadingCoeff := by
      rw [hlc_eq, mul_div_cancel_left₀ _ hElc]
    have hsq_lc : (Fpoly.leadingCoeff / E.leadingCoeff) ^ 2 = g.coeff d := by
      rw [hdiv_lc, hG_deg_lc.2, show g.leadingCoeff = g.coeff d by rw [leadingCoeff, hg_eq_d],
        hpow_half, ← pow_mul, Nat.div_mul_cancel h2q, FiniteField.pow_card]
    dsimp only
    rw [hsq_lc]

end TheoremBProof

/-! ### Theorem C, Uniqueness Remark, and Section 1 Corollaries -/

section TheoremCAndCorollaries

/-- **Correctness of Algorithm C**: over a finite field `F` of characteristic `2` and cardinality
`2 ^ b`, if `d` is odd with `d ≤ ε / 16 * √q`, `e ≤ (1 / 8 - ε) * q`, and `g` is an odd
polynomial of degree at most `d` whose trace evaluation is within Hamming distance `e` of `r`, then
`algC F b d e ε r = g`. -/
theorem algC_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {b d e : ℕ} {ε : ℝ}
    (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b) (hε : 0 < ε) (hd_odd : Odd d)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_odd : g.IsOdd) (hg_deg : g.natDegree ≤ d) {r : F → F}
    (hr : (hammingDist r (fun α ↦ fieldTraceVal F 2 b (g.eval α)) : ℝ) ≤ e) :
    algC F b d e ε r = g := by
  suffices hmain : ∀ d : ℕ, Odd d → (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F) →
      ∀ g : F[X], g.IsOdd → g.natDegree ≤ d → ∀ r : F → F,
        (hammingDist r (fun α ↦ fieldTraceVal F 2 b (g.eval α)) : ℝ) ≤ e →
        algC F b d e ε r = g from
    hmain d hd_odd hd_bound g hg_odd hg_deg r hr
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd_odd hd_bound g hg_odd hg_deg r hr
    rcases d with _ | _ | k
    · exact (Nat.not_odd_zero hd_odd).elim
    · rw [algC_one]
      have hB := algB_eq_monomial hF hcard hε hd_odd hd_bound he hg_deg hr
      rw [hB]
      ext n
      rcases n with _ | _ | m
      · simp [hg_odd.coeff_zero_eq_zero]
      · simp
      · simp [coeff_eq_zero_of_natDegree_lt (hg_deg.trans_lt (by omega : 1 < m + 2))]
    · have hk_odd : Odd k := by obtain ⟨m, hm⟩ := hd_odd; exact ⟨m - 1, by omega⟩
      have hk_bound : (k : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F) := by
        have hk_le : (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 2)
        exact hk_le.trans hd_bound
      have hmon : algB F (k + 2) e ε r = C (g.coeff (k + 2)) * X ^ (k + 2) :=
        algB_eq_monomial hF hcard hε hd_odd hd_bound he hg_deg hr
      set mon : F[X] := algB F (k + 2) e ε r
      have hmon_odd : mon.IsOdd := by
        rw [hmon, C_mul_X_pow_eq_monomial]
        exact isOdd_monomial_of_odd hd_odd _
      have hg'_odd : (g - mon).IsOdd := hg_odd.sub hmon_odd
      have hg'_deg : (g - mon).natDegree ≤ k := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        by_cases hn1 : n = k + 1
        · have hev : Even n := by obtain ⟨m, hm⟩ := hk_odd; exact ⟨m + 1, by omega⟩
          exact hg'_odd n hev
        · by_cases hn2 : n = k + 2
          · simp [hn2, hmon]
          · have hg_c0 : g.coeff n = 0 :=
              coeff_eq_zero_of_natDegree_lt (hg_deg.trans_lt (by omega))
            have hmon_c0 : mon.coeff n = 0 := by
              rw [hmon, coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
            rw [coeff_sub, hg_c0, hmon_c0, sub_zero]
      have hchar : CharP F 2 := hF ▸ ringChar.charP F
      have htrace_sub : (fun α ↦ fieldTraceVal F 2 b ((g - mon).eval α)) =
          (fun α ↦ fieldTraceVal F 2 b (g.eval α) - fieldTraceVal F 2 b (mon.eval α)) := by
        ext α
        rw [eval_sub, sub_eq_add_neg, CharTwo.neg_eq,
          fieldTraceVal_add_of_ringChar hF b (g.eval α) (mon.eval α),
          sub_eq_add_neg, CharTwo.neg_eq]
      have hr' : (hammingDist (fun α ↦ r α - fieldTraceVal F 2 b (mon.eval α))
          (fun α ↦ fieldTraceVal F 2 b ((g - mon).eval α)) : ℝ) ≤ e := by
        rw [htrace_sub]
        have hdist : hammingDist (fun α ↦ r α - fieldTraceVal F 2 b (mon.eval α))
            (fun α ↦ fieldTraceVal F 2 b (g.eval α) - fieldTraceVal F 2 b (mon.eval α)) =
            hammingDist r (fun α ↦ fieldTraceVal F 2 b (g.eval α)) :=
          hammingDist_sub_right r (fun α ↦ fieldTraceVal F 2 b (g.eval α))
            (fun α ↦ fieldTraceVal F 2 b (mon.eval α))
        rwa [hdist]
      have hih := ih k (by omega) hk_odd hk_bound (g - mon) hg'_odd hg'_deg
        (fun α ↦ r α - fieldTraceVal F 2 b (mon.eval α)) hr'
      rw [algC_add_two]
      change mon + algC F b k e ε (fun α ↦ r α - fieldTraceVal F 2 b (mon.eval α)) = g
      rw [hih]
      ring

/-- **Uniqueness from polynomial relations**: over a finite field `F` of characteristic `2` and
cardinality `2 ^ b`, if odd polynomials `g₁, g₂` satisfy `A₁ * (Fpoly - E * TR(g₁)) = B₁` and
`A₂ * (Fpoly - E * TR(g₂)) = B₂` with `A₁, A₂, E ≠ 0`, `pdeg A₁, pdeg A₂ ≤ kA`, `pdeg E ≤ kE`,
`pdeg B₁, pdeg B₂ ≤ kB`, `2 * kA + kE < q / 2`, and `kA + kB < q / 2`, then `g₁ = g₂`. -/
theorem eq_of_algB_relation {F : Type*} [Field F] [Fintype F] {b kA kE kB : ℕ}
    (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b)
    {A₁ A₂ B₁ B₂ E Fpoly g₁ g₂ : F[X]}
    (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) (hE : E ≠ 0)
    (hg₁ : g₁.IsOdd) (hg₂ : g₂.IsOdd)
    (hrel₁ : A₁ * (Fpoly - E * (fieldTracePoly F 2 b).comp g₁) = B₁)
    (hrel₂ : A₂ * (Fpoly - E * (fieldTracePoly F 2 b).comp g₂) = B₂)
    (hpdegA₁ : pdeg F A₁ ≤ kA) (hpdegA₂ : pdeg F A₂ ≤ kA)
    (hpdegE : pdeg F E ≤ kE)
    (hpdegB₁ : pdeg F B₁ ≤ kB) (hpdegB₂ : pdeg F B₂ ≤ kB)
    (hkAE : 2 * kA + kE < Fintype.card F / 2)
    (hkAB : kA + kB < Fintype.card F / 2) :
    g₁ = g₂ := by
  by_contra hne
  set q := Fintype.card F
  have h1q : 1 < q := Fintype.one_lt_card
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hb_eq : b = 0 := by omega
    rw [hcard, hb_eq, pow_zero] at h1q
    exact Nat.lt_irrefl 1 h1q
  have h2q : 2 ∣ q := by
    rw [hcard, show b = 1 + (b - 1) by omega, pow_add, pow_one]
    exact dvd_mul_right 2 _
  have hpow_half : 2 ^ (b - 1) = q / 2 := by
    have hq_eq : q = 2 * 2 ^ (b - 1) := by rw [hcard, ← pow_succ', Nat.sub_add_cancel hb1]
    omega
  set g := g₁ - g₂
  have hg0 : g ≠ 0 := sub_ne_zero.mpr hne
  have hg_odd : g.IsOdd := hg₁.sub hg₂
  have hg_deg_odd : Odd g.natDegree := by
    by_contra hnot
    have hev : Even g.natDegree := Nat.not_odd_iff_even.mp hnot
    exact leadingCoeff_ne_zero.mpr hg0 (hg_odd g.natDegree hev)
  have hg_pos : 1 ≤ g.natDegree := hg_deg_odd.pos
  set G₁ := (fieldTracePoly F 2 b).comp g₁
  set G₂ := (fieldTracePoly F 2 b).comp g₂
  have hG_sub : G₁ - G₂ = (fieldTracePoly F 2 b).comp g :=
    (fieldTracePoly_comp_sub_char_two hF g₁ g₂).symm
  have hG_deg_lc := natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := 2) (by decide)
    hb1 hg_pos
  have hG_deg : (G₁ - G₂).natDegree = g.natDegree * (q / 2) := by
    rw [hG_sub, hG_deg_lc.1, hpow_half]
  have hG_ne0 : G₁ - G₂ ≠ 0 := by
    rw [hG_sub]
    intro h0
    have hlc := hG_deg_lc.2
    rw [h0, leadingCoeff_zero, eq_comm, pow_eq_zero_iff (pow_ne_zero _ (by decide))] at hlc
    exact leadingCoeff_ne_zero.mpr hg0 hlc
  have helim : A₁ * A₂ * E * (G₁ - G₂) = B₂ * A₁ - B₁ * A₂ := by
    calc A₁ * A₂ * E * (G₁ - G₂)
        = A₁ * (A₂ * (Fpoly - E * G₂)) - A₂ * (A₁ * (Fpoly - E * G₁)) := by ring
      _ = A₁ * B₂ - A₂ * B₁ := by rw [hrel₁, hrel₂]
      _ = B₂ * A₁ - B₁ * A₂ := by ring
  set LHS := A₁ * A₂ * E * (G₁ - G₂)
  set RHS := B₂ * A₁ - B₁ * A₂
  have hLHS_deg : LHS.natDegree =
      A₁.natDegree + A₂.natDegree + E.natDegree + (G₁ - G₂).natDegree := by
    dsimp only [LHS]
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero hA₁ hA₂) hE) hG_ne0,
      natDegree_mul (mul_ne_zero hA₁ hA₂) hE, natDegree_mul hA₁ hA₂]
  have hA₁_mod : A₁.natDegree % q ≤ kA := (natDegree_mod_card_le_pdeg F A₁).trans hpdegA₁
  have hA₂_mod : A₂.natDegree % q ≤ kA := (natDegree_mod_card_le_pdeg F A₂).trans hpdegA₂
  have hE_mod : E.natDegree % q ≤ kE := (natDegree_mod_card_le_pdeg F E).trans hpdegE
  have hq_eq : q = 2 * (q / 2) := (Nat.mul_div_cancel' h2q).symm
  have hG_mod : (G₁ - G₂).natDegree % q = q / 2 := by
    rcases hg_deg_odd with ⟨kd, hkd⟩
    have hsplit : (G₁ - G₂).natDegree = q * kd + q / 2 := by
      calc (G₁ - G₂).natDegree = (2 * kd + 1) * (q / 2) := by rw [hG_deg, hkd]
        _ = (2 * (q / 2)) * kd + q / 2 := by ring
        _ = q * kd + q / 2 := by rw [← hq_eq]
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hrem_sum_lt : A₁.natDegree % q + A₂.natDegree % q + E.natDegree % q + q / 2 < q := by
    omega
  have hLHS_mod : LHS.natDegree % q =
      A₁.natDegree % q + A₂.natDegree % q + E.natDegree % q + q / 2 := by
    have h1 := (Nat.div_add_mod A₁.natDegree q).symm
    have h2 := (Nat.div_add_mod A₂.natDegree q).symm
    have h3 := (Nat.div_add_mod E.natDegree q).symm
    have h4 := (Nat.div_add_mod (G₁ - G₂).natDegree q).symm
    have hsplit : LHS.natDegree =
        q * (A₁.natDegree / q + A₂.natDegree / q + E.natDegree / q + (G₁ - G₂).natDegree / q) +
          (A₁.natDegree % q + A₂.natDegree % q + E.natDegree % q + q / 2) := by
      rw [hLHS_deg, ← hG_mod]
      calc A₁.natDegree + A₂.natDegree + E.natDegree + (G₁ - G₂).natDegree
          = (q * (A₁.natDegree / q) + A₁.natDegree % q) +
              (q * (A₂.natDegree / q) + A₂.natDegree % q) +
              (q * (E.natDegree / q) + E.natDegree % q) +
              (q * ((G₁ - G₂).natDegree / q) + (G₁ - G₂).natDegree % q) := by
            rw [← h1, ← h2, ← h3, ← h4]
        _ = q * (A₁.natDegree / q + A₂.natDegree / q + E.natDegree / q +
              (G₁ - G₂).natDegree / q) +
            (A₁.natDegree % q + A₂.natDegree % q + E.natDegree % q +
              (G₁ - G₂).natDegree % q) := by ring
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_sum_lt]
  have hpdegRHS : pdeg F RHS ≤ kB + kA := by
    dsimp only [RHS]
    refine (pdeg_sub_le F _ _).trans (max_le ?_ ?_)
    · exact (pdeg_mul_le F B₂ A₁).trans (add_le_add hpdegB₂ hpdegA₁)
    · exact (pdeg_mul_le F B₁ A₂).trans (add_le_add hpdegB₁ hpdegA₂)
  have hRHS_mod : RHS.natDegree % q ≤ kB + kA :=
    (natDegree_mod_card_le_pdeg F RHS).trans hpdegRHS
  have heq_mod : LHS.natDegree % q = RHS.natDegree % q :=
    congrArg (· % q) (congrArg natDegree helim)
  omega

/-- **Zero-constant-term odd-core recovery (`Section 1`, lines 182–184)**: for any polynomial
`g : F[X]` with `g.coeff 0 = 0` and `g.natDegree ≤ d` (with `d ≤ ε / 16 * √q`,
`e ≤ (1 / 8 - ε) * q`, and `hammingDist r (fieldTraceVal F 2 b ∘ g.eval) ≤ e`, for any parity of
`d : ℕ`), `algC F b (if d % 2 = 0 then d - 1 else d) e ε r` is the unique odd polynomial `gbar` of
degree at most `d` satisfying `fieldTraceVal F 2 b (gbar.eval α) = fieldTraceVal F 2 b (g.eval α)`
for all `α : F`. -/
theorem algC_oddCore_recovery {F : Type*} [Field F] [Fintype F] [DecidableEq F] {b d e : ℕ}
    {ε : ℝ} (hF : ringChar F = 2) (hcard : Fintype.card F = 2 ^ b) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg0 : g.coeff 0 = 0) (hg_deg : g.natDegree ≤ d) {r : F → F}
    (hr : (hammingDist r (fun α ↦ fieldTraceVal F 2 b (g.eval α)) : ℝ) ≤ e) :
    let gbar := algC F b (if d % 2 = 0 then d - 1 else d) e ε r
    gbar.IsOdd ∧ gbar.natDegree ≤ d ∧
      (∀ α : F, fieldTraceVal F 2 b (gbar.eval α) =
        fieldTraceVal F 2 b (g.eval α)) ∧
      ∀ g' : F[X], g'.IsOdd → g'.natDegree ≤ d →
        (∀ α : F, fieldTraceVal F 2 b (g'.eval α) = fieldTraceVal F 2 b (g.eval α)) →
        g' = gbar := by
  obtain ⟨lam, gcore, h, hgcore_odd, hh0, hg_eq, hgcore_deg, -⟩ :=
    exists_eq_C_add_odd_add_sq hF hcard g
  have hlam : lam = 0 := by
    have hc := congrArg (fun p : F[X] ↦ p.coeff 0) hg_eq
    have hsq0 : (h ^ 2).coeff 0 = 0 := by rw [sq, mul_coeff_zero, hh0, mul_zero]
    rw [hg0, coeff_add, coeff_add, coeff_add, coeff_C_zero, hgcore_odd.coeff_zero_eq_zero, hh0,
      hsq0, add_zero, add_zero, add_zero] at hc
    exact hc.symm
  have htrace_eq : ∀ α : F,
      fieldTraceVal F 2 b (g.eval α) = fieldTraceVal F 2 b (gcore.eval α) := by
    intro α
    rw [fieldTraceVal_comp_eq_char_two hF hcard hg_eq α, hlam,
      fieldTraceVal_zero F (by decide), zero_add]
  have hr_gcore : (hammingDist r (fun α ↦ fieldTraceVal F 2 b (gcore.eval α)) : ℝ) ≤ e := by
    have hfun : (fun α ↦ fieldTraceVal F 2 b (g.eval α)) =
        (fun α ↦ fieldTraceVal F 2 b (gcore.eval α)) := funext htrace_eq
    rwa [← hfun]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hgcore0 : gcore = 0 := by
      have hdeg0 : gcore.natDegree = 0 := Nat.le_zero.mp (hgcore_deg.trans hg_deg)
      rw [eq_C_of_natDegree_eq_zero hdeg0, hgcore_odd.coeff_zero_eq_zero, map_zero]
    have halg0 : algC F b (if 0 % 2 = 0 then 0 - 1 else 0) e ε r = 0 := by
      simp [algC_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [halg0]; exact IsOdd.zero
    · rw [halg0, natDegree_zero]
    · intro α; rw [halg0, htrace_eq α, hgcore0]
    · intro g' hg'_odd hg'_deg _
      have hdeg0 : g'.natDegree = 0 := Nat.le_zero.mp hg'_deg
      rw [eq_C_of_natDegree_eq_zero hdeg0, hg'_odd.coeff_zero_eq_zero, map_zero, halg0]
  · set d' : ℕ := if d % 2 = 0 then d - 1 else d
    have hd'_le : d' ≤ d := by dsimp only [d']; split_ifs <;> omega
    have hd'_odd : Odd d' := by
      dsimp only [d']; split_ifs with heven
      · rw [Nat.odd_iff]; omega
      · rw [Nat.odd_iff]; omega
    have hd'_bound : (d' : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F) :=
      (by exact_mod_cast hd'_le : (d' : ℝ) ≤ d).trans hd_bound
    have hdeg_le_d' : ∀ p : F[X], p.IsOdd → p.natDegree ≤ d → p.natDegree ≤ d' := by
      intro p hp_odd hp_deg
      dsimp only [d']; split_ifs with heven
      · rcases Nat.eq_zero_or_pos p.natDegree with hp0 | hp_pos
        · omega
        · have hne : p.natDegree ≠ d := by
            intro heq
            have hlc : p.leadingCoeff = 0 := by
              rw [leadingCoeff, heq]; exact hp_odd d ⟨d / 2, by omega⟩
            exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp_pos) hlc
          omega
      · exact hp_deg
    have halg : algC F b d' e ε r = gcore :=
      algC_eq hF hcard hε hd'_odd hd'_bound he hgcore_odd
        (hdeg_le_d' gcore hgcore_odd (hgcore_deg.trans hg_deg)) hr_gcore
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [halg]
    · rw [halg]; exact hgcore_deg.trans hg_deg
    · intro α; rw [halg, htrace_eq α]
    · intro g' hg'_odd hg'_deg hg'_tr
      have hfun' : (fun α ↦ fieldTraceVal F 2 b (g'.eval α)) =
          (fun α ↦ fieldTraceVal F 2 b (g.eval α)) := funext hg'_tr
      have hr' : (hammingDist r (fun α ↦ fieldTraceVal F 2 b (g'.eval α)) : ℝ) ≤ e := by
        rwa [hfun']
      exact (algC_eq hF hcard hε hd'_odd hd'_bound he hg'_odd
        (hdeg_le_d' g' hg'_odd hg'_deg) hr').symm

/-- **Dual-BCH unique decoding**: over a finite field `F` of cardinality `2 ^ b` as a
`ZMod 2`-algebra, if `v ∈ dualBCHCode F d` and `r : F → ZMod 2` has `hammingDist r v ≤ e`
(under the bounds of `algC_eq`), then
`algC F b d e ε (fun α ↦ algebraMap (ZMod 2) F (r α))` is the unique odd polynomial `g` of
degree at most `d` with `v = fun α ↦ Algebra.trace (ZMod 2) F (g.eval α)`. -/
theorem dualBCHCode_unique_decode {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {b d e : ℕ} {ε : ℝ} (hcard : Fintype.card F = 2 ^ b) (hε : 0 < ε) (hd_odd : Odd d)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {v r : F → ZMod 2} (hv : v ∈ dualBCHCode F d) (hr : (hammingDist r v : ℝ) ≤ e) :
    let g := algC F b d e ε (fun α ↦ algebraMap (ZMod 2) F (r α))
    g.IsOdd ∧ g.natDegree ≤ d ∧ v = (fun α ↦ Algebra.trace (ZMod 2) F (g.eval α)) ∧
      ∀ g' : F[X], g'.IsOdd → g'.natDegree ≤ d →
        v = (fun α ↦ Algebra.trace (ZMod 2) F (g'.eval α)) → g' = g := by
  classical
  have hF : ringChar F = 2 := by
    have h2 : ((2 : ℕ) : F) = 0 := by
      rw [← map_natCast (algebraMap (ZMod 2) F) 2, show ((2 : ℕ) : ZMod 2) = 0 by decide,
        map_zero]
    have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact absurd h1 (CharP.char_ne_one F (ringChar F))
    · exact h2'
  have hinj : Function.Injective (algebraMap (ZMod 2) F) := RingHom.injective _
  have h2prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g₀, hg₀_odd, hg₀_deg, hv_eq⟩ := (mem_dualBCHCode_iff d v).mp hv
  have htrace_eq : ∀ g' : F[X], v = (fun α ↦ Algebra.trace (ZMod 2) F (g'.eval α)) →
      (hammingDist (fun α ↦ algebraMap (ZMod 2) F (r α))
        (fun α ↦ fieldTraceVal F 2 b (g'.eval α)) : ℝ) ≤ e := by
    intro g' hg'_eq
    have hmap : (fun α ↦ fieldTraceVal F 2 b (g'.eval α)) =
        (fun α ↦ algebraMap (ZMod 2) F (v α)) := by
      ext α
      rw [hg'_eq]
      exact fieldTraceVal_eq_algebraTrace hcard (g'.eval α)
    rw [hmap, hammingDist_comp (fun _ ↦ algebraMap (ZMod 2) F) (fun _ ↦ hinj)]
    exact hr
  have halg : algC F b d e ε (fun α ↦ algebraMap (ZMod 2) F (r α)) = g₀ :=
    algC_eq hF hcard hε hd_odd hd_bound he hg₀_odd hg₀_deg (htrace_eq g₀ hv_eq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [halg]
  · rwa [halg]
  · rw [halg]; exact hv_eq
  · intro g' hg'_odd hg'_deg hg'_eq
    exact (algC_eq hF hcard hε hd_odd hd_bound he hg'_odd hg'_deg
      (htrace_eq g' hg'_eq)).symm

end TheoremCAndCorollaries

end Papers.arxiv_2601_07137
