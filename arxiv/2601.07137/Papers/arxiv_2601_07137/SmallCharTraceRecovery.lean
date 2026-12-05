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
# Appendix C: Small-Characteristic Trace Recovery (`Algorithm B_p` and `Algorithm C_p`)

Formalizes Appendix C (`Algorithm B_p` top-monomial recovery and iterative peeling `Algorithm C_p`
for additive field-trace characters in small prime characteristic `p`,
`main.tex` lines 2197–2260) of Swastik Kopparty, *Recovering
polynomials over finite fields from noisy character values* (`arXiv:2601.07137v1`).

## Main declarations

* **Algorithm `B_p` and `C_p` parameters and definitions**:
  - `Papers.arxiv_2601_07137.algBp_M`, `Papers.arxiv_2601_07137.algBp_c`,
    `Papers.arxiv_2601_07137.algBp_h`, `Papers.arxiv_2601_07137.algBp_u`
  - `Papers.arxiv_2601_07137.IsAlgBpSolution`,
    `Papers.arxiv_2601_07137.isAlgBpSolution_iff`
  - `Papers.arxiv_2601_07137.algBp`, `Papers.arxiv_2601_07137.algCp`,
    `Papers.arxiv_2601_07137.algCp_zero`, `Papers.arxiv_2601_07137.algCp_succ`
* **Correctness theorems**:
  - `Papers.arxiv_2601_07137.algBp_eq_monomial`
  - `Papers.arxiv_2601_07137.algCp_eq`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`), Appendix C (lines 2197–2260).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Arithmetic division helpers -/

section DivHelpers

private lemma nat_mul_div_split {d p q : ℕ} (hp_dvd : p ∣ q) :
    d * (q / p) = (d / p) * q + (d % p) * (q / p) := by
  have hqp : q = p * (q / p) := (Nat.mul_div_cancel' hp_dvd).symm
  have hdm : p * (d / p) + d % p = d := Nat.div_add_mod d p
  calc d * (q / p) = (p * (d / p) + d % p) * (q / p) := by rw [hdm]
    _ = (d / p) * (p * (q / p)) + (d % p) * (q / p) := by ring
    _ = (d / p) * q + (d % p) * (q / p) := by rw [← hqp]

private lemma rem_add_lt_card_of_lt_div {d p q r : ℕ} (hp : 0 < p) (hp_dvd : p ∣ q)
    (hr : r < q / p) : (d % p) * (q / p) + r < q := by
  have h1 : (d % p) * (q / p) ≤ (p - 1) * (q / p) :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (Nat.mod_lt d hp))
  have h2 : (p - 1) * (q / p) + q / p = q := by
    calc (p - 1) * (q / p) + q / p = (p - 1 + 1) * (q / p) := by ring
      _ = p * (q / p) := by rw [Nat.sub_add_cancel hp]
      _ = q := Nat.mul_div_cancel' hp_dvd
  omega

private lemma pow_pred_eq_div {q p b : ℕ} (hp : 0 < p) (hcard : q = p ^ b) (hb1 : 1 ≤ b) :
    p ^ (b - 1) = q / p := by
  have hq : q = p * p ^ (b - 1) := by rw [hcard, ← pow_succ', Nat.sub_add_cancel hb1]
  rw [hq, Nat.mul_div_cancel_left _ hp]

end DivHelpers

/-! ### Appendix C: `Algorithm B_p` and `Algorithm C_p` definitions -/

section AlgBpDefs

/-- Multiplicity parameter `M = 8 * ceil(2 * d / ε)` for the characteristic-`p` top-monomial
recovery algorithm. -/
noncomputable def algBp_M (d : ℕ) (ε : ℝ) : ℕ :=
  8 * Nat.ceil ((2 * d : ℝ) / ε)

/-- Base-`Λ` degree parameter `c = M / 2` for the error-locator pseudopolynomial in the
characteristic-`p` top-monomial recovery algorithm. -/
noncomputable def algBp_c (d : ℕ) (ε : ℝ) : ℕ :=
  algBp_M d ε / 2

/-- Pseudodegree bound `h = 2 * e` for the error-locator pseudopolynomial in the
characteristic-`p` top-monomial recovery algorithm. -/
def algBp_h (e : ℕ) : ℕ :=
  2 * e

/-- Degree bound `u = 2 * e + d * M` for the auxiliary polynomials `U_l` in the
characteristic-`p` top-monomial recovery algorithm. -/
noncomputable def algBp_u (d e : ℕ) (ε : ℝ) : ℕ :=
  2 * e + d * algBp_M d ε

/-- A solution `(E, Fpoly, U)` at parameter `hstar` to the linear system of the characteristic-`p`
top-monomial recovery algorithm for input `r : F → F`. -/
structure IsAlgBpSolution (F : Type*) [Field F] [Fintype F] (p d e : ℕ) (ε : ℝ) (r : F → F)
    (hstar : ℕ) (E Fpoly : F[X]) (U : ℕ → F[X]) : Prop where
  /-- Degree condition `deg(Fpoly) = d * (q / p) + c * q + hstar`. -/
  natDegree_Fpoly :
    Fpoly.natDegree = d * (Fintype.card F / p) + algBp_c d ε * Fintype.card F + hstar
  /-- Base-`Λ` representation `E = ∑_{i ≤ c} E_i * Λ^i` with `deg(E_i) ≤ 2 * e`. -/
  exists_baseLambda : ∃ E_coeff : ℕ → F[X],
    (∀ i ≤ algBp_c d ε, (E_coeff i).natDegree ≤ 2 * e) ∧
    E = ∑ i ∈ Finset.range (algBp_c d ε + 1), E_coeff i * (X ^ Fintype.card F - X) ^ i
  /-- Degree condition `deg(E) = c * q + hstar`. -/
  natDegree_E : E.natDegree = algBp_c d ε * Fintype.card F + hstar
  /-- Degree bound `deg(U_l) ≤ u` for `l < M`. -/
  natDegree_U : ∀ l < algBp_M d ε, (U l).natDegree ≤ algBp_u d e ε
  /-- Linear derivative equations `Fpoly^{[l]}(α) = r(α) * E^{[l]}(α) + U_l(α)` on `F`. -/
  eval_eq : ∀ α : F, ∀ l < algBp_M d ε,
    (hasseDeriv l Fpoly).eval α = r α * (hasseDeriv l E).eval α + (U l).eval α

/-- Characterization of `IsAlgBpSolution` in terms of its five defining conditions. -/
theorem isAlgBpSolution_iff (F : Type*) [Field F] [Fintype F] (p d e : ℕ) (ε : ℝ) (r : F → F)
    (hstar : ℕ) (E Fpoly : F[X]) (U : ℕ → F[X]) :
    IsAlgBpSolution F p d e ε r hstar E Fpoly U ↔
      Fpoly.natDegree = d * (Fintype.card F / p) + algBp_c d ε * Fintype.card F + hstar ∧
      (∃ E_coeff : ℕ → F[X],
        (∀ i ≤ algBp_c d ε, (E_coeff i).natDegree ≤ 2 * e) ∧
        E = ∑ i ∈ Finset.range (algBp_c d ε + 1), E_coeff i * (X ^ Fintype.card F - X) ^ i) ∧
      E.natDegree = algBp_c d ε * Fintype.card F + hstar ∧
      (∀ l < algBp_M d ε, (U l).natDegree ≤ algBp_u d e ε) ∧
      (∀ α : F, ∀ l < algBp_M d ε,
        (hasseDeriv l Fpoly).eval α = r α * (hasseDeriv l E).eval α + (U l).eval α) :=
  ⟨fun h ↦ ⟨h.natDegree_Fpoly, h.exists_baseLambda, h.natDegree_E, h.natDegree_U, h.eval_eq⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Top-monomial recovery subroutine for noisy characteristic-`p` field-trace evaluations
`r : F → F`: returns `((a / b) ^ p) * X ^ d` from any valid linear-system solution `(E, Fpoly)`
with leading coefficients `b, a`, or `0` if no solution exists for `hstar ≤ 2 * e`. -/
noncomputable def algBp (F : Type*) [Field F] [Fintype F] (p d e : ℕ) (ε : ℝ)
    (r : F → F) : F[X] :=
  @dite F[X] (∃ hstar ≤ 2 * e, ∃ E Fpoly U, IsAlgBpSolution F p d e ε r hstar E Fpoly U)
    (Classical.propDecidable _)
    (fun h ↦
      let E := h.choose_spec.2.choose
      let Fpoly := h.choose_spec.2.choose_spec.choose
      C ((Fpoly.leadingCoeff / E.leadingCoeff) ^ p) * X ^ d)
    (fun _ ↦ 0)

/-- Iterative peeling recovery algorithm for noisy characteristic-`p` field-trace evaluations
`r : F → F`, peeling monomials of degree `k + 1` not divisible by `p` from `d` down to `0`. -/
noncomputable def algCp (F : Type*) [Field F] [Fintype F] (p b d e : ℕ) (ε : ℝ)
    (r : F → F) : F[X] :=
  match d with
  | 0 => 0
  | k + 1 =>
    if p ∣ (k + 1) then algCp F p b k e ε r
    else
      let mon := algBp F p (k + 1) e ε r
      mon + algCp F p b k e ε (fun α ↦ r α - fieldTraceVal F p b (mon.eval α))

/-- Base case `d = 0` of `algCp`. -/
@[simp]
theorem algCp_zero (F : Type*) [Field F] [Fintype F] (p b e : ℕ) (ε : ℝ) (r : F → F) :
    algCp F p b 0 e ε r = 0 := by
  simp only [algCp]

/-- Recursive step `d = k + 1` of `algCp`. -/
theorem algCp_succ (F : Type*) [Field F] [Fintype F] (p b k e : ℕ) (ε : ℝ) (r : F → F) :
    algCp F p b (k + 1) e ε r =
      if p ∣ (k + 1) then algCp F p b k e ε r
      else
        let mon := algBp F p (k + 1) e ε r
        mon + algCp F p b k e ε (fun α ↦ r α - fieldTraceVal F p b (mon.eval α)) := by
  simp only [algCp]

end AlgBpDefs

/-! ### Proof of correctness for `Algorithm B_p` and `Algorithm C_p` -/

section AlgBpProof

private lemma eight_dvd_algBp_M (d : ℕ) (ε : ℝ) : 8 ∣ algBp_M d ε := dvd_mul_right 8 _

private lemma two_mul_algBp_c (d : ℕ) (ε : ℝ) : 2 * algBp_c d ε = algBp_M d ε :=
  Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 8) (eight_dvd_algBp_M d ε))

private lemma algBp_basic_bounds {q p b d e : ℕ} {ε : ℝ} (hp : p.Prime) (hcard : q = p ^ b)
    (hd : 1 ≤ d) (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / (4 * (p : ℝ)) - ε) * q) :
    1 ≤ b ∧ p ∣ q ∧ 4 * (p : ℝ) * e ≤ q - 4 * (p : ℝ) * ε * q ∧ 4 * p * e < q ∧
      64 * (p : ℝ) ^ 2 ≤ Real.sqrt q ∧ 128 ≤ algBp_M d ε ∧
      16 * (d : ℝ) ≤ ε * algBp_M d ε ∧ (algBp_M d ε : ℝ) < 16 * (d : ℝ) / ε + 8 ∧
      algBp_M d ε < q := by
  have hp2 : 2 ≤ p := hp.two_le; have hp_r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < p := by linarith
  have hq_pos : 0 < q := by rw [hcard]; exact pow_pos (by omega) b
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have hε_le : ε ≤ 1 / (4 * (p : ℝ)) := by
    have := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg e).trans he) hq'; linarith
  have h16p : 16 * (p : ℝ) ≤ ε * Real.sqrt q := by
    have h1 := mul_le_mul_of_nonneg_left hd_bound (show (0 : ℝ) ≤ 16 * (p : ℝ) by positivity)
    have h2 : 16 * (p : ℝ) * (ε / (16 * (p : ℝ)) * Real.sqrt q) = ε * Real.sqrt q := by
      field_simp
    nlinarith
  have hsqrt : 64 * (p : ℝ) ^ 2 ≤ Real.sqrt q := by
    have h2 : 16 * (p : ℝ) ≤ 1 / (4 * (p : ℝ)) * Real.sqrt q :=
      h16p.trans (mul_le_mul_of_nonneg_right hε_le (Real.sqrt_nonneg q))
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * (p : ℝ) by positivity)
    have h4 : 4 * (p : ℝ) * (1 / (4 * (p : ℝ)) * Real.sqrt q) = Real.sqrt q := by field_simp
    nlinarith
  have hq_big : 4096 * (p : ℝ) ^ 4 ≤ q := by nlinarith
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hq1 : q = 1 := by rw [hcard, show b = 0 by omega, pow_zero]
    have hp2_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [hq1, Nat.cast_one] at hq_big; nlinarith
  have hp_dvd : p ∣ q := by
    rw [hcard, show b = 1 + (b - 1) by omega, pow_add, pow_one]; exact dvd_mul_right p _
  have hpe_bound : 4 * (p : ℝ) * e ≤ q - 4 * (p : ℝ) * ε * q := by
    have h1 := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 4 * (p : ℝ) by positivity)
    have h2 : 4 * (p : ℝ) * ((1 / (4 * (p : ℝ)) - ε) * q) = q - 4 * (p : ℝ) * ε * q := by
      field_simp
    linarith
  have h4pe : 4 * p * e < q := by
    have : (4 * p * e : ℝ) < q := by nlinarith [mul_pos (mul_pos hp_pos hε) hq']
    exact_mod_cast this
  have hceil_ge : 16 ≤ Nat.ceil ((2 * d : ℝ) / ε) := by
    by_contra hlt
    have hε_le8 : ε ≤ 1 / 8 :=
      hε_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith : (8 : ℝ) ≤ 4 * (p : ℝ)))
    have h1 : (16 : ℝ) ≤ (2 * d : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith
    have h2 : ((Nat.ceil ((2 * d : ℝ) / ε) : ℕ) : ℝ) < 16 := by
      exact_mod_cast (by omega : Nat.ceil ((2 * d : ℝ) / ε) < 16)
    linarith [Nat.le_ceil ((2 * d : ℝ) / ε)]
  have hM128 : 128 ≤ algBp_M d ε := by dsimp only [algBp_M]; omega
  have h16d : 16 * (d : ℝ) ≤ ε * algBp_M d ε := by
    dsimp only [algBp_M]; rw [Nat.cast_mul, Nat.cast_ofNat]
    have := (div_le_iff₀ hε).mp (Nat.le_ceil ((2 * d : ℝ) / ε)); nlinarith
  have hM_lt : (algBp_M d ε : ℝ) < 16 * (d : ℝ) / ε + 8 := by
    dsimp only [algBp_M]; rw [Nat.cast_mul, Nat.cast_ofNat]
    have hcl := Nat.ceil_lt_add_one (show 0 ≤ (2 * d : ℝ) / ε by positivity)
    rw [show 16 * (d : ℝ) / ε = 8 * ((2 * d : ℝ) / ε) by ring]; linarith
  have hM_lt_q : algBp_M d ε < q := by
    have h16d_eps : 16 * (d : ℝ) / ε ≤ Real.sqrt q / (p : ℝ) := by
      rw [div_le_iff₀ hε]
      have h1 := mul_le_mul_of_nonneg_left hd_bound (show (0 : ℝ) ≤ 16 by norm_num)
      have h2 : 16 * (ε / (16 * (p : ℝ)) * Real.sqrt q) = Real.sqrt q / (p : ℝ) * ε := by
        field_simp
      linarith
    have hsq_ge : (256 : ℝ) ≤ Real.sqrt q := by nlinarith
    have h1 : Real.sqrt q / (p : ℝ) ≤ Real.sqrt q := div_le_self (Real.sqrt_nonneg q) (by linarith)
    exact_mod_cast (by nlinarith : (algBp_M d ε : ℝ) < q)
  exact ⟨hb1, hp_dvd, hpe_bound, h4pe, hsqrt, hM128, h16d, hM_lt, hM_lt_q⟩

private lemma algBp_k_bounds {q p b d e : ℕ} {ε : ℝ} (hp : p.Prime) (hcard : q = p ^ b)
    (hd : 1 ≤ d) (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / (4 * (p : ℝ)) - ε) * q) :
    4 * p * (e + 4 * d * algBp_M d ε) < q ∧
      4 * p * (3 * e + 5 * d * algBp_M d ε) < 3 * q := by
  have hp_r : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq_pos : 0 < q := by rw [hcard]; exact pow_pos hp.pos b
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  obtain ⟨-, -, hpe_bound, -, hsqrt, -, -, hM_lt, -⟩ :=
    algBp_basic_bounds hp hcard hd hε hd_bound he
  have hdsq : (d : ℝ) ^ 2 ≤ (ε / (16 * (p : ℝ))) ^ 2 * q := by
    have h1 : (d : ℝ) ^ 2 ≤ (ε / (16 * (p : ℝ)) * Real.sqrt q) ^ 2 := by nlinarith
    rwa [mul_pow, hsq] at h1
  have h16pd2 : 16 * (p : ℝ) * (d : ℝ) ^ 2 / ε ≤ ε * q / 32 := by
    have h1 : 16 * (p : ℝ) * (d : ℝ) ^ 2 / ε ≤ ε * q / (16 * (p : ℝ)) := by
      rw [div_le_iff₀ hε]
      have ha := mul_le_mul_of_nonneg_left hdsq (show (0 : ℝ) ≤ 16 * (p : ℝ) by positivity)
      have hb : 16 * (p : ℝ) * ((ε / (16 * (p : ℝ))) ^ 2 * q) =
          ε * q / (16 * (p : ℝ)) * ε := by field_simp
      linarith
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have h8pd : 8 * (p : ℝ) * (d : ℝ) ≤ ε * q / 128 := by
    have ha := mul_le_mul_of_nonneg_left hd_bound (show (0 : ℝ) ≤ 8 * (p : ℝ) by positivity)
    have hb : 8 * (p : ℝ) * (ε / (16 * (p : ℝ)) * Real.sqrt q) = ε * Real.sqrt q / 2 := by
      field_simp; ring
    have hsq_le : Real.sqrt q ≤ (q : ℝ) / 256 := by
      have : (256 : ℝ) ≤ Real.sqrt q := by nlinarith
      nlinarith
    have he' := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hε)
    have he2 : ε * Real.sqrt q / 2 ≤ ε * q / 512 := by linarith
    have hpos : 0 ≤ ε * q := by positivity
    linarith
  have hpdm_lt : (p : ℝ) * ((d : ℝ) * algBp_M d ε) < 1 / 12 * ε * q := by
    have hmul := mul_lt_mul_of_pos_left hM_lt (show (0 : ℝ) < (p : ℝ) * d by positivity)
    have heq : (p : ℝ) * d * (16 * (d : ℝ) / ε + 8) =
        16 * (p : ℝ) * (d : ℝ) ^ 2 / ε + 8 * (p : ℝ) * d := by ring
    linarith [mul_pos hε hq']
  have hk1 : 4 * p * (e + 4 * d * algBp_M d ε) < q := by
    have h1 : 4 * (p : ℝ) * ((e : ℝ) + 4 * (d : ℝ) * algBp_M d ε) =
        4 * (p : ℝ) * e + 16 * ((p : ℝ) * ((d : ℝ) * algBp_M d ε)) := by ring
    exact_mod_cast (by nlinarith [mul_pos hε hq'] :
      4 * (p : ℝ) * ((e : ℝ) + 4 * (d : ℝ) * algBp_M d ε) < q)
  have hk2 : 4 * p * (3 * e + 5 * d * algBp_M d ε) < 3 * q := by
    have h1 : 4 * (p : ℝ) * (3 * (e : ℝ) + 5 * (d : ℝ) * algBp_M d ε) =
        3 * (4 * (p : ℝ) * e) + 20 * ((p : ℝ) * ((d : ℝ) * algBp_M d ε)) := by ring
    exact_mod_cast (by nlinarith [mul_pos hε hq'] :
      4 * (p : ℝ) * (3 * (e : ℝ) + 5 * (d : ℝ) * algBp_M d ε) < 3 * q)
  exact ⟨hk1, hk2⟩

private lemma algBp_tB_mul_lt_roots {q p b d e : ℕ} {ε : ℝ} (hp : p.Prime) (hcard : q = p ^ b)
    (hd : 1 ≤ d) (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / (4 * (p : ℝ)) - ε) * q) :
    (3 * (algBp_M d ε / 8) + algBp_c d ε + (d / p + 1)) * q < (q - e) * algBp_M d ε := by
  set M := algBp_M d ε; set tB := 3 * (M / 8) + algBp_c d ε + (d / p + 1)
  have hp2 : 2 ≤ p := hp.two_le; have hp_r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hq_pos : 0 < q := by rw [hcard]; exact pow_pos hp.pos b
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  obtain ⟨-, -, -, h4pe, -, -, h16d, -, -⟩ := algBp_basic_bounds hp hcard hd hε hd_bound he
  have htc_r : ((3 * (M / 8) + algBp_c d ε : ℕ) : ℝ) = (7 / 8 : ℝ) * (M : ℝ) :=
    eight_mul_three_add_half (eight_dvd_algBp_M d ε)
  have hd_half : d / p + 1 ≤ d := by
    have h1 : 2 * (d / p) ≤ p * (d / p) := Nat.mul_le_mul_right _ hp2
    have h2 : p * (d / p) ≤ d := Nat.mul_div_le d p
    by_cases hd1 : d = 1
    · rw [hd1, Nat.div_eq_of_lt (by omega : 1 < p)]
    · omega
  have htB_le : (tB : ℝ) ≤ 7 / 8 * (M : ℝ) + (d : ℝ) := by
    have : ((d / p + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd_half
    dsimp only [tB]; rw [Nat.cast_add, htc_r]; linarith
  have heq_nat : e ≤ q := by nlinarith
  have h1 : (e : ℝ) ≤ (1 / 8 - ε) * q := by
    have hdiv : 1 / (4 * (p : ℝ)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hreal : (tB : ℝ) * (q : ℝ) < ((q - e : ℕ) : ℝ) * (M : ℝ) := by
    rw [Nat.cast_sub heq_nat]
    have := mul_le_mul_of_nonneg_right htB_le (Nat.cast_nonneg q)
    nlinarith
  exact_mod_cast hreal

private lemma exists_algBpSolution_of_coeff_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p b d e : ℕ} {ε : ℝ} (hp : p.Prime) (hF : ringChar F = p)
    (hcard : Fintype.card F = p ^ b) (hndvd : ¬ p ∣ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / (4 * (p : ℝ)) - ε) * Fintype.card F)
    {g : F[X]} (hg_deg : g.natDegree ≤ d) (hg_coeff : g.coeff d ≠ 0)
    {r : F → F} (hr : (hammingDist r (fun α ↦ fieldTraceVal F p b (g.eval α)) : ℝ) ≤ e) :
    ∃ hstar ≤ 2 * e, ∃ E Fpoly U, IsAlgBpSolution F p d e ε r hstar E Fpoly U := by
  set q := Fintype.card F; set M := algBp_M d ε; set c := algBp_c d ε
  set Λ : F[X] := X ^ q - X
  have hp2 : 2 ≤ p := hp.two_le; have hq_pos : 0 < q := Fintype.card_pos
  have hd1 : 1 ≤ d := by
    by_contra h0; exact hndvd (by rw [show d = 0 by omega]; exact dvd_zero p)
  obtain ⟨hb1, -, -, h4pe, -, hM128, -, -, hM_lt_q⟩ :=
    algBp_basic_bounds hp hcard hd1 hε hd_bound he
  have h2c := two_mul_algBp_c d ε; have hc_pos : 1 ≤ c := by omega
  have hhq : 2 * e < q := by nlinarith
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ fieldTraceVal F p b (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hcount : S.card * M < (c + 1) * (2 * e + 1) := by
    have h1 : S.card * M ≤ e * (2 * c) := by rw [h2c]; exact Nat.mul_le_mul_right M hSe
    nlinarith
  obtain ⟨E₀_coeff, hE₀_deg, hE₀_ne0, hE₀_van⟩ :=
    exists_sum_mul_pow_vanishing_hasseDeriv hhq hcount
  set E₀ : F[X] := ∑ i ∈ Finset.range (c + 1), E₀_coeff i * Λ ^ i
  set i₀ := E₀.natDegree / q; set hstar := E₀.natDegree % q
  have hE₀_deg_lt : E₀.natDegree < (c + 1) * q :=
    natDegree_baseLambda_sum_lt (Nat.succ_pos c) hhq hE₀_deg
  have hi₀_le : i₀ ≤ c := by
    by_contra hi₀_gt
    have h1 : (c + 1) * q ≤ i₀ * q := Nat.mul_le_mul_right q (by omega)
    have hdiv : i₀ * q ≤ E₀.natDegree := by rw [mul_comm]; exact Nat.mul_div_le _ _
    omega
  have hhstar_le : hstar ≤ 2 * e := (natDegree_mod_card_le_pdeg F E₀).trans (by
    rw [pdeg_sum_mul_pow_eq_sup (c + 1) E₀_coeff (fun i hi ↦
      (hE₀_deg i (Finset.mem_range.mp hi)).trans_lt hhq)]
    exact Finset.sup_le fun i hi ↦ hE₀_deg i (Finset.mem_range.mp hi))
  have hE₀_tail : ∀ i, i₀ < i → i ≤ c → E₀_coeff i = 0 := fun i hi₀ _ ↦ by
    have hlt_iq : E₀.natDegree < i * q := by
      have hdiv := Nat.div_add_mod E₀.natDegree q
      have hrem := Nat.mod_lt E₀.natDegree hq_pos
      have hmul : (i₀ + 1) * q ≤ i * q := Nat.mul_le_mul_right q hi₀
      dsimp only [i₀] at hmul; nlinarith
    have hbl := baseLambdaCoeff_eq_zero_of_natDegree_lt F i E₀ hlt_iq
    rw [baseLambdaCoeff_sum_mul_pow_eq (c + 1) E₀_coeff (fun j hj ↦
      (hE₀_deg j (Finset.mem_range.mp hj)).trans_lt hhq)] at hbl
    simpa [show i < c + 1 by omega] using hbl
  set s := c - i₀; set E : F[X] := E₀ * Λ ^ s
  let E_coeff : ℕ → F[X] := fun j ↦ if s ≤ j ∧ j ≤ c then E₀_coeff (j - s) else 0
  have hE_eq_sum : E = ∑ j ∈ Finset.range (c + 1), E_coeff j * Λ ^ j := by
    have hE₀_trunc : E₀ = ∑ i ∈ Finset.range (i₀ + 1), E₀_coeff i * Λ ^ i := by
      dsimp only [E₀]; rw [← Finset.sum_subset (Finset.range_mono (by omega : i₀ + 1 ≤ c + 1))]
      intro i hi hnot; rw [Finset.mem_range] at hi hnot
      rw [hE₀_tail i (by omega) (by omega), zero_mul]
    have hshift : E = ∑ i ∈ Finset.range (i₀ + 1), E₀_coeff i * Λ ^ (i + s) := by
      dsimp only [E]; rw [hE₀_trunc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, ← pow_add]
    have hsum_ico : ∑ j ∈ Finset.Ico s (c + 1), E_coeff j * Λ ^ j =
        ∑ i ∈ Finset.range (i₀ + 1), E₀_coeff i * Λ ^ (i + s) := by
      refine Finset.sum_bij (fun j _ ↦ j - s) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ _ ↦ ?_)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · rw [Finset.mem_range] at hi
        exact ⟨i + s, Finset.mem_Ico.mpr ⟨Nat.le_add_left s i, by omega⟩, Nat.add_sub_cancel i s⟩
      · rw [Finset.mem_Ico] at hj; dsimp only [E_coeff]
        split_ifs
        · rw [Nat.sub_add_cancel hj.1]
        · exfalso; omega
    rw [← Finset.sum_range_add_sum_Ico _ ((Nat.sub_le c i₀).trans (Nat.le_succ c)),
      Finset.sum_eq_zero (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        simp [E_coeff, show ¬ (s ≤ j ∧ j ≤ c) from fun h ↦ absurd h.1 (not_le_of_gt hj)]),
      zero_add, hsum_ico, hshift]
  have hE_coeff_deg : ∀ j ≤ c, (E_coeff j).natDegree ≤ 2 * e := fun j hj ↦ by
    dsimp only [E_coeff]; split_ifs
    · exact hE₀_deg (j - s) ((Nat.sub_le j s).trans_lt (Nat.lt_succ_of_le hj))
    · simp
  have hE_deg : E.natDegree = c * q + hstar := by
    rw [natDegree_mul hE₀_ne0 ((monic_X_pow_card_sub_X F).pow s).ne_zero, natDegree_pow,
      natDegree_X_pow_card_sub_X]
    have hE₀_mod := (Nat.div_add_mod E₀.natDegree q).symm
    calc E₀.natDegree + s * q = (q * i₀ + hstar) + (c - i₀) * q := by rw [← hE₀_mod]
      _ = c * q + hstar := by
        rw [mul_comm q i₀, add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le hi₀_le]
  have hE_van : ∀ α ∈ S, ∀ l < M, (hasseDeriv l E).eval α = 0 := fun α hα l hl ↦ by
    dsimp only [E]; rw [hasseDeriv_mul, eval_finsetSum]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij; rw [eval_mul, hE₀_van α hα ij.1 (by omega), zero_mul]
  set G : F[X] := (fieldTracePoly F p b).comp g
  have hg_eq_d : g.natDegree = d := le_antisymm hg_deg (le_natDegree_of_ne_zero hg_coeff)
  have hG_deg_lc := natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := p) hp2 hb1
    (by omega : 1 ≤ g.natDegree)
  have hG_deg : G.natDegree = d * (q / p) := by
    rw [hG_deg_lc.1, hg_eq_d, pow_pred_eq_div hp.pos hcard hb1]
  have hE_ne0 : E ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [hE_deg]; exact Nat.add_pos_left (Nat.mul_pos hc_pos hq_pos) hstar)
  have hG_ne0 : G ≠ 0 := fun h0 ↦ by
    have hlc := hG_deg_lc.2; change G.leadingCoeff = g.leadingCoeff ^ p ^ (b - 1) at hlc
    rw [h0, leadingCoeff_zero, eq_comm, pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)] at hlc
    exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree))) hlc
  set Fpoly : F[X] := E * G
  have hF_deg : Fpoly.natDegree = d * (q / p) + c * q + hstar := by
    rw [natDegree_mul hE_ne0 hG_ne0, hE_deg, hG_deg]; ring
  let V : ℕ → F[X] := fun l ↦
    ∑ l₁ ∈ Finset.range l, extBaseLambdaSubPoly (c + 1) l₁ E_coeff * hasseDeriv (l - l₁) G
  have : CharP F p := hF ▸ ringChar.charP F; have : Fact p.Prime := ⟨hp⟩
  have hV_deg : ∀ l < M, (V l).natDegree ≤ algBp_u d e ε := fun l hl ↦ by
    dsimp only [algBp_u]
    refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
    rw [Finset.mem_range] at hl₁; dsimp only [Function.comp_def]
    refine (natDegree_mul_le).trans (add_le_add (natDegree_extBaseLambdaSubPoly_le
      (fun i hi ↦ hE_coeff_deg i (by omega))) ?_)
    exact (natDegree_hasseDeriv_comp_fieldTracePoly_le (F := F) (p := p) b hg_deg
      (by omega : 1 ≤ l - l₁)).trans (Nat.mul_le_mul_left d (by omega))
  have hV_eval : ∀ α : F, ∀ l < M,
      (hasseDeriv l Fpoly).eval α = r α * (hasseDeriv l E).eval α + (V l).eval α := fun α l hl ↦ by
    have hev_EG : (hasseDeriv l Fpoly).eval α =
        (hasseDeriv l E).eval α * fieldTraceVal F p b (g.eval α) + (V l).eval α := by
      dsimp only [Fpoly]
      have hGα : G.eval α = fieldTraceVal F p b (g.eval α) := by
        dsimp only [G]; rw [eval_comp, eval_fieldTracePoly]
      rw [eval_hasseDeriv_mul_range, Finset.sum_range_succ, Nat.sub_self, hasseDeriv_zero',
        hGα, add_comm ((hasseDeriv l E).eval α * _)]
      congr 1; dsimp only [V]; rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_; rw [Finset.mem_range] at hl₁
      rw [eval_mul,
        eval_hasseDeriv_eq_extBaseLambdaSubPoly (hl₁.trans (hl.trans hM_lt_q)) hE_eq_sum]
    by_cases hαS : α ∈ S
    · have hV0 : (V l).eval α = 0 := by
        dsimp only [V]; rw [eval_finsetSum]
        refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_; rw [Finset.mem_range] at hl₁
        rw [eval_mul, ← eval_hasseDeriv_eq_extBaseLambdaSubPoly
          (hl₁.trans (hl.trans hM_lt_q)) hE_eq_sum, hE_van α hαS l₁ (hl₁.trans hl), zero_mul]
      rw [hev_EG, hE_van α hαS l hl, hV0, zero_mul, mul_zero, add_zero]
    · rw [hev_EG, show r α = fieldTraceVal F p b (g.eval α) by simpa [S] using hαS, mul_comm]
  exact ⟨hstar, hhstar_le, E, Fpoly, V, hF_deg, ⟨E_coeff, hE_coeff_deg, hE_eq_sum⟩, hE_deg,
    hV_deg, hV_eval⟩

private lemma exists_algBp_relation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p b d e : ℕ} {ε : ℝ} (hp : p.Prime) (hF : ringChar F = p) (hcard : Fintype.card F = p ^ b)
    (hndvd : ¬ p ∣ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / (4 * (p : ℝ)) - ε) * Fintype.card F)
    {g : F[X]} (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ fieldTraceVal F p b (g.eval α)) : ℝ) ≤ e)
    {hstar : ℕ} (hhstar : hstar ≤ 2 * e) {E Fpoly : F[X]} {U : ℕ → F[X]}
    (hsol : IsAlgBpSolution F p d e ε r hstar E Fpoly U) :
    ∃ A B : F[X], A ≠ 0 ∧
      pdeg F A ≤ e + 4 * d * algBp_M d ε ∧
      pdeg F B ≤ 3 * e + 5 * d * algBp_M d ε ∧
      A * (Fpoly - E * (fieldTracePoly F p b).comp g) = B := by
  set q := Fintype.card F; set M := algBp_M d ε; set c := algBp_c d ε
  have hp2 : 2 ≤ p := hp.two_le; have hq_pos : 0 < q := Fintype.card_pos
  have hd1 : 1 ≤ d := by
    by_contra h0; exact hndvd (by rw [show d = 0 by omega]; exact dvd_zero p)
  obtain ⟨hb1, hp_dvd, -, h4pe, -, hM128, -, -, hM_lt_q⟩ :=
    algBp_basic_bounds hp hcard hd1 hε hd_bound he
  obtain ⟨hk1, hk2⟩ := algBp_k_bounds hp hcard hd1 hε hd_bound he
  have h8M := eight_dvd_algBp_M d ε; have h2c := two_mul_algBp_c d ε
  obtain ⟨E_coeff, hE_coeff_deg, hE_sum⟩ := hsol.exists_baseLambda
  set t := 3 * (M / 8); set k := e + 4 * d * M
  set tB := t + c + (d / p + 1); set kB := 3 * e + 5 * d * M
  have hkB_lt_q : kB < q := by
    have h8kB : 8 * kB ≤ 4 * p * kB := Nat.mul_le_mul_right kB (by omega)
    have : 4 * p * kB < 3 * q := hk2
    linarith
  have hk_lt_q : k < q := (Nat.add_le_add (by omega : e ≤ 3 * e)
    (Nat.mul_le_mul_right M (Nat.mul_le_mul_right d (by decide : 4 ≤ 5)))).trans_lt hkB_lt_q
  have : CharP F p := hF ▸ ringChar.charP F; have : Fact p.Prime := ⟨hp⟩
  set G : F[X] := (fieldTracePoly F p b).comp g
  let W_poly : ℕ → F[X] := fun l ↦
    U l - ∑ l₁ ∈ Finset.range l,
      extBaseLambdaSubPoly (c + 1) l₁ E_coeff * hasseDeriv (l - l₁) G
  have hW_deg : ∀ l < M, (W_poly l).natDegree ≤ 2 * e + d * M := fun l hl ↦ by
    refine (natDegree_sub_le _ _).trans (max_le (hsol.natDegree_U l hl) ?_)
    refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
    rw [Finset.mem_range] at hl₁
    refine (natDegree_mul_le).trans (add_le_add (natDegree_extBaseLambdaSubPoly_le
      (fun i hi ↦ hE_coeff_deg i (by omega))) ?_)
    exact (natDegree_hasseDeriv_comp_fieldTracePoly_le (F := F) (p := p) b hg_deg
      (by omega : 1 ≤ l - l₁)).trans (Nat.mul_le_mul_left d (by omega))
  let T : ((Fin t → Fin (k + 1) → F) × (Fin tB → Fin (kB + 1) → F)) →ₗ[F]
      (Fin M × Fin (kB + 1) → F) :=
    { toFun := fun uw p_idx ↦
        (∑ l₁ ∈ Finset.range ((p_idx.1 : ℕ) + 1),
          extSubCoeffPolyLM F t k l₁ uw.1 * W_poly (p_idx.1 - l₁) -
          extSubCoeffPolyLM F tB kB p_idx.1 uw.2).coeff (p_idx.2 : ℕ)
      map_add' := fun _ _ ↦ by
        ext p_idx
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib,
          coeff_sub, coeff_add, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext p_idx
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_C_mul,
          mul_assoc, ← Finset.mul_sum, ← mul_sub, coeff_C_mul, Pi.smul_apply, smul_eq_mul] }
  have hfin_lt : Module.finrank F (Fin M × Fin (kB + 1) → F) <
      Module.finrank F ((Fin t → Fin (k + 1) → F) × (Fin tB → Fin (kB + 1) → F)) := by
    refine finrank_prod_fin_eq t k tB kB M kB ?_
    set a := M / 8
    have hM_eq : M = 8 * a := (Nat.mul_div_cancel' h8M).symm
    have ht_eq : t = 3 * a := rfl; have hc_eq : c = 4 * a := by omega
    have htB_ge : 3 * a + 4 * a ≤ tB := by
      rw [← ht_eq, ← hc_eq]; exact Nat.le_add_right _ _
    have hdrop : (3 * a + 4 * a) * (kB + 1) ≤ tB * (kB + 1) :=
      Nat.mul_le_mul_right _ htB_ge
    have ha16 : 16 ≤ a := by omega
    have had : 16 ≤ a * d := by nlinarith
    have hcore : 8 * a * (kB + 1) < 3 * a * (k + 1) + (3 * a + 4 * a) * (kB + 1) := by
      dsimp only [k, kB]; rw [hM_eq]; nlinarith
    rw [hM_eq, ht_eq]; linarith [hdrop, hcore]
  obtain ⟨⟨u, w⟩, huw0, hTuw0⟩ := exists_ne_zero_ker_of_finrank_lt T hfin_lt
  set A := extCoeffPolyLM F t k u; set B := extCoeffPolyLM F tB kB w
  have hpoly_eq : ∀ l < M, ∑ l₁ ∈ Finset.range (l + 1),
      extSubCoeffPolyLM F t k l₁ u * W_poly (l - l₁) =
      extSubCoeffPolyLM F tB kB l w := fun l hl ↦ by
    have hD_deg : (∑ l₁ ∈ Finset.range (l + 1),
        extSubCoeffPolyLM F t k l₁ u * W_poly (l - l₁) -
        extSubCoeffPolyLM F tB kB l w).natDegree ≤ kB := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_extSubCoeffPolyLM_le tB kB l w))
      refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
      rw [Finset.mem_range] at hl₁
      have h1 := natDegree_extSubCoeffPolyLM_le t k l₁ u
      have h2 := hW_deg (l - l₁) (by omega)
      exact (natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans
        (by dsimp only [k, kB]; ring_nf; exact le_rfl))
    apply sub_eq_zero.mp; ext j; rw [coeff_zero]
    by_cases hj : j < kB + 1
    · exact congrFun hTuw0 (⟨l, hl⟩, ⟨j, hj⟩)
    · exact coeff_eq_zero_of_natDegree_lt (hD_deg.trans_lt (by omega))
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ fieldTraceVal F p b (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hvan : ∀ α ∈ Finset.univ \ S, ∀ l < M,
      (hasseDeriv l (A * (Fpoly - E * G) - B)).eval α = 0 := fun α hα l hl ↦ by
    have hrα : r α = fieldTraceVal F p b (g.eval α) := by simpa [S] using (Finset.mem_sdiff.mp hα).2
    have hFEG : ∀ l₂ < M, (hasseDeriv l₂ (Fpoly - E * G)).eval α = (W_poly l₂).eval α :=
      fun l₂ hl₂ ↦ by
        rw [map_sub, eval_sub, hsol.eval_eq α l₂ hl₂]
        have hEG : (hasseDeriv l₂ (E * G)).eval α = (hasseDeriv l₂ E).eval α * G.eval α +
            ∑ l₁ ∈ Finset.range l₂,
              (extBaseLambdaSubPoly (c + 1) l₁ E_coeff).eval α *
                (hasseDeriv (l₂ - l₁) G).eval α := by
          rw [eval_hasseDeriv_mul_range, Finset.sum_range_succ, Nat.sub_self, hasseDeriv_zero',
            add_comm]
          congr 1; refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_; rw [Finset.mem_range] at hl₁
          rw [eval_hasseDeriv_eq_extBaseLambdaSubPoly (hl₁.trans (hl₂.trans hM_lt_q)) hE_sum]
        rw [hEG, hrα, show G.eval α = fieldTraceVal F p b (g.eval α) by
          dsimp only [G]; rw [eval_comp, eval_fieldTracePoly]]
        dsimp only [W_poly]; rw [eval_sub, eval_finsetSum]; simp only [eval_mul]; ring
    rw [map_sub, eval_sub]
    have hsum : (hasseDeriv l (A * (Fpoly - E * G))).eval α = (hasseDeriv l B).eval α := by
      calc (hasseDeriv l (A * (Fpoly - E * G))).eval α
          = ∑ l₁ ∈ Finset.range (l + 1),
              (hasseDeriv l₁ A).eval α * (hasseDeriv (l - l₁) (Fpoly - E * G)).eval α :=
            eval_hasseDeriv_mul_range l A (Fpoly - E * G) α
        _ = ∑ l₁ ∈ Finset.range (l + 1),
              (extSubCoeffPolyLM F t k l₁ u).eval α * (W_poly (l - l₁)).eval α :=
            Finset.sum_congr rfl fun l₁ hl₁ ↦ by
              rw [Finset.mem_range] at hl₁
              rw [eval_hasseDeriv_extCoeffPolyLM (by omega) u α, hFEG (l - l₁) (by omega)]
        _ = (∑ l₁ ∈ Finset.range (l + 1),
              extSubCoeffPolyLM F t k l₁ u * W_poly (l - l₁)).eval α := by
            simp only [eval_finsetSum, eval_mul]
        _ = (extSubCoeffPolyLM F tB kB l w).eval α := by rw [hpoly_eq l hl]
        _ = (hasseDeriv l B).eval α :=
            (eval_hasseDeriv_extCoeffPolyLM (hl.trans hM_lt_q) w α).symm
    rw [hsum, sub_self]
  have ht_pos : 0 < t := by dsimp only [t]; omega
  obtain ⟨hA_deg, hpdegA, -, hA_inj⟩ := extCoeffPolyLM_props ht_pos hk_lt_q u
  obtain ⟨hB_deg, hpdegB, -, hB_inj⟩ :=
    extCoeffPolyLM_props (by dsimp only [tB]; exact Nat.add_pos_right _ (Nat.succ_pos _)) hkB_lt_q w
  have hG_deg_le : G.natDegree ≤ d * (q / p) := by
    by_cases hg0 : g.natDegree = 0
    · dsimp only [G]; rw [eq_C_of_natDegree_eq_zero hg0, comp_C, natDegree_C]; exact Nat.zero_le _
    · rw [(natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := p) hp2 hb1
        (Nat.pos_of_ne_zero hg0)).1, pow_pred_eq_div hp.pos hcard hb1]
      exact Nat.mul_le_mul_right _ hg_deg
  have hFEG_deg : (Fpoly - E * G).natDegree ≤ c * q + d * (q / p) + 2 * e := by
    have hF_eq := hsol.natDegree_Fpoly; have hE_eq := hsol.natDegree_E
    refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_mul_le).trans ?_))
    · rw [hF_eq]
      change d * (q / p) + c * q + hstar ≤ c * q + d * (q / p) + 2 * e
      rw [add_comm (d * (q / p)) (c * q)]
      exact Nat.add_le_add_left hhstar _
    · rw [hE_eq]
      change c * q + hstar + G.natDegree ≤ c * q + d * (q / p) + 2 * e
      calc c * q + hstar + G.natDegree
          ≤ c * q + hstar + d * (q / p) := Nat.add_le_add_left hG_deg_le _
        _ = c * q + d * (q / p) + hstar := by ring
        _ ≤ c * q + d * (q / p) + 2 * e := Nat.add_le_add_left hhstar _
  have hAFEG_deg : (A * (Fpoly - E * G)).natDegree < tB * q := by
    have h2e_lt : 2 * e < q / p := by
      have hqp : q = p * (q / p) := (Nat.mul_div_cancel' hp_dvd).symm
      exact Nat.lt_of_mul_lt_mul_left (by nlinarith : p * (2 * e) < p * (q / p))
    have hrem_lt := rem_add_lt_card_of_lt_div (d := d) hp.pos hp_dvd h2e_lt
    have htB_eq : tB * q = t * q + c * q + (d / p) * q + q := by dsimp only [tB]; ring
    refine (natDegree_mul_le).trans_lt ?_; rw [htB_eq]
    calc A.natDegree + (Fpoly - E * G).natDegree
        < t * q + (c * q + d * (q / p) + 2 * e) := Nat.add_lt_add_of_lt_of_le hA_deg hFEG_deg
      _ = t * q + c * q + (d / p) * q + ((d % p) * (q / p) + 2 * e) := by
          rw [nat_mul_div_split hp_dvd]; ring
      _ < t * q + c * q + (d / p) * q + q := by omega
  have htB_lt_roots : tB * q < (q - S.card) * M :=
    (algBp_tB_mul_lt_roots hp hcard hd1 hε hd_bound he).trans_le
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hSe q))
  have hdiff_deg : (A * (Fpoly - E * G) - B).natDegree < (Finset.univ \ S).card * M := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
    exact ((natDegree_sub_le _ _).trans_lt (max_lt hAFEG_deg hB_deg)).trans htB_lt_roots
  have hAB_eq : A * (Fpoly - E * G) = B :=
    sub_eq_zero.mp (eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt hvan hdiff_deg)
  have hA_ne0 : A ≠ 0 := fun hA0 ↦ huw0 (Prod.ext (hA_inj hA0)
    (hB_inj (show B = 0 by rw [← hAB_eq, hA0, zero_mul])))
  exact ⟨A, B, hA_ne0, hpdegA, hpdegB, hAB_eq⟩

private lemma algBp_degree_mod_contradiction {F : Type*} [Field F] [Fintype F]
    {p b d e : ℕ} {ε : ℝ} (hp : p.Prime) (hcard : Fintype.card F = p ^ b) (hndvd : ¬ p ∣ d)
    (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / (4 * (p : ℝ)) - ε) * Fintype.card F)
    {A B P Fpoly : F[X]} (hA0 : A ≠ 0)
    (hpdegA : pdeg F A ≤ e + 4 * d * algBp_M d ε)
    (hpdegB : pdeg F B ≤ 3 * e + 5 * d * algBp_M d ε)
    (hAB : A * P = B) (hPF : P.natDegree = Fpoly.natDegree)
    {hstar : ℕ} (hhstar : hstar ≤ 2 * e)
    (hFdeg : Fpoly.natDegree = d * (Fintype.card F / p) + algBp_c d ε * Fintype.card F + hstar) :
    False := by
  set q := Fintype.card F
  have hd1 : 1 ≤ d := by
    by_contra h0; exact hndvd (by rw [show d = 0 by omega]; exact dvd_zero p)
  obtain ⟨-, hp_dvd, -, h4pe, -, -, -, -, -⟩ := algBp_basic_bounds hp hcard hd1 hε hd_bound he
  obtain ⟨hk1, hk2⟩ := algBp_k_bounds hp hcard hd1 hε hd_bound he
  have hqp : q = p * (q / p) := (Nat.mul_div_cancel' hp_dvd).symm
  have hd_mod_pos : 1 ≤ d % p := by
    by_contra h0; exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
  have hA_mod_lt : 4 * (A.natDegree % q) < q / p := by
    have hA_mod := (natDegree_mod_card_le_pdeg F A).trans hpdegA
    exact Nat.lt_of_mul_lt_mul_left (by nlinarith : p * (4 * (A.natDegree % q)) < p * (q / p))
  have hB_mod_lt : 4 * (B.natDegree % q) < 3 * (q / p) := by
    have hB_mod := (natDegree_mod_card_le_pdeg F B).trans hpdegB
    exact Nat.lt_of_mul_lt_mul_left (by nlinarith : p * (4 * (B.natDegree % q)) < p * (3 * (q / p)))
  have h2hstar : 2 * hstar < q / p :=
    Nat.lt_of_mul_lt_mul_left (by nlinarith : p * (2 * hstar) < p * (q / p))
  have hF_mod : Fpoly.natDegree % q = (d % p) * (q / p) + hstar := by
    have hF_split : Fpoly.natDegree =
        q * (d / p + algBp_c d ε) + ((d % p) * (q / p) + hstar) := by
      rw [hFdeg, nat_mul_div_split hp_dvd]; ring
    rw [hF_split, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (rem_add_lt_card_of_lt_div hp.pos hp_dvd (by omega))]
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [hPF, hFdeg]
    have hqp_pos : 0 < q / p := Nat.pos_of_mul_pos_left (by rw [← hqp]; exact Fintype.card_pos)
    have := Nat.mul_pos hd1 hqp_pos; omega)
  have hB_deg : B.natDegree = A.natDegree + Fpoly.natDegree := by
    rw [← hAB, natDegree_mul hA0 hP0, hPF]
  have hsum_lt : A.natDegree % q + Fpoly.natDegree % q < q := by
    rw [hF_mod]
    have := rem_add_lt_card_of_lt_div (d := d) hp.pos hp_dvd
      (by omega : hstar + A.natDegree % q < q / p)
    omega
  have hB_mod_eq : B.natDegree % q = A.natDegree % q + Fpoly.natDegree % q := by
    have hdivA := Nat.div_add_mod A.natDegree q; have hdivF := Nat.div_add_mod Fpoly.natDegree q
    have hsplit : B.natDegree = q * (A.natDegree / q + Fpoly.natDegree / q) +
        (A.natDegree % q + Fpoly.natDegree % q) := by rw [hB_deg]; nlinarith
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]
  have hF_ge : q / p ≤ Fpoly.natDegree % q := by
    rw [hF_mod]; have := Nat.mul_le_mul_right (q / p) hd_mod_pos; omega
  omega

/-- **Correctness of `Algorithm B_p`**: over a finite field `F` of prime characteristic `p` and
cardinality `p ^ b`, if `¬ p ∣ d`, `d ≤ ε / (16 * p) * √q`, `e ≤ (1 / (4 * p) - ε) * q`, and `g`
has degree at most `d` whose trace evaluation is within Hamming distance `e` of `r`, then
`algBp F p d e ε r = C (g.coeff d) * X ^ d`. -/
theorem algBp_eq_monomial {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p b d e : ℕ}
    {ε : ℝ} (hp : p.Prime) (hF : ringChar F = p) (hcard : Fintype.card F = p ^ b)
    (hndvd : ¬ p ∣ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / (4 * (p : ℝ)) - ε) * Fintype.card F)
    {g : F[X]} (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ fieldTraceVal F p b (g.eval α)) : ℝ) ≤ e) :
    algBp F p d e ε r = C (g.coeff d) * X ^ d := by
  set q := Fintype.card F
  have hp2 : 2 ≤ p := hp.two_le; have hq_pos : 0 < q := Fintype.card_pos
  have hd1 : 1 ≤ d := by
    by_contra h0; exact hndvd (by rw [show d = 0 by omega]; exact dvd_zero p)
  obtain ⟨hb1, hp_dvd, -, -, -, hM128, -, -, -⟩ := algBp_basic_bounds hp hcard hd1 hε hd_bound he
  have h2c := two_mul_algBp_c d ε; have hc_pos : 1 ≤ algBp_c d ε := by omega
  have hpow_div := pow_pred_eq_div hp.pos hcard hb1
  have hqp_pos : 0 < q / p :=
    Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hp_dvd]; exact hq_pos)
  set G : F[X] := (fieldTracePoly F p b).comp g
  by_cases hcoeff : g.coeff d = 0
  · rw [hcoeff, map_zero, zero_mul, algBp, dite_eq_right]
    rintro ⟨hstar, hhstar, E, Fpoly, U, hsol⟩
    obtain ⟨A, B, hA0, hpdegA, hpdegB, hAB⟩ :=
      exists_algBp_relation hp hF hcard hndvd hε hd_bound he hg_deg hr hhstar hsol
    have hG_deg_lt : G.natDegree < d * (q / p) := by
      by_cases hg0 : g.natDegree = 0
      · dsimp only [G]; rw [eq_C_of_natDegree_eq_zero hg0, comp_C, natDegree_C]
        exact Nat.mul_pos hd1 hqp_pos
      · have hg_lt : g.natDegree < d := lt_of_le_of_ne hg_deg fun heq ↦
          leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg0))
            (by rw [leadingCoeff, heq, hcoeff])
        rw [(natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := p) hp2 hb1
          (Nat.pos_of_ne_zero hg0)).1, hpow_div]
        exact Nat.mul_lt_mul_of_pos_right hg_lt hqp_pos
    have hEG_lt : (E * G).natDegree < Fpoly.natDegree := by
      have h1 := natDegree_mul_le (p := E) (q := G)
      have hE_eq := hsol.natDegree_E; have hF_eq := hsol.natDegree_Fpoly
      dsimp only [q] at hG_deg_lt ⊢; omega
    exact algBp_degree_mod_contradiction hp hcard hndvd hε hd_bound he hA0 hpdegA hpdegB hAB
      (natDegree_sub_eq_left_of_natDegree_lt hEG_lt) hhstar hsol.natDegree_Fpoly
  · have hex := exists_algBpSolution_of_coeff_ne_zero hp hF hcard hndvd hε hd_bound he hg_deg
      hcoeff hr
    rw [algBp, dite_eq_left hex]
    set hstar := hex.choose; set hhstar : hstar ≤ 2 * e := hex.choose_spec.1
    set E := hex.choose_spec.2.choose; set Fpoly := hex.choose_spec.2.choose_spec.choose
    set U := hex.choose_spec.2.choose_spec.choose_spec.choose
    have hsol : IsAlgBpSolution F p d e ε r hstar E Fpoly U :=
      hex.choose_spec.2.choose_spec.choose_spec.choose_spec
    obtain ⟨A, B, hA0, hpdegA, hpdegB, hAB⟩ :=
      exists_algBp_relation hp hF hcard hndvd hε hd_bound he hg_deg hr hhstar hsol
    have hg_eq_d : g.natDegree = d := le_antisymm hg_deg (le_natDegree_of_ne_zero hcoeff)
    have hG_deg_lc := natDegree_and_leadingCoeff_fieldTracePoly_comp (F := F) (p := p) hp2 hb1
      (by omega : 1 ≤ g.natDegree)
    have hG_deg : G.natDegree = d * (q / p) := by rw [hG_deg_lc.1, hg_eq_d, hpow_div]
    have hE_ne0 : E ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
      rw [hsol.natDegree_E]; exact Nat.add_pos_left (Nat.mul_pos hc_pos hq_pos) _)
    have hG_ne0 : G ≠ 0 := fun h0 ↦ by
      have hlc := hG_deg_lc.2; change G.leadingCoeff = g.leadingCoeff ^ p ^ (b - 1) at hlc
      rw [h0, leadingCoeff_zero, eq_comm, pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)] at hlc
      exact hcoeff (by rwa [← hg_eq_d])
    have hEG_deg : (E * G).natDegree = Fpoly.natDegree := by
      rw [natDegree_mul hE_ne0 hG_ne0, hsol.natDegree_E, hG_deg, hsol.natDegree_Fpoly]; ring
    have hdiff_lt : (Fpoly - E * G).natDegree < Fpoly.natDegree :=
      lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le le_rfl hEG_deg.le)) fun hPF ↦
        algBp_degree_mod_contradiction hp hcard hndvd hε hd_bound he hA0 hpdegA hpdegB hAB hPF
          hhstar hsol.natDegree_Fpoly
    have hcoeff_diff := coeff_eq_zero_of_natDegree_lt hdiff_lt
    rw [coeff_sub, sub_eq_zero] at hcoeff_diff
    have hlc_eq : Fpoly.leadingCoeff = E.leadingCoeff * G.leadingCoeff := by
      change Fpoly.coeff Fpoly.natDegree = E.leadingCoeff * G.leadingCoeff
      rw [hcoeff_diff, ← hEG_deg]; exact leadingCoeff_mul E G
    have hpow_lc : (Fpoly.leadingCoeff / E.leadingCoeff) ^ p = g.coeff d := by
      rw [hlc_eq, mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hE_ne0), hG_deg_lc.2,
        show g.leadingCoeff = g.coeff d by rw [leadingCoeff, hg_eq_d], hpow_div, ← pow_mul,
        Nat.div_mul_cancel hp_dvd, FiniteField.pow_card]
    dsimp only; rw [hpow_lc]

/-- **Correctness of `Algorithm C_p`**: over a finite field `F` of prime characteristic `p` and
cardinality `p ^ b`, if `d ≤ ε / (16 * p) * √q`, `e ≤ (1 / (4 * p) - ε) * q`, and `g` has degree
at most `d` with all nonzero-coefficient monomial degrees coprime to `p` whose trace evaluation is
within Hamming distance `e` of `r`, then `algCp F p b d e ε r = g`. -/
theorem algCp_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p b d e : ℕ} {ε : ℝ}
    (hp : p.Prime) (hF : ringChar F = p) (hcard : Fintype.card F = p ^ b) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / (4 * (p : ℝ)) - ε) * Fintype.card F)
    {g : F[X]} (hg_deg : g.natDegree ≤ d) (hg_cop : ∀ n, g.coeff n ≠ 0 → Nat.Coprime n p)
    {r : F → F} (hr : (hammingDist r (fun α ↦ fieldTraceVal F p b (g.eval α)) : ℝ) ≤ e) :
    algCp F p b d e ε r = g := by
  induction d generalizing g r with
  | zero =>
    rw [algCp_zero]; ext n; rcases n with _ | k
    · by_contra h0
      have hcop := hg_cop 0 (Ne.symm h0)
      rw [Nat.coprime_zero_left] at hcop; exact hp.ne_one hcop
    · exact (coeff_eq_zero_of_natDegree_lt (hg_deg.trans_lt (Nat.succ_pos k))).symm
  | succ k ih =>
    have hk_bound : (k : ℝ) ≤ ε / (16 * (p : ℝ)) * Real.sqrt (Fintype.card F) :=
      (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)).trans hd_bound
    rw [algCp_succ]; split_ifs with hdvd
    · have hg_deg' : g.natDegree ≤ k :=
        natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
          by_cases hnk : n = k + 1
          · subst hnk; by_contra h0
            have hcop := hg_cop (k + 1) h0
            have hdvd1 : p ∣ 1 := by
              have := Nat.dvd_gcd hdvd dvd_rfl; rwa [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
            exact hp.not_dvd_one hdvd1
          · exact coeff_eq_zero_of_natDegree_lt (hg_deg.trans_lt (by omega))
      exact ih hk_bound hg_deg' hg_cop hr
    · set mon := algBp F p (k + 1) e ε r
      have hmon : mon = C (g.coeff (k + 1)) * X ^ (k + 1) :=
        algBp_eq_monomial hp hF hcard hdvd hε hd_bound he hg_deg hr
      have hg'_deg : (g - mon).natDegree ≤ k :=
        natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
          by_cases hnk : n = k + 1
          · simp [hnk, hmon]
          · have hg0 : g.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hg_deg.trans_lt (by omega))
            have hm0 : mon.coeff n = 0 := by
              rw [hmon, coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
            rw [coeff_sub, hg0, hm0, sub_zero]
      have hg'_cop : ∀ n, (g - mon).coeff n ≠ 0 → Nat.Coprime n p := fun n hn ↦ by
        by_cases hnk : n = k + 1
        · simp [hnk, hmon] at hn
        · have hm0 : mon.coeff n = 0 := by
            rw [hmon, coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          rw [coeff_sub, hm0, sub_zero] at hn; exact hg_cop n hn
      have htrace_sub : (fun α ↦ fieldTraceVal F p b ((g - mon).eval α)) =
          (fun α ↦ fieldTraceVal F p b (g.eval α) - fieldTraceVal F p b (mon.eval α)) := by
        ext α
        have hadd := fieldTraceVal_add_of_ringChar hF b ((g - mon).eval α) (mon.eval α)
        rw [← eval_add, sub_add_cancel] at hadd; exact eq_sub_of_add_eq hadd.symm
      have hr' : (hammingDist (fun α ↦ r α - fieldTraceVal F p b (mon.eval α))
          (fun α ↦ fieldTraceVal F p b ((g - mon).eval α)) : ℝ) ≤ e := by
        rw [htrace_sub]
        change (hammingDist (r - fun α ↦ fieldTraceVal F p b (mon.eval α))
          ((fun α ↦ fieldTraceVal F p b (g.eval α)) -
            fun α ↦ fieldTraceVal F p b (mon.eval α)) : ℝ) ≤ e
        rw [hammingDist_sub_right r (fun α ↦ fieldTraceVal F p b (g.eval α))
          (fun α ↦ fieldTraceVal F p b (mon.eval α))]
        exact hr
      have hih := ih hk_bound hg'_deg hg'_cop hr'
      change mon + algCp F p b k e ε (fun α ↦ r α - fieldTraceVal F p b (mon.eval α)) = g
      rw [hih]; ring

end AlgBpProof

end Papers.arxiv_2601_07137
