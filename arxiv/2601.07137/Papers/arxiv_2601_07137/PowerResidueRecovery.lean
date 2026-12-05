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
# Appendix B: `m`-th Power Residue Character Recovery (`Algorithm A_m`)

Formalizes Appendix B (`Algorithm A_m` for recovering a monic `m`-th power-free polynomial from
noisy `m`-th power residue character evaluations, `main.tex`
lines 2112–2192) of Swastik Kopparty, *Recovering polynomials over finite fields from noisy
character values* (`arXiv:2601.07137v1`).

## Main declarations

* **Algorithm `A_m` parameters and linear-system predicates**:
  - `Papers.arxiv_2601_07137.algAm_M`, `Papers.arxiv_2601_07137.algAm_M_def`
  - `Papers.arxiv_2601_07137.algAm_c`, `Papers.arxiv_2601_07137.algAm_c_def`
  - `Papers.arxiv_2601_07137.algAm_h`, `Papers.arxiv_2601_07137.algAm_h_def`
  - `Papers.arxiv_2601_07137.algAm_D`, `Papers.arxiv_2601_07137.algAm_D_def`
  - `Papers.arxiv_2601_07137.algAm_u`, `Papers.arxiv_2601_07137.algAm_u_def`
  - `Papers.arxiv_2601_07137.IsAlgAmStepSolution`,
    `Papers.arxiv_2601_07137.isAlgAmStepSolution_iff`
  - `Papers.arxiv_2601_07137.InAlgAmInterval`,
    `Papers.arxiv_2601_07137.inAlgAmInterval_iff`
* **Recovery algorithm and correctness theorem**:
  - `Papers.arxiv_2601_07137.algAm`, `Papers.arxiv_2601_07137.algAm_eq`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`), Appendix B (lines 2112–2192).

## Formalization Notes

Appendix B (`main.tex` lines 2157–2158, 2175, 2181–2183) states
`pdeg(A_ν) ≤ e` (omitting `+ 4(m - 1)dM`), omits `+ ν M μ_g` (or `+ M μ_g` when `G^ν` is replaced
by `g^{ν(q - 1)/m + M}`) in the multiplicity equation, and uses the unshifted open window
`(-(1/12 - ε)q, (3/12 - ε)q) mod q` while claiming `[-e, 3e + O(dM)] ⊆ (-(1/12 - ε)q,
(3/12 - ε)q)`. Both the interval test and inclusion fail under Appendix B's assumptions (see
`README.md#formalization-notes` and `algAm_step4_interval_counterexample` in `Errata.lean`).
`InAlgAmInterval` shifts
Step 4 to the open interval `(-(1/12 - ε/2)q, (3/12 - ε/2)q) mod q` (width `(1/3 - ε)q`), keeping
the `e + O(mdM)` and `3e + O(mdM)` remainder shifts inside the modular uniqueness window.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Appendix B: `Algorithm A_m` definitions -/

section AlgAmDefs

/-- Multiplicity parameter `M = 8 * ceil(2 * m * d / ε)` for the `m`-th power residue recovery
algorithm. -/
noncomputable def algAm_M (m d : ℕ) (ε : ℝ) : ℕ :=
  8 * Nat.ceil ((2 * (m : ℝ) * d) / ε)

/-- Definitional unfolding of `algAm_M`. -/
theorem algAm_M_def (m d : ℕ) (ε : ℝ) :
    algAm_M m d ε = 8 * Nat.ceil ((2 * (m : ℝ) * d) / ε) := by
  simp only [algAm_M]

/-- Base-`Λ` degree parameter `c = M / 2` for the error-locator pseudopolynomial in the `m`-th
power residue recovery algorithm. -/
noncomputable def algAm_c (m d : ℕ) (ε : ℝ) : ℕ :=
  algAm_M m d ε / 2

/-- Definitional unfolding of `algAm_c`. -/
theorem algAm_c_def (m d : ℕ) (ε : ℝ) : algAm_c m d ε = algAm_M m d ε / 2 := by
  simp only [algAm_c]

/-- Pseudodegree bound `h = 2 * e` for the error-locator pseudopolynomial in the `m`-th power
residue recovery algorithm. -/
def algAm_h (e : ℕ) : ℕ :=
  2 * e

/-- Definitional unfolding of `algAm_h`. -/
theorem algAm_h_def (e : ℕ) : algAm_h e = 2 * e := by
  simp only [algAm_h]

/-- Degree bound `D = d * ((q - 1) / m * (m - 1) + M) + c * q` on `F_ν` in the `m`-th power
residue recovery algorithm. -/
noncomputable def algAm_D (q m d : ℕ) (ε : ℝ) : ℕ :=
  d * ((q - 1) / m * (m - 1) + algAm_M m d ε) + algAm_c m d ε * q

/-- Definitional unfolding of `algAm_D`. -/
theorem algAm_D_def (q m d : ℕ) (ε : ℝ) :
    algAm_D q m d ε = d * ((q - 1) / m * (m - 1) + algAm_M m d ε) + algAm_c m d ε * q := by
  simp only [algAm_D]

/-- Degree bound `u = 2 * e + (m - 1) * d * M` on `U_{ν,l}` in the `m`-th power residue recovery
algorithm. -/
noncomputable def algAm_u (m d e : ℕ) (ε : ℝ) : ℕ :=
  2 * e + (m - 1) * d * algAm_M m d ε

/-- Definitional unfolding of `algAm_u`. -/
theorem algAm_u_def (m d e : ℕ) (ε : ℝ) :
    algAm_u m d e ε = 2 * e + (m - 1) * d * algAm_M m d ε := by
  simp only [algAm_u]

/-- A nonzero solution `(Fpoly, U)` at power index `ν` to the linear system of the `m`-th power
residue character recovery algorithm for input `r : F → F`. -/
structure IsAlgAmStepSolution (F : Type*) [Field F] [Fintype F] (m d e : ℕ) (ε : ℝ)
    (r : F → F) (ν : ℕ) (Fpoly : F[X]) (U : ℕ → F[X]) : Prop where
  /-- Not all polynomials `Fpoly, U 0, ..., U (M - 1)` are zero. -/
  not_all_zero : Fpoly ≠ 0 ∨ ∃ l < algAm_M m d ε, U l ≠ 0
  /-- Degree bound `deg(Fpoly) ≤ D`. -/
  natDegree_Fpoly : Fpoly.natDegree ≤ algAm_D (Fintype.card F) m d ε
  /-- Degree bound `deg(U_l) ≤ u` for `l < M`. -/
  natDegree_U : ∀ l < algAm_M m d ε, (U l).natDegree ≤ algAm_u m d e ε
  /-- Linear derivative equations `Fpoly^{[l]}(α) = r(α)^ν * U_l(α)` on `F`. -/
  eval_eq : ∀ α : F, ∀ l < algAm_M m d ε,
    (hasseDeriv l Fpoly).eval α = (r α) ^ ν * (U l).eval α

/-- Characterization of `IsAlgAmStepSolution` in terms of its four defining conditions. -/
theorem isAlgAmStepSolution_iff (F : Type*) [Field F] [Fintype F] (m d e : ℕ) (ε : ℝ)
    (r : F → F) (ν : ℕ) (Fpoly : F[X]) (U : ℕ → F[X]) :
    IsAlgAmStepSolution F m d e ε r ν Fpoly U ↔
      (Fpoly ≠ 0 ∨ ∃ l < algAm_M m d ε, U l ≠ 0) ∧
      Fpoly.natDegree ≤ algAm_D (Fintype.card F) m d ε ∧
      (∀ l < algAm_M m d ε, (U l).natDegree ≤ algAm_u m d e ε) ∧
      (∀ α : F, ∀ l < algAm_M m d ε,
        (hasseDeriv l Fpoly).eval α = (r α) ^ ν * (U l).eval α) :=
  ⟨fun h ↦ ⟨h.not_all_zero, h.natDegree_Fpoly, h.natDegree_U, h.eval_eq⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Interval membership modulo `q` used to extract irreducible factor multiplicities:
`x ∈ q * ℤ + (-(1/12 - ε/2) * q, (3/12 - ε/2) * q)`. -/
def InAlgAmInterval (q : ℕ) (ε : ℝ) (x : ℤ) : Prop :=
  ∃ z : ℤ, -((1 / 12 - ε / 2) * (q : ℝ)) < ((x - z * (q : ℤ) : ℤ) : ℝ) ∧
    ((x - z * (q : ℤ) : ℤ) : ℝ) < (3 / 12 - ε / 2) * (q : ℝ)

/-- Definitional characterization of `InAlgAmInterval`. -/
theorem inAlgAmInterval_iff (q : ℕ) (ε : ℝ) (x : ℤ) :
    InAlgAmInterval q ε x ↔
      ∃ z : ℤ, -((1 / 12 - ε / 2) * (q : ℝ)) < ((x - z * (q : ℤ) : ℤ) : ℝ) ∧
        ((x - z * (q : ℤ) : ℤ) : ℝ) < (3 / 12 - ε / 2) * (q : ℝ) :=
  Iff.rfl

/-- Recovery algorithm for noisy `m`-th power residue character evaluations `r : F → F`:
for each `ν ∈ {1, ..., m - 1}`, selects a linear-system solution `F_ν`, collects all monic
irreducible factors `H` dividing at least one `F_ν`, selects the multiplicity
`μ_H ∈ {0, ..., m - 1}` satisfying the modular interval test for all `1 ≤ ν < m`, and returns
`∏ H, H ^ μ_H`. -/
noncomputable def algAm (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d e : ℕ) (ε : ℝ)
    (r : F → F) : F[X] :=
  let Fsol : ℕ → F[X] := fun ν ↦
    @dite F[X] (∃ Fpoly U, IsAlgAmStepSolution F m d e ε r ν Fpoly U)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
  let factorsSet : Finset F[X] :=
    (Finset.Ico 1 m).biUnion fun ν ↦
      (UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).toFinset
  let multOf : F[X] → ℕ := fun H ↦
    @dite ℕ (∃ μ ∈ Finset.range m, ∀ ν ∈ Finset.Ico 1 m,
      InAlgAmInterval (Fintype.card F) ε
        (((UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).count H : ℤ) -
          ((ν * μ * ((Fintype.card F - 1) / m) : ℕ) : ℤ)))
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
  ∏ H ∈ factorsSet, H ^ multOf H

end AlgAmDefs

/-! ### Proof of correctness for `Algorithm A_m` -/

section AlgAmProof

private lemma eight_dvd_algAm_M (m d : ℕ) (ε : ℝ) : 8 ∣ algAm_M m d ε := dvd_mul_right 8 _

private lemma two_mul_algAm_c (m d : ℕ) (ε : ℝ) : 2 * algAm_c m d ε = algAm_M m d ε :=
  Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 8) (eight_dvd_algAm_M m d ε))

private lemma algAm_basic_bounds {q m d e : ℕ} {ε : ℝ} (hq : 0 < q) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 12 - ε) * q) :
    ε ≤ 1 / 12 ∧ 16 * (m : ℝ) ^ 2 ≤ ε * Real.sqrt q ∧ 192 * (m : ℝ) ^ 2 ≤ Real.sqrt q ∧
      384 ≤ algAm_M m d ε ∧ 16 * (m : ℝ) * d ≤ ε * algAm_M m d ε ∧
      (algAm_M m d ε : ℝ) < 16 * (m : ℝ) * d / ε + 8 ∧ (algAm_M m d ε : ℝ) < (q : ℝ) / 100 := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have hε_le : ε ≤ 1 / 12 := by
    have := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg e).trans he) hq'; linarith
  have h16m2 : 16 * (m : ℝ) ^ 2 ≤ ε * Real.sqrt q := by
    have h1 := mul_le_mul_of_nonneg_left hd_bound (show (0 : ℝ) ≤ 16 * (m : ℝ) ^ 2 by positivity)
    have h2 : 16 * (m : ℝ) ^ 2 * (ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q) = ε * Real.sqrt q := by
      field_simp
    nlinarith
  have hsqrt : 192 * (m : ℝ) ^ 2 ≤ Real.sqrt q := by nlinarith [Real.sqrt_nonneg q]
  have hceil_ge : 48 ≤ Nat.ceil ((2 * (m : ℝ) * d) / ε) := by
    by_contra hlt
    have h1 : (48 : ℝ) ≤ (2 * (m : ℝ) * d) / ε := by rw [le_div_iff₀ hε]; nlinarith
    have h2 : ((Nat.ceil ((2 * (m : ℝ) * d) / ε) : ℕ) : ℝ) < 48 := by
      exact_mod_cast (by omega : Nat.ceil ((2 * (m : ℝ) * d) / ε) < 48)
    linarith [Nat.le_ceil ((2 * (m : ℝ) * d) / ε)]
  have hM384 : 384 ≤ algAm_M m d ε := by dsimp only [algAm_M]; omega
  have h16md : 16 * (m : ℝ) * d ≤ ε * algAm_M m d ε := by
    dsimp only [algAm_M]; rw [Nat.cast_mul, Nat.cast_ofNat]
    have := (div_le_iff₀ hε).mp (Nat.le_ceil ((2 * (m : ℝ) * d) / ε)); nlinarith
  have hM_lt : (algAm_M m d ε : ℝ) < 16 * (m : ℝ) * d / ε + 8 := by
    dsimp only [algAm_M]; rw [Nat.cast_mul, Nat.cast_ofNat]
    have hcl := Nat.ceil_lt_add_one (show 0 ≤ (2 * (m : ℝ) * d) / ε by positivity)
    linarith [mul_lt_mul_of_pos_left hcl (by norm_num : (0 : ℝ) < 8),
      show (8 : ℝ) * ((2 * (m : ℝ) * d) / ε + 1) = 16 * (m : ℝ) * d / ε + 8 by ring]
  have h16md_eps : 16 * (m : ℝ) * d / ε ≤ Real.sqrt q / (m : ℝ) := by
    rw [div_le_iff₀ hε]
    have h1 := mul_le_mul_of_nonneg_left hd_bound (show (0 : ℝ) ≤ 16 * (m : ℝ) by positivity)
    have h2 : 16 * (m : ℝ) * (ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q) =
        Real.sqrt q / (m : ℝ) * ε := by field_simp
    linarith
  have hM_q100 : (algAm_M m d ε : ℝ) < (q : ℝ) / 100 := by
    have h768 : (768 : ℝ) ≤ Real.sqrt q := by nlinarith
    have hsq_le : Real.sqrt q ≤ (q : ℝ) / 768 := by nlinarith
    have h1 : Real.sqrt q / (m : ℝ) ≤ Real.sqrt q / 2 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg q) (by norm_num) hm_r
    have hq_big : (589824 : ℝ) ≤ q := by nlinarith
    linarith
  exact ⟨hε_le, h16m2, hsqrt, hM384, h16md, hM_lt, hM_q100⟩

private lemma algAm_product_bounds {q m d e : ℕ} {ε : ℝ} (hq : 0 < q) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 12 - ε) * q) :
    (m : ℝ) < ε * q ∧ (m : ℝ) * d * algAm_M m d ε < 1 / 12 * ε * q ∧
      4 * ((m : ℝ) - 1) * d * algAm_M m d ε + (7 / 8 : ℝ) * algAm_M m d ε +
        ((m : ℝ) - 1) ^ 2 * algAm_M m d ε < 1 / 2 * ε * q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  obtain ⟨-, h16m2, hsqrt, -, -, hM_lt, -⟩ := algAm_basic_bounds hq hm hd hε hd_bound he
  have hsq_le : Real.sqrt q ≤ (q : ℝ) / 768 := by
    have h768 : (768 : ℝ) ≤ Real.sqrt q := by nlinarith
    nlinarith
  have hprod_sq : 192 * (m : ℝ) ^ 2 * (16 * (m : ℝ) ^ 2) ≤ ε * q := by
    have h1 := mul_le_mul hsqrt h16m2 (by positivity) (Real.sqrt_nonneg q)
    have h2 : Real.sqrt q * (ε * Real.sqrt q) = ε * q := by
      calc Real.sqrt q * (ε * Real.sqrt q) = ε * (Real.sqrt q) ^ 2 := by ring
        _ = ε * q := by rw [hsq]
    linarith
  have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hm_epsq : (m : ℝ) < ε * q := by nlinarith
  have hmdM : (m : ℝ) * d * algAm_M m d ε < 1 / 12 * ε * q := by
    have hdsq : (d : ℝ) ^ 2 ≤ (ε / (16 * (m : ℝ) ^ 2)) ^ 2 * q := by
      have h1 : (d : ℝ) ^ 2 ≤ (ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q) ^ 2 := by nlinarith
      rwa [mul_pow, hsq] at h1
    have h16m2d2 : 16 * (m : ℝ) ^ 2 * (d : ℝ) ^ 2 / ε ≤ ε * q / 64 := by
      have h1 : 16 * (m : ℝ) ^ 2 * (d : ℝ) ^ 2 / ε ≤ ε * q / (16 * (m : ℝ) ^ 2) := by
        rw [div_le_iff₀ hε]
        have ha := mul_le_mul_of_nonneg_left hdsq (show (0 : ℝ) ≤ 16 * (m : ℝ) ^ 2 by positivity)
        have hb : 16 * (m : ℝ) ^ 2 * ((ε / (16 * (m : ℝ) ^ 2)) ^ 2 * q) =
            ε * q / (16 * (m : ℝ) ^ 2) * ε := by field_simp
        linarith
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith))
    have h8md : 8 * (m : ℝ) * d ≤ ε * q / 3072 := by
      have ha := mul_le_mul_of_nonneg_left hd_bound (show (0 : ℝ) ≤ 8 * (m : ℝ) by positivity)
      have hb : 8 * (m : ℝ) * (ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q) =
          ε * Real.sqrt q / (2 * (m : ℝ)) := by field_simp; ring
      have hc : ε * Real.sqrt q / (2 * (m : ℝ)) ≤ ε * Real.sqrt q / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      have hd' := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hε)
      linarith
    have hmul := mul_lt_mul_of_pos_left hM_lt (show (0 : ℝ) < (m : ℝ) * d by positivity)
    have heq : (m : ℝ) * d * (16 * (m : ℝ) * d / ε + 8) =
        16 * (m : ℝ) ^ 2 * (d : ℝ) ^ 2 / ε + 8 * (m : ℝ) * d := by ring
    linarith [mul_pos hε hq']
  have hm2M : (m : ℝ) ^ 2 * algAm_M m d ε < 1 / 12 * ε * q := by
    have h16md_eps : 16 * (m : ℝ) * d / ε ≤ Real.sqrt q / (m : ℝ) := by
      rw [div_le_iff₀ hε]
      have h1 := mul_le_mul_of_nonneg_left hd_bound (show (0 : ℝ) ≤ 16 * (m : ℝ) by positivity)
      have h2 : 16 * (m : ℝ) * (ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q) =
          Real.sqrt q / (m : ℝ) * ε := by field_simp
      linarith
    have hmul := mul_lt_mul_of_pos_left (show (algAm_M m d ε : ℝ) < Real.sqrt q / (m : ℝ) + 8 by
      linarith) (show (0 : ℝ) < (m : ℝ) ^ 2 by positivity)
    have hsimp : (m : ℝ) ^ 2 * (Real.sqrt q / (m : ℝ) + 8) =
        (m : ℝ) * Real.sqrt q + 8 * (m : ℝ) ^ 2 := by field_simp
    have ht1 : (m : ℝ) * Real.sqrt q ≤ ε * q / 16 := by
      have h1 := mul_le_mul_of_nonneg_right (by nlinarith : 16 * (m : ℝ) ≤ ε * Real.sqrt q)
        (Real.sqrt_nonneg q)
      have h2 : ε * Real.sqrt q * Real.sqrt q = ε * q := by
        calc ε * Real.sqrt q * Real.sqrt q = ε * (Real.sqrt q) ^ 2 := by ring
          _ = ε * q := by rw [hsq]
      linarith
    have ht2 : 8 * (m : ℝ) ^ 2 ≤ ε * q / 384 := by nlinarith
    linarith [mul_pos hε hq']
  have htot : 4 * ((m : ℝ) - 1) * d * algAm_M m d ε + (7 / 8 : ℝ) * algAm_M m d ε +
      ((m : ℝ) - 1) ^ 2 * algAm_M m d ε < 1 / 2 * ε * q := by
    have hM0 : (0 : ℝ) ≤ algAm_M m d ε := Nat.cast_nonneg _
    have h1 : 4 * ((m : ℝ) - 1) * d * algAm_M m d ε ≤ 4 * ((m : ℝ) * d * algAm_M m d ε) := by
      linarith [show (0 : ℝ) ≤ (d : ℝ) * algAm_M m d ε by positivity]
    have h2 : ((m : ℝ) - 1) ^ 2 * algAm_M m d ε ≤ (m : ℝ) ^ 2 * algAm_M m d ε :=
      mul_le_mul_of_nonneg_right (by nlinarith) hM0
    have h3 : (7 / 8 : ℝ) * algAm_M m d ε ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ 2 * algAm_M m d ε) := by
      have := mul_le_mul_of_nonneg_right (by nlinarith : (7 / 8 : ℝ) ≤ 1 / 4 * (m : ℝ) ^ 2) hM0
      linarith
    linarith [mul_pos hε hq']
  exact ⟨hm_epsq, hmdM, htot⟩

private lemma algAm_kB_lt_card {q m d e : ℕ} {ε : ℝ} (hq : 0 < q) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 12 - ε) * q) :
    3 * e + 4 * (m - 1) * d * algAm_M m d ε < q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨-, hmdM, -⟩ := algAm_product_bounds hq hm hd hε hd_bound he
  have hdm_r : (((m - 1) * d * algAm_M m d ε : ℕ) : ℝ) ≤ (m : ℝ) * d * algAm_M m d ε := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le m 1))
  rw [show 3 * e + 4 * (m - 1) * d * algAm_M m d ε = 3 * e + 4 * ((m - 1) * d * algAm_M m d ε) by
    ring]
  exact_mod_cast (by nlinarith : 3 * (e : ℝ) + 4 * (((m - 1) * d * algAm_M m d ε : ℕ) : ℝ) < q)

private lemma algAm_step1_exists {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d e ν : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hd : 1 ≤ d) (hε : 0 < ε) (hνm : ν < m)
    (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 12 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ powCharVal F m (g.eval α)) : ℝ) ≤ e) :
    ∃ Fpoly U, IsAlgAmStepSolution F m d e ε r ν Fpoly U := by
  set q := Fintype.card F; set M := algAm_M m d ε; set c := algAm_c m d ε
  set Λ : F[X] := X ^ q - X
  have hq_pos : 0 < q := Fintype.card_pos; have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  obtain ⟨-, -, -, hM384, -, -, hM_q100⟩ := algAm_basic_bounds hq_pos hm hd hε hd_bound he
  have hM_lt_q : M < q := by exact_mod_cast (by linarith : (M : ℝ) < q)
  have h2c := two_mul_algAm_c m d ε
  have h2e_lt_q : 2 * e < q := by exact_mod_cast (by nlinarith : (2 * e : ℝ) < q)
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ powCharVal F m (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hcount : S.card * M < c * (2 * e + 1) := by
    have h1 : S.card * M ≤ e * (2 * c) := by rw [h2c]; exact Nat.mul_le_mul_right M hSe
    nlinarith
  obtain ⟨E_coeff, hE_deg, hE_ne0, hE_van⟩ :=
    exists_sum_mul_pow_vanishing_hasseDeriv h2e_lt_q hcount
  set E : F[X] := ∑ i ∈ Finset.range c, E_coeff i * Λ ^ i
  set w := ν * ((q - 1) / m) + M; set Gν : F[X] := g ^ w; set Fpoly : F[X] := E * Gν
  have hF_deg : Fpoly.natDegree ≤ algAm_D q m d ε := by
    dsimp only [algAm_D]
    have hE_lt := natDegree_baseLambda_sum_lt (by omega : 0 < c) h2e_lt_q hE_deg
    have hG_le : Gν.natDegree ≤ d * ((q - 1) / m * (m - 1) + M) := by
      refine natDegree_pow_le.trans ((Nat.mul_le_mul_left w hg_deg).trans ?_)
      rw [mul_comm w d]; refine Nat.mul_le_mul_left d ?_
      dsimp only [w]; rw [mul_comm ((q - 1) / m)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : ν ≤ m - 1)) M
    exact (natDegree_mul_le).trans
      ((Nat.add_le_add (le_of_lt hE_lt) hG_le).trans (by rw [add_comm]))
  have hexH : ∀ l : ℕ, ∃ H : F[X],
      l < M → H.natDegree ≤ l * g.natDegree - l ∧ hasseDeriv l Gν = H * g ^ (w - l) := fun l ↦ by
    by_cases hl : l < M
    · obtain ⟨H, h1, h2⟩ := exists_hasseDeriv_pow_eq_mul_sub g (j := w) (l := l) (by omega)
      exact ⟨H, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hl⟩
  choose Hfn hHfn using hexH
  let V : ℕ → F[X] := fun l ↦ ∑ l₁ ∈ Finset.range (l + 1),
    extBaseLambdaSubPoly c l₁ E_coeff * Hfn (l - l₁) * g ^ (M - (l - l₁))
  have hV_deg : ∀ l < M, (V l).natDegree ≤ algAm_u m d e ε := fun l hl ↦ by
    dsimp only [algAm_u]
    refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
    rw [Finset.mem_range] at hl₁; dsimp only [Function.comp_def]
    have h1 := natDegree_extBaseLambdaSubPoly_le (t := c) (l := l₁) hE_deg
    have h2 : (Hfn (l - l₁)).natDegree ≤ (l - l₁) * d :=
      (hHfn (l - l₁) (by omega)).1.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hg_deg))
    have h3 : (g ^ (M - (l - l₁))).natDegree ≤ (M - (l - l₁)) * d :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ hg_deg)
    have hsum : (l - l₁) * d + (M - (l - l₁)) * d = d * M := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega), mul_comm]
    have hdm : d * M ≤ (m - 1) * d * M := by
      simpa [mul_assoc] using Nat.mul_le_mul_right (d * M) (by omega : 1 ≤ m - 1)
    calc (extBaseLambdaSubPoly c l₁ E_coeff * Hfn (l - l₁) * g ^ (M - (l - l₁))).natDegree
        ≤ (extBaseLambdaSubPoly c l₁ E_coeff).natDegree + (Hfn (l - l₁)).natDegree +
            (g ^ (M - (l - l₁))).natDegree :=
          (natDegree_mul_le).trans (add_le_add natDegree_mul_le le_rfl)
      _ ≤ 2 * e + ((l - l₁) * d + (M - (l - l₁)) * d) := by
          rw [add_assoc]; exact add_le_add h1 (add_le_add h2 h3)
      _ ≤ 2 * e + (m - 1) * d * algAm_M m d ε := by rw [hsum]; exact Nat.add_le_add_left hdm _
  have hV_eval : ∀ α : F, ∀ l < M, (hasseDeriv l Fpoly).eval α = (r α) ^ ν * (V l).eval α := by
    intro α l hl
    have hev : (hasseDeriv l Fpoly).eval α = (powCharVal F m (g.eval α)) ^ ν * (V l).eval α := by
      dsimp only [Fpoly, V]; rw [eval_hasseDeriv_mul_range, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
      rw [Finset.mem_range] at hl₁
      rw [eval_hasseDeriv_eq_extBaseLambdaSubPoly (by omega : l₁ < q) rfl α,
        (hHfn (l - l₁) (by omega)).2, eval_mul, eval_mul, eval_mul, eval_pow, eval_pow,
        powCharVal_def, show w - (l - l₁) = ν * ((q - 1) / m) + (M - (l - l₁)) by omega,
        pow_add, pow_mul']; ring
    by_cases hαS : α ∈ S
    · have hV0 : (V l).eval α = 0 := by
        dsimp only [V]; rw [eval_finsetSum]
        refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
        rw [Finset.mem_range] at hl₁
        rw [eval_mul, eval_mul, ← eval_hasseDeriv_eq_extBaseLambdaSubPoly (by omega : l₁ < q) rfl α,
          hE_van α hαS l₁ (by omega), zero_mul, zero_mul]
      rw [hev, hV0, mul_zero, mul_zero]
    · rw [hev, show r α = powCharVal F m (g.eval α) by simpa [S] using hαS]
  exact ⟨Fpoly, V, Or.inl (mul_ne_zero hE_ne0 (pow_ne_zero w hg_monic.ne_zero)), hF_deg, hV_deg,
    hV_eval⟩

private lemma algAm_stepSolution_Fpoly_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d e ν : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hm_dvd : m ∣ Fintype.card F - 1) (hd : 1 ≤ d)
    (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 12 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ powCharVal F m (g.eval α)) : ℝ) ≤ e)
    {Fpoly : F[X]} {U : ℕ → F[X]} (hsol : IsAlgAmStepSolution F m d e ε r ν Fpoly U) :
    Fpoly ≠ 0 := by
  intro hF0
  rcases hsol.not_all_zero with hne | ⟨l, hlM, hUl_ne0⟩
  · exact hne hF0
  · set q := Fintype.card F
    have hq_pos : 0 < q := Fintype.card_pos; have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    obtain ⟨-, -, -, hM384, -, -, -⟩ := algAm_basic_bounds hq_pos hm hd hε hd_bound he
    obtain ⟨-, hmdM, -⟩ := algAm_product_bounds hq_pos hm hd hε hd_bound he
    let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ powCharVal F m (g.eval α)
    have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
    let bad : Finset F := S ∪ g.roots.toFinset ∪ (U l).roots.toFinset
    have hcard_bad : bad.card ≤ e + d + algAm_u m d e ε := by
      have h1 := (Finset.card_union_le (S ∪ g.roots.toFinset) (U l).roots.toFinset).trans
        (Nat.add_le_add_right (Finset.card_union_le S g.roots.toFinset) _)
      have h2 := (Multiset.toFinset_card_le g.roots).trans ((card_roots' g).trans hg_deg)
      have h3 := (Multiset.toFinset_card_le (U l).roots).trans
        ((card_roots' (U l)).trans (hsol.natDegree_U l hlM))
      exact h1.trans (add_le_add (add_le_add hSe h2) h3)
    have hbad_lt_q : e + d + algAm_u m d e ε < q := by
      dsimp only [algAm_u]
      have hdm : (((m - 1) * d * algAm_M m d ε : ℕ) : ℝ) ≤ (m : ℝ) * d * algAm_M m d ε := by
        exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le m 1))
      have hd_r : (d : ℝ) ≤ (m : ℝ) * d * algAm_M m d ε := by
        have h1 : 1 ≤ m * algAm_M m d ε := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast (show d ≤ m * d * algAm_M m d ε by
          calc d = d * 1 := (mul_one d).symm
            _ ≤ d * (m * algAm_M m d ε) := Nat.mul_le_mul_left d h1
            _ = m * d * algAm_M m d ε := by ring)
      exact_mod_cast (by nlinarith :
        (e : ℝ) + (d : ℝ) + (2 * (e : ℝ) + (((m - 1) * d * algAm_M m d ε : ℕ) : ℝ)) < q)
    obtain ⟨α, -, hα_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_univ]; omega : bad.card < (Finset.univ : Finset F).card)
    have hrα : r α = powCharVal F m (g.eval α) := by
      simpa [S] using fun h ↦ hα_bad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hgα : g.eval α ≠ 0 := fun h0 ↦ hα_bad (Finset.mem_union_left _
      (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hg_monic.ne_zero).mpr h0))))
    have hUα : (U l).eval α ≠ 0 := fun h0 ↦ hα_bad (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((mem_roots hUl_ne0).mpr h0)))
    have hr_ne0 : r α ≠ 0 := by
      rw [hrα]; exact (powCharVal_eq_zero_iff hm_dvd (by omega) _).not.mpr hgα
    have hev := hsol.eval_eq α l hlM
    rw [hF0, map_zero, eval_zero] at hev
    exact mul_ne_zero (pow_ne_zero ν hr_ne0) hUα hev.symm

private lemma algAm_step2_deg_lt_roots {q m d e : ℕ} {ε : ℝ} (hq : 0 < q) (hm : 2 ≤ m)
    (hd : 1 ≤ d) (hε : 0 < ε) (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 12 - ε) * q) :
    3 * (algAm_M m d ε / 8) * q + algAm_D q m d ε < (q - e) * algAm_M m d ε := by
  set M := algAm_M m d ε; set c := algAm_c m d ε; set t := 3 * (M / 8)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨-, -, -, hM384, h16md, -, -⟩ := algAm_basic_bounds hq hm hd hε hd_bound he
  obtain ⟨-, hmdM, -⟩ := algAm_product_bounds hq hm hd hε hd_bound he
  have htc_r : ((t + c : ℕ) : ℝ) = (7 / 8 : ℝ) * (M : ℝ) :=
    eight_mul_three_add_half (eight_dvd_algAm_M m d ε)
  have hdiv_le : (q - 1) / m * (m - 1) ≤ q := by
    have h1 := Nat.mul_le_mul_left ((q - 1) / m) (Nat.sub_le m 1)
    have h2 : (q - 1) / m * m ≤ q - 1 := by rw [mul_comm]; exact Nat.mul_div_le (q - 1) m
    omega
  have hlhs : t * q + algAm_D q m d ε ≤ (t + c) * q + d * q + d * M := by
    dsimp only [algAm_D]; have := Nat.mul_le_mul_left d hdiv_le; nlinarith
  have heq_nat : e ≤ q := by exact_mod_cast (by nlinarith : (e : ℝ) ≤ q)
  have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hdM_lt : (d : ℝ) * M < 1 / 12 * ε * q := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ m)
      (show (0 : ℝ) ≤ (d : ℝ) * M by positivity)
    linarith
  have hdq_le : (d : ℝ) * q ≤ 1 / 16 * ε * M * q := by
    have h16d : 16 * (d : ℝ) ≤ ε * M := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hreal : (((t + c) * q + d * q + d * M : ℕ) : ℝ) < ((q - e : ℕ) : ℝ) * (M : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub heq_nat, htc_r]; nlinarith
  exact lt_of_le_of_lt hlhs (by exact_mod_cast hreal)

private lemma algAm_step2_relation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d e ν : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hm_dvd : m ∣ Fintype.card F - 1) (hd : 1 ≤ d)
    (hε : 0 < ε) (hνm : ν < m)
    (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 12 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ powCharVal F m (g.eval α)) : ℝ) ≤ e)
    {Fpoly : F[X]} {U : ℕ → F[X]} (hsol : IsAlgAmStepSolution F m d e ε r ν Fpoly U) :
    ∃ (A B : F[X]) (A_coeff B_coeff : ℕ → F[X]),
      A ≠ 0 ∧ B ≠ 0 ∧
      (∀ i ∈ Finset.range (3 * (algAm_M m d ε / 8)),
        (A_coeff i).natDegree ≤ e + 4 * (m - 1) * d * algAm_M m d ε) ∧
      A = ∑ i ∈ Finset.range (3 * (algAm_M m d ε / 8)),
        A_coeff i * (X ^ Fintype.card F - X) ^ i ∧
      (∀ i ∈ Finset.range (3 * (algAm_M m d ε / 8) + algAm_c m d ε),
        (B_coeff i).natDegree ≤ 3 * e + 4 * (m - 1) * d * algAm_M m d ε) ∧
      B = ∑ i ∈ Finset.range (3 * (algAm_M m d ε / 8) + algAm_c m d ε),
        B_coeff i * (X ^ Fintype.card F - X) ^ i ∧
      A * Fpoly = B * g ^ (ν * ((Fintype.card F - 1) / m) + algAm_M m d ε) := by
  set q := Fintype.card F; set M := algAm_M m d ε; set c := algAm_c m d ε
  set t := 3 * (M / 8); set k := e + 4 * (m - 1) * d * M
  set kB := 3 * e + 4 * (m - 1) * d * M; set kT := 3 * e + 5 * (m - 1) * d * M
  have hq_pos : 0 < q := Fintype.card_pos; have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  obtain ⟨-, -, -, hM384, -, -, hM_q100⟩ := algAm_basic_bounds hq_pos hm hd hε hd_bound he
  have hM_lt_q : M < q := by exact_mod_cast (by linarith : (M : ℝ) < q)
  have h8M := eight_dvd_algAm_M m d ε; have h2c := two_mul_algAm_c m d ε
  have hkB_lt_q : kB < q := algAm_kB_lt_card hq_pos hm hd hε hd_bound he
  set w := ν * ((q - 1) / m) + M; set Gν : F[X] := g ^ w
  have hGν_ne0 : Gν ≠ 0 := pow_ne_zero w hg_monic.ne_zero
  have hF_ne0 :=
    algAm_stepSolution_Fpoly_ne_zero hm hm_dvd hd hε hd_bound he hg_monic hg_deg hr hsol
  have hexH : ∀ l : ℕ, ∃ H : F[X],
      l < M → H.natDegree ≤ l * g.natDegree - l ∧ hasseDeriv l Gν = H * g ^ (w - l) := fun l ↦ by
    by_cases hl : l < M
    · obtain ⟨H, h1, h2⟩ := exists_hasseDeriv_pow_eq_mul_sub g (j := w) (l := l) (by omega)
      exact ⟨H, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hl⟩
  choose Hfn hHfn using hexH
  let Wg : ℕ → F[X] := fun l ↦ Hfn l * g ^ (M - l)
  have hWg_deg : ∀ l < M, (Wg l).natDegree ≤ (m - 1) * d * M := fun l hl ↦ by
    have h1 : (Hfn l).natDegree ≤ l * d :=
      (hHfn l hl).1.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hg_deg))
    have h2 : (g ^ (M - l)).natDegree ≤ (M - l) * d :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ hg_deg)
    have hsum : l * d + (M - l) * d = d * M := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega), mul_comm]
    have hdm : d * M ≤ (m - 1) * d * M := by
      simpa [mul_assoc] using Nat.mul_le_mul_right (d * M) (by omega : 1 ≤ m - 1)
    exact (natDegree_mul_le).trans (by omega)
  let T : ((Fin t → Fin (k + 1) → F) × (Fin (t + c) → Fin (kB + 1) → F)) →ₗ[F]
      (Fin M × Fin (kT + 1) → F) :=
    { toFun := fun uw p ↦ (∑ l₁ ∈ Finset.range ((p.1 : ℕ) + 1),
        (extSubCoeffPolyLM F t k l₁ uw.1 * U (p.1 - l₁) -
          extSubCoeffPolyLM F (t + c) kB l₁ uw.2 * Wg (p.1 - l₁))).coeff (p.2 : ℕ)
      map_add' := fun _ _ ↦ by
        ext p; simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Pi.add_apply,
          ← coeff_add, ← Finset.sum_add_distrib]
        exact congrArg (fun P : F[X] ↦ P.coeff (p.2 : ℕ))
          (Finset.sum_congr rfl fun _ _ ↦ by ring)
      map_smul' := fun _ _ ↦ by
        ext p; simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_C_mul,
          Pi.smul_apply, smul_eq_mul, ← coeff_C_mul, Finset.mul_sum]
        exact congrArg (fun P : F[X] ↦ P.coeff (p.2 : ℕ))
          (Finset.sum_congr rfl fun _ _ ↦ by ring) }
  have hfin_lt : Module.finrank F (Fin M × Fin (kT + 1) → F) <
      Module.finrank F ((Fin t → Fin (k + 1) → F) × (Fin (t + c) → Fin (kB + 1) → F)) := by
    refine finrank_prod_fin_eq t k (t + c) kB M kT ?_
    set a := M / 8
    have hM_eq : M = 8 * a := (Nat.mul_div_cancel' h8M).symm
    have ht_eq : t = 3 * a := rfl; have hc_eq : c = 4 * a := by omega
    have hid : t * (k + 1) + (t + c) * (kB + 1) = M * (kT + 1) + 2 * a := by
      rw [hM_eq, ht_eq, hc_eq]; dsimp only [k, kB, kT]; ring
    omega
  obtain ⟨⟨u, wv⟩, huw0, hTuw0⟩ := exists_ne_zero_ker_of_finrank_lt T hfin_lt
  set A := extCoeffPolyLM F t k u; set B := extCoeffPolyLM F (t + c) kB wv
  have hpoly_eq : ∀ l < M, ∑ l₁ ∈ Finset.range (l + 1),
      (extSubCoeffPolyLM F t k l₁ u * U (l - l₁) -
        extSubCoeffPolyLM F (t + c) kB l₁ wv * Wg (l - l₁)) = 0 := fun l hl ↦ by
    have hD_deg : (∑ l₁ ∈ Finset.range (l + 1),
        (extSubCoeffPolyLM F t k l₁ u * U (l - l₁) -
          extSubCoeffPolyLM F (t + c) kB l₁ wv * Wg (l - l₁))).natDegree ≤ kT := by
      refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
      rw [Finset.mem_range] at hl₁
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have h1 := natDegree_extSubCoeffPolyLM_le t k l₁ u
        have h2 := hsol.natDegree_U (l - l₁) (by omega)
        exact (natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans
          (by dsimp only [algAm_u, k, kT, M]; ring_nf; exact le_rfl))
      · have h1 := natDegree_extSubCoeffPolyLM_le (t + c) kB l₁ wv
        have h2 := hWg_deg (l - l₁) (by omega)
        exact (natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans
          (by dsimp only [kB, kT, M]; ring_nf; exact le_rfl))
    ext j; rw [coeff_zero]
    by_cases hj : j < kT + 1
    · exact congrFun hTuw0 (⟨l, hl⟩, ⟨j, hj⟩)
    · exact coeff_eq_zero_of_natDegree_lt (hD_deg.trans_lt (by omega))
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ powCharVal F m (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hvan : ∀ α ∈ Finset.univ \ S, ∀ l < M, (hasseDeriv l (A * Fpoly - B * Gν)).eval α = 0 := by
    intro α hα l hl
    have hrα : r α = powCharVal F m (g.eval α) := by simpa [S] using (Finset.mem_sdiff.mp hα).2
    rw [map_sub, eval_sub, eval_hasseDeriv_mul_range, eval_hasseDeriv_mul_range]
    have hdiff_eq :
        (∑ l₁ ∈ Finset.range (l + 1),
          (hasseDeriv l₁ A).eval α * (hasseDeriv (l - l₁) Fpoly).eval α) -
        (∑ l₁ ∈ Finset.range (l + 1),
          (hasseDeriv l₁ B).eval α * (hasseDeriv (l - l₁) Gν).eval α) =
        (powCharVal F m (g.eval α)) ^ ν *
          (∑ l₁ ∈ Finset.range (l + 1),
            (extSubCoeffPolyLM F t k l₁ u * U (l - l₁) -
              extSubCoeffPolyLM F (t + c) kB l₁ wv * Wg (l - l₁))).eval α := by
      rw [← Finset.sum_sub_distrib, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
      rw [Finset.mem_range] at hl₁
      rw [eval_hasseDeriv_extCoeffPolyLM (by omega : l₁ < q) u α,
        eval_hasseDeriv_extCoeffPolyLM (by omega : l₁ < q) wv α,
        hsol.eval_eq α (l - l₁) (by omega), hrα, (hHfn (l - l₁) (by omega)).2,
        eval_sub, eval_mul, eval_mul, eval_mul, eval_mul, eval_pow, eval_pow, powCharVal_def,
        show w - (l - l₁) = ν * ((q - 1) / m) + (M - (l - l₁)) by omega, pow_add, pow_mul']
      dsimp only [q]; ring
    rw [hdiff_eq, hpoly_eq l hl, eval_zero, mul_zero]
  obtain ⟨hA_deg, -, ⟨A_coeff, hAdeg, hAsum⟩, hA_inj⟩ :=
    extCoeffPolyLM_props (by omega) (by omega) u
  obtain ⟨hB_deg, -, ⟨B_coeff, hBdeg, hBsum⟩, hB_inj⟩ :=
    extCoeffPolyLM_props (by omega) hkB_lt_q wv
  have hAF_deg : (A * Fpoly).natDegree < t * q + algAm_D q m d ε :=
    (natDegree_mul_le).trans_lt (Nat.add_lt_add_of_lt_of_le hA_deg hsol.natDegree_Fpoly)
  have hBG_deg : (B * Gν).natDegree < t * q + algAm_D q m d ε := by
    have hGν_deg : Gν.natDegree ≤ d * ((q - 1) / m * (m - 1) + M) := by
      refine natDegree_pow_le.trans ((Nat.mul_le_mul_left w hg_deg).trans ?_)
      rw [mul_comm w d]; refine Nat.mul_le_mul_left d ?_
      dsimp only [w]; rw [mul_comm ((q - 1) / m)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : ν ≤ m - 1)) M
    refine (natDegree_mul_le).trans_lt ?_; dsimp only [algAm_D]
    calc B.natDegree + Gν.natDegree
        < (t + c) * q + d * ((q - 1) / m * (m - 1) + M) := Nat.add_lt_add_of_lt_of_le hB_deg hGν_deg
      _ = t * q + (d * ((q - 1) / m * (m - 1) + M) + c * q) := by ring
  have hdeg_lt_roots : t * q + algAm_D q m d ε < (q - S.card) * M :=
    (algAm_step2_deg_lt_roots hq_pos hm hd hε hd_bound he).trans_le
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hSe q))
  have hdiff_deg : (A * Fpoly - B * Gν).natDegree < (Finset.univ \ S).card * M := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
    exact ((natDegree_sub_le _ _).trans_lt (max_lt hAF_deg hBG_deg)).trans hdeg_lt_roots
  have hAB_eq : A * Fpoly = B * Gν :=
    sub_eq_zero.mp (eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt hvan hdiff_deg)
  have hA_ne0 : A ≠ 0 := fun hA0 ↦ huw0 (Prod.ext (hA_inj hA0) (hB_inj
    ((mul_eq_zero.mp (by rw [← hAB_eq, hA0, zero_mul] : B * Gν = 0)).resolve_right hGν_ne0)))
  have hB_ne0 : B ≠ 0 := fun hB0 ↦ hA_ne0 ((mul_eq_zero.mp
    (by rw [hAB_eq, hB0, zero_mul] : A * Fpoly = 0)).resolve_right hF_ne0)
  exact ⟨A, B, A_coeff, B_coeff, hA_ne0, hB_ne0, hAdeg, hAsum, hBdeg, hBsum, hAB_eq⟩

private lemma algAm_interval_uniqueness {q m μ₁ μ₂ : ℕ} {ε : ℝ}
    (hm_prime : m.Prime) (hm_dvd : m ∣ q - 1) (hm_lt_epsq : (m : ℝ) < ε * (q : ℝ)) (hq_pos : 0 < q)
    (hμ₁ : μ₁ < m) (hμ₂ : μ₂ < m) {cnt : ℕ → ℕ}
    (h1 : ∀ ν ∈ Finset.Ico 1 m, InAlgAmInterval q ε
      ((cnt ν : ℤ) - ((ν * μ₁ * ((q - 1) / m) : ℕ) : ℤ)))
    (h2 : ∀ ν ∈ Finset.Ico 1 m, InAlgAmInterval q ε
      ((cnt ν : ℤ) - ((ν * μ₂ * ((q - 1) / m) : ℕ) : ℤ))) :
    μ₁ = μ₂ := by
  by_contra hne
  have hm2 : 2 ≤ m := hm_prime.two_le
  have hdiff_symm : ∀ δ : ℕ, 1 ≤ δ → δ < m →
      (∀ ν ∈ Finset.Ico 1 m, ∃ z : ℤ,
        |((((ν * δ * ((q - 1) / m) : ℕ) : ℤ) - z * (q : ℤ) : ℤ) : ℝ)| < (1 / 3 - ε) * (q : ℝ)) →
      False := fun δ hδ1 hδm hbound ↦ by
    set r_tar : ℕ := if m = 2 then 1 else (m + 2) / 3
    have hr_b : 1 ≤ r_tar ∧ r_tar < m ∧ m ≤ 3 * r_tar ∧ 3 * r_tar ≤ 2 * m := by
      dsimp only [r_tar]; split_ifs <;> omega
    have hcop : Nat.Coprime δ m :=
      ((hm_prime.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hδ1 hδm)).symm
    obtain ⟨ν₀, -, hν₀⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega : 1 < m)
    set ν := (ν₀ * r_tar) % m
    have hν_mod : (ν * δ) % m = r_tar := by
      calc (ν * δ) % m = (ν₀ * r_tar * δ) % m := Nat.mod_mul_mod _ _ _
        _ = ((δ * ν₀) * r_tar) % m := by ring_nf
        _ = (((δ * ν₀) % m) * r_tar) % m := (Nat.mod_mul_mod _ _ _).symm
        _ = r_tar := by rw [hν₀, one_mul, Nat.mod_eq_of_lt hr_b.2.1]
    have hν_pos : 1 ≤ ν := by
      by_contra h0; rw [show ν = 0 by omega, zero_mul, Nat.zero_mod] at hν_mod; omega
    obtain ⟨z, hz⟩ := hbound ν (Finset.mem_Ico.mpr ⟨hν_pos, Nat.mod_lt _ (by omega)⟩)
    set s := (ν * δ) / m
    have hs_eq : ν * δ = s * m + r_tar := by
      have hdm := Nat.div_add_mod (ν * δ) m; rw [hν_mod, mul_comm m s] at hdm; exact hdm.symm
    have hs_le : s ≤ m - 2 := by
      have hν_le : ν ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
      have h1' : s * m < (m - 1) * m := by
        have hmul := Nat.mul_le_mul hν_le (by omega : δ ≤ m - 1)
        have hlt := Nat.mul_lt_mul_of_pos_left (by omega : m - 1 < m) (by omega : 0 < m - 1)
        exact lt_of_le_of_lt (by omega : s * m ≤ ν * δ) (lt_of_le_of_lt hmul hlt)
      have := Nat.lt_of_mul_lt_mul_right h1'; omega
    have hnat_add : ν * δ * ((q - 1) / m) + s = s * q + r_tar * ((q - 1) / m) := by
      have hmul_eq : ν * δ * ((q - 1) / m) = s * (q - 1) + r_tar * ((q - 1) / m) := by
        rw [hs_eq, Nat.add_mul, mul_assoc, Nat.mul_div_cancel' hm_dvd]
      have hsq1 : s * (q - 1) + s = s * q := by
        calc s * (q - 1) + s = s * ((q - 1) + 1) := by ring
          _ = s * q := by rw [Nat.sub_add_cancel hq_pos]
      omega
    have hval_int : ((((ν * δ * ((q - 1) / m) : ℕ) : ℤ) - z * (q : ℤ) : ℤ) : ℝ) =
        (((s : ℤ) - z : ℤ) : ℝ) * (q : ℝ) +
          ((r_tar : ℝ) * (((q - 1) / m : ℕ) : ℝ) - (s : ℝ)) := by
      have hreal_add : ((ν * δ * ((q - 1) / m) : ℕ) : ℝ) + (s : ℝ) =
          (s : ℝ) * (q : ℝ) + (r_tar : ℝ) * (((q - 1) / m : ℕ) : ℝ) := by exact_mod_cast hnat_add
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast,
        Int.cast_sub, Int.cast_natCast]; linarith
    have hdiv_r : (((q - 1) / m : ℕ) : ℝ) = ((q : ℝ) - 1) / (m : ℝ) := by
      have h1' : (m : ℝ) * (((q - 1) / m : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hm_dvd
      rw [Nat.cast_sub hq_pos, Nat.cast_one] at h1'
      have hm_ne0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm_ne0]; linarith
    set rem : ℝ := (r_tar : ℝ) * (((q - 1) / m : ℕ) : ℝ) - (s : ℝ)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
      linarith
    have hrem_lo : (1 / 3 : ℝ) * (q : ℝ) - (m : ℝ) ≤ rem := by
      dsimp only [rem]; rw [hdiv_r]
      have hr1 : (m : ℝ) ≤ 3 * (r_tar : ℝ) := by exact_mod_cast hr_b.2.2.1
      have hs_r : (s : ℝ) ≤ (m : ℝ) - 2 := by
        have h' : (s : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hs_le
        rwa [Nat.cast_sub hm2, Nat.cast_ofNat] at h'
      have hfrac := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hm_pos).mpr (by linarith : (1 / 3 : ℝ) * (m : ℝ) ≤ r_tar)) hq1
      rw [show (r_tar : ℝ) * (((q : ℝ) - 1) / (m : ℝ)) = ((r_tar : ℝ) / (m : ℝ)) * ((q : ℝ) - 1)
        by ring]; linarith
    have hrem_hi : rem ≤ (2 / 3 : ℝ) * (q : ℝ) := by
      dsimp only [rem]; rw [hdiv_r]
      have hr2 : 3 * (r_tar : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hr_b.2.2.2
      have hfrac := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hm_pos).mpr (by linarith : (r_tar : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ))) hq1
      rw [show (r_tar : ℝ) * (((q : ℝ) - 1) / (m : ℝ)) = ((r_tar : ℝ) / (m : ℝ)) * ((q : ℝ) - 1)
        by ring]; linarith [Nat.cast_nonneg (α := ℝ) s]
    have hgap : (1 / 3 : ℝ) * (q : ℝ) - (m : ℝ) ≤
        |((((ν * δ * ((q - 1) / m) : ℕ) : ℤ) - z * (q : ℤ) : ℤ) : ℝ)| := by
      rw [hval_int]; set k_int : ℤ := (s : ℤ) - z
      rcases lt_trichotomy k_int 0 with hk_neg | hk_zero | hk_pos
      · have hk_le : (k_int : ℝ) ≤ -1 := by exact_mod_cast (by omega : k_int ≤ -1)
        have hneg : (k_int : ℝ) * (q : ℝ) + rem ≤ -(1 / 3 : ℝ) * (q : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) q]
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) q])]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      · rw [hk_zero, Int.cast_zero, zero_mul, zero_add]; exact hrem_lo.trans (le_abs_self rem)
      · have hk_ge : (1 : ℝ) ≤ (k_int : ℝ) := by exact_mod_cast (by omega : 1 ≤ k_int)
        exact (by nlinarith [Nat.cast_nonneg (α := ℝ) q] :
          (1 / 3 : ℝ) * (q : ℝ) - (m : ℝ) ≤ (k_int : ℝ) * (q : ℝ) + rem).trans (le_abs_self _)
    linarith
  have hstep : ∀ a b : ℕ, a < b → b < m →
      (∀ ν ∈ Finset.Ico 1 m, InAlgAmInterval q ε
        ((cnt ν : ℤ) - ((ν * a * ((q - 1) / m) : ℕ) : ℤ))) →
      (∀ ν ∈ Finset.Ico 1 m, InAlgAmInterval q ε
        ((cnt ν : ℤ) - ((ν * b * ((q - 1) / m) : ℕ) : ℤ))) →
      False := fun a b hab hbm ha hb ↦
    hdiff_symm (b - a) (by omega) (by omega) fun ν hν ↦ by
      obtain ⟨z₁, hz₁_lo, hz₁_hi⟩ := ha ν hν
      obtain ⟨z₂, hz₂_lo, hz₂_hi⟩ := hb ν hν
      refine ⟨z₁ - z₂, ?_⟩
      have hmul_sub : ((ν * (b - a) * ((q - 1) / m) : ℕ) : ℤ) =
          ((ν * b * ((q - 1) / m) : ℕ) : ℤ) - ((ν * a * ((q - 1) / m) : ℕ) : ℤ) := by
        have h1' : ν * (b - a) * ((q - 1) / m) + ν * a * ((q - 1) / m) =
            ν * b * ((q - 1) / m) := by
          rw [← Nat.add_mul, ← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hab)]
        omega
      have heq : ((((ν * (b - a) * ((q - 1) / m) : ℕ) : ℤ) - (z₁ - z₂) * (q : ℤ) : ℤ) : ℝ) =
          (((cnt ν : ℤ) - ((ν * a * ((q - 1) / m) : ℕ) : ℤ) - z₁ * (q : ℤ) : ℤ) : ℝ) -
          (((cnt ν : ℤ) - ((ν * b * ((q - 1) / m) : ℕ) : ℤ) - z₂ * (q : ℤ) : ℤ) : ℝ) := by
        rw [hmul_sub]; push_cast; ring
      rw [heq, abs_lt]; constructor <;> linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep μ₁ μ₂ hlt hμ₂ h1 h2
  · exact hstep μ₂ μ₁ hgt hμ₁ h2 h1

private lemma algAm_count_in_interval {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d e ν : ℕ} {ε : ℝ} (hm_prime : m.Prime) (hm_dvd : m ∣ Fintype.card F - 1) (hd_pos : 1 ≤ d)
    (hε : 0 < ε) (hνm : ν < m)
    (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 12 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    (hg_mult : ∀ H : F[X], Irreducible H → ¬ H ^ m ∣ g)
    {r : F → F} (hr : (hammingDist r (fun α ↦ powCharVal F m (g.eval α)) : ℝ) ≤ e)
    {Fpoly : F[X]} {U : ℕ → F[X]} (hsol : IsAlgAmStepSolution F m d e ε r ν Fpoly U)
    {H : F[X]} (hHirr : Irreducible H) (hHmon : H.Monic) :
    InAlgAmInterval (Fintype.card F) ε
      (((UniqueFactorizationMonoid.normalizedFactors Fpoly).count H : ℤ) -
        ((ν * (UniqueFactorizationMonoid.normalizedFactors g).count H *
          ((Fintype.card F - 1) / m) : ℕ) : ℤ)) := by
  set q := Fintype.card F; set M := algAm_M m d ε; set c := algAm_c m d ε
  have hm2 : 2 ≤ m := hm_prime.two_le; have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨-, -, htot⟩ := algAm_product_bounds hq_pos hm2 hd_pos hε hd_bound he
  have hF0 := algAm_stepSolution_Fpoly_ne_zero hm2 hm_dvd hd_pos hε hd_bound he hg_monic hg_deg hr
    hsol
  obtain ⟨A, B, A_coeff, B_coeff, hA0, hB0, hAdeg, hAsum, hBdeg, hBsum, hABeq⟩ :=
    algAm_step2_relation hm2 hm_dvd hd_pos hε hνm hd_bound he hg_monic hg_deg hr hsol
  set μA := (UniqueFactorizationMonoid.normalizedFactors A).count H
  set μF := (UniqueFactorizationMonoid.normalizedFactors Fpoly).count H
  set μB := (UniqueFactorizationMonoid.normalizedFactors B).count H
  set μg := (UniqueFactorizationMonoid.normalizedFactors g).count H
  have hμg_m : μg < m := by
    by_contra hge
    exact hg_mult H hHirr
      ((count_normalizedFactors_dvd_iff hg_monic.ne_zero hHirr hHmon m).mpr (by omega))
  have hcount_eq : μA + μF = μB + (ν * ((q - 1) / m) + M) * μg := by
    have h1 := congrArg (fun P : F[X] ↦ (UniqueFactorizationMonoid.normalizedFactors P).count H)
      hABeq
    rwa [UniqueFactorizationMonoid.normalizedFactors_mul hA0 hF0,
      UniqueFactorizationMonoid.normalizedFactors_mul hB0 (pow_ne_zero _ hg_monic.ne_zero),
      UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.count_add, Multiset.count_add, Multiset.count_nsmul] at h1
  set t := 3 * (M / 8); set k := e + 4 * (m - 1) * d * M; set kB := 3 * e + 4 * (m - 1) * d * M
  have hkB_lt_q : kB < q := algAm_kB_lt_card hq_pos hm2 hd_pos hε hd_bound he
  have hA_dvd := (count_normalizedFactors_eq_iff hA0 hHirr hHmon μA).mp rfl
  have hB_dvd := (count_normalizedFactors_eq_iff hB0 hHirr hHmon μB).mp rfl
  have hμA_mod : μA % q ≤ k + t - 1 := by
    rw [hAsum] at hA0 hA_dvd
    exact mod_card_le_of_dvd_sum_mul_pow (by omega) hAdeg hA0 hHirr hA_dvd.1 hA_dvd.2
  have hμB_mod : μB % q ≤ kB + (t + c) - 1 := by
    rw [hBsum] at hB0 hB_dvd
    exact mod_card_le_of_dvd_sum_mul_pow hkB_lt_q hBdeg hB0 hHirr hB_dvd.1 hB_dvd.2
  rw [inAlgAmInterval_iff]
  refine ⟨((μB / q : ℕ) : ℤ) - ((μA / q : ℕ) : ℤ), ?_⟩
  have hdiff_id : (((μF : ℤ) - ((ν * μg * ((q - 1) / m) : ℕ) : ℤ)) -
      (((μB / q : ℕ) : ℤ) - ((μA / q : ℕ) : ℤ)) * (q : ℤ) : ℤ) =
      ((μB % q : ℕ) : ℤ) + ((M * μg : ℕ) : ℤ) - ((μA % q : ℕ) : ℤ) := by
    have hdivA : (q : ℤ) * (μA / q : ℕ) + (μA % q : ℕ) = (μA : ℤ) := by
      exact_mod_cast Nat.div_add_mod μA q
    have hdivB : (q : ℤ) * (μB / q : ℕ) + (μB % q : ℕ) = (μB : ℤ) := by
      exact_mod_cast Nat.div_add_mod μB q
    have hnat : (μA : ℤ) + (μF : ℤ) = (μB : ℤ) + ((ν * μg * ((q - 1) / m) : ℕ) : ℤ) +
        ((M * μg : ℕ) : ℤ) := by
      exact_mod_cast (show μA + μF = μB + ν * μg * ((q - 1) / m) + M * μg by
        calc μA + μF = μB + (ν * ((q - 1) / m) + M) * μg := hcount_eq
          _ = μB + ν * μg * ((q - 1) / m) + M * μg := by ring)
    linarith
  rw [hdiff_id, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  have htc_r : ((t + c : ℕ) : ℝ) = (7 / 8 : ℝ) * (M : ℝ) :=
    eight_mul_three_add_half (eight_dvd_algAm_M m d ε)
  have hm1_r : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hMμg_r : ((M * μg : ℕ) : ℝ) ≤ ((m : ℝ) - 1) ^ 2 * (M : ℝ) := by
    have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have h1 : (μg : ℝ) ≤ (m : ℝ) - 1 := by rw [← hm1_r]; exact_mod_cast (by omega : μg ≤ m - 1)
    have h2 : (μg : ℝ) ≤ ((m : ℝ) - 1) ^ 2 := by nlinarith
    rw [Nat.cast_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hμA_r : ((μA % q : ℕ) : ℝ) ≤ (e : ℝ) + 4 * ((m : ℝ) - 1) * d * M + (7 / 8 : ℝ) * M := by
    have h2 : ((μA % q : ℕ) : ℝ) ≤ (k : ℝ) + ((t + c : ℕ) : ℝ) := by
      exact_mod_cast (by omega : μA % q ≤ k + (t + c))
    rw [htc_r] at h2; dsimp only [k] at h2; push_cast at h2; rw [hm1_r] at h2; linarith
  have hμB_r : ((μB % q : ℕ) : ℝ) ≤ 3 * (e : ℝ) + 4 * ((m : ℝ) - 1) * d * M + (7 / 8 : ℝ) * M := by
    have h2 : ((μB % q : ℕ) : ℝ) ≤ (kB : ℝ) + ((t + c : ℕ) : ℝ) := by
      exact_mod_cast (by omega : μB % q ≤ kB + (t + c))
    rw [htc_r] at h2; dsimp only [kB] at h2; push_cast at h2; rw [hm1_r] at h2; linarith
  have he' : (e : ℝ) ≤ 1 / 12 * (q : ℝ) - ε * (q : ℝ) := by
    calc (e : ℝ) ≤ (1 / 12 - ε) * (q : ℝ) := he
      _ = 1 / 12 * (q : ℝ) - ε * (q : ℝ) := by ring
  have hlo_exp : -((1 / 12 - ε / 2) * (q : ℝ)) = -(1 / 12 * (q : ℝ)) + 1 / 2 * (ε * (q : ℝ)) := by
    ring
  have hhi_exp : (3 / 12 - ε / 2) * (q : ℝ) = 3 / 12 * (q : ℝ) - 1 / 2 * (ε * (q : ℝ)) := by ring
  have htot_exp : 4 * ((m : ℝ) - 1) * d * M + (7 / 8 : ℝ) * M + ((m : ℝ) - 1) ^ 2 * M <
      1 / 2 * (ε * q) := by
    rw [show 1 / 2 * (ε * (q : ℝ)) = 1 / 2 * ε * (q : ℝ) by ring]
    exact htot
  rw [hlo_exp, hhi_exp]
  have hεq_pos : 0 < ε * (q : ℝ) := mul_pos hε (Nat.cast_pos.mpr hq_pos)
  exact ⟨by linarith [he', htot_exp, hεq_pos, Nat.cast_nonneg (α := ℝ) (μB % q),
      Nat.cast_nonneg (α := ℝ) (M * μg)],
    by linarith [he', htot_exp, hεq_pos, Nat.cast_nonneg (α := ℝ) (μA % q)]⟩

private lemma algAm_eq_one_of_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m e : ℕ} {ε : ℝ} {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ 0) (r : F → F) :
    algAm F m 0 e ε r = g := by
  have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hg_monic (Nat.le_zero.mp hg_deg)
  dsimp only [algAm]
  have hhex : ∀ ν : ℕ, ∃ Fpoly U, IsAlgAmStepSolution F m 0 e ε r ν Fpoly U := fun ν ↦ by
    refine ⟨1, fun _ ↦ 0, Or.inl one_ne_zero, ?_, ?_, ?_⟩
    · simp [algAm_D, algAm_c, algAm_M]
    · intro l hl; simp [algAm_M] at hl
    · intro _ l hl; simp [algAm_M] at hl
  have hfact : ∀ ν ∈ Finset.Ico 1 m,
      (UniqueFactorizationMonoid.normalizedFactors
        (@dite F[X] (∃ Fpoly U, IsAlgAmStepSolution F m 0 e ε r ν Fpoly U)
          (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0))).toFinset = ∅ := by
    intro ν _
    rw [dite_eq_left (hhex ν)]
    set Fpoly := (hhex ν).choose
    have hsol := (hhex ν).choose_spec.choose_spec
    have hF0 : Fpoly ≠ 0 := by
      rcases hsol.not_all_zero with h | ⟨l, hl, _⟩
      · exact h
      · simp [algAm_M] at hl
    have h0 : algAm_D (Fintype.card F) m 0 ε = 0 := by simp [algAm_D, algAm_c, algAm_M]
    have hF_deg : Fpoly.natDegree = 0 := Nat.le_zero.mp (hsol.natDegree_Fpoly.trans_eq h0)
    have hF_unit : IsUnit Fpoly := by
      have hcoeff0 : Fpoly.coeff 0 ≠ 0 := by
        rw [← hF_deg, ← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hF0
      rw [eq_C_of_natDegree_eq_zero hF_deg]
      exact isUnit_C.mpr hcoeff0.isUnit
    ext H
    simp only [Multiset.mem_toFinset, Finset.notMem_empty, iff_false]
    intro hmem
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor H hmem).not_isUnit
      (isUnit_of_dvd_unit (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem) hF_unit)
  have hbi : ((Finset.Ico 1 m).biUnion fun ν ↦
      (UniqueFactorizationMonoid.normalizedFactors
        (@dite F[X] (∃ Fpoly U, IsAlgAmStepSolution F m 0 e ε r ν Fpoly U)
          (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0))).toFinset) = ∅ := by
    ext H
    simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro ν hν hmem
    rw [hfact ν hν] at hmem
    exact Finset.notMem_empty H hmem
  rw [hbi, Finset.prod_empty, hg1]

/-- **Correctness of `Algorithm A_m`**: over a finite field `F` of cardinality `q` with prime `m`
dividing `q - 1`, if `d ≤ ε / (16 * m^2) * √q`, `e ≤ (1 / 12 - ε) * q`, and `g` is a monic
polynomial of degree at most `d` not divisible by the `m`-th power of any irreducible polynomial
whose `m`-th power residue character evaluation is within Hamming distance `e` of `r`, then
`algAm F m d e ε r = g`. (Uses `InAlgAmInterval` shifted by `ε / 2`; see
`README.md#formalization-notes` and
`Errata.lean`.) -/
theorem algAm_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d e : ℕ} {ε : ℝ}
    (hm_prime : m.Prime) (hm_dvd : m ∣ Fintype.card F - 1) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 12 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    (hg_mult : ∀ H : F[X], Irreducible H → ¬ H ^ m ∣ g)
    {r : F → F} (hr : (hammingDist r (fun α ↦ powCharVal F m (g.eval α)) : ℝ) ≤ e) :
    algAm F m d e ε r = g := by
  by_cases hd0 : d = 0
  · subst hd0
    exact algAm_eq_one_of_zero hg_monic hg_deg r
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  set q := Fintype.card F
  have hm2 : 2 ≤ m := hm_prime.two_le; have hq_pos : 0 < q := Fintype.card_pos
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  obtain ⟨hε_le, -, -, -, -, -, -⟩ := algAm_basic_bounds hq_pos hm2 hd_pos hε hd_bound he
  obtain ⟨hm_lt_epsq, -, -⟩ := algAm_product_bounds hq_pos hm2 hd_pos hε hd_bound he
  dsimp only [algAm]
  set Fsol : ℕ → F[X] := fun ν ↦
    @dite F[X] (∃ Fpoly U, IsAlgAmStepSolution F m d e ε r ν Fpoly U)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
  have hFsol_spec : ∀ ν ∈ Finset.Ico 1 m, ∃ U, IsAlgAmStepSolution F m d e ε r ν (Fsol ν) U := by
    intro ν hν
    have hex := algAm_step1_exists hm2 hd_pos hε (Finset.mem_Ico.mp hν).2 hd_bound he hg_monic
      hg_deg hr
    dsimp only [Fsol]; rw [dite_eq_left hex]; exact hex.choose_spec
  have hμg_lt : ∀ H : F[X], Irreducible H → H.Monic →
      (UniqueFactorizationMonoid.normalizedFactors g).count H < m := fun H hHirr hHmon ↦ by
    by_contra hge
    exact hg_mult H hHirr
      ((count_normalizedFactors_dvd_iff hg_monic.ne_zero hHirr hHmon m).mpr (by omega))
  have hμg_in : ∀ H : F[X], Irreducible H → H.Monic → ∀ ν ∈ Finset.Ico 1 m,
      InAlgAmInterval q ε
        (((UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).count H : ℤ) -
          ((ν * (UniqueFactorizationMonoid.normalizedFactors g).count H * ((q - 1) / m) : ℕ) :
            ℤ)) :=
    fun H hHirr hHmon ν hν ↦ by
      obtain ⟨U, hsol⟩ := hFsol_spec ν hν
      exact algAm_count_in_interval hm_prime hm_dvd hd_pos hε (Finset.mem_Ico.mp hν).2
        hd_bound he hg_monic hg_deg hg_mult hr hsol hHirr hHmon
  let factorsSet : Finset F[X] :=
    (Finset.Ico 1 m).biUnion fun ν ↦
      (UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).toFinset
  let multOf : F[X] → ℕ := fun H ↦
    @dite ℕ (∃ μ ∈ Finset.range m, ∀ ν ∈ Finset.Ico 1 m, InAlgAmInterval q ε
      (((UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).count H : ℤ) -
        ((ν * μ * ((q - 1) / m) : ℕ) : ℤ)))
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
  have hmult_eq : ∀ H : F[X], Irreducible H → H.Monic →
      multOf H = (UniqueFactorizationMonoid.normalizedFactors g).count H := fun H hHirr hHmon ↦ by
    set μg := (UniqueFactorizationMonoid.normalizedFactors g).count H
    have hμg_m := hμg_lt H hHirr hHmon
    have hex : ∃ μ ∈ Finset.range m, ∀ ν ∈ Finset.Ico 1 m, InAlgAmInterval q ε
        (((UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).count H : ℤ) -
          ((ν * μ * ((q - 1) / m) : ℕ) : ℤ)) :=
      ⟨μg, Finset.mem_range.mpr hμg_m, hμg_in H hHirr hHmon⟩
    dsimp only [multOf]; rw [dite_eq_left hex]
    exact algAm_interval_uniqueness hm_prime hm_dvd hm_lt_epsq hq_pos
      (Finset.mem_range.mp hex.choose_spec.1) hμg_m hex.choose_spec.2 (hμg_in H hHirr hHmon)
  have hsub : (UniqueFactorizationMonoid.normalizedFactors g).toFinset ⊆ factorsSet := by
    intro H hH
    have hHmem := Multiset.mem_toFinset.mp hH
    have hHirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor H hHmem
    have hHmon := monic_of_mem_normalizedFactors hHmem
    have hμg_pos : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors g).count H :=
      Nat.succ_le_of_lt (Multiset.count_pos.mpr hHmem)
    by_contra hnot
    have h0_in : ∀ ν ∈ Finset.Ico 1 m, InAlgAmInterval q ε
        (((UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).count H : ℤ) -
          ((ν * 0 * ((q - 1) / m) : ℕ) : ℤ)) := fun ν hν ↦ by
      have hcnt0 : (UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).count H = 0 :=
        Multiset.count_eq_zero.mpr fun hm' ↦
          hnot (Finset.mem_biUnion.mpr ⟨ν, hν, Multiset.mem_toFinset.mpr hm'⟩)
      rw [hcnt0, mul_zero, zero_mul, Nat.cast_zero, sub_self, inAlgAmInterval_iff]
      refine ⟨0, ?_, ?_⟩ <;> (simp only [zero_mul, sub_zero, Int.cast_zero]; nlinarith)
    have := algAm_interval_uniqueness hm_prime hm_dvd hm_lt_epsq hq_pos (by omega : 0 < m)
      (hμg_lt H hHirr hHmon) h0_in (hμg_in H hHirr hHmon)
    omega
  have h_eq : (∏ H ∈ factorsSet, H ^ multOf H) = g := by
    rw [← prod_toFinset_count_normalizedFactors_eq hg_monic]; symm
    refine Finset.prod_subset_one_on_sdiff hsub (fun H hH ↦ ?_) (fun H hH ↦ ?_)
    · obtain ⟨ν, -, hHν⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hH).1
      have hHν' := Multiset.mem_toFinset.mp hHν
      rw [hmult_eq H (UniqueFactorizationMonoid.irreducible_of_normalized_factor H hHν')
        (monic_of_mem_normalizedFactors hHν'),
        Multiset.count_eq_zero.mpr fun hm' ↦
          (Finset.mem_sdiff.mp hH).2 (Multiset.mem_toFinset.mpr hm'),
        pow_zero]
    · have hHmem := Multiset.mem_toFinset.mp hH
      rw [hmult_eq H (UniqueFactorizationMonoid.irreducible_of_normalized_factor H hHmem)
        (monic_of_mem_normalizedFactors hHmem)]
  exact h_eq

end AlgAmProof

end Papers.arxiv_2601_07137
