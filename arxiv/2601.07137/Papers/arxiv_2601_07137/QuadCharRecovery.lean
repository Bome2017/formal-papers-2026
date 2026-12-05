module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, "Recovering polynomials
   over finite fields from noisy character values", arXiv:2601.07137 (v1),
   https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2601_07137.BaseLambdaLinear
public import Papers.arxiv_2601_07137.Characters
public import Papers.arxiv_2601_07137.Pseudopolynomials
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity
import Papers.arxiv_2601_07137.TwistedWeil

/-!
# Section 3, Section 1 & Section 5.6: Quadratic Residue Character Recovery (`Algorithm A`)

Formalizes Section 3 (`Algorithm A`, , , lines 570–974), the
Section 1 Theorem 1 and general monic squarefree-core recovery results (lines 106–124), and the
Section 5.6 alternate pseudopolynomial analysis (,
lines 1924–1959) of Swastik Kopparty, *Recovering polynomials over finite fields from noisy
character values* (`arXiv:2601.07137v1`).

## Main declarations

* **Algorithm A definitions (`Section 3`)**:
  - `Papers.arxiv_2601_07137.algA_M`, `Papers.arxiv_2601_07137.algA_M_def`,
    `Papers.arxiv_2601_07137.eight_dvd_algA_M`
  - `Papers.arxiv_2601_07137.algA_c`, `Papers.arxiv_2601_07137.algA_c_def`,
    `Papers.arxiv_2601_07137.two_mul_algA_c`
  - `Papers.arxiv_2601_07137.algA_h`, `Papers.arxiv_2601_07137.algA_h_def`
  - `Papers.arxiv_2601_07137.algA_D`, `Papers.arxiv_2601_07137.algA_D_def`
  - `Papers.arxiv_2601_07137.algA_u`, `Papers.arxiv_2601_07137.algA_u_def`
  - `Papers.arxiv_2601_07137.IsAlgASolution`, `Papers.arxiv_2601_07137.isAlgASolution_iff`
  - `Papers.arxiv_2601_07137.InAlgAInterval`, `Papers.arxiv_2601_07137.inAlgAInterval_iff`
  - `Papers.arxiv_2601_07137.algA`, `Papers.arxiv_2601_07137.algA_def`
* **Correctness & Squarefree-Core Recovery (`Section 3`, `Section 1`, `Section 5.6`)**:
  - `Papers.arxiv_2601_07137.algA_eq`
  - `Papers.arxiv_2601_07137.algA_squarefreeCore_recovery`
  - `Papers.arxiv_2601_07137.algA_squarefreeCore_recovery_half_eps`
  - `Papers.arxiv_2601_07137.algA_alternate_relation`
  - `Papers.arxiv_2601_07137.algA_eq_alternate`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 1, Theorem 1 & corollary (lines 106–124): `algA_eq`, `algA_squarefreeCore_recovery`,
  `algA_squarefreeCore_recovery_half_eps`.
* Section 3 (lines 580–616): `algA_M`, `algA_c`, `algA_h`, `algA_D`, `algA_u`,
  `IsAlgASolution`, `InAlgAInterval`, `algA`.
* Section 3.1,  (lines 629–974): `algA_eq`.
* Section 5.6,  (lines 1924–1959):
  `algA_alternate_relation`, `algA_eq_alternate`.

## Formalization Notes

None (the Section 5.6 alternate analysis holds for `e ≤ (1 / 32 - ε) * q`, matching the remark
that it handles a smaller constant fraction of errors).
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Algorithm A definitions (`Section 3`) -/

section AlgorithmADefs

/-- Multiplicity parameter `M = 8 * ceil(2 * d / ε)` for the quadratic-character recovery
algorithm. -/
noncomputable def algA_M (d : ℕ) (ε : ℝ) : ℕ :=
  8 * Nat.ceil ((2 * d : ℝ) / ε)

/-- Definitional unfolding of `algA_M`. -/
theorem algA_M_def (d : ℕ) (ε : ℝ) : algA_M d ε = 8 * Nat.ceil ((2 * d : ℝ) / ε) := by
  simp only [algA_M]

/-- `8` divides `algA_M d ε`. -/
theorem eight_dvd_algA_M (d : ℕ) (ε : ℝ) : 8 ∣ algA_M d ε := by
  rw [algA_M_def]
  exact dvd_mul_right 8 _

/-- Base-`Λ` degree parameter `c = M / 2` for the error-locator pseudopolynomial in
`Algorithm A`. -/
noncomputable def algA_c (d : ℕ) (ε : ℝ) : ℕ :=
  algA_M d ε / 2

/-- Definitional unfolding of `algA_c`. -/
theorem algA_c_def (d : ℕ) (ε : ℝ) : algA_c d ε = algA_M d ε / 2 := by
  simp only [algA_c]

/-- `2 * algA_c d ε = algA_M d ε`. -/
theorem two_mul_algA_c (d : ℕ) (ε : ℝ) : 2 * algA_c d ε = algA_M d ε := by
  rw [algA_c_def]
  exact Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 8) (eight_dvd_algA_M d ε))

/-- Pseudodegree bound `h = 2 * e` for the error-locator pseudopolynomial in `Algorithm A`. -/
def algA_h (e : ℕ) : ℕ :=
  2 * e

/-- Definitional unfolding of `algA_h`. -/
theorem algA_h_def (e : ℕ) : algA_h e = 2 * e := by
  simp only [algA_h]

/-- Degree bound `D = d * ((q - 1) / 2 + M) + c * q` on `Fpoly` in `Algorithm A`. -/
noncomputable def algA_D (q d : ℕ) (ε : ℝ) : ℕ :=
  d * ((q - 1) / 2 + algA_M d ε) + algA_c d ε * q

/-- Definitional unfolding of `algA_D`. -/
theorem algA_D_def (q d : ℕ) (ε : ℝ) :
    algA_D q d ε = d * ((q - 1) / 2 + algA_M d ε) + algA_c d ε * q := by
  simp only [algA_D]

/-- Degree bound `u = 2 * e + d * M` on `U_l` in `Algorithm A`. -/
noncomputable def algA_u (d e : ℕ) (ε : ℝ) : ℕ :=
  2 * e + d * algA_M d ε

/-- Definitional unfolding of `algA_u`. -/
theorem algA_u_def (d e : ℕ) (ε : ℝ) : algA_u d e ε = 2 * e + d * algA_M d ε := by
  simp only [algA_u]

/-- A nonzero solution `(Fpoly, U)` to the linear system of `Algorithm A` for input
`r : F → F`. -/
structure IsAlgASolution (F : Type*) [Field F] [Fintype F] (d e : ℕ) (ε : ℝ) (r : F → F)
    (Fpoly : F[X]) (U : ℕ → F[X]) : Prop where
  /-- Not all polynomials `Fpoly, U 0, ..., U (M - 1)` are zero. -/
  not_all_zero : Fpoly ≠ 0 ∨ ∃ l < algA_M d ε, U l ≠ 0
  /-- Degree bound `deg(Fpoly) ≤ D`. -/
  natDegree_Fpoly : Fpoly.natDegree ≤ algA_D (Fintype.card F) d ε
  /-- Degree bound `deg(U_l) ≤ u` for `l < M`. -/
  natDegree_U : ∀ l < algA_M d ε, (U l).natDegree ≤ algA_u d e ε
  /-- Linear derivative equations `Fpoly^{[l]}(α) = r(α) * U_l(α)` on `F`. -/
  eval_eq : ∀ α : F, ∀ l < algA_M d ε, (hasseDeriv l Fpoly).eval α = r α * (U l).eval α

/-- Characterization of `IsAlgASolution` in terms of its four defining conditions. -/
theorem isAlgASolution_iff (F : Type*) [Field F] [Fintype F] (d e : ℕ) (ε : ℝ) (r : F → F)
    (Fpoly : F[X]) (U : ℕ → F[X]) :
    IsAlgASolution F d e ε r Fpoly U ↔
      (Fpoly ≠ 0 ∨ ∃ l < algA_M d ε, U l ≠ 0) ∧
      Fpoly.natDegree ≤ algA_D (Fintype.card F) d ε ∧
      (∀ l < algA_M d ε, (U l).natDegree ≤ algA_u d e ε) ∧
      (∀ α : F, ∀ l < algA_M d ε, (hasseDeriv l Fpoly).eval α = r α * (U l).eval α) :=
  ⟨fun h ↦ ⟨h.not_all_zero, h.natDegree_Fpoly, h.natDegree_U, h.eval_eq⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Modular multiplicity interval predicate `μ % q ∈ [(3 / 8) * q, (7 / 8) * q]` used in
Step 4 of `Algorithm A`. -/
def InAlgAInterval (q μ : ℕ) : Prop :=
  3 * q ≤ 8 * (μ % q) ∧ 8 * (μ % q) ≤ 7 * q

/-- Definitional characterization of `InAlgAInterval`. -/
theorem inAlgAInterval_iff (q μ : ℕ) :
    InAlgAInterval q μ ↔ 3 * q ≤ 8 * (μ % q) ∧ 8 * (μ % q) ≤ 7 * q :=
  Iff.rfl

/-- Decidability of `InAlgAInterval`. -/
instance instDecidableInAlgAInterval (q μ : ℕ) : Decidable (InAlgAInterval q μ) :=
  decidable_of_iff (3 * q ≤ 8 * (μ % q) ∧ 8 * (μ % q) ≤ 7 * q) (inAlgAInterval_iff q μ).symm

/-- `Algorithm A` for recovering a monic squarefree polynomial from noisy quadratic residue
character evaluations `r : F → F`: selects any nonzero solution `(Fpoly, U)` to the linear system
and multiplies all monic irreducible factors `H` of `Fpoly` whose multiplicity modulo `q` lies in
`[(3 / 8) * q, (7 / 8) * q]`. -/
noncomputable def algA (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d e : ℕ) (ε : ℝ)
    (r : F → F) : F[X] :=
  @dite F[X] (∃ Fpoly U, IsAlgASolution F d e ε r Fpoly U)
    (Classical.propDecidable _)
    (fun h ↦
      let Fpoly := h.choose
      let J := (UniqueFactorizationMonoid.normalizedFactors Fpoly).toFinset.filter fun H ↦
        InAlgAInterval (Fintype.card F)
          ((UniqueFactorizationMonoid.normalizedFactors Fpoly).count H)
      ∏ H ∈ J, H)
    (fun _ ↦ 0)

/-- Definitional characterization of `algA`. -/
theorem algA_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d e : ℕ) (ε : ℝ)
    (r : F → F) :
    algA F d e ε r =
      @dite F[X] (∃ Fpoly U, IsAlgASolution F d e ε r Fpoly U)
        (Classical.propDecidable _)
        (fun h ↦
          let Fpoly := h.choose
          let J := (UniqueFactorizationMonoid.normalizedFactors Fpoly).toFinset.filter fun H ↦
            InAlgAInterval (Fintype.card F)
              ((UniqueFactorizationMonoid.normalizedFactors Fpoly).count H)
          ∏ H ∈ J, H)
        (fun _ ↦ 0) := by
  simp only [algA]

end AlgorithmADefs

/-! ### Parameter bounds and zero-degree case -/

section AlgABounds

private lemma algA_eps_le {q e : ℕ} {ε : ℝ} (hq : 0 < q) (he : (e : ℝ) ≤ (1 / 8 - ε) * q) :
    ε ≤ 1 / 8 := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hprod : 0 ≤ (1 / 8 - ε) * q := (Nat.cast_nonneg e).trans he
  linarith [nonneg_of_mul_nonneg_left hprod hq']

private lemma algA_basic_bounds {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q) (he : (e : ℝ) ≤ (1 / 8 - ε) * q) :
    ε ≤ 1 / 8 ∧ 8 * e < q ∧ 128 ≤ Real.sqrt q ∧ 16384 ≤ q ∧ 128 ≤ algA_M d ε ∧
      16 * (d : ℝ) ≤ ε * algA_M d ε ∧ (algA_M d ε : ℝ) < 16 * (d : ℝ) / ε + 8 ∧
      algA_M d ε < q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hε_le := algA_eps_le hq he
  have h8e : 8 * e < q := by exact_mod_cast (by nlinarith : (8 * e : ℝ) < q)
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : 128 ≤ Real.sqrt q := by
    have := Real.sqrt_nonneg q
    nlinarith
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq'.le
  have hq16384 : 16384 ≤ q := by exact_mod_cast (by nlinarith : (16384 : ℝ) ≤ q)
  have hpos_arg : 0 ≤ (2 * d : ℝ) / ε := by positivity
  have hge16 : (16 : ℝ) ≤ (2 * d : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hceil_ge : 16 ≤ Nat.ceil ((2 * d : ℝ) / ε) := by
    by_contra hlt
    have hlt_r : ((Nat.ceil ((2 * d : ℝ) / ε) : ℕ) : ℝ) < 16 := by
      exact_mod_cast (by omega : Nat.ceil ((2 * d : ℝ) / ε) < 16)
    linarith [Nat.le_ceil ((2 * d : ℝ) / ε)]
  have hM128 : 128 ≤ algA_M d ε := by rw [algA_M_def]; omega
  have h16d : 16 * (d : ℝ) ≤ ε * algA_M d ε := by
    rw [algA_M_def, Nat.cast_mul, Nat.cast_ofNat]
    have hmul := (div_le_iff₀ hε).mp (Nat.le_ceil ((2 * d : ℝ) / ε))
    nlinarith
  have hM_lt : (algA_M d ε : ℝ) < 16 * (d : ℝ) / ε + 8 := by
    rw [algA_M_def, Nat.cast_mul, Nat.cast_ofNat,
      show 16 * (d : ℝ) / ε = 8 * ((2 * d : ℝ) / ε) by ring]
    linarith [Nat.ceil_lt_add_one hpos_arg]
  have hM_lt_q : algA_M d ε < q := by
    have h1 : 16 * (d : ℝ) / ε ≤ Real.sqrt q := by rw [div_le_iff₀ hε]; linarith
    exact_mod_cast (by nlinarith : (algA_M d ε : ℝ) < q)
  exact ⟨hε_le, h8e, hsqrt, hq16384, hM128, h16d, hM_lt, hM_lt_q⟩

private lemma d_mul_algA_M_lt {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q) (he : (e : ℝ) ≤ (1 / 8 - ε) * q) :
    (d * algA_M d ε : ℝ) < 17 / 256 * ε * q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨-, -, hsqrt, -, -, -, hM_lt, -⟩ := algA_basic_bounds hq hd hε hd_bound he
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq'.le
  have hsqrt_le : Real.sqrt q ≤ (q : ℝ) / 128 := by nlinarith
  have hdsq : (d : ℝ) ^ 2 ≤ (ε / 16) ^ 2 * q := by
    have h1 : (d : ℝ) ^ 2 ≤ (ε / 16 * Real.sqrt q) ^ 2 := by nlinarith
    rwa [mul_pow, hsq] at h1
  have h16d2 : 16 * (d : ℝ) ^ 2 / ε ≤ ε * q / 16 := by rw [div_le_iff₀ hε]; nlinarith
  have h8d : 8 * (d : ℝ) ≤ ε * q / 256 := by nlinarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmul := mul_lt_mul_of_pos_left hM_lt hd_pos
  have heq : (d : ℝ) * (16 * (d : ℝ) / ε + 8) = 16 * (d : ℝ) ^ 2 / ε + 8 * d := by ring
  linarith

private lemma algA_eq_one_of_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : ℕ} {ε : ℝ} {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ 0) (r : F → F) :
    algA F 0 e ε r = g := by
  have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hg_monic (Nat.le_zero.mp hg_deg)
  have hex : ∃ Fpoly U, IsAlgASolution F 0 e ε r Fpoly U := by
    refine ⟨1, fun _ ↦ 0, Or.inl one_ne_zero, ?_, ?_, ?_⟩
    · simp [algA_D, algA_c, algA_M]
    · intro l hl; simp [algA_M] at hl
    · intro _ l hl; simp [algA_M] at hl
  rw [algA_def, dite_eq_left hex]
  set Fpoly := hex.choose
  have hsol := hex.choose_spec.choose_spec
  have hF0 : Fpoly ≠ 0 := by
    rcases hsol.not_all_zero with h | ⟨l, hl, _⟩
    · exact h
    · simp [algA_M] at hl
  have hF_deg : Fpoly.natDegree = 0 := by
    have h0 : algA_D (Fintype.card F) 0 ε = 0 := by simp [algA_D, algA_c, algA_M]
    exact Nat.le_zero.mp (hsol.natDegree_Fpoly.trans_eq h0)
  have hF_unit : IsUnit Fpoly := by
    have hcoeff0 : Fpoly.coeff 0 ≠ 0 := by
      rw [← hF_deg, ← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hF0
    rw [eq_C_of_natDegree_eq_zero hF_deg]
    exact isUnit_C.mpr hcoeff0.isUnit
  have hfin_empty : (UniqueFactorizationMonoid.normalizedFactors Fpoly).toFinset = ∅ := by
    ext H
    simp only [Multiset.mem_toFinset, Finset.notMem_empty, iff_false]
    intro hmem
    have hHirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor H hmem
    have hHdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    exact hHirr.not_isUnit (isUnit_of_dvd_unit hHdvd hF_unit)
  have hJ_empty : ((UniqueFactorizationMonoid.normalizedFactors Fpoly).toFinset.filter
      fun H ↦ InAlgAInterval (Fintype.card F)
        ((UniqueFactorizationMonoid.normalizedFactors Fpoly).count H)) = ∅ := by
    rw [hfin_empty, Finset.filter_empty]
  dsimp only
  rw [hJ_empty, Finset.prod_empty, hg1]

end AlgABounds

/-! ### Main correctness proof for `Algorithm A` (`Section 3`) -/

section AlgAProof

private lemma algA_wg_coeffs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d M : ℕ} {g : F[X]} (hg_deg : g.natDegree ≤ d) :
    ∃ Wg : ℕ → F[X], (∀ l < M, (Wg l).natDegree ≤ d * M) ∧
      ∀ l < M, ∀ α : F,
        (hasseDeriv l (g ^ ((Fintype.card F - 1) / 2 + M))).eval α =
          quadCharVal F (g.eval α) * (Wg l).eval α := by
  set q := Fintype.card F
  have hodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hdiv2 : (q - 1) / 2 = q / 2 := by omega
  set w := (q - 1) / 2 + M; set G : F[X] := g ^ w
  have hexH : ∀ l : ℕ, ∃ H : F[X],
      l < M → H.natDegree ≤ l * g.natDegree - l ∧ hasseDeriv l G = H * g ^ (w - l) := fun l ↦ by
    by_cases hl : l < M
    · obtain ⟨H, h1, h2⟩ := exists_hasseDeriv_pow_eq_mul_sub g (j := w) (l := l) (by omega)
      exact ⟨H, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hl⟩
  choose Hfn hHfn using hexH
  refine ⟨fun l ↦ Hfn l * g ^ (M - l), fun l hl ↦ ?_, fun l hl α ↦ ?_⟩
  · have h1 : (Hfn l).natDegree ≤ l * d :=
      (hHfn l hl).1.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hg_deg))
    have h2 : (g ^ (M - l)).natDegree ≤ (M - l) * d :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ hg_deg)
    have hsum : l * d + (M - l) * d = d * M := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega), mul_comm]
    exact (natDegree_mul_le).trans (by omega)
  · rw [(hHfn l hl).2, eval_mul, eval_mul, eval_pow, eval_pow, quadCharVal_eq_pow hF, ← hdiv2,
      show w - l = (q - 1) / 2 + (M - l) by omega, pow_add]
    ring

private lemma algA_step1_exists {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d e : ℕ} {ε : ℝ} (hF : ringChar F ≠ 2) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) ≤ e) :
    ∃ Fpoly U, IsAlgASolution F d e ε r Fpoly U := by
  set q := Fintype.card F; set M := algA_M d ε; set c := algA_c d ε
  set Λ : F[X] := X ^ q - X
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨-, h8e, -, -, hM128, -, -, hM_lt_q⟩ := algA_basic_bounds hq_pos hd hε hd_bound he
  have h2c := two_mul_algA_c d ε
  have h2e_lt_q : 2 * e < q := by omega
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ quadCharVal F (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hcount : S.card * M < c * (2 * e + 1) := by
    have h1 : S.card * M ≤ e * (2 * c) := by rw [h2c]; exact Nat.mul_le_mul_right M hSe
    nlinarith
  obtain ⟨E_coeff, hE_deg, hE_ne0, hE_van⟩ :=
    exists_sum_mul_pow_vanishing_hasseDeriv h2e_lt_q hcount
  set E : F[X] := ∑ i ∈ Finset.range c, E_coeff i * Λ ^ i
  set w := (q - 1) / 2 + M; set G : F[X] := g ^ w; set Fpoly : F[X] := E * G
  have hF_deg : Fpoly.natDegree ≤ algA_D q d ε := by
    rw [algA_D_def]
    have hE_lt := natDegree_baseLambda_sum_lt (by omega : 0 < c) h2e_lt_q hE_deg
    have hG_le : G.natDegree ≤ d * ((q - 1) / 2 + M) :=
      natDegree_pow_le.trans ((Nat.mul_le_mul_left w hg_deg).trans (by rw [mul_comm]))
    exact (natDegree_mul_le).trans
      ((Nat.add_le_add (le_of_lt hE_lt) hG_le).trans (by rw [add_comm]))
  obtain ⟨Wg, hWg_deg, hWg_eval⟩ := algA_wg_coeffs (M := M) hF hg_deg
  let V : ℕ → F[X] := fun l ↦ ∑ l₁ ∈ Finset.range (l + 1),
    extBaseLambdaSubPoly c l₁ E_coeff * Wg (l - l₁)
  have hV_deg : ∀ l < M, (V l).natDegree ≤ algA_u d e ε := fun l hl ↦ by
    rw [algA_u_def]
    refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
    rw [Finset.mem_range] at hl₁; dsimp only [Function.comp_def]
    exact (natDegree_mul_le).trans (add_le_add
      (natDegree_extBaseLambdaSubPoly_le (t := c) (l := l₁) hE_deg) (hWg_deg (l - l₁) (by omega)))
  have hV_eval : ∀ α : F, ∀ l < M,
      (hasseDeriv l Fpoly).eval α = r α * (V l).eval α := fun α l hl ↦ by
    have hev : (hasseDeriv l Fpoly).eval α = quadCharVal F (g.eval α) * (V l).eval α := by
      dsimp only [Fpoly, V]; rw [eval_hasseDeriv_mul_range, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
      rw [Finset.mem_range] at hl₁
      rw [eval_hasseDeriv_eq_extBaseLambdaSubPoly (by omega : l₁ < q) rfl α,
        hWg_eval (l - l₁) (by omega) α, eval_mul]
      ring
    by_cases hαS : α ∈ S
    · have hV0 : (V l).eval α = 0 := by
        dsimp only [V]; rw [eval_finsetSum]
        refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
        rw [Finset.mem_range] at hl₁
        rw [eval_mul, ← eval_hasseDeriv_eq_extBaseLambdaSubPoly (by omega : l₁ < q) rfl α,
          hE_van α hαS l₁ (by omega), zero_mul]
      rw [hev, hV0, mul_zero, mul_zero]
    · rw [hev, show r α = quadCharVal F (g.eval α) by simpa [S] using hαS]
  exact ⟨Fpoly, V, Or.inl (mul_ne_zero hE_ne0 (pow_ne_zero w hg_monic.ne_zero)),
    hF_deg, hV_deg, hV_eval⟩

private lemma algA_solution_Fpoly_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d e : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) ≤ e)
    {Fpoly : F[X]} {U : ℕ → F[X]} (hsol : IsAlgASolution F d e ε r Fpoly U) :
    Fpoly ≠ 0 := by
  intro hF0
  rcases hsol.not_all_zero with hne | ⟨l, hlM, hUl_ne0⟩
  · exact hne hF0
  · set q := Fintype.card F
    have hq_pos : 0 < q := Fintype.card_pos
    obtain ⟨hε_le, -, -, -, hM128, -, -, -⟩ := algA_basic_bounds hq_pos hd hε hd_bound he
    have hdM := d_mul_algA_M_lt hq_pos hd hε hd_bound he
    let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ quadCharVal F (g.eval α)
    have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
    let bad : Finset F := S ∪ g.roots.toFinset ∪ (U l).roots.toFinset
    have hcard_bad : bad.card ≤ e + d + algA_u d e ε := by
      have h1 := (Finset.card_union_le (S ∪ g.roots.toFinset) (U l).roots.toFinset).trans
        (Nat.add_le_add_right (Finset.card_union_le S g.roots.toFinset) _)
      have h2 := (Multiset.toFinset_card_le g.roots).trans ((card_roots' g).trans hg_deg)
      have h3 := (Multiset.toFinset_card_le (U l).roots).trans
        ((card_roots' (U l)).trans (hsol.natDegree_U l hlM))
      exact h1.trans (add_le_add (add_le_add hSe h2) h3)
    have hbad_lt_q : e + d + algA_u d e ε < q := by
      rw [algA_u_def]
      have hd_le : (d : ℝ) ≤ d * algA_M d ε := by
        exact_mod_cast (show d ≤ d * algA_M d ε from Nat.le_mul_of_pos_right d (by omega))
      have hreal : (e : ℝ) + (d : ℝ) + (2 * (e : ℝ) + (d : ℝ) * (algA_M d ε : ℝ)) < q := by
        have hεq : 0 < ε * (q : ℝ) := mul_pos hε (Nat.cast_pos.mpr hq_pos)
        nlinarith
      exact_mod_cast (by push_cast; exact hreal :
        ((e + d + (2 * e + d * algA_M d ε) : ℕ) : ℝ) < q)
    obtain ⟨α, -, hα_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_univ]; omega : bad.card < (Finset.univ : Finset F).card)
    have hrα : r α = quadCharVal F (g.eval α) := by
      simpa [S] using fun h ↦ hα_bad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hgα : g.eval α ≠ 0 := fun h0 ↦ hα_bad (Finset.mem_union_left _
      (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hg_monic.ne_zero).mpr h0))))
    have hUα : (U l).eval α ≠ 0 := fun h0 ↦ hα_bad (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((mem_roots hUl_ne0).mpr h0)))
    have hr_ne0 : r α ≠ 0 := by
      rw [hrα]; exact (quadCharVal_eq_zero_iff (g.eval α)).not.mpr hgα
    have hev := hsol.eval_eq α l hlM
    rw [hF0, map_zero, eval_zero] at hev
    exact mul_ne_zero hr_ne0 hUα hev.symm

private lemma algA_kB_lt_card {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q) (he : (e : ℝ) ≤ (1 / 8 - ε) * q) :
    3 * e + 4 * d * algA_M d ε < q := by
  have hdM := d_mul_algA_M_lt hq hd hε hd_bound he
  have hε_le := algA_eps_le hq he
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hreal : 3 * (e : ℝ) + 4 * ((d : ℝ) * (algA_M d ε : ℝ)) < q := by
    have hεq : 0 < ε * (q : ℝ) := mul_pos hε hq'
    nlinarith
  rw [show 3 * e + 4 * d * algA_M d ε = 3 * e + 4 * (d * algA_M d ε) by ring]
  exact_mod_cast (by push_cast; exact hreal : ((3 * e + 4 * (d * algA_M d ε) : ℕ) : ℝ) < q)

private lemma algA_step2_deg_lt_roots {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q) (he : (e : ℝ) ≤ (1 / 8 - ε) * q) :
    3 * (algA_M d ε / 8) * q + algA_D q d ε < (q - e) * algA_M d ε := by
  set M := algA_M d ε; set c := algA_c d ε; set t := 3 * (M / 8)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨-, -, -, -, hM128, h16d, -, -⟩ := algA_basic_bounds hq hd hε hd_bound he
  have hdM := d_mul_algA_M_lt hq hd hε hd_bound he
  have htc_r : ((t + c : ℕ) : ℝ) = (7 / 8 : ℝ) * (M : ℝ) :=
    eight_mul_three_add_half (eight_dvd_algA_M d ε)
  have hdiv_le : (q - 1) / 2 ≤ q / 2 := Nat.div_le_div_right (Nat.sub_le q 1)
  have hlhs : t * q + algA_D q d ε ≤ (t + c) * q + d * (q / 2) + d * M := by
    rw [algA_D_def]
    have h1 := Nat.mul_le_mul_left d hdiv_le
    nlinarith
  have heq_nat : e ≤ q := by exact_mod_cast (by nlinarith : (e : ℝ) ≤ q)
  have h2q_le : 2 * (q / 2 : ℕ) ≤ q := by omega
  have hd_half : (d : ℝ) * (q / 2 : ℕ) ≤ (1 / 32 : ℝ) * ε * (M : ℝ) * q := by
    have h1 : (d : ℝ) * (q / 2 : ℕ) ≤ (d : ℝ) * (q / 2 : ℝ) := by
      have : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
        have : (2 * (q / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast h2q_le
        linarith
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg d)
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hdM_le : (d : ℝ) * M ≤ (17 / 256 : ℝ) * ε * M * q := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have := mul_le_mul_of_nonneg_right hM1 (by positivity : (0 : ℝ) ≤ 17 / 256 * ε * q)
    linarith [hdM]
  have hreal : (((t + c) * q + d * (q / 2) + d * M : ℕ) : ℝ) < ((q - e : ℕ) : ℝ) * (M : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub heq_nat, htc_r]
    have hMq_pos : 0 < (M : ℝ) * q := by positivity
    nlinarith
  exact lt_of_le_of_lt hlhs (by exact_mod_cast hreal)

private lemma algA_step2_relation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d e : ℕ} {ε : ℝ} (hF : ringChar F ≠ 2) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) ≤ e)
    {Fpoly : F[X]} {U : ℕ → F[X]} (hsol : IsAlgASolution F d e ε r Fpoly U) :
    ∃ (A B : F[X]) (A_coeff B_coeff : ℕ → F[X]),
      A ≠ 0 ∧ B ≠ 0 ∧
      (∀ i ∈ Finset.range (3 * (algA_M d ε / 8)), (A_coeff i).natDegree ≤ e + 4 * d * algA_M d ε) ∧
      A = ∑ i ∈ Finset.range (3 * (algA_M d ε / 8)),
        A_coeff i * (X ^ Fintype.card F - X) ^ i ∧
      (∀ i ∈ Finset.range (3 * (algA_M d ε / 8) + algA_c d ε),
        (B_coeff i).natDegree ≤ 3 * e + 4 * d * algA_M d ε) ∧
      B = ∑ i ∈ Finset.range (3 * (algA_M d ε / 8) + algA_c d ε),
        B_coeff i * (X ^ Fintype.card F - X) ^ i ∧
      A * Fpoly = B * g ^ ((Fintype.card F - 1) / 2 + algA_M d ε) := by
  set q := Fintype.card F; set M := algA_M d ε; set c := algA_c d ε
  set t := 3 * (M / 8); set k := e + 4 * d * M
  set kB := 3 * e + 4 * d * M; set kT := 3 * e + 5 * d * M
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨-, -, -, -, hM128, -, -, hM_lt_q⟩ := algA_basic_bounds hq_pos hd hε hd_bound he
  have h8M := eight_dvd_algA_M d ε; have h2c := two_mul_algA_c d ε
  have hkB_lt_q : kB < q := algA_kB_lt_card hq_pos hd hε hd_bound he
  have hodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hdiv2 : (q - 1) / 2 = q / 2 := by omega
  set w := (q - 1) / 2 + M; set G : F[X] := g ^ w
  have hG_ne0 : G ≠ 0 := pow_ne_zero w hg_monic.ne_zero
  have hF_ne0 := algA_solution_Fpoly_ne_zero hd hε hd_bound he hg_monic hg_deg hr hsol
  obtain ⟨Wg, hWg_deg, hWg_eval⟩ := algA_wg_coeffs (M := M) hF hg_deg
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
    have ht_eq : t = 3 * a := rfl
    have hc_eq : c = 4 * a := by
      have : 2 * c = M := h2c
      omega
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
        rw [algA_u_def] at h2
        exact (natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans
          (by dsimp only [k, kT, M]; ring_nf; exact le_rfl))
      · have h1 := natDegree_extSubCoeffPolyLM_le (t + c) kB l₁ wv
        have h2 := hWg_deg (l - l₁) (by omega)
        exact (natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans
          (by dsimp only [kB, kT, M]; ring_nf; exact le_rfl))
    ext j; rw [coeff_zero]
    by_cases hj : j < kT + 1
    · exact congrFun hTuw0 (⟨l, hl⟩, ⟨j, hj⟩)
    · exact coeff_eq_zero_of_natDegree_lt (hD_deg.trans_lt (by omega))
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ quadCharVal F (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hvan : ∀ α ∈ Finset.univ \ S, ∀ l < M, (hasseDeriv l (A * Fpoly - B * G)).eval α = 0 := by
    intro α hα l hl
    have hrα : r α = quadCharVal F (g.eval α) := by simpa [S] using (Finset.mem_sdiff.mp hα).2
    rw [map_sub, eval_sub, eval_hasseDeriv_mul_range, eval_hasseDeriv_mul_range]
    have hdiff_eq :
        (∑ l₁ ∈ Finset.range (l + 1),
          (hasseDeriv l₁ A).eval α * (hasseDeriv (l - l₁) Fpoly).eval α) -
        (∑ l₁ ∈ Finset.range (l + 1),
          (hasseDeriv l₁ B).eval α * (hasseDeriv (l - l₁) G).eval α) =
        quadCharVal F (g.eval α) *
          (∑ l₁ ∈ Finset.range (l + 1),
            (extSubCoeffPolyLM F t k l₁ u * U (l - l₁) -
              extSubCoeffPolyLM F (t + c) kB l₁ wv * Wg (l - l₁))).eval α := by
      rw [← Finset.sum_sub_distrib, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
      rw [Finset.mem_range] at hl₁
      rw [eval_hasseDeriv_extCoeffPolyLM (by omega : l₁ < q) u α,
        eval_hasseDeriv_extCoeffPolyLM (by omega : l₁ < q) wv α,
        hsol.eval_eq α (l - l₁) (by omega), hrα, hWg_eval (l - l₁) (by omega) α,
        eval_sub, eval_mul, eval_mul]
      ring
    rw [hdiff_eq, hpoly_eq l hl, eval_zero, mul_zero]
  obtain ⟨hA_deg, -, ⟨A_coeff, hAdeg, hAsum⟩, hA_inj⟩ :=
    extCoeffPolyLM_props (by omega) (by omega) u
  obtain ⟨hB_deg, -, ⟨B_coeff, hBdeg, hBsum⟩, hB_inj⟩ :=
    extCoeffPolyLM_props (by omega) hkB_lt_q wv
  have hAF_deg : (A * Fpoly).natDegree < t * q + algA_D q d ε :=
    (natDegree_mul_le).trans_lt (Nat.add_lt_add_of_lt_of_le hA_deg hsol.natDegree_Fpoly)
  have hBG_deg : (B * G).natDegree < t * q + algA_D q d ε := by
    have hG_deg : G.natDegree ≤ d * ((q - 1) / 2 + M) :=
      natDegree_pow_le.trans ((Nat.mul_le_mul_left w hg_deg).trans (by rw [mul_comm]))
    refine (natDegree_mul_le).trans_lt ?_; rw [algA_D_def]
    calc B.natDegree + G.natDegree
        < (t + c) * q + d * ((q - 1) / 2 + M) := Nat.add_lt_add_of_lt_of_le hB_deg hG_deg
      _ = t * q + (d * ((q - 1) / 2 + M) + c * q) := by ring
  have hdeg_lt_roots : t * q + algA_D q d ε < (q - S.card) * M :=
    (algA_step2_deg_lt_roots hq_pos hd hε hd_bound he).trans_le
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hSe q))
  have hdiff_deg : (A * Fpoly - B * G).natDegree < (Finset.univ \ S).card * M := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
    exact ((natDegree_sub_le _ _).trans_lt (max_lt hAF_deg hBG_deg)).trans hdeg_lt_roots
  have hAB_eq : A * Fpoly = B * G :=
    sub_eq_zero.mp (eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt hvan hdiff_deg)
  have hA_ne0 : A ≠ 0 := fun hA0 ↦ huw0 (Prod.ext (hA_inj hA0) (hB_inj
    ((mul_eq_zero.mp (by rw [← hAB_eq, hA0, zero_mul] : B * G = 0)).resolve_right hG_ne0)))
  have hB_ne0 : B ≠ 0 := fun hB0 ↦ hA_ne0 ((mul_eq_zero.mp
    (by rw [hAB_eq, hB0, zero_mul] : A * Fpoly = 0)).resolve_right hF_ne0)
  exact ⟨A, B, A_coeff, B_coeff, hA_ne0, hB_ne0, hAdeg, hAsum, hBdeg, hBsum, hAB_eq⟩

private lemma algA_interval_classification {q d e M μA μB μF μg : ℕ} {ε : ℝ}
    (hq_pos : 0 < q) (hodd : q % 2 = 1) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q)
    (he : (e : ℝ) ≤ (1 / 8 - ε) * q)
    (hM_eq : M = algA_M d ε) (h8M : 8 ∣ M)
    (hcount : μA + μF = μB + ((q - 1) / 2 + M) * μg)
    (hμA_mod : μA % q ≤ e + 4 * d * M + 3 * (M / 8) - 1)
    (hμB_mod : μB % q ≤ 3 * e + 4 * d * M + 7 * (M / 8) - 1) :
    (μg = 1 → InAlgAInterval q μF ∧ 1 ≤ μF) ∧ (μg = 0 → ¬ InAlgAInterval q μF) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hdM := d_mul_algA_M_lt hq_pos hd hε hd_bound he
  obtain ⟨-, -, -, -, hM128, -, -, -⟩ := algA_basic_bounds hq_pos hd hε hd_bound he
  rw [← hM_eq] at hdM hM128
  have hM_le_dM : M ≤ d * M := Nat.le_mul_of_pos_left M hd
  have hM_div8 : 8 * (M / 8) = M := Nat.mul_div_cancel' h8M
  have hdivA := Nat.div_add_mod μA q
  have hdivB := Nat.div_add_mod μB q
  have hremA : μA % q ≤ e + 4 * d * M + 3 * (M / 8) := by omega
  have hremB : μB % q ≤ 3 * e + 4 * d * M + 7 * (M / 8) := by omega
  have hremA_8' : 8 * (μA % q) ≤ 8 * e + 35 * (d * M) := by
    calc 8 * (μA % q) ≤ 8 * (e + 4 * d * M + 3 * (M / 8)) := Nat.mul_le_mul_left 8 hremA
      _ = 8 * e + 32 * (d * M) + 3 * (8 * (M / 8)) := by ring
      _ ≤ 8 * e + 32 * (d * M) + 3 * (d * M) := by rw [hM_div8]; omega
      _ = 8 * e + 35 * (d * M) := by ring
  have hremB_8' : 8 * (μB % q) ≤ 24 * e + 39 * (d * M) := by
    calc 8 * (μB % q) ≤ 8 * (3 * e + 4 * d * M + 7 * (M / 8)) := Nat.mul_le_mul_left 8 hremB
      _ = 24 * e + 32 * (d * M) + 7 * (8 * (M / 8)) := by ring
      _ ≤ 24 * e + 32 * (d * M) + 7 * (d * M) := by rw [hM_div8]; omega
      _ = 24 * e + 39 * (d * M) := by ring
  have hεq : 0 < ε * (q : ℝ) := mul_pos hε hq'
  have hA_real : 8 * (e : ℝ) + 35 * ((d : ℝ) * (M : ℝ)) < q := by
    nlinarith only [he, hdM, hq', hεq]
  have hBM_real : 24 * (e : ℝ) + 47 * ((d : ℝ) * (M : ℝ)) < 3 * q := by
    nlinarith only [he, hdM, hq', hεq]
  have hA_nat : 8 * e + 35 * (d * M) < q := by
    exact_mod_cast (by push_cast; exact hA_real : ((8 * e + 35 * (d * M) : ℕ) : ℝ) < q)
  have hBM_nat : 24 * e + 47 * (d * M) < 3 * q := by
    exact_mod_cast (by push_cast; exact hBM_real : ((24 * e + 47 * (d * M) : ℕ) : ℝ) < 3 * q)
  have hA8_lt_q : 8 * (μA % q) < q := by omega
  have hB8_M_lt_3q : 8 * (μB % q) + 8 * M < 3 * q := by omega
  have hB8_lt_3q : 8 * (μB % q) < 3 * q := by omega
  constructor
  · intro hμg1
    rw [hμg1, mul_one, show (q - 1) / 2 = q / 2 by omega] at hcount
    have hrem_pos : 0 < μB % q + q / 2 + M - μA % q := by omega
    have hrem_lo_8 : 3 * q < 8 * (μB % q + q / 2 + M - μA % q) := by omega
    have hrem_hi_8 : 8 * (μB % q + q / 2 + M - μA % q) < 7 * q := by omega
    have hrem_lt_q : μB % q + q / 2 + M - μA % q < q := by omega
    have hq_le : μA / q ≤ μB / q := by
      by_contra hlt
      have h1 : μB / q + 1 ≤ μA / q := by omega
      have h2 : q * (μB / q) + q ≤ q * (μA / q) := by nlinarith
      have h3 : μB % q + q / 2 + M < q + μA % q := by omega
      omega
    have hF_eq : μF = q * (μB / q - μA / q) + (μB % q + q / 2 + M - μA % q) := by
      have hmul_sub : q * (μB / q - μA / q) + q * (μA / q) = q * (μB / q) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hq_le]
      omega
    have hF_mod : μF % q = μB % q + q / 2 + M - μA % q := by
      rw [hF_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_q]
    refine ⟨?_, by omega⟩
    rw [inAlgAInterval_iff, hF_mod]
    exact ⟨by omega, by omega⟩
  · intro hμg0
    rw [hμg0, mul_zero, add_zero] at hcount
    rw [inAlgAInterval_iff]
    by_cases hle : μA % q ≤ μB % q
    · have hq_le : μA / q ≤ μB / q := by
        by_contra hlt
        have h1 : μB / q + 1 ≤ μA / q := by omega
        have h2 : q * (μB / q) + q ≤ q * (μA / q) := by nlinarith
        have h3 := Nat.mod_lt μB hq_pos
        omega
      have hF_eq : μF = q * (μB / q - μA / q) + (μB % q - μA % q) := by
        have hmul_sub : q * (μB / q - μA / q) + q * (μA / q) = q * (μB / q) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hq_le]
        omega
      have hF_mod : μF % q = μB % q - μA % q := by
        rw [hF_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      intro hmem
      rw [hF_mod] at hmem
      omega
    · have hq_lt : μA / q < μB / q := by
        by_contra hge
        have h1 : q * (μB / q) ≤ q * (μA / q) := Nat.mul_le_mul_left q (by omega)
        omega
      have hF_eq : μF = q * (μB / q - μA / q - 1) + (q + μB % q - μA % q) := by
        have h2 : q * (μB / q) = q * (μB / q - μA / q - 1) + q * (μA / q) + q := by
          calc q * (μB / q) = q * ((μB / q - μA / q - 1) + (μA / q + 1)) := by
                congr 1; omega
            _ = q * (μB / q - μA / q - 1) + q * (μA / q) + q := by ring
        omega
      have hF_mod : μF % q = q + μB % q - μA % q := by
        rw [hF_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      intro hmem
      rw [hF_mod] at hmem
      omega

/-- **Correctness of `Algorithm A` (`Section 3`, , and `Section 1`, Theorem 1)**:
over a finite field `F` of odd characteristic and cardinality `q`, if `d ≤ (ε / 16) * √q`,
`e ≤ (1 / 8 - ε) * q`, and `g` is a monic squarefree polynomial of degree at most `d` whose
quadratic character evaluation is within Hamming distance `e` of `r`, then `algA F d e ε r = g`. -/
theorem algA_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d e : ℕ} {ε : ℝ}
    (hF : ringChar F ≠ 2) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_sf : Squarefree g) (hg_deg : g.natDegree ≤ d)
    {r : F → F} (hr : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) ≤ e) :
    algA F d e ε r = g := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact algA_eq_one_of_zero hg_monic hg_deg r
  · set q := Fintype.card F; set M := algA_M d ε; set c := algA_c d ε
    have hq_pos : 0 < q := Fintype.card_pos
    have hodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
    have hex := algA_step1_exists hF hd_pos hε hd_bound he hg_monic hg_deg hr
    rw [algA_def, dite_eq_left hex]
    set Fpoly := hex.choose
    have hsol : IsAlgASolution F d e ε r Fpoly hex.choose_spec.choose :=
      hex.choose_spec.choose_spec
    have hF0 := algA_solution_Fpoly_ne_zero hd_pos hε hd_bound he hg_monic hg_deg hr hsol
    obtain ⟨A, B, A_coeff, B_coeff, hA0, hB0, hAdeg, hAsum, hBdeg, hBsum, hABeq⟩ :=
      algA_step2_relation hF hd_pos hε hd_bound he hg_monic hg_deg hr hsol
    have h8M := eight_dvd_algA_M d ε
    have hkB_lt_q := algA_kB_lt_card hq_pos hd_pos hε hd_bound he
    have hclass : ∀ H : F[X], Irreducible H → H.Monic →
        let μF := (UniqueFactorizationMonoid.normalizedFactors Fpoly).count H
        let μg := (UniqueFactorizationMonoid.normalizedFactors g).count H
        (μg = 1 → InAlgAInterval q μF ∧ 1 ≤ μF) ∧ (μg = 0 → ¬ InAlgAInterval q μF) := by
      intro H hHirr hHmon
      set μA := (UniqueFactorizationMonoid.normalizedFactors A).count H
      set μF := (UniqueFactorizationMonoid.normalizedFactors Fpoly).count H
      set μB := (UniqueFactorizationMonoid.normalizedFactors B).count H
      set μg := (UniqueFactorizationMonoid.normalizedFactors g).count H
      have hcount_eq : μA + μF = μB + ((q - 1) / 2 + M) * μg := by
        have h1 := congrArg (fun P : F[X] ↦
          (UniqueFactorizationMonoid.normalizedFactors P).count H) hABeq
        rwa [UniqueFactorizationMonoid.normalizedFactors_mul hA0 hF0,
          UniqueFactorizationMonoid.normalizedFactors_mul hB0
            (pow_ne_zero _ hg_monic.ne_zero),
          UniqueFactorizationMonoid.normalizedFactors_pow,
          Multiset.count_add, Multiset.count_add, Multiset.count_nsmul] at h1
      set t := 3 * (M / 8); set k := e + 4 * d * M; set kB := 3 * e + 4 * d * M
      have hA_dvd := (count_normalizedFactors_eq_iff hA0 hHirr hHmon μA).mp rfl
      have hB_dvd := (count_normalizedFactors_eq_iff hB0 hHirr hHmon μB).mp rfl
      have hμA_mod : μA % q ≤ k + t - 1 := by
        rw [hAsum] at hA0 hA_dvd
        exact mod_card_le_of_dvd_sum_mul_pow (by omega) hAdeg hA0 hHirr hA_dvd.1 hA_dvd.2
      have hμB_mod : μB % q ≤ kB + (t + c) - 1 := by
        rw [hBsum] at hB0 hB_dvd
        exact mod_card_le_of_dvd_sum_mul_pow hkB_lt_q hBdeg hB0 hHirr hB_dvd.1 hB_dvd.2
      have hμB_mod' : μB % q ≤ 3 * e + 4 * d * M + 7 * (M / 8) - 1 := by
        have htc_eq : t + c = 7 * (M / 8) := by
          have h2c := two_mul_algA_c d ε
          have hdiv8 : 8 * (M / 8) = M := Nat.mul_div_cancel' h8M
          change 3 * (M / 8) + algA_c d ε = 7 * (M / 8)
          omega
        rwa [← htc_eq]
      exact algA_interval_classification hq_pos hodd hd_pos hε hd_bound he rfl h8M
        hcount_eq hμA_mod hμB_mod'
    set J := (UniqueFactorizationMonoid.normalizedFactors Fpoly).toFinset.filter fun H ↦
      InAlgAInterval (Fintype.card F)
        ((UniqueFactorizationMonoid.normalizedFactors Fpoly).count H)
    have hJ_eq : J = (UniqueFactorizationMonoid.normalizedFactors g).toFinset := by
      ext H; simp only [J, Finset.mem_filter, Multiset.mem_toFinset]
      constructor
      · rintro ⟨hmem, hInt⟩
        have hHirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor H hmem
        have hHmon := monic_of_mem_normalizedFactors hmem
        have hc := hclass H hHirr hHmon
        by_contra hnot
        have hcnt0 : (UniqueFactorizationMonoid.normalizedFactors g).count H = 0 :=
          Multiset.count_eq_zero.mpr hnot
        exact hc.2 hcnt0 hInt
      · intro hmem
        have hHirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor H hmem
        have hHmon := monic_of_mem_normalizedFactors hmem
        have hcnt1 : (UniqueFactorizationMonoid.normalizedFactors g).count H = 1 := by
          have hpos : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors g).count H :=
            Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)
          have hle1 : (UniqueFactorizationMonoid.normalizedFactors g).count H ≤ 1 := by
            by_contra hgt
            exact hHirr.not_isUnit (hg_sf H (sq H ▸
              (count_normalizedFactors_dvd_iff hg_monic.ne_zero hHirr hHmon 2).mpr (by omega)))
          omega
        have hc := (hclass H hHirr hHmon).1 hcnt1
        exact ⟨Multiset.count_pos.mp (by omega), hc.1⟩
    change (∏ H ∈ J, H) = g
    rw [hJ_eq, prod_toFinset_normalizedFactors_of_squarefree hg_monic hg_sf]

end AlgAProof

/-! ### Section 1 Squarefree-Core Recovery Corollaries -/

section SquarefreeCore

private lemma quadChar_monic_squarefree_unique {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d e : ℕ} {ε : ℝ} (hF : ringChar F ≠ 2) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g gbar g' : F[X]} (hg_deg : g.natDegree ≤ d)
    (hgbar_m : gbar.Monic) (hgbar_sf : Squarefree gbar) (hgbar_deg : gbar.natDegree ≤ d)
    (hgbar_dist : hammingDist (fun α ↦ quadCharVal F (g.eval α))
      (fun α ↦ quadCharVal F (gbar.eval α)) ≤ g.natDegree / 2)
    (hg'_m : g'.Monic) (hg'_sf : Squarefree g') (hg'_deg : g'.natDegree ≤ d)
    (hg'_dist : hammingDist (fun α ↦ quadCharVal F (g.eval α))
      (fun α ↦ quadCharVal F (g'.eval α)) ≤ d) :
    g' = gbar := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact (eq_one_of_monic_natDegree_zero hg'_m (Nat.le_zero.mp hg'_deg)).trans
      (eq_one_of_monic_natDegree_zero hgbar_m (Nat.le_zero.mp hgbar_deg)).symm
  · by_contra hne
    set q := Fintype.card F
    have hq_pos : 0 < q := Fintype.card_pos
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    obtain ⟨hε_le, -, hsqrt, hq16384, -, -, -, -⟩ :=
      algA_basic_bounds hq_pos hd_pos hε hd_bound he
    have hweil := hammingDist_quadChar_ge_of_monic_squarefree hF (half_pos hε)
      (by linarith : (d : ℝ) ≤ (ε / 2) / 8 * Real.sqrt q)
      hg'_m hg'_sf hgbar_m hgbar_sf hg'_deg hgbar_deg hne
    have htri := hammingDist_triangle (fun α ↦ quadCharVal F (g'.eval α))
      (fun α ↦ quadCharVal F (g.eval α)) (fun α ↦ quadCharVal F (gbar.eval α))
    rw [hammingDist_comm (fun α ↦ quadCharVal F (g'.eval α))
      (fun α ↦ quadCharVal F (g.eval α))] at htri
    have hupper : hammingDist (fun α ↦ quadCharVal F (g'.eval α))
        (fun α ↦ quadCharVal F (gbar.eval α)) ≤ 2 * d := by
      have : g.natDegree / 2 ≤ d := (Nat.div_le_self _ 2).trans hg_deg
      omega
    have hupper_r : (hammingDist (fun α ↦ quadCharVal F (g'.eval α))
        (fun α ↦ quadCharVal F (gbar.eval α)) : ℝ) ≤ 2 * d := by exact_mod_cast hupper
    have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq'.le
    have hsqrt_le : Real.sqrt q ≤ (q : ℝ) / 128 := by nlinarith
    have h2d_lt : 2 * (d : ℝ) < (1 / 2 - ε / 2) * q := by nlinarith
    linarith

/-- **General monic squarefree-core recovery (`Section 1`, lines 120–122)**: for a general monic
polynomial `g : F[X]` of degree at most `d ≤ (ε / 16) * √q` over a finite field `F` of odd
characteristic, if `e ≤ (1 / 8 - ε) * q` and
`hammingDist r (quadCharVal F ∘ g.eval) + g.natDegree / 2 ≤ e`, then `algA F d e ε r` returns the
unique monic squarefree polynomial `gbar` of degree at most `d` satisfying
`hammingDist (quadCharVal F ∘ g.eval) (quadCharVal F ∘ gbar.eval) ≤ d`. -/
theorem algA_squarefreeCore_recovery {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d e : ℕ} {ε : ℝ} (hF : ringChar F ≠ 2) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d) {r : F → F}
    (hr : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) + (g.natDegree / 2 : ℕ) ≤ e) :
    let gbar := algA F d e ε r
    gbar.Monic ∧ Squarefree gbar ∧ gbar.natDegree ≤ d ∧
      hammingDist (fun α ↦ quadCharVal F (g.eval α))
        (fun α ↦ quadCharVal F (gbar.eval α)) ≤ g.natDegree / 2 ∧
      ∀ g' : F[X], g'.Monic → Squarefree g' → g'.natDegree ≤ d →
        hammingDist (fun α ↦ quadCharVal F (g.eval α))
          (fun α ↦ quadCharVal F (g'.eval α)) ≤ d → g' = gbar := by
  obtain ⟨lam, gbar, h, -, hgbar_m, hgbar_sf, hh_m, hg_eq, hdeg⟩ :=
    exists_eq_C_mul_squarefree_mul_sq hg_monic.ne_zero
  have hlam : lam = 1 := by
    have hlc := congrArg leadingCoeff hg_eq
    rw [hg_monic.leadingCoeff, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      hgbar_m.leadingCoeff, mul_one, pow_two, leadingCoeff_mul, hh_m.leadingCoeff, mul_one,
      mul_one] at hlc
    exact hlc.symm
  have hg_eq' : g = C 1 * gbar * h ^ 2 := by simpa [hlam] using hg_eq
  have hdist_core : hammingDist (fun α ↦ quadCharVal F (g.eval α))
      (fun α ↦ quadCharVal F (gbar.eval α)) ≤ g.natDegree / 2 := by
    simpa [hlam] using hammingDist_quadChar_comp_le_natDegree_div_two hg_monic.ne_zero hg_eq'
  have hr_gbar : (hammingDist r (fun α ↦ quadCharVal F (gbar.eval α)) : ℝ) ≤ e := by
    have htri := hammingDist_triangle r (fun α ↦ quadCharVal F (g.eval α))
      (fun α ↦ quadCharVal F (gbar.eval α))
    have htri_r : (hammingDist r (fun α ↦ quadCharVal F (gbar.eval α)) : ℝ) ≤
        (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) + (g.natDegree / 2 : ℕ) := by
      exact_mod_cast htri.trans (Nat.add_le_add_left hdist_core _)
    exact htri_r.trans hr
  have halg : algA F d e ε r = gbar :=
    algA_eq hF hε hd_bound he hgbar_m hgbar_sf (by omega) hr_gbar
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [halg]
  · rwa [halg]
  · rw [halg]; omega
  · rwa [halg]
  · intro g' hg'_m hg'_sf hg'_deg hg'_dist
    rw [halg]
    exact quadChar_monic_squarefree_unique hF hε hd_bound he hg_deg hgbar_m hgbar_sf (by omega)
      hdist_core hg'_m hg'_sf hg'_deg hg'_dist

/-- **Direct-radius monic squarefree-core recovery (`Section 1`)**: if `g` is monic of degree
`≤ d ≤ (ε / 32) * √q` and `hammingDist r (quadCharVal F ∘ g.eval) ≤ e ≤ (1 / 8 - ε) * q`,
running `algA F d (e + d / 2) (ε / 2) r` recovers the unique monic squarefree core of `g`. -/
theorem algA_squarefreeCore_recovery_half_eps {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d e : ℕ} {ε : ℝ} (hF : ringChar F ≠ 2) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 32 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 8 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d) {r : F → F}
    (hr : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) ≤ e) :
    let gbar := algA F d (e + d / 2) (ε / 2) r
    gbar.Monic ∧ Squarefree gbar ∧ gbar.natDegree ≤ d ∧
      hammingDist (fun α ↦ quadCharVal F (g.eval α))
        (fun α ↦ quadCharVal F (gbar.eval α)) ≤ g.natDegree / 2 ∧
      ∀ g' : F[X], g'.Monic → Squarefree g' → g'.natDegree ≤ d →
        hammingDist (fun α ↦ quadCharVal F (g.eval α))
          (fun α ↦ quadCharVal F (g'.eval α)) ≤ d → g' = gbar := by
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hd_half : (d : ℝ) ≤ (ε / 2) / 16 * Real.sqrt q := by linarith
  have he_half : ((e + d / 2 : ℕ) : ℝ) ≤ (1 / 8 - ε / 2) * q := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [Nat.zero_div, add_zero]; nlinarith
    · have hε_le := algA_eps_le hq_pos he
      obtain ⟨-, -, hsqrt, -, -, -, -, -⟩ := algA_basic_bounds hq_pos hd_pos (half_pos hε) hd_half
        (by nlinarith : (e : ℝ) ≤ (1 / 8 - ε / 2) * q)
      have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq'.le
      have hsqrt_le : Real.sqrt q ≤ (q : ℝ) / 128 := by nlinarith
      have hd2_le : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
        have : (2 * (d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d 2
        linarith
      rw [Nat.cast_add]; nlinarith
  have hr_shift : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) +
      (g.natDegree / 2 : ℕ) ≤ (e + d / 2 : ℕ) := by
    have hdiv : g.natDegree / 2 ≤ d / 2 := Nat.div_le_div_right hg_deg
    have hdiv_r : ((g.natDegree / 2 : ℕ) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_add]; linarith
  exact algA_squarefreeCore_recovery hF (half_pos hε) hd_half he_half hg_monic hg_deg hr_shift

end SquarefreeCore

/-! ### Alternate pseudopolynomial analysis of `Algorithm A` (`Section 5.6`) -/

section AlternateAnalysis

private lemma algA_alt_bounds {q d e : ℕ} {ε : ℝ} (hq : 0 < q) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt q) (he : (e : ℝ) ≤ (1 / 32 - ε) * q) :
    ε ≤ 1 / 32 ∧ 32 * e < q ∧ 512 ≤ Real.sqrt q ∧ 262144 ≤ q ∧ 512 ≤ algA_M d ε ∧
      4 * e < q ∧ 6 * e + 2 * d * algA_M d ε < q ∧
      8 * (4 * e + algA_M d ε / 4 + algA_M d ε) < q ∧
      8 * (6 * e + 2 * d * algA_M d ε + algA_M d ε) < 3 * q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hε_le : ε ≤ 1 / 32 := by
    have hprod : 0 ≤ (1 / 32 - ε) * q := (Nat.cast_nonneg e).trans he
    linarith [nonneg_of_mul_nonneg_left hprod hq']
  have he8 : (e : ℝ) ≤ (1 / 8 - ε) * q := by nlinarith
  obtain ⟨-, -, -, -, -, -, -, -⟩ := algA_basic_bounds hq hd hε hd_bound he8
  have hdM := d_mul_algA_M_lt hq hd hε hd_bound he8
  have h32e : 32 * e < q := by exact_mod_cast (by nlinarith : (32 * e : ℝ) < q)
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : 512 ≤ Real.sqrt q := by
    have := Real.sqrt_nonneg q
    nlinarith
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq'.le
  have hq_big : 262144 ≤ q := by exact_mod_cast (by nlinarith : (262144 : ℝ) ≤ q)
  have hge64 : (64 : ℝ) ≤ (2 * d : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hceil_ge : 64 ≤ Nat.ceil ((2 * d : ℝ) / ε) := by
    by_contra hlt
    have hlt_r : ((Nat.ceil ((2 * d : ℝ) / ε) : ℕ) : ℝ) < 64 := by
      exact_mod_cast (by omega : Nat.ceil ((2 * d : ℝ) / ε) < 64)
    linarith [Nat.le_ceil ((2 * d : ℝ) / ε)]
  have hM512 : 512 ≤ algA_M d ε := by rw [algA_M_def]; omega
  have hM_le_dM : algA_M d ε ≤ d * algA_M d ε := Nat.le_mul_of_pos_left _ hd
  have hM_div4 : 4 * (algA_M d ε / 4) ≤ algA_M d ε := Nat.mul_div_le _ 4
  have hεq_pos : 0 < ε * (q : ℝ) := mul_pos hε hq'
  have h1 : 8 * (4 * e + algA_M d ε / 4 + algA_M d ε) < q := by
    have hle : 8 * (4 * e + algA_M d ε / 4 + algA_M d ε) ≤
        32 * e + 10 * (d * algA_M d ε) := by
      have : 8 * (algA_M d ε / 4) ≤ 2 * algA_M d ε := by omega
      linarith [hM_le_dM]
    have hreal : (32 * (e : ℝ) + 10 * ((d : ℝ) * (algA_M d ε : ℝ))) < q := by
      nlinarith [hεq_pos]
    exact lt_of_le_of_lt hle (by exact_mod_cast (by push_cast; exact hreal :
      ((32 * e + 10 * (d * algA_M d ε) : ℕ) : ℝ) < q))
  have h2 : 8 * (6 * e + 2 * d * algA_M d ε + algA_M d ε) < 3 * q := by
    have hle : 8 * (6 * e + 2 * d * algA_M d ε + algA_M d ε) ≤
        48 * e + 24 * (d * algA_M d ε) := by
      have : algA_M d ε ≤ d * algA_M d ε := hM_le_dM
      linarith
    have hreal : (48 * (e : ℝ) + 24 * ((d : ℝ) * (algA_M d ε : ℝ))) < 3 * q := by
      nlinarith [hεq_pos]
    exact lt_of_le_of_lt hle (by exact_mod_cast (by push_cast; exact hreal :
      ((48 * e + 24 * (d * algA_M d ε) : ℕ) : ℝ) < 3 * q))
  exact ⟨hε_le, h32e, hsqrt, hq_big, hM512, by omega, by omega, h1, h2⟩

/-- **Alternate Section 5.6 pseudopolynomial relation**:
when `g` has no roots in `F`, `1 ≤ d ≤ (ε / 16) * √q`, `e ≤ (1 / 32 - ε) * q`, and `(Fpoly, U)`
satisfies `IsAlgASolution F d e ε r Fpoly U`, a high-multiplicity error-locator `E'` with
`E'.natDegree < (M / 4) * q` and `pdeg F E' ≤ 4 * e` turns `E' * Fpoly * g ^ ((q - 1) / 2 + M)` into
a genuine `(6 * e + 2 * d * M)`-pseudopolynomial `B` of degree `< M * q`. -/
theorem algA_alternate_relation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d e : ℕ} {ε : ℝ} (hF : ringChar F ≠ 2) (hd : 1 ≤ d) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 32 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree ≤ d)
    (hg_noroots : ∀ α : F, g.eval α ≠ 0)
    {r : F → F} (hr : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) ≤ e)
    {Fpoly : F[X]} {U : ℕ → F[X]} (hsol : IsAlgASolution F d e ε r Fpoly U) :
    ∃ E' B : F[X], E' ≠ 0 ∧ B ≠ 0 ∧ pdeg F E' ≤ 4 * e ∧
      E'.natDegree < (algA_M d ε / 4) * Fintype.card F ∧
      pdeg F B ≤ 6 * e + 2 * d * algA_M d ε ∧
      B.natDegree < algA_M d ε * Fintype.card F ∧
      E' * Fpoly * g ^ ((Fintype.card F - 1) / 2 + algA_M d ε) = B := by
  set q := Fintype.card F; set M := algA_M d ε; set c' := M / 4
  have hq_pos : 0 < q := Fintype.card_pos; have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have he8 : (e : ℝ) ≤ (1 / 8 - ε) * q := by nlinarith
  obtain ⟨hε_le, h32e, hsqrt, hq_big, hM512, h4e_lt_q, h6e_lt_q, -, -⟩ :=
    algA_alt_bounds hq_pos hd hε hd_bound he
  obtain ⟨-, -, -, -, -, h16d, -, hM_lt_q⟩ := algA_basic_bounds hq_pos hd hε hd_bound he8
  have hdM := d_mul_algA_M_lt hq_pos hd hε hd_bound he8
  have h8M := eight_dvd_algA_M d ε; have h2c := two_mul_algA_c d ε
  have h4M : 4 * c' = M := Nat.mul_div_cancel' (dvd_trans (by decide : 4 ∣ 8) h8M)
  have hc'_pos : 1 ≤ c' := by omega
  let S : Finset F := Finset.univ.filter fun α ↦ r α ≠ quadCharVal F (g.eval α)
  have hSe : S.card ≤ e := card_filter_ne_le_of_hammingDist hr
  have hcount : S.card * M < c' * (4 * e + 1) := by
    have h1 : S.card * M ≤ e * (4 * c') := by rw [h4M]; exact Nat.mul_le_mul_right M hSe
    nlinarith
  obtain ⟨E', hE'_ne0, hE'_deg, hE'_pdeg_lt, hE'_van⟩ :=
    exists_pseudopoly_vanishing_hasseDeriv (F := F) (S := S) (c := c') (k := 4 * e + 1) (M := M)
      (by omega) hcount
  have hE'_pdeg : pdeg F E' ≤ 4 * e := Nat.lt_succ_iff.mp hE'_pdeg_lt
  have hF_ne0 := algA_solution_Fpoly_ne_zero hd hε hd_bound he8 hg_monic hg_deg hr hsol
  have hodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hdiv2 : (q - 1) / 2 = q / 2 := by omega
  set w := (q - 1) / 2 + M; set G : F[X] := g ^ w; set B : F[X] := E' * Fpoly * G
  have hG_ne0 : G ≠ 0 := pow_ne_zero w hg_monic.ne_zero
  have hB_ne0 : B ≠ 0 := mul_ne_zero (mul_ne_zero hE'_ne0 hF_ne0) hG_ne0
  obtain ⟨Wg, hWg_deg, hWg_eval⟩ := algA_wg_coeffs (M := M) hF hg_deg
  have hB_deg : B.natDegree < M * q := by
    have hF_le : Fpoly.natDegree ≤ d * ((q - 1) / 2 + M) + algA_c d ε * q := by
      simpa only [algA_D_def] using hsol.natDegree_Fpoly
    have hG_le : G.natDegree ≤ d * ((q - 1) / 2 + M) :=
      natDegree_pow_le.trans ((Nat.mul_le_mul_left w hg_deg).trans (by rw [mul_comm]))
    have h_div2_le : 2 * ((q - 1) / 2) ≤ q := by omega
    have h_extra : 2 * d * ((q - 1) / 2 + M) < (M / 4) * q := by
      have hd_M32 : 512 * d ≤ M := by
        have h1 : (512 * d : ℝ) ≤ M := by nlinarith
        exact_mod_cast h1
      have h2d_div2 : 2 * d * ((q - 1) / 2) ≤ d * q := by
        calc 2 * d * ((q - 1) / 2) = d * (2 * ((q - 1) / 2)) := by ring
          _ ≤ d * q := Nat.mul_le_mul_left d h_div2_le
      have h2dM_lt : 2 * d * M < q := by exact_mod_cast (by nlinarith : (2 * d * M : ℝ) < q)
      have hq_le_c : q ≤ (M / 4) * q := Nat.le_mul_of_pos_left q hc'_pos
      have h1 : 128 * (d * q) ≤ (M / 4) * q := by
        calc 128 * (d * q) = (128 * d) * q := by ring
          _ ≤ (M / 4) * q := Nat.mul_le_mul_right q (by omega)
      have h2 : 8 * (2 * d * M) ≤ (M / 4) * q := by nlinarith
      rw [Nat.mul_add]; omega
    have hc_sum : c' + algA_c d ε + M / 4 = M := by
      have : c' = M / 4 := rfl
      omega
    have hsum_c : c' * q + algA_c d ε * q + (M / 4) * q = M * q := by
      calc c' * q + algA_c d ε * q + (M / 4) * q = (c' + algA_c d ε + M / 4) * q := by ring
        _ = M * q := by rw [hc_sum]
    calc B.natDegree ≤ (E' * Fpoly).natDegree + G.natDegree := natDegree_mul_le
      _ ≤ E'.natDegree + Fpoly.natDegree + G.natDegree := add_le_add natDegree_mul_le le_rfl
      _ < c' * q + (d * ((q - 1) / 2 + M) + algA_c d ε * q) + d * ((q - 1) / 2 + M) :=
        Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hE'_deg hF_le) hG_le
      _ = c' * q + algA_c d ε * q + 2 * d * ((q - 1) / 2 + M) := by ring
      _ < c' * q + algA_c d ε * q + (M / 4) * q := Nat.add_lt_add_left h_extra _
      _ = M * q := hsum_c
  have hB_pd_deg : ∀ l < M, (pseudoDeriv F l B).natDegree ≤ 6 * e + 2 * d * M := fun l hl ↦ by
    let B_poly : F[X] := ∑ l₁ ∈ Finset.range (l + 1),
      pseudoDeriv F l₁ E' * ∑ l₂ ∈ Finset.range (l - l₁ + 1), U l₂ * Wg (l - l₁ - l₂)
    have hB_poly_deg : B_poly.natDegree ≤ 6 * e + 2 * d * M := by
      refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun l₁ hl₁ ↦ ?_⟩
      rw [Finset.mem_range] at hl₁
      have hinner_deg : (∑ l₂ ∈ Finset.range (l - l₁ + 1), U l₂ * Wg (l - l₁ - l₂)).natDegree ≤
          2 * e + 2 * d * M := by
        refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun l₂ hl₂ ↦ ?_⟩
        rw [Finset.mem_range] at hl₂
        have hU2 := hsol.natDegree_U l₂ (by omega)
        rw [algA_u_def] at hU2
        exact (natDegree_mul_le).trans
          ((Nat.add_le_add hU2 (hWg_deg _ (by omega))).trans
            (by dsimp only [M]; ring_nf; exact le_rfl))
      exact (natDegree_mul_le).trans ((Nat.add_le_add
        ((natDegree_pseudoDeriv_le_pdeg F l₁ E').trans hE'_pdeg) hinner_deg).trans
        (by dsimp only [M]; ring_nf; exact le_rfl))
    have hB_eval : ∀ α : F, (hasseDeriv l B).eval α = B_poly.eval α := fun α ↦ by
      have hB_mul : B = E' * (Fpoly * G) := by dsimp [B]; ring
      by_cases hαS : α ∈ S
      · have hL : (hasseDeriv l B).eval α = 0 := by
          rw [hB_mul, eval_hasseDeriv_mul_range]
          refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
          rw [Finset.mem_range] at hl₁
          rw [hE'_van α hαS l₁ (by omega), zero_mul]
        have hR : B_poly.eval α = 0 := by
          dsimp only [B_poly]; rw [eval_finsetSum]
          refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
          rw [Finset.mem_range] at hl₁
          rw [eval_mul, eval_pseudoDeriv, hE'_van α hαS l₁ (by omega), zero_mul]
        rw [hL, hR]
      · have hrα : r α = quadCharVal F (g.eval α) := by simpa [S] using hαS
        have hprod1 : r α * quadCharVal F (g.eval α) = 1 := by
          rw [hrα, ← sq]; exact quadCharVal_sq_eq_one_of_ne_zero (hg_noroots α)
        rw [hB_mul, eval_hasseDeriv_mul_range]
        dsimp only [B_poly]; rw [eval_finsetSum]
        refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
        rw [Finset.mem_range] at hl₁
        rw [eval_mul, eval_pseudoDeriv, eval_hasseDeriv_mul_range, eval_finsetSum]
        congr 1
        refine Finset.sum_congr rfl fun l₂ hl₂ ↦ ?_
        rw [Finset.mem_range] at hl₂
        rw [hsol.eval_eq α l₂ (by omega), hWg_eval (l - l₁ - l₂) (by omega) α, eval_mul]
        rw [show r α * (U l₂).eval α *
            (quadCharVal F (g.eval α) * (Wg (l - l₁ - l₂)).eval α) =
            (r α * quadCharVal F (g.eval α)) *
              ((U l₂).eval α * (Wg (l - l₁ - l₂)).eval α) by ring, hprod1, one_mul]
    have hpd_eq := eq_pseudoDeriv_of_natDegree_lt_of_eval_eq
      (hB_poly_deg.trans_lt h6e_lt_q) (fun α ↦ (hB_eval α).symm)
    rwa [← hpd_eq]
  exact ⟨E', B, hE'_ne0, hB_ne0, hE'_pdeg, hE'_deg,
    pdeg_le_of_natDegree_lt_of_forall_natDegree_pseudoDeriv_le hB_deg hB_pd_deg, hB_deg, rfl⟩

/-- **Alternate proof of correctness of `Algorithm A` (`Section 5.6`,
)**: when `g` is monic squarefree with no roots in `F`,
`d ≤ (ε / 16) * √q`, `e ≤ (1 / 32 - ε) * q`, and `hammingDist r (quadCharVal F ∘ g.eval) ≤ e`,
`algA F d e ε r = g` via `algA_alternate_relation` and `lem:factormult`. -/
theorem algA_eq_alternate {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d e : ℕ} {ε : ℝ}
    (hF : ringChar F ≠ 2) (hε : 0 < ε)
    (hd_bound : (d : ℝ) ≤ ε / 16 * Real.sqrt (Fintype.card F))
    (he : (e : ℝ) ≤ (1 / 32 - ε) * Fintype.card F)
    {g : F[X]} (hg_monic : g.Monic) (hg_sf : Squarefree g) (hg_deg : g.natDegree ≤ d)
    (hg_noroots : ∀ α : F, g.eval α ≠ 0)
    {r : F → F} (hr : (hammingDist r (fun α ↦ quadCharVal F (g.eval α)) : ℝ) ≤ e) :
    algA F d e ε r = g := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact algA_eq_one_of_zero hg_monic hg_deg r
  · set q := Fintype.card F; set M := algA_M d ε
    have hq_pos : 0 < q := Fintype.card_pos
    have hodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
    have he8 : (e : ℝ) ≤ (1 / 8 - ε) * q := by nlinarith
    obtain ⟨-, -, -, -, hM512, h4e_lt_q, h6e_lt_q, h8E, h8B⟩ :=
      algA_alt_bounds hq_pos hd_pos hε hd_bound he
    have hex := algA_step1_exists hF hd_pos hε hd_bound he8 hg_monic hg_deg hr
    rw [algA_def, dite_eq_left hex]
    set Fpoly := hex.choose
    have hsol : IsAlgASolution F d e ε r Fpoly hex.choose_spec.choose :=
      hex.choose_spec.choose_spec
    have hF0 := algA_solution_Fpoly_ne_zero hd_pos hε hd_bound he8 hg_monic hg_deg hr hsol
    obtain ⟨E', B, hE'0, hB0, hE'_pdeg, hE'_deg, hB_pdeg, hB_deg, hrel⟩ :=
      algA_alternate_relation hF hd_pos hε hd_bound he hg_monic hg_deg hg_noroots hr hsol
    have hclass : ∀ H : F[X], Irreducible H → H.Monic →
        let μF := (UniqueFactorizationMonoid.normalizedFactors Fpoly).count H
        let μg := (UniqueFactorizationMonoid.normalizedFactors g).count H
        (μg = 1 → InAlgAInterval q μF ∧ 1 ≤ μF) ∧ (μg = 0 → ¬ InAlgAInterval q μF) := by
      intro H hHirr hHmon
      set μE := (UniqueFactorizationMonoid.normalizedFactors E').count H
      set μF := (UniqueFactorizationMonoid.normalizedFactors Fpoly).count H
      set μB := (UniqueFactorizationMonoid.normalizedFactors B).count H
      set μg := (UniqueFactorizationMonoid.normalizedFactors g).count H
      have hcount_eq : μE + μF + ((q - 1) / 2 + M) * μg = μB := by
        have h1 := congrArg (fun P : F[X] ↦
          (UniqueFactorizationMonoid.normalizedFactors P).count H) hrel
        rwa [UniqueFactorizationMonoid.normalizedFactors_mul (mul_ne_zero hE'0 hF0)
            (pow_ne_zero _ hg_monic.ne_zero),
          UniqueFactorizationMonoid.normalizedFactors_mul hE'0 hF0,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          Multiset.count_add, Multiset.count_add, Multiset.count_nsmul] at h1
      have hE_dvd := (count_normalizedFactors_eq_iff hE'0 hHirr hHmon μE).mp rfl
      have hB_dvd := (count_normalizedFactors_eq_iff hB0 hHirr hHmon μB).mp rfl
      have hμE_mod : μE % q ≤ 4 * e + M / 4 := by
        simpa [Nat.mul_div_cancel (M / 4) hq_pos] using
          mod_card_le_of_dvd_of_pdeg_le hE'0 hE'_pdeg hE'_deg.le hHirr hE_dvd.1 hE_dvd.2
      have hμB_mod : μB % q ≤ 6 * e + 2 * d * M + M := by
        simpa [Nat.mul_div_cancel M hq_pos] using
          mod_card_le_of_dvd_of_pdeg_le hB0 hB_pdeg hB_deg.le hHirr hB_dvd.1 hB_dvd.2
      have hdivE := Nat.div_add_mod μE q
      have hdivB := Nat.div_add_mod μB q
      have hremEM8 : 8 * (μE % q) + 8 * M < q := by
        have h1 : 8 * (μE % q) + 8 * M ≤ 8 * (4 * e + M / 4 + M) := by omega
        exact lt_of_le_of_lt h1 h8E
      have hremE8 : 8 * (μE % q) < q := by omega
      have hremB8 : 8 * (μB % q) < 3 * q := lt_of_le_of_lt (Nat.mul_le_mul_left 8 hμB_mod) h8B
      constructor
      · intro hμg1
        rw [hμg1, mul_one, show (q - 1) / 2 = q / 2 by omega] at hcount_eq
        have hq_le : μE / q + 1 ≤ μB / q := by
          by_contra hlt
          have h1 : μB / q ≤ μE / q := by omega
          have h2 : q * (μB / q) ≤ q * (μE / q) := Nat.mul_le_mul_left q h1
          omega
        have hrem_pos : 0 < q + μB % q - μE % q - q / 2 - M := by omega
        have hrem_lo_8 : 3 * q ≤ 8 * (q + μB % q - μE % q - q / 2 - M) := by omega
        have hrem_hi_8 : 8 * (q + μB % q - μE % q - q / 2 - M) ≤ 7 * q := by omega
        have hrem_lt_q : q + μB % q - μE % q - q / 2 - M < q := by omega
        have hF_eq : μF = q * (μB / q - μE / q - 1) + (q + μB % q - μE % q - q / 2 - M) := by
          have h2 : q * (μB / q) = q * (μB / q - μE / q - 1) + q * (μE / q) + q := by
            calc q * (μB / q) = q * ((μB / q - μE / q - 1) + (μE / q + 1)) := by
                  congr 1; omega
              _ = q * (μB / q - μE / q - 1) + q * (μE / q) + q := by ring
          omega
        have hF_mod : μF % q = q + μB % q - μE % q - q / 2 - M := by
          rw [hF_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_q]
        refine ⟨?_, by omega⟩
        rw [inAlgAInterval_iff, hF_mod]
        exact ⟨hrem_lo_8, hrem_hi_8⟩
      · intro hμg0
        rw [hμg0, mul_zero, add_zero] at hcount_eq
        rw [inAlgAInterval_iff]
        by_cases hle : μE % q ≤ μB % q
        · have hq_le : μE / q ≤ μB / q := by
            by_contra hlt
            have h1 : μB / q + 1 ≤ μE / q := by omega
            have h2 : q * (μB / q) + q ≤ q * (μE / q) := by nlinarith
            omega
          have hF_eq : μF = q * (μB / q - μE / q) + (μB % q - μE % q) := by
            have hmul_sub : q * (μB / q - μE / q) + q * (μE / q) = q * (μB / q) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hq_le]
            omega
          have hF_mod : μF % q = μB % q - μE % q := by
            rw [hF_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          intro hmem; rw [hF_mod] at hmem; omega
        · have hq_lt : μE / q < μB / q := by
            by_contra hge
            have h1 : q * (μB / q) ≤ q * (μE / q) := Nat.mul_le_mul_left q (by omega)
            omega
          have hF_eq : μF = q * (μB / q - μE / q - 1) + (q + μB % q - μE % q) := by
            have h2 : q * (μB / q) = q * (μB / q - μE / q - 1) + q * (μE / q) + q := by
              calc q * (μB / q) = q * ((μB / q - μE / q - 1) + (μE / q + 1)) := by
                    congr 1; omega
                _ = q * (μB / q - μE / q - 1) + q * (μE / q) + q := by ring
            omega
          have hF_mod : μF % q = q + μB % q - μE % q := by
            rw [hF_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          intro hmem; rw [hF_mod] at hmem; omega
    set J := (UniqueFactorizationMonoid.normalizedFactors Fpoly).toFinset.filter fun H ↦
      InAlgAInterval (Fintype.card F)
        ((UniqueFactorizationMonoid.normalizedFactors Fpoly).count H)
    have hJ_eq : J = (UniqueFactorizationMonoid.normalizedFactors g).toFinset := by
      ext H; simp only [J, Finset.mem_filter, Multiset.mem_toFinset]
      constructor
      · rintro ⟨hmem, hInt⟩
        have hHirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor H hmem
        have hHmon := monic_of_mem_normalizedFactors hmem
        by_contra hnot
        exact (hclass H hHirr hHmon).2 (Multiset.count_eq_zero.mpr hnot) hInt
      · intro hmem
        have hHirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor H hmem
        have hHmon := monic_of_mem_normalizedFactors hmem
        have hcnt1 : (UniqueFactorizationMonoid.normalizedFactors g).count H = 1 := by
          have hpos : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors g).count H :=
            Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)
          have hle1 : (UniqueFactorizationMonoid.normalizedFactors g).count H ≤ 1 := by
            by_contra hgt
            exact hHirr.not_isUnit (hg_sf H (sq H ▸
              (count_normalizedFactors_dvd_iff hg_monic.ne_zero hHirr hHmon 2).mpr (by omega)))
          omega
        have hc := (hclass H hHirr hHmon).1 hcnt1
        exact ⟨Multiset.count_pos.mp (by omega), hc.1⟩
    change (∏ H ∈ J, H) = g
    rw [hJ_eq, prod_toFinset_normalizedFactors_of_squarefree hg_monic hg_sf]

end AlternateAnalysis

end Papers.arxiv_2601_07137
