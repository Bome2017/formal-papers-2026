module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "Support profiles of
   full-capacity Pareto spectra of order three", arXiv:2607.23320 (arXiv:2607.23320v1),
   https://arxiv.org/abs/2607.23320. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23320.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Regular Realizations of the Profile `(2, 5, 2)` (`arXiv:2607.23320v1`, Section 6.3 & Remark 7.2)

Explicit real family `matrixA252Family s` (`s > 1 + √2`), reindexed normal form `tildeMatrixA252 s`,
and integer specialization `matrixA252` realizing detailed profile `(1, 1, 0; 1, 2, 2; 2)` and
aggregate profile `(2, 5, 2)` in order `3`, together with Remark 7.2 (`support_profiles_ArXiv.tex`,
lines `1523–1818` and `1930–1936`). Source discrepancies: None.

## Main declarations

- `Papers.arxiv_2607_23320.matrixA252Family`, `Papers.arxiv_2607_23320.tildeMatrixA252`,
  `Papers.arxiv_2607_23320.matrixA252`,
  `Papers.arxiv_2607_23320.isSpectrallySeparable_matrixA252`,
  `Papers.arxiv_2607_23320.exists_assignedSupportMap_matrixA252Family`,
  `Papers.arxiv_2607_23320.exists_assignedSupportMap_matrixA252`,
  `Papers.arxiv_2607_23320.zero_isRoot_charpoly_submatrix_pair_and_univ_matrixA252Family`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23320

open Matrix Polynomial

/-! ### 1. Matrix family definitions and reindexing normal form -/

/-- One-parameter real `3 × 3` matrix family `A_{252}(s)` realizing `(1, 1, 0; 1, 2, 2; 2)` for
`s > 1 + √2`. -/
def matrixA252Family (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![s ^ 4, s ^ 5, -(s ^ 3)], ![s ^ 5, s ^ 6, -(s ^ 4)], ![s ^ 3, s ^ 4, s ^ 2]]

theorem matrixA252Family_def (s : ℝ) : matrixA252Family s =
    Matrix.of ![![s ^ 4, s ^ 5, -(s ^ 3)], ![s ^ 5, s ^ 6, -(s ^ 4)], ![s ^ 3, s ^ 4, s ^ 2]] := by
  rfl

/-- Permutation-reindexed normal form `Ã(s)` of `matrixA252Family s` along
`(0 ↦ 2, 1 ↦ 0, 2 ↦ 1)`. -/
def tildeMatrixA252 (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![s ^ 2, s ^ 3, s ^ 4], ![-(s ^ 3), s ^ 4, s ^ 5], ![-(s ^ 4), s ^ 5, s ^ 6]]

theorem tildeMatrixA252_def (s : ℝ) : tildeMatrixA252 s =
    Matrix.of ![![s ^ 2, s ^ 3, s ^ 4], ![-(s ^ 3), s ^ 4, s ^ 5], ![-(s ^ 4), s ^ 5, s ^ 6]] := by
  rfl

/-- Integer `3 × 3` realization `A_{252} = (1 / 9) A_{252}(3)` of the profile `(2, 5, 2)`. -/
def matrixA252 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![9, 27, -3], ![27, 81, -9], ![3, 9, 1]]

theorem matrixA252_def : matrixA252 = Matrix.of ![![9, 27, -3], ![27, 81, -9], ![3, 9, 1]] := by rfl

/-- Exact scaling relation `A_{252} = (1 / 9) • A_{252}(3)`. -/
theorem matrixA252_eq_smul_matrixA252Family_three :
    matrixA252 = (1 / 9 : ℝ) • matrixA252Family 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrixA252_def, matrixA252Family_def] <;> norm_num

private def perm252 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma tildeMatrixA252_eq_submatrix (s : ℝ) :
    tildeMatrixA252 s = (matrixA252Family s).submatrix perm252 perm252 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matrixA252Family_eq_submatrix (s : ℝ) :
    matrixA252Family s = (tildeMatrixA252 s).submatrix perm252.symm perm252.symm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### 2. Parameter bounds, `Fin 3` support helpers, and quadratic root machinery -/

private lemma sqrt_two_bounds : (7 / 5 : ℝ) < √2 ∧ √2 < 3 / 2 := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma one_add_sqrt_two_lt_three : 1 + √2 < (3 : ℝ) := by linarith [sqrt_two_bounds.2]

private lemma param_bounds {s : ℝ} (hs : 1 + √2 < s) :
    2 < s ∧ 3 + 2 * √2 < s ^ 2 ∧ 5 < s ^ 2 := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h75 := sqrt_two_bounds.1
  have hprod : 0 < (s - (1 + √2)) * (s + (1 + √2)) := mul_pos (by linarith) (by linarith)
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

private lemma finset_fin_three_cases : ∀ J : Finset (Fin 3), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {2} ∨
    J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} ∨ J = Finset.univ := by decide

private lemma rootMultiplicity_eq_one_of_eval {p : ℝ[X]} (hp : p ≠ 0) {μ : ℝ}
    (h0 : p.eval μ = 0) (hd : p.derivative.eval μ ≠ 0) : Polynomial.rootMultiplicity μ p = 1 := by
  have hp0 : 0 < Polynomial.rootMultiplicity μ p := (Polynomial.rootMultiplicity_pos hp).mpr h0
  have hn1 : ¬ 1 < Polynomial.rootMultiplicity μ p :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).not.mpr fun ⟨_, hd'⟩ ↦ hd hd'
  omega

private def pairEquiv {a b : Fin 3} (hab : a ≠ b) : Fin 2 ≃ ↥({a, b} : Finset (Fin 3)) where
  toFun i := if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
  invFun j := if j.1 = a then 0 else 1
  left_inv i := by fin_cases i <;> simp [hab.symm]
  right_inv := fun ⟨x, hx⟩ ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · simp
    · rcases Finset.mem_singleton.mp hxb with rfl; simp [hab.symm]

private def pairSubmatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![A a a, A a b], ![A b a, A b b]]

private lemma charpoly_submatrix_pair_eq (A : Matrix (Fin 3) (Fin 3) ℝ) {a b : Fin 3}
    (hab : a ≠ b) :
    (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly =
      (pairSubmatrix A a b).charpoly := by
  have hre : reindex (pairEquiv hab).symm (pairEquiv hab).symm
      (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val) =
      pairSubmatrix A a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pairEquiv, pairSubmatrix]
  rw [← hre, charpoly_reindex]

private lemma sum_pair_submatrix (A : Matrix (Fin 3) (Fin 3) ℝ) {a b : Fin 3} (hab : a ≠ b)
    (r : Fin 3) (u : ↥({a, b} : Finset (Fin 3)) → ℝ) :
    (∑ j : ↥({a, b} : Finset (Fin 3)), A r j.1 * u j) =
      A r a * u ⟨a, by simp⟩ + A r b * u ⟨b, by simp⟩ := by
  rw [← Fintype.sum_equiv (pairEquiv hab) _ (fun j ↦ A r j.1 * u j) (fun _ ↦ rfl),
    Fin.sum_univ_two]; rfl

private lemma exists_pos_of_producesPareto_pair {A : Matrix (Fin 3) (Fin 3) ℝ} {a b : Fin 3}
    (hab : a ≠ b) {μ : ℝ} (h : A.ProducesPareto {a, b} μ) :
    ∃ u₀ u₁ : ℝ, 0 < u₀ ∧ 0 < u₁ ∧
      A a a * u₀ + A a b * u₁ = μ * u₀ ∧ A b a * u₀ + A b b * u₁ = μ * u₁ := by
  obtain ⟨-, u, hu_pos, heig, -⟩ := producesPareto_iff.mp h
  have hea := congrFun heig ⟨a, by simp⟩; have heb := congrFun heig ⟨b, by simp⟩
  simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul,
    sum_pair_submatrix A hab] at hea heb
  exact ⟨_, _, hu_pos ⟨a, by simp⟩, hu_pos ⟨b, by simp⟩, hea, heb⟩

private lemma regularlyProducesPareto_pair_of (A : Matrix (Fin 3) (Fin 3) ℝ) {a b : Fin 3}
    (c : Fin 3) (hab : a ≠ b) (hc : ({a, b}ᶜ : Finset (Fin 3)) = {c}) {μ u₀ u₁ : ℝ}
    (htr : 2 * μ ≠ A a a + A b b) (hu₀ : 0 < u₀) (hu₁ : 0 < u₁)
    (he0 : A a a * u₀ + A a b * u₁ = μ * u₀) (he1 : A b a * u₀ + A b b * u₁ = μ * u₁)
    (hsl : 0 < A c a * u₀ + A c b * u₁) : A.RegularlyProducesPareto {a, b} μ := by
  have hsc : Matrix.scalar (Fin 2) μ = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (smul_one_eq_diagonal μ).symm
  have hM : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - pairSubmatrix A a b =
      Matrix.of ![![μ - A a a, -A a b], ![-A b a, μ - A b b]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pairSubmatrix]
  have hroot : (pairSubmatrix A a b).charpoly.eval μ = 0 := by
    rw [eval_charpoly, hsc, hM, det_fin_two_of]
    have hdet : ((μ - A a a) * (μ - A b b) - -A a b * -A b a) * u₀ = 0 := by
      linear_combination (A b b - μ) * he0 - A a b * he1
    exact (mul_eq_zero.mp hdet).resolve_right hu₀.ne'
  have hderiv : (pairSubmatrix A a b).charpoly.derivative.eval μ ≠ 0 := by
    rw [Matrix.charpoly_fin_two]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, zero_mul,
      zero_add, mul_one, add_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Matrix.trace_fin_two, pairSubmatrix, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h0
    norm_num at h0
    exact htr (by linarith)
  have hmult : Polynomial.rootMultiplicity μ
      (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1 :=
    charpoly_submatrix_pair_eq A hab ▸
      rootMultiplicity_eq_one_of_eval (charpoly_monic _).ne_zero hroot hderiv
  let u : ↥({a, b} : Finset (Fin 3)) → ℝ := fun j ↦ if j.1 = a then u₀ else u₁
  have hu_ja : u ⟨a, by simp⟩ = u₀ := by simp [u]
  have hu_jb : u ⟨b, by simp⟩ = u₁ := by simp [u, hab.symm]
  refine regularlyProducesPareto_iff.mpr
    ⟨⟨a, by simp⟩, hmult, u, fun j ↦ by dsimp [u]; split_ifs <;> assumption, ?_, fun k ↦ ?_⟩
  · ext ⟨x, hx⟩
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul,
      sum_pair_submatrix A hab, hu_ja, hu_jb]
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · simpa [u] using he0
    · rcases Finset.mem_singleton.mp hxb with rfl; simpa [u, hab.symm] using he1
  · have hkc : k.1 = c := Finset.mem_singleton.mp (hc ▸ k.2)
    simp only [mulVec, dotProduct, submatrix_apply, sum_pair_submatrix A hab, hu_ja, hu_jb, hkc]
    exact hsl

private def quadMinus (b c : ℝ) : ℝ := (b - √(b ^ 2 - 4 * c)) / 2
private def quadPlus (b c : ℝ) : ℝ := (b + √(b ^ 2 - 4 * c)) / 2

private lemma quad_roots_spec {b c : ℝ} (hd : 0 < b ^ 2 - 4 * c) :
    quadMinus b c < quadPlus b c ∧
      (∀ t : ℝ, t ^ 2 - b * t + c = 0 ↔ t = quadMinus b c ∨ t = quadPlus b c) ∧
      2 * quadMinus b c ≠ b ∧ 2 * quadPlus b c ≠ b := by
  have hpos : 0 < √(b ^ 2 - 4 * c) := Real.sqrt_pos.mpr hd
  have hsq : √(b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hd.le
  refine ⟨by dsimp [quadMinus, quadPlus]; linarith, fun t ↦ ?_,
    by dsimp [quadMinus]; linarith, by dsimp [quadPlus]; linarith⟩
  have hfac : t ^ 2 - b * t + c = (t - quadMinus b c) * (t - quadPlus b c) := by
    dsimp [quadMinus, quadPlus]; nlinarith [hsq]
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### 3. Supportwise Pareto analysis of `tildeMatrixA252 s` -/

private lemma paretoSupportSpectrum_singleton_of_regular {A : Matrix (Fin 3) (Fin 3) ℝ}
    {i : Fin 3} {μ : ℝ} (h : A.RegularlyProducesPareto {i} μ) :
    A.paretoSupportSpectrum {i} = {μ} := by
  have hdiag : μ = A i i := ((regularlyProducesPareto_singleton_iff A i μ).mp h).1
  ext ν; simp only [mem_paretoSupportSpectrum_iff, Set.mem_singleton_iff]
  exact ⟨fun hν ↦ ((producesPareto_singleton_iff A i ν).mp hν).1.trans hdiag.symm,
    fun hν ↦ hν ▸ h.producesPareto⟩

private lemma paretoSupportSpectrum_zero_tilde {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).paretoSupportSpectrum {0} = ∅ := by
  have hs_pos : 0 < s := by linarith [(param_bounds hs).1]
  ext μ; simp only [mem_paretoSupportSpectrum_iff, producesPareto_singleton_iff,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hcol⟩; have h10 := hcol 1 (by decide)
  change 0 ≤ -(s ^ 3) at h10; linarith [pow_pos hs_pos 3]

private lemma regularlyProducesPareto_one_tilde {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).RegularlyProducesPareto {1} (s ^ 4) := by
  have hs_pos : 0 < s := by linarith [(param_bounds hs).1]
  refine (regularlyProducesPareto_singleton_iff _ _ _).mpr ⟨rfl, fun j _ ↦ ?_⟩
  fin_cases j <;> exact pow_pos hs_pos _

private lemma regularlyProducesPareto_two_tilde {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).RegularlyProducesPareto {2} (s ^ 6) := by
  have hs_pos : 0 < s := by linarith [(param_bounds hs).1]
  refine (regularlyProducesPareto_singleton_iff _ _ _).mpr ⟨rfl, fun j _ ↦ ?_⟩
  fin_cases j <;> exact pow_pos hs_pos _

private lemma analyze_skew_pair (A : Matrix (Fin 3) (Fin 3) ℝ) (b c : Fin 3)
    (h0b : (0 : Fin 3) ≠ b) (hc : ({0, b}ᶜ : Finset (Fin 3)) = {c}) (q d r e : ℝ)
    (hq : 0 < q) (hr : 0 < r) (he : 0 < e) (hd3 : 3 * q < d) (hr2 : r ^ 2 = q * d)
    (hdiscr : 0 < (q + d) ^ 2 - 4 * (2 * q * d))
    (hA00 : A 0 0 = q) (hA0b : A 0 b = r) (hAb0 : A b 0 = -r) (hAbb : A b b = d)
    (hAc0 : A c 0 = -e) (hAcb : A c b * q = e * r) :
    A.RegularlyProducesPareto {0, b} (quadMinus (q + d) (2 * q * d)) ∧
      A.RegularlyProducesPareto {0, b} (quadPlus (q + d) (2 * q * d)) ∧
      A.paretoSupportSpectrum {0, b} =
        {quadMinus (q + d) (2 * q * d), quadPlus (q + d) (2 * q * d)} := by
  obtain ⟨-, hiff, hneM, hneP⟩ := quad_roots_spec hdiscr
  have hreg_of : ∀ μ, μ ^ 2 - (q + d) * μ + 2 * q * d = 0 → 2 * μ ≠ q + d →
      A.RegularlyProducesPareto {0, b} μ := fun μ hroot htr ↦ by
    have hμ_gt : 2 * q < μ := by
      have hprod : 0 < (d - 3 * q) * (μ - 2 * q) := by nlinarith [hroot, sq_nonneg (μ - 2 * q)]
      exact sub_pos.mp (pos_of_mul_pos_right hprod (by linarith))
    have hq_ne : q ≠ 0 := hq.ne'; have hr_ne : r ≠ 0 := hr.ne'
    refine regularlyProducesPareto_pair_of A c h0b hc (μ := μ) (u₀ := 1) (u₁ := (μ - q) / r)
      (by rwa [hA00, hAbb]) zero_lt_one (div_pos (by linarith) hr) ?_ ?_ ?_
    · rw [hA00, hA0b]; field_simp [hr_ne]; ring
    · rw [hAb0, hAbb]; field_simp [hr_ne]; linear_combination -hr2 - hroot
    · have hsl : A c 0 * 1 + A c b * ((μ - q) / r) = e / q * (μ - 2 * q) := by
        rw [hAc0]; field_simp [hq_ne, hr_ne]; linear_combination (μ - q) * hAcb
      rw [hsl]; exact mul_pos (div_pos he hq) (sub_pos.mpr hμ_gt)
  have hM := hreg_of _ ((hiff _).mpr (Or.inl rfl)) hneM
  have hP := hreg_of _ ((hiff _).mpr (Or.inr rfl)) hneP
  refine ⟨hM, hP, ?_⟩
  ext μ; simp only [mem_paretoSupportSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (· ▸ hM.producesPareto) (· ▸ hP.producesPareto)⟩
  obtain ⟨u₀, u₁, hu₀, -, he0, he1⟩ := exists_pos_of_producesPareto_pair h0b h
  rw [hA00, hA0b] at he0; rw [hAb0, hAbb] at he1
  have hmul : (μ ^ 2 - (q + d) * μ + 2 * q * d) * u₀ = 0 := by
    linear_combination (d - μ) * he0 - r * he1 - u₀ * hr2
  exact (hiff μ).mp ((mul_eq_zero.mp hmul).resolve_right hu₀.ne')

private def root12Minus (s : ℝ) : ℝ := quadMinus (s ^ 2 + s ^ 4) (2 * s ^ 2 * s ^ 4)
private def root12Plus (s : ℝ) : ℝ := quadPlus (s ^ 2 + s ^ 4) (2 * s ^ 2 * s ^ 4)

private lemma discr12_pos {s : ℝ} (hs : 1 + √2 < s) :
    0 < (s ^ 2 + s ^ 4) ^ 2 - 4 * (2 * s ^ 2 * s ^ 4) := by
  have ⟨hs2, hq, _⟩ := param_bounds hs; have hs_pos : 0 < s := by linarith
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : 0 < (s ^ 2 - 3 - 2 * √2) * (s ^ 2 - 3 + 2 * √2) :=
    mul_pos (by linarith) (by linarith [sqrt_two_bounds.1])
  rw [show (s ^ 2 + s ^ 4) ^ 2 - 4 * (2 * s ^ 2 * s ^ 4) = s ^ 4 * (s ^ 4 - 6 * s ^ 2 + 1) by ring]
  exact mul_pos (pow_pos hs_pos 4) (by nlinarith)

private lemma pair01_tilde_spec {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).RegularlyProducesPareto {0, 1} (root12Minus s) ∧
      (tildeMatrixA252 s).RegularlyProducesPareto {0, 1} (root12Plus s) ∧
      (tildeMatrixA252 s).paretoSupportSpectrum {0, 1} = {root12Minus s, root12Plus s} := by
  have ⟨hs2, _, hq5⟩ := param_bounds hs; have hs_pos : 0 < s := by linarith
  exact analyze_skew_pair (tildeMatrixA252 s) 1 2 (by decide) (by decide)
    (s ^ 2) (s ^ 4) (s ^ 3) (s ^ 4) (pow_pos hs_pos 2) (pow_pos hs_pos 3) (pow_pos hs_pos 4)
    (by nlinarith) (by ring) (discr12_pos hs) rfl rfl rfl rfl rfl
    (by change s ^ 5 * s ^ 2 = _; ring)

private def root13Minus (s : ℝ) : ℝ := quadMinus (s ^ 2 + s ^ 6) (2 * s ^ 2 * s ^ 6)
private def root13Plus (s : ℝ) : ℝ := quadPlus (s ^ 2 + s ^ 6) (2 * s ^ 2 * s ^ 6)

private lemma discr13_pos {s : ℝ} (hs : 1 + √2 < s) :
    0 < (s ^ 2 + s ^ 6) ^ 2 - 4 * (2 * s ^ 2 * s ^ 6) := by
  have ⟨hs2, _, hq5⟩ := param_bounds hs; have hs_pos : 0 < s := by linarith
  have hq2 : 25 < s ^ 4 := by nlinarith
  rw [show (s ^ 2 + s ^ 6) ^ 2 - 4 * (2 * s ^ 2 * s ^ 6) = s ^ 4 * (s ^ 8 - 6 * s ^ 4 + 1) by ring]
  exact mul_pos (pow_pos hs_pos 4) (by nlinarith)

private lemma pair02_tilde_spec {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).RegularlyProducesPareto {0, 2} (root13Minus s) ∧
      (tildeMatrixA252 s).RegularlyProducesPareto {0, 2} (root13Plus s) ∧
      (tildeMatrixA252 s).paretoSupportSpectrum {0, 2} = {root13Minus s, root13Plus s} := by
  have ⟨hs2, _, hq5⟩ := param_bounds hs; have hs_pos : 0 < s := by linarith
  have hq2 : 25 < s ^ 4 := by nlinarith
  exact analyze_skew_pair (tildeMatrixA252 s) 2 1 (by decide) (by decide)
    (s ^ 2) (s ^ 6) (s ^ 4) (s ^ 3) (pow_pos hs_pos 2) (pow_pos hs_pos 4) (pow_pos hs_pos 3)
    (by nlinarith) (by ring) (discr13_pos hs) rfl rfl rfl rfl rfl
    (by change s ^ 5 * s ^ 2 = _; ring)

private lemma regularlyProducesPareto_pair12_tilde {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).RegularlyProducesPareto {1, 2} (s ^ 4 + s ^ 6) := by
  have hs_pos : 0 < s := by linarith [(param_bounds hs).1]
  refine regularlyProducesPareto_pair_of (tildeMatrixA252 s) 0 (by decide) (by decide)
    (μ := s ^ 4 + s ^ 6) (u₀ := 1) (u₁ := s) ?_ zero_lt_one hs_pos
    (by change s ^ 4 * 1 + s ^ 5 * s = _; ring) (by change s ^ 5 * 1 + s ^ 6 * s = _; ring) ?_
  · change 2 * (s ^ 4 + s ^ 6) ≠ s ^ 4 + s ^ 6; linarith [pow_pos hs_pos 4, pow_pos hs_pos 6]
  · change 0 < s ^ 3 * 1 + s ^ 4 * s; nlinarith [pow_pos hs_pos 3, pow_pos hs_pos 5]

private lemma paretoSupportSpectrum_pair12_tilde {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).paretoSupportSpectrum {1, 2} = {s ^ 4 + s ^ 6} := by
  have hs_pos : 0 < s := by linarith [(param_bounds hs).1]
  ext μ; simp only [mem_paretoSupportSpectrum_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (regularlyProducesPareto_pair12_tilde hs).producesPareto⟩
  obtain ⟨u₀, u₁, hu₀, hu₁, he0, he1⟩ := exists_pos_of_producesPareto_pair (by decide) h
  change s ^ 4 * u₀ + s ^ 5 * u₁ = μ * u₀ at he0
  change s ^ 5 * u₀ + s ^ 6 * u₁ = μ * u₁ at he1
  have hpos_comb : 0 < u₀ + s * u₁ := add_pos hu₀ (mul_pos hs_pos hu₁)
  have hcomb : (μ - (s ^ 4 + s ^ 6)) * (u₀ + s * u₁) = 0 := by linear_combination -he0 - s * he1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hpos_comb.ne')

private def root123Minus (s : ℝ) : ℝ :=
  quadMinus (s ^ 2 * (1 + s ^ 2 + s ^ 4)) (2 * s ^ 6 * (1 + s ^ 2))
private def root123Plus (s : ℝ) : ℝ :=
  quadPlus (s ^ 2 * (1 + s ^ 2 + s ^ 4)) (2 * s ^ 6 * (1 + s ^ 2))

private lemma discr123_pos {s : ℝ} (hs : 1 + √2 < s) :
    0 < (s ^ 2 * (1 + s ^ 2 + s ^ 4)) ^ 2 - 4 * (2 * s ^ 6 * (1 + s ^ 2)) := by
  have ⟨hs2, _, hq5⟩ := param_bounds hs; have hs_pos : 0 < s := by linarith
  have hq2 : 25 < s ^ 4 := by nlinarith
  have hfac : (s ^ 2 * (1 + s ^ 2 + s ^ 4)) ^ 2 - 4 * (2 * s ^ 6 * (1 + s ^ 2)) =
      s ^ 4 * ((1 + s ^ 2 + s ^ 4) ^ 2 - 8 * s ^ 2 * (1 + s ^ 2)) := by ring
  rw [hfac]; exact mul_pos (pow_pos hs_pos 4) (by nlinarith)

private lemma charpoly_tildeMatrixA252 (s : ℝ) :
    (tildeMatrixA252 s).charpoly =
      X * (X ^ 2 - C (s ^ 2 * (1 + s ^ 2 + s ^ 4)) * X + C (2 * s ^ 6 * (1 + s ^ 2))) := by
  refine Polynomial.funext fun t ↦ ?_
  have hsc : Matrix.scalar (Fin 3) t = t • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    (smul_one_eq_diagonal t).symm
  rw [eval_charpoly, hsc]
  have hM : t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - tildeMatrixA252 s =
      Matrix.of ![![t - s ^ 2, -(s ^ 3), -(s ^ 4)],
        ![s ^ 3, t - s ^ 4, -(s ^ 5)], ![s ^ 4, -(s ^ 5), t - s ^ 6]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tildeMatrixA252_def]
  rw [hM, det_fin_three]; simp; ring

private lemma regularlyProducesPareto_univ_of_root {s μ : ℝ} (hs : 1 + √2 < s)
    (hroot : μ ^ 2 - s ^ 2 * (1 + s ^ 2 + s ^ 4) * μ + 2 * s ^ 6 * (1 + s ^ 2) = 0)
    (htr : 2 * μ ≠ s ^ 2 * (1 + s ^ 2 + s ^ 4)) :
    (tildeMatrixA252 s).RegularlyProducesPareto Finset.univ μ := by
  have ⟨hs2, _, hq5⟩ := param_bounds hs; have hs_pos : 0 < s := by linarith
  have hμ_gt : 2 * s ^ 2 < μ := by
    have hprod : 0 < s ^ 2 * (s ^ 4 + s ^ 2 - 3) * (μ - 2 * s ^ 2) := by
      nlinarith [hroot, sq_nonneg (μ - 2 * s ^ 2)]
    have hcoef : 0 < s ^ 2 * (s ^ 4 + s ^ 2 - 3) := mul_pos (pow_pos hs_pos 2) (by nlinarith)
    exact sub_pos.mp (pos_of_mul_pos_right hprod hcoef.le)
  have hμ_pos : 0 < μ := by nlinarith
  have hd_pos : 0 < μ - 2 * s ^ 2 := sub_pos.mpr hμ_gt
  rw [regularlyProducesPareto_univ_iff]
  refine ⟨?_, ![μ / (s ^ 2 * (μ - 2 * s ^ 2)), 1 / s, 1], ?_, ?_⟩
  · refine rootMultiplicity_eq_one_of_eval (charpoly_monic _).ne_zero
      (by rw [charpoly_tildeMatrixA252]; simp [hroot]) ?_
    rw [charpoly_tildeMatrixA252]
    let φ : ℝ[X] := X ^ 2 - C (s ^ 2 * (1 + s ^ 2 + s ^ 4)) * X + C (2 * s ^ 6 * (1 + s ^ 2))
    change (X * φ).derivative.eval μ ≠ 0
    rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X]
    have hφ0 : φ.eval μ = 0 := by simpa [φ] using hroot
    have hφd : φ.derivative.eval μ = 2 * μ - s ^ 2 * (1 + s ^ 2 + s ^ 4) := by
      simp only [φ, derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
        derivative_C, derivative_X, zero_mul, mul_one, zero_add, add_zero, Nat.cast_ofNat,
        eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      ring
    rw [hφ0, zero_add, hφd]; exact mul_ne_zero hμ_pos.ne' (sub_ne_zero.mpr htr)
  · intro i; fin_cases i
    exacts [div_pos hμ_pos (mul_pos (pow_pos hs_pos 2) hd_pos), div_pos zero_lt_one hs_pos,
      zero_lt_one]
  · have hd0 : s ^ 2 * (μ - 2 * s ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs_pos.ne') hd_pos.ne'
    have hsd0 : s * (μ - 2 * s ^ 2) ≠ 0 := mul_ne_zero hs_pos.ne' hd_pos.ne'
    have hv₀ : μ / (s ^ 2 * (μ - 2 * s ^ 2)) * s ^ 2 * (μ - 2 * s ^ 2) = μ := by
      rw [mul_assoc]; exact div_mul_cancel₀ μ hd0
    have hv₁ : 1 / s * s = 1 := one_div_mul_cancel hs_pos.ne'
    ext i; rw [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change s ^ 2 * (μ / (s ^ 2 * (μ - 2 * s ^ 2))) + s ^ 3 * (1 / s) + s ^ 4 * 1 =
        μ * (μ / (s ^ 2 * (μ - 2 * s ^ 2)))
      exact mul_right_cancel₀ hd0
        (by linear_combination (s ^ 2 - μ) * hv₀ + s ^ 4 * (μ - 2 * s ^ 2) * hv₁ - hroot)
    · change -(s ^ 3) * (μ / (s ^ 2 * (μ - 2 * s ^ 2))) + s ^ 4 * (1 / s) + s ^ 5 * 1 =
        μ * (1 / s)
      exact mul_right_cancel₀ hsd0
        (by linear_combination -(s ^ 2) * hv₀ + (s ^ 4 - μ) * (μ - 2 * s ^ 2) * hv₁ - hroot)
    · change -(s ^ 4) * (μ / (s ^ 2 * (μ - 2 * s ^ 2))) + s ^ 5 * (1 / s) + s ^ 6 * 1 = μ * 1
      exact mul_right_cancel₀ hd_pos.ne'
        (by linear_combination -(s ^ 2) * hv₀ + s ^ 4 * (μ - 2 * s ^ 2) * hv₁ - hroot)

private lemma univ_tilde_spec {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).RegularlyProducesPareto Finset.univ (root123Minus s) ∧
      (tildeMatrixA252 s).RegularlyProducesPareto Finset.univ (root123Plus s) ∧
      (tildeMatrixA252 s).paretoSupportSpectrum Finset.univ =
        {root123Minus s, root123Plus s} := by
  obtain ⟨-, hiff, hneM, hneP⟩ := quad_roots_spec (discr123_pos hs)
  have hM := regularlyProducesPareto_univ_of_root hs ((hiff _).mpr (Or.inl rfl)) hneM
  have hP := regularlyProducesPareto_univ_of_root hs ((hiff _).mpr (Or.inr rfl)) hneP
  have hs_pos : 0 < s := by linarith [(param_bounds hs).1]
  refine ⟨hM, hP, ?_⟩
  ext μ; simp only [mem_paretoSupportSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (· ▸ hM.producesPareto) (· ▸ hP.producesPareto)⟩
  have hchar : (tildeMatrixA252 s).charpoly.eval μ = 0 := by
    have hr := isRoot_charpoly_of_producesPareto h
    let e : ↥(Finset.univ : Finset (Fin 3)) ≃ Fin 3 := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hce : ((tildeMatrixA252 s).submatrix
        (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly =
        (tildeMatrixA252 s).charpoly := charpoly_reindex e.symm (tildeMatrixA252 s)
    rwa [Polynomial.IsRoot.def, hce] at hr
  rw [charpoly_tildeMatrixA252] at hchar
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hchar
  rcases mul_eq_zero.mp hchar with rfl | hφ
  · obtain ⟨x, hx_pos, heig⟩ := (producesPareto_univ_iff _ _).mp h
    have he0 := congrFun heig 0
    rw [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, zero_mul] at he0
    change s ^ 2 * x 0 + s ^ 3 * x 1 + s ^ 4 * x 2 = 0 at he0
    linarith [mul_pos (pow_pos hs_pos 2) (hx_pos 0), mul_pos (pow_pos hs_pos 3) (hx_pos 1),
      mul_pos (pow_pos hs_pos 4) (hx_pos 2)]
  · exact (hiff μ).mp hφ

/-! ### 4. Pairwise resultant formulas and distinctness of all `9` produced values -/

private def p12Poly (q : ℝ) : ℝ[X] := X ^ 2 - C (q + q ^ 2) * X + C (2 * q ^ 3)
private def p13Poly (q : ℝ) : ℝ[X] := X ^ 2 - C (q + q ^ 3) * X + C (2 * q ^ 4)
private def p123Poly (q : ℝ) : ℝ[X] :=
  X ^ 2 - C (q * (1 + q + q ^ 2)) * X + C (2 * q ^ 3 * (1 + q))

private lemma resultant_monic_quad_of_sub_linear {b₁ c₁ b₂ c₂ a r : ℝ}
    (hsub : (X ^ 2 - C b₂ * X + C c₂ : ℝ[X]) =
      C a * (X - C r) + (X ^ 2 - C b₁ * X + C c₁) * 1) :
    (X ^ 2 - C b₁ * X + C c₁ : ℝ[X]).resultant (X ^ 2 - C b₂ * X + C c₂) =
      a ^ 2 * (X ^ 2 - C b₁ * X + C c₁ : ℝ[X]).eval r := by
  let f : ℝ[X] := X ^ 2 - C b₁ * X + C c₁
  let g : ℝ[X] := X ^ 2 - C b₂ * X + C c₂
  have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hg_deg : g.natDegree = 2 := by dsimp [g]; compute_degree!
  have hf_c2 : f.coeff 2 = 1 := by simp [f]
  have hlin_deg : (C a * (X - C r)).natDegree ≤ 1 := by compute_degree!
  change f.resultant g f.natDegree g.natDegree = a ^ 2 * f.eval r
  rw [hf_deg, hg_deg]; dsimp only [g]
  rw [hsub, Polynomial.resultant_add_mul_right f (C a * (X - C r)) 1 2 2 (by simp) (by lia),
    show (2 : ℕ) = 1 + 1 from rfl,
    Polynomial.resultant_add_right_deg f (C a * (X - C r)) (1 + 1) 1 1 hlin_deg,
    hf_c2, one_pow, one_mul, Polynomial.resultant_C_mul_right,
    Polynomial.resultant_X_sub_C_right f (1 + 1) r (by lia)]
  ring

private lemma resultant_p12_p13_p123 (q : ℝ) :
    (p12Poly q).resultant (p13Poly q) = 2 * q ^ 6 * (q - 1) ^ 2 ∧
      (p12Poly q).resultant (p123Poly q) = 2 * q ^ 8 ∧
      (p13Poly q).resultant (p123Poly q) = 2 * q ^ 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [p12Poly, p13Poly, resultant_monic_quad_of_sub_linear (a := -(q ^ 2 * (q - 1))) (r := 2 * q)
      (Polynomial.funext fun t ↦ by simp; ring)]; simp; ring
  · rw [p12Poly, p123Poly, resultant_monic_quad_of_sub_linear (a := -(q ^ 3)) (r := 2 * q)
      (Polynomial.funext fun t ↦ by simp; ring)]; simp; ring
  · rw [p13Poly, p123Poly, resultant_monic_quad_of_sub_linear (a := -(q ^ 2)) (r := 2 * q)
      (Polynomial.funext fun t ↦ by simp; ring)]; simp; ring

private lemma eval_ne_zero_of_resultant_ne_zero {f g : ℝ[X]} (hf0 : f ≠ 0)
    (hr : f.resultant g ≠ 0) {t : ℝ} (hg : g.eval t = 0) : f.eval t ≠ 0 := fun hf ↦ by
  have hcop : IsCoprime f g := by
    by_contra hnc; exact hr (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf0, hnc⟩)
  obtain ⟨u, v, huv⟩ := hcop
  have h1 := congrArg (Polynomial.eval t) huv
  simp [hf, hg] at h1

private def f12 (s t : ℝ) : ℝ := t ^ 2 - (s ^ 2 + s ^ 4) * t + 2 * s ^ 2 * s ^ 4
private def f13 (s t : ℝ) : ℝ := t ^ 2 - (s ^ 2 + s ^ 6) * t + 2 * s ^ 2 * s ^ 6
private def f123 (s t : ℝ) : ℝ := t ^ 2 - s ^ 2 * (1 + s ^ 2 + s ^ 4) * t + 2 * s ^ 6 * (1 + s ^ 2)

private lemma ne_of_fn_eq_zero (g : ℝ → ℝ) {a b : ℝ} (ha : g a = 0) (hb : g b ≠ 0) : a ≠ b :=
  fun h ↦ hb (h ▸ ha)

private lemma poly_eval_separation {s : ℝ} (hs : 1 + √2 < s) :
    f12 s (s ^ 4) ≠ 0 ∧ f12 s (s ^ 6) ≠ 0 ∧ f12 s (s ^ 4 + s ^ 6) ≠ 0 ∧
      f13 s (s ^ 4) ≠ 0 ∧ f13 s (s ^ 6) ≠ 0 ∧ f13 s (s ^ 4 + s ^ 6) ≠ 0 ∧
      f123 s (s ^ 4) ≠ 0 ∧ f123 s (s ^ 6) ≠ 0 ∧ f123 s (s ^ 4 + s ^ 6) ≠ 0 ∧
      (∀ t, f13 s t = 0 → f12 s t ≠ 0) ∧
      (∀ t, f123 s t = 0 → f12 s t ≠ 0) ∧
      (∀ t, f123 s t = 0 → f13 s t ≠ 0) := by
  have ⟨hs2, _, hq5⟩ := param_bounds hs; have hs_pos : 0 < s := by linarith
  have hq2 : 25 < s ^ 4 := by nlinarith
  have hq3 : 125 < s ^ 6 := by nlinarith
  have he12 : ∀ t, (p12Poly (s ^ 2)).eval t = f12 s t := fun t ↦ by simp [p12Poly, f12]; ring
  have he13 : ∀ t, (p13Poly (s ^ 2)).eval t = f13 s t := fun t ↦ by simp [p13Poly, f13]; ring
  have he123 : ∀ t, (p123Poly (s ^ 2)).eval t = f123 s t := fun t ↦ by simp [p123Poly, f123]; ring
  have hp12_ne : p12Poly (s ^ 2) ≠ 0 := fun h ↦ by
    have h0 := he12 0; rw [h, eval_zero] at h0; dsimp [f12] at h0; nlinarith
  have hp13_ne : p13Poly (s ^ 2) ≠ 0 := fun h ↦ by
    have h0 := he13 0; rw [h, eval_zero] at h0; dsimp [f13] at h0; nlinarith
  obtain ⟨hr12_13, hr12_123, hr13_123⟩ := resultant_p12_p13_p123 (s ^ 2)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun t h13 ↦ he12 t ▸ eval_ne_zero_of_resultant_ne_zero hp12_ne
      (hr12_13 ▸ (mul_pos (mul_pos zero_lt_two (pow_pos (by linarith) 6))
        (pow_pos (by linarith) 2)).ne') ((he13 t).trans h13),
    fun t h123 ↦ he12 t ▸ eval_ne_zero_of_resultant_ne_zero hp12_ne
      (hr12_123 ▸ (mul_pos zero_lt_two (pow_pos (by linarith) 8)).ne') ((he123 t).trans h123),
    fun t h123 ↦ he13 t ▸ eval_ne_zero_of_resultant_ne_zero hp13_ne
      (hr13_123 ▸ (mul_pos zero_lt_two (pow_pos (by linarith) 6)).ne') ((he123 t).trans h123)⟩
  · dsimp [f12] at h; linarith [show (s ^ 4) ^ 2 - (s ^ 2 + s ^ 4) * s ^ 4 + 2 * s ^ 2 * s ^ 4 =
      s ^ 6 by ring]
  · dsimp [f12] at h; linarith [show (s ^ 6) ^ 2 - (s ^ 2 + s ^ 4) * s ^ 6 + 2 * s ^ 2 * s ^ 4 =
      s ^ 6 * (s ^ 6 - s ^ 4 - s ^ 2 + 2) by ring, mul_pos (by linarith : 0 < s ^ 6)
      (by nlinarith [sq_nonneg (s ^ 4 - s ^ 2)] : 0 < s ^ 6 - s ^ 4 - s ^ 2 + 2)]
  · dsimp [f12] at h; linarith [show (s ^ 4 + s ^ 6) ^ 2 - (s ^ 2 + s ^ 4) * (s ^ 4 + s ^ 6) +
      2 * s ^ 2 * s ^ 4 = s ^ 6 * (s ^ 6 + s ^ 4 - s ^ 2 + 1) by ring,
      mul_pos (by linarith : 0 < s ^ 6) (by nlinarith : 0 < s ^ 6 + s ^ 4 - s ^ 2 + 1)]
  · dsimp [f13] at h; linarith [show (s ^ 4) ^ 2 - (s ^ 2 + s ^ 6) * s ^ 4 + 2 * s ^ 2 * s ^ 6 =
      -(s ^ 6 * (s ^ 4 - 3 * s ^ 2 + 1)) by ring,
      mul_pos (by linarith : 0 < s ^ 6) (by nlinarith : 0 < s ^ 4 - 3 * s ^ 2 + 1)]
  · dsimp [f13] at h; linarith [show (s ^ 6) ^ 2 - (s ^ 2 + s ^ 6) * s ^ 6 + 2 * s ^ 2 * s ^ 6 =
      s ^ 8 by ring, pow_pos hs_pos 8]
  · dsimp [f13] at h; linarith [show (s ^ 4 + s ^ 6) ^ 2 - (s ^ 2 + s ^ 6) * (s ^ 4 + s ^ 6) +
      2 * s ^ 2 * s ^ 6 = s ^ 6 * (s ^ 4 + 2 * s ^ 2 - 1) by ring,
      mul_pos (by linarith : 0 < s ^ 6) (by nlinarith : 0 < s ^ 4 + 2 * s ^ 2 - 1)]
  · dsimp [f123] at h; linarith [show (s ^ 4) ^ 2 - s ^ 2 * (1 + s ^ 2 + s ^ 4) * s ^ 4 +
      2 * s ^ 6 * (1 + s ^ 2) = -(s ^ 6 * (s ^ 4 - 2 * s ^ 2 - 1)) by ring,
      mul_pos (by linarith : 0 < s ^ 6) (by nlinarith : 0 < s ^ 4 - 2 * s ^ 2 - 1)]
  · dsimp [f123] at h; linarith [show (s ^ 6) ^ 2 - s ^ 2 * (1 + s ^ 2 + s ^ 4) * s ^ 6 +
      2 * s ^ 6 * (1 + s ^ 2) = -(s ^ 6 * (s ^ 2 - 2) * (s ^ 2 + 1)) by ring,
      mul_pos (mul_pos (by linarith : 0 < s ^ 6) (by linarith : 0 < s ^ 2 - 2))
        (by linarith : 0 < s ^ 2 + 1)]
  · dsimp [f123] at h; linarith [show (s ^ 4 + s ^ 6) ^ 2 -
      s ^ 2 * (1 + s ^ 2 + s ^ 4) * (s ^ 4 + s ^ 6) + 2 * s ^ 6 * (1 + s ^ 2) =
      s ^ 6 * (s ^ 2 + 1) by ring, mul_pos (by linarith : 0 < s ^ 6) (by linarith : 0 < s ^ 2 + 1)]

private def valTilde (s : ℝ) : Fin 9 → ℝ :=
  ![s ^ 4, s ^ 6, root12Minus s, root12Plus s, root13Minus s, root13Plus s,
    s ^ 4 + s ^ 6, root123Minus s, root123Plus s]

private def suppTilde : Fin 9 → Finset (Fin 3) :=
  ![{1}, {2}, {0, 1}, {0, 1}, {0, 2}, {0, 2}, {1, 2}, Finset.univ, Finset.univ]

private lemma injective_valTilde {s : ℝ} (hs : 1 + √2 < s) :
    Function.Injective (valTilde s) := by
  obtain ⟨hlt12, hiff12, -, -⟩ := quad_roots_spec (discr12_pos hs)
  obtain ⟨hlt13, hiff13, -, -⟩ := quad_roots_spec (discr13_pos hs)
  obtain ⟨hlt123, hiff123, -, -⟩ := quad_roots_spec (discr123_pos hs)
  have ⟨h12M, h12P⟩ : f12 s (root12Minus s) = 0 ∧ f12 s (root12Plus s) = 0 :=
    ⟨(hiff12 _).mpr (Or.inl rfl), (hiff12 _).mpr (Or.inr rfl)⟩
  have ⟨h13M, h13P⟩ : f13 s (root13Minus s) = 0 ∧ f13 s (root13Plus s) = 0 :=
    ⟨(hiff13 _).mpr (Or.inl rfl), (hiff13 _).mpr (Or.inr rfl)⟩
  have ⟨h123M, h123P⟩ : f123 s (root123Minus s) = 0 ∧ f123 s (root123Plus s) = 0 :=
    ⟨(hiff123 _).mpr (Or.inl rfl), (hiff123 _).mpr (Or.inr rfl)⟩
  obtain ⟨h12_q4, h12_q6, h12_sum, h13_q4, h13_q6, h13_sum,
    h123_q4, h123_q6, h123_sum, h12_13, h12_123, h13_123⟩ := poly_eval_separation hs
  have ⟨hs2, _, hq5⟩ := param_bounds hs; have hs_pos : 0 < s := by linarith
  have hq4_pos : 0 < s ^ 4 := pow_pos hs_pos 4; have hq4_lt_q6 : s ^ 4 < s ^ 6 := by nlinarith
  have hne : ∀ {i j : Fin 9}, i < j → valTilde s i ≠ valTilde s j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [valTilde]
    all_goals first
      | (intro heq; linarith) | exact hlt12.ne | exact hlt13.ne | exact hlt123.ne
      | exact (ne_of_fn_eq_zero (f12 s) ‹_› ‹_›).symm | exact ne_of_fn_eq_zero (f12 s) ‹_› ‹_›
      | exact ne_of_fn_eq_zero (f12 s) ‹_› (h12_13 _ ‹_›)
      | exact ne_of_fn_eq_zero (f12 s) ‹_› (h12_123 _ ‹_›)
      | exact (ne_of_fn_eq_zero (f13 s) ‹_› ‹_›).symm | exact ne_of_fn_eq_zero (f13 s) ‹_› ‹_›
      | exact ne_of_fn_eq_zero (f13 s) ‹_› (h13_123 _ ‹_›)
      | exact (ne_of_fn_eq_zero (f123 s) ‹_› ‹_›).symm
  intro i j hij
  exact (lt_trichotomy i j).elim (fun hlt ↦ (hne hlt hij).elim)
    (fun h ↦ h.elim id fun hgt ↦ (hne hgt hij.symm).elim)

private lemma regularlyProducesPareto_valTilde {s : ℝ} (hs : 1 + √2 < s) (i : Fin 9) :
    (tildeMatrixA252 s).RegularlyProducesPareto (suppTilde i) (valTilde s i) := by
  fin_cases i
  exacts [regularlyProducesPareto_one_tilde hs, regularlyProducesPareto_two_tilde hs,
    (pair01_tilde_spec hs).1, (pair01_tilde_spec hs).2.1, (pair02_tilde_spec hs).1,
    (pair02_tilde_spec hs).2.1, regularlyProducesPareto_pair12_tilde hs,
    (univ_tilde_spec hs).1, (univ_tilde_spec hs).2.1]

private lemma producesPareto_tilde_iff_exists_fin9 {s : ℝ} (hs : 1 + √2 < s)
    (J : Finset (Fin 3)) (μ : ℝ) : (tildeMatrixA252 s).ProducesPareto J μ ↔
      ∃ i : Fin 9, suppTilde i = J ∧ valTilde s i = μ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hJ, hμ⟩ ↦
    hJ ▸ hμ ▸ (regularlyProducesPareto_valTilde hs i).producesPareto⟩
  have hmem : μ ∈ (tildeMatrixA252 s).paretoSupportSpectrum J := mem_paretoSupportSpectrum_iff.mpr h
  rcases finset_fin_three_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_producesPareto_empty _ _ h).elim
  · rw [paretoSupportSpectrum_zero_tilde hs] at hmem; exact (Set.notMem_empty _ hmem).elim
  · rw [paretoSupportSpectrum_singleton_of_regular (regularlyProducesPareto_one_tilde hs),
      Set.mem_singleton_iff] at hmem; exact ⟨0, rfl, hmem.symm⟩
  · rw [paretoSupportSpectrum_singleton_of_regular (regularlyProducesPareto_two_tilde hs),
      Set.mem_singleton_iff] at hmem; exact ⟨1, rfl, hmem.symm⟩
  · rw [(pair01_tilde_spec hs).2.2] at hmem
    exact hmem.elim (⟨2, rfl, ·.symm⟩) (⟨3, rfl, ·.symm⟩)
  · rw [(pair02_tilde_spec hs).2.2] at hmem
    exact hmem.elim (⟨4, rfl, ·.symm⟩) (⟨5, rfl, ·.symm⟩)
  · rw [paretoSupportSpectrum_pair12_tilde hs, Set.mem_singleton_iff] at hmem
    exact ⟨6, rfl, hmem.symm⟩
  · rw [(univ_tilde_spec hs).2.2] at hmem
    exact hmem.elim (⟨7, rfl, ·.symm⟩) (⟨8, rfl, ·.symm⟩)

/-! ### 5. Proposition 6.4 for `matrixA252Family s` (`s > 1 + √2`) -/

private lemma paretoSpectrum_tilde_eq_range {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).paretoSpectrum = Set.range (valTilde s) := by
  ext μ; rw [mem_paretoSpectrum_iff, isParetoEigenvalue_iff_exists_producesPareto, Set.mem_range]
  exact ⟨fun ⟨J, hJ⟩ ↦ let ⟨i, _, hv⟩ := (producesPareto_tilde_iff_exists_fin9 hs J μ).mp hJ;
    ⟨i, hv⟩, fun ⟨i, hi⟩ ↦
      ⟨suppTilde i, hi ▸ (regularlyProducesPareto_valTilde hs i).producesPareto⟩⟩

private lemma regularParetoSpectrum_tilde_eq_range {s : ℝ} (hs : 1 + √2 < s) :
    (tildeMatrixA252 s).regularParetoSpectrum = Set.range (valTilde s) :=
  Set.Subset.antisymm (((tildeMatrixA252 s).regularParetoSpectrum_subset_paretoSpectrum).trans_eq
    (paretoSpectrum_tilde_eq_range hs)) fun _ ⟨i, h⟩ ↦ h ▸ mem_regularParetoSpectrum_iff.mpr
      (isRegularParetoEigenvalue_iff.mpr ⟨suppTilde i, regularlyProducesPareto_valTilde hs i⟩)

/-- Every Pareto eigenvalue of `matrixA252Family s` (`s > 1 + √2`) is regular. -/
theorem regularParetoSpectrum_eq_paretoSpectrum_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    (matrixA252Family s).regularParetoSpectrum = (matrixA252Family s).paretoSpectrum := by
  rw [matrixA252Family_eq_submatrix s, regularParetoSpectrum_submatrix_equiv,
    paretoSpectrum_submatrix_equiv, regularParetoSpectrum_tilde_eq_range hs,
    paretoSpectrum_tilde_eq_range hs]

/-- For every `s > 1 + √2`, `matrixA252Family s` has `9` distinct regular Pareto eigenvalues. -/
theorem ncard_regularParetoSpectrum_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    (matrixA252Family s).regularParetoSpectrum.ncard = 9 := by
  rw [matrixA252Family_eq_submatrix s, regularParetoSpectrum_submatrix_equiv,
    regularParetoSpectrum_tilde_eq_range hs, Set.ncard_range_of_injective (injective_valTilde hs),
    Nat.card_fin]

/-- For every `s > 1 + √2`, `matrixA252Family s` has full Pareto capacity `|Π(A_{252}(s))| = 9`. -/
theorem ncard_paretoSpectrum_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    (matrixA252Family s).paretoSpectrum.ncard = 9 := by
  rw [← regularParetoSpectrum_eq_paretoSpectrum_matrixA252Family hs,
    ncard_regularParetoSpectrum_matrixA252Family hs]

/-- For every `s > 1 + √2`, `matrixA252Family s` is spectrally separable. -/
theorem isSpectrallySeparable_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    IsSpectrallySeparable (matrixA252Family s) := by
  rw [isSpectrallySeparable_def]; intro μ hμ
  have hμ_tilde : μ ∈ (tildeMatrixA252 s).paretoSpectrum := by
    rwa [tildeMatrixA252_eq_submatrix s, paretoSpectrum_submatrix_equiv]
  rw [paretoSpectrum_tilde_eq_range hs] at hμ_tilde; obtain ⟨i, rfl⟩ := hμ_tilde
  refine ⟨(suppTilde i).map perm252.toEmbedding, ?_, fun K hK ↦ ?_⟩
  · have hp := (regularlyProducesPareto_valTilde hs i).producesPareto
    rwa [tildeMatrixA252_eq_submatrix s, producesPareto_submatrix_equiv_iff] at hp
  · have hcancel : (K.map perm252.symm.toEmbedding).map perm252.toEmbedding = K := by ext x; simp
    have hK_tilde : (tildeMatrixA252 s).ProducesPareto (K.map perm252.symm.toEmbedding)
        (valTilde s i) := by
      rwa [tildeMatrixA252_eq_submatrix s, producesPareto_submatrix_equiv_iff, hcancel]
    obtain ⟨j, hsupp, hval⟩ := (producesPareto_tilde_iff_exists_fin9 hs _ _).mp hK_tilde
    cases injective_valTilde hs hval
    exact hcancel.symm.trans (congrArg (Finset.map perm252.toEmbedding) hsupp.symm)

/-- Proposition 6.4 (`arXiv:2607.23320v1`): for every `s > 1 + √2`, `matrixA252Family s` admits an
assigned support map with detailed profile `(1, 1, 0; 1, 2, 2; 2)`. -/
theorem exists_assignedSupportMap_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    ∃ τ : AssignedSupportMap (matrixA252Family s),
      detailedAssignedProfile (matrixA252Family s) τ = (1, 1, 0, 1, 2, 2, 2) := by
  obtain ⟨-, -, τTilde, hcount⟩ := exists_assignedSupportMap_of_injective_family
    (valTilde s) suppTilde (injective_valTilde hs)
    (fun i ↦ (regularlyProducesPareto_valTilde hs i).producesPareto)
    (paretoSpectrum_tilde_eq_range hs).subset
  let τSub : AssignedSupportMap ((tildeMatrixA252 s).submatrix perm252.symm perm252.symm) :=
    τTilde.reindex perm252.symm
  have hprof : detailedAssignedProfile
      ((tildeMatrixA252 s).submatrix perm252.symm perm252.symm) τSub = (1, 1, 0, 1, 2, 2, 2) := by
    rw [detailedAssignedProfile_reindex]
    change (assignedCount (tildeMatrixA252 s) τTilde {1},
      assignedCount (tildeMatrixA252 s) τTilde {2}, assignedCount (tildeMatrixA252 s) τTilde {0},
      assignedCount (tildeMatrixA252 s) τTilde {1, 2},
      assignedCount (tildeMatrixA252 s) τTilde {1, 0},
      assignedCount (tildeMatrixA252 s) τTilde {2, 0},
      assignedCount (tildeMatrixA252 s) τTilde Finset.univ) = (1, 1, 0, 1, 2, 2, 2)
    rw [show ({1, 0} : Finset (Fin 3)) = {0, 1} by decide,
      show ({2, 0} : Finset (Fin 3)) = {0, 2} by decide]
    simp only [hcount]; decide
  rw [matrixA252Family_eq_submatrix s]; exact ⟨τSub, hprof⟩

/-- For every `s > 1 + √2`, `matrixA252Family s` has intrinsic detailed support profile
`(1, 1, 0; 1, 2, 2; 2)`. -/
theorem intrinsicDetailedProfile_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    intrinsicDetailedProfile (matrixA252Family s) = (1, 1, 0, 1, 2, 2, 2) := by
  obtain ⟨τ, hτ⟩ := exists_assignedSupportMap_matrixA252Family hs
  rw [← detailedAssignedProfile_eq_intrinsicDetailedProfile
    (isSpectrallySeparable_matrixA252Family hs) τ, hτ]

/-! ### 6. Integer specialization `matrixA252` and Remark 7.2 -/

private lemma matrixA252_eq_affine :
    matrixA252 = (1 / 9 : ℝ) • matrixA252Family 3 + (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [zero_smul, add_zero, matrixA252_eq_smul_matrixA252Family_three]

private lemma one_ninth_pos : (0 : ℝ) < 1 / 9 := by norm_num

private lemma mul_one_ninth_injective :
    Function.Injective (fun μ : ℝ ↦ (1 / 9 : ℝ) * μ + 0) := fun _ _ hxy ↦ by linarith

/-- Every Pareto eigenvalue of the integer realization `matrixA252` is regular. -/
theorem regularParetoSpectrum_eq_paretoSpectrum_matrixA252 :
    matrixA252.regularParetoSpectrum = matrixA252.paretoSpectrum := by
  rw [matrixA252_eq_affine, regularParetoSpectrum_smul_add_smul_one _ one_ninth_pos 0,
    paretoSpectrum_smul_add_smul_one _ one_ninth_pos 0,
    regularParetoSpectrum_eq_paretoSpectrum_matrixA252Family one_add_sqrt_two_lt_three]

/-- The integer realization `matrixA252` has `9` distinct regular Pareto eigenvalues. -/
theorem ncard_regularParetoSpectrum_matrixA252 : matrixA252.regularParetoSpectrum.ncard = 9 := by
  rw [matrixA252_eq_affine, regularParetoSpectrum_smul_add_smul_one _ one_ninth_pos 0,
    Set.ncard_image_of_injective _ mul_one_ninth_injective,
    ncard_regularParetoSpectrum_matrixA252Family one_add_sqrt_two_lt_three]

/-- The integer realization `matrixA252` has full Pareto capacity `|Π(A_{252})| = 9`. -/
theorem ncard_paretoSpectrum_matrixA252 : matrixA252.paretoSpectrum.ncard = 9 := by
  rw [← regularParetoSpectrum_eq_paretoSpectrum_matrixA252, ncard_regularParetoSpectrum_matrixA252]

/-- The integer realization `matrixA252` is spectrally separable. -/
theorem isSpectrallySeparable_matrixA252 : IsSpectrallySeparable matrixA252 := by
  rw [isSpectrallySeparable_def]; intro ν hν
  rw [matrixA252_eq_affine, paretoSpectrum_smul_add_smul_one _ one_ninth_pos 0] at hν
  obtain ⟨μ, hμ, rfl⟩ := hν
  have hsep := isSpectrallySeparable_matrixA252Family one_add_sqrt_two_lt_three
  rw [isSpectrallySeparable_def] at hsep; obtain ⟨J, hJ, hJ_uniq⟩ := hsep μ hμ
  refine ⟨J, ?_, fun K hK ↦ hJ_uniq K ?_⟩
  · rw [matrixA252_eq_affine]; exact (producesPareto_smul_add_smul_one_iff one_ninth_pos 0).mpr hJ
  · rw [matrixA252_eq_affine] at hK
    exact (producesPareto_smul_add_smul_one_iff one_ninth_pos 0).mp hK

/-- The integer realization `matrixA252` has intrinsic detailed support profile
`(1, 1, 0; 1, 2, 2; 2)`. -/
theorem intrinsicDetailedProfile_matrixA252 :
    intrinsicDetailedProfile matrixA252 = (1, 1, 0, 1, 2, 2, 2) := by
  have hncard : ∀ J : Finset (Fin 3), (matrixA252.paretoSupportSpectrum J).ncard =
      ((matrixA252Family 3).paretoSupportSpectrum J).ncard := fun J ↦ by
    rw [matrixA252_eq_affine, paretoSupportSpectrum_smul_add_smul_one _ one_ninth_pos 0,
      Set.ncard_image_of_injective _ mul_one_ninth_injective]
  rw [intrinsicDetailedProfile_def]; simp only [hncard]; rw [← intrinsicDetailedProfile_def]
  exact intrinsicDetailedProfile_matrixA252Family one_add_sqrt_two_lt_three

/-- The integer realization `matrixA252` admits an assigned support map with detailed profile
`(1, 1, 0; 1, 2, 2; 2)`. -/
theorem exists_assignedSupportMap_matrixA252 :
    ∃ τ : AssignedSupportMap matrixA252,
      detailedAssignedProfile matrixA252 τ = (1, 1, 0, 1, 2, 2, 2) := by
  obtain ⟨τ⟩ := nonempty_assignedSupportMap matrixA252
  exact ⟨τ, (detailedAssignedProfile_eq_intrinsicDetailedProfile
    isSpectrallySeparable_matrixA252 τ).trans intrinsicDetailedProfile_matrixA252⟩

/-- Remark 7.2 (`arXiv:2607.23320v1`): for every `s > 1 + √2`, `0` is a common eigenvalue of the
principal submatrix of `matrixA252Family s` on `{0, 1}` and of `matrixA252Family s` itself (so
`matrixA252Family s` is not `1`-principally simple), yet neither `{0, 1}` nor `Finset.univ`
produces `0`. -/
theorem zero_isRoot_charpoly_submatrix_pair_and_univ_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    ((matrixA252Family s).submatrix
        (Subtype.val : ↥({0, 1} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly.IsRoot 0 ∧
      (matrixA252Family s).charpoly.IsRoot 0 ∧
      ¬ (matrixA252Family s).ProducesPareto {0, 1} 0 ∧
      ¬ (matrixA252Family s).ProducesPareto Finset.univ 0 := by
  have hs_pos : 0 < s := by linarith [(param_bounds hs).1]
  refine ⟨?_, ?_, fun h01 ↦ ?_, fun huniv ↦ ?_⟩
  · rw [charpoly_submatrix_pair_eq (matrixA252Family s) (by decide), Polynomial.IsRoot.def,
      eval_charpoly, map_zero, zero_sub]
    have hM : -pairSubmatrix (matrixA252Family s) 0 1 =
        Matrix.of ![![-(s ^ 4), -(s ^ 5)], ![-(s ^ 5), -(s ^ 6)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pairSubmatrix, matrixA252Family_def]
    rw [hM, det_fin_two_of]; ring
  · have hre : reindex perm252.symm perm252.symm (matrixA252Family s) = tildeMatrixA252 s := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [← charpoly_reindex perm252.symm (matrixA252Family s), hre, charpoly_tildeMatrixA252,
      Polynomial.IsRoot.def]; simp
  · have hmap : ({1, 2} : Finset (Fin 3)).map perm252.toEmbedding = {0, 1} := by decide
    have hp : (tildeMatrixA252 s).ProducesPareto {1, 2} 0 := by
      rwa [tildeMatrixA252_eq_submatrix s, producesPareto_submatrix_equiv_iff, hmap]
    have hmem := mem_paretoSupportSpectrum_iff.mpr hp
    rw [paretoSupportSpectrum_pair12_tilde hs, Set.mem_singleton_iff] at hmem
    linarith [pow_pos hs_pos 4, pow_pos hs_pos 6]
  · have hmap : (Finset.univ : Finset (Fin 3)).map perm252.toEmbedding = Finset.univ := by decide
    have hp : (tildeMatrixA252 s).ProducesPareto Finset.univ 0 := by
      rwa [tildeMatrixA252_eq_submatrix s, producesPareto_submatrix_equiv_iff, hmap]
    obtain ⟨x, hx_pos, heig⟩ := (producesPareto_univ_iff _ _).mp hp
    have he0 := congrFun heig 0
    rw [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, zero_mul] at he0
    change s ^ 2 * x 0 + s ^ 3 * x 1 + s ^ 4 * x 2 = 0 at he0
    linarith [mul_pos (pow_pos hs_pos 2) (hx_pos 0), mul_pos (pow_pos hs_pos 3) (hx_pos 1),
      mul_pos (pow_pos hs_pos 4) (hx_pos 2)]

end Papers.arxiv_2607_23320
