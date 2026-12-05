module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Coe Naig, Stephen A. Fenner, "Parallel
   Repetition in the Two-Player Quantum Cloning Game", arXiv:2608.00930,
   https://arxiv.org/abs/2608.00930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_00930.Counterexample
public import Papers.arxiv_2608_00930.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_00930.BlockGram
import Papers.arxiv_2608_00930.ChallengeBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Upper Bounds from the Cap Matrix and Main Headline Results

Formalizes Section 5 and the main interval summary of Eli Coe Naig and Stephen A. Fenner,
*Parallel Repetition in the Two-Player Quantum Cloning Game* (`arXiv:2608.00930`).

## Main definitions

* `walshChar`: Walsh–Hadamard character `χ_s(y) = (-1)^{s · y}` on `{0, 1}^n`.

## Main results

* `capMatrix_two_spectrum`: exact spectrum `{1/2, 3/4, (11 - √65)/8, (11 + √65)/8}` of the
  two-copy cap matrix `N_2`.
* `l2_opNorm_capMatrix_two`: `‖N_2‖ = (11 + √65) / 8`.
* `twoCopy_upper_bound`: **Corollary `cor:two-copy`** (`ω^*(QCG_2^{× 2}) ≤ (11 + √65) / 32`).
* `twoCopy_upper_bound_lt_five_eighths`: `(11 + √65) / 32 < 5 / 8`.
* `hammingCapMatrix_mulVec_walshChar`: Walsh–Hadamard diagonalization of `\widehat{N}_n`.
* `l2_opNorm_hammingCapMatrix`: `‖\widehat{N}_n‖ = (1 + 2^{-1/2})^n = 2^n (1/2 + 1/(2√2))^n`.
* `l2_opNorm_capMatrix_lt_hammingCapMatrix`: strict Perron–Frobenius inequality
  `‖N_n‖ < ‖\widehat{N}_n‖` for all `n ≥ 1`.
* `general_upper_bound`: **Proposition `prop:general`** (`ω^*(QCG_2^{× n}) ≤ 2^{-n} ‖N_n‖ <
  (1/2 + 1/(2√2))^n` for every `n ≥ 1`).
* `previous_bounds` (**Eq. `eq:previous`**) and `main_interval` (**Eq. `eq:main-interval`**).
-/

public section

namespace Papers.arxiv_2608_00930

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Real symmetric positive-eigenvector spectral norm identity -/

private theorem l2_opNorm_eq_of_isSymm_of_pos_eigenvector {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {r : ℝ} (hAv : A *ᵥ v = r • v) :
    ‖A‖ = r := by
  have hr : 0 ≤ r := by
    let i0 : ι := Classical.arbitrary ι
    have hmul : r * v i0 = (A *ᵥ v) i0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hAv i0).symm
    have hsum : 0 ≤ (A *ᵥ v) i0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hnn i0 j) (hv j).le
    exact nonneg_of_mul_nonneg_left (hmul.symm ▸ hsum) (hv i0)
  apply le_antisymm
  · have hH : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hSymm
    rw [hH.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hr]
    intro i
    let e : EuclideanSpace ℝ ι := hH.eigenvectorBasis i
    have he_norm : ‖e‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have he_ne : (e.ofLp : ι → ℝ) ≠ 0 := by
      intro h0
      have : e = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at he_norm
      norm_num at he_norm
    have hAe : A *ᵥ e.ofLp = (hH.eigenvalues i) • e.ofLp := by
      simpa [e] using hH.mulVec_eigenvectorBasis i
    let z : ι → ℂ := fun j => (e.ofLp j : ℂ)
    have hz_ne : z ≠ 0 := by
      intro h0
      apply he_ne
      funext j
      exact Complex.ofReal_eq_zero.mp (congrFun h0 j)
    have hAz : A.map Complex.ofReal *ᵥ z = (hH.eigenvalues i : ℂ) • z := by
      funext k
      have hk := congrFun hAe k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z] at hk ⊢
      have hk' : ((∑ j : ι, A k j * e.ofLp j : ℝ) : ℂ) = ((hH.eigenvalues i * e.ofLp k : ℝ) : ℂ) :=
        congrArg Complex.ofReal hk
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hk'
    have hle := Matrix.norm_le_of_mulVec_le_smul hnn hv hAv.le hz_ne hAz
    simpa [Complex.norm_real] using hle
  · let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hu_pos : 0 < ‖u‖ := by
      rw [norm_pos_iff]
      intro h0
      let i0 : ι := Classical.arbitrary ι
      have hv0 : v i0 = 0 := congrFun (congrArg WithLp.ofLp h0) i0
      exact (hv i0).ne' hv0
    have hle : ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ u.ofLp)‖ ≤ ‖A‖ * ‖u‖ :=
      Matrix.l2_opNorm_mulVec A u
    have hEq : (EuclideanSpace.equiv ι ℝ).symm (A *ᵥ u.ofLp) = r • u := by
      apply WithLp.ofLp_injective 2
      exact hAv
    rw [hEq, norm_smul, Real.norm_of_nonneg hr] at hle
    exact le_of_mul_le_mul_right hle hu_pos

/-! ### Spectrum of `N_2` and Corollary `cor:two-copy` -/

private theorem sum_challenge_two (F : Challenge 2 → ℝ) :
    ∑ x : Challenge 2, F x =
      F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
  let e : (Bool × Bool) ≃ Challenge 2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  change F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) = _
  ring

private theorem capMatrix_two_val (a0 a1 b0 b1 : Bool) :
    capMatrix 2 ![a0, a1] ![b0, b1] =
      if a0 = b0 ∧ a1 = b1 then 1
      else if (a0 = false ∧ a1 = false ∧ b0 = true ∧ b1 = true) ∨
              (a0 = true ∧ a1 = true ∧ b0 = false ∧ b1 = false) then 1 / 4
      else 1 / 2 := by
  have htA : tA (![a0, a1] : Challenge 2) ![b0, b1] =
      (if a0 = false ∧ b0 = true then 1 else 0) +
      (if a1 = false ∧ b1 = true then 1 else 0) := by
    have hset : flipSetA (![a0, a1] : Challenge 2) ![b0, b1] =
        Finset.univ.filter fun j : Fin 2 =>
          (![a0, a1] : Challenge 2) j = false ∧ (![b0, b1] : Challenge 2) j = true := by
      ext j
      simp [mem_flipSetA]
    rw [tA_eq_card, hset, Finset.card_filter, Fin.sum_univ_two]
    rfl
  have htB : tB (![a0, a1] : Challenge 2) ![b0, b1] =
      (if a0 = true ∧ b0 = false then 1 else 0) +
      (if a1 = true ∧ b1 = false then 1 else 0) := by
    have hset : flipSetB (![a0, a1] : Challenge 2) ![b0, b1] =
        Finset.univ.filter fun j : Fin 2 =>
          (![a0, a1] : Challenge 2) j = true ∧ (![b0, b1] : Challenge 2) j = false := by
      ext j
      simp [mem_flipSetB]
    rw [tB_eq_card, hset, Finset.card_filter, Fin.sum_univ_two]
    rfl
  rw [capMatrix_apply, htA, htB]
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> norm_num

private def eigVec1 : Challenge 2 → ℝ := fun x =>
  if x 0 = false ∧ x 1 = false then 1
  else if x 0 = true ∧ x 1 = true then -1
  else 0

private def eigVec2 : Challenge 2 → ℝ := fun x =>
  if x 0 = false ∧ x 1 = true then 1
  else if x 0 = true ∧ x 1 = false then -1
  else 0

private noncomputable def eigVec3 : Challenge 2 → ℝ := fun x =>
  if x 0 = x 1 then 8 else 1 + Real.sqrt 65

private noncomputable def eigVec4 : Challenge 2 → ℝ := fun x =>
  if x 0 = x 1 then 8 else 1 - Real.sqrt 65

private theorem capMatrix_two_mulVec_eigVec1 :
    capMatrix 2 *ᵥ eigVec1 = (3 / 4 : ℝ) • eigVec1 := by
  funext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, Matrix.mulVec, dotProduct, sum_challenge_two, Pi.smul_apply, smul_eq_mul]
  generalize x 0 = a0, x 1 = a1
  cases a0 <;> cases a1 <;>
    simp only [capMatrix_two_val, eigVec1, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      or_self, or_false, false_or] <;>
    norm_num

private theorem capMatrix_two_mulVec_eigVec2 :
    capMatrix 2 *ᵥ eigVec2 = (1 / 2 : ℝ) • eigVec2 := by
  funext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, Matrix.mulVec, dotProduct, sum_challenge_two, Pi.smul_apply, smul_eq_mul]
  generalize x 0 = a0, x 1 = a1
  cases a0 <;> cases a1 <;>
    simp only [capMatrix_two_val, eigVec2, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      or_self, or_false, false_or] <;>
    norm_num

private theorem capMatrix_two_mulVec_eigVec3 :
    capMatrix 2 *ᵥ eigVec3 = ((11 + Real.sqrt 65) / 8 : ℝ) • eigVec3 := by
  have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  funext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, Matrix.mulVec, dotProduct, sum_challenge_two, Pi.smul_apply, smul_eq_mul]
  generalize x 0 = a0, x 1 = a1
  cases a0 <;> cases a1 <;>
    simp only [capMatrix_two_val, eigVec3, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      or_self, or_false, false_or] <;>
    nlinarith [h65]

private theorem capMatrix_two_mulVec_eigVec4 :
    capMatrix 2 *ᵥ eigVec4 = ((11 - Real.sqrt 65) / 8 : ℝ) • eigVec4 := by
  have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  funext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, Matrix.mulVec, dotProduct, sum_challenge_two, Pi.smul_apply, smul_eq_mul]
  generalize x 0 = a0, x 1 = a1
  cases a0 <;> cases a1 <;>
    simp only [capMatrix_two_val, eigVec4, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      or_self, or_false, false_or] <;>
    nlinarith [h65]

private theorem eigVec3_pos (x : Challenge 2) : 0 < eigVec3 x := by
  dsimp only [eigVec3]
  split_ifs
  · norm_num
  · positivity

/-- Exact spectrum of the two-copy cap matrix `N_2` (Section 5, proof of Corollary
`cor:two-copy`): `spec(N_2) = {1/2, 3/4, (11 - √65)/8, (11 + √65)/8}`. -/
theorem capMatrix_two_spectrum :
    spectrum ℝ (capMatrix 2) =
      {(1 / 2 : ℝ), 3 / 4, (11 - Real.sqrt 65) / 8, (11 + Real.sqrt 65) / 8} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw_ne, hAw⟩
    have hdot : ∀ (v : Challenge 2 → ℝ) (lam : ℝ),
        capMatrix 2 *ᵥ v = lam • v → dotProduct v w ≠ 0 → μ = lam := by
      intro v lam hAv hne
      have hsymm : dotProduct v (capMatrix 2 *ᵥ w) = dotProduct (capMatrix 2 *ᵥ v) w := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji : capMatrix 2 j i = capMatrix 2 i j := (capMatrix_isSymm 2).apply i j
        rw [hji]
        ring
      rw [hAw, hAv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsymm
      have hzero : (μ - lam) * dotProduct v w = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hne)
    by_cases h2 : dotProduct eigVec2 w ≠ 0
    · exact Or.inl (hdot eigVec2 (1 / 2) capMatrix_two_mulVec_eigVec2 h2)
    · by_cases h1 : dotProduct eigVec1 w ≠ 0
      · exact Or.inr (Or.inl (hdot eigVec1 (3 / 4) capMatrix_two_mulVec_eigVec1 h1))
      · by_cases h4 : dotProduct eigVec4 w ≠ 0
        · exact Or.inr (Or.inr (Or.inl
            (hdot eigVec4 ((11 - Real.sqrt 65) / 8) capMatrix_two_mulVec_eigVec4 h4)))
        · by_cases h3 : dotProduct eigVec3 w ≠ 0
          · exact Or.inr (Or.inr (Or.inr
              (hdot eigVec3 ((11 + Real.sqrt 65) / 8) capMatrix_two_mulVec_eigVec3 h3)))
          · exfalso
            push Not at h1 h2 h3 h4
            rw [dotProduct, sum_challenge_two] at h1 h2 h3 h4
            simp only [eigVec1, eigVec2, eigVec3, eigVec4, Matrix.cons_val_zero,
              Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
              and_self, and_false, false_and, zero_mul, one_mul, neg_mul, add_zero,
              zero_add] at h1 h2 h3 h4
            have h65_pos : 0 < Real.sqrt 65 := Real.sqrt_pos.mpr (by norm_num)
            have hsum_d : w ![false, true] + w ![true, false] = 0 := by nlinarith
            have hsum_s : w ![false, false] + w ![true, true] = 0 := by linarith
            have hw00 : w ![false, false] = 0 := by linarith
            have hw11 : w ![true, true] = 0 := by linarith
            have hw01 : w ![false, true] = 0 := by linarith
            have hw10 : w ![true, false] = 0 := by linarith
            apply hw_ne
            funext x
            have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
            rw [hx]
            cases x 0 <;> cases x 1 <;> assumption
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨eigVec2, ?_, capMatrix_two_mulVec_eigVec2⟩
      intro h0
      have := congrFun h0 ![false, true]
      simp [eigVec2] at this
    · refine ⟨eigVec1, ?_, capMatrix_two_mulVec_eigVec1⟩
      intro h0
      have := congrFun h0 ![false, false]
      simp [eigVec1] at this
    · refine ⟨eigVec4, ?_, capMatrix_two_mulVec_eigVec4⟩
      intro h0
      have := congrFun h0 ![false, false]
      simp [eigVec4] at this
    · refine ⟨eigVec3, ?_, capMatrix_two_mulVec_eigVec3⟩
      intro h0
      have := congrFun h0 ![false, false]
      simp [eigVec3] at this

/-- Operator norm of the two-copy cap matrix: `‖N_2‖ = (11 + √65) / 8`. -/
theorem l2_opNorm_capMatrix_two : ‖capMatrix 2‖ = (11 + Real.sqrt 65) / 8 :=
  l2_opNorm_eq_of_isSymm_of_pos_eigenvector (capMatrix_isSymm 2)
    (fun x y => capMatrix_nonneg x y) eigVec3_pos capMatrix_two_mulVec_eigVec3

/-- **Corollary `cor:two-copy`** (Two-copy bound): `ω^*(QCG_2^{× 2}) ≤ (11 + √65) / 32`. -/
theorem twoCopy_upper_bound : gameValue 2 ≤ (11 + Real.sqrt 65) / 32 := by
  have h := gameValue_le_capMatrix_norm 2
  rw [l2_opNorm_capMatrix_two] at h
  linarith

/-- Strict improvement over the `5 / 8` permutation-aggregation bound of Section 5:
`(11 + √65) / 32 < 5 / 8`. -/
theorem twoCopy_upper_bound_lt_five_eighths : (11 + Real.sqrt 65) / 32 < 5 / 8 := by
  have h65 : Real.sqrt 65 < 9 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Trigonometric identity from Eq. `eq:previous`:
`cos(π / 8)^2 = 1 / 2 + 1 / (2 √2)`. -/
theorem cos_pi_div_eight_sq :
    Real.cos (Real.pi / 8) ^ 2 = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hpos]
  nlinarith [h2]

/-- Strict improvement of Corollary `cor:two-copy` over the previous two-copy bound
`cos(π / 8)^4` (Eq. `eq:main-interval`). -/
theorem twoCopy_upper_bound_lt_previous :
    (11 + Real.sqrt 65) / 32 < Real.cos (Real.pi / 8) ^ 4 := by
  have hcos4 : Real.cos (Real.pi / 8) ^ 4 = (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ 2 := by
    calc Real.cos (Real.pi / 8) ^ 4
      _ = (Real.cos (Real.pi / 8) ^ 2) ^ 2 := by ring
      _ = (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ 2 := by rw [cos_pi_div_eight_sq]
  rw [hcos4]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_lt : Real.sqrt 2 < 142 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv2 : (100 : ℝ) / 142 < (Real.sqrt 2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) h2_pos]
    linarith
  have h65 : Real.sqrt 65 < 81 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlhs : (11 + Real.sqrt 65) / 32 < 191 / 320 := by linarith
  have hbase : (1 / 2 : ℝ) + 1 / (2 * Real.sqrt 2) > 1 / 2 + 50 / 142 := by
    have hdiv : 1 / (2 * Real.sqrt 2) = (Real.sqrt 2)⁻¹ / 2 := by ring
    linarith
  nlinarith

/-! ### Walsh–Hadamard diagonalization of `\widehat{N}_n` and Proposition `prop:general` -/

/-- Walsh–Hadamard character `χ_s(y) = (-1)^{s · y}` on `{0, 1}^n` (Section 5, proof of
Proposition `prop:general`). -/
def walshChar {n : ℕ} (s y : Challenge n) : ℝ :=
  ∏ j : Fin n, if s j && y j then (-1 : ℝ) else 1

theorem walshChar_apply {n : ℕ} (s y : Challenge n) :
    walshChar s y = ∏ j : Fin n, if s j && y j then (-1 : ℝ) else 1 := by
  rfl

theorem walshChar_zero {n : ℕ} (y : Challenge n) :
    walshChar (fun _ : Fin n => false) y = 1 := by
  simp [walshChar]

/-- Exact Walsh–Hadamard eigenvector identity for the Hamming comparison matrix `\widehat{N}_n`:
`\widehat{N}_n χ_s = (1 + 2^{-1/2})^{n - |s|} (1 - 2^{-1/2})^{|s|} χ_s`
(Section 5, proof of Proposition `prop:general`). -/
theorem hammingCapMatrix_mulVec_walshChar {n : ℕ} (s : Challenge n) :
    hammingCapMatrix n *ᵥ walshChar s =
      ((1 + (Real.sqrt 2)⁻¹) ^ (n - hammingWeight s) *
        (1 - (Real.sqrt 2)⁻¹) ^ hammingWeight s) • walshChar s := by
  funext x
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hprod_entry : ∀ y : Challenge n,
      hammingCapMatrix n x y * walshChar s y =
        ∏ j : Fin n,
          (if x j ≠ y j then (Real.sqrt 2)⁻¹ else 1) *
            (if s j && y j then (-1 : ℝ) else 1) := by
    intro y
    rw [hammingCapMatrix_apply, hammingDist_eq_card, walshChar_apply, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hprod_entry]
  let f : Fin n → Bool → ℝ := fun j b =>
    (if x j ≠ b then (Real.sqrt 2)⁻¹ else 1) * (if s j && b then (-1 : ℝ) else 1)
  change ∑ y : Fin n → Bool, ∏ j : Fin n, f j (y j) = _
  rw [← Fintype.prod_sum f]
  have hfactor : ∀ j : Fin n,
      ∑ b : Bool, f j b =
        (if s j = true then (1 - (Real.sqrt 2)⁻¹) else (1 + (Real.sqrt 2)⁻¹)) *
          (if s j && x j then (-1 : ℝ) else 1) := by
    intro j
    rw [Fintype.sum_bool]
    dsimp only [f]
    cases hs : s j <;> cases hx : x j <;> simp <;> ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, ← walshChar_apply, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const]
  have hcard1 : (Finset.univ.filter fun j : Fin n => s j = true).card = hammingWeight s :=
    (hammingWeight_eq_card s).symm
  have hcard0 : (Finset.univ.filter fun j : Fin n => ¬ s j = true).card = n - hammingWeight s := by
    have hcomp : (Finset.univ.filter fun j : Fin n => ¬ s j = true) =
        (Finset.univ.filter fun j : Fin n => s j = true)ᶜ := by
      ext j; simp
    rw [hcomp, Finset.card_compl, Fintype.card_fin, hcard1]
  rw [hcard1, hcard0]
  ring

/-- Operator norm of `\widehat{N}_n`: `‖\widehat{N}_n‖ = (1 + 2^{-1/2})^n`. -/
theorem l2_opNorm_hammingCapMatrix (n : ℕ) :
    ‖hammingCapMatrix n‖ = (1 + (Real.sqrt 2)⁻¹) ^ n := by
  have hnn : ∀ x y : Challenge n, 0 ≤ hammingCapMatrix n x y := fun x y => by
    rw [hammingCapMatrix_apply]; positivity
  have hv : ∀ x : Challenge n, 0 < walshChar (fun _ : Fin n => false) x := fun x => by
    rw [walshChar_zero]; norm_num
  have hAv : hammingCapMatrix n *ᵥ walshChar (fun _ : Fin n => false) =
      ((1 + (Real.sqrt 2)⁻¹) ^ n) • walshChar (fun _ : Fin n => false) := by
    have h := hammingCapMatrix_mulVec_walshChar (s := fun _ : Fin n => false)
    have hw : hammingWeight (fun _ : Fin n => false) = 0 := by
      rw [hammingWeight_eq_card]
      simp
    simpa [hw] using h
  exact l2_opNorm_eq_of_isSymm_of_pos_eigenvector (hammingCapMatrix_isSymm n) hnn hv hAv

/-- Rewriting `‖\widehat{N}_n‖ = 2^n (1/2 + 1/(2√2))^n` (Section 5). -/
theorem l2_opNorm_hammingCapMatrix_eq_two_pow (n : ℕ) :
    ‖hammingCapMatrix n‖ = (2 : ℝ) ^ n * (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  rw [l2_opNorm_hammingCapMatrix, ← mul_pow]
  congr 1
  field_simp

/-- Strict Perron–Frobenius comparison `‖N_n‖ < ‖\widehat{N}_n‖` for every `n ≥ 1`
(Section 5, proof of Proposition `prop:general`). -/
theorem l2_opNorm_capMatrix_lt_hammingCapMatrix {n : ℕ} (hn : 1 ≤ n) :
    ‖capMatrix n‖ < ‖hammingCapMatrix n‖ := by
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_pos (fun x y : Challenge n => capMatrix_pos x y)
  have hnorm_N : ‖capMatrix n‖ = r :=
    l2_opNorm_eq_of_isSymm_of_pos_eigenvector (capMatrix_isSymm n)
      (fun x y => capMatrix_nonneg x y) hv_pos hAv
  let vE : EuclideanSpace ℝ (Challenge n) := WithLp.toLp 2 v
  have hvE_pos : 0 < ‖vE‖ := by
    rw [norm_pos_iff]
    intro h0
    have hv0 : v (fun _ => false) = 0 := congrFun (congrArg WithLp.ofLp h0) (fun _ => false)
    exact (hv_pos (fun _ => false)).ne' hv0
  let u : EuclideanSpace ℝ (Challenge n) := (‖vE‖⁻¹) • vE
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvE_pos.le), inv_mul_cancel₀ hvE_pos.ne']
  have hu_pos : ∀ x : Challenge n, 0 < u.ofLp x := fun x =>
    mul_pos (inv_pos.mpr hvE_pos) (hv_pos x)
  have hAu : capMatrix n *ᵥ u.ofLp = r • u.ofLp := by
    change capMatrix n *ᵥ (‖vE‖⁻¹ • v) = r • (‖vE‖⁻¹ • v)
    rw [Matrix.mulVec_smul, hAv, smul_comm]
  have hr_eq : r = ∑ x : Challenge n, ∑ y : Challenge n,
      u.ofLp x * capMatrix n x y * u.ofLp y := by
    have hnorm_sq : ∑ x : Challenge n, u.ofLp x * u.ofLp x = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu_norm, one_pow] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      simpa only [sq] using h.symm
    calc r = r * ∑ x : Challenge n, u.ofLp x * u.ofLp x := by rw [hnorm_sq, mul_one]
      _ = ∑ x : Challenge n, u.ofLp x * (r * u.ofLp x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : Challenge n, u.ofLp x * (capMatrix n *ᵥ u.ofLp) x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [congrFun hAu x, Pi.smul_apply, smul_eq_mul]
      _ = ∑ x : Challenge n, ∑ y : Challenge n, u.ofLp x * capMatrix n x y * u.ofLp y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
  let x0 : Challenge n := fun _ => false
  let y0 : Challenge n := fun j => decide (j = ⟨0, hn⟩)
  have hx0y0_ne : tA x0 y0 ≠ tB x0 y0 := by
    have htA : tA x0 y0 = 1 := by
      have hset : flipSetA x0 y0 = {⟨0, hn⟩} := by
        ext j
        simp [mem_flipSetA, x0, y0]
      rw [tA_eq_card, hset, Finset.card_singleton]
    have htB : tB x0 y0 = 0 := by
      have hset : flipSetB x0 y0 = ∅ := by
        ext j
        simp [mem_flipSetB, x0]
      rw [tB_eq_card, hset, Finset.card_empty]
    omega
  have hstrict_pair :
      u.ofLp x0 * capMatrix n x0 y0 * u.ofLp y0 <
        u.ofLp x0 * hammingCapMatrix n x0 y0 * u.ofLp y0 := by
    have hlt := capMatrix_lt_hammingCapMatrix_of_ne hx0y0_ne
    have h1 : u.ofLp x0 * capMatrix n x0 y0 < u.ofLp x0 * hammingCapMatrix n x0 y0 :=
      mul_lt_mul_of_pos_left hlt (hu_pos x0)
    exact mul_lt_mul_of_pos_right h1 (hu_pos y0)
  have hsum_lt :
      ∑ x : Challenge n, ∑ y : Challenge n, u.ofLp x * capMatrix n x y * u.ofLp y <
        ∑ x : Challenge n, ∑ y : Challenge n, u.ofLp x * hammingCapMatrix n x y * u.ofLp y := by
    refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => ?_)
      ⟨x0, Finset.mem_univ _, ?_⟩
    · have hle := capMatrix_le_hammingCapMatrix x y
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (hu_pos x).le) (hu_pos y).le
    · refine Finset.sum_lt_sum (fun y _ => ?_) ⟨y0, Finset.mem_univ _, hstrict_pair⟩
      have hle := capMatrix_le_hammingCapMatrix x0 y
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (hu_pos x0).le) (hu_pos y).le
  have hrhs_le :
      ∑ x : Challenge n, ∑ y : Challenge n, u.ofLp x * hammingCapMatrix n x y * u.ofLp y ≤
        ‖hammingCapMatrix n‖ := by
    let w : EuclideanSpace ℝ (Challenge n) :=
      (EuclideanSpace.equiv (Challenge n) ℝ).symm (hammingCapMatrix n *ᵥ u.ofLp)
    have hinner :
        ⟪u, w⟫ =
          ∑ x : Challenge n, ∑ y : Challenge n, u.ofLp x * hammingCapMatrix n x y * u.ofLp y := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (hammingCapMatrix n *ᵥ u.ofLp) x * u.ofLp x = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    calc ∑ x : Challenge n, ∑ y : Challenge n, u.ofLp x * hammingCapMatrix n x y * u.ofLp y
      _ = ⟪u, w⟫ := hinner.symm
      _ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
      _ ≤ ‖u‖ * (‖hammingCapMatrix n‖ * ‖u‖) := by
          gcongr
          exact Matrix.l2_opNorm_mulVec (hammingCapMatrix n) u
      _ = ‖hammingCapMatrix n‖ := by rw [hu_norm]; ring
  rw [hnorm_N, hr_eq]
  exact lt_of_lt_of_le hsum_lt hrhs_le

/-- **Proposition `prop:general`** (General upper bound): For every `n ≥ 1`,
`ω^*(QCG_2^{× n}) ≤ 2^{-n} ‖N_n‖ < (1 / 2 + 1 / (2 √2))^n`. -/
theorem general_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    gameValue n ≤ ((2 : ℝ) ^ n)⁻¹ * ‖capMatrix n‖ ∧
      ((2 : ℝ) ^ n)⁻¹ * ‖capMatrix n‖ < (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  refine ⟨gameValue_le_capMatrix_norm n, ?_⟩
  have hlt := l2_opNorm_capMatrix_lt_hammingCapMatrix hn
  have hpos : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  calc ((2 : ℝ) ^ n)⁻¹ * ‖capMatrix n‖
    _ < ((2 : ℝ) ^ n)⁻¹ * ‖hammingCapMatrix n‖ := mul_lt_mul_of_pos_left hlt hpos
    _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n) := by
        rw [l2_opNorm_hammingCapMatrix_eq_two_pow]
    _ = (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-! ### Main Introduction summary theorems (Eqs. `eq:previous` and `eq:main-interval`) -/

/-- **Eq. `eq:previous`**: For every `n ≥ 1`,
`(3 / 4)^n ≤ ω^*(QCG_2^{× n}) ≤ (1 / 2 + 1 / (2 √2))^n = cos(π / 8)^{2n}`. -/
theorem previous_bounds {n : ℕ} (hn : 1 ≤ n) :
    (3 / 4 : ℝ) ^ n ≤ gameValue n ∧
      gameValue n ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n ∧
      (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n = Real.cos (Real.pi / 8) ^ (2 * n) := by
  have hgen := general_upper_bound hn
  refine ⟨gameValue_ge_three_fourths_pow n, le_trans hgen.1 hgen.2.le, ?_⟩
  rw [pow_mul, cos_pi_div_eight_sq]

/-- **Eq. `eq:main-interval`**: Combined two-copy interval with strict improvement at both
endpoints:
`(3 / 4)^2 < (5 + √17) / 16 ≤ ω^*(QCG_2^{× 2}) ≤ (11 + √65) / 32 < cos(π / 8)^4`. -/
theorem main_interval :
    (3 / 4 : ℝ) ^ 2 < (5 + Real.sqrt 17) / 16 ∧
      (5 + Real.sqrt 17) / 16 ≤ gameValue 2 ∧
      gameValue 2 ≤ (11 + Real.sqrt 65) / 32 ∧
      (11 + Real.sqrt 65) / 32 < Real.cos (Real.pi / 8) ^ 4 := by
  have hlow := twoCopy_counterexample_lower_bound
  exact ⟨by linarith [hlow.2], hlow.1, twoCopy_upper_bound, twoCopy_upper_bound_lt_previous⟩

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate witness on non-subsingleton private registers `E_A = Fin 2, E_B = Fin 2`:
a challenge-independent strategy exists for every `n` and satisfies `0 ≤ winProb s ≤ (3 / 4)^n`. -/
theorem exists_nontrivial_strategy (n : ℕ) :
    ∃ s : Strategy n (Fin 2) (Fin 2),
      IsChallengeIndependent s.responses ∧ 0 ≤ winProb s ∧ winProb s ≤ (3 / 4 : ℝ) ^ n := by
  obtain ⟨s, hs_resp, _⟩ :=
    exists_strategy_winProb_eq_l2_opNorm (trivialResponses n (Fin 2) (Fin 2))
  have hci : IsChallengeIndependent s.responses := by
    rw [hs_resp]
    exact trivialResponses_isChallengeIndependent n (Fin 2) (Fin 2)
  exact ⟨s, hci, winProb_nonneg s, winProb_le_of_isChallengeIndependent hci⟩

/-- Non-degenerate witness that both chain pairs and loop pairs occur at `n = 2` with nontrivial
cap-matrix entries `1 / 2`. -/
theorem exists_nontrivial_chain_and_loop :
    ∃ x y z w : Challenge 2,
      IsChain x y ∧ IsLoop z w ∧ capMatrix 2 x y = 1 / 2 ∧ capMatrix 2 z w = 1 / 2 := by
  refine ⟨![false, false], ![false, true], ![false, true], ![true, false], ?_, ?_, ?_, ?_⟩
  · rw [isChain_iff]
    refine ⟨by decide, Or.inr ?_⟩
    have hset : flipSetB (![false, false] : Challenge 2) ![false, true] = ∅ := by
      ext j; fin_cases j <;> simp [mem_flipSetB]
    rw [tB_eq_card, hset, Finset.card_empty]
  · rw [isLoop_iff]
    constructor
    · have hset : flipSetA (![false, true] : Challenge 2) ![true, false] = {0} := by
        ext j; fin_cases j <;> simp [mem_flipSetA]
      rw [tA_eq_card, hset, Finset.card_singleton]
      omega
    · have hset : flipSetB (![false, true] : Challenge 2) ![true, false] = {1} := by
        ext j; fin_cases j <;> simp [mem_flipSetB]
      rw [tB_eq_card, hset, Finset.card_singleton]
      omega
  · rw [capMatrix_two_val]; norm_num
  · rw [capMatrix_two_val]; norm_num

/-- Non-degenerate witness that `counterexampleStrategy` is genuinely challenge-dependent. -/
theorem counterexample_not_challengeIndependent :
    ¬ IsChallengeIndependent counterexampleStrategy.responses := by
  apply not_challengeIndependent_of_gt_pow
  rw [counterexampleStrategy_winProb]
  linarith [twoCopy_counterexample_lower_bound.2]

end Papers.arxiv_2608_00930
