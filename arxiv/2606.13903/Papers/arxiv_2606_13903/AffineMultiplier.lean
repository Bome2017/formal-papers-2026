module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyhaan Sarkar, "Degree-Four
   Vector-Coordinate SoS Cannot Detect the MUB Upper Bound", arXiv:2606.13903,
   https://arxiv.org/abs/2606.13903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13903.HaarMoments
public import Papers.arxiv_2606_13903.PseudoExpectation
public import Papers.arxiv_2606_13903.VectorSystem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# The Affine Haar Multiplier Bound

This module formalizes the affine-linear Haar multiplier estimate for independent Haar-random
orthonormal bases in `ℂ^d`, isolating the `L^2` operator-norm bound `‖p ↦ z q‖ ≤ 1 / d` for
`z = ⟨v_i^(k), v_j^(ℓ)⟩` with `k ≠ ℓ` on complex polynomials of total degree at most `1`.

1. **Affine-linear decomposition**: `constCoeff`, `linCoeff`, `conjCoeff`, and
   `eq_affine_decomp`, expressing every complex affine-linear coordinate polynomial `p`
   (`p.totalDegree ≤ 1`) as a constant plus linear and conjugate-linear combinations of the
   complex coordinate polynomials `coordPolyℂ` and `conjCoordPolyℂ`.
2. **One-column phase cancellation**: `integral_eq_zero_of_phase_mul`, showing that any
   function on `Fin m → Matrix.unitaryGroup (Fin d) ℂ` transforming with nonzero integer phase
   weight `(z : ℂ) ^ n` under column rotation by `z : Circle` integrates to `0`.
3. **Exact `L^2` norm for affine-linear polynomials**: `haarExpectationℂ_conj_mul_self`,
   `haarExpectation_rePoly_conj_mul_self_nonneg`, `haarExpectation_normSq_affine`, and the
   column-block lower bound `haarExpectation_normSq_affine_ge`.
4. **Exact cross-multiplier expectation and affine Haar multiplier bound**:
   `haarExpectationℂ_conj_mul_inner_mul_affine`, `affine_haar_multiplier_bound`, and
   `affine_haar_multiplier_l2_bound`.

## Main declarations

- `Papers.arxiv_2606_13903.constCoeff`, `Papers.arxiv_2606_13903.linCoeff`,
  `Papers.arxiv_2606_13903.conjCoeff`, `Papers.arxiv_2606_13903.eq_affine_decomp`.
- `Papers.arxiv_2606_13903.integral_eq_zero_of_phase_mul`.
- `Papers.arxiv_2606_13903.haarExpectationℂ_conj_mul_self`,
  `Papers.arxiv_2606_13903.haarExpectation_rePoly_conj_mul_self_nonneg`,
  `Papers.arxiv_2606_13903.haarExpectation_normSq_affine`,
  `Papers.arxiv_2606_13903.haarExpectation_normSq_affine_ge`.
- `Papers.arxiv_2606_13903.haarExpectationℂ_conj_mul_inner_mul_affine`,
  `Papers.arxiv_2606_13903.affine_haar_multiplier_bound`,
  `Papers.arxiv_2606_13903.affine_haar_multiplier_l2_bound`.

## Source correspondence

Formalizes Section 6 ("An affine Haar multiplier theorem", lines 272–420) of Shreyhaan Sarkar,
"Degree-Four Vector-Coordinate SoS Cannot Detect the MUB Upper Bound" (`arXiv:2606.13903`),
`mub_degree4_sos_lower_bound_arxiv_final.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13903

open MeasureTheory

/-! ### Affine-linear decomposition in complex coordinates -/

/-- Constant coefficient of a complex vector-coordinate polynomial. -/
def constCoeff {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) : ℂ :=
  p.coeff 0

/-- Definitional unfolding of `constCoeff`. -/
theorem constCoeff_def {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    constCoeff p = p.coeff 0 := rfl

/-- Complex coefficient of the linear coordinate `coordPolyℂ a b r` in `p`. -/
def linCoeff {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (a : Fin m) (b r : Fin d) : ℂ :=
  (1 / 2 : ℂ) *
    (p.coeff (Finsupp.single (a, b, r, 0) 1) -
      Complex.I * p.coeff (Finsupp.single (a, b, r, 1) 1))

/-- Definitional unfolding of `linCoeff`. -/
theorem linCoeff_def {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (a : Fin m) (b r : Fin d) :
    linCoeff p a b r =
      (1 / 2 : ℂ) *
        (p.coeff (Finsupp.single (a, b, r, 0) 1) -
          Complex.I * p.coeff (Finsupp.single (a, b, r, 1) 1)) := rfl

/-- Complex coefficient of the conjugate coordinate `conjCoordPolyℂ a b r` in `p`. -/
def conjCoeff {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (a : Fin m) (b r : Fin d) : ℂ :=
  (1 / 2 : ℂ) *
    (p.coeff (Finsupp.single (a, b, r, 0) 1) +
      Complex.I * p.coeff (Finsupp.single (a, b, r, 1) 1))

/-- Definitional unfolding of `conjCoeff`. -/
theorem conjCoeff_def {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (a : Fin m) (b r : Fin d) :
    conjCoeff p a b r =
      (1 / 2 : ℂ) *
        (p.coeff (Finsupp.single (a, b, r, 0) 1) +
          Complex.I * p.coeff (Finsupp.single (a, b, r, 1) 1)) := rfl

private theorem lin_add_conj_coordPolyℂ {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (a : Fin m) (b r : Fin d) :
    MvPolynomial.C (linCoeff p a b r) * coordPolyℂ a b r +
      MvPolynomial.C (conjCoeff p a b r) * conjCoordPolyℂ a b r =
      MvPolynomial.C (p.coeff (Finsupp.single (a, b, r, 0) 1)) * MvPolynomial.X (a, b, r, 0) +
        MvPolynomial.C (p.coeff (Finsupp.single (a, b, r, 1) 1)) * MvPolynomial.X (a, b, r, 1) := by
  have hsum : linCoeff p a b r + conjCoeff p a b r = p.coeff (Finsupp.single (a, b, r, 0) 1) := by
    rw [linCoeff_def, conjCoeff_def]
    ring
  have hdiff : Complex.I * (linCoeff p a b r - conjCoeff p a b r) =
      p.coeff (Finsupp.single (a, b, r, 1) 1) := by
    rw [linCoeff_def, conjCoeff_def]
    calc
      Complex.I *
          ((1 / 2 : ℂ) * (p.coeff (Finsupp.single (a, b, r, 0) 1) -
              Complex.I * p.coeff (Finsupp.single (a, b, r, 1) 1)) -
            (1 / 2 : ℂ) * (p.coeff (Finsupp.single (a, b, r, 0) 1) +
              Complex.I * p.coeff (Finsupp.single (a, b, r, 1) 1)))
        = -(Complex.I ^ 2) * p.coeff (Finsupp.single (a, b, r, 1) 1) := by ring
      _ = p.coeff (Finsupp.single (a, b, r, 1) 1) := by rw [Complex.I_sq]; ring
  have hcoord : coordPolyℂ a b r =
      MvPolynomial.X (a, b, r, 0) + MvPolynomial.C Complex.I * MvPolynomial.X (a, b, r, 1) := by
    rw [coordPolyℂ_def, reVar_def, imVar_def, MvPolynomial.map_X, MvPolynomial.map_X]
  have hconj : conjCoordPolyℂ a b r =
      MvPolynomial.X (a, b, r, 0) - MvPolynomial.C Complex.I * MvPolynomial.X (a, b, r, 1) := by
    rw [conjCoordPolyℂ_def, reVar_def, imVar_def, MvPolynomial.map_X, MvPolynomial.map_X]
  rw [← hsum, ← hdiff, hcoord, hconj]
  simp only [map_add, map_sub, map_mul]
  ring

private theorem finsupp_single_or_zero_of_sum_le_one {σ : Type*} {s : σ →₀ ℕ}
    (hs : s.sum (fun _ e ↦ e) ≤ 1) :
    s = 0 ∨ ∃ idx : σ, s = Finsupp.single idx 1 := by
  classical
  by_cases h0 : s = 0
  · exact Or.inl h0
  · right
    have hpos : 0 < s.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr h0)
    have hcard_le : s.support.card ≤ 1 := by
      have hsum : s.support.card ≤ ∑ idx ∈ s.support, s idx := by
        simpa [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun idx hidx ↦
            Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hidx))
      exact hsum.trans hs
    have hcard : s.support.card = 1 := le_antisymm hcard_le hpos
    obtain ⟨idx, hidx⟩ := Finset.card_eq_one.mp hcard
    refine ⟨idx, ?_⟩
    have hsidx : s idx = 1 := by
      have h1 : 1 ≤ s idx := by
        have hmem : idx ∈ s.support := by simp [hidx]
        exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
      have hle : s idx ≤ 1 := by
        have hsum : s.sum (fun _ e ↦ e) = s idx := by
          simp [Finsupp.sum, hidx]
        exact hsum ▸ hs
      exact le_antisymm hle h1
    ext j
    by_cases hj : j = idx
    · subst hj
      simp [hsidx]
    · have hnot : j ∉ s.support := by simp [hidx, hj]
      simp [Finsupp.notMem_support_iff.mp hnot, hj]

/-- Every complex affine-linear vector-coordinate polynomial decomposes uniquely into a constant
term plus linear and conjugate-linear combinations of `coordPolyℂ` and `conjCoordPolyℂ`. -/
theorem eq_affine_decomp {m d : ℕ} {p : MvPolynomial (CoordIdx m d) ℂ}
    (hp : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (constCoeff p) +
      ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
        (MvPolynomial.C (linCoeff p a b r) * coordPolyℂ a b r +
          MvPolynomial.C (conjCoeff p a b r) * conjCoordPolyℂ a b r) := by
  classical
  have hsum_eq :
      (∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
          (MvPolynomial.C (linCoeff p a b r) * coordPolyℂ a b r +
            MvPolynomial.C (conjCoeff p a b r) * conjCoordPolyℂ a b r)) =
        ∑ idx : CoordIdx m d,
          MvPolynomial.C (p.coeff (Finsupp.single idx 1)) * MvPolynomial.X idx := by
    simp_rw [lin_add_conj_coordPolyℂ]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.sum_univ_two]
  rw [hsum_eq]
  ext s
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, constCoeff_def, MvPolynomial.coeff_C,
    MvPolynomial.coeff_sum]
  have hterm : ∀ idx : CoordIdx m d,
      (MvPolynomial.C (p.coeff (Finsupp.single idx 1)) * MvPolynomial.X idx).coeff s =
        if Finsupp.single idx 1 = s then p.coeff (Finsupp.single idx 1) else 0 := by
    intro idx
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hs0 : s = 0
  · subst hs0
    simp [Finsupp.single_eq_zero]
  · simp only [Ne.symm hs0, ↓reduceIte, zero_add]
    by_cases hsingle : ∃ idx : CoordIdx m d, s = Finsupp.single idx 1
    · obtain ⟨idx₀, rfl⟩ := hsingle
      rw [Finset.sum_eq_single idx₀]
      · simp
      · intro idx _ hne
        simp [Finsupp.single_left_injective one_ne_zero |>.ne hne]
      · intro hnot
        exact (hnot (Finset.mem_univ idx₀)).elim
    · have hsum0 : (∑ idx : CoordIdx m d,
          if Finsupp.single idx 1 = s then p.coeff (Finsupp.single idx 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        split_ifs with heq
        · exact (hsingle ⟨idx, heq.symm⟩).elim
        · rfl
      rw [hsum0]
      by_contra hp0
      have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hp0
      have hsle : s.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hmem).trans hp
      rcases finsupp_single_or_zero_of_sum_le_one hsle with h0 | h1
      · exact hs0 h0
      · exact hsingle h1

/-! ### Column phase cancellation and single/pair Haar factorization -/

/-- If `f` transforms by `(z : ℂ) ^ n` (`n ≠ 0`) under phase rotation of column `(a₀, b₀)` by
`z : Circle`, then its Haar expectation vanishes. -/
theorem integral_eq_zero_of_phase_mul {m d : ℕ}
    (f : (Fin m → Matrix.unitaryGroup (Fin d) ℂ) → ℂ)
    (a₀ : Fin m) (b₀ : Fin d) (n : ℤ) (hn : n ≠ 0)
    (hphase : ∀ (z : Circle) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ),
      f (phaseRotate (fun a b ↦ if a = a₀ ∧ b = b₀ then z else 1) U) = (z : ℂ) ^ n * f U) :
    ∫ U, f U ∂unitaryProdMeasure m d = 0 := by
  let w : Circle := Circle.exp (Real.pi / (n : ℝ))
  have hwn : (w : ℂ) ^ n = -1 := by
    have hn_real : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hmul : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hn_real
    have hpow : w ^ n = Circle.exp Real.pi := by
      dsimp [w]
      rw [← Circle.exp_intCast_mul, hmul]
    rw [← Circle.coe_zpow, hpow, Circle.coe_exp]
    exact Complex.exp_pi_mul_I
  let θ : Fin m → Fin d → Circle := fun a b ↦ if a = a₀ ∧ b = b₀ then w else 1
  have hrot :
      ∫ U, f (phaseRotate θ U) ∂unitaryProdMeasure m d =
        ∫ U, f U ∂unitaryProdMeasure m d :=
    integral_phaseRotate_eq θ f
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦ f (phaseRotate θ U)) =
      fun U ↦ (w : ℂ) ^ n * f U := by
    funext U
    exact hphase w U
  have hfactor :
      ∫ U, f (phaseRotate θ U) ∂unitaryProdMeasure m d =
        (w : ℂ) ^ n * ∫ U, f U ∂unitaryProdMeasure m d := by
    rw [hfun, integral_const_mul]
  have heq :
      -∫ U, f U ∂unitaryProdMeasure m d = ∫ U, f U ∂unitaryProdMeasure m d := by
    rw [← neg_one_mul, ← hwn, ← hfactor, hrot]
  have h2 : (2 : ℂ) * ∫ U, f U ∂unitaryProdMeasure m d = 0 := by
    linear_combination -heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integral_unitaryProdMeasure_single {m d : ℕ} (a : Fin m)
    (g : Matrix.unitaryGroup (Fin d) ℂ → ℂ) :
    ∫ U, g (U a) ∂unitaryProdMeasure m d =
      ∫ V, g V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) := by
  let F : Fin m → Matrix.unitaryGroup (Fin d) ℂ → ℂ := fun m' V ↦ if m' = a then g V else 1
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦ g (U a)) =
      fun U ↦ ∏ m' : Fin m, F m' (U m') := by
    funext U
    rw [← Finset.mul_prod_erase Finset.univ (fun m' ↦ F m' (U m')) (Finset.mem_univ a)]
    have hrest : ∏ m' ∈ Finset.univ.erase a, F m' (U m') = 1 := by
      refine Finset.prod_eq_one fun m' hm' ↦ ?_
      simp [F, (Finset.mem_erase.mp hm').1]
    simp [F, hrest]
  rw [hfun, unitaryProdMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun m' ↦ ∫ V, F m' V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ))
    (Finset.mem_univ a)]
  have hrest :
      ∏ m' ∈ Finset.univ.erase a,
        ∫ V, F m' V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) = 1 := by
    refine Finset.prod_eq_one fun m' hm' ↦ ?_
    have hm'a : m' ≠ a := (Finset.mem_erase.mp hm').1
    have h1 : (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦ F m' V) = fun _ ↦ (1 : ℂ) := by
      funext V
      simp [F, hm'a]
    rw [h1, integral_const, probReal_univ, one_smul]
  rw [hrest, mul_one]
  simp [F]

private lemma integral_unitaryProdMeasure_pair {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ)
    (g₁ g₂ : Matrix.unitaryGroup (Fin d) ℂ → ℂ) :
    ∫ U, g₁ (U k) * g₂ (U ℓ) ∂unitaryProdMeasure m d =
      (∫ V, g₁ V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) *
        (∫ V, g₂ V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) := by
  let F : Fin m → Matrix.unitaryGroup (Fin d) ℂ → ℂ :=
    fun m' V ↦ if m' = k then g₁ V else if m' = ℓ then g₂ V else 1
  have hℓ_mem : ℓ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkℓ.symm, Finset.mem_univ ℓ⟩
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦ g₁ (U k) * g₂ (U ℓ)) =
      fun U ↦ ∏ m' : Fin m, F m' (U m') := by
    funext U
    rw [← Finset.mul_prod_erase Finset.univ (fun m' ↦ F m' (U m')) (Finset.mem_univ k)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun m' ↦ F m' (U m')) hℓ_mem]
    have hrest : ∏ m' ∈ (Finset.univ.erase k).erase ℓ, F m' (U m') = 1 := by
      refine Finset.prod_eq_one fun m' hm' ↦ ?_
      have hm'ℓ : m' ≠ ℓ := (Finset.mem_erase.mp hm').1
      have hm'k : m' ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
      simp [F, hm'k, hm'ℓ]
    rw [hrest, mul_one]
    simp [F, hkℓ.symm]
  rw [hfun, unitaryProdMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun m' ↦ ∫ V, F m' V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ))
    (Finset.mem_univ k)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase k)
    (fun m' ↦ ∫ V, F m' V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) hℓ_mem]
  have hrest :
      ∏ m' ∈ (Finset.univ.erase k).erase ℓ,
        ∫ V, F m' V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) = 1 := by
    refine Finset.prod_eq_one fun m' hm' ↦ ?_
    have hm'ℓ : m' ≠ ℓ := (Finset.mem_erase.mp hm').1
    have hm'k : m' ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
    have h1 : (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦ F m' V) = fun _ ↦ (1 : ℂ) := by
      funext V
      simp [F, hm'k, hm'ℓ]
    rw [h1, integral_const, probReal_univ, one_smul]
  rw [hrest, mul_one]
  have hk_eq : (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦ F k V) = g₁ := by
    funext V
    simp [F]
  have hℓ_eq : (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦ F ℓ V) = g₂ := by
    funext V
    simp [F, hkℓ.symm]
  rw [hk_eq, hℓ_eq]

/-! ### Orthogonal affine block decomposition on Haar unitary columns -/

private def affinePiece {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    Option (Fin m × Fin d × Bool) → (Fin m → Matrix.unitaryGroup (Fin d) ℂ) → ℂ
  | none, _ => constCoeff p
  | some (a, b, true), U => ∑ r : Fin d, linCoeff p a b r * unitaryCols U a b r
  | some (a, b, false), U => ∑ r : Fin d, conjCoeff p a b r * star (unitaryCols U a b r)

private def affinePiecePoly {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    Option (Fin m × Fin d × Bool) → MvPolynomial (CoordIdx m d) ℂ
  | none => MvPolynomial.C (constCoeff p)
  | some (a, b, true) => ∑ r : Fin d, MvPolynomial.C (linCoeff p a b r) * coordPolyℂ a b r
  | some (a, b, false) => ∑ r : Fin d, MvPolynomial.C (conjCoeff p a b r) * conjCoordPolyℂ a b r

private lemma eval_affinePiecePoly {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (B : Option (Fin m × Fin d × Bool)) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) (affinePiecePoly p B) =
      affinePiece p B U := by
  rcases B with _ | ⟨a, b, s⟩
  · simp [affinePiecePoly, affinePiece]
  · cases s <;> simp [affinePiecePoly, affinePiece]

private def blockPhaseExp {m d : ℕ} (a₀ : Fin m) (b₀ : Fin d) :
    Option (Fin m × Fin d × Bool) → ℤ
  | none => 0
  | some (a, b, s) => if a = a₀ ∧ b = b₀ then (if s then 1 else -1) else 0

private lemma integrable_affinePiece_mul_affinePiece {m d : ℕ}
    (p q : MvPolynomial (CoordIdx m d) ℂ) (B₁ B₂ : Option (Fin m × Fin d × Bool)) :
    Integrable (fun U ↦ star (affinePiece p B₁ U) * affinePiece q B₂ U)
      (unitaryProdMeasure m d) := by
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      star (affinePiece p B₁ U) * affinePiece q B₂ U) =
      fun U ↦ MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U))
        (conjPoly (affinePiecePoly p B₁) * affinePiecePoly q B₂) := by
    funext U
    simp [map_mul, eval_conjPoly_of_real, eval_affinePiecePoly]
  rw [hfun]
  exact integrable_eval_unitaryColsℂ _

private lemma integrable_affinePiece_mul_inner_mul_affinePiece {m d : ℕ}
    (p q : MvPolynomial (CoordIdx m d) ℂ) (k ℓ : Fin m) (i j : Fin d)
    (B₁ B₂ : Option (Fin m × Fin d × Bool)) :
    Integrable (fun U ↦ star (affinePiece p B₁ U) *
        (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q B₂ U)
      (unitaryProdMeasure m d) := by
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      star (affinePiece p B₁ U) *
        (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q B₂ U) =
      fun U ↦ MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U))
        (conjPoly (affinePiecePoly p B₁) * innerPolyℂ k i ℓ j * affinePiecePoly q B₂) := by
    funext U
    simp [map_mul, eval_conjPoly_of_real, eval_innerPolyℂ, eval_affinePiecePoly]
  rw [hfun]
  exact integrable_eval_unitaryColsℂ _

private lemma integrable_const_mul_conj_entry_mul_entry {m d : ℕ} (c : ℂ) (a : Fin m)
    (b r s : Fin d) :
    Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      c * (star ((U a : Matrix (Fin d) (Fin d) ℂ) r b) *
        (U a : Matrix (Fin d) (Fin d) ℂ) s b)) (unitaryProdMeasure m d) := by
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      c * (star ((U a : Matrix (Fin d) (Fin d) ℂ) r b) *
        (U a : Matrix (Fin d) (Fin d) ℂ) s b)) =
      fun U ↦ MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U))
        (MvPolynomial.C c * (conjCoordPolyℂ a b r * coordPolyℂ a b s)) := by
    funext U
    simp [← unitaryCols_apply]
  rw [hfun]
  exact integrable_eval_unitaryColsℂ _

private lemma integrable_const_mul_entry_mul_conj_entry {m d : ℕ} (c : ℂ) (a : Fin m)
    (b r s : Fin d) :
    Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      c * ((U a : Matrix (Fin d) (Fin d) ℂ) r b *
        star ((U a : Matrix (Fin d) (Fin d) ℂ) s b))) (unitaryProdMeasure m d) := by
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      c * ((U a : Matrix (Fin d) (Fin d) ℂ) r b *
        star ((U a : Matrix (Fin d) (Fin d) ℂ) s b))) =
      fun U ↦ MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U))
        (MvPolynomial.C c * (coordPolyℂ a b r * conjCoordPolyℂ a b s)) := by
    funext U
    simp [← unitaryCols_apply]
  rw [hfun]
  exact integrable_eval_unitaryColsℂ _

private lemma eval_eq_sum_affinePiece {m d : ℕ} {p : MvPolynomial (CoordIdx m d) ℂ}
    (hp : p.totalDegree ≤ 1) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p =
      ∑ B : Option (Fin m × Fin d × Bool), affinePiece p B U := by
  conv_lhs => rw [eq_affine_decomp hp]
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, eval_coordPolyℂ,
    eval_conjCoordPolyℂ]
  rw [Fintype.sum_option]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_bool]
  dsimp [affinePiece]
  rw [← Finset.sum_add_distrib]

private lemma star_circle_coe (z : Circle) : star (z : ℂ) = (z : ℂ) ^ (-1 : ℤ) := by
  rw [zpow_neg_one]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

private lemma star_circle_zpow (z : Circle) (n : ℤ) :
    star ((z : ℂ) ^ n) = (z : ℂ) ^ (-n) := by
  rw [star_zpow₀, star_circle_coe, ← zpow_mul, neg_one_mul]

private lemma unitaryCols_phaseRotate_single {m d : ℕ} (a₀ a : Fin m) (b₀ b r : Fin d)
    (z : Circle) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryCols (phaseRotate (fun x y ↦ if x = a₀ ∧ y = b₀ then z else 1) U) a b r =
      (z : ℂ) ^ (if a = a₀ ∧ b = b₀ then (1 : ℤ) else 0) * unitaryCols U a b r := by
  rw [unitaryCols_phaseRotate]
  split_ifs with h
  · simp
  · simp

private lemma affinePiece_phaseRotate {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (B : Option (Fin m × Fin d × Bool)) (a₀ : Fin m) (b₀ : Fin d) (z : Circle)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    affinePiece p B (phaseRotate (fun a b ↦ if a = a₀ ∧ b = b₀ then z else 1) U) =
      (z : ℂ) ^ blockPhaseExp a₀ b₀ B * affinePiece p B U := by
  rcases B with _ | ⟨a, b, s⟩
  · simp [affinePiece, blockPhaseExp]
  · cases s
    · simp only [affinePiece, blockPhaseExp, unitaryCols_phaseRotate_single, star_mul',
        star_circle_zpow]
      trans (z : ℂ) ^ (-(if a = a₀ ∧ b = b₀ then (1 : ℤ) else 0)) *
          ∑ r : Fin d, conjCoeff p a b r * star (unitaryCols U a b r)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      · by_cases h : a = a₀ ∧ b = b₀ <;> simp [h]
    · simp only [affinePiece, blockPhaseExp, unitaryCols_phaseRotate_single]
      trans (z : ℂ) ^ (if a = a₀ ∧ b = b₀ then (1 : ℤ) else 0) *
          ∑ r : Fin d, linCoeff p a b r * unitaryCols U a b r
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      · rfl

private lemma inner_unitaryCols_phaseRotate {m d : ℕ} (k ℓ : Fin m) (i j : Fin d)
    (a₀ : Fin m) (b₀ : Fin d) (z : Circle) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    (star (unitaryCols (phaseRotate (fun a b ↦ if a = a₀ ∧ b = b₀ then z else 1) U) k i) ⬝ᵥ
        unitaryCols (phaseRotate (fun a b ↦ if a = a₀ ∧ b = b₀ then z else 1) U) ℓ j) =
      (z : ℂ) ^ (-(if k = a₀ ∧ i = b₀ then (1 : ℤ) else 0) +
          (if ℓ = a₀ ∧ j = b₀ then (1 : ℤ) else 0)) *
        (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) := by
  simp only [dotProduct, Pi.star_apply, unitaryCols_phaseRotate_single, star_mul',
    star_circle_zpow]
  rw [zpow_add₀ (Circle.coe_ne_zero z), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma exists_blockPhaseExp_ne_of_ne {m d : ℕ} {B₁ B₂ : Option (Fin m × Fin d × Bool)}
    (hB : B₁ ≠ B₂) :
    ∃ a₀ : Fin m, ∃ b₀ : Fin d, blockPhaseExp a₀ b₀ B₂ - blockPhaseExp a₀ b₀ B₁ ≠ 0 := by
  rcases B₁ with _ | ⟨a₁, b₁, s₁⟩ <;> rcases B₂ with _ | ⟨a₂, b₂, s₂⟩
  · exact (hB rfl).elim
  · refine ⟨a₂, b₂, ?_⟩
    cases s₂ <;> simp [blockPhaseExp]
  · refine ⟨a₁, b₁, ?_⟩
    cases s₁ <;> simp [blockPhaseExp]
  · by_cases hab : a₁ = a₂ ∧ b₁ = b₂
    · rcases hab with ⟨rfl, rfl⟩
      have hs : s₁ ≠ s₂ := fun hs ↦ hB (by subst hs; rfl)
      refine ⟨a₁, b₁, ?_⟩
      cases s₁ <;> cases s₂ <;> simp_all [blockPhaseExp]
    · refine ⟨a₁, b₁, ?_⟩
      have hba : ¬ (a₂ = a₁ ∧ b₂ = b₁) := fun h ↦ hab ⟨h.1.symm, h.2.symm⟩
      cases s₁ <;> simp [blockPhaseExp, hba]

private lemma integral_affinePiece_off_diag {m d : ℕ} (p q : MvPolynomial (CoordIdx m d) ℂ)
    {B₁ B₂ : Option (Fin m × Fin d × Bool)} (hB : B₁ ≠ B₂) :
    ∫ U, star (affinePiece p B₁ U) * affinePiece q B₂ U ∂unitaryProdMeasure m d = 0 := by
  obtain ⟨a₀, b₀, hne⟩ := exists_blockPhaseExp_ne_of_ne hB
  refine integral_eq_zero_of_phase_mul _ a₀ b₀
    (blockPhaseExp a₀ b₀ B₂ - blockPhaseExp a₀ b₀ B₁) hne fun z U ↦ ?_
  rw [affinePiece_phaseRotate, affinePiece_phaseRotate, star_mul', star_circle_zpow]
  rw [zpow_sub₀ (Circle.coe_ne_zero z), zpow_neg]
  ring

private lemma integral_affinePiece_lin_diag {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (a : Fin m) (b : Fin d) :
    ∫ U, star (affinePiece p (some (a, b, true)) U) *
        affinePiece p (some (a, b, true)) U ∂unitaryProdMeasure m d =
      (1 / (d : ℂ)) * ∑ r : Fin d, (Complex.normSq (linCoeff p a b r) : ℂ) := by
  have hfun :
      (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
          star (affinePiece p (some (a, b, true)) U) * affinePiece p (some (a, b, true)) U) =
        fun U ↦ ∑ r : Fin d, ∑ s : Fin d,
          (star (linCoeff p a b r) * linCoeff p a b s) *
            (star ((U a : Matrix (Fin d) (Fin d) ℂ) r b) *
              (U a : Matrix (Fin d) (Fin d) ℂ) s b) := by
    funext U
    simp only [affinePiece, unitaryCols_apply, star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hfun]
  have hint : ∀ r s : Fin d,
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        (star (linCoeff p a b r) * linCoeff p a b s) *
          (star ((U a : Matrix (Fin d) (Fin d) ℂ) r b) *
            (U a : Matrix (Fin d) (Fin d) ℂ) s b))
        (unitaryProdMeasure m d) := fun r s ↦
    integrable_const_mul_conj_entry_mul_entry _ a b r s
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint r s]
  have hswap :
      (∑ r : Fin d, ∫ U, ∑ s : Fin d,
          (star (linCoeff p a b r) * linCoeff p a b s) *
            (star ((U a : Matrix (Fin d) (Fin d) ℂ) r b) *
              (U a : Matrix (Fin d) (Fin d) ℂ) s b)
          ∂unitaryProdMeasure m d) =
        ∑ r : Fin d, ∑ s : Fin d,
          (star (linCoeff p a b r) * linCoeff p a b s) *
            ∫ U, star ((U a : Matrix (Fin d) (Fin d) ℂ) r b) *
              (U a : Matrix (Fin d) (Fin d) ℂ) s b
              ∂unitaryProdMeasure m d := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ hint r s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact integral_const_mul _ _
  rw [hswap]
  have hsingle : ∀ r s : Fin d,
      (∫ U, star ((U a : Matrix (Fin d) (Fin d) ℂ) r b) *
          (U a : Matrix (Fin d) (Fin d) ℂ) s b ∂unitaryProdMeasure m d) =
        if r = s then 1 / (d : ℂ) else 0 := fun r s ↦ by
    have hs := integral_unitaryProdMeasure_single a
      (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
        star ((V : Matrix (Fin d) (Fin d) ℂ) r b) * (V : Matrix (Fin d) (Fin d) ℂ) s b)
    rw [integral_unitaryGroup_conj_mul_entry] at hs
    exact hs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [hsingle]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    rw [mul_comm (star (linCoeff p a b r)), Complex.star_def, Complex.mul_conj]
    ring
  · intro s _ hrs
    simp [hrs.symm]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

private lemma integral_affinePiece_conj_diag {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (a : Fin m) (b : Fin d) :
    ∫ U, star (affinePiece p (some (a, b, false)) U) *
        affinePiece p (some (a, b, false)) U ∂unitaryProdMeasure m d =
      (1 / (d : ℂ)) * ∑ r : Fin d, (Complex.normSq (conjCoeff p a b r) : ℂ) := by
  have hfun :
      (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
          star (affinePiece p (some (a, b, false)) U) * affinePiece p (some (a, b, false)) U) =
        fun U ↦ ∑ r : Fin d, ∑ s : Fin d,
          (star (conjCoeff p a b r) * conjCoeff p a b s) *
            ((U a : Matrix (Fin d) (Fin d) ℂ) r b *
              star ((U a : Matrix (Fin d) (Fin d) ℂ) s b)) := by
    funext U
    simp only [affinePiece, unitaryCols_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hfun]
  have hint : ∀ r s : Fin d,
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        (star (conjCoeff p a b r) * conjCoeff p a b s) *
          ((U a : Matrix (Fin d) (Fin d) ℂ) r b *
            star ((U a : Matrix (Fin d) (Fin d) ℂ) s b)))
        (unitaryProdMeasure m d) := fun r s ↦
    integrable_const_mul_entry_mul_conj_entry _ a b r s
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint r s]
  have hswap :
      (∑ r : Fin d, ∫ U, ∑ s : Fin d,
          (star (conjCoeff p a b r) * conjCoeff p a b s) *
            ((U a : Matrix (Fin d) (Fin d) ℂ) r b *
              star ((U a : Matrix (Fin d) (Fin d) ℂ) s b))
          ∂unitaryProdMeasure m d) =
        ∑ r : Fin d, ∑ s : Fin d,
          (star (conjCoeff p a b r) * conjCoeff p a b s) *
            ∫ U, (U a : Matrix (Fin d) (Fin d) ℂ) r b *
              star ((U a : Matrix (Fin d) (Fin d) ℂ) s b)
              ∂unitaryProdMeasure m d := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ hint r s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact integral_const_mul _ _
  rw [hswap]
  have hsingle : ∀ r s : Fin d,
      (∫ U, (U a : Matrix (Fin d) (Fin d) ℂ) r b *
          star ((U a : Matrix (Fin d) (Fin d) ℂ) s b) ∂unitaryProdMeasure m d) =
        if r = s then 1 / (d : ℂ) else 0 := fun r s ↦ by
    have hs := integral_unitaryProdMeasure_single a
      (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
        (V : Matrix (Fin d) (Fin d) ℂ) r b * star ((V : Matrix (Fin d) (Fin d) ℂ) s b))
    rw [integral_unitaryGroup_entry_mul_conj b b r s] at hs
    simpa using hs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [hsingle]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    rw [mul_comm (star (conjCoeff p a b r)), Complex.star_def, Complex.mul_conj]
    ring
  · intro s _ hrs
    simp [hrs.symm]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

/-! ### Exact `L^2` norm formula for affine-linear polynomials -/

/-- The complex Haar expectation of `conjPoly p * p` equals its real Haar expectation cast to
`ℂ`. -/
theorem haarExpectationℂ_conj_mul_self {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    haarExpectationℂ (conjPoly p * p) = (haarExpectation (rePoly (conjPoly p * p)) : ℂ) := by
  apply Complex.ext
  · rw [haarExpectationℂ_rePoly, Complex.ofReal_re]
  · rw [haarExpectationℂ_imPoly, Complex.ofReal_im, haarExpectation_def]
    have hzero : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        MvPolynomial.eval (vecCoords (unitaryCols U)) (imPoly (conjPoly p * p)) = 0 := fun U ↦ by
      rw [eval_imPoly_of_real, map_mul, eval_conjPoly_of_real]
      change (star (MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p) *
        MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p).im = 0
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    simp_rw [hzero, integral_zero]

/-- The real Haar expectation of `rePoly (conjPoly p * p)` is nonnegative. -/
theorem haarExpectation_rePoly_conj_mul_self_nonneg {m d : ℕ}
    (p : MvPolynomial (CoordIdx m d) ℂ) :
    0 ≤ haarExpectation (rePoly (conjPoly p * p)) := by
  rw [haarExpectation_def]
  refine integral_nonneg fun U ↦ ?_
  rw [eval_rePoly_of_real, map_mul, eval_conjPoly_of_real]
  change 0 ≤ (star (MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p) *
    MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p).re
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Exact `L^2` norm squared formula for any affine-linear complex coordinate polynomial `p`:
`𝔼|p|^2 = |c_0|^2 + (1 / d) ∑_{a, b, r} (|lin_{a,b,r}|^2 + |conj_{a,b,r}|^2)`. -/
theorem haarExpectation_normSq_affine {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ)
    (hp : p.totalDegree ≤ 1) :
    haarExpectation (rePoly (conjPoly p * p)) =
      Complex.normSq (constCoeff p) +
        (1 / (d : ℝ)) * ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
          (Complex.normSq (linCoeff p a b r) + Complex.normSq (conjCoeff p a b r)) := by
  have hC :
      haarExpectationℂ (conjPoly p * p) =
        ((Complex.normSq (constCoeff p) +
          (1 / (d : ℝ)) * ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
            (Complex.normSq (linCoeff p a b r) + Complex.normSq (conjCoeff p a b r)) : ℝ) : ℂ) := by
    rw [haarExpectationℂ_def]
    have hfun :
        (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
            MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) (conjPoly p * p)) =
          fun U ↦ ∑ B₁ : Option (Fin m × Fin d × Bool), ∑ B₂ : Option (Fin m × Fin d × Bool),
            star (affinePiece p B₁ U) * affinePiece p B₂ U := by
      funext U
      rw [map_mul, eval_conjPoly_of_real]
      change star (MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p) *
        MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p = _
      rw [eval_eq_sum_affinePiece hp U, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B₁ _ ↦ ?_
      rw [Finset.mul_sum]
    have hint : ∀ B₁ B₂ : Option (Fin m × Fin d × Bool),
        Integrable (fun U ↦ star (affinePiece p B₁ U) * affinePiece p B₂ U)
          (unitaryProdMeasure m d) := fun B₁ B₂ ↦
      integrable_affinePiece_mul_affinePiece p p B₁ B₂
    rw [hfun, integral_finsetSum _ fun B₁ _ ↦ integrable_finsetSum _ fun B₂ _ ↦ hint B₁ B₂]
    have hswap :
        (∑ B₁ : Option (Fin m × Fin d × Bool),
            ∫ U, ∑ B₂ : Option (Fin m × Fin d × Bool),
              star (affinePiece p B₁ U) * affinePiece p B₂ U ∂unitaryProdMeasure m d) =
          ∑ B : Option (Fin m × Fin d × Bool),
            ∫ U, star (affinePiece p B U) * affinePiece p B U ∂unitaryProdMeasure m d := by
      refine Finset.sum_congr rfl fun B₁ _ ↦ ?_
      rw [integral_finsetSum _ fun B₂ _ ↦ hint B₁ B₂]
      rw [Finset.sum_eq_single B₁]
      · intro B₂ _ hne
        exact integral_affinePiece_off_diag p p hne.symm
      · intro hnot
        exact (hnot (Finset.mem_univ B₁)).elim
    rw [hswap, Fintype.sum_option]
    have hnone :
        (∫ U, star (affinePiece p none U) * affinePiece p none U ∂unitaryProdMeasure m d) =
          (Complex.normSq (constCoeff p) : ℂ) := by
      simp only [affinePiece, integral_const, probReal_univ, one_smul]
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hnone]
    have hsome :
        (∑ x : Fin m × Fin d × Bool,
            ∫ U, star (affinePiece p (some x) U) * affinePiece p (some x) U
              ∂unitaryProdMeasure m d) =
          ((1 / (d : ℝ)) * ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
            (Complex.normSq (linCoeff p a b r) + Complex.normSq (conjCoeff p a b r)) : ℂ) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : Fin m,
          (∑ x : Fin d × Bool,
              ∫ U, star (affinePiece p (some (a, x)) U) * affinePiece p (some (a, x)) U
                ∂unitaryProdMeasure m d) =
            (1 / (d : ℂ)) * ∑ b : Fin d, ∑ r : Fin d,
              ((Complex.normSq (linCoeff p a b r) : ℂ) +
                (Complex.normSq (conjCoeff p a b r) : ℂ)) := fun a ↦ by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool, integral_affinePiece_lin_diag, integral_affinePiece_conj_diag,
          ← mul_add, ← Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [hinner, ← Finset.mul_sum]
      push_cast
      rfl
    rw [hsome]
    push_cast
    rfl
  rw [haarExpectationℂ_conj_mul_self] at hC
  exact Complex.ofReal_injective hC

/-- Column-block lower bound on `𝔼|p|^2` for affine-linear `p`: retaining only the `linCoeff`
contribution on column `(ℓ, j)` and the `conjCoeff` contribution on column `(k, i)`. -/
theorem haarExpectation_normSq_affine_ge {m d : ℕ} {p : MvPolynomial (CoordIdx m d) ℂ}
    (hp : p.totalDegree ≤ 1) (k ℓ : Fin m) (i j : Fin d) :
    (1 / (d : ℝ)) *
        ((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
          ∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) ≤
      haarExpectation (rePoly (conjPoly p * p)) := by
  rw [haarExpectation_normSq_affine p hp]
  have hlin : (∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) ≤
      ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d, Complex.normSq (linCoeff p a b r) := by
    refine le_trans ?_ (Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ ℓ))
    exact Finset.single_le_sum
      (fun b _ ↦ Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ j)
  have hconj : (∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) ≤
      ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d, Complex.normSq (conjCoeff p a b r) := by
    refine le_trans ?_ (Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ k))
    exact Finset.single_le_sum
      (fun b _ ↦ Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ i)
  have hsplit :
      (∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
          (Complex.normSq (linCoeff p a b r) + Complex.normSq (conjCoeff p a b r))) =
        (∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d, Complex.normSq (linCoeff p a b r)) +
          (∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d, Complex.normSq (conjCoeff p a b r)) := by
    simp_rw [Finset.sum_add_distrib]
  have hsum_le :
      (∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
          (∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) ≤
        ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
          (Complex.normSq (linCoeff p a b r) + Complex.normSq (conjCoeff p a b r)) := by
    rw [hsplit]
    exact add_le_add hlin hconj
  have hd_nonneg : 0 ≤ (1 / (d : ℝ)) := by positivity
  calc
    (1 / (d : ℝ)) *
        ((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
          ∑ r : Fin d, Complex.normSq (conjCoeff p k i r))
      ≤ (1 / (d : ℝ)) * ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
          (Complex.normSq (linCoeff p a b r) + Complex.normSq (conjCoeff p a b r)) :=
        mul_le_mul_of_nonneg_left hsum_le hd_nonneg
    _ ≤ Complex.normSq (constCoeff p) +
          (1 / (d : ℝ)) * ∑ a : Fin m, ∑ b : Fin d, ∑ r : Fin d,
            (Complex.normSq (linCoeff p a b r) + Complex.normSq (conjCoeff p a b r)) :=
        le_add_of_nonneg_left (Complex.normSq_nonneg _)

/-! ### Exact cross-multiplier expectation and affine Haar multiplier bound -/

private lemma blockPhaseExp_eq_one_iff {m d : ℕ} (a₀ : Fin m) (b₀ : Fin d)
    (B : Option (Fin m × Fin d × Bool)) :
    blockPhaseExp a₀ b₀ B = 1 ↔ B = some (a₀, b₀, true) := by
  rcases B with _ | ⟨a, b, s⟩
  · simp [blockPhaseExp]
  · cases s <;> by_cases h : a = a₀ ∧ b = b₀
    · simp [blockPhaseExp, h]
    · simp [blockPhaseExp, h]
    · rcases h with ⟨rfl, rfl⟩
      simp [blockPhaseExp]
    · simp [blockPhaseExp, h]

private lemma blockPhaseExp_eq_neg_one_iff {m d : ℕ} (a₀ : Fin m) (b₀ : Fin d)
    (B : Option (Fin m × Fin d × Bool)) :
    blockPhaseExp a₀ b₀ B = -1 ↔ B = some (a₀, b₀, false) := by
  rcases B with _ | ⟨a, b, s⟩
  · simp [blockPhaseExp]
  · cases s <;> by_cases h : a = a₀ ∧ b = b₀
    · rcases h with ⟨rfl, rfl⟩
      simp [blockPhaseExp]
    · simp [blockPhaseExp, h]
    · simp [blockPhaseExp, h]
    · simp [blockPhaseExp, h]

private lemma blockPhaseExp_le_one {m d : ℕ} (a₀ : Fin m) (b₀ : Fin d)
    (B : Option (Fin m × Fin d × Bool)) :
    -1 ≤ blockPhaseExp a₀ b₀ B ∧ blockPhaseExp a₀ b₀ B ≤ 1 := by
  rcases B with _ | ⟨a, b, s⟩
  · simp [blockPhaseExp]
  · cases s <;> by_cases h : a = a₀ ∧ b = b₀ <;> simp [blockPhaseExp, h]

private lemma exists_cross_phase_ne_zero {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ) (i j : Fin d)
    {B₁ B₂ : Option (Fin m × Fin d × Bool)}
    (h1 : ¬ (B₁ = some (ℓ, j, true) ∧ B₂ = some (k, i, true)))
    (h2 : ¬ (B₁ = some (k, i, false) ∧ B₂ = some (ℓ, j, false))) :
    ∃ a₀ : Fin m, ∃ b₀ : Fin d,
      blockPhaseExp a₀ b₀ B₂ - blockPhaseExp a₀ b₀ B₁ -
        (if a₀ = k ∧ b₀ = i then (1 : ℤ) else 0) +
        (if a₀ = ℓ ∧ b₀ = j then (1 : ℤ) else 0) ≠ 0 := by
  by_contra hnone
  have hall : ∀ a₀ : Fin m, ∀ b₀ : Fin d,
      blockPhaseExp a₀ b₀ B₂ - blockPhaseExp a₀ b₀ B₁ =
        (if a₀ = k ∧ b₀ = i then (1 : ℤ) else 0) -
          (if a₀ = ℓ ∧ b₀ = j then (1 : ℤ) else 0) := by
    intro a₀ b₀
    have h0 : blockPhaseExp a₀ b₀ B₂ - blockPhaseExp a₀ b₀ B₁ -
        (if a₀ = k ∧ b₀ = i then (1 : ℤ) else 0) +
        (if a₀ = ℓ ∧ b₀ = j then (1 : ℤ) else 0) = 0 := by
      by_contra hne
      exact hnone ⟨a₀, b₀, hne⟩
    omega
  have hk_eq : blockPhaseExp k i B₂ - blockPhaseExp k i B₁ = 1 := by
    simpa [hkℓ] using hall k i
  have hℓ_eq : blockPhaseExp ℓ j B₂ - blockPhaseExp ℓ j B₁ = -1 := by
    simpa [hkℓ.symm] using hall ℓ j
  have hk1 := blockPhaseExp_le_one k i B₁
  have hk2 := blockPhaseExp_le_one k i B₂
  have hcases : (blockPhaseExp k i B₂ = 1 ∧ blockPhaseExp k i B₁ = 0) ∨
      (blockPhaseExp k i B₂ = 0 ∧ blockPhaseExp k i B₁ = -1) := by
    omega
  rcases hcases with ⟨h2k, _⟩ | ⟨_, h1k⟩
  · have hB2 : B₂ = some (k, i, true) := (blockPhaseExp_eq_one_iff k i B₂).mp h2k
    have h2ℓ : blockPhaseExp ℓ j B₂ = 0 := by
      rw [hB2]
      simp [blockPhaseExp, hkℓ]
    have h1ℓ : blockPhaseExp ℓ j B₁ = 1 := by omega
    have hB1 : B₁ = some (ℓ, j, true) := (blockPhaseExp_eq_one_iff ℓ j B₁).mp h1ℓ
    exact h1 ⟨hB1, hB2⟩
  · have hB1 : B₁ = some (k, i, false) := (blockPhaseExp_eq_neg_one_iff k i B₁).mp h1k
    have h1ℓ : blockPhaseExp ℓ j B₁ = 0 := by
      rw [hB1]
      simp [blockPhaseExp, hkℓ]
    have h2ℓ : blockPhaseExp ℓ j B₂ = -1 := by omega
    have hB2 : B₂ = some (ℓ, j, false) := (blockPhaseExp_eq_neg_one_iff ℓ j B₂).mp h2ℓ
    exact h2 ⟨hB1, hB2⟩

private lemma integral_cross_off_diag {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ) (i j : Fin d)
    (p q : MvPolynomial (CoordIdx m d) ℂ) {B₁ B₂ : Option (Fin m × Fin d × Bool)}
    (h1 : ¬ (B₁ = some (ℓ, j, true) ∧ B₂ = some (k, i, true)))
    (h2 : ¬ (B₁ = some (k, i, false) ∧ B₂ = some (ℓ, j, false))) :
    ∫ U, star (affinePiece p B₁ U) *
        (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) *
        affinePiece q B₂ U ∂unitaryProdMeasure m d = 0 := by
  obtain ⟨a₀, b₀, hne⟩ := exists_cross_phase_ne_zero hkℓ i j h1 h2
  let n : ℤ :=
    blockPhaseExp a₀ b₀ B₂ - blockPhaseExp a₀ b₀ B₁ -
      (if a₀ = k ∧ b₀ = i then (1 : ℤ) else 0) +
      (if a₀ = ℓ ∧ b₀ = j then (1 : ℤ) else 0)
  refine integral_eq_zero_of_phase_mul _ a₀ b₀ n hne fun z U ↦ ?_
  rw [affinePiece_phaseRotate, affinePiece_phaseRotate, inner_unitaryCols_phaseRotate,
    star_mul', star_circle_zpow]
  have h1' : (if k = a₀ ∧ i = b₀ then (1 : ℤ) else 0) =
      if a₀ = k ∧ b₀ = i then (1 : ℤ) else 0 := by
    simp only [eq_comm]
  have h2' : (if ℓ = a₀ ∧ j = b₀ then (1 : ℤ) else 0) =
      if a₀ = ℓ ∧ b₀ = j then (1 : ℤ) else 0 := by
    simp only [eq_comm]
  rw [h1', h2']
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hpow : (z : ℂ) ^ n =
      (z : ℂ) ^ (-blockPhaseExp a₀ b₀ B₁) *
        (z : ℂ) ^ (-(if a₀ = k ∧ b₀ = i then (1 : ℤ) else 0) +
          (if a₀ = ℓ ∧ b₀ = j then (1 : ℤ) else 0)) *
        (z : ℂ) ^ (blockPhaseExp a₀ b₀ B₂) := by
    rw [← zpow_add₀ hz, ← zpow_add₀ hz]
    congr 1
    dsimp [n]
    ring
  rw [hpow]
  ring

private lemma integrable_cross_entry {m d : ℕ} (c : ℂ) (k ℓ : Fin m) (i j r s t : Fin d) :
    Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      c * ((star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
          (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
        ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
          star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j)))) (unitaryProdMeasure m d) := by
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      c * ((star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
          (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
        ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
          star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j)))) =
      fun U ↦ MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U))
        (MvPolynomial.C c * ((conjCoordPolyℂ k i s * coordPolyℂ k i t) *
          (coordPolyℂ ℓ j s * conjCoordPolyℂ ℓ j r))) := by
    funext U
    simp [← unitaryCols_apply]
  rw [hfun]
  exact integrable_eval_unitaryColsℂ _

private lemma integrable_cross_entry' {m d : ℕ} (c : ℂ) (k ℓ : Fin m) (i j r s t : Fin d) :
    Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      c * (((U k : Matrix (Fin d) (Fin d) ℂ) r i *
          star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
        ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
          star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j)))) (unitaryProdMeasure m d) := by
  have hfun : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      c * (((U k : Matrix (Fin d) (Fin d) ℂ) r i *
          star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
        ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
          star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j)))) =
      fun U ↦ MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U))
        (MvPolynomial.C c * ((coordPolyℂ k i r * conjCoordPolyℂ k i s) *
          (coordPolyℂ ℓ j s * conjCoordPolyℂ ℓ j t))) := by
    funext U
    simp [← unitaryCols_apply]
  rw [hfun]
  exact integrable_eval_unitaryColsℂ _

private lemma integral_cross_lin_block {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ) (i j : Fin d)
    (p q : MvPolynomial (CoordIdx m d) ℂ) :
    ∫ U, star (affinePiece p (some (ℓ, j, true)) U) *
        (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) *
        affinePiece q (some (k, i, true)) U ∂unitaryProdMeasure m d =
      (1 / ((d : ℂ) ^ 2)) * ∑ r : Fin d, star (linCoeff p ℓ j r) * linCoeff q k i r := by
  have hfun :
      (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
          star (affinePiece p (some (ℓ, j, true)) U) *
            (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) *
            affinePiece q (some (k, i, true)) U) =
        fun U ↦ ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d,
          (star (linCoeff p ℓ j r) * linCoeff q k i t) *
            ((star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
                (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
              ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
                star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j))) := by
    funext U
    simp only [affinePiece, dotProduct, Pi.star_apply, unitaryCols_apply, star_sum, star_mul']
    have h12 :
        (∑ r : Fin d, star (linCoeff p ℓ j r) * star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j)) *
            (∑ s : Fin d, star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
              (U ℓ : Matrix (Fin d) (Fin d) ℂ) s j) =
          ∑ r : Fin d, ∑ s : Fin d,
            (star (linCoeff p ℓ j r) * star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j)) *
              (star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
                (U ℓ : Matrix (Fin d) (Fin d) ℂ) s j) :=
      Finset.sum_mul_sum _ _ _ _
    rw [h12, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hfun]
  have hint : ∀ r s t : Fin d,
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        (star (linCoeff p ℓ j r) * linCoeff q k i t) *
          ((star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
              (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
            ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
              star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j))))
        (unitaryProdMeasure m d) := fun r s t ↦ integrable_cross_entry _ k ℓ i j r s t
  have hint_s : ∀ r s : Fin d,
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        ∑ t : Fin d, (star (linCoeff p ℓ j r) * linCoeff q k i t) *
          ((star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
              (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
            ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
              star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j))))
        (unitaryProdMeasure m d) := fun r s ↦ integrable_finsetSum _ fun t _ ↦ hint r s t
  have hint_r : ∀ r : Fin d,
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        ∑ s : Fin d, ∑ t : Fin d, (star (linCoeff p ℓ j r) * linCoeff q k i t) *
          ((star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
              (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
            ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
              star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j))))
        (unitaryProdMeasure m d) := fun r ↦ integrable_finsetSum _ fun s _ ↦ hint_s r s
  rw [integral_finsetSum _ fun r _ ↦ hint_r r]
  have hpair : ∀ r s t : Fin d,
      (∫ U, (star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
            (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
          ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
            star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j)) ∂unitaryProdMeasure m d) =
        (if s = t then 1 / (d : ℂ) else 0) * (if s = r then 1 / (d : ℂ) else 0) := by
    intro r s t
    have hp := integral_unitaryProdMeasure_pair hkℓ
      (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
        star ((V : Matrix (Fin d) (Fin d) ℂ) s i) * (V : Matrix (Fin d) (Fin d) ℂ) t i)
      (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
        (V : Matrix (Fin d) (Fin d) ℂ) s j * star ((V : Matrix (Fin d) (Fin d) ℂ) r j))
    rw [integral_unitaryGroup_conj_mul_entry, integral_unitaryGroup_entry_mul_conj j j s r] at hp
    simpa using hp
  have hsum_term : ∀ r : Fin d,
      (∫ U, ∑ s : Fin d, ∑ t : Fin d,
          (star (linCoeff p ℓ j r) * linCoeff q k i t) *
            ((star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
                (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
              ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
                star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j))) ∂unitaryProdMeasure m d) =
        (1 / ((d : ℂ) ^ 2)) * (star (linCoeff p ℓ j r) * linCoeff q k i r) := by
    intro r
    rw [integral_finsetSum _ fun s _ ↦ hint_s r s]
    have hinner : ∀ s : Fin d,
        (∫ U, ∑ t : Fin d,
            (star (linCoeff p ℓ j r) * linCoeff q k i t) *
              ((star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
                  (U k : Matrix (Fin d) (Fin d) ℂ) t i) *
                ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
                  star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j))) ∂unitaryProdMeasure m d) =
          ∑ t : Fin d, (star (linCoeff p ℓ j r) * linCoeff q k i t) *
            ((if s = t then 1 / (d : ℂ) else 0) * (if s = r then 1 / (d : ℂ) else 0)) := by
      intro s
      rw [integral_finsetSum _ fun t _ ↦ hint r s t]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_const_mul, hpair r s t]
    simp_rw [hinner]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]
        ring
      · intro t _ htr
        simp [htr.symm]
      · intro hr
        exact (hr (Finset.mem_univ r)).elim
    · intro s _ hsr
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [hsr]
    · intro hr
      exact (hr (Finset.mem_univ r)).elim
  simp_rw [hsum_term, ← Finset.mul_sum]

private lemma integral_cross_conj_block {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ) (i j : Fin d)
    (p q : MvPolynomial (CoordIdx m d) ℂ) :
    ∫ U, star (affinePiece p (some (k, i, false)) U) *
        (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) *
        affinePiece q (some (ℓ, j, false)) U ∂unitaryProdMeasure m d =
      (1 / ((d : ℂ) ^ 2)) * ∑ r : Fin d, star (conjCoeff p k i r) * conjCoeff q ℓ j r := by
  have hfun :
      (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
          star (affinePiece p (some (k, i, false)) U) *
            (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) *
            affinePiece q (some (ℓ, j, false)) U) =
        fun U ↦ ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d,
          (star (conjCoeff p k i r) * conjCoeff q ℓ j t) *
            (((U k : Matrix (Fin d) (Fin d) ℂ) r i *
                star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
              ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
                star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j))) := by
    funext U
    simp only [affinePiece, dotProduct, Pi.star_apply, unitaryCols_apply, star_sum, star_mul',
      star_star]
    have h12 :
        (∑ r : Fin d, star (conjCoeff p k i r) * (U k : Matrix (Fin d) (Fin d) ℂ) r i) *
            (∑ s : Fin d, star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
              (U ℓ : Matrix (Fin d) (Fin d) ℂ) s j) =
          ∑ r : Fin d, ∑ s : Fin d,
            (star (conjCoeff p k i r) * (U k : Matrix (Fin d) (Fin d) ℂ) r i) *
              (star ((U k : Matrix (Fin d) (Fin d) ℂ) s i) *
                (U ℓ : Matrix (Fin d) (Fin d) ℂ) s j) :=
      Finset.sum_mul_sum _ _ _ _
    rw [h12, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hfun]
  have hint : ∀ r s t : Fin d,
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        (star (conjCoeff p k i r) * conjCoeff q ℓ j t) *
          (((U k : Matrix (Fin d) (Fin d) ℂ) r i *
              star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
            ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
              star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j))))
        (unitaryProdMeasure m d) := fun r s t ↦ integrable_cross_entry' _ k ℓ i j r s t
  have hint_s : ∀ r s : Fin d,
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        ∑ t : Fin d, (star (conjCoeff p k i r) * conjCoeff q ℓ j t) *
          (((U k : Matrix (Fin d) (Fin d) ℂ) r i *
              star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
            ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
              star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j))))
        (unitaryProdMeasure m d) := fun r s ↦ integrable_finsetSum _ fun t _ ↦ hint r s t
  have hint_r : ∀ r : Fin d,
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        ∑ s : Fin d, ∑ t : Fin d, (star (conjCoeff p k i r) * conjCoeff q ℓ j t) *
          (((U k : Matrix (Fin d) (Fin d) ℂ) r i *
              star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
            ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
              star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j))))
        (unitaryProdMeasure m d) := fun r ↦ integrable_finsetSum _ fun s _ ↦ hint_s r s
  rw [integral_finsetSum _ fun r _ ↦ hint_r r]
  have hpair : ∀ r s t : Fin d,
      (∫ U, ((U k : Matrix (Fin d) (Fin d) ℂ) r i *
            star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
          ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
            star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j)) ∂unitaryProdMeasure m d) =
        (if r = s then 1 / (d : ℂ) else 0) * (if s = t then 1 / (d : ℂ) else 0) := by
    intro r s t
    have hp := integral_unitaryProdMeasure_pair hkℓ
      (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
        (V : Matrix (Fin d) (Fin d) ℂ) r i * star ((V : Matrix (Fin d) (Fin d) ℂ) s i))
      (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
        (V : Matrix (Fin d) (Fin d) ℂ) s j * star ((V : Matrix (Fin d) (Fin d) ℂ) t j))
    rw [integral_unitaryGroup_entry_mul_conj i i r s,
      integral_unitaryGroup_entry_mul_conj j j s t] at hp
    simpa using hp
  have hsum_term : ∀ r : Fin d,
      (∫ U, ∑ s : Fin d, ∑ t : Fin d,
          (star (conjCoeff p k i r) * conjCoeff q ℓ j t) *
            (((U k : Matrix (Fin d) (Fin d) ℂ) r i *
                star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
              ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
                star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j))) ∂unitaryProdMeasure m d) =
        (1 / ((d : ℂ) ^ 2)) * (star (conjCoeff p k i r) * conjCoeff q ℓ j r) := by
    intro r
    rw [integral_finsetSum _ fun s _ ↦ hint_s r s]
    have hinner : ∀ s : Fin d,
        (∫ U, ∑ t : Fin d,
            (star (conjCoeff p k i r) * conjCoeff q ℓ j t) *
              (((U k : Matrix (Fin d) (Fin d) ℂ) r i *
                  star ((U k : Matrix (Fin d) (Fin d) ℂ) s i)) *
                ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j *
                  star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) t j))) ∂unitaryProdMeasure m d) =
          ∑ t : Fin d, (star (conjCoeff p k i r) * conjCoeff q ℓ j t) *
            ((if r = s then 1 / (d : ℂ) else 0) * (if s = t then 1 / (d : ℂ) else 0)) := by
      intro s
      rw [integral_finsetSum _ fun t _ ↦ hint r s t]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_const_mul, hpair r s t]
    simp_rw [hinner]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]
        ring
      · intro t _ htr
        simp [htr.symm]
      · intro hr
        exact (hr (Finset.mem_univ r)).elim
    · intro s _ hsr
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [hsr.symm]
    · intro hr
      exact (hr (Finset.mem_univ r)).elim
  simp_rw [hsum_term, ← Finset.mul_sum]

/-- Exact complex Haar expectation of `conjPoly p * innerPolyℂ k i ℓ j * q` for `k ≠ ℓ` and
affine-linear `p, q`. -/
theorem haarExpectationℂ_conj_mul_inner_mul_affine {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ)
    (i j : Fin d) {p q : MvPolynomial (CoordIdx m d) ℂ}
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    haarExpectationℂ (conjPoly p * innerPolyℂ k i ℓ j * q) =
      (1 / ((d : ℂ) ^ 2)) *
        (∑ r : Fin d, star (linCoeff p ℓ j r) * linCoeff q k i r +
          ∑ r : Fin d, star (conjCoeff p k i r) * conjCoeff q ℓ j r) := by
  rw [haarExpectationℂ_def]
  have hint : ∀ B₁ B₂ : Option (Fin m × Fin d × Bool),
      Integrable (fun U ↦ star (affinePiece p B₁ U) *
          (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q B₂ U)
        (unitaryProdMeasure m d) := fun B₁ B₂ ↦
    integrable_affinePiece_mul_inner_mul_affinePiece p q k ℓ i j B₁ B₂
  have hfun :
      (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
          MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U))
            (conjPoly p * innerPolyℂ k i ℓ j * q)) =
        fun U ↦ ∑ B₁ : Option (Fin m × Fin d × Bool), ∑ B₂ : Option (Fin m × Fin d × Bool),
          star (affinePiece p B₁ U) *
            (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q B₂ U := by
    funext U
    simp only [map_mul, eval_conjPoly_of_real, eval_innerPolyℂ]
    change star (MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p) *
        (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) *
        MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) q = _
    rw [eval_eq_sum_affinePiece hp U, eval_eq_sum_affinePiece hq U, star_sum, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun B₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hfun, integral_finsetSum _ fun B₁ _ ↦ integrable_finsetSum _ fun B₂ _ ↦ hint B₁ B₂]
  have hswap :
      (∑ B₁ : Option (Fin m × Fin d × Bool),
          ∫ U, ∑ B₂ : Option (Fin m × Fin d × Bool),
            star (affinePiece p B₁ U) *
              (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q B₂ U
            ∂unitaryProdMeasure m d) =
        ∑ B₁ : Option (Fin m × Fin d × Bool), ∑ B₂ : Option (Fin m × Fin d × Bool),
          ∫ U, star (affinePiece p B₁ U) *
            (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q B₂ U
            ∂unitaryProdMeasure m d := by
    refine Finset.sum_congr rfl fun B₁ _ ↦ ?_
    exact integral_finsetSum _ fun B₂ _ ↦ hint B₁ B₂
  rw [hswap]
  let T1 : Option (Fin m × Fin d × Bool) := some (ℓ, j, true)
  let T2 : Option (Fin m × Fin d × Bool) := some (k, i, true)
  let S1 : Option (Fin m × Fin d × Bool) := some (k, i, false)
  let S2 : Option (Fin m × Fin d × Bool) := some (ℓ, j, false)
  have hne_outer : T1 ≠ S1 := by simp [T1, S1]
  have hS1_mem : S1 ∈ Finset.univ.erase T1 :=
    Finset.mem_erase.mpr ⟨hne_outer.symm, Finset.mem_univ S1⟩
  have hcollapse :
      (∑ B₁ : Option (Fin m × Fin d × Bool), ∑ B₂ : Option (Fin m × Fin d × Bool),
          ∫ U, star (affinePiece p B₁ U) *
            (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q B₂ U
            ∂unitaryProdMeasure m d) =
        (∫ U, star (affinePiece p T1 U) *
            (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q T2 U
            ∂unitaryProdMeasure m d) +
          (∫ U, star (affinePiece p S1 U) *
            (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q S2 U
            ∂unitaryProdMeasure m d) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ T1)]
    rw [← Finset.add_sum_erase (Finset.univ.erase T1) _ hS1_mem]
    have hrest :
        (∑ B₁ ∈ (Finset.univ.erase T1).erase S1,
            ∑ B₂ : Option (Fin m × Fin d × Bool),
              ∫ U, star (affinePiece p B₁ U) *
                (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) * affinePiece q B₂ U
                ∂unitaryProdMeasure m d) = 0 := by
      refine Finset.sum_eq_zero fun B₁ hB₁ ↦ Finset.sum_eq_zero fun B₂ _ ↦ ?_
      have hB₁S : B₁ ≠ S1 := (Finset.mem_erase.mp hB₁).1
      have hB₁T : B₁ ≠ T1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hB₁).2).1
      exact integral_cross_off_diag hkℓ i j p q (fun h ↦ hB₁T h.1) (fun h ↦ hB₁S h.1)
    rw [hrest, add_zero]
    congr 1
    · rw [Finset.sum_eq_single T2]
      · intro B₂ _ hB₂
        exact integral_cross_off_diag hkℓ i j p q (fun h ↦ hB₂ h.2) (fun h ↦ hne_outer h.1)
      · intro hnot
        exact (hnot (Finset.mem_univ T2)).elim
    · rw [Finset.sum_eq_single S2]
      · intro B₂ _ hB₂
        exact integral_cross_off_diag hkℓ i j p q (fun h ↦ hne_outer.symm h.1) (fun h ↦ hB₂ h.2)
      · intro hnot
        exact (hnot (Finset.mem_univ S2)).elim
  rw [hcollapse, integral_cross_lin_block hkℓ i j p q, integral_cross_conj_block hkℓ i j p q,
    ← mul_add]

/-- Affine Haar multiplier bound: for distinct bases `k ≠ ℓ` and affine-linear complex coordinate
polynomials `p, q`, `‖𝔼[conj p * ⟨v_i^(k), v_j^(ℓ)⟩ * q]‖ ≤ (1 / d) √(𝔼|p|^2 𝔼|q|^2)`. -/
theorem affine_haar_multiplier_bound {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ) (i j : Fin d)
    {p q : MvPolynomial (CoordIdx m d) ℂ} (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    ‖haarExpectationℂ (conjPoly p * innerPolyℂ k i ℓ j * q)‖ ≤
      (1 / (d : ℝ)) *
        Real.sqrt
          (haarExpectation (rePoly (conjPoly p * p)) *
            haarExpectation (rePoly (conjPoly q * q))) := by
  rw [haarExpectationℂ_conj_mul_inner_mul_affine hkℓ i j hp hq]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Fin.pos i)
  have hnorm_d : ‖(1 / ((d : ℂ) ^ 2))‖ = 1 / ((d : ℝ) ^ 2) := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [norm_mul, hnorm_d]
  let x : Fin d ⊕ Fin d → ℂ := Sum.elim (linCoeff p ℓ j) (conjCoeff p k i)
  let y : Fin d ⊕ Fin d → ℂ := Sum.elim (linCoeff q k i) (conjCoeff q ℓ j)
  have hsum_eq :
      (∑ r : Fin d, star (linCoeff p ℓ j r) * linCoeff q k i r +
          ∑ r : Fin d, star (conjCoeff p k i r) * conjCoeff q ℓ j r) =
        ∑ e : Fin d ⊕ Fin d, star (x e) * y e := by
    rw [Fintype.sum_sum_type]
    rfl
  have htri : ‖∑ e : Fin d ⊕ Fin d, star (x e) * y e‖ ≤ ∑ e : Fin d ⊕ Fin d, ‖x e‖ * ‖y e‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [norm_mul, norm_star]
  have hcs_sq :
      (∑ e : Fin d ⊕ Fin d, ‖x e‖ * ‖y e‖) ^ 2 ≤
        (∑ e : Fin d ⊕ Fin d, ‖x e‖ ^ 2) * (∑ e : Fin d ⊕ Fin d, ‖y e‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e ↦ ‖x e‖) (fun e ↦ ‖y e‖)
  have hx_normSq :
      (∑ e : Fin d ⊕ Fin d, ‖x e‖ ^ 2) =
        (∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
          ∑ r : Fin d, Complex.normSq (conjCoeff p k i r) := by
    rw [Fintype.sum_sum_type]
    simp [x, Complex.normSq_eq_norm_sq]
  have hy_normSq :
      (∑ e : Fin d ⊕ Fin d, ‖y e‖ ^ 2) =
        (∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
          ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r) := by
    rw [Fintype.sum_sum_type]
    simp [y, Complex.normSq_eq_norm_sq]
  have hcs :
      ‖∑ e : Fin d ⊕ Fin d, star (x e) * y e‖ ≤
        Real.sqrt
          (((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
              ∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) *
            ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
              ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r))) := by
    refine htri.trans ?_
    rw [← hx_normSq, ← hy_normSq]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hp_lb :
      (1 / (d : ℝ)) *
          ((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
            ∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) ≤
        haarExpectation (rePoly (conjPoly p * p)) :=
    haarExpectation_normSq_affine_ge hp k ℓ i j
  have hq_lb :
      (1 / (d : ℝ)) *
          ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
            ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r)) ≤
        haarExpectation (rePoly (conjPoly q * q)) :=
    haarExpectation_normSq_affine_ge hq ℓ k j i
  have hp_nonneg :
      0 ≤ (1 / (d : ℝ)) *
        ((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
          ∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) :=
    mul_nonneg (by positivity)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _))
  have hq_nonneg :
      0 ≤ (1 / (d : ℝ)) *
        ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
          ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r)) :=
    mul_nonneg (by positivity)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _))
  have hprod_le :
      ((1 / (d : ℝ)) *
          ((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
            ∑ r : Fin d, Complex.normSq (conjCoeff p k i r))) *
        ((1 / (d : ℝ)) *
          ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
            ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r))) ≤
        haarExpectation (rePoly (conjPoly p * p)) *
          haarExpectation (rePoly (conjPoly q * q)) :=
    mul_le_mul hp_lb hq_lb hq_nonneg (hp_nonneg.trans hp_lb)
  have hscale_sqrt :
      (1 / ((d : ℝ) ^ 2)) *
          Real.sqrt
            (((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
                ∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) *
              ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
                ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r))) =
        (1 / (d : ℝ)) *
          Real.sqrt
            (((1 / (d : ℝ)) *
                ((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
                  ∑ r : Fin d, Complex.normSq (conjCoeff p k i r))) *
              ((1 / (d : ℝ)) *
                ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
                  ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r)))) := by
    have hinv : (1 / (d : ℝ)) ^ 2 = 1 / ((d : ℝ) ^ 2) := by ring
    have hinside :
        ((1 / (d : ℝ)) *
            ((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
              ∑ r : Fin d, Complex.normSq (conjCoeff p k i r))) *
          ((1 / (d : ℝ)) *
            ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
              ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r))) =
          (1 / (d : ℝ)) ^ 2 *
            (((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
                ∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) *
              ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
                ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r))) := by
      ring
    rw [hinside, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← mul_assoc, ← sq,
      hinv]
  rw [hsum_eq]
  calc
    (1 / ((d : ℝ) ^ 2)) * ‖∑ e : Fin d ⊕ Fin d, star (x e) * y e‖
      ≤ (1 / ((d : ℝ) ^ 2)) *
          Real.sqrt
            (((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
                ∑ r : Fin d, Complex.normSq (conjCoeff p k i r)) *
              ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
                ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r))) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / (d : ℝ)) *
          Real.sqrt
            (((1 / (d : ℝ)) *
                ((∑ r : Fin d, Complex.normSq (linCoeff p ℓ j r)) +
                  ∑ r : Fin d, Complex.normSq (conjCoeff p k i r))) *
              ((1 / (d : ℝ)) *
                ((∑ r : Fin d, Complex.normSq (linCoeff q k i r)) +
                  ∑ r : Fin d, Complex.normSq (conjCoeff q ℓ j r)))) := hscale_sqrt
    _ ≤ (1 / (d : ℝ)) *
          Real.sqrt
            (haarExpectation (rePoly (conjPoly p * p)) *
              haarExpectation (rePoly (conjPoly q * q))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) (by positivity)

/-- Operator-norm `L^2` formulation of the affine Haar multiplier bound:
`‖𝔼[conj p * ⟨v_i^(k), v_j^(ℓ)⟩ * q]‖ ≤ (1 / d) * ‖p‖_{L^2} * ‖q‖_{L^2}`. -/
theorem affine_haar_multiplier_l2_bound {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ) (i j : Fin d)
    {p q : MvPolynomial (CoordIdx m d) ℂ} (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    ‖haarExpectationℂ (conjPoly p * innerPolyℂ k i ℓ j * q)‖ ≤
      (1 / (d : ℝ)) *
        (Real.sqrt (haarExpectation (rePoly (conjPoly p * p))) *
          Real.sqrt (haarExpectation (rePoly (conjPoly q * q)))) := by
  rw [← Real.sqrt_mul (haarExpectation_rePoly_conj_mul_self_nonneg p)]
  exact affine_haar_multiplier_bound hkℓ i j hp hq

end Papers.arxiv_2606_13903
