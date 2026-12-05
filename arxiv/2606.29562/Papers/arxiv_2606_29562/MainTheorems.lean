module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29562.NotWholeGraph

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Whole-Graph QAOA Optimality and Main Theorems 1 & 2

This module proves §5 and the headline Theorems 1 and 2 of Kunal Marwaha,
*"The QAOA on the ring of disagrees"* (`main.tex`):

- **Claim (`main.tex` §5.1, L565 `\label{claim:wholegraph_chosenangles}`)**:
  `qaoa_wholegraph_chosenangles`.
- **Claim (`main.tex` §5.1, L516 `\label{claim:qaoa_whole_graph}`)**:
  `qaoa_whole_graph` and `qaoa_whole_graph_sSup`.
- **Claim (`main.tex` §5.2, L676 `\label{claim:qaoa_odd_whole_graph}`)**:
  `qaoa_odd_whole_graph` and `qaoa_odd_whole_graph_sSup`.
- **Theorem 1 (`main.tex` §1.1, L105 `\label{thm:ring}`)**:
  `qaoa_ring_cannot_see` and `qaoa_ring_cannot_see_sSup`.
- **Theorem 2 (`main.tex` §1.1, L112 `\label{thm:ring2}`)**:
  `qaoa_ring_sees_whole_graph` and `qaoa_ring_sees_whole_graph_sSup`.
- Concrete non-degenerate ground witnesses (`witness_cycle4_depth1`, `witness_cycle5_depth1`,
  `witness_cycle3_depth1`, `witness_cycle4_depth2`).
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Polynomial
open scoped BigOperators ComplexConjugate LaurentPolynomial Polynomial

/-! ### 3. When the QAOA sees the whole graph (`main.tex` §5) -/

/-- The explicit QSP angles $\phi_j$ for $C_{2p}$ at depth $p \ge 2$ (`main.tex` §5.1, L568):
$\phi_{p-1} = \pi/4$, $\phi_p = -\pi/4$, and $\phi_j = 0$ otherwise (0-indexed). -/
noncomputable def wholeGraphEvenQspAngles (p : ℕ) : Fin (2 * p) → ℝ := fun i ↦
  if i.val = p - 1 then Real.pi / 4
  else if i.val = p then -(Real.pi / 4)
  else 0

/-- The explicit QAOA $\gamma$-angles for $C_{2p}$ (`main.tex` L577). -/
noncomputable def wholeGraphEvenGamma (p : ℕ) : Fin p → ℝ := fun j ↦
  -(qaoaGammaOfQsp (wholeGraphEvenQspAngles p) j)

/-- The explicit QAOA $\beta$-angles for $C_{2p}$ (`main.tex` L577). -/
noncomputable def wholeGraphEvenBeta (p : ℕ) : Fin p → ℝ := fun j ↦
  (qaoaBetaOfQsp (wholeGraphEvenQspAngles p) j) / 2

/-- The explicit optimal Laurent pair $(A_p, B_p)$ for $C_{2p}$ (`main.tex` L525):
$A_p(z) = \frac{1}{2}(z^{3-2p} + z^{1-2p})$ and $B_p(z) = \frac{1}{2}(z - z^{-1})$. -/
noncomputable def wholeGraphEvenPair (p : ℕ) : ℝ[T;T⁻¹] × ℝ[T;T⁻¹] :=
  (LaurentPolynomial.C (2⁻¹ : ℝ) *
      (LaurentPolynomial.T (3 - 2 * (p : ℤ)) + LaurentPolynomial.T (1 - 2 * (p : ℤ))),
    LaurentPolynomial.C (2⁻¹ : ℝ) * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)))

private lemma qspPolyMat_congr {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    {φ₁ : Fin (r₁ + 1) → ℝ} {φ₂ : Fin (r₂ + 1) → ℝ}
    (hφ : ∀ (i : Fin (r₁ + 1)) (j : Fin (r₂ + 1)), i.val = j.val → φ₁ i = φ₂ j) :
    qspPolyMat r₁ φ₁ = qspPolyMat r₂ φ₂ := by
  subst hr
  congr 1; funext i; exact hφ i i rfl

/-- The QSP angles `wholeGraphEvenQspAngles p` generate `wholeGraphEvenPair p`
(`main.tex` L581–633). -/
theorem qspPolyVec_wholeGraphEvenQspAngles {p : ℕ} (hp : 2 ≤ p) :
    qspPolyVec (2 * p - 1) (wholeGraphEvenQspAngles p ∘ Fin.cast (by omega)) =
      wholeGraphEvenPair p := by
  let φ : Fin (2 * p) → ℝ := wholeGraphEvenQspAngles p
  have hprefix_zero : ∀ r : ℕ, (hr : r ≤ p - 2) →
      qspPolyMat r (fun j : Fin (r + 1) ↦ φ ⟨j.val, by omega⟩) =
        qspPairMat (LaurentPolynomial.T (-(r : ℤ))) 0 := by
    intro r
    induction r with
    | zero =>
      intro hr
      rw [qspPolyMat_zero, qspC_eq_qspPairMat]
      have h0 : φ ⟨(0 : Fin 1).val, by omega⟩ = 0 := by
        dsimp only [φ, wholeGraphEvenQspAngles]
        rw [Fin.val_zero, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rw [h0, Real.cos_zero, Real.sin_zero, map_one, map_zero]
      simp
    | succ r ih =>
      intro hr
      rw [qspPolyMat_succ]
      have hlast : φ ⟨(Fin.last (r + 1)).val, by omega⟩ = 0 := by
        dsimp only [φ, wholeGraphEvenQspAngles, Fin.val_last]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have hsub : qspPolyMat r (fun j : Fin (r + 1) ↦ φ ⟨j.castSucc.val, by omega⟩) =
          qspPairMat (LaurentPolynomial.T (-(r : ℤ))) 0 := by
        rw [qspPolyMat_congr rfl (φ₂ := fun j : Fin (r + 1) ↦ φ ⟨j.val, by omega⟩)
          (fun i j hij ↦ by congr 1; exact Fin.ext (by simp [Fin.val_castSucc, hij]))]
        exact ih (by omega)
      rw [hlast, hsub, Matrix.mul_assoc, qspD_mul_qspPairMat, qspC_mul_qspPairMat,
        Real.cos_zero, Real.sin_zero, map_one, map_zero]
      simp only [one_mul, zero_mul, sub_zero, add_zero, mul_zero]
      rw [← LaurentPolynomial.T_add]
      congr 2; omega
  have hstep_p1 :
      qspPolyMat (p - 1) (fun j : Fin (p - 1 + 1) ↦ φ ⟨j.val, by omega⟩) =
        qspPairMat
          (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.T (1 - (p : ℤ)))
          (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.T (1 - (p : ℤ))) := by
    rw [qspPolyMat_congr (show p - 1 = (p - 2) + 1 by omega)
      (φ₂ := fun j : Fin ((p - 2) + 1 + 1) ↦ φ ⟨j.val, by omega⟩)
      (fun i j hij ↦ by congr 1; exact Fin.ext hij)]
    rw [qspPolyMat_succ]
    have hlast : φ ⟨(Fin.last ((p - 2) + 1)).val, by omega⟩ = Real.pi / 4 := by
      dsimp only [φ, wholeGraphEvenQspAngles, Fin.val_last]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hprev : qspPolyMat (p - 2) (fun j : Fin ((p - 2) + 1) ↦ φ ⟨j.castSucc.val, by omega⟩) =
        qspPairMat (LaurentPolynomial.T (-((p - 2 : ℕ) : ℤ))) 0 := by
      rw [qspPolyMat_congr rfl (φ₂ := fun j : Fin ((p - 2) + 1) ↦ φ ⟨j.val, by omega⟩)
        (fun i j hij ↦ by congr 1; exact Fin.ext (by simp [Fin.val_castSucc, hij]))]
      exact hprefix_zero (p - 2) le_rfl
    rw [hlast, hprev, Matrix.mul_assoc, qspD_mul_qspPairMat,
      qspC_mul_qspPairMat, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [mul_zero, sub_zero, add_zero]
    rw [← LaurentPolynomial.T_add]
    have hexp : (-1 : ℤ) + -((p - 2 : ℕ) : ℤ) = 1 - (p : ℤ) := by omega
    rw [hexp]
  have hstep_p :
      qspPolyMat p (fun j : Fin (p + 1) ↦ φ ⟨j.val, by omega⟩) =
        qspPairMat
          (LaurentPolynomial.C (2⁻¹ : ℝ) *
            (LaurentPolynomial.T (2 - (p : ℤ)) + LaurentPolynomial.T (-(p : ℤ))))
          (LaurentPolynomial.C (2⁻¹ : ℝ) *
            (LaurentPolynomial.T (2 - (p : ℤ)) - LaurentPolynomial.T (-(p : ℤ)))) := by
    rw [qspPolyMat_congr (show p = (p - 1) + 1 by omega)
      (φ₂ := fun j : Fin ((p - 1) + 1 + 1) ↦ φ ⟨j.val, by omega⟩)
      (fun i j hij ↦ by congr 1; exact Fin.ext hij)]
    rw [qspPolyMat_succ]
    have hlast : φ ⟨(Fin.last ((p - 1) + 1)).val, by omega⟩ = -(Real.pi / 4) := by
      dsimp only [φ, wholeGraphEvenQspAngles, Fin.val_last]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hprev : qspPolyMat (p - 1) (fun j : Fin ((p - 1) + 1) ↦ φ ⟨j.castSucc.val, by omega⟩) =
        qspPairMat
          (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.T (1 - (p : ℤ)))
          (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.T (1 - (p : ℤ))) := by
      rw [qspPolyMat_congr rfl (φ₂ := fun j : Fin ((p - 1) + 1) ↦ φ ⟨j.val, by omega⟩)
        (fun i j hij ↦ by congr 1; exact Fin.ext (by simp [Fin.val_castSucc, hij]))]
      exact hstep_p1
    rw [hlast, hprev, Matrix.mul_assoc, qspD_mul_qspPairMat, qspC_mul_qspPairMat,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hc2 : (LaurentPolynomial.C (Real.sqrt 2 / 2) : ℝ[T;T⁻¹]) *
        LaurentPolynomial.C (Real.sqrt 2 / 2) = LaurentPolynomial.C (2⁻¹ : ℝ) := by
      rw [← map_mul]; congr 1
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hcn : (LaurentPolynomial.C (-(Real.sqrt 2 / 2)) : ℝ[T;T⁻¹]) *
        LaurentPolynomial.C (Real.sqrt 2 / 2) = -LaurentPolynomial.C (2⁻¹ : ℝ) := by
      rw [← map_mul, ← map_neg]; congr 1
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hT1 : (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) * LaurentPolynomial.T (1 - (p : ℤ)) =
        LaurentPolynomial.T (-(p : ℤ)) := by
      rw [← LaurentPolynomial.T_add]; congr 1; omega
    have hT2 : (LaurentPolynomial.T 1 : ℝ[T;T⁻¹]) * LaurentPolynomial.T (1 - (p : ℤ)) =
        LaurentPolynomial.T (2 - (p : ℤ)) := by
      rw [← LaurentPolynomial.T_add]; congr 1; omega
    congr 1
    · calc
        LaurentPolynomial.C (Real.sqrt 2 / 2) *
            (LaurentPolynomial.T (-1) *
              (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.T (1 - (p : ℤ)))) -
          LaurentPolynomial.C (-(Real.sqrt 2 / 2)) *
            (LaurentPolynomial.T 1 *
              (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.T (1 - (p : ℤ))))
          = (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.C (Real.sqrt 2 / 2)) *
              (LaurentPolynomial.T (-1) * LaurentPolynomial.T (1 - (p : ℤ))) -
            (LaurentPolynomial.C (-(Real.sqrt 2 / 2)) * LaurentPolynomial.C (Real.sqrt 2 / 2)) *
              (LaurentPolynomial.T 1 * LaurentPolynomial.T (1 - (p : ℤ))) := by ring
        _ = LaurentPolynomial.C (2⁻¹ : ℝ) *
              (LaurentPolynomial.T (2 - (p : ℤ)) + LaurentPolynomial.T (-(p : ℤ))) := by
            rw [hc2, hcn, hT1, hT2]; ring
    · calc
        LaurentPolynomial.C (-(Real.sqrt 2 / 2)) *
            (LaurentPolynomial.T (-1) *
              (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.T (1 - (p : ℤ)))) +
          LaurentPolynomial.C (Real.sqrt 2 / 2) *
            (LaurentPolynomial.T 1 *
              (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.T (1 - (p : ℤ))))
          = (LaurentPolynomial.C (-(Real.sqrt 2 / 2)) * LaurentPolynomial.C (Real.sqrt 2 / 2)) *
              (LaurentPolynomial.T (-1) * LaurentPolynomial.T (1 - (p : ℤ))) +
            (LaurentPolynomial.C (Real.sqrt 2 / 2) * LaurentPolynomial.C (Real.sqrt 2 / 2)) *
              (LaurentPolynomial.T 1 * LaurentPolynomial.T (1 - (p : ℤ))) := by ring
        _ = LaurentPolynomial.C (2⁻¹ : ℝ) *
              (LaurentPolynomial.T (2 - (p : ℤ)) - LaurentPolynomial.T (-(p : ℤ))) := by
            rw [hc2, hcn, hT1, hT2]; ring
  have htail : ∀ m : ℕ, (hm : m ≤ p - 1) →
      qspPolyMat (p + m) (fun j : Fin (p + m + 1) ↦ φ ⟨j.val, by omega⟩) =
        qspPairMat
          (LaurentPolynomial.C (2⁻¹ : ℝ) *
            (LaurentPolynomial.T (2 - (p : ℤ) - (m : ℤ)) +
              LaurentPolynomial.T (-(p : ℤ) - (m : ℤ))))
          (LaurentPolynomial.C (2⁻¹ : ℝ) *
            (LaurentPolynomial.T (2 - (p : ℤ) + (m : ℤ)) -
              LaurentPolynomial.T (-(p : ℤ) + (m : ℤ)))) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hstep_p
    | succ m ih =>
      intro hm
      rw [qspPolyMat_congr (show p + (m + 1) = (p + m) + 1 by omega)
        (φ₂ := fun j : Fin ((p + m) + 1 + 1) ↦ φ ⟨j.val, by omega⟩)
        (fun i j hij ↦ by congr 1; exact Fin.ext hij)]
      rw [qspPolyMat_succ]
      have hlast : φ ⟨(Fin.last ((p + m) + 1)).val, by omega⟩ = 0 := by
        dsimp only [φ, wholeGraphEvenQspAngles, Fin.val_last]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have hprev :
          qspPolyMat (p + m) (fun j : Fin (p + m + 1) ↦ φ ⟨j.castSucc.val, by omega⟩) =
            qspPairMat
              (LaurentPolynomial.C (2⁻¹ : ℝ) *
                (LaurentPolynomial.T (2 - (p : ℤ) - (m : ℤ)) +
                  LaurentPolynomial.T (-(p : ℤ) - (m : ℤ))))
              (LaurentPolynomial.C (2⁻¹ : ℝ) *
                (LaurentPolynomial.T (2 - (p : ℤ) + (m : ℤ)) -
                  LaurentPolynomial.T (-(p : ℤ) + (m : ℤ)))) := by
        rw [qspPolyMat_congr rfl (φ₂ := fun j : Fin (p + m + 1) ↦ φ ⟨j.val, by omega⟩)
          (fun i j hij ↦ by congr 1; exact Fin.ext (by simp [Fin.val_castSucc, hij]))]
        exact ih (by omega)
      rw [hlast, hprev, Matrix.mul_assoc, qspD_mul_qspPairMat, qspC_mul_qspPairMat,
        Real.cos_zero, Real.sin_zero, map_one, map_zero]
      simp only [one_mul, zero_mul, sub_zero, zero_add]
      congr 1
      · rw [mul_left_comm, mul_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
        congr 2 <;> congr 1 <;> omega
      · rw [mul_left_comm, mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
        congr 2 <;> congr 1 <;> omega
  have hfinal :
      qspPolyMat (2 * p - 1) (wholeGraphEvenQspAngles p ∘ Fin.cast (by omega)) =
        qspPairMat (wholeGraphEvenPair p).1 (wholeGraphEvenPair p).2 := by
    rw [qspPolyMat_congr (show 2 * p - 1 = p + (p - 1) by omega)
      (φ₂ := fun j : Fin (p + (p - 1) + 1) ↦ φ ⟨j.val, by omega⟩)
      (fun i j hij ↦ by dsimp only [Function.comp_apply, Fin.cast, φ]; congr 1; exact Fin.ext hij)]
    have h := htail (p - 1) le_rfl
    have he1 : 2 - (p : ℤ) - ((p - 1 : ℕ) : ℤ) = 3 - 2 * (p : ℤ) := by omega
    have he2 : -(p : ℤ) - ((p - 1 : ℕ) : ℤ) = 1 - 2 * (p : ℤ) := by omega
    have he3 : 2 - (p : ℤ) + ((p - 1 : ℕ) : ℤ) = 1 := by omega
    have he4 : -(p : ℤ) + ((p - 1 : ℕ) : ℤ) = -1 := by omega
    rw [he1, he2, he3, he4] at h
    exact h
  exact qspPolyVec_eq_of_qspPolyMat_eq hfinal

/-- **Claim (`main.tex` §5.1, L565 `\label{claim:wholegraph_chosenangles}`)**:
For every even cycle $C_{2k}$ with $k \ge 2$, the explicit depth-$k$ QAOA angles
`wholeGraphEvenGamma k`, `wholeGraphEvenBeta k` (coming from $\phi_k = \pi/4$, $\phi_{k+1} = -\pi/4$
in 1-based indexing and $\phi_j = 0$ otherwise) achieve a perfect cut (`qaoaRatio = 1`). -/
theorem qaoa_wholegraph_chosenangles {k : ℕ} (hk : 2 ≤ k) :
    qaoaRatio (2 * k) k (wholeGraphEvenGamma k) (wholeGraphEvenBeta k) = 1 := by
  have hcomp :
      qspAnglesOfQaoa (fun i ↦ -wholeGraphEvenGamma k i) (fun i ↦ 2 * wholeGraphEvenBeta k i) ∘
        (Fin.cast (by omega) : Fin (2 * k - 1 + 1) → Fin (2 * k)) =
      wholeGraphEvenQspAngles k ∘ Fin.cast (by omega) := by
    have hγ : (fun i ↦ -wholeGraphEvenGamma k i) = qaoaGammaOfQsp (wholeGraphEvenQspAngles k) := by
      funext i; dsimp only [wholeGraphEvenGamma]; ring
    have hβ : (fun i ↦ 2 * wholeGraphEvenBeta k i) = qaoaBetaOfQsp (wholeGraphEvenQspAngles k) := by
      funext i; dsimp only [wholeGraphEvenBeta]; ring
    rw [hγ, hβ, qspAnglesOfQaoa_inv]
  have hvec : qspPolyVec (2 * k - 1)
      (qspAnglesOfQaoa (fun i ↦ -wholeGraphEvenGamma k i) (fun i ↦ 2 * wholeGraphEvenBeta k i) ∘
        Fin.cast (by omega)) = wholeGraphEvenPair k := by
    rw [hcomp]; exact qspPolyVec_wholeGraphEvenQspAngles hk
  have hexp_j : ∀ j : Fin k,
      oneQubitExpectation k (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))
        (fun i ↦ -wholeGraphEvenGamma k i) (fun i ↦ 2 * wholeGraphEvenBeta k i) = -1 := by
    intro j
    rw [oneQubitExpectation_of_qspPair (by omega) _ _ _ hvec]
    suffices h0 : amplitudeVal (wholeGraphEvenPair k).1 (wholeGraphEvenPair k).2
        (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) = 0 by
      dsimp only [wholeGraphEvenPair] at h0
      rw [h0, norm_zero]; ring
    set z : ℂˣ := halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))
    rw [amplitudeVal_eq]
    dsimp only [wholeGraphEvenPair]
    simp only [map_mul, map_add, map_sub, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      evalLaurentC_mul, evalLaurentC_add, evalLaurentC_sub, evalLaurentC_C, evalLaurentC_T]
    have hz_pow : ∀ a b : ℤ, ((z ^ a : ℂˣ) : ℂ) * ((z ^ b : ℂˣ) : ℂ) = ((z ^ (a + b) : ℂˣ) : ℂ) :=
      fun a b ↦ by rw [← Units.val_mul, ← zpow_add]
    have hsimp :
        ((z ^ (-2 : ℤ) : ℂˣ) : ℂ) *
            ((2⁻¹ : ℂ) * (((z ^ (3 - 2 * (k : ℤ)) : ℂˣ) : ℂ) +
              ((z ^ (1 - 2 * (k : ℤ)) : ℂˣ) : ℂ))) +
          ((z ^ (2 : ℤ) : ℂˣ) : ℂ) *
            ((2⁻¹ : ℂ) * (((z ^ (-(3 - 2 * (k : ℤ))) : ℂˣ) : ℂ) +
              ((z ^ (-(1 - 2 * (k : ℤ))) : ℂˣ) : ℂ))) -
          Complex.I * ((2⁻¹ : ℂ) * (((z ^ (1 : ℤ) : ℂˣ) : ℂ) - ((z ^ (-1 : ℤ) : ℂˣ) : ℂ))) -
          Complex.I * ((2⁻¹ : ℂ) * (((z ^ (-1 : ℤ) : ℂˣ) : ℂ) - ((z ^ (-(-1 : ℤ)) : ℂˣ) : ℂ))) =
        (2⁻¹ : ℂ) * (((z ^ (1 : ℤ) : ℂˣ) : ℂ) + ((z ^ (-1 : ℤ) : ℂˣ) : ℂ)) *
          (((z ^ (2 * (k : ℤ)) : ℂˣ) : ℂ) + ((z ^ (-(2 * (k : ℤ))) : ℂˣ) : ℂ)) := by
      rw [neg_neg]
      have h1 : ((z ^ (-2 : ℤ) : ℂˣ) : ℂ) * ((z ^ (3 - 2 * (k : ℤ)) : ℂˣ) : ℂ) =
          ((z ^ (1 - 2 * (k : ℤ)) : ℂˣ) : ℂ) := by
        rw [hz_pow, show (-2 : ℤ) + (3 - 2 * (k : ℤ)) = 1 - 2 * (k : ℤ) by omega]
      have h2 : ((z ^ (-2 : ℤ) : ℂˣ) : ℂ) * ((z ^ (1 - 2 * (k : ℤ)) : ℂˣ) : ℂ) =
          ((z ^ (-1 - 2 * (k : ℤ)) : ℂˣ) : ℂ) := by
        rw [hz_pow, show (-2 : ℤ) + (1 - 2 * (k : ℤ)) = -1 - 2 * (k : ℤ) by omega]
      have h3 : ((z ^ (2 : ℤ) : ℂˣ) : ℂ) * ((z ^ (-(3 - 2 * (k : ℤ))) : ℂˣ) : ℂ) =
          ((z ^ (2 * (k : ℤ) - 1) : ℂˣ) : ℂ) := by
        rw [hz_pow, show (2 : ℤ) + -(3 - 2 * (k : ℤ)) = 2 * (k : ℤ) - 1 by omega]
      have h4 : ((z ^ (2 : ℤ) : ℂˣ) : ℂ) * ((z ^ (-(1 - 2 * (k : ℤ))) : ℂˣ) : ℂ) =
          ((z ^ (2 * (k : ℤ) + 1) : ℂˣ) : ℂ) := by
        rw [hz_pow, show (2 : ℤ) + -(1 - 2 * (k : ℤ)) = 2 * (k : ℤ) + 1 by omega]
      have h5 : ((z ^ (1 : ℤ) : ℂˣ) : ℂ) * ((z ^ (2 * (k : ℤ)) : ℂˣ) : ℂ) =
          ((z ^ (2 * (k : ℤ) + 1) : ℂˣ) : ℂ) := by
        rw [hz_pow, show (1 : ℤ) + 2 * (k : ℤ) = 2 * (k : ℤ) + 1 by omega]
      have h6 : ((z ^ (1 : ℤ) : ℂˣ) : ℂ) * ((z ^ (-(2 * (k : ℤ))) : ℂˣ) : ℂ) =
          ((z ^ (1 - 2 * (k : ℤ)) : ℂˣ) : ℂ) := by
        rw [hz_pow, show (1 : ℤ) + -(2 * (k : ℤ)) = 1 - 2 * (k : ℤ) by omega]
      have h7 : ((z ^ (-1 : ℤ) : ℂˣ) : ℂ) * ((z ^ (2 * (k : ℤ)) : ℂˣ) : ℂ) =
          ((z ^ (2 * (k : ℤ) - 1) : ℂˣ) : ℂ) := by
        rw [hz_pow, show (-1 : ℤ) + 2 * (k : ℤ) = 2 * (k : ℤ) - 1 by omega]
      have h8 : ((z ^ (-1 : ℤ) : ℂˣ) : ℂ) * ((z ^ (-(2 * (k : ℤ))) : ℂˣ) : ℂ) =
          ((z ^ (-1 - 2 * (k : ℤ)) : ℂˣ) : ℂ) := by
        rw [hz_pow, show (-1 : ℤ) + -(2 * (k : ℤ)) = -1 - 2 * (k : ℤ) by omega]
      linear_combination (2⁻¹ : ℂ) * h1 + (2⁻¹ : ℂ) * h2 + (2⁻¹ : ℂ) * h3 + (2⁻¹ : ℂ) * h4 -
        (2⁻¹ : ℂ) * h5 - (2⁻¹ : ℂ) * h6 - (2⁻¹ : ℂ) * h7 - (2⁻¹ : ℂ) * h8
    have hcos_zero : (((z ^ (2 * (k : ℤ)) : ℂˣ) : ℂ) + ((z ^ (-(2 * (k : ℤ))) : ℂˣ) : ℂ)) = 0 := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
      dsimp only [z]
      rw [halfAngleUnit_val, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hpos_arg : ((2 * (k : ℤ) : ℤ) : ℂ) *
          (Complex.I * ((Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)) / 2 : ℝ) : ℂ)) =
          Complex.I * (Real.pi / 2) + (j.val : ℂ) * (Complex.I * Real.pi) := by
        push_cast; field_simp [hk0]; ring
      have hneg_arg : ((-(2 * (k : ℤ)) : ℤ) : ℂ) *
          (Complex.I * ((Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)) / 2 : ℝ) : ℂ)) =
          -(Complex.I * (Real.pi / 2)) - (j.val : ℂ) * (Complex.I * Real.pi) := by
        push_cast; field_simp [hk0]; ring
      have hhalf_pos : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
        rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I
      have hhalf_neg : Complex.exp (-(Complex.I * (Real.pi / 2))) = -Complex.I := by
        rw [Complex.exp_neg, hhalf_pos, inv_I]
      have hpow_j : Complex.exp ((j.val : ℂ) * (Complex.I * Real.pi)) = (-1 : ℂ) ^ j.val := by
        rw [Complex.exp_nat_mul, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      have hpow_nj : Complex.exp (-((j.val : ℂ) * (Complex.I * Real.pi))) = (-1 : ℂ) ^ j.val := by
        rw [Complex.exp_neg, hpow_j, ← inv_pow, inv_neg, inv_one]
      rw [hpos_arg, hneg_arg, Complex.exp_add, sub_eq_add_neg, Complex.exp_add,
        hhalf_pos, hhalf_neg, hpow_j, hpow_nj]
      ring
    have hhalf_cast : ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hhalf_cast, hsimp, hcos_zero, mul_zero, mul_zero]
  rw [qaoaRatio_eq, qaoa_even_cycle_eq_oneQubit_sum (by omega) k]
  simp_rw [hexp_j]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hk0]; ring

/-- **Claim (`main.tex` §5.1, L516 `\label{claim:qaoa_whole_graph}`)**:
Suppose $n = 2k$. For any $p \ge k \ge 2$, the depth-$p$ QAOA attains maximum cut fraction `1`. -/
theorem qaoa_whole_graph {k p : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    IsGreatest
      (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦ qaoaRatio (2 * k) p params.1 params.2)
      1 := by
  have hk0 : (2 * (k : ℝ)) ≠ 0 := by positivity
  constructor
  · obtain ⟨γ', β', hEq⟩ := qaoaCostExpectation_mono_depth (n := 2 * k) hkp
      (wholeGraphEvenGamma k) (wholeGraphEvenBeta k)
    refine ⟨(γ', β'), ?_⟩
    dsimp only
    rw [qaoaRatio_eq, hEq, ← qaoaRatio_eq, qaoa_wholegraph_chosenangles hk]
  · rintro _ ⟨⟨γ, β⟩, rfl⟩
    dsimp only
    rw [qaoaRatio_eq]
    have hle := qaoaCostExpectation_le_n (2 * k) p γ β
    have hpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    calc
      (1 / ((2 * k : ℕ) : ℝ)) * qaoaCostExpectation (2 * k) p γ β
        ≤ (1 / ((2 * k : ℕ) : ℝ)) * ((2 * k : ℕ) : ℝ) := by gcongr
      _ = 1 := by field_simp [hpos.ne']

/-- Supremum form of `qaoa_whole_graph` (`main.tex` §5.1, L516). -/
theorem qaoa_whole_graph_sSup {k p : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    sSup (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
        qaoaRatio (2 * k) p params.1 params.2) = 1 :=
  (qaoa_whole_graph hk hkp).csSup_eq

/-- **Claim (`main.tex` §5.2, L676 `\label{claim:qaoa_odd_whole_graph}`)**:
Suppose $n = 2k + 1$. For any $p \ge k \ge 1$, the depth-$p$ QAOA attains the maximum odd-cycle
cut fraction $\frac{2k}{2k + 1} = \frac{n - 1}{n}$. -/
theorem qaoa_odd_whole_graph {k p : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    IsGreatest
      (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
        qaoaRatio (2 * k + 1) p params.1 params.2)
      ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) := by
  constructor
  · -- First achieve (2k)/(2k+1) at depth k using V = U_k + U_{k-1}, then pad to depth p.
    suffices hbase : ∃ γ β : Fin k → ℝ,
        qaoaRatio (2 * k + 1) k γ β = (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) by
      obtain ⟨γ, β, hγβ⟩ := hbase
      obtain ⟨γ', β', hEq⟩ := qaoaCostExpectation_mono_depth (n := 2 * k + 1) hkp γ β
      refine ⟨(γ', β'), ?_⟩
      dsimp only
      rw [qaoaRatio_eq, hEq, ← qaoaRatio_eq, hγβ]
    let V : ℝ[X] := Polynomial.Chebyshev.U ℝ (k : ℤ) + Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)
    have hVdeg : V.natDegree = k := by
      have hd1 := (chebyshevU_natDegree_and_lc k).1
      have hd0 := (chebyshevU_natDegree_and_lc (k - 1)).1
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd1]
    have hV1_eq : V.eval 1 = 2 * (k : ℝ) + 1 := by
      dsimp only [V]
      rw [Polynomial.eval_add, chebyshevU_eval_one k, chebyshevU_eval_one (k - 1)]
      rw [Nat.cast_sub hk]; push_cast; ring
    have hV1 : 0 < V.eval 1 := by rw [hV1_eq]; positivity
    have hVgt : ∀ y : ℝ, 1 < y → V.eval 1 ≤ V.eval y := by
      intro y hy
      dsimp only [V]
      rw [Polynomial.eval_add, Polynomial.eval_add, chebyshevU_eval_one k,
        chebyshevU_eval_one (k - 1)]
      exact add_le_add (chebyshevU_ge_of_one_le k hy.le)
        (chebyshevU_ge_of_one_le (k - 1) hy.le)
    have hVle : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |V.eval y| ≤ V.eval 1 := by
      intro y hy1 hy2
      dsimp only [V]
      rw [Polynomial.eval_add, Polynomial.eval_add, chebyshevU_eval_one k,
        chebyshevU_eval_one (k - 1)]
      exact (abs_add_le _ _).trans (add_le_add (abs_chebyshevU_le_of_abs_le_one k hy1 hy2)
        (abs_chebyshevU_le_of_abs_le_one (k - 1) hy1 hy2))
    obtain ⟨A, B, hAB, _, hamp⟩ := exists_laurentPair_of_chebyshev_hyp hk hVdeg hV1 hVgt hVle
    have hmem : oddCycleLaurentObj k (A, B) ∈
        Set.range (fun params : (Fin k → ℝ) × (Fin k → ℝ) ↦
          qaoaRatio (2 * k + 1) k params.1 params.2) := by
      rw [qaoa_odd_cycle_range_eq_laurent hk hk]
      exact ⟨(A, B), hAB, rfl⟩
    obtain ⟨⟨γ, β⟩, hγβ⟩ := hmem
    refine ⟨γ, β, ?_⟩
    dsimp only at hγβ
    rw [hγβ, oddCycleLaurentObj_eq_amplitudeVal k]
    suffices hzero : ∀ j : Fin k,
        amplitudeVal A B
          (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) = 0 by
      simp_rw [hzero, norm_zero]
      simp
    intro j
    set z : ℂˣ := halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))
    rw [← eval₂_amplitudeLaurent, hamp]
    have hmap_eval : ∀ f : ℝ[T;T⁻¹],
        LaurentPolynomial.eval₂ (RingHom.id ℂ) z
          (AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) f) = evalLaurentC f z := by
      intro f
      rw [evalLaurentC_eq]
      induction f using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | C_mul_T n a =>
        have hT : AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ)
            (LaurentPolynomial.T n : ℝ[T;T⁻¹]) = (LaurentPolynomial.T n : ℂ[T;T⁻¹]) := by
          ext m
          change (algebraMap ℝ ℂ) ((LaurentPolynomial.T n : ℝ[T;T⁻¹]).coeff m) =
            (LaurentPolynomial.T n : ℂ[T;T⁻¹]).coeff m
          rw [LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
          split_ifs <;> simp
        have hC : AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ)
            (LaurentPolynomial.C a : ℝ[T;T⁻¹]) = (LaurentPolynomial.C (a : ℂ) : ℂ[T;T⁻¹]) := by
          ext m
          change (algebraMap ℝ ℂ) ((LaurentPolynomial.C a : ℝ[T;T⁻¹]).coeff m) =
            (LaurentPolynomial.C (a : ℂ) : ℂ[T;T⁻¹]).coeff m
          rw [← mul_one (LaurentPolynomial.C a), ← mul_one (LaurentPolynomial.C (a : ℂ)),
            ← LaurentPolynomial.T_zero, ← LaurentPolynomial.T_zero, coeff_C_mul, coeff_C_mul,
            LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
          split_ifs <;> simp
        rw [map_mul, hC, hT, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
          map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply]
        rfl
    rw [hmap_eval, evalLaurentC_mul, chebyshevU_add_prev_laurentCosTwo hk]
    suffices hsum0 :
        evalLaurentC (∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (LaurentPolynomial.T (2 * m) : ℝ[T;T⁻¹]))
          z = 0 by
      rw [hsum0, mul_zero]
    rw [evalLaurentC_eq, map_sum]
    have hreindex :
        ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) z (LaurentPolynomial.T (2 * m)) =
          ((z ^ (-(2 * (k : ℤ))) : ℂˣ) : ℂ) *
            ∑ r : Fin (2 * k + 1),
              Complex.exp (Complex.I *
                ((2 * Real.pi * (((j.val + 1 : ℕ) : ℤ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) *
                  (r.val : ℝ) : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m hm ↦ ⟨(m + (k : ℤ)).toNat, by
          rw [Finset.mem_Icc] at hm; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb heq
        rw [Finset.mem_Icc] at ha hb
        have hv := congr_arg Fin.val heq; dsimp only at hv; omega
      · intro r _
        refine ⟨(r.val : ℤ) - (k : ℤ), ?_, ?_⟩
        · rw [Finset.mem_Icc]; omega
        · ext; dsimp only; omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
        dsimp only [z]
        rw [halfAngleUnit_val, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
        congr 1
        have hcast : (((m + (k : ℤ)).toNat : ℕ) : ℂ) = (m : ℂ) + (k : ℂ) := by
          exact_mod_cast (show ((m + (k : ℤ)).toNat : ℤ) = m + k by omega)
        push_cast
        rw [hcast]
        have hk0 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (2 * k + 1 : ℕ) ≠ 0 by omega)
        field_simp [hk0]; ring
    rw [hreindex]
    have hndvd : ¬ (((2 * k + 1 : ℕ) : ℤ) ∣ ((j.val + 1 : ℕ) : ℤ)) := by
      rintro ⟨q, hq⟩
      push_cast at hq
      have hpos : (0 : ℤ) < (j.val : ℤ) + 1 := by omega
      have hlt : (j.val : ℤ) + 1 < 2 * (k : ℤ) + 1 := by omega
      have hq1 : 1 ≤ q := by nlinarith
      nlinarith
    rw [sum_exp_nat_mul_eq_zero (N := 2 * k + 1) (by omega) hndvd, mul_zero]
  · rintro _ ⟨⟨γ, β⟩, rfl⟩
    dsimp only
    rw [qaoaRatio_eq]
    have hle := qaoaCostExpectation_le_sub_one_of_odd (n := 2 * k + 1) ⟨k, rfl⟩ p γ β
    have hpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    calc
      (1 / ((2 * k + 1 : ℕ) : ℝ)) * qaoaCostExpectation (2 * k + 1) p γ β
        ≤ (1 / ((2 * k + 1 : ℕ) : ℝ)) * (((2 * k + 1 : ℕ) : ℝ) - 1) := by gcongr
      _ = (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
          push_cast; field_simp [hpos.ne']; ring

/-- Supremum form of `qaoa_odd_whole_graph` (`main.tex` §5.2, L676). -/
theorem qaoa_odd_whole_graph_sSup {k p : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    sSup (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
        qaoaRatio (2 * k + 1) p params.1 params.2) =
      (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) :=
  (qaoa_odd_whole_graph hk hkp).csSup_eq

/-! ### 4. Headline Theorems 1 and 2 (`main.tex` §1.1, L105 & L112) -/

/-- **Theorem 1 (The QAOA cannot see the whole graph, `main.tex` §1.1, L105 `\label{thm:ring}`)**:
For any cycle graph $C_n$ and depth $p$ satisfying $n \ge 2p + 2$,
$$\frac{1}{n} \max_{\vec{\gamma}, \vec{\beta}}
    \bra{\vec{\gamma}, \vec{\beta}} H_C \ket{\vec{\gamma}, \vec{\beta}}
  = \frac{2p + 1}{2p + 2}.$$ -/
theorem qaoa_ring_cannot_see {n p : ℕ} (hnp : 2 * p + 2 ≤ n) :
    IsGreatest
      (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦ qaoaRatio n p params.1 params.2)
      ((2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2)) := by
  have hk_gt : p < p + 1 := by omega
  have h2k : 2 * p + 2 ≤ 2 * (p + 1) := by omega
  constructor
  · obtain ⟨γ, β, hge⟩ := qaoa_not_whole_graph_lower hk_gt
    have hle := qaoa_not_wholegraph_upper hk_gt γ β
    refine ⟨(γ, β), ?_⟩
    dsimp only
    rw [qaoa_scale_invariance hnp h2k γ β]
    exact le_antisymm hle hge
  · rintro _ ⟨⟨γ, β⟩, rfl⟩
    dsimp only
    rw [qaoa_scale_invariance hnp h2k γ β]
    exact qaoa_not_wholegraph_upper hk_gt γ β

/-- Supremum form of **Theorem 1** (`main.tex` §1.1, L105 `\label{thm:ring}`). -/
theorem qaoa_ring_cannot_see_sSup {n p : ℕ} (hnp : 2 * p + 2 ≤ n) :
    sSup (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦ qaoaRatio n p params.1 params.2) =
      (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2) :=
  (qaoa_ring_cannot_see hnp).csSup_eq

/-- **Theorem 2 (The QAOA sees the whole graph, `main.tex` §1.1, L112 `\label{thm:ring2}`)**:
For any cycle graph $C_n$ ($n \ge 3$) and depth $p$ satisfying $n < 2p + 2$,
$$\frac{1}{n} \max_{\vec{\gamma}, \vec{\beta}}
    \bra{\vec{\gamma}, \vec{\beta}} H_C \ket{\vec{\gamma}, \vec{\beta}}
  = \begin{cases} 1 & \text{if } n \text{ is even,} \\
    \frac{n - 1}{n} & \text{if } n \text{ is odd.} \end{cases}$$ -/
theorem qaoa_ring_sees_whole_graph {n p : ℕ} (hn3 : 3 ≤ n) (hnp : n < 2 * p + 2) :
    IsGreatest
      (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦ qaoaRatio n p params.1 params.2)
      (if Even n then (1 : ℝ) else ((n : ℝ) - 1) / (n : ℝ)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, ite_eq_left_of_eq_true _ _ (eq_true ⟨k, by omega⟩)]
    exact qaoa_whole_graph (by omega) (by omega)
  · have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have heq : (((2 * k + 1 : ℕ) : ℝ) - 1) / ((2 * k + 1 : ℕ) : ℝ) =
        (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by push_cast; ring
    rw [heq]
    exact qaoa_odd_whole_graph (by omega) (by omega)

/-- Supremum form of **Theorem 2** (`main.tex` §1.1, L112 `\label{thm:ring2}`). -/
theorem qaoa_ring_sees_whole_graph_sSup {n p : ℕ} (hn3 : 3 ≤ n) (hnp : n < 2 * p + 2) :
    sSup (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦ qaoaRatio n p params.1 params.2) =
      if Even n then (1 : ℝ) else ((n : ℝ) - 1) / (n : ℝ) :=
  (qaoa_ring_sees_whole_graph hn3 hnp).csSup_eq

/-! ### 5. Unconditional non-degenerate concrete witnesses -/

/-- Non-degenerate concrete witness for Theorem 1 on $C_4$ at depth $p = 1$: optimal ratio $3/4$. -/
theorem witness_cycle4_depth1 :
    IsGreatest
      (Set.range fun params : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ qaoaRatio 4 1 params.1 params.2)
      (3 / 4 : ℝ) := by
  have h := qaoa_ring_cannot_see (n := 4) (p := 1) (by omega)
  convert h using 1
  norm_num

/-- Non-degenerate concrete witness for Theorem 1 on $C_5$ at depth $p = 1$: optimal ratio $3/4$. -/
theorem witness_cycle5_depth1 :
    IsGreatest
      (Set.range fun params : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ qaoaRatio 5 1 params.1 params.2)
      (3 / 4 : ℝ) := by
  have h := qaoa_ring_cannot_see (n := 5) (p := 1) (by omega)
  convert h using 1
  norm_num

/-- Non-degenerate concrete witness for Theorem 2 on $C_3$ at depth $p = 1$: optimal ratio $2/3$. -/
theorem witness_cycle3_depth1 :
    IsGreatest
      (Set.range fun params : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ qaoaRatio 3 1 params.1 params.2)
      (2 / 3 : ℝ) := by
  have h := qaoa_ring_sees_whole_graph (n := 3) (p := 1) (by omega) (by omega)
  have hnot : ¬ Even (3 : ℕ) := by decide
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at h
  simpa [show ((3 : ℝ) - 1) / 3 = 2 / 3 by norm_num] using h

/-- Non-degenerate concrete witness for Theorem 2 & explicit optimal angles on $C_4$ at depth
$p = 2$: exact cut fraction `1`. -/
theorem witness_cycle4_depth2 :
    qaoaRatio 4 2 (wholeGraphEvenGamma 2) (wholeGraphEvenBeta 2) = 1 :=
  qaoa_wholegraph_chosenangles (k := 2) (by omega)

end Papers.arxiv_2606_29562
