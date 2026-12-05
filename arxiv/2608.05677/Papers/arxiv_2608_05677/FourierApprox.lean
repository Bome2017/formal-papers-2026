module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quansen Jiu, Yuhan Cao, "Periodic Solutions
   to the Steady Viscous Burgers Equation: A Constructive Example", arXiv:2608.05677,
   https://arxiv.org/abs/2608.05677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2608_05677.FourierSeries

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Product Closure and Tridiagonal Solvers for Exponentially Decaying Fourier Series

Algebraic closure and characteristic tridiagonal solvers for Section 2 of Jiu and Cao,
*Periodic Solutions to the Steady Viscous Burgers Equation: A Constructive Example*
(`arXiv:2608.05677`):

1. **Product closure**: `cosFourierSeries_mul_cosFourierSeries`,
   `sinFourierSeries_mul_sinFourierSeries`, and `sinFourierSeries_mul_cosFourierSeries`,
   proving that products of exponentially decaying polynomial-coefficient Fourier series
   remain of the same form with controlled polynomial degree.
2. **Tridiagonal series solvers**: `solve_tridiag_cosFourierSeries` and
   `solve_tridiag_sinFourierSeries`, explicitly solving `-(2 + cos x) u = R` for both even
   (cosine) and odd (sine) right-hand sides when `t = -2 + √3`.

## Main declarations

* `Papers.arxiv_2608_05677.cosFourierSeries_mul_cosFourierSeries`
* `Papers.arxiv_2608_05677.sinFourierSeries_mul_sinFourierSeries`
* `Papers.arxiv_2608_05677.sinFourierSeries_mul_cosFourierSeries`
* `Papers.arxiv_2608_05677.solve_tridiag_cosFourierSeries`
* `Papers.arxiv_2608_05677.solve_tridiag_sinFourierSeries`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_05677

open Filter Polynomial Set
open scoped Real

/-! ### Index-reordering equivalences for trigonometric series products -/

private def diagSumEquiv : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun q := (q.2.1, q.1 - q.2.1)
  left_inv p := by ext <;> simp
  right_inv q := by
    rcases q with ⟨n, ⟨i, hi⟩⟩
    have h1 : i + (n - i) = n := by omega
    refine Sigma.ext h1 ?_
    exact (Fin.heq_ext_iff (by omega : i + (n - i) + 1 = n + 1)).mpr rfl

private def triSplitEquiv : ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun
    | .inl j => (j, j)
    | .inr (.inl (j, d)) => (j, j + d + 1)
    | .inr (.inr (k, d)) => (k + d + 1, k)
  invFun p :=
    if h : p.1 = p.2 then .inl p.1
    else if hlt : p.1 < p.2 then .inr (.inl (p.1, p.2 - p.1 - 1))
    else .inr (.inr (p.2, p.1 - p.2 - 1))
  left_inv x := by
    rcases x with j | ⟨j, d⟩ | ⟨k, d⟩ <;> dsimp <;> split_ifs
    · rfl
    · omega
    · omega
    · omega
    · congr 2
      ext <;> omega
    · omega
    · omega
    · omega
    · congr 2
      ext <;> omega
  right_inv p := by
    rcases p with ⟨j, k⟩
    dsimp
    split_ifs with h1 h2
    · ext <;> simp [h1]
    · dsimp; ext <;> omega
    · dsimp; ext <;> omega

private lemma summable_prod_of_abs {α β : ℕ → ℝ}
    (hα : Summable fun n ↦ |α n|) (hβ : Summable fun n ↦ |β n|) :
    Summable fun p : ℕ × ℕ ↦ |α p.1 * β p.2| := by
  have hp : Summable fun p : ℕ × ℕ ↦ |α p.1| * |β p.2| := hα.mul_of_nonneg hβ
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  simpa only [abs_mul] using hp

private lemma tsum_diagSum {γ : ℕ → ℕ → ℝ} (hγ : Summable fun p : ℕ × ℕ ↦ ‖γ p.1 p.2‖) :
    Summable (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), γ j (n - j)) ∧
      (∑' p : ℕ × ℕ, γ p.1 p.2) =
        ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), γ j (n - j) := by
  have h1 : Summable fun p : ℕ × ℕ ↦ γ p.1 p.2 := hγ.of_norm
  have h2 : Summable (fun q : Σ n : ℕ, Fin (n + 1) ↦ γ q.2.1 (q.1 - q.2.1)) :=
    (diagSumEquiv.symm.summable_iff (f := fun p : ℕ × ℕ ↦ γ p.1 p.2)).mpr h1
  have hsig := h2.sigma
  have hs_eq : (fun n : ℕ ↦ ∑' j : Fin (n + 1), γ j.1 (n - j.1)) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), γ j (n - j) := by
    ext n
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  refine ⟨?_, ?_⟩
  · refine hsig.congr fun n ↦ ?_
    simpa using congrFun hs_eq n
  · rw [← diagSumEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ γ p.1 p.2)]
    change (∑' q : Σ n : ℕ, Fin (n + 1), γ q.2.1 (q.1 - q.2.1)) = _
    rw [h2.tsum_sigma' (fun n ↦ (hasSum_fintype _).summable)]
    exact tsum_congr fun n ↦ congrFun hs_eq n

private lemma tsum_triSplit {γ : ℕ → ℕ → ℝ} (hγ : Summable fun p : ℕ × ℕ ↦ ‖γ p.1 p.2‖) :
    Summable (fun j : ℕ ↦ γ j j) ∧
      Summable (fun d : ℕ ↦ ∑' j : ℕ, γ j (j + d + 1)) ∧
      Summable (fun d : ℕ ↦ ∑' k : ℕ, γ (k + d + 1) k) ∧
      (∀ d : ℕ, Summable fun j : ℕ ↦ γ j (j + d + 1)) ∧
      (∀ d : ℕ, Summable fun k : ℕ ↦ γ (k + d + 1) k) ∧
      (∑' p : ℕ × ℕ, γ p.1 p.2) =
        (∑' j : ℕ, γ j j) +
          (∑' d : ℕ, ∑' j : ℕ, γ j (j + d + 1)) +
          (∑' d : ℕ, ∑' k : ℕ, γ (k + d + 1) k) := by
  have h1 : Summable fun p : ℕ × ℕ ↦ γ p.1 p.2 := hγ.of_norm
  have hs : Summable fun x : ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ↦
      γ (triSplitEquiv x).1 (triSplitEquiv x).2 :=
    (triSplitEquiv.summable_iff (f := fun p : ℕ × ℕ ↦ γ p.1 p.2)).mpr h1
  have hs_inl : Summable fun j : ℕ ↦ γ j j :=
    (hs.comp_injective Sum.inl_injective).congr fun _ ↦ rfl
  have hs_in : Summable fun y : (ℕ × ℕ) ⊕ (ℕ × ℕ) ↦
      γ (triSplitEquiv (.inr y)).1 (triSplitEquiv (.inr y)).2 :=
    hs.comp_injective Sum.inr_injective
  have hs1 : Summable fun p : ℕ × ℕ ↦ γ p.1 (p.1 + p.2 + 1) :=
    (hs_in.comp_injective Sum.inl_injective).congr fun _ ↦ rfl
  have hs2 : Summable fun p : ℕ × ℕ ↦ γ (p.1 + p.2 + 1) p.1 :=
    (hs_in.comp_injective Sum.inr_injective).congr fun _ ↦ rfl
  have hs1_comm : Summable fun p : ℕ × ℕ ↦ γ p.2 (p.2 + p.1 + 1) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ ↦ γ p.1 (p.1 + p.2 + 1))).mpr hs1
  have hs2_comm : Summable fun p : ℕ × ℕ ↦ γ (p.2 + p.1 + 1) p.2 :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ ↦ γ (p.1 + p.2 + 1) p.1)).mpr hs2
  have hs1_row : ∀ d : ℕ, Summable fun j : ℕ ↦ γ j (j + d + 1) := fun d ↦
    (hs1_comm.comp_injective (fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2 :
      Function.Injective fun j : ℕ ↦ (d, j))).congr fun _ ↦ rfl
  have hs2_row : ∀ d : ℕ, Summable fun k : ℕ ↦ γ (k + d + 1) k := fun d ↦
    (hs2_comm.comp_injective (fun k₁ k₂ h ↦ (Prod.ext_iff.mp h).2 :
      Function.Injective fun k : ℕ ↦ (d, k))).congr fun _ ↦ rfl
  refine ⟨hs_inl, hs1_comm.prod, hs2_comm.prod, hs1_row, hs2_row, ?_⟩
  rw [← triSplitEquiv.tsum_eq (fun p : ℕ × ℕ ↦ γ p.1 p.2),
    Summable.tsum_sum (f := fun x ↦ γ (triSplitEquiv x).1 (triSplitEquiv x).2)
      (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective),
    Summable.tsum_sum (f := fun y ↦ γ (triSplitEquiv (.inr y)).1 (triSplitEquiv (.inr y)).2)
      (hs_in.comp_injective Sum.inl_injective) (hs_in.comp_injective Sum.inr_injective)]
  have hs1' : (∑' p : ℕ × ℕ, γ p.1 (p.1 + p.2 + 1)) =
      ∑' d : ℕ, ∑' j : ℕ, γ j (j + d + 1) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ γ p.1 (p.1 + p.2 + 1))]
    exact hs1_comm.tsum_prod
  have hs2' : (∑' p : ℕ × ℕ, γ (p.1 + p.2 + 1) p.1) =
      ∑' d : ℕ, ∑' k : ℕ, γ (k + d + 1) k := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ γ (p.1 + p.2 + 1) p.1)]
    exact hs2_comm.tsum_prod
  change (∑' j : ℕ, γ j j) +
      ((∑' p : ℕ × ℕ, γ p.1 (p.1 + p.2 + 1)) +
       (∑' p : ℕ × ℕ, γ (p.1 + p.2 + 1) p.1)) = _
  rw [hs1', hs2', add_assoc]

private lemma tsum_pair_trig_norm {α β : ℕ → ℝ} {f : ℕ × ℕ → ℝ}
    (hα : Summable fun n ↦ |α n|) (hβ : Summable fun n ↦ |β n|)
    (hf : ∀ j k : ℕ, ‖f (j, k)‖ ≤ (1 / 2 : ℝ) * |α j * β k|) :
    Summable fun p : ℕ × ℕ ↦ ‖f p‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hf p.1 p.2)
    ((summable_prod_of_abs hα hβ).mul_left (1 / 2))

private lemma sum_range_succ_split (f : ℕ → ℝ) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 2), f j =
      f 0 + f (d + 1) + ∑ j ∈ Finset.Icc 1 d, f j := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d)]
  have hIco : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := rfl
  rw [hIco]
  ring

private lemma sum_Icc_one_eq_range_sub (P Q : Polynomial ℝ) (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, P.eval (j : ℝ) * Q.eval (((d + 1 - j : ℕ) : ℝ)) =
      (polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) - P.eval 0 * Q.eval ((d + 1 : ℕ) : ℝ) := by
  rw [polyConvRange_eval, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d)]
  have hIco : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := rfl
  rw [hIco]
  simp

/-! ### Product closure for `cosFourierSeries` and `sinFourierSeries` -/

private def fourierSeq (t a₀ : ℝ) (P : Polynomial ℝ) : ℕ → ℝ
  | 0 => a₀ / 2
  | n + 1 => t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ)

@[simp]
private lemma fourierSeq_zero (t a₀ : ℝ) (P : Polynomial ℝ) :
    fourierSeq t a₀ P 0 = a₀ / 2 := rfl

@[simp]
private lemma fourierSeq_succ (t a₀ : ℝ) (P : Polynomial ℝ) (n : ℕ) :
    fourierSeq t a₀ P (n + 1) = t ^ (n + 1) * P.eval ((n + 1 : ℕ) : ℝ) := rfl

private lemma summable_fourierSeq_abs {t : ℝ} (ht : |t| < 1) (a₀ : ℝ) (P : Polynomial ℝ) :
    Summable fun n ↦ |fourierSeq t a₀ P n| := by
  rw [← summable_nat_add_iff 1]
  simpa [fourierSeq] using summable_cosFourierSeries_coeff ht P

private lemma summable_tailWeight {t : ℝ} (ht : |t| < 1) (P : Polynomial ℝ) (d : ℕ) :
    Summable fun j : ℕ ↦
      |t ^ (2 * (j + 1)) * P.eval ((j + 1 : ℕ) : ℝ)| * ((j + 1 : ℕ) : ℝ) ^ d := by
  have htsq : |t ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg t, abs_lt.mp ht]
  simpa only [pow_mul] using summable_abs_pow_mul_poly htsq P d

private def tailPoly (t : ℝ) (P Q : Polynomial ℝ) : Polynomial ℝ :=
  polyTailShift (fun j ↦ t ^ (2 * (j + 1)) * P.eval ((j + 1 : ℕ) : ℝ)) Q

private lemma tailPoly_natDegree_le (t : ℝ) (P Q : Polynomial ℝ) :
    (tailPoly t P Q).natDegree ≤ Q.natDegree :=
  polyTailShift_natDegree_le _ Q

private lemma tailPoly_eval {t : ℝ} (ht : |t| < 1) (P Q : Polynomial ℝ) (d : ℕ) :
    (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) =
      ∑' j : ℕ, t ^ (2 * (j + 1)) * P.eval ((j + 1 : ℕ) : ℝ) *
        Q.eval (((j + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ)) :=
  polyTailShift_eval (summable_tailWeight ht P) Q ((d + 1 : ℕ) : ℝ)

private lemma fourierSeq_tail1 {t : ℝ} (ht : |t| < 1) (c₀ d₀ : ℝ)
    (P Q : Polynomial ℝ) (d : ℕ) :
    (∑' j : ℕ, fourierSeq t c₀ P (j + 1) * fourierSeq t d₀ Q (j + 1 + d + 1)) =
      t ^ (d + 1) * (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) := by
  rw [tailPoly_eval ht, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [Nat.add_assoc (j + 1) d 1]
  simp only [fourierSeq_succ]
  have hpow : t ^ (d + 1) * t ^ (2 * (j + 1)) = t ^ (j + 1) * t ^ (j + 1 + (d + 1)) := by
    rw [show 2 * (j + 1) = (j + 1) + (j + 1) by omega, pow_add, pow_add]; ring
  have hcast : ((j + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) = ((j + 1 + (d + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  calc t ^ (j + 1) * P.eval ((j + 1 : ℕ) : ℝ) *
        (t ^ (j + 1 + (d + 1)) * Q.eval ((j + 1 + (d + 1) : ℕ) : ℝ))
      = (t ^ (j + 1) * t ^ (j + 1 + (d + 1))) * P.eval ((j + 1 : ℕ) : ℝ) *
          Q.eval ((j + 1 + (d + 1) : ℕ) : ℝ) := by ring
    _ = t ^ (d + 1) * (t ^ (2 * (j + 1)) * P.eval ((j + 1 : ℕ) : ℝ) *
          Q.eval ((j + 1 + (d + 1) : ℕ) : ℝ)) := by rw [← hpow]; ring

private lemma fourierSeq_tail2 {t : ℝ} (ht : |t| < 1) (c₀ d₀ : ℝ)
    (P Q : Polynomial ℝ) (d : ℕ) :
    (∑' k : ℕ, fourierSeq t c₀ P (k + 1 + d + 1) * fourierSeq t d₀ Q (k + 1)) =
      t ^ (d + 1) * (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ) := by
  rw [tailPoly_eval ht, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.add_assoc (k + 1) d 1]
  simp only [fourierSeq_succ]
  have hpow : t ^ (d + 1) * t ^ (2 * (k + 1)) = t ^ (k + 1 + (d + 1)) * t ^ (k + 1) := by
    rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add, pow_add]; ring
  have hcast : ((k + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) = ((k + 1 + (d + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  calc t ^ (k + 1 + (d + 1)) * P.eval ((k + 1 + (d + 1) : ℕ) : ℝ) *
        (t ^ (k + 1) * Q.eval ((k + 1 : ℕ) : ℝ))
      = (t ^ (k + 1 + (d + 1)) * t ^ (k + 1)) * Q.eval ((k + 1 : ℕ) : ℝ) *
          P.eval ((k + 1 + (d + 1) : ℕ) : ℝ) := by ring
    _ = t ^ (d + 1) * (t ^ (2 * (k + 1)) * Q.eval ((k + 1 : ℕ) : ℝ) *
          P.eval ((k + 1 + (d + 1) : ℕ) : ℝ)) := by rw [← hpow]; ring

private lemma fourierSeq_conv_Icc (t c₀ d₀ : ℝ) (P Q : Polynomial ℝ) (d : ℕ) :
    (∑ j ∈ Finset.Icc 1 d, fourierSeq t c₀ P j * fourierSeq t d₀ Q (d + 1 - j)) =
      t ^ (d + 1) * ((polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) -
        P.eval 0 * Q.eval ((d + 1 : ℕ) : ℝ)) := by
  rw [← sum_Icc_one_eq_range_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d + 1 - (j' + 1) by omega)
  rw [hk']
  simp only [fourierSeq_succ]
  have hpow : t ^ (d + 1) = t ^ (j' + 1) * t ^ (k' + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

theorem cosFourierSeries_mul_cosFourierSeries {t : ℝ} (ht : |t| < 1)
    (c₀ d₀ : ℝ) (P Q : Polynomial ℝ) :
    ∃ (r₀ : ℝ) (R : Polynomial ℝ),
      R.natDegree ≤ P.natDegree + Q.natDegree + 1 ∧
      ∀ x : ℝ,
        cosFourierSeries t c₀ P x * cosFourierSeries t d₀ Q x = cosFourierSeries t r₀ R x := by
  let α : ℕ → ℝ := fourierSeq t c₀ P
  let β : ℕ → ℝ := fourierSeq t d₀ Q
  have hα : Summable fun n ↦ |α n| := summable_fourierSeq_abs ht c₀ P
  have hβ : Summable fun n ↦ |β n| := summable_fourierSeq_abs ht d₀ Q
  let R : Polynomial ℝ :=
    (1 / 2 : ℝ) •
      (polyConvRange P Q + Polynomial.C (c₀ - P.eval 0) * Q + Polynomial.C d₀ * P +
        tailPoly t P Q + tailPoly t Q P)
  let r₀ : ℝ := c₀ * d₀ / 2 + ∑' j : ℕ, α (j + 1) * β (j + 1)
  refine ⟨r₀, R, ?_, fun x ↦ ?_⟩
  · refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans
            (max_le (polyConvRange_natDegree_le P Q) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
      · exact (tailPoly_natDegree_le t P Q).trans (by omega)
    · exact (tailPoly_natDegree_le t Q P).trans (by omega)
  · have hsf : Summable fun j : ℕ ↦ α j * Real.cos ((j : ℝ) * x) :=
      .of_norm_bounded hα fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsg : Summable fun k : ℕ ↦ β k * Real.cos ((k : ℝ) * x) :=
      .of_norm_bounded hβ fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hf_eq : cosFourierSeries t c₀ P x = ∑' j : ℕ, α j * Real.cos ((j : ℝ) * x) := by
      rw [hsf.tsum_eq_zero_add]; simp [α, cosFourierSeries_apply]
    have hg_eq : cosFourierSeries t d₀ Q x = ∑' k : ℕ, β k * Real.cos ((k : ℝ) * x) := by
      rw [hsg.tsum_eq_zero_add]; simp [β, cosFourierSeries_apply]
    have hmul : cosFourierSeries t c₀ P x * cosFourierSeries t d₀ Q x =
        ∑' p : ℕ × ℕ, (α p.1 * Real.cos ((p.1 : ℝ) * x)) * (β p.2 * Real.cos ((p.2 : ℝ) * x)) := by
      rw [hf_eq, hg_eq]
      exact tsum_mul_tsum_of_summable_norm hsf.norm hsg.norm
    have hnorm_add : Summable fun p : ℕ × ℕ ↦
        ‖(1 / 2 : ℝ) * (α p.1 * β p.2 * Real.cos (((p.1 + p.2 : ℕ) : ℝ) * x))‖ :=
      tsum_pair_trig_norm hα hβ fun j k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (by norm_num)
    have hnorm_sub : Summable fun p : ℕ × ℕ ↦
        ‖(1 / 2 : ℝ) * (α p.1 * β p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x))‖ :=
      tsum_pair_trig_norm hα hβ fun j k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (by norm_num)
    have hsplit_pt : (fun p : ℕ × ℕ ↦
        (α p.1 * Real.cos ((p.1 : ℝ) * x)) * (β p.2 * Real.cos ((p.2 : ℝ) * x))) =
        fun p ↦ (1 / 2 : ℝ) * (α p.1 * β p.2 * Real.cos (((p.1 + p.2 : ℕ) : ℝ) * x)) +
          (1 / 2 : ℝ) * (α p.1 * β p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x)) := by
      ext ⟨j, k⟩; push_cast; rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
    rw [hmul, hsplit_pt, hnorm_add.of_norm.tsum_add hnorm_sub.of_norm]
    obtain ⟨hdiag_s, hdiag_eq⟩ := tsum_diagSum (γ := fun j k ↦
      (1 / 2 : ℝ) * (α j * β k * Real.cos (((j + k : ℕ) : ℝ) * x))) hnorm_add
    obtain ⟨h0_s, h1_s, h2_s, _, _, htri_eq⟩ := tsum_triSplit (γ := fun j k ↦
      (1 / 2 : ℝ) * (α j * β k * Real.cos (((j : ℝ) - (k : ℝ)) * x))) hnorm_sub
    obtain ⟨_, _, _, hc1_row, hc2_row, _⟩ := tsum_triSplit (γ := fun j k ↦
      α j * β k) (by simpa [Real.norm_eq_abs] using summable_prod_of_abs hα hβ)
    rw [hdiag_eq, htri_eq, hdiag_s.tsum_eq_zero_add, h0_s.tsum_eq_zero_add]
    have hdiag_n : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1),
        (1 / 2 : ℝ) * (α j * β (n - j) * Real.cos (((j + (n - j) : ℕ) : ℝ) * x))) =
        ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), α j * β (n - j)) *
          Real.cos ((n : ℝ) * x) := fun n ↦ by
      calc (∑ j ∈ Finset.range (n + 1),
            (1 / 2 : ℝ) * (α j * β (n - j) * Real.cos (((j + (n - j) : ℕ) : ℝ) * x)))
          = ∑ j ∈ Finset.range (n + 1),
              ((1 / 2 : ℝ) * (α j * β (n - j))) * Real.cos ((n : ℝ) * x) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show j + (n - j) = n by omega]
            ring
        _ = ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), α j * β (n - j)) *
              Real.cos ((n : ℝ) * x) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hdiag_tail :
        (∑' d : ℕ, ∑ j ∈ Finset.range (d + 2),
          (1 / 2 : ℝ) * (α j * β (d + 1 - j) * Real.cos (((j + (d + 1 - j) : ℕ) : ℝ) * x))) =
        ∑' d : ℕ, ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 2), α j * β (d + 1 - j)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x) :=
      tsum_congr fun d ↦ hdiag_n (d + 1)
    have h1_simp : (∑' d : ℕ, ∑' j : ℕ,
        (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.cos (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x))) =
        ∑' d : ℕ, ((1 / 2 : ℝ) * (∑' j : ℕ, α j * β (j + d + 1))) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      refine tsum_congr fun d ↦ ?_
      have hcos_d : ∀ j : ℕ,
          (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.cos (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α j * β (j + d + 1))) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := fun j ↦ by
        rw [show ((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x = -(((d + 1 : ℕ) : ℝ) * x) by
          push_cast; ring, Real.cos_neg]
        ring
      simp_rw [hcos_d, tsum_mul_right, tsum_mul_left]
    have h2_simp : (∑' d : ℕ, ∑' k : ℕ,
        (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.cos ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x))) =
        ∑' d : ℕ, ((1 / 2 : ℝ) * (∑' k : ℕ, α (k + d + 1) * β k)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      refine tsum_congr fun d ↦ ?_
      have hcos_d : ∀ k : ℕ,
          (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.cos ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α (k + d + 1) * β k)) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := fun k ↦ by
        rw [show (((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x = ((d + 1 : ℕ) : ℝ) * x by
          push_cast; ring]
        ring
      simp_rw [hcos_d, tsum_mul_right, tsum_mul_left]
    have hs_diag_cos : Summable fun d : ℕ ↦
        ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 2), α j * β (d + 1 - j)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x) :=
      ((summable_nat_add_iff 1).mpr hdiag_s).congr fun d ↦ hdiag_n (d + 1)
    have hs_tri1_cos : Summable fun d : ℕ ↦
        ((1 / 2 : ℝ) * (∑' j : ℕ, α j * β (j + d + 1))) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      refine h1_s.congr fun d ↦ ?_
      have hcos_d : ∀ j : ℕ,
          (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.cos (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α j * β (j + d + 1))) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := fun j ↦ by
        rw [show ((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x = -(((d + 1 : ℕ) : ℝ) * x) by
          push_cast; ring, Real.cos_neg]
        ring
      simp_rw [hcos_d, tsum_mul_right, tsum_mul_left]
    have hs_tri2_cos : Summable fun d : ℕ ↦
        ((1 / 2 : ℝ) * (∑' k : ℕ, α (k + d + 1) * β k)) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      refine h2_s.congr fun d ↦ ?_
      have hcos_d : ∀ k : ℕ,
          (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.cos ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α (k + d + 1) * β k)) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := fun k ↦ by
        rw [show (((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x = ((d + 1 : ℕ) : ℝ) * x by
          push_cast; ring]
        ring
      simp_rw [hcos_d, tsum_mul_right, tsum_mul_left]
    rw [hdiag_tail, h1_simp, h2_simp]
    have h0_const :
        (∑ j ∈ Finset.range 1,
          (1 / 2 : ℝ) * (α j * β (0 - j) * Real.cos (((j + (0 - j) : ℕ) : ℝ) * x))) +
        ((1 / 2 : ℝ) * (α 0 * β 0 * Real.cos (((0 : ℝ) - (0 : ℝ)) * x)) +
          ∑' j : ℕ, (1 / 2 : ℝ) * (α (j + 1) * β (j + 1) *
            Real.cos ((((j + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * x))) = r₀ / 2 := by
      have hts : (∑' j : ℕ, (1 / 2 : ℝ) * (α (j + 1) * β (j + 1) *
          Real.cos ((((j + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * x))) =
          (1 / 2 : ℝ) * ∑' j : ℕ, α (j + 1) * β (j + 1) := by
        simp_rw [sub_self, zero_mul, Real.cos_zero, mul_one, tsum_mul_left]
      rw [Finset.range_one, Finset.sum_singleton, Nat.sub_self, sub_self, zero_mul, Real.cos_zero,
        mul_one, hts]
      dsimp only [r₀, α, β]
      norm_num
      ring
    have hmerge : (∑' d : ℕ, ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 2), α j * β (d + 1 - j)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x)) +
        ((∑' d : ℕ, ((1 / 2 : ℝ) * (∑' j : ℕ, α j * β (j + d + 1))) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x)) +
         ∑' d : ℕ, ((1 / 2 : ℝ) * (∑' k : ℕ, α (k + d + 1) * β k)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x)) =
        ∑' d : ℕ, t ^ (d + 1) * R.eval ((d + 1 : ℕ) : ℝ) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      rw [← hs_tri1_cos.tsum_add hs_tri2_cos,
        ← hs_diag_cos.tsum_add (hs_tri1_cos.add hs_tri2_cos)]
      refine tsum_congr fun d ↦ ?_
      rw [(hc1_row d).tsum_eq_zero_add, (hc2_row d).tsum_eq_zero_add, sum_range_succ_split]
      have htail1 : (∑' j : ℕ, α (j + 1) * β (j + 1 + d + 1)) =
          t ^ (d + 1) * (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) :=
        fourierSeq_tail1 ht c₀ d₀ P Q d
      have htail2 : (∑' k : ℕ, α (k + 1 + d + 1) * β (k + 1)) =
          t ^ (d + 1) * (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ) :=
        fourierSeq_tail2 ht c₀ d₀ P Q d
      have hfin : (∑ j ∈ Finset.Icc 1 d, α j * β (d + 1 - j)) =
          t ^ (d + 1) * ((polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) -
            P.eval 0 * Q.eval ((d + 1 : ℕ) : ℝ)) :=
        fourierSeq_conv_Icc t c₀ d₀ P Q d
      have hboundary : α 0 * β (d + 1 - 0) + α (d + 1) * β (d + 1 - (d + 1)) +
          α 0 * β (0 + d + 1) + α (0 + d + 1) * β 0 =
          t ^ (d + 1) * (c₀ * Q.eval ((d + 1 : ℕ) : ℝ) + d₀ * P.eval ((d + 1 : ℕ) : ℝ)) := by
        simp only [Nat.sub_zero, Nat.sub_self, zero_add]
        simp only [α, β, fourierSeq_zero, fourierSeq_succ]
        ring
      have hR_eval : R.eval ((d + 1 : ℕ) : ℝ) =
          (1 / 2 : ℝ) * ((polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) +
            (c₀ - P.eval 0) * Q.eval ((d + 1 : ℕ) : ℝ) + d₀ * P.eval ((d + 1 : ℕ) : ℝ) +
            (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) +
            (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ)) := by
        simp [R, Polynomial.eval_smul, smul_eq_mul]
        ring
      rw [htail1, htail2, hR_eval]
      calc ((1 / 2 : ℝ) * (α 0 * β (d + 1 - 0) + α (d + 1) * β (d + 1 - (d + 1)) +
              ∑ j ∈ Finset.Icc 1 d, α j * β (d + 1 - j))) * Real.cos (((d + 1 : ℕ) : ℝ) * x) +
            (((1 / 2 : ℝ) * (α 0 * β (0 + d + 1) +
                t ^ (d + 1) * (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ))) *
              Real.cos (((d + 1 : ℕ) : ℝ) * x) +
             ((1 / 2 : ℝ) * (α (0 + d + 1) * β 0 +
                t ^ (d + 1) * (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ))) *
              Real.cos (((d + 1 : ℕ) : ℝ) * x))
          = (1 / 2 : ℝ) * ((α 0 * β (d + 1 - 0) + α (d + 1) * β (d + 1 - (d + 1)) +
              α 0 * β (0 + d + 1) + α (0 + d + 1) * β 0) +
              (∑ j ∈ Finset.Icc 1 d, α j * β (d + 1 - j)) +
              (t ^ (d + 1) * (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ)) +
              (t ^ (d + 1) * (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ))) *
              Real.cos (((d + 1 : ℕ) : ℝ) * x) := by ring
        _ = (1 / 2 : ℝ) * (t ^ (d + 1) * (c₀ * Q.eval ((d + 1 : ℕ) : ℝ) +
              d₀ * P.eval ((d + 1 : ℕ) : ℝ)) +
              t ^ (d + 1) * ((polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) -
                P.eval 0 * Q.eval ((d + 1 : ℕ) : ℝ)) +
              t ^ (d + 1) * (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) +
              t ^ (d + 1) * (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ)) *
              Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
            rw [hboundary, hfin]
        _ = t ^ (d + 1) * ((1 / 2 : ℝ) * ((polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) +
              (c₀ - P.eval 0) * Q.eval ((d + 1 : ℕ) : ℝ) + d₀ * P.eval ((d + 1 : ℕ) : ℝ) +
              (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) +
              (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ))) *
              Real.cos (((d + 1 : ℕ) : ℝ) * x) := by ring
    rw [cosFourierSeries_apply]
    linarith [h0_const, hmerge]

theorem sinFourierSeries_mul_sinFourierSeries {t : ℝ} (ht : |t| < 1)
    (P Q : Polynomial ℝ) :
    ∃ (r₀ : ℝ) (R : Polynomial ℝ),
      R.natDegree ≤ P.natDegree + Q.natDegree + 1 ∧
      ∀ x : ℝ, sinFourierSeries t P x * sinFourierSeries t Q x = cosFourierSeries t r₀ R x := by
  let α : ℕ → ℝ := fourierSeq t 0 P
  let β : ℕ → ℝ := fourierSeq t 0 Q
  have hα : Summable fun n ↦ |α n| := summable_fourierSeq_abs ht 0 P
  have hβ : Summable fun n ↦ |β n| := summable_fourierSeq_abs ht 0 Q
  let R : Polynomial ℝ :=
    (1 / 2 : ℝ) •
      (-polyConvRange P Q + Polynomial.C (P.eval 0) * Q + tailPoly t P Q + tailPoly t Q P)
  let r₀ : ℝ := ∑' j : ℕ, α (j + 1) * β (j + 1)
  refine ⟨r₀, R, ?_, fun x ↦ ?_⟩
  · refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_neg]; exact polyConvRange_natDegree_le P Q
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
      · exact (tailPoly_natDegree_le t P Q).trans (by omega)
    · exact (tailPoly_natDegree_le t Q P).trans (by omega)
  · have hsf : Summable fun j : ℕ ↦ α j * Real.sin ((j : ℝ) * x) :=
      .of_norm_bounded hα fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hsg : Summable fun k : ℕ ↦ β k * Real.sin ((k : ℝ) * x) :=
      .of_norm_bounded hβ fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hf_eq : sinFourierSeries t P x = ∑' j : ℕ, α j * Real.sin ((j : ℝ) * x) := by
      rw [hsf.tsum_eq_zero_add]; simp [α, sinFourierSeries_apply]
    have hg_eq : sinFourierSeries t Q x = ∑' k : ℕ, β k * Real.sin ((k : ℝ) * x) := by
      rw [hsg.tsum_eq_zero_add]; simp [β, sinFourierSeries_apply]
    have hmul : sinFourierSeries t P x * sinFourierSeries t Q x =
        ∑' p : ℕ × ℕ, (α p.1 * Real.sin ((p.1 : ℝ) * x)) * (β p.2 * Real.sin ((p.2 : ℝ) * x)) := by
      rw [hf_eq, hg_eq]
      exact tsum_mul_tsum_of_summable_norm hsf.norm hsg.norm
    have hnorm_add : Summable fun p : ℕ × ℕ ↦
        ‖-(1 / 2 : ℝ) * (α p.1 * β p.2 * Real.cos (((p.1 + p.2 : ℕ) : ℝ) * x))‖ :=
      tsum_pair_trig_norm hα hβ fun j k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (by norm_num)
    have hnorm_sub : Summable fun p : ℕ × ℕ ↦
        ‖(1 / 2 : ℝ) * (α p.1 * β p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x))‖ :=
      tsum_pair_trig_norm hα hβ fun j k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (by norm_num)
    have hsplit_pt : (fun p : ℕ × ℕ ↦
        (α p.1 * Real.sin ((p.1 : ℝ) * x)) * (β p.2 * Real.sin ((p.2 : ℝ) * x))) =
        fun p ↦ -(1 / 2 : ℝ) * (α p.1 * β p.2 * Real.cos (((p.1 + p.2 : ℕ) : ℝ) * x)) +
          (1 / 2 : ℝ) * (α p.1 * β p.2 * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * x)) := by
      ext ⟨j, k⟩; push_cast; rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
    rw [hmul, hsplit_pt, hnorm_add.of_norm.tsum_add hnorm_sub.of_norm]
    obtain ⟨hdiag_s, hdiag_eq⟩ := tsum_diagSum (γ := fun j k ↦
      -(1 / 2 : ℝ) * (α j * β k * Real.cos (((j + k : ℕ) : ℝ) * x))) hnorm_add
    obtain ⟨h0_s, h1_s, h2_s, _, _, htri_eq⟩ := tsum_triSplit (γ := fun j k ↦
      (1 / 2 : ℝ) * (α j * β k * Real.cos (((j : ℝ) - (k : ℝ)) * x))) hnorm_sub
    obtain ⟨_, _, _, hc1_row, hc2_row, _⟩ := tsum_triSplit (γ := fun j k ↦
      α j * β k) (by simpa [Real.norm_eq_abs] using summable_prod_of_abs hα hβ)
    rw [hdiag_eq, htri_eq, hdiag_s.tsum_eq_zero_add, h0_s.tsum_eq_zero_add]
    have hdiag_n : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1),
        -(1 / 2 : ℝ) * (α j * β (n - j) * Real.cos (((j + (n - j) : ℕ) : ℝ) * x))) =
        (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), α j * β (n - j)) *
          Real.cos ((n : ℝ) * x) := fun n ↦ by
      calc (∑ j ∈ Finset.range (n + 1),
            -(1 / 2 : ℝ) * (α j * β (n - j) * Real.cos (((j + (n - j) : ℕ) : ℝ) * x)))
          = ∑ j ∈ Finset.range (n + 1),
              (-(1 / 2 : ℝ) * (α j * β (n - j))) * Real.cos ((n : ℝ) * x) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show j + (n - j) = n by omega]
            ring
        _ = (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), α j * β (n - j)) *
              Real.cos ((n : ℝ) * x) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hdiag_tail :
        (∑' d : ℕ, ∑ j ∈ Finset.range (d + 2),
          -(1 / 2 : ℝ) * (α j * β (d + 1 - j) * Real.cos (((j + (d + 1 - j) : ℕ) : ℝ) * x))) =
        ∑' d : ℕ, (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 2), α j * β (d + 1 - j)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x) :=
      tsum_congr fun d ↦ hdiag_n (d + 1)
    have h1_simp : (∑' d : ℕ, ∑' j : ℕ,
        (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.cos (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x))) =
        ∑' d : ℕ, ((1 / 2 : ℝ) * (∑' j : ℕ, α j * β (j + d + 1))) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      refine tsum_congr fun d ↦ ?_
      have hcos_d : ∀ j : ℕ,
          (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.cos (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α j * β (j + d + 1))) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := fun j ↦ by
        rw [show ((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x = -(((d + 1 : ℕ) : ℝ) * x) by
          push_cast; ring, Real.cos_neg]
        ring
      simp_rw [hcos_d, tsum_mul_right, tsum_mul_left]
    have h2_simp : (∑' d : ℕ, ∑' k : ℕ,
        (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.cos ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x))) =
        ∑' d : ℕ, ((1 / 2 : ℝ) * (∑' k : ℕ, α (k + d + 1) * β k)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      refine tsum_congr fun d ↦ ?_
      have hcos_d : ∀ k : ℕ,
          (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.cos ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α (k + d + 1) * β k)) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := fun k ↦ by
        rw [show (((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x = ((d + 1 : ℕ) : ℝ) * x by
          push_cast; ring]
        ring
      simp_rw [hcos_d, tsum_mul_right, tsum_mul_left]
    have hs_diag_cos : Summable fun d : ℕ ↦
        (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 2), α j * β (d + 1 - j)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x) :=
      ((summable_nat_add_iff 1).mpr hdiag_s).congr fun d ↦ hdiag_n (d + 1)
    have hs_tri1_cos : Summable fun d : ℕ ↦
        ((1 / 2 : ℝ) * (∑' j : ℕ, α j * β (j + d + 1))) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      refine h1_s.congr fun d ↦ ?_
      have hcos_d : ∀ j : ℕ,
          (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.cos (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α j * β (j + d + 1))) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := fun j ↦ by
        rw [show ((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x = -(((d + 1 : ℕ) : ℝ) * x) by
          push_cast; ring, Real.cos_neg]
        ring
      simp_rw [hcos_d, tsum_mul_right, tsum_mul_left]
    have hs_tri2_cos : Summable fun d : ℕ ↦
        ((1 / 2 : ℝ) * (∑' k : ℕ, α (k + d + 1) * β k)) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      refine h2_s.congr fun d ↦ ?_
      have hcos_d : ∀ k : ℕ,
          (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.cos ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α (k + d + 1) * β k)) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := fun k ↦ by
        rw [show (((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x = ((d + 1 : ℕ) : ℝ) * x by
          push_cast; ring]
        ring
      simp_rw [hcos_d, tsum_mul_right, tsum_mul_left]
    rw [hdiag_tail, h1_simp, h2_simp]
    have h0_const :
        (∑ j ∈ Finset.range 1,
          -(1 / 2 : ℝ) * (α j * β (0 - j) * Real.cos (((j + (0 - j) : ℕ) : ℝ) * x))) +
        ((1 / 2 : ℝ) * (α 0 * β 0 * Real.cos (((0 : ℝ) - (0 : ℝ)) * x)) +
          ∑' j : ℕ, (1 / 2 : ℝ) * (α (j + 1) * β (j + 1) *
            Real.cos ((((j + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * x))) = r₀ / 2 := by
      have hts : (∑' j : ℕ, (1 / 2 : ℝ) * (α (j + 1) * β (j + 1) *
          Real.cos ((((j + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * x))) =
          (1 / 2 : ℝ) * ∑' j : ℕ, α (j + 1) * β (j + 1) := by
        simp_rw [sub_self, zero_mul, Real.cos_zero, mul_one, tsum_mul_left]
      have hα0 : α 0 = 0 := by simp [α]
      have hβ0 : β 0 = 0 := by simp [β]
      have h0_diag : (∑ j ∈ Finset.range 1,
          -(1 / 2 : ℝ) * (α j * β (0 - j) * Real.cos (((j + (0 - j) : ℕ) : ℝ) * x))) = 0 := by
        simp [hβ0]
      have h0_sub : (1 / 2 : ℝ) * (α 0 * β 0 * Real.cos (((0 : ℝ) - (0 : ℝ)) * x)) = 0 := by
        simp [hβ0]
      rw [h0_diag, h0_sub, hts, zero_add, zero_add]
      dsimp only [r₀]
      ring
    have hmerge : (∑' d : ℕ, (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 2), α j * β (d + 1 - j)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x)) +
        ((∑' d : ℕ, ((1 / 2 : ℝ) * (∑' j : ℕ, α j * β (j + d + 1))) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x)) +
         ∑' d : ℕ, ((1 / 2 : ℝ) * (∑' k : ℕ, α (k + d + 1) * β k)) *
          Real.cos (((d + 1 : ℕ) : ℝ) * x)) =
        ∑' d : ℕ, t ^ (d + 1) * R.eval ((d + 1 : ℕ) : ℝ) * Real.cos (((d + 1 : ℕ) : ℝ) * x) := by
      rw [← hs_tri1_cos.tsum_add hs_tri2_cos,
        ← hs_diag_cos.tsum_add (hs_tri1_cos.add hs_tri2_cos)]
      refine tsum_congr fun d ↦ ?_
      rw [(hc1_row d).tsum_eq_zero_add, (hc2_row d).tsum_eq_zero_add, sum_range_succ_split]
      have htail1 : (∑' j : ℕ, α (j + 1) * β (j + 1 + d + 1)) =
          t ^ (d + 1) * (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) :=
        fourierSeq_tail1 ht 0 0 P Q d
      have htail2 : (∑' k : ℕ, α (k + 1 + d + 1) * β (k + 1)) =
          t ^ (d + 1) * (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ) :=
        fourierSeq_tail2 ht 0 0 P Q d
      have hfin : (∑ j ∈ Finset.Icc 1 d, α j * β (d + 1 - j)) =
          t ^ (d + 1) * ((polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) -
            P.eval 0 * Q.eval ((d + 1 : ℕ) : ℝ)) :=
        fourierSeq_conv_Icc t 0 0 P Q d
      have hα0 : α 0 = 0 := by simp [α]
      have hβ0 : β 0 = 0 := by simp [β]
      have hR_eval : R.eval ((d + 1 : ℕ) : ℝ) =
          (1 / 2 : ℝ) * (-(polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) +
            P.eval 0 * Q.eval ((d + 1 : ℕ) : ℝ) +
            (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) +
            (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ)) := by
        simp [R, Polynomial.eval_smul, smul_eq_mul]; ring
      rw [Nat.sub_self, hα0, hβ0, htail1, htail2, hfin, hR_eval]
      ring
    rw [cosFourierSeries_apply]
    linarith [h0_const, hmerge]

theorem sinFourierSeries_mul_cosFourierSeries {t : ℝ} (ht : |t| < 1)
    (P Q : Polynomial ℝ) (d₀ : ℝ) :
    ∃ R : Polynomial ℝ,
      R.natDegree ≤ P.natDegree + Q.natDegree + 1 ∧
      ∀ x : ℝ, sinFourierSeries t P x * cosFourierSeries t d₀ Q x = sinFourierSeries t R x := by
  let α : ℕ → ℝ := fourierSeq t 0 P
  let β : ℕ → ℝ := fourierSeq t d₀ Q
  have hα : Summable fun n ↦ |α n| := summable_fourierSeq_abs ht 0 P
  have hβ : Summable fun n ↦ |β n| := summable_fourierSeq_abs ht d₀ Q
  let R : Polynomial ℝ :=
    (1 / 2 : ℝ) •
      (polyConvRange P Q - Polynomial.C (P.eval 0) * Q + Polynomial.C d₀ * P -
        tailPoly t P Q + tailPoly t Q P)
  refine ⟨R, ?_, fun x ↦ ?_⟩
  · refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_sub_le _ _).trans
            (max_le (polyConvRange_natDegree_le P Q) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
      · exact (tailPoly_natDegree_le t P Q).trans (by omega)
    · exact (tailPoly_natDegree_le t Q P).trans (by omega)
  · have hsf : Summable fun j : ℕ ↦ α j * Real.sin ((j : ℝ) * x) :=
      .of_norm_bounded hα fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hsg : Summable fun k : ℕ ↦ β k * Real.cos ((k : ℝ) * x) :=
      .of_norm_bounded hβ fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hf_eq : sinFourierSeries t P x = ∑' j : ℕ, α j * Real.sin ((j : ℝ) * x) := by
      rw [hsf.tsum_eq_zero_add]; simp [α, sinFourierSeries_apply]
    have hg_eq : cosFourierSeries t d₀ Q x = ∑' k : ℕ, β k * Real.cos ((k : ℝ) * x) := by
      rw [hsg.tsum_eq_zero_add]; simp [β, cosFourierSeries_apply]
    have hmul : sinFourierSeries t P x * cosFourierSeries t d₀ Q x =
        ∑' p : ℕ × ℕ, (α p.1 * Real.sin ((p.1 : ℝ) * x)) * (β p.2 * Real.cos ((p.2 : ℝ) * x)) := by
      rw [hf_eq, hg_eq]
      exact tsum_mul_tsum_of_summable_norm hsf.norm hsg.norm
    have hnorm_add : Summable fun p : ℕ × ℕ ↦
        ‖(1 / 2 : ℝ) * (α p.1 * β p.2 * Real.sin (((p.1 + p.2 : ℕ) : ℝ) * x))‖ :=
      tsum_pair_trig_norm hα hβ fun j k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (by norm_num)
    have hnorm_sub : Summable fun p : ℕ × ℕ ↦
        ‖(1 / 2 : ℝ) * (α p.1 * β p.2 * Real.sin (((p.1 : ℝ) - (p.2 : ℝ)) * x))‖ :=
      tsum_pair_trig_norm hα hβ fun j k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (by norm_num)
    have hsplit_pt : (fun p : ℕ × ℕ ↦
        (α p.1 * Real.sin ((p.1 : ℝ) * x)) * (β p.2 * Real.cos ((p.2 : ℝ) * x))) =
        fun p ↦ (1 / 2 : ℝ) * (α p.1 * β p.2 * Real.sin (((p.1 + p.2 : ℕ) : ℝ) * x)) +
          (1 / 2 : ℝ) * (α p.1 * β p.2 * Real.sin (((p.1 : ℝ) - (p.2 : ℝ)) * x)) := by
      ext ⟨j, k⟩; push_cast; rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
    rw [hmul, hsplit_pt, hnorm_add.of_norm.tsum_add hnorm_sub.of_norm]
    obtain ⟨hdiag_s, hdiag_eq⟩ := tsum_diagSum (γ := fun j k ↦
      (1 / 2 : ℝ) * (α j * β k * Real.sin (((j + k : ℕ) : ℝ) * x))) hnorm_add
    obtain ⟨_, h1_s, h2_s, _, _, htri_eq⟩ := tsum_triSplit (γ := fun j k ↦
      (1 / 2 : ℝ) * (α j * β k * Real.sin (((j : ℝ) - (k : ℝ)) * x))) hnorm_sub
    obtain ⟨_, _, _, hc1_row, hc2_row, _⟩ := tsum_triSplit (γ := fun j k ↦
      α j * β k) (by simpa [Real.norm_eq_abs] using summable_prod_of_abs hα hβ)
    rw [hdiag_eq, htri_eq, hdiag_s.tsum_eq_zero_add]
    have h0_diag : (∑ j ∈ Finset.range 1,
        (1 / 2 : ℝ) * (α j * β (0 - j) * Real.sin (((j + (0 - j) : ℕ) : ℝ) * x))) = 0 := by
      simp [α]
    have h0_tri : (∑' j : ℕ, (1 / 2 : ℝ) * (α j * β j * Real.sin (((j : ℝ) - (j : ℝ)) * x))) =
        0 := by
      simp
    rw [h0_diag, zero_add, h0_tri, zero_add]
    have hdiag_n : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1),
        (1 / 2 : ℝ) * (α j * β (n - j) * Real.sin (((j + (n - j) : ℕ) : ℝ) * x))) =
        ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), α j * β (n - j)) *
          Real.sin ((n : ℝ) * x) := fun n ↦ by
      calc (∑ j ∈ Finset.range (n + 1),
            (1 / 2 : ℝ) * (α j * β (n - j) * Real.sin (((j + (n - j) : ℕ) : ℝ) * x)))
          = ∑ j ∈ Finset.range (n + 1),
              ((1 / 2 : ℝ) * (α j * β (n - j))) * Real.sin ((n : ℝ) * x) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show j + (n - j) = n by omega]
            ring
        _ = ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), α j * β (n - j)) *
              Real.sin ((n : ℝ) * x) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hdiag_tail :
        (∑' d : ℕ, ∑ j ∈ Finset.range (d + 2),
          (1 / 2 : ℝ) * (α j * β (d + 1 - j) * Real.sin (((j + (d + 1 - j) : ℕ) : ℝ) * x))) =
        ∑' d : ℕ, ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 2), α j * β (d + 1 - j)) *
          Real.sin (((d + 1 : ℕ) : ℝ) * x) :=
      tsum_congr fun d ↦ hdiag_n (d + 1)
    have h1_simp : (∑' d : ℕ, ∑' j : ℕ,
        (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.sin (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x))) =
        ∑' d : ℕ, (-(1 / 2 : ℝ) * (∑' j : ℕ, α j * β (j + d + 1))) *
          Real.sin (((d + 1 : ℕ) : ℝ) * x) := by
      refine tsum_congr fun d ↦ ?_
      have hsin_d : ∀ j : ℕ,
          (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.sin (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x)) =
            (-(1 / 2 : ℝ) * (α j * β (j + d + 1))) * Real.sin (((d + 1 : ℕ) : ℝ) * x) := fun j ↦ by
        rw [show ((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x = -(((d + 1 : ℕ) : ℝ) * x) by
          push_cast; ring, Real.sin_neg]
        ring
      simp_rw [hsin_d, tsum_mul_right, tsum_mul_left]
    have h2_simp : (∑' d : ℕ, ∑' k : ℕ,
        (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.sin ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x))) =
        ∑' d : ℕ, ((1 / 2 : ℝ) * (∑' k : ℕ, α (k + d + 1) * β k)) *
          Real.sin (((d + 1 : ℕ) : ℝ) * x) := by
      refine tsum_congr fun d ↦ ?_
      have hsin_d : ∀ k : ℕ,
          (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.sin ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α (k + d + 1) * β k)) * Real.sin (((d + 1 : ℕ) : ℝ) * x) := fun k ↦ by
        rw [show (((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x = ((d + 1 : ℕ) : ℝ) * x by
          push_cast; ring]
        ring
      simp_rw [hsin_d, tsum_mul_right, tsum_mul_left]
    have hs_diag_sin : Summable fun d : ℕ ↦
        ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (d + 2), α j * β (d + 1 - j)) *
          Real.sin (((d + 1 : ℕ) : ℝ) * x) :=
      ((summable_nat_add_iff 1).mpr hdiag_s).congr fun d ↦ hdiag_n (d + 1)
    have hs_tri1_sin : Summable fun d : ℕ ↦
        (-(1 / 2 : ℝ) * (∑' j : ℕ, α j * β (j + d + 1))) * Real.sin (((d + 1 : ℕ) : ℝ) * x) := by
      refine h1_s.congr fun d ↦ ?_
      have hsin_d : ∀ j : ℕ,
          (1 / 2 : ℝ) * (α j * β (j + d + 1) * Real.sin (((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x)) =
            (-(1 / 2 : ℝ) * (α j * β (j + d + 1))) * Real.sin (((d + 1 : ℕ) : ℝ) * x) := fun j ↦ by
        rw [show ((j : ℝ) - ((j + d + 1 : ℕ) : ℝ)) * x = -(((d + 1 : ℕ) : ℝ) * x) by
          push_cast; ring, Real.sin_neg]
        ring
      simp_rw [hsin_d, tsum_mul_right, tsum_mul_left]
    have hs_tri2_sin : Summable fun d : ℕ ↦
        ((1 / 2 : ℝ) * (∑' k : ℕ, α (k + d + 1) * β k)) * Real.sin (((d + 1 : ℕ) : ℝ) * x) := by
      refine h2_s.congr fun d ↦ ?_
      have hsin_d : ∀ k : ℕ,
          (1 / 2 : ℝ) * (α (k + d + 1) * β k * Real.sin ((((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x)) =
            ((1 / 2 : ℝ) * (α (k + d + 1) * β k)) * Real.sin (((d + 1 : ℕ) : ℝ) * x) := fun k ↦ by
        rw [show (((k + d + 1 : ℕ) : ℝ) - (k : ℝ)) * x = ((d + 1 : ℕ) : ℝ) * x by
          push_cast; ring]
        ring
      simp_rw [hsin_d, tsum_mul_right, tsum_mul_left]
    rw [hdiag_tail, h1_simp, h2_simp, ← hs_tri1_sin.tsum_add hs_tri2_sin,
      ← hs_diag_sin.tsum_add (hs_tri1_sin.add hs_tri2_sin), sinFourierSeries_apply]
    refine tsum_congr fun d ↦ ?_
    rw [(hc1_row d).tsum_eq_zero_add, (hc2_row d).tsum_eq_zero_add, sum_range_succ_split]
    have htail1 : (∑' j : ℕ, α (j + 1) * β (j + 1 + d + 1)) =
        t ^ (d + 1) * (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) :=
      fourierSeq_tail1 ht 0 d₀ P Q d
    have htail2 : (∑' k : ℕ, α (k + 1 + d + 1) * β (k + 1)) =
        t ^ (d + 1) * (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ) :=
      fourierSeq_tail2 ht 0 d₀ P Q d
    have hfin : (∑ j ∈ Finset.Icc 1 d, α j * β (d + 1 - j)) =
        t ^ (d + 1) * ((polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) -
          P.eval 0 * Q.eval ((d + 1 : ℕ) : ℝ)) :=
      fourierSeq_conv_Icc t 0 d₀ P Q d
    have hα0 : α 0 = 0 := by simp [α]
    have hβ0 : β 0 = d₀ / 2 := rfl
    have hR_eval : R.eval ((d + 1 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * ((polyConvRange P Q).eval ((d + 1 : ℕ) : ℝ) -
          P.eval 0 * Q.eval ((d + 1 : ℕ) : ℝ) + d₀ * P.eval ((d + 1 : ℕ) : ℝ) -
          (tailPoly t P Q).eval ((d + 1 : ℕ) : ℝ) +
          (tailPoly t Q P).eval ((d + 1 : ℕ) : ℝ)) := by
      simp [R, Polynomial.eval_smul, smul_eq_mul]; ring
    rw [hα0, Nat.sub_self, hβ0, zero_add, htail1, htail2, hfin, hR_eval]
    simp only [α, β, fourierSeq_succ]
    simp only [zero_mul, zero_add]
    ring

/-! ### Tridiagonal Fourier series solvers -/

private lemma summable_decayShift_weights (d : ℕ) :
    Summable fun j : ℕ ↦ |(tRoot / qRoot) ^ (j + 1)| * ((j + 1 : ℕ) : ℝ) ^ d := by
  have heq : (fun j : ℕ ↦ |(tRoot / qRoot) ^ (j + 1)| * ((j + 1 : ℕ) : ℝ) ^ d) =
      fun j ↦ |(tRoot / qRoot) ^ (j + 1) * (Polynomial.C (1 : ℝ)).eval ((j + 1 : ℕ) : ℝ)| *
        ((j + 1 : ℕ) : ℝ) ^ d := by
    ext j; simp
  rw [heq]
  have hlt : |tRoot / qRoot| < 1 := by
    simpa only [Real.norm_eq_abs, abs_div] using norm_tRoot_div_qRoot_lt_one
  exact summable_abs_pow_mul_poly hlt (Polynomial.C 1) d

private lemma summable_decayShift_eval (D : Polynomial ℝ) (n : ℕ) :
    Summable fun j : ℕ ↦
      (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + n : ℕ) : ℝ)) := by
  have hterm : ∀ d : ℕ, Summable fun j : ℕ ↦
      (tRoot / qRoot) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ d := fun d ↦
    .of_norm_bounded (summable_decayShift_weights d) fun j ↦ by
      have hpos : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ d := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
  have hpt : (fun j : ℕ ↦ (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + n : ℕ) : ℝ))) =
      fun j ↦ ∑ k ∈ Finset.range (D.natDegree + 1),
        ∑ m ∈ Finset.range (k + 1),
          (D.coeff k * (k.choose m : ℝ) * (n : ℝ) ^ (k - m)) *
            ((tRoot / qRoot) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ m) := by
    ext j
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (((j + 1 + n : ℕ) : ℝ)) ^ k =
        ∑ m ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) ^ m * (n : ℝ) ^ (k - m) *
          (k.choose m : ℝ) := by
      rw [show ((j + 1 + n : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + (n : ℝ) by push_cast; ring, add_pow]
    rw [hpow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hpt]
  exact summable_sum fun k _ ↦ summable_sum fun m _ ↦ (hterm m).mul_left _

private lemma decayShift_recurrence (D : Polynomial ℝ) (m : ℕ) :
    let dPoly : Polynomial ℝ := (2 : ℝ) • polyTailShift (fun j ↦ (tRoot / qRoot) ^ (j + 1)) D
    let d : ℕ → ℝ := fun n ↦ tRoot ^ n * dPoly.eval (n : ℝ)
    d (m + 1) - qRoot * d m = -2 * tRoot ^ (m + 1) * D.eval ((m + 1 : ℕ) : ℝ) := by
  intro dPoly d
  have hsum : ∀ n : ℕ, Summable fun j : ℕ ↦
      (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + n : ℕ) : ℝ)) :=
    summable_decayShift_eval D
  have hd_eval : ∀ n : ℕ, d n =
      2 * tRoot ^ n * ∑' j : ℕ, (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + n : ℕ) : ℝ)) :=
    fun n ↦ by
      dsimp [d, dPoly]
      rw [Polynomial.eval_smul, smul_eq_mul,
        polyTailShift_eval summable_decayShift_weights D (n : ℝ)]
      have hcast : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) + (n : ℝ) = ((j + 1 + n : ℕ) : ℝ) := fun j ↦ by
        push_cast; ring
      simp_rw [hcast]
      ring
  rw [hd_eval (m + 1), hd_eval m]
  have hsplit := (hsum m).tsum_eq_zero_add
  rw [hsplit]
  have hterm0 : (tRoot / qRoot) ^ (0 + 1) * D.eval (((0 + 1 + m : ℕ) : ℝ)) =
      (tRoot / qRoot) * D.eval ((m + 1 : ℕ) : ℝ) := by
    simp [Nat.add_comm 1 m]
  have htail : (∑' j : ℕ, (tRoot / qRoot) ^ (j + 1 + 1) * D.eval (((j + 1 + 1 + m : ℕ) : ℝ))) =
      (tRoot / qRoot) * ∑' j : ℕ, (tRoot / qRoot) ^ (j + 1) *
        D.eval (((j + 1 + (m + 1) : ℕ) : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_succ', mul_assoc, show j + 1 + 1 + m = j + 1 + (m + 1) by omega]
  rw [hterm0, htail]
  have hqt : qRoot * (tRoot / qRoot) = tRoot := mul_div_cancel₀ _ qRoot_ne_zero
  calc 2 * tRoot ^ (m + 1) * ∑' j : ℕ,
          (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + (m + 1) : ℕ) : ℝ)) -
        qRoot * (2 * tRoot ^ m * ((tRoot / qRoot) * D.eval ((m + 1 : ℕ) : ℝ) +
          (tRoot / qRoot) * ∑' j : ℕ,
            (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + (m + 1) : ℕ) : ℝ))))
      = 2 * tRoot ^ (m + 1) * ∑' j : ℕ,
            (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + (m + 1) : ℕ) : ℝ)) -
          2 * tRoot ^ m * (qRoot * (tRoot / qRoot)) * D.eval ((m + 1 : ℕ) : ℝ) -
          2 * tRoot ^ m * (qRoot * (tRoot / qRoot)) * ∑' j : ℕ,
            (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + (m + 1) : ℕ) : ℝ)) := by ring
    _ = 2 * tRoot ^ (m + 1) * ∑' j : ℕ,
            (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + (m + 1) : ℕ) : ℝ)) -
          2 * tRoot ^ (m + 1) * D.eval ((m + 1 : ℕ) : ℝ) -
          2 * tRoot ^ (m + 1) * ∑' j : ℕ,
            (tRoot / qRoot) ^ (j + 1) * D.eval (((j + 1 + (m + 1) : ℕ) : ℝ)) := by
          rw [hqt, pow_succ]; ring
    _ = -2 * tRoot ^ (m + 1) * D.eval ((m + 1 : ℕ) : ℝ) := by ring

/-- Explicit cosine tridiagonal solver for
`-(2 + cos x) u(x) = R₀ + ∑' n, t^(n+1) D(n+1) cos((n+1)x)`
with `u(x) = cosFourierSeries tRoot (P.eval 0) P x` and `P.natDegree ≤ D.natDegree + 1`. -/
theorem solve_tridiag_cosFourierSeries (R₀ : ℝ) (D : Polynomial ℝ) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ D.natDegree + 1 ∧
      ∀ x : ℝ, -(2 + Real.cos x) * cosFourierSeries tRoot (P.eval 0) P x =
        cosFourierSeries tRoot (2 * R₀) D x := by
  let dPoly : Polynomial ℝ := (2 : ℝ) • polyTailShift (fun j ↦ (tRoot / qRoot) ^ (j + 1)) D
  let d : ℕ → ℝ := fun n ↦ tRoot ^ n * dPoly.eval (n : ℝ)
  let a₀ : ℝ := (-2 * R₀ - d 0) / (2 + tRoot)
  let P : Polynomial ℝ := Polynomial.C a₀ + Polynomial.C tRoot⁻¹ * polyPrefixSum dPoly
  refine ⟨P, ?_, fun x ↦ ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (polyPrefixSum_natDegree_le dPoly).trans
      (Nat.add_le_add_right
        ((Polynomial.natDegree_smul_le _ _).trans (polyTailShift_natDegree_le _ D)) 1)
  · have hP0 : P.eval 0 = a₀ := by
      simp [P, polyPrefixSum_eval_zero]
    let a : ℕ → ℝ := fun n ↦ tRoot ^ n * P.eval (n : ℝ)
    have ha0 : a 0 = a₀ := by simp [a, hP0]
    have ha_step : ∀ n : ℕ, a (n + 1) - tRoot * a n = d n := fun n ↦ by
      simp only [a, P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        polyPrefixSum_eval, Finset.sum_range_succ]
      have ht := tRoot_ne_zero
      rw [pow_succ']
      field_simp [ht]
      ring
    have ha_tri : ∀ n : ℕ,
        -2 * a (n + 1) - (a n + a (n + 2)) / 2 =
          tRoot ^ (n + 1) * D.eval ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      have h1 := ha_step n
      have h2 := ha_step (n + 1)
      have hd := decayShift_recurrence D n
      dsimp only at hd
      have hdiff : (a (n + 2) - tRoot * a (n + 1) - d (n + 1)) -
          qRoot * (a (n + 1) - tRoot * a n - d n) = 0 := by
        rw [h1, h2]; ring
      have hq_id : tRoot + qRoot = -4 := tRoot_add_qRoot
      have htq : tRoot * qRoot = 1 := tRoot_mul_qRoot
      have hcomb : a (n + 2) + 4 * a (n + 1) + a n =
          -2 * tRoot ^ (n + 1) * D.eval ((n + 1 : ℕ) : ℝ) := by
        linear_combination hdiff + hd + a (n + 1) * hq_id - a n * htq
      linarith
    have ha_const : -a 0 - a 1 / 2 = R₀ := by
      have h1 : a 1 = tRoot * a₀ + d 0 := by
        have hs : a 1 - tRoot * a 0 = d 0 := ha_step 0
        rw [ha0] at hs
        linarith
      rw [ha0, h1]
      have h2t : 2 + tRoot ≠ 0 := two_add_tRoot_ne_zero
      dsimp only [a₀]
      field_simp [h2t]
      ring
    have hcoeff_s : Summable fun n : ℕ ↦ a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
      summable_cos_term tRoot_abs_lt_one P x
    have ha_abs_s : Summable fun n : ℕ ↦ |a (n + 1)| :=
      summable_cosFourierSeries_coeff tRoot_abs_lt_one P
    have hcos_plus : Summable fun n : ℕ ↦
        (a (n + 1) / 2) * Real.cos (((n + 2 : ℕ) : ℝ) * x) := by
      refine .of_norm_bounded (ha_abs_s.mul_left (1 / 2)) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
        (Real.abs_cos_le_one _)).trans_eq (by ring)
    have hcos_minus : Summable fun n : ℕ ↦
        (a (n + 1) / 2) * Real.cos ((n : ℝ) * x) := by
      refine .of_norm_bounded (ha_abs_s.mul_left (1 / 2)) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
        (Real.abs_cos_le_one _)).trans_eq (by ring)
    have hcos_prod : Real.cos x * (∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
        (∑' n : ℕ, (a (n + 1) / 2) * Real.cos (((n + 2 : ℕ) : ℝ) * x)) +
          ∑' n : ℕ, (a (n + 1) / 2) * Real.cos ((n : ℝ) * x) := by
      rw [← hcoeff_s.tsum_mul_left, ← hcos_plus.tsum_add hcos_minus]
      refine tsum_congr fun n ↦ ?_
      have hid : Real.cos x * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
          (Real.cos (((n + 2 : ℕ) : ℝ) * x) + Real.cos ((n : ℝ) * x)) / 2 := by
        have h1 : ((n + 2 : ℕ) : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
        have h2 : (n : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      rw [mul_left_comm, hid]
      ring
    have hcos_plus_shift :
        (∑' n : ℕ, (a (n + 1) / 2) * Real.cos (((n + 2 : ℕ) : ℝ) * x)) =
          ∑' m : ℕ, (if m = 0 then (0 : ℝ) else a m / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
      have h0 : Summable fun m : ℕ ↦
          (if m = 0 then (0 : ℝ) else a m / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
        rw [← summable_nat_add_iff 1]
        refine hcos_plus.congr fun n ↦ ?_
        have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hcast]
      rw [h0.tsum_eq_zero_add]
      simp only [↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        show ∀ n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) from fun n ↦ by push_cast; ring]
    have hcos_minus_shift :
        (∑' n : ℕ, (a (n + 1) / 2) * Real.cos ((n : ℝ) * x)) =
          a 1 / 2 + ∑' m : ℕ, (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
      rw [hcos_minus.tsum_eq_zero_add]
      simp
    have hs_p : Summable fun m : ℕ ↦
        (if m = 0 then (0 : ℝ) else a m / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
      rw [← summable_nat_add_iff 1]
      refine hcos_plus.congr fun n ↦ ?_
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hcast]
    have hs_m : Summable fun m : ℕ ↦ (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) :=
      (summable_nat_add_iff 1).mpr hcos_minus
    have hs_two : Summable fun m : ℕ ↦ (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x) :=
      (hcoeff_s.mul_left (-2)).congr fun m ↦ by ring
    have ha0_s : Summable fun m : ℕ ↦
        (if m = 0 then a 0 / 2 else 0) * Real.cos (((m + 1 : ℕ) : ℝ) * x) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        have hm0 : m ≠ 0 := by simpa using hm
        simp [hm0]
    have ha0_tsum :
        (∑' m : ℕ, (if m = 0 then a 0 / 2 else 0) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) =
          (a 0 / 2) * Real.cos x := by
      rw [tsum_eq_single (0 : ℕ)]
      · simp
      · intro m hm
        simp [hm]
    have hsum_combine :
        (∑' m : ℕ, (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
          (∑' m : ℕ, (if m = 0 then a 0 / 2 else 0) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
          (∑' m : ℕ, (if m = 0 then (0 : ℝ) else a m / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
          (∑' m : ℕ, (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) =
          ∑' m : ℕ, ((-2 * a (m + 1)) - (if m = 0 then a 0 / 2 else 0) -
            (if m = 0 then (0 : ℝ) else a m / 2) - a (m + 2) / 2) *
              Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
      rw [← hs_two.tsum_sub ha0_s, ← (hs_two.sub ha0_s).tsum_sub hs_p,
        ← ((hs_two.sub ha0_s).sub hs_p).tsum_sub hs_m]
      refine tsum_congr fun m ↦ ?_
      ring
    have hcoef : ∀ m : ℕ,
        ((-2 * a (m + 1)) - (if m = 0 then a 0 / 2 else 0) -
          (if m = 0 then (0 : ℝ) else a m / 2) - a (m + 2) / 2) =
          tRoot ^ (m + 1) * D.eval ((m + 1 : ℕ) : ℝ) := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp only [↓reduceIte, sub_zero]
        linarith [ha_tri 0]
      · simp only [hm, ↓reduceIte, sub_zero]
        linarith [ha_tri m]
    have hrhs_eq :
        (∑' m : ℕ, ((-2 * a (m + 1)) - (if m = 0 then a 0 / 2 else 0) -
          (if m = 0 then (0 : ℝ) else a m / 2) - a (m + 2) / 2) *
            Real.cos (((m + 1 : ℕ) : ℝ) * x)) =
          ∑' n : ℕ, tRoot ^ (n + 1) * D.eval ((n + 1 : ℕ) : ℝ) *
            Real.cos (((n + 1 : ℕ) : ℝ) * x) :=
      tsum_congr fun m ↦ by rw [hcoef m]
    have h2eq : (∑' m : ℕ, (-2) * (a (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * x))) =
        ∑' m : ℕ, (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x) :=
      tsum_congr fun m ↦ by ring
    have hconst : -a₀ - a 1 / 2 = (2 * R₀) / 2 := by
      rw [← ha0]
      linarith [ha_const]
    rw [cosFourierSeries_apply, cosFourierSeries_apply, hP0]
    calc -(2 + Real.cos x) *
          (a₀ / 2 + ∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x))
        = -a₀ - (a₀ / 2) * Real.cos x +
            (-2) * (∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) -
            Real.cos x * (∑' n : ℕ, a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) := by ring
      _ = -a₀ - (a 0 / 2) * Real.cos x +
            (∑' m : ℕ, (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
            ((∑' m : ℕ, (if m = 0 then (0 : ℝ) else a m / 2) *
                Real.cos (((m + 1 : ℕ) : ℝ) * x)) +
              (a 1 / 2 + ∑' m : ℕ, (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x))) := by
            rw [ha0, hcos_prod, hcos_plus_shift, hcos_minus_shift, ← hcoeff_s.tsum_mul_left, h2eq]
      _ = (-a₀ - a 1 / 2) +
            ((∑' m : ℕ, (-2 * a (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
              (∑' m : ℕ, (if m = 0 then a 0 / 2 else 0) * Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
              (∑' m : ℕ, (if m = 0 then (0 : ℝ) else a m / 2) *
                Real.cos (((m + 1 : ℕ) : ℝ) * x)) -
              (∑' m : ℕ, (a (m + 2) / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x))) := by
            rw [← ha0_tsum]; ring
      _ = (2 * R₀) / 2 +
            ∑' n : ℕ, tRoot ^ (n + 1) * D.eval ((n + 1 : ℕ) : ℝ) *
              Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
            rw [hconst, hsum_combine, hrhs_eq]

/-- Explicit sine tridiagonal solver for `-(2 + cos x) u(x) = ∑' n, t^(n+1) D(n+1) sin((n+1)x)`
with `u(x) = sinFourierSeries tRoot P x` and `P.natDegree ≤ D.natDegree + 1`. -/
theorem solve_tridiag_sinFourierSeries (D : Polynomial ℝ) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ D.natDegree + 1 ∧
      ∀ x : ℝ, -(2 + Real.cos x) * sinFourierSeries tRoot P x =
        sinFourierSeries tRoot D x := by
  let dPoly : Polynomial ℝ := (2 : ℝ) • polyTailShift (fun j ↦ (tRoot / qRoot) ^ (j + 1)) D
  let d : ℕ → ℝ := fun n ↦ tRoot ^ n * dPoly.eval (n : ℝ)
  let P : Polynomial ℝ := Polynomial.C tRoot⁻¹ * polyPrefixSum dPoly
  refine ⟨P, ?_, fun x ↦ ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (polyPrefixSum_natDegree_le dPoly).trans
      (Nat.add_le_add_right
        ((Polynomial.natDegree_smul_le _ _).trans (polyTailShift_natDegree_le _ D)) 1)
  · have hP0 : P.eval 0 = 0 := by
      simp [P, polyPrefixSum_eval_zero]
    let b : ℕ → ℝ := fun n ↦ tRoot ^ n * P.eval (n : ℝ)
    have hb0 : b 0 = 0 := by simp [b, hP0]
    have hb_step : ∀ n : ℕ, b (n + 1) - tRoot * b n = d n := fun n ↦ by
      simp only [b, P, Polynomial.eval_mul, Polynomial.eval_C,
        polyPrefixSum_eval, Finset.sum_range_succ]
      have ht := tRoot_ne_zero
      rw [pow_succ']
      field_simp [ht]
      ring
    have hb_tri : ∀ n : ℕ,
        -2 * b (n + 1) - (b n + b (n + 2)) / 2 =
          tRoot ^ (n + 1) * D.eval ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      have h1 := hb_step n
      have h2 := hb_step (n + 1)
      have hd := decayShift_recurrence D n
      dsimp only at hd
      have hdiff : (b (n + 2) - tRoot * b (n + 1) - d (n + 1)) -
          qRoot * (b (n + 1) - tRoot * b n - d n) = 0 := by
        rw [h1, h2]; ring
      have hq_id : tRoot + qRoot = -4 := tRoot_add_qRoot
      have htq : tRoot * qRoot = 1 := tRoot_mul_qRoot
      have hcomb : b (n + 2) + 4 * b (n + 1) + b n =
          -2 * tRoot ^ (n + 1) * D.eval ((n + 1 : ℕ) : ℝ) := by
        linear_combination hdiff + hd + b (n + 1) * hq_id - b n * htq
      linarith
    have hcoeff_s : Summable fun n : ℕ ↦ b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x) :=
      summable_sin_term tRoot_abs_lt_one P x
    have hb_abs_s : Summable fun n : ℕ ↦ |b (n + 1)| :=
      summable_cosFourierSeries_coeff tRoot_abs_lt_one P
    have hsin_plus : Summable fun n : ℕ ↦
        (b (n + 1) / 2) * Real.sin (((n + 2 : ℕ) : ℝ) * x) := by
      refine .of_norm_bounded (hb_abs_s.mul_left (1 / 2)) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
        (Real.abs_sin_le_one _)).trans_eq (by ring)
    have hsin_minus : Summable fun n : ℕ ↦
        (b (n + 1) / 2) * Real.sin ((n : ℝ) * x) := by
      refine .of_norm_bounded (hb_abs_s.mul_left (1 / 2)) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num))
        (Real.abs_sin_le_one _)).trans_eq (by ring)
    have hsin_prod : Real.cos x * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) =
        (∑' n : ℕ, (b (n + 1) / 2) * Real.sin (((n + 2 : ℕ) : ℝ) * x)) +
          ∑' n : ℕ, (b (n + 1) / 2) * Real.sin ((n : ℝ) * x) := by
      rw [← hcoeff_s.tsum_mul_left, ← hsin_plus.tsum_add hsin_minus]
      refine tsum_congr fun n ↦ ?_
      have hid : Real.cos x * Real.sin (((n + 1 : ℕ) : ℝ) * x) =
          (Real.sin (((n + 2 : ℕ) : ℝ) * x) + Real.sin ((n : ℝ) * x)) / 2 := by
        have h1 : ((n + 2 : ℕ) : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
        have h2 : (n : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      rw [mul_left_comm, hid]
      ring
    have hsin_plus_shift :
        (∑' n : ℕ, (b (n + 1) / 2) * Real.sin (((n + 2 : ℕ) : ℝ) * x)) =
          ∑' m : ℕ, (b m / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
      have h0 : Summable fun m : ℕ ↦ (b m / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
        rw [← summable_nat_add_iff 1]
        refine hsin_plus.congr fun n ↦ ?_
        rw [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
      rw [h0.tsum_eq_zero_add, hb0, zero_div, zero_mul, zero_add]
    have hsin_minus_shift :
        (∑' n : ℕ, (b (n + 1) / 2) * Real.sin ((n : ℝ) * x)) =
          ∑' m : ℕ, (b (m + 2) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
      rw [hsin_minus.tsum_eq_zero_add]
      simp
    have hs_p : Summable fun m : ℕ ↦ (b m / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
      rw [← summable_nat_add_iff 1]
      refine hsin_plus.congr fun n ↦ ?_
      rw [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
    have hs_m : Summable fun m : ℕ ↦ (b (m + 2) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) :=
      (summable_nat_add_iff 1).mpr hsin_minus
    have hs_two : Summable fun m : ℕ ↦ (-2 * b (m + 1)) * Real.sin (((m + 1 : ℕ) : ℝ) * x) :=
      (hcoeff_s.mul_left (-2)).congr fun m ↦ by ring
    rw [sinFourierSeries_apply, sinFourierSeries_apply,
      show -(2 + Real.cos x) * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) =
        (-2) * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) -
          Real.cos x * (∑' n : ℕ, b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) by ring]
    rw [hsin_prod, hsin_plus_shift, hsin_minus_shift, ← hcoeff_s.tsum_mul_left]
    have h2eq : (∑' m : ℕ, (-2) * (b (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * x))) =
        ∑' m : ℕ, (-2 * b (m + 1)) * Real.sin (((m + 1 : ℕ) : ℝ) * x) :=
      tsum_congr fun m ↦ by ring
    rw [h2eq, ← hs_p.tsum_add hs_m, ← hs_two.tsum_sub (hs_p.add hs_m)]
    refine tsum_congr fun m ↦ ?_
    have hm := hb_tri m
    calc (-2 * b (m + 1)) * Real.sin (((m + 1 : ℕ) : ℝ) * x) -
          ((b m / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) +
            (b (m + 2) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x))
        = (-2 * b (m + 1) - (b m + b (m + 2)) / 2) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by ring
      _ = tRoot ^ (m + 1) * D.eval ((m + 1 : ℕ) : ℝ) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
          rw [hm]

end Papers.arxiv_2608_05677

end
