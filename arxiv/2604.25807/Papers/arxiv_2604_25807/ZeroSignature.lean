module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico D'Alessandro, Phattharaporn
   Singkanipa, Daniel Lidar, "Proof of the Error Scaling for Universally Robust Dynamical
   Decoupling Sequences", arXiv:2604.25807 (v1), https://arxiv.org/abs/2604.25807v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25807.Defs
public import Papers.arxiv_2604_25807.NonzeroSignature
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Order.Interval.Finset.Nat

/-!
# Generating Matrix Method and the Zero-Signature Fourier Identity

Formalization of Section V.B and Theorem 4 (`th:eq_39`) of:
* Domenico D'Alessandro, Phattharaporn Singkanipa, and Daniel Lidar,
  *Proof of the Error Scaling for Universally Robust Dynamical Decoupling Sequences*,
  `arXiv:2604.25807v1` (2026), <https://arxiv.org/abs/2604.25807v1>.

All declarations live strictly inside `namespace Papers.arxiv_2604_25807` and depend only on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `omegaR`: real-exponent root power $\omega^x = e^{i\Phi x/2}$ for `plus = true`.
* `transferMat`, `transferProd`: polynomial transfer matrix $P(t) = \prod_{j=1}^n (I + t K_j)$
  and its diagonal/antidiagonal coefficient expansion.
* `betaSeq`, `fourierSum_zero_of_transferProd_coeff`: two-parameter sequence $\beta_j$ and
  reduction of $A_0^{(k)}$ to $\lambda_{2k}$ via `nonzero_signature_identity`.
* `transferProd_four_mul`, `transferProd_four_mul_add_two_odd`,
  `transferProd_four_mul_add_two_even`: parity evaluations $P(t) = (1 - t^2)^{n/2} I$.
* `zero_signature_identity`, `fourierSum_zero_eq`: Theorem 4 (`th:eq_39`).

## Source correspondence

* Section V.B (`Pt`, `DiagAdiag`, `betaj`, `lambdal`, `lambdal2`): `omegaR`, `transferMat`,
  `transferProd`, `betaSeq`, `fourierSum_zero_of_transferProd_coeff`.
* Section V.B parity cases ($n = 4m$, $n = 4m+2$ odd/even $m$) and `th:eq_39`:
  `transferProd_four_mul`, `transferProd_four_mul_add_two_odd`,
  `transferProd_four_mul_add_two_even`, `fourierSum_zero_eq`, `zero_signature_identity`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_25807

public section

noncomputable section

open Complex Matrix Polynomial

/-! ### Real-exponent UR root power $\omega^x$ -/

/-- Real-exponent UR root power $\omega^x = \exp(i\Phi x / 2)$ for `plus = true`. -/
def omegaR (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((urPhi n true : ℂ) / 2) * (x : ℂ))

/-- Unfolding lemma for `omegaR`. -/
lemma omegaR_def (n : ℕ) (x : ℝ) :
    omegaR n x = Complex.exp (Complex.I * ((urPhi n true : ℂ) / 2) * (x : ℂ)) := by rw [omegaR]

@[simp]
lemma omegaR_zero (n : ℕ) : omegaR n 0 = 1 := by simp [omegaR_def]

lemma omegaR_add (n : ℕ) (x y : ℝ) : omegaR n (x + y) = omegaR n x * omegaR n y := by
  rw [omegaR_def, omegaR_def, omegaR_def, ← Complex.exp_add]; congr 1; push_cast; ring

lemma omegaR_neg (n : ℕ) (x : ℝ) : omegaR n (-x) = (omegaR n x)⁻¹ := by
  rw [omegaR_def, omegaR_def, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma omegaR_ne_zero (n : ℕ) (x : ℝ) : omegaR n x ≠ 0 := by
  rw [omegaR_def]; exact Complex.exp_ne_zero _

lemma star_omegaR (n : ℕ) (x : ℝ) : star (omegaR n x) = omegaR n (-x) := by
  rw [omegaR_def, omegaR_def, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast; ring

lemma omegaR_intCast (n : ℕ) (z : ℤ) : omegaR n (z : ℝ) = (omega n true) ^ z := by
  rw [omegaR_def, omega_def, ← Complex.exp_int_mul]; congr 1; push_cast; ring

lemma omegaR_four_mul_two_mul {m : ℕ} (hm : 1 ≤ m) :
    omegaR (4 * m) (2 * (m : ℝ)) = -1 ∧ omegaR (4 * m) (-(2 * (m : ℝ))) = -1 := by
  have hm0 : (m : ℂ) ≠ 0 := by norm_cast; omega
  have hpos : omegaR (4 * m) (2 * (m : ℝ)) = -1 := by
    rw [omegaR_def, urPhi_four_mul]
    simp only [↓reduceIte, one_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show Complex.I * (Real.pi / (m : ℂ) / 2) * (2 * (m : ℂ)) = Real.pi * Complex.I by
      field_simp [hm0], Complex.exp_pi_mul_I]
  exact ⟨hpos, by rw [omegaR_neg, hpos]; norm_num⟩

lemma omegaR_four_mul_add_two_half (m : ℕ) :
    omegaR (4 * m + 2) (((2 * m + 1 : ℕ) : ℝ)) = (-1 : ℂ) ^ m := by
  have h2m1 : (2 * (m : ℂ) + 1) ≠ 0 := by norm_cast
  rw [omegaR_def, urPhi_four_mul_add_two]
  simp only [↓reduceIte, one_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [show Complex.I * (2 * (m : ℂ) * Real.pi / (2 * (m : ℂ) + 1) / 2) *
      (((2 * m + 1 : ℕ) : ℂ)) = (m : ℂ) * (Real.pi * Complex.I) by
      push_cast; field_simp [h2m1], Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma omegaR_four_mul_add_two_case_even {m : ℕ} (hm : 1 ≤ m) (hm_even : Even m) :
    omegaR (4 * m + 2) (((2 * m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) / (m : ℝ)) = -1 ∧
      omegaR (4 * m + 2) (2 * (((2 * m + 1 : ℕ) : ℝ) ^ 2 / (2 * (m : ℝ)))) = -1 := by
  have hm0 : (m : ℂ) ≠ 0 := by norm_cast; omega
  have h2m1 : (2 * (m : ℂ) + 1) ≠ 0 := by norm_cast
  rw [omegaR_def, omegaR_def, urPhi_four_mul_add_two]
  simp only [↓reduceIte, one_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
  refine ⟨?_, ?_⟩
  · rw [show Complex.I * (2 * (m : ℂ) * Real.pi / (2 * (m : ℂ) + 1) / 2) *
        (((2 * m + 1 : ℕ) : ℂ) * ((m : ℂ) + 1) / (m : ℂ)) =
        ((m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by push_cast; field_simp [hm0, h2m1],
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    exact hm_even.add_one.neg_one_pow
  · rw [show Complex.I * (2 * (m : ℂ) * Real.pi / (2 * (m : ℂ) + 1) / 2) *
        (2 * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / (2 * (m : ℂ)))) =
        ((2 * m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by push_cast; field_simp [hm0, h2m1],
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    exact Odd.neg_one_pow ⟨m, rfl⟩

/-! ### Noncommutative polynomial transfer matrix product $P(t)$ -/

/-- Factor matrix $T_j(t) = I + t K_j = \begin{pmatrix} 1 & t\omega^{\beta_j} \\
t\omega^{-\beta_j} & 1 \end{pmatrix}$ over $\mathbb{C}[t]$. -/
def transferMat (n : ℕ) (β : Fin n → ℝ) (j : Fin n) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  Matrix.of ![![1, Polynomial.C (omegaR n (β j)) * Polynomial.X],
    ![Polynomial.C (omegaR n (-β j)) * Polynomial.X, 1]]

/-- Unfolding lemma for `transferMat`. -/
lemma transferMat_def (n : ℕ) (β : Fin n → ℝ) (j : Fin n) :
    transferMat n β j = Matrix.of ![![1, Polynomial.C (omegaR n (β j)) * Polynomial.X],
      ![Polynomial.C (omegaR n (-β j)) * Polynomial.X, 1]] := by rw [transferMat]

@[simp] lemma transferMat_apply_zero_zero (n : ℕ) (β : Fin n → ℝ) (j : Fin n) :
    transferMat n β j 0 0 = 1 := by simp [transferMat_def]

@[simp] lemma transferMat_apply_zero_one (n : ℕ) (β : Fin n → ℝ) (j : Fin n) :
    transferMat n β j 0 1 = Polynomial.C (omegaR n (β j)) * Polynomial.X := by
  simp [transferMat_def]

@[simp] lemma transferMat_apply_one_zero (n : ℕ) (β : Fin n → ℝ) (j : Fin n) :
    transferMat n β j 1 0 = Polynomial.C (omegaR n (-β j)) * Polynomial.X := by
  simp [transferMat_def]

@[simp] lemma transferMat_apply_one_one (n : ℕ) (β : Fin n → ℝ) (j : Fin n) :
    transferMat n β j 1 1 = 1 := by simp [transferMat_def]

/-- Polynomial generating matrix $P(t) = T_1(t)\cdots T_n(t)$. -/
def transferProd (n : ℕ) (β : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  (List.ofFn fun j : Fin n ↦ transferMat n β j).prod

/-- Unfolding lemma for `transferProd`. -/
lemma transferProd_def (n : ℕ) (β : Fin n → ℝ) :
    transferProd n β = (List.ofFn fun j : Fin n ↦ transferMat n β j).prod := by rw [transferProd]

private def transferProdLen (n m : ℕ) (β : Fin m → ℝ) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  (List.ofFn fun j : Fin m ↦
    Matrix.of ![![1, Polynomial.C (omegaR n (β j)) * Polynomial.X],
      ![Polynomial.C (omegaR n (-β j)) * Polynomial.X, 1]]).prod

private def seqSum (n : ℕ) {m : ℕ} (β : Fin m → ℝ) (l : ℕ) : ℂ :=
  ∑ r ∈ incSeqs m l, omegaR n (∑ j : Fin l, (-1 : ℝ) ^ (j : ℕ) * β (r j))

private lemma seqSum_zero (n m : ℕ) (β : Fin m → ℝ) : seqSum n β 0 = 1 := by
  have hcard : (incSeqs m 0).card = 1 := by rw [incSeqs_card, Nat.choose_zero_right]
  rcases Finset.card_eq_one.mp hcard with ⟨r₀, hr₀⟩
  rw [seqSum, hr₀, Finset.sum_singleton]; simp

private def castSuccOrderEmb (m : ℕ) : Fin m ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono Fin.castSucc fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h

private def extLastOrderEmb {l m : ℕ} (r : Fin l ↪o Fin m) : Fin (l + 1) ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono (Fin.lastCases (Fin.last m) fun j ↦ (r j).castSucc) fun a b hab ↦ by
    induction b using Fin.lastCases with
    | last =>
      obtain ⟨a', ha'⟩ := Fin.exists_castSucc_eq.mpr hab.ne
      dsimp; rw [← ha', Fin.lastCases_castSucc, Fin.lastCases_last]
      exact Fin.castSucc_lt_last (r a')
    | cast b' =>
      obtain ⟨a', ha'⟩ := Fin.exists_castSucc_eq.mpr (lt_of_lt_of_le hab (Fin.le_last _)).ne
      dsimp; rw [← ha', Fin.lastCases_castSucc, Fin.lastCases_castSucc,
        Fin.castSucc_lt_castSucc_iff]
      exact r.strictMono (Fin.castSucc_lt_castSucc_iff.mp (ha'.symm ▸ hab))

private lemma extLastOrderEmb_castSucc {l m : ℕ} (r : Fin l ↪o Fin m) (j : Fin l) :
    extLastOrderEmb r j.castSucc = (r j).castSucc := by
  change Fin.lastCases (Fin.last m) (fun k ↦ (r k).castSucc) j.castSucc = (r j).castSucc
  exact Fin.lastCases_castSucc j

private lemma extLastOrderEmb_last {l m : ℕ} (r : Fin l ↪o Fin m) :
    extLastOrderEmb r (Fin.last l) = Fin.last m := by
  change Fin.lastCases (Fin.last m) (fun k ↦ (r k).castSucc) (Fin.last l) = Fin.last m
  exact Fin.lastCases_last

private lemma seqSum_succ_len (n m l : ℕ) (β : Fin (m + 1) → ℝ) :
    seqSum n β (l + 1) = seqSum n (fun j : Fin m ↦ β j.castSucc) (l + 1) +
      seqSum n (fun j : Fin m ↦ β j.castSucc) l * omegaR n ((-1 : ℝ) ^ l * β (Fin.last m)) := by
  let β₀ : Fin m → ℝ := fun j ↦ β j.castSucc
  rw [seqSum, ← Finset.sum_filter_add_sum_filter_not (incSeqs (m + 1) (l + 1))
    (fun r ↦ (r (Fin.last l) : ℕ) < m)]
  congr 1
  · rw [seqSum]; symm
    refine Finset.sum_bij (fun (r' : Fin (l + 1) ↪o Fin m) _ ↦ r'.trans (castSuccOrderEmb m))
      (fun r' _ ↦ Finset.mem_filter.mpr ⟨mem_incSeqs _, (r' (Fin.last l)).isLt⟩)
      (fun _ _ _ _ h ↦ by ext j; exact Fin.val_eq_of_eq (Fin.castSucc_inj.mp
        (congrArg (fun f : Fin (l + 1) ↪o Fin (m + 1) ↦ f j) h)))
      (fun r hr ↦ ⟨{
          toFun := fun j ↦ ⟨(r j : ℕ),
            lt_of_le_of_lt (r.monotone (Fin.le_last j)) (Finset.mem_filter.mp hr).2⟩,
          inj' := fun _ _ h ↦ r.injective (Fin.ext (Fin.mk.inj h)),
          map_rel_iff' := r.le_iff_le }, mem_incSeqs _, rfl⟩)
      (fun _ _ ↦ rfl)
  · rw [seqSum, Finset.sum_mul]; symm
    refine Finset.sum_bij (fun (r' : Fin l ↪o Fin m) _ ↦ extLastOrderEmb r')
      (fun r' _ ↦ Finset.mem_filter.mpr ⟨mem_incSeqs _, by
        rw [extLastOrderEmb_last, Fin.val_last]; exact lt_irrefl m⟩)
      (fun _ _ _ _ h ↦ by
        ext j; have h0 := congrArg (fun f : Fin (l + 1) ↪o Fin (m + 1) ↦ f j.castSucc) h
        rw [extLastOrderEmb_castSucc, extLastOrderEmb_castSucc] at h0
        exact Fin.val_eq_of_eq (Fin.castSucc_inj.mp h0))
      (fun r hr ↦ by
        have hnot := (Finset.mem_filter.mp hr).2
        have hlast : r (Fin.last l) = Fin.last m := by
          ext; have := (r (Fin.last l)).isLt; rw [Fin.val_last]; omega
        refine ⟨{
            toFun := fun j ↦ ⟨(r j.castSucc : ℕ), by
              have := r.strictMono (Fin.castSucc_lt_last j); rw [hlast] at this; exact this⟩,
            inj' := fun _ _ h ↦ Fin.castSucc_inj.mp (r.injective (Fin.ext (Fin.mk.inj h))),
            map_rel_iff' := r.le_iff_le }, mem_incSeqs _, ?_⟩
        ext j; induction j using Fin.lastCases with
        | last => rw [extLastOrderEmb_last, hlast]
        | cast j' => rw [extLastOrderEmb_castSucc]; rfl)
      (fun r' _ ↦ by
        rw [Fin.sum_univ_castSucc, ← omegaR_add]
        congr 1
        have hsum : (∑ j : Fin l, (-1 : ℝ) ^ (j.castSucc : ℕ) * β (extLastOrderEmb r' j.castSucc)) =
            ∑ j : Fin l, (-1 : ℝ) ^ (j : ℕ) * β₀ (r' j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [extLastOrderEmb_castSucc]; rfl
        rw [hsum, extLastOrderEmb_last, Fin.val_last])

private lemma transferProdLen_coeff_aux (n m : ℕ) (β : Fin m → ℝ) :
    (∀ k, (transferProdLen n m β 0 0).coeff (2 * k) = seqSum n β (2 * k) ∧
          (transferProdLen n m β 0 1).coeff (2 * k) = 0) ∧
    (∀ k, (transferProdLen n m β 0 0).coeff (2 * k + 1) = 0 ∧
          (transferProdLen n m β 0 1).coeff (2 * k + 1) = seqSum n β (2 * k + 1)) := by
  induction m with
  | zero =>
    rw [show transferProdLen n 0 β = 1 by simp [transferProdLen]]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rcases k with _ | k
      · simp [seqSum_zero]
      · have hem : incSeqs 0 (2 * (k + 1)) = ∅ := Finset.card_eq_zero.mp
          (by rw [incSeqs_card, Nat.choose_eq_zero_of_lt (by omega)])
        simp [Polynomial.coeff_one, seqSum, hem]
    · have hem : incSeqs 0 (2 * k + 1) = ∅ := Finset.card_eq_zero.mp
        (by rw [incSeqs_card, Nat.choose_eq_zero_of_lt (by omega)])
      simp [Polynomial.coeff_one, seqSum, hem]
  | succ m ih =>
    let β₀ : Fin m → ℝ := fun j ↦ β j.castSucc
    let M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := transferProdLen n m β₀
    let b : ℝ := β (Fin.last m)
    have hprod : transferProdLen n (m + 1) β = M * Matrix.of
        ![![1, Polynomial.C (omegaR n b) * Polynomial.X],
          ![Polynomial.C (omegaR n (-b)) * Polynomial.X, 1]] := by
      rw [transferProdLen, List.ofFn_succ', List.concat_eq_append, List.prod_append,
        List.prod_singleton]; rfl
    have h00 : transferProdLen n (m + 1) β 0 0 =
        M 0 0 + M 0 1 * (Polynomial.C (omegaR n (-b)) * Polynomial.X) := by
      rw [hprod, Matrix.mul_apply, Fin.sum_univ_two]; simp
    have h01 : transferProdLen n (m + 1) β 0 1 =
        M 0 0 * (Polynomial.C (omegaR n b) * Polynomial.X) + M 0 1 := by
      rw [hprod, Matrix.mul_apply, Fin.sum_univ_two]; simp
    have ih₀ := ih β₀
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rcases k with _ | k
      · have h00' := (ih₀.1 0).1; have h01' := (ih₀.1 0).2
        simp only [mul_zero] at h00' h01'; rw [seqSum_zero] at h00'
        dsimp [M] at h00 h01; simp [h00, h01, h00', h01', seqSum_zero]
      · have hseq := seqSum_succ_len n m (2 * k + 1) β
        rw [show (-1 : ℝ) ^ (2 * k + 1) * b = -b by
          rw [pow_succ, (even_two_mul k).neg_one_pow]; ring] at hseq
        have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        exact ⟨by rw [h00, heq, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C, ← heq, (ih₀.1 (k + 1)).1, (ih₀.2 k).2]; exact hseq.symm,
          by rw [h01, heq, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C, ← heq, (ih₀.2 k).1, (ih₀.1 (k + 1)).2]; simp⟩
    · have hseq := seqSum_succ_len n m (2 * k) β
      rw [show (-1 : ℝ) ^ (2 * k) * b = b by rw [(even_two_mul k).neg_one_pow]; ring] at hseq
      exact ⟨by rw [h00, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, (ih₀.2 k).1, (ih₀.1 k).2]; simp,
        by rw [h01, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, (ih₀.1 k).1, (ih₀.2 k).2, add_comm]; exact hseq.symm⟩

/-- Even-degree $(0,0)$-coefficient expansion of `transferProd`. -/
lemma transferProd_apply_zero_zero_coeff_even (n : ℕ) (β : Fin n → ℝ) (k : ℕ) :
    ((transferProd n β) 0 0).coeff (2 * k) =
      ∑ r ∈ incSeqs n (2 * k), omegaR n (∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * β (r j)) :=
  (transferProdLen_coeff_aux n n β).1 k |>.1

/-- Odd-degree $(0,0)$-coefficients of `transferProd` vanish. -/
lemma transferProd_apply_zero_zero_coeff_odd (n : ℕ) (β : Fin n → ℝ) (k : ℕ) :
    ((transferProd n β) 0 0).coeff (2 * k + 1) = 0 :=
  (transferProdLen_coeff_aux n n β).2 k |>.1

private def swapJ : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := Matrix.of ![![0, 1], ![1, 0]]

private lemma swapJ_mul_swapJ : swapJ * swapJ = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [swapJ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma list_prod_conj_involution (U : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hU : U * U = 1)
    (L : List (Matrix (Fin 2) (Fin 2) (Polynomial ℂ))) :
    (L.map (fun A ↦ U * A * U)).prod = U * L.prod * U := by
  induction L with
  | nil => simpa using hU.symm
  | cons A L ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    calc (U * A * U) * (U * L.prod * U) = U * A * (U * U) * L.prod * U := by simp only [mul_assoc]
      _ = U * (A * L.prod) * U := by rw [hU, mul_one]; simp only [mul_assoc]

/-- Diagonal conjugate identity:
`((transferProd n β) 1 1).coeff (2 * k) = star (((transferProd n β) 0 0).coeff (2 * k))`. -/
lemma transferProd_apply_one_one_coeff_even (n : ℕ) (β : Fin n → ℝ) (k : ℕ) :
    ((transferProd n β) 1 1).coeff (2 * k) = star (((transferProd n β) 0 0).coeff (2 * k)) := by
  have hprod : swapJ * transferProd n β * swapJ = transferProd n (-β) := by
    rw [transferProd_def, transferProd_def, ← list_prod_conj_involution swapJ swapJ_mul_swapJ,
      List.map_ofFn]
    congr 1; congr 1; funext j; apply Matrix.ext; intro a b
    fin_cases a <;> fin_cases b <;>
      simp [swapJ, transferMat_def]
  have h11 : transferProd n β 1 1 = transferProd n (-β) 0 0 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) ↦ M 0 0) hprod
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp only [swapJ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, mul_zero, mul_one, zero_add] at h00
    exact h00
  rw [h11, transferProd_apply_zero_zero_coeff_even, transferProd_apply_zero_zero_coeff_even,
    star_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, star_omegaR]

/-! ### Parametric sequence $\beta_j$ and reduction to $P(t)$ -/

/-- The two-parameter sequence $\beta_j = (-1)^{j+1}(j + \gamma) + c$ (in $0$-based indexing). -/
def betaSeq {n : ℕ} (γ c : ℝ) (j : Fin n) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * ((j : ℝ) + 1 + γ) + c

/-- Unfolding lemma for `betaSeq`. -/
lemma betaSeq_def {n : ℕ} (γ c : ℝ) (j : Fin n) :
    betaSeq γ c j = (-1 : ℝ) ^ (j : ℕ) * ((j : ℝ) + 1 + γ) + c := by rw [betaSeq]

@[simp] lemma betaSeq_apply {n : ℕ} (γ c : ℝ) (j : Fin n) :
    betaSeq γ c j = (-1 : ℝ) ^ (j : ℕ) * ((j : ℝ) + 1 + γ) + c := by rw [betaSeq]

private lemma sum_neg_one_pow_two_mul (k : ℕ) : ∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (∑ j : Fin ((2 * k + 1) + 1), (-1 : ℝ) ^ (j : ℕ)) = 0
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.val_last]
    have hsum : (∑ x : Fin (2 * k), (-1 : ℝ) ^ (x.castSucc.castSucc : ℕ)) = 0 := ih
    rw [hsum, zero_add, (even_two_mul k).neg_one_pow, pow_succ, (even_two_mul k).neg_one_pow]
    ring

/-- Evaluation of the alternating sum
$\sum_{j=1}^{2k} (-1)^{j-1}\beta_{r_j} = W(r) + \gamma S(r)$. -/
lemma altSum_betaSeq {n k : ℕ} (γ c : ℝ) (r : Fin (2 * k) ↪o Fin n) :
    ∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * betaSeq γ c (r j) =
      (weightedSignature r : ℝ) + γ * (signature r : ℝ) := by
  have hterm : ∀ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * betaSeq γ c (r j) =
      ((-1 : ℝ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℝ) +
        γ * (-1 : ℝ) ^ ((j : ℕ) + (r j : ℕ))) + (-1 : ℝ) ^ (j : ℕ) * c := fun j ↦ by
    rw [betaSeq_apply, pow_add]; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_neg_one_pow_two_mul, zero_mul, add_zero]
  rw [weightedSignature_eq, signature_eq]; push_cast; rfl

private lemma sum_Icc_neg_to_pos (k : ℕ) (f : ℤ → ℂ) :
    ∑ b ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), f b =
      f 0 + ∑ a ∈ Finset.Icc 1 k, (f (a : ℤ) + f (-(a : ℤ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc (-(↑(k + 1) : ℤ)) (↑(k + 1) : ℤ) =
        insert (-(↑(k + 1) : ℤ)) (insert (↑(k + 1) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      ih, h2, Finset.sum_insert (by simp)]
    ring

/-- Fourier-sum decomposition of $\lambda_{2k}$ for `betaSeq γ c`. -/
lemma transferProd_betaSeq_coeff_eq_fourierSum (n k : ℕ) (γ c : ℝ) :
    ((transferProd n (betaSeq γ c)) 0 0).coeff (2 * k) =
      fourierSum n k true 0 + ∑ a ∈ Finset.Icc 1 k,
        (omegaR n (γ * (2 * (a : ℝ))) * fourierSum n k true (2 * (a : ℤ)) +
          omegaR n (-(γ * (2 * (a : ℝ)))) * fourierSum n k true (-(2 * (a : ℤ)))) := by
  rw [transferProd_apply_zero_zero_coeff_even]
  have hsummand : ∀ r : Fin (2 * k) ↪o Fin n,
      omegaR n (∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * betaSeq γ c (r j)) =
        omegaR n (γ * (signature r : ℝ)) * (omega n true) ^ weightedSignature r := fun r ↦ by
    rw [altSum_betaSeq, omegaR_add, omegaR_intCast, mul_comm]
  simp_rw [hsummand]
  let sigRange : Finset ℤ := (Finset.Icc (-(k : ℤ)) (k : ℤ)).image (2 * ·)
  have hmaps : ∀ r ∈ incSeqs n (2 * k), signature r ∈ sigRange := fun r _ ↦ by
    rcases even_signature r with ⟨a, ha⟩; have hle := abs_signature_le r
    have ha2 : signature r = 2 * a := by omega
    rw [ha2] at hle
    exact Finset.mem_image.mpr
      ⟨a, Finset.mem_Icc.mpr (by rcases abs_le.mp hle with ⟨h1, h2⟩; omega), ha2.symm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ s ∈ sigRange,
      (∑ r ∈ (incSeqs n (2 * k)).filter (fun r ↦ signature r = s),
        omegaR n (γ * (signature r : ℝ)) * (omega n true) ^ weightedSignature r) =
      omegaR n (γ * (s : ℝ)) * fourierSum n k true s := fun s _ ↦ by
    rw [fourierSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_image (fun a _ b _ h ↦ by omega), sum_Icc_neg_to_pos]
  simp only [Int.cast_zero, mul_zero, omegaR_zero, one_mul, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_neg, mul_neg]

/-- Key reduction lemma: if $\lambda_{2k} = (-1)^k \binom{n/2}{k}$ for some $(\gamma, c)$, then
$A_0^{(k)} = (-1)^k \binom{n/2}{k}$. -/
lemma fourierSum_zero_of_transferProd_coeff {n k : ℕ} (hn_even : Even n) (hn : 4 ≤ n)
    (hk : k < n / 2) (γ c : ℝ)
    (hcoeff : ((transferProd n (betaSeq γ c)) 0 0).coeff (2 * k) =
      (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ)) :
    fourierSum n k true 0 = (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ) := by
  rw [transferProd_betaSeq_coeff_eq_fourierSum] at hcoeff
  have hre : (fourierSum n k true 0).re = ((-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ)).re := by
    have hpair : ∀ a ∈ Finset.Icc 1 k,
        (omegaR n (γ * (2 * (a : ℝ))) * fourierSum n k true (2 * (a : ℤ)) +
          omegaR n (-(γ * (2 * (a : ℝ)))) * fourierSum n k true (-(2 * (a : ℤ)))).re = 0 := by
      intro a ha; rw [Finset.mem_Icc] at ha
      have hs_pos : 0 < |(2 * (a : ℤ))| := by rw [abs_of_pos (by omega)]; omega
      have hs_lt : |(2 * (a : ℤ))| < (n : ℤ) := by
        rcases hn_even with ⟨t, rfl⟩; rw [abs_of_pos (by omega)]; omega
      have hnz := nonzero_signature_identity (k := k) hn_even hn true ⟨(a : ℤ), by ring⟩
        hs_pos hs_lt
      have hconj : fourierSum n k true (-(2 * (a : ℤ))) =
          -star (fourierSum n k true (2 * (a : ℤ))) := by
        have hs := congrArg star hnz; rw [star_neg, star_star] at hs
        exact (neg_eq_iff_eq_neg.mpr hs).symm
      rw [hconj, ← star_omegaR, mul_neg, mul_comm (star (omegaR _ _)), ← star_mul,
        Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re, add_neg_cancel]
    have hcongr := congrArg Complex.re hcoeff
    rwa [Complex.add_re, Complex.re_sum, Finset.sum_eq_zero hpair, add_zero] at hcongr
  have him : (fourierSum n k true 0).im = ((-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ)).im := by
    rw [fourierSum_zero_im hn_even hn k true, show ((-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ)) =
      (((-1 : ℝ) ^ k * (Nat.choose (n / 2) k : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
  exact Complex.ext hre him

/-! ### Outermost pairing cancellation and the three parity cases -/

private lemma mat2_mul_neg_eq {u v : ℂ} (huv : u * v = 1) :
    Matrix.of ![![1, Polynomial.C u * Polynomial.X], ![Polynomial.C v * Polynomial.X, 1]] *
      Matrix.of ![![1, Polynomial.C (-u) * Polynomial.X], ![Polynomial.C (-v) * Polynomial.X, 1]] =
      (1 - (Polynomial.X : Polynomial ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) := by
  have hvu : v * u = 1 := mul_comm v u ▸ huv
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, one_mul]
  · rw [show 1 + Polynomial.C u * Polynomial.X * (Polynomial.C (-v) * Polynomial.X) =
        1 - Polynomial.C (u * v) * Polynomial.X ^ 2 by
        rw [map_neg, Polynomial.C_mul]; ring, huv, map_one]; ring
  · simp [map_neg]
  · simp [map_neg]
  · rw [show Polynomial.C v * Polynomial.X * (Polynomial.C (-u) * Polynomial.X) + 1 =
        1 - Polynomial.C (v * u) * Polynomial.X ^ 2 by
        rw [map_neg, Polynomial.C_mul]; ring, hvu, map_one]; ring

/-- General outermost-pairing cancellation for matrix products of length $2r$. -/
lemma list_ofFn_outer_pair {r : ℕ} (c : Polynomial ℂ)
    (f : Fin (2 * r) → Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (hpair : ∀ i : Fin r, f ⟨(i : ℕ), by omega⟩ * f ⟨2 * r - 1 - (i : ℕ), by omega⟩ = c • 1) :
    (List.ofFn f).prod = c ^ r • 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    let g : Fin (2 * r) → Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := fun j ↦ f ⟨(j : ℕ) + 1, by omega⟩
    have hsplit : List.ofFn f =
        f ⟨0, by omega⟩ :: (List.ofFn g ++ [f ⟨2 * (r + 1) - 1, by omega⟩]) := by
      refine List.ext_get (by simp) fun i hi1 hi2 ↦ ?_
      rw [List.length_ofFn] at hi1
      rcases i with _ | i
      · simp
      · simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_ofFn]
        by_cases hi : i < 2 * r
        · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]
        · have : i = 2 * r := by omega
          subst this
          rw [List.getElem_append_right (by rw [List.length_ofFn])]
          simp only [List.length_ofFn, tsub_self, List.getElem_singleton]
          exact congrArg f (Fin.ext (by dsimp; omega))
    have hg : ∀ i : Fin r,
        g ⟨(i : ℕ), by omega⟩ * g ⟨2 * r - 1 - (i : ℕ), by omega⟩ = c • 1 := fun i ↦ by
      simpa [g, show 2 * r - 1 - (i : ℕ) + 1 = 2 * (r + 1) - 1 - ((i : ℕ) + 1) by omega]
        using hpair ⟨(i : ℕ) + 1, by omega⟩
    have h0 := hpair ⟨0, by omega⟩; simp only [Nat.sub_zero] at h0
    rw [hsplit, List.prod_cons, List.prod_append, List.prod_singleton, ih g hg,
      Matrix.smul_mul, one_mul, Matrix.mul_smul, h0, smul_smul, mul_comm, pow_succ']

private lemma transferProd_prefix_outer_pair {n m : ℕ} (hm : 2 * m ≤ n) (β : Fin n → ℝ)
    (hpair : ∀ j : Fin m, omegaR n (β ⟨2 * m - 1 - (j : ℕ), by have := j.isLt; omega⟩) =
        -omegaR n (β ⟨(j : ℕ), by have := j.isLt; omega⟩)) :
    (List.ofFn fun j : Fin (2 * m) ↦ transferMat n β ⟨(j : ℕ), by have := j.isLt; omega⟩).prod =
      (1 - (Polynomial.X : Polynomial ℂ) ^ 2) ^ m •
        (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) := by
  refine list_ofFn_outer_pair (1 - (Polynomial.X : Polynomial ℂ) ^ 2) _ fun i ↦ ?_
  have hneg : omegaR n (-β ⟨2 * m - 1 - (i : ℕ), by have := i.isLt; omega⟩) =
      -omegaR n (-β ⟨(i : ℕ), by have := i.isLt; omega⟩) := by
    rw [omegaR_neg, hpair i, omegaR_neg, inv_neg]
  simp only [transferMat_def]; rw [hpair i, hneg]
  exact mat2_mul_neg_eq (by rw [omegaR_neg, mul_inv_cancel₀ (omegaR_ne_zero n _)])

private lemma transferProd_eq_conj_half {n r : ℕ} (hn : n = 2 * r) (β : Fin n → ℝ)
    (U : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hU : U * U = 1)
    (hshift : ∀ j : Fin r,
      U * transferMat n β ⟨(j : ℕ), by omega⟩ * U = transferMat n β ⟨(j : ℕ) + r, by omega⟩) :
    transferProd n β =
      (List.ofFn fun j : Fin r ↦ transferMat n β ⟨(j : ℕ), by omega⟩).prod * U *
        (List.ofFn fun j : Fin r ↦ transferMat n β ⟨(j : ℕ), by omega⟩).prod * U := by
  have hsplit : transferProd n β =
      (List.ofFn fun j : Fin r ↦ transferMat n β ⟨(j : ℕ), by omega⟩).prod *
        (List.ofFn fun j : Fin r ↦ transferMat n β ⟨(j : ℕ) + r, by omega⟩).prod := by
    rw [transferProd_def, ← List.prod_append]; congr 1
    refine List.ext_get (by simp [hn]; omega) fun i hi1 hi2 ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_append, List.getElem_ofFn]
    by_cases hi : i < r
    · simp [hi]
    · simp only [hi, ↓reduceDIte, List.length_ofFn]; congr 1; ext; dsimp; omega
  have hhalf : (List.ofFn fun j : Fin r ↦ transferMat n β ⟨(j : ℕ) + r, by omega⟩).prod =
      U * (List.ofFn fun j : Fin r ↦ transferMat n β ⟨(j : ℕ), by omega⟩).prod * U := by
    rw [← list_prod_conj_involution U hU, List.map_ofFn]
    congr 1; simp [Function.comp_def, ← hshift]
  rw [hsplit, hhalf]; simp only [mul_assoc]

private lemma omegaR_betaSeq_pair {n m : ℕ} (hm : 2 * m ≤ n) (γ c : ℝ) (j : Fin m)
    (hω : omegaR n (2 * (m : ℝ) + 1 + 2 * γ) = -1) :
    omegaR n (betaSeq (n := n) γ c ⟨2 * m - 1 - (j : ℕ), by have := j.isLt; omega⟩) =
      -omegaR n (betaSeq (n := n) γ c ⟨(j : ℕ), by have := j.isLt; omega⟩) := by
  have hj_lt := j.isLt
  have hneg : omegaR n (-(2 * (m : ℝ) + 1 + 2 * γ)) = -1 := by rw [omegaR_neg, hω]; norm_num
  rcases Nat.even_or_odd (j : ℕ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hpow : (-1 : ℝ) ^ (2 * m - 1 - (j : ℕ)) = -1 := Odd.neg_one_pow ⟨m - t - 1, by omega⟩
    have hpowj : (-1 : ℝ) ^ (j : ℕ) = 1 := Even.neg_one_pow ⟨t, by omega⟩
    rw [show betaSeq (n := n) γ c ⟨2 * m - 1 - (j : ℕ), by omega⟩ =
        betaSeq (n := n) γ c ⟨(j : ℕ), by omega⟩ + (-(2 * (m : ℝ) + 1 + 2 * γ)) by
      simp only [betaSeq_apply, hpow, hpowj]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring, omegaR_add, hneg, mul_neg, mul_one]
  · have hpow : (-1 : ℝ) ^ (2 * m - 1 - (j : ℕ)) = 1 := Even.neg_one_pow ⟨m - t - 1, by omega⟩
    have hpowj : (-1 : ℝ) ^ (j : ℕ) = -1 := Odd.neg_one_pow ⟨t, ht⟩
    rw [show betaSeq (n := n) γ c ⟨2 * m - 1 - (j : ℕ), by omega⟩ =
        betaSeq (n := n) γ c ⟨(j : ℕ), by omega⟩ + (2 * (m : ℝ) + 1 + 2 * γ) by
      simp only [betaSeq_apply, hpow, hpowj]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring, omegaR_add, hω, mul_neg, mul_one]

/-- Case $n = 4m$ ($m \ge 1$): with $\gamma = c = -1/2$, $P(t) = (1 - t^2)^{2m} I$. -/
lemma transferProd_four_mul {m : ℕ} (hm : 1 ≤ m) :
    transferProd (4 * m) (betaSeq (-1 / 2) (-1 / 2)) =
      (1 - (Polynomial.X : Polynomial ℂ) ^ 2) ^ (2 * m) •
        (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) := by
  let β : Fin (4 * m) → ℝ := betaSeq (-1 / 2) (-1 / 2)
  let diagE : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := Matrix.of ![![1, 0], ![0, -1]]
  have hE2 : diagE * diagE = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [diagE, Matrix.mul_apply, Fin.sum_univ_two]
  have hev := omegaR_four_mul_two_mul hm
  have hshift : ∀ j : Fin (2 * m),
      omegaR (4 * m) (β ⟨(j : ℕ) + 2 * m, by omega⟩) =
        -omegaR (4 * m) (β ⟨(j : ℕ), by omega⟩) := fun j ↦ by
    have hpow : (-1 : ℝ) ^ ((j : ℕ) + 2 * m) = (-1 : ℝ) ^ (j : ℕ) := by
      rw [pow_add, (even_two_mul m).neg_one_pow, mul_one]
    rw [show β ⟨(j : ℕ) + 2 * m, by omega⟩ =
        β ⟨(j : ℕ), by omega⟩ + (-1 : ℝ) ^ (j : ℕ) * (2 * (m : ℝ)) by
      simp only [β, betaSeq_apply, hpow]; push_cast; ring, omegaR_add]
    rcases Nat.even_or_odd (j : ℕ) with hj | hj
    · rw [hj.neg_one_pow, one_mul, hev.1, mul_neg, mul_one]
    · rw [hj.neg_one_pow, neg_one_mul, hev.2, mul_neg, mul_one]
  have hP := transferProd_eq_conj_half (by ring : 4 * m = 2 * (2 * m)) β diagE hE2 fun j ↦ by
    have hneg : omegaR (4 * m) (-β ⟨(j : ℕ) + 2 * m, by omega⟩) =
        -omegaR (4 * m) (-β ⟨(j : ℕ), by omega⟩) := by
      rw [omegaR_neg, hshift j, omegaR_neg, inv_neg]
    apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;>
      simp [diagE, transferMat_def, Matrix.mul_apply, Fin.sum_univ_two, hshift j, hneg]
  have hQ := transferProd_prefix_outer_pair (by omega : 2 * m ≤ 4 * m) β fun j ↦
    omegaR_betaSeq_pair (by omega) (-1 / 2) (-1 / 2) j
      (by rw [show (2 * (m : ℝ) + 1 + 2 * (-1 / 2 : ℝ)) = 2 * (m : ℝ) by ring]; exact hev.1)
  rw [show transferProd (4 * m) (betaSeq (-1 / 2) (-1 / 2)) = transferProd (4 * m) β from rfl,
    hP, hQ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, hE2, ← pow_add,
    ← two_mul]

private lemma transferProd_four_mul_add_two_shared {m : ℕ} (β : Fin (4 * m + 2) → ℝ)
    (hshift : ∀ j : Fin (2 * m + 1), omegaR (4 * m + 2) (β ⟨(j : ℕ) + (2 * m + 1), by omega⟩) =
        omegaR (4 * m + 2) (-β ⟨(j : ℕ), by omega⟩))
    (hpair : ∀ j : Fin m, omegaR (4 * m + 2) (β ⟨2 * m - 1 - (j : ℕ), by omega⟩) =
        -omegaR (4 * m + 2) (β ⟨(j : ℕ), by omega⟩))
    (hmid : omegaR (4 * m + 2) (2 * β ⟨2 * m, by omega⟩) = -1) :
    transferProd (4 * m + 2) β = (1 - (Polynomial.X : Polynomial ℂ) ^ 2) ^ (2 * m + 1) •
      (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) := by
  have hP := transferProd_eq_conj_half (by ring : 4 * m + 2 = 2 * (2 * m + 1)) β swapJ
    swapJ_mul_swapJ fun j ↦ by
      have hneg : omegaR (4 * m + 2) (-β ⟨(j : ℕ) + (2 * m + 1), by omega⟩) =
          omegaR (4 * m + 2) (β ⟨(j : ℕ), by omega⟩) := by
        rw [omegaR_neg, hshift j, omegaR_neg, inv_inv]
      apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;>
        simp [swapJ, transferMat_def, Matrix.mul_apply, Fin.sum_univ_two, ← hshift j, ← hneg]
  let TN : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := transferMat (4 * m + 2) β ⟨2 * m, by omega⟩
  have hQ₀ := transferProd_prefix_outer_pair (by omega : 2 * m ≤ 4 * m + 2) β hpair
  have hQ : (List.ofFn fun j : Fin (2 * m + 1) ↦
      transferMat (4 * m + 2) β ⟨(j : ℕ), by omega⟩).prod =
      (1 - (Polynomial.X : Polynomial ℂ) ^ 2) ^ m • TN := by
    have hofFn : (List.ofFn fun j : Fin (2 * m + 1) ↦
          transferMat (4 * m + 2) β ⟨(j : ℕ), by omega⟩) =
        (List.ofFn fun j : Fin (2 * m) ↦
          transferMat (4 * m + 2) β ⟨(j : ℕ), by omega⟩) ++ [TN] := by
      rw [List.ofFn_succ', List.concat_eq_append]; rfl
    rw [hofFn, List.prod_append, List.prod_singleton, hQ₀, Matrix.smul_mul, one_mul]
  have hTN_prod : TN * swapJ * TN * swapJ = (1 - (Polynomial.X : Polynomial ℂ) ^ 2) • 1 := by
    set w : ℂ := omegaR (4 * m + 2) (β ⟨2 * m, by omega⟩)
    have hw_sq : w ^ 2 = -1 := by rw [sq, ← omegaR_add, ← two_mul]; exact hmid
    have hw_inv : omegaR (4 * m + 2) (-β ⟨2 * m, by omega⟩) = -w := by
      rw [omegaR_neg, inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hw_sq, neg_neg])]
    have hswap : swapJ * TN * swapJ = Matrix.of ![![1, Polynomial.C (-w) * Polynomial.X],
        ![Polynomial.C (-(-w)) * Polynomial.X, 1]] := by
      apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;>
        simp [TN, swapJ, transferMat_def, Matrix.mul_apply, Fin.sum_univ_two, hw_inv, w]
    have hTN_mat : TN = Matrix.of ![![1, Polynomial.C w * Polynomial.X],
        ![Polynomial.C (-w) * Polynomial.X, 1]] := by
      apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;>
        simp [TN, transferMat_def, hw_inv, w]
    rw [mul_assoc TN swapJ TN, mul_assoc TN (swapJ * TN) swapJ, hswap, hTN_mat]
    exact mat2_mul_neg_eq (by rw [mul_neg, ← sq, hw_sq, neg_neg])
  rw [hP, hQ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hTN_prod, smul_smul, ← pow_add, ← two_mul, ← pow_succ]

/-- Case $n = 4m + 2$ with $m$ odd: $\gamma = 0$, $c = N/2$ gives $P(t) = (1 - t^2)^{2m+1} I$. -/
lemma transferProd_four_mul_add_two_odd {m : ℕ} (hm_odd : Odd m) :
    let N : ℕ := 2 * m + 1
    transferProd (4 * m + 2) (betaSeq 0 ((N : ℝ) / 2)) =
      (1 - (Polynomial.X : Polynomial ℂ) ^ 2) ^ N •
        (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) := by
  intro N
  let β : Fin (4 * m + 2) → ℝ := betaSeq 0 ((N : ℝ) / 2)
  have hωN : omegaR (4 * m + 2) (N : ℝ) = -1 := by
    rw [omegaR_four_mul_add_two_half]; exact hm_odd.neg_one_pow
  have hω2N : omegaR (4 * m + 2) (2 * (N : ℝ)) = 1 := by rw [two_mul, omegaR_add, hωN]; norm_num
  refine transferProd_four_mul_add_two_shared β ?_ ?_ ?_
  · intro j
    have hpow : (-1 : ℝ) ^ ((j : ℕ) + (2 * m + 1)) = -((-1 : ℝ) ^ (j : ℕ)) := by
      rw [pow_add, Odd.neg_one_pow ⟨m, rfl⟩]; ring
    rcases Nat.even_or_odd (j : ℕ) with hj | hj
    · rw [show β ⟨(j : ℕ) + (2 * m + 1), by omega⟩ = -β ⟨(j : ℕ), by omega⟩ by
        simp only [β, betaSeq_apply]; rw [hpow, hj.neg_one_pow]; push_cast [N]; ring]
    · rw [show β ⟨(j : ℕ) + (2 * m + 1), by omega⟩ = -β ⟨(j : ℕ), by omega⟩ + 2 * (N : ℝ) by
        simp only [β, betaSeq_apply]; rw [hpow, hj.neg_one_pow]; push_cast [N]; ring,
        omegaR_add, hω2N, mul_one]
  · exact fun j ↦ omegaR_betaSeq_pair (by omega) 0 ((N : ℝ) / 2) j (by
      rw [show (2 * (m : ℝ) + 1 + 2 * (0 : ℝ)) = (N : ℝ) by push_cast [N]; ring]; exact hωN)
  · rw [show 2 * β ⟨2 * m, by omega⟩ = (N : ℝ) + 2 * (N : ℝ) by
      simp only [β, betaSeq_apply, (even_two_mul m).neg_one_pow]; push_cast [N]; ring,
      omegaR_add, hωN, hω2N, mul_one]

/-- Case $n = 4m + 2$ with $m \ge 1$ even: $\gamma = N/(2m)$, $c = 0$ gives
$P(t) = (1 - t^2)^{2m+1} I$. -/
lemma transferProd_four_mul_add_two_even {m : ℕ} (hm : 1 ≤ m) (hm_even : Even m) :
    let N : ℕ := 2 * m + 1
    transferProd (4 * m + 2) (betaSeq ((N : ℝ) / (2 * (m : ℝ))) 0) =
      (1 - (Polynomial.X : Polynomial ℂ) ^ 2) ^ N •
        (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) := by
  intro N
  let β : Fin (4 * m + 2) → ℝ := betaSeq ((N : ℝ) / (2 * (m : ℝ))) 0
  have hm0 : (m : ℝ) ≠ 0 := by norm_cast; omega
  have hωN : omegaR (4 * m + 2) (N : ℝ) = 1 := by
    rw [omegaR_four_mul_add_two_half]; exact hm_even.neg_one_pow
  have hωnegN : omegaR (4 * m + 2) (-(N : ℝ)) = 1 := by rw [omegaR_neg, hωN]; norm_num
  have hev := omegaR_four_mul_add_two_case_even hm hm_even
  refine transferProd_four_mul_add_two_shared β ?_ ?_ ?_
  · intro j
    have hpow : (-1 : ℝ) ^ ((j : ℕ) + (2 * m + 1)) = -((-1 : ℝ) ^ (j : ℕ)) := by
      rw [pow_add, Odd.neg_one_pow ⟨m, rfl⟩]; ring
    rw [show β ⟨(j : ℕ) + (2 * m + 1), by omega⟩ =
        -β ⟨(j : ℕ), by omega⟩ - (-1 : ℝ) ^ (j : ℕ) * (N : ℝ) by
      simp only [β, betaSeq_apply]; rw [hpow]; push_cast [N]; ring, sub_eq_add_neg, omegaR_add]
    rcases Nat.even_or_odd (j : ℕ) with hj | hj
    · rw [hj.neg_one_pow, one_mul, hωnegN, mul_one]
    · rw [hj.neg_one_pow, neg_one_mul, neg_neg, hωN, mul_one]
  · exact fun j ↦ omegaR_betaSeq_pair (by omega) ((N : ℝ) / (2 * (m : ℝ))) 0 j (by
      rw [show 2 * (m : ℝ) + 1 + 2 * ((N : ℝ) / (2 * (m : ℝ))) =
          (N : ℝ) * ((m : ℝ) + 1) / (m : ℝ) by push_cast [N]; field_simp [hm0]]
      exact hev.1)
  · rw [show 2 * β ⟨2 * m, by omega⟩ = 2 * ((N : ℝ) ^ 2 / (2 * (m : ℝ))) by
      simp only [β, betaSeq_apply, (even_two_mul m).neg_one_pow]
      push_cast [N]; field_simp [hm0]; ring]
    exact hev.2

private lemma one_sub_X_sq_pow_coeff (r k : ℕ) :
    ((1 - (Polynomial.X : Polynomial ℂ) ^ 2) ^ r).coeff (2 * k) =
      (-1 : ℂ) ^ k * (Nat.choose r k : ℂ) := by
  rw [sub_eq_neg_add, add_pow]
  change (Polynomial.lcoeff ℂ (2 * k)) _ = _
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (Polynomial.lcoeff ℂ (2 * k))
        ((-(Polynomial.X : Polynomial ℂ) ^ 2) ^ i * 1 ^ (r - i) *
          (Nat.choose r i : Polynomial ℂ)) =
        if i = k then (-1 : ℂ) ^ k * (Nat.choose r k : ℂ) else 0 := fun i _ ↦ by
    have hp : (-(Polynomial.X : Polynomial ℂ) ^ 2) ^ i * 1 ^ (r - i) *
        (Nat.choose r i : Polynomial ℂ) =
        Polynomial.C ((-1 : ℂ) ^ i * (Nat.choose r i : ℂ)) * Polynomial.X ^ (2 * i) := by
      rw [one_pow, mul_one, neg_pow, ← pow_mul]
      simp only [Polynomial.C_mul, map_neg, map_one, map_pow, map_natCast]
      ring
    change (_ : Polynomial ℂ).coeff (2 * k) = _
    rw [hp, Polynomial.coeff_C_mul_X_pow]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, show 2 * k ≠ 2 * i by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hkr
  · rfl
  · rw [Finset.mem_range, not_lt] at hkr; rw [Nat.choose_eq_zero_of_lt hkr]; simp

/-! ### Zero-signature Fourier identity -/

/-- For every even $n \ge 4$, $k < n / 2$, and either UR choice of $\Phi$,
$A_0^{(k)} = (-1)^k \binom{n/2}{k}$. -/
theorem fourierSum_zero_eq {n k : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (hk : k < n / 2)
    (plus : Bool) :
    fourierSum n k plus 0 = (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ) := by
  suffices htrue : fourierSum n k true 0 = (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ) by
    cases plus <;> [ (rw [fourierSum_false_eq_star, htrue]; simp); exact htrue ]
  by_cases h4 : 4 ∣ n
  · rcases h4 with ⟨m, rfl⟩
    exact fourierSum_zero_of_transferProd_coeff hn_even hn hk (-1 / 2) (-1 / 2) (by
      rw [transferProd_four_mul (by omega : 1 ≤ m), Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, one_sub_X_sq_pow_coeff, show 4 * m / 2 = 2 * m by omega])
  · have hmod : n = 4 * (n / 4) + 2 := by rcases hn_even with ⟨t, rfl⟩; omega
    set m : ℕ := n / 4
    have hhalf : (4 * m + 2) / 2 = 2 * m + 1 := by omega
    rw [hmod] at hn_even hn hk ⊢
    rcases Nat.even_or_odd m with hm_even | hm_odd
    · exact fourierSum_zero_of_transferProd_coeff hn_even hn hk
        (((2 * m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))) 0 (by
        rw [transferProd_four_mul_add_two_even (by omega : 1 ≤ m) hm_even, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, one_sub_X_sq_pow_coeff, hhalf])
    · exact fourierSum_zero_of_transferProd_coeff hn_even hn hk
        0 (((2 * m + 1 : ℕ) : ℝ) / 2) (by
        rw [transferProd_four_mul_add_two_odd hm_odd, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, one_sub_X_sq_pow_coeff, hhalf])

/-- Zero-signature Fourier identity: for every even $n \ge 4$, $k < n / 2$, and either UR choice
of $\Phi$, $A_0^{(k)} = (A_0^{(k)})^* = (-1)^k \binom{n/2}{k}$. -/
theorem zero_signature_identity {n k : ℕ} (hn_even : Even n) (hn : 4 ≤ n)
    (hk : k < n / 2) (plus : Bool) :
    fourierSum n k plus 0 = star (fourierSum n k plus 0) ∧
      fourierSum n k plus 0 = (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ) :=
  ⟨(fourierSum_zero_real hn_even hn k plus).symm, fourierSum_zero_eq hn_even hn hk plus⟩

end

end

end Papers.arxiv_2604_25807
