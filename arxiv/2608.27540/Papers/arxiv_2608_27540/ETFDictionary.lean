module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Ivanitskiy, John Jasper, Emily
   J. King, Dustin G. Mixon, "Towards a mathematical theory of superposition", arXiv:2608.27540
   (v1), https://arxiv.org/abs/2608.27540v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27540.ETFSignBalance

import PaperLib.Analysis.EquiangularTightFrame.Spark
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-!
# Worst-Case Support Recovery for Real Equiangular Tight Frames

Exact worst-case superposition threshold `k(W) = ⌊k'(W) / 2⌋` and diagonal-dominance threshold
`k'(W) = ⌈√(d(n - 1) / (n - d))⌉` for real `(d, n)`-equiangular tight frames with `n > d + 1`
in `arXiv:2608.27540v1` ("Towards a mathematical theory of superposition"), together with the
real `(2, 4)` Gerzon nonexistence bound, Lemmens–Seidel odd-integer reciprocal-coherence
integrality, and the concrete `(3, 6)` icosahedral ETF witness, all proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2608_27540.not_isETF_two_four`: nonexistence of real `(2, 4)`-ETFs.
- `Papers.arxiv_2608_27540.inv_coherence_odd_int_of_isETF`: Lemmens–Seidel odd integrality of
  `1 / μ` and the Naimark-complement reciprocal coherence when `1 < d`, `d + 1 < n`, and
  `n ≠ 2 * d`.
- `Papers.arxiv_2608_27540.thm_lowersat`: lower-bound saturation `kDiagDom W / 2 = kSuperpos W`
  for all real `(d, n)`-ETFs with `d + 1 < n`.
- `Papers.arxiv_2608_27540.thm_mainETF`: main ETF superposition theorem giving both
  `kSuperpos W = kDiagDom W / 2` and `kDiagDom W = ⌈√(d(n - 1) / (n - d))⌉₊`.
- `Papers.arxiv_2608_27540.icosahedralETF`, `isETF_icosahedralETF`,
  `kDiagDom_icosahedralETF`, `kSuperpos_icosahedralETF`: explicit `(3, 6)` icosahedral ETF
  witness satisfying `k'(W) = 3` and `k(W) = 1`.

## Source correspondence

From `superposition.tex` (`arXiv:2608.27540v1`):
- Section 4 (lines 675–677): Theorem 9.
- Section 6 (lines 934–1052): Lemmens–Seidel odd integrality (lines 956, 998), real `(2, 4)`
  nonexistence (line 1037), Theorem 16, and proof of Theorem 9
  (lines 1049–1051).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27540

open Matrix Real
open scoped InnerProductSpace

/-! ### Reindexing, Rescaling, and Real `(2, 4)` Gerzon Nonexistence -/

section GerzonAndIntegralityHelpers

/-- Gram entry `(Wᵀ * W) i j` equals the Euclidean inner product of columns `i` and `j`. -/
private lemma gram_entry {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    (Wᵀ * W) i j = ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.inner_frameCol_eq_conjTranspose_mul W i j).symm

/-- Reindexing rows and columns of a real ETF along equivalences preserves `Matrix.IsETF`. -/
private lemma isETF_submatrix_equiv {d d' n n' : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A b μ : ℝ}
    (hW : Matrix.IsETF W A b μ) (e₁ : Fin d' ≃ Fin d) (e₂ : Fin n' ≃ Fin n) :
    Matrix.IsETF (W.submatrix e₁ e₂) A b μ := by
  have hinner (j k : Fin n') :
      ⟪Matrix.frameCol (W.submatrix e₁ e₂) j, Matrix.frameCol (W.submatrix e₁ e₂) k⟫_ℝ =
        ⟪Matrix.frameCol W (e₂ j), Matrix.frameCol W (e₂ k)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.frameCol_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp e₁ fun r ↦ W r (e₂ k) * W r (e₂ j)
  refine ⟨⟨hW.1.1, ?_⟩, ⟨hW.2.1, hW.2.2.1, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
  · ext r s
    have hmul : ((W.submatrix e₁ e₂) * (W.submatrix e₁ e₂)ᴴ) r s = (W * Wᴴ) (e₁ r) (e₁ s) := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e₂ fun j ↦ W (e₁ r) j * W (e₁ s) j
    rw [hmul, hW.1.2]; simp [Matrix.smul_apply, Matrix.one_apply, e₁.injective.eq_iff]
  · rw [← real_inner_self_eq_norm_sq, hinner j j, real_inner_self_eq_norm_sq,
      hW.2.norm_frameCol_sq]
  · rw [hinner j k]; exact hW.2.norm_inner_frameCol_of_ne (e₂.injective.ne hjk)

/-- Reindexing `Finset.univ.erase i` along `e : Fin n' ≃ Fin n` preserves filtered cardinality. -/
private lemma card_filter_erase_equiv {n n' : ℕ} (e : Fin n' ≃ Fin n) (i : Fin n')
    (P : Fin n → Prop) [DecidablePred P] :
    ((Finset.univ.erase i).filter fun j ↦ P (e j)).card =
      ((Finset.univ.erase (e i)).filter P).card := by
  refine Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1,
        Finset.mem_univ _⟩, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ e.injective h) fun k hk ↦ ?_
  have hke : k ≠ e i := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
  refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨fun h ↦ hke (by rw [← h, e.apply_symm_apply]), Finset.mem_univ _⟩, ?_⟩,
    e.apply_symm_apply k⟩
  simpa using (Finset.mem_filter.mp hk).2

/-- Reindexing rows and columns preserves `negOffDiagCount` and `posOffDiagCount`. -/
private lemma signCounts_submatrix_equiv {d d' n n' : ℕ} (W : Matrix (Fin d) (Fin n) ℝ)
    (e₁ : Fin d' ≃ Fin d) (e₂ : Fin n' ≃ Fin n) (i : Fin n') :
    negOffDiagCount (W.submatrix e₁ e₂) i = negOffDiagCount W (e₂ i) ∧
      posOffDiagCount (W.submatrix e₁ e₂) i = posOffDiagCount W (e₂ i) := by
  have hgram (j k : Fin n') :
      ((W.submatrix e₁ e₂)ᵀ * W.submatrix e₁ e₂) j k = (Wᵀ * W) (e₂ j) (e₂ k) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e₁ fun r ↦ W r (e₂ j) * W r (e₂ k)
  rw [negOffDiagCount_def, negOffDiagCount_def, posOffDiagCount_def, posOffDiagCount_def]
  simp_rw [hgram]
  exact ⟨card_filter_erase_equiv e₂ i (fun k ↦ (Wᵀ * W) (e₂ i) k < 0),
    card_filter_erase_equiv e₂ i (fun k ↦ 0 < (Wᵀ * W) (e₂ i) k)⟩

/-- Positive scalar rescaling of a real ETF scales `(A, b, μ)` by `c ^ 2`. -/
private lemma isETF_smul_pos {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A b μ c : ℝ}
    (hc : 0 < c) (hW : Matrix.IsETF W A b μ) :
    Matrix.IsETF (c • W) (c ^ 2 * A) (c ^ 2 * b) (c ^ 2 * μ) := by
  have hcol (j : Fin n) : Matrix.frameCol (c • W) j = c • Matrix.frameCol W j := by
    ext r; simp [Matrix.frameCol_apply]
  refine ⟨⟨mul_pos (pow_pos hc 2) hW.1.1, ?_⟩,
    ⟨mul_pos (pow_pos hc 2) hW.2.1, mul_nonneg (sq_nonneg c) hW.2.2.1,
      fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
  · calc (c • W) * (c • W)ᴴ = (c ^ 2) • (W * Wᴴ) := by
          rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, sq]
      _ = (c ^ 2 * A) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          rw [hW.1.2, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
  · rw [hcol j, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, hW.2.norm_frameCol_sq j]
  · rw [hcol j, hcol k, inner_smul_left, inner_smul_right, conj_trivial, norm_mul, norm_mul,
      Real.norm_of_nonneg hc.le, hW.2.norm_inner_frameCol_of_ne hjk]; ring

/-- No real `(2, 4)`-equiangular tight frame exists (real Gerzon bound `4 > 2 * 3 / 2`). -/
theorem not_isETF_two_four (W : Matrix (Fin 2) (Fin 4) ℝ) (A μ : ℝ) :
    ¬ Matrix.IsETF W A 1 μ := by
  intro hW
  have hsq := hW.coherence_sq_eq (by decide)
  simp only [Fintype.card_fin] at hsq
  have hμ2 : μ ^ 2 = 1 / 3 := by linarith
  let v : Fin 4 → Fin 3 → ℝ := fun i ↦ ![W 0 i ^ 2, W 1 i ^ 2, √2 * W 0 i * W 1 i]
  have hdot (i j : Fin 4) :
      v i ⬝ᵥ v j = ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 := by
    simp only [v, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.frameCol_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc W 0 i ^ 2 * W 0 j ^ 2 + W 1 i ^ 2 * W 1 j ^ 2 +
            √2 * W 0 i * W 1 i * (√2 * W 0 j * W 1 j)
        = W 0 i ^ 2 * W 0 j ^ 2 + W 1 i ^ 2 * W 1 j ^ 2 +
            (√2 * √2) * (W 0 i * W 1 i * W 0 j * W 1 j) := by ring
      _ = (W 0 j * W 0 i + W 1 j * W 1 i) ^ 2 := by rw [h2]; ring
  have hdiag (i : Fin 4) : v i ⬝ᵥ v i = 1 := by
    rw [hdot, real_inner_self_eq_norm_sq, hW.2.norm_frameCol_sq i]; norm_num
  have hoff {i j : Fin 4} (hij : i ≠ j) : v i ⬝ᵥ v j = 1 / 3 := by
    rw [hdot, ← sq_abs, ← Real.norm_eq_abs, hW.2.norm_inner_frameCol_of_ne hij, hμ2]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : (∑ i : Fin 4, c i • v i) ⬝ᵥ (∑ j : Fin 4, c j • v j) = 0 := by
      rw [hc, zero_dotProduct]
    simp only [Fin.sum_univ_four, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h0
    rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hoff (by decide : (0 : Fin 4) ≠ 1), hoff (by decide : (0 : Fin 4) ≠ 2),
      hoff (by decide : (0 : Fin 4) ≠ 3), hoff (by decide : (1 : Fin 4) ≠ 0),
      hoff (by decide : (1 : Fin 4) ≠ 2), hoff (by decide : (1 : Fin 4) ≠ 3),
      hoff (by decide : (2 : Fin 4) ≠ 0), hoff (by decide : (2 : Fin 4) ≠ 1),
      hoff (by decide : (2 : Fin 4) ≠ 3), hoff (by decide : (3 : Fin 4) ≠ 0),
      hoff (by decide : (3 : Fin 4) ≠ 1), hoff (by decide : (3 : Fin 4) ≠ 2)] at h0
    have hsum_sq : (2 / 3 : ℝ) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) +
        (1 / 3 : ℝ) * (c 0 + c 1 + c 2 + c 3) ^ 2 = 0 := by linarith
    have hall : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
      refine ⟨sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_,
        sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_⟩ <;>
        linarith [sq_nonneg (c 0 + c 1 + c 2 + c 3), sq_nonneg (c 0), sq_nonneg (c 1),
          sq_nonneg (c 2), sq_nonneg (c 3)]
    intro i; fin_cases i <;> simp [hall]
  have hfin := hli.fintype_card_le_finrank
  simp at hfin

end GerzonAndIntegralityHelpers

/-! ### Lemmens–Seidel Odd Integrality Theorem -/

section LemmensSeidel

/-- Any rank-deficient product `A * B` (`d < m`) of real matrices has zero determinant. -/
private lemma det_mul_eq_zero_of_card_lt {d m : ℕ} (hdm : d < m)
    (A : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    (A * B).det = 0 := by
  have hnot : ¬ LinearIndependent ℝ (fun j : Fin m ↦ fun r : Fin d ↦ B r j) := fun hli ↦ by
    have hfin := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hfin; omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨c, hc_sum, j₀, hcj₀⟩ := hnot
  have hBc : B *ᵥ c = 0 := by
    ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc_sum r
  have hABc : (A * B) *ᵥ c = 0 := by rw [← Matrix.mulVec_mulVec, hBc, Matrix.mulVec_zero]
  have hadj : ((A * B).adjugate * (A * B)) *ᵥ c = 0 := by
    rw [← Matrix.mulVec_mulVec, hABc, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have hj₀ := congrFun hadj j₀
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj₀
  exact (mul_eq_zero.mp hj₀).resolve_right hcj₀

/-- Any rational root `q : ℚ` of `q ^ 2 + m * q = k` (`m, k : ℤ`) is an integer. -/
private lemma int_of_rat_monic_quad {q : ℚ} (m k : ℤ)
    (hq : q ^ 2 + (m : ℚ) * q = (k : ℚ)) : ∃ z : ℤ, (z : ℚ) = q := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hclear_q : (q.num : ℚ) ^ 2 + (m : ℚ) * q.num * q.den = (k : ℚ) * (q.den : ℚ) ^ 2 := by
    rw [hq_eq] at hq; field_simp [hden_ne] at hq; linarith
  have hclear : q.num ^ 2 + m * q.num * (q.den : ℤ) = k * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hclear_q
  have hdvd_int : (q.den : ℤ) ∣ q.num ^ 2 := ⟨k * q.den - m * q.num, by linarith⟩
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 2 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_int
    rwa [Int.natAbs_natCast, Int.natAbs_pow] at h1
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.pow_left 2).symm
  have hden1 : q.den = 1 :=
    Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  exact ⟨q.num, (div_one (q.num : ℚ)).symm.trans (by rw [← Nat.cast_one, ← hden1, ← hq_eq])⟩

/-- Single-ETF Lemmens–Seidel odd integrality: for any real `(d, n)`-ETF `W` with `1 < d`,
`d + 1 < n`, and `n ≠ 2 * d`, `1 / μ` is an odd integer `≥ 3`. -/
private lemma inv_coherence_odd_int_single {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hd : 1 < d) (hdn : d + 1 < n) (hn2d : n ≠ 2 * d) (hW : Matrix.IsETF W A 1 μ) :
    ∃ a_int : ℤ, Odd a_int ∧ 3 ≤ a_int ∧ (a_int : ℝ) = 1 / μ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd0 : (0 : ℝ) < d := by positivity
  have hnd_pos : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) + 1 < n := by exact_mod_cast hdn
    linarith
  have hμ : 0 < μ := hW.2.coherence_pos_of_card_lt (by simp; omega)
  have hA : A = (n : ℝ) / d := by
    have htr := hW.card_mul_bound_eq_card_mul_sq_norm
    simp only [Fintype.card_fin, mul_one] at htr
    exact eq_div_of_mul_eq hd0.ne' (by linarith)
  have hsq := hW.coherence_sq_eq (by simp; omega)
  simp only [Fintype.card_fin, one_pow, one_mul] at hsq
  let Z_S : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i = j then 0 else if 0 < (Wᵀ * W) i j then 1 else -1
  have hZ_off {i j : Fin n} (hij : i ≠ j) : Z_S i j = 1 ∨ Z_S i j = -1 := by
    simp only [Z_S, Matrix.of_apply]
    split_ifs with h1 h2 <;> [exact absurd h1 hij; exact Or.inl rfl; exact Or.inr rfl]
  let φR := (Int.castRingHom ℝ).mapMatrix (m := Fin n)
  have hgram_Z : Wᵀ * W = 1 + μ • φR Z_S := by
    ext i j
    simp only [φR, Z_S, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast, smul_eq_mul]
    split_ifs with hij hpos
    · subst hij; rw [gram_entry, real_inner_self_eq_norm_sq, hW.2.norm_frameCol_sq i]; ring
    · have habs : |(Wᵀ * W) i j| = μ := by
        rw [gram_entry, ← Real.norm_eq_abs, hW.2.norm_inner_frameCol_of_ne hij]
      norm_num; rcases (abs_eq hμ.le).mp habs with h | h <;> linarith
    · have habs : |(Wᵀ * W) i j| = μ := by
        rw [gram_entry, ← Real.norm_eq_abs, hW.2.norm_inner_frameCol_of_ne hij]
      norm_num; rcases (abs_eq hμ.le).mp habs with h | h <;> linarith
  have hGsq : (Wᵀ * W) * (Wᵀ * W) = A • (Wᵀ * W) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.1.gram_mul_self
  have hmat_sq : (1 + μ • φR Z_S) * (1 + μ • φR Z_S) =
      1 + (2 * μ) • φR Z_S + (μ ^ 2) • φR (Z_S * Z_S) := by
    rw [map_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, smul_add, smul_smul, ← sq, ← add_assoc]
    congr 1; rw [add_assoc]; congr 1; rw [← add_smul]; ring_nf
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hent01 := congrFun (congrFun hGsq i₀) i₁
  rw [hgram_Z, hmat_sq] at hent01
  simp only [φR, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, eq_intCast, smul_eq_mul, hi01, ↓reduceIte, zero_add] at hent01
  let m : ℤ := Z_S i₀ i₁ * (Z_S * Z_S) i₀ i₁
  have hZ01_sq : (Z_S i₀ i₁ : ℝ) ^ 2 = 1 := by rcases hZ_off hi01 with h | h <;> simp [h]
  have hm_eq : (m : ℝ) = ((n : ℝ) / d - 2) * (1 / μ) := by
    have hmul : μ ^ 2 * (m : ℝ) = μ * ((n : ℝ) / d - 2) := by
      simp only [m, Int.cast_mul]; rw [hA] at hent01
      calc μ ^ 2 * ((Z_S i₀ i₁ : ℝ) * ((Z_S * Z_S) i₀ i₁ : ℝ))
          = (Z_S i₀ i₁ : ℝ) * (μ ^ 2 * ((Z_S * Z_S) i₀ i₁ : ℝ)) := by ring
        _ = (Z_S i₀ i₁ : ℝ) * (((n : ℝ) / d - 2) * μ * (Z_S i₀ i₁ : ℝ)) := by congr 1; linarith
        _ = (Z_S i₀ i₁ : ℝ) ^ 2 * (μ * ((n : ℝ) / d - 2)) := by ring
        _ = μ * ((n : ℝ) / d - 2) := by rw [hZ01_sq, one_mul]
    apply mul_left_cancel₀ (pow_pos hμ 2).ne'
    rw [hmul]; field_simp [hμ.ne']
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    rw [hm0, Int.cast_zero] at hm_eq
    have hdiv : (n : ℝ) / d - 2 = 0 :=
      (mul_eq_zero.mp hm_eq.symm).resolve_right (one_div_ne_zero hμ.ne')
    have hnd_eq : (n : ℝ) = 2 * (d : ℝ) := by
      rw [sub_eq_zero, div_eq_iff hd0.ne'] at hdiv; linarith
    exact hn2d (by exact_mod_cast hnd_eq)
  set a : ℝ := 1 / μ
  have ha_sq : a ^ 2 = (d : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - d) := by
    simp only [a, _root_.one_div_pow, hsq, one_div_div]
  have hquad_real : a ^ 2 + (m : ℝ) * a = (n : ℝ) - 1 := by
    rw [hm_eq]
    calc a ^ 2 + ((n : ℝ) / d - 2) * a * a
        = (((n : ℝ) - d) / d) * a ^ 2 := by field_simp [hd0.ne']; ring
      _ = (((n : ℝ) - d) / d) * ((d : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - d)) := by rw [ha_sq]
      _ = (n : ℝ) - 1 := by field_simp [hd0.ne', hnd_pos.ne']
  let q : ℚ := ((n : ℚ) - 1 - (d : ℚ) * ((n : ℚ) - 1) / ((n : ℚ) - d)) / (m : ℚ)
  have hq_cast : (q : ℝ) = a := by
    have hm_r : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
    simp only [q]; push_cast; rw [← ha_sq]
    apply mul_right_cancel₀ hm_r; rw [div_mul_cancel₀ _ hm_r]; linarith
  have hq_quad : q ^ 2 + (m : ℚ) * q = (((n : ℤ) - 1 : ℤ) : ℚ) := by
    apply Rat.cast_injective (α := ℝ); push_cast; rwa [hq_cast]
  obtain ⟨a_int, ha_int_q⟩ := int_of_rat_monic_quad m ((n : ℤ) - 1) hq_quad
  have ha_int : (a_int : ℝ) = 1 / μ := by
    simpa [hq_cast, a] using congrArg (Rat.cast (K := ℝ)) ha_int_q
  have ha_gt_one : 1 < a_int := by
    have ha2_gt : 1 < a ^ 2 := by
      rw [ha_sq, lt_div_iff₀ hnd_pos]
      have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      nlinarith
    have ha_gt : 1 < (a_int : ℝ) := by rw [ha_int]; nlinarith [show 0 < a by positivity]
    exact_mod_cast ha_gt
  have ha_odd : Odd a_int := by
    by_contra hnot_odd
    obtain ⟨t_even, ha_even⟩ := Int.not_odd_iff_even.mp hnot_odd
    let m₀ : ℕ := d / 2 + 1
    have hdm0 : d < 2 * m₀ := by omega
    have hm0n : 2 * m₀ ≤ n := by omega
    let ι : Fin (2 * m₀) → Fin n := Fin.castLE hm0n
    have hι_inj : Function.Injective ι := Fin.castLE_injective hm0n
    let M₀ : Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) ℤ :=
      (Z_S + a_int • (1 : Matrix (Fin n) (Fin n) ℤ)).submatrix ι ι
    let W₀ : Matrix (Fin d) (Fin (2 * m₀)) ℝ := W.submatrix id ι
    have hM₀_real : (Int.castRingHom ℝ).mapMatrix M₀ = ((1 / μ) • W₀ᵀ) * W₀ := by
      ext r s
      have hgs := congrFun (congrFun hgram_Z (ι r)) (ι s)
      have hWW₀ : (W₀ᵀ * W₀) r s = (Wᵀ * W) (ι r) (ι s) := by simp [W₀, Matrix.mul_apply]
      simp only [φR, M₀, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, eq_intCast, Int.cast_add,
        Int.cast_mul, smul_eq_mul, Matrix.smul_mul] at hgs ⊢
      rw [hWW₀, hgs, ha_int]; split_ifs <;> norm_num <;> field_simp [hμ.ne']; ring
    have hdet_int : M₀.det = 0 := by
      have hmap := RingHom.map_det (Int.castRingHom ℝ) M₀
      rw [hM₀_real, det_mul_eq_zero_of_card_lt hdm0 ((1 / μ) • W₀ᵀ) W₀] at hmap
      simpa using hmap
    let M₂ : Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) (ZMod 2) :=
      (Int.castRingHom (ZMod 2)).mapMatrix M₀
    have hM₂_det0 : M₂.det = 0 := by
      rw [← RingHom.map_det (Int.castRingHom (ZMod 2)) M₀, hdet_int, map_zero]
    have h2_zero : (2 : ZMod 2) = 0 := by decide
    have hM₂_entry (r s : Fin (2 * m₀)) : M₂ r s = if r = s then 0 else 1 := by
      simp only [M₂, M₀, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hι_inj.eq_iff, eq_intCast,
        smul_eq_mul, Int.cast_add, Int.cast_mul]
      split_ifs with hrs
      · subst hrs
        have hZrr : Z_S (ι r) (ι r) = 0 := by simp [Z_S]
        rw [hZrr, ha_even]; push_cast
        have htwo : (t_even : ZMod 2) + (t_even : ZMod 2) = 2 * (t_even : ZMod 2) := by ring
        rw [zero_add, mul_one, htwo, h2_zero, zero_mul]
      · simp only [Int.cast_zero, mul_zero, add_zero]
        rcases hZ_off (hι_inj.ne hrs) with h | h <;> [simp [h]; (rw [h]; decide)]
    have hM₂_sq : M₂ * M₂ = 1 := by
      ext r s
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp_rw [hM₂_entry]
      split_ifs with hrs
      · subst hrs
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        simp only [↓reduceIte, zero_mul, zero_add]
        have h1 : ∑ x ∈ Finset.univ.erase r,
            (if r = x then (0 : ZMod 2) else 1) * (if x = r then 0 else 1) =
            ∑ _x ∈ Finset.univ.erase r, (1 : ZMod 2) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hxr : x ≠ r := (Finset.mem_erase.mp hx).1; simp [hxr, hxr.symm]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          show 2 * m₀ - 1 = 2 * (m₀ - 1) + 1 by omega]
        push_cast; rw [h2_zero, zero_mul, zero_add]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase (Finset.univ.erase r) _
            (Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩)]
        simp only [↓reduceIte, zero_mul, mul_zero, zero_add]
        have h1 : ∑ x ∈ (Finset.univ.erase r).erase s,
            (if r = x then (0 : ZMod 2) else 1) * (if x = s then 0 else 1) =
            ∑ _x ∈ (Finset.univ.erase r).erase s, (1 : ZMod 2) :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
            have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            simp [hxr.symm, hxs]
        rw [h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, show 2 * m₀ - 1 - 1 = 2 * (m₀ - 1) by omega]
        push_cast; rw [h2_zero, zero_mul]
    have hdet1 : (1 : ZMod 2) = 0 := by
      calc (1 : ZMod 2) = (1 : Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) (ZMod 2)).det :=
            Matrix.det_one.symm
        _ = (M₂ * M₂).det := by rw [hM₂_sq]
        _ = M₂.det * M₂.det := Matrix.det_mul M₂ M₂
        _ = 0 := by rw [hM₂_det0, mul_zero]
    exact absurd hdet1 (by decide)
  exact ⟨a_int, ha_odd, by rcases ha_odd with ⟨t, rfl⟩; omega, ha_int⟩

/-- **Lemmens–Seidel odd integrality theorem**: for any real `(d, n)`-ETF `W` with `1 < d`,
`d + 1 < n`, and `n ≠ 2 * d`, both `1 / μ` and the Naimark-complement reciprocal coherence
`√((n - d)(n - 1) / d)` are odd integers `≥ 3`. -/
theorem inv_coherence_odd_int_of_isETF {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hd : 1 < d) (hdn : d + 1 < n) (hn2d : n ≠ 2 * d) (hW : Matrix.IsETF W A 1 μ) :
    ∃ a_int b_int : ℤ, Odd a_int ∧ Odd b_int ∧ 3 ≤ a_int ∧ 3 ≤ b_int ∧
      (a_int : ℝ) = 1 / μ ∧
      (b_int : ℝ) = √(((n : ℝ) - d) * ((n : ℝ) - 1) / d) := by
  obtain ⟨a_int, ha_odd, ha_ge3, ha_eq⟩ := inv_coherence_odd_int_single hd hdn hn2d hW
  have hcard_lt : Fintype.card (Fin d) < Fintype.card (Fin n) := by simp; omega
  obtain ⟨Ψ₀, _, hΨ₀⟩ := hW.exists_isNaimarkComplement hcard_lt
  let e_row : Fin (n - d) ≃ Fin (Fintype.card (Fin n) - Fintype.card (Fin d)) :=
    finCongr (by simp)
  let Ψ₁ : Matrix (Fin (n - d)) (Fin n) ℝ := Ψ₀.submatrix e_row (Equiv.refl (Fin n))
  have hΨ₁ : Matrix.IsETF Ψ₁ A (A - 1) μ := isETF_submatrix_equiv hΨ₀ e_row (Equiv.refl _)
  have hAb_pos : 0 < A - 1 := hΨ₁.2.sq_norm_pos
  have hc_pos : 0 < 1 / √(A - 1) := by positivity
  have hc_sq : (1 / √(A - 1)) ^ 2 = 1 / (A - 1) := by
    rw [_root_.one_div_pow, Real.sq_sqrt hAb_pos.le]
  have hΨ' : Matrix.IsETF ((1 / √(A - 1)) • Ψ₁) (A / (A - 1)) 1 (μ / (A - 1)) := by
    convert isETF_smul_pos hc_pos hΨ₁ using 1 <;> (rw [hc_sq]; field_simp [hAb_pos.ne'])
  obtain ⟨b_int, hb_odd, hb_ge3, hb_eq⟩ :=
    inv_coherence_odd_int_single (by omega) (by omega) (by omega) hΨ'
  have hdiv := (hΨ'.div_coherence_eq_sqrt (by simp; omega)).2
  simp only [Fintype.card_fin] at hdiv
  rw [Nat.cast_sub (by omega : d ≤ n), show (n : ℝ) - ((n : ℝ) - d) = d by ring] at hdiv
  exact ⟨a_int, b_int, ha_odd, hb_odd, ha_ge3, hb_ge3, ha_eq, hb_eq.trans hdiv⟩

end LemmensSeidel

/-! ### Lower-Bound Saturation (Theorem 16) and Main ETF Theorem (Theorem 9) -/

section MainETFTheorems

/-- Lower-bounds `topKSum m (relu ∘ v)` when at least `m` coordinates of `v` equal `μ ≥ 0`. -/
private lemma mul_le_topKSum_relu_of_card_filter {n m : ℕ} {i : Fin n} (v : Fin n → ℝ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hcard : m ≤ ((Finset.univ.erase i).filter fun j ↦ v j = μ).card) :
    (m : ℝ) * μ ≤ topKSum m (fun j : {j : Fin n // j ≠ i} ↦ Real.relu (v j.1)) := by
  let Q : Finset {j : Fin n // j ≠ i} := Finset.univ.filter fun j ↦ v j.1 = μ
  have hQ_card : Q.card = ((Finset.univ.erase i).filter fun j ↦ v j = μ).card :=
    Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩)
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (hQ_card ▸ hcard)
  have heq : ∑ j ∈ S, Real.relu (v j.1) = (m : ℝ) * μ := by
    have hc : ∀ j ∈ S, Real.relu (v j.1) = μ := fun j hj ↦ by
      rw [(Finset.mem_filter.mp (hS_sub hj)).2, Real.relu_of_nonneg hμ]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hS_card, nsmul_eq_mul]
  rw [← heq]
  exact sum_le_topKSum_of_card_le (fun _ ↦ Real.relu_nonneg _) hS_card.le

/-- If row `i` of `Wᵀ * W` has at least `kDiagDom W / 2 + 1` negative and at least
`kDiagDom W / 2 + 1` positive off-diagonal entries, then `kSuperpos W ≤ kDiagDom W / 2`. -/
private lemma kSuperpos_le_div_two_of_row {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hn : 1 < n) (hW : Matrix.IsETF W A 1 μ) (hμ : 0 < μ) {i : Fin n}
    (hneg : kDiagDom W / 2 + 1 ≤ negOffDiagCount W i)
    (hpos : kDiagDom W / 2 + 1 ≤ posOffDiagCount W i) :
    kSuperpos W ≤ kDiagDom W / 2 := by
  by_contra hlt
  set k₀ := kDiagDom W / 2 + 1
  have hk₀_le_sup : k₀ ≤ kSuperpos W := Nat.succ_le_of_lt (not_le.mp hlt)
  have htop := (le_kSuperpos_iff_topKSum (by omega : 1 ≤ k₀)
    (hk₀_le_sup.trans (kSuperpos_le W))).mp hk₀_le_sup i
  rw [hW.2.norm_frameCol_sq i] at htop
  have hp_eq : ((Finset.univ.erase i).filter fun j ↦ ⟪Matrix.frameCol W i,
      Matrix.frameCol W j⟫_ℝ = μ) = (Finset.univ.erase i).filter fun j ↦ 0 < (Wᵀ * W) i j := by
    refine Finset.filter_congr fun j hj ↦ ?_
    have habs := hW.2.norm_inner_frameCol_of_ne (Finset.ne_of_mem_erase hj).symm
    rw [Real.norm_eq_abs] at habs; rw [gram_entry]
    rcases (abs_eq hμ.le).mp habs with h | h <;> (rw [h]; constructor <;> intro h' <;> linarith)
  have hn_eq : ((Finset.univ.erase i).filter fun j ↦ -⟪Matrix.frameCol W i,
      Matrix.frameCol W j⟫_ℝ = μ) = (Finset.univ.erase i).filter fun j ↦ (Wᵀ * W) i j < 0 := by
    refine Finset.filter_congr fun j hj ↦ ?_
    have habs := hW.2.norm_inner_frameCol_of_ne (Finset.ne_of_mem_erase hj).symm
    rw [Real.norm_eq_abs] at habs; rw [gram_entry]
    rcases (abs_eq hμ.le).mp habs with h | h <;> (rw [h]; constructor <;> intro h' <;> linarith)
  have hsum₁ := mul_le_topKSum_relu_of_card_filter (m := k₀)
    (fun j ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ) hμ.le
    (by rw [hp_eq, ← posOffDiagCount_def]; exact hpos)
  have hsum₂ := mul_le_topKSum_relu_of_card_filter (m := k₀ - 1)
    (fun j ↦ -⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ) hμ.le
    (by rw [hn_eq, ← negOffDiagCount_def]; omega)
  have hk' := kDiagDom_eq_ceil_inv_of_isETF hn hW hμ
  have hcnt_ge : kDiagDom W ≤ k₀ + (k₀ - 1) := by omega
  have hprod_ge : 1 ≤ ((k₀ : ℝ) + ((k₀ - 1 : ℕ) : ℝ)) * μ := by
    calc (1 : ℝ) ≤ (⌈1 / μ⌉₊ : ℝ) * μ := (div_le_iff₀ hμ).mp (Nat.le_ceil (1 / μ))
      _ = (kDiagDom W : ℝ) * μ := by rw [hk']
      _ ≤ ((k₀ + (k₀ - 1) : ℕ) : ℝ) * μ := by gcongr
      _ = ((k₀ : ℝ) + ((k₀ - 1 : ℕ) : ℝ)) * μ := by push_cast; ring
  linarith

/-- Whenever `d + 1 < n` and `(kDiagDom W / 2 : ℝ) ≤ C`, Proposition 13 produces a row `i`
forcing `kSuperpos W ≤ kDiagDom W / 2`. -/
private lemma kSuperpos_le_div_two_of_le_C {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hdn : d + 1 < n) (hW : Matrix.IsETF W A 1 μ)
    (hleC : ((kDiagDom W / 2 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * ((n : ℝ) / 2 - 2 - |(n : ℝ) / d - 2| / (2 * μ))) :
    kSuperpos W ≤ kDiagDom W / 2 := by
  have hμ : 0 < μ := hW.2.coherence_pos_of_card_lt (by simp; omega)
  set C : ℝ := (1 / 2 : ℝ) * ((n : ℝ) / 2 - 2 - |(n : ℝ) / d - 2| / (2 * μ))
  have hlt_card : ((Finset.univ : Finset (Fin n)).filter fun i ↦
      (min (negOffDiagCount W i) (posOffDiagCount W i) : ℝ) ≤ C).card <
      (Finset.univ : Finset (Fin n)).card := by
    have hle1 : ((Finset.univ : Finset (Fin n)).filter fun i ↦
        (min (negOffDiagCount W i) (posOffDiagCount W i) : ℝ) ≤ C).card ≤ 1 :=
      prop_ETFevensp hdn hW
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
  have hlt_nat : kDiagDom W / 2 < min (negOffDiagCount W i) (posOffDiagCount W i) := by
    have hlt_r : ((kDiagDom W / 2 : ℕ) : ℝ) <
        ((min (negOffDiagCount W i) (posOffDiagCount W i) : ℕ) : ℝ) := by
      rw [Nat.cast_min]; exact hleC.trans_lt hi
    exact_mod_cast hlt_r
  obtain ⟨hlt_s, hlt_p⟩ := Nat.lt_min.mp hlt_nat
  exact kSuperpos_le_div_two_of_row (by omega) hW hμ (i := i) (by omega) (by omega)

/-- For every real `(d, n)`-ETF `W` with `d + 1 < n`, the worst-case superposition threshold
saturates the factor-of-two lower bound: `kDiagDom W / 2 = kSuperpos W`. -/
theorem thm_lowersat {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hdn : d + 1 < n) (hW : Matrix.IsETF W A 1 μ) :
    kDiagDom W / 2 = kSuperpos W := by
  refine le_antisymm (kDiagDom_div_two_le_kSuperpos_and_le W).1 ?_
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hzero : Matrix.frameCol W ⟨0, by omega⟩ = 0 := Subsingleton.elim _ _
    have hsq := hW.2.norm_frameCol_sq ⟨0, by omega⟩
    rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq; norm_num at hsq
  have hμ : 0 < μ := hW.2.coherence_pos_of_card_lt (by simp; omega)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd_gt1
  · subst hd1
    have : Nonempty (Fin 1) := ⟨0⟩
    have hsq := hW.coherence_sq_eq (by simp; omega)
    simp only [Fintype.card_fin, Nat.cast_one, one_pow, one_mul] at hsq
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) < n := by exact_mod_cast hdn
      linarith
    rw [div_self hn1_pos.ne'] at hsq
    have hμ1 : μ = 1 := by nlinarith
    have hk'1 : kDiagDom W = 1 := by
      rw [kDiagDom_eq_ceil_inv_of_isETF (by omega) hW hμ, hμ1]; norm_num
    rw [hk'1]; change kSuperpos W ≤ 0
    by_contra hpos_k
    have hk1_le : 1 ≤ kSuperpos W := Nat.lt_of_not_ge hpos_k
    have htop := (le_kSuperpos_iff_topKSum le_rfl (by omega : 1 ≤ n)).mp hk1_le
    let c0 : Fin n := ⟨0, by omega⟩
    let c1 : Fin n := ⟨1, by omega⟩
    let c2 : Fin n := ⟨2, by omega⟩
    have hunit_col (r : Fin n) : W 0 r = 1 ∨ W 0 r = -1 := by
      have hnsq := hW.2.norm_frameCol_sq r
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one] at hnsq
      simp only [RCLike.inner_apply, conj_trivial, Matrix.frameCol_apply] at hnsq
      exact sq_eq_one_iff.mp (by linarith)
    have hpig : ∃ i j : Fin n, i ≠ j ∧ W 0 i = W 0 j := by
      rcases hunit_col c0 with h0 | h0 <;> rcases hunit_col c1 with h1 | h1 <;>
        rcases hunit_col c2 with h2 | h2 <;>
        first
        | exact ⟨c0, c1, by simp [c0, c1, Fin.ext_iff], by linarith⟩
        | exact ⟨c0, c2, by simp [c0, c2, Fin.ext_iff], by linarith⟩
        | exact ⟨c1, c2, by simp [c1, c2, Fin.ext_iff], by linarith⟩
    obtain ⟨i, j, hij, heq_ij⟩ := hpig
    have hinner1 : ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.frameCol_apply, ← heq_ij]
      rcases hunit_col i with h | h <;> (rw [h]; ring)
    have hge1 : (1 : ℝ) ≤ topKSum 1 (fun k : {k : Fin n // k ≠ i} ↦
        Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W k.1⟫_ℝ) := by
      have hle := sum_le_topKSum_of_card_le (k := 1)
        (v := fun k : {k : Fin n // k ≠ i} ↦
          Real.relu ⟪Matrix.frameCol W i, Matrix.frameCol W k.1⟫_ℝ)
        (fun _ ↦ Real.relu_nonneg _) (S := {⟨j, hij.symm⟩}) (by simp)
      simpa [hinner1, Real.relu_of_nonneg zero_le_one] using hle
    have hlt1 := htop i
    rw [hW.2.norm_frameCol_sq i, show 1 - 1 = 0 from rfl, topKSum_zero, add_zero] at hlt1
    linarith
  · by_cases hn2d : n = 2 * d
    · have hdiv := (hW.div_coherence_eq_sqrt (by simp; omega)).2
      simp only [Fintype.card_fin] at hdiv
      have hd0 : (0 : ℝ) < d := by positivity
      have hinv : 1 / μ = √(2 * (d : ℝ) - 1) := by
        rw [hdiv, hn2d]; push_cast; congr 1
        rw [show 2 * (d : ℝ) - d = d by ring, mul_div_cancel_left₀ _ hd0.ne']
      have hk'_eq : kDiagDom W = ⌈√(2 * (d : ℝ) - 1)⌉₊ := by
        rw [kDiagDom_eq_ceil_inv_of_isETF (by omega) hW hμ, hinv]
      have hC_eq : (1 / 2 : ℝ) * ((n : ℝ) / 2 - 2 - |(n : ℝ) / d - 2| / (2 * μ)) =
          ((d : ℝ) - 2) / 2 := by
        rw [hn2d]; push_cast
        have hnd2 : 2 * (d : ℝ) / d - 2 = 0 := by field_simp [hd0.ne']; ring
        rw [hnd2, abs_zero, zero_div]; ring
      have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d := by omega
      rcases hd_cases with rfl | rfl | rfl | hd5
      · exfalso
        exact not_isETF_two_four (W.submatrix (Equiv.refl (Fin 2)) (finCongr hn2d.symm))
          A μ (isETF_submatrix_equiv hW _ _)
      · let e₆ : Fin 6 ≃ Fin n := finCongr hn2d.symm
        obtain ⟨i₆, hi₆⟩ := cor_numpm2 (isETF_submatrix_equiv hW (Equiv.refl (Fin 3)) e₆)
        obtain ⟨hsn, hsp⟩ := signCounts_submatrix_equiv W (Equiv.refl (Fin 3)) e₆ i₆
        rw [hsn, hsp] at hi₆
        obtain ⟨hi_s, hi_p⟩ := le_min_iff.mp hi₆
        have hk'3 : kDiagDom W = 3 := by
          rw [hk'_eq]; push_cast
          have h1 : 2 < ⌈√(2 * (3 : ℝ) - 1)⌉₊ :=
            Nat.lt_ceil.mpr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
          have h2 : ⌈√(2 * (3 : ℝ) - 1)⌉₊ ≤ 3 :=
            Nat.ceil_le.mpr (by rw [Real.sqrt_le_iff]; norm_num)
          omega
        exact kSuperpos_le_div_two_of_row (by omega) hW hμ (i := e₆ i₆)
          (by rw [hk'3]; omega) (by rw [hk'3]; omega)
      · refine kSuperpos_le_div_two_of_le_C hdn hW ?_
        rw [hC_eq, hk'_eq]
        have hle3 : ⌈√(2 * (4 : ℝ) - 1)⌉₊ ≤ 3 :=
          Nat.ceil_le.mpr (by rw [Real.sqrt_le_iff]; norm_num)
        have hdiv_le : ⌈√(2 * (4 : ℝ) - 1)⌉₊ / 2 ≤ 1 := by omega
        have hcast : ((⌈√(2 * (4 : ℝ) - 1)⌉₊ / 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hdiv_le
        linarith
      · refine kSuperpos_le_div_two_of_le_C hdn hW ?_
        rw [hC_eq, hk'_eq]
        have hsqrt_le : √(2 * (d : ℝ) - 1) ≤ ((d - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat, Real.sqrt_le_iff]
          have hd5_r : (5 : ℝ) ≤ d := by exact_mod_cast hd5
          have hprod : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 5) :=
            mul_nonneg (by linarith) (by linarith)
          exact ⟨by linarith, by nlinarith⟩
        have hdiv_le : ⌈√(2 * (d : ℝ) - 1)⌉₊ / 2 ≤ (d - 2) / 2 :=
          Nat.div_le_div_right (Nat.ceil_le.mpr hsqrt_le)
        have hcast1 : ((⌈√(2 * (d : ℝ) - 1)⌉₊ / 2 : ℕ) : ℝ) ≤ (((d - 2) / 2 : ℕ) : ℝ) := by
          exact_mod_cast hdiv_le
        have hcast2 : (2 : ℝ) * (((d - 2) / 2 : ℕ) : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_le (d - 2) 2
        rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat] at hcast2
        linarith
    · obtain ⟨a_int, b_int, ha_odd, _, ha_ge3, hb_ge3, ha_eq, hb_eq⟩ :=
        inv_coherence_odd_int_of_isETF hd_gt1 hdn hn2d hW
      refine kSuperpos_le_div_two_of_le_C hdn hW ?_
      have ha3 : (3 : ℝ) ≤ (a_int : ℝ) := by exact_mod_cast ha_ge3
      have hb3 : (3 : ℝ) ≤ (b_int : ℝ) := by exact_mod_cast hb_ge3
      have hd0 : (0 : ℝ) < d := by positivity
      have hnd_pos : (0 : ℝ) < (n : ℝ) - d := by
        have : (d : ℝ) + 1 < n := by exact_mod_cast hdn
        linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
        linarith
      have ha_sqrt : (a_int : ℝ) = √((d : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - d)) := by
        have hdiv := (hW.div_coherence_eq_sqrt (by simp; omega)).2
        simp only [Fintype.card_fin] at hdiv; rw [ha_eq, hdiv]
      have hab : (a_int : ℝ) * (b_int : ℝ) = (n : ℝ) - 1 := by
        have hsq_ab : ((a_int : ℝ) * (b_int : ℝ)) ^ 2 = ((n : ℝ) - 1) ^ 2 := by
          rw [mul_pow, ha_sqrt, hb_eq, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          field_simp [hd0.ne', hnd_pos.ne']
        exact (sq_eq_sq₀ (by positivity) hn1_pos.le).mp hsq_ab
      have hba : ((n : ℝ) / d - 2) / μ = (b_int : ℝ) - (a_int : ℝ) := by
        have hdiv_ba : ((b_int : ℝ) / (a_int : ℝ)) ^ 2 = (((n : ℝ) - d) / d) ^ 2 := by
          rw [div_pow, ha_sqrt, hb_eq, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          field_simp [hd0.ne', hnd_pos.ne', hn1_pos.ne']
        have hba_div : (b_int : ℝ) / (a_int : ℝ) = ((n : ℝ) - d) / d :=
          (sq_eq_sq₀ (by positivity) (by positivity)).mp hdiv_ba
        have ha_ne : (a_int : ℝ) ≠ 0 := by linarith
        calc ((n : ℝ) / d - 2) / μ = ((n : ℝ) / d - 2) * (a_int : ℝ) := by
              rw [div_eq_mul_one_div, ← ha_eq]
          _ = (((n : ℝ) - d) / d - 1) * (a_int : ℝ) := by congr 1; field_simp [hd0.ne']; ring
          _ = ((b_int : ℝ) / (a_int : ℝ) - 1) * (a_int : ℝ) := by rw [hba_div]
          _ = (b_int : ℝ) - (a_int : ℝ) := by field_simp [ha_ne]
      have habs_term : |(n : ℝ) / d - 2| / (2 * μ) = |(b_int : ℝ) - (a_int : ℝ)| / 2 := by
        rw [mul_comm 2 μ, ← div_div, ← abs_of_pos hμ, ← abs_div, hba]
      obtain ⟨m_odd, hm_odd⟩ := ha_odd
      let m_nat : ℕ := m_odd.toNat
      have ha_nat : ((2 * m_nat + 1 : ℕ) : ℝ) = (a_int : ℝ) := by
        have hz : ((2 * m_nat + 1 : ℕ) : ℤ) = a_int := by omega
        exact_mod_cast hz
      have hk'_val : kDiagDom W = 2 * m_nat + 1 := by
        rw [kDiagDom_eq_ceil_inv_of_isETF (by omega) hW hμ, ← ha_eq, ← ha_nat, Nat.ceil_natCast]
      have hk'_div : ((kDiagDom W / 2 : ℕ) : ℝ) = ((a_int : ℝ) - 1) / 2 := by
        rw [hk'_val, show (2 * m_nat + 1) / 2 = m_nat by omega]
        push_cast at ha_nat; linarith
      have hineq_ab : 2 * (a_int : ℝ) + |(b_int : ℝ) - (a_int : ℝ)| ≤
          (a_int : ℝ) * (b_int : ℝ) - 1 := by
        rcases le_or_gt (a_int : ℝ) (b_int : ℝ) with hab_le | hab_gt
        · rw [abs_of_nonneg (sub_nonneg.mpr hab_le)]; nlinarith
        · rw [abs_of_neg (sub_neg.mpr hab_gt)]; nlinarith
      rw [hk'_div, habs_term]; linarith

/-- **Main ETF superposition theorem**: for every real `(d, n)`-ETF `W` with `d + 1 < n`,
`kSuperpos W = kDiagDom W / 2` and `kDiagDom W = ⌈√(d(n - 1) / (n - d))⌉₊`. -/
theorem thm_mainETF {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hdn : d + 1 < n) (hW : Matrix.IsETF W A 1 μ) :
    kSuperpos W = kDiagDom W / 2 ∧
      kDiagDom W = ⌈√((d : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - d))⌉₊ := by
  refine ⟨(thm_lowersat hdn hW).symm, ?_⟩
  obtain ⟨hμ, hdiv⟩ := hW.div_coherence_eq_sqrt (by simp; omega)
  simp only [Fintype.card_fin] at hdiv
  rw [kDiagDom_eq_ceil_inv_of_isETF (by omega) hW hμ, hdiv]

end MainETFTheorems

/-! ### Concrete `(3, 6)` Icosahedral ETF Witness -/

section IcosahedralWitness

/-- Unit-norm real `(3, 6)` icosahedral equiangular tight frame with columns
`(1 / √(2 + φ))` times `(0, 1, φ)`, `(0, 1, -φ)`, `(1, φ, 0)`, `(1, -φ, 0)`, `(φ, 0, 1)`,
`(-φ, 0, 1)`, where `φ = (1 + √5) / 2`. -/
noncomputable def icosahedralETF : Matrix (Fin 3) (Fin 6) ℝ :=
  let φ : ℝ := (1 + √5) / 2
  (1 / √(2 + φ)) • !![0, 0, 1, 1, φ, -φ;
                      1, 1, φ, -φ, 0, 0;
                      φ, -φ, 0, 0, 1, 1]

/-- Definitional unfolding of `icosahedralETF`. -/
theorem icosahedralETF_def :
    icosahedralETF =
      let φ : ℝ := (1 + √5) / 2
      (1 / √(2 + φ)) • !![0, 0, 1, 1, φ, -φ;
                          1, 1, φ, -φ, 0, 0;
                          φ, -φ, 0, 0, 1, 1] := by rfl

/-- `icosahedralETF` is a unit-norm `(3, 6)`-ETF with frame bound `2` and coherence `1 / √5`. -/
theorem isETF_icosahedralETF : Matrix.IsETF icosahedralETF 2 1 (1 / √5) := by
  let φ : ℝ := (1 + √5) / 2
  let M : Matrix (Fin 3) (Fin 6) ℝ :=
    !![0, 0, 1, 1, φ, -φ;
       1, 1, φ, -φ, 0, 0;
       φ, -φ, 0, 0, 1, 1]
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ := by simp only [φ]; positivity
  have hφ_sq : φ ^ 2 = φ + 1 := by
    simp only [φ]
    nlinarith [show ((1 + √5) / 2) ^ 2 = (1 + 2 * √5 + √5 ^ 2) / 4 by ring]
  have hM : Matrix.IsETF M (2 * (2 + φ)) (2 + φ) φ := by
    refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, hφ_pos.le, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
    · ext r s
      fin_cases r <;> fin_cases s <;>
        simp [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
          Fin.sum_univ_six] <;> linarith
    · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp [M, Matrix.frameCol_apply] <;> linarith
    · rw [Real.norm_eq_abs]
      refine (sq_eq_sq₀ (abs_nonneg _) hφ_pos.le).mp ?_
      rw [sq_abs, PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> fin_cases k <;> simp_all [M, Matrix.frameCol_apply] <;> nlinarith
  have hc_pos : 0 < 1 / √(2 + φ) := by positivity
  have hc_sq : (1 / √(2 + φ)) ^ 2 = 1 / (2 + φ) := by
    rw [_root_.one_div_pow, Real.sq_sqrt (by linarith)]
  have h2φ_ne : 2 + φ ≠ 0 := by linarith
  have hcoh_eq : 1 / (2 + φ) * φ = 1 / √5 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, _root_.one_div_pow, _root_.one_div_pow, h5]
    field_simp [h2φ_ne]; nlinarith
  change Matrix.IsETF ((1 / √(2 + φ)) • M) 2 1 (1 / √5)
  convert isETF_smul_pos hc_pos hM using 1
  · rw [hc_sq]; field_simp [h2φ_ne]
  · rw [hc_sq]; field_simp [h2φ_ne]
  · rw [hc_sq, hcoh_eq]

/-- The diagonal-dominance threshold of `icosahedralETF` is `3`. -/
theorem kDiagDom_icosahedralETF : kDiagDom icosahedralETF = 3 := by
  have hmain := (thm_mainETF (by decide) isETF_icosahedralETF).2
  norm_num at hmain
  have hgt2 : 2 < ⌈√(5 : ℝ)⌉₊ := Nat.lt_ceil.mpr (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hle3 : ⌈√(5 : ℝ)⌉₊ ≤ 3 := Nat.ceil_le.mpr (by rw [Real.sqrt_le_iff]; norm_num)
  omega

/-- The worst-case support-recovery threshold of `icosahedralETF` is `1`. -/
theorem kSuperpos_icosahedralETF : kSuperpos icosahedralETF = 1 := by
  rw [(thm_mainETF (by decide) isETF_icosahedralETF).1, kDiagDom_icosahedralETF]

end IcosahedralWitness

end Papers.arxiv_2608_27540
