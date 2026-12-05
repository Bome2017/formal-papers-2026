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

public import Papers.arxiv_2608_27540.WorstCaseSupport
public import PaperLib.Analysis.EquiangularTightFrame.Switching

import PaperLib.Analysis.EquiangularTightFrame.Spark

/-!
# Diagonal Dominance and Row Sign Balance for Real Equiangular Tight Frames

Diagonal-dominance threshold `k'(W)`, switching normalization degree `k_{\mathrm{SRG}}`, and
off-diagonal sign-balance bounds for real equiangular tight frames in `arXiv:2608.27540v1`
("Towards a mathematical theory of superposition"), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_27540.negOffDiagCount`, `posOffDiagCount`,
  `negOffDiagCount_add_posOffDiagCount`, `posOffDiagCount_eq_sub`: row off-diagonal sign counts
  `s_i` and `p_i = n - 1 - s_i` of the Gram matrix `Wᵀ * W`.
- `Papers.arxiv_2608_27540.lem_kDiagDom_etf`, `kDiagDom_eq_ceil_inv_of_isETF`: exact formula
  `k'(W) = ⌈1 / μ⌉₊` for positive-coherence ETFs.
- `Papers.arxiv_2608_27540.kSRG`, `negOffDiagCount_eq_kSRG_of_row_pos`,
  `exists_switching_row_pos`: sign-switching normalization of a row and uniform negative-entry
  count `k_{\mathrm{SRG}} = n / 2 - 1 - (n / d - 2) / (2 * μ)` on all remaining rows.
- `Papers.arxiv_2608_27540.prop_ETFevensp`, `rem_numpm`, `simplexETF_balance_bound_eq`,
  `simplexETF_exists_neg_gram_switching`: row sign-balance bound for real `(d, n)`-ETFs and
  simplex ETF boundary properties.
- `Papers.arxiv_2608_27540.cor_numpm2`: strengthened row sign-balance bound
  `∃ i, 2 ≤ min s_i p_i` for real `(3, 6)`-ETFs.

## Source correspondence

From `superposition.tex` (`arXiv:2608.27540v1`):
- Section 6 (lines 807–931): Lemma 12, SRG switching degree `k_{\mathrm{SRG}}`
  (lines 833–840), Proposition 13, Remark 14,
  Corollary 15, and simplex ETF remarks (lines 926–931).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27540

open Matrix Real
open scoped InnerProductSpace

/-! ### Off-Diagonal Row Sign Counts and Basic ETF Identities -/

section SignCounts

/-- Number `s_i` of strictly negative off-diagonal entries in row `i` of `Wᵀ * W`. -/
noncomputable def negOffDiagCount {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) : ℕ :=
  ((Finset.univ.erase i).filter fun j ↦ (Wᵀ * W) i j < 0).card

/-- Definitional unfolding of `negOffDiagCount`. -/
theorem negOffDiagCount_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    negOffDiagCount W i = ((Finset.univ.erase i).filter fun j ↦ (Wᵀ * W) i j < 0).card := by rfl

/-- Number `p_i` of strictly positive off-diagonal entries in row `i` of `Wᵀ * W`. -/
noncomputable def posOffDiagCount {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) : ℕ :=
  ((Finset.univ.erase i).filter fun j ↦ 0 < (Wᵀ * W) i j).card

/-- Definitional unfolding of `posOffDiagCount`. -/
theorem posOffDiagCount_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    posOffDiagCount W i = ((Finset.univ.erase i).filter fun j ↦ 0 < (Wᵀ * W) i j).card := by rfl

/-- Gram matrix entry `(Wᵀ * W) i j` equals the Euclidean inner product of columns `i` and `j`. -/
private lemma gram_entry {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    (Wᵀ * W) i j = ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.inner_frameCol_eq_conjTranspose_mul W i j).symm

/-- Symmetry `(Wᵀ * W) j i = (Wᵀ * W) i j` of the real Gram matrix. -/
private lemma gram_symm {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    (Wᵀ * W) j i = (Wᵀ * W) i j := by
  rw [gram_entry, gram_entry, real_inner_comm]

/-- Diagonal entries of `Wᵀ * W` equal `1` when `W` has unit-norm columns. -/
private lemma gram_diag_of_isEquiangular {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {μ : ℝ}
    (hW : Matrix.IsEquiangular W 1 μ) (i : Fin n) : (Wᵀ * W) i i = 1 := by
  rw [gram_entry, real_inner_self_eq_norm_sq, hW.norm_frameCol_sq i]

/-- Off-diagonal entries of `Wᵀ * W` have absolute value `μ` for `(1, μ)`-equiangular `W`. -/
private lemma abs_gram_of_ne {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {μ : ℝ}
    (hW : Matrix.IsEquiangular W 1 μ) {i j : Fin n} (hij : i ≠ j) :
    |(Wᵀ * W) i j| = μ := by
  rw [gram_entry, ← Real.norm_eq_abs, hW.norm_inner_frameCol_of_ne hij]

/-- Off-diagonal entries of `Wᵀ * W` equal `μ` or `-μ` for `(1, μ)`-equiangular `W`. -/
private lemma gram_eq_or_neg_of_ne {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {μ : ℝ}
    (hW : Matrix.IsEquiangular W 1 μ) {i j : Fin n} (hij : i ≠ j) :
    (Wᵀ * W) i j = μ ∨ (Wᵀ * W) i j = -μ :=
  abs_eq hW.coherence_nonneg |>.mp (abs_gram_of_ne hW hij)

/-- Any `(b, μ)`-equiangular matrix with `0 < n` has positive ambient dimension `0 < d`. -/
private lemma pos_dim_of_isEquiangular {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {b μ : ℝ}
    (hn : 0 < n) (hW : Matrix.IsEquiangular W b μ) : 0 < d := by
  by_contra hd0
  have hd : d = 0 := by omega
  subst hd
  have hzero : Matrix.frameCol W ⟨0, hn⟩ = 0 := Subsingleton.elim _ _
  have hsq := hW.norm_frameCol_sq ⟨0, hn⟩
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq
  exact hW.sq_norm_pos.ne hsq

/-- For a unit-norm `(d, n)`-ETF with `0 < d`, the frame bound is `A = n / d`. -/
private lemma bound_eq_div_of_isETF {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hd : 0 < d) (hW : Matrix.IsETF W A 1 μ) : A = (n : ℝ) / d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have htr := hW.card_mul_bound_eq_card_mul_sq_norm
  simp only [Fintype.card_fin, mul_one] at htr
  exact eq_div_of_mul_eq hd0.ne' (by linarith)

/-- For a `(1, μ)`-equiangular matrix with `0 < μ`, every off-diagonal Gram entry in row `i` is
either strictly negative or strictly positive, so `s_i + p_i = n - 1`. -/
theorem negOffDiagCount_add_posOffDiagCount {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {μ : ℝ}
    (hW : Matrix.IsEquiangular W 1 μ) (hμ : 0 < μ) (i : Fin n) :
    negOffDiagCount W i + posOffDiagCount W i = n - 1 := by
  rw [negOffDiagCount_def, posOffDiagCount_def]
  have hfilter : ((Finset.univ.erase i).filter fun j ↦ 0 < (Wᵀ * W) i j) =
      (Finset.univ.erase i).filter fun j ↦ ¬ (Wᵀ * W) i j < 0 := by
    refine Finset.filter_congr fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rcases gram_eq_or_neg_of_ne hW hij with h | h <;>
      (rw [h]; constructor <;> intro h' <;> linarith)
  rw [hfilter, Finset.card_filter_add_card_filter_not,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- For a `(1, μ)`-equiangular matrix with `0 < μ`, `p_i = n - 1 - s_i`. -/
theorem posOffDiagCount_eq_sub {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {μ : ℝ}
    (hW : Matrix.IsEquiangular W 1 μ) (hμ : 0 < μ) (i : Fin n) :
    posOffDiagCount W i = n - 1 - negOffDiagCount W i := by
  have h := negOffDiagCount_add_posOffDiagCount hW hμ i
  omega

end SignCounts

/-! ### Diagonal-Dominance Threshold `k'(W)` of an ETF -/

section DiagDomETF

/-- Cardinality of `{j : Fin n // j ≠ i}` is `n - 1`. -/
private lemma card_subtype_ne {n : ℕ} (i : Fin n) :
    Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
  rw [Fintype.card_subtype_compl (fun j : Fin n ↦ j = i), Fintype.card_subtype_eq,
    Fintype.card_fin]

/-- For a unit-norm `(d, n)`-ETF `W` with `1 < n` and positive coherence `0 < μ`, the
diagonal-dominance threshold equals `⌈1 / μ⌉₊`. -/
theorem kDiagDom_eq_ceil_inv_of_isETF {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hn : 1 < n) (hW : Matrix.IsETF W A 1 μ) (hμ : 0 < μ) :
    kDiagDom W = ⌈1 / μ⌉₊ := by
  have hd : 0 < d := pos_dim_of_isEquiangular (by omega) hW.2
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsq := hW.coherence_sq_eq (by simpa using hn)
  simp only [Fintype.card_fin, one_pow, one_mul] at hsq
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hnd_pos : 0 < (n : ℝ) - d := by
    by_contra hle
    have hnonpos : ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (mul_pos hd0 hn1).le
    nlinarith [pow_pos hμ 2]
  have hdlt : d < n := by
    have : (d : ℝ) < n := by linarith
    exact_mod_cast this
  have hnd1 : (1 : ℝ) ≤ (n : ℝ) - d := by
    have : d + 1 ≤ n := hdlt
    have : (d : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have hdn1 : (d : ℝ) ≤ (n : ℝ) - 1 := by
    have : d ≤ n - 1 := by omega
    have hcast : (d : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
  have hinv_le : 1 / μ ≤ ((n - 1 : ℕ) : ℝ) := by
    have hinv_sq : (1 / μ) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by
      have h1 : (1 / μ) ^ 2 = (d : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - d) := by
        rw [_root_.one_div_pow, hsq, one_div_div]
      rw [h1, div_le_iff₀ hnd_pos]
      nlinarith
    have hle' : 1 / μ ≤ (n : ℝ) - 1 :=
      (sq_le_sq₀ (by positivity) hn1.le).mp hinv_sq
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set k₀ := ⌈1 / μ⌉₊
  have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (by positivity)
  have hk₀_le : k₀ ≤ n - 1 := Nat.ceil_le.mpr hinv_le
  have hconst (i : Fin n) :
      (fun j : {j : Fin n // j ≠ i} ↦ |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) =
      fun _ ↦ μ := by
    ext j
    simpa [Real.norm_eq_abs] using hW.2.norm_inner_frameCol_of_ne j.2.symm
  have hge : k₀ ≤ kDiagDom W := by
    refine (le_kDiagDom_iff_topKSum hk₀_pos (by omega)).mpr fun i ↦ ?_
    have hcard : k₀ - 1 ≤ Fintype.card {j : Fin n // j ≠ i} := by
      rw [card_subtype_ne]; omega
    rw [hconst i, hW.2.norm_frameCol_sq i, topKSum_const_of_le hcard]
    have hlt : ((k₀ - 1 : ℕ) : ℝ) < 1 / μ := Nat.lt_ceil.mp (by omega : k₀ - 1 < k₀)
    exact (lt_div_iff₀ hμ).mp hlt
  have hlt : kDiagDom W < k₀ + 1 := by
    refine (kDiagDom_lt_iff_exists_topKSum_ge (by omega) (by omega)).mpr ⟨⟨0, by omega⟩, ?_⟩
    have hcard : k₀ ≤ Fintype.card {j : Fin n // j ≠ ⟨0, by omega⟩} := by
      rw [card_subtype_ne]; omega
    rw [hconst _, hW.2.norm_frameCol_sq _, show k₀ + 1 - 1 = k₀ by omega,
      topKSum_const_of_le hcard]
    exact (div_le_iff₀ hμ).mp (Nat.le_ceil (1 / μ))
  omega

/-- For an ETF `W` with positive coherence `coherence W > 0`, `kDiagDom W = ⌈1 / coherence W⌉₊`. -/
theorem lem_kDiagDom_etf {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A : ℝ}
    (hW : Matrix.IsETF W A 1 (coherence W)) (hμ : 0 < coherence W) :
    kDiagDom W = ⌈1 / coherence W⌉₊ := by
  have hn : 1 < n := by
    by_contra hle
    have hemp : ¬ (Finset.offDiag (Finset.univ : Finset (Fin n))).Nonempty := by
      rintro ⟨⟨i, j⟩, hij⟩
      have hne : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
      exact hne (Fin.ext (by omega))
    rw [coherence_def] at hμ
    simp [hemp] at hμ
  exact kDiagDom_eq_ceil_inv_of_isETF hn hW hμ

end DiagDomETF

/-! ### Sign-Switching Row Normalization and `k_{\mathrm{SRG}}` -/

section SwitchingSRG

/-- Strongly-regular-graph negative-entry degree
`k_{\mathrm{SRG}} = n / 2 - 1 - (n / d - 2) / (2 * μ)` after normalizing a row of a `(d, n)`-ETF
to have all positive off-diagonal Gram entries. -/
noncomputable def kSRG (d n : ℕ) (μ : ℝ) : ℝ :=
  (n : ℝ) / 2 - 1 - ((n : ℝ) / d - 2) / (2 * μ)

/-- Definitional unfolding of `kSRG`. -/
theorem kSRG_def (d n : ℕ) (μ : ℝ) :
    kSRG d n μ = (n : ℝ) / 2 - 1 - ((n : ℝ) / d - 2) / (2 * μ) := by rfl

/-- Right-multiplying by a `±1` diagonal matrix preserves `Matrix.IsETF`. -/
private lemma isETF_mul_diagonal_pm {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A b μ : ℝ}
    (hW : Matrix.IsETF W A b μ) {η : Fin n → ℝ} (hη : ∀ j, η j = 1 ∨ η j = -1) :
    Matrix.IsETF (W * Matrix.diagonal η) A b μ := by
  have hsw : Matrix.IsSwitchingEquivalent W (W * Matrix.diagonal η) := by
    refine Matrix.isSwitchingEquivalent_iff.mpr ⟨1, η, fun j ↦ ?_, by simp⟩
    rcases hη j with h | h <;> simp [h]
  exact hsw.isETF hW

/-- Gram matrix entry of `W * Matrix.diagonal η` is `η i * (Wᵀ * W) i j * η j`. -/
private lemma gram_mul_diagonal_apply {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (η : Fin n → ℝ)
    (i j : Fin n) :
    ((W * Matrix.diagonal η)ᵀ * (W * Matrix.diagonal η)) i j =
      η i * (Wᵀ * W) i j * η j := by
  have h1 : (W * Matrix.diagonal η)ᵀ * (W * Matrix.diagonal η) =
      Matrix.diagonal η * (Wᵀ * W) * Matrix.diagonal η := by
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [h1, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- If row `i` of `Wᵀ * W` for a `(d, n)`-ETF (`d < n`) has all positive off-diagonal entries,
then every other row `j ≠ i` has `negOffDiagCount W j = kSRG d n μ`. -/
theorem negOffDiagCount_eq_kSRG_of_row_pos {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hdn : d < n) (hW : Matrix.IsETF W A 1 μ) {i : Fin n}
    (hrow : ∀ ℓ : Fin n, ℓ ≠ i → 0 < (Wᵀ * W) i ℓ) {j : Fin n} (hji : j ≠ i) :
    (negOffDiagCount W j : ℝ) = kSRG d n μ := by
  have hd : 0 < d := pos_dim_of_isEquiangular (by omega) hW.2
  have hμ : 0 < μ := hW.2.coherence_pos_of_card_lt (by simpa using hdn)
  have hA : A = (n : ℝ) / d := bound_eq_div_of_isETF hd hW
  have hri : ∀ ℓ : Fin n, ℓ ≠ i → (Wᵀ * W) i ℓ = μ := fun ℓ hℓ ↦ by
    rcases gram_eq_or_neg_of_ne hW.2 hℓ.symm with h | h <;> [exact h; linarith [hrow ℓ hℓ]]
  have hGsq : (Wᵀ * W) * (Wᵀ * W) = A • (Wᵀ * W) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.1.gram_mul_self
  have hij_eq := congrFun (congrFun hGsq i) j
  simp only [Matrix.smul_apply, smul_eq_mul, hri j hji, hA] at hij_eq
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hlhs : ((Wᵀ * W) * (Wᵀ * W)) i j =
      2 * μ + μ * ∑ ℓ ∈ S, (Wᵀ * W) j ℓ := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    rw [gram_diag_of_isEquiangular hW.2 i, gram_diag_of_isEquiangular hW.2 j, hri j hji]
    have hsum_congr : ∑ ℓ ∈ S, (Wᵀ * W) i ℓ * (Wᵀ * W) ℓ j =
        ∑ ℓ ∈ S, μ * (Wᵀ * W) j ℓ := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [hri ℓ (Finset.mem_erase.mp (Finset.mem_of_mem_erase hℓ)).1, gram_symm W j ℓ]
    rw [hsum_congr, ← Finset.mul_sum]; ring
  rw [hlhs] at hij_eq
  let N := S.filter fun ℓ ↦ (Wᵀ * W) j ℓ < 0
  have hN_eq : N = (Finset.univ.erase j).filter fun ℓ ↦ (Wᵀ * W) j ℓ < 0 := by
    ext ℓ
    simp only [N, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨⟨hℓj, _⟩, hneg⟩ ↦ ⟨hℓj, hneg⟩, fun ⟨hℓj, hneg⟩ ↦ ⟨⟨hℓj, ?_⟩, hneg⟩⟩
    intro hℓi; rw [hℓi] at hneg
    linarith [gram_symm W j i, hri j hji]
  have hN_card : N.card = negOffDiagCount W j := by rw [hN_eq, ← negOffDiagCount_def]
  have hS_card : S.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hN_le : negOffDiagCount W j ≤ n - 2 := by
    rw [← hN_card, ← hS_card]
    exact Finset.card_filter_le _ _
  have hsumS : ∑ ℓ ∈ S, (Wᵀ * W) j ℓ =
      ((n : ℝ) - 2 - 2 * (negOffDiagCount W j : ℝ)) * μ := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun ℓ ↦ (Wᵀ * W) j ℓ < 0)]
    have hneg_sum : ∑ ℓ ∈ N, (Wᵀ * W) j ℓ = (negOffDiagCount W j : ℝ) * (-μ) := by
      have hc : ∀ ℓ ∈ N, (Wᵀ * W) j ℓ = -μ := fun ℓ hℓ ↦ by
        have hℓj : ℓ ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hℓ).1).1
        rcases gram_eq_or_neg_of_ne hW.2 hℓj.symm with h | h
        · exfalso; linarith [(Finset.mem_filter.mp hℓ).2]
        · exact h
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hN_card, nsmul_eq_mul]
    have hpos_sum : ∑ ℓ ∈ S.filter (fun ℓ ↦ ¬ (Wᵀ * W) j ℓ < 0), (Wᵀ * W) j ℓ =
        (((n - 2 - negOffDiagCount W j : ℕ) : ℝ)) * μ := by
      have hc : ∀ ℓ ∈ S.filter (fun ℓ ↦ ¬ (Wᵀ * W) j ℓ < 0), (Wᵀ * W) j ℓ = μ := fun ℓ hℓ ↦ by
        have hℓj : ℓ ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hℓ).1).1
        rcases gram_eq_or_neg_of_ne hW.2 hℓj.symm with h | h
        · exact h
        · exfalso; exact (Finset.mem_filter.mp hℓ).2 (by linarith)
      have hcard_pos : (S.filter fun ℓ ↦ ¬ (Wᵀ * W) j ℓ < 0).card =
          n - 2 - negOffDiagCount W j := by
        have hp := Finset.card_filter_add_card_filter_not (s := S) (fun ℓ ↦ (Wᵀ * W) j ℓ < 0)
        change N.card + _ = S.card at hp
        omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_pos, nsmul_eq_mul]
    change ∑ ℓ ∈ N, (Wᵀ * W) j ℓ + _ = _
    rw [hneg_sum, hpos_sum, Nat.cast_sub hN_le, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  rw [hsumS] at hij_eq
  have hlin : 2 + ((n : ℝ) - 2 - 2 * (negOffDiagCount W j : ℝ)) * μ = (n : ℝ) / d := by
    apply mul_right_cancel₀ hμ.ne'
    linarith
  rw [kSRG_def]
  have h2μ : (2 * μ) ≠ 0 := by positivity
  apply mul_right_cancel₀ h2μ
  calc (negOffDiagCount W j : ℝ) * (2 * μ)
      = ((n : ℝ) - 2) * μ - (((n : ℝ) / d) - 2) := by linarith
    _ = ((n : ℝ) / 2 - 1 - ((n : ℝ) / d - 2) / (2 * μ)) * (2 * μ) := by
        field_simp [h2μ]

/-- For every `(d, n)`-ETF `W` with `d < n` and every index `i : Fin n`, there exists a `±1`
sign vector `η : Fin n → ℝ` with `η i = 1` such that `W' = W * Matrix.diagonal η` is an ETF
whose `i`-th Gram row has all positive off-diagonal entries (and every other row has `kSRG d n μ`
negative off-diagonal entries). -/
theorem exists_switching_row_pos {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hdn : d < n) (hW : Matrix.IsETF W A 1 μ) (i : Fin n) :
    ∃ η : Fin n → ℝ, η i = 1 ∧ (∀ ℓ, η ℓ = 1 ∨ η ℓ = -1) ∧
      Matrix.IsETF (W * Matrix.diagonal η) A 1 μ ∧
      (∀ ℓ, ℓ ≠ i → 0 < ((W * Matrix.diagonal η)ᵀ * (W * Matrix.diagonal η)) i ℓ) ∧
      (∀ j, j ≠ i → (negOffDiagCount (W * Matrix.diagonal η) j : ℝ) = kSRG d n μ) := by
  have hμ : 0 < μ := hW.2.coherence_pos_of_card_lt (by simpa using hdn)
  let η : Fin n → ℝ := fun ℓ ↦ if ℓ = i then 1 else if 0 < (Wᵀ * W) i ℓ then 1 else -1
  have hηi : η i = 1 := by simp [η]
  have hηpm : ∀ ℓ, η ℓ = 1 ∨ η ℓ = -1 := fun ℓ ↦ by
    simp only [η]
    split_ifs <;> simp
  have hW' : Matrix.IsETF (W * Matrix.diagonal η) A 1 μ := isETF_mul_diagonal_pm hW hηpm
  have hrow : ∀ ℓ, ℓ ≠ i → 0 < ((W * Matrix.diagonal η)ᵀ * (W * Matrix.diagonal η)) i ℓ := by
    intro ℓ hℓ
    rw [gram_mul_diagonal_apply, hηi, one_mul]
    simp only [η]
    split_ifs with h1 h2
    · exact absurd h1 hℓ
    · linarith
    · rcases gram_eq_or_neg_of_ne hW.2 hℓ.symm with h | h <;> linarith
  exact ⟨η, hηi, hηpm, hW', hrow,
    fun j hj ↦ negOffDiagCount_eq_kSRG_of_row_pos hdn hW' hrow hj⟩

end SwitchingSRG

/-! ### Row Sign-Balance Bounds (Proposition 13, Remark 14, Simplex Remark, Corollary 15) -/

section SignBalance

/-- For any real `(d, n)`-ETF `W` with `d + 1 < n`, at most one row `i` of `Wᵀ * W` satisfies
`min(s_i, p_i) ≤ (1 / 2) * (n / 2 - 2 - |n / d - 2| / (2 * μ))`. -/
theorem prop_ETFevensp {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hdn : d + 1 < n) (hW : Matrix.IsETF W A 1 μ) :
    ((Finset.univ : Finset (Fin n)).filter fun i ↦
      (min (negOffDiagCount W i) (posOffDiagCount W i) : ℝ) ≤
        (1 / 2 : ℝ) * ((n : ℝ) / 2 - 2 - |(n : ℝ) / d - 2| / (2 * μ))).card ≤ 1 := by
  have hdlt : d < n := by omega
  have hμ : 0 < μ := hW.2.coherence_pos_of_card_lt (by simpa using hdlt)
  set C : ℝ := (1 / 2 : ℝ) * ((n : ℝ) / 2 - 2 - |(n : ℝ) / d - 2| / (2 * μ))
  refine Finset.card_le_one_iff.mpr fun {i j} hi hj ↦ ?_
  by_contra hij
  change i ≠ j at hij
  have hiC : (min (negOffDiagCount W i) (posOffDiagCount W i) : ℝ) ≤ C :=
    (Finset.mem_filter.mp hi).2
  have hjC : (min (negOffDiagCount W j) (posOffDiagCount W j) : ℝ) ≤ C :=
    (Finset.mem_filter.mp hj).2
  let τ : Fin n → ℝ := fun r ↦
    if negOffDiagCount W r ≤ posOffDiagCount W r then 1 else -1
  let E : Fin n → Finset (Fin n) := fun r ↦
    if negOffDiagCount W r ≤ posOffDiagCount W r then
      (Finset.univ.erase r).filter fun ℓ ↦ (Wᵀ * W) r ℓ < 0
    else
      (Finset.univ.erase r).filter fun ℓ ↦ 0 < (Wᵀ * W) r ℓ
  have hτ_pm (r : Fin n) : τ r = 1 ∨ τ r = -1 := by
    simp only [τ]; split_ifs <;> simp
  have hE_card (r : Fin n) : (E r).card = min (negOffDiagCount W r) (posOffDiagCount W r) := by
    dsimp only [E]
    split_ifs with hle
    · rw [← negOffDiagCount_def]; exact (min_eq_left hle).symm
    · rw [← posOffDiagCount_def]; exact (min_eq_right (le_of_lt (not_le.mp hle))).symm
  have hmaj (r ℓ : Fin n) (hℓr : ℓ ≠ r) (hℓE : ℓ ∉ E r) :
      (Wᵀ * W) r ℓ = τ r * μ := by
    have hmem : ℓ ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hℓr, Finset.mem_univ ℓ⟩
    simp only [E, τ] at hℓE ⊢
    split_ifs with hle <;> simp only [hle, ↓reduceIte] at hℓE
    · simp only [Finset.mem_filter, hmem, true_and] at hℓE
      rcases gram_eq_or_neg_of_ne hW.2 hℓr.symm with h | h
      · linarith
      · exfalso; exact hℓE (by linarith)
    · simp only [Finset.mem_filter, hmem, true_and] at hℓE
      rcases gram_eq_or_neg_of_ne hW.2 hℓr.symm with h | h
      · exfalso; exact hℓE (by linarith)
      · linarith
  let η : Fin n → ℝ := fun ℓ ↦ if ℓ = i then 1 else if 0 < (Wᵀ * W) i ℓ then 1 else -1
  have hηi : η i = 1 := by simp [η]
  have hηpm : ∀ ℓ, η ℓ = 1 ∨ η ℓ = -1 := fun ℓ ↦ by simp only [η]; split_ifs <;> simp
  let W' := W * Matrix.diagonal η
  have hW' : Matrix.IsETF W' A 1 μ := isETF_mul_diagonal_pm hW hηpm
  have hrow' : ∀ ℓ, ℓ ≠ i → 0 < (W'ᵀ * W') i ℓ := fun ℓ hℓ ↦ by
    rw [gram_mul_diagonal_apply, hηi, one_mul]
    simp only [η]
    split_ifs with h1 h2
    · exact absurd h1 hℓ
    · linarith
    · rcases gram_eq_or_neg_of_ne hW.2 hℓ.symm with h | h <;> linarith
  have hkSRG_j : (negOffDiagCount W' j : ℝ) = kSRG d n μ :=
    negOffDiagCount_eq_kSRG_of_row_pos hdlt hW' hrow' hij.symm
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  let N' : Finset (Fin n) := (Finset.univ.erase j).filter fun ℓ ↦ (W'ᵀ * W') j ℓ < 0
  have hN'_sub_S : N' ⊆ S := by
    intro ℓ hℓ
    have hℓj : ℓ ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hℓ).1).1
    have hneg : (W'ᵀ * W') j ℓ < 0 := (Finset.mem_filter.mp hℓ).2
    refine Finset.mem_erase.mpr ⟨hℓj, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ ℓ⟩⟩
    intro hℓi; rw [hℓi] at hneg
    linarith [gram_symm W' j i, hrow' j hij.symm]
  have hη_maj (ℓ : Fin n) (hℓi : ℓ ≠ i) (hℓEi : ℓ ∉ E i) : η ℓ = τ i := by
    have hgi := hmaj i ℓ hℓi hℓEi
    simp only [η]
    split_ifs with h1 h2
    · exact absurd h1 hℓi
    · rcases hτ_pm i with hτ | hτ <;> [exact hτ.symm; (rw [hτ] at hgi; linarith)]
    · rcases hτ_pm i with hτ | hτ <;> [(rw [hτ] at hgi; linarith); exact hτ.symm]
  have hprod_maj (ℓ : Fin n) (hℓS : ℓ ∈ S) (hℓU : ℓ ∉ E i ∪ E j) :
      (W'ᵀ * W') j ℓ = (η j * τ j * τ i) * μ := by
    have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓS).1
    have hℓi : ℓ ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hℓS)).1
    rw [Finset.mem_union, not_or] at hℓU
    rw [gram_mul_diagonal_apply, hmaj j ℓ hℓj hℓU.2, hη_maj ℓ hℓi hℓU.1]; ring
  have hσ_pm : η j * τ j * τ i = 1 ∨ η j * τ j * τ i = -1 := by
    rcases hηpm j with h1 | h1 <;> rcases hτ_pm j with h2 | h2 <;> rcases hτ_pm i with h3 | h3 <;>
      (rw [h1, h2, h3]; norm_num)
  have hsumE : ((E i).card : ℝ) + ((E j).card : ℝ) ≤ 2 * C := by
    have hiE : ((E i).card : ℝ) ≤ C := by rw [hE_card i, Nat.cast_min]; exact hiC
    have hjE : ((E j).card : ℝ) ≤ C := by rw [hE_card j, Nat.cast_min]; exact hjC
    linarith
  have h2C : 2 * C = (n : ℝ) / 2 - 2 - |(n : ℝ) / d - 2| / (2 * μ) := by simp only [C]; ring
  rcases hσ_pm with hσ | hσ
  · have hsub : N' ⊆ E i ∪ E j := fun ℓ hℓ ↦ by
      by_contra hℓU
      have hpos : (W'ᵀ * W') j ℓ = μ := by rw [hprod_maj ℓ (hN'_sub_S hℓ) hℓU, hσ, one_mul]
      linarith [(Finset.mem_filter.mp hℓ).2]
    have hcard_le : N'.card ≤ (E i).card + (E j).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hreal_le : kSRG d n μ ≤ 2 * C := by
      rw [← hkSRG_j, negOffDiagCount_def]
      exact (show (N'.card : ℝ) ≤ (E i).card + (E j).card by exact_mod_cast hcard_le).trans hsumE
    have habs_ge : ((n : ℝ) / d - 2) / (2 * μ) ≤ |(n : ℝ) / d - 2| / (2 * μ) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    rw [kSRG_def, h2C] at hreal_le; linarith
  · have hsub : S \ (E i ∪ E j) ⊆ N' := fun ℓ hℓ ↦ by
      obtain ⟨hℓS, hℓU⟩ := Finset.mem_sdiff.mp hℓ
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hℓS).1, Finset.mem_univ ℓ⟩, ?_⟩
      rw [hprod_maj ℓ hℓS hℓU, hσ]; linarith
    have hS_sub : S ⊆ (S \ (E i ∪ E j)) ∪ (E i ∪ E j) := fun ℓ hℓ ↦ by
      by_cases hU : ℓ ∈ E i ∪ E j
      · exact Finset.mem_union_right _ hU
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hℓ, hU⟩)
    have hS_card : S.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_ge : n - 2 ≤ N'.card + (E i).card + (E j).card := by
      calc n - 2 = S.card := hS_card.symm
        _ ≤ ((S \ (E i ∪ E j)) ∪ (E i ∪ E j)).card := Finset.card_le_card hS_sub
        _ ≤ (S \ (E i ∪ E j)).card + (E i ∪ E j).card := Finset.card_union_le _ _
        _ ≤ N'.card + ((E i).card + (E j).card) :=
            Nat.add_le_add (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        _ = N'.card + (E i).card + (E j).card := by omega
    have hreal_ge : (n : ℝ) - 2 ≤ kSRG d n μ + 2 * C := by
      have hcast : (((n - 2 : ℕ) : ℝ)) ≤ (N'.card : ℝ) + (E i).card + (E j).card := by
        exact_mod_cast hcard_ge
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hcast
      rw [← hkSRG_j, negOffDiagCount_def]; linarith
    have habs_neg : -(((n : ℝ) / d - 2) / (2 * μ)) - |(n : ℝ) / d - 2| / (2 * μ) ≤ 0 := by
      have hle := div_le_div_of_nonneg_right (neg_le_abs ((n : ℝ) / d - 2))
        (by positivity : (0 : ℝ) ≤ 2 * μ)
      rw [neg_div] at hle; linarith
    rw [kSRG_def, h2C] at hreal_ge; linarith

/-- For a simplex ETF (`n = d + 1`), the sign-imbalance bound `B` simplifies to `n`, and every
row satisfies `|p_i - s_i| ≤ n - 1 < n`. -/
theorem simplexETF_balance_bound_eq {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hn : n = d + 1) (hW : Matrix.IsETF W A 1 μ) :
    (n : ℝ) / 2 + 1 + |(n : ℝ) / d - 2| / (2 * μ) = n ∧
      ∀ i : Fin n, |(posOffDiagCount W i : ℝ) - (negOffDiagCount W i : ℝ)| < n := by
  have hd : 0 < d := pos_dim_of_isEquiangular (by omega) hW.2
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hgt1 : 1 < n := by omega
  have hμ_pos : 0 < μ := hW.2.coherence_pos_of_card_lt (by simp [hn])
  have hsq := hW.coherence_sq_eq (by simpa using hgt1)
  simp only [Fintype.card_fin, one_pow, one_mul] at hsq
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hμ_eq : μ = 1 / (d : ℝ) := by
    have hsq' : μ ^ 2 = (1 / (d : ℝ)) ^ 2 := by
      rw [hsq, hn]; push_cast; field_simp [hd0.ne']; ring
    exact (sq_eq_sq₀ hμ_pos.le (by positivity)).mp hsq'
  refine ⟨?_, fun i ↦ ?_⟩
  · have hle0 : (n : ℝ) / d - 2 ≤ 0 := by
      rw [hn]; push_cast; rw [sub_nonpos, div_le_iff₀ hd0]
      linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
    rw [abs_of_nonpos hle0, hμ_eq, hn]; push_cast; field_simp [hd0.ne']; ring
  · have hsum := negOffDiagCount_add_posOffDiagCount hW.2 hμ_pos i
    have hsum_cast : (negOffDiagCount W i : ℝ) + (posOffDiagCount W i : ℝ) = (n : ℝ) - 1 := by
      have hc : ((negOffDiagCount W i + posOffDiagCount W i : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) :=
        congrArg Nat.cast hsum
      rwa [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc
    have habs : |(posOffDiagCount W i : ℝ) - (negOffDiagCount W i : ℝ)| ≤
        (negOffDiagCount W i : ℝ) + (posOffDiagCount W i : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (negOffDiagCount W i),
        Nat.cast_nonneg (α := ℝ) (posOffDiagCount W i)]
    linarith

/-- Every real simplex ETF (`n = d + 1`) admits a `±1` column sign switching after which all
off-diagonal entries of the Gram matrix are strictly negative (`-μ < 0`). -/
theorem simplexETF_exists_neg_gram_switching {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hn : n = d + 1) (hW : Matrix.IsETF W A 1 μ) :
    ∃ η : Fin n → ℝ, (∀ j, η j = 1 ∨ η j = -1) ∧
      Matrix.IsETF (W * Matrix.diagonal η) A 1 μ ∧
      ∀ i j : Fin n, i ≠ j →
        ((W * Matrix.diagonal η)ᵀ * (W * Matrix.diagonal η)) i j = -μ ∧ -μ < 0 := by
  have hd : 0 < d := pos_dim_of_isEquiangular (by omega) hW.2
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hμ_pos : 0 < μ := hW.2.coherence_pos_of_card_lt (by simp [hn])
  have hS : Matrix.IsSimplexETF W A 1 μ := ⟨hW, by simp [hn]⟩
  obtain ⟨η, hη_norm, hreg⟩ := hS.exists_phase_isRegularSimplexETF
  have hmat : (Matrix.of fun r j ↦ W r j * η j) = W * Matrix.diagonal η := by
    ext r j; simp [Matrix.mul_diagonal]
  rw [hmat] at hreg
  have hη_pm : ∀ j, η j = 1 ∨ η j = -1 := fun j ↦
    (abs_eq zero_le_one).mp (Real.norm_eq_abs (η j) ▸ hη_norm j)
  refine ⟨η, hη_pm, hreg.isSimplexETF.isETF, fun i j hij ↦ ⟨?_, by linarith⟩⟩
  rw [gram_entry]; exact hreg.inner_frameCol_of_ne hij

/-- For any real `(d, n)`-ETF `W` with `d < n`, all but at most one row `i` satisfies
`|p_i - s_i| < n / 2 + 1 + |n / d - 2| / (2 * μ)`. -/
theorem rem_numpm {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {A μ : ℝ}
    (hdn : d < n) (hW : Matrix.IsETF W A 1 μ) :
    ((Finset.univ : Finset (Fin n)).filter fun i ↦
      ¬ |(posOffDiagCount W i : ℝ) - (negOffDiagCount W i : ℝ)| <
        (n : ℝ) / 2 + 1 + |(n : ℝ) / d - 2| / (2 * μ)).card ≤ 1 := by
  rcases eq_or_lt_of_le (show d + 1 ≤ n from hdn) with hsim | hgt
  · obtain ⟨hB, hall⟩ := simplexETF_balance_bound_eq hsim.symm hW
    have hemp : ((Finset.univ : Finset (Fin n)).filter fun i ↦
        ¬ |(posOffDiagCount W i : ℝ) - (negOffDiagCount W i : ℝ)| <
          (n : ℝ) / 2 + 1 + |(n : ℝ) / d - 2| / (2 * μ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; rw [not_not, hB]; exact hall i
    rw [hemp, Finset.card_empty]; exact Nat.zero_le 1
  · have hμ : 0 < μ := hW.2.coherence_pos_of_card_lt (by simpa using hdn)
    have hfeq : ((Finset.univ : Finset (Fin n)).filter fun i ↦
        ¬ |(posOffDiagCount W i : ℝ) - (negOffDiagCount W i : ℝ)| <
          (n : ℝ) / 2 + 1 + |(n : ℝ) / d - 2| / (2 * μ)) =
        (Finset.univ : Finset (Fin n)).filter fun i ↦
          (min (negOffDiagCount W i) (posOffDiagCount W i) : ℝ) ≤
            (1 / 2 : ℝ) * ((n : ℝ) / 2 - 2 - |(n : ℝ) / d - 2| / (2 * μ)) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      have hsum := negOffDiagCount_add_posOffDiagCount hW.2 hμ i
      have hsum_cast : (negOffDiagCount W i : ℝ) + (posOffDiagCount W i : ℝ) = (n : ℝ) - 1 := by
        have hc : ((negOffDiagCount W i + posOffDiagCount W i : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) :=
          congrArg Nat.cast hsum
        rwa [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc
      have hmin_eq : 2 * (min (negOffDiagCount W i) (posOffDiagCount W i) : ℝ) =
          ((n : ℝ) - 1) - |(posOffDiagCount W i : ℝ) - (negOffDiagCount W i : ℝ)| := by
        rcases le_total (negOffDiagCount W i : ℝ) (posOffDiagCount W i : ℝ) with hle | hle
        · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
        · rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      rw [not_lt]
      constructor <;> intro h <;> linarith
    rw [hfeq]
    exact prop_ETFevensp hgt hW

/-- For every real `(3, 6)`-ETF `W`, at least one row `i` of `Wᵀ * W` has at least two negative
and at least two positive off-diagonal entries (`2 ≤ min s_i p_i`). -/
theorem cor_numpm2 {W : Matrix (Fin 3) (Fin 6) ℝ} {A μ : ℝ}
    (hW : Matrix.IsETF W A 1 μ) :
    ∃ i : Fin 6, 2 ≤ min (negOffDiagCount W i) (posOffDiagCount W i) := by
  by_contra hall
  push Not at hall
  have hμ : 0 < μ := hW.2.coherence_pos_of_card_lt (by decide)
  have hkSRG : kSRG 3 6 μ = 2 := by rw [kSRG_def]; norm_num
  have hsum (r : Fin 6) : negOffDiagCount W r + posOffDiagCount W r = 5 :=
    negOffDiagCount_add_posOffDiagCount hW.2 hμ r
  obtain ⟨η, hη0, hηpm, hW', hrow0', hkSRG'⟩ := exists_switching_row_pos (by decide) hW 0
  let W' := W * Matrix.diagonal η
  have hs'_eq (j : Fin 6) (hj0 : j ≠ 0) : negOffDiagCount W' j = 2 := by
    have hc := hkSRG' j hj0
    rw [hkSRG] at hc
    exact_mod_cast hc
  have hη_sign (ℓ : Fin 6) (hℓ0 : ℓ ≠ 0) :
      η ℓ = if 0 < (Wᵀ * W) 0 ℓ then 1 else -1 := by
    have hpos := hrow0' ℓ hℓ0
    rw [gram_mul_diagonal_apply, hη0, one_mul] at hpos
    split_ifs with hg
    · rcases hηpm ℓ with h | h <;> [exact h; nlinarith]
    · have hle : (Wᵀ * W) 0 ℓ < 0 := by
        rcases gram_eq_or_neg_of_ne hW.2 hℓ0.symm with h | h <;> linarith
      rcases hηpm ℓ with h | h <;> [nlinarith; exact h]
  have hlt0 := hall 0
  have hsum0 := hsum 0
  have h0_cases : negOffDiagCount W 0 = 0 ∨ negOffDiagCount W 0 = 1 ∨
      posOffDiagCount W 0 = 0 ∨ posOffDiagCount W 0 = 1 := by omega
  rcases h0_cases with hs0 | hs0 | hp0 | hp0
  · have hη_one : η = fun _ ↦ 1 := by
      ext ℓ
      by_cases hℓ0 : ℓ = 0
      · simp [hℓ0, hη0]
      · rw [hη_sign ℓ hℓ0]
        have hemp := Finset.card_eq_zero.mp (negOffDiagCount_def W 0 ▸ hs0)
        have hnot : ¬ (Wᵀ * W) 0 ℓ < 0 := fun hlt ↦ by
          have hmem : ℓ ∈ (Finset.univ.erase (0 : Fin 6)).filter fun k ↦ (Wᵀ * W) 0 k < 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hℓ0, Finset.mem_univ ℓ⟩, hlt⟩
          rw [hemp] at hmem; exact Finset.notMem_empty ℓ hmem
        have hg : 0 < (Wᵀ * W) 0 ℓ := by
          rcases gram_eq_or_neg_of_ne hW.2 (Ne.symm hℓ0) with h | h <;> linarith
        simp [hg]
    have hWW' : W' = W := by simp [W', hη_one]
    have hs1 : negOffDiagCount W 1 = 2 := by rw [← hWW']; exact hs'_eq 1 (by decide)
    have := hall 1; have := hsum 1; omega
  · obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp (negOffDiagCount_def W 0 ▸ hs0)
    have hj_mem : j ∈ (Finset.univ.erase (0 : Fin 6)).filter fun ℓ ↦ (Wᵀ * W) 0 ℓ < 0 :=
      hj_eq ▸ Finset.mem_singleton_self j
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hj_mem).1).1
    have hηj : η j = -1 := by
      rw [hη_sign j hj0]; split_ifs with hg <;> [linarith [(Finset.mem_filter.mp hj_mem).2]; rfl]
    have hη_other (ℓ : Fin 6) (hℓj : ℓ ≠ j) : η ℓ = 1 := by
      by_cases hℓ0 : ℓ = 0
      · exact hℓ0 ▸ hη0
      · rw [hη_sign ℓ hℓ0]
        have hnot : ℓ ∉ (Finset.univ.erase (0 : Fin 6)).filter fun k ↦ (Wᵀ * W) 0 k < 0 := by
          rw [hj_eq, Finset.mem_singleton]; exact hℓj
        simp only [Finset.mem_filter, Finset.mem_erase.mpr ⟨hℓ0, Finset.mem_univ ℓ⟩, true_and]
          at hnot
        have hg : 0 < (Wᵀ * W) 0 ℓ := by
          rcases gram_eq_or_neg_of_ne hW.2 (Ne.symm hℓ0) with h | h <;> linarith
        simp [hg]
    have hpj : posOffDiagCount W j = negOffDiagCount W' j := by
      rw [posOffDiagCount_def, negOffDiagCount_def]
      refine congrArg Finset.card (Finset.filter_congr fun ℓ hℓ ↦ ?_)
      rw [gram_mul_diagonal_apply, hηj, hη_other ℓ (Finset.mem_erase.mp hℓ).1]
      constructor <;> intro h <;> linarith
    have := hs'_eq j hj0; have := hall j; have := hsum j; omega
  · have hnot0 (ℓ : Fin 6) (hℓ0 : ℓ ≠ 0) : ¬ 0 < (Wᵀ * W) 0 ℓ := fun hgt ↦ by
      have hemp := Finset.card_eq_zero.mp (posOffDiagCount_def W 0 ▸ hp0)
      have hmem : ℓ ∈ (Finset.univ.erase (0 : Fin 6)).filter fun k ↦ 0 < (Wᵀ * W) 0 k :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hℓ0, Finset.mem_univ ℓ⟩, hgt⟩
      rw [hemp] at hmem; exact Finset.notMem_empty ℓ hmem
    have hη_neg (ℓ : Fin 6) (hℓ0 : ℓ ≠ 0) : η ℓ = -1 := by
      rw [hη_sign ℓ hℓ0]; simp [hnot0 ℓ hℓ0]
    have h10_neg : (Wᵀ * W) 1 0 < 0 := by
      have := hnot0 1 (by decide)
      rcases gram_eq_or_neg_of_ne hW.2 (show (0 : Fin 6) ≠ 1 by decide) with h | h <;>
        linarith [gram_symm W 1 0]
    have h0mem : (0 : Fin 6) ∈ (Finset.univ.erase (1 : Fin 6)).filter
        fun ℓ ↦ (Wᵀ * W) 1 ℓ < 0 := Finset.mem_filter.mpr ⟨by decide, h10_neg⟩
    have hs1 : negOffDiagCount W 1 = negOffDiagCount W' 1 + 1 := by
      rw [negOffDiagCount_def, negOffDiagCount_def, ← Finset.card_erase_add_one h0mem]
      refine congrArg (· + 1) (congrArg Finset.card ?_)
      ext ℓ
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hℓ0, hℓ1, hneg⟩
        refine ⟨hℓ1, ?_⟩
        rw [gram_mul_diagonal_apply, hη_neg 1 (by decide), hη_neg ℓ hℓ0]
        linarith
      · rintro ⟨hℓ1, hneg'⟩
        have hℓ0 : ℓ ≠ 0 := fun h0 ↦ by
          rw [h0] at hneg'
          linarith [gram_symm W' 1 0, hrow0' 1 (by decide)]
        refine ⟨hℓ0, hℓ1, ?_⟩
        rw [gram_mul_diagonal_apply, hη_neg 1 (by decide), hη_neg ℓ hℓ0] at hneg'
        linarith
    have := hs'_eq 1 (by decide); have := hall 1; have := hsum 1; omega
  · obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp (posOffDiagCount_def W 0 ▸ hp0)
    have hj_mem : j ∈ (Finset.univ.erase (0 : Fin 6)).filter fun ℓ ↦ 0 < (Wᵀ * W) 0 ℓ :=
      hj_eq ▸ Finset.mem_singleton_self j
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hj_mem).1).1
    have hηj : η j = 1 := by
      rw [hη_sign j hj0]; simp [(Finset.mem_filter.mp hj_mem).2]
    have hη_other (ℓ : Fin 6) (hℓ0 : ℓ ≠ 0) (hℓj : ℓ ≠ j) : η ℓ = -1 := by
      rw [hη_sign ℓ hℓ0]
      have hnot : ℓ ∉ (Finset.univ.erase (0 : Fin 6)).filter fun k ↦ 0 < (Wᵀ * W) 0 k := by
        rw [hj_eq, Finset.mem_singleton]; exact hℓj
      simp only [Finset.mem_filter, Finset.mem_erase.mpr ⟨hℓ0, Finset.mem_univ ℓ⟩, true_and]
        at hnot
      simp [hnot]
    have hj0_pos : 0 < (Wᵀ * W) j 0 := by
      linarith [gram_symm W j 0, (Finset.mem_filter.mp hj_mem).2]
    have h0mem : (0 : Fin 6) ∈ (Finset.univ.erase j).filter fun ℓ ↦ 0 < (Wᵀ * W) j ℓ :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ 0⟩, hj0_pos⟩
    have hpj : posOffDiagCount W j = negOffDiagCount W' j + 1 := by
      rw [posOffDiagCount_def, negOffDiagCount_def, ← Finset.card_erase_add_one h0mem]
      refine congrArg (· + 1) (congrArg Finset.card ?_)
      ext ℓ
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hℓ0, hℓj, hpos⟩
        refine ⟨hℓj, ?_⟩
        rw [gram_mul_diagonal_apply, hηj, hη_other ℓ hℓ0 hℓj]
        linarith
      · rintro ⟨hℓj, hneg'⟩
        have hℓ0 : ℓ ≠ 0 := fun h0 ↦ by
          rw [h0] at hneg'
          linarith [gram_symm W' j 0, hrow0' j hj0]
        refine ⟨hℓ0, hℓj, ?_⟩
        rw [gram_mul_diagonal_apply, hηj, hη_other ℓ hℓ0 hℓj] at hneg'
        linarith
    have := hs'_eq j hj0; have := hall j; have := hsum j; omega

end SignBalance

end Papers.arxiv_2608_27540
