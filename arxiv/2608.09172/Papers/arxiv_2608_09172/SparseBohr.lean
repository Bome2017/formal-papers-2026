module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, Rakesh Sarkar,
   Sujoy Majumder, and Abhijit Banerjee, "Bohr type inequalities with one parameter for the
   class of self analytic maps on unit disc", arXiv:2608.09172 (v1),
   https://arxiv.org/abs/2608.09172. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.BohrInequality.Basic

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Sparse-Coefficient and $n$-Symmetric One-Parameter Bohr Inequalities

Formalization of the sparse-coefficient and $n$-symmetric Bohr-type inequalities with one
positive parameter $\lambda > 0$ from G. Haldar, R. Sarkar, S. Majumder, and A. Banerjee,
*Bohr type inequalities with one parameter for the class of self analytic maps on unit disc*,
`arXiv:2608.09172v1`, together with the motivating literature results of Liu–Shang–Xu (2018),
Kayumov–Ponnusamy (2017), and Ali–Barnard–Solynin (2017) surveyed in Section 1.

## Main declarations

* `Complex.bohrSparseLinearRadius`, `Complex.bohrSparseAsympRadius`,
  `Complex.bohrSparseQuadRadius`, `Complex.bohrSymmetricRadius`: canonical sharp radii
  $R_{\lambda,m,n,N}$, $\alpha_N$, $R'_{\lambda,m,n,N}$, and $R_{\lambda,n} = (2\lambda+1)^{-1/n}$
  in `(0, 1)`, with root-characterization and uniqueness theorems
  `Complex.existsUnique_bohrSparseLinearRadius`, `Complex.existsUnique_bohrSparseAsympRadius`,
  `Complex.existsUnique_bohrSparseQuadRadius`, `Complex.existsUnique_bohrSymmetricRadius`, and
  `Complex.not_exists_int_pos_mul_pow_sub_one_eq_zero`.
* `Complex.summable_norm_taylorCoeffAtZero_sparse`,
  `Complex.tsum_norm_taylorCoeffAtZero_sparse_subtype_eq`: summability and `{k : ℕ // N ≤ k}`
  reindexing for sparse radial Maclaurin series $\sum_{k=N}^\infty |a_{nk}| r^{nk}$.
* `Complex.IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_pow_add_mul_tsum_sparse`,
  `Complex.tendsto_bohrSparseLinearRadius_atTop_N`,
  `Complex.tendsto_bohrSparseLinearRadius_atTop_m`,
  `Complex.IsUnitDiscSelfMap.norm_pow_sq_add_mul_tsum_sparse_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_pow_sq_add_mul_tsum_sparse`: sharp linear and
  quadratic sparse Bohr inequalities for $|f(z^m)|$ and $|f(z^m)|^2$, with asymptotic limits
  $\lim_{N \to \infty} R_{\lambda,m,n,N} = 1$ and
  $\lim_{m \to \infty} R_{\lambda,m,n,N} = \alpha_N$.
* `Complex.IsBoundedByOneOnDisc.norm_zero_add_mul_tsum_nsymmetric_le_one`,
  `Complex.IsUnitDiscSelfMap.norm_zero_add_mul_tsum_nsymmetric_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_add_mul_tsum_nsymmetric`,
  `Complex.IsBoundedByOneOnDisc.norm_zero_sq_add_mul_tsum_nsymmetric_le_one`,
  `Complex.IsUnitDiscSelfMap.norm_zero_sq_add_mul_tsum_nsymmetric_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_mul_tsum_nsymmetric`: sharp linear and
  quadratic $n$-symmetric coefficient Bohr inequalities.
* `Complex.bohrSparseLinearRadius_one_one_two_one`,
  `Complex.IsUnitDiscSelfMap.norm_add_tsum_even_le_one`,
  `Complex.IsUnitDiscSelfMap.norm_add_tsum_tail_le_one`,
  `Complex.IsUnitDiscSelfMap.norm_sq_add_tsum_tail_le_one`,
  `Complex.IsBoundedByOneOnDisc.tsum_nsymmetric_le_one`, and accompanying sharpness theorems.

## Source correspondence

* `BohrGHRS10.08.26.tex` (`arXiv:2608.09172v1`):
  - Theorem E (Liu–Shang–Xu, 2018, lines 294–296):
    `Complex.bohrSparseLinearRadius_one_one_two_one`,
    `Complex.IsUnitDiscSelfMap.norm_add_tsum_even_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_norm_add_tsum_even`.
  - Theorem F (Kayumov–Ponnusamy, 2017, lines 298–300):
    `Complex.bohrSparseLinearRadius_one_one_one_eq_zero`,
    `Complex.IsUnitDiscSelfMap.norm_add_tsum_tail_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_norm_add_tsum_tail`,
    `Complex.bohrSparseQuadRadius_one_one_one_eq_zero`,
    `Complex.IsUnitDiscSelfMap.norm_sq_add_tsum_tail_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_norm_sq_add_tsum_tail`.
  - Theorem G (Ali–Barnard–Solynin, 2017, lines 302–304):
    `Complex.bohrSymmetricRadius_one_eq`,
    `Complex.IsBoundedByOneOnDisc.tsum_nsymmetric_le_one`,
    `Complex.IsUnitDiscSelfMap.tsum_nsymmetric_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_tsum_nsymmetric`,
    `Complex.exists_isBoundedByOneOnDisc_one_lt_tsum_nsymmetric`.
  - Theorem 1.2 (`\label{t6}`, lines 448–450; proof lines 814–988):
    `Complex.bohrSparseLinearRadius`, `Complex.bohrSparseAsympRadius`,
    `Complex.bohrSparseQuadRadius`,
    `Complex.IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_le_one`,
    `Complex.IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_subtype_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_norm_pow_add_mul_tsum_sparse`,
    `Complex.tendsto_bohrSparseLinearRadius_atTop_N`,
    `Complex.tendsto_bohrSparseLinearRadius_atTop_m`,
    `Complex.IsUnitDiscSelfMap.norm_pow_sq_add_mul_tsum_sparse_le_one`,
    `Complex.IsUnitDiscSelfMap.norm_pow_sq_add_mul_tsum_sparse_subtype_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_norm_pow_sq_add_mul_tsum_sparse`.
  - Theorem 1.4 (`\label{t1.6}`, lines 550–552; proof lines 1008–1018):
    `Complex.bohrSymmetricRadius`,
    `Complex.not_exists_int_pos_mul_pow_sub_one_eq_zero`,
    `Complex.IsBoundedByOneOnDisc.norm_zero_add_mul_tsum_nsymmetric_le_one`,
    `Complex.IsUnitDiscSelfMap.norm_zero_add_mul_tsum_nsymmetric_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_add_mul_tsum_nsymmetric`,
    `Complex.IsBoundedByOneOnDisc.norm_zero_sq_add_mul_tsum_nsymmetric_le_one`,
    `Complex.IsUnitDiscSelfMap.norm_zero_sq_add_mul_tsum_nsymmetric_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_mul_tsum_nsymmetric`.

-/

@[expose] public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2608_09172

/-! ### Section 1: Characteristic Equations and Canonical Sharp Radii -/

section SharpRadii

private lemma sInf_Icc_mem_Ioo_and_eq_zero {g : ℝ → ℝ} (hcont : ContinuousOn g (Icc 0 1))
    (hmono : StrictMonoOn g (Icc 0 1)) (h0 : g 0 < 0) (h1 : 0 < g 1) :
    let r₀ := sInf {r ∈ Icc (0 : ℝ) 1 | 0 ≤ g r}
    r₀ ∈ Ioo 0 1 ∧ g r₀ = 0 ∧ ∀ r ∈ Icc 0 1, (g r = 0 ↔ r = r₀) ∧ (g r ≤ 0 ↔ r ≤ r₀) ∧
      (0 < g r ↔ r₀ < r) := by
  intro r₀
  have hmem0 : (0 : ℝ) ∈ Icc (g 0) (g 1) := ⟨h0.le, h1.le⟩
  obtain ⟨c, hcIcc, hgc⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont hmem0
  have hc0 : 0 < c := lt_of_le_of_ne hcIcc.1 fun h ↦ by subst h; exact h0.ne hgc
  have hc1 : c < 1 := lt_of_le_of_ne hcIcc.2 fun h ↦ by subst h; exact h1.ne' hgc
  have hset : {r ∈ Icc (0 : ℝ) 1 | 0 ≤ g r} = Icc c 1 := by
    ext r
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hr, hgr⟩
      exact ⟨(hmono.le_iff_le hcIcc hr).mp (hgc.symm ▸ hgr), hr.2⟩
    · rintro ⟨hcr, hr1⟩
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨hcIcc.1.trans hcr, hr1⟩
      exact ⟨hr, hgc ▸ hmono.monotoneOn hcIcc hr hcr⟩
  have hr₀_eq : r₀ = c := by rw [show r₀ = sInf {r ∈ Icc (0 : ℝ) 1 | 0 ≤ g r} from rfl, hset,
    csInf_Icc hc1.le]
  have hr₀Icc : r₀ ∈ Icc (0 : ℝ) 1 := hr₀_eq ▸ hcIcc
  have hgr₀ : g r₀ = 0 := hr₀_eq ▸ hgc
  refine ⟨hr₀_eq ▸ ⟨hc0, hc1⟩, hgr₀, fun r hr ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ⟨fun h ↦ hmono.injOn hr hr₀Icc (h.trans hgr₀.symm), fun h ↦ h ▸ hgr₀⟩
  · rw [← hgr₀, hmono.le_iff_le hr hr₀Icc]
  · rw [← hgr₀, hmono.lt_iff_lt hr₀Icc hr]

private lemma existsUnique_Ioo_of_strictMonoOn {g : ℝ → ℝ} (hcont : ContinuousOn g (Icc 0 1))
    (hmono : StrictMonoOn g (Icc 0 1)) (h0 : g 0 < 0) (h1 : 0 < g 1) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ g r = 0 := by
  obtain ⟨hmem, heq, hchar⟩ := sInf_Icc_mem_Ioo_and_eq_zero hcont hmono h0 h1
  exact ⟨_, ⟨hmem, heq⟩, fun r ⟨hr, hgr⟩ ↦ (hchar r ⟨hr.1.le, hr.2.le⟩).1.mp hgr⟩

private def sparseAux (c : ℝ) (m n N : ℕ) (r : ℝ) : ℝ :=
  c * r ^ (n * N) * (1 + r ^ m) - (1 - r ^ n) * (1 - r ^ m)

private lemma continuous_sparseAux (c : ℝ) (m n N : ℕ) : Continuous (sparseAux c m n N) := by
  unfold sparseAux; fun_prop

private lemma strictMonoOn_sparseAux {c : ℝ} (hc : 0 < c) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    StrictMonoOn (sparseAux c m n N) (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr
  unfold sparseAux
  have hnN : n * N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hp1 : r₁ ^ (n * N) < r₂ ^ (n * N) := pow_lt_pow_left₀ hr hr₁.1 hnN
  have hp2 : r₁ ^ m < r₂ ^ m := pow_lt_pow_left₀ hr hr₁.1 (by omega)
  have hmul1 : r₁ ^ (n * N) * (1 + r₁ ^ m) < r₂ ^ (n * N) * (1 + r₂ ^ m) :=
    (mul_lt_mul_of_pos_right hp1 (by have := pow_nonneg hr₁.1 m; linarith)).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr₂.1 _))
  have hterm1 : c * r₁ ^ (n * N) * (1 + r₁ ^ m) < c * r₂ ^ (n * N) * (1 + r₂ ^ m) := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_left hmul1 hc
  have hr₂n : r₂ ^ n ≤ 1 := pow_le_one₀ hr₂.1 hr₂.2
  have hr₂m : r₂ ^ m ≤ 1 := pow_le_one₀ hr₂.1 hr₂.2
  have hpn : r₁ ^ n ≤ r₂ ^ n := pow_le_pow_left₀ hr₁.1 hr.le n
  have hterm2 : (1 - r₂ ^ n) * (1 - r₂ ^ m) ≤ (1 - r₁ ^ n) * (1 - r₁ ^ m) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

private lemma sparseAux_zero (c : ℝ) {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    sparseAux c m n N 0 = -1 := by
  unfold sparseAux
  rw [zero_pow (Nat.mul_ne_zero (by omega) (by omega)), zero_pow (by omega), zero_pow (by omega)]
  ring

private lemma sparseAux_one (c : ℝ) (m n N : ℕ) : sparseAux c m n N 1 = 2 * c := by
  unfold sparseAux; ring

private lemma sparseLinearPoly_eq_sparseAux (lam : ℝ) (m n N : ℕ) (r : ℝ) :
    2 * lam * r ^ (n * N + m) + 2 * lam * r ^ (n * N) - r ^ (n + m) + r ^ m + r ^ n - 1 =
      sparseAux (2 * lam) m n N r := by
  unfold sparseAux; rw [pow_add, pow_add]; ring

/-- The sharp radius $R_{\lambda,m,n,N} \in (0, 1)$ for the linear sparse-coefficient Bohr
inequality $|f(z^m)| + \lambda \sum_{k=N}^\infty |a_{nk}| r^{nk} \le 1$, defined as the unique
root in `(0, 1)` of $2\lambda r^{nN+m} + 2\lambda r^{nN} - r^{n+m} + r^m + r^n - 1 = 0$. -/
noncomputable def bohrSparseLinearRadius (lam : ℝ) (m n N : ℕ) : ℝ :=
  sInf {r ∈ Icc (0 : ℝ) 1 |
    0 ≤ 2 * lam * r ^ (n * N + m) + 2 * lam * r ^ (n * N) - r ^ (n + m) + r ^ m + r ^ n - 1}

/-- Definitional expansion of `Complex.bohrSparseLinearRadius`. -/
theorem bohrSparseLinearRadius_def (lam : ℝ) (m n N : ℕ) :
    bohrSparseLinearRadius lam m n N =
      sInf {r ∈ Icc (0 : ℝ) 1 |
        0 ≤ 2 * lam * r ^ (n * N + m) + 2 * lam * r ^ (n * N) -
          r ^ (n + m) + r ^ m + r ^ n - 1} := rfl

private lemma bohrSparseLinearRadius_char {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    bohrSparseLinearRadius lam m n N ∈ Ioo 0 1 ∧
      sparseAux (2 * lam) m n N (bohrSparseLinearRadius lam m n N) = 0 ∧
      ∀ r ∈ Icc 0 1,
        (sparseAux (2 * lam) m n N r = 0 ↔ r = bohrSparseLinearRadius lam m n N) ∧
        (sparseAux (2 * lam) m n N r ≤ 0 ↔ r ≤ bohrSparseLinearRadius lam m n N) ∧
        (0 < sparseAux (2 * lam) m n N r ↔ bohrSparseLinearRadius lam m n N < r) := by
  have h2lam : 0 < 2 * lam := by linarith
  have h := sInf_Icc_mem_Ioo_and_eq_zero (continuous_sparseAux (2 * lam) m n N).continuousOn
    (strictMonoOn_sparseAux h2lam hm hn hN)
    (by rw [sparseAux_zero _ hm hn hN]; norm_num)
    (by rw [sparseAux_one]; linarith)
  rwa [show sInf {r ∈ Icc (0 : ℝ) 1 | 0 ≤ sparseAux (2 * lam) m n N r} =
      bohrSparseLinearRadius lam m n N by
    simp_rw [bohrSparseLinearRadius_def, sparseLinearPoly_eq_sparseAux]] at h

/-- For `0 < lam` and `1 ≤ m, n, N`, `bohrSparseLinearRadius lam m n N` lies strictly between `0`
and `1`. -/
theorem bohrSparseLinearRadius_mem_Ioo {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    bohrSparseLinearRadius lam m n N ∈ Ioo 0 1 :=
  (bohrSparseLinearRadius_char hlam hm hn hN).1

/-- For `0 < lam` and `1 ≤ m, n, N`, `bohrSparseLinearRadius lam m n N` satisfies the
characteristic polynomial equation
$2\lambda r^{nN+m} + 2\lambda r^{nN} - r^{n+m} + r^m + r^n - 1 = 0$. -/
theorem bohrSparseLinearRadius_eq_zero {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    2 * lam * (bohrSparseLinearRadius lam m n N) ^ (n * N + m) +
      2 * lam * (bohrSparseLinearRadius lam m n N) ^ (n * N) -
      (bohrSparseLinearRadius lam m n N) ^ (n + m) +
      (bohrSparseLinearRadius lam m n N) ^ m +
      (bohrSparseLinearRadius lam m n N) ^ n - 1 = 0 := by
  rw [sparseLinearPoly_eq_sparseAux]
  exact (bohrSparseLinearRadius_char hlam hm hn hN).2.1

/-- Existence and uniqueness of the root in `(0, 1)` of
$2\lambda r^{nN+m} + 2\lambda r^{nN} - r^{n+m} + r^m + r^n - 1 = 0$ for `0 < lam` and
`1 ≤ m, n, N`. -/
theorem existsUnique_bohrSparseLinearRadius {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧
      2 * lam * r ^ (n * N + m) + 2 * lam * r ^ (n * N) - r ^ (n + m) + r ^ m + r ^ n - 1 = 0 := by
  simp_rw [sparseLinearPoly_eq_sparseAux]
  exact existsUnique_Ioo_of_strictMonoOn (continuous_sparseAux (2 * lam) m n N).continuousOn
    (strictMonoOn_sparseAux (by linarith) hm hn hN)
    (by rw [sparseAux_zero _ hm hn hN]; norm_num)
    (by rw [sparseAux_one]; linarith)

/-- The asymptotic radius $\alpha_N \in (0, 1)$ equal to $\lim_{m \to \infty} R_{\lambda,m,n,N}$,
defined as the unique root in `(0, 1)` of $2\lambda r^{nN} + r^n - 1 = 0$. -/
noncomputable def bohrSparseAsympRadius (lam : ℝ) (n N : ℕ) : ℝ :=
  sInf {r ∈ Icc (0 : ℝ) 1 | 0 ≤ 2 * lam * r ^ (n * N) + r ^ n - 1}

/-- Definitional expansion of `Complex.bohrSparseAsympRadius`. -/
theorem bohrSparseAsympRadius_def (lam : ℝ) (n N : ℕ) :
    bohrSparseAsympRadius lam n N =
      sInf {r ∈ Icc (0 : ℝ) 1 | 0 ≤ 2 * lam * r ^ (n * N) + r ^ n - 1} := rfl

private lemma strictMonoOn_asympAux {lam : ℝ} (hlam : 0 < lam) {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) :
    StrictMonoOn (fun r : ℝ ↦ 2 * lam * r ^ (n * N) + r ^ n - 1) (Ici 0) := by
  intro r₁ hr₁ r₂ _ hr
  have hp1 : r₁ ^ (n * N) < r₂ ^ (n * N) :=
    pow_lt_pow_left₀ hr hr₁ (Nat.mul_ne_zero (by omega) (by omega))
  have hp2 : r₁ ^ n < r₂ ^ n := pow_lt_pow_left₀ hr hr₁ (by omega)
  have hm1 : 2 * lam * r₁ ^ (n * N) < 2 * lam * r₂ ^ (n * N) :=
    mul_lt_mul_of_pos_left hp1 (by linarith)
  linarith

private lemma bohrSparseAsympRadius_char {lam : ℝ} (hlam : 0 < lam) {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) :
    let g : ℝ → ℝ := fun r ↦ 2 * lam * r ^ (n * N) + r ^ n - 1
    bohrSparseAsympRadius lam n N ∈ Ioo 0 1 ∧
      g (bohrSparseAsympRadius lam n N) = 0 ∧
      ∀ r ∈ Icc 0 1,
        (g r = 0 ↔ r = bohrSparseAsympRadius lam n N) ∧
        (g r ≤ 0 ↔ r ≤ bohrSparseAsympRadius lam n N) ∧
        (0 < g r ↔ bohrSparseAsympRadius lam n N < r) := by
  have hcont : Continuous fun r : ℝ ↦ 2 * lam * r ^ (n * N) + r ^ n - 1 := by fun_prop
  exact sInf_Icc_mem_Ioo_and_eq_zero hcont.continuousOn
    ((strictMonoOn_asympAux hlam hn hN).mono Icc_subset_Ici_self)
    (by rw [zero_pow (Nat.mul_ne_zero (by omega) (by omega)), zero_pow (by omega)]; norm_num)
    (by simp only [one_pow]; linarith)

/-- For `0 < lam` and `1 ≤ n, N`, `bohrSparseAsympRadius lam n N` lies strictly between `0`
and `1`. -/
theorem bohrSparseAsympRadius_mem_Ioo {lam : ℝ} (hlam : 0 < lam) {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) :
    bohrSparseAsympRadius lam n N ∈ Ioo 0 1 :=
  (bohrSparseAsympRadius_char hlam hn hN).1

/-- For `0 < lam` and `1 ≤ n, N`, `bohrSparseAsympRadius lam n N` satisfies
$2\lambda r^{nN} + r^n - 1 = 0$. -/
theorem bohrSparseAsympRadius_eq_zero {lam : ℝ} (hlam : 0 < lam) {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) :
    2 * lam * (bohrSparseAsympRadius lam n N) ^ (n * N) +
      (bohrSparseAsympRadius lam n N) ^ n - 1 = 0 :=
  (bohrSparseAsympRadius_char hlam hn hN).2.1

/-- Existence and uniqueness of the root in `(0, 1)` of $2\lambda r^{nN} + r^n - 1 = 0$ for
`0 < lam` and `1 ≤ n, N`. -/
theorem existsUnique_bohrSparseAsympRadius {lam : ℝ} (hlam : 0 < lam) {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ 2 * lam * r ^ (n * N) + r ^ n - 1 = 0 := by
  have hcont : Continuous fun r : ℝ ↦ 2 * lam * r ^ (n * N) + r ^ n - 1 := by fun_prop
  exact existsUnique_Ioo_of_strictMonoOn hcont.continuousOn
    ((strictMonoOn_asympAux hlam hn hN).mono Icc_subset_Ici_self)
    (by rw [zero_pow (Nat.mul_ne_zero (by omega) (by omega)), zero_pow (by omega)]; norm_num)
    (by simp only [one_pow]; linarith)

/-- The sharp radius $R'_{\lambda,m,n,N} \in (0, 1)$ for the quadratic sparse-coefficient Bohr
inequality $|f(z^m)|^2 + \lambda \sum_{k=N}^\infty |a_{nk}| r^{nk} \le 1$, defined as the unique
root in `(0, 1)` of $\lambda r^{nN}(1 + r^m) - (1 - r^n)(1 - r^m) = 0$. -/
noncomputable def bohrSparseQuadRadius (lam : ℝ) (m n N : ℕ) : ℝ :=
  sInf {r ∈ Icc (0 : ℝ) 1 | 0 ≤ lam * r ^ (n * N) * (1 + r ^ m) - (1 - r ^ n) * (1 - r ^ m)}

/-- Definitional expansion of `Complex.bohrSparseQuadRadius`. -/
theorem bohrSparseQuadRadius_def (lam : ℝ) (m n N : ℕ) :
    bohrSparseQuadRadius lam m n N =
      sInf {r ∈ Icc (0 : ℝ) 1 |
        0 ≤ lam * r ^ (n * N) * (1 + r ^ m) - (1 - r ^ n) * (1 - r ^ m)} := rfl

private lemma bohrSparseQuadRadius_char {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    bohrSparseQuadRadius lam m n N ∈ Ioo 0 1 ∧
      sparseAux lam m n N (bohrSparseQuadRadius lam m n N) = 0 ∧
      ∀ r ∈ Icc 0 1,
        (sparseAux lam m n N r = 0 ↔ r = bohrSparseQuadRadius lam m n N) ∧
        (sparseAux lam m n N r ≤ 0 ↔ r ≤ bohrSparseQuadRadius lam m n N) ∧
        (0 < sparseAux lam m n N r ↔ bohrSparseQuadRadius lam m n N < r) :=
  sInf_Icc_mem_Ioo_and_eq_zero (g := sparseAux lam m n N)
    (continuous_sparseAux lam m n N).continuousOn
    (strictMonoOn_sparseAux hlam hm hn hN)
    (by rw [sparseAux_zero _ hm hn hN]; norm_num)
    (by rw [sparseAux_one]; linarith)

/-- For `0 < lam` and `1 ≤ m, n, N`, `bohrSparseQuadRadius lam m n N` lies strictly between `0`
and `1`. -/
theorem bohrSparseQuadRadius_mem_Ioo {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    bohrSparseQuadRadius lam m n N ∈ Ioo 0 1 :=
  (bohrSparseQuadRadius_char hlam hm hn hN).1

/-- For `0 < lam` and `1 ≤ m, n, N`, `bohrSparseQuadRadius lam m n N` satisfies
$\lambda r^{nN}(1 + r^m) - (1 - r^n)(1 - r^m) = 0$. -/
theorem bohrSparseQuadRadius_eq_zero {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    lam * (bohrSparseQuadRadius lam m n N) ^ (n * N) * (1 + (bohrSparseQuadRadius lam m n N) ^ m) -
      (1 - (bohrSparseQuadRadius lam m n N) ^ n) *
        (1 - (bohrSparseQuadRadius lam m n N) ^ m) = 0 :=
  (bohrSparseQuadRadius_char hlam hm hn hN).2.1

/-- Existence and uniqueness of the root in `(0, 1)` of
$\lambda r^{nN}(1 + r^m) - (1 - r^n)(1 - r^m) = 0$ for `0 < lam` and `1 ≤ m, n, N`. -/
theorem existsUnique_bohrSparseQuadRadius {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧
      lam * r ^ (n * N) * (1 + r ^ m) - (1 - r ^ n) * (1 - r ^ m) = 0 :=
  existsUnique_Ioo_of_strictMonoOn (g := sparseAux lam m n N)
    (continuous_sparseAux lam m n N).continuousOn
    (strictMonoOn_sparseAux hlam hm hn hN)
    (by rw [sparseAux_zero _ hm hn hN]; norm_num)
    (by rw [sparseAux_one]; linarith)

/-- The sharp radius $R_{\lambda,n} = (1 / (2\lambda + 1))^{1/n}$ for the linear $n$-symmetric
coefficient Bohr inequality $|a_0| + \lambda \sum_{k=1}^\infty |a_{nk}| r^{nk} \le 1$. -/
noncomputable def bohrSymmetricRadius (lam : ℝ) (n : ℕ) : ℝ :=
  (1 / (2 * lam + 1)) ^ (1 / (n : ℝ))

/-- Definitional expansion of `Complex.bohrSymmetricRadius`. -/
theorem bohrSymmetricRadius_def (lam : ℝ) (n : ℕ) :
    bohrSymmetricRadius lam n = (1 / (2 * lam + 1)) ^ (1 / (n : ℝ)) := rfl

/-- For `0 < lam` and `1 ≤ n`, `bohrSymmetricRadius lam n` lies strictly between `0` and `1`. -/
theorem bohrSymmetricRadius_mem_Ioo {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    bohrSymmetricRadius lam n ∈ Ioo 0 1 := by
  rw [bohrSymmetricRadius_def]
  have hden : 1 < 2 * lam + 1 := by linarith
  have hbase0 : 0 < 1 / (2 * lam + 1) := by positivity
  have hbase1 : 1 / (2 * lam + 1) < 1 := (div_lt_one (by positivity)).mpr hden
  have hexp : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  exact ⟨Real.rpow_pos_of_pos hbase0 _, Real.rpow_lt_one hbase0.le hbase1 hexp⟩

/-- For `0 < lam` and `1 ≤ n`, `bohrSymmetricRadius lam n` satisfies $(2\lambda + 1) r^n - 1 = 0$.
-/
theorem bohrSymmetricRadius_pow_eq {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    (2 * lam + 1) * (bohrSymmetricRadius lam n) ^ n - 1 = 0 := by
  have hden : (0 : ℝ) < 2 * lam + 1 := by positivity
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bohrSymmetricRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hnne, Real.rpow_one]
  field_simp [hden.ne']
  ring

/-- For `0 < lam` and `1 ≤ n`, `bohrSymmetricRadius lam n` is the unique positive real root of
$(2\lambda + 1) r^n - 1 = 0$. -/
theorem existsUnique_bohrSymmetricRadius {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    ∃! r : ℝ, 0 < r ∧ (2 * lam + 1) * r ^ n - 1 = 0 := by
  refine ⟨bohrSymmetricRadius lam n,
    ⟨(bohrSymmetricRadius_mem_Ioo hlam hn).1, bohrSymmetricRadius_pow_eq hlam hn⟩,
    fun r ⟨hr, heq⟩ ↦ ?_⟩
  have hden : (2 * lam + 1 : ℝ) ≠ 0 := by positivity
  have hpow : r ^ n = (bohrSymmetricRadius lam n) ^ n :=
    mul_left_cancel₀ hden (by linarith [bohrSymmetricRadius_pow_eq hlam hn])
  exact (pow_left_inj₀ hr.le (bohrSymmetricRadius_mem_Ioo hlam hn).1.le (by omega)).mp hpow

/-- No positive integer $k$ satisfies $(2\lambda + 1) k^n - 1 = 0$ when $\lambda > 0$. -/
theorem not_exists_int_pos_mul_pow_sub_one_eq_zero {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ¬ ∃ k : ℤ, 0 < k ∧ (2 * lam + 1) * (k : ℝ) ^ n - 1 = 0 := by
  rintro ⟨k, hk, heq⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : (1 : ℝ) ≤ (k : ℝ) ^ n := one_le_pow₀ hk1
  have hmul : 2 * lam + 1 ≤ (2 * lam + 1) * (k : ℝ) ^ n :=
    le_mul_of_one_le_right (by positivity) hpow
  linarith

end SharpRadii

/-! ### Section 2: Sparse Radial Series and Power-Precomposed Extremals -/

section SparseHelpers

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1`, `1 ≤ n`, and `|r| < 1`, the sparse radial
Maclaurin series `fun k ↦ ‖taylorCoeffAtZero f (n * (k + N))‖ * r ^ (n * (k + N))` is summable. -/
theorem summable_norm_taylorCoeffAtZero_sparse {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f (n * (k + N))‖ * r ^ (n * (k + N)) := by
  have hinj : Function.Injective (fun k : ℕ ↦ n * (k + N)) := fun k₁ k₂ h ↦
    Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hn h)
  exact (summable_norm_taylorCoeffAtZero_mul_pow hf hr).comp_injective hinj

/-- Equivalence between `ℕ`-shifted indexing `k + N` and subtype indexing `{k : ℕ // N ≤ k}` for
sparse radial Maclaurin series. -/
theorem tsum_norm_taylorCoeffAtZero_sparse_subtype_eq (f : ℂ → ℂ) (n N : ℕ) (r : ℝ) :
    (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + N))‖ * r ^ (n * (k + N))) =
      ∑' k : {k : ℕ // N ≤ k}, ‖taylorCoeffAtZero f (n * k.1)‖ * r ^ (n * k.1) := by
  let e : ℕ ≃ {k : ℕ // N ≤ k} :=
    { toFun := fun k ↦ ⟨k + N, Nat.le_add_left N k⟩
      invFun := fun k ↦ k.1 - N
      left_inv := fun k ↦ Nat.add_sub_cancel k N
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2) }
  exact Equiv.tsum_eq e fun k : {k : ℕ // N ≤ k} ↦
    ‖taylorCoeffAtZero f (n * k.1)‖ * r ^ (n * k.1)

private lemma exists_mem_Ioo_zero_one_pos {P : ℝ → ℝ} (hcont : Continuous P) (h1 : 0 < P 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1, 0 < P a := by
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot 1
  have hev1 : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Ioo (0 : ℝ) 1 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)
  have hev2 : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < P a :=
    (hcont.continuousAt.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hPa⟩ := (hev1.and hev2).exists
  exact ⟨a, ha, hPa⟩

private lemma tsum_norm_taylorCoeffAtZero_sparse_le {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + N))‖ * r ^ (n * (k + N))) ≤
      (1 - ‖f 0‖ ^ 2) * r ^ (n * N) / (1 - r ^ n) := by
  have hrn0 : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hrn1 : r ^ n < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hs := summable_norm_taylorCoeffAtZero_sparse hf.1 hn N (by rwa [abs_of_nonneg hr0])
  have hgeom : Summable fun k : ℕ ↦ ((1 - ‖f 0‖ ^ 2) * r ^ (n * N)) * (r ^ n) ^ k :=
    (summable_geometric_of_lt_one hrn0 hrn1).mul_left _
  refine (hs.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
  · have hidx : 1 ≤ n * (k + N) := Nat.mul_pos hn (by omega)
    have hw := hf.norm_taylorCoeffAtZero_le hidx
    have hpow : r ^ (n * (k + N)) = r ^ (n * N) * (r ^ n) ^ k := by
      rw [show n * (k + N) = n * N + n * k by ring, pow_add, pow_mul r n k]
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (pow_nonneg hr0 (n * N))) (pow_nonneg hrn0 k)
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hrn0 hrn1, div_eq_mul_inv]

private lemma taylorCoeffAtZero_eq_of_hasSum_local {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) (k : ℕ) :
    taylorCoeffAtZero f k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <| h.mono fun z hz ↦ by
    rw [zero_add]; exact hz.congr_fun fun m ↦ by simp [p, mul_comm]
  simpa [p, taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

private lemma taylorCoeffAtZero_comp_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    taylorCoeffAtZero (fun z ↦ f (z ^ n)) j =
      if n ∣ j then taylorCoeffAtZero f (j / n) else 0 := by
  let c : ℕ → ℂ := fun m ↦ if n ∣ m then taylorCoeffAtZero f (m / n) else 0
  refine taylorCoeffAtZero_eq_of_hasSum_local (c := c) ?_ j
  filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hzn : z ^ n ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  have hsum := hasSum_taylorCoeffAtZero_mul_pow hf hzn
  have hinj : Function.Injective (fun k : ℕ ↦ n * k) := mul_right_injective₀ (by omega)
  refine (hinj.hasSum_iff ?_).mp (hsum.congr_fun fun k ↦ ?_)
  · intro m hm
    have hndvd : ¬ (n ∣ m) := fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩
    simp [c, hndvd]
  · simp [c, Nat.mul_div_right _ hn, pow_mul]

private lemma sparseExtremal_eval_and_tsum {a r : ℝ} (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (m : ℕ) {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    let g : ℂ → ℂ := fun w ↦ bohrExtremal a ((-1 : ℂ) * w)
    IsUnitDiscSelfMap g ∧ ‖(r : ℂ)‖ = r ∧
      ‖g ((r : ℂ) ^ m)‖ = (a + r ^ m) / (1 + a * r ^ m) ∧
      (∑' k : ℕ, ‖taylorCoeffAtZero g (n * (k + N))‖ * r ^ (n * (k + N))) =
        (1 - a ^ 2) * a ^ (n * N - 1) * r ^ (n * N) / (1 - a ^ n * r ^ n) := by
  intro g
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hr0, hr1⟩ := hr
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hg_self : IsUnitDiscSelfMap g :=
    (isUnitDiscSelfMap_bohrExtremal ha_abs).comp_mul (by simp)
  have hr_norm : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr0.le
  have hg_val : ‖g ((r : ℂ) ^ m)‖ = (a + r ^ m) / (1 + a * r ^ m) := by
    have hpos_num : 0 ≤ a + r ^ m := add_nonneg ha0.le (pow_nonneg hr0.le m)
    have hpos_den : 0 < 1 + a * r ^ m := by positivity
    have heq : g ((r : ℂ) ^ m) = (((a + r ^ m) / (1 + a * r ^ m) : ℝ) : ℂ) := by
      simp only [g, bohrExtremal_apply, neg_one_mul]
      push_cast
      rw [sub_neg_eq_add, mul_neg, sub_neg_eq_add]
    rw [heq, Complex.norm_of_nonneg (div_nonneg hpos_num hpos_den.le)]
  have hg_tsum : (∑' k : ℕ, ‖taylorCoeffAtZero g (n * (k + N))‖ * r ^ (n * (k + N))) =
      (1 - a ^ 2) * a ^ (n * N - 1) * r ^ (n * N) / (1 - a ^ n * r ^ n) := by
    have hanrn0 : 0 ≤ a ^ n * r ^ n := by positivity
    have hanrn1 : a ^ n * r ^ n < 1 := by
      rw [← mul_pow]
      exact pow_lt_one₀ (mul_nonneg ha0.le hr0.le)
        ((mul_lt_of_lt_one_right ha0 hr1).trans ha1) (by omega)
    have hnN_pos : 1 ≤ n * N := Nat.mul_pos hn hN
    have hterm : ∀ k : ℕ, ‖taylorCoeffAtZero g (n * (k + N))‖ * r ^ (n * (k + N)) =
        ((1 - a ^ 2) * a ^ (n * N - 1) * r ^ (n * N)) * (a ^ n * r ^ n) ^ k := fun k ↦ by
      have hmul : n * (k + N) = n * N + n * k := by ring
      have hidx : n * (k + N) = (n * N - 1 + n * k) + 1 := by omega
      rw [taylorCoeffAtZero_comp_mul (isUnitDiscSelfMap_bohrExtremal ha_abs).1 (by simp),
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hidx,
        norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0.le, ha1⟩,
        ← hidx, pow_add a (n * N - 1) (n * k), pow_mul a n k,
        hmul, pow_add r (n * N) (n * k), pow_mul r n k, mul_pow (a ^ n) (r ^ n) k]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hanrn0 hanrn1, div_eq_mul_inv]
  exact ⟨hg_self, hr_norm, hg_val, hg_tsum⟩

end SparseHelpers

/-! ### Section 3: Sparse-Coefficient Bohr Inequalities, Sharpness, and Limits -/

section SparseBohr

/-- **Linear sparse-coefficient Bohr inequality**: for any holomorphic unit-disc self-map `f`,
`0 < lam`, `1 ≤ m, n, N`, and `‖z‖ ≤ bohrSparseLinearRadius lam m n N`,
`‖f (z ^ m)‖ + lam * ∑' k, ‖taylorCoeffAtZero f (n * (k + N))‖ * ‖z‖ ^ (n * (k + N)) ≤ 1`. -/
theorem IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) {z : ℂ}
    (hr : ‖z‖ ≤ bohrSparseLinearRadius lam m n N) :
    ‖f (z ^ m)‖ +
      lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + N))‖ * ‖z‖ ^ (n * (k + N))) ≤ 1 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hR := bohrSparseLinearRadius_mem_Ioo hlam hm hn hN
  have hr1 : r < 1 := hr.trans_lt hR.2
  have hzm : z ^ m ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ hr0 hr1 (by omega)
  have hsp : ‖f (z ^ m)‖ ≤ (r ^ m + ‖f 0‖) / (1 + r ^ m * ‖f 0‖) := by
    simpa only [norm_pow] using hf.norm_apply_le hzm
  have htail := tsum_norm_taylorCoeffAtZero_sparse_le hf.isBoundedByOneOnDisc hn hN hr0 hr1
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg (f 0)
  have hx1 : x < 1 := hf.norm_apply_zero_lt_one
  have hψ : sparseAux (2 * lam) m n N r ≤ 0 :=
    ((bohrSparseLinearRadius_char hlam hm hn hN).2.2 r ⟨hr0, hr1.le⟩).2.1.mpr hr
  unfold sparseAux at hψ
  have hrn1 : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hden1 : 0 < 1 + r ^ m * x := by positivity
  have hrm_le : 1 + x * r ^ m ≤ 1 + r ^ m := by
    have := pow_nonneg hr0 m; nlinarith
  have hprod : lam * r ^ (n * N) * (1 + x) * (1 + x * r ^ m) ≤ (1 - r ^ n) * (1 - r ^ m) := by
    have h1 : lam * r ^ (n * N) * (1 + x) ≤ 2 * lam * r ^ (n * N) := by
      calc lam * r ^ (n * N) * (1 + x)
          ≤ lam * r ^ (n * N) * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hlam.le (pow_nonneg hr0 _))
        _ = 2 * lam * r ^ (n * N) := by ring
    have h2 : lam * r ^ (n * N) * (1 + x) * (1 + x * r ^ m) ≤
        (2 * lam * r ^ (n * N)) * (1 + r ^ m) :=
      mul_le_mul h1 hrm_le (by positivity) (by positivity)
    linarith
  have hnum : 0 ≤ (1 - x) * ((1 - r ^ n) * (1 - r ^ m) -
      lam * r ^ (n * N) * (1 + x) * (1 + x * r ^ m)) :=
    mul_nonneg (by linarith) (by linarith)
  have hcomb : (r ^ m + x) / (1 + r ^ m * x) +
      lam * ((1 - x ^ 2) * r ^ (n * N) / (1 - r ^ n)) ≤ 1 := by
    rw [← sub_nonneg]
    have hident : 1 - ((r ^ m + x) / (1 + r ^ m * x) +
        lam * ((1 - x ^ 2) * r ^ (n * N) / (1 - r ^ n))) =
        (1 - x) * ((1 - r ^ n) * (1 - r ^ m) -
          lam * r ^ (n * N) * (1 + x) * (1 + x * r ^ m)) /
          ((1 + r ^ m * x) * (1 - r ^ n)) := by
      field_simp [hden1.ne', hrn1.ne']; ring
    rw [hident]
    exact div_nonneg hnum (mul_pos hden1 hrn1).le
  linarith [mul_le_mul_of_nonneg_left htail hlam.le]

/-- Subtype-indexed (`{k : ℕ // N ≤ k}`) form of
`Complex.IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_le_one`. -/
theorem IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_subtype_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) {z : ℂ}
    (hr : ‖z‖ ≤ bohrSparseLinearRadius lam m n N) :
    ‖f (z ^ m)‖ +
      lam * (∑' k : {k : ℕ // N ≤ k}, ‖taylorCoeffAtZero f (n * k.1)‖ * ‖z‖ ^ (n * k.1)) ≤ 1 := by
  rw [← tsum_norm_taylorCoeffAtZero_sparse_subtype_eq]
  exact IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_le_one hf hlam hm hn hN hr

/-- **Sharpness of `bohrSparseLinearRadius`**: for every radius `r` with
`bohrSparseLinearRadius lam m n N < r < 1`, there exist a holomorphic unit-disc self-map `f` and
`z : ℂ` with `‖z‖ = r` violating the linear sparse Bohr inequality. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_pow_add_mul_tsum_sparse
    {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : ℝ} (hr0 : bohrSparseLinearRadius lam m n N < r) (hr1 : r < 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < ‖f (z ^ m)‖ +
        lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + N))‖ * r ^ (n * (k + N))) := by
  have hR := bohrSparseLinearRadius_mem_Ioo hlam hm hn hN
  have hrpos : 0 < r := hR.1.trans hr0
  have hrIoo : r ∈ Ioo 0 1 := ⟨hrpos, hr1⟩
  have hψr : 0 < sparseAux (2 * lam) m n N r :=
    ((bohrSparseLinearRadius_char hlam hm hn hN).2.2 r ⟨hrpos.le, hr1.le⟩).2.2.mpr hr0
  let P : ℝ → ℝ := fun a ↦
    lam * (1 + a) * a ^ (n * N - 1) * r ^ (n * N) * (1 + a * r ^ m) -
      (1 - a ^ n * r ^ n) * (1 - r ^ m)
  have hP_cont : Continuous P := by fun_prop
  have hP1 : 0 < P 1 := by
    have heq : P 1 = sparseAux (2 * lam) m n N r := by unfold P sparseAux; ring
    rwa [heq]
  obtain ⟨a, ha, hPa⟩ := exists_mem_Ioo_zero_one_pos hP_cont hP1
  obtain ⟨hg_self, hr_norm, hg_val, hg_tsum⟩ :=
    sparseExtremal_eval_and_tsum ha hrIoo m hn hN
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨_, (r : ℂ), hg_self, hr_norm, ?_⟩
  rw [hg_val, hg_tsum, ← sub_pos]
  have hden1 : 0 < 1 + a * r ^ m := by positivity
  have hden2 : 0 < 1 - a ^ n * r ^ n := by
    rw [sub_pos, ← mul_pow]
    exact pow_lt_one₀ (mul_nonneg ha0.le hrpos.le)
      ((mul_lt_of_lt_one_right ha0 hr1).trans ha1) (by omega)
  have hident : (a + r ^ m) / (1 + a * r ^ m) +
      lam * ((1 - a ^ 2) * a ^ (n * N - 1) * r ^ (n * N) / (1 - a ^ n * r ^ n)) - 1 =
      (1 - a) * P a / ((1 + a * r ^ m) * (1 - a ^ n * r ^ n)) := by
    dsimp only [P]
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hident]
  exact div_pos (mul_pos (sub_pos.mpr ha1) hPa) (mul_pos hden1 hden2)

/-- **Asymptotic limit as $N \to \infty$**: for `0 < lam` and `1 ≤ m, n`,
`lim_{N → ∞} bohrSparseLinearRadius lam m n N = 1`. -/
theorem tendsto_bohrSparseLinearRadius_atTop_N {lam : ℝ} (hlam : 0 < lam) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Tendsto (fun N ↦ bohrSparseLinearRadius lam m n N) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set r₀ : ℝ := max (1 / 2) a
    have hr₀0 : 0 < r₀ := by positivity
    have hr₀1 : r₀ < 1 := max_lt (by norm_num) ha
    have har₀ : a ≤ r₀ := le_max_right _ _
    have hr₀n : r₀ ^ n < 1 := pow_lt_one₀ hr₀0.le hr₀1 (by omega)
    have hr₀m : r₀ ^ m < 1 := pow_lt_one₀ hr₀0.le hr₀1 (by omega)
    have hpos : 0 < (1 - r₀ ^ n) * (1 - r₀ ^ m) :=
      mul_pos (sub_pos.mpr hr₀n) (sub_pos.mpr hr₀m)
    have hlim : Tendsto (fun N : ℕ ↦ 2 * lam * (r₀ ^ n) ^ N * (1 + r₀ ^ m)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hr₀0.le n) hr₀n).const_mul
        (2 * lam)).mul_const (1 + r₀ ^ m)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hpos)] with N hN hlt
    have hψ : sparseAux (2 * lam) m n N r₀ < 0 := by
      unfold sparseAux; rw [pow_mul]; linarith
    have hchar := (bohrSparseLinearRadius_char hlam hm hn hN).2.2 r₀ ⟨hr₀0.le, hr₀1.le⟩
    exact har₀.trans_lt (lt_of_le_of_ne (hchar.2.1.mp hψ.le) fun heq ↦ hψ.ne (hchar.1.mpr heq))
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (bohrSparseLinearRadius_mem_Ioo hlam hm hn hN).2.trans hb

/-- For `0 < lam` and `1 ≤ m, n, N`, `bohrSparseLinearRadius lam m n N` is strictly bounded above
by `bohrSparseAsympRadius lam n N`. -/
theorem bohrSparseLinearRadius_lt_bohrSparseAsympRadius {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    bohrSparseLinearRadius lam m n N < bohrSparseAsympRadius lam n N := by
  set α := bohrSparseAsympRadius lam n N
  have hα := bohrSparseAsympRadius_mem_Ioo hlam hn hN
  have hα_eq := bohrSparseAsympRadius_eq_zero hlam hn hN
  have hψα : 0 < sparseAux (2 * lam) m n N α := by
    have hid : sparseAux (2 * lam) m n N α = 2 * (1 - α ^ n) * α ^ m := by
      unfold sparseAux; linear_combination (1 + α ^ m) * hα_eq
    rw [hid]
    exact mul_pos (mul_pos zero_lt_two (sub_pos.mpr (pow_lt_one₀ hα.1.le hα.2 (by omega))))
      (pow_pos hα.1 m)
  exact ((bohrSparseLinearRadius_char hlam hm hn hN).2.2 α ⟨hα.1.le, hα.2.le⟩).2.2.mp hψα

/-- **Asymptotic limit as $m \to \infty$**: for `0 < lam` and `1 ≤ n, N`,
`lim_{m → ∞} bohrSparseLinearRadius lam m n N = bohrSparseAsympRadius lam n N`. -/
theorem tendsto_bohrSparseLinearRadius_atTop_m {lam : ℝ} (hlam : 0 < lam) {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) :
    Tendsto (fun m ↦ bohrSparseLinearRadius lam m n N) atTop
      (𝓝 (bohrSparseAsympRadius lam n N)) := by
  set α := bohrSparseAsympRadius lam n N
  have hα := bohrSparseAsympRadius_mem_Ioo hlam hn hN
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set r₀ : ℝ := max (α / 2) a
    have hr₀0 : 0 < r₀ := lt_of_lt_of_le (half_pos hα.1) (le_max_left _ _)
    have hr₀α : r₀ < α := max_lt (half_lt_self hα.1) ha
    have hr₀1 : r₀ < 1 := hr₀α.trans hα.2
    have har₀ : a ≤ r₀ := le_max_right _ _
    have hg_neg : 2 * lam * r₀ ^ (n * N) + r₀ ^ n - 1 < 0 := by
      have hchar := (bohrSparseAsympRadius_char hlam hn hN).2.2 r₀ ⟨hr₀0.le, hr₀1.le⟩
      by_contra! hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact hr₀α.ne (hchar.1.mp heq.symm)
      · exact (hr₀α.trans (hchar.2.2.mp hgt)).false
    have hlim : Tendsto (fun m : ℕ ↦ 2 * lam * r₀ ^ (n * N) * (1 + r₀ ^ m) -
        (1 - r₀ ^ n) * (1 - r₀ ^ m)) atTop (𝓝 (2 * lam * r₀ ^ (n * N) + r₀ ^ n - 1)) := by
      have hp0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀0.le hr₀1
      have htarget : 2 * lam * r₀ ^ (n * N) * (1 + 0) - (1 - r₀ ^ n) * (1 - 0) =
          2 * lam * r₀ ^ (n * N) + r₀ ^ n - 1 := by ring
      rw [← htarget]
      exact ((tendsto_const_nhds.add hp0).const_mul _).sub
        ((tendsto_const_nhds.sub hp0).const_mul _)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds (by linarith :
        2 * lam * r₀ ^ (n * N) + r₀ ^ n - 1 < 0))] with m hm hlt
    have hψ : sparseAux (2 * lam) m n N r₀ < 0 := hlt
    have hchar := (bohrSparseLinearRadius_char hlam hm hn hN).2.2 r₀ ⟨hr₀0.le, hr₀1.le⟩
    exact har₀.trans_lt (lt_of_le_of_ne (hchar.2.1.mp hψ.le) fun heq ↦ hψ.ne (hchar.1.mpr heq))
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (bohrSparseLinearRadius_lt_bohrSparseAsympRadius hlam hm hn hN).trans hb

/-- **Quadratic sparse-coefficient Bohr inequality**: for any holomorphic unit-disc self-map `f`,
`0 < lam`, `1 ≤ m, n, N`, and `‖z‖ ≤ bohrSparseQuadRadius lam m n N`,
`‖f (z ^ m)‖ ^ 2 + lam * ∑' k, ‖taylorCoeffAtZero f (n * (k + N))‖ * ‖z‖ ^ (n * (k + N)) ≤ 1`. -/
theorem IsUnitDiscSelfMap.norm_pow_sq_add_mul_tsum_sparse_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) {z : ℂ}
    (hr : ‖z‖ ≤ bohrSparseQuadRadius lam m n N) :
    ‖f (z ^ m)‖ ^ 2 +
      lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + N))‖ * ‖z‖ ^ (n * (k + N))) ≤ 1 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hR := bohrSparseQuadRadius_mem_Ioo hlam hm hn hN
  have hr1 : r < 1 := hr.trans_lt hR.2
  have hzm : z ^ m ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ hr0 hr1 (by omega)
  have hsp : ‖f (z ^ m)‖ ≤ (r ^ m + ‖f 0‖) / (1 + r ^ m * ‖f 0‖) := by
    simpa only [norm_pow] using hf.norm_apply_le hzm
  have hsp_sq : ‖f (z ^ m)‖ ^ 2 ≤ ((r ^ m + ‖f 0‖) / (1 + r ^ m * ‖f 0‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsp 2
  have htail := tsum_norm_taylorCoeffAtZero_sparse_le hf.isBoundedByOneOnDisc hn hN hr0 hr1
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg (f 0)
  have hx1 : x < 1 := hf.norm_apply_zero_lt_one
  have hψ : sparseAux lam m n N r ≤ 0 :=
    ((bohrSparseQuadRadius_char hlam hm hn hN).2.2 r ⟨hr0, hr1.le⟩).2.1.mpr hr
  unfold sparseAux at hψ
  have hrn1 : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hden1 : 0 < 1 + r ^ m * x := by positivity
  have hsq_le : (1 + r ^ m * x) ^ 2 ≤ (1 + r ^ m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by have := pow_nonneg hr0 m; nlinarith) 2
  have hprod : lam * r ^ (n * N) * (1 + r ^ m * x) ^ 2 ≤
      (1 - r ^ n) * (1 - r ^ m) * (1 + r ^ m) := by
    have h1 : lam * r ^ (n * N) * (1 + r ^ m * x) ^ 2 ≤ lam * r ^ (n * N) * (1 + r ^ m) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have h2 : lam * r ^ (n * N) * (1 + r ^ m) ^ 2 ≤ (1 - r ^ n) * (1 - r ^ m) * (1 + r ^ m) := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans h2
  have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hcomb : ((r ^ m + x) / (1 + r ^ m * x)) ^ 2 +
      lam * ((1 - x ^ 2) * r ^ (n * N) / (1 - r ^ n)) ≤ 1 := by
    rw [← sub_nonneg]
    have hident : 1 - (((r ^ m + x) / (1 + r ^ m * x)) ^ 2 +
        lam * ((1 - x ^ 2) * r ^ (n * N) / (1 - r ^ n))) =
        (1 - x ^ 2) * ((1 - r ^ n) * (1 - r ^ m) * (1 + r ^ m) -
          lam * r ^ (n * N) * (1 + r ^ m * x) ^ 2) /
          ((1 + r ^ m * x) ^ 2 * (1 - r ^ n)) := by
      field_simp [hden1.ne', hrn1.ne']; ring
    rw [hident]
    exact div_nonneg (mul_nonneg h1x2 (by linarith)) (mul_pos (sq_pos_of_pos hden1) hrn1).le
  linarith [mul_le_mul_of_nonneg_left htail hlam.le]

/-- Subtype-indexed (`{k : ℕ // N ≤ k}`) form of
`Complex.IsUnitDiscSelfMap.norm_pow_sq_add_mul_tsum_sparse_le_one`. -/
theorem IsUnitDiscSelfMap.norm_pow_sq_add_mul_tsum_sparse_subtype_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N) {z : ℂ}
    (hr : ‖z‖ ≤ bohrSparseQuadRadius lam m n N) :
    ‖f (z ^ m)‖ ^ 2 +
      lam * (∑' k : {k : ℕ // N ≤ k}, ‖taylorCoeffAtZero f (n * k.1)‖ * ‖z‖ ^ (n * k.1)) ≤ 1 := by
  rw [← tsum_norm_taylorCoeffAtZero_sparse_subtype_eq]
  exact IsUnitDiscSelfMap.norm_pow_sq_add_mul_tsum_sparse_le_one hf hlam hm hn hN hr

/-- **Sharpness of `bohrSparseQuadRadius`**: for every radius `r` with
`bohrSparseQuadRadius lam m n N < r < 1`, there exist a holomorphic unit-disc self-map `f` and
`z : ℂ` with `‖z‖ = r` violating the quadratic sparse Bohr inequality. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_pow_sq_add_mul_tsum_sparse
    {lam : ℝ} (hlam : 0 < lam) {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : ℝ} (hr0 : bohrSparseQuadRadius lam m n N < r) (hr1 : r < 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < ‖f (z ^ m)‖ ^ 2 +
        lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + N))‖ * r ^ (n * (k + N))) := by
  have hR := bohrSparseQuadRadius_mem_Ioo hlam hm hn hN
  have hrpos : 0 < r := hR.1.trans hr0
  have hrIoo : r ∈ Ioo 0 1 := ⟨hrpos, hr1⟩
  have hψr : 0 < sparseAux lam m n N r :=
    ((bohrSparseQuadRadius_char hlam hm hn hN).2.2 r ⟨hrpos.le, hr1.le⟩).2.2.mpr hr0
  let Q : ℝ → ℝ := fun a ↦
    lam * a ^ (n * N - 1) * r ^ (n * N) * (1 + a * r ^ m) ^ 2 -
      (1 - a ^ n * r ^ n) * (1 - r ^ m) * (1 + r ^ m)
  have hQ_cont : Continuous Q := by fun_prop
  have hQ1 : 0 < Q 1 := by
    have heq : Q 1 = (1 + r ^ m) * sparseAux lam m n N r := by unfold Q sparseAux; ring
    rw [heq]
    exact mul_pos (by positivity) hψr
  obtain ⟨a, ha, hQa⟩ := exists_mem_Ioo_zero_one_pos hQ_cont hQ1
  obtain ⟨hg_self, hr_norm, hg_val, hg_tsum⟩ :=
    sparseExtremal_eval_and_tsum ha hrIoo m hn hN
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨_, (r : ℂ), hg_self, hr_norm, ?_⟩
  rw [hg_val, hg_tsum, ← sub_pos]
  have hden1 : 0 < 1 + a * r ^ m := by positivity
  have hden2 : 0 < 1 - a ^ n * r ^ n := by
    rw [sub_pos, ← mul_pow]
    exact pow_lt_one₀ (mul_nonneg ha0.le hrpos.le)
      ((mul_lt_of_lt_one_right ha0 hr1).trans ha1) (by omega)
  have hident : ((a + r ^ m) / (1 + a * r ^ m)) ^ 2 +
      lam * ((1 - a ^ 2) * a ^ (n * N - 1) * r ^ (n * N) / (1 - a ^ n * r ^ n)) - 1 =
      (1 - a ^ 2) * Q a / ((1 + a * r ^ m) ^ 2 * (1 - a ^ n * r ^ n)) := by
    dsimp only [Q]
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hident]
  exact div_pos (mul_pos (by nlinarith) hQa) (mul_pos (sq_pos_of_pos hden1) hden2)

end SparseBohr

/-! ### Section 4: $n$-Symmetric Coefficient Bohr Inequalities and Sharpness -/

section SymmetricBohr

/-- **Linear $n$-symmetric coefficient Bohr inequality (`IsBoundedByOneOnDisc`)**: for
`f` holomorphic and bounded by `1` on `Metric.ball (0 : ℂ) 1`, `0 < lam`, `1 ≤ n`, and
`0 ≤ r ≤ bohrSymmetricRadius lam n`,
`‖f 0‖ + lam * ∑' k, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1)) ≤ 1`. -/
theorem IsBoundedByOneOnDisc.norm_zero_add_mul_tsum_nsymmetric_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ bohrSymmetricRadius lam n) :
    ‖f 0‖ + lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1))) ≤ 1 := by
  have hR := bohrSymmetricRadius_mem_Ioo hlam hn
  have hr1 : r < 1 := hr.trans_lt hR.2
  have htail := tsum_norm_taylorCoeffAtZero_sparse_le hf hn le_rfl hr0 hr1
  have hrn_le : r ^ n ≤ (bohrSymmetricRadius lam n) ^ n := pow_le_pow_left₀ hr0 hr n
  have hpow : (2 * lam + 1) * r ^ n ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hrn_le (by positivity : (0 : ℝ) ≤ 2 * lam + 1)
    linarith [bohrSymmetricRadius_pow_eq hlam hn]
  set x : ℝ := ‖f 0‖
  have hx1 : x ≤ 1 := hf.norm_apply_zero_le_one
  have hrn1 : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hlamx : lam * (1 + x) * r ^ n ≤ 2 * lam * r ^ n := by
    calc lam * (1 + x) * r ^ n
        ≤ lam * 2 * r ^ n := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hlam.le) (pow_nonneg hr0 n)
      _ = 2 * lam * r ^ n := by ring
  have hnum : 0 ≤ (1 - x) * (1 - r ^ n - lam * (1 + x) * r ^ n) :=
    mul_nonneg (by linarith) (by linarith)
  have hcomb : x + lam * ((1 - x ^ 2) * r ^ (n * 1) / (1 - r ^ n)) ≤ 1 := by
    rw [mul_one, ← sub_nonneg]
    have hident : 1 - (x + lam * ((1 - x ^ 2) * r ^ n / (1 - r ^ n))) =
        (1 - x) * (1 - r ^ n - lam * (1 + x) * r ^ n) / (1 - r ^ n) := by
      field_simp [hrn1.ne']; ring
    rw [hident]
    exact div_nonneg hnum hrn1.le
  linarith [mul_le_mul_of_nonneg_left htail hlam.le]

/-- **Linear $n$-symmetric coefficient Bohr inequality (`IsUnitDiscSelfMap`)**: for any holomorphic
unit-disc self-map `f`, `0 < lam`, `1 ≤ n`, and `0 ≤ r ≤ bohrSymmetricRadius lam n`,
`‖f 0‖ + lam * ∑' k, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1)) ≤ 1`. -/
theorem IsUnitDiscSelfMap.norm_zero_add_mul_tsum_nsymmetric_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ bohrSymmetricRadius lam n) :
    ‖f 0‖ + lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1))) ≤ 1 :=
  IsBoundedByOneOnDisc.norm_zero_add_mul_tsum_nsymmetric_le_one
    hf.isBoundedByOneOnDisc hlam hn hr0 hr

private lemma nsymmetricExtremal_eval_and_tsum {a r : ℝ} (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let g : ℂ → ℂ := fun z ↦ bohrExtremal a (z ^ n)
    IsUnitDiscSelfMap g ∧ (∀ j : ℕ, ¬ (n ∣ j) → taylorCoeffAtZero g j = 0) ∧
      ‖g 0‖ = a ∧
      (∑' k : ℕ, ‖taylorCoeffAtZero g (n * (k + 1))‖ * r ^ (n * (k + 1))) =
        (1 - a ^ 2) * r ^ n / (1 - a * r ^ n) := by
  intro g
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hr0, hr1⟩ := hr
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hg_self : IsUnitDiscSelfMap g :=
    (isUnitDiscSelfMap_bohrExtremal ha_abs).comp_pow hn
  have hg_symm : ∀ j : ℕ, ¬ (n ∣ j) → taylorCoeffAtZero g j = 0 := fun j hj ↦ by
    dsimp only [g]
    rw [taylorCoeffAtZero_comp_pow (isUnitDiscSelfMap_bohrExtremal ha_abs).1 hn j]
    simp only [hj, ↓reduceIte]
  have hg0 : ‖g 0‖ = a := by
    simp [g, zero_pow (by omega : n ≠ 0), abs_of_pos ha0]
  have hg_tsum : (∑' k : ℕ, ‖taylorCoeffAtZero g (n * (k + 1))‖ * r ^ (n * (k + 1))) =
      (1 - a ^ 2) * r ^ n / (1 - a * r ^ n) := by
    have harn0 : 0 ≤ a * r ^ n := by positivity
    have harn1 : a * r ^ n < 1 :=
      (mul_lt_of_lt_one_right ha0 (pow_lt_one₀ hr0.le hr1 (by omega))).trans ha1
    have hterm : ∀ k : ℕ, ‖taylorCoeffAtZero g (n * (k + 1))‖ * r ^ (n * (k + 1)) =
        ((1 - a ^ 2) * r ^ n) * (a * r ^ n) ^ k := fun k ↦ by
      have hg_coeff : taylorCoeffAtZero g (n * (k + 1)) =
          taylorCoeffAtZero (bohrExtremal a) (k + 1) := by
        dsimp only [g]
        rw [taylorCoeffAtZero_comp_pow (isUnitDiscSelfMap_bohrExtremal ha_abs).1 hn]
        simp only [dvd_mul_right n (k + 1), ↓reduceIte, Nat.mul_div_right _ hn]
      rw [hg_coeff, norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0.le, ha1⟩,
        mul_add, mul_one, pow_add, pow_mul, mul_pow]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one harn0 harn1, div_eq_mul_inv]
  exact ⟨hg_self, hg_symm, hg0, hg_tsum⟩

/-- **Sharpness of `bohrSymmetricRadius`**: for `0 < lam`, `1 ≤ n`, and every radius `r` with
`bohrSymmetricRadius lam n < r < 1`, there exists a holomorphic unit-disc self-map `f` violating
`‖f 0‖ + lam * ∑' k, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1)) ≤ 1`. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_zero_add_mul_tsum_nsymmetric
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr0 : bohrSymmetricRadius lam n < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < ‖f 0‖ + lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1))) := by
  have hR := bohrSymmetricRadius_mem_Ioo hlam hn
  have hrIoo : r ∈ Ioo 0 1 := ⟨hR.1.trans hr0, hr1⟩
  have hrn_gt : (bohrSymmetricRadius lam n) ^ n < r ^ n :=
    pow_lt_pow_left₀ hr0 hR.1.le (by omega)
  have hpos1 : 0 < (2 * lam + 1) * r ^ n - 1 := by
    have h := mul_lt_mul_of_pos_left hrn_gt (by positivity : (0 : ℝ) < 2 * lam + 1)
    linarith [bohrSymmetricRadius_pow_eq hlam hn]
  let Q : ℝ → ℝ := fun a ↦ (lam * (1 + a) + a) * r ^ n - 1
  have hQ_cont : Continuous Q := by fun_prop
  have hQ1 : 0 < Q 1 := by dsimp only [Q]; linarith
  obtain ⟨a, ha, hQa⟩ := exists_mem_Ioo_zero_one_pos hQ_cont hQ1
  obtain ⟨hg_self, _, hg0, hg_tsum⟩ := nsymmetricExtremal_eval_and_tsum ha hrIoo hn
  refine ⟨_, hg_self, ?_⟩
  rw [hg0, hg_tsum, ← sub_pos]
  have hden : 0 < 1 - a * r ^ n := by
    rw [sub_pos]
    exact (mul_lt_of_lt_one_right ha.1 (pow_lt_one₀ hrIoo.1.le hr1 (by omega))).trans ha.2
  have hident : a + lam * ((1 - a ^ 2) * r ^ n / (1 - a * r ^ n)) - 1 =
      (1 - a) * Q a / (1 - a * r ^ n) := by
    dsimp only [Q]; field_simp [hden.ne']; ring
  rw [hident]
  exact div_pos (mul_pos (sub_pos.mpr ha.2) hQa) hden

/-- **Quadratic $n$-symmetric coefficient Bohr inequality (`IsBoundedByOneOnDisc`)**: for `f`
holomorphic and bounded by `1` on `Metric.ball (0 : ℂ) 1`, `0 < lam`, `1 ≤ n`, and
`0 ≤ r ≤ (1 / (lam + 1)) ^ (1 / (n : ℝ))`,
`‖f 0‖ ^ 2 + lam * ∑' k, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1)) ≤ 1`. -/
theorem IsBoundedByOneOnDisc.norm_zero_sq_add_mul_tsum_nsymmetric_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (1 / (lam + 1)) ^ (1 / (n : ℝ))) :
    ‖f 0‖ ^ 2 + lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1))) ≤ 1 := by
  have hden : 1 < lam + 1 := by linarith
  have hbase0 : 0 < 1 / (lam + 1) := by positivity
  have hbase1 : 1 / (lam + 1) < 1 := (div_lt_one (by positivity)).mpr hden
  have hexp : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hR_lt1 : (1 / (lam + 1)) ^ (1 / (n : ℝ)) < 1 := Real.rpow_lt_one hbase0.le hbase1 hexp
  have hr1 : r < 1 := hr.trans_lt hR_lt1
  have htail := tsum_norm_taylorCoeffAtZero_sparse_le hf hn le_rfl hr0 hr1
  have hR_pow : ((1 / (lam + 1)) ^ (1 / (n : ℝ))) ^ n = 1 / (lam + 1) := by
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase0.le, one_div_mul_cancel hnne, Real.rpow_one]
  have hpow : (lam + 1) * r ^ n ≤ 1 := by
    have hrn_le := pow_le_pow_left₀ hr0 hr n
    rw [hR_pow] at hrn_le
    have h := mul_le_mul_of_nonneg_left hrn_le (by positivity : (0 : ℝ) ≤ lam + 1)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hrn1 : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have h1x2 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by
    have := hf.norm_apply_zero_le_one; nlinarith [norm_nonneg (f 0)]
  have hcomb : ‖f 0‖ ^ 2 + lam * ((1 - ‖f 0‖ ^ 2) * r ^ (n * 1) / (1 - r ^ n)) ≤ 1 := by
    rw [mul_one, ← sub_nonneg]
    have hident : 1 - (‖f 0‖ ^ 2 + lam * ((1 - ‖f 0‖ ^ 2) * r ^ n / (1 - r ^ n))) =
        (1 - ‖f 0‖ ^ 2) * (1 - (lam + 1) * r ^ n) / (1 - r ^ n) := by
      field_simp [hrn1.ne']; ring
    rw [hident]
    exact div_nonneg (mul_nonneg h1x2 (by linarith)) hrn1.le
  linarith [mul_le_mul_of_nonneg_left htail hlam.le]

/-- **Quadratic $n$-symmetric coefficient Bohr inequality (`IsUnitDiscSelfMap`)**: for any
holomorphic unit-disc self-map `f`, `0 < lam`, `1 ≤ n`, and
`0 ≤ r ≤ (1 / (lam + 1)) ^ (1 / (n : ℝ))`,
`‖f 0‖ ^ 2 + lam * ∑' k, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1)) ≤ 1`. -/
theorem IsUnitDiscSelfMap.norm_zero_sq_add_mul_tsum_nsymmetric_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (1 / (lam + 1)) ^ (1 / (n : ℝ))) :
    ‖f 0‖ ^ 2 + lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1))) ≤ 1 :=
  IsBoundedByOneOnDisc.norm_zero_sq_add_mul_tsum_nsymmetric_le_one
    hf.isBoundedByOneOnDisc hlam hn hr0 hr

/-- **Sharpness of `(1 / (lam + 1)) ^ (1 / (n : ℝ))`**: for `0 < lam`, `1 ≤ n`, and every radius
`r` with `(1 / (lam + 1)) ^ (1 / (n : ℝ)) < r < 1`, there exists a holomorphic unit-disc self-map
`f` violating
`‖f 0‖ ^ 2 + lam * ∑' k, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1)) ≤ 1`. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_mul_tsum_nsymmetric
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr0 : (1 / (lam + 1)) ^ (1 / (n : ℝ)) < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < ‖f 0‖ ^ 2 +
        lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (n * (k + 1))‖ * r ^ (n * (k + 1))) := by
  have hbase0 : 0 < 1 / (lam + 1) := by positivity
  have hR0 : 0 < (1 / (lam + 1)) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hbase0 _
  have hrIoo : r ∈ Ioo 0 1 := ⟨hR0.trans hr0, hr1⟩
  have hR_pow : ((1 / (lam + 1)) ^ (1 / (n : ℝ))) ^ n = 1 / (lam + 1) := by
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase0.le, one_div_mul_cancel hnne, Real.rpow_one]
  have hpos1 : 0 < (lam + 1) * r ^ n - 1 := by
    have hrn_gt := pow_lt_pow_left₀ hr0 hR0.le (by omega : n ≠ 0)
    rw [hR_pow] at hrn_gt
    have h := mul_lt_mul_of_pos_left hrn_gt (by positivity : (0 : ℝ) < lam + 1)
    rw [mul_one_div_cancel (by positivity)] at h
    linarith
  let Q : ℝ → ℝ := fun a ↦ (lam + a) * r ^ n - 1
  have hQ_cont : Continuous Q := by fun_prop
  have hQ1 : 0 < Q 1 := hpos1
  obtain ⟨a, ha, hQa⟩ := exists_mem_Ioo_zero_one_pos hQ_cont hQ1
  obtain ⟨hg_self, _, hg0, hg_tsum⟩ := nsymmetricExtremal_eval_and_tsum ha hrIoo hn
  refine ⟨_, hg_self, ?_⟩
  rw [hg0, hg_tsum, ← sub_pos]
  have hden : 0 < 1 - a * r ^ n := by
    rw [sub_pos]
    exact (mul_lt_of_lt_one_right ha.1 (pow_lt_one₀ hrIoo.1.le hr1 (by omega))).trans ha.2
  have hident : a ^ 2 + lam * ((1 - a ^ 2) * r ^ n / (1 - a * r ^ n)) - 1 =
      (1 - a ^ 2) * Q a / (1 - a * r ^ n) := by
    dsimp only [Q]; field_simp [hden.ne']; ring
  rw [hident]
  exact div_pos (mul_pos (by nlinarith [ha.1, ha.2]) hQa) hden

end SymmetricBohr

/-! ### Section 5: Classical Even-Coefficient, Tail, and $n$-Symmetric Specializations -/

section SurveySpecializations

/-- Explicit evaluation `bohrSparseLinearRadius 1 1 2 1 = Real.sqrt 2 - 1` at
`lam = 1, m = 1, n = 2, N = 1`. -/
theorem bohrSparseLinearRadius_one_one_two_one :
    bohrSparseLinearRadius 1 1 2 1 = Real.sqrt 2 - 1 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hmem : Real.sqrt 2 - 1 ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hroot : sparseAux (2 * 1) 1 2 1 (Real.sqrt 2 - 1) = 0 := by
    unfold sparseAux
    linear_combination (Real.sqrt 2) * hsq
  exact ((bohrSparseLinearRadius_char zero_lt_one le_rfl (by decide) le_rfl).2.2
    (Real.sqrt 2 - 1) hmem).1.mp hroot |>.symm

/-- **Even-coefficient Bohr inequality** (Liu–Shang–Xu, 2018): for any holomorphic unit-disc
self-map `f` and `‖z‖ ≤ Real.sqrt 2 - 1`,
`‖f z‖ + ∑' k, ‖taylorCoeffAtZero f (2 * (k + 1))‖ * ‖z‖ ^ (2 * (k + 1)) ≤ 1`. -/
theorem IsUnitDiscSelfMap.norm_add_tsum_even_le_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {z : ℂ} (hr : ‖z‖ ≤ Real.sqrt 2 - 1) :
    ‖f z‖ + ∑' k : ℕ, ‖taylorCoeffAtZero f (2 * (k + 1))‖ * ‖z‖ ^ (2 * (k + 1)) ≤ 1 := by
  have h := IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_le_one hf zero_lt_one le_rfl
    (by decide : 1 ≤ 2) le_rfl (bohrSparseLinearRadius_one_one_two_one.symm ▸ hr)
  simpa only [pow_one, one_mul] using h

/-- **Sharpness of `Real.sqrt 2 - 1` for the even-coefficient Bohr inequality**: for every
`Real.sqrt 2 - 1 < r < 1`, there exist a holomorphic unit-disc self-map `f` and `z : ℂ` with
`‖z‖ = r` such that
`1 < ‖f z‖ + ∑' k, ‖taylorCoeffAtZero f (2 * (k + 1))‖ * r ^ (2 * (k + 1))`. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_add_tsum_even {r : ℝ}
    (hr0 : Real.sqrt 2 - 1 < r) (hr1 : r < 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + ∑' k : ℕ, ‖taylorCoeffAtZero f (2 * (k + 1))‖ * r ^ (2 * (k + 1)) := by
  obtain ⟨f, z, hf, hz, hlt⟩ := exists_isUnitDiscSelfMap_one_lt_norm_pow_add_mul_tsum_sparse
    zero_lt_one le_rfl (by decide : 1 ≤ 2) le_rfl
    (bohrSparseLinearRadius_one_one_two_one.symm ▸ hr0) hr1
  exact ⟨f, z, hf, hz, by simpa only [pow_one, one_mul] using hlt⟩

/-- For `1 ≤ N`, `bohrSparseLinearRadius 1 1 1 N` satisfies
`2 * r ^ N * (1 + r) - (1 - r) ^ 2 = 0`. -/
theorem bohrSparseLinearRadius_one_one_one_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    2 * (bohrSparseLinearRadius 1 1 1 N) ^ N * (1 + bohrSparseLinearRadius 1 1 1 N) -
      (1 - bohrSparseLinearRadius 1 1 1 N) ^ 2 = 0 := by
  have h := (bohrSparseLinearRadius_char zero_lt_one le_rfl le_rfl hN).2.1
  unfold sparseAux at h
  linear_combination h

/-- For `1 ≤ N`, `bohrSparseLinearRadius 1 1 1 N` is the unique positive root of
`2 * r ^ N * (1 + r) - (1 - r) ^ 2 = 0`. -/
theorem existsUnique_pos_bohrSparseLinearRadius_one_one_one {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, 0 < r ∧ 2 * r ^ N * (1 + r) - (1 - r) ^ 2 = 0 := by
  refine ⟨bohrSparseLinearRadius 1 1 1 N,
    ⟨(bohrSparseLinearRadius_mem_Ioo zero_lt_one le_rfl le_rfl hN).1,
      bohrSparseLinearRadius_one_one_one_eq_zero hN⟩, fun r ⟨hr, heq⟩ ↦ ?_⟩
  by_cases hr1 : r ≤ 1
  · have haux : sparseAux (2 * 1) 1 1 N r = 0 := by unfold sparseAux; linear_combination heq
    exact ((bohrSparseLinearRadius_char zero_lt_one le_rfl le_rfl hN).2.2 r ⟨hr.le, hr1⟩).1.mp haux
  · push Not at hr1
    rcases eq_or_lt_of_le hN with rfl | hN2
    · nlinarith [pow_one r]
    · have hr2 : r ^ 2 ≤ r ^ N := pow_le_pow_right₀ hr1.le hN2
      have hpos : (1 - r) ^ 2 < 2 * r ^ N * (1 + r) := by nlinarith
      linarith

/-- **Bohr–Rogosinski tail inequality** (Kayumov–Ponnusamy, 2017): for any holomorphic unit-disc
self-map `f`, `1 ≤ N`, and `‖z‖ ≤ bohrSparseLinearRadius 1 1 1 N`,
`‖f z‖ + ∑' k, ‖taylorCoeffAtZero f (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1`. -/
theorem IsUnitDiscSelfMap.norm_add_tsum_tail_le_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hr : ‖z‖ ≤ bohrSparseLinearRadius 1 1 1 N) :
    ‖f z‖ + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1 := by
  simpa only [pow_one, one_mul] using
    IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_le_one hf zero_lt_one le_rfl le_rfl hN hr

/-- **Sharpness of `bohrSparseLinearRadius 1 1 1 N`** for the Bohr–Rogosinski tail inequality. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_add_tsum_tail {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : bohrSparseLinearRadius 1 1 1 N < r) (hr1 : r < 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + N)‖ * r ^ (k + N) := by
  obtain ⟨f, z, hf, hz, hlt⟩ := exists_isUnitDiscSelfMap_one_lt_norm_pow_add_mul_tsum_sparse
    zero_lt_one le_rfl le_rfl hN hr0 hr1
  exact ⟨f, z, hf, hz, by simpa only [pow_one, one_mul] using hlt⟩

/-- For `1 ≤ N`, `bohrSparseQuadRadius 1 1 1 N` satisfies
`r ^ N * (1 + r) - (1 - r) ^ 2 = 0`. -/
theorem bohrSparseQuadRadius_one_one_one_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    (bohrSparseQuadRadius 1 1 1 N) ^ N * (1 + bohrSparseQuadRadius 1 1 1 N) -
      (1 - bohrSparseQuadRadius 1 1 1 N) ^ 2 = 0 := by
  have h := (bohrSparseQuadRadius_char zero_lt_one le_rfl le_rfl hN).2.1
  unfold sparseAux at h
  linear_combination h

/-- For `1 ≤ N`, `bohrSparseQuadRadius 1 1 1 N` is the unique positive root of
`r ^ N * (1 + r) - (1 - r) ^ 2 = 0`. -/
theorem existsUnique_pos_bohrSparseQuadRadius_one_one_one {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, 0 < r ∧ r ^ N * (1 + r) - (1 - r) ^ 2 = 0 := by
  refine ⟨bohrSparseQuadRadius 1 1 1 N,
    ⟨(bohrSparseQuadRadius_mem_Ioo zero_lt_one le_rfl le_rfl hN).1,
      bohrSparseQuadRadius_one_one_one_eq_zero hN⟩, fun r ⟨hr, heq⟩ ↦ ?_⟩
  by_cases hr1 : r ≤ 1
  · have haux : sparseAux 1 1 1 N r = 0 := by unfold sparseAux; linear_combination heq
    exact ((bohrSparseQuadRadius_char zero_lt_one le_rfl le_rfl hN).2.2 r ⟨hr.le, hr1⟩).1.mp haux
  · push Not at hr1
    rcases eq_or_lt_of_le hN with rfl | hN2
    · nlinarith [pow_one r]
    · have hr2 : r ^ 2 ≤ r ^ N := pow_le_pow_right₀ hr1.le hN2
      have hpos : (1 - r) ^ 2 < r ^ N * (1 + r) := by nlinarith
      linarith

/-- **Quadratic Bohr–Rogosinski tail inequality** (Kayumov–Ponnusamy, 2017): for any holomorphic
unit-disc self-map `f`, `1 ≤ N`, and `‖z‖ ≤ bohrSparseQuadRadius 1 1 1 N`,
`‖f z‖ ^ 2 + ∑' k, ‖taylorCoeffAtZero f (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1`. -/
theorem IsUnitDiscSelfMap.norm_sq_add_tsum_tail_le_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hr : ‖z‖ ≤ bohrSparseQuadRadius 1 1 1 N) :
    ‖f z‖ ^ 2 + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + N)‖ * ‖z‖ ^ (k + N) ≤ 1 := by
  simpa only [pow_one, one_mul] using
    IsUnitDiscSelfMap.norm_pow_sq_add_mul_tsum_sparse_le_one hf zero_lt_one le_rfl le_rfl hN hr

/-- **Sharpness of `bohrSparseQuadRadius 1 1 1 N`** for the quadratic Bohr–Rogosinski tail
inequality. -/
theorem exists_isUnitDiscSelfMap_one_lt_norm_sq_add_tsum_tail {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : bohrSparseQuadRadius 1 1 1 N < r) (hr1 : r < 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), IsUnitDiscSelfMap f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ ^ 2 + ∑' k : ℕ, ‖taylorCoeffAtZero f (k + N)‖ * r ^ (k + N) := by
  obtain ⟨f, z, hf, hz, hlt⟩ := exists_isUnitDiscSelfMap_one_lt_norm_pow_sq_add_mul_tsum_sparse
    zero_lt_one le_rfl le_rfl hN hr0 hr1
  exact ⟨f, z, hf, hz, by simpa only [pow_one, one_mul] using hlt⟩

/-- At `lam = 1`, `bohrSymmetricRadius 1 n = 1 / (3 : ℝ) ^ (1 / (n : ℝ))`. -/
theorem bohrSymmetricRadius_one_eq (n : ℕ) :
    bohrSymmetricRadius 1 n = 1 / (3 : ℝ) ^ (1 / (n : ℝ)) := by
  rw [bohrSymmetricRadius_def, show (2 * (1 : ℝ) + 1) = 3 by norm_num,
    Real.div_rpow zero_le_one (by norm_num), Real.one_rpow]

/-- **$n$-symmetric Bohr inequality** (Ali–Barnard–Solynin, 2017): for `f` holomorphic and bounded
by `1` on `Metric.ball (0 : ℂ) 1`, `1 ≤ n`, and `0 ≤ r ≤ 1 / (3 : ℝ) ^ (1 / (n : ℝ))`,
`∑' k, ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k) ≤ 1`. -/
theorem IsBoundedByOneOnDisc.tsum_nsymmetric_le_one {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (3 : ℝ) ^ (1 / (n : ℝ))) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k) ≤ 1 := by
  have hr_symm : r ≤ bohrSymmetricRadius 1 n := by rwa [bohrSymmetricRadius_one_eq]
  have hr1 : r < 1 := hr_symm.trans_lt (bohrSymmetricRadius_mem_Ioo zero_lt_one hn).2
  have hs := summable_norm_taylorCoeffAtZero_sparse hf.1 hn 0 (by rwa [abs_of_nonneg hr0])
  have hs0 : Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k) := by
    simpa only [add_zero] using hs
  rw [hs0.tsum_eq_zero_add]
  simp only [mul_zero, taylorCoeffAtZero_zero, pow_zero, mul_one]
  simpa only [one_mul] using
    IsBoundedByOneOnDisc.norm_zero_add_mul_tsum_nsymmetric_le_one
      hf zero_lt_one hn hr0 hr_symm

/-- **$n$-symmetric Bohr inequality (`IsUnitDiscSelfMap`)**: for any holomorphic unit-disc self-map
`f`, `1 ≤ n`, and `0 ≤ r ≤ 1 / (3 : ℝ) ^ (1 / (n : ℝ))`,
`∑' k, ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k) ≤ 1`. -/
theorem IsUnitDiscSelfMap.tsum_nsymmetric_le_one {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (3 : ℝ) ^ (1 / (n : ℝ))) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k) ≤ 1 :=
  IsBoundedByOneOnDisc.tsum_nsymmetric_le_one hf.isBoundedByOneOnDisc hn hr0 hr

/-- **Sharpness of `1 / (3 : ℝ) ^ (1 / (n : ℝ))` (`IsUnitDiscSelfMap`)**: for every
`1 / (3 : ℝ) ^ (1 / (n : ℝ)) < r < 1`, there exists an $n$-symmetric holomorphic unit-disc self-map
`f` (satisfying `taylorCoeffAtZero f j = 0` whenever `¬ (n ∣ j)`) such that
`1 < ∑' k, ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k)`. -/
theorem exists_isUnitDiscSelfMap_one_lt_tsum_nsymmetric {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 1 / (3 : ℝ) ^ (1 / (n : ℝ)) < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ (∀ j : ℕ, ¬ (n ∣ j) → taylorCoeffAtZero f j = 0) ∧
      1 < ∑' k : ℕ, ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k) := by
  have hr_symm : bohrSymmetricRadius 1 n < r := by rwa [bohrSymmetricRadius_one_eq]
  have hR := bohrSymmetricRadius_mem_Ioo zero_lt_one hn
  have hrIoo : r ∈ Ioo 0 1 := ⟨hR.1.trans hr_symm, hr1⟩
  have hrn_gt : (bohrSymmetricRadius 1 n) ^ n < r ^ n :=
    pow_lt_pow_left₀ hr_symm hR.1.le (by omega)
  have hpos1 : 0 < 3 * r ^ n - 1 := by
    have h := mul_lt_mul_of_pos_left hrn_gt (by norm_num : (0 : ℝ) < 2 * 1 + 1)
    linarith [bohrSymmetricRadius_pow_eq zero_lt_one hn]
  let Q : ℝ → ℝ := fun a ↦ (1 + 2 * a) * r ^ n - 1
  have hQ_cont : Continuous Q := by fun_prop
  have hQ1 : 0 < Q 1 := by dsimp only [Q]; linarith
  obtain ⟨a, ha, hQa⟩ := exists_mem_Ioo_zero_one_pos hQ_cont hQ1
  let g : ℂ → ℂ := fun z ↦ bohrExtremal a (z ^ n)
  obtain ⟨hg_self, hg_symm, hg0, hg_tsum⟩ := nsymmetricExtremal_eval_and_tsum ha hrIoo hn
  refine ⟨g, hg_self, hg_symm, ?_⟩
  have hs0 : Summable fun k : ℕ ↦ ‖taylorCoeffAtZero g (n * k)‖ * r ^ (n * k) := by
    simpa only [add_zero] using summable_norm_taylorCoeffAtZero_sparse hg_self.1 hn 0
      (by rw [abs_of_pos hrIoo.1]; exact hr1)
  rw [hs0.tsum_eq_zero_add]
  simp only [mul_zero, taylorCoeffAtZero_zero, pow_zero, mul_one]
  rw [hg0, hg_tsum, ← sub_pos]
  have hden : 0 < 1 - a * r ^ n := by
    rw [sub_pos]
    exact (mul_lt_of_lt_one_right ha.1 (pow_lt_one₀ hrIoo.1.le hr1 (by omega))).trans ha.2
  have hident : a + (1 - a ^ 2) * r ^ n / (1 - a * r ^ n) - 1 =
      (1 - a) * Q a / (1 - a * r ^ n) := by
    dsimp only [Q]; field_simp [hden.ne']; ring
  rw [hident]
  exact div_pos (mul_pos (sub_pos.mpr ha.2) hQa) hden

/-- **Sharpness of `1 / (3 : ℝ) ^ (1 / (n : ℝ))` (`IsBoundedByOneOnDisc`)**: for every
`1 / (3 : ℝ) ^ (1 / (n : ℝ)) < r < 1`, there exists an $n$-symmetric function `f` in
`IsBoundedByOneOnDisc` such that `1 < ∑' k, ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k)`. -/
theorem exists_isBoundedByOneOnDisc_one_lt_tsum_nsymmetric {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 1 / (3 : ℝ) ^ (1 / (n : ℝ)) < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsBoundedByOneOnDisc f ∧ (∀ j : ℕ, ¬ (n ∣ j) → taylorCoeffAtZero f j = 0) ∧
      1 < ∑' k : ℕ, ‖taylorCoeffAtZero f (n * k)‖ * r ^ (n * k) := by
  obtain ⟨f, hf, hsymm, hlt⟩ := exists_isUnitDiscSelfMap_one_lt_tsum_nsymmetric hn hr0 hr1
  exact ⟨f, hf.isBoundedByOneOnDisc, hsymm, hlt⟩

end SurveySpecializations

end Papers.arxiv_2608_09172
