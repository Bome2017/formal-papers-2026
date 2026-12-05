module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra, "On the number of missing integers in
partitions", arXiv:2604.12557, https://arxiv.org/abs/2604.12557. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_12557.Partitions.GeneratingFunctions

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn

/-!
# Multiplicity-Restricted Generating Function (Section 2.4, Theorem 2.9)

Formalizes the analytic generating-function proof of **Theorem 2.9** (`\label{Multiplicity<k}`,
`\eqref{QGFNmulti<k}`) in Subsection 2.4 of
`Missing_integers_BES.tex` (`arXiv:2604.12557`):

1. **Trivariate generating function `L(w, z; q)` (`\eqref{L function}`)**:
   `L(w, z; q) = \sum_{n \ge 1} \frac{((1 - z) q^k; q^k)_{n - 1} w^n}{(q; q)_n}
   (q^n - (1 - z) q^{nk})`, where the exponent of `w` tracks the largest part `\ell(\pi)` and the
   exponent of `z` tracks `\nu_{d, \ge k}(\pi)`, the number of distinct parts with multiplicity
   `\ge k`.
2. **Specialization `z = w^{-1}` (`\eqref{diff}`)**:
   Using `\nu_{d, < k}(\pi) = \ell(\pi) - \nu_{d, \ge k}(\pi)`, setting `z = w^{-1}` yields
   `\sum_{n \ge 0} \left(\sum_{\pi \in \mathcal{P}(n)} w^{\nu_{d, < k}(\pi)}\right) q^n =
   L(w, w^{-1}; q)`.
3. **Termwise `w`-differentiation at `w = 1` (`\eqref{diffsplit}`–`\eqref{std}`)**:
   Differentiating both sides at `w = 1` via `Complex.hasSum_deriv_of_summable_norm` and evaluating
   the two resulting `q`-series yields
   `\sum_{n \ge 0} \nu_{D, < k}(n) q^n = \frac{1}{(q; q)_\infty} \sum_{n \ge 1, n \ne k}
   \frac{q^n}{1 - q^n}`.

## Main declarations

- `Papers.arxiv_2604_12557.multGeFiberTerm`, `Papers.arxiv_2604_12557.multGeTrivariateGF`:
  trivariate generating function `L(w, z; q)` (`\eqref{L function}`).
- `Papers.arxiv_2604_12557.multLtFiberTerm`, `Papers.arxiv_2604_12557.weightedMultLtCount`:
  `z = w^{-1}` specialization (`\eqref{diff}`).
- `Papers.arxiv_2604_12557.tsum_multGeTrivariateGF_eq`: fiber-sum identity `\eqref{L function}`.
- `Papers.arxiv_2604_12557.tsum_weightedMultLtCount_eq`: specialized generating function
  `\eqref{diff}`.
- `Papers.arxiv_2604_12557.tsum_pnat_pow_div_qPochhammer_eq_inv_qPochhammerInf`:
  total-parts identity `\eqref{std}`.
- `Papers.arxiv_2604_12557.tsum_sumMultLtCount_eq`: **Theorem 2.9** (`\eqref{QGFNmulti<k}`).
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2604_12557

open Nat.Partition

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun m := ⟨m + 1, Nat.succ_pos m⟩
  invFun l := (l : ℕ) - 1
  left_inv _ := rfl
  right_inv l := Subtype.ext (Nat.sub_add_cancel l.pos)

/-! ### Definitions for `L(w, z; q)` and `z = w^{-1}` -/

/-- The `l`-th largest-part fiber term in the trivariate generating function `L(w, z; q)` of
`\eqref{L function}`:
`((1 - z) q^k; q^k)_{l - 1} w^l / (q; q)_l * (q^l - (1 - z) q^{l k})`. -/
noncomputable def multGeFiberTerm (k : ℕ) (w z q : ℂ) (l : ℕ+) : ℂ :=
  TauCeti.qPochhammer ((1 - z) * q ^ k) (q ^ k) ((l : ℕ) - 1) * w ^ (l : ℕ) /
    TauCeti.qPochhammer q q (l : ℕ) * (q ^ (l : ℕ) - (1 - z) * q ^ ((l : ℕ) * k))

/-- Definitional unfolding of `Papers.arxiv_2604_12557.multGeFiberTerm`. -/
theorem multGeFiberTerm_def (k : ℕ) (w z q : ℂ) (l : ℕ+) :
    multGeFiberTerm k w z q l =
      TauCeti.qPochhammer ((1 - z) * q ^ k) (q ^ k) ((l : ℕ) - 1) * w ^ (l : ℕ) /
        TauCeti.qPochhammer q q (l : ℕ) * (q ^ (l : ℕ) - (1 - z) * q ^ ((l : ℕ) * k)) := rfl

/-- Trivariate generating function `L(w, z; q)` (`\eqref{L function}`) tracking the largest part
`\ell(\pi)` in `w` and the number `\nu_{d, \ge k}(\pi)` of distinct parts of multiplicity `\ge k`
in `z`. -/
noncomputable def multGeTrivariateGF (k : ℕ) (w z q : ℂ) : ℂ :=
  ∑' l : ℕ+, multGeFiberTerm k w z q l

/-- Definitional unfolding of `Papers.arxiv_2604_12557.multGeTrivariateGF`. -/
theorem multGeTrivariateGF_def (k : ℕ) (w z q : ℂ) :
    multGeTrivariateGF k w z q = ∑' l : ℕ+, multGeFiberTerm k w z q l := rfl

/-- The `l`-th fiber term of `L(w, w^{-1}; q)` (`\eqref{diff}`):
`((w - 1)/w * q^k; q^k)_{l - 1} / (q; q)_l * (w^l q^l - (w^l - w^{l - 1}) q^{l k})`. -/
noncomputable def multLtFiberTerm (k : ℕ) (w q : ℂ) (l : ℕ+) : ℂ :=
  TauCeti.qPochhammer ((w - 1) / w * q ^ k) (q ^ k) ((l : ℕ) - 1) /
    TauCeti.qPochhammer q q (l : ℕ) *
      (w ^ (l : ℕ) * q ^ (l : ℕ) - (w ^ (l : ℕ) - w ^ ((l : ℕ) - 1)) * q ^ ((l : ℕ) * k))

/-- Definitional unfolding of `Papers.arxiv_2604_12557.multLtFiberTerm`. -/
theorem multLtFiberTerm_def (k : ℕ) (w q : ℂ) (l : ℕ+) :
    multLtFiberTerm k w q l =
      TauCeti.qPochhammer ((w - 1) / w * q ^ k) (q ^ k) ((l : ℕ) - 1) /
        TauCeti.qPochhammer q q (l : ℕ) *
          (w ^ (l : ℕ) * q ^ (l : ℕ) -
            (w ^ (l : ℕ) - w ^ ((l : ℕ) - 1)) * q ^ ((l : ℕ) * k)) := rfl

/-- Polynomial generating the distribution of `\nu_{d, < k}(\pi)` over partitions of `n`:
`\sum_{\pi \in \mathcal{P}(n)} w^{\nu_{d, < k}(\pi)}`. -/
noncomputable def weightedMultLtCount (k : ℕ) (w : ℂ) (n : ℕ) : ℂ :=
  ∑ p : Nat.Partition n, w ^ multLtCount p k

/-- Definitional unfolding of `Papers.arxiv_2604_12557.weightedMultLtCount`. -/
theorem weightedMultLtCount_def (k : ℕ) (w : ℂ) (n : ℕ) :
    weightedMultLtCount k w n = ∑ p : Nat.Partition n, w ^ multLtCount p k := rfl

@[simp]
theorem weightedMultLtCount_zero (k : ℕ) (w : ℂ) : weightedMultLtCount k w 0 = 1 := by
  rw [weightedMultLtCount_def]
  have hu : (Finset.univ : Finset (Nat.Partition 0)) = {default} := by
    ext p; simp [Subsingleton.elim p default]
  rw [hu]
  simp [multLtCount_def, largestPart_zero]

theorem multLtFiberTerm_eq_multGeFiberTerm (k : ℕ) {w : ℂ} (hw : w ≠ 0) (q : ℂ) (l : ℕ+) :
    multLtFiberTerm k w q l = multGeFiberTerm k w w⁻¹ q l := by
  rw [multLtFiberTerm_def, multGeFiberTerm_def]
  have h1z : 1 - w⁻¹ = (w - 1) / w := by field_simp [hw]
  have hpos := l.pos
  generalize hm : (l : ℕ) - 1 = m
  have hsucc : (l : ℕ) = m + 1 := by omega
  rw [h1z, hsucc, pow_succ w m]
  field_simp [hw]

/-! ### Fiber Product Decomposition for `\nu_{d, \ge k}` -/

private theorem hasSum_fin_prod_aux :
    ∀ (m : ℕ) (R : Type) [NormedField R] [CompleteSpace R] {g : Fin m → ℕ → R} {S : Fin m → R},
      (∀ i, HasSum (g i) (S i)) → (∀ i, Summable fun c ↦ ‖g i c‖) →
      HasSum (fun f : Fin m → ℕ ↦ ∏ i : Fin m, g i (f i)) (∏ i : Fin m, S i)
  | 0, R, _, _, g, S, _, _ => by
    convert hasSum_fintype (fun f : Fin 0 → ℕ ↦ ∏ i : Fin 0, g i (f i))
    simp
  | m + 1, R, _, _, g, S, hg, hgn => by
    have ih := hasSum_fin_prod_aux m R (g := fun i : Fin m ↦ g i.succ)
      (S := fun i : Fin m ↦ S i.succ) (fun i ↦ hg i.succ) (fun i ↦ hgn i.succ)
    have hnorm_rest : Summable fun f : Fin m → ℕ ↦ ‖∏ i : Fin m, g i.succ (f i)‖ := by
      have hpos := hasSum_fin_prod_aux m ℝ (g := fun i c ↦ ‖g i.succ c‖)
        (S := fun i ↦ ∑' c, ‖g i.succ c‖)
        (fun i ↦ (hgn i.succ).hasSum)
        (fun i ↦ (hgn i.succ).congr fun c ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      refine hpos.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun f ↦ ?_
      exact (norm_prod Finset.univ fun i ↦ g i.succ (f i)).le
    have hts := tsum_mul_tsum_of_summable_norm (hgn 0) hnorm_rest
    rw [(hg 0).tsum_eq, ih.tsum_eq, ← Fin.prod_univ_succ S] at hts
    have hprod_sum : HasSum (fun p : ℕ × (Fin m → ℕ) ↦ g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i))
        (∏ i : Fin (m + 1), S i) :=
      hts ▸ (summable_mul_of_summable_norm (hgn 0) hnorm_rest).hasSum
    let eCons : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun f ↦ by ext i; cases i using Fin.cases <;> simp }
    have hcons : ∀ p : ℕ × (Fin m → ℕ),
        g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i) =
          ∏ i : Fin (m + 1), g i (eCons p i) := fun p ↦
      (Fin.prod_univ_succ fun i ↦ g i (eCons p i)).symm
    exact eCons.hasSum_iff.mp (hprod_sum.congr_fun fun p ↦ (hcons p).symm)

private def multGePartTerm (k : ℕ) (z q : ℂ) (i c : ℕ) : ℂ :=
  (if k ≤ c then z else 1) * (q ^ i) ^ c

private theorem hasSum_multGePartTerm {k : ℕ} (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    {i : ℕ} (hi : 1 ≤ i) :
    HasSum (multGePartTerm k z q i) ((1 - (1 - z) * (q ^ k) ^ i) / (1 - q ^ i)) ∧
      Summable fun c ↦ ‖multGePartTerm k z q i c‖ := by
  have hqi : ‖q ^ i‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqi_ne : 1 - q ^ i ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hqi
    exact lt_irrefl 1 hqi
  have hgeom0 : HasSum (fun c : ℕ ↦ (q ^ i) ^ c) ((1 - q ^ i)⁻¹) :=
    hasSum_geometric_of_norm_lt_one hqi
  have hgeomk : HasSum (fun c : ℕ ↦ (z - 1) * (q ^ i) ^ (c + k))
      ((z - 1) * (q ^ i) ^ k / (1 - q ^ i)) := by
    have h := hgeom0.mul_left ((z - 1) * (q ^ i) ^ k)
    rw [← div_eq_mul_inv] at h
    exact h.congr_fun fun c ↦ by rw [pow_add]; ring
  have hshift : HasSum (fun c : ℕ ↦ if k ≤ c then (z - 1) * (q ^ i) ^ c else 0)
      ((z - 1) * (q ^ i) ^ k / (1 - q ^ i)) := by
    rw [← hasSum_nat_add_iff' k]
    have hfin : ∑ r ∈ Finset.range k, (if k ≤ r then (z - 1) * (q ^ i) ^ r else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ ite_eq_right (by have := Finset.mem_range.mp hr; omega)
    rw [hfin, sub_zero]
    refine hgeomk.congr_fun fun c ↦ ?_
    rw [ite_eq_left (by omega : k ≤ c + k)]
  have hsum := hgeom0.add hshift
  refine ⟨?_, ?_⟩
  · convert hsum.congr_fun fun c ↦ ?_ using 1
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      field_simp [hqi_ne]
      rw [← pow_mul, ← pow_mul, mul_comm k i]
      ring
    · dsimp [multGePartTerm]
      split_ifs <;> ring
  · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) i)
        (by rwa [← norm_pow])).mul_left (max ‖z‖ 1)) fun c ↦ ?_
    dsimp [multGePartTerm]
    rw [norm_mul, norm_pow, norm_pow]
    have hle : ‖if k ≤ c then z else 1‖ ≤ max ‖z‖ 1 := by
      split_ifs
      · exact le_max_left _ _
      · rw [norm_one]; exact le_max_right _ _
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (pow_nonneg (norm_nonneg q) i) c))]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (pow_nonneg (norm_nonneg q) i) c)

private theorem hasSum_multGeLargestTerm {k : ℕ} (hk : 1 ≤ k) (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (m : ℕ) :
    HasSum (fun r : ℕ ↦ (if k ≤ r + 1 then z else 1) * q ^ ((m + 1) * (r + 1)))
      ((q ^ (m + 1) - (1 - z) * q ^ ((m + 1) * k)) / (1 - q ^ (m + 1))) ∧
      Summable fun r : ℕ ↦ ‖(if k ≤ r + 1 then z else 1) * q ^ ((m + 1) * (r + 1))‖ := by
  have hqm : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  have hqm_ne : 1 - q ^ (m + 1) ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hqm
    exact lt_irrefl 1 hqm
  have hgeom0 : HasSum (fun r : ℕ ↦ q ^ ((m + 1) * (r + 1))) (q ^ (m + 1) / (1 - q ^ (m + 1))) := by
    have h := (hasSum_geometric_of_norm_lt_one hqm).mul_left (q ^ (m + 1))
    rw [← div_eq_mul_inv] at h
    exact h.congr_fun fun r ↦ by rw [mul_add, mul_one, pow_add, pow_mul]; ring
  have hgeomk : HasSum (fun r : ℕ ↦ (z - 1) * q ^ ((m + 1) * (r + k)))
      ((z - 1) * q ^ ((m + 1) * k) / (1 - q ^ (m + 1))) := by
    have h := (hasSum_geometric_of_norm_lt_one hqm).mul_left ((z - 1) * q ^ ((m + 1) * k))
    rw [← div_eq_mul_inv] at h
    exact h.congr_fun fun r ↦ by
      rw [mul_add, pow_add, ← pow_mul]
      ring
  have hshift : HasSum (fun r : ℕ ↦ if k ≤ r + 1 then (z - 1) * q ^ ((m + 1) * (r + 1)) else 0)
      ((z - 1) * q ^ ((m + 1) * k) / (1 - q ^ (m + 1))) := by
    rw [← hasSum_nat_add_iff' (k - 1)]
    have hfin : ∑ r ∈ Finset.range (k - 1),
        (if k ≤ r + 1 then (z - 1) * q ^ ((m + 1) * (r + 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ ite_eq_right (by have := Finset.mem_range.mp hr; omega)
    rw [hfin, sub_zero]
    refine hgeomk.congr_fun fun r ↦ ?_
    have hidx : r + (k - 1) + 1 = r + k := by omega
    rw [ite_eq_left (by omega : k ≤ r + (k - 1) + 1), hidx]
  refine ⟨?_, ?_⟩
  · convert (hgeom0.add hshift).congr_fun fun r ↦ ?_ using 1
    · field_simp [hqm_ne]
      ring
    · split_ifs <;> ring
  · refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) (m + 1))
        (by rwa [← norm_pow])).mul_left (max ‖z‖ 1 * ‖q‖ ^ (m + 1))) fun r ↦ ?_
    rw [norm_mul, norm_pow, mul_add, mul_one, pow_add, pow_mul]
    have hle : ‖if k ≤ r + 1 then z else 1‖ ≤ max ‖z‖ 1 := by
      split_ifs
      · exact le_max_left _ _
      · rw [norm_one]; exact le_max_right _ _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg (pow_nonneg (norm_nonneg q) (m + 1)) r)
        (pow_nonneg (norm_nonneg q) (m + 1))))]
    calc ‖if k ≤ r + 1 then z else 1‖ * ((‖q‖ ^ (m + 1)) ^ r * ‖q‖ ^ (m + 1))
        ≤ max ‖z‖ 1 * ((‖q‖ ^ (m + 1)) ^ r * ‖q‖ ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right hle
            (mul_nonneg (pow_nonneg (pow_nonneg (norm_nonneg q) (m + 1)) r)
              (pow_nonneg (norm_nonneg q) (m + 1)))
      _ = max ‖z‖ 1 * ‖q‖ ^ (m + 1) * (‖q‖ ^ (m + 1)) ^ r := by ring

private theorem multGe_fiber_prod_eq {k : ℕ} (hk : 1 ≤ k) (w z q : ℂ) (m : ℕ)
    (y : (Fin m → ℕ) × ℕ) :
    w ^ (m + 1) * ((∏ i : Fin m, multGePartTerm k z q (i.1 + 1) (y.1 i)) *
        ((if k ≤ y.2 + 1 then z else 1) * q ^ ((m + 1) * (y.2 + 1)))) =
      let x := (partitionLargestFiberEquiv m).symm y
      w ^ x.2.1.largestPart * z ^ multGeCount x.2.1 k * q ^ x.1 := by
  dsimp only
  rw [((partitionLargestFiberEquiv m).symm y).2.2,
    partitionLargestFiberEquiv_symm_multGeCount hk y, partitionLargestFiberEquiv_symm_fst]
  have hsplit :
      (∏ i : Fin m, multGePartTerm k z q (i.1 + 1) (y.1 i)) =
        z ^ (∑ i : Fin m, if k ≤ y.1 i then 1 else 0) *
          q ^ (∑ i : Fin m, (i.1 + 1) * y.1 i) := by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [multGePartTerm]
    by_cases hy : k ≤ y.1 i
    · simp [hy, ← pow_mul]
    · simp [hy, ← pow_mul]
  rw [hsplit, pow_add, pow_add]
  by_cases htop : k ≤ y.2 + 1
  · simp only [htop, ↓reduceIte, pow_one]; ring
  · simp only [htop, ↓reduceIte, pow_zero]; ring

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

private noncomputable def multGeFiberNormBound (k : ℕ) (W Z R : ℝ) (m : ℕ) : ℝ :=
  W ^ (m + 1) *
    ((∏ i : Fin m, ((1 + Z * (R ^ k) ^ (i.1 + 1)) / (1 - R ^ (i.1 + 1)))) *
      ((1 + Z) * R ^ (m + 1) / (1 - R ^ (m + 1))))

private theorem summable_multGeFiberNormBound {k : ℕ} (hk : 1 ≤ k) {W Z R : ℝ}
    (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hR0 : 0 ≤ R) (hR1 : R < 1) (hWR : W * R < 1) :
    Summable (multGeFiberNormBound k W Z R) := by
  let B : ℕ → ℝ := fun i ↦ (1 + Z * (R ^ k) ^ (i + 1)) / (1 - R ^ (i + 1))
  have hB_nn : ∀ i : ℕ, 0 ≤ B i := fun i ↦ by
    dsimp [B]
    have hden_pos : 0 < 1 - R ^ (i + 1) := sub_pos.mpr (pow_lt_one₀ hR0 hR1 (Nat.succ_ne_zero i))
    positivity
  let ρ : ℝ := (W * R + 1) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hWRρ : W * R < ρ := by dsimp [ρ]; linarith
  have hlim : Filter.Tendsto (fun i : ℕ ↦ W * R * B i) Filter.atTop (nhds (W * R)) := by
    have hnum : Filter.Tendsto (fun i : ℕ ↦ 1 + Z * (R ^ k) ^ (i + 1)) Filter.atTop (nhds 1) := by
      have hRk : R ^ k < 1 := pow_lt_one₀ hR0 hR1 (by omega)
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hR0 k) hRk).comp
          (Filter.tendsto_add_atTop_nat 1)))
    have hden : Filter.Tendsto (fun i : ℕ ↦ 1 - R ^ (i + 1)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1).comp (Filter.tendsto_add_atTop_nat 1))
    have hB : Filter.Tendsto B Filter.atTop (nhds 1) := by
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    simpa using tendsto_const_nhds.mul hB
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hWRρ))
  rw [← summable_nat_add_iff M]
  let C : ℝ := (∏ i ∈ Finset.range M, (W * R * B i)) * ((1 + Z) * (W * R) / (1 - R))
  have hB0 : ∀ i : ℕ, 0 ≤ W * R * B i := fun i ↦ mul_nonneg (mul_nonneg hW hR0) (hB_nn i)
  refine Summable.of_nonneg_of_le (fun t ↦ by
    dsimp [multGeFiberNormBound]
    have hden_pos : 0 < 1 - R ^ (t + M + 1) :=
      sub_pos.mpr (pow_lt_one₀ hR0 hR1 (Nat.succ_ne_zero (t + M)))
    exact mul_nonneg (pow_nonneg hW _)
      (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hB_nn i.1) (by positivity)))
    (fun t ↦ ?_) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C)
  dsimp only [multGeFiberNormBound, C]
  have hden_ge : 1 - R ≤ 1 - R ^ (t + M + 1) := by
    have hle : R ^ (t + M + 1) ≤ R ^ 1 := pow_le_pow_of_le_one hR0 hR1.le (by omega)
    rw [pow_one] at hle
    linarith
  have hden_pos : 0 < 1 - R := sub_pos.mpr hR1
  have htail_le : (1 + Z) * R ^ (t + M + 1) / (1 - R ^ (t + M + 1)) ≤
      (1 + Z) * R ^ (t + M + 1) / (1 - R) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
  have hprod_eq :
      W ^ (t + M + 1) * ((∏ i : Fin (t + M), B i.1) * ((1 + Z) * R ^ (t + M + 1) / (1 - R))) =
        (∏ i ∈ Finset.range (t + M), (W * R * B i)) * ((1 + Z) * (W * R) / (1 - R)) := by
    rw [Fin.prod_univ_eq_prod_range B (t + M), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, mul_pow, pow_succ W (t + M), pow_succ R (t + M)]
    ring
  have hprod_split :
      (∏ i ∈ Finset.range (t + M), (W * R * B i)) ≤
        (∏ i ∈ Finset.range M, (W * R * B i)) * ρ ^ t := by
    have hadd : t + M = M + t := Nat.add_comm t M
    rw [hadd, Finset.prod_range_add]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hB0 i)
    calc (∏ x ∈ Finset.range t, (W * R * B (M + x)))
        ≤ ∏ _ ∈ Finset.range t, ρ :=
          prod_le_prod_of_nonneg (Finset.range t) (fun x _ ↦ hB0 (M + x))
            (fun x _ ↦ (hM (M + x) (by omega)).le)
      _ = ρ ^ t := by rw [Finset.prod_const, Finset.card_range]
  calc W ^ (t + M + 1) *
        ((∏ i : Fin (t + M), B i.1) *
          ((1 + Z) * R ^ (t + M + 1) / (1 - R ^ (t + M + 1))))
      ≤ W ^ (t + M + 1) * ((∏ i : Fin (t + M), B i.1) * ((1 + Z) * R ^ (t + M + 1) / (1 - R))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htail_le (Finset.prod_nonneg fun i _ ↦ hB_nn i.1))
          (pow_nonneg hW _)
    _ = (∏ i ∈ Finset.range (t + M), (W * R * B i)) * ((1 + Z) * (W * R) / (1 - R)) := hprod_eq
    _ ≤ ((∏ i ∈ Finset.range M, (W * R * B i)) * ρ ^ t) * ((1 + Z) * (W * R) / (1 - R)) :=
        mul_le_mul_of_nonneg_right hprod_split (by positivity)
    _ = ((∏ i ∈ Finset.range M, (W * R * B i)) * ((1 + Z) * (W * R) / (1 - R))) * ρ ^ t := by
        ring

private theorem hasSum_multGeFiber {k : ℕ} (hk : 1 ≤ k) (w z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    HasSum (fun y : (Fin m → ℕ) × ℕ ↦
        let x := (partitionLargestFiberEquiv m).symm y
        w ^ x.2.1.largestPart * z ^ multGeCount x.2.1 k * q ^ x.1)
      (multGeFiberTerm k w z q (natEquivPNat m)) ∧
      ∃ S : ℝ, HasSum (fun y : (Fin m → ℕ) × ℕ ↦
          let x := (partitionLargestFiberEquiv m).symm y
          ‖w ^ x.2.1.largestPart * z ^ multGeCount x.2.1 k * q ^ x.1‖) S ∧
        S ≤ multGeFiberNormBound k ‖w‖ (max ‖z‖ 1) ‖q‖ m := by
  have h1 : ∀ i : Fin m, HasSum (multGePartTerm k z q (i.1 + 1)) _ :=
    fun i ↦ (hasSum_multGePartTerm z hq (Nat.succ_pos i.1)).1
  have h1n : ∀ i : Fin m, Summable fun c ↦ ‖multGePartTerm k z q (i.1 + 1) c‖ :=
    fun i ↦ (hasSum_multGePartTerm z hq (Nat.succ_pos i.1)).2
  have hpi := hasSum_fin_prod_aux m ℂ h1 h1n
  have hpin : Summable fun f : Fin m → ℕ ↦ ‖∏ i : Fin m, multGePartTerm k z q (i.1 + 1) (f i)‖ := by
    have hpos := hasSum_fin_prod_aux m ℝ (g := fun i c ↦ ‖multGePartTerm k z q (i.1 + 1) c‖)
      (S := fun i ↦ ∑' c, ‖multGePartTerm k z q (i.1 + 1) c‖)
      (fun i ↦ (h1n i).hasSum)
      (fun i ↦ (h1n i).congr fun c ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
    refine hpos.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun f ↦ ?_
    exact (norm_prod Finset.univ fun i ↦ multGePartTerm k z q (i.1 + 1) (f i)).le
  have htail := hasSum_multGeLargestTerm hk z hq m
  have hts := tsum_mul_tsum_of_summable_norm hpin htail.2
  rw [hpi.tsum_eq, htail.1.tsum_eq] at hts
  have hprod := (hts ▸ (summable_mul_of_summable_norm hpin htail.2).hasSum).mul_left (w ^ (m + 1))
  have hval :
      w ^ (m + 1) *
          ((∏ i : Fin m, ((1 - (1 - z) * (q ^ k) ^ (i.1 + 1)) / (1 - q ^ (i.1 + 1)))) *
            ((q ^ (m + 1) - (1 - z) * q ^ ((m + 1) * k)) / (1 - q ^ (m + 1)))) =
        multGeFiberTerm k w z q (natEquivPNat m) := by
    change w ^ (m + 1) *
        ((∏ i : Fin m, ((1 - (1 - z) * (q ^ k) ^ (i.1 + 1)) / (1 - q ^ (i.1 + 1)))) *
          ((q ^ (m + 1) - (1 - z) * q ^ ((m + 1) * k)) / (1 - q ^ (m + 1)))) =
      TauCeti.qPochhammer ((1 - z) * q ^ k) (q ^ k) m * w ^ (m + 1) /
        TauCeti.qPochhammer q q (m + 1) * (q ^ (m + 1) - (1 - z) * q ^ ((m + 1) * k))
    have h1q : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0 := fun r h0 ↦ by
      have hlt : ‖q ^ (r + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r)
      rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [Fin.prod_univ_eq_prod_range
        (fun i ↦ (1 - (1 - z) * (q ^ k) ^ (i + 1)) / (1 - q ^ (i + 1))) m,
      Finset.prod_div_distrib, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
    simp_rw [pow_succ']
    have hprod_ne : (∏ x ∈ Finset.range m, (1 - q * q ^ x)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r _
      rw [← pow_succ']
      exact h1q r
    have h1qm : 1 - q * q ^ m ≠ 0 := by rw [← pow_succ']; exact h1q m
    rw [Finset.prod_range_succ]
    field_simp [hprod_ne, h1qm]
  have hpos_pi := hasSum_fin_prod_aux m ℝ (g := fun i c ↦ ‖multGePartTerm k z q (i.1 + 1) c‖)
    (S := fun i ↦ ∑' c, ‖multGePartTerm k z q (i.1 + 1) c‖)
    (fun i ↦ (h1n i).hasSum)
    (fun i ↦ (h1n i).congr fun c ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
  have hpos_norm :
      Summable fun f : Fin m → ℕ ↦ ‖∏ i : Fin m, ‖multGePartTerm k z q (i.1 + 1) (f i)‖‖ :=
    hpos_pi.summable.congr fun f ↦
      (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).symm
  have htail_norm :
      Summable fun r : ℕ ↦ ‖‖(if k ≤ r + 1 then z else 1) * q ^ ((m + 1) * (r + 1))‖‖ :=
    htail.2.congr fun r ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  have htsn := tsum_mul_tsum_of_summable_norm hpos_norm htail_norm
  rw [hpos_pi.tsum_eq, htail.2.hasSum.tsum_eq] at htsn
  have hprodn := (htsn ▸ (summable_mul_of_summable_norm hpos_norm htail_norm).hasSum).mul_left
    ‖w ^ (m + 1)‖
  refine ⟨?_, _, hprodn.congr_fun fun y ↦ ?_, ?_⟩
  · convert hprod.congr_fun fun y ↦ (multGe_fiber_prod_eq hk w z q m y).symm using 1
    exact hval.symm
  · dsimp only
    rw [← multGe_fiber_prod_eq hk w z q m y, norm_mul, norm_mul, norm_prod]
  · rw [norm_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (tsum_nonneg fun _ ↦ norm_nonneg _)
      (Finset.prod_nonneg fun (i : Fin m) _ ↦
        div_nonneg
          (add_nonneg zero_le_one
            (mul_nonneg (le_trans zero_le_one (le_max_right ‖z‖ 1))
              (pow_nonneg (pow_nonneg (norm_nonneg q) k) (i.1 + 1))))
          (sub_pos.mpr (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero i.1))).le))
      (pow_nonneg (norm_nonneg w) _)
    · refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        fun i _ ↦ ?_
      have hq_i_lt : ‖q‖ ^ (i.1 + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero i.1)
      have hgeom :=
        (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) (i.1 + 1)) hq_i_lt).mul_left 1
      have hgeomk : HasSum (fun c : ℕ ↦ if k ≤ c then max ‖z‖ 1 * (‖q‖ ^ (i.1 + 1)) ^ c else 0)
          (max ‖z‖ 1 * (‖q‖ ^ k) ^ (i.1 + 1) * (1 - ‖q‖ ^ (i.1 + 1))⁻¹) := by
        rw [← hasSum_nat_add_iff' k]
        have hfin : ∑ r ∈ Finset.range k,
            (if k ≤ r then max ‖z‖ 1 * (‖q‖ ^ (i.1 + 1)) ^ r else 0) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ ite_eq_right (by have := Finset.mem_range.mp hr; omega)
        rw [hfin, sub_zero]
        refine ((hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) (i.1 + 1)) hq_i_lt).mul_left
          (max ‖z‖ 1 * (‖q‖ ^ k) ^ (i.1 + 1))).congr_fun fun c ↦ ?_
        rw [ite_eq_left (by omega : k ≤ c + k), pow_add, ← pow_mul, ← pow_mul, mul_comm (i.1 + 1) k]
        ring
      have hadd := hgeom.add hgeomk
      have hle_sum : Summable fun c : ℕ ↦ ‖multGePartTerm k z q (i.1 + 1) c‖ := h1n i
      have hsum_le : (∑' c : ℕ, ‖multGePartTerm k z q (i.1 + 1) c‖) ≤
          1 * (1 - ‖q‖ ^ (i.1 + 1))⁻¹ +
            max ‖z‖ 1 * (‖q‖ ^ k) ^ (i.1 + 1) * (1 - ‖q‖ ^ (i.1 + 1))⁻¹ := by
        rw [← hadd.tsum_eq]
        refine hle_sum.tsum_le_tsum (fun c ↦ ?_) hadd.summable
        dsimp [multGePartTerm]
        rw [norm_mul, norm_pow]
        by_cases hc : k ≤ c
        · rw [ite_eq_left hc, ite_eq_left hc, norm_pow]
          have hnonneg1 : 0 ≤ 1 * (‖q‖ ^ (i.1 + 1)) ^ c :=
            mul_nonneg zero_le_one (pow_nonneg (pow_nonneg (norm_nonneg q) (i.1 + 1)) c)
          have hmul_le : ‖z‖ * (‖q‖ ^ (i.1 + 1)) ^ c ≤ max ‖z‖ 1 * (‖q‖ ^ (i.1 + 1)) ^ c :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (pow_nonneg (pow_nonneg (norm_nonneg q) (i.1 + 1)) c)
          linarith
        · rw [ite_eq_right hc, ite_eq_right hc, norm_one, one_mul, norm_pow]
          linarith [pow_nonneg (pow_nonneg (norm_nonneg q) (i.1 + 1)) c]
      calc (∑' c : ℕ, ‖multGePartTerm k z q (i.1 + 1) c‖)
          ≤ 1 * (1 - ‖q‖ ^ (i.1 + 1))⁻¹ +
              max ‖z‖ 1 * (‖q‖ ^ k) ^ (i.1 + 1) * (1 - ‖q‖ ^ (i.1 + 1))⁻¹ := hsum_le
        _ = (1 + max ‖z‖ 1 * (‖q‖ ^ k) ^ (i.1 + 1)) / (1 - ‖q‖ ^ (i.1 + 1)) := by ring
    · have hq_m_lt : ‖q‖ ^ (m + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      have hgeom :=
        (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) (m + 1)) hq_m_lt).mul_left
          ((1 + max ‖z‖ 1) * ‖q‖ ^ (m + 1))
      refine (htail.2.tsum_le_tsum (fun r ↦ ?_) hgeom.summable).trans_eq ?_
      · rw [norm_mul, norm_pow, mul_add, mul_one, pow_add, pow_mul]
        have hle : ‖if k ≤ r + 1 then z else 1‖ ≤ max ‖z‖ 1 := by
          split_ifs
          · exact le_max_left _ _
          · rw [norm_one]; exact le_max_right _ _
        have hq_nn : 0 ≤ ‖q‖ ^ (m + 1) * (‖q‖ ^ (m + 1)) ^ r := by positivity
        calc ‖if k ≤ r + 1 then z else 1‖ * ((‖q‖ ^ (m + 1)) ^ r * ‖q‖ ^ (m + 1))
            ≤ max ‖z‖ 1 * (‖q‖ ^ (m + 1) * (‖q‖ ^ (m + 1)) ^ r) := by
              nlinarith [mul_comm ((‖q‖ ^ (m + 1)) ^ r) (‖q‖ ^ (m + 1))]
          _ ≤ (1 + max ‖z‖ 1) * ‖q‖ ^ (m + 1) * (‖q‖ ^ (m + 1)) ^ r := by nlinarith
      · rw [hgeom.tsum_eq, ← div_eq_mul_inv]

/-- **Equation `\eqref{L function}`**: For `1 ≤ k`, `‖q‖ < 1`, and `‖w * q‖ < 1`, the trivariate
generating function `L(w, z; q)` equals
`\sum_{n \ge 1} \left(\sum_{\pi \in \mathcal{P}(n)} w^{\ell(\pi)} z^{\nu_{d, \ge k}(\pi)}\right)
q^n`. -/
theorem tsum_multGeTrivariateGF_eq {k : ℕ} (hk : 1 ≤ k) {w z q : ℂ}
    (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) :
    (∑' n : ℕ+, (∑ p : Nat.Partition n, w ^ p.largestPart * z ^ multGeCount p k) * q ^ (n : ℕ)) =
      multGeTrivariateGF k w z q := by
  have hWR : ‖w‖ * ‖q‖ < 1 := by rwa [← norm_mul]
  have hB_summ : Summable (multGeFiberNormBound k ‖w‖ (max ‖z‖ 1) ‖q‖) :=
    summable_multGeFiberNormBound hk (norm_nonneg w) (le_trans zero_le_one (le_max_right _ _))
      (norm_nonneg q) hq hWR
  let g : (Σ n : ℕ+, Nat.Partition n) → ℂ :=
    fun x ↦ w ^ x.2.largestPart * z ^ multGeCount x.2 k * q ^ (x.1 : ℕ)
  let e := posPartitionFiberEquiv
  have hfiber_norm : ∀ m : ℕ, Summable fun y : (Fin m → ℕ) × ℕ ↦ ‖g (e.symm ⟨m, y⟩)‖ := by
    intro m
    obtain ⟨_, S, hS, _⟩ := hasSum_multGeFiber hk w z hq m
    exact hS.summable.congr fun y ↦ by
      dsimp only [g, e]
      rw [posPartitionFiberEquiv_symm_largestPart, posPartitionFiberEquiv_symm_multGeCount hk,
        posPartitionFiberEquiv_symm_fst, ((partitionLargestFiberEquiv m).symm y).2.2,
        partitionLargestFiberEquiv_symm_multGeCount hk, partitionLargestFiberEquiv_symm_fst]
  have htsum_norm_summ : Summable fun m : ℕ ↦ ∑' y : (Fin m → ℕ) × ℕ, ‖g (e.symm ⟨m, y⟩)‖ := by
    refine hB_summ.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    obtain ⟨_, S, hS, hSle⟩ := hasSum_multGeFiber hk w z hq m
    have heq : (∑' y : (Fin m → ℕ) × ℕ, ‖g (e.symm ⟨m, y⟩)‖) = S := by
      rw [← hS.tsum_eq]
      refine tsum_congr fun y ↦ ?_
      dsimp only [g, e]
      rw [posPartitionFiberEquiv_symm_largestPart, posPartitionFiberEquiv_symm_multGeCount hk,
        posPartitionFiberEquiv_symm_fst, ((partitionLargestFiberEquiv m).symm y).2.2,
        partitionLargestFiberEquiv_symm_multGeCount hk, partitionLargestFiberEquiv_symm_fst]
    rw [heq]
    exact hSle
  have htrans_norm : Summable fun z' : (Σ m : ℕ, (Fin m → ℕ) × ℕ) ↦ ‖g (e.symm z')‖ :=
    (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hfiber_norm, htsum_norm_summ⟩
  have hsig_norm : Summable fun x : (Σ n : ℕ+, Nat.Partition n) ↦ ‖g x‖ :=
    e.symm.summable_iff.mp htrans_norm
  have hsig : Summable g := hsig_norm.of_norm
  have htrans : Summable fun z' : (Σ m : ℕ, (Fin m → ℕ) × ℕ) ↦ g (e.symm z') :=
    e.symm.summable_iff.mpr hsig
  have hfiber_val : ∀ m : ℕ,
      HasSum (fun y : (Fin m → ℕ) × ℕ ↦ g (e.symm ⟨m, y⟩))
        (multGeFiberTerm k w z q ⟨m + 1, Nat.succ_pos m⟩) := by
    intro m
    exact (hasSum_multGeFiber hk w z hq m).1.congr_fun fun y ↦ by
      dsimp only [g, e]
      rw [posPartitionFiberEquiv_symm_largestPart, posPartitionFiberEquiv_symm_multGeCount hk,
        posPartitionFiberEquiv_symm_fst, ((partitionLargestFiberEquiv m).symm y).2.2,
        partitionLargestFiberEquiv_symm_multGeCount hk, partitionLargestFiberEquiv_symm_fst]
  calc (∑' n : ℕ+, (∑ p : Nat.Partition n, w ^ p.largestPart * z ^ multGeCount p k) * q ^ (n : ℕ))
      = ∑' n : ℕ+, ∑' p : Nat.Partition n, g ⟨n, p⟩ := by
        refine tsum_congr fun n ↦ ?_
        rw [Finset.sum_mul, tsum_fintype]
    _ = ∑' x : (Σ n : ℕ+, Nat.Partition n), g x :=
        (hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).symm
    _ = ∑' z' : (Σ m : ℕ, (Fin m → ℕ) × ℕ), g (e.symm z') :=
        (e.symm.tsum_eq g).symm
    _ = ∑' m : ℕ, ∑' y : (Fin m → ℕ) × ℕ, g (e.symm ⟨m, y⟩) :=
        htrans.tsum_sigma' fun m ↦ (hfiber_val m).summable
    _ = ∑' m : ℕ, multGeFiberTerm k w z q (natEquivPNat m) :=
        tsum_congr fun m ↦ (hfiber_val m).tsum_eq
    _ = multGeTrivariateGF k w z q :=
        natEquivPNat.tsum_eq (multGeFiberTerm k w z q)

/-- **Equation `\eqref{diff}`**: For `1 ≤ k`, `w ≠ 0`, `‖q‖ < 1`, and `‖w * q‖ < 1`, setting
`z = w⁻¹` in `L(w, z; q)` gives
`\sum_{n \ge 0} \left(\sum_{\pi \in \mathcal{P}(n)} w^{\nu_{d, < k}(\pi)}\right) q^n =
1 + \sum_{l \ge 1} \text{multLtFiberTerm}(k, w, q, l)`. -/
theorem tsum_weightedMultLtCount_eq {k : ℕ} (hk : 1 ≤ k) {w q : ℂ}
    (hw : w ≠ 0) (hq : ‖q‖ < 1) (hwq : ‖w * q‖ < 1) :
    (∑' n : ℕ, weightedMultLtCount k w n * q ^ n) =
      1 + ∑' l : ℕ+, multLtFiberTerm k w q l := by
  have hL := tsum_multGeTrivariateGF_eq hk (z := w⁻¹) hq hwq
  rw [multGeTrivariateGF_def] at hL
  have hfib : (∑' l : ℕ+, multGeFiberTerm k w w⁻¹ q l) = ∑' l : ℕ+, multLtFiberTerm k w q l :=
    tsum_congr fun l ↦ (multLtFiberTerm_eq_multGeFiberTerm k hw q l).symm
  rw [hfib] at hL
  have hpnat_eq :
      (∑' n : ℕ+, weightedMultLtCount k w n * q ^ (n : ℕ)) =
        ∑' n : ℕ+, (∑ p : Nat.Partition n, w ^ p.largestPart * (w⁻¹) ^ multGeCount p k) *
          q ^ (n : ℕ) := by
    refine tsum_congr fun n ↦ ?_
    congr 1
    rw [weightedMultLtCount_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [multLtCount_def]
    have hle := multGeCount_le_largestPart p k
    have hsub : p.largestPart = (p.largestPart - multGeCount p k) + multGeCount p k :=
      (Nat.sub_add_cancel hle).symm
    conv_rhs => rw [hsub, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
  have hsumm_pnat : Summable fun n : ℕ+ ↦ weightedMultLtCount k w n * q ^ (n : ℕ) := by
    have hWR : ‖w‖ * ‖q‖ < 1 := by rwa [← norm_mul]
    have hB_summ := summable_multGeFiberNormBound hk (norm_nonneg w)
      (le_trans zero_le_one (le_max_right ‖w⁻¹‖ 1)) (norm_nonneg q) hq hWR
    let e := posPartitionFiberEquiv
    let g : (Σ n : ℕ+, Nat.Partition n) → ℂ :=
      fun x ↦ w ^ x.2.largestPart * (w⁻¹) ^ multGeCount x.2 k * q ^ (x.1 : ℕ)
    have hfiber_norm : ∀ m : ℕ, Summable fun y : (Fin m → ℕ) × ℕ ↦ ‖g (e.symm ⟨m, y⟩)‖ := by
      intro m
      obtain ⟨_, S, hS, _⟩ := hasSum_multGeFiber hk w w⁻¹ hq m
      exact hS.summable.congr fun y ↦ by
        dsimp only [g, e]
        rw [posPartitionFiberEquiv_symm_largestPart, posPartitionFiberEquiv_symm_multGeCount hk,
          posPartitionFiberEquiv_symm_fst, ((partitionLargestFiberEquiv m).symm y).2.2,
          partitionLargestFiberEquiv_symm_multGeCount hk, partitionLargestFiberEquiv_symm_fst]
    have htsum_norm_summ : Summable fun m : ℕ ↦ ∑' y : (Fin m → ℕ) × ℕ, ‖g (e.symm ⟨m, y⟩)‖ := by
      refine hB_summ.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      obtain ⟨_, S, hS, hSle⟩ := hasSum_multGeFiber hk w w⁻¹ hq m
      have heq : (∑' y : (Fin m → ℕ) × ℕ, ‖g (e.symm ⟨m, y⟩)‖) = S := by
        rw [← hS.tsum_eq]
        refine tsum_congr fun y ↦ ?_
        dsimp only [g, e]
        rw [posPartitionFiberEquiv_symm_largestPart, posPartitionFiberEquiv_symm_multGeCount hk,
          posPartitionFiberEquiv_symm_fst, ((partitionLargestFiberEquiv m).symm y).2.2,
          partitionLargestFiberEquiv_symm_multGeCount hk, partitionLargestFiberEquiv_symm_fst]
      rw [heq]
      exact hSle
    have hsig_norm : Summable fun x : (Σ n : ℕ+, Nat.Partition n) ↦ ‖g x‖ :=
      e.symm.summable_iff.mp
        ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hfiber_norm, htsum_norm_summ⟩)
    have h0 := hsig_norm.sigma
    refine Summable.of_norm_bounded h0 fun n ↦ ?_
    have heq_n : weightedMultLtCount k w n * q ^ (n : ℕ) = ∑ p : Nat.Partition n, g ⟨n, p⟩ := by
      rw [weightedMultLtCount_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [g]
      rw [multLtCount_def]
      have hle := multGeCount_le_largestPart p k
      have hsub : p.largestPart = (p.largestPart - multGeCount p k) + multGeCount p k :=
        (Nat.sub_add_cancel hle).symm
      conv_rhs => rw [hsub, pow_add]
      rw [mul_assoc (w ^ (p.largestPart - multGeCount p k)), ← mul_pow, mul_inv_cancel₀ hw,
        one_pow, mul_one]
    rw [heq_n]
    exact (norm_sum_le Finset.univ fun p : Nat.Partition n ↦ g ⟨n, p⟩).trans_eq
      (tsum_fintype _).symm
  have hsumm_nat : Summable fun n : ℕ ↦ weightedMultLtCount k w n * q ^ n := by
    rw [← summable_nat_add_iff 1]
    rw [← natEquivPNat.summable_iff] at hsumm_pnat
    exact hsumm_pnat
  rw [hsumm_nat.tsum_eq_zero_add, weightedMultLtCount_zero, pow_zero, mul_one,
    ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ weightedMultLtCount k w n * q ^ n),
    hpnat_eq, hL]

/-! ### Equation `\eqref{std}` and Theorem 2.9 (`\eqref{QGFNmulti<k}`) -/

private theorem multipliable_real_one_sub_pow_mul {q : ℂ} (hq : ‖q‖ < 1) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    Multipliable fun n : ℕ ↦ 1 - ‖q‖ ^ (n + 1) * a := by
  have hm_c : Multipliable fun n : ℕ ↦ (1 : ℂ) - (‖q‖ : ℂ) ^ (n + 1) * (a : ℂ) :=
    TauCeti.multipliable_one_sub_pow_mul (by simpa using hq) (a : ℂ)
  have hfn : (fun n : ℕ ↦ ‖(1 : ℂ) - (‖q‖ : ℂ) ^ (n + 1) * (a : ℂ)‖) =
      fun n : ℕ ↦ 1 - ‖q‖ ^ (n + 1) * a := by
    ext n
    have hsub_nn : 0 ≤ 1 - ‖q‖ ^ (n + 1) * a := sub_nonneg.mpr (by
      calc ‖q‖ ^ (n + 1) * a ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) ha1 ha0 zero_le_one
        _ = 1 := one_mul 1)
    have hcast : (1 : ℂ) - (‖q‖ : ℂ) ^ (n + 1) * (a : ℂ) =
        ((1 - ‖q‖ ^ (n + 1) * a : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hsub_nn]
  have hp :
      HasProd (fun n : ℕ ↦ 1 - ‖q‖ ^ (n + 1) * a)
        ‖∏' n : ℕ, ((1 : ℂ) - (‖q‖ : ℂ) ^ (n + 1) * (a : ℂ))‖ := by
    simpa [HasProd, hfn] using hm_c.hasProd.norm
  exact hp.multipliable

private theorem pos_qPochhammerInf_norm {q : ℂ} (hq : ‖q‖ < 1) :
    0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
  have hne : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by simpa using hq) (by simpa using hq)
  have hnn : 0 ≤ TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
    rw [TauCeti.qPochhammerInf_def]
    refine mul_nonneg (sub_nonneg.mpr hq.le) (tprod_nonneg fun n ↦ sub_nonneg.mpr ?_)
    calc ‖q‖ ^ (n + 1) * ‖q‖ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) hq.le (norm_nonneg q) zero_le_one
      _ = 1 := one_mul 1
  exact lt_of_le_of_ne hnn hne.symm

private theorem qPochhammer_mul_qPochhammerInf_norm {q : ℂ} (hq : ‖q‖ < 1) :
    ∀ m : ℕ,
      TauCeti.qPochhammer ‖q‖ ‖q‖ m * TauCeti.qPochhammerInf (‖q‖ * ‖q‖ ^ m) ‖q‖ =
        TauCeti.qPochhammerInf ‖q‖ ‖q‖
  | 0 => by simp
  | m + 1 => by
    rw [TauCeti.qPochhammer_succ, mul_assoc, ← qPochhammer_mul_qPochhammerInf_norm hq m]
    congr 1
    rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def]
    have hm : Multipliable fun n : ℕ ↦ 1 - ‖q‖ ^ (n + 1 + 1) * (‖q‖ * ‖q‖ ^ m) :=
      (multipliable_real_one_sub_pow_mul hq (‖q‖ * ‖q‖ ^ (m + 1)) (by positivity) (by
        calc ‖q‖ * ‖q‖ ^ (m + 1) ≤ 1 * 1 :=
              mul_le_mul hq.le (pow_le_one₀ (norm_nonneg q) hq.le)
                (pow_nonneg (norm_nonneg q) (m + 1)) zero_le_one
          _ = 1 := one_mul 1)).congr fun n ↦ by
        rw [pow_succ' (‖q‖) m, pow_succ (‖q‖) (n + 1)]
        ring
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - ‖q‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ m)) hm]
    have h0 : 1 - ‖q‖ * ‖q‖ ^ (m + 1) = 1 - ‖q‖ ^ (0 + 1) * (‖q‖ * ‖q‖ ^ m) := by
      rw [zero_add, pow_one, pow_succ']
    rw [h0]
    refine congr_arg ((1 - ‖q‖ * ‖q‖ ^ m) * ·)
      (congr_arg ((1 - ‖q‖ ^ (0 + 1) * (‖q‖ * ‖q‖ ^ m)) * ·)
        (congr_arg (fun f : ℕ → ℝ ↦ ∏' n, f n) (funext fun n ↦ ?_)))
    rw [pow_succ (‖q‖) (n + 1), pow_succ' (‖q‖) m]
    ring

private theorem qPochhammer_self_norm_ge_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ ‖TauCeti.qPochhammer q q m‖ := by
  have hfin : TauCeti.qPochhammer ‖q‖ ‖q‖ m ≤ ‖TauCeti.qPochhammer q q m‖ := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
    refine prod_le_prod_of_nonneg (Finset.range m) (fun i _ ↦ sub_nonneg.mpr ?_) fun i _ ↦ ?_
    · calc ‖q‖ * ‖q‖ ^ i ≤ 1 * 1 :=
          mul_le_mul hq.le (pow_le_one₀ (norm_nonneg q) hq.le) (pow_nonneg (norm_nonneg q) i)
            zero_le_one
      _ = 1 := one_mul 1
    · calc 1 - ‖q‖ * ‖q‖ ^ i = ‖(1 : ℂ)‖ - ‖q * q ^ i‖ := by rw [norm_one, norm_mul, norm_pow]
        _ ≤ ‖1 - q * q ^ i‖ := norm_sub_norm_le _ _
  have htail : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ TauCeti.qPochhammer ‖q‖ ‖q‖ m := by
    rw [← qPochhammer_mul_qPochhammerInf_norm hq m]
    have hle1 : TauCeti.qPochhammerInf (‖q‖ * ‖q‖ ^ m) ‖q‖ ≤ 1 := by
      rw [TauCeti.qPochhammerInf_def]
      have h0 : 1 - ‖q‖ * ‖q‖ ^ m ≤ 1 := by
        have : 0 ≤ ‖q‖ * ‖q‖ ^ m := by positivity
        linarith
      have hm : Multipliable fun n : ℕ ↦ 1 - ‖q‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ m) :=
        multipliable_real_one_sub_pow_mul hq (‖q‖ * ‖q‖ ^ m) (by positivity) (by
          calc ‖q‖ * ‖q‖ ^ m ≤ 1 * 1 :=
                mul_le_mul hq.le (pow_le_one₀ (norm_nonneg q) hq.le) (pow_nonneg (norm_nonneg q) m)
                  zero_le_one
            _ = 1 := one_mul 1)
      have hprod_le1 : (∏' n : ℕ, (1 - ‖q‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ m))) ≤ 1 := by
        refine le_of_tendsto' hm.hasProd fun s ↦ ?_
        calc ∏ n ∈ s, (1 - ‖q‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ m))
            ≤ ∏ _n ∈ s, (1 : ℝ) :=
              prod_le_prod_of_nonneg s (fun n _ ↦ sub_nonneg.mpr ?_)
                (fun n _ ↦ sub_le_self (1 : ℝ) (by positivity))
          _ = 1 := Finset.prod_const_one
        calc ‖q‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ m) ≤ 1 * (1 * 1) :=
              mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le)
                (mul_le_mul hq.le (pow_le_one₀ (norm_nonneg q) hq.le)
                  (pow_nonneg (norm_nonneg q) m) zero_le_one)
                (by positivity) zero_le_one
          _ = 1 := by ring
      have h0_nonneg : 0 ≤ 1 - ‖q‖ * ‖q‖ ^ m := sub_nonneg.mpr (by
        calc ‖q‖ * ‖q‖ ^ m ≤ 1 * 1 := mul_le_mul hq.le (pow_le_one₀ (norm_nonneg q) hq.le)
              (pow_nonneg (norm_nonneg q) m) zero_le_one
          _ = 1 := one_mul 1)
      have hp_nonneg : 0 ≤ ∏' n : ℕ, (1 - ‖q‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ m)) :=
        tprod_nonneg fun n ↦ sub_nonneg.mpr (by
          calc ‖q‖ ^ (n + 1) * (‖q‖ * ‖q‖ ^ m) ≤ 1 * (1 * 1) :=
                mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le)
                  (mul_le_mul hq.le (pow_le_one₀ (norm_nonneg q) hq.le)
                    (pow_nonneg (norm_nonneg q) m) zero_le_one)
                  (by positivity) zero_le_one
            _ = 1 := by ring)
      nlinarith
    have hq_nonneg : 0 ≤ TauCeti.qPochhammer ‖q‖ ‖q‖ m := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr ?_
      calc ‖q‖ * ‖q‖ ^ i ≤ 1 * 1 := mul_le_mul hq.le (pow_le_one₀ (norm_nonneg q) hq.le)
            (pow_nonneg (norm_nonneg q) i) zero_le_one
        _ = 1 := one_mul 1
    nlinarith
  exact htail.trans hfin

private theorem summable_pnat_pow_div_qPochhammer_bound {q : ℂ} {R : ℝ}
    (hR0 : 0 ≤ R) (hRq : R * ‖q‖ < 1) :
    Summable fun l : ℕ+ ↦ (R * ‖q‖) ^ (l : ℕ) / TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
  rw [← natEquivPNat.summable_iff]
  refine ((summable_geometric_of_lt_one (by positivity) hRq).mul_left
    (R * ‖q‖ / TauCeti.qPochhammerInf ‖q‖ ‖q‖)).congr fun m ↦ ?_
  change (R * ‖q‖ / TauCeti.qPochhammerInf ‖q‖ ‖q‖) * (R * ‖q‖) ^ m =
    (R * ‖q‖) ^ (m + 1) / TauCeti.qPochhammerInf ‖q‖ ‖q‖
  rw [pow_succ']
  ring

private theorem summable_and_tsum_pnat_pow_div_qPochhammer_zero {z q : ℂ}
    (hq : ‖q‖ < 1) (hzq : ‖z‖ < 1) :
    (Summable fun l : ℕ+ ↦ z ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) ∧
      (∑' l : ℕ+, z ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) =
        1 / TauCeti.qPochhammerInf z q - 1 := by
  have hsumm_nat : Summable fun m : ℕ ↦ z ^ m / TauCeti.qPochhammer q q m :=
    (QCalculus.summable_qBinomial_term (a := 0) (z := z) (q := q) hq hzq).congr
      fun m ↦ by simp [div_eq_inv_mul]
  refine ⟨natEquivPNat.summable_iff.mp ((summable_nat_add_iff 1).mpr hsumm_nat), ?_⟩
  have hqb := QCalculus.tsum_qBinomial (a := 0) (z := z) (q := q) hq hzq
  simp only [TauCeti.qPochhammer_zero_left, zero_mul, TauCeti.qPochhammerInf_zero_left,
    one_div] at hqb
  have hqb' : (∑' m : ℕ, z ^ m / TauCeti.qPochhammer q q m) =
      1 / TauCeti.qPochhammerInf z q := by
    rw [one_div, ← hqb]
    exact tsum_congr fun m ↦ by simp [div_eq_inv_mul]
  rw [hsumm_nat.tsum_eq_zero_add, pow_zero, TauCeti.qPochhammer_zero, div_one,
    ← tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ z ^ m / TauCeti.qPochhammer q q m)] at hqb'
  exact eq_sub_of_add_eq' hqb'

/-- **Equation `\eqref{std}`**: For `‖q‖ < 1`,
`\sum_{l \ge 1} \frac{l q^l}{(q; q)_l} =
\frac{1}{(q; q)_\infty} \sum_{n \ge 1} \frac{q^n}{1 - q^n}`. -/
theorem tsum_pnat_pow_div_qPochhammer_eq_inv_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' l : ℕ+, (l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) =
      (1 / TauCeti.qPochhammerInf q q) * ∑' n : ℕ+, q ^ (n : ℕ) / (1 - q ^ (n : ℕ)) := by
  let r : ℝ := min (1 / 2) ((1 - ‖q‖) / (2 * ‖q‖ + 1))
  have hr0 : 0 < r := by
    have : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    positivity
  have h1r_q : (1 + r) * ‖q‖ < 1 := by
    have hr_le : r ≤ (1 - ‖q‖) / (2 * ‖q‖ + 1) := min_le_right _ _
    have hpos_d : 0 < 2 * ‖q‖ + 1 := by positivity
    rw [le_div_iff₀ hpos_d] at hr_le
    nlinarith [norm_nonneg q]
  let c : ℝ := TauCeti.qPochhammerInf ‖q‖ ‖q‖
  have hc0 : 0 < c := pos_qPochhammerInf_norm hq
  let F : ℕ+ → ℂ → ℂ := fun l z ↦ (z * q) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)
  let u : ℕ+ → ℝ := fun l ↦ ((1 + r) * ‖q‖) ^ (l : ℕ) / c
  have hu : Summable u := summable_pnat_pow_div_qPochhammer_bound (by positivity) h1r_q
  have hF_diff : ∀ l : ℕ+, DifferentiableOn ℂ (F l) (Metric.ball 1 r) := fun l ↦ by
    change DifferentiableOn ℂ (fun z : ℂ ↦ (z * q) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ))
      (Metric.ball 1 r)
    fun_prop
  have hF_le : ∀ (l : ℕ+) (z : ℂ), z ∈ Metric.ball 1 r → ‖F l z‖ ≤ u l := by
    intro l z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ 1 + r := by
      calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
        _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := by rw [norm_one]; linarith
        _ = 1 + r := add_comm r 1
    dsimp [F, u]
    rw [norm_div, norm_pow, norm_mul]
    exact div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hz_norm (norm_nonneg q)) _)
      hc0 (qPochhammer_self_norm_ge_qPochhammerInf hq (l : ℕ))
  have hderiv_sum := Complex.hasSum_deriv_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le
    (Metric.mem_ball_self hr0)
  have hF_deriv : ∀ l : ℕ+,
      deriv (F l) 1 = (l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) := fun l ↦ by
    have hd : HasDerivAt (F l) ((l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) 1 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (z * q) ^ (l : ℕ)) ((l : ℂ) * q ^ (l : ℕ)) 1 := by
        have hmul : HasDerivAt (fun z : ℂ ↦ z * q) q 1 := by
          simpa using (hasDerivAt_id (1 : ℂ)).mul_const q
        have hp := hmul.pow (l : ℕ)
        have hval : (↑(l : ℕ) : ℂ) * (1 * q) ^ ((l : ℕ) - 1) * q = (l : ℂ) * q ^ (l : ℕ) := by
          rw [one_mul]
          have hsucc : ((l : ℕ) - 1) + 1 = (l : ℕ) := Nat.sub_add_cancel l.pos
          calc (↑(l : ℕ) : ℂ) * q ^ ((l : ℕ) - 1) * q
              = (↑(l : ℕ) : ℂ) * (q ^ ((l : ℕ) - 1) * q) := by ring
            _ = (↑(l : ℕ) : ℂ) * q ^ (((l : ℕ) - 1) + 1) := by rw [← pow_succ]
            _ = (l : ℂ) * q ^ (l : ℕ) := by rw [hsucc]
        convert hp using 1
        exact hval.symm
      exact h1.div_const (TauCeti.qPochhammer q q (l : ℕ))
    exact hd.deriv
  have hfun_eq : ∀ᶠ z in nhds (1 : ℂ),
      (∑' l : ℕ+, F l z) = 1 / TauCeti.qPochhammerInf (z * q) q - 1 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr0] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ 1 + r := by
      calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
        _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := by rw [norm_one]; linarith
        _ = 1 + r := add_comm r 1
    have hzq : ‖z * q‖ < 1 := by
      calc ‖z * q‖ = ‖z‖ * ‖q‖ := norm_mul z q
        _ ≤ (1 + r) * ‖q‖ := mul_le_mul_of_nonneg_right hz_norm (norm_nonneg q)
        _ < 1 := h1r_q
    exact (summable_and_tsum_pnat_pow_div_qPochhammer_zero hq hzq).2
  have hd_rhs :
      HasDerivAt (fun z : ℂ ↦ 1 / TauCeti.qPochhammerInf (z * q) q - 1)
        ((1 / TauCeti.qPochhammerInf q q) * ∑' n : ℕ+, q ^ (n : ℕ) / (1 - q ^ (n : ℕ))) 1 := by
    have hden_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * q) q) 1 :=
      ((TauCeti.differentiable_qPochhammerInf_left hq).comp (differentiable_id.mul_const q)) 1
    have hinv := (hdiff.hasDerivAt.inv (by simpa using hden_ne)).sub_const (1 : ℂ)
    have heq_shift : (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * q) q) =
        fun z : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1) * z) := by
      ext z
      rw [TauCeti.qPochhammerInf_def]
      have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1 + 1) * z :=
        (TauCeti.multipliable_one_sub_pow_mul hq (z * q)).congr fun n ↦ by
          rw [pow_add, pow_one]; ring
      rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1) * z) hm]
      simp [pow_add, pow_one, mul_assoc, mul_comm q z]
    let f : ℕ → ℂ → ℂ := fun n z ↦ 1 - q ^ (n + 1) * z
    have hf_ne : ∀ n : ℕ, f n 1 ≠ 0 := fun n h0 ↦ by
      have hlt : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      have hq1 : q ^ (n + 1) = 1 := by dsimp [f] at h0; linear_combination -h0
      rw [hq1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) Set.univ := fun n ↦ by
      dsimp [f]; fun_prop
    have hlog : ∀ n : ℕ, logDeriv (f n) 1 = -q ^ (n + 1) / (1 - q ^ (n + 1)) := fun n ↦ by
      have hd : HasDerivAt (f n) (-q ^ (n + 1)) 1 := by
        simpa [f] using ((hasDerivAt_id (1 : ℂ)).const_mul (q ^ (n + 1))).const_sub 1
      rw [logDeriv_apply, hd.deriv]
      simp [f]
    have hlog_sum : Summable fun n : ℕ ↦ logDeriv (f n) 1 := by
      simp_rw [hlog]
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (‖q‖ / (1 - ‖q‖))) fun n ↦ ?_
      have hden_ge : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
        have hle : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
          rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n)
        calc 1 - ‖q‖ ≤ ‖(1 : ℂ)‖ - ‖q ^ (n + 1)‖ := by rw [norm_one]; linarith
          _ ≤ ‖1 - q ^ (n + 1)‖ := norm_sub_norm_le _ _
      rw [norm_div, norm_neg, norm_pow, pow_succ']
      exact (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg q) (pow_nonneg (norm_nonneg q) n))
        (sub_pos.mpr hq) hden_ge).trans_eq (div_mul_eq_mul_div _ _ _).symm
    have htend : MultipliableLocallyUniformlyOn f Set.univ :=
      (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_univ continuousOn_const
        (fun _ _ ↦ hq) continuous_id.continuousOn).multipliableLocallyUniformlyOn
    have hnez : ∏' n : ℕ, f n 1 ≠ 0 := by
      have h0 : (∏' n : ℕ, f n 1) = TauCeti.qPochhammerInf q q := by
        have hfun := congrFun heq_shift 1
        simpa [f] using hfun.symm
      rw [h0]; exact hden_ne
    have hld := logDeriv_tprod_eq_tsum isOpen_univ (Set.mem_univ 1) hf_ne hf_diff hlog_sum htend
      hnez
    have hld' : deriv (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * q) q) 1 /
        TauCeti.qPochhammerInf q q = ∑' n : ℕ, -q ^ (n + 1) / (1 - q ^ (n + 1)) := by
      have h := hld
      rw [← heq_shift, logDeriv_apply, one_mul] at h
      simpa [hlog] using h
    have hderiv_den : deriv (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * q) q) 1 =
        TauCeti.qPochhammerInf q q * ∑' n : ℕ, -q ^ (n + 1) / (1 - q ^ (n + 1)) := by
      rw [← hld', mul_div_cancel₀ _ hden_ne]
    convert hinv using 1
    · ext z; simp [one_div]
    · rw [hderiv_den, one_mul, one_div,
        tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ q ^ n / (1 - q ^ n))]
      have hneg_tsum : (∑' n : ℕ, -q ^ (n + 1) / (1 - q ^ (n + 1))) =
          -∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1)) := by
        rw [← tsum_neg]
        exact tsum_congr fun n ↦ by ring
      rw [hneg_tsum]
      field_simp [hden_ne]
  have hderiv_eq := Filter.EventuallyEq.deriv_eq hfun_eq
  rw [hderiv_eq, hd_rhs.deriv] at hderiv_sum
  simp_rw [hF_deriv] at hderiv_sum
  exact hderiv_sum.tsum_eq

private theorem hasDerivAt_prod_range_one {m : ℕ} {f : ℕ → ℂ → ℂ} {f' : ℕ → ℂ}
    (hf0 : ∀ r ∈ Finset.range m, f r 1 = 1)
    (hfd : ∀ r ∈ Finset.range m, HasDerivAt (f r) (f' r) 1) :
    HasDerivAt (fun w : ℂ ↦ ∏ r ∈ Finset.range m, f r w) (∑ r ∈ Finset.range m, f' r) 1 := by
  induction m with
  | zero => simp [hasDerivAt_const]
  | succ m ih =>
    have hm_sub : ∀ r ∈ Finset.range m, r ∈ Finset.range (m + 1) :=
      fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))
    have ih' := ih (fun r hr ↦ hf0 r (hm_sub r hr)) (fun r hr ↦ hfd r (hm_sub r hr))
    have hlast := hfd m (Finset.self_mem_range_succ m)
    have hprod_one : (∏ r ∈ Finset.range m, f r 1) = 1 :=
      Finset.prod_eq_one fun r hr ↦ hf0 r (hm_sub r hr)
    have hmul := ih'.mul hlast
    rw [hprod_one, one_mul, hf0 m (Finset.self_mem_range_succ m), mul_one] at hmul
    convert hmul using 1
    · ext w; exact Finset.prod_range_succ (fun r ↦ f r w) m
    · rw [Finset.sum_range_succ]

private theorem hasDerivAt_multLtFiberTerm_one {k : ℕ} (q : ℂ) (l : ℕ+) :
    HasDerivAt (fun w : ℂ ↦ multLtFiberTerm k w q l)
      (((l : ℂ) * q ^ (l : ℕ) - q ^ ((l : ℕ) * k)) / TauCeti.qPochhammer q q (l : ℕ) -
        (q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) *
          ∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k)) 1 := by
  let m : ℕ := (l : ℕ) - 1
  have hl_eq : (l : ℕ) = m + 1 := (Nat.sub_add_cancel l.pos).symm
  let A : ℂ → ℂ := fun w ↦
    TauCeti.qPochhammer ((w - 1) / w * q ^ k) (q ^ k) m / TauCeti.qPochhammer q q (l : ℕ)
  let B : ℂ → ℂ := fun w ↦
    w ^ (l : ℕ) * q ^ (l : ℕ) - (w ^ (l : ℕ) - w ^ m) * q ^ ((l : ℕ) * k)
  have hrat : HasDerivAt (fun w : ℂ ↦ (w - 1) / w) 1 1 := by
    have h := ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).div (hasDerivAt_id (1 : ℂ)) one_ne_zero
    convert h using 1
    · ext w; simp
    · norm_num
  have hA : HasDerivAt A
      (-(1 / TauCeti.qPochhammer q q (l : ℕ)) * ∑ r ∈ Finset.range m, q ^ ((r + 1) * k)) 1 := by
    have hprod : HasDerivAt
        (fun w : ℂ ↦ ∏ r ∈ Finset.range m, (1 - ((w - 1) / w * q ^ k) * (q ^ k) ^ r))
        (-∑ r ∈ Finset.range m, q ^ ((r + 1) * k)) 1 := by
      have hterm : ∀ r ∈ Finset.range m,
          HasDerivAt (fun w : ℂ ↦ 1 - ((w - 1) / w * q ^ k) * (q ^ k) ^ r)
            (-q ^ ((r + 1) * k)) 1 := fun r _ ↦ by
        have h := ((hrat.mul_const (q ^ k)).mul_const ((q ^ k) ^ r)).const_sub (1 : ℂ)
        convert h using 1
        rw [← pow_mul, add_mul, one_mul, add_comm (r * k) k, pow_add]
        ring
      have hp := hasDerivAt_prod_range_one (fun r _ ↦ by simp) hterm
      convert hp using 1
      rw [Finset.sum_neg_distrib]
    have hqP : A = fun w : ℂ ↦
        (∏ r ∈ Finset.range m, (1 - ((w - 1) / w * q ^ k) * (q ^ k) ^ r)) /
          TauCeti.qPochhammer q q (l : ℕ) := by
      ext w
      dsimp [A]
      rw [TauCeti.qPochhammer_def]
    rw [hqP]
    convert hprod.div_const (TauCeti.qPochhammer q q (l : ℕ)) using 1
    ring
  have hB : HasDerivAt B ((l : ℂ) * q ^ (l : ℕ) - q ^ ((l : ℕ) * k)) 1 := by
    have hp1 : HasDerivAt (fun w : ℂ ↦ w ^ (l : ℕ)) (l : ℂ) 1 := by
      simpa using hasDerivAt_pow (l : ℕ) (1 : ℂ)
    have hp2 : HasDerivAt (fun w : ℂ ↦ w ^ m) (m : ℂ) 1 := by
      simpa using hasDerivAt_pow m (1 : ℂ)
    have hdB := (hp1.mul_const (q ^ (l : ℕ))).sub ((hp1.sub hp2).mul_const (q ^ ((l : ℕ) * k)))
    convert hdB using 1
    have hm_cast : (l : ℂ) - (m : ℂ) = 1 := by
      rw [hl_eq]; push_cast; ring
    linear_combination q ^ ((l : ℕ) * k) * hm_cast
  have hmul := hA.mul hB
  have hA1 : A 1 = 1 / TauCeti.qPochhammer q q (l : ℕ) := by
    simp [A]
  have hB1 : B 1 = q ^ (l : ℕ) := by
    simp [B]
  rw [hA1, hB1] at hmul
  convert hmul using 1
  · rfl
  · ring

private theorem tsum_pnat_sub_term {f : ℕ+ → ℂ} (hf : Summable f) (k : ℕ+) :
    (∑' n : ℕ+, f n) - f k = ∑' n : {n : ℕ+ // n ≠ k}, f n.1 := by
  have hsub : Summable fun n : {n : ℕ+ // n ≠ k} ↦ f n.1 :=
    hf.comp_injective Subtype.val_injective
  have h1 : Filter.Tendsto (fun s : Finset {n : ℕ+ // n ≠ k} ↦ f k + ∑ n ∈ s, f n.1)
      Filter.atTop (nhds (f k + ∑' n : {n : ℕ+ // n ≠ k}, f n.1)) :=
    (hsub.hasSum).const_add (f k)
  have h2 : Filter.Tendsto (fun s : Finset {n : ℕ+ // n ≠ k} ↦ f k + ∑ n ∈ s, f n.1)
      Filter.atTop (nhds (∑' n : ℕ+, f n)) := by
    have hmap : Filter.Tendsto
        (fun s : Finset {n : ℕ+ // n ≠ k} ↦ insert k (s.map ⟨Subtype.val, Subtype.val_injective⟩))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro t
      refine ⟨t.subtype (· ≠ k), fun s hs x hx ↦ ?_⟩
      by_cases hxk : x = k
      · subst hxk; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxk⟩, hs ?_, rfl⟩)
        exact Finset.mem_subtype.mpr hx
    refine (hf.hasSum.comp hmap).congr fun s ↦ ?_
    have hk_not : k ∉ s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _; exact x.2
    simp [Finset.sum_insert hk_not]
  have heq := tendsto_nhds_unique h1 h2
  linear_combination -heq

/-- **Theorem 2.9** (`\label{Multiplicity<k}`, `\eqref{QGFNmulti<k}`): For every positive integer
`k ≥ 1` and `‖q‖ < 1`,
`\sum_{n \ge 0} \nu_{D, < k}(n) q^n = \frac{1}{(q; q)_\infty} \sum_{n \ge 1, n \ne k}
\frac{q^n}{1 - q^n}`. -/
theorem tsum_sumMultLtCount_eq {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sumMultLtCount n k : ℂ) * q ^ n) =
      (1 / TauCeti.qPochhammerInf q q) *
        ∑' n : {n : ℕ+ // (n : ℕ) ≠ k}, q ^ (n : ℕ) / (1 - q ^ (n : ℕ)) := by
  let r : ℝ := min (1 / 2) ((1 - ‖q‖) / (2 * ‖q‖ + 1))
  have hr0 : 0 < r := by
    have : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    positivity
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have h1r_q : (1 + r) * ‖q‖ < 1 := by
    have hr_le : r ≤ (1 - ‖q‖) / (2 * ‖q‖ + 1) := min_le_right _ _
    have hpos_d : 0 < 2 * ‖q‖ + 1 := by positivity
    rw [le_div_iff₀ hpos_d] at hr_le
    nlinarith [norm_nonneg q]
  let c : ℝ := TauCeti.qPochhammerInf ‖q‖ ‖q‖
  have hc0 : 0 < c := pos_qPochhammerInf_norm hq
  -- 1. Differentiate LHS `\sum_{n \ge 0} weightedMultLtCount k w n * q ^ n` at `w = 1`
  let F : ℕ → ℂ → ℂ := fun n w ↦ weightedMultLtCount k w n * q ^ n
  let u : ℕ → ℝ := fun n ↦ (Fintype.card (Nat.Partition n) : ℝ) * ((1 + r) * ‖q‖) ^ n
  have hu_summ : Summable u := by
    have hs := summable_norm_weightedMissingCount 1 (w := (1 : ℂ))
      (q := (((1 + r) * ‖q‖ : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact h1r_q)
      (by rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact h1r_q) 1
    refine hs.congr fun n ↦ ?_
    rw [weightedMissingCount_def]
    dsimp only [u]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball 1 r) := fun n ↦ by
    change DifferentiableOn ℂ (fun w : ℂ ↦ weightedMultLtCount k w n * q ^ n) (Metric.ball 1 r)
    dsimp only [weightedMultLtCount]
    fun_prop
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball 1 r → ‖F n w‖ ≤ u n := by
    intro n w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm : ‖w‖ ≤ 1 + r := by
      calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
        _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := by rw [norm_one]; linarith
        _ = 1 + r := add_comm r 1
    dsimp [F, u, weightedMultLtCount]
    rw [norm_mul, norm_pow]
    have hsum_le : ‖∑ p : Nat.Partition n, w ^ multLtCount p k‖ ≤
        (Fintype.card (Nat.Partition n) : ℝ) * (1 + r) ^ n := by
      calc ‖∑ p : Nat.Partition n, w ^ multLtCount p k‖
          ≤ ∑ p : Nat.Partition n, ‖w ^ multLtCount p k‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Nat.Partition n, (1 + r) ^ n := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [norm_pow]
            have hle_n : multLtCount p k ≤ n := by
              rw [multLtCount_def]
              exact (Nat.sub_le _ _).trans p.largestPart_le
            calc ‖w‖ ^ multLtCount p k ≤ (1 + r) ^ multLtCount p k :=
                  pow_le_pow_left₀ (norm_nonneg w) hw_norm _
              _ ≤ (1 + r) ^ n := pow_le_pow_right₀ (by linarith) hle_n
        _ = (Fintype.card (Nat.Partition n) : ℝ) * (1 + r) ^ n := by simp
    calc ‖∑ p : Nat.Partition n, w ^ multLtCount p k‖ * ‖q‖ ^ n
        ≤ ((Fintype.card (Nat.Partition n) : ℝ) * (1 + r) ^ n) * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = (Fintype.card (Nat.Partition n) : ℝ) * ((1 + r) * ‖q‖) ^ n := by
          rw [mul_pow]; ring
  have hderiv_lhs := Complex.hasSum_deriv_of_summable_norm hu_summ hF_diff Metric.isOpen_ball hF_le
    (Metric.mem_ball_self hr0)
  have hF_deriv : ∀ n : ℕ, deriv (F n) 1 = (sumMultLtCount n k : ℂ) * q ^ n := fun n ↦ by
    have hd : HasDerivAt (F n) ((sumMultLtCount n k : ℂ) * q ^ n) 1 := by
      have hsum : HasDerivAt (fun w : ℂ ↦ ∑ p : Nat.Partition n, w ^ multLtCount p k)
          (∑ p : Nat.Partition n, (multLtCount p k : ℂ)) 1 := by
        have hterm : ∀ p ∈ (Finset.univ : Finset (Nat.Partition n)),
            HasDerivAt (fun w : ℂ ↦ w ^ multLtCount p k) (multLtCount p k : ℂ) 1 := fun p _ ↦ by
          simpa using hasDerivAt_pow (multLtCount p k) (1 : ℂ)
        simpa using HasDerivAt.fun_sum hterm
      dsimp only [F, weightedMultLtCount]
      convert hsum.mul_const (q ^ n) using 1
      rw [sumMultLtCount_def, Nat.cast_sum]
    exact hd.deriv
  -- 2. Differentiate RHS `\sum_{l \ge 1} multLtFiberTerm k w q l` at `w = 1`
  let G : ℕ+ → ℂ → ℂ := fun l w ↦ multLtFiberTerm k w q l
  let v : ℕ+ → ℝ := fun l ↦ multGeFiberNormBound k (1 + r) 2 ‖q‖ ((l : ℕ) - 1)
  have hv_summ : Summable v := by
    rw [← natEquivPNat.summable_iff]
    exact summable_multGeFiberNormBound hk (by positivity) (by norm_num) (norm_nonneg q) hq h1r_q
  have hG_diff : ∀ l : ℕ+, DifferentiableOn ℂ (G l) (Metric.ball 1 r) := fun l ↦ by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_ne : w ≠ 0 := by
      intro h0; subst h0; rw [zero_sub, norm_neg, norm_one] at hw; linarith
    change DifferentiableWithinAt ℂ (fun w : ℂ ↦ multLtFiberTerm k w q l) (Metric.ball 1 r) w
    dsimp only [multLtFiberTerm]
    simp_rw [TauCeti.qPochhammer_def]
    fun_prop (disch := assumption)
  have hG_le : ∀ (l : ℕ+) (w : ℂ), w ∈ Metric.ball 1 r → ‖G l w‖ ≤ v l := by
    intro l w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm : ‖w‖ ≤ 1 + r := by
      calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
        _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := by rw [norm_one]; linarith
        _ = 1 + r := add_comm r 1
    have hw_ge : 1 / 2 ≤ ‖w‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖1 - w‖ ≤ ‖(1 : ℂ) - (1 - w)‖ := norm_sub_norm_le (1 : ℂ) (1 - w)
      have hsub : (1 : ℂ) - (1 - w) = w := by ring
      have hsym : ‖1 - w‖ = ‖w - 1‖ := norm_sub_rev 1 w
      rw [hsub, hsym, norm_one] at h1
      linarith
    have hw_ne : w ≠ 0 := by
      intro h0; subst h0; rw [norm_zero] at hw_ge; linarith
    have hwinv_le : max ‖w⁻¹‖ 1 ≤ 2 := by
      rw [norm_inv]
      refine max_le ?_ (by norm_num)
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    let m : ℕ := (l : ℕ) - 1
    have hl_eq : (l : ℕ) = m + 1 := (Nat.sub_add_cancel l.pos).symm
    obtain ⟨hsum_l, S, hS, hSle⟩ := hasSum_multGeFiber hk w w⁻¹ hq m
    have hnorm_le_S : ‖multGeFiberTerm k w w⁻¹ q (natEquivPNat m)‖ ≤ S := by
      rw [← hsum_l.tsum_eq, ← hS.tsum_eq]
      exact norm_tsum_le_tsum_norm hS.summable
    have hS_le_v : S ≤ v l := by
      refine hSle.trans ?_
      dsimp [v, multGeFiberNormBound]
      have hden_pos : ∀ i : ℕ, 0 < 1 - ‖q‖ ^ (i + 1) :=
        fun i ↦ sub_pos.mpr (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero i))
      have hnum_le : (1 + max ‖w⁻¹‖ 1) * ‖q‖ ^ (m + 1) ≤ (1 + 2) * ‖q‖ ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg q) _)
      have hterm_le : ∀ i : Fin m,
          (1 + max ‖w⁻¹‖ 1 * (‖q‖ ^ k) ^ (i.1 + 1)) / (1 - ‖q‖ ^ (i.1 + 1)) ≤
            (1 + 2 * (‖q‖ ^ k) ^ (i.1 + 1)) / (1 - ‖q‖ ^ (i.1 + 1)) := fun i ↦ by
        refine div_le_div_of_nonneg_right ?_ (hden_pos i.1).le
        have hq_nn : 0 ≤ (‖q‖ ^ k) ^ (i.1 + 1) :=
          pow_nonneg (pow_nonneg (norm_nonneg q) k) (i.1 + 1)
        nlinarith
      have hterm_nonneg : ∀ (C : ℝ), 0 ≤ C → ∀ i : Fin m,
          0 ≤ (1 + C * (‖q‖ ^ k) ^ (i.1 + 1)) / (1 - ‖q‖ ^ (i.1 + 1)) := fun C hC i ↦
        div_nonneg
          (add_nonneg zero_le_one (mul_nonneg hC (pow_nonneg (pow_nonneg (norm_nonneg q) k) _)))
          (hden_pos i.1).le
      have htail_nonneg : ∀ (C : ℝ), 0 ≤ C →
          0 ≤ (1 + C) * ‖q‖ ^ (m + 1) / (1 - ‖q‖ ^ (m + 1)) := fun C hC ↦
        div_nonneg (mul_nonneg (add_nonneg zero_le_one hC) (pow_nonneg (norm_nonneg q) _))
          (hden_pos m).le
      have hmax_nn : 0 ≤ max ‖w⁻¹‖ 1 := le_trans zero_le_one (le_max_right _ 1)
      gcongr
      · exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ hterm_nonneg _ hmax_nn i)
          (htail_nonneg _ hmax_nn)
      · exact htail_nonneg _ hmax_nn
      · exact Finset.prod_nonneg fun i _ ↦ hterm_nonneg 2 (by norm_num) i
      · exact fun i _ ↦ hterm_nonneg _ hmax_nn i
      · exact (hden_pos _).le
      · exact (hden_pos m).le
    have hgl : G l w = multGeFiberTerm k w w⁻¹ q (natEquivPNat m) := by
      dsimp [G]
      rw [multLtFiberTerm_eq_multGeFiberTerm k hw_ne q l]
      congr 1
      exact Subtype.ext hl_eq
    rw [hgl]
    exact hnorm_le_S.trans hS_le_v
  have hderiv_rhs := Complex.hasSum_deriv_of_summable_norm hv_summ hG_diff Metric.isOpen_ball hG_le
    (Metric.mem_ball_self hr0)
  have hfun_eq :
      (fun w : ℂ ↦ ∑' n : ℕ, F n w) =ᶠ[nhds (1 : ℂ)] fun w : ℂ ↦ 1 + ∑' l : ℕ+, G l w := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr0] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm : ‖w‖ ≤ 1 + r := by
      calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
        _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := by rw [norm_one]; linarith
        _ = 1 + r := add_comm r 1
    have hw_ne : w ≠ 0 := by
      intro h0; subst h0; rw [zero_sub, norm_neg, norm_one] at hw; linarith
    have hwq : ‖w * q‖ < 1 := by
      calc ‖w * q‖ = ‖w‖ * ‖q‖ := norm_mul w q
        _ ≤ (1 + r) * ‖q‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg q)
        _ < 1 := h1r_q
    exact tsum_weightedMultLtCount_eq hk hw_ne hq hwq
  rw [Filter.EventuallyEq.deriv_eq hfun_eq, deriv_const_add] at hderiv_lhs
  simp_rw [hF_deriv] at hderiv_lhs
  -- 3. Evaluate `\sum_{l \ge 1} deriv (G l) 1` (`\eqref{first term}`, `\eqref{second term}`,
  --    `\eqref{prefinal exp}`, `\eqref{std}`, `\eqref{QGFNmulti<k}`)
  have hG_deriv : ∀ l : ℕ+,
      deriv (G l) 1 =
        (l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) -
          (q ^ k) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) -
          (q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) *
            ∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k) := fun l ↦ by
    have hd := (hasDerivAt_multLtFiberTerm_one (k := k) q l).deriv
    dsimp [G]
    rw [hd, sub_div, ← pow_mul]
    ring
  have h1qk : 1 - q ^ k ≠ 0 := by
    intro h0
    have hlt : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hqk_norm : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqk1_norm : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  -- First sum: `\sum_{l \ge 1} l q^l / (q; q)_l` (`\eqref{std}`)
  have hs1_eq : (∑' l : ℕ+, (l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) =
      (1 / TauCeti.qPochhammerInf q q) * ∑' n : ℕ+, q ^ (n : ℕ) / (1 - q ^ (n : ℕ)) :=
    tsum_pnat_pow_div_qPochhammer_eq_inv_qPochhammerInf hq
  have hs1_summ :
      Summable fun l : ℕ+ ↦ (l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) := by
    let F1 : ℕ+ → ℂ → ℂ := fun l z ↦ (z * q) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)
    let u1 : ℕ+ → ℝ := fun l ↦ ((1 + r) * ‖q‖) ^ (l : ℕ) / c
    have hu1 : Summable u1 := summable_pnat_pow_div_qPochhammer_bound (by positivity) h1r_q
    have hd1 := Complex.hasSum_deriv_of_summable_norm hu1
      (fun l ↦ by
        change DifferentiableOn ℂ (fun z : ℂ ↦ (z * q) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ))
          (Metric.ball 1 r)
        fun_prop)
      Metric.isOpen_ball (fun l z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hz_norm : ‖z‖ ≤ 1 + r := by
          calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
            _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ ≤ r + 1 := by rw [norm_one]; linarith
            _ = 1 + r := add_comm r 1
        dsimp only [F1, u1]
        rw [norm_div, norm_pow, norm_mul]
        exact div_le_div₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hz_norm (norm_nonneg q)) _)
          hc0 (qPochhammer_self_norm_ge_qPochhammerInf hq (l : ℕ)))
      (Metric.mem_ball_self hr0)
    refine hd1.summable.congr fun l ↦ ?_
    have hd : HasDerivAt (F1 l) ((l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) 1 := by
      have hmul : HasDerivAt (fun z : ℂ ↦ z * q) q 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).mul_const q
      have hp := hmul.pow (l : ℕ)
      have hdiv := hp.div_const (TauCeti.qPochhammer q q (l : ℕ))
      have hval : (↑(l : ℕ) : ℂ) * (1 * q) ^ ((l : ℕ) - 1) * q / TauCeti.qPochhammer q q (l : ℕ) =
          (l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) := by
        rw [one_mul]
        have hsucc : ((l : ℕ) - 1) + 1 = (l : ℕ) := Nat.sub_add_cancel l.pos
        calc (↑(l : ℕ) : ℂ) * q ^ ((l : ℕ) - 1) * q / TauCeti.qPochhammer q q (l : ℕ)
            = (↑(l : ℕ) : ℂ) * (q ^ ((l : ℕ) - 1) * q) / TauCeti.qPochhammer q q (l : ℕ) := by ring
          _ = (↑(l : ℕ) : ℂ) * q ^ (((l : ℕ) - 1) + 1) / TauCeti.qPochhammer q q (l : ℕ) := by
              rw [← pow_succ]
          _ = (l : ℂ) * q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) := by rw [hsucc]
      convert hdiv using 1
      exact hval.symm
    exact hd.deriv
  -- Second sum: `\sum_{l \ge 1} (q^k)^l / (q; q)_l = 1 / (q^k; q)_\infty - 1`
  have hs2_summ : Summable fun l : ℕ+ ↦ (q ^ k) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) :=
    (summable_and_tsum_pnat_pow_div_qPochhammer_zero hq hqk_norm).1
  have hs2_eq : (∑' l : ℕ+, (q ^ k) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) =
      1 / TauCeti.qPochhammerInf (q ^ k) q - 1 :=
    (summable_and_tsum_pnat_pow_div_qPochhammer_zero hq hqk_norm).2
  -- Third sum: `\sum_{l \ge 1} (q^l / (q; q)_l) \sum_{r < l - 1} q^{(r + 1)k}`
  have hterm3_eq : ∀ l : ℕ+,
      (q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) *
          ∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k) =
        (q ^ k / (1 - q ^ k)) * (q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) -
          (1 / (1 - q ^ k)) * ((q ^ (k + 1)) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) := by
    intro l
    have hmul : (1 - q ^ k) * ∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k) =
        q ^ k - q ^ ((l : ℕ) * k) := by
      have hshift : ∀ r : ℕ, (1 - q ^ k) * q ^ ((r + 1) * k) =
          q ^ ((r + 1) * k) - q ^ ((r + 2) * k) := fun r ↦ by
        rw [show (r + 2) * k = (r + 1) * k + k by ring, pow_add]
        ring
      rw [Finset.mul_sum]
      simp_rw [hshift]
      have htel := Finset.sum_range_sub' (fun r : ℕ ↦ q ^ ((r + 1) * k)) ((l : ℕ) - 1)
      have hsucc : ((l : ℕ) - 1) + 1 = (l : ℕ) := Nat.sub_add_cancel l.pos
      rw [htel, hsucc, zero_add, one_mul]
    have hsum_eq : ∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k) =
        (q ^ k - q ^ ((l : ℕ) * k)) / (1 - q ^ k) := by
      calc (∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k))
          = ((1 - q ^ k) * ∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k)) / (1 - q ^ k) :=
            (mul_div_cancel_left₀ _ h1qk).symm
        _ = (q ^ k - q ^ ((l : ℕ) * k)) / (1 - q ^ k) := by rw [hmul]
    rw [hsum_eq]
    have hpow_k1 : (q ^ (k + 1)) ^ (l : ℕ) = q ^ (l : ℕ) * q ^ ((l : ℕ) * k) := by
      rw [pow_succ', mul_pow, ← pow_mul, mul_comm k (l : ℕ)]
    rw [hpow_k1]
    field_simp [h1qk]
  have hs3a_summ : Summable fun l : ℕ+ ↦ q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) :=
    (summable_and_tsum_pnat_pow_div_qPochhammer_zero hq hq).1
  have hs3a_eq : (∑' l : ℕ+, q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) =
      1 / TauCeti.qPochhammerInf q q - 1 :=
    (summable_and_tsum_pnat_pow_div_qPochhammer_zero hq hq).2
  have hs3b_summ :
      Summable fun l : ℕ+ ↦ (q ^ (k + 1)) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ) :=
    (summable_and_tsum_pnat_pow_div_qPochhammer_zero hq hqk1_norm).1
  have hs3b_eq : (∑' l : ℕ+, (q ^ (k + 1)) ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) =
      1 / TauCeti.qPochhammerInf (q ^ (k + 1)) q - 1 :=
    (summable_and_tsum_pnat_pow_div_qPochhammer_zero hq hqk1_norm).2
  have hs3_summ :
      Summable fun l : ℕ+ ↦
        (q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) *
          ∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k) := by
    simp_rw [hterm3_eq]
    exact (hs3a_summ.mul_left _).sub (hs3b_summ.mul_left _)
  have hs3_eq :
      (∑' l : ℕ+, (q ^ (l : ℕ) / TauCeti.qPochhammer q q (l : ℕ)) *
          ∑ r ∈ Finset.range ((l : ℕ) - 1), q ^ ((r + 1) * k)) =
        (q ^ k / (1 - q ^ k)) * (1 / TauCeti.qPochhammerInf q q - 1) -
          (1 / (1 - q ^ k)) * (1 / TauCeti.qPochhammerInf (q ^ (k + 1)) q - 1) := by
    simp_rw [hterm3_eq]
    rw [((hs3a_summ.mul_left _).tsum_sub (hs3b_summ.mul_left _)), tsum_mul_left, tsum_mul_left,
      hs3a_eq, hs3b_eq]
  have hrhs_tsum :
      (∑' l : ℕ+, deriv (G l) 1) =
        (1 / TauCeti.qPochhammerInf q q) * ∑' n : ℕ+, q ^ (n : ℕ) / (1 - q ^ (n : ℕ)) -
          (q ^ k / (1 - q ^ k)) * (1 / TauCeti.qPochhammerInf q q) := by
    simp_rw [hG_deriv]
    rw [((hs1_summ.sub hs2_summ).tsum_sub hs3_summ), (hs1_summ.tsum_sub hs2_summ),
      hs1_eq, hs2_eq, hs3_eq]
    have hqinf_succ : TauCeti.qPochhammerInf (q ^ k) q =
        (1 - q ^ k) * TauCeti.qPochhammerInf (q ^ (k + 1)) q := by
      rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def]
      have hm_k : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1 + 1) * q ^ k :=
        (TauCeti.multipliable_one_sub_pow_mul hq (q ^ (k + 1))).congr fun n ↦ by
          rw [pow_add, pow_one]; ring
      rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1) * q ^ k) hm_k, ← mul_assoc,
        mul_assoc (1 - q ^ k)]
      have h0_k : (1 - q ^ (0 + 1) * q ^ k) * ∏' b : ℕ, (1 - q ^ (b + 1 + 1) * q ^ k) =
          (1 - q ^ (k + 1)) * ∏' n : ℕ, (1 - q ^ (n + 1) * q ^ (k + 1)) := by
        have h1 : 1 - q ^ (0 + 1) * q ^ k = 1 - q ^ (k + 1) := by
          rw [zero_add, pow_one, pow_succ']
        rw [h1]
        congr 1
        exact tprod_congr fun n ↦ by rw [pow_succ q (n + 1), pow_succ' q k]; ring
      rw [h0_k]
    have hqinf_ne : TauCeti.qPochhammerInf (q ^ (k + 1)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqk1_norm
    rw [hqinf_succ]
    field_simp [h1qk, hqinf_ne]
    ring
  have hhas_tot := hderiv_rhs.tsum_eq.symm.trans hrhs_tsum
  have hfinal_eq :
      (∑' n : ℕ, (sumMultLtCount n k : ℂ) * q ^ n) =
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' n : {n : ℕ+ // (n : ℕ) ≠ k}, q ^ (n : ℕ) / (1 - q ^ (n : ℕ)) := by
    rw [hderiv_lhs.tsum_eq, hhas_tot]
    have hsumm_q : Summable fun n : ℕ+ ↦ q ^ (n : ℕ) / (1 - q ^ (n : ℕ)) := by
      rw [← natEquivPNat.summable_iff]
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (‖q‖ / (1 - ‖q‖))) fun n ↦ ?_
      have hden_ge : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
        have hle : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
          rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n)
        calc 1 - ‖q‖ ≤ ‖(1 : ℂ)‖ - ‖q ^ (n + 1)‖ := by rw [norm_one]; linarith
          _ ≤ ‖1 - q ^ (n + 1)‖ := norm_sub_norm_le _ _
      change ‖q ^ (n + 1) / (1 - q ^ (n + 1))‖ ≤ ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ n
      rw [norm_div, norm_pow, pow_succ']
      exact (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg q) (pow_nonneg (norm_nonneg q) n))
        (sub_pos.mpr hq) hden_ge).trans_eq (div_mul_eq_mul_div _ _ _).symm
    let kPNat : ℕ+ := ⟨k, hk⟩
    have hsub := tsum_pnat_sub_term hsumm_q kPNat
    have htype_eq :
        (∑' n : {n : ℕ+ // n ≠ kPNat}, q ^ (n.1 : ℕ) / (1 - q ^ (n.1 : ℕ))) =
          ∑' n : {n : ℕ+ // (n : ℕ) ≠ k}, q ^ (n.1 : ℕ) / (1 - q ^ (n.1 : ℕ)) := by
      let eSub : {n : ℕ+ // n ≠ kPNat} ≃ {n : ℕ+ // (n : ℕ) ≠ k} :=
        { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (Subtype.ext h)⟩
          invFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact eSub.tsum_eq (fun x : {n : ℕ+ // (n : ℕ) ≠ k} ↦ q ^ (x.1 : ℕ) / (1 - q ^ (x.1 : ℕ)))
    rw [← htype_eq, ← hsub]
    dsimp [kPNat]
    ring
  exact hfinal_eq

end Papers.arxiv_2604_12557
