module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2604_19134.KnnDiscriminantEigenvectors

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Characteristic Polynomial and Full Spectrum of $T_{\sigma_a}$ on $K_{n,n}$

Formalizes the full eigenvalue multiset, spectrum, and largest-eigenvalue characterization of
Theorem 5.3 from Section 5 of Sho Kubota and Kiyoto Yoshino, *Arc search in
graphs via Szegedy walks* (`arXiv:2604.19134v1`, `main_02.tex`).

## Main declarations

- **Theorem 5.3 (`\label{0908-3}`, full characteristic polynomial and spectrum of $T_{\sigma_a}$)**:
  `charpoly_discriminantMatrix_knnGraph`, `roots_charpoly_discriminantMatrix_knnGraph`,
  `mem_spectrum_discriminantMatrix_knnGraph_iff`,
  `spectrum_discriminantMatrix_knnGraph_of_three_le`,
  `spectrum_discriminantMatrix_knnGraph_two`,
  `knnLargestEigenvalue_mem_spectrum_discriminantMatrix_knnGraph`,
  `le_knnLargestEigenvalue_of_mem_spectrum_discriminantMatrix_knnGraph`,
  `theorem_5_3_knn_one_erratum`.

## Source correspondence

- Section 5 (`main_02.tex`, lines 744–793): Theorem 5.3 full eigenvalue list
  with algebraic multiplicities `{[±λ(n)]^1, [±μ(n)]^1, [0]^{2n - 4}}` and identification of
  $\lambda(n)$ as the largest eigenvalue of $T_{\sigma_a}$.

## Formalization Notes

- **Theorem 5.3 & Equation `\eqref{0908-1}` (`main_02.tex:744–768`, under $\mathbb{N} = \{1, 2,
  \dots\}$ at `main_02.tex:1101`)**: Stated for general $K_{n,n}$ without the restriction $n \ge 2$.
  At $n = 1$ ($K_{1,1} \cong K_2$), $\Delta(1) = 1$, so $\Delta(1) - 1\sqrt{\Delta(1)} = 0$
  makes `\eqref{0908-1}` divide by zero (`knnPrincipalEigenvector a₀ = 0`, norm `0 ≠ 1`),
  $\lambda(1) = 0 < 1 = \mu(1)$ is not the largest eigenvalue, the multiplicity $2n - 4 = -2 < 0$ is
  negative, and $\mathrm{Spec}(T_{\sigma_{a_0}}) = \{-1, 1\}$ does not contain $\lambda(1) = 0$.
  Proved in `theorem_5_3_knn_one_erratum`; all `n ≥ 2` formulas above carry the sharp `2 ≤ n`
  hypothesis (`spectrum_discriminantMatrix_knnGraph_two` separates $n = 2$ where $2n - 4 = 0$).
-/

public section

namespace Papers.arxiv_2604_19134

open Finset Matrix SimpleGraph

/-! ### Full Characteristic Polynomial and Spectrum of $T_{\sigma_a}$ -/

section FullSpectrum

private noncomputable def knnIdx1 {n : ℕ} (hn : 2 ≤ n) (i₀ : Fin n) : Fin n :=
  ⟨(i₀.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private lemma knnIdx1_ne {n : ℕ} (hn : 2 ≤ n) (i₀ : Fin n) : knnIdx1 hn i₀ ≠ i₀ := by
  rcases i₀ with ⟨k, hk⟩
  intro h
  have h1 : (k + 1) % n = k := congrArg Fin.val h
  have hcases : k + 1 < n ∨ k + 1 = n := by omega
  rcases hcases with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [heq, Nat.mod_self] at h1; omega

private noncomputable def knnZeroLeftVec {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart)
    (i : Fin n) : Fin n ⊕ Fin n → ℂ
  | Sum.inl k => if k = i then 1 else if k = knnIdx1 hn (knnDartLeft a) then -1 else 0
  | Sum.inr _ => 0

private lemma knnZeroLeftVec_mulVec_eq_zero {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart)
    {i : Fin n} (hi0 : i ≠ knnDartLeft a) (hi1 : i ≠ knnIdx1 hn (knnDartLeft a)) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ
        knnZeroLeftVec hn a i = 0 := by
  refine discriminantMatrix_knnGraph_mulVec_eq_zero_of_orth a ?_ rfl ?_ ?_
  · dsimp [knnZeroLeftVec]
    have hne0 : knnDartLeft a ≠ knnIdx1 hn (knnDartLeft a) := (knnIdx1_ne hn (knnDartLeft a)).symm
    simp [hi0.symm, hne0]
  · have hmem : knnIdx1 hn (knnDartLeft a) ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hi1.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _ hmem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase (knnIdx1 hn (knnDartLeft a)),
        knnZeroLeftVec hn a i (Sum.inl k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ knnIdx1 hn (knnDartLeft a) := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [knnZeroLeftVec, hki, hk1]
    rw [hrest, add_zero]
    simp [knnZeroLeftVec, hi1.symm]
  · simp [knnZeroLeftVec]

private noncomputable def knnZeroRightVec {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart)
    (j : Fin n) : Fin n ⊕ Fin n → ℂ
  | Sum.inl _ => 0
  | Sum.inr l => if l = j then 1 else if l = knnIdx1 hn (knnDartRight a) then -1 else 0

private lemma knnZeroRightVec_mulVec_eq_zero {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart)
    {j : Fin n} (hj0 : j ≠ knnDartRight a) (hj1 : j ≠ knnIdx1 hn (knnDartRight a)) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ
        knnZeroRightVec hn a j = 0 := by
  refine discriminantMatrix_knnGraph_mulVec_eq_zero_of_orth a rfl ?_ ?_ ?_
  · dsimp [knnZeroRightVec]
    have hne0 : knnDartRight a ≠ knnIdx1 hn (knnDartRight a) :=
      (knnIdx1_ne hn (knnDartRight a)).symm
    simp [hj0.symm, hne0]
  · simp [knnZeroRightVec]
  · have hmem : knnIdx1 hn (knnDartRight a) ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨hj1.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hmem]
    have hrest : ∑ l ∈ (Finset.univ.erase j).erase (knnIdx1 hn (knnDartRight a)),
        knnZeroRightVec hn a j (Sum.inr l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl1 : l ≠ knnIdx1 hn (knnDartRight a) := (Finset.mem_erase.mp hl).1
      have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [knnZeroRightVec, hlj, hl1]
    rw [hrest, add_zero]
    simp [knnZeroRightVec, hj1.symm]

private noncomputable def knnFourVec {n : ℕ} (a : (knnGraph n).Dart) : Fin 4 → (Fin n ⊕ Fin n → ℂ)
  | 0 => knnPrincipalEigenvector a
  | 1 => knnBipartiteSignFlip (knnPrincipalEigenvector a)
  | 2 => knnSecondEigenvector a
  | 3 => knnBipartiteSignFlip (knnSecondEigenvector a)

private lemma dotProduct_star_bipartite_real {n : ℕ} (a : (knnGraph n).Dart)
    {u w : Fin n ⊕ Fin n → ℂ} {uL vL uR vR wL zL wR zR : ℝ}
    (huL : ∀ i : Fin n, u (Sum.inl i) = if i = knnDartLeft a then (uL : ℂ) else (vL : ℂ))
    (huR : ∀ j : Fin n, u (Sum.inr j) = if j = knnDartRight a then (uR : ℂ) else (vR : ℂ))
    (hwL : ∀ i : Fin n, w (Sum.inl i) = if i = knnDartLeft a then (wL : ℂ) else (zL : ℂ))
    (hwR : ∀ j : Fin n, w (Sum.inr j) = if j = knnDartRight a then (wR : ℂ) else (zR : ℂ)) :
    dotProduct (star u) w =
      (((uL * wL + ((n : ℝ) - 1) * (vL * zL)) +
        (uR * wR + ((n : ℝ) - 1) * (vR * zR)) : ℝ) : ℂ) := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Pi.star_apply]
  have hL : (∑ i : Fin n, star (u (Sum.inl i)) * w (Sum.inl i)) =
      ((uL * wL + ((n : ℝ) - 1) * (vL * zL) : ℝ) : ℂ) := by
    have hpt (i : Fin n) : star (u (Sum.inl i)) * w (Sum.inl i) =
        if i = knnDartLeft a then ((uL * wL : ℝ) : ℂ) else ((vL * zL : ℝ) : ℂ) := by
      rw [huL i, hwL i]; split_ifs <;> simp
    simp_rw [hpt, sum_fin_ite_eq_complex]
    push_cast; ring
  have hR : (∑ j : Fin n, star (u (Sum.inr j)) * w (Sum.inr j)) =
      ((uR * wR + ((n : ℝ) - 1) * (vR * zR) : ℝ) : ℂ) := by
    have hpt (j : Fin n) : star (u (Sum.inr j)) * w (Sum.inr j) =
        if j = knnDartRight a then ((uR * wR : ℝ) : ℂ) else ((vR * zR : ℝ) : ℂ) := by
      rw [huR j, hwR j]; split_ifs <;> simp
    simp_rw [hpt, sum_fin_ite_eq_complex]
    push_cast; ring
  rw [hL, hR]
  push_cast; ring

private lemma knnFourVec_dot_eq_zero_of_ne {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart)
    {r s : Fin 4} (hrs : r ≠ s) :
    dotProduct (star (knnFourVec a r)) (knnFourVec a s) = 0 := by
  let c : ℝ := 1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))
  let α : ℝ := (-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2
  let β : ℝ := (-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2
  have hαβ : α * β + ((n : ℝ) - 1) = 0 := by
    have hsqD : Real.sqrt (knnDiscriminant n) ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by
      rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
    dsimp [α, β]
    calc ((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2) *
            ((-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2) + ((n : ℝ) - 1)
        = ((n : ℝ) ^ 2 - Real.sqrt (knnDiscriminant n) ^ 2) / 4 + ((n : ℝ) - 1) := by ring
      _ = 0 := by rw [hsqD]; ring
  have h0L : ∀ i, knnFourVec a 0 (Sum.inl i) =
      if i = knnDartLeft a then ((c * α : ℝ) : ℂ) else (c : ℂ) := by
    intro i; dsimp [knnFourVec, c, α]; rw [knnPrincipalEigenvector_def]
    simp only [inl_eq_fst_or_snd_iff]
    split_ifs <;> push_cast <;> ring
  have h0R : ∀ j, knnFourVec a 0 (Sum.inr j) =
      if j = knnDartRight a then ((c * α : ℝ) : ℂ) else (c : ℂ) := by
    intro j; dsimp [knnFourVec, c, α]; rw [knnPrincipalEigenvector_def]
    simp only [inr_eq_fst_or_snd_iff]
    split_ifs <;> push_cast <;> ring
  have h1L : ∀ i, knnFourVec a 1 (Sum.inl i) =
      if i = knnDartLeft a then ((c * α : ℝ) : ℂ) else (c : ℂ) := by
    intro i; dsimp [knnFourVec]; rw [knnBipartiteSignFlip_inl]; exact h0L i
  have h1R : ∀ j, knnFourVec a 1 (Sum.inr j) =
      if j = knnDartRight a then ((-c * α : ℝ) : ℂ) else ((-c : ℝ) : ℂ) := by
    intro j; dsimp [knnFourVec]
    rw [knnBipartiteSignFlip_inr, show knnPrincipalEigenvector a = knnFourVec a 0 from rfl, h0R j]
    split_ifs <;> push_cast <;> ring
  have h2L : ∀ i, knnFourVec a 2 (Sum.inl i) =
      if i = knnDartLeft a then (β : ℂ) else ((1 : ℝ) : ℂ) := by
    intro i; simp [knnFourVec, β]
  have h2R : ∀ j, knnFourVec a 2 (Sum.inr j) =
      if j = knnDartRight a then ((-β : ℝ) : ℂ) else ((-1 : ℝ) : ℂ) := by
    intro j; dsimp [knnFourVec, β]; rw [knnSecondEigenvector_inr]; split_ifs <;> simp
  have h3L : ∀ i, knnFourVec a 3 (Sum.inl i) =
      if i = knnDartLeft a then (β : ℂ) else ((1 : ℝ) : ℂ) := by
    intro i; dsimp [knnFourVec]; rw [knnBipartiteSignFlip_inl]; exact h2L i
  have h3R : ∀ j, knnFourVec a 3 (Sum.inr j) =
      if j = knnDartRight a then (β : ℂ) else ((1 : ℝ) : ℂ) := by
    intro j; dsimp [knnFourVec, β]; rw [knnBipartiteSignFlip_inr, knnSecondEigenvector_inr]
    split_ifs <;> simp
  fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact False.elim (hrs rfl)
  · rw [dotProduct_star_bipartite_real a h0L h0R h1L h1R]; push_cast; ring
  · rw [dotProduct_star_bipartite_real a h0L h0R h2L h2R]; push_cast; ring
  · rw [dotProduct_star_bipartite_real a h0L h0R h3L h3R]
    have hz : ((c * α * β + ((n : ℝ) - 1) * (c * 1)) +
        (c * α * β + ((n : ℝ) - 1) * (c * 1))) = 0 := by
      calc (c * α * β + ((n : ℝ) - 1) * (c * 1)) + (c * α * β + ((n : ℝ) - 1) * (c * 1))
          = 2 * c * (α * β + ((n : ℝ) - 1)) := by ring
        _ = 0 := by rw [hαβ, mul_zero]
    rw [hz, Complex.ofReal_zero]
  · rw [dotProduct_star_bipartite_real a h1L h1R h0L h0R]; push_cast; ring
  · exact False.elim (hrs rfl)
  · rw [dotProduct_star_bipartite_real a h1L h1R h2L h2R]
    have hz : ((c * α * β + ((n : ℝ) - 1) * (c * 1)) +
        (-c * α * -β + ((n : ℝ) - 1) * (-c * -1))) = 0 := by
      calc (c * α * β + ((n : ℝ) - 1) * (c * 1)) + (-c * α * -β + ((n : ℝ) - 1) * (-c * -1))
          = 2 * c * (α * β + ((n : ℝ) - 1)) := by ring
        _ = 0 := by rw [hαβ, mul_zero]
    rw [hz, Complex.ofReal_zero]
  · rw [dotProduct_star_bipartite_real a h1L h1R h3L h3R]; push_cast; ring
  · rw [dotProduct_star_bipartite_real a h2L h2R h0L h0R]; push_cast; ring
  · rw [dotProduct_star_bipartite_real a h2L h2R h1L h1R]
    have hz : ((β * (c * α) + ((n : ℝ) - 1) * (1 * c)) +
        (-β * (-c * α) + ((n : ℝ) - 1) * (-1 * -c))) = 0 := by
      calc (β * (c * α) + ((n : ℝ) - 1) * (1 * c)) +
            (-β * (-c * α) + ((n : ℝ) - 1) * (-1 * -c))
          = 2 * c * (α * β + ((n : ℝ) - 1)) := by ring
        _ = 0 := by rw [hαβ, mul_zero]
    rw [hz, Complex.ofReal_zero]
  · exact False.elim (hrs rfl)
  · rw [dotProduct_star_bipartite_real a h2L h2R h3L h3R]; push_cast; ring
  · rw [dotProduct_star_bipartite_real a h3L h3R h0L h0R]
    have hz : ((β * (c * α) + ((n : ℝ) - 1) * (1 * c)) +
        (β * (c * α) + ((n : ℝ) - 1) * (1 * c))) = 0 := by
      calc (β * (c * α) + ((n : ℝ) - 1) * (1 * c)) + (β * (c * α) + ((n : ℝ) - 1) * (1 * c))
          = 2 * c * (α * β + ((n : ℝ) - 1)) := by ring
        _ = 0 := by rw [hαβ, mul_zero]
    rw [hz, Complex.ofReal_zero]
  · rw [dotProduct_star_bipartite_real a h3L h3R h1L h1R]; push_cast; ring
  · rw [dotProduct_star_bipartite_real a h3L h3R h2L h2R]; push_cast; ring
  · exact False.elim (hrs rfl)

private lemma knnFourVec_dot_self_ne_zero {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart)
    (r : Fin 4) :
    dotProduct (star (knnFourVec a r)) (knnFourVec a r) ≠ 0 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnorm0 : dotProduct (star (knnPrincipalEigenvector a)) (knnPrincipalEigenvector a) = 1 := by
    have hsum : ((∑ x : Fin n ⊕ Fin n, ‖knnPrincipalEigenvector a x‖ ^ 2 : ℝ) : ℂ) =
        dotProduct (star (knnPrincipalEigenvector a)) (knnPrincipalEigenvector a) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    rw [← hsum, sum_norm_sq_knnPrincipalEigenvector_eq_one hn a, Complex.ofReal_one]
  let β : ℝ := (-(n : ℝ) - Real.sqrt (knnDiscriminant n)) / 2
  have h2L : ∀ i, knnFourVec a 2 (Sum.inl i) =
      if i = knnDartLeft a then (β : ℂ) else ((1 : ℝ) : ℂ) := by
    intro i; simp [knnFourVec, β]
  have h2R : ∀ j, knnFourVec a 2 (Sum.inr j) =
      if j = knnDartRight a then ((-β : ℝ) : ℂ) else ((-1 : ℝ) : ℂ) := by
    intro j; dsimp [knnFourVec, β]; rw [knnSecondEigenvector_inr]; split_ifs <;> simp
  have h3L : ∀ i, knnFourVec a 3 (Sum.inl i) =
      if i = knnDartLeft a then (β : ℂ) else ((1 : ℝ) : ℂ) := by
    intro i; dsimp [knnFourVec]; rw [knnBipartiteSignFlip_inl]; exact h2L i
  have h3R : ∀ j, knnFourVec a 3 (Sum.inr j) =
      if j = knnDartRight a then (β : ℂ) else ((1 : ℝ) : ℂ) := by
    intro j; dsimp [knnFourVec, β]; rw [knnBipartiteSignFlip_inr, knnSecondEigenvector_inr]
    split_ifs <;> simp
  have hpos : 0 < (β * β + ((n : ℝ) - 1) * (1 * 1)) + (β * β + ((n : ℝ) - 1) * (1 * 1)) := by
    nlinarith
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · dsimp [knnFourVec]; rw [hnorm0]; exact one_ne_zero
  · have h1 : dotProduct (star (knnFourVec a 1)) (knnFourVec a 1) = 1 := by
      rw [← hnorm0]; dsimp [knnFourVec]
      simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, knnBipartiteSignFlip_inl,
        knnBipartiteSignFlip_inr, star_neg, neg_mul, mul_neg, neg_neg]
    rw [h1]; exact one_ne_zero
  · rw [dotProduct_star_bipartite_real a h2L h2R h2L h2R]
    have heq : (β * β + ((n : ℝ) - 1) * (1 * 1)) + (-β * -β + ((n : ℝ) - 1) * (-1 * -1)) =
        (β * β + ((n : ℝ) - 1) * (1 * 1)) + (β * β + ((n : ℝ) - 1) * (1 * 1)) := by ring
    rw [heq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  · rw [dotProduct_star_bipartite_real a h3L h3R h3L h3R]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma knnFourVec_dot_zeroLeft {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) (r : Fin 4)
    {i : Fin n} (hi0 : i ≠ knnDartLeft a) (hi1 : i ≠ knnIdx1 hn (knnDartLeft a)) :
    dotProduct (star (knnFourVec a r)) (knnZeroLeftVec hn a i) = 0 := by
  have hconst :
      knnFourVec a r (Sum.inl i) = knnFourVec a r (Sum.inl (knnIdx1 hn (knnDartLeft a))) := by
    have hne1 := knnIdx1_ne hn (knnDartLeft a)
    fin_cases r <;>
      simp [knnFourVec, knnPrincipalEigenvectorReal_def, inl_eq_fst_or_snd_iff, hi0, hne1]
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Pi.star_apply]
  have hR0 : ∑ j : Fin n, star (knnFourVec a r (Sum.inr j)) * knnZeroLeftVec hn a i (Sum.inr j) =
      0 := by simp [knnZeroLeftVec]
  have hmem : knnIdx1 hn (knnDartLeft a) ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hi1.symm, Finset.mem_univ _⟩
  rw [hR0, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hmem]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase (knnIdx1 hn (knnDartLeft a)),
      star (knnFourVec a r (Sum.inl k)) * knnZeroLeftVec hn a i (Sum.inl k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ knnIdx1 hn (knnDartLeft a) := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [knnZeroLeftVec, hki, hk1]
  rw [hrest, add_zero]
  simp [knnZeroLeftVec, hi1.symm, hconst]

private lemma knnFourVec_dot_zeroRight {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) (r : Fin 4)
    {j : Fin n} (hj0 : j ≠ knnDartRight a) (hj1 : j ≠ knnIdx1 hn (knnDartRight a)) :
    dotProduct (star (knnFourVec a r)) (knnZeroRightVec hn a j) = 0 := by
  have hconst :
      knnFourVec a r (Sum.inr j) = knnFourVec a r (Sum.inr (knnIdx1 hn (knnDartRight a))) := by
    have hne1 := knnIdx1_ne hn (knnDartRight a)
    fin_cases r <;>
      simp [knnFourVec, knnPrincipalEigenvectorReal_def, inr_eq_fst_or_snd_iff, hj0, hne1]
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Pi.star_apply]
  have hL0 : ∑ i : Fin n, star (knnFourVec a r (Sum.inl i)) * knnZeroRightVec hn a j (Sum.inl i) =
      0 := by simp [knnZeroRightVec]
  have hmem : knnIdx1 hn (knnDartRight a) ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨hj1.symm, Finset.mem_univ _⟩
  rw [hL0, zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _ hmem]
  have hrest : ∑ l ∈ (Finset.univ.erase j).erase (knnIdx1 hn (knnDartRight a)),
      star (knnFourVec a r (Sum.inr l)) * knnZeroRightVec hn a j (Sum.inr l) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl1 : l ≠ knnIdx1 hn (knnDartRight a) := (Finset.mem_erase.mp hl).1
    have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [knnZeroRightVec, hlj, hl1]
  rw [hrest, add_zero]
  simp [knnZeroRightVec, hj1.symm, hconst]

private abbrev KnnSpecIdx {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) : Type :=
  Fin 4 ⊕
    ({i : Fin n // i ≠ knnDartLeft a ∧ i ≠ knnIdx1 hn (knnDartLeft a)} ⊕
      {j : Fin n // j ≠ knnDartRight a ∧ j ≠ knnIdx1 hn (knnDartRight a)})

private lemma card_sub_two_fin {n : ℕ} (hn : 2 ≤ n) {i₀ i₁ : Fin n} (hne : i₁ ≠ i₀) :
    Fintype.card {i : Fin n // i ≠ i₀ ∧ i ≠ i₁} = n - 2 := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i ≠ i₀ ∧ i ≠ i₁) =
      (Finset.univ.erase i₀).erase i₁ := by
    ext i; simp [and_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  omega

private lemma card_knnSpecIdx {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    Fintype.card (KnnSpecIdx hn a) = Module.finrank ℂ (Fin n ⊕ Fin n → ℂ) := by
  have hL := card_sub_two_fin hn (knnIdx1_ne hn (knnDartLeft a))
  have hR := card_sub_two_fin hn (knnIdx1_ne hn (knnDartRight a))
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hL, hR, Module.finrank_pi,
    Fintype.card_sum, Fintype.card_fin]
  omega

private noncomputable def knnBasisVec {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    KnnSpecIdx hn a → (Fin n ⊕ Fin n → ℂ)
  | Sum.inl r => knnFourVec a r
  | Sum.inr (Sum.inl i) => knnZeroLeftVec hn a i.1
  | Sum.inr (Sum.inr j) => knnZeroRightVec hn a j.1

private lemma linearIndependent_knnBasisVec {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    LinearIndependent ℂ (knnBasisVec hn a) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hg_four : ∀ r : Fin 4, g (Sum.inl r) = 0 := by
    intro r
    have hdot := congrArg (dotProduct (star (knnFourVec a r))) hsum
    rw [dotProduct_zero] at hdot
    have hsum_dot :
        dotProduct (star (knnFourVec a r)) (∑ k : KnnSpecIdx hn a, g k • knnBasisVec hn a k) =
          ∑ k : KnnSpecIdx hn a, g k * dotProduct (star (knnFourVec a r)) (knnBasisVec hn a k) := by
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [hsum_dot] at hdot
    have hsingle : (∑ k : KnnSpecIdx hn a,
        g k * dotProduct (star (knnFourVec a r)) (knnBasisVec hn a k)) =
        g (Sum.inl r) * dotProduct (star (knnFourVec a r)) (knnFourVec a r) := by
      refine Finset.sum_eq_single (Sum.inl r) (fun k _ hk ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      rcases k with s | (⟨i, hi⟩ | ⟨j, hj⟩)
      · have hrs : r ≠ s := fun h ↦ hk (congrArg Sum.inl h.symm)
        rw [knnBasisVec, knnFourVec_dot_eq_zero_of_ne hn a hrs, mul_zero]
      · rw [knnBasisVec, knnFourVec_dot_zeroLeft hn a r hi.1 hi.2, mul_zero]
      · rw [knnBasisVec, knnFourVec_dot_zeroRight hn a r hj.1 hj.2, mul_zero]
    rw [hsingle, mul_eq_zero] at hdot
    exact hdot.resolve_right (knnFourVec_dot_self_ne_zero hn a r)
  intro k
  rcases k with r | (⟨i, hi⟩ | ⟨j, hj⟩)
  · exact hg_four r
  · have hev := congrFun hsum (Sum.inl i)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hev
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hev
    have h1 : (∑ r : Fin 4, g (Sum.inl r) * knnBasisVec hn a (Sum.inl r) (Sum.inl i)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hg_four r, zero_mul]
    have h3 : (∑ j' : {j : Fin n // j ≠ knnDartRight a ∧ j ≠ knnIdx1 hn (knnDartRight a)},
        g (Sum.inr (Sum.inr j')) * knnBasisVec hn a (Sum.inr (Sum.inr j')) (Sum.inl i)) = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by simp [knnBasisVec, knnZeroRightVec]
    have h2 : (∑ i' : {i' : Fin n // i' ≠ knnDartLeft a ∧ i' ≠ knnIdx1 hn (knnDartLeft a)},
        g (Sum.inr (Sum.inl i')) * knnBasisVec hn a (Sum.inr (Sum.inl i')) (Sum.inl i)) =
        g (Sum.inr (Sum.inl ⟨i, hi⟩)) := by
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun i' _ hii' ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp [knnBasisVec, knnZeroLeftVec]
      · have hne : i ≠ i'.1 := fun h ↦ hii' (Subtype.ext h.symm)
        simp [knnBasisVec, knnZeroLeftVec, hne, hi.2]
    rw [h1, h2, h3, zero_add, add_zero] at hev
    exact hev
  · have hev := congrFun hsum (Sum.inr j)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hev
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hev
    have h1 : (∑ r : Fin 4, g (Sum.inl r) * knnBasisVec hn a (Sum.inl r) (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hg_four r, zero_mul]
    have h2 : (∑ i' : {i : Fin n // i ≠ knnDartLeft a ∧ i ≠ knnIdx1 hn (knnDartLeft a)},
        g (Sum.inr (Sum.inl i')) * knnBasisVec hn a (Sum.inr (Sum.inl i')) (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun i' _ ↦ by simp [knnBasisVec, knnZeroLeftVec]
    have h3 : (∑ j' : {j' : Fin n // j' ≠ knnDartRight a ∧ j' ≠ knnIdx1 hn (knnDartRight a)},
        g (Sum.inr (Sum.inr j')) * knnBasisVec hn a (Sum.inr (Sum.inr j')) (Sum.inr j)) =
        g (Sum.inr (Sum.inr ⟨j, hj⟩)) := by
      rw [Finset.sum_eq_single ⟨j, hj⟩ (fun j' _ hjj' ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp [knnBasisVec, knnZeroRightVec]
      · have hne : j ≠ j'.1 := fun h ↦ hjj' (Subtype.ext h.symm)
        simp [knnBasisVec, knnZeroRightVec, hne, hj.2]
    rw [h1, h2, h3, zero_add, zero_add] at hev
    exact hev

private noncomputable def knnSpecEval {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    KnnSpecIdx hn a → ℂ
  | Sum.inl 0 => (knnLargestEigenvalue n : ℂ)
  | Sum.inl 1 => -(knnLargestEigenvalue n : ℂ)
  | Sum.inl 2 => (knnSecondEigenvalue n : ℂ)
  | Sum.inl 3 => -(knnSecondEigenvalue n : ℂ)
  | Sum.inr _ => 0

private lemma knnSpecEval_mulVec {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart)
    (k : KnnSpecIdx hn a) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ knnBasisVec hn a k =
      knnSpecEval hn a k • knnBasisVec hn a k := by
  rcases k with r | (⟨i, hi⟩ | ⟨j, hj⟩)
  · rcases r with ⟨_ | _ | _ | _ | r', hr⟩ <;> try omega
    · exact discriminantMatrix_knnGraph_mulVec_knnPrincipalEigenvector hn a
    · exact discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip_principal hn a
    · exact discriminantMatrix_knnGraph_mulVec_knnSecondEigenvector hn a
    · exact discriminantMatrix_knnGraph_mulVec_bipartiteSignFlip_second hn a
  · rw [knnBasisVec, knnZeroLeftVec_mulVec_eq_zero hn a hi.1 hi.2, knnSpecEval, zero_smul]
  · rw [knnBasisVec, knnZeroRightVec_mulVec_eq_zero hn a hj.1 hj.2, knnSpecEval, zero_smul]

/-- For `2 ≤ n` and any marked arc `a : (knnGraph n).Dart`, the characteristic polynomial of
$T_{\sigma_a}$ is $(X - \lambda(n))(X + \lambda(n))(X - \mu(n))(X + \mu(n)) X^{2n - 4}$. -/
theorem charpoly_discriminantMatrix_knnGraph {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a)).charpoly =
      (Polynomial.X - Polynomial.C (knnLargestEigenvalue n : ℂ)) *
        (Polynomial.X - Polynomial.C (-(knnLargestEigenvalue n : ℂ))) *
        (Polynomial.X - Polynomial.C (knnSecondEigenvalue n : ℂ)) *
        (Polynomial.X - Polynomial.C (-(knnSecondEigenvalue n : ℂ))) *
        Polynomial.X ^ (2 * n - 4) := by
  let T := discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a)
  have : Nonempty (KnnSpecIdx hn a) := ⟨Sum.inl 0⟩
  let b : Module.Basis (KnnSpecIdx hn a) ℂ (Fin n ⊕ Fin n → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_knnBasisVec hn a) (card_knnSpecIdx hn a)
  have hmat : LinearMap.toMatrix b b T.toLin' = Matrix.diagonal (knnSpecEval hn a) := by
    ext p q
    have hbq : T.toLin' (b q) = knnSpecEval hn a q • b q := by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.toLin'_apply]
      exact knnSpecEval_mulVec hn a q
    rw [LinearMap.toMatrix_apply, hbq, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  have hchar : T.charpoly =
      ∏ k : KnnSpecIdx hn a, (Polynomial.X - Polynomial.C (knnSpecEval hn a k)) := by
    rw [← Matrix.charpoly_toLin' T, ← LinearMap.charpoly_toMatrix T.toLin' b, hmat,
      Matrix.charpoly_diagonal]
  rw [hchar, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have h4 : (∏ r : Fin 4, (Polynomial.X - Polynomial.C (knnSpecEval hn a (Sum.inl r)))) =
      (Polynomial.X - Polynomial.C (knnLargestEigenvalue n : ℂ)) *
        (Polynomial.X - Polynomial.C (-(knnLargestEigenvalue n : ℂ))) *
        (Polynomial.X - Polynomial.C (knnSecondEigenvalue n : ℂ)) *
        (Polynomial.X - Polynomial.C (-(knnSecondEigenvalue n : ℂ))) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_zero]
    simp [knnSpecEval, mul_assoc]
  have hL_prod : (∏ i : {i : Fin n // i ≠ knnDartLeft a ∧ i ≠ knnIdx1 hn (knnDartLeft a)},
      (Polynomial.X - Polynomial.C (knnSpecEval hn a (Sum.inr (Sum.inl i))))) =
      Polynomial.X ^ (n - 2) := by
    simp only [knnSpecEval, map_zero, sub_zero, Finset.prod_const, Finset.card_univ,
      card_sub_two_fin hn (knnIdx1_ne hn (knnDartLeft a))]
  have hR_prod : (∏ j : {j : Fin n // j ≠ knnDartRight a ∧ j ≠ knnIdx1 hn (knnDartRight a)},
      (Polynomial.X - Polynomial.C (knnSpecEval hn a (Sum.inr (Sum.inr j))))) =
      Polynomial.X ^ (n - 2) := by
    simp only [knnSpecEval, map_zero, sub_zero, Finset.prod_const, Finset.card_univ,
      card_sub_two_fin hn (knnIdx1_ne hn (knnDartRight a))]
  rw [h4, hL_prod, hR_prod, ← pow_add, show (n - 2) + (n - 2) = 2 * n - 4 by omega]

/-- For `2 ≤ n` and any marked arc `a : (knnGraph n).Dart`, the root multiset of
$(T_{\sigma_a}).\mathrm{charpoly}$ is
$\{[\lambda(n)]^1, [-\lambda(n)]^1, [\mu(n)]^1, [-\mu(n)]^1, [0]^{2n - 4}\}$. -/
theorem roots_charpoly_discriminantMatrix_knnGraph {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a)).charpoly.roots =
      {(knnLargestEigenvalue n : ℂ), -(knnLargestEigenvalue n : ℂ),
        (knnSecondEigenvalue n : ℂ), -(knnSecondEigenvalue n : ℂ)} +
        Multiset.replicate (2 * n - 4) 0 := by
  rw [charpoly_discriminantMatrix_knnGraph hn a]
  have h1 : (Polynomial.X - Polynomial.C (knnLargestEigenvalue n : ℂ)) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have h2 : (Polynomial.X - Polynomial.C (-(knnLargestEigenvalue n : ℂ))) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have h3 : (Polynomial.X - Polynomial.C (knnSecondEigenvalue n : ℂ)) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have h4 : (Polynomial.X - Polynomial.C (-(knnSecondEigenvalue n : ℂ))) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have h5 : (Polynomial.X ^ (2 * n - 4) : Polynomial ℂ) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_pow]
  have hrep : (2 * n - 4) • ({0} : Multiset ℂ) = Multiset.replicate (2 * n - 4) 0 := by
    ext z
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, Ne.symm hz, Multiset.count_replicate]
  rw [hrep]
  simp only [Multiset.insert_eq_cons, Multiset.singleton_add, Multiset.cons_add]

/-- For `2 ≤ n`, a complex number `ν` belongs to
`spectrum ℂ (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a))` if and only if
`ν ∈ {±λ(n), ±μ(n)}` or (`3 ≤ n` and `ν = 0`). -/
theorem mem_spectrum_discriminantMatrix_knnGraph_iff {n : ℕ} (hn : 2 ≤ n)
    (a : (knnGraph n).Dart) (ν : ℂ) :
    ν ∈ spectrum ℂ (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a)) ↔
      ν = (knnLargestEigenvalue n : ℂ) ∨ ν = -(knnLargestEigenvalue n : ℂ) ∨
        ν = (knnSecondEigenvalue n : ℂ) ∨ ν = -(knnSecondEigenvalue n : ℂ) ∨
        (3 ≤ n ∧ ν = 0) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_discriminantMatrix_knnGraph hn a]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff']
  constructor
  · rintro ((((h | h) | h) | h) | ⟨h0, hne⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h0⟩)))
  · rintro (h | h | h | h | ⟨hn3, h0⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h0, by omega⟩

/-- For `3 ≤ n`, the spectrum of $T_{\sigma_a}$ is `{±λ(n), ±μ(n), 0}`. -/
theorem spectrum_discriminantMatrix_knnGraph_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (a : (knnGraph n).Dart) :
    spectrum ℂ (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a)) =
      {(knnLargestEigenvalue n : ℂ), -(knnLargestEigenvalue n : ℂ),
        (knnSecondEigenvalue n : ℂ), -(knnSecondEigenvalue n : ℂ), 0} := by
  ext ν
  rw [mem_spectrum_discriminantMatrix_knnGraph_iff (by omega) a ν]
  simp [hn]

/-- For `n = 2`, the spectrum of $T_{\sigma_a}$ is `{±λ(2), ±μ(2)}` (since `2n - 4 = 0`). -/
theorem spectrum_discriminantMatrix_knnGraph_two (a : (knnGraph 2).Dart) :
    spectrum ℂ (discriminantMatrix (knnGraph 2) (singleArcSign (knnGraph 2) a)) =
      {(knnLargestEigenvalue 2 : ℂ), -(knnLargestEigenvalue 2 : ℂ),
        (knnSecondEigenvalue 2 : ℂ), -(knnSecondEigenvalue 2 : ℂ)} := by
  ext ν
  rw [mem_spectrum_discriminantMatrix_knnGraph_iff (by omega) a ν]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, show ¬(3 ≤ 2) by omega, false_and,
    or_false]

/-- For `2 ≤ n`, `(knnLargestEigenvalue n : ℂ)` belongs to the spectrum of $T_{\sigma_a}$. -/
theorem knnLargestEigenvalue_mem_spectrum_discriminantMatrix_knnGraph
    {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    (knnLargestEigenvalue n : ℂ) ∈
      spectrum ℂ (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a)) :=
  (mem_spectrum_discriminantMatrix_knnGraph_iff hn a _).mpr (Or.inl rfl)

/-- For `2 ≤ n`, every eigenvalue `ν` in the spectrum of $T_{\sigma_a}$ is real (`ν.im = 0`) and
satisfies `ν.re ≤ knnLargestEigenvalue n` and `‖ν‖ ≤ knnLargestEigenvalue n`, confirming that
`knnLargestEigenvalue n` is the largest eigenvalue of $T_{\sigma_a}$. -/
theorem le_knnLargestEigenvalue_of_mem_spectrum_discriminantMatrix_knnGraph
    {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a))) :
    ν.im = 0 ∧ ν.re ≤ knnLargestEigenvalue n ∧ ‖ν‖ ≤ knnLargestEigenvalue n := by
  have hlam : 0 < knnLargestEigenvalue n := knnLargestEigenvalue_pos hn
  have hmu : 0 < knnSecondEigenvalue n := knnSecondEigenvalue_pos hn
  have hmulam : knnSecondEigenvalue n ≤ knnLargestEigenvalue n :=
    knnSecondEigenvalue_le_knnLargestEigenvalue hn
  rcases (mem_spectrum_discriminantMatrix_knnGraph_iff hn a ν).mp hν with
    rfl | rfl | rfl | rfl | ⟨_, rfl⟩
  · refine ⟨Complex.ofReal_im _, le_rfl, ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]
  · refine ⟨by simp only [Complex.neg_im, Complex.ofReal_im, neg_zero],
      by simp only [Complex.neg_re, Complex.ofReal_re]; linarith, ?_⟩
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  · refine ⟨Complex.ofReal_im _, hmulam, ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hmu.le]
    exact hmulam
  · refine ⟨by simp only [Complex.neg_im, Complex.ofReal_im, neg_zero],
      by simp only [Complex.neg_re, Complex.ofReal_re]; linarith, ?_⟩
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hmu.le]
    exact hmulam
  · exact ⟨Complex.zero_im, hlam.le, by rw [norm_zero]; exact hlam.le⟩

/-- Case-1 source erratum for Theorem 5.3 and `\eqref{0908-1}`
(`main_02.tex:744–768`, with $\mathbb{N} = \{1, 2, \dots\}$ at `main_02.tex:1101`): Theorem 5.3 is
stated for $K_{n,n}$ without requiring $n \ge 2$, but at $n = 1$ ($K_{1,1} \cong K_2$):
(1) $\Delta(1) - 1\sqrt{\Delta(1)} = 0$, so `\eqref{0908-1}` divides by zero (`= 0`, norm `0 ≠ 1`),
(2) $\lambda(1) = 0 < 1 = \mu(1)$ is not the largest eigenvalue,
(3) the stated multiplicity $2n - 4 = -2 < 0$ is negative, and
(4) $\mathrm{Spec}(T_{\sigma_{a_0}}) = \{-1, 1\}$ with characteristic polynomial $X^2 - 1$, so
$\lambda(1) = 0 \notin \mathrm{Spec}(T_{\sigma_{a_0}})$. -/
theorem theorem_5_3_knn_one_erratum :
    let a₀ : (knnGraph 1).Dart := ⟨(Sum.inl 0, Sum.inr 0), by simp⟩
    let T := discriminantMatrix (knnGraph 1) (singleArcSign (knnGraph 1) a₀)
    (knnDiscriminant 1 - (1 : ℝ) * Real.sqrt (knnDiscriminant 1) = 0) ∧
      (knnPrincipalEigenvector a₀ = 0 ∧
        ∑ x : Fin 1 ⊕ Fin 1, ‖knnPrincipalEigenvector a₀ x‖ ^ 2 = 0) ∧
      (knnLargestEigenvalue 1 = 0 ∧ knnSecondEigenvalue 1 = 1 ∧
        knnLargestEigenvalue 1 < knnSecondEigenvalue 1) ∧
      ((2 * (1 : ℤ) - 4 : ℤ) = -2) ∧
      (T.charpoly = Polynomial.X ^ 2 - 1) ∧
      (T.charpoly.roots = {1, -1} ∧ spectrum ℂ T = {-1, 1}) ∧
      ((knnLargestEigenvalue 1 : ℂ) ∉ spectrum ℂ T) := by
  intro a₀ T
  have hD : knnDiscriminant 1 = 1 := by
    rw [knnDiscriminant_def]
    norm_num
  have hden : knnDiscriminant 1 - (1 : ℝ) * Real.sqrt (knnDiscriminant 1) = 0 := by
    rw [hD, Real.sqrt_one]
    norm_num
  have hf_zero : knnPrincipalEigenvector a₀ = 0 := by
    ext x
    rw [knnPrincipalEigenvector_def]
    simp only [Nat.cast_one]
    rw [hden]
    simp
  have hnorm_zero : ∑ x : Fin 1 ⊕ Fin 1, ‖knnPrincipalEigenvector a₀ x‖ ^ 2 = 0 := by
    rw [hf_zero]
    simp
  have hlam : knnLargestEigenvalue 1 = 0 := by
    rw [knnLargestEigenvalue_def, hD, Real.sqrt_one]
    norm_num
  have hmu : knnSecondEigenvalue 1 = 1 := by
    rw [knnSecondEigenvalue_def, hD, Real.sqrt_one]
    norm_num
  have hmul_neg : (2 * (1 : ℤ) - 4 : ℤ) = -2 := by norm_num
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1
      invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      left_inv := fun x ↦ by rcases x with i | j <;> simp [Fin.eq_zero]
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hL : knnDartLeft a₀ = 0 := Fin.eq_zero _
  have hR : knnDartRight a₀ = 0 := Fin.eq_zero _
  have hT00 : Matrix.reindex e e T 0 0 = 0 := by
    simp [Matrix.reindex_apply, e, T]
  have hT11 : Matrix.reindex e e T 1 1 = 0 := by
    simp [Matrix.reindex_apply, e, T]
  have hT01 : Matrix.reindex e e T 0 1 = -1 := by
    simp [Matrix.reindex_apply, e, T, discriminantMatrix_knnGraph_inl_inr, hL, hR]
  have hT10 : Matrix.reindex e e T 1 0 = -1 := by
    simp [Matrix.reindex_apply, e, T, discriminantMatrix_knnGraph_inr_inl, hL, hR]
  have hchar : T.charpoly = Polynomial.X ^ 2 - 1 := by
    rw [← Matrix.charpoly_reindex e T, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, hT00, hT11, hT01, hT10]
    simp only [add_zero, mul_zero, mul_neg, neg_neg, mul_one, zero_sub, map_zero, map_neg, map_one]
    ring
  have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    simp only [map_neg, map_one, sub_neg_eq_add]
    ring
  have hroots : T.charpoly.roots = {1, -1} := by
    rw [hchar, hfac]
    have h1 : (Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ≠ 0 :=
      (Polynomial.monic_X_sub_C 1).ne_zero
    have h2 : (Polynomial.X - Polynomial.C (-1) : Polynomial ℂ) ≠ 0 :=
      (Polynomial.monic_X_sub_C (-1)).ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    rfl
  have hspec : spectrum ℂ T = {-1, 1} := by
    ext ν
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero, sq_eq_one_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hnot : (knnLargestEigenvalue 1 : ℂ) ∉ spectrum ℂ T := by
    rw [hlam, hspec]
    norm_num
  exact ⟨hden, ⟨hf_zero, hnorm_zero⟩, ⟨hlam, hmu, by linarith⟩, hmul_neg, hchar, ⟨hroots, hspec⟩,
    hnot⟩

end FullSpectrum

end Papers.arxiv_2604_19134
