module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.SobolevSpaces
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Real Fourier Orthonormal Basis, Hilbert–Schmidt Matrix Entries, and Noise Truncations

This module constructs the canonical real trigonometric Hilbert basis of $L^2(\mathbb{T};
\mathbb{R})$ (`RealHSpace 0`), connects Hilbert–Schmidt norms on `RealHSpace` and
`RealHSpaceZero` to the complex Fourier matrix entries $\Phi_{nm}$ and covariation kernel
$(\Phi \Phi^*)_{n_1,-n_2}$, proves convergence of the double-truncated Hilbert–Schmidt operators
$\Phi^N = \mathbf{P}_N \circ \Phi \circ \mathbf{P}_N$, and defines the complex-valued Brownian
motions $B_m(t)$ associated with a real cylindrical Wiener process on `RealHSpace 0`.

## Main declarations

* `Papers.arxiv_2610_29935.realFourierBasis`: canonical real trigonometric `HilbertBasis ℤ ℝ`
  of `RealHSpace 0`.
* `Papers.arxiv_2610_29935.hsMatrixEntry`, `Papers.arxiv_2610_29935.hsMatrixEntry_conj`,
  `Papers.arxiv_2610_29935.phiPhiStar`,
  `Papers.arxiv_2610_29935.phiPhiStar_eq_tsum_hsMatrixEntry`.
* `Papers.arxiv_2610_29935.sq_hilbertSchmidtNorm_eq_tsum_realBasis`,
  `Papers.arxiv_2610_29935.sq_hilbertSchmidtNorm_eq_tsum_hsMatrixEntry`.
* `Papers.arxiv_2610_29935.zeroMeanValCLM`, `Papers.arxiv_2610_29935.hsTrunc`,
  `Papers.arxiv_2610_29935.hsTruncZero`,
  `Papers.arxiv_2610_29935.tendsto_hilbertSchmidtNorm_sub_hsTrunc`,
  `Papers.arxiv_2610_29935.tendsto_hilbertSchmidtNorm_sub_hsTruncZero`.
* `Papers.arxiv_2610_29935.complexBM`, `Papers.arxiv_2610_29935.complexBM_neg`,
  `Papers.arxiv_2610_29935.hsMatrixEntry_mul_complexBM_pair`.

## Source correspondence

* Section 2.1, Section 2.2, Section 3.1, and Section 5.2
  of `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Real Trigonometric Orthonormal Basis of $L^2(\mathbb{T}; \mathbb{R})$ -/

private def realBasisVec (k : ℤ) : RealHSpace 0 :=
  if hk : k = 0 then
    ⟨TauCeti.CircleSobolev.single 0 1, fun n ↦ by by_cases hn : n = 0 <;> simp [hn]⟩
  else if 0 < k then
    ⟨((Real.sqrt 2)⁻¹ : ℂ) •
      (TauCeti.CircleSobolev.single k 1 + TauCeti.CircleSobolev.single (-k) 1),
      fun n ↦ by
        simp only [TauCeti.CircleSobolev.coeff_smul, TauCeti.CircleSobolev.coeff_add,
          TauCeti.CircleSobolev.coeff_single, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          star_mul', Complex.star_def, star_add]
        by_cases h1 : n = k
        · subst h1
          have h2 : -n ≠ n := by omega
          simp [h2]
        · by_cases h2 : n = -k
          · subst h2
            have h3 : -(-k) = k := neg_neg k
            have h4 : k ≠ -k := by omega
            simp [h3, h4]
          · have h3 : -n ≠ k := by omega
            have h4 : -n ≠ -k := by omega
            simp [h1, h2, h3, h4]⟩
  else
    ⟨((Real.sqrt 2)⁻¹ : ℂ) •
      (TauCeti.CircleSobolev.single (-k) Complex.I + TauCeti.CircleSobolev.single k (-Complex.I)),
      fun n ↦ by
        simp only [TauCeti.CircleSobolev.coeff_smul, TauCeti.CircleSobolev.coeff_add,
          TauCeti.CircleSobolev.coeff_single, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          star_mul', Complex.star_def, star_add]
        by_cases h1 : n = -k
        · subst h1
          have h2 : -(-k) = k := neg_neg k
          have h3 : k ≠ -k := by omega
          simp [h2, h3]
        · by_cases h2 : n = k
          · subst h2
            have h3 : -n ≠ n := by omega
            simp [h3]
          · have h3 : -n ≠ -k := by omega
            have h4 : -n ≠ k := by omega
            simp [h1, h2, h3, h4]⟩

private theorem coeff_realBasisVec_zero (n : ℤ) :
    (realBasisVec 0).coeff n = if n = 0 then 1 else 0 := by
  simp [realBasisVec, RealHSpace.coeff_apply, Pi.single_apply]

private theorem coeff_realBasisVec_pos {k : ℤ} (hk : 0 < k) (n : ℤ) :
    (realBasisVec k).coeff n =
      if n = k then ((Real.sqrt 2)⁻¹ : ℂ)
      else if n = -k then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
  have hk0 : k ≠ 0 := by omega
  have hkn : k ≠ -k := by omega
  simp only [realBasisVec, hk0, ↓reduceDIte, ↓reduceIte, hk, RealHSpace.coeff_apply,
    TauCeti.CircleSobolev.coeff_smul, TauCeti.CircleSobolev.coeff_add,
    TauCeti.CircleSobolev.coeff_single, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hkn
  · simp
  · simp
  · simp

private theorem coeff_realBasisVec_neg {k : ℤ} (hk : k < 0) (n : ℤ) :
    (realBasisVec k).coeff n =
      if n = -k then ((Real.sqrt 2)⁻¹ : ℂ) * Complex.I
      else if n = k then -(((Real.sqrt 2)⁻¹ : ℂ) * Complex.I) else 0 := by
  have hk0 : k ≠ 0 := by omega
  have hnot : ¬ 0 < k := by omega
  have hkn : -k ≠ k := by omega
  simp only [realBasisVec, hk0, ↓reduceDIte, ↓reduceIte, hnot, RealHSpace.coeff_apply,
    TauCeti.CircleSobolev.coeff_smul, TauCeti.CircleSobolev.coeff_add,
    TauCeti.CircleSobolev.coeff_single, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hkn
  · simp
  · ring
  · simp

private theorem inner_realBasisVec_apply (k : ℤ) (f : RealHSpace 0) :
    inner ℝ (realBasisVec k) f =
      if k = 0 then (f.coeff 0).re
      else if 0 < k then Real.sqrt 2 * (f.coeff k).re
      else Real.sqrt 2 * (f.coeff (-k)).im := by
  have hsum := RealHSpace.hasSum_inner (realBasisVec k) f
  simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul] at hsum
  have hsq2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  split_ifs with hk0 hkpos
  · subst hk0
    have heq : HasSum (fun n : ℤ ↦ (star ((realBasisVec 0).coeff n) * f.coeff n).re)
        (f.coeff 0).re := by
      convert hasSum_ite_eq (0 : ℤ) (f.coeff 0).re using 1
      ext n
      rw [coeff_realBasisVec_zero]
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
    exact hsum.unique heq
  · have hkn : k ≠ -k := by omega
    have hfin : ∑ n ∈ ({k, -k} : Finset ℤ),
        (star ((realBasisVec k).coeff n) * f.coeff n).re = Real.sqrt 2 * (f.coeff k).re := by
      rw [Finset.sum_pair hkn, coeff_realBasisVec_pos hkpos k, coeff_realBasisVec_pos hkpos (-k)]
      simp only [↓reduceIte, hkn.symm, f.coeff_neg k]
      have hre : (star (((Real.sqrt 2)⁻¹ : ℂ)) * f.coeff k).re =
          (Real.sqrt 2)⁻¹ * (f.coeff k).re := by simp [hsq2]
      have hre2 : (star (((Real.sqrt 2)⁻¹ : ℂ)) * star (f.coeff k)).re =
          (Real.sqrt 2)⁻¹ * (f.coeff k).re := by simp [hsq2]
      rw [hre, hre2, ← add_mul, h2]
    have heq : HasSum (fun n : ℤ ↦ (star ((realBasisVec k).coeff n) * f.coeff n).re)
        (Real.sqrt 2 * (f.coeff k).re) := by
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [coeff_realBasisVec_pos hkpos n]
      simp [hn.1, hn.2]
    exact hsum.unique heq
  · have hkneg : k < 0 := lt_of_le_of_ne (not_lt.1 hkpos) hk0
    have hkn : -k ≠ k := by omega
    have hfin : ∑ n ∈ ({-k, k} : Finset ℤ),
        (star ((realBasisVec k).coeff n) * f.coeff n).re = Real.sqrt 2 * (f.coeff (-k)).im := by
      rw [Finset.sum_pair hkn, coeff_realBasisVec_neg hkneg (-k), coeff_realBasisVec_neg hkneg k]
      simp only [↓reduceIte, hkn.symm]
      have hfk : f.coeff k = star (f.coeff (-k)) := by simpa using f.coeff_neg (-k)
      rw [hfk]
      have hre1 : (star (((Real.sqrt 2)⁻¹ : ℂ) * Complex.I) * f.coeff (-k)).re =
          (Real.sqrt 2)⁻¹ * (f.coeff (-k)).im := by simp [hsq2]
      have hre2 : (star (-(((Real.sqrt 2)⁻¹ : ℂ) * Complex.I)) * star (f.coeff (-k))).re =
          (Real.sqrt 2)⁻¹ * (f.coeff (-k)).im := by simp [hsq2]
      rw [hre1, hre2, ← add_mul, h2]
    have heq : HasSum (fun n : ℤ ↦ (star ((realBasisVec k).coeff n) * f.coeff n).re)
        (Real.sqrt 2 * (f.coeff (-k)).im) := by
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [coeff_realBasisVec_neg hkneg n]
      simp [hn.1, hn.2]
    exact hsum.unique heq

private theorem orthonormal_realBasisVec : Orthonormal ℝ realBasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_realBasisVec_apply]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0
      rw [coeff_realBasisVec_zero]
      simp
    · simp only [Ne.symm hj0, ↓reduceIte]
      by_cases hjpos : 0 < j
      · have h0nj : (0 : ℤ) ≠ -j := by omega
        rw [coeff_realBasisVec_pos hjpos 0]
        simp [Ne.symm hj0, h0nj]
      · have hjneg : j < 0 := lt_of_le_of_ne (not_lt.1 hjpos) hj0
        have h0nj : (0 : ℤ) ≠ -j := by omega
        rw [coeff_realBasisVec_neg hjneg 0]
        simp [Ne.symm hj0, h0nj]
  · by_cases hipos : 0 < i
    · simp only [hi0, ↓reduceIte, hipos]
      by_cases hij : i = j
      · subst hij
        rw [coeff_realBasisVec_pos hipos i]
        simp only [↓reduceIte]
        rw [← Complex.ofReal_inv, Complex.ofReal_re]
        exact mul_inv_cancel₀ hsqrt
      · simp only [hij, ↓reduceIte]
        by_cases hj0 : j = 0
        · subst hj0
          rw [coeff_realBasisVec_zero]
          simp [hi0]
        · by_cases hjpos : 0 < j
          · have h2 : i ≠ -j := by omega
            rw [coeff_realBasisVec_pos hjpos i]
            simp [hij, h2]
          · have hjneg : j < 0 := lt_of_le_of_ne (not_lt.1 hjpos) hj0
            rw [coeff_realBasisVec_neg hjneg i]
            split_ifs <;> simp
    · have hineg : i < 0 := lt_of_le_of_ne (not_lt.1 hipos) hi0
      simp only [hi0, ↓reduceIte, hipos]
      by_cases hij : i = j
      · subst hij
        rw [coeff_realBasisVec_neg hineg (-i)]
        simp only [↓reduceIte, Complex.mul_im, Complex.I_im, mul_one, Complex.I_re, mul_zero,
          add_zero]
        rw [← Complex.ofReal_inv, Complex.ofReal_re]
        exact mul_inv_cancel₀ hsqrt
      · simp only [hij, ↓reduceIte]
        by_cases hj0 : j = 0
        · subst hj0
          rw [coeff_realBasisVec_zero]
          simp [show -i ≠ 0 by omega]
        · by_cases hjpos : 0 < j
          · rw [coeff_realBasisVec_pos hjpos (-i)]
            split_ifs <;> simp
          · have hjneg : j < 0 := lt_of_le_of_ne (not_lt.1 hjpos) hj0
            have h1 : -i ≠ -j := by omega
            have h2 : -i ≠ j := by omega
            rw [coeff_realBasisVec_neg hjneg (-i)]
            simp [h1, h2]

private theorem span_realBasisVec_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range realBasisVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply RealHSpace.ext
  apply TauCeti.CircleSobolev.ext
  funext n
  have horth : ∀ k : ℤ, inner ℝ (realBasisVec k) f = 0 := fun k ↦
    hf (realBasisVec k) (Submodule.subset_span ⟨k, rfl⟩)
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  by_cases hn0 : n = 0
  · subst hn0
    have hre : (f.coeff 0).re = 0 := by simpa [inner_realBasisVec_apply] using horth 0
    have him : (f.coeff 0).im = 0 := by
      have h0 := f.coeff_neg 0
      rw [neg_zero, Complex.star_def] at h0
      exact Complex.conj_eq_iff_im.1 h0.symm
    exact Complex.ext hre him
  · by_cases hnpos : 0 < n
    · have h1 := horth n
      have h2 := horth (-n)
      rw [inner_realBasisVec_apply] at h1 h2
      have hnn0 : -n ≠ 0 := by omega
      have hnnnot : ¬ 0 < -n := by omega
      simp only [hn0, ↓reduceIte, hnpos, hnn0, hnnnot, neg_neg] at h1 h2
      exact Complex.ext ((mul_eq_zero.1 h1).resolve_left hsqrt)
        ((mul_eq_zero.1 h2).resolve_left hsqrt)
    · have hnneg : n < 0 := lt_of_le_of_ne (not_lt.1 hnpos) hn0
      have hmpos : 0 < -n := by omega
      have h1 := horth (-n)
      have h2 := horth n
      rw [inner_realBasisVec_apply] at h1 h2
      have hnn0 : -n ≠ 0 := by omega
      simp only [hnn0, ↓reduceIte, hmpos, hn0, hnpos] at h1 h2
      have hzero : f.coeff (-n) = 0 :=
        Complex.ext ((mul_eq_zero.1 h1).resolve_left hsqrt)
          ((mul_eq_zero.1 h2).resolve_left hsqrt)
      have hfn : f.coeff n = star (f.coeff (-n)) := by simpa using f.coeff_neg (-n)
      change f.coeff n = 0
      rw [hfn, hzero, star_zero]

/-- The canonical real trigonometric Hilbert basis of $L^2(\mathbb{T}; \mathbb{R})$
(`RealHSpace 0`): $e_0 = 1$, $e_k(x) = \sqrt{2}\cos(kx)$, $e_{-k}(x) = -\sqrt{2}\sin(kx)$
for $k > 0$. -/
def realFourierBasis : HilbertBasis ℤ ℝ (RealHSpace 0) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_realBasisVec span_realBasisVec_orthogonal_eq_bot

theorem inner_realFourierBasis (k : ℤ) (f : RealHSpace 0) :
    inner ℝ (realFourierBasis k) f =
      if k = 0 then (f.coeff 0).re
      else if 0 < k then Real.sqrt 2 * (f.coeff k).re
      else Real.sqrt 2 * (f.coeff (-k)).im := by
  have h : realFourierBasis k = realBasisVec k := by simp [realFourierBasis]
  rw [h]; exact inner_realBasisVec_apply k f

theorem coeff_realFourierBasis_zero (n : ℤ) :
    (realFourierBasis 0).coeff n = if n = 0 then 1 else 0 := by
  have h : realFourierBasis 0 = realBasisVec 0 := by simp [realFourierBasis]
  rw [h]; exact coeff_realBasisVec_zero n

theorem coeff_realFourierBasis_pos {k : ℤ} (hk : 0 < k) (n : ℤ) :
    (realFourierBasis k).coeff n =
      if n = k then ((Real.sqrt 2)⁻¹ : ℂ)
      else if n = -k then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
  have h : realFourierBasis k = realBasisVec k := by simp [realFourierBasis]
  rw [h]; exact coeff_realBasisVec_pos hk n

theorem coeff_realFourierBasis_neg {k : ℤ} (hk : k < 0) (n : ℤ) :
    (realFourierBasis k).coeff n =
      if n = -k then ((Real.sqrt 2)⁻¹ : ℂ) * Complex.I
      else if n = k then -(((Real.sqrt 2)⁻¹ : ℂ) * Complex.I) else 0 := by
  have h : realFourierBasis k = realBasisVec k := by simp [realFourierBasis]
  rw [h]; exact coeff_realBasisVec_neg hk n

/-- Action of the Dirichlet projector $\mathbf{P}_N$ on `realFourierBasis`. -/
theorem dirichletProjReal_realFourierBasis (N : ℕ) (k : ℤ) :
    dirichletProjReal 0 N (realFourierBasis k) =
      if |k| ≤ (N : ℤ) then realFourierBasis k else 0 := by
  apply RealHSpace.ext; apply TauCeti.CircleSobolev.ext; funext n
  change (dirichletProjReal 0 N (realFourierBasis k)).coeff n =
    (if |k| ≤ (N : ℤ) then realFourierBasis k else 0).coeff n
  rw [coeff_dirichletProjReal]
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : |(0 : ℤ)| ≤ (N : ℤ) := by simp
    simp only [h0, ↓reduceIte, coeff_realFourierBasis_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [hn0]
  · by_cases hkpos : 0 < k
    · by_cases hkN : |k| ≤ (N : ℤ)
      · simp only [hkN, ↓reduceIte, coeff_realFourierBasis_pos hkpos n]
        by_cases hnk : n = k
        · subst hnk; simp [hkN]
        · by_cases hnnk : n = -k
          · subst hnnk; simp [hkN, hnk]
          · simp [hnk, hnnk]
      · simp only [hkN, ↓reduceIte, RealHSpace.coeff_zero, coeff_realFourierBasis_pos hkpos n]
        by_cases hnN : |n| ≤ (N : ℤ)
        · have hnk : n ≠ k := fun h ↦ hkN (h ▸ hnN)
          have hnnk : n ≠ -k := fun h ↦ hkN (by simpa [h] using hnN)
          simp [hnN, hnk, hnnk]
        · simp [hnN]
    · have hkneg : k < 0 := lt_of_le_of_ne (not_lt.1 hkpos) hk0
      by_cases hkN : |k| ≤ (N : ℤ)
      · simp only [hkN, ↓reduceIte, coeff_realFourierBasis_neg hkneg n]
        by_cases hnnk : n = -k
        · subst hnnk; simp [hkN]
        · by_cases hnk : n = k
          · subst hnk; simp [hkN, hnnk]
          · simp [hnnk, hnk]
      · simp only [hkN, ↓reduceIte, RealHSpace.coeff_zero, coeff_realFourierBasis_neg hkneg n]
        by_cases hnN : |n| ≤ (N : ℤ)
        · have hnnk : n ≠ -k := fun h ↦ hkN (by simpa [h] using hnN)
          have hnk : n ≠ k := fun h ↦ hkN (h ▸ hnN)
          simp [hnN, hnnk, hnk]
        · simp [hnN]

/-! ### Complex HS Matrix Entries, Covariation Kernel, and HS Norm Identities -/

/-- Complex Fourier matrix entry $\Phi_{nm} = \widehat{\Phi(e^{im\cdot})}(n)$ of a real bounded
linear operator $\Phi : L^2(\mathbb{T}; \mathbb{R}) \to H^s(\mathbb{T}; \mathbb{R})$, obtained
from its $\mathbb{C}$-linear extension to $e_m^{\mathbb{C}}(x) = e^{imx}$ (eq. (2.2)–(2.6)). -/
def hsMatrixEntry {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n m : ℤ) : ℂ :=
  if m = 0 then (Φ (realFourierBasis 0)).coeff n
  else if 0 < m then
    ((Real.sqrt 2)⁻¹ : ℂ) *
      ((Φ (realFourierBasis m)).coeff n - Complex.I * (Φ (realFourierBasis (-m))).coeff n)
  else
    ((Real.sqrt 2)⁻¹ : ℂ) *
      ((Φ (realFourierBasis (-m))).coeff n + Complex.I * (Φ (realFourierBasis m)).coeff n)

/-- Reality symmetry $\overline{\Phi_{nm}} = \Phi_{-n,-m}$ (eq. (2.6)). -/
theorem hsMatrixEntry_conj {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n m : ℤ) :
    star (hsMatrixEntry Φ n m) = hsMatrixEntry Φ (-n) (-m) := by
  unfold hsMatrixEntry
  split_ifs with hm0 hmpos hnm0 hnmpos
  · subst hm0; exact ((Φ (realFourierBasis 0)).coeff_neg n).symm
  · omega
  · omega
  · omega
  · omega
  · simp only [star_mul', Complex.star_def, star_sub, Complex.conj_I, neg_neg,
      (Φ (realFourierBasis m)).coeff_neg n, (Φ (realFourierBasis (-m))).coeff_neg n,
      map_inv₀, Complex.conj_ofReal]
    ring
  · omega
  · simp only [star_mul', Complex.star_def, star_add, Complex.conj_I, neg_neg,
      (Φ (realFourierBasis (-m))).coeff_neg n, (Φ (realFourierBasis m)).coeff_neg n,
      map_inv₀, Complex.conj_ofReal]
    ring
  · omega

/-- Exact parallelogram pairing identity for `hsMatrixEntry` at opposite modes $\pm m$ ($m > 0$). -/
theorem norm_sq_hsMatrixEntry_pair {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ)
    {m : ℤ} (hm : 0 < m) :
    ‖hsMatrixEntry Φ n m‖ ^ 2 + ‖hsMatrixEntry Φ n (-m)‖ ^ 2 =
      ‖(Φ (realFourierBasis m)).coeff n‖ ^ 2 + ‖(Φ (realFourierBasis (-m))).coeff n‖ ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  have hnm0 : -m ≠ 0 := by omega
  have hnmnot : ¬ 0 < -m := by omega
  simp only [hsMatrixEntry, hm0, ↓reduceIte, hm, hnm0, hnmnot, neg_neg]
  set a := (Φ (realFourierBasis m)).coeff n
  set b := (Φ (realFourierBasis (-m))).coeff n
  have hnorm : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hnorm, ← mul_add]
  have hpar : ‖a - Complex.I * b‖ ^ 2 + ‖a + Complex.I * b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h := parallelogram_law_with_norm ℂ a (Complex.I * b)
    rw [norm_mul, Complex.norm_I, one_mul] at h
    linarith
  rw [hpar]
  ring

/-- Quadratic covariation matrix entry $(\Phi \Phi^*)_{n_1, -n_2} = \sum_{m \in \mathbb{Z}}
\Phi_{n_1, m} \Phi_{n_2, -m} = \sum_{k \in \mathbb{Z}} \widehat{\Phi(e_k)}(n_1)
\widehat{\Phi(e_k)}(n_2)$ (eq. (3.6)). -/
def phiPhiStar {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n₁ n₂ : ℤ) : ℂ :=
  ∑' k : ℤ, (Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂

theorem phiPhiStar_def {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n₁ n₂ : ℤ) :
    phiPhiStar Φ n₁ n₂ =
      ∑' k : ℤ, (Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂ := by rfl

theorem phiPhiStar_comm {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n₁ n₂ : ℤ) :
    phiPhiStar Φ n₁ n₂ = phiPhiStar Φ n₂ n₁ :=
  tsum_congr fun _ ↦ mul_comm _ _

theorem phiPhiStar_conj {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n₁ n₂ : ℤ) :
    star (phiPhiStar Φ n₁ n₂) = phiPhiStar Φ (-n₁) (-n₂) := by
  unfold phiPhiStar
  by_cases hsum : Summable (fun k : ℤ ↦
      (Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂)
  · change (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (∑' k : ℤ, (Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂) = _
    rw [ContinuousLinearMap.map_tsum _ hsum]
    refine tsum_congr fun k ↦ ?_
    change star ((Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂) = _
    rw [star_mul', (Φ (realFourierBasis k)).coeff_neg n₁,
      (Φ (realFourierBasis k)).coeff_neg n₂, mul_comm]
  · have hns : ¬ Summable (fun k : ℤ ↦
        (Φ (realFourierBasis k)).coeff (-n₁) * (Φ (realFourierBasis k)).coeff (-n₂)) := by
      intro h
      apply hsum
      have h' := Complex.conjCLE.toContinuousLinearMap.summable h
      refine h'.congr fun k ↦ ?_
      change star ((Φ (realFourierBasis k)).coeff (-n₁) * (Φ (realFourierBasis k)).coeff (-n₂)) = _
      rw [(Φ (realFourierBasis k)).coeff_neg n₁, (Φ (realFourierBasis k)).coeff_neg n₂,
        star_mul', star_star, star_star, mul_comm]
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hns, star_zero]

private theorem finset_sum_Icc_int {E : Type*} [AddCommGroup E] (g : ℤ → E) (N : ℕ) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m =
      g 0 + ∑ k ∈ Finset.range N, (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : ((N : ℤ) + 1) ∉ insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : (-((N : ℤ) + 1)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ]
    abel

private theorem tsum_int_eq_zero_add_pos_neg {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℤ → E} (hg : Summable g) :
    ∑' m : ℤ, g m = g 0 + ∑' k : ℕ, (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) := by
  have hpos : Summable (fun k : ℕ ↦ g ((k : ℤ) + 1)) :=
    hg.comp_injective (fun a b h ↦ by omega)
  have hneg : Summable (fun k : ℕ ↦ g (-((k : ℤ) + 1))) :=
    hg.comp_injective (fun a b h ↦ by omega)
  have hpair : Summable (fun k : ℕ ↦ g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) := hpos.add hneg
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m)
      atTop (𝓝 (∑' m : ℤ, g m)) := by
    refine hg.hasSum.comp (tendsto_atTop_atTop.2 fun F ↦ ?_)
    refine ⟨F.sup Int.natAbs, fun N hN m hm ↦ Finset.mem_Icc.2 ?_⟩
    have hle : m.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hm).trans hN
    have habs : |m| ≤ (N : ℤ) := by
      have : (m.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.2 hle
      simpa [Int.natCast_natAbs] using this
    exact abs_le.1 habs
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m)
      atTop (𝓝 (g 0 + ∑' k : ℕ, (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))))) := by
    simpa only [finset_sum_Icc_int] using
      tendsto_const_nhds.add hpair.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ht1 ht2

/-- Characterization of `IsHilbertSchmidt` via `realFourierBasis`. -/
theorem isHilbertSchmidt_iff_energy_realFourierBasis {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Φ : RealHSpace 0 →L[ℝ] F) :
    Φ.IsHilbertSchmidt ↔ Φ.hilbertSchmidtEnergy realFourierBasis ≠ ⊤ := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff,
    ContinuousLinearMap.hilbertSchmidtEnergy_indep Φ _ realFourierBasis]

theorem isHilbertSchmidt_iff_summable_realFourierBasis {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Φ : RealHSpace 0 →L[ℝ] F) :
    Φ.IsHilbertSchmidt ↔ Summable (fun k : ℤ ↦ ‖Φ (realFourierBasis k)‖ ^ 2) := by
  rw [isHilbertSchmidt_iff_energy_realFourierBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]

/-- Exact equality between the squared Hilbert–Schmidt norm of $\Phi$ and the double sum of
weighted real-basis Fourier coefficients (eq. (2.2)). -/
theorem sq_hilbertSchmidtNorm_eq_tsum_realBasis {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    Φ.hilbertSchmidtNorm ^ 2 =
      ∑' m : ℤ, ∑' n : ℤ,
        TauCeti.CircleSobolev.weight (2 * s) n * ‖(Φ (realFourierBasis m)).coeff n‖ ^ 2 := by
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Φ realFourierBasis]
  have he : Φ.hilbertSchmidtEnergy realFourierBasis =
      ∑' m : ℤ, ENNReal.ofReal (‖Φ (realFourierBasis m)‖ ^ 2) := by
    simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    refine tsum_congr fun m ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine tsum_congr fun m ↦ ?_
  rw [ENNReal.toReal_ofReal (sq_nonneg _), RealHSpace.norm_sq_eq_tsum]

/-- Exact equality between the squared Hilbert–Schmidt norm of $\Phi$ and the weighted complex
matrix entry sum $\sum_{m, n} (1 + |n|)^{2s} |\Phi_{nm}|^2$ (eq. (2.2)). -/
theorem sq_hilbertSchmidtNorm_eq_tsum_hsMatrixEntry {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (hΦ : Φ.IsHilbertSchmidt) :
    Φ.hilbertSchmidtNorm ^ 2 =
      ∑' m : ℤ, ∑' n : ℤ,
        TauCeti.CircleSobolev.weight (2 * s) n * ‖hsMatrixEntry Φ n m‖ ^ 2 := by
  rw [sq_hilbertSchmidtNorm_eq_tsum_realBasis Φ]
  have hsum_real : Summable (fun m : ℤ ↦ ‖Φ (realFourierBasis m)‖ ^ 2) :=
    (isHilbertSchmidt_iff_summable_realFourierBasis Φ).1 hΦ
  have hcol_sum (m : ℤ) :
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖hsMatrixEntry Φ n m‖ ^ 2) := by
    have h1 := (RealHSpace.hasSum_norm_sq (Φ (realFourierBasis m))).summable
    have h2 := (RealHSpace.hasSum_norm_sq (Φ (realFourierBasis (-m)))).summable
    refine (h1.add h2).of_nonneg_of_le (fun n ↦
      mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)) fun n ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0
      simp only [hsMatrixEntry, ↓reduceIte, neg_zero]
      linarith [mul_nonneg (TauCeti.CircleSobolev.weight_nonneg (2 * s) n)
        (sq_nonneg ‖(Φ (realFourierBasis 0)).coeff n‖)]
    · by_cases hmpos : 0 < m
      · have hp := norm_sq_hsMatrixEntry_pair Φ n hmpos
        have hw := TauCeti.CircleSobolev.weight_nonneg (2 * s) n
        nlinarith [sq_nonneg ‖hsMatrixEntry Φ n (-m)‖]
      · have hmneg : m < 0 := lt_of_le_of_ne (not_lt.1 hmpos) hm0
        have hp := norm_sq_hsMatrixEntry_pair Φ n (neg_pos.2 hmneg)
        rw [neg_neg] at hp
        have hw := TauCeti.CircleSobolev.weight_nonneg (2 * s) n
        nlinarith [sq_nonneg ‖hsMatrixEntry Φ n (-m)‖]
  have hpair_eq (k : ℕ) :
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
          ‖(Φ (realFourierBasis ((k : ℤ) + 1))).coeff n‖ ^ 2) +
        (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
          ‖(Φ (realFourierBasis (-((k : ℤ) + 1)))).coeff n‖ ^ 2) =
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
          ‖hsMatrixEntry Φ n ((k : ℤ) + 1)‖ ^ 2) +
        (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
          ‖hsMatrixEntry Φ n (-((k : ℤ) + 1))‖ ^ 2) := by
    rw [← (RealHSpace.hasSum_norm_sq _).summable.tsum_add (RealHSpace.hasSum_norm_sq _).summable,
      ← (hcol_sum ((k : ℤ) + 1)).tsum_add (hcol_sum (-((k : ℤ) + 1)))]
    refine tsum_congr fun n ↦ ?_
    have hp := norm_sq_hsMatrixEntry_pair Φ n (by omega : (0 : ℤ) < (k : ℤ) + 1)
    rw [← mul_add, ← mul_add, hp]
  have hsum_lhs : Summable (fun m : ℤ ↦
      ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
        ‖(Φ (realFourierBasis m)).coeff n‖ ^ 2) :=
    hsum_real.congr fun m ↦ RealHSpace.norm_sq_eq_tsum (Φ (realFourierBasis m))
  have hsum_rhs : Summable (fun m : ℤ ↦
      ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖hsMatrixEntry Φ n m‖ ^ 2) := by
    have hsplit : Summable (fun m : ℤ ↦
        (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
          ‖(Φ (realFourierBasis m)).coeff n‖ ^ 2) +
        (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
          ‖(Φ (realFourierBasis (-m))).coeff n‖ ^ 2)) :=
      hsum_lhs.add ((Equiv.neg ℤ).summable_iff.2 hsum_lhs)
    refine hsplit.of_nonneg_of_le (fun m ↦ tsum_nonneg fun n ↦
      mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)) fun m ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0
      simp only [hsMatrixEntry, ↓reduceIte, neg_zero]
      have hnn0 : (0 : ℝ) ≤ ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
          ‖(Φ (realFourierBasis 0)).coeff n‖ ^ 2 :=
        tsum_nonneg fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg (2 * s) n) (sq_nonneg _)
      linarith
    · by_cases hmpos : 0 < m
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
        rw [hpair_eq k]
        have hnn1 : (0 : ℝ) ≤ ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
            ‖hsMatrixEntry Φ n (-((k : ℤ) + 1))‖ ^ 2 :=
          tsum_nonneg fun n ↦
            mul_nonneg (TauCeti.CircleSobolev.weight_nonneg (2 * s) n) (sq_nonneg _)
        linarith
      · have hmneg : m < 0 := lt_of_le_of_ne (not_lt.1 hmpos) hm0
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
        have hpe := hpair_eq k
        have hnn : (0 : ℝ) ≤ ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
            ‖hsMatrixEntry Φ n ((k : ℤ) + 1)‖ ^ 2 :=
          tsum_nonneg fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
        change (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
            ‖hsMatrixEntry Φ n (-((k : ℤ) + 1))‖ ^ 2) ≤
          (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
            ‖(Φ (realFourierBasis (-((k : ℤ) + 1)))).coeff n‖ ^ 2) +
          (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
            ‖(Φ (realFourierBasis (-(-((k : ℤ) + 1))))).coeff n‖ ^ 2)
        rw [neg_neg]
        linarith
  rw [tsum_int_eq_zero_add_pos_neg hsum_lhs, tsum_int_eq_zero_add_pos_neg hsum_rhs]
  refine congrArg₂ (· + ·) ?_ (tsum_congr hpair_eq)
  simp [hsMatrixEntry]

/-- Row-wise square-summability of real-basis Fourier coefficients for a Hilbert–Schmidt
operator $\Phi$. -/
theorem summable_sq_realBasis_row {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ : Φ.IsHilbertSchmidt) (n : ℤ) :
    Summable (fun k : ℤ ↦ ‖(Φ (realFourierBasis k)).coeff n‖ ^ 2) := by
  have hsum_real := (isHilbertSchmidt_iff_summable_realFourierBasis Φ).1 hΦ
  have hwpos : 0 < TauCeti.CircleSobolev.weight (2 * s) n :=
    TauCeti.CircleSobolev.weight_pos (2 * s) n
  refine (hsum_real.mul_left (TauCeti.CircleSobolev.weight (2 * s) n)⁻¹).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  rw [inv_mul_eq_div, le_div_iff₀ hwpos, mul_comm]
  have hle := (RealHSpace.hasSum_norm_sq (Φ (realFourierBasis k))).summable.le_tsum n
    (fun j _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _))
  rwa [RealHSpace.norm_sq_eq_tsum]

/-- Row-wise square-summability of `hsMatrixEntry` for a Hilbert–Schmidt operator $\Phi$. -/
theorem summable_sq_hsMatrixEntry_row {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ : Φ.IsHilbertSchmidt) (n : ℤ) :
    Summable (fun m : ℤ ↦ ‖hsMatrixEntry Φ n m‖ ^ 2) := by
  have hrow := summable_sq_realBasis_row Φ hΦ n
  refine (hrow.add ((Equiv.neg ℤ).summable_iff.2 hrow)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun m ↦ ?_
  change ‖hsMatrixEntry Φ n m‖ ^ 2 ≤
    ‖(Φ (realFourierBasis m)).coeff n‖ ^ 2 + ‖(Φ (realFourierBasis (-m))).coeff n‖ ^ 2
  by_cases hm0 : m = 0
  · subst hm0; simp [hsMatrixEntry]
  · by_cases hmpos : 0 < m
    · have hp := norm_sq_hsMatrixEntry_pair Φ n hmpos
      nlinarith [sq_nonneg ‖hsMatrixEntry Φ n (-m)‖]
    · have hmneg : m < 0 := lt_of_le_of_ne (not_lt.1 hmpos) hm0
      have hp := norm_sq_hsMatrixEntry_pair Φ n (neg_pos.2 hmneg)
      rw [neg_neg] at hp
      nlinarith [sq_nonneg ‖hsMatrixEntry Φ n (-m)‖]

/-- Complex-basis formula $(\Phi \Phi^*)_{n_1, -n_2} = \sum_{m \in \mathbb{Z}} \Phi_{n_1, m}
\Phi_{n_2, -m}$ (eq. (3.6)). -/
theorem phiPhiStar_eq_tsum_hsMatrixEntry {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ : Φ.IsHilbertSchmidt) (n₁ n₂ : ℤ) :
    phiPhiStar Φ n₁ n₂ = ∑' m : ℤ, hsMatrixEntry Φ n₁ m * hsMatrixEntry Φ n₂ (-m) := by
  have hsumL : Summable (fun k : ℤ ↦
      (Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂) := by
    refine Summable.of_norm ?_
    have h1 : Summable (fun k : ℤ ↦ ‖(Φ (realFourierBasis k)).coeff n₁‖ ^ (2 : ℝ)) :=
      (summable_sq_realBasis_row Φ hΦ n₁).congr fun k ↦ (Real.rpow_two _).symm
    have h2 : Summable (fun k : ℤ ↦ ‖(Φ (realFourierBasis k)).coeff n₂‖ ^ (2 : ℝ)) :=
      (summable_sq_realBasis_row Φ hΦ n₂).congr fun k ↦ (Real.rpow_two _).symm
    simpa only [norm_mul] using (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
      Real.HolderConjugate.two_two (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) h1 h2).1
  have hsumR : Summable (fun m : ℤ ↦ hsMatrixEntry Φ n₁ m * hsMatrixEntry Φ n₂ (-m)) := by
    refine Summable.of_norm ?_
    have h1 : Summable (fun m : ℤ ↦ ‖hsMatrixEntry Φ n₁ m‖ ^ (2 : ℝ)) :=
      (summable_sq_hsMatrixEntry_row Φ hΦ n₁).congr fun m ↦ (Real.rpow_two _).symm
    have h2 : Summable (fun m : ℤ ↦ ‖hsMatrixEntry Φ n₂ (-m)‖ ^ (2 : ℝ)) :=
      ((Equiv.neg ℤ).summable_iff.2 (summable_sq_hsMatrixEntry_row Φ hΦ n₂)).congr
        fun m ↦ (Real.rpow_two _).symm
    simpa only [norm_mul] using (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
      Real.HolderConjugate.two_two (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) h1 h2).1
  unfold phiPhiStar
  rw [tsum_int_eq_zero_add_pos_neg hsumL, tsum_int_eq_zero_add_pos_neg hsumR]
  refine congrArg₂ (· + ·) (by simp [hsMatrixEntry]) (tsum_congr fun k ↦ ?_)
  set m : ℤ := (k : ℤ) + 1
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  have hnm0 : -m ≠ 0 := by omega
  have hnmnot : ¬ 0 < -m := by omega
  simp only [hsMatrixEntry, hm0, ↓reduceIte, hmpos, hnm0, hnmnot, neg_neg]
  have hinv : (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) = ((2 : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  set u₁ := (Φ (realFourierBasis m)).coeff n₁
  set v₁ := (Φ (realFourierBasis (-m))).coeff n₁
  set u₂ := (Φ (realFourierBasis m)).coeff n₂
  set v₂ := (Φ (realFourierBasis (-m))).coeff n₂
  calc u₁ * u₂ + v₁ * v₂
      = (2 : ℂ)⁻¹ * ((u₁ - Complex.I * v₁) * (u₂ + Complex.I * v₂) +
          (u₁ + Complex.I * v₁) * (u₂ - Complex.I * v₂)) := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        ring_nf; rw [hI]; ring
    _ = ((Real.sqrt 2)⁻¹ : ℂ) * (u₁ - Complex.I * v₁) *
          (((Real.sqrt 2)⁻¹ : ℂ) * (u₂ + Complex.I * v₂)) +
        ((Real.sqrt 2)⁻¹ : ℂ) * (u₁ + Complex.I * v₁) *
          (((Real.sqrt 2)⁻¹ : ℂ) * (u₂ - Complex.I * v₂)) := by
        rw [← hinv]; ring

/-- Cauchy–Schwarz bound on $(\Phi \Phi^*)_{n_1, -n_2}$ in terms of row $\ell^2$-norms. -/
theorem norm_phiPhiStar_le {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ : Φ.IsHilbertSchmidt) (n₁ n₂ : ℤ) :
    ‖phiPhiStar Φ n₁ n₂‖ ≤
      Real.sqrt (∑' k : ℤ, ‖(Φ (realFourierBasis k)).coeff n₁‖ ^ 2) *
        Real.sqrt (∑' k : ℤ, ‖(Φ (realFourierBasis k)).coeff n₂‖ ^ 2) := by
  have h1 : Summable (fun k : ℤ ↦ ‖(Φ (realFourierBasis k)).coeff n₁‖ ^ (2 : ℝ)) :=
    (summable_sq_realBasis_row Φ hΦ n₁).congr fun k ↦ (Real.rpow_two _).symm
  have h2 : Summable (fun k : ℤ ↦ ‖(Φ (realFourierBasis k)).coeff n₂‖ ^ (2 : ℝ)) :=
    (summable_sq_realBasis_row Φ hΦ n₂).congr fun k ↦ (Real.rpow_two _).symm
  obtain ⟨hsum, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) h1 h2
  have hnorm : ‖phiPhiStar Φ n₁ n₂‖ ≤
      ∑' k : ℤ, ‖(Φ (realFourierBasis k)).coeff n₁‖ * ‖(Φ (realFourierBasis k)).coeff n₂‖ :=
    (norm_tsum_le_tsum_norm (by simpa only [norm_mul] using hsum)).trans_eq
      (tsum_congr fun _ ↦ norm_mul _ _)
  refine hnorm.trans (hle.trans_eq ?_)
  simp [Real.sqrt_eq_rpow]

/-! ### Isometric Inclusion $H^s_0 \hookrightarrow H^s$ and Double-Truncated Operators $\Phi^N$ -/

/-- Isometric inclusion `RealHSpaceZero s →L[ℝ] RealHSpace s`. -/
def zeroMeanValCLM (s : ℝ) : RealHSpaceZero s →L[ℝ] RealHSpace s :=
  (zeroMeanSubmodule s).subtypeL

@[simp] theorem norm_zeroMeanValCLM (s : ℝ) (f : RealHSpaceZero s) :
    ‖zeroMeanValCLM s f‖ = ‖f‖ := by rfl

theorem hilbertSchmidtNorm_zeroMean_comp {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) :
    (zeroMeanValCLM s ∘L Φ).hilbertSchmidtNorm = Φ.hilbertSchmidtNorm :=
  ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp (zeroMeanValCLM s) (fun _ ↦ by rfl) Φ

theorem isHilbertSchmidt_zeroMean_comp_iff {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) :
    (zeroMeanValCLM s ∘L Φ).IsHilbertSchmidt ↔ Φ.IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_energy_realFourierBasis, isHilbertSchmidt_iff_energy_realFourierBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp (zeroMeanValCLM s) (fun _ ↦ by rfl)]

/-- Double-truncated Hilbert–Schmidt operator $\Phi^N = \mathbf{P}_N \circ \Phi \circ \mathbf{P}_N$
on `RealHSpace` (eq. (5.23)). -/
def hsTrunc (s : ℝ) (N : ℕ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    RealHSpace 0 →L[ℝ] RealHSpace s :=
  dirichletProjReal s N ∘L Φ ∘L dirichletProjReal 0 N

/-- Mean-zero double-truncated Hilbert–Schmidt operator
$\Phi^N = \mathbf{P}_N \circ \Phi \circ \mathbf{P}_N$ on `RealHSpaceZero` (eq. (5.23)). -/
def hsTruncZero (s : ℝ) (N : ℕ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) :
    RealHSpace 0 →L[ℝ] RealHSpaceZero s :=
  dirichletProjRealZero s N ∘L Φ ∘L dirichletProjReal 0 N

theorem hsTrunc_realFourierBasis (s : ℝ) (N : ℕ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (k : ℤ) :
    hsTrunc s N Φ (realFourierBasis k) =
      if |k| ≤ (N : ℤ) then dirichletProjReal s N (Φ (realFourierBasis k)) else 0 := by
  simp only [hsTrunc, ContinuousLinearMap.comp_apply, dirichletProjReal_realFourierBasis]
  split_ifs <;> simp

theorem hsTruncZero_realFourierBasis (s : ℝ) (N : ℕ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) (k : ℤ) :
    hsTruncZero s N Φ (realFourierBasis k) =
      if |k| ≤ (N : ℤ) then dirichletProjRealZero s N (Φ (realFourierBasis k)) else 0 := by
  simp only [hsTruncZero, ContinuousLinearMap.comp_apply, dirichletProjReal_realFourierBasis]
  split_ifs <;> simp

theorem hsTrunc_isHilbertSchmidt (s : ℝ) (N : ℕ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    (hsTrunc s N Φ).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_summable_realFourierBasis]
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk ↦ ?_
  have hnot : ¬ |k| ≤ (N : ℤ) := fun h ↦ hk (Finset.mem_Icc.2 (abs_le.1 h))
  simp [hsTrunc_realFourierBasis, hnot]

theorem hsTruncZero_isHilbertSchmidt (s : ℝ) (N : ℕ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) :
    (hsTruncZero s N Φ).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_summable_realFourierBasis]
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk ↦ ?_
  have hnot : ¬ |k| ≤ (N : ℤ) := fun h ↦ hk (Finset.mem_Icc.2 (abs_le.1 h))
  simp [hsTruncZero_realFourierBasis, hnot]

theorem hilbertSchmidtNorm_hsTrunc_le (s : ℝ) (N : ℕ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (hΦ : Φ.IsHilbertSchmidt) :
    (hsTrunc s N Φ).hilbertSchmidtNorm ≤ Φ.hilbertSchmidtNorm := by
  refine (pow_le_pow_iff_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) two_ne_zero).1 ?_
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ realFourierBasis,
    ContinuousLinearMap.sq_hilbertSchmidtNorm _ realFourierBasis]
  refine ENNReal.toReal_mono ((isHilbertSchmidt_iff_energy_realFourierBasis Φ).1 hΦ) ?_
  simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  refine tsum_le_tsum (fun k ↦ ?_)
  rw [hsTrunc_realFourierBasis]
  split_ifs
  · gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_dirichletProj_le N (Φ (realFourierBasis k)).toSob)
  · simp

theorem hilbertSchmidtNorm_hsTruncZero_le (s : ℝ) (N : ℕ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) (hΦ : Φ.IsHilbertSchmidt) :
    (hsTruncZero s N Φ).hilbertSchmidtNorm ≤ Φ.hilbertSchmidtNorm := by
  rw [← hilbertSchmidtNorm_zeroMean_comp Φ, ← hilbertSchmidtNorm_zeroMean_comp (hsTruncZero s N Φ)]
  exact hilbertSchmidtNorm_hsTrunc_le s N (zeroMeanValCLM s ∘L Φ)
    ((isHilbertSchmidt_zeroMean_comp_iff Φ).2 hΦ)

/-- Hilbert–Schmidt convergence $\|\Phi - \Phi^N\|_{\mathrm{HS}(L^2; H^s)} \to 0$ as
$N \to \infty$ (eq. (5.24)). -/
theorem tendsto_hilbertSchmidtNorm_sub_hsTrunc {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (hΦ : Φ.IsHilbertSchmidt) :
    Tendsto (fun N : ℕ ↦ (Φ - hsTrunc s N Φ).hilbertSchmidtNorm) atTop (𝓝 0) := by
  have hsum : Summable (fun k : ℤ ↦ ‖Φ (realFourierBasis k)‖ ^ 2) :=
    (isHilbertSchmidt_iff_summable_realFourierBasis Φ).1 hΦ
  have hsq_eq (N : ℕ) : (Φ - hsTrunc s N Φ).hilbertSchmidtNorm ^ 2 =
      ∑' k : ℤ, ‖(Φ - hsTrunc s N Φ) (realFourierBasis k)‖ ^ 2 := by
    rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ realFourierBasis]
    have he : (Φ - hsTrunc s N Φ).hilbertSchmidtEnergy realFourierBasis =
        ∑' k : ℤ, ENNReal.ofReal (‖(Φ - hsTrunc s N Φ) (realFourierBasis k)‖ ^ 2) := by
      simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun k ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hsq_tendsto :
      Tendsto (fun N : ℕ ↦ ∑' k : ℤ, ‖(Φ - hsTrunc s N Φ) (realFourierBasis k)‖ ^ 2)
        atTop (𝓝 (∑' _k : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_)
      (Eventually.of_forall fun N k ↦ ?_)
    · have ht0 : Tendsto (fun N : ℕ ↦ ‖Φ (realFourierBasis k) -
          dirichletProjReal s N (Φ (realFourierBasis k))‖ ^ 2) atTop (𝓝 0) := by
        have h1 := ((tendsto_const_nhds (x := Φ (realFourierBasis k))).sub
          (tendsto_dirichletProjReal (Φ (realFourierBasis k)))).norm.pow 2
        simpa using h1
      refine ht0.congr' ?_
      filter_upwards [eventually_ge_atTop k.natAbs] with N hN
      have hle : |k| ≤ (N : ℤ) := by
        have : (k.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.2 hN
        simpa [Int.natCast_natAbs] using this
      simp [hsTrunc_realFourierBasis, hle]
    · rw [Real.norm_of_nonneg (sq_nonneg _), FunLike.coe_sub, Pi.sub_apply,
        hsTrunc_realFourierBasis]
      split_ifs
      · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact norm_sub_dirichletProj_le N (Φ (realFourierBasis k)).toSob
      · simp
  simp only [tsum_zero] at hsq_tendsto
  have hnorm_eq : (fun N : ℕ ↦ (Φ - hsTrunc s N Φ).hilbertSchmidtNorm) =
      fun N : ℕ ↦ Real.sqrt (∑' k : ℤ, ‖(Φ - hsTrunc s N Φ) (realFourierBasis k)‖ ^ 2) := by
    funext N
    rw [← hsq_eq N, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
  rw [hnorm_eq]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto

/-- Mean-zero Hilbert–Schmidt convergence $\|\Phi - \Phi^N\|_{\mathrm{HS}(L^2; H^s_0)} \to 0$ as
$N \to \infty$ (eq. (5.24)). -/
theorem tendsto_hilbertSchmidtNorm_sub_hsTruncZero {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) (hΦ : Φ.IsHilbertSchmidt) :
    Tendsto (fun N : ℕ ↦ (Φ - hsTruncZero s N Φ).hilbertSchmidtNorm) atTop (𝓝 0) := by
  have h := tendsto_hilbertSchmidtNorm_sub_hsTrunc (zeroMeanValCLM s ∘L Φ)
    ((isHilbertSchmidt_zeroMean_comp_iff Φ).2 hΦ)
  refine h.congr fun N ↦ ?_
  have heq : zeroMeanValCLM s ∘L Φ - hsTrunc s N (zeroMeanValCLM s ∘L Φ) =
      zeroMeanValCLM s ∘L (Φ - hsTruncZero s N Φ) := by
    ext f; rfl
  rw [heq, hilbertSchmidtNorm_zeroMean_comp]

/-! ### Complex-Valued Brownian Motions $B_m(t)$ Associated with a Real Cylindrical BM -/

/-- Complex-valued Brownian motions $B_m(t)$ constructed from an i.i.d. real family
`W : ℤ → ℝ≥0 → Ω → ℝ` via $B_0 = W_0$, $B_m = (W_m + i W_{-m})/\sqrt{2}$ for $m > 0$, and
$B_{-m} = \overline{B_m}$ (eq. (2.4)). -/
def complexBM {Ω : Type*} (W : ℤ → ℝ≥0 → Ω → ℝ) (m : ℤ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  if m = 0 then (W 0 t ω : ℂ)
  else if 0 < m then
    ((Real.sqrt 2)⁻¹ : ℂ) * ((W m t ω : ℂ) + Complex.I * (W (-m) t ω : ℂ))
  else
    ((Real.sqrt 2)⁻¹ : ℂ) * ((W (-m) t ω : ℂ) - Complex.I * (W m t ω : ℂ))

/-- Reality symmetry $B_{-m}(t) = \overline{B_m(t)}$ (Section 2.2). -/
theorem complexBM_neg {Ω : Type*} (W : ℤ → ℝ≥0 → Ω → ℝ) (m : ℤ) (t : ℝ≥0) (ω : Ω) :
    complexBM W (-m) t ω = star (complexBM W m t ω) := by
  unfold complexBM
  by_cases hm0 : m = 0
  · subst hm0; simp
  · by_cases hmpos : 0 < m
    · have hnm0 : -m ≠ 0 := by omega
      have hnmnot : ¬ 0 < -m := by omega
      simp only [hm0, ↓reduceIte, hmpos, hnm0, hnmnot, neg_neg, star_mul', Complex.star_def,
        star_add, Complex.conj_I, Complex.conj_ofReal, map_inv₀]
      ring
    · have hmneg : m < 0 := lt_of_le_of_ne (not_lt.1 hmpos) hm0
      have hnm0 : -m ≠ 0 := by omega
      have hnmpos : 0 < -m := by omega
      simp only [hm0, ↓reduceIte, hmpos, hnm0, hnmpos, neg_neg, star_mul', Complex.star_def,
        star_sub, Complex.conj_I, Complex.conj_ofReal, map_inv₀]
      ring

/-- Exact pairing identity $\Phi_{n, m} B_m(t) + \Phi_{n, -m} B_{-m}(t) =
\widehat{\Phi(e_m)}(n) W_m(t) + \widehat{\Phi(e_{-m})}(n) W_{-m}(t)$ for $m > 0$, showing that
the complex expansion $\sum_m \Phi_{nm} B_m(t)$ equals the real Hilbert-basis expansion
$\sum_k \widehat{\Phi(e_k)}(n) W_k(t)$. -/
theorem hsMatrixEntry_mul_complexBM_pair {Ω : Type*} {s : ℝ}
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (W : ℤ → ℝ≥0 → Ω → ℝ)
    (n : ℤ) {m : ℤ} (hm : 0 < m) (t : ℝ≥0) (ω : Ω) :
    hsMatrixEntry Φ n m * complexBM W m t ω +
      hsMatrixEntry Φ n (-m) * complexBM W (-m) t ω =
      (Φ (realFourierBasis m)).coeff n * (W m t ω : ℂ) +
        (Φ (realFourierBasis (-m))).coeff n * (W (-m) t ω : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  have hnm0 : -m ≠ 0 := by omega
  have hnmnot : ¬ 0 < -m := by omega
  simp only [hsMatrixEntry, complexBM, hm0, ↓reduceIte, hm, hnm0, hnmnot, neg_neg]
  have hinv : (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) = ((2 : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  set u := (Φ (realFourierBasis m)).coeff n
  set v := (Φ (realFourierBasis (-m))).coeff n
  set x := (W m t ω : ℂ)
  set y := (W (-m) t ω : ℂ)
  calc ((Real.sqrt 2)⁻¹ : ℂ) * (u - Complex.I * v) * (((Real.sqrt 2)⁻¹ : ℂ) * (x + Complex.I * y)) +
        ((Real.sqrt 2)⁻¹ : ℂ) * (u + Complex.I * v) * (((Real.sqrt 2)⁻¹ : ℂ) * (x - Complex.I * y))
      = (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) *
          ((u - Complex.I * v) * (x + Complex.I * y) +
            (u + Complex.I * v) * (x - Complex.I * y)) := by ring
    _ = (2 : ℂ)⁻¹ * ((u - Complex.I * v) * (x + Complex.I * y) +
          (u + Complex.I * v) * (x - Complex.I * y)) := by rw [hinv]
    _ = u * x + v * y := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        ring_nf; rw [hI]; ring

end Papers.arxiv_2610_29935
