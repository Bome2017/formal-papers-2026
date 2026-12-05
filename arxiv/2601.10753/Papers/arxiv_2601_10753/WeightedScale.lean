module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Chakraborty, Varinder Kumar, "Fredholm
   Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier Modes",
   arXiv:2601.10753, https://arxiv.org/abs/2601.10753. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2601_10753.TwistedHilbert

import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# The Weighted Hilbert Scale $H^s_{1/2}$

This module formalizes Section 3 of Chakraborty and Kumar, *Fredholm Theory
on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier Modes*
(`arXiv:2601.10753v1`):

- The spectral weight $w_s(k) = (1 + (k + \tfrac{1}{2})^2)^{s/2}$ (`twistedWeight`) and the
  weighted sequence Hilbert space $\ell^2_s(\mathbb{Z})$ (`WeightedL2Seq`) instantiated on the
  canonical `SequenceSpace.WeightedLp` carrier.
- The twisted Hilbert scale $H^s_{1/2} = \mathcal{F}_{1/2}^{-1}(\ell^2_s(\mathbb{Z}))$ for all
  $s \in \mathbb{R}$ (`TwistedSobolevSpace`), equipped with the inner product and norm
  $\|f\|_{H^s_{1/2}}^2 = \sum_{k \in \mathbb{Z}} (1 + |k + \tfrac{1}{2}|^2)^s
  |\langle \psi_k, f \rangle|^2$, together with the unitary Fourier coefficient isomorphism
  $\mathcal{F}_{1/2} : H^s_{1/2} \simeq_{\mathrm{li}} \ell^2_s(\mathbb{Z})$
  (`twistedScaleFourierMap`).
- For $s \ge 0$, the canonical realization $H^s_{1/2} \hookrightarrow H_{1/2} \subset L^2([0,1])$
  (`twistedSobolevSpaceToTwistedHilbert`, `twistedSobolevZeroEquiv`).
- Continuous scale embeddings $H^t_{1/2} \hookrightarrow H^s_{1/2}$ for $s \le t$
  (`twistedScaleEmbed`) and compactness of the adjacent embedding
  $H^{s+1}_{1/2} \hookrightarrow H^s_{1/2}$ for every $s \in \mathbb{R}$
  (`isCompactOperator_twistedScaleEmbedSucc`).

## Main declarations

- `Papers.arxiv_2601_10753.twistedWeight`, `Papers.arxiv_2601_10753.one_le_one_add_halfInt_sq`,
  `Papers.arxiv_2601_10753.halfInt_sq_le_one_add`: weight $(1 + (k + \tfrac{1}{2})^2)^{s/2}$
  and spectral weight bounds.
- `Papers.arxiv_2601_10753.WeightedL2Seq`: weighted sequence space $\ell^2_s(\mathbb{Z})$.
- `Papers.arxiv_2601_10753.TwistedSobolevSpace`: twisted Sobolev scale space $H^s_{1/2}$.
- `Papers.arxiv_2601_10753.twistedScaleFourierMap`: unitary isomorphism
  $\mathcal{F}_{1/2} : H^s_{1/2} \simeq_{\mathrm{li}} \ell^2_s(\mathbb{Z})$.
- `Papers.arxiv_2601_10753.twistedScaleEmbed`: continuous embedding
  $H^t_{1/2} \hookrightarrow H^s_{1/2}$ for $s \le t$.
- `Papers.arxiv_2601_10753.twistedScaleEmbedSucc`,
  `Papers.arxiv_2601_10753.isCompactOperator_twistedScaleEmbedSucc`: compact adjacent
  embedding $H^{s+1}_{1/2} \hookrightarrow H^s_{1/2}$.

## Source correspondence

Corresponds to `Main.tex`:
- Equation for $\ell^2_s(\mathbb{Z})$: `twistedWeight`, `WeightedL2Seq`,
  `weightedL2Seq_norm_sq`.
- Definition 3.1: `TwistedSobolevSpace`,
  `twistedSobolevSpace_norm_sq`.
- Proposition 3.2: `TwistedSobolevSpace.instInnerProductSpace`,
  `instCompleteSpaceTwistedSobolevSpace`, `twistedScaleFourierMap`.
- Proposition 3.3: `twistedScaleEmbedSucc`,
  `isCompactOperator_twistedScaleEmbedSucc`.
-/

namespace Papers.arxiv_2601_10753

public section

open scoped ComplexConjugate ENNReal InnerProductSpace
open Filter Topology

/-! ### 1. Spectral Weights and Weighted Sequence Spaces $\ell^2_s(\mathbb{Z})$ -/

/-- The scale weight $w_s(k) = (1 + (k + \tfrac{1}{2})^2)^{s/2}$ on $\mathbb{Z}$, whose square
is $(1 + |k + \tfrac{1}{2}|^2)^s$. -/
noncomputable def twistedWeight (s : ℝ) (k : ℤ) : ℝ :=
  (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (s / 2)

/-- Lower bound $1 \le 1 + (k + \tfrac{1}{2})^2$. -/
theorem one_le_one_add_halfInt_sq (k : ℤ) :
    1 ≤ 1 + ((k : ℝ) + 1 / 2) ^ 2 := by
  linarith [sq_nonneg ((k : ℝ) + 1 / 2)]

private lemma one_add_halfInt_sq_pos (k : ℤ) :
    0 < 1 + ((k : ℝ) + 1 / 2) ^ 2 := by
  linarith [one_le_one_add_halfInt_sq k]

/-- Upper bound $(k + \tfrac{1}{2})^2 \le 1 + (k + \tfrac{1}{2})^2$. -/
theorem halfInt_sq_le_one_add (k : ℤ) :
    ((k : ℝ) + 1 / 2) ^ 2 ≤ 1 + ((k : ℝ) + 1 / 2) ^ 2 := by
  linarith

/-- Positivity of the spectral weight $w_s(k) > 0$. -/
theorem twistedWeight_pos (s : ℝ) (k : ℤ) : 0 < twistedWeight s k :=
  Real.rpow_pos_of_pos (one_add_halfInt_sq_pos k) (s / 2)

/-- Square of the weight: $w_s(k)^2 = (1 + (k + \tfrac{1}{2})^2)^s$. -/
theorem twistedWeight_sq (s : ℝ) (k : ℤ) :
    (twistedWeight s k) ^ 2 = (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s := by
  rw [twistedWeight, ← Real.rpow_natCast, ← Real.rpow_mul (one_add_halfInt_sq_pos k).le]
  ring_nf

@[simp]
theorem twistedWeight_zero (k : ℤ) : twistedWeight 0 k = 1 := by
  simp [twistedWeight]

theorem twistedWeight_add (s t : ℝ) (k : ℤ) :
    twistedWeight (s + t) k = twistedWeight s k * twistedWeight t k := by
  rw [twistedWeight, twistedWeight, twistedWeight,
    ← Real.rpow_add (one_add_halfInt_sq_pos k)]
  ring_nf

theorem twistedWeight_le_of_le {s t : ℝ} (hst : s ≤ t) (k : ℤ) :
    twistedWeight s k ≤ twistedWeight t k :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_halfInt_sq k) (by linarith)

theorem twistedWeight_succ_sq (s : ℝ) (k : ℤ) :
    (twistedWeight (s + 1) k) ^ 2 =
      (1 + ((k : ℝ) + 1 / 2) ^ 2) * (twistedWeight s k) ^ 2 := by
  rw [twistedWeight_add, mul_pow, twistedWeight_sq 1 k, Real.rpow_one]
  ring

/-- The weighted sequence space $\ell^2_s(\mathbb{Z})$ of complex sequences
$(a_k)_{k \in \mathbb{Z}}$ satisfying $\sum_{k \in \mathbb{Z}} (1 + |k + \tfrac{1}{2}|^2)^s
|a_k|^2 < \infty$. -/
abbrev WeightedL2Seq (s : ℝ) :=
  SequenceSpace.WeightedLp 2 (twistedWeight s) (twistedWeight_pos s) ℂ

/-- Summability of the weighted squared moduli for $a \in \ell^2_s(\mathbb{Z})$. -/
theorem weightedL2Seq_hasSum_norm_sq (s : ℝ) (a : WeightedL2Seq s) :
    HasSum (fun k : ℤ ↦ (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖a k‖ ^ 2) (‖a‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := a.hasSum_mul_norm_rpow hp
  have hfn : (fun k : ℤ ↦ (twistedWeight s k * ‖a k‖) ^ (2 : ℝ≥0∞).toReal) =
      (fun k : ℤ ↦ (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖a k‖ ^ 2) := by
    ext k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, twistedWeight_sq]
  have hval : ‖a‖ ^ (2 : ℝ≥0∞).toReal = ‖a‖ ^ 2 := by
    simp [ENNReal.toReal_ofNat]
  rwa [hfn, hval] at h

/-- Explicit norm-squared formula $\|a\|_{\ell^2_s}^2 =
\sum_{k \in \mathbb{Z}} (1 + |k + \tfrac{1}{2}|^2)^s |a_k|^2$. -/
theorem weightedL2Seq_norm_sq (s : ℝ) (a : WeightedL2Seq s) :
    ‖a‖ ^ 2 = ∑' k : ℤ, (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖a k‖ ^ 2 :=
  (weightedL2Seq_hasSum_norm_sq s a).tsum_eq.symm

private lemma memℓp_weighted_mul (s : ℝ) (a : WeightedL2Seq s) :
    Memℓp (fun k : ℤ ↦ (twistedWeight s k : ℂ) * a k) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  refine (a.summable_mul_norm_rpow hp).congr fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (twistedWeight_pos s k).le]

/-- Multiplication by the weight sequence $w_s$ identifies $\ell^2_s(\mathbb{Z})$ unitarily with
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def weightedL2SeqToL2 (s : ℝ) :
    WeightedL2Seq s ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun a := ⟨fun k : ℤ ↦ (twistedWeight s k : ℂ) * a k, memℓp_weighted_mul s a⟩
  invFun b :=
    SequenceSpace.WeightedLp.ofSummableRpow
      (fun k : ℤ ↦ ((twistedWeight s k : ℂ))⁻¹ * b k)
      (by norm_num)
      (by
        have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        have hsum := (memℓp_gen_iff hp).mp b.2
        refine hsum.congr fun k ↦ ?_
        have hw : (twistedWeight s k : ℝ) ≠ 0 := (twistedWeight_pos s k).ne'
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (twistedWeight_pos s k).le]
        rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul])
  map_add' a b := by
    ext k
    simp only [lp.coeFn_add]
    change (twistedWeight s k : ℂ) * (a k + b k) =
      (twistedWeight s k : ℂ) * a k + (twistedWeight s k : ℂ) * b k
    ring
  map_smul' c a := by
    ext k
    simp only [RingHom.id_apply, lp.coeFn_smul]
    change (twistedWeight s k : ℂ) * (c * a k) = c * ((twistedWeight s k : ℂ) * a k)
    ring
  left_inv a := by
    ext k
    have hw : (twistedWeight s k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (twistedWeight_pos s k).ne'
    change ((twistedWeight s k : ℂ))⁻¹ * ((twistedWeight s k : ℂ) * a k) = a k
    exact inv_mul_cancel_left₀ hw (a k)
  right_inv b := by
    ext k
    have hw : (twistedWeight s k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (twistedWeight_pos s k).ne'
    change (twistedWeight s k : ℂ) * (((twistedWeight s k : ℂ))⁻¹ * b k) = b k
    exact mul_inv_cancel_left₀ hw (b k)
  norm_map' a := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    let b : lp (fun _ : ℤ ↦ ℂ) 2 :=
      ⟨fun k : ℤ ↦ (twistedWeight s k : ℂ) * a k, memℓp_weighted_mul s a⟩
    have hsq : ‖b‖ ^ 2 = ‖a‖ ^ 2 := by
      have h1 := lp.hasSum_norm hp b
      have h2 := a.hasSum_mul_norm_rpow hp
      have heq : (fun k : ℤ ↦ ‖b k‖ ^ (2 : ℝ≥0∞).toReal) =
          (fun k : ℤ ↦ (twistedWeight s k * ‖a k‖) ^ (2 : ℝ≥0∞).toReal) := by
        ext k
        have hbk : b k = (twistedWeight s k : ℂ) * a k := rfl
        rw [hbk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (twistedWeight_pos s k).le]
      rw [heq] at h1
      have hts := h1.unique h2
      simpa [ENNReal.toReal_ofNat] using hts
    change ‖b‖ = ‖a‖
    nlinarith [norm_nonneg b, norm_nonneg a]

@[simp]
theorem weightedL2SeqToL2_apply (s : ℝ) (a : WeightedL2Seq s) (k : ℤ) :
    weightedL2SeqToL2 s a k = (twistedWeight s k : ℂ) * a k := by
  simp [weightedL2SeqToL2]

@[simp]
theorem weightedL2SeqToL2_symm_apply (s : ℝ) (b : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    (weightedL2SeqToL2 s).symm b k = ((twistedWeight s k : ℂ))⁻¹ * b k := by
  have h := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x k)
    ((weightedL2SeqToL2 s).apply_symm_apply b)
  rw [weightedL2SeqToL2_apply] at h
  have hw : (twistedWeight s k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (twistedWeight_pos s k).ne'
  exact mul_left_cancel₀ hw (h.trans (mul_inv_cancel_left₀ hw (b k)).symm)

/-- Inner product space instance on $\ell^2_s(\mathbb{Z})$, induced via the isometric
identification with $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable instance instInnerProductSpaceWeightedL2Seq (s : ℝ) :
    InnerProductSpace ℂ (WeightedL2Seq s) :=
  InnerProductSpace.ofNorm ℂ fun a b ↦ by
    have h := parallelogram_law_with_norm ℂ (weightedL2SeqToL2 s a) (weightedL2SeqToL2 s b)
    rw [← map_add, ← map_sub] at h
    simpa only [LinearIsometryEquiv.norm_map, sq] using h

theorem weightedL2Seq_inner_eq (s : ℝ) (a b : WeightedL2Seq s) :
    ⟪a, b⟫_ℂ = ⟪weightedL2SeqToL2 s a, weightedL2SeqToL2 s b⟫_ℂ :=
  ((weightedL2SeqToL2 s).toLinearIsometry.inner_map_map a b).symm

/-- Explicit coordinate series for the inner product on $\ell^2_s(\mathbb{Z})$:
$\langle a, b \rangle_{\ell^2_s} = \sum_{k \in \mathbb{Z}} (1 + (k + \tfrac{1}{2})^2)^s
\overline{a_k} b_k$. -/
theorem weightedL2Seq_inner_tsum (s : ℝ) (a b : WeightedL2Seq s) :
    ⟪a, b⟫_ℂ = ∑' k : ℤ, (((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) *
      (starRingEnd ℂ (a k) * b k) := by
  rw [weightedL2Seq_inner_eq, (lp.hasSum_inner (weightedL2SeqToL2 s a)
    (weightedL2SeqToL2 s b)).tsum_eq.symm]
  congr 1 with k
  simp only [weightedL2SeqToL2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hw : ((twistedWeight s k : ℂ) * (twistedWeight s k : ℂ)) =
      (((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, twistedWeight_sq]
  calc (twistedWeight s k : ℂ) * b k *
        ((twistedWeight s k : ℂ) * starRingEnd ℂ (a k))
      = ((twistedWeight s k : ℂ) * (twistedWeight s k : ℂ)) *
          (starRingEnd ℂ (a k) * b k) := by ring
    _ = (((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) *
          (starRingEnd ℂ (a k) * b k) := by rw [hw]

/-! ### 2. Continuous and Compact Embeddings on $\ell^2_s(\mathbb{Z})$ -/

/-- Canonical continuous embedding $\ell^2_t(\mathbb{Z}) \hookrightarrow \ell^2_s(\mathbb{Z})$
for $s \le t$. -/
noncomputable def seqEmbed {s t : ℝ} (hst : s ≤ t) :
    WeightedL2Seq t →L[ℂ] WeightedL2Seq s :=
  SequenceSpace.WeightedLp.changeWeight ℂ (twistedWeight_pos s) (twistedWeight_pos t)
    zero_le_one (fun k ↦ by simpa using twistedWeight_le_of_le hst k)

@[simp]
theorem seqEmbed_apply {s t : ℝ} (hst : s ≤ t) (a : WeightedL2Seq t) (k : ℤ) :
    seqEmbed hst a k = a k := by
  simp [seqEmbed]

theorem seqEmbed_norm_le {s t : ℝ} (hst : s ≤ t) :
    ‖seqEmbed hst‖ ≤ 1 :=
  SequenceSpace.WeightedLp.norm_changeWeight_le ℂ (twistedWeight_pos s) (twistedWeight_pos t)
    zero_le_one (fun k ↦ by simpa using twistedWeight_le_of_le hst k)

theorem seqEmbed_injective {s t : ℝ} (hst : s ≤ t) :
    Function.Injective (seqEmbed hst) := by
  intro a b hab
  ext k
  simpa using congrArg (fun x : WeightedL2Seq s ↦ x k) hab

/-- Adjacent scale inclusion $\ell^2_{s+1}(\mathbb{Z}) \hookrightarrow \ell^2_s(\mathbb{Z})$. -/
noncomputable def seqEmbedSucc (s : ℝ) :
    WeightedL2Seq (s + 1) →L[ℂ] WeightedL2Seq s :=
  seqEmbed (by linarith)

private lemma bound_outside_Icc (N : ℕ) {k : ℤ} (hk : k ∉ Finset.Icc (-(N : ℤ)) N) :
    (1 + ((N : ℝ) + 1 / 2) ^ 2) ≤ 1 + ((k : ℝ) + 1 / 2) ^ 2 := by
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with hlt | hgt
  · have hk1 : (k : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have h1 : (N : ℝ) + 1 / 2 ≤ -((k : ℝ) + 1 / 2) := by linarith
    have hsq : ((N : ℝ) + 1 / 2) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) + 1 / 2 by positivity]
    linarith
  · have hk1 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have h1 : (N : ℝ) + 1 / 2 ≤ (k : ℝ) + 1 / 2 := by linarith
    have hsq : ((N : ℝ) + 1 / 2) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) + 1 / 2 by positivity]
    linarith

private noncomputable def seqRankOne (s : ℝ) (k : ℤ) :
    WeightedL2Seq (s + 1) →L[ℂ] WeightedL2Seq s :=
  (SequenceSpace.WeightedLp.singleCLM ℂ (p := 2) k).comp
    (SequenceSpace.WeightedLp.evalCLM ℂ (p := 2) k)

/-- Finite-rank frequency cutoff $P_N : \ell^2_{s+1}(\mathbb{Z}) \to \ell^2_s(\mathbb{Z})$
retaining modes $|k| \le N$. -/
private noncomputable def seqTruncate (s : ℝ) (N : ℕ) :
    WeightedL2Seq (s + 1) →L[ℂ] WeightedL2Seq s :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, seqRankOne s k

private lemma seqTruncate_apply (s : ℝ) (N : ℕ) (a : WeightedL2Seq (s + 1)) (j : ℤ) :
    seqTruncate s N a j = if j ∈ Finset.Icc (-(N : ℤ)) N then a j else 0 := by
  classical
  simp only [seqTruncate, seqRankOne, sum_apply, ContinuousLinearMap.comp_apply,
    SequenceSpace.WeightedLp.sum_apply, SequenceSpace.WeightedLp.singleCLM_apply,
    SequenceSpace.WeightedLp.single_apply, SequenceSpace.WeightedLp.evalCLM_apply]
  by_cases hj : j ∈ Finset.Icc (-(N : ℤ)) N
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro hnot
      exact absurd hj hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp [hkj]

private lemma isCompactOperator_seqRankOne (s : ℝ) (k : ℤ) :
    IsCompactOperator (seqRankOne s k) := by
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  rw [LinearMap.HasFiniteRange, Submodule.fg_iff_finiteDimensional]
  have hle : LinearMap.range (seqRankOne s k : WeightedL2Seq (s + 1) →ₗ[ℂ] WeightedL2Seq s) ≤
      Submodule.span ℂ {(SequenceSpace.WeightedLp.single 2 k 1 : WeightedL2Seq s)} := by
    rintro _ ⟨a, rfl⟩
    change seqRankOne s k a ∈ _
    have h1 : seqRankOne s k a =
        a k • (SequenceSpace.WeightedLp.single 2 k 1 : WeightedL2Seq s) := by
      ext j
      simp [seqRankOne, SequenceSpace.WeightedLp.single_apply,
        SequenceSpace.WeightedLp.smul_apply, Pi.single_apply]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma isCompactOperator_seqTruncate (s : ℝ) (N : ℕ) :
    IsCompactOperator (seqTruncate s N) := by
  unfold seqTruncate
  induction Finset.Icc (-(N : ℤ)) N using Finset.induction_on with
  | empty =>
    simpa using (isCompactOperator_zero :
      IsCompactOperator (0 : WeightedL2Seq (s + 1) → WeightedL2Seq s))
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk]
    change IsCompactOperator (⇑(seqRankOne s k) + ⇑(∑ x ∈ S, seqRankOne s x))
    exact (isCompactOperator_seqRankOne s k).add ih

private lemma norm_seqEmbedSucc_sub_seqTruncate_le (s : ℝ) (N : ℕ) :
    ‖seqEmbedSucc s - seqTruncate s N‖ ≤
      ((1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹) ^ (1 / 2 : ℝ) := by
  have hposN : 0 < 1 + ((N : ℝ) + 1 / 2) ^ 2 := by positivity
  have hnonneg : 0 ≤ ((1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹) ^ (1 / 2 : ℝ) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun a ↦ ?_
  have hsq : ‖(seqEmbedSucc s - seqTruncate s N) a‖ ^ 2 ≤
      (((1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹) ^ (1 / 2 : ℝ) * ‖a‖) ^ 2 := by
    rw [weightedL2Seq_norm_sq, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (inv_nonneg.mpr hposN.le)]
    norm_num
    have hsum1 := (weightedL2Seq_hasSum_norm_sq s ((seqEmbedSucc s - seqTruncate s N) a)).summable
    have hsum2 := ((weightedL2Seq_hasSum_norm_sq (s + 1) a).summable).mul_left
      (1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹
    calc ∑' k : ℤ, (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖(seqEmbedSucc s - seqTruncate s N) a k‖ ^ 2
        ≤ ∑' k : ℤ, (1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹ *
            ((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (s + 1) * ‖a k‖ ^ 2) := by
          refine hsum1.tsum_le_tsum (fun k ↦ ?_) hsum2
          simp only [sub_apply, SequenceSpace.WeightedLp.sub_apply,
            seqEmbedSucc, seqEmbed_apply, seqTruncate_apply]
          by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
          · simp only [hk, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, mul_zero]
            positivity
          · simp only [hk, ↓reduceIte, sub_zero]
            have hle := bound_outside_Icc N hk
            have hinv : (1 + ((k : ℝ) + 1 / 2) ^ 2)⁻¹ ≤ (1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹ :=
              inv_anti₀ hposN hle
            have hdecomp : (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s =
                (1 + ((k : ℝ) + 1 / 2) ^ 2)⁻¹ * (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (s + 1) := by
              rw [← twistedWeight_sq, ← twistedWeight_sq, twistedWeight_succ_sq]
              have hne : 1 + ((k : ℝ) + 1 / 2) ^ 2 ≠ 0 := (one_add_halfInt_sq_pos k).ne'
              field_simp [hne]
            rw [hdecomp]
            have hnn : 0 ≤ (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (s + 1) * ‖a k‖ ^ 2 := by positivity
            calc (1 + ((k : ℝ) + 1 / 2) ^ 2)⁻¹ * (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (s + 1) *
                  ‖a k‖ ^ 2
                = (1 + ((k : ℝ) + 1 / 2) ^ 2)⁻¹ *
                    ((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (s + 1) * ‖a k‖ ^ 2) := by ring
              _ ≤ (1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹ *
                    ((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (s + 1) * ‖a k‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right hinv hnn
      _ = (1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹ *
            ∑' k : ℤ, (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (s + 1) * ‖a k‖ ^ 2 := tsum_mul_left
      _ = (1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹ * ‖a‖ ^ 2 := by rw [← weightedL2Seq_norm_sq]
  nlinarith [norm_nonneg ((seqEmbedSucc s - seqTruncate s N) a),
    mul_nonneg hnonneg (norm_nonneg a)]

/-- Compactness of $\ell^2_{s+1}(\mathbb{Z}) \hookrightarrow \ell^2_s(\mathbb{Z})$ as the
operator-norm limit of finite-rank frequency truncations. -/
theorem isCompactOperator_seqEmbedSucc (s : ℝ) :
    IsCompactOperator (seqEmbedSucc s) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun N : ℕ ↦ seqTruncate s N)
    ?_ (Filter.Eventually.of_forall fun N ↦ isCompactOperator_seqTruncate s N)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htend_base : Tendsto (fun N : ℕ ↦ 1 + ((N : ℝ) + 1 / 2) ^ 2) atTop atTop := by
    refine tendsto_atTop_add_const_left atTop 1 ?_
    exact tendsto_pow_atTop (by norm_num) |>.comp
      (tendsto_atTop_add_const_right atTop (1 / 2) tendsto_natCast_atTop_atTop)
  have htend_inv : Tendsto (fun N : ℕ ↦ (1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htend_base
  have htend_rpow : Tendsto (fun N : ℕ ↦ ((1 + ((N : ℝ) + 1 / 2) ^ 2)⁻¹) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h0 : ((0 : ℝ) ^ (1 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    rw [← h0]
    exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
      htend_inv
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htend_rpow
  simpa [norm_sub_rev] using norm_seqEmbedSucc_sub_seqTruncate_le s N

/-! ### 3. The Twisted Sobolev Hilbert Scale $H^s_{1/2}$ -/

/-- The twisted Sobolev space $H^s_{1/2} = \mathcal{F}_{1/2}^{-1}(\ell^2_s(\mathbb{Z}))$ for
$s \in \mathbb{R}$ (`Definition 3.1`), parameterized by its
sequence of twisted Fourier coefficients $(\langle \psi_k, f \rangle)_{k \in \mathbb{Z}} \in
\ell^2_s(\mathbb{Z})$. -/
@[ext]
structure TwistedSobolevSpace (s : ℝ) where
  /-- The twisted Fourier coefficient sequence $(\langle \psi_k, f \rangle)_{k \in \mathbb{Z}} \in
  \ell^2_s(\mathbb{Z})$. -/
  fourierCoeff : WeightedL2Seq s

namespace TwistedSobolevSpace

noncomputable instance instAddCommGroup (s : ℝ) : AddCommGroup (TwistedSobolevSpace s) where
  add f g := ⟨f.fourierCoeff + g.fourierCoeff⟩
  add_assoc f g h := by ext1; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add f := by ext1; exact zero_add _
  add_zero f := by ext1; exact add_zero _
  nsmul n f := ⟨n • f.fourierCoeff⟩
  nsmul_zero f := by ext1; exact zero_nsmul _
  nsmul_succ n f := by ext1; exact succ_nsmul _ _
  neg f := ⟨-f.fourierCoeff⟩
  zsmul n f := ⟨n • f.fourierCoeff⟩
  zsmul_zero' f := by ext1; exact zero_zsmul _
  zsmul_succ' n f := by ext1; exact SubNegMonoid.zsmul_succ' n f.fourierCoeff
  zsmul_neg' n f := by ext1; exact SubNegMonoid.zsmul_neg' n f.fourierCoeff
  neg_add_cancel f := by ext1; exact neg_add_cancel _
  add_comm f g := by ext1; exact add_comm _ _

noncomputable instance instModule (s : ℝ) : Module ℂ (TwistedSobolevSpace s) where
  smul c f := ⟨c • f.fourierCoeff⟩
  one_smul f := by ext1; exact one_smul _ _
  mul_smul c₁ c₂ f := by ext1; exact mul_smul _ _ _
  smul_zero c := by ext1; exact smul_zero _
  smul_add c f g := by ext1; exact smul_add _ _ _
  add_smul c₁ c₂ f := by ext1; exact add_smul _ _ _
  zero_smul f := by ext1; exact zero_smul _ _

noncomputable instance instNorm (s : ℝ) : Norm (TwistedSobolevSpace s) where
  norm f := ‖f.fourierCoeff‖

theorem normedCore (s : ℝ) :
    NormedSpace.Core ℂ (TwistedSobolevSpace s) where
  norm_nonneg f := norm_nonneg f.fourierCoeff
  norm_smul c f := norm_smul c f.fourierCoeff
  norm_triangle f g := norm_add_le f.fourierCoeff g.fourierCoeff
  norm_eq_zero_iff f := by
    change ‖f.fourierCoeff‖ = 0 ↔ f = 0
    rw [norm_eq_zero]
    exact ⟨fun h ↦ TwistedSobolevSpace.ext h, fun h ↦ congrArg fourierCoeff h⟩

noncomputable instance instNormedAddCommGroup (s : ℝ) :
    NormedAddCommGroup (TwistedSobolevSpace s) :=
  NormedAddCommGroup.ofCore (normedCore s)

noncomputable instance instNormedSpace (s : ℝ) :
    NormedSpace ℂ (TwistedSobolevSpace s) :=
  NormedSpace.ofCore (normedCore s)

noncomputable instance instInnerProductSpace (s : ℝ) :
    InnerProductSpace ℂ (TwistedSobolevSpace s) :=
  InnerProductSpace.ofNorm ℂ fun f g ↦ by
    change ‖f.fourierCoeff + g.fourierCoeff‖ * ‖f.fourierCoeff + g.fourierCoeff‖ +
      ‖f.fourierCoeff - g.fourierCoeff‖ * ‖f.fourierCoeff - g.fourierCoeff‖ =
      2 * (‖f.fourierCoeff‖ * ‖f.fourierCoeff‖ + ‖g.fourierCoeff‖ * ‖g.fourierCoeff‖)
    simpa only [sq] using parallelogram_law_with_norm ℂ f.fourierCoeff g.fourierCoeff

end TwistedSobolevSpace

/-- The unitary twisted Fourier coefficient isomorphism
$\mathcal{F}_{1/2} : H^s_{1/2} \simeq_{\mathrm{li}} \ell^2_s(\mathbb{Z})$
(`Proposition 3.2`). -/
noncomputable def twistedScaleFourierMap (s : ℝ) :
    TwistedSobolevSpace s ≃ₗᵢ[ℂ] WeightedL2Seq s where
  toFun := TwistedSobolevSpace.fourierCoeff
  invFun a := ⟨a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp]
theorem twistedScaleFourierMap_apply (s : ℝ) (f : TwistedSobolevSpace s) :
    twistedScaleFourierMap s f = f.fourierCoeff := by
  simp [twistedScaleFourierMap]

@[simp]
theorem twistedScaleFourierMap_symm_apply (s : ℝ) (a : WeightedL2Seq s) :
    (twistedScaleFourierMap s).symm a = ⟨a⟩ :=
  (twistedScaleFourierMap s).symm_apply_apply ⟨a⟩

/-- Completeness of $H^s_{1/2}$, inherited from $\ell^2_s(\mathbb{Z})$ via the unitary
isomorphism $\mathcal{F}_{1/2}$ (`Proposition 3.2`). -/
noncomputable instance instCompleteSpaceTwistedSobolevSpace (s : ℝ) :
    CompleteSpace (TwistedSobolevSpace s) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hfc : CauchySeq (fun n ↦ (f n).fourierCoeff) := by
      rw [Metric.cauchySeq_iff] at hf ⊢
      intro ε hε
      rcases hf ε hε with ⟨N, hN⟩
      exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
    rcases cauchySeq_tendsto_of_complete hfc with ⟨a, ha⟩
    refine ⟨⟨a⟩, ?_⟩
    rw [Metric.tendsto_nhds] at ha ⊢
    intro ε hε
    exact ha ε hε

/-- Explicit norm-squared formula on $H^s_{1/2}$ (`Definition 3.1`):
$\|f\|_{H^s_{1/2}}^2 = \sum_{k \in \mathbb{Z}} (1 + |k + \tfrac{1}{2}|^2)^s
|\langle \psi_k, f \rangle|^2$. -/
theorem twistedSobolevSpace_norm_sq (s : ℝ) (f : TwistedSobolevSpace s) :
    ‖f‖ ^ 2 = ∑' k : ℤ, (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖f.fourierCoeff k‖ ^ 2 := by
  calc ‖f‖ ^ 2 = ‖twistedScaleFourierMap s f‖ ^ 2 := by rw [(twistedScaleFourierMap s).norm_map]
    _ = ∑' k : ℤ, (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖(twistedScaleFourierMap s f) k‖ ^ 2 :=
        weightedL2Seq_norm_sq s (twistedScaleFourierMap s f)
    _ = ∑' k : ℤ, (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖f.fourierCoeff k‖ ^ 2 := by
        rw [twistedScaleFourierMap_apply]

/-- Explicit inner product formula on $H^s_{1/2}$:
$\langle f, g \rangle_{H^s_{1/2}} = \sum_{k \in \mathbb{Z}} (1 + (k + \tfrac{1}{2})^2)^s
\overline{\langle \psi_k, f \rangle} \langle \psi_k, g \rangle$. -/
theorem twistedSobolevSpace_inner_tsum (s : ℝ) (f g : TwistedSobolevSpace s) :
    ⟪f, g⟫_ℂ = ∑' k : ℤ, (((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) *
      (starRingEnd ℂ (f.fourierCoeff k) * g.fourierCoeff k) := by
  have h := ((twistedScaleFourierMap s).inner_map_map f g).symm
  rw [h, twistedScaleFourierMap_apply, twistedScaleFourierMap_apply, weightedL2Seq_inner_tsum]

/-- The $k$-th twisted Fourier mode $\psi_k$ viewed as an element of $H^s_{1/2}$. -/
noncomputable def twistedSobolevMode (s : ℝ) (k : ℤ) : TwistedSobolevSpace s :=
  ⟨SequenceSpace.WeightedLp.single 2 k 1⟩

@[simp]
theorem twistedSobolevMode_fourierCoeff (s : ℝ) (k j : ℤ) :
    (twistedSobolevMode s k).fourierCoeff j = if j = k then 1 else 0 := by
  simp [twistedSobolevMode, SequenceSpace.WeightedLp.single_apply, Pi.single_apply]

/-- For $s \ge 0$, every $f \in H^s_{1/2}$ embeds canonically and continuously into
$H_{1/2} \subset L^2([0,1], dx)$ with twisted Fourier coefficients `f.fourierCoeff`. -/
noncomputable def twistedSobolevSpaceToTwistedHilbert {s : ℝ} (hs : 0 ≤ s) :
    TwistedSobolevSpace s →L[ℂ] TwistedHilbertSpace :=
  (twistedFourierMap.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((weightedL2SeqToL2 0).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((seqEmbed hs).comp (twistedScaleFourierMap s).toContinuousLinearEquiv.toContinuousLinearMap))

theorem twistedFourierMap_toTwistedHilbert {s : ℝ} (hs : 0 ≤ s)
    (f : TwistedSobolevSpace s) (k : ℤ) :
    twistedFourierMap (twistedSobolevSpaceToTwistedHilbert hs f) k = f.fourierCoeff k := by
  simp [twistedSobolevSpaceToTwistedHilbert]

/-- At $s = 0$, $H^0_{1/2}$ is unitarily isomorphic to $H_{1/2} = L^2([0,1], dx)$. -/
noncomputable def twistedSobolevZeroEquiv :
    TwistedSobolevSpace 0 ≃ₗᵢ[ℂ] TwistedHilbertSpace :=
  (twistedScaleFourierMap 0).trans ((weightedL2SeqToL2 0).trans twistedFourierMap.symm)

@[simp]
theorem twistedSobolevZeroEquiv_apply (f : TwistedSobolevSpace 0) :
    twistedSobolevZeroEquiv f = twistedSobolevSpaceToTwistedHilbert le_rfl f := by
  apply twistedFourierMap.injective
  ext k
  simp [twistedSobolevZeroEquiv, twistedSobolevSpaceToTwistedHilbert]

/-! ### 4. Scale Embeddings and Compactness ($H^{s+1}_{1/2} \hookrightarrow H^s_{1/2}$) -/

/-- Canonical continuous scale embedding $H^t_{1/2} \hookrightarrow H^s_{1/2}$ for $s \le t$. -/
noncomputable def twistedScaleEmbed {s t : ℝ} (hst : s ≤ t) :
    TwistedSobolevSpace t →L[ℂ] TwistedSobolevSpace s :=
  ((twistedScaleFourierMap s).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((seqEmbed hst).comp
      (twistedScaleFourierMap t).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem twistedScaleEmbed_apply {s t : ℝ} (hst : s ≤ t)
    (f : TwistedSobolevSpace t) (k : ℤ) :
    (twistedScaleEmbed hst f).fourierCoeff k = f.fourierCoeff k := by
  simp [twistedScaleEmbed]

theorem twistedScaleEmbed_injective {s t : ℝ} (hst : s ≤ t) :
    Function.Injective (twistedScaleEmbed hst) := by
  intro f g hfg
  ext k
  simpa using congrArg (fun x : TwistedSobolevSpace s ↦ x.fourierCoeff k) hfg

/-- The adjacent scale embedding $J : H^{s+1}_{1/2} \hookrightarrow H^s_{1/2}$. -/
noncomputable def twistedScaleEmbedSucc (s : ℝ) :
    TwistedSobolevSpace (s + 1) →L[ℂ] TwistedSobolevSpace s :=
  twistedScaleEmbed (by linarith)

@[simp]
theorem twistedScaleEmbedSucc_apply (s : ℝ) (f : TwistedSobolevSpace (s + 1)) (k : ℤ) :
    (twistedScaleEmbedSucc s f).fourierCoeff k = f.fourierCoeff k :=
  twistedScaleEmbed_apply _ f k

theorem twistedScaleEmbedSucc_eq (s : ℝ) :
    twistedScaleEmbedSucc s = twistedScaleEmbed (by linarith : s ≤ s + 1) := by
  ext f k
  simp

/-- **Proposition 3.3**: For every $s \in \mathbb{R}$, the
canonical embedding $H^{s+1}_{1/2} \hookrightarrow H^s_{1/2}$ is compact. -/
theorem isCompactOperator_twistedScaleEmbedSucc (s : ℝ) :
    IsCompactOperator (twistedScaleEmbedSucc s) := by
  have h1 : IsCompactOperator
      ((seqEmbedSucc s).comp
        (twistedScaleFourierMap (s + 1)).toContinuousLinearEquiv.toContinuousLinearMap) :=
    (isCompactOperator_seqEmbedSucc s).comp_clm _
  exact h1.clm_comp
    ((twistedScaleFourierMap s).symm.toContinuousLinearEquiv.toContinuousLinearMap)

end

end Papers.arxiv_2601_10753
