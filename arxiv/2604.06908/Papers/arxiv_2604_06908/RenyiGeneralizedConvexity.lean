module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Roy, Atin Gayen, Aditi Kar
   Gangopadhyay, Sugata Gangopadhyay, "Quantum Relative-alpha-Entropies: A Structural and
   Geometric Perspective", arXiv:2604.06908 (v1), https://arxiv.org/abs/2604.06908. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06908.Defs
public import Papers.arxiv_2604_06908.Basic
public import Papers.arxiv_2604_06908.GeneralizedConvexity
public import PaperLib.InformationTheory.QuantumEntropy.RenyiDivergence

import Mathlib.Analysis.MeanInequalities

/-!
# Generalized Joint Convexity of Petz–Rényi and Sandwiched Rényi Divergences

This module formalizes Corollary 10 and Remark 7 of
`arXiv:2604.06908v1` (`Quantum_relative_alpha_enropy.tex`,
lines 1001–1048), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_06908.IsGeneralizedConvex.petzRenyiDivReal_genConvexComb_le`,
  `Papers.arxiv_2604_06908.IsGeneralizedConvex.le_petzRenyiDivReal_genConvexComb`,
  `Papers.arxiv_2604_06908.IsGeneralizedConvex.petzRenyiDiv_genConvexComb_le`,
  `Papers.arxiv_2604_06908.IsGeneralizedConvex.le_petzRenyiDiv_genConvexComb`.
- `Papers.arxiv_2604_06908.IsGeneralizedConvex.sandwichedRenyiDivReal_genConvexComb_le`,
  `Papers.arxiv_2604_06908.IsGeneralizedConvex.le_sandwichedRenyiDivReal_genConvexComb`,
  `Papers.arxiv_2604_06908.IsGeneralizedConvex.sandwichedRenyiDiv_genConvexComb_le`,
  `Papers.arxiv_2604_06908.IsGeneralizedConvex.le_sandwichedRenyiDiv_genConvexComb`.
- `Papers.arxiv_2604_06908.exists_le_petzRenyiDiv_genConvexComb_counterexample`,
  `Papers.arxiv_2604_06908.exists_le_sandwichedRenyiDiv_genConvexComb_counterexample`.

## Source correspondence

`Quantum_relative_alpha_enropy.tex` (Section III.C,
lines 1001–1048):
- Corollary 10 (`\label{RenyiGenConvex}`, lines 1001–1009):
  `IsGeneralizedConvex.petzRenyiDivReal_genConvexComb_le`,
  `IsGeneralizedConvex.le_petzRenyiDivReal_genConvexComb`,
  `IsGeneralizedConvex.petzRenyiDiv_genConvexComb_le`,
  `IsGeneralizedConvex.le_petzRenyiDiv_genConvexComb`,
  `exists_le_petzRenyiDiv_genConvexComb_counterexample`.
- Remark 7 (lines 1043–1048):
  `IsGeneralizedConvex.sandwichedRenyiDivReal_genConvexComb_le`,
  `IsGeneralizedConvex.le_sandwichedRenyiDivReal_genConvexComb`,
  `IsGeneralizedConvex.sandwichedRenyiDiv_genConvexComb_le`,
  `IsGeneralizedConvex.le_sandwichedRenyiDiv_genConvexComb`,
  `exists_le_sandwichedRenyiDiv_genConvexComb_counterexample`.

## Formalization Notes

1. Proof display of Corollary 10 (line 1037): the final normalization terms print
   `Tr(ρ^α σ^{1 - α})` and `Tr(τ^α ω^{1 - α})` instead of `Tr(ρ^t σ^{1 - t})` and
   `Tr(τ^t ω^{1 - t})`; the statement on line 1006 carries the true `t` and `1 - t` exponents.
2. Reversed Corollary 10 and Remark 7 (lines 1008, 1045) for `α ∈ (0, 1)`: under the `+∞` support
   convention for `petzRenyiDiv` and `sandwichedRenyiDiv`, when `supp ρ ⊈ supp τ` (`¬ker τ ≤ ker ρ`)
   and `t ∈ (0, 1)`, the left-hand side can be `⊤` while the combined right-hand side is finite
   (`0`), falsifying the reversed inequality unless `ker τ ≤ ker ρ` and `ker ω ≤ ker σ` hold
   (`exists_le_petzRenyiDiv_genConvexComb_counterexample`,
   `exists_le_sandwichedRenyiDiv_genConvexComb_counterexample`).
-/

public section

namespace Papers.arxiv_2604_06908

open Matrix
open scoped MatrixOrder ComplexOrder

section RenyiGenConvex

private lemma sum_rpow_mul_rpow_le {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, u i ^ t * v i ^ (1 - t) ≤ (∑ i, u i) ^ t * (∑ i, v i) ^ (1 - t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [Real.rpow_zero, Real.rpow_one]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp [Real.rpow_zero, Real.rpow_one]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let p : ℝ := t⁻¹
  let q : ℝ := (1 - t)⁻¹
  have hp : 1 < p := by dsimp [p]; rw [← one_div]; exact (one_lt_div ht0).mpr ht1
  have hpq : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp, by simp [p, q]⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun i _ ↦ Real.rpow_nonneg (hu i) t) (fun i _ ↦ Real.rpow_nonneg (hv i) (1 - t))
  have hfp : ∑ i, (u i ^ t) ^ p = ∑ i, u i := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Real.rpow_mul (hu i), mul_inv_cancel₀ ht0.ne', Real.rpow_one]
  have hgq : ∑ i, (v i ^ (1 - t)) ^ q = ∑ i, v i := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Real.rpow_mul (hv i), mul_inv_cancel₀ h1t.ne', Real.rpow_one]
  simpa only [show 1 / p = t by simp [p], show 1 / q = 1 - t by simp [q], hfp, hgq] using hhold

private lemma rpow_comb_mul_rpow_comb {a b c d t u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hca : c = 0 → a = 0) (hdb : d = 0 → b = 0)
    (hu : u ≠ 0) :
    (a ^ t * b ^ (1 - t)) ^ u * (c ^ t * d ^ (1 - t)) ^ v =
      (a ^ u * c ^ v) ^ t * (b ^ u * d ^ v) ^ (1 - t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rcases hc.eq_or_lt with hc0 | hcp
  · rw [← hc0, hca hc0.symm]; simp [Real.zero_rpow ht0.ne', Real.zero_rpow hu]
  rcases hd.eq_or_lt with hd0 | hdp
  · rw [← hd0, hdb hd0.symm]; simp [Real.zero_rpow h1t.ne', Real.zero_rpow hu]
  rcases ha.eq_or_lt with ha0 | hap
  · rw [← ha0]; simp [Real.zero_rpow ht0.ne', Real.zero_rpow hu]
  rcases hb.eq_or_lt with hb0 | hbp
  · rw [← hb0]; simp [Real.zero_rpow h1t.ne', Real.zero_rpow hu]
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hap t).le (Real.rpow_pos_of_pos hbp (1 - t)).le,
    Real.mul_rpow (Real.rpow_pos_of_pos hcp t).le (Real.rpow_pos_of_pos hdp (1 - t)).le,
    Real.mul_rpow (Real.rpow_nonneg hap.le u) (Real.rpow_nonneg hcp.le v),
    Real.mul_rpow (Real.rpow_nonneg hbp.le u) (Real.rpow_nonneg hdp.le v)]
  simp only [← Real.rpow_mul hap.le, ← Real.rpow_mul hbp.le, ← Real.rpow_mul hcp.le,
    ← Real.rpow_mul hdp.le, mul_comm t u, mul_comm (1 - t) u, mul_comm t v, mul_comm (1 - t) v]
  ring

private lemma log_holder_le {T L R t : ℝ} (hT : 0 < T) (hL : 0 < L) (hR : 0 < R)
    (hle : T ≤ L ^ t * R ^ (1 - t)) :
    Real.log T ≤ t * Real.log L + (1 - t) * Real.log R := by
  have h1 := Real.log_le_log hT hle
  rwa [Real.log_mul (Real.rpow_pos_of_pos hL t).ne' (Real.rpow_pos_of_pos hR (1 - t)).ne',
    Real.log_rpow hL, Real.log_rpow hR] at h1

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma petzRenyiDivReal_genConvexComb_diff {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    ∃ D ≤ (0 : ℝ),
      petzRenyiDivReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) -
        (t * petzRenyiDivReal α ρ τ + (1 - t) * petzRenyiDivReal α σ ω +
          α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
          Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace)) =
        1 / (α - 1) * D := by
  have hc₁ := h𝒜.re_trace_rpow_mul_rpow_pos hρ hσ ht
  have hc₂ := h𝒜.re_trace_rpow_mul_rpow_pos hτ hω ht
  have hX_psd := h𝒜.posSemidef_rpow_mul_rpow hρ hσ ht
  have hY_psd := h𝒜.posSemidef_rpow_mul_rpow hτ hω ht
  obtain ⟨b, p, q, r, s, hp, hq, hr, hs⟩ :=
    h𝒜.exists_joint_isSpectralDecomp_four hρ hσ hτ hω
  have hX_spec := hp.rpow_mul_rpow hq t (1 - t)
  have hY_spec := hr.rpow_mul_rpow hs t (1 - t)
  have hρτ_spec := hp.rpow_mul_rpow hr α (1 - α)
  have hσω_spec := hq.rpow_mul_rpow hs α (1 - α)
  have hker_pr := (ker_le_iff_eigenval_zero_of_isSpectralDecomp hp hr).mp hker₁
  have hker_qs := (ker_le_iff_eigenval_zero_of_isSpectralDecomp hq hs).mp hker₂
  have hpos_pair : ∀ {A B : Matrix n n 𝕜} {u v : n → ℝ},
      IsSpectralDecomp A u b → IsSpectralDecomp B v b →
      0 < RCLike.re A.trace → (∀ i, v i = 0 → u i = 0) →
      0 < RCLike.re (A ^ α * B ^ (1 - α)).trace := fun {A B u v} hu hv hAtr hkuv ↦ by
    have hsum_pos : 0 < ∑ i, u i := by rwa [hu.re_trace_eq_sum] at hAtr
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < u i₀ := by
      by_contra! hall
      have h0 : ∑ i, u i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hu.nonneg i)
      linarith
    have hvi₀ : 0 < v i₀ := (hv.nonneg i₀).lt_of_ne' fun h0 ↦ hi₀.ne' (hkuv i₀ h0)
    have hsp := hu.rpow_mul_rpow hv α (1 - α)
    rw [hsp.re_trace_eq_sum]
    exact Finset.sum_pos' (fun i _ ↦ hsp.nonneg i) ⟨i₀, Finset.mem_univ i₀,
      mul_pos (Real.rpow_pos_of_pos hi₀ α) (Real.rpow_pos_of_pos hvi₀ (1 - α))⟩
  have hL_pos := hpos_pair hp hr (by simp [(h𝒜.isDensityMatrix hρ).re_trace]) hker_pr
  have hR_pos := hpos_pair hq hs (by simp [(h𝒜.isDensityMatrix hσ).re_trace]) hker_qs
  have hM_ker : ∀ i, (r i ^ t * s i ^ (1 - t)) = 0 → (p i ^ t * q i ^ (1 - t)) = 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [Real.rpow_zero, Real.rpow_one, one_mul] using hker_qs
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa [Real.rpow_zero, Real.rpow_one, mul_one] using hker_pr
    intro i hi
    rcases mul_eq_zero.mp hi with hr0 | hs0
    · rw [hker_pr i ((Real.rpow_eq_zero (hr.nonneg i) ht0.ne').mp hr0),
        Real.zero_rpow ht0.ne', zero_mul]
    · rw [hker_qs i ((Real.rpow_eq_zero (hs.nonneg i) (sub_pos.mpr ht1).ne').mp hs0),
        Real.zero_rpow (sub_pos.mpr ht1).ne', mul_zero]
  have hT_pos := hpos_pair hX_spec hY_spec hc₁ hM_ker
  have hhold : RCLike.re ((ρ ^ t * σ ^ (1 - t)) ^ α * (τ ^ t * ω ^ (1 - t)) ^ (1 - α)).trace ≤
      (RCLike.re (ρ ^ α * τ ^ (1 - α)).trace) ^ t *
        (RCLike.re (σ ^ α * ω ^ (1 - α)).trace) ^ (1 - t) := by
    rw [(hX_spec.rpow_mul_rpow hY_spec α (1 - α)).re_trace_eq_sum,
      hρτ_spec.re_trace_eq_sum, hσω_spec.re_trace_eq_sum,
      Finset.sum_congr rfl fun i _ ↦ rpow_comb_mul_rpow_comb (hp.nonneg i) (hq.nonneg i)
        (hr.nonneg i) (hs.nonneg i) ht (hker_pr i) (hker_qs i) hα.ne']
    exact sum_rpow_mul_rpow_le (fun i ↦ hρτ_spec.nonneg i) (fun i ↦ hσω_spec.nonneg i) ht
  have hD_eq : petzRenyiDivReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) =
      1 / (α - 1) * Real.log
        (RCLike.re ((ρ ^ t * σ ^ (1 - t)) ^ α * (τ ^ t * ω ^ (1 - t)) ^ (1 - α)).trace) +
        α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
        Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) := by
    rw [petzRenyiDivReal_def, genConvexComb_def, genConvexComb_def,
      hX_psd.smul_rpow (inv_pos.mpr hc₁).le α, hY_psd.smul_rpow (inv_pos.mpr hc₂).le (1 - α),
      smul_mul_smul_comm, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    have ha1 := Real.rpow_pos_of_pos (inv_pos.mpr hc₁) α
    have hb1 := Real.rpow_pos_of_pos (inv_pos.mpr hc₂) (1 - α)
    rw [Real.log_mul (mul_pos ha1 hb1).ne' hT_pos.ne', Real.log_mul ha1.ne' hb1.ne',
      Real.log_rpow (inv_pos.mpr hc₁), Real.log_rpow (inv_pos.mpr hc₂),
      Real.log_inv, Real.log_inv]
    field_simp [sub_ne_zero.mpr hα1.symm, sub_ne_zero.mpr hα1]; ring
  refine ⟨_, sub_nonpos.mpr (log_holder_le hT_pos hL_pos hR_pos hhold), ?_⟩
  rw [hD_eq, petzRenyiDivReal_def, petzRenyiDivReal_def]; ring

/-- Generalized joint convexity of `petzRenyiDivReal` for `α > 1`. -/
theorem IsGeneralizedConvex.petzRenyiDivReal_genConvexComb_le {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 1 < α)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    petzRenyiDivReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
      t * petzRenyiDivReal α ρ τ + (1 - t) * petzRenyiDivReal α σ ω +
        α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
        Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) := by
  obtain ⟨D, hD, heq⟩ := petzRenyiDivReal_genConvexComb_diff h𝒜 hρ hσ hτ hω
    ht (zero_lt_one.trans hα) hα.ne' hker₁ hker₂
  linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (sub_pos.mpr hα).le) hD]

/-- Reversed generalized joint convexity inequality for `petzRenyiDivReal` when `α ∈ (0, 1)`. -/
theorem IsGeneralizedConvex.le_petzRenyiDivReal_genConvexComb {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    t * petzRenyiDivReal α ρ τ + (1 - t) * petzRenyiDivReal α σ ω +
        α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
        Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) ≤
      petzRenyiDivReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) := by
  obtain ⟨D, hD, heq⟩ := petzRenyiDivReal_genConvexComb_diff h𝒜 hρ hσ hτ hω
    ht hα.1 hα.2.ne hker₁ hker₂
  linarith [mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_neg.mpr hα.2).le) hD]

/-- Extended-real generalized joint convexity of `petzRenyiDiv` for `α > 1`. -/
theorem IsGeneralizedConvex.petzRenyiDiv_genConvexComb_le {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 1 < α) :
    petzRenyiDiv α (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
      (t : EReal) * petzRenyiDiv α ρ τ +
        ((1 - t : ℝ) : EReal) * petzRenyiDiv α σ ω +
        ((α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
          Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) : ℝ) : EReal) := by
  have hmul_ne_bot : ∀ {r : ℝ} {d : EReal}, 0 ≤ r → d ≠ ⊥ → (r : EReal) * d ≠ ⊥ :=
    fun {r d} hr hd ↦ (EReal.mul_ne_bot (r : EReal) d).mpr
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hd,
        Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr hr)⟩
  by_cases hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · by_cases hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin
    · rw [petzRenyiDiv_of_ker_le (h𝒜.ker_genConvexComb_le_genConvexComb hρ hσ hτ hω ht hker₁ hker₂),
        petzRenyiDiv_of_ker_le hker₁, petzRenyiDiv_of_ker_le hker₂]
      exact_mod_cast
        show petzRenyiDivReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
          t * petzRenyiDivReal α ρ τ + (1 - t) * petzRenyiDivReal α σ ω +
            (α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
              Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace)) by
          linarith [h𝒜.petzRenyiDivReal_genConvexComb_le hρ hσ hτ hω ht hα hker₁ hker₂]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have htr1 : ∀ {A B : Matrix n n 𝕜}, A ∈ 𝒜 → B ∈ 𝒜 →
            RCLike.re (A ^ (1 : ℝ) * B ^ (0 : ℝ)).trace = 1 := fun hA hB ↦ by
          rw [CFC.rpow_one _ (h𝒜.isDensityMatrix hA).posSemidef.nonneg,
            CFC.rpow_zero _ (h𝒜.isDensityMatrix hB).posSemidef.nonneg, mul_one,
            (h𝒜.isDensityMatrix hA).re_trace]
        rw [genConvexComb_one (h𝒜.isDensityMatrix hρ) (h𝒜.isDensityMatrix hσ).posSemidef,
          genConvexComb_one (h𝒜.isDensityMatrix hτ) (h𝒜.isDensityMatrix hω).posSemidef,
          sub_self, htr1 hρ hσ, htr1 hτ hω]
        simp
      · rw [show ((1 - t : ℝ) : EReal) * petzRenyiDiv α σ ω = ⊤ by
            rw [petzRenyiDiv_of_not_ker_le hker₂,
              EReal.mul_top_of_pos (by exact_mod_cast sub_pos.mpr ht1)],
          EReal.add_top_of_ne_bot (hmul_ne_bot ht.1 (petzRenyiDiv_ne_bot α ρ τ)),
          EReal.top_add_coe]
        exact le_top
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have htr0 : ∀ {A B : Matrix n n 𝕜}, A ∈ 𝒜 → B ∈ 𝒜 →
          RCLike.re (A ^ (0 : ℝ) * B ^ (1 : ℝ)).trace = 1 := fun hA hB ↦ by
        rw [CFC.rpow_zero _ (h𝒜.isDensityMatrix hA).posSemidef.nonneg, one_mul,
          CFC.rpow_one _ (h𝒜.isDensityMatrix hB).posSemidef.nonneg,
          (h𝒜.isDensityMatrix hB).re_trace]
      rw [genConvexComb_zero (h𝒜.isDensityMatrix hρ).posSemidef (h𝒜.isDensityMatrix hσ),
        genConvexComb_zero (h𝒜.isDensityMatrix hτ).posSemidef (h𝒜.isDensityMatrix hω),
        sub_zero, htr0 hρ hσ, htr0 hτ hω]
      simp
    · rw [show (t : EReal) * petzRenyiDiv α ρ τ = ⊤ by
          rw [petzRenyiDiv_of_not_ker_le hker₁, EReal.mul_top_of_pos (by exact_mod_cast ht0)],
        EReal.top_add_of_ne_bot (hmul_ne_bot (sub_nonneg.mpr ht.2) (petzRenyiDiv_ne_bot α σ ω)),
        EReal.top_add_coe]
      exact le_top

/-- Extended-real reversed generalized joint convexity of `petzRenyiDiv` for `α ∈ (0, 1)`. -/
theorem IsGeneralizedConvex.le_petzRenyiDiv_genConvexComb {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    (t : EReal) * petzRenyiDiv α ρ τ +
        ((1 - t : ℝ) : EReal) * petzRenyiDiv α σ ω +
        ((α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
          Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) : ℝ) : EReal) ≤
      petzRenyiDiv α (genConvexComb t ρ σ) (genConvexComb t τ ω) := by
  rw [petzRenyiDiv_of_ker_le (h𝒜.ker_genConvexComb_le_genConvexComb hρ hσ hτ hω ht hker₁ hker₂),
    petzRenyiDiv_of_ker_le hker₁, petzRenyiDiv_of_ker_le hker₂,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [h𝒜.le_petzRenyiDivReal_genConvexComb hρ hσ hτ hω ht hα hker₁ hker₂]

private lemma sandwichedRenyiDivReal_eq_petz_of_mem {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {A B : Matrix n n 𝕜} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜)
    {α : ℝ} (hα : 0 < α) :
    sandwichedRenyiDivReal α A B = petzRenyiDivReal α A B :=
  (h𝒜.isDensityMatrix hA).posSemidef.sandwichedRenyiDivReal_eq_petzRenyiDivReal_of_commute
    (h𝒜.isDensityMatrix hB).posSemidef (h𝒜.pairwise_commute hA hB) hα

private lemma sandwichedRenyiDiv_eq_petz_of_mem {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {A B : Matrix n n 𝕜} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜)
    {α : ℝ} (hα : 0 < α) :
    sandwichedRenyiDiv α A B = petzRenyiDiv α A B :=
  (h𝒜.isDensityMatrix hA).posSemidef.sandwichedRenyiDiv_eq_petzRenyiDiv_of_commute
    (h𝒜.isDensityMatrix hB).posSemidef (h𝒜.pairwise_commute hA hB) hα

/-- Generalized joint convexity of `sandwichedRenyiDivReal` for `α > 1` on a generalized convex
set. -/
theorem IsGeneralizedConvex.sandwichedRenyiDivReal_genConvexComb_le {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 1 < α)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    sandwichedRenyiDivReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
      t * sandwichedRenyiDivReal α ρ τ + (1 - t) * sandwichedRenyiDivReal α σ ω +
        α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
        Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) := by
  have hα0 := zero_lt_one.trans hα
  rw [sandwichedRenyiDivReal_eq_petz_of_mem h𝒜 (h𝒜.genConvexComb_mem hρ hσ ht)
      (h𝒜.genConvexComb_mem hτ hω ht) hα0, sandwichedRenyiDivReal_eq_petz_of_mem h𝒜 hρ hτ hα0,
    sandwichedRenyiDivReal_eq_petz_of_mem h𝒜 hσ hω hα0]
  exact h𝒜.petzRenyiDivReal_genConvexComb_le hρ hσ hτ hω ht hα hker₁ hker₂

/-- Reversed generalized joint convexity of `sandwichedRenyiDivReal` for `α ∈ (0, 1)` on a
generalized convex set. -/
theorem IsGeneralizedConvex.le_sandwichedRenyiDivReal_genConvexComb {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    t * sandwichedRenyiDivReal α ρ τ + (1 - t) * sandwichedRenyiDivReal α σ ω +
        α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
        Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) ≤
      sandwichedRenyiDivReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) := by
  rw [sandwichedRenyiDivReal_eq_petz_of_mem h𝒜 (h𝒜.genConvexComb_mem hρ hσ ht)
      (h𝒜.genConvexComb_mem hτ hω ht) hα.1, sandwichedRenyiDivReal_eq_petz_of_mem h𝒜 hρ hτ hα.1,
    sandwichedRenyiDivReal_eq_petz_of_mem h𝒜 hσ hω hα.1]
  exact h𝒜.le_petzRenyiDivReal_genConvexComb hρ hσ hτ hω ht hα hker₁ hker₂

/-- Extended-real generalized joint convexity of `sandwichedRenyiDiv` for `α > 1`. -/
theorem IsGeneralizedConvex.sandwichedRenyiDiv_genConvexComb_le {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 1 < α) :
    sandwichedRenyiDiv α (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
      (t : EReal) * sandwichedRenyiDiv α ρ τ +
        ((1 - t : ℝ) : EReal) * sandwichedRenyiDiv α σ ω +
        ((α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
          Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) : ℝ) : EReal) := by
  have hα0 := zero_lt_one.trans hα
  rw [sandwichedRenyiDiv_eq_petz_of_mem h𝒜 (h𝒜.genConvexComb_mem hρ hσ ht)
      (h𝒜.genConvexComb_mem hτ hω ht) hα0, sandwichedRenyiDiv_eq_petz_of_mem h𝒜 hρ hτ hα0,
    sandwichedRenyiDiv_eq_petz_of_mem h𝒜 hσ hω hα0]
  exact h𝒜.petzRenyiDiv_genConvexComb_le hρ hσ hτ hω ht hα

/-- Extended-real reversed generalized joint convexity of `sandwichedRenyiDiv` for
`α ∈ (0, 1)`. -/
theorem IsGeneralizedConvex.le_sandwichedRenyiDiv_genConvexComb {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    (t : EReal) * sandwichedRenyiDiv α ρ τ +
        ((1 - t : ℝ) : EReal) * sandwichedRenyiDiv α σ ω +
        ((α / (1 - α) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
          Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) : ℝ) : EReal) ≤
      sandwichedRenyiDiv α (genConvexComb t ρ σ) (genConvexComb t τ ω) := by
  rw [sandwichedRenyiDiv_eq_petz_of_mem h𝒜 (h𝒜.genConvexComb_mem hρ hσ ht)
      (h𝒜.genConvexComb_mem hτ hω ht) hα.1, sandwichedRenyiDiv_eq_petz_of_mem h𝒜 hρ hτ hα.1,
    sandwichedRenyiDiv_eq_petz_of_mem h𝒜 hσ hω hα.1]
  exact h𝒜.le_petzRenyiDiv_genConvexComb hρ hσ hτ hω ht hα hker₁ hker₂

/-- Counterexample showing that for `α ∈ (0, 1)` (at `α = 2⁻¹`), the reversed generalized joint
convexity inequality for `petzRenyiDiv` fails in `EReal` when `ker τ ≤ ker ρ` fails. -/
theorem exists_le_petzRenyiDiv_genConvexComb_counterexample :
    ∃ (𝒜 : Set (Matrix (Fin 2) (Fin 2) ℂ))
      (ρ σ τ ω : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧ IsGeneralizedConvex 𝒜 ∧
      ρ ∈ 𝒜 ∧ σ ∈ 𝒜 ∧ τ ∈ 𝒜 ∧ ω ∈ 𝒜 ∧
      ¬LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      ¬((t : EReal) * petzRenyiDiv (2⁻¹) ρ τ +
          ((1 - t : ℝ) : EReal) * petzRenyiDiv (2⁻¹) σ ω +
          (((2⁻¹ : ℝ) / (1 - 2⁻¹) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
            Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) : ℝ) : EReal) ≤
        petzRenyiDiv (2⁻¹) (genConvexComb t ρ σ) (genConvexComb t τ ω)) := by
  let e₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
  let u : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let 𝒜 : Set (Matrix (Fin 2) (Fin 2) ℂ) := {e₀, u}
  have h𝒜 : IsGeneralizedConvex 𝒜 := isGeneralizedConvex_pure_maximallyMixed_pair
  have he₀_eq : e₀ = diagonal fun i : Fin 2 ↦ RCLike.ofReal (![1, 0] i) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e₀]
  have hu_eq : u = diagonal fun i : Fin 2 ↦ RCLike.ofReal (![2⁻¹, 2⁻¹] i) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, Complex.real_smul]
  have he₀_nn : ∀ i : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hu_nn : ∀ i : Fin 2, 0 ≤ (![2⁻¹, 2⁻¹] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hm₁ : genConvexComb (2⁻¹) u e₀ = e₀ := by
    have hc : 0 < (2⁻¹ : ℝ) ^ (2⁻¹ : ℝ) := by positivity
    rw [genConvexComb_def, he₀_eq, hu_eq, rpow_diagonal_ofReal hu_nn (2⁻¹ : ℝ),
      rpow_diagonal_ofReal he₀_nn (1 - 2⁻¹ : ℝ), diagonal_mul_diagonal, trace_diagonal]
    simp only [← RCLike.ofReal_mul, ← RCLike.ofReal_sum, RCLike.ofReal_re, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.one_rpow,
      Real.zero_rpow (by norm_num : (1 - 2⁻¹ : ℝ) ≠ 0), mul_one, mul_zero, add_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, hc.ne', Real.zero_rpow (by norm_num : (1 - 2⁻¹ : ℝ) ≠ 0)]
  have hm₂ : genConvexComb (2⁻¹) e₀ u = e₀ := by
    have hc : 0 < (2⁻¹ : ℝ) ^ (1 - 2⁻¹ : ℝ) := by positivity
    rw [genConvexComb_def, he₀_eq, hu_eq, rpow_diagonal_ofReal he₀_nn (2⁻¹ : ℝ),
      rpow_diagonal_ofReal hu_nn (1 - 2⁻¹ : ℝ), diagonal_mul_diagonal, trace_diagonal]
    simp only [← RCLike.ofReal_mul, ← RCLike.ofReal_sum, RCLike.ofReal_re, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.one_rpow,
      Real.zero_rpow (by norm_num : (2⁻¹ : ℝ) ≠ 0), one_mul, zero_mul, add_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, hc.ne', Real.zero_rpow (by norm_num : (2⁻¹ : ℝ) ≠ 0)]
  have hnot : ¬LinearMap.ker e₀.mulVecLin ≤ LinearMap.ker u.mulVecLin := by
    intro hle
    have hv : (![0, 1] : Fin 2 → ℂ) ∈ LinearMap.ker e₀.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; ext i; fin_cases i <;> simp [e₀, mulVec_diagonal]
    have huv := congrFun (LinearMap.mem_ker.mp (hle hv)) 1
    simp [u, Complex.real_smul] at huv
  refine ⟨𝒜, u, e₀, e₀, u, 2⁻¹, ⟨by norm_num, by norm_num⟩, h𝒜, Or.inr rfl, Or.inl rfl,
    Or.inl rfl, Or.inr rfl, hnot, ?_⟩
  rw [hm₁, hm₂, petzRenyiDiv_of_not_ker_le hnot,
    EReal.mul_top_of_pos (by norm_num : (0 : EReal) < (2⁻¹ : ℝ))]
  have hne : (((1 - 2⁻¹ : ℝ) : EReal) * petzRenyiDiv (2⁻¹) e₀ u) ≠ ⊥ :=
    (EReal.mul_ne_bot ((1 - 2⁻¹ : ℝ) : EReal) _).mpr
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (petzRenyiDiv_ne_bot (2⁻¹) e₀ u),
        Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr (by norm_num))⟩
  rw [EReal.top_add_of_ne_bot hne, EReal.top_add_coe,
    (h𝒜.isDensityMatrix (Or.inl rfl)).petzRenyiDiv_self (2⁻¹)]
  simp

/-- Counterexample showing that for `α ∈ (0, 1)` (at `α = 2⁻¹`), the reversed generalized joint
convexity inequality for `sandwichedRenyiDiv` fails in `EReal` when `ker τ ≤ ker ρ` fails. -/
theorem exists_le_sandwichedRenyiDiv_genConvexComb_counterexample :
    ∃ (𝒜 : Set (Matrix (Fin 2) (Fin 2) ℂ))
      (ρ σ τ ω : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧ IsGeneralizedConvex 𝒜 ∧
      ρ ∈ 𝒜 ∧ σ ∈ 𝒜 ∧ τ ∈ 𝒜 ∧ ω ∈ 𝒜 ∧
      ¬LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      ¬((t : EReal) * sandwichedRenyiDiv (2⁻¹) ρ τ +
          ((1 - t : ℝ) : EReal) * sandwichedRenyiDiv (2⁻¹) σ ω +
          (((2⁻¹ : ℝ) / (1 - 2⁻¹) * Real.log (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace) +
            Real.log (RCLike.re (τ ^ t * ω ^ (1 - t)).trace) : ℝ) : EReal) ≤
        sandwichedRenyiDiv (2⁻¹) (genConvexComb t ρ σ) (genConvexComb t τ ω)) := by
  obtain ⟨𝒜, ρ, σ, τ, ω, t, ht, h𝒜, hρ, hσ, hτ, hω, hnot, hbad⟩ :=
    exists_le_petzRenyiDiv_genConvexComb_counterexample
  have hα0 : (0 : ℝ) < 2⁻¹ := by norm_num
  refine ⟨𝒜, ρ, σ, τ, ω, t, ht, h𝒜, hρ, hσ, hτ, hω, hnot, ?_⟩
  rwa [sandwichedRenyiDiv_eq_petz_of_mem h𝒜 hρ hτ hα0,
    sandwichedRenyiDiv_eq_petz_of_mem h𝒜 hσ hω hα0,
    sandwichedRenyiDiv_eq_petz_of_mem h𝒜 (h𝒜.genConvexComb_mem hρ hσ ht)
      (h𝒜.genConvexComb_mem hτ hω ht) hα0]

end RenyiGenConvex

end Papers.arxiv_2604_06908
