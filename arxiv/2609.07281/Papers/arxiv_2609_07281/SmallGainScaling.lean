module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.SmallGainLimitsXY

import Mathlib.Topology.Instances.Matrix

/-!
# Small-Gain Limit for $P_J(\gamma)$ and $\gamma^{-1} P(\gamma) \to P_0 \ge 0$

This module completes Lemma 5 (Appendix B, `\eqref{eqmLp}`) and establishes the nonzero
small-$\gamma$ limit of $\gamma^{-1} P(\gamma)$ for Xie–Zhou (`arXiv:2609.07281v1`):

1. **Rationality and zero-order bounds**: `exists_tendsto_of_isRationalFunctionOn_of_bounded` and
   `exists_tendsto_inv_mul_of_isRationalFunctionOn_of_tendsto_zero` for real rational functions.
2. **Lemma 5, `\eqref{eqmLp}`**: `tendsto_smallGain_jordanNestedP`, proving
   $\lim_{\gamma \downarrow 0} \gamma^{-1} \mathscr{L}(\gamma)^{-1} P_J(\gamma)
   \mathscr{L}(\gamma)^{-1} = \Phi$.
3. **Small-$\gamma$ scaling limit of $P(\gamma)$**:
   `exists_posSemidef_ne_zero_tendsto_nestedP_div_nhdsGT_zero`, proving
   $\lim_{\gamma \downarrow 0} \gamma^{-1} P(\gamma) = P_0 \ge 0$ with $P_0 \neq 0$.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Appendix B, Lemma 5, `\label{eqmLp}` (lines 1160–1196): `tendsto_smallGain_jordanNestedP`.
- Appendix B, Proof of Item 5 (line 1230):
  `exists_posSemidef_ne_zero_tendsto_nestedP_div_nhdsGT_zero`.

## Formalization notes

None.
-/

public section

open Filter Polynomial Set
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Rational-Function Limit Helpers Near $\gamma = 0^+$ -/
section RationalHelpers

private lemma rational_pow_mul_eventuallyEq {f : ℝ → ℝ} {k l : ℕ} {p₁ q₁ : Polynomial ℝ}
    (hle : k ≤ l) (hfac : ∀ γ ∈ Set.Ioi (0 : ℝ), f γ = (γ ^ k * p₁.eval γ) / (γ ^ l * q₁.eval γ)) :
    (fun γ : ℝ ↦ γ ^ (l - k) * f γ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun γ : ℝ ↦ p₁.eval γ / q₁.eval γ := by
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  rw [hfac γ hγ, show γ ^ l = γ ^ (l - k) * γ ^ k by rw [← pow_add, Nat.sub_add_cancel hle],
    mul_div_assoc', mul_assoc, mul_div_mul_left _ _ (pow_ne_zero (l - k) hγ.ne'),
    mul_div_mul_left _ _ (pow_ne_zero k hγ.ne')]

private lemma exists_tendsto_of_isRationalFunctionOn_factor {f : ℝ → ℝ}
    (hf : IsRationalFunctionOn f (Set.Ioi 0)) {m : ℕ}
    (hm : ∀ (k l : ℕ) (p₁ q₁ : Polynomial ℝ), p₁.eval 0 ≠ 0 → q₁.eval 0 ≠ 0 →
      (∀ γ ∈ Set.Ioi (0 : ℝ), f γ = (γ ^ k * p₁.eval γ) / (γ ^ l * q₁.eval γ)) →
      Tendsto (fun γ : ℝ ↦ p₁.eval γ / q₁.eval γ) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (p₁.eval 0 / q₁.eval 0)) → l + m ≤ k) :
    ∃ L : ℝ, Tendsto (fun γ : ℝ ↦ (γ⁻¹) ^ m * f γ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
  obtain ⟨p, q, hq_ne, hfq⟩ := isRationalFunctionOn_iff.mp hf
  by_cases hp : p = 0
  · exact ⟨0, tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      rw [hfq γ hγ, hp, Polynomial.eval_zero, zero_div, mul_zero])⟩
  · have hq0 : q ≠ 0 := fun h ↦ hq_ne 1 zero_lt_one (by simp [h])
    set k := p.rootMultiplicity 0; set l := q.rootMultiplicity 0
    obtain ⟨p₁, hp_eq, hp₁⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
    obtain ⟨q₁, hq_eq, hq₁⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 0
    simp only [Polynomial.C_0, sub_zero] at hp_eq hq_eq hp₁ hq₁
    have hp₁0 : p₁.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact Polynomial.X_dvd_iff.not.mp hp₁
    have hq₁0 : q₁.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact Polynomial.X_dvd_iff.not.mp hq₁
    have hfac : ∀ γ ∈ Set.Ioi (0 : ℝ), f γ = (γ ^ k * p₁.eval γ) / (γ ^ l * q₁.eval γ) :=
      fun γ hγ ↦ by rw [hfq γ hγ, hp_eq, hq_eq]; simp [k, l]
    have hdiv : Tendsto (fun γ : ℝ ↦ p₁.eval γ / q₁.eval γ) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (p₁.eval 0 / q₁.eval 0)) :=
      ((p₁.continuous.tendsto 0).div (q₁.continuous.tendsto 0) hq₁0).mono_left nhdsWithin_le_nhds
    have hlk := hm k l p₁ q₁ hp₁0 hq₁0 hfac hdiv
    refine ⟨(0 : ℝ) ^ (k - (l + m)) * (p₁.eval 0 / q₁.eval 0),
      ((((continuous_pow (k - (l + m))).tendsto 0).mono_left nhdsWithin_le_nhds).mul hdiv).congr'
        ?_⟩
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγne : γ ≠ 0 := hγ.ne'
    rw [hfac γ hγ]
    rw [show γ ^ k = γ ^ m * (γ ^ l * γ ^ (k - (l + m))) by
      rw [← pow_add, ← pow_add, show m + (l + (k - (l + m))) = k by omega]]
    rw [show (γ⁻¹) ^ m * (γ ^ m * (γ ^ l * γ ^ (k - (l + m))) * p₁.eval γ / (γ ^ l * q₁.eval γ)) =
        ((γ⁻¹ * γ) ^ m * (γ ^ l * (γ ^ (k - (l + m)) * p₁.eval γ))) /
          (γ ^ l * q₁.eval γ) by ring]
    rw [inv_mul_cancel₀ hγne, one_pow, one_mul, mul_div_mul_left _ _ (pow_ne_zero l hγne),
      mul_div_assoc]

private lemma exists_tendsto_of_isRationalFunctionOn_of_bounded {f : ℝ → ℝ}
    (hf : IsRationalFunctionOn f (Set.Ioi 0))
    (hbdd : ∃ C : ℝ, ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0), |f γ| ≤ C) :
    ∃ L : ℝ, Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
  simpa using exists_tendsto_of_isRationalFunctionOn_factor hf (m := 0)
    fun k l p₁ q₁ hp₁ hq₁ hfac hdiv ↦ by
      by_contra hkl; push Not at hkl; obtain ⟨C, hC⟩ := hbdd
      have h0 : Tendsto (fun γ : ℝ ↦ γ ^ (l - k) * f γ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        squeeze_zero_norm' (a := fun γ : ℝ ↦ γ ^ (l - k) * max C 0)
          (by filter_upwards [self_mem_nhdsWithin, hC] with γ hγ hCγ
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hγ _)]
              exact mul_le_mul_of_nonneg_left (hCγ.trans (le_max_left C 0)) (pow_pos hγ _).le)
          (by have hpow : Tendsto (fun γ : ℝ ↦ γ ^ (l - k) * max C 0)
                  (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) ^ (l - k) * max C 0)) :=
                (((continuous_pow (l - k)).tendsto 0).mono_left nhdsWithin_le_nhds).mul_const _
              rwa [zero_pow (Nat.sub_pos_of_lt (by omega : k < l)).ne', zero_mul] at hpow)
      exact div_ne_zero hp₁ hq₁
        (tendsto_nhds_unique hdiv (h0.congr' (rational_pow_mul_eventuallyEq hkl.le hfac)))

private lemma exists_tendsto_inv_mul_of_isRationalFunctionOn_of_tendsto_zero {f : ℝ → ℝ}
    (hf : IsRationalFunctionOn f (Set.Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun γ : ℝ ↦ γ⁻¹ * f γ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
  simpa using exists_tendsto_of_isRationalFunctionOn_factor hf (m := 1)
    fun k l p₁ q₁ hp₁ hq₁ hfac hdiv ↦ by
      by_contra hle; push Not at hle
      have hz : Tendsto (fun γ : ℝ ↦ γ ^ (l - k) * f γ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa [mul_zero] using
          (((continuous_pow (l - k)).tendsto 0).mono_left nhdsWithin_le_nhds).mul h0
      exact div_ne_zero hp₁ hq₁
        (tendsto_nhds_unique hdiv (hz.congr' (rational_pow_mul_eventuallyEq (by omega) hfac)))

end RationalHelpers

/-! ### 2. Small-$\gamma$ Limits for $P_J(\gamma)$ and $\gamma^{-1} P(\gamma)$ -/
section SmallGainP

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ}

private lemma isRationalFunctionOn_jordanNestedP_re_im (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) (u v : JordanTotalIdx R.p₀ R.q R.p) :
    IsRationalFunctionOn (fun γ ↦ (jordanNestedP R γ u v).re) (Set.Ioi 0) ∧
      IsRationalFunctionOn (fun γ ↦ (jordanNestedP R γ u v).im) (Set.Ioi 0) := by
  have hrat := isRationalMatrixOn_nestedP hAB
  have hexp : ∀ γ : ℝ, jordanNestedP R γ u v =
      ∑ a : n, ∑ b : n, (star (R.Tfwd a u) * R.Tfwd b v) * ((nestedP A B γ a b : ℝ) : ℂ) := by
    intro γ; rw [jordanNestedP_def]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.coe_algebraMap, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [show (fun γ ↦ (jordanNestedP R γ u v).re) =
        fun γ ↦ ∑ a : n, ∑ b : n, (star (R.Tfwd a u) * R.Tfwd b v).re * nestedP A B γ a b by
      ext γ; rw [hexp γ]; simp only [Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]]
    exact isRationalFunctionOn_finset_sum Finset.univ fun a _ ↦
      isRationalFunctionOn_finset_sum Finset.univ fun b _ ↦ (hrat a b).const_mul _
  · rw [show (fun γ ↦ (jordanNestedP R γ u v).im) =
        fun γ ↦ ∑ a : n, ∑ b : n, (star (R.Tfwd a u) * R.Tfwd b v).im * nestedP A B γ a b by
      ext γ; rw [hexp γ]; simp only [Complex.im_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]]
    exact isRationalFunctionOn_finset_sum Finset.univ fun a _ ↦
      isRationalFunctionOn_finset_sum Finset.univ fun b _ ↦ (hrat a b).const_mul _

private lemma isRationalFunctionOn_jordanScaledP_re_im (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) (u v : JordanTotalIdx R.p₀ R.q R.p) :
    IsRationalFunctionOn (fun γ ↦ (jordanScaledP R γ u v).re) (Set.Ioi 0) ∧
      IsRationalFunctionOn (fun γ ↦ (jordanScaledP R γ u v).im) (Set.Ioi 0) := by
  let diagR : JordanTotalIdx R.p₀ R.q R.p → ℝ → ℝ := fun x γ ↦
    match x with | Sum.inl _ => 1 | Sum.inr ⟨i, a⟩ => (γ ^ (R.p i a.1 - 1 - (a.2 : ℕ)))⁻¹
  have hdiag_rat : ∀ x, IsRationalFunctionOn (diagR x) (Set.Ioi 0) := by
    rintro (_ | ⟨i, a⟩)
    · exact isRationalFunctionOn_const 1 _
    · have hpow : IsRationalFunctionOn (fun γ : ℝ ↦ γ ^ (R.p i a.1 - 1 - (a.2 : ℕ)))
          (Set.Ioi 0) := by
        simpa using isRationalFunctionOn_eval (X ^ (R.p i a.1 - 1 - (a.2 : ℕ))) (Set.Ioi 0)
      exact hpow.inv fun γ hγ ↦ pow_ne_zero _ (Set.mem_Ioi.mp hγ).ne'
  have hdiag_eq : ∀ {γ : ℝ} (x y : JordanTotalIdx R.p₀ R.q R.p), 0 < γ →
      (jordanScaleScr R.p₀ R.q R.p γ)⁻¹ x y = if x = y then (diagR x γ : ℂ) else 0 := by
    intro γ x y hγ; rw [inv_jordanScaleScr_eq_fromBlocks R.q R.p hγ]
    rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
    · by_cases hab : a = b <;> simp [hab, diagR]
    · simp
    · simp
    · by_cases hij : i = j
      · subst hij; rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply_eq,
          inv_imagJordanScale R.q R.p i hγ]
        by_cases hab : a = b <;> simp [hab, diagR]
      · have hne : (Sum.inr ⟨i, a⟩ : JordanTotalIdx R.p₀ R.q R.p) ≠ Sum.inr ⟨j, b⟩ :=
          fun h ↦ hij (congrArg Sigma.fst (Sum.inr.inj h))
        simp [Matrix.blockDiagonal'_apply, hij, hne]
  have hscale_eq : ∀ γ ∈ Set.Ioi (0 : ℝ), jordanScaledP R γ u v =
      ((γ⁻¹ * diagR u γ * diagR v γ : ℝ) : ℂ) * jordanNestedP R γ u v := by
    intro γ hγ; rw [jordanScaledP_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Finset.sum_eq_single v]
    · rw [Matrix.mul_apply, Finset.sum_eq_single u]
      · rw [hdiag_eq u u hγ, hdiag_eq v v hγ]; simp; ring
      · intro x _ hxu; rw [hdiag_eq u x hγ, ite_eq_right_iff.mpr (fun h ↦ (hxu h.symm).elim),
          zero_mul]
      · exact fun hc ↦ (hc (Finset.mem_univ u)).elim
    · intro x _ hxv; rw [hdiag_eq x v hγ, ite_eq_right_iff.mpr (fun h ↦ (hxv h).elim), mul_zero]
    · exact fun hc ↦ (hc (Finset.mem_univ v)).elim
  have hfactor : IsRationalFunctionOn (fun γ ↦ γ⁻¹ * diagR u γ * diagR v γ) (Set.Ioi 0) :=
    (((isRationalFunctionOn_id _).inv fun _ hγ ↦ (Set.mem_Ioi.mp hγ).ne').mul (hdiag_rat u)).mul
      (hdiag_rat v)
  obtain ⟨hre, him⟩ := isRationalFunctionOn_jordanNestedP_re_im R hAB u v
  refine ⟨(hfactor.mul hre).congr fun γ hγ ↦ ?_, (hfactor.mul him).congr fun γ hγ ↦ ?_⟩
  · rw [hscale_eq γ hγ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · rw [hscale_eq γ hγ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- **Lemma 5, `\eqref{eqmLp}`**: small-$\gamma$ convergence
$\lim_{\gamma \downarrow 0} \gamma^{-1} \mathscr{L}(\gamma)^{-1} P_J(\gamma)
\mathscr{L}(\gamma)^{-1} = \Phi$. -/
theorem tendsto_smallGain_jordanNestedP (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) :
    Tendsto (jordanScaledP R) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (jordanSmallPhi R)) := by
  have hX_lim := tendsto_smallGain_jordanNestedX R hAB
  have hY_lim := tendsto_smallGain_jordanNestedY R hAB
  have hP_inr_lim : ∀ i : Fin R.s, Tendsto
      (fun γ ↦ (jordanScaledP R γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (smallThetaImag R i - smallXiImag R i)) := by
    intro i
    have hYi : Tendsto (fun γ ↦ (jordanScaledY R γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩)
        (fun b ↦ Sum.inr ⟨i, b⟩)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (smallThetaImag R i)) := by
      convert tendsto_submatrix hY_lim (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩)
      ext a b; simp [jordanSmallTheta_def]
    have hXi : Tendsto (fun γ ↦ (jordanScaledX R γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩)
        (fun b ↦ Sum.inr ⟨i, b⟩)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (smallXiImag R i)) := by
      convert tendsto_submatrix hX_lim (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩)
      ext a b; simp [jordanSmallXi_def]
    refine (hYi.sub hXi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ; ext a b
    rw [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      jordanScaledP_def, jordanScaledY_def, jordanScaledX_def, jordanNestedP_eq_sub,
      inv_jordanScaleScr_eq_fromBlocks R.q R.p hγ, inv_jordanScaleCal_eq_fromBlocks R.q R.p hγ]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← mul_sub, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add, Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hP00_zero : Tendsto (fun γ ↦ (jordanNestedP R γ).submatrix Sum.inl Sum.inl)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hev : (fun γ ↦ (jordanScaledY R γ).submatrix Sum.inl Sum.inl -
        (jordanScaledX R γ).submatrix Sum.inl Sum.inl) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun γ ↦ (jordanNestedP R γ).submatrix Sum.inl Sum.inl := by
      filter_upwards [self_mem_nhdsWithin] with γ hγ; ext a b
      have hsq : (γ⁻¹ : ℂ) * (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc,
          Real.mul_self_sqrt hγ.le, inv_mul_cancel₀ hγ.ne', Complex.ofReal_one]
      rw [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
        jordanScaledY_def, jordanScaledX_def, jordanNestedP_eq_sub,
        inv_jordanScaleCal_eq_fromBlocks R.q R.p hγ]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply,
        mul_ite, ite_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.sub_apply]
      calc _ = ((γ⁻¹ : ℂ) * (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ)) *
              (jordanNestedY R γ (Sum.inl a) (Sum.inl b) -
                jordanNestedX R γ (Sum.inl a) (Sum.inl b)) := by ring
        _ = _ := by rw [hsq, one_mul]
    simpa [jordanSmallTheta_inl_eq R] using
      ((tendsto_submatrix hY_lim Sum.inl Sum.inl).sub
        (tendsto_submatrix hX_lim Sum.inl Sum.inl)).congr' hev
  have hdiag_bdd : ∀ u : JordanTotalIdx R.p₀ R.q R.p,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0), (jordanScaledP R γ u u).re ≤ C := by
    intro u
    have hdu : ∃ d : ℝ, Tendsto (fun γ ↦ (jordanScaledP R γ u u).re)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 d) := by
      rcases u with a | ⟨i, a⟩
      · have h0 : Tendsto (fun γ ↦ (jordanNestedP R γ (Sum.inl a) (Sum.inl a)).re)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
          simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp
            ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP00_zero a)) a)
        obtain ⟨Lr, hLr⟩ := exists_tendsto_inv_mul_of_isRationalFunctionOn_of_tendsto_zero
          (isRationalFunctionOn_jordanNestedP_re_im R hAB (Sum.inl a) (Sum.inl a)).1 h0
        refine ⟨Lr, hLr.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with γ hγ
        have heq : jordanScaledP R γ (Sum.inl a) (Sum.inl a) =
            (γ⁻¹ : ℂ) * jordanNestedP R γ (Sum.inl a) (Sum.inl a) := by
          rw [jordanScaledP_def, inv_jordanScaleScr_eq_fromBlocks R.q R.p hγ]
          simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        rw [heq, Complex.mul_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      · exact ⟨((smallThetaImag R i - smallXiImag R i) a a).re,
          (Complex.continuous_re.tendsto _).comp
            ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hP_inr_lim i) a)) a)⟩
    obtain ⟨d, hd⟩ := hdu; refine ⟨max (d + 1) 0, le_max_right _ _, ?_⟩
    filter_upwards [hd.eventually (isOpen_Iio.mem_nhds (lt_add_one d))] with γ hγ
    exact hγ.le.trans (le_max_left _ _)
  have hex_lim : ∃ L : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ,
      Tendsto (jordanScaledP R) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
    have hentry : ∀ u v, ∃ z : ℂ,
        Tendsto (fun γ ↦ jordanScaledP R γ u v) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 z) := by
      intro u v; obtain ⟨Cu, hCu_nn, hCu⟩ := hdiag_bdd u; obtain ⟨Cv, hCv_nn, hCv⟩ := hdiag_bdd v
      obtain ⟨hre, him⟩ := isRationalFunctionOn_jordanScaledP_re_im R hAB u v
      have hnorm_bdd : ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0),
          ‖jordanScaledP R γ u v‖ ≤ Real.sqrt (Cu * Cv) := by
        filter_upwards [self_mem_nhdsWithin, hCu, hCv] with γ hγ hγu hγv
        have hpd := posDef_jordanScaledP R hAB hγ
        have hpos_v : 0 ≤ (jordanScaledP R γ v v).re := by
          have hv := hpd.posSemidef.re_dotProduct_nonneg (Pi.single v 1)
          rwa [show star (Pi.single v (1 : ℂ)) ⬝ᵥ (jordanScaledP R γ *ᵥ Pi.single v (1 : ℂ)) =
            jordanScaledP R γ v v by simp [dotProduct, Matrix.mulVec, Pi.single_apply]] at hv
        exact Real.le_sqrt_of_sq_le
          ((norm_sq_le_of_posDef hpd u v).trans (mul_le_mul hγu hγv hpos_v hCu_nn))
      obtain ⟨Lr, hLr⟩ := exists_tendsto_of_isRationalFunctionOn_of_bounded hre
        ⟨Real.sqrt (Cu * Cv), by
          filter_upwards [hnorm_bdd] with γ hγ; exact (Complex.abs_re_le_norm _).trans hγ⟩
      obtain ⟨Li, hLi⟩ := exists_tendsto_of_isRationalFunctionOn_of_bounded him
        ⟨Real.sqrt (Cu * Cv), by
          filter_upwards [hnorm_bdd] with γ hγ; exact (Complex.abs_im_le_norm _).trans hγ⟩
      refine ⟨(Lr : ℂ) + (Li : ℂ) * Complex.I, ?_⟩
      rw [← (funext fun t ↦ Complex.re_add_im (jordanScaledP R t u v) :
        (fun t ↦ ((jordanScaledP R t u v).re : ℂ) + ((jordanScaledP R t u v).im : ℂ) * Complex.I) =
          fun t ↦ jordanScaledP R t u v)]
      exact ((Complex.continuous_ofReal.tendsto Lr).comp hLr).add
        (((Complex.continuous_ofReal.tendsto Li).comp hLi).mul_const Complex.I)
    choose L hL using hentry
    exact ⟨Matrix.of L, tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ hL u v⟩
  obtain ⟨L, hL⟩ := hex_lim
  let J₀_lim : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    Matrix.fromBlocks R.J₀ 0 0 (Matrix.blockDiagonal' fun i ↦ R.lam i • 1)
  let B_J : Matrix (JordanTotalIdx R.p₀ R.q R.p) m ℂ := R.Tinv * B.map (algebraMap ℝ ℂ)
  have hJt_lim : Tendsto (fun γ : ℝ ↦ Matrix.fromBlocks R.J₀ 0 0
      (Matrix.blockDiagonal' fun i ↦ R.lam i • 1 + (γ : ℂ) • jordanNilpotentBlock R.q R.p i))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 J₀_lim) := by
    have hcont : Continuous (fun γ : ℝ ↦ Matrix.fromBlocks R.J₀ 0 0
        (Matrix.blockDiagonal' fun i ↦ R.lam i • 1 + (γ : ℂ) • jordanNilpotentBlock R.q R.p i)) :=
      continuous_const.matrix_fromBlocks continuous_const continuous_const
        ((continuous_pi fun i ↦ continuous_const.add
          (Complex.continuous_ofReal.smul continuous_const)).matrix_blockDiagonal')
    simpa [J₀_lim] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlhs_lim : Tendsto (fun γ : ℝ ↦
      let Jt := Matrix.fromBlocks R.J₀ 0 0
        (Matrix.blockDiagonal' fun i ↦ R.lam i • 1 + (γ : ℂ) • jordanNilpotentBlock R.q R.p i)
      Jtᴴ * jordanScaledP R γ + jordanScaledP R γ * Jt -
        (γ : ℂ) • (jordanScaledP R γ * (jordanScaleScr R.p₀ R.q R.p γ * B_J) *
          (jordanScaleScr R.p₀ R.q R.p γ * B_J)ᴴ * jordanScaledP R γ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (J₀_limᴴ * L + L * J₀_lim)) := by
    have hLB := tendsto_matrix_mul (tendsto_jordanScaleScr_nhdsGT_zero (p₀ := R.p₀) R.q R.p)
      (tendsto_const_nhds (x := B_J))
    have hq := tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_matrix_mul hL hLB) (tendsto_matrix_conjTranspose hLB)) hL
    have hγ0 : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_matrix_mul (tendsto_matrix_conjTranspose hJt_lim) hL).add
      (tendsto_matrix_mul hL hJt_lim)).sub (hγ0.smul hq)
  have hS := tendsto_sqrt_smul_jordanScaleCal_mul_inv_jordanScaleScr_nhdsGT_zero
    (p₀ := R.p₀) R.q R.p
  have hrhs_lim := (tendsto_matrix_mul
    (tendsto_matrix_mul (tendsto_matrix_conjTranspose hS) (hX_lim.add hY_lim)) hS).neg
  have hlim_eq : J₀_limᴴ * L + L * J₀_lim =
      Matrix.fromBlocks (-(((2 : ℝ) : ℂ) • smallXiHurwitz R)) 0 0 0 := by
    have heq := tendsto_nhds_unique hlhs_lim
      (hrhs_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with γ hγ
                           exact (jordanScaledP_riccati_scaled R hAB hγ).symm))
    rw [heq, jordanHurwitzProj_def, jordanSmallXi_def, jordanSmallTheta_def]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.fromBlocks_neg, neg_zero]
    congr 1; ext a b; simp; ring
  have hL_herm : L.IsHermitian := tendsto_nhds_unique (tendsto_matrix_conjTranspose hL)
    (hL.congr' (by filter_upwards [self_mem_nhdsWithin] with γ hγ
                   exact (posDef_jordanScaledP R hAB hγ).isHermitian.eq.symm))
  have hJ₀_lim_ct : J₀_limᴴ =
      Matrix.fromBlocks R.J₀ᴴ 0 0 (Matrix.blockDiagonal' fun i ↦ (R.lam i • 1)ᴴ) := by
    simp [J₀_lim, Matrix.fromBlocks_conjTranspose, Matrix.blockDiagonal'_conjTranspose]
  have h0j_zero : ∀ j : Fin R.s, L.submatrix Sum.inl (fun c ↦ Sum.inr ⟨j, c⟩) = 0 := fun j ↦ by
    have hblk := congrArg (fun M ↦ M.submatrix Sum.inl (fun c ↦ Sum.inr ⟨j, c⟩)) hlim_eq
    rw [hJ₀_lim_ct, submatrix_fromBlocks_mul_add_mul_fromBlocks_inl_inr] at hblk
    exact eq_zero_of_mul_add_mul_eq_zero_of_disjoint_spectrum (disjoint_spectrum_J₀_ct_imag R j)
      (hblk.trans (by ext r c; simp))
  have hL_eq : L = jordanSmallPhi R := by
    ext (a | ⟨i, a⟩) (b | ⟨j, b⟩)
    · have hblk := congrArg (fun M ↦ M.submatrix Sum.inl Sum.inl) hlim_eq
      rw [hJ₀_lim_ct, submatrix_fromBlocks_mul_add_mul_fromBlocks_inl_inl] at hblk
      have huniq := (existsUnique_conjTranspose_mul_add_mul_eq R.spectrum_J₀
        (((2 : ℝ) : ℂ) • smallXiHurwitz R)).unique
        (hblk.trans (by ext r c; simp)) (smallPhiHurwitz_spec R)
      simpa [jordanSmallPhi_def] using congrFun (congrFun huniq a) b
    · simpa [jordanSmallPhi_def] using congrFun (congrFun (h0j_zero j) a) b
    · have hct := congrFun (congrFun hL_herm.eq (Sum.inr ⟨i, a⟩)) (Sum.inl b)
      have hval : L (Sum.inl b) (Sum.inr ⟨i, a⟩) = 0 := by
        simpa using congrFun (congrFun (h0j_zero i) b) a
      simpa [jordanSmallPhi_def, hval] using hct.symm
    · by_cases hij : i = j
      · subst hij
        have heq := tendsto_nhds_unique
          (tendsto_submatrix hL (fun c ↦ Sum.inr ⟨i, c⟩) (fun d ↦ Sum.inr ⟨i, d⟩)) (hP_inr_lim i)
        simpa [jordanSmallPhi_def] using congrFun (congrFun heq a) b
      · have hblk := congrArg (fun M ↦
            M.submatrix (fun c ↦ Sum.inr ⟨i, c⟩) (fun d ↦ Sum.inr ⟨j, d⟩)) hlim_eq
        rw [hJ₀_lim_ct, submatrix_fromBlocks_mul_add_mul_fromBlocks_inr_inr] at hblk
        have hzero := eq_zero_of_mul_add_mul_eq_zero_of_disjoint_spectrum
          (disjoint_spectrum_conj_imag_diff R hij) (hblk.trans (by ext r c; simp))
        simpa [jordanSmallPhi_def, Matrix.blockDiagonal'_apply, hij] using
          congrFun (congrFun hzero a) b
  rwa [hL_eq] at hL

/-- **Small-$\gamma$ nonzero positive-semidefinite limit of $\gamma^{-1} P(\gamma)$**
(Appendix B, Proof of Item 5, line 1230): there exists a nonzero positive-semidefinite real matrix
$P_0$ such that $\lim_{\gamma \downarrow 0} \gamma^{-1} P(\gamma) = P_0$. -/
theorem exists_posSemidef_ne_zero_tendsto_nestedP_div_nhdsGT_zero
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B) :
    ∃ P₀ : Matrix n n ℝ, P₀.PosSemidef ∧ P₀ ≠ 0 ∧
      Tendsto (fun γ : ℝ ↦ γ⁻¹ • nestedP A B γ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 P₀) := by
  let R : ClosedLHPJordanReduction A B := hAB.jordanReduction
  let L₀ : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    jordanScaleScrZero R.p₀ R.q R.p
  let P₀_ℂ : Matrix n n ℂ := R.Tinvᴴ * (L₀ * jordanSmallPhi R * L₀) * R.Tinv
  have hC_lim : Tendsto (fun γ : ℝ ↦ (γ⁻¹ • nestedP A B γ).map (algebraMap ℝ ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 P₀_ℂ) := by
    have hL := tendsto_jordanScaleScr_nhdsGT_zero (p₀ := R.p₀) R.q R.p
    have h4 := tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_const_nhds (x := R.Tinvᴴ))
        (tendsto_matrix_mul (tendsto_matrix_mul hL (tendsto_smallGain_jordanNestedP R hAB)) hL))
      (tendsto_const_nhds (x := R.Tinv))
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hLs_inv := jordanScaleScr_mul_inv (p₀ := R.p₀) R.q R.p hγ
    have hLs_inv' := posDef_inv_mul (posDef_jordanScaleScr (p₀ := R.p₀) R.q R.p hγ)
    rw [jordanScaledP_def, jordanNestedP_def, map_ofReal_smul, Complex.ofReal_inv]
    simp only [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    have hmid : jordanScaleScr R.p₀ R.q R.p γ *
        ((jordanScaleScr R.p₀ R.q R.p γ)⁻¹ *
          (R.Tfwdᴴ * (nestedP A B γ).map (algebraMap ℝ ℂ) * R.Tfwd) *
          (jordanScaleScr R.p₀ R.q R.p γ)⁻¹) * jordanScaleScr R.p₀ R.q R.p γ =
        R.Tfwdᴴ * (nestedP A B γ).map (algebraMap ℝ ℂ) * R.Tfwd := by
      calc _ = (jordanScaleScr R.p₀ R.q R.p γ * (jordanScaleScr R.p₀ R.q R.p γ)⁻¹) *
              (R.Tfwdᴴ * (nestedP A B γ).map (algebraMap ℝ ℂ) * R.Tfwd) *
              ((jordanScaleScr R.p₀ R.q R.p γ)⁻¹ * jordanScaleScr R.p₀ R.q R.p γ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLs_inv, hLs_inv', Matrix.one_mul, Matrix.mul_one]
    rw [hmid]
    calc R.Tinvᴴ * (R.Tfwdᴴ * (nestedP A B γ).map (algebraMap ℝ ℂ) * R.Tfwd) * R.Tinv
        = (R.Tinvᴴ * R.Tfwdᴴ) * (nestedP A B γ).map (algebraMap ℝ ℂ) * (R.Tfwd * R.Tinv) := by
          simp only [Matrix.mul_assoc]
      _ = (nestedP A B γ).map (algebraMap ℝ ℂ) := by
          rw [jordan_Tinv_ct_mul_Tfwd_ct, R.Tfwd_mul_Tinv, Matrix.one_mul, Matrix.mul_one]
  let P₀ : Matrix n n ℝ := Matrix.of fun i j ↦ (P₀_ℂ i j).re
  have hR_lim : Tendsto (fun γ : ℝ ↦ γ⁻¹ • nestedP A B γ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 P₀) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact ((Complex.continuous_re.tendsto (P₀_ℂ i j)).comp
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC_lim i)) j)).congr fun γ ↦ by
        simp [Matrix.map_apply, Matrix.smul_apply]
  have hP₀_map : P₀.map (algebraMap ℝ ℂ) = P₀_ℂ := by
    ext i j
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (P₀_ℂ i j).im) :=
      ((Complex.continuous_im.tendsto (P₀_ℂ i j)).comp
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC_lim i)) j)).congr fun γ ↦ by
          simp [Matrix.map_apply, Matrix.smul_apply]
    apply Complex.ext
    · simp [P₀]
    · simpa [P₀] using (tendsto_nhds_unique h0 tendsto_const_nhds).symm
  have hP₀_psd : P₀.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v ↦ ?_⟩
    · have h1 : Tendsto (fun γ : ℝ ↦ γ⁻¹ • nestedP A B γ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 P₀ᵀ) :=
        ((continuous_id.matrix_transpose.tendsto P₀).comp hR_lim).congr fun γ ↦ by
          change (γ⁻¹ • nestedP A B γ)ᵀ = γ⁻¹ • nestedP A B γ
          rw [Matrix.transpose_smul, (isSymm_nestedP A B γ).eq]
      exact tendsto_nhds_unique h1 hR_lim
    · have hq : Continuous (fun M : Matrix n n ℝ ↦ v ⬝ᵥ (M *ᵥ v)) :=
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
      refine ge_of_tendsto ((hq.tendsto P₀).comp hR_lim) ?_
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact ((posDef_nestedP hAB hγ).posSemidef.smul (inv_pos.mpr hγ).le).dotProduct_mulVec_nonneg v
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0; have hP₀_ℂ_zero : P₀_ℂ = 0 := by rw [← hP₀_map, h0]; ext i j; simp
    have hM_zero : L₀ * R.Tinv = 0 := by
      have hL₀_ct : L₀ᴴ = L₀ := conjTranspose_jordanScaleScrZero R.q R.p
      have hMv : ∀ v : n → ℂ, (L₀ * R.Tinv) *ᵥ v = 0 := by
        intro v; by_contra hne
        have hpos := (posDef_jordanSmallPhi R).dotProduct_mulVec_pos hne
        have hquad : star ((L₀ * R.Tinv) *ᵥ v) ⬝ᵥ (jordanSmallPhi R *ᵥ ((L₀ * R.Tinv) *ᵥ v)) =
            star v ⬝ᵥ (P₀_ℂ *ᵥ v) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec]
          congr 2; dsimp only [P₀_ℂ]; rw [Matrix.conjTranspose_mul, hL₀_ct]
          simp only [Matrix.mul_assoc]
        rw [hquad, hP₀_ℂ_zero, Matrix.zero_mulVec, dotProduct_zero] at hpos
        exact lt_irrefl _ hpos
      ext a j
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hMv (Pi.single j 1)) a
    have hL₀_zero : L₀ = 0 := by
      calc L₀ = L₀ * (R.Tinv * R.Tfwd) := by rw [R.Tinv_mul_Tfwd, Matrix.mul_one]
        _ = (L₀ * R.Tinv) * R.Tfwd := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hM_zero, Matrix.zero_mul]
    have : Nonempty (JordanTotalIdx R.p₀ R.q R.p) := R.nonempty_jordanTotalIdx
    exact jordanScaleScrZero_ne_zero R.q R.p hL₀_zero
  exact ⟨P₀, hP₀_psd, hP₀_ne, hR_lim⟩

end SmallGainP
end Papers.arxiv_2609_07281
