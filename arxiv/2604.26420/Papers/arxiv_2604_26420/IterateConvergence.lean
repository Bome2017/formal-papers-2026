module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang and Juan Peypouquet,
   "Accelerated Backward Forward Method for Convex Optimization", arXiv:2604.26420 (2026),
   https://arxiv.org/abs/2604.26420v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_26420.ConvexRate
public import Papers.arxiv_2604_26420.StrongConvexRate

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Accelerated Backward Forward Method: Boundedness and Weak Convergence of Iterates

Boundedness of the coupled primal-dual trajectories `(x_k)`, `(y_k)`, `(z_k)`, asymptotic
regularity `‖y_{k + 1} - y_k‖ → 0`, strong gradient convergence `∇f(x_k) → ∇f(x^*)`, scalar and
vector Opial-type sequence convergence lemmas, and weak convergence of `(x_k)`, `(y_k)`, `(z_k)` in
a real Hilbert space, from Section 5 of Zepeng Wang and Juan Peypouquet, *Accelerated Backward
Forward Method for Convex Optimization* (`arXiv:2604.26420`).

## Main declarations

* `Papers.arxiv_2604_26420.bounded_abf_sequences`: boundedness of `(x_k)`, `(y_k)`, and `(z_k)`
  for convex `ABF` (`Proposition \ref{Prop: bounded_sequence}`).
* `Papers.arxiv_2604_26420.tendsto_norm_y_succ_sub`,
  `Papers.arxiv_2604_26420.tendsto_y_succ_sub`: asymptotic regularity `y_{k + 1} - y_k → 0`
  (`Remark \ref{Rem: yk_regular}`).
* `Papers.arxiv_2604_26420.norm_grad_sub_sq_le_of_pos`,
  `Papers.arxiv_2604_26420.tendsto_grad_abf`: strong convergence `gradF (x k) → gradF xStar`
  (`Remark \ref{Rem: grad_converges}`).
* `Papers.arxiv_2604_26420.tendsto_of_tendsto_add_mul_sub`,
  `Papers.arxiv_2604_26420.tendsto_of_tendsto_add_mul_sub_eventually`,
  `Papers.arxiv_2604_26420.tendsto_vector_of_tendsto_add_smul_sub`: scalar and Hilbert-space
  convergence lemmas for `u_{k + 1} + ζ_k (u_{k + 1} - u_k) → b`
  (`Lemma \ref{Lem: convergence_limit}`, `Lemma \ref{Lem: convergence_vector}`).
* `Papers.arxiv_2604_26420.weak_convergence_abf_iterates`: weak convergence of `x_k` to a
  minimizer `xStar` and of `y_k`, `z_k` to `xStar - s • gradF xStar` and
  `xStar - (2 * s) • gradF xStar` (Section 5 Theorem).

## Source correspondence

Read against `main.tex` (lines 470–587):

* `\label{Prop: bounded_sequence}` (lines 473–507):
  `Papers.arxiv_2604_26420.bounded_abf_sequences`.
* `\label{Rem: yk_regular}` (lines 510–514):
  `Papers.arxiv_2604_26420.tendsto_norm_y_succ_sub`,
  `Papers.arxiv_2604_26420.tendsto_y_succ_sub`.
* `\label{Rem: grad_converges}` and `\eqref{E: gradient_f}` (lines 489–492 and 516–518):
  `Papers.arxiv_2604_26420.norm_grad_sub_sq_le_of_pos`,
  `Papers.arxiv_2604_26420.tendsto_grad_abf`.
* `\label{Lem: convergence_limit}` (lines 528–533):
  `Papers.arxiv_2604_26420.tendsto_of_tendsto_add_mul_sub`,
  `Papers.arxiv_2604_26420.tendsto_of_tendsto_add_mul_sub_eventually`.
* `\label{Lem: convergence_vector}` (lines 536–548):
  `Papers.arxiv_2604_26420.tendsto_vector_of_tendsto_add_smul_sub`.
* Section 5 unlabelled weak convergence theorem (lines 552–586):
  `Papers.arxiv_2604_26420.weak_convergence_abf_iterates`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_26420

/-! ### Gradient convergence and asymptotic regularity
(`Remarks \ref{Rem: yk_regular}`–`\ref{Rem: grad_converges}`) -/

section AsymptoticRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma abfConvexEnergy_le_half_norm_sq [CompleteSpace H] {L s m : ℝ} {f : H → ℝ}
    {gradF : H → H} {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    abfConvexEnergy f gradF g s (Real.toNNReal s) (abfTSeq m) (abfLambdaSeq m) x y z xStar k ≤
      1 / 2 * ‖y 0 - xStar‖ ^ 2 := by
  have hγ₀ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hant := antitone_abfConvexEnergy (t := abfTSeq m) (lam := abfLambdaSeq m)
    hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ (one_le_abfTSeq hm0.le) (fun j ↦ (abfTSeq_lt_succ hm0 j).le)
    (abfTSeq_sq_sub_le hm0.le hm1) (fun _ ↦ rfl) hseq hmin (Nat.zero_le k)
  have hE0 := abfConvexEnergy_zero_le (t := abfTSeq m) hL hf_conv hsmooth hg hlsc hconv hs hsL
    (abfTSeq_zero m) hseq hz₀ hxStar
  exact hant.trans hE0

/-- Cocoercive gradient bound (`\eqref{E: gradient_f}`): for `1 ≤ k`,
`1 / (2 * L) * ‖gradF (x k) - gradF xStar‖ ^ 2 ≤ abfPsi f gradF x xStar k` and
`abfPsi f gradF x xStar k ≤ ‖y 0 - xStar‖ ^ 2 / (2 * s * (abfTSeq m k - 1))`. -/
theorem norm_grad_sub_sq_le_of_pos [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * L) * ‖gradF (x k) - gradF xStar‖ ^ 2 ≤ abfPsi f gradF x xStar k ∧
      abfPsi f gradF x xStar k ≤ ‖y 0 - xStar‖ ^ 2 / (2 * s * (abfTSeq m k - 1)) := by
  refine ⟨div_two_mul_norm_grad_sub_sq_le_abfPsi hL hf_conv hsmooth x xStar k, ?_⟩
  have hγ₀ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  have hgk : g (x k) ≠ ⊤ := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam k
  have hF_nn : 0 ≤ s * abfTSeq m k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) := by
    have hdiff := sub_nonneg.2 (compositeObj_le_compositeObj_of_isMinOn hg hmin hgk)
    positivity
  have heta_nn : 0 ≤ s * (abfTSeq m k - 1) *
      abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z xStar k := by
    have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar k
    have ht1 : 0 ≤ abfTSeq m k - 1 := sub_nonneg.2 (one_le_abfTSeq hm0.le k)
    positivity
  have hR_nn : 0 ≤ abfConvexR (abfTSeq m) x y xStar k :=
    abfConvexR_nonneg (one_le_abfTSeq hm0.le k) x y xStar
  have hE_ub := abfConvexEnergy_le_half_norm_sq hL hf_conv hsmooth hg hlsc hconv hs hsL
    hm0 hm1 hseq hz₀ hmin k
  have hpsi_mul : s * (abfTSeq m k - 1) * abfPsi f gradF x xStar k ≤ 1 / 2 * ‖y 0 - xStar‖ ^ 2 := by
    rw [abfConvexEnergy_def] at hE_ub
    linarith
  have ht1_pos : 0 < abfTSeq m k - 1 := sub_pos.2 (one_lt_abfTSeq_of_pos hm0 hk)
  rw [le_div_iff₀ (by positivity : 0 < 2 * s * (abfTSeq m k - 1))]
  linarith

/-- Strong gradient convergence `gradF (x k) → gradF xStar` (`Remark \ref{Rem: grad_converges}`). -/
theorem tendsto_grad_abf [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k ↦ gradF (x k)) atTop (𝓝 (gradF xStar)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm'
    (a := fun k ↦ Real.sqrt (2 * L * (‖y 0 - xStar‖ ^ 2 / (2 * s * (abfTSeq m k - 1))))) ?_ ?_
  · refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    obtain ⟨h1, h2⟩ := norm_grad_sub_sq_le_of_pos hL hf_conv hsmooth hg hlsc hconv hs hsL
      hm0 hm1 hseq hz₀ hmin hk
    have hsq : ‖gradF (x k) - gradF xStar‖ ^ 2 ≤
        2 * L * (‖y 0 - xStar‖ ^ 2 / (2 * s * (abfTSeq m k - 1))) := by
      have hle := h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * L)
      have hcancel : 2 * L * (1 / (2 * L) * ‖gradF (x k) - gradF xStar‖ ^ 2) =
          ‖gradF (x k) - gradF xStar‖ ^ 2 := by
        have hL_ne : L ≠ 0 := hL.ne'
        field_simp
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  · have ht_sub : Tendsto (fun k ↦ abfTSeq m k - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) (tendsto_abfTSeq_atTop hm0)
    have hden : Tendsto (fun k ↦ 2 * s * (abfTSeq m k - 1)) atTop atTop :=
      ht_sub.const_mul_atTop (by positivity)
    have hquot : Tendsto (fun k ↦ ‖y 0 - xStar‖ ^ 2 / (2 * s * (abfTSeq m k - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hprod :
        Tendsto (fun k ↦ 2 * L * (‖y 0 - xStar‖ ^ 2 / (2 * s * (abfTSeq m k - 1))))
          atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hquot
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hprod

/-- Asymptotic regularity `‖y (k + 1) - y k‖ → 0` (`Remark \ref{Rem: yk_regular}`). -/
theorem tendsto_norm_y_succ_sub [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) := by
  obtain ⟨xStar, hmin⟩ := hex
  have hγ₀ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  refine squeeze_zero_norm'
    (a := fun k ↦ Real.sqrt (‖y 0 - xStar‖ ^ 2 / (abfTSeq m k - 1))) ?_ ?_
  · refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hgk : g (x k) ≠ ⊤ := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam k
    have hF_nn : 0 ≤ s * abfTSeq m k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) := by
      have hdiff := sub_nonneg.2 (compositeObj_le_compositeObj_of_isMinOn hg hmin hgk)
      positivity
    have ht1_nn : 0 ≤ abfTSeq m k - 1 := sub_nonneg.2 (one_le_abfTSeq hm0.le k)
    have heta_nn : 0 ≤ s * (abfTSeq m k - 1) *
        abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z xStar k := by
      have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar k
      positivity
    have hpsi_nn : 0 ≤ s * (abfTSeq m k - 1) * abfPsi f gradF x xStar k := by
      have hpsi := abfPsi_nonneg hf_conv x xStar k (hsmooth.hasFDerivAt (x k))
      positivity
    have hR_le : (abfTSeq m k - 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 ≤
        abfConvexR (abfTSeq m) x y xStar k := by
      rw [abfConvexR_eq_add_norm_sq]
      linarith [sq_nonneg ‖(abfTSeq m k - 1) • (y (k + 1) - y k) + (x k - xStar)‖]
    have hE_ub := abfConvexEnergy_le_half_norm_sq hL hf_conv hsmooth hg hlsc hconv hs hsL
      hm0 hm1 hseq hz₀ hmin k
    have hmul_le : (abfTSeq m k - 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 ≤ 1 / 2 * ‖y 0 - xStar‖ ^ 2 := by
      rw [abfConvexEnergy_def] at hE_ub
      linarith
    have ht1_pos : 0 < abfTSeq m k - 1 := sub_pos.2 (one_lt_abfTSeq_of_pos hm0 hk)
    have hsq : ‖y (k + 1) - y k‖ ^ 2 ≤ ‖y 0 - xStar‖ ^ 2 / (abfTSeq m k - 1) := by
      rw [le_div_iff₀ ht1_pos]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  · have ht_sub : Tendsto (fun k ↦ abfTSeq m k - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) (tendsto_abfTSeq_atTop hm0)
    have hquot : Tendsto (fun k ↦ ‖y 0 - xStar‖ ^ 2 / (abfTSeq m k - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht_sub
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hquot

/-- Vector asymptotic regularity `y (k + 1) - y k → 0` (`Remark \ref{Rem: yk_regular}`). -/
theorem tendsto_y_succ_sub [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2
    (tendsto_norm_y_succ_sub hL hf_conv hsmooth hg hlsc hconv hs hsL hm0 hm1 hseq hz₀ hex)

end AsymptoticRegularity

/-! ### Boundedness of the iterates (`Proposition \ref{Prop: bounded_sequence}`) -/

section Boundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Boundedness of `ABF` trajectories** (`Proposition \ref{Prop: bounded_sequence}`):
the sequences `(x_k)`, `(y_k)`, and `(z_k)` generated by `ABF` are bounded in `H`. -/
theorem bounded_abf_sequences [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    Bornology.IsBounded (range x) ∧ Bornology.IsBounded (range y) ∧
      Bornology.IsBounded (range z) := by
  obtain ⟨xStar, hmin⟩ := hex
  have hγ₀ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  set ξ : ℕ → H := fun k ↦ (abfTSeq m k - 1) • (y (k + 1) - y k) + x k
  set M : ℝ := ‖y 0 - xStar‖ + ‖xStar‖
  have hξ_bound : ∀ k : ℕ, ‖ξ k‖ ≤ M := by
    intro k
    have hgk : g (x k) ≠ ⊤ := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam k
    have hF_nn : 0 ≤ s * abfTSeq m k ^ 2 * (compositeObj f g (x k) - compositeObj f g xStar) := by
      have hdiff := sub_nonneg.2 (compositeObj_le_compositeObj_of_isMinOn hg hmin hgk)
      positivity
    have ht1_nn : 0 ≤ abfTSeq m k - 1 := sub_nonneg.2 (one_le_abfTSeq hm0.le k)
    have heta_nn : 0 ≤ s * (abfTSeq m k - 1) *
        abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z xStar k := by
      have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar k
      positivity
    have hpsi_nn : 0 ≤ s * (abfTSeq m k - 1) * abfPsi f gradF x xStar k := by
      have hpsi := abfPsi_nonneg hf_conv x xStar k (hsmooth.hasFDerivAt (x k))
      positivity
    have hR_le : 1 / 2 * ‖ξ k - xStar‖ ^ 2 ≤ abfConvexR (abfTSeq m) x y xStar k := by
      have hassoc : (abfTSeq m k - 1) • (y (k + 1) - y k) + (x k - xStar) = ξ k - xStar := by
        dsimp only [ξ]
        abel
      rw [abfConvexR_eq_add_norm_sq, hassoc]
      linarith [mul_nonneg (div_nonneg ht1_nn zero_le_two) (sq_nonneg ‖y (k + 1) - y k‖)]
    have hE_ub := abfConvexEnergy_le_half_norm_sq hL hf_conv hsmooth hg hlsc hconv hs hsL
      hm0 hm1 hseq hz₀ hmin k
    have hsq_le : ‖ξ k - xStar‖ ^ 2 ≤ ‖y 0 - xStar‖ ^ 2 := by
      rw [abfConvexEnergy_def] at hE_ub
      linarith
    have hnorm_le : ‖ξ k - xStar‖ ≤ ‖y 0 - xStar‖ := by
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have htri : ‖ξ k‖ ≤ ‖ξ k - xStar‖ + ‖xStar‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ξ k - xStar) xStar
    dsimp only [M]
    linarith
  have hgrad_conv := tendsto_grad_abf hL hf_conv hsmooth hg hlsc hconv hs hsL hm0 hm1 hseq hz₀ hmin
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hgrad_conv.cauchySeq.isBounded_range
  set B' : ℝ := max B 0
  have hgrad_bound : ∀ k : ℕ, ‖gradF (x k)‖ ≤ B' := fun k ↦
    (hB (gradF (x k)) (mem_range_self k)).trans (le_max_left _ _)
  set Cy : ℝ := max ‖y 0‖ (M + s * B')
  have hCy_nn : 0 ≤ Cy := (norm_nonneg _).trans (le_max_left _ _)
  have hy_bound : ∀ k : ℕ, ‖y k‖ ≤ Cy := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ j ih =>
      have htk_ge : 1 ≤ abfTSeq m j := one_le_abfTSeq hm0.le j
      have htk_pos : 0 < abfTSeq m j := abfTSeq_pos hm0.le j
      have htk_ne : abfTSeq m j ≠ 0 := htk_pos.ne'
      have hy_repr : y (j + 1) =
          (1 - 1 / abfTSeq m j) • y j + (1 / abfTSeq m j) • ξ j -
            (s / abfTSeq m j) • gradF (x j) := by
        have hξ_def : ξ j =
            (abfTSeq m j - 1) • (y (j + 1) - y j) + (y (j + 1) + s • gradF (x j)) := by
          dsimp only [ξ]
          rw [hseq.y_succ j]
          abel
        have htk_y : abfTSeq m j • y (j + 1) =
            (abfTSeq m j - 1) • y j + ξ j - s • gradF (x j) := by
          rw [hξ_def]
          module
        calc
          y (j + 1) = (abfTSeq m j)⁻¹ • (abfTSeq m j • y (j + 1)) := by
            rw [smul_smul, inv_mul_cancel₀ htk_ne, one_smul]
          _ = (abfTSeq m j)⁻¹ • ((abfTSeq m j - 1) • y j + ξ j - s • gradF (x j)) := by
            rw [htk_y]
          _ = (1 - 1 / abfTSeq m j) • y j + (1 / abfTSeq m j) • ξ j -
                (s / abfTSeq m j) • gradF (x j) := by
            have c1 : (abfTSeq m j)⁻¹ * (abfTSeq m j - 1) = 1 - 1 / abfTSeq m j := by field_simp
            have c2 : (abfTSeq m j)⁻¹ = 1 / abfTSeq m j := (one_div _).symm
            have c3 : 1 / abfTSeq m j * s = s / abfTSeq m j := one_div_mul_eq_div _ _
            rw [smul_sub, smul_add, smul_smul, smul_smul, c1, c2, c3]
      have h1tk_nn : 0 ≤ 1 - 1 / abfTSeq m j :=
        sub_nonneg.2 (div_le_one_of_le₀ htk_ge htk_pos.le)
      have h1tk_pos : 0 ≤ 1 / abfTSeq m j := by positivity
      have hstk_nn : 0 ≤ s / abfTSeq m j := by positivity
      have htri1 : ‖y (j + 1)‖ ≤
          (1 - 1 / abfTSeq m j) * ‖y j‖ + (1 / abfTSeq m j) * ‖ξ j‖ +
            (s / abfTSeq m j) * ‖gradF (x j)‖ := by
        rw [hy_repr]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hstk_nn]
        refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1tk_nn, Real.norm_of_nonneg h1tk_pos]
      have hterm1 : (1 - 1 / abfTSeq m j) * ‖y j‖ ≤ (1 - 1 / abfTSeq m j) * Cy :=
        mul_le_mul_of_nonneg_left ih h1tk_nn
      have hterm2 : (1 / abfTSeq m j) * ‖ξ j‖ ≤ (1 / abfTSeq m j) * M :=
        mul_le_mul_of_nonneg_left (hξ_bound j) h1tk_pos
      have hterm3 : (s / abfTSeq m j) * ‖gradF (x j)‖ ≤ (s / abfTSeq m j) * B' :=
        mul_le_mul_of_nonneg_left (hgrad_bound j) hstk_nn
      have hMsB : (1 / abfTSeq m j) * M + (s / abfTSeq m j) * B' ≤ (1 / abfTSeq m j) * Cy := by
        have hrew : (1 / abfTSeq m j) * M + (s / abfTSeq m j) * B' =
            (1 / abfTSeq m j) * (M + s * B') := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) h1tk_pos
      linarith [show (1 - 1 / abfTSeq m j) * Cy + (1 / abfTSeq m j) * Cy = Cy by ring]
  set Cx : ℝ := Cy + s * B'
  have hx_bound : ∀ k : ℕ, ‖x k‖ ≤ Cx := by
    intro k
    have hx_eq : x k = y (k + 1) + s • gradF (x k) := by
      rw [hseq.y_succ k]
      abel
    rw [hx_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    have hg_le : s * ‖gradF (x k)‖ ≤ s * B' := mul_le_mul_of_nonneg_left (hgrad_bound k) hs.le
    dsimp only [Cx]
    linarith [hy_bound (k + 1)]
  set w : ℕ → H := fun k ↦ (abfGamma s (Real.toNNReal s) (abfLambdaSeq m) k)⁻¹ • (z k - x k)
  set D : ℝ := Cx + 3 * Cy
  have hD_nn : 0 ≤ D := by
    have : 0 ≤ Cx := by dsimp only [Cx]; positivity
    dsimp only [D]
    linarith
  set Cw : ℝ := max ‖w 0‖ (D / s)
  have hw_bound : ∀ k : ℕ, ‖w k‖ ≤ Cw := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ j ih =>
      have hlam_nn : 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le j
      have hlam_lt : abfLambdaSeq m j < 1 := abfLambdaSeq_lt_one hm0 j
      have h1lam_pos : 0 < 1 + abfLambdaSeq m j := by linarith
      have hsub_eq := subgradient_iterate_eq hseq hs hlam_nn
      change w (j + 1) =
        ((1 + abfLambdaSeq m j) * s)⁻¹ •
          (-(x (j + 1) - y (j + 1)) + abfLambdaSeq m j • (y (j + 1) - y j)) +
        (abfLambdaSeq m j / (1 + abfLambdaSeq m j)) • w j at hsub_eq
      have hvec_bound :
          ‖-(x (j + 1) - y (j + 1)) + abfLambdaSeq m j • (y (j + 1) - y j)‖ ≤ D := by
        have h1 : ‖-(x (j + 1) - y (j + 1))‖ ≤ Cx + Cy := by
          rw [norm_neg]
          exact (norm_sub_le _ _).trans (add_le_add (hx_bound (j + 1)) (hy_bound (j + 1)))
        have h2 : ‖abfLambdaSeq m j • (y (j + 1) - y j)‖ ≤ 2 * Cy := by
          rw [norm_smul, Real.norm_of_nonneg hlam_nn]
          have hy_diff : ‖y (j + 1) - y j‖ ≤ 2 * Cy := by
            have := (norm_sub_le (y (j + 1)) (y j)).trans
              (add_le_add (hy_bound (j + 1)) (hy_bound j))
            linarith
          nlinarith
        dsimp only [D]
        linarith [(norm_add_le _ _).trans (add_le_add h1 h2)]
      have htri : ‖w (j + 1)‖ ≤
          ((1 + abfLambdaSeq m j) * s)⁻¹ * D +
            (abfLambdaSeq m j / (1 + abfLambdaSeq m j)) * ‖w j‖ := by
        rw [hsub_eq]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
          exact mul_le_mul_of_nonneg_left hvec_bound (inv_nonneg.2 (by positivity))
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hcoeff_eq :
          ((1 + abfLambdaSeq m j) * s)⁻¹ * D = (1 / (1 + abfLambdaSeq m j)) * (D / s) := by
        have hs_ne : s ≠ 0 := hs.ne'
        have h1_ne : 1 + abfLambdaSeq m j ≠ 0 := h1lam_pos.ne'
        field_simp
      have hterm1 : (1 / (1 + abfLambdaSeq m j)) * (D / s) ≤ (1 / (1 + abfLambdaSeq m j)) * Cw :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have hterm2 :
          (abfLambdaSeq m j / (1 + abfLambdaSeq m j)) * ‖w j‖ ≤
            (abfLambdaSeq m j / (1 + abfLambdaSeq m j)) * Cw :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have hsum_coeff :
          (1 / (1 + abfLambdaSeq m j)) * Cw + (abfLambdaSeq m j / (1 + abfLambdaSeq m j)) * Cw =
            Cw := by
        have h1_ne : 1 + abfLambdaSeq m j ≠ 0 := h1lam_pos.ne'
        field_simp
      linarith
  have hz_bound : ∀ k : ℕ, ‖z k‖ ≤ Cx + 2 * s * Cw := by
    intro k
    have hγ_pos : 0 < abfGamma s (Real.toNNReal s) (abfLambdaSeq m) k :=
      abfGamma_pos hγ₀ hs hlam k
    have hγ_le : abfGamma s (Real.toNNReal s) (abfLambdaSeq m) k ≤ 2 * s := by
      cases k with
      | zero =>
        rw [abfGamma_zero, Real.coe_toNNReal s hs.le]
        linarith
      | succ j =>
        rw [abfGamma_succ]
        have hlt := abfLambdaSeq_lt_one hm0 j
        nlinarith
    have hz_repr : z k = x k + abfGamma s (Real.toNNReal s) (abfLambdaSeq m) k • w k := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hγ_pos.ne', one_smul, add_sub_cancel]
    have hCw_nn : 0 ≤ Cw := (norm_nonneg _).trans (le_max_left _ _)
    rw [hz_repr]
    refine (norm_add_le _ _).trans (add_le_add (hx_bound k) ?_)
    rw [norm_smul, Real.norm_of_nonneg hγ_pos.le]
    nlinarith [hw_bound k]
  refine ⟨?_, ?_, ?_⟩
  · exact isBounded_iff_forall_norm_le.2 ⟨Cx, forall_mem_range.2 hx_bound⟩
  · exact isBounded_iff_forall_norm_le.2 ⟨Cy, forall_mem_range.2 hy_bound⟩
  · exact isBounded_iff_forall_norm_le.2 ⟨Cx + 2 * s * Cw, forall_mem_range.2 hz_bound⟩

end Boundedness

/-! ### Scalar and Hilbert-space sequence convergence
(`Lemmas \ref{Lem: convergence_limit}`–`\ref{Lem: convergence_vector}`) -/

section SequenceLimitLemmas

/-- **Scalar Opial-type sequence convergence lemma** (`Lemma \ref{Lem: convergence_limit}`,
Lemma A.4 in Radu 2025): if `0 < ζ k`, `∑_{k = 0}^∞ 1 / ζ k = ∞`, and
`u (k + 1) + ζ k * (u (k + 1) - u k) → b`, then `u k → b`. -/
theorem tendsto_of_tendsto_add_mul_sub {u ζ : ℕ → ℝ} {b : ℝ}
    (hζ_pos : ∀ k, 0 < ζ k) (hζ_div : ¬ Summable (fun k ↦ (ζ k)⁻¹))
    (hlim : Tendsto (fun k ↦ u (k + 1) + ζ k * (u (k + 1) - u k)) atTop (𝓝 b)) :
    Tendsto u atTop (𝓝 b) := by
  let v : ℕ → ℝ := fun k ↦ u k - b
  have hv_lim : Tendsto (fun k ↦ v (k + 1) + ζ k * (v (k + 1) - v k)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ (u (k + 1) + ζ k * (u (k + 1) - u k)) - b) atTop (𝓝 (b - b)) :=
      hlim.sub tendsto_const_nhds
    rw [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    dsimp only [v]
    ring
  suffices hv0 : Tendsto v atTop (𝓝 0) by
    have hadd := hv0.add (tendsto_const_nhds (x := b))
    rw [zero_add] at hadd
    refine hadd.congr fun k ↦ ?_
    dsimp only [v]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv_lim (ε / 2) hε2
  let α : ℕ → ℝ := fun k ↦ 1 / (1 + ζ k)
  have hα_pos : ∀ k, 0 < α k := fun k ↦ one_div_pos.2 (by linarith [hζ_pos k])
  have h1α_nn : ∀ k, 0 ≤ 1 - α k := fun k ↦ by
    dsimp only [α]
    rw [sub_nonneg, div_le_one (by linarith [hζ_pos k])]
    linarith [hζ_pos k]
  let d : ℕ → ℝ := fun j ↦ max (|v (N + j)| - ε / 2) 0
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ le_max_right _ _
  have hd_step : ∀ j, d (j + 1) ≤ (1 - α (N + j)) * d j := by
    intro j
    have hk_ge : N ≤ N + j := Nat.le_add_right N j
    have hv_small : |v (N + j + 1) + ζ (N + j) * (v (N + j + 1) - v (N + j))| ≤ ε / 2 := by
      have := hN (N + j) hk_ge
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    have hv_id :
        v (N + j + 1) =
          (1 - α (N + j)) * v (N + j) +
            α (N + j) * (v (N + j + 1) + ζ (N + j) * (v (N + j + 1) - v (N + j))) := by
      dsimp only [α]
      have h1z : 1 + ζ (N + j) ≠ 0 := by linarith [hζ_pos (N + j)]
      field_simp
      ring
    have habs_le : |v (N + j + 1)| ≤ (1 - α (N + j)) * |v (N + j)| + α (N + j) * (ε / 2) := by
      rw [hv_id]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (h1α_nn (N + j))]
      · rw [abs_mul, abs_of_pos (hα_pos (N + j))]
        exact mul_le_mul_of_nonneg_left hv_small (hα_pos (N + j)).le
    have hsub_le : |v (N + j + 1)| - ε / 2 ≤ (1 - α (N + j)) * d j := by
      have h1 : |v (N + j)| - ε / 2 ≤ d j := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (h1α_nn (N + j))
      linarith
    have hadd_idx : N + (j + 1) = N + j + 1 := by omega
    dsimp only [d]
    rw [hadd_idx]
    exact max_le hsub_le (mul_nonneg (h1α_nn (N + j)) (hd_nn j))
  have hd_antitone : Antitone d := by
    refine antitone_nat_of_succ_le fun j ↦ (hd_step j).trans ?_
    have h1_le : 1 - α (N + j) ≤ 1 := by linarith [(hα_pos (N + j)).le]
    exact mul_le_of_le_one_left (hd_nn j) h1_le
  have hα_not_summable : ¬ Summable (fun j ↦ α (N + j)) := by
    intro hsum_α
    have hlim_α : Tendsto (fun j ↦ α (N + j)) atTop (𝓝 0) := hsum_α.tendsto_atTop_zero
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hlim_α (1 / 2) (by norm_num)
    have hcomp : ∀ j ≥ J, (ζ (N + j))⁻¹ ≤ 2 * α (N + j) := by
      intro j hj
      have hα_lt : α (N + j) < 1 / 2 := by
        have := hJ j hj
        rw [Real.dist_eq, sub_zero, abs_of_pos (hα_pos (N + j))] at this
        exact this
      have hζ_gt : 1 < ζ (N + j) := by
        dsimp only [α] at hα_lt
        rw [one_div_lt (by linarith [hζ_pos (N + j)]) (by norm_num : (0 : ℝ) < 1 / 2)] at hα_lt
        linarith
      have h1z : 0 < 1 + ζ (N + j) := by linarith
      have h1 : (1 + ζ (N + j)) / 2 ≤ ζ (N + j) := by linarith
      have h2 : (ζ (N + j))⁻¹ ≤ ((1 + ζ (N + j)) / 2)⁻¹ :=
        inv_anti₀ (by positivity) h1
      have h3 : ((1 + ζ (N + j)) / 2)⁻¹ = 2 * (1 + ζ (N + j))⁻¹ := by
        have h1z_ne : 1 + ζ (N + j) ≠ 0 := h1z.ne'
        field_simp
      dsimp only [α]
      rw [div_eq_mul_inv, one_mul]
      linarith
    have hsum_tail : Summable (fun j ↦ (ζ (N + (j + J)))⁻¹) :=
      Summable.of_nonneg_of_le (fun j ↦ inv_nonneg.2 (hζ_pos _).le)
        (fun j ↦ hcomp (j + J) (Nat.le_add_left J j))
        (((summable_nat_add_iff J).2 hsum_α).mul_left 2)
    have hsum_shift : Summable (fun k ↦ (ζ (k + (N + J)))⁻¹) := by
      refine hsum_tail.congr fun k ↦ ?_
      ring_nf
    exact hζ_div ((summable_nat_add_iff (N + J)).1 hsum_shift)
  have hpartial_top : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, α (N + j)) atTop atTop := by
    by_cases h : ∀ B, ∃ N', ∀ n ≥ N', B ≤ ∑ j ∈ Finset.range n, α (N + j)
    · exact tendsto_atTop_atTop.2 h
    · push Not at h
      obtain ⟨B, hB⟩ := h
      have hbdd : ∀ n, ∑ j ∈ Finset.range n, α (N + j) ≤ max B 0 := by
        intro n
        obtain ⟨a, hna, ha⟩ := hB n
        have hmono : ∑ j ∈ Finset.range n, α (N + j) ≤ ∑ j ∈ Finset.range a, α (N + j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hna)
            (fun _ _ _ ↦ (hα_pos _).le)
        exact hmono.trans (ha.le.trans (le_max_left _ _))
      exact False.elim
        (hα_not_summable (summable_of_sum_range_le (fun j ↦ (hα_pos _).le) hbdd))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (tendsto_atTop.1 hpartial_top (d 0 / (ε / 2) + 1))
  refine ⟨N + M, fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hn_ge : M ≤ M + n := Nat.le_add_right M n
  have hsum_le_d0 :
      (∑ j ∈ Finset.range (M + n), α (N + j)) * d (M + n) ≤ d 0 := by
    have h1 :
        (∑ j ∈ Finset.range (M + n), α (N + j)) * d (M + n) ≤
          ∑ j ∈ Finset.range (M + n), α (N + j) * d j := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (hd_antitone (Nat.le_of_lt (Finset.mem_range.1 hj))) (hα_pos _).le
    have h2 :
        ∑ j ∈ Finset.range (M + n), α (N + j) * d j ≤
          ∑ j ∈ Finset.range (M + n), (d j - d (j + 1)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      linarith [hd_step j]
    rw [Finset.sum_range_sub'] at h2
    linarith [hd_nn (M + n)]
  have hdn_lt : d (M + n) < ε / 2 := by
    by_contra! hge
    have hsum_gt : d 0 / (ε / 2) + 1 ≤ ∑ j ∈ Finset.range (M + n), α (N + j) := hM (M + n) hn_ge
    have hprod_ge :
        (d 0 / (ε / 2) + 1) * (ε / 2) ≤
          (∑ j ∈ Finset.range (M + n), α (N + j)) * d (M + n) :=
      mul_le_mul hsum_gt hge hε2.le (Finset.sum_nonneg fun j _ ↦ (hα_pos _).le)
    have hdiv_eq : (d 0 / (ε / 2) + 1) * (ε / 2) = d 0 + ε / 2 := by
      have hε2_ne : ε / 2 ≠ 0 := hε2.ne'
      field_simp
    linarith
  have hv_bound : |v (N + (M + n))| - ε / 2 < ε / 2 :=
    (le_max_left _ _).trans_lt hdn_lt
  rw [Real.dist_eq, sub_zero, Nat.add_assoc]
  linarith [add_halves ε]

/-- Shifted version of `tendsto_of_tendsto_add_mul_sub` requiring `0 < ζ k` only for `k ≥ k₀`. -/
theorem tendsto_of_tendsto_add_mul_sub_eventually {u ζ : ℕ → ℝ} {b : ℝ} {k₀ : ℕ}
    (hζ_pos : ∀ k ≥ k₀, 0 < ζ k) (hζ_div : ¬ Summable (fun j ↦ (ζ (k₀ + j))⁻¹))
    (hlim : Tendsto (fun k ↦ u (k + 1) + ζ k * (u (k + 1) - u k)) atTop (𝓝 b)) :
    Tendsto u atTop (𝓝 b) := by
  have hdiv' : ¬ Summable (fun j ↦ (ζ (j + k₀))⁻¹) := by
    simpa only [Nat.add_comm] using hζ_div
  have hshift := tendsto_of_tendsto_add_mul_sub (u := fun j ↦ u (j + k₀))
    (ζ := fun j ↦ ζ (j + k₀)) (fun j ↦ hζ_pos (j + k₀) (Nat.le_add_left k₀ j)) hdiv'
    (by
      have hcomp := hlim.comp (tendsto_add_atTop_nat k₀)
      simpa only [Function.comp_def, Nat.add_right_comm] using hcomp)
  exact (tendsto_add_atTop_iff_nat k₀).1 hshift

/-- **Hilbert-space Opial-type sequence convergence lemma** (`Lemma \ref{Lem: convergence_vector}`):
if `0 < ζ k`, `∑_{k = 0}^∞ 1 / ζ k = ∞`, and `W (k + 1) + ζ k • (W (k + 1) - W k) → WStar`, then
`W k → WStar`. -/
theorem tendsto_vector_of_tendsto_add_smul_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {W : ℕ → H} {ζ : ℕ → ℝ} {WStar : H}
    (hζ_pos : ∀ k, 0 < ζ k) (hζ_div : ¬ Summable (fun k ↦ (ζ k)⁻¹))
    (hlim : Tendsto (fun k ↦ W (k + 1) + ζ k • (W (k + 1) - W k)) atTop (𝓝 WStar)) :
    Tendsto W atTop (𝓝 WStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let u : ℕ → ℝ := fun k ↦ ‖W k - WStar‖
  refine tendsto_of_tendsto_add_mul_sub hζ_pos hζ_div ?_
  refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
  refine Eventually.of_forall fun k ↦ ?_
  have h1z : 0 < 1 + ζ k := by linarith [hζ_pos k]
  have hid1 : u (k + 1) + ζ k * (u (k + 1) - u k) =
      ‖(1 + ζ k) • (W (k + 1) - WStar)‖ - ‖ζ k • (W k - WStar)‖ := by
    dsimp only [u]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h1z.le, Real.norm_of_nonneg (hζ_pos k).le]
    ring
  have hid2 : (1 + ζ k) • (W (k + 1) - WStar) - ζ k • (W k - WStar) =
      (W (k + 1) + ζ k • (W (k + 1) - W k)) - WStar := by
    module
  rw [Real.norm_eq_abs, hid1, ← hid2]
  exact abs_norm_sub_norm_le _ _

end SequenceLimitLemmas

/-! ### Weak convergence of the iterates (Section 5, unlabelled Theorem) -/

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma not_summable_inv_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ Summable (fun k : ℕ ↦ (a + b * (k : ℝ))⁻¹) := by
  intro hsum
  set C : ℝ := a + b
  have hC : 0 < C := by positivity
  have hle : ∀ k : ℕ, (k : ℝ)⁻¹ ≤ C * (a + b * (k : ℝ))⁻¹ := by
    intro k
    cases k with
    | zero =>
      simp only [CharP.cast_eq_zero, inv_zero, mul_zero, add_zero]
      positivity
    | succ j =>
      have hk1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have hk_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hden_pos : 0 < a + b * ((j + 1 : ℕ) : ℝ) := by positivity
      have h1 : a + b * ((j + 1 : ℕ) : ℝ) ≤ C * ((j + 1 : ℕ) : ℝ) := by
        dsimp only [C]
        nlinarith
      have h2 : (C * ((j + 1 : ℕ) : ℝ))⁻¹ ≤ (a + b * ((j + 1 : ℕ) : ℝ))⁻¹ :=
        inv_anti₀ hden_pos h1
      have h3 : (((j + 1 : ℕ) : ℝ))⁻¹ = C * (C * ((j + 1 : ℕ) : ℝ))⁻¹ := by
        have hC_ne : C ≠ 0 := hC.ne'
        field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_left h2 hC.le
  exact Real.not_summable_natCast_inv
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hsum.mul_left C))

private noncomputable def strictMonoSubseqOfTendsto (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    (((tendsto_atTop.1 hns (ns (strictMonoSubseqOfTendsto ns hns k) + 1)).and
      (eventually_gt_atTop (strictMonoSubseqOfTendsto ns hns k))).exists).choose

private lemma strictMono_strictMonoSubseqOfTendsto (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    StrictMono (strictMonoSubseqOfTendsto ns hns) :=
  strictMono_nat_of_lt_succ fun k ↦
    (((tendsto_atTop.1 hns (ns (strictMonoSubseqOfTendsto ns hns k) + 1)).and
      (eventually_gt_atTop (strictMonoSubseqOfTendsto ns hns k))).exists).choose_spec.2

private lemma strictMono_comp_strictMonoSubseqOfTendsto
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    StrictMono (ns ∘ strictMonoSubseqOfTendsto ns hns) :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le
    (((tendsto_atTop.1 hns (ns (strictMonoSubseqOfTendsto ns hns k) + 1)).and
      (eventually_gt_atTop (strictMonoSubseqOfTendsto ns hns k))).exists).choose_spec.1

private lemma unique_weak_subseq_limit [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar)
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {ξ₁ ξ₂ : H}
    (hlim1 : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H ξ₁)))
    (hlim2 : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H ξ₂))) :
    ξ₁ = ξ₂ := by
  have hmin1 := isMinOn_of_tendsto_subseq_toWeakSpace hL hf_conv hsmooth hg hlsc hconv hs hsL
    hm0 hm1 hseq hz₀ hex hφ hlim1
  have hmin2 := isMinOn_of_tendsto_subseq_toWeakSpace hL hf_conv hsmooth hg hlsc hconv hs hsL
    hm0 hm1 hseq hz₀ hex hψ hlim2
  have hγ₀ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hlam : ∀ j, 0 ≤ abfLambdaSeq m j := abfLambdaSeq_nonneg hm0.le
  have hg1 : g ξ₁ ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin1
  have hg2 : g ξ₂ ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin2
  have hF_eq : compositeObj f g ξ₁ = compositeObj f g ξ₂ := le_antisymm
    (compositeObj_le_compositeObj_of_isMinOn hg hmin1 hg2)
    (compositeObj_le_compositeObj_of_isMinOn hg hmin2 hg1)
  let E₁ : ℕ → ℝ :=
    abfConvexEnergy f gradF g s (Real.toNNReal s) (abfTSeq m) (abfLambdaSeq m) x y z ξ₁
  let E₂ : ℕ → ℝ :=
    abfConvexEnergy f gradF g s (Real.toNNReal s) (abfTSeq m) (abfLambdaSeq m) x y z ξ₂
  have hant1 : Antitone E₁ := antitone_abfConvexEnergy hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ (one_le_abfTSeq hm0.le) (fun j ↦ (abfTSeq_lt_succ hm0 j).le)
    (abfTSeq_sq_sub_le hm0.le hm1) (fun _ ↦ rfl) hseq hmin1
  have hant2 : Antitone E₂ := antitone_abfConvexEnergy hL hf_conv hsmooth hg hlsc hconv hs hsL
    hγ₀ (one_le_abfTSeq hm0.le) (fun j ↦ (abfTSeq_lt_succ hm0 j).le)
    (abfTSeq_sq_sub_le hm0.le hm1) (fun _ ↦ rfl) hseq hmin2
  have hnn1 : ∀ k, 0 ≤ E₁ k := fun k ↦ abfConvexEnergy_nonneg hg hlsc hconv hf_conv
    hsmooth.hasFDerivAt hs hγ₀ hlam hseq hmin1 k (one_le_abfTSeq hm0.le k)
  have hnn2 : ∀ k, 0 ≤ E₂ k := fun k ↦ abfConvexEnergy_nonneg hg hlsc hconv hf_conv
    hsmooth.hasFDerivAt hs hγ₀ hlam hseq hmin2 k (one_le_abfTSeq hm0.le k)
  have hU_lim : Tendsto (fun k ↦ E₁ k - E₂ k) atTop (𝓝 ((⨅ k, E₁ k) - (⨅ k, E₂ k))) :=
    (tendsto_atTop_ciInf hant1 ⟨0, forall_mem_range.2 hnn1⟩).sub
      (tendsto_atTop_ciInf hant2 ⟨0, forall_mem_range.2 hnn2⟩)
  have h_eta_zero : ∀ ξ, IsMinOn (erealCompositeObj f g) univ ξ →
      Tendsto (fun k ↦ (abfTSeq m k - 1) *
        abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z ξ k) atTop (𝓝 0) := by
    intro ξ hminξ
    have hξ_top : g ξ ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hminξ
    have hsucc := tendsto_abfTSeq_mul_abfEta hL hf_conv hsmooth hg hlsc hconv hs hsL
      hγ₀ hm0 hm1 hseq hminξ
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun j ↦ ?_) (fun j ↦ ?_) hsucc
    · have ht1 : 0 ≤ abfTSeq m (j + 1) - 1 := sub_nonneg.2 (one_le_abfTSeq hm0.le (j + 1))
      have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hξ_top (j + 1)
      positivity
    · have htsq := abfTSeq_sq_sub_le hm0.le hm1 j
      have ht1_ge : 1 ≤ abfTSeq m (j + 1) := one_le_abfTSeq hm0.le (j + 1)
      have ht1_nn : 0 ≤ abfTSeq m (j + 1) - 1 := sub_nonneg.2 ht1_ge
      have hsub_le : abfTSeq m (j + 1) - 1 ≤ abfTSeq m j := by
        have h1 : abfTSeq m (j + 1) - 1 ≤ abfTSeq m (j + 1) * (abfTSeq m (j + 1) - 1) :=
          le_mul_of_one_le_left ht1_nn ht1_ge
        have h2 : abfTSeq m j ^ 2 ≤ abfTSeq m j * abfTSeq m (j + 1) := by
          nlinarith [abfTSeq_pos hm0.le j, abfTSeq_lt_succ hm0 j]
        nlinarith [abfTSeq_pos hm0.le (j + 1)]
      exact mul_le_mul_of_nonneg_right hsub_le
        (abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hξ_top (j + 1))
  have h_psi_zero : ∀ ξ, IsMinOn (erealCompositeObj f g) univ ξ →
      Tendsto (fun k ↦ (abfTSeq m k - 1) * abfPsi f gradF x ξ k) atTop (𝓝 0) := by
    intro ξ hminξ
    have hsucc := tendsto_abfTSeq_mul_abfPsi hL hf_conv hsmooth hg hlsc hconv hs hsL
      hγ₀ hm0 hm1 hseq hminξ
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hsucc
    · have ht1 : 0 ≤ abfTSeq m k - 1 := sub_nonneg.2 (one_le_abfTSeq hm0.le k)
      have hpsi := abfPsi_nonneg hf_conv x ξ k (hsmooth.hasFDerivAt (x k))
      positivity
    · exact mul_le_mul_of_nonneg_right (by linarith)
        (abfPsi_nonneg hf_conv x ξ k (hsmooth.hasFDerivAt (x k)))
  let u : ℕ → ℝ := fun k ↦ 1 / 2 * ‖x k - ξ₁‖ ^ 2 - 1 / 2 * ‖x k - ξ₂‖ ^ 2
  let ζ : ℕ → ℝ := fun k ↦ abfTSeq m (k + 1) - abfTSeq m (k + 1) / abfTSeq m k - 1
  have hrem_zero : Tendsto (fun k ↦ (E₁ k - E₂ k) - (u (k + 1) + ζ k * (u (k + 1) - u k)))
      atTop (𝓝 0) := by
    have hcross := tendsto_norm_abfTSeq_smul_sub hL hf_conv hsmooth hg hlsc hconv hs hsL
      hγ₀ hm0 hm1 hseq hmin1
    have hinner_diff :
        Tendsto (fun k ↦
          ⟪(1 - 1 / abfTSeq m k) • (abfTSeq m k • (y (k + 1) - y k) -
              abfTSeq m (k + 1) • (x (k + 1) - x k)), ξ₂ - ξ₁⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun k ↦
          ‖abfTSeq m k • (y (k + 1) - y k) -
            abfTSeq m (k + 1) • (x (k + 1) - x k)‖ * ‖ξ₂ - ξ₁‖) ?_ ?_
      · intro k
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2
          (div_le_one_of_le₀ (one_le_abfTSeq hm0.le k) (abfTSeq_pos hm0.le k).le))]
        have hle1 : 1 - 1 / abfTSeq m k ≤ 1 := by
          linarith [one_div_nonneg.2 (abfTSeq_pos hm0.le k).le]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) hle1) (norm_nonneg _)
      · simpa only [zero_mul] using hcross.mul_const ‖ξ₂ - ξ₁‖
    have hall :
        Tendsto (fun k ↦
          s * ((abfTSeq m k - 1) *
              abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z ξ₁ k) -
            s * ((abfTSeq m k - 1) *
              abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z ξ₂ k) +
            s * ((abfTSeq m k - 1) * abfPsi f gradF x ξ₁ k) -
            s * ((abfTSeq m k - 1) * abfPsi f gradF x ξ₂ k) +
            ⟪(1 - 1 / abfTSeq m k) • (abfTSeq m k • (y (k + 1) - y k) -
              abfTSeq m (k + 1) • (x (k + 1) - x k)), ξ₂ - ξ₁⟫_ℝ) atTop (𝓝 0) := by
      have h1 := ((h_eta_zero ξ₁ hmin1).const_mul s).sub ((h_eta_zero ξ₂ hmin2).const_mul s)
      have h2 := ((h_psi_zero ξ₁ hmin1).const_mul s).sub ((h_psi_zero ξ₂ hmin2).const_mul s)
      have h12 := (h1.add h2).add hinner_diff
      have hlim0 : s * 0 - s * 0 + (s * 0 - s * 0) + 0 = 0 := by ring
      rw [hlim0] at h12
      exact h12.congr fun k ↦ by ring
    refine hall.congr fun k ↦ ?_
    have htk_ne : abfTSeq m k ≠ 0 := (abfTSeq_pos hm0.le k).ne'
    have hu_diff : u (k + 1) - u k = ⟪x (k + 1) - x k, ξ₂ - ξ₁⟫_ℝ := by
      dsimp only [u]
      rw [norm_sub_sq_real (x (k + 1)) ξ₁, norm_sub_sq_real (x (k + 1)) ξ₂,
        norm_sub_sq_real (x k) ξ₁, norm_sub_sq_real (x k) ξ₂]
      simp only [inner_sub_left, inner_sub_right]
      ring
    have hu_succ : u (k + 1) = u k + ⟪x (k + 1) - x k, ξ₂ - ξ₁⟫_ℝ := by
      linarith
    have hR_diff :
        abfConvexR (abfTSeq m) x y ξ₁ k - abfConvexR (abfTSeq m) x y ξ₂ k =
          (abfTSeq m k - 1) * ⟪y (k + 1) - y k, ξ₂ - ξ₁⟫_ℝ + u k := by
      rw [abfConvexR_def, abfConvexR_def]
      have hin : ⟪y (k + 1) - y k, x k - ξ₁⟫_ℝ - ⟪y (k + 1) - y k, x k - ξ₂⟫_ℝ =
          ⟪y (k + 1) - y k, ξ₂ - ξ₁⟫_ℝ := by
        rw [← inner_sub_right, show (x k - ξ₁) - (x k - ξ₂) = ξ₂ - ξ₁ by abel]
      have hu_eq : 1 / 2 * ‖x k - ξ₁‖ ^ 2 - 1 / 2 * ‖x k - ξ₂‖ ^ 2 = u k := rfl
      linear_combination (abfTSeq m k - 1) * hin + hu_eq
    have hin_expand :
        ⟪(1 - 1 / abfTSeq m k) • (abfTSeq m k • (y (k + 1) - y k) -
            abfTSeq m (k + 1) • (x (k + 1) - x k)), ξ₂ - ξ₁⟫_ℝ =
          (abfTSeq m k - 1) * ⟪y (k + 1) - y k, ξ₂ - ξ₁⟫_ℝ -
            (abfTSeq m (k + 1) - abfTSeq m (k + 1) / abfTSeq m k) *
              ⟪x (k + 1) - x k, ξ₂ - ξ₁⟫_ℝ := by
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      field_simp
    simp only [E₁, E₂, abfConvexEnergy_def, ζ]
    rw [hF_eq, hin_expand, hu_diff]
    have hE_diff :
        s * abfTSeq m k ^ 2 * (compositeObj f g (x k) - compositeObj f g ξ₂) +
              s * (abfTSeq m k - 1) *
                abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z ξ₁ k +
            s * (abfTSeq m k - 1) * abfPsi f gradF x ξ₁ k +
          abfConvexR (abfTSeq m) x y ξ₁ k -
        (s * abfTSeq m k ^ 2 * (compositeObj f g (x k) - compositeObj f g ξ₂) +
              s * (abfTSeq m k - 1) *
                abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z ξ₂ k +
            s * (abfTSeq m k - 1) * abfPsi f gradF x ξ₂ k +
          abfConvexR (abfTSeq m) x y ξ₂ k) =
        s * ((abfTSeq m k - 1) *
            abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z ξ₁ k) -
          s * ((abfTSeq m k - 1) *
            abfEta g s (Real.toNNReal s) (abfLambdaSeq m) x z ξ₂ k) +
          s * ((abfTSeq m k - 1) * abfPsi f gradF x ξ₁ k) -
          s * ((abfTSeq m k - 1) * abfPsi f gradF x ξ₂ k) +
          (abfConvexR (abfTSeq m) x y ξ₁ k - abfConvexR (abfTSeq m) x y ξ₂ k) := by ring
    rw [hE_diff, hR_diff, hu_succ]
    field_simp
    ring
  have h_u_comb_lim :
      Tendsto (fun k ↦ u (k + 1) + ζ k * (u (k + 1) - u k)) atTop
        (𝓝 ((⨅ k, E₁ k) - (⨅ k, E₂ k))) := by
    have hsub := hU_lim.sub hrem_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by ring
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (tendsto_atTop.1 (tendsto_abfTSeq_atTop hm0) 3)
  have hζ_pos : ∀ k ≥ k₀, 0 < ζ k := by
    intro k hk
    have htk3 : 3 ≤ abfTSeq m k := hk₀ k hk
    have htk_pos : 0 < abfTSeq m k := by linarith
    have htk1_gt : abfTSeq m k < abfTSeq m (k + 1) := abfTSeq_lt_succ hm0 k
    dsimp only [ζ]
    have hdiv_lt : abfTSeq m (k + 1) / abfTSeq m k < abfTSeq m (k + 1) - 1 := by
      rw [div_lt_iff₀ htk_pos]
      nlinarith
    linarith
  have hζ_div : ¬ Summable (fun j ↦ (ζ (k₀ + j))⁻¹) := by
    intro hsum
    have hle : ∀ j : ℕ, ((1 + m * ((k₀ + 1 : ℕ) : ℝ)) + m * (j : ℝ))⁻¹ ≤ (ζ (k₀ + j))⁻¹ := by
      intro j
      have hpos : 0 < ζ (k₀ + j) := hζ_pos (k₀ + j) (Nat.le_add_right k₀ j)
      have hub : ζ (k₀ + j) ≤ (1 + m * ((k₀ + 1 : ℕ) : ℝ)) + m * (j : ℝ) := by
        have h1 := abfTSeq_le_one_add_mul hm0.le (k₀ + j + 1)
        have h2 : 0 ≤ abfTSeq m (k₀ + j + 1) / abfTSeq m (k₀ + j) :=
          div_nonneg (abfTSeq_pos hm0.le _).le (abfTSeq_pos hm0.le _).le
        dsimp only [ζ]
        push_cast at h1 ⊢
        linarith
      exact inv_anti₀ hpos hub
    exact not_summable_inv_add_mul (by positivity : 0 < 1 + m * ((k₀ + 1 : ℕ) : ℝ)) hm0
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum)
  have hu_lim := tendsto_of_tendsto_add_mul_sub_eventually hζ_pos hζ_div h_u_comb_lim
  have hu_subseq : ∀ (α : ℕ → ℕ) (hα : StrictMono α) (ξ : H),
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (α k))) atTop (𝓝 (toWeakSpace ℝ H ξ)) →
      Tendsto (fun k ↦ u (α k)) atTop
        (𝓝 (-⟪ξ, ξ₁ - ξ₂⟫_ℝ + 1 / 2 * ‖ξ₁‖ ^ 2 - 1 / 2 * ‖ξ₂‖ ^ 2)) := by
    intro α hα ξ hlimα
    have hinner_lim : Tendsto (fun k ↦ ⟪x (α k), ξ₁ - ξ₂⟫_ℝ) atTop (𝓝 ⟪ξ, ξ₁ - ξ₂⟫_ℝ) := by
      let ev : WeakSpace ℝ H →L[ℝ] ℝ :=
        WeakBilin.eval (topDualPairing ℝ H).flip (innerSL ℝ (ξ₁ - ξ₂))
      have hweak_dual := ev.continuous.tendsto (toWeakSpace ℝ H ξ)
      have hcomp := hweak_dual.comp hlimα
      have heval : ∀ u : H, ev (toWeakSpace ℝ H u) = ⟪u, ξ₁ - ξ₂⟫_ℝ := fun u ↦
        (real_inner_comm (ξ₁ - ξ₂) u).symm
      rw [heval ξ] at hcomp
      exact hcomp.congr fun k ↦ heval (x (α k))
    have hconst_lim :=
      (hinner_lim.neg.add (tendsto_const_nhds (x := 1 / 2 * ‖ξ₁‖ ^ 2))).sub
        (tendsto_const_nhds (x := 1 / 2 * ‖ξ₂‖ ^ 2))
    refine hconst_lim.congr fun k ↦ ?_
    dsimp only [u]
    rw [norm_sub_sq_real (x (α k)) ξ₁, norm_sub_sq_real (x (α k)) ξ₂, inner_sub_right]
    ring
  have hlim_c := tendsto_nhds_unique (hu_lim.comp hφ.tendsto_atTop)
    (hu_subseq φ hφ ξ₁ hlim1)
  have hlim_d := tendsto_nhds_unique (hu_lim.comp hψ.tendsto_atTop)
    (hu_subseq ψ hψ ξ₂ hlim2)
  have hnorm_sq_eq : ‖ξ₁ - ξ₂‖ ^ 2 = 0 := by
    have h1 : -⟪ξ₁, ξ₁ - ξ₂⟫_ℝ + 1 / 2 * ‖ξ₁‖ ^ 2 - 1 / 2 * ‖ξ₂‖ ^ 2 =
        -(1 / 2 * ‖ξ₁ - ξ₂‖ ^ 2) := by
      rw [norm_sub_sq_real ξ₁ ξ₂, inner_sub_right, real_inner_self_eq_norm_sq ξ₁]
      ring
    have h2 : -⟪ξ₂, ξ₁ - ξ₂⟫_ℝ + 1 / 2 * ‖ξ₁‖ ^ 2 - 1 / 2 * ‖ξ₂‖ ^ 2 =
        1 / 2 * ‖ξ₁ - ξ₂‖ ^ 2 := by
      rw [norm_sub_sq_real ξ₁ ξ₂, inner_sub_right, real_inner_comm ξ₂ ξ₁,
        real_inner_self_eq_norm_sq ξ₂]
      ring
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq_eq))

/-- **Weak convergence of the `ABF` iterates** (Section 5, unlabelled Theorem, lines 552–554):
for convex `L`-smooth `f`, proper lower semicontinuous convex `g`, `s ∈ (0, 1 / L]`, `m ∈ (0, 1]`,
`γ₀ = s`, `z 0 = y 0 - s • gradF (y 0)`, and non-empty solution set `argmin(f + g)`, there exists
a global minimizer `xStar` such that `x_k ⇀ xStar`, `y_k ⇀ xStar - s • gradF xStar`, and
`z_k ⇀ xStar - (2 * s) • gradF xStar` weakly in `H`. -/
theorem weak_convergence_abf_iterates [CompleteSpace H] {L s m : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {x y z : ℕ → H}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfLambdaSeq m) x y z)
    (hz₀ : z 0 = y 0 - s • gradF (y 0))
    (hex : ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar) :
    ∃ xStar : H, IsMinOn (erealCompositeObj f g) univ xStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop
        (𝓝 (toWeakSpace ℝ H (xStar - s • gradF xStar))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop
        (𝓝 (toWeakSpace ℝ H (xStar - (2 * s) • gradF xStar))) := by
  obtain ⟨hx_bdd, _, _⟩ := bounded_abf_sequences hL hf_conv hsmooth hg hlsc hconv hs hsL
    hm0 hm1 hseq hz₀ hex
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hx_bdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    (TauCeti.isCompact_closure_toWeakSpace_iff.1 hcomp) x (fun n ↦ mem_range_self n)
  have hmin : IsMinOn (erealCompositeObj f g) univ xStar :=
    isMinOn_of_tendsto_subseq_toWeakSpace hL hf_conv hsmooth hg hlsc hconv hs hsL
      hm0 hm1 hseq hz₀ hex hφ₀ hlim₀
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    let ψ := strictMonoSubseqOfTendsto ns hns
    have hψ : StrictMono ψ := strictMono_strictMonoSubseqOfTendsto ns hns
    have hnsψ : StrictMono (ns ∘ ψ) := strictMono_comp_strictMonoSubseqOfTendsto ns hns
    obtain ⟨ξ, ms, hms, hlim_ms⟩ :=
      (TauCeti.isCompact_closure_toWeakSpace_iff.1 hcomp) (fun n ↦ x (ns (ψ n)))
        (fun n ↦ mem_range_self (ns (ψ n)))
    have hξ_eq : ξ = xStar :=
      unique_weak_subseq_limit hL hf_conv hsmooth hg hlsc hconv hs hsL hm0 hm1 hseq hz₀ hex
        (hnsψ.comp hms) hφ₀ hlim_ms hlim₀
    refine ⟨ψ ∘ ms, ?_⟩
    simpa only [Function.comp_def, hξ_eq] using hlim_ms
  have hgrad_strong := tendsto_grad_abf hL hf_conv hsmooth hg hlsc hconv hs hsL
    hm0 hm1 hseq hz₀ hmin
  have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop
      (𝓝 (toWeakSpace ℝ H (xStar - s • gradF xStar))) := by
    rw [← tendsto_add_atTop_iff_nat 1, map_sub]
    have hgrad_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (s • gradF (x k))) atTop
        (𝓝 (toWeakSpace ℝ H (s • gradF xStar))) :=
      (toWeakSpaceCLM ℝ H).continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds.smul hgrad_strong)
    have hsub := hx_weak.sub hgrad_weak
    refine hsub.congr fun k ↦ ?_
    rw [hseq.y_succ k, map_sub]
  have hy_diff := tendsto_y_succ_sub hL hf_conv hsmooth hg hlsc hconv hs hsL
    hm0 hm1 hseq hz₀ hex
  have hlam_lim : Tendsto (abfLambdaSeq m) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ 2 / abfTSeq m (k + 1)) (fun k ↦ norm_nonneg _) ?_ ?_
    · intro k
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 (abfLambdaSeq_lt_one hm0 k).le), neg_sub]
      have htk1_pos : 0 < abfTSeq m (k + 1) := abfTSeq_pos hm0.le (k + 1)
      have h1 : 1 - abfLambdaSeq m k =
          (abfTSeq m (k + 1) - abfTSeq m k + 1) / abfTSeq m (k + 1) := by
        rw [abfLambdaSeq_def]
        field_simp
        ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [abfTSeq_succ_sub_le hm0.le k]) htk1_pos.le
    · have ht_inf : Tendsto (fun k ↦ abfTSeq m (k + 1)) atTop atTop :=
        (tendsto_abfTSeq_atTop hm0).comp (tendsto_add_atTop_nat 1)
      exact (tendsto_const_nhds (x := (2 : ℝ))).div_atTop ht_inf
  let W : ℕ → H := fun k ↦ z (k + 1) - y (k + 1)
  let c : ℕ → ℝ := fun k ↦
    (1 + abfLambdaSeq m k - abfLambdaSeq m (k + 1)) / abfLambdaSeq m (k + 1)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by
    have h1 := abfLambdaSeq_nonneg hm0.le k
    have h2 := abfLambdaSeq_pos hm0 (Nat.succ_pos k)
    have h3 := abfLambdaSeq_lt_one hm0 (k + 1)
    dsimp only [c]
    exact div_pos (by linarith) h2
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hnum : Tendsto (fun k ↦ 1 + abfLambdaSeq m k - abfLambdaSeq m (k + 1)) atTop
        (𝓝 (1 + 1 - 1)) :=
      (tendsto_const_nhds.add hlam_lim).sub (hlam_lim.comp (tendsto_add_atTop_nat 1))
    have hden := hlam_lim.comp (tendsto_add_atTop_nat 1)
    have hdiv : Tendsto c atTop (𝓝 ((1 + 1 - 1) / 1)) := hnum.div hden one_ne_zero
    simpa only [add_sub_cancel_right, div_one] using hdiv
  have hW_strong : Tendsto W atTop (𝓝 (-(s • gradF xStar))) := by
    refine tendsto_vector_of_tendsto_add_smul_sub
      (ζ := fun k ↦ (c k)⁻¹) (fun k ↦ inv_pos.2 (hc_pos k)) ?_ ?_
    · simp only [inv_inv]
      intro hsum
      have hle : ∀ k : ℕ, (1 + m * ((k + 2 : ℕ) : ℝ))⁻¹ ≤ c k := fun k ↦ by
        have hlam_k_nn : 0 ≤ abfLambdaSeq m k := abfLambdaSeq_nonneg hm0.le k
        have hlam_k1_pos : 0 < abfLambdaSeq m (k + 1) := abfLambdaSeq_pos hm0 (Nat.succ_pos k)
        have hlam_k1_le1 : abfLambdaSeq m (k + 1) ≤ 1 := (abfLambdaSeq_lt_one hm0 (k + 1)).le
        have h1_sub : 1 - abfLambdaSeq m (k + 1) ≥ (1 + m * ((k + 2 : ℕ) : ℝ))⁻¹ := by
          have htk2_pos : 0 < abfTSeq m (k + 2) := abfTSeq_pos hm0.le (k + 2)
          have htk2_le : abfTSeq m (k + 2) ≤ 1 + m * ((k + 2 : ℕ) : ℝ) :=
            abfTSeq_le_one_add_mul hm0.le (k + 2)
          have hdiff_ge : 1 ≤ abfTSeq m (k + 2) - (abfTSeq m (k + 1) - 1) := by
            linarith [abfTSeq_lt_succ hm0 (k + 1)]
          have hsub_eq : 1 - abfLambdaSeq m (k + 1) =
              (abfTSeq m (k + 2) - (abfTSeq m (k + 1) - 1)) / abfTSeq m (k + 2) := by
            rw [abfLambdaSeq_def]
            field_simp
          rw [ge_iff_le, hsub_eq, inv_eq_one_div]
          exact (div_le_div_of_nonneg_left zero_le_one htk2_pos htk2_le).trans
            (div_le_div_of_nonneg_right hdiff_ge htk2_pos.le)
        have hc_ge : 1 - abfLambdaSeq m (k + 1) ≤ c k := by
          dsimp only [c]
          rw [le_div_iff₀ hlam_k1_pos]
          nlinarith
        linarith
      exact not_summable_inv_add_mul (by positivity : 0 < 1 + m * ((2 : ℕ) : ℝ)) hm0
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
          have := hle k
          push_cast at this ⊢
          ring_nf at this ⊢
          linarith) hsum)
    · have hinv_c : Tendsto (fun k ↦ (c k)⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one] using hc_lim.inv₀ one_ne_zero
      have hterm1 :
          Tendsto (fun k ↦ abfLambdaSeq m k • (y (k + 2) - y (k + 1))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun k ↦ y (k + 2) - y (k + 1)) atTop (𝓝 0) :=
          hy_diff.comp (tendsto_add_atTop_nat 1)
        simpa only [smul_zero] using hlam_lim.smul h2
      have hterm2 : Tendsto (fun k ↦ s • gradF (x (k + 1))) atTop (𝓝 (s • gradF xStar)) :=
        tendsto_const_nhds.smul (hgrad_strong.comp (tendsto_add_atTop_nat 1))
      have hprod :
          Tendsto (fun k ↦
            (c k)⁻¹ • (abfLambdaSeq m k • (y (k + 2) - y (k + 1)) -
              s • gradF (x (k + 1)))) atTop (𝓝 (-(s • gradF xStar))) := by
        simpa only [one_smul, zero_sub] using hinv_c.smul (hterm1.sub hterm2)
      refine hprod.congr fun k ↦ ?_
      have hs_ne : s ≠ 0 := hs.ne'
      have h1k_pos : 0 < 1 + abfLambdaSeq m k := by linarith [abfLambdaSeq_nonneg hm0.le k]
      have h1k_ne : 1 + abfLambdaSeq m k ≠ 0 := h1k_pos.ne'
      have hlam1_ne : abfLambdaSeq m (k + 1) ≠ 0 :=
        (abfLambdaSeq_pos hm0 (Nat.succ_pos k)).ne'
      have hc_ne : c k ≠ 0 := (hc_pos k).ne'
      have hz_step : z (k + 2) - y (k + 2) =
          abfLambdaSeq m (k + 1) • (y (k + 2) - y (k + 1)) +
            (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) • (z (k + 1) - x (k + 1)) := by
        have hz2 := hseq.z_succ (k + 1)
        rw [abfGamma_succ] at hz2
        have hsc :
            abfLambdaSeq m (k + 1) * s / ((1 + abfLambdaSeq m k) * s) =
              abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k) := by
          field_simp
        rw [hz2, hsc]
        abel
      have hy_step : z (k + 1) - x (k + 1) =
          (z (k + 1) - y (k + 1)) - (y (k + 2) - y (k + 1)) - s • gradF (x (k + 1)) := by
        have hy2 := hseq.y_succ (k + 1)
        have hx1 : x (k + 1) = y (k + 2) + s • gradF (x (k + 1)) := by
          rw [hy2, sub_add_cancel]
        conv_lhs => rw [hx1]
        abel
      dsimp only [W]
      rw [hz_step, hy_step]
      have h1c : 1 + c k = (1 + abfLambdaSeq m k) / abfLambdaSeq m (k + 1) := by
        dsimp only [c]
        field_simp
        ring
      have hsc_y : (1 + c k) * (abfLambdaSeq m (k + 1) -
          abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) = abfLambdaSeq m k := by
        rw [h1c]
        field_simp
        ring
      have hsc_w : (1 + c k) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) = 1 := by
        rw [h1c]
        field_simp
      set Yd := y (k + 2) - y (k + 1)
      set Wk := z (k + 1) - y (k + 1)
      set G1 := s • gradF (x (k + 1))
      have hcinv : (c k)⁻¹ * (1 + c k) = (c k)⁻¹ + 1 := by field_simp
      have hcomb :
          (abfLambdaSeq m (k + 1) • Yd +
              (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) • (Wk - Yd - G1)) +
            (c k)⁻¹ • ((abfLambdaSeq m (k + 1) • Yd +
                (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) • (Wk - Yd - G1)) - Wk) =
          (c k)⁻¹ • (((1 + c k) * (abfLambdaSeq m (k + 1) -
              abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k))) • Yd +
              ((1 + c k) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) - 1) • Wk -
              ((1 + c k) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k))) • G1) := by
        have h1 : (c k)⁻¹ * ((1 + c k) * (abfLambdaSeq m (k + 1) -
            abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k))) =
            (abfLambdaSeq m (k + 1) - abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) +
              (c k)⁻¹ * (abfLambdaSeq m (k + 1) -
                abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) := by
          calc
            (c k)⁻¹ * ((1 + c k) * (abfLambdaSeq m (k + 1) -
                abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k))) =
                ((c k)⁻¹ * (1 + c k)) * (abfLambdaSeq m (k + 1) -
                  abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) := by ring
            _ = ((c k)⁻¹ + 1) * (abfLambdaSeq m (k + 1) -
                  abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) := by rw [hcinv]
            _ = (abfLambdaSeq m (k + 1) - abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) +
                  (c k)⁻¹ * (abfLambdaSeq m (k + 1) -
                    abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) := by ring
        have h2 : (c k)⁻¹ * ((1 + c k) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) - 1) =
            abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k) +
              (c k)⁻¹ * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) - (c k)⁻¹ := by
          calc
            (c k)⁻¹ * ((1 + c k) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) - 1) =
                ((c k)⁻¹ * (1 + c k)) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) -
                  (c k)⁻¹ := by ring
            _ = ((c k)⁻¹ + 1) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) - (c k)⁻¹ := by
                rw [hcinv]
            _ = abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k) +
                  (c k)⁻¹ * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) - (c k)⁻¹ := by ring
        have h3 : (c k)⁻¹ * ((1 + c k) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k))) =
            abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k) +
              (c k)⁻¹ * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) := by
          calc
            (c k)⁻¹ * ((1 + c k) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k))) =
                ((c k)⁻¹ * (1 + c k)) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) := by
                ring
            _ = ((c k)⁻¹ + 1) * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) := by
                rw [hcinv]
            _ = abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k) +
                  (c k)⁻¹ * (abfLambdaSeq m (k + 1) / (1 + abfLambdaSeq m k)) := by ring
        simp only [smul_add, smul_sub, smul_smul, h1, h2, h3]
        module
      rw [hcomb, hsc_y, hsc_w, sub_self, zero_smul, add_zero, one_smul]
  have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop
      (𝓝 (toWeakSpace ℝ H (xStar - (2 * s) • gradF xStar))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hW_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (W k)) atTop
        (𝓝 (toWeakSpace ℝ H (-(s • gradF xStar)))) :=
      (toWeakSpaceCLM ℝ H).continuous.continuousAt.tendsto.comp hW_strong
    have hy_shift := (tendsto_add_atTop_iff_nat 1).2 hy_weak
    have hsum := hy_shift.add hW_weak
    have hlim_eq :
        toWeakSpace ℝ H (xStar - s • gradF xStar) + toWeakSpace ℝ H (-(s • gradF xStar)) =
          toWeakSpace ℝ H (xStar - (2 * s) • gradF xStar) := by
      rw [← map_add]
      congr 1
      module
    rw [hlim_eq] at hsum
    refine hsum.congr fun k ↦ ?_
    dsimp only [W]
    rw [← map_add, add_sub_cancel]
  exact ⟨xStar, hmin, hx_weak, hy_weak, hz_weak⟩

end WeakConvergence

/-! ### Non-vacuity witness on a non-degenerate Hilbert space -/

section NonVacuity

/-- Concrete non-vacuity check on the nontrivial complete inner product space `ℝ` with
`f x = 1 / 2 * x ^ 2` (`1`-strongly convex and `1`-smooth), `g x = 0`, `s = 1`, `m = 1`,
and `z 0 = 0`, showing that the standing hypotheses of the convex, weak-convergence, and
strongly-convex `ABF` theorems hold jointly. -/
theorem nonvacuity_abf_quadratic_real :
    ∃ (f : ℝ → ℝ) (gradF : ℝ → ℝ) (g : ℝ → EReal) (x y z : ℕ → ℝ),
      StrongConvexOn univ (1 : ℝ) f ∧
      HasLipschitzGrad (1 : ℝ) f gradF ∧
      IsProper g ∧
      LowerSemicontinuous g ∧
      Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧
      IsAbfSeq gradF g 1 (Real.toNNReal 1) (abfLambdaSeq 1) x y z ∧
      z 0 = y 0 - (1 : ℝ) • gradF (y 0) ∧
      IsMinOn (erealCompositeObj f g) univ (0 : ℝ) := by
  have hg_prop : IsProper (fun _ : ℝ ↦ (0 : EReal)) :=
    TauCeti.isProper_coe (fun _ : ℝ ↦ (0 : ℝ))
  have hlsc_g : LowerSemicontinuous (fun _ : ℝ ↦ (0 : EReal)) :=
    continuous_const.lowerSemicontinuous
  have hconv_g : Convex ℝ {p : ℝ × ℝ | (0 : EReal) ≤ p.2} := by
    have hepi : {p : ℝ × ℝ | (0 : EReal) ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
      ext ⟨a, b⟩
      simp
    rw [hepi]
    exact convex_univ.prod (convex_Ici 0)
  have hprox0 : ∀ τ : ℝ≥0, 0 < τ → proximalMap (fun _ : ℝ ↦ (0 : EReal)) τ (0 : ℝ) = 0 := by
    intro τ hτ
    exact (TauCeti.proximalMap_eq_self_iff_isMinOn hg_prop hconv_g hlsc_g hτ 0).2
      (Eventually.of_forall fun _ ↦ le_rfl)
  refine ⟨fun w ↦ 1 / 2 * w ^ 2, fun w ↦ w, fun _ ↦ (0 : EReal),
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, hg_prop, hlsc_g, hconv_g, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have hid :
        a * (1 / 2 * u ^ 2) + b * (1 / 2 * v ^ 2) -
          (1 / 2 * (a * u + b * v) ^ 2 + a * b * (1 / 2 * (u - v) ^ 2)) =
        1 / 2 * (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) := by ring
    rw [hab, sub_self, mul_zero, zero_mul, sub_eq_zero] at hid
    linarith
  · refine ⟨zero_le_one, fun w ↦ ?_, fun u v ↦ ?_⟩
    · have hd := (hasDerivAt_id w).mul (hasDerivAt_id w)
      have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * t ^ 2) w w := by
        convert hd.const_mul (1 / 2 : ℝ) using 1
        · ext t
          dsimp only [Pi.mul_apply, id_eq]
          ring
        · dsimp only [id_eq]
          ring
      convert hd2.hasFDerivAt using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [innerSL_apply_apply, mul_comm]
    · simp
  · refine ⟨?_, fun k ↦ ⟨by simp, by simp, ?_⟩⟩
    · exact (hprox0 (Real.toNNReal 1) (Real.toNNReal_pos.2 zero_lt_one)).symm
    · have hpos :
          0 < Real.toNNReal (abfGamma 1 (Real.toNNReal 1) (abfLambdaSeq 1) (k + 1)) :=
        Real.toNNReal_pos.2
          (abfGamma_pos zero_lt_one zero_lt_one (abfLambdaSeq_nonneg zero_le_one) (k + 1))
      exact (hprox0 _ hpos).symm
  · simp
  · rw [isMinOn_univ_iff]
    intro w
    simp only [erealCompositeObj_def, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    refine EReal.coe_le_coe_iff.2 ?_
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    exact mul_nonneg hhalf (sq_nonneg w)

end NonVacuity

end Papers.arxiv_2604_26420

end
