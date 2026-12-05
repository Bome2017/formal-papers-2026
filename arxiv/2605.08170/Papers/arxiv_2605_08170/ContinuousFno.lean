module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2605_08170.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Continuous Periodic Fourier Neural Operator Layers

This module formalizes Appendix B (, `main.tex:925-955`) of Nicole Hao,
*Quantitative Sobolev Approximation Bounds for Neural Operators with Empirical Validation on
Burgers' Equation* (`arXiv:2605.08170v2`) under standard Lean axioms:

* Continuity of `continuousFnoSpectral` and `continuousFnoLinear`
  (`continuous_continuousFnoSpectral`, `continuous_continuousFnoLinear`).
* Low-pass spectral truncation for high frequencies `|n| > K`
  (`fourierCoeff_continuousFnoSpectral_of_gt`).
* Real-value preservation under conjugate-symmetric mode weights `R(-k) = conj(R(k))` and real
  skip weights `W` (`continuousFnoLinear_im_eq_zero`).
* Bounded linear operator `continuousFnoLinearCLM`, continuous activated layer
  `continuousFnoActivatedCM`, global Lipschitz continuity
  (`lipschitzWith_continuousFnoActivatedCM`), and a nontrivial real-symmetric witness
  (`exists_nontrivial_continuousFnoLayer`).

## Main declarations

* `Papers.arxiv_2605_08170.continuous_continuousFnoSpectral`,
  `Papers.arxiv_2605_08170.continuous_continuousFnoLinear`.
* `Papers.arxiv_2605_08170.fourierCoeff_continuousFnoSpectral_of_gt`.
* `Papers.arxiv_2605_08170.continuousFnoLinear_im_eq_zero`.
* `Papers.arxiv_2605_08170.continuousFnoLinearCLM`,
  `Papers.arxiv_2605_08170.continuousFnoActivatedCM`,
  `Papers.arxiv_2605_08170.lipschitzWith_continuousFnoActivatedCM`.
* `Papers.arxiv_2605_08170.exists_nontrivial_continuousFnoLayer`.

## Source correspondence

* Appendix B (, `main.tex:925-955`): `continuous_continuousFnoSpectral`,
  `continuous_continuousFnoLinear`, `fourierCoeff_continuousFnoSpectral_of_gt`,
  `continuousFnoLinear_im_eq_zero`, `continuousFnoLinearCLM`, `continuousFnoActivatedCM`,
  `lipschitzWith_continuousFnoActivatedCM`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open AddCircle Filter MeasureTheory Metric NeuralNetwork Set TopologicalSpace
open scoped ComplexConjugate NNReal Topology

section ContinuousFNO

/-- Truncated periodic Fourier Neural Operator layer on `AddCircle T`
with `C_in` input channels, `C_out` output channels, and frequency cutoff `K`. -/
structure ContinuousFnoLayer (T : ℝ) [Fact (0 < T)] (C_in C_out K : ℕ) where
  /-- Mode-wise complex linear transformation `R_k ∈ ℂ^{C_out × C_in}` for `|k| ≤ K`. -/
  R : Finset.Icc (-(K : ℤ)) K → Matrix (Fin C_out) (Fin C_in) ℂ
  /-- Pointwise skip-connection linear transformation `W ∈ ℂ^{C_out × C_in}`. -/
  W : Matrix (Fin C_out) (Fin C_in) ℂ

/-- Truncated spectral integral operator `ℱ⁻¹(R(v̂))(x)` summing retained modes `k ∈ [-K, K]`. -/
def continuousFnoSpectral {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) :
    EuclideanSpace ℂ (Fin C_out) :=
  WithLp.toLp 2 fun o : Fin C_out ↦
    ∑ k : Finset.Icc (-(K : ℤ)) K,
      (∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1) * fourier k.1 x

theorem continuousFnoSpectral_def {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) :
    continuousFnoSpectral L v x =
      WithLp.toLp 2 fun o : Fin C_out ↦
        ∑ k : Finset.Icc (-(K : ℤ)) K,
          (∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1) * fourier k.1 x := by
  rfl

@[simp]
lemma continuousFnoSpectral_apply {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) (o : Fin C_out) :
    continuousFnoSpectral L v x o =
      ∑ k : Finset.Icc (-(K : ℤ)) K,
        (∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1) * fourier k.1 x := by
  rfl

/-- Pointwise skip-connection operator `x ↦ W(v(x))`. -/
def continuousFnoSkip {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) :
    EuclideanSpace ℂ (Fin C_out) :=
  WithLp.toLp 2 (L.W.mulVec (v x).ofLp)

theorem continuousFnoSkip_def {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) :
    continuousFnoSkip L v x = WithLp.toLp 2 (L.W.mulVec (v x).ofLp) := by
  rfl

@[simp]
lemma continuousFnoSkip_apply {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) (o : Fin C_out) :
    continuousFnoSkip L v x o = ∑ i : Fin C_in, L.W o i * v x i := by
  rfl

/-- Linear periodic FNO update `FNO(v)(x) = ℱ⁻¹(R(v̂))(x) + W(v(x))`. -/
def continuousFnoLinear {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) :
    EuclideanSpace ℂ (Fin C_out) :=
  continuousFnoSpectral L v x + continuousFnoSkip L v x

theorem continuousFnoLinear_def {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) :
    continuousFnoLinear L v x = continuousFnoSpectral L v x + continuousFnoSkip L v x := by
  rfl

@[simp]
lemma continuousFnoLinear_apply {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) (o : Fin C_out) :
    continuousFnoLinear L v x o =
      ∑ k : Finset.Icc (-(K : ℤ)) K,
        (∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1) * fourier k.1 x +
        ∑ i : Fin C_in, L.W o i * v x i := by
  rfl

/-- Nonlinear periodic FNO layer `x ↦ σ(ℱ⁻¹(R(v̂))(x) + W(v(x)))` with componentwise ReLU. -/
def continuousFnoActivated {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) :
    EuclideanSpace ℂ (Fin C_out) :=
  WithLp.toLp 2 fun o : Fin C_out ↦ complexRelu (continuousFnoLinear L v x o)

@[simp]
lemma continuousFnoActivated_apply {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (x : AddCircle T) (o : Fin C_out) :
    continuousFnoActivated L v x o = complexRelu (continuousFnoLinear L v x o) := by
  rfl

/-- Conjugate-symmetry and real-weight condition ensuring `ContinuousFnoLayer` preserves real-valued
periodic functions. -/
def ContinuousFnoLayer.IsRealSymmetric {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K) : Prop :=
  (∀ (k : Finset.Icc (-(K : ℤ)) K) (o : Fin C_out) (i : Fin C_in),
    L.R ⟨-k.1, by
      rcases Finset.mem_Icc.mp k.2 with ⟨hk1, hk2⟩
      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩ o i = conj (L.R k o i)) ∧
  (∀ (o : Fin C_out) (i : Fin C_in), (L.W o i).im = 0)

theorem ContinuousFnoLayer.isRealSymmetric_iff {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K) :
    L.IsRealSymmetric ↔
      (∀ (k : Finset.Icc (-(K : ℤ)) K) (o : Fin C_out) (i : Fin C_in),
        L.R ⟨-k.1, by
          rcases Finset.mem_Icc.mp k.2 with ⟨hk1, hk2⟩
          exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩ o i = conj (L.R k o i)) ∧
      (∀ (o : Fin C_out) (i : Fin C_in), (L.W o i).im = 0) :=
  Iff.rfl

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (g : ι → α → ℂ) (hg : ∀ i, Continuous (g i)) :
    Continuous fun x ↦ ∑ i : ι, g i x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a).add ih

/-- `continuousFnoSpectral L v` is continuous for every input `v`. -/
theorem continuous_continuousFnoSpectral {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) :
    Continuous (continuousFnoSpectral L v) := by
  rw [(PiLp.homeomorph 2 (fun _ : Fin C_out ↦ ℂ)).isInducing.continuous_iff]
  refine continuous_pi fun o ↦ ?_
  have heq : (fun x : AddCircle T ↦
      ((PiLp.homeomorph 2 (fun _ : Fin C_out ↦ ℂ)) ∘ continuousFnoSpectral L v) x o) =
      fun x : AddCircle T ↦ ∑ k : Finset.Icc (-(K : ℤ)) K,
        (∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1) * fourier k.1 x := by
    ext x
    simp only [Function.comp_apply]
    exact continuousFnoSpectral_apply L v x o
  rw [heq]
  exact continuous_sum_univ
    (fun (k : Finset.Icc (-(K : ℤ)) K) (x : AddCircle T) ↦
      (∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1) * fourier k.1 x)
    fun k ↦ continuous_const.mul (fourier k.1).continuous

/-- `continuousFnoLinear L v` is continuous whenever `v` is continuous. -/
theorem continuous_continuousFnoLinear {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    {v : AddCircle T → EuclideanSpace ℂ (Fin C_in)} (hv : Continuous v) :
    Continuous (continuousFnoLinear L v) := by
  rw [show continuousFnoLinear L v = fun x ↦
      continuousFnoSpectral L v x + continuousFnoSkip L v x from by
    ext x; simp [continuousFnoLinear_def]]
  refine (continuous_continuousFnoSpectral L v).add ?_
  rw [(PiLp.homeomorph 2 (fun _ : Fin C_out ↦ ℂ)).isInducing.continuous_iff]
  refine continuous_pi fun o ↦ ?_
  have heq : (fun x : AddCircle T ↦
      ((PiLp.homeomorph 2 (fun _ : Fin C_out ↦ ℂ)) ∘ continuousFnoSkip L v) x o) =
      fun x : AddCircle T ↦ ∑ i : Fin C_in, L.W o i * v x i := by
    ext x
    simp only [Function.comp_apply]
    exact continuousFnoSkip_apply L v x o
  rw [heq]
  exact continuous_sum_univ
    (fun (i : Fin C_in) (x : AddCircle T) ↦ L.W o i * v x i)
    fun i ↦ continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp hv)

/-- **Low-pass spectral truncation (`Appendix B`)**: for every mode `n` with `|n| > K`, the `n`-th
Fourier coefficient of `continuousFnoSpectral L v` vanishes identically. -/
theorem fourierCoeff_continuousFnoSpectral_of_gt {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : AddCircle T → EuclideanSpace ℂ (Fin C_in)) (o : Fin C_out)
    {n : ℤ} (hn : (K : ℤ) < |n|) :
    fourierCoeff (fun x ↦ continuousFnoSpectral L v x o) n = 0 := by
  have heq : (fun x ↦ continuousFnoSpectral L v x o) =
      ∑ k : Finset.Icc (-(K : ℤ)) K,
        fun x ↦ (∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1) *
          fourier k.1 x := by
    ext x
    simp
  rw [heq, fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases Finset.mem_Icc.mp k.2 with ⟨hk1, hk2⟩
    have hne : n ≠ k.1 := by
      intro hnk
      rw [hnk] at hn
      rcases abs_cases k.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    simp [Pi.single_eq_of_ne hne]
  · intro k _
    exact (continuous_const.mul (fourier k.1).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma fourierCoeff_neg_eq_conj_of_im_zero {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℂ} (hf_cont : Continuous f) (hf : ∀ x, (f x).im = 0) (k : ℤ) :
    fourierCoeff f (-k) = conj (fourierCoeff f k) := by
  rw [fourierCoeff_eq_intervalIntegral f (-k) 0, fourierCoeff_eq_intervalIntegral f k 0]
  simp only [neg_neg, Complex.real_smul, map_mul, Complex.conj_ofReal]
  congr 1
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ fourier (-k) (x : AddCircle T) * f (x : AddCircle T)) volume 0 (0 + T) :=
    (((fourier (-k)).continuous.comp (AddCircle.continuous_mk' T)).mul
      (hf_cont.comp (AddCircle.continuous_mk' T))).intervalIntegrable 0 (0 + T)
  change ∫ x in (0 : ℝ)..0 + T, fourier k (x : AddCircle T) * f (x : AddCircle T) =
    Complex.conjCLE.toContinuousLinearMap
      (∫ x in (0 : ℝ)..0 + T, fourier (-k) (x : AddCircle T) * f (x : AddCircle T))
  rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  change fourier k (x : AddCircle T) * f (x : AddCircle T) =
    conj (fourier (-k) (x : AddCircle T) * f (x : AddCircle T))
  rw [map_mul, ← fourier_neg]
  congr 1
  · simp
  · exact (Complex.conj_eq_iff_im.mpr (hf _)).symm

/-- **Real-value preservation (`Appendix B`)**: if `L` satisfies conjugate symmetry
`R(-k) = conj(R(k))` and `W` is real, then `continuousFnoLinear L` maps continuous real-valued
periodic functions to real-valued periodic functions. -/
theorem continuousFnoLinear_im_eq_zero {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    {L : ContinuousFnoLayer T C_in C_out K} (hL : L.IsRealSymmetric)
    {v : AddCircle T → EuclideanSpace ℂ (Fin C_in)} (hv_cont : Continuous v)
    (hv : ∀ x i, (v x i).im = 0)
    (x : AddCircle T) (o : Fin C_out) :
    (continuousFnoLinear L v x o).im = 0 := by
  rw [ContinuousFnoLayer.isRealSymmetric_iff] at hL
  rw [continuousFnoLinear_apply, Complex.add_im]
  let term : Finset.Icc (-(K : ℤ)) K → ℂ := fun k ↦
    (∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1) * fourier k.1 x
  let negIdx : Finset.Icc (-(K : ℤ)) K → Finset.Icc (-(K : ℤ)) K := fun k ↦
    ⟨-k.1, by
      rcases Finset.mem_Icc.mp k.2 with ⟨hk1, hk2⟩
      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
  have hterm_conj : ∀ k : Finset.Icc (-(K : ℤ)) K, term (negIdx k) = conj (term k) := by
    intro k
    simp only [term, negIdx, map_mul, map_sum]
    rw [fourier_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi_cont : Continuous fun y : AddCircle T ↦ v y i :=
      (PiLp.continuous_apply 2 _ i).comp hv_cont
    rw [hL.1 k o i, fourierCoeff_neg_eq_conj_of_im_zero hvi_cont (fun y ↦ hv y i) k.1]
  have hsum_conj : conj (∑ k : Finset.Icc (-(K : ℤ)) K, term k) =
      ∑ k : Finset.Icc (-(K : ℤ)) K, term k := by
    rw [map_sum]
    have hbij : ∑ k : Finset.Icc (-(K : ℤ)) K, conj (term k) =
        ∑ k : Finset.Icc (-(K : ℤ)) K, term (negIdx k) :=
      Finset.sum_congr rfl fun k _ ↦ (hterm_conj k).symm
    rw [hbij]
    refine Fintype.sum_bijective negIdx ?_ _ _ fun _ ↦ rfl
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ⟨negIdx a, Subtype.ext (neg_neg a.1)⟩⟩
    exact Subtype.ext (neg_inj.mp (congrArg Subtype.val hab))
  have hspec_im : (∑ k : Finset.Icc (-(K : ℤ)) K, term k).im = 0 :=
    Complex.conj_eq_iff_im.mp hsum_conj
  have hskip_im : (∑ i : Fin C_in, L.W o i * v x i).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hwi : (L.W o i).im = 0 := hL.2 o i
    have hvi : (v x i).im = 0 := hv x i
    simp [Complex.mul_im, hwi, hvi]
  change (∑ k : Finset.Icc (-(K : ℤ)) K, term k).im +
    (∑ i : Fin C_in, L.W o i * v x i).im = 0
  rw [hspec_im, hskip_im, add_zero]

private lemma norm_fourierCoeff_le_sup {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  rw [fourierCoeff_eq_intervalIntegral f n 0]
  have hT : 0 < T := Fact.out
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hT)]
  have hint : ‖∫ x in (0 : ℝ)..0 + T, fourier (-n) (x : AddCircle T) • f (x : AddCircle T)‖ ≤
      ‖f‖ * |(0 + T) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    rw [smul_eq_mul, norm_mul]
    have hfn : ‖fourier (-n) (x : AddCircle T)‖ ≤ 1 :=
      (ContinuousMap.norm_coe_le_norm (fourier (-n)) _).trans_eq (fourier_norm (-n))
    calc ‖fourier (-n) (x : AddCircle T)‖ * ‖f (x : AddCircle T)‖
        ≤ 1 * ‖f‖ := mul_le_mul hfn (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _) zero_le_one
      _ = ‖f‖ := one_mul _
  have habs : |(0 + T) - 0| = T := by simp [abs_of_pos hT]
  rw [habs] at hint
  calc (1 / T) * ‖∫ x in (0 : ℝ)..0 + T, fourier (-n) (x : AddCircle T) • f (x : AddCircle T)‖
      ≤ (1 / T) * (‖f‖ * T) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = ‖f‖ := by field_simp

private lemma norm_euclideanSpace_le_sum {C : ℕ} (w : EuclideanSpace ℂ (Fin C)) :
    ‖w‖ ≤ ∑ o : Fin C, ‖w o‖ := by
  have hnonneg : ∀ o ∈ (Finset.univ : Finset (Fin C)), 0 ≤ ‖w o‖ := fun o _ ↦ norm_nonneg _
  have hsq : ‖w‖ ^ 2 ≤ (∑ o : Fin C, ‖w o‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
  have hsum_nonneg : 0 ≤ ∑ o : Fin C, ‖w o‖ := Finset.sum_nonneg hnonneg
  nlinarith [norm_nonneg w]

/-- Continuous linear map induced by `continuousFnoLinear L` on
`C(AddCircle T, EuclideanSpace ℂ (Fin C_in))`. -/
def continuousFnoLinearCLM {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K) :
    C(AddCircle T, EuclideanSpace ℂ (Fin C_in)) →L[ℂ]
      C(AddCircle T, EuclideanSpace ℂ (Fin C_out)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨continuousFnoLinear L v, continuous_continuousFnoLinear L v.continuous⟩
      map_add' := fun u v ↦ by
        ext x o
        have hint_u : ∀ i : Fin C_in, Integrable (fun y ↦ u y i) haarAddCircle := fun i ↦
          ((PiLp.continuous_apply 2 _ i).comp u.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_v : ∀ i : Fin C_in, Integrable (fun y ↦ v y i) haarAddCircle := fun i ↦
          ((PiLp.continuous_apply 2 _ i).comp v.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, PiLp.add_apply,
          continuousFnoLinear_apply]
        have hfc : ∀ (k : ℤ) (i : Fin C_in),
            fourierCoeff (fun y ↦ u y i + v y i) k =
              fourierCoeff (fun y ↦ u y i) k + fourierCoeff (fun y ↦ v y i) k := fun k i ↦
          congrFun (fourierCoeff.add (hint_u i) (hint_v i)) k
        simp only [hfc, mul_add, Finset.sum_add_distrib, add_mul]
        ring
      map_smul' := fun c v ↦ by
        ext x o
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, PiLp.smul_apply,
          smul_eq_mul, RingHom.id_apply, continuousFnoLinear_apply]
        have hfc : ∀ (k : ℤ) (i : Fin C_in),
            fourierCoeff (fun y ↦ c * v y i) k = c * fourierCoeff (fun y ↦ v y i) k := fun k i ↦
          fourierCoeff.const_mul (fun y ↦ v y i) c k
        simp only [hfc, Finset.sum_mul]
        rw [mul_add]
        congr 1
        · simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          ring
        · simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          ring }
    (∑ o : Fin C_out,
      ((∑ k : Finset.Icc (-(K : ℤ)) K, ∑ i : Fin C_in, ‖L.R k o i‖) +
        ∑ i : Fin C_in, ‖L.W o i‖))
    fun v ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      have hv_i : ∀ (y : AddCircle T) (i : Fin C_in), ‖v y i‖ ≤ ‖v‖ := fun y i ↦
        (PiLp.norm_apply_le (v y) i).trans (ContinuousMap.norm_coe_le_norm v y)
      have hcoord : ∀ o : Fin C_out, ‖continuousFnoLinear L v x o‖ ≤
          ((∑ k : Finset.Icc (-(K : ℤ)) K, ∑ i : Fin C_in, ‖L.R k o i‖) +
            ∑ i : Fin C_in, ‖L.W o i‖) * ‖v‖ := by
        intro o
        have hfc_i : ∀ (i : Fin C_in) (n : ℤ), ‖fourierCoeff (fun y ↦ v y i) n‖ ≤ ‖v‖ := by
          intro i n
          let vi : C(AddCircle T, ℂ) :=
            ⟨fun y ↦ v y i, (PiLp.continuous_apply 2 _ i).comp v.continuous⟩
          have hvi : ‖vi‖ ≤ ‖v‖ := by
            rw [ContinuousMap.norm_le _ (norm_nonneg v)]
            intro y
            exact hv_i y i
          exact (norm_fourierCoeff_le_sup vi n).trans hvi
        have hspec : ‖continuousFnoSpectral L v x o‖ ≤
            (∑ k : Finset.Icc (-(K : ℤ)) K, ∑ i : Fin C_in, ‖L.R k o i‖) * ‖v‖ := by
          rw [continuousFnoSpectral_apply, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, Finset.sum_mul]
          have hfk : ‖fourier k.1 x‖ ≤ 1 :=
            (ContinuousMap.norm_coe_le_norm (fourier k.1) x).trans_eq (fourier_norm k.1)
          have hinner : ‖∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1‖ ≤
              ∑ i : Fin C_in, ‖L.R k o i‖ * ‖v‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hfc_i i k.1) (norm_nonneg _)
          calc ‖∑ i : Fin C_in, L.R k o i * fourierCoeff (fun y ↦ v y i) k.1‖ * ‖fourier k.1 x‖
              ≤ (∑ i : Fin C_in, ‖L.R k o i‖ * ‖v‖) * 1 :=
                mul_le_mul hinner hfk (norm_nonneg _) (by positivity)
            _ = ∑ i : Fin C_in, ‖L.R k o i‖ * ‖v‖ := mul_one _
        have hskip : ‖continuousFnoSkip L v x o‖ ≤ (∑ i : Fin C_in, ‖L.W o i‖) * ‖v‖ := by
          rw [continuousFnoSkip_apply, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hv_i x i) (norm_nonneg _)
        rw [continuousFnoSpectral_apply] at hspec
        rw [continuousFnoSkip_apply] at hskip
        rw [continuousFnoLinear_apply, add_mul]
        exact (norm_add_le _ _).trans (add_le_add hspec hskip)
      calc ‖continuousFnoLinear L v x‖ ≤ ∑ o : Fin C_out, ‖continuousFnoLinear L v x o‖ :=
            norm_euclideanSpace_le_sum _
        _ ≤ ∑ o : Fin C_out,
              ((∑ k : Finset.Icc (-(K : ℤ)) K, ∑ i : Fin C_in, ‖L.R k o i‖) +
                ∑ i : Fin C_in, ‖L.W o i‖) * ‖v‖ :=
            Finset.sum_le_sum fun o _ ↦ hcoord o
        _ = (∑ o : Fin C_out,
              ((∑ k : Finset.Icc (-(K : ℤ)) K, ∑ i : Fin C_in, ‖L.R k o i‖) +
                ∑ i : Fin C_in, ‖L.W o i‖)) * ‖v‖ :=
            (Finset.sum_mul _ _ _).symm

/-- Nonlinear periodic FNO layer on continuous functions
`C(AddCircle T, EuclideanSpace ℂ (Fin C_in))`. -/
def continuousFnoActivatedCM {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K)
    (v : C(AddCircle T, EuclideanSpace ℂ (Fin C_in))) :
    C(AddCircle T, EuclideanSpace ℂ (Fin C_out)) where
  toFun := continuousFnoActivated L v
  continuous_toFun := by
    rw [(PiLp.homeomorph 2 (fun _ : Fin C_out ↦ ℂ)).isInducing.continuous_iff]
    refine continuous_pi fun o ↦ ?_
    have heq : (fun x : AddCircle T ↦
        ((PiLp.homeomorph 2 (fun _ : Fin C_out ↦ ℂ)) ∘ continuousFnoActivated L v) x o) =
        fun x ↦ complexRelu (continuousFnoLinear L v x o) := by
      ext x
      simp only [Function.comp_apply]
      exact continuousFnoActivated_apply L v x o
    rw [heq]
    exact lipschitzWith_complexRelu.continuous.comp
      ((PiLp.continuous_apply 2 _ o).comp (continuous_continuousFnoLinear L v.continuous))

/-- **Lipschitz continuity of periodic FNO layers with ReLU (`Appendix B`)**: on
`C(AddCircle T, EuclideanSpace ℂ (Fin C_in))`, `continuousFnoActivatedCM L` is Lipschitz continuous
with constant `‖continuousFnoLinearCLM L‖₊`. -/
theorem lipschitzWith_continuousFnoActivatedCM {T : ℝ} [Fact (0 < T)] {C_in C_out K : ℕ}
    (L : ContinuousFnoLayer T C_in C_out K) :
    LipschitzWith ‖continuousFnoLinearCLM L‖₊ (continuousFnoActivatedCM L) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro x
  have hpt_sq : dist (continuousFnoActivatedCM L u x) (continuousFnoActivatedCM L v x) ^ 2 ≤
      dist (continuousFnoLinear L u x) (continuousFnoLinear L v x) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun o _ ↦ ?_
    simp only [PiLp.sub_apply, continuousFnoActivatedCM, ContinuousMap.coe_mk,
      continuousFnoActivated_apply]
    have hcomp : ‖complexRelu (continuousFnoLinear L u x o) -
        complexRelu (continuousFnoLinear L v x o)‖ ≤
        ‖continuousFnoLinear L u x o - continuousFnoLinear L v x o‖ := by
      simpa [dist_eq_norm] using
        lipschitzWith_complexRelu.dist_le_mul
          (continuousFnoLinear L u x o) (continuousFnoLinear L v x o)
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hpt : dist (continuousFnoActivatedCM L u x) (continuousFnoActivatedCM L v x) ≤
      dist (continuousFnoLinear L u x) (continuousFnoLinear L v x) := by
    have h1 : 0 ≤ dist (continuousFnoActivatedCM L u x) (continuousFnoActivatedCM L v x) :=
      dist_nonneg
    have h2 : 0 ≤ dist (continuousFnoLinear L u x) (continuousFnoLinear L v x) := dist_nonneg
    nlinarith
  exact hpt.trans ((ContinuousMap.dist_apply_le_dist x).trans
    ((continuousFnoLinearCLM L).lipschitzWith.dist_le_mul u v))

/-- Non-vacuity witness for continuous FNO layers: there exist a nontrivial conjugate-symmetric
`ContinuousFnoLayer 1 1 1 1` and a continuous real-valued input `v` whose linear output stays
real-valued everywhere and whose spectral, skip, and activated outputs are nonzero. -/
theorem exists_nontrivial_continuousFnoLayer :
    ∃ (L : ContinuousFnoLayer 1 1 1 1)
      (v : C(AddCircle (1 : ℝ), EuclideanSpace ℂ (Fin 1))),
      L.IsRealSymmetric ∧
      (∀ x, (v x 0).im = 0) ∧
      (∀ x, (continuousFnoLinear L v x 0).im = 0) ∧
      continuousFnoSpectral L v 0 0 = 1 ∧
      continuousFnoSkip L v 0 0 = 2 ∧
      continuousFnoActivated L v 0 0 = 3 := by
  let L : ContinuousFnoLayer 1 1 1 1 :=
    { R := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)
      W := Matrix.of fun _ _ ↦ (2 : ℂ) }
  let v : C(AddCircle (1 : ℝ), EuclideanSpace ℂ (Fin 1)) :=
    ContinuousMap.const (AddCircle (1 : ℝ)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ)))
  have hL : L.IsRealSymmetric := by
    rw [ContinuousFnoLayer.isRealSymmetric_iff]
    refine ⟨fun k o i ↦ ?_, fun o i ↦ ?_⟩
    · fin_cases o; fin_cases i; simp [L]
    · simp [L]
  have hv_im : ∀ x, (v x 0).im = 0 := fun x ↦ by simp [v]
  have hspec : continuousFnoSpectral L v 0 0 = 1 := by
    rw [continuousFnoSpectral_apply]
    have hfc : fourierCoeff (fun y : AddCircle (1 : ℝ) ↦ v y 0) =
        Pi.single (0 : ℤ) (1 : ℂ) := by
      have heq : (fun y : AddCircle (1 : ℝ) ↦ v y 0) = fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ) := by
        ext y; simp [v]
      rw [heq, fourierCoeff_const (1 : ℂ)]
    let k₀ : Finset.Icc (-1 : ℤ) 1 := ⟨0, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    have hsum : ∑ k : Finset.Icc (-1 : ℤ) 1,
        (L.R k 0 0 * fourierCoeff (fun y ↦ v y 0) k.1) * fourier k.1 (0 : AddCircle (1 : ℝ)) =
        (L.R k₀ 0 0 * fourierCoeff (fun y ↦ v y 0) 0) * fourier 0 (0 : AddCircle (1 : ℝ)) := by
      refine Finset.sum_eq_single k₀ ?_ (fun h ↦ (h (Finset.mem_univ k₀)).elim)
      intro k _ hne
      have hk0 : k.1 ≠ 0 := fun hk ↦ hne (Subtype.ext hk)
      rw [hfc, Pi.single_eq_of_ne hk0, mul_zero, zero_mul]
    have hR0 : L.R k₀ 0 0 = 1 := rfl
    simp only [Fin.sum_univ_one]
    calc ∑ x : Finset.Icc (-1 : ℤ) 1,
          L.R x 0 0 * fourierCoeff (fun y ↦ v y 0) x.1 * fourier x.1 (0 : AddCircle (1 : ℝ))
        = (L.R k₀ 0 0 * fourierCoeff (fun y ↦ v y 0) 0) *
            fourier 0 (0 : AddCircle (1 : ℝ)) := hsum
      _ = 1 := by rw [hR0, hfc, Pi.single_eq_same, fourier_eval_zero, one_mul, one_mul]
  have hskip : continuousFnoSkip L v 0 0 = 2 := by
    rw [continuousFnoSkip_apply]
    simp [L, v]
  have hact : continuousFnoActivated L v 0 0 = 3 := by
    rw [continuousFnoActivated_apply, continuousFnoLinear_def, PiLp.add_apply, hspec, hskip]
    have h3 : (1 : ℂ) + 2 = 3 := by norm_num
    rw [h3]
    apply Complex.ext <;>
      simp [NeuralNetwork.relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨L, v, hL, hv_im, fun x ↦ ?_, hspec, hskip, hact⟩
  exact continuousFnoLinear_im_eq_zero hL v.continuous (fun y i ↦ by fin_cases i; exact hv_im y) x 0

end ContinuousFNO

end Papers.arxiv_2605_08170
