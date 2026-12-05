module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Md. Ramiz Reza, Shanola S.
   Sequeira, "Sum of self-commutators of commuting operators", arXiv:2609.19287,
   https://arxiv.org/abs/2609.19287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19287.Defs

import PaperLib.Probability.Distributions.PoissonGaussianLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Gaussian Heat Smoother and Sum-Normal Tuples with Commuting Imaginary Parts

Formalization of Equation `(2.24)` (`sum-hyponormality.tex:473–475`), the general Gaussian
heat-semigroup smoothing theorem for sum-normal tuples with commuting imaginary parts, and Lemma
`\label{coro-Putnam}` (`L477–524`) of `arXiv:2609.19287v1`, all proved under standard Lean axioms.

Because the paper's `k ≥ 2` inductive sign step in `coro-Putnam` (`L518–521`) fails (`[N_j*, N_l] ≠
[N_l*, N_j]` in general), we prove the general `[Fintype ι]` statement
`IsSumNormal.isNormalTuple_of_commute_imagPart` via Gaussian heat-semigroup smoothing along the
commuting self-adjoint operators `(realPart (T j) : H →L[ℂ] H)`, while keeping the paper's
Fuglede–Putnam base argument for `k = 1` (`Fin 2`).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open Filter MeasureTheory Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Real

/-! ### 1. Equation (2.24) and Cartesian Commutator Identities -/

section CoroPutnam

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Equation `(2.24)` (`sum-hyponormality.tex:473–475`): self-commutator expansion of
`A + i • B`. -/
theorem selfCommutator_add_I_smul (A B : H →L[ℂ] H) :
    selfCommutator (A + Complex.I • B) =
      selfCommutator A + selfCommutator B +
        Complex.I • (opCommutator A.adjoint B - opCommutator B.adjoint A) := by
  simpa [selfCommutator_def] using opCommutator_add_I_smul_adjoint A B A B

private lemma selfCommutator_fin_two_eq_tupleCommutator (T : Fin 2 → H →L[ℂ] H)
    (hIm : ∀ j l, opCommutator (T j).adjoint (T l) = opCommutator (T l).adjoint (T j)) :
    selfCommutator (T 0 + Complex.I • T 1) = tupleCommutator T := by
  rw [selfCommutator_add_I_smul, hIm 0 1, sub_self, smul_zero, add_zero, tupleCommutator_def,
    Fin.sum_univ_two]

omit [CompleteSpace H] in
private lemma opCommutator_neg_right (A B : H →L[ℂ] H) :
    opCommutator A (-B) = -opCommutator A B := by
  simp [opCommutator_def]; abel

private lemma commute_realPart_and_opCommutator_imagPart {ι : Type*} {T : ι → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T)
    (hIm : ∀ j l,
      Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H)) :
    (∀ j l, Commute (realPart (T j) : H →L[ℂ] H) (realPart (T l) : H →L[ℂ] H)) ∧
      (∀ j l, opCommutator (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H) =
        opCommutator (realPart (T l) : H →L[ℂ] H) (imaginaryPart (T j) : H →L[ℂ] H)) ∧
      (∀ j, selfCommutator (T j) =
        (2 * Complex.I) •
          opCommutator (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T j) : H →L[ℂ] H)) := by
  have hadj_sym (j l : ι) :
      opCommutator (T j).adjoint (T l) = opCommutator (T l).adjoint (T j) :=
    (commute_imaginaryPart_iff_of_isCommutingTuple hT j l).mp (hIm j l)
  have hadj_comm (j l : ι) : opCommutator (T j).adjoint (T l).adjoint = 0 := by
    simpa [ContinuousLinearMap.tupleAdjoint_apply] using
      opCommutator_eq_zero_of_isCommutingTuple
        ((ContinuousLinearMap.isCommutingTuple_tupleAdjoint_iff T).mpr hT) j l
  have hre_comm (j l : ι) :
      Commute (realPart (T j) : H →L[ℂ] H) (realPart (T l) : H →L[ℂ] H) := by
    rw [← opCommutator_eq_zero_iff_commute, realPart_coe_eq_half_add, realPart_coe_eq_half_add,
      opCommutator_smul_left, opCommutator_smul_right, opCommutator_add_left,
      opCommutator_add_right, opCommutator_add_right,
      opCommutator_eq_zero_of_isCommutingTuple hT j l,
      hadj_comm j l, opCommutator_swap (T l).adjoint (T j), hadj_sym l j]
    simp
  have hxy (j l : ι) :
      (2 * Complex.I) •
          opCommutator (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H) =
        opCommutator (T j).adjoint (T l) := by
    have hcoeff : (2 * Complex.I) * 2⁻¹ * (2 * Complex.I)⁻¹ * (2 : ℂ) = 1 := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero; field_simp
    have h2 : opCommutator (T j).adjoint (T l) + opCommutator (T j).adjoint (T l) =
        (2 : ℂ) • opCommutator (T j).adjoint (T l) := by
      rw [two_smul ℂ]
    rw [realPart_coe_eq_half_add, imaginaryPart_coe_eq_inv_two_mul_I_sub,
      opCommutator_smul_left, opCommutator_smul_right, opCommutator_sub_right,
      opCommutator_add_left, opCommutator_add_left, opCommutator_eq_zero_of_isCommutingTuple hT j l,
      hadj_comm j l, opCommutator_swap (T l).adjoint (T j), hadj_sym l j, zero_add, add_zero,
      sub_neg_eq_add, h2, smul_smul, smul_smul, smul_smul, hcoeff, one_smul]
  refine ⟨hre_comm, fun j l ↦ ?_, fun j ↦ ?_⟩
  · have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact smul_right_injective (H →L[ℂ] H) h2I
      ((hxy j l).trans ((hadj_sym j l).trans (hxy l j).symm))
  · rw [selfCommutator_def, ← hxy j j]

omit [CompleteSpace H] in
private lemma sum_opCommutator_right {ι : Type*} [Fintype ι] (A : H →L[ℂ] H)
    (f : ι → H →L[ℂ] H) :
    ∑ j : ι, opCommutator A (f j) = opCommutator A (∑ j : ι, f j) := by
  simp_rw [opCommutator_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_double_opCommutator_realPart_imagPart_eq_zero {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumNormal T)
    (hIm : ∀ j l,
      Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H)) (k : ι) :
    ∑ j : ι, opCommutator (realPart (T j) : H →L[ℂ] H)
        (opCommutator (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T k) : H →L[ℂ] H)) =
      0 := by
  rcases isSumNormal_iff.mp hT with ⟨hT_comm, hT_zero⟩
  obtain ⟨hre_comm, hxy_sym, hsc⟩ := commute_realPart_and_opCommutator_imagPart hT_comm hIm
  have hsum_xy :
      ∑ j : ι, opCommutator (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T j) : H →L[ℂ] H) = 0 := by
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    apply smul_right_injective (H →L[ℂ] H) h2I
    dsimp only
    rw [smul_zero, Finset.smul_sum]
    calc ∑ j : ι, (2 * Complex.I) •
            opCommutator (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T j) : H →L[ℂ] H)
        = ∑ j : ι, selfCommutator (T j) := Finset.sum_congr rfl fun j _ ↦ (hsc j).symm
      _ = tupleCommutator T := (tupleCommutator_def T).symm
      _ = 0 := hT_zero
  have hterm (j : ι) :
      opCommutator (realPart (T j) : H →L[ℂ] H)
          (opCommutator (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T k) : H →L[ℂ] H)) =
        opCommutator (realPart (T k) : H →L[ℂ] H)
          (opCommutator (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T j) : H →L[ℂ] H)) := by
    rw [hxy_sym j k]
    have hjac := opCommutator_jacobi (realPart (T j) : H →L[ℂ] H) (realPart (T k) : H →L[ℂ] H)
      (imaginaryPart (T j) : H →L[ℂ] H)
    have hc0 : opCommutator (realPart (T j) : H →L[ℂ] H) (realPart (T k) : H →L[ℂ] H) = 0 :=
      (opCommutator_eq_zero_iff_commute _ _).mpr (hre_comm j k)
    rw [hc0, opCommutator_zero_right, add_zero,
      opCommutator_swap (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T j) : H →L[ℂ] H),
      opCommutator_neg_right, ← sub_eq_add_neg] at hjac
    exact sub_eq_zero.mp hjac
  simp_rw [hterm]
  rw [sum_opCommutator_right, hsum_xy, opCommutator_zero_right]

/-! ### 2. Gaussian Heat-Semigroup Smoothing and Normality Theorem -/

private lemma summable_expSeries_clm {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (x : E) : Summable fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • x ^ n := by
  have hbd : ∀ n : ℕ,
      ‖(Nat.factorial n : ℂ)⁻¹ • x ^ n‖ ≤
        max 1 ‖(1 : E)‖ * (‖x‖ ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    cases n with
    | zero => simp
    | succ m =>
      have hpow : ‖x ^ (m + 1)‖ ≤ ‖x‖ ^ (m + 1) := norm_pow_le' x m.succ_pos
      calc (Nat.factorial (m + 1) : ℝ)⁻¹ * ‖x ^ (m + 1)‖
          ≤ (Nat.factorial (m + 1) : ℝ)⁻¹ * ‖x‖ ^ (m + 1) := by gcongr
        _ = 1 * (‖x‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by ring
        _ ≤ max 1 ‖(1 : E)‖ * (‖x‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
            gcongr; exact le_max_left _ _
  exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖x‖).mul_left _) hbd

private lemma summable_expSeries_clm_real {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (x : E) : Summable fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • x ^ n := by
  have hbd : ∀ n : ℕ,
      ‖(Nat.factorial n : ℝ)⁻¹ • x ^ n‖ ≤
        max 1 ‖(1 : E)‖ * (‖x‖ ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    cases n with
    | zero => simp
    | succ m =>
      have hpow : ‖x ^ (m + 1)‖ ≤ ‖x‖ ^ (m + 1) := norm_pow_le' x m.succ_pos
      calc (Nat.factorial (m + 1) : ℝ)⁻¹ * ‖x ^ (m + 1)‖
          ≤ (Nat.factorial (m + 1) : ℝ)⁻¹ * ‖x‖ ^ (m + 1) := by gcongr
        _ = 1 * (‖x‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by ring
        _ ≤ max 1 ‖(1 : E)‖ * (‖x‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
            gcongr; exact le_max_left _ _
  exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖x‖).mul_left _) hbd

private lemma leftMulOp_pow_apply {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (B : E) : ∀ (n : ℕ) (Y : E), ((ContinuousLinearMap.mul ℂ E B) ^ n) Y = B ^ n * Y
  | 0, Y => by simp
  | n + 1, Y => by
      rw [pow_succ', mul_apply_eq_comp, leftMulOp_pow_apply B n Y]
      change B * (B ^ n * Y) = B ^ (n + 1) * Y
      rw [← mul_assoc, pow_succ']

private lemma rightMulOp_pow_apply {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (B : E) : ∀ (n : ℕ) (Y : E), (((ContinuousLinearMap.mul ℂ E).flip B) ^ n) Y = Y * B ^ n
  | 0, Y => by simp
  | n + 1, Y => by
      rw [pow_succ', mul_apply_eq_comp, rightMulOp_pow_apply B n Y]
      change (Y * B ^ n) * B = Y * B ^ (n + 1)
      rw [mul_assoc, pow_succ]

private lemma exp_adOp_apply {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    (B Y : E) :
    NormedSpace.exp (ContinuousLinearMap.mul ℂ E B - (ContinuousLinearMap.mul ℂ E).flip B) Y =
      NormedSpace.exp B * Y * NormedSpace.exp (-B) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  let L : E →L[ℂ] E := ContinuousLinearMap.mul ℂ E B
  let R : E →L[ℂ] E := (ContinuousLinearMap.mul ℂ E).flip B
  have hLR : Commute L R := by
    rw [commute_iff_eq]; ext Z; change B * (Z * B) = (B * Z) * B; rw [mul_assoc]
  change NormedSpace.exp (L - R) Y = _
  rw [sub_eq_add_neg, NormedSpace.exp_add_of_commute hLR.neg_right, mul_apply_eq_comp]
  have hR : NormedSpace.exp (-R) Y = Y * NormedSpace.exp (-B) := by
    have hev : (ContinuousLinearMap.apply ℂ E Y) (NormedSpace.exp (-R)) =
        ((ContinuousLinearMap.mul ℂ E) Y) (NormedSpace.exp (-B)) := by
      simp only [NormedSpace.exp_eq_tsum ℂ]
      rw [(ContinuousLinearMap.apply ℂ E Y).map_tsum (summable_expSeries_clm (-R)),
        (ContinuousLinearMap.mul ℂ E Y).map_tsum (summable_expSeries_clm (-B))]
      refine tsum_congr fun n ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, map_smul, ContinuousLinearMap.mul_apply']
      have hneg : -R = (ContinuousLinearMap.mul ℂ E).flip (-B) := by
        ext Z; change -(Z * B) = Z * (-B); rw [mul_neg]
      rw [hneg, rightMulOp_pow_apply]
    simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_apply'] using hev
  have hL (Z : E) : NormedSpace.exp L Z = NormedSpace.exp B * Z := by
    have hev : (ContinuousLinearMap.apply ℂ E Z) (NormedSpace.exp L) =
        ((ContinuousLinearMap.mul ℂ E).flip Z) (NormedSpace.exp B) := by
      simp only [NormedSpace.exp_eq_tsum ℂ]
      rw [(ContinuousLinearMap.apply ℂ E Z).map_tsum (summable_expSeries_clm L),
        ((ContinuousLinearMap.mul ℂ E).flip Z).map_tsum (summable_expSeries_clm B)]
      refine tsum_congr fun n ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, map_smul,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      rw [leftMulOp_pow_apply]
    simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply'] using hev
  rw [hR, hL, mul_assoc]

private lemma integrable_exp_mul_abs_gaussianReal (c : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (c * |u|)) (ProbabilityTheory.gaussianReal 0 1) := by
  have hdom := (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).add
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-c * u)]
  · rw [abs_of_nonpos hu, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * u)]

private lemma list_prod_eq_mul_erase {M : Type*} [Monoid M] {α : Type*} [DecidableEq α]
    (f : α → M) (hf : ∀ a b, Commute (f a) (f b)) :
    ∀ (a : α) (l : List α), a ∈ l → (l.map f).prod = ((l.erase a).map f).prod * f a
  | _, [], ha => nomatch ha
  | a, b :: tl, ha => by
      by_cases hba : b = a
      · subst hba
        rw [List.erase_cons_head, List.map_cons, List.prod_cons]
        exact Commute.list_prod_right _ _ fun x hx ↦ by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; exact hf b c
      · have hatl : a ∈ tl := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
        simp [hba, list_prod_eq_mul_erase f hf a tl hatl, mul_assoc]

private lemma list_sum_map_smul {R M α : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : R) (f : α → M) :
    ∀ l : List α, (l.map fun j ↦ s • f j).sum = s • (l.map f).sum
  | [] => by simp
  | _ :: tl => by simp [smul_add, list_sum_map_smul s f tl]

private lemma list_prod_norm_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ι → E →L[ℂ] E) (hg : ∀ j Y, ‖g j Y‖ ≤ ‖Y‖) :
    ∀ (l : List ι) (Z : E), ‖((l.map g).prod) Z‖ ≤ ‖Z‖
  | [], Z => by simp
  | hd :: tl, Z => by
      change ‖g hd (((tl.map g).prod) Z)‖ ≤ ‖Z‖
      exact (hg hd _).trans (list_prod_norm_le g hg tl Z)

private lemma list_prod_exp_of_commute {ι B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    [CompleteSpace B] (f : ι → B) (hf : ∀ j k, Commute (f j) (f k)) :
    ∀ l : List ι, (l.map fun j ↦ NormedSpace.exp (f j)).prod = NormedSpace.exp (l.map f).sum
  | [] => by simp
  | hd :: tl => by
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
        list_prod_exp_of_commute f hf tl]
      have hcomm : Commute (f hd) (tl.map f).sum :=
        Commute.list_sum_right _ _ fun x hx ↦ by
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hf hd k
      exact (NormedSpace.exp_add_of_commute hcomm).symm

private lemma tsum_even_add_odd_of_summable_norm {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ℕ → E} (hf_norm : Summable fun n : ℕ ↦ ‖f n‖) :
    (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have hev : Summable (fun k : ℕ ↦ f (2 * k)) :=
    (hf_norm.comp_injective fun _ _ h ↦ by omega).of_norm
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    (hf_norm.comp_injective fun _ _ h ↦ by omega).of_norm
  have hsum : HasSum f ((∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hf_norm, Metric.tendsto_atTop]
    have h12 := hev.hasSum.tendsto_sum_nat.add hodd.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at h12
    have htend := hf_norm.of_norm.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    intro ε hε
    obtain ⟨M, hM⟩ := h12 (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := htend (ε / 2) (half_pos hε)
    have heven : ∀ m : ℕ, ∑ n ∈ Finset.range (2 * m), f n =
        (∑ k ∈ Finset.range m, f (2 * k)) + ∑ k ∈ Finset.range m, f (2 * k + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm,
          Finset.sum_range_succ, Finset.sum_range_succ]; abel
    refine ⟨max (2 * M) (K + 1), fun N hN ↦ ?_⟩
    have hM_le : M ≤ N / 2 := by omega
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · have hm : 2 * m / 2 = m := by omega
      rw [heven m]
      exact (hM m (hm ▸ hM_le)).trans (half_lt_self hε)
    · have hm : (2 * m + 1) / 2 = m := by omega
      rw [Finset.sum_range_succ, heven m, dist_eq_norm]
      have h1 : ‖(∑ k ∈ Finset.range m, f (2 * k)) + (∑ k ∈ Finset.range m, f (2 * k + 1)) -
          ((∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1))‖ < ε / 2 := by
        simpa [dist_eq_norm] using hM m (hm ▸ hM_le)
      have h2 : ‖f (2 * m)‖ < ε / 2 := by simpa [dist_zero_right] using hK (2 * m) (by omega)
      calc ‖(∑ k ∈ Finset.range m, f (2 * k)) + (∑ k ∈ Finset.range m, f (2 * k + 1)) +
              f (2 * m) - ((∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1))‖
          ≤ ‖(∑ k ∈ Finset.range m, f (2 * k)) + (∑ k ∈ Finset.range m, f (2 * k + 1)) -
              ((∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1))‖ + ‖f (2 * m)‖ := by
            simpa [add_sub_right_comm] using norm_add_le _ _
        _ < ε := by linarith
  exact hsum.tsum_eq

private lemma integrable_gaussianPDFReal_smul_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (D₀ : E →L[ℂ] E) (A : E) (δ σ : ℝ)
    (hbound : ∀ t : ℝ, ‖NormedSpace.exp (t • D₀) A‖ ≤ ‖A‖) :
    Integrable (fun v : ℝ ↦
      ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) • NormedSpace.exp ((σ * v : ℝ) • D₀) A)
      volume := by
  refine (((ProbabilityTheory.integrable_gaussianPDFReal 0 1).comp_sub_right δ).const_mul
    ‖A‖).mono' ?_ (ae_of_all _ fun v ↦ ?_)
  · have hpdf : Continuous fun v : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) := by
      simp only [ProbabilityTheory.gaussianPDFReal_def]; fun_prop
    have hexp : Continuous fun v : ℝ ↦ NormedSpace.exp ((σ * v : ℝ) • D₀) A :=
      (ContinuousLinearMap.apply ℂ E A).continuous.comp
        ((NormedSpace.contDiff_exp ℝ (A := E →L[ℂ] E) (k := 0)).continuous.comp
          ((continuous_const.mul continuous_id).smul continuous_const))
    exact (hpdf.smul hexp).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
    exact (mul_le_mul_of_nonneg_left (hbound _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).trans_eq (mul_comm _ _)

private lemma gaussian_l1_shift_tendsto (h : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ v : ℝ,
      |ProbabilityTheory.gaussianPDFReal 0 1 (v - h / Real.sqrt (2 * ((n : ℝ) + 1))) -
        ProbabilityTheory.gaussianPDFReal 0 1 v| ∂volume) atTop (𝓝 0) := by
  let δseq : ℕ → ℝ := fun n ↦ h / Real.sqrt (2 * ((n : ℝ) + 1))
  have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt ((max b 0) ^ 2)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : (max b 0) ^ 2 ≤ 2 * ((n : ℝ) + 1) := by
        have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; nlinarith
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt (2 * ((n : ℝ) + 1)) := Real.sqrt_le_sqrt h1)
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 2)
  let bound : ℝ → ℝ := fun v ↦ 2 * c₀ * Real.exp (-(1 / 4 : ℝ) * v ^ 2)
  have hpdf_le (d v : ℝ) (hd : |d| ≤ 1) :
      ProbabilityTheory.gaussianPDFReal 0 1 (v - d) ≤ c₀ * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    have hd2 : d ^ 2 ≤ 1 := by have h1 := abs_le.mp hd; nlinarith
    have hsq : -(v - d) ^ 2 / 2 ≤ 1 / 2 + -(1 / 4 : ℝ) * v ^ 2 := by
      have h_est : v ^ 2 / 2 - d ^ 2 ≤ (v - d) ^ 2 := by nlinarith [sq_nonneg (v - 2 * d)]
      linarith
    have hexp : Real.exp (-(v - d) ^ 2 / 2) ≤
        Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hsq
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v - d) ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) := by gcongr
      _ = c₀ * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by ring
  have hcont_pdf : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def]; fun_prop
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (fun v : ℝ ↦
      |ProbabilityTheory.gaussianPDFReal 0 1 (v - δseq n) -
        ProbabilityTheory.gaussianPDFReal 0 1 v|) volume :=
    Eventually.of_forall fun n ↦
      ((hcont_pdf.comp (continuous_id.sub continuous_const)).sub
        hcont_pdf).abs.aestronglyMeasurable
  have hbd : ∀ᶠ n : ℕ in atTop, ∀ᵐ v ∂volume,
      ‖|ProbabilityTheory.gaussianPDFReal 0 1 (v - δseq n) -
        ProbabilityTheory.gaussianPDFReal 0 1 v|‖ ≤ bound v := by
    filter_upwards [(tendsto_order.mp hδ_tend.abs).2 1 (by simp)] with n hn
    refine ae_of_all _ fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := hpdf_le (δseq n) v hn.le
    have h2 : ProbabilityTheory.gaussianPDFReal 0 1 v ≤
        c₀ * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by simpa using hpdf_le 0 v (by norm_num)
    have hp1 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 (v - δseq n)
    have hp2 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 v
    calc |ProbabilityTheory.gaussianPDFReal 0 1 (v - δseq n) -
          ProbabilityTheory.gaussianPDFReal 0 1 v|
        ≤ ProbabilityTheory.gaussianPDFReal 0 1 (v - δseq n) +
          ProbabilityTheory.gaussianPDFReal 0 1 v :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg hp1, abs_of_nonneg hp2])
      _ ≤ bound v := by dsimp [bound]; linarith
  have hint_bd : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (2 * c₀)
  have hlim : ∀ᵐ v ∂volume, Tendsto (fun n : ℕ ↦
      |ProbabilityTheory.gaussianPDFReal 0 1 (v - δseq n) -
        ProbabilityTheory.gaussianPDFReal 0 1 v|) atTop (𝓝 (0 : ℝ)) :=
    ae_of_all _ fun v ↦ by
      have hsub : Tendsto (fun n : ℕ ↦ v - δseq n) atTop (𝓝 v) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hδ_tend
      have h1 : Tendsto (fun n : ℕ ↦ ProbabilityTheory.gaussianPDFReal 0 1 (v - δseq n)) atTop
          (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 v)) :=
        hcont_pdf.continuousAt.tendsto.comp hsub
      simpa only [sub_self, abs_zero] using
        (h1.sub (tendsto_const_nhds (x := ProbabilityTheory.gaussianPDFReal 0 1 v))).abs
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence bound hmeas hbd hint_bd hlim

private lemma gaussian_smoother_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D₀ : E →L[ℂ] E) (s : ℝ) (hs : 0 ≤ s) (Y : E) :
    NormedSpace.exp (s • D₀ ^ 2) Y =
      ∫ u : ℝ, NormedSpace.exp ((Real.sqrt (2 * s) * u : ℝ) • D₀) Y ∂
        (ProbabilityTheory.gaussianReal 0 1) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  let σ : ℝ := Real.sqrt (2 * s)
  let μ := ProbabilityTheory.gaussianReal 0 1
  let F : ℕ → ℝ → E := fun n u ↦ ((Nat.factorial n : ℝ)⁻¹ * (σ * u) ^ n) • ((D₀ ^ n) Y)
  have hsum_F (u : ℝ) : NormedSpace.exp ((σ * u : ℝ) • D₀) Y = ∑' n : ℕ, F n u := by
    have hsumm : Summable fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ * (σ * u) ^ n) • (D₀ ^ n) := by
      simpa only [smul_pow, smul_smul] using summable_expSeries_clm_real ((σ * u : ℝ) • D₀)
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    have heq : (∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ • ((σ * u : ℝ) • D₀) ^ n) =
        ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹ * (σ * u) ^ n) • (D₀ ^ n) :=
      tsum_congr fun n ↦ by rw [smul_pow, smul_smul]
    rw [heq]
    exact (ContinuousLinearMap.apply ℂ E Y).map_tsum hsumm
  let C : ℝ := σ * ‖D₀‖
  have hF_dom (n : ℕ) (u : ℝ) : ‖F n u‖ ≤ (‖Y‖ * (2⁻¹ : ℝ) ^ n) * Real.exp (2 * C * |u|) := by
    have hpow : ‖(D₀ ^ n) Y‖ ≤ ‖D₀‖ ^ n * ‖Y‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      cases n with
      | zero => exact ContinuousLinearMap.norm_id_le
      | succ m => exact norm_pow_le' D₀ m.succ_pos
    have hfac := Real.pow_div_factorial_le_exp (2 * C * |u|) (by positivity) n
    calc ‖F n u‖ = |(Nat.factorial n : ℝ)⁻¹ * (σ * u) ^ n| * ‖(D₀ ^ n) Y‖ := by simp [F, norm_smul]
      _ ≤ ((Nat.factorial n : ℝ)⁻¹ * (σ * |u|) ^ n) * (‖D₀‖ ^ n * ‖Y‖) := by
          rw [abs_mul, abs_inv, Nat.abs_cast, abs_pow, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ‖Y‖ * (2⁻¹ : ℝ) ^ n * ((2 * C * |u|) ^ n / (Nat.factorial n : ℝ)) := by
          have h2 : (2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
          simp only [C, mul_pow, div_eq_mul_inv]
          calc (Nat.factorial n : ℝ)⁻¹ * (σ ^ n * |u| ^ n) * (‖D₀‖ ^ n * ‖Y‖)
              = ‖Y‖ * ((Nat.factorial n : ℝ)⁻¹ * (σ ^ n * ‖D₀‖ ^ n * |u| ^ n)) * 1 := by ring
            _ = ‖Y‖ * ((Nat.factorial n : ℝ)⁻¹ * (σ ^ n * ‖D₀‖ ^ n * |u| ^ n)) *
                ((2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [h2]
            _ = ‖Y‖ * (2⁻¹ : ℝ) ^ n * (2 ^ n * (σ ^ n * ‖D₀‖ ^ n) * |u| ^ n *
                (Nat.factorial n : ℝ)⁻¹) := by ring
      _ ≤ ‖Y‖ * (2⁻¹ : ℝ) ^ n * Real.exp (2 * C * |u|) := by gcongr
  have hint_F (n : ℕ) : Integrable (F n) μ :=
    ((integrable_exp_mul_abs_gaussianReal (2 * C)).const_mul _).mono'
      ((Continuous.smul (continuous_const.mul ((continuous_const.mul continuous_id).pow n))
        continuous_const).aestronglyMeasurable)
      (ae_of_all _ (hF_dom n))
  have hgeom : Summable fun n : ℕ ↦ (‖Y‖ * ∫ u, Real.exp (2 * C * |u|) ∂μ) * (2⁻¹ : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsum_int : Summable fun n : ℕ ↦ ∫ u, ‖F n u‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hgeom
    calc ∫ u, ‖F n u‖ ∂μ
        ≤ ∫ u, (‖Y‖ * (2⁻¹ : ℝ) ^ n) * Real.exp (2 * C * |u|) ∂μ :=
          integral_mono (hint_F n).norm ((integrable_exp_mul_abs_gaussianReal (2 * C)).const_mul _)
            (hF_dom n)
      _ = (‖Y‖ * ∫ u, Real.exp (2 * C * |u|) ∂μ) * (2⁻¹ : ℝ) ^ n := by
          rw [integral_const_mul]; ring
  have heq_int : (∫ u : ℝ, NormedSpace.exp ((σ * u : ℝ) • D₀) Y ∂μ) =
      ∑' n : ℕ, ∫ u : ℝ, F n u ∂μ := by
    simp_rw [hsum_F]; exact (integral_tsum_of_summable_integral_norm hint_F hsum_int).symm
  have heval_n (n : ℕ) :
      (∫ u : ℝ, F n u ∂μ) =
        ((Nat.factorial n : ℝ)⁻¹ * σ ^ n * ∫ u : ℝ, u ^ n ∂μ) • ((D₀ ^ n) Y) := by
    have hsm : F n = fun u ↦ (((Nat.factorial n : ℝ)⁻¹ * σ ^ n) * u ^ n) • ((D₀ ^ n) Y) := by
      ext u; simp only [F, mul_pow]; ring_nf
    rw [hsm, integral_smul_const, integral_const_mul, mul_assoc]
  have hsumm_norm : Summable fun n : ℕ ↦ ‖∫ u : ℝ, F n u ∂μ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _)
      hsum_int
  rw [heq_int, tsum_even_add_odd_of_summable_norm hsumm_norm]
  have hodd (k : ℕ) : (∫ u : ℝ, F (2 * k + 1) u ∂μ) = 0 := by
    rw [heval_n (2 * k + 1), ProbabilityTheory.integral_pow_gaussianReal_zero_one_odd k,
      mul_zero, zero_smul]
  have heven (k : ℕ) :
      (∫ u : ℝ, F (2 * k) u ∂μ) = (Nat.factorial k : ℝ)⁻¹ • (((s • D₀ ^ 2) ^ k) Y) := by
    rw [heval_n (2 * k), ProbabilityTheory.integral_pow_gaussianReal_zero_one_even k]
    have hσ_pow : σ ^ (2 * k) = 2 ^ k * s ^ k := by
      rw [pow_mul, Real.sq_sqrt (by positivity), mul_pow]
    have hcoef : (Nat.factorial (2 * k) : ℝ)⁻¹ * σ ^ (2 * k) *
        ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) =
        (Nat.factorial k : ℝ)⁻¹ * s ^ k := by
      rw [hσ_pow]
      have h1 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      have h3 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    rw [hcoef, smul_pow, smul_apply, smul_smul, ← pow_mul]
  simp_rw [hodd, tsum_zero, add_zero, heven]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  change (ContinuousLinearMap.apply ℂ E Y)
    (∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ • (s • D₀ ^ 2) ^ n) = _
  rw [(ContinuousLinearMap.apply ℂ E Y).map_tsum (summable_expSeries_clm_real (s • D₀ ^ 2))]
  rfl

private lemma commute_of_sum_double_opCommutator_eq_zero {ι : Type*} [Fintype ι]
    {X : ι → H →L[ℂ] H} (hX_sa : ∀ j, IsSelfAdjoint (X j))
    (hX_comm : ∀ j k, Commute (X j) (X k)) {A : H →L[ℂ] H}
    (hsum : ∑ j, opCommutator (X j) (opCommutator (X j) A) = 0) (j₀ : ι) :
    Commute (X j₀) A := by
  classical
  let E := H →L[ℂ] H
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  let ad (B : E) : E →L[ℂ] E :=
    ContinuousLinearMap.mul ℂ E B - (ContinuousLinearMap.mul ℂ E).flip B
  let D : ι → E →L[ℂ] E := fun j ↦ ad (Complex.I • X j)
  have hD_apply (j : ι) (Y : E) : D j Y = Complex.I • opCommutator (X j) Y := by
    calc D j Y = (Complex.I • X j) * Y - Y * (Complex.I • X j) := rfl
      _ = opCommutator (Complex.I • X j) Y := (opCommutator_def _ _).symm
      _ = Complex.I • opCommutator (X j) Y := opCommutator_smul_left Complex.I (X j) Y
  have hD_comm : ∀ j k, Commute (D j) (D k) := fun j k ↦ by
    rw [commute_iff_eq]; ext Y x
    have hjac := opCommutator_jacobi (X j) (X k) Y
    have hc0 : opCommutator (X j) (X k) = 0 :=
      (opCommutator_eq_zero_iff_commute _ _).mpr (hX_comm j k)
    rw [hc0, opCommutator_zero_right, add_zero, opCommutator_swap (X j) Y,
      opCommutator_neg_right, ← sub_eq_add_neg] at hjac
    have heq : opCommutator (X j) (opCommutator (X k) Y) =
        opCommutator (X k) (opCommutator (X j) Y) := sub_eq_zero.mp hjac
    have h1 : D j (D k Y) = Complex.I • opCommutator (X j) (Complex.I • opCommutator (X k) Y) := by
      rw [hD_apply, hD_apply]
    have h2 : D k (D j Y) = Complex.I • opCommutator (X k) (Complex.I • opCommutator (X j) Y) := by
      rw [hD_apply, hD_apply]
    have heq2 : D j (D k Y) = D k (D j Y) := by
      rw [h1, h2, opCommutator_smul_right, opCommutator_smul_right, heq]
    exact congrArg (fun Z : E ↦ Z x) heq2
  have hU_norm (j : ι) (t : ℝ) : ‖NormedSpace.exp (((t : ℂ) * Complex.I) • X j)‖ ≤ 1 := by
    set U : E := NormedSpace.exp (((t : ℂ) * Complex.I) • X j)
    have hstar : star U = NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • X j) := by
      rw [NormedSpace.star_exp, star_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I, (hX_sa j).star_eq]
      congr 2; push_cast; ring
    have hunit : star U * U = 1 := by
      have harg1 : (((-t : ℝ) : ℂ) * Complex.I) • X j = (-t : ℂ) • (Complex.I • X j) := by
        push_cast; rw [← smul_smul]
      have harg2 : ((t : ℂ) * Complex.I) • X j = (t : ℂ) • (Complex.I • X j) :=
        (smul_smul _ _ _).symm
      rw [hstar, harg1]
      dsimp [U]
      rw [harg2, ← NormedSpace.exp_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hunit]; exact ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg U]
  have hD_exp_norm (j : ι) (t : ℝ) (Y : E) : ‖NormedSpace.exp ((t : ℝ) • D j) Y‖ ≤ ‖Y‖ := by
    have h1 : (t : ℝ) • D j = ad (((t : ℂ) * Complex.I) • X j) := by
      refine ContinuousLinearMap.ext fun Z ↦ ?_
      rw [smul_apply, hD_apply, ← Complex.coe_smul, smul_smul, ← opCommutator_smul_left]
      exact opCommutator_def _ _
    have hneg_arg : -(((t : ℂ) * Complex.I) • X j) = (((-t : ℝ) : ℂ) * Complex.I) • X j := by
      push_cast; rw [neg_mul, neg_smul]
    rw [h1, exp_adOp_apply, hneg_arg]
    calc ‖NormedSpace.exp (((t : ℂ) * Complex.I) • X j) * Y *
          NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • X j)‖
        ≤ ‖NormedSpace.exp (((t : ℂ) * Complex.I) • X j)‖ * ‖Y‖ *
          ‖NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • X j)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖Y‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hU_norm j t) (norm_nonneg Y))
          (hU_norm j (-t)) (norm_nonneg _) (by positivity)
      _ = ‖Y‖ := by ring
  let G (s : ℝ) (j : ι) : E →L[ℂ] E := NormedSpace.exp (s • D j ^ 2)
  have hG_norm (s : ℝ) (hs : 0 ≤ s) (j : ι) (Y : E) : ‖G s j Y‖ ≤ ‖Y‖ := by
    rw [show G s j Y = NormedSpace.exp (s • D j ^ 2) Y from rfl,
      gaussian_smoother_eq_exp (D j) s hs Y]
    have hint : Integrable (fun u : ℝ ↦ NormedSpace.exp ((Real.sqrt (2 * s) * u : ℝ) • D j) Y)
        (ProbabilityTheory.gaussianReal 0 1) := by
      refine (integrable_const ‖Y‖).mono' ?_ (ae_of_all _ fun u ↦ hD_exp_norm j _ Y)
      have hcont : Continuous fun u : ℝ ↦ NormedSpace.exp ((Real.sqrt (2 * s) * u : ℝ) • D j) Y :=
        (ContinuousLinearMap.apply ℂ E Y).continuous.comp
          ((NormedSpace.contDiff_exp ℝ (A := E →L[ℂ] E) (k := 0)).continuous.comp
            ((continuous_const.mul continuous_id).smul continuous_const))
      exact hcont.aestronglyMeasurable
    calc ‖∫ u : ℝ, NormedSpace.exp ((Real.sqrt (2 * s) * u : ℝ) • D j) Y ∂
          (ProbabilityTheory.gaussianReal 0 1)‖
        ≤ ∫ u : ℝ, ‖NormedSpace.exp ((Real.sqrt (2 * s) * u : ℝ) • D j) Y‖ ∂
          (ProbabilityTheory.gaussianReal 0 1) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, ‖Y‖ ∂(ProbabilityTheory.gaussianReal 0 1) :=
          integral_mono hint.norm (integrable_const ‖Y‖) fun u ↦ hD_exp_norm j _ Y
      _ = ‖Y‖ := by simp
  have hG_comm (s : ℝ) (j k : ι) : Commute (G s j) (G s k) :=
    (((hD_comm j k).pow_left 2).pow_right 2).smul_left s |>.smul_right s |>.exp
  have hsum_D2_A : (∑ j : ι, D j ^ 2) A = 0 := by
    have hterm (j : ι) :
        (D j ^ 2) A = (-1 : ℂ) • opCommutator (X j) (opCommutator (X j) A) := by
      rw [sq]
      change D j (D j A) = _
      rw [hD_apply, hD_apply, opCommutator_smul_right, smul_smul, Complex.I_mul_I]
    simp only [sum_apply, hterm, ← Finset.smul_sum, hsum, smul_zero]
  let L : List ι := (Finset.univ : Finset ι).toList
  have hL_prod_A (s : ℝ) : ((L.map (G s)).prod) A = A := by
    have hcomm_s : ∀ j k : ι, Commute (s • D j ^ 2) (s • D k ^ 2) := fun j k ↦
      (((hD_comm j k).pow_left 2).pow_right 2).smul_left s |>.smul_right s
    rw [list_prod_exp_of_commute (fun j ↦ s • D j ^ 2) hcomm_s L]
    have hsum_L : (L.map fun j ↦ s • D j ^ 2).sum = s • ∑ j : ι, D j ^ 2 := by
      rw [list_sum_map_smul]
      congr 1
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      simp [L]
    rw [hsum_L, NormedSpace.exp_eq_tsum ℝ]
    let B : E →L[ℂ] E := ∑ j : ι, D j ^ 2
    have hpow_A : ∀ n : ℕ, ((s • B) ^ n) A = if n = 0 then A else 0 := by
      intro n
      induction n with
      | zero => simp
      | succ m _ =>
        rw [pow_succ]
        change ((s • B) ^ m) ((s • B) A) = if m + 1 = 0 then A else 0
        rw [smul_apply, show B A = 0 from hsum_D2_A, smul_zero, map_zero]; simp
    have hsumm : Summable fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • (s • B) ^ n :=
      summable_expSeries_clm_real (s • B)
    change (ContinuousLinearMap.apply ℂ E A)
      (∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ • (s • B) ^ n) = A
    rw [(ContinuousLinearMap.apply ℂ E A).map_tsum hsumm]
    have hterm_A (n : ℕ) :
        (ContinuousLinearMap.apply ℂ E A) ((Nat.factorial n : ℝ)⁻¹ • (s • B) ^ n) =
          if n = 0 then A else 0 := by
      change (Nat.factorial n : ℝ)⁻¹ • (((s • B) ^ n) A) = _
      rw [hpow_A n]; cases n <;> simp
    simp_rw [hterm_A, tsum_ite_eq]
  have hQ_bound (h s : ℝ) (hs : 0 ≤ s) :
      ‖NormedSpace.exp (h • D j₀) A - A‖ ≤
        ‖NormedSpace.exp (h • D j₀) (G s j₀ A) - G s j₀ A‖ := by
    have hsplit : (L.map (G s)).prod = ((L.erase j₀).map (G s)).prod * G s j₀ :=
      list_prod_eq_mul_erase (G s) (hG_comm s) j₀ L (Finset.mem_toList.mpr (Finset.mem_univ j₀))
    let Q : E →L[ℂ] E := ((L.erase j₀).map (G s)).prod
    have hQA : A = Q (G s j₀ A) := by
      calc A = ((L.map (G s)).prod) A := (hL_prod_A s).symm
        _ = Q (G s j₀ A) := by rw [hsplit]; rfl
    have hQ_comm : Commute (NormedSpace.exp (h • D j₀) - 1) Q := by
      refine Commute.sub_left ?_ (Commute.one_left Q)
      change Commute (NormedSpace.exp (h • D j₀)) (((L.erase j₀).map (G s)).prod)
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact (((hD_comm j₀ k).pow_right 2).smul_left h |>.smul_right s).exp
    have hQA_sub : (NormedSpace.exp (h • D j₀) - 1) (Q (G s j₀ A)) =
        NormedSpace.exp (h • D j₀) A - A := by
      rw [sub_apply, one_apply_eq_self, ← hQA]
    have hQ_norm (Z : E) : ‖Q Z‖ ≤ ‖Z‖ := by
      change ‖(((L.erase j₀).map (G s)).prod) Z‖ ≤ ‖Z‖
      exact list_prod_norm_le (G s) (fun j Y ↦ hG_norm s hs j Y) (L.erase j₀) Z
    calc ‖NormedSpace.exp (h • D j₀) A - A‖
        = ‖(NormedSpace.exp (h • D j₀) - 1) (Q (G s j₀ A))‖ := by rw [hQA_sub]
      _ = ‖Q ((NormedSpace.exp (h • D j₀) - 1) (G s j₀ A))‖ := by
          change ‖((NormedSpace.exp (h • D j₀) - 1) * Q) (G s j₀ A)‖ = _
          rw [hQ_comm.eq]; rfl
      _ ≤ ‖(NormedSpace.exp (h • D j₀) - 1) (G s j₀ A)‖ := hQ_norm _
      _ = ‖NormedSpace.exp (h • D j₀) (G s j₀ A) - G s j₀ A‖ := by
          rw [sub_apply, one_apply_eq_self]
  have hshift_bound (h s : ℝ) (hs : 0 < s) :
      ‖NormedSpace.exp (h • D j₀) (G s j₀ A) - G s j₀ A‖ ≤
        ‖A‖ * ∫ v : ℝ, |ProbabilityTheory.gaussianPDFReal 0 1 (v - h / Real.sqrt (2 * s)) -
          ProbabilityTheory.gaussianPDFReal 0 1 v| ∂volume := by
    let σ : ℝ := Real.sqrt (2 * s)
    have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    let δ : ℝ := h / σ
    have h_int_exp : Integrable (fun u : ℝ ↦ NormedSpace.exp ((σ * u : ℝ) • D j₀) A)
        (ProbabilityTheory.gaussianReal 0 1) := by
      refine (integrable_const ‖A‖).mono' ?_ (ae_of_all _ fun u ↦ hD_exp_norm j₀ _ A)
      have hcont : Continuous fun u : ℝ ↦ NormedSpace.exp ((σ * u : ℝ) • D j₀) A :=
        (ContinuousLinearMap.apply ℂ E A).continuous.comp
          ((NormedSpace.contDiff_exp ℝ (A := E →L[ℂ] E) (k := 0)).continuous.comp
            ((continuous_const.mul continuous_id).smul continuous_const))
      exact hcont.aestronglyMeasurable
    have h1 : NormedSpace.exp (h • D j₀) (G s j₀ A) =
        ∫ v : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) •
          NormedSpace.exp ((σ * v : ℝ) • D j₀) A ∂volume := by
      rw [show G s j₀ A = NormedSpace.exp (s • D j₀ ^ 2) A from rfl,
        gaussian_smoother_eq_exp (D j₀) s hs.le A,
        ← (NormedSpace.exp (h • D j₀)).integral_comp_comm h_int_exp]
      have hcomp (u : ℝ) : NormedSpace.exp (h • D j₀) (NormedSpace.exp ((σ * u : ℝ) • D j₀) A) =
          NormedSpace.exp ((h + σ * u : ℝ) • D j₀) A := by
        change (NormedSpace.exp (h • D j₀) * NormedSpace.exp ((σ * u : ℝ) • D j₀)) A = _
        rw [← NormedSpace.exp_add_smul]
      simp_rw [hcomp, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
      rw [integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
      simp_rw [ProbabilityTheory.toReal_gaussianPDF]
      rw [← integral_sub_right_eq_self (μ := volume)
        (fun u ↦ ProbabilityTheory.gaussianPDFReal 0 1 u •
          NormedSpace.exp ((h + σ * u : ℝ) • D j₀) A) δ]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      have hv : h + σ * (v - δ) = σ * v := by simp only [δ]; field_simp [hσ.ne']; ring
      rw [hv]
    have h2 : G s j₀ A =
        ∫ v : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 v •
          NormedSpace.exp ((σ * v : ℝ) • D j₀) A ∂volume := by
      change NormedSpace.exp (s • D j₀ ^ 2) A = _
      rw [gaussian_smoother_eq_exp (D j₀) s hs.le A,
        ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul
          (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
      simp_rw [ProbabilityTheory.toReal_gaussianPDF]; rfl
    have hint1 := integrable_gaussianPDFReal_smul_exp (D j₀) A δ σ (fun t ↦ hD_exp_norm j₀ t A)
    have hint2 := integrable_gaussianPDFReal_smul_exp (D j₀) A 0 σ (fun t ↦ hD_exp_norm j₀ t A)
    simp only [sub_zero] at hint2
    rw [h1, h2, ← integral_sub hint1 hint2]
    have hdiff (v : ℝ) :
        ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) • NormedSpace.exp ((σ * v : ℝ) • D j₀) A -
          ProbabilityTheory.gaussianPDFReal 0 1 v • NormedSpace.exp ((σ * v : ℝ) • D j₀) A =
          (ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) -
            ProbabilityTheory.gaussianPDFReal 0 1 v) • NormedSpace.exp ((σ * v : ℝ) • D j₀) A :=
      (sub_smul _ _ _).symm
    simp_rw [hdiff]
    have hbd_int : Integrable (fun v : ℝ ↦ ‖A‖ * |ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) -
        ProbabilityTheory.gaussianPDFReal 0 1 v|) volume :=
      (((ProbabilityTheory.integrable_gaussianPDFReal 0 1).comp_sub_right δ).sub
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1)).abs.const_mul ‖A‖
    calc ‖∫ v : ℝ, (ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) -
            ProbabilityTheory.gaussianPDFReal 0 1 v) •
            NormedSpace.exp ((σ * v : ℝ) • D j₀) A ∂volume‖
        ≤ ∫ v : ℝ, ‖(ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) -
            ProbabilityTheory.gaussianPDFReal 0 1 v) •
            NormedSpace.exp ((σ * v : ℝ) • D j₀) A‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, ‖A‖ * |ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) -
            ProbabilityTheory.gaussianPDFReal 0 1 v| ∂volume :=
          integral_mono (hint1.sub hint2 |>.congr (ae_of_all _ hdiff)).norm hbd_int fun v ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left (hD_exp_norm j₀ _ A)
              (abs_nonneg _)).trans_eq (mul_comm _ _)
      _ = ‖A‖ * ∫ v : ℝ, |ProbabilityTheory.gaussianPDFReal 0 1 (v - δ) -
            ProbabilityTheory.gaussianPDFReal 0 1 v| ∂volume := integral_const_mul _ _
  have hexp_fix (h : ℝ) : NormedSpace.exp (h • D j₀) A = A := by
    have ht : Tendsto (fun n : ℕ ↦ ‖A‖ * ∫ v : ℝ,
        |ProbabilityTheory.gaussianPDFReal 0 1 (v - h / Real.sqrt (2 * ((n : ℝ) + 1))) -
          ProbabilityTheory.gaussianPDFReal 0 1 v| ∂volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using (gaussian_l1_shift_tendsto h).const_mul ‖A‖
    have hle0 : ‖NormedSpace.exp (h • D j₀) A - A‖ ≤ 0 :=
      ge_of_tendsto ht (Eventually.of_forall fun n : ℕ ↦
        (hQ_bound h ((n : ℝ) + 1) (by positivity)).trans
          (hshift_bound h ((n : ℝ) + 1) (by positivity)))
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
  have hderiv1 : HasDerivAt (fun h : ℝ ↦ NormedSpace.exp (h • D j₀) A) (D j₀ A) 0 := by
    have h0 := ((ContinuousLinearMap.apply ℂ E A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_exp_smul_const (D j₀) (0 : ℝ))
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, zero_smul, NormedSpace.exp_zero, one_mul] using h0
  have hderiv2 : HasDerivAt (fun h : ℝ ↦ NormedSpace.exp (h • D j₀) A) 0 0 :=
    (hasDerivAt_const (0 : ℝ) A).congr_of_eventuallyEq (Eventually.of_forall hexp_fix)
  have hDA0 : D j₀ A = 0 := hderiv1.unique hderiv2
  rw [hD_apply, smul_eq_zero_iff_right Complex.I_ne_zero, opCommutator_eq_zero_iff_commute] at hDA0
  exact hDA0

/-- Every sum-normal finite tuple `T` whose imaginary parts `(imaginaryPart (T j) : H →L[ℂ] H)`
commute pairwise is a normal tuple, proved under standard Lean axioms via Gaussian heat-semigroup
smoothing. -/
theorem IsSumNormal.isNormalTuple_of_commute_imagPart {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumNormal T)
    (hIm : ∀ j l,
      Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H)) :
    IsNormalTuple T := by
  rcases isSumNormal_iff.mp hT with ⟨hT_comm, _⟩
  obtain ⟨hre_comm, _, hsc⟩ := commute_realPart_and_opCommutator_imagPart hT_comm hIm
  refine isNormalTuple_iff_selfCommutator_eq_zero.mpr ⟨hT_comm, fun j ↦ ?_⟩
  have hcomm_j : Commute (realPart (T j) : H →L[ℂ] H) (imaginaryPart (T j) : H →L[ℂ] H) :=
    commute_of_sum_double_opCommutator_eq_zero
      (fun k ↦ isSelfAdjoint_realPart_coe (T k)) hre_comm
      (sum_double_opCommutator_realPart_imagPart_eq_zero hT hIm j) j
  rw [hsc j, (opCommutator_eq_zero_iff_commute _ _).mpr hcomm_j, smul_zero]

/-- Equivalent `[T_j†, T_l] = [T_l†, T_j]` form of `IsSumNormal.isNormalTuple_of_commute_imagPart`.
-/
theorem IsSumNormal.isNormalTuple_of_opCommutator_adjoint_eq {ι : Type*} [Fintype ι]
    {T : ι → H →L[ℂ] H} (hT : IsSumNormal T)
    (hIm : ∀ j l, opCommutator (T j).adjoint (T l) = opCommutator (T l).adjoint (T j)) :
    IsNormalTuple T :=
  hT.isNormalTuple_of_commute_imagPart fun j l ↦
    (commute_imaginaryPart_iff_of_isCommutingTuple (isSumNormal_iff.mp hT).1 j l).mpr (hIm j l)

/-! ### 3. Lemma `\label{coro-Putnam}` (`L477–524`) -/

private lemma isNormalTuple_fin_two_of_isSumNormal {T : Fin 2 → H →L[ℂ] H} (hT : IsSumNormal T)
    (hIm : ∀ j l, opCommutator (T j).adjoint (T l) = opCommutator (T l).adjoint (T j)) :
    IsNormalTuple T := by
  rcases isSumNormal_iff.mp hT with ⟨hT_comm, hT_zero⟩
  have hcomm := (ContinuousLinearMap.isCommutingTuple_iff _).mp hT_comm
  let N : H →L[ℂ] H := T 0 + Complex.I • T 1
  have hN_norm : IsStarNormal N :=
    (isStarNormal_iff_selfCommutator_eq_zero N).mpr
      (by rw [selfCommutator_fin_two_eq_tupleCommutator T hIm, hT_zero])
  have hT_Nadj (j : Fin 2) : Commute (T j) N.adjoint := by
    simpa [ContinuousLinearMap.star_eq_adjoint] using
      hN_norm.commute_star_right ((hcomm j 0).add_right ((hcomm j 1).smul_right Complex.I))
  have hN_adj : N.adjoint = (T 0).adjoint - Complex.I • (T 1).adjoint := by
    simp [N, ← ContinuousLinearMap.star_eq_adjoint, star_add, star_smul, sub_eq_add_neg]
  have hrel (j : Fin 2) :
      opCommutator (T 0).adjoint (T j) = Complex.I • opCommutator (T 1).adjoint (T j) := by
    have hc : opCommutator N.adjoint (T j) = 0 :=
      (opCommutator_eq_zero_iff_commute _ _).mpr (hT_Nadj j).symm
    rwa [hN_adj, opCommutator_sub_left, opCommutator_smul_left, sub_eq_zero] at hc
  have hsa (j l : Fin 2) : IsSelfAdjoint (opCommutator (T j).adjoint (T l)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_opCommutator,
      ContinuousLinearMap.adjoint_adjoint, hIm l j]
  have hzero (j : Fin 2) : selfCommutator (T j) = 0 := by
    fin_cases j <;> dsimp only <;> rw [selfCommutator_def]
    · have hstar := congrArg star (hrel 0)
      rw [(hsa 0 0).star_eq, star_smul, (hsa 1 0).star_eq, Complex.star_def,
        Complex.conj_I, neg_smul, hrel 0] at hstar
      have h2 : (2 : ℂ) • (Complex.I • opCommutator (T 1).adjoint (T 0)) = 0 := by
        rw [two_smul]; nth_rw 2 [hstar]; exact add_neg_cancel _
      rwa [smul_eq_zero_iff_right two_ne_zero, ← hrel 0] at h2
    · have hstar := congrArg star (hrel 1)
      rw [(hsa 0 1).star_eq, star_smul, (hsa 1 1).star_eq, Complex.star_def,
        Complex.conj_I, neg_smul, hrel 1] at hstar
      have h2 : (2 : ℂ) • (Complex.I • opCommutator (T 1).adjoint (T 1)) = 0 := by
        rw [two_smul]; nth_rw 2 [hstar]; exact add_neg_cancel _
      rwa [smul_eq_zero_iff_right two_ne_zero, smul_eq_zero_iff_right Complex.I_ne_zero] at h2
  exact isNormalTuple_iff_selfCommutator_eq_zero.mpr ⟨hT_comm, hzero⟩

/-- **Lemma `\label{coro-Putnam}`** (`sum-hyponormality.tex:477–483`): every sum-normal
`2 ^ k`-tuple (`k ≥ 1`) with pairwise commuting imaginary parts is normal. The `k = 1` base case
follows the paper's Fuglede–Putnam argument, while general `k ≥ 1` follows via the Gaussian
heat-smoother theorem (`IsSumNormal.isNormalTuple_of_commute_imagPart`), bypassing the sign flaw
in the paper's `k ≥ 2` induction (`L518–521`). -/
theorem IsSumNormal.isNormalTuple_pow_two_of_commute_imagPart {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (2 ^ k) → H →L[ℂ] H} (hT : IsSumNormal T)
    (hIm : ∀ j l,
      Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H)) :
    IsNormalTuple T := by
  induction k, hk using Nat.le_induction with
  | base =>
    let e : Fin 2 ≃ Fin (2 ^ 1) := finCongr (pow_one 2).symm
    let T' : Fin 2 → H →L[ℂ] H := T ∘ e
    have hT'_comm : ContinuousLinearMap.IsCommutingTuple T' :=
      (ContinuousLinearMap.isCommutingTuple_iff _).mpr fun j l ↦
        ((ContinuousLinearMap.isCommutingTuple_iff _).mp (isSumNormal_iff.mp hT).1) (e j) (e l)
    have hT'_tc : tupleCommutator T' = tupleCommutator T := by
      rw [tupleCommutator_def, tupleCommutator_def]
      exact Equiv.sum_comp e fun j ↦ selfCommutator (T j)
    have hT'_sn : IsSumNormal T' :=
      isSumNormal_iff.mpr ⟨hT'_comm, hT'_tc.trans (isSumNormal_iff.mp hT).2⟩
    have hN' : IsNormalTuple T' :=
      isNormalTuple_fin_two_of_isSumNormal hT'_sn fun j l ↦
        (commute_imaginaryPart_iff_of_isCommutingTuple hT'_comm j l).mp (hIm (e j) (e l))
    refine isNormalTuple_iff.mpr ⟨(isSumNormal_iff.mp hT).1, fun j ↦ ?_⟩
    simpa [T', e] using (isNormalTuple_iff.mp hN').2 (e.symm j)
  | succ m _ _ =>
    exact hT.isNormalTuple_of_commute_imagPart hIm

/-- Equivalent `[T_j†, T_l] = [T_l†, T_j]` form of Lemma `\label{coro-Putnam}`. -/
theorem IsSumNormal.isNormalTuple_pow_two_of_opCommutator_adjoint_eq {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (2 ^ k) → H →L[ℂ] H} (hT : IsSumNormal T)
    (hIm : ∀ j l, opCommutator (T j).adjoint (T l) = opCommutator (T l).adjoint (T j)) :
    IsNormalTuple T :=
  hT.isNormalTuple_pow_two_of_commute_imagPart hk fun j l ↦
    (commute_imaginaryPart_iff_of_isCommutingTuple (isSumNormal_iff.mp hT).1 j l).mpr (hIm j l)

end CoroPutnam

end Papers.arxiv_2609_19287
