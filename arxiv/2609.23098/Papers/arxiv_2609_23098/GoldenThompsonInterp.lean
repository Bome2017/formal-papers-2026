module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.GoldenThompsonStrip

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Schatten Strip Log-Poisson Interpolation Bound for Ordered Matrix Products

Finite-`k` strip log-Poisson interpolation step for the bounded multi-matrix Golden–Thompson
inequality (Garg–Lee–Song–Srivastava 2018, Theorem 3.4 at Schatten exponent `p = π / 4`) used in
Section 3 (`eq:matrix-gt`) of Oleksii Kachaiev, *"A short operator proof of Hoeffding inequalities
for Markov chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `frobeniusNormSq_le_card_mul_sq_norm`: bound `‖A‖_HS^2 ≤ d * ‖A‖_op^2`.
* `continuous_finset_sum`: continuity of a finite sum of continuous functions.
* `continuous_frobNormSq_stripMatrixProd_right`: continuity of `y ↦ ‖M(1 + i y)‖_HS^2`.
* `trace_pow_stripMatrixProd_inv_nat_le`: for `k ≥ 2`,
  `Re Tr ((M(1 / k)ᴴ * M(1 / k)) ^ k) ≤ ∫ y, ‖M(1 + i y)‖_HS^2 * (k * P₁(1 / k, y)) dy`.

## Source correspondence

* Section 3, Matrix Golden–Thompson interpolation step (`main.tex`,
  lines 678–688): `trace_pow_stripMatrixProd_inv_nat_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open Complex Complex.HadamardThreeLines Filter MeasureTheory Set Topology
open scoped ENNReal Interval Matrix Real
open scoped Matrix.Norms.L2Operator

private abbrev CMat (d : Type*) := Matrix d d ℂ

private lemma entry_norm_le_frobenius {d : Type*} [Fintype d] (A : CMat d) (i j : d) :
    ‖A i j‖ ^ 2 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_def]
  exact (Finset.single_le_sum (f := fun j' ↦ ‖A i j'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i' ↦ ∑ j' : d, ‖A i' j'‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma norm_entry_le_l2_opNorm {d : Type*} [Fintype d] [DecidableEq d]
    (M : CMat d) (i j : d) : ‖M i j‖ ≤ ‖M‖ := by
  have hv := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1 : ℂ))
  have h1 : ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ d)‖ = 1 := by simp
  rw [h1, mul_one] at hv; refine le_trans ?_ hv
  simpa [Matrix.mulVec_single] using PiLp.norm_apply_le
    ((EuclideanSpace.equiv d ℂ).symm (M *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp)) i

private lemma norm_diagonal_le_sum {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    ‖Matrix.diagonal v‖ ≤ ∑ i : d, ‖v i‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun x ↦ ?_
  set y : EuclideanSpace ℂ d :=
    (WithLp.equiv 2 (d → ℂ)).symm ((Matrix.diagonal v) *ᵥ x.ofLp)
  have hy_le : ‖y‖ ≤ ∑ i : d, ‖y.ofLp i‖ := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
  refine hy_le.trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
  change ‖((Matrix.diagonal v) *ᵥ x.ofLp) i‖ ≤ ‖v i‖ * ‖x‖
  rw [Matrix.mulVec_diagonal, norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

/-- Hilbert–Schmidt norm squared is bounded by `d` times the squared `ℓ²` operator norm. -/
theorem frobeniusNormSq_le_card_mul_sq_norm {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) : frobeniusNormSq A ≤ (Fintype.card d : ℝ) * ‖A‖ ^ 2 := by
  rw [frobeniusNormSq_eq_trace_re, Matrix.trace, Complex.re_sum]
  calc ∑ i : d, ((Aᴴ * A).diag i).re
      ≤ ∑ _i : d, ‖Aᴴ * A‖ :=
        Finset.sum_le_sum fun i _ ↦ (Complex.re_le_norm _).trans (norm_entry_le_l2_opNorm _ i i)
    _ = (Fintype.card d : ℝ) * ‖A‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Matrix.l2_opNorm_conjTranspose_mul_self, sq]

private lemma norm_trace_mul_le_frobenius {d : Type*} [Fintype d] (B C : CMat d) :
    ‖(B * C).trace‖ ≤ Real.sqrt (frobeniusNormSq B) * Real.sqrt (frobeniusNormSq Cᴴ) := by
  dsimp [CMat] at B C ⊢
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type (f := fun p : d × d ↦ B p.1 p.2 * C p.2 p.1)]
  have hC : ∑ p : d × d, ‖C p.2 p.1‖ ^ 2 = frobeniusNormSq Cᴴ := by
    rw [Fintype.sum_prod_type, frobeniusNormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [Matrix.conjTranspose_apply]
  refine ((norm_sum_le (Finset.univ : Finset (d × d)) _).trans_eq
    (Finset.sum_congr rfl fun p _ ↦ norm_mul (B p.1 p.2) (C p.2 p.1))).trans ?_
  simpa [Fintype.sum_prod_type, frobeniusNormSq_def, hC] using
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (d × d))
      (fun p ↦ ‖B p.1 p.2‖) (fun p ↦ ‖C p.2 p.1‖)

private lemma norm_cpow_ofReal_nonneg_of_re_pos {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : 0 < z.re) :
    ‖(x : ℂ) ^ z‖ = x ^ z.re := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    simp [hz0, hz.ne']
  · exact Complex.norm_cpow_eq_rpow_re_of_pos hpos z

private lemma exp_integral_log_mul_le {f p : ℝ → ℝ}
    (hf_pos : ∀ t, 0 < f t) (hp_nn : ∀ t, 0 ≤ p t) (hp_int : Integrable p)
    (hp_mass : ∫ t : ℝ, p t = 1) (hfp_int : Integrable (fun t ↦ f t * p t))
    (hlog_int : Integrable (fun t ↦ Real.log (f t) * p t)) :
    Real.exp (∫ t : ℝ, Real.log (f t) * p t) ≤ ∫ t : ℝ, f t * p t := by
  set A : ℝ := ∫ t : ℝ, f t * p t
  have hA_pos : 0 < A := by
    rcases eq_or_lt_of_le (integral_nonneg fun t ↦ mul_nonneg (hf_pos t).le (hp_nn t) : 0 ≤ A) with
      hA0 | hAp
    · exfalso
      have hp0 : p =ᵐ[volume] 0 := ((integral_eq_zero_iff_of_nonneg
        (fun t ↦ mul_nonneg (hf_pos t).le (hp_nn t)) hfp_int).1 hA0.symm).mono fun t ht ↦
        (mul_eq_zero.1 ht).resolve_left (hf_pos t).ne'
      have h0 : ∫ t : ℝ, p t = 0 := by rw [integral_congr_ae hp0, Pi.zero_def, integral_zero]
      linarith
    · exact hAp
  have hle : ∫ t : ℝ, (Real.log (f t) - Real.log A) * p t ≤ ∫ t : ℝ, (f t / A - 1) * p t :=
    integral_mono ((hlog_int.sub (hp_int.const_mul (Real.log A))).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring))
      (((hfp_int.div_const A).sub hp_int).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)) fun t ↦
      mul_le_mul_of_nonneg_right (by
        rw [← Real.log_div (hf_pos t).ne' hA_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos (hf_pos t) hA_pos)) (hp_nn t)
  rw [show ∫ t : ℝ, (Real.log (f t) - Real.log A) * p t =
        (∫ t : ℝ, Real.log (f t) * p t) - Real.log A by
      simp_rw [sub_mul]
      rw [integral_sub hlog_int (hp_int.const_mul _), integral_const_mul, hp_mass, mul_one],
    show ∫ t : ℝ, (f t / A - 1) * p t = 0 by
      simp_rw [sub_mul, div_mul_eq_mul_div, one_mul]
      rw [integral_sub (hfp_int.div_const A) hp_int, integral_div, hp_mass, div_self hA_pos.ne',
        sub_self] ] at hle
  exact (Real.exp_le_exp.2 (by linarith)).trans_eq (Real.exp_log hA_pos)

/-- Continuity of a finite sum of continuous functions into a topological additive monoid. -/
theorem continuous_finset_sum {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the right-boundary squared Frobenius norm `y ↦ ‖M(1 + i y)‖_HS^2`. -/
theorem continuous_frobNormSq_stripMatrixProd_right {d : Type*} [Fintype d] [DecidableEq d]
    {n : ℕ} (H : Fin n → Matrix d d ℂ) :
    Continuous (fun y : ℝ ↦ frobeniusNormSq (stripMatrixProd H (1 + (y : ℂ) * I))) := by
  have hc : Continuous (fun y : ℝ ↦ stripMatrixProd H (1 + (y : ℂ) * I)) :=
    (diffContOnCl_stripMatrixProd H).continuousOn.comp_continuous (by fun_prop) fun y ↦ by
      rw [verticalStrip, closure_preimage_re, closure_Ioo zero_ne_one]; simp
  simp_rw [frobeniusNormSq_def]
  exact continuous_finset_sum Finset.univ
    (fun i (y : ℝ) ↦ ∑ j : d, ‖stripMatrixProd H (1 + (y : ℂ) * I) i j‖ ^ 2) fun i _ ↦
    continuous_finset_sum Finset.univ
      (fun j (y : ℝ) ↦ ‖stripMatrixProd H (1 + (y : ℂ) * I) i j‖ ^ 2) fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hc)).norm.pow 2

/-- For every integer `k ≥ 2`, the `2k`-th Schatten trace of `M(1/k)` is bounded by the
right-boundary Hilbert–Schmidt integral weighted by `k * P₁(1/k, y)`. -/
theorem trace_pow_stripMatrixProd_inv_nat_le {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {n : ℕ} {H : Fin n → Matrix d d ℂ} (hH : ∀ t, (H t).IsHermitian)
    {k : ℕ} (hk : 2 ≤ k) :
    (((stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ))ᴴ *
        stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ)) ^ k).trace.re ≤
      ∫ y : ℝ, frobeniusNormSq (stripMatrixProd H (1 + (y : ℂ) * I)) *
        ((k : ℝ) * stripPoissonKernel₁ (1 / (k : ℝ)) y) := by
  set θ : ℝ := 1 / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hθ : θ ∈ Ioo 0 1 := ⟨div_pos one_pos hk_pos, (div_lt_one hk_pos).2 (by linarith)⟩
  set A : CMat d := stripMatrixProd H (θ : ℂ)
  have hAA : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  set V : Matrix.unitaryGroup d ℂ := hAA.eigenvectorUnitary
  let lam : d → ℝ := hAA.eigenvalues
  have hlam_nn (i : d) : 0 ≤ lam i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i
  let σ : d → ℝ := fun i ↦ Real.sqrt (lam i)
  have hσ_nn (i : d) : 0 ≤ σ i := Real.sqrt_nonneg _
  have hσ_sq (i : d) : σ i ^ 2 = lam i := Real.sq_sqrt (hlam_nn i)
  have hV_star_mul : (V : CMat d)ᴴ * (V : CMat d) = 1 := Unitary.coe_star_mul_self V
  have hV_mul_star : (V : CMat d) * (V : CMat d)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hspec : Aᴴ * A = (V : CMat d) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
      (V : CMat d)ᴴ := by
    have h := hAA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  have hV_conj (a b : d → ℂ) :
      ((V : CMat d) * Matrix.diagonal a * (V : CMat d)ᴴ) *
        ((V : CMat d) * Matrix.diagonal b * (V : CMat d)ᴴ) =
      (V : CMat d) * Matrix.diagonal (fun i ↦ a i * b i) * (V : CMat d)ᴴ := by
    calc ((V : CMat d) * Matrix.diagonal a * (V : CMat d)ᴴ) *
          ((V : CMat d) * Matrix.diagonal b * (V : CMat d)ᴴ)
        = (V : CMat d) * Matrix.diagonal a * ((V : CMat d)ᴴ * (V : CMat d)) *
            Matrix.diagonal b * (V : CMat d)ᴴ := by simp only [mul_assoc]
      _ = (V : CMat d) * Matrix.diagonal (fun i ↦ a i * b i) * (V : CMat d)ᴴ := by
          rw [hV_star_mul, mul_one, mul_assoc (V : CMat d) (Matrix.diagonal a),
            Matrix.diagonal_mul_diagonal]
  let expFn : ℂ → ℂ := fun w ↦ (k : ℂ) * (2 - w) - 1
  have hexpFn_re (w : ℂ) : (expFn w).re = (k : ℝ) * (2 - w.re) - 1 := by
    simp [expFn, mul_re, sub_re]
  have hexpFn_pos {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) : 0 < (expFn w).re := by
    rw [hexpFn_re]; nlinarith [hw.1, hw.2]
  let D : ℂ → CMat d := fun w ↦ Matrix.diagonal (fun i ↦ (σ i : ℂ) ^ expFn w)
  let Y : ℂ → CMat d := fun w ↦ (V : CMat d) * D w * (V : CMat d)ᴴ * Aᴴ
  let g : ℂ → ℂ := fun w ↦ (stripMatrixProd H w * Y w).trace
  -- 1. Value at w = θ
  have hexpFn_θ : expFn (θ : ℂ) = ((2 * k - 2 : ℕ) : ℂ) := by
    rw [show expFn (θ : ℂ) = (((k : ℝ) * (2 - θ) - 1 : ℝ) : ℂ) by dsimp [expFn, θ]; push_cast; ring,
      show (k : ℝ) * (2 - θ) - 1 = ((2 * k - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; dsimp [θ]; field_simp; ring,
      Complex.ofReal_natCast]
  have hD_θ : D (θ : ℂ) = Matrix.diagonal (fun i ↦ (lam i : ℂ) ^ (k - 1)) := by
    ext i j; simp only [D, Matrix.diagonal_apply]; split_ifs with hij
    · subst hij
      rw [hexpFn_θ, Complex.cpow_natCast, show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul,
        ← Complex.ofReal_pow, hσ_sq]
    · rfl
  have hpow_mat : ∀ m : ℕ, (Aᴴ * A) ^ (m + 1) = (V : CMat d) *
      Matrix.diagonal (fun i ↦ (lam i : ℂ) ^ (m + 1)) * (V : CMat d)ᴴ := by
    intro m; induction m with
    | zero => simp [hspec]
    | succ m ih => rw [pow_succ, ih, hspec, hV_conj]; simp only [pow_succ]
  have hg_θ : g (θ : ℂ) = (((Aᴴ * A) ^ k).trace) := by
    have h1 : g (θ : ℂ) = ((Aᴴ * A) * ((V : CMat d) * D (θ : ℂ) * (V : CMat d)ᴴ)).trace := by
      dsimp [g, A, Y]; rw [← mul_assoc (stripMatrixProd H (θ : ℂ)), ← mul_assoc,
        Matrix.trace_mul_cycle]; simp only [mul_assoc]
    rw [h1]; nth_rw 1 [hspec]
    rw [hD_θ, hV_conj, show k = (k - 1) + 1 by omega, hpow_mat (k - 1)]
    congr 4; ext i; simp only [Nat.add_sub_cancel]; exact (pow_succ' _ _).symm
  set Z : ℝ := ∑ i : d, lam i ^ k
  have hZ_eq_trace : (((Aᴴ * A) ^ k).trace) = (Z : ℂ) := by
    rw [show k = (k - 1) + 1 by omega, hpow_mat (k - 1), Matrix.trace_mul_cycle,
      hV_star_mul, one_mul, Matrix.trace_diagonal]
    simp [Z, show k - 1 + 1 = k by omega]
  have hZ_pos : 0 < Z := by
    have hA_unit : IsUnit A := by
      have hlist : ∀ L : List (CMat d), (∀ M ∈ L, IsUnit M) → IsUnit L.prod := by
        intro L; induction L with
        | nil => intro _; exact isUnit_one
        | cons M Ms ih =>
          intro hM; rw [List.prod_cons]
          exact (hM M (List.mem_cons_self ..)).mul (ih fun N hN ↦ hM N (List.mem_cons_of_mem _ hN))
      dsimp [A]; rw [stripMatrixProd_def]
      exact hlist _ fun M hM ↦ by
        rw [List.mem_ofFn] at hM; obtain ⟨t, rfl⟩ := hM; exact Matrix.isUnit_exp _
    have hA_frob_pos : 0 < frobeniusNormSq A :=
      lt_of_le_of_ne (frobeniusNormSq_nonneg A) fun h0 ↦ hA_unit.ne_zero (by
        ext i j; have hij : ‖A i j‖ ^ 2 ≤ 0 := h0 ▸ entry_norm_le_frobenius A i j
        exact norm_eq_zero.1 (by nlinarith [norm_nonneg (A i j)]))
    have hsum_lam : ∑ i : d, lam i = frobeniusNormSq A := by
      have htr : (Aᴴ * A).trace = ∑ i : d, (lam i : ℂ) := hAA.trace_eq_sum_eigenvalues
      rw [trace_conjTranspose_mul_self] at htr
      exact_mod_cast congrArg Complex.re htr.symm
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : d, 0 < lam i₀ := by
      by_contra! hall
      have hle : ∑ i : d, lam i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
      linarith [hsum_lam, hA_frob_pos]
    exact lt_of_lt_of_le (pow_pos hi₀ k) (Finset.single_le_sum
      (f := fun i ↦ lam i ^ k) (fun i _ ↦ pow_nonneg (hlam_nn i) k) (Finset.mem_univ i₀))
  -- 2. Differentiability and boundedness of g on verticalClosedStrip 0 1
  have hg_diff : ∀ w ∈ verticalClosedStrip 0 1, DifferentiableAt ℂ g w := by
    intro w hw
    have hD_diff : DifferentiableAt ℂ (fun z (i j : d) ↦ D z i j) w := by
      rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
      simp only [D, Matrix.diagonal_apply]; split_ifs with hij
      · exact ((((differentiableAt_const (2 : ℂ)).sub differentiableAt_id).const_mul
          (k : ℂ)).sub_const 1).const_cpow (Or.inr fun h0 ↦ by
            have hre0 : (expFn w).re = 0 := by simpa [expFn] using congrArg Complex.re h0
            linarith [hexpFn_pos hw, hre0])
      · exact differentiableAt_const 0
    have hD_diff' : DifferentiableAt ℂ D w := hD_diff
    have hY_diff : DifferentiableAt ℂ Y w :=
      (((differentiableAt_const _).mul hD_diff').mul (differentiableAt_const _)).mul
        (differentiableAt_const _)
    have hprod_diff : DifferentiableAt ℂ (fun z ↦ stripMatrixProd H z * Y z) w :=
      (differentiableAt_stripMatrixProd H hw).mul hY_diff
    have hsum_diff := DifferentiableAt.sum (u := Finset.univ) fun i _ ↦
      (differentiableAt_pi.1 (differentiableAt_pi.1 hprod_diff i)) i
    convert hsum_diff using 1; ext z; simp [g, Matrix.trace, Matrix.diag]
  have hg_dc : DiffContOnCl ℂ g (verticalStrip 0 1) := by
    have hcl : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
      rw [verticalStrip, closure_preimage_re, closure_Ioo zero_ne_one]; rfl
    exact ⟨fun w hw ↦ (hg_diff w ⟨hw.1.le, hw.2.le⟩).differentiableWithinAt,
      hcl ▸ fun w hw ↦ (hg_diff w hw).continuousAt.continuousWithinAt⟩
  have hg_bdd : Bornology.IsBounded (g '' verticalClosedStrip 0 1) := by
    let C_M : ℝ := ∏ t : Fin n, Real.exp (2 * ‖H t‖)
    let C_D : ℝ := ∑ i : d, max (σ i ^ (k - 1 : ℝ)) (σ i ^ (2 * k - 1 : ℝ))
    refine isBounded_iff_forall_norm_le.2 ⟨(Fintype.card d : ℝ) * C_M * ‖(V : CMat d)‖ *
        C_D * ‖(V : CMat d)ᴴ‖ * ‖Aᴴ‖, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hD_norm : ‖D w‖ ≤ C_D := by
      refine (norm_diagonal_le_sum _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_cpow_ofReal_nonneg_of_re_pos (hσ_nn i) (hexpFn_pos hw)]
      have hre : (k - 1 : ℝ) ≤ (expFn w).re ∧ (expFn w).re ≤ (2 * k - 1 : ℝ) := by
        rw [hexpFn_re]; constructor <;> nlinarith [hw.1, hw.2]
      by_cases hσ1 : 1 ≤ σ i
      · exact (Real.rpow_le_rpow_of_exponent_le hσ1 hre.2).trans (le_max_right _ _)
      · push Not at hσ1
        rcases eq_or_lt_of_le (hσ_nn i) with h0 | hpos
        · rw [← h0, Real.zero_rpow (hexpFn_pos hw).ne']
          exact (Real.rpow_nonneg le_rfl _).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hpos hσ1.le hre.1).trans (le_max_left _ _)
    have hY_norm : ‖Y w‖ ≤ ‖(V : CMat d)‖ * C_D * ‖(V : CMat d)ᴴ‖ * ‖Aᴴ‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hD_norm (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
    calc ‖g w‖ ≤ (Fintype.card d : ℝ) * (‖stripMatrixProd H w‖ * ‖Y w‖) :=
          ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
            norm_entry_le_l2_opNorm _ i i).trans_eq (by simp))).trans
            (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _))
      _ ≤ (Fintype.card d : ℝ) * (C_M * (‖(V : CMat d)‖ * C_D * ‖(V : CMat d)ᴴ‖ * ‖Aᴴ‖)) := by
          gcongr; exact norm_stripMatrixProd_le H hw
      _ = (Fintype.card d : ℝ) * C_M * ‖(V : CMat d)‖ * C_D * ‖(V : CMat d)ᴴ‖ * ‖Aᴴ‖ := by ring
  -- 3. Left boundary bound: ‖g (i y)‖ ≤ Z
  have hb₀ (y : ℝ) : ‖g ((y : ℂ) * I)‖ ≤ Real.exp (Real.log Z) := by
    rw [Real.exp_log hZ_pos]
    set U_y := stripMatrixProd H ((y : ℂ) * I)
    have hU_mul_star : U_y * U_yᴴ = 1 :=
      Matrix.star_eq_conjTranspose U_y ▸
        (Unitary.mem_iff.1 (stripMatrixProd_imag_mem_unitary hH y)).2
    set W := (V : CMat d)ᴴ * Aᴴ * U_y * (V : CMat d)
    have hg_eq : g ((y : ℂ) * I) = (W * D ((y : ℂ) * I)).trace := by
      dsimp [g, Y, W, U_y]; rw [← mul_assoc (stripMatrixProd H ((y : ℂ) * I)), ← mul_assoc,
        Matrix.trace_mul_cycle, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle]
      simp only [mul_assoc]
    have hWW : W * Wᴴ = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
      dsimp [W]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (V : CMat d)ᴴ * Aᴴ * U_y * (V : CMat d) *
            ((V : CMat d)ᴴ * (U_yᴴ * (A * (V : CMat d))))
          = (V : CMat d)ᴴ * Aᴴ * U_y * ((V : CMat d) * (V : CMat d)ᴴ) * U_yᴴ * A *
              (V : CMat d) := by simp only [mul_assoc]
        _ = ((V : CMat d)ᴴ * (Aᴴ * A)) * (V : CMat d) := by
            rw [hV_mul_star, mul_one, mul_assoc ((V : CMat d)ᴴ * Aᴴ), hU_mul_star, mul_one]
            simp only [mul_assoc]
        _ = ((V : CMat d)ᴴ * (V : CMat d)) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
              ((V : CMat d)ᴴ * (V : CMat d)) := by rw [hspec]; simp only [mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by rw [hV_star_mul, one_mul, mul_one]
    have hWii (i : d) : ‖W i i‖ ≤ σ i := by
      have hre : ∑ j : d, ‖W i j‖ ^ 2 = lam i := by
        have h1 := congrArg Complex.re (show (W * Wᴴ) i i = (lam i : ℂ) by
          rw [hWW, Matrix.diagonal_apply_eq])
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
          Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hle : ‖W i i‖ ^ 2 ≤ σ i ^ 2 := by
        rw [hσ_sq, ← hre]
        exact Finset.single_le_sum (f := fun j ↦ ‖W i j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
      nlinarith [norm_nonneg (W i i), hσ_nn i]
    have htr_D : (W * D ((y : ℂ) * I)).trace =
        ∑ i : d, W i i * ((σ i : ℂ) ^ expFn ((y : ℂ) * I)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hg_eq, htr_D]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : d, ‖W i i * ((σ i : ℂ) ^ expFn ((y : ℂ) * I))‖
        ≤ ∑ i : d, σ i * σ i ^ ((2 * k : ℕ) - 1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, norm_cpow_ofReal_nonneg_of_re_pos (hσ_nn i)
            (hexpFn_pos ⟨by simp, by simp⟩),
            show (expFn ((y : ℂ) * I)).re = (2 * k : ℕ) - 1 by
              rw [hexpFn_re]; push_cast; simp; ring]
          exact mul_le_mul_of_nonneg_right (hWii i) (Real.rpow_nonneg (hσ_nn i) _)
      _ = Z := Finset.sum_congr rfl fun i _ ↦ by
          rw [show ((2 * k : ℕ) - 1 : ℝ) = ((2 * k - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega), Nat.cast_one],
            Real.rpow_natCast, ← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega, pow_mul, hσ_sq]
  -- 4. Right boundary bound: ‖g (1 + i y)‖ ≤ √(‖M(1 + i y)‖_HS^2 + ε) * √Z
  let f₁ (y : ℝ) : ℝ := frobeniusNormSq (stripMatrixProd H (1 + (y : ℂ) * I))
  have hf₁_nn (y : ℝ) : 0 ≤ f₁ y := frobeniusNormSq_nonneg _
  have hf₁_cont : Continuous f₁ := continuous_frobNormSq_stripMatrixProd_right H
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, ∀ y : ℝ, f₁ y ≤ M₁ :=
    ⟨(Fintype.card d : ℝ) * (∏ t : Fin n, Real.exp (2 * ‖H t‖)) ^ 2, fun y ↦
      (frobeniusNormSq_le_card_mul_sq_norm _).trans (by
        gcongr; exact norm_stripMatrixProd_le H ⟨by simp, by simp⟩)⟩
  have hY_frob (y : ℝ) : frobeniusNormSq (Y (1 + (y : ℂ) * I))ᴴ = Z := by
    rw [frobeniusNormSq_eq_trace_re, Matrix.conjTranspose_conjTranspose]
    have hD_prod : D (1 + (y : ℂ) * I) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
        (D (1 + (y : ℂ) * I))ᴴ = Matrix.diagonal (fun i ↦ (lam i : ℂ) ^ k) := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      rw [Pi.star_apply, RCLike.star_def, mul_right_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq,
        norm_cpow_ofReal_nonneg_of_re_pos (hσ_nn i) (hexpFn_pos ⟨by simp, by simp⟩),
        show (expFn (1 + (y : ℂ) * I)).re = (k - 1 : ℕ) by
          rw [hexpFn_re, Nat.cast_sub (by omega)]; simp; ring,
        Real.rpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← hσ_sq,
        ← pow_mul, ← pow_add, show (k - 1) * 2 + 2 = 2 * k by omega, pow_mul, hσ_sq,
        Complex.ofReal_pow]
    have htr : ((Y (1 + (y : ℂ) * I)) * (Y (1 + (y : ℂ) * I))ᴴ).trace = (Z : ℂ) := by
      dsimp [Y]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ((V : CMat d) * D (1 + (y : ℂ) * I) * (V : CMat d)ᴴ * Aᴴ *
              (A * ((V : CMat d) * ((D (1 + (y : ℂ) * I))ᴴ * (V : CMat d)ᴴ)))).trace
          = ((V : CMat d) * D (1 + (y : ℂ) * I) * ((V : CMat d)ᴴ * (V : CMat d)) *
              Matrix.diagonal (fun i ↦ (lam i : ℂ)) * ((V : CMat d)ᴴ * (V : CMat d)) *
              (D (1 + (y : ℂ) * I))ᴴ * (V : CMat d)ᴴ).trace := by
            rw [show ((V : CMat d) * D (1 + (y : ℂ) * I) * (V : CMat d)ᴴ * Aᴴ *
                (A * ((V : CMat d) * ((D (1 + (y : ℂ) * I))ᴴ * (V : CMat d)ᴴ)))) =
              (V : CMat d) * D (1 + (y : ℂ) * I) * (V : CMat d)ᴴ * (Aᴴ * A) *
                (V : CMat d) * (D (1 + (y : ℂ) * I))ᴴ * (V : CMat d)ᴴ by simp only [mul_assoc],
              hspec]; simp only [mul_assoc]
        _ = (Matrix.diagonal (fun i ↦ (lam i : ℂ) ^ k)).trace := by
            rw [hV_star_mul, mul_one, mul_one, mul_assoc (V : CMat d), mul_assoc (V : CMat d),
              hD_prod, Matrix.trace_mul_cycle, hV_star_mul, one_mul]
        _ = (Z : ℂ) := by rw [Matrix.trace_diagonal]; simp [Z]
    rw [htr, Complex.ofReal_re]
  -- 5. Apply Complex.strip_log_poisson_le with ε > 0 and let ε ↓ 0
  let p₁ : ℝ → ℝ := fun y ↦ stripPoissonKernel₁ θ y / θ
  have hp₁_int : Integrable p₁ := (integrable_stripPoissonKernel₁ hθ).div_const θ
  have hp₁_mass : ∫ y : ℝ, p₁ y = 1 := by
    dsimp [p₁]; rw [integral_div, integral_stripPoissonKernel₁ hθ, div_self hθ.1.ne']
  have hf₁p_int : Integrable (fun y ↦ f₁ y * p₁ y) := by
    refine (hp₁_int.const_mul (max M₁ 0)).mono'
      (hf₁_cont.mul ((continuous_stripPoissonKernel₁ hθ).div_const θ)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have hp_nn : 0 ≤ p₁ y := div_nonneg (stripPoissonKernel₁_pos hθ y).le hθ.1.le
    rw [Real.norm_of_nonneg (mul_nonneg (hf₁_nn y) hp_nn)]
    exact mul_le_mul_of_nonneg_right ((hM₁ y).trans (le_max_left _ _)) hp_nn
  have hstep (ε : ℝ) (hε : 0 < ε) :
      Z ≤ Z ^ (1 - θ / 2) * ((∫ y : ℝ, f₁ y * p₁ y) + ε) ^ (θ / 2) := by
    let h₀ : ℝ → ℝ := fun _ ↦ Real.log Z
    let h₁ : ℝ → ℝ := fun y ↦ (1 / 2) * Real.log (f₁ y + ε) + (1 / 2) * Real.log Z
    let B_log : ℝ := max |Real.log ε| |Real.log (max M₁ 0 + ε)|
    have hlog_bd (y : ℝ) : |Real.log (f₁ y + ε)| ≤ B_log :=
      abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (Real.log_le_log hε (le_add_of_nonneg_left (hf₁_nn y)))),
        (Real.log_le_log (add_pos_of_nonneg_of_pos (hf₁_nn y) hε)
          (by linarith [hM₁ y, le_max_left M₁ 0])).trans
          ((le_abs_self _).trans (le_max_right _ _))⟩
    let Cbd : ℝ := |Real.log Z| + B_log
    have hb₁ (y : ℝ) : ‖g (1 + (y : ℂ) * I)‖ ≤ Real.exp (h₁ y) := by
      have hcs := norm_trace_mul_le_frobenius (stripMatrixProd H (1 + (y : ℂ) * I))
        (Y (1 + (y : ℂ) * I))
      rw [hY_frob y] at hcs
      refine hcs.trans ((mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)) (Real.sqrt_nonneg _)).trans_eq ?_)
      dsimp [h₁]; rw [Real.exp_add, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (add_pos_of_nonneg_of_pos (hf₁_nn y) hε),
        Real.rpow_def_of_pos hZ_pos, mul_comm (1 / 2 : ℝ), mul_comm (1 / 2 : ℝ)]
    have hlog := strip_log_poisson_le (g := g) (h₀ := h₀) (h₁ := h₁) (C := Cbd)
      hg_dc hg_bdd continuous_const
      ((continuous_const.mul ((hf₁_cont.add continuous_const).log fun y ↦
        (add_pos_of_nonneg_of_pos (hf₁_nn y) hε).ne')).add continuous_const)
      (fun _ ↦ le_add_of_le_of_nonneg le_rfl (le_trans (abs_nonneg _) (le_max_left _ _)))
      (fun y ↦ by
        have htri := abs_add_le ((1 / 2) * Real.log (f₁ y + ε)) ((1 / 2) * Real.log Z)
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at htri
        have := hlog_bd y; dsimp [h₁, Cbd]
        linarith [abs_nonneg (Real.log Z), abs_nonneg (Real.log (f₁ y + ε))])
      hb₀ hb₁ hθ
    rw [hg_θ, hZ_eq_trace, Complex.norm_real, Real.norm_of_nonneg hZ_pos.le] at hlog
    have hlog_int : Integrable (fun y ↦ Real.log (f₁ y + ε) * p₁ y) := by
      refine (hp₁_int.const_mul B_log).mono'
        (((hf₁_cont.add continuous_const).log fun y ↦
          (add_pos_of_nonneg_of_pos (hf₁_nn y) hε).ne').mul
          ((continuous_stripPoissonKernel₁ hθ).div_const θ)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (stripPoissonKernel₁_pos hθ y).le hθ.1.le)]
      exact mul_le_mul_of_nonneg_right (hlog_bd y)
        (div_nonneg (stripPoissonKernel₁_pos hθ y).le hθ.1.le)
    have hj := exp_integral_log_mul_le (fun y ↦ add_pos_of_nonneg_of_pos (hf₁_nn y) hε)
      (fun y ↦ div_nonneg (stripPoissonKernel₁_pos hθ y).le hθ.1.le) hp₁_int hp₁_mass
      ((hf₁p_int.add (hp₁_int.const_mul ε)).congr (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.add_apply]; ring)) hlog_int
    have hsum_int : (∫ y : ℝ, h₀ y * stripPoissonKernel₀ θ y) +
        (∫ y : ℝ, h₁ y * stripPoissonKernel₁ θ y) =
        (1 - θ / 2) * Real.log Z + (θ / 2) * ∫ y : ℝ, Real.log (f₁ y + ε) * p₁ y := by
      have hi₀ : ∫ y : ℝ, h₀ y * stripPoissonKernel₀ θ y = (1 - θ) * Real.log Z := by
        dsimp [h₀]; rw [integral_const_mul, integral_stripPoissonKernel₀ hθ]; ring
      have hi₁ : ∫ y : ℝ, h₁ y * stripPoissonKernel₁ θ y =
          (θ / 2) * Real.log Z + (θ / 2) * ∫ y : ℝ, Real.log (f₁ y + ε) * p₁ y := by
        have hsplit : (fun y : ℝ ↦ h₁ y * stripPoissonKernel₁ θ y) =
            fun y : ℝ ↦ ((θ / 2) * (Real.log (f₁ y + ε) * p₁ y)) +
              ((1 / 2) * Real.log Z) * stripPoissonKernel₁ θ y := by
          ext y; dsimp [h₁, p₁]; have := hθ.1.ne'; field_simp
        rw [hsplit, integral_add (hlog_int.const_mul _)
          ((integrable_stripPoissonKernel₁ hθ).const_mul _),
          integral_const_mul, integral_const_mul, integral_stripPoissonKernel₁ hθ]; ring
      rw [hi₀, hi₁]; ring
    rw [hsum_int, Real.exp_add, mul_comm (1 - θ / 2), mul_comm (θ / 2), Real.exp_mul,
      Real.exp_mul, Real.exp_log hZ_pos] at hlog
    have hfp_add : ∫ y : ℝ, (f₁ y + ε) * p₁ y = (∫ y : ℝ, f₁ y * p₁ y) + ε := by
      simp_rw [add_mul]
      rw [integral_add hf₁p_int (hp₁_int.const_mul ε), integral_const_mul, hp₁_mass, mul_one]
    change Real.exp _ ≤ ∫ y : ℝ, (f₁ y + ε) * p₁ y at hj
    rw [hfp_add] at hj
    exact hlog.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.exp_pos _).le hj (div_nonneg hθ.1.le two_pos.le))
      (Real.rpow_nonneg hZ_pos.le _))
  have htend : Tendsto (fun ε : ℝ ↦ Z ^ (1 - θ / 2) * ((∫ y : ℝ, f₁ y * p₁ y) + ε) ^ (θ / 2))
      (𝓝[>] 0) (𝓝 (Z ^ (1 - θ / 2) * (∫ y : ℝ, f₁ y * p₁ y) ^ (θ / 2))) := by
    have hc : Continuous (fun ε : ℝ ↦ Z ^ (1 - θ / 2) * ((∫ y : ℝ, f₁ y * p₁ y) + ε) ^ (θ / 2)) :=
      continuous_const.mul ((continuous_const.add continuous_id).rpow_const fun _ ↦
        Or.inr (div_nonneg hθ.1.le two_pos.le))
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hZ_le := ge_of_tendsto htend (eventually_nhdsWithin_of_forall hstep)
  have hZ_rpow : Z ^ (θ / 2) ≤ (∫ y : ℝ, f₁ y * p₁ y) ^ (θ / 2) := by
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hZ_pos (1 - θ / 2))
    calc Z ^ (1 - θ / 2) * Z ^ (θ / 2) = Z := by
          rw [← Real.rpow_add hZ_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ Z ^ (1 - θ / 2) * (∫ y : ℝ, f₁ y * p₁ y) ^ (θ / 2) := hZ_le
  have hZ_final : Z ≤ ∫ y : ℝ, f₁ y * p₁ y := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hZ_pos.le _) hZ_rpow
      (by positivity : 0 ≤ (2 * k : ℝ))
    rwa [← Real.rpow_mul hZ_pos.le,
      ← Real.rpow_mul (integral_nonneg fun y ↦ mul_nonneg (hf₁_nn y)
        (div_nonneg (stripPoissonKernel₁_pos hθ y).le hθ.1.le)),
      show (θ / 2) * (2 * k : ℝ) = 1 by dsimp [θ]; field_simp,
      Real.rpow_one, Real.rpow_one] at hpow
  rw [show (((stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ))ᴴ *
      stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ)) ^ k).trace.re = Z by
    change ((Aᴴ * A) ^ k).trace.re = Z; rw [hZ_eq_trace, Complex.ofReal_re] ]
  refine hZ_final.trans_eq (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
  dsimp [f₁, p₁, θ]; have := hk_pos.ne'; field_simp

end

end Papers.arxiv_2609_23098
