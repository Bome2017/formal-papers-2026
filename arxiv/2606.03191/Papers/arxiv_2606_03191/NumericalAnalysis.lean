module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Hee Cheon, Daehyun Jang, Jaehee Kang,
   Hanee Rhee, "Private Embedding Lookup with Encrypted Compact Queries under Fully Homomorphic
   Encryption", arXiv:2606.03191, https://arxiv.org/abs/2606.03191. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2606_03191.DCTMatrix
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.OuterMeasure.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Analysis and Parameter Selection for IVE-PEL

Formalization of Appendix C ("Numerical Analysis", `main.tex:766-997`) of
Cheon, Jang, Kang, and Rhee, *Private Embedding Lookup with Encrypted Compact Queries under
Fully Homomorphic Encryption* (`arXiv:2606.03191`).

## Main definitions

- `Papers.arxiv_2606_03191.rmsNorm`: the root-mean-square norm `‖v‖₂ / √d` on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2606_03191.ckksCoeffSigma`, `ckksCoeffBound`, `ckksCanonicalBound`:
  the 6-sigma Gaussian error constants `σ = 3.2`, `C_coeff = 19.2`, and `C_0 = 19.2 √N`.
- `Papers.arxiv_2606_03191.admissibleParamBound`: the left-hand side of the admissible-parameter
  sufficient condition (`eq:app-sufficient-condition`, `main.tex:807-817`).
- `Papers.arxiv_2606_03191.scaleSlack` (`S(Δ)`, `main.tex:935-940`) and `deltaMin`
  (`eq:Delta-min`, `main.tex:948-957`).
- `Papers.arxiv_2606_03191.querySizeBits` and `amortizedQueryOverhead` (`main.tex:976-996`).

## Main results

- `Papers.arxiv_2606_03191.forward_backward_error_decomp` (`eq:error-decomp`),
  `backward_error_taylor` (`eq:taylor`), and `backward_error_le_of_lipschitzOnWith`
  (`main.tex:770-783`): forward/backward error splitting and local sensitivity bounds.
- `Papers.arxiv_2606_03191.iveVec_lipschitz_of_pow_bound` (Lemma C.2, `lem:v-deriv`):
  local Lipschitz bound `‖v(α + ε) - v(α)‖₂ ≤ C_V ((p + 2) / √12) |ε|`.
- `Papers.arxiv_2606_03191.ive_pel_admissible_params` (Theorem C.1, `thm:app-admissible-params`):
  multi-slot RMS error guarantee `‖M̃_{j_i} - M_{j_i}‖_RMS ≤ 1 / u`, with measure-theoretic
  probabilistic lift `ive_pel_admissible_params_prob` and concrete non-vacuity witness
  `ive_pel_admissible_params_nonvacuous`.
- `Papers.arxiv_2606_03191.admissibleParamBound_le_iff_le_scaleSlack` (`eq:main-cond-S`) and
  `admissibleParamBound_le_iff_deltaMin_le` (Corollary C.3, Scale selection).
- `Papers.arxiv_2606_03191.logb_delta_asymptotic_with_constants` and `logb_delta_asymptotic`
  (Corollary C.4, `THMCOR`, `eq:logDelta-scale`).
- `Papers.arxiv_2606_03191.amortizedQueryOverhead_eq` and `amortizedQueryOverhead_asymptotic`
  (Corollary C.5, Query-size accounting).
-/

public section

namespace Papers.arxiv_2606_03191

open scoped Matrix Matrix.Norms.L2Operator Topology Asymptotics

/-! ### RMS norm and forward/backward error decomposition -/

/-- Root-mean-square norm `‖v‖_RMS = ‖v‖₂ / √d` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rmsNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖v‖ / Real.sqrt (d : ℝ)

/-- Nonnegativity of `rmsNorm`. -/
theorem rmsNorm_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ rmsNorm v := by
  unfold rmsNorm
  positivity

/-- Triangle inequality for `rmsNorm`. -/
theorem rmsNorm_add_le {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    rmsNorm (v + w) ≤ rmsNorm v + rmsNorm w := by
  unfold rmsNorm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le v w) (Real.sqrt_nonneg _)

/-- Squared RMS norm equals the average of squared coordinates. -/
theorem rmsNorm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    rmsNorm v ^ 2 = (∑ i : Fin d, v i ^ 2) / (d : ℝ) := by
  unfold rmsNorm
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Forward/backward error decomposition (`eq:error-decomp`, `main.tex:770-776`). -/
theorem forward_backward_error_decomp {α E : Type*} [AddCommGroup E]
    (f ftilde : α → E) (x xtilde : α) :
    ftilde xtilde - f x = (ftilde xtilde - f xtilde) + (f xtilde - f x) := by
  abel

/-- First-order Taylor expansion of the backward error (`eq:taylor`, `main.tex:780-782`). -/
theorem backward_error_taylor {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) :
    (fun xtilde ↦ f xtilde - f x - f' (xtilde - x)) =o[𝓝 x] (fun xtilde ↦ xtilde - x) :=
  hf.isLittleO

/-- Local Lipschitz bound on the backward error (`main.tex:783`). -/
theorem backward_error_le_of_lipschitzOnWith {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {L : NNReal} {f : E → F} {s : Set E}
    (hf : LipschitzOnWith L f s) {x xtilde : E} (hx : x ∈ s) (hxtilde : xtilde ∈ s) :
    ‖f xtilde - f x‖ ≤ (L : ℝ) * ‖xtilde - x‖ := by
  simpa [dist_eq_norm] using hf.dist_le_mul xtilde hxtilde x hx

/-! ### Step 1: Orthogonal invariance of L2 operator norm and PCMM error bound -/

/-- Right-multiplication by an orthogonal matrix preserves the L2 operator norm (`main.tex:841`). -/
theorem l2OpNorm_mul_orthogonal {d p : ℕ} (M : Matrix (Fin d) (Fin p) ℝ)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    ‖M * L‖ = ‖M‖ := by
  have hLL : L * Lᴴ = 1 := by
    rw [Matrix.mem_orthogonalGroup_iff] at hL
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL
  have hsq : ‖M * L‖ * ‖M * L‖ = ‖M‖ * ‖M‖ := by
    calc
      ‖M * L‖ * ‖M * L‖ = ‖(M * L)ᴴ‖ * ‖(M * L)ᴴ‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ = ‖((M * L)ᴴ)ᴴ * (M * L)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
      _ = ‖M * (L * Lᴴ) * Mᴴ‖ := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = ‖M * Mᴴ‖ := by rw [hLL, Matrix.mul_one]
      _ = ‖(Mᴴ)ᴴ * Mᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
      _ = ‖Mᴴ‖ * ‖Mᴴ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
      _ = ‖M‖ * ‖M‖ := by rw [Matrix.l2_opNorm_conjTranspose]
  nlinarith [norm_nonneg (M * L), norm_nonneg M]

/-- **Step 1 (`eq:app-m-from-v`, `main.tex:834-855`)**: bounding the output RMS error
`‖M̃_j - M_j‖_RMS` in terms of the PCMM forward error and the IVE vector error `‖ṽ_j - v_j‖₂`. -/
theorem step1_pcmm_rms_bound {d p : ℕ} (M : Matrix (Fin d) (Fin p) ℝ)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    {j : Fin p} {v vtilde : EuclideanSpace ℝ (Fin p)}
    (hLv : WithLp.toLp 2 ((M * L) *ᵥ v.ofLp) = tableCol M j)
    (Mtilde : EuclideanSpace ℝ (Fin d))
    {C_PCMM C_T Δ : ℝ}
    (hPCMM : rmsNorm (Mtilde - WithLp.toLp 2 ((M * L) *ᵥ vtilde.ofLp)) ≤ C_PCMM / Δ)
    (hM : ‖M‖ ≤ C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ))) :
    rmsNorm (Mtilde - tableCol M j) ≤
      C_PCMM / Δ +
        (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
          ‖vtilde - v‖ := by
  have hdecomp : Mtilde - tableCol M j =
      (Mtilde - WithLp.toLp 2 ((M * L) *ᵥ vtilde.ofLp)) +
        WithLp.toLp 2 ((M * L) *ᵥ (vtilde - v).ofLp) := by
    rw [← hLv]
    ext r
    change Mtilde r - ((M * L) *ᵥ v.ofLp) r =
      (Mtilde r - ((M * L) *ᵥ vtilde.ofLp) r) + ((M * L) *ᵥ (vtilde - v).ofLp) r
    have hsub : (M * L) *ᵥ (vtilde - v).ofLp =
        (M * L) *ᵥ vtilde.ofLp - (M * L) *ᵥ v.ofLp := by
      simpa using Matrix.mulVec_sub (M * L) vtilde.ofLp v.ofLp
    rw [hsub, Pi.sub_apply]
    ring
  have htri : rmsNorm (Mtilde - tableCol M j) ≤
      rmsNorm (Mtilde - WithLp.toLp 2 ((M * L) *ᵥ vtilde.ofLp)) +
        rmsNorm (WithLp.toLp 2 ((M * L) *ᵥ (vtilde - v).ofLp)) := by
    rw [hdecomp]
    exact rmsNorm_add_le _ _
  have hmv : ‖WithLp.toLp 2 ((M * L) *ᵥ (vtilde - v).ofLp)‖ ≤ ‖M‖ * ‖vtilde - v‖ := by
    have h1 := Matrix.l2_opNorm_mulVec (M * L) (vtilde - v)
    rw [l2OpNorm_mul_orthogonal M hL] at h1
    exact h1
  have hstep2 : rmsNorm (WithLp.toLp 2 ((M * L) *ᵥ (vtilde - v).ofLp)) ≤
      (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) * ‖vtilde - v‖ := by
    unfold rmsNorm
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc
      ‖WithLp.toLp 2 ((M * L) *ᵥ (vtilde - v).ofLp)‖
          ≤ ‖M‖ * ‖vtilde - v‖ := hmv
      _ ≤ (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ))) * ‖vtilde - v‖ :=
          mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  linarith

/-! ### Step 2: Local Lipschitz bound for `v(α)` (Lemma C.2) -/

private lemma sum_range_sq_mul_six (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma iveVec_sub_norm_sq_le_sum {p : ℕ} (hp : Even p) (hp0 : 0 < p) (α ε : ℂ) :
    ‖iveVec p (α + ε) - iveVec p α‖ ^ 2 ≤
      (2 / (p : ℝ)) * ∑ k ∈ Finset.range (p / 2), ‖(α + ε) ^ (k + 1) - α ^ (k + 1)‖ ^ 2 := by
  obtain ⟨N, hpN⟩ := hp
  have hp2 : p = 2 * N := by omega
  subst hp2
  have hN : 0 < N := by omega
  have hhalf : (2 * N) / 2 = N := by omega
  rw [hhalf, EuclideanSpace.norm_sq_eq]
  have hfin_eq :
      ∑ i : Fin (2 * N), ‖(iveVec (2 * N) (α + ε) - iveVec (2 * N) α) i‖ ^ 2 =
        ∑ k ∈ Finset.range (2 * N),
          (if hk : k < 2 * N then
            ((iveVec (2 * N) (α + ε) ⟨k, hk⟩ - iveVec (2 * N) α ⟨k, hk⟩) ^ 2)
          else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      if hk : k < 2 * N then
        ((iveVec (2 * N) (α + ε) ⟨k, hk⟩ - iveVec (2 * N) α ⟨k, hk⟩) ^ 2)
      else 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceDIte, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hfin_eq]
  have hsplit : 2 * N = N + ((N - 1) + 1) := by omega
  conv_lhs => enter [1]; rw [hsplit]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  have hsqrt_sq : Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) ^ 2 = 2 / ((2 * N : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hcos_blk :
      ∑ k ∈ Finset.range N,
        (if hk : k < 2 * N then
          (iveVec (2 * N) (α + ε) ⟨k, hk⟩ - iveVec (2 * N) α ⟨k, hk⟩) ^ 2
        else 0) =
      (2 / ((2 * N : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range N, (((α + ε) ^ (k + 1) - α ^ (k + 1)).re) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : k < 2 * N := by omega
    have hk2 : k < (2 * N) / 2 := by omega
    simp only [hk1, ↓reduceDIte]
    rw [iveVec_apply_of_lt_half (α + ε) hk2, iveVec_apply_of_lt_half α hk2,
      ← mul_sub, mul_pow, hsqrt_sq, Complex.sub_re]
  have hsin_blk :
      ∑ k ∈ Finset.range (N - 1),
        (if hk : N + k < 2 * N then
          (iveVec (2 * N) (α + ε) ⟨N + k, hk⟩ - iveVec (2 * N) α ⟨N + k, hk⟩) ^ 2
        else 0) =
      (2 / ((2 * N : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (N - 1), (((α + ε) ^ (k + 1) - α ^ (k + 1)).im) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : N + k < 2 * N := by omega
    have hk2 : (2 * N) / 2 ≤ N + k := by omega
    have hk3 : N + k < 2 * N - 1 := by omega
    have hsub : N + k - (2 * N) / 2 = k := by omega
    simp only [hk1, ↓reduceDIte]
    rw [iveVec_apply_of_half_le (α + ε) hk2 hk3, iveVec_apply_of_half_le α hk2 hk3,
      hsub, ← mul_sub, mul_pow, hsqrt_sq, Complex.sub_im]
  have hlast_blk :
      (if hk : N + (N - 1 + 0) < 2 * N then
        (iveVec (2 * N) (α + ε) ⟨N + (N - 1 + 0), hk⟩ -
          iveVec (2 * N) α ⟨N + (N - 1 + 0), hk⟩) ^ 2
      else 0) = 0 := by
    have hk1 : N + (N - 1 + 0) < 2 * N := by omega
    have hk_eq : (⟨N + (N - 1 + 0), hk1⟩ : Fin (2 * N)).val = 2 * N - 1 := by
      dsimp only
      omega
    simp only [hk1, ↓reduceDIte]
    rw [iveVec_apply_last ⟨N, by omega⟩ (α + ε) hk_eq,
      iveVec_apply_last ⟨N, by omega⟩ α hk_eq, sub_self, zero_pow two_ne_zero]
  rw [hcos_blk, hsin_blk, hlast_blk, add_zero, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hN_split : N = (N - 1) + 1 := by omega
  conv_lhs => enter [1, 1]; rw [hN_split]
  conv_rhs => enter [1]; rw [hN_split]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hpair :
      (∑ k ∈ Finset.range (N - 1), (((α + ε) ^ (k + 1) - α ^ (k + 1)).re) ^ 2) +
        (∑ k ∈ Finset.range (N - 1), (((α + ε) ^ (k + 1) - α ^ (k + 1)).im) ^ 2) =
      ∑ k ∈ Finset.range (N - 1), ‖(α + ε) ^ (k + 1) - α ^ (k + 1)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hlast_re : (((α + ε) ^ (N - 1 + 1) - α ^ (N - 1 + 1)).re) ^ 2 ≤
      ‖(α + ε) ^ (N - 1 + 1) - α ^ (N - 1 + 1)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (((α + ε) ^ (N - 1 + 1) - α ^ (N - 1 + 1)).im)]
  linarith

/-- Sharp form of **Lemma C.2 (`lem:v-deriv`, `main.tex:860-898`)** retaining the factor
`√((p + 1)(p + 2) / 12)`. -/
theorem iveVec_lipschitz_sharp {p : ℕ} (hp : Even p) (hp0 : 0 < p)
    (α ε : ℂ) {C_V : ℝ}
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ p / 2 → ‖(α + ε) ^ k - α ^ k‖ ≤ C_V * (k : ℝ) * ‖ε‖) :
    ‖iveVec p (α + ε) - iveVec p α‖ ≤
      C_V * Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12) * ‖ε‖ := by
  by_cases hε : ε = 0
  · subst hε
    simp
  · have hε_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hε
    have hCV_nonneg : 0 ≤ C_V := by
      have h1 := hpow 1 le_rfl (by obtain ⟨N, rfl⟩ := hp; omega)
      simp only [pow_one, add_sub_cancel_left, Nat.cast_one, mul_one] at h1
      nlinarith
    have hsq_bound : ‖iveVec p (α + ε) - iveVec p α‖ ^ 2 ≤
        (C_V * Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12) * ‖ε‖) ^ 2 := by
      have hsum_le :
          ∑ k ∈ Finset.range (p / 2), ‖(α + ε) ^ (k + 1) - α ^ (k + 1)‖ ^ 2 ≤
            (C_V * ‖ε‖) ^ 2 * ∑ k ∈ Finset.range (p / 2), ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hstep := hpow (k + 1) (by omega) (by omega)
        have hsq : ‖(α + ε) ^ (k + 1) - α ^ (k + 1)‖ ^ 2 ≤
            (C_V * ((k + 1 : ℕ) : ℝ) * ‖ε‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hstep 2
        nlinarith [hsq]
      have hsum_exact :
          (2 / (p : ℝ)) * ∑ k ∈ Finset.range (p / 2), ((k + 1 : ℕ) : ℝ) ^ 2 =
            ((p : ℝ) + 1) * ((p : ℝ) + 2) / 12 := by
        obtain ⟨N, hpN⟩ := hp
        have hdiv : p / 2 = N := by omega
        have hp_cast : (p : ℝ) = 2 * (N : ℝ) := by
          have : p = 2 * N := by omega
          exact_mod_cast this
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        rw [hdiv]
        have h6 := sum_range_sq_mul_six N
        rw [hp_cast]
        field_simp [hN_ne]
        linarith
      calc
        ‖iveVec p (α + ε) - iveVec p α‖ ^ 2
            ≤ (2 / (p : ℝ)) *
                ∑ k ∈ Finset.range (p / 2), ‖(α + ε) ^ (k + 1) - α ^ (k + 1)‖ ^ 2 :=
              iveVec_sub_norm_sq_le_sum hp hp0 α ε
        _ ≤ (2 / (p : ℝ)) *
              ((C_V * ‖ε‖) ^ 2 * ∑ k ∈ Finset.range (p / 2), ((k + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (C_V * ‖ε‖) ^ 2 *
              ((2 / (p : ℝ)) * ∑ k ∈ Finset.range (p / 2), ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ = (C_V * ‖ε‖) ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12) := by rw [hsum_exact]
        _ = (C_V * Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12) * ‖ε‖) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
              ring
    have hrhs_nonneg : 0 ≤ C_V * Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12) * ‖ε‖ := by
      positivity
    nlinarith [norm_nonneg (iveVec p (α + ε) - iveVec p α), sq_nonneg
      (‖iveVec p (α + ε) - iveVec p α‖ -
        C_V * Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12) * ‖ε‖)]

/-- **Lemma C.2 (`lem:v-deriv`, `main.tex:860-898`)**: for positive even `p` and any `α, ε ∈ ℂ`
satisfying `|(α + ε)^k - α^k| ≤ C_V k |ε|` for `1 ≤ k ≤ p / 2`, we have
`‖v(α + ε) - v(α)‖₂ ≤ C_V ((p + 2) / √12) |ε|`. -/
theorem iveVec_lipschitz_of_pow_bound {p : ℕ} (hp : Even p) (hp0 : 0 < p)
    (α ε : ℂ) {C_V : ℝ}
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ p / 2 → ‖(α + ε) ^ k - α ^ k‖ ≤ C_V * (k : ℝ) * ‖ε‖) :
    ‖iveVec p (α + ε) - iveVec p α‖ ≤
      C_V * (((p : ℝ) + 2) / Real.sqrt 12) * ‖ε‖ := by
  by_cases hε : ε = 0
  · subst hε
    simp
  · have hε_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hε
    have hCV_nonneg : 0 ≤ C_V := by
      have h1 := hpow 1 le_rfl (by obtain ⟨N, rfl⟩ := hp; omega)
      simp only [pow_one, add_sub_cancel_left, Nat.cast_one, mul_one] at h1
      nlinarith
    have hsqrt_le : Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12) ≤
        ((p : ℝ) + 2) / Real.sqrt 12 := by
      calc
        Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12)
            ≤ Real.sqrt (((p : ℝ) + 2) ^ 2 / 12) := by
              refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
              nlinarith
        _ = ((p : ℝ) + 2) / Real.sqrt 12 := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    calc
      ‖iveVec p (α + ε) - iveVec p α‖
          ≤ C_V * Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / 12) * ‖ε‖ :=
            iveVec_lipschitz_sharp hp hp0 α ε hpow
      _ ≤ C_V * (((p : ℝ) + 2) / Real.sqrt 12) * ‖ε‖ := by
            gcongr

/-- Concrete perturbation-range theorem on the unit circle (`|α| = 1`): whenever `k |ε| ≤ 1`,
the power-perturbation hypothesis of Lemma C.2 holds unconditionally with `C_V = e - 1`. -/
theorem pow_sub_bound_of_norm_eq_one {α ε : ℂ} (hα : ‖α‖ = 1) {k : ℕ}
    (hk : (k : ℝ) * ‖ε‖ ≤ 1) :
    ‖(α + ε) ^ k - α ^ k‖ ≤ (Real.exp 1 - 1) * (k : ℝ) * ‖ε‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hbinom : (α + ε) ^ k - α ^ k =
        ∑ m ∈ Finset.range k,
          (k.choose (m + 1) : ℂ) * α ^ (k - (m + 1)) * ε ^ (m + 1) := by
      rw [add_comm α ε, add_pow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, mul_one,
        add_sub_cancel_right]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hnorm_sum : ‖(α + ε) ^ k - α ^ k‖ ≤ (1 + ‖ε‖) ^ k - 1 := by
      rw [hbinom]
      have htri : ‖∑ m ∈ Finset.range k,
          (k.choose (m + 1) : ℂ) * α ^ (k - (m + 1)) * ε ^ (m + 1)‖ ≤
          ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * ‖ε‖ ^ (m + 1) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hα, one_pow, mul_one, norm_pow]
      have hreal_binom : (1 + ‖ε‖) ^ k - 1 =
          ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * ‖ε‖ ^ (m + 1) := by
        rw [add_comm (1 : ℝ) ‖ε‖, add_pow, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one,
          add_sub_cancel_right]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      linarith
    have hexp_pow : (1 + ‖ε‖) ^ k ≤ Real.exp ((k : ℝ) * ‖ε‖) := by
      calc
        (1 + ‖ε‖) ^ k ≤ (Real.exp ‖ε‖) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖ε‖]) k
        _ = Real.exp ((k : ℝ) * ‖ε‖) := (Real.exp_nat_mul ‖ε‖ k).symm
    have hconv : Real.exp ((k : ℝ) * ‖ε‖) ≤ 1 + (Real.exp 1 - 1) * ((k : ℝ) * ‖ε‖) := by
      set t : ℝ := (k : ℝ) * ‖ε‖
      have ht0 : 0 ≤ t := by positivity
      have ht1 : 0 ≤ 1 - t := by linarith
      have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ht1 ht0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hcv
      linarith
    linarith

/-! ### Theorem C.1: Admissible parameters for IVE-PEL -/

/-- Coefficient-domain Gaussian standard deviation `σ = 3.2` (`main.tex:799`). -/
noncomputable def ckksCoeffSigma : ℝ := 3.2

/-- Coefficient-domain 6-sigma bound `C_coeff = 6σ = 19.2` (`main.tex:799`). -/
noncomputable def ckksCoeffBound : ℝ := 6 * ckksCoeffSigma

/-- Verification that `C_coeff = 19.2`. -/
theorem ckksCoeffBound_eq : ckksCoeffBound = 19.2 := by
  unfold ckksCoeffBound ckksCoeffSigma
  norm_num

/-- Canonical-embedding error bound `C_0 = C_coeff √N` (`main.tex:799`). -/
noncomputable def ckksCanonicalBound (N : ℕ) : ℝ :=
  ckksCoeffBound * Real.sqrt (N : ℝ)

/-- Positivity of `ckksCanonicalBound N` when `0 < N`. -/
theorem ckksCanonicalBound_pos {N : ℕ} (hN : 0 < N) : 0 < ckksCanonicalBound N := by
  unfold ckksCanonicalBound
  rw [ckksCoeffBound_eq]
  positivity

/-- The left-hand side of the admissible-parameter condition (`eq:app-sufficient-condition`,
`main.tex:807-817`). -/
noncomputable def admissibleParamBound (C_PCMM C_T C_V C_0 Δ : ℝ) (d p : ℕ) : ℝ :=
  C_PCMM / Δ +
    (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
      (C_V * (((p : ℝ) + 2) / Real.sqrt 12)) * (C_0 / Δ)

/-- **Theorem C.1 (`thm:app-admissible-params`, `main.tex:794-819`)**: under the stated CKKS
error bounds, table spectral norm bound, local Lipschitz bound for `v`, and sufficient parameter
condition `eq:app-sufficient-condition`, IVE-PEL returns approximations of `M_{j_i}` with RMS
error at most `1 / u` for every packed slot `i`. -/
theorem ive_pel_admissible_params {ι : Type*} {d p N : ℕ} (hp : Even p)
    {u Δ C_PCMM C_T C_V : ℝ} (hCV : 0 ≤ C_V)
    (M : Matrix (Fin d) (Fin p) ℝ)
    (j : ι → Fin p)
    (ε_α : ι → ℂ)
    (Mtilde : ι → EuclideanSpace ℝ (Fin d))
    (hM : ‖M‖ ≤ C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)))
    (hPCMM : ∀ i, rmsNorm (Mtilde i -
        WithLp.toLp 2 ((M * (dctMatrix p)ᵀ) *ᵥ (iveVec p (iveRoot p (j i) + ε_α i)).ofLp)) ≤
        C_PCMM / Δ)
    (hLip : ∀ i, ‖iveVec p (iveRoot p (j i) + ε_α i) - iveVec p (iveRoot p (j i))‖ ≤
        C_V * (((p : ℝ) + 2) / Real.sqrt 12) * ‖ε_α i‖)
    (hα : ∀ i, ‖ε_α i‖ ≤ ckksCanonicalBound N / Δ)
    (hcond : admissibleParamBound C_PCMM C_T C_V (ckksCanonicalBound N) Δ d p ≤ 1 / u) :
    ∀ i, rmsNorm (Mtilde i - tableCol M (j i)) ≤ 1 / u := by
  intro i
  have hstep1 := step1_pcmm_rms_bound M (dctMatrix_transpose_mem_orthogonalGroup hp)
    (table_lookup_exact hp M (j i)) (Mtilde i) (hPCMM i) hM
  have hCT_nonneg : 0 ≤ C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ) := by
    have hM0 : 0 ≤ C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) := (norm_nonneg M).trans hM
    exact div_nonneg hM0 (Real.sqrt_nonneg _)
  have hCV_fac_nonneg : 0 ≤ C_V * (((p : ℝ) + 2) / Real.sqrt 12) := by positivity
  have hbound : rmsNorm (Mtilde i - tableCol M (j i)) ≤
      admissibleParamBound C_PCMM C_T C_V (ckksCanonicalBound N) Δ d p := by
    unfold admissibleParamBound
    have h1 : (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
          ‖iveVec p (iveRoot p (j i) + ε_α i) - iveVec p (iveRoot p (j i))‖ ≤
        (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
          (C_V * (((p : ℝ) + 2) / Real.sqrt 12)) * (ckksCanonicalBound N / Δ) := by
      calc
        (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
            ‖iveVec p (iveRoot p (j i) + ε_α i) - iveVec p (iveRoot p (j i))‖
            ≤ (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
                (C_V * (((p : ℝ) + 2) / Real.sqrt 12) * ‖ε_α i‖) :=
              mul_le_mul_of_nonneg_left (hLip i) hCT_nonneg
        _ = (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
              (C_V * (((p : ℝ) + 2) / Real.sqrt 12)) * ‖ε_α i‖ := by ring
        _ ≤ (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
              (C_V * (((p : ℝ) + 2) / Real.sqrt 12)) * (ckksCanonicalBound N / Δ) :=
              mul_le_mul_of_nonneg_left (hα i) (mul_nonneg hCT_nonneg hCV_fac_nonneg)
    linarith
  exact hbound.trans hcond

/-- **Theorem C.1 driven by Lemma C.2 (`main.tex:821-930`)**: replaces the direct local Lipschitz
hypothesis with Lemma C.2's power-perturbation bound across all `1 ≤ k ≤ p / 2`. -/
theorem ive_pel_admissible_params_of_pow_bound {ι : Type*} {d p N : ℕ} (hp : Even p) (hp0 : 0 < p)
    {u Δ C_PCMM C_T C_V : ℝ} (hCV : 0 ≤ C_V)
    (M : Matrix (Fin d) (Fin p) ℝ)
    (j : ι → Fin p)
    (ε_α : ι → ℂ)
    (Mtilde : ι → EuclideanSpace ℝ (Fin d))
    (hM : ‖M‖ ≤ C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)))
    (hPCMM : ∀ i, rmsNorm (Mtilde i -
        WithLp.toLp 2 ((M * (dctMatrix p)ᵀ) *ᵥ (iveVec p (iveRoot p (j i) + ε_α i)).ofLp)) ≤
        C_PCMM / Δ)
    (hpow : ∀ i, ∀ k : ℕ, 1 ≤ k → k ≤ p / 2 →
        ‖(iveRoot p (j i) + ε_α i) ^ k - (iveRoot p (j i)) ^ k‖ ≤ C_V * (k : ℝ) * ‖ε_α i‖)
    (hα : ∀ i, ‖ε_α i‖ ≤ ckksCanonicalBound N / Δ)
    (hcond : admissibleParamBound C_PCMM C_T C_V (ckksCanonicalBound N) Δ d p ≤ 1 / u) :
    ∀ i, rmsNorm (Mtilde i - tableCol M (j i)) ≤ 1 / u :=
  ive_pel_admissible_params hp hCV M j ε_α Mtilde hM hPCMM
    (fun i ↦ iveVec_lipschitz_of_pow_bound hp hp0 (iveRoot p (j i)) (ε_α i) (hpow i))
    hα hcond

/-- Measure-theoretic probability lift of **Theorem C.1 (`main.tex:818, 824`)**: if the joint
CKKS error bounds hold on an event of probability (measure) at least `p_good`, then the
multi-slot RMS correctness event `∀ i, ‖M̃_{j_i} - M_{j_i}‖_RMS ≤ 1 / u` holds with measure at
least `p_good`. -/
theorem ive_pel_admissible_params_prob {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {d p N : ℕ} (hp : Even p)
    {u Δ C_PCMM C_T C_V : ℝ} (hCV : 0 ≤ C_V)
    (M : Matrix (Fin d) (Fin p) ℝ)
    (j : ι → Fin p)
    (ε_α : Ω → ι → ℂ)
    (Mtilde : Ω → ι → EuclideanSpace ℝ (Fin d))
    (hM : ‖M‖ ≤ C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)))
    (hcond : admissibleParamBound C_PCMM C_T C_V (ckksCanonicalBound N) Δ d p ≤ 1 / u)
    {p_good : ENNReal}
    (hgood : p_good ≤ μ {ω |
      (∀ i, rmsNorm (Mtilde ω i -
          WithLp.toLp 2 ((M * (dctMatrix p)ᵀ) *ᵥ (iveVec p (iveRoot p (j i) + ε_α ω i)).ofLp)) ≤
          C_PCMM / Δ) ∧
      (∀ i, ‖iveVec p (iveRoot p (j i) + ε_α ω i) - iveVec p (iveRoot p (j i))‖ ≤
          C_V * (((p : ℝ) + 2) / Real.sqrt 12) * ‖ε_α ω i‖) ∧
      (∀ i, ‖ε_α ω i‖ ≤ ckksCanonicalBound N / Δ)}) :
    p_good ≤ μ {ω | ∀ i, rmsNorm (Mtilde ω i - tableCol M (j i)) ≤ 1 / u} := by
  refine hgood.trans (MeasureTheory.measure_mono fun ω hω ↦ ?_)
  exact ive_pel_admissible_params hp hCV M j (ε_α ω) (Mtilde ω) hM hω.1 hω.2.1 hω.2.2 hcond

/-! ### `S(Δ)` characterization and Corollary C.3 (Scale selection) -/

/-- The slack function `S(Δ)` defined in `main.tex:935-940`. -/
noncomputable def scaleSlack (Δ u C_PCMM C_V C_T : ℝ) (d p : ℕ) : ℝ :=
  (Δ / u - C_PCMM) *
    (Real.sqrt (d : ℝ) / (C_V * C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)))) *
    (Real.sqrt 12 / ((p : ℝ) + 2))

/-- The minimum admissible scaling factor `Δ_min` from Corollary C.3 (`eq:Delta-min`,
`main.tex:948-957`). -/
noncomputable def deltaMin (u C_PCMM C_V C_T C_0 : ℝ) (d p : ℕ) : ℝ :=
  u * C_PCMM +
    u * (C_V * C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
      (((p : ℝ) + 2) / Real.sqrt 12) * C_0

/-- Equivalence between `eq:app-sufficient-condition` and `C_0 ≤ S(Δ)` (`eq:main-cond-S`,
`main.tex:941-944`). -/
theorem admissibleParamBound_le_iff_le_scaleSlack
    {Δ u C_PCMM C_V C_T C_0 : ℝ} {d p : ℕ}
    (hΔ : 0 < Δ) (hu : 0 < u) (hCV : 0 < C_V) (hCT : 0 < C_T) (hd : 0 < d) :
    admissibleParamBound C_PCMM C_T C_V C_0 Δ d p ≤ 1 / u ↔
      C_0 ≤ scaleSlack Δ u C_PCMM C_V C_T d p := by
  unfold admissibleParamBound scaleSlack
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsdp : 0 < Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ) := by positivity
  have hs12 : 0 < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
  have hp2 : (0 : ℝ) < (p : ℝ) + 2 := by positivity
  set A : ℝ := (C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
    (C_V * (((p : ℝ) + 2) / Real.sqrt 12))
  have hA_pos : 0 < A := by positivity
  have hinv : A⁻¹ =
      (Real.sqrt (d : ℝ) / (C_V * C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)))) *
        (Real.sqrt 12 / ((p : ℝ) + 2)) := by
    dsimp only [A]
    field_simp
  rw [mul_assoc (Δ / u - C_PCMM), ← hinv]
  constructor
  · intro h
    have hmul : C_PCMM + A * C_0 ≤ Δ / u := by
      have h1 := mul_le_mul_of_nonneg_right h hΔ.le
      have hrew : (C_PCMM / Δ + A * (C_0 / Δ)) * Δ = C_PCMM + A * C_0 := by
        field_simp
      rw [hrew] at h1
      simpa [div_eq_inv_mul] using h1
    have hsub : A * C_0 ≤ Δ / u - C_PCMM := by linarith
    calc
      C_0 = A * C_0 * A⁻¹ := by field_simp
      _ ≤ (Δ / u - C_PCMM) * A⁻¹ := mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr hA_pos.le)
  · intro h
    have hmul : A * C_0 ≤ Δ / u - C_PCMM := by
      have h1 := mul_le_mul_of_nonneg_left h hA_pos.le
      have hrew : A * ((Δ / u - C_PCMM) * A⁻¹) = Δ / u - C_PCMM := by field_simp
      rwa [hrew] at h1
    have hadd : C_PCMM + A * C_0 ≤ Δ / u := by linarith
    have hdiv := div_le_div_of_nonneg_right hadd hΔ.le
    have hlhs : (C_PCMM + A * C_0) / Δ = C_PCMM / Δ + A * (C_0 / Δ) := by field_simp
    have hrhs : (Δ / u) / Δ = 1 / u := by field_simp
    rwa [hlhs, hrhs] at hdiv

/-- **Corollary C.3 (Scale selection, `eq:Delta-min`, `main.tex:946-959`)**: for `Δ > 0` and
`u > 0`, condition `eq:app-sufficient-condition` is equivalent to `Δ ≥ Δ_min`. -/
theorem admissibleParamBound_le_iff_deltaMin_le
    {Δ u C_PCMM C_V C_T C_0 : ℝ} {d p : ℕ}
    (hΔ : 0 < Δ) (hu : 0 < u) :
    admissibleParamBound C_PCMM C_T C_V C_0 Δ d p ≤ 1 / u ↔
      deltaMin u C_PCMM C_V C_T C_0 d p ≤ Δ := by
  unfold admissibleParamBound deltaMin
  have huΔ : 0 < u * Δ := mul_pos hu hΔ
  have hlhs :
      (C_PCMM / Δ +
        C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ) *
          (C_V * (((p : ℝ) + 2) / Real.sqrt 12)) * (C_0 / Δ)) * (u * Δ) =
      u * C_PCMM +
        u * (C_V * C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ)) *
          (((p : ℝ) + 2) / Real.sqrt 12) * C_0 := by
    field_simp
  have hrhs : (1 / u) * (u * Δ) = Δ := by field_simp
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h huΔ.le
    rwa [hlhs, hrhs] at h1
  · intro h
    have h' :
        (C_PCMM / Δ +
          C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ) *
            (C_V * (((p : ℝ) + 2) / Real.sqrt 12)) * (C_0 / Δ)) * (u * Δ) ≤
          (1 / u) * (u * Δ) := by
      rw [hlhs, hrhs]
      exact h
    exact le_of_mul_le_mul_right h' huΔ

/-- Direct equivalence between `C_0 ≤ S(Δ)` and `Δ ≥ Δ_min` (`main.tex:958`). -/
theorem le_scaleSlack_iff_deltaMin_le
    {Δ u C_PCMM C_V C_T C_0 : ℝ} {d p : ℕ}
    (hΔ : 0 < Δ) (hu : 0 < u) (hCV : 0 < C_V) (hCT : 0 < C_T) (hd : 0 < d) :
    C_0 ≤ scaleSlack Δ u C_PCMM C_V C_T d p ↔
      deltaMin u C_PCMM C_V C_T C_0 d p ≤ Δ :=
  (admissibleParamBound_le_iff_le_scaleSlack hΔ hu hCV hCT hd).symm.trans
    (admissibleParamBound_le_iff_deltaMin_le hΔ hu)

/-- **Corollary C.3 applied to IVE-PEL (`main.tex:946-959`)**: choosing `Δ ≥ Δ_min` ensures
RMS error at most `1 / u` for every packed slot. -/
theorem ive_pel_of_scale_selection {ι : Type*} {d p N : ℕ} (hp : Even p)
    {u Δ C_PCMM C_T C_V : ℝ} (hΔ : 0 < Δ) (hu : 0 < u) (hCV : 0 ≤ C_V)
    (M : Matrix (Fin d) (Fin p) ℝ)
    (j : ι → Fin p)
    (ε_α : ι → ℂ)
    (Mtilde : ι → EuclideanSpace ℝ (Fin d))
    (hM : ‖M‖ ≤ C_T * (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)))
    (hPCMM : ∀ i, rmsNorm (Mtilde i -
        WithLp.toLp 2 ((M * (dctMatrix p)ᵀ) *ᵥ (iveVec p (iveRoot p (j i) + ε_α i)).ofLp)) ≤
        C_PCMM / Δ)
    (hLip : ∀ i, ‖iveVec p (iveRoot p (j i) + ε_α i) - iveVec p (iveRoot p (j i))‖ ≤
        C_V * (((p : ℝ) + 2) / Real.sqrt 12) * ‖ε_α i‖)
    (hα : ∀ i, ‖ε_α i‖ ≤ ckksCanonicalBound N / Δ)
    (hΔmin : deltaMin u C_PCMM C_V C_T (ckksCanonicalBound N) d p ≤ Δ) :
    ∀ i, rmsNorm (Mtilde i - tableCol M (j i)) ≤ 1 / u :=
  ive_pel_admissible_params hp hCV M j ε_α Mtilde hM hPCMM hLip hα
    ((admissibleParamBound_le_iff_deltaMin_le hΔ hu).mpr hΔmin)

/-! ### Corollary C.4: Asymptotic parameter relation (`THMCOR`, `eq:logDelta-scale`) -/

private lemma sqrt_add_div_sqrt_eq {d p : ℕ} (hd : 0 < d) :
    (Real.sqrt (d : ℝ) + Real.sqrt (p : ℝ)) / Real.sqrt (d : ℝ) =
      1 + Real.sqrt ((p : ℝ) / (d : ℝ)) := by
  have hsd : Real.sqrt (d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [add_div, div_self hsd, Real.sqrt_div (Nat.cast_nonneg p)]

/-- **Corollary C.4 (first line of `eq:logDelta-scale`, `main.tex:961-974`, natural log)**:
assuming `C_PCMM = o(Δ / u)` and `Δ = Θ(Δ_min)` along a filter `l`,
`log Δ = log(C_V C_T · u · C_0 · (p + 2) · (1 + √(p / d))) + O(1)`. -/
theorem log_delta_asymptotic_with_constants {ι : Type*} {l : Filter ι}
    {C_V C_T : ℝ} (hCV : 0 < C_V) (hCT : 0 < C_T)
    {Δ u C_PCMM C_0 : ι → ℝ} {d p : ι → ℕ}
    (hΔ_pos : ∀ᶠ i in l, 0 < Δ i)
    (hu_pos : ∀ᶠ i in l, 0 < u i)
    (hC0_pos : ∀ᶠ i in l, 0 < C_0 i)
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    (hPCMM : C_PCMM =o[l] (fun i ↦ Δ i / u i))
    (hscale : Δ =Θ[l] (fun i ↦ deltaMin (u i) (C_PCMM i) C_V C_T (C_0 i) (d i) (p i))) :
    (fun i ↦ Real.log (Δ i) -
      Real.log (C_V * C_T * u i * C_0 i * ((p i : ℝ) + 2) *
        (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))))) =O[l] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨hbig1, hbig2⟩ := hscale
  obtain ⟨c₂', hc₂'⟩ := hbig1.bound
  obtain ⟨c₁', hc₁'⟩ := hbig2.bound
  set c₂ : ℝ := max c₂' 1
  set c₁ : ℝ := max c₁' 1
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmall : ∀ᶠ i in l, ‖C_PCMM i‖ ≤ (1 / (2 * c₂)) * ‖Δ i / u i‖ :=
    hPCMM.bound (by positivity : (0 : ℝ) < 1 / (2 * c₂))
  set B : ℝ := max |Real.log (2 * c₂ / Real.sqrt 12)|
    |Real.log (1 / ((c₁ + 1 / (2 * c₂)) * Real.sqrt 12))|
  refine Asymptotics.IsBigO.of_bound B ?_
  filter_upwards [hΔ_pos, hu_pos, hC0_pos, hd_pos, hc₂', hc₁', hsmall] with
    i hΔi hui hC0i hdi hle2 hle1 hsm
  set M_base : ℝ := C_V * C_T * u i * C_0 i * ((p i : ℝ) + 2) *
    (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ)))
  set M_main : ℝ := M_base / Real.sqrt 12
  have hMbase_pos : 0 < M_base := by positivity
  have hMmain_pos : 0 < M_main := by positivity
  have hdelta_eq : deltaMin (u i) (C_PCMM i) C_V C_T (C_0 i) (d i) (p i) =
      u i * C_PCMM i + M_main := by
    unfold deltaMin
    dsimp only [M_main, M_base]
    have h1 : C_V * C_T * (Real.sqrt (d i : ℝ) + Real.sqrt (p i : ℝ)) / Real.sqrt (d i : ℝ) =
        C_V * C_T * (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))) := by
      rw [mul_div_assoc, sqrt_add_div_sqrt_eq hdi]
    rw [h1]
    ring
  rw [hdelta_eq] at hle2 hle1
  have hsm_u : u i * |C_PCMM i| ≤ (1 / (2 * c₂)) * Δ i := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hΔi hui)] at hsm
    have hmul := mul_le_mul_of_nonneg_left hsm hui.le
    have hrew : u i * ((1 / (2 * c₂)) * (Δ i / u i)) = (1 / (2 * c₂)) * Δ i := by
      field_simp [hui.ne']
    rwa [hrew] at hmul
  have hΔ_upper : Δ i ≤ (2 * c₂ / Real.sqrt 12) * M_base := by
    have h1 : Δ i ≤ c₂ * |u i * C_PCMM i + M_main| := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hΔi] at hle2
      exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have h2 : |u i * C_PCMM i + M_main| ≤ u i * |C_PCMM i| + M_main := by
      calc
        |u i * C_PCMM i + M_main| ≤ |u i * C_PCMM i| + |M_main| := abs_add_le _ _
        _ = u i * |C_PCMM i| + M_main := by
            rw [abs_mul, abs_of_pos hui, abs_of_pos hMmain_pos]
    have h3 : c₂ * (u i * |C_PCMM i|) ≤ Δ i / 2 := by
      calc
        c₂ * (u i * |C_PCMM i|) ≤ c₂ * ((1 / (2 * c₂)) * Δ i) :=
          mul_le_mul_of_nonneg_left hsm_u hc₂_pos.le
        _ = Δ i / 2 := by field_simp [hc₂_pos.ne']
    have h4 : Δ i ≤ 2 * c₂ * M_main := by nlinarith
    dsimp only [M_main] at h4
    linarith [show 2 * c₂ * (M_base / Real.sqrt 12) = (2 * c₂ / Real.sqrt 12) * M_base by ring]
  have hΔ_lower : (1 / ((c₁ + 1 / (2 * c₂)) * Real.sqrt 12)) * M_base ≤ Δ i := by
    have h1 : |u i * C_PCMM i + M_main| ≤ c₁ * Δ i := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hΔi] at hle1
      exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔi.le)
    have h2 : M_main ≤ |u i * C_PCMM i + M_main| + u i * |C_PCMM i| := by
      have h4 : |M_main| ≤ |u i * C_PCMM i + M_main| + |u i * C_PCMM i| := by
        calc
          |M_main| = |(u i * C_PCMM i + M_main) + -(u i * C_PCMM i)| := by
            congr 1; ring
          _ ≤ |u i * C_PCMM i + M_main| + |-(u i * C_PCMM i)| := abs_add_le _ _
          _ = |u i * C_PCMM i + M_main| + |u i * C_PCMM i| := by rw [abs_neg]
      rw [abs_of_pos hMmain_pos, abs_mul, abs_of_pos hui] at h4
      exact h4
    have h3 : M_main ≤ (c₁ + 1 / (2 * c₂)) * Δ i := by linarith
    have hden_pos : 0 < c₁ + 1 / (2 * c₂) := by positivity
    have h4 : M_main / (c₁ + 1 / (2 * c₂)) ≤ Δ i :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    dsimp only [M_main] at h4
    have hrew : 1 / ((c₁ + 1 / (2 * c₂)) * Real.sqrt 12) * M_base =
        M_base / Real.sqrt 12 / (c₁ + 1 / (2 * c₂)) := by
      field_simp
    rwa [hrew]
  have hlog_sub : Real.log (Δ i) - Real.log M_base = Real.log (Δ i / M_base) :=
    (Real.log_div hΔi.ne' hMbase_pos.ne').symm
  have hratio_upper : Δ i / M_base ≤ 2 * c₂ / Real.sqrt 12 :=
    (div_le_iff₀ hMbase_pos).mpr hΔ_upper
  have hratio_lower : 1 / ((c₁ + 1 / (2 * c₂)) * Real.sqrt 12) ≤ Δ i / M_base :=
    (le_div_iff₀ hMbase_pos).mpr hΔ_lower
  have hlog_upper : Real.log (Δ i / M_base) ≤ Real.log (2 * c₂ / Real.sqrt 12) :=
    Real.log_le_log (div_pos hΔi hMbase_pos) hratio_upper
  have hlog_lower : Real.log (1 / ((c₁ + 1 / (2 * c₂)) * Real.sqrt 12)) ≤
      Real.log (Δ i / M_base) :=
    Real.log_le_log (by positivity) hratio_lower
  rw [Real.norm_eq_abs, norm_one, mul_one, hlog_sub, abs_le]
  constructor
  · have hB1 : |Real.log (1 / ((c₁ + 1 / (2 * c₂)) * Real.sqrt 12))| ≤ B := le_max_right _ _
    have hB2 := (abs_le.mp hB1).1
    linarith
  · have hB1 : |Real.log (2 * c₂ / Real.sqrt 12)| ≤ B := le_max_left _ _
    have hB2 := (abs_le.mp hB1).2
    linarith

/-- **Corollary C.4 (second line of `eq:logDelta-scale`, `main.tex:961-974`, natural log)**:
absorbing `C_V C_T` and `(p + 2) / p ∈ (1, 3]` into `O(1)` yields
`log Δ = log(u · C_0 · p · (1 + √(p / d))) + O(1)`. -/
theorem log_delta_asymptotic {ι : Type*} {l : Filter ι}
    {C_V C_T : ℝ} (hCV : 0 < C_V) (hCT : 0 < C_T)
    {Δ u C_PCMM C_0 : ι → ℝ} {d p : ι → ℕ}
    (hΔ_pos : ∀ᶠ i in l, 0 < Δ i)
    (hu_pos : ∀ᶠ i in l, 0 < u i)
    (hC0_pos : ∀ᶠ i in l, 0 < C_0 i)
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    (hp_pos : ∀ᶠ i in l, 0 < p i)
    (hPCMM : C_PCMM =o[l] (fun i ↦ Δ i / u i))
    (hscale : Δ =Θ[l] (fun i ↦ deltaMin (u i) (C_PCMM i) C_V C_T (C_0 i) (d i) (p i))) :
    (fun i ↦ Real.log (Δ i) -
      Real.log (u i * C_0 i * (p i : ℝ) *
        (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))))) =O[l] (fun _ ↦ (1 : ℝ)) := by
  have h1 := log_delta_asymptotic_with_constants hCV hCT hΔ_pos hu_pos hC0_pos hd_pos hPCMM hscale
  have hdiff : (fun i ↦
      Real.log (C_V * C_T * u i * C_0 i * ((p i : ℝ) + 2) *
        (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ)))) -
      Real.log (u i * C_0 i * (p i : ℝ) *
        (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))))) =O[l] (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|Real.log (C_V * C_T)| + Real.log 3) ?_
    filter_upwards [hu_pos, hC0_pos, hp_pos] with i hui hC0i hpi
    have hp_real : (1 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hpi
    have hp_pos' : (0 : ℝ) < (p i : ℝ) := by positivity
    have hnum_pos : 0 < C_V * C_T * u i * C_0 i * ((p i : ℝ) + 2) *
        (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))) := by positivity
    have hden_pos : 0 < u i * C_0 i * (p i : ℝ) *
        (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))) := by positivity
    have hratio :
        (C_V * C_T * u i * C_0 i * ((p i : ℝ) + 2) *
          (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ)))) /
        (u i * C_0 i * (p i : ℝ) *
          (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ)))) =
        (C_V * C_T) * (((p i : ℝ) + 2) / (p i : ℝ)) := by
      have hfac : 1 + Real.sqrt ((p i : ℝ) / (d i : ℝ)) ≠ 0 := by positivity
      field_simp [hui.ne', hC0i.ne', hp_pos'.ne', hfac]
    rw [← Real.log_div hnum_pos.ne' hden_pos.ne', hratio,
      Real.log_mul (mul_pos hCV hCT).ne' (by positivity), Real.norm_eq_abs, norm_one, mul_one]
    have hlog_p : 0 ≤ Real.log (((p i : ℝ) + 2) / (p i : ℝ)) :=
      Real.log_nonneg ((one_le_div hp_pos').mpr (by linarith))
    have hlog_p3 : Real.log (((p i : ℝ) + 2) / (p i : ℝ)) ≤ Real.log 3 := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hp_pos']
      linarith
    calc
      |Real.log (C_V * C_T) + Real.log (((p i : ℝ) + 2) / (p i : ℝ))|
          ≤ |Real.log (C_V * C_T)| + |Real.log (((p i : ℝ) + 2) / (p i : ℝ))| := abs_add_le _ _
      _ = |Real.log (C_V * C_T)| + Real.log (((p i : ℝ) + 2) / (p i : ℝ)) := by
          rw [abs_of_nonneg hlog_p]
      _ ≤ |Real.log (C_V * C_T)| + Real.log 3 := by linarith
  have hsum := h1.add hdiff
  refine hsum.congr' (Filter.Eventually.of_forall fun i ↦ ?_) Filter.EventuallyEq.rfl
  ring

/-- **Corollary C.4 (first line of `eq:logDelta-scale`, `main.tex:961-974`, base `b > 1`)**:
bit-length form using `Real.logb b` (e.g. `b = 2`). -/
theorem logb_delta_asymptotic_with_constants {ι : Type*} {l : Filter ι}
    {b C_V C_T : ℝ} (hCV : 0 < C_V) (hCT : 0 < C_T)
    {Δ u C_PCMM C_0 : ι → ℝ} {d p : ι → ℕ}
    (hΔ_pos : ∀ᶠ i in l, 0 < Δ i)
    (hu_pos : ∀ᶠ i in l, 0 < u i)
    (hC0_pos : ∀ᶠ i in l, 0 < C_0 i)
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    (hPCMM : C_PCMM =o[l] (fun i ↦ Δ i / u i))
    (hscale : Δ =Θ[l] (fun i ↦ deltaMin (u i) (C_PCMM i) C_V C_T (C_0 i) (d i) (p i))) :
    (fun i ↦ Real.logb b (Δ i) -
      Real.logb b (C_V * C_T * u i * C_0 i * ((p i : ℝ) + 2) *
        (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))))) =O[l] (fun _ ↦ (1 : ℝ)) := by
  have h := (log_delta_asymptotic_with_constants hCV hCT hΔ_pos hu_pos hC0_pos hd_pos hPCMM hscale)
    |>.const_mul_left (Real.log b)⁻¹
  refine h.congr' (Filter.Eventually.of_forall fun i ↦ ?_) Filter.EventuallyEq.rfl
  simp only [Real.logb]
  ring

/-- **Corollary C.4 (second line of `eq:logDelta-scale`, `main.tex:961-974`, base `b > 1`)**:
bit-length form `log_b Δ = log_b(u · C_0 · p · (1 + √(p / d))) + O(1)`. -/
theorem logb_delta_asymptotic {ι : Type*} {l : Filter ι}
    {b C_V C_T : ℝ} (hCV : 0 < C_V) (hCT : 0 < C_T)
    {Δ u C_PCMM C_0 : ι → ℝ} {d p : ι → ℕ}
    (hΔ_pos : ∀ᶠ i in l, 0 < Δ i)
    (hu_pos : ∀ᶠ i in l, 0 < u i)
    (hC0_pos : ∀ᶠ i in l, 0 < C_0 i)
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    (hp_pos : ∀ᶠ i in l, 0 < p i)
    (hPCMM : C_PCMM =o[l] (fun i ↦ Δ i / u i))
    (hscale : Δ =Θ[l] (fun i ↦ deltaMin (u i) (C_PCMM i) C_V C_T (C_0 i) (d i) (p i))) :
    (fun i ↦ Real.logb b (Δ i) -
      Real.logb b (u i * C_0 i * (p i : ℝ) *
        (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))))) =O[l] (fun _ ↦ (1 : ℝ)) := by
  have h := (log_delta_asymptotic hCV hCT hΔ_pos hu_pos hC0_pos hd_pos hp_pos hPCMM hscale)
    |>.const_mul_left (Real.log b)⁻¹
  refine h.congr' (Filter.Eventually.of_forall fun i ↦ ?_) Filter.EventuallyEq.rfl
  simp only [Real.logb]
  ring

/-! ### Corollary C.5: Query-size accounting (`main.tex:976-997`) -/

/-- Query communication cost `128 + (N / 2) log_b Q_0` in base-`b` bits (`main.tex:980`;
for bit accounting take `b = 2`). -/
noncomputable def querySizeBits (b : ℝ) (N : ℕ) (Q₀ : ℝ) : ℝ :=
  128 + ((N : ℝ) / 2) * Real.logb b Q₀

/-- Amortized multiplicative query overhead `(128 + (N / 2) log_b Q_0) / ((N / 2) log_b p)`
relative to the `log_b p`-bit plaintext index representation (`main.tex:985`). -/
noncomputable def amortizedQueryOverhead (b : ℝ) (N : ℕ) (Q₀ : ℝ) (p : ℕ) : ℝ :=
  querySizeBits b N Q₀ / (((N : ℝ) / 2) * Real.logb b (p : ℝ))

/-- **Corollary C.5 (exact algebraic identity, `main.tex:985-989`)**:
`(128 + (N / 2) log_b Q_0) / ((N / 2) log_b p) = log_b Q_0 / log_b p + 256 / (N log_b p)`. -/
theorem amortizedQueryOverhead_eq {b Q₀ : ℝ} {N p : ℕ}
    (hb : 1 < b) (hN : 0 < N) (hp : 2 ≤ p) :
    amortizedQueryOverhead b N Q₀ p =
      Real.logb b Q₀ / Real.logb b (p : ℝ) +
        256 / ((N : ℝ) * Real.logb b (p : ℝ)) := by
  unfold amortizedQueryOverhead querySizeBits
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.logb b (p : ℝ) := Real.logb_pos hb hp_gt
  have hlogp_ne : Real.logb b (p : ℝ) ≠ 0 := hlogp_pos.ne'
  field_simp [hN_ne, hlogp_ne]
  ring

/-- **Corollary C.5 (asymptotic overhead expansion, `main.tex:991-996`)**: with `Q_0 = Δ` and
the asymptotic parameter relation of Corollary C.4, the amortized multiplicative overhead equals
`1 + log_b(u C_0 (1 + √(p / d))) / log_b p + 256 / (N log_b p) + O(1 / log_b p)`. -/
theorem amortizedQueryOverhead_asymptotic {ι : Type*} {l : Filter ι}
    {b C_V C_T : ℝ} (hb : 1 < b) (hCV : 0 < C_V) (hCT : 0 < C_T)
    {Δ u C_PCMM C_0 : ι → ℝ} {d p N : ι → ℕ}
    (hΔ_pos : ∀ᶠ i in l, 0 < Δ i)
    (hu_pos : ∀ᶠ i in l, 0 < u i)
    (hC0_pos : ∀ᶠ i in l, 0 < C_0 i)
    (hd_pos : ∀ᶠ i in l, 0 < d i)
    (hp_ge : ∀ᶠ i in l, 2 ≤ p i)
    (hN_pos : ∀ᶠ i in l, 0 < N i)
    (hPCMM : C_PCMM =o[l] (fun i ↦ Δ i / u i))
    (hscale : Δ =Θ[l] (fun i ↦ deltaMin (u i) (C_PCMM i) C_V C_T (C_0 i) (d i) (p i))) :
    (fun i ↦ amortizedQueryOverhead b (N i) (Δ i) (p i) -
      (1 + Real.logb b (u i * C_0 i * (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ)))) /
          Real.logb b (p i : ℝ) +
        256 / ((N i : ℝ) * Real.logb b (p i : ℝ)))) =O[l]
      (fun i ↦ 1 / Real.logb b (p i : ℝ)) := by
  have hp_pos : ∀ᶠ i in l, 0 < p i := hp_ge.mono fun _ h ↦ by omega
  have hlogΔ := logb_delta_asymptotic (b := b) hCV hCT hΔ_pos hu_pos hC0_pos hd_pos hp_pos
    hPCMM hscale
  have hmul := hlogΔ.mul (Asymptotics.isBigO_refl (fun i ↦ 1 / Real.logb b (p i : ℝ)) l)
  refine hmul.congr' ?_ (Filter.Eventually.of_forall fun i ↦ by ring)
  filter_upwards [hu_pos, hC0_pos, hp_ge, hN_pos] with i hui hC0i hpi hNi
  rw [amortizedQueryOverhead_eq hb hNi hpi]
  have hp_gt : (1 : ℝ) < (p i : ℝ) := by exact_mod_cast (by omega : 1 < p i)
  have hlogp_ne : Real.logb b (p i : ℝ) ≠ 0 := (Real.logb_pos hb hp_gt).ne'
  have hp_ne : (p i : ℝ) ≠ 0 := by positivity
  have hfac_ne : u i * C_0 i * (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))) ≠ 0 := by positivity
  have hsplit_arg :
      u i * C_0 i * (p i : ℝ) * (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ))) =
        (p i : ℝ) * (u i * C_0 i * (1 + Real.sqrt ((p i : ℝ) / (d i : ℝ)))) := by ring
  rw [hsplit_arg, Real.logb_mul hp_ne hfac_ne]
  field_simp [hlogp_ne]
  ring

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate concrete witness inhabiting every hypothesis of Theorem C.1
(`ive_pel_admissible_params`) and Lemma C.2 (`ive_pel_admissible_params_of_pow_bound`)
simultaneously, with `p = 4`, `d = 4`, `N = 16`, `u = 10`, nonzero embedding table `M = I₄`,
nonzero input perturbation `ε_α`, and nonzero PCMM error `ε_PCMM`. -/
theorem ive_pel_admissible_params_nonvacuous :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 8 → Fin 4) (ε_α : Fin 8 → ℂ)
      (Mtilde : Fin 8 → EuclideanSpace ℝ (Fin 4)) (u Δ C_PCMM C_T C_V : ℝ),
      M ≠ 0 ∧ (∀ i, ε_α i ≠ 0) ∧
      0 < u ∧ 0 < Δ ∧ 0 < C_V ∧ 0 < C_T ∧
      ‖M‖ ≤ C_T * (Real.sqrt (4 : ℝ) + Real.sqrt (4 : ℝ)) ∧
      (∀ i, rmsNorm (Mtilde i -
          WithLp.toLp 2 ((M * (dctMatrix 4)ᵀ) *ᵥ (iveVec 4 (iveRoot 4 (j i) + ε_α i)).ofLp)) ≤
          C_PCMM / Δ) ∧
      (∀ i, ∀ k : ℕ, 1 ≤ k → k ≤ 4 / 2 →
          ‖(iveRoot 4 (j i) + ε_α i) ^ k - (iveRoot 4 (j i)) ^ k‖ ≤
            C_V * (k : ℝ) * ‖ε_α i‖) ∧
      (∀ i, ‖ε_α i‖ ≤ ckksCanonicalBound 16 / Δ) ∧
      admissibleParamBound C_PCMM C_T C_V (ckksCanonicalBound 16) Δ 4 4 ≤ 1 / u ∧
      (∀ i, rmsNorm (Mtilde i - tableCol M (j i)) ≤ 1 / u) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := 1
  let j : Fin 8 → Fin 4 := fun i ↦ ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
  let ε_α : Fin 8 → ℂ := fun _ ↦ ((1 / 10000 : ℝ) : ℂ)
  let δ_vec : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ ↦ (1 / 100000 : ℝ))
  let Mtilde : Fin 8 → EuclideanSpace ℝ (Fin 4) := fun i ↦
    WithLp.toLp 2 ((M * (dctMatrix 4)ᵀ) *ᵥ (iveVec 4 (iveRoot 4 (j i) + ε_α i)).ofLp) + δ_vec
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hM_bound : ‖M‖ ≤ (1 : ℝ) * (Real.sqrt ((4 : ℕ) : ℝ) + Real.sqrt ((4 : ℕ) : ℝ)) := by
    have hM1 : ‖M‖ ≤ 1 := by
      change ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ ≤ 1
      have hdiag : (1 : Matrix (Fin 4) (Fin 4) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
        ext a b
        simp [Matrix.one_apply, Matrix.diagonal]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
    rw [h4]
    linarith
  have hPCMM_bound : ∀ i, rmsNorm (Mtilde i -
      WithLp.toLp 2 ((M * (dctMatrix 4)ᵀ) *ᵥ (iveVec 4 (iveRoot 4 (j i) + ε_α i)).ofLp)) ≤
      (1 : ℝ) / 100000 := by
    intro i
    have hdiff : Mtilde i -
        WithLp.toLp 2 ((M * (dctMatrix 4)ᵀ) *ᵥ (iveVec 4 (iveRoot 4 (j i) + ε_α i)).ofLp) =
        δ_vec := by
      simp [Mtilde]
    rw [hdiff]
    have hsq : rmsNorm δ_vec ^ 2 = (1 / 100000 : ℝ) ^ 2 := by
      rw [rmsNorm_sq]
      simp [δ_vec]
    have hnn := rmsNorm_nonneg δ_vec
    nlinarith
  have hpow_bound : ∀ i, ∀ k : ℕ, 1 ≤ k → k ≤ 4 / 2 →
      ‖(iveRoot 4 (j i) + ε_α i) ^ k - (iveRoot 4 (j i)) ^ k‖ ≤
        (2 : ℝ) * (k : ℝ) * ‖ε_α i‖ := by
    intro i k hk1 hk2
    have hnormε : ‖ε_α i‖ = 1 / 10000 := by simp [ε_α]
    have hk_le : (k : ℝ) * ‖ε_α i‖ ≤ 1 := by
      have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
      rw [hnormε]
      linarith
    have hexp := pow_sub_bound_of_norm_eq_one (norm_iveRoot 4 (j i)) hk_le
    have he2 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hk0 : 0 ≤ (k : ℝ) * ‖ε_α i‖ := by positivity
    nlinarith
  have hα_bound : ∀ i, ‖ε_α i‖ ≤ ckksCanonicalBound 16 / 100000 := by
    intro i
    have hnormε : ‖ε_α i‖ = 1 / 10000 := by simp [ε_α]
    rw [hnormε, ckksCanonicalBound, ckksCoeffBound_eq, h16]
    norm_num
  have hcond_bound :
      admissibleParamBound 1 1 2 (ckksCanonicalBound 16) 100000 4 4 ≤ 1 / 10 := by
    unfold admissibleParamBound ckksCanonicalBound
    rw [ckksCoeffBound_eq, h4, h16]
    have h12 : (3 : ℝ) < Real.sqrt 12 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hdiv : (((4 : ℕ) : ℝ) + 2) / Real.sqrt 12 < 6 / 3 := by
      rw [show (((4 : ℕ) : ℝ) + 2) = 6 by norm_num]
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) h12
    nlinarith
  refine ⟨M, j, ε_α, Mtilde, 10, 100000, 1, 1, 2, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, hM_bound, hPCMM_bound, hpow_bound, hα_bound, hcond_bound, ?_⟩
  · intro h0
    have h00 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ ↦ A 0 0) h0
    simp [M] at h00
  · intro i
    norm_num [ε_α]
  · exact ive_pel_admissible_params_of_pow_bound ⟨2, rfl⟩ (by omega) (by norm_num)
      M j ε_α Mtilde hM_bound hPCMM_bound hpow_bound hα_bound hcond_bound

/-- Concrete non-degenerate asymptotic sequence along `Filter.atTop` inhabiting all hypotheses of
Corollaries C.4 (`logb_delta_asymptotic`) and C.5 (`amortizedQueryOverhead_asymptotic`) with
growing even index size `p(n) = 2(n + 1)`, fixed embedding dimension `d(n) = 64`, ring degree
`N(n) = 256`, `u(n) = 100`, `C_0(n) = ckksCanonicalBound 256`, `C_PCMM(n) = 1`, and
`Δ(n) = deltaMin ...`. -/
theorem asymptotic_corollaries_nonvacuous :
    let u : ℕ → ℝ := fun _ ↦ 100
    let C_PCMM : ℕ → ℝ := fun _ ↦ 1
    let C_0 : ℕ → ℝ := fun _ ↦ ckksCanonicalBound 256
    let d : ℕ → ℕ := fun _ ↦ 64
    let p : ℕ → ℕ := fun n ↦ 2 * (n + 1)
    let N : ℕ → ℕ := fun _ ↦ 256
    let Δ : ℕ → ℝ := fun n ↦ deltaMin (u n) (C_PCMM n) 2 1 (C_0 n) (d n) (p n)
    (C_PCMM =o[Filter.atTop] (fun n ↦ Δ n / u n)) ∧
    (Δ =Θ[Filter.atTop] (fun n ↦ deltaMin (u n) (C_PCMM n) 2 1 (C_0 n) (d n) (p n))) ∧
    ((fun n ↦ amortizedQueryOverhead 2 (N n) (Δ n) (p n) -
      (1 + Real.logb 2 (u n * C_0 n * (1 + Real.sqrt ((p n : ℝ) / (d n : ℝ)))) /
          Real.logb 2 (p n : ℝ) +
        256 / ((N n : ℝ) * Real.logb 2 (p n : ℝ)))) =O[Filter.atTop]
      (fun n ↦ 1 / Real.logb 2 (p n : ℝ))) := by
  intro u C_PCMM C_0 d p N Δ
  have hC0 : 0 < ckksCanonicalBound 256 := ckksCanonicalBound_pos (by omega)
  have hΔ_pos : ∀ n : ℕ, 0 < Δ n := fun n ↦ by
    dsimp only [Δ, deltaMin, u, C_PCMM, C_0, d, p]
    positivity
  have hPCMM : C_PCMM =o[Filter.atTop] (fun n ↦ Δ n / u n) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcoeff_pos : 0 < 2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256 := by positivity
    obtain ⟨M, hM⟩ :=
      exists_nat_gt (1 / (c * (2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256)))
    refine Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
    have hdiv_ge : (2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256) * (n : ℝ) ≤ Δ n / u n := by
      dsimp only [Δ, deltaMin, u, C_PCMM, C_0, d, p]
      have hratio : 1 ≤ (Real.sqrt ((64 : ℕ) : ℝ) + Real.sqrt ((2 * (n + 1) : ℕ) : ℝ)) /
          Real.sqrt ((64 : ℕ) : ℝ) := by
        rw [sqrt_add_div_sqrt_eq (by omega)]
        linarith [Real.sqrt_nonneg (((2 * (n + 1) : ℕ) : ℝ) / ((64 : ℕ) : ℝ))]
      have hpn : (n : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) + 2 := by push_cast; linarith
      have hterm :
          2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256 * (n : ℝ) ≤
            2 * 1 * ((Real.sqrt ((64 : ℕ) : ℝ) + Real.sqrt ((2 * (n + 1) : ℕ) : ℝ)) /
              Real.sqrt ((64 : ℕ) : ℝ)) *
              ((((2 * (n + 1) : ℕ) : ℝ) + 2) / Real.sqrt 12) * ckksCanonicalBound 256 := by
        have h1 : 2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256 * (n : ℝ) ≤
            2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256 *
              (((2 * (n + 1) : ℕ) : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hpn hcoeff_pos.le
        have h2 :
            2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256 * (((2 * (n + 1) : ℕ) : ℝ) + 2) =
            2 * 1 * 1 * ((((2 * (n + 1) : ℕ) : ℝ) + 2) / Real.sqrt 12) *
              ckksCanonicalBound 256 := by ring
        have h3 :
            2 * 1 * 1 * ((((2 * (n + 1) : ℕ) : ℝ) + 2) / Real.sqrt 12) * ckksCanonicalBound 256 ≤
            2 * 1 * ((Real.sqrt ((64 : ℕ) : ℝ) + Real.sqrt ((2 * (n + 1) : ℕ) : ℝ)) /
              Real.sqrt ((64 : ℕ) : ℝ)) *
              ((((2 * (n + 1) : ℕ) : ℝ) + 2) / Real.sqrt 12) * ckksCanonicalBound 256 := by
          gcongr
        linarith
      have hsimp :
          (100 * 1 + 100 * (2 * 1 * (Real.sqrt ((64 : ℕ) : ℝ) +
              Real.sqrt ((2 * (n + 1) : ℕ) : ℝ)) / Real.sqrt ((64 : ℕ) : ℝ)) *
              ((((2 * (n + 1) : ℕ) : ℝ) + 2) / Real.sqrt 12) * ckksCanonicalBound 256) / 100 =
          1 + 2 * 1 * ((Real.sqrt ((64 : ℕ) : ℝ) + Real.sqrt ((2 * (n + 1) : ℕ) : ℝ)) /
              Real.sqrt ((64 : ℕ) : ℝ)) *
              ((((2 * (n + 1) : ℕ) : ℝ) + 2) / Real.sqrt 12) * ckksCanonicalBound 256 := by ring
      rw [hsimp]
      linarith
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcm : 1 ≤ c * ((2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256) * (n : ℝ)) := by
      have h1 : 1 < c * (2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256) * (M : ℝ) := by
        exact (div_lt_iff₀ (mul_pos hc hcoeff_pos)).mp hM |>.trans_eq (by ring)
      have h2 : c * (2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256) * (M : ℝ) ≤
          c * (2 * 1 * (1 / Real.sqrt 12) * ckksCanonicalBound 256) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hMn (mul_pos hc hcoeff_pos).le
      linarith
    have hΔu_pos : 0 < Δ n / u n := div_pos (hΔ_pos n) (by norm_num [u])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hΔu_pos]
    dsimp only [C_PCMM]
    rw [abs_one]
    nlinarith
  have hscale : Δ =Θ[Filter.atTop]
      (fun n ↦ deltaMin (u n) (C_PCMM n) 2 1 (C_0 n) (d n) (p n)) :=
    Asymptotics.isTheta_refl _ _
  refine ⟨hPCMM, hscale, ?_⟩
  exact amortizedQueryOverhead_asymptotic (b := 2) (by norm_num) (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall hΔ_pos)
    (Filter.Eventually.of_forall fun _ ↦ by norm_num [u])
    (Filter.Eventually.of_forall fun _ ↦ hC0)
    (Filter.Eventually.of_forall fun _ ↦ by norm_num [d])
    (Filter.Eventually.of_forall fun n ↦ by dsimp only [p]; omega)
    (Filter.Eventually.of_forall fun _ ↦ by norm_num [N])
    hPCMM hscale

end Papers.arxiv_2606_03191
