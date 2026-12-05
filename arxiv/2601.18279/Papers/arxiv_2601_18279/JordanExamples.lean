module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiale Tang and Bin Zhu,
"Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors",
arXiv:2601.18279 (v1), https://arxiv.org/abs/2601.18279.
Original paper copyright (c) 2026 Jiale Tang and Bin Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv_2601_18279/README.md.
-/

public import PaperLib.Analysis.Matrix.Keldysh
public import Papers.arxiv_2601_18279.SignalModel

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Single-Pole and Two-Pole Jordan G-Filter Banks

This module formalizes the single-pole bandpass Jordan G-filter bank (`jordanFilterMatrix`,
`jordanFilterVec`), the delay filter bank special case (`p₁ = 0`), the strict global
passband peak at `θ = φ` (`norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq_lt`), and the
two-pole block-diagonal Jordan G-filter bank (`twoPoleFilterMatrix`,
`twoPoleFilterVec`) from `arXiv:2601.18279v1`.

## Main declarations

- `jordanFilterMatrix`, `jordanFilterMatrix_def`, `jordanFilterMatrix_apply`,
  `jordanFilterVec`, `jordanFilterVec_def`, `jordanFilterVec_apply`.
- `isReachablePair_jordanFilterMatrix`, `isComplexSchurStable_jordanFilterMatrix`,
  `isGFilter_jordanFilterMatrix`.
- `gFilterTransfer_jordanFilterMatrix`, `gFilterTransfer_jordanFilterMatrix_zero`,
  `gFilterZeroInitState_jordanFilterMatrix_zero`,
  `norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq_lt`,
  `isMaxOn_norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq`.
- `twoPoleFilterMatrix`, `twoPoleFilterMatrix_def`,
  `twoPoleFilterMatrix_apply`, `twoPoleFilterVec`, `twoPoleFilterVec_def`,
  `twoPoleFilterVec_apply`, `twoPoleFilterVec_inl`, `twoPoleFilterVec_inr`.
- `isComplexSchurStable_twoPoleFilterMatrix`, `isReachablePair_twoPoleFilterMatrix`,
  `isGFilter_twoPoleFilterMatrix`.
- `gFilterTransfer_twoPoleFilterMatrix_inl`,
  `gFilterTransfer_twoPoleFilterMatrix_inr`,
  `gFilterFreqVec_twoPoleFilterMatrix_inl`,
  `gFilterFreqVec_twoPoleFilterMatrix_inr`,
  `norm_toLp_gFilterFreqVec_twoPoleFilterMatrix_sq`.

## Source correspondence

Corresponds to Examples 1 and 2 in Section 2 of `arXiv:2601.18279v1`:
- `\label{trans_func_filter_bank}`, `\eqref{delay_filter}`, and `\label{fig:filter-gain-one}`:
  `jordanFilterMatrix`, `jordanFilterVec`, `isGFilter_jordanFilterMatrix`,
  `gFilterTransfer_jordanFilterMatrix`, `gFilterTransfer_jordanFilterMatrix_zero`,
  `gFilterZeroInitState_jordanFilterMatrix_zero`,
  `norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq_lt`,
  `isMaxOn_norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq`.
- `\label{filter-gaintwo-example}` and `\label{fig:filter-gain-two}`:
  `twoPoleFilterMatrix`, `twoPoleFilterVec`, `isGFilter_twoPoleFilterMatrix`,
  `gFilterTransfer_twoPoleFilterMatrix_inl`,
  `gFilterTransfer_twoPoleFilterMatrix_inr`,
  `norm_toLp_gFilterFreqVec_twoPoleFilterMatrix_sq`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_18279

section JordanGFilterExamples

private lemma norm_exp_I_mul_ofReal' (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma injOn_exp_I_mul_Ico_two_pi' :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
      (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hre : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have hmul : Complex.I * ((θ₁ : ℂ) - (θ₂ : ℂ) - (k : ℂ) * (2 * (Real.pi : ℂ))) = 0 := by
      linear_combination hk
    have hre0 := congrArg Complex.re ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.zero_re] at hre0
    linarith
  have hk_lt : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using
    (show (k : ℝ) < 1 by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, Real.pi_pos]))
  have hk_gt : (-1 : ℤ) < k := Int.cast_lt.mp (by simpa using
    (show (-1 : ℝ) < (k : ℝ) by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, Real.pi_pos]))
  have hk0 : k = 0 := by omega
  subst hk0; simpa using hre

private lemma sum_smul_mulVec' {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (M : ι → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (∑ k ∈ s, c k • M k) *ᵥ v = ∑ k ∈ s, c k • (M k *ᵥ v) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun N ↦ N *ᵥ v
      map_add' := fun N₁ N₂ ↦ add_mulVec N₁ N₂ v
      map_smul' := fun r N ↦ smul_mulVec r N v }
  exact (map_sum L (fun k ↦ c k • M k) s).trans (Finset.sum_congr rfl fun k _ ↦ L.map_smul _ _)

private lemma aeval_mulVec_eq_sum' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (P : Polynomial ℂ) :
    Polynomial.aeval A P *ᵥ v =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (A ^ k *ᵥ v) := by
  have haeval : Polynomial.aeval A P =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • A ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [haeval, sum_smul_mulVec']

private lemma fin_castAdd_ne_natAdd {n₁ n₂ : ℕ} (i : Fin n₁) (j : Fin n₂) :
    Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Single-pole $n \times n$ upper-triangular Jordan G-filter state matrix $J_n(p_1)$ with pole
$p_1 \in \mathbb{C}$ on the main diagonal and $1$ on the first superdiagonal. -/
def jordanFilterMatrix (p₁ : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.jordanBlock p₁ n

/-- Definitional unfolding of `jordanFilterMatrix`. -/
theorem jordanFilterMatrix_def (p₁ : ℂ) (n : ℕ) :
    jordanFilterMatrix p₁ n = Matrix.jordanBlock p₁ n := rfl

@[simp, grind =] theorem jordanFilterMatrix_apply (p₁ : ℂ) (n : ℕ) (i j : Fin n) :
    jordanFilterMatrix p₁ n i j = if i = j then p₁ else if i.1 + 1 = j.1 then 1 else 0 := rfl

/-- Standard unit vector $\mathbf{b} = [0, \dots, 0, 1]^\top \in \mathbb{C}^n$ for the Jordan
G-filter bank. -/
def jordanFilterVec (n : ℕ) : Fin n → ℂ := fun i ↦ if i.1 + 1 = n then 1 else 0

/-- Definitional unfolding of `jordanFilterVec`. -/
theorem jordanFilterVec_def (n : ℕ) :
    jordanFilterVec n = fun i ↦ if i.1 + 1 = n then 1 else 0 := rfl

@[simp, grind =] theorem jordanFilterVec_apply (n : ℕ) (i : Fin n) :
    jordanFilterVec n i = if i.1 + 1 = n then 1 else 0 := rfl

private lemma jordanBlock_zero_pow_apply (n k : ℕ) (i j : Fin n) :
    (Matrix.jordanBlock (0 : ℂ) n ^ k) i j = if i.1 + k = j.1 then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have h0 : ∀ l : Fin n, Matrix.jordanBlock (0 : ℂ) n i l =
        if i.1 + 1 = l.1 then 1 else 0 := fun l ↦ by
      rw [Matrix.jordanBlock_apply]
      split_ifs with h1 h2
      · subst h1; exfalso; omega
      · rfl
      · rfl
      · rfl
    simp_rw [h0, ih]
    by_cases hlt : i.1 + 1 < n
    · let l₀ : Fin n := ⟨i.1 + 1, hlt⟩
      rw [Finset.sum_eq_single l₀]
      · simp only [l₀, ↓reduceIte, one_mul]
        split_ifs <;> [rfl; (exfalso; omega); (exfalso; omega); rfl]
      · intro l _ hl; simp [show i.1 + 1 ≠ l.1 from fun heq ↦ hl (Fin.ext heq.symm)]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ l₀))
    · rw [Finset.sum_eq_zero]
      · split_ifs <;> [(exfalso; have := j.isLt; omega); rfl]
      · intro l _; have := l.isLt; simp [show i.1 + 1 ≠ l.1 by omega]

private lemma jordanBlock_zero_pow_self (n : ℕ) : Matrix.jordanBlock (0 : ℂ) n ^ n = 0 := by
  ext i j; rw [jordanBlock_zero_pow_apply, Matrix.zero_apply]
  split_ifs <;> [(exfalso; have := j.isLt; omega); rfl]

private lemma jordanBlock_zero_pow_mulVec_jordanFilterVec (n k : ℕ) (i : Fin n) :
    (Matrix.jordanBlock (0 : ℂ) n ^ k *ᵥ jordanFilterVec n) i =
      if i.1 + 1 + k = n then 1 else 0 := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [jordanBlock_zero_pow_apply, jordanFilterVec_apply]
  by_cases hlt : i.1 + k < n
  · let j₀ : Fin n := ⟨i.1 + k, hlt⟩
    rw [Finset.sum_eq_single j₀]
    · simp only [j₀, ↓reduceIte, one_mul]
      split_ifs <;> [rfl; (exfalso; omega); (exfalso; omega); rfl]
    · intro j _ hj; simp [show i.1 + k ≠ j.1 from fun heq ↦ hj (Fin.ext heq.symm)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  · rw [Finset.sum_eq_zero]
    · split_ifs <;> [(exfalso; omega); rfl]
    · intro j _; have := j.isLt; simp [show i.1 + k ≠ j.1 by omega]

/-- For every $p_1 \in \mathbb{C}$ and $n \in \mathbb{N}$, the Jordan pair
`(jordanFilterMatrix p₁ n, jordanFilterVec n)` is reachable. -/
theorem isReachablePair_jordanFilterMatrix (p₁ : ℂ) (n : ℕ) :
    IsReachablePair (jordanFilterMatrix p₁ n) (jordanFilterVec n) := by
  rw [← range_controllabilityVectorMatrix_eq_top_iff, eq_top_iff]
  intro x _
  have hshift : Matrix.jordanBlock (0 : ℂ) n =
      jordanFilterMatrix p₁ n + (-p₁) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    rw [Matrix.jordanBlock_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      jordanFilterMatrix_apply]
    split_ifs <;> simp_all
  have hcomm : Commute (jordanFilterMatrix p₁ n)
      ((-p₁) • (1 : Matrix (Fin n) (Fin n) ℂ)) := (Commute.one_right _).smul_right (-p₁)
  have hcast (k : ℕ) : (k : Matrix (Fin n) (Fin n) ℂ) =
      (k : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext a b; simp [Matrix.one_apply, Matrix.natCast_apply]
  have hbasis : ∀ i : Fin n,
      Pi.single i (1 : ℂ) ∈
        LinearMap.range
          (Matrix.controllabilityVectorMatrix (jordanFilterMatrix p₁ n)
            (jordanFilterVec n)).mulVecLin := fun i ↦ by
    let m : ℕ := n - 1 - i.1
    have hsingle : Pi.single i (1 : ℂ) =
        Matrix.jordanBlock (0 : ℂ) n ^ m *ᵥ jordanFilterVec n := by
      ext j
      rw [jordanBlock_zero_pow_mulVec_jordanFilterVec, Pi.single_apply]
      by_cases hij : j = i
      · subst hij; simp [m, show j.1 + 1 + (n - 1 - j.1) = n by omega]
      · have hval : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, m, show j.1 + 1 + (n - 1 - i.1) ≠ n by omega]
    rw [hsingle, hshift, hcomm.add_pow m]
    change (∑ l ∈ Finset.range (m + 1), _) *ᵥ jordanFilterVec n ∈ _
    rw [Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun l hl ↦ ?_
    have hterm : (jordanFilterMatrix p₁ n ^ l *
        ((-p₁) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (m - l) *
        (m.choose l : Matrix (Fin n) (Fin n) ℂ)) *ᵥ jordanFilterVec n =
        (((-p₁) ^ (m - l) * (m.choose l : ℂ))) •
          (jordanFilterMatrix p₁ n ^ l *ᵥ jordanFilterVec n) := by
      rw [smul_pow, one_pow, mul_smul_comm, mul_one, hcast, mul_smul_comm, mul_one, smul_smul,
        mul_comm (m.choose l : ℂ), smul_mulVec]
    rw [hterm]
    refine Submodule.smul_mem _ _ ?_
    have hl_lt : l < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; have := Finset.mem_range.mp hl; omega
    exact ⟨Pi.single ⟨l, hl_lt⟩ 1, by ext j; simp⟩
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (hbasis i)

/-- When $|p_1| < 1$, `jordanFilterMatrix p₁ n` is Schur stable for every $n \in \mathbb{N}$. -/
theorem isComplexSchurStable_jordanFilterMatrix {p₁ : ℂ} (hp₁ : ‖p₁‖ < 1) (n : ℕ) :
    IsComplexSchurStable (jordanFilterMatrix p₁ n) := by
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, jordanFilterMatrix_def] at hμ
  by_cases hμp : μ = p₁
  · rwa [hμp]
  · exact False.elim (hμ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (Matrix.sub_jordanBlock_mul_jordanBlockResolvent hμp n))))

/-- For $|p_1| < 1$ and every $n \in \mathbb{N}$, `(jordanFilterMatrix p₁ n, jordanFilterVec n)` is
a G-filter. -/
theorem isGFilter_jordanFilterMatrix {p₁ : ℂ} (hp₁ : ‖p₁‖ < 1) (n : ℕ) :
    IsGFilter (jordanFilterMatrix p₁ n) (jordanFilterVec n) :=
  ⟨isComplexSchurStable_jordanFilterMatrix hp₁ n, isReachablePair_jordanFilterMatrix p₁ n⟩

/-- Closed-form transfer function components of the single-pole Jordan G-filter: for $z \neq p_1$
and $i \in \{0, \dots, n - 1\}$, $G_i(z) = z / (z - p_1)^{n - i}$. -/
theorem gFilterTransfer_jordanFilterMatrix {p₁ z : ℂ} (hz : z ≠ p₁) (n : ℕ) (i : Fin n) :
    gFilterTransfer (jordanFilterMatrix p₁ n) (jordanFilterVec n) z i =
      z / (z - p₁) ^ (n - i.1) := by
  rw [gFilterTransfer_def, jordanFilterMatrix_def, Matrix.inv_sub_jordanBlock hz n]
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.jordanBlockResolvent_apply, jordanFilterVec_apply]
  rw [Finset.sum_eq_single j_last]
  · have hlast : j_last.1 + 1 = n := Nat.sub_add_cancel hn
    have hle : i.1 ≤ j_last.1 := Nat.le_pred_of_lt i.isLt
    have hexp : j_last.1 - i.1 + 1 = n - i.1 := by dsimp [j_last]; omega
    simp [hlast, hle, hexp, div_eq_mul_inv]
  · intro j _ hj; simp [show j.1 + 1 ≠ n from fun heq ↦ hj (Fin.ext (by dsimp [j_last]; omega))]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j_last))

/-- Closed-form transfer function of the delay filter bank ($p_1 = 0$): for $z \neq 0$ and
$i \in \{0, \dots, n - 1\}$, $G_i(z) = z^{-n + (i + 1)}$. -/
theorem gFilterTransfer_jordanFilterMatrix_zero {z : ℂ} (hz : z ≠ 0) (n : ℕ) (i : Fin n) :
    gFilterTransfer (jordanFilterMatrix 0 n) (jordanFilterVec n) z i =
      z ^ (-(n : ℤ) + ((i.1 : ℤ) + 1)) := by
  rw [gFilterTransfer_jordanFilterMatrix hz n i, sub_zero]
  have hzpow : z / z ^ (n - i.1) = z ^ ((1 : ℤ) - ((n - i.1 : ℕ) : ℤ)) := by
    rw [zpow_sub₀ hz, zpow_one, zpow_natCast]
  rw [hzpow]; congr 1; omega

/-- Delay-stacking property of the $p_1 = 0$ Jordan G-filter: for $t \ge n - 1$ and
$i \in \{0, \dots, n - 1\}$, the $i$-th component of the zero-initial-state output equals
$y(t - (n - 1 - i))$. -/
theorem gFilterZeroInitState_jordanFilterMatrix_zero (n : ℕ) (y : ℕ → ℂ) {t : ℕ}
    (ht : n - 1 ≤ t) (i : Fin n) :
    gFilterZeroInitState (jordanFilterMatrix 0 n) (jordanFilterVec n) y t i =
      y (t - (n - 1 - i.1)) := by
  rw [gFilterZeroInitState_eq_sum, Finset.sum_apply]
  let τ₀ : ℕ := n - 1 - i.1
  have hτ₀_mem : τ₀ ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by dsimp [τ₀]; omega)
  rw [Finset.sum_eq_single τ₀]
  · simp [jordanFilterMatrix_def, jordanBlock_zero_pow_mulVec_jordanFilterVec,
      show i.1 + 1 + τ₀ = n by dsimp [τ₀]; omega, τ₀]
  · intro τ _ hτ
    simp [jordanFilterMatrix_def, jordanBlock_zero_pow_mulVec_jordanFilterVec,
      show i.1 + 1 + τ ≠ n from fun heq ↦ hτ (by dsimp [τ₀]; omega)]
  · intro hmem; exact False.elim (hmem hτ₀_mem)

private lemma norm_gFilterFreqVec_jordanFilterMatrix_sq {p₁ : ℂ} (hp₁ : ‖p₁‖ < 1) (n : ℕ)
    (θ : ℝ) :
    ‖WithLp.toLp 2 (gFilterFreqVec (jordanFilterMatrix p₁ n) (jordanFilterVec n) θ)‖ ^ 2 =
      ∑ i : Fin n, 1 / (‖Complex.exp (Complex.I * (θ : ℂ)) - p₁‖ ^ 2) ^ (n - i.1) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := norm_exp_I_mul_ofReal' θ
  have hz_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ p₁ := fun heq ↦ by rw [heq] at hz_norm; linarith
  change ‖gFilterFreqVec (jordanFilterMatrix p₁ n) (jordanFilterVec n) θ i‖ ^ 2 = _
  rw [gFilterFreqVec_def, gFilterTransfer_jordanFilterMatrix hz_ne n i, norm_div, hz_norm,
    norm_pow, div_pow, one_pow, ← pow_mul, mul_comm (n - i.1) 2, pow_mul]

/-- Strict global passband peak of the single-pole Jordan G-filter squared gain: for
$p_1 = \rho e^{i \varphi}$ with $0 < \rho < 1$, $\varphi \in [0, 2 \pi)$, and $n > 0$, every
frequency $\theta \in [0, 2 \pi)$ with $\theta \neq \varphi$ has strictly smaller squared gain
$\|G(e^{i \theta})\|_2^2 < \|G(e^{i \varphi})\|_2^2$. -/
theorem norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq_lt {n : ℕ} [NeZero n]
    {ρ φ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hφ : φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hne : θ ≠ φ) :
    let p₁ : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    ‖WithLp.toLp 2 (gFilterFreqVec (jordanFilterMatrix p₁ n) (jordanFilterVec n) θ)‖ ^ 2 <
      ‖WithLp.toLp 2 (gFilterFreqVec (jordanFilterMatrix p₁ n) (jordanFilterVec n) φ)‖ ^ 2 := by
  intro p₁
  have hp₁ : ‖p₁‖ < 1 := by
    dsimp [p₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀.le, norm_exp_I_mul_ofReal', mul_one]
    exact hρ₁
  rw [norm_gFilterFreqVec_jordanFilterMatrix_sq hp₁ n θ,
    norm_gFilterFreqVec_jordanFilterMatrix_sq hp₁ n φ]
  have hdist_sq : ∀ ϑ : ℝ,
      ‖Complex.exp (Complex.I * (ϑ : ℂ)) - p₁‖ ^ 2 =
        (1 - ρ) ^ 2 + 2 * ρ * (1 - Real.cos (ϑ - φ)) := fun ϑ ↦ by
    let u : ℂ := Complex.exp (((ϑ - φ : ℝ) : ℂ) * Complex.I)
    have hfactor : Complex.exp (Complex.I * (ϑ : ℂ)) - p₁ =
        (u - (ρ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) := by
      dsimp [u, p₁]; rw [sub_mul, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfactor, norm_mul, norm_exp_I_mul_ofReal' φ, mul_one, Complex.sq_norm, Complex.normSq_apply]
    have hu_eq : u = (Real.cos (ϑ - φ) : ℂ) + (Real.sin (ϑ - φ) : ℂ) * Complex.I :=
      Complex.exp_ofReal_mul_I (ϑ - φ)
    have hre : (u - (ρ : ℂ)).re = Real.cos (ϑ - φ) - ρ := by
      rw [hu_eq, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have him : (u - (ρ : ℂ)).im = Real.sin (ϑ - φ) := by
      rw [hu_eq, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre, him]; nlinarith [Real.cos_sq_add_sin_sq (ϑ - φ)]
  have hcos_lt : Real.cos (θ - φ) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one (θ - φ)) fun hcos_eq ↦ hne ?_
    have hsin_eq : Real.sin (θ - φ) = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [Real.cos_sq_add_sin_sq (θ - φ)])
    have hu1 : Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_ofReal_mul_I, hcos_eq, hsin_eq]; simp
    refine injOn_exp_I_mul_Ico_two_pi' hθ hφ ?_
    change Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (φ : ℂ))
    rw [show Complex.I * (θ : ℂ) = ((θ - φ : ℝ) : ℂ) * Complex.I + Complex.I * (φ : ℂ) by
      push_cast; ring, Complex.exp_add, hu1, one_mul]
  have hφ_sq : ‖Complex.exp (Complex.I * (φ : ℂ)) - p₁‖ ^ 2 = (1 - ρ) ^ 2 := by
    rw [hdist_sq φ, sub_self, Real.cos_zero, sub_self, mul_zero, add_zero]
  have hθ_gt : (1 - ρ) ^ 2 < ‖Complex.exp (Complex.I * (θ : ℂ)) - p₁‖ ^ 2 := by
    rw [hdist_sq θ]; nlinarith
  have hpos_φ : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  rw [hφ_sq]
  exact one_div_lt_one_div_of_lt (pow_pos hpos_φ (n - i.1))
    (pow_lt_pow_left₀ hθ_gt hpos_φ.le (by omega))

/-- `IsMaxOn` formulation of the bandpass peak property on $[0, 2 \pi)$ at $\theta = \varphi$. -/
theorem isMaxOn_norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq {n : ℕ} [NeZero n]
    {ρ φ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hφ : φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    let p₁ : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    IsMaxOn
      (fun θ : ℝ ↦
        ‖WithLp.toLp 2 (gFilterFreqVec (jordanFilterMatrix p₁ n) (jordanFilterVec n) θ)‖ ^ 2)
      (Set.Ico (0 : ℝ) (2 * Real.pi)) φ := by
  intro p₁ θ hθ
  by_cases hne : θ = φ
  · subst hne; exact le_rfl
  · exact (norm_toLp_gFilterFreqVec_jordanFilterMatrix_sq_lt hρ₀ hρ₁ hφ hθ hne).le

/-- Two-pole block-diagonal Jordan G-filter matrix $\mathrm{diag}(J_{n_1}(p_1), J_{n_2}(p_2)) \in
M_{n_1 + n_2}(\mathbb{C})$ obtained by reindexing `Matrix.fromBlocks` along `finSumFinEquiv`. -/
def twoPoleFilterMatrix (p₁ p₂ : ℂ) (n₁ n₂ : ℕ) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ :=
  (Matrix.fromBlocks (jordanFilterMatrix p₁ n₁) 0 0 (jordanFilterMatrix p₂ n₂)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `twoPoleFilterMatrix`. -/
theorem twoPoleFilterMatrix_def (p₁ p₂ : ℂ) (n₁ n₂ : ℕ) :
    twoPoleFilterMatrix p₁ p₂ n₁ n₂ =
      (Matrix.fromBlocks (jordanFilterMatrix p₁ n₁) 0 0 (jordanFilterMatrix p₂ n₂)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl

@[simp, grind =] theorem twoPoleFilterMatrix_apply (p₁ p₂ : ℂ) (n₁ n₂ : ℕ)
    (i j : Fin (n₁ + n₂)) :
    twoPoleFilterMatrix p₁ p₂ n₁ n₂ i j =
      Matrix.fromBlocks (jordanFilterMatrix p₁ n₁) 0 0 (jordanFilterMatrix p₂ n₂)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

/-- Vertically stacked input vector $\mathbf{b} = [\mathbf{b}_1; \mathbf{b}_2] \in
\mathbb{C}^{n_1 + n_2}$ for the two-pole Jordan G-filter. -/
def twoPoleFilterVec (n₁ n₂ : ℕ) : Fin (n₁ + n₂) → ℂ :=
  Sum.elim (jordanFilterVec n₁) (jordanFilterVec n₂) ∘ finSumFinEquiv.symm

/-- Definitional unfolding of `twoPoleFilterVec`. -/
theorem twoPoleFilterVec_def (n₁ n₂ : ℕ) :
    twoPoleFilterVec n₁ n₂ =
      Sum.elim (jordanFilterVec n₁) (jordanFilterVec n₂) ∘ finSumFinEquiv.symm := rfl

@[simp, grind =] theorem twoPoleFilterVec_apply (n₁ n₂ : ℕ) (k : Fin (n₁ + n₂)) :
    twoPoleFilterVec n₁ n₂ k =
      Sum.elim (jordanFilterVec n₁) (jordanFilterVec n₂) (finSumFinEquiv.symm k) := rfl

/-- Left-block coordinate evaluation of `twoPoleFilterVec`. -/
@[grind =] theorem twoPoleFilterVec_inl (n₁ n₂ : ℕ) (i : Fin n₁) :
    twoPoleFilterVec n₁ n₂ (finSumFinEquiv (Sum.inl i)) = jordanFilterVec n₁ i := by simp

/-- Right-block coordinate evaluation of `twoPoleFilterVec`. -/
@[grind =] theorem twoPoleFilterVec_inr (n₁ n₂ : ℕ) (j : Fin n₂) :
    twoPoleFilterVec n₁ n₂ (finSumFinEquiv (Sum.inr j)) = jordanFilterVec n₂ j := by simp

private lemma twoPoleFilterMatrix_pow (p₁ p₂ : ℂ) (n₁ n₂ k : ℕ) :
    twoPoleFilterMatrix p₁ p₂ n₁ n₂ ^ k =
      (Matrix.fromBlocks (jordanFilterMatrix p₁ n₁ ^ k) 0 0
        (jordanFilterMatrix p₂ n₂ ^ k)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  induction k with
  | zero =>
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩ <;>
      simp [Matrix.one_apply, fin_castAdd_ne_natAdd, (fin_castAdd_ne_natAdd _ _).symm]
  | succ k ih =>
    rw [pow_succ', ih, twoPoleFilterMatrix_def,
      Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, Matrix.fromBlocks_multiply]
    simp [pow_succ']

private lemma aeval_twoPoleFilterMatrix_mulVec (p₁ p₂ : ℂ) (n₁ n₂ : ℕ) (P : Polynomial ℂ) :
    Polynomial.aeval (twoPoleFilterMatrix p₁ p₂ n₁ n₂) P *ᵥ twoPoleFilterVec n₁ n₂ =
      Sum.elim
        (Polynomial.aeval (jordanFilterMatrix p₁ n₁) P *ᵥ jordanFilterVec n₁)
        (Polynomial.aeval (jordanFilterMatrix p₂ n₂) P *ᵥ jordanFilterVec n₂) ∘
        finSumFinEquiv.symm := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    ext k
    rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;>
      simp [map_add, add_mulVec, congrFun ihP, congrFun ihQ]
  | monomial m c =>
    have haeval_pow : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ),
        Polynomial.aeval M (Polynomial.monomial m c) *ᵥ v = c • (M ^ m *ᵥ v) := fun M v ↦ by
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mulVec]
    ext k
    rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
    · rw [haeval_pow, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, haeval_pow,
        Pi.smul_apply, Pi.smul_apply, twoPoleFilterMatrix_pow, Matrix.mulVec, dotProduct,
        ← finSumFinEquiv.sum_comp]
      simp [Matrix.mulVec, dotProduct]
    · rw [haeval_pow, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, haeval_pow,
        Pi.smul_apply, Pi.smul_apply, twoPoleFilterMatrix_pow, Matrix.mulVec, dotProduct,
        ← finSumFinEquiv.sum_comp]
      simp [Matrix.mulVec, dotProduct]

/-- Schur stability of `twoPoleFilterMatrix p₁ p₂ n₁ n₂` whenever $|p_1| < 1$ and $|p_2| < 1$. -/
theorem isComplexSchurStable_twoPoleFilterMatrix {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    (n₁ n₂ : ℕ) :
    IsComplexSchurStable (twoPoleFilterMatrix p₁ p₂ n₁ n₂) := by
  rw [isComplexSchurStable_iff_tendsto_pow_zero]
  have h1 := isComplexSchurStable_iff_tendsto_pow_zero.mp
    (isComplexSchurStable_jordanFilterMatrix hp₁ n₁)
  have h2 := isComplexSchurStable_iff_tendsto_pow_zero.mp
    (isComplexSchurStable_jordanFilterMatrix hp₂ n₂)
  have h_entry : ∀ i j : Fin (n₁ + n₂),
      Tendsto (fun k : ℕ ↦ (twoPoleFilterMatrix p₁ p₂ n₁ n₂ ^ k) i j) atTop (𝓝 0) := by
    intro i j
    have hcongr : (fun k : ℕ ↦ (twoPoleFilterMatrix p₁ p₂ n₁ n₂ ^ k) i j) =
        fun k : ℕ ↦ Matrix.fromBlocks (jordanFilterMatrix p₁ n₁ ^ k) 0 0
          (jordanFilterMatrix p₂ n₂ ^ k) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
      ext k; rw [twoPoleFilterMatrix_pow, Matrix.submatrix_apply]
    rw [hcongr]
    rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
    · have hcont : Continuous (fun M : Matrix (Fin n₁) (Fin n₁) ℂ ↦ M i₁ j₁) := by fun_prop
      simpa [Function.comp_def] using (hcont.tendsto 0).comp h1
    · simp
    · simp
    · have hcont : Continuous (fun M : Matrix (Fin n₂) (Fin n₂) ℂ ↦ M i₂ j₂) := by fun_prop
      simpa [Function.comp_def] using (hcont.tendsto 0).comp h2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsum_univ : ∀ {α : Type} (s : Finset α) (f : α → ℕ → ℝ),
      (∀ x ∈ s, Tendsto (f x) atTop (𝓝 0)) →
      Tendsto (fun k ↦ ∑ x ∈ s, f x k) atTop (𝓝 0) := by
    intro α s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      simpa using (hf a (Finset.mem_cons_self _ _)).add
        (ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))
  have hsq : Tendsto (fun k : ℕ ↦ ∑ i : Fin (n₁ + n₂), ∑ j : Fin (n₁ + n₂),
      ‖(twoPoleFilterMatrix p₁ p₂ n₁ n₂ ^ k) i j‖ ^ 2) atTop (𝓝 0) :=
    hsum_univ Finset.univ
      (fun i k ↦ ∑ j : Fin (n₁ + n₂), ‖(twoPoleFilterMatrix p₁ p₂ n₁ n₂ ^ k) i j‖ ^ 2)
      fun i _ ↦ hsum_univ Finset.univ
        (fun j k ↦ ‖(twoPoleFilterMatrix p₁ p₂ n₁ n₂ ^ k) i j‖ ^ 2)
        fun j _ ↦ by simpa using (h_entry i j).norm.pow 2
  have hsqrt := hsq.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp

private lemma aeval_sub_pow_jordanFilterMatrix (p : ℂ) (n : ℕ) :
    Polynomial.aeval (jordanFilterMatrix p n) ((Polynomial.X - Polynomial.C p) ^ n) = 0 := by
  rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hsub : jordanFilterMatrix p n - p • (1 : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.jordanBlock (0 : ℂ) n := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, jordanFilterMatrix_apply,
      Matrix.jordanBlock_apply]
    split_ifs <;> simp_all
  rw [hsub, jordanBlock_zero_pow_self]

private lemma exists_poly_aeval_jordanFilterMatrix (p : ℂ) (n : ℕ) (y : Fin n → ℂ) :
    ∃ r : Polynomial ℂ,
      Polynomial.aeval (jordanFilterMatrix p n) r *ᵥ jordanFilterVec n = y := by
  have hy_mem : y ∈ LinearMap.range
      (Matrix.controllabilityVectorMatrix (jordanFilterMatrix p n)
        (jordanFilterVec n)).mulVecLin := by
    rw [(range_controllabilityVectorMatrix_eq_top_iff _ _).mpr
      (isReachablePair_jordanFilterMatrix p n)]
    trivial
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hy_mem
  let r : Polynomial ℂ :=
    ∑ t : Fin (Fintype.card (Fin n)), Polynomial.C (c t) * Polynomial.X ^ (t : ℕ)
  refine ⟨r, ?_⟩
  rw [← hc]
  have hmap : Polynomial.aeval (jordanFilterMatrix p n) r =
      ∑ t : Fin (Fintype.card (Fin n)), c t • jordanFilterMatrix p n ^ (t : ℕ) := by
    dsimp [r]; rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hmap, sum_smul_mulVec']
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Reachability of `(twoPoleFilterMatrix p₁ p₂ n₁ n₂, twoPoleFilterVec n₁ n₂)` whenever the two
poles are distinct ($p_1 \neq p_2$). -/
theorem isReachablePair_twoPoleFilterMatrix {p₁ p₂ : ℂ} (hne : p₁ ≠ p₂) (n₁ n₂ : ℕ) :
    IsReachablePair (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) := by
  let A := twoPoleFilterMatrix p₁ p₂ n₁ n₂
  let b := twoPoleFilterVec n₁ n₂
  rw [← range_controllabilityVectorMatrix_eq_top_iff, eq_top_iff]
  intro y _
  by_cases hn0 : n₁ + n₂ = 0
  · exact ⟨0, by ext k; exact False.elim (Nat.not_lt_zero k.1 (hn0 ▸ k.isLt))⟩
  · have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C p₁)
        (Polynomial.X - Polynomial.C p₂) := by
      have hsub_ne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      refine ⟨Polynomial.C (p₂ - p₁)⁻¹, -Polynomial.C (p₂ - p₁)⁻¹, ?_⟩
      have hcalc : Polynomial.C (p₂ - p₁)⁻¹ * (Polynomial.X - Polynomial.C p₁) +
          -Polynomial.C (p₂ - p₁)⁻¹ * (Polynomial.X - Polynomial.C p₂) =
          Polynomial.C ((p₂ - p₁)⁻¹ * (p₂ - p₁)) := by rw [map_mul, map_sub]; ring
      rw [hcalc, inv_mul_cancel₀ hsub_ne, map_one]
    let q₁ : Polynomial ℂ := (Polynomial.X - Polynomial.C p₁) ^ n₁
    let q₂ : Polynomial ℂ := (Polynomial.X - Polynomial.C p₂) ^ n₂
    obtain ⟨u₁, u₂, hu⟩ := hcop_lin.pow (m := n₁) (n := n₂)
    have hq₁_zero : Polynomial.aeval (jordanFilterMatrix p₁ n₁) (u₁ * q₁) = 0 := by
      rw [map_mul, aeval_sub_pow_jordanFilterMatrix, mul_zero]
    have hq₂_zero : Polynomial.aeval (jordanFilterMatrix p₂ n₂) (u₂ * q₂) = 0 := by
      rw [map_mul, aeval_sub_pow_jordanFilterMatrix, mul_zero]
    obtain ⟨r₁, hr₁⟩ := exists_poly_aeval_jordanFilterMatrix p₁ n₁
      (fun i ↦ y (finSumFinEquiv (Sum.inl i)))
    obtain ⟨r₂, hr₂⟩ := exists_poly_aeval_jordanFilterMatrix p₂ n₂
      (fun j ↦ y (finSumFinEquiv (Sum.inr j)))
    let P : Polynomial ℂ := r₁ * (u₂ * q₂) + r₂ * (u₁ * q₁)
    have hP₁ : Polynomial.aeval (jordanFilterMatrix p₁ n₁) P *ᵥ jordanFilterVec n₁ =
        fun i ↦ y (finSumFinEquiv (Sum.inl i)) := by
      have hu₂q₂ : Polynomial.aeval (jordanFilterMatrix p₁ n₁) (u₂ * q₂) = 1 := by
        have h1 := congrArg (Polynomial.aeval (jordanFilterMatrix p₁ n₁)) hu
        change Polynomial.aeval _ (u₁ * q₁ + u₂ * q₂) = _ at h1
        rwa [map_add, hq₁_zero, zero_add, map_one] at h1
      dsimp [P]; rw [map_add, map_mul, hu₂q₂, mul_one, map_mul, hq₁_zero, mul_zero, add_zero]
      exact hr₁
    have hP₂ : Polynomial.aeval (jordanFilterMatrix p₂ n₂) P *ᵥ jordanFilterVec n₂ =
        fun j ↦ y (finSumFinEquiv (Sum.inr j)) := by
      have hu₁q₁ : Polynomial.aeval (jordanFilterMatrix p₂ n₂) (u₁ * q₁) = 1 := by
        have h1 := congrArg (Polynomial.aeval (jordanFilterMatrix p₂ n₂)) hu
        change Polynomial.aeval _ (u₁ * q₁ + u₂ * q₂) = _ at h1
        rwa [map_add, hq₂_zero, add_zero, map_one] at h1
      dsimp [P]; rw [map_add, map_mul, hq₂_zero, mul_zero, zero_add, map_mul, hu₁q₁, mul_one]
      exact hr₂
    have hPA : Polynomial.aeval A P *ᵥ b = y := by
      dsimp [A, b]; rw [aeval_twoPoleFilterMatrix_mulVec, hP₁, hP₂]
      ext k; rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;> simp
    let χ : Polynomial ℂ := A.charpoly
    have hχ_monic : χ.Monic := A.charpoly_monic
    let R : Polynomial ℂ := P %ₘ χ
    have hRA : Polynomial.aeval A R *ᵥ b = y := by
      have haeval :=
        congrArg (fun Q ↦ Polynomial.aeval A Q *ᵥ b) (Polynomial.modByMonic_add_div P χ)
      simpa [R, χ, map_add, map_mul, Matrix.aeval_self_charpoly A] using haeval.trans hPA
    by_cases hR0 : R = 0
    · rw [← hRA, hR0, map_zero, zero_mulVec]; exact Submodule.zero_mem _
    · have hR_deg : R.natDegree < n₁ + n₂ := by
        rw [show n₁ + n₂ = χ.natDegree by simp [χ, Matrix.charpoly_natDegree_eq_dim]]
        exact Polynomial.natDegree_lt_natDegree hR0 (Polynomial.degree_modByMonic_lt P hχ_monic)
      rw [← hRA, aeval_mulVec_eq_sum' A b R]
      refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
      let t₀ : Fin (Fintype.card (Fin (n₁ + n₂))) :=
        ⟨l, (Finset.mem_range.mp hl).trans_le hR_deg |>.trans_eq (Fintype.card_fin _).symm⟩
      exact ⟨Pi.single t₀ 1, by ext k; simp [A, b, t₀]⟩

/-- Two-pole Jordan G-filter theorem: whenever $|p_1| < 1$, $|p_2| < 1$, and $p_1 \neq p_2$,
`(twoPoleFilterMatrix p₁ p₂ n₁ n₂, twoPoleFilterVec n₁ n₂)` is a G-filter. -/
theorem isGFilter_twoPoleFilterMatrix {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    (hne : p₁ ≠ p₂) (n₁ n₂ : ℕ) :
    IsGFilter (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) :=
  ⟨isComplexSchurStable_twoPoleFilterMatrix hp₁ hp₂ n₁ n₂,
    isReachablePair_twoPoleFilterMatrix hne n₁ n₂⟩

private lemma inv_sub_twoPoleFilterMatrix {p₁ p₂ z : ℂ} (hz₁ : z ≠ p₁) (hz₂ : z ≠ p₂)
    (n₁ n₂ : ℕ) :
    (z • (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) -
        twoPoleFilterMatrix p₁ p₂ n₁ n₂)⁻¹ =
      (Matrix.fromBlocks (Matrix.jordanBlockResolvent p₁ z n₁) 0 0
        (Matrix.jordanBlockResolvent p₂ z n₂)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  refine Matrix.inv_eq_right_inv ?_
  have hsub : z • (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) -
      twoPoleFilterMatrix p₁ p₂ n₁ n₂ =
      (Matrix.fromBlocks (z • 1 - Matrix.jordanBlock p₁ n₁) 0 0
        (z • 1 - Matrix.jordanBlock p₂ n₂)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩ <;>
      simp [twoPoleFilterMatrix_def, jordanFilterMatrix_def, Matrix.one_apply,
        fin_castAdd_ne_natAdd, (fin_castAdd_ne_natAdd _ _).symm]
  rw [hsub, Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, Matrix.fromBlocks_multiply]
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩ <;>
    simp [Matrix.sub_jordanBlock_mul_jordanBlockResolvent hz₁ n₁,
      Matrix.sub_jordanBlock_mul_jordanBlockResolvent hz₂ n₂, Matrix.one_apply,
      fin_castAdd_ne_natAdd, (fin_castAdd_ne_natAdd _ _).symm]

/-- First-block component of the two-pole Jordan G-filter transfer function for $z \neq p_1$ and
$z \neq p_2$. -/
theorem gFilterTransfer_twoPoleFilterMatrix_inl {p₁ p₂ z : ℂ} (hz₁ : z ≠ p₁) (hz₂ : z ≠ p₂)
    (n₁ n₂ : ℕ) (i : Fin n₁) :
    gFilterTransfer (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) z
        (finSumFinEquiv (Sum.inl i)) =
      gFilterTransfer (jordanFilterMatrix p₁ n₁) (jordanFilterVec n₁) z i := by
  rw [gFilterTransfer_def, gFilterTransfer_def, inv_sub_twoPoleFilterMatrix hz₁ hz₂ n₁ n₂,
    jordanFilterMatrix_def, Matrix.inv_sub_jordanBlock hz₁ n₁]
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp]
  simp

/-- Second-block component of the two-pole Jordan G-filter transfer function for $z \neq p_1$ and
$z \neq p_2$. -/
theorem gFilterTransfer_twoPoleFilterMatrix_inr {p₁ p₂ z : ℂ} (hz₁ : z ≠ p₁) (hz₂ : z ≠ p₂)
    (n₁ n₂ : ℕ) (j : Fin n₂) :
    gFilterTransfer (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) z
        (finSumFinEquiv (Sum.inr j)) =
      gFilterTransfer (jordanFilterMatrix p₂ n₂) (jordanFilterVec n₂) z j := by
  rw [gFilterTransfer_def, gFilterTransfer_def, inv_sub_twoPoleFilterMatrix hz₁ hz₂ n₁ n₂,
    jordanFilterMatrix_def, Matrix.inv_sub_jordanBlock hz₂ n₂]
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp]
  simp

/-- First-block component of the unit-circle frequency response of `twoPoleFilterMatrix` when
$|p_1| < 1$ and $|p_2| < 1$. -/
theorem gFilterFreqVec_twoPoleFilterMatrix_inl {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    (n₁ n₂ : ℕ) (θ : ℝ) (i : Fin n₁) :
    gFilterFreqVec (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) θ
        (finSumFinEquiv (Sum.inl i)) =
      gFilterFreqVec (jordanFilterMatrix p₁ n₁) (jordanFilterVec n₁) θ i :=
  gFilterTransfer_twoPoleFilterMatrix_inl
    (fun h ↦ by have hn := norm_exp_I_mul_ofReal' θ; rw [h] at hn; linarith)
    (fun h ↦ by have hn := norm_exp_I_mul_ofReal' θ; rw [h] at hn; linarith) n₁ n₂ i

/-- Second-block component of the unit-circle frequency response of `twoPoleFilterMatrix` when
$|p_1| < 1$ and $|p_2| < 1$. -/
theorem gFilterFreqVec_twoPoleFilterMatrix_inr {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    (n₁ n₂ : ℕ) (θ : ℝ) (j : Fin n₂) :
    gFilterFreqVec (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) θ
        (finSumFinEquiv (Sum.inr j)) =
      gFilterFreqVec (jordanFilterMatrix p₂ n₂) (jordanFilterVec n₂) θ j :=
  gFilterTransfer_twoPoleFilterMatrix_inr
    (fun h ↦ by have hn := norm_exp_I_mul_ofReal' θ; rw [h] at hn; linarith)
    (fun h ↦ by have hn := norm_exp_I_mul_ofReal' θ; rw [h] at hn; linarith) n₁ n₂ j

/-- Squared-gain additivity of the two-pole Jordan G-filter across its two single-pole passband
blocks: $\|G^{(2)}(e^{i \theta})\|_2^2 = \|G_1(e^{i \theta})\|_2^2 + \|G_2(e^{i \theta})\|_2^2$. -/
theorem norm_toLp_gFilterFreqVec_twoPoleFilterMatrix_sq {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1)
    (hp₂ : ‖p₂‖ < 1) (n₁ n₂ : ℕ) (θ : ℝ) :
    ‖WithLp.toLp 2
        (gFilterFreqVec (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) θ)‖ ^ 2 =
      ‖WithLp.toLp 2
          (gFilterFreqVec (jordanFilterMatrix p₁ n₁) (jordanFilterVec n₁) θ)‖ ^ 2 +
        ‖WithLp.toLp 2
            (gFilterFreqVec (jordanFilterMatrix p₂ n₂) (jordanFilterVec n₂) θ)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖gFilterFreqVec (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) θ
        (finSumFinEquiv (Sum.inl i))‖ ^ 2 = _
    rw [gFilterFreqVec_twoPoleFilterMatrix_inl hp₁ hp₂ n₁ n₂ θ i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖gFilterFreqVec (twoPoleFilterMatrix p₁ p₂ n₁ n₂) (twoPoleFilterVec n₁ n₂) θ
        (finSumFinEquiv (Sum.inr j))‖ ^ 2 = _
    rw [gFilterFreqVec_twoPoleFilterMatrix_inr hp₁ hp₂ n₁ n₂ θ j]

end JordanGFilterExamples

end Papers.arxiv_2601_18279
